#!/usr/bin/env python3
"""Finite, exact checks for the three-tag family. No randomness, no solver.

A row is encoded independently from the proof language, as an integer
bitmask over columns. A dynamic program counts the entire labelled-stream
space, merging only states that induce identical future transitions.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json

if not __debug__:
    raise SystemExit("Run without -O: assertions implement the checks.")


def dot(x, y):
    return (x & y).bit_count() & 1


def bit(h, x):
    a, w, i, b = h
    u, v, j, c = x
    layer = (c - b) % 3
    if layer == 0:
        z = 1 ^ dot(w, v)
    elif layer == 1:
        z = (v >> i) & 1
    else:
        z = (w >> j) & 1
    return dot(a, u) ^ z


def coordmask(xs):
    return sum(1 << x for x in xs)


def digest_int(digest, n):
    data = n.to_bytes(max(1, (n.bit_length() + 7) // 8), 'big')
    digest.update(len(data).to_bytes(4, 'big') + data)


def verify(s, t):
    aa, ww, ii = range(1 << s), range(1 << t), range(t)
    guesses = list(product(range(3), ii))
    points = list(product(aa, ww, ii, range(3)))
    rows = {h: coordmask(j for j, x in enumerate(points) if bit(h, x)) for h in points}
    N = len(points)
    assert N == 3 * t * (1 << (s+t)) == len(set(rows.values()))
    for j, h in enumerate(points):
        assert rows[h] == coordmask(i for i, x in enumerate(points) if rows[x] >> j & 1)
    layers = [coordmask(i for i, x in enumerate(points) if x[3] == c) for c in range(3)]
    cells = {(b,j): coordmask(i for i,x in enumerate(points) if x[3] == b and x[2] == j)
             for b in range(3) for j in ii}
    assert all(x.bit_count() * 3 * t == N for x in cells.values())
    parity = [coordmask(j for j, x in enumerate(points) if dot(x[0], a)) for a in aa]
    column = [coordmask(j for j, x in enumerate(points) if x[1] >> i & 1) for i in ii]
    T, D, V = 4*(s+4), 3*t*(t+4), 4*(5*t+s+4)
    m = len(guesses)*(T+D+V)
    bits = 2*(3*t+s)+(s+1)*T+1
    assert 2 * N**2 * (1 << ((s+1)*T)) <= 1 << bits
    if t == s*s:
        assert bits <= 49*s*s and m <= 225*s**6
    mask = (1 << N) - 1
    min_dist, ordered, parity_pairs, tilted = N, 0, 0, 0
    all_fail_bound = Fraction(0)
    correct_key_buckets = [coordmask(j for j, k in enumerate(points) if k[0] == u) for u in aa]
    for h in points:
        dists = Counter((rows[h]^rows[q]).bit_count() for q in points if q != h)
        assert sum(dists.values()) == N-1
        ordered += N-1
        min_dist = min(min_dist, min(dists))
        for q in points:
            if h[0] != q[0]:
                assert (rows[h]^rows[q]).bit_count()*2 == N
                parity_pairs += 1
        # Count single-cylinder probabilities directly from the matrix.
        exclusions = []
        for a in aa:
            failures = ((rows[h] ^ column[h[2]] ^ parity[a]) & layers[(h[3]+1)%3]).bit_count()
            if a == h[0]:
                assert failures == 0
            else:
                assert failures*6 == N
                exclusions.append((N-failures)**T)
        key_term = Fraction(sum(exclusions), N**T)
        data_term = sum(Fraction(N-cells[(h[3]+2)%3,j].bit_count(), N)**D for j in ii)
        check_term = Fraction(3*t * sum(v*(N-d)**V for d,v in dists.items()), N**V)
        assert max(key_term, data_term, check_term) <= Fraction(1, 16)
        all_fail_bound = max(all_fail_bound, key_term + data_term + check_term)
    assert min_dist*6 >= N
    if t >= 2:
        assert min_dist*6 == N
    assert parity_pairs == (len(aa)-1)*N*N//len(aa)
    for d in range(2, 1 << t):
        # Density numerators with denominator d: d-close, total d*N.
        assert 1 <= 3*d-2 <= d*d and (3*d-2)*(N//3) + 2*(N//3) == d*N
        for w,x in product(ww,repeat=2):
            if w == x:
                continue
            z = rows[(0,w,0,0)] ^ rows[(0,x,0,0)]
            heavy = N//3 - 2*(z & layers[0]).bit_count()
            other = 2*N//3 - 2*(z & (mask ^ layers[0])).bit_count()
            assert heavy == 0 and abs((3*d-2)*heavy + other) * (d+1) <= d*N
            tilted += 1

    # Selector phase: a set of surviving keys is sufficient for all future updates.
    @lru_cache(None)
    def key_law(counts):
        assert sum(c for _,c in counts) == N
        law = {(1 << len(aa))-1: 1}
        for _ in range(T):
            after = Counter()
            for S,k in law.items():
                for allowed,c in counts:
                    after[S & allowed] += k*c
            law = after
        out = Counter()
        for S,k in law.items():
            a = (S & -S).bit_length()-1 if S else 0  # least survivor, else default
            out[a] += k
        assert sum(out.values()) == N**T
        return out

    # Data phase: the current message is sufficient. Unseen coordinates start at zero.
    @lru_cache(None)
    def message_law(ones):
        law = {0:1}
        for _ in range(D):
            after = Counter()
            for w,k in law.items():
                after[w] += k*(2*N//3)
                for j,c in enumerate(ones):
                    assert 0 <= c <= N//(3*t)
                    if c:
                        after[w | (1<<j)] += k*c
                    if c < N//(3*t):
                        after[w & ~(1<<j)] += k*(N//(3*t)-c)
            law = after
        assert sum(law.values()) == N**D
        return law

    survivor = {(u,y): coordmask(a for a in aa if dot(a,u) == y) for u in aa for y in range(2)}
    one_block = N**(T+D+V)
    total = N**m
    worst = total
    digest = sha256()
    for h in points:
        current, prior = int(h == (0,0,0,0)), 1
        for b,i in guesses:
            outcomes = Counter({(1 << len(aa))-1:2*N//3})
            adjusted = rows[h] ^ column[i]
            for u,X in enumerate(correct_key_buckets):
                valid = X & layers[(b+1)%3]
                yes = (valid & adjusted).bit_count()
                outcomes[survivor[u,1]] += yes
                outcomes[survivor[u,0]] += valid.bit_count()-yes
            passed, true_pass = 0, 0
            for a,ka in key_law(tuple(sorted(outcomes.items()))).items():
                adjusted = rows[h] ^ parity[a]
                ones = tuple((adjusted & cells[(b+2)%3,j]).bit_count() for j in ii)
                for w,kw in message_law(ones).items():
                    q = (a,w,i,b)
                    agree = N - (rows[h] ^ rows[q]).bit_count()
                    trials = ka*kw*agree**V
                    passed += trials
                    if h == q:
                        true_pass += trials
            assert 0 <= true_pass <= passed <= one_block
            # Failure to pass keeps the incumbent; otherwise the candidate overwrites it.
            current = current * (one_block-passed) + prior * true_pass
            prior *= one_block
        assert prior == total and 13*total <= 16*current <= 16*total
        assert Fraction(total-current, total) <= all_fail_bound
        digest_int(digest, current)
        worst = min(worst, current)
    return dict(s=s,t=t,N=N,states_bits_at_most=bits,stream_length=m,targets=N,
                complete_streams_per_target=f'{N}^{m}',ordered_distinct_pairs=ordered,
                min_row_and_column_distance=str(Fraction(min_dist,N)),
                balanced_different_key_pairs=parity_pairs,tilted_checks=tilted,
                all_stream_success_counts_sha256=digest.hexdigest(),
                worst_success_floor_ppb=(10**9 * worst)//total,
                union_bound_failure_ceiling_ppb=-(-10**9*all_fail_bound.numerator//all_fail_bound.denominator),
                distinct_key_kernels=key_law.cache_info().currsize,
                distinct_message_kernels=message_law.cache_info().currsize)


if __name__ == '__main__':
    print(json.dumps([verify(1,1),verify(2,2),verify(2,4)],sort_keys=True,indent=2))
