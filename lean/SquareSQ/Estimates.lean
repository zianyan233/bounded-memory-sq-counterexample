import SquareSQ.Decoder

/-! Counting the bad streams by projections. Arguments for different guesses
need no independence; no union bound is conditional on a selected classifier. -/
noncomputable section
open Finset
open scoped Classical
namespace SquareSQ
instance sampleFintype (s t : ℕ) : Fintype (Stream s t (Point s t)) :=
  @Pi.instFintype (Guess t) (fun _ => Block s t (Point s t)) _ _ (fun _ => inferInstance)

variable {s t : ℕ} [NeZero t]

theorem first_block (g : Guess t) (p : Point s t → Prop) :
    prob (fun F : Stream s t (Point s t) => ∀ i, p ((F g).1 i)) = (prob p)^(T s) := by
  rw [prob_one_coord g (fun b : Block s t (Point s t) => ∀ i, p (b.1 i)),
    prob_fst (fun f : Fin (T s) → Point s t => ∀ i, p (f i)), prob_all]

theorem second_block (g : Guess t) (p : Point s t → Prop) :
    prob (fun F : Stream s t (Point s t) => ∀ i, p ((F g).2.1 i)) = (prob p)^(D t) := by
  rw [prob_one_coord g (fun b : Block s t (Point s t) => ∀ i, p (b.2.1 i)),
    prob_snd (fun b : (Fin (D t) → Point s t) × (Fin (V s t) → Point s t) => ∀ i, p (b.1 i)),
    prob_fst (fun f : Fin (D t) → Point s t => ∀ i, p (f i)), prob_all]

theorem final_block (g : Guess t) (p : Point s t → Prop) :
    prob (fun F : Stream s t (Point s t) => ∀ i, p ((F g).2.2 i)) = (prob p)^(V s t) := by
  rw [prob_one_coord g (fun b : Block s t (Point s t) => ∀ i, p (b.2.2 i)),
    prob_snd (fun b : (Fin (D t) → Point s t) × (Fin (V s t) → Point s t) => ∀ i, p (b.2 i)),
    prob_snd (fun f : Fin (V s t) → Point s t => ∀ i, p (f i)), prob_all]

theorem wrong_equation (h : Point s t) (a : Word s) (ha : a ≠ key h) :
    prob (fun x => agrees a (equation (guess h) (read h x))) ≤ 5/6 := by
  let P (x : Point s t) := agrees a (equation (guess h) (read h x))
  let Q (x : Body s t) := dot a x.2.1 ≠ dot (key h) x.2.1
  have he : prob Q = 1/2 := by
    rw [show prob Q = prob (fun u => dot a u ≠ dot (key h) u) from
      (prob_snd (α:= Fin t) (fun x : Word s × Word t => dot a x.1 ≠ dot (key h) x.1)).trans
        (prob_fst (β:= Word t) (fun u => dot a u ≠ dot (key h) u))]
    simpa only [add_zero] using affine_half ha 0 0
  have hp : prob (fun x : Point s t => x.1 = h.1+1 ∧ Q x.2) ≤ prob (fun x => ¬ P x) := by
    apply prob_mono
    intro x hx hp
    have e := valid h x
    change agrees _ _ at hp
    simp only [agrees,equation,guess,read,hx.1,if_true] at hp e
    exact hx.2 (hp.trans e.symm)
  rw [prob_and (fun b => b = h.1+1) Q, prob_eq_const,he,prob_not] at hp
  simp only [Tag,ZMod.card,Nat.cast_ofNat] at hp
  change prob P ≤ _
  linarith

omit [NeZero t] in
theorem hit_probability (b : Tag) (j : Fin t) :
    prob (hit (s:=s) b j) = 1 / (3*(t : ℝ)) := by
  have he := prob_and (fun c : Tag => c = b+2) (fun x : Body s t => x.1 = j)
  rw [prob_eq_const,prob_fst (fun i => i = j),prob_eq_const] at he
  change prob (hit (s:=s) b j) = _ at he
  rw [he]
  simp only [Tag,ZMod.card,Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem bernoulli_half (n : ℕ) (hn : 0 < n) :
    (1 - 1/(n:ℝ))^n ≤ 1/2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h₁ : 2 ≤ (1 + 1/(n:ℝ))^n := by
    have h := one_add_mul_le_pow (a := 1/(n:ℝ)) (by linarith [show (0:ℝ) ≤ 1/n by positivity]) n
    rw [mul_one_div,div_self (ne_of_gt hp)] at h
    linarith
  have h₂ : 0 ≤ 1 - 1/(n:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr hn')
  have h₃ : (1 - 1/(n:ℝ))*(1 + 1/(n:ℝ)) ≤ 1 := by nlinarith [sq_nonneg (1/(n:ℝ))]
  have h₄ := pow_le_pow_left₀ (mul_nonneg h₂ (by positivity)) h₃ n
  rw [mul_pow,one_pow] at h₄
  linarith [mul_le_mul_of_nonneg_left h₁ (pow_nonneg h₂ n)]

theorem tiny (k : ℕ) : (5/6 : ℝ)^(4*(k+4)) ≤ (1/2)^(k+4) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem many {α β : Type} [Fintype α] [Fintype β] (k : ℕ)
    (hcard : Fintype.card β ≤ 2^k)
    (p : β → α → Prop) (hp : ∀ b, prob (p b) ≤ (1/2)^(k+4)) :
    prob (fun x => ∃ b, p b x) ≤ 1/16 := by
  apply le_trans (prob_union p)
  apply le_trans (sum_le_sum (s:=univ) fun b _ => hp b)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hc : (Fintype.card β : ℝ) ≤ 2^k := by exact_mod_cast hcard
  apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ (1/2)^(k+4)))
  rw [pow_add,←mul_assoc,←mul_pow]
  norm_num

theorem lost_key (h : Point s t) :
    prob (fun F => ∃ a, missingKey h a F) ≤ 1/16 := by
  apply many s (by simp [Word,Bit,ZMod.card]) (missingKey h)
  intro a
  by_cases ha : a = key h
  · simp only [missingKey,ha,ne_eq,not_true_eq_false,false_and,prob,flag_false,avg_const]
    positivity
  let p (x : Point s t) := agrees a (equation (guess h) (read h x))
  apply le_trans (prob_mono (q:=fun F => ∀ i, p ((F (guess h)).1 i)) (fun x e => e.2))
  rw [first_block]
  exact (pow_le_pow_left₀ (prob_nonneg p) (wrong_equation h a ha) _).trans (tiny s)

theorem lost_bit (h : Point s t) :
    prob (fun F => ∃ j, missingBit h j F) ≤ 1/16 := by
  apply many t (by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le) (missingBit h)
  intro j
  unfold missingBit
  rw [second_block (guess h) (fun x => ¬hit (s:=s) h.1 j x),
    prob_not, hit_probability, D, pow_mul]
  have ht : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have e := bernoulli_half (3*t) (by positivity)
  push_cast at e
  apply pow_le_pow_left₀ _ e
  apply pow_nonneg
  have he : 1 ≤ (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))

theorem guess_size (t : ℕ) [NeZero t] : 3*t ≤ 2^(2*t) := by
  cases t with
  | zero => simp
  | succ k =>
    have h : k+1 ≤ 2^k := Nat.lt_two_pow_self
    rw [show 2*(k+1)=k+2+k by omega, pow_add, pow_add]
    have hp : 1 ≤ 2^k := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem total_pairs (s t : ℕ) [NeZero t] :
    Fintype.card (Guess t × Point s t) ≤ 2^(5*t+s) := by
  rw [Fintype.card_prod, point_card]
  have h : Fintype.card (Guess t) = 3*t := by simp [Guess,Tag,ZMod.card]
  rw [h,show 5*t+s=2*t+(2*t+(s+t)) by omega,pow_add (2:ℕ) (2*t),pow_add (2:ℕ) (2*t) (s+t)]
  exact Nat.mul_le_mul (guess_size t) (Nat.mul_le_mul_right _ (guess_size t))

theorem wrong_validation (h : Point s t) :
    prob (fun F => ∃ g q, falsePass h g q F) ≤ 1/16 := by
  let p (x : Guess t × Point s t) := falsePass h x.1 x.2
  refine le_trans (prob_mono (q := fun F => ∃ x, p x F) ?_)
    (many _ (total_pairs s t) p ?_)
  · rintro F ⟨g,q,hq⟩; exact ⟨(g,q),hq⟩
  · rintro ⟨g,q⟩
    change prob (falsePass h g q) ≤ _
    by_cases hn : q = h
    · simp only [falsePass, hn, ne_eq, not_true_eq_false, false_and, prob, flag_false, avg_const]
      positivity
    let good (x : Point s t) := label q x = label h x
    have hc : prob good ≤ 5/6 := by
      have H := separated hn
      rw [prob_not good] at H
      linarith
    apply le_trans (prob_mono (q:=fun F => ∀ i, good ((F g).2.2 i)) (fun _ e => e.2))
    rw [final_block]
    exact (pow_le_pow_left₀ (prob_nonneg good) hc _).trans (tiny _)

theorem exact_recovery (h : Point s t) :
    13/16 ≤ prob (fun F => learn (labeled h F) = h) := by
  have h₁ := prob_mono (failure_cases h)
  have h₂ : prob (fun F => learn (labeled h F) ≠ h) ≤ 3/16 := by
    apply le_trans h₁
    apply le_trans (prob_or _ _)
    have h₃ := prob_or (fun F => ∃ j, missingBit h j F) (fun F => ∃ g q, falsePass h g q F)
    linarith [lost_key h, lost_bit h, wrong_validation h]
  rw [prob_not (fun F => learn (labeled h F) = h)] at h₂
  linarith

end SquareSQ
