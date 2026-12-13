import SquareSQ.Growth

/-! An upper bound showing why an independent subpolynomial ceiling
is a different qualitative test. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace SquareSQ

variable {s t k : ℕ} {ρ : Point s t → ℝ} {h : Fin k → Point s t}

theorem avg_finset {α β : Type} [Fintype α] (I : Finset β) (f : β → α → ℝ) :
    avg (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, avg (f i) := by
  unfold avg; rw [sum_comm,mul_sum]

theorem signed_square (b : Bit) : sign b * sign b = 1 := by
  unfold sign; split <;> norm_num

theorem gram_cap (hk : 0 < k) (hρ : avg ρ = 1)
    (hc : ∀ i j, i ≠ j → |avg (fun x => ρ x * score (h i) (h j) x)| ≤ 1/(k:ℝ))
    (I : Finset (Fin k)) :
    avg (fun x => ρ x * (∑ i ∈ I, sign (label (h i) x))^2) ≤ 2*I.card := by
  let f (i j : Fin k) (x : Point s t) := ρ x * score (h i) (h j) x
  have he : avg (fun x => ρ x * (∑ i ∈ I, sign (label (h i) x))^2) =
      ∑ i ∈ I, ∑ j ∈ I, avg (f i j) := by
    have aux (i : Fin k) : ∑ j ∈ I, avg (f i j) = avg (fun x => ∑ j ∈ I, f i j x) :=
      (avg_finset I (f i)).symm
    simp_rw [aux]
    rw [←avg_finset I (fun i x => ∑ j ∈ I, f i j x)]
    apply avg_congr
    intro x
    simp only [f,score_sign,←mul_sum,←sum_mul,sq]
  rw [he]
  have hp : (0:ℝ) < k := by positivity
  have aux (i : Fin k) : ∑ j ∈ I, avg (f i j) ≤ 2 := by
    have hj (j : Fin k) : avg (f i j) ≤ 1/(k:ℝ) + if i=j then 1 else 0 := by
      by_cases e : i = j
      · subst j
        have ha : avg (f i i) = 1 := by simp only [f,score_sign,signed_square,mul_one,hρ]
        rw [ha,if_pos rfl]
        linarith [show (0:ℝ)<1/k by positivity]
      · rw [if_neg e,add_zero]
        exact (le_abs_self _).trans (hc i j e)
    apply le_trans (sum_le_sum (s:=I) fun j _ => hj j)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]
    have cm : (I.card:ℝ) ≤ k := by exact_mod_cast ((card_le_univ I).trans_eq (Fintype.card_fin k))
    have c' : (I.card:ℝ) * (1/(k:ℝ)) ≤ 1 := by rw [←mul_div_assoc,mul_one,div_le_one hp]; exact cm
    split <;> linarith
  apply le_trans (sum_le_sum (s:=I) fun i _ => aux i)
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem bucket_cap (hk : 0 < k) (hρ : avg ρ = 1) (hn : ∀ x, 0 ≤ ρ x)
    (hc : ∀ i j, i ≠ j → |avg (fun x => ρ x * score (h i) (h j) x)| ≤ 1/(k:ℝ))
    (I : Finset (Fin k)) (E : Point s t → Prop) (r : Point s t)
    (he : ∀ x, E x → ∀ i ∈ I, label (h i) x = label r x)
    {δ : ℝ} (hp : 0 < δ) (hm : δ ≤ avg (fun x => ρ x * flag (E x))) :
    (I.card:ℝ) ≤ 2/δ := by
  have low : δ * (I.card:ℝ)^2 ≤ 2*I.card := by
    apply le_trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    apply le_trans _ (gram_cap hk hρ hc I)
    rw [mul_comm, ← avg_mul]
    apply avg_mono
    intro x
    by_cases e : E x
    · have a : ∑ i ∈ I, sign (label (h i) x) = (I.card:ℝ) * sign (label r x) := by
        rw [←nsmul_eq_mul,←sum_const]
        exact sum_congr rfl fun i hi => congrArg sign (he x e i hi)
      rw [a,mul_pow,sq (sign _),signed_square]
      simp [e,mul_comm]
    · simp only [e,flag_false,mul_zero]
      exact mul_nonneg (hn _) (sq_nonneg _)
  by_cases c : I.card = 0
  · rw [c,Nat.cast_zero]; positivity
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<I.card by positivity)
  linarith

theorem count_buckets {B : Type} [Fintype B] [DecidableEq B] (b : Fin k → B) (R : ℝ)
    (h : ∀ z, ((univ.filter (fun i => b i = z)).card : ℝ) ≤ R) :
    (k:ℝ) ≤ Fintype.card B * R := by
  have e : ∑ z, (univ.filter (fun i => b i = z)).card = k := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  have s := sum_le_sum (s:=univ) fun z _ => h z
  rw [sum_const, card_univ,nsmul_eq_mul,←Nat.cast_sum,e] at s
  exact s

/-- SQ dimension is bounded by six times the number of exposed selector
patterns times the radius, independently of the choice of reweighting. -/
theorem upper_neighborhood [NeZero t] {d : ℝ} (hρ : Close d ρ) (hQ : SQ k ρ) :
    (k:ℝ) ≤ 18*t*(2:ℝ)^s*d := by
  obtain ⟨hd,havg,hbounds⟩ := hρ
  have hp : 0 < d := by linarith
  obtain ⟨H,_,hc⟩ := hQ
  by_cases hk : 0 < k
  · let b (i : Fin k) := ((H i).1,(H i).2.1,key (H i))
    have ub (z : Tag × Fin t × Word s) :
        ((univ.filter fun i => b i = z).card : ℝ) ≤ 2/(1/(3*d)) := by
      let E (x : Point s t) := x.1 = z.1+1
      let r : Point s t := (z.1,z.2.1,z.2.2,0)
      refine bucket_cap hk havg (fun x => le_trans (by positivity) (hbounds x).1)
        hc _ E r ?_ (by positivity) ?_
      · intro x hx i hi
        have eq := (mem_filter.mp hi).2
        have e₁ : (H i).1 = z.1 := congrArg Prod.fst eq
        have e₂ : (H i).2.1 = z.2.1 := congrArg (fun u => u.2.1) eq
        have e₃ : (H i).2.2.1 = z.2.2 := congrArg (fun u => u.2.2) eq
        change x.1 = z.1+1 at hx
        simp only [r,label,e₁,e₂,e₃,hx,if_neg (tag_shift z.1).1,if_true]
      · have lo : 1/d * prob E ≤ avg (fun x => ρ x * flag (E x)) := by
          rw [prob,← avg_mul]
          exact avg_mono fun x => mul_le_mul_of_nonneg_right (hbounds x).1 (flag_nonneg _)
        have p : prob E = 1/3 := by
          unfold E
          rw [prob_fst (fun c => c = z.1+1),prob_eq_const]
          simp [Tag,ZMod.card]
        rw [p] at lo
        apply le_trans _ lo
        exact le_of_eq (by ring)
    apply le_trans (count_buckets b (2/(1/(3*d))) ub)
    simp only [Fintype.card_prod,Tag,Word,Bit,ZMod.card,Fintype.card_fin,Fintype.card_fun,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by field_simp; ring)
  · rw [Nat.eq_zero_of_not_pos hk,Nat.cast_zero]
    positivity

end SquareSQ
