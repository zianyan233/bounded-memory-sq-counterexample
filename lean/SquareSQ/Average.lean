import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Uniform probability on finite alphabets and their iid powers. -/
noncomputable section
open Finset
namespace SquareSQ
open scoped Classical

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

def flag (p : Prop) : ℝ := if p then 1 else 0
def prob {α : Type} [Fintype α] (p : α → Prop) : ℝ := avg fun x => flag (p x)

variable {α β : Type} [Fintype α] [Fintype β]

theorem avg_congr {f g : α → ℝ} (h : ∀ x, f x = g x) : avg f = avg g := by
  rw [funext h]

theorem avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h i)) (by positivity)

@[simp] theorem avg_const [Nonempty α] (a : ℝ) : avg (fun _ : α => a) = a := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp only [avg, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

theorem avg_add (f g : α → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, mul_add]

theorem avg_sub (f g : α → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, mul_sub]

theorem avg_mul (a : ℝ) (f : α → ℝ) :
    avg (fun x => a * f x) = a * avg f := by
  simp only [avg, ← mul_sum]
  ring

theorem avg_sum (f : β → α → ℝ) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  unfold avg
  rw [sum_comm, mul_sum]

theorem avg_equiv (e : α ≃ β) (f : β → ℝ) : avg (fun x => f (e x)) = avg f := by
  rw [avg, avg, Fintype.card_congr e, Equiv.sum_comp e f]

theorem avg_prod (f : α × β → ℝ) :
    avg f = avg (fun a : α => avg fun b : β => f (a,b)) := by
  rw [avg, avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [avg, ← mul_sum, mul_inv_rev]
  ring

theorem avg_swap (f : α → β → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg, ← mul_sum]
  rw [sum_comm]
  ring

@[simp] theorem flag_true : flag True = 1 := if_pos trivial
@[simp] theorem flag_false : flag False = 0 := if_neg id
theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num

theorem prob_mono {p q : α → Prop} (h : ∀ x, p x → q x) : prob p ≤ prob q := by
  apply avg_mono
  intro x
  by_cases u : p x
  · simp [u,h x u]
  · simpa [u] using flag_nonneg (q x)

theorem prob_congr {p q : α → Prop} (h : ∀ x, p x ↔ q x) : prob p = prob q :=
  le_antisymm (prob_mono fun x => (h x).mp) (prob_mono fun x => (h x).mpr)

theorem prob_not [Nonempty α] (p : α → Prop) :
    prob (fun x => ¬ p x) = 1 - prob p := by
  have h : ∀ x, flag (¬p x) = 1 - flag (p x) := by intro x; by_cases h : p x <;> simp [h]
  rw [prob, prob, avg_congr h, avg_sub, avg_const]

theorem prob_union (p : β → α → Prop) :
    prob (fun x => ∃ i, p i x) ≤ ∑ i, prob (p i) := by
  unfold prob
  rw [← avg_sum]
  apply avg_mono
  intro x
  by_cases h : ∃ i, p i x
  · obtain ⟨i,hi⟩ := h
    have k := single_le_sum (f := fun j => flag (p j x)) (fun j _ => flag_nonneg _) (mem_univ i)
    simpa [hi,show ∃ j, p j x from ⟨i,hi⟩] using k
  · simpa [h] using (sum_nonneg (s := univ) (f := fun j => flag (p j x)) (fun _ _ => flag_nonneg _))

theorem prob_or (p q : α → Prop) : prob (fun x => p x ∨ q x) ≤ prob p + prob q := by
  unfold prob
  rw [← avg_add]
  apply avg_mono
  intro x
  by_cases hp : p x <;> by_cases hq : q x <;> norm_num [hp,hq]

theorem prob_eq_const (a : α) : prob (fun x => x = a) = (Fintype.card α : ℝ)⁻¹ := by
  simp [prob, avg, flag]

theorem prob_one_coord [Nonempty β] [DecidableEq α] (a : α) (p : β → Prop) :
    prob (fun f : α → β => p (f a)) = prob p := by
  have e := avg_equiv (Equiv.funSplitAt a β) (fun w => flag (p w.1))
  rw [avg_prod (fun w : β × ({j // j ≠ a} → β) => flag (p w.1))] at e
  simp only [avg_const] at e
  exact e

theorem prob_all (n : ℕ) (p : α → Prop) :
    prob (fun f : Fin n → α => ∀ i, p (f i)) = (prob p)^n := by
  unfold prob avg
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow, mul_pow, Fintype.sum_pow]
  congr 1
  apply sum_congr rfl
  intro f _
  dsimp only
  by_cases h : ∀ i, p (f i)
  · simp [h]
  · rw [show flag (∀ i, p (f i)) = 0 by simp [h]]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem prob_fst [Nonempty β] (p : α → Prop) :
    prob (fun x : α × β => p x.1) = prob p := by
  rw [prob, avg_prod]
  simp [prob]

theorem prob_snd [Nonempty α] (p : β → Prop) :
    prob (fun x : α × β => p x.2) = prob p := by
  rw [prob, avg_prod]
  simp [prob]

theorem prob_nonneg (p : α → Prop) : 0 ≤ prob p :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => flag_nonneg _)

theorem prob_and (p : α → Prop) (q : β → Prop) :
    prob (fun x : α × β => p x.1 ∧ q x.2) = prob p * prob q := by
  unfold prob
  rw [avg_prod]
  have hp : ∀ a b, flag (p a ∧ q b) = flag (p a) * flag (q b) := by
    intro a b; by_cases h : p a <;> simp [h]
  simp only [hp, avg_mul]
  rw [mul_comm, ← avg_mul]
  apply avg_congr
  intro a
  ring
end SquareSQ
