import SquareSQ.Storage
import Mathlib.Data.Nat.Log

/-! Exact asymptotic separation. The exponents in the resource conditions
can be made smaller than every positive reciprocal integer. -/
noncomputable section
open Filter
namespace SquareSQ

def N (s : ℕ) := Fintype.card (Point s (s^2))
def accuracyDen (s : ℕ) := s^2 + 4

def Small (u size : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ s in atTop, (u s)^k ≤ size s

def Thin (u size : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ s in atTop, k * u s ≤ (Nat.log 2 (size s))^2

theorem dominates (C d : ℕ) : ∀ᶠ s : ℕ in atTop, C*s^d < 2^s := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (show (1:ℝ)<2 by norm_num)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / ((C:ℝ)+1) by positivity))
  filter_upwards [h] with s hs
  change (s:ℝ)^d / 2^s < 1 / ((C:ℝ)+1) at hs
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hs
  have h' : (C:ℝ) * (s:ℝ)^d < 2^s := by nlinarith [show (0:ℝ) ≤ (s:ℝ)^d by positivity]
  exact_mod_cast h'

theorem size_bounds {s : ℕ} (hs : 1 ≤ s) : 2^(s^2) ≤ N s ∧ N s ≤ 2^(4*s^2) := by
  have ht : 0 < s^2 := by positivity
  let _ : NeZero (s^2) := ⟨ht.ne'⟩
  unfold N
  rw [point_card]
  constructor
  · have hl : 2^(s^2) ≤ 2^(s+s^2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact hl.trans (Nat.le_mul_of_pos_left _ (by positivity))
  · calc
      _ ≤ 2^(2*s^2) * 2^(s+s^2) := Nat.mul_le_mul_right _ (guess_size (s^2))
      _ ≤ 2^(4*s^2) := by rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith

theorem sample_bound {s : ℕ} (hs : 1 ≤ s) : m s (s^2) ≤ 225 * s^6 := by
  have h₂ : s^2 ≤ s^6 := Nat.pow_le_pow_right hs (by decide)
  have h₃ : s^3 ≤ s^6 := Nat.pow_le_pow_right hs (by decide)
  have h₄ : s^4 ≤ s^6 := Nat.pow_le_pow_right hs (by decide)
  have he : m s (s^2) = 9*s^6 + 96*s^4 + 24*s^3 + 96*s^2 := by unfold m D V T; ring
  rw [he]
  omega

theorem bit_bound {s : ℕ} (hs : 1 ≤ s) : bits s (s^2) ≤ 49 * s^2 := by
  unfold bits T
  nlinarith

theorem small_sample : Small (fun s => m s (s^2)) N := by
  intro k
  filter_upwards [eventually_ge_atTop 1, dominates (225^k) (6*k)] with s hs h
  calc
    _ ≤ (225*s^6)^k := Nat.pow_le_pow_left (sample_bound hs) k
    _ ≤ 2^s := by rw [mul_pow,←pow_mul]; exact h.le
    _ ≤ 2^(s^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ N s := (size_bounds hs).1

theorem thin_memory : Thin (fun s => bits s (s^2)) N := by
  intro k
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (k*49)] with s hs hk
  calc
    k * bits s (s^2) ≤ k * (49*s^2) := Nat.mul_le_mul_left _ (bit_bound hs)
    _ ≤ (s^2)^2 := by rw [←mul_assoc, sq (s^2)]; exact Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_log_of_pow_le (by decide : 1 < 2) (size_bounds hs).1) _

theorem poly_gap (C d : ℕ) : ∀ᶠ s : ℕ in atTop, C*(accuracyDen s)^d < 2^s := by
  filter_upwards [eventually_ge_atTop 1, dominates (C*5^d) (2*d)] with s hs hh
  have le : accuracyDen s ≤ 5*s^2 := by unfold accuracyDen; nlinarith
  calc
    C*(accuracyDen s)^d ≤ C*(5*s^2)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ < 2^s := by rw [mul_pow,←pow_mul,←mul_assoc]; exact hh

/-- The right hand side fails at the centre, for every radius and
every polynomial in the inverse error. The centre is a valid nearby
law independently of all constants in the radius. -/
theorem violates_neighborhood (C d : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ radius : ℝ, 1 ≤ radius →
      ∃ ρ : Point s (s^2) → ℝ, Close radius ρ ∧
        ∃ n : ℕ, C*(accuracyDen s)^d < n ∧ SQ n ρ := by
  filter_upwards [eventually_ge_atTop 1,poly_gap C d] with s hs h
  intro radius hr
  let _ : NeZero (s^2) := ⟨by positivity⟩
  exact ⟨fun _ => 1, uniform_close hr, 2^s, h, uniform_SQ _ _⟩

/-- Even replacing the polynomial by a subpolynomial integer d and tying
the comparison radius to the very same d cannot restore necessity. -/
theorem violates_coupled {d : ℕ → ℕ} (hd : Small d N) :
    ∀ᶠ s : ℕ in atTop, 1 ≤ d s →
      ∃ ρ : Point s (s^2) → ℝ, Close (d s) ρ ∧ ∃ n, d s < n ∧ SQ n ρ := by
  filter_upwards [eventually_ge_atTop 1,hd 5] with s hs h
  intro h₀
  let _ : NeZero (s^2) := ⟨by positivity⟩
  by_cases h₂ : 2 ≤ d s
  · have he : d s < 2^(s^2) := by
      by_contra! hn
      have a := Nat.pow_le_pow_left hn 5
      rw [←pow_mul] at a
      have b : 2^(4*s^2) < 2^(s^2*5) :=
        Nat.pow_lt_pow_right (by decide) (by nlinarith)
      exact (not_le.mpr b) (a.trans (h.trans (size_bounds hs).2))
    obtain ⟨ρ, hρ, lo⟩ := coupled_radius s (s^2) (d s) h₂ he
    exact ⟨ρ,hρ, d s+1,Nat.lt_succ_self _,lo⟩
  · have he : d s = 1 := by omega
    rw [he]
    exact ⟨fun _ => 1, uniform_close (by norm_num), 2^s,
      one_lt_pow₀ (by decide) (by omega), uniform_SQ _ _⟩

def LearnableFamily : Prop :=
  Small (fun s => m s (s^2)) N ∧ Thin (fun s => bits s (s^2)) N ∧
  ∀ s : ℕ, 1 ≤ s →
    ∃ M : Machine s (s^2) (Store s (s^2)),
      Nonempty (Store s (s^2) ↪ (Fin (bits s (s^2)) → Bool)) ∧
      ∀ h : Point s (s^2), 13/16 ≤ prob (fun F => run M (labeled h F) = h)

theorem separation :
    LearnableFamily ∧
    ∀ C d : ℕ, ∀ᶠ s : ℕ in atTop, ∀ radius : ℝ, 1 ≤ radius →
      ∃ ρ : Point s (s^2) → ℝ, Close radius ρ ∧
        ∃ n : ℕ, C*(accuracyDen s)^d < n ∧ SQ n ρ := by
  refine ⟨⟨small_sample,thin_memory,?_⟩, violates_neighborhood⟩
  intro s hs
  let _ : NeZero (s^2) := ⟨by positivity⟩
  exact one_pass _ _

end SquareSQ
