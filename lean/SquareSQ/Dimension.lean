import SquareSQ.Matrix

/-! SQ dimension at the uniform law and at tilted laws. Densities are
relative to the uniform law, not point masses. -/
noncomputable section
open Finset
open scoped Classical
namespace SquareSQ

variable {s t : ℕ}

def score (h g x : Point s t) : ℝ :=
  1 - 2 * flag (label h x ≠ label g x)

def sign (b : Bit) : ℝ := if b = 0 then 1 else -1
theorem score_sign (h g x : Point s t) :
    score h g x = sign (label h x) * sign (label g x) := by
  unfold score
  generalize label h x = c
  generalize label g x = d
  have h : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases h c with hc|hc <;> rcases h d with hd|hd <;> norm_num [hc,hd,sign]

def Close (d : ℝ) (ρ : Point s t → ℝ) : Prop :=
  1 ≤ d ∧ avg ρ = 1 ∧ ∀ x, 1/d ≤ ρ x ∧ ρ x ≤ d

def SQ (k : ℕ) (ρ : Point s t → ℝ) : Prop :=
  ∃ h : Fin k → Point s t, Function.Injective h ∧
    ∀ i j, i ≠ j → |avg (fun x => ρ x * score (h i) (h j) x)| ≤ 1 / (k : ℝ)

theorem uniform_close [NeZero t] {d : ℝ} (hd : 1 ≤ d) :
    Close d (fun _ : Point s t => 1) := by
  refine ⟨hd, avg_const _, fun _ => ⟨?_,hd⟩⟩
  exact (div_le_one (by linarith)).mpr hd

theorem uniform_SQ (s t : ℕ) [NeZero t] : SQ (2^s) (fun _ : Point s t => 1) := by
  have hcard : Fintype.card (Fin (2^s)) ≤ Fintype.card (Word s) := by
    simp [Word, Bit, ZMod.card]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => (0,0,e i,0), ?_, ?_⟩
  · intro i j hij
    exact e.injective (congrArg (fun x : Point s t => x.2.2.1) hij)
  · intro i j hij
    have h : prob (fun x => label (0,0,e i,(0 : Word t)) x ≠ label (0,0,e j,(0 : Word t)) x) = 1/2 :=
      different_keys (fun eq => hij (e.injective eq))
    unfold prob at h
    simp only [one_mul,score,avg_sub,avg_const,avg_mul,h]
    norm_num

theorem avg_tag (f : Tag → ℝ) : avg f = (f 0 + f 1 + f 2)/3 := by
  have he : (univ : Finset Tag) = {0,1,2} := by decide
  have n0 : (0:Tag) ∉ ({1,2} : Finset Tag) := by decide
  have n1 : (1:Tag) ∉ ({2} : Finset Tag) := by decide
  rw [avg, he, sum_insert n0, sum_insert n1, sum_singleton]
  simp only [Tag,ZMod.card,Nat.cast_ofNat]
  ring

def weight (d : ℝ) (b : Tag) : ℝ := if b = 0 then 3-2/d else 1/d
def tilt (d : ℝ) (x : Point s t) : ℝ := weight d x.1

theorem tilt_close [NeZero t] {d : ℝ} (hd : 2 ≤ d) : Close d (tilt (s:=s) (t:=t) d) := by
  have hp : 0 < d := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [avg_prod]
    simp only [tilt, avg_const, avg_tag]
    have h : (2:Tag) ≠ 0 := by decide
    simp [weight,h]
    ring
  · intro x
    unfold tilt weight
    split
    · constructor <;> field_simp <;> nlinarith
    · exact ⟨le_rfl, by field_simp; nlinarith⟩

theorem bounded_conditional [NeZero t] (h g : Point s t) (c : Tag) :
    |avg (fun x : Body s t => score h g (c,x))| ≤ 1 := by
  have bounds (x : Body s t) : -1 ≤ score h g (c,x) ∧ score h g (c,x) ≤ 1 := by
    unfold score flag
    split <;> constructor <;> norm_num
  refine abs_le.mpr ⟨?_,?_⟩
  · exact (avg_const (α := Body s t) (-1)).symm.le.trans (avg_mono fun x => (bounds x).1)
  · exact (avg_mono fun x => (bounds x).2).trans (avg_const 1).le

theorem conditional_zero [NeZero t] {w w' : Word t} (hn : w ≠ w') :
    avg (fun x : Body s t => score (0,0,(0 : Word s),w) (0,0,0,w') (0,x)) = 0 := by
  have hc : prob (fun v => dot w v ≠ dot w' v) = 1/2 := by
    simpa only [add_zero] using affine_half hn 0 0
  have he : prob (fun x : Body s t =>
      label (0,0,0,w) (0,x) ≠ label (0,0,0,w') (0,x)) = 1/2 := by
    apply fiber_constant
    intro j
    apply fiber_constant
    intro u
    simpa only [label, if_true,ne_eq,add_right_inj] using hc
  unfold prob at he
  simp only [score, avg_sub, avg_const, avg_mul, he]
  norm_num

theorem tilted_corr [NeZero t] {w w' : Word t} (hn : w ≠ w') {d : ℝ} (hd : 0 < d) :
    |avg (fun x => tilt d x * score (0,0,(0 : Word s),w) (0,0,0,w') x)| ≤ 2/(3*d) := by
  let h : Point s t := (0,0,0,w)
  let g : Point s t := (0,0,0,w')
  let a (c : Tag) := avg fun x : Body s t => score h g (c,x)
  have h₀ : a 0 = 0 := conditional_zero hn
  have h₁ : |a 1| ≤ 1 := bounded_conditional h g _
  have h₂ : |a 2| ≤ 1 := bounded_conditional h g _
  have e : avg (fun x => tilt d x * score h g x) =
      (weight d 0*a 0 + weight d 1*a 1 + weight d 2*a 2)/3 := by
    rw [avg_prod, avg_tag]
    simp only [tilt, avg_mul,a]
  change |avg (fun x => tilt d x * score h g x)| ≤ _
  rw [e,h₀,weight,weight,weight,if_neg (show (1:Tag) ≠ 0 by decide),
    if_neg (show (2:Tag) ≠ 0 by decide),mul_zero,zero_add]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/d)]
  calc
    _ ≤ 1/d*1 + 1/d*1 := add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by ring

theorem coupled_radius (s t d : ℕ) [NeZero t] (hd : 2 ≤ d) (ht : d < 2^t) :
    ∃ ρ : Point s t → ℝ, Close d ρ ∧ SQ (d+1) ρ := by
  have hh : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hcard : Fintype.card (Fin (d+1)) ≤ Fintype.card (Word t) := by
    simpa only [Word, Bit, ZMod.card, Fintype.card_fun, Fintype.card_fin] using Nat.succ_le_of_lt ht
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨tilt d, tilt_close hh, fun i => (0,0,0,e i), ?_, ?_⟩
  · intro i j hij
    exact e.injective (congrArg (fun x : Point s t => x.2.2.2) hij)
  · intro i j hij
    apply le_trans (tilted_corr (s:=s) (w:=e i) (w':=e j) (fun h => hij (e.injective h)) hp)
    push_cast
    field_simp
    linarith

end SquareSQ
