import SquareSQ.Average

/-! Three types of rows. A row and a column belong to the same alphabet. -/
noncomputable section
open Finset
namespace SquareSQ
open scoped Classical

abbrev Bit := ZMod 2
abbrev Tag := ZMod 3
abbrev Word (s : ℕ) := Fin s → Bit
abbrev Body (s t : ℕ) := Fin t × Word s × Word t
abbrev Point (s t : ℕ) := Tag × Body s t
abbrev Guess (t : ℕ) := Tag × Fin t

variable {s t : ℕ}

def dot (a u : Word s) : Bit := ∑ k, a k * u k
def oneAt (i : Fin s) : Word s := fun j => if j = i then 1 else 0
theorem dot_comm (a u : Word s) : dot a u = dot u a := by
  simp [dot, mul_comm]
@[simp] theorem dot_unit (i : Fin s) (u : Word s) : dot (oneAt i) u = u i := by
  simp [dot, oneAt]
theorem dot_add (a u v : Word s) : dot a (u+v) = dot a u + dot a v := by
  simp [dot, mul_add, sum_add_distrib]
theorem bit_cancel : ∀ a b : Bit, a + b + b = a := by decide
theorem bit_commute : ∀ a b : Bit, a + b + a = b := by decide
theorem bit_toggle : ∀ x y a b : Bit, a ≠ b → (x+a ≠ y+b ↔ ¬(x ≠ y)) := by decide

theorem point_card (s t : ℕ) : Fintype.card (Point s t) = 3*t*2^(s+t) := by
  simp only [Point, Body, Tag, Bit, Word, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, pow_add, mul_assoc]

def label (r x : Point s t) : Bit :=
  dot r.2.2.1 x.2.2.1 +
    if x.1 = r.1 then 1 + dot r.2.2.2 x.2.2.2
    else if x.1 = r.1+1 then x.2.2.2 r.2.1 else r.2.2.2 x.2.1

theorem tag_shift : ∀ b : Tag, b+1 ≠ b ∧ b+2 ≠ b ∧ b+2 ≠ b+1 := by decide
theorem tag_alternative : ∀ b c : Tag, b ≠ c → (c = b+1 ∨ b = c+1) := by decide
theorem tag_asymm : ∀ b c : Tag, c = b+1 → b ≠ c+1 := by decide

theorem symmetric (r x : Point s t) : label r x = label x r := by
  rcases r with ⟨b,i,a,w⟩
  rcases x with ⟨c,j,u,v⟩
  by_cases h : b = c
  · subst c; simp [label,dot_comm a u,dot_comm w v]
  rcases tag_alternative b c h with e|e
  · simp [label,e,dot_comm a u,(tag_shift b).1,
       (show b ≠ b+1+1 from tag_asymm b _ rfl)]
  · simp [label,e,dot_comm a u,(tag_shift c).1,
       (show c ≠ c+1+1 from tag_asymm c _ rfl)]

theorem affine_half {a a' : Word s} (ha : a ≠ a') (l r : Bit) :
    prob (fun u => dot a u + l ≠ dot a' u + r) = 1/2 := by
  have ex : ∃ k, a k ≠ a' k := by
    by_contra! he
    exact ha (funext he)
  obtain ⟨k,hk⟩ := ex
  let p := fun u => dot a u + l ≠ dot a' u + r
  let e := Equiv.addRight (oneAt k)
  have h : prob (fun u => p (e u)) = prob p := avg_equiv e (fun u => flag (p u))
  have f : prob (fun u => p (e u)) = prob (fun u => ¬ p u) := by
    apply prob_congr
    intro u
    change dot a (u + oneAt k) + l ≠ dot a' (u + oneAt k) + r ↔ _
    rw [dot_add, dot_add, dot_comm a (oneAt k), dot_comm a' (oneAt k), dot_unit,
      dot_unit, add_right_comm _ _ l, add_right_comm _ _ r]
    exact bit_toggle _ _ _ _ hk
  rw [h, prob_not p] at f
  change prob p = _
  linarith

theorem offset_half (w : Word t) (i : Fin t) :
    1/2 ≤ prob (fun v => 1 + dot w v ≠ v i) := by
  by_cases h : w = oneAt i
  · subst w
    have e : ∀ x : Bit, 1+x ≠ x := by decide
    norm_num [prob,e]
  · simpa only [dot_unit, add_zero, add_comm _ (1:Bit)] using (affine_half h 1 0).ge

theorem third [Nonempty (Body s t)] {r r' : Point s t}
    (c : Tag)
    (h : 1/2 ≤ prob (fun x : Body s t => label r (c,x) ≠ label r' (c,x))) :
    1/6 ≤ prob (fun x => label r x ≠ label r' x) := by
  have k := prob_and (fun b : Tag => b = c) (fun x : Body s t => label r (c,x) ≠ label r' (c,x))
  apply le_trans _ (prob_mono (q := fun x => label r x ≠ label r' x)
    (p := fun x : Point s t => x.1 = c ∧ label r (c,x.2) ≠ label r' (c,x.2)) ?_)
  · rw [k,prob_eq_const]
    simp only [Tag, ZMod.card, Nat.cast_ofNat]
    linarith
  · rintro ⟨b,x⟩ ⟨he,hx⟩
    change b = c at he
    subst b; exact hx

theorem fiber_constant {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (p : α × β → Prop) (r : ℝ) (h : ∀ a, prob (fun b => p (a,b)) = r) : prob p = r := by
  rw [prob, avg_prod]
  exact (avg_congr h).trans (avg_const r)

theorem key_pair {a a' : Word s} (ha : a ≠ a') (l r : Word t → Bit) :
    prob (fun x : Word s × Word t => dot a x.1 + l x.2 ≠ dot a' x.1 + r x.2) = 1/2 := by
  rw [prob, avg_prod, avg_swap]
  exact (avg_congr fun v => affine_half ha (l v) (r v)).trans (avg_const _)

theorem different_keys {r r' : Point s t} (ha : r.2.2.1 ≠ r'.2.2.1) :
    prob (fun x => label r x ≠ label r' x) = 1/2 := by
  let _ : Nonempty (Fin t) := ⟨r.2.1⟩
  apply fiber_constant
  intro c
  apply fiber_constant
  intro j
  let mask (q : Point s t) (v : Word t) :=
    if c = q.1 then 1 + dot q.2.2.2 v else if c = q.1+1 then v q.2.1 else q.2.2.2 j
  exact key_pair ha (mask r) (mask r')

theorem step_apart {b b' : Tag} (hb : b = b'+1) (i i' : Fin t)
    (a : Word s) (w w' : Word t) :
    1/6 ≤ prob (fun x => label (b,i,a,w) x ≠ label (b',i',a,w') x) := by
  let _ : Nonempty (Fin t) := ⟨i⟩
  apply third b
  have ne : b ≠ b' := hb ▸ (tag_shift b').1
  have h := offset_half w i'
  have e := prob_snd (α := Fin t) (fun x : Word s × Word t => 1 + dot w x.2 ≠ x.2 i')
  rw [prob_snd (α := Word s) (fun v => 1 + dot w v ≠ v i')] at e
  apply le_trans h
  rw [←e]
  apply prob_mono
  rintro ⟨j,u,v⟩ hv
  simpa only [label, if_true, if_neg ne, if_pos hb, ne_eq, add_right_inj] using hv

theorem separated {r r' : Point s t} (h : r ≠ r') :
    1/6 ≤ prob (fun x => label r x ≠ label r' x) := by
  by_cases ha : r.2.2.1 = r'.2.2.1
  · rcases r with ⟨b,i,a,w⟩
    rcases r' with ⟨b',i',a',w'⟩
    dsimp only at ha
    subst a'
    by_cases hb : b = b'
    · subst b'
      let _ : Nonempty (Fin t) := ⟨i⟩
      by_cases hw : w = w'
      · subst w'
        have hi : oneAt i ≠ oneAt i' := by
          have hn : i ≠ i' := by intro e; subst i'; exact h rfl
          intro e
          simpa [oneAt,hn] using congrFun e i
        apply third (b+1)
        have e := prob_snd (α := Fin t) (fun x : Word s × Word t => x.2 i ≠ x.2 i')
        rw [prob_snd (α := Word s) (fun v : Word t => v i ≠ v i')] at e
        have d : prob (fun v : Word t => v i ≠ v i') = 1/2 := by
          simpa only [dot_unit,add_zero] using affine_half hi 0 0
        rw [←d,←e]
        apply prob_mono
        rintro ⟨j,u,v⟩ hv
        simpa only [label,if_neg (tag_shift b).1,if_true,ne_eq,add_right_inj] using hv
      · apply third b
        have e := prob_snd (α := Fin t) (fun x : Word s × Word t => dot w x.2 ≠ dot w' x.2)
        rw [prob_snd (α := Word s) (fun v => dot w v ≠ dot w' v)] at e
        have d : prob (fun v => dot w v ≠ dot w' v) = 1/2 := by
          simpa only [add_zero] using affine_half hw 0 0
        rw [←d,←e]
        apply prob_mono
        rintro ⟨j,u,v⟩ hv
        simpa only [label,if_true,ne_eq,add_right_inj] using hv
    · rcases tag_alternative b b' hb with e|e
      · refine (step_apart e i' i a w' w).trans ?_
        apply prob_mono
        exact fun _ h => Ne.symm h
      · exact step_apart e i i' a w w'
  · rw [different_keys ha]; norm_num

theorem label_injective : Function.Injective (label (s:=s) (t:=t)) := by
  intro a b h
  by_contra n
  let _ : Nonempty (Fin t) := ⟨a.2.1⟩
  have l := separated n
  rw [h] at l
  norm_num [prob] at l

end SquareSQ
