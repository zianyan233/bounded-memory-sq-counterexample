import SquareSQ.Dimension

/-! One block for each public guess: train the small parity, decode
the message, then validate. No targets appear in the learner. -/
noncomputable section
open Finset
open scoped Classical
namespace SquareSQ

def T (s : ℕ) := 4*(s+4)
def D (t : ℕ) := 3*t*(t+4)
def V (s t : ℕ) := 4*(5*t+s+4)
def m (s t : ℕ) := 3*t*(T s + D t + V s t)

abbrev Block (s t : ℕ) (X : Type) :=
  (Fin (T s) → X) × (Fin (D t) → X) × (Fin (V s t) → X)
abbrev Stream (s t : ℕ) (X : Type) := Guess t → Block s t X
abbrev Obs (s t : ℕ) := Point s t × Bit
abbrev Rows (s : ℕ) := Fin (T s) → Word s × Bit

variable {s t : ℕ}

def guess (h : Point s t) : Guess t := (h.1,h.2.1)
def key (h : Point s t) : Word s := h.2.2.1
def msg (h : Point s t) : Word t := h.2.2.2
def read (h x : Point s t) : Obs s t := (x,label h x)
def labeled (h : Point s t) (F : Stream s t (Point s t)) : Stream s t (Obs s t) :=
  fun g => (read h ∘ (F g).1, read h ∘ (F g).2.1, read h ∘ (F g).2.2)

def equation (g : Guess t) (z : Obs s t) : Word s × Bit :=
  if z.1.1 = g.1+1 then (key z.1, z.2 + msg z.1 g.2) else (0,0)

def agrees (a : Word s) (z : Word s × Bit) : Prop := dot a z.1 = z.2
def fits (a : Word s) (R : Rows s) : Prop := ∀ i, agrees a (R i)
def recover (R : Rows s) : Word s :=
  if h : ∃ a, fits a R then Classical.choose h else 0

def hit (b : Tag) (j : Fin t) (x : Point s t) : Prop :=
  x.1 = b+2 ∧ x.2.1 = j

def write (g : Guess t) (a : Word s) (w : Word t) (z : Obs s t) : Word t :=
  fun j => if hit g.1 j z.1 then z.2 + dot a (key z.1) else w j

def decode (g : Guess t) (a : Word s) (Z : Fin (D t) → Obs s t) : Word t :=
  (List.finRange (D t)).foldl (fun w i => write g a w (Z i)) 0

def candidate (g : Guess t) (B : Block s t (Obs s t)) : Point s t :=
  let a := recover (equation g ∘ B.1)
  (g.1,g.2,a,decode g a B.2.1)

def accepts (q : Point s t) (Z : Fin (V s t) → Obs s t) : Prop :=
  ∀ k, label q (Z k).1 = (Z k).2

def advance (g : Guess t) (B : Block s t (Obs s t)) (r : Point s t) : Point s t :=
  if accepts (candidate g B) B.2.2 then candidate g B else r

def schedule (t : ℕ) : List (Guess t) := (univ : Finset (Guess t)).toList

def learn [NeZero t] (Z : Stream s t (Obs s t)) : Point s t :=
  (schedule t).foldl (fun r g => advance g (Z g) r) (0,0,0,0)

theorem valid (h x : Point s t) : agrees (key h) (equation (guess h) (read h x)) := by
  by_cases e : x.1 = h.1+1
  · have hn : x.1 ≠ h.1 := e ▸ (tag_shift h.1).1
    simp only [agrees, equation, guess, read, key, label, msg, if_neg hn, if_pos e, bit_cancel]
  · simp [agrees, equation,guess,read,e,dot]

theorem hit_label (h x : Point s t) (j : Fin t) (e : hit h.1 j x) :
    label h x + dot (key h) (key x) = msg h j := by
  obtain ⟨u,v⟩ := e
  have e₁ : x.1 ≠ h.1 := u ▸ (tag_shift h.1).2.1
  have e₂ : x.1 ≠ h.1+1 := u ▸ (tag_shift h.1).2.2
  simp only [label,key,msg,if_neg e₁,if_neg e₂,v,bit_commute]

theorem write_correct (h : Point s t) (j : Fin t) (X : Fin (D t) → Point s t)
    (I : List (Fin (D t))) (w : Word t)
    (hw : w j = msg h j ∨ ∃ i ∈ I, hit h.1 j (X i)) :
    (I.foldl (fun u i => write (guess h) (key h) u (read h (X i))) w) j = msg h j := by
  induction I generalizing w with
  | nil => simpa using hw
  | cons i I ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases e : hit h.1 j (X i)
    · left
      simpa only [write, read, guess, e, if_true] using hit_label h (X i) j e
    · simp only [write, read, guess, e,if_false]
      rcases hw with h'|⟨k,hk,hk'⟩
      · exact Or.inl h'
      · rcases List.mem_cons.mp hk with rfl|hk
        · exact (e hk').elim
        · exact Or.inr ⟨k,hk,hk'⟩

def missingKey (h : Point s t) (a : Word s) (F : Stream s t (Point s t)) : Prop :=
  a ≠ key h ∧ ∀ i, agrees a (equation (guess h) (read h ((F (guess h)).1 i)))
def missingBit (h : Point s t) (j : Fin t) (F : Stream s t (Point s t)) : Prop :=
  ∀ i, ¬ hit h.1 j ((F (guess h)).2.1 i)
def falsePass (h : Point s t) (g : Guess t) (q : Point s t) (F : Stream s t (Point s t)) : Prop :=
  q ≠ h ∧ ∀ i, label q ((F g).2.2 i) = label h ((F g).2.2 i)

theorem recover_correct (h : Point s t) (F : Stream s t (Point s t))
    (hk : ¬ ∃ a, missingKey h a F) :
    recover (equation (guess h) ∘ (labeled h F (guess h)).1) = key h := by
  let R : Rows s := equation (guess h) ∘ (labeled h F (guess h)).1
  have e : ∃ a, fits a R := ⟨key h, fun i => valid h _⟩
  change recover R = _
  rw [recover, dif_pos e]
  by_contra hn
  exact hk ⟨_, hn, Classical.choose_spec e⟩

theorem candidate_correct (h : Point s t) (F : Stream s t (Point s t))
    (hk : ¬ ∃ a, missingKey h a F) (hw : ¬ ∃ j, missingBit h j F) :
    candidate (guess h) (labeled h F (guess h)) = h := by
  have H : decode (guess h) (key h) (labeled h F (guess h)).2.1 = msg h := by
    funext j
    apply write_correct h j ((F (guess h)).2.1)
    right
    have ex : ∃ i, hit h.1 j ((F (guess h)).2.1 i) := by
      by_contra! e
      exact hw ⟨j,e⟩
    obtain ⟨i,hi⟩ := ex
    exact ⟨i,List.mem_finRange i,hi⟩
  simp only [candidate, recover_correct h F hk, H]
  rfl

theorem accepted_correct (h : Point s t) (F : Stream s t (Point s t))
    (hv : ¬ ∃ g q, falsePass h g q F) (g : Guess t) (q : Point s t)
    (e : accepts q (labeled h F g).2.2) : q = h := by
  by_contra hn
  exact hv ⟨g,q,hn,e⟩

theorem forced (h : Point s t) (F : Stream s t (Point s t))
    (hk : ¬ ∃ a, missingKey h a F) (hw : ¬ ∃ j, missingBit h j F)
    (hv : ¬ ∃ g q, falsePass h g q F)
    (I : List (Guess t)) (r : Point s t) (ok : r = h ∨ guess h ∈ I) :
    I.foldl (fun p g => advance g (labeled h F g) p) r = h := by
  induction I generalizing r with
  | nil => simpa using ok
  | cons g I ih =>
    rw [List.foldl_cons]
    apply ih
    unfold advance
    split
    next hp => exact Or.inl (accepted_correct h F hv g _ hp)
    next hp =>
      rcases ok with e|hg
      · exact Or.inl e
      · rcases List.mem_cons.mp hg with he|he
        · subst g
          rw [candidate_correct h F hk hw] at hp
          exact (hp fun _ => rfl).elim
        · exact Or.inr he

theorem failure_cases [NeZero t] (h : Point s t) (F : Stream s t (Point s t))
    (bad : learn (labeled h F) ≠ h) :
    (∃ a, missingKey h a F) ∨ (∃ j, missingBit h j F) ∨ (∃ g q, falsePass h g q F) := by
  by_contra hn
  obtain ⟨hk,hx⟩ := not_or.mp hn
  obtain ⟨hw,hv⟩ := not_or.mp hx
  apply bad
  apply forced h F hk hw hv
  right
  simp [schedule]

end SquareSQ
