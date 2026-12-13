import SquareSQ.Estimates

/-! One-pass state certificate. Every input symbol is consumed once in a
fixed order. The two inter-phase maps and the closing map take no input;
they can be composed into the preceding or following update. -/
noncomputable section
open Finset
open scoped Classical
namespace SquareSQ

variable {s t : ℕ} {S : Type}

structure Machine (s t : ℕ) (S : Type) where
  start : S
  train : Guess t → Fin (T s) → S → Obs s t → S
  setup : Guess t → S → S
  data : Guess t → Fin (D t) → S → Obs s t → S
  test : Guess t → Fin (V s t) → S → Obs s t → S
  close : Guess t → S → S
  result : S → Point s t

def phase {n : ℕ} (f : Fin n → S → Obs s t → S) (Z : Fin n → Obs s t) (z : S) : S :=
  (List.finRange n).foldl (fun q i => f i q (Z i)) z

def runBlock (M : Machine s t S) (g : Guess t) (B : Block s t (Obs s t)) (z : S) : S :=
  let z₁ := phase (M.train g) B.1 z
  let z₂ := phase (M.data g) B.2.1 (M.setup g z₁)
  let z₃ := phase (M.test g) B.2.2 z₂
  M.close g z₃

def run (M : Machine s t S) (Z : Stream s t (Obs s t)) : Point s t :=
  M.result ((schedule t).foldl (fun z g => runBlock M g (Z g) z) M.start)

theorem stream_length (s t : ℕ) :
    (schedule t).Nodup ∧ (∀ g, g ∈ schedule t) ∧
    (schedule t).length * ((List.finRange (T s)).length +
      (List.finRange (D t)).length + (List.finRange (V s t)).length) = m s t := by
  simp [schedule,m,Guess,Tag,ZMod.card]
  exact Finset.nodup_toList _

abbrev Store (s t : ℕ) := Point s t × Rows s × Point s t × Bool

def acceptBit (q : Point s t) (x : Obs s t) : Bool := decide (label q x.1 = x.2)

def machine (s t : ℕ) [NeZero t] : Machine s t (Store s t) where
  start := ((0,0,0,0),fun _ => (0,0),(0,0,0,0),true)
  train g i z x := (z.1,Function.update z.2.1 i (equation g x),z.2.2)
  setup g z := (z.1,z.2.1,(g.1,g.2,recover z.2.1,0),true)
  data g _ z x :=
    let q := z.2.2.1
    (z.1,z.2.1,(g.1,g.2,key q,write g (key q) (msg q) x),true)
  test _ _ z x :=
    (z.1,z.2.1,z.2.2.1,z.2.2.2 && acceptBit z.2.2.1 x)
  close _ z := (if z.2.2.2 then z.2.2.1 else z.1,z.2)
  result z := z.1

variable [NeZero t]

theorem train_cell (g : Guess t) (Z : Fin (T s) → Obs s t) (I : List (Fin (T s)))
    (i : Fin (T s)) (z : Store s t) (h : z.2.1 i = equation g (Z i) ∨ i ∈ I) :
    (I.foldl (fun p k => (machine s t).train g k p (Z k)) z).2.1 i = equation g (Z i) := by
  induction I generalizing z with
  | nil => simpa using h
  | cons k I ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases e : i = k
    · subst k
      left
      simp [machine]
    · simp only [machine,Function.update_of_ne e]
      simpa [e] using h

theorem train_keep (g : Guess t) (Z : Fin (T s) → Obs s t) (I : List (Fin (T s)))
    (z : Store s t) : (I.foldl (fun p k => (machine s t).train g k p (Z k)) z).1 = z.1 := by
  induction I generalizing z with
  | nil => rfl
  | cons i I ih => rw [List.foldl_cons,ih]; rfl

theorem setup_correct (g : Guess t) (Z : Fin (T s) → Obs s t) (z : Store s t) :
    (machine s t).setup g (phase ((machine s t).train g) Z z) =
    (z.1, equation g ∘ Z,(g.1,g.2,recover (equation g ∘ Z),0),true) := by
  have e : (phase ((machine s t).train g) Z z).2.1 = equation g ∘ Z := by
    funext i
    exact train_cell g Z _ i z (Or.inr (List.mem_finRange i))
  have h : (phase ((machine s t).train g) Z z).1 = z.1 := train_keep _ _ _ _
  change ((phase ((machine s t).train g) Z z).1,(phase ((machine s t).train g) Z z).2.1,
    (g.1,g.2,recover (phase ((machine s t).train g) Z z).2.1,0),true) = _
  rw [e,h]

theorem data_correct (g : Guess t) (Z : Fin (D t) → Obs s t) (I : List (Fin (D t)))
    (r : Point s t) (R : Rows s) (a : Word s) (w : Word t) :
    I.foldl (fun p i => (machine s t).data g i p (Z i)) (r,R,(g.1,g.2,a,w),true) =
    (r,R,(g.1,g.2,a,I.foldl (fun u i => write g a u (Z i)) w),true) := by
  induction I generalizing w with
  | nil => rfl
  | cons i I ih =>
    rw [List.foldl_cons,List.foldl_cons]
    exact ih (write g a w (Z i))

theorem test_correct (g : Guess t) (Z : Fin (V s t) → Obs s t) (I : List (Fin (V s t)))
    (r q : Point s t) (R : Rows s) (ok : Bool) :
    I.foldl (fun p i => (machine s t).test g i p (Z i)) (r,R,q,ok) =
    (r,R,q,ok && I.all (fun i => acceptBit q (Z i))) := by
  induction I generalizing ok with
  | nil => simp
  | cons i I ih =>
    rw [List.foldl_cons, List.all_cons, ← Bool.and_assoc]
    exact ih (ok && acceptBit q (Z i))

theorem block_correct (g : Guess t) (B : Block s t (Obs s t)) (z : Store s t) :
    (runBlock (machine s t) g B z).1 = advance g B z.1 := by
  have h : (List.finRange (V s t)).all (fun i => acceptBit (candidate g B) (B.2.2 i)) = true ↔
      accepts (candidate g B) B.2.2 := by simp [List.all_eq_true, accepts, acceptBit]
  unfold runBlock
  dsimp only
  rw [setup_correct]
  unfold phase
  rw [data_correct, test_correct]
  change (if (true && (List.finRange (V s t)).all
      (fun i => acceptBit (candidate g B) (B.2.2 i))) = true then candidate g B else z.1) = _
  simp only [Bool.true_and,h,advance]

theorem run_correct (Z : Stream s t (Obs s t)) : run (machine s t) Z = learn Z := by
  have e (I : List (Guess t)) (z : Store s t) :
      (I.foldl (fun p g => runBlock (machine s t) g (Z g) p) z).1 =
        I.foldl (fun p g => advance g (Z g) p) z.1 := by
    induction I generalizing z with
    | nil => rfl
    | cons g I ih => rw [List.foldl_cons,List.foldl_cons,ih,block_correct]
  exact e (schedule t) (machine s t).start

def bits (s t : ℕ) : ℕ := (3*t+s) + ((s+1)*T s + ((3*t+s)+1))

theorem store_card (s t : ℕ) [NeZero t] :
    Fintype.card (Store s t) ≤ 2^(bits s t) := by
  have hc : Fintype.card (Point s t) ≤ 2^(3*t+s) := by
    rw [point_card,show 3*t+s=2*t+(s+t) by omega,pow_add 2 (2*t)]
    exact Nat.mul_le_mul_right _ (guess_size t)
  have hr : Fintype.card (Rows s) = 2^((s+1)*T s) := by
    simp only [Rows, Word, Bit, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      pow_mul, pow_succ]
  unfold Store bits
  rw [Fintype.card_prod, Fintype.card_prod (α:=Rows s),
    Fintype.card_prod (α:=Point s t) (β:=Bool), Fintype.card_bool,hr,pow_add 2 (3*t+s),
    pow_add 2 ((s+1)*T s), pow_add 2 (3*t+s),pow_one]
  exact Nat.mul_le_mul hc (Nat.mul_le_mul le_rfl (Nat.mul_le_mul_right _ hc))

theorem one_pass (s t : ℕ) [NeZero t] :
    ∃ M : Machine s t (Store s t), Nonempty (Store s t ↪ (Fin (bits s t) → Bool)) ∧
      ∀ h : Point s t, 13/16 ≤ prob (fun F => run M (labeled h F) = h) := by
  refine ⟨machine s t,Function.Embedding.nonempty_of_card_le ?_,?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact store_card s t
  · intro h
    simp only [run_correct]
    exact exact_recovery h

end SquareSQ
