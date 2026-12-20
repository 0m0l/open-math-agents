import OMAStatements.S_mo_422515
import Mathlib

-- Problem: mo-422515
-- Upstream: https://mathoverflow.net/questions/422515
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_422515
open OMA.S_mo_422515
variable {D : Type} {M : Arithmetic D}

lemma inj (h : Peano M) : Function.Injective (numeral M) := by
  intro a b e
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact (h.2.1 _ e.symm).elim
  | succ a ih =>
    cases b with
    | zero => exact (h.2.1 _ e).elim
    | succ b => exact congrArg Nat.succ (ih (h.1 e))

lemma onto (h : Peano M) : Function.Surjective (numeral M) := by
  apply h.2.2.2.2.2.2 (fun x => ∃ n, numeral M n = x)
  · exact ⟨0, rfl⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨n+1, rfl⟩

lemma plus (h : Peano M) (a b : ℕ) :
    M.add (numeral M a) (numeral M b) = numeral M (a+b) := by
  induction b with
  | zero => exact h.2.2.1 _
  | succ b ih =>
    rw [numeral, h.2.2.2.1, ih]
    rfl

lemma times (h : Peano M) (a b : ℕ) :
    M.mul (numeral M a) (numeral M b) = numeral M (a*b) := by
  induction b with
  | zero => exact h.2.2.2.2.1 _
  | succ b ih =>
    rw [numeral, h.2.2.2.2.2.1, ih, plus h, Nat.mul_succ]

lemma transfer (h : Peano M) (p : Formula)
    (x : ℕ → ℕ) (y : ℕ → D) (X : ℕ → ℕ → Prop) (Y : ℕ → D → Prop)
    (hx : ∀ i, y i = numeral M (x i))
    (hX : ∀ i n, Y i (numeral M n) ↔ X i n) :
    holds M p y Y ↔ holds standard p x X := by
  induction p generalizing x y X Y with
  | falsum => simp only [holds]
  | eq i j => rw [holds, holds, hx, hx, (inj h).eq_iff]
  | zero i =>
    rw [holds, holds, hx]
    exact (inj h).eq_iff (a := x i) (b := 0)
  | succ i j =>
    rw [holds, holds, hx, hx]
    change numeral M (x i + 1) = numeral M (x j) ↔ x i + 1 = x j
    exact (inj h).eq_iff
  | add i j k =>
    simp only [holds, hx, plus h, (inj h).eq_iff]
    rfl
  | mul i j k =>
    simp only [holds, hx, times h, (inj h).eq_iff]
    rfl
  | mem i j => rw [holds, holds, hx, hX]
  | imp p q hp hq => rw [holds, holds, hp x y X Y hx hX, hq x y X Y hx hX]
  | allNum i p ih =>
    rw [holds, holds, (onto h).forall]
    apply forall_congr'
    intro a
    refine ih _ _ _ _ ?_ hX
    intro j
    by_cases e : j = i <;> simp [e, hx]
  | allSet i p ih =>
    rw [holds, holds]
    have step (P : D → Prop) (Q : ℕ → Prop)
        (e : ∀ n, P (numeral M n) ↔ Q n) :
        holds M p y (Function.update Y i P) ↔
          holds standard p x (Function.update X i Q) := by
      refine ih _ _ _ _ hx ?_
      intro j n
      by_cases hj : j = i <;> simp [hj, hX, e]
    constructor
    · intro f Q
      let P := fun d => ∃ n, numeral M n = d ∧ Q n
      exact (step P Q (by simp [P, (inj h).eq_iff])).mp (f P)
    · intro f P
      exact (step P (fun n => P (numeral M n)) (fun _ => Iff.rfl)).mpr (f _)

end OMA.Aux_mo_422515

open OMA.S_mo_422515 OMA.Aux_mo_422515 in
theorem OMA.solution : type_of% @OMA.S_mo_422515.main := by
  intro p n
  constructor
  · intro f
    have hs : Peano standard :=
      ⟨fun _ _ e => Nat.succ.inj e, Nat.succ_ne_zero, Nat.add_zero, Nat.add_succ,
        Nat.mul_zero, Nat.mul_succ, fun P z s a => Nat.rec (motive := P) z s a⟩
    have en : numeral standard n = n := by
      clear f
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg Nat.succ ih
    simpa only [en] using f ℕ standard hs
  · intro f D M h
    exact (transfer h p (fun _ => n) (fun _ => numeral M n)
      (fun _ _ => False) (fun _ _ => False) (fun _ => rfl) (fun _ _ => Iff.rfl)).mpr f
