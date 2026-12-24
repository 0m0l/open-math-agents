import OMAStatements.S_oeis_a171110
import Mathlib

-- Problem: oeis-a171110
-- Upstream: https://oeis.org/A171110
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_oeis_a171110
open OMA.S_oeis_a171110

def forceN (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.casesOn n (f 0) (fun k => f (Nat.succ k))

theorem forceN_eq (n : ℕ) (f : ℕ → ℕ) : forceN n f = f n := by
  cases n <;> rfl

def forceL (l : Contacts) : (Contacts → ℕ) → ℕ :=
  List.rec (motive := fun _ => (Contacts → ℕ) → ℕ)
    (fun f => f []) (fun a _ ih f => forceN a fun x => ih fun xs => f (x :: xs)) l

theorem forceL_eq (l : Contacts) (f : Contacts → ℕ) : forceL l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a t ih =>
    change forceN a (fun x => forceL t fun xs => f (x :: xs)) = _
    rw [forceN_eq, ih]

def norm (s : RelativeInput) (f : RelativeInput → ℕ) :=
  forceN s.degree fun d => forceL s.fixed fun a => forceL s.free fun b => f ⟨d,a,b⟩

theorem norm_eq (s : RelativeInput) (f : RelativeInput → ℕ) : norm s f = f s := by
  simp only [norm, forceN_eq, forceL_eq]

def rel (r : ℕ) : RelativeInput → ℕ :=
  Nat.rec (motive := fun _ => RelativeInput → ℕ)
    (fun s => if s.degree = 0 then 1 else 0)
    (fun i ih s => if rangeOK (i+1) s then
      ((relativeTerms s).map fun (m, t) => m * norm t ih).sum else 0) r

theorem rel_eq (r : ℕ) : rel r = relative r := by
  induction r with
  | zero => funext s; rw [relative]; rfl
  | succ r ih =>
    funext s
    rw [relative]
    change (if rangeOK (r+1) s then
      ((relativeTerms s).map fun (m, t) => m * norm t (rel r)).sum else 0) = _
    simp only [norm_eq, ih]

def tot (d r : ℕ) := forceN r fun j => forceN d fun i => rel j (absoluteInput i)

theorem tot_eq (d r : ℕ) : tot d r = total d r := by
  simp only [tot, forceN_eq, rel_eq, total]

def irr (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ ih d r =>
      if r = 0 then 0
      else
        tot d r - ((properSplits d r).map fun (i, j) =>
          let other := tot (d - (i.val + 1)) (r - (j.val + 1))
          if other = 0 then 0
          else choose (r - 1) j.val *
            (forceN (i.val + 1) fun x => forceN (j.val + 1) (ih x)) * other).sum) fuel

theorem irr_eq (fuel d r : ℕ) (h : d < fuel) : irr fuel d r = irreducible d r := by
  induction fuel generalizing d r with
  | zero => omega
  | succ n ih =>
    have step (i : Fin (d - 1)) (j : Fin (r - 1)) :
        irr n (i.val + 1) (j.val + 1) = irreducible (i.val + 1) (j.val + 1) :=
      ih _ _ (by omega)
    rw [irreducible]
    change (if r = 0 then 0 else
        tot d r - ((properSplits d r).map fun (i, j) =>
          let other := tot (d - (i.val + 1)) (r - (j.val + 1))
          if other = 0 then 0
          else choose (r - 1) j.val *
            (forceN (i.val + 1) fun x => forceN (j.val + 1) (irr n x)) * other).sum) = _
    simp only [forceN_eq, tot_eq, step]

theorem eval_eq (d : ℕ) : a171110 d = irr (d+1) d (3*d+1) :=
  (irr_eq _ _ _ (Nat.lt_succ_self d)).symm

end OMA.Aux_oeis_a171110

theorem OMA.solution : type_of% @OMA.S_oeis_a171110.main := by
  simp only [OMA.Aux_oeis_a171110.eval_eq]
  decide +kernel
