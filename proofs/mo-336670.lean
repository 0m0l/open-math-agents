import OMAStatements.S_mo_336670
import Mathlib

-- Problem: mo-336670
-- Upstream: https://mathoverflow.net/questions/336670
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_336670
open OMA.S_mo_336670

theorem rigid (E : ExactCat) (f : QMor E E.zero E.zero) :
    f = qMonoZero E E.zero := by
  rcases f with ⟨m, k, c, e, i⟩
  obtain ⟨rfl, rfl⟩ := E.ses_zero_zero _ _ i
  obtain ⟨rfl, _⟩ := E.ses_zero_zero _ _ e
  rfl

theorem mapped {V M : ExactCat} (ι : ExactFunctor V M)
    (X : M.Obj) (res : FiniteResolution ι X) :
    K0.map ι (resolutionEuler res) = K0.of X := by
  induction res with
  | base P => rfl
  | @step K P X A hp h _ ih =>
    have compat (y : K0 V) :
        K0.map ι (K0.sub (K0.of A) y) =
        K0.sub (K0.of (ι.obj A)) (K0.map ι y) := by
      induction y using Quot.ind with
      | _ l => simp [K0.map, K0.sub, K0.add, K0.of, K0.neg, signedNeg, Function.comp_def] <;> rfl
    rw [resolutionEuler, compat, ih, ← hp]
    have s : K0Rel M [(P, true)] [(X, true), (K, true)] :=
      .trans (.ses_rel h) (.swap _ _)
    exact Quot.sound (K0Rel.trans (K0Rel.app_right [(K, false)] s)
      (K0Rel.app_left [(X, true)] (K0Rel.cancel K)))

theorem evaluate {V M : ExactCat} (ι : ExactFunctor V M)
    (rk : AdditiveInvariant M) (y : K0 V) :
    K0.evalInvariant (pullInvariant ι rk) y = K0.evalInvariant rk (K0.map ι y) := by
  induction y using Quot.ind with
  | _ l =>
    change evalSignedSum (pullInvariant ι rk) l =
      evalSignedSum rk (l.map (fun p => (ι.obj p.1, p.2)))
    induction l with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨a, b⟩
      cases b <;> simp only [List.map_cons, evalSignedSum, ih] <;> rfl

theorem obstruction (M V : ExactCat) (r : QMap M V) (inv : M.Obj → K0 V)
    (T : M.Obj) (h : IsK0Compatible r inv) (ht : r.obj T = V.zero) :
    inv T = K0.zero V := by
  rw [← h T]
  suffices ∀ f g : QMor V (r.obj M.zero) (r.obj T),
      K0.sub (qWeight f) (qWeight g) = K0.zero V from this _ _
  rw [r.map_zero, ht]
  intro f g
  rw [rigid V f, rigid V g]
  exact Quot.sound (K0Rel.cancel V.zero)

def model : ExactCat where
  Obj := Nat
  zero := 0
  SES a b c := b = a + c
  ses_zero_left := fun x => (Nat.zero_add x).symm
  ses_zero_right := fun _ => rfl
  ses_zero_zero := by intros; omega

def incl : ExactFunctor model model where
  obj := id
  map_zero := rfl
  map_ses := fun h => h

def rankZero : AdditiveInvariant model where
  val := fun _ => 0
  val_zero := rfl
  val_ses := fun _ => rfl

def degree : AdditiveInvariant model where
  val := Int.ofNat
  val_zero := rfl
  val_ses := by
    intro a b c h
    change b = Nat.add a c at h
    rw [h]
    rfl

end OMA.Aux_mo_336670

open OMA.S_mo_336670 OMA.Aux_mo_336670

theorem OMA.solution : type_of% @OMA.S_mo_336670.main := by
  refine ⟨fun E f g => (rigid E f).trans (rigid E g).symm, ?_, obstruction, ?_⟩
  · intro V M ι rk X res
    refine ⟨mapped ι X res, ?_⟩
    rw [evaluate, mapped]
    exact Int.add_zero (rk.val X)
  · let t : model.Obj := (1 : Nat)
    let res : FiniteResolution incl t := .base t
    have hn : resolutionEuler res ≠ K0.zero model := by
      intro h
      have he := congrArg (K0.evalInvariant degree) h
      change (1 : Int) = 0 at he
      omega
    refine ⟨model, model, incl, rankZero, t, res, fun x => ⟨.base x⟩, rfl, rfl, hn, ?_⟩
    intro r inv h hi ht
    exact hn (hi.symm.trans (obstruction model model r inv t h ht))
