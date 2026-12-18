import OMAStatements.S_mo_319665
import Mathlib

/-!
The statement is false. Take k = ℚ, M = the dual numbers over ℚ and F = evaluation at ε
(as a monoid hom). The first component of F p is the evaluation of p at 0, and an element of
the dual numbers is a unit iff its first component is, so the unit condition holds. If F factored
as G ∘ eval 0 then F X = G 0 = F 0, i.e. ε = 0, which is false since the second component of ε is 1.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319665.main) := by
  intro h
  have key : ∀ p : Polynomial ℚ,
      (Polynomial.aeval (DualNumber.eps : DualNumber ℚ) p).fst = p.eval 0 := by
    intro p
    have h1 := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom ℚ ℚ ℚ)
      (DualNumber.eps : DualNumber ℚ) p
    rw [TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fstHom_apply, DualNumber.fst_eps] at h1
    rw [← h1]
    exact congrFun (Polynomial.coe_aeval_eq_eval 0) p
  let F : Polynomial ℚ →* DualNumber ℚ :=
    (Polynomial.aeval (DualNumber.eps : DualNumber ℚ)).toRingHom.toMonoidHom
  have hF : ∀ p, F p = Polynomial.aeval (DualNumber.eps : DualNumber ℚ) p := fun _ => rfl
  have hU : ∀ p : Polynomial ℚ, IsUnit (Polynomial.eval 0 p) → IsUnit (F p) := by
    intro p hp
    rw [hF, TrivSqZeroExt.isUnit_iff_isUnit_fst, key]
    exact hp
  obtain ⟨G, hG⟩ := h ℚ (DualNumber ℚ) F hU
  have h1 := DFunLike.congr_fun hG Polynomial.X
  have h0 := DFunLike.congr_fun hG 0
  change G (Polynomial.eval 0 Polynomial.X) =
    Polynomial.aeval (DualNumber.eps : DualNumber ℚ) Polynomial.X at h1
  change G (Polynomial.eval 0 0) = Polynomial.aeval (DualNumber.eps : DualNumber ℚ) 0 at h0
  rw [Polynomial.eval_X, Polynomial.aeval_X] at h1
  rw [Polynomial.eval_zero, map_zero (Polynomial.aeval (DualNumber.eps : DualNumber ℚ))] at h0
  have h3 : (DualNumber.eps : DualNumber ℚ) = 0 := h1.symm.trans h0
  have h2 := congrArg TrivSqZeroExt.snd h3
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h2
  exact one_ne_zero h2
