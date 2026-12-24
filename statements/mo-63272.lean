import Mathlib
/-! # Which connections annihilate the curvature of a given connection?
https://mathoverflow.net/questions/63272

In a gauge the difference of two connections is an adjoint-valued one-form.
`cyc` is the bracket-wedge of such a form with a curvature two-form (evaluated
on three tangent vectors in cyclic order). We use the tensorial model: `C`
is the real vector space of adjoint-valued one-forms, `T` the torsor of
connections, and `H` the space of adjoint-valued three-forms. The change-of-
connection formula and the given Bianchi identity are explicit hypotheses.
-/
namespace OMA.S_mo_63272
variable {C T H : Type*} [AddCommGroup C] [Module ℝ C] [AddTorsor C T]
  [AddCommGroup H] [Module ℝ H]
/-- Evaluation of the bracket-wedge at a point, in a local frame. -/
def cyc {L V : Type*} [LieRing L] (a : V → L) (F : V → V → L) (x y z : V) : L :=
  ⁅a x, F y z⁆ + ⁅a y, F z x⁆ + ⁅a z, F x y⁆

theorem main : ∀ (A : T) (dF : T → H) (wedgeF : C →ₗ[ℝ] H),
  dF A = 0 → (∀ B a, dF (a +ᵥ B) = dF B + wedgeF a) →
  {B | dF B = 0} = (fun a : C => a +ᵥ A) '' (wedgeF.ker : Set C) ∧
  (wedgeF = 0 → {B | dF B = 0} = Set.univ) ∧
  (∀ a : C, a ∈ wedgeF.ker → a ≠ 0 →
    Function.Injective (fun t : ℝ => (t • a) +ᵥ A) ∧ ∀ t : ℝ, dF ((t • a) +ᵥ A) = 0) ∧
  (∀ (L V : Type*) [LieRing L] (a : V → L) (x y z : V), cyc a (fun _ _ => 0) x y z = 0) := by sorry
end OMA.S_mo_63272
