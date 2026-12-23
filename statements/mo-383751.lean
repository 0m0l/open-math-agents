import Mathlib
/-! # When is the relative dualizing sheaf trivializable?
https://mathoverflow.net/questions/383751
-/
namespace OMA.S_mo_383751
universe u v
/-- For an affine finite morphism the right adjoint is coinduction. Its value on the base ring is the linear dual, with action by precomposition with multiplication. -/
def trivializes {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
    (l : B →ₗ[R] R) : Prop := Function.Bijective (fun b : B => l.comp (Algebra.lmul R B b))
theorem main : (∀ (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K], ∃ l : K →ₗ[F] F, trivializes l) ∧
    (∀ (R : Type u) (B : Type v) [CommRing R] [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Free R B],
    (∃ l : B →ₗ[R] R, (∀ b, l b = Algebra.norm R b) ∧ trivializes l) ↔ Function.Bijective (algebraMap R B)) := by sorry
end OMA.S_mo_383751
