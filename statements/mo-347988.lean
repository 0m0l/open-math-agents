import Mathlib
/-! # Pushforward of functions on a frame bundle
https://mathoverflow.net/questions/347988

On the trivial RM line over Spec ℚ the underlying affine space has polynomial
coordinates in a basis of F. Its frame locus is the principal open of the
norm (the determinant of multiplication by the universal element). The proposed
finite-coordinate polynomial algebra cannot equal the localization at the norm.
-/
namespace OMA.S_mo_347988
open MvPolynomial Matrix
noncomputable def normForm (F : Type) [Field F] [NumberField F] {d : ℕ}
    (b : Module.Basis (Fin d) ℚ F) : MvPolynomial (Fin d) ℚ :=
  Matrix.det (fun i j => ∑ k, C (b.repr (b k * b j) i) * X k)
theorem main : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (d : ℕ) (_ : 2 ≤ d) (b : Module.Basis (Fin d) ℚ F),
    ¬ Function.Surjective (algebraMap (MvPolynomial (Fin d) ℚ)
      (Localization.Away (normForm F b))) := by sorry
end OMA.S_mo_347988
