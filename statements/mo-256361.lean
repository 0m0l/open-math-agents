import Mathlib

/-!
# The missing shift in the McKay adjunction (MathOverflow 256361)

Test the displayed unshifted functors for the trivial group on the affine
plane, with both inputs the structure sheaf. Its coordinate ring R is a two-variable complex polynomial ring.
The calculation works over every integral domain R.
Using differences of the two pairs of coordinates, the product has ring
S = R[u,v] and the diagonal map is restriction u=v=0. Both projections
on the diagonal are identities. Thus the first transform gives R, and
the left Hom is R. The other transform uses RHom over S from the diagonal
to S. Pushforward along an affine projection is restriction of scalars.

The first three assertions verify the free Koszul resolution of the diagonal.
Dualizing transposes its differentials: H⁰ is a kernel, H¹ vanishes by the
displayed exactness, and H² is R by the same augmentation and its kernel.
The right Hom from free R is exactly H⁰, since the dual complex starts in
degree zero. The final assertion rules out even a bijection of Hom sets.
Thus triviality of the canonical line does not remove the missing [2] shift.
-/

namespace OMA.S_mo_256361

open Polynomial

abbrev S (R : Type) [CommRing R] := Polynomial (Polynomial R)

noncomputable def u {R : Type} [CommRing R] : S R := C X
noncomputable def v {R : Type} [CommRing R] : S R := X

noncomputable def diag {R : Type} [CommRing R] (f : S R) : R := (f.coeff 0).coeff 0

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R],
    Function.Surjective (diag (R := R)) ∧
    (∀ f : S R, diag f = 0 ↔ ∃ a b : S R, f = u * a + v * b) ∧
    (∀ a b : S R, u * a + v * b = 0 ↔ ∃ t : S R, a = -v * t ∧ b = u * t) ∧
    Function.Injective (fun t : S R => (-v * t, u * t)) ∧
    (∀ a b : S R, -v * a + u * b = 0 ↔ ∃ t : S R, a = u * t ∧ b = v * t) ∧
    ¬ Nonempty (R ≃ {t : S R // u * t = 0 ∧ v * t = 0}) := by
  sorry

end OMA.S_mo_256361
