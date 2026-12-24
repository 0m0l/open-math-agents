import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Etale.Kaehler

/-!
# MO 23448. Gauss–Manin and pullback, including the generic point

Use the characteristic-zero smooth-base setting specified in the comments.
The Katz–Oda construction uses the filtration F by number of differentials
from the base in the absolute de Rham complex. Take Čech totals for an
affine cover and its pullback. S and T below are the short exact rows
  0 → F¹/F² → F⁰/F² → F⁰/F¹ → 0
on the original and changed bases. They are complexes of k-vector spaces,
not complexes of base modules: the middle differential is only k-linear.
The connecting map from Hⁿ of the last term to Hⁿ⁺¹ of the first is ∇.
Indeed the last term is relative de Rham, and the first is relative de
Rham shifted by -1 and tensored with base one-forms, which are locally free.

Pullback preserves F since pullback carries a base differential da to
d(g*a). The induced maps on the three quotient complexes give the
commutative row morphism φ below. Thus Hⁿ(φ₃) is relative base change
and Hⁿ⁺¹(φ₁) is base change with the map on base differentials. We prove
that the actual connecting maps commute, and transport horizontal classes.
No isomorphism of the underlying cohomologies is needed for naturality.

For A integral and L its fraction field, localization is flat, so the
affine Čech computation localizes in relative cohomology. We also check
that the Kähler differential factor is literally obtained by extension
of scalars to L, with the prescribed action on da. Thus this applies
to a generic section extending to a horizontal section, even though
Spec L → Spec A need not be of finite presentation.
-/

open CategoryTheory HomologicalComplex TensorProduct

namespace OMA.S_mo_23448

abbrev Row (k : Type) [Field k] := ShortComplex (CochainComplex (ModuleCat.{0} k) ℤ)

noncomputable def connection {k : Type} [Field k] {S : Row k} (h : S.ShortExact) (n : ℤ) :
    S.X₃.homology n ⟶ S.X₁.homology (n+1) :=
  h.δ n (n+1) rfl

theorem main : ∀ (k : Type) [Field k] [CharZero k],
    (∀ (S T : Row k) (h : S.ShortExact) (h' : T.ShortExact)
      (φ : S ⟶ T) (n : ℤ),
      connection h n ≫ homologyMap φ.τ₁ (n+1) =
        homologyMap φ.τ₃ n ≫ connection h' n ∧
      ∀ (x : S.X₃.homology n) (y : T.X₃.homology n),
        homologyMap φ.τ₃ n x = y → connection h n x = 0 → connection h' n y = 0) ∧
    (∀ (A L : Type) [CommRing A] [IsDomain A] [Field L] [Algebra k A]
      [Algebra k L] [Algebra A L] [IsScalarTower k A L] [IsFractionRing A L],
      ∃ e : L ⊗[A] Ω[A⁄k] ≃ₗ[L] Ω[L⁄k],
        ∀ a : A, e (1 ⊗ₜ[A] KaehlerDifferential.D k A a) =
          KaehlerDifferential.D k L (algebraMap A L a)) := by
  sorry

end OMA.S_mo_23448
