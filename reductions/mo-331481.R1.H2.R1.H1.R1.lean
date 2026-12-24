import OMAReductions.R_mo_331481_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_331481_R1_H2_R1_H1_R1

open CategoryTheory AlgebraicGeometry OMA.S_mo_331481

/-- Finite generation of the Neron-Severi quotient (theorem of the base).
There is a finitely generated quotient `q : P →+ A` of `P = H^1` of the units sheaf of a
smooth projective integral variety over a `p`-adic field whose kernel is exactly the
prime-to-`p` divisible hull of `P`, namely the elements that are infinitely `l`-divisible
for every prime `l ≠ p`. For `P = Pic(X)` the quotient is the Neron-Severi group plus the
`p`-primary torsion, and the kernel is (prime-to-`p` torsion-free) `ℤ_p`-analytic part. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of K)),
    Smooth f → IsIntegral X → IsProjectiveOver f →
    letI : EssentiallySmall.{1} X.Etale := inferInstance
    letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
      Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
    let P : Type 1 := (unitsSheaf X).H 1
    ∃ (A : Type 1) (_ : AddCommGroup A) (_ : AddGroup.FG A) (q : P →+ A),
      Function.Surjective q ∧
      ∀ x : P, q x = 0 ↔ (∀ l : ℕ, l.Prime → l ≠ p → ∀ n : ℕ, ∃ z : P, l ^ n • z = x)

/-- Local divisibility of the Picard variety (Mattuck). The prime-to-`p` divisible hull of
`P = H^1` is itself prime-to-`p` divisible: for every prime `l ≠ p`, each infinitely
prime-to-`p`-divisible element has an `l`-th part that is again infinitely
prime-to-`p`-divisible. This fails for a general abelian group and encodes the
`ℤ_p`-analytic structure of the local points of the Picard variety. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of K)),
    Smooth f → IsIntegral X → IsProjectiveOver f →
    letI : EssentiallySmall.{1} X.Etale := inferInstance
    letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
      Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
    let P : Type 1 := (unitsSheaf X).H 1
    ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : P,
      (∀ l : ℕ, l.Prime → l ≠ p → ∀ n : ℕ, ∃ z : P, l ^ n • z = x) →
      ∃ y : P, (∀ l : ℕ, l.Prime → l ≠ p → ∀ n : ℕ, ∃ z : P, l ^ n • z = y) ∧ l • y = x

theorem main : H1 → H2 → OMA.R_mo_331481_R1_H2_R1.H1 := by
  intro h1 h2 p hp K hK halg hdim X f hs hi hj
  obtain ⟨A, hA, hAfg, q, hsurj, hker⟩ := h1 p K X f hs hi hj
  refine ⟨A, hA, hAfg, q, hsurj, ?_⟩
  intro l hl hlp x hx
  have hxh := (hker x).mp hx
  obtain ⟨y, hyh, hy⟩ := h2 p K X f hs hi hj l hl hlp x hxh
  exact ⟨y, (hker y).mpr hyh, hy⟩

end OMA.R_mo_331481_R1_H2_R1_H1_R1
