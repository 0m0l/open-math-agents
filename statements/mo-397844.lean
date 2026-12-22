import Mathlib

/-! # Definition of smooth morphism of schemes
https://mathoverflow.net/questions/397844

Use principal-open affine refinements: above an affine base, basic opens form a basis both in affine space and in a polynomial zero scheme. A presentation is expressed by its functor of points. For the closed immersion on the ambient basic open the equations are fractions, and the Jacobian is evaluated by the quotient rule in the residue field. -/
namespace OMA.S_mo_397844
open CategoryTheory AlgebraicGeometry MvPolynomial
universe u
abbrev P (R : Type u) [CommRing R] (n : ℕ) := MvPolynomial (Fin n) R
structure Chart {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) where
  R : CommRingCat.{u}
  A : CommRingCat.{u}
  base : Spec R ⟶ Y
  domain : Spec A ⟶ X
  baseOpen : IsOpenImmersion base
  domainOpen : IsOpenImmersion domain
  point : PrimeSpectrum A
  atPoint : domain point = x
  phi : R ⟶ A
  overBase : domain ≫ f = Spec.map phi ≫ base

abbrev res {A : CommRingCat.{u}} (q : PrimeSpectrum A) := algebraMap A q.asIdeal.ResidueField

def WG (R A : CommRingCat.{u}) (φ : R ⟶ A) (q : PrimeSpectrum A) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (p : P R (m+d) →+* A) (s : P R (m+d)) (a : Fin m → P R (m+d)),
    p.comp C = φ.hom ∧ IsUnit (p s) ∧ (∀ i, p (a i) = 0) ∧
    LinearIndependent q.asIdeal.ResidueField (fun i j => res q (p (pderiv j (a i)))) ∧
    ∀ (B : Type u) [CommRing B] (v : P R (m+d) →+* B), IsUnit (v s) → (∀ i, v (a i) = 0) → ∃! h : A →+* B, h.comp p = v

noncomputable abbrev frac {T : Type u} [CommRing T] (s a : T) (e : ℕ) := IsLocalization.mk' (Localization.Away s) a (⟨s ^ e, ⟨e, rfl⟩⟩ : Submonoid.powers s)

def Bosch (R A : CommRingCat.{u}) (φ : R ⟶ A) (q : PrimeSpectrum A) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (s : P R (m+d)) (l : Localization.Away s →+* A) (a : Fin m → P R (m+d)) (e : Fin m → ℕ),
    let p := l.comp (algebraMap _ _)
    p.comp C = φ.hom ∧ (∀ i, l (frac s (a i) (e i)) = 0) ∧
    LinearIndependent q.asIdeal.ResidueField (fun i j => res q (p (s ^ e i * pderiv j (a i) - a i * pderiv j (s ^ e i))) / res q (p (s ^ e i)) ^ 2) ∧
    ∀ (B : Type u) [CommRing B] (w : Localization.Away s →+* B), (∀ i, w (frac s (a i) (e i)) = 0) → ∃! h : A →+* B, h.comp l = w

theorem main : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ),
    (∀ x, ∃ c : Chart f x, WG c.R c.A c.phi c.point d) ↔
    (∀ x, ∃ c : Chart f x, Bosch c.R c.A c.phi c.point d) := by sorry
end OMA.S_mo_397844
