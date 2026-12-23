import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Module.Pi
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Degeneration to a vector bundle with the Hilbert polynomial of a trivial bundle

Source: https://mathoverflow.net/questions/203547/deformation-of-vector-bundle-on-projective-space-with-same-hilbert-polynomial-as
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The base field is arbitrary. The DVR is an algebra over that field whose
residue map identifies it with the residue field. Hilbert polynomial equality
is tested by the dimensions of the twisted global sections in high degrees.
-/

namespace OMA.S_mo_203547

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

abbrev coordinates (k : CommRingCat) (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

local instance (k : CommRingCat) (n : ℕ) : GradedAlgebra (coordinates k n) :=
  MvPolynomial.gradedAlgebra

abbrev projectiveSpace (k : CommRingCat) (n : ℕ) : Scheme := Proj (coordinates k n)

def structureMap (k : CommRingCat) (n : ℕ) : projectiveSpace k n ⟶ Spec k :=
  Proj.toSpecZero (coordinates k n) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (coordinates k n 0)))

def trivialBundle (X : Scheme) (r : ℕ) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) (Fin r)

def IsVectorBundle {X : Scheme} (E : X.Modules) (r : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj E ≅ trivialBundle U.toScheme r)

abbrev variableAt (k : CommRingCat) {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) k := MvPolynomial.X i

abbrev chartOpen (k : CommRingCat) {n : ℕ} (i : Fin (n + 1)) :
    (projectiveSpace k n).Opens := Proj.basicOpen (coordinates k n) (variableAt k i)

abbrev overlap (k : CommRingCat) {n : ℕ} (i j : Fin (n + 1)) :
    (projectiveSpace k n).Opens :=
  Proj.basicOpen (coordinates k n) (variableAt k i * variableAt k j)

/-- The regular function `x_i / x_j` on the intersection of the two charts. -/
def coordinateRatio (k : CommRingCat) {n : ℕ} (i j : Fin (n + 1)) :
    Γ(projectiveSpace k n, overlap k i j) :=
  Proj.awayToSection (coordinates k n) (variableAt k i * variableAt k j)
    (HomogeneousLocalization.Away.mk (coordinates k n) (d := 2)
      ((MvPolynomial.isHomogeneous_X k i).mul (MvPolynomial.isHomogeneous_X k j))
      1 (variableAt k i ^ 2) (MvPolynomial.isHomogeneous_X_pow (R := k) i 2))

def scalarMap (k : CommRingCat) {n : ℕ} (U : (projectiveSpace k n).Opens) :
    k →+* Γ(projectiveSpace k n, U) :=
  (((Scheme.ΓSpecIso k).inv) ≫ (structureMap k n).appLE ⊤ U (by simp)).hom

def restrictSection {X : Scheme} (E : X.Modules) {U V : X.Opens} (h : V ≤ U) :
    Γ(E, U) → Γ(E, V) := E.presheaf.map (homOfLE h).op

/-- Sections of `E(m)` in the local frames `x_i^m` of `𝒪(m)`. -/
def twistSections (k : CommRingCat) {n : ℕ} (E : (projectiveSpace k n).Modules)
    (m : ℕ) : Set ((i : Fin (n + 1)) → Γ(E, chartOpen k i)) :=
  {s | ∀ i j,
      restrictSection E (V := overlap k i j)
        (by simp only [overlap, Proj.basicOpen_mul]; exact inf_le_right) (s j) =
        (coordinateRatio k i j) ^ m •
          restrictSection E (V := overlap k i j)
            (by simp only [overlap, Proj.basicOpen_mul]; exact inf_le_left) (s i)}

/-- The span realizes the vector space defined by the linear compatibility equations. -/
def HasTrivialHilbertPolynomial (k : Type) [Field k] (n r : ℕ)
    (E : (projectiveSpace (CommRingCat.of k) n).Modules) : Prop :=
  letI : ∀ i : Fin (n + 1), Module k Γ(E, chartOpen (CommRingCat.of k) i) :=
    fun i => Module.compHom _ (scalarMap (CommRingCat.of k) (chartOpen (CommRingCat.of k) i))
  ∃ bound : ℕ, ∀ m : ℕ, bound ≤ m →
    Module.rank k (Submodule.span k (twistSections (CommRingCat.of k) E m)) =
      ((r * Nat.choose (n + m) n : ℕ) : Cardinal)

abbrev genericMap (R : Type) [CommRing R] [IsDomain R] :
    Spec (CommRingCat.of (FractionRing R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))

abbrev specialMap (k R : Type) [Field k] [CommRing R] [IsLocalRing R]
    (e : IsLocalRing.ResidueField R ≃+* k) :
    Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (e.toRingHom.comp (IsLocalRing.residue R)))

theorem main :
    ∀ (k : Type) [Field k] (n r : ℕ) (E : (projectiveSpace (CommRingCat.of k) n).Modules),
    IsVectorBundle E r → HasTrivialHilbertPolynomial k n r E →
      ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
        (_ : Algebra k R) (e : IsLocalRing.ResidueField R ≃+* k),
        (e.toRingHom.comp (IsLocalRing.residue R)).comp (algebraMap k R) = RingHom.id k ∧
        let q := Spec.map (CommRingCat.ofHom (algebraMap k R))
        let X := pullback (structureMap (CommRingCat.of k) n) q
        let π : X ⟶ Spec (CommRingCat.of R) := pullback.snd _ _
        ∃ F : X.Modules, IsVectorBundle F r ∧
          Nonempty ((Scheme.Modules.pullback (pullback.fst π (genericMap R))).obj F ≅
            trivialBundle (pullback π (genericMap R)) r) ∧
          ∃ i : pullback π (specialMap k R e) ≅ projectiveSpace (CommRingCat.of k) n,
            i.hom = pullback.fst π (specialMap k R e) ≫
              pullback.fst (structureMap (CommRingCat.of k) n) q ∧
            Nonempty ((Scheme.Modules.pullback (pullback.fst π (specialMap k R e))).obj F ≅
              (Scheme.Modules.pullback i.hom).obj E) := by
  sorry

end

end OMA.S_mo_203547
