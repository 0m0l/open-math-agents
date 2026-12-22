import Mathlib

/-!
# Batyrev's theorem in non-algebraic case

Source: https://mathoverflow.net/questions/318788
Credit: @qadmium
Conventions: Tosatti, arXiv:1010.1497, p. 1: on compact Kähler manifolds real c₁ = 0
is equivalent to a positive tensor power of the canonical bundle being trivial.
Bimeromorphic means biholomorphic off nowhere dense analytic subsets with analytic
graph closure. Betti numbers are the dimensions of rational singular homology.
-/

namespace OMA.S_mo_318788

open AlgebraicTopology
open scoped ContDiff ComplexOrder

abbrev Cn (n : ℕ) := Fin n → ℂ

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

abbrev Charts (X : Type) [TopologicalSpace X] (n m : ℕ) :=
  Fin m → OpenPartialHomeomorph X (Cn n)

abbrev Potentials (n m : ℕ) := Fin m → Cn n → ℝ

noncomputable def levi (u : Cn n → ℝ) (z : Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  let h := fderiv ℝ (fderiv ℝ u) z
  let x := fun j => (Pi.single j 1 : Cn n)
  let y := fun j => (Pi.single j Complex.I : Cn n)
  Matrix.of fun i j =>
    ((h (x i) (x j) + h (y i) (y j) : ℝ) +
      Complex.I * (h (x i) (y j) - h (y i) (x j) : ℝ)) / 4

def ComplexAtlas (e : Charts X n m) : Prop :=
  (∀ x : X, ∃ i, x ∈ (e i).source) ∧
  ∀ i j, ContDiffOn ℂ ω (e j ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' (e j).source)

def Kahler (e : Charts X n m) (w : Potentials n m) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (w i) (e i).target ∧
    ∀ z ∈ (e i).target, (levi (w i) z).PosDef ∧
      ∀ j, (e i).symm z ∈ (e j).source →
        levi (w i - w j ∘ e j ∘ (e i).symm) z = 0

def TorsionCanonical (e : Charts X n m) : Prop :=
  ∃ (d : ℕ) (a : Fin m → Cn n → ℂ), 0 < d ∧
    ∀ i, ContDiffOn ℂ ω (a i) (e i).target ∧
      ∀ z ∈ (e i).target, a i z ≠ 0 ∧
        ∀ j, (e i).symm z ∈ (e j).source →
          let t := e j ∘ (e i).symm
          a i z = a j (t z) * (LinearMap.det (fderiv ℂ t z).toLinearMap) ^ d

def LocalZeros {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U S : Set E) : Prop :=
  ∀ z ∈ U, ∃ (W : Set E) (r : ℕ) (F : E → Cn r),
    IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ ContDiffOn ℂ ω F W ∧
      ∀ w ∈ W, w ∈ S ↔ F w = 0

variable {Y : Type} [TopologicalSpace Y] {l : ℕ}

def HolomorphicOffAnalyticSet (e : Charts X n m) (g : Charts Y n l)
    (f : OpenPartialHomeomorph X Y) : Prop :=
  Dense f.source ∧
    ∀ i, LocalZeros (e i).target ((e i).symm ⁻¹' f.sourceᶜ) ∧
      ∀ j, ContDiffOn ℂ ω (g j ∘ f ∘ (e i).symm)
        ((e i).target ∩ (e i).symm ⁻¹' (f.source ∩ f ⁻¹' (g j).source))

def Bimeromorphic (e : Charts X n m) (g : Charts Y n l) : Prop :=
  ∃ f : OpenPartialHomeomorph X Y,
    HolomorphicOffAnalyticSet e g f ∧ HolomorphicOffAnalyticSet g e f.symm ∧
      ∀ i j, LocalZeros ((e i).target ×ˢ (g j).target)
        {p | ((e i).symm p.1, (g j).symm p.2) ∈
          closure {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2}}

noncomputable def betti (X : Type) [TopologicalSpace X] (k : ℕ) : ℕ :=
  let H := (singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)
  Module.finrank ℚ (H.obj (TopCat.of X))

theorem main :
    ∀ [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
      (e : Charts X n m) (g : Charts Y n l),
      ComplexAtlas e → ComplexAtlas g →
      (∃ w, Kahler e w) → (∃ w, Kahler g w) →
      TorsionCanonical e → TorsionCanonical g → Bimeromorphic e g →
      ∀ k : ℕ, betti X k = betti Y k := by
  sorry

end OMA.S_mo_318788
