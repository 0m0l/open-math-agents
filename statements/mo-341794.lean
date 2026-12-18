import Mathlib

/-!
# Bers' normal form for odd coupled pairs

Source: https://mathoverflow.net/questions/341794/bers-simultaneous-uniformization

Question 3 asks whether every odd coupled pair `(S, [f], S')` is equivalent to
`(S₀^m, [ι], mirror S₀)` for a Riemann surface `S₀` and a Beltrami differential
`m` on it of essential norm less than one. Two pairs are equivalent when
biholomorphisms on their source and target identify the marking maps up to
homotopy. As in Questions 1 and 2, a conformal homeomorphism means a
biholomorphism, and the mirror map is the identity on the carrier with
conjugated charts at its target.

We take `S₀` on the carrier of `S'`. The original target can serve as its
mirror because conjugating the atlas twice recovers the original charts.
The claim holds for arbitrary Riemann surfaces, including those with the
hyperbolic universal cover permitted in the question.

We use the analytic formulation of bounded eccentricity. An
orientation-preserving quasiconformal homeomorphism is locally absolutely
continuous on almost every horizontal and vertical line and solves the
Beltrami equation for a measurable differential of uniformly bounded
essential norm less than one. Inversion preserves quasiconformality and
conjugating the source charts reverses orientation. Thus an odd marking can
be specified by this analytic condition on its inverse in the conjugate
target charts. The local holomorphic coordinates of `S₀^m` in the original
coordinates of `S₀` are homeomorphic solutions of the same equation.
-/

namespace OMA.S_mo_341794

open Set MeasureTheory
open scoped ComplexConjugate

abbrev Chart (X : Type*) [TopologicalSpace X] := OpenPartialHomeomorph X ℂ

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable def coord (e : Chart X) (d : Chart Y) (f : X → Y) : ℂ → ℂ :=
  d ∘ f ∘ e.symm

def domain (e : Chart X) (d : Chart Y) (f : X → Y) : Set ℂ :=
  e.target ∩ (f ∘ e.symm) ⁻¹' d.source

def Holomorphic (A : Set (Chart X)) (B : Set (Chart Y)) (f : X → Y) : Prop :=
  ∀ e ∈ A, ∀ d ∈ B, ∀ z ∈ domain e d f, DifferentiableAt ℂ (coord e d f) z

structure ComplexAtlas (X : Type*) [TopologicalSpace X] where
  charts : Set (Chart X)
  covers : ∀ x : X, ∃ e ∈ charts, x ∈ e.source
  compatible : Holomorphic charts charts id

def Biholomorphic (A : ComplexAtlas X) (B : ComplexAtlas Y) (f : X ≃ₜ Y) : Prop :=
  Holomorphic A.charts B.charts f ∧ Holomorphic B.charts A.charts f.symm

noncomputable def conjHomeo : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph

noncomputable def mirrorChart (e : Chart X) : Chart X :=
  e.transHomeomorph conjHomeo

noncomputable def mirrorCharts (A : Set (Chart X)) : Set (Chart X) :=
  mirrorChart '' A

def AbsolutelyContinuousOnLines (F : ℂ → ℂ) (U : Set ℂ) : Prop :=
  (∀ᵐ y : ℝ ∂volume, ∀ a b : ℝ,
    (fun x : ℝ => (⟨x, y⟩ : ℂ)) '' uIcc a b ⊆ U →
      AbsolutelyContinuousOnInterval (fun x : ℝ => F ⟨x, y⟩) a b) ∧
  (∀ᵐ x : ℝ ∂volume, ∀ a b : ℝ,
    (fun y : ℝ => (⟨x, y⟩ : ℂ)) '' uIcc a b ⊆ U →
      AbsolutelyContinuousOnInterval (fun y : ℝ => F ⟨x, y⟩) a b)

noncomputable def dz (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ F z 1 - Complex.I * fderiv ℝ F z Complex.I) / 2

noncomputable def dzbar (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ F z 1 + Complex.I * fderiv ℝ F z Complex.I) / 2

structure BeltramiDifferential (A : Set (Chart X)) where
  coeff : Chart X → ℂ → ℂ
  measurable : ∀ e ∈ A, AEMeasurable (coeff e) (volume.restrict e.target)
  bounded : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧
    ∀ e ∈ A, ∀ᵐ z ∂volume.restrict e.target, ‖coeff e z‖ ≤ k
  transition : ∀ e ∈ A, ∀ d ∈ A, ∀ᵐ z ∂volume.restrict (domain e d id),
    let T := coord e d id
    coeff e z = coeff d (T z) * (conj (deriv T z) / deriv T z)

def SolvesBeltrami (F : ℂ → ℂ) (U : Set ℂ) (μ : ℂ → ℂ) : Prop :=
  AbsolutelyContinuousOnLines F U ∧
    ∀ᵐ z ∂volume.restrict U, DifferentiableAt ℝ F z ∧ dzbar F z = μ z * dz F z

def SolvesInCharts (A : Set (Chart X)) (B : Set (Chart Y))
    (f : X → Y) (m : BeltramiDifferential A) : Prop :=
  ∀ e ∈ A, ∀ d ∈ B, SolvesBeltrami (coord e d f) (domain e d f) (m.coeff e)

def OddMarking (A : ComplexAtlas X) (B : ComplexAtlas Y) (f : X ≃ₜ Y) : Prop :=
  ∃ m : BeltramiDifferential (mirrorCharts B.charts),
    SolvesInCharts (mirrorCharts B.charts) A.charts f.symm m

def Realizes (A D : ComplexAtlas X) (m : BeltramiDifferential A.charts) : Prop :=
  SolvesInCharts A.charts D.charts id m

theorem main :
    ∀ {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [T2Space S] [T2Space T] [SecondCountableTopology S] [SecondCountableTopology T]
    [ConnectedSpace S] [ConnectedSpace T]
    (A : ComplexAtlas S) (B : ComplexAtlas T) (f : S ≃ₜ T), OddMarking A B f →
    ∃ (base deformed : ComplexAtlas T) (m : BeltramiDifferential base.charts),
      B.charts = mirrorCharts base.charts ∧ Realizes base deformed m ∧
      ∃ (h : S ≃ₜ T) (h' : T ≃ₜ T),
        Biholomorphic A deformed h ∧ Biholomorphic B B h' ∧
        ContinuousMap.Homotopic ⟨(h.symm.trans f).trans h', ((h.symm.trans f).trans h').continuous⟩
          (ContinuousMap.id T) := by
  sorry

end OMA.S_mo_341794
