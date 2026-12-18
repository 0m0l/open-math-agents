import Mathlib

/-!
# A continuous path between two Sobolev functions

Source: https://mathoverflow.net/questions/225285

Let Ω be a bounded open subset of ℝᴺ with smooth boundary. Given real functions
u₁, u₂, ω in H¹(Ω) with equal traces, does there exist a path a in H¹(Ω),
continuous in the L² norm on [0,1], from u₁ to u₂, with trace Tω and
F(a(t)) ≤ max (F(u₁)) (F(u₂)) at every interior time? Here F(u) is the infimum
of ∫Ω (|∇u|² v² + |∇v|² + (1-v)²) over v in H¹(Ω) with 0 ≤ v ≤ 1 a.e.

In dimension one we use the absolutely continuous representatives on the
closures of interval components, so equality of traces is equality on the
boundary. In the other dimensions we use the weak gradient and characterize
equality of traces by membership of the difference in H¹₀(Ω), the H¹ closure
of smooth functions compactly supported in Ω.
-/

namespace OMA.S_mo_225285

open Set MeasureTheory Metric

noncomputable section

def SmoothBoundary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) : Prop :=
  ∀ x ∈ frontier Ω, ∃ r > 0, ∃ f : E → ℝ,
    ContDiffOn ℝ ⊤ f (ball x r) ∧ f x = 0 ∧ fderiv ℝ f x ≠ 0 ∧
      ∀ y ∈ ball x r, y ∈ Ω ↔ 0 < f y

abbrev Time := Icc (0 : ℝ) 1

def L2Continuous {X : Type} [MeasureSpace X]
    (Ω : Set X) (a : Time → X → ℝ) : Prop :=
  ∀ t : Time, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ s : Time, dist s t < δ → (∫ x in Ω, (a s x - a t x)^2) < ε

def H1Interval (Ω : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ IntegrableOn (fun x => u x ^ 2) Ω ∧
    IntegrableOn (fun x => deriv u x ^ 2) Ω ∧
    ∀ a b : ℝ, a ≤ b → a ∈ closure Ω → b ∈ closure Ω → Ioo a b ⊆ Ω →
      AbsolutelyContinuousOnInterval u a b

def EnergyOne (Ω : Set ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ x in Ω, deriv u x ^ 2 * v x ^ 2 + deriv v x ^ 2 + (1 - v x) ^ 2

def FOne (Ω : Set ℝ) (u : ℝ → ℝ) : ℝ :=
  sInf {r | ∃ v : ℝ → ℝ, H1Interval Ω v ∧
    (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ v x ∧ v x ≤ 1) ∧ r = EnergyOne Ω u v}

def OneDimension : Prop :=
  ∀ Ω : Set ℝ, IsOpen Ω → Bornology.IsBounded Ω → SmoothBoundary Ω →
    ∀ u₁ u₂ ω : ℝ → ℝ, H1Interval Ω u₁ → H1Interval Ω u₂ → H1Interval Ω ω →
      EqOn u₁ ω (frontier Ω) → EqOn u₂ ω (frontier Ω) →
      ∃ a : Time → ℝ → ℝ,
        EqOn (a 0) u₁ Ω ∧ EqOn (a 1) u₂ Ω ∧ L2Continuous Ω a ∧
        (∀ t : Time, H1Interval Ω (a t)) ∧
        ∀ t : Time, (t : ℝ) ∈ Ioo 0 1 →
          EqOn (a t) ω (frontier Ω) ∧ FOne Ω (a t) ≤ max (FOne Ω u₁) (FOne Ω u₂)

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Test {n : ℕ} (Ω : Set (Space n)) (φ : Space n → ℝ) : Prop :=
  ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

def H1Gradient {n : ℕ} (Ω : Set (Space n)) (u : Space n → ℝ) (g : Space n → Space n) :
    Prop :=
  IntegrableOn (fun x => u x ^ 2) Ω ∧ IntegrableOn (fun x => ‖g x‖ ^ 2) Ω ∧
    AEStronglyMeasurable u (volume.restrict Ω) ∧
    AEStronglyMeasurable g (volume.restrict Ω) ∧
    ∀ i : Fin n, ∀ φ : Space n → ℝ, Test Ω φ →
      (∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x in Ω, g x i * φ x)

def EqualTrace {n : ℕ} (Ω : Set (Space n)) (u w : Space n → ℝ)
    (g h : Space n → Space n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ φ : Space n → ℝ, Test Ω φ ∧
    (∫ x in Ω, (u x - w x - φ x) ^ 2 +
      (∑ i : Fin n, (g x i - h x i - fderiv ℝ φ x (EuclideanSpace.single i 1)) ^ 2)) < ε

def F {n : ℕ} (Ω : Set (Space n)) (g : Space n → Space n) : ℝ :=
  sInf {r | ∃ (v : Space n → ℝ) (h : Space n → Space n), H1Gradient Ω v h ∧
    (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ v x ∧ v x ≤ 1) ∧
    r = ∫ x in Ω, ‖g x‖ ^ 2 * v x ^ 2 + ‖h x‖ ^ 2 + (1 - v x) ^ 2}

def OtherDimensions : Prop :=
  ∀ (n : ℕ), n ≠ 1 → ∀ Ω : Set (Space n),
    IsOpen Ω → Bornology.IsBounded Ω → SmoothBoundary Ω →
    ∀ (u₁ u₂ ω : Space n → ℝ) (g₁ g₂ h : Space n → Space n),
      H1Gradient Ω u₁ g₁ → H1Gradient Ω u₂ g₂ → H1Gradient Ω ω h →
      EqualTrace Ω u₁ ω g₁ h → EqualTrace Ω u₂ ω g₂ h →
      ∃ (a : Time → Space n → ℝ) (g : Time → Space n → Space n),
        a 0 =ᵐ[volume.restrict Ω] u₁ ∧ a 1 =ᵐ[volume.restrict Ω] u₂ ∧
        L2Continuous Ω a ∧ (∀ t : Time, H1Gradient Ω (a t) (g t)) ∧
        ∀ t : Time, (t : ℝ) ∈ Ioo 0 1 →
          EqualTrace Ω (a t) ω (g t) h ∧ F Ω (g t) ≤ max (F Ω g₁) (F Ω g₂)

theorem main : OneDimension ∧ OtherDimensions := by sorry

end
end OMA.S_mo_225285
