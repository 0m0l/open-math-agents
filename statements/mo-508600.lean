import Mathlib
open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_508600
namespace Growth

/-- Expectation of the essential supremum, as the infimum of expectations of
measurable upper bounds. The exceptional null set may depend on the time. -/
noncomputable def peak {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ → Ω → E) (s u : ℝ) : ℝ≥0∞ :=
  ⨅ (Y : Ω → ℝ≥0∞) (_ : Measurable Y)
    (_ : ∀ r ∈ Icc s u, ∀ᵐ ω ∂P, ENNReal.ofReal (‖X r ω‖ ^ 2) ≤ Y ω),
    ∫⁻ ω, Y ω ∂P

/-- D selects fixed or variable increments. B is the reference second moment. -/
def Estimate (T : ℝ) (D : ℝ → ℝ → Prop) (A : ℝ → ℝ → ℝ≥0∞)
    (B : ℝ → ℝ≥0∞) (a b : ℝ → ℝ) : Prop :=
  ∀ t δ : ℝ, 0 ≤ t → 0 ≤ δ → t + δ ≤ T → D t δ →
    A t (t + δ) ≤ ENNReal.ofReal (a t) * B t + ENNReal.ofReal (b t)

def Regular (a : ℝ → ℝ) : Prop :=
  Continuous a ∧ Monotone a ∧ ∀ t, 0 ≤ a t

def Subexp (a : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → a t ≤ C * Real.exp (ε * t)

def Rates (T : ℝ) (D : ℝ → ℝ → Prop) (A : ℝ → ℝ → ℝ≥0∞)
    (B : ℝ → ℝ≥0∞) (b : ℝ) (R : (ℝ → ℝ) → Prop) : Prop :=
  ∃ α β : ℝ → ℝ, Regular α ∧ Regular β ∧ α 0 = 1 ∧ β 0 = b ∧
    Estimate T D A B α β ∧ R α ∧ R β

/-- A single scalar bound and uniformly small excess near time zero. -/
def Criterion (T : ℝ) (D : ℝ → ℝ → Prop) (A : ℝ → ℝ → ℝ≥0∞)
    (B : ℝ → ℝ≥0∞) (b : ℝ) : Prop :=
  (∃ M : ℝ, 0 ≤ M ∧ Estimate T D A B (fun _ => 1 + M) (fun _ => b + M)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    Estimate T (fun t δ => D t δ ∧ t ≤ η) A B (fun _ => 1 + ε) (fun _ => b + ε)

def LinearRates (T : ℝ) (D : ℝ → ℝ → Prop) (A : ℝ → ℝ → ℝ≥0∞)
    (B : ℝ → ℝ≥0∞) (b : ℝ) : Prop :=
  ∃ α β : ℝ → ℝ, Regular α ∧ Regular β ∧ α 0 = 1 ∧ β 0 = b ∧
    Estimate T D A B α β ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, 0 ≤ t → α t ≤ 1 + C*t ∧ β t ≤ b + C*t

end Growth
open Growth

/-- Formula (3) as printed, indexed by t. This covers arbitrary processes,
including all the SDEs in (1). Take b = 0 for question 1, or allow any b ≥ 0.
The last equivalence specializes to the running norm and all windows. -/
theorem main :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Ω → E)
      (T : ℝ), 0 < T → ∀ (D : ℝ → ℝ → Prop) (B : ℝ → ℝ≥0∞) (b : ℝ), 0 ≤ b →
    (Rates T D (peak P X) B b (fun _ => True) ↔ Criterion T D (peak P X) B b) ∧
    (Rates T D (peak P X) B b Subexp ↔ Criterion T D (peak P X) B b) ∧
    (Rates T D (peak P X) B b (fun a => ∃ M : ℝ, ∀ t, a t ≤ M) ↔
      Criterion T D (peak P X) B b) ∧
    (LinearRates T D (peak P X) B b ↔ ∃ C : ℝ, 0 ≤ C ∧
      Estimate T D (peak P X) B (fun t => 1 + C*t) (fun t => b + C*t)) ∧
    (Rates T (fun _ _ => True) (peak P X) (peak P X 0) b (fun _ => True) ↔
      peak P X 0 T ≤ peak P X 0 0 + ENNReal.ofReal b) := by sorry

end OMA.S_mo_508600
