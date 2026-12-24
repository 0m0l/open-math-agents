import Mathlib
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace OMA.S_mo_265239

/-- A topological groupoid with range r, continuous left Haar system k and
quasi-invariance of μ expressed through its induced measure ν. The ambient
hypotheses give the induction formula and concentration on range fibres.
The values of mul outside the composable pairs play no role. -/
structure HaarData (X G : Type) [TopologicalSpace X] [TopologicalSpace G]
    [MeasurableSpace X] [MeasurableSpace G] (r : G → X) (k : X → Measure G)
    (μ : Measure X) (ν : Measure G) : Type where
  src : G → X
  unit : X → G
  inv : G → G
  mul : G → G → G
  cont_range : Continuous r
  cont_src : Continuous src
  cont_unit : Continuous unit
  cont_inv : Continuous inv
  cont_mul : ContinuousOn (fun p : G × G => mul p.1 p.2) {p | src p.1 = r p.2}
  range_unit : ∀ x, r (unit x) = x
  src_unit : ∀ x, src (unit x) = x
  range_inv : ∀ g, r (inv g) = src g
  src_inv : ∀ g, src (inv g) = r g
  range_mul : ∀ g h, src g = r h → r (mul g h) = r g
  src_mul : ∀ g h, src g = r h → src (mul g h) = src h
  assoc : ∀ g h i, src g = r h → src h = r i → mul (mul g h) i = mul g (mul h i)
  unit_mul : ∀ g, mul (unit (r g)) g = g
  mul_unit : ∀ g, mul g (unit (src g)) = g
  inv_mul : ∀ g, mul (inv g) g = unit (src g)
  mul_inv : ∀ g, mul g (inv g) = unit (r g)
  regular : ∀ x, Measure.Regular (k x)
  full_support : ∀ (g : G) (U : Set G), IsOpen U → g ∈ U → 0 < k (r g) U
  cont_haar : ∀ f : G → ℝ, Continuous f → HasCompactSupport f →
    Continuous (fun x => ∫ g, f g ∂k x)
  left_invariant : ∀ (g : G) (E : Set G), MeasurableSet E →
    k (src g) {h | r h = src g ∧ mul g h ∈ E} = k (r g) E
  quasi_invariant : (ν ≪ ν.map inv) ∧ (ν.map inv ≪ ν)


/-- Measurable closed subspaces of a common separable Hilbert space. -/
def BorelField {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [MeasurableSpace E] (H : X → Submodule ℂ E) : Prop :=
  (∀ x, IsClosed (H x : Set E)) ∧ ∃ d : ℕ → X → E, (∀ n, Measurable (d n)) ∧
    ∀ x, closure (Set.range fun n => d n x) = (H x : Set E)

/-- Hilbert realization of the direct integral via representatives.
P specifies measurable sections and their fibre constraints. -/
structure DIModel {A : Type} [MeasurableSpace A] (m : Measure A)
    (V : A → Type) [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℂ (V a)]
    (P : ((a : A) → V a) → Prop) (D : Type) [NormedAddCommGroup D]
    [InnerProductSpace ℂ D] where
  rep : D → (a : A) → V a
  valid : ∀ u, P (rep u)
  energy : ∀ u, ‖u‖ₑ ^ 2 = ∫⁻ a, ‖rep u a‖ₑ ^ 2 ∂m
  add : ∀ u v, ∀ᵐ a ∂m, rep (u + v) a = rep u a + rep v a
  sub : ∀ u v, ∀ᵐ a ∂m, rep (u - v) a = rep u a - rep v a
  smul : ∀ (c : ℂ) u, ∀ᵐ a ∂m, rep (c • u) a = c • rep u a
  ext : ∀ u v, (∀ᵐ a ∂m, rep u a = rep v a) → u = v
  full : ∀ f, P f → (∫⁻ a, ‖f a‖ₑ ^ 2 ∂m) < ∞ → ∃ u, ∀ᵐ a ∂m, rep u a = f a

section
variable {X G E : Type} [MeasurableSpace X] [MeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]

def PullSec (r : G → X) (H : X → Submodule ℂ E) (f : G → E) : Prop :=
  Measurable f ∧ ∀ g, f g ∈ H (r g)

/-- Squared distance to a finite-valued probe, possibly infinite. -/
def probe (k : X → Measure G) (s : (x : X) → Lp E 2 (k x))
    (b : SimpleFunc G E) (x : X) : ℝ≥0∞ :=
  ∫⁻ g, ‖b g - s x g‖ₑ ^ 2 ∂k x

/-- Strong measurability by distance coordinates and essential countable
ball covers at each scale. Covers depend on the section. No countable
family total in every fibre is assumed. Probe values need not lie in H. -/
def FibreSec (H : X → Submodule ℂ E) (k : X → Measure G)
    (μ : Measure X) (s : (x : X) → Lp E 2 (k x)) : Prop :=
  (∀ᵐ x ∂μ, ∀ᵐ g ∂k x, s x g ∈ H x) ∧
  (∀ b : SimpleFunc G E, AEMeasurable (probe k s b) μ) ∧
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ b : ℕ → SimpleFunc G E,
    ∀ᵐ x ∂μ, ∃ i, probe k s (b i) x < ε

/-- Alternative description via the product sigma algebra. -/
def JointSec (H : X → Submodule ℂ E) (k : X → Measure G)
    (μ : Measure X) (s : (x : X) → Lp E 2 (k x)) : Prop :=
  (∀ᵐ x ∂μ, ∀ᵐ g ∂k x, s x g ∈ H x) ∧
  ∃ F : X × G → E, Measurable F ∧ ∀ᵐ x ∂μ, ∀ᵐ g ∂k x, s x g = F (x, g)
end

/-- Restriction unitary for the induced measure specified on Borel sets. -/
theorem main :
    ∀ {X G E L R : Type} [TopologicalSpace X] [TopologicalSpace G]
    [T2Space X] [T2Space G] [LocallyCompactSpace X] [LocallyCompactSpace G]
    [MeasurableSpace X] [MeasurableSpace G] [BorelSpace X] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (r : G → X) (k : X → Measure G) (μ : Measure X) (ν : Measure G)
    (H : X → Submodule ℂ E), HaarData X G r k μ ν → Measurable r →
    (∀ x, ∀ᵐ g ∂k x, r g = x) →
    (∀ B, MeasurableSet B → AEMeasurable (fun x => k x B) μ ∧
      ν B = ∫⁻ x, k x B ∂μ) → BorelField H →
    (∀ s, FibreSec H k μ s ↔ JointSec H k μ s) ∧
    (∀ s, FibreSec H k μ s ↔
      ∃ f, PullSec r H f ∧ ∀ᵐ x ∂μ, ∀ᵐ g ∂k x, s x g = f g) ∧
    ∀ (left : DIModel ν (fun _ => E) (PullSec r H) L)
      (right : DIModel μ (fun x => Lp E 2 (k x)) (FibreSec H k μ) R),
    ∃ T : L ≃ₗᵢ[ℂ] R, ∀ u, ∀ᵐ x ∂μ, ∀ᵐ g ∂k x, right.rep (T u) x g = left.rep u g := by sorry

end OMA.S_mo_265239
