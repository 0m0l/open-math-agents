import Mathlib

/-!
# Direct sampling of stationary ergodic continuous random fields
Source: https://mathoverflow.net/questions/100152
Credit: @dzako

On Euclidean space use any continuous torus template, sample one uniform
phase in the unit cube, and evaluate its translate at all requested sites.
At a fixed orientation the resulting law on the compact-open Borel space
of continuous fields is translation ergodic. Independently sampling a
Haar-uniform orthogonal frame gives an isotropic law ergodic for the full
Euclidean group. All dimensions and arbitrary continuous templates are
allowed. In the numerical recipe one may generate the frame by applying
Gram--Schmidt to independent standard normal columns, with positive
normalization lengths. The orientation input in the theorem has Haar law.

For the side question, the ergodic stationary probability laws for a family
of symmetries are exactly the extreme points of all its invariant probability
laws. Invariance of an event is taken modulo null sets for each symmetry.
-/
noncomputable section
namespace OMA.S_mo_100152
open Set Matrix MeasureTheory MeasureTheory.Measure Function Filter
open scoped ENNReal

abbrev Rot (d : ℕ) := Matrix.unitaryGroup (Fin d) ℝ

abbrev Point (d : ℕ) := Fin d → ℝ

abbrev Tor (d : ℕ) := Fin d → UnitAddCircle
variable {d : ℕ} {A : Type*} [TopologicalSpace A]

instance rotMeasurable : MeasurableSpace (Rot d) := borel _

instance rotBorel : BorelSpace (Rot d) := ⟨rfl⟩

abbrev wrap (x : Point d) : Tor d := fun i => (x i : UnitAddCircle)

def coords (k : Rot d) (x : Point d) : Point d := k.val.mulVec x

abbrev phaseLaw (d : ℕ) : Measure (Tor d) := Measure.pi fun _ => (volume : Measure UnitAddCircle)

def field (f : C(Tor d,A)) (k : Rot d) (t : Tor d) : C(Point d,A) where
  toFun x := f (wrap (coords k⁻¹ x) + t)
  continuous_toFun := f.continuous.comp ((continuous_pi fun i =>
    (AddCircle.continuous_mk' 1).comp ((continuous_apply i).comp
      (continuous_const.matrix_mulVec continuous_id))).add continuous_const)

def translate (a : Point d) (y : C(Point d,A)) : C(Point d,A) :=
  y.comp ⟨fun x => a+x,continuous_const.add continuous_id⟩

def rotate (q : Rot d) (y : C(Point d,A)) : C(Point d,A) :=
  y.comp ⟨coords q⁻¹,continuous_const.matrix_mulVec continuous_id⟩

instance fieldMeasurable : MeasurableSpace C(Point d,A) := borel _

instance fieldBorel : BorelSpace C(Point d,A) := ⟨rfl⟩

abbrev fixedLaw (f : C(Tor d,A)) (k : Rot d) := (phaseLaw d).map (fun t => field f k t)

abbrev cubeLaw (d : ℕ) : Measure (Point d) := Measure.pi fun _ => (volume : Measure ℝ).restrict (Ioc 0 1)

def randomLaw (μ : Measure (Rot d)) (f : C(Tor d,A)) : Measure C(Point d,A) :=
  (μ.prod (phaseLaw d)).map (fun p => field f p.1 p.2)

variable {X J : Type*} [MeasurableSpace X]

def stationary (T : J → X → X) : Set (Measure X) := {μ | IsProbabilityMeasure μ ∧ ∀ j, MeasurePreserving (T j) μ μ}

def zeroOne (T : J → X → X) (μ : Measure X) : Prop :=
  ∀ s, MeasurableSet s → (∀ j, (T j) ⁻¹' s =ᵐ[μ] s) → μ s=0 ∨ μ s=1

def Recipe (d : ℕ) (μ : Measure (Rot d)) : Prop :=
  ∀ (A : Type) [TopologicalSpace A] (f : C(Tor d,A)),
    (∀ k : Rot d, fixedLaw f k ∈ stationary translate ∧ zeroOne translate (fixedLaw f k)) ∧
    IsProbabilityMeasure (randomLaw μ f) ∧
    (∀ a, MeasurePreserving (translate a) (randomLaw μ f) (randomLaw μ f)) ∧
    (∀ q, MeasurePreserving (rotate q) (randomLaw μ f) (randomLaw μ f)) ∧
    ∀ B : Set C(Point d,A), MeasurableSet B →
      (∀ a, (translate a) ⁻¹' B =ᵐ[randomLaw μ f] B) →
      (∀ q, (rotate q) ⁻¹' B =ᵐ[randomLaw μ f] B) →
        randomLaw μ f B=0 ∨ randomLaw μ f B=1

theorem main :
    (∀ d : ℕ, MeasurePreserving (wrap (d:=d)) (cubeLaw d) (phaseLaw d) ∧
      ∃ μ : Measure (Rot d), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant ∧ Recipe d μ) ∧
    (∀ (d : ℕ) (A : Type) [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
      (f : C(Tor d,A)) (k : Rot d) (x : Point d),
      (fixedLaw f k).map (fun y : C(Point d,A) => y x)=(phaseLaw d).map f) ∧
    ∀ (X J : Type) [MeasurableSpace X] (T : J → X → X) (μ : Measure X),
      μ ∈ extremePoints ℝ≥0∞ (stationary T) ↔ μ ∈ stationary T ∧ zeroOne T μ := by
  sorry

end OMA.S_mo_100152
end
