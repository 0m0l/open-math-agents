import Mathlib

/-!
# Topological complexity of real Milnor fibrations

Source: https://arxiv.org/abs/2401.11015
Authors: César A. Ipanaque Zapata and Taciana O. Souza
Credit: @marcusbuffett

The conjecture following Corollary 4.4 concerns the tube fibration with an
odd target dimension and a nonempty link. Finite-dimensional real inner
product spaces present Euclidean spaces without a choice of orthonormal basis.
-/

namespace OMA.S_arxiv_2401_11015

open Set

/-- An open cover by k domains of local continuous tasking planners. -/
def HasPlanners {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (k : ℕ) : Prop :=
  ∃ U : Fin k → Set (X × Y),
    (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧
    ∀ i, ∃ s : U i → unitInterval → X,
      Continuous (fun q : U i × unitInterval => s q.1 q.2) ∧
      (∀ q, s q 0 = q.val.1) ∧ ∀ q, f (s q 1) = q.val.2

abbrev Tube {E B : Type} [Norm E] [Norm B] (f : E → B) (ε η : ℝ) :=
  {x : E // ‖x‖ ≤ ε ∧ ‖f x‖ = η}

def TubeMap {E B : Type} [Norm E] [NormedAddCommGroup B] (f : E → B) (ε η : ℝ) :
    Tube f ε η → Metric.sphere (0 : B) η :=
  fun x => ⟨f x.val, by rw [Metric.mem_sphere, dist_zero_right]; exact x.property.2⟩

def Radial {E : Type} [Norm E] (x : E) : ℝ := ‖x‖ ^ 2

/-- The radius conditions (a) and (b) of Section 2. -/
def IsMilnorRadius {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (f : E → B) (ε₀ : ℝ) : Prop :=
  (∀ x : E, ‖x‖ ≤ ε₀ → f x ≠ 0 → Function.Surjective (fderiv ℝ f x)) ∧
  ∀ x : E, ‖x‖ ≤ ε₀ → f x = 0 →
    x ∈ closure {y : E | f y ≠ 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun z => (f z, Radial z)) y)} → x = 0

theorem main :
    ∀ (E B : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
      [FiniteDimensional ℝ B],
      2 ≤ Module.finrank ℝ B → Odd (Module.finrank ℝ B) →
      Module.finrank ℝ B < Module.finrank ℝ E →
      ∀ (f : E → B), f 0 = 0 → (∃ x, f x ≠ 0) →
      ∀ ε₀ > 0, AnalyticOnNhd ℝ f (Metric.closedBall 0 ε₀) → IsMilnorRadius f ε₀ →
      ∀ ε > 0, ε ≤ ε₀ → (∃ x : E, ‖x‖ = ε ∧ f x = 0) →
      ∃ η₀ > 0, ∀ η > 0, η ≤ η₀ →
        HasPlanners (TubeMap f ε η) 3 ∧ ¬ HasPlanners (TubeMap f ε η) 2 := by
  sorry

end OMA.S_arxiv_2401_11015
