import Mathlib

/-!
# A plot criterion for diffeological orbit coverings
Source: https://mathoverflow.net/questions/360952
The action is free and every group element acts smoothly. The group is
equipped with the discrete diffeology. We use the pullback-plot definition
of a diffeological covering. For the quotient diffeology it suffices to test
base plots of the form orbit ∘ p: every base plot is locally of this form.
A chart is a family of bijections from the discrete fiber to the orbits;
its branches are plots and its inverse coordinate on plots is locally constant.
-/

namespace OMA.S_mo_360952

open Set Filter Topology Diffeology

abbrev Dom (n : ℕ) := EuclideanSpace ℝ (Fin n)

def PlotOn {X : Type} [DiffeologicalSpace X] {n : ℕ}
    (U : Set (Dom n)) (p : Dom n → X) : Prop :=
  ∀ z ∈ U, ∃ q : Dom n → X, IsPlot q ∧ p =ᶠ[𝓝 z] q

def orbit {G X : Type} [SMul G X] (x : X) : Set X := Set.range (fun g : G => g • x)

def OrbitCovering (G X : Type) [Group G] [MulAction G X] [DiffeologicalSpace X] : Prop :=
  ∀ (n : ℕ) (p : Dom n → X), IsPlot p → ∀ z : Dom n,
    ∃ U : Set (Dom n), IsOpen U ∧ z ∈ U ∧
    ∃ chart : G → Dom n → X,
      (∀ w ∈ U, Function.Injective (fun g => chart g w) ∧
        Set.range (fun g => chart g w) = orbit (G := G) (p w)) ∧
      (∀ g, PlotOn U (chart g)) ∧
      ∀ (q : Dom n → X), PlotOn U q → ∀ w ∈ U,
        (∀ᶠ v in 𝓝 w, q v ∈ orbit (G := G) (p v)) →
        ∃ g, q =ᶠ[𝓝 w] chart g

/-- In orbit-related plots, the unique element matching their values must
be locally constant. This is equivalent to the quotient being a covering. -/
theorem main : ∀ (G X : Type) [Group G] [MulAction G X] [DiffeologicalSpace X],
    (∀ x : X, Function.Injective (fun g : G => g • x)) →
    (∀ g : G, DSmooth (fun x : X => g • x)) →
    (OrbitCovering G X ↔
      ∀ (n : ℕ) (p q : Dom n → X), IsPlot p → IsPlot q → ∀ z : Dom n,
        (∀ᶠ w in 𝓝 z, q w ∈ orbit (G := G) (p w)) →
        ∃ g : G, ∀ᶠ w in 𝓝 z, g • p w = q w) := by
  sorry

end OMA.S_mo_360952
