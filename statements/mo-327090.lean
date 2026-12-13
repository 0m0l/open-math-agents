import Mathlib

/-!
For a polynomial radial vector field on a connected open subset of the real
plane, even the trace of the approaching orbits on an interior straight line
can be the irrational numbers. More generally, an arbitrary sequence of slopes
can be excluded exactly. The removed points have only the origin as a possible
accumulation point. Local subanalyticity would force a finite union of intervals
and points on each sufficiently short transverse interval, by the local
finiteness theorem for real subanalytic sets of Bierstone and Milman.
The example contradicts that necessary property on every open interval.

The restricted orbit uses all times connected to zero by an interval staying
in the domain. For the radial field, its closure contains zero precisely when
the whole positive radial segment down to zero is visible. This set is always
a countable intersection of open sets for an open domain. For a general local
flow, the same countable-intersection bound follows from continuity of time maps
on their open domains. It is sharp: every countable intersection of open sets
of the real line occurs on a straight line for a connected open three-dimensional
domain of the very same polynomial radial field. On a convex open
domain having zero in its closure the entire domain is attracted.

Source: https://mathoverflow.net/questions/327090
Local finiteness: https://doi.org/10.1007/BF02699126
Credit: @dzako.
-/

namespace OMA.S_mo_327090
open Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section

abbrev Plane := ℝ × ℝ
def radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) (x : E) : E :=
  Real.exp (-t) • x
def leaf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) (x : E) : Set E :=
  {y | ∃ t : ℝ, y = radial t x ∧ ∀ s ∈ uIcc 0 t, radial s x ∈ U}
def approaching {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) : Set E :=
  {x | x ∈ U ∧ 0 ∈ closure (leaf U x)}
def line (a : ℝ) : Plane := (1,a)
def factor (q : ℕ → ℝ) (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)/(1+|q n|)
def obstacle (q : ℕ → ℝ) (n : ℕ) : Plane := factor q n • line (q n)
def domain (q : ℕ → ℝ) : Set Plane := (insert 0 (range (obstacle q)))ᶜ

def radialFacts : Prop := ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
    (AnalyticOnNhd ℝ (fun x : E => -x) univ) ∧
    (∀ (x : E) (t : ℝ), HasDerivAt (fun s => radial s x) (-radial t x) t) ∧
    (∀ (u : ℝ → E) a b, a ≤ b → ContinuousOn u (Icc a b) →
      (∀ t ∈ Ico a b, HasDerivWithinAt u (-u t) (Ici t) t) →
      ∀ t ∈ Icc a b, u t = radial (t-a) (u a)) ∧
    (∀ U : Set E, 0 ∉ U →
      (∀ x, x ∈ approaching U ↔ ∀ r ∈ Ioc (0:ℝ) 1, r • x ∈ U) ∧
      (IsOpen U → IsGδ (approaching U)) ∧
      (IsOpen U → Convex ℝ U → 0 ∈ closure U → approaching U = U))

def realization : Prop := ∀ q : ℕ → ℝ, IsOpen (domain q) ∧ IsPathConnected (domain q) ∧
    (0:Plane) ∈ frontier (domain q) ∧
    Tendsto (obstacle q) atTop (𝓝 0) ∧
    (∀ a, line a ∈ domain q) ∧ line ⁻¹' approaching (domain q) = (range q)ᶜ

def irregularity : Prop := ∃ q : ℕ → ℝ,
    line ⁻¹' approaching (domain q) = {a | Irrational a} ∧
    ∀ a b : ℝ, a < b → ¬ ∃ (k : ℕ) (S : Fin k → Set ℝ), (∀ i, Convex ℝ (S i)) ∧
      (Ioo a b ∩ (line ⁻¹' approaching (domain q))) = ⋃ i, S i

def orbitImage {X : Type*} (D : ℝ → Set X) (φ : ℝ → X → X) (x : X) : Set X :=
  {y | ∃ t, x ∈ D t ∧ φ t x = y}

def generalStructure : Prop := ∀ {X : Type} [MetricSpace X] (U : Set X) (p : X)
    (D : ℝ → Set X) (φ : ℝ → X → X), IsOpen U →
    (∀ t, IsOpen (D t)) → (∀ t, ContinuousOn (φ t) (D t)) →
    IsGδ {x | x ∈ U ∧ p ∈ closure (orbitImage D φ x)}

abbrev Space := ℝ × ℝ × ℝ
def sectionLine (a : ℝ) : Space := (1,a,0)
def sharpness : Prop := ∀ A : Set ℝ, IsGδ A → ∃ U : Set Space,
  IsOpen U ∧ IsPathConnected U ∧ (0:Space) ∈ frontier U ∧
  (∀ a, sectionLine a ∈ U) ∧ sectionLine ⁻¹' approaching U = A

theorem main : generalStructure ∧ sharpness ∧ radialFacts ∧ realization ∧ irregularity := by
  sorry

end
end OMA.S_mo_327090
