import Mathlib

/-!
# Recovering pair correlations from high excursions
https://mathoverflow.net/questions/396531

At a single threshold, compare the overlap with triangularly smoothed
counts of ordered pairs (diagonal included), both on the set of heights
and with full analytic multiplicities. The error bounds use only one-point masses.
For the separate inverse problem use the family of localized two-point correlations (Lebesgue overlaps at
strictly positive lags), at all levels above any occupied floor. This is an
exact inverse formula, not an assertion of stability or sufficiency of one
unmarked excursion set. Heights are absolute, so the offset in the question
is obtained by subtracting y. Only the observations use the short window.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_396531

def line (t : ℝ) : ℂ := ⟨1/2, t⟩

def strip : Set ℂ := {z | 0 < z.re ∧ z.re < 1}

def window (T θ y : ℝ) : Set ℝ :=
  Ioo (y - (Real.log T) ^ θ / 2) (y + (Real.log T) ^ θ / 2)

def high (b : ℝ) : Set ℝ :=
  {t | riemannZeta (line t) ≠ 0 ∧ b < Real.log ‖riemannZeta (line t)‖}

/-- Both members of the pair must be in the observation region. -/
def overlap (E U : Set ℝ) (d : ℝ) : ℝ≥0∞ :=
  volume {t | t ∈ U ∧ t + d ∈ U ∧ t ∈ E ∧ t + d ∈ E}

def active (W : Set ℝ) (h : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ 0 < overlap (high h) W d

/-- The inverse problem uses only the measured overlaps. The unknown
holomorphic field has real trace, in squared modulus units. -/
def fits (W : Set ℝ) (h : ℝ) (F : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ F strip ∧ (∀ t : ℝ, (F (line t)).im = 0) ∧
  ∀ b : ℝ, h ≤ b → ∀ U : Set ℝ, IsOpen U → U ⊆ W → ∀ d : ℝ, 0 < d →
    overlap {t | Real.exp (2*b) < (F (line t)).re} U d = overlap (high b) U d

/-- Count with analytic multiplicity throughout the open critical strip. -/
def weight (F : ℂ → ℂ) (t x : ℝ) : ℕ :=
  if 0 < x ∧ x < 1 then analyticOrderNatAt F (⟨x,t⟩ : ℂ) else 0

def countAt (F : ℂ → ℂ) (t : ℝ) : ℕ := ∑ᶠ x, weight F t x

def recovered (F : ℂ → ℂ) (t : ℝ) : ℕ := countAt F t / 2

/-- Ordered pairs, including the diagonal, with an arbitrary test kernel. -/
def pairs (m : ℝ → ℕ) (J : Set ℝ) (K : ℝ → ℝ → ℝ) : ℝ :=
  ∑ᶠ t, ∑ᶠ u, J.indicator (fun t => (m t : ℝ) *
    J.indicator (fun u => (m u : ℝ) * K t u) u) t

/-- Montgomery's interval formulation with the unit atom at zero.
The statement concerns the ordinates, with no assumption of simplicity. -/
def montgomery (m : ℝ → ℕ) : Prop :=
  ∀ a b : ℝ, a < b →
    Tendsto (fun X : ℝ =>
      pairs m (Ioc 0 X) (fun t u =>
        (Icc a b).indicator (fun _ => (1 : ℝ)) ((t-u)*Real.log X/(2*Real.pi))) /
        (X * Real.log X / (2*Real.pi))) atTop
      (𝓝 ((Icc a b).indicator (fun _ => (1 : ℝ)) 0 +
        ∫ x in a..b, 1 - Real.sinc (Real.pi*x)^2))

def tube (r x : ℝ) := Ioo (x-r) (x+r)

def tubes (S : Finset ℝ) (r : ℝ) := ⋃ x ∈ S, tube r x

/-- Each ordered pair contributes a tent centered at its signed gap. -/
def tents (S : Finset ℝ) (r d : ℝ) : ℝ≥0∞ :=
  ∑ x ∈ S, ∑ y ∈ S, ENNReal.ofReal (2*r - |(y-x)-d|)

def domain (W : Set ℝ) (d : ℝ) := {t | t ∈ W ∧ t+d ∈ W}

/-- The two one-point high masses with the actual edge truncation. -/
def margins (W : Set ℝ) (h d : ℝ) : ℝ≥0∞ :=
  volume (domain W d ∩ high h) +
  volume (domain W d ∩ ((fun t => t+d) ⁻¹' high h))

/-- At one fixed level the edge-corrected high correlation is bracketed
by zero pair sums. The upper error counts missed low points and the lower
error counts excess tube coverage. For line zeros the lower error vanishes
at all sufficiently small radii, uniformly in the lag. -/
def comparison (W : Set ℝ) (h : ℝ) (S : Finset ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → ∀ d : ℝ,
    overlap (high h) W d + volume (domain W d) ≤
      margins W h d + tents S r d + 2 * volume ((W \ high h) \ tubes S r)) ∧
  (∀ r : ℝ, 0 < r → (↑S : Set ℝ).PairwiseDisjoint (tube r) → ∀ d : ℝ,
    margins W h d + tents S r d ≤
      overlap (high h) W d + volume (domain W d) + 2 * volume (tubes S r \ (W \ high h)))

/-- The same tent kernel with the multiplicities used in Montgomery's statistic. -/
def weightedTents (Z : Finset ℝ) (r d : ℝ) : ℝ≥0∞ :=
  ∑ x ∈ Z, ∑ y ∈ Z, (↑(countAt riemannZeta x * countAt riemannZeta y) : ℝ≥0∞) *
    ENNReal.ofReal (2*r - |(y-x)-d|)

/-- The lower estimate pays at most the square of the largest ordinate
multiplicity. In particular no simplicity or critical-line hypothesis is used. -/
def weightedComparison (W : Set ℝ) (h : ℝ) (Z : Finset ℝ) : Prop :=
  let M : ℝ≥0∞ := ↑(Z.sup (countAt riemannZeta) ^ 2)
  (∀ r : ℝ, 0 < r → ∀ d : ℝ,
    overlap (high h) W d + volume (domain W d) ≤
      margins W h d + weightedTents Z r d + 2 * volume ((W \ high h) \ tubes Z r)) ∧
  (∀ r : ℝ, 0 < r → (↑Z : Set ℝ).PairwiseDisjoint (tube r) → ∀ d : ℝ,
    M * margins W h d + weightedTents Z r d ≤
      M * (overlap (high h) W d + volume (domain W d) + 2 * volume (tubes Z r \ (W \ high h))))

/-- Any occupied floor works. Such a floor always exists. Local and global
statistics can both be read from the same high-point measurements. -/
theorem main : ∀ T θ y : ℝ, 1 < T → -1 < θ → y ∈ Icc T (2*T) →
    let W := window T θ y
    (∃ Z C : Finset ℝ,
      (∀ t, t ∈ Z ↔ t ∈ W ∧ ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0) ∧
      (∀ t, t ∈ C ↔ t ∈ W ∧ riemannZeta (line t) = 0) ∧
      ∀ h : ℝ, comparison W h Z ∧ weightedComparison W h Z ∧ comparison W h C ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ), (↑Z : Set ℝ).PairwiseDisjoint (tube r) ∧
          ∀ d : ℝ, margins W h d + tents C r d ≤
            overlap (high h) W d + volume (domain W d)) ∧
    (∀ h, active W h ↔ (W ∩ high h).Nonempty) ∧
    (∃ h, active W h) ∧
    (montgomery (countAt riemannZeta) ↔
      ∃ h F, active W h ∧ fits W h F ∧ montgomery (recovered F)) ∧
    (∀ a b : ℝ, {z ∈ strip | z.im ∈ Icc a b ∧ riemannZeta z = 0}.Finite) ∧
    (∀ h, active W h →
      (∃ F, fits W h F) ∧
      (∀ F, fits W h F →
        (∀ b, high b = {t | Real.exp (2*b) < (F (line t)).re}) ∧
        (∀ t, countAt F t = 2 * countAt riemannZeta t) ∧
        (∀ K, pairs (countAt riemannZeta) W K = pairs (recovered F) W K)) ∧
      (montgomery (countAt riemannZeta) ↔ ∃ F, fits W h F ∧ montgomery (recovered F))) := by sorry

end OMA.S_mo_396531
