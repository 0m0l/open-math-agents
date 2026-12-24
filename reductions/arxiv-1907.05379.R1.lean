import OMAStatements.S_arxiv_1907_05379
import Mathlib

namespace OMA.R_arxiv_1907_05379_R1
open OMA.S_arxiv_1907_05379 Filter Finset Topology

private noncomputable def trunc (a : ℕ → ℝ) (t m : ℕ) : ℝ :=
  ∑ j ∈ range m, Real.exp (-(t : ℝ)^3) * ((t : ℝ)^3)^j / j.factorial * a j

private def criterion (f : ℕ → ℕ → ℝ) (c : ℝ) : Prop :=
  (∀ t : ℕ, 0 < t → ∀ m, f t m / t ≤ c) ∧
  ∀ r : ℝ, r < c → ∃ t : ℕ, 0 < t ∧ ∃ m, r < f t m / t

/-- Finite block tests characterize the limiting slope in both directions. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (c : ℝ),
    (∀ t, Monotone (f t)) →
    (∀ t, Tendsto (f t) atTop (𝓝 (g t))) →
    (∀ t u, g t + g u ≤ g (t+u)) →
    (Tendsto (fun t : ℕ => g t / t) atTop (𝓝 c) ↔ criterion f c)

/-- Transfer at cubic sample sizes suffices for the full sequence. -/
def H2 : Prop :=
  ∀ (a g : ℕ → ℝ) (c : ℝ), Monotone a →
    Tendsto (fun t : ℕ => (a (t^3) - g t) / t) atTop (𝓝 0) →
    (Tendsto (fun t : ℕ => g t / t) atTop (𝓝 c) ↔
      Tendsto (fun n : ℕ => a n / (n : ℝ) ^ ((1 : ℝ) / 3)) atTop (𝓝 c))

/-- Poisson block concatenation and comparison at cubes. -/
def H3 : Prop :=
  ∀ p q r : ℝ × ℝ, AffineIndependent ℝ ![p,q,r] →
    let a := expectedLongest p q r
    Monotone a ∧ (∀ t, Monotone (trunc a t)) ∧ ∃ g : ℕ → ℝ,
      (∀ t, Tendsto (trunc a t) atTop (𝓝 (g t))) ∧
      (∀ t u, g t + g u ≤ g (t+u)) ∧
      Tendsto (fun t : ℕ => (a (t^3) - g t) / t) atTop (𝓝 0)

/-- Only finite integrals are used in each test. A single strict overshoot
contradicts the upper half, independently of the lower half. -/
def H4 : Prop :=
  ∀ p q r : ℝ × ℝ, AffineIndependent ℝ ![p,q,r] →
    criterion (trunc (expectedLongest p q r)) 3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1907_05379.main := by
  intro test transfer blocks bounds p q r h
  obtain ⟨inc,step,g,lim,super,small⟩ := blocks p q r h
  exact (transfer _ g 3 inc small).mp ((test _ g 3 step lim super).mpr (bounds p q r h))

end OMA.R_arxiv_1907_05379_R1