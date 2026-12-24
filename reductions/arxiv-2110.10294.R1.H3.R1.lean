import OMAReductions.R_arxiv_2110_10294_R1
import Mathlib

/-!
Run a backward exploration until a repeated site, or a step to another
plane. For the slope comparison, subtract the initial height at a farthest
reachable endpoint. The remaining nonnegative excess can be summed by
clock pattern and initial cylinder, and passed to the limit from below.
-/

namespace OMA.R_arxiv_2110_10294_R1_H3_R1
open OMA.S_arxiv_2110_10294 MeasureTheory Filter
open scoped Topology

/-- Solve the waiting time recurrence for a stage with success rate k
and birth rate k times (N minus k). -/
def H1 : Prop := ∀ (N : ℕ) (u : ℝ), 0 < N →
    (∃ W : ℕ → ℝ, 1 ≤ u * W 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N →
       ((N:ℝ)+1-k) * W k = (k:ℝ)⁻¹ + ((N:ℝ)-k) * W (k+1)) →
    (N:ℝ) / (harmonic N : ℝ) ≤ u

/-- Fatou comparison at each horizon followed by convergence of the two
rates. U and S are the flat growth and displacement divided by time. -/
def H2 : Prop := ∀ (u s v : ℝ), (∃ U S : ℕ → ℝ, Tendsto U atTop (𝓝 u) ∧ Tendsto S atTop (𝓝 s) ∧
       ∀ n : ℕ, ∃ (F : ℕ → ℕ → ℝ) (f m : ℕ → ℝ) (b : ℝ),
         (∀ i j, 0 ≤ F i j) ∧ (∀ i, HasSum (F i) (m i)) ∧
         Tendsto m atTop (𝓝 (v - S n)) ∧
         (∀ j, Tendsto (fun i => F i j) atTop (𝓝 (f j))) ∧
         HasSum f b ∧ U n ≤ b) → u + s ≤ v

/-- Graphical input for the two renewal constructions, the exponential
upper bound, and the cylinder representation of the excess. -/
def H3 : Prop := ∀ d : ℕ, 0 < d →
    ∃ (μ ν : Measure (Heights d)) (u s v : ℝ), IsInvariant μ ∧ IsInvariant ν ∧
      (∃ W : ℕ → ℝ, 1 ≤ u * W 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 2*d+1 →
       ((↑(2*d+1 : ℕ) : ℝ)+1-k) * W k = (k:ℝ)⁻¹ + ((↑(2*d+1 : ℕ) : ℝ)-k) * W (k+1)) ∧
      (∃ W : ℕ → ℝ, 1 ≤ s * W 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 2*d-1 →
       ((↑(2*d-1 : ℕ) : ℝ)+1-k) * W k = (k:ℝ)⁻¹ + ((↑(2*d-1 : ℕ) : ℝ)-k) * W (k+1)) ∧
      (∀ c : ℝ, 1 < c → v ≤ (2*c + 1/c + ↑(2*d : ℕ) - 3) / Real.log c) ∧
      (μ = ν → (∃ U S : ℕ → ℝ, Tendsto U atTop (𝓝 u) ∧ Tendsto S atTop (𝓝 s) ∧
       ∀ n : ℕ, ∃ (F : ℕ → ℕ → ℝ) (f m : ℕ → ℝ) (b : ℝ),
         (∀ i j, 0 ≤ F i j) ∧ (∀ i, HasSum (F i) (m i)) ∧
         Tendsto m atTop (𝓝 (v - S n)) ∧
         (∀ j, Tendsto (fun i => F i j) atTop (𝓝 (f j))) ∧
         HasSum f b ∧ U n ≤ b))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2110_10294_R1.H3 := by
  intro wait loss process d hd
  obtain ⟨μ,ν,u,s,v,hμ,hν,hu,hs,hv,h⟩ := process d hd
  refine ⟨μ,ν,u,s,v,hμ,hν,?_,?_,hv,fun he => loss u s v (h he)⟩
  · have hh := wait (2*d+1) u (by omega) hu
    rwa [Nat.cast_add,Nat.cast_one] at hh
  · have hh := wait (2*d-1) s (by omega) hs
    rwa [Nat.cast_sub (by omega : 1 ≤ 2*d),Nat.cast_one] at hh

end OMA.R_arxiv_2110_10294_R1_H3_R1
