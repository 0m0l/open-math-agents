import OMAStatements.S_arxiv_2110_10294
import Mathlib

/-!
For large dimension compare vertical growth and spatial propagation with
the height from the profile x ↦ x₁. If a Cesaro limit loses its slope, the
lost slope times the speed of propagation must be paid in growth. The two
lower bounds come from waiting for a repeat and for a step to the next
coordinate hyperplane, respectively.
-/

namespace OMA.R_arxiv_2110_10294_R1
open OMA.S_arxiv_2110_10294 MeasureTheory

/-- An exponential path bound with a dimension-dependent parameter. -/
def H1 : Prop := ∀ n : ℕ, 628 ≤ n →
    ∃ c : ℝ, 1 < c ∧
      (2*c + 1/c + n - 3) / Real.log c <
        2*(n:ℝ) / (7.02056 + Real.log ((n:ℝ)/628))

/-- The two renewal rates together exceed the comparison function. -/
def H2 : Prop := ∀ n : ℕ, 628 ≤ n →
    2*(n:ℝ) / (7.02056 + Real.log ((n:ℝ)/628)) ≤
      ((n:ℝ)+1) / (harmonic (n+1) : ℝ) + ((n:ℝ)-1) / (harmonic (n-1) : ℝ)

/-- The stochastic input. Use the invariant limits from flat and unit
tilts. Here u is flat growth, s is spatial speed and v is tilted growth.
Equality of the laws would lose the full unit slope. -/
def H3 : Prop := ∀ d : ℕ, 0 < d →
    ∃ (μ ν : Measure (Heights d)) (u s v : ℝ), IsInvariant μ ∧ IsInvariant ν ∧
      ((↑(2*d : ℕ) : ℝ)+1) / (harmonic (2*d+1) : ℝ) ≤ u ∧
      ((↑(2*d : ℕ) : ℝ)-1) / (harmonic (2*d-1) : ℝ) ≤ s ∧
      (∀ c : ℝ, 1 < c → v ≤ (2*c + 1/c + ↑(2*d : ℕ) - 3) / Real.log c) ∧
      (μ = ν → u + s ≤ v)

/-- Dimensions below the range of the rate comparison. -/
def H4 : Prop := ∀ d : ℕ, 0 < d → d < 314 →
    ∃ μ ν : Measure (Heights d), IsInvariant μ ∧ IsInvariant ν ∧ μ ≠ ν

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2110_10294.main := by
  intro upper lower data small d hd
  by_cases h : d < 314
  · exact small d hd h
  have hn : 628 ≤ 2*d := by omega
  obtain ⟨μ,ν,u,s,v,hμ,hν,hu,hs,hv,hl⟩ := data d hd
  refine ⟨μ,ν,hμ,hν,?_⟩
  intro he
  obtain ⟨c,hc,helt⟩ := upper (2*d) hn
  have hlt := (hv c hc).trans_lt (helt.trans_le ((lower (2*d) hn).trans (add_le_add hu hs)))
  exact (not_lt_of_ge (hl he)) hlt

end OMA.R_arxiv_2110_10294_R1
