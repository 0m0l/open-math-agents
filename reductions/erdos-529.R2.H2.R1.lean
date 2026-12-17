import OMAReductions.R_erdos_529_R2

-- Reduction erdos-529.R2.H2.R1 of step erdos-529.R2.H2
-- Credit: @green1052

/-!
# Step R2.H2: the plane, dimensions three and four, five or more dimensions

`OMA.R_erdos_529_R2.H2` is the squared core of the two questions of Erdős 529: `d 2 n ^ 2 / n`
tends to infinity, and for every `k ≥ 3` some `C` with `d k n ^ 2 ≤ C * n` eventually, where
`d k n` is the mean endpoint distance of a self-avoiding walk of `n` steps. The source page
separates the second question by dimension, and so does this reduction:

* `H1`: the first question, in the plane: for every real `M`, eventually `M * n ≤ d 2 n ^ 2`
  (open);
* `H2`: the second question in dimensions `3` and `4`: some `C` with `d k n ^ 2 ≤ C * n`
  eventually (the source page records that this is conjectured to be false);
* `H3`: the second question in five or more dimensions: some `C` with `d k n ^ 2 ≤ C * n`
  eventually (a known theorem: the self-avoiding walk is diffusive in five or more dimensions).

`main` is the case split between `k ≤ 4` and `k ≥ 5`.
-/

namespace OMA.R_erdos_529_R2_H2_R1

open Filter OMA.S_erdos_529

/-- The first question: in the plane, for every `M`, eventually `M * n ≤ d 2 n ^ 2`. -/
def H1 : Prop := ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, M * n ≤ d 2 n ^ 2

/-- The second question in dimensions three and four. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → k ≤ 4 → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, d k n ^ 2 ≤ C * n

/-- The second question in five or more dimensions (known). -/
def H3 : Prop := ∀ k : ℕ, 5 ≤ k → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, d k n ^ 2 ≤ C * n

theorem main : H1 → H2 → H3 → OMA.R_erdos_529_R2.H2 := by
  intro h1 h2 h3
  refine ⟨h1, fun k hk => ?_⟩
  by_cases h : k ≤ 4
  · exact h2 k hk h
  · exact h3 k (by omega)

end OMA.R_erdos_529_R2_H2_R1
