import Mathlib

/-!
# Are these convex cones polyhedral?

Source: https://mathoverflow.net/questions/266016 (GreginGre, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "Let `n ≥ 2` be an integer, let `𝒢` be a family of finite groups. I denote by `[n]`
the set of nonempty subsets of `{1, 2, …, n}`. For any `G ∈ 𝒢`, any subgroups `G_1, …, G_n` and
any `α ∈ [n]`, set `G_α = ⋂_{i ∈ α} G_i`. I will denote by `γ_n(𝒢) ⊂ ℝ^{2^n - 1}` the set of
conic combinations (i.e. the set of linear combinations with non negative real coefficients)
of the vectors of the form `(log_2([G : G_α]))_{α ∈ [n]}`, where `G ∈ 𝒢` and `G_1, …, G_n` are
subgroups of `G`.

Question 1. Let `p` be a given prime number. If `𝒢` is the family of finite dimensional
`𝔽_p`-vector spaces, is `γ_n(𝒢)` polyhedral (i.e. described by a finite number of
inequalities)?"

`main` states the positive answer to Question 1, for every prime `p` and every `n ≥ 2`.

Reading choices, where the source leaves something implicit:
* A finite-dimensional `𝔽_p`-vector space is taken to be `𝔽_p^d` for some `d` (every one is
  isomorphic to such a space, and the vectors only depend on the isomorphism class of the
  configuration). Its subgroups are its `𝔽_p`-subspaces.
* The index `[G : G_α]` is `p ^ (d - dim G_α)`.
* The set of conic combinations is the span of the vectors over the nonnegative reals.
* "Described by a finite number of inequalities": the cone is the set of points where finitely
  many linear forms are nonnegative (the cone contains `0` and is stable under multiplication
  by positive reals, so only homogeneous inequalities can occur).

Status (not part of the statement): no answer was posted. The author knows that the answer
is positive for `n ≤ 4`.

Not stated here: Question 2 of the source (the same for the family of finite abelian
`p`-groups).
-/

namespace OMA.S_mo_266016

open scoped NNReal

/-- The index set `[n]`: the nonempty subsets of `{1, …, n}`. -/
abbrev Idx (n : ℕ) : Type := {α : Finset (Fin n) // α.Nonempty}

/-- The vector `(log_2 [G : G_α])_α` for `G = 𝔽_p^d` and the subspaces `W 1, …, W n`. -/
noncomputable def indexVector (p n d : ℕ) [Fact p.Prime]
    (W : Fin n → Submodule (ZMod p) (Fin d → ZMod p)) : Idx n → ℝ :=
  fun α => Real.logb 2 ((p : ℝ) ^ (d - Module.finrank (ZMod p) ↥(⨅ i ∈ α.1, W i)))

/-- The cone `γ_n(𝒢)` for the family `𝒢` of finite-dimensional `𝔽_p`-vector spaces. -/
def gamma (p n : ℕ) [Fact p.Prime] : Set (Idx n → ℝ) :=
  (Submodule.span ℝ≥0
    {x : Idx n → ℝ | ∃ (d : ℕ) (W : Fin n → Submodule (ZMod p) (Fin d → ZMod p)),
      x = indexVector p n d W} : Set (Idx n → ℝ))

theorem main :
    ∀ (p n : ℕ) [Fact p.Prime], 2 ≤ n →
      ∃ F : Finset ((Idx n → ℝ) →ₗ[ℝ] ℝ), gamma p n = {x | ∀ f ∈ F, 0 ≤ f x} := by
  sorry

end OMA.S_mo_266016
