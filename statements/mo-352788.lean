import Mathlib

/-!
# The core of complete Erdős space

Source: MathOverflow question 352788, https://mathoverflow.net/questions/352788

Let `ℓ²` be the Hilbert space of square-summable real sequences. Erdős space is
`𝔈 = {x ∈ ℓ² : x n ∈ ℚ for all n}` and complete Erdős space is
`𝔈_c = {x ∈ ℓ² : x n ∉ ℚ for all n}`. The question (Question 1) asks whether the Polish space `𝔈_c`
contains a homeomorphic copy `X` of either `𝔈` or `ℚ × 𝔈_c` whose complement `𝔈_c \ X` is
zero-dimensional. `main` states that the answer is yes: some subset `X ⊆ 𝔈_c` with
zero-dimensional complement in `𝔈_c` is homeomorphic to `𝔈` or to `ℚ × 𝔈_c`.

Formalization. `ℓ²` is `lp (fun _ : ℕ => ℝ) 2` with its norm topology, and all subsets carry the
subspace topology. Every space involved is separable and metrizable, and for such spaces
zero-dimensionality (small inductive dimension at most `0`) means having a base of clopen sets;
this is the meaning of `ZeroDim`, which in particular holds for the empty space. `ℚ` has its usual
topology, and `X ≃ₜ Y` denotes the type of homeomorphisms.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_352788

abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

def erdos : Set L2 := {x | ∀ n, ∃ q : ℚ, x n = q}

def completeErdos : Set L2 := {x | ∀ n, ∀ q : ℚ, x n ≠ q}

def ZeroDim (S : Set L2) : Prop :=
  TopologicalSpace.IsTopologicalBasis {U : Set S | IsClopen U}

theorem main :
    ∃ X ⊆ completeErdos, ZeroDim (completeErdos \ X) ∧
      (Nonempty (X ≃ₜ erdos) ∨ Nonempty (X ≃ₜ ℚ × completeErdos)) := by
  sorry

end OMA.S_mo_352788
