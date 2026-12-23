import Mathlib

/-!
# Order bounded operators into L^p are p-summing (Lemma 2.2)

Source: https://arxiv.org/abs/2505.16109 (Section 2.1, `\begin{lem}\label{order}`,
`main.tex` lines 207-212, citing Diestel-Jarchow-Tonge Propositions 5.5 and 5.18)
Credit: @yhay81

Claim: Let `X` be a complex Banach space, `p ≥ 1`, and `(Ω, Σ, m)` a measure space. If a bounded
linear operator `T : X → L^p(Ω, m)` is order bounded — i.e., there exists a non-negative
`h ∈ L^p(Ω, m)` such that `|T f| ≤ h` `m`-a.e. for every `f` in the open unit ball `B_X` —
then `T` is `p`-summing with `π_p(T) ≤ ‖sup_{f ∈ B_X} |T f|‖_{L^p(Ω, m)}`.

Conventions:
- `weakLpNorm p x` is `sup_{φ ∈ B_{X*}} (∑ i, ‖φ (x i)‖^p)^(1/p)` over the open unit ball
  `B_{X*} = {φ : StrongDual ℂ X | ‖φ‖ < 1}` (matching the paper's notation `B_X` for the open
  unit ball, `main.tex` line 183).
- `IsPSummingConst p T C` asserts `0 ≤ C` and `(∑ i, ‖T (x i)‖^p)^(1/p) ≤ C * weakLpNorm p x`
  for every finite family `x : Fin n → X` (so `T` is `p`-summing with `π_p(T) ≤ C`).
- The conclusion states `IsPSummingConst p T ‖h‖_{L^p(Ω, m)}` for every non-negative
  `h ∈ L^p(Ω, m)` dominating `{|T f| : f ∈ B_X}` `m`-a.e.; in particular this holds for the
  lattice supremum `h = sup_{f ∈ B_X} |T f|` (and yields `π_p(T) ≤ ‖sup_{f ∈ B_X} |T f|‖_{L^p}`),
  without requiring a separate formalization of Dedekind-complete Banach lattice suprema.
- We state the result over `ℂ` (matching the paper's complex Banach and Fock spaces).

Not stated here: Theorem 1.1 (`\label{main}`), Lemma 2.3 (`\label{mul}`), and the weighted Fock
space Carleson/composition operator results in Sections 3-4.
-/

namespace OMA.S_arxiv_2505_16109

open MeasureTheory

/-- Weak `ℓ^p` norm of a finite sequence `x : Fin n → X`, computed over the open unit ball
of the continuous dual `StrongDual ℂ X`. -/
noncomputable def weakLpNorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p : ℝ) {n : ℕ} (x : Fin n → X) : ℝ :=
  sSup {r : ℝ | ∃ φ : StrongDual ℂ X, ‖φ‖ < 1 ∧
    r = (∑ i : Fin n, ‖φ (x i)‖ ^ p) ^ (1 / p)}

/-- `C` is an admissible `p`-summing constant for `T : X →L[ℂ] Y`, i.e., `T` is `p`-summing
and `π_p(T) ≤ C`. -/
def IsPSummingConst {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (p : ℝ) (T : X →L[ℂ] Y) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → X),
    (∑ i : Fin n, ‖T (x i)‖ ^ p) ^ (1 / p) ≤ C * weakLpNorm p x

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (Ω : Type) [MeasurableSpace Ω] (m : Measure Ω)
      (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
      (T : X →L[ℂ] Lp ℂ (ENNReal.ofReal p) m)
      (h : Ω → ℝ),
      (∀ᵐ ω ∂m, 0 ≤ h ω) →
      MemLp h (ENNReal.ofReal p) m →
      (∀ x : X, ‖x‖ < 1 → ∀ᵐ ω ∂m, ‖(T x : Ω → ℂ) ω‖ ≤ h ω) →
      IsPSummingConst p T (eLpNorm h (ENNReal.ofReal p) m).toReal := by
  sorry

end OMA.S_arxiv_2505_16109
