import OMAStatements.S_mse_3040258

/-!
# Two-variable function without separable series: a cardinality split

Reduction mse-3040258.R1. Credit: @fsoad.

The target asserts the existence of a bivariate real function that is not the pointwise
limit of a sum of separable terms. The classical proof is a counting argument, and it
splits into two genuinely non-trivial, separately provable cardinality facts:

* H1 isolates the upper bound on the family of representable functions: there are at
  most continuum many of them, because a pair (g, h) determines at most one limit f
  and there are only continuum many such pairs. This is a real uniqueness-of-limits
  plus cardinal-arithmetic lemma.
* H2 isolates the strict Cantor lower bound: there are strictly more functions
  ℝ × ℝ → ℝ than there are reals.

Neither hypothesis mentions the other or the target. The exported `main` combines them:
if every f were representable, the whole function space would inject into the
representable family, contradicting H2 via H1. This is not a conjunction split.
-/

namespace OMA.R_mse_3040258_R1

open Filter Topology Cardinal

/-- The representable functions are at most continuum many. -/
def H1 : Prop :=
  Cardinal.mk {f : ℝ → ℝ → ℝ //
    ∃ (g h : ℕ → ℝ → ℝ),
      ∀ x y : ℝ,
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, g n x * h n y) atTop (nhds (f x y))} ≤
    Cardinal.mk ℝ

/-- Cantor: strictly more binary functions on ℝ than reals. -/
def H2 : Prop :=
  Cardinal.mk ℝ < Cardinal.mk (ℝ → ℝ → ℝ)

lemma main_aux : H1 → H2 → type_of% @OMA.S_mse_3040258.main := by
  intro hcard hcantor
  classical
  by_contra h
  push_neg at h
  let Rep := {f : ℝ → ℝ → ℝ //
    ∃ (g h : ℕ → ℝ → ℝ),
      ∀ x y : ℝ,
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, g n x * h n y) atTop (nhds (f x y))}
  have hinj : Function.Injective (fun f : ℝ → ℝ → ℝ => (⟨f, h f⟩ : Rep)) := by
    intro a b hab
    exact congrArg Subtype.val hab
  have hle : Cardinal.mk (ℝ → ℝ → ℝ) ≤ Cardinal.mk Rep := Cardinal.mk_le_of_injective hinj
  have hle' : Cardinal.mk (ℝ → ℝ → ℝ) ≤ Cardinal.mk ℝ := hle.trans hcard
  exact (not_lt_of_ge hle') hcantor

theorem main : H1 → H2 → type_of% @OMA.S_mse_3040258.main := by
  exact main_aux

end OMA.R_mse_3040258_R1
