import Mathlib

/-!
# Left and right complexity of the regular module

Source: https://mathoverflow.net/questions/321995

**Question.** Let `A` be a finite dimensional algebra and `M` an `A`-module with minimal injective
coresolution `(Iᵢ)`. Define the complexity
`cx(M) = inf {t ≥ 0 | dim(Iᵢ) ≤ a·i^(t-1) for all i ≥ n₀, for some n₀ ∈ ℕ and some a ∈ ℝ}`.
Do we have `cx(ₐA) = cx(A_A)`?

Since `cx(M) = 0` exactly when `M` has finite injective dimension, a positive answer contains the
Gorenstein symmetry conjecture (`id(ₐA) < ∞` iff `id(A_A) < ∞`). The post has no answer. `main`
states the positive answer; a disproof is a finite dimensional algebra whose left and right
regular modules have different complexities.

Formalization.
* `A` is a finite dimensional algebra over a field `K`. Modules are left modules, objects of
  `ModuleCat`; the right regular module `A_A` is the left regular module of `Aᵐᵒᵖ`.
* `CoresBound B M t` says that `M` has an injective coresolution
  `0 → M → I₀ → I₁ → ⋯` (exact at `M` and at every `Iᵢ`, every `Iᵢ` injective) and that there are
  `a : ℝ` and `n₀ ≥ 1` with `length(Iᵢ) ≤ a·i^(t-1)` for all `i ≥ n₀` (real exponent; the
  lengths are finite). The minimal injective coresolution is a direct summand, termwise, of
  every injective coresolution, so such a bound holds for some coresolution exactly when it
  holds for the minimal one. Over a finite dimensional algebra the length of a module and its
  `K`-dimension differ at most by the factor `max dim S` over the simple modules `S`, so lengths
  give the same complexity as dimensions. Requiring `n₀ ≥ 1` loses nothing, as the condition
  only gets weaker when `n₀` grows.
* As in the post, `t` ranges over all reals `t ≥ 0` (type `ℝ≥0`), and `cx B M` is the infimum in
  `ℝ≥0∞` of the `t` with `CoresBound B M t`; it is `⊤` when there is no such `t`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_321995

open CategoryTheory
open scoped NNReal ENNReal

/-- `M` has an injective coresolution `0 → M → I₀ → I₁ → ⋯` whose terms have length at most
`a·i^(t-1)` for all `i ≥ n₀`, for some `a : ℝ` and `n₀ ≥ 1`. -/
def CoresBound (B : Type) [Ring B] (M : ModuleCat.{0} B) (t : ℝ≥0) : Prop :=
  ∃ (I : ℕ → ModuleCat.{0} B) (d : ∀ i : ℕ, I i ⟶ I (i + 1)) (ε : M ⟶ I 0),
    Function.Injective ε.hom ∧ LinearMap.range ε.hom = LinearMap.ker (d 0).hom ∧
      (∀ i : ℕ, LinearMap.range (d i).hom = LinearMap.ker (d (i + 1)).hom) ∧
      (∀ i : ℕ, Module.Injective B (I i)) ∧
      ∃ (a : ℝ) (n₀ : ℕ), 1 ≤ n₀ ∧ ∀ i : ℕ, n₀ ≤ i →
        Module.length B (I i) ≠ ⊤ ∧
          ((Module.length B (I i)).toNat : ℝ) ≤ a * (i : ℝ) ^ ((t : ℝ) - 1)

/-- The complexity of `M`: the infimum of the `t ≥ 0` with `CoresBound B M t`, or `⊤` if there is
none. -/
noncomputable def cx (B : Type) [Ring B] (M : ModuleCat.{0} B) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : CoresBound B M t), (t : ℝ≥0∞)

/-- For every finite dimensional algebra `A`, the left regular module `ₐA` and the right regular
module `A_A` (the left regular module of `Aᵐᵒᵖ`) have the same complexity. -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
      cx A (ModuleCat.of A A) = cx Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) := by
  sorry

end OMA.S_mo_321995
