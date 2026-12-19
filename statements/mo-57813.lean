import Mathlib

/-!
# MathOverflow 57813: Stability of convex sets w.r.t. integration over [0,1]

Source: https://mathoverflow.net/questions/57813
Credit: @YevhenDiachenko0

The post asks for an argument or a counterexample to two questions from a preprint.
(1) Does Lemma 38 (if `U` is a closed convex set in a real Hausdorff locally convex space `E` and
`γ : [0,1] → E` is Riemann integrable with range in `U`, then `∫γ ∈ U`) still hold when `U` is merely
countably convex? (2) For `E = ℝ^ℕ` and the particular set `U` of all
`(s_0 - ∑_{i≥1} s_i, s_1, s_2, …)` with `s ∈ [0,1]^ℕ`, `0 < ∑_{i≥0} s_i ≤ 1`, is `∫γ = 0`
impossible for every Riemann integrable `γ` with range in `U`?
`main` settles both: (1) fails, and (2) holds (such a `γ` is impossible).

Conventions. Riemann integrability is the definition of the post (Edit 1), with partitions and tags
indexed by `ℕ` and used for indices `< k`. A path `[0,1] → E` is a function `ℝ → E` of which only
the values on `[0,1]` are used. Countably convex: for `x_i ∈ U`, `c_i ≥ 0`, `∑ c_i = 1` the series
`∑ c_i x_i` converges (unconditionally, `HasSum`) to a point of `U`; this is the most demanding
reading (it implies the reading "if the series converges then its sum is in `U`"), so the
counterexample to (1) is a counterexample under either reading.
-/

namespace OMA.S_mo_57813

/-- Riemann integrability of `γ` on `[0,1]` with integral `y`, exactly as defined in the post
(Edit 1): for every neighbourhood `V` of `y` there is `δ > 0` such that every Riemann sum
`∑_{i<k} (t_{i+1} - t_i) γ(s_i)` lies in `V` whenever `t_0 = 0`, `t_k = 1`,
`t_i ≤ s_i ≤ t_{i+1}` and `t_{i+1} - t_i < δ` for `i < k`. -/
def HasRInt {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (γ : ℝ → E) (y : E) : Prop :=
  ∀ V ∈ nhds y, ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (t s : ℕ → ℝ), t 0 = 0 → t k = 1 →
    (∀ i < k, t i ≤ s i ∧ s i ≤ t (i + 1) ∧ t (i + 1) - t i < δ) →
    (∑ i ∈ Finset.range k, (t (i + 1) - t i) • γ (s i)) ∈ V

/-- `U` is countably convex: every countable convex combination `∑ c_i x_i` of points of `U`
(with `c_i ≥ 0`, `∑ c_i = 1`) converges and its sum lies in `U`. -/
def CountablyConvex {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (U : Set E) : Prop :=
  ∀ (x : ℕ → E) (c : ℕ → ℝ), (∀ i, x i ∈ U) → (∀ i, 0 ≤ c i) → HasSum c 1 →
    ∃ y ∈ U, HasSum (fun i => c i • x i) y

/-- The set `U ⊆ ℝ^ℕ` of part (2): all `(s_0 - ∑_{i ≥ 1} s_i, s_1, s_2, …)` with
`s ∈ [0,1]^ℕ` and `0 < ∑_{i ≥ 0} s_i ≤ 1`. -/
def U2 : Set (ℕ → ℝ) :=
  {x | ∃ s : ℕ → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ Summable s ∧ 0 < ∑' i, s i ∧ ∑' i, s i ≤ 1 ∧
    x 0 = s 0 - ∑' i, s (i + 1) ∧ ∀ i, x (i + 1) = s (i + 1)}

theorem main :
    (¬ ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
        [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] (U : Set E) (γ : ℝ → E) (y : E),
        CountablyConvex U → HasRInt γ y → (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U) → y ∈ U) ∧
    (¬ ∃ γ : ℝ → (ℕ → ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U2) ∧ HasRInt γ 0) := by
  sorry

end OMA.S_mo_57813
