import Mathlib

/-!
# Pemantle's conjecture: conditional negative correlation implies conditional negative association

Source: https://arxiv.org/abs/math/0404095 (R. Pemantle, Towards a theory of negative dependence,
Section 2.2, where CNA is defined; the conjecture CNC implies CNA in the form attributed to this
paper by Kahn and Neiman, https://arxiv.org/abs/1001.0610, Section 5, and by Chan,
https://arxiv.org/abs/2509.06273, Section 1.1)

Let `μ` be a probability measure on `{0,1}^n` and let `η = (η_1, …, η_n)` have law `μ`. An event
`𝒜 ⊆ {0,1}^n` is increasing if `x ∈ 𝒜` and `x ≤ y` coordinatewise imply `y ∈ 𝒜`. Write `𝒜 ⊥ ℬ`
if the two events depend on disjoint sets of coordinates.

* `μ` is negatively correlated (NC) if `μ(η_i = η_j = 1) ≤ μ(η_i = 1) μ(η_j = 1)` for all `i ≠ j`.
* `μ` is negatively associated (NA) if `μ(𝒜 ∩ ℬ) ≤ μ(𝒜) μ(ℬ)` for all increasing `𝒜 ⊥ ℬ`.
* `μ` is CNC (resp. CNA) if for every `S ⊆ [n]` and `a ∈ {0,1}^S` with
  `μ(η_i = a_i for all i ∈ S) > 0`, the conditional measure `μ(· | η_i = a_i for all i ∈ S)` is
  NC (resp. NA).

**Conjecture (Pemantle).** Every CNC measure on `{0,1}^n` is CNA.

Pemantle himself (Section 2.2) calls `μ` CNA if each measure obtained from `μ` by conditioning on
some (or none) of the values of the variables is NA, where NA asks `E[f g] ≤ E[f] E[g]` for
increasing `f` of the variables in a set `A` and increasing `g` of the variables outside `A`; on
`{0,1}^n` this is equivalent to the event form above (split increasing functions into level sets).
His numbered conjectures there (Conjectures 1 and 2, Section 2.3) are phrased with the related
properties of his Figure 1 (CNA+, JNRD+, h-NLC+, h-NLC); the form CNC implies CNA stated here is
the one used by Kahn and Neiman and by Chan, and the one on the problem page.

Conventions:
- `{0,1}^n` is `Fin n → Bool`, with `true` for `1` and the coordinates indexed by
  `Fin n = {0, …, n-1}` instead of `[n] = {1, …, n}`; every `n : ℕ` is allowed (for `n = 0` both
  properties hold trivially).
- A probability measure on `{0,1}^n` is a weight function `μ : (Fin n → Bool) → ℝ` with `μ x ≥ 0`
  for all `x` and `∑ x, μ x = 1`, which is how Pemantle defines it (Section 1.1);
  `prob μ 𝒜 = ∑_{x ∈ 𝒜} μ x` is the probability of the event `𝒜`.
- The coordinatewise order is Mathlib's order on functions (`x ≤ y ↔ ∀ i, x i ≤ y i`, with
  `false < true`), and increasing events are the sets with `IsUpperSet`.
- An event `𝒜` depends only on the coordinates in `S` when Mathlib's `DependsOn (· ∈ 𝒜) S` holds;
  `𝒜 ⊥ ℬ` (`Perp`) means there are disjoint sets `S, T` of coordinates with `𝒜` depending only on
  `S` and `ℬ` only on `T`. This is the same as Kahn and Neiman's phrasing that no coordinate
  affects both events.
- A pinning `a ∈ {0,1}^S` is given by any `a : Fin n → Bool`, of which only the values on `S`
  matter, so the pinned events `pinned S a` are exactly the events `η_i = a_i for all i ∈ S`.
  `S = ∅` is allowed (the conditioning on none of the variables), so CNC and CNA include NC and NA
  of `μ` itself. Conditioning events of probability `0` are excluded, as in the source.
- The conditional measure is the weight function `x ↦ μ x / μ(C)` on the pinned event `C` and `0`
  off it (`condMeasure`), a probability measure on all of `{0,1}^n`, as in the problem statement;
  the pinned coordinates are constant under it, so taking instead its marginal on the free
  coordinates does not change NC or NA.
- All inequalities are non-strict, as in the source.

Not stated here: the weaker form, Kahn and Neiman's Conjecture 15 (every `R^+` measure, one for
which every reweighting `μ_W(x) ∝ μ(x) ∏_i W_i^{x_i}` with all `W_i ∈ {0} ∪ [1,∞)` is NC, is CNA),
and Pemantle's other conjectures in the source.

Credit: @cenyejinxi
-/

namespace OMA.S_pemantle_conditional_negative_correlation_implies_cna

/-- The probability `μ(𝒜) = ∑_{x ∈ 𝒜} μ x` of an event `𝒜 ⊆ {0,1}^n` under the weight function `μ`. -/
noncomputable def prob {n : ℕ} (μ : (Fin n → Bool) → ℝ) (A : Set (Fin n → Bool)) : ℝ :=
  ∑ x, A.indicator μ x

/-- The pinned event `{x : x i = a i for all i ∈ S}`. -/
def pinned {n : ℕ} (S : Set (Fin n)) (a : Fin n → Bool) : Set (Fin n → Bool) :=
  {x | ∀ i ∈ S, x i = a i}

/-- The conditional measure `μ(· | C)` as a weight function: `μ x / μ(C)` for `x ∈ C`, and `0` for
`x ∉ C`. -/
noncomputable def condMeasure {n : ℕ} (μ : (Fin n → Bool) → ℝ) (C : Set (Fin n → Bool)) :
    (Fin n → Bool) → ℝ :=
  fun x => C.indicator μ x / prob μ C

/-- `𝒜 ⊥ ℬ`: the events `𝒜` and `ℬ` depend on disjoint sets of coordinates. -/
def Perp {n : ℕ} (A B : Set (Fin n → Bool)) : Prop :=
  ∃ S T : Set (Fin n), Disjoint S T ∧
    DependsOn (fun x : Fin n → Bool => x ∈ A) S ∧ DependsOn (fun x : Fin n → Bool => x ∈ B) T

/-- Negative correlation (NC): `μ(η_i = η_j = 1) ≤ μ(η_i = 1) μ(η_j = 1)` for all `i ≠ j`. -/
def IsNC {n : ℕ} (μ : (Fin n → Bool) → ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    prob μ {x | x i = true ∧ x j = true} ≤ prob μ {x | x i = true} * prob μ {x | x j = true}

/-- Negative association (NA): `μ(𝒜 ∩ ℬ) ≤ μ(𝒜) μ(ℬ)` for all increasing events `𝒜 ⊥ ℬ`. -/
def IsNA {n : ℕ} (μ : (Fin n → Bool) → ℝ) : Prop :=
  ∀ A B : Set (Fin n → Bool), IsUpperSet A → IsUpperSet B → Perp A B →
    prob μ (A ∩ B) ≤ prob μ A * prob μ B

/-- Conditional negative correlation (CNC): for every `S` and pinning `a` whose pinned event has
positive probability, the conditional measure `μ(· | η_i = a_i for all i ∈ S)` is NC. -/
def IsCNC {n : ℕ} (μ : (Fin n → Bool) → ℝ) : Prop :=
  ∀ (S : Set (Fin n)) (a : Fin n → Bool), 0 < prob μ (pinned S a) →
    IsNC (condMeasure μ (pinned S a))

/-- Conditional negative association (CNA): for every `S` and pinning `a` whose pinned event has
positive probability, the conditional measure `μ(· | η_i = a_i for all i ∈ S)` is NA. -/
def IsCNA {n : ℕ} (μ : (Fin n → Bool) → ℝ) : Prop :=
  ∀ (S : Set (Fin n)) (a : Fin n → Bool), 0 < prob μ (pinned S a) →
    IsNA (condMeasure μ (pinned S a))

/-- **Pemantle's conjecture.** Every CNC probability measure on `{0,1}^n` is CNA. -/
theorem main : ∀ (n : ℕ) (μ : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
    IsCNC μ → IsCNA μ := by
  sorry

end OMA.S_pemantle_conditional_negative_correlation_implies_cna
