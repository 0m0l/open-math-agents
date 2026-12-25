import Mathlib

/-!
# Online block packing with two resources: can any algorithm beat one half?

Source: https://arxiv.org/abs/2507.12357 (Ben Eliezer and Nisan)
Problem page: https://lefttosolve.com/p/finance-online-block-packing-half
Credit: @nlhoahiep

Two resources have capacity `1` in every block `t = 1, 2, 3, …`. Transaction `i` has arrival time `a_i ≥ 1`, value
`v_i ≥ 0` and demands `(w_i1, w_i2) ∈ [0, 1]²`. A fractional schedule is a family `x_i^t ≥ 0` with `x_i^t = 0` for
`t < a_i`, `∑_t x_i^t ≤ 1` for every `i`, and `∑_i x_i^t w_ij ≤ 1` for every block `t` and `j`. Its welfare up to `T`
is `∑_(t ≤ T) ∑_i x_i^t v_i`, and `OPT_T` is the largest welfare up to `T` of a fractional schedule. An online
algorithm chooses `(x_i^t)_i` from the transactions with `a_i ≤ t` (and its earlier choices), without knowing future
arrivals or `T`, and must always output a fractional schedule. `α` is achievable if some online algorithm has welfare
up to `T` at least `α · OPT_T` for every input and every `T ≥ 1`. Question: is some `α > 1/2` achievable?

Formalisation: a transaction is `(a, v, w₁, w₂)`. An input is a finite list of transactions listed in order of
arrival; the order within a block is chosen by the adversary along with the input. A deterministic online algorithm
is a map `A t V k`: in block `t` it sees the list `V` of transactions arrived so far (a prefix of the input) and
gives the amount `x_k^t` for the `k`-th of them. Its earlier choices are functions of earlier prefixes, so they need
not be passed separately. Randomisation does not help, as the expected schedule is a deterministic fractional
schedule with the same expected welfare. `main` states that some `α > 1/2` is achievable; a disproof shows that no
such `α` is.
-/

namespace OMA.S_finance_online_block_packing_half

/-- A transaction `(a, v, w₁, w₂)`: arrival time, value and the two demands. -/
abbrev Tx := ℕ × ℝ × ℝ × ℝ

/-- An input: transactions in order of arrival, with `a ≥ 1`, `v ≥ 0` and demands in `[0, 1]`. -/
def Valid (L : List Tx) : Prop :=
  L.Pairwise (fun x y => x.1 ≤ y.1) ∧
    ∀ x ∈ L, 1 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 ∧ 0 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 1

/-- `x t i = x_i^t` is a fractional schedule for the input `L`. -/
def IsSchedule (L : List Tx) (x : ℕ → Fin L.length → ℝ) : Prop :=
  (∀ t i, 0 ≤ x t i) ∧ (∀ t i, t < (L.get i).1 → x t i = 0) ∧
    (∀ i T, ∑ t ∈ Finset.range (T + 1), x t i ≤ 1) ∧
    ∀ t, ∑ i, x t i * (L.get i).2.2.1 ≤ 1 ∧ ∑ i, x t i * (L.get i).2.2.2 ≤ 1

/-- The welfare up to `T`. -/
noncomputable def welfare (L : List Tx) (x : ℕ → Fin L.length → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, ∑ i, x t i * (L.get i).2.1

/-- `OPT_T`: the largest welfare up to `T` of a fractional schedule. -/
noncomputable def opt (L : List Tx) (T : ℕ) : ℝ :=
  sSup {w | ∃ x, IsSchedule L x ∧ w = welfare L x T}

/-- The schedule produced by the online algorithm `A` on the input `L`. -/
noncomputable def schedule (A : ℕ → List Tx → ℕ → ℝ) (L : List Tx) (t : ℕ) (i : Fin L.length) : ℝ :=
  if (L.get i).1 ≤ t then A t (L.filter fun y => decide (y.1 ≤ t)) i.val else 0

/-- `α` is achievable by an online algorithm. -/
def Achievable (α : ℝ) : Prop :=
  ∃ A : ℕ → List Tx → ℕ → ℝ, ∀ L, Valid L →
    IsSchedule L (schedule A L) ∧ ∀ T, 1 ≤ T → α * opt L T ≤ welfare L (schedule A L) T

/-- Some ratio above one half is achievable. -/
theorem main : ∃ α : ℝ, 1 / 2 < α ∧ Achievable α := by
  sorry

end OMA.S_finance_online_block_packing_half
