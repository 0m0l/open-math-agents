import OMAStatements.S_opg_p_vs_np

/-!
# Fixed-polynomial lower bounds for linear nondeterministic time imply `P ≠ NP`

Let `NLIN` be linear nondeterministic time in certificate form: `L ∈ NLIN` iff there is a
verifier `R` computed by a multi-stack Turing machine (`TM2ComputableInTime encodeBitPair
encodeBool R`, the conventions of `IsPolyTimeVerifier`) in time `a * (n + 1)` on inputs of
length `n`, such that `L x` holds iff some certificate `w` with `|w| ≤ |x|` has `R (x, w)`.
Let `DTIME(O(n ^ k))` be the class of languages decided by a multi-stack machine
(`TM2ComputableInTime id encodeBool L`, the conventions of `IsPolyTimeDecision`) in time
`C * (n ^ k + 1)`.

`H1` says that for every fixed `k`, some `NLIN` language is outside `DTIME(O(n ^ k))`. This is
equivalent to `PClass ≠ NPClass`: the direction proved here is the classical "universal
language" argument, and the converse is padding.

The proof of `main`, assuming `PClass = NPClass`:
* There is a universal `NLIN` problem `U ∈ NPClass` (`H2`): an input names a verifier machine,
  an input `x` and a unary time budget, and `U` asks whether some short certificate makes the
  named machine accept within the budget. Every `NLIN` language `L` reduces to `U` by a map `f`
  computable in linear time with linear output length, namely `x ↦ ⟨code of R, x, 1^(c|x|+c)⟩`.
* Under `PClass = NPClass`, `U` is decided by a machine whose running time is a polynomial `p`.
  A polynomial with natural coefficients satisfies `p(n) ≤ p(1) * (n ^ (deg p + 1) + 1)` (lemma
  `poly_bound`), so `U ∈ DTIME(O(n ^ k))` with the single exponent `k = deg p + 1 ≥ 1`.
* Composing a linear-time, linear-output map with a `DTIME(O(n ^ k))` decider stays in
  `DTIME(O(n ^ k))` for `k ≥ 1` (`H3`). Hence every `NLIN` language lies in `DTIME(O(n ^ k))`,
  which contradicts `H1` at this `k`.

`H2` (a universal machine for linear-time multi-stack verifiers, with polynomial simulation
overhead) and `H3` (sequential composition of multi-stack machines with the obvious time bound)
are constructions in the Turing-machine model. `H1` is the open core.
-/

namespace OMA.R_opg_p_vs_np_R6

open Computability Turing OMA.S_opg_p_vs_np

/-- For every exponent `k`, some language in linear nondeterministic time (a verifier running
in time `a * (n + 1)`, certificates no longer than the input) is not decided by any multi-stack
machine running in time `C * (n ^ k + 1)`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ L : List Bool → Bool,
    (∃ (a : ℕ) (R : List Bool × List Bool → Bool)
        (c : TM2ComputableInTime encodeBitPair encodeBool R),
        (∀ n : ℕ, c.time n ≤ a * (n + 1)) ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true) ∧
    ∀ C : ℕ, ¬ ∃ c : TM2ComputableInTime (id : List Bool → List Bool) encodeBool L,
      ∀ n : ℕ, c.time n ≤ C * (n ^ k + 1)

/-- A universal problem for linear nondeterministic time lies in `NPClass`: every language in
linear nondeterministic time reduces to it by a map computable in linear time whose output has
linear length. -/
def H2 : Prop :=
  ∃ U : List Bool → Bool, U ∈ NPClass ∧
    ∀ L : List Bool → Bool,
      (∃ (a : ℕ) (R : List Bool × List Bool → Bool)
          (c : TM2ComputableInTime encodeBitPair encodeBool R),
          (∀ n : ℕ, c.time n ≤ a * (n + 1)) ∧
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true) →
      ∃ (f : List Bool → List Bool) (b : ℕ),
        (∃ c : TM2ComputableInTime (id : List Bool → List Bool) (id : List Bool → List Bool) f,
          ∀ n : ℕ, c.time n ≤ b * (n + 1)) ∧
        (∀ x : List Bool, (f x).length ≤ b * (x.length + 1)) ∧
        ∀ x : List Bool, L x = U (f x)

/-- Running a linear-time map with linear output length and then a decider of running time
`a * (n ^ k + 1)`, with `k ≥ 1`, takes time `C * (n ^ k + 1)` for some `C`. -/
def H3 : Prop :=
  ∀ (D : List Bool → Bool) (f : List Bool → List Bool) (a b k : ℕ), 1 ≤ k →
    (∃ c : TM2ComputableInTime (id : List Bool → List Bool) encodeBool D,
      ∀ n : ℕ, c.time n ≤ a * (n ^ k + 1)) →
    (∃ c : TM2ComputableInTime (id : List Bool → List Bool) (id : List Bool → List Bool) f,
      ∀ n : ℕ, c.time n ≤ b * (n + 1)) →
    (∀ x : List Bool, (f x).length ≤ b * (x.length + 1)) →
    ∃ C : ℕ, ∃ c : TM2ComputableInTime (id : List Bool → List Bool) encodeBool
        (fun x => D (f x)),
      ∀ n : ℕ, c.time n ≤ C * (n ^ k + 1)

/-- A polynomial with natural coefficients is bounded by `p(1) * (n ^ (deg p + 1) + 1)`. -/
theorem poly_bound (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1 * (n ^ (p.natDegree + 1) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    apply Finset.sum_le_sum
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp [Nat.pos_iff_ne_zero.mp hi]
  · rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    simp only [one_pow, mul_one]
    apply Nat.mul_le_mul_left
    have h1 : n ^ i ≤ n ^ (p.natDegree + 1) :=
      Nat.pow_le_pow_right hn (by have := Finset.mem_range.mp hi; omega)
    omega

/-- A language in `PClass` has a decider running in time `C * (n ^ k + 1)` for a single
exponent `k ≥ 1`. -/
theorem fixed_poly_of_mem_PClass (U : List Bool → Bool) (hU : U ∈ PClass) :
    ∃ (k a : ℕ), 1 ≤ k ∧ ∃ c : TM2ComputableInTime (id : List Bool → List Bool) encodeBool U,
      ∀ n : ℕ, c.time n ≤ a * (n ^ k + 1) := by
  obtain ⟨c⟩ := hU
  exact ⟨c.time.natDegree + 1, c.time.eval 1, by omega, c.toTM2ComputableInTime,
    fun n => poly_bound c.time n⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_p_vs_np.main := by
  intro h1 h2 h3 same
  obtain ⟨U, hU, hred⟩ := h2
  have hUP : U ∈ PClass := by
    rw [same]
    exact hU
  obtain ⟨k, a, hk, hdec⟩ := fixed_poly_of_mem_PClass U hUP
  obtain ⟨L, hlin, hnot⟩ := h1 k
  obtain ⟨f, b, hf, hlen, hLU⟩ := hred L hlin
  obtain ⟨C, hC⟩ := h3 U f a b k hk hdec hf hlen
  have hL : L = fun x => U (f x) := funext hLU
  subst hL
  exact hnot C hC

end OMA.R_opg_p_vs_np_R6
