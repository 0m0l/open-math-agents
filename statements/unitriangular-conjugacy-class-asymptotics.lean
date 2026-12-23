import Mathlib

/-!
# Asymptotics of the number of conjugacy classes of the unitriangular group

Source: https://arxiv.org/abs/2612.04923 (Conjecture 1.1; closed form of `K_n` from Theorem 1.3)

For a prime power `q`, let `UT_n(q)` be the group of `n × n` upper unitriangular matrices over
the finite field `𝔽_q` (upper triangular, every diagonal entry `1`), and let `N_n(q)` be its
number of conjugacy classes (equivalently, of irreducible complex representations).
Let `ν(n) = ⌊n(n+6)/12⌋`.

Conjecture 1.1 of the source: for `n ≥ 1`, `N_n(q) ∼ K_n q^ν(n)` as `q → ∞`, where `K_n` is the
number of 3-noncrossing set partitions `Λ` of `[n] = {1, …, n}` with `Arc(Λ) + m_odd(Λ) = ν(n)`.
Here an arc of `Λ` is a pair `(i, j)` with `i < j` that are consecutive elements of one part,
and `Arc(Λ)` is the set of arcs (in the sum, its size); `Λ` is 3-crossing if it has arcs
`(i, i')`, `(j, j')`, `(k, k')` with `i < j < k < i' < j' < k'`, and 3-noncrossing otherwise;
for `k ≥ 1` a `k`-chain is a sequence `i_0 < i_1 < ⋯ < i_(k+2)` in `[n]` such that `(i_j, i_(j+2))`
is an arc for every `0 ≤ j ≤ k`; a maximal chain is a `k`-chain that cannot be extended to a
`(k+1)`-chain on either side, and `k` is its length; `m_odd(Λ)` is the number of maximal chains
of odd length.
Theorem 1.3 of the source evaluates this count: `K_n = n / gcd(n, 6)` for `n ≠ 7`, and
`K_7 = 8`. The problem, as posed with this closed form, is to prove or refute: for every
`n ≥ 1`, `N_n(q) ∼ K_n q^ν(n)` as `q → ∞` over prime powers.

Conventions:
- `n : ℕ` with `1 ≤ n`, as in the source.
- `UT n F` is the subgroup of `GL (Fin n) F` of the matrices that are upper triangular
  (`Matrix.IsUpperTriangular`: entries below the diagonal vanish, for the usual order of `Fin n`)
  and have every diagonal entry equal to `1`. Every such matrix is invertible (determinant `1`),
  so this is the whole unitriangular group. `N_n` is `Nat.card (ConjClasses (UT n F))`:
  conjugacy classes of this group itself (conjugation by unitriangular matrices only, not by
  all of `GL`).
- `q → ∞ over prime powers`: the statement quantifies over all finite fields `F : Type` and puts
  `q = Fintype.card F`. Every finite field has prime power order, every prime power `p ^ k`
  (`k ≥ 1`) is the order of `GaloisField p k`, and finite fields of the same order are
  isomorphic (`FiniteField.ringEquivOfCardEq`), which carries `UT n F` isomorphically onto
  `UT n F'`. So `N_n(q)` depends only on `q`, and the condition below is the limit along
  all prime powers.
- `∼` is asymptotic equivalence, written as the ratio tending to `1`: for every `ε > 0` there is
  `Q` such that every finite field with `Q ≤ q` has `|N_n(q) / (K_n q^ν(n)) - 1| < ε`.
  The denominator is positive (`K_n ≥ 1` for `n ≥ 1`, and `q ≥ 2`), so the real division is
  never a division by zero.
- `K n` is the closed form of Theorem 1.3, which the source proves equal to the set-partition
  count of Conjecture 1.1 for every `n ≥ 1` (so the combinatorial definition is not needed);
  `n / Nat.gcd n 6` is exact division in `ℕ` (the gcd divides `n`).
- `nu n = n * (n + 6) / 12` uses division in `ℕ`, which rounds down: this is the floor.
- The claim is stated as the source conjectures it (the positive direction); a refutation
  proves its negation.

Credit: @cenyejinxi
-/

namespace OMA.S_unitriangular_conjugacy_class_asymptotics

/-- The upper unitriangular group `UT_n(F)`: the elements of `GL (Fin n) F` that are upper
triangular with every diagonal entry equal to `1`. -/
def UT (n : ℕ) (F : Type) [Field F] : Subgroup (Matrix.GeneralLinearGroup (Fin n) F) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) F).IsUpperTriangular ∧
    ∀ i, (g : Matrix (Fin n) (Fin n) F) i i = 1}
  one_mem' := by
    refine ⟨?_, fun i => ?_⟩
    · rw [Units.val_one]
      exact Matrix.blockTriangular_one
    · rw [Units.val_one, Matrix.one_apply_eq]
  mul_mem' := by
    intro a b ha hb
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    refine ⟨?_, fun i => ?_⟩
    · rw [Units.val_mul]
      exact ha.mul hb
    · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [ha' i, hb' i, one_mul]
      · intro k _ hk
        rcases hk.lt_or_gt with h | h
        · rw [ha h, zero_mul]
        · rw [hb h, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
  inv_mem' := by
    intro a ha
    obtain ⟨ha, ha'⟩ := ha
    have hinv : ((a⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
        Matrix (Fin n) (Fin n) F).IsUpperTriangular := by
      rw [Matrix.coe_units_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular ha
    refine ⟨hinv, fun i => ?_⟩
    have h1 : ((a⁻¹ * a : Matrix.GeneralLinearGroup (Fin n) F) :
        Matrix (Fin n) (Fin n) F) i i = 1 := by
      rw [inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i, ha' i, mul_one] at h1
    · exact h1
    · intro k _ hk
      rcases hk.lt_or_gt with h | h
      · rw [hinv h, zero_mul]
      · rw [ha h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- `ν(n) = ⌊n(n+6)/12⌋` (division in `ℕ` rounds down). -/
def nu (n : ℕ) : ℕ := n * (n + 6) / 12

/-- `K_n = n / gcd(n, 6)` for `n ≠ 7`, and `K_7 = 8` (Theorem 1.3 of the source). -/
def K (n : ℕ) : ℕ := if n = 7 then 8 else n / Nat.gcd n 6

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
      ∀ (F : Type) [Field F] [Fintype F], Q ≤ Fintype.card F →
        |(Nat.card (ConjClasses (UT n F)) : ℝ) / ((K n : ℝ) * (Fintype.card F : ℝ) ^ nu n) - 1|
          < ε := by
  sorry

end OMA.S_unitriangular_conjugacy_class_asymptotics
