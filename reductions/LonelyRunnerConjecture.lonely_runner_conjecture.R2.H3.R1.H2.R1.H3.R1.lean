import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H3.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H3
-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.R1.H2.R1.lean (adapted m <= 4 base cases, generalized-margin MSS zonotope merge, and one-exception sieve)

/-
# Structural Zonotopal, Multi-Harmonic p-adic, Composite-Lifting & Signed-Relation Reduction for `R2.H3.R1.H2.R1.H3`

Reduces the high-runner collapsed prime-denominator frontier `R2.H3.R1.H2.R1.H3` (`12 ≤ k`,
`Nat.Prime (k + 1)`, `10 ≤ m ≤ k - 2`, separation `1 / (k + 1)`) into four structured regimes
(`H1..H4`), proving unconditionally in-file:

1. **Unconditional `1 ≤ r ≤ 4` Lonely Runner & Discrete Wills `1 / (2r)` Theorem**:
   - Analytic proof of Lonely Runner for `1 ≤ r ≤ 4` moving speeds (`lrc_nat_le_four`),
   - Elementary finite-grid counting proof (`lrc_half_separation`) that every subset `S` with
     `2 * S.card ≤ D` achieves separation `1 / D` (no MeasureTheory).
2. **Generalized-Margin Malikiosis-Santos-Schymura Zonotope Merge & Weakened-Separation Bootstrap**:
   - Proves `mss_gcd_sum_reduction_gen` for arbitrary `m ≥ 3`, `1 / D + 1 / (2 * ℓ) ≤ 1 / D_prev`,
   - Bootstraps the weakened-separation `5 ≤ r ≤ 9` base (`H1`, separation `1 / (r + 2)`) onto
     `m = 10` (`k ∈ {12, 16}`), tightening the subset-GCD sum bound from `78^11 / 13` to `36^9`
     (`k = 12`) and from `136^15 / 17` to `16^9` (`k = 16`), and establishing unconditional
     `(m - 1)`-subset coprimality (`∀ r₀ : Fin 10, (Finset.univ.erase r₀).gcd z = 1`).
3. **Arbitrary-Harmonic Prime Unit-Seed Sieve & Sharp Exact-Spacing Real-Time `q`-adic Concentration**:
   - Proves `multi_harmonic_prime_sieve`: every prime `q > k + 1` with
     `2 * m * ((q - 1) / (k + 1)) < q - 1` must divide some speed `z r` (all harmonics `B ≥ 1`),
   - Proves `multi_harmonic_padic_sieve` via exact-spacing real-time Hensel lifting
     (`M_q = (2 * q - 1) / (k + 1) + 1`), sharpening `H3`'s `(q - 1) / 4` to `(q - 1) / 3` on
     `k + 1 < q ≤ (3 * k + 2) / 2` and extending `q`-adic concentration to all harmonics `B ≥ 2`.
4. **Band Exclusion, Nested-Interval Non-Lacunarity & Composite GCD-Weighted Modular Lifting**:
   - Restores tight band exclusion (`∃ i j, k * z i < z j`, equivalent to `k * z 0 < z (m - 1)`)
     and nested-interval non-lacunarity directly onto the collapsed `m`-tuple `z`,
   - Proves `gcd_weighted_modular_lift` for arbitrary composite moduli `q ≥ 2`, coupled with both
     `lrc_half_separation` (`|V_q| ≤ k / 2`) and band-lift (`M ≤ k * L`).
5. **Quantitative Trigonometric Signed-Relation Obstruction via Discrete Fourier Orthogonality**:
   - Proves the general multiplier weighted signed-relation inequality for any `(b, a, D)` with
     `∑ a < D` and `10 * (b r)^2 * (D + a r) ≤ a r * (k + 1)^2` using finite exponential sums on
     `Fin (2 * ∑ b r * z r + 1)`,
   - Extracts unconditional odd-relation count bounds at `b = 1` (`8 * H ≤ N_odd * (H + 60)`),
     single-doubled multiplier odd-relation existence for every `r₀ : Fin m`, and a 32-fold
     `5+`-term odd-relation multiplicity lower bound (`32 * H ≤ N_odd_ge5 * (H + 100)`) on the
     `3`-term-sum-free branch `H4`.

Remaining regimes:
- `H1`: Finite weakened-separation bounded base (`5 ≤ r ≤ 9`, separation `1 / (r + 2)`,
  `(r - 1)`-coprime, small-divisor-sieved, `∑ T.gcd u ≤ C(r + 2, 2)^(r - 1)`).
- `H2`: Finite bounded `m = 10` (`k ∈ {12, 16}`) collapsed regime with tightened MSS bound
  (`36^9` / `16^9`), `(m - 1)`-subset coprimality, and all five new obstructions.
- `H3`: Infinite `16 ≤ k`, `11 ≤ m ≤ k - 2` collapsed regime WITH a 3-term sum `z i + z j = z l`
  and all five new obstructions.
- `H4`: Infinite `16 ≤ k`, `11 ≤ m ≤ k - 2` 3-term-sum-free collapsed regime equipped with all
  five new obstructions PLUS the unconditional 32-fold `5+`-term odd-relation multiplicity bound.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H3_R1

open Finset

-- Regime 1: Finite weakened-separation bounded base for 5 <= r <= 9 moving runners (separation 1 / (r + 2)).
def H1 : Prop :=
  ∀ (r : ℕ), 5 ≤ r → r ≤ 9 → ∀ (u : Fin r → ℕ),
    (∀ i : Fin r, 0 < u i) →
    StrictMono u →
    Finset.univ.gcd u = 1 →
    (∀ i₀ : Fin r, (Finset.univ.erase i₀).gcd u = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ r + 2 → ∃ i : Fin r, j ∣ u i) →
    (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset.erase ∅, S.gcd u) ≤
      (Nat.choose (r + 2) 2) ^ (r - 1) →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin r, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((r + 2 : ℕ) : ℝ)

-- Regime 2: Finite bounded m = 10 (k in {12, 16}) collapsed regime with tightened MSS bound
-- (36^9 for k = 12, 16^9 for k = 16), (m - 1)-coprimality, and all five new obstructions.
def H2 : Prop :=
  ∀ k, (k = 12 ∨ k = 16) → ∀ z : Fin 10 → ℕ,
  let p := k + 1
  let C := fun d => (univ.filter fun r => d ∣ z r).card
  let E := fun q a => (univ.filter fun r => q ^ a ∣ z r ∧ ¬ q ^ (a + 1) ∣ z r).card
  let S := fun ε : Fin 10 → Fin 3 => (univ.filter fun r => ε r ≠ 1).card
  (∀ r, 0 < z r) → StrictMono z → univ.gcd z = 1 → (∀ r₀, (univ.erase r₀).gcd z = 1) →
  (∀ d, 2 ≤ d → d ≤ p → ∃ r, d ∣ z r) →
  k / 2 + 1 ≤ (univ.filter fun r => ¬ p ∣ z r).card → 1 ≤ C p → C p ≤ k / 2 - 3 →
  (∀ q, Nat.Prime q → 3 ≤ q → q ≤ k → ∃ a, (∃ r, q ^ (a + 1) ∣ z r) ∧ (q - 1) / 2 < E q a) →
  (∀ q, Nat.Prime q → p < q → 20 * ((q - 1) / p) < q - 1 → ∃ r, q ∣ z r) →
  (∀ q, Nat.Prime q → p < q → (∃ r, q ∣ z r) →
    (∃ a, 1 ≤ a ∧ (∀ r, ¬ q ^ (a + 1) ∣ z r) ∧ q - 1 ≤ 2 * ((q - 1) / p) * C (q ^ a)) ∨
    (∃ a, (∃ r, q ^ (a + 1) ∣ z r) ∧ q ≤ ((2 * q - 1) / p + 1) * E q a)) →
  (∀ q c, 2 ≤ q → ¬ p ∣ q → 1 ≤ c → c < q →
    (∀ r, p ∣ z r → q ≤ p * ((c * (z r / p)) % q) ∧ p * ((c * (z r / p)) % q) ≤ k * q) →
    k / 2 ≤ (univ.filter fun r => ¬ p ∣ z r ∧ ¬ q ∣ c * z r).card) →
  k * z 0 < z 9 →
  (∃ i j : Fin 10, i.val + 1 = j.val ∧ j.val + 1 < 10 ∧ (k - 1) * z j < 2 * k * z i) →
  (∀ q, 2 ≤ q → (∀ r, ¬ q ∣ z r → 2 * q ≤ p * Nat.gcd q (z r)) →
    (∑ r ∈ univ.filter fun r => ¬ q ∣ z r, Nat.gcd q (z r)) < q →
    k / 2 < C q ∧ ∀ L M, 0 < L → (∀ r, q ∣ z r → L ≤ z r ∧ z r ≤ M) → k * L < M) →
  8 * (p ^ 2 - 110) ≤ (univ.filter fun ε : Fin 10 → Fin 3 =>
    (∑ r, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 ∧ S ε % 2 = 1).card * (p ^ 2 - 50) →
  (∀ r₀, ∃ ε : Fin 10 → Fin 3,
    (∑ r, (((ε r).val : ℤ) - 1) * (((if r = r₀ then 2 else 1) * z r : ℕ) : ℤ)) = 0 ∧ S ε % 2 = 1) →
  (∑ T ∈ (univ : Finset (Fin 10)).powerset.erase ∅, T.gcd z) ≤ (if k = 12 then 36 else 16) ^ 9 →
  ∃ t : ℝ, t ≥ 0 ∧ ∀ r, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ)

-- Regime 3: Infinite high-runner collapsed frontier (16 <= k, 11 <= m <= k - 2) WITH a 3-term sum
-- z i + z j = z l, equipped with all five new unconditional obstructions.
def H3 : Prop :=
  ∀ k m, 16 ≤ k → Nat.Prime (k + 1) → 11 ≤ m → m ≤ k - 2 → ∀ z : Fin m → ℕ,
  let p := k + 1
  let C := fun d => (univ.filter fun r => d ∣ z r).card
  let E := fun q a => (univ.filter fun r => q ^ a ∣ z r ∧ ¬ q ^ (a + 1) ∣ z r).card
  let S := fun ε : Fin m → Fin 3 => (univ.filter fun r => ε r ≠ 1).card
  (∀ r, 0 < z r) → StrictMono z → univ.gcd z = 1 →
  (∀ d, 2 ≤ d → d ≤ p → ∃ r, d ∣ z r) →
  k / 2 + 1 ≤ (univ.filter fun r => ¬ p ∣ z r).card → 1 ≤ C p → C p ≤ k / 2 - 3 →
  (∀ q, Nat.Prime q → 3 ≤ q → q ≤ k → ∃ a, (∃ r, q ^ (a + 1) ∣ z r) ∧ (q - 1) / 2 < E q a) →
  (∀ q, Nat.Prime q → p < q → 2 * m * ((q - 1) / p) < q - 1 → ∃ r, q ∣ z r) →
  (∀ q, Nat.Prime q → p < q → (∃ r, q ∣ z r) →
    (∃ a, 1 ≤ a ∧ (∀ r, ¬ q ^ (a + 1) ∣ z r) ∧ q - 1 ≤ 2 * ((q - 1) / p) * C (q ^ a)) ∨
    (∃ a, (∃ r, q ^ (a + 1) ∣ z r) ∧ q ≤ ((2 * q - 1) / p + 1) * E q a)) →
  (∀ q c, 2 ≤ q → ¬ p ∣ q → 1 ≤ c → c < q →
    (∀ r, p ∣ z r → q ≤ p * ((c * (z r / p)) % q) ∧ p * ((c * (z r / p)) % q) ≤ k * q) →
    k / 2 ≤ (univ.filter fun r => ¬ p ∣ z r ∧ ¬ q ∣ c * z r).card) →
  (∃ i j, k * z i < z j) →
  (∃ i j : Fin m, i.val + 1 = j.val ∧ j.val + 1 < m ∧ (k - 1) * z j < 2 * k * z i) →
  (∀ q, 2 ≤ q → (∀ r, ¬ q ∣ z r → 2 * q ≤ p * Nat.gcd q (z r)) →
    (∑ r ∈ univ.filter fun r => ¬ q ∣ z r, Nat.gcd q (z r)) < q →
    k / 2 < C q ∧ ∀ L M, 0 < L → (∀ r, q ∣ z r → L ≤ z r ∧ z r ≤ M) → k * L < M) →
  8 * (p ^ 2 - 10 * (m + 1)) ≤ (univ.filter fun ε : Fin m → Fin 3 =>
    (∑ r, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 ∧ S ε % 2 = 1).card * (p ^ 2 - 10 * (m + 1) + 60) →
  (∀ r₀, ∃ ε : Fin m → Fin 3,
    (∑ r, (((ε r).val : ℤ) - 1) * (((if r = r₀ then 2 else 1) * z r : ℕ) : ℤ)) = 0 ∧ S ε % 2 = 1) →
  (∃ i j l, i < j ∧ j < l ∧ z i + z j = z l) →
  p * (∑ T ∈ (univ : Finset (Fin m)).powerset.erase ∅, T.gcd z) ≤ (Nat.choose p 2) ^ (k - 1) →
  ∃ t : ℝ, t ≥ 0 ∧ ∀ r, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ)

-- Regime 4: Infinite high-runner collapsed frontier (16 <= k, 11 <= m <= k - 2) with NO 3-term sum
-- z i + z j = z l, equipped with all five new obstructions PLUS the 32-fold 5+-term odd-relation bound.
def H4 : Prop :=
  ∀ k m, 16 ≤ k → Nat.Prime (k + 1) → 11 ≤ m → m ≤ k - 2 → ∀ z : Fin m → ℕ,
  let p := k + 1
  let C := fun d => (univ.filter fun r => d ∣ z r).card
  let E := fun q a => (univ.filter fun r => q ^ a ∣ z r ∧ ¬ q ^ (a + 1) ∣ z r).card
  let S := fun ε : Fin m → Fin 3 => (univ.filter fun r => ε r ≠ 1).card
  (∀ r, 0 < z r) → StrictMono z → univ.gcd z = 1 →
  (∀ d, 2 ≤ d → d ≤ p → ∃ r, d ∣ z r) →
  k / 2 + 1 ≤ (univ.filter fun r => ¬ p ∣ z r).card → 1 ≤ C p → C p ≤ k / 2 - 3 →
  (∀ q, Nat.Prime q → 3 ≤ q → q ≤ k → ∃ a, (∃ r, q ^ (a + 1) ∣ z r) ∧ (q - 1) / 2 < E q a) →
  (∀ q, Nat.Prime q → p < q → 2 * m * ((q - 1) / p) < q - 1 → ∃ r, q ∣ z r) →
  (∀ q, Nat.Prime q → p < q → (∃ r, q ∣ z r) →
    (∃ a, 1 ≤ a ∧ (∀ r, ¬ q ^ (a + 1) ∣ z r) ∧ q - 1 ≤ 2 * ((q - 1) / p) * C (q ^ a)) ∨
    (∃ a, (∃ r, q ^ (a + 1) ∣ z r) ∧ q ≤ ((2 * q - 1) / p + 1) * E q a)) →
  (∀ q c, 2 ≤ q → ¬ p ∣ q → 1 ≤ c → c < q →
    (∀ r, p ∣ z r → q ≤ p * ((c * (z r / p)) % q) ∧ p * ((c * (z r / p)) % q) ≤ k * q) →
    k / 2 ≤ (univ.filter fun r => ¬ p ∣ z r ∧ ¬ q ∣ c * z r).card) →
  (∃ i j, k * z i < z j) →
  (∃ i j : Fin m, i.val + 1 = j.val ∧ j.val + 1 < m ∧ (k - 1) * z j < 2 * k * z i) →
  (∀ q, 2 ≤ q → (∀ r, ¬ q ∣ z r → 2 * q ≤ p * Nat.gcd q (z r)) →
    (∑ r ∈ univ.filter fun r => ¬ q ∣ z r, Nat.gcd q (z r)) < q →
    k / 2 < C q ∧ ∀ L M, 0 < L → (∀ r, q ∣ z r → L ≤ z r ∧ z r ≤ M) → k * L < M) →
  32 * (p ^ 2 - 10 * (m + 1)) ≤ (univ.filter fun ε : Fin m → Fin 3 =>
    (∑ r, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 ∧ S ε % 2 = 1 ∧ 5 ≤ S ε).card * (p ^ 2 - 10 * (m + 1) + 100) →
  (∀ r₀, ∃ ε : Fin m → Fin 3,
    (∑ r, (((ε r).val : ℤ) - 1) * (((if r = r₀ then 2 else 1) * z r : ℕ) : ℤ)) = 0 ∧ S ε % 2 = 1) →
  (∀ i j l, i < j → j < l → z i + z j ≠ z l) →
  p * (∑ T ∈ (univ : Finset (Fin m)).powerset.erase ∅, T.gcd z) ≤ (Nat.choose p 2) ^ (k - 1) →
  ∃ t : ℝ, t ≥ 0 ∧ ∀ r, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ)

section ReductionProofs

noncomputable section

/- ### Module 1: UnitAddCircle & Unconditional Small-Runner Base Cases (m = 1..4) -/

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose (n + 1) 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

private lemma unitAddCircle_dist_neg (x : ℝ) :
    dist ((-x : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, dist_zero_right, QuotientAddGroup.mk_neg, norm_neg]

private lemma unitAddCircle_dist_abs_single (x : ℝ) :
    dist ((|x| : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, unitAddCircle_dist_neg]

private lemma unitAddCircle_dist_eq_abs_of_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
    dist (x : UnitAddCircle) 0 = |x| := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  have hround_zero : round x = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
      have hint : (1 : ℤ) ≤ |round x| := Int.one_le_abs hne
      exact_mod_cast hint
    have h2 : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have h3 : |(round x : ℝ)| ≤ |x - (round x : ℝ)| + |x| := by
      calc
        |(round x : ℝ)| = |((round x : ℝ) - x) + x| := by ring_nf
        _ ≤ |(round x : ℝ) - x| + |x| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x| := by rw [abs_sub_comm]
    linarith
  rw [hround_zero, Int.cast_zero, sub_zero]

private lemma unitAddCircle_int_cast_eq_zero (z : ℤ) :
    (((z : ℝ) : UnitAddCircle)) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨z, by simp⟩

private lemma unitAddCircle_dist_ge_of_Icc (x δ : ℝ) (k : ℤ)
    (h1 : (k : ℝ) + δ ≤ x) (h2 : x ≤ (k : ℝ) + 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set m : ℤ := round x
  rcases le_or_gt m k with hmk | hkm
  · have hmk' : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
    have hle : δ ≤ x - (m : ℝ) := by linarith
    exact hle.trans (le_abs_self _)
  · have hkm1 : k + 1 ≤ m := Int.add_one_le_iff.mpr hkm
    have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm1
    have hle : δ ≤ -(x - (m : ℝ)) := by linarith
    exact hle.trans (neg_le_abs _)

private lemma unitAddCircle_dist_ge_of_Icc_zero (x δ : ℝ)
    (h1 : δ ≤ x) (h2 : x ≤ 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  refine unitAddCircle_dist_ge_of_Icc x δ 0 ?_ ?_
  · simp [h1]
  · simp [h2]

private lemma exists_subinterval_dist_ge (A B δ L : ℝ)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hLδ : L + 2 * δ ≤ 1) (hBA : 2 * L + 2 * δ ≤ B - A) :
    ∃ C D : ℝ, ∃ m : ℤ,
      A ≤ C ∧ D ≤ B ∧ D - C = L ∧ (m : ℝ) + δ ≤ C ∧ D ≤ (m : ℝ) + 1 - δ := by
  set k : ℤ := ⌊A⌋
  have hk1 : (k : ℝ) ≤ A := Int.floor_le A
  have hk2 : A < (k : ℝ) + 1 := Int.lt_floor_add_one A
  rcases le_or_gt A ((k : ℝ) + δ) with hA1 | hA1
  · refine ⟨(k : ℝ) + δ, (k : ℝ) + δ + L, k, hA1, ?_, by ring, le_rfl, ?_⟩
    · linarith
    · linarith
  · rcases le_or_gt (A + L) ((k : ℝ) + 1 - δ) with hA2 | hA2
    · refine ⟨A, A + L, k, le_rfl, ?_, by ring, hA1.le, hA2⟩
      linarith
    · refine ⟨(k : ℝ) + 1 + δ, (k : ℝ) + 1 + δ + L, k + 1, ?_, ?_, by ring, ?_, ?_⟩
      · linarith
      · linarith
      · push_cast; linarith
      · push_cast; linarith

private lemma lrc_pos_one (v : Fin 1 → ℝ) (hv : ∀ i : Fin 1, 0 < v i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 1, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((1 + 1 : ℕ) : ℝ) := by
  have hv0 : 0 < v 0 := hv 0
  refine ⟨1 / (2 * v 0), by positivity, fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  have hmul : 1 / (2 * v 0) * v 0 = (1 : ℝ) / 2 := by field_simp [ne_of_gt hv0]
  rw [hmul]
  have hcast : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [hcast]
  exact unitAddCircle_dist_ge_of_Icc_zero (1 / 2) (1 / 2) (by norm_num) (by norm_num)

private lemma lrc_pos_two (v : Fin 2 → ℝ) (hv : ∀ i : Fin 2, 0 < v i) (hmono : StrictMono v) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 2, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((2 + 1 : ℕ) : ℝ) := by
  have hv0 : 0 < v 0 := hv 0
  have hv1 : 0 < v 1 := hv 1
  have hv01 : v 0 < v 1 := hmono (by decide)
  have hcast : (1 : ℝ) / ((2 + 1 : ℕ) : ℝ) = 1 / 3 := by norm_num
  rw [hcast]
  rcases lt_or_ge (v 1) (2 * v 0) with hlt | hge
  · refine ⟨1 / (3 * v 0), by positivity, fun i => ?_⟩
    fin_cases i
    · change dist ((1 / (3 * v 0) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have hmul : 1 / (3 * v 0) * v 0 = (1 : ℝ) / 3 := by field_simp [ne_of_gt hv0]
      rw [hmul]
      exact unitAddCircle_dist_ge_of_Icc_zero (1 / 3) (1 / 3) (by norm_num) (by norm_num)
    · change dist ((1 / (3 * v 0) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have h_eq : 1 / (3 * v 0) * v 1 = v 1 / (3 * v 0) := one_div_mul_eq_div (3 * v 0) (v 1)
      rw [h_eq]
      have hlo : (1 : ℝ) / 3 ≤ v 1 / (3 * v 0) := by rw [le_div_iff₀ (by positivity)]; linarith
      have hhi : v 1 / (3 * v 0) ≤ 1 - 1 / 3 := by rw [div_le_iff₀ (by positivity)]; linarith
      exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 3) hlo hhi
  · have hlen : 2 * (0 : ℝ) + 2 * (1 / 3 : ℝ) ≤
        (2 * v 1) / (3 * v 0) - v 1 / (3 * v 0) := by
      have hsub : (2 * v 1) / (3 * v 0) - v 1 / (3 * v 0) = v 1 / (3 * v 0) := by ring
      rw [hsub, le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨C, D, m, hAC, hDB, hDC, hm1, hm2⟩ :=
      exists_subinterval_dist_ge (v 1 / (3 * v 0)) ((2 * v 1) / (3 * v 0)) (1 / 3) 0
        (by norm_num) le_rfl (by norm_num) hlen
    have hCD : C = D := by linarith
    refine ⟨C / v 1, le_div_iff₀ hv1 |>.mpr (by linarith [show (0 : ℝ) ≤ v 1 / (3 * v 0) by positivity]), fun i => ?_⟩
    fin_cases i
    · change dist ((C / v 1 * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have h1 : v 1 ≤ C * (3 * v 0) := (div_le_iff₀ (by positivity)).mp hAC
      have h2 : C * (3 * v 0) ≤ 2 * v 1 := (le_div_iff₀ (by positivity)).mp (hCD.symm ▸ hDB)
      rw [div_mul_eq_mul_div C (v 1) (v 0)]
      have hlo : (1 : ℝ) / 3 ≤ (C * v 0) / v 1 := by rw [le_div_iff₀ hv1]; linarith
      have hhi : (C * v 0) / v 1 ≤ 1 - 1 / 3 := by rw [div_le_iff₀ hv1]; linarith
      exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 3) hlo hhi
    · change dist ((C / v 1 * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      rw [div_mul_cancel₀ C (ne_of_gt hv1)]
      exact unitAddCircle_dist_ge_of_Icc C (1 / 3) m hm1 (hCD ▸ hm2)

private lemma lrc_lacunary (k : ℕ) (hk : 3 ≤ k) (v : Fin k → ℝ)
    (hv_pos : ∀ i : Fin k, 0 < v i) (hv_mono : StrictMono v)
    (hlac : ∀ i j : Fin k, i.val + 1 = j.val → j.val + 1 < k →
      ((k : ℝ) - 1) * v j ≥ 2 * (k : ℝ) * v i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  let δ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  let L : ℝ := ((k : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hL_nonneg : 0 ≤ L := by
    refine div_nonneg ?_ hk_pos.le
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hLδ_sum : L + 2 * δ ≤ 1 := by
    have heq : L + 2 * δ = 1 := by dsimp [L, δ]; push_cast; field_simp [ne_of_gt hk_pos]; ring
    exact heq.le
  have h_nested : ∀ (j : ℕ) (hj : j + 1 < k),
      ∃ a b : ℝ, 0 ≤ a ∧
        b - a = L / v ⟨j, by omega⟩ ∧
        ∀ (m : Fin k), m.val ≤ j → ∀ t : ℝ, a ≤ t → t ≤ b →
          dist ((t * v m : ℝ) : UnitAddCircle) 0 ≥ δ := by
    intro j
    induction j with
    | zero =>
      intro hj
      let i0 : Fin k := ⟨0, by omega⟩
      have hv0 : 0 < v i0 := hv_pos i0
      refine ⟨δ / v i0, (1 - δ) / v i0, by positivity, ?_, ?_⟩
      · have h1 : (1 - δ) / v i0 - δ / v i0 = (1 - 2 * δ) / v i0 := by ring
        rw [h1]; congr 1; dsimp [L, δ]; push_cast; field_simp [ne_of_gt hk_pos]; ring
      · intro m hm t hta htb
        have hm_eq : m = i0 := Fin.ext (by dsimp [i0]; omega)
        rw [hm_eq]
        have hlo : δ ≤ t * v i0 := by have := (div_le_iff₀ hv0).mp hta; linarith
        have hhi : t * v i0 ≤ 1 - δ := by have := (le_div_iff₀ hv0).mp htb; linarith
        exact unitAddCircle_dist_ge_of_Icc_zero (t * v i0) δ hlo hhi
    | succ j ih =>
      intro hj_succ
      obtain ⟨a, b, ha0, hba, h_safe⟩ := ih (by omega)
      let ij : Fin k := ⟨j, by omega⟩
      let ij1 : Fin k := ⟨j + 1, by omega⟩
      have hvj : 0 < v ij := hv_pos ij
      have hvj1 : 0 < v ij1 := hv_pos ij1
      have hlac_step : ((k : ℝ) - 1) * v ij1 ≥ 2 * (k : ℝ) * v ij := hlac ij ij1 rfl hj_succ
      have hBA : 2 * L + 2 * δ ≤ v ij1 * b - v ij1 * a := by
        have h1 : v ij1 * b - v ij1 * a = v ij1 * (L / v ij) := by rw [← mul_sub, hba]
        have h2 : 2 * L + 2 * δ = (2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
          dsimp [L, δ]; push_cast; field_simp [ne_of_gt hk_pos]; ring
        have h3 : v ij1 * (L / v ij) = (((k : ℝ) - 1) * v ij1) / (((k + 1 : ℕ) : ℝ) * v ij) := by
          dsimp [L]; ring
        rw [h1, h2, h3, div_le_div_iff₀ hk_pos (by positivity)]
        nlinarith
      obtain ⟨C, D, z, hAC, hDB, hDC, hz1, hz2⟩ :=
        exists_subinterval_dist_ge (v ij1 * a) (v ij1 * b) δ L hδ_nonneg hL_nonneg hLδ_sum hBA
      have ha_le : a ≤ C / v ij1 := (le_div_iff₀ hvj1).mpr (by linarith)
      have hb_le : D / v ij1 ≤ b := (div_le_iff₀ hvj1).mpr (by linarith)
      refine ⟨C / v ij1, D / v ij1, le_trans ha0 ha_le, ?_, ?_⟩
      · rw [← sub_div, hDC]
      · intro m hm t hta htb
        rcases Nat.of_le_succ hm with hm_le | hm_eq
        · exact h_safe m hm_le t (le_trans ha_le hta) (le_trans htb hb_le)
        · have hm_fin : m = ij1 := Fin.ext hm_eq
          rw [hm_fin]
          have hCt : C ≤ t * v ij1 := (div_le_iff₀ hvj1).mp hta
          have htD : t * v ij1 ≤ D := (le_div_iff₀ hvj1).mp htb
          exact unitAddCircle_dist_ge_of_Icc (t * v ij1) δ z (le_trans hz1 hCt) (le_trans htD hz2)
  obtain ⟨a, b, ha0, hba, h_safe⟩ := h_nested (k - 2) (by omega)
  let iprev : Fin k := ⟨k - 2, by omega⟩
  let ilast : Fin k := ⟨k - 1, by omega⟩
  have hv_prev : 0 < v iprev := hv_pos iprev
  have hv_last : 0 < v ilast := hv_pos ilast
  have hv_lt : v iprev < v ilast := hv_mono (by rw [Fin.lt_def]; dsimp [iprev, ilast]; omega)
  have h2δ_le_1 : 0 + 2 * δ ≤ 1 := by linarith
  have hBA_last : 2 * (0 : ℝ) + 2 * δ ≤ v ilast * b - v ilast * a := by
    have h1 : v ilast * b - v ilast * a = (v ilast / v iprev) * L := by rw [← mul_sub, hba]; ring
    have h_ratio : 1 ≤ v ilast / v iprev := (one_le_div hv_prev).mpr hv_lt.le
    have hL_le : 1 * L ≤ (v ilast / v iprev) * L := mul_le_mul_of_nonneg_right h_ratio hL_nonneg
    have h2δ_le_L : 2 * δ ≤ L := by
      dsimp [δ, L]; rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ hk_pos.le
      have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    linarith
  obtain ⟨C, D, z, hAC, hDB, hDC, hz1, hz2⟩ :=
    exists_subinterval_dist_ge (v ilast * a) (v ilast * b) δ 0 hδ_nonneg le_rfl h2δ_le_1 hBA_last
  have hCD : C = D := by linarith
  have ha_t : a ≤ C / v ilast := (le_div_iff₀ hv_last).mpr (by linarith)
  have ht_b : C / v ilast ≤ b := (div_le_iff₀ hv_last).mpr (by linarith)
  refine ⟨C / v ilast, le_trans ha0 ha_t, fun m => ?_⟩
  rcases le_or_gt m.val (k - 2) with hm_le | hm_gt
  · exact h_safe m hm_le (C / v ilast) ha_t ht_b
  · have hm_eq : m = ilast := Fin.ext (by dsimp [ilast]; omega)
    rw [hm_eq, div_mul_cancel₀ C (ne_of_gt hv_last)]
    exact unitAddCircle_dist_ge_of_Icc C δ z hz1 (hCD ▸ hz2)

private lemma lrc_pos_three (v : Fin 3 → ℝ) (hv : ∀ i : Fin 3, 0 < v i) (hmono : StrictMono v) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 3, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((3 + 1 : ℕ) : ℝ) := by
  have hv0 : 0 < v 0 := hv 0
  have hv1 : 0 < v 1 := hv 1
  have hv2 : 0 < v 2 := hv 2
  have h01 : v 0 < v 1 := hmono (by decide)
  have h12 : v 1 < v 2 := hmono (by decide)
  rcases le_or_gt (3 * v 0) (v 1) with hlac01 | hlt3
  · refine lrc_lacunary 3 (by omega) v hv hmono ?_
    intro i j hij hj_lt
    have hi0 : i = 0 := Fin.ext (by omega)
    have hj1 : j = 1 := Fin.ext (by omega)
    rw [hi0, hj1]
    push_cast
    linarith
  · have hcast : (1 : ℝ) / ((3 + 1 : ℕ) : ℝ) = 1 / 4 := by norm_num
    rw [hcast]
    rcases le_or_gt (7 * v 0) (3 * v 1) with hge7 | hlt7
    · have hlen : 2 * (0 : ℝ) + 2 * (1 / 4 : ℝ) ≤
          v 2 * (7 / (4 * v 1)) - v 2 * (5 / (4 * v 1)) := by
        have hsub : v 2 * (7 / (4 * v 1)) - v 2 * (5 / (4 * v 1)) = v 2 / (2 * v 1) := by ring
        rw [hsub, le_div_iff₀ (by positivity)]
        linarith
      obtain ⟨C, D, z, hAC, hDB, hDC, hz1, hz2⟩ :=
        exists_subinterval_dist_ge (v 2 * (5 / (4 * v 1))) (v 2 * (7 / (4 * v 1))) (1 / 4) 0
          (by norm_num) le_rfl (by norm_num) hlen
      have hCD : C = D := by linarith
      have ha_t : 5 / (4 * v 1) ≤ C / v 2 := (le_div_iff₀ hv2).mpr (by linarith)
      have ht_b : C / v 2 ≤ 7 / (4 * v 1) := (div_le_iff₀ hv2).mpr (by linarith)
      refine ⟨C / v 2, le_trans (by positivity) ha_t, fun i => ?_⟩
      fin_cases i
      · change dist ((C / v 2 * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
        have hlo : (1 : ℝ) / 4 ≤ C / v 2 * v 0 := by
          have h1 : 5 * v 0 / (4 * v 1) ≤ C / v 2 * v 0 := by
            have := mul_le_mul_of_nonneg_right ha_t hv0.le
            linarith [show 5 / (4 * v 1) * v 0 = 5 * v 0 / (4 * v 1) by ring]
          have h2 : (1 : ℝ) / 4 ≤ 5 * v 0 / (4 * v 1) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
          exact le_trans h2 h1
        have hhi : C / v 2 * v 0 ≤ 1 - 1 / 4 := by
          have h1 : C / v 2 * v 0 ≤ 7 * v 0 / (4 * v 1) := by
            have := mul_le_mul_of_nonneg_right ht_b hv0.le
            linarith [show 7 / (4 * v 1) * v 0 = 7 * v 0 / (4 * v 1) by ring]
          have h2 : 7 * v 0 / (4 * v 1) ≤ 1 - 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          exact le_trans h1 h2
        exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4) hlo hhi
      · change dist ((C / v 2 * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
        have hlo : ((1 : ℤ) : ℝ) + 1 / 4 ≤ C / v 2 * v 1 := by
          have := (div_le_iff₀ (by positivity)).mp ha_t
          push_cast; linarith
        have hhi : C / v 2 * v 1 ≤ ((1 : ℤ) : ℝ) + 1 - 1 / 4 := by
          have := (le_div_iff₀ (by positivity)).mp ht_b
          push_cast; linarith
        exact unitAddCircle_dist_ge_of_Icc _ (1 / 4) 1 hlo hhi
      · change dist ((C / v 2 * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
        rw [div_mul_cancel₀ C (ne_of_gt hv2)]
        exact unitAddCircle_dist_ge_of_Icc C (1 / 4) z hz1 (hCD ▸ hz2)
    · rcases le_or_gt (v 2) (3 * v 0) with hle3 | hgt3
      · refine ⟨1 / (4 * v 0), by positivity, fun i => ?_⟩
        fin_cases i
        · change dist ((1 / (4 * v 0) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
          have hmul : 1 / (4 * v 0) * v 0 = (1 : ℝ) / 4 := by field_simp [ne_of_gt hv0]
          rw [hmul]
          exact unitAddCircle_dist_ge_of_Icc_zero (1 / 4) (1 / 4) (by norm_num) (by norm_num)
        · change dist ((1 / (4 * v 0) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
          rw [one_div_mul_eq_div]
          exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
            ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))
            ((div_le_iff₀ (by positivity)).mpr (by linarith))
        · change dist ((1 / (4 * v 0) * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
          rw [one_div_mul_eq_div]
          exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
            ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))
            ((div_le_iff₀ (by positivity)).mpr (by linarith))
      · rcases le_or_gt (2 * v 0 * v 1) (v 2 * (3 * v 0 - v 1)) with hI1_long | hI1_short
        · have hlen : 2 * (0 : ℝ) + 2 * (1 / 4 : ℝ) ≤
              v 2 * (3 / (4 * v 1)) - v 2 * (1 / (4 * v 0)) := by
            have hsub : v 2 * (3 / (4 * v 1)) - v 2 * (1 / (4 * v 0)) =
                v 2 * (3 * v 0 - v 1) / (4 * v 0 * v 1) := by
              field_simp [ne_of_gt hv0, ne_of_gt hv1]
            rw [hsub, le_div_iff₀ (by positivity)]
            linarith
          obtain ⟨C, D, z, hAC, hDB, hDC, hz1, hz2⟩ :=
            exists_subinterval_dist_ge (v 2 * (1 / (4 * v 0))) (v 2 * (3 / (4 * v 1))) (1 / 4) 0
              (by norm_num) le_rfl (by norm_num) hlen
          have hCD : C = D := by linarith
          have ha_t : 1 / (4 * v 0) ≤ C / v 2 := (le_div_iff₀ hv2).mpr (by linarith)
          have ht_b : C / v 2 ≤ 3 / (4 * v 1) := (div_le_iff₀ hv2).mpr (by linarith)
          refine ⟨C / v 2, le_trans (by positivity) ha_t, fun i => ?_⟩
          fin_cases i
          · change dist ((C / v 2 * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
            have hlo : (1 : ℝ) / 4 ≤ C / v 2 * v 0 := by
              have := (div_le_iff₀ (by positivity)).mp ha_t; linarith
            have hhi : C / v 2 * v 0 ≤ 1 - 1 / 4 := by
              have h1 := mul_le_mul_of_nonneg_right ht_b hv0.le
              have h2 : 3 / (4 * v 1) * v 0 ≤ 3 / 4 := by
                rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
              linarith
            exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4) hlo hhi
          · change dist ((C / v 2 * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
            have hlo : (1 : ℝ) / 4 ≤ C / v 2 * v 1 := by
              have h1 := mul_le_mul_of_nonneg_right ha_t hv1.le
              have h2 : (1 : ℝ) / 4 ≤ 1 / (4 * v 0) * v 1 := by
                rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) (by positivity)]
                linarith
              exact le_trans h2 h1
            have hhi : C / v 2 * v 1 ≤ 1 - 1 / 4 := by
              have := (le_div_iff₀ (by positivity)).mp ht_b; linarith
            exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4) hlo hhi
          · change dist ((C / v 2 * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
            rw [div_mul_cancel₀ C (ne_of_gt hv2)]
            exact unitAddCircle_dist_ge_of_Icc C (1 / 4) z hz1 (hCD ▸ hz2)
        · rcases le_or_gt (5 * v 1) (3 * v 2) with hge5 | hlt5
          · rcases le_or_gt (3 * v 2) (7 * v 1) with hle7' | hgt7'
            · refine ⟨3 / (4 * v 1), by positivity, fun i => ?_⟩
              fin_cases i
              · change dist ((3 / (4 * v 1) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                rw [div_mul_eq_mul_div]
                exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
                  ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))
                  ((div_le_iff₀ (by positivity)).mpr (by linarith))
              · change dist ((3 / (4 * v 1) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                have hmul : 3 / (4 * v 1) * v 1 = (3 : ℝ) / 4 := by field_simp [ne_of_gt hv1]
                rw [hmul]
                exact unitAddCircle_dist_ge_of_Icc_zero (3 / 4) (1 / 4) (by norm_num) (by norm_num)
              · change dist ((3 / (4 * v 1) * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                rw [div_mul_eq_mul_div]
                refine unitAddCircle_dist_ge_of_Icc _ (1 / 4) 1 ?_ ?_
                · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
                · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
            · have hv2_lt7 : v 2 < 7 * v 0 := by nlinarith
              refine ⟨7 / (4 * v 2), by positivity, fun i => ?_⟩
              fin_cases i
              · change dist ((7 / (4 * v 2) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                rw [div_mul_eq_mul_div]
                exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
                  ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))
                  ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
              · change dist ((7 / (4 * v 2) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                rw [div_mul_eq_mul_div]
                exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
                  ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by nlinarith))
                  ((div_le_iff₀ (by positivity)).mpr (by linarith))
              · change dist ((7 / (4 * v 2) * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
                have hmul : 7 / (4 * v 2) * v 2 = (7 : ℝ) / 4 := by field_simp [ne_of_gt hv2]
                rw [hmul]
                exact unitAddCircle_dist_ge_of_Icc (7 / 4) (1 / 4) 1
                  (by push_cast; norm_num) (by push_cast; norm_num)
          · refine ⟨9 / (4 * v 2), by positivity, fun i => ?_⟩
            fin_cases i
            · change dist ((9 / (4 * v 2) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
              rw [div_mul_eq_mul_div]
              exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 4)
                ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))
                ((div_le_iff₀ (by positivity)).mpr (by linarith))
            · change dist ((9 / (4 * v 2) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
              rw [div_mul_eq_mul_div]
              refine unitAddCircle_dist_ge_of_Icc _ (1 / 4) 1 ?_ ?_
              · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
              · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
            · change dist ((9 / (4 * v 2) * v 2 : ℝ) : UnitAddCircle) 0 ≥ 1 / 4
              have hmul : 9 / (4 * v 2) * v 2 = (9 : ℝ) / 4 := by field_simp [ne_of_gt hv2]
              rw [hmul]
              exact unitAddCircle_dist_ge_of_Icc (9 / 4) (1 / 4) 2
                (by push_cast; norm_num) (by push_cast; norm_num)


private lemma lrc_nat_gcd_reduction (m : ℕ) (hm : 1 ≤ m) (w : Fin m → ℕ)
    (hw_pos : ∀ i : Fin m, 0 < w i) (hw_mono : StrictMono w)
    (h_prim : ∀ (w' : Fin m → ℕ), (∀ i : Fin m, 0 < w' i) → StrictMono w' →
      Finset.univ.gcd w' = 1 →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (w' i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin m, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
  let g : ℕ := Finset.univ.gcd w
  have i0_mem : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hg_ne : g ≠ 0 := fun hg0 =>
    Nat.ne_of_gt (hw_pos ⟨0, by omega⟩) ((Finset.gcd_eq_zero_iff.mp hg0) _ i0_mem)
  let w' : Fin m → ℕ := fun i => w i / g
  have hw_mul : ∀ i : Fin m, g * w' i = w i :=
    fun i => Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hw'_pos : ∀ i : Fin m, 0 < w' i := by
    intro i
    rcases Nat.eq_zero_or_pos (w' i) with hw'0 | hpos
    · exfalso; exact Nat.ne_of_gt (hw_pos i) (by rw [← hw_mul i, hw'0, mul_zero])
    · exact hpos
  have hw'_mono : StrictMono w' := fun i j hij =>
    lt_of_mul_lt_mul_left' (by rw [hw_mul i, hw_mul j]; exact hw_mono hij)
  have hw'_gcd : Finset.univ.gcd w' = 1 := by
    apply Nat.dvd_one.mp
    have hdvd_g : g * Finset.univ.gcd w' ∣ g * 1 := by
      rw [mul_one]; refine Finset.dvd_gcd fun i hi => ?_
      rw [← hw_mul i]; exact mul_dvd_mul_left g (Finset.gcd_dvd hi)
    exact (mul_dvd_mul_iff_left hg_ne).mp hdvd_g
  obtain ⟨t', ht'0, ht'⟩ := h_prim w' hw'_pos hw'_mono hw'_gcd
  refine ⟨t' / (g : ℝ), by positivity, fun i => ?_⟩
  have hwi_cast : (w i : ℝ) = (g : ℝ) * (w' i : ℝ) := by exact_mod_cast (hw_mul i).symm
  have h_scale : t' / (g : ℝ) * (w i : ℝ) = t' * (w' i : ℝ) := by
    rw [hwi_cast]; field_simp [Nat.cast_ne_zero.mpr hg_ne]
  rw [h_scale]; exact ht' i


private lemma unitAddCircle_dist_ge_of_mod_Icc {N p : ℕ} (hN : 0 < N) (hp : 2 ≤ p)
    (lam w : ℕ) (hlo : N ≤ p * ((lam * w) % N)) (hhi : p * ((lam * w) % N) ≤ (p - 1) * N) :
    dist (((((lam : ℝ) / (N : ℝ)) * (w : ℝ) : ℝ)) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
  let q_nat : ℕ := (lam * w) / N
  let r_nat : ℕ := (lam * w) % N
  have hdiv : N * q_nat + r_nat = lam * w := Nat.div_add_mod (lam * w) N
  have hdiv_real : (N : ℝ) * (q_nat : ℝ) + (r_nat : ℝ) = (lam : ℝ) * (w : ℝ) := by
    exact_mod_cast hdiv
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hx_eq : ((lam : ℝ) / (N : ℝ)) * (w : ℝ) = ((q_nat : ℤ) : ℝ) + (r_nat : ℝ) / (N : ℝ) := by
    push_cast
    field_simp [ne_of_gt hN_pos]
    linarith
  have hlo_real : (N : ℝ) ≤ (p : ℝ) * (r_nat : ℝ) := by exact_mod_cast hlo
  have hhi_real : (p : ℝ) * (r_nat : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast hhi
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hp1] at hhi_real
  refine unitAddCircle_dist_ge_of_Icc _ (1 / (p : ℝ)) (q_nat : ℤ) ?_ ?_
  · rw [hx_eq]
    have h1 : 1 / (p : ℝ) ≤ (r_nat : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hN_pos]
      linarith
    linarith
  · rw [hx_eq]
    have h2 : (r_nat : ℝ) / (N : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have hsub : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
        field_simp [ne_of_gt hp_pos]
      rw [hsub, div_le_div_iff₀ hN_pos hp_pos]
      linarith
    linarith

private lemma lrc_small_divisor_sieve {k j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k + 1)
    (w : Fin k → ℕ) (hnot_dvd : ∀ i : Fin k, ¬ (j ∣ w i)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  refine ⟨1 / (j : ℝ), by positivity, fun i => ?_⟩
  have hmod_ne : (1 * w i) % j ≠ 0 := by
    rw [one_mul]
    intro h0
    exact hnot_dvd i (Nat.dvd_of_mod_eq_zero h0)
  have hmod_ge : 1 ≤ (1 * w i) % j := Nat.one_le_iff_ne_zero.mpr hmod_ne
  have hmod_lt : (1 * w i) % j < j := Nat.mod_lt _ (by omega)
  have hmod_le : (1 * w i) % j ≤ j - 1 := by omega
  have hdist_j : dist ((((1 : ℝ) / (j : ℝ)) * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (j : ℝ) := by
    simpa [Nat.cast_one] using
      unitAddCircle_dist_ge_of_mod_Icc (N := j) (p := j) (by omega) hj2 1 (w i)
        (by nlinarith) (by nlinarith)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hjk_real : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hjk
  exact le_trans (one_div_le_one_div_of_le hj_pos hjk_real) hdist_j

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, 0 < n → ∃ e u : ℕ, 0 < u ∧ ¬ (p ∣ u) ∧ n = p ^ e * u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · obtain ⟨m, hm⟩ := hdvd
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hm_lt : m < n := by nlinarith
      obtain ⟨e, u, hu_pos, hnot, hmu⟩ := ih m hm_lt hm_pos
      refine ⟨e + 1, u, hu_pos, hnot, ?_⟩
      rw [hm, hmu, pow_succ]
      ring
    · exact ⟨0, n, hn, hdvd, by simp⟩

private lemma div_pow_mod_pow_succ {p m : ℕ} (hp : 2 ≤ p) (a s : ℕ) (hs : s < p ^ m) :
    ((a * p ^ m + s) % p ^ (m + 1)) / p ^ m = a % p := by
  have hpm_pos : 0 < p ^ m := pow_pos (by omega) m
  have ha_eq : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
  have hlt : (a % p) * p ^ m + s < p ^ (m + 1) := by
    have hap : a % p ≤ p - 1 := by
      have := Nat.mod_lt a (by omega : 0 < p)
      omega
    calc
      (a % p) * p ^ m + s ≤ (p - 1) * p ^ m + s :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hap) s
      _ < (p - 1) * p ^ m + p ^ m := Nat.add_lt_add_left hs _
      _ = p ^ (m + 1) := by
        rw [pow_succ']
        cases p with
        | zero => omega
        | succ p' => simp [Nat.succ_mul]
  have hrew : a * p ^ m + s = ((a % p) * p ^ m + s) + p ^ (m + 1) * (a / p) := by
    conv_lhs => rw [ha_eq]
    rw [pow_succ']
    ring
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpm_pos, Nat.div_eq_of_lt hs, zero_add]

private lemma add_mul_mod_inj {p : ℕ} (hp : Nat.Prime p) {q₀ b : ℕ} (hb : ¬ (p ∣ b)) :
    Function.Injective (fun x : Fin p => (q₀ + x.val * b) % p) := by
  intro x₁ x₂ heq
  by_contra hne
  have hval_ne : x₁.val ≠ x₂.val := fun hv => hne (Fin.ext hv)
  have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hb
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hle : q₀ + x₁.val * b ≤ q₀ + x₂.val * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b hlt.le) q₀
    have hdvd1 : p ∣ (q₀ + x₂.val * b) - (q₀ + x₁.val * b) :=
      (Nat.modEq_iff_dvd' hle).mp heq
    have hsub : (q₀ + x₂.val * b) - (q₀ + x₁.val * b) = (x₂.val - x₁.val) * b := by
      rw [Nat.add_sub_add_left, ← Nat.sub_mul]
    rw [hsub] at hdvd1
    have hdvd_diff : p ∣ x₂.val - x₁.val := hcop.dvd_of_dvd_mul_right hdvd1
    have := Nat.le_of_dvd (by omega) hdvd_diff
    omega
  · have hle : q₀ + x₂.val * b ≤ q₀ + x₁.val * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b hgt.le) q₀
    have hdvd1 : p ∣ (q₀ + x₁.val * b) - (q₀ + x₂.val * b) :=
      (Nat.modEq_iff_dvd' hle).mp heq.symm
    have hsub : (q₀ + x₁.val * b) - (q₀ + x₂.val * b) = (x₁.val - x₂.val) * b := by
      rw [Nat.add_sub_add_left, ← Nat.sub_mul]
    rw [hsub] at hdvd1
    have hdvd_diff : p ∣ x₁.val - x₂.val := hcop.dvd_of_dvd_mul_right hdvd1
    have := Nat.le_of_dvd (by omega) hdvd_diff
    omega

private lemma card_filter_eq_le_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) {f : α → β} (hf : Function.Injective f) (y : β) :
    (s.filter (fun x => f x = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hf (ha.2.trans hb.2.symm)

private theorem prime_filtering_step {k p m : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m)
    (e u : Fin k → ℕ) (hu_not : ∀ i, ¬ (p ∣ u i))
    (hlevel : ∀ j < m, (Finset.univ.filter (fun i : Fin k => e i = j)).card ≤ (p - 1) / 2) :
    ∀ t ≤ m, ∃ lam : ℕ, ¬ (p ∣ lam) ∧
      ∀ i : Fin k, m - t ≤ e i → e i < m →
        1 ≤ ((lam * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m ∧
        ((lam * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m ≤ p - 2 := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨1, ?_, fun i hge hlt => by omega⟩
    intro hdvd
    have := Nat.le_of_dvd zero_lt_one hdvd
    omega
  | succ t ih =>
    intro ht_le
    obtain ⟨lam₀, hlam₀, hprev⟩ := ih (by omega)
    let j : ℕ := m - (t + 1)
    have hj_lt : j < m := by omega
    let Sj : Finset (Fin k) := Finset.univ.filter (fun i => e i = j)
    let f_digit : Fin k → Fin p → ℕ :=
      fun i x => (((lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ (e i) * u i)) % p ^ (m + 1)) / p ^ m
    have hdigit_formula : ∀ i ∈ Sj, ∀ x : Fin p,
        f_digit i x = ((((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m) +
          x.val * (lam₀ * u i)) % p := by
      intro i hi x
      have hei : e i = j := (Finset.mem_filter.mp hi).2
      dsimp [f_digit]
      rw [hei]
      let q₀ : ℕ := ((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m
      let s₀ : ℕ := ((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) % p ^ m
      have hs₀_lt : s₀ < p ^ m := Nat.mod_lt _ (pow_pos (by omega) m)
      have hrem_decomp : (lam₀ * (p ^ j * u i)) % p ^ (m + 1) = q₀ * p ^ m + s₀ := by
        dsimp only [q₀, s₀]
        rw [mul_comm _ (p ^ m), Nat.div_add_mod]
      have hpow_add : p ^ (m - j) * p ^ j = p ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj_lt)]
      have hexpand : (lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ j * u i) =
          lam₀ * (p ^ j * u i) + (x.val * (lam₀ * u i)) * p ^ m := by
        calc
          (lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ j * u i)
            = lam₀ * (p ^ j * u i) + (x.val * (lam₀ * u i)) * (p ^ (m - j) * p ^ j) := by ring
          _ = lam₀ * (p ^ j * u i) + (x.val * (lam₀ * u i)) * p ^ m := by rw [hpow_add]
      have hmod_N : ((lam₀ * (1 + x.val * p ^ (m - j))) * (p ^ j * u i)) % p ^ (m + 1) =
          ((q₀ + x.val * (lam₀ * u i)) * p ^ m + s₀) % p ^ (m + 1) := by
        rw [hexpand]
        conv_lhs => rw [← Nat.div_add_mod (lam₀ * (p ^ j * u i)) (p ^ (m + 1)), hrem_decomp]
        have hring : p ^ (m + 1) * (lam₀ * (p ^ j * u i) / p ^ (m + 1)) + (q₀ * p ^ m + s₀) +
            x.val * (lam₀ * u i) * p ^ m =
            ((q₀ + x.val * (lam₀ * u i)) * p ^ m + s₀) +
            p ^ (m + 1) * (lam₀ * (p ^ j * u i) / p ^ (m + 1)) := by ring
        rw [hring, Nat.add_mul_mod_self_left]
      rw [hmod_N]
      exact div_pow_mod_pow_succ (by omega) (q₀ + x.val * (lam₀ * u i)) s₀ hs₀_lt
    let badFor : Fin k → Finset (Fin p) :=
      fun i => Finset.univ.filter (fun x : Fin p => f_digit i x = 0 ∨ f_digit i x = p - 1)
    have hbad_card : ∀ i ∈ Sj, (badFor i).card ≤ 2 := by
      intro i hi
      have hb_not : ¬ (p ∣ lam₀ * u i) := by
        intro hdvd
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact hlam₀ h1
        · exact hu_not i h2
      let g : Fin p → ℕ :=
        fun x => ((((lam₀ * (p ^ j * u i)) % p ^ (m + 1)) / p ^ m) + x.val * (lam₀ * u i)) % p
      have hg_inj : Function.Injective g := add_mul_mod_inj hp hb_not
      have hsub : badFor i ⊆
          (Finset.univ.filter (fun x => g x = 0)) ∪ (Finset.univ.filter (fun x => g x = p - 1)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [hdigit_formula i hi x] at hx
        rcases hx.2 with h0 | hp1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp1⟩)
      calc
        (badFor i).card ≤ ((Finset.univ.filter (fun x => g x = 0)) ∪
            (Finset.univ.filter (fun x => g x = p - 1))).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (fun x => g x = 0)).card +
            (Finset.univ.filter (fun x => g x = p - 1)).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (card_filter_eq_le_one _ hg_inj 0)
            (card_filter_eq_le_one _ hg_inj (p - 1))
        _ = 2 := rfl
    let allBad : Finset (Fin p) := Sj.biUnion badFor
    have hallBad_lt : allBad.card < p := by
      calc
        allBad.card ≤ ∑ i ∈ Sj, (badFor i).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Sj, 2 := Finset.sum_le_sum hbad_card
        _ = 2 * Sj.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * ((p - 1) / 2) := Nat.mul_le_mul_left 2 (hlevel j hj_lt)
        _ ≤ p - 1 := Nat.mul_div_le (p - 1) 2
        _ < p := by omega
    have hexists_good : (Finset.univ \ allBad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin p)) ⊆ allBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_fin] at hcard
      omega
    obtain ⟨x₀, hx₀⟩ := hexists_good
    have hx₀_not_bad : x₀ ∉ allBad := (Finset.mem_sdiff.mp hx₀).2
    let lam : ℕ := lam₀ * (1 + x₀.val * p ^ (m - j))
    have hlam_not : ¬ (p ∣ lam) := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hlam₀ h1
      · have hdvd_pow : p ∣ x₀.val * p ^ (m - j) := by
          refine dvd_mul_of_dvd_right ?_ x₀.val
          exact dvd_pow_self p (by omega)
        have hdvd_one : p ∣ 1 := (Nat.dvd_add_left hdvd_pow).mp h2
        have := Nat.le_of_dvd zero_lt_one hdvd_one
        omega
    refine ⟨lam, hlam_not, fun i hge hlt => ?_⟩
    rcases eq_or_lt_of_le hge with hei_eq | hei_gt
    · have hi_mem : i ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei_eq.symm⟩
      have hx_not_i : x₀ ∉ badFor i := fun h => hx₀_not_bad (Finset.mem_biUnion.mpr ⟨i, hi_mem, h⟩)
      have hnot_or : ¬ (f_digit i x₀ = 0 ∨ f_digit i x₀ = p - 1) := by
        intro hor
        exact hx_not_i (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hor⟩)
      have hlt_p : f_digit i x₀ < p := by
        dsimp [f_digit]
        have hlt_N := Nat.mod_lt ((lam₀ * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i))
          (pow_pos (by omega : 0 < p) (m + 1))
        rw [pow_succ] at hlt_N
        exact Nat.div_lt_of_lt_mul hlt_N
      change 1 ≤ f_digit i x₀ ∧ f_digit i x₀ ≤ p - 2
      omega
    · have hge_prev : m - t ≤ e i := by omega
      have hmod_same : (lam * (p ^ (e i) * u i)) % p ^ (m + 1) =
          (lam₀ * (p ^ (e i) * u i)) % p ^ (m + 1) := by
        dsimp [lam]
        have he_split : m - j + e i = (m + 1) + (e i - (j + 1)) := by omega
        have hexp : (lam₀ * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i) =
            lam₀ * (p ^ (e i) * u i) +
            p ^ (m + 1) * (lam₀ * x₀.val * u i * p ^ (e i - (j + 1))) := by
          calc
            (lam₀ * (1 + x₀.val * p ^ (m - j))) * (p ^ (e i) * u i)
              = lam₀ * (p ^ (e i) * u i) +
                (lam₀ * x₀.val * u i) * (p ^ (m - j) * p ^ (e i)) := by ring
            _ = lam₀ * (p ^ (e i) * u i) +
                (lam₀ * x₀.val * u i) * p ^ ((m + 1) + (e i - (j + 1))) := by
                  rw [← pow_add, he_split]
            _ = lam₀ * (p ^ (e i) * u i) +
                p ^ (m + 1) * (lam₀ * x₀.val * u i * p ^ (e i - (j + 1))) := by
                  rw [pow_add]; ring
        rw [hexp, Nat.add_mul_mod_self_left]
      rw [hmod_same]
      exact hprev i hge_prev hlt

private theorem prime_filtering_finish {k p m : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (w e u : Fin k → ℕ) (hu_not : ∀ i, ¬ (p ∣ u i))
    (hw_decomp : ∀ i, w i = p ^ (e i) * u i) (he_le : ∀ i, e i ≤ m)
    (lam : ℕ) (hlam_not : ¬ (p ∣ lam))
    (hdigits : ∀ i : Fin k, e i < m →
      1 ≤ ((lam * w i) % p ^ (m + 1)) / p ^ m ∧
      ((lam * w i) % p ^ (m + 1)) / p ^ m ≤ p - 2) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
  let N : ℕ := p ^ (m + 1)
  have hN_pos : 0 < N := pow_pos (by omega) (m + 1)
  refine ⟨(lam : ℝ) / (N : ℝ), by positivity, fun i => ?_⟩
  rcases lt_or_eq_of_le (he_le i) with hlt | heq
  · obtain ⟨hq_lo, hq_hi⟩ := hdigits i hlt
    let q_i : ℕ := ((lam * w i) % N) / p ^ m
    let s_i : ℕ := ((lam * w i) % N) % p ^ m
    have hq_lo' : 1 ≤ q_i := hq_lo
    have hq_hi' : q_i ≤ p - 2 := hq_hi
    have hs_lt : s_i < p ^ m := Nat.mod_lt _ (pow_pos (by omega) m)
    have hrem_eq : (lam * w i) % N = p ^ m * q_i + s_i :=
      (Nat.div_add_mod ((lam * w i) % N) (p ^ m)).symm
    have hN_eq : N = p * p ^ m := pow_succ' p m
    have hlo : N ≤ p * ((lam * w i) % N) := by
      rw [hrem_eq, hN_eq]
      have : p ^ m ≤ p ^ m * q_i := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have hhi : p * ((lam * w i) % N) ≤ (p - 1) * N := by
      rw [hrem_eq, hN_eq]
      have h1 : p ^ m * q_i + s_i ≤ p ^ m * (p - 2) + (p ^ m - 1) := by
        have hmul : p ^ m * q_i ≤ p ^ m * (p - 2) := Nat.mul_le_mul_left _ hq_hi'
        omega
      have h2 : p ^ m * (p - 2) + (p ^ m - 1) < p ^ m * (p - 1) := by
        have hpm_pos : 0 < p ^ m := pow_pos (by omega) m
        have hsub : p - 1 = (p - 2) + 1 := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one]
        omega
      have h3 : p ^ m * q_i + s_i ≤ p ^ m * (p - 1) := by omega
      nlinarith
    exact unitAddCircle_dist_ge_of_mod_Icc hN_pos (by omega) lam (w i) hlo hhi
  · have hwi : w i = p ^ m * u i := by rw [hw_decomp i, heq]
    have hprod_not : ¬ (p ∣ lam * u i) := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hlam_not h1
      · exact hu_not i h2
    let r_u : ℕ := (lam * u i) % p
    have hru_ge : 1 ≤ r_u := by
      refine Nat.one_le_iff_ne_zero.mpr ?_
      intro h0
      exact hprod_not (Nat.dvd_of_mod_eq_zero h0)
    have hru_lt : r_u < p := Nat.mod_lt _ (by omega)
    have hru_le : r_u ≤ p - 1 := by omega
    have hmod_eq : (lam * w i) % N = r_u * p ^ m := by
      dsimp [N]
      rw [hwi]
      have hrew : lam * (p ^ m * u i) = r_u * p ^ m + p ^ (m + 1) * ((lam * u i) / p) := by
        have hdiv := (Nat.div_add_mod (lam * u i) p).symm
        calc
          lam * (p ^ m * u i) = (lam * u i) * p ^ m := by ring
          _ = (p * ((lam * u i) / p) + r_u) * p ^ m := by rw [← hdiv]
          _ = r_u * p ^ m + p ^ (m + 1) * ((lam * u i) / p) := by rw [pow_succ']; ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hru_lt (pow_pos (by omega) m)
    have hN_eq : N = p * p ^ m := pow_succ' p m
    have hlo : N ≤ p * ((lam * w i) % N) := by
      rw [hmod_eq, hN_eq]
      nlinarith [pow_pos (by omega : 0 < p) m]
    have hhi : p * ((lam * w i) % N) ≤ (p - 1) * N := by
      rw [hmod_eq, hN_eq]
      nlinarith [pow_pos (by omega : 0 < p) m]
    exact unitAddCircle_dist_ge_of_mod_Icc hN_pos (by omega) lam (w i) hlo hhi

private lemma bs5_decidable_compression :
    ∀ (s : Fin 2) (c0 : Fin 4) (q1 : Fin 5) (c1 : Fin 4),
      ∃ (j : Fin 3) (k0 : Fin 5),
        (let r_val := s.val + 1
         let step_k := if s.val = 0 then 1 else 3
         let c_lookup := fun (c : Fin 4) (jv : ℕ) =>
           if jv = 0 then 0
           else if jv = 1 then (if c.val < 2 then 0 else 1)
           else (if c.val = 0 then 0 else if c.val < 3 then 1 else 2)
         let d0_good1 := (c_lookup c0 j.val + k0.val * r_val) % 5
         let d1_good1 := ((j.val + 1) * q1.val + c_lookup c1 j.val + k0.val * r_val) % 5
         let d0_good2 := (c_lookup c0 j.val + (k0.val + step_k) * r_val) % 5
         let d1_good2 := ((j.val + 1) * q1.val + c_lookup c1 j.val + (k0.val + step_k) * r_val) % 5
         1 ≤ d0_good1 ∧ d0_good1 ≤ 3 ∧ 1 ≤ d1_good1 ∧ d1_good1 ≤ 3 ∧
         1 ≤ d0_good2 ∧ d0_good2 ≤ 3 ∧ 1 ≤ d1_good2 ∧ d1_good2 ≤ 3) := by
  decide

private lemma bs5_decidable_same_class :
    ∀ (s : Fin 2) (c0 : Fin 4) (q1 : Fin 5) (c1 : Fin 4) (q2 : Fin 5) (c2 : Fin 4),
      ∃ (j : Fin 3) (k : Fin 5),
        (let r_val := s.val + 1
         let c_lookup := fun (c : Fin 4) (jv : ℕ) =>
           if jv = 0 then 0
           else if jv = 1 then (if c.val < 2 then 0 else 1)
           else (if c.val = 0 then 0 else if c.val < 3 then 1 else 2)
         let v0 := (c_lookup c0 j.val + k.val * r_val) % 5
         let v1 := ((j.val + 1) * q1.val + c_lookup c1 j.val + k.val * r_val) % 5
         let v2 := ((j.val + 1) * q2.val + c_lookup c2 j.val + k.val * r_val) % 5
         1 ≤ v0 ∧ v0 ≤ 3 ∧ 1 ≤ v1 ∧ v1 ≤ 3 ∧ 1 ≤ v2 ∧ v2 ≤ 3) := by
  decide

private lemma carry_code_exists {m : ℕ} (rem : ℕ) (hrem : rem < 5 ^ m) :
    ∃ c : Fin 4,
      (let c_lookup := fun (jv : ℕ) =>
         if jv = 0 then 0
         else if jv = 1 then (if c.val < 2 then 0 else 1)
         else (if c.val = 0 then 0 else if c.val < 3 then 1 else 2)
       (1 * rem) / 5 ^ m = c_lookup 0 ∧
       (2 * rem) / 5 ^ m = c_lookup 1 ∧
       (3 * rem) / 5 ^ m = c_lookup 2) := by
  have h5m_pos : 0 < 5 ^ m := pow_pos (by omega) m
  have h5m_odd : Odd (5 ^ m) := Odd.pow (by decide : Odd 5)
  obtain ⟨h_half, hh_eq⟩ := h5m_odd
  have hc1 : (1 * rem) / 5 ^ m = 0 := by rw [one_mul]; exact Nat.div_eq_of_lt hrem
  let d2 : ℕ := (2 * rem) / 5 ^ m
  let d3 : ℕ := (3 * rem) / 5 ^ m
  have hd2_lt : d2 < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hd3_lt : d3 < 3 := Nat.div_lt_of_lt_mul (by omega)
  rcases Nat.eq_zero_or_pos d2 with hd2_0 | hd2_pos
  · have h2rem_lt : 2 * rem < 5 ^ m := by
      by_contra hge
      have : 1 ≤ d2 := Nat.div_pos (by omega) h5m_pos
      omega
    have hd3_lt2 : d3 < 2 := Nat.div_lt_of_lt_mul (by omega)
    rcases Nat.eq_zero_or_pos d3 with hd3_0 | hd3_pos
    · refine ⟨⟨0, by decide⟩, ?_⟩
      dsimp; exact ⟨hc1, hd2_0, hd3_0⟩
    · have hd3_1 : d3 = 1 := by omega
      refine ⟨⟨1, by decide⟩, ?_⟩
      dsimp; exact ⟨hc1, hd2_0, hd3_1⟩
  · have hd2_1 : d2 = 1 := by omega
    have h2rem_ge : 5 ^ m ≤ 2 * rem := by
      by_contra hlt
      have : d2 = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have h2rem_gt : 5 ^ m + 1 ≤ 2 * rem := by omega
    have hd3_ge1 : 1 ≤ d3 := Nat.div_pos (by omega) h5m_pos
    rcases eq_or_lt_of_le hd3_ge1 with hd3_1 | hd3_gt1
    · refine ⟨⟨2, by decide⟩, ?_⟩
      dsimp; exact ⟨hc1, hd2_1, hd3_1.symm⟩
    · have hd3_2 : d3 = 2 := by omega
      refine ⟨⟨3, by decide⟩, ?_⟩
      dsimp; exact ⟨hc1, hd2_1, hd3_2⟩

private lemma bs5_three_unit_runners {m : ℕ} (hm : 1 ≤ m) (d : Fin 3 → ℕ)
    (hd_not : ∀ a : Fin 3, ¬ (5 ∣ d a)) :
    ∃ lam : ℕ, ¬ (5 ∣ lam) ∧
      ∀ a : Fin 3,
        1 ≤ ((lam * d a) % 5 ^ (m + 1)) / 5 ^ m ∧
        ((lam * d a) % 5 ^ (m + 1)) / 5 ^ m ≤ 3 := by
  have hp5 : Nat.Prime 5 := by decide
  let N : ℕ := 5 ^ (m + 1)
  have hN_eq : N = 5 * 5 ^ m := pow_succ' 5 m
  have h5m_pos : 0 < 5 ^ m := pow_pos (by omega) m
  have hN_pos : 0 < N := pow_pos (by omega) (m + 1)
  let v : Fin 3 → ℕ := fun a =>
    if (d a) % 5 = 1 ∨ (d a) % 5 = 2 then (d a) % N else N - ((d a) % N)
  have hv_mod5 : ∀ a, v a % 5 = 1 ∨ v a % 5 = 2 := by
    intro a
    have hmodN_mod5 : ((d a) % N) % 5 = (d a) % 5 :=
      Nat.mod_mod_of_dvd (d a) ⟨5 ^ m, hN_eq⟩
    have hrem5_ne : (d a) % 5 ≠ 0 := fun h0 => hd_not a (Nat.dvd_of_mod_eq_zero h0)
    have hrem5_lt : (d a) % 5 < 5 := Nat.mod_lt _ (by omega)
    dsimp [v]
    split_ifs with h12
    · rwa [hmodN_mod5]
    · have h34 : (d a) % 5 = 3 ∨ (d a) % 5 = 4 := by omega
      have hmod_lt : (d a) % N < N := Nat.mod_lt _ hN_pos
      have hsub_mod5 : (N - (d a) % N) % 5 = (5 - ((d a) % N) % 5) % 5 := by
        let r := (d a) % N
        have hr_lt5 : r % 5 < 5 := Nat.mod_lt _ (by decide)
        have hdiv_lt : r / 5 < 5 ^ m := by
          have hr_lt_mul : r < 5 * 5 ^ m := by dsimp [r]; rwa [← hN_eq]
          exact Nat.div_lt_of_lt_mul hr_lt_mul
        have hdiv_le : r / 5 + 1 ≤ 5 ^ m := hdiv_lt
        have hrew_z : (((N - r) : ℕ) : ℤ) =
            ((((5 - r % 5) + 5 * (5 ^ m - (r / 5 + 1))) : ℕ) : ℤ) := by
          have hq_z : (5 : ℤ) * ((r / 5 : ℕ) : ℤ) + ((r % 5 : ℕ) : ℤ) = (r : ℤ) := by
            rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
          have hN_z : (N : ℤ) = (5 : ℤ) * ((5 ^ m : ℕ) : ℤ) := by
            rw [hN_eq, Nat.cast_mul, Nat.cast_ofNat]
          have hr_le_N : r ≤ N := hmod_lt.le
          rw [Nat.cast_sub hr_le_N, Nat.cast_add, Nat.cast_sub hr_lt5.le,
            Nat.cast_mul, Nat.cast_sub hdiv_le, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          linarith
        have hrew : N - r = (5 - r % 5) + 5 * (5 ^ m - (r / 5 + 1)) :=
          Int.ofNat.inj hrew_z
        dsimp [r] at hrew
        rw [hrew, Nat.add_mul_mod_self_left]
      rw [hsub_mod5, hmodN_mod5]
      rcases h34 with h3 | h4 <;> [right; left] <;> omega
  have hv_to_d : ∀ (lam : ℕ) (a : Fin 3), ¬ (5 ∣ lam) →
      (1 ≤ ((lam * v a) % N) / 5 ^ m ∧ ((lam * v a) % N) / 5 ^ m ≤ 3) →
      (1 ≤ ((lam * d a) % N) / 5 ^ m ∧ ((lam * d a) % N) / 5 ^ m ≤ 3) := by
    intro lam a hlam ⟨hlo, hhi⟩
    dsimp [v] at hlo hhi
    split_ifs at hlo hhi with h12
    · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hlo hhi
      exact ⟨hlo, hhi⟩
    · have h5m_not : ¬ (5 ^ m ∣ lam * d a) := by
        intro hdvd
        have h5_dvd_5m : 5 ∣ 5 ^ m := dvd_pow_self 5 (by omega)
        rcases hp5.dvd_mul.mp (dvd_trans h5_dvd_5m hdvd) with h1 | h2
        · exact hlam h1
        · exact hd_not a h2
      have hrem_pos : 0 < ((lam * d a) % N) % 5 ^ m := by
        refine Nat.pos_of_ne_zero ?_
        intro h0
        have hdvd1 : 5 ^ m ∣ (lam * d a) % N := Nat.dvd_of_mod_eq_zero h0
        have hdvdN : 5 ^ m ∣ N := ⟨5, by rw [hN_eq]; ring⟩
        have hdvd_tot : 5 ^ m ∣ lam * d a := by
          have h := (Nat.div_add_mod (lam * d a) N).symm
          rw [h]
          exact dvd_add (dvd_mul_of_dvd_left hdvdN _) hdvd1
        exact h5m_not hdvd_tot
      have hmod_lt : (d a) % N < N := Nat.mod_lt _ hN_pos
      have hlam_sub : (lam * (N - (d a) % N)) % N = N - (lam * d a) % N := by
        let r : ℕ := (d a) % N
        let rem : ℕ := (lam * r) % N
        let quot : ℕ := (lam * r) / N
        have hrem_eq : rem = (lam * d a) % N := by
          dsimp [rem, r]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hrem_pos' : 0 < rem := by
          rw [hrem_eq]
          exact Nat.pos_of_ne_zero (fun h0 => hrem_pos.ne' (by rw [h0, Nat.zero_mod]))
        have hrem_lt : rem < N := Nat.mod_lt _ hN_pos
        have hlam_pos : 0 < lam := by
          rcases Nat.eq_zero_or_pos lam with rfl | hpos
          · simp [rem] at hrem_pos'
          · exact hpos
        have hquot_lt : quot < lam := by
          have hdiv : N * quot + rem = lam * r := Nat.div_add_mod (lam * r) N
          have h1 : N * quot < lam * r := by omega
          have h2 : lam * r < N * lam := by
            rw [mul_comm N lam]
            exact Nat.mul_lt_mul_of_pos_left hmod_lt hlam_pos
          exact Nat.lt_of_mul_lt_mul_left (lt_trans h1 h2)
        have hquot_le : quot + 1 ≤ lam := hquot_lt
        have hrew_z : (((lam * (N - r)) : ℕ) : ℤ) =
            ((((N - rem) + N * (lam - (quot + 1))) : ℕ) : ℤ) := by
          have hdiv_z : (N : ℤ) * (quot : ℤ) + (rem : ℤ) = (lam : ℤ) * (r : ℤ) := by
            exact_mod_cast Nat.div_add_mod (lam * r) N
          rw [Nat.cast_mul, Nat.cast_sub hmod_lt.le, Nat.cast_add, Nat.cast_sub hrem_lt.le,
            Nat.cast_mul, Nat.cast_sub hquot_le, Nat.cast_add, Nat.cast_one]
          linarith
        have hrew : lam * (N - r) = (N - rem) + N * (lam - (quot + 1)) :=
          Int.ofNat.inj hrew_z
        dsimp [r] at hrew
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), hrem_eq]
      rw [hlam_sub] at hlo hhi
      let q_d : ℕ := ((lam * d a) % N) / 5 ^ m
      let s_d : ℕ := ((lam * d a) % N) % 5 ^ m
      have hs_lt : s_d < 5 ^ m := Nat.mod_lt _ h5m_pos
      have hdecomp : (lam * d a) % N = 5 ^ m * q_d + s_d :=
        (Nat.div_add_mod ((lam * d a) % N) (5 ^ m)).symm
      have hqd_lt : q_d < 5 := by
        have hltN : (lam * d a) % N < 5 ^ m * 5 := by
          rw [← pow_succ]
          exact Nat.mod_lt _ hN_pos
        exact Nat.div_lt_of_lt_mul hltN
      have hsub_div : (N - (lam * d a) % N) / 5 ^ m = 4 - q_d := by
        have hltN : (lam * d a) % N < N := Nat.mod_lt _ hN_pos
        have hqd_le : q_d ≤ 4 := by omega
        have hrew_z : (((N - (lam * d a) % N) : ℕ) : ℤ) =
            ((((5 ^ m - s_d) + (4 - q_d) * 5 ^ m) : ℕ) : ℤ) := by
          have hdec_z : (((lam * d a) % N : ℕ) : ℤ) = (5 ^ m : ℤ) * (q_d : ℤ) + (s_d : ℤ) := by
            exact_mod_cast hdecomp
          have hN_z : (N : ℤ) = 5 * (5 ^ m : ℤ) := by exact_mod_cast hN_eq
          rw [Nat.cast_sub hltN.le, Nat.cast_add, Nat.cast_sub hs_lt.le,
            Nat.cast_mul, Nat.cast_sub hqd_le]
          push_cast
          linarith
        have hrew : N - (lam * d a) % N = (5 ^ m - s_d) + (4 - q_d) * 5 ^ m :=
          Int.ofNat.inj hrew_z
        have h5s_lt : 5 ^ m - s_d < 5 ^ m := by omega
        rw [hrew, Nat.add_mul_div_right _ _ h5m_pos, Nat.div_eq_of_lt h5s_lt, zero_add]
      rw [hsub_div] at hlo hhi
      omega
  have hs12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hs12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hs02_0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have hs02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hexists_perm : ∃ perm : Equiv.Perm (Fin 3), v (perm 0) % 5 = v (perm 1) % 5 := by
    rcases hv_mod5 0 with h0 | h0 <;> rcases hv_mod5 1 with h1 | h1 <;> rcases hv_mod5 2 with h2 | h2
    · exact ⟨Equiv.refl _, by simp [h0, h1]⟩
    · exact ⟨Equiv.refl _, by simp [h0, h1]⟩
    · exact ⟨Equiv.swap 1 2, by rw [hs12_0, hs12_1, h0, h2]⟩
    · exact ⟨Equiv.swap 0 2, by rw [hs02_0, hs02_1, h2, h1]⟩
    · exact ⟨Equiv.swap 0 2, by rw [hs02_0, hs02_1, h2, h1]⟩
    · exact ⟨Equiv.swap 1 2, by rw [hs12_0, hs12_1, h0, h2]⟩
    · exact ⟨Equiv.refl _, by simp [h0, h1]⟩
    · exact ⟨Equiv.refl _, by simp [h0, h1]⟩
  obtain ⟨perm, hperm01⟩ := hexists_perm
  let u : Fin 3 → ℕ := fun a => v (perm a)
  have hu0_not : ¬ (5 ∣ u 0) := by
    intro hdvd
    have h0 : u 0 % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    dsimp only [u] at h0
    rcases hv_mod5 (perm 0) with h | h <;> omega
  have hshift_inj := add_mul_mod_inj hp5 hu0_not (q₀ := (u 0) / 5 ^ m)
  have hshift_surj : Function.Surjective
      (fun x : Fin 5 => ⟨((u 0) / 5 ^ m + x.val * u 0) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5 → Fin 5) := by
    refine Finite.injective_iff_surjective.mp ?_
    intro x₁ x₂ h
    exact hshift_inj (congr_arg Fin.val h)
  obtain ⟨x_init, hx_init⟩ := hshift_surj ⟨0, by decide⟩
  let mu₀ : ℕ := 1 + x_init.val * 5 ^ m
  have hmu₀_not : ¬ (5 ∣ mu₀) := by
    intro hdvd
    have hdvd_pow : 5 ∣ x_init.val * 5 ^ m := dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
    have hdvd1 : 5 ∣ 1 := (Nat.dvd_add_left hdvd_pow).mp hdvd
    have := Nat.le_of_dvd zero_lt_one hdvd1
    omega
  let w' : Fin 3 → ℕ := fun a => (mu₀ * u a) % N
  have hw'_mod5 : ∀ a, w' a % 5 = u a % 5 := by
    intro a
    dsimp [w', mu₀]
    have hdvd5 : 5 ∣ N := ⟨5 ^ m, hN_eq⟩
    rw [Nat.mod_mod_of_dvd _ hdvd5]
    have hrew : (1 + x_init.val * 5 ^ m) * u a =
        u a + 5 * (x_init.val * 5 ^ (m - 1) * u a) := by
      have hm1 : 5 ^ m = 5 * 5 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [hm1]; ring
    rw [hrew, Nat.add_mul_mod_self_left]
  have hw'0_div : w' 0 / 5 ^ m = 0 := by
    dsimp [w', mu₀, N]
    let q_u0 : ℕ := u 0 / 5 ^ m
    let s_u0 : ℕ := u 0 % 5 ^ m
    have hs_lt : s_u0 < 5 ^ m := Nat.mod_lt _ h5m_pos
    have hu0_eq : u 0 = q_u0 * 5 ^ m + s_u0 := by
      dsimp only [q_u0, s_u0]
      rw [mul_comm _ (5 ^ m), Nat.div_add_mod]
    have hrew : (1 + x_init.val * 5 ^ m) * u 0 =
        ((q_u0 + x_init.val * u 0) * 5 ^ m + s_u0) := by
      calc
        (1 + x_init.val * 5 ^ m) * u 0 = u 0 + (x_init.val * u 0) * 5 ^ m := by ring
        _ = (q_u0 * 5 ^ m + s_u0) + (x_init.val * u 0) * 5 ^ m := by rw [hu0_eq]
        _ = (q_u0 + x_init.val * u 0) * 5 ^ m + s_u0 := by ring
    rw [hrew, div_pow_mod_pow_succ (by decide) _ _ hs_lt]
    exact congr_arg Fin.val hx_init
  let q_fn : Fin 3 → Fin 5 := fun a =>
    ⟨w' a / 5 ^ m, by
      have hlt : w' a < 5 ^ m * 5 := by
        rw [← pow_succ]
        exact Nat.mod_lt _ hN_pos
      exact Nat.div_lt_of_lt_mul hlt⟩
  let rem_fn : Fin 3 → ℕ := fun a => w' a % 5 ^ m
  obtain ⟨c0, hc0⟩ := carry_code_exists (rem_fn 0) (Nat.mod_lt _ h5m_pos)
  obtain ⟨c1, hc1⟩ := carry_code_exists (rem_fn 1) (Nat.mod_lt _ h5m_pos)
  obtain ⟨c2, hc2⟩ := carry_code_exists (rem_fn 2) (Nat.mod_lt _ h5m_pos)
  let s_class : Fin 2 := if w' 0 % 5 = 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have hs_val : s_class.val + 1 = w' 0 % 5 := by
    dsimp [s_class]
    have h012 : w' 0 % 5 = 1 ∨ w' 0 % 5 = 2 := by rw [hw'_mod5 0]; exact hv_mod5 (perm 0)
    rcases h012 with h1 | h2
    · simp [h1]
    · simp [h2]
  have hw'1_mod5 : w' 1 % 5 = s_class.val + 1 := by
    rw [hs_val, hw'_mod5 1, hw'_mod5 0]
    exact hperm01.symm
  let c_lookup := fun (c : Fin 4) (jv : ℕ) =>
    if jv = 0 then 0
    else if jv = 1 then (if c.val < 2 then 0 else 1)
    else (if c.val = 0 then 0 else if c.val < 3 then 1 else 2)
  have h_eval_digit : ∀ (a : Fin 3) (c_a : Fin 4),
      ((1 * rem_fn a) / 5 ^ m = c_lookup c_a 0 ∧
       (2 * rem_fn a) / 5 ^ m = c_lookup c_a 1 ∧
       (3 * rem_fn a) / 5 ^ m = c_lookup c_a 2) →
      ∀ (j : Fin 3) (k : ℕ),
        ((((j.val + 1) + k * 5 ^ m) * w' a) % N) / 5 ^ m =
          ((j.val + 1) * (q_fn a).val + c_lookup c_a j.val + k * (w' a % 5)) % 5 := by
    intro a c_a ⟨hc_0, hc_1, hc_2⟩ j k
    have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    have hc_j : ((j.val + 1) * rem_fn a) / 5 ^ m = c_lookup c_a j.val := by
      rcases hj012 with rfl | rfl | rfl
      · exact hc_0
      · exact hc_1
      · exact hc_2
    let s_rem : ℕ := ((j.val + 1) * rem_fn a) % 5 ^ m
    have hs_rem_lt : s_rem < 5 ^ m := Nat.mod_lt _ h5m_pos
    have hj_rem_eq : (j.val + 1) * rem_fn a = c_lookup c_a j.val * 5 ^ m + s_rem := by
      dsimp only [s_rem]
      rw [← hc_j, mul_comm _ (5 ^ m), Nat.div_add_mod]
    have hw'_eq : w' a = (q_fn a).val * 5 ^ m + rem_fn a := by
      dsimp only [q_fn, rem_fn]
      rw [mul_comm _ (5 ^ m), Nat.div_add_mod]
    have hrem_mod5 : rem_fn a % 5 = w' a % 5 := by
      dsimp [rem_fn]
      exact Nat.mod_mod_of_dvd (w' a) (dvd_pow_self 5 (by omega))
    have hrem_div5 : rem_fn a = 5 * (rem_fn a / 5) + (w' a % 5) := by
      rw [← hrem_mod5]
      exact (Nat.div_add_mod (rem_fn a) 5).symm
    have h2m : 5 ^ m * 5 ^ m = N * 5 ^ (m - 1) := by
      dsimp [N]
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hexp : (((j.val + 1) + k * 5 ^ m) * w' a) % N =
        (((j.val + 1) * (q_fn a).val + c_lookup c_a j.val + k * (w' a % 5)) * 5 ^ m + s_rem) % N := by
      conv_lhs => rw [hw'_eq]
      have h1 : ((j.val + 1) + k * 5 ^ m) * ((q_fn a).val * 5 ^ m + rem_fn a) =
          (j.val + 1) * (q_fn a).val * 5 ^ m + (j.val + 1) * rem_fn a +
          k * (q_fn a).val * (5 ^ m * 5 ^ m) + k * rem_fn a * 5 ^ m := by ring
      have h2 : k * rem_fn a * 5 ^ m = k * (w' a % 5) * 5 ^ m + N * (k * (rem_fn a / 5)) := by
        conv_lhs => rw [hrem_div5]
        rw [hN_eq]
        ring
      rw [h1, hj_rem_eq, h2m, h2]
      have h3 : (j.val + 1) * (q_fn a).val * 5 ^ m + (c_lookup c_a j.val * 5 ^ m + s_rem) +
          k * (q_fn a).val * (N * 5 ^ (m - 1)) +
          (k * (w' a % 5) * 5 ^ m + N * (k * (rem_fn a / 5))) =
          (((j.val + 1) * (q_fn a).val + c_lookup c_a j.val + k * (w' a % 5)) * 5 ^ m + s_rem) +
          N * (k * (q_fn a).val * 5 ^ (m - 1) + k * (rem_fn a / 5)) := by ring
      rw [h3, Nat.add_mul_mod_self_left]
    rw [hexp]
    exact div_pow_mod_pow_succ (by decide) _ _ hs_rem_lt
  have hq0_zero : (q_fn 0).val = 0 := hw'0_div
  have hexists_jk : ∃ (j : Fin 3) (k_nat : ℕ),
      ∀ a : Fin 3,
        1 ≤ ((((j.val + 1) + k_nat * 5 ^ m) * w' a) % N) / 5 ^ m ∧
        ((((j.val + 1) + k_nat * 5 ^ m) * w' a) % N) / 5 ^ m ≤ 3 := by
    by_cases hsame2 : w' 2 % 5 = s_class.val + 1
    · obtain ⟨j, k, hk_good⟩ := bs5_decidable_same_class s_class c0 (q_fn 1) c1 (q_fn 2) c2
      refine ⟨j, k.val, fun a => ?_⟩
      dsimp at hk_good
      have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
      rcases ha012 with rfl | rfl | rfl
      · rw [h_eval_digit 0 c0 hc0 j k.val, hq0_zero, mul_zero, zero_add, ← hs_val]
        exact ⟨hk_good.1, hk_good.2.1⟩
      · rw [h_eval_digit 1 c1 hc1 j k.val, hw'1_mod5]
        exact ⟨hk_good.2.2.1, hk_good.2.2.2.1⟩
      · rw [h_eval_digit 2 c2 hc2 j k.val, hsame2]
        exact ⟨hk_good.2.2.2.2.1, hk_good.2.2.2.2.2⟩
    · obtain ⟨j, k0, hk_comp⟩ := bs5_decidable_compression s_class c0 (q_fn 1) c1
      dsimp at hk_comp
      let step_k : ℕ := if s_class.val = 0 then 1 else 3
      have hw'2_12 : w' 2 % 5 = 1 ∨ w' 2 % 5 = 2 := by rw [hw'_mod5 2]; exact hv_mod5 (perm 2)
      let base2 : ℕ := ((j.val + 1) * (q_fn 2).val + c_lookup c2 j.val + k0.val * (w' 2 % 5)) % 5
      let next2 : ℕ := ((j.val + 1) * (q_fn 2).val + c_lookup c2 j.val + (k0.val + step_k) * (w' 2 % 5)) % 5
      have hstep_prod : (step_k * (w' 2 % 5)) % 5 = 2 ∨ (step_k * (w' 2 % 5)) % 5 = 3 := by
        have hs_lt2 : s_class.val < 2 := s_class.isLt
        dsimp [step_k]
        rcases hw'2_12 with h2_1 | h2_2
        · have hs1 : s_class.val = 1 := by omega
          rw [if_neg (by omega), h2_1]; right; rfl
        · have hs0 : s_class.val = 0 := by omega
          rw [if_pos hs0, h2_2]; left; rfl
      have h_one_good : (1 ≤ base2 ∧ base2 ≤ 3) ∨ (1 ≤ next2 ∧ next2 ≤ 3) := by
        have hstep : next2 = (base2 + (step_k * (w' 2 % 5)) % 5) % 5 := by
          dsimp [base2, next2]
          have h1 : (j.val + 1) * (q_fn 2).val + c_lookup c2 j.val + (k0.val + step_k) * (w' 2 % 5) =
              ((j.val + 1) * (q_fn 2).val + c_lookup c2 j.val + k0.val * (w' 2 % 5)) +
              step_k * (w' 2 % 5) := by ring
          rw [h1, Nat.add_mod]
        have hb_lt : base2 < 5 := Nat.mod_lt _ (by decide)
        rcases hstep_prod with hp2 | hp3
        · rw [hp2] at hstep; omega
        · rw [hp3] at hstep; omega
      rcases h_one_good with hbase | hnext
      · refine ⟨j, k0.val, fun a => ?_⟩
        have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        rcases ha012 with rfl | rfl | rfl
        · rw [h_eval_digit 0 c0 hc0 j k0.val, hq0_zero, mul_zero, zero_add, ← hs_val]
          exact ⟨hk_comp.1, hk_comp.2.1⟩
        · rw [h_eval_digit 1 c1 hc1 j k0.val, hw'1_mod5]
          exact ⟨hk_comp.2.2.1, hk_comp.2.2.2.1⟩
        · rw [h_eval_digit 2 c2 hc2 j k0.val]
          exact hbase
      · refine ⟨j, k0.val + step_k, fun a => ?_⟩
        have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        rcases ha012 with rfl | rfl | rfl
        · rw [h_eval_digit 0 c0 hc0 j (k0.val + step_k), hq0_zero, mul_zero, zero_add, ← hs_val]
          exact ⟨hk_comp.2.2.2.2.1, hk_comp.2.2.2.2.2.1⟩
        · rw [h_eval_digit 1 c1 hc1 j (k0.val + step_k), hw'1_mod5]
          exact ⟨hk_comp.2.2.2.2.2.2.1, hk_comp.2.2.2.2.2.2.2⟩
        · rw [h_eval_digit 2 c2 hc2 j (k0.val + step_k)]
          exact hnext
  obtain ⟨j, k_nat, hjk⟩ := hexists_jk
  let lam₁ : ℕ := (j.val + 1) + k_nat * 5 ^ m
  have hlam₁_not : ¬ (5 ∣ lam₁) := by
    intro hdvd
    have hdvd_pow : 5 ∣ k_nat * 5 ^ m := dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
    have hdvd_j : 5 ∣ (j.val + 1) := (Nat.dvd_add_left hdvd_pow).mp hdvd
    have hj_lt : j.val < 3 := j.isLt
    have := Nat.le_of_dvd (by omega) hdvd_j
    omega
  let lam : ℕ := lam₁ * mu₀
  have hlam_not : ¬ (5 ∣ lam) := by
    intro hdvd
    rcases hp5.dvd_mul.mp hdvd with h1 | h2
    · exact hlam₁_not h1
    · exact hmu₀_not h2
  refine ⟨lam, hlam_not, fun a => ?_⟩
  apply hv_to_d lam a hlam_not
  let a' : Fin 3 := perm.symm a
  have hua' : u a' = v a := by dsimp [u, a']; simp
  have hmod_eq : (lam * v a) % N = (lam₁ * w' a') % N := by
    rw [← hua']
    dsimp [lam, w']
    rw [Nat.mul_mod lam₁, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
  rw [hmod_eq]
  exact hjk a'

private lemma lrc_nat_four (w : Fin 4 → ℕ) (hw : ∀ i : Fin 4, 0 < w i)
    (hgcd : Finset.univ.gcd w = 1) (hdvd5 : ∃ i : Fin 4, 5 ∣ w i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 4, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 + 1 : ℕ) : ℝ) := by
  have hp5 : Nat.Prime 5 := by decide
  have hex := fun i => exists_pow_mul_not_dvd (p := 5) (by decide) (w i) (hw i)
  let e : Fin 4 → ℕ := fun i => Classical.choose (hex i)
  let u : Fin 4 → ℕ := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hu_spec : ∀ i, 0 < u i ∧ ¬ (5 ∣ u i) ∧ w i = 5 ^ (e i) * u i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  have hu_not : ∀ i, ¬ (5 ∣ u i) := fun i => (hu_spec i).2.1
  have hw_decomp : ∀ i, w i = 5 ^ (e i) * u i := fun i => (hu_spec i).2.2
  let m : ℕ := Finset.univ.sup e
  have he_le : ∀ i, e i ≤ m := fun i => Finset.le_sup (Finset.mem_univ i)
  have hm_ge : 1 ≤ m := by
    obtain ⟨i₀, hi₀⟩ := hdvd5
    have he_pos : 1 ≤ e i₀ := by
      rcases Nat.eq_zero_or_pos (e i₀) with h0 | hpos
      · exfalso
        rw [hw_decomp i₀, h0, pow_zero, one_mul] at hi₀
        exact hu_not i₀ hi₀
      · exact hpos
    exact le_trans he_pos (he_le i₀)
  have h5_cast : (((4 + 1 : ℕ) : ℝ)) = (5 : ℝ) := by norm_num
  rw [h5_cast]
  by_cases hlevels : ∀ j < m, (Finset.univ.filter (fun i : Fin 4 => e i = j)).card ≤ (5 - 1) / 2
  · obtain ⟨lam, hlam_not, hstep⟩ := prime_filtering_step hp5 (by decide) hm_ge e u hu_not hlevels m le_rfl
    refine prime_filtering_finish hp5 (by decide) w e u hu_not hw_decomp he_le lam hlam_not ?_
    intro i hlt
    rw [hw_decomp i]
    exact hstep i (by omega) hlt
  · simp only [not_forall, not_le] at hlevels
    obtain ⟨j₀, hj₀_lt, hj₀_card⟩ := hlevels
    let S₀ : Finset (Fin 4) := Finset.univ.filter (fun i => e i = 0)
    let Sₘ : Finset (Fin 4) := Finset.univ.filter (fun i => e i = m)
    let Sj₀ : Finset (Fin 4) := Finset.univ.filter (fun i => e i = j₀)
    have hS₀_ne : S₀.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall_dvd : ∀ i : Fin 4, 5 ∣ w i := by
        intro i
        have hei_ne : e i ≠ 0 := by
          intro h0
          have : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
          rw [hemp] at this; exact Finset.notMem_empty i this
        rw [hw_decomp i]
        exact dvd_mul_of_dvd_left (dvd_pow_self 5 hei_ne) _
      have hdvd_gcd : 5 ∣ Finset.univ.gcd w := Finset.dvd_gcd (fun i _ => hall_dvd i)
      rw [hgcd] at hdvd_gcd
      have := Nat.le_of_dvd zero_lt_one hdvd_gcd
      omega
    have hSₘ_ne : Sₘ.Nonempty := by
      obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ e ⟨0, Finset.mem_univ 0⟩
      have he_max : e i_max = m := le_antisymm (he_le i_max) (Finset.sup_le fun i _ => hi_max i (Finset.mem_univ i))
      exact ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ i_max, he_max⟩⟩
    have hdisj_jm : Disjoint Sj₀ Sₘ := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; omega
    have hcard_Sj₀ : 3 ≤ Sj₀.card := by
      change (5 - 1) / 2 < Sj₀.card at hj₀_card
      omega
    have hcard_Sₘ : 1 ≤ Sₘ.card := Finset.card_pos.mpr hSₘ_ne
    have hsum_le : Sj₀.card + Sₘ.card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hdisj_jm]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hSj₀_eq3 : Sj₀.card = 3 := by omega
    have hunion_univ : Sj₀ ∪ Sₘ = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdisj_jm, Finset.card_fin]
      omega
    have hj₀_zero : j₀ = 0 := by
      obtain ⟨i₀, hi₀⟩ := hS₀_ne
      have hi₀_mem : i₀ ∈ Sj₀ ∪ Sₘ := by rw [hunion_univ]; exact Finset.mem_univ i₀
      have hei₀ : e i₀ = 0 := (Finset.mem_filter.mp hi₀).2
      rcases Finset.mem_union.mp hi₀_mem with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    subst hj₀_zero
    let emb := S₀.orderEmbOfFin hSj₀_eq3
    let d : Fin 3 → ℕ := fun a => w (emb a)
    have hd_not : ∀ a : Fin 3, ¬ (5 ∣ d a) := by
      intro a
      have hmem : emb a ∈ S₀ := Finset.orderEmbOfFin_mem S₀ hSj₀_eq3 a
      have he0 : e (emb a) = 0 := (Finset.mem_filter.mp hmem).2
      dsimp [d]
      rw [hw_decomp (emb a), he0, pow_zero, one_mul]
      exact hu_not (emb a)
    obtain ⟨lam, hlam_not, hlam_good⟩ := bs5_three_unit_runners hm_ge d hd_not
    refine prime_filtering_finish hp5 (by decide) w e u hu_not hw_decomp he_le lam hlam_not ?_
    intro i hlt
    have hi_in_union : i ∈ Sj₀ ∪ Sₘ := by rw [hunion_univ]; exact Finset.mem_univ i
    have hi_not_Sm : i ∉ Sₘ := by
      intro hm_in
      have := (Finset.mem_filter.mp hm_in).2
      omega
    have hi_in_S₀ : i ∈ S₀ := (Finset.mem_union.mp hi_in_union).resolve_right hi_not_Sm
    have hi_range : i ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact hi_in_S₀
    obtain ⟨a, ha⟩ := hi_range
    rw [← ha]
    exact hlam_good a



/- ### Module 2: Generalized Scaling, Small-Divisor, One-Exception & MSS Merge Lemmas -/

private lemma lrc_nat_gcd_reduction_gen (m D : ℕ) (hm : 1 ≤ m) (w : Fin m → ℕ)
    (hw_pos : ∀ i : Fin m, 0 < w i) (hw_mono : StrictMono w)
    (h_prim : ∀ (w' : Fin m → ℕ), (∀ i : Fin m, 0 < w' i) → StrictMono w' →
      Finset.univ.gcd w' = 1 →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (w' i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin m, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D : ℝ) := by
  let g : ℕ := Finset.univ.gcd w
  have i0_mem : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hg_ne : g ≠ 0 := fun hg0 =>
    Nat.ne_of_gt (hw_pos ⟨0, by omega⟩) ((Finset.gcd_eq_zero_iff.mp hg0) _ i0_mem)
  let w' : Fin m → ℕ := fun i => w i / g
  have hw_mul : ∀ i : Fin m, g * w' i = w i :=
    fun i => Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hw'_pos : ∀ i : Fin m, 0 < w' i := by
    intro i
    rcases Nat.eq_zero_or_pos (w' i) with hw'0 | hpos
    · exfalso; exact Nat.ne_of_gt (hw_pos i) (by rw [← hw_mul i, hw'0, mul_zero])
    · exact hpos
  have hw'_mono : StrictMono w' := fun i j hij =>
    lt_of_mul_lt_mul_left' (by rw [hw_mul i, hw_mul j]; exact hw_mono hij)
  have hw'_gcd : Finset.univ.gcd w' = 1 := by
    apply Nat.dvd_one.mp
    have hdvd_g : g * Finset.univ.gcd w' ∣ g * 1 := by
      rw [mul_one]; refine Finset.dvd_gcd fun i hi => ?_
      rw [← hw_mul i]; exact mul_dvd_mul_left g (Finset.gcd_dvd hi)
    exact (mul_dvd_mul_iff_left hg_ne).mp hdvd_g
  obtain ⟨t', ht'0, ht'⟩ := h_prim w' hw'_pos hw'_mono hw'_gcd
  refine ⟨t' / (g : ℝ), by positivity, fun i => ?_⟩
  have hwi_cast : (w i : ℝ) = (g : ℝ) * (w' i : ℝ) := by exact_mod_cast (hw_mul i).symm
  have h_scale : t' / (g : ℝ) * (w i : ℝ) = t' * (w' i : ℝ) := by
    rw [hwi_cast]; field_simp [Nat.cast_ne_zero.mpr hg_ne]
  rw [h_scale]; exact ht' i

private lemma lrc_small_divisor_sieve_gen {m D j : ℕ} (hj2 : 2 ≤ j) (hjD : j ≤ D)
    (w : Fin m → ℕ) (hndvd : ∀ i : Fin m, ¬ j ∣ w i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin m, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D : ℝ) := by
  refine ⟨(1 : ℝ) / (j : ℝ), by positivity, fun i => ?_⟩
  have hmod_ne : w i % j ≠ 0 := fun h0 => hndvd i (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : w i % j < j := Nat.mod_lt (w i) (by omega)
  have hlo : j ≤ j * ((1 * w i) % j) := by
    rw [one_mul]
    have h1 : 1 ≤ w i % j := by omega
    exact le_trans (by rw [mul_one]) (Nat.mul_le_mul_left j h1)
  have hhi : j * ((1 * w i) % j) ≤ (j - 1) * j := by
    rw [one_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_right j (by omega)
  have hdist := unitAddCircle_dist_ge_of_mod_Icc (N := j) (p := j) (by omega) hj2 1 (w i) hlo hhi
  have hfrac : 1 / (D : ℝ) ≤ 1 / (j : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hjD)
  have h1 : ((1 : ℕ) : ℝ) / (j : ℝ) = (1 : ℝ) / (j : ℝ) := by simp
  rw [h1] at hdist
  exact le_trans hfrac hdist

private lemma lrc_nat_one_exception_sieve_gen (m D_prev D : ℕ)
    (hm3 : 3 ≤ m) (hD_prev : 1 ≤ D_prev) (hD_le : D_prev ≤ D) (hD4 : 4 ≤ D)
    (w : Fin m → ℕ) (hw_pos : ∀ i : Fin m, 0 < w i) (hw_mono : StrictMono w)
    (hw_gcd : Finset.univ.gcd w = 1)
    (i₀ : Fin m) (h_sub_gcd : (Finset.univ.erase i₀).gcd w ≠ 1)
    (h_prev : ∀ (u : Fin (m - 1) → ℕ), (∀ l : Fin (m - 1), 0 < u l) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ l : Fin (m - 1), dist ((t * (u l : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D_prev : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin m, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D : ℝ) := by
  let U : Finset (Fin m) := Finset.univ.erase i₀
  have hU_card : U.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  let g : ℕ := U.gcd w
  have hj_ex : ∃ j : Fin m, j ∈ U := by
    rcases eq_or_ne i₀.val 0 with hi0 | hi0
    · have hne1 : (⟨1, by omega⟩ : Fin m) ≠ i₀ := fun h => by
        have := congr_arg Fin.val h; dsimp at this; omega
      exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩⟩
    · have hne0 : (⟨0, by omega⟩ : Fin m) ≠ i₀ := fun h => by
        have := congr_arg Fin.val h; dsimp at this; omega
      exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩⟩
  obtain ⟨j_wit, hj_wit⟩ := hj_ex
  have hg_ne0 : g ≠ 0 := fun hg0 =>
    Nat.ne_of_gt (hw_pos j_wit) ((Finset.gcd_eq_zero_iff.mp hg0) j_wit hj_wit)
  let p : ℕ := g.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime h_sub_gcd
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_dvd_U : ∀ i ∈ U, p ∣ w i :=
    fun i hi => dvd_trans (Nat.minFac_dvd g) (Finset.gcd_dvd hi)
  have hp_ndvd_0 : ¬ p ∣ w i₀ := by
    intro hdvd0
    have hdvd_all : p ∣ Finset.univ.gcd w := by
      refine Finset.dvd_gcd fun i _ => ?_
      rcases eq_or_ne i i₀ with rfl | hne
      · exact hdvd0
      · exact hp_dvd_U i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    rw [hw_gcd] at hdvd_all
    have hp1 : p ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd_all
    omega
  have hcop : Nat.Coprime (w i₀) p := (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_0).symm
  let emb := U.orderEmbOfFin hU_card
  let u : Fin (m - 1) → ℕ := fun l => w (emb l) / p
  have hu_mul : ∀ l : Fin (m - 1), p * u l = w (emb l) :=
    fun l => Nat.mul_div_cancel' (hp_dvd_U (emb l) (Finset.orderEmbOfFin_mem U hU_card l))
  have hu_pos : ∀ l : Fin (m - 1), 0 < u l := by
    intro l
    rcases Nat.eq_zero_or_pos (u l) with hu0 | hpos
    · exfalso; exact Nat.ne_of_gt (hw_pos (emb l)) (by rw [← hu_mul l, hu0, mul_zero])
    · exact hpos
  have hu_mono : StrictMono u := fun l₁ l₂ hlt =>
    lt_of_mul_lt_mul_left' (by rw [hu_mul l₁, hu_mul l₂]; exact hw_mono (emb.strictMono hlt))
  obtain ⟨t', ht'0, ht'_lonely⟩ := h_prev u hu_pos hu_mono
  let α : ℝ := t' * (w i₀ : ℝ) / (p : ℝ)
  let fr : ℝ := Int.fract α
  have hfr0 : 0 ≤ fr := Int.fract_nonneg α
  have hfr1 : fr < 1 := Int.fract_lt_one α
  have hex_res : ∃ (r : ℕ) (z : ℤ), r < p ∧
      (z : ℝ) + 1 / 4 ≤ fr + (r : ℝ) / (p : ℝ) ∧
      fr + (r : ℝ) / (p : ℝ) ≤ (z : ℝ) + 1 - 1 / 4 := by
    rcases lt_or_ge fr (1 / 4) with hlt14 | hge14
    · refine ⟨p / 2, 0, Nat.div_lt_self hp_prime.pos one_lt_two, ?_, ?_⟩
      · have h1 : p ≤ 4 * (p / 2) := by omega
        have h1_cast : (p : ℝ) ≤ 4 * ((p / 2 : ℕ) : ℝ) := by exact_mod_cast h1
        have h1r : (1 : ℝ) / 4 ≤ ((p / 2 : ℕ) : ℝ) / (p : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hp_pos_r]; linarith
        push_cast; linarith
      · have h2 : 2 * (p / 2) ≤ p := Nat.mul_div_le p 2
        have h2_cast : 2 * ((p / 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
        have h2r : ((p / 2 : ℕ) : ℝ) / (p : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hp_pos_r (by norm_num)]; linarith
        push_cast; linarith
    · rcases le_or_gt fr (3 / 4) with hle34 | hgt34
      · refine ⟨0, 0, hp_prime.pos, ?_, ?_⟩
        · simp only [Nat.cast_zero, Int.cast_zero, zero_div, add_zero, zero_add]; linarith
        · simp only [Nat.cast_zero, Int.cast_zero, zero_div, add_zero, zero_add]; linarith
      · refine ⟨(p + 1) / 2, 1, by omega, ?_, ?_⟩
        · have h1 : p ≤ 2 * ((p + 1) / 2) := by omega
          have h1_cast : (p : ℝ) ≤ 2 * (((p + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
          have h1r : (1 : ℝ) / 2 ≤ (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hp_pos_r]; linarith
          push_cast; linarith
        · have h2 : 4 * ((p + 1) / 2) ≤ 3 * p := by omega
          have h2_cast : 4 * (((p + 1) / 2 : ℕ) : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast h2
          have h2r : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) ≤ 3 / 4 := by
            rw [div_le_div_iff₀ hp_pos_r (by norm_num)]; linarith
          push_cast; linarith
  obtain ⟨r, z, hr_lt, hres_lo, hres_hi⟩ := hex_res
  let mulMod : Fin p → Fin p := fun s => ⟨(s.val * w i₀) % p, Nat.mod_lt _ hp_prime.pos⟩
  have h_inj : Function.Injective mulMod := by
    intro s₁ s₂ heq
    have hmod_eq : (s₁.val * w i₀) % p = (s₂.val * w i₀) % p := congr_arg Fin.val heq
    by_contra hne
    have hval_ne : s₁.val ≠ s₂.val := fun hv => hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hdvd_sub : p ∣ (s₂.val - s₁.val) * w i₀ := by
        rw [Nat.sub_mul]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ hlt.le)).mp hmod_eq
      have hdvd_diff : p ∣ s₂.val - s₁.val := hcop.symm.dvd_of_dvd_mul_right hdvd_sub
      have hle_p : p ≤ s₂.val - s₁.val := Nat.le_of_dvd (by omega) hdvd_diff
      omega
    · have hdvd_sub : p ∣ (s₁.val - s₂.val) * w i₀ := by
        rw [Nat.sub_mul]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ hgt.le)).mp hmod_eq.symm
      have hdvd_diff : p ∣ s₁.val - s₂.val := hcop.symm.dvd_of_dvd_mul_right hdvd_sub
      have hle_p : p ≤ s₁.val - s₂.val := Nat.le_of_dvd (by omega) hdvd_diff
      omega
  have h_surj : Function.Surjective mulMod :=
    (Fintype.bijective_iff_injective_and_card mulMod).mpr ⟨h_inj, rfl⟩ |>.2
  obtain ⟨s, hs_eq⟩ := h_surj ⟨r, hr_lt⟩
  have hs_mod : (s.val * w i₀) % p = r := congr_arg Fin.val hs_eq
  let q_s : ℕ := (s.val * w i₀) / p
  have hs_div : p * q_s + r = s.val * w i₀ := by rw [← hs_mod]; exact Nat.div_add_mod _ _
  refine ⟨(t' + (s.val : ℝ)) / (p : ℝ), by positivity, fun i => ?_⟩
  rcases eq_or_ne i i₀ with hi_eq | hne
  · rw [hi_eq]
    have h_expand : (t' + (s.val : ℝ)) / (p : ℝ) * (w i₀ : ℝ) =
        ((⌊α⌋ + (q_s : ℤ) + z : ℤ) : ℝ) - (z : ℝ) + (fr + (r : ℝ) / (p : ℝ)) := by
      have hs_cast : (s.val : ℝ) * (w i₀ : ℝ) = (p : ℝ) * (q_s : ℝ) + (r : ℝ) := by
        exact_mod_cast hs_div.symm
      have hα_split : (⌊α⌋ : ℝ) + fr = α := Int.floor_add_fract α
      calc (t' + (s.val : ℝ)) / (p : ℝ) * (w i₀ : ℝ)
          = α + ((s.val : ℝ) * (w i₀ : ℝ)) / (p : ℝ) := by dsimp [α]; ring
        _ = ((⌊α⌋ : ℝ) + fr) + ((p : ℝ) * (q_s : ℝ) + (r : ℝ)) / (p : ℝ) := by rw [hα_split, hs_cast]
        _ = (⌊α⌋ : ℝ) + (q_s : ℝ) + (fr + (r : ℝ) / (p : ℝ)) := by field_simp [ne_of_gt hp_pos_r]; ring
        _ = ((⌊α⌋ + (q_s : ℤ) + z : ℤ) : ℝ) - (z : ℝ) + (fr + (r : ℝ) / (p : ℝ)) := by push_cast; ring
    have hdist_14 : dist (((t' + (s.val : ℝ)) / (p : ℝ) * (w i₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 4 := by
      refine unitAddCircle_dist_ge_of_Icc _ (1 / 4) (⌊α⌋ + (q_s : ℤ) + z) ?_ ?_
      · rw [h_expand]; linarith
      · rw [h_expand]; linarith
    have hD4r : 1 / (D : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hD4)
    exact le_trans hD4r hdist_14
  · have hi_U : i ∈ (U : Set (Fin m)) :=
      Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    have hrange : Set.range emb = (U : Set (Fin m)) := Finset.range_orderEmbOfFin U hU_card
    obtain ⟨l, hl⟩ : ∃ l : Fin (m - 1), emb l = i := by rwa [← hrange] at hi_U
    have hw_eq : (w i : ℝ) = (p : ℝ) * (u l : ℝ) := by
      rw [← hl]; exact_mod_cast (hu_mul l).symm
    have h_mul : (t' + (s.val : ℝ)) / (p : ℝ) * (w i : ℝ) =
        t' * (u l : ℝ) + (((s.val * u l : ℕ) : ℤ) : ℝ) := by
      rw [hw_eq]; push_cast; field_simp [ne_of_gt hp_pos_r]
    have h_coe : (((t' + (s.val : ℝ)) / (p : ℝ) * (w i : ℝ) : ℝ) : UnitAddCircle) =
        ((t' * (u l : ℝ) : ℝ) : UnitAddCircle) := by
      rw [h_mul, QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, add_zero]
    rw [h_coe]
    have hstep := ht'_lonely l
    have hfrac : 1 / (D : ℝ) ≤ 1 / (D_prev : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hD_le)
    exact le_trans hfrac hstep


private lemma mss_gcd_eq_nat_gcd (a b : ℕ) : GCDMonoid.gcd a b = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (GCDMonoid.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b)
  · exact GCDMonoid.dvd_gcd (Nat.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b)

private lemma finset_gcd_bezout {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℕ) :
    ∃ c : ι → ℤ, ((s.gcd w : ℕ) : ℤ) = ∑ i ∈ s, c i * (w i : ℤ) := by
  induction s using Finset.cons_induction with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | cons a s has ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.gcd_cons, mss_gcd_eq_nat_gcd]
    let A := Nat.gcdA (w a) (s.gcd w)
    let B := Nat.gcdB (w a) (s.gcd w)
    refine ⟨fun i => if i = a then A else B * c i, ?_⟩
    rw [Finset.sum_cons]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ x ∈ s, (if x = a then A else B * c x) * (w x : ℤ) =
        B * ∑ x ∈ s, c x * (w x : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ a := fun h => has (h ▸ hx)
      rw [if_neg hne, mul_assoc]
    rw [hsum, ← hc]
    have hbez := Nat.gcd_eq_gcd_ab (w a) (s.gcd w)
    linarith


private lemma exists_short_nonproportional_vec_gen {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ_pos : 0 < ℓ)
    {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) (hgcd : Finset.univ.gcd w = 1)
    (hsum : ℓ ^ (k - 1) < ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) :
    ∃ (q : Fin k → ℤ) (β : ℝ),
      (¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ)) ∧
      (∀ i : Fin k, |(q i : ℝ) + β * (w i : ℝ)| ≤ 1 / (ℓ : ℝ)) := by
  obtain ⟨c, hc0⟩ := finset_gcd_bezout (Finset.univ : Finset (Fin k)) w
  rw [hgcd] at hc0
  have hc : ∑ i : Fin k, c i * (w i : ℤ) = 1 := hc0.symm
  have : NeZero ℓ := ⟨Nat.ne_of_gt hℓ_pos⟩
  let bLin : (Fin k → ZMod ℓ) → ZMod ℓ := fun y => ∑ i : Fin k, (c i : ZMod ℓ) * y i
  have hbLin_w : bLin (fun i => (w i : ZMod ℓ)) = 1 := by
    have h := congr_arg (Int.cast : ℤ → ZMod ℓ) hc
    simpa [bLin, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h
  have hbLin_add : ∀ (y : Fin k → ZMod ℓ) (t : ZMod ℓ),
      bLin (fun i => y i + t * (w i : ZMod ℓ)) = bLin y + t := by
    intro y t
    dsimp [bLin]
    have h1 : ∑ i : Fin k, (c i : ZMod ℓ) * (y i + t * (w i : ZMod ℓ)) =
        (∑ i : Fin k, (c i : ZMod ℓ) * y i) +
        t * (∑ i : Fin k, (c i : ZMod ℓ) * (w i : ZMod ℓ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    change bLin y + t * bLin (fun i => (w i : ZMod ℓ)) = bLin y + t
    rw [hbLin_w, mul_one]
  have hbLin_sub : ∀ (y : Fin k → ZMod ℓ) (t : ZMod ℓ),
      bLin (fun i => y i - t * (w i : ZMod ℓ)) = bLin y - t := by
    intro y t
    have h := hbLin_add y (-t)
    simpa [sub_eq_add_neg, neg_mul] using h
  let kerEquiv : { u : Fin k → ZMod ℓ // bLin u = 0 } × ZMod ℓ ≃ (Fin k → ZMod ℓ) :=
    { toFun := fun p i => p.1.1 i + p.2 * (w i : ZMod ℓ)
      invFun := fun y => (⟨fun i => y i - bLin y * (w i : ZMod ℓ), by
        rw [hbLin_sub, sub_self]⟩, bLin y)
      left_inv := by
        rintro ⟨⟨u, hu⟩, t⟩
        have hL : bLin (fun i => u i + t * (w i : ZMod ℓ)) = t := by
          rw [hbLin_add, hu, zero_add]
        ext i
        · dsimp; rw [hL]; ring
        · dsimp; exact hL
      right_inv := by
        intro y; ext i; dsimp; ring }
  have hcard_ker : Fintype.card { u : Fin k → ZMod ℓ // bLin u = 0 } = ℓ ^ (k - 1) := by
    have hcard := Fintype.card_congr kerEquiv
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    have hk_eq : ℓ ^ k = ℓ ^ (k - 1) * ℓ := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hk_eq] at hcard
    exact Nat.mul_right_cancel hℓ_pos hcard
  let NP : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset.erase ∅
  let Idx : Type := Σ S : { S : Finset (Fin k) // S ∈ NP }, Fin (S.1.gcd w)
  have hcard_idx : Fintype.card Idx = ∑ S ∈ NP, S.gcd w := by
    dsimp [Idx]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach NP (fun S => S.gcd w)
  have hsub_ne : ∀ {S : Finset (Fin k)}, S ∈ NP → S.Nonempty :=
    fun hS => Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
  have hsub_gcd_pos : ∀ {S : Finset (Fin k)}, S ∈ NP → 0 < S.gcd w := by
    intro S hS
    obtain ⟨i₀, hi₀⟩ := hsub_ne hS
    have hdvd : S.gcd w ∣ w i₀ := Finset.gcd_dvd hi₀
    rcases Nat.eq_zero_or_pos (S.gcd w) with h0 | hpos
    · rw [h0, zero_dvd_iff] at hdvd
      exact absurd hdvd (Nat.ne_of_gt (hw i₀))
    · exact hpos
  let alphaVal : Idx → ℝ := fun x => (x.2.val : ℝ) / ((x.1.1.gcd w : ℕ) : ℝ)
  have halpha_nonneg : ∀ x : Idx, 0 ≤ alphaVal x := fun x => by dsimp [alphaVal]; positivity
  have halpha_lt_one : ∀ x : Idx, alphaVal x < 1 := by
    intro x
    dsimp [alphaVal]
    have hg : (0 : ℝ) < ((x.1.1.gcd w : ℕ) : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos x.1.2)
    rw [div_lt_one hg]
    exact Nat.cast_lt.mpr x.2.isLt
  let zVec : Idx → Fin k → ℤ := fun x i =>
    let g : ℕ := x.1.1.gcd w
    let q_div : ℕ := w i / g
    if i ∈ x.1.1 then - ((x.2.val : ℤ) * (q_div : ℤ))
    else ⌊(1 : ℝ) - alphaVal x * (w i : ℝ)⌋
  have hz_mem : ∀ (x : Idx) {i : Fin k}, i ∈ x.1.1 →
      (zVec x i : ℝ) + alphaVal x * (w i : ℝ) = 0 := by
    intro x i hi
    let g : ℕ := x.1.1.gcd w
    let q_div : ℕ := w i / g
    have hz : zVec x i = - ((x.2.val : ℤ) * (q_div : ℤ)) := by simp [zVec, hi, g, q_div]
    have hdvd : g ∣ w i := Finset.gcd_dvd hi
    have hmul : q_div * g = w i := Nat.div_mul_cancel hdvd
    have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos x.1.2)
    have hmul_real : (q_div : ℝ) * (g : ℝ) = (w i : ℝ) := by exact_mod_cast hmul
    have ha : alphaVal x = (x.2.val : ℝ) / (g : ℝ) := rfl
    rw [hz, ha, ← hmul_real]
    push_cast
    field_simp [ne_of_gt hg_pos]
    ring
  have hz_not_mem : ∀ (x : Idx) {i : Fin k}, i ∉ x.1.1 →
      0 < (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ∧
        (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ≤ 1 := by
    intro x i hi
    dsimp [zVec]
    simp only [hi, ↓reduceIte]
    have h1 := Int.sub_one_lt_floor ((1 : ℝ) - alphaVal x * (w i : ℝ))
    have h2 := Int.floor_le ((1 : ℝ) - alphaVal x * (w i : ℝ))
    constructor <;> linarith
  have hz_Icc : ∀ (x : Idx) (i : Fin k),
      0 ≤ (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ∧
        (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ≤ 1 := by
    intro x i
    by_cases hi : i ∈ x.1.1
    · rw [hz_mem x hi]; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨hpos, hle⟩ := hz_not_mem x hi; exact ⟨le_of_lt hpos, hle⟩
  have hz_zero_iff : ∀ (x : Idx) (i : Fin k),
      (zVec x i : ℝ) + alphaVal x * (w i : ℝ) = 0 ↔ i ∈ x.1.1 := by
    intro x i
    constructor
    · intro h0
      by_contra hi
      have hpos := (hz_not_mem x hi).1
      linarith
    · exact hz_mem x
  have hz_inj : ∀ {x₁ x₂ : Idx} {m : ℤ},
      (∀ i : Fin k, zVec x₁ i - zVec x₂ i = m * (w i : ℤ)) → x₁ = x₂ := by
    intro x₁ x₂ m hmod
    obtain ⟨i₁, hi₁⟩ := hsub_ne x₁.1.2
    obtain ⟨i₂, hi₂⟩ := hsub_ne x₂.1.2
    have hm_le : (m : ℝ) ≤ alphaVal x₂ - alphaVal x₁ := by
      have hz1 := hz_mem x₁ hi₁
      have hz2 := (hz_Icc x₂ i₁).1
      have hdiff : (zVec x₁ i₁ : ℝ) - (zVec x₂ i₁ : ℝ) = (m : ℝ) * (w i₁ : ℝ) := by
        exact_mod_cast hmod i₁
      have hw1 : (0 : ℝ) < (w i₁ : ℝ) := Nat.cast_pos.mpr (hw i₁)
      have hprod : 0 ≤ (alphaVal x₂ - alphaVal x₁ - (m : ℝ)) * (w i₁ : ℝ) := by linarith
      have hnonneg : 0 ≤ alphaVal x₂ - alphaVal x₁ - (m : ℝ) :=
        nonneg_of_mul_nonneg_left hprod hw1
      linarith
    have hm_ge : alphaVal x₂ - alphaVal x₁ ≤ (m : ℝ) := by
      have hz2 := hz_mem x₂ hi₂
      have hz1 := (hz_Icc x₁ i₂).1
      have hdiff : (zVec x₁ i₂ : ℝ) - (zVec x₂ i₂ : ℝ) = (m : ℝ) * (w i₂ : ℝ) := by
        exact_mod_cast hmod i₂
      have hw2 : (0 : ℝ) < (w i₂ : ℝ) := Nat.cast_pos.mpr (hw i₂)
      have hprod : 0 ≤ ((m : ℝ) - (alphaVal x₂ - alphaVal x₁)) * (w i₂ : ℝ) := by linarith
      have hnonneg : 0 ≤ (m : ℝ) - (alphaVal x₂ - alphaVal x₁) :=
        nonneg_of_mul_nonneg_left hprod hw2
      linarith
    have hm_eq : (m : ℝ) = alphaVal x₂ - alphaVal x₁ := le_antisymm hm_le hm_ge
    have ha1_0 := halpha_nonneg x₁
    have ha1_1 := halpha_lt_one x₁
    have ha2_0 := halpha_nonneg x₂
    have ha2_1 := halpha_lt_one x₂
    have hm_gt : ((-1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    have hm_lt : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hm_gt_int : (-1 : ℤ) < m := Int.cast_lt.mp hm_gt
    have hm_lt_int : m < 1 := Int.cast_lt.mp hm_lt
    have hm0 : m = 0 := by omega
    have halpha : alphaVal x₁ = alphaVal x₂ := by
      rw [hm0, Int.cast_zero] at hm_eq
      linarith
    have hz_eq : ∀ i : Fin k, zVec x₁ i = zVec x₂ i := by
      intro i
      have h := hmod i
      rw [hm0, zero_mul, sub_eq_zero] at h
      exact h
    have hS_eq : x₁.1 = x₂.1 := by
      apply Subtype.ext
      ext i
      rw [← hz_zero_iff x₁ i, ← hz_zero_iff x₂ i, hz_eq i, halpha]
    rcases x₁ with ⟨S₁, r₁⟩
    rcases x₂ with ⟨S₂, r₂⟩
    dsimp at hS_eq
    subst hS_eq
    congr 1
    apply Fin.ext
    dsimp [alphaVal] at halpha
    have hg_pos : (0 : ℝ) < ((S₁.1.gcd w : ℕ) : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos S₁.2)
    have hr_real : (r₁.val : ℝ) = (r₂.val : ℝ) := (div_left_inj' (ne_of_gt hg_pos)).mp halpha
    exact_mod_cast hr_real
  let proj : Idx → { u : Fin k → ZMod ℓ // bLin u = 0 } :=
    fun x => (kerEquiv.symm (fun i => (zVec x i : ZMod ℓ))).1
  have hcard_lt : Fintype.card { u : Fin k → ZMod ℓ // bLin u = 0 } < Fintype.card Idx := by
    rw [hcard_ker, hcard_idx]
    exact hsum
  obtain ⟨x₁, x₂, hne, hproj⟩ := Fintype.exists_ne_map_eq_of_card_lt proj hcard_lt
  let y₁ : Fin k → ZMod ℓ := fun i => (zVec x₁ i : ZMod ℓ)
  let y₂ : Fin k → ZMod ℓ := fun i => (zVec x₂ i : ZMod ℓ)
  let t_mod : ZMod ℓ := bLin y₁ - bLin y₂
  let m : ℤ := (t_mod.val : ℤ)
  have hdvd : ∀ i : Fin k, (ℓ : ℤ) ∣ (zVec x₁ i - zVec x₂ i - m * (w i : ℤ)) := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h_eq_i := congr_fun (congr_arg Subtype.val hproj) i
    dsimp [proj, kerEquiv] at h_eq_i
    have ht_cast : (m : ZMod ℓ) = t_mod := by
      dsimp [m]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    push_cast
    rw [ht_cast]
    dsimp [t_mod, y₁, y₂]
    linear_combination h_eq_i
  let q : Fin k → ℤ := fun i => Classical.choose (hdvd i)
  have hq_spec : ∀ i : Fin k, zVec x₁ i - zVec x₂ i - m * (w i : ℤ) = (ℓ : ℤ) * q i :=
    fun i => Classical.choose_spec (hdvd i)
  have hnot_prop : ¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ) := by
    rintro ⟨γ, hγ⟩
    have hreal : ∀ i : Fin k,
        (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) = ((m : ℝ) + (ℓ : ℝ) * γ) * (w i : ℝ) := by
      intro i
      have hi : (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) - (m : ℝ) * (w i : ℝ) =
          (ℓ : ℝ) * (q i : ℝ) := by exact_mod_cast hq_spec i
      rw [hγ i] at hi
      linarith
    let m' : ℤ := ∑ i : Fin k, c i * (zVec x₁ i - zVec x₂ i)
    have hm'_real : (m' : ℝ) = (m : ℝ) + (ℓ : ℝ) * γ := by
      dsimp [m']
      push_cast
      have hsum_eq : ∑ i : Fin k, (c i : ℝ) * ((zVec x₁ i : ℝ) - (zVec x₂ i : ℝ)) =
          ((m : ℝ) + (ℓ : ℝ) * γ) * ∑ i : Fin k, (c i : ℝ) * (w i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hreal i]
        ring
      have hc_real : ∑ i : Fin k, (c i : ℝ) * (w i : ℝ) = 1 := by exact_mod_cast hc
      rw [hsum_eq, hc_real, mul_one]
    have hmod_m' : ∀ i : Fin k, zVec x₁ i - zVec x₂ i = m' * (w i : ℤ) := by
      intro i
      have hi := hreal i
      rw [← hm'_real] at hi
      exact_mod_cast hi
    exact hne (hz_inj hmod_m')
  let β : ℝ := (alphaVal x₁ - alphaVal x₂ + (m : ℝ)) / (ℓ : ℝ)
  refine ⟨q, β, hnot_prop, ?_⟩
  intro i
  have hℓ_real_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
  have hlin : (ℓ : ℝ) * ((q i : ℝ) + β * (w i : ℝ)) =
      ((zVec x₁ i : ℝ) + alphaVal x₁ * (w i : ℝ)) -
      ((zVec x₂ i : ℝ) + alphaVal x₂ * (w i : ℝ)) := by
    have hi : (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) - (m : ℝ) * (w i : ℝ) =
        (ℓ : ℝ) * (q i : ℝ) := by exact_mod_cast hq_spec i
    dsimp [β]
    field_simp [ne_of_gt hℓ_real_pos]
    linarith
  obtain ⟨hz1_0, hz1_1⟩ := hz_Icc x₁ i
  obtain ⟨hz2_0, hz2_1⟩ := hz_Icc x₂ i
  have habs_mul : |(ℓ : ℝ) * ((q i : ℝ) + β * (w i : ℝ))| ≤ 1 := by
    rw [hlin, abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hℓ_real_pos] at habs_mul
  rw [le_div_iff₀ hℓ_real_pos]
  linarith

private lemma exists_merged_speeds {k : ℕ} (hk : 3 ≤ k) {w : Fin k → ℕ}
    (hw : ∀ i, 0 < w i) (hmono : StrictMono w) {q : Fin k → ℤ}
    (hnot_prop : ¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ)) :
    ∃ (Δw Δq : ℤ) (m : ℕ) (u : Fin m → ℕ),
      1 ≤ m ∧ m < k ∧ (∀ j : Fin m, 0 < u j) ∧ StrictMono u ∧
      ∀ i : Fin k, ∃ j : Fin m, |q i * Δw - (w i : ℤ) * Δq| = (u j : ℤ) := by
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let ratio : Fin k → ℝ := fun i => (q i : ℝ) / (w i : ℝ)
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ ratio huniv_ne
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ ratio huniv_ne
  have hlt_ratio : ratio i_min < ratio i_max := by
    rcases lt_or_eq_of_le (hmin i_max (Finset.mem_univ _)) with hlt | heq
    · exact hlt
    · exfalso
      apply hnot_prop
      refine ⟨ratio i_min, fun i => ?_⟩
      have hi_ge := hmin i (Finset.mem_univ _)
      have hi_le := hmax i (Finset.mem_univ _)
      have hi_eq : ratio i = ratio i_min := by linarith
      dsimp [ratio] at hi_eq
      have hwi : (0 : ℝ) < (w i : ℝ) := Nat.cast_pos.mpr (hw i)
      exact (div_eq_iff (ne_of_gt hwi)).mp hi_eq
  have hne_idx : i_min ≠ i_max := fun h => by rw [h] at hlt_ratio; exact lt_irrefl _ hlt_ratio
  let a : Fin k := if i_min < i_max then i_min else i_max
  let b : Fin k := if i_min < i_max then i_max else i_min
  have hab_lt : a < b := by
    dsimp [a, b]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) hne_idx.symm
  have hab_ne : a ≠ b := ne_of_lt hab_lt
  have hwa_lt_wb : w a < w b := hmono hab_lt
  let Δw : ℤ := (w b : ℤ) - (w a : ℤ)
  let Δq : ℤ := q b - q a
  have hΔw_pos : (0 : ℝ) < (Δw : ℝ) := by
    dsimp [Δw]
    push_cast
    exact sub_pos.mpr (Nat.cast_lt.mpr hwa_lt_wb)
  have hdet_ne : ∀ i : Fin k, q i * Δw - (w i : ℤ) * Δq ≠ 0 := by
    intro i
    have hwi_pos : (0 : ℝ) < (w i : ℝ) := Nat.cast_pos.mpr (hw i)
    have hwa_pos : (0 : ℝ) < (w a : ℝ) := Nat.cast_pos.mpr (hw a)
    have hwb_pos : (0 : ℝ) < (w b : ℝ) := Nat.cast_pos.mpr (hw b)
    have hreal_ne : (q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ) ≠ 0 := by
      by_cases hcond : i_min < i_max
      · have ha_eq : a = i_min := if_pos hcond
        have hb_eq : b = i_max := if_pos hcond
        have hi_le : ratio i ≤ ratio b := by rw [hb_eq]; exact hmax i (Finset.mem_univ _)
        have ha_lt_b : ratio a < ratio b := by rw [ha_eq, hb_eq]; exact hlt_ratio
        dsimp [ratio] at hi_le ha_lt_b
        rw [div_lt_div_iff₀ hwa_pos hwb_pos] at ha_lt_b
        rw [div_le_div_iff₀ hwi_pos hwb_pos] at hi_le
        have h1 : (q i : ℝ) * (w b : ℝ) ≤ (q b : ℝ) * (w i : ℝ) := hi_le
        have h2 : (q a : ℝ) * (w b : ℝ) < (q b : ℝ) * (w a : ℝ) := ha_lt_b
        have hΔw_eq : (Δw : ℝ) = (w b : ℝ) - (w a : ℝ) := by dsimp [Δw]; push_cast; rfl
        have hΔq_eq : (Δq : ℝ) = (q b : ℝ) - (q a : ℝ) := by dsimp [Δq]; push_cast; rfl
        rw [hΔw_eq, hΔq_eq]
        have hprod : ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
            (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) < 0 := by
          calc
            ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
                (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ)
              = ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) * ((w b : ℝ) - (w a : ℝ)) +
                (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) := by ring
            _ < 0 := by
              have hterm1 : ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) *
                  ((w b : ℝ) - (w a : ℝ)) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
              have hterm2 : (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) < 0 :=
                mul_neg_of_pos_of_neg hwi_pos (by linarith)
              linarith
        intro hzero
        rw [hzero, zero_mul] at hprod
        exact lt_irrefl 0 hprod
      · have ha_eq : a = i_max := if_neg hcond
        have hb_eq : b = i_min := if_neg hcond
        have hi_ge : ratio b ≤ ratio i := by rw [hb_eq]; exact hmin i (Finset.mem_univ _)
        have hb_lt_a : ratio b < ratio a := by rw [ha_eq, hb_eq]; exact hlt_ratio
        dsimp [ratio] at hi_ge hb_lt_a
        rw [div_lt_div_iff₀ hwb_pos hwa_pos] at hb_lt_a
        rw [div_le_div_iff₀ hwb_pos hwi_pos] at hi_ge
        have h1 : (q b : ℝ) * (w i : ℝ) ≤ (q i : ℝ) * (w b : ℝ) := hi_ge
        have h2 : (q b : ℝ) * (w a : ℝ) < (q a : ℝ) * (w b : ℝ) := hb_lt_a
        have hΔw_eq : (Δw : ℝ) = (w b : ℝ) - (w a : ℝ) := by dsimp [Δw]; push_cast; rfl
        have hΔq_eq : (Δq : ℝ) = (q b : ℝ) - (q a : ℝ) := by dsimp [Δq]; push_cast; rfl
        rw [hΔw_eq, hΔq_eq]
        have hprod : 0 < ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
            (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) := by
          calc
            0 < ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) * ((w b : ℝ) - (w a : ℝ)) +
                (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) := by
              have hterm1 : 0 ≤ ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) *
                  ((w b : ℝ) - (w a : ℝ)) :=
                mul_nonneg (by linarith) (by linarith)
              have hterm2 : 0 < (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) :=
                mul_pos hwi_pos (by linarith)
              linarith
            _ = ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
                (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) := by ring
        intro hzero
        rw [hzero, zero_mul] at hprod
        exact lt_irrefl 0 hprod
    intro hzero
    apply hreal_ne
    exact_mod_cast hzero
  have hdet_ab : q a * Δw - (w a : ℤ) * Δq = q b * Δw - (w b : ℤ) * Δq := by
    dsimp [Δw, Δq]
    ring
  let D : Fin k → ℕ := fun i => (q i * Δw - (w i : ℤ) * Δq).natAbs
  let U : Finset ℕ := (Finset.univ.erase b).image D
  have ha_mem_erase : a ∈ Finset.univ.erase b :=
    Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩
  have hU_nonempty : U.Nonempty := ⟨D a, Finset.mem_image_of_mem D ha_mem_erase⟩
  let m : ℕ := U.card
  have hm_ge : 1 ≤ m := Finset.card_pos.mpr hU_nonempty
  have hm_lt : m < k := by
    calc
      m ≤ (Finset.univ.erase b).card := Finset.card_image_le
      _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
      _ < k := by omega
  let emb := U.orderEmbOfFin rfl
  let u : Fin m → ℕ := fun j => emb j
  have hu_mono : StrictMono u := emb.strictMono
  have hu_pos : ∀ j : Fin m, 0 < u j := by
    intro j
    have hj_mem : u j ∈ U := Finset.orderEmbOfFin_mem U rfl j
    obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hj_mem
    rw [← hi_eq]
    exact Int.natAbs_pos.mpr (hdet_ne i)
  refine ⟨Δw, Δq, m, u, hm_ge, hm_lt, hu_pos, hu_mono, ?_⟩
  intro i
  have hDi_mem : D i ∈ U := by
    by_cases hib : i = b
    · subst hib
      have hDa_eq : D b = D a := by
        dsimp [D]
        rw [hdet_ab]
      rw [hDa_eq]
      exact Finset.mem_image_of_mem D ha_mem_erase
    · exact Finset.mem_image_of_mem D (Finset.mem_erase.mpr ⟨hib, Finset.mem_univ i⟩)
  have hDi_range : D i ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact hDi_mem
  obtain ⟨j, hj⟩ := hDi_range
  refine ⟨j, ?_⟩
  have hcast : ((D i : ℕ) : ℤ) = |q i * Δw - (w i : ℤ) * Δq| := Int.natCast_natAbs _
  rw [← hcast, ← hj]


private lemma mss_gcd_sum_reduction_gen (k D_prev D ℓ : ℕ) (hk : 3 ≤ k)
    (hℓ : 2 ≤ ℓ)
    (hgap : (1 : ℝ) / (D : ℝ) + 1 / (2 * (ℓ : ℝ)) ≤ 1 / (D_prev : ℝ))
    (w : Fin k → ℕ) (hw : ∀ i : Fin k, 0 < w i) (hmono : StrictMono w)
    (hgcd : Finset.univ.gcd w = 1)
    (hsum : ℓ ^ (k - 1) < ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w)
    (h_smaller : ∀ (m : ℕ), 1 ≤ m → m < k → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D_prev : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D : ℝ) := by
  obtain ⟨q, β, hnot_prop, hshort⟩ := exists_short_nonproportional_vec_gen hk (by omega) hw hgcd hsum
  obtain ⟨Δw, Δq, m, u, hm_ge, hm_lt, hu_pos, hu_mono, hu_cover⟩ :=
    exists_merged_speeds hk hw hmono hnot_prop
  obtain ⟨τ, hτ_nonneg, hτ⟩ := h_smaller m hm_ge hm_lt u hu_pos hu_mono
  let s : ℝ := τ * (Δw : ℝ)
  let t₀ : ℝ := -τ * (Δq : ℝ)
  let sqReal : Fin k → ℝ := fun i => s * (q i : ℝ) + t₀ * (w i : ℝ)
  have hdist_sq : ∀ i : Fin k,
      dist ((sqReal i : ℝ) : UnitAddCircle) 0 ≥ 1 / (D_prev : ℝ) := by
    intro i
    obtain ⟨j, hj⟩ := hu_cover i
    have hj_real : |(q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ)| = (u j : ℝ) := by
      exact_mod_cast hj
    have hexpr : sqReal i = τ * ((q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ)) := by
      dsimp [sqReal, s, t₀]
      ring
    have habs_tau : |τ * ((q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ))| = τ * (u j : ℝ) := by
      rw [abs_mul, abs_of_nonneg hτ_nonneg, hj_real]
    rw [hexpr, ← unitAddCircle_dist_abs_single, habs_tau]
    exact hτ j
  let z_s : ℤ := ⌊s + 1 / 2⌋
  let θ : ℝ := (z_s : ℝ) - s
  have hθ_abs : |θ| ≤ 1 / 2 := by
    dsimp [θ, z_s]
    rw [abs_le]
    have h1 := Int.sub_one_lt_floor (s + 1 / 2)
    have h2 := Int.floor_le (s + 1 / 2)
    constructor <;> linarith
  let t₁ : ℝ := t₀ + θ * β
  let t : ℝ := |t₁|
  refine ⟨t, abs_nonneg t₁, ?_⟩
  intro i
  have ht_abs : dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 =
      dist ((t₁ * (w i : ℝ) : ℝ) : UnitAddCircle) 0 := by
    dsimp [t]
    have hw_abs : |(w i : ℝ)| = (w i : ℝ) := abs_of_pos (Nat.cast_pos.mpr (hw i))
    have hmul : |t₁| * (w i : ℝ) = |t₁ * (w i : ℝ)| := by rw [abs_mul, hw_abs]
    rw [hmul, unitAddCircle_dist_abs_single]
  rw [ht_abs]
  let yReal : ℝ := t₁ * (w i : ℝ)
  let errReal : ℝ := -θ * ((q i : ℝ) + β * (w i : ℝ))
  let X : UnitAddCircle := (sqReal i : UnitAddCircle)
  let Y : UnitAddCircle := (yReal : UnitAddCircle)
  have hdiff_eq : X - Y = (errReal : UnitAddCircle) := by
    change (sqReal i : UnitAddCircle) - (yReal : UnitAddCircle) = (errReal : UnitAddCircle)
    rw [← QuotientAddGroup.mk_sub]
    have hring : sqReal i - yReal = (((z_s * q i : ℤ) : ℝ)) + errReal := by
      dsimp [sqReal, yReal, errReal, t₁, θ]
      push_cast
      ring
    rw [hring, QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, zero_add]
  have herr_le : |errReal| ≤ 1 / (2 * (ℓ : ℝ)) := by
    dsimp [errReal]
    calc
      |-θ * ((q i : ℝ) + β * (w i : ℝ))| = |θ| * |(q i : ℝ) + β * (w i : ℝ)| := by
        rw [abs_mul, abs_neg]
      _ ≤ (1 / 2) * (1 / (ℓ : ℝ)) := mul_le_mul hθ_abs (hshort i) (abs_nonneg _) (by norm_num)
      _ = 1 / (2 * (ℓ : ℝ)) := by ring
  have herr_lt_half : |errReal| < 1 / 2 := by
    have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hfrac_lt : 1 / (2 * (ℓ : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt herr_le hfrac_lt
  have hdist_XY : dist X Y ≤ 1 / (2 * (ℓ : ℝ)) := by
    rw [dist_eq_norm, hdiff_eq, ← dist_zero_right, unitAddCircle_dist_eq_abs_of_lt_half herr_lt_half]
    exact herr_le
  have htri : dist X 0 ≤ dist X Y + dist Y 0 := dist_triangle X Y 0
  have hX0 : 1 / (D_prev : ℝ) ≤ dist X 0 := hdist_sq i
  linarith

/- ### Module 3: Bootstrap `1 ≤ m ≤ 7` from `H1` -/

private lemma lrc_nat_le_four :
    ∀ (m : ℕ), 1 ≤ m → m ≤ 4 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
  intro m hm1 hm4 u hu_pos hu_mono
  rcases eq_or_ne m 1 with rfl | hm_ne1
  · exact lrc_pos_one (fun i => (u i : ℝ)) (fun i => Nat.cast_pos.mpr (hu_pos i))
  rcases eq_or_ne m 2 with rfl | hm_ne2
  · exact lrc_pos_two (fun i => (u i : ℝ))
      (fun i => Nat.cast_pos.mpr (hu_pos i)) (fun i j hij => Nat.cast_lt.mpr (hu_mono hij))
  rcases eq_or_ne m 3 with rfl | hm_ne3
  · exact lrc_pos_three (fun i => (u i : ℝ))
      (fun i => Nat.cast_pos.mpr (hu_pos i)) (fun i j hij => Nat.cast_lt.mpr (hu_mono hij))
  have hm_eq4 : m = 4 := by omega
  subst hm_eq4
  refine lrc_nat_gcd_reduction 4 (by decide) u hu_pos hu_mono ?_
  intro w hw_pos _ hw_gcd
  by_cases hdvd5 : ∃ i : Fin 4, 5 ∣ w i
  · exact lrc_nat_four w hw_pos hw_gcd hdvd5
  · exact lrc_small_divisor_sieve (k := 4) (j := 5) (by decide) (by decide) w
      (fun i hi => hdvd5 ⟨i, hi⟩)



/- ### Module 3: Weakened-Separation Bootstrap Ladder (r = 5..9 at 1 / (r + 2)) & Discrete Wills 1 / (2r) -/

private lemma lrc_step_weak_from_base {r : ℕ} (hr5 : 5 ≤ r)
    (h_smaller : ∀ (m : ℕ), 1 ≤ m → m < r → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((r + 1 : ℕ) : ℝ))
    (h_core : ∀ (w : Fin r → ℕ),
      (∀ i : Fin r, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
      (∀ i₀ : Fin r, (Finset.univ.erase i₀).gcd w = 1) →
      (∀ j : ℕ, 2 ≤ j → j ≤ r + 2 → ∃ i : Fin r, j ∣ w i) →
      (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset.erase ∅, S.gcd w) ≤
        (Nat.choose (r + 2) 2) ^ (r - 1) →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin r, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((r + 2 : ℕ) : ℝ)) :
    ∀ (u : Fin r → ℕ), (∀ i : Fin r, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin r, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((r + 2 : ℕ) : ℝ) := by
  intro u hu_pos hu_mono
  refine lrc_nat_gcd_reduction_gen r (r + 2) (by omega) u hu_pos hu_mono ?_
  intro w hw_pos hw_mono hw_gcd
  rcases lt_or_ge ((Nat.choose (r + 2) 2) ^ (r - 1))
      (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset.erase ∅, S.gcd w) with hsum_gt | hsum_le
  · have h2c : 2 * Nat.choose (r + 2) 2 = (r + 1) * (r + 2) := two_mul_choose_two (r + 1)
    have hℓ2 : 2 ≤ Nat.choose (r + 2) 2 := by
      have : 6 * 7 ≤ (r + 1) * (r + 2) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hgap : (1 : ℝ) / ((r + 2 : ℕ) : ℝ) + 1 / (2 * ((Nat.choose (r + 2) 2 : ℕ) : ℝ)) ≤
        1 / ((r + 1 : ℕ) : ℝ) := by
      have h2cr : (2 : ℝ) * ((Nat.choose (r + 2) 2 : ℕ) : ℝ) =
          ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) := by exact_mod_cast h2c
      have h1pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have h2pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
      have heq : (1 : ℝ) / ((r + 2 : ℕ) : ℝ) + 1 / (2 * ((Nat.choose (r + 2) 2 : ℕ) : ℝ)) =
          1 / ((r + 1 : ℕ) : ℝ) := by
        rw [h2cr]
        push_cast
        field_simp [ne_of_gt h1pos, ne_of_gt h2pos]
        ring
      exact heq.le
    exact mss_gcd_sum_reduction_gen r (r + 1) (r + 2) (Nat.choose (r + 2) 2) (by omega)
      hℓ2 hgap w hw_pos hw_mono hw_gcd hsum_gt h_smaller
  by_cases h_sub : ∀ i₀ : Fin r, (Finset.univ.erase i₀).gcd w = 1
  · by_cases h_sdiv : ∀ j : ℕ, 2 ≤ j → j ≤ r + 2 → ∃ i : Fin r, j ∣ w i
    · exact h_core w hw_pos hw_mono hw_gcd h_sub h_sdiv hsum_le
    · simp only [not_forall, not_exists] at h_sdiv
      obtain ⟨j, hj2, hjr, hndvd⟩ := h_sdiv
      exact lrc_small_divisor_sieve_gen hj2 hjr w hndvd
  · simp only [not_forall] at h_sub
    obtain ⟨i₀, hi₀⟩ := h_sub
    exact lrc_nat_one_exception_sieve_gen r (r + 1) (r + 2) (by omega) (by omega) (by omega) (by omega)
      w hw_pos hw_mono hw_gcd i₀ hi₀ (h_smaller (r - 1) (by omega) (by omega))

private lemma lrc_weak_le_nine (h1 : H1) :
    ∀ (r : ℕ), 1 ≤ r → r ≤ 9 → ∀ (u : Fin r → ℕ),
      (∀ i : Fin r, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin r, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ) := by
  have h_le4 : ∀ (m : ℕ), 1 ≤ m → m ≤ 4 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) := by
    intro m hm1 hm4 u hu_pos hu_mono
    obtain ⟨t, ht0, ht⟩ := lrc_nat_le_four m hm1 hm4 u hu_pos hu_mono
    refine ⟨t, ht0, fun i => le_trans ?_ (ht i)⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ 6))
  have h_le5 : ∀ (m : ℕ), 1 ≤ m → m ≤ 5 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 : ℕ) : ℝ) := by
    intro m hm1 hm5 u hu_pos hu_mono
    rcases lt_or_eq_of_le hm5 with hlt | rfl
    · obtain ⟨t, ht0, ht⟩ := h_le4 m hm1 (by omega) u hu_pos hu_mono
      exact ⟨t, ht0, fun i => le_trans (one_div_le_one_div_of_le (by positivity) (by norm_num)) (ht i)⟩
    · exact lrc_step_weak_from_base (r := 5) le_rfl
        (fun m' hm'1 hm'lt => h_le4 m' hm'1 (by omega)) (h1 5 le_rfl (by decide)) u hu_pos hu_mono
  have h_le6 : ∀ (m : ℕ), 1 ≤ m → m ≤ 6 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((8 : ℕ) : ℝ) := by
    intro m hm1 hm6 u hu_pos hu_mono
    rcases lt_or_eq_of_le hm6 with hlt | rfl
    · obtain ⟨t, ht0, ht⟩ := h_le5 m hm1 (by omega) u hu_pos hu_mono
      exact ⟨t, ht0, fun i => le_trans (one_div_le_one_div_of_le (by positivity) (by norm_num)) (ht i)⟩
    · exact lrc_step_weak_from_base (r := 6) (by decide)
        (fun m' hm'1 hm'lt => h_le5 m' hm'1 (by omega)) (h1 6 (by decide) (by decide)) u hu_pos hu_mono
  have h_le7 : ∀ (m : ℕ), 1 ≤ m → m ≤ 7 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((9 : ℕ) : ℝ) := by
    intro m hm1 hm7 u hu_pos hu_mono
    rcases lt_or_eq_of_le hm7 with hlt | rfl
    · obtain ⟨t, ht0, ht⟩ := h_le6 m hm1 (by omega) u hu_pos hu_mono
      exact ⟨t, ht0, fun i => le_trans (one_div_le_one_div_of_le (by positivity) (by norm_num)) (ht i)⟩
    · exact lrc_step_weak_from_base (r := 7) (by decide)
        (fun m' hm'1 hm'lt => h_le6 m' hm'1 (by omega)) (h1 7 (by decide) (by decide)) u hu_pos hu_mono
  have h_le8 : ∀ (m : ℕ), 1 ≤ m → m ≤ 8 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((10 : ℕ) : ℝ) := by
    intro m hm1 hm8 u hu_pos hu_mono
    rcases lt_or_eq_of_le hm8 with hlt | rfl
    · obtain ⟨t, ht0, ht⟩ := h_le7 m hm1 (by omega) u hu_pos hu_mono
      exact ⟨t, ht0, fun i => le_trans (one_div_le_one_div_of_le (by positivity) (by norm_num)) (ht i)⟩
    · exact lrc_step_weak_from_base (r := 8) (by decide)
        (fun m' hm'1 hm'lt => h_le7 m' hm'1 (by omega)) (h1 8 (by decide) (by decide)) u hu_pos hu_mono
  intro r hr1 hr9 u hu_pos hu_mono
  rcases lt_or_eq_of_le hr9 with hlt | rfl
  · obtain ⟨t, ht0, ht⟩ := h_le8 r hr1 (by omega) u hu_pos hu_mono
    exact ⟨t, ht0, fun i => le_trans (one_div_le_one_div_of_le (by positivity) (by norm_num)) (ht i)⟩
  · exact lrc_step_weak_from_base (r := 9) (by decide)
      (fun m' hm'1 hm'lt => h_le8 m' hm'1 (by omega)) (h1 9 (by decide) le_rfl) u hu_pos hu_mono

-- Discrete Wills 1 / (2r) theorem: every finite subset S with 2 * S.card <= D achieves separation 1 / D.
private lemma lrc_half_separation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (D : ℕ) (hD : 2 ≤ D) (hS : 2 * S.card ≤ D)
    (z : ι → ℕ) (hz : ∀ i ∈ S, 0 < z i) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i ∈ S, dist ((t * (z i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  let M : ℕ := ∏ i ∈ S, z i
  have hM_pos : 0 < M := Finset.prod_pos hz
  let Q : ℕ := D * M
  have hQ_pos : 0 < Q := Nat.mul_pos (by omega) hM_pos
  let bad : ι → Finset (Fin Q) := fun i =>
    Finset.univ.filter (fun a : Fin Q =>
      ¬ (Q ≤ D * ((a.val * z i) % Q) ∧ D * ((a.val * z i) % Q) ≤ (D - 1) * Q))
  have hbad_card : ∀ i ∈ S, (bad i).card ≤ 2 * M - 1 := by
    intro i hi
    have hzi_pos : 0 < z i := hz i hi
    have hdvd : z i ∣ M := Finset.dvd_prod_of_mem z hi
    let L : ℕ := M / z i
    have hziL : z i * L = M := Nat.mul_div_cancel' hdvd
    have hL_pos : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h0 | hpos
      · exfalso; rw [h0, mul_zero] at hziL; omega
      · exact hpos
    have hQ_eq : Q = z i * (D * L) := by dsimp [Q]; rw [← hziL]; ring
    have hDL_pos : 0 < D * L := Nat.mul_pos (by omega) hL_pos
    let BadRem : Finset ℕ := Finset.range L ∪ Finset.Ioo ((D - 1) * L) (D * L)
    have hBadRem_card : BadRem.card ≤ 2 * L - 1 := by
      have hu := Finset.card_union_le (Finset.range L) (Finset.Ioo ((D - 1) * L) (D * L))
      rw [Finset.card_range, Nat.card_Ioo] at hu
      have hDL_add : (D - 1) * L + L = D * L := by
        calc (D - 1) * L + L = ((D - 1) + 1) * L := by ring
          _ = D * L := by rw [Nat.sub_add_cancel (by omega)]
      have hDL_sub : D * L - (D - 1) * L = L := by omega
      rw [hDL_sub] at hu
      change BadRem.card ≤ L + (L - 1) at hu
      omega
    let f : Fin Q → ℕ × ℕ := fun a => (a.val / (D * L), a.val % (D * L))
    have hf_inj : Set.InjOn f (bad i : Set (Fin Q)) := by
      intro a _ b _ hab
      have hq : a.val / (D * L) = b.val / (D * L) := congr_arg Prod.fst hab
      have hr : a.val % (D * L) = b.val % (D * L) := congr_arg Prod.snd hab
      apply Fin.ext
      calc
        a.val = D * L * (a.val / (D * L)) + a.val % (D * L) := (Nat.div_add_mod a.val (D * L)).symm
        _ = D * L * (b.val / (D * L)) + b.val % (D * L) := by rw [hq, hr]
        _ = b.val := Nat.div_add_mod b.val (D * L)
    have hf_maps : Set.MapsTo f (bad i : Set (Fin Q)) ((Finset.range (z i) ×ˢ BadRem : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro a ha
      have ha_bad := (Finset.mem_filter.mp ha).2
      have ha_isLt : a.val < Q := a.isLt
      dsimp [f]
      generalize a.val = n at ha_bad ha_isLt ⊢
      have hmod_mul : (n * z i) % Q = z i * (n % (D * L)) := by
        rw [hQ_eq, mul_comm n (z i), Nat.mul_mod_mul_left]
      have hrem_lt : n % (D * L) < D * L := Nat.mod_lt n hDL_pos
      have hnot_Icc : ¬ (L ≤ n % (D * L) ∧ n % (D * L) ≤ (D - 1) * L) := by
        intro ⟨hlo, hhi⟩
        apply ha_bad
        rw [hmod_mul, hQ_eq]
        constructor
        · have : D * L ≤ D * (n % (D * L)) := Nat.mul_le_mul_left D hlo
          nlinarith
        · have : D * (n % (D * L)) ≤ D * ((D - 1) * L) := Nat.mul_le_mul_left D hhi
          nlinarith
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
      · exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hQ_eq]; exact ha_isLt)
      · rcases lt_or_ge (n % (D * L)) L with hlt | hge
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
        · have hgt : (D - 1) * L < n % (D * L) := by omega
          exact Finset.mem_union_right _ (Finset.mem_Ioo.mpr ⟨hgt, hrem_lt⟩)
    have hcard_le : (bad i).card ≤ (Finset.range (z i) ×ˢ BadRem).card :=
      Finset.card_le_card_of_injOn f hf_maps hf_inj
    rw [Finset.card_product, Finset.card_range] at hcard_le
    have hmul_le : z i * BadRem.card ≤ z i * (2 * L - 1) := Nat.mul_le_mul_left (z i) hBadRem_card
    have hzi_bound : z i * (2 * L - 1) ≤ 2 * M - 1 := by
      have h1 : z i * (2 * L - 1) + z i = 2 * M := by
        calc
          z i * (2 * L - 1) + z i = z i * ((2 * L - 1) + 1) := by ring
          _ = z i * (2 * L) := by congr 1; omega
          _ = 2 * (z i * L) := by ring
          _ = 2 * M := by rw [hziL]
      omega
    exact le_trans (le_trans hcard_le hmul_le) hzi_bound
  let allBad : Finset (Fin Q) := S.biUnion bad
  have hallBad_lt : allBad.card < Q := by
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hle : allBad.card ≤ S.card * (2 * M - 1) := by
      calc
        allBad.card ≤ ∑ i ∈ S, (bad i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ S, (2 * M - 1) := Finset.sum_le_sum hbad_card
        _ = S.card * (2 * M - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hstrict : S.card * (2 * M - 1) < 2 * S.card * M := by
      have h1 : S.card * (2 * M - 1) + S.card = 2 * S.card * M := by
        calc
          S.card * (2 * M - 1) + S.card = S.card * ((2 * M - 1) + 1) := by ring
          _ = S.card * (2 * M) := by congr 1; omega
          _ = 2 * S.card * M := by ring
      omega
    have hDM : 2 * S.card * M ≤ Q := Nat.mul_le_mul_right M hS
    omega
  have hex : (Finset.univ \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_fin] at hcard; omega
  obtain ⟨a₀, ha₀⟩ := hex
  have ha₀_not : a₀ ∉ allBad := (Finset.mem_sdiff.mp ha₀).2
  refine ⟨(a₀.val : ℝ) / (Q : ℝ), by positivity, fun i hi => ?_⟩
  have ha₀_i : a₀ ∉ bad i := fun h => ha₀_not (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)
  have hgood : Q ≤ D * ((a₀.val * z i) % Q) ∧ D * ((a₀.val * z i) % Q) ≤ (D - 1) * Q := by
    by_contra hnot
    exact ha₀_i (Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hnot⟩)
  exact unitAddCircle_dist_ge_of_mod_Icc hQ_pos hD a₀.val (z i) hgood.1 hgood.2

/- ### Module 4: Arbitrary-Harmonic Prime Unit-Seed Sieve & Sharp Exact-Spacing Real-Time q-adic Concentration -/

private theorem multi_harmonic_prime_sieve {m k q : ℕ} (hk : 2 ≤ k) (hq : Nat.Prime q)
    (hq_gt : k + 1 < q) (hcnt : 2 * m * ((q - 1) / (k + 1)) < q - 1)
    (z : Fin m → ℕ) (hndvd : ∀ r : Fin m, ¬ (q ∣ z r)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  let B : ℕ := (q - 1) / (k + 1)
  have hB_pos : 1 ≤ B := Nat.div_pos (by omega) (by omega)
  have hBk : B * (k + 1) ≤ q - 1 := by
    rw [mul_comm]; exact Nat.mul_div_le (q - 1) (k + 1)
  have hB1k : q ≤ (B + 1) * (k + 1) := by
    have hdiv : (k + 1) * B + (q - 1) % (k + 1) = q - 1 := Nat.div_add_mod (q - 1) (k + 1)
    have hmod : (q - 1) % (k + 1) < k + 1 := Nat.mod_lt (q - 1) (by omega)
    have hq1 : q = (q - 1) + 1 := by omega
    nlinarith
  have h2B_lt : 2 * B < q := by
    have h3B : 3 * B ≤ (k + 1) * B := Nat.mul_le_mul_right B (by omega)
    have hle : (k + 1) * B ≤ q - 1 := Nat.mul_div_le (q - 1) (k + 1)
    omega
  let zeroFin : Fin q := ⟨0, hq.pos⟩
  let unitsFin : Finset (Fin q) := Finset.univ.erase zeroFin
  have hunits_card : unitsFin.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ zeroFin), Finset.card_fin]
  let badFor : Fin m → Finset (Fin q) := fun r =>
    unitsFin.filter (fun x => (x.val * z r) % q ≤ B ∨ q - B ≤ (x.val * z r) % q)
  have hbad_card : ∀ r : Fin m, (badFor r).card ≤ 2 * B := by
    intro r
    let g : Fin q → ℕ := fun x => (0 + x.val * z r) % q
    have hg_inj : Function.Injective g := add_mul_mod_inj hq (hndvd r)
    have hmaps : Set.MapsTo g (badFor r : Set (Fin q))
        ((Finset.Icc 1 B ∪ Finset.Icc (q - B) (q - 1) : Finset ℕ) : Set ℕ) := by
      intro x hx
      have hx_mem := Finset.mem_filter.mp hx
      have hx_ne0 : x.val ≠ 0 := fun hv => (Finset.mem_erase.mp hx_mem.1).1 (Fin.ext hv)
      have hx_ndvd : ¬ (q ∣ x.val) := by
        intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; have := x.isLt; omega
      have hprod_ndvd : ¬ (q ∣ x.val * z r) := fun hdvd =>
        (hq.dvd_mul.mp hdvd).elim hx_ndvd (hndvd r)
      have hgx_eq : g x = (x.val * z r) % q := by dsimp [g]; rw [zero_add]
      have hgx_pos : 1 ≤ g x := by
        rw [hgx_eq]
        exact Nat.one_le_iff_ne_zero.mpr (fun h0 => hprod_ndvd (Nat.dvd_of_mod_eq_zero h0))
      have hgx_lt : g x < q := by rw [hgx_eq]; exact Nat.mod_lt _ hq.pos
      refine Finset.mem_coe.mpr ?_
      rcases hx_mem.2 with hlo | hhi
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hgx_pos, by rw [hgx_eq]; exact hlo⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by rw [hgx_eq]; exact hhi, by omega⟩)
    have hle := Finset.card_le_card_of_injOn g hmaps (fun a _ b _ h => hg_inj h)
    have hu := Finset.card_union_le (Finset.Icc 1 B) (Finset.Icc (q - B) (q - 1))
    rw [Nat.card_Icc, Nat.card_Icc] at hu
    omega
  let allBad : Finset (Fin q) := Finset.univ.biUnion badFor
  have hallBad_lt : allBad.card < unitsFin.card := by
    rw [hunits_card]
    calc
      allBad.card ≤ ∑ r ∈ (Finset.univ : Finset (Fin m)), (badFor r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ (Finset.univ : Finset (Fin m)), (2 * B) := Finset.sum_le_sum (fun r _ => hbad_card r)
      _ = 2 * m * B := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
      _ < q - 1 := hcnt
  have hex : (unitsFin \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨x₀, hx₀⟩ := hex
  have hx_units : x₀ ∈ unitsFin := (Finset.mem_sdiff.mp hx₀).1
  have hx_not : x₀ ∉ allBad := (Finset.mem_sdiff.mp hx₀).2
  refine ⟨(x₀.val : ℝ) / (q : ℝ), by positivity, fun r => ?_⟩
  have hx_r : x₀ ∉ badFor r := fun h => hx_not (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h⟩)
  have hnot_or : ¬ ((x₀.val * z r) % q ≤ B ∨ q - B ≤ (x₀.val * z r) % q) :=
    fun hor => hx_r (Finset.mem_filter.mpr ⟨hx_units, hor⟩)
  let rem : ℕ := (x₀.val * z r) % q
  have hrem_lo : B + 1 ≤ rem := by dsimp [rem]; omega
  have hrem_hi : rem ≤ q - B - 1 := by dsimp [rem]; omega
  have hlo : q ≤ (k + 1) * rem := by
    have : (k + 1) * (B + 1) ≤ (k + 1) * rem := Nat.mul_le_mul_left (k + 1) hrem_lo
    nlinarith
  have hhi : (k + 1) * rem ≤ (k + 1 - 1) * q := by
    rw [Nat.add_sub_cancel]
    have h1 : (k + 1) * rem ≤ (k + 1) * (q - (B + 1)) :=
      Nat.mul_le_mul_left (k + 1) (by omega)
    have h2 : (k + 1) * (q - (B + 1)) + (k + 1) * (B + 1) = (k + 1) * q := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    nlinarith
  exact unitAddCircle_dist_ge_of_mod_Icc hq.pos (by omega) x₀.val (z r) hlo hhi

private lemma unitAddCircle_add_natCast' (x : ℝ) (n : ℕ) :
    ((x + (n : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  have h : ((x + (((n : ℤ) : ℝ)) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, add_zero]
  simpa using h

-- Exact-spacing real-time shift bound: for prime q > p >= 2 and q ∤ u, at most
-- (2 * q - 1) / p + 1 shifts x in Fin q land in (-1/p, 1/p) mod 1.
private lemma card_bad_shifts_le_exact {p q : ℕ} (hp : 2 ≤ p) (hq : Nat.Prime q) (hpq : p < q)
    (θ : ℝ) (u : ℕ) (hu : ¬ (q ∣ u)) :
    (Finset.univ.filter (fun x : Fin q =>
      ¬ (dist ((θ + ((x.val * u : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) 0 ≥
        1 / (p : ℝ)))).card ≤ (2 * q - 1) / p + 1 := by
  have hndvd_pq : ¬ (p ∣ q) := by
    intro hdvd
    rcases hq.eq_one_or_self_of_dvd p hdvd with h1 | h2 <;> omega
  let q_int : ℤ := ⌊(q : ℝ) * θ⌋
  let β : ℝ := (q : ℝ) * θ - (q_int : ℝ)
  have hβ_lo : 0 ≤ β := sub_nonneg.mpr (Int.floor_le ((q : ℝ) * θ))
  have hβ_lt : β < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ((q : ℝ) * θ))
  have hq_int_ne : (q : ℤ) ≠ 0 := by omega
  have hmod_nonneg : 0 ≤ q_int % (q : ℤ) := Int.emod_nonneg q_int hq_int_ne
  let r₀ : ℕ := (q_int % (q : ℤ)).toNat
  have hr₀_cast : (r₀ : ℤ) = q_int % (q : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hq_div : (q : ℤ) * (q_int / (q : ℤ)) + (r₀ : ℤ) = q_int := by
    rw [hr₀_cast]; exact Int.mul_ediv_add_emod q_int (q : ℤ)
  let g : Fin q → ℕ := fun x => (r₀ + x.val * u) % q
  have hg_inj : Function.Injective g := add_mul_mod_inj hq hu
  have hbad_ineq : ∀ x : Fin q,
      ¬ (dist ((θ + ((x.val * u : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ)) →
      (p : ℝ) * ((g x : ℝ) + β) < (q : ℝ) ∨
      (p : ℝ) * ((q : ℝ) - ((g x : ℝ) + β)) < (q : ℝ) := by
    intro x hbad
    by_contra hnot
    push Not at hnot
    apply hbad
    let m_x : ℕ := (r₀ + x.val * u) / q
    let k_z : ℤ := q_int / (q : ℤ) + (m_x : ℤ)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hq_real : (q : ℝ) * ((q_int / (q : ℤ) : ℤ) : ℝ) + (r₀ : ℝ) = (q_int : ℝ) := by
      exact_mod_cast hq_div
    have hm_real : (q : ℝ) * (m_x : ℝ) + (g x : ℝ) = (r₀ : ℝ) + (x.val : ℝ) * (u : ℝ) := by
      exact_mod_cast Nat.div_add_mod (r₀ + x.val * u) q
    have hθ_eq : θ + ((x.val * u : ℕ) : ℝ) / (q : ℝ) =
        (k_z : ℝ) + ((g x : ℝ) + β) / (q : ℝ) := by
      dsimp [k_z, β]; push_cast; field_simp [ne_of_gt hq_pos]; linarith
    refine unitAddCircle_dist_ge_of_Icc _ (1 / (p : ℝ)) k_z ?_ ?_
    · rw [hθ_eq]
      have h1 : 1 / (p : ℝ) ≤ ((g x : ℝ) + β) / (q : ℝ) := by
        rw [div_le_div_iff₀ hp_pos hq_pos]; linarith [hnot.1]
      linarith
    · rw [hθ_eq]
      have h2 : ((g x : ℝ) + β) / (q : ℝ) ≤ 1 - 1 / (p : ℝ) := by
        have hsub : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [ne_of_gt hp_pos]
        rw [hsub, div_le_div_iff₀ hq_pos hp_pos]; linarith [hnot.2]
      linarith
  let B : ℕ := (q - 1) / p
  let rem_q : ℕ := q - B * p
  have hq_split : q = B * p + rem_q := by
    have hle : B * p ≤ q - 1 := by rw [mul_comm]; exact Nat.mul_div_le (q - 1) p
    omega
  have hrem_pos : 1 ≤ rem_q := by
    have hle : B * p ≤ q - 1 := by rw [mul_comm]; exact Nat.mul_div_le (q - 1) p
    omega
  have hrem_lt : rem_q < p := by
    have hdiv : p * B + (q - 1) % p = q - 1 := Nat.div_add_mod (q - 1) p
    have hmod : (q - 1) % p < p := Nat.mod_lt (q - 1) (by omega)
    have hq1 : q = (q - 1) + 1 := by omega
    have hrem_le : rem_q ≤ p := by nlinarith
    rcases lt_or_eq_of_le hrem_le with hlt | heq
    · exact hlt
    · exfalso; apply hndvd_pq; refine ⟨B + 1, ?_⟩; nlinarith
  have hB_pos : 1 ≤ B := Nat.div_pos (by omega) (by omega)
  have hB_lt_q : B + 1 ≤ q := by
    have : 2 * B ≤ B * p := by rw [mul_comm 2 B]; exact Nat.mul_le_mul_left B hp
    omega
  let badSet : Finset (Fin q) := Finset.univ.filter (fun x : Fin q =>
    ¬ (dist ((θ + ((x.val * u : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ)))
  change badSet.card ≤ (2 * q - 1) / p + 1
  rcases le_or_gt (2 * rem_q) p with h2rem_le | h2rem_gt
  · have hM_ge : 2 * B + 1 ≤ (2 * q - 1) / p + 1 := by
      have h2q : 2 * B * p + 2 * rem_q = 2 * q := by nlinarith
      have : 2 * B * p ≤ 2 * q - 1 := by omega
      have hdiv : 2 * B ≤ (2 * q - 1) / p := (Nat.le_div_iff_mul_le (by omega)).mpr this
      omega
    rcases lt_or_ge ((p : ℝ) * β) (rem_q : ℝ) with hβ_sm | hβ_lg
    · have hmaps : Set.MapsTo g (badSet : Set (Fin q))
          ((Finset.range (B + 1) ∪ Finset.Ico (q - B) q : Finset ℕ) : Set ℕ) := by
        intro x hx
        have hgx_lt : g x < q := Nat.mod_lt _ hq.pos
        have hineq := hbad_ineq x (Finset.mem_filter.mp hx).2
        refine Finset.mem_coe.mpr ?_
        rcases hineq with hlo | hhi
        · have hgx_le : g x ≤ B := by
            have h1 : (p : ℝ) * (g x : ℝ) < (q : ℝ) := by nlinarith
            have h2 : p * g x < q := by exact_mod_cast h1
            nlinarith
          exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
        · have hgx_ge : q - B ≤ g x := by
            have h2rem_r : (2 : ℝ) * (rem_q : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2rem_le
            have hq_r : (q : ℝ) = (B : ℝ) * (p : ℝ) + (rem_q : ℝ) := by exact_mod_cast hq_split
            have h1 : (p : ℝ) * ((q - 1 - g x : ℕ) : ℝ) < (B : ℝ) * (p : ℝ) := by
              have hcast : ((q - 1 - g x : ℕ) : ℝ) = (q : ℝ) - 1 - (g x : ℝ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
              rw [hcast]; nlinarith
            have h2 : p * (q - 1 - g x) < p * B := by
              rw [mul_comm p B]; exact_mod_cast h1
            have h3 : q - 1 - g x < B := Nat.lt_of_mul_lt_mul_left h2
            omega
          exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hgx_ge, hgx_lt⟩)
      have hle := Finset.card_le_card_of_injOn g hmaps (fun a _ b _ h => hg_inj h)
      have hu := Finset.card_union_le (Finset.range (B + 1)) (Finset.Ico (q - B) q)
      rw [Finset.card_range, Nat.card_Ico] at hu
      omega
    · have hmaps : Set.MapsTo g (badSet : Set (Fin q))
          ((Finset.range B ∪ Finset.Ico (q - B - 1) q : Finset ℕ) : Set ℕ) := by
        intro x hx
        have hgx_lt : g x < q := Nat.mod_lt _ hq.pos
        have hineq := hbad_ineq x (Finset.mem_filter.mp hx).2
        refine Finset.mem_coe.mpr ?_
        rcases hineq with hlo | hhi
        · have hgx_ltB : g x < B := by
            have hq_r : (q : ℝ) = (B : ℝ) * (p : ℝ) + (rem_q : ℝ) := by exact_mod_cast hq_split
            have h1 : (p : ℝ) * (g x : ℝ) < (B : ℝ) * (p : ℝ) := by nlinarith
            have h2 : p * g x < p * B := by rw [mul_comm p B]; exact_mod_cast h1
            exact Nat.lt_of_mul_lt_mul_left h2
          exact Finset.mem_union_left _ (Finset.mem_range.mpr hgx_ltB)
        · have hgx_ge : q - B - 1 ≤ g x := by
            have hq_r : (q : ℝ) = (B : ℝ) * (p : ℝ) + (rem_q : ℝ) := by exact_mod_cast hq_split
            have h1 : (p : ℝ) * ((q - 1 - g x : ℕ) : ℝ) < ((B + 1 : ℕ) : ℝ) * (p : ℝ) := by
              have hcast : ((q - 1 - g x : ℕ) : ℝ) = (q : ℝ) - 1 - (g x : ℝ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
              have hrem_r : (rem_q : ℝ) < (p : ℝ) := by exact_mod_cast hrem_lt
              rw [hcast]; push_cast; nlinarith
            have h2 : p * (q - 1 - g x) < p * (B + 1) := by
              rw [mul_comm p (B + 1)]; exact_mod_cast h1
            have h3 : q - 1 - g x < B + 1 := Nat.lt_of_mul_lt_mul_left h2
            omega
          exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hgx_ge, hgx_lt⟩)
      have hle := Finset.card_le_card_of_injOn g hmaps (fun a _ b _ h => hg_inj h)
      have hu := Finset.card_union_le (Finset.range B) (Finset.Ico (q - B - 1) q)
      rw [Finset.card_range, Nat.card_Ico] at hu
      omega
  · have hM_ge : 2 * B + 2 ≤ (2 * q - 1) / p + 1 := by
      have h2q : 2 * B * p + 2 * rem_q = 2 * q := by nlinarith
      have hstep : (2 * B + 1) * p + 1 ≤ 2 * q := by nlinarith
      have : (2 * B + 1) * p ≤ 2 * q - 1 := by omega
      have hdiv : 2 * B + 1 ≤ (2 * q - 1) / p := (Nat.le_div_iff_mul_le (by omega)).mpr this
      omega
    have hmaps : Set.MapsTo g (badSet : Set (Fin q))
        ((Finset.range (B + 1) ∪ Finset.Ico (q - B - 1) q : Finset ℕ) : Set ℕ) := by
      intro x hx
      have hgx_lt : g x < q := Nat.mod_lt _ hq.pos
      have hineq := hbad_ineq x (Finset.mem_filter.mp hx).2
      refine Finset.mem_coe.mpr ?_
      rcases hineq with hlo | hhi
      · have hgx_le : g x ≤ B := by
          have h1 : (p : ℝ) * (g x : ℝ) < (q : ℝ) := by nlinarith
          have h2 : p * g x < q := by exact_mod_cast h1
          nlinarith
        exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      · have hgx_ge : q - B - 1 ≤ g x := by
          have hq_r : (q : ℝ) = (B : ℝ) * (p : ℝ) + (rem_q : ℝ) := by exact_mod_cast hq_split
          have hrem_r : (rem_q : ℝ) < (p : ℝ) := by exact_mod_cast hrem_lt
          have h1 : (p : ℝ) * ((q - 1 - g x : ℕ) : ℝ) < ((B + 1 : ℕ) : ℝ) * (p : ℝ) := by
            have hcast : ((q - 1 - g x : ℕ) : ℝ) = (q : ℝ) - 1 - (g x : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
            rw [hcast]; push_cast; nlinarith
          have h2 : p * (q - 1 - g x) < p * (B + 1) := by
            rw [mul_comm p (B + 1)]; exact_mod_cast h1
          have h3 : q - 1 - g x < B + 1 := Nat.lt_of_mul_lt_mul_left h2
          omega
        exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hgx_ge, hgx_lt⟩)
    have hle := Finset.card_le_card_of_injOn g hmaps (fun a _ b _ h => hg_inj h)
    have hu := Finset.card_union_le (Finset.range (B + 1)) (Finset.Ico (q - B - 1) q)
    rw [Finset.card_range, Nat.card_Ico] at hu
    omega

private lemma pow_dvd_pow_mul_iff' {p e u j : ℕ} (hp : Nat.Prime p) (hu : ¬ (p ∣ u)) :
    p ^ j ∣ p ^ e * u ↔ j ≤ e := by
  constructor
  · intro hdvd
    by_contra hlt
    have hsplit : j = e + (j - e) := by omega
    rw [hsplit, pow_add] at hdvd
    have hdvd_u : p ^ (j - e) ∣ u :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp (by simpa [mul_assoc] using hdvd)
    exact hu (dvd_trans (dvd_pow_self p (by omega)) hdvd_u)
  · intro hle
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hle) u

private theorem multi_harmonic_padic_sieve {m k q : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hq : Nat.Prime q) (hq_gt : k + 1 < q)
    (z : Fin m → ℕ) (hz : ∀ r : Fin m, 0 < z r) (hdvd_q : ∃ r : Fin m, q ∣ z r)
    (h_no_conc : ¬ ((∃ a : ℕ, 1 ≤ a ∧ (∀ r : Fin m, ¬ (q ^ (a + 1) ∣ z r)) ∧
        q - 1 ≤ 2 * ((q - 1) / (k + 1)) * (Finset.univ.filter fun r : Fin m => q ^ a ∣ z r).card) ∨
      (∃ a : ℕ, (∃ r_hi : Fin m, q ^ (a + 1) ∣ z r_hi) ∧
        q ≤ ((2 * q - 1) / (k + 1) + 1) * (Finset.univ.filter
          fun r : Fin m => q ^ a ∣ z r ∧ ¬ (q ^ (a + 1) ∣ z r)).card))) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  let B : ℕ := (q - 1) / (k + 1)
  let M_q : ℕ := (2 * q - 1) / (k + 1) + 1
  have hB_pos : 1 ≤ B := Nat.div_pos (by omega) (by omega)
  have hB1k : q ≤ (B + 1) * (k + 1) := by
    have hdiv : (k + 1) * B + (q - 1) % (k + 1) = q - 1 := Nat.div_add_mod (q - 1) (k + 1)
    have hmod : (q - 1) % (k + 1) < k + 1 := Nat.mod_lt (q - 1) (by omega)
    have hq1 : q = (q - 1) + 1 := by omega
    nlinarith
  have h2B_lt : 2 * B < q := by
    have h3B : 3 * B ≤ (k + 1) * B := Nat.mul_le_mul_right B (by omega)
    have hle : (k + 1) * B ≤ q - 1 := Nat.mul_div_le (q - 1) (k + 1)
    omega
  have hex := fun r => exists_pow_mul_not_dvd hq.two_le (z r) (hz r)
  let e : Fin m → ℕ := fun r => Classical.choose (hex r)
  let u : Fin m → ℕ := fun r => Classical.choose (Classical.choose_spec (hex r))
  have hu_spec : ∀ r, 0 < u r ∧ ¬ (q ∣ u r) ∧ z r = q ^ (e r) * u r :=
    fun r => Classical.choose_spec (Classical.choose_spec (hex r))
  have hu_not : ∀ r, ¬ (q ∣ u r) := fun r => (hu_spec r).2.1
  have hz_decomp : ∀ r, z r = q ^ (e r) * u r := fun r => (hu_spec r).2.2
  let top_e : ℕ := Finset.univ.sup e
  have he_le : ∀ r, e r ≤ top_e := fun r => Finset.le_sup (Finset.mem_univ r)
  have htop_ge : 1 ≤ top_e := by
    obtain ⟨r₀, hr₀⟩ := hdvd_q
    have he_pos : 1 ≤ e r₀ := by
      rcases Nat.eq_zero_or_pos (e r₀) with h0 | hpos
      · exfalso; rw [hz_decomp r₀, h0, pow_zero, one_mul] at hr₀; exact hu_not r₀ hr₀
      · exact hpos
    exact le_trans he_pos (he_le r₀)
  obtain ⟨r_max, _, hr_max⟩ := Finset.exists_max_image Finset.univ e ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have he_max : e r_max = top_e :=
    le_antisymm (he_le r_max) (Finset.sup_le fun r _ => hr_max r (Finset.mem_univ r))
  let Sm : Finset (Fin m) := Finset.univ.filter (fun r => e r = top_e)
  have hSm_eq : Sm = Finset.univ.filter (fun r => q ^ top_e ∣ z r) := by
    ext r; simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hz_decomp r, pow_dvd_pow_mul_iff' hq (hu_not r)]
    have := he_le r; omega
  have hSm_lt : 2 * B * Sm.card < q - 1 := by
    rw [hSm_eq]; by_contra hge
    have hnot_top : ∀ r : Fin m, ¬ (q ^ (top_e + 1) ∣ z r) := by
      intro r hdvd; rw [hz_decomp r, pow_dvd_pow_mul_iff' hq (hu_not r)] at hdvd
      have := he_le r; omega
    exact h_no_conc (Or.inl ⟨top_e, htop_ge, hnot_top, Nat.le_of_not_lt hge⟩)
  have hlevel : ∀ a < top_e, M_q * (Finset.univ.filter (fun r : Fin m => e r = a)).card < q := by
    intro a ha_lt
    have hr_hi : q ^ (a + 1) ∣ z r_max := by
      rw [hz_decomp r_max, pow_dvd_pow_mul_iff' hq (hu_not r_max)]; omega
    have hfilt_eq : Finset.univ.filter (fun r : Fin m => e r = a) =
        Finset.univ.filter (fun r : Fin m => q ^ a ∣ z r ∧ ¬ (q ^ (a + 1) ∣ z r)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hz_decomp r, pow_dvd_pow_mul_iff' hq (hu_not r), pow_dvd_pow_mul_iff' hq (hu_not r)]
      omega
    rw [hfilt_eq]; by_contra hge
    exact h_no_conc (Or.inr ⟨a, ⟨r_max, hr_hi⟩, Nat.le_of_not_lt hge⟩)
  -- Step 1: pick unit seed x_top for top layer Sm.
  let zeroFin : Fin q := ⟨0, hq.pos⟩
  let unitsFin : Finset (Fin q) := Finset.univ.erase zeroFin
  have hunits_card : unitsFin.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ zeroFin), Finset.card_fin]
  let badTop : Fin m → Finset (Fin q) := fun r =>
    unitsFin.filter (fun x => (x.val * u r) % q ≤ B ∨ q - B ≤ (x.val * u r) % q)
  have hbadTop_card : ∀ r ∈ Sm, (badTop r).card ≤ 2 * B := by
    intro r _
    let g : Fin q → ℕ := fun x => (0 + x.val * u r) % q
    have hg_inj : Function.Injective g := add_mul_mod_inj hq (hu_not r)
    have hmaps : Set.MapsTo g (badTop r : Set (Fin q))
        ((Finset.Icc 1 B ∪ Finset.Icc (q - B) (q - 1) : Finset ℕ) : Set ℕ) := by
      intro x hx
      have hx_mem := Finset.mem_filter.mp hx
      have hx_ne0 : x.val ≠ 0 := fun hv => (Finset.mem_erase.mp hx_mem.1).1 (Fin.ext hv)
      have hx_ndvd : ¬ (q ∣ x.val) := by
        intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; have := x.isLt; omega
      have hprod_ndvd : ¬ (q ∣ x.val * u r) := fun hdvd =>
        (hq.dvd_mul.mp hdvd).elim hx_ndvd (hu_not r)
      have hgx_eq : g x = (x.val * u r) % q := by dsimp [g]; rw [zero_add]
      have hgx_pos : 1 ≤ g x := by
        rw [hgx_eq]
        exact Nat.one_le_iff_ne_zero.mpr (fun h0 => hprod_ndvd (Nat.dvd_of_mod_eq_zero h0))
      have hgx_lt : g x < q := by rw [hgx_eq]; exact Nat.mod_lt _ hq.pos
      refine Finset.mem_coe.mpr ?_
      rcases hx_mem.2 with hlo | hhi
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hgx_pos, by rw [hgx_eq]; exact hlo⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by rw [hgx_eq]; exact hhi, by omega⟩)
    have hle := Finset.card_le_card_of_injOn g hmaps (fun a _ b _ h => hg_inj h)
    have hu := Finset.card_union_le (Finset.Icc 1 B) (Finset.Icc (q - B) (q - 1))
    rw [Nat.card_Icc, Nat.card_Icc] at hu
    omega
  let allBadTop : Finset (Fin q) := Sm.biUnion badTop
  have hallBadTop_lt : allBadTop.card < unitsFin.card := by
    rw [hunits_card]
    calc
      allBadTop.card ≤ ∑ r ∈ Sm, (badTop r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Sm, (2 * B) := Finset.sum_le_sum hbadTop_card
      _ = 2 * B * Sm.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ < q - 1 := hSm_lt
  have hex_top : (unitsFin \ allBadTop).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨x_top, hx_top⟩ := hex_top
  have hx_units : x_top ∈ unitsFin := (Finset.mem_sdiff.mp hx_top).1
  have hx_not_top : x_top ∉ allBadTop := (Finset.mem_sdiff.mp hx_top).2
  let t₀ : ℝ := (x_top.val : ℝ) / ((q ^ (top_e + 1) : ℕ) : ℝ)
  have ht₀_top : ∀ r : Fin m, top_e ≤ e r →
      dist ((t₀ * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro r hge
    have heq : e r = top_e := le_antisymm (he_le r) hge
    have hr_Sm : r ∈ Sm := Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩
    have hx_r : x_top ∉ badTop r := fun h => hx_not_top (Finset.mem_biUnion.mpr ⟨r, hr_Sm, h⟩)
    have hnot_or : ¬ ((x_top.val * u r) % q ≤ B ∨ q - B ≤ (x_top.val * u r) % q) :=
      fun hor => hx_r (Finset.mem_filter.mpr ⟨hx_units, hor⟩)
    have hrew : t₀ * (z r : ℝ) = ((x_top.val : ℝ) / (q : ℝ)) * (u r : ℝ) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
      have hqt_pos : (0 : ℝ) < ((q ^ top_e : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos top_e)
      dsimp [t₀]; rw [hz_decomp r, heq, pow_succ]; push_cast
      field_simp [ne_of_gt hq_pos, ne_of_gt hqt_pos]
    rw [hrew]
    let rem : ℕ := (x_top.val * u r) % q
    have hrem_lo : B + 1 ≤ rem := by dsimp [rem]; omega
    have hrem_hi : rem ≤ q - B - 1 := by dsimp [rem]; omega
    have hlo : q ≤ (k + 1) * rem := by
      have : (k + 1) * (B + 1) ≤ (k + 1) * rem := Nat.mul_le_mul_left (k + 1) hrem_lo
      nlinarith
    have hhi : (k + 1) * rem ≤ (k + 1 - 1) * q := by
      rw [Nat.add_sub_cancel]
      have h1 : (k + 1) * rem ≤ (k + 1) * (q - (B + 1)) := Nat.mul_le_mul_left (k + 1) (by omega)
      have h2 : (k + 1) * (q - (B + 1)) + (k + 1) * (B + 1) = (k + 1) * q := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      nlinarith
    exact unitAddCircle_dist_ge_of_mod_Icc hq.pos (by omega) x_top.val (u r) hlo hhi
  -- Step 2: real-time Hensel lifting downwards from top_e to 0 using card_bad_shifts_le_exact.
  have hstep : ∀ s ≤ top_e, ∃ t : ℝ, 0 ≤ t ∧
      ∀ r : Fin m, top_e - s ≤ e r →
        dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨t₀, by dsimp [t₀]; positivity, fun r hr => ht₀_top r (by omega)⟩
    | succ s ih =>
      intro hs_le
      obtain ⟨t_prev, ht_prev, hprev⟩ := ih (by omega)
      let a : ℕ := top_e - (s + 1)
      have ha_lt : a < top_e := by omega
      let Sa : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => e r = a)
      let badFor : Fin m → Finset (Fin q) := fun r =>
        Finset.univ.filter (fun x : Fin q =>
          ¬ (dist ((t_prev * (z r : ℝ) + ((x.val * u r : ℕ) : ℝ) / (q : ℝ) : ℝ) :
            UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)))
      have hbad_card : ∀ r ∈ Sa, (badFor r).card ≤ M_q :=
        fun r _ => card_bad_shifts_le_exact (by omega) hq hq_gt (t_prev * (z r : ℝ)) (u r) (hu_not r)
      let allBad : Finset (Fin q) := Sa.biUnion badFor
      have hallBad_lt : allBad.card < q := by
        calc
          allBad.card ≤ ∑ r ∈ Sa, (badFor r).card := Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ Sa, M_q := Finset.sum_le_sum hbad_card
          _ = M_q * Sa.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ < q := hlevel a ha_lt
      have hex_a : (Finset.univ \ allBad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [Finset.card_fin] at hcard; omega
      obtain ⟨x₀, hx₀⟩ := hex_a
      have hx₀_not : x₀ ∉ allBad := (Finset.mem_sdiff.mp hx₀).2
      let t_next : ℝ := t_prev + (x₀.val : ℝ) / ((q ^ (a + 1) : ℕ) : ℝ)
      refine ⟨t_next, by dsimp [t_next]; positivity, fun r hge => ?_⟩
      rcases eq_or_lt_of_le hge with her_eq | her_gt
      · have hr_Sa : r ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_univ r, her_eq.symm⟩
        have hx₀_r : x₀ ∉ badFor r := fun h => hx₀_not (Finset.mem_biUnion.mpr ⟨r, hr_Sa, h⟩)
        have hgood : dist ((t_prev * (z r : ℝ) + ((x₀.val * u r : ℕ) : ℝ) / (q : ℝ) : ℝ) :
            UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
          by_contra hnot
          exact hx₀_r (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hnot⟩)
        have hrew : t_next * (z r : ℝ) =
            t_prev * (z r : ℝ) + ((x₀.val * u r : ℕ) : ℝ) / (q : ℝ) := by
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
          have hqa_pos : (0 : ℝ) < ((q ^ a : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos a)
          dsimp [t_next]; rw [hz_decomp r, ← her_eq, pow_succ]; push_cast
          field_simp [ne_of_gt hq_pos, ne_of_gt hqa_pos]; ring
        rwa [hrew]
      · have hdvd_a1 : q ^ (a + 1) ∣ z r := by
          rw [hz_decomp r, pow_dvd_pow_mul_iff' hq (hu_not r)]; omega
        obtain ⟨q_r, hqr⟩ := hdvd_a1
        have hrew : t_next * (z r : ℝ) = t_prev * (z r : ℝ) + ((x₀.val * q_r : ℕ) : ℝ) := by
          have hqa1_ne : (q : ℝ) ^ (a + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero)
          dsimp [t_next]; rw [hqr]; push_cast; field_simp [hqa1_ne]
        rw [hrew, unitAddCircle_add_natCast']
        exact hprev r (by omega)
  obtain ⟨t, ht0, hall⟩ := hstep top_e le_rfl
  exact ⟨t, ht0, fun r => hall r (by omega)⟩

/- ### Module 5: Band Exclusion, Nested-Interval Non-Lacunarity & Composite GCD-Weighted Modular Lifting -/

private lemma band_solution_subset {ι : Type*} (S : Finset ι) (k L M : ℕ)
    (hL : 0 < L) (hM : M ≤ k * L) (z : ι → ℕ)
    (hband : ∀ r ∈ S, L ≤ z r ∧ z r ≤ M) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ r ∈ S, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  let t : ℝ := 1 / ((L : ℝ) + (M : ℝ))
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsum_pos : (0 : ℝ) < (L : ℝ) + (M : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hM_r : (M : ℝ) ≤ (k : ℝ) * (L : ℝ) := by exact_mod_cast hM
  have hlo : 1 / ((k + 1 : ℕ) : ℝ) ≤ (L : ℝ) / ((L : ℝ) + (M : ℝ)) := by
    rw [div_le_div_iff₀ hk1_pos hsum_pos]; push_cast; nlinarith
  refine ⟨t, by dsimp [t]; positivity, fun r hr => ?_⟩
  obtain ⟨hLr, hrM⟩ := hband r hr
  have hLr_r : (L : ℝ) ≤ (z r : ℝ) := by exact_mod_cast hLr
  have hrM_r : (z r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hrM
  have heq : t * (z r : ℝ) = (z r : ℝ) / ((L : ℝ) + (M : ℝ)) := by dsimp [t]; ring
  have htop : (M : ℝ) / ((L : ℝ) + (M : ℝ)) = 1 - (L : ℝ) / ((L : ℝ) + (M : ℝ)) := by
    field_simp [ne_of_gt hsum_pos]; ring
  rw [heq]
  refine unitAddCircle_dist_ge_of_Icc_zero _ (1 / ((k + 1 : ℕ) : ℝ)) ?_ ?_
  · exact le_trans hlo (div_le_div_of_nonneg_right hLr_r hsum_pos.le)
  · exact le_trans (div_le_div_of_nonneg_right hrM_r hsum_pos.le) (by linarith)

private lemma lrc_lacunary_gen (m k : ℕ) (hm : 3 ≤ m) (hk : 3 ≤ k) (z : Fin m → ℕ)
    (hz_pos : ∀ r : Fin m, 0 < z r) (hz_mono : StrictMono z)
    (hlac : ∀ i j : Fin m, i.val + 1 = j.val → j.val + 1 < m →
      2 * k * z i ≤ (k - 1) * z j) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  let δ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  let L : ℝ := ((k : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL_nonneg : 0 ≤ L := div_nonneg (by linarith) hk_pos.le
  have hLδ_sum : L + 2 * δ ≤ 1 := by
    have heq : L + 2 * δ = 1 := by dsimp [L, δ]; push_cast; field_simp [ne_of_gt hk_pos]; ring
    exact heq.le
  have h_nested : ∀ (j : ℕ) (hj : j + 1 < m),
      ∃ a b : ℝ, 0 ≤ a ∧
        b - a = L / (z ⟨j, by omega⟩ : ℝ) ∧
        ∀ (r : Fin m), r.val ≤ j → ∀ t : ℝ, a ≤ t → t ≤ b →
          dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ δ := by
    intro j
    induction j with
    | zero =>
      intro hj
      let i0 : Fin m := ⟨0, by omega⟩
      have hz0 : (0 : ℝ) < (z i0 : ℝ) := Nat.cast_pos.mpr (hz_pos i0)
      refine ⟨δ / (z i0 : ℝ), (1 - δ) / (z i0 : ℝ), by positivity, ?_, ?_⟩
      · have h1 : (1 - δ) / (z i0 : ℝ) - δ / (z i0 : ℝ) = (1 - 2 * δ) / (z i0 : ℝ) := by ring
        rw [h1]; congr 1; dsimp [L, δ]; push_cast; field_simp [ne_of_gt hk_pos]; ring
      · intro r hr t hta htb
        have hr_eq : r = i0 := Fin.ext (by dsimp [i0]; omega)
        rw [hr_eq]
        have hlo : δ ≤ t * (z i0 : ℝ) := by have := (div_le_iff₀ hz0).mp hta; linarith
        have hhi : t * (z i0 : ℝ) ≤ 1 - δ := by have := (le_div_iff₀ hz0).mp htb; linarith
        exact unitAddCircle_dist_ge_of_Icc_zero (t * (z i0 : ℝ)) δ hlo hhi
    | succ j ih =>
      intro hj_succ
      obtain ⟨a, b, ha0, hba, h_safe⟩ := ih (by omega)
      let ij : Fin m := ⟨j, by omega⟩
      let ij1 : Fin m := ⟨j + 1, by omega⟩
      have hzj : (0 : ℝ) < (z ij : ℝ) := Nat.cast_pos.mpr (hz_pos ij)
      have hzj1 : (0 : ℝ) < (z ij1 : ℝ) := Nat.cast_pos.mpr (hz_pos ij1)
      have hlac_step : 2 * (k : ℝ) * (z ij : ℝ) ≤ ((k : ℝ) - 1) * (z ij1 : ℝ) := by
        have hnat := hlac ij ij1 rfl hj_succ
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← hk1]; exact_mod_cast hnat
      have hBA : 2 * L + 2 * δ ≤ (z ij1 : ℝ) * b - (z ij1 : ℝ) * a := by
        have h1 : (z ij1 : ℝ) * b - (z ij1 : ℝ) * a = (z ij1 : ℝ) * (L / (z ij : ℝ)) := by
          rw [← mul_sub, hba]
        have h2 : 2 * L + 2 * δ = (2 * (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
          dsimp [L, δ]; push_cast; field_simp [ne_of_gt hk_pos]; ring
        have h3 : (z ij1 : ℝ) * (L / (z ij : ℝ)) =
            (((k : ℝ) - 1) * (z ij1 : ℝ)) / (((k + 1 : ℕ) : ℝ) * (z ij : ℝ)) := by
          dsimp [L]; ring
        rw [h1, h2, h3, div_le_div_iff₀ hk_pos (by positivity)]
        nlinarith
      obtain ⟨C, D, z_int, hAC, hDB, hDC, hz1, hz2⟩ :=
        exists_subinterval_dist_ge ((z ij1 : ℝ) * a) ((z ij1 : ℝ) * b) δ L hδ_nonneg hL_nonneg hLδ_sum hBA
      have ha_le : a ≤ C / (z ij1 : ℝ) := (le_div_iff₀ hzj1).mpr (by linarith)
      have hb_le : D / (z ij1 : ℝ) ≤ b := (div_le_iff₀ hzj1).mpr (by linarith)
      refine ⟨C / (z ij1 : ℝ), D / (z ij1 : ℝ), le_trans ha0 ha_le, ?_, ?_⟩
      · rw [← sub_div, hDC]
      · intro r hr t hta htb
        rcases Nat.of_le_succ hr with hr_le | hr_eq
        · exact h_safe r hr_le t (le_trans ha_le hta) (le_trans htb hb_le)
        · have hr_fin : r = ij1 := Fin.ext hr_eq
          rw [hr_fin]
          have hCt : C ≤ t * (z ij1 : ℝ) := (div_le_iff₀ hzj1).mp hta
          have htD : t * (z ij1 : ℝ) ≤ D := (le_div_iff₀ hzj1).mp htb
          exact unitAddCircle_dist_ge_of_Icc (t * (z ij1 : ℝ)) δ z_int (le_trans hz1 hCt) (le_trans htD hz2)
  obtain ⟨a, b, ha0, hba, h_safe⟩ := h_nested (m - 2) (by omega)
  let iprev : Fin m := ⟨m - 2, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have hz_prev : (0 : ℝ) < (z iprev : ℝ) := Nat.cast_pos.mpr (hz_pos iprev)
  have hz_last : (0 : ℝ) < (z ilast : ℝ) := Nat.cast_pos.mpr (hz_pos ilast)
  have hz_lt : (z iprev : ℝ) < (z ilast : ℝ) :=
    Nat.cast_lt.mpr (hz_mono (by rw [Fin.lt_def]; dsimp [iprev, ilast]; omega))
  have hBA_last : 2 * (0 : ℝ) + 2 * δ ≤ (z ilast : ℝ) * b - (z ilast : ℝ) * a := by
    have h1 : (z ilast : ℝ) * b - (z ilast : ℝ) * a = ((z ilast : ℝ) / (z iprev : ℝ)) * L := by
      rw [← mul_sub, hba]; ring
    have h_ratio : 1 ≤ (z ilast : ℝ) / (z iprev : ℝ) := (one_le_div hz_prev).mpr hz_lt.le
    have hL_le : 1 * L ≤ ((z ilast : ℝ) / (z iprev : ℝ)) * L :=
      mul_le_mul_of_nonneg_right h_ratio hL_nonneg
    have h2δ_le_L : 2 * δ ≤ L := by
      dsimp [δ, L]; rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
    linarith
  obtain ⟨C, D, z_int, hAC, hDB, hDC, hz1, hz2⟩ :=
    exists_subinterval_dist_ge ((z ilast : ℝ) * a) ((z ilast : ℝ) * b) δ 0 hδ_nonneg le_rfl (by linarith) hBA_last
  have hCD : C = D := by linarith
  have ha_t : a ≤ C / (z ilast : ℝ) := (le_div_iff₀ hz_last).mpr (by linarith)
  have ht_b : C / (z ilast : ℝ) ≤ b := (div_le_iff₀ hz_last).mpr (by linarith)
  refine ⟨C / (z ilast : ℝ), le_trans ha0 ha_t, fun r => ?_⟩
  rcases le_or_gt r.val (m - 2) with hr_le | hr_gt
  · exact h_safe r hr_le (C / (z ilast : ℝ)) ha_t ht_b
  · have hr_eq : r = ilast := Fin.ext (by dsimp [ilast]; omega)
    rw [hr_eq, div_mul_cancel₀ C (ne_of_gt hz_last)]
    exact unitAddCircle_dist_ge_of_Icc C δ z_int hz1 (hCD ▸ hz2)

-- Composite GCD-weighted modular lifting: shifts t₀ by j / q preserve all multiples of q,
-- while each outsider r with 2*q <= D * gcd(q, z r) forbids at most gcd(q, z r) shifts.
private lemma bad_shift_modEq {q' u a b : ℕ} (hq' : 0 < q') (hcop : Nat.Coprime q' u)
    {x δ : ℝ} (hsep : 2 * δ ≤ 1 / (q' : ℝ))
    (ha : dist ((x + (a : ℝ) * (u : ℝ) / (q' : ℝ) : ℝ) : UnitAddCircle) 0 < δ)
    (hb : dist ((x + (b : ℝ) * (u : ℝ) / (q' : ℝ) : ℝ) : UnitAddCircle) 0 < δ) :
    a ≡ b [MOD q'] := by
  let xa : ℝ := x + (a : ℝ) * (u : ℝ) / (q' : ℝ)
  let xb : ℝ := x + (b : ℝ) * (u : ℝ) / (q' : ℝ)
  change dist (xa : UnitAddCircle) 0 < δ at ha
  change dist (xb : UnitAddCircle) 0 < δ at hb
  rw [dist_zero_right, UnitAddCircle.norm_eq] at ha hb
  have hdiff : |(xb - (round xb : ℝ)) - (xa - (round xa : ℝ))| < 2 * δ :=
    (abs_sub _ _).trans_lt (by linarith)
  have hq'R : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'
  let n : ℤ := ((b : ℤ) - (a : ℤ)) * (u : ℤ) - (q' : ℤ) * (round xb - round xa)
  have hn : (n : ℝ) = (q' : ℝ) * ((xb - (round xb : ℝ)) - (xa - (round xa : ℝ))) := by
    dsimp [n, xa, xb]; push_cast; field_simp [ne_of_gt hq'R]; ring
  have hn_lt : |(n : ℝ)| < 1 := by
    rw [hn, abs_mul, abs_of_pos hq'R]
    have h1 : (q' : ℝ) * |(xb - (round xb : ℝ)) - (xa - (round xa : ℝ))| < (q' : ℝ) * (2 * δ) :=
      mul_lt_mul_of_pos_left hdiff hq'R
    have h2 : (q' : ℝ) * (2 * δ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hsep hq'R.le
      rwa [mul_one_div_cancel (ne_of_gt hq'R)] at this
    exact lt_of_lt_of_le h1 h2
  have hn0 : n = 0 := by
    have ⟨hlo, hhi⟩ := abs_lt.mp hn_lt
    have hlo' : (-1 : ℤ) < n := by exact_mod_cast hlo
    have hhi' : n < 1 := by exact_mod_cast hhi
    omega
  apply Nat.ModEq.cancel_right_of_coprime hcop
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨round xb - round xa, ?_⟩
  push_cast
  dsimp [n] at hn0
  linarith

private theorem gcd_weighted_modular_lift {m D q : ℕ} (hD : 2 ≤ D) (hq : 2 ≤ q)
    (z : Fin m → ℕ) (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (hspacing : ∀ r : Fin m, ¬ (q ∣ z r) → 2 * q ≤ D * Nat.gcd q (z r))
    (hbudget : (∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ (q ∣ z r)), Nat.gcd q (z r)) < q)
    (hgood : ∀ r : Fin m, q ∣ z r → dist ((t₀ * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D : ℝ) := by
  let δ : ℝ := 1 / (D : ℝ)
  let Uq : Finset (Fin m) := Finset.univ.filter (fun r => ¬ (q ∣ z r))
  let bad : Fin m → Finset (Fin q) := fun r =>
    Finset.univ.filter (fun j : Fin q =>
      dist (((t₀ + (j.val : ℝ) / (q : ℝ)) * (z r : ℝ) : ℝ) : UnitAddCircle) 0 < δ)
  have hbad_card : ∀ r ∈ Uq, (bad r).card ≤ Nat.gcd q (z r) := by
    intro r hr
    have hndvd : ¬ (q ∣ z r) := (Finset.mem_filter.mp hr).2
    let d : ℕ := Nat.gcd q (z r)
    let q' : ℕ := q / d
    let u : ℕ := z r / d
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (z r) (by omega)
    have hq_eq : q = q' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left q (z r))).symm
    have hz_eq : z r = u * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right q (z r))).symm
    have hq'_pos : 0 < q' := by
      rcases Nat.eq_zero_or_pos q' with h0 | hpos
      · exfalso; rw [h0, zero_mul] at hq_eq; omega
      · exact hpos
    have hcop : Nat.Coprime q' u := Nat.coprime_div_gcd_div_gcd hd_pos
    have hsep : 2 * δ ≤ 1 / (q' : ℝ) := by
      have hs := hspacing r hndvd
      have hs' : 2 * q' ≤ D := by
        have : (2 * q') * d ≤ D * d := by nlinarith
        exact Nat.le_of_mul_le_mul_right this hd_pos
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      have hq'_r : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
      dsimp [δ]
      rw [mul_one_div, div_le_div_iff₀ hD_pos hq'_r]
      exact_mod_cast (by omega : 2 * q' ≤ 1 * D)
    have hphase : ∀ j ∈ bad r,
        dist ((t₀ * (z r : ℝ) + (j.val : ℝ) * (u : ℝ) / (q' : ℝ) : ℝ) : UnitAddCircle) 0 < δ := by
      intro j hj
      have hx := (Finset.mem_filter.mp hj).2
      have hq'R : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq'_pos.ne'
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have heq : (t₀ + (j.val : ℝ) / (q : ℝ)) * (z r : ℝ) =
          t₀ * (z r : ℝ) + (j.val : ℝ) * (u : ℝ) / (q' : ℝ) := by
        have hqR : (q : ℝ) = (q' : ℝ) * (d : ℝ) := by exact_mod_cast hq_eq
        have hzR : (z r : ℝ) = (u : ℝ) * (d : ℝ) := by exact_mod_cast hz_eq
        rw [hqR, hzR]; field_simp [hq'R, hdR]
      rwa [heq] at hx
    have hcard_le : (bad r).card ≤ (Finset.range d).card := by
      refine Finset.card_le_card_of_injOn (fun j : Fin q => j.val / q') ?_ ?_
      · intro j _
        refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
        rw [Nat.div_lt_iff_lt_mul hq'_pos, mul_comm d q', ← hq_eq]
        exact j.isLt
      · intro a ha b hb hab
        have hmod : a.val ≡ b.val [MOD q'] :=
          bad_shift_modEq hq'_pos hcop hsep (hphase a ha) (hphase b hb)
        change a.val / q' = b.val / q' at hab
        apply Fin.ext
        calc
          a.val = q' * (a.val / q') + a.val % q' := (Nat.div_add_mod a.val q').symm
          _ = q' * (b.val / q') + b.val % q' := by rw [hab, show a.val % q' = b.val % q' from hmod]
          _ = b.val := Nat.div_add_mod b.val q'
    simpa [Finset.card_range] using hcard_le
  let allBad : Finset (Fin q) := Uq.biUnion bad
  have hallBad_lt : allBad.card < q := by
    calc
      allBad.card ≤ ∑ r ∈ Uq, (bad r).card := Finset.card_biUnion_le
      _ ≤ ∑ r ∈ Uq, Nat.gcd q (z r) := Finset.sum_le_sum hbad_card
      _ < q := hbudget
  have hex : (Finset.univ \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_fin] at hcard; omega
  obtain ⟨j₀, hj₀⟩ := hex
  have hj₀_not : j₀ ∉ allBad := (Finset.mem_sdiff.mp hj₀).2
  refine ⟨t₀ + (j₀.val : ℝ) / (q : ℝ), add_nonneg ht₀ (by positivity), fun r => ?_⟩
  by_cases hdvd : q ∣ z r
  · obtain ⟨s, hs⟩ := hdvd
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : (t₀ + (j₀.val : ℝ) / (q : ℝ)) * (z r : ℝ) =
        t₀ * (z r : ℝ) + ((j₀.val * s : ℕ) : ℝ) := by
      rw [hs]; push_cast; field_simp [hqR]
    rw [hrew, unitAddCircle_add_natCast']
    exact hgood r ⟨s, hs⟩
  · have hr_Uq : r ∈ Uq := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hdvd⟩
    have hj₀_r : j₀ ∉ bad r := fun h => hj₀_not (Finset.mem_biUnion.mpr ⟨r, hr_Uq, h⟩)
    by_contra hlt
    exact hj₀_r (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, lt_of_not_ge hlt⟩)

/- ### Module 6: Quantitative Trigonometric Signed-Relation Obstruction via Discrete Fourier Orthogonality -/

private lemma complex_exp_sum_orthog {N : ℕ} (hN : 0 < N) (M : ℤ) (hM : |M| < (N : ℤ)) :
    (∑ j : Fin N, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((j.val : ℝ) / (N : ℝ) : ℂ) * (M : ℂ))) = if M = 0 then (N : ℂ) else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hM0 : M = 0
  · subst hM0
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one, ↓reduceIte]
  · rw [if_neg hM0]
    let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) / (N : ℂ))
    have hterm : ∀ j : Fin N,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j.val : ℝ) / (N : ℝ) : ℂ) * (M : ℂ)) =
        ζ ^ j.val := by
      intro j
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hsum_eq : (∑ j : Fin N, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((j.val : ℝ) / (N : ℝ) : ℂ) * (M : ℂ))) = ∑ j ∈ Finset.range N, ζ ^ j := by
      simp_rw [hterm]
      exact Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) N
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero (by norm_num)
          exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        · exact Complex.I_ne_zero
      have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((M : ℂ) / (N : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
        calc
          (2 * (Real.pi : ℂ) * Complex.I) * ((M : ℂ) / (N : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) / (N : ℂ) := by ring
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
      have hdiv_eq : (M : ℂ) / (N : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi_ne hmul
      have hMN_c : (M : ℂ) = (n : ℂ) * (N : ℂ) := (div_eq_iff hN_ne).mp hdiv_eq
      have hMN : M = n * (N : ℤ) := by exact_mod_cast hMN_c
      have habs : |M| = |n| * (N : ℤ) := by
        rw [hMN, abs_mul, abs_of_pos (by exact_mod_cast hN : (0 : ℤ) < (N : ℤ))]
      have hn_ne : n ≠ 0 := by intro hn0; rw [hn0, zero_mul] at hMN; exact hM0 hMN
      have hn_ge1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
      nlinarith
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨M, ?_⟩
      field_simp [hN_ne]
    rw [hsum_eq, geom_sum_eq hζ_ne1 N, hζN, sub_self, zero_div]

private lemma trig_factor_minus (θ : ℝ) :
    ((2 - 2 * Real.cos θ : ℝ) : ℂ) =
      ∑ e : Fin 3, ((if e = 1 then (2 : ℤ) else -1 : ℤ) : ℂ) *
        Complex.exp (((e.val : ℤ) - 1 : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [Fin.sum_univ_three]
  have h0 : (0 : Fin 3) ≠ 1 := by decide
  have h2 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h0, h2, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg,
    zero_sub, sub_self, zero_mul, Complex.exp_zero, mul_one]
  have he1 : Complex.exp (((1 : ℂ)) * (θ : ℂ) * Complex.I) =
      Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I := by
    rw [one_mul]; exact Complex.exp_mul_I (θ : ℂ)
  have he2 : Complex.exp (((-1 : ℂ)) * (θ : ℂ) * Complex.I) =
      Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
    have : ((-1 : ℂ)) * (θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I := by ring
    rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hsub21 : ((2 : ℂ) - 1) = 1 := by norm_num
  rw [hsub21, he1, he2, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

private lemma trig_factor_plus (θ : ℝ) :
    ((2 + 2 * Real.cos θ : ℝ) : ℂ) =
      ∑ e : Fin 3, ((if e = 1 then (2 : ℤ) else 1 : ℤ) : ℂ) *
        Complex.exp (((e.val : ℤ) - 1 : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [Fin.sum_univ_three]
  have h0 : (0 : Fin 3) ≠ 1 := by decide
  have h2 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h0, h2, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_ofNat,
    zero_sub, sub_self, zero_mul, Complex.exp_zero, mul_one]
  have he1 : Complex.exp (((1 : ℂ)) * (θ : ℂ) * Complex.I) =
      Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I := by
    rw [one_mul]; exact Complex.exp_mul_I (θ : ℂ)
  have he2 : Complex.exp (((-1 : ℂ)) * (θ : ℂ) * Complex.I) =
      Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
    have : ((-1 : ℂ)) * (θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I := by ring
    rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hsub21 : ((2 : ℂ) - 1) = 1 := by norm_num
  rw [hsub21, he1, he2, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

private lemma prod_minus_coeff {m : ℕ} (ε : Fin m → Fin 3) :
    (∏ r : Fin m, (if ε r = 1 then (2 : ℤ) else -1)) =
      (-1 : ℤ) ^ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card *
      (2 : ℤ) ^ (m - (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card) := by
  let S : Finset (Fin m) := Finset.univ.filter (fun r => ε r ≠ 1)
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
    (fun r => ε r ≠ 1) (fun r => if ε r = 1 then (2 : ℤ) else -1)
  rw [← hsplit]
  have h1 : ∏ r ∈ S, (if ε r = 1 then (2 : ℤ) else -1) = (-1 : ℤ) ^ S.card := by
    calc
      ∏ r ∈ S, (if ε r = 1 then (2 : ℤ) else -1) = ∏ _r ∈ S, (-1 : ℤ) :=
        Finset.prod_congr rfl fun r hr => if_neg (Finset.mem_filter.mp hr).2
      _ = (-1 : ℤ) ^ S.card := Finset.prod_const (-1 : ℤ)
  have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin m => ¬ (ε r ≠ 1)),
      (if ε r = 1 then (2 : ℤ) else -1) = (2 : ℤ) ^ (m - S.card) := by
    have hcard : (Finset.univ.filter (fun r : Fin m => ¬ (ε r ≠ 1))).card = m - S.card := by
      have hadd : S.card + (Finset.univ.filter (fun r : Fin m => ¬ (ε r ≠ 1))).card = m := by
        simpa [S] using
          Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m)) (fun r => ε r ≠ 1) (fun _ => (1 : ℕ))
      omega
    calc
      ∏ r ∈ Finset.univ.filter (fun r : Fin m => ¬ (ε r ≠ 1)),
          (if ε r = 1 then (2 : ℤ) else -1)
        = ∏ _r ∈ Finset.univ.filter (fun r : Fin m => ¬ (ε r ≠ 1)), (2 : ℤ) :=
          Finset.prod_congr rfl fun r hr => if_pos (not_not.mp (Finset.mem_filter.mp hr).2)
      _ = (2 : ℤ) ^ (Finset.univ.filter (fun r : Fin m => ¬ (ε r ≠ 1))).card := Finset.prod_const 2
      _ = (2 : ℤ) ^ (m - S.card) := by rw [hcard]
  rw [h1, h2]

private lemma prod_flip_coeff {m : ℕ} (ε : Fin m → Fin 3) (j : Fin m) :
    (∏ r : Fin m, (if r = j then (if ε r = 1 then (2 : ℤ) else 1)
        else (if ε r = 1 then (2 : ℤ) else -1))) =
      (if ε j = 1 then (1 : ℤ) else -1) *
      (∏ r : Fin m, (if ε r = 1 then (2 : ℤ) else -1)) := by
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
    (fun r => if r = j then (if ε r = 1 then (2 : ℤ) else 1)
      else (if ε r = 1 then (2 : ℤ) else -1)) (Finset.mem_univ j)
  have h2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
    (fun r => if ε r = 1 then (2 : ℤ) else -1) (Finset.mem_univ j)
  rw [← h1, ← h2]
  have hrest : (∏ r ∈ Finset.univ.erase j,
      (if r = j then (if ε r = 1 then (2 : ℤ) else 1)
        else (if ε r = 1 then (2 : ℤ) else -1))) =
      ∏ r ∈ Finset.univ.erase j, (if ε r = 1 then (2 : ℤ) else -1) :=
    Finset.prod_congr rfl fun r hr => if_neg (Finset.mem_erase.mp hr).1
  rw [if_pos rfl, hrest, ← mul_assoc]
  congr 1
  by_cases hj : ε j = 1
  · simp [hj]
  · simp [hj]

private theorem signed_relation_obstruction {m k : ℕ}
    (z : Fin m → ℕ) (b a : Fin m → ℕ) (D : ℕ)
    (hb : ∀ r : Fin m, 0 < b r) (haD : (∑ r : Fin m, a r) < D)
    (hcost : ∀ r : Fin m, 10 * (b r) ^ 2 * (D + a r) ≤ a r * (k + 1) ^ 2)
    (hfail : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    (∑ ε ∈ (Finset.univ : Finset (Fin m → Fin 3)).filter
        (fun ε => (∑ r : Fin m, (((ε r).val : ℤ) - 1) * ((b r * z r : ℕ) : ℤ)) = 0),
      ((((D - ∑ r : Fin m, a r : ℕ) : ℤ) +
          2 * ((∑ r ∈ Finset.univ.filter (fun r : Fin m => ε r ≠ 1), a r : ℕ) : ℤ)) *
        (-1 : ℤ) ^ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card *
        (2 : ℤ) ^ (m - (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card))) ≤ 0 := by
  let P : ℝ → ℝ := fun t => ∏ r : Fin m, (2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ)))
  let Q : Fin m → ℝ → ℝ := fun j t =>
    ∏ r : Fin m, (if r = j then 2 + 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ))
      else 2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ)))
  have hcos_nonneg : ∀ θ : ℝ, 0 ≤ 2 - 2 * Real.cos θ := fun θ => by linarith [Real.cos_le_one θ]
  have hcos_plus_nonneg : ∀ θ : ℝ, 0 ≤ 2 + 2 * Real.cos θ := fun θ => by linarith [Real.neg_one_le_cos θ]
  have hQ_nonneg : ∀ j t, 0 ≤ Q j t := by
    intro j t; refine Finset.prod_nonneg fun r _ => ?_
    split_ifs
    · exact hcos_plus_nonneg _
    · exact hcos_nonneg _
  -- Pointwise cover inequality: for every t >= 0, D * P t <= sum_j a j * Q j t.
  have hpointwise : ∀ t : ℝ, 0 ≤ t → (D : ℝ) * P t ≤ ∑ j : Fin m, (a j : ℝ) * Q j t := by
    intro t ht
    have hex_bad : ∃ r₀ : Fin m, dist ((t * (z r₀ : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / ((k + 1 : ℕ) : ℝ) := by
      by_contra hall; push Not at hall; exact hfail ⟨t, ht, hall⟩
    obtain ⟨r₀, hr₀⟩ := hex_bad
    rw [dist_zero_right, UnitAddCircle.norm_eq] at hr₀
    let x : ℝ := t * (z r₀ : ℝ) - (round (t * (z r₀ : ℝ)) : ℝ)
    have hx_lt : |x| < 1 / ((k + 1 : ℕ) : ℝ) := hr₀
    let θ : ℝ := Real.pi * (b r₀ : ℝ) * x
    have hangle_eq : 2 * Real.pi * t * ((b r₀ * z r₀ : ℕ) : ℝ) =
        2 * θ + ((b r₀ : ℤ) * round (t * (z r₀ : ℝ)) : ℤ) * (2 * Real.pi) := by
      dsimp [θ, x]; push_cast; ring
    have hcos_eq : Real.cos (2 * Real.pi * t * ((b r₀ * z r₀ : ℕ) : ℝ)) = Real.cos (2 * θ) := by
      rw [hangle_eq]; exact Real.cos_add_int_mul_two_pi (2 * θ) _
    have hminus_eq : 2 - 2 * Real.cos (2 * Real.pi * t * ((b r₀ * z r₀ : ℕ) : ℝ)) =
        4 * (Real.sin θ) ^ 2 := by
      rw [hcos_eq, Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq θ]
    have hplus_eq : 2 + 2 * Real.cos (2 * Real.pi * t * ((b r₀ * z r₀ : ℕ) : ℝ)) =
        4 * (1 - (Real.sin θ) ^ 2) := by
      rw [hcos_eq, Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq θ]
    have hsin_sq : (Real.sin θ) ^ 2 ≤ (10 * ((b r₀ : ℝ) ^ 2)) / (((k + 1 : ℕ) : ℝ) ^ 2) := by
      have h1 : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
      have h2 : (Real.sin θ) ^ 2 ≤ θ ^ 2 := by
        calc (Real.sin θ) ^ 2 = |Real.sin θ| ^ 2 := (sq_abs _).symm
          _ ≤ |θ| ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact h1)
          _ = θ ^ 2 := sq_abs _
      have hpi_sq : Real.pi ^ 2 < 10 := by
        have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
        have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
        nlinarith
      have hθ_sq : θ ^ 2 ≤ (Real.pi ^ 2 * (b r₀ : ℝ) ^ 2) / (((k + 1 : ℕ) : ℝ) ^ 2) := by
        have hx_sq : x ^ 2 ≤ (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 := by
          calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
            _ ≤ (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith [abs_nonneg x, hx_lt]
        have hθ_eq : θ ^ 2 = (Real.pi ^ 2 * (b r₀ : ℝ) ^ 2) * x ^ 2 := by dsimp [θ]; ring
        rw [hθ_eq]
        calc (Real.pi ^ 2 * (b r₀ : ℝ) ^ 2) * x ^ 2
            ≤ (Real.pi ^ 2 * (b r₀ : ℝ) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hx_sq (by positivity)
          _ = (Real.pi ^ 2 * (b r₀ : ℝ) ^ 2) / (((k + 1 : ℕ) : ℝ) ^ 2) := by ring
      have hstep : (Real.pi ^ 2 * (b r₀ : ℝ) ^ 2) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤
          (10 * (b r₀ : ℝ) ^ 2) / (((k + 1 : ℕ) : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_sq.le (by positivity)) (by positivity)
      exact le_trans h2 (le_trans hθ_sq hstep)
    have hcost_r : 10 * (b r₀ : ℝ) ^ 2 * ((D : ℝ) + (a r₀ : ℝ)) ≤
        (a r₀ : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2) := by exact_mod_cast hcost r₀
    have hfac_ineq : (D : ℝ) * (4 * (Real.sin θ) ^ 2) ≤ (a r₀ : ℝ) * (4 * (1 - (Real.sin θ) ^ 2)) := by
      have hk1_sq : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) ^ 2) := by positivity
      have hdiv : ((D : ℝ) + (a r₀ : ℝ)) * (Real.sin θ) ^ 2 ≤ (a r₀ : ℝ) := by
        have hmul1 := mul_le_mul_of_nonneg_left hsin_sq (by positivity : (0 : ℝ) ≤ (D : ℝ) + (a r₀ : ℝ))
        have hmul2 : ((D : ℝ) + (a r₀ : ℝ)) * (10 * (b r₀ : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤ (a r₀ : ℝ) := by
          rw [mul_div_assoc', div_le_iff₀ hk1_sq]; linarith
        exact le_trans hmul1 hmul2
      linarith
    have hDP_le : (D : ℝ) * P t ≤ (a r₀ : ℝ) * Q r₀ t := by
      dsimp [P, Q]
      have hP_split := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
        (fun r => 2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ))) (Finset.mem_univ r₀)
      have hQ_split := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
        (fun r => if r = r₀ then 2 + 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ))
          else 2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ))) (Finset.mem_univ r₀)
      rw [← hP_split, ← hQ_split, if_pos rfl]
      have hrest_eq : (∏ r ∈ Finset.univ.erase r₀,
          (if r = r₀ then 2 + 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ))
            else 2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ)))) =
          ∏ r ∈ Finset.univ.erase r₀,
            (2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ))) :=
        Finset.prod_congr rfl fun r hr => if_neg (Finset.mem_erase.mp hr).1
      rw [hrest_eq, hminus_eq, hplus_eq]
      have hprod_nn : 0 ≤ ∏ r ∈ Finset.univ.erase r₀,
          (2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ))) :=
        Finset.prod_nonneg fun r _ => hcos_nonneg _
      calc
        (D : ℝ) * (4 * (Real.sin θ) ^ 2 *
            ∏ r ∈ Finset.univ.erase r₀, (2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ))))
          = ((D : ℝ) * (4 * (Real.sin θ) ^ 2)) *
            ∏ r ∈ Finset.univ.erase r₀, (2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ))) := by ring
        _ ≤ ((a r₀ : ℝ) * (4 * (1 - (Real.sin θ) ^ 2))) *
            ∏ r ∈ Finset.univ.erase r₀, (2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hfac_ineq hprod_nn
        _ = (a r₀ : ℝ) * (4 * (1 - (Real.sin θ) ^ 2) *
            ∏ r ∈ Finset.univ.erase r₀, (2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ)))) := by ring
    exact le_trans hDP_le (Finset.single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hQ_nonneg j t))
      (Finset.mem_univ r₀))
  -- Sum over the discrete grid t_j = j / N where N = 2 * sum (b r * z r) + 1.
  let N : ℕ := 2 * (∑ r : Fin m, b r * z r) + 1
  have hN_pos : 0 < N := by omega
  have hgrid_sum : (∑ j : Fin N, ((D : ℝ) * P ((j.val : ℝ) / (N : ℝ)) -
      ∑ r : Fin m, (a r : ℝ) * Q r ((j.val : ℝ) / (N : ℝ)))) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    have hpt := hpointwise ((j.val : ℝ) / (N : ℝ)) (by positivity)
    linarith
  -- Complex expansion of D * P t - sum_r a r * Q r t.
  let M_of : (Fin m → Fin 3) → ℤ := fun ε =>
    ∑ r : Fin m, (((ε r).val : ℤ) - 1) * ((b r * z r : ℕ) : ℤ)
  let W_of : (Fin m → Fin 3) → ℤ := fun ε =>
    (((D - ∑ r : Fin m, a r : ℕ) : ℤ) +
      2 * ((∑ r ∈ Finset.univ.filter (fun r : Fin m => ε r ≠ 1), a r : ℕ) : ℤ)) *
    (-1 : ℤ) ^ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card *
    (2 : ℤ) ^ (m - (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card)
  have hW_eq : ∀ ε : Fin m → Fin 3,
      ((D : ℤ) * (∏ r : Fin m, (if ε r = 1 then (2 : ℤ) else -1)) -
        ∑ j : Fin m, (a j : ℤ) * (∏ r : Fin m,
          (if r = j then (if ε r = 1 then (2 : ℤ) else 1)
            else (if ε r = 1 then (2 : ℤ) else -1)))) = W_of ε := by
    intro ε
    simp_rw [prod_flip_coeff ε]
    have hpull : (∑ j : Fin m, (a j : ℤ) * ((if ε j = 1 then (1 : ℤ) else -1) *
        ∏ r : Fin m, (if ε r = 1 then (2 : ℤ) else -1))) =
        (∑ j : Fin m, (a j : ℤ) * (if ε j = 1 then (1 : ℤ) else -1)) *
        (∏ r : Fin m, (if ε r = 1 then (2 : ℤ) else -1)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, ← sub_mul, prod_minus_coeff ε]
    dsimp [W_of]
    rw [mul_assoc]
    congr 1
    have hsplit_a := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun r => ε r ≠ 1) (fun r => (a r : ℤ))
    have hsplit_signed := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun r => ε r ≠ 1) (fun j => (a j : ℤ) * (if ε j = 1 then (1 : ℤ) else -1))
    have hs1 : (∑ j ∈ Finset.univ.filter (fun r : Fin m => ε r ≠ 1),
        (a j : ℤ) * (if ε j = 1 then (1 : ℤ) else -1)) =
        -(∑ j ∈ Finset.univ.filter (fun r : Fin m => ε r ≠ 1), (a j : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2]; ring
    have hs2 : (∑ j ∈ Finset.univ.filter (fun r : Fin m => ¬ (ε r ≠ 1)),
        (a j : ℤ) * (if ε j = 1 then (1 : ℤ) else -1)) =
        (∑ j ∈ Finset.univ.filter (fun r : Fin m => ¬ (ε r ≠ 1)), (a j : ℤ)) := by
      refine Finset.sum_congr rfl fun j hj => by rw [if_pos (not_not.mp (Finset.mem_filter.mp hj).2), mul_one]
    have hD_sub : ((D - ∑ r : Fin m, a r : ℕ) : ℤ) = (D : ℤ) - ∑ r : Fin m, (a r : ℤ) := by
      rw [Nat.cast_sub haD.le, Nat.cast_sum]
    have hS_cast : ((∑ r ∈ Finset.univ.filter (fun r : Fin m => ε r ≠ 1), a r : ℕ) : ℤ) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin m => ε r ≠ 1), (a r : ℤ) := Nat.cast_sum _ _
    rw [hD_sub, hS_cast, ← hsplit_signed, hs1, hs2, ← hsplit_a]
    ring
  have hexpand : ∀ t : ℝ,
      (((D : ℝ) * P t - ∑ j : Fin m, (a j : ℝ) * Q j t : ℝ) : ℂ) =
      ∑ ε : Fin m → Fin 3, (W_of ε : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (M_of ε : ℂ)) := by
    intro t
    have hP_c : (P t : ℂ) = ∑ ε : Fin m → Fin 3,
        ((∏ r : Fin m, (if ε r = 1 then (2 : ℤ) else -1) : ℤ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (M_of ε : ℂ)) := by
      dsimp [P]
      rw [Complex.ofReal_prod]
      simp_rw [trig_factor_minus]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Finset.prod_mul_distrib, Int.cast_prod, ← Complex.exp_sum]
      congr 2
      dsimp [M_of]
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    have hQ_c : ∀ j : Fin m, (Q j t : ℂ) = ∑ ε : Fin m → Fin 3,
        ((∏ r : Fin m, (if r = j then (if ε r = 1 then (2 : ℤ) else 1)
          else (if ε r = 1 then (2 : ℤ) else -1)) : ℤ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (M_of ε : ℂ)) := by
      intro j
      dsimp [Q]
      rw [Complex.ofReal_prod]
      have hfac : ∀ r : Fin m,
          ((if r = j then 2 + 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ))
            else 2 - 2 * Real.cos (2 * Real.pi * t * ((b r * z r : ℕ) : ℝ)) : ℝ) : ℂ) =
          ∑ e : Fin 3, ((if r = j then (if e = 1 then (2 : ℤ) else 1)
            else (if e = 1 then (2 : ℤ) else -1) : ℤ) : ℂ) *
            Complex.exp (((e.val : ℤ) - 1 : ℂ) * ((2 * Real.pi * t * ((b r * z r : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
        intro r
        by_cases hrj : r = j
        · rw [if_pos hrj, trig_factor_plus]
          refine Finset.sum_congr rfl fun e _ => by rw [if_pos hrj]
        · rw [if_neg hrj, trig_factor_minus]
          refine Finset.sum_congr rfl fun e _ => by rw [if_neg hrj]
      simp_rw [hfac]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Finset.prod_mul_distrib, Int.cast_prod, ← Complex.exp_sum]
      congr 2
      dsimp [M_of]
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, Complex.ofReal_natCast, hP_c, hQ_c, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← sub_mul]
    congr 1
    have hW := congr_arg (Int.cast : ℤ → ℂ) (hW_eq ε)
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast] using hW
  have hM_bound : ∀ ε : Fin m → Fin 3, |M_of ε| < (N : ℤ) := by
    intro ε
    have h1 : |M_of ε| ≤ ∑ r : Fin m, |(((ε r).val : ℤ) - 1) * ((b r * z r : ℕ) : ℤ)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : (∑ r : Fin m, |(((ε r).val : ℤ) - 1) * ((b r * z r : ℕ) : ℤ)|) ≤
        ∑ r : Fin m, ((b r * z r : ℕ) : ℤ) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hbz_nn : (0 : ℤ) ≤ ((b r * z r : ℕ) : ℤ) := Nat.cast_nonneg _
      rw [abs_mul, abs_of_nonneg hbz_nn]
      have hlt : (ε r).val < 3 := (ε r).isLt
      have habs1 : |((ε r).val : ℤ) - 1| ≤ 1 := abs_le.mpr ⟨by omega, by omega⟩
      nlinarith
    have hN_cast : (N : ℤ) = 2 * (∑ r : Fin m, ((b r * z r : ℕ) : ℤ)) + 1 := by
      dsimp [N]; push_cast; rfl
    have hsum_nn : 0 ≤ ∑ r : Fin m, ((b r * z r : ℕ) : ℤ) :=
      Finset.sum_nonneg fun r _ => Nat.cast_nonneg _
    linarith
  have hsum_eval : ((∑ j : Fin N, ((D : ℝ) * P ((j.val : ℝ) / (N : ℝ)) -
      ∑ r : Fin m, (a r : ℝ) * Q r ((j.val : ℝ) / (N : ℝ))) : ℝ) : ℂ) =
      (N : ℂ) * ((∑ ε ∈ (Finset.univ : Finset (Fin m → Fin 3)).filter (fun ε => M_of ε = 0),
        W_of ε : ℤ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ ε : Fin m → Fin 3,
        (∑ j : Fin N, (W_of ε : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * (M_of ε : ℂ))) =
        if M_of ε = 0 then (N : ℂ) * (W_of ε : ℂ) else 0 := by
      intro ε
      rw [← Finset.mul_sum]
      have hcast : ∀ j : Fin N, (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) = ((j.val : ℝ) / (N : ℝ) : ℂ) := by
        intro j; simp
      simp_rw [hcast]
      rw [complex_exp_sum_orthog hN_pos (M_of ε) (hM_bound ε)]
      split_ifs <;> ring
    simp_rw [hinner]
    rw [← Finset.sum_filter, ← Finset.mul_sum, Int.cast_sum]
  have hre := congr_arg Complex.re hsum_eval
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.intCast_re,
    Complex.natCast_im, Complex.intCast_im, mul_zero, sub_zero] at hre
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hprod_le : (N : ℝ) * ((∑ ε ∈ (Finset.univ : Finset (Fin m → Fin 3)).filter (fun ε => M_of ε = 0),
      W_of ε : ℤ) : ℝ) ≤ 0 := by linarith
  have hsum_le_r : ((∑ ε ∈ (Finset.univ : Finset (Fin m → Fin 3)).filter (fun ε => M_of ε = 0),
      W_of ε : ℤ) : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hprod_le hNR
  exact_mod_cast hsum_le_r

-- Monotonicity of (H + 20 * s) * 2^(m - s) for s >= s₀ >= 1.
private lemma weight_pow_mono {m H s₀ s : ℕ} (hs₀ : 1 ≤ s₀) (hs_ge : s₀ ≤ s) (hs_le : s ≤ m) :
    (H + 20 * s) * 2 ^ (m - s) ≤ (H + 20 * s₀) * 2 ^ (m - s₀) := by
  have hstep : ∀ d : ℕ, s₀ + d ≤ m →
      (H + 20 * (s₀ + d)) * 2 ^ (m - (s₀ + d)) ≤ (H + 20 * s₀) * 2 ^ (m - s₀) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hle
      have hpow : 2 ^ (m - (s₀ + d)) = 2 * 2 ^ (m - (s₀ + (d + 1))) := by
        rw [show m - (s₀ + d) = (m - (s₀ + (d + 1))) + 1 by omega, pow_succ']
      have h1 : (H + 20 * (s₀ + (d + 1))) * 2 ^ (m - (s₀ + (d + 1))) ≤
          (H + 20 * (s₀ + d)) * 2 ^ (m - (s₀ + d)) := by
        rw [hpow, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        omega
      exact le_trans h1 (ih (by omega))
  have hdiff : s = s₀ + (s - s₀) := by omega
  rw [hdiff]
  exact hstep (s - s₀) (by omega)

-- Unconditional odd signed-relation count bound at b = 1 for any minimum odd support s₀ >= 1.
private theorem odd_relation_count_bound {m k s₀ : ℕ} (hm : 10 ≤ m) (hmk : m ≤ k - 2) (hk : 12 ≤ k)
    (hs₀ : 1 ≤ s₀) (hs₀m : s₀ ≤ m)
    (z : Fin m → ℕ)
    (hmin_odd : ∀ ε : Fin m → Fin 3,
      (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 →
      (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 1 →
      s₀ ≤ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card)
    (hfail : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    2 ^ s₀ * ((k + 1) ^ 2 - 10 * (m + 1)) ≤
      ((Finset.univ : Finset (Fin m → Fin 3)).filter
        (fun ε => (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 ∧
          (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 1 ∧
          s₀ ≤ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card)).card *
      ((k + 1) ^ 2 - 10 * (m + 1) + 20 * s₀) := by
  let D : ℕ := (k + 1) ^ 2 - 10
  let a : Fin m → ℕ := fun _ => 10
  have ha_sum : ∑ r : Fin m, a r = 10 * m := by
    simp [a, Finset.sum_const]; ring
  have hk_sq : 10 * (m + 1) < (k + 1) ^ 2 := by
    have hm_le : m + 2 ≤ k := by omega
    nlinarith
  have haD : (∑ r : Fin m, a r) < D := by dsimp [D]; omega
  have hcost : ∀ r : Fin m, 10 * (1 : ℕ) ^ 2 * (D + a r) ≤ a r * (k + 1) ^ 2 := by
    intro r; dsimp [D, a]; omega
  have hob := signed_relation_obstruction z (fun _ => 1) a D (fun _ => Nat.one_pos) haD hcost hfail
  let H : ℕ := (k + 1) ^ 2 - 10 * (m + 1)
  have hHD : D - ∑ r : Fin m, a r = H := by dsimp [D, H]; omega
  let Z : Finset (Fin m → Fin 3) := (Finset.univ : Finset (Fin m → Fin 3)).filter
    (fun ε => (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0)
  have hZ_eq : (Finset.univ : Finset (Fin m → Fin 3)).filter
      (fun ε => (∑ r : Fin m, (((ε r).val : ℤ) - 1) * ((1 * z r : ℕ) : ℤ)) = 0) = Z := by
    ext ε; simp [Z]
  rw [hZ_eq] at hob
  let Z_even : Finset (Fin m → Fin 3) := Z.filter (fun ε => (Finset.univ.filter (fun r => ε r ≠ 1)).card % 2 = 0)
  let Z_odd : Finset (Fin m → Fin 3) := Z.filter (fun ε => (Finset.univ.filter (fun r => ε r ≠ 1)).card % 2 = 1)
  let f : (Fin m → Fin 3) → ℤ := fun ε =>
    (((D - ∑ r : Fin m, a r : ℕ) : ℤ) +
      2 * ((∑ r ∈ Finset.univ.filter (fun r : Fin m => ε r ≠ 1), a r : ℕ) : ℤ)) *
    (-1 : ℤ) ^ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card *
    (2 : ℤ) ^ (m - (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card)
  have hsplit := Finset.sum_filter_add_sum_filter_not Z
    (fun ε => (Finset.univ.filter (fun r => ε r ≠ 1)).card % 2 = 0) f
  have hnot_even : Z.filter (fun ε => ¬ ((Finset.univ.filter (fun r => ε r ≠ 1)).card % 2 = 0)) = Z_odd := by
    ext ε; simp only [Z_odd, Finset.mem_filter, and_congr_right_iff]; intro _; omega
  rw [hnot_even] at hsplit
  have h0_mem : (fun _ : Fin m => (1 : Fin 3)) ∈ Z_even := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp
    · simp
  have heven_ge : ((H * 2 ^ m : ℕ) : ℤ) ≤ ∑ ε ∈ Z_even, f ε := by
    have hnn : ∀ ε ∈ Z_even, 0 ≤ f ε := by
      intro ε hε
      have hmod0 : (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 0 :=
        (Finset.mem_filter.mp hε).2
      have hev : Even (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card :=
        Nat.even_iff.mpr hmod0
      dsimp [f]
      rw [hev.neg_one_pow, mul_one]
      positivity
    have hsingle := Finset.single_le_sum hnn h0_mem
    have hf0 : f (fun _ => 1) = ((H * 2 ^ m : ℕ) : ℤ) := by
      dsimp [f]; rw [hHD]; simp
    rwa [hf0] at hsingle
  have hodd_bound : (∑ ε ∈ Z_odd, (- f ε)) ≤
      ((Z_odd.card * ((H + 20 * s₀) * 2 ^ (m - s₀)) : ℕ) : ℤ) := by
    have hterm : ∀ ε ∈ Z_odd, - f ε ≤ (((H + 20 * s₀) * 2 ^ (m - s₀) : ℕ) : ℤ) := by
      intro ε hε
      have hεZ : ε ∈ Z := (Finset.mem_filter.mp hε).1
      have hmod1 : (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 1 :=
        (Finset.mem_filter.mp hε).2
      have hodd : Odd (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card :=
        Nat.odd_iff.mpr hmod1
      let s : ℕ := (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card
      have hs_ge : s₀ ≤ s := hmin_odd ε (Finset.mem_filter.mp hεZ).2 hmod1
      have hs_le : s ≤ m := by
        simpa [s] using (Finset.card_le_univ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)))
      have ha_s : (∑ r ∈ Finset.univ.filter (fun r : Fin m => ε r ≠ 1), a r) = 10 * s := by
        simp [a, s, Finset.sum_const]; ring
      have hnegf : - f ε = (((H + 20 * s) * 2 ^ (m - s) : ℕ) : ℤ) := by
        dsimp [f]; rw [hHD, ha_s, hodd.neg_one_pow]
        push_cast; ring
      rw [hnegf]
      exact_mod_cast weight_pow_mono hs₀ hs_ge hs_le
    calc
      ∑ ε ∈ Z_odd, (- f ε) ≤ ∑ _ε ∈ Z_odd, (((H + 20 * s₀) * 2 ^ (m - s₀) : ℕ) : ℤ) :=
        Finset.sum_le_sum hterm
      _ = ((Z_odd.card * ((H + 20 * s₀) * 2 ^ (m - s₀)) : ℕ) : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; rfl
  have hZ_odd_eq : Z_odd = (Finset.univ : Finset (Fin m → Fin 3)).filter
      (fun ε => (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 ∧
        (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 1 ∧
        s₀ ≤ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card) := by
    ext ε
    simp only [Z_odd, Z, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hzero, hmod1⟩; exact ⟨hzero, hmod1, hmin_odd ε hzero hmod1⟩
    · rintro ⟨hzero, hmod1, _⟩; exact ⟨hzero, hmod1⟩
  have hneg_sum : ∑ ε ∈ Z_odd, (- f ε) = -(∑ ε ∈ Z_odd, f ε) := by rw [Finset.sum_neg_distrib]
  have hineq_z : ((H * 2 ^ m : ℕ) : ℤ) ≤ ((Z_odd.card * ((H + 20 * s₀) * 2 ^ (m - s₀)) : ℕ) : ℤ) := by
    change ∑ ε ∈ Z, f ε ≤ 0 at hob
    linarith
  have hineq_nat : H * 2 ^ m ≤ Z_odd.card * ((H + 20 * s₀) * 2 ^ (m - s₀)) := by
    exact_mod_cast hineq_z
  have hpow_split : 2 ^ m = 2 ^ s₀ * 2 ^ (m - s₀) := by
    rw [← pow_add, Nat.add_sub_of_le hs₀m]
  rw [hpow_split] at hineq_nat
  have hcancel : (2 ^ s₀ * H) * 2 ^ (m - s₀) ≤ (Z_odd.card * (H + 20 * s₀)) * 2 ^ (m - s₀) := by
    calc (2 ^ s₀ * H) * 2 ^ (m - s₀) = H * (2 ^ s₀ * 2 ^ (m - s₀)) := by ring
      _ ≤ Z_odd.card * ((H + 20 * s₀) * 2 ^ (m - s₀)) := hineq_nat
      _ = (Z_odd.card * (H + 20 * s₀)) * 2 ^ (m - s₀) := by ring
  rw [← hZ_odd_eq]
  exact Nat.le_of_mul_le_mul_right hcancel (pow_pos (by decide : 0 < 2) (m - s₀))

-- If z is positive and strictly increasing, no signed zero relation has support size 1.
private lemma odd_relation_ge_three {m : ℕ} (z : Fin m → ℕ) (hz : ∀ r : Fin m, 0 < z r)
    (ε : Fin m → Fin 3)
    (hzero : (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0)
    (hodd : (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 1) :
    3 ≤ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card := by
  let S : Finset (Fin m) := Finset.univ.filter (fun r => ε r ≠ 1)
  change S.card % 2 = 1 at hodd
  change 3 ≤ S.card
  by_contra hlt
  have hcard1 : S.card = 1 := by omega
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hcard1
  have hsum_S : (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (z r : ℤ)) =
      (((ε r₀).val : ℤ) - 1) * (z r₀ : ℤ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun r => ε r ≠ 1) (fun r => (((ε r).val : ℤ) - 1) * (z r : ℤ))
    have hrest : (∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ (ε r ≠ 1)),
        (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have h1 : ε r = 1 := not_not.mp (Finset.mem_filter.mp hr).2
      rw [h1]; simp
    rw [← hsplit, hrest, add_zero]
    change (∑ r ∈ S, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = _
    rw [hr₀, Finset.sum_singleton]
  rw [hsum_S] at hzero
  have hr₀_mem : r₀ ∈ S := by rw [hr₀]; exact Finset.mem_singleton_self r₀
  have hne1 : ε r₀ ≠ 1 := (Finset.mem_filter.mp hr₀_mem).2
  have hval_ne : (ε r₀).val ≠ 1 := fun hv => hne1 (Fin.ext hv)
  have hcoef_ne : (((ε r₀).val : ℤ) - 1) ≠ 0 := by omega
  have hz_ne : (z r₀ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (hz r₀).ne'
  exact mul_ne_zero hcoef_ne hz_ne hzero

-- If z has no 3-term additive relation z i + z j = z l, every odd signed zero relation has support >= 5.
private lemma odd_relation_ge_five_of_no_three_term {m : ℕ} (z : Fin m → ℕ)
    (hz : ∀ r : Fin m, 0 < z r) (hz_mono : StrictMono z)
    (hno3 : ∀ i j l : Fin m, i < j → j < l → z i + z j ≠ z l)
    (ε : Fin m → Fin 3)
    (hzero : (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0)
    (hodd : (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 1) :
    5 ≤ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card := by
  let S : Finset (Fin m) := Finset.univ.filter (fun r => ε r ≠ 1)
  have hge3 : 3 ≤ S.card := odd_relation_ge_three z hz ε hzero hodd
  change S.card % 2 = 1 at hodd
  change 5 ≤ S.card
  by_contra hlt
  have hcard3 : S.card = 3 := by omega
  let emb := S.orderEmbOfFin hcard3
  let i : Fin m := emb 0
  let j : Fin m := emb 1
  let l : Fin m := emb 2
  have hij : i < j := emb.strictMono (by decide)
  have hjl : j < l := emb.strictMono (by decide)
  have hil : i < l := lt_trans hij hjl
  have hS_eq : S = {i, j, l} := by
    have hrange := S.range_orderEmbOfFin hcard3
    ext r
    constructor
    · intro hr
      have : r ∈ Set.range emb := by rw [hrange]; exact hr
      obtain ⟨a, rfl⟩ := this
      fin_cases a <;> simp [i, j, l]
    · intro hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact S.orderEmbOfFin_mem hcard3 0
      · exact S.orderEmbOfFin_mem hcard3 1
      · exact S.orderEmbOfFin_mem hcard3 2
  have hsum_S : (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (z r : ℤ)) =
      (((ε i).val : ℤ) - 1) * (z i : ℤ) + (((ε j).val : ℤ) - 1) * (z j : ℤ) +
      (((ε l).val : ℤ) - 1) * (z l : ℤ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun r => ε r ≠ 1) (fun r => (((ε r).val : ℤ) - 1) * (z r : ℤ))
    have hrest : (∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ (ε r ≠ 1)),
        (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [not_not.mp (Finset.mem_filter.mp hr).2]; simp
    rw [← hsplit, hrest, add_zero]
    change (∑ r ∈ S, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = _
    rw [hS_eq, Finset.sum_insert (by simp [ne_of_lt hij, ne_of_lt hil]),
      Finset.sum_insert (by simp [ne_of_lt hjl]), Finset.sum_singleton]
    ring
  rw [hsum_S] at hzero
  have hpm : ∀ r ∈ S, ((ε r).val : ℤ) - 1 = -1 ∨ ((ε r).val : ℤ) - 1 = 1 := by
    intro r hr
    have hne1 : ε r ≠ 1 := (Finset.mem_filter.mp hr).2
    have hv_ne : (ε r).val ≠ 1 := fun hv => hne1 (Fin.ext hv)
    have hv_lt : (ε r).val < 3 := (ε r).isLt
    omega
  have hi_pm := hpm i (S.orderEmbOfFin_mem hcard3 0)
  have hj_pm := hpm j (S.orderEmbOfFin_mem hcard3 1)
  have hl_pm := hpm l (S.orderEmbOfFin_mem hcard3 2)
  have hzi : 0 < z i := hz i
  have hzij : z i < z j := hz_mono hij
  have hzjl : z j < z l := hz_mono hjl
  have heq_sum : z i + z j = z l := by
    rcases hi_pm with hi | hi <;> rcases hj_pm with hj | hj <;> rcases hl_pm with hl | hl <;>
      rw [hi, hj, hl] at hzero <;> omega
  exact hno3 i j l hij hjl heq_sum

-- Single-doubled multiplier odd-relation obstruction for all k >= 12, 10 <= m <= k - 2.
private theorem single_doubled_odd_relation {m k : ℕ} (hm : 10 ≤ m) (hmk : m ≤ k - 2) (hk : 12 ≤ k)
    (z : Fin m → ℕ) (r₀ : Fin m)
    (hfail : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    ∃ ε : Fin m → Fin 3,
      (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (((if r = r₀ then 2 else 1) * z r : ℕ) : ℤ)) = 0 ∧
      (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 1 := by
  let p : ℕ := k + 1
  have hp13 : 13 ≤ p := by omega
  let b : Fin m → ℕ := fun r => if r = r₀ then 2 else 1
  let D : ℕ := (p ^ 2 - 10) * (p ^ 2 - 40)
  let a : Fin m → ℕ := fun r => if r = r₀ then 40 * (p ^ 2 - 10) else 10 * (p ^ 2 - 40)
  have hb_pos : ∀ r : Fin m, 0 < b r := fun r => by dsimp [b]; split_ifs <;> decide
  have ha_sum : ∑ r : Fin m, a r = 40 * (p ^ 2 - 10) + (m - 1) * (10 * (p ^ 2 - 40)) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) a (Finset.mem_univ r₀)
    rw [← hsplit]
    have hr0 : a r₀ = 40 * (p ^ 2 - 10) := if_pos rfl
    have hrest : ∑ r ∈ Finset.univ.erase r₀, a r = (m - 1) * (10 * (p ^ 2 - 40)) := by
      calc
        ∑ r ∈ Finset.univ.erase r₀, a r = ∑ _r ∈ Finset.univ.erase r₀, (10 * (p ^ 2 - 40)) :=
          Finset.sum_congr rfl fun r hr => if_neg (Finset.mem_erase.mp hr).1
        _ = (Finset.univ.erase r₀).card * (10 * (p ^ 2 - 40)) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (m - 1) * (10 * (p ^ 2 - 40)) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin]
    rw [hr0, hrest]
  have haD : (∑ r : Fin m, a r) < D := by
    rw [ha_sum]
    dsimp [D]
    have h10 : 10 ≤ p ^ 2 := by nlinarith
    have h40 : 40 ≤ p ^ 2 := by nlinarith
    have hm1 : m - 1 ≤ p - 4 := by omega
    have hstep : 40 * (p ^ 2 - 10) + (m - 1) * (10 * (p ^ 2 - 40)) ≤
        40 * (p ^ 2 - 10) + (p - 4) * (10 * (p ^ 2 - 40)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hm1) _
    have hstrict : 40 * (p ^ 2 - 10) + (p - 4) * (10 * (p ^ 2 - 40)) <
        (p ^ 2 - 10) * (p ^ 2 - 40) := by
      have h4 : 4 ≤ p := by omega
      zify [h10, h40, h4]
      have hp13z : (13 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp13
      have hp2 : (169 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
      have h11 : (0 : ℤ) ≤ ((p : ℤ) ^ 2 - 11) * (p : ℤ) := by nlinarith
      have hcub : (0 : ℤ) ≤ (p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 - 11 * (p : ℤ) + 257 := by nlinarith
      have hfac_nn : (0 : ℤ) ≤ ((p : ℤ) - 13) * ((p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 - 11 * (p : ℤ) + 257) :=
        mul_nonneg (by linarith) hcub
      have hdiff : ((p : ℤ) ^ 2 - 10) * ((p : ℤ) ^ 2 - 40) -
          (40 * ((p : ℤ) ^ 2 - 10) + ((p : ℤ) - 4) * (10 * ((p : ℤ) ^ 2 - 40))) =
          ((p : ℤ) - 13) * ((p : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 - 11 * (p : ℤ) + 257) + 2541 := by ring
      linarith
    exact lt_of_le_of_lt hstep hstrict
  have hcost : ∀ r : Fin m, 10 * (b r) ^ 2 * (D + a r) ≤ a r * (k + 1) ^ 2 := by
    intro r
    have h10 : 10 ≤ p ^ 2 := by nlinarith
    have h40 : 40 ≤ p ^ 2 := by nlinarith
    change 10 * (b r) ^ 2 * (D + a r) ≤ a r * p ^ 2
    by_cases hr : r = r₀
    · simp only [b, a, D, if_pos hr]
      have hadd : (p ^ 2 - 10) * (p ^ 2 - 40) + 40 * (p ^ 2 - 10) = (p ^ 2 - 10) * p ^ 2 := by
        zify [h10, h40]; ring
      rw [hadd]; norm_num; ring_nf; exact le_rfl
    · simp only [b, a, D, if_neg hr]
      have hadd : (p ^ 2 - 10) * (p ^ 2 - 40) + 10 * (p ^ 2 - 40) = p ^ 2 * (p ^ 2 - 40) := by
        zify [h10, h40]; ring
      rw [hadd]; norm_num; ring_nf; exact le_rfl
  have hob := signed_relation_obstruction z b a D hb_pos haD hcost hfail
  by_contra hno_odd
  push Not at hno_odd
  let Z := (Finset.univ : Finset (Fin m → Fin 3)).filter
    (fun ε => (∑ r : Fin m, (((ε r).val : ℤ) - 1) * ((b r * z r : ℕ) : ℤ)) = 0)
  let f : (Fin m → Fin 3) → ℤ := fun ε =>
    (((D - ∑ r : Fin m, a r : ℕ) : ℤ) +
      2 * ((∑ r ∈ Finset.univ.filter (fun r : Fin m => ε r ≠ 1), a r : ℕ) : ℤ)) *
    (-1 : ℤ) ^ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card *
    (2 : ℤ) ^ (m - (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card)
  have hall_nn : ∀ ε ∈ Z, 0 ≤ f ε := by
    intro ε hε
    have hzero := (Finset.mem_filter.mp hε).2
    have hne1 : (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 ≠ 1 := hno_odd ε hzero
    have hev : Even (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card :=
      Nat.even_iff.mpr (by omega)
    dsimp [f]
    rw [hev.neg_one_pow, mul_one]
    positivity
  have h0_mem : (fun _ : Fin m => (1 : Fin 3)) ∈ Z := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp
  have hpos0 : 0 < f (fun _ => 1) := by
    dsimp [f]
    have hDpos : (0 : ℤ) < ((D - ∑ r : Fin m, a r : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < D - ∑ r : Fin m, a r)
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
    simp only [not_true_eq_false, Finset.filter_false, Finset.sum_empty, Nat.cast_zero,
      mul_zero, add_zero, Finset.card_empty, pow_zero, mul_one, Nat.sub_zero]
    exact mul_pos hDpos h2pos
  have hsum_pos : 0 < ∑ ε ∈ Z, f ε := lt_of_lt_of_le hpos0 (Finset.single_le_sum hall_nn h0_mem)
  change ∑ ε ∈ Z, f ε ≤ 0 at hob
  linarith

end

end ReductionProofs

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 k m hk12 hp_k1 hm10 hm_hi z hz_pos hz_mono hz_gcd
    hz_sdiv hUz_ge hVz_ge1 hVz_le hz_c1 _ _ hz_thin hz_sum
  have hk_even : 2 * (k / 2) = k := by
    have hnot2 : ¬ (2 ∣ k + 1) := by
      intro hd2; rcases hp_k1.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
    omega
  have hm_ge_half : k / 2 + 2 ≤ m := by
    have hUV : (Finset.univ.filter (fun r : Fin m => (k + 1) ∣ z r)).card +
        (Finset.univ.filter (fun r : Fin m => ¬ ((k + 1) ∣ z r))).card = m := by
      simpa using
        Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m)) (fun r => (k + 1) ∣ z r) (fun _ => (1 : ℕ))
    omega
  -- By contradiction on the goal, all unconditional sieves and obstructions hold simultaneously.
  by_contra hfail
  -- 1. Multi-harmonic prime unit-seed sieve (all harmonics B >= 1).
  have h_mprime : ∀ q : ℕ, Nat.Prime q → k + 1 < q → 2 * m * ((q - 1) / (k + 1)) < q - 1 →
      ∃ r : Fin m, q ∣ z r := by
    intro q hq hq_gt hcnt
    by_contra hno
    push Not at hno
    exact hfail (multi_harmonic_prime_sieve (by omega) hq hq_gt hcnt z hno)
  -- 2. Sharp exact-spacing real-time multi-harmonic q-adic concentration.
  have h_mpadic : ∀ q : ℕ, Nat.Prime q → k + 1 < q → (∃ r : Fin m, q ∣ z r) →
      (∃ a : ℕ, 1 ≤ a ∧ (∀ r : Fin m, ¬ (q ^ (a + 1) ∣ z r)) ∧
        q - 1 ≤ 2 * ((q - 1) / (k + 1)) * (Finset.univ.filter fun r : Fin m => q ^ a ∣ z r).card) ∨
      (∃ a : ℕ, (∃ r_hi : Fin m, q ^ (a + 1) ∣ z r_hi) ∧
        q ≤ ((2 * q - 1) / (k + 1) + 1) * (Finset.univ.filter
          fun r : Fin m => q ^ a ∣ z r ∧ ¬ (q ^ (a + 1) ∣ z r)).card) := by
    intro q hq hq_gt hdvd_q
    by_contra hno
    exact hfail (multi_harmonic_padic_sieve (by omega) (by omega) hq hq_gt z hz_pos hdvd_q hno)
  -- 3. Band exclusion (k * z 0 < z (m - 1)).
  have h_band_0m : k * z ⟨0, by omega⟩ < z ⟨m - 1, by omega⟩ := by
    by_contra hle
    push Not at hle
    have hsol := band_solution_subset (Finset.univ : Finset (Fin m)) k (z ⟨0, by omega⟩)
      (z ⟨m - 1, by omega⟩) (hz_pos _) hle z (fun r _ =>
        ⟨hz_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)),
         hz_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩)
    obtain ⟨t, ht0, ht⟩ := hsol
    exact hfail ⟨t, ht0, fun r => ht r (Finset.mem_univ r)⟩
  -- 4. Nested-interval non-lacunarity on z.
  have h_nonlac : ∃ i j : Fin m, i.val + 1 = j.val ∧ j.val + 1 < m ∧ (k - 1) * z j < 2 * k * z i := by
    by_contra hno
    push Not at hno
    exact hfail (lrc_lacunary_gen m k (by omega) (by omega) z hz_pos hz_mono hno)
  -- 5. Composite GCD-weighted modular lifting obstruction (coupled with Wills 1/(2r) and band-lift).
  have h_comp : ∀ q : ℕ, 2 ≤ q →
      (∀ r : Fin m, ¬ (q ∣ z r) → 2 * q ≤ (k + 1) * Nat.gcd q (z r)) →
      (∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ (q ∣ z r)), Nat.gcd q (z r)) < q →
      k / 2 < (Finset.univ.filter (fun r : Fin m => q ∣ z r)).card ∧
      ∀ L M : ℕ, 0 < L → (∀ r : Fin m, q ∣ z r → L ≤ z r ∧ z r ≤ M) → k * L < M := by
    intro q hq2 hsp hbud
    constructor
    · by_contra hle
      push Not at hle
      let Vq := Finset.univ.filter (fun r : Fin m => q ∣ z r)
      have h2Vq : 2 * Vq.card ≤ k + 1 := by dsimp [Vq]; omega
      obtain ⟨t₀, ht₀, ht₀_good⟩ := lrc_half_separation Vq (k + 1) (by omega) h2Vq z (fun r _ => hz_pos r)
      exact hfail (gcd_weighted_modular_lift (by omega) hq2 z t₀ ht₀ hsp hbud
        (fun r hr => ht₀_good r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)))
    · intro L M hL hband
      by_contra hle
      push Not at hle
      let Vq := Finset.univ.filter (fun r : Fin m => q ∣ z r)
      obtain ⟨t₀, ht₀, ht₀_good⟩ := band_solution_subset Vq k L M hL hle z
        (fun r hr => hband r (Finset.mem_filter.mp hr).2)
      exact hfail (gcd_weighted_modular_lift (by omega) hq2 z t₀ ht₀ hsp hbud
        (fun r hr => ht₀_good r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)))
  -- 6. Quantitative trigonometric signed-relation obstructions.
  have h_odd_cnt : 8 * ((k + 1) ^ 2 - 10 * (m + 1)) ≤
      (univ.filter fun ε : Fin m → Fin 3 =>
        (∑ r, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 ∧
        (univ.filter fun r => ε r ≠ 1).card % 2 = 1).card *
      ((k + 1) ^ 2 - 10 * (m + 1) + 60) := by
    have hraw := odd_relation_count_bound (s₀ := 3) hm10 hm_hi hk12 (by decide) (by omega) z
      (fun ε h0 hodd => odd_relation_ge_three z hz_pos ε h0 hodd) hfail
    have hfilt_eq : ((Finset.univ : Finset (Fin m → Fin 3)).filter
        (fun ε => (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 ∧
          (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 1 ∧
          3 ≤ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card)) =
        ((Finset.univ : Finset (Fin m → Fin 3)).filter
          (fun ε => (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 ∧
            (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 1)) := by
      ext ε; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h0, h1, _⟩; exact ⟨h0, h1⟩
      · rintro ⟨h0, h1⟩; exact ⟨h0, h1, odd_relation_ge_three z hz_pos ε h0 h1⟩
    rw [hfilt_eq] at hraw
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide, show 20 * 3 = 60 by decide] using hraw
  have h_double : ∀ r₀ : Fin m, ∃ ε : Fin m → Fin 3,
      (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (((if r = r₀ then 2 else 1) * z r : ℕ) : ℤ)) = 0 ∧
      (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 1 :=
    fun r₀ => single_doubled_odd_relation hm10 hm_hi hk12 z r₀ hfail
  -- Dispatch between m = 10 (H2, using H1 bootstrap) and 11 <= m (H3 / H4 by 3-term sum dichotomy).
  rcases eq_or_lt_of_le hm10 with hm_eq10 | hm_gt10
  · subst hm_eq10
    have hk_12_or_16 : k = 12 ∨ k = 16 := by
      have hk_le16 : k ≤ 16 := by omega
      have hcases : k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hp_k1 (by decide)
      · exact absurd hp_k1 (by decide)
      · exact absurd hp_k1 (by decide)
      · exact Or.inr rfl
    have h_le9 : ∀ (r : ℕ), 1 ≤ r → r ≤ 9 → ∀ (u : Fin r → ℕ),
        (∀ i : Fin r, 0 < u i) → StrictMono u →
        ∃ t : ℝ, t ≥ 0 ∧
          ∀ i : Fin r, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ) :=
      lrc_weak_le_nine h1
    have h_erase10 : ∀ r₀ : Fin 10, (Finset.univ.erase r₀).gcd z = 1 := by
      intro r₀
      by_contra hne1
      exact hfail (lrc_nat_one_exception_sieve_gen 10 11 (k + 1) (by decide) (by decide)
        (by omega) (by omega) z hz_pos hz_mono hz_gcd r₀ hne1 (h_le9 9 (by decide) le_rfl))
    have h_mss10 : (∑ S ∈ (Finset.univ : Finset (Fin 10)).powerset.erase ∅, S.gcd z) ≤
        (if k = 12 then 36 else 16) ^ 9 := by
      by_contra hgt
      push Not at hgt
      rcases hk_12_or_16 with rfl | rfl
      · simp only [↓reduceIte] at hgt
        exact hfail (mss_gcd_sum_reduction_gen 10 11 13 36 (by decide) (by decide)
          (by norm_num) z hz_pos hz_mono hz_gcd hgt (fun r hr1 hrlt => h_le9 r hr1 (by omega)))
      · simp only [show (16 : ℕ) ≠ 12 by decide, ↓reduceIte] at hgt
        exact hfail (mss_gcd_sum_reduction_gen 10 11 17 16 (by decide) (by decide)
          (by norm_num) z hz_pos hz_mono hz_gcd hgt (fun r hr1 hrlt => h_le9 r hr1 (by omega)))
    have h_odd10 : 8 * ((k + 1) ^ 2 - 110) ≤
        (univ.filter fun ε : Fin 10 → Fin 3 =>
          (∑ r, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 ∧
          (univ.filter fun r => ε r ≠ 1).card % 2 = 1).card *
        ((k + 1) ^ 2 - 50) := by
      have hk_sq : 110 ≤ (k + 1) ^ 2 := by nlinarith
      have h1 : (k + 1) ^ 2 - 110 = (k + 1) ^ 2 - 10 * (10 + 1) := by omega
      have h2 : (k + 1) ^ 2 - 50 = (k + 1) ^ 2 - 10 * (10 + 1) + 60 := by omega
      rw [h1, h2]
      exact h_odd_cnt
    exact hfail (h2 k hk_12_or_16 z hz_pos hz_mono hz_gcd h_erase10 hz_sdiv hUz_ge hVz_ge1 hVz_le
      hz_c1 h_mprime h_mpadic hz_thin h_band_0m h_nonlac h_comp h_odd10 h_double h_mss10)
  · have hm11 : 11 ≤ m := hm_gt10
    have hk16 : 16 ≤ k := by
      have hk13 : 13 ≤ k := by omega
      by_contra hlt16
      have hcases : k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hcases with rfl | rfl | rfl <;> exact absurd hp_k1 (by decide)
    have h_band_ex : ∃ i j : Fin m, k * z i < z j := ⟨⟨0, by omega⟩, ⟨m - 1, by omega⟩, h_band_0m⟩
    by_cases h3term : ∃ i j l : Fin m, i < j ∧ j < l ∧ z i + z j = z l
    · exact hfail (h3 k m hk16 hp_k1 hm11 hm_hi z hz_pos hz_mono hz_gcd hz_sdiv hUz_ge hVz_ge1 hVz_le
        hz_c1 h_mprime h_mpadic hz_thin h_band_ex h_nonlac h_comp h_odd_cnt h_double h3term hz_sum)
    · push Not at h3term
      have h_odd5 : 32 * ((k + 1) ^ 2 - 10 * (m + 1)) ≤
          ((Finset.univ : Finset (Fin m → Fin 3)).filter
            (fun ε => (∑ r : Fin m, (((ε r).val : ℤ) - 1) * (z r : ℤ)) = 0 ∧
              (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card % 2 = 1 ∧
              5 ≤ (Finset.univ.filter (fun r : Fin m => ε r ≠ 1)).card)).card *
          ((k + 1) ^ 2 - 10 * (m + 1) + 100) := by
        have hraw := odd_relation_count_bound (s₀ := 5) hm10 hm_hi hk12 (by decide) (by omega) z
          (fun ε h0 hodd => odd_relation_ge_five_of_no_three_term z hz_pos hz_mono h3term ε h0 hodd) hfail
        simpa only [show (2 : ℕ) ^ 5 = 32 by decide, show 20 * 5 = 100 by decide] using hraw
      exact hfail (h4 k m hk16 hp_k1 hm11 hm_hi z hz_pos hz_mono hz_gcd hz_sdiv hUz_ge hVz_ge1 hVz_le
        hz_c1 h_mprime h_mpadic hz_thin h_band_ex h_nonlac h_comp h_odd5 h_double h3term hz_sum)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H3_R1
