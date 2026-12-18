import FormalConjectures.ErdosProblems.«770»
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Reduction of Erdős Problem 770 (three): the bad primes split by the residue class of a
  common prime divisor modulo `24`

Reduction `Erdos770.erdos_770.variants.three.R3`.

Target: `{n : ℕ | Erdos770.h n = 3}.Infinite` — the "probably true" half of
erdosproblems.com/770 (question 3).  With Erdős's notation `h n = 3` holds exactly when
`Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1` (`h_eq_three_of_gcd_eq_one`), so the target asks for
infinitely many `n` with `2 ^ n - 1` and `3 ^ n - 1` coprime (Ailon–Rudnick for `(2, 3)`, open).

## The hypotheses

`H1` and `H2` split the set of *bad* primes (those `p` for which some prime divides both
`2 ^ p - 1` and `3 ^ p - 1`) according to the residue class modulo `24` of a common prime divisor
`q`: class `1` in `H1`, class `23` in `H2`.  `common_divisor_mod24` proves that these two classes
are the ONLY possibilities, so the split is exhaustive; the two legs are *disjoint* counting
statements and NEITHER implies the other (nor the target): each says that at most a third of the
odd primes `≤ X` acquire a common divisor of one of the two classes, for eventually all / for
arbitrarily large `X`.  Both are heuristically true with plenty of room: only about 8% of odd
primes `p ≤ 20000` have any common divisor at all (exact computation, earlier notes on this
problem), and their witnesses fall in the two classes in roughly equal numbers.

## What is proved here, unconditionally

* `not_dvd_three_pow_of_mod24` (the engine): for an odd prime `p`, a prime `q ≡ 7` or `17 (mod 24)`
  never divides `3 ^ p - 1`.  These are exactly the classes modulo `24` in which `2` is a square and
  `3` a non-square, and `q ∣ 2 ^ p - 1` forces `2` to be a square modulo `q`; hence `3` has even
  order modulo `q`, which cannot divide the odd prime `p`.
* `common_divisor_mod24`: hence every common prime divisor of `2 ^ p - 1` and `3 ^ p - 1` is
  `≡ 1` or `23 (mod 24)` — this is the exhaustiveness of the `H1`/`H2` split.
* `h_eq_three_of_all_factors` (prime-exponent gcd criterion): if no prime factor of `2 ^ p - 1`
  divides `3 ^ p - 1` then `h p = 3`.
* `mersenne_prime_h_three`: a real proved case — if `p ≥ 3` is prime and `2 ^ p - 1` is prime, then
  `h p = 3` (this recovers the key lemma of the Mersenne route without its hypothesis).
* `h_ne_three_of_four_dvd`: every `n` divisible by `4` is bad (`5 ∣ Nat.gcd (2^n-1) (3^n-1)`),
  since `5` has order `4` for both `2` and `3`; so the good set misses all multiples of `4`.
## Relation to the merged reduction `R1`

The faithfulness lemma `h_eq_three_of_gcd_eq_one`, the helper `gcd_Icc_two_three` and the counting
skeleton of `main` are adapted from the merged reduction
`Erdos770.erdos_770.variants.three.R1` (PR #3409; credit to its authors).  The `mod 24`
classification of common prime divisors itself is already proved there as
`common_prime_properties` (`q ≠ 2`, `q ≠ 3`, `2 * p ∣ q - 1` and `q % 24 = 1 ∨ q % 24 = 23`);
`common_divisor_mod24` below is an independent proof of the classification obtained from the new
engine `not_dvd_three_pow_of_mod24`, which separates the two classes by the quadratic character of
`3` modulo `q`: the classes `7, 17 (mod 24)` are impossible because `3` is then a non-residue while
`3 ^ p = 1` forces a residue, leaving exactly `1` and `23`.  The new content of this file is that
engine, the resulting classwise split `H1`/`H2` of the bad primes by the class of a witness, and
the unconditional lemma `mersenne_prime_h_three`.

`H1` and `H2` are separate hypotheses: `H1` is an eventually-true bound on the count of odd primes
with a common divisor in the class `1 (mod 24)`, `H2` a cofinally-true bound on the count of those
with a common divisor in the class `23 (mod 24)`; they bound different witness sets and do not
mention the target.  `common_divisor_mod24` shows that together they count every odd prime `p ≤ X`
beyond the finitely many good ones, which is what `main` uses.  This reduction does NOT close the
parent problem: Ailon–Rudnick for `(2, 3)` remains open, and `H1`, `H2` are both unproven.
-/

namespace OMA.R_Erdos770_erdos_770_variants_three_R3

open Erdos770

/-- Small half of the dichotomy: eventually, at most a third of the odd primes `p ≤ X` have a
common prime divisor `q ≡ 1 (mod 24)` of `2 ^ p - 1` and `3 ^ p - 1`. -/
def H1 : Prop := ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    3 * {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X ∧
      ∃ q : ℕ, q.Prime ∧ q % 24 = 1 ∧ q ∣ 2 ^ p - 1 ∧ q ∣ 3 ^ p - 1}.ncard
    ≤ {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X}.ncard

/-- Large half of the dichotomy: for arbitrarily large `X`, at most a third of the odd primes
`p ≤ X` have a common prime divisor `q ≡ 23 (mod 24)` of `2 ^ p - 1` and `3 ^ p - 1`. -/
def H2 : Prop := ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    3 * {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X ∧
      ∃ q : ℕ, q.Prime ∧ q % 24 = 23 ∧ q ∣ 2 ^ p - 1 ∧ q ∣ 3 ^ p - 1}.ncard
    ≤ {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X}.ncard

/- ### Faithfulness and the gcd criterion (adapted from the merged reduction `R1`) -/

lemma gcd_Icc_two_three (n : ℕ) :
    ((Finset.Icc 2 3).image fun i => (i ^ n - 1)).gcd id = Nat.gcd (2 ^ n - 1) (3 ^ n - 1) := by
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc, Finset.image_insert, Finset.image_singleton, Finset.gcd_insert, Finset.gcd_singleton]
  simp only [id, normalize_eq]
  rfl

lemma h_eq_three_of_gcd_eq_one {n : ℕ} (hg : Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1) :
    h n = 3 := by
  unfold h
  apply le_antisymm
  · refine sInf_le ⟨by norm_num, ?_⟩
    simpa [gcd_Icc_two_three] using hg
  · refine le_sInf ?_
    rintro m ⟨hm, -⟩
    induction m using ENat.recTopCoe with
    | top => exact le_top
    | coe m =>
      have hm' : 2 < m := by exact_mod_cast hm
      exact_mod_cast (by omega : 3 ≤ m)

lemma dvd_pow_sub_one_iff {q a n : ℕ} (ha : 1 ≤ a) :
    q ∣ a ^ n - 1 ↔ (a : ZMod q) ^ n = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow n _ ha)]
  push_cast
  exact sub_eq_zero

/-- If no prime dividing `a` divides `b`, then `Nat.gcd a b = 1`. -/
theorem gcd_eq_one_of_forall_prime_not_dvd {a b : ℕ} (ha : 1 ≤ a)
    (h : ∀ q : ℕ, q.Prime → q ∣ a → ¬ q ∣ b) : Nat.gcd a b = 1 := by
  by_contra hg
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hg
  exact h q hq (dvd_trans hqdvd (Nat.gcd_dvd_left a b))
    (dvd_trans hqdvd (Nat.gcd_dvd_right a b))

/- ### The engine: `q ≡ 7, 17 (mod 24)` cannot divide `3 ^ p - 1` -/

/-- For an odd prime `p`, a prime `q ≡ 7` or `17 (mod 24)` never divides `3 ^ p - 1`: such a `q`
makes `3` a quadratic non-residue, while `3 ^ p = 1` with `p` odd makes `3` a square. -/
theorem not_dvd_three_pow_of_mod24 {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime)
    (h24 : q % 24 = 7 ∨ q % 24 = 17) : ¬ q ∣ 3 ^ p - 1 := by
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  letI : Fact q.Prime := ⟨hq⟩
  intro hdvd
  have hpodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have h3z : (3 : ZMod q) ^ p = 1 := (dvd_pow_sub_one_iff (by norm_num)).1 hdvd
  have hsq : IsSquare (3 : ZMod q) := by
    refine ⟨(3 : ZMod q) ^ ((p + 1) / 2), ?_⟩
    rw [← sq, ← pow_mul]
    have hmul : (p + 1) / 2 * 2 = p + 1 := by omega
    rw [hmul, pow_succ, h3z, one_mul]
  have h3ne : ((3 : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have h1 := Nat.le_of_dvd (by norm_num) h
    have h2 := hq.two_le
    omega
  have hleg : legendreSym q ((3 : ℕ) : ℤ) = 1 := (legendreSym.eq_one_iff' q (a := 3) h3ne).mpr hsq
  have hqr := legendreSym.quadratic_reciprocity (p := 3) (q := q) (by norm_num) hq2 (by omega)
  rcases h24 with h7 | h17
  · -- `q ≡ 7 (mod 24)`: `q ≡ 1 (mod 3)` and `q / 2` is odd
    obtain ⟨m, hm⟩ : ∃ m, q = 24 * m + 7 := ⟨q / 24, by omega⟩
    have hleg3 : legendreSym 3 (q : ℤ) = 1 := by
      have hq1 : (q : ZMod 3) = 1 := by
        have hh := (ZMod.natCast_eq_natCast_iff' q 1 3).mpr (by omega)
        simpa using hh
      have hne : ((q : ℤ) : ZMod 3) ≠ 0 := by
        push_cast
        rw [hq1]
        norm_num
      rw [legendreSym.eq_one_iff (p := 3) hne]
      have hq1' : ((q : ℤ) : ZMod 3) = 1 := by push_cast; exact hq1
      rw [hq1']
      exact ⟨1, by norm_num⟩
    have hodd : Odd (q / 2) := ⟨6 * m + 1, by omega⟩
    have hsign : (-1 : ℤ) ^ (3 / 2 * (q / 2)) = -1 := by
      rw [show 3 / 2 = 1 by norm_num, one_mul]
      exact hodd.neg_one_pow
    rw [hleg3, mul_one, hsign] at hqr
    rw [hleg] at hqr
    norm_num at hqr
  · -- `q ≡ 17 (mod 24)`: `q ≡ 2 (mod 3)` and `q / 2` is even
    obtain ⟨m, hm⟩ : ∃ m, q = 24 * m + 17 := ⟨q / 24, by omega⟩
    have hleg3 : legendreSym 3 (q : ℤ) = -1 := by
      have hq2' : (q : ℤ) % ((3 : ℕ) : ℤ) = 2 := by
        have hqq : (q : ℤ) = 24 * m + 17 := by push_cast [hm]; ring
        rw [hqq]
        omega
      rw [legendreSym.mod, hq2']
      decide
    have heven : Even (q / 2) := ⟨6 * m + 4, by omega⟩
    have hsign : (-1 : ℤ) ^ (3 / 2 * (q / 2)) = 1 := by
      rw [show 3 / 2 = 1 by norm_num, one_mul]
      exact heven.neg_one_pow
    rw [hleg3, hsign] at hqr
    rw [hleg] at hqr
    norm_num at hqr

/-- If no prime factor of `2 ^ p - 1` divides `3 ^ p - 1`, then `h p = 3`. -/
theorem h_eq_three_of_all_factors {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (h : ∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 → ¬ q ∣ 3 ^ p - 1) : Erdos770.h p = 3 := by
  refine h_eq_three_of_gcd_eq_one (gcd_eq_one_of_forall_prime_not_dvd ?_ h)
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `2 ^ p - 1 ≡ 7 (mod 24)` for odd primes `p ≥ 3`. -/
lemma two_pow_sub_one_mod24 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : (2 ^ p - 1) % 24 = 7 := by
  obtain ⟨k, hk⟩ : ∃ k, p = 3 + 2 * k := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact ⟨(p - 3) / 2, by omega⟩
  have hpow : (2 : ℕ) ^ p = 8 * 4 ^ k := by
    rw [hk, pow_add, pow_mul]; norm_num
  have hmod : (8 * 4 ^ k) % 24 = 8 := by
    have h24 : (24 : ℕ) = 8 * 3 := by norm_num
    rw [h24, Nat.mul_mod_mul_left]
    have h4 : 4 ^ k % 3 = 1 := by
      have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      simpa [Nat.ModEq] using h.pow k
    rw [h4]
  have hx : 2 ^ p = 24 * (2 ^ p / 24) + 8 := by
    have h := Nat.div_add_mod (2 ^ p) 24
    rw [hpow, hmod] at h
    rw [Nat.mul_comm] at h
    omega
  have hsub : 24 * (2 ^ p / 24) + 8 - 1 = 24 * (2 ^ p / 24) + 7 := by omega
  rw [hx, hsub, Nat.mul_add_mod]

/-- The Mersenne bridge: a prime `2 ^ p - 1` has the single prime factor `2 ^ p - 1 ≡ 7 (mod 24)`,
so every prime factor of such a `2 ^ p - 1` lies in the class `7 (mod 24)`. -/
theorem mersenne_all_factors_mod24 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hM : (2 ^ p - 1).Prime) :
    ∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 → (q % 24 = 7 ∨ q % 24 = 17) := by
  have hval := two_pow_sub_one_mod24 hp hp3
  intro q hq hqd
  have hq_eq : q = 2 ^ p - 1 := by
    rcases Nat.Prime.eq_one_or_self_of_dvd hM q hqd with h1 | h1
    · exact absurd h1 hq.ne_one
    · exact h1
  left
  rw [hq_eq]; exact hval

/- ### Multiples of `4` are never good -/

/-- In `ZMod 5`, an element of multiplicative order `4` is a `4`-th power of unity exactly on the
multiples of `4`. -/
lemma pow_eq_one_iff_four_dvd {n : ℕ} {a : ZMod 5} (h0 : a ^ 4 = 1) (h1 : a ^ 1 ≠ 1)
    (h2 : a ^ 2 ≠ 1) (h3 : a ^ 3 ≠ 1) : a ^ n = 1 ↔ 4 ∣ n := by
  constructor
  · intro h
    have hsplit : a ^ n = (a ^ 4) ^ (n / 4) * a ^ (n % 4) := by
      conv_lhs => rw [← Nat.div_add_mod n 4]
      rw [pow_add, pow_mul]
    rw [hsplit, h0, one_pow, one_mul] at h
    have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hre : n % 4 = 0 := by
      revert h
      generalize n % 4 = r at hr ⊢
      interval_cases r
      · intro _; rfl
      · intro h; exact absurd h h1
      · intro h; exact absurd h h2
      · intro h; exact absurd h h3
    exact Nat.dvd_of_mod_eq_zero hre
  · intro h4
    obtain ⟨q, rfl⟩ := h4
    rw [pow_mul, h0, one_pow]

lemma five_dvd_two_pow_sub_one (n : ℕ) : 5 ∣ 2 ^ n - 1 ↔ 4 ∣ n := by
  rw [show (5 ∣ 2 ^ n - 1) ↔ (((2 : ℕ) : ZMod 5) ^ n = 1) from ?_]
  · exact pow_eq_one_iff_four_dvd (by decide) (by decide) (by decide) (by decide)
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow n _ (by norm_num))]
    push_cast
    exact sub_eq_zero

lemma five_dvd_three_pow_sub_one (n : ℕ) : 5 ∣ 3 ^ n - 1 ↔ 4 ∣ n := by
  rw [show (5 ∣ 3 ^ n - 1) ↔ (((3 : ℕ) : ZMod 5) ^ n = 1) from ?_]
  · exact pow_eq_one_iff_four_dvd (by decide) (by decide) (by decide) (by decide)
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow n _ (by norm_num))]
    push_cast
    exact sub_eq_zero

lemma four_dvd_gcd {n : ℕ} (h4 : 4 ∣ n) : 5 ∣ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) :=
  Nat.dvd_gcd ((five_dvd_two_pow_sub_one n).2 h4) ((five_dvd_three_pow_sub_one n).2 h4)

/-- For every `n` divisible by `4`, `5` divides `Nat.gcd (2 ^ n - 1) (3 ^ n - 1)`, so `h n ≠ 3`. -/
theorem h_ne_three_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) : h n ≠ 3 := by
  intro h3
  have h5 : 5 ∣ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) :=
    Nat.dvd_gcd ((five_dvd_two_pow_sub_one n).2 h4) ((five_dvd_three_pow_sub_one n).2 h4)
  have hmem3 : ((Finset.Icc 2 3).image fun i => (i ^ n - 1)).gcd id ≠ 1 := by
    rw [gcd_Icc_two_three]
    intro hg
    rw [hg] at h5
    omega
  have hge : (4 : ℕ∞) ≤ h n := by
    unfold h
    apply le_sInf
    rintro m ⟨hm, hg⟩
    by_contra hlt
    push_neg at hlt
    -- `2 < m < 4` forces `m = 3`, and then the gcd of `Icc 2 3` would be `1`
    have hm3 : m = 3 := by
      induction m using ENat.recTopCoe with
      | top => exact absurd (show (4 : ℕ∞) ≤ ⊤ by simp) (not_le.mpr hlt)
      | coe k =>
        have hk2 : 2 < k := by exact_mod_cast hm
        have hk4 : k < 4 := by exact_mod_cast hlt
        have hk3 : k = 3 := by omega
        simp [hk3]
    rw [hm3] at hg
    simp at hg
    exact hmem3 hg
  rw [h3] at hge
  norm_num at hge

theorem h_four_ne_three : h 4 ≠ 3 := h_ne_three_of_four_dvd ⟨1, rfl⟩

/- ### The residue classes of common divisors: the `H1`/`H2` split is exhaustive -/

/-- Every prime dividing both `2 ^ p - 1` and `3 ^ p - 1`, for an odd prime `p`, is `≡ 1` or `23`
modulo `24`: `2` is a square modulo it (so it is `±1 (mod 8)`), and the classes `7, 17 (mod 24)`
are excluded by `not_dvd_three_pow_of_mod24`, while `q = 3` is impossible. -/
theorem common_divisor_mod24 {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime)
    (h2d : q ∣ 2 ^ p - 1) (h3d : q ∣ 3 ^ p - 1) : q % 24 = 1 ∨ q % 24 = 23 := by
  have hpodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hpOdd : Odd p := ⟨p / 2, by omega⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hd1 : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
    have hd2 := Nat.dvd_sub hd1 h2d
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ (by norm_num))] at hd2
    omega
  have hq3 : q ≠ 3 := by
    rintro rfl
    have h24 := two_pow_sub_one_mod24 hp hp3
    have h3 : (2 ^ p - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2d
    have hmod := Nat.mod_mod_of_dvd (2 ^ p - 1) (by norm_num : 3 ∣ 24)
    rw [h24] at hmod
    omega
  have hsq2 : IsSquare (2 : ZMod q) := by
    have h2z : (2 : ZMod q) ^ p = 1 := (dvd_pow_sub_one_iff (by norm_num)).1 h2d
    refine ⟨(2 : ZMod q) ^ ((p + 1) / 2), ?_⟩
    rw [← sq, ← pow_mul]
    have hmul : (p + 1) / 2 * 2 = p + 1 := by omega
    rw [hmul, pow_succ, h2z, one_mul]
  have h8 : q % 8 = 1 ∨ q % 8 = 7 := (ZMod.exists_sq_eq_two_iff hq2).1 hsq2
  have hnot : ¬ (q % 24 = 7 ∨ q % 24 = 17) :=
    fun h => not_dvd_three_pow_of_mod24 hp hp3 hq h h3d
  have h3ne : q % 3 ≠ 0 := by
    intro h0
    have h3q : 3 = q :=
      (Nat.Prime.eq_one_or_self_of_dvd hq 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by norm_num)
    exact hq3 h3q.symm
  obtain ⟨r, hrfl, hrlt⟩ : ∃ r, q % 24 = r ∧ r < 24 := ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
  have h8r : r % 8 = 1 ∨ r % 8 = 7 := by
    have hmod := Nat.mod_mod_of_dvd q (by norm_num : 8 ∣ 24)
    rw [hrfl] at hmod
    rcases h8 with h | h
    · left; rw [hmod, h]
    · right; rw [hmod, h]
  have h3r : r % 3 ≠ 0 := by
    intro h0
    apply h3ne
    have hmod := Nat.mod_mod_of_dvd q (by norm_num : 3 ∣ 24)
    rw [hrfl] at hmod
    rw [← hmod, h0]
  have hr7 : r ≠ 7 := by
    intro h
    exact hnot (Or.inl (by rw [hrfl]; exact h))
  have hr17 : r ≠ 17 := by
    intro h
    exact hnot (Or.inr (by rw [hrfl]; exact h))
  rw [hrfl]
  interval_cases r <;> simp_all

/-- A proved case of the target's statement: if `p ≥ 3` is prime and `2 ^ p - 1` is prime
(a Mersenne prime), then `h p = 3`. -/
theorem mersenne_prime_h_three {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hM : (2 ^ p - 1).Prime) : h p = 3 :=
  h_eq_three_of_all_factors hp hp3 fun q hq hqd =>
    not_dvd_three_pow_of_mod24 hp hp3 hq (mersenne_all_factors_mod24 hp hp3 hM q hq hqd)

/- ### The assembly -/

/-- There are arbitrarily many odd primes below some bound. -/
lemma exists_large_odd_prime_ncard (M : ℕ) :
    ∃ X₁ : ℕ, M < {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X₁}.ncard := by
  have hinf : {p : ℕ | p.Prime ∧ 2 < p}.Infinite := by
    have h1 : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime
    have h2 : ({p : ℕ | p.Prime} \ {2}).Infinite := h1.sdiff (Set.finite_singleton 2)
    refine h2.mono ?_
    rintro p ⟨hp, hp2⟩
    refine ⟨hp, ?_⟩
    simp only [Set.mem_singleton_iff] at hp2
    have := hp.two_le
    omega
  obtain ⟨S, hSsub, hScard⟩ := hinf.exists_subset_card_eq (M + 1)
  refine ⟨S.sup id, ?_⟩
  have hsub : (S : Set ℕ) ⊆ {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ S.sup id} := by
    intro p hp
    have hpS := hSsub hp
    exact ⟨hpS.1, hpS.2, Finset.le_sup (f := id) hp⟩
  have hfin : {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ S.sup id}.Finite :=
    (Set.finite_Iic (S.sup id)).subset (fun _ hp => hp.2.2)
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hScard] at hle
  omega

theorem main : H1 → H2 → type_of% @Erdos770.erdos_770.variants.three := by
  intro h1 h2
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨X₀, hX₀⟩ := h1
  obtain ⟨X₁, hX₁⟩ := exists_large_odd_prime_ncard (3 * (N + 1))
  obtain ⟨X, hXge, hX₂⟩ := h2 (max X₀ X₁)
  have hX0' : X₀ ≤ X := le_trans (le_max_left _ _) hXge
  have hX1' : X₁ ≤ X := le_trans (le_max_right _ _) hXge
  set P := {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X} with hPdef
  set B1 := {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X ∧
    ∃ q : ℕ, q.Prime ∧ q % 24 = 1 ∧ q ∣ 2 ^ p - 1 ∧ q ∣ 3 ^ p - 1} with hB1def
  set B2 := {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X ∧
    ∃ q : ℕ, q.Prime ∧ q % 24 = 23 ∧ q ∣ 2 ^ p - 1 ∧ q ∣ 3 ^ p - 1} with hB2def
  have hP_fin : P.Finite := (Set.finite_Iic X).subset (fun _ hp => hp.2.2)
  have hB1_fin : B1.Finite := hP_fin.subset (fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩)
  have hB2_fin : B2.Finite := hP_fin.subset (fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩)
  have hIic_fin : (Set.Iic N).Finite := Set.finite_Iic N
  have hP_large : 3 * (N + 1) < P.ncard := by
    have hsub : {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X₁} ⊆ P :=
      fun _ hp => ⟨hp.1, hp.2.1, le_trans hp.2.2 hX1'⟩
    exact lt_of_lt_of_le hX₁ (Set.ncard_le_ncard hsub hP_fin)
  have h1b : 3 * B1.ncard ≤ P.ncard := hX₀ X hX0'
  have hcover : P ⊆ Set.Iic N ∪ (B1 ∪ B2) := by
    rintro p ⟨hp, hp2, hpX⟩
    by_cases hpN : p ≤ N
    · exact Or.inl hpN
    · right
      have hne3 : h p ≠ 3 := fun heq => hpN (hN heq)
      have hgcd_ne1 : Nat.gcd (2 ^ p - 1) (3 ^ p - 1) ≠ 1 :=
        fun hg => hne3 (h_eq_three_of_gcd_eq_one hg)
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hgcd_ne1
      have hq2 : q ∣ 2 ^ p - 1 := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
      have hq3 : q ∣ 3 ^ p - 1 := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
      rcases common_divisor_mod24 hp hp2 hq hq2 hq3 with h24 | h24
      · exact Or.inl ⟨hp, hp2, hpX, q, hq, h24, hq2, hq3⟩
      · exact Or.inr ⟨hp, hp2, hpX, q, hq, h24, hq2, hq3⟩
  have hcard_le : P.ncard ≤ (Set.Iic N).ncard + (B1.ncard + B2.ncard) := by
    calc P.ncard
        ≤ (Set.Iic N ∪ (B1 ∪ B2)).ncard :=
          Set.ncard_le_ncard hcover (hIic_fin.union (hB1_fin.union hB2_fin))
      _ ≤ (Set.Iic N).ncard + (B1 ∪ B2).ncard := Set.ncard_union_le _ _
      _ ≤ (Set.Iic N).ncard + (B1.ncard + B2.ncard) :=
          Nat.add_le_add_left (Set.ncard_union_le _ _) _
  have hIic_card : (Set.Iic N).ncard = N + 1 := by
    have : Set.Iic N = (Finset.Iic N : Set ℕ) := by ext; simp
    rw [this, Set.ncard_coe_finset, Nat.card_Iic]
  omega

end OMA.R_Erdos770_erdos_770_variants_three_R3
