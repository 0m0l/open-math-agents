import OMAStatements.S_oeis_a174989

/-
OEIS A174989, Griffin N. Macris's prime-values conjecture.
Statement by @unserus (#19432). Credit: @MBimrose.

Independent formalization of a two-scale reduction of the main
conjecture.  The elementary binary expansion of `a174989`, the
quadratic envelopes, index recovery and the exact rough/prime-pair
split are proved from scratch below, using only the formal statement.

The hypotheses are weaker than R1 in two ways:
  H1 asks for infinitely many scales whose rough count is at least
     t^3 / ((9/2) k)  (R1 asks t^3 / (4 k));
  H2 bounds the ordered prime-pair count only at those rough-rich
     scales, by t^3 / ((19/4) k), instead of at every large scale
     with R1's constant 5.
Since 9/2 < 19/4, any rough-rich scale with positive rough count
leaves a positive prime count.
-/

namespace OMA.R_oeis_a174989_R2

open Finset OMA.S_oeis_a174989

/-! ## Basic recurrences for the sequence -/

private lemma a_succ (n : ℕ) : a174989 (n + 1) = a174989 n + a003602 (n + 1) := by
  unfold a174989
  exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) a003602

private lemma a003602_two_mul (m : ℕ) : a003602 (2 * m) = a003602 m := by
  rcases m with _ | m
  · simp [a003602]
  · unfold a003602
    rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) (Nat.succ_ne_zero m),
      Finsupp.add_apply, Nat.prime_two.factorization_self, pow_add, pow_one,
      Nat.mul_div_mul_left _ _ (by decide : 0 < (2 : ℕ))]

private lemma a003602_two_mul_add_one (m : ℕ) :
    a003602 (2 * m + 1) = m + 1 := by
  unfold a003602
  have hnd : ¬ 2 ∣ 2 * m + 1 := by
    rintro ⟨q, hq⟩
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hnd]
  simp
  omega

private lemma a_two_mul (m : ℕ) :
    2 * a174989 (2 * m) = 2 * a174989 m + m * (m + 1) := by
  induction m with
  | zero => simp [a174989]
  | succ m ih =>
    have hblock : a174989 (2 * (m + 1)) =
        a174989 (2 * m) + (m + 1) + a003602 (m + 1) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, a_succ,
        show 2 * m + 1 = 2 * m + 1 by rfl, a_succ, a003602_two_mul_add_one,
        show 2 * m + 2 = 2 * (m + 1) by ring, a003602_two_mul]
    have hstep : a174989 (m + 1) = a174989 m + a003602 (m + 1) := a_succ m
    rw [hblock, hstep]
    nlinarith [ih]

private lemma a_two_mul_add_one (m : ℕ) :
    2 * a174989 (2 * m + 1) = 2 * a174989 m + (m + 1) * (m + 2) := by
  have h1 : a174989 (2 * m + 1) = a174989 (2 * m) + (m + 1) := by
    rw [a_succ, a003602_two_mul_add_one]
  rw [h1]
  nlinarith [a_two_mul m]

/-! ## Exact defect and its two binary digits -/

private def dev (n : ℕ) : ℤ :=
  6 * (a174989 n : ℤ) - (n : ℤ) ^ 2 - 3 * (n : ℤ)

private lemma dev_two_mul (m : ℕ) : dev (2 * m) = dev m := by
  have h : (2 : ℤ) * a174989 (2 * m) =
      2 * a174989 m + (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast a_two_mul m
  unfold dev
  push_cast
  nlinarith [h]

private lemma dev_two_mul_add_one (m : ℕ) :
    dev (2 * m + 1) = dev m + 2 * (m : ℤ) + 2 := by
  have h : (2 : ℤ) * a174989 (2 * m + 1) =
      2 * a174989 m + ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
    exact_mod_cast a_two_mul_add_one m
  unfold dev
  push_cast
  nlinarith [h]

private lemma dev_bounds (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℤ) ≤ dev n ∧ dev n ≤ 2 * (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      have ha1 : a174989 1 = 1 := by
        unfold a174989
        simp [a003602]
      unfold dev
      norm_num [ha1]
    · have hn2 : 2 ≤ n := by omega
      let m := n / 2
      have hm_lt : m < n := by dsimp [m]; omega
      have hm_pos : 1 ≤ m := by dsimp [m]; omega
      have hcases : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
      obtain ⟨ihlo, ihhi⟩ := ih m hm_lt hm_pos
      rcases hcases with h | h
      · rw [h, dev_two_mul]
        push_cast
        constructor
        · exact ihlo
        · nlinarith
      · rw [h, dev_two_mul_add_one]
        push_cast
        constructor
        · linarith
        · nlinarith

private lemma envelopes (n : ℕ) (hn : 0 < n) :
    n ^ 2 + 3 * n + 2 ≤ 6 * a174989 n ∧
      6 * a174989 n ≤ n ^ 2 + 5 * n := by
  have hb := dev_bounds n (by omega)
  have hlow : ((n ^ 2 + 3 * n + 2 : ℕ) : ℤ) ≤ ((6 * a174989 n : ℕ) : ℤ) := by
    unfold dev at hb
    push_cast
    linarith [hb.1]
  have hup : ((6 * a174989 n : ℕ) : ℤ) ≤ ((n ^ 2 + 5 * n : ℕ) : ℤ) := by
    unfold dev at hb
    push_cast
    linarith [hb.2]
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hup⟩

private lemma recover_index (n : ℕ) (hn : 0 < n) :
    (Nat.sqrt (24 * a174989 n + 1) - 3) / 2 = n := by
  obtain ⟨hlo, hhi⟩ := envelopes n hn
  have hlo' : (2 * n + 3) ^ 2 ≤ 24 * a174989 n + 1 := by nlinarith
  have hhi' : 24 * a174989 n + 1 < (2 * n + 5) ^ 2 := by nlinarith
  have hslo : 2 * n + 3 ≤ Nat.sqrt (24 * a174989 n + 1) := by
    rw [Nat.le_sqrt']
    exact hlo'
  have hshi : Nat.sqrt (24 * a174989 n + 1) < 2 * n + 5 := by
    rw [Nat.sqrt_lt']
    exact hhi'
  omega

/-! ## Binary-sum formula -/

private lemma dev_eq_bit_sum (k n : ℕ) (hn : n < 2 ^ k) :
    dev n = ∑ j ∈ range k,
      ((n / 2 ^ j % 2 : ℕ) : ℤ) * (((n / 2 ^ j + 1 : ℕ)) : ℤ) := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst n
    simp [dev, a174989]
  | succ k ih =>
    have hn' : n / 2 < 2 ^ k := by
      rw [pow_succ] at hn
      omega
    have hrec := ih (n / 2) hn'
    have hsum :
        (∑ j ∈ range (k + 1),
          ((n / 2 ^ j % 2 : ℕ) : ℤ) * (((n / 2 ^ j + 1 : ℕ)) : ℤ))
        = ((n % 2 : ℕ) : ℤ) * (((n + 1 : ℕ)) : ℤ)
          + ∑ j ∈ range k,
            (((n / 2 ^ (j + 1) % 2 : ℕ)) : ℤ) *
              (((n / 2 ^ (j + 1) + 1 : ℕ)) : ℤ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one]
      ring
    have hshift : ∀ j : ℕ,
        (n / 2 ^ (j + 1) % 2 : ℕ) = (n / 2 / 2 ^ j % 2 : ℕ) ∧
        (n / 2 ^ (j + 1) + 1 : ℕ) = (n / 2 / 2 ^ j + 1 : ℕ) := by
      intro j
      have hdiv : n / 2 ^ (j + 1) = n / 2 / 2 ^ j := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      constructor <;> rw [hdiv]
    have hbits :
        (∑ j ∈ range k,
          (((n / 2 ^ (j + 1) % 2 : ℕ)) : ℤ) *
            (((n / 2 ^ (j + 1) + 1 : ℕ)) : ℤ))
        = ∑ j ∈ range k,
          (((n / 2 / 2 ^ j % 2 : ℕ)) : ℤ) *
            (((n / 2 / 2 ^ j + 1 : ℕ)) : ℤ) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [(hshift j).1, (hshift j).2]
    have hpar : n = 2 * (n / 2) + n % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have heven : n = 2 * (n / 2) := by omega
      have hzero : ((n % 2 : ℕ) : ℤ) = 0 := by rw [hmod]; norm_num
      rw [hsum, hbits, hzero, zero_mul, zero_add]
      have hdev : dev n = dev (n / 2) := by
        conv_lhs => rw [heven]
        rw [dev_two_mul]
      rw [hdev, hrec]
    · have hodd : n = 2 * (n / 2) + 1 := by omega
      have hfirst : ((n % 2 : ℕ) : ℤ) * (((n + 1 : ℕ)) : ℤ) =
          2 * (((n / 2 : ℕ)) : ℤ) + 2 := by
        have hN : (n % 2) * (n + 1) = 2 * (n / 2) + 2 := by
          rw [hmod]
          have h1 : n + 1 = 2 * (n / 2) + 2 := by omega
          rw [h1]
          ring
        exact_mod_cast hN
      rw [hsum, hbits, hfirst]
      have hdev : dev n = dev (n / 2) + 2 * (((n / 2 : ℕ)) : ℤ) + 2 := by
        conv_lhs => rw [hodd]
        rw [dev_two_mul_add_one]
      rw [hdev, hrec]
      ring

private lemma binary_sum (k n : ℕ) (hn : n < 2 ^ k) :
    6 * a174989 n = n ^ 2 + 3 * n +
      ∑ j ∈ range k, (n / 2 ^ j % 2) * (n / 2 ^ j + 1) := by
  have h := dev_eq_bit_sum k n hn
  unfold dev at h
  apply Nat.cast_injective (R := ℤ)
  have hL : ((6 * a174989 n : ℕ) : ℤ) = 6 * (a174989 n : ℤ) := by
    norm_num
  have hR : ((n ^ 2 + 3 * n +
      ∑ j ∈ range k, (n / 2 ^ j % 2) * (n / 2 ^ j + 1) : ℕ) : ℤ)
      = (n : ℤ) ^ 2 + 3 * (n : ℤ) +
        ∑ j ∈ range k,
          ((n / 2 ^ j % 2 : ℕ) : ℤ) * (((n / 2 ^ j + 1 : ℕ)) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum,
      Nat.cast_ofNat]
  rw [hR, hL]
  linarith

/-! ## Rough composites and block bounds -/

private lemma rough_factorization {t a : ℕ} (ha : 2 ≤ a)
    (hsmall : a < t ^ 6) (hrough : t ^ 2 ≤ a.minFac) (hnp : ¬ a.Prime) :
    let p := a.minFac
    let q := a / p
    p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < t ^ 4 ∧ p * q = a := by
  let p := a.minFac
  let q := a / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p * q = a := Nat.mul_div_cancel' (Nat.minFac_dvd a)
  have hle : p ≤ q := Nat.minFac_le_div (by omega) hnp
  have hq_lt : q < t ^ 4 := by
    by_contra hge
    have hge' : t ^ 4 ≤ q := le_of_not_gt hge
    have hprod : t ^ 6 ≤ a := by
      calc t ^ 6 = t ^ 2 * t ^ 4 := by ring
        _ ≤ p * q := Nat.mul_le_mul hrough hge'
        _ = a := hpq
    omega
  have hq_prime : q.Prime := by
    by_contra hqnp
    have hq2 : 2 ≤ q := hp.two_le.trans hle
    let r := q.minFac
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hrdq : r ∣ q := Nat.minFac_dvd q
    have hrdivides : r ∣ a := by
      rw [← hpq]
      exact hrdq.trans ⟨p, by ring⟩
    have hpr : p ≤ r := Nat.minFac_le_of_dvd hrp.two_le hrdivides
    have hr2 : r ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hqnp
    have ht2r : t ^ 2 ≤ r := hrough.trans hpr
    have ht4r2 : t ^ 4 ≤ r ^ 2 := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ ≤ r ^ 2 := Nat.pow_le_pow_left ht2r 2
    omega
  exact ⟨hp, hq_prime, hle, hq_lt, hpq⟩

private lemma minFac_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hle : p ≤ q) : (p * q).minFac = p := by
  have hne : p * q ≠ 1 := by nlinarith [hp.two_le, hq.two_le]
  let r := (p * q).minFac
  have hrp : r.Prime := Nat.minFac_prime hne
  have hr_le : r ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have hr_dvd : r ∣ p * q := Nat.minFac_dvd _
  have hp_le_r : p ≤ r := by
    rcases hrp.dvd_mul.mp hr_dvd with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hrp hp).mp h).ge
    · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hrp hq).mp h
      exact hle.trans hrq.ge
  change r = p
  exact le_antisymm hr_le hp_le_r

private lemma block_bounds {n t : ℕ} (ht : 2 ≤ t)
    (hn : n ∈ Ico (t ^ 3) (2 * t ^ 3)) :
    0 < n ∧ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ a174989 n ∧ a174989 n < t ^ 6 := by
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
  have ht2 : 2 ≤ t ^ 2 := by nlinarith
  have ht3 : 8 ≤ t ^ 3 := by simpa using Nat.pow_le_pow_left ht 3
  have hnpos : 0 < n := by
    have : 0 < t ^ 3 := by positivity
    omega
  obtain ⟨ha_lo, ha_hi⟩ := envelopes n hnpos
  have hn2 : t ^ 6 ≤ n ^ 2 := by
    calc t ^ 6 = (t ^ 3) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hlo 2
  have ht6 : 6 * t ^ 2 ≤ t ^ 6 := by
    have h4 : 6 ≤ t ^ 4 := by nlinarith
    calc 6 * t ^ 2 ≤ t ^ 4 * t ^ 2 := Nat.mul_le_mul_right (t ^ 2) h4
      _ = t ^ 6 := by ring
  have hale : t ^ 2 ≤ a174989 n := by
    have h6 : 6 * t ^ 2 ≤ 6 * a174989 n := by
      calc 6 * t ^ 2 ≤ t ^ 6 := ht6
        _ ≤ n ^ 2 := hn2
        _ ≤ n ^ 2 + 3 * n + 2 := by omega
        _ ≤ 6 * a174989 n := ha_lo
    exact Nat.le_of_mul_le_mul_left h6 (by norm_num : 0 < 6)
  have hale_up : a174989 n < t ^ 6 := by
    have hsq : n ^ 2 < 4 * t ^ 6 := by
      have h := Nat.pow_lt_pow_left hhi (by decide : 2 ≠ 0)
      calc n ^ 2 < (2 * t ^ 3) ^ 2 := h
        _ = 4 * t ^ 6 := by ring
    have hlin : 5 * n < 10 * t ^ 3 := by nlinarith
    have ht6ge : 8 * t ^ 3 ≤ t ^ 6 := by
      calc 8 * t ^ 3 ≤ t ^ 3 * t ^ 3 := Nat.mul_le_mul_right (t ^ 3) ht3
        _ = t ^ 6 := by ring
    have hlarge : 10 * t ^ 3 < 2 * t ^ 6 := by nlinarith
    have hmul_lt : a174989 n * 6 < t ^ 6 * 6 := by
      calc a174989 n * 6 = 6 * a174989 n := by ring
        _ ≤ n ^ 2 + 5 * n := ha_hi
        _ < 4 * t ^ 6 + 10 * t ^ 3 := by nlinarith
        _ < 6 * t ^ 6 := by nlinarith
        _ = t ^ 6 * 6 := by ring
    exact (Nat.mul_lt_mul_right (by norm_num : 0 < 6)).mp hmul_lt
  exact ⟨hnpos, ht2, hale, hale_up⟩

/-! ## The weakened hypotheses and the exact split count -/

private def roughCount (k : ℕ) : ℕ :=
  let t : ℕ := 2 ^ k
  ((Ico (t ^ 3) (2 * t ^ 3)).filter
    fun n => t ^ 2 ≤ (a174989 n).minFac).card

private def primeCount (k : ℕ) : ℕ :=
  let t : ℕ := 2 ^ k
  ((Ico (t ^ 3) (2 * t ^ 3)).filter
    fun n => (a174989 n).Prime).card

private def pairCount (k : ℕ) : ℕ :=
  let t : ℕ := 2 ^ k
  ((Ico (t ^ 2) (t ^ 4) ×ˢ Ico (t ^ 2) (t ^ 4)).filter fun z : ℕ × ℕ =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧
      let m := z.1 * z.2
      let n := (Nat.sqrt (24 * m + 1) - 3) / 2
      n ∈ Ico (t ^ 3) (2 * t ^ 3) ∧
      6 * m = n ^ 2 + 3 * n +
        ∑ j ∈ range (3 * k + 1),
          (n / 2 ^ j % 2) * (n / 2 ^ j + 1)).card

private def t3q (k : ℕ) : ℚ := (((2 ^ k) ^ 3 : ℕ) : ℚ)

/-- Weakened lower hypothesis: the 9/2 constant replaces R1's 4. -/
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ, B < k ∧
  t3q k ≤ (9 / 2 : ℚ) * (k : ℚ) * (roughCount k : ℚ)

/-- Weakened upper hypothesis: the pair bound is required only at
rough-rich scales (those satisfying the H1 lower inequality), and uses
the 19/4 constant instead of R1's 5. -/
def H2 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
  t3q k ≤ (9 / 2 : ℚ) * (k : ℚ) * (roughCount k : ℚ) →
  (19 / 4 : ℚ) * (k : ℚ) * (pairCount k : ℚ) ≤ t3q k

lemma split_count (k : ℕ) (hk : 1 ≤ k) :
    roughCount k = primeCount k + pairCount k := by
  let t : ℕ := 2 ^ k
  have ht : 2 ≤ t := by
    dsimp [t]
    exact Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
  let Block := Ico (t ^ 3) (2 * t ^ 3)
  let R := Block.filter fun n => t ^ 2 ≤ (a174989 n).minFac
  let P := Block.filter fun n => (a174989 n).Prime
  let Rc := R.filter fun n => ¬ (a174989 n).Prime
  let Q : Finset (ℕ × ℕ) :=
    (Ico (t ^ 2) (t ^ 4) ×ˢ Ico (t ^ 2) (t ^ 4)).filter fun z : ℕ × ℕ =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧
      let m := z.1 * z.2
      let n := (Nat.sqrt (24 * m + 1) - 3) / 2
      n ∈ Block ∧
      6 * m = n ^ 2 + 3 * n +
        ∑ j ∈ range (3 * k + 1),
          (n / 2 ^ j % 2) * (n / 2 ^ j + 1)
  have hpow : 2 * t ^ 3 = 2 ^ (3 * k + 1) := by
    dsimp [t]
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have hbin : ∀ n ∈ Block, 6 * a174989 n = n ^ 2 + 3 * n +
      ∑ j ∈ range (3 * k + 1),
        (n / 2 ^ j % 2) * (n / 2 ^ j + 1) := by
    intro n hn
    have hnlt : n < 2 ^ (3 * k + 1) := by
      rw [← hpow]
      exact (mem_Ico.mp hn).2
    exact binary_sum (3 * k + 1) n hnlt
  have hP : R.filter (fun n => (a174989 n).Prime) = P := by
    ext n
    simp only [R, P, Block, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨hn, _⟩, hp⟩
      exact ⟨hn, hp⟩
    · rintro ⟨hn, hp⟩
      refine ⟨⟨hn, ?_⟩, hp⟩
      have hlb := (block_bounds ht (mem_Ico.mpr hn)).2.2.1
      rw [hp.minFac_eq]
      exact hlb
  have hRcQ : Rc.card = Q.card := by
    refine Finset.card_bij
      (fun n _ => ((a174989 n).minFac, a174989 n / (a174989 n).minFac)) ?_ ?_ ?_
    · intro n hn
      simp only [Rc, R, Block, mem_filter, mem_Ico] at hn
      obtain ⟨⟨⟨hnlo, hnhi⟩, hrough⟩, hnp⟩ := hn
      have hb := block_bounds ht (mem_Ico.mpr ⟨hnlo, hnhi⟩)
      obtain ⟨hnpos, _, ha2, ha_up⟩ := hb
      obtain ⟨hp, hq, hle, hq_lt, hpq⟩ :=
        rough_factorization (by omega : 2 ≤ a174989 n) ha_up hrough hnp
      have hrec := recover_index n hnpos
      have hp_ge : t ^ 2 ≤ (a174989 n).minFac := hrough
      have hp_lt : (a174989 n).minFac < t ^ 4 := lt_of_le_of_lt hle hq_lt
      have hq_ge : t ^ 2 ≤ a174989 n / (a174989 n).minFac :=
        le_trans hrough hle
      simp only [Q, mem_filter, mem_product, mem_Ico]
      refine ⟨⟨⟨hp_ge, hp_lt⟩, ⟨hq_ge, hq_lt⟩⟩, hp, hq, hle, ?_, ?_⟩
      · rw [hpq, hrec]
        exact mem_Ico.mpr ⟨hnlo, hnhi⟩
      · rw [hpq, hrec]
        exact hbin n (mem_Ico.mpr ⟨hnlo, hnhi⟩)
    · intro n₁ hn₁ n₂ hn₂ heq
      have hmem1 : n₁ ∈ Block := by
        have := hn₁
        simp only [Rc, R, mem_filter] at this
        exact this.1.1
      have hmem2 : n₂ ∈ Block := by
        have := hn₂
        simp only [Rc, R, mem_filter] at this
        exact this.1.1
      have hpos1 : 0 < n₁ := (block_bounds ht hmem1).1
      have hpos2 : 0 < n₂ := (block_bounds ht hmem2).1
      have hprod : a174989 n₁ = a174989 n₂ := by
        calc a174989 n₁ =
            (a174989 n₁).minFac * (a174989 n₁ / (a174989 n₁).minFac) :=
              (Nat.mul_div_cancel' (Nat.minFac_dvd _)).symm
          _ = (a174989 n₂).minFac * (a174989 n₂ / (a174989 n₂).minFac) := by
              exact congrArg (fun z : ℕ × ℕ => z.1 * z.2) heq
          _ = a174989 n₂ := Nat.mul_div_cancel' (Nat.minFac_dvd _)
      rw [← recover_index n₁ hpos1, ← recover_index n₂ hpos2, hprod]
    · rintro ⟨p, q⟩ hz
      simp only [Q, mem_filter, mem_product, mem_Ico] at hz
      obtain ⟨⟨⟨hp_lo, hp_hi⟩, ⟨hq_lo, hq_hi⟩⟩, hp, hq, hle, hnBlock, h6⟩ := hz
      let n := (Nat.sqrt (24 * (p * q) + 1) - 3) / 2
      have hbin_n := hbin n hnBlock
      have hmul : p * q = a174989 n := by
        apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 6)
        rw [h6, ← hbin_n]
      have hmin : (a174989 n).minFac = p := by
        rw [← hmul]
        exact minFac_prime_mul hp hq hle
      have hnp : ¬ (a174989 n).Prime := by
        rw [← hmul]
        exact Nat.not_prime_mul hp.ne_one hq.ne_one
      have hnRc : n ∈ Rc := by
        simp only [Rc, R, Block, mem_filter]
        exact ⟨⟨hnBlock, by rw [hmin]; exact hp_lo⟩, hnp⟩
      refine ⟨n, hnRc, ?_⟩
      have hfn : ((a174989 n).minFac, a174989 n / (a174989 n).minFac) = (p, q) := by
        rw [hmin, ← hmul, Nat.mul_div_cancel_left q hp.pos]
      exact hfn
  have hdecomp : R.card = P.card + Rc.card := by
    have h := Finset.card_filter_add_card_filter_not (s := R)
      (fun n => (a174989 n).Prime)
    rw [hP] at h
    change P.card + Rc.card = R.card at h
    exact h.symm
  have hRcard : R.card = roughCount k := by
    simp only [R, Block, roughCount, t]
  have hPcard : P.card = primeCount k := by
    simp only [P, Block, primeCount, t]
  have hQcard : Q.card = pairCount k := by
    simp only [Q, Block, pairCount, t]
  calc roughCount k = R.card := hRcard.symm
    _ = P.card + Rc.card := hdecomp
    _ = primeCount k + pairCount k := by
      rw [hPcard, hRcQ, hQcard]

/-! ## Main conclusion from the two weakened estimates -/

theorem main_of_weakened (lower : H1) (upper : H2) :
    type_of% @OMA.S_oeis_a174989.main := by
  obtain ⟨K, hu⟩ := upper
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hk, h1⟩ := lower (max K B)
  have hk1 : 1 ≤ k := by omega
  have h2 := hu k (by omega) h1
  have hsplit := split_count k hk1
  let t : ℕ := 2 ^ k
  let S := (Ico (t ^ 3) (2 * t ^ 3)).filter fun n => (a174989 n).Prime
  have hpos : 0 < S.card := by
    by_contra hnot
    have hzero : S.card = 0 := Nat.eq_zero_of_not_pos hnot
    have hpzero : primeCount k = 0 := by
      have : ((Ico ((2 ^ k) ^ 3) (2 * (2 ^ k) ^ 3)).filter
          fun n => (a174989 n).Prime).card = 0 := by
        simpa [S, t] using hzero
      simpa [primeCount] using this
    have hrp : roughCount k = pairCount k := by
      rw [hsplit, hpzero, zero_add]
    have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
    have hTpos : (0 : ℚ) < t3q k := by dsimp [t3q]; positivity
    have hpair_nonneg : (0 : ℚ) ≤ (pairCount k : ℚ) := by positivity
    have h1' : t3q k ≤ (9 / 2 : ℚ) * (k : ℚ) * (pairCount k : ℚ) := by
      rw [← hrp]
      exact h1
    nlinarith
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hn
  have hk_gt : B < k := by omega
  have ht : 2 ≤ t := by
    dsimp [t]
    exact Nat.pow_le_pow_right (by norm_num : 0 < 2) hk1
  have ht3 : 8 ≤ t ^ 3 := by simpa using Nat.pow_le_pow_left ht 3
  have hle_self : t ≤ t ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) t
  have hBlt : B < t ^ 3 := by
    have hpow : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have hbn : B < n := lt_of_lt_of_le hBlt (Finset.mem_Ico.mp hi).1
  have hnpos : 1 ≤ n := by
    have := (Finset.mem_Ico.mp hi).1
    omega
  exact ⟨n, ⟨hnpos, hp⟩, hbn⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174989.main :=
  fun lower upper => main_of_weakened lower upper

end OMA.R_oeis_a174989_R2
