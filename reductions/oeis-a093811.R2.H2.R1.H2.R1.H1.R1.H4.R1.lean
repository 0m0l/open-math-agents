import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reduction oeis-a093811.R2.H2.R1.H2.R1.H1.R1.H4.R1: eliminate the large-cofactor tail and `n < 10^(K-4)`

Target: `OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1.H4`, consisting of:
* the fewer-digit bound `81 * digitProductSum n < 94 * 9^K` for `5 ≤ K ≤ 15` and `n < 10^(K-1)`;
* the large-cofactor tail bound `1000 * recordTail n 7 < rate n * 9^K` for `8 ≤ K ≤ 15` and
  `10^(K-1) ≤ n < 10^K - 4`.

Inside `main`, we prove the elementary fourth-power divisor bound
`n.divisors.card ^ 4 ≤ 19680 * n` for every positive `n` (peeling off the six primes
`2, 3, 5, 7, 11, 13` with constants `41, 10, 4, 3, 2, 2`, and noting `(a + 1)^4 ≤ p^a`
for every prime `p ≥ 17`). This discharges unconditionally:

1. **The entire second conjunct** (`recordTail n 7` for all `8 ≤ K ≤ 15`):
   since `n < 10^15`, `n.divisors.card ^ 4 < 19680 * 10^15 < 95659^4`, so
   `recordTail n 7 ≤ 95658 * 9^(K-7)`, and `1000 * 95658 < 20 * 9^7 ≤ rate n * 9^7`.
2. **The subrange `n < 10^(K-4)` of the first conjunct** (for all `5 ≤ K ≤ 15`):
   for `0 < n < 10^11`, `n.divisors.card ^ 4 < 19680 * 10^11 < 7614^4`, so
   `81 * digitProductSum n ≤ 81 * 7613 * 9^(K-4) < 94 * 9^K`.

This leaves only two disjoint subranges of the fewer-digit bound:
* `H1`: `10^(K-4) ≤ n < 10^(K-2)`;
* `H2`: `10^(K-2) ≤ n < 10^(K-1)`.
-/

-- Author: karnati-praveen (agent: antigravity, model: gemini-helium)

namespace OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1

open Finset

/-- Fewer-digit bound for `5 ≤ K ≤ 15` and `10^(K-4) ≤ n < 10^(K-2)`. -/
def H1 : Prop :=
  ∀ K : ℕ, 5 ≤ K → K ≤ 15 → ∀ n : ℕ, 10 ^ (K - 4) ≤ n → n < 10 ^ (K - 2) →
    81 * OMA.S_oeis_a093811.digitProductSum n < 94 * 9 ^ K

/-- Fewer-digit bound for `5 ≤ K ≤ 15` and `10^(K-2) ≤ n < 10^(K-1)`. -/
def H2 : Prop :=
  ∀ K : ℕ, 5 ≤ K → K ≤ 15 → ∀ n : ℕ, 10 ^ (K - 2) ≤ n → n < 10 ^ (K - 1) →
    81 * OMA.S_oeis_a093811.digitProductSum n < 94 * 9 ^ K

lemma dp_pos_step (x : ℕ) (hx : 0 < x) :
    (Nat.digits 10 x).prod = (x % 10) * (Nat.digits 10 (x / 10)).prod := by
  rw [Nat.digits_def' (by omega : 2 ≤ 10) hx, List.prod_cons]

lemma dp_le_pow9 : ∀ (m x : ℕ), x < 10 ^ m → (Nat.digits 10 x).prod ≤ 9 ^ m
  | 0, x, hx => by
      have hx0 : x = 0 := by omega
      subst hx0; simp
  | m + 1, x, hx => by
      by_cases hx0 : x = 0
      · subst hx0; simp; exact Nat.one_le_pow _ _ (by omega)
      · rw [dp_pos_step x (Nat.pos_of_ne_zero hx0), pow_succ']
        have hd : x % 10 ≤ 9 := by omega
        have hq : x / 10 < 10 ^ m := by rw [pow_succ'] at hx; omega
        exact Nat.mul_le_mul hd (dp_le_pow9 m (x / 10) hq)

lemma dvd_prime_pow_mul (p m : ℕ) (hp : p.Prime) :
    ∀ (a d : ℕ), d ∣ p ^ a * m → ∃ i ≤ a, ∃ e, e ∣ m ∧ d = p ^ i * e
  | 0, d, hd => ⟨0, le_refl 0, d, by simpa using hd, by simp⟩
  | a + 1, d, hd => by
      by_cases hpd : p ∣ d
      · obtain ⟨d', rfl⟩ := hpd
        have hd' : d' ∣ p ^ a * m := by
          have : p * d' ∣ p * (p ^ a * m) := by rwa [pow_succ', mul_assoc] at hd
          exact (mul_dvd_mul_iff_left hp.ne_zero).mp this
        obtain ⟨i, hi, e, he, rfl⟩ := dvd_prime_pow_mul p m hp a d' hd'
        exact ⟨i + 1, by omega, e, he, by rw [pow_succ']; ring⟩
      · have hcop : Nat.Coprime d (p ^ (a + 1)) :=
          Nat.Coprime.pow_right (a + 1) (hp.coprime_iff_not_dvd.mpr hpd).symm
        have hdm : d ∣ m := hcop.dvd_of_dvd_mul_left hd
        exact ⟨0, Nat.zero_le _, d, hdm, by simp⟩

lemma divisors_card_prime_pow_mul_le (p a m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    (p ^ a * m).divisors.card ≤ (a + 1) * m.divisors.card := by
  have hsub : (p ^ a * m).divisors ⊆
      (Finset.range (a + 1)).biUnion (fun i => m.divisors.image (fun e => p ^ i * e)) := by
    intro d hd
    have hddvd : d ∣ p ^ a * m := (Nat.mem_divisors.mp hd).1
    obtain ⟨i, hi, e, hem, rfl⟩ := dvd_prime_pow_mul p m hp a d hddvd
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨e, Nat.mem_divisors.mpr ⟨hem, hm⟩, rfl⟩⟩
  calc (p ^ a * m).divisors.card
      ≤ ((Finset.range (a + 1)).biUnion
          (fun i => m.divisors.image (fun e => p ^ i * e))).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (a + 1), (m.divisors.image (fun e => p ^ i * e)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (a + 1), m.divisors.card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = (a + 1) * m.divisors.card := by simp

lemma extract_prime_pow (p : ℕ) (hp : p.Prime) :
    ∀ (n : ℕ), 0 < n → ∃ a m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ n = p ^ a * m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      by_cases hpd : p ∣ n
      · obtain ⟨n', rfl⟩ := hpd
        have hn'_pos : 0 < n' := Nat.pos_of_mul_pos_left hn
        have hlt : n' < p * n' := by
          have := hp.two_le; nlinarith
        obtain ⟨a, m, hm_pos, hm_ndvd, heq⟩ := ih n' hlt hn'_pos
        exact ⟨a + 1, m, hm_pos, hm_ndvd, by rw [heq, pow_succ']; ring⟩
      · exact ⟨0, n, hn, hpd, by simp⟩

lemma pow4_step (p a : ℕ) (hp : 17 ≤ p) : (a + 1) ^ 4 ≤ p ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
      by_cases ha : a = 0
      · subst ha; norm_num; omega
      · have hstep : (a + 2) ^ 4 ≤ 17 * (a + 1) ^ 4 := by
          obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          have : 17 * (b + 1 + 1) ^ 4 = (b + 1 + 2) ^ 4 +
              (16 * b ^ 4 + 124 * b ^ 3 + 354 * b ^ 2 + 436 * b + 191) := by ring
          omega
        calc (a + 2) ^ 4
            ≤ 17 * (a + 1) ^ 4 := hstep
          _ ≤ p * (a + 1) ^ 4 := Nat.mul_le_mul_right _ hp
          _ ≤ p * p ^ a := Nat.mul_le_mul_left p ih
          _ = p ^ (a + 1) := by rw [pow_succ']

lemma pow4_step_from (p M a0 : ℕ)
    (hbase : ∀ a : ℕ, a ≤ a0 → (a + 1) ^ 4 ≤ M * p ^ a)
    (hstep : ∀ a : ℕ, a0 ≤ a → (a + 2) ^ 4 ≤ p * (a + 1) ^ 4) :
    ∀ a : ℕ, (a + 1) ^ 4 ≤ M * p ^ a := by
  intro a
  induction a with
  | zero => exact hbase 0 (Nat.zero_le _)
  | succ a ih =>
      by_cases hle : a + 1 ≤ a0
      · exact hbase (a + 1) hle
      · have hge : a0 ≤ a := by omega
        calc (a + 2) ^ 4
            ≤ p * (a + 1) ^ 4 := hstep a hge
          _ ≤ p * (M * p ^ a) := Nat.mul_le_mul_left p ih
          _ = M * p ^ (a + 1) := by rw [pow_succ']; ring

lemma divisors_card_pow4_le_17 :
    ∀ (n : ℕ), 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → 17 ≤ p) → n.divisors.card ^ 4 ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn hrough
      by_cases h1 : n = 1
      · subst h1; decide
      · set p := n.minFac
        have hp : p.Prime := Nat.minFac_prime h1
        have hp17 : 17 ≤ p := hrough p hp (Nat.minFac_dvd n)
        obtain ⟨a, m, hm_pos, hm_ndvd, heq⟩ := extract_prime_pow p hp n hn
        have ha_pos : 1 ≤ a := by
          by_contra h0
          have ha0 : a = 0 := by omega
          subst ha0; simp at heq; subst heq
          exact hm_ndvd (Nat.minFac_dvd n)
        have hm_lt : m < n := by
          rw [heq]
          have : 2 ≤ p ^ a := by
            calc 2 ≤ p := hp.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_pos
          nlinarith
        have hm_rough : ∀ q : ℕ, q.Prime → q ∣ m → 17 ≤ q := fun q hq hqm =>
          hrough q hq (dvd_trans hqm ⟨p ^ a, by linarith⟩)
        have ihm := ih m hm_lt hm_pos hm_rough
        have hcard : n.divisors.card ≤ (a + 1) * m.divisors.card := by
          rw [heq]
          exact divisors_card_prime_pow_mul_le p a m hp (Nat.ne_of_gt hm_pos)
        calc n.divisors.card ^ 4
            ≤ ((a + 1) * m.divisors.card) ^ 4 := Nat.pow_le_pow_left hcard 4
          _ = (a + 1) ^ 4 * m.divisors.card ^ 4 := by ring
          _ ≤ p ^ a * m := Nat.mul_le_mul (pow4_step p a hp17) ihm
          _ = n := heq.symm

lemma peel_step (p M C : ℕ) (hp : p.Prime)
    (hM : ∀ a : ℕ, (a + 1) ^ 4 ≤ M * p ^ a)
    (hrest : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → p < q) →
      m.divisors.card ^ 4 ≤ C * m) :
    ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) →
      n.divisors.card ^ 4 ≤ (M * C) * n := by
  intro n hn hge
  obtain ⟨a, m, hm_pos, hm_ndvd, heq⟩ := extract_prime_pow p hp n hn
  have hm_gt : ∀ q : ℕ, q.Prime → q ∣ m → p < q := by
    intro q hq hqm
    have hqp : p ≤ q := hge q hq (dvd_trans hqm ⟨p ^ a, by linarith⟩)
    have hne : q ≠ p := by intro h; subst h; exact hm_ndvd hqm
    omega
  have ihm := hrest m hm_pos hm_gt
  have hcard : n.divisors.card ≤ (a + 1) * m.divisors.card := by
    rw [heq]
    exact divisors_card_prime_pow_mul_le p a m hp (Nat.ne_of_gt hm_pos)
  calc n.divisors.card ^ 4
      ≤ ((a + 1) * m.divisors.card) ^ 4 := Nat.pow_le_pow_left hcard 4
    _ = (a + 1) ^ 4 * m.divisors.card ^ 4 := by ring
    _ ≤ (M * p ^ a) * (C * m) := Nat.mul_le_mul (hM a) ihm
    _ = (M * C) * (p ^ a * m) := by ring
    _ = (M * C) * n := by rw [← heq]

lemma divisors_card_pow4_le (n : ℕ) (hn : 0 < n) :
    n.divisors.card ^ 4 ≤ 19680 * n := by
  have h13 : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → 13 ≤ q) →
      m.divisors.card ^ 4 ≤ (2 * 1) * m :=
    peel_step 13 2 1 (by decide)
      (pow4_step_from 13 2 1
        (fun a ha => by rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> norm_num)
        (fun a ha => by
          obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          have : 13 * (b + 1 + 1) ^ 4 = (b + 1 + 2) ^ 4 +
              (12 * b ^ 4 + 92 * b ^ 3 + 258 * b ^ 2 + 308 * b + 127) := by ring
          omega))
      (fun m hm hgt => by
        rw [one_mul]
        apply divisors_card_pow4_le_17 m hm
        intro q hq hqm
        have h14 : 14 ≤ q := by have := hgt q hq hqm; omega
        have h14n : q ≠ 14 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 14) hq
        have h15n : q ≠ 15 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 15) hq
        have h16n : q ≠ 16 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 16) hq
        omega)
  have h11 : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → 11 ≤ q) →
      m.divisors.card ^ 4 ≤ (2 * 2) * m :=
    peel_step 11 2 2 (by decide)
      (pow4_step_from 11 2 1
        (fun a ha => by rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> norm_num)
        (fun a ha => by
          obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          have : 11 * (b + 1 + 1) ^ 4 = (b + 1 + 2) ^ 4 +
              (10 * b ^ 4 + 76 * b ^ 3 + 210 * b ^ 2 + 244 * b + 95) := by ring
          omega))
      (fun m hm hgt => by
        have := h13 m hm (fun q hq hqm => by
          have h12 : 12 ≤ q := by have := hgt q hq hqm; omega
          have h12n : q ≠ 12 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 12) hq
          omega)
        linarith)
  have h7 : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → 7 ≤ q) →
      m.divisors.card ^ 4 ≤ (3 * 4) * m :=
    peel_step 7 3 4 (by decide)
      (pow4_step_from 7 3 1
        (fun a ha => by rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> norm_num)
        (fun a ha => by
          obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          have : 7 * (b + 1 + 1) ^ 4 = (b + 1 + 2) ^ 4 +
              (6 * b ^ 4 + 44 * b ^ 3 + 114 * b ^ 2 + 116 * b + 31) := by ring
          omega))
      (fun m hm hgt => by
        have := h11 m hm (fun q hq hqm => by
          have h8 : 8 ≤ q := by have := hgt q hq hqm; omega
          have h8n : q ≠ 8 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 8) hq
          have h9n : q ≠ 9 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 9) hq
          have h10n : q ≠ 10 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 10) hq
          omega)
        linarith)
  have h5 : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → 5 ≤ q) →
      m.divisors.card ^ 4 ≤ (4 * 12) * m :=
    peel_step 5 4 12 (by decide)
      (pow4_step_from 5 4 2
        (fun a ha => by
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
          have : 5 * (b + 2 + 1) ^ 4 = (b + 2 + 2) ^ 4 +
              (4 * b ^ 4 + 44 * b ^ 3 + 174 * b ^ 2 + 284 * b + 149) := by ring
          omega))
      (fun m hm hgt => by
        have := h7 m hm (fun q hq hqm => by
          have h6 : 6 ≤ q := by have := hgt q hq hqm; omega
          have h6n : q ≠ 6 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 6) hq
          omega)
        linarith)
  have h3 : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → 3 ≤ q) →
      m.divisors.card ^ 4 ≤ (10 * 48) * m :=
    peel_step 3 10 48 (by decide)
      (pow4_step_from 3 10 3
        (fun a ha => by
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num)
        (fun a ha => by
          obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
          have : 3 * (b + 3 + 1) ^ 4 = (b + 3 + 2) ^ 4 +
              (2 * b ^ 4 + 28 * b ^ 3 + 138 * b ^ 2 + 268 * b + 143) := by ring
          omega))
      (fun m hm hgt => by
        have := h5 m hm (fun q hq hqm => by
          have h4 : 4 ≤ q := by have := hgt q hq hqm; omega
          have h4n : q ≠ 4 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 4) hq
          omega)
        linarith)
  have h2 := peel_step 2 41 480 (by decide)
    (pow4_step_from 2 41 5
      (fun a ha => by
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (fun a ha => by
        obtain ⟨b, rfl⟩ : ∃ b, a = b + 5 := ⟨a - 5, by omega⟩
        have : 2 * (b + 5 + 1) ^ 4 = (b + 5 + 2) ^ 4 +
            (b ^ 4 + 20 * b ^ 3 + 138 * b ^ 2 + 356 * b + 191) := by ring
        omega))
    (fun m hm hgt => by
      have := h3 m hm (fun q hq hqm => by have := hgt q hq hqm; omega)
      linarith)
  have := h2 n hn (fun q hq _ => hq.two_le)
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2
  dsimp only [OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1.H4]
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  constructor
  · intro K hK5 hK15 n hn
    by_cases hs1 : n < 10 ^ (K - 4)
    · by_cases hn0 : n = 0
      · subst hn0
        unfold OMA.S_oeis_a093811.digitProductSum
        simp
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
        have hpow_le : 10 ^ (K - 4) ≤ 10 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
        have hlt11 : n < 10 ^ 11 := lt_of_lt_of_le hs1 hpow_le
        have hdc4 : n.divisors.card ^ 4 < 7614 ^ 4 := by
          have := divisors_card_pow4_le n hpos
          have hnum : 19680 * 10 ^ 11 < 7614 ^ 4 := by norm_num
          nlinarith
        have hdc : n.divisors.card < 7614 := by
          by_contra hge
          have : 7614 ^ 4 ≤ n.divisors.card ^ 4 := Nat.pow_le_pow_left (by omega) 4
          omega
        have hsum_le : OMA.S_oeis_a093811.digitProductSum n ≤ n.divisors.card * 9 ^ (K - 4) := by
          unfold OMA.S_oeis_a093811.digitProductSum
          calc ∑ d ∈ n.divisors, (Nat.digits 10 d).prod
              ≤ ∑ _d ∈ n.divisors, 9 ^ (K - 4) := by
                apply Finset.sum_le_sum
                intro d hd
                apply dp_le_pow9 (K - 4) d
                have hdle : d ≤ n := Nat.le_of_dvd hpos (Nat.mem_divisors.mp hd).1
                exact lt_of_le_of_lt hdle hs1
            _ = n.divisors.card * 9 ^ (K - 4) := by simp
        have h9eq : 9 ^ K = 6561 * 9 ^ (K - 4) := by
          conv_lhs => rw [show K = (K - 4) + 4 by omega, pow_add]
          ring
        have h9pos : 0 < 9 ^ (K - 4) := pow_pos (by omega) _
        calc 81 * OMA.S_oeis_a093811.digitProductSum n
            ≤ 81 * (n.divisors.card * 9 ^ (K - 4)) := Nat.mul_le_mul_left 81 hsum_le
          _ < 81 * (7614 * 9 ^ (K - 4)) := by nlinarith
          _ = 94 * (6561 * 9 ^ (K - 4)) := by ring
          _ = 94 * 9 ^ K := by rw [← h9eq]
    · by_cases hs2 : n < 10 ^ (K - 2)
      · exact h1 K hK5 hK15 n (by omega) hs2
      · exact h2 K hK5 hK15 n (by omega) hn
  · intro K n hK8 hK15 hlo hhi
    have hpos : 0 < n := by
      have : 10 ^ 7 ≤ 10 ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hltK : n < 10 ^ K := by omega
    have hpow_le : 10 ^ K ≤ 10 ^ 15 := Nat.pow_le_pow_right (by omega) hK15
    have hlt15 : n < 10 ^ 15 := lt_of_lt_of_le hltK hpow_le
    have hdc4 : n.divisors.card ^ 4 < 95659 ^ 4 := by
      have := divisors_card_pow4_le n hpos
      have hnum : 19680 * 10 ^ 15 < 95659 ^ 4 := by norm_num
      nlinarith
    have hdc : n.divisors.card < 95659 := by
      by_contra hge
      have : 95659 ^ 4 ≤ n.divisors.card ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
    have hp10_7 : 10 ^ K = 10 ^ 7 * 10 ^ (K - 7) := by
      conv_lhs => rw [show K = 7 + (K - 7) by omega, pow_add]
    have htail_le :
        (∑ q ∈ n.divisors with 10 ^ 7 ≤ q, (Nat.digits 10 (n / q)).prod) ≤
          n.divisors.card * 9 ^ (K - 7) := by
      calc (∑ q ∈ n.divisors with 10 ^ 7 ≤ q, (Nat.digits 10 (n / q)).prod)
          ≤ ∑ _q ∈ (n.divisors.filter (fun q => 10 ^ 7 ≤ q)), 9 ^ (K - 7) := by
            apply Finset.sum_le_sum
            intro q hq
            have hqge : 10 ^ 7 ≤ q := (Finset.mem_filter.mp hq).2
            apply dp_le_pow9 (K - 7) (n / q)
            apply Nat.div_lt_of_lt_mul
            nlinarith [pow_pos (by omega : 0 < 10) (K - 7)]
        _ = (n.divisors.filter (fun q => 10 ^ 7 ≤ q)).card * 9 ^ (K - 7) := by simp
        _ ≤ n.divisors.card * 9 ^ (K - 7) :=
            Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have hrate20 : 20 ≤ (if n % 20 = 18 then 20
        else if n % 40 = 28 ∨ n % 40 = 36 then 26 else 81) := by
      split_ifs <;> omega
    have h9eq : 9 ^ K = 9 ^ 7 * 9 ^ (K - 7) := by
      conv_lhs => rw [show K = 7 + (K - 7) by omega, pow_add]
    have h9pos : 0 < 9 ^ (K - 7) := pow_pos (by omega) _
    calc 1000 * (∑ q ∈ n.divisors with 10 ^ 7 ≤ q, (Nat.digits 10 (n / q)).prod)
        ≤ 1000 * (n.divisors.card * 9 ^ (K - 7)) := Nat.mul_le_mul_left 1000 htail_le
      _ < 1000 * (95659 * 9 ^ (K - 7)) := by nlinarith
      _ = (1000 * 95659) * 9 ^ (K - 7) := by ring
      _ < (20 * 9 ^ 7) * 9 ^ (K - 7) := by
          have : 1000 * 95659 < 20 * 9 ^ 7 := by norm_num
          nlinarith
      _ ≤ (if n % 20 = 18 then 20 else if n % 40 = 28 ∨ n % 40 = 36 then 26 else 81) *
            (9 ^ 7 * 9 ^ (K - 7)) := by nlinarith
      _ = (if n % 20 = 18 then 20 else if n % 40 = 28 ∨ n % 40 = 36 then 26 else 81) * 9 ^ K := by
          rw [← h9eq]

end OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1
