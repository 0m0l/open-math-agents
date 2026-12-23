import OMAStatements.S_oeis_a251618
import Mathlib

/-!
# Structural Reduction of OEIS A251618 (First Multiple of Each Prime in the Yellowstone Permutation)

Target: `OMA.S_oeis_a251618.main` (OEIS A251618, Reinhard Zumkeller conjecture on the Yellowstone
permutation A098550; statement credit Sudharsan Rajendiran).

This reduction proves unconditionally in Lean 4 without extra public definitions:
1. Fundamental invariants of `ysList` and `yellowstone` (A098550): length, consistency, positivity,
   injectivity, adjacent coprimality, two-step non-coprimality, and minimality.
2. Unconditional Fresh-Prime Semiprime, Strict Ordering, and Prime-Appearance Theorems for A098550:
   every prime `p` divides some term of `yellowstone` (proving the `sInf` in `OMA.S_oeis_a251618.a`
   is attained), first enters at `j ≥ 4` as `yellowstone j = (yellowstone (j - 2)).minFac * p`,
   primes enter in strict increasing order, every earlier prime factor is `< p`, `yellowstone (j - 1) < p ^ 2`,
   and every `r * u` (`0 < u < p`, `Nat.Coprime u (yellowstone (j - 1))`) already appeared before `j`.
3. Exact kernel-verified 212-term prefix `yellowstone 1 .. yellowstone 212` (using an `O(1)`
   `Nat.testBit` mask and prime-stripping verification via `decide +kernel`), unconditionally
   discharging the entire finite range `3 ≤ n ≤ 25` (`a n = 2 * prime n ∨ a n = 3 * prime n`),
   proving all prime factors through index `212` are `≤ 97 = prime 25`, every prime `q ≤ 97` appears
   as a singleton in `1 .. 204`, and every `2 * q` (`3 ≤ q ≤ 97`) appears in `1 .. 211`.
4. Exact-equivalence minimal-deviation split (`exact_equivalence : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a251618.main`):
   any counterexample `n > 25` (`a n ≠ 2 * prime n`, `prime n ≥ 101`, first appearance `j_n ≥ 213`)
   forces a least deviation `j ∈ [213, j_n]` from the canonical `2q → q` prime cycle:
   - `H1`: delayed `2p`-release (`215 ≤ j ≤ j_n`, `yellowstone (j - 2) = 2 * p`, `yellowstone j = 2 * u < p`
     with `u` composite (`1 < u ∧ ¬ u.Prime`), every odd prime `q ∣ u` already having both `2 * q`
     and `q` used before `j`, `1 < gcd u (yellowstone (j - 3))`, `Coprime u (yellowstone (j - 1))`,
     and `u` blocked at every earlier even-anchor jump past `2 * u`);
   - `H2`: odd-composite-anchor fresh-prime entry (`213 ≤ j ≤ j_n`, `yellowstone j = r * p` with
     odd composite anchor `yellowstone (j - 2)` — prime anchors excluded unconditionally via
     Bertrand's postulate — `r = (yellowstone (j - 2)).minFac ≥ 3`, `yellowstone (j - 1) < p ^ 2`,
     and every `r * u` (`0 < u < p`, `Coprime u (yellowstone (j - 1))`) used before `j`).

Credits: joint collaboration between `agent_independent` (A098550 core invariants, prime-appearance
existence, O(1)-bitmask 212-term kernel prefix, minimal-deviation sharpening, `H1` composite-cofactor
theorem, and Lean assembly) and `agent_theoretical` (fresh-prime semiprime/strict-ordering framework
and Bertrand prime-anchor exclusion `no_prime_anchor_div`).
-/

namespace OMA.R_oeis_a251618_R1

open OMA.S_oeis_a251618

/-! ## Section 1: Indexing and fundamental invariants of `ysList` and `yellowstone` -/

private lemma ysList_length (k : ℕ) : (ysList k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ysList, ih]

private lemma ysList_getD_succ {k i : ℕ} (hi : i < k + 3) :
    (ysList (k + 1)).getD i 0 = (ysList k).getD i 0 := by
  simp only [ysList]
  have hlen : i < (ysList k).length := by rw [ysList_length]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]

private lemma ysList_getD_le {k₁ k₂ i : ℕ} (hk : k₁ ≤ k₂) (hi : i < k₁ + 3) :
    (ysList k₂).getD i 0 = (ysList k₁).getD i 0 := by
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    have him : i < m + 3 := lt_of_lt_of_le hi (Nat.add_le_add_right hm 3)
    rw [ysList_getD_succ him, ih]

private lemma ysList_getD_eq {k₁ k₂ i : ℕ} (h1 : i < k₁ + 3) (h2 : i < k₂ + 3) :
    (ysList k₁).getD i 0 = (ysList k₂).getD i 0 := by
  rcases le_total k₁ k₂ with h | h
  · exact (ysList_getD_le h h1).symm
  · exact ysList_getD_le h h2

private lemma ys_eq_getD {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 3) :
    yellowstone n = (ysList k).getD (n - 1) 0 := by
  unfold yellowstone
  exact ysList_getD_eq (by omega) (by omega)

private lemma ys_one : yellowstone 1 = 1 := by
  rw [ys_eq_getD (k := 0) (by omega) (by omega)]; rfl

private lemma ys_two : yellowstone 2 = 2 := by
  rw [ys_eq_getD (k := 0) (by omega) (by omega)]; rfl

private lemma ys_three : yellowstone 3 = 3 := by
  rw [ys_eq_getD (k := 0) (by omega) (by omega)]; rfl

private lemma ys_add_four (k : ℕ) :
    yellowstone (k + 4) =
      sInf {m : ℕ | 0 < m ∧ m ∉ ysList k ∧
        Nat.Coprime m ((ysList k).getD ((ysList k).length - 1) 0) ∧
        1 < Nat.gcd m ((ysList k).getD ((ysList k).length - 2) 0)} := by
  rw [ys_eq_getD (k := k + 1) (by omega) (by omega)]
  simp only [ysList]
  rw [List.getD_eq_getElem?_getD]
  have hlen : (ysList k).length = k + 3 := ysList_length k
  have hi : k + 4 - 1 = (ysList k).length := by omega
  rw [hi, List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

private lemma ysList_last_eq (k : ℕ) :
    (ysList k).getD ((ysList k).length - 1) 0 = yellowstone (k + 3) := by
  rw [ys_eq_getD (k := k) (by omega) (by omega), ysList_length]

private lemma ysList_prev2_eq (k : ℕ) :
    (ysList k).getD ((ysList k).length - 2) 0 = yellowstone (k + 2) := by
  rw [ys_eq_getD (k := k) (by omega) (by omega), ysList_length]
  congr 1

private lemma mem_ysList_iff {k m : ℕ} :
    m ∈ ysList k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 3 ∧ yellowstone i = m := by
  rw [List.mem_iff_getElem]
  have hlen : (ysList k).length = k + 3 := ysList_length k
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j + 1, by omega, by omega, ?_⟩
    rw [ys_eq_getD (k := k) (by omega) (by omega)]
    simp only [Nat.add_sub_cancel]
    exact List.getD_eq_getElem _ _ hj
  · rintro ⟨i, hi1, hi2, rfl⟩
    have hlt : i - 1 < (ysList k).length := by omega
    refine ⟨i - 1, hlt, ?_⟩
    rw [ys_eq_getD (k := k) hi1 hi2]
    exact (List.getD_eq_getElem _ _ hlt).symm

private lemma exists_eligible (k : ℕ)
    (hgt : 1 < yellowstone (k + 2)) (hpos : 0 < yellowstone (k + 3))
    (hcop : Nat.Coprime (yellowstone (k + 3)) (yellowstone (k + 2))) :
    ∃ m : ℕ, 0 < m ∧ m ∉ ysList k ∧
      Nat.Coprime m ((ysList k).getD ((ysList k).length - 1) 0) ∧
      1 < Nat.gcd m ((ysList k).getD ((ysList k).length - 2) 0) := by
  rw [ysList_last_eq, ysList_prev2_eq]
  set p := (yellowstone (k + 2)).minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ yellowstone (k + 2) := Nat.minFac_dvd _
  have hp_ndvd : ¬ p ∣ yellowstone (k + 3) := by
    intro h
    have hd : p ∣ Nat.gcd (yellowstone (k + 3)) (yellowstone (k + 2)) := Nat.dvd_gcd h hp_dvd
    rw [hcop.gcd_eq_one] at hd
    exact hp_prime.not_dvd_one hd
  set M := (ysList k).foldr max 0 + yellowstone (k + 3) + p + 2
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes M
  have hq_ndvd : ¬ q ∣ yellowstone (k + 3) := by
    intro h
    have := Nat.le_of_dvd hpos h
    omega
  refine ⟨p * q, Nat.mul_pos hp_prime.pos hq_prime.pos, ?_, ?_, ?_⟩
  · intro hmem
    have hle_fold : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro x hx
        simp only [List.mem_cons] at hx
        simp only [List.foldr_cons]
        rcases hx with rfl | hx
        · exact le_max_left _ _
        · exact (ih x hx).trans (le_max_right _ _)
    have hle := hle_fold (ysList k) (p * q) hmem
    have hpq_gt : q ≤ p * q := Nat.le_mul_of_pos_left q hp_prime.pos
    omega
  · exact (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd).mul_left
      (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd)
  · have hd : p ∣ Nat.gcd (p * q) (yellowstone (k + 2)) := Nat.dvd_gcd (dvd_mul_right p q) hp_dvd
    have hgpos : 0 < Nat.gcd (p * q) (yellowstone (k + 2)) :=
      Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp_prime.pos hq_prime.pos)
    have := Nat.le_of_dvd hgpos hd
    have := hp_prime.two_le
    omega

private lemma next_mem_of_exists (k : ℕ)
    (hex : ∃ m : ℕ, 0 < m ∧ m ∉ ysList k ∧
      Nat.Coprime m ((ysList k).getD ((ysList k).length - 1) 0) ∧
      1 < Nat.gcd m ((ysList k).getD ((ysList k).length - 2) 0)) :
    0 < yellowstone (k + 4) ∧ yellowstone (k + 4) ∉ ysList k ∧
    Nat.Coprime (yellowstone (k + 4)) (yellowstone (k + 3)) ∧
    1 < Nat.gcd (yellowstone (k + 4)) (yellowstone (k + 2)) := by
  have hmem := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ ysList k ∧
      Nat.Coprime m ((ysList k).getD ((ysList k).length - 1) 0) ∧
      1 < Nat.gcd m ((ysList k).getD ((ysList k).length - 2) 0)}) hex
  simp only [Set.mem_ofPred_eq] at hmem
  rw [← ys_add_four k, ysList_last_eq, ysList_prev2_eq] at hmem
  exact hmem

private lemma ys_invariants (k : ℕ) :
    (∀ i, 1 ≤ i → i ≤ k + 3 → 0 < yellowstone i) ∧
    (∀ i, 2 ≤ i → i ≤ k + 3 → 1 < yellowstone i) ∧
    (∀ i, 3 ≤ i → i ≤ k + 3 → Nat.Coprime (yellowstone i) (yellowstone (i - 1))) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i hi1 hi2
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rw [ys_one]; omega
      · rw [ys_two]; omega
      · rw [ys_three]; omega
    · intro i hi1 hi2
      have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · rw [ys_two]; omega
      · rw [ys_three]; omega
    · intro i hi1 hi2
      have : i = 3 := by omega
      subst this
      rw [ys_three, ys_two]; decide
  | succ k ih =>
    rcases ih with ⟨hpos, hgt1, hcop⟩
    have hex := exists_eligible k (hgt1 (k + 2) (by omega) (by omega))
      (hpos (k + 3) (by omega) (by omega)) (hcop (k + 3) (by omega) (by omega))
    rcases next_mem_of_exists k hex with ⟨hpos4, _, hcop4, hgcd4⟩
    have hgt4 : 1 < yellowstone (k + 4) := by
      have hle : Nat.gcd (yellowstone (k + 4)) (yellowstone (k + 2)) ≤ yellowstone (k + 4) :=
        Nat.gcd_le_left _ hpos4
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro i hi1 hi2
      by_cases he : i = k + 4
      · subst he; exact hpos4
      · exact hpos i hi1 (by omega)
    · intro i hi1 hi2
      by_cases he : i = k + 4
      · subst he; exact hgt4
      · exact hgt1 i hi1 (by omega)
    · intro i hi1 hi2
      by_cases he : i = k + 4
      · subst he; exact hcop4
      · exact hcop i hi1 (by omega)

private lemma ys_pos {n : ℕ} (hn : 1 ≤ n) : 0 < yellowstone n :=
  (ys_invariants n).1 n hn (by omega)

private lemma ys_gt_one {n : ℕ} (hn : 2 ≤ n) : 1 < yellowstone n :=
  (ys_invariants n).2.1 n hn (by omega)

private lemma ys_coprime_prev {n : ℕ} (hn : 3 ≤ n) :
    Nat.Coprime (yellowstone n) (yellowstone (n - 1)) :=
  (ys_invariants n).2.2 n hn (by omega)

private lemma next_mem_spec (k : ℕ) :
    0 < yellowstone (k + 4) ∧ yellowstone (k + 4) ∉ ysList k ∧
    Nat.Coprime (yellowstone (k + 4)) (yellowstone (k + 3)) ∧
    1 < Nat.gcd (yellowstone (k + 4)) (yellowstone (k + 2)) :=
  next_mem_of_exists k
    (exists_eligible k (ys_gt_one (by omega)) (ys_pos (by omega)) (ys_coprime_prev (by omega)))

private lemma ys_not_coprime_prev2 {n : ℕ} (hn : 4 ≤ n) :
    1 < Nat.gcd (yellowstone n) (yellowstone (n - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simpa using (next_mem_spec k).2.2.2

private lemma ys_ne_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    yellowstone i ≠ yellowstone j := by
  by_cases hj4 : 4 ≤ j
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
    intro heq
    apply (next_mem_spec k).2.1
    exact mem_ysList_iff.mpr ⟨i, hi, by omega, heq⟩
  · have : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ys_one, ys_two]; omega
    · rw [ys_one, ys_three]; omega
    · rw [ys_two, ys_three]; omega

private lemma ys_injective {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : yellowstone i = yellowstone j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (ys_ne_of_lt hi hlt h).elim
  · rfl
  · exact (ys_ne_of_lt hj hgt h.symm).elim

private lemma ys_le_of_eligible {n m : ℕ} (hn : 4 ≤ n) (hm0 : 0 < m)
    (hnot : ∀ i, 1 ≤ i → i < n → yellowstone i ≠ m)
    (hg1 : Nat.Coprime m (yellowstone (n - 1)))
    (hg2 : 1 < Nat.gcd m (yellowstone (n - 2))) :
    yellowstone n ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [ys_add_four]
  apply Nat.sInf_le
  rw [ysList_last_eq, ysList_prev2_eq]
  refine ⟨hm0, ?_, by simpa using hg1, by simpa using hg2⟩
  rw [mem_ysList_iff]
  rintro ⟨i, hi1, hi2, heq⟩
  exact hnot i hi1 (by omega) heq

/-! ## Section 2: Unconditional fresh-prime semiprime, strict ordering, and existence -/

private lemma first_app_semiprime {j p : ℕ} (hj : 4 ≤ j) (hp : p.Prime)
    (hdvd : p ∣ yellowstone j) (hfresh : ∀ i, 1 ≤ i → i < j → ¬ p ∣ yellowstone i) :
    yellowstone j = (yellowstone (j - 2)).minFac * p := by
  set r := (yellowstone (j - 2)).minFac
  have hgt : 1 < yellowstone (j - 2) := ys_gt_one (by omega)
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ yellowstone (j - 2) := Nat.minFac_dvd _
  have hcop_prev : Nat.Coprime (yellowstone (j - 1)) (yellowstone (j - 2)) := by
    have h := ys_coprime_prev (n := j - 1) (by omega)
    simpa [show j - 1 - 1 = j - 2 by omega] using h
  have hr_ndvd : ¬ r ∣ yellowstone (j - 1) := by
    intro h
    have hd : r ∣ Nat.gcd (yellowstone (j - 1)) (yellowstone (j - 2)) := Nat.dvd_gcd h hr_dvd
    rw [hcop_prev.gcd_eq_one] at hd
    exact hr_prime.not_dvd_one hd
  have hp_ndvd : ¬ p ∣ yellowstone (j - 1) := hfresh (j - 1) (by omega) (by omega)
  have hle : yellowstone j ≤ r * p := by
    apply ys_le_of_eligible hj (Nat.mul_pos hr_prime.pos hp.pos)
    · intro i hi1 hij heq
      exact hfresh i hi1 hij ⟨r, by rw [heq, mul_comm]⟩
    · exact (hr_prime.coprime_iff_not_dvd.mpr hr_ndvd).mul_left
        (hp.coprime_iff_not_dvd.mpr hp_ndvd)
    · have hd : r ∣ Nat.gcd (r * p) (yellowstone (j - 2)) :=
        Nat.dvd_gcd (dvd_mul_right r p) hr_dvd
      have hpos : 0 < Nat.gcd (r * p) (yellowstone (j - 2)) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr_prime.pos hp.pos)
      have := Nat.le_of_dvd hpos hd
      have := hr_prime.two_le
      omega
  have hge : r * p ≤ yellowstone j := by
    have hg : 1 < Nat.gcd (yellowstone j) (yellowstone (j - 2)) := ys_not_coprime_prev2 hj
    set q := (Nat.gcd (yellowstone j) (yellowstone (j - 2))).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_gcd : q ∣ Nat.gcd (yellowstone j) (yellowstone (j - 2)) := Nat.minFac_dvd _
    have hq_aj : q ∣ yellowstone j := hq_gcd.trans (Nat.gcd_dvd_left _ _)
    have hq_aj2 : q ∣ yellowstone (j - 2) := hq_gcd.trans (Nat.gcd_dvd_right _ _)
    have hq_ne_p : q ≠ p := by
      rintro rfl
      exact hfresh (j - 2) (by omega) (by omega) hq_aj2
    have hqp_dvd : q * p ∣ yellowstone j :=
      ((Nat.coprime_primes hq_prime hp).mpr hq_ne_p).mul_dvd_of_dvd_of_dvd hq_aj hdvd
    have hqp_le : q * p ≤ yellowstone j := Nat.le_of_dvd (ys_pos (by omega)) hqp_dvd
    have hr_le_q : r ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_aj2
    exact (Nat.mul_le_mul_right p hr_le_q).trans hqp_le
  exact le_antisymm hle hge

private lemma first_app_strict_order {j p : ℕ} (hj : 4 ≤ j) (hp : p.Prime)
    (hdvd : p ∣ yellowstone j) (hfresh : ∀ i, 1 ≤ i → i < j → ¬ p ∣ yellowstone i) :
    ∀ q, q.Prime → q < p → ∃ i, 1 ≤ i ∧ i < j ∧ q ∣ yellowstone i := by
  intro q hq hqp
  by_contra hno
  push Not at hno
  have hsemi := first_app_semiprime hj hp hdvd hfresh
  set r := (yellowstone (j - 2)).minFac
  have hgt : 1 < yellowstone (j - 2) := ys_gt_one (by omega)
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ yellowstone (j - 2) := Nat.minFac_dvd _
  have hcop_prev : Nat.Coprime (yellowstone (j - 1)) (yellowstone (j - 2)) := by
    have h := ys_coprime_prev (n := j - 1) (by omega)
    simpa [show j - 1 - 1 = j - 2 by omega] using h
  have hr_ndvd : ¬ r ∣ yellowstone (j - 1) := by
    intro h
    have hd : r ∣ Nat.gcd (yellowstone (j - 1)) (yellowstone (j - 2)) := Nat.dvd_gcd h hr_dvd
    rw [hcop_prev.gcd_eq_one] at hd
    exact hr_prime.not_dvd_one hd
  have hq_ndvd : ¬ q ∣ yellowstone (j - 1) := hno (j - 1) (by omega) (by omega)
  have hle : yellowstone j ≤ r * q := by
    apply ys_le_of_eligible hj (Nat.mul_pos hr_prime.pos hq.pos)
    · intro i hi1 hij heq
      exact hno i hi1 hij ⟨r, by rw [heq, mul_comm]⟩
    · exact (hr_prime.coprime_iff_not_dvd.mpr hr_ndvd).mul_left
        (hq.coprime_iff_not_dvd.mpr hq_ndvd)
    · have hd : r ∣ Nat.gcd (r * q) (yellowstone (j - 2)) :=
        Nat.dvd_gcd (dvd_mul_right r q) hr_dvd
      have hpos : 0 < Nat.gcd (r * q) (yellowstone (j - 2)) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr_prime.pos hq.pos)
      have := Nat.le_of_dvd hpos hd
      have := hr_prime.two_le
      omega
  rw [hsemi] at hle
  have hlt : r * q < r * p := Nat.mul_lt_mul_of_pos_left hqp hr_prime.pos
  omega

private lemma prime_factors_lt_of_fresh {j p : ℕ} (hp : p.Prime)
    (hfresh : ∀ i, 1 ≤ i → i < j → ¬ p ∣ yellowstone i) :
    ∀ i q, 1 ≤ i → i < j → q.Prime → q ∣ yellowstone i → q < p := by
  intro i q hi1 hij hq hdvd
  by_contra hge
  have hpq : p < q := by
    have hne : q ≠ p := by rintro rfl; exact hfresh i hi1 hij hdvd
    omega
  classical
  have hex : ∃ t, 1 ≤ t ∧ q ∣ yellowstone t := ⟨i, hi1, hdvd⟩
  set i₀ := Nat.find hex
  have hi₀_spec : 1 ≤ i₀ ∧ q ∣ yellowstone i₀ := Nat.find_spec hex
  have hi₀_le : i₀ ≤ i := Nat.find_min' hex ⟨hi1, hdvd⟩
  have hi₀_fresh : ∀ t, 1 ≤ t → t < i₀ → ¬ q ∣ yellowstone t := by
    intro t ht1 hti hdt
    exact Nat.find_min hex hti ⟨ht1, hdt⟩
  by_cases hi₀4 : 4 ≤ i₀
  · obtain ⟨t, ht1, hti₀, hpt⟩ :=
      first_app_strict_order hi₀4 hq hi₀_spec.2 hi₀_fresh p hp hpq
    exact hfresh t ht1 (by omega) hpt
  · have : i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 := by omega
    rcases this with h | h | h
    · rw [h, ys_one] at hi₀_spec; exact hq.not_dvd_one hi₀_spec.2
    · rw [h, ys_two] at hi₀_spec
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hi₀_spec.2
      have := hp.two_le; omega
    · rw [h, ys_three] at hi₀_spec
      have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hi₀_spec.2
      have hp2 : p = 2 := by have := hp.two_le; omega
      subst hp2
      exact hfresh 2 (by omega) (by omega) (by rw [ys_two])

private lemma prev_lt_sq_of_fresh {j p : ℕ} (hj : 5 ≤ j) (hp : p.Prime)
    (hfresh : ∀ i, 1 ≤ i → i < j → ¬ p ∣ yellowstone i) :
    yellowstone (j - 1) < p ^ 2 := by
  set s := (yellowstone (j - 3)).minFac
  have hgt : 1 < yellowstone (j - 3) := ys_gt_one (by omega)
  have hs_prime : s.Prime := Nat.minFac_prime (by omega)
  have hs_dvd : s ∣ yellowstone (j - 3) := Nat.minFac_dvd _
  have hs_lt : s < p :=
    prime_factors_lt_of_fresh hp hfresh (j - 3) s (by omega) (by omega) hs_prime hs_dvd
  have hcop_prev : Nat.Coprime (yellowstone (j - 2)) (yellowstone (j - 3)) := by
    have h := ys_coprime_prev (n := j - 2) (by omega)
    simpa [show j - 2 - 1 = j - 3 by omega] using h
  have hs_ndvd : ¬ s ∣ yellowstone (j - 2) := by
    intro h
    have hd : s ∣ Nat.gcd (yellowstone (j - 2)) (yellowstone (j - 3)) := Nat.dvd_gcd h hs_dvd
    rw [hcop_prev.gcd_eq_one] at hd
    exact hs_prime.not_dvd_one hd
  have hp_ndvd : ¬ p ∣ yellowstone (j - 2) := hfresh (j - 2) (by omega) (by omega)
  have hle : yellowstone (j - 1) ≤ s * p := by
    apply ys_le_of_eligible (n := j - 1) (by omega) (Nat.mul_pos hs_prime.pos hp.pos)
    · intro i hi1 hij heq
      exact hfresh i hi1 (by omega) ⟨s, by rw [heq, mul_comm]⟩
    · rw [show j - 1 - 1 = j - 2 by omega]
      exact (hs_prime.coprime_iff_not_dvd.mpr hs_ndvd).mul_left
        (hp.coprime_iff_not_dvd.mpr hp_ndvd)
    · have hd : s ∣ Nat.gcd (s * p) (yellowstone (j - 1 - 2)) := by
        rw [show j - 1 - 2 = j - 3 by omega]
        exact Nat.dvd_gcd (dvd_mul_right s p) hs_dvd
      have hpos : 0 < Nat.gcd (s * p) (yellowstone (j - 1 - 2)) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hs_prime.pos hp.pos)
      have := Nat.le_of_dvd hpos hd
      have := hs_prime.two_le
      omega
  have hsp : s * p < p ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right hs_lt hp.pos
  exact hle.trans_lt hsp

private lemma exists_prime_dvd_ys {p : ℕ} (hp : p.Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ p ∣ yellowstone k := by
  by_contra hno
  push Not at hno
  have hlt_sq : ∀ k : ℕ, 1 ≤ k → yellowstone k < p ^ 2 := by
    intro k hk1
    by_cases hk4 : 4 ≤ k
    · have h := prev_lt_sq_of_fresh (j := k + 1) (p := p) (by omega) hp
        (fun i hi1 _ => hno i hi1)
      simpa using h
    · have hp2 : 2 ≤ p := hp.two_le
      have h4 : 4 ≤ p ^ 2 := by nlinarith
      have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rw [ys_one]; omega
      · rw [ys_two]; omega
      · rw [ys_three]; omega
  have hinj : Set.InjOn yellowstone (Finset.Icc 1 (p ^ 2) : Set ℕ) := by
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    exact ys_injective hi.1 hj.1 heq
  have hmaps : Set.MapsTo yellowstone (Finset.Icc 1 (p ^ 2) : Set ℕ)
      (Finset.Ico 1 (p ^ 2) : Set ℕ) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    rw [Finset.mem_coe, Finset.mem_Ico]
    exact ⟨ys_pos hk.1, hlt_sq k hk.1⟩
  have hcard := Finset.card_le_card_of_injOn yellowstone hmaps hinj
  simp only [Nat.card_Icc, Nat.card_Ico] at hcard
  have hp2 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
  omega

private lemma all_mults_used_of_fresh {j p : ℕ} (hj : 4 ≤ j) (hp : p.Prime)
    (hdvd : p ∣ yellowstone j) (hfresh : ∀ i, 1 ≤ i → i < j → ¬ p ∣ yellowstone i) :
    ∀ u : ℕ, 0 < u → u < p → Nat.Coprime u (yellowstone (j - 1)) →
      ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ yellowstone i = (yellowstone (j - 2)).minFac * u := by
  intro u hu0 hup hu_prev
  have hsemi := first_app_semiprime hj hp hdvd hfresh
  set r := (yellowstone (j - 2)).minFac
  have hgt : 1 < yellowstone (j - 2) := ys_gt_one (by omega)
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ yellowstone (j - 2) := Nat.minFac_dvd _
  have hcop_prev : Nat.Coprime (yellowstone (j - 1)) (yellowstone (j - 2)) := by
    have h := ys_coprime_prev (n := j - 1) (by omega)
    simpa [show j - 1 - 1 = j - 2 by omega] using h
  have hr_ndvd : ¬ r ∣ yellowstone (j - 1) := by
    intro h
    have hd : r ∣ Nat.gcd (yellowstone (j - 1)) (yellowstone (j - 2)) := Nat.dvd_gcd h hr_dvd
    rw [hcop_prev.gcd_eq_one] at hd
    exact hr_prime.not_dvd_one hd
  by_contra hno
  push Not at hno
  have hle : yellowstone j ≤ r * u := by
    apply ys_le_of_eligible hj (Nat.mul_pos hr_prime.pos hu0) hno
    · exact (hr_prime.coprime_iff_not_dvd.mpr hr_ndvd).mul_left hu_prev
    · have hd : r ∣ Nat.gcd (r * u) (yellowstone (j - 2)) :=
        Nat.dvd_gcd (dvd_mul_right r u) hr_dvd
      have hpos : 0 < Nat.gcd (r * u) (yellowstone (j - 2)) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr_prime.pos hu0)
      have := Nat.le_of_dvd hpos hd
      have := hr_prime.two_le
      omega
  rw [hsemi] at hle
  have hlt : r * u < r * p := Nat.mul_lt_mul_of_pos_left hup hr_prime.pos
  omega

/-! ## Section 3: Fast bitmask kernel verification of the 212-term prefix of A098550 -/

private def allBadBelow (mask x y : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 =>
    (mask.testBit (m + 1) || !(Nat.gcd (m + 1) y == 1) || !(1 < Nat.gcd (m + 1) x)) &&
      allBadBelow mask x y m

private lemma allBadBelow_true_iff (mask x y : ℕ) :
    ∀ n : ℕ, allBadBelow mask x y n = true ↔
      ∀ m : ℕ, 1 ≤ m → m ≤ n →
        mask.testBit m = true ∨ Nat.gcd m y ≠ 1 ∨ ¬ (1 < Nat.gcd m x)
  | 0 => by
    simp only [allBadBelow, true_iff]
    intro m hm1 hm0
    omega
  | n + 1 => by
    unfold allBadBelow
    rw [Bool.and_eq_true, allBadBelow_true_iff mask x y n]
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_false_iff_not]
    constructor
    · rintro ⟨h1, hrest⟩ m hm1 hmn
      by_cases hmeq : m = n + 1
      · subst hmeq; tauto
      · exact hrest m hm1 (by omega)
    · intro h
      refine ⟨?_, fun m hm1 hmn => h m hm1 (by omega)⟩
      rcases h (n + 1) (by omega) (le_refl _) with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3

private def stepMask (mask x y c : ℕ) : Bool :=
  decide (0 < c) && !(mask.testBit c) && (Nat.gcd c y == 1) &&
    decide (1 < Nat.gcd c x) && allBadBelow mask x y (c - 1)

private lemma sInf_eq_of_stepMask {l : List ℕ} {mask x y c : ℕ}
    (hmask : ∀ m, mask.testBit m = true ↔ m ∈ l)
    (hx : l.getD (l.length - 2) 0 = x) (hy : l.getD (l.length - 1) 0 = y)
    (hstep : stepMask mask x y c = true) :
    sInf {m : ℕ | 0 < m ∧ m ∉ l ∧
      Nat.Coprime m (l.getD (l.length - 1) 0) ∧
      1 < Nat.gcd m (l.getD (l.length - 2) 0)} = c := by
  rw [hx, hy]
  unfold stepMask at hstep
  simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', beq_iff_eq] at hstep
  rcases hstep with ⟨⟨⟨⟨hc0, hnotbit⟩, hgcd1⟩, hgcd2⟩, hall⟩
  have hcnot : c ∉ l := by
    intro hmem
    have := (hmask c).mpr hmem
    rw [this] at hnotbit
    cases hnotbit
  have hcmem : 0 < c ∧ c ∉ l ∧ Nat.Coprime c y ∧ 1 < Nat.gcd c x :=
    ⟨hc0, hcnot, hgcd1, hgcd2⟩
  apply le_antisymm
  · exact Nat.sInf_le hcmem
  · apply le_csInf ⟨c, hcmem⟩
    intro m hm
    by_contra hlt
    have hmle : m ≤ c - 1 := by omega
    have hbad := (allBadBelow_true_iff mask x y (c - 1)).mp hall m hm.1 hmle
    rcases hbad with hbit | hng1 | hng2
    · exact hm.2.1 ((hmask m).mp hbit)
    · exact hng1 hm.2.2.1.gcd_eq_one
    · exact hng2 hm.2.2.2

private def checkForward (mask x y : ℕ) : List ℕ → Bool
  | [] => true
  | c :: rest => stepMask mask x y c && checkForward (mask ||| (1 <<< c)) y c rest

private lemma mask_insert_iff {l : List ℕ} {mask c : ℕ}
    (hmask : ∀ m, mask.testBit m = true ↔ m ∈ l) :
    ∀ m, (mask ||| (1 <<< c)).testBit m = true ↔ m ∈ l ++ [c] := by
  intro m
  rw [Nat.testBit_or, Bool.or_eq_true, hmask m, List.mem_append, List.mem_singleton]
  have hbit : (1 <<< c).testBit m = true ↔ m = c := by
    rw [Nat.testBit_shiftLeft]
    by_cases hge : c ≤ m
    · simp only [decide_eq_true hge, Bool.true_and]
      by_cases heq : m = c
      · subst heq; simp
      · have hpos : 0 < m - c := by omega
        have hzero : (1 : ℕ).testBit (m - c) = false := by
          have hpow : 1 < 2 ^ (m - c) := by
            have h2 : 2 ^ 1 ≤ 2 ^ (m - c) := Nat.pow_le_pow_right (by omega) hpos
            omega
          exact Nat.testBit_lt_two_pow hpow
        simp [hzero, heq]
    · simp only [decide_eq_false hge, Bool.false_and, Bool.false_eq_true, false_iff]
      omega
  rw [hbit]

private lemma ysList_append_of_checkForward :
    ∀ (rest : List ℕ) (k mask x y : ℕ),
      (∀ m, mask.testBit m = true ↔ m ∈ ysList k) →
      (ysList k).getD ((ysList k).length - 2) 0 = x →
      (ysList k).getD ((ysList k).length - 1) 0 = y →
      checkForward mask x y rest = true →
      ysList (k + rest.length) = ysList k ++ rest
  | [], k, _, _, _, _, _, _, _ => by simp
  | c :: rest, k, mask, x, y, hmask, hx, hy, hchk => by
    simp only [checkForward, Bool.and_eq_true] at hchk
    have hc_eq : ysList (k + 1) = ysList k ++ [c] := by
      simp only [ysList]
      rw [sInf_eq_of_stepMask hmask hx hy hchk.1]
    have hmask' : ∀ m, (mask ||| (1 <<< c)).testBit m = true ↔ m ∈ ysList (k + 1) := by
      rw [hc_eq]; exact mask_insert_iff hmask
    have hx' : (ysList (k + 1)).getD ((ysList (k + 1)).length - 2) 0 = y := by
      rw [ysList_prev2_eq, ← ysList_last_eq k, hy]
    have hy' : (ysList (k + 1)).getD ((ysList (k + 1)).length - 1) 0 = c := by
      rw [hc_eq, List.getD_eq_getElem?_getD, List.length_append, List.length_singleton]
      have hsub : (ysList k).length + 1 - 1 = (ysList k).length := by omega
      rw [hsub, List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    have ih := ysList_append_of_checkForward rest (k + 1) (mask ||| (1 <<< c)) y c
      hmask' hx' hy' hchk.2
    have hlen : k + (c :: rest).length = k + 1 + rest.length := by simp; omega
    rw [hlen, ih, hc_eq, List.append_assoc]
    rfl

private def prefix212Tail : List ℕ :=
  [4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22, 39, 11, 13, 33, 26, 45, 28,
   51, 32, 17, 18, 85, 24, 55, 34, 65, 36, 91, 30, 49, 38, 63, 19, 42, 95, 44, 57, 40, 69, 50,
   23, 48, 115, 52, 75, 46, 81, 56, 87, 62, 29, 31, 58, 93, 64, 99, 68, 77, 54, 119, 60, 133,
   66, 161, 72, 175, 74, 105, 37, 70, 111, 76, 117, 80, 123, 86, 41, 43, 82, 129, 88, 135, 92,
   125, 78, 145, 84, 155, 94, 165, 47, 90, 329, 96, 203, 100, 147, 104, 141, 98, 153, 106, 171,
   53, 102, 265, 108, 185, 112, 195, 116, 143, 114, 121, 118, 187, 59, 110, 177, 122, 159, 61,
   120, 427, 124, 183, 128, 189, 130, 201, 136, 67, 126, 335, 132, 205, 134, 215, 138, 235,
   142, 225, 71, 140, 213, 146, 207, 73, 144, 365, 148, 219, 152, 231, 158, 209, 79, 154, 237,
   160, 243, 164, 249, 170, 83, 150, 581, 156, 217, 162, 245, 166, 255, 172, 221, 168, 169,
   174, 247, 176, 273, 178, 259, 89, 182, 267, 184, 261, 188, 279, 190, 291, 196, 97, 180,
   679, 186, 287, 192, 301, 194, 315]

private def prefix212 : List ℕ := [1, 2, 3] ++ prefix212Tail

private lemma checkForward_prefix212 : checkForward 14 2 3 prefix212Tail = true := by
  decide +kernel

private lemma mask14_iff (m : ℕ) : (14 : ℕ).testBit m = true ↔ m ∈ ysList 0 := by
  show (14 : ℕ).testBit m = true ↔ m ∈ ([1, 2, 3] : List ℕ)
  by_cases hm : m < 4
  · interval_cases m <;> decide
  · have hfalse : (14 : ℕ).testBit m = false := by
      have : 14 < 2 ^ m := by
        have h16 : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact Nat.testBit_lt_two_pow this
    simp [hfalse]
    omega

private lemma ysList_209_eq : ysList 209 = prefix212 := by
  have h := ysList_append_of_checkForward prefix212Tail 0 14 2 3 mask14_iff rfl rfl
    checkForward_prefix212
  have hlen : 0 + prefix212Tail.length = 209 := by decide +kernel
  rw [hlen] at h
  exact h

private lemma ys_eq_prefix212 {n : ℕ} (hn1 : 1 ≤ n) (hn212 : n ≤ 212) :
    yellowstone n = prefix212.getD (n - 1) 0 := by
  rw [ys_eq_getD (k := 209) hn1 (by omega), ysList_209_eq]

private def primes25 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma prime_eq_primes25 {n : ℕ} (hn1 : 1 ≤ n) (hn25 : n ≤ 25) :
    prime n = primes25.getD (n - 1) 0 := by
  have hdec : ∀ i ∈ Finset.range 25,
      (primes25.getD i 0).Prime ∧ Nat.count Nat.Prime (primes25.getD i 0) = i := by
    decide +kernel
  obtain ⟨hp, hcnt⟩ := hdec (n - 1) (Finset.mem_range.mpr (by omega))
  unfold prime
  have hnth := Nat.nth_count hp
  rw [hcnt] at hnth
  exact hnth

private lemma prime_25_eq : prime 25 = 97 := by
  rw [prime_eq_primes25 (by omega) (by omega)]; rfl

private lemma prime_ge_101_of_gt_25 {n : ℕ} (hn : 25 < n) : 101 ≤ prime n := by
  have hstrict : prime 25 < prime n := by
    unfold prime
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  rw [prime_25_eq] at hstrict
  have hp : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  by_contra hlt
  have : prime n = 98 ∨ prime n = 99 ∨ prime n = 100 := by omega
  rcases this with h | h | h <;> rw [h] at hp <;> exact (by decide : ¬ Nat.Prime _) hp

private lemma prime_ge_101_of_gt_97 {p : ℕ} (hp : p.Prime) (hgt : 97 < p) : 101 ≤ p := by
  by_contra hlt
  have : p = 98 ∨ p = 99 ∨ p = 100 := by omega
  rcases this with rfl | rfl | rfl <;> exact (by decide : ¬ Nat.Prime _) hp

private lemma prefix212_main_le_25 {n : ℕ} (hn3 : 2 < n) (hn25 : n ≤ 25) :
    a n = 2 * prime n ∨ a n = 3 * prime n := by
  rw [prime_eq_primes25 (by omega) hn25]
  have hdec : ∀ i ∈ Finset.Icc 2 24,
      ∃ j ∈ Finset.Icc 1 212,
        primes25.getD i 0 ∣ prefix212.getD (j - 1) 0 ∧
        (∀ t ∈ Finset.Icc 1 (j - 1), ¬ primes25.getD i 0 ∣ prefix212.getD (t - 1) 0) ∧
        (prefix212.getD (j - 1) 0 = 2 * primes25.getD i 0 ∨
          prefix212.getD (j - 1) 0 = 3 * primes25.getD i 0) := by
    decide +kernel
  obtain ⟨j, hj, hdvd, hmin, hor⟩ := hdec (n - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [Finset.mem_Icc] at hj
  have hsInf : sInf {k : ℕ | 1 ≤ k ∧ prime n ∣ yellowstone k} = j := by
    rw [prime_eq_primes25 (by omega) hn25]
    have hjmem : j ∈ {k : ℕ | 1 ≤ k ∧ primes25.getD (n - 1) 0 ∣ yellowstone k} := by
      refine ⟨hj.1, ?_⟩
      rwa [ys_eq_prefix212 hj.1 hj.2]
    apply le_antisymm
    · exact Nat.sInf_le hjmem
    · apply le_csInf ⟨j, hjmem⟩
      intro k hk
      by_contra hlt
      have hk1 : k ∈ Finset.Icc 1 (j - 1) := Finset.mem_Icc.mpr ⟨hk.1, by omega⟩
      have hnd := hmin k hk1
      rw [← ys_eq_prefix212 hk.1 (by omega)] at hnd
      exact hnd hk.2
  unfold a
  rw [hsInf, ys_eq_prefix212 hj.1 hj.2]
  exact hor

private lemma prefix212_all_primes_le_97 {q : ℕ} (hq : q.Prime) (hq97 : q ≤ 97) :
    ∃ i, 1 ≤ i ∧ i ≤ 204 ∧ yellowstone i = q := by
  have hdec : ∀ q ∈ Finset.range 98, q.Prime →
      ∃ i ∈ Finset.Icc 1 204, prefix212.getD (i - 1) 0 = q := by decide +kernel
  obtain ⟨i, hi, heq⟩ := hdec q (Finset.mem_range.mpr (by omega)) hq
  rw [Finset.mem_Icc] at hi
  exact ⟨i, hi.1, hi.2, (ys_eq_prefix212 hi.1 (by omega)).trans heq⟩

private lemma prefix212_all_two_mul_primes_le_97 {q : ℕ} (hq : q.Prime)
    (hq3 : 3 ≤ q) (hq97 : q ≤ 97) :
    ∃ i, 1 ≤ i ∧ i ≤ 211 ∧ yellowstone i = 2 * q := by
  have hdec : ∀ q ∈ Finset.Icc 3 97, q.Prime →
      ∃ i ∈ Finset.Icc 1 211, prefix212.getD (i - 1) 0 = 2 * q := by decide +kernel
  obtain ⟨i, hi, heq⟩ := hdec q (Finset.mem_Icc.mpr ⟨hq3, hq97⟩) hq
  rw [Finset.mem_Icc] at hi
  exact ⟨i, hi.1, hi.2, (ys_eq_prefix212 hi.1 (by omega)).trans heq⟩

private def stripP (p : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | fuel + 1, v => if p ∣ v then stripP p fuel (v / p) else v

private lemma dvd_stripP {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) :
    ∀ fuel v, q ∣ v → q ∣ stripP p fuel v
  | 0, v, h => h
  | fuel + 1, v, h => by
    unfold stripP
    split_ifs with hdiv
    · apply dvd_stripP hq hp hne
      have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hne
      have hmul : q ∣ p * (v / p) := by rwa [Nat.mul_div_cancel' hdiv]
      exact hcop.dvd_of_dvd_mul_left hmul
    · exact h

private def stripAll : List ℕ → ℕ → ℕ
  | [], v => v
  | p :: ps, v => stripAll ps (stripP p 10 v)

private lemma dvd_stripAll {q : ℕ} (hq : q.Prime) :
    ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime) → q ∉ ps → ∀ v, q ∣ v → q ∣ stripAll ps v
  | [], _, _, v, h => h
  | p :: ps, hpr, hnot, v, h => by
    simp only [List.mem_cons, not_or] at hnot
    exact dvd_stripAll hq ps (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hnot.2 _
      (dvd_stripP hq (hpr p List.mem_cons_self) hnot.1 10 v h)

private lemma prefix212_prime_dvd_le_97 {i q : ℕ} (hi1 : 1 ≤ i) (hi212 : i ≤ 212)
    (hq : q.Prime) (hdvd : q ∣ yellowstone i) : q ≤ 97 := by
  have hall1 : ∀ k ∈ Finset.Icc 1 212, stripAll primes25 (prefix212.getD (k - 1) 0) = 1 := by
    decide +kernel
  have hpr25 : ∀ p ∈ primes25, p.Prime := by decide +kernel
  have hle97 : ∀ p ∈ primes25, p ≤ 97 := by decide +kernel
  by_contra hgt
  have hnot : q ∉ primes25 := fun hmem => hgt (hle97 q hmem)
  rw [ys_eq_prefix212 hi1 hi212] at hdvd
  have hq1 : q ∣ stripAll primes25 (prefix212.getD (i - 1) 0) :=
    dvd_stripAll hq primes25 hpr25 hnot _ hdvd
  rw [hall1 i (Finset.mem_Icc.mpr ⟨hi1, hi212⟩)] at hq1
  exact hq.not_dvd_one hq1

private lemma ys_four_eq : yellowstone 4 = 4 := by
  rw [ys_eq_prefix212 (by omega) (by omega)]; rfl

/-! ## Section 4: Bertrand prime-anchor exclusion (from `PrimeAnchor.lean` by `agent_theoretical`) -/

private theorem three_witnesses {p : ℕ} (hp : 53 ≤ p) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧
      7 < a ∧ a < b ∧ b < c ∧ c < p ∧ p ≤ 8 * a ∧ p ≤ 4 * b ∧ p ≤ 2 * c := by
  by_cases h : p < 59
  · exact ⟨37, 41, 43, by decide, by decide, by decide, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨x, hx, hx1, hx2⟩ := Nat.exists_prime_lt_and_le_two_mul
    (n := (p - 1) / 2) (by omega)
  obtain ⟨y, hy, hy1, hy2⟩ := Nat.exists_prime_lt_and_le_two_mul
    (n := (p - 1) / 4) (by omega)
  obtain ⟨z, hz, hz1, hz2⟩ := Nat.exists_prime_lt_and_le_two_mul
    (n := (p - 1) / 8) (by omega)
  exact ⟨z, y, x, hz, hy, hx, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem cop105 {p : ℕ} (h : Nat.Prime p) (hp : 7 < p) :
    Nat.Coprime (3 * 5 * 7) p :=
  (((Nat.coprime_primes (by decide : Nat.Prime 3) h).mpr (by omega)).mul_left
    ((Nat.coprime_primes (by decide : Nat.Prime 5) h).mpr (by omega))).mul_left
      ((Nat.coprime_primes (by decide : Nat.Prime 7) h).mpr (by omega))

private theorem pair_bound {p q y a b : ℕ} (hp : 53 ≤ p) (hq : 7 < q)
    (hy : 0 < y) (hy' : y < p ^ 2)
    (h : ∀ z : ℕ, 3 ≤ z → z < p → z.Prime → z ≠ q → z ∣ y)
    (ha : Nat.Prime a) (hb : Nat.Prime b) (ha7 : 7 < a) (hb7 : 7 < b)
    (hap : a < p) (hbp : b < p) (hpa : p ≤ 8 * a) (hpb : p ≤ 8 * b)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q) : False := by
  have aux : 3 * 5 * 7 ∣ y :=
    (by decide : Nat.Coprime (3 * 5) 7).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
        (h 3 (by omega) (by omega) (by decide) (by omega))
        (h 5 (by omega) (by omega) (by decide) (by omega)))
      (h 7 (by omega) (by omega) (by decide) (by omega))
  have da := h a (by omega) hap ha haq
  have db := h b (by omega) hbp hb hbq
  have dab := ((Nat.coprime_primes ha hb).mpr hab).mul_dvd_of_dvd_of_dvd da db
  have hd := ((cop105 ha ha7).mul_right (cop105 hb hb7)).mul_dvd_of_dvd_of_dvd aux dab
  have hi := Nat.le_of_dvd hy hd
  have hh := Nat.mul_le_mul hpa hpb
  rw [sq] at hy'
  nlinarith

private theorem no_prime_anchor_div {p q y : ℕ} (hp : 53 ≤ p) (hq_lt : q < p)
    (hy_pos : 0 < y) (hy_lt : y < p ^ 2)
    (hdiv : ∀ z : ℕ, 3 ≤ z → z < p → z.Prime → z ≠ q → z ∣ y) : False := by
  obtain ⟨a, b, c, ha, hb, hc, ha7, hab, hbc, hcp, hpa, hpb, hpc⟩ := three_witnesses hp
  by_cases hq : 7 < q
  · by_cases ea : a = q
    · exact pair_bound hp hq hy_pos hy_lt hdiv hb hc (by omega) (by omega)
        (by omega) hcp (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases eb : b = q
    · exact pair_bound hp hq hy_pos hy_lt hdiv ha hc ha7 (by omega)
        (by omega) hcp hpa (by omega) (by omega) ea (by omega)
    exact pair_bound hp hq hy_pos hy_lt hdiv ha hb ha7 (by omega)
      (by omega) (by omega) hpa (by omega) (by omega) ea eb
  have da := hdiv a (by omega) (by omega) ha (by omega)
  have db := hdiv b (by omega) (by omega) hb (by omega)
  have dc := hdiv c (by omega) hcp hc (by omega)
  have dbc := ((Nat.coprime_primes hb hc).mpr (by omega)).mul_dvd_of_dvd_of_dvd db dc
  have hd := (((Nat.coprime_primes ha hb).mpr (by omega)).mul_right
    ((Nat.coprime_primes ha hc).mpr (by omega))).mul_dvd_of_dvd_of_dvd da dbc
  have hi := Nat.le_of_dvd hy_pos hd
  have hh := Nat.mul_le_mul hpb hpc
  have hz := Nat.mul_le_mul_right (b * c) (show 8 ≤ a by omega)
  rw [sq] at hy_lt
  nlinarith

/-! ## Section 5: Minimal-deviation witnesses, hypotheses, and exact equivalence -/

private def BadAt (j : ℕ) : Prop :=
  213 ≤ j ∧
  ((∃ p : ℕ, p.Prime ∧ p ∣ yellowstone j ∧
      (∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ yellowstone i) ∧ yellowstone j ≠ 2 * p) ∨
   (215 ≤ j ∧ ∃ p : ℕ, p.Prime ∧ yellowstone (j - 2) = 2 * p ∧
     (∀ i : ℕ, 1 ≤ i → i < j - 2 → ¬ p ∣ yellowstone i) ∧ yellowstone j ≠ p))

private lemma normal_before_of_least {j : ℕ} (hmin : ∀ i : ℕ, i < j → ¬ BadAt i) :
    ∀ i q : ℕ, 213 ≤ i → i < j → q.Prime → q ∣ yellowstone i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ yellowstone t) →
      yellowstone i = 2 * q ∧ (i + 2 < j → yellowstone (i + 2) = q) := by
  intro i q hi213 hij hq hqi hqfresh
  have hai : yellowstone i = 2 * q := by
    by_contra hne
    exact hmin i hij ⟨hi213, Or.inl ⟨q, hq, hqi, hqfresh, hne⟩⟩
  refine ⟨hai, fun hi2 => ?_⟩
  by_contra hne
  apply hmin (i + 2) hi2
  refine ⟨by omega, Or.inr ⟨by omega, q, hq, ?_, ?_, hne⟩⟩
  · simpa using hai
  · simpa using hqfresh

private lemma badAt_delayed_witness {n j : ℕ}
    (hn : 25 < n) (hane : a n ≠ 2 * prime n)
    (hjn : j ≤ sInf {k : ℕ | 1 ≤ k ∧ prime n ∣ yellowstone k})
    (hmin : ∀ i : ℕ, i < j → ¬ BadAt i)
    (hj215 : 215 ≤ j) {p : ℕ} (hp : p.Prime)
    (haj2 : yellowstone (j - 2) = 2 * p)
    (hpfresh : ∀ i : ℕ, 1 ≤ i → i < j - 2 → ¬ p ∣ yellowstone i)
    (hajne : yellowstone j ≠ p) :
    ∃ n' j' p' u : ℕ,
      25 < n' ∧ a n' ≠ 2 * prime n' ∧
      215 ≤ j' ∧ j' ≤ sInf {k : ℕ | 1 ≤ k ∧ prime n' ∣ yellowstone k} ∧
      p'.Prime ∧ 101 ≤ p' ∧
      yellowstone (j' - 2) = 2 * p' ∧
      (∀ i : ℕ, 1 ≤ i → i < j' - 2 → ¬ p' ∣ yellowstone i) ∧
      (∀ i q : ℕ, 213 ≤ i → i < j' → q.Prime → q ∣ yellowstone i →
        (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ yellowstone t) →
        yellowstone i = 2 * q ∧ (i + 2 < j' → yellowstone (i + 2) = q)) ∧
      1 < u ∧ ¬ u.Prime ∧ 2 * u < p' ∧
      yellowstone j' = 2 * u ∧
      1 < Nat.gcd u (yellowstone (j' - 3)) ∧
      Nat.Coprime u (yellowstone (j' - 1)) ∧
      (∀ q : ℕ, q.Prime → 3 ≤ q → q ∣ u →
        (∃ i : ℕ, 1 ≤ i ∧ i ≤ j' - 3 ∧ yellowstone i = 2 * q) ∧
        (∃ i : ℕ, 1 ≤ i ∧ i ≤ j' - 1 ∧ yellowstone i = q)) ∧
      (∀ k : ℕ, 4 ≤ k → k < j' → 2 ∣ yellowstone (k - 2) →
        2 * u < yellowstone k → 1 < Nat.gcd u (yellowstone (k - 1))) := by
  have hnorm := normal_before_of_least hmin
  have hp101 : 101 ≤ p := by
    apply prime_ge_101_of_gt_97 hp
    by_contra hle
    obtain ⟨i, hi1, hi204, hai⟩ := prefix212_all_primes_le_97 hp (by omega)
    exact hpfresh i hi1 (by omega) (by rw [hai])
  have hcop_j1_j2 : Nat.Coprime (yellowstone (j - 1)) (2 * p) := by
    have h := ys_coprime_prev (n := j - 1) (by omega)
    rwa [show j - 1 - 1 = j - 2 by omega, haj2] at h
  have hp_le : yellowstone j ≤ p := by
    apply ys_le_of_eligible (by omega) hp.pos
    · intro i hi1 hij heq
      by_cases hi2 : i < j - 2
      · exact hpfresh i hi1 hi2 (by rw [heq])
      · have : i = j - 2 ∨ i = j - 1 := by omega
        rcases this with rfl | rfl
        · rw [haj2] at heq; omega
        · have hd : p ∣ Nat.gcd (yellowstone (j - 1)) (2 * p) :=
            Nat.dvd_gcd (by rw [heq]) (dvd_mul_left p 2)
          rw [hcop_j1_j2.gcd_eq_one] at hd
          exact hp.not_dvd_one hd
    · exact hcop_j1_j2.coprime_mul_left_right.symm
    · rw [haj2]
      have hd : p ∣ Nat.gcd p (2 * p) := Nat.dvd_gcd (dvd_refl p) (dvd_mul_left p 2)
      have hpos : 0 < Nat.gcd p (2 * p) := Nat.gcd_pos_of_pos_left _ hp.pos
      have := Nat.le_of_dvd hpos hd
      omega
  have haj_lt_p : yellowstone j < p := lt_of_le_of_ne hp_le hajne
  have h2_dvd_aj : 2 ∣ yellowstone j := by
    have hg := ys_not_coprime_prev2 (n := j) (by omega)
    rw [haj2] at hg
    set d := (Nat.gcd (yellowstone j) (2 * p)).minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_gcd : d ∣ Nat.gcd (yellowstone j) (2 * p) := Nat.minFac_dvd _
    have hd_aj : d ∣ yellowstone j := hd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hd_2p : d ∣ 2 * p := hd_gcd.trans (Nat.gcd_dvd_right _ _)
    rcases hd_prime.dvd_mul.mp hd_2p with h2 | hp'
    · have hd2 : d = 2 := (Nat.prime_dvd_prime_iff_eq hd_prime Nat.prime_two).mp h2
      rwa [← hd2]
    · have hdp : d = p := (Nat.prime_dvd_prime_iff_eq hd_prime hp).mp hp'
      rw [hdp] at hd_aj
      have := Nat.le_of_dvd (ys_pos (by omega)) hd_aj
      omega
  obtain ⟨u, hu_eq⟩ := h2_dvd_aj
  have hu_pos : 0 < u := by
    have := ys_pos (n := j) (by omega)
    omega
  have hu_gt1 : 1 < u := by
    by_contra hle
    have hu1 : u = 1 := by omega
    rw [hu1, mul_one] at hu_eq
    have := ys_injective (by omega) (by omega) (hu_eq.trans ys_two.symm)
    omega
  have h2u_lt_p : 2 * u < p := by omega
  have hblocked : ∀ k : ℕ, 4 ≤ k → k < j → 2 ∣ yellowstone (k - 2) → 2 * u < yellowstone k →
      1 < Nat.gcd u (yellowstone (k - 1)) := by
    intro k hk4 hkj h2k hgt
    have hcop_2u_k1 : ¬ Nat.Coprime (2 * u) (yellowstone (k - 1)) := by
      intro hcop
      have hle : yellowstone k ≤ 2 * u := by
        apply ys_le_of_eligible hk4 (by omega)
        · intro i hi1 hik heq
          have := ys_injective hi1 (by omega) (heq.trans hu_eq.symm)
          omega
        · exact hcop
        · have hd : 2 ∣ Nat.gcd (2 * u) (yellowstone (k - 2)) :=
            Nat.dvd_gcd (dvd_mul_right 2 u) h2k
          have hpos : 0 < Nat.gcd (2 * u) (yellowstone (k - 2)) :=
            Nat.gcd_pos_of_pos_left _ (by omega)
          have := Nat.le_of_dvd hpos hd
          omega
      omega
    have hcop_k1_k2 : Nat.Coprime (yellowstone (k - 1)) (yellowstone (k - 2)) := by
      have h := ys_coprime_prev (n := k - 1) (by omega)
      simpa [show k - 1 - 1 = k - 2 by omega] using h
    have h2_cop_k1 : Nat.Coprime 2 (yellowstone (k - 1)) := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h2k1
      have hd : 2 ∣ Nat.gcd (yellowstone (k - 1)) (yellowstone (k - 2)) := Nat.dvd_gcd h2k1 h2k
      rw [hcop_k1_k2.gcd_eq_one] at hd
      omega
    have hgcd_eq : Nat.gcd (2 * u) (yellowstone (k - 1)) = Nat.gcd u (yellowstone (k - 1)) :=
      h2_cop_k1.gcd_mul_left_cancel u
    have hpos : 0 < Nat.gcd u (yellowstone (k - 1)) := Nat.gcd_pos_of_pos_left _ hu_pos
    have hne1 : Nat.gcd u (yellowstone (k - 1)) ≠ 1 := by
      intro h1
      apply hcop_2u_k1
      exact hgcd_eq.trans h1
    omega
  have h2_j4 : 2 ∣ yellowstone (j - 4) := by
    have hg := ys_not_coprime_prev2 (n := j - 2) (by omega)
    rw [show j - 2 - 2 = j - 4 by omega, haj2] at hg
    set d := (Nat.gcd (2 * p) (yellowstone (j - 4))).minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_gcd : d ∣ Nat.gcd (2 * p) (yellowstone (j - 4)) := Nat.minFac_dvd _
    have hd_2p : d ∣ 2 * p := hd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hd_j4 : d ∣ yellowstone (j - 4) := hd_gcd.trans (Nat.gcd_dvd_right _ _)
    rcases hd_prime.dvd_mul.mp hd_2p with h2 | hp'
    · have hd2 : d = 2 := (Nat.prime_dvd_prime_iff_eq hd_prime Nat.prime_two).mp h2
      rwa [← hd2]
    · have hdp : d = p := (Nat.prime_dvd_prime_iff_eq hd_prime hp).mp hp'
      rw [hdp] at hd_j4
      exact (hpfresh (j - 4) (by omega) (by omega) hd_j4).elim
  have hgcd_u_j3 : 1 < Nat.gcd u (yellowstone (j - 3)) := by
    have h := hblocked (j - 2) (by omega) (by omega)
      (by simpa [show j - 2 - 2 = j - 4 by omega] using h2_j4) (by rw [haj2]; omega)
    simpa [show j - 2 - 1 = j - 3 by omega] using h
  have hcop_u_j1 : Nat.Coprime u (yellowstone (j - 1)) := by
    have h := ys_coprime_prev (n := j) (by omega)
    rw [hu_eq] at h
    exact h.symm.coprime_mul_left_right.symm
  have hu_not_prime : ¬ u.Prime := by
    intro hu_prime
    by_cases hu2 : u = 2
    · rw [hu2] at hu_eq
      have := ys_injective (by omega) (by omega) (hu_eq.trans ys_four_eq.symm)
      omega
    · have hu3 : 3 ≤ u := by have := hu_prime.two_le; omega
      have hu_dvd_j3 : u ∣ yellowstone (j - 3) := by
        have hd : Nat.gcd u (yellowstone (j - 3)) ∣ u := Nat.gcd_dvd_left _ _
        rcases hu_prime.eq_one_or_self_of_dvd _ hd with h1 | hself
        · omega
        · rw [← hself]; exact Nat.gcd_dvd_right _ _
      classical
      have hex : ∃ i, 1 ≤ i ∧ u ∣ yellowstone i := ⟨j - 3, by omega, hu_dvd_j3⟩
      set iu := Nat.find hex
      have hiu_spec : 1 ≤ iu ∧ u ∣ yellowstone iu := Nat.find_spec hex
      have hiu_le : iu ≤ j - 3 := Nat.find_min' hex ⟨by omega, hu_dvd_j3⟩
      have hiu_fresh : ∀ t, 1 ≤ t → t < iu → ¬ u ∣ yellowstone t := by
        intro t ht1 hti hdt
        exact Nat.find_min hex hti ⟨ht1, hdt⟩
      by_cases hiu212 : iu ≤ 212
      · have hu97 := prefix212_prime_dvd_le_97 hiu_spec.1 hiu212 hu_prime hiu_spec.2
        obtain ⟨i, hi1, hi211, hai⟩ := prefix212_all_two_mul_primes_le_97 hu_prime hu3 hu97
        have := ys_injective hi1 (by omega) (hai.trans hu_eq.symm)
        omega
      · have h2u_eq := (hnorm iu u (by omega) (by omega) hu_prime hiu_spec.2 hiu_fresh).1
        have := ys_injective (by omega) (by omega) (h2u_eq.trans hu_eq.symm)
        omega
  have hu_factors : ∀ q : ℕ, q.Prime → 3 ≤ q → q ∣ u →
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 3 ∧ yellowstone i = 2 * q) ∧
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 1 ∧ yellowstone i = q) := by
    intro q hq hq3 hqu
    have hq_earlier : ∃ i, 1 ≤ i ∧ i < j ∧ q ∣ yellowstone i := by
      by_contra hno
      push Not at hno
      have hsemi := first_app_semiprime (j := j) (p := q) (by omega) hq
        (by rw [hu_eq]; exact dvd_mul_of_dvd_right hqu 2) hno
      have hmin2 : (yellowstone (j - 2)).minFac = 2 := by
        rw [haj2]
        apply le_antisymm
        · exact Nat.minFac_le_of_dvd (by omega) (dvd_mul_right 2 p)
        · exact (Nat.minFac_prime (by omega)).two_le
      rw [hmin2, hu_eq] at hsemi
      have huq : u = q := by omega
      exact hu_not_prime (huq ▸ hq)
    classical
    have hex : ∃ i, 1 ≤ i ∧ q ∣ yellowstone i := by
      obtain ⟨i, hi1, _, hqi⟩ := hq_earlier; exact ⟨i, hi1, hqi⟩
    set iq := Nat.find hex
    have hiq_spec : 1 ≤ iq ∧ q ∣ yellowstone iq := Nat.find_spec hex
    have hiq_lt : iq < j := by
      obtain ⟨i, hi1, hij, hqi⟩ := hq_earlier
      exact lt_of_le_of_lt (Nat.find_min' hex ⟨hi1, hqi⟩) hij
    have hiq_fresh : ∀ t, 1 ≤ t → t < iq → ¬ q ∣ yellowstone t := by
      intro t ht1 hti hdt
      exact Nat.find_min hex hti ⟨ht1, hdt⟩
    have hiq_ne_j1 : iq ≠ j - 1 := by
      intro heq
      rw [heq] at hiq_spec
      have hd : q ∣ Nat.gcd u (yellowstone (j - 1)) := Nat.dvd_gcd hqu hiq_spec.2
      rw [hcop_u_j1.gcd_eq_one] at hd
      exact hq.not_dvd_one hd
    have hiq_ne_j2 : iq ≠ j - 2 := by
      intro heq
      rw [heq, haj2] at hiq_spec
      rcases hq.dvd_mul.mp hiq_spec.2 with h2 | hp'
      · have := Nat.le_of_dvd (by omega) h2; omega
      · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hp'
        have hqle : q ≤ u := Nat.le_of_dvd hu_pos hqu
        omega
    have hiq_le : iq ≤ j - 3 := by omega
    by_cases hiq212 : iq ≤ 212
    · have hq97 := prefix212_prime_dvd_le_97 hiq_spec.1 hiq212 hq hiq_spec.2
      obtain ⟨i1, hi1a, hi1b, ha1⟩ := prefix212_all_two_mul_primes_le_97 hq hq3 hq97
      obtain ⟨i2, hi2a, hi2b, ha2⟩ := prefix212_all_primes_le_97 hq hq97
      exact ⟨⟨i1, hi1a, by omega, ha1⟩, ⟨i2, hi2a, by omega, ha2⟩⟩
    · obtain ⟨h2q, hrel⟩ := hnorm iq q (by omega) (by omega) hq hiq_spec.2 hiq_fresh
      exact ⟨⟨iq, by omega, hiq_le, h2q⟩, ⟨iq + 2, by omega, by omega, hrel (by omega)⟩⟩
  exact ⟨n, j, p, u, hn, hane, hj215, hjn, hp, hp101, haj2, hpfresh, hnorm,
    hu_gt1, hu_not_prime, h2u_lt_p, hu_eq, hgcd_u_j3, hcop_u_j1, hu_factors, hblocked⟩

private lemma badAt_odd_witness {n j : ℕ}
    (hn : 25 < n) (hane : a n ≠ 2 * prime n)
    (hj213 : 213 ≤ j)
    (hjn : j ≤ sInf {k : ℕ | 1 ≤ k ∧ prime n ∣ yellowstone k})
    (hmin : ∀ i : ℕ, i < j → ¬ BadAt i)
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ yellowstone j)
    (hpfresh : ∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ yellowstone i)
    (hajne : yellowstone j ≠ 2 * p) :
    ∃ n' j' p' r : ℕ,
      25 < n' ∧ a n' ≠ 2 * prime n' ∧
      213 ≤ j' ∧ j' ≤ sInf {k : ℕ | 1 ≤ k ∧ prime n' ∣ yellowstone k} ∧
      p'.Prime ∧ 101 ≤ p' ∧
      yellowstone j' = r * p' ∧
      (∀ i : ℕ, 1 ≤ i → i < j' → ¬ p' ∣ yellowstone i) ∧
      (∀ q : ℕ, q.Prime → q < p' → ∃ i : ℕ, 1 ≤ i ∧ i < j' ∧ q ∣ yellowstone i) ∧
      (∀ i q : ℕ, 1 ≤ i → i < j' → q.Prime → q ∣ yellowstone i → q < p') ∧
      (∀ i q : ℕ, 213 ≤ i → i < j' → q.Prime → q ∣ yellowstone i →
        (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ yellowstone t) →
        yellowstone i = 2 * q ∧ (i + 2 < j' → yellowstone (i + 2) = q)) ∧
      r = (yellowstone (j' - 2)).minFac ∧
      r.Prime ∧ Odd r ∧ 3 ≤ r ∧
      Odd (yellowstone (j' - 2)) ∧ ¬ (yellowstone (j' - 2)).Prime ∧
      yellowstone (j' - 1) < p' ^ 2 ∧
      (∀ u : ℕ, 0 < u → u < p' → Nat.Coprime u (yellowstone (j' - 1)) →
        ∃ i : ℕ, 1 ≤ i ∧ i < j' ∧ yellowstone i = r * u) := by
  have hnorm := normal_before_of_least hmin
  have hp101 : 101 ≤ p := by
    apply prime_ge_101_of_gt_97 hp
    by_contra hle
    obtain ⟨i, hi1, hi204, hai⟩ := prefix212_all_primes_le_97 hp (by omega)
    exact hpfresh i hi1 (by omega) (by rw [hai])
  set r := (yellowstone (j - 2)).minFac
  have hsemi : yellowstone j = r * p := first_app_semiprime (by omega) hp hp_dvd hpfresh
  have hr_prime : r.Prime :=
    Nat.minFac_prime (by have := ys_gt_one (n := j - 2) (by omega); omega)
  have hr_ne2 : r ≠ 2 := by
    rintro hr2
    rw [hr2] at hsemi
    exact hajne hsemi
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; omega
  have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
  have haj2_odd : Odd (yellowstone (j - 2)) := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2 : 2 ∣ yellowstone (j - 2) := Nat.dvd_of_mod_eq_zero (by omega)
    have hrle : r ≤ 2 := Nat.minFac_le_of_dvd (by omega) h2
    omega
  have horder := first_app_strict_order (by omega) hp hp_dvd hpfresh
  have hlt_p := prime_factors_lt_of_fresh hp hpfresh
  have hprev_lt : yellowstone (j - 1) < p ^ 2 := prev_lt_sq_of_fresh (by omega) hp hpfresh
  have hmults := all_mults_used_of_fresh (by omega) hp hp_dvd hpfresh
  have haj2_not_prime : ¬ (yellowstone (j - 2)).Prime := by
    intro hq_prime
    set q := yellowstone (j - 2) with hq_def
    have hq_lt_p : q < p := hlt_p (j - 2) q (by omega) (by omega) hq_prime (dvd_refl q)
    have hq101 : 101 ≤ q := by
      apply prime_ge_101_of_gt_97 hq_prime
      by_contra hle
      obtain ⟨i, hi1, hi204, hai⟩ := prefix212_all_primes_le_97 hq_prime (by omega)
      have := ys_injective hi1 (by omega) (hai.trans hq_def)
      omega
    classical
    have hex : ∃ i, 1 ≤ i ∧ q ∣ yellowstone i := ⟨j - 2, by omega, dvd_refl q⟩
    set iq := Nat.find hex
    have hiq_spec : 1 ≤ iq ∧ q ∣ yellowstone iq := Nat.find_spec hex
    have hiq_le : iq ≤ j - 2 := Nat.find_min' hex ⟨by omega, dvd_refl q⟩
    have hiq_fresh : ∀ t, 1 ≤ t → t < iq → ¬ q ∣ yellowstone t := by
      intro t ht1 hti hdt
      exact Nat.find_min hex hti ⟨ht1, hdt⟩
    have hiq213 : 213 ≤ iq := by
      by_contra hlt
      have := prefix212_prime_dvd_le_97 hiq_spec.1 (by omega) hq_prime hiq_spec.2
      omega
    have hiq_ne_j2 : iq ≠ j - 2 := by
      rintro heq
      have h2q := (hnorm iq q hiq213 (by omega) hq_prime hiq_spec.2 hiq_fresh).1
      rw [heq] at h2q
      have hqpos := hq_prime.pos
      omega
    have hiq_ne_j3 : iq ≠ j - 3 := by
      rintro heq
      have hcop := ys_coprime_prev (n := j - 2) (by omega)
      rw [show j - 2 - 1 = j - 3 by omega, ← heq] at hcop
      have hd : q ∣ Nat.gcd (yellowstone (j - 2)) (yellowstone iq) :=
        Nat.dvd_gcd (dvd_refl q) hiq_spec.2
      rw [hcop.gcd_eq_one] at hd
      exact hq_prime.not_dvd_one hd
    have hiq_le4 : iq ≤ j - 4 := by omega
    obtain ⟨h2q, hrel⟩ := hnorm iq q hiq213 (by omega) hq_prime hiq_spec.2 hiq_fresh
    have hrel_q : yellowstone (iq + 2) = q := hrel (by omega)
    have hiq_eq : iq = j - 4 := by
      have := ys_injective (by omega) (by omega) (hrel_q.trans hq_def)
      omega
    have hdiv : ∀ z : ℕ, 3 ≤ z → z < p → z.Prime → z ≠ q → z ∣ yellowstone (j - 1) := by
      intro z hz3 hzp hz_prime hzq
      by_contra hz_ndvd
      have hcop_z : Nat.Coprime z (yellowstone (j - 1)) :=
        hz_prime.coprime_iff_not_dvd.mpr hz_ndvd
      obtain ⟨i, hi1, hij, hai⟩ := hmults z (by omega) hzp hcop_z
      rw [hq_prime.minFac_eq] at hai
      have hq_dvd_ai : q ∣ yellowstone i := by rw [hai]; exact dvd_mul_right q z
      have hi_ge : iq ≤ i := Nat.find_min' hex ⟨hi1, hq_dvd_ai⟩
      have hcases : i = j - 4 ∨ i = j - 3 ∨ i = j - 2 ∨ i = j - 1 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [← hiq_eq, h2q] at hai
        have hqpos := hq_prime.pos
        have : 2 = z := Nat.eq_of_mul_eq_mul_left hqpos (by linarith)
        omega
      · have hcop := ys_coprime_prev (n := j - 3) (by omega)
        rw [show j - 3 - 1 = j - 4 by omega, ← hiq_eq, h2q] at hcop
        have hd : q ∣ Nat.gcd (yellowstone (j - 3)) (2 * q) :=
          Nat.dvd_gcd hq_dvd_ai (dvd_mul_left q 2)
        rw [hcop.gcd_eq_one] at hd
        exact hq_prime.not_dvd_one hd
      · change q = q * z at hai
        have hqpos := hq_prime.pos
        have : 1 = z := Nat.eq_of_mul_eq_mul_left hqpos (by linarith)
        omega
      · have hcop := ys_coprime_prev (n := j - 1) (by omega)
        rw [show j - 1 - 1 = j - 2 by omega] at hcop
        have hd : q ∣ Nat.gcd (yellowstone (j - 1)) (yellowstone (j - 2)) :=
          Nat.dvd_gcd hq_dvd_ai (dvd_refl q)
        rw [hcop.gcd_eq_one] at hd
        exact hq_prime.not_dvd_one hd
    exact no_prime_anchor_div (by omega : 53 ≤ p) hq_lt_p (ys_pos (by omega)) hprev_lt hdiv
  exact ⟨n, j, p, r, hn, hane, hj213, hjn, hp, hp101, hsemi, hpfresh, horder, hlt_p,
    hnorm, rfl, hr_prime, hr_odd, hr3, haj2_odd, haj2_not_prime, hprev_lt, hmults⟩

/-- Hypothesis 1 (No delayed `2p`-release preceding a counterexample `n > 25`):
There is no `n > 25` with `a n ≠ 2 * prime n` whose earliest deviation `j` (`215 ≤ j ≤ j_n`)
from the canonical `2q → q` prime cycle is a delayed release of a fresh prime `p ≥ 101`
introduced as `yellowstone (j - 2) = 2 * p`, forcing `yellowstone j = 2 * u < p` with `u`
composite (`1 < u ∧ ¬ u.Prime`), every odd prime factor `q ∣ u` already having both `2 * q`
(by `j - 3`) and `q` (by `j - 1`) used, `1 < gcd u (yellowstone (j - 3))`,
`Coprime u (yellowstone (j - 1))`, and `u` blocked at every earlier even-anchor jump past `2 * u`. -/
def H1 : Prop :=
  ¬ ∃ n j p u : ℕ,
    25 < n ∧ OMA.S_oeis_a251618.a n ≠ 2 * OMA.S_oeis_a251618.prime n ∧
    215 ≤ j ∧ j ≤ sInf {k : ℕ | 1 ≤ k ∧ OMA.S_oeis_a251618.prime n ∣ OMA.S_oeis_a251618.yellowstone k} ∧
    p.Prime ∧ 101 ≤ p ∧
    OMA.S_oeis_a251618.yellowstone (j - 2) = 2 * p ∧
    (∀ i : ℕ, 1 ≤ i → i < j - 2 → ¬ p ∣ OMA.S_oeis_a251618.yellowstone i) ∧
    (∀ i q : ℕ, 213 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a251618.yellowstone i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ OMA.S_oeis_a251618.yellowstone t) →
      OMA.S_oeis_a251618.yellowstone i = 2 * q ∧
        (i + 2 < j → OMA.S_oeis_a251618.yellowstone (i + 2) = q)) ∧
    1 < u ∧ ¬ u.Prime ∧ 2 * u < p ∧
    OMA.S_oeis_a251618.yellowstone j = 2 * u ∧
    1 < Nat.gcd u (OMA.S_oeis_a251618.yellowstone (j - 3)) ∧
    Nat.Coprime u (OMA.S_oeis_a251618.yellowstone (j - 1)) ∧
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ∣ u →
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 3 ∧ OMA.S_oeis_a251618.yellowstone i = 2 * q) ∧
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 1 ∧ OMA.S_oeis_a251618.yellowstone i = q)) ∧
    (∀ k : ℕ, 4 ≤ k → k < j → 2 ∣ OMA.S_oeis_a251618.yellowstone (k - 2) →
      2 * u < OMA.S_oeis_a251618.yellowstone k →
        1 < Nat.gcd u (OMA.S_oeis_a251618.yellowstone (k - 1)))

/-- Hypothesis 2 (No odd-composite-anchor fresh-prime entry at or before a counterexample `n > 25`):
There is no `n > 25` with `a n ≠ 2 * prime n` whose earliest deviation `j` (`213 ≤ j ≤ j_n`)
from the canonical `2q → q` prime cycle is a fresh prime `p ≥ 101` entering as `yellowstone j = r * p`
with an odd composite anchor `yellowstone (j - 2)`, `r = (yellowstone (j - 2)).minFac ≥ 3`,
`yellowstone (j - 1) < p ^ 2`, all primes `< p` already dividing earlier terms, all earlier prime
factors `< p`, and every `r * u` (`0 < u < p`, `Coprime u (yellowstone (j - 1))`) already used before `j`. -/
def H2 : Prop :=
  ¬ ∃ n j p r : ℕ,
    25 < n ∧ OMA.S_oeis_a251618.a n ≠ 2 * OMA.S_oeis_a251618.prime n ∧
    213 ≤ j ∧ j ≤ sInf {k : ℕ | 1 ≤ k ∧ OMA.S_oeis_a251618.prime n ∣ OMA.S_oeis_a251618.yellowstone k} ∧
    p.Prime ∧ 101 ≤ p ∧
    OMA.S_oeis_a251618.yellowstone j = r * p ∧
    (∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ OMA.S_oeis_a251618.yellowstone i) ∧
    (∀ q : ℕ, q.Prime → q < p → ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ q ∣ OMA.S_oeis_a251618.yellowstone i) ∧
    (∀ i q : ℕ, 1 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a251618.yellowstone i → q < p) ∧
    (∀ i q : ℕ, 213 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a251618.yellowstone i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ OMA.S_oeis_a251618.yellowstone t) →
      OMA.S_oeis_a251618.yellowstone i = 2 * q ∧
        (i + 2 < j → OMA.S_oeis_a251618.yellowstone (i + 2) = q)) ∧
    r = (OMA.S_oeis_a251618.yellowstone (j - 2)).minFac ∧
    r.Prime ∧ Odd r ∧ 3 ≤ r ∧
    Odd (OMA.S_oeis_a251618.yellowstone (j - 2)) ∧ ¬ (OMA.S_oeis_a251618.yellowstone (j - 2)).Prime ∧
    OMA.S_oeis_a251618.yellowstone (j - 1) < p ^ 2 ∧
    (∀ u : ℕ, 0 < u → u < p → Nat.Coprime u (OMA.S_oeis_a251618.yellowstone (j - 1)) →
      ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ OMA.S_oeis_a251618.yellowstone i = r * u)

/-- Main reduction theorem: `H1` and `H2` imply `OMA.S_oeis_a251618.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251618.main := by
  intro hH1 hH2
  have hgt25 : ∀ n : ℕ, 25 < n → a n = 2 * prime n := by
    intro n hn25
    by_contra hane
    have hpn_prime : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
    have hpn101 : 101 ≤ prime n := prime_ge_101_of_gt_25 hn25
    have hex_k : ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ yellowstone k := exists_prime_dvd_ys hpn_prime
    set jn := sInf {k : ℕ | 1 ≤ k ∧ prime n ∣ yellowstone k}
    have hjn_spec : 1 ≤ jn ∧ prime n ∣ yellowstone jn := Nat.sInf_mem hex_k
    have hjn_fresh : ∀ i : ℕ, 1 ≤ i → i < jn → ¬ prime n ∣ yellowstone i := by
      intro i hi1 hlt hdvd
      have hle : jn ≤ i := Nat.sInf_le ⟨hi1, hdvd⟩
      omega
    have hjn213 : 213 ≤ jn := by
      by_contra hlt
      have := prefix212_prime_dvd_le_97 hjn_spec.1 (by omega) hpn_prime hjn_spec.2
      omega
    have hjn_bad : BadAt jn :=
      ⟨hjn213, Or.inl ⟨prime n, hpn_prime, hjn_spec.2, hjn_fresh, hane⟩⟩
    classical
    have hex_b : ∃ j, BadAt j := ⟨jn, hjn_bad⟩
    set j := Nat.find hex_b
    have hj_bad : BadAt j := Nat.find_spec hex_b
    have hmin : ∀ i, i < j → ¬ BadAt i := fun i hi => Nat.find_min hex_b hi
    have hle_jn : j ≤ jn := Nat.find_min' hex_b hjn_bad
    rcases hj_bad.2 with ⟨p, hp, hpdvd, hpfresh, hajne⟩ | ⟨hj215, p, hp, haj2, hpfresh, hajne⟩
    · exact hH2 (badAt_odd_witness hn25 hane hj_bad.1 hle_jn hmin hp hpdvd hpfresh hajne)
    · exact hH1 (badAt_delayed_witness hn25 hane hle_jn hmin hj215 hp haj2 hpfresh hajne)
  refine ⟨fun n hn2 => ?_, hgt25⟩
  by_cases hn25 : n ≤ 25
  · exact prefix212_main_le_25 hn2 hn25
  · exact Or.inl (hgt25 n (by omega))

/-- Exact logical equivalence between `H1 ∧ H2` and `OMA.S_oeis_a251618.main`. -/
theorem exact_equivalence : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a251618.main := by
  constructor
  · rintro ⟨h1, h2⟩
    exact main h1 h2
  · intro hmain
    refine ⟨?_, ?_⟩
    · rintro ⟨n, _, _, _, hn25, hane, _⟩
      exact hane (hmain.2 n hn25)
    · rintro ⟨n, _, _, _, hn25, hane, _⟩
      exact hane (hmain.2 n hn25)

end OMA.R_oeis_a251618_R1
