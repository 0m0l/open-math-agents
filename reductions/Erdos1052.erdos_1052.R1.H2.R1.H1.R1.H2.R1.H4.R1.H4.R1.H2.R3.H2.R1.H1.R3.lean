import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1
import Mathlib

/-!
# Prime-tree classification for the repeated-17 unitary perfect branch

Credit: @devallibus

This reduction is independent of the exponent prime sieve in R1 and the
seed-descendant analysis in R2. Using the prime-tree weight engine master_gen,
Mersenne bounds, and sharp 17-leaf bounds, we prove that any unitary perfect
number n with unique repeated odd prime 17, 32 | v_17(n), v_2(n) = 4 mod 8,
and v_2(n) >= 20 must satisfy 3 | n, 7 | n, and exactly one of 5 | n or 11 | n.

We then partition the surviving cases into four mutually exclusive regimes:
- H1 (11 | n): forces all eight primes {3, 7, 11, 13, 31, 43, 61, 67} to divide n,
  excludes 5, and forces every other odd prime divisor != 17 to be at least 41.
- H2 (5 | n and 13 | n): forces every odd prime divisor outside {3, 5, 7, 13, 17}
  to be at least 67.
- H3 (5 | n, 13 not| n, 19 | n): forces every other odd prime divisor != 17 to be
  at least 29, forbids 31 and 37 from dividing n simultaneously, and forces prime
  gaps >= 157 when 31 | n and >= 89 when 37 | n.
- H4 (5 | n, 13 not| n, 19 not| n): forces 31 | n and excludes 11, 13, 19.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen
  mersenne_bound zleaf_bound fiber_bound two_pow_of_no_odd_prime
  two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (kk_le lower_kill nx7 nx13 nx31 nx61 nx103 nx127 far_step table_close)

-- ---- Local tree-child lower bounds for z = 17 ----

private lemma nx3_17 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp17 : p ≠ 17) (hd : 3 ∣ p + 1) :
    p = 5 ∨ p = 11 ∨ 23 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 3 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private lemma nx5_17 {p : ℕ} (hp : p.Prime) (hd : 5 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p + 1 → 5 ≤ c') :
    p = 19 ∨ 79 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({17} : Finset ℕ) := by decide
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk16 : k < 16 := by omega
  obtain rfl : p = 5 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)

private lemma filter_k11 : ∀ k : Fin 34, 0 < k.val → k.val % 2 = 0 → ¬ 11 ∣ k.val →
    (∃ q ∈ ({3, 5, 7} : Finset ℕ), q ∣ k.val) ∨
    k.val ∈ ({2, 4, 8, 16, 26, 32} : Finset ℕ) := by decide

private lemma nx11_17 {p : ℕ} (hp : p.Prime) (hd : 11 ∣ p + 1) (hsq : ¬ 11 * 11 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p + 1 → 11 ≤ c') :
    p = 43 ∨ 373 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by omega
  have hkl : k < 34 := by omega
  have hkeven : k % 2 = 0 := by
    have hodd : p % 2 = 1 := by
      have := hp.odd_of_ne_two (by rintro rfl; omega)
      exact Nat.odd_iff.mp this
    omega
  have hk11 : ¬ 11 ∣ k := fun h => hsq (hk ▸ mul_dvd_mul_left 11 h)
  rcases filter_k11 ⟨k, hkl⟩ hkpos hkeven hk11 with ⟨q, hq, hqk⟩ | hrem
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · have := hl 3 (by norm_num) (by decide) (by decide) (hqk.trans ⟨11, by linarith⟩); omega
    · have := hl 5 (by norm_num) (by decide) (by decide) (hqk.trans ⟨11, by linarith⟩); omega
    · have := hl 7 (by norm_num) (by decide) (by decide) (hqk.trans ⟨11, by linarith⟩); omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hrem
    obtain rfl : p = 11 * k - 1 := by omega
    rcases hrem with h | h | h | h | h | h <;> rw [h] at hp hcon <;> first | omega | (norm_num at hp)

set_option maxRecDepth 16384 in
private lemma filter_k43 : ∀ k : Fin 128, 0 < k.val → k.val % 2 = 0 → ¬ 43 ∣ k.val →
    (∃ q ∈ ({3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41} : Finset ℕ), q ∣ k.val) ∨
    k.val ∈ ({2, 4, 8, 16, 32, 34, 64, 68, 94, 106, 118, 122} : Finset ℕ) := by decide +kernel

private lemma nx43_17 {p : ℕ} (hp : p.Prime) (hd : 43 ∣ p + 1) (hsq : ¬ 43 * 43 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p + 1 → 43 ≤ c') :
    5503 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by omega
  have hkl : k < 128 := by omega
  have hkeven : k % 2 = 0 := by
    have hodd : p % 2 = 1 := by
      have := hp.odd_of_ne_two (by rintro rfl; omega)
      exact Nat.odd_iff.mp this
    omega
  have hk43 : ¬ 43 ∣ k := fun h => hsq (hk ▸ mul_dvd_mul_left 43 h)
  rcases filter_k43 ⟨k, hkl⟩ hkpos hkeven hk43 with ⟨q, hq, hqk⟩ | hrem
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := hl 3 (by norm_num) (by decide) (by decide) (hqk.trans ⟨43, by linarith⟩); omega
    · have := hl 5 (by norm_num) (by decide) (by decide) (hqk.trans ⟨43, by linarith⟩); omega
    · have := hl 7 (by norm_num) (by decide) (by decide) (hqk.trans ⟨43, by linarith⟩); omega
    · have := hl 11 (by norm_num) (by decide) (by decide) (hqk.trans ⟨43, by linarith⟩); omega
    · have := hl 13 (by norm_num) (by decide) (by decide) (hqk.trans ⟨43, by linarith⟩); omega
    · have := hl 19 (by norm_num) (by decide) (by decide) (hqk.trans ⟨43, by linarith⟩); omega
    · have := hl 23 (by norm_num) (by decide) (by decide) (hqk.trans ⟨43, by linarith⟩); omega
    · have := hl 29 (by norm_num) (by decide) (by decide) (hqk.trans ⟨43, by linarith⟩); omega
    · have := hl 31 (by norm_num) (by decide) (by decide) (hqk.trans ⟨43, by linarith⟩); omega
    · have := hl 37 (by norm_num) (by decide) (by decide) (hqk.trans ⟨43, by linarith⟩); omega
    · have := hl 41 (by norm_num) (by decide) (by decide) (hqk.trans ⟨43, by linarith⟩); omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hrem
    obtain rfl : p = 43 * k - 1 := by omega
    rcases hrem with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hp <;> norm_num at hp

private lemma filter_k67 : ∀ k : Fin 32, 0 < k.val → k.val % 2 = 0 →
    (∃ q ∈ ({3, 5, 7, 11, 13, 19, 23, 29, 31} : Finset ℕ), q ∣ k.val) ∨
    k.val ∈ ({2, 4, 8, 16} : Finset ℕ) := by decide

private lemma nx67_17 {p : ℕ} (hp : p.Prime) (hd : 67 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p + 1 → 67 ≤ c') :
    2143 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by omega
  have hkl : k < 32 := by omega
  have hkeven : k % 2 = 0 := by
    have hodd : p % 2 = 1 := by
      have := hp.odd_of_ne_two (by rintro rfl; omega)
      exact Nat.odd_iff.mp this
    omega
  rcases filter_k67 ⟨k, hkl⟩ hkpos hkeven with ⟨q, hq, hqk⟩ | hrem
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := hl 3 (by norm_num) (by decide) (by decide) (hqk.trans ⟨67, by linarith⟩); omega
    · have := hl 5 (by norm_num) (by decide) (by decide) (hqk.trans ⟨67, by linarith⟩); omega
    · have := hl 7 (by norm_num) (by decide) (by decide) (hqk.trans ⟨67, by linarith⟩); omega
    · have := hl 11 (by norm_num) (by decide) (by decide) (hqk.trans ⟨67, by linarith⟩); omega
    · have := hl 13 (by norm_num) (by decide) (by decide) (hqk.trans ⟨67, by linarith⟩); omega
    · have := hl 19 (by norm_num) (by decide) (by decide) (hqk.trans ⟨67, by linarith⟩); omega
    · have := hl 23 (by norm_num) (by decide) (by decide) (hqk.trans ⟨67, by linarith⟩); omega
    · have := hl 29 (by norm_num) (by decide) (by decide) (hqk.trans ⟨67, by linarith⟩); omega
    · have := hl 31 (by norm_num) (by decide) (by decide) (hqk.trans ⟨67, by linarith⟩); omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hrem
    obtain rfl : p = 67 * k - 1 := by omega
    rcases hrem with h | h | h | h <;> rw [h] at hp <;> norm_num at hp

private lemma nx271_17 {p : ℕ} (hp : p.Prime) (hd : 271 ∣ p + 1) :
    p = 541 ∨ 1083 ≤ p := by
  obtain ⟨k, hk⟩ := hd
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by rintro rfl; omega))
  omega

private lemma nx541_17 {p : ℕ} (hp : p.Prime) (hd : 541 ∣ p + 1) :
    4327 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 541 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

-- ---- Sharp 17-leaf product bound (excluding 67 and 271) ----

private lemma prod_filter_eq_le {S : Finset ℕ} {f : ℕ → ℚ} {a : ℕ}
    (ha : 1 ≤ f a) :
    ∏ x ∈ S.filter (fun x => x = a), f x ≤ f a := by
  by_cases h : a ∈ S
  · have heq : S.filter (fun x => x = a) = {a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ h, hx⟩⟩
    rw [heq, Finset.prod_singleton]
  · have heq : S.filter (fun x => x = a) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro hx rfl
      exact h hx
    rw [heq, Finset.prod_empty]
    exact ha

private lemma z17_leaves_rest {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 17) :
    ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67 ∧ x ≠ 271),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((4913 : ℚ) / 4910) *
      (((578 : ℚ) / 576) * ((1156 : ℚ) / 1154)) *
      (((1088 : ℚ) / 1086) * ((8704 : ℚ) / 8702)) := by
  classical
  set S := (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67 ∧ x ≠ 271)
  have h17p : Nat.Prime 17 := by norm_num
  have h17pow : ∀ k : ℕ, ¬ 17 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq h17p Nat.prime_two).mp (h17p.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 17 ^ j := by
    intro x hx
    obtain ⟨hx1, -, -⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxL, hx17⟩ := Finset.mem_filter.mp hx1
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 17) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (17 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hx17
      exact h17pow k hx17
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1.one_lt.le
  -- j >= 3
  have hJ3 : ∏ x ∈ S.filter (fun x => 17 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (4913 : ℚ) / 4910 := by
    have hz := zleaf_bound (z := 17) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 17 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hjlt : j < 3 := by omega
        interval_cases j
        · rw [hkj, pow_one] at h3
          have : 17 ^ 2 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 17)
            (by simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using h3)
          exact h17pow k ((dvd_pow_self 17 (by decide : 2 ≠ 0)).trans this)
        · rw [hkj] at h3
          have : 17 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 17 ^ 2)
            (by simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using h3)
          exact h17pow k this)
    simpa [show ((17 : ℚ) ^ 3) / ((17 : ℚ) ^ 3 - 3) = 4913 / 4910 by norm_num] using hz
  -- j = 2
  set S2 := (S.filter (fun x => ¬ 17 ^ 3 ∣ x + 1)).filter (fun x => 17 ^ 2 ∣ x + 1)
  have hS2 : ∏ x ∈ S2, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((578 : ℚ) / 576) * ((1156 : ℚ) / 1154) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S2 (fun x => x = 577)]
    have h577 : ∏ x ∈ S2.filter (fun x => x = 577), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (578 : ℚ) / 576 :=
      (prod_filter_eq_le (S := S2) (f := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)) (a := 577)
        (by norm_num)).trans (by norm_num)
    have hrest2 : ∏ x ∈ S2.filter (fun x => ¬ x = 577), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (1156 : ℚ) / 1154 := by
      have hf := fiber_bound (u := 1156) (by norm_num) (S2.filter (fun x => ¬ x = 577)) (fun x hx => by
        obtain ⟨hx2, hne⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx1, h2d⟩ := Finset.mem_filter.mp hx2
        obtain ⟨hxS, h3nd⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne2
          have : j = 1 ∨ 3 ≤ j := by omega
          rcases this with rfl | h3
          · rw [hkj, pow_one] at h2d
            exact h17pow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 17)
              (by simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using h2d))
          · apply h3nd
            rw [hkj]
            exact dvd_mul_of_dvd_right (pow_dvd_pow 17 h3) _
        subst hj2
        have hxp := (hLp x (Finset.mem_filter.mp (Finset.mem_filter.mp hxS).1).1).1
        have hk3 : 3 ≤ k := by
          by_contra hklt
          have : k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl
          · omega
          · have hxval : x = 1155 := by omega
            subst hxval
            norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj]
        have : 2 ^ k = 2 ^ (k - 2) * 2 ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [this]
        ring)
      simpa [show ((1156 : ℚ) / ((1156 : ℚ) - 2)) = 1156 / 1154 by norm_num] using hf
    refine mul_le_mul h577 hrest2
      (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
      (by norm_num)
  -- j = 1
  set S1 := (S.filter (fun x => ¬ 17 ^ 3 ∣ x + 1)).filter (fun x => ¬ 17 ^ 2 ∣ x + 1)
  have hS1 : ∏ x ∈ S1, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((1088 : ℚ) / 1086) * ((8704 : ℚ) / 8702) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S1 (fun x => x = 1087)]
    have h1087 : ∏ x ∈ S1.filter (fun x => x = 1087), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (1088 : ℚ) / 1086 :=
      (prod_filter_eq_le (S := S1) (f := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)) (a := 1087)
        (by norm_num)).trans (by norm_num)
    have hrest1 : ∏ x ∈ S1.filter (fun x => ¬ x = 1087), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (8704 : ℚ) / 8702 := by
      have hf := fiber_bound (u := 8704) (by norm_num) (S1.filter (fun x => ¬ x = 1087)) (fun x hx => by
        obtain ⟨hx1, hne1087⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx0, h2nd⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx0
        obtain ⟨-, hne67, hne271⟩ := Finset.mem_filter.mp hxS
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne1
          apply h2nd
          rw [hkj]
          exact dvd_mul_of_dvd_right (pow_dvd_pow 17 (by omega)) _
        subst hj1
        rw [pow_one] at hkj
        have hxp := (hLp x (Finset.mem_filter.mp (Finset.mem_filter.mp hxS).1).1).1
        have hk10 : 10 ≤ k := by
          by_contra hklt
          have hklt' : k < 10 := by omega
          interval_cases k
          · have : x = 33 := by omega
            subst this; norm_num at hxp
          · omega
          · have : x = 135 := by omega
            subst this; norm_num at hxp
          · omega
          · have : x = 543 := by omega
            subst this; norm_num at hxp
          · omega
          · have : x = 2175 := by omega
            subst this; norm_num at hxp
          · have : x = 4351 := by omega
            subst this; norm_num at hxp
          · have : x = 8703 := by omega
            subst this; norm_num at hxp
        refine ⟨k - 9, by omega, ?_⟩
        rw [hkj]
        have : 2 ^ k = 2 ^ (k - 9) * 2 ^ 9 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [this]
        ring)
      simpa [show ((8704 : ℚ) / ((8704 : ℚ) - 2)) = 8704 / 8702 by norm_num] using hf
    refine mul_le_mul h1087 hrest1
      (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
      (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 17 ^ 3 ∣ x + 1),
      ← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 17 ^ 3 ∣ x + 1))
        (fun x => 17 ^ 2 ∣ x + 1)]
  have hS20 : (0 : ℚ) ≤ ∏ x ∈ S2, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have hS10 : (0 : ℚ) ≤ ∏ x ∈ S1, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have h21 : (∏ x ∈ S2, (((x : ℚ) + 1) / ((x : ℚ) - 1))) *
      (∏ x ∈ S1, (((x : ℚ) + 1) / ((x : ℚ) - 1))) ≤
      (((578 : ℚ) / 576) * ((1156 : ℚ) / 1154)) * (((1088 : ℚ) / 1086) * ((8704 : ℚ) / 8702)) :=
    mul_le_mul hS2 hS1 hS10 (by norm_num)
  have htot := mul_le_mul hJ3 h21 (mul_nonneg hS20 hS10) (by norm_num)
  dsimp [S2, S1] at htot
  linarith

-- ---- Unified z = 17 prime-tree master bound ----

private lemma z17_master {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17P : 17 ∉ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (b3 b5 b7 b11 b31 b67 : ℚ)
    (h3 : 1 ≤ b3 ∧ (3 ∈ P → 4 / 3 ≤ b3 ∧ b3 < 2 ∧
      (5 ∈ P → 4 / 3 * b5 ≤ b3) ∧ (11 ∈ P → 4 / 3 * b11 ≤ b3) ∧
      (4 / 3 : ℚ) * (24 / 22) ≤ b3))
    (h5 : 5 ∈ P → 6 / 5 ≤ b5 ∧ b5 < 3 / 2 ∧
      (19 ∈ P → 4 / 3 ≤ b5) ∧ (6 / 5 : ℚ) * (80 / 78) ≤ b5)
    (h7 : 1 ≤ b7 ∧ (7 ∈ P → 8 / 7 ≤ b7 ∧ b7 < 4 / 3 ∧
      (13 ∈ P → 8 / 7 * ((14 / 13 : ℚ) * ((104 / 103 : ℚ) * (824 / 822))) ≤ b7) ∧
      (8 / 7 : ℚ) * (182 / 180) ≤ b7))
    (h11 : 11 ∈ P → 12 / 11 ≤ b11 ∧ b11 < 6 / 5 ∧
      (43 ∈ P → 12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)) ≤ b11) ∧
      (12 / 11 : ℚ) * (374 / 372) ≤ b11)
    (h31 : 1 ≤ b31 ∧ (31 ∈ P → 32 / 31 ≤ b31 ∧ b31 < 16 / 15 ∧
      (61 ∈ P → 32 / 31 * ((62 / 61 : ℚ) * (488 / 486)) ≤ b31) ∧
      (32 / 31 : ℚ) * (992 / 990) ≤ b31))
    (h67 : 1 ≤ b67 ∧ (67 ∈ P → 68 / 67 * (2144 / 2142) ≤ b67 ∧ b67 < 68 / 66)) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) *
      ((b3 * b7 * b31 * ((128 / 127 : ℚ) * (4064 / 4062)) * (2048 / 2047)) *
       (b67 * ((272 / 271 : ℚ) * ((542 / 541 : ℚ) * (4328 / 4326))) *
        (((4913 : ℚ) / 4910) * (((578 : ℚ) / 576) * ((1156 : ℚ) / 1154)) *
          (((1088 : ℚ) / 1086) * ((8704 : ℚ) / 8702))))) := by
  classical
  have h17p : Nat.Prime 17 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc h17p).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({17} : Finset ℕ) := fun c hc => by
    rw [Finset.mem_singleton]
    rintro rfl
    exact h17P hc
  let c103 : ℚ := (104 / 103 : ℚ) * (824 / 822)
  let c13 : ℚ := (14 / 13 : ℚ) * c103
  let c43 : ℚ := (44 / 43 : ℚ) * (5504 / 5502)
  let c61 : ℚ := (62 / 61 : ℚ) * (488 / 486)
  let c127 : ℚ := (128 / 127 : ℚ) * (4064 / 4062)
  let c541 : ℚ := (542 / 541 : ℚ) * (4328 / 4326)
  let c271 : ℚ := (272 / 271 : ℚ) * c541
  let β : ℕ → ℚ := fun x =>
    if x = 3 then b3 else if x = 5 then b5 else if x = 7 then b7
    else if x = 11 then b11 else if x = 13 then c13 else if x = 31 then b31
    else if x = 43 then c43 else if x = 61 then c61 else if x = 67 then b67
    else if x = 103 then c103 else if x = 127 then c127 else if x = 271 then c271
    else if x = 541 then c541 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hβ3 : β 3 = b3 := by simp [β]
  have hβ5 : β 5 = b5 := by simp [β]
  have hβ7 : β 7 = b7 := by simp [β]
  have hβ11 : β 11 = b11 := by simp [β]
  have hβ13 : β 13 = c13 := by simp [β]
  have hβ31 : β 31 = b31 := by simp [β]
  have hβ43 : β 43 = c43 := by simp [β]
  have hβ61 : β 61 = c61 := by simp [β]
  have hβ67 : β 67 = b67 := by simp [β]
  have hβ103 : β 103 = c103 := by simp [β]
  have hβ127 : β 127 = c127 := by simp [β]
  have hβ271 : β 271 = c271 := by simp [β]
  have hβ541 : β 541 = c541 := by simp [β]
  have hβdef : ∀ x : ℕ, x ≠ 3 → x ≠ 5 → x ≠ 7 → x ≠ 11 → x ≠ 13 → x ≠ 31 → x ≠ 43 →
      x ≠ 61 → x ≠ 67 → x ≠ 103 → x ≠ 127 → x ≠ 271 → x ≠ 541 →
      β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x h1 h2 h3' h4' h5' h6 h7' h8 h9 h10 h11' h12 h13
    simp [β, h1, h2, h3', h4', h5', h6, h7', h8, h9, h10, h11', h12, h13]
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [hβ3]; obtain ⟨hlo, hhi, -⟩ := h3.2 hp; norm_num; constructor <;> linarith
    by_cases e5 : p = 5
    · subst e5; rw [hβ5]; obtain ⟨hlo, hhi, -⟩ := h5 hp; norm_num; constructor <;> linarith
    by_cases e7 : p = 7
    · subst e7; rw [hβ7]; obtain ⟨hlo, hhi, -⟩ := h7.2 hp; norm_num; constructor <;> linarith
    by_cases e11 : p = 11
    · subst e11; rw [hβ11]; obtain ⟨hlo, hhi, -⟩ := h11 hp; norm_num; constructor <;> linarith
    by_cases e13 : p = 13
    · subst e13; rw [hβ13]; dsimp [c13, c103]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [hβ31]; obtain ⟨hlo, hhi, -⟩ := h31.2 hp; norm_num; constructor <;> linarith
    by_cases e43 : p = 43
    · subst e43; rw [hβ43]; dsimp [c43]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [hβ61]; dsimp [c61]; norm_num
    by_cases e67 : p = 67
    · subst e67; rw [hβ67]; obtain ⟨hlo, hhi⟩ := h67.2 hp; norm_num; constructor <;> linarith
    by_cases e103 : p = 103
    · subst e103; rw [hβ103]; dsimp [c103]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [hβ127]; dsimp [c127]; norm_num
    by_cases e271 : p = 271
    · subst e271; rw [hβ271]; dsimp [c271, c541]; norm_num
    by_cases e541 : p = 541
    · subst e541; rw [hβ541]; dsimp [c541]; norm_num
    rw [hβdef p e3 e5 e7 e11 e13 e31 e43 e61 e67 e103 e127 e271 e541]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 11 ∨ c = 13 ∨ c = 31 ∨ c = 43 ∨
      c = 61 ∨ c = 67 ∨ c = 103 ∨ c = 127 ∨ c = 271 ∨ c = 541 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    exact hc (hβdef c hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2.1 hcon.2.2.2.2.1
      hcon.2.2.2.2.2.1 hcon.2.2.2.2.2.2.1 hcon.2.2.2.2.2.2.2.1 hcon.2.2.2.2.2.2.2.2.1
      hcon.2.2.2.2.2.2.2.2.2.1 hcon.2.2.2.2.2.2.2.2.2.2.1 hcon.2.2.2.2.2.2.2.2.2.2.2.1
      hcon.2.2.2.2.2.2.2.2.2.2.2.2)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hwp := (hBd p hp).2
    have hp17 : p ≠ 17 := fun h => h17P (h ▸ hp)
    rcases hsp c hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨-, -, h5c, h11c, h23c⟩ := h3.2 hc
      rw [hβ3]
      rcases nx3_17 hpp (hP p hp).2 hp17 hd with rfl | rfl | hfar
      · rw [hβ5]; exact le_trans (le_of_eq (by norm_num)) (h5c hp)
      · rw [hβ11]; exact le_trans (le_of_eq (by norm_num)) (h11c hp)
      · exact far_step (c := 3) (N := 23) (by norm_num) hfar hwp
          (le_trans (le_of_eq (by norm_num)) h23c)
    · obtain ⟨-, -, h19c, h79c⟩ := h5 hc
      rw [hβ5]
      rcases nx5_17 hpp hd hl with rfl | hfar
      · exact far_step (c := 5) (N := 19) (by norm_num) (le_refl 19) hwp
          (le_trans (le_of_eq (by norm_num)) (h19c hp))
      · exact far_step (c := 5) (N := 79) (by norm_num) hfar hwp
          (le_trans (le_of_eq (by norm_num)) h79c)
    · obtain ⟨-, -, h13c, h181c⟩ := h7.2 hc
      rw [hβ7]
      rcases nx7 (by norm_num : 17 ≤ 17) hpp hd (F6 7 (by norm_num) (by decide) (hcz 7 hc) p hp) hl
        with rfl | hfar
      · rw [hβ13]; dsimp [c13, c103]; exact le_trans (le_of_eq (by norm_num)) (h13c hp)
      · exact far_step (c := 7) (N := 181) (by norm_num) hfar hwp
          (le_trans (le_of_eq (by norm_num)) h181c)
    · obtain ⟨-, -, h43c, h373c⟩ := h11 hc
      rw [hβ11]
      rcases nx11_17 hpp hd (F6 11 (by norm_num) (by decide) (hcz 11 hc) p hp) hl with rfl | hfar
      · rw [hβ43]; dsimp [c43]; exact le_trans (le_of_eq (by norm_num)) (h43c hp)
      · exact far_step (c := 11) (N := 373) (by norm_num) hfar hwp
          (le_trans (le_of_eq (by norm_num)) h373c)
    · rw [hβ13]
      rcases nx13 (by norm_num : 17 ≤ 17) hpp hd (F6 13 (by norm_num) (by decide) (hcz 13 hc) p hp) hl
        with rfl | hfar
      · rw [hβ103]; dsimp [c13, c103]; norm_num
      · exact far_step (c := 13) (N := 883) (by norm_num) hfar hwp (by dsimp [c13, c103]; norm_num)
    · obtain ⟨-, -, h61c, h991c⟩ := h31.2 hc
      rw [hβ31]
      rcases nx31 (by norm_num : 17 ≤ 17) hpp hd hl with rfl | hfar
      · rw [hβ61]; dsimp [c61]; exact le_trans (le_of_eq (by norm_num)) (h61c hp)
      · exact far_step (c := 31) (N := 991) (by norm_num) hfar hwp
          (le_trans (le_of_eq (by norm_num)) h991c)
    · rw [hβ43]
      exact far_step (c := 43) (N := 5503) (by norm_num)
        (nx43_17 hpp hd (F6 43 (by norm_num) (by decide) (hcz 43 hc) p hp) hl) hwp
        (by dsimp [c43]; norm_num)
    · rw [hβ61]
      exact far_step (c := 61) (N := 487) (by norm_num) (nx61 hpp hd) hwp
        (by dsimp [c61]; norm_num)
    · obtain ⟨h67lo, -⟩ := h67.2 hc
      rw [hβ67]
      exact far_step (c := 67) (N := 2143) (by norm_num) (nx67_17 hpp hd hl) hwp
        (le_trans (le_of_eq (by norm_num)) h67lo)
    · rw [hβ103]
      exact far_step (c := 103) (N := 823) (by norm_num)
        (nx103 (by norm_num : 17 ≤ 17) hpp hd hl) hwp (by dsimp [c103]; norm_num)
    · rw [hβ127]
      exact far_step (c := 127) (N := 4063) (by norm_num)
        (nx127 (by norm_num : 17 ≤ 17) hpp hd hl) hwp (by dsimp [c127]; norm_num)
    · rw [hβ271]
      rcases nx271_17 hpp hd with rfl | hfar
      · rw [hβ541]; dsimp [c271, c541]; norm_num
      · exact far_step (c := 271) (N := 1083) (by norm_num) hfar hwp
          (by dsimp [c271, c541]; norm_num)
    · rw [hβ541]
      exact far_step (c := 541) (N := 4327) (by norm_num) (nx541_17 hpp hd) hwp
        (by dsimp [c541]; norm_num)
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 17 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hM : ∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β x ≤
      (b3 * b7 * b31 * c127) * (2048 / 2047) := by
    have hm := mersenne_bound β (L.filter (fun x => ¬ 17 ∣ x + 1))
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd)))
      (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, hBq x (Finset.mem_filter.mp hx).1⟩)
      (by
        rw [hβ3, hβ7, hβ31, hβ127]
        exact ⟨h3.1, h7.1, h31.1, by dsimp [c127]; norm_num⟩)
    rwa [hβ3, hβ7, hβ31, hβ127] at hm
  set Z := L.filter (fun x => 17 ∣ x + 1)
  have hZpos : ∀ x ∈ Z, 0 ≤ β x := fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hZ67 : ∏ x ∈ Z.filter (fun x => x = 67), β x ≤ b67 := by
    simpa [hβ67] using prod_filter_eq_le (S := Z) (f := β) (a := 67) (by rw [hβ67]; exact h67.1)
  set Z1 := Z.filter (fun x => ¬ x = 67)
  have hZ271 : ∏ x ∈ Z1.filter (fun x => x = 271), β x ≤ c271 := by
    simpa [hβ271] using prod_filter_eq_le (S := Z1) (f := β) (a := 271)
      (by rw [hβ271]; dsimp [c271, c541]; norm_num)
  have hZrest_eq : Z1.filter (fun x => ¬ x = 271) = Z.filter (fun x => x ≠ 67 ∧ x ≠ 271) := by
    ext x; simp [Z1, and_assoc]
  have hZrest : ∏ x ∈ Z1.filter (fun x => ¬ x = 271), β x ≤
      ((4913 : ℚ) / 4910) * (((578 : ℚ) / 576) * ((1156 : ℚ) / 1154)) *
        (((1088 : ℚ) / 1086) * ((8704 : ℚ) / 8702)) := by
    have h1 : ∏ x ∈ Z1.filter (fun x => ¬ x = 271), β x ≤
        ∏ x ∈ Z1.filter (fun x => ¬ x = 271), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod (fun x hx => hZpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
        (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
    rw [hZrest_eq] at h1 ⊢
    exact h1.trans (z17_leaves_rest (fun x hx => hP x (hLP hx)) hleaf)
  have hZ : ∏ x ∈ Z, β x ≤ b67 * c271 *
      (((4913 : ℚ) / 4910) * (((578 : ℚ) / 576) * ((1156 : ℚ) / 1154)) *
        (((1088 : ℚ) / 1086) * ((8704 : ℚ) / 8702))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Z (fun x => x = 67),
        ← Finset.prod_filter_mul_prod_filter_not Z1 (fun x => x = 271)]
    have h23 : (∏ x ∈ Z1.filter (fun x => x = 271), β x) *
        (∏ x ∈ Z1.filter (fun x => ¬ x = 271), β x) ≤
        c271 * (((4913 : ℚ) / 4910) * (((578 : ℚ) / 576) * ((1156 : ℚ) / 1154)) *
          (((1088 : ℚ) / 1086) * ((8704 : ℚ) / 8702))) :=
      mul_le_mul hZ271 hZrest
        (Finset.prod_nonneg fun x hx => hZpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
        (by dsimp [c271, c541]; norm_num)
    have h123 := mul_le_mul hZ67 h23
      (mul_nonneg
        (Finset.prod_nonneg fun x hx => hZpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
        (Finset.prod_nonneg fun x hx => hZpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
      (by linarith [h67.1])
    linarith
  have hX : ∏ x ∈ L, β x ≤ ((b3 * b7 * b31 * c127) * (2048 / 2047)) *
      (b67 * c271 * (((4913 : ℚ) / 4910) * (((578 : ℚ) / 576) * ((1156 : ℚ) / 1154)) *
        (((1088 : ℚ) / 1086) * ((8704 : ℚ) / 8702)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 17 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg hZpos)
      (by
        have := h3.1; have := h7.1; have := h31.1
        dsimp [c127]; positivity)
  have hfin := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  simpa [c127, c271, c541, mul_assoc] using hfin

private lemma z17_kill {m e : ℕ} {C : ℚ} (hm : 20 ≤ m) (he : 8 ≤ e)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) * C)
    (hC : 0 ≤ C)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 8 : ℕ) : ℚ) / ((17 ^ 8 : ℕ) : ℚ)) * C < 2) :
    False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have hkk := kk_le (a := 17) (b := 8) (z := 17) (e := e) (by norm_num) (le_refl 17) he
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) * C ≤
      (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 8 : ℕ) : ℚ) / ((17 ^ 8 : ℕ) : ℚ)) * C :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hkk (by positivity) (by positivity)) hC
  linarith

-- ---- The 9 tree-weight exclusions for a >= 20, e >= 8 ----

private lemma force_3 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17P : 17 ∉ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 8 ≤ e) : 3 ∈ P := by
  by_contra h3
  have hmain := z17_master hP h17P E 1 (4 / 3)
    (8 / 7 * ((14 / 13 : ℚ) * ((104 / 103 : ℚ) * (824 / 822))))
    (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))
    (32 / 31 * ((62 / 61 : ℚ) * (488 / 486)))
    (68 / 67 * (2144 / 2142))
    ⟨le_refl 1, fun h => absurd h h3⟩
    (fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    (fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    ⟨by norm_num, fun _ => ⟨le_refl _, by norm_num⟩⟩
  exact z17_kill hm he hmain (by norm_num) (by norm_num)

private lemma force_7 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17P : 17 ∉ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 8 ≤ e) : 7 ∈ P := by
  by_contra h7
  have hmain := z17_master hP h17P E (16 / 9) (4 / 3) 1
    (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))
    (32 / 31 * ((62 / 61 : ℚ) * (488 / 486)))
    (68 / 67 * (2144 / 2142))
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩⟩
    (fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩)
    ⟨le_refl 1, fun h => absurd h h7⟩
    (fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    ⟨by norm_num, fun _ => ⟨le_refl _, by norm_num⟩⟩
  exact z17_kill hm he hmain (by norm_num) (by norm_num)

private lemma force_5_or_11 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17P : 17 ∉ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 8 ≤ e) : 5 ∈ P ∨ 11 ∈ P := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h5, h11⟩ := hcon
  have hmain := z17_master hP h17P E (4 / 3 * (24 / 22)) (4 / 3)
    (8 / 7 * ((14 / 13 : ℚ) * ((104 / 103 : ℚ) * (824 / 822))))
    (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))
    (32 / 31 * ((62 / 61 : ℚ) * (488 / 486)))
    (68 / 67 * (2144 / 2142))
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun h => absurd h h5, fun h => absurd h h11, le_refl _⟩⟩
    (fun h => absurd h h5)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    (fun h => absurd h h11)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    ⟨by norm_num, fun _ => ⟨le_refl _, by norm_num⟩⟩
  exact z17_kill hm he hmain (by norm_num) (by norm_num)

private lemma not_5_and_11 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p) :
    ¬ (5 ∈ P ∧ 11 ∈ P) := by
  rintro ⟨h5, h11⟩
  have h17p : Nat.Prime 17 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc h17p).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, -, -, -⟩ := facts hP hK E
  have := F3 3 Nat.prime_three (by decide) (by decide) 5 h5 11 h11 (by decide) (by decide)
  omega

private lemma force_13_of_11 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17P : 17 ∉ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 8 ≤ e) (h5 : 5 ∉ P) : 13 ∈ P := by
  by_contra h13
  have hmain := z17_master hP h17P E
    (4 / 3 * (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))) (4 / 3)
    (8 / 7 * (182 / 180))
    (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))
    (32 / 31 * ((62 / 61 : ℚ) * (488 / 486)))
    (68 / 67 * (2144 / 2142))
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun h => absurd h h5, fun _ => le_refl _, by norm_num⟩⟩
    (fun h => absurd h h5)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun h => absurd h h13, le_refl _⟩⟩
    (fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    ⟨by norm_num, fun _ => ⟨le_refl _, by norm_num⟩⟩
  exact z17_kill hm he hmain (by norm_num) (by norm_num)

private lemma force_31_of_11 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17P : 17 ∉ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 8 ≤ e) (h5 : 5 ∉ P) : 31 ∈ P := by
  by_contra h31
  have hmain := z17_master hP h17P E
    (4 / 3 * (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))) (4 / 3)
    (8 / 7 * ((14 / 13 : ℚ) * ((104 / 103 : ℚ) * (824 / 822))))
    (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))
    1
    (68 / 67 * (2144 / 2142))
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun h => absurd h h5, fun _ => le_refl _, by norm_num⟩⟩
    (fun h => absurd h h5)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    (fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩)
    ⟨le_refl 1, fun h => absurd h h31⟩
    ⟨by norm_num, fun _ => ⟨le_refl _, by norm_num⟩⟩
  exact z17_kill hm he hmain (by norm_num) (by norm_num)

private lemma force_43_of_11 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17P : 17 ∉ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 8 ≤ e) (h5 : 5 ∉ P) : 43 ∈ P := by
  by_contra h43
  have hmain := z17_master hP h17P E
    (4 / 3 * (12 / 11 * (374 / 372))) (4 / 3)
    (8 / 7 * ((14 / 13 : ℚ) * ((104 / 103 : ℚ) * (824 / 822))))
    (12 / 11 * (374 / 372))
    (32 / 31 * ((62 / 61 : ℚ) * (488 / 486)))
    (68 / 67 * (2144 / 2142))
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun h => absurd h h5, fun _ => le_refl _, by norm_num⟩⟩
    (fun h => absurd h h5)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    (fun _ => ⟨by norm_num, by norm_num, fun h => absurd h h43, le_refl _⟩)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    ⟨by norm_num, fun _ => ⟨le_refl _, by norm_num⟩⟩
  exact z17_kill hm he hmain (by norm_num) (by norm_num)

private lemma force_61_of_11 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17P : 17 ∉ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 8 ≤ e) (h5 : 5 ∉ P) : 61 ∈ P := by
  by_contra h61
  have hmain := z17_master hP h17P E
    (4 / 3 * (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))) (4 / 3)
    (8 / 7 * ((14 / 13 : ℚ) * ((104 / 103 : ℚ) * (824 / 822))))
    (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))
    (32 / 31 * (992 / 990))
    (68 / 67 * (2144 / 2142))
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun h => absurd h h5, fun _ => le_refl _, by norm_num⟩⟩
    (fun h => absurd h h5)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    (fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun h => absurd h h61, le_refl _⟩⟩
    ⟨by norm_num, fun _ => ⟨le_refl _, by norm_num⟩⟩
  exact z17_kill hm he hmain (by norm_num) (by norm_num)

private lemma force_67_of_11 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17P : 17 ∉ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 8 ≤ e) (h5 : 5 ∉ P) : 67 ∈ P := by
  by_contra h67
  have hmain := z17_master hP h17P E
    (4 / 3 * (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))) (4 / 3)
    (8 / 7 * ((14 / 13 : ℚ) * ((104 / 103 : ℚ) * (824 / 822))))
    (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))
    (32 / 31 * ((62 / 61 : ℚ) * (488 / 486)))
    1
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun h => absurd h h5, fun _ => le_refl _, by norm_num⟩⟩
    (fun h => absurd h h5)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    (fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩⟩
    ⟨le_refl 1, fun h => absurd h h67⟩
  exact z17_kill hm he hmain (by norm_num) (by norm_num)

private lemma force_31_of_no13_no19 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17P : 17 ∉ P)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 8 ≤ e) (h13 : 13 ∉ P) (h19 : 19 ∉ P) : 31 ∈ P := by
  by_contra h31
  have hmain := z17_master hP h17P E
    (4 / 3 * (6 / 5 * (80 / 78))) (6 / 5 * (80 / 78))
    (8 / 7 * (182 / 180))
    (12 / 11 * ((44 / 43 : ℚ) * (5504 / 5502)))
    1
    (68 / 67 * (2144 / 2142))
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, fun _ => by norm_num, by norm_num⟩⟩
    (fun _ => ⟨by norm_num, by norm_num, fun h => absurd h h19, le_refl _⟩)
    ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, fun h => absurd h h13, le_refl _⟩⟩
    (fun _ => ⟨by norm_num, by norm_num, fun _ => le_refl _, by norm_num⟩)
    ⟨le_refl 1, fun h => absurd h h31⟩
    ⟨by norm_num, fun _ => ⟨le_refl _, by norm_num⟩⟩
  exact z17_kill hm he hmain (by norm_num) (by norm_num)

-- ---- Lower-bound prime-gap exclusion helper ----

private lemma lower_gap {m e B : ℕ} {P S : Finset ℕ} {L : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P)
    (hL : L ≤ ∏ q ∈ S, (1 + 1 / (q : ℚ)))
    (hL0 : 0 ≤ L)
    (h2 : (2 : ℚ) ≤ (1 + 1 / (B : ℚ)) * L)
    {p : ℕ} (hpP : p ∈ P) (hpS : p ∉ S) : B < p := by
  by_contra hle
  have hppos : (0 : ℚ) < p := by exact_mod_cast (hP p hpP).1.pos
  have hpB : (p : ℚ) ≤ B := by exact_mod_cast (by omega : p ≤ B)
  have hinv : (1 : ℚ) / B ≤ 1 / p := one_div_le_one_div_of_le hppos hpB
  have hprod : (2 : ℚ) ≤ ∏ q ∈ insert p S, (1 + 1 / (q : ℚ)) := by
    rw [Finset.prod_insert hpS]
    exact h2.trans (mul_le_mul (by linarith) hL hL0 (by positivity))
  exact lower_kill hP (by norm_num : Nat.Prime 17) E (Finset.insert_subset_iff.mpr ⟨hpP, hS⟩) hprod

private lemma mem_P_iff_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2) (hp17 : p ≠ 17) :
    p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) ↔ p ∣ n := by
  simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
  exact ⟨fun h => h.1.2.2.1, fun hd => ⟨⟨hp2, hp, hd, hn⟩, hp17⟩⟩

private lemma prime_ge_67 {p : ℕ} (hp : p.Prime) (h : 63 < p) : 67 ≤ p := by
  by_contra hlt
  have hc : p = 64 ∨ p = 65 ∨ p = 66 := by omega
  rcases hc with rfl | rfl | rfl <;> norm_num at hp

private lemma prime_ge_29 {p : ℕ} (hp : p.Prime) (h : 25 < p) : 29 ≤ p := by
  by_contra hlt
  have hc : p = 26 ∨ p = 27 ∨ p = 28 := by omega
  rcases hc with rfl | rfl | rfl <;> norm_num at hp

private lemma prime_ge_157 {p : ℕ} (hp : p.Prime) (h : 151 < p) : 157 ≤ p := by
  by_contra hlt
  have hc : p = 152 ∨ p = 153 ∨ p = 154 ∨ p = 155 ∨ p = 156 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

private lemma prime_ge_89 {p : ℕ} (hp : p.Prime) (h : 85 < p) : 89 ≤ p := by
  by_contra hlt
  have hc : p = 86 ∨ p = 87 ∨ p = 88 := by omega
  rcases hc with rfl | rfl | rfl <;> norm_num at hp

private lemma prime_ge_41 {p : ℕ} (hp : p.Prime) (h : 39 < p) : 41 ≤ p := by
  by_contra hlt
  have hc : p = 40 := by omega
  subst hc; norm_num at hp

private lemma prime_ge_23 {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7)
    (h11 : p ≠ 11) (h13 : p ≠ 13) (h17 : p ≠ 17) (h19 : p ≠ 19) : 23 ≤ p := by
  by_contra hlt
  have : p < 23 := by omega
  interval_cases p <;> first | omega | (norm_num at hp)

-- ---- Four mutually exclusive residual hypotheses ----

/-- The 11-branch: 11 | n forces all eight primes {3, 7, 11, 13, 31, 43, 61, 67} to divide n,
    excludes 5, and forces every other odd prime divisor != 17 to be at least 41. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) → n.factorization 17 % 32 = 0 →
    padicValNat 2 n % 8 = 4 →
    (∀ m k : ℕ, Odd m → m ∣ padicValNat 2 n → Odd k → k ∣ n.factorization 17 →
      m.divisors.card + k.divisors.card ≤ padicValNat 2 n + 1) →
    3 ∣ n → ¬ 5 ∣ n → 7 ∣ n → 11 ∣ n → 13 ∣ n → 31 ∣ n → 43 ∣ n → 61 ∣ n → 67 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      p ∉ ({2, 3, 7, 11, 13, 17, 31, 43, 61, 67} : Finset ℕ) → 41 ≤ p) →
    padicValNat 2 n ≤ A

/-- The (5, 13)-branch: 5 | n and 13 | n force every other odd prime divisor != 17
    to be at least 67. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) → n.factorization 17 % 32 = 0 →
    padicValNat 2 n % 8 = 4 →
    (∀ m k : ℕ, Odd m → m ∣ padicValNat 2 n → Odd k → k ∣ n.factorization 17 →
      m.divisors.card + k.divisors.card ≤ padicValNat 2 n + 1) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      p ∉ ({2, 3, 5, 7, 13, 17} : Finset ℕ) → 67 ≤ p) →
    padicValNat 2 n ≤ A

/-- The (5, 19)-branch: 5 | n, 13 not| n, and 19 | n force every other odd prime divisor != 17
    to be at least 29, forbid 31 and 37 simultaneously, and force gaps >= 157 or >= 89. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) → n.factorization 17 % 32 = 0 →
    padicValNat 2 n % 8 = 4 →
    (∀ m k : ℕ, Odd m → m ∣ padicValNat 2 n → Odd k → k ∣ n.factorization 17 →
      m.divisors.card + k.divisors.card ≤ padicValNat 2 n + 1) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      p ∉ ({2, 3, 5, 7, 17, 19} : Finset ℕ) → 29 ≤ p) →
    ¬ (31 ∣ n ∧ 37 ∣ n) →
    (31 ∣ n → ∀ p : ℕ, p.Prime → p ∣ n →
      p ∉ ({2, 3, 5, 7, 17, 19, 31} : Finset ℕ) → 157 ≤ p) →
    (37 ∣ n → ∀ p : ℕ, p.Prime → p ∣ n →
      p ∉ ({2, 3, 5, 7, 17, 19, 37} : Finset ℕ) → 89 ≤ p) →
    padicValNat 2 n ≤ A

/-- The (5, not 13, not 19)-branch: 5 | n with 13, 19 not| n forces 31 | n and excludes 11. -/
def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) → n.factorization 17 % 32 = 0 →
    padicValNat 2 n % 8 = 4 →
    (∀ m k : ℕ, Odd m → m ∣ padicValNat 2 n → Odd k → k ∣ n.factorization 17 →
      m.divisors.card + k.divisors.card ≤ padicValNat 2 n + 1) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n → ¬ 19 ∣ n → 31 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      p ∉ ({2, 3, 5, 7, 17, 31} : Finset ℕ) → 23 ≤ p) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max 20 (max (max A1 A2) (max A3 A4)), fun n hn hS he32 ha4 hJ => ?_⟩
  by_cases ha20 : padicValNat 2 n < 20
  · exact (by omega : padicValNat 2 n ≤ 20).trans (le_max_left _ _)
  have hm20 : 20 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have h17p : Nat.Prime 17 := by norm_num
  obtain ⟨h17n, hsimple⟩ := simple_of_unique_repeated hn0 hS
  have he2 : 2 ≤ n.factorization 17 :=
    (h17p.pow_dvd_iff_le_factorization hn0).mp ((hS 17).mpr rfl).2.2
  have he8 : 8 ≤ n.factorization 17 := by omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨h17p, h17n, hn0⟩) (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have h17P : 17 ∉ P := by simp [P]
  have hmem : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → (p ∈ P ↔ p ∣ n) :=
    fun p hp h2 h17 => mem_P_iff_dvd hn0 hp h2 h17
  have h3P : 3 ∈ P := force_3 hP h17P E hm20 he8
  have h7P : 7 ∈ P := force_7 hP h17P E hm20 he8
  have h3d : 3 ∣ n := (hmem 3 (by norm_num) (by decide) (by decide)).mp h3P
  have h7d : 7 ∣ n := (hmem 7 (by norm_num) (by decide) (by decide)).mp h7P
  rcases force_5_or_11 hP h17P E hm20 he8 with h5P | h11P
  · -- Branch 5 ∈ P
    have h5d : 5 ∣ n := (hmem 5 (by norm_num) (by decide) (by decide)).mp h5P
    have h11nP : 11 ∉ P := fun h11 => not_5_and_11 hP E ⟨h5P, h11⟩
    have h11nd : ¬ 11 ∣ n := fun hd => h11nP ((hmem 11 (by norm_num) (by decide) (by decide)).mpr hd)
    by_cases h13P : 13 ∈ P
    · -- H2: 5 ∈ P, 13 ∈ P
      have h13d : 13 ∣ n := (hmem 13 (by norm_num) (by decide) (by decide)).mp h13P
      have hgap : ∀ p : ℕ, p.Prime → p ∣ n →
          p ∉ ({2, 3, 5, 7, 13, 17} : Finset ℕ) → 67 ≤ p := by
        intro p hp hpd hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hpP : p ∈ P := (hmem p hp hnot.1 hnot.2.2.2.2.2).mpr hpd
        have hgt : 63 < p := lower_gap (B := 63) (S := {3, 5, 7, 13}) (L := 128 / 65) hP E
          (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl | rfl <;> assumption)
          (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                  Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
          (by norm_num) (by norm_num) hpP
          (by simp [hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1])
        exact prime_ge_67 hp hgt
      exact (hA2 n hn hS he32 ha4 hJ h3d h5d h7d h13d hgap).trans
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
    · have h13nd : ¬ 13 ∣ n := fun hd => h13P ((hmem 13 (by norm_num) (by decide) (by decide)).mpr hd)
      by_cases h19P : 19 ∈ P
      · -- H3: 5 ∈ P, 13 ∉ P, 19 ∈ P
        have h19d : 19 ∣ n := (hmem 19 (by norm_num) (by decide) (by decide)).mp h19P
        have hgap29 : ∀ p : ℕ, p.Prime → p ∣ n →
            p ∉ ({2, 3, 5, 7, 17, 19} : Finset ℕ) → 29 ≤ p := by
          intro p hp hpd hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hpP : p ∈ P := (hmem p hp hnot.1 hnot.2.2.2.2.1).mpr hpd
          have hgt : 25 < p := lower_gap (B := 25) (S := {3, 5, 7, 19}) (L := 256 / 133) hP E
            (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl <;> assumption)
            (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                    Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
            (by norm_num) (by norm_num) hpP
            (by simp [hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.2])
          exact prime_ge_29 hp hgt
        have hnot3137 : ¬ (31 ∣ n ∧ 37 ∣ n) := by
          rintro ⟨h31d, h37d⟩
          have h31P : 31 ∈ P := (hmem 31 (by norm_num) (by decide) (by decide)).mpr h31d
          have h37P : 37 ∈ P := (hmem 37 (by norm_num) (by decide) (by decide)).mpr h37d
          refine lower_kill hP h17p E (S := {3, 5, 7, 19, 31, 37}) ?_ ?_
          · intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                Finset.prod_insert (by decide), Finset.prod_singleton]
            norm_num
        have hgap157 : 31 ∣ n → ∀ p : ℕ, p.Prime → p ∣ n →
            p ∉ ({2, 3, 5, 7, 17, 19, 31} : Finset ℕ) → 157 ≤ p := by
          intro h31d p hp hpd hnot
          have h31P : 31 ∈ P := (hmem 31 (by norm_num) (by decide) (by decide)).mpr h31d
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hpP : p ∈ P := (hmem p hp hnot.1 hnot.2.2.2.2.1).mpr hpd
          have hgt : 151 < p := lower_gap (B := 151) (S := {3, 5, 7, 19, 31}) (L := 8192 / 4123) hP E
            (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption)
            (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                    Finset.prod_singleton]; norm_num)
            (by norm_num) (by norm_num) hpP
            (by simp [hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2])
          exact prime_ge_157 hp hgt
        have hgap89 : 37 ∣ n → ∀ p : ℕ, p.Prime → p ∣ n →
            p ∉ ({2, 3, 5, 7, 17, 19, 37} : Finset ℕ) → 89 ≤ p := by
          intro h37d p hp hpd hnot
          have h37P : 37 ∈ P := (hmem 37 (by norm_num) (by decide) (by decide)).mpr h37d
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hpP : p ∈ P := (hmem p hp hnot.1 hnot.2.2.2.2.1).mpr hpd
          have hgt : 85 < p := lower_gap (B := 85) (S := {3, 5, 7, 19, 37}) (L := 512 / 259) hP E
            (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption)
            (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                    Finset.prod_singleton]; norm_num)
            (by norm_num) (by norm_num) hpP
            (by simp [hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2])
          exact prime_ge_89 hp hgt
        exact (hA3 n hn hS he32 ha4 hJ h3d h5d h7d h13nd h19d hgap29 hnot3137 hgap157 hgap89).trans
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · -- H4: 5 ∈ P, 13 ∉ P, 19 ∉ P
        have h19nd : ¬ 19 ∣ n := fun hd => h19P ((hmem 19 (by norm_num) (by decide) (by decide)).mpr hd)
        have h31P : 31 ∈ P := force_31_of_no13_no19 hP h17P E hm20 he8 h13P h19P
        have h31d : 31 ∣ n := (hmem 31 (by norm_num) (by decide) (by decide)).mp h31P
        have hgap23 : ∀ p : ℕ, p.Prime → p ∣ n →
            p ∉ ({2, 3, 5, 7, 17, 31} : Finset ℕ) → 23 ≤ p := by
          intro p hp hpd hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact prime_ge_23 hp hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1
            (fun h => h11nd (h ▸ hpd)) (fun h => h13nd (h ▸ hpd))
            hnot.2.2.2.2.1 (fun h => h19nd (h ▸ hpd))
        exact (hA4 n hn hS he32 ha4 hJ h3d h5d h7d h11nd h13nd h19nd h31d hgap23).trans
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · -- Branch 11 ∈ P (H1)
    have h11d : 11 ∣ n := (hmem 11 (by norm_num) (by decide) (by decide)).mp h11P
    have h5nP : 5 ∉ P := fun h5 => not_5_and_11 hP E ⟨h5, h11P⟩
    have h5nd : ¬ 5 ∣ n := fun hd => h5nP ((hmem 5 (by norm_num) (by decide) (by decide)).mpr hd)
    have h13P : 13 ∈ P := force_13_of_11 hP h17P E hm20 he8 h5nP
    have h31P : 31 ∈ P := force_31_of_11 hP h17P E hm20 he8 h5nP
    have h43P : 43 ∈ P := force_43_of_11 hP h17P E hm20 he8 h5nP
    have h61P : 61 ∈ P := force_61_of_11 hP h17P E hm20 he8 h5nP
    have h67P : 67 ∈ P := force_67_of_11 hP h17P E hm20 he8 h5nP
    have h13d : 13 ∣ n := (hmem 13 (by norm_num) (by decide) (by decide)).mp h13P
    have h31d : 31 ∣ n := (hmem 31 (by norm_num) (by decide) (by decide)).mp h31P
    have h43d : 43 ∣ n := (hmem 43 (by norm_num) (by decide) (by decide)).mp h43P
    have h61d : 61 ∣ n := (hmem 61 (by norm_num) (by decide) (by decide)).mp h61P
    have h67d : 67 ∣ n := (hmem 67 (by norm_num) (by decide) (by decide)).mp h67P
    have hgap41 : ∀ p : ℕ, p.Prime → p ∣ n →
        p ∉ ({2, 3, 7, 11, 13, 17, 31, 43, 61, 67} : Finset ℕ) → 41 ≤ p := by
      intro p hp hpd hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hpP : p ∈ P := (hmem p hp hnot.1 hnot.2.2.2.2.2.1).mpr hpd
      have hgt : 39 < p := lower_gap (B := 39) (S := {3, 7, 11, 13, 31, 43, 61, 67})
        (L := 195 / 100) hP E
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
        (by norm_num) (by norm_num) hpP
        (by simp [hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1,
                  hnot.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.1,
                  hnot.2.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.2])
      exact prime_ge_41 hp hgt
    exact (hA1 n hn hS he32 ha4 hJ h3d h5nd h7d h11d h13d h31d h43d h61d h67d hgap41).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H1_R3
