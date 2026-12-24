import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1.H1
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1`, targeting
`OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1.H1`):

Splits the `k = 6` disjoint `Finset.lcmInterval` non-equality subgoal into the
exact 4 reduced defect-ratio Diophantine equations via pure `Nat` arithmetic
on the 20-periodic LCM defect `g6 n = prod6 n / Finset.lcmInterval n 6`
taking values in `{12, 24, 60, 120}`:
1. `H1`: `R = 2` (`P_6(m) = 2 * P_6(n)`, corresponding to `E2`).
2. `H2`: `R = 5/2` (`2 * P_6(m) = 5 * P_6(n)`, corresponding to `E5half`).
3. `H3`: `R = 5` (`P_6(m) = 5 * P_6(n)`, corresponding to `E5`).
4. `H4`: `R = 10` (`P_6(m) = 10 * P_6(n)`, corresponding to `E10`).
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1

open Finset Nat

private def prod6 (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)

private def g6 (n : ℕ) : ℕ :=
  12 * (if n % 4 = 2 ∨ n % 4 = 3 then 2 else 1) * (if n % 5 = 4 then 5 else 1)

private lemma prime_five : Nat.Prime 5 := by decide

private lemma mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Finset.Ioc s (s + k)) : 0 < x := by
  simp only [Finset.mem_Ioc] at hx
  omega

private lemma lcmInterval_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff (s := Finset.Ioc s (s + k)) (f := id)).mp h0
  exact Nat.ne_of_gt (mem_Ioc_pos hx) (by simpa using hx0)

private lemma lcmInterval_ne_zero (s k : ℕ) : Finset.lcmInterval s k ≠ 0 :=
  Nat.ne_of_gt (lcmInterval_pos s k)

private lemma factorization_lcmInterval (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p =
      (Finset.Ioc s (s + k)).sup (fun a => a.factorization p) := by
  unfold Finset.lcmInterval
  exact Finset.factorization_lcm (fun a ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private lemma nat_dvd_sub {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a - b := by
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  exact ⟨x - y, (Nat.mul_sub_left_distrib d x y).symm⟩

private lemma prime_pow_dvd_lcmInterval_iff {s k p e : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    p ^ e ∣ Finset.lcmInterval s k ↔ ∃ y ∈ Finset.Ioc s (s + k), p ^ e ∣ y := by
  have hLpos : 0 < Finset.lcmInterval s k := lcmInterval_pos s k
  constructor
  · intro hdvd
    have he_le : e ≤ (Finset.lcmInterval s k).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLpos)).mp hdvd
    rw [factorization_lcmInterval s k p] at he_le
    have hne : (Finset.Ioc s (s + k)).Nonempty :=
      ⟨s + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc s (s + k)) hne
      (fun a => a.factorization p)
    have hy_pos : 0 < y := mem_Ioc_pos hy_mem
    refine ⟨y, hy_mem, (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy_pos)).mpr ?_⟩
    rw [← hy_eq]
    exact he_le
  · rintro ⟨y, hy_mem, hpy⟩
    exact dvd_trans hpy (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hy_mem)

private lemma dvd_of_factorization_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, p.Prime → a.factorization p ≤ b.factorization p) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha hb]
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · rw [Nat.factorization_eq_zero_of_not_prime a hp]
    exact Nat.zero_le _

private lemma eq_of_factorization_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, p.Prime → a.factorization p = b.factorization p) : a = b :=
  Nat.dvd_antisymm
    (dvd_of_factorization_le ha hb (fun p hp => (h p hp).le))
    (dvd_of_factorization_le hb ha (fun p hp => (h p hp).ge))

private lemma dvd_pow_of_mod {k p e a : ℕ} (hk : p ^ e = k) (hmod : a % k = 0) :
    p ^ e ∣ a := by
  rw [hk]
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma not_dvd_pow_of_mod {k p e a : ℕ} (hk : p ^ e = k) (hmod : a % k ≠ 0) :
    ¬ p ^ e ∣ a := by
  rw [hk]
  intro h
  exact hmod (Nat.dvd_iff_mod_eq_zero.mp h)

private lemma factorization_eq_zero_of_not_dvd {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hnd : ¬ p ∣ a) : a.factorization p = 0 := by
  by_contra hne
  have h1 : 1 ≤ a.factorization p := by omega
  have hd : p ^ 1 ∣ a := (hp.pow_dvd_iff_le_factorization ha).mpr h1
  rw [pow_one] at hd
  exact hnd hd

private lemma factorization_ge_of_pow_dvd {p e a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hd : p ^ e ∣ a) : e ≤ a.factorization p :=
  (hp.pow_dvd_iff_le_factorization ha).mp hd

private lemma factorization_lt_of_not_pow_dvd {p e a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hnd : ¬ p ^ e ∣ a) : a.factorization p < e :=
  Nat.lt_of_not_ge (fun hle => hnd ((hp.pow_dvd_iff_le_factorization ha).mpr hle))

private lemma factorization_eq_of_pow_dvd_not_succ {p e a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hd : p ^ e ∣ a) (hnd : ¬ p ^ (e + 1) ∣ a) : a.factorization p = e := by
  have h1 : e ≤ a.factorization p := factorization_ge_of_pow_dvd hp ha hd
  have h2 : a.factorization p < e + 1 := factorization_lt_of_not_pow_dvd hp ha hnd
  omega

private lemma factorization_two_of_val {c e : ℕ} (hc : c ≠ 0)
    (hd : 2 ^ e ∣ c) (hnd : ¬ 2 ^ (e + 1) ∣ c) : c.factorization 2 = e :=
  factorization_eq_of_pow_dvd_not_succ Nat.prime_two hc hd hnd

private lemma factorization_three_of_val {c e : ℕ} (hc : c ≠ 0)
    (hd : 3 ^ e ∣ c) (hnd : ¬ 3 ^ (e + 1) ∣ c) : c.factorization 3 = e :=
  factorization_eq_of_pow_dvd_not_succ Nat.prime_three hc hd hnd

private lemma factorization_five_of_val {c e : ℕ} (hc : c ≠ 0)
    (hd : 5 ^ e ∣ c) (hnd : ¬ 5 ^ (e + 1) ∣ c) : c.factorization 5 = e :=
  factorization_eq_of_pow_dvd_not_succ prime_five hc hd hnd

private lemma prod6_ne_zero (n : ℕ) : prod6 n ≠ 0 := by
  unfold prod6
  exact Nat.mul_ne_zero
    (Nat.mul_ne_zero
      (Nat.mul_ne_zero
        (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
        (by omega))
      (by omega))
    (by omega)

private lemma nat_mul_lt_mul {a b c d : ℕ} (hab : a < b) (hcd : c < d) : a * c < b * d :=
  calc
    a * c ≤ a * d := Nat.mul_le_mul_left a (Nat.le_of_lt hcd)
    _ < b * d := Nat.mul_lt_mul_of_pos_right hab (by omega)

private lemma prod6_strictMono {n m : ℕ} (hnm : n < m) : prod6 n < prod6 m := by
  unfold prod6
  have h12 : (n + 1) * (n + 2) < (m + 1) * (m + 2) := nat_mul_lt_mul (by omega) (by omega)
  have h13 : (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) :=
    nat_mul_lt_mul h12 (by omega)
  have h14 : (n + 1) * (n + 2) * (n + 3) * (n + 4) <
      (m + 1) * (m + 2) * (m + 3) * (m + 4) := nat_mul_lt_mul h13 (by omega)
  have h15 : (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) <
      (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) := nat_mul_lt_mul h14 (by omega)
  exact nat_mul_lt_mul h15 (by omega)

private lemma lcmInterval_6_factorization {n p : ℕ} (hp : p.Prime) :
    (Finset.lcmInterval n 6).factorization p =
      max (max (max (max (max ((n + 1).factorization p) ((n + 2).factorization p))
        ((n + 3).factorization p)) ((n + 4).factorization p))
        ((n + 5).factorization p)) ((n + 6).factorization p) := by
  apply Nat.le_antisymm
  · set e := (Finset.lcmInterval n 6).factorization p
    by_cases he0 : e = 0
    · omega
    · have hd : p ^ e ∣ Finset.lcmInterval n 6 :=
        (hp.pow_dvd_iff_le_factorization (lcmInterval_ne_zero n 6)).mpr (le_refl e)
      obtain ⟨y, hy_mem, hpy⟩ := (prime_pow_dvd_lcmInterval_iff (by omega) hp).mp hd
      have hy_b := Finset.mem_Ioc.mp hy_mem
      have hle_y : e ≤ y.factorization p :=
        factorization_ge_of_pow_dvd hp (by omega) hpy
      have hcases :
          y = n + 1 ∨ y = n + 2 ∨ y = n + 3 ∨ y = n + 4 ∨ y = n + 5 ∨ y = n + 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have h_le : ∀ i, 1 ≤ i → i ≤ 6 →
        (n + i).factorization p ≤ (Finset.lcmInterval n 6).factorization p := by
      intro i hi1 hi6
      have hdvd : n + i ∣ Finset.lcmInterval n 6 := by
        unfold Finset.lcmInterval
        exact Finset.dvd_lcm (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      exact (Nat.factorization_le_iff_dvd (by omega) (lcmInterval_ne_zero n 6)).mpr hdvd p
    have h1 := h_le 1 (by decide) (by decide)
    have h2 := h_le 2 (by decide) (by decide)
    have h3 := h_le 3 (by decide) (by decide)
    have h4 := h_le 4 (by decide) (by decide)
    have h5 := h_le 5 (by decide) (by decide)
    have h6 := h_le 6 (by decide) (by decide)
    omega

private lemma prod6_factorization (n p : ℕ) :
    (prod6 n).factorization p =
      (n + 1).factorization p + (n + 2).factorization p + (n + 3).factorization p +
      (n + 4).factorization p + (n + 5).factorization p + (n + 6).factorization p := by
  unfold prod6
  have h1 : n + 1 ≠ 0 := by omega
  have h2 : n + 2 ≠ 0 := by omega
  have h3 : n + 3 ≠ 0 := by omega
  have h4 : n + 4 ≠ 0 := by omega
  have h5 : n + 5 ≠ 0 := by omega
  have h6 : n + 6 ≠ 0 := by omega
  have h12 : (n + 1) * (n + 2) ≠ 0 := Nat.mul_ne_zero h1 h2
  have h123 : (n + 1) * (n + 2) * (n + 3) ≠ 0 := Nat.mul_ne_zero h12 h3
  have h1234 : (n + 1) * (n + 2) * (n + 3) * (n + 4) ≠ 0 := Nat.mul_ne_zero h123 h4
  have h12345 : (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) ≠ 0 := Nat.mul_ne_zero h1234 h5
  rw [Nat.factorization_mul h12345 h6, Finsupp.add_apply,
      Nat.factorization_mul h1234 h5, Finsupp.add_apply,
      Nat.factorization_mul h123 h4, Finsupp.add_apply,
      Nat.factorization_mul h12 h3, Finsupp.add_apply,
      Nat.factorization_mul h1 h2, Finsupp.add_apply]

private lemma pairwise_factorization_zero {n i j p : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 6) :
    (n + i).factorization p = 0 ∨ (n + j).factorization p = 0 := by
  by_cases hdi : p ∣ n + i
  · right
    apply factorization_eq_zero_of_not_dvd hp (by omega)
    intro hdj
    have hsub : p ∣ (n + j) - (n + i) := nat_dvd_sub hdj hdi
    have hpos : 0 < (n + j) - (n + i) := by omega
    have hle : p ≤ (n + j) - (n + i) := Nat.le_of_dvd hpos hsub
    omega
  · left
    exact factorization_eq_zero_of_not_dvd hp (by omega) hdi

private lemma g6_pos (n : ℕ) : 0 < g6 n := by
  unfold g6
  by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
  · rw [if_pos h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; decide
    · rw [if_neg h5]; decide
  · rw [if_neg h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; decide
    · rw [if_neg h5]; decide

private lemma g6_ne_zero (n : ℕ) : g6 n ≠ 0 :=
  Nat.ne_of_gt (g6_pos n)

private lemma g6_mem_values (n : ℕ) :
    g6 n = 12 ∨ g6 n = 24 ∨ g6 n = 60 ∨ g6 n = 120 := by
  unfold g6
  by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
  · rw [if_pos h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; decide
    · rw [if_neg h5]; decide
  · rw [if_neg h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; decide
    · rw [if_neg h5]; decide

private lemma g6_dvd_120 (n : ℕ) : g6 n ∣ 120 := by
  rcases g6_mem_values n with h | h | h | h <;> rw [h] <;> decide

private lemma g6_factorization_two (n : ℕ) :
    (g6 n).factorization 2 = if n % 4 = 2 ∨ n % 4 = 3 then 3 else 2 := by
  unfold g6
  by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
  · rw [if_pos h4, if_pos h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; exact factorization_two_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h5]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · rw [if_neg h4, if_neg h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; exact factorization_two_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h5]; exact factorization_two_of_val (by decide) (by decide) (by decide)

private lemma g6_factorization_three (n : ℕ) :
    (g6 n).factorization 3 = 1 := by
  unfold g6
  by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
  · rw [if_pos h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; exact factorization_three_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h5]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · rw [if_neg h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; exact factorization_three_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h5]; exact factorization_three_of_val (by decide) (by decide) (by decide)

private lemma g6_factorization_five (n : ℕ) :
    (g6 n).factorization 5 = if n % 5 = 4 then 1 else 0 := by
  unfold g6
  by_cases h5 : n % 5 = 4
  · rw [if_pos h5, if_pos h5]
    by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
    · rw [if_pos h4]; exact factorization_five_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h4]; exact factorization_five_of_val (by decide) (by decide) (by decide)
  · rw [if_neg h5, if_neg h5]
    by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
    · rw [if_pos h4]; exact factorization_five_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h4]; exact factorization_five_of_val (by decide) (by decide) (by decide)

private lemma not_dvd_120_of_prime_ge_seven {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ¬ p ∣ 120 := by
  intro h120
  have h1 : p ∣ 24 * 5 := by simpa using h120
  rcases hp.dvd_mul.mp h1 with h24 | h5
  · have h2 : p ∣ 8 * 3 := by simpa using h24
    rcases hp.dvd_mul.mp h2 with h8 | h3
    · have h2p : p ∣ 2 ^ 3 := by simpa using h8
      have h2' : p ∣ 2 := hp.dvd_of_dvd_pow h2p
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2'
      omega
    · have hle : p ≤ 3 := Nat.le_of_dvd (by decide) h3
      omega
  · have hle : p ≤ 5 := Nat.le_of_dvd (by decide) h5
    omega

private lemma g6_factorization_ge_seven (n : ℕ) {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (g6 n).factorization p = 0 := by
  apply factorization_eq_zero_of_not_dvd hp (g6_ne_zero n)
  intro hpg
  exact not_dvd_120_of_prime_ge_seven hp hp7 (dvd_trans hpg (g6_dvd_120 n))

private lemma max6_eq_sum6_of_pairwise_zero {a1 a2 a3 a4 a5 a6 : ℕ}
    (h12 : a1 = 0 ∨ a2 = 0) (h13 : a1 = 0 ∨ a3 = 0) (h14 : a1 = 0 ∨ a4 = 0)
    (h15 : a1 = 0 ∨ a5 = 0) (h16 : a1 = 0 ∨ a6 = 0)
    (h23 : a2 = 0 ∨ a3 = 0) (h24 : a2 = 0 ∨ a4 = 0) (h25 : a2 = 0 ∨ a5 = 0) (h26 : a2 = 0 ∨ a6 = 0)
    (h34 : a3 = 0 ∨ a4 = 0) (h35 : a3 = 0 ∨ a5 = 0) (h36 : a3 = 0 ∨ a6 = 0)
    (h45 : a4 = 0 ∨ a5 = 0) (h46 : a4 = 0 ∨ a6 = 0)
    (h56 : a5 = 0 ∨ a6 = 0) :
    max (max (max (max (max a1 a2) a3) a4) a5) a6 = a1 + a2 + a3 + a4 + a5 + a6 := by
  by_cases ha1 : a1 = 0
  · by_cases ha2 : a2 = 0
    · by_cases ha3 : a3 = 0
      · by_cases ha4 : a4 = 0
        · rcases h56 with ha5 | ha6 <;> omega
        · have ha5 : a5 = 0 := h45.resolve_left ha4
          have ha6 : a6 = 0 := h46.resolve_left ha4
          omega
      · have ha4 : a4 = 0 := h34.resolve_left ha3
        have ha5 : a5 = 0 := h35.resolve_left ha3
        have ha6 : a6 = 0 := h36.resolve_left ha3
        omega
    · have ha3 : a3 = 0 := h23.resolve_left ha2
      have ha4 : a4 = 0 := h24.resolve_left ha2
      have ha5 : a5 = 0 := h25.resolve_left ha2
      have ha6 : a6 = 0 := h26.resolve_left ha2
      omega
  · have ha2 : a2 = 0 := h12.resolve_left ha1
    have ha3 : a3 = 0 := h13.resolve_left ha1
    have ha4 : a4 = 0 := h14.resolve_left ha1
    have ha5 : a5 = 0 := h15.resolve_left ha1
    have ha6 : a6 = 0 := h16.resolve_left ha1
    omega

private lemma lcm6_mul_g6_factorization_two (n : ℕ) :
    (Finset.lcmInterval n 6).factorization 2 + (g6 n).factorization 2 =
      (prod6 n).factorization 2 := by
  rw [lcmInterval_6_factorization Nat.prime_two, prod6_factorization, g6_factorization_two]
  have h4 : n % 4 < 4 := Nat.mod_lt n (by decide)
  generalize hr : n % 4 = r at h4 ⊢
  interval_cases r
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v3 : (n + 3).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : 2 ≤ (n + 4).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v5 : (n + 5).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    omega
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v2 : (n + 2).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : 2 ≤ (n + 3).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v4 : (n + 4).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v6 : (n + 6).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    omega
  · rw [if_pos (Or.inl rfl)]
    have v1 : (n + 1).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2_ge : 2 ≤ (n + 2).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v3 : (n + 3).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v5 : (n + 5).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6_ge : 2 ≤ (n + 6).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    by_cases h8 : (n + 2) % 8 = 0
    · have v6_eq : (n + 6).factorization 2 = 2 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v2_eq : (n + 2).factorization 2 = 2 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
  · rw [if_pos (Or.inr rfl)]
    have v1_ge : 2 ≤ (n + 1).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v2 : (n + 2).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v4 : (n + 4).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5_ge : 2 ≤ (n + 5).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v6 : (n + 6).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    by_cases h8 : (n + 1) % 8 = 0
    · have v5_eq : (n + 5).factorization 2 = 2 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v1_eq : (n + 1).factorization 2 = 2 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega

private lemma lcm6_mul_g6_factorization_three (n : ℕ) :
    (Finset.lcmInterval n 6).factorization 3 + (g6 n).factorization 3 =
      (prod6 n).factorization 3 := by
  rw [lcmInterval_6_factorization Nat.prime_three, prod6_factorization, g6_factorization_three]
  have h3 : n % 3 < 3 := Nat.mod_lt n (by decide)
  generalize hr : n % 3 = r at h3 ⊢
  interval_cases r
  · have v1 : (n + 1).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3_ge : 1 ≤ (n + 3).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v4 : (n + 4).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6_ge : 1 ≤ (n + 6).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    by_cases h9 : (n + 3) % 9 = 0
    · have v6_eq : (n + 6).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v3_eq : (n + 3).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
  · have v1 : (n + 1).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2_ge : 1 ≤ (n + 2).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v3 : (n + 3).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5_ge : 1 ≤ (n + 5).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v6 : (n + 6).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    by_cases h9 : (n + 2) % 9 = 0
    · have v5_eq : (n + 5).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v2_eq : (n + 2).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
  · have v1_ge : 1 ≤ (n + 1).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v2 : (n + 2).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4_ge : 1 ≤ (n + 4).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v5 : (n + 5).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    by_cases h9 : (n + 1) % 9 = 0
    · have v4_eq : (n + 4).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v1_eq : (n + 1).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega

private lemma lcm6_mul_g6_factorization_five (n : ℕ) :
    (Finset.lcmInterval n 6).factorization 5 + (g6 n).factorization 5 =
      (prod6 n).factorization 5 := by
  rw [lcmInterval_6_factorization prime_five, prod6_factorization, g6_factorization_five]
  have h5 : n % 5 < 5 := Nat.mod_lt n (by decide)
  generalize hr : n % 5 = r at h5 ⊢
  interval_cases r
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    omega
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    omega
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    omega
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    omega
  · rw [if_pos rfl]
    have v1_ge : 1 ≤ (n + 1).factorization 5 :=
      factorization_ge_of_pow_dvd prime_five (by omega) (dvd_pow_of_mod rfl (by omega))
    have v2 : (n + 2).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6_ge : 1 ≤ (n + 6).factorization 5 :=
      factorization_ge_of_pow_dvd prime_five (by omega) (dvd_pow_of_mod rfl (by omega))
    by_cases h25 : (n + 1) % 25 = 0
    · have v6_eq : (n + 6).factorization 5 = 1 :=
        factorization_eq_of_pow_dvd_not_succ prime_five (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v1_eq : (n + 1).factorization 5 = 1 :=
        factorization_eq_of_pow_dvd_not_succ prime_five (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega

private lemma lcm6_mul_g6_eq_prod6 (n : ℕ) : Finset.lcmInterval n 6 * g6 n = prod6 n := by
  apply eq_of_factorization_eq
    (Nat.mul_ne_zero (lcmInterval_ne_zero n 6) (g6_ne_zero n)) (prod6_ne_zero n)
  intro p hp
  rw [Nat.factorization_mul (lcmInterval_ne_zero n 6) (g6_ne_zero n), Finsupp.add_apply]
  by_cases hp2 : p = 2
  · subst hp2; exact lcm6_mul_g6_factorization_two n
  · by_cases hp3 : p = 3
    · subst hp3; exact lcm6_mul_g6_factorization_three n
    · by_cases hp5 : p = 5
      · subst hp5; exact lcm6_mul_g6_factorization_five n
      · have hp7 : 7 ≤ p := by
          have h2le : 2 ≤ p := hp.two_le
          have hne4 : p ≠ 4 := by intro h4; subst h4; exact (by decide : ¬ Nat.Prime 4) hp
          have hne6 : p ≠ 6 := by intro h6; subst h6; exact (by decide : ¬ Nat.Prime 6) hp
          omega
        rw [lcmInterval_6_factorization hp, prod6_factorization,
            g6_factorization_ge_seven n hp hp7, add_zero]
        exact max6_eq_sum6_of_pairwise_zero
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp hp7 (by decide) (by decide) (by decide))

private lemma k6_ratio_exhaustive {m n : ℕ}
    (hcoll : Finset.lcmInterval m 6 = Finset.lcmInterval n 6) (hm : n + 6 ≤ m) :
    prod6 m = 2 * prod6 n ∨
    2 * prod6 m = 5 * prod6 n ∨
    prod6 m = 5 * prod6 n ∨
    prod6 m = 10 * prod6 n := by
  have hEq : g6 n * prod6 m = g6 m * prod6 n := by
    calc
      g6 n * prod6 m = g6 n * (Finset.lcmInterval m 6 * g6 m) := by rw [lcm6_mul_g6_eq_prod6]
      _ = g6 m * (Finset.lcmInterval n 6 * g6 n) := by rw [hcoll]; ring
      _ = g6 m * prod6 n := by rw [lcm6_mul_g6_eq_prod6]
  have hP_lt : prod6 n < prod6 m := prod6_strictMono (by omega)
  have hg_pos : 0 < g6 n := g6_pos n
  have hg_lt : g6 n < g6 m := by
    by_contra hle
    have hge : g6 m ≤ g6 n := Nat.le_of_not_lt hle
    have h1 : g6 m * prod6 n ≤ g6 n * prod6 n := Nat.mul_le_mul_right (prod6 n) hge
    have h2 : g6 n * prod6 n < g6 n * prod6 m := Nat.mul_lt_mul_of_pos_left hP_lt hg_pos
    omega
  rcases g6_mem_values m with hgm | hgm | hgm | hgm <;>
  rcases g6_mem_values n with hgn | hgn | hgn | hgn <;>
  rw [hgm, hgn] at hg_lt hEq
  all_goals first
    | omega
    | exact Or.inl (by omega)
    | exact Or.inr (Or.inl (by omega))
    | exact Or.inr (Or.inr (Or.inl (by omega)))
    | exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Ratio `R = 2` (`E2` elliptic curve subgoal): `P_6(m) ≠ 2 * P_6(n)` for `n + 6 ≤ m`. -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) ≠
      2 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 5/2` (`E5half` elliptic curve subgoal): `2 * P_6(m) ≠ 5 * P_6(n)` for `n + 6 ≤ m`. -/
def H2 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 5` (`E5` elliptic curve subgoal): `P_6(m) ≠ 5 * P_6(n)` for `n + 6 ≤ m`. -/
def H3 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 10` (`E10` elliptic curve subgoal): `P_6(m) ≠ 10 * P_6(n)` for `n + 6 ≤ m`. -/
def H4 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) ≠
      10 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1.H1
  try dsimp only
  intro m n hm _ _ hcoll
  rcases k6_ratio_exhaustive hcoll hm with hr2 | hr52 | hr5 | hr10
  · exact h1 m n hm hr2
  · exact h2 m n hm hr52
  · exact h3 m n hm hr5
  · exact h4 m n hm hr10

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1
