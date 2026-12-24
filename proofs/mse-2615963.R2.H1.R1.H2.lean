import OMAReductions.R_mse_2615963_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R2_H1_R1_H2

open Finset

def screen29 (p : ℕ) : Bool :=
  decide ((p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨
    p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) ∨
    (2 ≤ p ∧ p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧
     p % 11 ≠ 0 ∧ p % 13 ≠ 0 ∧ p % 17 ≠ 0 ∧ p % 19 ≠ 0 ∧ p % 23 ≠ 0 ∧ p % 29 ≠ 0))

lemma screen29_of_prime {p : ℕ} (hp : p.Prime) : screen29 p = true := by
  rw [screen29, decide_eq_true_eq]
  by_cases h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨
      p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29
  · exact Or.inl h
  · right
    push Not at h
    have hnot : ∀ q : ℕ, q.Prime → p ≠ q → p % q ≠ 0 := fun q hq hne hmod => by
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2
      · exact hq.ne_one h1
      · exact hne h2.symm
    exact ⟨hp.two_le,
      hnot 2 (by decide) h.1,
      hnot 3 (by decide) h.2.1,
      hnot 5 (by decide) h.2.2.1,
      hnot 7 (by decide) h.2.2.2.1,
      hnot 11 (by decide) h.2.2.2.2.1,
      hnot 13 (by decide) h.2.2.2.2.2.1,
      hnot 17 (by decide) h.2.2.2.2.2.2.1,
      hnot 19 (by decide) h.2.2.2.2.2.2.2.1,
      hnot 23 (by decide) h.2.2.2.2.2.2.2.2.1,
      hnot 29 (by decide) h.2.2.2.2.2.2.2.2.2⟩

def subtotal (w : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => subtotal w start k + w (start + k)

lemma subtotal_eq_sum (w : ℕ → ℕ) (a k : ℕ) :
    subtotal w a k = ∑ i ∈ range k, w (a + i) := by
  induction k with
  | zero => simp [subtotal]
  | succ k ih =>
    rw [subtotal, ih, sum_range_succ]

lemma subtotal_add (w : ℕ → ℕ) (k l : ℕ) :
    subtotal w 0 (k + l) = subtotal w 0 k + subtotal w k l := by
  simp [subtotal_eq_sum, sum_range_add]

lemma sum_range_eq_subtotal (w : ℕ → ℕ) (B : ℕ) :
    ∑ p ∈ range B, w p = subtotal w 0 B := by
  simpa using (subtotal_eq_sum w 0 B).symm

lemma ceil_major {B C p : ℕ} (hp0 : 0 < p) (hpB : p < B) :
    B * C ≤ p * (C + ((B * C + p - 1) / p - C)) := by
  have hle : C ≤ (B * C + p - 1) / p := by
    rw [Nat.le_div_iff_mul_le hp0]
    have hmul : C * p ≤ C * B := Nat.mul_le_mul_left C hpB.le
    have hcomm : C * B = B * C := Nat.mul_comm C B
    omega
  rw [Nat.add_sub_cancel' hle]
  have hrem := Nat.mod_lt (B * C + p - 1) hp0
  have hdiv := Nat.div_add_mod (B * C + p - 1) p
  omega

lemma cofactor_sieve_bound {n B C : ℕ} (S : Finset ℕ) (w : ℕ → ℕ)
    (hdiv : ∀ p ∈ S, p ∣ n)
    (hmaj : ∀ p ∈ S, B * C ≤ p * (C + w p))
    (habove : ∀ p : ℕ, ¬ (p < B) → w p = 0) :
    (B * C) * (∑ p ∈ S, n / p) ≤ n * (S.card * C + subtotal w 0 B) := by
  have hpoint : ∀ p ∈ S, (B * C) * (n / p) ≤ n * (C + w p) := by
    intro p hp
    calc (B * C) * (n / p)
        ≤ (p * (C + w p)) * (n / p) := Nat.mul_le_mul_right (n / p) (hmaj p hp)
      _ = (C + w p) * (p * (n / p)) := by ring
      _ = n * (C + w p) := by rw [Nat.mul_div_cancel' (hdiv p hp), Nat.mul_comm]
  have hcut : ∑ p ∈ S, w p = ∑ p ∈ S ∩ range B, w p := by
    symm
    apply sum_subset inter_subset_left
    intro p hp hnot
    exact habove p fun hlt => hnot (mem_inter.mpr ⟨hp, mem_range.mpr hlt⟩)
  have hsub : ∑ p ∈ S, w p ≤ subtotal w 0 B := by
    rw [hcut, ← sum_range_eq_subtotal]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => Nat.zero_le _)
  calc (B * C) * (∑ p ∈ S, n / p)
      = ∑ p ∈ S, (B * C) * (n / p) := mul_sum S _ _
    _ ≤ ∑ p ∈ S, n * (C + w p) := sum_le_sum hpoint
    _ = n * (S.card * C + ∑ p ∈ S, w p) := by
        rw [← mul_sum, sum_add_distrib]
        simp
    _ ≤ n * (S.card * C + subtotal w 0 B) := Nat.mul_le_mul_left n (Nat.add_le_add_left hsub _)

def w1 (p : ℕ) : ℕ :=
  if p < 600 ∧ screen29 p = true ∧ (p = 7 ∨ 13 ≤ p) then
    (6000000 + p - 1) / p - 10000
  else 0

def w2 (p : ℕ) : ℕ :=
  if p < 4000 ∧ screen29 p = true ∧ 5 ≤ p then
    (40000000 + p - 1) / p - 10000
  else 0

def w3 (p : ℕ) : ℕ :=
  if p < 10000 ∧ screen29 p = true ∧ p % 4 = 3 then
    (100000000 + p - 1) / p - 10000
  else 0

set_option maxRecDepth 4096 in
lemma w1_total : subtotal w1 0 600 = 4936856 := by decide +kernel

set_option maxRecDepth 4096 in
lemma w2_c0 : subtotal w2 0 1000 = 52961576 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w2_c1 : subtotal w2 1000 1000 = 2668988 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w2_c2 : subtotal w2 2000 1000 = 963134 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w2_c3 : subtotal w2 3000 1000 = 235768 := by decide +kernel

lemma w2_total : subtotal w2 0 4000 = 56829466 := by
  have h1 : subtotal w2 0 2000 = 55630564 := by
    simpa [w2_c0, w2_c1] using subtotal_add w2 1000 1000
  have h2 : subtotal w2 0 3000 = 56593698 := by
    simpa [h1, w2_c2] using subtotal_add w2 2000 1000
  simpa [h2, w2_c3] using subtotal_add w2 3000 1000

set_option maxRecDepth 4096 in
lemma w3_c0 : subtotal w3 0 1000 = 100693884 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w3_c1 : subtotal w3 1000 1000 = 4460068 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w3_c2 : subtotal w3 2000 1000 = 2308975 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w3_c3 : subtotal w3 3000 1000 = 1467836 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w3_c4 : subtotal w3 4000 1000 = 986410 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w3_c5 : subtotal w3 5000 1000 = 660019 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w3_c6 : subtotal w3 6000 1000 = 426433 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w3_c7 : subtotal w3 7000 1000 = 255619 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w3_c8 : subtotal w3 8000 1000 = 139134 := by decide +kernel
set_option maxRecDepth 4096 in
lemma w3_c9 : subtotal w3 9000 1000 = 44628 := by decide +kernel

lemma w3_total : subtotal w3 0 10000 = 111443006 := by
  have h1 : subtotal w3 0 2000 = 105153952 := by
    simpa [w3_c0, w3_c1] using subtotal_add w3 1000 1000
  have h2 : subtotal w3 0 3000 = 107462927 := by
    simpa [h1, w3_c2] using subtotal_add w3 2000 1000
  have h3 : subtotal w3 0 4000 = 108930763 := by
    simpa [h2, w3_c3] using subtotal_add w3 3000 1000
  have h4 : subtotal w3 0 5000 = 109917173 := by
    simpa [h3, w3_c4] using subtotal_add w3 4000 1000
  have h5 : subtotal w3 0 6000 = 110577192 := by
    simpa [h4, w3_c5] using subtotal_add w3 5000 1000
  have h6 : subtotal w3 0 7000 = 111003625 := by
    simpa [h5, w3_c6] using subtotal_add w3 6000 1000
  have h7 : subtotal w3 0 8000 = 111259244 := by
    simpa [h6, w3_c7] using subtotal_add w3 7000 1000
  have h8 : subtotal w3 0 9000 = 111398378 := by
    simpa [h7, w3_c8] using subtotal_add w3 8000 1000
  simpa [h8, w3_c9] using subtotal_add w3 9000 1000

end OMA.P_mse_2615963_R2_H1_R1_H2

theorem OMA.solution : OMA.R_mse_2615963_R2_H1_R1.H2 := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro hpred hsum
    have hb := OMA.P_mse_2615963_R2_H1_R1_H2.cofactor_sieve_bound
      (n := n) (B := 600) (C := 10000) n.primeFactors
      OMA.P_mse_2615963_R2_H1_R1_H2.w1
      (fun _ hp => Nat.dvd_of_mem_primeFactors hp)
      (fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors hp
        by_cases hlt : p < 600
        · simp only [OMA.P_mse_2615963_R2_H1_R1_H2.w1, hlt,
            OMA.P_mse_2615963_R2_H1_R1_H2.screen29_of_prime hpr, hpred p hp, and_self, if_true]
          exact OMA.P_mse_2615963_R2_H1_R1_H2.ceil_major (B := 600) (C := 10000) hpr.pos hlt
        · simp only [OMA.P_mse_2615963_R2_H1_R1_H2.w1, hlt, false_and, if_false, add_zero]
          omega)
      (fun p hlt => by simp [OMA.P_mse_2615963_R2_H1_R1_H2.w1, hlt])
    rw [OMA.P_mse_2615963_R2_H1_R1_H2.w1_total] at hb
    have hlt1 : 6000000 * n < 6000000 * (∑ p ∈ n.primeFactors, n / p) :=
      Nat.mul_lt_mul_of_pos_left hsum (by decide)
    have hlt2 : n * 6000000 < n * (n.primeFactors.card * 10000 + 4936856) := by
      calc n * 6000000 = 6000000 * n := Nat.mul_comm _ _
        _ < (600 * 10000) * (∑ p ∈ n.primeFactors, n / p) := hlt1
        _ ≤ n * (n.primeFactors.card * 10000 + 4936856) := hb
    have hcancel : 6000000 < n.primeFactors.card * 10000 + 4936856 :=
      (Nat.mul_lt_mul_left hn).mp hlt2
    omega
  · intro hpred hsum
    have hb := OMA.P_mse_2615963_R2_H1_R1_H2.cofactor_sieve_bound
      (n := n) (B := 4000) (C := 10000) n.primeFactors
      OMA.P_mse_2615963_R2_H1_R1_H2.w2
      (fun _ hp => Nat.dvd_of_mem_primeFactors hp)
      (fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors hp
        by_cases hlt : p < 4000
        · simp only [OMA.P_mse_2615963_R2_H1_R1_H2.w2, hlt,
            OMA.P_mse_2615963_R2_H1_R1_H2.screen29_of_prime hpr, hpred p hp, and_self, if_true]
          exact OMA.P_mse_2615963_R2_H1_R1_H2.ceil_major (B := 4000) (C := 10000) hpr.pos hlt
        · simp only [OMA.P_mse_2615963_R2_H1_R1_H2.w2, hlt, false_and, if_false, add_zero]
          omega)
      (fun p hlt => by simp [OMA.P_mse_2615963_R2_H1_R1_H2.w2, hlt])
    rw [OMA.P_mse_2615963_R2_H1_R1_H2.w2_total] at hb
    have hlt1 : 40000000 * (2 * n) < 40000000 * (∑ p ∈ n.primeFactors, n / p) :=
      Nat.mul_lt_mul_of_pos_left hsum (by decide)
    have hlt2 : n * 80000000 < n * (n.primeFactors.card * 10000 + 56829466) := by
      calc n * 80000000 = 40000000 * (2 * n) := by ring
        _ < (4000 * 10000) * (∑ p ∈ n.primeFactors, n / p) := hlt1
        _ ≤ n * (n.primeFactors.card * 10000 + 56829466) := hb
    have hcancel : 80000000 < n.primeFactors.card * 10000 + 56829466 :=
      (Nat.mul_lt_mul_left hn).mp hlt2
    omega
  · intro hpred hsum
    have hb := OMA.P_mse_2615963_R2_H1_R1_H2.cofactor_sieve_bound
      (n := n) (B := 10000) (C := 10000) n.primeFactors
      OMA.P_mse_2615963_R2_H1_R1_H2.w3
      (fun _ hp => Nat.dvd_of_mem_primeFactors hp)
      (fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors hp
        by_cases hlt : p < 10000
        · simp only [OMA.P_mse_2615963_R2_H1_R1_H2.w3, hlt,
            OMA.P_mse_2615963_R2_H1_R1_H2.screen29_of_prime hpr, hpred p hp, and_self, if_true]
          exact OMA.P_mse_2615963_R2_H1_R1_H2.ceil_major (B := 10000) (C := 10000) hpr.pos hlt
        · simp only [OMA.P_mse_2615963_R2_H1_R1_H2.w3, hlt, false_and, if_false, add_zero]
          omega)
      (fun p hlt => by simp [OMA.P_mse_2615963_R2_H1_R1_H2.w3, hlt])
    rw [OMA.P_mse_2615963_R2_H1_R1_H2.w3_total] at hb
    have hlt1 : 100000000 * (4 * n) < 100000000 * (∑ p ∈ n.primeFactors, n / p) :=
      Nat.mul_lt_mul_of_pos_left hsum (by decide)
    have hlt2 : n * 400000000 < n * (n.primeFactors.card * 10000 + 111443006) := by
      calc n * 400000000 = 100000000 * (4 * n) := by ring
        _ < (10000 * 10000) * (∑ p ∈ n.primeFactors, n / p) := hlt1
        _ ≤ n * (n.primeFactors.card * 10000 + 111443006) := hb
    have hcancel : 400000000 < n.primeFactors.card * 10000 + 111443006 :=
      (Nat.mul_lt_mul_left hn).mp hlt2
    omega
