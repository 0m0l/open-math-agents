import OMAReductions.R_Erdos886_erdos_886_R1_H2_R1_H1_R1

/- Shifted second moment for the short divisor window. We use log_factor
   from the parent reduction by @connoranderson. -/

open Finset Real Erdos886 OMA.R_Erdos886_erdos_886_R1_H2_R1_H1_R1

namespace Moment886

lemma weight {d n : ℕ} (hs : Squarefree n) (hd : d ∣ n) :
    (∑ p ∈ n.primeFactors, if p ∣ d then log p else 0) = log d := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hs.ne_zero hd
  have eq : n.primeFactors.filter (· ∣ d) = d.primeFactors := by
    ext p
    rw [mem_filter]
    exact ⟨fun h => Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors h.1, h.2, hd0⟩,
      fun h => ⟨Nat.primeFactors_mono hd hs.ne_zero h, (Nat.mem_primeFactors.mp h).2.1⟩⟩
  rw [← sum_filter, eq, log_factor (hs.squarefree_of_dvd hd)]

noncomputable def signAt (q : ℝ) (p d : ℕ) : ℝ :=
  (if p ∣ d then (1 : ℝ) else -1) + q

lemma inner {d e n : ℕ} (hs : Squarefree n) (hd : d ∣ n) (he : e ∣ n) (q : ℝ) :
    (∑ p ∈ n.primeFactors, log p * (signAt q p d * signAt q p e)) =
      4 * log (Nat.gcd d e) + 2 * (q-1) * (log d + log e) + (q-1)^2 * log n := by
  rw [← weight hs ((Nat.gcd_dvd_left d e).trans hd), ← weight hs hd,
      ← weight hs he, ← log_factor hs, ← sum_add_distrib]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : p ∣ d <;> by_cases k : p ∣ e <;>
    simp [signAt, Nat.dvd_gcd_iff, h, k] <;> ring

lemma gap {n d e : ℕ} {ε : ℝ} (hn : 0 < n)
    (hd : d ∈ Erdos886Divisors n ε 1) (he : e ∈ Erdos886Divisors n ε 1)
    (h : d < e) : log (Nat.gcd d e) ≤ (1/2 - ε) * log n := by
  have hd' := (mem_filter.mp hd).2.1
  have he' := (mem_filter.mp he).2.2
  have hpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_right d (by omega)
  have hh : Nat.gcd d e ≤ e - d := Nat.le_of_dvd (by omega)
    (Nat.dvd_sub (Nat.gcd_dvd_right d e) (Nat.gcd_dvd_left d e))
  have ha : (Nat.gcd d e : ℝ) ≤ (e : ℝ) - d := by
    rw [← Nat.cast_sub h.le]
    exact_mod_cast hh
  rw [← Real.log_rpow (show 0 < (n : ℝ) by positivity)]
  exact Real.log_le_log (by positivity) (by linarith)

lemma pair {n d e : ℕ} {ε q : ℝ} (hn : 1 < n) (hs : Squarefree n)
    (hε : ε < 1/4) (hq : q ≤ 1)
    (hd : d ∈ Erdos886Divisors n ε 1) (he : e ∈ Erdos886Divisors n ε 1) :
    (∑ p ∈ n.primeFactors, log p * (signAt q p d * signAt q p e)) ≤
      (1 - 4 * ε + q ^ 2) * log n + (if d = e then 4 * log n else 0) := by
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by positivity
  have hnL : 0 ≤ log n := log_nonneg (by exact_mod_cast hn.le)
  have low {x : ℕ} (hx : x ∈ Erdos886Divisors n ε 1) :
      (1/2 : ℝ) * log n ≤ log x := by
    rw [← log_rpow hnR]
    exact log_le_log (by positivity) (mem_filter.mp hx).2.1.le
  have hdn := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have hen := (Nat.mem_divisors.mp (mem_filter.mp he).1).1
  rw [inner hs hdn hen]
  have hshift := mul_le_mul_of_nonpos_left (show log n ≤ log d + log e by
    linarith [low hd, low he]) (show 2 * (q - 1) ≤ 0 by linarith)
  by_cases h : d = e
  · rw [if_pos h, h, Nat.gcd_self]
    have he0 := Nat.pos_of_dvd_of_pos hen hn0
    have hu : log e ≤ log n := log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hn0 hen)
    rw [h] at hshift
    linarith only [hshift, hu, mul_nonneg (show 0 ≤ 1/2 - ε by linarith) hnL]
  · rw [if_neg h]
    have hg : log (Nat.gcd d e) ≤ (1/2 - ε) * log n := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact gap hn0 hd he hlt
      · rw [Nat.gcd_comm]; exact gap hn0 he hd hgt
    linarith only [hshift, hg]

end Moment886

open Moment886

theorem OMA.solution : OMA.R_Erdos886_erdos_886_R1_H2_R1_H1_R1.H1 := by
  intro n ε q hn hs _ hε _ hq S hS
  let A := (1 - 4 * ε + q ^ 2) * log n
  change (∑ p ∈ n.primeFactors, log p * (∑ d ∈ S, signAt q p d)^2) ≤
    (S.card : ℝ) * ((S.card : ℝ) * A + 4 * log n)
  simp_rw [sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ e ∈ S, (A + (if d = e then 4 * log n else 0)) :=
      sum_le_sum fun e he => pair hn hs hε hq (hS hd) (hS he)
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]; simp [hd]
