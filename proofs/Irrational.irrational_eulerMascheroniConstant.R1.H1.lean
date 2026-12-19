import OMAReductions.R_Irrational_irrational_eulerMascheroniConstant_R1

/-!
# Proof of `Irrational.irrational_eulerMascheroniConstant.R1.H1`

Sondow's integral remainder bound for Euler's constant (`arXiv:math/0209070`),
paired with an explicit elementary Chebyshev bound `ψ x ≤ 1.498 * log 2 * x + O(√x)`.

-- Credit: @longvvy
-/

open scoped BigOperators
open Finset Real Filter Topology ArithmeticFunction

namespace OMA.Proof_Irrational_eulerMascheroniConstant_R1_H1

noncomputable def T_fn (x : ℝ) : ℝ := Real.log ((⌊x⌋₊.factorial : ℕ) : ℝ)

lemma floor_div_nat (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : ⌊x / (m : ℝ)⌋₊ = ⌊x⌋₊ / m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hmR]
    have h1 : ((⌊x⌋₊ / m : ℕ) : ℝ) * (m : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ m
    exact h1.trans (Nat.floor_le hx)
  · rw [div_lt_iff₀ hmR]
    have hlt : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / m + 1) * m := by
      have hdm := Nat.div_add_mod ⌊x⌋₊ m
      have hml := Nat.mod_lt ⌊x⌋₊ hmpos
      nlinarith
    have hltR : (⌊x⌋₊ : ℝ) + 1 ≤ ((⌊x⌋₊ / m : ℕ) + 1) * (m : ℝ) := by exact_mod_cast hlt
    linarith [Nat.lt_floor_add_one x]

lemma log_factorial_eq_sum (N : ℕ) :
    Real.log ((N.factorial : ℕ) : ℝ) = ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ← ih, Nat.factorial_succ,
      Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero N)]
    ring

lemma T_eq_sum_psi (x : ℝ) (hx : 0 ≤ x) :
    T_fn x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Chebyshev.psi (x / (m : ℝ)) := by
  unfold T_fn
  set N := ⌊x⌋₊
  rw [log_factorial_eq_sum]
  have hv : ∀ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) = ∑ d ∈ k.divisors, Λ d := fun k _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := k)).symm
  rw [Finset.sum_congr rfl hv, (Finset.sum_sigma (Finset.Icc 1 N) (fun k => k.divisors) (fun p => Λ p.2)).symm]
  have hbij : ∑ p ∈ (Finset.Icc 1 N).sigma (fun k => k.divisors), Λ p.2 =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun m => Finset.Icc 1 (N / m)), Λ p.2 := by
    refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, d⟩ hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
      have hkd : k / d * d = k := Nat.div_mul_cancel hp.2.1
      have hqpos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.1) (by omega)
      have hqle : k / d ≤ N := (Nat.div_le_self k d).trans hp.1.2
      have hdle : d ≤ N / (k / d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hkd]; exact hp.1.2)
      exact ⟨⟨hqpos, hqle⟩, ⟨hdpos, hdle⟩⟩
    · intro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hq, rfl⟩
      simp only [mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have h1 := Nat.div_mul_cancel hp₁.2.1
      have h2 := Nat.div_mul_cancel hp₂.2.1
      ext; · dsimp; rw [← h1, ← h2, hq]
      · rfl
    · intro ⟨m, d⟩ hp
      simp only [mem_sigma, mem_Icc] at hp
      have hmd_le : m * d ≤ N := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hp.2.2
        linarith [mul_comm m d]
      have hmd_pos : 1 ≤ m * d := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      refine ⟨⟨m * d, d⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hmd_pos, hmd_le⟩, dvd_mul_left d m, by omega⟩
      · simp only [Nat.mul_div_cancel _ (by omega : 0 < d)]
    · intro _ _; rfl
  rw [hbij, Finset.sum_sigma (Finset.Icc 1 N) (fun m => Finset.Icc 1 (N / m)) (fun p => Λ p.2)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfl : ⌊x / (m : ℝ)⌋₊ = N / m := floor_div_nat x hx m
  rw [Chebyshev.psi, hfl]
  rfl

lemma abel_sum_Icc (f p : ℕ → ℝ) (M : ℕ) (hf0 : f 0 = 0) (hpM : p (M + 1) = 0) :
    ∑ m ∈ Finset.Icc 1 M, f m * (p m - p (m + 1)) =
      ∑ m ∈ Finset.Icc 1 M, (f m - f (m - 1)) * p m := by
  have hgen : ∀ K : ℕ,
      ∑ m ∈ Finset.Icc 1 K, f m * (p m - p (m + 1)) =
        (∑ m ∈ Finset.Icc 1 K, (f m - f (m - 1)) * p m) - f K * p (K + 1) := by
    intro K
    induction K with
    | zero => simp [hf0]
    | succ K ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)),
          Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)), ih]
      simp only [Nat.add_sub_cancel]
      ring
  rw [hgen M, hpM, mul_zero, sub_zero]

lemma nat_div_sub_prev (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ((m / d : ℕ) : ℝ) - (((m - 1) / d : ℕ) : ℝ) = if d ∣ m then 1 else 0 := by
  have hdiv : m / d = (m - 1) / d + if d ∣ m then 1 else 0 := by
    by_cases h : d ∣ m
    · rw [if_pos h]
      obtain ⟨k, rfl⟩ := h
      have hk : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hm
      have h1 : d * k / d = k := Nat.mul_div_cancel_left k (by omega)
      have h2 : (d * k - 1) / d = k - 1 := by
        have heq : d * k - 1 = d * (k - 1) + (d - 1) := by
          have : d * k = d * (k - 1) + d := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, mul_add, mul_one]
          omega
        rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      omega
    · rw [if_neg h, add_zero]
      have hmod : 1 ≤ m % d := by
        have h0 : m % d ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        omega
      have heq : m - 1 = d * (m / d) + (m % d - 1) := by
        have := Nat.div_add_mod m d; omega
      have hlt : m % d - 1 < d := by
        have := Nat.mod_lt m (by omega : 0 < d); omega
      rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
  rw [hdiv]
  split_ifs <;> push_cast <;> ring

lemma T_eq_abel_sum (x : ℝ) (hx : 0 ≤ x) (d M : ℕ) (hd : 1 ≤ d) (hM : ⌊x⌋₊ ≤ M) :
    T_fn (x / (d : ℝ)) =
      ∑ m ∈ Finset.Icc 1 M, ((m / d : ℕ) : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
  have hpM : Chebyshev.psi (x / ((M + 1 : ℕ) : ℝ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x < ((M + 1 : ℕ) : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast Nat.succ_le_succ hM)
    have hdiv : x / ((M + 1 : ℕ) : ℝ) < 1 := (div_lt_one (by positivity)).mpr hlt
    linarith
  rw [abel_sum_Icc (fun m => ((m / d : ℕ) : ℝ)) (fun m => Chebyshev.psi (x / (m : ℝ))) M (by simp) hpM]
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      (((m / d : ℕ) : ℝ) - (((m - 1) / d : ℕ) : ℝ)) * Chebyshev.psi (x / (m : ℝ)) =
        if d ∣ m then Chebyshev.psi (x / (m : ℝ)) else 0 := by
    intro m hm
    rw [nat_div_sub_prev m d (mem_Icc.mp hm).1 hd]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hbij : ∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ m), Chebyshev.psi (x / (m : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (M / d), Chebyshev.psi ((x / (d : ℝ)) / (k : ℝ)) := by
    refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm ⊢
      have hq1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) (by omega)
      exact ⟨hq1, Nat.div_le_div_right hm.1.2⟩
    · intro m₁ h1 m₂ h2 heq
      simp only [mem_filter] at h1 h2
      rw [← Nat.div_mul_cancel h1.2, ← Nat.div_mul_cancel h2.2, heq]
    · intro k hk
      simp only [mem_Icc] at hk
      have hkd : k * d ≤ M := (Nat.le_div_iff_mul_le (by omega)).mp hk.2
      refine ⟨k * d, ?_, Nat.mul_div_cancel k (by omega)⟩
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)), hkd⟩, dvd_mul_left d k⟩
    · intro m hm
      simp only [mem_filter] at hm
      rw [div_div]
      congr 2
      have hdm : d * (m / d) = m := by rw [mul_comm]; exact Nat.div_mul_cancel hm.2
      exact_mod_cast hdm.symm
  rw [hbij, T_eq_sum_psi (x / (d : ℝ)) (by positivity)]
  have hsub : Finset.Icc 1 ⌊x / (d : ℝ)⌋₊ ⊆ Finset.Icc 1 (M / d) := by
    rw [floor_div_nat x hx d]
    exact Finset.Icc_subset_Icc_right (Nat.div_le_div_right hM)
  refine Finset.sum_subset hsub ?_
  intro k hk hnot
  simp only [mem_Icc] at hk hnot
  have hk_gt : ⌊x / (d : ℝ)⌋₊ < k := by omega
  apply Chebyshev.psi_eq_zero_of_lt_two
  have hlt : x / (d : ℝ) < (k : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hk_gt)
  have hdiv : (x / (d : ℝ)) / (k : ℝ) < 1 := (div_lt_one (by exact_mod_cast (show 0 < k by omega))).mpr hlt
  linarith

lemma nat_stirling_lower (k : ℕ) : (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) ≤ Real.log ((k.factorial : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero k)]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hlog : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) by positivity)
        have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by push_cast; field_simp [hkpos.ne']; ring
        linarith
      rw [Real.log_div (by positivity) hkpos.ne'] at hlog
      have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog hkpos.le
        have hkr : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hkpos.ne']
        linarith
      push_cast at ih hmul ⊢
      linarith

lemma nat_stirling_upper (k : ℕ) : Real.log ((k.factorial : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero k)]
    have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos hpos
    rw [Real.log_div (by positivity) (by positivity)] at hlog
    have hinv : 1 - (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))⁻¹ = 1 / ((k + 2 : ℕ) : ℝ) := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]; push_cast; ring
    rw [hinv] at hlog
    have hmul : 1 ≤ ((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by positivity)
      have h2 : ((k + 2 : ℕ) : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) = 1 := by field_simp [show ((k + 2 : ℕ) : ℝ) ≠ 0 by positivity]
      linarith
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    push_cast at ih hmul ⊢
    linarith

lemma T_bounds (y : ℝ) (hy : 0 ≤ y) :
    y * Real.log y - y - Real.log (y + 1) - 1 ≤ T_fn y ∧
      T_fn y ≤ y * Real.log y - y + Real.log (y + 1) + 2 := by
  by_cases hy1 : y < 1
  · have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    have hT : T_fn y = 0 := by simp [T_fn, hfl]
    rw [hT]
    have hlog_nonneg : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith)
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have hlogy_le : Real.log y ≤ 0 := Real.log_nonpos hy hy1.le
      have hyl_ge : y - 1 ≤ y * Real.log y := by
        have h1 := Real.one_sub_inv_le_log_of_pos hypos
        have := mul_le_mul_of_nonneg_left h1 hypos.le
        have hmul : y * (1 - y⁻¹) = y - 1 := by field_simp [hypos.ne']
        linarith
      constructor
      · nlinarith
      · linarith
  · push Not at hy1
    set k := ⌊y⌋₊
    have hk1 : 1 ≤ k := Nat.le_floor (by simpa using hy1)
    have hky : (k : ℝ) ≤ y := Nat.floor_le hy
    have hyk : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hypos : 0 < y := by linarith
    constructor
    · have hlow := nat_stirling_lower k
      have hlog_yk : Real.log (y / (k : ℝ)) ≤ y / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hypos.ne' hkpos.ne'] at hlog_yk
      have hkmul : (k : ℝ) * (Real.log y - Real.log (k : ℝ)) ≤ y - (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_yk hkpos.le
        have hr : (k : ℝ) * (y / (k : ℝ) - 1) = y - (k : ℝ) := by field_simp [hkpos.ne']
        linarith
      have hlogy_pos : 0 ≤ Real.log y := Real.log_nonneg hy1
      have hlogy_le : Real.log y ≤ Real.log (y + 1) := Real.log_le_log hypos (by linarith)
      have hdiff : (y - (k : ℝ)) * Real.log y ≤ Real.log (y + 1) := by nlinarith
      change _ ≤ Real.log ((k.factorial : ℕ) : ℝ)
      linarith
    · have hup := nat_stirling_upper k
      have hlog_k1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (y + 1) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      have hlog_y1 : Real.log ((y + 1) / y) ≤ 1 / y := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < (y + 1) / y by positivity)
        have h2 : (y + 1) / y - 1 = 1 / y := by field_simp [hypos.ne']; ring
        linarith
      rw [Real.log_div (by positivity) hypos.ne'] at hlog_y1
      have hymul : y * (Real.log (y + 1) - Real.log y) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_y1 hypos.le
        have hr : y * (1 / y) = 1 := by field_simp [hypos.ne']
        linarith
      have hlog_nonneg : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith)
      have hstep : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ≤ (y + 1) * Real.log (y + 1) := by
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ y + 1 := by push_cast; linarith
        have hlog_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
        exact mul_le_mul hk1_le hlog_k1 hlog_nn (by linarith)
      change Real.log ((k.factorial : ℕ) : ℝ) ≤ _
      linarith

def certTerms : List (ℕ × ℤ) := [(1, 5000), (2, -2500), (3, -1667), (5, -1000), (6, 833), (7, -714), (10, 500), (11, -455), (13, -251), (14, 234), (15, 205), (17, -294), (19, -110), (20, -32), (21, 119), (22, 227), (23, -217), (26, 126), (28, 62), (29, -172), (30, -102), (33, 75), (34, 52), (35, 128), (37, -113), (38, 69), (39, 50), (40, 16), (41, -120), (42, -20), (43, -31), (45, -38), (46, 109), (47, 2), (49, -2), (53, -72), (54, 4), (55, 65), (57, 37), (58, 86), (59, -85), (60, 11), (61, 6), (63, 1), (64, -1), (65, 6), (66, -38), (69, 47), (70, -39), (71, -40), (72, -10), (74, 57), (75, -4)]
def posTerms : List (ℕ × ℕ) := [(1, 5000), (6, 4998), (10, 5000), (14, 3276), (15, 3075), (21, 2499), (22, 4994), (26, 3276), (28, 1736), (33, 2475), (34, 1768), (35, 4480), (38, 2622), (39, 1950), (40, 640), (46, 5014), (47, 94), (54, 216), (55, 3575), (57, 2109), (58, 4988), (60, 660), (61, 366), (63, 63), (65, 390), (69, 3243), (74, 4218)]
def negTerms : List (ℕ × ℕ) := [(2, 5000), (3, 5001), (5, 5000), (7, 4998), (11, 5005), (13, 3263), (17, 4998), (19, 2090), (20, 640), (23, 4991), (29, 4988), (30, 3060), (37, 4181), (41, 4920), (42, 840), (43, 1333), (45, 1710), (49, 98), (53, 3816), (59, 5015), (64, 64), (66, 2508), (70, 2730), (71, 2840), (72, 720), (75, 300)]
def dropsList : List (ℕ × ℕ) := [(3, 1), (6, 3), (11, 4), (12, 3), (15, 1911), (18, 1), (21, 230), (22, 11), (34, 705), (35, 518), (36, 3), (77, 110), (87, 2611), (88, 11), (95, 1933), (96, 3), (215, 742), (216, 507), (221, 336), (261, 30), (266, 53), (267, 1), (306, 85), (377, 23), (497, 1082), (498, 3), (540, 42), (852, 532), (903, 11), (906, 3), (1005, 1079), (1007, 906), (1360, 80), (1479, 490), (1888, 134), (2193, 311), (2501, 63217)]

def S_int (m : ℕ) : ℤ :=
  (certTerms.map (fun p => (p.1 : ℤ) * p.2 * ((m / p.1 : ℕ) : ℤ))).sum

def b_int (m : ℕ) : ℤ :=
  (5000 : ℤ) - (dropsList.map (fun p => if p.1 ≤ m then (p.2 : ℤ) else 0)).sum

def sumDivNat (l : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  l.foldl (fun acc p => acc + p.2 * (m / p.1)) 0

def dropSumNat (m : ℕ) : ℕ :=
  dropsList.foldl (fun acc p => if p.1 ≤ m then acc + p.2 else acc) 0

def checkOne (m : ℕ) : Bool :=
  5000 + sumDivNat negTerms m ≤ dropSumNat m + sumDivNat posTerms m

def checkTree (start : ℕ) : ℕ → Bool
  | 0 => checkOne start
  | d + 1 => checkTree start d && checkTree (start + 2 ^ d) d

lemma check_1 : checkTree 1 9 = true := by decide
lemma check_2 : checkTree 513 9 = true := by decide
lemma check_3 : checkTree 1025 9 = true := by decide
lemma check_4 : checkTree 1537 9 = true := by decide
lemma check_5 : checkTree 2049 9 = true := by decide

lemma checkTree_spec (start depth m : ℕ) (h : checkTree start depth = true)
    (hm1 : start ≤ m) (hm2 : m < start + 2 ^ depth) : checkOne m = true := by
  induction depth generalizing start with
  | zero =>
    have hms : m = start := by simp at hm2; omega
    subst hms; exact h
  | succ d ih =>
    simp only [checkTree, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hlt : m < start + 2 ^ d
    · exact ih start h.1 hm1 hlt
    · exact ih (start + 2 ^ d) h.2 (by omega) (by omega)

lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl, List.map, List.sum_cons, ih, Nat.add_assoc]

lemma sumDivNat_eq (l : List (ℕ × ℕ)) (m : ℕ) :
    sumDivNat l m = (l.map (fun p => p.2 * (m / p.1))).sum := by
  simpa [sumDivNat] using foldl_add_eq_sum l (fun p => p.2 * (m / p.1)) 0

lemma dropSumNat_eq (m : ℕ) :
    dropSumNat m = (dropsList.map (fun p => if p.1 ≤ m then p.2 else 0)).sum := by
  have h1 : dropSumNat m = dropsList.foldl (fun acc p => acc + if p.1 ≤ m then p.2 else 0) 0 := by
    unfold dropSumNat; congr 1; funext acc p; split_ifs <;> omega
  rw [h1]
  simpa using foldl_add_eq_sum dropsList (fun p => if p.1 ≤ m then p.2 else 0) 0

lemma S_int_eq_pos_sub_neg (m : ℕ) :
    S_int m = (sumDivNat posTerms m : ℤ) - (sumDivNat negTerms m : ℤ) := by
  rw [sumDivNat_eq, sumDivNat_eq]
  unfold S_int certTerms posTerms negTerms
  simp only [List.map, List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_mul, add_zero]
  ring

lemma b_int_le_S_int_le_2500 (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2500) : b_int m ≤ S_int m := by
  have hchk : checkOne m = true := by
    by_cases h1 : m < 513
    · exact checkTree_spec 1 9 m check_1 (by omega) h1
    · by_cases h2 : m < 1025
      · exact checkTree_spec 513 9 m check_2 (by omega) h2
      · by_cases h3 : m < 1537
        · exact checkTree_spec 1025 9 m check_3 (by omega) h3
        · by_cases h4 : m < 2049
          · exact checkTree_spec 1537 9 m check_4 (by omega) h4
          · exact checkTree_spec 2049 9 m check_5 (by omega) (by omega)
  simp only [checkOne, decide_eq_true_eq] at hchk
  have hchkZ : (5000 : ℤ) + (sumDivNat negTerms m : ℤ) ≤ (dropSumNat m : ℤ) + (sumDivNat posTerms m : ℤ) := by
    exact_mod_cast hchk
  rw [S_int_eq_pos_sub_neg]
  have hdrop : (dropSumNat m : ℤ) = (dropsList.map (fun p => if p.1 ≤ m then (p.2 : ℤ) else 0)).sum := by
    rw [dropSumNat_eq]
    clear hchk hchkZ
    induction dropsList with
    | nil => simp
    | cons p t ih =>
      simp only [List.map, List.sum_cons, Nat.cast_add, ih]
      split_ifs <;> simp
  unfold b_int
  linarith

lemma b_int_le_S_int_gt_2500 (m : ℕ) (hm : 2500 < m) : b_int m ≤ S_int m := by
  have hb : b_int m = -(72725 : ℤ) := by
    unfold b_int dropsList
    simp only [List.map, List.sum_cons, List.sum_nil]
    repeat (rw [if_pos (by omega)])
    norm_num
  rw [hb]
  suffices hQ : -(72725 : ℚ) ≤ (S_int m : ℚ) by exact_mod_cast hQ
  have hterm : ∀ (n : ℕ) (q : ℤ), 1 ≤ n →
      (q : ℚ) * (m : ℚ) - (if 0 < q then ((n : ℚ) * (q : ℚ)) else 0) ≤
        (((n : ℤ) * q * ((m / n : ℕ) : ℤ) : ℤ) : ℚ) := by
    intro n q hn
    have hn0 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    have hdiv_le : ((m / n : ℕ) : ℚ) ≤ (m : ℚ) / (n : ℚ) := by
      rw [le_div_iff₀ hn0]; exact_mod_cast Nat.div_mul_le_self m n
    have hdiv_ge : (m : ℚ) / (n : ℚ) - 1 ≤ ((m / n : ℕ) : ℚ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hn0]
      have hlt : m < (m / n) * n + n := by
        have := Nat.div_add_mod m n
        have := Nat.mod_lt m (by omega : 0 < n)
        nlinarith
      have hle : (m : ℚ) ≤ ((m / n : ℕ) : ℚ) * (n : ℚ) + (n : ℚ) := by exact_mod_cast hlt.le
      linarith
    simp only [Int.cast_mul, Int.cast_natCast]
    split_ifs with hq
    · have hnq : 0 ≤ (n : ℚ) * (q : ℚ) := by
        have : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
        positivity
      have := mul_le_mul_of_nonneg_left hdiv_ge hnq
      have hmul : (n : ℚ) * (q : ℚ) * ((m : ℚ) / (n : ℚ) - 1) = (q : ℚ) * (m : ℚ) - (n : ℚ) * (q : ℚ) := by
        field_simp [hn0.ne']
      linarith
    · have hnq : (n : ℚ) * (q : ℚ) ≤ 0 := by
        have : (q : ℚ) ≤ 0 := by exact_mod_cast (not_lt.mp hq)
        exact mul_nonpos_of_nonneg_of_nonpos hn0.le this
      have := mul_le_mul_of_nonpos_left hdiv_le hnq
      have hmul : (n : ℚ) * (q : ℚ) * ((m : ℚ) / (n : ℚ)) = (q : ℚ) * (m : ℚ) := by
        field_simp [hn0.ne']
      linarith
  have hsum_le : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, 1 ≤ p.1) →
      (l.map (fun p => (p.2 : ℚ) * (m : ℚ) - (if 0 < p.2 then ((p.1 : ℚ) * (p.2 : ℚ)) else 0))).sum ≤
        ((l.map (fun p => (p.1 : ℤ) * p.2 * ((m / p.1 : ℕ) : ℤ))).sum : ℚ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons p t ih =>
      simp only [List.map, List.sum_cons, Int.cast_add]
      have h1 := hterm p.1 p.2 (hl p (by simp))
      have h2 := ih (fun x hx => hl x (by simp [hx]))
      linarith
  have hcert := hsum_le certTerms (by decide)
  have hlhs : (certTerms.map (fun p => (p.2 : ℚ) * (m : ℚ) - (if 0 < p.2 then ((p.1 : ℚ) * (p.2 : ℚ)) else 0))).sum = -(72725 : ℚ) := by
    unfold certTerms
    simp only [List.map, List.sum_cons, List.sum_nil]
    norm_num
    ring
  rw [hlhs] at hcert
  exact hcert

lemma b_int_le_S_int (m : ℕ) (hm : 1 ≤ m) : b_int m ≤ S_int m := by
  by_cases h : m ≤ 2500
  · exact b_int_le_S_int_le_2500 m hm h
  · exact b_int_le_S_int_gt_2500 m (by omega)

lemma cert_sum_q : (certTerms.map (fun p => (p.2 : ℝ))).sum = 0 := by
  unfold certTerms; simp only [List.map, List.sum_cons, List.sum_nil]; norm_num

lemma cert_log_upper :
    -(certTerms.map (fun p => (p.2 : ℝ) * Real.log (p.1 : ℝ))).sum ≤
      (1417931 : ℝ) / 200 * Real.log 2 := by
  have hlog_6 : Real.log (6 : ℝ) = Real.log (2 : ℝ) + Real.log (3 : ℝ) := by rw [show (6 : ℝ) = (2 : ℝ) * (3 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_10 : Real.log (10 : ℝ) = Real.log (2 : ℝ) + Real.log (5 : ℝ) := by rw [show (10 : ℝ) = (2 : ℝ) * (5 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_14 : Real.log (14 : ℝ) = Real.log (2 : ℝ) + Real.log (7 : ℝ) := by rw [show (14 : ℝ) = (2 : ℝ) * (7 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_15 : Real.log (15 : ℝ) = Real.log (3 : ℝ) + Real.log (5 : ℝ) := by rw [show (15 : ℝ) = (3 : ℝ) * (5 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_20 : Real.log (20 : ℝ) = (2 : ℝ) * Real.log (2 : ℝ) + Real.log (5 : ℝ) := by rw [show (20 : ℝ) = (2 : ℝ) ^ 2 * (5 : ℝ) by norm_num]; simp [Real.log_mul, Real.log_pow]
  have hlog_21 : Real.log (21 : ℝ) = Real.log (3 : ℝ) + Real.log (7 : ℝ) := by rw [show (21 : ℝ) = (3 : ℝ) * (7 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_22 : Real.log (22 : ℝ) = Real.log (2 : ℝ) + Real.log (11 : ℝ) := by rw [show (22 : ℝ) = (2 : ℝ) * (11 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_26 : Real.log (26 : ℝ) = Real.log (2 : ℝ) + Real.log (13 : ℝ) := by rw [show (26 : ℝ) = (2 : ℝ) * (13 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_28 : Real.log (28 : ℝ) = (2 : ℝ) * Real.log (2 : ℝ) + Real.log (7 : ℝ) := by rw [show (28 : ℝ) = (2 : ℝ) ^ 2 * (7 : ℝ) by norm_num]; simp [Real.log_mul, Real.log_pow]
  have hlog_30 : Real.log (30 : ℝ) = Real.log (2 : ℝ) + Real.log (3 : ℝ) + Real.log (5 : ℝ) := by rw [show (30 : ℝ) = (2 : ℝ) * (3 : ℝ) * (5 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_33 : Real.log (33 : ℝ) = Real.log (3 : ℝ) + Real.log (11 : ℝ) := by rw [show (33 : ℝ) = (3 : ℝ) * (11 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_34 : Real.log (34 : ℝ) = Real.log (2 : ℝ) + Real.log (17 : ℝ) := by rw [show (34 : ℝ) = (2 : ℝ) * (17 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_35 : Real.log (35 : ℝ) = Real.log (5 : ℝ) + Real.log (7 : ℝ) := by rw [show (35 : ℝ) = (5 : ℝ) * (7 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_38 : Real.log (38 : ℝ) = Real.log (2 : ℝ) + Real.log (19 : ℝ) := by rw [show (38 : ℝ) = (2 : ℝ) * (19 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_39 : Real.log (39 : ℝ) = Real.log (3 : ℝ) + Real.log (13 : ℝ) := by rw [show (39 : ℝ) = (3 : ℝ) * (13 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_40 : Real.log (40 : ℝ) = (3 : ℝ) * Real.log (2 : ℝ) + Real.log (5 : ℝ) := by rw [show (40 : ℝ) = (2 : ℝ) ^ 3 * (5 : ℝ) by norm_num]; simp [Real.log_mul, Real.log_pow]
  have hlog_42 : Real.log (42 : ℝ) = Real.log (2 : ℝ) + Real.log (3 : ℝ) + Real.log (7 : ℝ) := by rw [show (42 : ℝ) = (2 : ℝ) * (3 : ℝ) * (7 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_45 : Real.log (45 : ℝ) = (2 : ℝ) * Real.log (3 : ℝ) + Real.log (5 : ℝ) := by rw [show (45 : ℝ) = (3 : ℝ) ^ 2 * (5 : ℝ) by norm_num]; simp [Real.log_mul, Real.log_pow]
  have hlog_46 : Real.log (46 : ℝ) = Real.log (2 : ℝ) + Real.log (23 : ℝ) := by rw [show (46 : ℝ) = (2 : ℝ) * (23 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_49 : Real.log (49 : ℝ) = (2 : ℝ) * Real.log (7 : ℝ) := by rw [show (49 : ℝ) = (7 : ℝ) ^ 2 by norm_num]; simp [Real.log_pow]
  have hlog_54 : Real.log (54 : ℝ) = Real.log (2 : ℝ) + (3 : ℝ) * Real.log (3 : ℝ) := by rw [show (54 : ℝ) = (2 : ℝ) * (3 : ℝ) ^ 3 by norm_num]; simp [Real.log_mul, Real.log_pow]
  have hlog_55 : Real.log (55 : ℝ) = Real.log (5 : ℝ) + Real.log (11 : ℝ) := by rw [show (55 : ℝ) = (5 : ℝ) * (11 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_57 : Real.log (57 : ℝ) = Real.log (3 : ℝ) + Real.log (19 : ℝ) := by rw [show (57 : ℝ) = (3 : ℝ) * (19 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_58 : Real.log (58 : ℝ) = Real.log (2 : ℝ) + Real.log (29 : ℝ) := by rw [show (58 : ℝ) = (2 : ℝ) * (29 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_60 : Real.log (60 : ℝ) = (2 : ℝ) * Real.log (2 : ℝ) + Real.log (3 : ℝ) + Real.log (5 : ℝ) := by rw [show (60 : ℝ) = (2 : ℝ) ^ 2 * (3 : ℝ) * (5 : ℝ) by norm_num]; simp [Real.log_mul, Real.log_pow]
  have hlog_63 : Real.log (63 : ℝ) = (2 : ℝ) * Real.log (3 : ℝ) + Real.log (7 : ℝ) := by rw [show (63 : ℝ) = (3 : ℝ) ^ 2 * (7 : ℝ) by norm_num]; simp [Real.log_mul, Real.log_pow]
  have hlog_64 : Real.log (64 : ℝ) = (6 : ℝ) * Real.log (2 : ℝ) := by rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num]; simp [Real.log_pow]
  have hlog_65 : Real.log (65 : ℝ) = Real.log (5 : ℝ) + Real.log (13 : ℝ) := by rw [show (65 : ℝ) = (5 : ℝ) * (13 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_66 : Real.log (66 : ℝ) = Real.log (2 : ℝ) + Real.log (3 : ℝ) + Real.log (11 : ℝ) := by rw [show (66 : ℝ) = (2 : ℝ) * (3 : ℝ) * (11 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_69 : Real.log (69 : ℝ) = Real.log (3 : ℝ) + Real.log (23 : ℝ) := by rw [show (69 : ℝ) = (3 : ℝ) * (23 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_70 : Real.log (70 : ℝ) = Real.log (2 : ℝ) + Real.log (5 : ℝ) + Real.log (7 : ℝ) := by rw [show (70 : ℝ) = (2 : ℝ) * (5 : ℝ) * (7 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_72 : Real.log (72 : ℝ) = (3 : ℝ) * Real.log (2 : ℝ) + (2 : ℝ) * Real.log (3 : ℝ) := by rw [show (72 : ℝ) = (2 : ℝ) ^ 3 * (3 : ℝ) ^ 2 by norm_num]; simp [Real.log_mul, Real.log_pow]
  have hlog_74 : Real.log (74 : ℝ) = Real.log (2 : ℝ) + Real.log (37 : ℝ) := by rw [show (74 : ℝ) = (2 : ℝ) * (37 : ℝ) by norm_num]; simp [Real.log_mul]
  have hlog_75 : Real.log (75 : ℝ) = Real.log (3 : ℝ) + (2 : ℝ) * Real.log (5 : ℝ) := by rw [show (75 : ℝ) = (3 : ℝ) * (5 : ℝ) ^ 2 by norm_num]; simp [Real.log_mul, Real.log_pow]
  have hp_3 : Real.log (3 : ℝ) ≤ (317 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (3 : ℕ) ^ 200 ≤ 2 ^ 317 := by decide
    have hpow : ((3 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 317 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_5 : Real.log (5 : ℝ) ≤ (465 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (5 : ℕ) ^ 200 ≤ 2 ^ 465 := by decide
    have hpow : ((5 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 465 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_7 : Real.log (7 : ℝ) ≤ (562 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (7 : ℕ) ^ 200 ≤ 2 ^ 562 := by decide
    have hpow : ((7 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 562 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_11 : Real.log (11 : ℝ) ≤ (692 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (11 : ℕ) ^ 200 ≤ 2 ^ 692 := by decide
    have hpow : ((11 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 692 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_13 : Real.log (13 : ℝ) ≤ (741 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (13 : ℕ) ^ 200 ≤ 2 ^ 741 := by decide
    have hpow : ((13 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 741 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_17 : Real.log (17 : ℝ) ≤ (818 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (17 : ℕ) ^ 200 ≤ 2 ^ 818 := by decide
    have hpow : ((17 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 818 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_19 : Real.log (19 : ℝ) ≤ (850 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (19 : ℕ) ^ 200 ≤ 2 ^ 850 := by decide
    have hpow : ((19 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 850 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_23 : Real.log (23 : ℝ) ≤ (905 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (23 : ℕ) ^ 200 ≤ 2 ^ 905 := by decide
    have hpow : ((23 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 905 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_29 : Real.log (29 : ℝ) ≤ (972 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (29 : ℕ) ^ 200 ≤ 2 ^ 972 := by decide
    have hpow : ((29 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 972 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_37 : Real.log (37 : ℝ) ≤ (1042 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (37 : ℕ) ^ 200 ≤ 2 ^ 1042 := by decide
    have hpow : ((37 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1042 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_41 : Real.log (41 : ℝ) ≤ (1072 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (41 : ℕ) ^ 200 ≤ 2 ^ 1072 := by decide
    have hpow : ((41 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1072 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_43 : Real.log (43 : ℝ) ≤ (1086 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (43 : ℕ) ^ 200 ≤ 2 ^ 1086 := by decide
    have hpow : ((43 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1086 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_47 : (1110 : ℝ) / 200 * Real.log 2 ≤ Real.log (47 : ℝ) := by
    have hpowN : (2 : ℕ) ^ 1110 ≤ (47 : ℕ) ^ 200 := by decide
    have hpow : (2 : ℝ) ^ 1110 ≤ ((47 : ℝ) ^ 200) := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_53 : Real.log (53 : ℝ) ≤ (1146 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (53 : ℕ) ^ 200 ≤ 2 ^ 1146 := by decide
    have hpow : ((53 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1146 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_59 : Real.log (59 : ℝ) ≤ (1177 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (59 : ℕ) ^ 200 ≤ 2 ^ 1177 := by decide
    have hpow : ((59 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1177 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_61 : (1186 : ℝ) / 200 * Real.log 2 ≤ Real.log (61 : ℝ) := by
    have hpowN : (2 : ℕ) ^ 1186 ≤ (61 : ℕ) ^ 200 := by decide
    have hpow : (2 : ℝ) ^ 1186 ≤ ((61 : ℝ) ^ 200) := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hp_71 : Real.log (71 : ℝ) ≤ (1230 : ℝ) / 200 * Real.log 2 := by
    have hpowN : (71 : ℕ) ^ 200 ≤ 2 ^ 1230 := by decide
    have hpow : ((71 : ℝ) ^ 200) ≤ (2 : ℝ) ^ 1230 := by exact_mod_cast hpowN
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg; linarith
  have hexpand : -(certTerms.map (fun p => (p.2 : ℝ) * Real.log (p.1 : ℝ))).sum =
      (308 : ℝ) * Real.log (2 : ℝ) + (536 : ℝ) * Real.log (3 : ℝ) + (288 : ℝ) * Real.log (5 : ℝ) + (233 : ℝ) * Real.log (7 : ℝ) + (126 : ℝ) * Real.log (11 : ℝ) + (69 : ℝ) * Real.log (13 : ℝ) + (242 : ℝ) * Real.log (17 : ℝ) + (4 : ℝ) * Real.log (19 : ℝ) + (61 : ℝ) * Real.log (23 : ℝ) + (86 : ℝ) * Real.log (29 : ℝ) + (56 : ℝ) * Real.log (37 : ℝ) + (120 : ℝ) * Real.log (41 : ℝ) + (31 : ℝ) * Real.log (43 : ℝ) + (-2 : ℝ) * Real.log (47 : ℝ) + (72 : ℝ) * Real.log (53 : ℝ) + (85 : ℝ) * Real.log (59 : ℝ) + (-6 : ℝ) * Real.log (61 : ℝ) + (40 : ℝ) * Real.log (71 : ℝ) := by
    unfold certTerms
    simp only [List.map, List.sum_cons, List.sum_nil, Nat.cast_one, Real.log_one]
    norm_num
    simp only [hlog_6, hlog_10, hlog_14, hlog_15, hlog_20, hlog_21, hlog_22, hlog_26, hlog_28, hlog_30, hlog_33, hlog_34, hlog_35, hlog_38, hlog_39, hlog_40, hlog_42, hlog_45, hlog_46, hlog_49, hlog_54, hlog_55, hlog_57, hlog_58, hlog_60, hlog_63, hlog_64, hlog_65, hlog_66, hlog_69, hlog_70, hlog_72, hlog_74, hlog_75]
    ring
  rw [hexpand]
  linarith

lemma sum_b_abel (x : ℝ) (_hx : 0 ≤ x) (M : ℕ) (hM1 : ⌊x⌋₊ ≤ M) (hM2 : 2501 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (b_int m : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) =
      (5000 : ℝ) * Chebyshev.psi x - (dropsList.map (fun p => (p.2 : ℝ) * Chebyshev.psi (x / (p.1 : ℝ)))).sum := by
  have hpM : Chebyshev.psi (x / ((M + 1 : ℕ) : ℝ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x < ((M + 1 : ℕ) : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast Nat.succ_le_succ hM1)
    have hdiv : x / ((M + 1 : ℕ) : ℝ) < 1 := (div_lt_one (by positivity)).mpr hlt
    linarith
  have hgen : ∀ f : ℕ → ℝ, ∀ p : ℕ → ℝ, p (M + 1) = 0 →
      ∑ m ∈ Finset.Icc 1 M, f m * (p m - p (m + 1)) =
        f 1 * p 1 + ∑ m ∈ Finset.Icc 2 M, (f m - f (m - 1)) * p m := by
    intro f p hp
    have h1 := abel_sum_Icc (fun m => if m = 0 then 0 else f m) p M (by simp) hp
    have hlhs : ∑ m ∈ Finset.Icc 1 M, (if m = 0 then 0 else f m) * (p m - p (m + 1)) =
        ∑ m ∈ Finset.Icc 1 M, f m * (p m - p (m + 1)) :=
      Finset.sum_congr rfl fun m hm => by rw [if_neg (by have := (mem_Icc.mp hm).1; omega)]
    rw [← hlhs, h1]
    have hsp : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm2 : 2 ≤ m := (mem_Icc.mp hm).1
    rw [if_neg (by omega), if_neg (by omega)]
  rw [hgen (fun m => (b_int m : ℝ)) (fun m => Chebyshev.psi (x / (m : ℝ))) hpM]
  have hb1 : (b_int 1 : ℝ) = (5000 : ℝ) := by
    unfold b_int dropsList; simp only [List.map, List.sum_cons, List.sum_nil]; norm_num
  rw [hb1, Nat.cast_one, div_one]
  have hdiff : ∀ m : ℕ, 2 ≤ m →
      (b_int m : ℝ) - (b_int (m - 1) : ℝ) =
        -(dropsList.map (fun p => if p.1 = m then (p.2 : ℝ) else 0)).sum := by
    intro m hm
    unfold b_int
    simp only [Int.cast_sub, Int.cast_ofNat]
    suffices h : ((dropsList.map (fun p => if p.1 ≤ m then (p.2 : ℤ) else 0)).sum : ℝ) -
        ((dropsList.map (fun p => if p.1 ≤ m - 1 then (p.2 : ℤ) else 0)).sum : ℝ) =
        (dropsList.map (fun p => if p.1 = m then (p.2 : ℝ) else 0)).sum by linarith
    induction dropsList with
    | nil => simp
    | cons p t ih =>
      simp only [List.map, List.sum_cons, Int.cast_add]
      have hite : (((if p.1 ≤ m then (p.2 : ℤ) else 0) : ℤ) : ℝ) -
          (((if p.1 ≤ m - 1 then (p.2 : ℤ) else 0) : ℤ) : ℝ) =
          if p.1 = m then (p.2 : ℝ) else 0 := by
        rcases lt_trichotomy p.1 m with hlt | heq | hgt
        · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; simp
        · rw [if_pos (by omega), if_neg (by omega), if_pos heq]; simp
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
      linarith
  have hsum2 : ∑ m ∈ Finset.Icc 2 M, ((b_int m : ℝ) - (b_int (m - 1) : ℝ)) * Chebyshev.psi (x / (m : ℝ)) =
      -(dropsList.map (fun p => (p.2 : ℝ) * Chebyshev.psi (x / (p.1 : ℝ)))).sum := by
    have hstep : ∀ m ∈ Finset.Icc 2 M,
        ((b_int m : ℝ) - (b_int (m - 1) : ℝ)) * Chebyshev.psi (x / (m : ℝ)) =
          -(dropsList.map (fun p => if p.1 = m then (p.2 : ℝ) * Chebyshev.psi (x / (m : ℝ)) else 0)).sum := by
      intro m hm
      rw [hdiff m (mem_Icc.mp hm).1, neg_mul]
      congr 1
      clear hm
      induction dropsList with
      | nil => simp
      | cons p t ih =>
        simp only [List.map, List.sum_cons, add_mul, ih]
        split_ifs <;> ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib]
    congr 1
    have hswap : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, 2 ≤ p.1 ∧ p.1 ≤ M) →
        ∑ m ∈ Finset.Icc 2 M, (l.map (fun p => if p.1 = m then (p.2 : ℝ) * Chebyshev.psi (x / (m : ℝ)) else 0)).sum =
          (l.map (fun p => (p.2 : ℝ) * Chebyshev.psi (x / (p.1 : ℝ)))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.map, List.sum_cons, Finset.sum_add_distrib]
        rw [ih (fun q hq => hl q (by simp [hq]))]
        congr 1
        have hpM' : p.1 ∈ Finset.Icc 2 M := mem_Icc.mpr (hl p (by simp))
        rw [Finset.sum_ite_eq (Finset.Icc 2 M) p.1 (fun m => (p.2 : ℝ) * Chebyshev.psi (x / (m : ℝ)))]
        simp [hpM']
    exact hswap dropsList (fun p hp => by
      have hbound : 2 ≤ p.1 ∧ p.1 ≤ 2501 := by
        revert p hp; decide
      exact ⟨hbound.1, hbound.2.trans hM2⟩)
  rw [hsum2]; ring

lemma cheb_step_ineq (x : ℝ) (hx : 1 ≤ x) :
    (5000 : ℝ) * Chebyshev.psi x - (dropsList.map (fun p => (p.2 : ℝ) * Chebyshev.psi (x / (p.1 : ℝ)))).sum ≤
      (1417931 : ℝ) / 200 * Real.log 2 * x + 200000 * Real.log (x + 1) + 400000 := by
  set M := max ⌊x⌋₊ 2501
  have hM1 : ⌊x⌋₊ ≤ M := le_max_left _ _
  have hM2 : 2501 ≤ M := le_max_right _ _
  have hlow : (5000 : ℝ) * Chebyshev.psi x - (dropsList.map (fun p => (p.2 : ℝ) * Chebyshev.psi (x / (p.1 : ℝ)))).sum ≤
      (certTerms.map (fun p => ((p.1 : ℝ) * (p.2 : ℝ)) * T_fn (x / (p.1 : ℝ)))).sum := by
    rw [← sum_b_abel x (by linarith) M hM1 hM2]
    have hS : (certTerms.map (fun p => ((p.1 : ℝ) * (p.2 : ℝ)) * T_fn (x / (p.1 : ℝ)))).sum =
        ∑ m ∈ Finset.Icc 1 M, (S_int m : ℝ) * (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
      have hterm_abel : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, 1 ≤ p.1) →
          (l.map (fun p => ((p.1 : ℝ) * (p.2 : ℝ)) * T_fn (x / (p.1 : ℝ)))).sum =
            ∑ m ∈ Finset.Icc 1 M,
              ((l.map (fun p => (p.1 : ℤ) * p.2 * ((m / p.1 : ℕ) : ℤ))).sum : ℝ) *
                (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p t ih =>
          simp only [List.map, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
          rw [ih (fun q hq => hl q (by simp [hq])), T_eq_abel_sum x (by linarith) p.1 M (hl p (by simp)) hM1, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [Int.cast_mul, Int.cast_natCast]; ring
      exact hterm_abel certTerms (by decide)
    rw [hS]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmono : 0 ≤ Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)) := by
      have hle : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) := by
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by have := (mem_Icc.mp hm).1; omega)
        exact div_le_div_of_nonneg_left (by linarith) hm0 (by push_cast; linarith)
      linarith [Chebyshev.psi_mono hle]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b_int_le_S_int m (mem_Icc.mp hm).1) hmono
  have hup : (certTerms.map (fun p => ((p.1 : ℝ) * (p.2 : ℝ)) * T_fn (x / (p.1 : ℝ)))).sum ≤
      -(certTerms.map (fun p => (p.2 : ℝ) * Real.log (p.1 : ℝ))).sum * x +
        (certTerms.map (fun p => |(p.1 : ℝ) * (p.2 : ℝ)|)).sum * (Real.log (x + 1) + 2) := by
    have heach : ∀ (n : ℕ) (q : ℤ), 1 ≤ n →
        ((n : ℝ) * (q : ℝ)) * T_fn (x / (n : ℝ)) ≤
          (q : ℝ) * (x * Real.log x - x) - (q : ℝ) * Real.log (n : ℝ) * x +
            |(n : ℝ) * (q : ℝ)| * (Real.log (x + 1) + 2) := by
      intro n q hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hyn : 0 ≤ x / (n : ℝ) := by positivity
      have hTb := T_bounds (x / (n : ℝ)) hyn
      have hlog_le : Real.log (x / (n : ℝ) + 1) ≤ Real.log (x + 1) := by
        apply Real.log_le_log (by positivity)
        have : x / (n : ℝ) ≤ x := div_le_self (by linarith) (by exact_mod_cast hn)
        linarith
      have hmain : ((n : ℝ) * (q : ℝ)) * (x / (n : ℝ) * Real.log (x / (n : ℝ)) - x / (n : ℝ)) =
          (q : ℝ) * (x * Real.log x - x) - (q : ℝ) * Real.log (n : ℝ) * x := by
        rw [Real.log_div (by linarith) hn0.ne']
        field_simp [hn0.ne']; ring
      by_cases hq : 0 ≤ (n : ℝ) * (q : ℝ)
      · rw [abs_of_nonneg hq]
        have := mul_le_mul_of_nonneg_left hTb.2 hq
        have h1 : ((n : ℝ) * (q : ℝ)) * (Real.log (x / (n : ℝ) + 1) + 2) ≤ ((n : ℝ) * (q : ℝ)) * (Real.log (x + 1) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hq
        linarith
      · push Not at hq
        rw [abs_of_neg hq]
        have := mul_le_mul_of_nonpos_left hTb.1 hq.le
        have h1 : -((n : ℝ) * (q : ℝ)) * (Real.log (x / (n : ℝ) + 1) + 1) ≤ -((n : ℝ) * (q : ℝ)) * (Real.log (x + 1) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
    have hlist : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, 1 ≤ p.1) →
        (l.map (fun p => ((p.1 : ℝ) * (p.2 : ℝ)) * T_fn (x / (p.1 : ℝ)))).sum ≤
          (l.map (fun p => (p.2 : ℝ))).sum * (x * Real.log x - x) -
            (l.map (fun p => (p.2 : ℝ) * Real.log (p.1 : ℝ))).sum * x +
            (l.map (fun p => |(p.1 : ℝ) * (p.2 : ℝ)|)).sum * (Real.log (x + 1) + 2) := by
      intro l hl
      induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.map, List.sum_cons]
        have h1 := heach p.1 p.2 (hl p (by simp))
        have h2 := ih (fun q hq => hl q (by simp [hq]))
        linarith
    have hcert := hlist certTerms (by decide)
    rw [cert_sum_q, zero_mul, zero_sub] at hcert
    linarith
  have habs_le : (certTerms.map (fun p => |(p.1 : ℝ) * (p.2 : ℝ)|)).sum ≤ 200000 := by
    unfold certTerms; simp only [List.map, List.sum_cons, List.sum_nil]; norm_num
  have hlog_nn : 0 ≤ Real.log (x + 1) + 2 := by
    have : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    linarith
  have h1 := mul_le_mul_of_nonneg_right cert_log_upper (by linarith : 0 ≤ x)
  have h2 := mul_le_mul_of_nonneg_right habs_le hlog_nn
  linarith

lemma psi_le_linear_add_sqrt :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 ≤ x →
      Chebyshev.psi x ≤ (1498 / 1000 * Real.log 2) * x + B * Real.sqrt x := by
  refine ⟨1000, by norm_num, fun x hx => ?_⟩
  suffices hN : ∀ N : ℕ, ∀ y : ℝ, 0 ≤ y → ⌊y⌋₊ = N →
      Chebyshev.psi y ≤ (1498 / 1000 * Real.log 2) * y + 1000 * Real.sqrt y by
    exact hN ⌊x⌋₊ x hx rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro y hy hfl
    by_cases hy2 : y < 2
    · rw [Chebyshev.psi_eq_zero_of_lt_two hy2]
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    · push Not at hy2
      have hstep := cheb_step_ineq y (by linarith)
      have hdrops_le : (dropsList.map (fun p => (p.2 : ℝ) * Chebyshev.psi (y / (p.1 : ℝ)))).sum ≤
          (dropsList.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum * ((1498 / 1000 * Real.log 2) * y) +
            (dropsList.map (fun p => (p.2 : ℝ) / (Nat.sqrt p.1 : ℝ))).sum * (1000 * Real.sqrt y) := by
        have hlist : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, 3 ≤ p.1) →
            (l.map (fun p => (p.2 : ℝ) * Chebyshev.psi (y / (p.1 : ℝ)))).sum ≤
              (l.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum * ((1498 / 1000 * Real.log 2) * y) +
                (l.map (fun p => (p.2 : ℝ) / (Nat.sqrt p.1 : ℝ))).sum * (1000 * Real.sqrt y) := by
          intro l hl
          induction l with
          | nil => simp
          | cons p t ih_l =>
            simp only [List.map, List.sum_cons, add_mul]
            have hp3 : 3 ≤ p.1 := hl p (by simp)
            have hppos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
            have hfl_lt : ⌊y / (p.1 : ℝ)⌋₊ < N := by
              rw [floor_div_nat y hy p.1, hfl]
              have hN2 : 2 ≤ N := by rw [← hfl]; exact Nat.le_floor (by simpa using hy2)
              exact Nat.div_lt_self (by omega) (by omega)
            have hih := ih ⌊y / (p.1 : ℝ)⌋₊ hfl_lt (y / (p.1 : ℝ)) (by positivity) rfl
            have hsqrt_le : Real.sqrt (y / (p.1 : ℝ)) ≤ Real.sqrt y / (Nat.sqrt p.1 : ℝ) := by
              rw [Real.sqrt_div hy]
              have hsq_pos : (0 : ℝ) < (Nat.sqrt p.1 : ℝ) := by
                exact_mod_cast Nat.sqrt_pos.mpr (by omega)
              have hsq_le : (Nat.sqrt p.1 : ℝ) ≤ Real.sqrt (p.1 : ℝ) := by
                rw [Real.le_sqrt (by positivity) (by positivity), sq]
                exact_mod_cast Nat.sqrt_le p.1
              exact div_le_div_of_nonneg_left (Real.sqrt_nonneg y) hsq_pos hsq_le
            have hp_bound : (p.2 : ℝ) * Chebyshev.psi (y / (p.1 : ℝ)) ≤
                ((p.2 : ℝ) / (p.1 : ℝ)) * ((1498 / 1000 * Real.log 2) * y) +
                  ((p.2 : ℝ) / (Nat.sqrt p.1 : ℝ)) * (1000 * Real.sqrt y) := by
              have h1 := mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg (α := ℝ) p.2)
              have h2 : (p.2 : ℝ) * (1000 * Real.sqrt (y / (p.1 : ℝ))) ≤
                  (p.2 : ℝ) * (1000 * (Real.sqrt y / (Nat.sqrt p.1 : ℝ))) := by
                gcongr
              have h3 : (p.2 : ℝ) * ((1498 / 1000 * Real.log 2) * (y / (p.1 : ℝ))) =
                  ((p.2 : ℝ) / (p.1 : ℝ)) * ((1498 / 1000 * Real.log 2) * y) := by ring
              have h4 : (p.2 : ℝ) * (1000 * (Real.sqrt y / (Nat.sqrt p.1 : ℝ))) =
                  ((p.2 : ℝ) / (Nat.sqrt p.1 : ℝ)) * (1000 * Real.sqrt y) := by ring
              linarith
            have htail := ih_l (fun q hq => hl q (by simp [hq]))
            linarith
        exact hlist dropsList (by decide)
      have hrat_x : (1417931 : ℝ) / 200 +
          (dropsList.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum * (1498 / 1000) ≤
            (5000 : ℝ) * (1498 / 1000) := by
        unfold dropsList; simp only [List.map, List.sum_cons, List.sum_nil]; norm_num
      have hrat_sq : (dropsList.map (fun p => (p.2 : ℝ) / (Nat.sqrt p.1 : ℝ))).sum ≤ 3100 := by
        unfold dropsList; simp only [List.map, List.sum_cons, List.sum_nil]; norm_num
      have hlog_sq : 200000 * Real.log (y + 1) + 400000 ≤ 1900 * (1000 * Real.sqrt y) := by
        have hsq2 : 1 ≤ Real.sqrt y := by rw [Real.le_sqrt (by norm_num) hy]; linarith
        have h1 : Real.log (y + 1) ≤ 2 * Real.sqrt y := by
          have hl := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (y + 1) by positivity)
          have h2 : Real.log (y + 1) = 2 * Real.log (Real.sqrt (y + 1)) := by
            rw [Real.log_sqrt (by linarith)]; ring
          have h3 : Real.sqrt (y + 1) ≤ Real.sqrt y + 1 := by
            rw [Real.sqrt_le_iff]
            exact ⟨by positivity, by nlinarith [Real.sq_sqrt hy]⟩
          linarith
        linarith
      have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hx_term : (1417931 : ℝ) / 200 * Real.log 2 * y +
          (dropsList.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum * ((1498 / 1000 * Real.log 2) * y) ≤
            (5000 : ℝ) * ((1498 / 1000 * Real.log 2) * y) := by
        have := mul_le_mul_of_nonneg_right hrat_x (mul_nonneg hlog2_pos hy)
        linarith
      have hsq_term : (dropsList.map (fun p => (p.2 : ℝ) / (Nat.sqrt p.1 : ℝ))).sum * (1000 * Real.sqrt y) ≤
          3100 * (1000 * Real.sqrt y) :=
        mul_le_mul_of_nonneg_right hrat_sq (by positivity)
      linarith

theorem cheb_lcmUpto_bound :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (3 : ℝ) * (Nat.lcmUpto (2 * n) : ℝ) / (16 : ℝ) ^ n < (1 / 2 : ℝ) ^ n := by
  obtain ⟨B, hB0, hpsi⟩ := psi_le_linear_add_sqrt
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have hlog3 : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1000 * B + 2000) ^ 2)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hnsq : 1000 * B + 2000 < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    linarith
  have hsqrt2 : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hpsi_n := hpsi (2 * (n : ℝ)) (by positivity)
  rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring] at hpsi_n
  rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi_n
  have hdn_pos : (0 : ℝ) < (Nat.lcmUpto (2 * n) : ℝ) := by exact_mod_cast Nat.lcmUpto_pos (2 * n)
  rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hdn_pos.ne',
      Real.log_pow, Real.log_pow]
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [h16, hhalf]
  have hn_sq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
  have hgap : B * Real.sqrt ((2 * n : ℕ) : ℝ) + Real.log 3 < (4 / 1000 * Real.log 2) * (n : ℝ) := by
    have hsq_pos : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn1
    have h2n_eq : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [h2n_eq]
    have hmain : B * (2 * Real.sqrt (n : ℝ)) + 2 < (2 / 1000) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
      nlinarith
    have hBmul : B * Real.sqrt (2 * (n : ℝ)) ≤ B * (2 * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt2 hB0
    have hcoef : (2 / 1000 : ℝ) * (n : ℝ) < (4 / 1000 * Real.log 2) * (n : ℝ) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    linarith
  have h2n_eq : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have hpsi_n' : Real.log (Nat.lcmUpto (2 * n) : ℝ) ≤
      (2996 / 1000 * Real.log 2) * (n : ℝ) + B * Real.sqrt ((2 * n : ℕ) : ℝ) := by
    have : (1498 / 1000 * Real.log 2) * ((2 * n : ℕ) : ℝ) = (2996 / 1000 * Real.log 2) * (n : ℝ) := by
      rw [h2n_eq]; ring
    linarith
  linarith

noncomputable def d_fn (n : ℕ) : ℕ := (Finset.Icc 1 (2 * n)).lcm id

noncomputable def L_fn (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    ∑ i ∈ Finset.Icc 0 (min (k - 1) (n - k)),
      ∑ j ∈ Finset.Icc (i + 1) (n - i),
        ((2 * (d_fn n / j) * (n.choose i) ^ 2 : ℕ) : ℝ) * Real.log (n + k : ℕ)

noncomputable def z_fn (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 0 n, (n.choose i) ^ 2 * ∑ j ∈ Finset.Icc 1 (n + i), (d_fn n / j)

noncomputable def R_fn (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) / ∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ))

noncomputable def a_fn (n i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (n.choose i : ℝ)

noncomputable def b_fn (n i : ℕ) : ℝ :=
  2 * ((n.choose i : ℝ) ^ 2) * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ))

noncomputable def F_fn (n : ℕ) (x : ℝ) : ℝ :=
  -(∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) / (x + (i : ℝ))) +
    ∑ i ∈ Finset.Icc 0 n, b_fn n i * Real.log (x + (i : ℝ))

lemma prod_Icc_eq_factorial (m : ℕ) : ∏ k ∈ Finset.Icc 1 m, (k : ℝ) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih, Nat.factorial_succ]
    push_cast; ring

lemma R_fn_succ (n : ℕ) (x : ℝ) (hx : ∀ j ∈ Finset.Icc 0 (n + 1), x + (j : ℝ) ≠ 0) :
    R_fn (n + 1) x = R_fn n x - R_fn n (x + 1) := by
  unfold R_fn
  have hprod_shift : ∏ j ∈ Finset.Icc 0 n, (x + 1 + (j : ℝ)) =
      ∏ j ∈ Finset.Icc 1 (n + 1), (x + (j : ℝ)) := by
    refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro j hj; simp only [mem_Icc] at hj; exact ⟨j - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; push_cast; ring
  rw [hprod_shift]
  have h1 : ∏ j ∈ Finset.Icc 0 (n + 1), (x + (j : ℝ)) =
      (∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ))) * (x + ((n + 1 : ℕ) : ℝ)) := by
    rw [← Finset.prod_Icc_succ_top (by omega : 0 ≤ n + 1)]
  have h2 : ∏ j ∈ Finset.Icc 0 (n + 1), (x + (j : ℝ)) =
      (x + (0 : ℕ)) * ∏ j ∈ Finset.Icc 1 (n + 1), (x + (j : ℝ)) := by
    have hsplit : Finset.Icc 0 (n + 1) = insert 0 (Finset.Icc 1 (n + 1)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
  have hp0 : ∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => hx j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)
  have hp1 : ∏ j ∈ Finset.Icc 1 (n + 1), (x + (j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => hx j (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hj).2⟩)
  have hpf : ∏ j ∈ Finset.Icc 0 (n + 1), (x + (j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hx
  rw [div_sub_div _ _ hp0 hp1, div_eq_div_iff hpf (mul_ne_zero hp0 hp1)]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1' : (∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ))) * (x + (n : ℝ) + 1) =
      ∏ j ∈ Finset.Icc 0 (n + 1), (x + (j : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h1.symm
  have h2' : x * ∏ j ∈ Finset.Icc 1 (n + 1), (x + (j : ℝ)) =
      ∏ j ∈ Finset.Icc 0 (n + 1), (x + (j : ℝ)) := by
    simpa [Nat.cast_zero, add_zero] using h2.symm
  calc ((n : ℝ) + 1) * (n.factorial : ℝ) *
        ((∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ))) * ∏ j ∈ Finset.Icc 1 (n + 1), (x + (j : ℝ)))
      = (n.factorial : ℝ) * (((∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ))) * (x + (n : ℝ) + 1)) *
          (∏ j ∈ Finset.Icc 1 (n + 1), (x + (j : ℝ))) -
        (∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ))) *
          (x * ∏ j ∈ Finset.Icc 1 (n + 1), (x + (j : ℝ)))) := by ring
    _ = ((n.factorial : ℝ) * ∏ j ∈ Finset.Icc 1 (n + 1), (x + (j : ℝ)) -
          (∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ))) * (n.factorial : ℝ)) *
          ∏ j ∈ Finset.Icc 0 (n + 1), (x + (j : ℝ)) := by rw [h1', h2']; ring

lemma R_eq_sum (n : ℕ) (x : ℝ) (hx : ∀ j ∈ Finset.Icc 0 n, x + (j : ℝ) ≠ 0) :
    R_fn n x = ∑ i ∈ Finset.Icc 0 n, a_fn n i / (x + (i : ℝ)) := by
  induction n generalizing x with
  | zero =>
    simp [R_fn, a_fn]
  | succ n ih =>
    rw [R_fn_succ n x hx]
    have hx0 : ∀ j ∈ Finset.Icc 0 n, x + (j : ℝ) ≠ 0 :=
      fun j hj => hx j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)
    have hx1 : ∀ j ∈ Finset.Icc 0 n, (x + 1) + (j : ℝ) ≠ 0 := by
      intro j hj
      have := hx (j + 1) (mem_Icc.mpr ⟨by omega, by have := (mem_Icc.mp hj).2; omega⟩)
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using this
    rw [ih x hx0, ih (x + 1) hx1]
    have hshift : ∑ i ∈ Finset.Icc 0 n, a_fn n i / (x + 1 + (i : ℝ)) =
        ∑ i ∈ Finset.Icc 1 (n + 1), a_fn n (i - 1) / (x + (i : ℝ)) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro i hi; simp only [mem_Icc] at hi; exact ⟨i - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; simp only [Nat.add_sub_cancel]; push_cast; ring_nf
    rw [hshift]
    have hsplit_left : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hsplit_right : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hsplit_all : Finset.Icc 0 (n + 1) = insert 0 (insert (n + 1) (Finset.Icc 1 n)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit_left, Finset.sum_insert (by simp), hsplit_right, Finset.sum_insert (by simp)]
    rw [hsplit_all, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h0 : a_fn n 0 = a_fn (n + 1) 0 := by simp [a_fn]
    have htop : -a_fn n n = a_fn (n + 1) (n + 1) := by
      simp [a_fn, pow_succ]
    have hmid : ∑ i ∈ Finset.Icc 1 n, a_fn n i / (x + (i : ℝ)) -
        ∑ i ∈ Finset.Icc 1 n, a_fn n (i - 1) / (x + (i : ℝ)) =
        ∑ i ∈ Finset.Icc 1 n, a_fn (n + 1) i / (x + (i : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [mem_Icc] at hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [← sub_div]
      congr 1
      simp only [a_fn, Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    simp only [Nat.add_sub_cancel]
    rw [← h0, ← htop]
    have hdiv : -a_fn n n / (x + ((n + 1 : ℕ) : ℝ)) = -(a_fn n n / (x + ((n + 1 : ℕ) : ℝ))) := neg_div _ _
    rw [hdiv]
    linarith [hmid]

lemma prod_erase_sub (n i : ℕ) (hi : i ≤ n) :
    ∏ r ∈ (Finset.Icc 0 n).erase i, ((r : ℝ) - (i : ℝ)) =
      (-1 : ℝ) ^ i * (i.factorial : ℝ) * ((n - i).factorial : ℝ) := by
  have hsplit : (Finset.Icc 0 n).erase i =
      Finset.Ico 0 i ∪ Finset.Icc (i + 1) n := by
    ext r; simp only [mem_erase, mem_Icc, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 i) (Finset.Icc (i + 1) n) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [mem_Ico, mem_Icc] at hr1 hr2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ r ∈ Finset.Ico 0 i, ((r : ℝ) - (i : ℝ)) = (-1 : ℝ) ^ i * (i.factorial : ℝ) := by
    have hbij : ∏ r ∈ Finset.Ico 0 i, ((r : ℝ) - (i : ℝ)) =
        ∏ k ∈ Finset.Icc 1 i, -((k : ℝ)) := by
      refine Finset.prod_bij (fun r _ => i - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_Ico, mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_Ico] at hr₁ hr₂; omega
      · intro k hk; simp only [mem_Icc] at hk
        exact ⟨i - k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; simp only [mem_Ico] at hr
        rw [Nat.cast_sub hr.2.le]; ring
    rw [hbij, Finset.prod_neg, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    rw [prod_Icc_eq_factorial]
  have hright : ∏ r ∈ Finset.Icc (i + 1) n, ((r : ℝ) - (i : ℝ)) = ((n - i).factorial : ℝ) := by
    have hbij : ∏ r ∈ Finset.Icc (i + 1) n, ((r : ℝ) - (i : ℝ)) =
        ∏ k ∈ Finset.Icc 1 (n - i), (k : ℝ) := by
      refine Finset.prod_bij (fun r _ => r - i) ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_Icc] at hr₁ hr₂; omega
      · intro k hk; simp only [mem_Icc] at hk
        exact ⟨k + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; simp only [mem_Icc] at hr
        rw [Nat.cast_sub (by omega)]
    rw [hbij, prod_Icc_eq_factorial]
  rw [hleft, hright]

lemma sum_inv_erase_sub (n i : ℕ) (hi : i ≤ n) :
    ∑ r ∈ (Finset.Icc 0 n).erase i, ((r : ℝ) - (i : ℝ))⁻¹ =
      (harmonic (n - i) : ℝ) - (harmonic i : ℝ) := by
  have hsplit : (Finset.Icc 0 n).erase i =
      Finset.Ico 0 i ∪ Finset.Icc (i + 1) n := by
    ext r; simp only [mem_erase, mem_Icc, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 i) (Finset.Icc (i + 1) n) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [mem_Ico, mem_Icc] at hr1 hr2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hharm (m : ℕ) : (harmonic m : ℝ) = ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  have hleft : ∑ r ∈ Finset.Ico 0 i, ((r : ℝ) - (i : ℝ))⁻¹ = -(harmonic i : ℝ) := by
    rw [hharm, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun r _ => i - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_Ico, mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_Ico] at hr₁ hr₂; omega
    · intro k hk; simp only [mem_Icc] at hk
      exact ⟨i - k, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [mem_Ico] at hr
      rw [Nat.cast_sub hr.2.le, ← inv_neg]; congr 1; ring
  have hright : ∑ r ∈ Finset.Icc (i + 1) n, ((r : ℝ) - (i : ℝ))⁻¹ = (harmonic (n - i) : ℝ) := by
    rw [hharm]
    refine Finset.sum_bij (fun r _ => r - i) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_Icc] at hr₁ hr₂; omega
    · intro k hk; simp only [mem_Icc] at hk
      exact ⟨k + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [mem_Icc] at hr
      rw [Nat.cast_sub (by omega)]
  rw [hleft, hright]; ring

lemma sum_a_div_sub (n i : ℕ) (hi : i ≤ n) :
    ∑ r ∈ (Finset.Icc 0 n).erase i, a_fn n r / ((r : ℝ) - (i : ℝ)) =
      a_fn n i * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)) := by
  let S := (Finset.Icc 0 n).erase i
  let g : ℝ → ℝ := fun x => (n.factorial : ℝ) * ∏ r ∈ S, (x + (r : ℝ))⁻¹
  let h : ℝ → ℝ := fun x => ∑ r ∈ S, a_fn n r / (x + (r : ℝ))
  let x₀ : ℝ := -(i : ℝ)
  have hne : ∀ r ∈ S, x₀ + (r : ℝ) ≠ 0 := by
    intro r hr
    simp only [S, mem_erase, mem_Icc] at hr
    have : (r : ℝ) ≠ (i : ℝ) := Nat.cast_injective.ne hr.1
    dsimp only [x₀]; intro h0; apply this; linarith
  have hgx₀ : g x₀ = a_fn n i := by
    dsimp only [g, x₀]
    rw [Finset.prod_inv_distrib]
    have hprod : ∏ r ∈ S, (-(i : ℝ) + (r : ℝ)) =
        (-1 : ℝ) ^ i * (i.factorial : ℝ) * ((n - i).factorial : ℝ) := by
      convert prod_erase_sub n i hi using 2 with r
      ring
    rw [hprod]
    have hch := Nat.choose_mul_factorial_mul_factorial hi
    have hchR : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hch
    have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hnf : ((n - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    have hpow : (-1 : ℝ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
    have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [a_fn, ← hchR]
    field_simp [hif, hnf, hpow]
    rw [hsq]; ring
  have hd_prod : HasDerivAt g
      ((n.factorial : ℝ) * ∑ r ∈ S,
        (∏ s ∈ S.erase r, (x₀ + (s : ℝ))⁻¹) * (-((x₀ + (r : ℝ)) ^ 2)⁻¹)) x₀ := by
    have h1 : ∀ r ∈ S, HasDerivAt (fun x : ℝ => (x + (r : ℝ))⁻¹) (-((x₀ + (r : ℝ)) ^ 2)⁻¹) x₀ := by
      intro r hr
      have ha : HasDerivAt (fun x : ℝ => x + (r : ℝ)) 1 x₀ := (hasDerivAt_id x₀).add_const (r : ℝ)
      refine (ha.inv (hne r hr)).congr_deriv ?_
      ring
    have hp := HasDerivAt.finsetProd h1
    have hp' : HasDerivAt (fun x => ∏ r ∈ S, (x + (r : ℝ))⁻¹)
        (∑ r ∈ S, (∏ s ∈ S.erase r, (x₀ + (s : ℝ))⁻¹) * (-((x₀ + (r : ℝ)) ^ 2)⁻¹)) x₀ := by
      refine (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp)).congr_deriv ?_
      simp [smul_eq_mul]
    exact hp'.const_mul (n.factorial : ℝ)
  have hderiv_val : (n.factorial : ℝ) * ∑ r ∈ S,
      (∏ s ∈ S.erase r, (x₀ + (s : ℝ))⁻¹) * (-((x₀ + (r : ℝ)) ^ 2)⁻¹) =
      a_fn n i * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)) := by
    have hterm : ∀ r ∈ S,
        (∏ s ∈ S.erase r, (x₀ + (s : ℝ))⁻¹) * (-((x₀ + (r : ℝ)) ^ 2)⁻¹) =
          -(∏ s ∈ S, (x₀ + (s : ℝ))⁻¹) * (x₀ + (r : ℝ))⁻¹ := by
      intro r hr
      have hpr : ∏ s ∈ S, (x₀ + (s : ℝ))⁻¹ = (x₀ + (r : ℝ))⁻¹ * ∏ s ∈ S.erase r, (x₀ + (s : ℝ))⁻¹ :=
        (Finset.mul_prod_erase S _ hr).symm
      rw [hpr]
      have hnr := hne r hr
      field_simp [hnr]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum : ∑ r ∈ S, (x₀ + (r : ℝ))⁻¹ = (harmonic (n - i) : ℝ) - (harmonic i : ℝ) := by
      convert sum_inv_erase_sub n i hi using 2 with r
      dsimp only [x₀]; ring
    rw [hsum]
    calc (n.factorial : ℝ) * (-(∏ s ∈ S, (x₀ + (s : ℝ))⁻¹) * ((harmonic (n - i) : ℝ) - (harmonic i : ℝ)))
        = g x₀ * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)) := by dsimp only [g]; ring
      _ = a_fn n i * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)) := by rw [hgx₀]
  rw [hderiv_val] at hd_prod
  have hge : g =ᶠ[𝓝 x₀] fun x => a_fn n i + (x + (i : ℝ)) * h x := by
    have hmem : Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2) ∈ 𝓝 x₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with x hx
    by_cases hxi : x = x₀
    · subst hxi; simp [hgx₀, x₀]
    · have hne_all : ∀ j ∈ Finset.Icc 0 n, x + (j : ℝ) ≠ 0 := by
        intro j hj
        by_cases hji : j = i
        · subst hji; intro h0; apply hxi; dsimp only [x₀]; linarith
        · have hdiff : |(j : ℝ) - (i : ℝ)| ≥ 1 := by
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
              rw [abs_of_pos (by linarith)]; linarith
          have hxabs : |x - x₀| < 1 / 2 := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
          intro h0
          have : x - x₀ = -((j : ℝ) - (i : ℝ)) := by dsimp only [x₀]; linarith
          rw [this, abs_neg] at hxabs
          linarith
      have hR := R_eq_sum n x hne_all
      have hi_mem : i ∈ Finset.Icc 0 n := mem_Icc.mpr ⟨Nat.zero_le i, hi⟩
      have hprod_split : ∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ)) =
          (x + (i : ℝ)) * ∏ r ∈ S, (x + (r : ℝ)) := (Finset.mul_prod_erase _ _ hi_mem).symm
      have hsum_split : ∑ j ∈ Finset.Icc 0 n, a_fn n j / (x + (j : ℝ)) =
          a_fn n i / (x + (i : ℝ)) + h x := (Finset.add_sum_erase _ _ hi_mem).symm
      have hxi0 : x + (i : ℝ) ≠ 0 := hne_all i hi_mem
      have hgx : g x = (x + (i : ℝ)) * R_fn n x := by
        dsimp only [g, R_fn]
        rw [hprod_split, Finset.prod_inv_distrib]
        have hpS : ∏ r ∈ S, (x + (r : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r hr => hne_all r (Finset.mem_of_mem_erase hr)
        field_simp [hxi0, hpS]
      rw [hgx, hR, hsum_split]
      field_simp [hxi0]
  have hd_h : ∃ h', HasDerivAt h h' x₀ := by
    refine ⟨∑ r ∈ S, a_fn n r * (-((x₀ + (r : ℝ)) ^ 2)⁻¹), ?_⟩
    have h1 : ∀ r ∈ S, HasDerivAt (fun x : ℝ => a_fn n r / (x + (r : ℝ)))
        (a_fn n r * (-((x₀ + (r : ℝ)) ^ 2)⁻¹)) x₀ := by
      intro r hr
      have ha : HasDerivAt (fun x : ℝ => x + (r : ℝ)) 1 x₀ := (hasDerivAt_id x₀).add_const (r : ℝ)
      have hi' := (ha.inv (hne r hr)).const_mul (a_fn n r)
      refine (hi'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · dsimp only [Pi.inv_apply]; rw [div_eq_mul_inv]
      · ring
    exact HasDerivAt.fun_sum h1
  obtain ⟨h', hh'⟩ := hd_h
  have hd_rhs : HasDerivAt (fun x => a_fn n i + (x + (i : ℝ)) * h x) (h x₀) x₀ := by
    have h1 : HasDerivAt (fun x => x + (i : ℝ)) 1 x₀ := (hasDerivAt_id x₀).add_const (i : ℝ)
    have h2 := h1.mul hh'
    have hzero : x₀ + (i : ℝ) = 0 := by dsimp only [x₀]; ring
    have h2' : HasDerivAt (fun x => (x + (i : ℝ)) * h x) (h x₀) x₀ := by
      refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      rw [hzero]; ring
    exact h2'.const_add (a_fn n i)
  have hd_rhs' : HasDerivAt g (h x₀) x₀ := hd_rhs.congr_of_eventuallyEq hge
  have heq := hd_rhs'.unique hd_prod
  convert heq using 1
  dsimp only [h, x₀]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

lemma R_sq_eq (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (R_fn n x) ^ 2 =
      (∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) / (x + (i : ℝ)) ^ 2) +
      ∑ i ∈ Finset.Icc 0 n, b_fn n i / (x + (i : ℝ)) := by
  have hne : ∀ j ∈ Finset.Icc 0 n, x + (j : ℝ) ≠ 0 := fun j _ => by positivity
  rw [R_eq_sum n x hne, sq, Finset.sum_mul]
  have h1 : ∑ i ∈ Finset.Icc 0 n, (a_fn n i / (x + (i : ℝ))) *
      (∑ r ∈ Finset.Icc 0 n, a_fn n r / (x + (r : ℝ))) =
      (∑ i ∈ Finset.Icc 0 n, (a_fn n i / (x + (i : ℝ))) ^ 2) +
      ∑ i ∈ Finset.Icc 0 n, ∑ r ∈ (Finset.Icc 0 n).erase i,
        (a_fn n i / (x + (i : ℝ))) * (a_fn n r / (x + (r : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hi, sq]
  rw [h1]
  have hdiag : ∑ i ∈ Finset.Icc 0 n, (a_fn n i / (x + (i : ℝ))) ^ 2 =
      ∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) / (x + (i : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, a_fn, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
    norm_num
  rw [hdiag]
  congr 1
  have hoff_pf : ∀ i ∈ Finset.Icc 0 n, ∀ r ∈ (Finset.Icc 0 n).erase i,
      (a_fn n i / (x + (i : ℝ))) * (a_fn n r / (x + (r : ℝ))) =
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (i : ℝ))) -
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (r : ℝ))) := by
    intro i hi r hr
    have hri : (r : ℝ) - (i : ℝ) ≠ 0 := by
      have : r ≠ i := (mem_erase.mp hr).1
      exact sub_ne_zero.mpr (Nat.cast_injective.ne this)
    have hxi : x + (i : ℝ) ≠ 0 := hne i hi
    have hxr : x + (r : ℝ) ≠ 0 := hne r (Finset.mem_of_mem_erase hr)
    field_simp [hri, hxi, hxr]
    ring
  have hoff_split : ∑ i ∈ Finset.Icc 0 n, ∑ r ∈ (Finset.Icc 0 n).erase i,
        (a_fn n i / (x + (i : ℝ))) * (a_fn n r / (x + (r : ℝ))) =
      (∑ i ∈ Finset.Icc 0 n, ∑ r ∈ (Finset.Icc 0 n).erase i,
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (i : ℝ)))) -
      (∑ i ∈ Finset.Icc 0 n, ∑ r ∈ (Finset.Icc 0 n).erase i,
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (r : ℝ)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r hr => hoff_pf i hi r hr
  rw [hoff_split]
  have hswap : (∑ i ∈ Finset.Icc 0 n, ∑ r ∈ (Finset.Icc 0 n).erase i,
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (r : ℝ)))) =
      -(∑ i ∈ Finset.Icc 0 n, ∑ r ∈ (Finset.Icc 0 n).erase i,
        (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (i : ℝ)))) := by
    have h1' : ∀ f : ℕ → ℕ → ℝ,
        ∑ i ∈ Finset.Icc 0 n, ∑ r ∈ (Finset.Icc 0 n).erase i, f i r =
        ∑ p ∈ (Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter (fun p => p.1 ≠ p.2), f p.1 p.2 := by
      intro f
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext r; simp only [mem_erase, mem_filter]; tauto
    rw [h1', h1', ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p₁ _ p₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    · intro p hp; simp only [mem_filter, mem_product] at hp
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩
    · intro p _; dsimp only
      have : (p.1 : ℝ) - (p.2 : ℝ) = -((p.2 : ℝ) - (p.1 : ℝ)) := by ring
      rw [this, div_neg]; ring
  rw [hswap, sub_neg_eq_add, ← two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hinner : ∑ r ∈ (Finset.Icc 0 n).erase i,
      (a_fn n i * a_fn n r / ((r : ℝ) - (i : ℝ))) * (1 / (x + (i : ℝ))) =
      (a_fn n i / (x + (i : ℝ))) * ∑ r ∈ (Finset.Icc 0 n).erase i, a_fn n r / ((r : ℝ) - (i : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hinner, sum_a_div_sub n i (mem_Icc.mp hi).2]
  have ha2 : (a_fn n i) ^ 2 = (n.choose i : ℝ) ^ 2 := by
    rw [a_fn, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num
  rw [b_fn]
  have : 2 * (a_fn n i / (x + (i : ℝ)) * (a_fn n i * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)))) =
      2 * (a_fn n i) ^ 2 * ((harmonic i : ℝ) - (harmonic (n - i) : ℝ)) / (x + (i : ℝ)) := by ring
  rw [this, ha2]

lemma b_fn_symm (n i : ℕ) (hi : i ≤ n) : b_fn n (n - i) = -b_fn n i := by
  unfold b_fn
  rw [Nat.choose_symm hi, Nat.sub_sub_self hi]
  ring

lemma sum_b_eq_zero (n : ℕ) : ∑ i ∈ Finset.Icc 0 n, b_fn n i = 0 := by
  have hrev : ∑ i ∈ Finset.Icc 0 n, b_fn n i = ∑ i ∈ Finset.Icc 0 n, b_fn n (n - i) := by
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
    · intro j hj; simp only [mem_Icc] at hj; exact ⟨n - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [Nat.sub_sub_self (mem_Icc.mp hi).2]
  have hneg : ∑ i ∈ Finset.Icc 0 n, b_fn n (n - i) = -∑ i ∈ Finset.Icc 0 n, b_fn n i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => b_fn_symm n i (mem_Icc.mp hi).2
  linarith

lemma sum_choose_sq (n : ℕ) : ∑ i ∈ Finset.Icc 0 n, (n.choose i) ^ 2 = (2 * n).choose n := by
  have h := Nat.add_choose_eq n n n
  rw [← Nat.two_mul] at h
  have h1 : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext k; simp only [mem_Icc, mem_range]; omega
  rw [h1, h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i * n.choose j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sq, Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hi))]

lemma sum_mul_b_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 0 n, (i : ℝ) * b_fn n i = ∑ i ∈ Finset.Icc 0 n, (n.choose i : ℝ) ^ 2 := by
  have h_id : ∀ x : ℝ, 0 < x →
      x ^ 2 * (R_fn n x) ^ 2 =
        (∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) * (x / (x + (i : ℝ))) ^ 2) -
        ∑ i ∈ Finset.Icc 0 n, (i : ℝ) * b_fn n i * (x / (x + (i : ℝ))) := by
    intro x hx
    rw [R_sq_eq n x hx, mul_add]
    have h1 : x ^ 2 * ∑ i ∈ Finset.Icc 0 n, (n.choose i : ℝ) ^ 2 / (x + (i : ℝ)) ^ 2 =
        ∑ i ∈ Finset.Icc 0 n, (n.choose i : ℝ) ^ 2 * (x / (x + (i : ℝ))) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [div_pow]; ring
    have h2 : x ^ 2 * ∑ i ∈ Finset.Icc 0 n, b_fn n i / (x + (i : ℝ)) =
        -(∑ i ∈ Finset.Icc 0 n, (i : ℝ) * b_fn n i * (x / (x + (i : ℝ)))) := by
      have hz : ∑ i ∈ Finset.Icc 0 n, b_fn n i / x = 0 := by
        rw [← Finset.sum_div, sum_b_eq_zero, zero_div]
      calc x ^ 2 * ∑ i ∈ Finset.Icc 0 n, b_fn n i / (x + (i : ℝ))
          = x ^ 2 * (∑ i ∈ Finset.Icc 0 n, b_fn n i / (x + (i : ℝ)) - ∑ i ∈ Finset.Icc 0 n, b_fn n i / x) := by
            rw [hz, sub_zero]
        _ = ∑ i ∈ Finset.Icc 0 n, x ^ 2 * (b_fn n i / (x + (i : ℝ)) - b_fn n i / x) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        _ = -(∑ i ∈ Finset.Icc 0 n, (i : ℝ) * b_fn n i * (x / (x + (i : ℝ)))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hx0 : x ≠ 0 := hx.ne'
            have hxi : x + (i : ℝ) ≠ 0 := by positivity
            field_simp [hx0, hxi]; ring
    rw [h1, h2]; ring
  have hLHS : Tendsto (fun x : ℝ => x ^ 2 * (R_fn n x) ^ 2) atTop (𝓝 0) := by
    have hbound : ∀ x : ℝ, 1 ≤ x → |x ^ 2 * (R_fn n x) ^ 2| ≤ ((n.factorial : ℝ) ^ 2) / x ^ 2 := by
      intro x hx
      rw [abs_of_nonneg (by positivity)]
      unfold R_fn
      have hprod_ge : x ^ (n + 1) ≤ ∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ)) := by
        calc x ^ (n + 1) = ∏ _j ∈ Finset.Icc 0 n, x := by simp [Nat.card_Icc]
          _ ≤ ∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => by linarith) (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hprod_pos : 0 < ∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ)) :=
        Finset.prod_pos fun j _ => by positivity
      have hR : R_fn n x ≤ (n.factorial : ℝ) / x ^ (n + 1) := by
        unfold R_fn
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
      have hR0 : 0 ≤ R_fn n x := div_nonneg (by positivity) hprod_pos.le
      have hsq : (R_fn n x) ^ 2 ≤ ((n.factorial : ℝ) / x ^ (n + 1)) ^ 2 :=
        pow_le_pow_left₀ hR0 hR 2
      calc x ^ 2 * ((n.factorial : ℝ) / ∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ))) ^ 2
          ≤ x ^ 2 * ((n.factorial : ℝ) / x ^ (n + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (n.factorial : ℝ) ^ 2 / x ^ (2 * n) := by
            rw [div_pow, ← pow_mul]
            have hx0 : x ≠ 0 := by linarith
            have : (n + 1) * 2 = 2 + 2 * n := by ring
            rw [this, pow_add]
            field_simp [hx0]
        _ ≤ (n.factorial : ℝ) ^ 2 / x ^ 2 := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact pow_le_pow_right₀ hx (by omega)
    have ht0 : Tendsto (fun x : ℝ => ((n.factorial : ℝ) ^ 2) / x ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul ((n.factorial : ℝ) ^ 2)
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simpa [Real.norm_eq_abs] using hbound x hx
  have hdiv_tendsto (i : ℕ) : Tendsto (fun x : ℝ => x / (x + (i : ℝ))) atTop (𝓝 1) := by
    have h1 : (fun x : ℝ => x / (x + (i : ℝ))) =ᶠ[atTop] fun x => (1 + (i : ℝ) * x⁻¹)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx0 : x ≠ 0 := hx.ne'
      have hxi : x + (i : ℝ) ≠ 0 := by positivity
      field_simp [hx0, hxi]
    refine Tendsto.congr' h1.symm ?_
    have hlim : Tendsto (fun x : ℝ => 1 + (i : ℝ) * x⁻¹) atTop (𝓝 (1 + (i : ℝ) * 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (i : ℝ))
    have hlim' : Tendsto (fun x : ℝ => (1 + (i : ℝ) * x⁻¹)⁻¹) atTop (𝓝 ((1 + (i : ℝ) * 0)⁻¹)) :=
      hlim.inv₀ (by norm_num)
    simpa using hlim'
  have hRHS : Tendsto (fun x : ℝ =>
      (∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) * (x / (x + (i : ℝ))) ^ 2) -
      ∑ i ∈ Finset.Icc 0 n, (i : ℝ) * b_fn n i * (x / (x + (i : ℝ)))) atTop
      (𝓝 ((∑ i ∈ Finset.Icc 0 n, (n.choose i : ℝ) ^ 2) - ∑ i ∈ Finset.Icc 0 n, (i : ℝ) * b_fn n i)) := by
    refine Tendsto.sub ?_ ?_
    · refine tendsto_finsetSum _ fun i _ => ?_
      simpa using ((hdiv_tendsto i).pow 2).const_mul ((n.choose i : ℝ) ^ 2)
    · refine tendsto_finsetSum _ fun i _ => ?_
      simpa using (hdiv_tendsto i).const_mul ((i : ℝ) * b_fn n i)
  have hRHS' : Tendsto (fun x : ℝ => x ^ 2 * (R_fn n x) ^ 2) atTop
      (𝓝 ((∑ i ∈ Finset.Icc 0 n, (n.choose i : ℝ) ^ 2) - ∑ i ∈ Finset.Icc 0 n, (i : ℝ) * b_fn n i)) :=
    hRHS.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (h_id x hx).symm)
  have heq := tendsto_nhds_unique hLHS hRHS'
  linarith

lemma hasDerivAt_F (n : ℕ) (x : ℝ) (hx : 0 < x) : HasDerivAt (F_fn n) ((R_fn n x) ^ 2) x := by
  rw [R_sq_eq n x hx]
  unfold F_fn
  have h1 : HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) / (t + (i : ℝ)))
      (∑ i ∈ Finset.Icc 0 n, -((n.choose i : ℝ) ^ 2) / (x + (i : ℝ)) ^ 2) x := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hxi : x + (i : ℝ) ≠ 0 := by positivity
    have ha : HasDerivAt (fun t : ℝ => t + (i : ℝ)) 1 x := (hasDerivAt_id x).add_const (i : ℝ)
    have hi' := (ha.inv hxi).const_mul ((n.choose i : ℝ) ^ 2)
    refine (hi'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · dsimp only [Pi.inv_apply]; rw [div_eq_mul_inv]
    · ring
  have h1neg : HasDerivAt (fun t : ℝ => -(∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) / (t + (i : ℝ))))
      (∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) / (x + (i : ℝ)) ^ 2) x := by
    refine (h1.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have h2 : HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.Icc 0 n, b_fn n i * Real.log (t + (i : ℝ)))
      (∑ i ∈ Finset.Icc 0 n, b_fn n i / (x + (i : ℝ))) x := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hxi : x + (i : ℝ) ≠ 0 := by positivity
    have ha : HasDerivAt (fun t : ℝ => t + (i : ℝ)) 1 x := (hasDerivAt_id x).add_const (i : ℝ)
    have hl := (ha.log hxi).const_mul (b_fn n i)
    refine (hl.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    ring
  exact h1neg.add h2

noncomputable def A_fn (n M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (n + 1) M, ∫ x in (m : ℝ)..(M : ℝ), (R_fn n x) ^ 2

lemma continuousOn_R_sq (n : ℕ) (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun x => (R_fn n x) ^ 2) (Set.Icc a b) := by
  have hR : ContinuousOn (R_fn n) (Set.Icc a b) := by
    unfold R_fn
    refine continuousOn_const.div ?_ ?_
    · exact continuousOn_finsetProd _ fun j _ => continuousOn_id.add continuousOn_const
    · intro x hx
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      have : 0 < x := lt_of_lt_of_le ha hx.1
      positivity
  exact hR.pow 2

lemma A_fn_nonneg (n M : ℕ) : 0 ≤ A_fn n M := by
  unfold A_fn
  refine Finset.sum_nonneg fun m hm => ?_
  have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (mem_Icc.mp hm).2
  exact intervalIntegral.integral_nonneg hmM fun x _ => sq_nonneg _

lemma A_fn_le (n M : ℕ) (hn : 1 ≤ n) (hM : n + 1 ≤ M) :
    A_fn n M ≤ 3 / (16 : ℝ) ^ n := by
  have h_int_split : ∀ m ∈ Finset.Icc (n + 1) M,
      ∫ x in (m : ℝ)..(M : ℝ), (R_fn n x) ^ 2 =
        ∑ k ∈ Finset.Ico m M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2 := by
    intro m hm
    have hm_low : n + 1 ≤ m := (mem_Icc.mp hm).1
    have hmM : m ≤ M := (mem_Icc.mp hm).2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmM
    subst hd
    clear hM hm hmM
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega : m ≤ m + d)]
      rw [← ih]
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hmd0 : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + d by omega)
      have h1 : IntervalIntegrable (fun x => (R_fn n x) ^ 2) MeasureTheory.volume (m : ℝ) ((m + d : ℕ) : ℝ) :=
        (continuousOn_R_sq n (m : ℝ) ((m + d : ℕ) : ℝ) hm0).intervalIntegrable_of_Icc (by push_cast; linarith)
      have h2 : IntervalIntegrable (fun x => (R_fn n x) ^ 2) MeasureTheory.volume ((m + d : ℕ) : ℝ) ((m + d + 1 : ℕ) : ℝ) :=
        (continuousOn_R_sq n _ _ hmd0).intervalIntegrable_of_Icc (by push_cast; linarith)
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hA_swap : A_fn n M =
      ∑ k ∈ Finset.Ico (n + 1) M, ((k - n : ℕ) : ℝ) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2 := by
    unfold A_fn
    rw [Finset.sum_congr rfl h_int_split]
    have hcomm' : ∑ m ∈ Finset.Icc (n + 1) M, ∑ k ∈ Finset.Ico m M,
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2 =
        ∑ k ∈ Finset.Ico (n + 1) M, ∑ _m ∈ Finset.Icc (n + 1) k,
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2 := by
      trans ∑ p ∈ (Finset.Icc (n + 1) M ×ˢ Finset.Ico (n + 1) M).filter (fun p => p.1 ≤ p.2),
            ∫ x in (p.2 : ℝ)..((p.2 + 1 : ℕ) : ℝ), (R_fn n x) ^ 2
      · rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← Finset.sum_filter]
        congr 1; ext k; simp only [mem_Ico, mem_filter, mem_Icc] at hm ⊢; omega
      · rw [Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.sum_filter]
        congr 1; ext m; simp only [mem_Ico, mem_filter, mem_Icc] at hk ⊢; omega
    rw [hcomm']
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hkn : n + 1 ≤ k := (mem_Ico.mp hk).1
    congr 2; omega
  have hA_le_int : A_fn n M ≤ ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 := by
    rw [hA_swap]
    have hterm_le : ∀ k ∈ Finset.Ico (n + 1) M,
        ((k - n : ℕ) : ℝ) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2 ≤
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 := by
      intro k hk
      rw [← intervalIntegral.integral_const_mul]
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by have := (mem_Ico.mp hk).1; omega)
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hc1 : IntervalIntegrable (fun x => ((k - n : ℕ) : ℝ) * (R_fn n x) ^ 2) MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        ((continuousOn_R_sq n (k : ℝ) ((k + 1 : ℕ) : ℝ) hk0).const_mul _).intervalIntegrable_of_Icc hle
      have hc2 : IntervalIntegrable (fun x => (x - (n : ℝ)) * (R_fn n x) ^ 2) MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        ((continuousOn_id.sub continuousOn_const).mul (continuousOn_R_sq n (k : ℝ) ((k + 1 : ℕ) : ℝ) hk0)).intervalIntegrable_of_Icc hle
      refine intervalIntegral.integral_mono_on hle hc1 hc2 fun x hx => ?_
      have hkn : n ≤ k := by have := (mem_Ico.mp hk).1; omega
      have hsub : ((k - n : ℕ) : ℝ) ≤ x - (n : ℝ) := by
        rw [Nat.cast_sub hkn]; linarith [hx.1]
      exact mul_le_mul_of_nonneg_right hsub (sq_nonneg _)
    calc ∑ k ∈ Finset.Ico (n + 1) M, ((k - n : ℕ) : ℝ) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (R_fn n x) ^ 2
        ≤ ∑ k ∈ Finset.Ico (n + 1) M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hM
          subst hd
          clear h_int_split hA_swap hterm_le
          induction d with
          | zero => simp
          | succ d ih =>
            rw [← add_assoc, Finset.sum_Ico_succ_top (by omega : n + 1 ≤ n + 1 + d), ih (by omega)]
            have h0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have h0' : (0 : ℝ) < ((n + 1 + d : ℕ) : ℝ) := by positivity
            have h1 : IntervalIntegrable (fun x => (x - (n : ℝ)) * (R_fn n x) ^ 2) MeasureTheory.volume
                ((n + 1 : ℕ) : ℝ) ((n + 1 + d : ℕ) : ℝ) :=
              ((continuousOn_id.sub continuousOn_const).mul
                (continuousOn_R_sq n _ _ h0)).intervalIntegrable_of_Icc (by push_cast; linarith)
            have h2 : IntervalIntegrable (fun x => (x - (n : ℝ)) * (R_fn n x) ^ 2) MeasureTheory.volume
                ((n + 1 + d : ℕ) : ℝ) ((n + 1 + d + 1 : ℕ) : ℝ) :=
              ((continuousOn_id.sub continuousOn_const).mul
                (continuousOn_R_sq n _ _ h0')).intervalIntegrable_of_Icc (by push_cast; linarith)
            exact intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hR_bound : ∀ x : ℝ, ((n + 1 : ℕ) : ℝ) ≤ x →
      (R_fn n x) ^ 2 ≤ (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2) := by
    intro x hx
    have hxpos : 0 < x := by linarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity]
    have hprod_le : ∏ j ∈ Finset.Icc 0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) / (x + (j : ℝ)) ≤
        ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (n + 1) := by
      calc ∏ j ∈ Finset.Icc 0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) / (x + (j : ℝ))
          ≤ ∏ _j ∈ Finset.Icc 0 n, ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) := by
            refine Finset.prod_le_prod (fun j _ => by positivity) (fun j hj => ?_)
            have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hj).2
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast at hx ⊢
            nlinarith
        _ = ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (n + 1) := by simp [Nat.card_Icc, ← div_pow]
    have hR_ratio : R_fn n x = R_fn n ((n + 1 : ℕ) : ℝ) *
        ∏ j ∈ Finset.Icc 0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) / (x + (j : ℝ)) := by
      unfold R_fn
      rw [Finset.prod_div_distrib]
      have hp1 : ∏ j ∈ Finset.Icc 0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
      have hp2 : ∏ j ∈ Finset.Icc 0 n, (x + (j : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
      field_simp [hp1, hp2]
    have hR0 : 0 ≤ R_fn n ((n + 1 : ℕ) : ℝ) := by
      unfold R_fn; exact div_nonneg (by positivity) (Finset.prod_nonneg fun j _ => by positivity)
    have hRx0 : 0 ≤ R_fn n x := by
      unfold R_fn; exact div_nonneg (by positivity) (Finset.prod_nonneg fun j _ => by positivity)
    have h1 : R_fn n x ≤ R_fn n ((n + 1 : ℕ) : ℝ) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (n + 1) := by
      rw [hR_ratio]; exact mul_le_mul_of_nonneg_left hprod_le hR0
    have h2 := pow_le_pow_left₀ hRx0 h1 2
    simpa [mul_pow, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring] using h2
  have hG_int : ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ),
      (x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2) ≤ 3 := by
    let c : ℝ := (2 * (n : ℝ) + 1) ^ (2 * n + 2)
    let G : ℝ → ℝ := fun x =>
      c * (-(1 / ((2 * n : ℝ) * (x + (n : ℝ)) ^ (2 * n))) +
        (2 * (n : ℝ)) / ((2 * (n : ℝ) + 1) * (x + (n : ℝ)) ^ (2 * n + 1)))
    have hderiv : ∀ x ∈ Set.uIcc ((n + 1 : ℕ) : ℝ) (M : ℝ),
        HasDerivAt G ((x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by exact_mod_cast hM)] at hx
      have hxn : 0 < x + (n : ℝ) := by
        have : ((n + 1 : ℕ) : ℝ) ≤ x := hx.1
        push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hxn0 : x + (n : ℝ) ≠ 0 := hxn.ne'
      have h2n0 : (2 * n : ℝ) ≠ 0 := by positivity
      have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have ha : HasDerivAt (fun t => t + (n : ℝ)) 1 x := (hasDerivAt_id x).add_const (n : ℝ)
      have hp1 : HasDerivAt (fun t => (t + (n : ℝ)) ^ (2 * n)) ((2 * n : ℕ) * (x + (n : ℝ)) ^ (2 * n - 1) * 1) x :=
        ha.pow (2 * n)
      have hp2 : HasDerivAt (fun t => (t + (n : ℝ)) ^ (2 * n + 1)) ((2 * n + 1 : ℕ) * (x + (n : ℝ)) ^ (2 * n) * 1) x :=
        ha.pow (2 * n + 1)
      have hinv1 := (hp1.const_mul (2 * n : ℝ)).inv (mul_ne_zero h2n0 (pow_ne_zero _ hxn0))
      have hinv2 := (hp2.const_mul (2 * (n : ℝ) + 1)).inv (mul_ne_zero h2n1 (pow_ne_zero _ hxn0))
      have hG1 : HasDerivAt (fun t => -(1 / ((2 * n : ℝ) * (t + (n : ℝ)) ^ (2 * n))))
          (1 / (x + (n : ℝ)) ^ (2 * n + 1)) x := by
        refine (hinv1.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
        · dsimp only [Pi.neg_apply, Pi.inv_apply]; rw [one_div]
        · set k := 2 * n - 1
          have hk : 2 * n = k + 1 := by omega
          have hkR : (k : ℝ) = 2 * (n : ℝ) - 1 := by
            have : (k : ℝ) + 1 = 2 * (n : ℝ) := by exact_mod_cast hk.symm
            linarith
          rw [hk]
          push_cast
          field_simp [h2n0, hxn0]
          rw [hkR]; ring
      have hG2 : HasDerivAt (fun t => (2 * (n : ℝ)) / ((2 * (n : ℝ) + 1) * (t + (n : ℝ)) ^ (2 * n + 1)))
          (-(2 * (n : ℝ)) / (x + (n : ℝ)) ^ (2 * n + 2)) x := by
        refine ((hinv2.const_mul (2 * (n : ℝ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
        · dsimp only [Pi.inv_apply]; rw [div_eq_mul_inv]
        · push_cast
          field_simp [h2n1, hxn0]
          rw [show (x + (n : ℝ)) ^ (2 * n + 2) = (x + (n : ℝ)) ^ (2 * n) * (x + (n : ℝ)) ^ 2 by rw [← pow_add]]
          rw [show ((x + (n : ℝ)) ^ (2 * n + 1)) ^ 2 = (x + (n : ℝ)) ^ (2 * n) * (x + (n : ℝ)) ^ (2 * n) * (x + (n : ℝ)) ^ 2 by
            rw [pow_succ]; ring]
          ring
      have hG := (hG1.add hG2).const_mul c
      refine (hG.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      dsimp only [c]
      rw [div_pow]
      have : (x + (n : ℝ)) ^ (2 * n + 2) = (x + (n : ℝ)) ^ (2 * n + 1) * (x + (n : ℝ)) := by rw [pow_succ]
      field_simp [hxn0]
      rw [this]; ring
    have hint_g : IntervalIntegrable (fun x => (x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2))
        MeasureTheory.volume ((n + 1 : ℕ) : ℝ) (M : ℝ) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast hM) ?_
      refine (continuousOn_id.sub continuousOn_const).mul ?_
      refine (continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_).pow _
      intro x hx; have : ((n + 1 : ℕ) : ℝ) ≤ x := hx.1; push_cast at this; dsimp; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
    have hGM : G (M : ℝ) ≤ 0 := by
      dsimp only [G, c]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have hMn : (2 * (n : ℝ) + 1) ≤ (M : ℝ) + (n : ℝ) := by
        have : (n + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      have hMn_pos : 0 < (M : ℝ) + (n : ℝ) := by positivity
      have h2n_pos : 0 < (2 * n : ℝ) := by positivity
      have h2n1_pos : 0 < (2 * (n : ℝ) + 1) := by positivity
      rw [neg_add_le_iff_le_add, add_zero]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [pow_succ]
      have hquad : (2 * (n : ℝ)) * (2 * (n : ℝ)) ≤ (2 * (n : ℝ) + 1) * ((M : ℝ) + (n : ℝ)) := by nlinarith
      have hpow_pos : 0 ≤ ((M : ℝ) + (n : ℝ)) ^ (2 * n) := by positivity
      nlinarith
    have hGn1 : -G ((n + 1 : ℕ) : ℝ) ≤ 3 := by
      dsimp only [G, c]
      have hsum : ((n + 1 : ℕ) : ℝ) + (n : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
      rw [hsum]
      have h2n0 : (2 * n : ℝ) ≠ 0 := by positivity
      have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have hval : -((2 * (n : ℝ) + 1) ^ (2 * n + 2) *
          (-(1 / ((2 * n : ℝ) * (2 * (n : ℝ) + 1) ^ (2 * n))) +
            2 * (n : ℝ) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ (2 * n + 1)))) =
          (4 * (n : ℝ) + 1) / (2 * (n : ℝ)) := by
        field_simp [h2n0, h2n1]
        rw [show (2 * (n : ℝ) + 1) ^ (2 * n + 1) = (2 * (n : ℝ) + 1) ^ (2 * n) * (2 * (n : ℝ) + 1) by rw [pow_succ]]
        rw [show (2 * (n : ℝ) + 1) ^ (2 * n + 2) = (2 * (n : ℝ) + 1) ^ (2 * n) * (2 * (n : ℝ) + 1) ^ 2 by rw [← pow_add]]
        ring
      rw [hval, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith
  have hRn1 : R_fn n ((n + 1 : ℕ) : ℝ) ≤ 1 / (4 : ℝ) ^ n := by
    have hprod_eq : ∏ j ∈ Finset.Icc 0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) =
        ((2 * n + 1).factorial : ℝ) / (n.factorial : ℝ) := by
      have hbij : ∏ j ∈ Finset.Icc 0 n, (((n + 1 : ℕ) : ℝ) + (j : ℝ)) =
          ∏ k ∈ Finset.Icc (n + 1) (2 * n + 1), (k : ℝ) := by
        refine Finset.prod_bij (fun j _ => n + 1 + j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro k hk; simp only [mem_Icc] at hk
          exact ⟨k - (n + 1), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; push_cast; ring
      rw [hbij]
      have hsplit : Finset.Icc 1 (2 * n + 1) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n + 1) := by
        ext k; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n + 1)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [mem_Icc] at hk1 hk2; omega
      have hfull := prod_Icc_eq_factorial (2 * n + 1)
      rw [hsplit, Finset.prod_union hdisj, prod_Icc_eq_factorial n] at hfull
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [eq_div_iff hnf, mul_comm, hfull]
    have hReq : R_fn n ((n + 1 : ℕ) : ℝ) = 1 / (((2 * n + 1 : ℕ) : ℝ) * ((2 * n).choose n : ℝ)) := by
      unfold R_fn
      rw [hprod_eq]
      have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega] at hch
      have hchR : ((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) = ((2 * n).factorial : ℝ) := by
        exact_mod_cast hch
      have hfac2 : ((2 * n + 1).factorial : ℝ) = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac2, ← hchR]
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h2n1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hch0 : ((2 * n).choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      field_simp [hnf, h2n1, hch0]
    rw [hReq]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h4 : (4 : ℕ) ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
      calc (4 : ℕ) ^ n = (2 ^ 2) ^ n := by norm_num
        _ = 2 ^ (2 * n) := by rw [← pow_mul]
        _ = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := (Nat.sum_range_choose (2 * n)).symm
        _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), (2 * n).choose n :=
          Finset.sum_le_sum fun k _ => by simpa using Nat.choose_le_middle k (2 * n)
        _ = (2 * n + 1) * (2 * n).choose n := by simp
    exact_mod_cast h4
  have h0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hint_lhs : IntervalIntegrable (fun x => (x - (n : ℝ)) * (R_fn n x) ^ 2)
      MeasureTheory.volume ((n + 1 : ℕ) : ℝ) (M : ℝ) :=
    ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_R_sq n _ _ h0)).intervalIntegrable_of_Icc (by exact_mod_cast hM)
  have hint_rhs : IntervalIntegrable
      (fun x => (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 * ((x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2)))
      MeasureTheory.volume ((n + 1 : ℕ) : ℝ) (M : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast hM) ?_
    refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul ?_)
    refine (continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_).pow _
    intro x hx; have : ((n + 1 : ℕ) : ℝ) ≤ x := hx.1; push_cast at this; dsimp; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmono : ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 ≤
      (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 *
        ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by exact_mod_cast hM) hint_lhs hint_rhs fun x hx => ?_
    have hxn_nonneg : 0 ≤ x - (n : ℝ) := by
      have : ((n + 1 : ℕ) : ℝ) ≤ x := hx.1; push_cast at this; linarith
    have hb := hR_bound x hx.1
    nlinarith
  have hR_nonneg : 0 ≤ R_fn n ((n + 1 : ℕ) : ℝ) := by
    unfold R_fn; exact div_nonneg (by positivity) (Finset.prod_nonneg fun j _ => by positivity)
  have hR_sq_le : (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (16 : ℝ) ^ n := by
    have h := pow_le_pow_left₀ hR_nonneg hRn1 2
    simpa [div_pow, ← pow_mul, show (4 : ℝ) ^ (n * 2) = (16 : ℝ) ^ n by
      rw [mul_comm, pow_mul]; norm_num] using h
  calc A_fn n M
      ≤ ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * (R_fn n x) ^ 2 := hA_le_int
    _ ≤ (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 *
          ∫ x in ((n + 1 : ℕ) : ℝ)..(M : ℝ), (x - (n : ℝ)) * ((2 * (n : ℝ) + 1) / (x + (n : ℝ))) ^ (2 * n + 2) := hmono
    _ ≤ (R_fn n ((n + 1 : ℕ) : ℝ)) ^ 2 * 3 := mul_le_mul_of_nonneg_left hG_int (sq_nonneg _)
    _ ≤ (1 / (16 : ℝ) ^ n) * 3 := mul_le_mul_of_nonneg_right hR_sq_le (by norm_num)
    _ = 3 / (16 : ℝ) ^ n := by ring

lemma d_fn_pos (n : ℕ) : 0 < d_fn n := Nat.lcmUpto_pos (2 * n)

lemma z_fn_div_d (n : ℕ) :
    (z_fn n : ℝ) / (d_fn n : ℝ) =
      ∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) * (harmonic (n + i) : ℝ) := by
  have hdpos : (0 : ℝ) < (d_fn n : ℝ) := by exact_mod_cast d_fn_pos n
  rw [div_eq_iff hdpos.ne', Finset.sum_mul]
  unfold z_fn
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ n := (mem_Icc.mp hi).2
  have hharm : (harmonic (n + i) : ℝ) = ∑ j ∈ Finset.Icc 1 (n + i), (j : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [hharm, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_mem : j ∈ Finset.Icc 1 (2 * n) := by
    simp only [mem_Icc] at hj ⊢; omega
  have hdvd : j ∣ d_fn n := Finset.dvd_lcm (f := id) hj_mem
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hj).1; omega)
  have hdiv : ((d_fn n / j : ℕ) : ℝ) = (d_fn n : ℝ) / (j : ℝ) := by
    rw [eq_div_iff hj0]
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [hdiv]; ring

lemma L_fn_div_d (n : ℕ) :
    L_fn n / (d_fn n : ℝ) =
      ∑ i ∈ Finset.Icc 0 n, b_fn n i * ∑ k ∈ Finset.Icc 1 i, Real.log ((n + k : ℕ) : ℝ) := by
  have hdpos : (0 : ℝ) < (d_fn n : ℝ) := by exact_mod_cast d_fn_pos n
  -- Swap i and k on RHS
  have hswap : ∑ i ∈ Finset.Icc 0 n, b_fn n i * ∑ k ∈ Finset.Icc 1 i, Real.log ((n + k : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (∑ i ∈ Finset.Icc k n, b_fn n i) * Real.log ((n + k : ℕ) : ℝ) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    trans ∑ p ∈ (Finset.Icc 0 n ×ˢ Finset.Icc 1 n).filter (fun p => p.2 ≤ p.1),
          b_fn n p.1 * Real.log ((n + p.2 : ℕ) : ℝ)
    · rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [mem_Icc, mem_filter] at hi ⊢; omega
    · rw [Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_filter]
      congr 1; ext i; simp only [mem_Icc, mem_filter] at hk ⊢; omega
  rw [hswap, div_eq_iff hdpos.ne', Finset.sum_mul]
  unfold L_fn
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  have hkn : k ≤ n := (mem_Icc.mp hk).2
  -- Simplify ∑ i ∈ Icc k n, b_fn n i
  have hb_tail : ∑ i ∈ Finset.Icc k n, b_fn n i =
      ∑ i ∈ Finset.Icc 0 (min (k - 1) (n - k)),
        ∑ j ∈ Finset.Icc (i + 1) (n - i),
          2 * ((n.choose i : ℝ) ^ 2) * (j : ℝ)⁻¹ := by
    let S1 := Finset.Icc k (n - k)
    let S2 := Finset.Icc (max k (n - k + 1)) n
    have hpart : Finset.Icc k n = S1 ∪ S2 := by
      ext i; simp only [S1, S2, mem_Icc, mem_union]; omega
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [S1, S2, mem_Icc] at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj]
    have hS1_zero : ∑ i ∈ S1, b_fn n i = 0 := by
      have hrev : ∑ i ∈ S1, b_fn n i = ∑ i ∈ S1, b_fn n (n - i) := by
        refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [S1, mem_Icc] at hi ⊢; omega
        · intro i₁ h1 i₂ h2 h; simp only [S1, mem_Icc] at h1 h2; omega
        · intro j hj; simp only [S1, mem_Icc] at hj
          exact ⟨n - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [S1, mem_Icc] at hi; rw [Nat.sub_sub_self (by omega)]
      have hneg : ∑ i ∈ S1, b_fn n (n - i) = -∑ i ∈ S1, b_fn n i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi => b_fn_symm n i (by simp only [S1, mem_Icc] at hi; omega)
      linarith
    rw [hS1_zero, zero_add]
    have hbij : ∑ i ∈ S2, b_fn n i = ∑ i' ∈ Finset.Icc 0 (min (k - 1) (n - k)), (-b_fn n i') := by
      refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [S2, mem_Icc] at hi ⊢; omega
      · intro i₁ h1 i₂ h2 h; simp only [S2, mem_Icc] at h1 h2; omega
      · intro j hj; simp only [S2, mem_Icc, le_min_iff, max_le_iff] at hj ⊢
        exact ⟨n - j, ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; simp only [S2, mem_Icc] at hi
        have := b_fn_symm n (n - i) (by omega)
        rw [Nat.sub_sub_self (by omega)] at this
        linarith
    rw [hbij]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n - i := by simp only [mem_Icc] at hi; omega
    have hharm_diff : (harmonic (n - i) : ℝ) - (harmonic i : ℝ) =
        ∑ j ∈ Finset.Icc (i + 1) (n - i), (j : ℝ)⁻¹ := by
      have h1 : (harmonic (n - i) : ℝ) = ∑ j ∈ Finset.Icc 1 (n - i), (j : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
      have h2 : (harmonic i : ℝ) = ∑ j ∈ Finset.Icc 1 i, (j : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
      have hsp : Finset.Icc 1 (n - i) = Finset.Icc 1 i ∪ Finset.Icc (i + 1) (n - i) := by
        ext j; simp only [mem_Icc, mem_union]; omega
      have hdj : Disjoint (Finset.Icc 1 i) (Finset.Icc (i + 1) (n - i)) := by
        rw [Finset.disjoint_left]; intro j h1' h2'; simp only [mem_Icc] at h1' h2'; omega
      rw [h1, h2, hsp, Finset.sum_union hdj, add_sub_cancel_left]
    rw [b_fn, ← Finset.mul_sum]
    rw [← hharm_diff]; ring
  rw [hb_tail, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_mem : j ∈ Finset.Icc 1 (2 * n) := by
    simp only [mem_Icc] at hi hj ⊢; omega
  have hdvd : j ∣ d_fn n := Finset.dvd_lcm (f := id) hj_mem
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hj).1; omega)
  have hdiv : ((d_fn n / j : ℕ) : ℝ) = (d_fn n : ℝ) / (j : ℝ) := by
    rw [eq_div_iff hj0]
    exact_mod_cast Nat.div_mul_cancel hdvd
  push_cast
  rw [hdiv]; ring

lemma A_fn_eq_F (n M : ℕ) (hM : n + 1 ≤ M) :
    A_fn n M = ((M - n : ℕ) : ℝ) * F_fn n M - ∑ m ∈ Finset.Icc (n + 1) M, F_fn n m := by
  unfold A_fn
  have hterm : ∀ m ∈ Finset.Icc (n + 1) M,
      ∫ x in (m : ℝ)..(M : ℝ), (R_fn n x) ^ 2 = F_fn n (M : ℝ) - F_fn n (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (mem_Icc.mp hm).1; omega
    have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (mem_Icc.mp hm).2
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hderiv : ∀ x ∈ Set.uIcc (m : ℝ) (M : ℝ), HasDerivAt (F_fn n) ((R_fn n x) ^ 2) x := by
      intro x hx
      rw [Set.uIcc_of_le hmM] at hx
      exact hasDerivAt_F n x (lt_of_lt_of_le hm0 hx.1)
    have hint : IntervalIntegrable (fun x => (R_fn n x) ^ 2) MeasureTheory.volume (m : ℝ) (M : ℝ) :=
      (continuousOn_R_sq n (m : ℝ) (M : ℝ) hm0).intervalIntegrable_of_Icc hmM
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  congr 1
  have : M + 1 - (n + 1) = M - n := by omega
  rw [this]

lemma abs_log_one_add_sub_le {u : ℝ} (hu : 0 ≤ u) : |Real.log (1 + u) - u| ≤ u ^ 2 := by
  have h1 : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)
    linarith
  have h2 : u - u ^ 2 ≤ Real.log (1 + u) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + u by linarith)
    have hrat : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      have hpos : 0 < 1 + u := by linarith
      have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
      rw [this]
      have hdiff : u / (1 + u) + u ^ 2 - u = u ^ 3 / (1 + u) := by field_simp [hpos.ne']; ring
      have h3 : 0 ≤ u ^ 3 / (1 + u) := by positivity
      linarith
    linarith
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma tendsto_mul_F (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun M : ℕ => ((M - n : ℕ) : ℝ) * F_fn n M) atTop (𝓝 0) := by
  let C : ℝ := (∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) * (n : ℝ)) +
    ∑ i ∈ Finset.Icc 0 n, |b_fn n i| * (n : ℝ) ^ 2
  have hF_bound : ∀ M : ℕ, 1 ≤ M → |F_fn n (M : ℝ)| ≤ C / (M : ℝ) ^ 2 := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have h1 : ∑ i ∈ Finset.Icc 0 n, b_fn n i * Real.log ((M : ℝ) + (i : ℝ)) =
        ∑ i ∈ Finset.Icc 0 n, b_fn n i * Real.log (1 + (i : ℝ) / (M : ℝ)) := by
      have hz : ∑ i ∈ Finset.Icc 0 n, b_fn n i * Real.log (M : ℝ) = 0 := by
        rw [← Finset.sum_mul, sum_b_eq_zero, zero_mul]
      calc ∑ i ∈ Finset.Icc 0 n, b_fn n i * Real.log ((M : ℝ) + (i : ℝ))
          = ∑ i ∈ Finset.Icc 0 n, b_fn n i * Real.log ((M : ℝ) + (i : ℝ)) -
              ∑ i ∈ Finset.Icc 0 n, b_fn n i * Real.log (M : ℝ) := by rw [hz, sub_zero]
        _ = ∑ i ∈ Finset.Icc 0 n, b_fn n i * (Real.log ((M : ℝ) + (i : ℝ)) - Real.log (M : ℝ)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i ∈ Finset.Icc 0 n, b_fn n i * Real.log (1 + (i : ℝ) / (M : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Real.log_div (by positivity) hMpos.ne']
            congr 2; field_simp [hMpos.ne']
    have h2 : F_fn n (M : ℝ) =
        (∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) * (1 / (M : ℝ) - 1 / ((M : ℝ) + (i : ℝ)))) +
        ∑ i ∈ Finset.Icc 0 n, b_fn n i * (Real.log (1 + (i : ℝ) / (M : ℝ)) - (i : ℝ) / (M : ℝ)) := by
      unfold F_fn
      rw [h1]
      have hcancel : (∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) / (M : ℝ)) =
          ∑ i ∈ Finset.Icc 0 n, b_fn n i * ((i : ℝ) / (M : ℝ)) := by
        rw [← Finset.sum_div, ← sum_mul_b_eq n hn, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hsum1 : ∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) * (1 / (M : ℝ) - 1 / ((M : ℝ) + (i : ℝ))) =
          (∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) / (M : ℝ)) -
          ∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) / ((M : ℝ) + (i : ℝ)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      have hsum2 : ∑ i ∈ Finset.Icc 0 n, b_fn n i * (Real.log (1 + (i : ℝ) / (M : ℝ)) - (i : ℝ) / (M : ℝ)) =
          (∑ i ∈ Finset.Icc 0 n, b_fn n i * Real.log (1 + (i : ℝ) / (M : ℝ))) -
          ∑ i ∈ Finset.Icc 0 n, b_fn n i * ((i : ℝ) / (M : ℝ)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum1, hsum2, hcancel]; ring
    rw [h2]
    have ha1 : |∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) * (1 / (M : ℝ) - 1 / ((M : ℝ) + (i : ℝ)))| ≤
        (∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) * (n : ℝ)) / (M : ℝ) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      have hdiff : 1 / (M : ℝ) - 1 / ((M : ℝ) + (i : ℝ)) = (i : ℝ) / ((M : ℝ) * ((M : ℝ) + (i : ℝ))) := by
        have hMi : (M : ℝ) + (i : ℝ) ≠ 0 := by positivity
        field_simp [hMpos.ne', hMi]; ring
      rw [hdiff, abs_of_nonneg (by positivity)]
      have hle : (i : ℝ) / ((M : ℝ) * ((M : ℝ) + (i : ℝ))) ≤ (n : ℝ) / (M : ℝ) ^ 2 := by
        have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hi).2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hMi : (M : ℝ) ≤ (M : ℝ) + (i : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        calc (i : ℝ) * (M : ℝ) ^ 2 = (i : ℝ) * ((M : ℝ) * (M : ℝ)) := by ring
          _ ≤ (i : ℝ) * ((M : ℝ) * ((M : ℝ) + (i : ℝ))) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMi hMpos.le) hi0
          _ ≤ (n : ℝ) * ((M : ℝ) * ((M : ℝ) + (i : ℝ))) :=
              mul_le_mul_of_nonneg_right hin (by positivity)
      calc (n.choose i : ℝ) ^ 2 * ((i : ℝ) / ((M : ℝ) * ((M : ℝ) + (i : ℝ))))
          ≤ (n.choose i : ℝ) ^ 2 * ((n : ℝ) / (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ = (n.choose i : ℝ) ^ 2 * (n : ℝ) / (M : ℝ) ^ 2 := by ring
    have ha2 : |∑ i ∈ Finset.Icc 0 n, b_fn n i * (Real.log (1 + (i : ℝ) / (M : ℝ)) - (i : ℝ) / (M : ℝ))| ≤
        (∑ i ∈ Finset.Icc 0 n, |b_fn n i| * (n : ℝ) ^ 2) / (M : ℝ) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul]
      have hlog := abs_log_one_add_sub_le (show 0 ≤ (i : ℝ) / (M : ℝ) by positivity)
      have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hi).2
      have hsq : ((i : ℝ) / (M : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hin 2) (by positivity)
      calc |b_fn n i| * |Real.log (1 + (i : ℝ) / (M : ℝ)) - (i : ℝ) / (M : ℝ)|
          ≤ |b_fn n i| * ((n : ℝ) ^ 2 / (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hlog.trans hsq) (abs_nonneg _)
        _ = |b_fn n i| * (n : ℝ) ^ 2 / (M : ℝ) ^ 2 := by ring
    refine (abs_add_le _ _).trans ?_
    dsimp only [C]; rw [add_div]; linarith
  have ht0 : Tendsto (fun M : ℕ => C / (M : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero_norm' ?_ ht0
  filter_upwards [eventually_ge_atTop (n + 1)] with M hM
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMn : ((M - n : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M n
  calc ((M - n : ℕ) : ℝ) * |F_fn n (M : ℝ)|
      ≤ (M : ℝ) * (C / (M : ℝ) ^ 2) := mul_le_mul hMn (hF_bound M hM1) (abs_nonneg _) hMpos.le
    _ = C / (M : ℝ) := by field_simp [hMpos.ne']

lemma tendsto_neg_sum_F (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun M : ℕ => -(∑ m ∈ Finset.Icc (n + 1) M, F_fn n m)) atTop
      (𝓝 (((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ))) := by
  -- Express -(∑_{m=n+1}^M F_fn n m) explicitly for M ≥ n + 1
  have h_id : ∀ M : ℕ, n + 1 ≤ M →
      -(∑ m ∈ Finset.Icc (n + 1) M, F_fn n m) =
        ((2 * n).choose n : ℝ) * ((harmonic M : ℝ) - Real.log (M : ℝ)) +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ) +
        (∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) * ((harmonic (M + i) : ℝ) - (harmonic M : ℝ))) -
        (∑ i ∈ Finset.Icc 0 n, b_fn n i * ∑ s ∈ Finset.Icc 1 i, Real.log (1 + (s : ℝ) / (M : ℝ))) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    unfold F_fn
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_add, neg_neg]
    -- Part 1: harmonic sum
    have hpart1 : ∑ m ∈ Finset.Icc (n + 1) M, ∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) / ((m : ℝ) + (i : ℝ)) =
        ((2 * n).choose n : ℝ) * (harmonic M : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ) +
        ∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) * ((harmonic (M + i) : ℝ) - (harmonic M : ℝ)) := by
      rw [Finset.sum_comm]
      have hinner : ∀ i ∈ Finset.Icc 0 n,
          ∑ m ∈ Finset.Icc (n + 1) M, ((n.choose i : ℝ) ^ 2) / ((m : ℝ) + (i : ℝ)) =
            ((n.choose i : ℝ) ^ 2) * ((harmonic (M + i) : ℝ) - (harmonic (n + i) : ℝ)) := by
        intro i _
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
        congr 1
        have h1 : (harmonic (M + i) : ℝ) = ∑ r ∈ Finset.Icc 1 (M + i), (r : ℝ)⁻¹ := by
          rw [harmonic_eq_sum_Icc]; push_cast; rfl
        have h2 : (harmonic (n + i) : ℝ) = ∑ r ∈ Finset.Icc 1 (n + i), (r : ℝ)⁻¹ := by
          rw [harmonic_eq_sum_Icc]; push_cast; rfl
        have hsp : Finset.Icc 1 (M + i) = Finset.Icc 1 (n + i) ∪ Finset.Icc (n + i + 1) (M + i) := by
          ext r; simp only [mem_Icc, mem_union]; omega
        have hdj : Disjoint (Finset.Icc 1 (n + i)) (Finset.Icc (n + i + 1) (M + i)) := by
          rw [Finset.disjoint_left]; intro r h1' h2'; simp only [mem_Icc] at h1' h2'; omega
        rw [h1, h2, hsp, Finset.sum_union hdj, add_sub_cancel_left]
        refine Finset.sum_bij (fun m _ => m + i) ?_ ?_ ?_ ?_
        · intro m hm; simp only [mem_Icc] at hm ⊢; omega
        · intro m₁ _ m₂ _ h; omega
        · intro r hr; simp only [mem_Icc] at hr
          exact ⟨r - i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m _; push_cast; rfl
      rw [Finset.sum_congr rfl hinner, z_fn_div_d]
      have hch : ∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) = ((2 * n).choose n : ℝ) := by
        exact_mod_cast sum_choose_sq n
      rw [← hch, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    -- Part 2: log sum
    have hpart2 : -(∑ m ∈ Finset.Icc (n + 1) M, ∑ i ∈ Finset.Icc 0 n, b_fn n i * Real.log ((m : ℝ) + (i : ℝ))) =
        -((2 * n).choose n : ℝ) * Real.log (M : ℝ) + L_fn n / (d_fn n : ℝ) -
        ∑ i ∈ Finset.Icc 0 n, b_fn n i * ∑ s ∈ Finset.Icc 1 i, Real.log (1 + (s : ℝ) / (M : ℝ)) := by
      rw [Finset.sum_comm]
      have hinner : ∀ i ∈ Finset.Icc 0 n,
          ∑ m ∈ Finset.Icc (n + 1) M, b_fn n i * Real.log ((m : ℝ) + (i : ℝ)) =
            b_fn n i * (∑ r ∈ Finset.Icc (n + 1) M, Real.log (r : ℝ)) +
            b_fn n i * ((i : ℝ) * Real.log (M : ℝ)) +
            b_fn n i * (∑ s ∈ Finset.Icc 1 i, Real.log (1 + (s : ℝ) / (M : ℝ))) -
            b_fn n i * (∑ k ∈ Finset.Icc 1 i, Real.log ((n + k : ℕ) : ℝ)) := by
        intro i hi
        rw [← Finset.mul_sum]
        have hshift : ∑ m ∈ Finset.Icc (n + 1) M, Real.log ((m : ℝ) + (i : ℝ)) =
            ∑ r ∈ Finset.Icc (n + 1 + i) (M + i), Real.log (r : ℝ) := by
          refine Finset.sum_bij (fun m _ => m + i) ?_ ?_ ?_ ?_
          · intro m hm; simp only [mem_Icc] at hm ⊢; omega
          · intro m₁ _ m₂ _ h; omega
          · intro r hr; simp only [mem_Icc] at hr
            exact ⟨r - i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m _; push_cast; rfl
        have hsp1 : Finset.Icc (n + 1) (M + i) = Finset.Icc (n + 1) (n + i) ∪ Finset.Icc (n + 1 + i) (M + i) := by
          ext r; simp only [mem_Icc, mem_union]; omega
        have hdj1 : Disjoint (Finset.Icc (n + 1) (n + i)) (Finset.Icc (n + 1 + i) (M + i)) := by
          rw [Finset.disjoint_left]; intro r h1' h2'; simp only [mem_Icc] at h1' h2'; omega
        have hsp2 : Finset.Icc (n + 1) (M + i) = Finset.Icc (n + 1) M ∪ Finset.Icc (M + 1) (M + i) := by
          ext r; simp only [mem_Icc, mem_union]; omega
        have hdj2 : Disjoint (Finset.Icc (n + 1) M) (Finset.Icc (M + 1) (M + i)) := by
          rw [Finset.disjoint_left]; intro r h1' h2'; simp only [mem_Icc] at h1' h2'; omega
        have htele : ∑ r ∈ Finset.Icc (n + 1 + i) (M + i), Real.log (r : ℝ) =
            (∑ r ∈ Finset.Icc (n + 1) M, Real.log (r : ℝ)) +
            (∑ r ∈ Finset.Icc (M + 1) (M + i), Real.log (r : ℝ)) -
            ∑ r ∈ Finset.Icc (n + 1) (n + i), Real.log (r : ℝ) := by
          have eq1 := Finset.sum_union hdj1 (f := fun r : ℕ => Real.log (r : ℝ))
          have eq2 := Finset.sum_union hdj2 (f := fun r : ℕ => Real.log (r : ℝ))
          rw [← hsp1] at eq1; rw [← hsp2] at eq2; linarith
        have htail : ∑ r ∈ Finset.Icc (M + 1) (M + i), Real.log (r : ℝ) =
            (i : ℝ) * Real.log (M : ℝ) + ∑ s ∈ Finset.Icc 1 i, Real.log (1 + (s : ℝ) / (M : ℝ)) := by
          have hbij : ∑ r ∈ Finset.Icc (M + 1) (M + i), Real.log (r : ℝ) =
              ∑ s ∈ Finset.Icc 1 i, (Real.log (M : ℝ) + Real.log (1 + (s : ℝ) / (M : ℝ))) := by
            refine Finset.sum_bij (fun r _ => r - M) ?_ ?_ ?_ ?_
            · intro r hr; simp only [mem_Icc] at hr ⊢; omega
            · intro r₁ h1' r₂ h2' h; simp only [mem_Icc] at h1' h2'; omega
            · intro s hs; simp only [mem_Icc] at hs
              exact ⟨M + s, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro r hr; simp only [mem_Icc] at hr
              rw [← Real.log_mul hMpos.ne' (by positivity)]
              congr 1
              have hsub : ((r - M : ℕ) : ℝ) = (r : ℝ) - (M : ℝ) := Nat.cast_sub (by omega)
              rw [hsub]; field_simp [hMpos.ne']; ring
          rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [Nat.add_sub_cancel]
        have hhead : ∑ r ∈ Finset.Icc (n + 1) (n + i), Real.log (r : ℝ) =
            ∑ k ∈ Finset.Icc 1 i, Real.log ((n + k : ℕ) : ℝ) := by
          refine Finset.sum_bij (fun r _ => r - n) ?_ ?_ ?_ ?_
          · intro r hr; simp only [mem_Icc] at hr ⊢; omega
          · intro r₁ h1' r₂ h2' h; simp only [mem_Icc] at h1' h2'; omega
          · intro k hk; simp only [mem_Icc] at hk
            exact ⟨n + k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr; simp only [mem_Icc] at hr; congr 2; omega
        rw [hshift, htele, htail, hhead]; ring
      rw [Finset.sum_congr rfl hinner]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hz1 : ∑ i ∈ Finset.Icc 0 n, b_fn n i * ∑ r ∈ Finset.Icc (n + 1) M, Real.log (r : ℝ) = 0 := by
        rw [← Finset.sum_mul, sum_b_eq_zero, zero_mul]
      have hlogM : ∑ i ∈ Finset.Icc 0 n, b_fn n i * ((i : ℝ) * Real.log (M : ℝ)) =
          ((2 * n).choose n : ℝ) * Real.log (M : ℝ) := by
        have hch : ∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) = ((2 * n).choose n : ℝ) := by
          exact_mod_cast sum_choose_sq n
        calc ∑ i ∈ Finset.Icc 0 n, b_fn n i * ((i : ℝ) * Real.log (M : ℝ))
            = (∑ i ∈ Finset.Icc 0 n, (i : ℝ) * b_fn n i) * Real.log (M : ℝ) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = ((2 * n).choose n : ℝ) * Real.log (M : ℝ) := by rw [sum_mul_b_eq n hn, hch]
      rw [hz1, zero_add, hlogM, ← L_fn_div_d]; ring
    rw [hpart1, hpart2]; ring
  -- Take limits as M -> ∞
  have hlim_main : Tendsto (fun M : ℕ =>
      ((2 * n).choose n : ℝ) * ((harmonic M : ℝ) - Real.log (M : ℝ)) +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ)) atTop
      (𝓝 (((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ))) := by
    refine ((Real.tendsto_harmonic_sub_log.const_mul _).add tendsto_const_nhds).sub tendsto_const_nhds
  have hlim_err1 : Tendsto (fun M : ℕ =>
      ∑ i ∈ Finset.Icc 0 n, ((n.choose i : ℝ) ^ 2) * ((harmonic (M + i) : ℝ) - (harmonic M : ℝ)))
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _i ∈ Finset.Icc 0 n, ((n.choose _i : ℝ) ^ 2) * (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun i _ => ?_
    refine Tendsto.const_mul _ ?_
    have hdiff_eq : ∀ M : ℕ, (harmonic (M + i) : ℝ) - (harmonic M : ℝ) =
        ∑ s ∈ Finset.Icc 1 i, ((M : ℝ) + (s : ℝ))⁻¹ := by
      intro M
      have h1 : (harmonic (M + i) : ℝ) = ∑ r ∈ Finset.Icc 1 (M + i), (r : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
      have h2 : (harmonic M : ℝ) = ∑ r ∈ Finset.Icc 1 M, (r : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc]; push_cast; rfl
      have hsp : Finset.Icc 1 (M + i) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (M + i) := by
        ext r; simp only [mem_Icc, mem_union]; omega
      have hdj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (M + i)) := by
        rw [Finset.disjoint_left]; intro r h1' h2'; simp only [mem_Icc] at h1' h2'; omega
      rw [h1, h2, hsp, Finset.sum_union hdj, add_sub_cancel_left]
      refine Finset.sum_bij (fun r _ => r - M) ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_Icc] at hr ⊢; omega
      · intro r₁ h1' r₂ h2' h; simp only [mem_Icc] at h1' h2'; omega
      · intro s hs; simp only [mem_Icc] at hs
        exact ⟨M + s, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; simp only [mem_Icc] at hr
        have : (M : ℝ) + ((r - M : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Nat.add_sub_of_le (by omega)
        rw [this]
    simp_rw [hdiff_eq]
    have hz' : (0 : ℝ) = ∑ _s ∈ Finset.Icc 1 i, (0 : ℝ) := by simp
    rw [hz']
    refine tendsto_finsetSum _ fun s _ => ?_
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_err2 : Tendsto (fun M : ℕ =>
      ∑ i ∈ Finset.Icc 0 n, b_fn n i * ∑ s ∈ Finset.Icc 1 i, Real.log (1 + (s : ℝ) / (M : ℝ)))
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ i ∈ Finset.Icc 0 n, b_fn n i * ∑ _s ∈ Finset.Icc 1 i, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ <| tendsto_finsetSum _ fun s _ => ?_
    have h1 : Tendsto (fun M : ℕ => 1 + (s : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun M : ℕ => 1 + (s : ℝ) / (M : ℝ)) atTop (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (s : ℝ)
      simpa using h0
    simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
  have hlim_all := (hlim_main.add hlim_err1).sub hlim_err2
  simp only [add_zero, sub_zero] at hlim_all
  refine hlim_all.congr' ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with M hM
  exact (h_id M hM).symm

theorem sondow_main_bound (n : ℕ) (hn : 1 ≤ n) :
    let r := ((d_fn n * (2 * n).choose n : ℕ) : ℝ) * Real.eulerMascheroniConstant + L_fn n - (z_fn n : ℤ)
    0 ≤ r ∧ r ≤ 3 * (d_fn n : ℝ) / (16 : ℝ) ^ n := by
  have hA_lim : Tendsto (fun M : ℕ => A_fn n M) atTop
      (𝓝 (((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ))) := by
    have hsub := (tendsto_mul_F n hn).add (tendsto_neg_sum_F n hn)
    simp only [zero_add] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with M hM
    rw [A_fn_eq_F n M hM]; ring
  have hlow : 0 ≤ ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant +
      L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ) :=
    ge_of_tendsto hA_lim (Filter.Eventually.of_forall fun M => A_fn_nonneg n M)
  have hhigh : ((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant +
      L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ) ≤ 3 / (16 : ℝ) ^ n :=
    le_of_tendsto hA_lim (by filter_upwards [eventually_ge_atTop (n + 1)] with M hM using A_fn_le n M hn hM)
  have hdpos : (0 : ℝ) < (d_fn n : ℝ) := by exact_mod_cast d_fn_pos n
  have hmul : ((d_fn n * (2 * n).choose n : ℕ) : ℝ) * Real.eulerMascheroniConstant + L_fn n - ((z_fn n : ℤ) : ℝ) =
      (d_fn n : ℝ) * (((2 * n).choose n : ℝ) * Real.eulerMascheroniConstant +
        L_fn n / (d_fn n : ℝ) - (z_fn n : ℝ) / (d_fn n : ℝ)) := by
    push_cast
    field_simp [hdpos.ne']
  dsimp only
  rw [hmul]
  constructor
  · exact mul_nonneg hdpos.le hlow
  · calc (d_fn n : ℝ) * _ ≤ (d_fn n : ℝ) * (3 / (16 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hhigh hdpos.le
      _ = 3 * (d_fn n : ℝ) / (16 : ℝ) ^ n := by ring

end OMA.Proof_Irrational_eulerMascheroniConstant_R1_H1

theorem OMA.solution : OMA.R_Irrational_irrational_eulerMascheroniConstant_R1.H1 := by
  obtain ⟨N₀, hN₀⟩ := OMA.Proof_Irrational_eulerMascheroniConstant_R1_H1.cheb_lcmUpto_bound
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hb := OMA.Proof_Irrational_eulerMascheroniConstant_R1_H1.sondow_main_bound n hn1
  have hlt := hN₀ n hn0
  exact ⟨(OMA.Proof_Irrational_eulerMascheroniConstant_R1_H1.z_fn n : ℤ), hb.1, lt_of_le_of_lt hb.2 hlt⟩
