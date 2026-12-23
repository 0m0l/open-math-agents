import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

open Finset Real
open scoped Classical

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2`
(MR Lemma 3: Halász bound with `1 / (ω_{[P_U, Q_U]}(m) + 1)` weight)

Using `1 / (ω_U(m) + 1) = ∫_0^1 α^{ω_U(m)} dα` and Abel summation, we reduce MR Lemma 3 to:
1. (`H1`) Standard Halász theorem for a single 1-bounded multiplicative function `h`.
2. (`H2`) Mertens second theorem on `(a, b]` (proved elementary in `H2.lean`).
-/

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1

/-- Standard Halász's theorem (Montgomery–Vaughan Theorem 6.2) for a 1-bounded multiplicative function `h`. -/
def H1 : Prop :=
  ∃ C x₀ : ℝ, 0 < C ∧ ∀ x T M : ℝ, x₀ ≤ x → 1 ≤ T → T ≤ Real.log x → 0 ≤ M →
    ∀ h : ℕ → ℂ, h 1 = 1 →
    (∀ m n : ℕ, Nat.Coprime m n → h (m * n) = h m * h n) →
    (∀ n : ℕ, ‖h n‖ ≤ 1) →
    (∀ τ : ℝ, |τ| ≤ T →
      M ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n‖ ≤ C * x * (Real.exp (-M) * (M + 1) + 1 / T)

/-- Mertens second theorem on `(a, b]`: `|∑_{a < p ≤ b} 1/p - log(log b / log a)| ≤ 160 / log a`. -/
def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ b →
    |∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤ 160 / Real.log (a : ℝ)

lemma int_pow_zero_one (k : ℕ) :
    ∫ α in (0 : ℝ)..1, (α : ℂ) ^ k = 1 / ((k + 1 : ℕ) : ℂ) := by
  have hR : ∫ α in (0 : ℝ)..1, α ^ k = 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [integral_pow]; simp
  have hC : ∫ α in (0 : ℝ)..1, ((α ^ k : ℝ) : ℂ) = ((∫ α in (0 : ℝ)..1, α ^ k : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  simpa [hR] using hC

lemma om_mul_coprime (A B m n : ℕ) (hcop : Nat.Coprime m n) :
    ((Finset.Icc A B).filter (fun p => p.Prime ∧ p ∣ m * n)).card =
      ((Finset.Icc A B).filter (fun p => p.Prime ∧ p ∣ m)).card +
      ((Finset.Icc A B).filter (fun p => p.Prime ∧ p ∣ n)).card := by
  have hdisj : Disjoint
      ((Finset.Icc A B).filter (fun p => p.Prime ∧ p ∣ m))
      ((Finset.Icc A B).filter (fun p => p.Prime ∧ p ∣ n)) := by
    refine Finset.disjoint_filter.2 fun p _ ⟨hp, hpm⟩ ⟨_, hpn⟩ => ?_
    have hd : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
    rw [hcop.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hI, hp, hpmn⟩
    rcases hp.dvd_mul.1 hpmn with hm | hn
    · left; exact ⟨hI, hp, hm⟩
    · right; exact ⟨hI, hp, hn⟩
  · rintro (⟨hI, hp, hm⟩ | ⟨hI, hp, hn⟩)
    · exact ⟨hI, hp, dvd_mul_of_dvd_left hm n⟩
    · exact ⟨hI, hp, dvd_mul_of_dvd_right hn m⟩

lemma abel_sum_div (h : ℕ → ℂ) {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    let S := fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, h n
    ∑ m ∈ Finset.Icc A B, h m / (m : ℂ) =
      S B / (B : ℂ) - S (A - 1) / (A : ℂ) +
        ∑ m ∈ Finset.Icc A (B - 1), S m * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ)) := by
  intro S
  induction B, hAB using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 1 A = insert A (Finset.Icc 1 (A - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hSA : S A = h A + S (A - 1) := by
      simp only [S, hIcc]; rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hempty : Finset.Icc A (A - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [Finset.Icc_self, Finset.sum_singleton, hempty, Finset.sum_empty, add_zero, hSA]
    ring
  | succ k hk ih =>
    have hIcc1 : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc A k = insert k (Finset.Icc A (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIccS : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hSk : S (k + 1) = h (k + 1) + S k := by
      simp only [S, hIccS]; rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hhk : h (k + 1) = S (k + 1) - S k := by linear_combination -hSk
    rw [hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      show k + 1 - 1 = k by omega, hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hhk]
    ring

lemma exp_shift_bound {M Δ : ℝ} (hM : 0 ≤ M) (hΔ : 0 ≤ Δ) :
    Real.exp (-max 0 (M - Δ)) * (max 0 (M - Δ) + 1) ≤
      Real.exp Δ * (Real.exp (-M) * (M + 1)) := by
  by_cases h : M ≤ Δ
  · rw [max_eq_left (by linarith), neg_zero, Real.exp_zero, zero_add, mul_one]
    have h1 : 1 ≤ Real.exp Δ * Real.exp (-M) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    nlinarith
  · push_neg at h
    rw [max_eq_right (by linarith)]
    have h1 : Real.exp (-(M - Δ)) = Real.exp Δ * Real.exp (-M) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    have hpos : 0 ≤ Real.exp Δ * Real.exp (-M) := by positivity
    nlinarith

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  rintro ⟨C₁, x₀, hC₁, hHal⟩ hMert
  refine ⟨100 * C₁ * Real.exp 1000, max (Real.exp (Real.exp 1000)) (max ((4 * max x₀ 4) ^ 2) (Real.exp 10000)),
    by positivity, fun X Z M t hX hZ_lo hZ_hi hM ht g hg1 hgm hgb hdist => ?_⟩
  set PU := Real.exp (Real.log X ^ (9799 / 10000 : ℝ))
  set QU := Real.exp (Real.log X / Real.log (Real.log X))
  set om := fun m => ((Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊).filter (fun p => p.Prime ∧ p ∣ m)).card
  have hX_ee : Real.exp (Real.exp 1000) ≤ X := le_trans (le_max_left _ _) hX
  have hX_x0 : (4 * max x₀ 4) ^ 2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_e10000 : Real.exp 10000 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_e10000
  have hlX_ge : Real.exp 1000 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 1000)]; exact Real.log_le_log (Real.exp_pos _) hX_ee
  have hlX10000 : 10000 ≤ Real.log X := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos _) hX_e10000
  have hlX_pos : 0 < Real.log X := by linarith
  have hllX1000 : 1000 ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 1000]; exact Real.log_le_log (Real.exp_pos _) hlX_ge
  have hllX_pos : 0 < Real.log (Real.log X) := by linarith
  have hlPU : Real.log PU = Real.log X ^ (9799 / 10000 : ℝ) := Real.log_exp _
  have hlQU : Real.log QU = Real.log X / Real.log (Real.log X) := Real.log_exp _
  have hPU_pos : 0 < PU := Real.exp_pos _
  have hQU_pos : 0 < QU := Real.exp_pos _
  -- `log PU ≥ 1000` and `log PU ≤ log QU`
  have hlPU_ge : 1000 ≤ Real.log PU := by
    rw [hlPU]
    calc (1000 : ℝ) ≤ (Real.exp 1000) ^ (9799 / 10000 : ℝ) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
          have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000 * (9799 / 10000 : ℝ)) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h2
          linarith
      _ ≤ Real.log X ^ (9799 / 10000 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlX_ge (by norm_num)
  have hlPU_le_QU : Real.log PU ≤ Real.log QU := by
    rw [hlPU, hlQU, le_div_iff₀ hllX_pos]
    have hll : Real.log (Real.log X) ≤ Real.log X ^ (201 / 10000 : ℝ) := by
      have hu : 0 < Real.log X ^ (201 / 10000 : ℝ) := Real.rpow_pos_of_pos hlX_pos _
      have hlog : Real.log (Real.log X ^ (201 / 10000 : ℝ)) = (201 / 10000 : ℝ) * Real.log (Real.log X) :=
        Real.log_rpow hlX_pos _
      have hexp := Real.add_one_le_exp (Real.log (Real.log X ^ (201 / 10000 : ℝ)))
      rw [Real.exp_log hu] at hexp
      -- Actually `Real.log (Real.log X) ≤ (log X)^(201/10000)` since `(201/10000) * log(log X) ≥ 20` and `e^y ≥ y^2 / 2`!
      set y := (201 / 10000 : ℝ) * Real.log (Real.log X)
      have hy20 : 20 ≤ y := by simp only [y]; linarith [hllX1000]
      have hcube : y ^ 3 / 6 ≤ Real.exp y := by
        have := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ y) 4
        simp [Finset.sum_range_succ, Nat.factorial] at this
        have hsq : 0 ≤ y ^ 2 / 2 := by positivity
        linarith
      have hre : Real.exp y = Real.log X ^ (201 / 10000 : ℝ) := by
        rw [Real.rpow_def_of_pos hlX_pos]; congr 1; simp only [y]; ring
      rw [← hre]
      have hy_ll : Real.log (Real.log X) = (10000 / 201 : ℝ) * y := by simp only [y]; ring
      have hsq20 : 400 ≤ y ^ 2 := by nlinarith
      have hcube_ge : 60 * y ≤ y ^ 3 / 6 := by nlinarith [show y ^ 3 = y * y ^ 2 by ring]
      linarith [hy_ll, hcube, hcube_ge]
    calc Real.log X ^ (9799 / 10000 : ℝ) * Real.log (Real.log X)
        ≤ Real.log X ^ (9799 / 10000 : ℝ) * Real.log X ^ (201 / 10000 : ℝ) := by gcongr
      _ = Real.log X ^ ((9799 / 10000 : ℝ) + (201 / 10000 : ℝ)) := (Real.rpow_add hlX_pos _ _).symm
      _ = Real.log X := by norm_num
  have hlog_rat_ge1 : 1 ≤ Real.log QU / Real.log PU := (one_le_div (by linarith)).2 hlPU_le_QU
  -- `Z ≥ X / QU ≥ X^(1/2)` so `log Z ≥ (1/2) log X` and `Z / 2 ≥ max x₀ 4`
  have hlQU_le : Real.log QU ≤ Real.log X / 1000 := by
    rw [hlQU]; exact div_le_div_of_nonneg_left hlX_pos.le (by norm_num) hllX1000
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) hZ_lo
  have hlogZ_ge : (9 / 10 : ℝ) * Real.log X ≤ Real.log Z := by
    have h1 : Real.log (X / QU) ≤ Real.log Z := Real.log_le_log (by positivity) hZ_lo
    rw [Real.log_div hX0.ne' hQU_pos.ne'] at h1
    linarith
  have hZ_ge_x0 : 4 * max x₀ 4 ≤ Z := by
    have h1 : Real.log (4 * max x₀ 4) ≤ Real.log Z := by
      have hpos : 0 < 4 * max x₀ 4 := by positivity
      have hsq : Real.log ((4 * max x₀ 4) ^ 2) ≤ Real.log X := Real.log_le_log (by positivity) hX_x0
      rw [Real.log_pow] at hsq; push_cast at hsq
      linarith
    exact (Real.log_le_log_iff (by positivity) hZ_pos).1 h1
  -- Set `T := (log X)^(1/16) / 2` and `Δ := log(log QU / log PU) + 1000`
  set T := Real.log X ^ (1 / 16 : ℝ) / 2
  set Δ := Real.log (Real.log QU / Real.log PU) + 1000
  have hΔ_nn : 0 ≤ Δ := by
    have : 0 ≤ Real.log (Real.log QU / Real.log PU) := Real.log_nonneg hlog_rat_ge1
    linarith
  have hT_ge1 : 1 ≤ T := by
    have h1 : (2 : ℝ) ≤ Real.log X ^ (1 / 16 : ℝ) := by
      have h16 : (2 : ℝ) ^ (16 : ℕ) ≤ Real.log X := by
        have h2e : (2 : ℝ) ^ (16 : ℕ) = 65536 := by norm_num
        have he1000 : (65536 : ℝ) ≤ Real.exp 1000 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000) 4
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        linarith
      calc (2 : ℝ) = ((2 : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ Real.log X ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) h16 (by norm_num)
    simp only [T]; linarith
  -- Bound the Mertens sums `∑_{p ∈ [PU, QU]} 1/p` and `∑_{p ∈ (Z/2, X]} 1/p`
  have hPU_ge4 : 4 ≤ PU := by
    have := Real.add_one_le_exp (Real.log PU); rw [Real.exp_log hPU_pos] at this; linarith
  have hQU_ge_PU : PU ≤ QU := (Real.log_le_log_iff hPU_pos hQU_pos).1 hlPU_le_QU
  have hmert_PQ : ∑ p ∈ (Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log QU / Real.log PU) + 10 := by
    set a := ⌈PU⌉₊ - 1
    set b := ⌊QU⌋₊
    have ha2 : 2 ≤ a := by
      have h4 : 4 ≤ ⌈PU⌉₊ := by exact_mod_cast le_trans hPU_ge4 (Nat.le_ceil PU)
      omega
    have hab : a ≤ b := by
      have h1 : ⌈PU⌉₊ - 1 ≤ ⌊PU⌋₊ := by
        have hfl : PU - 1 < (⌊PU⌋₊ : ℝ) := Nat.sub_one_lt_floor PU
        have hcl : (⌈PU⌉₊ : ℝ) < PU + 1 := Nat.ceil_lt_add_one hPU_pos.le
        have : (⌈PU⌉₊ : ℝ) - 1 < (⌊PU⌋₊ : ℝ) + 1 := by linarith
        have hnat : ⌈PU⌉₊ - 1 < ⌊PU⌋₊ + 1 := by
          have hge1 : 1 ≤ ⌈PU⌉₊ := by omega
          exact_mod_cast (by rw [Nat.cast_sub hge1]; push_cast; linarith : ((⌈PU⌉₊ - 1 : ℕ) : ℝ) < ((⌊PU⌋₊ + 1 : ℕ) : ℝ))
        omega
      exact h1.trans (Nat.floor_mono hQU_ge_PU)
    have hsub : (Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊).filter Nat.Prime ⊆ (Finset.Ioc a b).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, a, b] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hm := hMert _ _ ha2 hab
    rw [abs_le] at hm
    have ha_ge : PU / 2 ≤ (a : ℝ) := by
      have h1 : PU ≤ (⌈PU⌉₊ : ℝ) := Nat.le_ceil PU
      have hge1 : 1 ≤ ⌈PU⌉₊ := by omega
      have h2 : (a : ℝ) = (⌈PU⌉₊ : ℝ) - 1 := by simp [a, Nat.cast_sub hge1]
      linarith
    have hb_le : (b : ℝ) ≤ QU := Nat.floor_le hQU_pos.le
    have hloga_ge : Real.log PU / 2 ≤ Real.log (a : ℝ) := by
      have h1 : Real.log (PU / 2) ≤ Real.log (a : ℝ) := Real.log_le_log (by positivity) ha_ge
      rw [Real.log_div hPU_pos.ne' (by norm_num)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hlogb_le : Real.log (b : ℝ) ≤ Real.log QU :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) hb_le
    have hrat_le : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤
        Real.log (Real.log QU / Real.log PU) + 1 := by
      have h1 : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 2 * (Real.log QU / Real.log PU) := by
        rw [div_le_iff₀ (by linarith)]
        have : 2 * (Real.log QU / Real.log PU) * Real.log (a : ℝ) ≥ Real.log QU := by
          have : 0 ≤ Real.log QU / Real.log PU := by positivity
          calc 2 * (Real.log QU / Real.log PU) * Real.log (a : ℝ)
              ≥ 2 * (Real.log QU / Real.log PU) * (Real.log PU / 2) := by gcongr
            _ = Real.log QU := by field_simp [(by linarith : Real.log PU ≠ 0)]
        linarith
      have h2 : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤
          Real.log (2 * (Real.log QU / Real.log PU)) :=
        Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < b))) (by linarith)) h1
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have herr : 160 / Real.log (a : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    calc ∑ p ∈ (Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 160 / Real.log (a : ℝ) := by linarith [hm.2]
      _ ≤ Real.log (Real.log QU / Real.log PU) + 10 := by linarith
  have hmert_tail : ∀ u : ℕ, ⌈Z⌉₊ - 1 ≤ u →
      ∑ p ∈ (Finset.Ioc u ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 10 := by
    intro u hu
    by_cases hle : u ≤ ⌊X⌋₊
    · have hu_ge : Z / 2 ≤ (u : ℝ) := by
        have h1 : Z ≤ (⌈Z⌉₊ : ℝ) := Nat.le_ceil Z
        have hge2 : 2 ≤ ⌈Z⌉₊ := by
          have : (2 : ℝ) ≤ (⌈Z⌉₊ : ℝ) := by linarith [le_max_right x₀ 4]
          exact_mod_cast this
        have h2 : (⌈Z⌉₊ - 1 : ℕ) ≤ u := hu
        have h3 : ((⌈Z⌉₊ - 1 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast h2
        rw [Nat.cast_sub (by omega)] at h3; push_cast at h3
        linarith [le_max_right x₀ 4]
      have hu2 : 2 ≤ u := by
        have : (2 : ℝ) ≤ (u : ℝ) := by linarith [le_max_right x₀ 4]
        exact_mod_cast this
      have hm := hMert _ _ hu2 hle
      rw [abs_le] at hm
      have hlogu_ge : Real.log X / 2 ≤ Real.log (u : ℝ) := by
        have h1 : Real.log (Z / 2) ≤ Real.log (u : ℝ) := Real.log_le_log (by positivity) hu_ge
        rw [Real.log_div hZ_pos.ne' (by norm_num)] at h1
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hlogX_fl : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log X :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊X⌋₊)) (Nat.floor_le hX0.le)
      have hrat : Real.log (Real.log (⌊X⌋₊ : ℝ) / Real.log (u : ℝ)) ≤ 1 := by
        have h1 : Real.log (⌊X⌋₊ : ℝ) / Real.log (u : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        calc Real.log (Real.log (⌊X⌋₊ : ℝ) / Real.log (u : ℝ))
            ≤ Real.log 2 := Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊X⌋₊))) (by linarith)) h1
          _ ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have herr : 160 / Real.log (u : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith [hm.2]
    · have hempty : Finset.Ioc u ⌊X⌋₊ = ∅ := Finset.Ioc_eq_empty (by omega)
      simp [hempty]
  -- Integral representation `1 / (om m + 1) = ∫_0^1 α^(om m) dα`
  set A := ⌈Z⌉₊
  set B := ⌊2 * Z⌋₊
  have hA_ge2 : 2 ≤ A := by
    have : (2 : ℝ) ≤ (A : ℝ) := le_trans (by linarith [le_max_right x₀ 4]) (Nat.le_ceil Z)
    exact_mod_cast this
  have hAB : A ≤ B := by
    have h1 : (A : ℝ) < Z + 1 := Nat.ceil_lt_add_one hZ_pos.le
    have h2 : 2 * Z - 1 < (B : ℝ) := Nat.sub_one_lt_floor (2 * Z)
    have h3 : (A : ℝ) < (B : ℝ) + 1 := by linarith [le_max_right x₀ 4]
    have h4 : A < B + 1 := by exact_mod_cast (by push_cast; linarith : (A : ℝ) < ((B + 1 : ℕ) : ℝ))
    omega
  have hint_eq : ∑ m ∈ Finset.Icc A B, (g m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)) =
      ∫ α in (0 : ℝ)..1, ∑ m ∈ Finset.Icc A B,
        ((α : ℂ) ^ om m * g m * (m : ℂ) ^ (-Complex.I * t)) / (m : ℂ) := by
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm_pos : 0 < m := by
        have := (Finset.mem_Icc.1 hm).1; omega
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have hcpow : (m : ℂ) ^ (-(1 + Complex.I * t)) = (m : ℂ) ^ (-Complex.I * t) / (m : ℂ) := by
        rw [Complex.cpow_def_of_ne_zero hmC, Complex.cpow_def_of_ne_zero hmC,
          div_eq_mul_inv, show (m : ℂ)⁻¹ = Complex.exp (-Complex.log (m : ℂ)) by rw [Complex.exp_neg, Complex.exp_log hmC],
          ← Complex.exp_add]
        congr 1; ring
      have hpull : (fun α : ℝ => ((α : ℂ) ^ om m * g m * (m : ℂ) ^ (-Complex.I * t)) / (m : ℂ)) =
          fun α : ℝ => (α : ℂ) ^ om m * (g m * (m : ℂ) ^ (-Complex.I * t) / (m : ℂ)) := by
        funext α; ring
      rw [hpull, intervalIntegral.integral_mul_const, int_pow_zero_one, hcpow]
      ring
    · intro m _
      exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hint_eq]
  -- Bound the integrand uniformly for `α ∈ [0, 1]`
  have hpt : ∀ α ∈ Set.uIoc (0 : ℝ) 1,
      ‖∑ m ∈ Finset.Icc A B, ((α : ℂ) ^ om m * g m * (m : ℂ) ^ (-Complex.I * t)) / (m : ℂ)‖ ≤
        100 * C₁ * Real.exp 1000 * (Real.log QU / Real.log PU) *
          (Real.exp (-M) * (M + 1) + 1 / Real.log X ^ (1 / 16 : ℝ)) := by
    intro α hα
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
    have hα0 : 0 ≤ α := hα.1.le
    have hα1 : α ≤ 1 := hα.2
    let h : ℕ → ℂ := fun n => if n = 0 then 0 else (α : ℂ) ^ om n * g n * (n : ℂ) ^ (-Complex.I * t)
    have hh1 : h 1 = 1 := by
      simp only [h, one_ne_zero, ite_false, hg1, Nat.cast_one, Complex.one_cpow, mul_one]
      have hom1 : om 1 = 0 := by
        simp only [om, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ ⟨hp, hd⟩; exact hp.not_dvd_one hd
      simp [hom1]
    have hhcop : ∀ m n : ℕ, Nat.Coprime m n → h (m * n) = h m * h n := by
      intro m n hcop
      by_cases hm0 : m = 0
      · subst hm0; simp [h]
      · by_cases hn0 : n = 0
        · subst hn0; simp [h]
        · have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
          have hom_mn : om (m * n) = om m + om n := om_mul_coprime ⌈PU⌉₊ ⌊QU⌋₊ m n hcop
          simp only [h, hm0, hn0, hmn0, ite_false, hom_mn, pow_add, hgm m n]
          have hcpow : ((m * n : ℕ) : ℂ) ^ (-Complex.I * t) =
              (m : ℂ) ^ (-Complex.I * t) * (n : ℂ) ^ (-Complex.I * t) := by
            have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
            rw [Nat.cast_mul, show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl,
              show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
              Complex.mul_cpow_ofReal_nonneg hm_pos.le hn_pos.le]
          rw [hcpow]; ring
    have hhb : ∀ n : ℕ, ‖h n‖ ≤ 1 := fun n => by
      by_cases hn0 : n = 0
      · simp [h, hn0]
      · simp only [h, hn0, ite_false, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hα0]
        have hcp : ‖(n : ℂ) ^ (-Complex.I * t)‖ = 1 := by
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
          have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
          rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
          have : (Real.log n : ℂ) * (-Complex.I * t) = ↑(-(t * Real.log n)) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hcp, mul_one]
        calc α ^ om n * ‖g n‖ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hα0 hα1) (hgb n) (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
    -- Partial sum bound via `H1` for every `N ∈ [A - 1, B]`
    set M' := max 0 (M - Δ)
    have hS_bd : ∀ N : ℕ, A - 1 ≤ N → N ≤ B →
        ‖∑ n ∈ Finset.Icc 1 N, h n‖ ≤ C₁ * (N : ℝ) * (Real.exp (-M') * (M' + 1) + 1 / T) := by
      intro N hNA hNB
      have hN_ge : Z / 2 ≤ (N : ℝ) := by
        have h1 : Z ≤ (A : ℝ) := Nat.le_ceil Z
        have h2 : ((A - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNA
        rw [Nat.cast_sub (by omega)] at h2; push_cast at h2
        linarith [le_max_right x₀ 4]
      have hN_x0 : x₀ ≤ (N : ℝ) := by linarith [le_max_left x₀ 4]
      have hN_le : (N : ℝ) ≤ 2 * Z :=
        (by exact_mod_cast hNB : (N : ℝ) ≤ (B : ℝ)).trans (Nat.floor_le (by positivity))
      have hT_le_logN : T ≤ Real.log (N : ℝ) := by
        have hlogN : Real.log X / 2 ≤ Real.log (N : ℝ) := by
          have h1 : Real.log (Z / 2) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN_ge
          rw [Real.log_div hZ_pos.ne' (by norm_num)] at h1
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hpow : Real.log X ^ (1 / 16 : ℝ) ≤ Real.log X := by
          calc Real.log X ^ (1 / 16 : ℝ) ≤ Real.log X ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Real.log X := Real.rpow_one _
        simp only [T]; linarith
      have hdist_h : ∀ τ : ℝ, |τ| ≤ T →
          M' ≤ ∑ p ∈ (Finset.Icc 1 ⌊(N : ℝ)⌋₊).filter Nat.Prime,
            (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) := by
        intro τ hτ
        rw [Nat.floor_natCast]
        by_cases hMle : M ≤ Δ
        · simp only [M', max_eq_left (by linarith : M - Δ ≤ 0)]
          refine Finset.sum_nonneg fun p _ => div_nonneg ?_ (Nat.cast_nonneg p)
          have hre : (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re ≤ 1 := by
            calc (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re
                ≤ ‖h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))‖ := Complex.re_le_norm _
              _ = ‖h p‖ * ‖Complex.exp (↑(-(τ * Real.log (p : ℝ))) * Complex.I)‖ := by
                  rw [norm_mul]; congr 2; push_cast; ring
              _ = ‖h p‖ := by rw [Complex.norm_exp_ofReal_mul_I, mul_one]
              _ ≤ 1 := hhb p
          linarith
        · push_neg at hMle
          simp only [M', max_eq_right (by linarith : 0 ≤ M - Δ)]
          have hτ' : |(t + τ) - t| ≤ Real.log X ^ (1 / 16 : ℝ) / 2 := by
            simpa [add_sub_cancel_left, T] using hτ
          have hM_le := hdist (t + τ) hτ'
          -- Compare `∑_{p ≤ X}` (for `g`) with `∑_{p ≤ N}` (for `h`)
          have hterm_g_nn : ∀ p : ℕ, 0 ≤ (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ) := fun p => by
            refine div_nonneg ?_ (Nat.cast_nonneg p)
            have hre : (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re ≤ 1 := by
              calc _ ≤ ‖g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))‖ := Complex.re_le_norm _
                _ = ‖g p‖ * ‖Complex.exp (↑(-((t + τ) * Real.log (p : ℝ))) * Complex.I)‖ := by
                    rw [norm_mul]; congr 2; push_cast; ring
                _ = ‖g p‖ := by rw [Complex.norm_exp_ofReal_mul_I, mul_one]
                _ ≤ 1 := hgb p
            linarith
          have hterm_h_nn : ∀ p : ℕ, 0 ≤ (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) := fun p => by
            refine div_nonneg ?_ (Nat.cast_nonneg p)
            have hre : (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re ≤ 1 := by
              calc _ ≤ ‖h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))‖ := Complex.re_le_norm _
                _ = ‖h p‖ * ‖Complex.exp (↑(-(τ * Real.log (p : ℝ))) * Complex.I)‖ := by
                    rw [norm_mul]; congr 2; push_cast; ring
                _ = ‖h p‖ := by rw [Complex.norm_exp_ofReal_mul_I, mul_one]
                _ ≤ 1 := hhb p
            linarith
          -- Pointwise comparison for primes `p ≤ min N ⌊X⌋₊`
          have hdiff_pt : ∀ p ∈ (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime,
              (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ) -
              (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) ≤
              if p ∈ Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊ then (1 : ℝ) / (p : ℝ) else 0 := by
            intro p hp
            have hpr : p.Prime := (Finset.mem_filter.1 hp).2
            have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
            have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hpr.ne_zero
            set z : ℂ := g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))
            have hhz : h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ)) = (α : ℂ) ^ om p * z := by
              simp only [h, hpr.ne_zero, ite_false, z]
              rw [Complex.cpow_def_of_ne_zero hpC, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp0.le]
              have hmul : Complex.exp ((Real.log (p : ℝ) : ℂ) * (-Complex.I * t)) *
                  Complex.exp (-Complex.I * τ * (Real.log (p : ℝ) : ℂ)) =
                  Complex.exp (-Complex.I * (t + τ) * (Real.log (p : ℝ) : ℂ)) := by
                rw [← Complex.exp_add]; congr 1; push_cast; ring
              calc (α : ℂ) ^ om p * g p * Complex.exp ((Real.log (p : ℝ) : ℂ) * (-Complex.I * t)) *
                    Complex.exp (-Complex.I * τ * (Real.log (p : ℝ) : ℂ))
                  = (α : ℂ) ^ om p * g p * (Complex.exp ((Real.log (p : ℝ) : ℂ) * (-Complex.I * t)) *
                    Complex.exp (-Complex.I * τ * (Real.log (p : ℝ) : ℂ))) := by ring
                _ = (α : ℂ) ^ om p * (g p * Complex.exp (-Complex.I * (t + τ) * (Real.log (p : ℝ) : ℂ))) := by
                    rw [hmul]; ring
            have hre_h : (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re = α ^ om p * z.re := by
              rw [hhz, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
            have hz_abs : |z.re| ≤ 1 := by
              calc |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
                _ = ‖g p‖ * ‖Complex.exp (↑(-((t + τ) * Real.log (p : ℝ))) * Complex.I)‖ := by
                    simp only [z, norm_mul]; congr 2; push_cast; ring
                _ = ‖g p‖ := by rw [Complex.norm_exp_ofReal_mul_I, mul_one]
                _ ≤ 1 := hgb p
            split_ifs with hPQ
            · rw [hre_h, ← sub_div]
              refine div_le_div_of_nonneg_right ?_ hp0.le
              have hpow : 0 ≤ α ^ om p ∧ α ^ om p ≤ 1 := ⟨pow_nonneg hα0 _, pow_le_one₀ hα0 hα1⟩
              have hzr := abs_le.1 hz_abs
              nlinarith
            · have hom0 : om p = 0 := by
                simp only [om, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro q hq ⟨hqpr, hqp⟩
                have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqpr hpr).1 hqp
                exact hPQ (hqeq ▸ hq)
              rw [hre_h, hom0, pow_zero, one_mul, sub_self]
          -- Split `∑_{p ≤ X}` into `p ≤ min N ⌊X⌋₊` and `p ∈ (N, ⌊X⌋₊]`
          have hX_split : ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
                (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ) ≤
              (∑ p ∈ (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime,
                (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ)) +
              (∑ p ∈ (Finset.Ioc N ⌊X⌋₊).filter Nat.Prime, (2 : ℝ) / (p : ℝ)) := by
            have hsub : (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime ⊆
                (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime ∪ (Finset.Ioc N ⌊X⌋₊).filter Nat.Prime := by
              intro p hp
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
              by_cases hle : p ≤ N
              · left; exact ⟨⟨hp.1.1, le_min hle hp.1.2⟩, hp.2⟩
              · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
            calc ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
                    (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ)
                ≤ ∑ p ∈ (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime ∪ (Finset.Ioc N ⌊X⌋₊).filter Nat.Prime,
                    (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hterm_g_nn p)
              _ ≤ (∑ p ∈ (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime,
                    (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ)) +
                  (∑ p ∈ (Finset.Ioc N ⌊X⌋₊).filter Nat.Prime,
                    (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ)) := by
                  have hi := Finset.sum_union_inter
                    (s₁ := (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime)
                    (s₂ := (Finset.Ioc N ⌊X⌋₊).filter Nat.Prime)
                    (f := fun p : ℕ => (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ))
                  have hnn : 0 ≤ ∑ p ∈ (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime ∩ (Finset.Ioc N ⌊X⌋₊).filter Nat.Prime,
                      (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ) :=
                    Finset.sum_nonneg fun p _ => hterm_g_nn p
                  linarith
              _ ≤ (∑ p ∈ (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime,
                    (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ)) +
                  (∑ p ∈ (Finset.Ioc N ⌊X⌋₊).filter Nat.Prime, (2 : ℝ) / (p : ℝ)) := by
                  refine add_le_add le_rfl (Finset.sum_le_sum fun p _ => ?_)
                  have hz_ge : -1 ≤ (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re := by
                    have := (abs_le.1 (Complex.abs_re_le_norm (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))))).1
                    have hnorm : ‖g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))‖ ≤ 1 := by
                      calc _ = ‖g p‖ * ‖Complex.exp (↑(-((t + τ) * Real.log (p : ℝ))) * Complex.I)‖ := by
                            rw [norm_mul]; congr 2; push_cast; ring
                        _ = ‖g p‖ := by rw [Complex.norm_exp_ofReal_mul_I, mul_one]
                        _ ≤ 1 := hgb p
                    linarith
                  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg p)
          have hsum_diff : (∑ p ∈ (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime,
                (1 - (g p * Complex.exp (-Complex.I * (t + τ) * Real.log (p : ℝ))).re) / (p : ℝ)) -
              (∑ p ∈ (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime,
                (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)) ≤
              ∑ p ∈ (Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
            rw [← Finset.sum_sub_distrib]
            calc _ ≤ ∑ p ∈ (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime,
                      (if p ∈ Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊ then (1 : ℝ) / (p : ℝ) else 0) :=
                    Finset.sum_le_sum hdiff_pt
              _ = ∑ p ∈ ((Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime).filter (fun p => p ∈ Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊),
                    (1 : ℝ) / (p : ℝ) := (Finset.sum_filter _ _).symm
              _ ≤ ∑ p ∈ (Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
                    simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.2, hp.1.2⟩
          have hsub_N : ∑ p ∈ (Finset.Icc 1 (min N ⌊X⌋₊)).filter Nat.Prime,
                (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) ≤
              ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
                (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hterm_h_nn p)
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
            exact ⟨⟨hp.1.1, hp.1.2.trans (min_le_left _ _)⟩, hp.2⟩
          have htail2 : ∑ p ∈ (Finset.Ioc N ⌊X⌋₊).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ≤ 20 := by
            have h2eq : ∑ p ∈ (Finset.Ioc N ⌊X⌋₊).filter Nat.Prime, (2 : ℝ) / (p : ℝ) =
                2 * ∑ p ∈ (Finset.Ioc N ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
            rw [h2eq]; linarith [hmert_tail N hNA]
          have hM_le' : M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
              (1 - (g p * Complex.exp (-Complex.I * ((t : ℂ) + (τ : ℂ)) * Real.log (p : ℝ))).re) / (p : ℝ) := by
            simpa only [Complex.ofReal_add] using hM_le
          have hgoal : M - (Real.log (Real.log QU / Real.log PU) + 1000) ≤
              ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
                (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) := by
            linarith [hM_le', hX_split, hsum_diff, hsub_N, htail2, hmert_PQ]
          simpa only [Δ] using hgoal
      have hres := hHal (N : ℝ) T M' hN_x0 hT_ge1 hT_le_logN (le_max_left _ _) h hh1 hhcop hhb hdist_h
      rwa [Nat.floor_natCast] at hres
    -- Apply Abel summation on `[A, B]`
    have hcongr_h : ∑ m ∈ Finset.Icc A B, ((α : ℂ) ^ om m * g m * (m : ℂ) ^ (-Complex.I * t)) / (m : ℂ) =
        ∑ m ∈ Finset.Icc A B, h m / (m : ℂ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
      simp [h, hm0]
    rw [hcongr_h, abel_sum_div h hA_ge2 hAB]
    set Bval := C₁ * (Real.exp (-M') * (M' + 1) + 1 / T)
    have hBval_nn : 0 ≤ Bval := by positivity
    have hterm1 : ‖(∑ n ∈ Finset.Icc 1 B, h n) / (B : ℂ)‖ ≤ Bval := by
      rw [norm_div, Complex.norm_natCast]
      have hB0 : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
      rw [div_le_iff₀ hB0]
      have := hS_bd B (by omega) le_rfl
      linarith [show C₁ * (B : ℝ) * (Real.exp (-M') * (M' + 1) + 1 / T) = Bval * (B : ℝ) by simp only [Bval]; ring]
    have hterm2 : ‖(∑ n ∈ Finset.Icc 1 (A - 1), h n) / (A : ℂ)‖ ≤ Bval := by
      rw [norm_div, Complex.norm_natCast]
      have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
      rw [div_le_iff₀ hA0]
      have h1 := hS_bd (A - 1) le_rfl (by omega)
      have hleA : ((A - 1 : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.sub_le A 1
      calc ‖∑ n ∈ Finset.Icc 1 (A - 1), h n‖
          ≤ Bval * ((A - 1 : ℕ) : ℝ) := by linarith [show C₁ * ((A - 1 : ℕ) : ℝ) * (Real.exp (-M') * (M' + 1) + 1 / T) = Bval * ((A - 1 : ℕ) : ℝ) by simp only [Bval]; ring]
        _ ≤ Bval * (A : ℝ) := mul_le_mul_of_nonneg_left hleA hBval_nn
    have hterm3 : ‖∑ m ∈ Finset.Icc A (B - 1),
          (∑ n ∈ Finset.Icc 1 m, h n) * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ ≤ 2 * Bval := by
      calc _ ≤ ∑ m ∈ Finset.Icc A (B - 1),
                ‖(∑ n ∈ Finset.Icc 1 m, h n) * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.Icc A (B - 1), (Bval / (m : ℝ)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hmA : A ≤ m := (Finset.mem_Icc.1 hm).1
              have hmB : m ≤ B - 1 := (Finset.mem_Icc.1 hm).2
              have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
              have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
              have hm1C : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
              have hdiff : (1 : ℂ) / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ) = 1 / ((m : ℂ) * ((m + 1 : ℕ) : ℂ)) := by
                field_simp [hmC, hm1C]; push_cast; ring
              rw [norm_mul, hdiff, norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
              have hSm := hS_bd m (by omega) (by omega)
              have hSm' : ‖∑ n ∈ Finset.Icc 1 m, h n‖ ≤ Bval * (m : ℝ) := by
                linarith [show C₁ * (m : ℝ) * (Real.exp (-M') * (M' + 1) + 1 / T) = Bval * (m : ℝ) by simp only [Bval]; ring]
              calc ‖∑ n ∈ Finset.Icc 1 m, h n‖ * (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)))
                  ≤ (Bval * (m : ℝ)) * (1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_right hSm' (by positivity)
                _ = Bval / ((m + 1 : ℕ) : ℝ) := by field_simp [hm0.ne']
                _ ≤ Bval / (m : ℝ) := div_le_div_of_nonneg_left hBval_nn hm0 (by exact_mod_cast Nat.le_succ m)
        _ ≤ ∑ _m ∈ Finset.Icc A (B - 1), (Bval / (A : ℝ)) := Finset.sum_le_sum fun m hm =>
              div_le_div_of_nonneg_left hBval_nn (by exact_mod_cast (by omega : 0 < A))
                (by exact_mod_cast (Finset.mem_Icc.1 hm).1)
        _ = ((Finset.Icc A (B - 1)).card : ℝ) * (Bval / (A : ℝ)) := by simp
        _ ≤ (2 * (A : ℝ)) * (Bval / (A : ℝ)) := by
              have hcard : ((Finset.Icc A (B - 1)).card : ℝ) ≤ 2 * (A : ℝ) := by
                have h1 : (Finset.Icc A (B - 1)).card ≤ B := by rw [Nat.card_Icc]; omega
                have h2 : (B : ℝ) ≤ 2 * Z := Nat.floor_le (by positivity)
                have h3 : Z ≤ (A : ℝ) := Nat.le_ceil Z
                calc ((Finset.Icc A (B - 1)).card : ℝ)
                    ≤ (B : ℝ) := by exact_mod_cast h1
                  _ ≤ 2 * (A : ℝ) := by linarith
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * Bval := by
              have hA0 : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
              field_simp [hA0]
    have htri : ‖(∑ n ∈ Finset.Icc 1 B, h n) / (B : ℂ) - (∑ n ∈ Finset.Icc 1 (A - 1), h n) / (A : ℂ) +
          ∑ m ∈ Finset.Icc A (B - 1), (∑ n ∈ Finset.Icc 1 m, h n) * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ ≤
        4 * Bval := by
      have h1 := norm_add_le ((∑ n ∈ Finset.Icc 1 B, h n) / (B : ℂ) - (∑ n ∈ Finset.Icc 1 (A - 1), h n) / (A : ℂ))
        (∑ m ∈ Finset.Icc A (B - 1), (∑ n ∈ Finset.Icc 1 m, h n) * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ)))
      have h2 := norm_sub_le ((∑ n ∈ Finset.Icc 1 B, h n) / (B : ℂ)) ((∑ n ∈ Finset.Icc 1 (A - 1), h n) / (A : ℂ))
      linarith
    -- Relate `4 * Bval` to the target bound
    have hexp_Δ : Real.exp Δ = Real.exp 1000 * (Real.log QU / Real.log PU) := by
      simp only [Δ, Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one hlog_rat_ge1)]; ring
    have hshift := exp_shift_bound hM hΔ_nn
    rw [hexp_Δ] at hshift
    have h1T : 1 / T = 2 * (1 / Real.log X ^ (1 / 16 : ℝ)) := by
      simp only [T]; field_simp [(Real.rpow_pos_of_pos hlX_pos _).ne']
    have hBval_le : 4 * Bval ≤ 100 * C₁ * Real.exp 1000 * (Real.log QU / Real.log PU) *
        (Real.exp (-M) * (M + 1) + 1 / Real.log X ^ (1 / 16 : ℝ)) := by
      simp only [Bval]
      have h1 : Real.exp (-M') * (M' + 1) + 1 / T ≤
          2 * Real.exp 1000 * (Real.log QU / Real.log PU) *
            (Real.exp (-M) * (M + 1) + 1 / Real.log X ^ (1 / 16 : ℝ)) := by
        have he1000 : (1 : ℝ) ≤ Real.exp 1000 := Real.one_le_exp (by norm_num)
        have hpos1 : 0 ≤ Real.exp (-M) * (M + 1) := by positivity
        have hpos2 : 0 ≤ 1 / Real.log X ^ (1 / 16 : ℝ) := by positivity
        have h1T_le : 1 / T ≤ 2 * Real.exp 1000 * (Real.log QU / Real.log PU) * (1 / Real.log X ^ (1 / 16 : ℝ)) := by
          rw [h1T]
          have : 1 ≤ Real.exp 1000 * (Real.log QU / Real.log PU) := by nlinarith
          nlinarith
        have hpos_rat : 0 ≤ Real.exp 1000 * (Real.log QU / Real.log PU) := by positivity
        have hshift2 : Real.exp (-M') * (M' + 1) ≤
            2 * Real.exp 1000 * (Real.log QU / Real.log PU) * (Real.exp (-M) * (M + 1)) := by nlinarith
        linarith
      nlinarith
    exact htri.trans hBval_le
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), mul_one] at hb
  exact hb

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
