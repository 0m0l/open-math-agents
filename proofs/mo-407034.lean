import OMAStatements.S_mo_407034
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Shortening of @CydeWeys' counterexample (#108899).
Use the actual power function on (1,∞) and bound the translates together
on a single interval. The coefficient sequence is still supported on ℕ+. -/

namespace OMA.Proof_mo_407034

open OMA.S_mo_407034 MeasureTheory Filter

private noncomputable def aSeq (n : ℤ) : ℝ := ((n.toNat : ℝ) ^ (2 / 3 : ℝ))⁻¹

private noncomputable def fFun : ℝ → ℝ :=
  (Set.Ioi 1).indicator (fun x : ℝ => (x ^ (2 / 3 : ℝ))⁻¹)

private lemma summable_aSeq_sq : Summable (fun n : ℤ => (aSeq n) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · have hs : Summable (fun k : ℕ => ((k : ℝ) ^ (4 / 3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    refine hs.congr fun k => ?_
    simp only [aSeq, Int.toNat_natCast, inv_pow]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
    norm_num
  · simp [aSeq, Int.toNat_of_nonpos, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]

private lemma memLp_fFun : MemLp fFun 2 (volume : Measure ℝ) := by
  have hm : Measurable fFun :=
    Measurable.indicator (by fun_prop) measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have h : IntegrableOn (fun x : ℝ => x ^ (-(4/3) : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr h).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : 1 < x
  · have hx0 : 0 ≤ x := by linarith
    simp only [fFun, Set.indicator_of_mem (Set.mem_Ioi.mpr hx), Real.rpow_neg hx0, inv_pow]
    rw [← Real.rpow_mul_natCast hx0]
    norm_num
  · simp [fFun, Set.indicator, hx]

private lemma cube_bound {x m : ℝ} (hx : 0 < x) (hm : 0 ≤ m) (h : x ≤ m ^ 3) :
    (m ^ 2)⁻¹ ≤ (x ^ (2/3:ℝ))⁻¹ := by
  apply inv_anti₀ (by positivity)
  refine (Real.rpow_le_rpow hx.le h (by norm_num : (0:ℝ) ≤ 2/3)).trans_eq ?_
  rw [← Real.rpow_natCast m 3, ← Real.rpow_mul hm]
  norm_num [Real.rpow_ofNat]

private lemma disproof_proof : ¬ (type_of% @OMA.S_mo_407034.main) := by
  intro hmain
  let f : Lp ℝ 2 (volume : Measure ℝ) := memLp_fFun.toLp fFun
  obtain ⟨g, hg⟩ := hmain f aSeq summable_aSeq_sq
  have hbound : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n • translateLp n f‖ ≤ ‖g‖ + 1 := by
    have ht := Metric.tendsto_atTop.mp hg.norm 1 zero_lt_one
    obtain ⟨N₀, hN₀⟩ := ht
    refine ⟨N₀, fun N hN => ?_⟩
    have hd := hN₀ N hN
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  obtain ⟨N₀, hN₀⟩ := hbound
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max (N₀ : ℝ) 1) (16 * (‖g‖ + 1) ^ 2))
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    exact_mod_cast this.le
  have hMN₀ : N₀ ≤ M := by
    have : (N₀ : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    exact_mod_cast this.le
  have hMg : 16 * (‖g‖ + 1) ^ 2 < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
  let N : ℕ := M ^ 3
  have hN_ge : N₀ ≤ N := le_trans hMN₀ (Nat.le_self_pow (by decide : 3 ≠ 0) M)
  have hnorm_le := hN₀ N hN_ge
  let SN : Lp ℝ 2 (volume : Measure ℝ) :=
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n • translateLp n f
  let F_N : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), aSeq n * fFun (x - (n : ℝ))
  have hf_ae : (f : ℝ → ℝ) =ᵐ[volume] fFun := memLp_fFun.coeFn_toLp
  have htrans_ae : ∀ n : ℤ,
      (translateLp n f : ℝ → ℝ) =ᵐ[volume] fun x : ℝ => fFun (x - (n : ℝ)) := by
    intro n
    have h1 := ((Lp.memLp f).comp_measurePreserving
      (measurePreserving_sub_right volume (n : ℝ))).coeFn_toLp
    have h2 : (fun x : ℝ => (f : ℝ → ℝ) (x - (n : ℝ))) =ᵐ[volume]
        fun x : ℝ => fFun (x - (n : ℝ)) :=
      (measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving.ae_eq_comp hf_ae
    exact h1.trans h2
  have hSN_ae : (SN : ℝ → ℝ) =ᵐ[volume] F_N := by
    have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun n => aSeq n • translateLp n f)
    have hterm_ae : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (↑(aSeq n • translateLp n f) : ℝ → ℝ) =ᵐ[volume]
          fun x => aSeq n * fFun (x - (n : ℝ)) := by
      intro n _
      filter_upwards [Lp.coeFn_smul (aSeq n) (translateLp n f), htrans_ae n] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    have hfin_ae : ∀ᵐ x ∂volume, ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (↑(aSeq n • translateLp n f) : ℝ → ℝ) x = aSeq n * fFun (x - (n : ℝ)) :=
      (ae_ball_iff (Finset.finite_toSet _).countable).mpr hterm_ae
    filter_upwards [hsum_ae, hfin_ae] with x hxs hxt
    rw [hxs, Finset.sum_congr rfl hxt]
  -- For x in (2N,3N], every shift by 1,...,N lies between N and 3N.
  let A := Set.Ioc (2 * (N:ℝ)) (3 * (N:ℝ))
  have hA_meas : MeasurableSet A := measurableSet_Ioc
  have hvolA : volume A = (N : ENNReal) := by
    rw [Real.volume_Ioc, show 3 * (N:ℝ) - 2 * N = N by ring, ENNReal.ofReal_natCast]
  have nonneg (n : ℤ) (x : ℝ) : 0 ≤ aSeq n * fFun x := by
    apply mul_nonneg (by unfold aSeq; positivity)
    apply Set.indicator_nonneg
    intro y hy
    have : 0 < y := zero_lt_one.trans (Set.mem_Ioi.mp hy)
    positivity
  have hF_lb (x : ℝ) (hx : x ∈ A) : 1 / (4 * (M:ℝ)) ≤ F_N x := by
    have hn : (1:ℝ) ≤ N := by unfold N; exact_mod_cast one_le_pow₀ hM1
    calc
      _ = ∑ _n ∈ Finset.Icc 1 (N:ℤ), ((M:ℝ)^2)⁻¹ * ((2 * (M:ℝ))^2)⁻¹ := by
        rw [Finset.sum_const, Int.card_Icc, show (N:ℤ) + 1 - 1 = N by omega, Int.toNat_natCast, nsmul_eq_mul]
        unfold N
        push_cast
        have : (0:ℝ) < M := by positivity
        field_simp
        ring
      _ ≤ ∑ n ∈ Finset.Icc 1 (N:ℤ), aSeq n * fFun (x - n) := by
        apply Finset.sum_le_sum
        intro n h
        obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hl
        have hn2 : (n:ℝ) ≤ N := by exact_mod_cast hu
        have hx1 : 1 < x - n := by linarith [hx.1]
        have hx2 : x - n ≤ (2 * (M:ℝ)) ^ 3 := by
          rw [mul_pow, ← Nat.cast_pow]
          change x - n ≤ 2 ^ 3 * (N:ℝ)
          linarith [hx.2]
        rw [fFun, Set.indicator_of_mem (Set.mem_Ioi.mpr hx1), aSeq, show (n.toNat : ℝ) = n by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ n by omega)]
        apply mul_le_mul _ (cube_bound (by linarith) (by positivity) hx2) (by positivity)
          (by have : 0 < (n:ℝ) := by linarith
              positivity)
        apply cube_bound (by linarith) (by positivity)
        simpa [N] using hn2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc (by omega) le_rfl) (fun n _ _ => nonneg n _)
  have hind_le : ∀ x : ℝ,
      ‖A.indicator (fun _ => (1 : ℝ) / (4 * (M : ℝ))) x‖ ≤ F_N x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
      exact hF_lb x hx
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact Finset.sum_nonneg fun n _ => nonneg n _
  have hel_le : eLpNorm (A.indicator (fun _ => (1 : ℝ) / (4 * (M : ℝ)))) 2 volume ≤
      eLpNorm F_N 2 volume :=
    eLpNorm_mono_real hind_le
  rw [eLpNorm_indicator_const hA_meas (by norm_num) (by norm_num), hvolA] at hel_le
  have hnorm_eq : (eLpNorm F_N 2 volume).toReal = ‖SN‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hSN_ae]
  have hel_fin : eLpNorm F_N 2 volume ≠ ⊤ := by
    rw [← eLpNorm_congr_ae hSN_ae]
    exact (Lp.memLp SN).eLpNorm_ne_top
  have hleft_eq : (‖(1 : ℝ) / (4 * (M : ℝ))‖ₑ * (N : ENNReal) ^ (1 / (2 : ENNReal).toReal)).toReal =
      (1 / (4 * (M : ℝ))) * Real.sqrt (N : ℝ) := by
    rw [ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    congr 1
    simp only [ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
      Real.sqrt_eq_rpow]
  have hreal_le : (1 / (4 * (M : ℝ))) * Real.sqrt (N : ℝ) ≤ ‖SN‖ := by
    rw [← hleft_eq, ← hnorm_eq]
    exact ENNReal.toReal_mono hel_fin hel_le
  have hsq_le : ((1 / (4 * (M : ℝ))) * Real.sqrt (N : ℝ)) ^ 2 ≤ ‖SN‖ ^ 2 :=
    sq_le_sq' (by linarith [show 0 ≤ (1 / (4 * (M : ℝ))) * Real.sqrt (N : ℝ) by positivity, norm_nonneg SN]) hreal_le
  have hsq_eq : ((1 / (4 * (M : ℝ))) * Real.sqrt (N : ℝ)) ^ 2 = (M : ℝ) / 16 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    dsimp [N]
    push_cast
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  have hnorm_sq : ‖SN‖ ^ 2 ≤ (‖g‖ + 1) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg SN, norm_nonneg g]) hnorm_le
  linarith

end OMA.Proof_mo_407034

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407034.main) :=
  OMA.Proof_mo_407034.disproof_proof
