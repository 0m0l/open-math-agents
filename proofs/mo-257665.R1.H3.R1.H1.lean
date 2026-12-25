import OMAReductions.R_mo_257665_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_257665
open scoped unitInterval Topology

namespace OMA.P_mo_257665_R1_H3_R1_H1

abbrev Cube4 : Type := Fin 4 → unitInterval

noncomputable def baseVec : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => if k = 0 then (1 : ℝ) else 0)

lemma norm_baseVec : ‖baseVec‖ = 1 := by
  have hsq : ‖baseVec‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    dsimp [baseVec]
    norm_num
  have hnn : 0 ≤ ‖baseVec‖ := norm_nonneg _
  nlinarith

noncomputable def xBase : Sphere 3 :=
  ⟨baseVec, mem_sphere_zero_iff_norm.mpr norm_baseVec⟩

def yVal (u : Cube4) (i : Fin 4) : ℝ :=
  2 * (u i : ℝ) - 1

def r2Val (u : Cube4) : ℝ :=
  yVal u 0 ^ 2 + yVal u 1 ^ 2 + yVal u 2 ^ 2 + yVal u 3 ^ 2

def sVal (u : Cube4) : ℝ :=
  max 0 (1 - r2Val u)

def pVec (u : Cube4) (k : Fin 4) : ℝ :=
  match k with
  | 0 => r2Val u - sVal u
  | 1 => 2 * sVal u * (yVal u 0 ^ 2 + yVal u 1 ^ 2 - yVal u 2 ^ 2 - yVal u 3 ^ 2)
  | 2 => 4 * sVal u * (yVal u 0 * yVal u 2 + yVal u 1 * yVal u 3)
  | 3 => 4 * sVal u * (yVal u 1 * yVal u 2 - yVal u 0 * yVal u 3)

noncomputable def pLp (u : Cube4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (pVec u)

lemma continuous_yVal (i : Fin 4) : Continuous fun u : Cube4 => yVal u i :=
  (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const

lemma continuous_r2Val : Continuous r2Val :=
  ((((continuous_yVal 0).pow 2).add ((continuous_yVal 1).pow 2)).add
    ((continuous_yVal 2).pow 2)).add ((continuous_yVal 3).pow 2)

lemma continuous_sVal : Continuous sVal :=
  continuous_const.max (continuous_const.sub continuous_r2Val)

lemma continuous_pLp : Continuous pLp := by
  have cp : Continuous pVec := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact continuous_r2Val.sub continuous_sVal
    · exact (continuous_const.mul continuous_sVal).mul
        (((((continuous_yVal 0).pow 2).add ((continuous_yVal 1).pow 2)).sub
          ((continuous_yVal 2).pow 2)).sub ((continuous_yVal 3).pow 2))
    · exact (continuous_const.mul continuous_sVal).mul
        (((continuous_yVal 0).mul (continuous_yVal 2)).add
          ((continuous_yVal 1).mul (continuous_yVal 3)))
    · exact (continuous_const.mul continuous_sVal).mul
        (((continuous_yVal 1).mul (continuous_yVal 2)).sub
          ((continuous_yVal 0).mul (continuous_yVal 3)))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp cp

lemma norm_pLp_sq (u : Cube4) :
    ‖pLp u‖ ^ 2 = (r2Val u - sVal u) ^ 2 + 4 * sVal u ^ 2 * r2Val u ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  simp only [pLp, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  dsimp [pVec, r2Val]
  ring

lemma norm_pLp_pos (u : Cube4) : 0 < ‖pLp u‖ := by
  have hr_nn : 0 ≤ r2Val u := by
    dsimp [r2Val]
    nlinarith [sq_nonneg (yVal u 0), sq_nonneg (yVal u 1),
      sq_nonneg (yVal u 2), sq_nonneg (yVal u 3)]
  have hsq_pos : 0 < ‖pLp u‖ ^ 2 := by
    rw [norm_pLp_sq]
    by_cases h1 : 1 ≤ r2Val u
    · have hs : sVal u = 0 := max_eq_left (by linarith)
      rw [hs]
      nlinarith
    · push_neg at h1
      have hs : sVal u = 1 - r2Val u := max_eq_right (by linarith)
      rw [hs]
      by_cases hlow : r2Val u ≤ 1 / 4
      · nlinarith [sq_nonneg ((1 - r2Val u) * r2Val u)]
      · by_cases hhigh : 3 / 4 ≤ r2Val u
        · nlinarith [sq_nonneg ((1 - r2Val u) * r2Val u)]
        · push_neg at hlow hhigh
          have hprod : 1 / 16 < (1 - r2Val u) * r2Val u := by nlinarith
          nlinarith [sq_nonneg (r2Val u - (1 - r2Val u))]
  have hnn : 0 ≤ ‖pLp u‖ := norm_nonneg _
  nlinarith

lemma loopVec_mem (u : Cube4) : (‖pLp u‖)⁻¹ • pLp u ∈ Sphere 3 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_pLp_pos u).ne']

noncomputable def loopMap : C(Cube4, Sphere 3) where
  toFun u := ⟨(‖pLp u‖)⁻¹ • pLp u, loopVec_mem u⟩
  continuous_toFun :=
    ((((continuous_norm.comp continuous_pLp).inv₀ fun u => (norm_pLp_pos u).ne').smul
      continuous_pLp)).subtype_mk loopVec_mem

lemma loopMap_boundary (u : Cube4) (hu : u ∈ Cube.boundary (Fin 4)) : loopMap u = xBase := by
  obtain ⟨i, hi⟩ := hu
  have hyi_sq : yVal u i ^ 2 = 1 := by
    rcases hi with h0 | h1
    · dsimp [yVal]; rw [h0]; norm_num
    · dsimp [yVal]; rw [h1]; norm_num
  have hr1 : 1 ≤ r2Val u := by
    have hsum : r2Val u = ∑ k : Fin 4, yVal u k ^ 2 := by
      rw [Fin.sum_univ_four]; rfl
    rw [hsum, ← hyi_sq]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (yVal u k)) (Finset.mem_univ i)
  have hs0 : sVal u = 0 := max_eq_left (by linarith)
  have hp_eq : pLp u = r2Val u • baseVec := by
    ext k
    fin_cases k <;> simp [pLp, pVec, baseVec, hs0]
  have hnorm_eq : ‖pLp u‖ = r2Val u := by
    rw [hp_eq, norm_smul, norm_baseVec, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  apply Subtype.ext
  change (‖pLp u‖)⁻¹ • pLp u = baseVec
  rw [hnorm_eq, hp_eq, inv_smul_smul₀ (by linarith)]

noncomputable def sigmaEtaLoop : GenLoop (Fin 4) (Sphere 3) xBase :=
  ⟨loopMap, loopMap_boundary⟩

end OMA.P_mo_257665_R1_H3_R1_H1

open OMA.P_mo_257665_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_257665_R1_H3_R1.H1 := by
  refine ⟨xBase, sigmaEtaLoop, fun _ => rfl, ?_⟩
  intro N hN v hv j b u hmax hb y r2 s q
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℕ) < N := by omega
    exact Nat.cast_pos.mpr this
  have hNR_ne : (N : ℝ) ≠ 0 := hNR_pos.ne'
  have hy_eq : ∀ i : Fin 4, yVal u i = (y i : ℝ) / (N : ℝ) := by
    intro i
    dsimp [yVal, u, y]
    push_cast
    field_simp [hNR_ne]
  have hr2_eq : r2Val u = (r2 : ℝ) / (N : ℝ) ^ 2 := by
    dsimp [r2Val, r2]
    rw [hy_eq 0, hy_eq 1, hy_eq 2, hy_eq 3]
    push_cast
    field_simp [hNR_ne]
  have hs_eq : sVal u = (s : ℝ) / (N : ℝ) ^ 2 := by
    dsimp [sVal, s]
    rw [hr2_eq]
    have hsub : 1 - (r2 : ℝ) / (N : ℝ) ^ 2 = (((N : ℤ) ^ 2 - r2 : ℤ) : ℝ) / (N : ℝ) ^ 2 := by
      push_cast
      field_simp [hNR_ne]
    rw [hsub, Int.cast_max, Int.cast_zero]
    have hinv_nn : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
    simp only [div_eq_mul_inv]
    rcases le_total (0 : ℝ) (((N : ℤ) ^ 2 - r2 : ℤ) : ℝ) with hle | hle
    · rw [max_eq_right hle, max_eq_right (mul_nonneg hle hinv_nn)]
    · rw [max_eq_left hle, max_eq_left (mul_nonpos_of_nonpos_of_nonneg hle hinv_nn), zero_mul]
  have hpVec_eq : ∀ k : Fin 4, pVec u k = (q k : ℝ) / (N : ℝ) ^ 4 := by
    intro k
    fin_cases k
    · dsimp [pVec, q]; rw [hr2_eq, hs_eq]; push_cast; field_simp [hNR_ne]
    · dsimp [pVec, q]; rw [hs_eq, hy_eq 0, hy_eq 1, hy_eq 2, hy_eq 3]; push_cast; field_simp [hNR_ne]
    · dsimp [pVec, q]; rw [hs_eq, hy_eq 0, hy_eq 1, hy_eq 2, hy_eq 3]; push_cast; field_simp [hNR_ne]
    · dsimp [pVec, q]; rw [hs_eq, hy_eq 0, hy_eq 1, hy_eq 2, hy_eq 3]; push_cast; field_simp [hNR_ne]
  let c : ℝ := (‖pLp u‖)⁻¹ / (N : ℝ) ^ 4
  have hc_pos : 0 < c := by
    dsimp [c]
    have hnp : 0 < ‖pLp u‖ := norm_pLp_pos u
    positivity
  have hval_eq : ∀ k : Fin 4, ((sigmaEtaLoop.val u).val k) = c * (q k : ℝ) := by
    intro k
    change (‖pLp u‖)⁻¹ * pVec u k = c * (q k : ℝ)
    rw [hpVec_eq k]
    dsimp [c]
    ring
  have hq_le : ∀ k : Fin 4, |q k| ≤ |q j| := by
    intro k
    have hk : |((sigmaEtaLoop.val u).val k)| ≤ |((sigmaEtaLoop.val u).val j)| := hmax k
    rw [hval_eq k, hval_eq j, abs_mul, abs_mul, abs_of_pos hc_pos] at hk
    have hreal : |(q k : ℝ)| ≤ |(q j : ℝ)| := le_of_mul_le_mul_left hk hc_pos
    exact_mod_cast hreal
  have hqj_ne : q j ≠ 0 := by
    intro h0
    have hall : ∀ k : Fin 4, pVec u k = 0 := by
      intro k
      have hk0 : |q k| ≤ 0 := by simpa [h0] using hq_le k
      have hqk : q k = 0 := abs_nonpos_iff.mp hk0
      rw [hpVec_eq k, hqk]
      simp
    have hplp0 : pLp u = 0 := by
      ext k
      exact hall k
    have hpos : 0 < ‖pLp u‖ := norm_pLp_pos u
    rw [hplp0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hq_le, ?_⟩
  cases b
  · dsimp
    have hnotlt : ¬ (((sigmaEtaLoop.val u).val j) < 0) := by
      simpa using hb.symm
    rw [hval_eq j] at hnotlt
    have hnn : (0 : ℝ) ≤ (q j : ℝ) := by
      by_contra hneg
      push_neg at hneg
      exact hnotlt (mul_neg_of_pos_of_neg hc_pos hneg)
    have hznn : (0 : ℤ) ≤ q j := by exact_mod_cast hnn
    omega
  · dsimp
    have hlt : ((sigmaEtaLoop.val u).val j) < 0 := by
      simpa using hb.symm
    rw [hval_eq j] at hlt
    have hneg : (q j : ℝ) < 0 := by
      by_contra hnn
      push_neg at hnn
      exact not_le_of_gt hlt (mul_nonneg hc_pos.le hnn)
    exact_mod_cast hneg
