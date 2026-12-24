import OMAStatements.S_mo_509459
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_509459

namespace OMA.P_mo_509459

section Helpers

lemma two_rpow_pos (a : ℝ) : (0 : ℝ) < (2 : ℝ) ^ a :=
  Real.rpow_pos_of_pos (by norm_num) a

lemma two_rpow_nonneg (a : ℝ) : (0 : ℝ) ≤ (2 : ℝ) ^ a :=
  (two_rpow_pos a).le

lemma weightedSeqNorm_eq_iSup (s : ℝ) (x : ℤ → ℂ) :
    weightedSeqNorm 0 s x = ⨆ j : ℤ, ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) := by
  simp [weightedSeqNorm]

lemma weightedSeqNorm_eq_tsum {r : ℝ} (hr : r ≠ 0) (s : ℝ) (x : ℤ → ℂ) :
    weightedSeqNorm r s x =
      (∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r))) ^ r := by
  simp [weightedSeqNorm, hr]

lemma weightedSeqNorm_zero (r s : ℝ) (hr : 0 ≤ r) :
    weightedSeqNorm r s (fun _ => 0) = 0 := by
  by_cases h : r = 0
  · subst h
    simp [weightedSeqNorm]
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    have hinv : 1 / r ≠ 0 := div_ne_zero one_ne_zero h
    simp [weightedSeqNorm, h, Real.zero_rpow hinv, ENNReal.zero_rpow_of_pos hpos]

lemma ofReal_mul_two_rpow_le_weightedSeqNorm {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (x : ℤ → ℂ) (j : ℤ) :
    ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ≤ weightedSeqNorm r s x := by
  by_cases h : r = 0
  · subst h
    rw [weightedSeqNorm_eq_iSup]
    exact le_iSup (fun k : ℤ => ENNReal.ofReal (‖x k‖ * (2 : ℝ) ^ ((k : ℝ) * s))) j
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    rw [weightedSeqNorm_eq_tsum h]
    have hnn : 0 ≤ ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) :=
      mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)
    calc ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s))
        = (ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r)) ^ r := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel h, ENNReal.rpow_one]
      _ = (ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r))) ^ r := by
          rw [ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
      _ ≤ (∑' k : ℤ, ENNReal.ofReal ((‖x k‖ * (2 : ℝ) ^ ((k : ℝ) * s)) ^ (1 / r))) ^ r := by
          exact ENNReal.rpow_le_rpow
            (ENNReal.le_tsum j) hpos.le

lemma eq_zero_of_weightedSeqNorm_eq_zero {r : ℝ} (hr : 0 ≤ r) (s : ℝ) {x : ℤ → ℂ}
    (hx : weightedSeqNorm r s x = 0) (j : ℤ) : x j = 0 := by
  have hle := ofReal_mul_two_rpow_le_weightedSeqNorm hr s x j
  rw [hx, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  have hpos := two_rpow_pos ((j : ℝ) * s)
  have hn : ‖x j‖ ≤ 0 := nonpos_of_mul_nonpos_left hle hpos
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

lemma weightedSeqNorm_le_of_finset {r : ℝ} (hr : 0 < r) (s : ℝ) (x : ℤ → ℂ) {M : ENNReal}
    (hF : ∀ F : Finset ℤ,
      (∑ j ∈ F, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r))) ^ r ≤ M) :
    weightedSeqNorm r s x ≤ M := by
  rw [weightedSeqNorm_eq_tsum hr.ne']
  rw [ENNReal.tsum_eq_iSup_sum]
  have : (⨆ F : Finset ℤ, ∑ j ∈ F, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r)))
      ≤ M ^ (1 / r) := by
    refine iSup_le fun F => ?_
    have h1 := ENNReal.rpow_le_rpow (hF F) (by positivity : (0 : ℝ) ≤ 1 / r)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one] at h1
  have h2 := ENNReal.rpow_le_rpow this hr.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one] at h2

lemma weightedSeqNorm_mono_r {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (s : ℝ) (x : ℤ → ℂ) :
    weightedSeqNorm r₁ s x ≤ weightedSeqNorm r₂ s x := by
  by_cases h1 : r₁ = 0
  · subst h1
    rw [weightedSeqNorm_eq_iSup]
    exact iSup_le fun j => ofReal_mul_two_rpow_le_weightedSeqNorm h12 s x j
  have h1pos : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm h1)
  have h2pos : 0 < r₂ := lt_of_lt_of_le h1pos h12
  set S := weightedSeqNorm r₂ s x
  by_cases hStop : S = ⊤
  · simp [hStop]
  by_cases hS0 : S = 0
  · have hxz : ∀ j, x j = 0 := eq_zero_of_weightedSeqNorm_eq_zero h2pos.le s hS0
    have : x = fun _ => 0 := funext hxz
    rw [this, weightedSeqNorm_zero r₁ s hr₁]
    exact zero_le
  have hSr_pos : 0 < S.toReal := ENNReal.toReal_pos hS0 hStop
  have hS_eq : ENNReal.ofReal S.toReal = S := ENNReal.ofReal_toReal hStop
  have hsum_le : ∑' j : ℤ,
      ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) / S.toReal) ^ (1 / r₁)) ≤ 1 := by
    have hterm_le : ∀ j : ℤ,
        ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) / S.toReal) ^ (1 / r₁)) ≤
        ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) / S.toReal) ^ (1 / r₂)) := by
      intro j
      refine ENNReal.ofReal_le_ofReal ?_
      set u := ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) / S.toReal
      have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)) hSr_pos.le
      have hu1 : u ≤ 1 := by
        rw [div_le_one hSr_pos]
        have hle := ofReal_mul_two_rpow_le_weightedSeqNorm h2pos.le s x j
        change _ ≤ S at hle
        rw [← hS_eq] at hle
        exact (ENNReal.ofReal_le_ofReal_iff hSr_pos.le).mp hle
      have hexp : 1 / r₂ ≤ 1 / r₁ := one_div_le_one_div_of_le h1pos h12
      exact Real.rpow_le_rpow_of_exponent_ge' hu0 hu1 (by positivity) hexp
    calc ∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) / S.toReal) ^ (1 / r₁))
        ≤ ∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) / S.toReal) ^ (1 / r₂)) :=
          ENNReal.tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (S.toReal ^ (-(1 / r₂))) *
            ∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r₂)) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun j => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [div_eq_mul_inv, Real.mul_rpow (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))
            (inv_nonneg.mpr hSr_pos.le), mul_comm, Real.inv_rpow hSr_pos.le, Real.rpow_neg hSr_pos.le]
      _ = S ^ (-(1 / r₂)) * S ^ (1 / r₂) := by
          have h1s : ENNReal.ofReal (S.toReal ^ (-(1 / r₂))) = S ^ (-(1 / r₂)) := by
            rw [← ENNReal.ofReal_rpow_of_pos hSr_pos, hS_eq]
          have h2s : ∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r₂)) =
              S ^ (1 / r₂) := by
            change _ = (weightedSeqNorm r₂ s x) ^ (1 / r₂)
            rw [weightedSeqNorm_eq_tsum h2pos.ne', ← ENNReal.rpow_mul,
              mul_one_div_cancel h2pos.ne', ENNReal.rpow_one]
          rw [h1s, h2s]
      _ = 1 := by
          rw [← ENNReal.rpow_add _ _ hS0 hStop, neg_add_cancel, ENNReal.rpow_zero]
  have hmul : ∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r₁)) ≤
      S ^ (1 / r₁) := by
    have hfac : ∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r₁)) =
        S ^ (1 / r₁) * ∑' j : ℤ,
          ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) / S.toReal) ^ (1 / r₁)) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      have hSr : S ^ (1 / r₁) = ENNReal.ofReal (S.toReal ^ (1 / r₁)) := by
        rw [← ENNReal.ofReal_rpow_of_pos hSr_pos, hS_eq]
      rw [hSr, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.mul_rpow hSr_pos.le
        (div_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)) hSr_pos.le),
        mul_div_cancel₀ _ hSr_pos.ne']
    rw [hfac]
    calc S ^ (1 / r₁) * ∑' j : ℤ,
            ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) / S.toReal) ^ (1 / r₁))
        ≤ S ^ (1 / r₁) * 1 := mul_le_mul_right hsum_le _
      _ = S ^ (1 / r₁) := mul_one _
  rw [weightedSeqNorm_eq_tsum h1pos.ne']
  calc (∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r₁))) ^ r₁
      ≤ (S ^ (1 / r₁)) ^ r₁ := ENNReal.rpow_le_rpow hmul h1pos.le
    _ = S := by rw [← ENNReal.rpow_mul, one_div_mul_cancel h1pos.ne', ENNReal.rpow_one]

lemma weightedSeqNorm_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ)
    (x y : ℤ → ℂ) (F : Finset ℤ) :
    ∑ j ∈ F, ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) *
      ENNReal.ofReal (‖y j‖ * (2 : ℝ) ^ (-(j : ℝ) * s)) ≤
    weightedSeqNorm r s x * weightedSeqNorm (1 - r) (-s) y := by
  by_cases h0 : r = 0
  · subst h0
    simp only [sub_zero]
    calc ∑ j ∈ F, ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) *
            ENNReal.ofReal (‖y j‖ * (2 : ℝ) ^ (-(j : ℝ) * s))
        ≤ ∑ j ∈ F, weightedSeqNorm 0 s x *
            ENNReal.ofReal (‖y j‖ * (2 : ℝ) ^ (-(j : ℝ) * s)) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_left (ofReal_mul_two_rpow_le_weightedSeqNorm le_rfl s x j) _
      _ = weightedSeqNorm 0 s x *
            ∑ j ∈ F, ENNReal.ofReal (‖y j‖ * (2 : ℝ) ^ (-(j : ℝ) * s)) :=
          (Finset.mul_sum ..).symm
      _ ≤ weightedSeqNorm 0 s x * weightedSeqNorm 1 (-s) y := by
          refine mul_le_mul_right ?_ _
          rw [weightedSeqNorm_eq_tsum one_ne_zero]
          simp only [div_one, Real.rpow_one, ENNReal.rpow_one]
          have : ∑ j ∈ F, ENNReal.ofReal (‖y j‖ * (2 : ℝ) ^ (-(j : ℝ) * s)) =
              ∑ j ∈ F, ENNReal.ofReal (‖y j‖ * (2 : ℝ) ^ ((j : ℝ) * (-s))) := by
            refine Finset.sum_congr rfl fun j _ => by congr 2; ring
          rw [this]
          exact ENNReal.sum_le_tsum F
  by_cases h1 : r = 1
  · subst h1
    simp only [sub_self]
    calc ∑ j ∈ F, ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) *
            ENNReal.ofReal (‖y j‖ * (2 : ℝ) ^ (-(j : ℝ) * s))
        ≤ ∑ j ∈ F, ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) *
            weightedSeqNorm 0 (-s) y := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_right ?_ _
          have h := ofReal_mul_two_rpow_le_weightedSeqNorm le_rfl (-s) y j
          have heq : (j : ℝ) * (-s) = -(j : ℝ) * s := by ring
          rwa [heq] at h
      _ = (∑ j ∈ F, ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s))) *
            weightedSeqNorm 0 (-s) y := (Finset.sum_mul ..).symm
      _ ≤ weightedSeqNorm 1 s x * weightedSeqNorm 0 (-s) y := by
          refine mul_le_mul_left ?_ _
          rw [weightedSeqNorm_eq_tsum one_ne_zero]
          simp only [div_one, Real.rpow_one, ENNReal.rpow_one]
          exact ENNReal.sum_le_tsum F
  have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
  have hqp : 0 < 1 - r := sub_pos.mpr (lt_of_le_of_ne hr1 h1)
  have hpq : (1 / r).HolderConjugate (1 / (1 - r)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · exact one_lt_one_div hrp (lt_of_le_of_ne hr1 h1)
    · field_simp [hrp.ne', hqp.ne']
      ring
  have h := ENNReal.inner_le_Lp_mul_Lq F
    (fun j => ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)))
    (fun j => ENNReal.ofReal (‖y j‖ * (2 : ℝ) ^ (-(j : ℝ) * s))) hpq
  have h1d : 1 / (1 / r) = r := one_div_one_div r
  have h2d : 1 / (1 / (1 - r)) = 1 - r := one_div_one_div (1 - r)
  rw [h1d, h2d] at h
  refine h.trans (mul_le_mul' ?_ ?_)
  · rw [weightedSeqNorm_eq_tsum h0]
    refine ENNReal.rpow_le_rpow ?_ hrp.le
    calc ∑ j ∈ F, ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r)
        = ∑ j ∈ F, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))
            (by positivity)]
      _ ≤ ∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r)) :=
          ENNReal.sum_le_tsum F
  · rw [weightedSeqNorm_eq_tsum hqp.ne']
    refine ENNReal.rpow_le_rpow ?_ hqp.le
    calc ∑ j ∈ F, ENNReal.ofReal (‖y j‖ * (2 : ℝ) ^ (-(j : ℝ) * s)) ^ (1 / (1 - r))
        = ∑ j ∈ F, ENNReal.ofReal ((‖y j‖ * (2 : ℝ) ^ ((j : ℝ) * (-s))) ^ (1 / (1 - r))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have heq : -(j : ℝ) * s = (j : ℝ) * (-s) := by ring
          rw [heq, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))
            (by positivity)]
      _ ≤ ∑' j : ℤ, ENNReal.ofReal ((‖y j‖ * (2 : ℝ) ^ ((j : ℝ) * (-s))) ^ (1 / (1 - r))) :=
          ENNReal.sum_le_tsum F

lemma norm_le_of_vertical_strip_bounded {g : ℂ → ℂ} {C : ℝ}
    (hgd : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1))
    (hgb : ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ B)
    (h0 : ∀ t : ℝ, ‖g (Complex.I * (t : ℂ))‖ ≤ C)
    (h1 : ∀ t : ℝ, ‖g (1 + Complex.I * (t : ℂ))‖ ≤ C)
    {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) : ‖g z‖ ≤ C := by
  obtain ⟨B, hB⟩ := hgb
  refine PhragmenLindelof.vertical_strip (a := 0) (b := 1) hgd ?_ ?_ ?_ hz0 hz1
  · refine ⟨0, by positivity, 0, ?_⟩
    simp only [zero_mul, Real.exp_zero]
    refine Asymptotics.IsBigO.of_bound B ?_
    refine Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun w hw => ?_)
    simpa using hB w hw.1.le hw.2.le
  · intro w hw
    have hw_eq : w = Complex.I * (w.im : ℂ) := by
      apply Complex.ext <;> simp [hw]
    rw [hw_eq]
    exact h0 w.im
  · intro w hw
    have hw_eq : w = 1 + Complex.I * (w.im : ℂ) := by
      apply Complex.ext <;> simp [hw]
    rw [hw_eq]
    exact h1 w.im

lemma diffContOnCl_mul {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : DiffContOnCl ℂ f U) (hg : DiffContOnCl ℂ g U) :
    DiffContOnCl ℂ (fun z => f z * g z) U :=
  ⟨hf.differentiableOn.mul hg.differentiableOn, hf.continuousOn.mul hg.continuousOn⟩

lemma diffContOnCl_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i ∈ s, DiffContOnCl ℂ (f i) U) :
    DiffContOnCl ℂ (fun z => ∑ i ∈ s, f i z) U := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (differentiable_const (0 : ℂ)).diffContOnCl (s := U)
  | insert a t ha ih =>
    have hsum : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma norm_exp_real_mul_log (a : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖Complex.exp ((a : ℂ) * (Real.log u : ℂ))‖ = u ^ a := by
  rw [Complex.norm_exp, show ((a : ℂ) * (Real.log u : ℂ)).re = a * Real.log u by simp]
  rw [Real.rpow_def_of_pos hu, mul_comm]

lemma exp_mul_log_eq_rpow (a : ℝ) {u : ℝ} (hu : 0 < u) :
    Complex.exp ((a : ℂ) * (Real.log u : ℂ)) = ((u ^ a : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hu, mul_comm]

lemma norm_exp_affine_bounded {a b c d : ℝ} :
    ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖Complex.exp ((a : ℂ) * z + (b : ℂ) + ((c : ℂ) * z + (d : ℂ)))‖ ≤ B := by
  refine ⟨Real.exp (|a + c| + |b + d|), fun z hz0 hz1 => ?_⟩
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : ((a : ℂ) * z + (b : ℂ) + ((c : ℂ) * z + (d : ℂ))).re = (a + c) * z.re + (b + d) := by
    simp; ring
  rw [hre]
  calc (a + c) * z.re + (b + d)
      ≤ |a + c| * |z.re| + |b + d| := by
        exact add_le_add ((le_abs_self _).trans (by rw [abs_mul])) (le_abs_self _)
    _ ≤ |a + c| * 1 + |b + d| := by
        gcongr
        rw [abs_of_nonneg hz0]
        exact hz1
    _ = |a + c| + |b + d| := by ring

lemma star_div_norm_mul_self (w : ℂ) (hw : w ≠ 0) :
    w * (starRingEnd ℂ w / (‖w‖ : ℂ)) = (‖w‖ : ℂ) := by
  have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  rw [mul_div_assoc', Complex.mul_conj', sq, mul_div_cancel_right₀ _ hn]

lemma norm_star_div_norm (w : ℂ) (hw : w ≠ 0) :
    ‖starRingEnd ℂ w / (‖w‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
    div_self (norm_ne_zero_iff.mpr hw)]

/-! ### Part (1): Exact isometric Calderón / Stein–Weiss complex interpolation -/

lemma calderonNorm_le_weightedSeqNorm {r₀ r₁ s₀ s₁ α : ℝ}
    (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ ≤ 1) (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x : ℤ → ℂ) :
    calderonNorm (weightedSeqNorm r₀ s₀) (weightedSeqNorm r₁ s₁) α x ≤
      weightedSeqNorm ((1 - α) * r₀ + α * r₁) ((1 - α) * s₀ + α * s₁) x := by
  set r_a := (1 - α) * r₀ + α * r₁
  set s_a := (1 - α) * s₀ + α * s₁
  set N := weightedSeqNorm r_a s_a x
  have hra0 : 0 ≤ r_a := by nlinarith
  have hra1 : r_a ≤ 1 := by nlinarith
  by_cases hNtop : N = ⊤
  · simp [hNtop]
  by_cases hN0 : N = 0
  · have hxz : ∀ j, x j = 0 := eq_zero_of_weightedSeqNorm_eq_zero hra0 s_a hN0
    refine sInf_le ⟨fun _ _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; exact (differentiable_const (0 : ℂ)).diffContOnCl
    · intro j; exact ⟨0, fun _ _ _ => by simp⟩
    · intro t; rw [weightedSeqNorm_zero r₀ s₀ hr₀0]; exact zero_le
    · intro t; rw [weightedSeqNorm_zero r₁ s₁ hr₁0]; exact zero_le
    · ext j; exact (hxz j).symm
  have hNr_pos : 0 < N.toReal := ENNReal.toReal_pos hN0 hNtop
  have hN_eq : ENNReal.ofReal N.toReal = N := ENNReal.ofReal_toReal hNtop
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hra : r_a = 0
  · have hr₀z : r₀ = 0 := by nlinarith
    have hr₁z : r₁ = 0 := by nlinarith
    subst hr₀z hr₁z
    let f : ℂ → ℤ → ℂ := fun z j =>
      x j * Complex.exp ((j : ℂ) * ((α : ℂ) - z) * ((s₁ - s₀ : ℝ) : ℂ) * (Real.log 2 : ℂ))
    have hnorm : ∀ (z : ℂ) (j : ℤ),
        ‖f z j‖ * (2 : ℝ) ^ ((j : ℝ) * ((1 - z.re) * s₀ + z.re * s₁)) =
          ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a) := by
      intro z j
      simp only [f, norm_mul, Complex.norm_exp]
      have hre : ((j : ℂ) * ((α : ℂ) - z) * ((s₁ - s₀ : ℝ) : ℂ) * (Real.log 2 : ℂ)).re =
          (j : ℝ) * (α - z.re) * (s₁ - s₀) * Real.log 2 := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]; ring
      rw [hre, mul_comm ((j : ℝ) * (α - z.re) * (s₁ - s₀)) (Real.log 2),
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2; dsimp [s_a]; ring
    refine sInf_le ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      have hd : Differentiable ℂ (fun z => f z j) := by
        dsimp [f]
        fun_prop
      exact hd.diffContOnCl
    · intro j
      refine ⟨‖x j‖ * Real.exp (|(j : ℝ) * (s₁ - s₀) * Real.log 2| +
        |(j : ℝ) * α * (s₁ - s₀) * Real.log 2|), fun z hz0 hz1 => ?_⟩
      simp only [f, norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hre : ((j : ℂ) * ((α : ℂ) - z) * ((s₁ - s₀ : ℝ) : ℂ) * (Real.log 2 : ℂ)).re =
          -(j : ℝ) * (s₁ - s₀) * Real.log 2 * z.re + (j : ℝ) * α * (s₁ - s₀) * Real.log 2 := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]; ring
      rw [hre]
      calc -(j : ℝ) * (s₁ - s₀) * Real.log 2 * z.re + (j : ℝ) * α * (s₁ - s₀) * Real.log 2
          ≤ |-(j : ℝ) * (s₁ - s₀) * Real.log 2| * |z.re| +
            |(j : ℝ) * α * (s₁ - s₀) * Real.log 2| := by
            exact add_le_add ((le_abs_self _).trans (by rw [abs_mul])) (le_abs_self _)
        _ = |(j : ℝ) * (s₁ - s₀) * Real.log 2| * z.re +
            |(j : ℝ) * α * (s₁ - s₀) * Real.log 2| := by
            rw [show -(j : ℝ) * (s₁ - s₀) * Real.log 2 = -((j : ℝ) * (s₁ - s₀) * Real.log 2) by ring,
              abs_neg, abs_of_nonneg hz0]
        _ ≤ |(j : ℝ) * (s₁ - s₀) * Real.log 2| * 1 +
            |(j : ℝ) * α * (s₁ - s₀) * Real.log 2| := by gcongr
        _ = |(j : ℝ) * (s₁ - s₀) * Real.log 2| +
            |(j : ℝ) * α * (s₁ - s₀) * Real.log 2| := by ring
    · intro t
      rw [weightedSeqNorm_eq_iSup]
      refine iSup_le fun j => ?_
      have hn := hnorm (Complex.I * (t : ℂ)) j
      simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.ofReal_re, one_mul, add_zero] at hn
      rw [hn]
      change _ ≤ weightedSeqNorm r_a s_a x
      rw [hra]
      exact ofReal_mul_two_rpow_le_weightedSeqNorm le_rfl s_a x j
    · intro t
      rw [weightedSeqNorm_eq_iSup]
      refine iSup_le fun j => ?_
      have hn := hnorm (1 + Complex.I * (t : ℂ)) j
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero] at hn
      have : (1 - 1) * s₀ + 1 * s₁ = s₁ := by ring
      rw [this] at hn
      rw [hn]
      change _ ≤ weightedSeqNorm r_a s_a x
      rw [hra]
      exact ofReal_mul_two_rpow_le_weightedSeqNorm le_rfl s_a x j
    · ext j; simp [f]
  have hra_pos : 0 < r_a := lt_of_le_of_ne hra0 (Ne.symm hra)
  let u : ℤ → ℝ := fun j => ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a) / N.toReal
  have hu_nonneg : ∀ j, 0 ≤ u j := fun j =>
    div_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)) hNr_pos.le
  have hu_pos : ∀ j, x j ≠ 0 → 0 < u j := fun j hxj =>
    div_pos (mul_pos (norm_pos_iff.mpr hxj) (two_rpow_pos _)) hNr_pos
  have hu_le_one : ∀ j, u j ≤ 1 := by
    intro j
    rw [div_le_one hNr_pos]
    have h := ofReal_mul_two_rpow_le_weightedSeqNorm hra0 s_a x j
    change _ ≤ N at h
    rw [← hN_eq] at h
    exact (ENNReal.ofReal_le_ofReal_iff hNr_pos.le).mp h
  have hu_sum : ∑' j : ℤ, ENNReal.ofReal (u j ^ (1 / r_a)) = 1 := by
    have hfac : ∑' j : ℤ, ENNReal.ofReal (u j ^ (1 / r_a)) =
        N ^ (-(1 / r_a)) *
          ∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a)) ^ (1 / r_a)) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      have hNr : N ^ (-(1 / r_a)) = ENNReal.ofReal (N.toReal ^ (-(1 / r_a))) := by
        rw [← ENNReal.ofReal_rpow_of_pos hNr_pos, hN_eq]
      rw [hNr, ← ENNReal.ofReal_mul (Real.rpow_nonneg hNr_pos.le _)]
      congr 1
      dsimp [u]
      rw [div_eq_mul_inv, Real.mul_rpow (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))
        (inv_nonneg.mpr hNr_pos.le), mul_comm, Real.inv_rpow hNr_pos.le, Real.rpow_neg hNr_pos.le]
    have h2 : ∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a)) ^ (1 / r_a)) =
        N ^ (1 / r_a) := by
      change _ = (weightedSeqNorm r_a s_a x) ^ (1 / r_a)
      rw [weightedSeqNorm_eq_tsum hra_pos.ne', ← ENNReal.rpow_mul,
        mul_one_div_cancel hra_pos.ne', ENNReal.rpow_one]
    rw [hfac, h2, ← ENNReal.rpow_add _ _ hN0 hNtop, neg_add_cancel, ENNReal.rpow_zero]
  let f : ℂ → ℤ → ℂ := fun z j =>
    if x j = 0 then 0 else
      x j * Complex.exp ((j : ℂ) * ((α : ℂ) - z) * ((s₁ - s₀ : ℝ) : ℂ) * (Real.log 2 : ℂ) +
        (((1 - z) * (r₀ : ℂ) + z * (r₁ : ℂ)) / (r_a : ℂ) - 1) * (Real.log (u j) : ℂ))
  have hnorm : ∀ (z : ℂ) (j : ℤ), x j ≠ 0 →
      ‖f z j‖ * (2 : ℝ) ^ ((j : ℝ) * ((1 - z.re) * s₀ + z.re * s₁)) =
        N.toReal * u j ^ (((1 - z.re) * r₀ + z.re * r₁) / r_a) := by
    intro z j hxj
    simp only [f, hxj, ↓reduceIte, norm_mul, Complex.norm_exp]
    have hre : ((j : ℂ) * ((α : ℂ) - z) * ((s₁ - s₀ : ℝ) : ℂ) * (Real.log 2 : ℂ) +
        (((1 - z) * (r₀ : ℂ) + z * (r₁ : ℂ)) / (r_a : ℂ) - 1) * (Real.log (u j) : ℂ)).re =
        (j : ℝ) * (α - z.re) * (s₁ - s₀) * Real.log 2 +
        (((1 - z.re) * r₀ + z.re * r₁) / r_a - 1) * Real.log (u j) := by
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
        Complex.div_ofReal_re]; ring
    rw [hre, Real.exp_add]
    have hexp2 : Real.exp ((j : ℝ) * (α - z.re) * (s₁ - s₀) * Real.log 2) =
        (2 : ℝ) ^ ((j : ℝ) * (α - z.re) * (s₁ - s₀)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hexpu : Real.exp ((((1 - z.re) * r₀ + z.re * r₁) / r_a - 1) * Real.log (u j)) =
        u j ^ (((1 - z.re) * r₀ + z.re * r₁) / r_a - 1) := by
      rw [Real.rpow_def_of_pos (hu_pos j hxj), mul_comm]
    rw [hexp2, hexpu]
    have hpow2 : (2 : ℝ) ^ ((j : ℝ) * (α - z.re) * (s₁ - s₀)) *
        (2 : ℝ) ^ ((j : ℝ) * ((1 - z.re) * s₀ + z.re * s₁)) =
        (2 : ℝ) ^ ((j : ℝ) * s_a) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp [s_a]; ring
    calc ‖x j‖ * ((2 : ℝ) ^ ((j : ℝ) * (α - z.re) * (s₁ - s₀)) *
            u j ^ (((1 - z.re) * r₀ + z.re * r₁) / r_a - 1)) *
            (2 : ℝ) ^ ((j : ℝ) * ((1 - z.re) * s₀ + z.re * s₁))
        = (‖x j‖ * ((2 : ℝ) ^ ((j : ℝ) * (α - z.re) * (s₁ - s₀)) *
            (2 : ℝ) ^ ((j : ℝ) * ((1 - z.re) * s₀ + z.re * s₁)))) *
            u j ^ (((1 - z.re) * r₀ + z.re * r₁) / r_a - 1) := by ring
      _ = (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a)) *
            u j ^ (((1 - z.re) * r₀ + z.re * r₁) / r_a - 1) := by rw [hpow2]
      _ = (N.toReal * u j) * u j ^ (((1 - z.re) * r₀ + z.re * r₁) / r_a - 1) := by
            congr 1; dsimp [u]; rw [mul_div_cancel₀ _ hNr_pos.ne']
      _ = N.toReal * (u j ^ (1 : ℝ) * u j ^ (((1 - z.re) * r₀ + z.re * r₁) / r_a - 1)) := by
            rw [Real.rpow_one]; ring
      _ = N.toReal * u j ^ (((1 - z.re) * r₀ + z.re * r₁) / r_a) := by
            rw [← Real.rpow_add (hu_pos j hxj)]; congr 2; ring
  have hbdry : ∀ (σ : ℝ) (rσ sσ : ℝ), (0 ≤ rσ) → (σ = 0 ∧ rσ = r₀ ∧ sσ = s₀ ∨ σ = 1 ∧ rσ = r₁ ∧ sσ = s₁) →
      ∀ t : ℝ, weightedSeqNorm rσ sσ (f ((σ : ℂ) + Complex.I * (t : ℂ))) ≤ N := by
    intro σ rσ sσ hrσ hcase t
    have hre : ((σ : ℂ) + Complex.I * (t : ℂ)).re = σ := by simp
    have hterm : ∀ j, x j ≠ 0 →
        ‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ) =
          N.toReal * u j ^ (rσ / r_a) := by
      intro j hxj
      have h := hnorm ((σ : ℂ) + Complex.I * (t : ℂ)) j hxj
      rw [hre] at h
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simpa using h
      · simpa using h
    by_cases hrσ0 : rσ = 0
    · rw [hrσ0, weightedSeqNorm_eq_iSup]
      refine iSup_le fun j => ?_
      by_cases hxj : x j = 0
      · simp [f, hxj]
      · rw [hterm j hxj, hrσ0, zero_div, Real.rpow_zero, mul_one, hN_eq]
    · have hrσp : 0 < rσ := lt_of_le_of_ne hrσ (Ne.symm hrσ0)
      rw [weightedSeqNorm_eq_tsum hrσ0]
      have hsum_eq : ∑' j : ℤ,
          ENNReal.ofReal ((‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ)) ^ (1 / rσ)) ≤
          ENNReal.ofReal (N.toReal ^ (1 / rσ)) := by
        calc ∑' j : ℤ, ENNReal.ofReal ((‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ)) ^ (1 / rσ))
            ≤ ∑' j : ℤ, ENNReal.ofReal (N.toReal ^ (1 / rσ) * u j ^ (1 / r_a)) := by
              refine ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_
              by_cases hxj : x j = 0
              · simp only [f, hxj, ↓reduceIte, norm_zero, zero_mul,
                  Real.zero_rpow (div_ne_zero one_ne_zero hrσ0)]
                exact mul_nonneg (Real.rpow_nonneg hNr_pos.le _) (Real.rpow_nonneg (hu_nonneg j) _)
              · rw [hterm j hxj, Real.mul_rpow hNr_pos.le (Real.rpow_nonneg (hu_nonneg j) _),
                  ← Real.rpow_mul (hu_nonneg j)]
                have heq : rσ / r_a * (1 / rσ) = 1 / r_a := by field_simp [hrσp.ne', hra_pos.ne']
                rw [heq]
          _ = ENNReal.ofReal (N.toReal ^ (1 / rσ)) * ∑' j : ℤ, ENNReal.ofReal (u j ^ (1 / r_a)) := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun j => ENNReal.ofReal_mul (Real.rpow_nonneg hNr_pos.le _)
          _ = ENNReal.ofReal (N.toReal ^ (1 / rσ)) := by rw [hu_sum, mul_one]
      calc (∑' j : ℤ, ENNReal.ofReal ((‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ)) ^ (1 / rσ))) ^ rσ
          ≤ (ENNReal.ofReal (N.toReal ^ (1 / rσ))) ^ rσ := ENNReal.rpow_le_rpow hsum_eq hrσp.le
        _ = ENNReal.ofReal ((N.toReal ^ (1 / rσ)) ^ rσ) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hrσp.le]
        _ = N := by
            rw [← Real.rpow_mul hNr_pos.le, one_div_mul_cancel hrσp.ne', Real.rpow_one, hN_eq]
  refine sInf_le ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hxj : x j = 0
    · have : (fun z => f z j) = fun _ => 0 := by ext z; simp [f, hxj]
      rw [this]; exact (differentiable_const (0 : ℂ)).diffContOnCl
    · have hd : Differentiable ℂ (fun z => f z j) := by
        have : (fun z => f z j) = fun z => x j * Complex.exp
            ((j : ℂ) * ((α : ℂ) - z) * ((s₁ - s₀ : ℝ) : ℂ) * (Real.log 2 : ℂ) +
            (((1 - z) * (r₀ : ℂ) + z * (r₁ : ℂ)) / (r_a : ℂ) - 1) * (Real.log (u j) : ℂ)) := by
          ext z; simp [f, hxj]
        rw [this]; fun_prop
      exact hd.diffContOnCl
  · intro j
    by_cases hxj : x j = 0
    · exact ⟨0, fun z _ _ => by simp [f, hxj]⟩
    · set a : ℝ := -(j : ℝ) * (s₁ - s₀) * Real.log 2
      set b : ℝ := (j : ℝ) * α * (s₁ - s₀) * Real.log 2
      set c : ℝ := (r₁ - r₀) / r_a * Real.log (u j)
      set d : ℝ := (r₀ / r_a - 1) * Real.log (u j)
      obtain ⟨B, hB⟩ := norm_exp_affine_bounded (a := a) (b := b) (c := c) (d := d)
      refine ⟨‖x j‖ * B, fun z hz0 hz1 => ?_⟩
      simp only [f, hxj, ↓reduceIte, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hre : ((j : ℂ) * ((α : ℂ) - z) * ((s₁ - s₀ : ℝ) : ℂ) * (Real.log 2 : ℂ) +
          (((1 - z) * (r₀ : ℂ) + z * (r₁ : ℂ)) / (r_a : ℂ) - 1) * (Real.log (u j) : ℂ)).re =
          ((a : ℂ) * z + (b : ℂ) + ((c : ℂ) * z + (d : ℂ))).re := by
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
          Complex.div_ofReal_re, a, b, c, d]; ring
      rw [Complex.norm_exp, hre, ← Complex.norm_exp]
      exact hB z hz0 hz1
  · intro t
    simpa using hbdry 0 r₀ s₀ hr₀0 (Or.inl ⟨rfl, rfl, rfl⟩) t
  · intro t
    simpa using hbdry 1 r₁ s₁ hr₁0 (Or.inr ⟨rfl, rfl, rfl⟩) t
  · ext j
    by_cases hxj : x j = 0
    · simp [f, hxj]
    · simp only [f, hxj, ↓reduceIte, sub_self, mul_zero, zero_mul]
      have hcoef : ((1 - (α : ℂ)) * (r₀ : ℂ) + (α : ℂ) * (r₁ : ℂ)) / (r_a : ℂ) - 1 = 0 := by
        have h : (1 - (α : ℂ)) * (r₀ : ℂ) + (α : ℂ) * (r₁ : ℂ) = (r_a : ℂ) := by
          dsimp [r_a]; push_cast; ring
        rw [h, div_self (by exact_mod_cast hra_pos.ne'), sub_self]
      rw [hcoef, zero_mul, add_zero, Complex.exp_zero, mul_one]

lemma weightedSeqNorm_le_calderonNorm {r₀ r₁ s₀ s₁ α : ℝ}
    (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ ≤ 1) (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x : ℤ → ℂ) :
    weightedSeqNorm ((1 - α) * r₀ + α * r₁) ((1 - α) * s₀ + α * s₁) x ≤
      calderonNorm (weightedSeqNorm r₀ s₀) (weightedSeqNorm r₁ s₁) α x := by
  set r_a := (1 - α) * r₀ + α * r₁
  set s_a := (1 - α) * s₀ + α * s₁
  have hra0 : 0 ≤ r_a := by nlinarith
  have hra1 : r_a ≤ 1 := by nlinarith
  refine le_sInf ?_
  rintro M ⟨f, hfd, hfb, hf0, hf1, hfa⟩
  by_cases hMtop : M = ⊤
  · simp [hMtop]
  set Mr := M.toReal
  have hMr0 : 0 ≤ Mr := ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal Mr = M := ENNReal.ofReal_toReal hMtop
  have hnorm_bdry : ∀ (σ : ℝ) (rσ sσ : ℝ),
      (σ = 0 ∧ rσ = r₀ ∧ sσ = s₀ ∨ σ = 1 ∧ rσ = r₁ ∧ sσ = s₁) →
      ∀ t : ℝ, weightedSeqNorm rσ sσ (f ((σ : ℂ) + Complex.I * (t : ℂ))) ≤ M := by
    intro σ rσ sσ hcase t
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simpa using hf0 t
    · simpa using hf1 t
  by_cases hra : r_a = 0
  · rw [hra, weightedSeqNorm_eq_iSup]
    refine iSup_le fun j => ?_
    let g : ℂ → ℂ := fun z =>
      f z j * Complex.exp ((j : ℂ) * (z * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ))
    have hgd : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1) := by
      refine diffContOnCl_mul (hfd j) ?_
      have hd : Differentiable ℂ (fun z =>
          Complex.exp ((j : ℂ) * (z * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ))) := by
        fun_prop
      exact hd.diffContOnCl
    have hgb : ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ B := by
      obtain ⟨Bf, hBf⟩ := hfb j
      obtain ⟨Be, hBe⟩ := norm_exp_affine_bounded
        (a := (j : ℝ) * (s₁ - s₀) * Real.log 2) (b := (j : ℝ) * s₀ * Real.log 2) (c := 0) (d := 0)
      refine ⟨max 0 Bf * Be, fun z hz0 hz1 => ?_⟩
      simp only [g, norm_mul]
      refine mul_le_mul ((hBf z hz0 hz1).trans (le_max_right _ _)) ?_ (norm_nonneg _)
        (le_max_left _ _)
      have hre : ((j : ℂ) * (z * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ)).re =
          ((((j : ℝ) * (s₁ - s₀) * Real.log 2 : ℝ) : ℂ) * z +
          (((j : ℝ) * s₀ * Real.log 2 : ℝ) : ℂ) + ((0 : ℂ) * z + (0 : ℂ))).re := by
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          Complex.zero_re, Complex.zero_im]; ring
      rw [Complex.norm_exp, hre, ← Complex.norm_exp]
      exact hBe z hz0 hz1
    have hgn : ∀ (σ rσ sσ : ℝ), (0 ≤ rσ) →
        (σ = 0 ∧ rσ = r₀ ∧ sσ = s₀ ∨ σ = 1 ∧ rσ = r₁ ∧ sσ = s₁) →
        ∀ t : ℝ, ‖g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ Mr := by
      intro σ rσ sσ hrσ hcase t
      have hmod : ‖g ((σ : ℂ) + Complex.I * (t : ℂ))‖ =
          ‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ) := by
        simp only [g, norm_mul, Complex.norm_exp]
        have hre : ((j : ℂ) * (((σ : ℂ) + Complex.I * (t : ℂ)) * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) *
            (Real.log 2 : ℂ)).re = (j : ℝ) * sσ * Real.log 2 := by
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
              Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
              Complex.ofReal_zero]; ring)
        rw [hre, mul_comm ((j : ℝ) * sσ) (Real.log 2), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hmod]
      have hle := (ofReal_mul_two_rpow_le_weightedSeqNorm hrσ sσ _ j).trans (hnorm_bdry σ rσ sσ hcase t)
      rw [← hM_eq] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hMr0).mp hle
    have hgα : ‖g (α : ℂ)‖ ≤ Mr := norm_le_of_vertical_strip_bounded hgd hgb
      (fun t => by simpa using hgn 0 r₀ s₀ hr₀0 (Or.inl ⟨rfl, rfl, rfl⟩) t)
      (fun t => by simpa using hgn 1 r₁ s₁ hr₁0 (Or.inr ⟨rfl, rfl, rfl⟩) t)
      (by simpa using hα0.le) (by simpa using hα1.le)
    have hval : ‖g (α : ℂ)‖ = ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a) := by
      simp only [g, hfa, norm_mul, Complex.norm_exp]
      have hre : ((j : ℂ) * ((α : ℂ) * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ)).re =
          (j : ℝ) * s_a * Real.log 2 := by
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, s_a]; ring
      rw [hre, mul_comm ((j : ℝ) * s_a) (Real.log 2), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hval] at hgα
    rw [← hM_eq]
    exact ENNReal.ofReal_le_ofReal hgα
  have hra_pos : 0 < r_a := lt_of_le_of_ne hra0 (Ne.symm hra)
  by_cases hra1_eq : r_a = 1
  · have hr₀e : r₀ = 1 := by nlinarith
    have hr₁e : r₁ = 1 := by nlinarith
    subst hr₀e hr₁e
    refine weightedSeqNorm_le_of_finset hra_pos s_a x fun F => ?_
    rw [hra1_eq, div_one, ENNReal.rpow_one]
    simp only [Real.rpow_one]
    let g : ℂ → ℂ := fun z => ∑ j ∈ F,
      if x j = 0 then 0 else
        f z j * (starRingEnd ℂ (x j) / (‖x j‖ : ℂ)) *
        Complex.exp ((j : ℂ) * (z * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ))
    have hgd : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1) := by
      refine diffContOnCl_finset_sum F fun j _ => ?_
      by_cases hxj : x j = 0
      · simp [hxj]; exact (differentiable_const (0 : ℂ)).diffContOnCl
      · simp only [hxj, ↓reduceIte]
        refine diffContOnCl_mul (diffContOnCl_mul (hfd j) (differentiable_const _).diffContOnCl) ?_
        have hd : Differentiable ℂ (fun z =>
            Complex.exp ((j : ℂ) * (z * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ))) := by
          fun_prop
        exact hd.diffContOnCl
    have hgb : ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ B := by
      have hterm : ∀ j : ℤ, ∃ Bj : ℝ, 0 ≤ Bj ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
          ‖if x j = 0 then (0 : ℂ) else
            f z j * (starRingEnd ℂ (x j) / (‖x j‖ : ℂ)) *
            Complex.exp ((j : ℂ) * (z * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ))‖ ≤ Bj := by
        intro j
        by_cases hxj : x j = 0
        · exact ⟨0, le_rfl, fun _ _ _ => by simp [hxj]⟩
        · obtain ⟨Bf, hBf⟩ := hfb j
          obtain ⟨Be, hBe⟩ := norm_exp_affine_bounded
            (a := (j : ℝ) * (s₁ - s₀) * Real.log 2) (b := (j : ℝ) * s₀ * Real.log 2) (c := 0) (d := 0)
          refine ⟨max 0 Bf * max 0 Be, by positivity, fun z hz0 hz1 => ?_⟩
          simp only [hxj, ↓reduceIte, norm_mul, norm_star_div_norm _ hxj, mul_one]
          refine mul_le_mul ((hBf z hz0 hz1).trans (le_max_right _ _)) ?_ (norm_nonneg _)
            (le_max_left _ _)
          have hre : ((j : ℂ) * (z * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ)).re =
              ((((j : ℝ) * (s₁ - s₀) * Real.log 2 : ℝ) : ℂ) * z +
              (((j : ℝ) * s₀ * Real.log 2 : ℝ) : ℂ) + ((0 : ℂ) * z + (0 : ℂ))).re := by
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
              Complex.zero_re, Complex.zero_im]; ring
          rw [Complex.norm_exp, hre, ← Complex.norm_exp]
          exact (hBe z hz0 hz1).trans (le_max_right _ _)
      choose B hB0 hB using hterm
      refine ⟨∑ j ∈ F, B j, fun z hz0 hz1 => ?_⟩
      exact (norm_sum_le F _).trans (Finset.sum_le_sum fun j _ => hB j z hz0 hz1)
    have hgn : ∀ (σ sσ : ℝ), (σ = 0 ∧ sσ = s₀ ∨ σ = 1 ∧ sσ = s₁) →
        ∀ t : ℝ, ‖g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ Mr := by
      intro σ sσ hcase t
      have h1 : ‖g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
          ∑ j ∈ F, ‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ) := by
        refine (norm_sum_le F _).trans (Finset.sum_le_sum fun j _ => ?_)
        by_cases hxj : x j = 0
        · simp only [hxj, ↓reduceIte, norm_zero]
          exact mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)
        · simp only [hxj, ↓reduceIte, norm_mul, norm_star_div_norm _ hxj, mul_one, Complex.norm_exp]
          have hre : ((j : ℂ) * (((σ : ℂ) + Complex.I * (t : ℂ)) * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) *
              (Real.log 2 : ℂ)).re = (j : ℝ) * sσ * Real.log 2 := by
            rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
                Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
                Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
                Complex.ofReal_zero]; ring)
          rw [hre, mul_comm ((j : ℝ) * sσ) (Real.log 2),
            ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : ENNReal.ofReal (∑ j ∈ F, ‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ)) ≤
          M := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)]
        calc ∑ j ∈ F, ENNReal.ofReal (‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ))
            ≤ ∑' j : ℤ, ENNReal.ofReal (‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ)) :=
              ENNReal.sum_le_tsum F
          _ = weightedSeqNorm 1 sσ (f ((σ : ℂ) + Complex.I * (t : ℂ))) := by
              rw [weightedSeqNorm_eq_tsum one_ne_zero]; simp
          _ ≤ M := by
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simpa using hf0 t
              · simpa using hf1 t
      rw [← hM_eq] at h2
      exact h1.trans ((ENNReal.ofReal_le_ofReal_iff hMr0).mp h2)
    have hgα : ‖g (α : ℂ)‖ ≤ Mr := norm_le_of_vertical_strip_bounded hgd hgb
      (fun t => by simpa using hgn 0 s₀ (Or.inl ⟨rfl, rfl⟩) t)
      (fun t => by simpa using hgn 1 s₁ (Or.inr ⟨rfl, rfl⟩) t)
      (by simpa using hα0.le) (by simpa using hα1.le)
    have hval : g (α : ℂ) = ((∑ j ∈ F, ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a) : ℝ) : ℂ) := by
      simp only [g, hfa, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hxj : x j = 0
      · simp [hxj]
      · simp only [hxj, ↓reduceIte]
        rw [star_div_norm_mul_self (x j) hxj]
        have hexp : (j : ℂ) * ((α : ℂ) * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ) =
            (((j : ℝ) * s_a : ℝ) : ℂ) * (Real.log 2 : ℂ) := by
          dsimp [s_a]; push_cast; ring
        rw [hexp, exp_mul_log_eq_rpow _ (by norm_num : (0 : ℝ) < 2)]
        push_cast; rfl
    rw [hval, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))] at hgα
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (norm_nonneg _) (two_rpow_nonneg _),
      ← hM_eq]
    exact ENNReal.ofReal_le_ofReal hgα
  -- General case: 0 < r_a < 1
  have hra_lt1 : r_a < 1 := lt_of_le_of_ne hra1 hra1_eq
  set q₀ := 1 - r₀
  set q₁ := 1 - r₁
  set q_a := 1 - r_a
  have hqa_pos : 0 < q_a := sub_pos.mpr hra_lt1
  have hqa_eq : (1 - α) * q₀ + α * q₁ = q_a := by dsimp [q₀, q₁, q_a, r_a]; ring
  refine weightedSeqNorm_le_of_finset hra_pos s_a x fun F => ?_
  set S : ℝ := ∑ j ∈ F, (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a)) ^ (1 / r_a)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ =>
    Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)) _
  have hLHS_eq : (∑ j ∈ F, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a)) ^ (1 / r_a))) ^ r_a =
      ENNReal.ofReal (S ^ r_a) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
        Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)) _,
      ENNReal.ofReal_rpow_of_nonneg hS0 hra_pos.le]
  rw [hLHS_eq, ← hM_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hSz : S = 0
  · rw [hSz, Real.zero_rpow hra_pos.ne']; exact hMr0
  have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
  let v : ℤ → ℝ := fun j => ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a)) ^ (1 / r_a) / S) ^ q_a
  have hv_pos : ∀ j, x j ≠ 0 → 0 < v j := fun j hxj =>
    Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos (mul_pos (norm_pos_iff.mpr hxj) (two_rpow_pos _)) _) hSpos) _
  have hv_nonneg : ∀ j, 0 ≤ v j := fun j =>
    Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)) _) hSpos.le) _
  have hv_sum : ∑ j ∈ F, v j ^ (1 / q_a) = 1 := by
    calc ∑ j ∈ F, v j ^ (1 / q_a)
        = ∑ j ∈ F, (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a)) ^ (1 / r_a) / S := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [v]
          rw [← Real.rpow_mul (div_nonneg (Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)) _) hSpos.le),
            mul_one_div_cancel hqa_pos.ne', Real.rpow_one]
      _ = S / S := (Finset.sum_div ..).symm
      _ = 1 := div_self hSpos.ne'
  let g : ℂ → ℂ := fun z => ∑ j ∈ F,
    if x j = 0 then 0 else
      f z j * (starRingEnd ℂ (x j) / (‖x j‖ : ℂ)) *
      Complex.exp ((j : ℂ) * (z * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ) +
        ((1 - z) * (q₀ : ℂ) + z * (q₁ : ℂ)) / (q_a : ℂ) * (Real.log (v j) : ℂ))
  have hgd : DiffContOnCl ℂ g (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1) := by
    refine diffContOnCl_finset_sum F fun j _ => ?_
    by_cases hxj : x j = 0
    · simp [hxj]; exact (differentiable_const (0 : ℂ)).diffContOnCl
    · simp only [hxj, ↓reduceIte]
      refine diffContOnCl_mul (diffContOnCl_mul (hfd j) (differentiable_const _).diffContOnCl) ?_
      have hd : Differentiable ℂ (fun z =>
          Complex.exp ((j : ℂ) * (z * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ) +
          ((1 - z) * (q₀ : ℂ) + z * (q₁ : ℂ)) / (q_a : ℂ) * (Real.log (v j) : ℂ))) := by
        fun_prop
      exact hd.diffContOnCl
  have hgb : ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ B := by
    have hterm : ∀ j : ℤ, ∃ Bj : ℝ, 0 ≤ Bj ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
        ‖if x j = 0 then (0 : ℂ) else
          f z j * (starRingEnd ℂ (x j) / (‖x j‖ : ℂ)) *
          Complex.exp ((j : ℂ) * (z * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ) +
            ((1 - z) * (q₀ : ℂ) + z * (q₁ : ℂ)) / (q_a : ℂ) * (Real.log (v j) : ℂ))‖ ≤ Bj := by
      intro j
      by_cases hxj : x j = 0
      · exact ⟨0, le_rfl, fun _ _ _ => by simp [hxj]⟩
      · obtain ⟨Bf, hBf⟩ := hfb j
        obtain ⟨Be, hBe⟩ := norm_exp_affine_bounded
          (a := (j : ℝ) * (s₁ - s₀) * Real.log 2) (b := (j : ℝ) * s₀ * Real.log 2)
          (c := (q₁ - q₀) / q_a * Real.log (v j)) (d := q₀ / q_a * Real.log (v j))
        refine ⟨max 0 Bf * max 0 Be, by positivity, fun z hz0 hz1 => ?_⟩
        simp only [hxj, ↓reduceIte, norm_mul, norm_star_div_norm _ hxj, mul_one]
        refine mul_le_mul ((hBf z hz0 hz1).trans (le_max_right _ _)) ?_ (norm_nonneg _)
          (le_max_left _ _)
        have hre : ((j : ℂ) * (z * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ) +
            ((1 - z) * (q₀ : ℂ) + z * (q₁ : ℂ)) / (q_a : ℂ) * (Real.log (v j) : ℂ)).re =
            ((((j : ℝ) * (s₁ - s₀) * Real.log 2 : ℝ) : ℂ) * z +
            (((j : ℝ) * s₀ * Real.log 2 : ℝ) : ℂ) +
            ((((q₁ - q₀) / q_a * Real.log (v j) : ℝ) : ℂ) * z +
            ((q₀ / q_a * Real.log (v j) : ℝ) : ℂ))).re := by
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
            Complex.div_ofReal_re]; ring
        rw [Complex.norm_exp, hre, ← Complex.norm_exp]
        exact (hBe z hz0 hz1).trans (le_max_right _ _)
    choose B hB0 hB using hterm
    refine ⟨∑ j ∈ F, B j, fun z hz0 hz1 => ?_⟩
    exact (norm_sum_le F _).trans (Finset.sum_le_sum fun j _ => hB j z hz0 hz1)
  have hgn : ∀ (σ rσ qσ sσ : ℝ), (0 ≤ rσ) → (rσ ≤ 1) → (qσ = 1 - rσ) →
      (σ = 0 ∧ rσ = r₀ ∧ sσ = s₀ ∨ σ = 1 ∧ rσ = r₁ ∧ sσ = s₁) →
      ∀ t : ℝ, ‖g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ Mr := by
    intro σ rσ qσ sσ hrσ0 hrσ1 hqσ hcase t
    let y : ℤ → ℂ := fun j =>
      if j ∈ F ∧ x j ≠ 0 then ((v j ^ (qσ / q_a) * (2 : ℝ) ^ ((j : ℝ) * sσ) : ℝ) : ℂ) else 0
    have hy_eq : ∀ j, j ∈ F ∧ x j ≠ 0 →
        y j = ((v j ^ (qσ / q_a) * (2 : ℝ) ^ ((j : ℝ) * sσ) : ℝ) : ℂ) :=
      fun j hj => if_pos hj
    have hy_eq_zero : ∀ j, ¬ (j ∈ F ∧ x j ≠ 0) → y j = 0 :=
      fun j hj => if_neg hj
    have hy_norm : weightedSeqNorm (1 - rσ) (-sσ) y ≤ 1 := by
      rw [← hqσ]
      by_cases hqσ0 : qσ = 0
      · rw [hqσ0, weightedSeqNorm_eq_iSup]
        refine iSup_le fun j => ?_
        by_cases hj : j ∈ F ∧ x j ≠ 0
        · rw [hy_eq j hj]
          simp only [Complex.norm_real, hqσ0, zero_div, Real.rpow_zero, one_mul,
            Real.norm_of_nonneg (two_rpow_nonneg _)]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have : (j : ℝ) * sσ + (j : ℝ) * (-sσ) = 0 := by ring
          rw [this, Real.rpow_zero, ENNReal.ofReal_one]
        · rw [hy_eq_zero j hj]; simp
      · have hqσp : 0 < qσ := lt_of_le_of_ne (by linarith) (Ne.symm hqσ0)
        rw [weightedSeqNorm_eq_tsum hqσ0]
        have hsum_le : ∑' j : ℤ, ENNReal.ofReal ((‖y j‖ * (2 : ℝ) ^ ((j : ℝ) * (-sσ))) ^ (1 / qσ)) ≤ 1 := by
          have hsupp : ∀ j : ℤ, j ∉ F →
              ENNReal.ofReal ((‖y j‖ * (2 : ℝ) ^ ((j : ℝ) * (-sσ))) ^ (1 / qσ)) = 0 := by
            intro j hj
            rw [hy_eq_zero j (fun hc => hj hc.1)]
            simp [Real.zero_rpow (inv_ne_zero hqσ0)]
          rw [tsum_eq_sum hsupp]
          calc ∑ j ∈ F, ENNReal.ofReal ((‖y j‖ * (2 : ℝ) ^ ((j : ℝ) * (-sσ))) ^ (1 / qσ))
              ≤ ∑ j ∈ F, ENNReal.ofReal (v j ^ (1 / q_a)) := by
                refine Finset.sum_le_sum fun j hjF => ENNReal.ofReal_le_ofReal ?_
                by_cases hxj : x j = 0
                · rw [hy_eq_zero j (fun hc => hc.2 hxj)]
                  simp only [norm_zero, zero_mul, Real.zero_rpow (div_ne_zero one_ne_zero hqσ0)]
                  exact Real.rpow_nonneg (hv_nonneg j) _
                · rw [hy_eq j ⟨hjF, hxj⟩]
                  simp only [Complex.norm_real,
                    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hv_pos j hxj).le _) (two_rpow_nonneg _))]
                  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                  have : (j : ℝ) * sσ + (j : ℝ) * (-sσ) = 0 := by ring
                  rw [this, Real.rpow_zero, mul_one, ← Real.rpow_mul (hv_pos j hxj).le]
                  have : qσ / q_a * (1 / qσ) = 1 / q_a := by field_simp [hqσp.ne', hqa_pos.ne']
                  rw [this]
            _ = ENNReal.ofReal (∑ j ∈ F, v j ^ (1 / q_a)) :=
                (ENNReal.ofReal_sum_of_nonneg fun j _ => Real.rpow_nonneg
                  (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg
                    (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)) _) hSpos.le) _) _).symm
            _ = 1 := by rw [hv_sum, ENNReal.ofReal_one]
        calc (∑' j : ℤ, ENNReal.ofReal ((‖y j‖ * (2 : ℝ) ^ ((j : ℝ) * (-sσ))) ^ (1 / qσ))) ^ qσ
            ≤ 1 ^ qσ := ENNReal.rpow_le_rpow hsum_le hqσp.le
          _ = 1 := ENNReal.one_rpow qσ
    have hsum_bd : ENNReal.ofReal ‖g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ M := by
      have h1 : ‖g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
          ∑ j ∈ F, (‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ)) *
            (‖y j‖ * (2 : ℝ) ^ (-(j : ℝ) * sσ)) := by
        refine (norm_sum_le F _).trans (Finset.sum_le_sum fun j hjF => ?_)
        by_cases hxj : x j = 0
        · simp only [hxj, ↓reduceIte, norm_zero]
          exact mul_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))
            (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))
        · rw [hy_eq j ⟨hjF, hxj⟩]
          simp only [hxj, ↓reduceIte, norm_mul, norm_star_div_norm _ hxj, mul_one,
            Complex.norm_exp, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hv_pos j hxj).le _) (two_rpow_nonneg _))]
          have hre : ((j : ℂ) * (((σ : ℂ) + Complex.I * (t : ℂ)) * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) *
              (Real.log 2 : ℂ) +
              ((1 - ((σ : ℂ) + Complex.I * (t : ℂ))) * (q₀ : ℂ) +
                ((σ : ℂ) + Complex.I * (t : ℂ)) * (q₁ : ℂ)) / (q_a : ℂ) * (Real.log (v j) : ℂ)).re =
              (j : ℝ) * sσ * Real.log 2 + qσ / q_a * Real.log (v j) := by
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
              (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
                Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
                Complex.one_re, Complex.one_im, Complex.div_ofReal_re, Complex.ofReal_zero,
                Complex.zero_re, Complex.zero_im, hqσ, q₀, q₁]; ring)
          rw [hre, Real.exp_add, mul_comm ((j : ℝ) * sσ) (Real.log 2),
            ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            mul_comm (qσ / q_a) (Real.log (v j)), ← Real.rpow_def_of_pos (hv_pos j hxj)]
          have hcancel : (2 : ℝ) ^ ((j : ℝ) * sσ) * (2 : ℝ) ^ (-(j : ℝ) * sσ) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            have : (j : ℝ) * sσ + -(j : ℝ) * sσ = 0 := by ring
            rw [this, Real.rpow_zero]
          have hrhs_eq : ‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ) *
              (v j ^ (qσ / q_a) * (2 : ℝ) ^ ((j : ℝ) * sσ) * (2 : ℝ) ^ (-(j : ℝ) * sσ)) =
              ‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ *
                ((2 : ℝ) ^ ((j : ℝ) * sσ) * v j ^ (qσ / q_a)) := by
            rw [mul_assoc (v j ^ (qσ / q_a)), hcancel, mul_one]; ring
          rw [hrhs_eq]
      calc ENNReal.ofReal ‖g ((σ : ℂ) + Complex.I * (t : ℂ))‖
          ≤ ENNReal.ofReal (∑ j ∈ F,
              (‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ)) *
              (‖y j‖ * (2 : ℝ) ^ (-(j : ℝ) * sσ))) := ENNReal.ofReal_le_ofReal h1
        _ = ∑ j ∈ F, ENNReal.ofReal (‖f ((σ : ℂ) + Complex.I * (t : ℂ)) j‖ * (2 : ℝ) ^ ((j : ℝ) * sσ)) *
              ENNReal.ofReal (‖y j‖ * (2 : ℝ) ^ (-(j : ℝ) * sσ)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
              mul_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))
                (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))]
            refine Finset.sum_congr rfl fun j _ =>
              ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))
        _ ≤ weightedSeqNorm rσ sσ (f ((σ : ℂ) + Complex.I * (t : ℂ))) *
              weightedSeqNorm (1 - rσ) (-sσ) y :=
            weightedSeqNorm_mul_le hrσ0 hrσ1 sσ _ y F
        _ ≤ M * 1 := by
            refine mul_le_mul' ?_ hy_norm
            rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · simpa using hf0 t
            · simpa using hf1 t
        _ = M := mul_one M
    rw [← hM_eq] at hsum_bd
    exact (ENNReal.ofReal_le_ofReal_iff hMr0).mp hsum_bd
  have hgα : ‖g (α : ℂ)‖ ≤ Mr := norm_le_of_vertical_strip_bounded hgd hgb
    (fun t => by simpa using hgn 0 r₀ q₀ s₀ hr₀0 hr₀1 rfl (Or.inl ⟨rfl, rfl, rfl⟩) t)
    (fun t => by simpa using hgn 1 r₁ q₁ s₁ hr₁0 hr₁1 rfl (Or.inr ⟨rfl, rfl, rfl⟩) t)
    (by simpa using hα0.le) (by simpa using hα1.le)
  have hval : g (α : ℂ) = ((S ^ r_a : ℝ) : ℂ) := by
    have hsum_eq : ∑ j ∈ F, ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a) * v j = S ^ r_a := by
      have hterm : ∀ j : ℤ,
          ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a) * v j =
            (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a)) ^ (1 / r_a) / S ^ q_a := by
        intro j
        set a := ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a)
        have ha0 : 0 ≤ a := mul_nonneg (norm_nonneg _) (two_rpow_nonneg _)
        dsimp [v]
        rw [Real.div_rpow (Real.rpow_nonneg ha0 _) hSpos.le, ← Real.rpow_mul ha0]
        rw [mul_div_assoc']
        congr 1
        by_cases haz : a = 0
        · rw [haz, zero_mul, Real.zero_rpow (div_ne_zero one_ne_zero hra_pos.ne')]
        · have hap : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haz)
          calc a * a ^ (1 / r_a * q_a) = a ^ (1 : ℝ) * a ^ (1 / r_a * q_a) := by rw [Real.rpow_one]
            _ = a ^ (1 + 1 / r_a * q_a) := (Real.rpow_add hap _ _).symm
            _ = a ^ (1 / r_a) := by
                congr 1; dsimp [q_a]; field_simp [hra_pos.ne']; ring
      calc ∑ j ∈ F, ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a) * v j
          = ∑ j ∈ F, (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s_a)) ^ (1 / r_a) / S ^ q_a :=
            Finset.sum_congr rfl fun j _ => hterm j
        _ = S / S ^ q_a := (Finset.sum_div ..).symm
        _ = S ^ (1 : ℝ) / S ^ q_a := by rw [Real.rpow_one]
        _ = S ^ (1 - q_a) := (Real.rpow_sub hSpos 1 q_a).symm
        _ = S ^ r_a := by congr 1; dsimp [q_a]; ring
    rw [← hsum_eq, Complex.ofReal_sum]
    simp only [g, hfa]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hxj : x j = 0
    · simp [hxj]
    · simp only [hxj, ↓reduceIte]
      rw [star_div_norm_mul_self (x j) hxj]
      have hcoef : ((1 - (α : ℂ)) * (q₀ : ℂ) + (α : ℂ) * (q₁ : ℂ)) / (q_a : ℂ) = 1 := by
        have h : (1 - (α : ℂ)) * (q₀ : ℂ) + (α : ℂ) * (q₁ : ℂ) = (q_a : ℂ) := by
          rw [← hqa_eq]; push_cast; ring
        rw [h, div_self (by exact_mod_cast hqa_pos.ne')]
      have hexp2 : (j : ℂ) * ((α : ℂ) * ((s₁ - s₀ : ℝ) : ℂ) + (s₀ : ℂ)) * (Real.log 2 : ℂ) =
          (((j : ℝ) * s_a : ℝ) : ℂ) * (Real.log 2 : ℂ) := by
        dsimp [s_a]; push_cast; ring
      rw [hcoef, one_mul, hexp2, Complex.exp_add,
        exp_mul_log_eq_rpow _ (by norm_num : (0 : ℝ) < 2),
        show (Real.log (v j) : ℂ) = (1 : ℝ) * (Real.log (v j) : ℂ) by simp,
        exp_mul_log_eq_rpow 1 (hv_pos j hxj), Real.rpow_one]
      push_cast; ring
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hS0 _)] at hgα
  exact hgα

lemma calderon_weighted_eq {r₀ r₁ s₀ s₁ α : ℝ}
    (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ ≤ 1) (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x : ℤ → ℂ) :
    calderonNorm (weightedSeqNorm r₀ s₀) (weightedSeqNorm r₁ s₁) α x =
      weightedSeqNorm ((1 - α) * r₀ + α * r₁) ((1 - α) * s₀ + α * s₁) x :=
  le_antisymm
    (calderonNorm_le_weightedSeqNorm hr₀0 hr₀1 hr₁0 hr₁1 hα0 hα1 x)
    (weightedSeqNorm_le_calderonNorm hr₀0 hr₀1 hr₁0 hr₁1 hα0 hα1 x)

/-! ### Part (2): Real K-method equivalence -/

lemma weightedSeqNorm_le_realInterpNorm {r_p θ r_q : ℝ}
    (hrp0 : 0 ≤ r_p) (hrq0 : 0 ≤ r_q) (x : ℤ → ℂ) :
    weightedSeqNorm r_q θ x ≤
      realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ r_q x := by
  have hK : ∀ j : ℤ, ENNReal.ofReal ‖x j‖ ≤
      peetreK (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) ((2 : ℝ) ^ (-j)) x := by
    intro j
    refine le_sInf ?_
    rintro v ⟨x₀, x₁, hx, rfl⟩
    have h0 : ENNReal.ofReal ‖x₀ j‖ ≤ weightedSeqNorm r_p 0 x₀ := by
      have := ofReal_mul_two_rpow_le_weightedSeqNorm hrp0 0 x₀ j
      simpa using this
    have h1 : ENNReal.ofReal ‖x₁ j‖ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-j)) * weightedSeqNorm r_p 1 x₁ := by
      have := ofReal_mul_two_rpow_le_weightedSeqNorm hrp0 1 x₁ j
      simp only [mul_one, Real.rpow_intCast] at this
      calc ENNReal.ofReal ‖x₁ j‖
          = ENNReal.ofReal ((2 : ℝ) ^ (-j) * (‖x₁ j‖ * (2 : ℝ) ^ j)) := by
            congr 1; rw [zpow_neg]; field_simp [(zpow_pos (by norm_num : (0 : ℝ) < 2) j).ne']
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-j)) * ENNReal.ofReal (‖x₁ j‖ * (2 : ℝ) ^ j) :=
            ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _)
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-j)) * weightedSeqNorm r_p 1 x₁ :=
            mul_le_mul_right this _
    calc ENNReal.ofReal ‖x j‖
        ≤ ENNReal.ofReal (‖x₀ j‖ + ‖x₁ j‖) := by
          rw [hx j]; exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      _ = ENNReal.ofReal ‖x₀ j‖ + ENNReal.ofReal ‖x₁ j‖ :=
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
      _ ≤ weightedSeqNorm r_p 0 x₀ +
            ENNReal.ofReal ((2 : ℝ) ^ (-j)) * weightedSeqNorm r_p 1 x₁ :=
          add_le_add h0 h1
  have hterm : ∀ j : ℤ,
      ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * θ)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-((-j : ℤ) : ℝ) * θ)) *
        peetreK (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) ((2 : ℝ) ^ (-j)) x := by
    intro j
    rw [mul_comm ‖x j‖, ENNReal.ofReal_mul (two_rpow_nonneg _)]
    have heq : (j : ℝ) * θ = -((-j : ℤ) : ℝ) * θ := by push_cast; ring
    rw [heq]
    exact mul_le_mul_right (hK j) _
  by_cases h : r_q = 0
  · subst h
    simp only [weightedSeqNorm, realInterpNorm, ↓reduceIte]
    refine iSup_le fun j => (hterm j).trans ?_
    exact le_iSup (fun n : ℤ => ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
      peetreK (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) ((2 : ℝ) ^ n) x) (-j)
  · have hpos : 0 < r_q := lt_of_le_of_ne hrq0 (Ne.symm h)
    simp only [weightedSeqNorm, realInterpNorm, h, ↓reduceIte]
    refine ENNReal.rpow_le_rpow ?_ hpos.le
    calc ∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * θ)) ^ (1 / r_q))
        = ∑' j : ℤ, (ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * θ))) ^ (1 / r_q) := by
          refine tsum_congr fun j => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))
            (by positivity)]
      _ ≤ ∑' j : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (-((-j : ℤ) : ℝ) * θ)) *
            peetreK (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) ((2 : ℝ) ^ (-j)) x) ^ (1 / r_q) :=
          ENNReal.tsum_le_tsum fun j => ENNReal.rpow_le_rpow (hterm j) (by positivity)
      _ = ∑' n : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
            peetreK (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) ((2 : ℝ) ^ n) x) ^ (1 / r_q) :=
          Equiv.tsum_eq (Equiv.neg ℤ) (fun n => (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
            peetreK (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) ((2 : ℝ) ^ n) x) ^ (1 / r_q))

lemma realInterpNorm_le_weightedSeqNorm {r_p θ r_q : ℝ}
    (hrp0 : 0 ≤ r_p) (hrp1 : r_p ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hrq0 : 0 ≤ r_q) (hrq1 : r_q ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℤ → ℂ,
      realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ r_q x ≤
        ENNReal.ofReal C * weightedSeqNorm r_q θ x := by
  let w : ℤ → ENNReal := fun k =>
    ENNReal.ofReal (min ((2 : ℝ) ^ (-(k : ℝ) * θ)) ((2 : ℝ) ^ ((k : ℝ) * (1 - θ))))
  set C : ℝ := (1 - (2 : ℝ) ^ (-θ))⁻¹ + (1 - (2 : ℝ) ^ (-(1 - θ)))⁻¹
  have hq1_lt : (2 : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq2_lt : (2 : ℝ) ^ (-(1 - θ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hCpos : 0 < C := add_pos (inv_pos.mpr (sub_pos.mpr hq1_lt)) (inv_pos.mpr (sub_pos.mpr hq2_lt))
  have hW_le : ∑' k : ℤ, w k ≤ ENNReal.ofReal C := by
    have hsplit : ∑' k : ℤ, w k =
        (∑' m : ℕ, w (m : ℤ)) + ∑' m : ℕ, w (-((m : ℤ) + 1)) :=
      tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable
    have h1 : ∑' m : ℕ, w (m : ℤ) ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-θ))⁻¹) := by
      calc ∑' m : ℕ, w (m : ℤ)
          ≤ ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-θ)) ^ m) := by
            refine ENNReal.tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal ?_
            refine (min_le_left _ _).trans_eq ?_
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; push_cast; ring
        _ = ENNReal.ofReal (∑' m : ℕ, ((2 : ℝ) ^ (-θ)) ^ m) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun m => pow_nonneg (two_rpow_nonneg _) _)
              (summable_geometric_of_lt_one (two_rpow_nonneg _) hq1_lt)]
        _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-θ))⁻¹) := by
            rw [tsum_geometric_of_lt_one (two_rpow_nonneg _) hq1_lt]
    have h2 : ∑' m : ℕ, w (-((m : ℤ) + 1)) ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(1 - θ)))⁻¹) := by
      calc ∑' m : ℕ, w (-((m : ℤ) + 1))
          ≤ ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(1 - θ))) ^ m) := by
            refine ENNReal.tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal ?_
            refine (min_le_right _ _).trans ?_
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by push_cast; nlinarith)
        _ = ENNReal.ofReal (∑' m : ℕ, ((2 : ℝ) ^ (-(1 - θ))) ^ m) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun m => pow_nonneg (two_rpow_nonneg _) _)
              (summable_geometric_of_lt_one (two_rpow_nonneg _) hq2_lt)]
        _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(1 - θ)))⁻¹) := by
            rw [tsum_geometric_of_lt_one (two_rpow_nonneg _) hq2_lt]
    rw [hsplit, ENNReal.ofReal_add (inv_nonneg.mpr (sub_nonneg.mpr hq1_lt.le))
      (inv_nonneg.mpr (sub_nonneg.mpr hq2_lt.le))]
    exact add_le_add h1 h2
  refine ⟨C, hCpos, fun x => ?_⟩
  let a : ℤ → ENNReal := fun j => ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * θ))
  have hK_le : ∀ n : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
        peetreK (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) ((2 : ℝ) ^ n) x ≤
      ∑' k : ℤ, w k * a (k - n) := by
    intro n
    let x₀ : ℤ → ℂ := fun j => if -n ≤ j then x j else 0
    let x₁ : ℤ → ℂ := fun j => if j < -n then x j else 0
    have hx_split : ∀ j : ℤ, x j = x₀ j + x₁ j := fun j => by
      dsimp [x₀, x₁]
      by_cases h : -n ≤ j
      · have h' : ¬ j < -n := not_lt.mpr h; simp [h, h']
      · have h' : j < -n := lt_of_not_ge h; simp [h, h']
    have hK_mem : peetreK (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) ((2 : ℝ) ^ n) x ≤
        weightedSeqNorm 1 0 x₀ + ENNReal.ofReal ((2 : ℝ) ^ n) * weightedSeqNorm 1 1 x₁ := by
      calc peetreK (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) ((2 : ℝ) ^ n) x
          ≤ weightedSeqNorm r_p 0 x₀ + ENNReal.ofReal ((2 : ℝ) ^ n) * weightedSeqNorm r_p 1 x₁ :=
            sInf_le ⟨x₀, x₁, hx_split, rfl⟩
        _ ≤ weightedSeqNorm 1 0 x₀ + ENNReal.ofReal ((2 : ℝ) ^ n) * weightedSeqNorm 1 1 x₁ :=
            add_le_add (weightedSeqNorm_mono_r hrp0 hrp1 0 x₀)
              (mul_le_mul_right (weightedSeqNorm_mono_r hrp0 hrp1 1 x₁) _)
    have hsum_eq : weightedSeqNorm 1 0 x₀ + ENNReal.ofReal ((2 : ℝ) ^ n) * weightedSeqNorm 1 1 x₁ =
        ∑' j : ℤ, ENNReal.ofReal (‖x j‖ * min 1 ((2 : ℝ) ^ (n + j))) := by
      rw [weightedSeqNorm_eq_tsum one_ne_zero, weightedSeqNorm_eq_tsum one_ne_zero]
      simp only [div_one, Real.rpow_one, ENNReal.rpow_one, mul_zero, Real.rpow_zero, mul_one]
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine tsum_congr fun j => ?_
      by_cases h : -n ≤ j
      · have h' : ¬ j < -n := not_lt.mpr h
        have hpos : 0 ≤ n + j := by linarith
        have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (n + j) := one_le_zpow₀ (by norm_num) hpos
        simp [x₀, x₁, h, h', min_eq_left hge]
      · have h' : j < -n := lt_of_not_ge h
        have hneg : n + j ≤ 0 := by linarith
        have hle : (2 : ℝ) ^ (n + j) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hneg
        simp only [x₀, x₁, h, h', ↓reduceIte, norm_zero, ENNReal.ofReal_zero, zero_add,
          min_eq_right hle, Real.rpow_intCast]
        rw [← ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _)]
        congr 1; rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    calc ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
            peetreK (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) ((2 : ℝ) ^ n) x
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
            ∑' j : ℤ, ENNReal.ofReal (‖x j‖ * min 1 ((2 : ℝ) ^ (n + j))) := by
          rw [← hsum_eq]; exact mul_le_mul_right hK_mem _
      _ = ∑' j : ℤ, w (n + j) * a j := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun j => ?_
          dsimp [w, a]
          rw [← ENNReal.ofReal_mul (two_rpow_nonneg _),
            ← ENNReal.ofReal_mul (le_min (two_rpow_nonneg _) (two_rpow_nonneg _))]
          congr 1
          have h1 : (2 : ℝ) ^ (-(n : ℝ) * θ) * 1 =
              (2 : ℝ) ^ (-(((n + j : ℤ) : ℝ)) * θ) * (2 : ℝ) ^ ((j : ℝ) * θ) := by
            rw [mul_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          have h2 : (2 : ℝ) ^ (-(n : ℝ) * θ) * (2 : ℝ) ^ (n + j) =
              (2 : ℝ) ^ (((n + j : ℤ) : ℝ) * (1 - θ)) * (2 : ℝ) ^ ((j : ℝ) * θ) := by
            rw [← Real.rpow_intCast (2 : ℝ) (n + j),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          rw [mul_left_comm, mul_min_of_nonneg _ _ (two_rpow_nonneg _), h1, h2,
            ← min_mul_of_nonneg _ _ (two_rpow_nonneg _)]
          ring
      _ = ∑' k : ℤ, w k * a (k - n) := by
          refine (tsum_congr fun j => ?_).trans
            (Equiv.tsum_eq (Equiv.addLeft n) (fun k => w k * a (k - n)))
          simp [Equiv.addLeft]
  by_cases h : r_q = 0
  · subst h
    simp only [realInterpNorm, weightedSeqNorm, ↓reduceIte]
    refine iSup_le fun n => (hK_le n).trans ?_
    calc ∑' k : ℤ, w k * a (k - n)
        ≤ ∑' k : ℤ, w k * (⨆ j : ℤ, a j) :=
          ENNReal.tsum_le_tsum fun k => mul_le_mul_right (le_iSup a (k - n)) _
      _ = (∑' k : ℤ, w k) * (⨆ j : ℤ, a j) := ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal C * (⨆ j : ℤ, a j) := mul_le_mul_left hW_le _
  · have hpos : 0 < r_q := lt_of_le_of_ne hrq0 (Ne.symm h)
    set q := 1 / r_q
    have hq_ge : 1 ≤ q := one_le_one_div hpos hrq1
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge
    have hq_inv : q⁻¹ = r_q := one_div_one_div r_q |> fun he => by rwa [one_div] at he
    have hpoint : ∀ n : ℤ,
        (∑' k : ℤ, w k * a (k - n)) ^ q ≤
          (∑' k : ℤ, w k) ^ ((1 - r_q) * q) * ∑' k : ℤ, w k * a (k - n) ^ q := by
      intro n
      have htsum_le : ∑' k : ℤ, w k * a (k - n) ≤
          (∑' k : ℤ, w k) ^ (1 - r_q) * (∑' k : ℤ, w k * a (k - n) ^ q) ^ r_q := by
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun F => ?_
        have hF := ENNReal.inner_le_weight_mul_Lp_of_nonneg F hq_ge w (fun k => a (k - n))
        rw [hq_inv] at hF
        exact hF.trans (mul_le_mul'
          (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum F) (by linarith))
          (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum F) hpos.le))
      calc (∑' k : ℤ, w k * a (k - n)) ^ q
          ≤ ((∑' k : ℤ, w k) ^ (1 - r_q) * (∑' k : ℤ, w k * a (k - n) ^ q) ^ r_q) ^ q :=
            ENNReal.rpow_le_rpow htsum_le hq_pos.le
        _ = (∑' k : ℤ, w k) ^ ((1 - r_q) * q) * ∑' k : ℤ, w k * a (k - n) ^ q := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              mul_one_div_cancel hpos.ne', ENNReal.rpow_one]
    have hsum_pow : ∑' n : ℤ, (∑' k : ℤ, w k * a (k - n)) ^ q ≤
        (∑' k : ℤ, w k) ^ q * ∑' j : ℤ, a j ^ q := by
      calc ∑' n : ℤ, (∑' k : ℤ, w k * a (k - n)) ^ q
          ≤ ∑' n : ℤ, (∑' k : ℤ, w k) ^ ((1 - r_q) * q) * ∑' k : ℤ, w k * a (k - n) ^ q :=
            ENNReal.tsum_le_tsum hpoint
        _ = (∑' k : ℤ, w k) ^ ((1 - r_q) * q) * ∑' n : ℤ, ∑' k : ℤ, w k * a (k - n) ^ q :=
            ENNReal.tsum_mul_left
        _ = (∑' k : ℤ, w k) ^ ((1 - r_q) * q) * ∑' k : ℤ, ∑' n : ℤ, w k * a (k - n) ^ q := by
            rw [ENNReal.tsum_comm]
        _ = (∑' k : ℤ, w k) ^ ((1 - r_q) * q) * ∑' k : ℤ, w k * ∑' j : ℤ, a j ^ q := by
            congr 1; refine tsum_congr fun k => ?_
            rw [ENNReal.tsum_mul_left]
            congr 1
            exact Equiv.tsum_eq (Equiv.subLeft k) (fun j => a j ^ q)
        _ = (∑' k : ℤ, w k) ^ ((1 - r_q) * q) * ((∑' k : ℤ, w k) * ∑' j : ℤ, a j ^ q) := by
            rw [ENNReal.tsum_mul_right]
        _ = ((∑' k : ℤ, w k) ^ ((1 - r_q) * q) * (∑' k : ℤ, w k) ^ (1 : ℝ)) * ∑' j : ℤ, a j ^ q := by
            rw [ENNReal.rpow_one, mul_assoc]
        _ = (∑' k : ℤ, w k) ^ q * ∑' j : ℤ, a j ^ q := by
            congr 1
            rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg (by linarith) hq_pos.le) zero_le_one]
            congr 1; dsimp [q]; field_simp [hpos.ne']; ring
    simp only [realInterpNorm, weightedSeqNorm, h, ↓reduceIte]
    have hnorm_eq : ∑' j : ℤ, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * θ)) ^ (1 / r_q)) =
        ∑' j : ℤ, a j ^ q := by
      refine tsum_congr fun j => ?_
      dsimp [a, q]
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (norm_nonneg _) (two_rpow_nonneg _))
        (by positivity)]
    rw [hnorm_eq]
    calc (∑' n : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
            peetreK (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) ((2 : ℝ) ^ n) x) ^ q) ^ r_q
        ≤ (∑' n : ℤ, (∑' k : ℤ, w k * a (k - n)) ^ q) ^ r_q :=
          ENNReal.rpow_le_rpow
            (ENNReal.tsum_le_tsum fun n => ENNReal.rpow_le_rpow (hK_le n) hq_pos.le) hpos.le
      _ ≤ ((∑' k : ℤ, w k) ^ q * ∑' j : ℤ, a j ^ q) ^ r_q :=
          ENNReal.rpow_le_rpow hsum_pow hpos.le
      _ = (∑' k : ℤ, w k) * (∑' j : ℤ, a j ^ q) ^ r_q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel h, ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal C * (∑' j : ℤ, a j ^ q) ^ r_q := mul_le_mul_left hW_le _

/-! ### Part (3): Functoriality of Calderón norm -/

lemma calderonNorm_mono_mul {N₀ N₁ N₀' N₁' : (ℤ → ℂ) → ENNReal} {α c : ℝ} (hc : 0 < c)
    (h0 : ∀ y, N₀ y ≤ ENNReal.ofReal c * N₀' y)
    (h1 : ∀ y, N₁ y ≤ ENNReal.ofReal c * N₁' y) (x : ℤ → ℂ) :
    calderonNorm N₀ N₁ α x ≤ ENNReal.ofReal c * calderonNorm N₀' N₁' α x := by
  have hinv : ENNReal.ofReal c⁻¹ * calderonNorm N₀ N₁ α x ≤ calderonNorm N₀' N₁' α x := by
    refine le_sInf ?_
    rintro M ⟨f, hfd, hfb, hf0, hf1, hfa⟩
    have hM : calderonNorm N₀ N₁ α x ≤ ENNReal.ofReal c * M :=
      sInf_le ⟨f, hfd, hfb, fun t => (h0 _).trans (mul_le_mul_right (hf0 t) _),
        fun t => (h1 _).trans (mul_le_mul_right (hf1 t) _), hfa⟩
    calc ENNReal.ofReal c⁻¹ * calderonNorm N₀ N₁ α x
        ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * M) := mul_le_mul_right hM _
      _ = M := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
            inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
  calc calderonNorm N₀ N₁ α x
      = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * calderonNorm N₀ N₁ α x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c * calderonNorm N₀' N₁' α x := mul_le_mul_right hinv _

/-! ### Part (4): Non-equivalence of distinct weighted dyadic ℓ^{1/r} norms -/

lemma weightedSeqNorm_indicator {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let x : ℤ → ℂ := fun j =>
      if 0 ≤ j ∧ j < (N : ℤ) then (((2 : ℝ) ^ (-(j : ℝ) * s) : ℝ) : ℂ) else 0
    weightedSeqNorm r s x = (N : ENNReal) ^ r := by
  intro x
  have hval : ∀ j : ℤ,
      ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s) = if 0 ≤ j ∧ j < (N : ℤ) then 1 else 0 := by
    intro j
    by_cases hj : 0 ≤ j ∧ j < (N : ℤ)
    · simp only [hj, and_self, ↓reduceIte]
      dsimp [x]
      simp only [hj, and_self, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (two_rpow_nonneg _)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have : -(j : ℝ) * s + (j : ℝ) * s = 0 := by ring
      rw [this, Real.rpow_zero]
    · simp [x, hj]
  by_cases h : r = 0
  · subst h
    rw [weightedSeqNorm_eq_iSup, ENNReal.rpow_zero]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun j => ?_
      rw [hval j]; split_ifs <;> simp
    · have h0 : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < (N : ℤ) := ⟨le_rfl, by exact_mod_cast hN⟩
      have hle := le_iSup (fun j : ℤ => ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s))) 0
      rw [hval 0] at hle
      have hNpos : 0 < N := hN
      simpa [h0, hNpos] using hle
  · have hpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h)
    rw [weightedSeqNorm_eq_tsum h]
    let S : Finset ℤ := Finset.Ico 0 (N : ℤ)
    have hsupp : ∀ j : ℤ, j ∉ S →
        ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r)) = 0 := by
      intro j hj
      rw [hval j]
      have hnot : ¬ (0 ≤ j ∧ j < (N : ℤ)) := by simpa [S] using hj
      have hne : (1 / r) ≠ 0 := by positivity
      simp only [hnot, ↓reduceIte, Real.zero_rpow hne, ENNReal.ofReal_zero]
    rw [tsum_eq_sum hsupp]
    have hsum : ∑ j ∈ S, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r)) =
        (N : ENNReal) := by
      calc ∑ j ∈ S, ENNReal.ofReal ((‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s)) ^ (1 / r))
          = ∑ _j ∈ S, (1 : ENNReal) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hmem : 0 ≤ j ∧ j < (N : ℤ) := by simpa [S] using hj
            rw [hval j]; simp [hmem]
        _ = (S.card : ENNReal) := by simp
        _ = (N : ENNReal) := by simp [S]
    rw [hsum]

lemma weightedSeqNorm_not_equiv {r₁ r₂ s : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1) (hne : r₁ ≠ r₂) :
    ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
      ENNReal.ofReal c₁ * weightedSeqNorm r₁ s x ≤ weightedSeqNorm r₂ s x ∧
      weightedSeqNorm r₂ s x ≤ ENNReal.ofReal c₂ * weightedSeqNorm r₁ s x := by
  rintro ⟨c₁, c₂, hc₁, hc₂, h⟩
  have contra : ∀ {a b C : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a < b → 0 < C →
      (∀ N : ℕ, 1 ≤ N → ((N : ℝ) ^ b) ≤ C * ((N : ℝ) ^ a)) → False := by
    intro a b C ha0 ha1 hb0 hb1 hab hC hbound
    have hba : 0 < b - a := sub_pos.mpr hab
    have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (b - a)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hba).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN1, hNbig⟩ :=
      ((Filter.eventually_ge_atTop 1).and (ht.eventually_gt_atTop C)).exists
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hbN := hbound N hN1
    have hdiv : (N : ℝ) ^ (b - a) ≤ C := by
      rw [Real.rpow_sub hNpos, div_le_iff₀ (Real.rpow_pos_of_pos hNpos a)]
      exact hbN
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine contra hr₁0 hr₁1 hr₂0 hr₂1 hlt hc₂ fun N hN => ?_
    let x : ℤ → ℂ := fun j =>
      if 0 ≤ j ∧ j < (N : ℤ) then (((2 : ℝ) ^ (-(j : ℝ) * s) : ℝ) : ℂ) else 0
    have hle := (h x).2
    rw [weightedSeqNorm_indicator hr₂0 hr₂1 s hN, weightedSeqNorm_indicator hr₁0 hr₁1 s hN] at hle
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [show (N : ENNReal) = ENNReal.ofReal (N : ℝ) by simp,
      ENNReal.ofReal_rpow_of_nonneg hN0 hr₂0,
      ENNReal.ofReal_rpow_of_nonneg hN0 hr₁0,
      ← ENNReal.ofReal_mul hc₂.le] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₂.le (Real.rpow_nonneg hN0 _))).mp hle
  · refine contra hr₂0 hr₂1 hr₁0 hr₁1 hgt (inv_pos.mpr hc₁) fun N hN => ?_
    let x : ℤ → ℂ := fun j =>
      if 0 ≤ j ∧ j < (N : ℤ) then (((2 : ℝ) ^ (-(j : ℝ) * s) : ℝ) : ℂ) else 0
    have hle := (h x).1
    rw [weightedSeqNorm_indicator hr₂0 hr₂1 s hN, weightedSeqNorm_indicator hr₁0 hr₁1 s hN] at hle
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [show (N : ENNReal) = ENNReal.ofReal (N : ℝ) by simp,
      ENNReal.ofReal_rpow_of_nonneg hN0 hr₁0,
      ENNReal.ofReal_rpow_of_nonneg hN0 hr₂0,
      ← ENNReal.ofReal_mul hc₁.le] at hle
    have hr := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hN0 _)).mp hle
    have hmul := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hc₁.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at hmul
    exact hmul

end Helpers

end OMA.P_mo_509459

theorem OMA.solution : type_of% @OMA.S_mo_509459.main := by
  have h1 : ∀ (r₀ r₁ s₀ s₁ α : ℝ), 0 ≤ r₀ → r₀ ≤ 1 → 0 ≤ r₁ → r₁ ≤ 1 → 0 < α → α < 1 →
      ∀ x : ℤ → ℂ,
        calderonNorm (weightedSeqNorm r₀ s₀) (weightedSeqNorm r₁ s₁) α x =
          weightedSeqNorm ((1 - α) * r₀ + α * r₁) ((1 - α) * s₀ + α * s₁) x :=
    fun _ _ _ _ _ hr₀0 hr₀1 hr₁0 hr₁1 hα0 hα1 x =>
      OMA.P_mo_509459.calderon_weighted_eq hr₀0 hr₀1 hr₁0 hr₁1 hα0 hα1 x
  have h2 : ∀ (r_p θ r_q : ℝ), 0 ≤ r_p → r_p ≤ 1 → 0 < θ → θ < 1 → 0 ≤ r_q → r_q ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℤ → ℂ,
        weightedSeqNorm r_q θ x ≤
          realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ r_q x ∧
        realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ r_q x ≤
          ENNReal.ofReal C * weightedSeqNorm r_q θ x := by
    intro r_p θ r_q hrp0 hrp1 hθ0 hθ1 hrq0 hrq1
    obtain ⟨C, hC, hup⟩ := OMA.P_mo_509459.realInterpNorm_le_weightedSeqNorm hrp0 hrp1 hθ0 hθ1 hrq0 hrq1
    exact ⟨C, hC, fun x => ⟨OMA.P_mo_509459.weightedSeqNorm_le_realInterpNorm hrp0 hrq0 x, hup x⟩⟩
  have h3a : ∀ (r_p θ₀ θ₁ α r₀ : ℝ), 0 ≤ r_p → r_p ≤ 1 → 0 < θ₀ → θ₀ < 1 → 0 < θ₁ → θ₁ < 1 →
      0 < α → α < 1 → 0 < r₀ → r₀ ≤ 1 →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
        ENNReal.ofReal c₁ *
            weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x ≤
          calderonNorm
            (realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₀ r₀)
            (calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁) α x ∧
        calderonNorm
            (realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₀ r₀)
            (calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁) α x ≤
          ENNReal.ofReal c₂ *
            weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x := by
    intro r_p θ₀ θ₁ α r₀ hrp0 hrp1 hθ₀0 hθ₀1 hθ₁0 hθ₁1 hα0 hα1 hr₀0 hr₀1
    obtain ⟨C₀, hC₀, hK₀⟩ := h2 r_p θ₀ r₀ hrp0 hrp1 hθ₀0 hθ₀1 hr₀0.le hr₀1
    have hcal1 : ∀ y, calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁ y =
        weightedSeqNorm r_p θ₁ y := by
      intro y
      have := h1 r_p r_p 0 1 θ₁ hrp0 hrp1 hrp0 hrp1 hθ₁0 hθ₁1 y
      simpa [show (1 - θ₁) * r_p + θ₁ * r_p = r_p by ring,
        show (1 - θ₁) * 0 + θ₁ * 1 = θ₁ by ring] using this
    set M := max C₀ 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨1, M, zero_lt_one, hMpos, fun x => ⟨?_, ?_⟩⟩
    · have hlow := OMA.P_mo_509459.calderonNorm_mono_mul (α := α) zero_lt_one
        (N₀ := weightedSeqNorm r₀ θ₀)
        (N₁ := weightedSeqNorm r_p θ₁)
        (N₀' := realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₀ r₀)
        (N₁' := calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁)
        (fun y => by simpa using (hK₀ y).1)
        (fun y => by simp [hcal1 y]) x
      simpa [h1 r₀ r_p θ₀ θ₁ α hr₀0.le hr₀1 hrp0 hrp1 hα0 hα1 x] using hlow
    · have hhi := OMA.P_mo_509459.calderonNorm_mono_mul (α := α) hMpos
        (N₀ := realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₀ r₀)
        (N₁ := calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁)
        (N₀' := weightedSeqNorm r₀ θ₀)
        (N₁' := weightedSeqNorm r_p θ₁)
        (fun y => (hK₀ y).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _))
        (fun y => by
          rw [hcal1 y]
          calc weightedSeqNorm r_p θ₁ y = 1 * weightedSeqNorm r_p θ₁ y := (one_mul _).symm
            _ ≤ ENNReal.ofReal M * weightedSeqNorm r_p θ₁ y :=
                mul_le_mul_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)) _) x
      rwa [h1 r₀ r_p θ₀ θ₁ α hr₀0.le hr₀1 hrp0 hrp1 hα0 hα1 x] at hhi
  have h3 : ∀ (r_p θ₀ θ₁ α r₀ : ℝ), 0 ≤ r_p → r_p ≤ 1 → 0 < θ₀ → θ₀ < 1 → 0 < θ₁ → θ₁ < 1 →
      0 < α → α < 1 → 0 < r₀ → r₀ ≤ 1 →
      let E₀ := weightedSeqNorm r_p 0
      let E₁ := weightedSeqNorm r_p 1
      let θa := (1 - α) * θ₀ + α * θ₁
      let r_a := (1 - α) * r₀ + α * r_p
      let r_lo := (1 - α) * r₀ + α
      let r_hi := (1 - α) * r₀
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
        ENNReal.ofReal c₁ * weightedSeqNorm r_a θa x ≤
          calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ∧
        calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ≤
          ENNReal.ofReal c₂ * weightedSeqNorm r_a θa x) ∧
      (∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ x : ℤ → ℂ,
        ENNReal.ofReal d₁ * realInterpNorm E₀ E₁ θa r_hi x ≤
          calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ∧
        calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ≤
          ENNReal.ofReal d₂ * realInterpNorm E₀ E₁ θa r_lo x) := by
    intro r_p θ₀ θ₁ α r₀ hrp0 hrp1 hθ₀0 hθ₀1 hθ₁0 hθ₁1 hα0 hα1 hr₀0 hr₀1
    have hmain3 := h3a r_p θ₀ θ₁ α r₀ hrp0 hrp1 hθ₀0 hθ₀1 hθ₁0 hθ₁1 hα0 hα1 hr₀0 hr₀1
    refine ⟨hmain3, ?_⟩
    obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := hmain3
    have hθa0 : 0 < (1 - α) * θ₀ + α * θ₁ := by nlinarith
    have hθa1 : (1 - α) * θ₀ + α * θ₁ < 1 := by nlinarith
    have hrhi0 : 0 ≤ (1 - α) * r₀ := by nlinarith
    have hrhi1 : (1 - α) * r₀ ≤ 1 := by nlinarith
    have hrlo0 : 0 ≤ (1 - α) * r₀ + α := by nlinarith
    have hrlo1 : (1 - α) * r₀ + α ≤ 1 := by nlinarith
    obtain ⟨Chi, hChi, hKhi⟩ := h2 r_p ((1 - α) * θ₀ + α * θ₁) ((1 - α) * r₀)
      hrp0 hrp1 hθa0 hθa1 hrhi0 hrhi1
    obtain ⟨Clo, hClo, hKlo⟩ := h2 r_p ((1 - α) * θ₀ + α * θ₁) ((1 - α) * r₀ + α)
      hrp0 hrp1 hθa0 hθa1 hrlo0 hrlo1
    refine ⟨c₁ / Chi, c₂, div_pos hc₁ hChi, hc₂, fun x => ⟨?_, ?_⟩⟩
    · calc ENNReal.ofReal (c₁ / Chi) *
              realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1)
                ((1 - α) * θ₀ + α * θ₁) ((1 - α) * r₀) x
          ≤ ENNReal.ofReal (c₁ / Chi) * (ENNReal.ofReal Chi *
              weightedSeqNorm ((1 - α) * r₀) ((1 - α) * θ₀ + α * θ₁) x) :=
            mul_le_mul_right (hKhi x).2 _
        _ = ENNReal.ofReal c₁ * weightedSeqNorm ((1 - α) * r₀) ((1 - α) * θ₀ + α * θ₁) x := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (div_pos hc₁ hChi).le, div_mul_cancel₀ _ hChi.ne']
        _ ≤ ENNReal.ofReal c₁ *
              weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x :=
            mul_le_mul_right (OMA.P_mo_509459.weightedSeqNorm_mono_r hrhi0 (by nlinarith) _ x) _
        _ ≤ calderonNorm
              (realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₀ r₀)
              (calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁) α x := (hc x).1
    · calc calderonNorm
              (realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₀ r₀)
              (calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁) α x
          ≤ ENNReal.ofReal c₂ *
              weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x := (hc x).2
        _ ≤ ENNReal.ofReal c₂ *
              weightedSeqNorm ((1 - α) * r₀ + α) ((1 - α) * θ₀ + α * θ₁) x :=
            mul_le_mul_right (OMA.P_mo_509459.weightedSeqNorm_mono_r (by nlinarith) (by nlinarith) _ x) _
        _ ≤ ENNReal.ofReal c₂ *
              realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1)
                ((1 - α) * θ₀ + α * θ₁) ((1 - α) * r₀ + α) x :=
            mul_le_mul_right (hKlo x).1 _
  have h4 : ∀ (θ₀ θ₁ α r₀ : ℝ), 0 < θ₀ → θ₀ < 1 → 0 < θ₁ → θ₁ < 1 →
      0 < α → α < 1 → 0 < r₀ → r₀ ≤ 1 →
      let θa := (1 - α) * θ₀ + α * θ₁
      (∀ r_p : ℝ, 0 ≤ r_p → r_p ≤ 1 → r_p ≠ r₀ →
        let E₀ := weightedSeqNorm r_p 0
        let E₁ := weightedSeqNorm r_p 1
        ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
          ENNReal.ofReal c₁ * realInterpNorm E₀ E₁ θa r₀ x ≤
            calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ∧
          calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ≤
            ENNReal.ofReal c₂ * realInterpNorm E₀ E₁ θa r₀ x) ∧
      ¬ ∃ r_star : ℝ, 0 ≤ r_star ∧ r_star ≤ 1 ∧
        ∀ r_p : ℝ, 0 ≤ r_p → r_p ≤ 1 →
          let E₀ := weightedSeqNorm r_p 0
          let E₁ := weightedSeqNorm r_p 1
          ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
            ENNReal.ofReal c₁ * realInterpNorm E₀ E₁ θa r_star x ≤
              calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ∧
            calderonNorm (realInterpNorm E₀ E₁ θ₀ r₀) (calderonNorm E₀ E₁ θ₁) α x ≤
              ENNReal.ofReal c₂ * realInterpNorm E₀ E₁ θa r_star x := by
    intro θ₀ θ₁ α r₀ hθ₀0 hθ₀1 hθ₁0 hθ₁1 hα0 hα1 hr₀0 hr₀1
    have hθa0 : 0 < (1 - α) * θ₀ + α * θ₁ := by nlinarith
    have hθa1 : (1 - α) * θ₀ + α * θ₁ < 1 := by nlinarith
    have heq_r : ∀ (r_p r_s : ℝ), 0 ≤ r_p → r_p ≤ 1 → 0 ≤ r_s → r_s ≤ 1 →
        (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
          ENNReal.ofReal c₁ *
              realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1)
                ((1 - α) * θ₀ + α * θ₁) r_s x ≤
            calderonNorm
              (realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₀ r₀)
              (calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁) α x ∧
          calderonNorm
              (realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₀ r₀)
              (calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁) α x ≤
            ENNReal.ofReal c₂ *
              realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1)
                ((1 - α) * θ₀ + α * θ₁) r_s x) →
        r_s = (1 - α) * r₀ + α * r_p := by
      intro r_p r_s hrp0 hrp1 hrs0 hrs1 ⟨c₁, c₂, hc₁, hc₂, hc⟩
      by_contra hne
      obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := h3a r_p θ₀ θ₁ α r₀ hrp0 hrp1 hθ₀0 hθ₀1 hθ₁0 hθ₁1 hα0 hα1 hr₀0 hr₀1
      obtain ⟨Cs, hCs, hKs⟩ := h2 r_p ((1 - α) * θ₀ + α * θ₁) r_s hrp0 hrp1 hθa0 hθa1 hrs0 hrs1
      apply OMA.P_mo_509459.weightedSeqNorm_not_equiv
        (s := (1 - α) * θ₀ + α * θ₁) hrs0 hrs1 (by nlinarith) (by nlinarith) hne
      refine ⟨c₁ / a₂, c₂ * Cs / a₁, div_pos hc₁ ha₂, div_pos (mul_pos hc₂ hCs) ha₁,
        fun x => ⟨?_, ?_⟩⟩
      · calc ENNReal.ofReal (c₁ / a₂) * weightedSeqNorm r_s ((1 - α) * θ₀ + α * θ₁) x
            ≤ ENNReal.ofReal (c₁ / a₂) *
                realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1)
                  ((1 - α) * θ₀ + α * θ₁) r_s x := mul_le_mul_right (hKs x).1 _
          _ = ENNReal.ofReal a₂⁻¹ * (ENNReal.ofReal c₁ *
                realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1)
                  ((1 - α) * θ₀ + α * θ₁) r_s x) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha₂.le), div_eq_inv_mul]
          _ ≤ ENNReal.ofReal a₂⁻¹ *
                calderonNorm
                  (realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₀ r₀)
                  (calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁) α x :=
              mul_le_mul_right (hc x).1 _
          _ ≤ ENNReal.ofReal a₂⁻¹ * (ENNReal.ofReal a₂ *
                weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x) :=
              mul_le_mul_right (ha x).2 _
          _ = weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha₂.le),
                inv_mul_cancel₀ ha₂.ne', ENNReal.ofReal_one, one_mul]
      · calc weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x
            = ENNReal.ofReal a₁⁻¹ * (ENNReal.ofReal a₁ *
                weightedSeqNorm ((1 - α) * r₀ + α * r_p) ((1 - α) * θ₀ + α * θ₁) x) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha₁.le),
                inv_mul_cancel₀ ha₁.ne', ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal a₁⁻¹ *
                calderonNorm
                  (realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₀ r₀)
                  (calderonNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1) θ₁) α x :=
              mul_le_mul_right (ha x).1 _
          _ ≤ ENNReal.ofReal a₁⁻¹ * (ENNReal.ofReal c₂ *
                realInterpNorm (weightedSeqNorm r_p 0) (weightedSeqNorm r_p 1)
                  ((1 - α) * θ₀ + α * θ₁) r_s x) :=
              mul_le_mul_right (hc x).2 _
          _ ≤ ENNReal.ofReal a₁⁻¹ * (ENNReal.ofReal c₂ * (ENNReal.ofReal Cs *
                weightedSeqNorm r_s ((1 - α) * θ₀ + α * θ₁) x)) :=
              mul_le_mul_right (mul_le_mul_right (hKs x).2 _) _
          _ = ENNReal.ofReal (c₂ * Cs / a₁) * weightedSeqNorm r_s ((1 - α) * θ₀ + α * θ₁) x := by
              rw [← mul_assoc, ← mul_assoc,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr ha₁.le),
                ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr ha₁.le) hc₂.le)]
              congr 2; ring
    refine ⟨?_, ?_⟩
    · intro r_p hrp0 hrp1 hne
      dsimp only
      intro hex
      have := heq_r r_p r₀ hrp0 hrp1 hr₀0.le hr₀1 hex
      have : α * r_p = α * r₀ := by linarith
      exact hne (mul_left_cancel₀ hα0.ne' this)
    · rintro ⟨r_star, hrs0, hrs1, hall⟩
      have h0 := heq_r 0 r_star le_rfl zero_le_one hrs0 hrs1 (hall 0 le_rfl zero_le_one)
      have h1' := heq_r 1 r_star zero_le_one le_rfl hrs0 hrs1 (hall 1 zero_le_one le_rfl)
      linarith
  exact ⟨h1, h2, h3, h4⟩
