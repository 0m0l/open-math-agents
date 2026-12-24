import OMAStatements.S_mo_368471

open OMA.S_mo_368471

namespace OMA.S_mo_368471_proof

variable (p : ENNReal) [Fact (1 ≤ p)]

lemma mop_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (x : PiLp p (fun _ : Fin 2 => ℝ)) (i : Fin 2) :
    (mop p M x) i = (M.mulVec (WithLp.ofLp x)) i := rfl

lemma A_apply0 (x : PiLp p (fun _ : Fin 2 => ℝ)) :
    (mop p !![1, 1; 0, 0] x) 0 = x 0 + x 1 := by
  rw [mop_apply]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma A_apply1 (x : PiLp p (fun _ : Fin 2 => ℝ)) :
    (mop p !![1, 1; 0, 0] x) 1 = 0 := by
  rw [mop_apply]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma B_apply0 (x : PiLp p (fun _ : Fin 2 => ℝ)) :
    (mop p (Matrix.transpose !![1, 1; 0, 0]) x) 0 = x 0 := by
  rw [mop_apply]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma B_apply1 (x : PiLp p (fun _ : Fin 2 => ℝ)) :
    (mop p (Matrix.transpose !![1, 1; 0, 0]) x) 1 = x 0 := by
  rw [mop_apply]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma T_apply0 (x : PiLp p (fun _ : Fin 2 => ℝ)) (i : Fin 2) :
    ((mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0]) x) i = x 0 + x 1 := by
  show (mop p (Matrix.transpose !![1, 1; 0, 0]) (mop p !![1, 1; 0, 0] x)) i = _
  fin_cases i
  · simp [B_apply0, A_apply0]
  · simp [B_apply1, A_apply0]

noncomputable def T : PiLp p (fun _ : Fin 2 => ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 => ℝ) :=
  mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0]

lemma T_apply (x : PiLp p (fun _ : Fin 2 => ℝ)) (i : Fin 2) :
    (T p x) i = x 0 + x 1 := T_apply0 p x i

lemma T_comp (x : PiLp p (fun _ : Fin 2 => ℝ)) :
    T p x = mop p (Matrix.transpose !![1, 1; 0, 0]) (mop p !![1, 1; 0, 0] x) := rfl

omit [Fact (1 ≤ p)] in
lemma norm_vec (hq : 0 < p.toReal) (x : PiLp p (fun _ : Fin 2 => ℝ)) :
    ‖x‖ = (|x 0| ^ p.toReal + |x 1| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum hq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

lemma normAx (hq : 0 < p.toReal) (x : PiLp p (fun _ : Fin 2 => ℝ)) :
    ‖mop p !![1, 1; 0, 0] x‖ = |x 0 + x 1| := by
  rw [PiLp.norm_eq_sum hq, Fin.sum_univ_two, A_apply0, A_apply1]
  simp only [Real.norm_eq_abs, abs_zero]
  rw [Real.zero_rpow hq.ne', add_zero, one_div]
  exact Real.rpow_rpow_inv (abs_nonneg _) hq.ne'

lemma normBx (hq : 0 < p.toReal) (x : PiLp p (fun _ : Fin 2 => ℝ)) :
    ‖mop p (Matrix.transpose !![1, 1; 0, 0]) x‖ = 2 ^ (1 / p.toReal) * |x 0| := by
  rw [PiLp.norm_eq_sum hq, Fin.sum_univ_two, B_apply0, B_apply1]
  simp only [Real.norm_eq_abs]
  rw [← two_mul, Real.mul_rpow (by norm_num) (by positivity), one_div,
    Real.rpow_rpow_inv (abs_nonneg _) hq.ne']

lemma pm (a b q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    (fun _ => (2⁻¹ : ℝ)) ![a, b] (by intro i _; norm_num)
    (by simp) (by intro i _; fin_cases i <;> simpa) hq
  simp at h
  have e : (a + b) = 2 * (2⁻¹ * a + 2⁻¹ * b) := by ring
  rw [e, Real.mul_rpow (by norm_num) (by positivity), Real.rpow_sub (by norm_num), Real.rpow_one]
  have h2 : (0 : ℝ) < 2 ^ q := by positivity
  calc 2 ^ q * (2⁻¹ * a + 2⁻¹ * b) ^ q ≤ 2 ^ q * (2⁻¹ * a ^ q + 2⁻¹ * b ^ q) :=
        mul_le_mul_of_nonneg_left h h2.le
    _ = 2 ^ q / 2 * (a ^ q + b ^ q) := by ring

lemma normA_le (hq : 1 < p.toReal) :
    ‖mop p !![1, 1; 0, 0]‖ ≤ 2 ^ (1 - 1 / p.toReal) := by
  have hq0 : 0 < p.toReal := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [normAx p hq0, norm_vec p hq0]
  set q := p.toReal
  have h1 : |x 0 + x 1| ≤ |x 0| + |x 1| := abs_add_le _ _
  have h2 : (|x 0| + |x 1|) ^ q ≤ 2 ^ (q - 1) * (|x 0| ^ q + |x 1| ^ q) :=
    pm _ _ q (abs_nonneg _) (abs_nonneg _) hq.le
  have h3 : |x 0| + |x 1| ≤ (2 ^ (q - 1) * (|x 0| ^ q + |x 1| ^ q)) ^ (1 / q) := by
    have := Real.rpow_le_rpow (by positivity) h2 (by positivity : (0 : ℝ) ≤ 1 / q)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at this
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)] at h3
  have e : (q - 1) * (1 / q) = 1 - 1 / q := by field_simp
  rw [e] at h3
  exact h1.trans h3

lemma normA_ge (hq : 1 < p.toReal) :
    2 ^ (1 - 1 / p.toReal) ≤ ‖mop p !![1, 1; 0, 0]‖ := by
  have hq0 : 0 < p.toReal := by linarith
  set v : PiLp p (fun _ : Fin 2 => ℝ) := WithLp.toLp p ![1, 1] with hv
  have h0 : v 0 = 1 := by simp [hv]
  have h1 : v 1 = 1 := by simp [hv]
  have hn : ‖v‖ = 2 ^ (1 / p.toReal) := by
    rw [norm_vec p hq0, h0, h1]; simp [one_add_one_eq_two]
  have hA : ‖mop p !![1, 1; 0, 0] v‖ = 2 := by
    rw [normAx p hq0, h0, h1]; norm_num
  have h := (mop p !![1, 1; 0, 0]).le_opNorm v
  rw [hA, hn] at h
  have hpos : (0 : ℝ) < 2 ^ (1 / p.toReal) := by positivity
  have e : (2 : ℝ) ^ (1 - 1 / p.toReal) * 2 ^ (1 / p.toReal) = 2 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  exact le_of_mul_le_mul_right (e.trans_le h) hpos

lemma normA (hq : 1 < p.toReal) :
    ‖mop p !![1, 1; 0, 0]‖ = 2 ^ (1 - 1 / p.toReal) :=
  le_antisymm (normA_le p hq) (normA_ge p hq)

lemma normB (hq : 1 < p.toReal) :
    ‖mop p (Matrix.transpose !![1, 1; 0, 0])‖ = 2 ^ (1 / p.toReal) := by
  have hq0 : 0 < p.toReal := by linarith
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [normBx p hq0]
    have := PiLp.norm_apply_le x 0
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · set v : PiLp p (fun _ : Fin 2 => ℝ) := WithLp.toLp p ![1, 0] with hv
    have h0 : v 0 = 1 := by simp [hv]
    have h1 : v 1 = 0 := by simp [hv]
    have hn : ‖v‖ = 1 := by
      rw [norm_vec p hq0, h0, h1]
      simp [Real.zero_rpow hq0.ne']
    have h := (mop p (Matrix.transpose !![1, 1; 0, 0])).le_opNorm v
    rw [normBx p hq0, hn, h0] at h
    simpa using h

lemma T_sq : T p * T p = (2 : ℝ) • T p := by
  ext x : 1
  refine PiLp.ext fun i => ?_
  have h1 : (T p * T p) x i = ((T p) ((T p) x)) i := rfl
  rw [h1, T_apply]
  simp [T_apply]
  ring

lemma spec_sub (r : ℝ) (hr : r ∈ spectrum ℝ (T p)) : r = 0 ∨ r = 2 := by
  by_contra hne
  push Not at hne
  apply hr
  have h0 : r ≠ 0 := hne.1
  have h2 : r - 2 ≠ 0 := fun h => hne.2 (by linarith)
  rw [spectrum.mem_resolventSet_iff, isUnit_iff_exists]
  refine ⟨(r * (r - 2))⁻¹ • (T p + (r - 2) • 1), ?_, ?_⟩
  · ext x : 1
    refine PiLp.ext fun i => ?_
    simp [Algebra.algebraMap_eq_smul_one, T_apply]
    field_simp
    ring
  · ext x : 1
    refine PiLp.ext fun i => ?_
    simp [Algebra.algebraMap_eq_smul_one, T_apply]
    field_simp
    ring

lemma two_mem_spec : (2 : ℝ) ∈ spectrum ℝ (T p) := by
  rw [spectrum.mem_iff]
  intro hu
  set v : PiLp p (fun _ : Fin 2 => ℝ) := WithLp.toLp p ![1, 1] with hv
  have h0 : v 0 = 1 := by simp [hv]
  have h1 : v 1 = 1 := by simp [hv]
  have hz : (algebraMap ℝ _ 2 - T p) v = 0 := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [Algebra.algebraMap_eq_smul_one, T_apply, h0, h1] <;> norm_num
  obtain ⟨u, hu1⟩ := hu.exists_left_inv
  have hv0 : v ≠ 0 := by
    intro h; have := congrArg (fun y : PiLp p (fun _ : Fin 2 => ℝ) => y 0) h; simp [h0] at this
  have : v = 0 := by
    have : u ((algebraMap ℝ _ 2 - T p) v) = v := congrArg (fun f => f v) hu1
    rw [hz, map_zero] at this
    exact this.symm
  exact hv0 this

lemma specrad : spectralRadius ℝ (T p) = ENNReal.ofReal 2 := by
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    rcases spec_sub p r hr with h | h <;> subst h
    · simp
    · simp [ENNReal.ofReal]
  · refine le_iSup₂_of_le (2 : ℝ) (two_mem_spec p) ?_
    simp [ENNReal.ofReal]

end OMA.S_mo_368471_proof

open OMA.S_mo_368471_proof in
theorem OMA.solution : type_of% @OMA.S_mo_368471.main := by
  intro p _ hp1 hpt hp2
  have hq : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) hpt).mpr hp1
    simpa using this
  have hs : spectralRadius ℝ (mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0])
      = ENNReal.ofReal 2 := specrad p
  rw [hs, normA p hq, normB p hq]
  constructor
  · congr 1
    rw [← Real.rpow_add (by norm_num)]; simp
  · intro h
    rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by positivity)] at h
    have h2 : ((2 : ℝ) ^ (1 - 1 / p.toReal)) ^ 2 = 2 ^ (2 * (1 - 1 / p.toReal)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num; ring_nf
    rw [h2] at h
    have h3 := congrArg Real.log h
    rw [Real.log_rpow (by norm_num)] at h3
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : (2 * (1 - 1 / p.toReal)) = 1 := by
      have := Real.log_rpow (by norm_num : (0:ℝ) < 2) 1
      simp at this
      nlinarith
    have hq0 : 0 < p.toReal := by linarith
    have h5 : p.toReal = 2 := by field_simp at h4; linarith
    apply hp2
    have : p.toReal = (2 : ENNReal).toReal := by simpa using h5
    exact (ENNReal.toReal_eq_toReal_iff' hpt (by simp)).mp this
