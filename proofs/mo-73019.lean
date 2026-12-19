import OMAStatements.S_mo_73019

open OMA.S_mo_73019
open scoped InnerProductSpace ENNReal
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_73019.main := by
  intro X _ μ _ A B k kh rows approx q f theta lam eta sep M e nonneg bound hA hB unitq unitf sign mode truth sa hs gap evalErr ht hM he size modulus
  have obs (u v : State μ) : observe u v = ⟪u,v⟫_ℝ := by
    rw [observe, L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change u x * v x = v x * u x
      ring
  have nb (u : State μ) (C : ℝ) (hc : 0 ≤ C)
      (h : ∀ᵐ y ∂μ, |u y| ≤ C) : ‖u‖ ≤ C := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (f := u) hc (by simpa [Real.norm_eq_abs] using h)
  have nbsub (u v : State μ) (C : ℝ) (hc : 0 ≤ C)
      (h : ∀ᵐ y ∂μ, |u y - v y| ≤ C) : ‖u-v‖ ≤ C := by
    apply nb _ _ hc
    filter_upwards [h, Lp.coeFn_sub u v] with y hy hy'
    change (u-v) y = u y - v y at hy'
    rw [hy']
    exact hy
  have res : ‖A q - B q‖ ≤ eta := by
    apply nb _ _ nonneg
    filter_upwards [hA q, hB q, Lp.coeFn_sub (A q) (B q)] with x ha hb hx
    rw [hx, Pi.sub_apply, ha, hb, obs, obs, ← inner_sub_left]
    calc
      _ ≤ ‖k x-kh x‖ * ‖q‖ := abs_real_inner_le_norm _ _
      _ ≤ eta := by rw [unitq, mul_one]; exact nbsub _ _ _ nonneg (bound x)
  let c : ℝ := ⟪q,f⟫_ℝ
  let w := q - c • f
  let z := A w - theta • w
  have hc0 : 0 ≤ c := sign
  have hc1 : c ≤ 1 := real_inner_le_one_of_norm_eq_one unitq unitf
  have wf : ⟪w,f⟫_ℝ = 0 := by
    simp [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unitf, c]
  have zf : ⟪z,f⟫_ℝ = 0 := by
    rw [show z = A w - theta • w from rfl, inner_sub_left, real_inner_smul_left,
      sa, truth, real_inner_smul_right, wf]
    ring
  have decomp : A q - B q = z + (c*(lam-theta)) • f := by
    rw [mode]
    dsimp [z, w]
    rw [map_sub, map_smul, truth]
    module
  have orth : ⟪z,(c*(lam-theta)) • f⟫_ℝ = 0 := by
    rw [real_inner_smul_right, zf, mul_zero]
  have zn : ‖z‖ ≤ ‖A q-B q‖ := by
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_real orth
    rw [← decomp] at hh
    nlinarith [norm_nonneg z, norm_nonneg (A q-B q), sq_nonneg ‖(c*(lam-theta)) • f‖]
  have wn : ‖w‖ ≤ eta/sep := by
    apply (le_div_iff₀ hs).2
    calc
      ‖w‖ * sep = sep * ‖w‖ := mul_comm _ _
      _ ≤ ‖z‖ := gap w wf
      _ ≤ eta := zn.trans res
  have wsq : ‖w‖ ^ 2 = 1-c^2 := by
    dsimp [w]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc0, unitq, unitf]
    change 1^2 - 2*(c*c) + (c*1)^2 = 1-c^2
    ring
  have dsq : ‖q-f‖ ^ 2 = 2-2*c := by
    rw [norm_sub_sq_real, unitq, unitf]
    change 1^2 - 2*c + 1^2 = 2-2*c
    ring
  have distw : ‖q-f‖ ≤ 2*‖w‖ := by
    have hh := mul_nonneg hc0 (sub_nonneg.mpr hc1)
    nlinarith [norm_nonneg (q-f), norm_nonneg w]
  have dist : ‖q-f‖ ≤ 2*eta/sep := by
    calc
      _ ≤ 2*‖w‖ := distw
      _ ≤ 2*(eta/sep) := by gcongr
      _ = _ := by ring
  refine ⟨dist, ?_⟩
  intro a x
  have thpos : 0 < theta := lt_of_le_of_lt nonneg ht
  have lbound : theta-eta ≤ lam := by linarith [(abs_le.mp evalErr).1]
  have lpos : 0 < lam := by linarith
  have rn : ‖rows a x‖ ≤ M a := nb _ _ (hM a) (size a x)
  have en : ‖approx a x - rows a x‖ ≤ e a := nbsub _ _ _ (he a) (modulus a x)
  have ab1 : |⟪approx a x-rows a x,q⟫_ℝ| ≤ e a := by
    calc
      _ ≤ ‖approx a x-rows a x‖ * ‖q‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := by rw [unitq, mul_one]; exact en
  have ab2 : |⟪rows a x,q-f⟫_ℝ| ≤ M a*(2*eta/sep) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul rn dist (norm_nonneg _) (hM a))
  have ab3 : |observe (rows a x) f| ≤ M a := by
    rw [obs]
    simpa [unitf] using (abs_real_inner_le_norm (rows a x) f).trans (mul_le_mul_of_nonneg_right rn (norm_nonneg f))
  have ab4 : |observe (approx a x) q - observe (rows a x) f| ≤ e a+M a*(2*eta/sep) := by
    rw [obs, obs]
    have eq : ⟪approx a x,q⟫_ℝ - ⟪rows a x,f⟫_ℝ =
        ⟪approx a x-rows a x,q⟫_ℝ + ⟪rows a x,q-f⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [eq]
    exact (abs_add_le _ _).trans (add_le_add ab1 ab2)
  have eq : observe (approx a x) q/theta-observe (rows a x) f/lam =
      (observe (approx a x) q-observe (rows a x) f)/theta +
      (observe (rows a x) f*(lam-theta))/(theta*lam) := by
    field_simp
    <;> ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos thpos]
    exact div_le_div_of_nonneg_right ab4 thpos.le
  · rw [abs_div, abs_mul, abs_of_pos (mul_pos thpos lpos)]
    apply (div_le_div_of_nonneg_right (mul_le_mul ab3 evalErr (abs_nonneg _) (hM a)) (mul_nonneg thpos.le lpos.le)).trans
    apply div_le_div_of_nonneg_left (mul_nonneg (hM a) nonneg)
    · positivity
    · exact mul_le_mul_of_nonneg_left lbound thpos.le
