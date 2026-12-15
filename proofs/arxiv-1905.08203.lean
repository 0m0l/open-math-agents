import OMAStatements.S_arxiv_1905_08203

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

def crit (n : ℕ) := ENNReal.ofReal (criticalPower n + 1)

lemma power_gt_one (hn : 3 ≤ n) : 1 < criticalPower n := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold criticalPower
  rw [lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 2)]
  linarith

lemma grad_nonneg (g : Space n → Space n) : 0 ≤ gradientNorm g :=
  Real.sqrt_nonneg _

lemma test_mem (hφ : IsTest φ) (p : ℝ≥0∞) : MemLp φ p volume :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2

lemma test_dmem (hφ : IsTest φ) (i : Fin n) :
    MemLp (fun x => partialDeriv φ x i) 2 volume := by
  let e : Space n := fun j => if j = i then 1 else 0
  exact ((hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))).memLp_of_hasCompactSupport
    ((hφ.2.fderiv ℝ).comp_left (g := fun L : Space n →L[ℝ] ℝ => L e) rfl)

lemma component_le (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (i : Fin n) :
    lpNorm (fun x => g x i) 2 volume ≤ gradientNorm g := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (hg i).1]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    ← one_div, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  apply integral_mono (hg i).integrable_sq
    (integrable_finsetSum _ fun j _ => (hg j).integrable_sq)
  intro x
  exact Finset.single_le_sum (f := fun j => g x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma linear_coord_bound (L : Space n →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin n, |L (fun j => if j = i then 1 else 0)| := by
  let e : Fin n → Space n := fun i j => if j = i then 1 else 0
  refine L.opNorm_le_bound (by positivity) fun y => ?_
  have hy : ∑ i, y i • e i = y := by
    ext j
    simp [Finset.sum_apply, e]
  calc
    ‖L y‖ = ‖L (∑ i, y i • e i)‖ := by rw [hy]
    _ ≤ ∑ i, ‖L (y i • e i)‖ := by rw [map_sum]; apply norm_sum_le
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul, norm_smul, mul_comm, Real.norm_eq_abs (L (e i))]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (abs_nonneg _)

lemma derivative_bound (hφ : IsTest φ) :
    lpNorm (fderiv ℝ φ) 2 volume ≤ n * gradientNorm (partialDeriv φ) := by
  let F : Fin n → Space n → ℝ := fun i x => |partialDeriv φ x i|
  have hF : ∀ i ∈ Finset.univ, MemLp (F i) 2 volume := fun i _ => (test_dmem hφ i).abs
  refine (lpNorm_mono_real (memLp_finsetSum' _ hF) ?_).trans
    ((lpNorm_sum_le hF (by norm_num)).trans ?_)
  · intro x
    rw [Finset.sum_apply]
    exact linear_coord_bound _
  · have h : ∀ i, lpNorm (F i) 2 volume ≤ gradientNorm (partialDeriv φ) := by
      intro i
      have eq : lpNorm (F i) 2 volume = lpNorm (fun x => partialDeriv φ x i) 2 volume := by
        rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (hF i (by simp)).1,
          lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (test_dmem hφ i).1]
        simp [F]
      rw [eq]
      exact component_le (test_dmem hφ) i
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

def sobConst (n : ℕ) : ℝ :=
  (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space n)) 2 : ℝ) * n + 1

lemma sobConst_pos (n : ℕ) : 0 < sobConst n := by
  unfold sobConst
  positivity

lemma test_sobolev (hn : 3 ≤ n) (hφ : IsTest φ) :
    lpNorm φ (crit n) volume ≤ sobConst n * gradientNorm (partialDeriv φ) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < criticalPower n + 1 := by linarith [power_gt_one hn]
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have heq : ((Real.toNNReal (criticalPower n + 1) : ℝ))⁻¹ =
      (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) - (Module.finrank ℝ (Space n) : ℝ)⁻¹ := by
    rw [Real.coe_toNNReal _ hq.le, hdim, NNReal.coe_inv, NNReal.coe_ofNat]
    have hd : 0 < (n : ℝ) - 2 := by linarith
    have hnp : 0 < (n : ℝ) := by linarith
    unfold criticalPower at *
    field_simp
    ring
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq volume
    (hφ.1.of_le (m := 1) (by simp)) hφ.2 (by norm_num : (1 : ℝ≥0) ≤ 2)
    (by rw [hdim]; omega) heq
  have hd : MemLp (fderiv ℝ φ) 2 volume :=
    (hφ.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hφ.2.fderiv ℝ)
  rw [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hd.2.ne) h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm hd.1,
    toReal_eLpNorm (test_mem hφ (crit n)).1] at hr
  refine hr.trans ?_
  unfold sobConst
  rw [add_mul, mul_assoc]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (derivative_bound hφ)
    (by positivity)) (by rw [one_mul]; exact grad_nonneg _)

lemma pairing_le {p q : ℝ≥0∞} [p.HolderTriple q 1]
    (hu : MemLp u p volume) (hv : MemLp v q volume) :
    |∫ x, u x * v x| ≤ lpNorm u p volume * lpNorm v q volume := by
  have he : eLpNorm (u * v) 1 volume ≤ eLpNorm u p volume * eLpNorm v q volume :=
    eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) (f := v) (φ := u) hv.1 hu.1
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hu.2.ne hv.2.ne) he
  rw [ENNReal.toReal_mul, toReal_eLpNorm hu.1, toReal_eLpNorm hv.1,
    toReal_eLpNorm (hu.integrable_mul hv).1,
    lpNorm_one_eq_integral_norm (hu.integrable_mul hv).1] at h
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans h

def dualCrit (n : ℕ) := ENNReal.ofReal ((criticalPower n + 1) / criticalPower n)

lemma dual_holder (hn : 3 ≤ n) : (dualCrit n).HolderTriple (crit n) 1 := by
  have hp := power_gt_one hn
  apply ENNReal.HolderTriple.of_toReal
  unfold dualCrit crit
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_one]
  apply Real.holderConjugate_iff.mpr
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · field_simp

def source (u : Space n → ℝ) (x : Space n) :=
  u x * |u x| ^ (criticalPower n - 1)

lemma source_mem (hn : 3 ≤ n) (hu : MemLp u (crit n) volume) :
    MemLp (source u) (dualCrit n) volume := by
  have hp := power_gt_one hn
  have h := hu.norm_rpow_div (ENNReal.ofReal (criticalPower n))
  rw [ENNReal.toReal_ofReal (by linarith), crit, ← ENNReal.ofReal_div_of_pos (by linarith)] at h
  have hm : AEStronglyMeasurable (source u) volume := by
    unfold source
    have := hu.1.aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    fun_prop
  refine h.mono hm (Eventually.of_forall fun x => ?_)
  simp only [source, norm_mul, Real.norm_eq_abs, abs_of_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases eq_or_ne (u x) 0 with hx | hx
  · simp [hx, Real.rpow_nonneg]
  · rw [Real.rpow_sub (abs_pos.mpr hx), Real.rpow_one, mul_div_cancel₀ _ (abs_ne_zero.mpr hx)]

end OMA.S_arxiv_1905_08203
end
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

def action (u : Space n → ℝ) (g : Space n → Space n)
    (v : Space n → ℝ) (h : Space n → Space n) : ℝ :=
  ∫ x, -(∑ i, g x i * h x i) + source u x * v x

def residualSet (u : Space n → ℝ) (g : Space n → Space n) : Set ℝ :=
  {r | ∃ φ, IsTest φ ∧ gradientNorm (partialDeriv φ) ≤ 1 ∧
    r = |action u g φ (partialDeriv φ)|}

lemma zero_mem_residualSet (u : Space n → ℝ) (g : Space n → Space n) :
    0 ∈ residualSet u g := by
  refine ⟨fun _ => 0, ⟨contDiff_const, ?_⟩, ?_, ?_⟩
  · exact HasCompactSupport.zero
  · simp [gradientNorm, partialDeriv]
  · simp [action, partialDeriv]

lemma action_eq (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (hv : MemLp v (crit n) volume) (hh : ∀ i, MemLp (fun x => h x i) 2 volume) :
    action u g v h = -(∑ i, ∫ x, g x i * h x i) + ∫ x, source u x * v x := by
  have := dual_holder hn
  have hi : ∀ i ∈ Finset.univ, Integrable (fun x => g x i * h x i) volume :=
    fun i _ => (hu.2.1 i).integrable_mul (hh i)
  unfold action
  have ha : Integrable (fun x => -(∑ i, g x i * h x i)) volume := (integrable_finsetSum _ hi).neg
  have hb : Integrable (fun x => source u x * v x) volume := (source_mem hn hu.1).integrable_mul hv
  rw [integral_add ha hb, integral_neg, integral_finsetSum _ hi]

lemma action_le (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (hv : MemLp v (crit n) volume) (hh : ∀ i, MemLp (fun x => h x i) 2 volume) :
    |action u g v h| ≤ n * gradientNorm g * gradientNorm h +
      lpNorm (source u) (dualCrit n) volume * lpNorm v (crit n) volume := by
  have := dual_holder hn
  rw [action_eq hn hu hv hh]
  refine (abs_add_le _ _).trans (add_le_add ?_ (pairing_le (source_mem hn hu.1) hv))
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have b : ∀ i, |∫ x, g x i * h x i| ≤ gradientNorm g * gradientNorm h := by
    intro i
    exact (pairing_le (hu.2.1 i) (hh i)).trans
      (mul_le_mul (component_le hu.2.1 i) (component_le hh i) lpNorm_nonneg (grad_nonneg _))
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) fun i _ => b i

lemma test_action_le (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hφ : IsTest φ) :
    |action u g φ (partialDeriv φ)| ≤
      (n * gradientNorm g + lpNorm (source u) (dualCrit n) volume * sobConst n) *
        gradientNorm (partialDeriv φ) := by
  rw [add_mul, mul_assoc (lpNorm _ _ _)]
  exact (action_le hn hu (test_mem hφ _) (test_dmem hφ)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (test_sobolev hn hφ) lpNorm_nonneg))

lemma residual_bdd (hn : 3 ≤ n) (hu : HasWeakGradient u g) :
    BddAbove (residualSet u g) := by
  refine ⟨n * gradientNorm g + lpNorm (source u) (dualCrit n) volume * sobConst n, ?_⟩
  rintro r ⟨φ, hφ, hb, rfl⟩
  exact (test_action_le hn hu hφ).trans (mul_le_of_le_one_right
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (grad_nonneg _))
      (mul_nonneg lpNorm_nonneg (sobConst_pos _).le)) hb)

lemma residual_nonneg (hn : 3 ≤ n) (hu : HasWeakGradient u g) :
    0 ≤ residualNorm u g :=
  le_csSup (residual_bdd hn hu) (zero_mem_residualSet u g)

lemma unit_action_le (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hφ : IsTest φ)
    (hb : gradientNorm (partialDeriv φ) ≤ 1) :
    |action u g φ (partialDeriv φ)| ≤ residualNorm u g :=
  le_csSup (residual_bdd hn hu) ⟨φ, hφ, hb, rfl⟩

lemma grad_smul (c : ℝ) (g : Space n → Space n) :
    gradientNorm (c • g) = |c| * gradientNorm g := by
  simp only [gradientNorm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma action_smul (u : Space n → ℝ) (g : Space n → Space n) (v : Space n → ℝ)
    (h : Space n → Space n) (c : ℝ) :
    action u g (c • v) (c • h) = c * action u g v h := by
  unfold action
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_add, mul_neg, Finset.mul_sum]
  simp only [mul_left_comm c]

lemma residual_on_test (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hφ : IsTest φ) :
    |action u g φ (partialDeriv φ)| ≤ residualNorm u g * gradientNorm (partialDeriv φ) := by
  rcases (grad_nonneg (partialDeriv φ)).eq_or_lt with h0 | hpos
  · refine (test_action_le hn hu hφ).trans ?_
    rw [← h0, mul_zero, mul_zero]
  let c := (gradientNorm (partialDeriv φ))⁻¹
  have hc : 0 < c := inv_pos.mpr hpos
  have ht : IsTest (c • φ) := by
    exact ⟨contDiff_const.smul hφ.1, hφ.2.comp_left (g := fun t => c * t) (mul_zero _)⟩
  have hd : partialDeriv (c • φ) = c • partialDeriv φ := by
    ext x i
    unfold partialDeriv
    rw [fderiv_const_smul (hφ.1.differentiable (by simp) x)]
    rfl
  have hb : gradientNorm (partialDeriv (c • φ)) ≤ 1 := by
    rw [hd, grad_smul, abs_of_pos hc, inv_mul_cancel₀ hpos.ne']
  have hh := unit_action_le hn hu ht hb
  rw [hd, action_smul, abs_mul, abs_of_pos hc] at hh
  rw [mul_comm (residualNorm _ _)]
  exact (inv_mul_le_iff₀ hpos).mp hh

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {s : ℝ} {z x : Space n}

lemma dist_sq_nonneg (x z : Space n) : 0 ≤ squaredDistance x z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def denom (z : Space n) (s : ℝ) (x : Space n) :=
  1 + s ^ 2 * squaredDistance x z

lemma denom_pos (z : Space n) (s : ℝ) (x : Space n) : 0 < denom z s x :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) (dist_sq_nonneg _ _))

lemma bubble_pos (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) : 0 < bubble z s x := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos (by linarith) (by linarith)) _)
    (Real.rpow_pos_of_pos (div_pos hs (denom_pos z s x)) _)

lemma denom_smooth (z : Space n) (s : ℝ) : ContDiff ℝ ∞ (denom z s) := by
  unfold denom squaredDistance
  fun_prop

lemma bubble_smooth (hs : 0 < s) (z : Space n) : ContDiff ℝ ∞ (bubble z s) := by
  refine contDiff_const.mul ?_
  exact (contDiff_const.div (denom_smooth z s) (fun x => (denom_pos z s x).ne')).rpow_const_of_ne
    (fun x => (div_pos hs (denom_pos z s x)).ne')

lemma grad_smooth (hs : 0 < s) (z : Space n) (i : Fin n) :
    ContDiff ℝ ∞ (fun x => bubbleGradient z s x i) := by
  refine ContDiff.div (ContDiff.mul ?_ (bubble_smooth hs z)) (denom_smooth z s)
    (fun x => (denom_pos z s x).ne')
  fun_prop

def axis (i : Fin n) : Space n := fun j => if j = i then 1 else 0

def lineAt (x : Space n) (i : Fin n) (t : ℝ) := x + t • axis i

lemma line_zero (x : Space n) (i : Fin n) : lineAt x i 0 = x := by simp [lineAt]

lemma along_axis (hf : DifferentiableAt ℝ u x) (i : Fin n) :
    HasDerivAt (fun t => u (lineAt x i t)) (partialDeriv u x i) 0 := by
  have hl : HasDerivAt (lineAt x i) (axis i) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x)
  have h : DifferentiableAt ℝ u (lineAt x i 0) := by rwa [line_zero]
  have hd := h.hasFDerivAt.comp_hasDerivAt 0 hl
  rw [line_zero] at hd
  exact hd

lemma denom_deriv (x z : Space n) (s : ℝ) (i : Fin n) :
    HasDerivAt (fun t => denom z s (lineAt x i t)) (s ^ 2 * (2 * (x i - z i))) 0 := by
  have hj (j : Fin n) : HasDerivAt (fun t => (lineAt x i t j - z j) ^ 2)
      (2 * (x j - z j) * axis i j) 0 := by
    simpa [lineAt] using!
      (((((hasDerivAt_id' (0 : ℝ)).mul_const (axis i j)).const_add (x j)).sub_const (z j)).pow 2)
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hj j)
  have he : ∑ j, 2 * (x j - z j) * axis i j = 2 * (x i - z i) := by simp [axis]
  rw [he] at h
  exact (h.const_mul (s ^ 2)).const_add 1

lemma bubble_deriv (hs : 0 < s) (x z : Space n) (i : Fin n) :
    HasDerivAt (fun t => bubble z s (lineAt x i t)) (bubbleGradient z s x i) 0 := by
  have hd := denom_deriv x z s i
  have hp := denom_pos z s x
  have hr := (hasDerivAt_const (0 : ℝ) s).fun_div hd (by rw [line_zero]; exact hp.ne')
  have ha := hr.rpow_const (p := ((n : ℝ) - 2) / 2)
    (Or.inl (by rw [line_zero]; exact (div_pos hs hp).ne'))
  have hb := ha.const_mul (((n : ℝ) * (n - 2)) ^ (((n : ℝ) - 2) / 4))
  rw [line_zero, Real.rpow_sub_one (div_pos hs hp).ne'] at hb
  convert! hb using 1
  unfold bubbleGradient bubble
  simp only [Real.rpow_eq_pow]
  unfold denom at *
  field_simp
  ring

lemma bubble_partial (hs : 0 < s) (z : Space n) :
    partialDeriv (bubble z s) = bubbleGradient z s := by
  ext x i
  exact (along_axis ((bubble_smooth hs z).differentiable (by simp) x) i).unique
    (bubble_deriv hs x z i)
end OMA.S_arxiv_1905_08203
end
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {s : ℝ} {z x : Space n}

lemma bubble_power (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) :
    bubble z s x ^ criticalPower n =
      n * ((n : ℝ) - 2) * s ^ 2 * bubble z s x / denom z s x ^ 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have ha : 0 < (n : ℝ) * (n - 2) := mul_pos (by linarith) hn2
  have hb := div_pos hs (denom_pos z s x)
  have he : ((n : ℝ) - 2) / 4 * (criticalPower n - 1) = 1 := by
    unfold criticalPower
    field_simp
    ring
  have hf : ((n : ℝ) - 2) / 2 * (criticalPower n - 1) = 2 := by
    linarith
  have hpow : bubble z s x ^ (criticalPower n - 1) =
      ((n : ℝ) * (n - 2)) * (s / denom z s x) ^ 2 := by
    unfold bubble
    simp only [Real.rpow_eq_pow]
    unfold denom at hb ⊢
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, he, hf, Real.rpow_one, Real.rpow_two]
  conv_lhs => rw [← sub_add_cancel (criticalPower n) 1, Real.rpow_add
    (bubble_pos hn hs z x), hpow, Real.rpow_one]
  rw [div_pow]
  ring

lemma bubble_second (hs : 0 < s) (z x : Space n) (i : Fin n) :
    partialDeriv (fun y => bubbleGradient z s y i) x i =
      -((n : ℝ) - 2) * s ^ 2 * bubble z s x / denom z s x +
      n * ((n : ℝ) - 2) * s ^ 4 * bubble z s x / denom z s x ^ 2 * (x i - z i) ^ 2 := by
  have hl : HasDerivAt (fun t => lineAt x i t i - z i) 1 0 := by
    simpa [lineAt, axis] using (((hasDerivAt_id' (0 : ℝ)).const_add (x i)).sub_const (z i))
  have hp := denom_pos z s x
  have hd := (((hl.const_mul (-((n : ℝ) - 2) * s ^ 2)).fun_mul
    (bubble_deriv hs x z i)).fun_div (denom_deriv x z s i) (by rw [line_zero]; exact hp.ne'))
  rw [line_zero] at hd
  refine (along_axis ((grad_smooth hs z i).differentiable (by simp) x) i).unique ?_
  convert! hd using 1
  unfold bubbleGradient denom at *
  field_simp
  ring

lemma bubble_laplacian (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) :
    ∑ i, partialDeriv (fun y => bubbleGradient z s y i) x i =
      -(bubble z s x ^ criticalPower n) := by
  simp only [bubble_second hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, bubble_power hn hs]
  have hp := denom_pos z s x
  unfold denom at *
  unfold squaredDistance at *
  field_simp
  ring

lemma partial_cont (hφ : IsTest φ) (i : Fin n) :
    Continuous (fun x => partialDeriv φ x i) :=
  (hφ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i))

lemma partial_compact (hφ : IsTest φ) (i : Fin n) :
    HasCompactSupport (fun x => partialDeriv φ x i) :=
  (hφ.2.fderiv ℝ).comp_left (g := fun L : Space n →L[ℝ] ℝ => L (axis i)) rfl

lemma parts_test (hu : ContDiff ℝ 1 u) (hφ : IsTest φ) (i : Fin n) :
    (∫ x, u x * partialDeriv φ x i) = -(∫ x, partialDeriv u x i * φ x) := by
  have hc : Continuous (fun x => partialDeriv u x i) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := axis i))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := axis i) (f := u) (g := φ)
    ((hc.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left)
    ((hu.continuous.mul (partial_cont hφ i)).integrable_of_hasCompactSupport
      (partial_compact hφ i).mul_left)
    ((hu.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left)
    (fun x _ => hu.differentiable one_ne_zero x) (fun x _ => hφ.1.differentiable (by simp) x)

lemma bubble_weak_eq (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (hφ : IsTest φ) :
    (∫ x, ∑ i, bubbleGradient z s x i * partialDeriv φ x i) =
      ∫ x, bubble z s x ^ criticalPower n * φ x := by
  have ha (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x => bubbleGradient z s x i * partialDeriv φ x i) volume :=
    ((grad_smooth hs z i).continuous.mul (partial_cont hφ i)).integrable_of_hasCompactSupport
      (partial_compact hφ i).mul_left
  have hb (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x => partialDeriv (fun y => bubbleGradient z s y i) x i * φ x) volume :=
    ((((grad_smooth hs z i).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := axis i))).mul hφ.1.continuous).integrable_of_hasCompactSupport
      hφ.2.mul_left
  rw [integral_finsetSum _ ha]
  have hi (i : Fin n) := parts_test ((grad_smooth hs z i).of_le (m := 1) (by simp)) hφ i
  simp_rw [hi]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ hb, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [← Finset.sum_mul, bubble_laplacian hn hs, neg_mul,
    neg_neg]

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {s : ℝ}

lemma coord_sq_le (x z : Space n) (i : Fin n) :
    (x i - z i) ^ 2 ≤ squaredDistance x z :=
  Finset.single_le_sum (f := fun j => (x j - z j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma norm_sq_le (x z : Space n) : ‖x - z‖ ^ 2 ≤ squaredDistance x z := by
  rw [← Real.le_sqrt (norm_nonneg _) (dist_sq_nonneg _ _),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (dist_sq_nonneg _ _), Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  exact coord_sq_le _ _ _

lemma denom_integrable (hs : 0 < s) (z : Space n) {a : ℝ} (ha : (n : ℝ) < 2 * a) :
    Integrable (fun x => denom z s x ^ (-a)) volume := by
  have ha' : 0 < a := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : Integrable (fun x : Space n => (1 + ‖x‖ ^ 2) ^ (-a)) volume := by
    have hd : (Module.finrank ℝ (Space n) : ℝ) < 2 * a := by simpa [Space] using ha
    simpa only [show -(2 * a) / 2 = -a by ring] using
      (integrable_rpow_neg_one_add_norm_sq (μ := volume) hd)
  let c := min 1 (s ^ 2)
  have hc : 0 < c := lt_min one_pos (by positivity)
  refine ((ht.comp_add_right (-z)).const_mul (c ^ (-a))).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((denom_smooth z s).continuous.rpow_const
      (fun x => Or.inl (denom_pos z s x).ne')).aestronglyMeasurable
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (denom_pos z s x) _),
    ← sub_eq_add_neg, ← Real.mul_rpow hc.le (by positivity)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  rw [mul_add, mul_one]
  exact add_le_add (min_le_left _ _) (mul_le_mul (min_le_right _ _) (norm_sq_le x z)
    (sq_nonneg _) (sq_nonneg _))

lemma bubble_factor (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) (a : ℝ) :
    bubble z s x ^ a = bubble z s z ^ a *
      denom z s x ^ (-(((n : ℝ) - 2) / 2 * a)) := by
  have hp := denom_pos z s x
  have hd : denom z s z = 1 := by simp [denom, squaredDistance]
  have he : bubble z s x = bubble z s z * denom z s x ^ (-(((n : ℝ) - 2) / 2)) := by
    unfold bubble
    simp only [Real.rpow_eq_pow]
    unfold denom at hd hp ⊢
    rw [hd, div_one, Real.div_rpow hs.le hp.le, Real.rpow_neg hp.le]
    ring
  rw [he, Real.mul_rpow (bubble_pos hn hs z z).le (Real.rpow_nonneg hp.le _),
    ← Real.rpow_mul hp.le, neg_mul]

lemma bubble_mem (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    MemLp (bubble z s) (crit n) volume := by
  have hp := power_gt_one hn
  have hq : 0 < criticalPower n + 1 := by linarith
  rw [crit, ← integrable_norm_rpow_iff (bubble_smooth hs z).continuous.aestronglyMeasurable
    (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
  have he : ((n : ℝ) - 2) / 2 * (criticalPower n + 1) = n := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn2 : 0 < (n : ℝ) - 2 := by linarith
    unfold criticalPower
    field_simp
    ring
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ((denom_integrable hs z (a := n) (by linarith)).const_mul
    (bubble z s z ^ (criticalPower n + 1))).congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_pos (bubble_pos hn hs z x),
    bubble_factor hn hs z x (criticalPower n + 1), he]

lemma bubble_grad_mem (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (i : Fin n) :
    MemLp (fun x => bubbleGradient z s x i) 2 volume := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [memLp_two_iff_integrable_sq (grad_smooth hs z i).continuous.aestronglyMeasurable]
  refine ((denom_integrable hs z (a := (n : ℝ) - 1) (by linarith)).const_mul
    (((n : ℝ) - 2) ^ 2 * s ^ 2 * bubble z s z ^ 2)).mono'
    ((grad_smooth hs z i).continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hp := denom_pos z s x
  have hd : s ^ 2 * (x i - z i) ^ 2 ≤ denom z s x :=
    le_trans (mul_le_mul_of_nonneg_left (coord_sq_le x z i) (sq_nonneg s))
      (le_add_of_nonneg_left one_pos.le)
  have he := bubble_factor hn hs z x 2
  rw [Real.rpow_two, Real.rpow_two, show -(((n : ℝ) - 2) / 2 * 2) =
    -((n : ℝ) - 1) + 1 by ring, Real.rpow_add hp, Real.rpow_one] at he
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (-((n : ℝ) - 2) * s ^ 2 * (x i - z i) * bubble z s x / denom z s x) ^ 2 ≤ _
  rw [div_pow, mul_pow, he]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ ((n : ℝ) - 2) ^ 2 * s ^ 2 * bubble z s z ^ 2 *
      denom z s x ^ (-((n : ℝ) - 1)) * denom z s x by positivity)
  convert! h using 1 <;> ring

lemma bubble_weak (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    HasWeakGradient (bubble z s) (bubbleGradient z s) := by
  refine ⟨bubble_mem hn hs z, bubble_grad_mem hn hs z, fun φ hφ i => ?_⟩
  rw [← bubble_partial hs]
  exact parts_test ((bubble_smooth hs z).of_le (by simp)) hφ i

lemma source_bubble (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) :
    source (bubble z s) x = bubble z s x ^ criticalPower n := by
  have hp := bubble_pos hn hs z x
  rw [source, abs_of_pos hp, Real.rpow_sub_one hp.ne', mul_div_cancel₀ _ hp.ne']

lemma interaction_integrable (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)
    (hv : MemLp v (crit n) volume) :
    Integrable (fun x => bubble z s x ^ criticalPower n * v x) volume := by
  have := dual_holder hn
  simp_rw [← source_bubble hn hs]
  exact (source_mem hn (bubble_mem hn hs z)).integrable_mul hv

lemma bubble_action_zero (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (hφ : IsTest φ) :
    action (bubble z s) (bubbleGradient z s) φ (partialDeriv φ) = 0 := by
  have ha (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x => bubbleGradient z s x i * partialDeriv φ x i) volume :=
    (bubble_grad_mem hn hs z i).integrable_mul (test_dmem hφ i)
  rw [action_eq hn (bubble_weak hn hs z) (test_mem hφ _) (test_dmem hφ),
    ← integral_finsetSum _ ha, bubble_weak_eq hn hs z hφ]
  simp_rw [source_bubble hn hs, neg_add_cancel]

lemma bubble_residual_zero (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    residualNorm (bubble z s) (bubbleGradient z s) = 0 := by
  have he : residualSet (bubble z s) (bubbleGradient z s) = {0} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨zero_mem_residualSet _ _, ?_⟩
    rintro r ⟨φ, hφ, _, rfl⟩
    rw [bubble_action_zero hn hs z hφ, abs_zero]
  change sSup (residualSet _ _) = _
  rw [he, csSup_singleton]

end OMA.S_arxiv_1905_08203
end
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

def components (g : Space n → Space n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => lpNorm (fun x => g x i) 2 volume)

lemma components_norm (hg : ∀ i, MemLp (fun x => g x i) 2 volume) :
    ‖components g‖ = gradientNorm g := by
  rw [EuclideanSpace.norm_eq, gradientNorm, integral_finsetSum _
    (f := fun i x => g x i ^ 2) (fun i _ => (hg i).integrable_sq)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ‖lpNorm (fun x => g x i) 2 volume‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by simp) (hg i).1]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma grad_triangle (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hh : ∀ i, MemLp (fun x => h x i) 2 volume) :
    gradientNorm (g + h) ≤ gradientNorm g + gradientNorm h := by
  rw [← components_norm hg, ← components_norm hh,
    ← components_norm (g := g + h) (fun i => (hg i).add (hh i))]
  refine le_trans ?_ (norm_add_le (components g) (components h))
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [PiLp.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact pow_le_pow_left₀ lpNorm_nonneg
    (lpNorm_add_le (hg i) (g := fun x => h x i) (by norm_num)) _

lemma grad_dist (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hh : ∀ i, MemLp (fun x => h x i) 2 volume) :
    gradientNorm g ≤ gradientNorm h + gradientNorm (g - h) := by
  simpa using grad_triangle (h := g - h) hh (fun i => (hg i).sub (hh i))

lemma action_sub (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hv : HasWeakGradient v h)
    (hφ : IsTest φ) :
    action u g (v - φ) (h - partialDeriv φ) =
      action u g v h - action u g φ (partialDeriv φ) := by
  have := dual_holder hn
  have h1 (i : Fin n) : (∫ x, g x i * (h - partialDeriv φ) x i) =
      (∫ x, g x i * h x i) - ∫ x, g x i * partialDeriv φ x i := by
    have a : Integrable (fun x => g x i * h x i) volume :=
      (hu.2.1 i).integrable_mul (hv.2.1 i)
    have b : Integrable (fun x => g x i * partialDeriv φ x i) volume :=
      (hu.2.1 i).integrable_mul (test_dmem hφ i)
    simp only [Pi.sub_apply, mul_sub, integral_sub a b]
  have a : Integrable (fun x => source u x * v x) volume :=
    (source_mem hn hu.1).integrable_mul (show MemLp v (crit n) volume from hv.1)
  have b : Integrable (fun x => source u x * φ x) volume :=
    (source_mem hn hu.1).integrable_mul (test_mem hφ (crit n))
  rw [action_eq (h := h - partialDeriv φ) hn hu (hv.1.sub (test_mem hφ _)) (fun i => (hv.2.1 i).sub (test_dmem hφ i)),
    action_eq hn hu hv.1 hv.2.1, action_eq hn hu (test_mem hφ _) (test_dmem hφ)]
  simp only [h1, Finset.sum_sub_distrib]
  simp only [Pi.sub_apply, mul_sub, integral_sub a b]
  ring

def Approximable (v : Space n → ℝ) (h : Space n → Space n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ φ, IsTest φ ∧ gradientNorm (h - partialDeriv φ) ≤ ε ∧
    lpNorm (v - φ) (crit n) volume ≤ ε

lemma small_error {a b C : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + C * ε) : a ≤ b := by
  by_contra! he
  have hp : 0 < |C| + 1 := by positivity
  let ε := (a - b) / (|C| + 1)
  have hε : 0 < ε := div_pos (by linarith) hp
  have ht : (|C| + 1) * ε = a - b := mul_div_cancel₀ _ hp.ne'
  linarith [h ε hε, mul_le_mul_of_nonneg_right (le_abs_self C) hε.le]

lemma sobolev_of_approx (hn : 3 ≤ n) (hv : HasWeakGradient v h) (hd : Approximable v h) :
    lpNorm v (crit n) volume ≤ sobConst n * gradientNorm h := by
  apply small_error (C := sobConst n + 1)
  intro ε hε
  obtain ⟨φ, hφ, hg, hf⟩ := hd ε hε
  have hc : 1 ≤ crit n := by
    unfold crit
    rw [ENNReal.one_le_ofReal]
    linarith [power_gt_one hn]
  have hi := lpNorm_le_lpNorm_add_lpNorm_sub' (f := v) (test_mem hφ _) hc
  have hgrad : gradientNorm (partialDeriv φ) ≤ gradientNorm h + ε := by
    have he : gradientNorm (partialDeriv φ - h) = gradientNorm (h - partialDeriv φ) := by
      simp only [gradientNorm, Pi.sub_apply, sub_sq_comm]
    exact (grad_dist (test_dmem hφ) hv.2.1).trans (by rw [he]; gcongr)
  linarith [test_sobolev hn hφ, mul_le_mul_of_nonneg_left hgrad (sobConst_pos n).le]

lemma residual_of_approx (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hv : HasWeakGradient v h)
    (hd : Approximable v h) :
    |action u g v h| ≤ residualNorm u g * gradientNorm h := by
  apply small_error (C := n * gradientNorm g + lpNorm (source u) (dualCrit n) volume +
    residualNorm u g)
  intro ε hε
  obtain ⟨φ, hφ, hg, hf⟩ := hd ε hε
  have hr := action_le (h := h - partialDeriv φ) hn hu (hv.1.sub (test_mem hφ _))
    (fun i => (hv.2.1 i).sub (test_dmem hφ i))
  rw [action_sub hn hu hv hφ] at hr
  have hgrad : gradientNorm (partialDeriv φ) ≤ gradientNorm h + ε := by
    have he : gradientNorm (partialDeriv φ - h) = gradientNorm (h - partialDeriv φ) := by
      simp only [gradientNorm, Pi.sub_apply, sub_sq_comm]
    exact (grad_dist (test_dmem hφ) hv.2.1).trans (by rw [he]; gcongr)
  linarith [abs_sub_abs_le_abs_sub (action u g v h) (action u g φ (partialDeriv φ)),
    residual_on_test hn hu hφ, mul_le_mul_of_nonneg_left hgrad (residual_nonneg hn hu),
    mul_le_mul_of_nonneg_left hg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (grad_nonneg g)),
    mul_le_mul_of_nonneg_left hf (lpNorm_nonneg (f := source u) (p := dualCrit n) (μ := volume))]

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

def trim (t : ℝ) := t * Real.smoothTransition (t - 1)

lemma trim_smooth : ContDiff ℝ ∞ trim := by
  unfold trim
  fun_prop

lemma trim_large {t : ℝ} (ht : 2 < t) : trim t = t ∧ deriv trim t = 1 := by
  have he : trim =ᶠ[𝓝 t] id := by
    filter_upwards [lt_mem_nhds ht] with x hx
    change 2 < x at hx
    rw [trim, Real.smoothTransition.one_of_one_le (by linarith), mul_one, id_eq]
  exact ⟨he.eq_of_nhds, he.deriv_eq.trans (deriv_id _)⟩

lemma trim_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |1 - deriv trim t| ≤ C := by
  have hc : Continuous (fun t => |1 - deriv trim t|) :=
    (continuous_const.sub (trim_smooth.continuous_deriv (by simp))).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).bddAbove_image hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  rcases le_or_gt t 2 with h | h
  · exact (hC (Set.mem_image_of_mem _ ⟨ht, h⟩)).trans (le_max_left _ _)
  · rw [(trim_large h).2, sub_self, abs_zero]
    exact le_max_right _ _

def cut (k : ℕ) (u : Space n → ℝ) (x : Space n) : ℝ :=
  ((k : ℝ) + 1)⁻¹ * trim (((k : ℝ) + 1) * u x)

lemma cut_test (hu : ContDiff ℝ ∞ u) (hz : Tendsto u (cocompact (Space n)) (𝓝 0)) (k : ℕ) :
    IsTest (cut k u) := by
  refine ⟨contDiff_const.mul (trim_smooth.comp (contDiff_const.mul hu)), ?_⟩
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact]
  have ht := hz.const_mul ((k : ℝ) + 1)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with x hx
  change (k + 1 : ℝ) * u x < 1 at hx
  simp [cut, trim, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le)]

lemma cut_partial (hu : ContDiff ℝ ∞ u) (k : ℕ) (x : Space n) (i : Fin n) :
    partialDeriv (cut k u) x i = deriv trim (((k : ℝ) + 1) * u x) * partialDeriv u x i := by
  have hc : ContDiff ℝ ∞ (cut k u) :=
    contDiff_const.mul (trim_smooth.comp (contDiff_const.mul hu))
  have hl := (along_axis (hu.differentiable (by simp) x) i).const_mul ((k : ℝ) + 1)
  have hd := ((trim_smooth.differentiable (by simp) _).hasDerivAt.comp 0 hl).const_mul
    ((k : ℝ) + 1)⁻¹
  rw [line_zero] at hd
  refine (along_axis (hc.differentiable (by simp) x) i).unique ?_
  convert! hd using 1
  field_simp

lemma cut_eventually (hp : ∀ x, 0 < u x) (x : Space n) :
    ∀ᶠ k : ℕ in atTop, cut k u x = u x ∧ deriv trim (((k : ℝ) + 1) * u x) = 1 := by
  have ht := (tendsto_atTop_add_const_right atTop (1 : ℝ)
    tendsto_natCast_atTop_atTop).atTop_mul_const (hp x)
  filter_upwards [ht.eventually (eventually_gt_atTop 2)] with k hk
  refine ⟨?_, (trim_large hk).2⟩
  unfold cut
  rw [(trim_large hk).1, inv_mul_cancel_left₀ (by positivity)]

lemma cut_lp (hn : 3 ≤ n) (hu : ContDiff ℝ ∞ u) (hp : ∀ x, 0 < u x)
    (hm : MemLp u (crit n) volume) :
    Tendsto (fun k => lpNorm (u - cut k u) (crit n) volume) atTop (𝓝 0) := by
  have hq : 0 < criticalPower n + 1 := by linarith [power_gt_one hn]
  have h0 : crit n ≠ 0 := by unfold crit; positivity
  have ht : crit n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr : 0 < (crit n).toReal := ENNReal.toReal_pos h0 ht
  have hc (k : ℕ) : Continuous (u - cut k u) :=
    hu.continuous.sub (continuous_const.mul (trim_smooth.continuous.comp
      (continuous_const.mul hu.continuous)))
  have hi : Tendsto (fun k => ∫ x, ‖(u - cut k u) x‖ ^ (crit n).toReal) atTop (𝓝 0) := by
    rw [← integral_zero (μ := (volume : Measure (Space n))) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖ ^ (crit n).toReal)
      (fun k => ((hc k).norm.rpow_const (fun _ => Or.inr hr.le)).aestronglyMeasurable)
      ((integrable_norm_rpow_iff hm.1 h0 ht).mpr hm) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      apply Real.rpow_le_rpow (norm_nonneg _) _ hr.le
      have he : cut k u x = u x * Real.smoothTransition (((k : ℝ) + 1) * u x - 1) := by
        unfold cut trim
        field_simp
      rw [Pi.sub_apply, he, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hp x), abs_le]
      have h := mul_le_of_le_one_right (hp x).le
        (Real.smoothTransition.le_one (((k : ℝ) + 1) * u x - 1))
      have h' := mul_nonneg (hp x).le
        (Real.smoothTransition.nonneg (((k : ℝ) + 1) * u x - 1))
      constructor <;> linarith [hp x]
    · apply tendsto_const_nhds.congr'
      filter_upwards [cut_eventually hp x] with k hk
      simp [hk.1, Real.zero_rpow hr.ne']
  exact (hi.rpow_const_nhds_zero (inv_pos.mpr hr)).congr
    (fun k => (lpNorm_eq_integral_norm_rpow_toReal h0 ht (hc k).aestronglyMeasurable).symm)

lemma cut_grad (hu : ContDiff ℝ ∞ u) (hp : ∀ x, 0 < u x)
    (hg : ∀ i, MemLp (fun x => partialDeriv u x i) 2 volume) :
    Tendsto (fun k => gradientNorm (partialDeriv u - partialDeriv (cut k u))) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := trim_bound
  let F := fun k x => ∑ i, ((partialDeriv u - partialDeriv (cut k u)) x i) ^ 2
  have hf (k : ℕ) (x : Space n) : F k x =
      (1 - deriv trim (((k : ℝ) + 1) * u x)) ^ 2 * ∑ i, partialDeriv u x i ^ 2 := by
    simp only [F, Pi.sub_apply, cut_partial hu, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hb : Integrable (fun x => ∑ i, partialDeriv u x i ^ 2) volume :=
    integrable_finsetSum _ fun i _ => (hg i).integrable_sq
  have hi : Tendsto (fun k => ∫ x, F k x) atTop (𝓝 0) := by
    rw [← integral_zero (μ := (volume : Measure (Space n))) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _ (fun k => ?_) (hb.const_mul (C ^ 2))
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · simp_rw [funext (hf k)]
      exact ((continuous_const.sub ((trim_smooth.continuous_deriv (by simp)).comp
        (continuous_const.mul hu.continuous))).pow 2).aestronglyMeasurable.mul hb.1
    · rw [Real.norm_eq_abs, hf, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hC _ (by have := hp x; positivity)).trans
        (le_abs_self C))) (by positivity)
    · apply tendsto_const_nhds.congr'
      filter_upwards [cut_eventually hp x] with k hk
      simp [hf, hk.2]
  simpa only [Real.sqrt_zero] using! hi.sqrt

lemma smooth_approx (hn : 3 ≤ n) (hu : ContDiff ℝ ∞ u) (hp : ∀ x, 0 < u x)
    (hz : Tendsto u (cocompact (Space n)) (𝓝 0)) (hw : HasWeakGradient u (partialDeriv u)) :
    Approximable u (partialDeriv u) := by
  intro ε hε
  obtain ⟨k, hk, hk'⟩ := (((cut_grad hu hp hw.2.1).eventually (gt_mem_nhds hε)).and
    ((cut_lp hn hu hp hw.1).eventually (gt_mem_nhds hε))).exists
  exact ⟨cut k u, cut_test hu hz k, le_of_lt hk, le_of_lt hk'⟩

end OMA.S_arxiv_1905_08203
end
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {s t : ℝ}

lemma bubble_decay (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    Tendsto (bubble z s) (cocompact (Space n)) (𝓝 0) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : Tendsto (fun x => squaredDistance x z) (cocompact _) atTop := by
    refine tendsto_atTop_mono (fun x => ?_)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_dist_right_cocompact_atTop z))
    simp only [Function.comp_apply, dist_eq_norm]
    exact norm_sq_le x z
  have hq : Tendsto (denom z s) (cocompact _) atTop :=
    tendsto_atTop_add_const_left _ _ (hd.const_mul_atTop (sq_pos_of_pos hs))
  have hr := (tendsto_rpow_neg_atTop (show 0 < ((n : ℝ) - 2) / 2 by linarith)).comp hq
  have h := hr.const_mul (bubble z s z)
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  simpa only [Real.rpow_one, mul_one] using! (bubble_factor hn hs z x 1).symm

lemma bubble_approx (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    Approximable (bubble z s) (bubbleGradient z s) := by
  rw [← bubble_partial hs]
  apply smooth_approx hn (bubble_smooth hs z) (bubble_pos hn hs z) (bubble_decay hn hs z)
  rw [bubble_partial hs]
  exact bubble_weak hn hs z

def overlap (z : Space n) (s : ℝ) (w : Space n) (t : ℝ) : ℝ :=
  ∫ x, bubble z s x ^ criticalPower n * bubble w t x

lemma overlap_gradient (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    overlap z s w t = ∑ i, ∫ x, bubbleGradient z s x i * bubbleGradient w t x i := by
  have h := residual_of_approx hn (bubble_weak hn hs z) (bubble_weak hn ht w)
    (bubble_approx hn ht w)
  rw [bubble_residual_zero hn hs, zero_mul, abs_nonpos_iff,
    action_eq hn (bubble_weak hn hs z) (bubble_mem hn ht w) (bubble_grad_mem hn ht w)] at h
  simp_rw [source_bubble hn hs] at h
  unfold overlap
  linarith

lemma overlap_symm (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    overlap z s w t = overlap w t z s := by
  rw [overlap_gradient hn hs ht, overlap_gradient hn ht hs]
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae
    (Eventually.of_forall fun _ => mul_comm _ _)

lemma overlap_pos (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    0 < overlap z s w t := by
  have hp (x : Space n) : 0 < bubble z s x ^ criticalPower n * bubble w t x :=
    mul_pos (Real.rpow_pos_of_pos (bubble_pos hn hs z x) _) (bubble_pos hn ht w x)
  exact integral_pos_of_integrable_nonneg_nonzero
    (((bubble_smooth hs z).continuous.rpow_const
      (fun x => Or.inl (bubble_pos hn hs z x).ne')).mul (bubble_smooth ht w).continuous)
    (interaction_integrable hn hs z (bubble_mem hn ht w)) (fun x => (hp x).le) (hp z).ne'

lemma bubble_rescale (hs : 0 < s) (z x : Space n) :
    bubble z s x = s ^ (((n : ℝ) - 2) / 2) * bubble 0 1 (s • (x - z)) := by
  have hd : squaredDistance (s • (x - z)) 0 = s ^ 2 * squaredDistance x z := by
    simp [squaredDistance, mul_pow, Finset.mul_sum]
  have hp := denom_pos z s x
  unfold denom at hp
  unfold bubble
  simp only [Real.rpow_eq_pow, hd, one_pow, one_mul, Real.div_rpow hs.le hp.le,
    Real.div_rpow zero_le_one hp.le, Real.one_rpow]
  ring

lemma scale_mass (hs : 0 < s) (z : Space n) (f : Space n → ℝ) :
    (∫ x, s ^ n * f (s • (x - z))) = ∫ x, f x := by
  rw [integral_const_mul]
  simp_rw [sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun y => f (s • y)) (-z),
    Measure.integral_comp_smul_of_nonneg volume f s (hR := hs.le), smul_eq_mul]
  simp [Space, hs.ne']

lemma overlap_diag (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    overlap z s z s = overlap (0 : Space n) 1 0 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : ((n : ℝ) - 2) / 2 * criticalPower n + ((n : ℝ) - 2) / 2 = n := by
    have : 0 < (n : ℝ) - 2 := by linarith
    unfold criticalPower
    field_simp
    ring
  unfold overlap
  rw [← scale_mass hs z (fun x => bubble 0 1 x ^ criticalPower n * bubble 0 1 x)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hh : s ^ n = s ^ (((n : ℝ) - 2) / 2 * criticalPower n) * s ^ (((n : ℝ) - 2) / 2) := by
    rw [← Real.rpow_add hs, he, Real.rpow_natCast]
  rw [bubble_rescale hs z x, Real.mul_rpow (by positivity)
    (bubble_pos hn one_pos _ _).le, ← Real.rpow_mul hs.le, hh]
  ring
end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {s t δ : ℝ}

def separation (z : Space n) (s : ℝ) (w : Space n) (t : ℝ) :=
  s / t + t / s + s * t * squaredDistance z w

def weight (z : Space n) (s : ℝ) (w : Space n) (t : ℝ) :=
  separation z s w t ^ (-(((n : ℝ) - 2) / 2))

lemma sep_pos (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    0 < separation z s w t := by
  have := dist_sq_nonneg z w
  unfold separation
  positivity

lemma sqdist_symm (z w : Space n) : squaredDistance z w = squaredDistance w z :=
  Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _

lemma sep_symm (z w : Space n) (s t : ℝ) : separation z s w t = separation w t z s := by
  unfold separation
  rw [sqdist_symm z w]
  ring

lemma dist_double (x z w : Space n) :
    squaredDistance z w ≤ 2 * (squaredDistance x z + squaredDistance x w) := by
  unfold squaredDistance
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (2 * x i - z i - w i)]

lemma sep_split (hs : 0 < s) (ht : 0 < t) (x z w : Space n) :
    separation z s w t ≤ 2 * (s / t * denom w t x + t / s * denom z s x) := by
  have h := mul_le_mul_of_nonneg_left (dist_double x z w) (mul_pos hs ht).le
  unfold separation denom
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (mul_pos hs ht).le, sq_nonneg s, sq_nonneg t]

lemma sep_lower (hs : 0 < s) (ht : 0 < t) (x z w : Space n) :
    s / t * denom w t x ≤ 2 * separation z s w t * denom z s x := by
  have ha := dist_sq_nonneg z w
  have hb := dist_sq_nonneg x z
  have hc := dist_double z x w
  rw [sqdist_symm z x] at hc
  have he : s / t * denom w t x = s / t + s * t * squaredDistance x w := by
    unfold denom
    field_simp
  rw [he]
  have h1 : s / t + s * t * squaredDistance z w ≤ separation z s w t := by
    unfold separation
    linarith [div_pos ht hs]
  have h2 : t / s ≤ separation z s w t := by
    unfold separation
    linarith [div_pos hs ht, mul_nonneg (mul_pos hs ht).le ha]
  have h3 : t / s * (s ^ 2 * squaredDistance x z) = s * t * squaredDistance x z := by
    field_simp
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg s) hb)
  rw [h3] at h4
  unfold denom
  linarith [div_pos hs ht, mul_le_mul_of_nonneg_left hc (mul_pos hs ht).le]

lemma sep_of_interacting {z : Fin m → Space n} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (hd : 0 < δ) (hi : Interacting δ z a) {i j : Fin m} (hne : i ≠ j) :
    1 / δ ≤ separation (z i) (a i) (z j) (a j) := by
  have h := hi i j hne
  have h1 := div_pos (ha i) (ha j)
  have h2 := div_pos (ha j) (ha i)
  have h3 := mul_nonneg (mul_pos (ha i) (ha j)).le (dist_sq_nonneg (z i) (z j))
  unfold separation
  rcases h with h | h | h
  · have : 1 / δ ≤ a j / a i := (div_le_div_iff₀ hd (ha i)).mpr (by linarith)
    linarith
  · have : 1 / δ ≤ a i / a j := (div_le_div_iff₀ hd (ha j)).mpr (by linarith)
    linarith
  · have : 1 / δ ≤ a i * a j * squaredDistance (z i) (z j) :=
      (div_le_iff₀ hd).mpr (by linarith)
    linarith

lemma interacting_of_sep {z : Fin m → Space n} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (hd : 0 < δ) (hi : ∀ i j, i ≠ j → 3 / δ ≤ separation (z i) (a i) (z j) (a j)) :
    Interacting δ z a := by
  intro i j hij
  by_contra! hf
  have h1 : a j / a i < 1 / δ := (div_lt_div_iff₀ (ha i) hd).mpr (by linarith [hf.1])
  have h2 : a i / a j < 1 / δ := (div_lt_div_iff₀ (ha j) hd).mpr (by linarith [hf.2.1])
  have h3 : a i * a j * squaredDistance (z i) (z j) < 1 / δ :=
    (lt_div_iff₀ hd).mpr (by linarith [hf.2.2])
  have h := hi i j hij
  unfold separation at h
  linarith [show 3 / δ = 3 * (1 / δ) by ring]

end OMA.S_arxiv_1905_08203
end
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {s t : ℝ}

def amp (n : ℕ) : ℝ := ((n : ℝ) * (n - 2)) ^ (((n : ℝ) - 2) / 4)

def halfDim (n : ℕ) : ℝ := ((n : ℝ) - 2) / 2

lemma half_pos (hn : 3 ≤ n) : 0 < halfDim n := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold halfDim
  linarith

lemma amp_pos (hn : 3 ≤ n) : 0 < amp n := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos (mul_pos (by linarith) (by linarith)) _

lemma bubble_repr (z x : Space n) (s : ℝ) :
    bubble z s x = amp n * (s / denom z s x) ^ halfDim n := rfl

lemma bubble_center (z : Space n) (s : ℝ) : bubble z s z = amp n * s ^ halfDim n := by
  simp [bubble_repr, denom, squaredDistance]

lemma bubble_cmp (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w x : Space n)
    (h : t / s * denom z s x ≥ s / t * denom w t x) (hst : t ≤ s) :
    bubble z s x ≤ bubble w t x := by
  have h1 := denom_pos z s x
  have h2 := denom_pos w t x
  rw [bubble_repr, bubble_repr]
  apply mul_le_mul_of_nonneg_left _ (amp_pos hn).le
  apply Real.rpow_le_rpow (by positivity) _ (half_pos hn).le
  rw [div_le_div_iff₀ h1 h2]
  have ha := mul_le_mul_of_nonneg_right ((div_le_one hs).mpr hst) h1.le
  have hc : s / t * denom w t x ≤ denom z s x := by linarith
  field_simp at hc
  linarith

lemma bubble_upper (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w x : Space n)
    (h : separation z s w t ≤ 4 * (s / t * denom w t x)) :
    bubble w t x ≤ 4 ^ halfDim n * weight z s w t * bubble z s z := by
  have hd := denom_pos w t x
  have hp := sep_pos hs ht z w
  have ha : t / denom w t x ≤ 4 * (separation z s w t)⁻¹ * s := by
    field_simp at h ⊢
    linarith
  rw [bubble_repr, bubble_center]
  unfold weight
  change _ ≤ 4 ^ halfDim n * separation z s w t ^ (-halfDim n) * _
  rw [Real.rpow_neg hp.le]
  have hb := Real.rpow_le_rpow (div_pos ht hd).le ha (half_pos hn).le
  rw [Real.mul_rpow (by positivity) hs.le, Real.mul_rpow (by norm_num) (by positivity),
    Real.inv_rpow hp.le] at hb
  exact (mul_le_mul_of_nonneg_left hb (amp_pos hn).le).trans_eq (by ring)

lemma bubble_lower (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w x : Space n) :
    (2 : ℝ) ^ (-halfDim n) * weight z s w t * bubble z s x ≤ bubble w t x := by
  have hs' := denom_pos z s x
  have ht' := denom_pos w t x
  have hp := sep_pos hs ht z w
  have ha : 2⁻¹ * (separation z s w t)⁻¹ * (s / denom z s x) ≤ t / denom w t x := by
    have h := sep_lower hs ht x z w
    field_simp at h ⊢
    linarith
  rw [bubble_repr, bubble_repr]
  change _ * separation z s w t ^ (-halfDim n) * _ ≤ _
  rw [Real.rpow_neg hp.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hb := Real.rpow_le_rpow (by positivity) ha (half_pos hn).le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
    (by positivity), Real.inv_rpow hp.le, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)] at hb
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hb (amp_pos hn).le)

def peakDensity (z : Space n) (s : ℝ) (x : Space n) :=
  bubble z s x ^ criticalPower n * bubble z s z

lemma peak_nonneg (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) :
    0 ≤ peakDensity z s x :=
  mul_nonneg (Real.rpow_nonneg (bubble_pos hn hs z x).le _) (bubble_pos hn hs z z).le

lemma density_bound (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (hst : t ≤ s)
    (z w x : Space n) :
    bubble z s x ^ criticalPower n * bubble w t x ≤
      4 ^ halfDim n * weight z s w t * (peakDensity z s x + peakDensity w t x) := by
  have h1 := bubble_pos hn hs z x
  have h2 := bubble_pos hn ht w x
  have h3 := sep_pos hs ht z w
  have h4 : 0 ≤ 4 ^ halfDim n * weight z s w t := by unfold weight; positivity
  by_cases h : separation z s w t ≤ 4 * (s / t * denom w t x)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (peak_nonneg hn ht w x)) h4)
    unfold peakDensity
    rw [mul_left_comm _ _ (bubble z s z)]
    exact mul_le_mul_of_nonneg_left (bubble_upper hn hs ht z w x h) (by positivity)
  · have hc := sep_split hs ht x z w
    have hd := bubble_cmp hn hs ht z w x (by linarith) hst
    have he := bubble_upper hn ht hs w z x (by rw [sep_symm]; linarith)
    have hf : weight w t z s = weight z s w t := by unfold weight; rw [sep_symm]
    rw [hf] at he
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (peak_nonneg hn hs z x)) h4)
    have hm := Real.rpow_le_rpow h1.le hd (sub_nonneg.mpr (power_gt_one hn).le)
    have hh : bubble z s x ^ criticalPower n * bubble w t x ≤
        bubble w t x ^ criticalPower n * bubble z s x := by
      rw [Real.rpow_sub_one h1.ne', Real.rpow_sub_one h2.ne'] at hm
      exact (div_le_div_iff₀ h1 h2).mp hm
    refine hh.trans ?_
    unfold peakDensity
    rw [mul_left_comm _ _ (bubble w t w)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {s t : ℝ}

def peakMass (n : ℕ) := ∫ x, peakDensity (0 : Space n) 1 x

lemma peak_integrable (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    Integrable (peakDensity z s) volume := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : ((n : ℝ) - 2) / 2 * criticalPower n = (n + 2 : ℝ) / 2 := by
    have : 0 < (n : ℝ) - 2 := by linarith
    unfold criticalPower
    field_simp
  refine (((denom_integrable hs z (a := (n + 2 : ℝ) / 2) (by linarith)).const_mul
    (bubble z s z ^ criticalPower n)).mul_const (bubble z s z)).congr
    (Eventually.of_forall fun x => ?_)
  dsimp only [peakDensity]
  rw [bubble_factor hn hs z x, he]

lemma peakMass_pos (hn : 3 ≤ n) : 0 < peakMass n := by
  refine integral_pos_of_integrable_nonneg_nonzero
    (((bubble_smooth one_pos (0 : Space n)).continuous.rpow_const
      (fun x => Or.inl (bubble_pos hn one_pos _ x).ne')).mul continuous_const)
    (peak_integrable hn one_pos 0) (peak_nonneg hn one_pos 0) (x := 0) ?_
  exact (mul_pos (Real.rpow_pos_of_pos (bubble_pos hn one_pos 0 0) _)
    (bubble_pos hn one_pos 0 0)).ne'

lemma peak_scale (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    (∫ x, peakDensity z s x) = peakMass n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : ((n : ℝ) - 2) / 2 * criticalPower n + ((n : ℝ) - 2) / 2 = n := by
    have : 0 < (n : ℝ) - 2 := by linarith
    unfold criticalPower
    field_simp
    ring
  have hh : s ^ n = s ^ (((n : ℝ) - 2) / 2 * criticalPower n) * s ^ (((n : ℝ) - 2) / 2) := by
    rw [← Real.rpow_add hs, he, Real.rpow_natCast]
  unfold peakMass
  rw [← scale_mass hs z (peakDensity 0 1)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [peakDensity]
  rw [bubble_rescale hs z x, bubble_rescale hs z z, sub_self, smul_zero,
    Real.mul_rpow (by positivity) (bubble_pos hn one_pos _ _).le, ← Real.rpow_mul hs.le, hh]
  ring

lemma overlap_upper_ordered (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (hst : t ≤ s)
    (z w : Space n) :
    overlap z s w t ≤ 4 ^ halfDim n * (2 * peakMass n) * weight z s w t := by
  have ha := peak_integrable hn hs z
  have hb := peak_integrable hn ht w
  have hi : Integrable (fun x => 4 ^ halfDim n * weight z s w t *
      (peakDensity z s x + peakDensity w t x)) volume := (ha.add hb).const_mul _
  refine (integral_mono (interaction_integrable hn hs z (bubble_mem hn ht w)) hi
    (density_bound hn hs ht hst z w)).trans_eq ?_
  rw [integral_const_mul, integral_add ha hb, peak_scale hn hs, peak_scale hn ht]
  ring

lemma overlap_upper (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    overlap z s w t ≤ 4 ^ halfDim n * (2 * peakMass n) * weight z s w t := by
  rcases le_total t s with h | h
  · exact overlap_upper_ordered hn hs ht h z w
  · have he : weight z s w t = weight w t z s := by unfold weight; rw [sep_symm]
    rw [overlap_symm hn hs ht, he]
    exact overlap_upper_ordered hn ht hs h w z

lemma overlap_lower (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    (2 : ℝ) ^ (-halfDim n) * overlap (0 : Space n) 1 0 1 * weight z s w t ≤
      overlap z s w t := by
  have hi := interaction_integrable hn hs z (bubble_mem hn hs z)
  have ha : Integrable (fun x => (2 : ℝ) ^ (-halfDim n) * weight z s w t *
      (bubble z s x ^ criticalPower n * bubble z s x)) volume := hi.const_mul _
  refine le_trans (le_of_eq ?_) (integral_mono ha
    (interaction_integrable hn hs z (bubble_mem hn ht w)) ?_)
  · rw [integral_const_mul, ← overlap_diag hn hs z]
    unfold overlap
    ring
  · intro x
    dsimp only
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bubble_lower hn hs ht z w x)
      (Real.rpow_nonneg (bubble_pos hn hs z x).le _)

lemma overlap_comparable (hn : 3 ≤ n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (z w : Space n) (s t : ℝ), 0 < s → 0 < t →
      c * weight z s w t ≤ overlap z s w t ∧ overlap z s w t ≤ C * weight z s w t := by
  have hm := peakMass_pos hn
  exact ⟨_, _, mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    (overlap_pos hn one_pos one_pos 0 0), mul_pos
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _) (mul_pos two_pos hm),
    fun z w _ _ hs ht => ⟨overlap_lower hn hs ht z w, overlap_upper hn hs ht z w⟩⟩

end OMA.S_arxiv_1905_08203
end
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {s t : ℝ}

def scaleMode (z : Space n) (s : ℝ) (x : Space n) :=
  halfDim n * (2 / denom z s x - 1) * bubble z s x

lemma denom_one (z : Space n) (s : ℝ) (x : Space n) : 1 ≤ denom z s x :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (dist_sq_nonneg _ _))

lemma scale_derivative (hs : 0 < s) (z x : Space n) :
    HasDerivAt (fun r => bubble z r x) (scaleMode z s x / s) s := by
  have hd : HasDerivAt (fun r => denom z r x) (2 * s * squaredDistance x z) s := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
      ((((hasDerivAt_id' s).pow 2).mul_const (squaredDistance x z)).const_add 1)
  have hp := denom_pos z s x
  have hr := (hasDerivAt_id' s).fun_div hd hp.ne'
  have hb := (hr.rpow_const (p := halfDim n) (Or.inl (div_pos hs hp).ne')).const_mul (amp n)
  rw [Real.rpow_sub_one (div_pos hs hp).ne'] at hb
  convert! hb using 1
  rw [scaleMode, bubble_repr]
  unfold denom at *
  field_simp
  ring

lemma scale_abs (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) :
    |scaleMode z s x| ≤ halfDim n * bubble z s x := by
  have h := denom_one z s x
  have hp := denom_pos z s x
  have hu := bubble_pos hn hs z x
  have ha := half_pos hn
  have h1 : 2 / denom z s x ≤ 2 := by rw [div_le_iff₀ hp]; linarith
  have h2 : 0 < 2 / denom z s x := by positivity
  rw [scaleMode, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hu]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.le (abs_le.mpr
    ⟨by linarith, by linarith⟩)) hu.le

lemma scale_integrable (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    Integrable (fun x => bubble w t x ^ criticalPower n * scaleMode z s x) volume := by
  refine ((interaction_integrable hn ht w (bubble_mem hn hs z)).const_mul
    (halfDim n)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · have hc : Continuous (scaleMode z s) :=
      (continuous_const.mul ((continuous_const.div (denom_smooth z s).continuous
        (fun x => (denom_pos z s x).ne')).sub continuous_const)).mul (bubble_smooth hs z).continuous
    exact (((bubble_smooth ht w).continuous.rpow_const
      (fun x => Or.inl (bubble_pos hn ht w x).ne')).mul hc).aestronglyMeasurable
  · have hp := Real.rpow_pos_of_pos (bubble_pos hn ht w x) (criticalPower n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, mul_left_comm (halfDim n)]
    exact mul_le_mul_of_nonneg_left (scale_abs hn hs z x) hp.le

lemma near_power (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (hst : t ≤ s)
    (z w x : Space n) (hsep : 128 ≤ separation z s w t) (hd : denom z s x ≤ 8) :
    bubble w t x ^ (criticalPower n - 1) ≤
      (1 / 8 : ℝ) * bubble z s x ^ (criticalPower n - 1) := by
  have h1 := sep_split hs ht x z w
  have h2 := mul_le_of_le_one_left (denom_pos z s x).le ((div_le_one hs).mpr hst)
  have h3 : 4 * (t / denom w t x) ≤ s / denom z s x := by
    have hp := denom_pos w t x
    have hq := denom_pos z s x
    have h : 4 * denom z s x ≤ s / t * denom w t x := by linarith
    field_simp at h ⊢
    linarith
  have hp := bubble_pos hn hs z x
  have hq := bubble_pos hn ht w x
  have hp' := bubble_power hn hs z x
  have hq' := bubble_power hn ht w x
  rw [Real.rpow_sub_one hq.ne', Real.rpow_sub_one hp.ne', hp', hq']
  have hd1 := denom_pos z s x
  have hd2 := denom_pos w t x
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : (t / denom w t x) ^ 2 ≤ 1 / 8 * (s / denom z s x) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h3 2, sq_nonneg (t / denom w t x)]
  have ha := mul_le_mul_of_nonneg_left he (show 0 ≤ (n : ℝ) * (n - 2) from
    mul_nonneg (by positivity) (by linarith))
  convert! ha using 1 <;> field_simp

lemma scale_pointwise (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (hst : t ≤ s)
    (z w x : Space n) (hsep : 128 ≤ separation z s w t) :
    bubble w t x ^ criticalPower n * scaleMode z s x ≤
      halfDim n * ((1 / 4 : ℝ) * (bubble z s x ^ criticalPower n * bubble w t x) -
        (3 / 4 : ℝ) * (bubble w t x ^ criticalPower n * bubble z s x)) := by
  have h1 := bubble_pos hn hs z x
  have h2 := bubble_pos hn ht w x
  have h3 := denom_pos z s x
  have hp := Real.rpow_pos_of_pos h1 (criticalPower n)
  have hq := Real.rpow_pos_of_pos h2 (criticalPower n)
  have he : 2 / denom z s x * (bubble w t x ^ criticalPower n * bubble z s x) ≤
      1 / 4 * (bubble z s x ^ criticalPower n * bubble w t x) +
      1 / 4 * (bubble w t x ^ criticalPower n * bubble z s x) := by
    rcases le_total (denom z s x) 8 with hd | hd
    · have hh := near_power hn hs ht hst z w x hsep hd
      rw [Real.rpow_sub_one h1.ne', Real.rpow_sub_one h2.ne'] at hh
      field_simp at hh
      have hc : 2 / denom z s x ≤ 2 := by rw [div_le_iff₀ h3]; linarith [denom_one z s x]
      linarith [mul_le_mul_of_nonneg_right hc (mul_pos hq h1).le, mul_pos hq h1]
    · have hc : 2 / denom z s x ≤ 1 / 4 := by rw [div_le_iff₀ h3]; linarith
      linarith [mul_le_mul_of_nonneg_right hc (mul_pos hq h1).le, mul_pos hp h2]
  unfold scaleMode
  linarith [mul_le_mul_of_nonneg_left he (half_pos hn).le]

lemma scale_overlap_negative (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (hst : t ≤ s)
    (z w : Space n) (hsep : 128 ≤ separation z s w t) :
    (∫ x, bubble w t x ^ criticalPower n * scaleMode z s x) ≤
      -(halfDim n / 2) * overlap z s w t := by
  have hi := interaction_integrable hn hs z (bubble_mem hn ht w)
  have hj := interaction_integrable hn ht w (bubble_mem hn hs z)
  have hh := integral_mono (scale_integrable hn hs ht z w)
    (((hi.const_mul (1 / 4 : ℝ)).sub (hj.const_mul (3 / 4 : ℝ))).const_mul (halfDim n))
    (scale_pointwise hn hs ht hst z w · hsep)
  simp only [Pi.sub_apply] at hh
  rw [integral_const_mul, integral_sub (hi.const_mul _) (hj.const_mul _),
    integral_const_mul, integral_const_mul] at hh
  have he := overlap_symm hn hs ht z w
  unfold overlap at he ⊢
  rw [← he] at hh
  linarith
end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {s t : ℝ}

lemma nearby_bound (hn : 3 ≤ n) (hs : 0 < s) (ht : s / 2 < t) (ht' : t < 2 * s)
    (z x : Space n) :
    bubble z t x ≤ (8 : ℝ) ^ halfDim n * bubble z s x := by
  have hp : 0 < t := by linarith
  have hd := denom_pos z s x
  have he := denom_pos z t x
  have hc : denom z s x ≤ 4 * denom z t x := by
    unfold denom
    have ha : s ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right ha (dist_sq_nonneg x z)]
  have hh : t / denom z t x ≤ 8 * (s / denom z s x) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right ht'.le hd.le, mul_le_mul_of_nonneg_left hc hs.le]
  have h := Real.rpow_le_rpow (div_pos hp he).le hh (half_pos hn).le
  rw [Real.mul_rpow (by norm_num) (div_pos hs hd).le] at h
  rw [bubble_repr, bubble_repr, mul_left_comm (8 ^ halfDim n)]
  exact mul_le_mul_of_nonneg_left h (amp_pos hn).le

lemma overlap_derivative (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    HasDerivAt (fun r => overlap w t z r)
      ((∫ x, bubble w t x ^ criticalPower n * scaleMode z s x) / s) s := by
  let F := fun r x => bubble w t x ^ criticalPower n * bubble z r x
  let G := fun r x => bubble w t x ^ criticalPower n * scaleMode z r x / r
  let C := 2 * halfDim n * (8 : ℝ) ^ halfDim n / s
  have hi := interaction_integrable hn ht w (bubble_mem hn hs z)
  have hh : Set.Ioo (s / 2) (2 * s) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have hm : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) volume := by
    filter_upwards [lt_mem_nhds hs] with r hr
    exact (interaction_integrable hn ht w (bubble_mem hn hr z)).1
  have hG : AEStronglyMeasurable (G s) volume := ((scale_integrable hn hs ht z w).div_const s).1
  have hbound : ∀ᵐ x ∂volume, ∀ r ∈ Set.Ioo (s / 2) (2 * s), ‖G r x‖ ≤ C * F s x := by
    refine Eventually.of_forall fun x r hr => ?_
    have hp : 0 < r := by linarith [hr.1]
    have ha := Real.rpow_pos_of_pos (bubble_pos hn ht w x) (criticalPower n)
    have hb := half_pos hn
    have hv := bubble_pos hn hs z x
    have hc : |scaleMode z r x| ≤ halfDim n * ((8 : ℝ) ^ halfDim n * bubble z s x) :=
      (scale_abs hn hp z x).trans (mul_le_mul_of_nonneg_left
        (nearby_bound hn hs hr.1 hr.2 z x) hb.le)
    have hd : 1 / r ≤ 2 / s := (div_le_div_iff₀ hp hs).mpr (by linarith [hr.1])
    unfold F G C
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hp]
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul hc hd (by positivity) (by positivity)) ha.le
    convert! hu using 1 <;> ring
  have hdiff : ∀ᵐ x ∂volume, ∀ r ∈ Set.Ioo (s / 2) (2 * s), HasDerivAt (F · x) (G r x) r := by
    refine Eventually.of_forall fun x r hr => ?_
    have hp : 0 < r := by linarith [hr.1]
    unfold F G
    rw [mul_div_assoc]
    exact (scale_derivative hp z x).const_mul _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hh hm hi hG hbound (hi.const_mul C) hdiff).2
  unfold G at h
  rw [integral_div] at h
  exact h

lemma overlap_max (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    overlap z s w t ≤ overlap z s z s := by
  have h : 2 * overlap z s w t ≤ overlap z s z s + overlap w t w t := by
    rw [overlap_gradient hn hs ht, overlap_gradient hn hs hs, overlap_gradient hn ht ht,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := bubble_grad_mem hn hs z i
    have hj := bubble_grad_mem hn ht w i
    have ha : Integrable (fun x => bubbleGradient z s x i * bubbleGradient z s x i) volume :=
      hi.integrable_mul hi
    have hb : Integrable (fun x => bubbleGradient w t x i * bubbleGradient w t x i) volume :=
      hj.integrable_mul hj
    rw [← integral_add ha hb, ← integral_const_mul]
    apply integral_mono ((hi.integrable_mul hj).const_mul 2) (ha.add hb)
    intro x
    simp only [Pi.mul_apply, Pi.add_apply]
    nlinarith [sq_nonneg (bubbleGradient z s x i - bubbleGradient w t x i)]
  rw [overlap_diag hn ht, ← overlap_diag hn hs z] at h
  linarith

lemma scale_self (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    (∫ x, bubble z s x ^ criticalPower n * scaleMode z s x) = 0 := by
  have hm : IsLocalMax (fun r => overlap z s z r) s := by
    filter_upwards [lt_mem_nhds hs] with r hr
    exact overlap_max hn hs hr z z
  exact (div_eq_zero_iff.mp ((overlap_derivative hn hs hs z z).deriv.symm.trans
    hm.deriv_eq_zero)).resolve_right hs.ne'

end OMA.S_arxiv_1905_08203
end
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

def scalePair (z : Space n) (s : ℝ) (w : Space n) (t : ℝ) :=
  ∫ x, bubble w t x ^ criticalPower n * scaleMode z s x

lemma scalePair_bound (hn : 3 ≤ n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    |scalePair z s w t| ≤ halfDim n * overlap w t z s := by
  unfold scalePair overlap
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (scale_integrable hn hs ht z w).norm
    ((interaction_integrable hn ht w (bubble_mem hn hs z)).const_mul _) ?_)
  intro x
  dsimp only
  have hp := Real.rpow_pos_of_pos (bubble_pos hn ht w x) (criticalPower n)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, mul_left_comm (halfDim n)]
  exact mul_le_mul_of_nonneg_left (scale_abs hn hs z x) hp.le

def priority (s : Fin m → ℝ) (i : Fin m) : ℝ :=
  4 ^ (Finset.univ.filter fun j => s j < s i).card

lemma priority_bounds (s : Fin m → ℝ) (i : Fin m) : 1 ≤ priority s i ∧ priority s i ≤ 4 ^ m := by
  unfold priority
  refine ⟨one_le_pow₀ (by norm_num), pow_le_pow_right₀ (by norm_num) ?_⟩
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma priority_order {s : Fin m → ℝ} {i j : Fin m} (h : s j < s i) :
    4 * priority s j ≤ priority s i := by
  have hs : (Finset.univ.filter fun k => s k < s j) ⊂
      (Finset.univ.filter fun k => s k < s i) := by
    constructor
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_trans (Finset.mem_filter.mp hk).2 h⟩
    · intro hf
      have hj := hf (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      exact lt_irrefl _ (Finset.mem_filter.mp hj).2
  unfold priority
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (Finset.card_lt_card hs)

def weightedPair (z : Fin m → Space n) (s : Fin m → ℝ) (i j : Fin m) : ℝ :=
  priority s i * scalePair (z i) (s i) (z j) (s j)

lemma ordered_force (hn : 3 ≤ n) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    (z : Fin m → Space n) {i j : Fin m} (h : s j ≤ s i)
    (hd : 128 ≤ separation (z i) (s i) (z j) (s j)) :
    halfDim n / 4 * overlap (z i) (s i) (z j) (s j) ≤
      -(weightedPair z s i j + weightedPair z s j i) := by
  have ha := (priority_bounds s i).1
  have hb := (priority_bounds s j).1
  have hp := mul_pos (half_pos hn) (overlap_pos hn (hs i) (hs j) (z i) (z j))
  have hi : scalePair (z i) (s i) (z j) (s j) ≤
      -(halfDim n / 2) * overlap (z i) (s i) (z j) (s j) :=
    scale_overlap_negative hn (hs i) (hs j) h _ _ hd
  have hu := mul_le_mul_of_nonneg_left hi (show 0 ≤ priority s i by linarith)
  have hw := mul_le_mul_of_nonneg_right ha hp.le
  unfold weightedPair
  rcases h.eq_or_lt with he | hl
  · have hj : scalePair (z j) (s j) (z i) (s i) ≤
        -(halfDim n / 2) * overlap (z j) (s j) (z i) (s i) :=
      scale_overlap_negative hn (hs j) (hs i) he.ge _ _ (by rw [sep_symm]; exact hd)
    rw [overlap_symm hn (hs j) (hs i)] at hj
    linarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ priority s j by linarith),
      mul_le_mul_of_nonneg_right hb hp.le]
  · have hj := (le_abs_self _).trans (scalePair_bound hn (hs j) (hs i) (z j) (z i))
    linarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ priority s j by linarith),
      mul_le_mul_of_nonneg_right (priority_order hl) hp.le]

def scaleSum (z : Fin m → Space n) (s : Fin m → ℝ) (i : Fin m) :=
  ∑ j, if i = j then 0 else scalePair (z i) (s i) (z j) (s j)

def force (z : Fin m → Space n) (s : Fin m → ℝ) (i j : Fin m) :=
  if i = j then 0 else -weightedPair z s i j

lemma force_sum (z : Fin m → Space n) (s : Fin m → ℝ) (i : Fin m) :
    ∑ j, force z s i j = -(priority s i * scaleSum z s i) := by
  unfold scaleSum
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [force, weightedPair, h]

lemma force_le (hn : 3 ≤ n) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    (z : Fin m → Space n) {i j : Fin m} (hne : i ≠ j)
    (hd : 128 ≤ separation (z i) (s i) (z j) (s j)) :
    halfDim n / 4 * overlap (z i) (s i) (z j) (s j) ≤ force z s i j + force z s j i := by
  rw [force, force, if_neg hne, if_neg (Ne.symm hne), ← neg_add]
  rcases le_total (s j) (s i) with h | h
  · exact ordered_force hn hs z h hd
  · rw [overlap_symm hn (hs i) (hs j), add_comm]
    exact ordered_force hn hs z h (by rw [sep_symm]; exact hd)

lemma pair_from_scale_tests (hn : 3 ≤ n) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    (z : Fin m → Space n) (hd : Interacting (1 / 128) z s)
    {R : ℝ} (hr : 0 ≤ R) (ht : ∀ i, |scaleSum z s i| ≤ R) {i j : Fin m} (hne : i ≠ j) :
    overlap (z i) (s i) (z j) (s j) ≤ (8 * m * 4 ^ m / halfDim n) * R := by
  have hsep (a b : Fin m) (hab : a ≠ b) : 128 ≤ separation (z a) (s a) (z b) (s b) := by
    simpa using sep_of_interacting hs (by norm_num) hd hab
  let F := fun a b => force z s a b + force z s b a
  have hp (a b : Fin m) : 0 ≤ F a b := by
    by_cases h : a = b
    · simp [F, force, h]
    · exact (mul_pos (div_pos (half_pos hn) (by norm_num))
        (overlap_pos hn (hs a) (hs b) (z a) (z b))).le.trans (force_le hn hs z h (hsep a b h))
  have h1 : F i j ≤ ∑ a, ∑ b, F a b :=
    le_trans (Finset.single_le_sum (f := F i) (fun b _ => hp i b) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun a => ∑ b, F a b)
        (fun a _ => Finset.sum_nonneg fun b _ => hp a b) (Finset.mem_univ i))
  have h2 : ∑ a, ∑ b, F a b = 2 * ∑ a, ∑ b, force z s a b := by
    simp only [F, Finset.sum_add_distrib, two_mul]
    congr 1
    rw [Finset.sum_comm]
  have h3 : ∑ a, ∑ b, force z s a b ≤ m * (4 ^ m * R) := by
    have haux (a : Fin m) : ∑ b, force z s a b ≤ 4 ^ m * R := by
      rw [force_sum, ← mul_neg]
      have hw := priority_bounds s a
      exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (ht a))
        (by linarith : 0 ≤ priority s a) |>.trans (mul_le_mul_of_nonneg_right hw.2 hr)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => haux a)
  rw [h2] at h1
  have h4 := (force_le hn hs z hne (hsep i j hne)).trans h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hn)]
  linarith

end OMA.S_arxiv_1905_08203
end

open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n k : ℕ}

def modeEigenvalue (n k : ℕ) : ℝ :=
  (k * ((k : ℝ) + n - 1) + n * ((n : ℝ) - 2) / 4) / (n * ((n : ℝ) - 2) / 4)

lemma mode_zero (hn : 3 ≤ n) : modeEigenvalue n 0 = 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 < (n : ℝ) * (n - 2) / 4 := by nlinarith
  simp [modeEigenvalue, h.ne']

lemma mode_one (hn : 3 ≤ n) : modeEigenvalue n 1 = criticalPower n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 < (n : ℝ) - 2 := by linarith
  have h' : 0 < (n : ℝ) := by linarith
  unfold modeEigenvalue criticalPower
  rw [Nat.cast_one]
  field_simp
  ring

lemma mode_high (hn : 3 ≤ n) (hk : 2 ≤ k) :
    ((n : ℝ) + 4) / n * criticalPower n ≤ modeEigenvalue n k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h : 0 < (n : ℝ) - 2 := by linarith
  have h' : 0 < (n : ℝ) := by linarith
  unfold modeEigenvalue criticalPower
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ (k : ℝ) + n + 1 by positivity)]

section Modes
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma orthogonal_norm_sq (f : Fin k → E) (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) :
    ‖∑ i, f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
  · exact fun j _ hj => hf i j (Ne.symm hj)
  · simp

lemma finite_modes (x : E) (y : F) (f : Fin k → E) (w : Fin k → F) (l : Fin k → ℝ)
    {L : ℝ} (hL : 0 < L) (hl : ∀ i, L ≤ l i)
    (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0)
    (hw : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ = 0)
    (hdiag : ∀ i, ‖f i‖ ^ 2 = l i * ‖w i‖ ^ 2)
    (hpair : ∀ i, ⟪x, f i⟫_ℝ = l i * ⟪y, w i⟫_ℝ) :
    L * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + L * ‖y - ∑ i, w i‖ ^ 2 := by
  let u := fun i => (L / l i) • f i
  have hp (i) := lt_of_lt_of_le hL (hl i)
  have hu (i j) (h : i ≠ j) : ⟪u i, u j⟫_ℝ = 0 := by
    simp [u, real_inner_smul_left, real_inner_smul_right, hf i j h]
  have hb (i) : ‖u i‖ ^ 2 ≤ L * ‖w i‖ ^ 2 := by
    rw [show u i = (L / l i) • f i from rfl, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, hdiag]
    have hi := hp i
    have he : (L / l i) ^ 2 * (l i * ‖w i‖ ^ 2) = (L / l i) * (L * ‖w i‖ ^ 2) := by
      field_simp
    rw [he]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hi).mpr (hl i))
  have h1 : ‖∑ i, u i‖ ^ 2 ≤ L * ‖∑ i, w i‖ ^ 2 := by
    rw [orthogonal_norm_sq u hu, orthogonal_norm_sq w hw, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hb i
  have h2 : ⟪x, ∑ i, u i⟫_ℝ = L * ⟪y, ∑ i, w i⟫_ℝ := by
    rw [inner_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold u
    rw [real_inner_smul_right, hpair, ← mul_assoc, div_mul_cancel₀ _ (hp i).ne']
  have h3 := sq_nonneg ‖x - ∑ i, u i‖
  rw [norm_sub_sq_real, h2] at h3
  rw [norm_sub_sq_real]
  linarith

def HighModes (n : ℕ) (x : E) (y : F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (f : Fin k → E) (w : Fin k → F) (d : Fin k → ℕ),
    (∀ i, 2 ≤ d i) ∧
    (∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) ∧ (∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ = 0) ∧
    (∀ i, ‖f i‖ ^ 2 = modeEigenvalue n (d i) * ‖w i‖ ^ 2) ∧
    (∀ i, ⟪x, f i⟫_ℝ = modeEigenvalue n (d i) * ⟪y, w i⟫_ℝ) ∧
    ‖y - ∑ i, w i‖ ^ 2 ≤ ε

lemma high_mode_gap (hn : 3 ≤ n) (x : E) (y : F) (h : HighModes n x y) :
    4 / ((n : ℝ) + 4) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - criticalPower n * ‖y‖ ^ 2 := by
  let L := ((n : ℝ) + 4) / n * criticalPower n
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < criticalPower n := by linarith [power_gt_one hn]
  have hL : 0 < L := by unfold L; positivity
  have hb : L * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    apply small_error (C := L)
    intro ε hε
    obtain ⟨k, f, w, d, hd, hf, hw, hdiag, hpair, he⟩ := h ε hε
    exact (finite_modes x y f w (fun i => modeEigenvalue n (d i)) hL
      (fun i => mode_high hn (hd i)) hf hw hdiag hpair).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hL.le))
  unfold L at hb
  have hn0 : 0 < (n : ℝ) := by linarith
  field_simp at hb ⊢
  linarith
end Modes

abbrev GradSpace (n : ℕ) :=
  PiLp 2 (fun _ : Fin n => Lp ℝ 2 (volume : Measure (Space n)))

def gradVector {g : Space n → Space n} (hg : ∀ i, MemLp (fun x => g x i) 2 volume) :
    GradSpace n :=
  WithLp.toLp 2 (fun i => (hg i).toLp _)

lemma gradVector_norm {g : Space n → Space n} (hg : ∀ i, MemLp (fun x => g x i) 2 volume) :
    ‖gradVector hg‖ = gradientNorm g := by
  rw [← components_norm hg, EuclideanSpace.norm_eq, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(hg i).toLp _‖ ^ 2 = ‖lpNorm (fun x => g x i) 2 volume‖ ^ 2
  rw [Lp.norm_toLp, toReal_eLpNorm (hg i).1, Real.norm_eq_abs, abs_of_nonneg lpNorm_nonneg]

lemma gap_of_high_modes (hn : 3 ≤ n) {g : Space n → Space n}
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    {v : Space n → ℝ} (hv : MemLp v 2 volume)
    (hm : HighModes n (gradVector hg) (hv.toLp v)) :
    4 / ((n : ℝ) + 4) * gradientNorm g ^ 2 ≤
      gradientNorm g ^ 2 - criticalPower n * ∫ x, v x ^ 2 := by
  have h := high_mode_gap hn _ _ hm
  rw [gradVector_norm, Lp.norm_toLp, toReal_eLpNorm hv.1,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hv.1] at h
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h
  exact h

lemma bubble_gap_of_modes (hn : 3 ≤ n) {s : ℝ} (hs : 0 < s) (z : Space n)
    {v : Space n → ℝ} {g : Space n → Space n} (hw : HasWeakGradient v g)
    (hv : MemLp (fun x => Real.sqrt (bubble z s x ^ (criticalPower n - 1)) * v x) 2 volume)
    (hm : HighModes n (gradVector hw.2.1) (hv.toLp _)) :
    4 / ((n : ℝ) + 4) * gradientNorm g ^ 2 ≤ gradientNorm g ^ 2 -
      criticalPower n * ∫ x, bubble z s x ^ (criticalPower n - 1) * v x ^ 2 := by
  have he (x : Space n) : (Real.sqrt (bubble z s x ^ (criticalPower n - 1)) * v x) ^ 2 =
      bubble z s x ^ (criticalPower n - 1) * v x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg (bubble_pos hn hs z x).le _)]
  have h := gap_of_high_modes hn hw.2.1 hv hm
  simp_rw [he] at h
  exact h

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

def totalPair (z : Fin m → Space n) (s : Fin m → ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else overlap (z i) (s i) (z j) (s j)

lemma totalPair_nonneg (hn : 3 ≤ n) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    (z : Fin m → Space n) : 0 ≤ totalPair z s := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  · exact (overlap_pos hn (hs i) (hs j) _ _).le

lemma le_totalPair (hn : 3 ≤ n) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    (z : Fin m → Space n) {i j : Fin m} (hij : i ≠ j) :
    overlap (z i) (s i) (z j) (s j) ≤ totalPair z s := by
  let F := fun a b => if a = b then 0 else overlap (z a) (s a) (z b) (s b)
  have h (a b : Fin m) : 0 ≤ F a b := by
    unfold F
    split
    · exact le_rfl
    · exact (overlap_pos hn (hs a) (hs b) _ _).le
  have he : F i j = overlap (z i) (s i) (z j) (s j) := if_neg hij
  rw [← he]
  exact le_trans (Finset.single_le_sum (f := F i) (fun b _ => h i b) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun a => ∑ b, F a b)
      (fun a _ => Finset.sum_nonneg fun b _ => h a b) (Finset.mem_univ i))

def scaleCost (n m : ℕ) : ℝ := 1 + m * (m * (8 * m * 4 ^ m / halfDim n))

lemma scaleCost_pos (hn : 3 ≤ n) (m : ℕ) : 0 < scaleCost n m := by
  have := half_pos hn
  unfold scaleCost
  positivity

lemma totalPair_bound (hn : 3 ≤ n) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    (z : Fin m → Space n) (hd : Interacting (1 / 128) z s)
    {R : ℝ} (hr : 0 ≤ R) (ht : ∀ i, |scaleSum z s i| ≤ R) :
    totalPair z s ≤ scaleCost n m * R := by
  have := half_pos hn
  have h (i j : Fin m) : (if i = j then 0 else overlap (z i) (s i) (z j) (s j)) ≤
      (8 * m * 4 ^ m / halfDim n) * R := by
    split
    · positivity
    · exact pair_from_scale_tests hn hs z hd hr ht ‹i ≠ j›
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hi
  unfold totalPair scaleCost
  linarith

def tolerance (A K : ℝ) := 1 / (2 * (A + 1) * K)

def finalConst (A K B : ℝ) := 2 * (A + (A + 1) * K * B)

lemma absorb {E Q R A K B : ℝ} (ha : 0 < A) (hk : 0 < K)
    (he : E ≤ A * (R + Q)) (hq : Q ≤ K * (B * R + tolerance A K * (E + Q))) :
    E + Q ≤ finalConst A K B * R := by
  have hc : (A + 1) * K * tolerance A K = 1 / 2 := by
    unfold tolerance
    field_simp
  have h := mul_le_mul_of_nonneg_left hq (show 0 ≤ A + 1 by positivity)
  unfold finalConst
  linarith [congrArg (fun c => c * (E + Q)) hc]

lemma close_estimate (hn : 3 ≤ n) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    (z : Fin m → Space n) (hd : Interacting (1 / 128) z s)
    {E R A B : ℝ} (ha : 0 < A) (hb : 0 < B) (hr : 0 ≤ R) (he0 : 0 ≤ E)
    (he : E ≤ A * (R + totalPair z s))
    (ht : ∀ i, |scaleSum z s i| ≤ B * R +
      tolerance A (scaleCost n m) * (E + totalPair z s)) :
    E ≤ finalConst A (scaleCost n m) B * R ∧
      ∀ i j, i ≠ j → overlap (z i) (s i) (z j) (s j) ≤ finalConst A (scaleCost n m) B * R := by
  have hk := scaleCost_pos hn m
  have hq := totalPair_nonneg hn hs z
  have hh := totalPair_bound hn hs z hd (by unfold tolerance; positivity) ht
  have h := absorb ha hk he hh
  exact ⟨le_trans (le_add_of_nonneg_right hq) h, fun _ _ hij =>
    (le_totalPair hn hs z hij).trans ((le_add_of_nonneg_left he0).trans h)⟩

def TestedEstimates (n m : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η → ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
    ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
    ∀ (z : Fin m → Space n) (s : Fin m → ℝ), (∀ i, 0 < s i) →
      Interacting δ z s → gradientError g z s ≤ δ →
      ∃ (w : Fin m → Space n) (t : Fin m → ℝ), (∀ i, 0 < t i) ∧
        Interacting (1 / 128) w t ∧
        gradientError g w t ≤ A * (residualNorm u g + totalPair w t) ∧
        ∀ i, |scaleSum w t i| ≤ B * residualNorm u g +
          η * (gradientError g w t + totalPair w t)

lemma stability_of_tests (hn : 3 ≤ n) (h : TestedEstimates n m) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
        ∀ (z : Fin m → Space n) (s : Fin m → ℝ),
          (∀ i, 0 < s i) → Interacting δ z s → gradientError g z s ≤ δ →
          ∃ (newCenter : Fin m → Space n) (newScale : Fin m → ℝ),
            let bound := C * residualNorm u g
            (∀ i, 0 < newScale i) ∧ gradientError g newCenter newScale ≤ bound ∧
            ∀ i j, i ≠ j →
              (∫ x, Real.rpow (bubble (newCenter i) (newScale i) x) (criticalPower n) *
                bubble (newCenter j) (newScale j) x) ≤ bound := by
  obtain ⟨A, ha, hA⟩ := h
  have hk := scaleCost_pos hn m
  obtain ⟨δ, B, hδ, hb, hB⟩ := hA (tolerance A (scaleCost n m)) (by unfold tolerance; positivity)
  refine ⟨δ, finalConst A (scaleCost n m) B, hδ, by unfold finalConst; positivity, ?_⟩
  intro u g hu z s hs hd he
  obtain ⟨w, t, ht, hw, h1, h2⟩ := hB u g hu z s hs hd he
  exact ⟨w, t, ht, close_estimate hn ht w hw ha hb (residual_nonneg hn hu)
    (grad_nonneg _) h1 h2⟩

lemma one_bubble_no_pairs (z : Fin 1 → Space n) (s : Fin 1 → ℝ) :
    totalPair z s = 0 ∧ ∀ i, scaleSum z s i = 0 := by
  simp [totalPair, scaleSum]

lemma exact_one_bubble (hn : 3 ≤ n) (hu : HasWeakGradient u g) (z : Fin 1 → Space n)
    (s : Fin 1 → ℝ) (hs : ∀ i, 0 < s i) (he : gradientError g z s = 0)
    {C : ℝ} (hc : 0 < C) :
    ∃ (w : Fin 1 → Space n) (t : Fin 1 → ℝ), (∀ i, 0 < t i) ∧
      gradientError g w t ≤ C * residualNorm u g ∧
      ∀ i j, i ≠ j → overlap (w i) (t i) (w j) (t j) ≤ C * residualNorm u g := by
  exact ⟨z, s, hs, he.le.trans (mul_nonneg hc.le (residual_nonneg hn hu)),
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩

lemma bubble_grad_norm (hn : 3 ≤ n) {s : ℝ} (hs : 0 < s) (z : Space n) :
    gradientNorm (bubbleGradient z s) = Real.sqrt (overlap (0 : Space n) 1 0 1) := by
  rw [← overlap_diag hn hs z, overlap_gradient hn hs hs, gradientNorm,
    integral_finsetSum _ (f := fun i x => bubbleGradient z s x i ^ 2)
      (fun i _ => (bubble_grad_mem hn hs z i).integrable_sq)]
  simp only [sq]

lemma grad_sum_bound (f : Fin m → Space n → Space n)
    (hf : ∀ i j, MemLp (fun x => f i x j) 2 volume) (I : Finset (Fin m)) :
    gradientNorm (∑ i ∈ I, f i) ≤ ∑ i ∈ I, gradientNorm (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [gradientNorm]
  | @insert i I hi ih =>
    have hh : ∀ j, MemLp (fun x => (∑ k ∈ I, f k) x j) 2 volume := by
      intro j
      simp only [Finset.sum_apply]
      exact memLp_finsetSum _ (f := fun k x => f k x j) (fun k _ => hf k j)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (grad_triangle (hf i) hh).trans (add_le_add le_rfl ih)

lemma remove_coefficients (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (z : Fin m → Space n) (s c : Fin m → ℝ) (hs : ∀ i, 0 < s i) :
    gradientError g z s ≤ gradientNorm (g - ∑ i, c i • bubbleGradient (z i) (s i)) +
      (∑ i, |c i - 1|) * Real.sqrt (overlap (0 : Space n) 1 0 1) := by
  let f := fun i => bubbleGradient (z i) (s i)
  have hf (a : Fin m → ℝ) (i : Fin m) (j : Fin n) :
      MemLp (fun x => (a i • f i) x j) 2 volume :=
    (bubble_grad_mem hn (hs i) (z i) j).const_smul (a i)
  have hg : ∀ j, MemLp (fun x => (g - ∑ i, c i • f i) x j) 2 volume := by
    intro j
    simp only [Pi.sub_apply, Finset.sum_apply]
    exact (hu.2.1 j).sub (memLp_finsetSum _ (f := fun i x => (c i • f i) x j)
      (fun i _ => hf c i j))
  have hh : ∀ j, MemLp (fun x => (∑ i, (c i - 1) • f i) x j) 2 volume := by
    intro j
    simp only [Finset.sum_apply]
    exact memLp_finsetSum _ (f := fun i x => ((c i - 1) • f i) x j)
      (fun i _ => hf (fun k => c k - 1) i j)
  have he : (fun x j => g x j - ∑ i, f i x j) =
      (g - ∑ i, c i • f i) + ∑ i, (c i - 1) • f i := by
    ext x j
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, sub_mul, one_mul, Finset.sum_sub_distrib]
    ring
  change gradientNorm (fun x j => g x j - ∑ i, f i x j) ≤ _
  rw [he]
  refine (grad_triangle hg hh).trans (add_le_add le_rfl ?_)
  refine (grad_sum_bound (fun i => (c i - 1) • f i) (hf (fun i => c i - 1)) _).trans_eq ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [grad_smul, bubble_grad_norm hn (hs i)]

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

lemma weak_test_lhs (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hφ : IsTest φ) (i : Fin n) :
    Integrable (fun x => u x * partialDeriv φ x i) volume := by
  have := dual_holder hn
  have hi : MemLp (fun x => partialDeriv φ x i) (dualCrit n) volume :=
    (partial_cont hφ i).memLp_of_hasCompactSupport (partial_compact hφ i)
  exact (show MemLp u (crit n) volume from hu.1).integrable_mul hi

lemma weak_test_rhs (hu : HasWeakGradient u g) (hφ : IsTest φ) (i : Fin n) :
    Integrable (fun x => g x i * φ x) volume :=
  (hu.2.1 i).integrable_mul (test_mem hφ 2)

lemma weak_add (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hv : HasWeakGradient v h) :
    HasWeakGradient (u + v) (g + h) := by
  refine ⟨hu.1.add hv.1, fun i => (hu.2.1 i).add (hv.2.1 i), fun ψ hψ i => ?_⟩
  simp only [Pi.add_apply, add_mul, integral_add (weak_test_lhs hn hu hψ i)
    (weak_test_lhs hn hv hψ i), integral_add (weak_test_rhs hu hψ i) (weak_test_rhs hv hψ i),
    hu.2.2 ψ hψ i, hv.2.2 ψ hψ i, neg_add]

lemma weak_smul (hu : HasWeakGradient u g) (c : ℝ) :
    HasWeakGradient (c • u) (c • g) := by
  refine ⟨hu.1.const_smul c, fun i => (hu.2.1 i).const_smul c, fun ψ hψ i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hu.2.2 ψ hψ i, mul_neg]

lemma weak_sub (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hv : HasWeakGradient v h) :
    HasWeakGradient (u - v) (g - h) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using weak_add hn hu (weak_smul hv (-1))

lemma weak_zero (n : ℕ) :
    HasWeakGradient (0 : Space n → ℝ) (0 : Space n → Space n) := by
  exact ⟨MemLp.zero, fun _ => MemLp.zero', fun _ _ _ => by simp⟩

lemma weak_sum (hn : 3 ≤ n) (f : Fin m → Space n → ℝ) (G : Fin m → Space n → Space n)
    (hf : ∀ i, HasWeakGradient (f i) (G i)) (I : Finset (Fin m)) :
    HasWeakGradient (∑ i ∈ I, f i) (∑ i ∈ I, G i) := by
  induction I using Finset.induction_on with
  | empty => simpa using weak_zero n
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact weak_add hn (hf i) ih

lemma remainder_weak (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (z : Fin m → Space n) (s c : Fin m → ℝ) (hs : ∀ i, 0 < s i) :
    HasWeakGradient (u - ∑ i, c i • bubble (z i) (s i))
      (g - ∑ i, c i • bubbleGradient (z i) (s i)) :=
  weak_sub hn hu (weak_sum hn _ _ (fun i => weak_smul (bubble_weak hn (hs i) (z i)) (c i)) _)

lemma partial_smul (hφ : IsTest φ) (c : ℝ) :
    partialDeriv (c • φ) = c • partialDeriv φ := by
  ext x i
  unfold partialDeriv
  rw [fderiv_const_smul (hφ.1.differentiable (by simp) x)]
  rfl

lemma partial_add (hu : IsTest u) (hv : IsTest v) :
    partialDeriv (u + v) = partialDeriv u + partialDeriv v := by
  ext x i
  unfold partialDeriv
  rw [fderiv_add (hu.1.differentiable (by simp) x) (hv.1.differentiable (by simp) x)]
  rfl

lemma approx_smul (hu : Approximable u g) (c : ℝ) : Approximable (c • u) (c • g) := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨ψ, hψ, h1, h2⟩ := hu (ε / (|c| + 1)) (by positivity)
  have hle : |c| * (ε / (|c| + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hc]
    linarith
  refine ⟨c • ψ, ⟨contDiff_const.smul hψ.1, hψ.2.comp_left (g := fun t => c * t)
    (mul_zero _)⟩, ?_, ?_⟩
  · rw [partial_smul hψ, ← smul_sub, grad_smul]
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans hle
  · rw [← smul_sub, lpNorm_const_smul]
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg c)).trans hle

lemma approx_add (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hv : HasWeakGradient v h)
    (ha : Approximable u g) (hb : Approximable v h) : Approximable (u + v) (g + h) := by
  intro ε hε
  obtain ⟨ψ, hψ, h1, h2⟩ := ha (ε / 2) (by positivity)
  obtain ⟨χ, hχ, h3, h4⟩ := hb (ε / 2) (by positivity)
  refine ⟨ψ + χ, ⟨hψ.1.add hχ.1, hψ.2.add hχ.2⟩, ?_, ?_⟩
  · rw [partial_add hψ hχ, add_sub_add_comm]
    have hh := grad_triangle (g := g - partialDeriv ψ) (h := h - partialDeriv χ)
      (fun i => (hu.2.1 i).sub (test_dmem hψ i)) (fun i => (hv.2.1 i).sub (test_dmem hχ i))
    exact hh.trans (by linarith)
  · have hc : 1 ≤ crit n := by
      unfold crit
      rw [ENNReal.one_le_ofReal]
      linarith [power_gt_one hn]
    rw [add_sub_add_comm]
    exact (lpNorm_add_le (g := v - χ) ((show MemLp u (crit n) volume from hu.1).sub
      (test_mem hψ _)) hc).trans (by linarith)

lemma approx_zero (n : ℕ) : Approximable (0 : Space n → ℝ) (0 : Space n → Space n) := by
  intro ε hε
  refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero⟩, ?_, ?_⟩
  · simp [gradientNorm, partialDeriv, hε.le]
  · change lpNorm ((0 : Space n → ℝ) - 0) _ _ ≤ _
    simpa using hε.le

lemma approx_sum (hn : 3 ≤ n) (f : Fin m → Space n → ℝ) (G : Fin m → Space n → Space n)
    (hf : ∀ i, HasWeakGradient (f i) (G i)) (ha : ∀ i, Approximable (f i) (G i))
    (I : Finset (Fin m)) : Approximable (∑ i ∈ I, f i) (∑ i ∈ I, G i) := by
  induction I using Finset.induction_on with
  | empty => simpa using approx_zero n
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact approx_add hn (hf i) (weak_sum hn f G hf I) (ha i) ih

lemma approx_sub (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hv : HasWeakGradient v h)
    (ha : Approximable u g) (hb : Approximable v h) : Approximable (u - v) (g - h) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    approx_add hn hu (weak_smul hv (-1)) ha (approx_smul hb (-1))

lemma remainder_approx (hn : 3 ≤ n) (hu : HasWeakGradient u g) (ha : Approximable u g)
    (z : Fin m → Space n) (s c : Fin m → ℝ) (hs : ∀ i, 0 < s i) :
    Approximable (u - ∑ i, c i • bubble (z i) (s i))
      (g - ∑ i, c i • bubbleGradient (z i) (s i)) := by
  have hw (i : Fin m) := weak_smul (bubble_weak hn (hs i) (z i)) (c i)
  have hb (i : Fin m) := approx_smul (bubble_approx hn (hs i) (z i)) (c i)
  exact approx_sub hn hu (weak_sum hn _ _ hw _) ha (approx_sum hn _ _ hw hb _)

lemma residual_on_bubble (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    {s : ℝ} (hs : 0 < s) (z : Space n) :
    |action u g (bubble z s) (bubbleGradient z s)| ≤
      residualNorm u g * Real.sqrt (overlap (0 : Space n) 1 0 1) := by
  rw [← bubble_grad_norm hn hs z]
  exact residual_of_approx hn hu (bubble_weak hn hs z) (bubble_approx hn hs z)

lemma remainder_sobolev (hn : 3 ≤ n) (hu : HasWeakGradient u g) (ha : Approximable u g)
    (z : Fin m → Space n) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) :
    lpNorm (u - ∑ i, bubble (z i) (s i)) (crit n) volume ≤
      sobConst n * gradientError g z s := by
  have h := sobolev_of_approx hn (remainder_weak hn hu z s (fun _ => 1) hs)
    (remainder_approx hn hu ha z s (fun _ => 1) hs)
  have he : gradientError g z s = gradientNorm (g - ∑ i, bubbleGradient (z i) (s i)) := by
    unfold gradientError
    congr 1
    ext x j
    simp [Finset.sum_apply]
  rw [he]
  simpa only [one_smul] using h

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u : Space n → ℝ} {g : Space n → Space n} {s : ℝ}

def core (z : Space n) (s : ℝ) (x : Space n) := bubble z s x / denom z s x

def coreFactor (n : ℕ) : ℝ := (n : ℝ) / (n - 2)

lemma coreFactor_pos (hn : 3 ≤ n) : 0 < coreFactor n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by positivity) (by linarith)

lemma core_pos (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) : 0 < core z s x :=
  div_pos (bubble_pos hn hs z x) (denom_pos z s x)

lemma core_le (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) : core z s x ≤ bubble z s x :=
  div_le_self (bubble_pos hn hs z x).le (denom_one z s x)

lemma core_smooth (hs : 0 < s) (z : Space n) : ContDiff ℝ ∞ (core z s) :=
  (bubble_smooth hs z).div (denom_smooth z s) (fun x => (denom_pos z s x).ne')

lemma core_gradient (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) (i : Fin n) :
    partialDeriv (core z s) x i = coreFactor n * bubbleGradient z s x i / denom z s x := by
  have hd := denom_pos z s x
  have h := (bubble_deriv hs x z i).fun_div (denom_deriv x z s i)
    (by rw [line_zero]; exact hd.ne')
  rw [line_zero] at h
  refine (along_axis ((core_smooth hs z).differentiable (by simp) x) i).unique ?_
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < (n : ℝ) - 2 := by linarith
  convert! h using 1
  unfold bubbleGradient coreFactor
  unfold denom at *
  field_simp
  ring

lemma core_gradient_le (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) (i : Fin n) :
    |partialDeriv (core z s) x i| ≤ |coreFactor n * bubbleGradient z s x i| := by
  rw [core_gradient hn hs, abs_div, abs_of_pos (denom_pos z s x)]
  exact div_le_self (abs_nonneg _) (denom_one z s x)

lemma core_weak (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    HasWeakGradient (core z s) (partialDeriv (core z s)) := by
  have hc := core_smooth hs z
  refine ⟨(bubble_mem hn hs z).mono hc.continuous.aestronglyMeasurable ?_, ?_,
    fun _ hφ i => parts_test (hc.of_le (by simp)) hφ i⟩
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (core_pos hn hs z x),
      abs_of_pos (bubble_pos hn hs z x)]
    exact core_le hn hs z x
  · intro i
    have h : Continuous (fun x => partialDeriv (core z s) x i) :=
      (hc.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i))
    exact ((bubble_grad_mem hn hs z i).const_smul (coreFactor n)).mono h.aestronglyMeasurable
      (Eventually.of_forall fun x => core_gradient_le hn hs z x i)

lemma core_approx (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    Approximable (core z s) (partialDeriv (core z s)) := by
  refine smooth_approx hn (core_smooth hs z) (core_pos hn hs z) ?_ (core_weak hn hs z)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (bubble_decay hn hs z) (fun x => (core_pos hn hs z x).le) (core_le hn hs z)

lemma core_energy (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    gradientNorm (partialDeriv (core z s)) ≤ coreFactor n * gradientNorm (bubbleGradient z s) := by
  rw [← abs_of_pos (coreFactor_pos hn), ← grad_smul]
  apply Real.sqrt_le_sqrt
  have h := core_weak hn hs z
  refine integral_mono
    (integrable_finsetSum _ (f := fun i x => partialDeriv (core z s) x i ^ 2)
      (fun i _ => (h.2.1 i).integrable_sq))
    (integrable_finsetSum _ (f := fun i x => ((coreFactor n • bubbleGradient z s) x i) ^ 2)
      (fun i _ => ((bubble_grad_mem hn hs z i).const_smul (coreFactor n)).integrable_sq)) ?_
  intro x
  exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (core_gradient_le hn hs z x i)

def scaleGrad (z : Space n) (s : ℝ) :=
  halfDim n • ((2 : ℝ) • partialDeriv (core z s) - bubbleGradient z s)

lemma scaleMode_core (z : Space n) (s : ℝ) :
    scaleMode z s = halfDim n • ((2 : ℝ) • core z s - bubble z s) := by
  ext x
  simp only [Pi.smul_apply, Pi.sub_apply, scaleMode, core, smul_eq_mul]
  ring

lemma scale_weak (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    HasWeakGradient (scaleMode z s) (scaleGrad z s) := by
  rw [scaleMode_core]
  exact weak_smul (weak_sub hn (weak_smul (core_weak hn hs z) 2) (bubble_weak hn hs z)) _

lemma scale_approx (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    Approximable (scaleMode z s) (scaleGrad z s) := by
  rw [scaleMode_core]
  exact approx_smul (approx_sub hn (weak_smul (core_weak hn hs z) 2) (bubble_weak hn hs z)
    (approx_smul (core_approx hn hs z) 2) (bubble_approx hn hs z)) _

def scaleCostNorm (n : ℕ) :=
  halfDim n * (2 * coreFactor n + 1) * Real.sqrt (overlap (0 : Space n) 1 0 1)

lemma scale_energy (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    gradientNorm (scaleGrad z s) ≤ scaleCostNorm n := by
  have ha := (weak_smul (core_weak hn hs z) 2).2.1
  have hb := (weak_smul (bubble_weak hn hs z) (-1)).2.1
  have h := grad_triangle (g := (2 : ℝ) • partialDeriv (core z s))
    (h := (-1 : ℝ) • bubbleGradient z s) ha hb
  rw [grad_smul, grad_smul, neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one,
    one_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
  rw [scaleGrad, grad_smul, abs_of_pos (half_pos hn), scaleCostNorm, ← bubble_grad_norm hn hs z,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (by linarith [core_energy hn hs z])) (half_pos hn).le

lemma residual_on_scale (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (hs : 0 < s) (z : Space n) :
    |action u g (scaleMode z s) (scaleGrad z s)| ≤ residualNorm u g * scaleCostNorm n :=
  (residual_of_approx hn hu (scale_weak hn hs z) (scale_approx hn hs z)).trans
    (mul_le_mul_of_nonneg_left (scale_energy hn hs z) (residual_nonneg hn hu))

lemma scale_pair_grad (hn : 3 ≤ n) (hs : 0 < s) {t : ℝ} (ht : 0 < t) (z w : Space n) :
    scalePair z s w t = ∑ i, ∫ x, bubbleGradient w t x i * scaleGrad z s x i := by
  have h := residual_on_scale hn (bubble_weak hn ht w) hs z
  rw [bubble_residual_zero hn ht, zero_mul, abs_nonpos_iff,
    action_eq hn (bubble_weak hn ht w) (scale_weak hn hs z).1 (scale_weak hn hs z).2.1] at h
  simp_rw [source_bubble hn ht] at h
  unfold scalePair
  linarith

lemma scale_orthogonal (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    ∑ i, ∫ x, bubbleGradient z s x i * scaleGrad z s x i = 0 := by
  rw [← scale_pair_grad hn hs hs]
  exact scale_self hn hs z

lemma scale_interaction (hn : 3 ≤ n) (hs : 0 < s) {t : ℝ} (ht : 0 < t)
    (hst : t ≤ s) (z w : Space n) (hd : 128 ≤ separation z s w t) :
    ∑ i, ∫ x, bubbleGradient w t x i * scaleGrad z s x i ≤
      -(halfDim n / 2) * overlap z s w t := by
  rw [← scale_pair_grad hn hs ht]
  exact scale_overlap_negative hn hs ht hst z w hd

lemma scaleCostNorm_pos (hn : 3 ≤ n) : 0 < scaleCostNorm n := by
  have := half_pos hn
  have := coreFactor_pos hn
  have := overlap_pos hn one_pos one_pos (0 : Space n) 0
  unfold scaleCostNorm
  positivity

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

def profile (z : Fin m → Space n) (s c : Fin m → ℝ) :=
  ∑ i, c i • bubble (z i) (s i)

def profileGrad (z : Fin m → Space n) (s c : Fin m → ℝ) :=
  ∑ i, c i • bubbleGradient (z i) (s i)

lemma profile_weak (hn : 3 ≤ n) (z : Fin m → Space n) (s c : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) : HasWeakGradient (profile z s c) (profileGrad z s c) :=
  weak_sum hn _ _ (fun i => weak_smul (bubble_weak hn (hs i) (z i)) (c i)) _

lemma power_ge_two (hn : 3 ≤ n) (hn' : n ≤ 5) : 2 ≤ criticalPower n := by
  have h1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ 5 := by exact_mod_cast hn'
  unfold criticalPower
  rw [le_div_iff₀ (by linarith : 0 < (n : ℝ) - 2)]
  linarith

lemma weighted_excess {p : ℝ} (hp : 2 ≤ p) (a c : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 1 ≤ c i) (j : Fin m) :
    a j * ((∑ i, c i * a i) ^ (p - 1) - (a j) ^ (p - 1)) ≤
      (∑ i, c i * a i) * |∑ i, c i * a i| ^ (p - 1) - ∑ i, c i * (a i ^ p) := by
  let S := ∑ i, c i * a i
  have hb (i) : a i ≤ c i * a i := le_mul_of_one_le_left (ha i).le (hc i)
  have he (i) : a i ≤ S := (hb i).trans
    (Finset.single_le_sum (f := fun k => c k * a k) (fun k _ => (ha k).le.trans (hb k))
      (Finset.mem_univ i))
  have hf (i) : 0 ≤ S ^ (p - 1) - a i ^ (p - 1) :=
    sub_nonneg.mpr (Real.rpow_le_rpow (ha i).le (he i) (by linarith))
  let F := fun i => c i * a i * (S ^ (p - 1) - a i ^ (p - 1))
  have h : ∑ i, F i = S * |S| ^ (p - 1) - ∑ i, c i * (a i ^ p) := by
    have h1 (i) : F i = c i * a i * S ^ (p - 1) - c i * a i ^ p := by
      unfold F
      rw [mul_sub, mul_assoc (c i) (a i) (a i ^ (p - 1)), Real.rpow_sub_one (ha i).ne',
        mul_div_cancel₀ _ (ha i).ne']
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, abs_of_pos ((ha j).trans_le (he j))]
  refine le_trans (mul_le_mul_of_nonneg_right (hb j) (hf j)) ?_
  exact (Finset.single_le_sum (f := F)
    (fun k _ => mul_nonneg ((ha k).le.trans (hb k)) (hf k)) (Finset.mem_univ j)).trans_eq h

lemma weighted_cross {p : ℝ} (hp : 2 ≤ p) (a c : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 1 ≤ c i) {i j : Fin m} (hij : i ≠ j) :
    a i ^ (p - 1) * a j ≤
      (∑ i, c i * a i) * |∑ i, c i * a i| ^ (p - 1) - ∑ i, c i * (a i ^ p) := by
  have hb (k) : a k ≤ c k * a k := le_mul_of_one_le_left (ha k).le (hc k)
  have hm : a i + a j ≤ ∑ k, c k * a k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact add_le_add (hb i) ((hb j).trans (Finset.single_le_sum (f := fun k => c k * a k)
      (fun k _ => (ha k).le.trans (hb k)) (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)))
  have h1 := (Real.add_rpow_le_rpow_add (ha i).le (ha j).le
    (by linarith : 1 ≤ p - 1)).trans
      (Real.rpow_le_rpow (add_pos (ha i) (ha j)).le hm (by linarith))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr h1) (ha j).le).trans
    (weighted_excess hp a c ha hc j)

lemma weighted_amplitude {p : ℝ} (hp : 2 ≤ p) (a c : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 1 ≤ c i) (j : Fin m) :
    (c j - 1) * a j ^ p ≤
      (∑ i, c i * a i) * |∑ i, c i * a i| ^ (p - 1) - ∑ i, c i * (a i ^ p) := by
  have h0 (i) := mul_nonneg (zero_le_one.trans (hc i)) (ha i).le
  have h1 : c j * a j ≤ ∑ i, c i * a i :=
    Finset.single_le_sum (f := fun i => c i * a i) (fun i _ => h0 i) (Finset.mem_univ j)
  have h2 := Real.rpow_le_rpow (h0 j) h1 (by linarith : 0 ≤ p - 1)
  rw [Real.mul_rpow (zero_le_one.trans (hc j)) (ha j).le] at h2
  have h3 : c j ≤ c j ^ (p - 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (hc j) (by linarith : 1 ≤ p - 1)
  have h4 := (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (ha j).le (p - 1))).trans h2
  refine le_trans ?_ (weighted_excess hp a c ha hc j)
  have h5 : a j * a j ^ (p - 1) = a j ^ p := by
    rw [Real.rpow_sub_one (ha j).ne', mul_div_cancel₀ _ (ha j).ne']
  rw [← h5]
  linarith [mul_le_mul_of_nonneg_left h4 (ha j).le]

def excess (z : Fin m → Space n) (s c : Fin m → ℝ) (x : Space n) :=
  source (profile z s c) x - ∑ i, c i * bubble (z i) (s i) x ^ criticalPower n

lemma gradient_sum_pair (hn : 3 ≤ n) (z : Fin m → Space n) (s c : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) (i : Fin m) :
    (∑ j, ∫ x, profileGrad z s c x j * bubbleGradient (z i) (s i) x j) =
      ∑ k, c k * overlap (z k) (s k) (z i) (s i) := by
  have he (j : Fin n) : (∫ x, profileGrad z s c x j * bubbleGradient (z i) (s i) x j) =
      ∑ k, c k * ∫ x, bubbleGradient (z k) (s k) x j * bubbleGradient (z i) (s i) x j := by
    have h (k : Fin m) (_ : k ∈ Finset.univ) :
        Integrable (fun x => c k * (bubbleGradient (z k) (s k) x j *
          bubbleGradient (z i) (s i) x j)) volume :=
      ((bubble_grad_mem hn (hs k) (z k) j).integrable_mul
        (bubble_grad_mem hn (hs i) (z i) j)).const_mul _
    simp only [profileGrad, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      mul_assoc, integral_finsetSum _ h, integral_const_mul]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [overlap_gradient hn (hs k) (hs i), Finset.mul_sum]

lemma excess_integrable (hn : 3 ≤ n) (z : Fin m → Space n) (s c : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) (i : Fin m) :
    Integrable (fun x => excess z s c x * bubble (z i) (s i) x) volume ∧
    (∫ x, excess z s c x * bubble (z i) (s i) x) =
      action (profile z s c) (profileGrad z s c) (bubble (z i) (s i))
        (bubbleGradient (z i) (s i)) := by
  have := dual_holder hn
  have hw := profile_weak hn z s c hs
  have ha : Integrable (fun x => source (profile z s c) x * bubble (z i) (s i) x) volume :=
    (source_mem hn hw.1).integrable_mul (bubble_mem hn (hs i) (z i))
  have hb (k : Fin m) (_ : k ∈ Finset.univ) :
      Integrable (fun x => c k * (bubble (z k) (s k) x ^ criticalPower n *
        bubble (z i) (s i) x)) volume :=
    (interaction_integrable hn (hs k) (z k) (bubble_mem hn (hs i) (z i))).const_mul _
  simp only [excess, sub_mul, Finset.sum_mul, mul_assoc]
  refine ⟨ha.sub (integrable_finsetSum _ hb), ?_⟩
  rw [integral_sub ha (integrable_finsetSum _ hb), integral_finsetSum _ hb,
    action_eq hn hw (bubble_mem hn (hs i) (z i)) (bubble_grad_mem hn (hs i) (z i)),
    gradient_sum_pair hn z s c hs]
  simp only [integral_const_mul, overlap, sub_eq_add_neg, add_comm]

lemma excess_le (hn : 3 ≤ n) (z : Fin m → Space n) (s c : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (i : Fin m) :
    (∫ x, excess z s c x * bubble (z i) (s i) x) ≤
      residualNorm (profile z s c) (profileGrad z s c) * Real.sqrt (overlap (0 : Space n) 1 0 1) := by
  rw [(excess_integrable hn z s c hs i).2]
  exact (le_abs_self _).trans (residual_on_bubble hn (profile_weak hn z s c hs) (hs i) (z i))

lemma positive_cross (hn : 3 ≤ n) (hn' : n ≤ 5) (z : Fin m → Space n) (s c : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) (hc : ∀ i, 1 ≤ c i) {i j : Fin m} (hij : i ≠ j) :
    overlap (z i) (s i) (z j) (s j) ≤
      residualNorm (profile z s c) (profileGrad z s c) * Real.sqrt (overlap (0 : Space n) 1 0 1) := by
  refine le_trans ?_ (excess_le hn z s c hs i)
  apply integral_mono (interaction_integrable hn (hs i) (z i) (bubble_mem hn (hs j) (z j)))
    (excess_integrable hn z s c hs i).1
  intro x
  have h1 (k) := bubble_pos hn (hs k) (z k) x
  have h : bubble (z i) (s i) x ^ (criticalPower n - 1) * bubble (z j) (s j) x ≤
      excess z s c x := by
    simpa only [excess, source, profile, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      weighted_cross (power_ge_two hn hn') (fun k => bubble (z k) (s k) x) c h1 hc hij
  have he := mul_le_mul_of_nonneg_right h (h1 i).le
  rw [Real.rpow_sub_one (h1 i).ne', mul_right_comm, div_mul_cancel₀ _ (h1 i).ne'] at he
  exact he

lemma positive_coefficient (hn : 3 ≤ n) (hn' : n ≤ 5) (z : Fin m → Space n) (s c : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) (hc : ∀ i, 1 ≤ c i) (i : Fin m) :
    |c i - 1| * Real.sqrt (overlap (0 : Space n) 1 0 1) ≤
      residualNorm (profile z s c) (profileGrad z s c) := by
  have hp := overlap_pos hn one_pos one_pos (0 : Space n) 0
  have he : (c i - 1) * overlap (z i) (s i) (z i) (s i) ≤
      residualNorm (profile z s c) (profileGrad z s c) * Real.sqrt (overlap (0 : Space n) 1 0 1) := by
    refine le_trans ?_ (excess_le hn z s c hs i)
    unfold overlap
    rw [← integral_const_mul]
    apply integral_mono ((interaction_integrable hn (hs i) (z i)
      (bubble_mem hn (hs i) (z i))).const_mul _) (excess_integrable hn z s c hs i).1
    intro x
    have h1 (k) := bubble_pos hn (hs k) (z k) x
    have h : (c i - 1) * bubble (z i) (s i) x ^ criticalPower n ≤ excess z s c x := by
      simpa only [excess, source, profile, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        weighted_amplitude (power_ge_two hn hn') (fun k => bubble (z k) (s k) x) c h1 hc i
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (h1 i).le
  rw [overlap_diag hn (hs i)] at he
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
  rw [abs_of_nonneg (sub_nonneg.mpr (hc i)), mul_assoc, ← sq, Real.sq_sqrt hp.le]
  exact he

lemma positive_gradient_error (hn : 3 ≤ n) (hn' : n ≤ 5) (z : Fin m → Space n)
    (s c : Fin m → ℝ) (hs : ∀ i, 0 < s i) (hc : ∀ i, 1 ≤ c i) :
    gradientError (profileGrad z s c) z s ≤
      m * residualNorm (profile z s c) (profileGrad z s c) := by
  have he := remove_coefficients hn (profile_weak hn z s c hs) z s c hs
  have hzero : gradientNorm (profileGrad z s c - ∑ i, c i • bubbleGradient (z i) (s i)) = 0 := by
    simp [profileGrad, gradientNorm]
  rw [hzero, zero_add, Finset.sum_mul] at he
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    positive_coefficient hn hn' z s c hs hc i)
  exact he.trans (by simpa using hsum)

lemma positive_profile_stability (hn : 3 ≤ n) (hn' : n ≤ 5) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Fin m → Space n) (s c : Fin m → ℝ),
      (∀ i, 0 < s i) → (∀ i, 1 ≤ c i) →
      let bound := C * residualNorm (profile z s c) (profileGrad z s c)
      gradientError (profileGrad z s c) z s ≤ bound ∧
        ∀ i j, i ≠ j → overlap (z i) (s i) (z j) (s j) ≤ bound := by
  let M := Real.sqrt (overlap (0 : Space n) 1 0 1)
  have hp : 0 < M := Real.sqrt_pos.mpr (overlap_pos hn one_pos one_pos _ _)
  refine ⟨m + M, by positivity, ?_⟩
  intro z s c hs hc
  have hr := residual_nonneg hn (profile_weak hn z s c hs)
  constructor
  · exact (positive_gradient_error hn hn' z s c hs hc).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp.le) hr)
  · intro i j hij
    refine (positive_cross hn hn' z s c hs hc hij).trans ?_
    rw [mul_comm (residualNorm _ _)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr

lemma residual_congr (hu : u =ᵐ[volume] v) (hg : g =ᵐ[volume] h) :
    residualNorm u g = residualNorm v h := by
  have he (φ : Space n → ℝ) : action u g φ (partialDeriv φ) = action v h φ (partialDeriv φ) := by
    unfold action source
    apply integral_congr_ae
    filter_upwards [hu, hg] with x hx hy
    simp only [hx, hy]
  change sSup (residualSet u g) = sSup (residualSet v h)
  simp only [residualSet, he]

lemma gradientError_congr (hg : g =ᵐ[volume] h) (z : Fin m → Space n) (s : Fin m → ℝ) :
    gradientError g z s = gradientError h z s := by
  unfold gradientError gradientNorm
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  simp only [hx]

lemma positive_family (hn : 3 ≤ n) (hn' : n ≤ 5) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Space n → ℝ) (g : Space n → Space n)
        (z : Fin m → Space n) (s c : Fin m → ℝ),
        (∀ i, 0 < s i) → (∀ i, 1 ≤ c i) → u =ᵐ[volume] profile z s c →
        g =ᵐ[volume] profileGrad z s c →
        ∃ (newCenter : Fin m → Space n) (newScale : Fin m → ℝ),
          let bound := C * residualNorm u g
          (∀ i, 0 < newScale i) ∧ gradientError g newCenter newScale ≤ bound ∧
          ∀ i j, i ≠ j →
            (∫ x, Real.rpow (bubble (newCenter i) (newScale i) x) (criticalPower n) *
              bubble (newCenter j) (newScale j) x) ≤ bound := by
  obtain ⟨C, hC, h⟩ := positive_profile_stability hn hn' m
  refine ⟨C, hC, ?_⟩
  intro u g z s c hs hc hu hg
  refine ⟨z, s, hs, ?_⟩
  rw [residual_congr hu hg, gradientError_congr hg]
  exact h z s c hs hc

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

lemma crit_ge (hn : 3 ≤ n) : 1 ≤ crit n := by
  rw [crit, ENNReal.one_le_ofReal]
  linarith [power_gt_one hn]

lemma crit_holder (hn : 3 ≤ n) : (crit n).HolderTriple (n : ℝ≥0∞) 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := power_gt_one hn
  apply ENNReal.HolderTriple.of_toReal
  rw [crit, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  refine ⟨?_, by linarith, by linarith⟩
  have h1 : 0 < (n : ℝ) - 2 := by linarith
  have h2 : 0 < (n : ℝ) := by linarith
  rw [criticalPower, div_add_one (by linarith : (n : ℝ) - 2 ≠ 0), inv_div]
  field_simp
  ring

def productGrad (φ u : Space n → ℝ) (g : Space n → Space n) (x : Space n) (i : Fin n) :=
  φ x * g x i + u x * partialDeriv φ x i

lemma pd_mul (ha : IsTest φ) (hb : IsTest v) (x : Space n) (i : Fin n) :
    partialDeriv (φ * v) x i = partialDeriv φ x i * v x + φ x * partialDeriv v x i := by
  have h := (along_axis (ha.1.differentiable (by simp) x) i).mul
    (along_axis (hb.1.differentiable (by simp) x) i)
  rw [line_zero] at h
  exact (along_axis ((ha.1.mul hb.1).differentiable (by simp) x) i).unique h

lemma weak_cutoff (hn : 3 ≤ n) (hu : HasWeakGradient u g) (ha : IsTest φ) :
    HasWeakGradient (φ * u) (productGrad φ u g) := by
  have := crit_holder hn
  have hm : MemLp u (crit n) volume := hu.1
  have ht := test_mem ha ⊤
  have hd (i : Fin n) : MemLp (fun x => u x * partialDeriv φ x i) 2 volume :=
    ((partial_cont ha i).memLp_of_hasCompactSupport (p := (n : ℝ≥0∞))
      (partial_compact ha i)).mul' hm
  have hg (i : Fin n) : MemLp (fun x => φ x * g x i) 2 volume := (hu.2.1 i).mul' ht
  have hv : MemLp (φ * u) (crit n) volume := hm.mul ht
  refine ⟨hv, fun i => (hg i).add (hd i), fun ψ hψ i => ?_⟩
  have hi : Integrable (fun x => u x * partialDeriv φ x i * ψ x) volume := (hd i).integrable_mul (test_mem hψ 2)
  have hj : Integrable (fun x => φ x * g x i * ψ x) volume := (hg i).integrable_mul (test_mem hψ 2)
  have hk : Integrable (fun x => (φ * u) x * partialDeriv ψ x i) volume := by
    have := dual_holder hn
    exact hv.integrable_mul ((partial_cont hψ i).memLp_of_hasCompactSupport
      (p := dualCrit n) (partial_compact hψ i))
  have he := hu.2.2 (φ * ψ) ⟨ha.1.mul hψ.1, ha.2.mul_right⟩ i
  have hl (x : Space n) : u x * partialDeriv (φ * ψ) x i =
      u x * partialDeriv φ x i * ψ x + (φ * u) x * partialDeriv ψ x i := by
    rw [pd_mul ha hψ, Pi.mul_apply]
    ring
  have hr (x : Space n) : g x i * (φ * ψ) x = φ x * g x i * ψ x := by
    rw [Pi.mul_apply]
    ring
  simp_rw [hl, hr] at he
  rw [integral_add hi hk] at he
  simp only [productGrad, add_mul, integral_add hj hi]
  linarith

def shrink (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

lemma shrink_pos (k : ℕ) : 0 < shrink k := by unfold shrink; positivity

lemma shrink_zero : Tendsto shrink atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def unitCut (n : ℕ) : ContDiffBump (0 : Space n) := ⟨1, 2, by norm_num, by norm_num⟩

def window (n k : ℕ) (x : Space n) := unitCut n (shrink k • x)

lemma window_test (n k : ℕ) : IsTest (window n k) :=
  ⟨(unitCut n).contDiff.comp (by fun_prop),
    (unitCut n).hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero (shrink k) (shrink_pos k).ne')⟩

lemma window_pd (k : ℕ) (x : Space n) (i : Fin n) :
    partialDeriv (window n k) x i =
      shrink k * partialDeriv (unitCut n) (shrink k • x) i := by
  have hd := ((show ContDiff ℝ ∞ (unitCut n) from (unitCut n).contDiff).differentiable (by simp) (shrink k • x)).hasFDerivAt
  have hl := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (shrink k)
  unfold partialDeriv
  rw [show fderiv ℝ (window n k) x = _ from (hd.comp x hl).fderiv]
  simp

lemma window_norm (hn : 3 ≤ n) (k : ℕ) (i : Fin n) :
    lpNorm (fun x => partialDeriv (window n k) x i) n volume =
      lpNorm (fun x => partialDeriv (unitCut n) x i) n volume := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ht : (n : ℝ≥0∞) ≠ ⊤ := by simp
  have hb : IsTest (unitCut n) := ⟨(unitCut n).contDiff, (unitCut n).hasCompactSupport⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal hn0 ht (partial_cont (window_test n k) i).aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hn0 ht (partial_cont hb i).aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, window_pd, norm_mul, mul_pow,
    Real.norm_of_nonneg (shrink_pos k).le]
  simpa only [sub_zero] using congrArg (fun a : ℝ => a ^ (n : ℝ)⁻¹)
    (scale_mass (shrink_pos k) (0 : Space n) (fun x => ‖partialDeriv (unitCut n) x i‖ ^ n))

lemma lp_vanish {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤)
    {f : ℕ → Space n → ℝ} (hu : MemLp u p volume)
    (hf : ∀ k, AEStronglyMeasurable (f k) volume)
    (hb : ∀ k x, ‖f k x‖ ≤ ‖u x‖)
    (hz : ∀ x, ∀ᶠ k in atTop, f k x = 0) :
    Tendsto (fun k => lpNorm (f k) p volume) atTop (𝓝 0) := by
  have h0 := (zero_lt_one.trans_le hp).ne'
  have hr := ENNReal.toReal_pos h0 ht
  have hi : Tendsto (fun k => ∫ x, ‖f k x‖ ^ p.toReal) atTop (𝓝 0) := by
    rw [← integral_zero (μ := (volume : Measure (Space n))) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _ (fun k => ((hf k).norm.aemeasurable.pow_const _).aestronglyMeasurable)
      (hu.integrable_norm_rpow h0 ht) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hb k x) hr.le
    · apply tendsto_const_nhds.congr'
      filter_upwards [hz x] with k hk
      simp [hk, Real.zero_rpow hr.ne']
  exact (hi.rpow_const_nhds_zero (inv_pos.mpr hr)).congr
    (fun k => (lpNorm_eq_integral_norm_rpow_toReal h0 ht (hf k)).symm)

lemma shrink_eventually (x : Space n) :
    ∀ᶠ k in atTop, shrink k • x ∈ Metric.ball (0 : Space n) 1 := by
  have h := shrink_zero.smul_const x
  rw [zero_smul] at h
  exact h.eventually (Metric.ball_mem_nhds _ zero_lt_one)

lemma window_lp {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤) (hu : MemLp u p volume) :
    Tendsto (fun k => lpNorm (u - window n k * u) p volume) atTop (𝓝 0) := by
  refine lp_vanish hp ht hu (fun k => hu.1.sub
    ((window_test n k).1.continuous.aestronglyMeasurable.mul hu.1)) (fun k x => ?_) (fun x => ?_)
  · simp only [Pi.sub_apply, Pi.mul_apply, ← one_sub_mul, norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    unfold window
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (unitCut n).le_one)]
    exact sub_le_self _ (unitCut n).nonneg
  · filter_upwards [shrink_eventually x] with k hk
    have he : window n k x = 1 := (unitCut n).one_of_mem_closedBall (Metric.ball_subset_closedBall hk)
    simp [he]

def outerPart (k : ℕ) (u : Space n → ℝ) :=
  {x : Space n | 1 ≤ ‖shrink k • x‖}.indicator u

lemma outer_mem (_hn : 3 ≤ n) (hu : HasWeakGradient u g) (k : ℕ) :
    MemLp (outerPart k u) (crit n) volume :=
  hu.1.indicator (measurableSet_le measurable_const (by fun_prop))

lemma outer_lp (hn : 3 ≤ n) (hu : HasWeakGradient u g) :
    Tendsto (fun k => lpNorm (outerPart k u) (crit n) volume) atTop (𝓝 0) := by
  refine lp_vanish (crit_ge hn) ENNReal.ofReal_ne_top hu.1
    (fun k => (outer_mem hn hu k).1) (fun k x => ?_) (fun x => ?_)
  · simp only [outerPart, Set.indicator]
    split <;> simp
  · filter_upwards [shrink_eventually x] with k hk
    simp only [Metric.mem_ball, dist_zero_right] at hk
    simp [outerPart, hk.not_ge]

lemma window_cross (hn : 3 ≤ n) (hu : HasWeakGradient u g) (i : Fin n) :
    Tendsto (fun k => lpNorm (fun x => u x * partialDeriv (window n k) x i) 2 volume)
      atTop (𝓝 0) := by
  have := crit_holder hn
  have he (k : ℕ) : (fun x => u x * partialDeriv (window n k) x i) =
      outerPart k u * (fun x => partialDeriv (window n k) x i) := by
    ext x
    by_cases hx : 1 ≤ ‖shrink k • x‖
    · simp [outerPart, hx]
    have ha : (unitCut n : Space n → ℝ) =ᶠ[𝓝 (shrink k • x)] 1 :=
      (unitCut n).eventuallyEq_one_of_mem_ball (by simpa [unitCut] using lt_of_not_ge hx)
    rw [Pi.mul_apply, window_pd, partialDeriv, ha.fderiv_eq]
    simp
  have ht := (outer_lp hn hu).mul_const
    (lpNorm (fun x => partialDeriv (unitCut n) x i) n volume)
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun k => ?_) ht
  rw [he, ← window_norm hn k i]
  have hf := outer_mem hn hu k
  have hd : MemLp (fun x => partialDeriv (window n k) x i) n volume :=
    (partial_cont (window_test n k) i).memLp_of_hasCompactSupport (partial_compact (window_test n k) i)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne hd.2.ne)
    (eLpNorm_smul_le_mul_eLpNorm (p := crit n) (q := n) (r := 2) hd.1 hf.1)
  rw [ENNReal.toReal_mul, toReal_eLpNorm hf.1, toReal_eLpNorm hd.1] at hh
  rw [← toReal_eLpNorm (hd.mul (r := 2) hf).1]
  exact hh

lemma gradient_limit {G : ℕ → Space n → Space n}
    (hm : ∀ k i, MemLp (fun x => G k x i) 2 volume)
    (ht : ∀ i, Tendsto (fun k => lpNorm (fun x => G k x i) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => gradientNorm (G k)) atTop (𝓝 0) := by
  have he (k : ℕ) : gradientNorm (G k) =
      Real.sqrt (∑ i, lpNorm (fun x => G k x i) 2 volume ^ 2) := by
    rw [gradientNorm, integral_finsetSum _ (fun i _ => (hm k i).integrable_sq)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (hm k i).1]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs,
      ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
  simp_rw [he]
  simpa using (tendsto_finsetSum Finset.univ fun i _ => (ht i).pow 2).sqrt

lemma window_gradient (hn : 3 ≤ n) (hu : HasWeakGradient u g) :
    Tendsto (fun k => gradientNorm (g - productGrad (window n k) u g)) atTop (𝓝 0) := by
  refine gradient_limit (G := fun k => g - productGrad (window n k) u g)
    (fun k i => (hu.2.1 i).sub ((weak_cutoff hn hu (window_test n k)).2.1 i)) fun i => ?_
  have ht := (window_lp (by norm_num) (by simp) (hu.2.1 i)).add (window_cross hn hu i)
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun k => ?_) ht
  simp only [Pi.sub_apply, productGrad, ← sub_sub]
  have hm : MemLp ((fun x => g x i) - window n k * (fun x => g x i)) 2 volume :=
    (hu.2.1 i).sub ((hu.2.1 i).mul (test_mem (window_test n k) ⊤))
  exact lpNorm_sub_le (g := fun x => u x * partialDeriv (window n k) x i) hm (by norm_num)

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

open scoped Convolution
open ContinuousLinearMap

def kernel (n k : ℕ) : ContDiffBump (0 : Space n) :=
  ⟨(1 / ((k : ℝ) + 1)) / 2, 1 / ((k : ℝ) + 1), by positivity,
    half_lt_self (by positivity)⟩

def mollify (k : ℕ) (u : Space n → ℝ) :=
  (kernel n k).normed volume ⋆[lsmul ℝ ℝ, volume] u

lemma mollify_ae (hu : LocallyIntegrable u volume) :
    ∀ᵐ x ∂volume, Tendsto (fun k => mollify k u x) atTop (𝓝 (u x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := kernel n) (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat _ hu
  exact Eventually.of_forall fun k => by simp [kernel]; linarith

lemma mollify_test (hu : LocallyIntegrable u volume) (hc : HasCompactSupport u) (k : ℕ) :
    IsTest (mollify k u) := by
  have hb : HasCompactSupport ((kernel n k).normed volume) :=
    (kernel n k).hasCompactSupport_normed
  exact ⟨hb.contDiff_convolution_left _ (kernel n k).contDiff_normed hu, hb.convolution _ hc⟩

lemma mollify_swap (k : ℕ) (u : Space n → ℝ) :
    mollify k u = u ⋆[lsmul ℝ ℝ, volume] (kernel n k).normed volume := by
  ext x
  rw [mollify, convolution_eq_swap, convolution_def]
  simp only [lsmul_apply, smul_eq_mul, mul_comm]

lemma mollify_pd (hu : HasWeakGradient u g) (hc : 1 ≤ crit n) (k : ℕ) (i : Fin n) :
    (fun x => partialDeriv (mollify k u) x i) = mollify k (fun y => g y i) := by
  let b := (kernel n k).normed (volume : Measure (Space n))
  have hb : IsTest b := ⟨(kernel n k).contDiff_normed, (kernel n k).hasCompactSupport_normed⟩
  have hi := hu.1.locallyIntegrable hc
  ext x
  have ht : IsTest (fun y => b (x - y)) :=
    ⟨hb.1.comp (contDiff_const.sub contDiff_id), hb.2.comp_homeomorph (Homeomorph.subLeft x)⟩
  have he (y : Space n) : partialDeriv (fun t => b (x - t)) y i =
      -partialDeriv b (x - y) i := by
    have hd := (hb.1.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y))
    unfold partialDeriv
    rw [show fderiv ℝ (fun t => b (x - t)) y = _ from hd.fderiv]
    simp
  have hh := hu.2.2 _ ht i
  simp only [he, mul_neg, integral_neg, neg_inj] at hh
  rw [mollify_swap, mollify_swap, partialDeriv,
    (hb.2.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hi (hb.1.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hi (hb.2.fderiv ℝ) (hb.1.continuous_fderiv (by simp))]
  exact hh

lemma weighted_power {p : ℝ} (hp : 1 ≤ p) (w f : Space n → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hi : Integrable w volume) (h1 : ∫ t, w t = 1)
    (hf : Integrable (fun t => w t * f t) volume)
    (hg : Integrable (fun t => w t * ‖f t‖ ^ p) volume) :
    ‖∫ t, w t * f t‖ ^ p ≤ ∫ t, w t * ‖f t‖ ^ p := by
  let a := ∫ t, w t * ‖f t‖
  have hm : Integrable (fun t => w t * ‖f t‖) volume := by
    simpa only [norm_mul, Real.norm_of_nonneg (hw _)] using hf.norm
  have ha : ‖∫ t, w t * f t‖ ≤ a := by
    simpa only [norm_mul, Real.norm_of_nonneg (hw _)] using norm_integral_le_integral_norm
      (μ := volume) (fun t => w t * f t)
  have hp0 : 0 < p := by linarith
  refine (Real.rpow_le_rpow (norm_nonneg _) ha hp0.le).trans ?_
  rcases (le_trans (norm_nonneg _) ha).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hp0.ne']
    exact integral_nonneg fun t => mul_nonneg (hw t) (by positivity)
  have he (t : Space n) : (1 - p) * w t + (p / a) * (w t * ‖f t‖) ≤
      (a ^ p)⁻¹ * (w t * ‖f t‖ ^ p) := by
    have hj := one_add_mul_self_le_rpow_one_add
      (s := ‖f t‖ / a - 1) (by linarith [div_nonneg (norm_nonneg (f t)) h.le]) hp
    rw [add_sub_cancel, Real.div_rpow (norm_nonneg _) h.le] at hj
    convert! mul_le_mul_of_nonneg_left hj (hw t) using 1 <;> ring
  have hj := integral_mono ((hi.const_mul (1 - p)).add (hm.const_mul (p / a)))
    (hg.const_mul (a ^ p)⁻¹) he
  simp only [Pi.add_apply] at hj
  rw [integral_add (hi.const_mul _) (hm.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, h1, show (∫ t, w t * ‖f t‖) = a from rfl, div_mul_cancel₀ _ h.ne',
    inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos h _)] at hj
  linarith

lemma mollify_power {p : ℝ} (hp : 1 ≤ p) (hu : LocallyIntegrable u volume)
    (hv : Integrable (fun x => ‖u x‖ ^ p) volume) (k : ℕ) (x : Space n) :
    ‖mollify k u x‖ ^ p ≤ mollify k (fun y => ‖u y‖ ^ p) x := by
  have hb : HasCompactSupport ((kernel n k).normed volume) :=
    (kernel n k).hasCompactSupport_normed
  exact weighted_power hp ((kernel n k).normed volume) (fun t => u (x - t))
    (kernel n k).nonneg_normed (kernel n k).integrable_normed (kernel n k).integral_normed
    (hb.convolutionExists_left (lsmul ℝ ℝ) (kernel n k).continuous_normed hu x)
    (hb.convolutionExists_left (lsmul ℝ ℝ) (kernel n k).continuous_normed hv.locallyIntegrable x)

lemma moving_bound {B F : ℕ → Space n → ℝ} (hu : Integrable u volume)
    (hu0 : ∀ x, 0 ≤ u x) (hb : ∀ k, Integrable (B k) volume)
    (he : ∀ k, ∫ x, B k x = ∫ x, u x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun k => B k x) atTop (𝓝 (u x)))
    (hf : ∀ k, AEStronglyMeasurable (F k) volume)
    (hle : ∀ k x, 0 ≤ F k x ∧ F k x ≤ B k x)
    (hz : ∀ᵐ x ∂volume, Tendsto (fun k => F k x) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, F k x) atTop (𝓝 0) := by
  let G := fun k x => min (u x) (B k x - F k x)
  have hg (k : ℕ) : AEStronglyMeasurable (G k) volume :=
    (hu.1.aemeasurable.min ((hb k).1.sub (hf k)).aemeasurable).aestronglyMeasurable
  have hle' (k : ℕ) (x : Space n) : ‖G k x‖ ≤ u x := by
    rw [Real.norm_of_nonneg (le_min (hu0 x) (sub_nonneg.mpr (hle k x).2))]
    exact min_le_left _ _
  have hl : Tendsto (fun k => ∫ x, G k x) atTop (𝓝 (∫ x, u x)) := by
    refine tendsto_integral_of_dominated_convergence u hg hu
      (fun k => Eventually.of_forall (hle' k)) ?_
    filter_upwards [ht, hz] with x hx hy
    simpa only [sub_zero, min_self] using
      (tendsto_const_nhds (x := u x)).min (hx.sub hy)
  have hc := (tendsto_const_nhds (x := ∫ x, u x)).sub hl
  rw [sub_self] at hc
  refine squeeze_zero (fun k => integral_nonneg fun x => (hle k x).1) (fun k => ?_) hc
  have hi := hu.mono' (hg k) (Eventually.of_forall (hle' k))
  rw [← he k, ← integral_sub (hb k) hi]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => (hle k x).1) ((hb k).sub hi)
    (Eventually.of_forall fun x => ?_)
  exact le_sub_comm.mpr (min_le_right _ _)

lemma sub_power_bound (a b : ℝ) {p : ℝ} (hp : 0 < p) :
    ‖a - b‖ ^ p ≤ (2 : ℝ) ^ p * (‖a‖ ^ p + ‖b‖ ^ p) := by
  have hh : ‖a - b‖ ≤ 2 * max ‖a‖ ‖b‖ := by
    rw [two_mul]
    exact (norm_sub_le a b).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (Real.rpow_le_rpow (norm_nonneg _) hh hp.le).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

lemma mollify_lp {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ⊤)
    (hu : MemLp u p volume) (hc : HasCompactSupport u) :
    Tendsto (fun k => lpNorm (u - mollify k u) p volume) atTop (𝓝 0) := by
  have h0 := (zero_lt_one.trans_le hp).ne'
  have hr := ENNReal.toReal_pos h0 ht
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  let v := fun x => ‖u x‖ ^ p.toReal
  let C := (2 : ℝ) ^ p.toReal
  have hv : Integrable v volume := hu.integrable_norm_rpow h0 ht
  have hi := hu.locallyIntegrable hp
  have hm (k : ℕ) : Integrable (mollify k v) volume :=
    (kernel n k).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hv
  have he (k : ℕ) : ∫ x, mollify k v x = ∫ x, v x := by
    rw [mollify, integral_convolution _ (kernel n k).integrable_normed hv,
      (kernel n k).integral_normed, lsmul_apply, one_smul]
  have hd k := hu.sub (test_mem (mollify_test hi hc k) p)
  have hl : Tendsto (fun k => ∫ x, ‖(u - mollify k u) x‖ ^ p.toReal) atTop (𝓝 0) := by
    refine moving_bound (u := fun x => C * (v x + v x))
      (B := fun k x => C * (v x + mollify k v x)) ((hv.add hv).const_mul _)
      (fun x => by unfold C v; positivity) (fun k => (hv.add (hm k)).const_mul _) (fun k => ?_)
      ?_ (fun k => ((hd k).integrable_norm_rpow h0 ht).1) (fun k x => ?_) ?_
    · rw [integral_const_mul, integral_const_mul, integral_add hv (hm k), integral_add hv hv, he]
    · filter_upwards [mollify_ae hv.locallyIntegrable] with x hx
      exact (tendsto_const_nhds.add hx).const_mul _
    · refine ⟨by positivity, (sub_power_bound (u x) (mollify k u x) hr).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mollify_power hr1 hi hv k x))
        (by positivity)
    · filter_upwards [mollify_ae hi] with x hx
      have hh := ((tendsto_const_nhds (x := u x)).sub hx).norm
      rw [sub_self, norm_zero] at hh
      exact hh.rpow_const_nhds_zero hr
  exact (hl.rpow_const_nhds_zero (inv_pos.mpr hr)).congr
    (fun k => (lpNorm_eq_integral_norm_rpow_toReal h0 ht (hd k).1).symm)


end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

lemma compact_approx (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hc : HasCompactSupport u)
    (hg : ∀ i, HasCompactSupport (fun x => g x i)) : Approximable u g := by
  have ht (k : ℕ) := mollify_test (hu.1.locallyIntegrable (crit_ge hn)) hc k
  have hlim : Tendsto (fun k => gradientNorm (g - partialDeriv (mollify k u))) atTop (𝓝 0) := by
    refine gradient_limit (G := fun k => g - partialDeriv (mollify k u))
      (fun k i => (hu.2.1 i).sub (test_dmem (ht k) i)) fun i => ?_
    refine (mollify_lp (by norm_num) (by simp) (hu.2.1 i) (hg i)).congr fun k => ?_
    rw [← mollify_pd hu (crit_ge hn)]
    rfl
  have hl := mollify_lp (crit_ge hn) ENNReal.ofReal_ne_top hu.1 hc
  intro ε hε
  obtain ⟨k, hk, hk'⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
    (hl.eventually (gt_mem_nhds hε))).exists
  exact ⟨_, ht k, le_of_lt hk, le_of_lt hk'⟩

lemma weak_approx (hn : 3 ≤ n) (hu : HasWeakGradient u g) : Approximable u g := by
  intro ε hε
  have hc := crit_ge hn
  have hl := window_lp hc ENNReal.ofReal_ne_top hu.1
  have he : 0 < ε / 2 := by positivity
  obtain ⟨k, hk, hk'⟩ := (((window_gradient hn hu).eventually (gt_mem_nhds he)).and
    (hl.eventually (gt_mem_nhds he))).exists
  have ht := window_test n k
  have hw := weak_cutoff hn hu ht
  have hg (i : Fin n) : HasCompactSupport (fun x => productGrad (window n k) u g x i) := by
    exact (ht.2.mul_right (f' := fun x => g x i)).add ((partial_compact ht i).mul_left (f := u))
  obtain ⟨ψ, hψ, h1, h2⟩ := compact_approx hn hw ht.2.mul_right hg _ he
  refine ⟨ψ, hψ, ?_, ?_⟩
  · let G := productGrad (window n k) u g
    have hh := grad_triangle (g := g - G) (h := G - partialDeriv ψ)
      (fun i => (hu.2.1 i).sub (hw.2.1 i)) (fun i => (hw.2.1 i).sub (test_dmem hψ i))
    rw [sub_add_sub_cancel] at hh
    exact hh.trans ((add_le_add (le_of_lt hk) h1).trans_eq (add_halves ε))
  · exact (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := ψ) hu.1 hw.1 hc).trans
      ((add_le_add (le_of_lt hk') h2).trans_eq (add_halves ε))

lemma weak_sobolev (hn : 3 ≤ n) (hu : HasWeakGradient u g) :
    lpNorm u (crit n) volume ≤ sobConst n * gradientNorm g :=
  sobolev_of_approx hn hu (weak_approx hn hu)

lemma weak_residual (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hv : HasWeakGradient v h) :
    |action u g v h| ≤ residualNorm u g * gradientNorm h :=
  residual_of_approx hn hu hv (weak_approx hn hv)

lemma weak_remainder_sobolev {m : ℕ} (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (z : Fin m → Space n) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) :
    lpNorm (u - ∑ i, bubble (z i) (s i)) (crit n) volume ≤
      sobConst n * gradientError g z s :=
  remainder_sobolev hn hu (weak_approx hn hu) z s hs


end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

lemma subcritical_dual (hn : 3 ≤ n) (h5 : n ≤ 5) :
    1 < criticalPower n - 1 ∧ 1 ≤ dualCrit n ∧
    2 * halfDim n * (dualCrit n).toReal < n ∧ (n : ℝ) < 4 * (dualCrit n).toReal ∧
    (2 + halfDim n) * (dualCrit n).toReal = n := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : (n : ℝ) ≤ 5 := by exact_mod_cast h5
  have hp := power_gt_one hn
  have h2 : 0 < (n : ℝ) - 2 := by linarith
  have he : (dualCrit n).toReal = 2 * n / (n + 2 : ℝ) := by
    rw [dualCrit, ENNReal.toReal_ofReal (by positivity), criticalPower]
    field_simp
    ring
  rw [he]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_sub_iff_add_lt, criticalPower, lt_div_iff₀ h2]
    linarith
  · rw [dualCrit, ENNReal.one_le_ofReal, le_div_iff₀ (by linarith)]
    linarith
  · unfold halfDim
    field_simp
    nlinarith
  · field_simp
    nlinarith
  · unfold halfDim
    field_simp
    ring

def localSing (x : Space n) := (Metric.ball (0 : Space n) 1).indicator
  (fun y => ‖y‖ ^ (-(2 * halfDim n))) x

def dualProfile (x : Space n) := (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ)) + localSing x

lemma localSing_nonneg (x : Space n) : 0 ≤ localSing x := by
  unfold localSing
  exact Set.indicator_nonneg (fun y _ => by positivity) x

lemma dualProfile_nonneg (x : Space n) : 0 ≤ dualProfile x :=
  add_nonneg (by positivity) (localSing_nonneg x)

lemma dualProfile_meas (n : ℕ) : Measurable (dualProfile (n := n)) := by
  exact Measurable.add (by fun_prop) (Measurable.indicator (by fun_prop) measurableSet_ball)

lemma dualProfile_mem (hn : 3 ≤ n) (h5 : n ≤ 5) :
    MemLp (dualProfile (n := n)) (dualCrit n) volume := by
  obtain ⟨_, hp, hsmall, hlarge, _⟩ := subcritical_dual hn h5
  have h0 := (zero_lt_one.trans_le hp).ne'
  have ht : dualCrit n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hd : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hi : MemLp (fun x : Space n => (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ))) (dualCrit n) volume := by
    have hdim : (Module.finrank ℝ (Space n) : ℝ) < 4 * (dualCrit n).toReal := by rwa [hd]
    rw [← integrable_norm_rpow_iff (by apply Measurable.aestronglyMeasurable; fun_prop) h0 ht]
    have he : -(4 * (dualCrit n).toReal) / 2 = -(2 : ℝ) * (dualCrit n).toReal := by ring
    refine (integrable_rpow_neg_one_add_norm_sq (μ := volume) hdim).congr
      (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (by positivity), he]
  refine hi.add (g := localSing) ?_
  let f := fun y : Space n => ‖y‖ ^ (-(2 * halfDim n))
  have hf : Measurable f := by unfold f; fun_prop
  change MemLp ((Metric.ball (0 : Space n) 1).indicator f) _ _
  rw [memLp_indicator_iff_restrict measurableSet_ball,
    ← integrable_norm_rpow_iff hf.aestronglyMeasurable h0 ht]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (by rw [hd]; omega)
    (α := 2 * halfDim n * (dualCrit n).toReal) (by rwa [hd]) (Eventually.of_forall fun x => ?_)
    (by apply Measurable.aestronglyMeasurable; unfold f; fun_prop)
  dsimp only [f]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg (by positivity),
    ← Real.rpow_mul (norm_nonneg _), neg_mul, one_mul]

def scaleDual (z : Space n) (s : ℝ) (x : Space n) :=
  s ^ (2 + halfDim n) * dualProfile (s • (x - z))

lemma scaleDual_norm (hn : 3 ≤ n) (h5 : n ≤ 5) {s : ℝ} (hs : 0 < s) (z : Space n) :
    MemLp (scaleDual z s) (dualCrit n) volume ∧
    lpNorm (scaleDual z s) (dualCrit n) volume =
      lpNorm (dualProfile (n := n)) (dualCrit n) volume := by
  obtain ⟨_, hp, _, _, hc⟩ := subcritical_dual hn h5
  have h0 := (zero_lt_one.trans_le hp).ne'
  have ht : dualCrit n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : AEStronglyMeasurable (scaleDual z s) volume :=
    (measurable_const.mul ((dualProfile_meas n).comp (show Measurable (fun x => s • (x - z)) by fun_prop))).aestronglyMeasurable
  have hf := dualProfile_mem hn h5
  let f := fun y : Space n => ‖dualProfile y‖ ^ (dualCrit n).toReal
  have he (x : Space n) : ‖scaleDual z s x‖ ^ (dualCrit n).toReal = s ^ n * f (s • (x - z)) := by
    rw [scaleDual, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _),
      Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hs.le, hc, Real.rpow_natCast]
  constructor
  · rw [← integrable_norm_rpow_iff hm h0 ht]
    simp_rw [he, sub_eq_add_neg]
    exact (((hf.integrable_norm_rpow h0 ht).comp_smul hs.ne').comp_add_right (-z)).const_mul _
  · rw [lpNorm_eq_integral_norm_rpow_toReal h0 ht hm, lpNorm_eq_integral_norm_rpow_toReal h0 ht hf.1]
    simp_rw [he, scale_mass hs z f]
    rfl


end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {s t : ℝ}

lemma dual_tail (x : Space n) :
    1 / (1 + ‖x‖ ^ 2) ^ 2 ≤ dualProfile x := by
  rw [dualProfile, Real.rpow_neg (by positivity), Real.rpow_two, one_div]
  exact le_add_of_nonneg_right (localSing_nonneg _)

lemma dual_point (hn : 3 ≤ n) (h5 : n ≤ 5) {D R : ℝ} (x y : Space n)
    (hy : y ≠ 0) (hd : 1 + ‖x‖ ^ 2 ≤ D) (hr : 0 < R)
    (he : R ≤ 4 ∨ R * ‖y‖ ^ 2 ≤ 4 * D) :
    R ^ halfDim n / D ^ 2 ≤
      4 ^ halfDim n * (dualProfile x + 4 * dualProfile y) := by
  have hd1 : 1 ≤ D := by linarith [sq_nonneg ‖x‖]
  have hd0 : 0 < D := by linarith
  have ha := half_pos hn
  have ha2 : halfDim n ≤ 2 := by
    have : (n : ℝ) ≤ 5 := by exact_mod_cast h5
    unfold halfDim
    linarith
  have hx := dualProfile_nonneg x
  have hy0 := dualProfile_nonneg y
  rcases le_or_gt R 4 with h | h
  · have hh : 1 / D ^ 2 ≤ dualProfile x :=
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hd 2)).trans
        (dual_tail x)
    rw [div_eq_mul_one_div]
    exact mul_le_mul (Real.rpow_le_rpow hr.le h ha.le)
      (hh.trans (le_add_of_nonneg_right (by positivity))) (by positivity) (by positivity)
  have hp := norm_pos_iff.mpr hy
  have hR : R ≤ 4 * D / ‖y‖ ^ 2 := (le_div_iff₀ (by positivity)).mpr (he.resolve_left h.not_ge)
  have hh : 1 ≤ D / ‖y‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right h (sq_pos_of_pos hp), he.resolve_left h.not_ge]
  rw [mul_div_assoc] at hR
  refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow hr.le hR ha.le)
    (sq_nonneg _)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_add_of_nonneg_left hx)) (by positivity)
  rcases lt_or_ge ‖y‖ 1 with h1 | h1
  · have hl : ‖y‖ ^ (-(2 * halfDim n)) ≤ dualProfile y := by
      unfold dualProfile localSing
      rw [Set.indicator_of_mem (show y ∈ Metric.ball (0 : Space n) 1 by simpa using h1)]
      exact le_add_of_nonneg_left (by positivity)
    refine le_trans ?_ (hl.trans (by linarith))
    rw [Real.div_rpow hd0.le (by positivity), ← Real.rpow_two ‖y‖, ← Real.rpow_mul hp.le,
      Real.rpow_neg hp.le, div_right_comm, ← one_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr
      ((Real.rpow_le_rpow_of_exponent_le hd1 ha2).trans_eq (Real.rpow_two _))) (by positivity)
  · refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hh ha2)
      (sq_nonneg _)).trans ?_
    rw [Real.rpow_two, div_pow, div_right_comm, div_self (by positivity : D ^ 2 ≠ 0)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (dual_tail y) (by norm_num : (0 : ℝ) ≤ 4))
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 1 ≤ ‖y‖ ^ 2 by nlinarith,
      pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2)
        (show 1 + ‖y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 by nlinarith) 2]

def mix (z : Space n) (s : ℝ) (w : Space n) (t : ℝ) (x : Space n) :=
  bubble z s x ^ (criticalPower n - 1) * bubble w t x

def mixConst (n : ℕ) := n * ((n : ℝ) - 2) * amp n * 4 ^ halfDim n

lemma mixConst_pos (hn : 3 ≤ n) : 0 < mixConst n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := amp_pos hn
  have h2 : 0 < (n : ℝ) - 2 := by linarith
  unfold mixConst
  positivity

lemma mix_point (hn : 3 ≤ n) (h5 : n ≤ 5) (hs : 0 < s) (ht : 0 < t)
    (z w x : Space n) (hx : x ≠ w) :
    ‖mix z s w t x‖ ≤ mixConst n * weight z s w t *
      (scaleDual z s x + 4 * scaleDual w s x) := by
  let D := denom z s x
  let T := denom w t x
  let H := separation z s w t
  let R := H * t / (T * s)
  have hd : 0 < D := denom_pos z s x
  have ht' : 0 < T := denom_pos w t x
  have hh : 0 < H := sep_pos hs ht z w
  have hr : 0 < R := by unfold R; positivity
  have ha : 1 + ‖s • (x - z)‖ ^ 2 ≤ D := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg hs.le]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sq_le x z) (sq_nonneg _))
  have hb : R ≤ 4 ∨ R * ‖s • (x - w)‖ ^ 2 ≤ 4 * D := by
    by_cases h : H ≤ 4 * (s / t * T)
    · left
      unfold R
      field_simp at h ⊢
      linarith
    right
    have hc : H ≤ 4 * (t / s * D) := by
      have h' : H ≤ 2 * (s / t * T + t / s * D) := sep_split hs ht x z w
      linarith
    have h1 : t ^ 2 * ‖x - w‖ ^ 2 ≤ T :=
      (mul_le_mul_of_nonneg_left (norm_sq_le x w) (sq_nonneg t)).trans
        (le_add_of_nonneg_left one_pos.le)
    rw [norm_smul, mul_pow, Real.norm_of_nonneg hs.le]
    unfold R
    field_simp at hc ⊢
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ t * ‖x - w‖ ^ 2 by positivity),
      mul_le_mul_of_nonneg_left h1 hd.le]
  have hm := dual_point hn h5 _ _ (smul_ne_zero hs.ne' (sub_ne_zero.mpr hx)) ha hr hb
  have he : bubble w t x = amp n * weight z s w t * s ^ halfDim n * R ^ halfDim n := by
    have he' : t / T = H⁻¹ * s * R := by unfold R; field_simp
    change amp n * (t / T) ^ halfDim n = amp n * H ^ (-halfDim n) * _ * _
    rw [he', Real.mul_rpow (by positivity) hr.le, Real.mul_rpow (by positivity) hs.le,
      Real.inv_rpow hh.le, Real.rpow_neg hh.le]
    ring
  have hz := bubble_pos hn hs z x
  have hw := bubble_pos hn ht w x
  have hk : 0 ≤ n * ((n : ℝ) - 2) * amp n * weight z s w t * s ^ (2 + halfDim n) := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have : 0 < (n : ℝ) - 2 := by linarith
    have := amp_pos hn
    have := sep_pos hs ht z w
    unfold weight
    positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hm hk).trans_eq ?_)
  · rw [mix, Real.norm_of_nonneg (by positivity), Real.rpow_sub_one hz.ne',
      bubble_power hn hs, he, Real.rpow_add hs, Real.rpow_two]
    have hd' := denom_pos z s x
    unfold D
    field_simp
  · unfold mixConst scaleDual
    ring
lemma mix_norm (hn : 3 ≤ n) (h5 : n ≤ 5) (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    MemLp (mix z s w t) (dualCrit n) volume ∧
    lpNorm (mix z s w t) (dualCrit n) volume ≤
      mixConst n * weight z s w t * (5 * lpNorm (dualProfile (n := n)) (dualCrit n) volume) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hf, hf'⟩ := scaleDual_norm hn h5 hs z
  obtain ⟨hg, hg'⟩ := scaleDual_norm hn h5 hs w
  let C := mixConst n * weight z s w t
  let F := scaleDual z s + (4 : ℝ) • scaleDual w s
  have hc : 0 ≤ C := mul_nonneg (mixConst_pos hn).le
    (Real.rpow_nonneg (sep_pos hs ht z w).le _)
  have hb : MemLp (C • F) (dualCrit n) volume :=
    (hf.add (hg.const_smul (4 : ℝ))).const_smul C
  have ha : ∀ᵐ x ∂volume, ‖mix z s w t x‖ ≤ (C • F) x := by
    filter_upwards [volume.ae_ne w] with x hx
    exact mix_point hn h5 hs ht z w x hx
  have hm : AEStronglyMeasurable (mix z s w t) volume :=
    (((bubble_smooth hs z).continuous.rpow_const (fun x => Or.inl (bubble_pos hn hs z x).ne')).mul
      (bubble_smooth ht w).continuous).aestronglyMeasurable
  refine ⟨hb.mono' hm ha, ?_⟩
  have hh := ENNReal.toReal_mono hb.2.ne (eLpNorm_mono_ae_real ha)
  rw [toReal_eLpNorm hm, toReal_eLpNorm hb.1, lpNorm_const_smul] at hh
  change lpNorm (mix z s w t) (dualCrit n) volume ≤ ‖C‖ * lpNorm F (dualCrit n) volume at hh
  rw [Real.norm_of_nonneg hc] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine (lpNorm_add_le (g := (4 : ℝ) • scaleDual w s) hf (subcritical_dual hn h5).2.1).trans ?_
  rw [lpNorm_const_smul, hf', hg']
  change _ + ‖(4 : ℝ)‖ * lpNorm (dualProfile (n := n)) (dualCrit n) volume ≤ _
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  linarith

lemma mix_le_overlap (hn : 3 ≤ n) (h5 : n ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z w : Space n) (s t : ℝ), 0 < s → 0 < t →
      lpNorm (mix z s w t) (dualCrit n) volume ≤ C * overlap z s w t := by
  obtain ⟨c, _, hc, _, hb⟩ := overlap_comparable hn
  let K := mixConst n * (5 * lpNorm (dualProfile (n := n)) (dualCrit n) volume)
  have hk : 0 ≤ K := mul_nonneg (mixConst_pos hn).le (mul_nonneg (by norm_num) lpNorm_nonneg)
  refine ⟨K / c + 1, by positivity, fun z w s t hs ht => ?_⟩
  refine (mix_norm hn h5 hs ht z w).2.trans ?_
  have hh := mul_le_mul_of_nonneg_left (hb z w s t hs ht).1 (div_nonneg hk hc.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at hh
  change mixConst n * weight z s w t * _ ≤ _
  rw [mul_right_comm]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le)
    (overlap_pos hn hs ht z w).le)


end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {m : ℕ} {a b p : ℝ}

lemma power_tangent (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p + p * a ^ (p - 1) * (b - a) ≤ b ^ p := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith : p ≠ 0),
      Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero, zero_mul, add_zero]
    positivity
  have hh := one_add_mul_self_le_rpow_one_add (s := b / a - 1)
    (by linarith [div_nonneg hb h.le]) hp.le
  rw [add_sub_cancel, Real.div_rpow hb h.le, le_div_iff₀ (by positivity)] at hh
  rw [Real.rpow_sub_one h.ne']
  exact le_trans (le_of_eq (by field_simp)) hh

lemma power_diff (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |b ^ p - a ^ p| ≤ p * (max a b) ^ (p - 1) * |b - a| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha h (by linarith : 0 ≤ p)))]
    linarith [power_tangent hp hb ha]
  · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hb h (by linarith : 0 ≤ p)))]
    linarith [power_tangent hp ha hb]

lemma taylor_nonneg (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |b ^ p - a ^ p - p * a ^ (p - 1) * (b - a)| ≤
      p * (p - 1) * (max a b) ^ (p - 2) * (b - a) ^ 2 := by
  have hp' : 1 < p := by linarith
  have h := power_tangent hp' ha hb
  have hj := power_tangent hp' hb ha
  rw [abs_of_nonneg (by linarith : 0 ≤ b ^ p - a ^ p - p * a ^ (p - 1) * (b - a))]
  have he := power_diff (show 1 < p - 1 by linarith) ha hb
  rw [show p - 1 - 1 = p - 2 by ring] at he
  have hk := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (abs_nonneg (b - a)))
    (show 0 ≤ p by linarith)
  have hh := mul_le_mul_of_nonneg_left (le_abs_self ((b ^ (p - 1) - a ^ (p - 1)) * (b - a)))
    (show 0 ≤ p by linarith)
  rw [abs_mul] at hh
  nlinarith only [hj, hh, hk, congrArg
    (fun r => p * (p - 1) * (max a b) ^ (p - 2) * r) (sq_abs (b - a))]

def taylorConst (p : ℝ) := p * (p - 1) * 2 ^ (p - 2) + (p + 2)

lemma taylor_signed (hp : 2 < p) (ha : 0 ≤ a) (r : ℝ) :
    |(a + r) * |a + r| ^ (p - 1) - a ^ p - p * a ^ (p - 1) * r| ≤
      taylorConst p * (a ^ (p - 2) * r ^ 2 + |r| ^ p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have ha' : 0 ≤ a ^ (p - 2) * r ^ 2 := by positivity
  have hb : 0 ≤ |r| ^ p := by positivity
  have hf : 0 ≤ p * (p - 1) * 2 ^ (p - 2) := by positivity
  have hmul (y : ℝ) (hy : 0 ≤ y) : y * y ^ (p - 1) = y ^ p := by
    rcases hy.eq_or_lt with h | h
    · rw [← h, zero_mul, Real.zero_rpow hp0.ne']
    rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']
  rcases le_or_gt 0 (a + r) with h | h
  · rw [abs_of_nonneg h, hmul _ h]
    have ht := taylor_nonneg hp ha h
    rw [add_sub_cancel_left] at ht
    refine ht.trans ?_
    have hmx : max a (a + r) ≤ 2 * max a |r| := by
      rw [two_mul]
      exact max_le (by linarith [le_max_left a |r|])
        (add_le_add (le_max_left _ _) ((le_abs_self r).trans (le_max_right _ _)))
    have hpow := Real.rpow_le_rpow (ha.trans (le_max_left _ _)) hmx hp2.le
    rw [Real.mul_rpow (by norm_num) (ha.trans (le_max_left _ _))] at hpow
    have hs : (max a |r|) ^ (p - 2) * r ^ 2 ≤ a ^ (p - 2) * r ^ 2 + |r| ^ p := by
      rcases le_total |r| a with h' | h'
      · rw [max_eq_left h']
        exact le_add_of_nonneg_right hb
      rw [max_eq_right h']
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left ha')
      rw [← sq_abs r, ← Real.rpow_two, ← Real.rpow_add_of_nonneg (abs_nonneg _)
        hp2.le (by norm_num), sub_add_cancel]
    have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
      (mul_nonneg hp0.le hp1.le)) (sq_nonneg r)
    unfold taylorConst
    linarith only [hc, mul_le_mul_of_nonneg_left hs hf,
      mul_nonneg (show 0 ≤ p + 2 by linarith) (add_nonneg ha' hb)]
  · have h1 : |a + r| ≤ |r| := by rw [abs_of_neg h]; linarith [neg_le_abs r]
    have h2 : a ≤ |r| := by linarith [neg_le_abs r]
    have h3 := Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
    have h4 := Real.rpow_le_rpow ha h2 hp0.le
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ha h2 hp1.le) (abs_nonneg r)) hp0.le
    rw [mul_comm (|r| ^ (p - 1)), hmul _ (abs_nonneg _)] at h5
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hmul _ (abs_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg ha p), abs_mul,
      abs_of_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg ha _))]
    unfold taylorConst
    linarith only [h3, h4, h5, mul_nonneg hf (add_nonneg ha' hb),
      mul_nonneg (show 0 ≤ p + 2 by linarith) ha']

def nonlinearCost (p : ℝ) (m : ℕ) := p * (m : ℝ) ^ (p - 1) * 2 ^ p

lemma sum_power_error (hp : 1 < p) (hm : 0 < m) (a c : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (hc' : ∀ i, c i ≤ 2) :
    |(∑ i, c i * a i) ^ p - ∑ i, (c i * a i) ^ p| ≤ nonlinearCost p m *
      ∑ i, ∑ j, if i = j then 0 else a i ^ (p - 1) * a j := by
  let b := fun i => c i * a i
  let S := ∑ i, b i
  have hb (i) : 0 < b i := mul_pos (hc i) (ha i)
  have hi (i) : b i ≤ S := Finset.single_le_sum (fun j _ => (hb j).le) (Finset.mem_univ i)
  obtain ⟨i, hi', hmax⟩ := Finset.exists_max_image Finset.univ b
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hs := (hb i).trans_le (hi i)
  have h0 : 0 < p := by linarith
  have h1 : 0 < p - 1 := by linarith
  have hle : ∑ j, b j ^ p ≤ S ^ p := by
    calc
      _ ≤ ∑ j, b j * S ^ (p - 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hb j).le (hi j) h1.le) (hb j).le
        rwa [Real.rpow_sub_one (hb j).ne', mul_div_cancel₀ _ (hb j).ne'] at h
      _ = _ := by rw [← Finset.sum_mul, Real.rpow_sub_one hs.ne']; exact mul_div_cancel₀ _ hs.ne'
  have hu : S ≤ m * b i := by
    simpa [S] using Finset.sum_le_sum (s := Finset.univ) hmax
  have hh := Real.rpow_le_rpow hs.le hu h1.le
  rw [Real.mul_rpow (by positivity) (hb i).le] at hh
  let F (j k : Fin m) := if j = k then 0 else a j ^ (p - 1) * a k
  have hF (j k) : 0 ≤ F j k := by
    unfold F
    split
    · exact le_rfl
    exact mul_nonneg (Real.rpow_nonneg (ha j).le _) (ha k).le
  have hK : 0 ≤ nonlinearCost p m := by unfold nonlinearCost; positivity
  change |S ^ p - ∑ j, b j ^ p| ≤ nonlinearCost p m * ∑ j, ∑ k, F j k
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun j => ∑ k, F j k) (fun j _ => Finset.sum_nonneg fun k _ => hF j k) hi') hK)
  have ht := power_tangent hp hs.le (hb i).le
  have hj : b i ^ p ≤ ∑ j, b j ^ p := Finset.single_le_sum
    (fun j _ => Real.rpow_nonneg (hb j).le p) hi'
  refine le_trans (show S ^ p - ∑ j, b j ^ p ≤ p * S ^ (p - 1) * (S - b i) by linarith) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh h0.le)
    (sub_nonneg.mpr (hi i))) ?_
  have he : S - b i = ∑ j, (b j - if i = j then b j else 0) := by
    simp [Finset.sum_sub_distrib, S]
  rw [he, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · simp [hij, F]
  simp only [F, if_neg hij, sub_zero]
  have hk : c i ^ (p - 1) * c j ≤ (2 : ℝ) ^ p := by
    have h := mul_le_mul (Real.rpow_le_rpow (hc i).le (hc' i) h1.le) (hc' j)
      (hc j).le (by positivity)
    rwa [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0), div_mul_cancel₀ _ (by norm_num)] at h
  unfold b nonlinearCost
  rw [Real.mul_rpow (hc i).le (ha i).le]
  have := ha i
  have := ha j
  convert! mul_le_mul_of_nonneg_left hk
    (show 0 ≤ p * (m : ℝ) ^ (p - 1) * a i ^ (p - 1) * a j by positivity) using 1 <;> ring


def interactionError (z : Fin m → Space n) (s c : Fin m → ℝ) (x : Space n) :=
  profile z s c x ^ criticalPower n - ∑ i, (c i * bubble (z i) (s i) x) ^ criticalPower n

lemma interaction_bound (hn : 3 ≤ n) (h5 : n ≤ 5) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Fin m → Space n) (s c : Fin m → ℝ),
      (∀ i, 0 < s i) → (∀ i, 0 < c i) → (∀ i, c i ≤ 2) →
      MemLp (interactionError z s c) (dualCrit n) volume ∧
      lpNorm (interactionError z s c) (dualCrit n) volume ≤ C * totalPair z s := by
  obtain ⟨B, hb, hB⟩ := mix_le_overlap hn h5
  have hp := power_gt_one hn
  have hq := (subcritical_dual hn h5).2.1
  let K := nonlinearCost (criticalPower n) m
  have hk : 0 < K := by
    have : 0 < criticalPower n := by linarith
    unfold K nonlinearCost
    positivity
  refine ⟨K * B, mul_pos hk hb, fun z s c hs hc hc' => ?_⟩
  let f (i j : Fin m) : Space n → ℝ := if i = j then 0 else mix (z i) (s i) (z j) (s j)
  let G (i : Fin m) := ∑ j, f i j
  have hf (i j : Fin m) : MemLp (f i j) (dualCrit n) volume := by
    unfold f
    split
    · exact MemLp.zero
    exact (mix_norm hn h5 (hs i) (hs j) _ _).1
  have hg (i : Fin m) : MemLp (G i) (dualCrit n) volume :=
    memLp_finsetSum' _ fun j _ => hf i j
  have ht : MemLp (K • ∑ i, G i) (dualCrit n) volume :=
    (memLp_finsetSum' _ (fun i _ => hg i)).const_smul K
  have hmaj (x : Space n) : ‖interactionError z s c x‖ ≤ (K • ∑ i, G i) x := by
    simpa only [interactionError, profile, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, K, G, f, ite_apply, Pi.zero_apply, mix] using
      (sum_power_error hp hm (fun i => bubble (z i) (s i) x) c
        (fun i => bubble_pos hn (hs i) _ _) hc hc')
  have hmeas : AEStronglyMeasurable (interactionError z s c) volume := by
    have hu : ∀ i, Measurable (bubble (z i) (s i)) :=
      fun i => (bubble_smooth (hs i) _).continuous.measurable
    apply Measurable.aestronglyMeasurable
    unfold interactionError profile
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  refine ⟨ht.mono' hmeas (Eventually.of_forall hmaj), (lpNorm_mono_real ht hmaj).trans ?_⟩
  rw [lpNorm_const_smul, mul_assoc]
  change ‖K‖ * _ ≤ K * _
  rw [Real.norm_of_nonneg hk.le]
  refine mul_le_mul_of_nonneg_left ((lpNorm_sum_le (fun i _ => hg i) hq).trans ?_) hk.le
  rw [totalPair, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (lpNorm_sum_le (fun j _ => hf i j) hq).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold f
  split
  · simp
  · exact hB _ _ _ _ (hs i) (hs j)


end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {s : ℝ}

def coordD (i : Fin n) (u : Space n → ℝ) (x : Space n) := partialDeriv u x i

lemma coord_smooth (hu : ContDiff ℝ ∞ u) (i : Fin n) : ContDiff ℝ ∞ (coordD i u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := axis i))

lemma coord_neg (hu : ContDiff ℝ ∞ u) (i : Fin n) : coordD i (-u) = -coordD i u := by
  ext x
  exact (along_axis (hu.neg.differentiable (by simp) x) i).unique
    (along_axis (hu.differentiable (by simp) x) i).neg

lemma coord_comm (hu : ContDiff ℝ ∞ u) (i j : Fin n) :
    coordD i (coordD j u) = coordD j (coordD i u) := by
  ext x
  have hd := (hu.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x
  have he (a b : Fin n) : coordD a (coordD b u) x =
      fderiv ℝ (fderiv ℝ u) x (axis a) (axis b) := by
    change fderiv ℝ (fun y => fderiv ℝ u y (axis b)) x (axis a) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [he, he]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq _ _

def lap (u : Space n → ℝ) (x : Space n) := ∑ i, coordD i (coordD i u) x

lemma lap_comm (hu : ContDiff ℝ ∞ u) (j : Fin n) : lap (coordD j u) = coordD j (lap u) := by
  have hd i := coord_smooth (coord_smooth hu i) i
  have hl : ContDiff ℝ ∞ (lap u) := ContDiff.sum (fun i _ => hd i)
  ext x
  have he := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => along_axis ((hd i).differentiable (by simp) x) j)
  have hh := (along_axis (hl.differentiable (by simp) x) j).unique he
  refine Eq.trans ?_ hh.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord_comm hu i j, coord_comm (coord_smooth hu i) i j]
  rfl

def translation (z : Space n) (s : ℝ) (i : Fin n) := -coordD i (bubble z s)

lemma translation_eq (hs : 0 < s) (z x : Space n) (i : Fin n) :
    translation z s i x = -bubbleGradient z s x i := by
  rw [translation, Pi.neg_apply, coordD, bubble_partial hs]

lemma translation_deriv (hs : 0 < s) (z x : Space n) (i : Fin n) :
    HasDerivAt (fun t => bubble (lineAt z i t) s x) (translation z s i x) 0 := by
  have he (t : ℝ) : bubble (lineAt z i t) s x = bubble z s (lineAt x i (-t)) := by
    have hd : squaredDistance x (lineAt z i t) = squaredDistance (lineAt x i (-t)) z := by
      unfold squaredDistance
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [lineAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [bubble, bubble, hd]
  simp_rw [he]
  rw [translation_eq hs]
  have hd : HasDerivAt (fun t => bubble z s (lineAt x i t)) (bubbleGradient z s x i) (- (0 : ℝ)) :=
    by rw [neg_zero]; exact bubble_deriv hs x z i
  simpa [Function.comp_def] using! hd.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg

lemma translation_lap (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) (j : Fin n) :
    lap (translation z s j) x =
      -(criticalPower n * bubble z s x ^ (criticalPower n - 1) * translation z s j x) := by
  have h := bubble_smooth hs z
  have hb : lap (bubble z s) = -(fun y => bubble z s y ^ criticalPower n) := by
    ext y
    have he (i : Fin n) : coordD i (bubble z s) = fun t => bubbleGradient z s t i := by
      ext t
      rw [coordD, bubble_partial hs]
    simp only [lap, he, Pi.neg_apply]
    exact bubble_laplacian hn hs z y
  have ht : lap (translation z s j) = -(coordD j (lap (bubble z s))) := by
    rw [← lap_comm h]
    ext y
    simp only [translation, lap, coord_neg (coord_smooth h j),
      coord_neg (coord_smooth (coord_smooth h j) _), Pi.neg_apply, Finset.sum_neg_distrib]
  have hc : ContDiff ℝ ∞ (fun y => bubble z s y ^ criticalPower n) :=
    h.rpow_const_of_ne (fun y => (bubble_pos hn hs z y).ne')
  have hd := (bubble_deriv hs x z j).rpow_const (p := criticalPower n)
    (Or.inr (power_gt_one hn).le)
  rw [line_zero] at hd
  have he := (along_axis (hc.differentiable (by simp) x) j).unique hd
  rw [ht, hb, coord_neg hc, neg_neg, coordD, he, translation_eq hs]
  ring

def mirror (z : Space n) (i : Fin n) (x : Space n) (j : Fin n) :=
  if i = j then 2 * z j - x j else x j

lemma mirror_integral (z : Space n) (i : Fin n) (u : Space n → ℝ) :
    ∫ x, u (mirror z i x) = ∫ x, u x := by
  have hm : MeasurePreserving (mirror z i) volume volume := by
    refine measurePreserving_pi (fun _ => volume) (fun _ => volume)
      (f := fun j t => if i = j then 2 * z j - t else t) fun j => ?_
    by_cases h : i = j
    · simpa only [if_pos h] using! (volume : Measure ℝ).measurePreserving_sub_left (2 * z j)
    · simpa only [if_neg h] using! MeasurePreserving.id (volume : Measure ℝ)
  have hi : Function.LeftInverse (mirror z i) (mirror z i) := by
    intro x
    ext j
    by_cases h : i = j <;> simp [mirror, h]
  let e : Space n ≃ᵐ Space n := ⟨⟨_, _, hi, hi⟩, hm.measurable, hm.measurable⟩
  exact hm.integral_comp e.measurableEmbedding u

lemma mirror_bubble (z x : Space n) (s : ℝ) (i : Fin n) :
    bubble z s (mirror z i x) = bubble z s x ∧ denom z s (mirror z i x) = denom z s x := by
  have he : squaredDistance (mirror z i x) z = squaredDistance x z := by
    unfold squaredDistance
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp only [mirror, h, if_true, if_false]
    ring
  simp [denom, bubble, he]

lemma translation_odd (_hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (i : Fin n)
    (hv : ∀ x, v (mirror z i x) = v x) :
    (∫ x, bubble z s x ^ (criticalPower n - 1) * translation z s i x * v x) = 0 := by
  let f := fun x => bubble z s x ^ (criticalPower n - 1) * translation z s i x * v x
  have he (x) : f (mirror z i x) = -f x := by
    obtain ⟨hb, hd⟩ := mirror_bubble z x s i
    simp only [f, hv, translation_eq hs, bubbleGradient, hb]
    unfold denom at hd
    rw [hd, mirror, if_pos rfl]
    ring
  have hh := mirror_integral z i f
  simp_rw [he, integral_neg] at hh
  change ∫ x, f x = 0
  linarith

lemma translation_orthogonal (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (i : Fin n) :
    (∫ x, bubble z s x ^ (criticalPower n - 1) * translation z s i x * bubble z s x) = 0 ∧
    (∫ x, bubble z s x ^ (criticalPower n - 1) * translation z s i x * scaleMode z s x) = 0 ∧
    ∀ j, i ≠ j →
      (∫ x, bubble z s x ^ (criticalPower n - 1) * translation z s i x * translation z s j x) = 0 := by
  refine ⟨translation_odd hn hs z i (fun x => (mirror_bubble z x s i).1),
    translation_odd hn hs z i (fun x => ?_), fun j hij => translation_odd hn hs z i (fun x => ?_)⟩
  · obtain ⟨hb, hd⟩ := mirror_bubble z x s i
    simp only [scaleMode, hb, hd]
  · obtain ⟨hb, hd⟩ := mirror_bubble z x s i
    unfold denom at hd
    simp only [translation_eq hs, bubbleGradient, hb, hd]
    rw [mirror, if_neg hij]


lemma translation_smooth (hs : 0 < s) (z : Space n) (j : Fin n) :
    ContDiff ℝ ∞ (translation z s j) :=
  (coord_smooth (bubble_smooth hs z) j).neg

lemma translation_bound (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) (j : Fin n) :
    ‖translation z s j x‖ ≤ ((n : ℝ) - 2) * s * bubble z s x := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < (n : ℝ) - 2 := by linarith
  have hd := denom_pos z s x
  have hb := bubble_pos hn hs z x
  have hq := mul_le_mul_of_nonneg_left (coord_sq_le x z j) (sq_nonneg s)
  have h : s * |x j - z j| ≤ denom z s x := by
    unfold denom
    nlinarith [sq_nonneg (s * |x j - z j| - 1), sq_abs (x j - z j),
      show (s * |x j - z j|) ^ 2 = s ^ 2 * (x j - z j) ^ 2 by rw [mul_pow, sq_abs]]
  rw [translation_eq hs, norm_neg, Real.norm_eq_abs]
  change |-((n : ℝ) - 2) * s ^ 2 * (x j - z j) * bubble z s x / denom z s x| ≤ _
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos h2, abs_of_nonneg (sq_nonneg _), abs_of_pos hb]
  convert! mul_le_mul_of_nonneg_left h
    (show 0 ≤ ((n : ℝ) - 2) * s * bubble z s x by positivity) using 1
  ring

lemma translation_partial (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) (j i : Fin n) :
    partialDeriv (translation z s j) x i =
      ((n : ℝ) - 2) * s ^ 2 * core z s x *
        (axis i j - n * (s ^ 2 * (x i - z i) * (x j - z j) / denom z s x)) := by
  have he (y) : translation z s j y =
      ((n : ℝ) - 2) * s ^ 2 * ((y j - z j) * core z s y) := by
    rw [translation_eq hs, bubbleGradient, core]
    unfold denom
    ring
  have hl : HasDerivAt (fun t => lineAt x i t j - z j) (axis i j) 0 := by
    simpa [lineAt] using!
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (axis i j)).const_add (x j)).sub_const (z j))
  have hd := (hl.mul (along_axis ((core_smooth hs z).differentiable (by simp) x) i)).const_mul
    (((n : ℝ) - 2) * s ^ 2)
  rw [line_zero, core_gradient hn hs] at hd
  refine (along_axis ((translation_smooth hs z j).differentiable (by simp) x) i).unique ?_
  simp_rw [he]
  have h := denom_pos z s x
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < (n : ℝ) - 2 := by linarith
  convert! hd using 1
  unfold core coreFactor bubbleGradient
  unfold denom at *
  field_simp
  ring

lemma core_ltwo (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) : MemLp (core z s) 2 volume := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [memLp_two_iff_integrable_sq (core_smooth hs z).continuous.aestronglyMeasurable]
  refine ((denom_integrable hs z (a := n) (by linarith)).const_mul (bubble z s z ^ 2)).congr
    (Eventually.of_forall fun x => ?_)
  have hd := denom_pos z s x
  have he := bubble_factor hn hs z x 2
  rw [Real.rpow_two, Real.rpow_two, show -(((n : ℝ) - 2) / 2 * 2) =
    -(n : ℝ) + 2 by ring, Real.rpow_add hd, Real.rpow_two] at he
  dsimp only [core]
  rw [div_pow, he]
  field_simp

lemma translation_weak (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (j : Fin n) :
    HasWeakGradient (translation z s j) (partialDeriv (translation z s j)) := by
  have h := translation_smooth hs z j
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < (n : ℝ) - 2 := by linarith
  refine ⟨((bubble_mem hn hs z).const_smul (((n : ℝ) - 2) * s)).mono'
    h.continuous.aestronglyMeasurable (Eventually.of_forall fun x => translation_bound hn hs z x j),
    fun i => ?_, fun _ hφ i => parts_test (h.of_le (by simp)) hφ i⟩
  refine ((core_ltwo hn hs z).const_smul (((n : ℝ) - 2) * s ^ 2 * (1 + n))).mono'
    (coord_smooth h i).continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hd := denom_pos z s x
  have hc := core_pos hn hs z x
  have hb : |s ^ 2 * (x i - z i) * (x j - z j) / denom z s x| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
    have hq := coord_sq_le x z j
    have hr := coord_sq_le x z i
    unfold denom
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left
        (show -(x i - z i) * (x j - z j) ≤ squaredDistance x z by
          nlinarith [sq_nonneg (x i - z i + (x j - z j))]) (sq_nonneg s)]
    · nlinarith [mul_le_mul_of_nonneg_left
        (show (x i - z i) * (x j - z j) ≤ squaredDistance x z by
          nlinarith [sq_nonneg (x i - z i - (x j - z j))]) (sq_nonneg s)]
  have ha : |axis i j| ≤ 1 := by unfold axis; split <;> norm_num
  rw [translation_partial hn hs, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity :
    0 < ((n : ℝ) - 2) * s ^ 2 * core z s x), Pi.smul_apply, smul_eq_mul, mul_right_comm _ (1 + _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub _ _).trans (add_le_add ha ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) hb



end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

open scoped InnerProductSpace

variable {s : ℝ} {z : Space n} {k : ℕ}

def weighted (z : Space n) (s : ℝ) (u : Space n → ℝ) (x : Space n) :=
  Real.sqrt (bubble z s x ^ (criticalPower n - 1)) * u x

lemma weighted_mem (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (hu : MemLp u (crit n) volume) :
    MemLp (weighted z s u) 2 volume := by
  have := crit_holder hn
  have hp := power_gt_one hn
  have hq : 0 < (criticalPower n - 1) / 2 := by linarith
  have hm := (bubble_mem hn hs z).norm_rpow_div (ENNReal.ofReal ((criticalPower n - 1) / 2))
  have he : (criticalPower n + 1) / ((criticalPower n - 1) / 2) = n := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 < (n : ℝ) - 2 := by linarith
    rw [div_eq_iff hq.ne']
    unfold criticalPower
    field_simp
    ring
  rw [ENNReal.toReal_ofReal hq.le, crit, ← ENNReal.ofReal_div_of_pos hq, he,
    ENNReal.ofReal_natCast] at hm
  have he' (x : Space n) : weighted z s u x = u x *
      ‖bubble z s x‖ ^ ((criticalPower n - 1) / 2) := by
    rw [weighted, Real.sqrt_eq_rpow, ← Real.rpow_mul (bubble_pos hn hs z x).le,
      Real.norm_of_nonneg (bubble_pos hn hs z x).le, mul_comm, mul_one_div]
  rw [funext he']
  exact hm.mul' hu

lemma inner_mem {u v : Space n → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ⟪hu.toLp _, hv.toLp _⟫_ℝ = ∫ x, u x * v x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

lemma gradient_inner (hu : HasWeakGradient u g) (hv : HasWeakGradient v h) :
    ⟪gradVector hu.2.1, gradVector hv.2.1⟫_ℝ = ∑ i, ∫ x, g x i * h x i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => inner_mem (hu.2.1 i) (hv.2.1 i)

lemma weighted_inner (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)
    (hu : HasWeakGradient u g) (hv : HasWeakGradient v h) :
    ⟪(weighted_mem hn hs z hu.1).toLp _, (weighted_mem hn hs z hv.1).toLp _⟫_ℝ =
      ∫ x, bubble z s x ^ (criticalPower n - 1) * u x * v x := by
  rw [inner_mem]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change weighted z s u x * weighted z s v x = _
  unfold weighted
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (Real.rpow_nonneg (bubble_pos hn hs z x).le _)]
  ring

lemma lap_test (hu : ContDiff ℝ ∞ u) (hφ : IsTest φ) :
    (∑ i, ∫ x, partialDeriv u x i * partialDeriv φ x i) = ∫ x, -lap u x * φ x := by
  have hi (i : Fin n) := parts_test ((coord_smooth hu i).of_le (m := 1) (by simp)) hφ i
  have hh (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x => coordD i (coordD i u) x * φ x) volume :=
    (((coord_smooth (coord_smooth hu i) i).continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left)
  change (∑ i, ∫ x, coordD i u x * partialDeriv φ x i) = _
  simp_rw [hi, Finset.sum_neg_distrib]
  simp only [lap, neg_mul, Finset.sum_mul, integral_neg, integral_finsetSum _ hh]
  rfl

lemma lap_pair (hn : 3 ≤ n) (hu : ContDiff ℝ ∞ u)
    (hw : HasWeakGradient u (partialDeriv u)) (hv : HasWeakGradient v h)
    (hm : MemLp (fun x => -lap u x) (dualCrit n) volume) :
    (∑ i, ∫ x, partialDeriv u x i * h x i) = ∫ x, -lap u x * v x := by
  have := dual_holder hn
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply small_error (C := n * gradientNorm (partialDeriv u) +
    lpNorm (fun x => -lap u x) (dualCrit n) volume)
  intro ε hε
  obtain ⟨ψ, hψ, h1, h2⟩ := weak_approx hn hv ε hε
  have he (i : Fin n) : (∫ x, partialDeriv u x i * h x i) -
      (∫ x, partialDeriv u x i * partialDeriv ψ x i) =
      ∫ x, partialDeriv u x i * (h - partialDeriv ψ) x i := by
    have a : Integrable (fun x => partialDeriv u x i * h x i) volume :=
      (hw.2.1 i).integrable_mul (hv.2.1 i)
    have b : Integrable (fun x => partialDeriv u x i * partialDeriv ψ x i) volume :=
      (hw.2.1 i).integrable_mul (test_dmem hψ i)
    simp only [Pi.sub_apply, mul_sub, integral_sub a b]
  have hh : (∫ x, -lap u x * v x) - (∫ x, -lap u x * ψ x) =
      ∫ x, -lap u x * (v - ψ) x := by
    have a : Integrable (fun x => -lap u x * v x) volume := hm.integrable_mul
      (show MemLp v (crit n) volume from hv.1)
    have b : Integrable (fun x => -lap u x * ψ x) volume := hm.integrable_mul (test_mem hψ (crit n))
    simp only [Pi.sub_apply, mul_sub, integral_sub a b]
  have hg (i) : MemLp (fun x => (h - partialDeriv ψ) x i) 2 volume :=
    (hv.2.1 i).sub (test_dmem hψ i)
  rw [← sub_sub_sub_cancel_right _ _ (∫ x, -lap u x * ψ x), hh, ← lap_test hu hψ,
    ← Finset.sum_sub_distrib, zero_add, add_mul]
  simp_rw [he]
  refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    ((pairing_le (q := crit n) hm (hv.1.sub (test_mem hψ _))).trans (mul_le_mul_of_nonneg_left h2 lpNorm_nonneg)))
  have hi (i) := (pairing_le (hw.2.1 i) (hg i)).trans (mul_le_mul (component_le hw.2.1 i)
    ((component_le hg i).trans h1) lpNorm_nonneg (grad_nonneg _))
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i


lemma weighted_source (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)
    (hu : MemLp u (crit n) volume) :
    MemLp (fun x => bubble z s x ^ (criticalPower n - 1) * u x) (dualCrit n) volume := by
  have hp := power_gt_one hn
  have hq : 0 < criticalPower n - 1 := by linarith
  have hm := (bubble_mem hn hs z).norm_rpow_div (ENNReal.ofReal (criticalPower n - 1))
  let q := ENNReal.ofReal ((criticalPower n + 1) / (criticalPower n - 1))
  rw [ENNReal.toReal_ofReal hq.le, crit, ← ENNReal.ofReal_div_of_pos hq] at hm
  have : q.HolderTriple (crit n) (dualCrit n) := by
    apply ENNReal.HolderTriple.of_toReal
    unfold q crit dualCrit
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    refine ⟨?_, by positivity, by positivity⟩
    field_simp
    ring
  simp_rw [Real.norm_of_nonneg (bubble_pos hn hs z _).le] at hm
  exact hu.mul' (show MemLp _ q volume from hm)

def Eigenfunction (z : Space n) (s L : ℝ) (u : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasWeakGradient u (partialDeriv u) ∧
    ∀ x, lap u x = -(L * bubble z s x ^ (criticalPower n - 1) * u x)

lemma eigen_inner (hn : 3 ≤ n) (hs : 0 < s) {L : ℝ}
    (hu : Eigenfunction z s L u) (hv : HasWeakGradient v h) :
    ⟪gradVector hu.2.1.2.1, gradVector hv.2.1⟫_ℝ =
      L * ⟪(weighted_mem hn hs z hu.2.1.1).toLp _, (weighted_mem hn hs z hv.1).toLp _⟫_ℝ := by
  have he (x) : -lap u x = L * (bubble z s x ^ (criticalPower n - 1) * u x) := by
    rw [hu.2.2, neg_neg, mul_assoc]
  have hm : MemLp (fun x => -lap u x) (dualCrit n) volume := by
    simp_rw [he]
    exact (weighted_source hn hs z hu.2.1.1).const_smul L
  rw [gradient_inner hu.2.1 hv, lap_pair hn hu.1 hu.2.1 hv hm,
    weighted_inner hn hs z hu.2.1 hv, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [he, mul_assoc L])

lemma translation_eigen (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (i : Fin n) :
    Eigenfunction z s (criticalPower n) (translation z s i) :=
  ⟨translation_smooth hs z i, translation_weak hn hs z i, fun x => translation_lap hn hs z x i⟩

lemma translation_energy_orthogonal (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (i : Fin n) :
    (∑ j, ∫ x, partialDeriv (translation z s i) x j * bubbleGradient z s x j) = 0 ∧
    (∑ j, ∫ x, partialDeriv (translation z s i) x j * scaleGrad z s x j) = 0 ∧
    ∀ l, i ≠ l →
      (∑ j, ∫ x, partialDeriv (translation z s i) x j * partialDeriv (translation z s l) x j) = 0 := by
  have ht := translation_eigen hn hs z i
  have he {f : Space n → ℝ} {F : Space n → Space n} (hf : HasWeakGradient f F)
      (h0 : (∫ x, bubble z s x ^ (criticalPower n - 1) * translation z s i x * f x) = 0) :
      (∑ j, ∫ x, partialDeriv (translation z s i) x j * F x j) = 0 := by
    rw [← gradient_inner ht.2.1 hf, eigen_inner hn hs ht hf, weighted_inner hn hs z ht.2.1 hf,
      h0, mul_zero]
  obtain ⟨h1, h2, h3⟩ := translation_orthogonal hn hs z i
  exact ⟨he (bubble_weak hn hs z) h1, he (scale_weak hn hs z) h2,
    fun l hl => he (translation_weak hn hs z l) (h3 _ hl)⟩

lemma eigen_distinct (hn : 3 ≤ n) {a b : ℕ} (hab : a ≠ b) :
    modeEigenvalue n a ≠ modeEigenvalue n b := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : (n : ℝ) * (n - 2) / 4 ≠ 0 := by nlinarith
  have ha : (a : ℝ) ≠ b := by exact_mod_cast hab
  have hb : 0 < (a : ℝ) + b + n - 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  intro he
  unfold modeEigenvalue at he
  have hc := (div_left_inj' hh).mp he
  exact (mul_ne_zero (sub_ne_zero.mpr ha) hb.ne') (by linarith)

lemma highModes_of_expansion (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)
    (hu : HasWeakGradient u g)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (d : Fin m → ℕ) (F : Fin m → Space n → ℝ)
      (hf : ∀ i, Eigenfunction z s (modeEigenvalue n (d i)) (F i)),
      Function.Injective d ∧ (∀ i, 2 ≤ d i) ∧
      ‖(weighted_mem hn hs z hu.1).toLp _ -
        ∑ i, (weighted_mem hn hs z (hf i).2.1.1).toLp _‖ ^ 2 ≤ ε) :
    HighModes n (gradVector hu.2.1) ((weighted_mem hn hs z hu.1).toLp _) := by
  intro ε hε
  obtain ⟨m, d, F, hf, hinj, h2, herr⟩ := hd ε hε
  let G := fun i => gradVector (hf i).2.1.2.1
  let W := fun i => (weighted_mem hn hs z (hf i).2.1.1).toLp _
  have hij (i j) : ⟪G i, G j⟫_ℝ = modeEigenvalue n (d i) * ⟪W i, W j⟫_ℝ :=
    eigen_inner hn hs (hf i) (hf j).2.1
  have hw (i j) (hne : i ≠ j) : ⟪W i, W j⟫_ℝ = 0 := by
    have hji := hij j i
    rw [real_inner_comm, real_inner_comm (W i)] at hji
    exact (mul_eq_zero.mp (show (modeEigenvalue n (d i) - modeEigenvalue n (d j)) *
      ⟪W i, W j⟫_ℝ = 0 by rw [sub_mul, ← hij, ← hji, sub_self])).resolve_left
        (sub_ne_zero.mpr (eigen_distinct hn (hinj.ne hne)))
  refine ⟨m, G, W, d, h2, fun i j hne => ?_, hw, fun i => ?_, fun i => ?_, herr⟩
  · rw [hij, hw i j hne, mul_zero]
  · simpa only [real_inner_self_eq_norm_sq] using hij i i
  · rw [real_inner_comm, real_inner_comm (W i)]
    exact eigen_inner hn hs (hf i) hu


lemma core_second (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) (i : Fin n) :
    coordD i (coordD i (core z s)) x =
      -(n : ℝ) * s ^ 2 * bubble z s x / denom z s x ^ 2 +
      n * ((n : ℝ) + 2) * s ^ 4 * bubble z s x / denom z s x ^ 3 * (x i - z i) ^ 2 := by
  have hd := denom_pos z s x
  have h := ((along_axis ((grad_smooth hs z i).differentiable (by simp) x) i).const_mul
    (coreFactor n)).fun_div (denom_deriv x z s i) (by rw [line_zero]; exact hd.ne')
  rw [line_zero, bubble_second hs] at h
  have he : coordD i (core z s) = fun y => coreFactor n * bubbleGradient z s y i / denom z s y :=
    funext fun y => core_gradient hn hs z y i
  refine (along_axis ((coord_smooth (core_smooth hs z) i).differentiable (by simp) x) i).unique ?_
  rw [he]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < (n : ℝ) - 2 := by linarith
  convert! h using 1
  unfold coreFactor bubbleGradient
  unfold denom at *
  field_simp
  ring

lemma scale_partial (hs : 0 < s) (z : Space n) :
    partialDeriv (scaleMode z s) = scaleGrad z s := by
  rw [scaleMode_core, scaleGrad, ← bubble_partial hs]
  ext x i
  have hc := (core_smooth hs z).differentiable (by simp) x
  have hb := (bubble_smooth hs z).differentiable (by simp) x
  unfold partialDeriv
  rw [fderiv_const_smul ((hc.const_smul (2 : ℝ)).sub hb), fderiv_sub (hc.const_smul (2 : ℝ)) hb,
    fderiv_const_smul hc]
  rfl

lemma scale_eigen (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    Eigenfunction z s (criticalPower n) (scaleMode z s) := by
  have hc := core_smooth hs z
  have hb := bubble_smooth hs z
  have h : ContDiff ℝ ∞ (scaleMode z s) := by
    rw [scaleMode_core]
    exact (hc.const_smul (2 : ℝ) |>.sub hb).const_smul (halfDim n)
  refine ⟨h, by rw [scale_partial hs]; exact scale_weak hn hs z, fun x => ?_⟩
  have he (i : Fin n) : coordD i (coordD i (scaleMode z s)) x =
      halfDim n * (2 * coordD i (coordD i (core z s)) x -
      partialDeriv (fun y => bubbleGradient z s y i) x i) := by
    have hi : coordD i (scaleMode z s) = fun y => halfDim n *
        (2 * coordD i (core z s) y - bubbleGradient z s y i) := by
      ext y
      rw [coordD, scale_partial hs]
      rfl
    have hd := (along_axis ((coord_smooth hc i).differentiable (by simp) x) i).const_mul 2
    refine (along_axis ((coord_smooth h i).differentiable (by simp) x) i).unique ?_
    rw [hi]
    exact (hd.sub (along_axis ((grad_smooth hs z i).differentiable (by simp) x) i)).const_mul _
  rw [lap]
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, bubble_laplacian hn hs]
  simp only [core_second hn hs, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Real.rpow_sub_one (bubble_pos hn hs z x).ne', bubble_power hn hs, scaleMode]
  have hd := denom_pos z s x
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < (n : ℝ) - 2 := by linarith
  have ht := bubble_pos hn hs z x
  unfold criticalPower denom squaredDistance at *
  field_simp
  ring


end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

open scoped InnerProductSpace

variable {m : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma almost_orthogonal_sum (a : Fin m → E) (b : Fin m → ℝ)
    (hd : ∀ i, ‖a i‖ ^ 2 ≤ b i) (R : Fin m → Fin m → ℝ)
    (hc : ∀ i j, i ≠ j → ⟪a i, a j⟫_ℝ ≤ R i j) :
    ‖∑ i, a i‖ ^ 2 ≤ ∑ i, b i + ∑ i, ∑ j, if i = j then 0 else R i j := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_sum, ← show (∑ j : Fin m, if i = j then b i else 0) = b i by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · simpa [h, real_inner_self_eq_norm_sq] using hd j
  · simpa [h] using hc i j h

lemma aggregate_modes (x : E) (y w : Fin m → F) (a : Fin m → E) {L : ℝ}
    (hd : ∀ i, ‖a i‖ ^ 2 ≤ L * ‖w i‖ ^ 2)
    (hp : ∀ i, ⟪x, a i⟫_ℝ = L * ⟪y i, w i⟫_ℝ)
    (R : Fin m → Fin m → ℝ) (hc : ∀ i j, i ≠ j → ⟪a i, a j⟫_ℝ ≤ R i j) :
    L * ∑ i, ‖y i‖ ^ 2 ≤ ‖x‖ ^ 2 + (∑ i, ∑ j, if i = j then 0 else R i j) +
      L * ∑ i, ‖y i - w i‖ ^ 2 := by
  have h1 := almost_orthogonal_sum a _ hd R hc
  have h2 := sq_nonneg ‖x - ∑ i, a i‖
  rw [norm_sub_sq_real, inner_sum] at h2
  simp_rw [hp] at h2
  simp only [norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    at h1 h2 ⊢
  linarith

lemma multi_gap (hn : 3 ≤ n) (x : E) (y : Fin m → F) (z : Fin m → Space n) (s : Fin m → ℝ)
    {K : ℝ} (hq : K * totalPair z s ≤ 1 / (n : ℝ))
    (hm : ∃ (a : Fin m → E) (w : Fin m → F),
      (∀ i, ‖a i‖ ^ 2 ≤ (((n : ℝ) + 4) / n * criticalPower n) * ‖w i‖ ^ 2) ∧
      (∀ i, ⟪x, a i⟫_ℝ = (((n : ℝ) + 4) / n * criticalPower n) * ⟪y i, w i⟫_ℝ) ∧
      (∀ i j, i ≠ j → ⟪a i, a j⟫_ℝ ≤ K * ‖x‖ ^ 2 * overlap (z i) (s i) (z j) (s j)) ∧
      (((n : ℝ) + 4) / n * criticalPower n) * (∑ i, ‖y i - w i‖ ^ 2) ≤ ‖x‖ ^ 2 / n) :
    2 / ((n : ℝ) + 4) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - criticalPower n * ∑ i, ‖y i‖ ^ 2 := by
  obtain ⟨a, w, hd, hp, hc, ht⟩ := hm
  have ha := aggregate_modes x y w a hd hp _ hc
  have he : (∑ i, ∑ j, if i = j then 0 else K * ‖x‖ ^ 2 * overlap (z i) (s i) (z j) (s j)) =
      K * ‖x‖ ^ 2 * totalPair z s := by
    simp only [totalPair, Finset.mul_sum, mul_ite, mul_zero]
  rw [he] at ha
  have hb := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖x‖)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  field_simp at ha ht hb ⊢
  linarith

lemma totalPair_small (hn : 3 ≤ n) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : Fin m → Space n) (s : Fin m → ℝ),
      (∀ i, 0 < s i) → Interacting δ z s → totalPair z s < ε := by
  obtain ⟨_, C, _, hc, hC⟩ := overlap_comparable hn
  have ht := (((tendsto_rpow_neg_atTop (half_pos hn)).const_mul C).const_mul
    (m : ℝ)).const_mul (m : ℝ)
  simp only [mul_zero] at ht
  obtain ⟨T, hT, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨1 / T, by positivity, fun z s hs hd => ?_⟩
  have he (i j : Fin m) : (if i = j then 0 else overlap (z i) (s i) (z j) (s j)) ≤
      C * T ^ (-halfDim n) := by
    split
    · positivity
    rename_i hij
    have h := sep_of_interacting hs (by positivity) hd hij
    rw [one_div_one_div] at h
    exact (hC _ _ _ _ (hs i) (hs j)).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hT h (neg_nonpos.mpr (half_pos hn).le)) hc.le)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => he i j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  exact hh.trans_lt hb


def gapLevel (n : ℕ) := ((n : ℝ) + 4) / n * criticalPower n

lemma gapLevel_pos (hn : 3 ≤ n) : 0 < gapLevel n := by
  have : 0 < criticalPower n := by linarith [power_gt_one hn]
  unfold gapLevel
  positivity

def LocalProjection (n : ℕ) (z : Space n) (s C : ℝ) (u : Space n → ℝ)
    (g : Space n → Space n) (v a : Space n → ℝ) (m : ℕ) : Prop :=
  HasWeakGradient v (partialDeriv v) ∧ HasWeakGradient a (partialDeriv a) ∧
  ContDiff ℝ ∞ a ∧
  (∀ x, -lap a x = gapLevel n * (bubble z s x ^ (criticalPower n - 1) * v x)) ∧
  (∀ x, |v x| ≤ C * gradientNorm g * bubble z s x) ∧
  (∀ x, |a x| ≤ C * gradientNorm g * bubble z s x) ∧
  gradientNorm (partialDeriv a) ^ 2 ≤ gapLevel n * (∫ x, bubble z s x ^ (criticalPower n - 1) * v x ^ 2) ∧
  gapLevel n * (∫ x, bubble z s x ^ (criticalPower n - 1) * (u x - v x) ^ 2) ≤
    gradientNorm g ^ 2 / (n * (m : ℝ))

lemma projection_pair (hn : 3 ≤ n) {s C : ℝ} (hs : 0 < s) {z : Space n}
    {a : Space n → ℝ} (ha : LocalProjection n z s C u g v a m) (hφ : HasWeakGradient φ h) :
    ⟪gradVector ha.2.1.2.1, gradVector hφ.2.1⟫_ℝ =
      gapLevel n * (∫ x, bubble z s x ^ (criticalPower n - 1) * v x * φ x) := by
  have he := ha.2.2.2.1
  have hm : MemLp (fun x => -lap a x) (dualCrit n) volume := by
    simp_rw [he]
    exact (weighted_source hn hs z ha.1.1).const_smul (gapLevel n)
  rw [gradient_inner ha.2.1 hφ, lap_pair hn ha.2.2.1 ha.2.1 hφ hm, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [he, mul_assoc (gapLevel n)])

lemma projection_cross (hn : 3 ≤ n) {s t C : ℝ} (hs : 0 < s) (ht : 0 < t) {z w : Space n}
    {a b : Space n → ℝ} (ha : LocalProjection n z s C u g v a m)
    (hb : LocalProjection n w t C u g φ b m) :
    ⟪gradVector ha.2.1.2.1, gradVector hb.2.1.2.1⟫_ℝ ≤
      (gapLevel n * C ^ 2) * gradientNorm g ^ 2 * overlap z s w t := by
  rw [projection_pair hn hs ha hb.2.1]
  have hi := interaction_integrable hn hs z (bubble_mem hn ht w)
  have hx : |∫ x, bubble z s x ^ (criticalPower n - 1) * v x * b x| ≤
      (C * gradientNorm g) ^ 2 * overlap z s w t := by
    rw [← Real.norm_eq_abs, overlap, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hi.const_mul _) (Eventually.of_forall fun x => ?_))
    have hz := bubble_pos hn hs z x
    have ht' := ha.2.2.2.2.1 x
    have hb' := hb.2.2.2.2.2.1 x
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hz.le _)]
    have h1 := mul_le_mul ht' hb' (abs_nonneg _) ((abs_nonneg _).trans ht')
    have h2 := mul_le_mul_of_nonneg_left h1
      (Real.rpow_nonneg hz.le (criticalPower n - 1))
    rw [Real.rpow_sub_one hz.ne'] at h2 ⊢
    convert! h2 using 1 <;> field_simp
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx)
    (gapLevel_pos hn).le).trans_eq (by ring)

lemma weighted_distance (hn : 3 ≤ n) {s : ℝ} (hs : 0 < s) (z : Space n)
    (hu : HasWeakGradient u g) (hv : HasWeakGradient v h) :
    ‖(weighted_mem hn hs z hu.1).toLp _ - (weighted_mem hn hs z hv.1).toLp _‖ ^ 2 =
      ∫ x, bubble z s x ^ (criticalPower n - 1) * (u x - v x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((weighted_mem hn hs z hu.1).toLp _)
    ((weighted_mem hn hs z hv.1).toLp _), (weighted_mem hn hs z hu.1).coeFn_toLp,
    (weighted_mem hn hs z hv.1).coeFn_toLp] with x hx ha hb
  simp only [hx, Pi.sub_apply, ha, hb, weighted, Real.inner_apply, ← mul_sub, ← sq, mul_pow,
    Real.sq_sqrt (Real.rpow_nonneg (bubble_pos hn hs z x).le _)]

lemma projected_gap (hn : 3 ≤ n) (hm : 0 < m) (hu : HasWeakGradient u g)
    (z : Fin m → Space n) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    {C : ℝ} (hq : gapLevel n * C ^ 2 * totalPair z s ≤ 1 / (n : ℝ))
    (hp : ∀ i, ∃ v a, LocalProjection n (z i) (s i) C u g v a m) :
    2 / ((n : ℝ) + 4) * gradientNorm g ^ 2 ≤ gradientNorm g ^ 2 -
      criticalPower n * ∑ i, ∫ x, bubble (z i) (s i) x ^ (criticalPower n - 1) * u x ^ 2 := by
  choose v a ha using hp
  let y := fun i => (weighted_mem hn (hs i) (z i) hu.1).toLp _
  let w := fun i => (weighted_mem hn (hs i) (z i) (ha i).1.1).toLp _
  let A := fun i => gradVector (ha i).2.1.2.1
  have he (i) : ‖y i‖ ^ 2 =
      ∫ x, bubble (z i) (s i) x ^ (criticalPower n - 1) * u x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, weighted_inner hn (hs i) _ hu hu]
    simp only [sq, mul_assoc]
  simp_rw [← he, ← gradVector_norm hu.2.1]
  apply multi_gap hn _ y z s hq
  refine ⟨A, w, fun i => ?_, fun i => ?_, fun i j _ => ?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq (x := w i), weighted_inner hn (hs i) _ (ha i).1 (ha i).1]
    unfold A
    rw [gradVector_norm]
    simpa only [sq, mul_assoc, gapLevel] using (ha i).2.2.2.2.2.2.1
  · rw [real_inner_comm, projection_pair hn (hs i) (ha i) hu, real_inner_comm (w i),
      weighted_inner hn (hs i) _ (ha i).1 hu]
    rfl
  · rw [gradVector_norm]
    exact projection_cross hn (hs i) (hs j) (ha i) (ha j)
  · have ht (i) : gapLevel n * ‖y i - w i‖ ^ 2 ≤ gradientNorm g ^ 2 / (n * (m : ℝ)) := by
      rw [weighted_distance hn (hs i) _ hu (ha i).1]
      exact (ha i).2.2.2.2.2.2.2
    rw [gradVector_norm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => ht i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

lemma projected_gap_uniform (hn : 3 ≤ n) (hm : 0 < m) (C : ℝ) (hc : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : Fin m → Space n) (s : Fin m → ℝ),
      (∀ i, 0 < s i) → Interacting δ z s →
      ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
      (∀ i, ∃ v a, LocalProjection n (z i) (s i) C u g v a m) →
      2 / ((n : ℝ) + 4) * gradientNorm g ^ 2 ≤ gradientNorm g ^ 2 -
        criticalPower n * ∑ i, ∫ x, bubble (z i) (s i) x ^ (criticalPower n - 1) * u x ^ 2 := by
  have hL := gapLevel_pos hn
  obtain ⟨δ, hδ, hd⟩ := totalPair_small hn m
    (ε := 1 / (n : ℝ) / (gapLevel n * C ^ 2)) (by positivity)
  refine ⟨δ, hδ, fun z s hs hi _ _ hu hp => projected_gap hn hm hu z s hs ?_ hp⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (hd z s hs hi).le


end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {m : ℕ}

lemma weak_bubble_pair (hn : 3 ≤ n) (hv : HasWeakGradient v h) {s : ℝ} (hs : 0 < s)
    (z : Space n) : (∑ i, ∫ x, bubbleGradient z s x i * h x i) =
    ∫ x, bubble z s x ^ criticalPower n * v x := by
  have he := weak_residual hn (bubble_weak hn hs z) hv
  rw [bubble_residual_zero hn hs, zero_mul, abs_nonpos_iff,
    action_eq hn (bubble_weak hn hs z) hv.1 hv.2.1] at he
  simp_rw [source_bubble hn hs] at he
  linarith

lemma orthogonal_energy (hn : 3 ≤ n) (hv : HasWeakGradient v h)
    (z : Fin m → Space n) (s c : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (ho : ∀ i, (∫ x, bubble (z i) (s i) x ^ criticalPower n * v x) = 0) :
    (∑ j, ∫ x, (h + profileGrad z s c) x j * h x j) = gradientNorm h ^ 2 := by
  have hh (j : Fin n) : Integrable (fun x => h x j ^ 2) volume := (hv.2.1 j).integrable_sq
  have he (j : Fin n) : (∫ x, (h + profileGrad z s c) x j * h x j) =
      (∫ x, h x j ^ 2) + ∑ i, c i * ∫ x, bubbleGradient (z i) (s i) x j * h x j := by
    have hi (i : Fin m) (_ : i ∈ Finset.univ) : Integrable
        (fun x => c i * (bubbleGradient (z i) (s i) x j * h x j)) volume :=
      ((bubble_grad_mem hn (hs i) (z i) j).integrable_mul (hv.2.1 j)).const_mul _
    simp only [profileGrad, Pi.add_apply, add_mul, ← sq, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, integral_add (hh j)
      (integrable_finsetSum _ hi), integral_finsetSum _ hi, integral_const_mul]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_comm,
    gradientNorm, Real.sq_sqrt (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    integral_finsetSum _ (fun i _ => hh i)]
  simp_rw [← Finset.mul_sum, weak_bubble_pair hn hv (hs _) _, ho, mul_zero, Finset.sum_const_zero,
    add_zero]

lemma interaction_pair (hn : 3 ≤ n) (hv : HasWeakGradient v h)
    (z : Fin m → Space n) (s c : Fin m → ℝ) (hs : ∀ i, 0 < s i) (hc : ∀ i, 0 < c i)
    (ho : ∀ i, (∫ x, bubble (z i) (s i) x ^ criticalPower n * v x) = 0) :
    (∫ x, source (profile z s c) x * v x) = ∫ x, interactionError z s c x * v x := by
  have := dual_holder hn
  have h1 : Integrable (fun x => source (profile z s c) x * v x) volume :=
    (source_mem hn (profile_weak hn z s c hs).1).integrable_mul
      (show MemLp v (crit n) volume from hv.1)
  have h2 (i : Fin m) (_ : i ∈ Finset.univ) : Integrable (fun x =>
      c i ^ criticalPower n * (bubble (z i) (s i) x ^ criticalPower n * v x)) volume :=
    (interaction_integrable hn (hs i) _ hv.1).const_mul _
  have he (x) : interactionError z s c x * v x = source (profile z s c) x * v x -
      ∑ i, c i ^ criticalPower n * (bubble (z i) (s i) x ^ criticalPower n * v x) := by
    have hp : 0 ≤ profile z s c x := by
      simp only [profile, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (bubble_pos hn (hs i) _ _).le
    have hh : source (profile z s c) x = profile z s c x ^ criticalPower n := by
      rw [source, abs_of_nonneg hp]
      rcases hp.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, Real.zero_rpow (by linarith [power_gt_one hn] : criticalPower n ≠ 0)]
      rw [Real.rpow_sub_one h0.ne', mul_div_cancel₀ _ h0.ne']
    rw [hh, interactionError, sub_mul, Finset.sum_mul]
    simp only [Real.mul_rpow (hc _).le (bubble_pos hn (hs _) _ _).le, mul_assoc]
  simp_rw [he]
  rw [integral_sub h1 (integrable_finsetSum _ h2), integral_finsetSum _ h2]
  simp only [integral_const_mul, ho, mul_zero, Finset.sum_const_zero, sub_zero]


lemma rho_test (hn : 3 ≤ n) (h5 : n ≤ 5) (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (z : Fin m → Space n) (s c : Fin m → ℝ),
      (∀ i, 0 < s i) → (∀ i, 0 < c i) → (∀ i, c i ≤ 2) →
      ∀ (v : Space n → ℝ) (h : Space n → Space n), HasWeakGradient v h →
      (∀ i, (∫ x, bubble (z i) (s i) x ^ criticalPower n * v x) = 0) →
      ∀ M : ℝ, γ * gradientNorm h ^ 2 ≤ gradientNorm h ^ 2 - M →
      (∫ x, (source (v + profile z s c) x - source (profile z s c) x) * v x) ≤
        M + γ / 2 * gradientNorm h ^ 2 →
      gradientNorm h ≤ A * (residualNorm (v + profile z s c) (h + profileGrad z s c) +
        totalPair z s) := by
  obtain ⟨C, hc, hC⟩ := interaction_bound hn h5 hm
  have hs0 := sobConst_pos n
  refine ⟨(1 + C * sobConst n) / (γ / 2), by positivity,
    fun z s c hs hc0 hc2 v h hv ho M hgap hrem => ?_⟩
  have := dual_holder hn
  have hw := profile_weak hn z s c hs
  have hu := weak_add hn hv hw
  have hv' : MemLp v (crit n) volume := hv.1
  have hi : Integrable (fun x => source (v + profile z s c) x * v x) volume :=
    (source_mem hn hu.1).integrable_mul hv'
  have hj : Integrable (fun x => source (profile z s c) x * v x) volume :=
    (source_mem hn hw.1).integrable_mul hv'
  simp_rw [sub_mul, integral_sub hi hj, interaction_pair hn hv z s c hs hc0 ho] at hrem
  obtain ⟨he, he'⟩ := hC z s c hs hc0 hc2
  have hh := (pairing_le he hv').trans
    (mul_le_mul he' (weak_sobolev hn hv) lpNorm_nonneg
      (mul_nonneg hc.le (totalPair_nonneg hn hs z)))
  have hr := weak_residual hn hu hv
  rw [action_eq hn hu hv.1 hv.2.1, orthogonal_energy hn hv z s c hs ho] at hr
  have hr0 := residual_nonneg hn hu
  have hq := totalPair_nonneg hn hs z
  rcases (grad_nonneg h).eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_right _ hz
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hrem, hgap, (abs_le.mp hh).2, (abs_le.mp hr).1,
    mul_nonneg hq hz.le, mul_nonneg (mul_nonneg (mul_nonneg hc.le hs0.le) hr0) hz.le]

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {m : ℕ}

lemma source_abs (hn : 3 ≤ n) (u : Space n → ℝ) (x : Space n) :
    |source u x| = |u x| ^ criticalPower n := by
  rw [source, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  by_cases hx : u x = 0
  · simp [hx, Real.zero_rpow (by linarith [power_gt_one hn] : criticalPower n ≠ 0)]
  rw [Real.rpow_sub_one (abs_ne_zero.mpr hx), mul_div_cancel₀ _ (abs_ne_zero.mpr hx)]

lemma source_norm (hn : 3 ≤ n) (hu : HasWeakGradient u g) :
    lpNorm (source u) (dualCrit n) volume = lpNorm u (crit n) volume ^ criticalPower n := by
  have hp := power_gt_one hn
  have hq : 0 < criticalPower n := by linarith
  have he : dualCrit n * ENNReal.ofReal (criticalPower n) = crit n := by
    rw [dualCrit, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hq.ne', crit]
  have hh : eLpNorm (source u) (dualCrit n) volume =
      eLpNorm (fun x => ‖u x‖ ^ criticalPower n) (dualCrit n) volume := by
    apply eLpNorm_congr_norm_ae
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, source_abs hn, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [← toReal_eLpNorm (source_mem hn hu.1).1, hh, eLpNorm_norm_rpow u hq, he,
    ← ENNReal.toReal_rpow, toReal_eLpNorm hu.1.1]

lemma source_change_point (hn : 3 ≤ n) (u v φ : Space n → ℝ) (x : Space n)
    (ha : 0 < v x) (hb : 0 ≤ φ x) (hc : φ x ≤ 2 * v x) :
    ‖(source u x - source v x) * φ x‖ ≤ 2 * criticalPower n *
      ((|source u x| + |source v x|) * |u x - v x|) := by
  let p := criticalPower n
  have hp : 1 < p := power_gt_one hn
  have hp' : 0 < p := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb, source_abs hn, source_abs hn, abs_of_pos ha]
  refine (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans ?_
  have he (f : Space n → ℝ) (hf : 0 ≤ f x) : source f x = f x ^ p := by
    rw [← abs_of_nonneg (show 0 ≤ source f x from mul_nonneg hf
      (Real.rpow_nonneg (abs_nonneg _) _)), source_abs hn, abs_of_nonneg hf]
  rcases le_or_gt 0 (u x) with h | h
  · rw [he u h, he v ha.le, abs_of_nonneg h]
    refine (mul_le_mul_of_nonneg_right (power_diff hp ha.le h) (by positivity : 0 ≤ 2 * v x)).trans ?_
    have hm := ha.trans_le (le_max_left (v x) (u x))
    have hh := mul_le_mul_of_nonneg_left (le_max_left (v x) (u x))
      (Real.rpow_nonneg hm.le (p - 1))
    rw [Real.rpow_sub_one hm.ne', div_mul_cancel₀ _ hm.ne'] at hh
    have hj : (max (v x) (u x)) ^ p ≤ u x ^ p + v x ^ p := by
      rcases le_total (v x) (u x) with h' | h'
      · rw [max_eq_right h']; exact le_add_of_nonneg_right (by positivity)
      · rw [max_eq_left h']; exact le_add_of_nonneg_left (by positivity)
    rw [Real.rpow_sub_one hm.ne']
    convert! mul_le_mul_of_nonneg_left (hh.trans hj)
      (show 0 ≤ 2 * p * |u x - v x| by positivity) using 1 <;> unfold p <;> ring
  · have hh : 2 * v x ≤ 2 * p * |u x - v x| := by
      rw [abs_of_neg (by linarith : u x - v x < 0)]
      nlinarith
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : 0 ≤ 2 * v x)).trans ?_
    rw [source_abs hn, source_abs hn, abs_of_pos ha, mul_left_comm (2 * criticalPower n)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)

lemma source_change (hn : 3 ≤ n) (hu : HasWeakGradient u g) (hv : HasWeakGradient v h)
    (φ : Space n → ℝ) (ha : ∀ x, 0 < v x) (hb : ∀ x, 0 ≤ φ x) (hc : ∀ x, φ x ≤ 2 * v x) :
    |∫ x, (source u x - source v x) * φ x| ≤ 2 * criticalPower n *
      ((lpNorm u (crit n) volume ^ criticalPower n + lpNorm v (crit n) volume ^ criticalPower n) *
        lpNorm (u - v) (crit n) volume) := by
  have := dual_holder hn
  have hp : 0 < criticalPower n := by linarith [power_gt_one hn]
  have hr : MemLp (u - v) (crit n) volume := hu.1.sub hv.1
  have hi (a : Space n → ℝ) (b : Space n → Space n) (hw : HasWeakGradient a b) :
      Integrable (fun x => |source a x| * |u x - v x|) volume :=
    (source_mem hn hw.1).norm.integrable_mul hr.norm
  have hj (a : Space n → ℝ) (b : Space n → Space n) (hw : HasWeakGradient a b) :
      (∫ x, |source a x| * |u x - v x|) ≤ lpNorm a (crit n) volume ^ criticalPower n *
        lpNorm (u - v) (crit n) volume := by
    have hh := pairing_le (source_mem hn hw.1).norm hr.norm
    rw [lpNorm_norm (source_mem hn hw.1).1, lpNorm_norm hr.1, source_norm hn hw] at hh
    exact (le_abs_self _).trans hh
  have hm : Integrable (fun x => (|source u x| + |source v x|) * |u x - v x|) volume := by
    simp_rw [add_mul]
    exact (hi u g hu).add (hi v h hv)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) (hm.const_mul (2 * criticalPower n))
    (Eventually.of_forall fun x => source_change_point hn u v φ x (ha x) (hb x) (hc x))).trans ?_)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [add_mul, integral_add (hi u g hu) (hi v h hv)]
  exact add_le_add (hj u g hu) (hj v h hv)


lemma amplitude_diag (hn : 3 ≤ n) (h5 : n ≤ 5) (z : Fin m → Space n) (s c : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) (hc : ∀ i, 1 / 2 ≤ c i) (hc' : ∀ i, c i ≤ 2) (i : Fin m) :
    |c i - 1| / 2 * overlap (0 : Space n) 1 0 1 ≤
      |∑ j, (c j ^ criticalPower n - c j) * overlap (z j) (s j) (z i) (s i)| +
      m * ((2 ^ criticalPower n + 2) * totalPair z s) := by
  let p := criticalPower n
  have hp : 2 ≤ p := power_ge_two hn h5
  have ha (k) : 0 < c k := by linarith [hc k]
  have h0 : |c i - 1| ≤ |c i ^ (p - 1) - 1| := by
    rcases le_total 1 (c i) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have h' := Real.rpow_le_rpow_of_exponent_le h (show (1 : ℝ) ≤ p - 1 by linarith)
      rw [Real.rpow_one] at h'
      exact (sub_le_sub h' le_rfl).trans (le_abs_self _)
    · have h' := Real.rpow_le_rpow_of_exponent_ge (ha i) h (show (1 : ℝ) ≤ p - 1 by linarith)
      rw [Real.rpow_one] at h'
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      exact le_trans (by linarith : -(c i - 1) ≤ -(c i ^ (p - 1) - 1)) (neg_le_abs _)
  have hb : |c i - 1| / 2 ≤ |c i ^ p - c i| := by
    have h := mul_le_mul (hc i) h0 (abs_nonneg _) (ha i).le
    have he : c i * |c i ^ (p - 1) - 1| = |c i * (c i ^ (p - 1) - 1)| := by
      rw [abs_mul, abs_of_pos (ha i)]
    rw [he, mul_sub, Real.rpow_sub_one (ha i).ne',
      mul_div_cancel₀ _ (ha i).ne', mul_one] at h
    linarith
  let F (j : Fin m) := (c j ^ p - c j) * overlap (z j) (s j) (z i) (s i)
  have hh (j : Fin m) : |(if i = j then F i else 0) - F j| ≤
      (2 ^ p + 2) * totalPair z s := by
    by_cases h : i = j
    · rw [if_pos h, h, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (totalPair_nonneg hn hs z)
    unfold F
    rw [if_neg h, zero_sub, abs_neg, abs_mul, abs_of_pos (overlap_pos hn (hs j) (hs i) _ _)]
    apply mul_le_mul _ (le_totalPair hn hs z (Ne.symm h)) (overlap_pos hn (hs j) (hs i) _ _).le
      (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (ha j).le _), abs_of_pos (ha j)]
    exact add_le_add (Real.rpow_le_rpow (ha j).le (hc' j) (by linarith)) (hc' j)
  have ht := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh j))
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have he : |F i| = |c i ^ p - c i| * overlap (0 : Space n) 1 0 1 := by
    unfold F
    rw [abs_mul, overlap_diag hn (hs i), abs_of_pos (overlap_pos hn one_pos one_pos 0 0)]
  refine le_trans (mul_le_mul_of_nonneg_right hb (overlap_pos hn one_pos one_pos 0 0).le) ?_
  rw [← he]
  change |F i| ≤ |∑ j, F j| + _
  linarith [abs_sub_abs_le_abs_sub (F i) (∑ j, F j)]


lemma amplitude_identity (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (z : Fin m → Space n) (s c : Fin m → ℝ) (hs : ∀ i, 0 < s i) (hc : ∀ i, 0 < c i)
    (hi : MemLp (interactionError z s c) (dualCrit n) volume)
    (i : Fin m) (ho : (∫ x, bubble (z i) (s i) x ^ criticalPower n *
      (u - profile z s c) x) = 0) :
    (∑ j, (c j ^ criticalPower n - c j) * overlap (z j) (s j) (z i) (s i)) =
      action u g (bubble (z i) (s i)) (bubbleGradient (z i) (s i)) -
      (∫ x, (source u x - source (profile z s c) x) * bubble (z i) (s i) x) -
      (∫ x, interactionError z s c x * bubble (z i) (s i) x) := by
  have := dual_holder hn
  let b := bubble (z i) (s i)
  let d := bubbleGradient (z i) (s i)
  have hv := profile_weak hn z s c hs
  have hb := bubble_mem hn (hs i) (z i)
  have h1 : Integrable (fun x => source u x * b x) volume := (source_mem hn hu.1).integrable_mul hb
  have h2 : Integrable (fun x => source (profile z s c) x * b x) volume :=
    (source_mem hn hv.1).integrable_mul hb
  have h3 (j : Fin m) (_ : j ∈ Finset.univ) :
      Integrable (fun x => c j ^ criticalPower n *
        (bubble (z j) (s j) x ^ criticalPower n * b x)) volume :=
    (interaction_integrable hn (hs j) _ hb).const_mul _
  have h4 : Integrable (fun x => interactionError z s c x * b x) volume := hi.integrable_mul hb
  have he : (∫ x, source (profile z s c) x * b x) =
      (∫ x, interactionError z s c x * b x) +
        ∑ j, c j ^ criticalPower n * overlap (z j) (s j) (z i) (s i) := by
    have ht (x) : source (profile z s c) x * b x =
        interactionError z s c x * b x + ∑ j, c j ^ criticalPower n *
          (bubble (z j) (s j) x ^ criticalPower n * b x) := by
      have h : 0 < profile z s c x := by
        simp only [profile, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_pos (fun j _ => mul_pos (hc j) (bubble_pos hn (hs j) _ _))
          ⟨i, Finset.mem_univ i⟩
      simp only [source, abs_of_pos h, Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne',
        interactionError, Real.mul_rpow (hc _).le (bubble_pos hn (hs _) _ _).le,
        sub_mul, Finset.sum_mul, mul_assoc, sub_add_cancel]
    simp_rw [ht]
    rw [integral_add h4 (integrable_finsetSum _ h3), integral_finsetSum _ h3]
    simp only [integral_const_mul, overlap, b]
  have hg : (∑ j, ∫ x, g x j * d x j) =
      ∑ j, c j * overlap (z j) (s j) (z i) (s i) := by
    have ht := (weak_bubble_pair hn (weak_sub hn hu hv) (hs i) (z i)).trans ho
    have hj (j : Fin n) : (∫ x, d x j * (g - profileGrad z s c) x j) =
        (∫ x, g x j * d x j) - ∫ x, profileGrad z s c x j * d x j := by
      have h1' : Integrable (fun x => g x j * d x j) volume :=
        (hu.2.1 j).integrable_mul (bubble_grad_mem hn (hs i) (z i) j)
      have h2' : Integrable (fun x => profileGrad z s c x j * d x j) volume :=
        (hv.2.1 j).integrable_mul (bubble_grad_mem hn (hs i) (z i) j)
      simp only [Pi.sub_apply, mul_comm (d _ _), sub_mul, integral_sub h1' h2']
    change (∑ j, ∫ x, d x j * (g - profileGrad z s c) x j) = 0 at ht
    simp_rw [hj] at ht
    rw [Finset.sum_sub_distrib, sub_eq_zero] at ht
    exact ht.trans (gradient_sum_pair hn z s c hs i)
  change _ = action u g b d - (∫ x, (source u x - source (profile z s c) x) * b x) -
    (∫ x, interactionError z s c x * b x)
  rw [action_eq (v := b) (h := d) hn hu hb (bubble_grad_mem hn (hs i) (z i))]
  simp only [sub_mul, integral_sub h1 h2, hg, he, Finset.sum_sub_distrib]
  ring


def massRoot (n : ℕ) := Real.sqrt (overlap (0 : Space n) 1 0 1)

def profileBound (n m : ℕ) := sobConst n * (1 + m * (2 * massRoot n))

lemma profile_bound (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (z : Fin m → Space n) (s c : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (hc : ∀ i, 0 < c i) (hc' : ∀ i, c i ≤ 2)
    (hr : gradientNorm (g - profileGrad z s c) ≤ 1) :
    lpNorm u (crit n) volume ≤ profileBound n m ∧
    lpNorm (profile z s c) (crit n) volume ≤ profileBound n m := by
  have hv := profile_weak hn z s c hs
  have he : gradientNorm (profileGrad z s c) ≤ m * (2 * massRoot n) := by
    refine (grad_sum_bound (fun i => c i • bubbleGradient (z i) (s i))
      (fun i j => (bubble_grad_mem hn (hs i) _ j).const_smul (c i)) _).trans ?_
    have hh (i) : gradientNorm (c i • bubbleGradient (z i) (s i)) ≤ 2 * massRoot n := by
      rw [grad_smul, abs_of_pos (hc i), bubble_grad_norm hn (hs i)]
      exact mul_le_mul_of_nonneg_right (hc' i) (Real.sqrt_nonneg _)
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  exact ⟨(weak_sobolev hn hu).trans (mul_le_mul_of_nonneg_left
    ((grad_dist hu.2.1 hv.2.1).trans (by linarith)) (sobConst_pos n).le),
    (weak_sobolev hn hv).trans (mul_le_mul_of_nonneg_left (by linarith) (sobConst_pos n).le)⟩

lemma amplitude_test (hn : 3 ≤ n) (h5 : n ≤ 5) (hm : 0 < m) :
    ∃ A : ℝ, 0 < A ∧ ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
    ∀ (z : Fin m → Space n) (s c : Fin m → ℝ),
      (∀ i, 0 < s i) → (∀ i, 1 / 2 ≤ c i) → (∀ i, c i ≤ 2) →
      gradientNorm (g - profileGrad z s c) ≤ 1 →
      ∀ i, (∫ x, bubble (z i) (s i) x ^ criticalPower n * (u - profile z s c) x) = 0 →
        |c i - 1| ≤ A * (residualNorm u g + totalPair z s + gradientNorm (g - profileGrad z s c)) := by
  obtain ⟨B, hb, hB⟩ := interaction_bound hn h5 hm
  have hM := overlap_pos hn one_pos one_pos (0 : Space n) 0
  have hL : 0 < massRoot n := Real.sqrt_pos.mpr hM
  have hS := sobConst_pos n
  have hP : 0 < profileBound n m := by unfold profileBound; positivity
  have hp : 0 < criticalPower n := by linarith [power_gt_one hn]
  let D := 2 * criticalPower n * (2 * profileBound n m ^ criticalPower n) * sobConst n
  let J := B * (sobConst n * massRoot n) + m * (2 ^ criticalPower n + 2)
  have hd : 0 < D := by unfold D; positivity
  have hj : 0 < J := by unfold J; positivity
  refine ⟨(massRoot n + D + J) / (overlap (0 : Space n) 1 0 1 / 2), by positivity,
    fun u g hu z s c hs hc hc' hr i ho => ?_⟩
  have hc0 (j) : 0 < c j := by linarith [hc j]
  have hv := profile_weak hn z s c hs
  obtain ⟨h1, h2⟩ := profile_bound hn hu z s c hs hc0 hc' hr
  have hi (x) : bubble (z i) (s i) x ≤ 2 * profile z s c x := by
    have ht : c i * bubble (z i) (s i) x ≤ profile z s c x := by
      simp only [profile, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.single_le_sum (f := fun j => c j * bubble (z j) (s j) x)
        (fun j _ => mul_nonneg (hc0 j).le (bubble_pos hn (hs j) _ _).le) (Finset.mem_univ i)
    linarith [mul_le_mul_of_nonneg_right (hc i) (bubble_pos hn (hs i) (z i) x).le]
  have hw := weak_sobolev hn (weak_sub hn hu hv)
  have hh := source_change hn hu hv (bubble (z i) (s i))
    (fun x => by linarith [hi x, bubble_pos hn (hs i) (z i) x])
    (fun x => (bubble_pos hn (hs i) _ x).le) hi
  have hdiff := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (add_le_add (Real.rpow_le_rpow lpNorm_nonneg h1 hp.le)
      (Real.rpow_le_rpow lpNorm_nonneg h2 hp.le)) hw lpNorm_nonneg (by positivity)) (by positivity))
  obtain ⟨he, he'⟩ := hB z s c hs hc0 hc'
  have := dual_holder hn
  have hR := residual_on_bubble hn hu (hs i) (z i)
  have hq := totalPair_nonneg hn hs z
  have hbu := weak_sobolev hn (bubble_weak hn (hs i) (z i))
  rw [bubble_grad_norm hn (hs i)] at hbu
  have hpair := (pairing_le he (bubble_mem hn (hs i) (z i))).trans
    (mul_le_mul he' hbu lpNorm_nonneg (mul_nonneg hb.le hq))
  have ht := amplitude_diag hn h5 z s c hs hc hc' i
  rw [amplitude_identity hn hu z s c hs hc0 he i ho] at ht
  have hsum := ht.trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hR hdiff)) hpair)) le_rfl)
  have heq : |c i - 1| * (overlap (0 : Space n) 1 0 1 / 2) ≤
      massRoot n * residualNorm u g + D * gradientNorm (g - profileGrad z s c) +
        J * totalPair z s := by
    unfold D J massRoot
    linarith only [hsum]
  have h0 := residual_nonneg hn hu
  have h3 := grad_nonneg (g - profileGrad z s c)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine heq.trans ?_
  linarith only [mul_nonneg hL.le (add_nonneg hq h3), mul_nonneg hd.le (add_nonneg h0 hq),
    mul_nonneg hj.le (add_nonneg h0 h3)]

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

variable {m : ℕ}

def linearMass (z : Fin m → Space n) (s : Fin m → ℝ) (v : Space n → ℝ) :=
  criticalPower n * ∑ i, ∫ x, bubble (z i) (s i) x ^ (criticalPower n - 1) * v x ^ 2

def ProjectionData (C : ℝ) (z : Fin m → Space n) (s c : Fin m → ℝ)
    (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  let v := u - profile z s c
  let h := g - profileGrad z s c
  (∀ i, 1 / 2 ≤ c i) ∧ (∀ i, c i ≤ 2) ∧ gradientNorm h ≤ 1 ∧
  (∀ i, (∫ x, bubble (z i) (s i) x ^ criticalPower n * v x) = 0) ∧
  (∀ i, ∃ w a, LocalProjection n (z i) (s i) C v h w a m) ∧
  (∫ x, (source u x - source (profile z s c) x) * v x) ≤
    linearMass z s v + (2 / ((n : ℝ) + 4)) / 2 * gradientNorm h ^ 2

lemma gradient_from_tests (hn : 3 ≤ n) (h5 : n ≤ 5) (hm : 0 < m) {C : ℝ} (hc : 0 < C) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
      ∀ (z : Fin m → Space n) (s c : Fin m → ℝ),
        (∀ i, 0 < s i) → Interacting δ z s → ProjectionData C z s c u g →
        gradientError g z s ≤ A * (residualNorm u g + totalPair z s) := by
  obtain ⟨δ, hδ, hd⟩ := projected_gap_uniform hn hm C hc
  obtain ⟨K, hk, hK⟩ := rho_test hn h5 hm (γ := 2 / ((n : ℝ) + 4)) (by positivity)
  obtain ⟨B, hb, hB⟩ := amplitude_test hn h5 hm
  have hM : 0 < massRoot n := Real.sqrt_pos.mpr (overlap_pos hn one_pos one_pos _ _)
  refine ⟨K + m * B * (1 + K) * massRoot n, δ, by positivity, hδ, ?_⟩
  intro u g hu z s c hs hi hp
  obtain ⟨ha, ha', hr, ho, hv, hf⟩ := hp
  have ha0 (i) : 0 < c i := by linarith [ha i]
  have hw := weak_sub hn hu (profile_weak hn z s c hs)
  have hg := hd z s hs hi _ _ hw hv
  have he := hK z s c hs ha0 ha' _ _ hw ho (linearMass z s (u - profile z s c)) hg
  rw [sub_add_cancel, sub_add_cancel] at he
  specialize he hf
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hB u g hu z s c hs ha ha' hr i (ho i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hb.le) (Nat.cast_nonneg m))
  have hbound := (remove_coefficients hn hu z s c hs).trans (add_le_add he
    (mul_le_mul_of_nonneg_right hsum' hM.le))
  exact hbound.trans_eq (by unfold massRoot; ring)


def scaleDefect (z : Fin m → Space n) (s : Fin m → ℝ) (u : Space n → ℝ) (i : Fin m)
    (x : Space n) :=
  source u x - (∑ j, bubble (z j) (s j) x ^ criticalPower n) -
    criticalPower n * (bubble (z i) (s i) x ^ (criticalPower n - 1) *
      (u x - bubble (z i) (s i) x))

lemma scale_linear_pair (hn : 3 ≤ n) {s : ℝ} (hs : 0 < s) (z : Space n)
    (hu : HasWeakGradient u g) :
    (∫ x, criticalPower n * (bubble z s x ^ (criticalPower n - 1) *
      (u x - bubble z s x)) * scaleMode z s x) =
      ∑ j, ∫ x, g x j * scaleGrad z s x j := by
  have ht := scale_eigen hn hs z
  have hh := eigen_inner hn hs ht hu
  rw [real_inner_comm, gradient_inner hu ht.2.1, weighted_inner hn hs z ht.2.1 hu,
    scale_partial hs, ← integral_const_mul] at hh
  have hi : Integrable (fun x => criticalPower n *
      (bubble z s x ^ (criticalPower n - 1) * scaleMode z s x * u x)) volume := by
    have := dual_holder hn
    exact ((weighted_source hn hs z ht.2.1.1).integrable_mul
      (show MemLp u (crit n) volume from hu.1)).const_mul _
  have he (x) : criticalPower n * (bubble z s x ^ (criticalPower n - 1) *
      (u x - bubble z s x)) * scaleMode z s x =
      criticalPower n * (bubble z s x ^ (criticalPower n - 1) * scaleMode z s x * u x) -
        criticalPower n * (bubble z s x ^ criticalPower n * scaleMode z s x) := by
    have hp := bubble_pos hn hs z x
    rw [Real.rpow_sub_one hp.ne']
    field_simp
  simp_rw [he]
  rw [integral_sub hi ((scale_integrable hn hs hs z z).const_mul _), ← hh,
    integral_const_mul, scale_self hn hs, mul_zero, sub_zero]

lemma scale_defect_identity (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (z : Fin m → Space n) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (i : Fin m) :
    (∫ x, scaleDefect z s u i x * scaleMode (z i) (s i) x) =
      action u g (scaleMode (z i) (s i)) (scaleGrad (z i) (s i)) - scaleSum z s i := by
  have := dual_holder hn
  have ht := scale_weak hn (hs i) (z i)
  have hm : MemLp (scaleMode (z i) (s i)) (crit n) volume := ht.1
  have hi : Integrable (fun x => source u x * scaleMode (z i) (s i) x) volume :=
    (source_mem hn hu.1).integrable_mul hm
  have hj (j : Fin m) (_ : j ∈ Finset.univ) :=
    scale_integrable hn (hs i) (hs j) (z i) (z j)
  have hk : Integrable (fun x => criticalPower n *
      (bubble (z i) (s i) x ^ (criticalPower n - 1) * (u x - bubble (z i) (s i) x)) *
      scaleMode (z i) (s i) x) volume :=
    ((weighted_source hn (hs i) (z i) (hu.1.sub (bubble_mem hn (hs i) (z i)))).const_smul
      (criticalPower n)).integrable_mul hm
  have he : scaleSum z s i = ∑ j, scalePair (z i) (s i) (z j) (s j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · subst j
      exact (scale_self hn (hs i) (z i)).symm
    · rfl
  have hl : Integrable (fun x => source u x * scaleMode (z i) (s i) x -
      ∑ j, bubble (z j) (s j) x ^ criticalPower n * scaleMode (z i) (s i) x) volume :=
    hi.sub (integrable_finsetSum _ hj)
  simp only [scaleDefect, sub_mul, Finset.sum_mul]
  rw [integral_sub hl hk, integral_sub hi (integrable_finsetSum _ hj), integral_finsetSum _ hj,
    scale_linear_pair hn (hs i) _ hu, action_eq hn hu ht.1 ht.2.1, he]
  unfold scalePair
  ring

lemma scale_test (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (z : Fin m → Space n) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (i : Fin m) :
    |scaleSum z s i| ≤ scaleCostNorm n * residualNorm u g +
      |∫ x, scaleDefect z s u i x * scaleMode (z i) (s i) x| := by
  rw [scale_defect_identity hn hu z s hs, mul_comm (scaleCostNorm n)]
  linarith [residual_on_scale hn hu (hs i) (z i), abs_sub_abs_le_abs_sub (scaleSum z s i)
    (action u g (scaleMode (z i) (s i)) (scaleGrad (z i) (s i))),
    abs_sub_comm (scaleSum z s i) (action u g (scaleMode (z i) (s i)) (scaleGrad (z i) (s i)))]

def ProjectedEstimates (n m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ' η : ℝ, 0 < δ' → 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
    ∀ (z : Fin m → Space n) (s : Fin m → ℝ), (∀ i, 0 < s i) →
      Interacting δ z s → gradientError g z s ≤ δ →
      ∃ (w : Fin m → Space n) (t c : Fin m → ℝ), (∀ i, 0 < t i) ∧
        Interacting δ' w t ∧ Interacting (1 / 128) w t ∧ ProjectionData C w t c u g ∧
        ∀ i, |∫ x, scaleDefect w t u i x * scaleMode (w i) (t i) x| ≤
          η * (gradientError g w t + totalPair w t)

lemma tested_of_projections (hn : 3 ≤ n) (h5 : n ≤ 5) (hm : 0 < m) (h : ProjectedEstimates n m) :
    TestedEstimates n m := by
  obtain ⟨C, hc, hC⟩ := h
  obtain ⟨A, δ', ha, hd, hA⟩ := gradient_from_tests hn h5 hm hc
  refine ⟨A, ha, fun η hη => ?_⟩
  obtain ⟨δ, hδ, hB⟩ := hC δ' η hd hη
  refine ⟨δ, scaleCostNorm n, hδ, scaleCostNorm_pos hn, fun u g hu z s hs hi he => ?_⟩
  obtain ⟨w, t, c, ht, hi', hw, hp, hh⟩ := hB u g hu z s hs hi he
  exact ⟨w, t, ht, hw, hA u g hu w t c ht hi' hp, fun i =>
    (scale_test hn hu w t ht i).trans (add_le_add le_rfl (hh i))⟩


end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n : ℕ} {u v φ : Space n → ℝ} {g h : Space n → Space n}

lemma mixed_split {p a b r : ℝ} (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    a ^ (p - 1) * b ^ 2 ≤ r ^ (p - 2) * (b ^ p * a) +
      (r ^ ((p - 1) / p))⁻¹ * (a ^ (p - 1) * b) ^ ((p + 1) / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases le_total (a / b) r with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have he : (a / b) ^ (p - 2) * (b ^ p * a) = a ^ (p - 1) * b ^ 2 := by
      rw [Real.div_rpow ha.le hb.le, Real.rpow_sub ha, Real.rpow_sub hb,
        Real.rpow_two, Real.rpow_two, Real.rpow_sub_one ha.ne']
      field_simp
    exact he.ge.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) h (by linarith)) (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le h (by positivity :
    0 ≤ (p - 1) / p)) (by positivity : 0 ≤ a ^ (p - 1) * b ^ 2)).trans_eq ?_
  rw [Real.div_rpow ha.le hb.le, Real.mul_rpow (by positivity) hb.le,
    ← Real.rpow_mul ha.le, show (p - 1) * ((p + 1) / p) = p - 1 + (p - 1) / p by field_simp,
    show (p + 1) / p = 2 - (p - 1) / p by field_simp; ring,
    Real.rpow_add ha, Real.rpow_sub hb, Real.rpow_two]
  ring

lemma mix_integral_bound (hn : 3 ≤ n) (h5 : n ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z w : Space n) (s t : ℝ), 0 < s → 0 < t →
      (∫ x, ‖mix z s w t x‖ ^ (dualCrit n).toReal) ≤
        C * overlap z s w t ^ (dualCrit n).toReal := by
  obtain ⟨K, hk, hK⟩ := mix_le_overlap hn h5
  have h0 := (zero_lt_one.trans_le (subcritical_dual hn h5).2.1).ne'
  have ht : dualCrit n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_pos h0 ht
  refine ⟨K ^ (dualCrit n).toReal, by positivity, fun z w s t hs ht' => ?_⟩
  have hm := (mix_norm hn h5 hs ht' z w).1
  have hh := Real.rpow_le_rpow lpNorm_nonneg (hK z w s t hs ht') hr.le
  rwa [lpNorm_eq_integral_norm_rpow_toReal h0 ht hm.1,
    Real.rpow_inv_rpow (integral_nonneg fun _ => by positivity) hr.ne',
    Real.mul_rpow hk.le (overlap_pos hn hs ht' z w).le] at hh

lemma mixed_moment_small (hn : 3 ≤ n) (h5 : n ≤ 5) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z w : Space n) (s t : ℝ), 0 < s → 0 < t → overlap z s w t ≤ δ →
      (∫ x, bubble z s x ^ (criticalPower n - 1) * bubble w t x ^ 2) ≤
        ε * overlap z s w t := by
  obtain ⟨C, hc, hC⟩ := mix_integral_bound hn h5
  let p := criticalPower n
  let q := (dualCrit n).toReal
  have hp : 2 < p := by linarith [(subcritical_dual hn h5).1]
  have hq : q = (p + 1) / p := ENNReal.toReal_ofReal
    (div_nonneg (by linarith) (by linarith : 0 ≤ p))
  have hq1 : 1 < q := by rw [hq, lt_div_iff₀ (by linarith)]; linarith
  let r := (ε / 2) ^ (p - 2)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let K := (r ^ ((p - 1) / p))⁻¹
  have hk : 0 < K := by unfold K; positivity
  let δ := (ε / 2 / (K * C)) ^ (q - 1)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, fun z w s t hs ht ho => ?_⟩
  have hm := (mix_norm hn h5 hs ht z w).1
  have hi := hm.integrable_norm_rpow (zero_lt_one.trans_le (subcritical_dual hn h5).2.1).ne'
    ENNReal.ofReal_ne_top
  have hj := interaction_integrable hn ht w (bubble_mem hn hs z)
  have h1 : r ^ (p - 2) = ε / 2 := Real.rpow_inv_rpow (by positivity) (by linarith)
  have hb (x) : bubble z s x ^ (p - 1) * bubble w t x ^ 2 ≤
      ε / 2 * (bubble w t x ^ p * bubble z s x) + K * ‖mix z s w t x‖ ^ q := by
    have ha := bubble_pos hn hs z x
    have hb := bubble_pos hn ht w x
    rw [mix, Real.norm_of_nonneg (by positivity), hq, ← h1]
    exact mixed_split hp ha hb hr
  have h2 := integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (Real.rpow_nonneg (bubble_pos hn hs z x).le (p - 1))
      (sq_nonneg (bubble w t x))) ((hj.const_mul (ε / 2)).add (hi.const_mul K))
        (Eventually.of_forall hb)
  simp only [Pi.add_apply] at h2
  rw [integral_add (hj.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul] at h2
  change _ ≤ ε / 2 * overlap w t z s + K * _ at h2
  rw [overlap_symm hn ht hs] at h2
  have hpos := overlap_pos hn hs ht z w
  have he := Real.rpow_le_rpow hpos.le ho (show 0 ≤ q - 1 by linarith)
  rw [Real.rpow_sub_one hpos.ne', show δ ^ (q - 1) = ε / 2 / (K * C) from
    Real.rpow_inv_rpow (by positivity) (by linarith)] at he
  have hh := (div_le_div_iff₀ hpos (mul_pos hk hc)).mp he
  refine h2.trans ?_
  change ε / 2 * overlap z s w t + K * (∫ x, ‖mix z s w t x‖ ^ q) ≤ _
  have hh' := mul_le_mul_of_nonneg_left (hC z w s t hs ht) hk.le
  unfold q at *
  linarith only [hh, hh']

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

def moment (p : ℝ) (a : Fin m → ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else a i ^ (p - 1) * a j ^ 2

def peaks (z : Fin m → Space n) (s : Fin m → ℝ) (x : Space n) (i : Fin m) :=
  bubble (z i) (s i) x

lemma moment_small (hn : 3 ≤ n) (h5 : n ≤ 5) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : Fin m → Space n) (s : Fin m → ℝ),
      (∀ i, 0 < s i) → totalPair z s ≤ δ →
      Integrable (fun x => moment (criticalPower n) (peaks z s x)) volume ∧
      (∫ x, moment (criticalPower n) (peaks z s x)) ≤ ε * totalPair z s := by
  obtain ⟨δ, hd, hb⟩ := mixed_moment_small hn h5 hε
  refine ⟨δ, hd, fun z s hs hq => ?_⟩
  have := dual_holder hn
  let f (i j : Fin m) (x : Space n) := if i = j then (0 : ℝ) else
    peaks z s x i ^ (criticalPower n - 1) * peaks z s x j ^ 2
  have hf (i j) : Integrable (f i j) volume := by
    by_cases h : i = j
    · simp [f, h]
    have h' := bubble_mem hn (hs j) (z j)
    have hi := (weighted_source hn (hs i) (z i) h').integrable_mul h'
    simp only [f, if_neg h, peaks, sq, ← mul_assoc]
    exact hi
  have hg (i) := integrable_finsetSum Finset.univ (fun j _ => hf i j)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hg i), ?_⟩
  change (∫ x, ∑ i, ∑ j, f i j x) ≤ _
  rw [integral_finsetSum _ (fun i _ => hg i), totalPair, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hf i j), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · simp [f, h]
  simp only [f, if_neg h, peaks]
  exact hb _ _ _ _ (hs i) (hs j) ((le_totalPair hn hs z h).trans hq)

structure Peak (p : ℝ) (a : Fin m → ℝ) (k : Fin m) (b : ℝ) : Prop where
  pos : ∀ i, 0 < a i
  nonneg : 0 ≤ b
  le : b ≤ a k
  other : ∀ j, j ≠ k → a j ≤ b
  bound : a k ^ (p - 1) * b ^ 2 ≤ moment p a

lemma find_peak (p : ℝ) (hm : 0 < m) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ k b, Peak p a k b := by
  have he : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image _ a he
  let d (j) := if k = j then 0 else a j
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image _ d he
  let F (i j) := if i = j then (0 : ℝ) else a i ^ (p - 1) * a j ^ 2
  have hf (i j) : 0 ≤ F i j := by
    unfold F
    split
    · exact le_rfl
    exact mul_nonneg (Real.rpow_nonneg (ha i).le _) (sq_nonneg _)
  refine ⟨k, d l, ha, ?_, ?_, fun j hj => ?_, ?_⟩
  · exact ite_nonneg le_rfl (ha l).le
  · unfold d
    split
    · exact (ha k).le
    · exact hk l (Finset.mem_univ _)
  · simpa only [d, if_neg (Ne.symm hj)] using hl j (Finset.mem_univ _)
  · have h : a k ^ (p - 1) * d l ^ 2 = F k l := by
      by_cases e : k = l <;> simp [d, F, e]
    rw [h]
    exact (Finset.single_le_sum (f := F k) (fun j _ => hf k j) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, F i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ k))

variable {a : Fin m → ℝ} {k : Fin m} {b F : ℝ}

lemma Peak.maximal (h : Peak p a k b) (i) : a i ≤ a k := by
  by_cases e : i = k
  · exact e ▸ le_rfl
  exact (h.other i e).trans h.le

lemma Peak.sum (h : Peak p a k b) :
    a k ≤ ∑ i, a i ∧ ∑ i, a i ≤ a k + m * b ∧ ∑ i, a i ≤ m * a k := by
  have hh (i) : a i ≤ (if i = k then a k else 0) + b := by
    split
    · subst i; exact le_add_of_nonneg_right h.nonneg
    · rw [zero_add]; exact h.other i ‹_›
  refine ⟨Finset.single_le_sum (fun i _ => (h.pos i).le) (Finset.mem_univ k), ?_, ?_⟩
  · simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.maximal i)

lemma Peak.split (h : Peak p a k b) (hp : 2 < p) (hf : 0 < F) {r : ℝ} (hr : 0 < r) :
    b * F ^ p ≤ r * F ^ (p + 1) + (r⁻¹) ^ p * moment p a := by
  have hb := h.nonneg
  have ha := h.pos k
  have hm := (show 0 ≤ a k ^ (p - 1) * b ^ 2 by positivity).trans h.bound
  rcases le_total b (r * F) with hl | hl
  · refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ F ^ p)).trans ?_
    rw [Real.rpow_add_one hf.ne', mul_assoc, mul_comm F]
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have ht : F ≤ r⁻¹ * b := (le_inv_mul_iff₀ hr).mpr hl
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hf.le ht (by linarith : 0 ≤ p)) hb).trans ?_
  rw [Real.mul_rpow (by positivity) hb, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h.bound) (by positivity)
  have hb' : 0 < b := (mul_pos hr hf).trans_le hl
  have he := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hb h.le (by linarith : 0 ≤ p - 1)) (sq_nonneg b)
  exact le_trans (le_of_eq (by rw [Real.rpow_sub_one hb'.ne']; field_simp)) he

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

def envelopeCost (n m : ℕ) := (profileBound n m + sobConst n) ^ (criticalPower n + 1)

lemma envelope (hn : 3 ≤ n) (z : Fin m → Space n) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    {v : Space n → ℝ} {d : ℝ} (hd : 0 ≤ d) (hv : MemLp v (crit n) volume)
    (hl : lpNorm v (crit n) volume ≤ sobConst n * d) :
    ∃ F : Space n → ℝ, Integrable (fun x => F x ^ (criticalPower n + 1)) volume ∧
      (∫ x, F x ^ (criticalPower n + 1)) ≤ envelopeCost n m ∧
      ∀ᵐ x ∂volume, 2 * ∑ i, peaks z s x i ≤ F x ∧ |v x| ≤ d * F x := by
  let w := profile z s (fun _ => 2)
  have hw := profile_weak hn z s (fun _ => 2) hs
  have hw' : MemLp w (crit n) volume := hw.1
  have hb : lpNorm w (crit n) volume ≤ profileBound n m :=
    (profile_bound hn hw z s _ hs (fun _ => by norm_num) (fun _ => le_rfl)
      (by simp [gradientNorm])).2
  have he (x) : w x = 2 * ∑ i, peaks z s x i := by
    simp [w, profile, peaks, Finset.mul_sum]
  have hw0 (x) : 0 ≤ w x := by
    rw [he]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => (bubble_pos hn (hs i) _ _).le)
  let t := d⁻¹ • v
  let F := w + (fun x => ‖t x‖)
  have ht : MemLp t (crit n) volume := hv.const_smul _
  have hf : MemLp F (crit n) volume := hw'.add ht.norm
  have hf0 (x) : 0 ≤ F x := add_nonneg (hw0 x) (norm_nonneg _)
  have hc := crit_ge hn
  have h0 := (zero_lt_one.trans_le hc).ne'
  have htop : crit n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp := ENNReal.toReal_pos h0 htop
  have hq : (crit n).toReal = criticalPower n + 1 :=
    ENNReal.toReal_ofReal (by linarith [power_gt_one hn])
  have hi := hf.integrable_norm_rpow h0 htop
  have hs0 := sobConst_pos n
  have ht' : lpNorm t (crit n) volume ≤ sobConst n := by
    rw [show t = d⁻¹ • v from rfl, lpNorm_const_smul]
    change ‖d⁻¹‖ * lpNorm v (crit n) volume ≤ sobConst n
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ d⁻¹)]
    rcases hd.eq_or_lt with h | h
    · simp [← h, hs0.le]
    rw [inv_mul_le_iff₀ h, mul_comm]
    exact hl
  have hle : lpNorm F (crit n) volume ≤ profileBound n m + sobConst n := by
    refine (lpNorm_add_le hw' hc).trans (add_le_add hb ?_)
    rwa [lpNorm_norm ht.1]
  have hh := Real.rpow_le_rpow lpNorm_nonneg hle hp.le
  rw [lpNorm_eq_integral_norm_rpow_toReal h0 htop hf.1,
    Real.rpow_inv_rpow (integral_nonneg fun _ => by positivity) hp.ne'] at hh
  simp_rw [hq, Real.norm_of_nonneg (hf0 _)] at hh hi
  refine ⟨F, hi, hh, ?_⟩
  have hv' : ∀ᵐ x ∂volume, |v x| ≤ d * ‖t x‖ := by
    rcases hd.eq_or_lt with h | h
    · rw [← h, mul_zero] at hl
      filter_upwards [(lpNorm_eq_zero hv h0).mp (le_antisymm hl lpNorm_nonneg)] with x hx
      simp [hx, ← h]
    exact Eventually.of_forall fun x => by
      simp [t, abs_of_pos h, h.ne']
  filter_upwards [hv'] with x hx
  exact ⟨(he x).symm.le.trans (le_add_of_nonneg_right (norm_nonneg _)),
    hx.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hw0 x)) hd)⟩

lemma envelope_estimate (hn : 3 ≤ n) (h5 : n ≤ 5) (hm : 0 < m) {η L : ℝ}
    (hη : 0 < η) (hL : 0 < L) (K : ℝ → ℝ) (hk : ∀ r, 0 < r → 0 < K r) :
    ∃ r δ : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < δ ∧
      ∀ (z : Fin m → Space n) (s : Fin m → ℝ), (∀ i, 0 < s i) → totalPair z s ≤ δ →
      ∀ (v G : Space n → ℝ) (d D J : ℝ), 0 ≤ d → 0 ≤ D → 0 ≤ J →
        MemLp v (crit n) volume → lpNorm v (crit n) volume ≤ sobConst n * d →
        (∀ x F, 2 * ∑ i, peaks z s x i ≤ F → |v x| ≤ d * F →
          |G x| ≤ D * (L * r * F ^ (criticalPower n + 1)) +
            ((D + J) * K r) * moment (criticalPower n) (peaks z s x)) →
        |∫ x, G x| ≤ η * (D + J * totalPair z s) := by
  have hb : 0 < envelopeCost n m := by
    have := sobConst_pos n
    unfold envelopeCost profileBound massRoot
    positivity
  let r := min 1 (η / 2 / (L * envelopeCost n m))
  have hr : 0 < r := by unfold r; positivity
  have hl : L * r * envelopeCost n m ≤ η / 2 := by
    have he := (le_div_iff₀ (mul_pos hL hb)).mp (min_le_right 1 (η / 2 / (L * envelopeCost n m)))
    unfold r
    linarith only [he]
  have hkr := hk r hr
  obtain ⟨δ, hd, hδ⟩ := moment_small (m := m) hn h5
    (show 0 < η / 2 / K r by positivity)
  refine ⟨r, min 1 δ, hr, min_le_left _ _, by positivity, ?_⟩
  intro z s hs hq v G d D J hd' hD hJ hv hv' hG
  obtain ⟨F, hi, he, hf⟩ := envelope hn z s hs hd' hv hv'
  obtain ⟨hj, hj'⟩ := hδ z s hs (hq.trans (min_le_right _ _))
  have hm' := (hi.const_mul (L * r)).const_mul D
  have hn' := hj.const_mul ((D + J) * K r)
  have hu := norm_integral_le_of_norm_le (f := G) (hm'.add hn') (by
    filter_upwards [hf] with x hx
    rw [Real.norm_eq_abs]
    exact hG x (F x) hx.1 hx.2)
  simp only [Real.norm_eq_abs, Pi.add_apply] at hu
  rw [integral_add hm' hn', integral_const_mul, integral_const_mul, integral_const_mul] at hu
  refine hu.trans ((add_le_add (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left he (mul_pos hL hr).le).trans hl) hD)
      (mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ (D + J) * K r))).trans ?_)
  have hq' := hq.trans (min_le_left _ _)
  have hq0 := totalPair_nonneg hn hs z
  rw [← mul_assoc ((D + J) * K r), mul_assoc (D + J), mul_div_cancel₀ _ hkr.ne']
  linarith only [mul_le_mul_of_nonneg_left hq' (mul_nonneg hη.le hD),
    mul_nonneg (mul_nonneg hη.le hJ) hq0]

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

variable {a : Fin m → ℝ} {k : Fin m} {b F d r P v : ℝ}

def slopeCost (p : ℝ) := p * (p - 1)

def lossCost (p : ℝ) (m : ℕ) := 2 * taylorConst p + slopeCost p * (1 + m)

lemma taylor_pos (hp : 2 < p) : 0 < taylorConst p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  unfold taylorConst
  positivity

lemma slope_pos (hp : 2 < p) : 0 < slopeCost p :=
  mul_pos (by linarith) (by linarith)

lemma loss_pos (hp : 2 < p) (m : ℕ) : 0 < lossCost p m := by
  have := slope_pos hp
  have := taylor_pos hp
  unfold lossCost
  positivity

lemma power_two (hf : 0 < F) (p : ℝ) : F ^ (p - 2) * F ^ 2 = F ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_add hf, sub_add_cancel]

lemma taylor_scaled (hp : 2 < p) (hf : 0 < F) (hP : 0 ≤ P) (hPF : P ≤ F)
    (_hd : 0 ≤ d) (hd' : d ≤ 1) (hv : |v| ≤ d * F) :
    |(P + v) * |P + v| ^ (p - 1) - P ^ p - p * P ^ (p - 1) * v| ≤
      2 * taylorConst p * d ^ 2 * F ^ p := by
  have hv' := hv.trans (mul_le_of_le_one_left hf.le hd')
  have h1 := Real.rpow_le_rpow hP hPF (by linarith : 0 ≤ p - 2)
  have h2 := Real.rpow_le_rpow (abs_nonneg v) hv' (by linarith : 0 ≤ p - 2)
  have h3 := pow_le_pow_left₀ (abs_nonneg v) hv 2
  have he : |v| ^ (p - 2) * |v| ^ 2 = |v| ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith)
      (by norm_num), sub_add_cancel]
  have hu : F ^ (p - 2) * (d * F) ^ 2 = d ^ 2 * F ^ p := by
    rw [mul_pow, mul_left_comm, power_two hf]
  have hh := mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
  rw [hu, he] at hh
  rw [sq_abs] at h3
  have hj := mul_le_mul h1 h3 (sq_nonneg _) (by positivity)
  rw [hu] at hj
  refine (taylor_signed hp hP v).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add hj hh) (taylor_pos hp).le).trans_eq (by ring)

lemma slope_bound (hp : 2 < p) {A X : ℝ} (ha : 0 ≤ A) (ha' : A ≤ F)
    (hP : 0 ≤ P) (hP' : P ≤ F) (hx : P - A ≤ X) (hx' : 0 ≤ X) :
    p * (P ^ (p - 1) - A ^ (p - 1)) ≤ slopeCost p * F ^ (p - 2) * X := by
  have h0 : 0 < p := by linarith
  have h1 : 0 < p - 1 := by linarith
  rcases le_total P A with h | h
  · have hf := ha.trans ha'
    have := slope_pos hp
    exact (mul_nonpos_of_nonneg_of_nonpos h0.le
      (sub_nonpos.mpr (Real.rpow_le_rpow hP h h1.le))).trans (by positivity)
  have hh := power_diff (show 1 < p - 1 by linarith) ha hP
  rw [abs_of_nonneg (sub_nonneg.mpr h), show p - 1 - 1 = p - 2 by ring] at hh
  have hb := Real.rpow_le_rpow (ha.trans (le_max_left _ _)) (max_le ha' hP')
    (show 0 ≤ p - 2 by linarith)
  have hf := ha.trans ha'
  unfold slopeCost
  rw [mul_assoc p, mul_assoc p]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hh.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hb h1.le) hx (sub_nonneg.mpr h)
      (by positivity)))) h0.le

lemma Peak.projection (h : Peak p a k b) (hp : 2 < p) (hr : 0 < r) (hr' : r ≤ 1)
    (hd : 0 ≤ d) (hdr : d ≤ r) (hf : 2 * ∑ i, a i ≤ F) (hv : |v| ≤ d * F)
    (hP : 0 < P) (hP' : P ≤ (1 + r) * ∑ i, a i) :
    ((P + v) * |P + v| ^ (p - 1) - P ^ p) * v -
      p * ∑ i, a i ^ (p - 1) * v ^ 2 ≤
      d ^ 2 * (lossCost p m * r * F ^ (p + 1)) +
        ((d ^ 2 + 0) * (slopeCost p * m * (r⁻¹) ^ p)) * moment p a := by
  obtain ⟨hk, hw, _⟩ := h.sum
  have hs := (h.pos k).trans_le hk
  have hf0 : 0 < F := by linarith
  have hpf : P ≤ F := hP'.trans ((mul_le_mul_of_nonneg_right (by linarith : 1 + r ≤ 2)
    hs.le).trans hf)
  have hT := taylor_scaled hp hf0 hP.le hpf hd (hdr.trans hr') hv
  have ht := (le_abs_self _).trans ((abs_mul _ v).le.trans
    (mul_le_mul hT hv (abs_nonneg _) (by have := taylor_pos hp; positivity)))
  have ht' := mul_le_mul_of_nonneg_right hdr
    (show 0 ≤ 2 * taylorConst p * d ^ 2 * F ^ p * F by have := taylor_pos hp; positivity)
  have hb := h.nonneg
  have hx : P - a k ≤ r * F + m * b := by
    linarith only [hP', hw, mul_le_mul_of_nonneg_left (show ∑ i, a i ≤ F by linarith) hr.le]
  have hu := slope_bound hp (h.pos k).le (by linarith : a k ≤ F) hP.le hpf hx (by positivity)
  have hs' := slope_pos hp
  have hv2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs] at hv2
  have hu' := mul_le_mul hu hv2 (sq_nonneg v) (by positivity)
  rw [mul_pow, show slopeCost p * F ^ (p - 2) * (r * F + m * b) * (d ^ 2 * F ^ 2) =
    slopeCost p * (r * F + m * b) * d ^ 2 * F ^ p by rw [← power_two hf0 p]; ring] at hu'
  have hz := mul_le_mul_of_nonneg_left (h.split hp hf0 hr)
    (show 0 ≤ d ^ 2 * slopeCost p * m by positivity)
  have hi := mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun i => a i ^ (p - 1) * v ^ 2)
    (fun i _ => mul_nonneg (Real.rpow_nonneg (h.pos i).le _) (sq_nonneg _))
    (Finset.mem_univ k)) (show 0 ≤ p by linarith)
  unfold lossCost
  rw [Real.rpow_add_one hf0.ne'] at hz ⊢
  linarith only [ht, ht', hu', hz, hi]

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

lemma projection_loss (hn : 3 ≤ n) (h5 : n ≤ 5) (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∃ r δ : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < δ ∧
      ∀ (z : Fin m → Space n) (s c : Fin m → ℝ), (∀ i, 0 < s i) → totalPair z s ≤ δ →
      (∀ i, 0 < c i) → (∀ i, c i ≤ 1 + r) →
      ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
        gradientNorm (g - profileGrad z s c) ≤ r →
        let v := u - profile z s c
        (∫ x, (source u x - source (profile z s c) x) * v x) ≤
          linearMass z s v + η * gradientNorm (g - profileGrad z s c) ^ 2 := by
  let p := criticalPower n
  have hp : 2 < p := by linarith [(subcritical_dual hn h5).1]
  have hsl := slope_pos hp
  obtain ⟨r, δ, hr, hr', hd, hB⟩ := envelope_estimate hn h5 hm hη (loss_pos hp m)
    (fun r => slopeCost p * m * (r⁻¹) ^ p) (fun _ _ => by positivity)
  refine ⟨r, δ, hr, hr', hd, ?_⟩
  intro z s c hs hq hc hc' u g hu he v
  let d := gradientNorm (g - profileGrad z s c)
  let A (x) := (source u x - source (profile z s c) x) * v x
  let B (i) (x) := peaks z s x i ^ (p - 1) * v x ^ 2
  let G (x) := A x - p * ∑ i, B i x
  have hw := profile_weak hn z s c hs
  have hv := weak_sub hn hu hw
  have hv' : MemLp v (crit n) volume := hv.1
  have := dual_holder hn
  have hi : Integrable A volume :=
    ((source_mem hn hu.1).sub (source_mem hn hw.1)).integrable_mul hv'
  have hj (i) (_ : i ∈ Finset.univ) : Integrable (B i) volume := by
    simp only [B, peaks, sq, ← mul_assoc]
    exact (weighted_source hn (hs i) _ hv').integrable_mul hv'
  have ht := (integrable_finsetSum _ hj).const_mul p
  have hg : Integrable G volume := hi.sub ht
  have hb := hB z s hs hq v (fun x => max (G x) 0) d (d ^ 2) 0
    (grad_nonneg _) (sq_nonneg _) le_rfl hv' (weak_sobolev hn hv)
  have hpoint (x : Space n) (F : ℝ) (hf : 2 * ∑ i, peaks z s x i ≤ F)
      (hx : |v x| ≤ d * F) :
      |max (G x) 0| ≤ d ^ 2 * (lossCost p m * r * F ^ (p + 1)) +
        ((d ^ 2 + 0) * (slopeCost p * m * (r⁻¹) ^ p)) * moment p (peaks z s x) := by
    have ha (i) : 0 < peaks z s x i := bubble_pos hn (hs i) _ _
    obtain ⟨k, b, hk⟩ := find_peak p hm _ ha
    have hP : 0 < profile z s c x := by
      simp only [profile, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_pos (fun i _ => mul_pos (hc i) (ha i)) ⟨k, Finset.mem_univ _⟩
    have hP' : profile z s c x ≤ (1 + r) * ∑ i, peaks z s x i := by
      simp only [profile, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc' i) (ha i).le
    have hf' : 0 < F := by linarith [hk.sum.1, ha k]
    have hm' := (mul_nonneg (Real.rpow_nonneg (ha k).le (p - 1)) (sq_nonneg b)).trans hk.bound
    have hl := loss_pos hp m
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have hh := hk.projection hp hr hr' (grad_nonneg _) he hf hx hP hP'
    rw [show profile z s c x + v x = u x by simp [v]] at hh
    have hpow : source (profile z s c) x = profile z s c x ^ p := by
      rw [source, abs_of_pos hP, Real.rpow_sub_one hP.ne', mul_div_cancel₀ _ hP.ne']
    unfold G A B
    rw [hpow]
    exact hh
  specialize hb hpoint
  rw [zero_mul, add_zero] at hb
  have hpG : Integrable (fun x => max (G x) 0) volume := hg.sup (integrable_zero _ _ _)
  have hh := (integral_mono hg hpG (fun x => le_max_left _ _)).trans
    ((le_abs_self _).trans hb)
  change (∫ x, A x - p * ∑ i, B i x) ≤ _ at hh
  rw [integral_sub hi ht, integral_const_mul, integral_finsetSum _ hj] at hh
  exact sub_le_iff_le_add'.mp hh

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

variable {a : Fin m → ℝ} {k : Fin m} {b F d r v : ℝ}

def pureCost (p : ℝ) (m : ℕ) :=
  slopeCost p * (m : ℝ) ^ (p - 2) * m ^ 2 + m + p * m

lemma Peak.lower (h : Peak p a k b) (hp : 2 < p) {j : Fin m} (hj : j ≠ k) :
    a j ^ p ≤ a k ^ (p - 2) * b ^ 2 := by
  rw [← power_two (h.pos j) p]
  exact mul_le_mul (Real.rpow_le_rpow (h.pos j).le (h.maximal j) (by linarith))
    (pow_le_pow_left₀ (h.pos j).le (h.other j hj) _) (sq_nonneg _)
    (Real.rpow_nonneg (h.pos k).le _)

lemma Peak.omitted (h : Peak p a k b) (hp : 2 < p) :
    |∑ i, a i ^ p - a k ^ p| ≤ m * (a k ^ (p - 2) * b ^ 2) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Finset.single_le_sum
    (fun i _ => Real.rpow_nonneg (h.pos i).le p) (Finset.mem_univ k)))]
  have he (i) : a i ^ p ≤ (if i = k then a k ^ p else 0) + a k ^ (p - 2) * b ^ 2 := by
    split
    · subst i
      exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (h.pos k).le _) (sq_nonneg _))
    · rw [zero_add]; exact h.lower hp ‹_›
  exact sub_le_iff_le_add'.mpr (by
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) fun i _ => he i)

lemma Peak.linear (h : Peak p a k b) (hp : 2 < p) (i : Fin m) :
    |a k ^ (p - 1) * ((∑ j, a j) - a k) - a i ^ (p - 1) * ((∑ j, a j) - a i)| *
      a i ≤ m * moment p a := by
  have ha := h.pos k
  have hi := h.pos i
  have hb := h.nonneg
  have ht := (show 0 ≤ a k ^ (p - 1) * b ^ 2 by positivity).trans h.bound
  by_cases e : i = k
  · rw [e, sub_self, abs_zero, zero_mul]; positivity
  obtain ⟨hl, hw, hs⟩ := h.sum
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul (sub_le_iff_le_add'.mpr hw) (h.other i e) hi.le (by positivity : 0 ≤ m * b))
    (Real.rpow_nonneg ha.le (p - 1))
  have h2 := mul_le_mul (h.lower hp e) ((sub_le_self _ hi.le).trans hs)
    (sub_nonneg.mpr ((h.maximal i).trans hl)) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h.bound (Nat.cast_nonneg m)
  have he : a k ^ (p - 2) * a k = a k ^ (p - 1) := by
    rw [← Real.rpow_add_one ha.ne', show p - 2 + 1 = p - 1 by ring]
  have hx (x : ℝ) : |x| * a i = |x * a i| := by rw [abs_mul, abs_of_pos hi]
  rw [hx, sub_mul, mul_right_comm _ _ (a i),
    mul_right_comm (a i ^ (p - 1)), Real.rpow_sub_one hi.ne', div_mul_cancel₀ _ hi.ne']
  apply abs_le.mpr
  rw [← he] at h3
  constructor
  · linarith only [h2, h3, mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le (p - 1)) hi.le)
      (sub_nonneg.mpr hl)]
  · linarith only [h1, mul_le_mul_of_nonneg_left h.bound (Nat.cast_nonneg m),
      mul_nonneg (Real.rpow_nonneg hi.le p) (sub_nonneg.mpr ((h.maximal i).trans hl))]

lemma Peak.pure (h : Peak p a k b) (hp : 2 < p) (i : Fin m) :
    |(∑ j, a j) ^ p - (∑ j, a j ^ p) - p * (a i ^ (p - 1) * ((∑ j, a j) - a i))| *
      a i ≤ pureCost p m * moment p a := by
  let S := ∑ j, a j
  let A := a k
  have ha : 0 < A := h.pos k
  obtain ⟨hl, hw, hs⟩ := h.sum
  have hs0 : 0 < S := ha.trans_le hl
  have h0 : 0 < p := by linarith
  have hc := slope_pos hp
  have h1 := taylor_nonneg hp ha.le hs0.le
  rw [max_eq_right hl] at h1
  have h2 := Real.rpow_le_rpow hs0.le hs (show 0 ≤ p - 2 by linarith)
  rw [Real.mul_rpow (Nat.cast_nonneg _) ha.le] at h2
  have h3 := pow_le_pow_left₀ (sub_nonneg.mpr hl) (sub_le_iff_le_add'.mpr hw) 2
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left h2 hc.le) h3 (sq_nonneg _) (by positivity)
  have he : A ^ (p - 2) * A = A ^ (p - 1) := by
    rw [← Real.rpow_add_one ha.ne', show p - 2 + 1 = p - 1 by ring]
  have h4 := mul_le_mul (h1.trans hh) (h.maximal i) (h.pos i).le (by positivity)
  have h5 := mul_le_mul (h.omitted hp) (h.maximal i) (h.pos i).le (by positivity)
  have h6 := mul_le_mul_of_nonneg_left (h.linear hp i) h0.le
  let T := S ^ p - A ^ p - p * A ^ (p - 1) * (S - A)
  let W := (∑ j, a j ^ p) - A ^ p
  let Z := A ^ (p - 1) * (S - A) - a i ^ (p - 1) * (S - a i)
  have hu := (abs_add_le (T - W) (p * Z)).trans (add_le_add (abs_sub T W) le_rfl)
  rw [abs_mul, abs_of_pos h0] at hu
  have ht := mul_le_mul_of_nonneg_right hu (h.pos i).le
  change |S ^ p - (∑ j, a j ^ p) - p * (a i ^ (p - 1) * (S - a i))| * a i ≤ _
  rw [show S ^ p - (∑ j, a j ^ p) - p * (a i ^ (p - 1) * (S - a i)) =
    T - W + p * Z by unfold T W Z; ring]
  refine ht.trans ?_
  have hb := mul_le_mul_of_nonneg_left h.bound
    (show 0 ≤ slopeCost p * (m : ℝ) ^ (p - 2) * m ^ 2 + m by positivity)
  change _ * (A ^ (p - 1) * b ^ 2) ≤ _ at hb
  rw [← he] at hb
  unfold T W Z A S
  unfold pureCost
  simp only [A, S, slopeCost] at h4 h5 hb
  unfold slopeCost
  linarith only [h4, h5, h6, hb]

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

variable {a : Fin m → ℝ} {k : Fin m} {b F d r v : ℝ}

lemma Peak.cross (h : Peak p a k b) (hp : 2 < p) (i : Fin m)
    (hf : 2 * ∑ j, a j ≤ F) (hd : 0 ≤ d) (hv : |v| ≤ d * F) :
    |p * ((∑ j, a j) ^ (p - 1) - a i ^ (p - 1)) * v| * a i ≤
      d * slopeCost p * m * (b * F ^ p) := by
  let S := ∑ j, a j
  obtain ⟨hl, hw, hs⟩ := h.sum
  have hi := h.pos i
  have hk := h.pos k
  have hb := h.nonneg
  have hsi : a i ≤ S := (h.maximal i).trans hl
  have hs0 := hi.trans_le hsi
  have hsf : S ≤ F := by change 2 * S ≤ F at hf; linarith
  have hf0 := hs0.trans_le hsf
  have h0 : 0 < p := by linarith
  have hc := slope_pos hp
  have ht : (S - a i) * a i ≤ m * b * F := by
    by_cases e : i = k
    · subst i
      exact mul_le_mul (sub_le_iff_le_add'.mpr hw) (hl.trans hsf) hk.le (by positivity)
    have he := mul_le_mul ((sub_le_self S hi.le).trans hs) (h.other i e) hi.le (by positivity)
    exact he.trans ((le_of_eq (by ring : (m : ℝ) * a k * b = m * b * a k)).trans
      (mul_le_mul_of_nonneg_left (hl.trans hsf) (by positivity)))
  have hh := slope_bound hp hi.le (hsi.trans hsf) hs0.le hsf le_rfl (sub_nonneg.mpr hsi)
  have hz := mul_nonneg h0.le (sub_nonneg.mpr
    (Real.rpow_le_rpow hi.le hsi (show 0 ≤ p - 1 by linarith)))
  rw [abs_mul, abs_of_nonneg hz]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hh hv (abs_nonneg _)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hsi))) hi.le
  have h2 := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ slopeCost p * F ^ (p - 2) * (d * F) by positivity)
  refine h1.trans ?_
  rw [← power_two hf0 p]
  linarith only [h2]

def scaleK (p : ℝ) (m : ℕ) (r : ℝ) :=
  pureCost p m + slopeCost p * m * (r⁻¹) ^ p

lemma pure_pos (hp : 2 < p) (hm : 0 < m) : 0 < pureCost p m := by
  have := slope_pos hp
  have h0 : 0 < p := by linarith
  unfold pureCost
  positivity

lemma Peak.defect (h : Peak p a k b) (hp : 2 < p) (hm : 0 < m) (hr : 0 < r) (hr' : r ≤ 1)
    (hd : 0 ≤ d) (hdr : d ≤ r) (hf : 2 * ∑ j, a j ≤ F) (hv : |v| ≤ d * F)
    (i : Fin m) {w H : ℝ} (hH : 0 < H) (hw : |w| ≤ H * a i) :
    let S := ∑ j, a j
    |((S + v) * |S + v| ^ (p - 1) - (∑ j, a j ^ p) -
      p * (a i ^ (p - 1) * (S + v - a i))) * w| ≤
      d * (H * lossCost p m * r * F ^ (p + 1)) + ((d + 1) * (H * scaleK p m r)) * moment p a := by
  intro S
  have hs : 0 < S := (h.pos k).trans_le h.sum.1
  have hsf : S ≤ F := by change 2 * S ≤ F at hf; linarith
  have hf0 := hs.trans_le hsf
  have hi := h.pos i
  have hc := slope_pos hp
  have ht := taylor_pos hp
  have hm0 := (mul_nonneg (Real.rpow_nonneg (h.pos k).le (p - 1)) (sq_nonneg b)).trans h.bound
  let T := (S + v) * |S + v| ^ (p - 1) - S ^ p - p * S ^ (p - 1) * v
  let W := S ^ p - (∑ j, a j ^ p) - p * (a i ^ (p - 1) * (S - a i))
  let Z := p * (S ^ (p - 1) - a i ^ (p - 1)) * v
  have h1 : |T| * a i ≤ 2 * taylorConst p * d ^ 2 * F ^ p * F :=
    mul_le_mul (taylor_scaled hp hf0 hs.le hsf hd (hdr.trans hr') hv)
      (((h.maximal i).trans h.sum.1).trans hsf) hi.le (by positivity)
  have h2 : |W| * a i ≤ pureCost p m * moment p a := h.pure hp i
  have h3 : |Z| * a i ≤ d * slopeCost p * m * (b * F ^ p) := h.cross hp i hf hd hv
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (h.split hp hf0 hr) (by positivity))
  rw [show (S + v) * |S + v| ^ (p - 1) - (∑ j, a j ^ p) -
    p * (a i ^ (p - 1) * (S + v - a i)) = T + W + Z by unfold T W Z; ring, abs_mul]
  refine (mul_le_mul ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
    hw (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_left_comm]
  rw [add_mul, add_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h4) hH.le).trans ?_
  have hu := mul_le_mul_of_nonneg_right hdr
    (show 0 ≤ H * 2 * taylorConst p * d * F ^ p * F by positivity)
  have hpure := pure_pos hp hm
  unfold lossCost scaleK
  simp only [Real.rpow_add_one hf0.ne']
  linarith only [hu, show 0 ≤ H * d * pureCost p m * moment p a by positivity,
    show 0 ≤ H * slopeCost p * m * (r⁻¹) ^ p * moment p a by positivity,
    show 0 ≤ d * H * slopeCost p * r * F ^ p * F by positivity]

lemma scale_remainder (hn : 3 ≤ n) (h5 : n ≤ 5) (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
      ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
      ∀ (z : Fin m → Space n) (s : Fin m → ℝ), (∀ i, 0 < s i) → totalPair z s ≤ δ →
      gradientError g z s ≤ r → ∀ i,
        |∫ x, scaleDefect z s u i x * scaleMode (z i) (s i) x| ≤
          η * (gradientError g z s + totalPair z s) := by
  have hp : 2 < criticalPower n := by linarith [(subcritical_dual hn h5).1]
  have hH := half_pos hn
  have hsl := slope_pos hp
  have hpure := pure_pos hp hm
  obtain ⟨r, δ, hr, hr', hd, hB⟩ := envelope_estimate hn h5 hm hη
    (mul_pos hH (loss_pos hp m)) (fun r => halfDim n * scaleK (criticalPower n) m r)
    (fun _ _ => by unfold scaleK; positivity)
  refine ⟨r, δ, hr, hd, ?_⟩
  intro u g hu z s hs hq he i
  let v := u - ∑ j, bubble (z j) (s j)
  have hv : MemLp v (crit n) volume :=
    hu.1.sub (memLp_finsetSum' _ fun j _ => bubble_mem hn (hs j) _)
  have h0 : 0 ≤ gradientError g z s := grad_nonneg _
  have hh := hB z s hs hq v (fun x => scaleDefect z s u i x * scaleMode (z i) (s i) x)
    _ _ 1 h0 h0 zero_le_one hv (weak_remainder_sobolev hn hu z s hs)
  rw [one_mul] at hh
  apply hh
  intro x F hf hx
  obtain ⟨k, b, hk⟩ := find_peak (criticalPower n) hm (peaks z s x)
    (fun j => bubble_pos hn (hs j) _ _)
  have ht := hk.defect hp hm hr hr' h0 he hf hx i hH (scale_abs hn (hs i) _ x)
  dsimp only at ht
  rw [show (∑ j, peaks z s x j) + v x = u x by simp [v, peaks]] at ht
  exact ht

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

def orthogonalAt (z : Space n) (s : ℝ) (v : Space n → ℝ) : Prop :=
  (∫ x, bubble z s x ^ criticalPower n * v x) = 0 ∧
  (∫ x, bubble z s x ^ (criticalPower n - 1) * scaleMode z s x * v x) = 0 ∧
  ∀ j, (∫ x, bubble z s x ^ (criticalPower n - 1) * translation z s j x * v x) = 0

def SingleProjection (n m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Space n) (s : ℝ), 0 < s →
    ∀ (v : Space n → ℝ) (h : Space n → Space n), HasWeakGradient v h →
    orthogonalAt z s v → ∃ w a, LocalProjection n z s C v h w a m

def SelectParameters (n m : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ δ T : ℝ, 0 < δ ∧ 2 < T ∧
    ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
    ∀ (z : Fin m → Space n) (s : Fin m → ℝ), (∀ i, 0 < s i) →
      Interacting δ z s → gradientError g z s ≤ δ →
      ∃ (w : Fin m → Space n) (t c : Fin m → ℝ), (∀ i, 0 < t i) ∧
        (∀ i, separation (z i) (s i) (w i) (t i) ≤ T) ∧
        (∀ i, |c i - 1| ≤ r) ∧ gradientNorm (g - profileGrad w t c) ≤ r ∧
        ∀ i, orthogonalAt (w i) (t i) (u - profile w t c)

lemma sep_half {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r)
    (z w y : Space n) :
    s / r * denom y r w ≤ separation z s w t * separation w t y r := by
  have he : s / r * denom y r w = s / t * (t / r + t * r * squaredDistance w y) := by
    unfold denom
    field_simp
  have ha := dist_sq_nonneg z w
  have hb := dist_sq_nonneg w y
  rw [he]
  refine mul_le_mul ?_ ?_ (by positivity) (sep_pos hs ht _ _).le
  · unfold separation; linarith [div_pos ht hs, mul_nonneg (mul_pos hs ht).le ha]
  · unfold separation; linarith [div_pos hr ht]

lemma sep_triangle {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r)
    (z w y : Space n) :
    separation z s y r ≤ 4 * separation z s w t * separation w t y r := by
  have h := sep_half hr ht hs y w z
  rw [sep_symm y w, sep_symm w z, mul_comm (separation w t y r)] at h
  linarith only [h, sep_half hs ht hr z w y, sep_split hs hr w z y]

lemma sep_move {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r)
    {z w : Space n} (y : Space n) {T : ℝ}
    (h : separation z s w t ≤ T) :
    separation z s y r ≤ 4 * T * separation w t y r := by
  exact (sep_triangle hs ht hr _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)) (sep_pos ht hr _ _).le)

lemma sep_both {z w : Fin m → Space n} {s t : Fin m → ℝ} {T : ℝ}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hT : 2 < T)
    (h : ∀ i, separation (z i) (s i) (w i) (t i) ≤ T) (i j : Fin m) :
    separation (z i) (s i) (z j) (s j) ≤ (4 * T) ^ 2 * separation (w i) (t i) (w j) (t j) := by
  have h1 := sep_move (hs i) (ht i) (hs j) (z j) (h i)
  have h2 := sep_move (hs j) (ht j) (ht i) (w i) (h j)
  rw [sep_symm (z j) (w i), sep_symm (w j) (w i)] at h2
  rw [sq, mul_assoc (4 * T) (4 * T)]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))

lemma sep_transfer {z w : Fin m → Space n} {s t : Fin m → ℝ} {δ T : ℝ}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hT : 2 < T)
    (h : ∀ i, separation (z i) (s i) (w i) (t i) ≤ T)
    (hd : 0 < δ) (hi : Interacting δ z s) {ε : ℝ} (he : 0 < ε)
    (hle : δ ≤ ε / (3 * (4 * T) ^ 2)) :
    Interacting ε w t := by
  have hT' : 0 < T := by linarith
  apply interacting_of_sep ht he
  intro i j hij
  have h1 := (sep_of_interacting hs hd hi hij).trans (sep_both hs ht hT h i j)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4 * T) ^ 2)
  refine le_trans ?_ h1
  rw [← mul_div_assoc, div_le_div_iff₀ he hd]
  linarith only [(le_div_iff₀ (by positivity)).mp hle]

lemma projected_of_selection (hn : 3 ≤ n) (h5 : n ≤ 5) (hm : 0 < m)
    (hL : SingleProjection n m) (hS : SelectParameters n m) : ProjectedEstimates n m := by
  obtain ⟨C, hc, hC⟩ := hL
  refine ⟨C, hc, ?_⟩
  intro δ' η hd' hη
  obtain ⟨r, q, hr, hr', hq, hl⟩ := projection_loss hn h5 hm
    (show 0 < (2 / ((n : ℝ) + 4)) / 2 by positivity)
  obtain ⟨e, q', he, hq', hb⟩ := scale_remainder hn h5 hm hη
  obtain ⟨ε, hε, ha⟩ := totalPair_small hn m (lt_min hq hq')
  have hM : 0 < massRoot n := Real.sqrt_pos.mpr (overlap_pos hn one_pos one_pos _ _)
  let R := min (1 / 2) (min r (e / (1 + m * massRoot n)))
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨δ, T, hd, hT, hδ⟩ := hS R hR
  have hT0 : 0 < T := by linarith
  let K := 3 * (4 * T) ^ 2
  have hK : 0 < K := by unfold K; positivity
  let d := min δ (min (δ' / K) (min ((1 / 128) / K) (ε / K)))
  have hd0 : 0 < d := by unfold d; positivity
  refine ⟨d, hd0, ?_⟩
  intro u g hu z s hs hi hg
  have hdd : d ≤ δ := min_le_left _ _
  have hi' : Interacting δ z s := by
    intro i j hij
    rcases hi i j hij with h | h | h
    · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right hdd (hs j).le))
    · exact Or.inr (Or.inl (h.trans (mul_le_mul_of_nonneg_right hdd (hs i).le)))
    exact Or.inr (Or.inr (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdd (hs i).le) (hs j).le) (dist_sq_nonneg _ _))))
  obtain ⟨w, t, c, ht, hw, hco, hv, ho⟩ := hδ u g hu z s hs hi' (hg.trans hdd)
  have htr := @sep_transfer n m z w s t d T hs ht hT hw hd0 hi
  have hd1 := min_le_right δ (min (δ' / K) (min ((1 / 128) / K) (ε / K)))
  obtain ⟨h1, h2, h3⟩ := (show d ≤ δ' / K ∧ d ≤ (1 / 128) / K ∧ d ≤ ε / K from
    by simpa only [le_min_iff] using hd1)
  have hQ := ha w t ht (htr hε h3)
  obtain ⟨h4, h5', h6⟩ := (show R ≤ 1 / 2 ∧ R ≤ r ∧ R ≤ e / (1 + m * massRoot n) from
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩)
  have hc1 (i) : 1 / 2 ≤ c i := by linarith [(abs_le.mp (hco i)).1]
  have hc2 (i) : c i ≤ 1 + r := by linarith [(abs_le.mp (hco i)).2]
  have hv' := weak_sub hn hu (profile_weak hn w t c ht)
  refine ⟨w, t, c, ht, htr hd' h1, htr (by norm_num) h2, ?_, ?_⟩
  · exact ⟨hc1, fun i => by linarith [hc2 i], hv.trans (h5'.trans hr'), fun i => (ho i).1,
      fun i => hC _ _ (ht i) _ _ hv' (ho i),
      hl w t c ht (hQ.le.trans (min_le_left _ _)) (fun i => by linarith [hc1 i])
        hc2 u g hu (hv.trans h5')⟩
  apply hb u g hu w t ht (hQ.le.trans (min_le_right _ _))
  have hsum : ∑ i, |c i - 1| ≤ m * R := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hco i
  have ht' := (remove_coefficients hn hu w t c ht).trans
    (add_le_add hv (mul_le_mul_of_nonneg_right hsum hM.le))
  change gradientError g w t ≤ R + m * R * massRoot n at ht'
  exact ht'.trans (by linarith only [(le_div_iff₀ (by positivity)).mp h6])

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

open scoped InnerProductSpace

lemma mode_cutoff (hn : 3 ≤ n) (m : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ k, N ≤ k →
      n * (m : ℝ) * gapLevel n ≤ modeEigenvalue n k := by
  let D := (n : ℝ) * (n - 2) / 4
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < D := by unfold D; nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (n * (m : ℝ) * gapLevel n * D)
  refine ⟨max 2 N, le_max_left _ _, fun k hk => ?_⟩
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  change _ ≤ (_ + D) / D
  rw [le_div_iff₀ hd]
  nlinarith

variable {u v a : Space n → ℝ} {g h : Space n → Space n} {s : ℝ} {z : Space n}

def TailExpansion (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)
    (hu : HasWeakGradient u g) (hv : HasWeakGradient v h) (N : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (l : ℕ) (d : Fin l → ℕ) (F : Fin l → Space n → ℝ)
    (hf : ∀ i, Eigenfunction z s (modeEigenvalue n (d i)) (F i)),
    Function.Injective d ∧ (∀ i, N ≤ d i) ∧
    (∀ i, (∫ x, bubble z s x ^ (criticalPower n - 1) * F i x * v x) = 0) ∧
    ‖(weighted_mem hn hs z hu.1).toLp _ - (weighted_mem hn hs z hv.1).toLp _ -
        ∑ i, (weighted_mem hn hs z (hf i).2.1.1).toLp _‖ ^ 2 ≤ ε

lemma tail_estimate (hn : 3 ≤ n) (hm : 0 < m) (hs : 0 < s)
    (hu : HasWeakGradient u g) (hv : HasWeakGradient v h) {N : ℕ}
    (hN : ∀ k, N ≤ k → n * (m : ℝ) * gapLevel n ≤ modeEigenvalue n k)
    (hd : TailExpansion hn hs z hu hv N) :
    gapLevel n * (∫ x, bubble z s x ^ (criticalPower n - 1) * (u x - v x) ^ 2) ≤
      gradientNorm g ^ 2 / (n * (m : ℝ)) := by
  let L := n * (m : ℝ) * gapLevel n
  have hn0 : 0 < n := by omega
  have hL : 0 < L := mul_pos (by positivity) (gapLevel_pos hn)
  rw [← weighted_distance hn hs z hu hv, ← gradVector_norm hu.2.1, le_div_iff₀ (by positivity),
    mul_comm _ ((n : ℝ) * m), ← mul_assoc]
  apply small_error (C := L)
  intro ε hε
  obtain ⟨l, d, F, hf, hinj, h2, ho, herr⟩ := hd ε hε
  let G := fun i => gradVector (hf i).2.1.2.1
  let W := fun i => (weighted_mem hn hs z (hf i).2.1.1).toLp _
  have hij (i j) : ⟪G i, G j⟫_ℝ = modeEigenvalue n (d i) * ⟪W i, W j⟫_ℝ :=
    eigen_inner hn hs (hf i) (hf j).2.1
  have hw (i j) (hne : i ≠ j) : ⟪W i, W j⟫_ℝ = 0 := by
    have hji := hij j i
    rw [real_inner_comm, real_inner_comm (W i)] at hji
    exact (mul_eq_zero.mp (show (modeEigenvalue n (d i) - modeEigenvalue n (d j)) *
      ⟪W i, W j⟫_ℝ = 0 by rw [sub_mul, ← hij, ← hji, sub_self])).resolve_left
        (sub_ne_zero.mpr (eigen_distinct hn (hinj.ne hne)))
  refine (finite_modes (gradVector hu.2.1)
    ((weighted_mem hn hs z hu.1).toLp _ - (weighted_mem hn hs z hv.1).toLp _)
    G W (fun i => modeEigenvalue n (d i)) hL (fun i => hN _ (h2 i)) ?_ hw ?_ ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr hL.le))
  · intro i j hne
    rw [hij, hw i j hne, mul_zero]
  · intro i
    simpa only [real_inner_self_eq_norm_sq] using hij i i
  · intro i
    have he : ⟪W i, (weighted_mem hn hs z hv.1).toLp _⟫_ℝ = 0 :=
      (weighted_inner hn hs z (hf i).2.1 hv).trans (ho i)
    rw [real_inner_comm, real_inner_comm (W i), inner_sub_right, he, sub_zero]
    exact eigen_inner hn hs (hf i) hu

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

open scoped InnerProductSpace
variable {l : ℕ} {s : ℝ} {z : Space n} {u v : Space n → ℝ}

lemma smooth_sum (f : Fin l → Space n → ℝ) (c : Fin l → ℝ)
    (h : ∀ j, ContDiff ℝ ∞ (f j)) : ContDiff ℝ ∞ (∑ j, c j • f j) := by
  rw [show (∑ j, c j • f j) = fun x => ∑ j, c j * f j x by ext; simp]
  exact ContDiff.sum fun j _ => contDiff_const.mul (h j)

lemma coord_sum (i : Fin n) (f : Fin l → Space n → ℝ) (c : Fin l → ℝ)
    (h : ∀ j, ContDiff ℝ ∞ (f j)) :
    coordD i (∑ j, c j • f j) = ∑ j, c j • coordD i (f j) := by
  have hc : ContDiff ℝ ∞ (∑ j, c j • f j) := smooth_sum f c h
  ext x
  rw [Finset.sum_apply]
  have he := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (along_axis ((h j).differentiable (by simp) x) i).const_mul (c j))
  have ht := along_axis (hc.differentiable (by simp) x) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ht
  exact ht.unique he

lemma sum_modes (hn : 3 ≤ n) {f : Fin l → Space n → ℝ} {d : Fin l → ℕ}
    (hf : ∀ j, Eigenfunction z s (modeEigenvalue n (d j)) (f j)) (c : Fin l → ℝ) :
    let V := ∑ j, c j • f j
    ContDiff ℝ ∞ V ∧ HasWeakGradient V (partialDeriv V) ∧
    ∀ x, -lap V x = ∑ j, c j * (modeEigenvalue n (d j) *
      bubble z s x ^ (criticalPower n - 1) * f j x) := by
  intro V
  have hd (j) := (hf j).1
  have h1 (i) := coord_sum i f c hd
  have he : partialDeriv V = ∑ j, c j • partialDeriv (f j) := by
    ext x i
    have ht := congrFun (h1 i) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordD] at ht ⊢
    exact ht
  refine ⟨smooth_sum f c hd, ?_, fun x => ?_⟩
  · rw [he]
    exact weak_sum hn _ _ (fun j => weak_smul (hf j).2.1 (c j)) _
  have hh (i) : coordD i (coordD i V) x = ∑ j, c j * coordD i (coordD i (f j)) x := by
    unfold V
    rw [h1, coord_sum i _ c (fun j => coord_smooth (hd j) i)]
    simp [Finset.sum_apply]
  rw [lap]
  simp_rw [hh]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  change -(c j * lap (f j) x) = _
  rw [(hf j).2.2, mul_neg, neg_neg]

lemma mode_pair_zero (hn : 3 ≤ n) (hs : 0 < s) {a b : ℕ} (hab : a ≠ b)
    (hu : Eigenfunction z s (modeEigenvalue n a) u)
    (hv : Eigenfunction z s (modeEigenvalue n b) v) :
    (∫ x, bubble z s x ^ (criticalPower n - 1) * u x * v x) = 0 := by
  have h1 := eigen_inner hn hs hu hv.2.1
  have h2 := eigen_inner hn hs hv hu.2.1
  rw [real_inner_comm, real_inner_comm (weighted_mem hn hs z hu.2.1.1 |>.toLp _)] at h2
  rw [← weighted_inner hn hs z hu.2.1 hv.2.1]
  apply (mul_eq_zero.mp (show (modeEigenvalue n a - modeEigenvalue n b) *
    ⟪(weighted_mem hn hs z hu.2.1.1).toLp _, (weighted_mem hn hs z hv.2.1.1).toLp _⟫_ℝ = 0 by
      rw [sub_mul, ← h1, ← h2, sub_self])).resolve_left (sub_ne_zero.mpr (eigen_distinct hn hab))

lemma mode_sum_pair (hn : 3 ≤ n) (hs : 0 < s) {f : Fin l → Space n → ℝ} {d : Fin l → ℕ}
    (hf : ∀ j, Eigenfunction z s (modeEigenvalue n (d j)) (f j)) (c : Fin l → ℝ)
    (hv : MemLp v (crit n) volume) :
    (∫ x, bubble z s x ^ (criticalPower n - 1) * (∑ j, c j • f j) x * v x) =
      ∑ j, c j * ∫ x, bubble z s x ^ (criticalPower n - 1) * f j x * v x := by
  have := dual_holder hn
  have hi (j) (_ : j ∈ Finset.univ) : Integrable (fun x => c j *
      (bubble z s x ^ (criticalPower n - 1) * f j x * v x)) volume :=
    ((weighted_source hn hs z (hf j).2.1.1).integrable_mul hv).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma mode_sum_diagonal (hn : 3 ≤ n) (hs : 0 < s) {f : Fin l → Space n → ℝ} {d : Fin l → ℕ}
    (hf : ∀ j, Eigenfunction z s (modeEigenvalue n (d j)) (f j)) (hd : Function.Injective d)
    (c b : Fin l → ℝ) :
    (∫ x, bubble z s x ^ (criticalPower n - 1) * (∑ j, c j • f j) x * (∑ j, b j • f j) x) =
      ∑ j, c j * (b j * ∫ x, bubble z s x ^ (criticalPower n - 1) * f j x * f j x) := by
  rw [mode_sum_pair hn hs hf c (sum_modes hn hf b).2.1.1]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_right_comm _ (f j _) ((∑ i, b i • f i) _)]
  rw [mode_sum_pair hn hs hf b (hf j).2.1.1, Finset.sum_eq_single j]
  · intro i _ hij
    rw [mode_pair_zero hn hs (hd.ne hij) (hf i) (hf j), mul_zero]
  · simp

def lowSum (f : Fin l → Space n → ℝ) := ∑ j, (1 : ℝ) • f j

lemma finite_projection (hn : 3 ≤ n) (hm : 0 < m) (hs : 0 < s)
    {g : Space n → Space n} (hu : HasWeakGradient u g) {N : ℕ}
    (hN : ∀ k, N ≤ k → n * (m : ℝ) * gapLevel n ≤ modeEigenvalue n k)
    {f : Fin l → Space n → ℝ} {d : Fin l → ℕ}
    (hf : ∀ j, Eigenfunction z s (modeEigenvalue n (d j)) (f j)) (hd : Function.Injective d)
    (h2 : ∀ j, 2 ≤ d j) {C : ℝ}
    (hb : ∀ x, ∑ j, |f j x| ≤ C * gradientNorm g * bubble z s x)
    (ht : TailExpansion hn hs z hu (sum_modes hn hf (fun _ => 1)).2.1 N) :
    ∃ a, LocalProjection n z s C u g (lowSum f) a m := by
  let c (j) := gapLevel n / modeEigenvalue n (d j)
  let a := ∑ j, c j • f j
  let w := lowSum f
  have hL := gapLevel_pos hn
  have hl (j) : gapLevel n ≤ modeEigenvalue n (d j) := mode_high hn (h2 j)
  have hp (j) := hL.trans_le (hl j)
  have hc (j) : 0 < c j := div_pos hL (hp j)
  have hc' (j) : c j ≤ 1 := (div_le_one (hp j)).mpr (hl j)
  obtain ⟨ha, ha', hΔ⟩ := sum_modes hn hf c
  have hw := (sum_modes hn hf (fun _ => 1)).2.1
  have he (x) : -lap a x = gapLevel n * (bubble z s x ^ (criticalPower n - 1) * w x) := by
    rw [hΔ x]
    simp only [w, lowSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hp j
    unfold c
    field_simp
  refine ⟨a, hw, ha', ha, he, fun x => ?_, fun x => ?_, ?_, tail_estimate hn hm hs hu hw hN ht⟩
  · simp only [lowSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hb x)
  · simp only [a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (hb x))
    rw [abs_mul, abs_of_pos (hc j)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc' j)
  have hi : MemLp (fun x => -lap a x) (dualCrit n) volume := by
    simp_rw [he]
    exact (weighted_source hn hs z hw.1).const_smul (gapLevel n)
  have hE : gradientNorm (partialDeriv a) ^ 2 =
      gapLevel n * ∫ x, bubble z s x ^ (criticalPower n - 1) * w x * a x := by
    rw [← gradVector_norm ha'.2.1, ← real_inner_self_eq_norm_sq, gradient_inner ha' ha',
      lap_pair hn ha ha' ha' hi, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [he, mul_assoc (gapLevel n)])
  rw [hE]
  refine mul_le_mul_of_nonneg_left ?_ hL.le
  simp only [sq, ← mul_assoc, w, lowSum, a]
  rw [mode_sum_diagonal hn hs hf hd, mode_sum_diagonal hn hs hf hd]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [one_mul]
  refine mul_le_of_le_one_left (integral_nonneg fun x => ?_) (hc' j)
  rw [mul_assoc, ← sq]
  exact mul_nonneg (Real.rpow_nonneg (bubble_pos hn hs z x).le _) (sq_nonneg _)

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

def ModeExpansion (n : ℕ) (hn : 3 ≤ n) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ C : ℝ, 0 < C ∧
    ∀ (z : Space n) (s : ℝ) (hs : 0 < s) (u : Space n → ℝ) (g : Space n → Space n)
      (hu : HasWeakGradient u g), orthogonalAt z s u →
      ∃ (l : ℕ) (d : Fin l → ℕ) (f : Fin l → Space n → ℝ)
        (hf : ∀ j, Eigenfunction z s (modeEigenvalue n (d j)) (f j)),
        Function.Injective d ∧ (∀ j, 2 ≤ d j) ∧
        (∀ x, ∑ j, |f j x| ≤ C * gradientNorm g * bubble z s x) ∧
        TailExpansion hn hs z hu (sum_modes hn hf (fun _ => 1)).2.1 N

lemma single_of_expansion (hn : 3 ≤ n) (hm : 0 < m) (h : ModeExpansion n hn) :
    SingleProjection n m := by
  obtain ⟨N, h2, hN⟩ := mode_cutoff hn m
  obtain ⟨C, hc, hC⟩ := h N h2
  refine ⟨C, hc, fun z s hs u g hu ho => ?_⟩
  obtain ⟨l, d, f, hf, hd, hlow, hb, ht⟩ := hC z s hs u g hu ho
  exact ⟨lowSum f, finite_projection hn hm hs hu hN hf hd hlow hb ht⟩

lemma projected_of_expansion (hn : 3 ≤ n) (h5 : n ≤ 5) (hm : 0 < m)
    (h : ModeExpansion n hn) (hS : SelectParameters n m) : ProjectedEstimates n m :=
  projected_of_selection hn h5 hm (single_of_expansion hn hm h) hS

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

variable {s : ℝ} {v : Space n → ℝ}

def score (v : Space n → ℝ) (z : Space n) (s : ℝ) :=
  ∫ x, bubble z s x ^ criticalPower n * v x

lemma nearby_center (hn : 3 ≤ n) (hs : 0 < s) (z w x : Space n)
    (hw : separation w s z s ≤ 4) :
    bubble w s x ≤ 8 ^ halfDim n * bubble z s x := by
  have hd := denom_pos z s x
  have he := denom_pos w s x
  have hh := (sep_lower hs hs x w z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 2)) he.le)
  rw [div_self hs.ne', one_mul] at hh
  have hu : s / denom w s x ≤ 8 * (s / denom z s x) := by
    field_simp
    linarith only [hh]
  have ht := Real.rpow_le_rpow (div_pos hs he).le hu (half_pos hn).le
  rw [Real.mul_rpow (by norm_num) (div_pos hs hd).le] at ht
  rw [bubble_repr, bubble_repr, mul_left_comm (8 ^ halfDim n)]
  exact mul_le_mul_of_nonneg_left ht (amp_pos hn).le

lemma score_deriv (hn : 3 ≤ n) (hv : MemLp v (crit n) volume)
    (Z : ℝ → Space n) (S : ℝ → ℝ) (D : ℝ → Space n → ℝ)
    {r C : ℝ} (hc : 0 < C) {I : Set ℝ} (hI : I ∈ 𝓝 r)
    (hs : ∀ t ∈ I, 0 < S t)
    (hd : ∀ t ∈ I, ∀ x, HasDerivAt (fun q => bubble (Z q) (S q) x) (D t x) t)
    (hm : MemLp (D r) (crit n) volume)
    (hb : ∀ t ∈ I, ∀ x, |D t x| ≤ C * bubble (Z t) (S t) x)
    (hu : ∀ t ∈ I, ∀ x, bubble (Z t) (S t) x ≤
      8 ^ halfDim n * bubble (Z r) (S r) x) :
    HasDerivAt (fun t => score v (Z t) (S t))
      (criticalPower n * ∫ x, bubble (Z r) (S r) x ^ (criticalPower n - 1) * D r x * v x) r := by
  have hr := hs r (mem_of_mem_nhds hI)
  let p := criticalPower n
  have hp : 0 < p := by linarith [power_gt_one hn]
  let U := fun t => bubble (Z t) (S t)
  let F := fun t x => U t x ^ p * v x
  let G := fun t x => p * (U t x ^ (p - 1) * D t x * v x)
  let B := p * C * (8 ^ halfDim n) ^ p
  have hf (t) (ht : t ∈ I) : Integrable (F t) volume :=
    interaction_integrable hn (hs t ht) _ hv
  have hmeas : ∀ᶠ t in 𝓝 r, AEStronglyMeasurable (F t) volume := by
    filter_upwards [hI] with t ht using (hf t ht).1
  have := dual_holder hn
  have hg : Integrable (G r) volume :=
    ((weighted_source hn hr (Z r) hm).integrable_mul hv).const_mul p
  have hh : ∀ᵐ x ∂volume, ∀ t ∈ I, ‖G t x‖ ≤ B * ‖F r x‖ := by
    refine Eventually.of_forall fun x t ht => ?_
    have h1 : 0 < U t x := bubble_pos hn (hs t ht) _ _
    have h2 : 0 < U r x := bubble_pos hn hr _ _
    have h3 := Real.rpow_le_rpow h1.le (hu t ht x) hp.le
    rw [Real.mul_rpow (by positivity) h2.le] at h3
    have h4 := mul_le_mul_of_nonneg_left (hb t ht x) (Real.rpow_nonneg h1.le (p - 1))
    change _ ≤ U t x ^ (p - 1) * (C * U t x) at h4
    rw [mul_left_comm, Real.rpow_sub_one h1.ne', div_mul_cancel₀ _ h1.ne'] at h4
    unfold G B F
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hp,
      abs_of_nonneg (Real.rpow_nonneg h1.le _), abs_of_nonneg (Real.rpow_nonneg h2.le _)]
    have h5 := h4.trans (mul_le_mul_of_nonneg_left h3 hc.le)
    rw [Real.rpow_sub_one h1.ne']
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (abs_nonneg (v x))) hp.le).trans_eq ?_
    ring
  have hdiff : ∀ᵐ x ∂volume, ∀ t ∈ I, HasDerivAt (F · x) (G t x) t := by
    refine Eventually.of_forall fun x t ht => ?_
    have he := ((hd t ht x).rpow_const (p := p) (Or.inr (power_gt_one hn).le)).mul_const (v x)
    convert! he using 1
    unfold G U
    ring
  have hi := hf r (mem_of_mem_nhds hI)
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hI hmeas hi hg.1 hh (hi.norm.const_mul B) hdiff).2
  unfold G at he
  rw [integral_const_mul] at he
  exact he

lemma score_scale (hn : 3 ≤ n) (hv : MemLp v (crit n) volume) (hs : 0 < s) (z : Space n) :
    HasDerivAt (score v z)
      (criticalPower n * ((∫ x, bubble z s x ^ (criticalPower n - 1) *
        scaleMode z s x * v x) / s)) s := by
  have hh : Set.Ioo (s / 2) (2 * s) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have ht (t) (h : t ∈ Set.Ioo (s / 2) (2 * s)) : 0 < t := by linarith [h.1]
  have ha := half_pos hn
  have hb (t) (h : t ∈ Set.Ioo (s / 2) (2 * s)) (x) :
      |scaleMode z t x / t| ≤ (2 * halfDim n / s) * bubble z t x := by
    have hp := ht t h
    have h0 := bubble_pos hn hp z x
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine (scale_abs hn hp z x).trans ?_
    field_simp
    linarith [h.1]
  have hm : MemLp (fun x => scaleMode z s x / s) (crit n) volume := by
    simp_rw [div_eq_inv_mul]
    exact (show MemLp _ (crit n) volume from (scale_weak hn hs z).1).const_smul s⁻¹
  have he := score_deriv hn hv (fun _ => z) id (fun t x => scaleMode z t x / t)
    (show 0 < 2 * halfDim n / s by positivity) hh ht
    (fun t h x => scale_derivative (ht t h) z x) hm hb
    (fun _ h x => nearby_bound hn hs h.1 h.2 z x)
  simp only [id, ← mul_div_assoc, div_mul_eq_mul_div, integral_div] at he
  rw [← mul_div_assoc]
  exact he

lemma score_center (hn : 3 ≤ n) (hv : MemLp v (crit n) volume) (hs : 0 < s) (z : Space n)
    (j : Fin n) :
    HasDerivAt (fun t => score v (lineAt z j t) s)
      (criticalPower n * ∫ x, bubble z s x ^ (criticalPower n - 1) *
        translation z s j x * v x) 0 := by
  let I := {t | separation (lineAt z j t) s z s < 4}
  have hc : Continuous (fun t => separation (lineAt z j t) s z s) := by
    unfold separation squaredDistance lineAt
    fun_prop
  have hh : I ∈ 𝓝 (0 : ℝ) := hc.continuousAt (gt_mem_nhds (by
    simp [line_zero, separation, squaredDistance, hs.ne']
    norm_num))
  have hd (t : ℝ) (_ : t ∈ I) (x : Space n) :
      HasDerivAt (fun q => bubble (lineAt z j q) s x) (translation (lineAt z j t) s j x) t := by
    have he : HasDerivAt
      (fun r => bubble (lineAt (lineAt z j t) j r) s x) (translation (lineAt z j t) s j x) (t - t) := by
      rw [sub_self]; exact translation_deriv hs _ x j
    have hq := he.comp (h := fun q => q - t) t ((hasDerivAt_id' t).sub_const t)
    have heq (q) : lineAt (lineAt z j t) j (q - t) = lineAt z j q := by
      ext i
      simp only [lineAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simpa only [Function.comp_def, heq, mul_one] using hq
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he := score_deriv hn hv (lineAt z j) (fun _ => s) (fun t => translation (lineAt z j t) s j)
    (mul_pos (by linarith : 0 < (n : ℝ) - 2) hs) hh (fun _ _ => hs) hd
    (translation_weak hn hs _ j).1 (fun t _ x => by
      simpa only [Real.norm_eq_abs] using translation_bound hn hs (lineAt z j t) x j)
    (fun t h x => by
      rw [line_zero]
      exact nearby_center hn hs z _ x (le_of_lt h))
  rwa [line_zero] at he

def bestFit (v : Space n → ℝ) (z : Space n) (s c : ℝ) : Prop :=
  score v z s = 0 ∧
  IsLocalMax (fun t => score v z t + c * score (bubble z s) z t) s ∧
  ∀ j, IsLocalMax (fun t => score v (lineAt z j t) s +
    c * score (bubble z s) (lineAt z j t) s) 0

lemma bestFit.orthogonal (hn : 3 ≤ n) (hv : MemLp v (crit n) volume)
    (hs : 0 < s) {z : Space n} {c : ℝ} (h : bestFit v z s c) :
    orthogonalAt z s v := by
  have hp : 0 < criticalPower n := by linarith [power_gt_one hn]
  have hm : IsLocalMax (score (bubble z s) z) s := by
    filter_upwards [lt_mem_nhds hs] with t ht
    change overlap z t z s ≤ overlap z s z s
    rw [overlap_symm hn ht hs]
    exact overlap_max hn hs ht _ _
  refine ⟨h.1, ?_, fun j => ?_⟩
  · have he := score_scale hn (bubble_mem hn hs z) hs z
    have hh := (score_scale hn hv hs z).add (he.const_mul c)
    have ht := hh.deriv.symm.trans h.2.1.deriv_eq_zero
    rw [he.deriv.symm.trans hm.deriv_eq_zero, mul_zero, add_zero] at ht
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left hp.ne')).resolve_right hs.ne'
  · have hm' : IsLocalMax (fun t => score (bubble z s) (lineAt z j t) s) 0 := by
      refine Eventually.of_forall fun t => ?_
      change overlap (lineAt z j t) s z s ≤ overlap (lineAt z j 0) s z s
      rw [line_zero, overlap_symm hn hs hs]
      exact overlap_max hn hs hs _ _
    have he := score_center hn (bubble_mem hn hs z) hs z j
    have hh := (score_center hn hv hs z j).add (he.const_mul c)
    have ht := hh.deriv.symm.trans (h.2.2 j).deriv_eq_zero
    rw [he.deriv.symm.trans hm'.deriv_eq_zero, mul_zero, add_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left hp.ne'

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

open scoped InnerProductSpace
variable {u : Space n → ℝ} {g : Space n → Space n}

lemma score_distance (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (w : Fin m → Space n) (t c : Fin m → ℝ) (ht : ∀ i, 0 < t i)
    {s : ℝ} (hs : 0 < s) (z : Space n) :
    |score u z s - ∑ j, c j * overlap z s (w j) (t j)| ≤
      massRoot n * gradientNorm (g - profileGrad w t c) := by
  have hw := profile_weak hn w t c ht
  have hv := weak_sub hn hu hw
  have hb := bubble_weak hn hs z
  have h := abs_real_inner_le_norm (gradVector hb.2.1) (gradVector hv.2.1)
  rw [gradient_inner hb hv, weak_bubble_pair hn hv hs z, gradVector_norm, gradVector_norm,
    bubble_grad_norm hn hs] at h
  have hi (j) (_ : j ∈ Finset.univ) : Integrable (fun x =>
      c j * (bubble z s x ^ criticalPower n * bubble (w j) (t j) x)) volume :=
    (interaction_integrable hn hs z (bubble_mem hn (ht j) _)).const_mul _
  have he (x) : bubble z s x ^ criticalPower n * (u - profile w t c) x =
      bubble z s x ^ criticalPower n * u x -
      ∑ j, c j * (bubble z s x ^ criticalPower n * bubble (w j) (t j) x) := by
    simp only [profile, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [he] at h
  rw [integral_sub (interaction_integrable hn hs z hu.1) (integrable_finsetSum _ hi),
    integral_finsetSum _ hi] at h
  simp_rw [integral_const_mul] at h
  exact h

lemma fit_abstract {M E r : ℝ} (hM : 0 < M) (_hr : 0 < r) (hr' : r ≤ 1 / 2)
    (hE : E < r * M) {q c : ℝ} (hq : q ≤ M) (hc : 0 < c) (hc' : c ≤ 2)
    (hl : M ≤ c * q + E) (hu : c * M ≤ q + E) :
    |c - 1| < r ∧ M / 4 < q := by
  have h1 := mul_le_mul_of_nonneg_left hq hc.le
  have h2 : 0 < q := pos_of_mul_pos_right
    (by linarith [mul_le_mul_of_nonneg_right hr' hM.le] : 0 < c * q) hc.le
  constructor
  · rw [abs_lt]
    constructor <;> apply lt_of_mul_lt_mul_right _ hM.le <;> linarith
  · linarith [mul_le_mul_of_nonneg_right hc' h2.le, mul_le_mul_of_nonneg_right hr' hM.le]

lemma diagonal_trap (a b c : Fin m → ℝ) (i : Fin m) {B E y : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hc : ∀ j, 0 < c j) (hc' : ∀ j, c j ≤ 2)
    (ha' : ∀ j, i ≠ j → a j ≤ B) (hb' : ∀ j, i ≠ j → b j ≤ B)
    (hB : 0 < B) (h1 : |y - ∑ j, a j| ≤ E) (h2 : |y - ∑ j, c j * b j| ≤ E) :
    a i ≤ c i * b i + (2 * E + m * (2 * B)) ∧
    c i * b i ≤ a i + (2 * E + m * (2 * B)) := by
  have haux (f : Fin m → ℝ) (hf : ∀ j, 0 ≤ f j)
      (hg : ∀ j, i ≠ j → f j ≤ 2 * B) :
      f i ≤ ∑ j, f j ∧ ∑ j, f j ≤ f i + m * (2 * B) := by
    have h (j) : f j ≤ (if j = i then f i else 0) + 2 * B := by
      split
      · subst j; linarith
      · rw [zero_add]; exact hg j (Ne.symm ‹_›)
    exact ⟨Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i), by
      simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) fun j _ => h j⟩
  obtain ⟨h3, h4⟩ := haux a ha (fun j hj => by linarith [ha' j hj])
  obtain ⟨h5, h6⟩ := haux (fun j => c j * b j) (fun j => mul_nonneg (hc j).le (hb j))
    (fun j hj => mul_le_mul (hc' j) (hb' j hj) (hb j) (by norm_num))
  obtain ⟨h7, h8⟩ := abs_le.mp h1
  obtain ⟨h9, h10⟩ := abs_le.mp h2
  constructor <;> linarith

lemma fit_interior (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (z w : Fin m → Space n) (s t c : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hc : ∀ i, 0 < c i) (hc' : ∀ i, c i ≤ 2)
    {r B δ : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) (hB : 0 < B)
    (hδ : 2 * (massRoot n * δ) + m * (2 * B) < r * overlap (0 : Space n) 1 0 1)
    (hg : gradientError g z s ≤ δ) (hg' : gradientNorm (g - profileGrad w t c) ≤ δ)
    (h1 : ∀ i j, i ≠ j → overlap (z i) (s i) (z j) (s j) ≤ B)
    (h2 : ∀ i j, i ≠ j → overlap (z i) (s i) (w j) (t j) ≤ B)
    (h3 : ∀ i j, i ≠ j → overlap (w i) (t i) (w j) (t j) ≤ B) (i : Fin m) :
    |c i - 1| < r ∧ overlap (0 : Space n) 1 0 1 / 4 < overlap (z i) (s i) (w i) (t i) := by
  have hm : 0 ≤ massRoot n := Real.sqrt_nonneg _
  have he : gradientNorm (g - profileGrad z s (fun _ => 1)) ≤ δ := by
    have he : g - profileGrad z s (fun _ => 1) =
        fun x j => g x j - ∑ i, bubbleGradient (z i) (s i) x j := by
      ext x j
      simp [profileGrad]
    rw [he]
    exact hg
  have hh (x : Space n) (a : ℝ) (ha : 0 < a)
      (hx : ∀ j, i ≠ j → overlap x a (z j) (s j) ≤ B)
      (hy : ∀ j, i ≠ j → overlap x a (w j) (t j) ≤ B) :=
    diagonal_trap (fun j => overlap x a (z j) (s j)) (fun j => overlap x a (w j) (t j)) c i
      (fun j => (overlap_pos hn ha (hs j) _ _).le) (fun j => (overlap_pos hn ha (ht j) _ _).le)
      hc hc' hx hy hB (y := score u x a) (E := massRoot n * δ)
      (by
        have hh := (score_distance hn hu z s (fun _ => 1) hs ha x).trans (mul_le_mul_of_nonneg_left he hm)
        simpa only [one_mul] using hh)
      ((score_distance hn hu w t c ht ha x).trans (mul_le_mul_of_nonneg_left hg' hm))
  have hl := (hh _ _ (hs i) (h1 i) (h2 i)).1
  have ha (j) (h : i ≠ j) : overlap (w i) (t i) (z j) (s j) ≤ B := by
    rw [overlap_symm hn (ht i) (hs j)]
    exact h2 j i (Ne.symm h)
  have hhi := (hh _ _ (ht i) ha (h3 i)).2
  have hq := overlap_max hn (hs i) (ht i) (z i) (w i)
  rw [overlap_diag hn (hs i)] at hl hq
  rw [overlap_diag hn (ht i), overlap_symm hn (ht i) (hs i)] at hhi
  exact fit_abstract (overlap_pos hn one_pos one_pos _ _) hr hr' hδ hq (hc i) (hc' i) hl hhi

lemma separation_cut (hn : 3 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 2 < T ∧ ∀ (z w : Space n) (s t : ℝ), 0 < s → 0 < t →
      T ≤ separation z s w t → overlap z s w t < ε := by
  obtain ⟨_, C, _, hc, hC⟩ := overlap_comparable hn
  have ht := (tendsto_rpow_neg_atTop (half_pos hn)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨T, hT, hb⟩ := ((eventually_gt_atTop (2 : ℝ)).and
    (ht.eventually (gt_mem_nhds he))).exists
  refine ⟨T, hT, fun z w s t hs ht' h => ?_⟩
  exact ((hC _ _ _ _ hs ht').2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < T) h (neg_nonpos.mpr (half_pos hn).le))
    hc.le)).trans_lt hb

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

def BoxMinimum (n m : ℕ) : Prop :=
  ∀ T : ℝ, 2 < T →
  ∀ (u : Space n → ℝ) (g : Space n → Space n), HasWeakGradient u g →
  ∀ (z : Fin m → Space n) (s : Fin m → ℝ), (∀ i, 0 < s i) →
    ∃ (w : Fin m → Space n) (t c : Fin m → ℝ), (∀ i, 0 < t i) ∧
      (∀ i, separation (z i) (s i) (w i) (t i) ≤ T) ∧
      (∀ i, 1 / 2 ≤ c i) ∧ (∀ i, c i ≤ 2) ∧
      gradientNorm (g - profileGrad w t c) ≤ gradientError g z s ∧
      ∀ i, separation (z i) (s i) (w i) (t i) < T → 1 / 2 < c i → c i < 2 →
        bestFit (u - profile w t c) (w i) (t i) (c i)

lemma box_cross (hn : 3 ≤ n) (m : ℕ) {T B : ℝ} (hT : 2 < T) (hb : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d, 0 < d → d ≤ δ →
      ∀ (z w : Fin m → Space n) (s t : Fin m → ℝ), (∀ i, 0 < s i) → (∀ i, 0 < t i) →
      Interacting d z s → (∀ i, separation (z i) (s i) (w i) (t i) ≤ T) →
      (∀ i j, i ≠ j → overlap (z i) (s i) (z j) (s j) ≤ B) ∧
      (∀ i j, i ≠ j → overlap (z i) (s i) (w j) (t j) ≤ B) ∧
      (∀ i j, i ≠ j → overlap (w i) (t i) (w j) (t j) ≤ B) := by
  obtain ⟨L, hl, hL⟩ := separation_cut hn hb
  have h0 : 0 < T := by linarith
  have h1 : 0 < L := by linarith
  refine ⟨1 / ((4 * T) ^ 2 * L), by positivity, ?_⟩
  intro d hd hδ z w s t hs ht hi hw
  have hu (i j) (h : i ≠ j) : (4 * T) ^ 2 * L ≤ separation (z i) (s i) (z j) (s j) := by
    refine le_trans ?_ (sep_of_interacting hs hd hi h)
    rw [le_div_iff₀ hd, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hδ
  have hh : 4 * T * L ≤ (4 * T) ^ 2 * L := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) h1.le
  refine ⟨fun i j h => (hL _ _ _ _ (hs i) (hs j) ?_).le, fun i j h =>
    (hL _ _ _ _ (hs i) (ht j) ?_).le, fun i j h => (hL _ _ _ _ (ht i) (ht j) ?_).le⟩
  · exact (le_mul_of_one_le_left h1.le (by linarith : 1 ≤ 4 * T)).trans (hh.trans (hu i j h))
  · have hj := sep_move (hs j) (ht j) (hs i) (z i) (hw j)
    rw [sep_symm (z j) (z i), sep_symm (w j) (z i)] at hj
    exact le_of_mul_le_mul_left (hh.trans ((hu i j h).trans hj)) (by positivity)
  · exact le_of_mul_le_mul_left ((hu i j h).trans (sep_both hs ht hT hw i j)) (by positivity)

lemma select_of_box (hn : 3 ≤ n) (hm : 0 < m) (h : BoxMinimum n m) : SelectParameters n m := by
  intro r hr
  let M := overlap (0 : Space n) 1 0 1
  have hM : 0 < M := overlap_pos hn one_pos one_pos _ _
  have hR : 0 < massRoot n := Real.sqrt_pos.mpr hM
  obtain ⟨T, hT, hcut⟩ := separation_cut hn (show 0 < M / 4 by positivity)
  let a := min r (1 / 2)
  have ha : 0 < a := by unfold a; positivity
  let B := a * M / (8 * m)
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨δ, hd, hδ⟩ := box_cross hn m hT hb
  let d := min δ (min r (a * M / (8 * massRoot n)))
  have hd' : 0 < d := by unfold d; positivity
  have h1 : d ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : d ≤ a * M / (8 * massRoot n) := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : 2 * (massRoot n * d) + m * (2 * B) < a * M := by
    have he : m * (2 * B) = a * M / 4 := by unfold B; field_simp; norm_num
    rw [he]
    linarith only [(le_div_iff₀ (by positivity)).mp h2, mul_pos ha hM]
  refine ⟨d, T, hd', hT, ?_⟩
  intro u g hu z s hs hi hg
  obtain ⟨w, t, c, ht, hw, hc, hc', hv, ho⟩ := h T hT u g hu z s hs
  obtain ⟨hz, hx, hy⟩ := hδ d hd' (min_le_left _ _) z w s t hs ht hi hw
  have hh := fit_interior hn hu z w s t c hs ht (fun i => by linarith [hc i]) hc'
    ha (min_le_right _ _) hb h3 hg (hv.trans hg) hz hx hy
  refine ⟨w, t, c, ht, hw, fun i => (hh i).1.le.trans (min_le_left _ _),
    hv.trans (hg.trans h1), fun i => ?_⟩
  have hj : separation (z i) (s i) (w i) (t i) < T := by
    by_contra! he
    exact (hcut _ _ _ _ (hs i) (ht i) he).asymm (hh i).2
  have he := abs_lt.mp ((hh i).1.trans_le (min_le_right _ _))
  exact (ho i hj (by linarith) (by linarith)).orthogonal hn
    (weak_sub hn hu (profile_weak hn w t c ht)).1 (ht i)

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

open scoped InnerProductSpace
variable {s t T : ℝ} {z w : Space n}

abbrev FitParam (n : ℕ) := Space n × ℝ × ℝ

def fitDomain (z : Space n) (s T : ℝ) : Set (FitParam n) :=
  {p | 0 < p.2.1 ∧ separation z s p.1 p.2.1 ≤ T ∧ 1 / 2 ≤ p.2.2 ∧ p.2.2 ≤ 2}

lemma fit_base (hs : 0 < s) (hT : 2 < T) (z : Space n) :
    (z, s, (1 : ℝ)) ∈ fitDomain z s T := by
  refine ⟨hs, ?_, by norm_num, by norm_num⟩
  simpa [separation, squaredDistance, hs.ne', one_add_one_eq_two] using hT.le

lemma fit_compact (hs : 0 < s) (hT : 2 < T) (z : Space n) :
    IsCompact (fitDomain z s T) := by
  have h0 : 0 < T := by linarith
  let A := Set.Icc (fun j => z j - T / s) (fun j => z j + T / s)
  let B := Set.Icc (s / T) (T * s)
  let C := Set.Icc (1 / 2 : ℝ) 2
  let F (p : FitParam n) := s ^ 2 + p.2.1 ^ 2 + (s * p.2.1) ^ 2 * squaredDistance z p.1
  let G (p : FitParam n) := T * (s * p.2.1)
  have he (p : FitParam n) (hp : 0 < p.2.1) :
      separation z s p.1 p.2.1 ≤ T ↔ F p ≤ G p := by
    rw [← mul_le_mul_iff_right₀ (mul_pos hs hp)]
    have hid : s * p.2.1 * separation z s p.1 p.2.1 = F p := by
      unfold F separation
      field_simp
    unfold G
    rw [hid, mul_comm (s * p.2.1)]
  have heq : fitDomain z s T = (A ×ˢ (B ×ˢ C)) ∩ {p | F p ≤ G p} := by
    ext p
    constructor
    · rintro ⟨ht, hd, hc⟩
      have h1 := div_pos hs ht
      have h2 := div_pos ht hs
      have h3 := mul_nonneg (mul_pos hs ht).le (dist_sq_nonneg z p.1)
      unfold separation at hd
      have ht1 : s / T ≤ p.2.1 := (div_le_iff₀ h0).mpr (by
        linarith [(div_le_iff₀ ht).mp (show s / p.2.1 ≤ T by linarith)])
      have ht2 : p.2.1 ≤ T * s := (div_le_iff₀ hs).mp (by linarith)
      have hx (j) : |z j - p.1 j| ≤ T / s := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ T / s), sq_abs]
        apply le_of_mul_le_mul_left _ (by positivity : 0 < s * (s / T))
        rw [show s * (s / T) * (T / s) ^ 2 = T by field_simp]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left ht1 hs.le)
          (coord_sq_le z p.1 j) (sq_nonneg _) (mul_pos hs ht).le).trans (by linarith)
      exact ⟨⟨⟨fun j => by linarith [(abs_le.mp (hx j)).2],
        fun j => by linarith [(abs_le.mp (hx j)).1]⟩, ⟨ht1, ht2⟩, hc⟩, (he p ht).mp hd⟩
    · rintro ⟨⟨_, ⟨ht, _⟩, hc⟩, hd⟩
      have hp := (div_pos hs h0).trans_le ht
      exact ⟨hp, (he p hp).mpr hd, hc⟩
  rw [heq]
  have hA : IsCompact A := isCompact_Icc
  have hB : IsCompact B := isCompact_Icc
  have hC : IsCompact C := isCompact_Icc
  exact (hA.prod (hB.prod hC)).inter_right (isClosed_le
    (by unfold F squaredDistance; fun_prop) (by unfold G; fun_prop))

lemma sep_continuous (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    ContinuousAt (fun p : Space n × ℝ => separation z s p.1 p.2) (w, t) := by
  unfold separation squaredDistance
  fun_prop (disch := simp [hs.ne', ht.ne'])

lemma fit_interior_nhds (hs : 0 < s) (ht : 0 < t) (hd : separation z s w t < T)
    {c : ℝ} (hc : 1 / 2 < c) (hc' : c < 2) : fitDomain z s T ∈ 𝓝 (w, t, c) := by
  have h : ContinuousAt (fun p : FitParam n => separation z s p.1 p.2.1) (w, t, c) :=
    by
      unfold separation squaredDistance
      fun_prop (disch := simp [hs.ne', ht.ne'])
  have h1 : ContinuousAt (fun p : FitParam n => p.2.1) (w, t, c) := by fun_prop
  have h2 : ContinuousAt (fun p : FitParam n => p.2.2) (w, t, c) := by fun_prop
  filter_upwards [h1 (lt_mem_nhds ht), h (gt_mem_nhds hd), h2 (Ioo_mem_nhds hc hc')]
    with p hp he ha
  exact ⟨hp, le_of_lt he, ha.1.le, ha.2.le⟩

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

open scoped InnerProductSpace
variable {s t : ℝ} {z w : Space n} {u : Space n → ℝ} {g : Space n → Space n}

def bvec (hn : 3 ≤ n) (z : Space n) (s : ℝ) : GradSpace n :=
  if hs : 0 < s then gradVector (bubble_weak hn hs z).2.1 else 0

lemma bvec_pair (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (hu : HasWeakGradient u g) :
    ⟪bvec hn z s, gradVector hu.2.1⟫_ℝ = score u z s := by
  rw [bvec, dif_pos hs, gradient_inner (bubble_weak hn hs z) hu, weak_bubble_pair hn hu hs]
  rfl

lemma bvec_inner (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w : Space n) :
    ⟪bvec hn z s, bvec hn w t⟫_ℝ = overlap z s w t := by
  rw [bvec, bvec, dif_pos hs, dif_pos ht, gradient_inner (bubble_weak hn hs z)
    (bubble_weak hn ht w), overlap_gradient hn hs ht]

lemma bvec_sq (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    ‖bvec hn z s‖ ^ 2 = overlap (0 : Space n) 1 0 1 := by
  rw [← real_inner_self_eq_norm_sq, bvec_inner hn hs hs, overlap_diag hn hs]

lemma moving_bound_bubble (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (z w x : Space n)
    (h : separation z s w t ≤ 4) : bubble w t x ≤ 8 ^ halfDim n * bubble z s x := by
  have hd := denom_pos z s x
  have he := denom_pos w t x
  have hh := sep_lower ht hs x w z
  rw [sep_symm w z] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by norm_num : (0 : ℝ) ≤ 2)) he.le)
  have hu : t / denom w t x ≤ 8 * (s / denom z s x) := by
    field_simp at hb ⊢
    linarith
  have ha := Real.rpow_le_rpow (div_pos ht he).le hu (half_pos hn).le
  rw [Real.mul_rpow (by norm_num) (div_pos hs hd).le] at ha
  rw [bubble_repr, bubble_repr, mul_left_comm (8 ^ halfDim n)]
  exact mul_le_mul_of_nonneg_left ha (amp_pos hn).le

lemma moving_overlap (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    ContinuousAt (fun p : Space n × ℝ => overlap z s p.1 p.2) (z, s) := by
  let F (p : Space n × ℝ) (x : Space n) := bubble z s x ^ criticalPower n * bubble p.1 p.2 x
  have ht : ∀ᶠ p : Space n × ℝ in 𝓝 (z,s), 0 < p.2 :=
    continuousAt_snd (lt_mem_nhds hs)
  have hu : ∀ᶠ p : Space n × ℝ in 𝓝 (z,s), separation z s p.1 p.2 < 4 :=
    (sep_continuous hs hs z z) (gt_mem_nhds (by
      norm_num [separation, squaredDistance, hs.ne']))
  have hi := interaction_integrable hn hs z (bubble_mem hn hs z)
  apply continuousAt_of_dominated (F := F) _ _ (hi.const_mul (8 ^ halfDim n))
  · refine Eventually.of_forall fun x => ?_
    have hd := denom_pos z s x
    unfold F
    apply continuousAt_const.mul
    simp only [bubble_repr]
    have hc : ContinuousAt (fun p : Space n × ℝ => p.2 / denom p.1 p.2 x) (z,s) := by
      apply continuousAt_snd.div _ hd.ne'
      unfold denom squaredDistance
      fun_prop
    exact continuousAt_const.mul (hc.rpow_const (Or.inl (div_pos hs hd).ne'))
  · filter_upwards [ht] with p hp using (interaction_integrable hn hs z (bubble_mem hn hp p.1)).1
  · filter_upwards [ht, hu] with p hp hq
    refine Eventually.of_forall fun x => ?_
    have ha := bubble_pos hn hs z x
    have hb := bubble_pos hn hp p.1 x
    unfold F
    rw [Real.norm_of_nonneg (by positivity), mul_left_comm (8 ^ halfDim n)]
    exact mul_le_mul_of_nonneg_left (moving_bound_bubble hn hs hp _ _ _ hq.le) (by positivity)

lemma bvec_cont (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    ContinuousAt (fun p : Space n × ℝ => bvec hn p.1 p.2) (z,s) := by
  let M := overlap (0 : Space n) 1 0 1
  have h : ContinuousAt (fun p : Space n × ℝ => Real.sqrt
      (M - 2 * overlap z s p.1 p.2 + M)) (z,s) :=
    ((continuousAt_const.sub (continuousAt_const.mul (moving_overlap hn hs z))).add
      continuousAt_const).sqrt
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have he : Real.sqrt (M - 2 * overlap z s z s + M) = 0 := by
    rw [overlap_diag hn hs, show M - 2 * M + M = 0 by ring, Real.sqrt_zero]
  rw [← he]
  refine h.congr' ?_
  have ht : ∀ᶠ p : Space n × ℝ in 𝓝 (z,s), 0 < p.2 := continuousAt_snd (lt_mem_nhds hs)
  filter_upwards [ht] with p hp
  simp only [dist_comm (bvec hn p.1 p.2), dist_eq_norm]
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, bvec_sq hn hs, bvec_sq hn hp,
    bvec_inner hn hs hp]

lemma vector_congr {g h : Space n → Space n} (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hh : ∀ i, MemLp (fun x => h x i) 2 volume) (he : g = h) : gradVector hg = gradVector hh := by
  subst h
  rfl

lemma vector_profile (hn : 3 ≤ n) (z : Fin m → Space n) (s c : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) :
    gradVector (profile_weak hn z s c hs).2.1 = ∑ i, c i • bvec hn (z i) (s i) := by
  have he (I : Finset (Fin m)) :
      gradVector (weak_sum hn _ _ (fun i => weak_smul (bubble_weak hn (hs i) (z i)) (c i)) I).2.1 =
        ∑ i ∈ I, c i • bvec hn (z i) (s i) := by
    induction I using Finset.induction_on with
    | empty =>
      conv_rhs => rw [Finset.sum_empty]
      exact vector_congr _ (weak_zero n).2.1 (Finset.sum_empty)
    | insert i I hi ih =>
      conv_rhs => rw [Finset.sum_insert hi, ← ih, bvec, dif_pos (hs i)]
      exact vector_congr _ (weak_add hn (weak_smul (bubble_weak hn (hs i) (z i)) (c i))
        (weak_sum hn _ _ (fun j => weak_smul (bubble_weak hn (hs j) (z j)) (c j)) I)).2.1
          (Finset.sum_insert hi)
  exact he _

lemma vector_error (hn : 3 ≤ n) (hu : HasWeakGradient u g)
    (z : Fin m → Space n) (s c : Fin m → ℝ) (hs : ∀ i, 0 < s i) :
    gradVector (weak_sub hn hu (profile_weak hn z s c hs)).2.1 =
      gradVector hu.2.1 - ∑ i, c i • bvec hn (z i) (s i) := by
  rw [← vector_profile hn z s c hs]
  rfl

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

open scoped InnerProductSpace
variable {s t c : ℝ} {z w : Space n} {u : Space n → ℝ} {g : Space n → Space n}

def fitTerm (hn : 3 ≤ n) (p : FitParam n) := p.2.2 • bvec hn p.1 p.2.1

lemma fit_stationary (hn : 3 ≤ n) (hs : 0 < s) (hc : 0 < c) (hu : HasWeakGradient u g)
    (h : ∀ᶠ p in 𝓝 (z,s,c), ‖gradVector hu.2.1‖ ≤
      ‖gradVector hu.2.1 + c • bvec hn z s - fitTerm hn p‖) : bestFit u z s c := by
  let R := gradVector hu.2.1
  let A := bvec hn z s
  let P := R + c • A
  have ha : IsLocalMin (fun t : ℝ => ‖R‖ ^ 2 - 2 * t * ⟪A,R⟫_ℝ + t ^ 2 * ‖A‖ ^ 2) 0 := by
    have ht : ContinuousAt (fun t : ℝ => (z,s,c+t)) 0 := by fun_prop
    have hh : Tendsto (fun t : ℝ => (z,s,c+t)) (𝓝 0) (𝓝 (z,s,c)) := by
      simpa using ht.tendsto
    filter_upwards [hh.eventually h] with t ht'
    change ‖R‖ ≤ ‖R + c • A - (c+t) • A‖ at ht'
    rw [add_smul, add_comm (c • A) (t • A), add_sub_add_right_eq_sub] at ht'
    have he := pow_le_pow_left₀ (norm_nonneg _) ht' 2
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at he
    simpa only [mul_assoc, mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero] using he
  have h0 : ⟪A,R⟫_ℝ = 0 := by
    have hd := ((hasDerivAt_const (0 : ℝ) (‖R‖ ^ 2)).sub
      (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const ⟪A,R⟫_ℝ)).add
        (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (‖A‖ ^ 2))
    have he := hd.deriv.symm.trans ha.deriv_eq_zero
    norm_num at he
    linarith
  have hh (w : Space n) (t : ℝ) (ht : 0 < t)
      (he : ‖R‖ ≤ ‖P - c • bvec hn w t‖) :
      score u w t + c * score (bubble z s) w t ≤ score u z s + c * score (bubble z s) z s := by
    have he' : ‖P - c • A‖ ≤ ‖P - c • bvec hn w t‖ := by simpa [P] using he
    have hu' := pow_le_pow_left₀ (norm_nonneg _) he' 2
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm A, real_inner_comm (bvec hn w t)] at hu'
    have hx (y : Space n) (r : ℝ) (hr : 0 < r) :
        ⟪bvec hn y r, P⟫_ℝ = score u y r + c * score (bubble z s) y r := by
      rw [show P = gradVector hu.2.1 + c • bvec hn z s from rfl, inner_add_right,
        real_inner_smul_right, bvec_pair hn hr _ hu, bvec_inner hn hr hs]
      rfl
    unfold A at hu'
    rw [bvec_sq hn hs, bvec_sq hn ht, hx z s hs, hx w t ht] at hu'
    apply le_of_mul_le_mul_left _ hc
    linarith
  refine ⟨(bvec_pair hn hs z hu).symm.trans h0, ?_, fun j => ?_⟩
  · have ht : ContinuousAt (fun t : ℝ => (z,t,c)) s := by fun_prop
    filter_upwards [lt_mem_nhds hs, ht.tendsto.eventually h] with t ht' hp using hh z t ht' hp
  · have ht : ContinuousAt (fun t : ℝ => (lineAt z j t,s,c)) 0 := by unfold lineAt; fun_prop
    have ht' : Tendsto (fun t : ℝ => (lineAt z j t,s,c)) (𝓝 0) (𝓝 (z,s,c)) := by
      simpa only [line_zero] using ht.tendsto
    filter_upwards [ht'.eventually h] with t hp
    simp only [line_zero]
    exact hh _ s hs hp

lemma fit_changed (hn : 3 ≤ n) (X : GradSpace n) (p : Fin m → FitParam n) (i : Fin m)
    (a : FitParam n) :
    X - ∑ j, fitTerm hn (Function.update p i a j) =
      X - (∑ j, fitTerm hn (p j)) + fitTerm hn (p i) - fitTerm hn a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => fitTerm hn (p j)) (Finset.mem_univ i),
    Function.update_self]
  have he : ∑ j ∈ Finset.univ.erase i, fitTerm hn (Function.update p i a j) =
      ∑ j ∈ Finset.univ.erase i, fitTerm hn (p j) := by
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he]
  abel

lemma fit_exists (hn : 3 ≤ n) (X : GradSpace n) {T : ℝ} (hT : 2 < T)
    (z : Fin m → Space n) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ p : Fin m → FitParam n, (∀ i, p i ∈ fitDomain (z i) (s i) T) ∧
      ∀ q : Fin m → FitParam n, (∀ i, q i ∈ fitDomain (z i) (s i) T) →
        ‖X - ∑ j, fitTerm hn (p j)‖ ≤ ‖X - ∑ j, fitTerm hn (q j)‖ := by
  let K := Set.pi Set.univ fun i => fitDomain (z i) (s i) T
  let E := fun p : Fin m → FitParam n => ‖X - ∑ j, fitTerm hn (p j)‖
  have hk : IsCompact K := isCompact_univ_pi fun i => fit_compact (hs i) hT (z i)
  have hne : K.Nonempty := ⟨fun i => (z i, s i, 1), fun i _ => fit_base (hs i) hT _⟩
  have hc : ContinuousOn E K := by
    intro p hp
    have h1 (i) : ContinuousAt (fun q : Fin m → FitParam n => fitTerm hn (q i)) p := by
      have ht := (hp i (Set.mem_univ _)).1
      have hi := continuousAt_apply i p
      exact hi.snd.snd.smul ((bvec_cont hn ht (p i).1).comp (x := p)
        (f := fun q : Fin m → FitParam n => ((q i).1, (q i).2.1)) (hi.fst.prodMk hi.snd.fst))
    have h2 (I : Finset (Fin m)) :
        ContinuousAt (fun q : Fin m → FitParam n => ∑ j ∈ I, fitTerm hn (q j)) p := by
      induction I using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousAt_const
      | insert i I hi ih =>
        simp only [Finset.sum_insert hi]
        exact (h1 i).add ih
    exact ((continuousAt_const (y := X)).sub (h2 Finset.univ)).norm.continuousWithinAt
  obtain ⟨p, hp, hmin⟩ := hk.exists_isMinOn hne hc
  exact ⟨p, fun i => hp i (Set.mem_univ _), fun q hq => hmin (fun i _ => hq i)⟩

lemma box_minimum (hn : 3 ≤ n) (m : ℕ) : BoxMinimum n m := by
  intro T hT u g hu z s hs
  let X := gradVector hu.2.1
  obtain ⟨p, hp, hmin⟩ := fit_exists hn X hT z s hs
  let w := fun i => (p i).1
  let t := fun i => (p i).2.1
  let c := fun i => (p i).2.2
  have ht (i) : 0 < t i := (hp i).1
  have hv := weak_sub hn hu (profile_weak hn w t c ht)
  have he : gradVector hv.2.1 = X - ∑ j, fitTerm hn (p j) :=
    vector_error hn hu w t c ht
  refine ⟨w, t, c, ht, fun i => (hp i).2.1, fun i => (hp i).2.2.1,
    fun i => (hp i).2.2.2, ?_, ?_⟩
  · have h0 : gradientError g z s = gradientNorm (g - profileGrad z s (fun _ => 1)) := by
      unfold gradientError
      congr 1
      ext x j
      simp [profileGrad]
    rw [h0, ← gradVector_norm hv.2.1, he,
      ← gradVector_norm (weak_sub hn hu (profile_weak hn z s (fun _ => 1) hs)).2.1,
      vector_error hn hu z s (fun _ => 1) hs]
    exact hmin (fun i => (z i,s i,1)) (fun i => fit_base (hs i) hT _)
  · intro i hd hc hc'
    apply fit_stationary hn (ht i) (by linarith) hv
    filter_upwards [fit_interior_nhds (hs i) (ht i) hd hc hc'] with a ha
    have hq (j) : Function.update p i a j ∈ fitDomain (z j) (s j) T := by
      by_cases e : j = i
      · subst j; rw [Function.update_self]; exact ha
      rw [Function.update_of_ne e]
      exact hp j
    have hh := hmin _ hq
    rw [fit_changed] at hh
    rw [he]
    exact hh

lemma select_parameters (hn : 3 ≤ n) (hm : 0 < m) : SelectParameters n m :=
  select_of_box hn hm (box_minimum hn m)

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace OMA.S_arxiv_1905_08203

variable {n m : ℕ} {p : ℝ}

variable {s : ℝ}

def liftCoord (z : Space n) (s : ℝ) (i : Option (Fin n)) (x : Space n) : ℝ :=
  match i with
  | none => 1
  | some j => s * (x j - z j)

def stereo (z : Space n) (s : ℝ) (i : Option (Fin n)) (x : Space n) : ℝ :=
  2 * liftCoord z s i x / denom z s x - if i = none then 1 else 0

lemma stereo_sphere (z x : Space n) (s : ℝ) :
    ∑ i, stereo z s i x ^ 2 = 1 := by
  rw [Fintype.sum_option]
  have he (i : Fin n) : stereo z s (some i) x ^ 2 =
      (2 * s / denom z s x) ^ 2 * (x i - z i) ^ 2 := by
    simp [stereo, liftCoord]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  change stereo z s none x ^ 2 + (2 * s / denom z s x) ^ 2 * squaredDistance x z = _
  have hd := denom_pos z s x
  simp only [stereo, liftCoord, if_true]
  field_simp
  unfold denom
  ring

lemma stereo_abs (z x : Space n) (s : ℝ) (i : Option (Fin n)) :
    |stereo z s i x| ≤ 1 := by
  have h := (Finset.single_le_sum (f := fun j => stereo z s j x ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (stereo_sphere z x s)
  nlinarith [sq_abs (stereo z s i x)]

lemma stereo_smooth (z : Space n) (s : ℝ) (i : Option (Fin n)) :
    ContDiff ℝ ∞ (stereo z s i) := by
  have hl : ContDiff ℝ ∞ (liftCoord z s i) := by
    cases i with
    | none => exact contDiff_const
    | some j =>
      change ContDiff ℝ ∞ (fun x : Space n => s * (x j - z j))
      fun_prop
  exact ((contDiff_const.mul hl).div (denom_smooth z s) (fun x => (denom_pos z s x).ne')).sub
    contDiff_const

lemma stereo_deriv (z x : Space n) (s : ℝ) (i : Option (Fin n)) (j : Fin n) :
    coordD j (stereo z s i) x = 2 * s / denom z s x *
      ((if i = some j then 1 else 0) - liftCoord z s i x * (2 * s / denom z s x * (x j - z j))) := by
  have hl : HasDerivAt (fun t => liftCoord z s i (lineAt x j t))
      (s * if i = some j then 1 else 0) 0 := by
    cases i with
    | none => simp [liftCoord, hasDerivAt_const]
    | some k =>
      simpa [lineAt, liftCoord, axis, eq_comm] using!
        (((((hasDerivAt_id' (0 : ℝ)).mul_const (axis j k)).const_add (x k)).sub_const
          (z k)).const_mul s)
  have hd := denom_pos z s x
  have h := (((hl.const_mul 2).fun_div (denom_deriv x z s j)
    (by rw [line_zero]; exact hd.ne')).sub_const (if i = none then 1 else 0))
  have he := (along_axis ((stereo_smooth z s i).differentiable (by simp) x) j).unique h
  rw [coordD, he, line_zero]
  field_simp

lemma stereo_dot (z x : Space n) (s : ℝ) (a b : Option (Fin n)) :
    (∑ j, coordD j (stereo z s a) x * coordD j (stereo z s b) x) =
      (2 * s / denom z s x) ^ 2 *
        ((if a = b then 1 else 0) - stereo z s a x * stereo z s b x) := by
  let H (a : Option (Fin n)) (j : Fin n) : ℝ := if a = some j then 1 else 0
  let e (a : Option (Fin n)) : ℝ := if a = none then 1 else 0
  let V := fun i => liftCoord z s i x
  let R := 2 * s / denom z s x
  have h1 : ∑ j, H a j * H b j = (if a = b then 1 else 0) - e a * e b := by
    cases a <;> cases b <;> simp [H, e, eq_comm]
  have h2 (i) : s * ∑ j, H i j * (x j - z j) = V i - e i := by
    cases i <;> simp [H, V, liftCoord, e]
  have he (j) : coordD j (stereo z s a) x * coordD j (stereo z s b) x =
      R ^ 2 * (H a j * H b j - R * V b * (H a j * (x j - z j)) -
        R * V a * (H b j * (x j - z j)) + R ^ 2 * V a * V b * (x j - z j) ^ 2) := by
    rw [stereo_deriv, stereo_deriv]
    unfold H R V
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h1]
  congr 1
  have h3 (i k) : R * V k * (∑ j, H i j * (x j - z j)) =
      2 / denom z s x * V k * (V i - e i) := by
    rw [← h2 i]
    unfold R
    ring
  rw [h3, h3]
  change _ + R ^ 2 * V a * V b * squaredDistance x z =
    _ - (2 * V a / denom z s x - e a) * (2 * V b / denom z s x - e b)
  have hd := denom_pos z s x
  unfold R
  field_simp
  unfold denom
  ring

end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace
noncomputable section
namespace OMA.S_arxiv_1905_08203
namespace Modes

variable {n k : ℕ} {s : ℝ} {z : Space n} {p q : Space n → ℝ}

abbrev Letter (n : ℕ) := Option (Fin n)

def pull (z : Space n) (s : ℝ) : (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ) where
  toFun f x := f (s • (x - z))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def B (z : Space n) (s : ℝ) : (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ) where
  toFun f := bubble z s * pull z s f
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by ext; simp [pull]; ring

lemma B_apply (z x : Space n) (s : ℝ) (p : Space n → ℝ) :
    B z s p x = bubble z s x * p (s • (x - z)) := rfl

def letter (a : Letter n) := stereo (0 : Space n) 1 a

lemma pull_letter (z : Space n) (s : ℝ) (a : Letter n) :
    pull z s (letter a) = stereo z s a := by
  ext x
  have hd : denom (0 : Space n) 1 (s • (x - z)) = denom z s x := by
    simp [denom, squaredDistance, mul_pow, Finset.mul_sum]
  change stereo 0 1 a _ = _
  rw [stereo, hd, stereo]
  cases a <;> simp [liftCoord]

def word : List (Letter n) → Space n → ℝ
  | [] => 1
  | a :: w => letter a * word w

lemma word_bound (w : List (Letter n)) (x : Space n) : |word w x| ≤ 1 := by
  induction w with
  | nil => simp [word]
  | cons a w ih =>
    rw [word, Pi.mul_apply, abs_mul]
    exact mul_le_one₀ (stereo_abs _ _ _ _) (abs_nonneg _) ih

lemma pull_cons (z : Space n) (s : ℝ) (a : Letter n) (w : List (Letter n)) :
    pull z s (word (a :: w)) = stereo z s a * pull z s (word w) := by
  rw [← pull_letter]
  rfl

lemma B_cons (z : Space n) (s : ℝ) (a : Letter n) (w : List (Letter n)) :
    B z s (word (a :: w)) = stereo z s a * B z s (word w) := by
  change bubble z s * pull z s (word (a :: w)) = _
  rw [pull_cons, mul_left_comm]
  rfl

lemma B_nil (z : Space n) (s : ℝ) : B z s (word []) = bubble z s := mul_one _

def W (n k : ℕ) := Submodule.span ℝ {p | ∃ w : List (Letter n), w.length < k ∧ p = word w}

lemma word_mem (w : List (Letter n)) (h : w.length < k) : word w ∈ W n k :=
  Submodule.subset_span ⟨w, h, rfl⟩

lemma mono {l : ℕ} (h : k ≤ l) : W n k ≤ W n l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  exact word_mem w (hw.trans_le h)

lemma finiteW (n k : ℕ) : FiniteDimensional ℝ (W n k) := by
  apply Module.Finite.span_of_finite
  let f (i : Fin k) (a : Fin i.val → Letter n) := word (List.ofFn a)
  refine (Set.finite_iUnion (fun i => Set.finite_range (f i))).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact Set.mem_iUnion.mpr ⟨⟨w.length, hw⟩, w.get, by simp [f]⟩

lemma prepend (a : Letter n) (hp : p ∈ W n k) : letter a * p ∈ W n (k+1) := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, hw, rfl⟩ := hf
    exact word_mem (a :: w) (Nat.succ_lt_succ hw)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => rw [mul_add]; exact Submodule.add_mem _ ih jh
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih

lemma bounded (hp : p ∈ W n k) : ∃ C : ℝ, ∀ x, |p x| ≤ C := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, _, rfl⟩ := hf
    exact ⟨1, word_bound w⟩
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ ih jh =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := jh
    exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  | smul c f _ ih =>
    obtain ⟨C,hC⟩ := ih
    exact ⟨|c| * C, fun x => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)⟩

lemma coord_mul (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (i : Fin n) :
    coordD i (p * q) = coordD i p * q + p * coordD i q := by
  ext x
  unfold coordD partialDeriv
  rw [fderiv_mul (hp.differentiable (by simp) x) (hq.differentiable (by simp) x)]
  simp
  ring

lemma coord_add (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (i : Fin n) :
    coordD i (p + q) = coordD i p + coordD i q := by
  ext x
  unfold coordD partialDeriv
  rw [fderiv_add (hp.differentiable (by simp) x) (hq.differentiable (by simp) x)]
  rfl

lemma coord_scale (hp : ContDiff ℝ ∞ p) (c : ℝ) (i : Fin n) :
    coordD i (c • p) = c • coordD i p := by
  ext x
  unfold coordD partialDeriv
  rw [fderiv_const_smul (hp.differentiable (by simp) x)]
  rfl

lemma lap_add (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    lap (p + q) = lap p + lap q := by
  ext x
  simp only [lap, coord_add hp hq, coord_add (coord_smooth hp _) (coord_smooth hq _),
    Pi.add_apply, Finset.sum_add_distrib]

lemma lap_scale (hp : ContDiff ℝ ∞ p) (c : ℝ) : lap (c • p) = c • lap p := by
  ext x
  simp only [lap, coord_scale hp, coord_scale (coord_smooth hp _), Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]

def cross (p q : Space n → ℝ) (x : Space n) :=
  ∑ i, coordD i p x * coordD i q x

lemma cross_mul (p : Space n → ℝ) {r : Space n → ℝ}
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (x : Space n) :
    cross p (q*r) x = cross p q x * r x + q x * cross p r x := by
  simp only [cross, coord_mul hq hr, Pi.add_apply, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma lap_mul (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : Space n) :
    lap (p*q) x = lap p x * q x + p x * lap q x + 2 * cross p q x := by
  simp only [lap, cross, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ContDiff ℝ ∞ (coordD i p * q) := (coord_smooth hp i).mul hq
  have h2 : ContDiff ℝ ∞ (p * coordD i q) := hp.mul (coord_smooth hq i)
  rw [coord_mul hp hq, coord_add h1 h2, coord_mul (coord_smooth hp i) hq,
    coord_mul hp (coord_smooth hq i)]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

end Modes
end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace
noncomputable section
namespace OMA.S_arxiv_1905_08203
namespace Modes

variable {n k : ℕ} {s : ℝ} {z : Space n} {p q : Space n → ℝ}

lemma pull_smooth (z : Space n) (s : ℝ) (w : List (Letter n)) :
    ContDiff ℝ ∞ (pull z s (word w)) := by
  induction w with
  | nil => exact contDiff_const
  | cons a w ih => rw [pull_cons]; exact (stereo_smooth _ _ _).mul ih

lemma regular_word (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (w : List (Letter n)) :
    ContDiff ℝ ∞ (B z s (word w)) ∧
    HasWeakGradient (B z s (word w)) (partialDeriv (B z s (word w))) := by
  induction w with
  | nil =>
    rw [B_nil, bubble_partial hs]
    exact ⟨bubble_smooth hs z, bubble_weak hn hs z⟩
  | cons a w ih =>
    rw [B_cons]
    have ha := stereo_smooth z s a
    have hd := ha.mul ih.1
    refine ⟨hd, ih.2.1.norm.mono' hd.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_), fun i => ?_,
      fun _ hφ i => parts_test (hd.of_le (by simp)) hφ i⟩
    · rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (stereo_abs _ _ _ _)
    have hm : MemLp (coordD i (stereo z s a) * B z s (word w)) 2 volume := by
      refine ((core_ltwo hn hs z).const_smul (2*s)).mono'
        ((coord_smooth ha i).continuous.mul ih.1.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have h := Finset.single_le_sum
        (f := fun j => coordD j (stereo z s a) x * coordD j (stereo z s a) x)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      rw [stereo_dot, if_pos rfl] at h
      have hh := denom_pos z s x
      have ht : |coordD i (stereo z s a) x| ≤ 2*s / denom z s x := by
        have : 0 < 2*s / denom z s x := by positivity
        nlinarith [sq_abs (coordD i (stereo z s a) x),
          sq_nonneg (2*s / denom z s x * stereo z s a x)]
      rw [Real.norm_eq_abs, Pi.mul_apply, B_apply, abs_mul, abs_mul,
        abs_of_pos (bubble_pos hn hs z x), Pi.smul_apply, smul_eq_mul, core]
      exact (mul_le_mul ht (mul_le_of_le_one_right (bubble_pos hn hs z x).le
        (word_bound w (s • (x-z)))) (mul_nonneg (bubble_pos hn hs z x).le (abs_nonneg _)) (by positivity)).trans_eq (by ring)
    have hm' : MemLp (stereo z s a * coordD i (B z s (word w))) 2 volume := by
      refine (ih.2.2.1 i).norm.mono' (ha.continuous.mul
        (coord_smooth ih.1 i).continuous).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (stereo_abs _ _ _ _)
    change MemLp (coordD i _) 2 volume
    rw [coord_mul ha ih.1]
    exact hm.add hm'

lemma regular (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (hp : p ∈ W n k) :
    ContDiff ℝ ∞ (B z s p) ∧ HasWeakGradient (B z s p) (partialDeriv (B z s p)) := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, _, rfl⟩ := hf
    exact regular_word hn hs z w
  | zero =>
    rw [map_zero, show partialDeriv (0 : Space n → ℝ) = 0 by ext; simp [partialDeriv]]
    exact ⟨contDiff_const, weak_zero n⟩
  | add f g _ _ ih jh =>
    rw [map_add]
    refine ⟨ih.1.add jh.1, ?_⟩
    rw [show partialDeriv (B z s f + B z s g) = partialDeriv (B z s f) +
      partialDeriv (B z s g) from funext fun x => funext fun i =>
        congrFun (coord_add ih.1 jh.1 i) x]
    exact weak_add hn ih.2 jh.2
  | smul c f _ ih =>
    rw [map_smul]
    refine ⟨ih.1.const_smul c, ?_⟩
    rw [show partialDeriv (c • B z s f) = c • partialDeriv (B z s f) from
      funext fun x => funext fun i => congrFun (coord_scale ih.1 c i) x]
    exact weak_smul ih.2 c

def factor (n : ℕ) : ℝ := 4 / ((n : ℝ) * (n - 2))

lemma metric_factor (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) :
    (2 * s / denom z s x)^2 = factor n * bubble z s x ^ (criticalPower n - 1) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < (n : ℝ) - 2 := by linarith
  have hb := bubble_pos hn hs z x
  rw [Real.rpow_sub_one hb.ne', bubble_power hn hs, factor]
  field_simp
  ring

lemma cross_lower (z : Space n) (s : ℝ) (a : Letter n) (w : List (Letter n)) :
    ∃ t ∈ W n w.length, ∀ x, cross (stereo z s a) (pull z s (word w)) x =
      (2 * s / denom z s x)^2 * (pull z s t x -
        w.length * stereo z s a x * pull z s (word w) x) := by
  induction w with
  | nil =>
    refine ⟨0, Submodule.zero_mem _, fun x => ?_⟩
    have he : pull z s (word []) = 1 := rfl
    simp [he, cross, coordD, partialDeriv, Pi.one_def]
  | cons b w ih =>
    obtain ⟨t, ht, he⟩ := ih
    let c : ℝ := if a = b then 1 else 0
    refine ⟨c • word w + letter b * t, Submodule.add_mem _
      (Submodule.smul_mem _ _ (word_mem w (Nat.lt_succ_self _))) (prepend b ht), fun x => ?_⟩
    have hx : pull z s (letter b * t) = stereo z s b * pull z s t := by
      rw [← pull_letter]; rfl
    rw [pull_cons, cross_mul _ (stereo_smooth _ _ _) (pull_smooth _ _ _), he,
      show cross (stereo z s a) (stereo z s b) x = _ from stereo_dot z x s a b,
      map_add, map_smul, hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
      Pi.mul_apply, List.length_cons, Nat.cast_add, Nat.cast_one]
    unfold c
    ring

lemma first_mode (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (a : Letter n) :
    ∃ (c : ℝ) (f : Space n → ℝ), stereo z s a * bubble z s = c • f ∧
      Eigenfunction z s (criticalPower n) f ∧
      ∀ u, orthogonalAt z s u →
        (∫ x, bubble z s x ^ (criticalPower n - 1) * f x * u x) = 0 := by
  have hd := half_pos hn
  cases a with
  | none =>
    refine ⟨(halfDim n)⁻¹, scaleMode z s, ?_, scale_eigen hn hs z, fun _ h => h.2.1⟩
    ext x
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, stereo, liftCoord, if_true, scaleMode]
    field_simp
  | some i =>
    refine ⟨(halfDim n * s)⁻¹, translation z s i, ?_, translation_eigen hn hs z i,
      fun _ h => h.2.2 i⟩
    ext x
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, stereo, liftCoord, reduceCtorEq,
      if_false, translation_eq hs, bubbleGradient, sub_zero]
    unfold halfDim at *
    change _ / denom z s x * _ = _ * -(_ / denom z s x)
    have : 0 < (n : ℝ) - 2 := by linarith
    field_simp

lemma base_lap (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) :
    lap (bubble z s) x = -(bubble z s x ^ (criticalPower n - 1) * bubble z s x) := by
  rw [Real.rpow_sub_one (bubble_pos hn hs z x).ne',
    div_mul_cancel₀ _ (bubble_pos hn hs z x).ne']
  have he (i : Fin n) : coordD i (bubble z s) = fun y => bubbleGradient z s y i := by
    ext y; rw [coordD, bubble_partial hs]
  simp only [lap, he]
  exact bubble_laplacian hn hs z x

lemma letter_lap (hn : 3 ≤ n) (hs : 0 < s) (z x : Space n) (a : Letter n) :
    lap (stereo z s a) x * bubble z s x + 2 * cross (stereo z s a) (bubble z s) x =
    (1 - criticalPower n) * bubble z s x ^ (criticalPower n - 1) *
      stereo z s a x * bubble z s x := by
  obtain ⟨c, f, he, hf, _⟩ := first_mode hn hs z a
  have h : lap (stereo z s a * bubble z s) x = -(criticalPower n *
      bubble z s x ^ (criticalPower n - 1) * (stereo z s a * bubble z s) x) := by
    rw [he, lap_scale hf.1, Pi.smul_apply, smul_eq_mul, hf.2.2, Pi.smul_apply, smul_eq_mul]
    ring
  rw [lap_mul (stereo_smooth _ _ _) (bubble_smooth hs z), base_lap hn hs, Pi.mul_apply] at h
  linear_combination h

lemma step_eigen (hn : 3 ≤ n) (k : ℕ) : modeEigenvalue n (k+1) =
    modeEigenvalue n k + criticalPower n - 1 + 2 * factor n * k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 < (n : ℝ) - 2 := by linarith
  unfold modeEigenvalue criticalPower factor
  push_cast
  field_simp
  ring

def Eqn (z : Space n) (s L : ℝ) (p q : Space n → ℝ) : Prop :=
  ∀ x, lap (B z s p) x + L * bubble z s x ^ (criticalPower n - 1) * B z s p x =
    bubble z s x ^ (criticalPower n - 1) * B z s q x

set_option maxHeartbeats 800000 in
lemma triangular_word (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (w : List (Letter n)) :
    ∃ q ∈ W n w.length, Eqn z s (modeEigenvalue n w.length) (word w) q := by
  induction w with
  | nil =>
    refine ⟨0, Submodule.zero_mem _, fun x => ?_⟩
    rw [B_nil, base_lap hn hs, List.length_nil, mode_zero hn, map_zero, Pi.zero_apply]
    ring
  | cons a w ih =>
    obtain ⟨q,hq,he⟩ := ih
    obtain ⟨t,ht,hc⟩ := cross_lower z s a w
    refine ⟨letter a * q + (2 * factor n) • t,
      Submodule.add_mem _ (prepend a hq) (Submodule.smul_mem _ _ (mono (Nat.le_succ _) ht)),
      fun x => ?_⟩
    have hx : B z s (letter a * q) = stereo z s a * B z s q := by
      rw [← pull_letter]
      change bubble z s * (pull z s (letter a) * pull z s q) = _
      rw [mul_left_comm]
      rfl
    have h := he x
    have h1 := letter_lap hn hs z x a
    rw [B_cons, lap_mul (stereo_smooth _ _ _) (regular_word hn hs z w).1, List.length_cons,
      step_eigen hn, map_add, map_smul, hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.mul_apply, Pi.mul_apply]
    change lap _ x * (bubble z s * pull z s (word w)) x + _ +
      2 * cross _ (bubble z s * pull z s (word w)) x + _ = _
    rw [cross_mul _ (bubble_smooth hs z) (pull_smooth _ _ _), hc, metric_factor hn hs,
      Pi.mul_apply]
    simp only [show ∀ r : Space n → ℝ, B z s r x = bubble z s x * pull z s r x from
      fun _ => rfl] at h ⊢
    linear_combination stereo z s a x * h + pull z s (word w) x * h1

lemma triangular (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (hp : p ∈ W n (k+1)) :
    ∃ q ∈ W n k, Eqn z s (modeEigenvalue n k) p q := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w,hw,rfl⟩ := hf
    obtain ⟨r,hr,he⟩ := triangular_word hn hs z w
    by_cases h : w.length = k
    · rw [← h]
      exact ⟨r,hr,he⟩
    refine ⟨r + (modeEigenvalue n k - modeEigenvalue n w.length) • word w,
      Submodule.add_mem _ (mono (by omega) hr) (Submodule.smul_mem _ _ (word_mem _ (by omega))),
      fun x => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination he x
  | zero =>
    refine ⟨0, Submodule.zero_mem _, fun x => ?_⟩
    have hz (i : Fin n) : coordD i (0 : Space n → ℝ) = 0 := by ext; simp [coordD, partialDeriv]
    simp [lap, hz]
  | add f g hf hg ih jh =>
    obtain ⟨r,hr,he⟩ := ih
    obtain ⟨t,ht,hj⟩ := jh
    refine ⟨r+t, Submodule.add_mem _ hr ht, fun x => ?_⟩
    rw [map_add, map_add, lap_add (regular hn hs z hf).1 (regular hn hs z hg).1,
      Pi.add_apply, Pi.add_apply, Pi.add_apply]
    linear_combination he x + hj x
  | smul c f hf ih =>
    obtain ⟨r,hr,he⟩ := ih
    refine ⟨c • r, Submodule.smul_mem _ _ hr, fun x => ?_⟩
    rw [map_smul, map_smul, lap_scale (regular hn hs z hf).1]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * he x

end Modes
end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace
noncomputable section
namespace OMA.S_arxiv_1905_08203
namespace Modes

variable {n k : ℕ} {s : ℝ} {z : Space n} {p q : Space n → ℝ}

abbrev H (n : ℕ) := Lp ℝ 2 (volume : Measure (Space n))

variable (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)

def vec (hp : MemLp p (crit n) volume) : H n := (weighted_mem hn hs z hp).toLp _

lemma vec_add (hp : MemLp p (crit n) volume) (hq : MemLp q (crit n) volume) :
    vec hn hs z (hp.add hq) = vec hn hs z hp + vec hn hs z hq := by
  unfold vec
  rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
  exact Eventually.of_forall fun x => by simp [weighted, mul_add]

lemma vec_smul (hp : MemLp p (crit n) volume) (c : ℝ) :
    vec hn hs z (hp.const_smul c) = c • vec hn hs z hp := by
  unfold vec
  rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
  exact Eventually.of_forall fun x => by simp [weighted]; ring

lemma vec_zero : vec hn hs z (p := 0) MemLp.zero = 0 := by
  simpa using (vec_smul hn hs z (p := 0) MemLp.zero 0)

def V (hp : p ∈ W n k) := vec hn hs z (regular hn hs z hp).2.1

lemma V_add (hp : p ∈ W n k) (hq : q ∈ W n k) :
    V hn hs z (Submodule.add_mem _ hp hq) = V hn hs z hp + V hn hs z hq := by
  unfold V
  apply Eq.trans _ (vec_add hn hs z (regular hn hs z hp).2.1 (regular hn hs z hq).2.1)
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [map_add])

lemma V_smul (hp : p ∈ W n k) (c : ℝ) :
    V hn hs z (Submodule.smul_mem _ c hp) = c • V hn hs z hp := by
  unfold V
  apply Eq.trans _ (vec_smul hn hs z (regular hn hs z hp).2.1 c)
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [map_smul])

def linearV (k : ℕ) : W n k →ₗ[ℝ] H n where
  toFun p := V hn hs z p.property
  map_add' p q := V_add hn hs z p.property q.property
  map_smul' c p := V_smul hn hs z p.property c

lemma vec_inj (hp : MemLp p (crit n) volume) (hq : MemLp q (crit n) volume)
    (h1 : Continuous p) (h2 : Continuous q) (he : vec hn hs z hp = vec hn hs z hq) :
    p = q := by
  apply (h1.ae_eq_iff_eq (μ := volume) h2).mp
  unfold vec at he
  rw [MemLp.toLp_eq_toLp_iff] at he
  filter_upwards [he] with x hx
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr
    (Real.rpow_pos_of_pos (bubble_pos hn hs z x) (criticalPower n - 1))).ne' hx

lemma V_zero (hp : p ∈ W n k) (he : V hn hs z hp = 0) : B z s p = 0 :=
  vec_inj hn hs z (regular hn hs z hp).2.1 MemLp.zero (regular hn hs z hp).1.continuous
    continuous_const (he.trans (vec_zero hn hs z).symm)

lemma injective_std (k : ℕ) : Function.Injective (linearV hn one_pos 0 k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p he
  have h := V_zero hn one_pos 0 p.property he
  apply Subtype.ext
  ext x
  have hx := congrFun h x
  rw [B_apply, sub_zero, one_smul, Pi.zero_apply] at hx
  exact (mul_eq_zero.mp hx).resolve_left (bubble_pos hn one_pos 0 x).ne'

lemma V_norm (hp : p ∈ W n k) : ‖V hn hs z hp‖ = ‖V hn one_pos 0 hp‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  unfold V vec
  rw [weighted_inner hn hs z (regular hn hs z hp).2 (regular hn hs z hp).2,
    weighted_inner hn one_pos 0 (regular hn one_pos 0 hp).2 (regular hn one_pos 0 hp).2]
  conv_rhs => rw [← scale_mass hs z]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : ((n : ℝ) - 2) / 2 * criticalPower n + ((n : ℝ) - 2) / 2 = n := by
    have : 0 < (n : ℝ) - 2 := by linarith
    unfold criticalPower
    field_simp
    ring
  have hh : s ^ n = s ^ (((n : ℝ) - 2) / 2 * criticalPower n) * s ^ (((n : ℝ) - 2) / 2) := by
    rw [← Real.rpow_add hs, he, Real.rpow_natCast]
  have a := bubble_pos hn hs z x
  have b := bubble_pos hn one_pos 0 (s • (x - z))
  rw [B_apply, B_apply, sub_zero, one_smul, Real.rpow_sub_one a.ne', Real.rpow_sub_one b.ne',
    ← mul_assoc (_ / _) (bubble z s x), div_mul_cancel₀ _ a.ne',
    ← mul_assoc (_ / _) (bubble 0 1 _), div_mul_cancel₀ _ b.ne',
    bubble_rescale hs z x, Real.mul_rpow (by positivity) b.le, ← Real.rpow_mul hs.le, hh]
  ring

open scoped BoundedContinuousFunction

def asBounded (hn : 3 ≤ n) (k : ℕ) : W n k →ₗ[ℝ] (Space n →ᵇ ℝ) where
  toFun p := ⟨⟨p.val, by
    have h := p.property
    change Continuous p.val
    have hc := (regular hn one_pos 0 h).1.continuous.div
      (bubble_smooth one_pos 0).continuous (fun x => (bubble_pos hn one_pos 0 x).ne')
    have he : B 0 1 p.val / bubble 0 1 = p.val := by
      ext x
      simp [B_apply, (bubble_pos hn one_pos 0 x).ne']
    rwa [he] at hc⟩, by
      obtain ⟨C,hC⟩ := bounded p.property
      exact ⟨C + C, fun x y => (dist_le_norm_add_norm _ _).trans
        (add_le_add (hC x) (hC y))⟩⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

lemma uniform (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (z : Space n) (s : ℝ) (hs : 0 < s)
    (p : Space n → ℝ) (hp : p ∈ W n k) (x : Space n),
    |B z s p x| ≤ C * ‖V hn hs z hp‖ * bubble z s x := by
  let := finiteW n k
  let e := LinearEquiv.ofInjective (linearV hn one_pos 0 k) (injective_std hn k)
  let F := ((asBounded hn k).comp e.symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖F‖ + 1, by positivity, fun z s hs p hp x => ?_⟩
  let r : W n k := ⟨p,hp⟩
  have he : F (e r) = asBounded hn k r := by
    change asBounded hn k (e.symm (e r)) = _
    rw [e.symm_apply_apply]
  have h := ((F (e r)).norm_coe_le_norm (s • (x - z))).trans (F.le_opNorm (e r))
  rw [he] at h
  rw [B_apply, abs_mul, abs_of_pos (bubble_pos hn hs z x), mul_comm, V_norm hn hs z hp]
  exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))) (bubble_pos hn hs z x).le

variable {l : ℕ} {L : ℝ}
lemma pairing (hp : p ∈ W n k) (hq : q ∈ W n l) (he : Eqn z s L p q)
    {u : Space n → ℝ} {g : Space n → Space n} (hu : HasWeakGradient u g) :
    ⟪gradVector (regular hn hs z hp).2.2.1, gradVector hu.2.1⟫_ℝ =
      L * ⟪V hn hs z hp, vec hn hs z hu.1⟫_ℝ - ⟪V hn hs z hq, vec hn hs z hu.1⟫_ℝ := by
  have a := regular hn hs z hp
  have b := regular hn hs z hq
  have := dual_holder hn
  have h1 := (weighted_source hn hs z a.2.1).const_smul L
  have h2 := weighted_source hn hs z b.2.1
  have hh : (fun x => -lap (B z s p) x) =
      L • (fun x => bubble z s x ^ (criticalPower n - 1) * B z s p x) -
      (fun x => bubble z s x ^ (criticalPower n - 1) * B z s q x) := by
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(he x)
  have hm : MemLp (fun x => -lap (B z s p) x) (dualCrit n) volume := hh.symm ▸ h1.sub h2
  have hu' : MemLp u (crit n) volume := hu.1
  unfold V vec
  rw [gradient_inner a.2 hu, lap_pair hn a.1 a.2 hu hm,
    weighted_inner hn hs z a.2 hu, weighted_inner hn hs z b.2 hu]
  simp_rw [show ∀ x, -lap (B z s p) x = _ from congrFun hh, Pi.sub_apply, sub_mul]
  have hi : Integrable (fun x => (L • fun t => bubble z s t ^ (criticalPower n - 1) *
      B z s p t) x * u x) volume := h1.integrable_mul hu'
  have hj : Integrable (fun x => bubble z s x ^ (criticalPower n - 1) *
      B z s q x * u x) volume := h2.integrable_mul hu'
  rw [integral_sub hi hj]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

lemma layer_eigen (hp : p ∈ W n (k+1))
    (ho : ∀ r (hr : r ∈ W n k), ⟪V hn hs z hp, V hn hs z hr⟫_ℝ = 0) :
    Eigenfunction z s (modeEigenvalue n k) (B z s p) := by
  obtain ⟨r,hr,he⟩ := triangular hn hs z hp
  obtain ⟨t,ht,hj⟩ := triangular hn hs z (mono (Nat.le_succ k) hr)
  have ha := pairing hn hs z hp hr he (regular hn hs z hr).2
  have hb := pairing hn hs z (mono (Nat.le_succ k) hr) ht hj (regular hn hs z hp).2
  have hz : ⟪V hn hs z hr, V hn hs z hr⟫_ℝ = 0 := by
    change _ = modeEigenvalue n k * ⟪V hn hs z hp, V hn hs z hr⟫_ℝ -
      ⟪V hn hs z hr, V hn hs z hr⟫_ℝ at ha
    change ⟪gradVector (regular hn hs z hr).2.2.1, gradVector (regular hn hs z hp).2.2.1⟫_ℝ =
      modeEigenvalue n k * ⟪V hn hs z hr, V hn hs z hp⟫_ℝ -
      ⟪V hn hs z ht, V hn hs z hp⟫_ℝ at hb
    rw [real_inner_comm, real_inner_comm (V hn hs z hp), real_inner_comm (V hn hs z hp),
      ho _ hr, ho _ ht, mul_zero, sub_zero] at hb
    rw [hb, ho _ hr, mul_zero, zero_sub] at ha
    exact neg_eq_zero.mp ha.symm
  have h0 := V_zero hn hs z hr (inner_self_eq_zero.mp hz)
  refine ⟨(regular hn hs z hp).1, (regular hn hs z hp).2, fun x => ?_⟩
  apply eq_neg_of_add_eq_zero_left
  rw [he x, h0, Pi.zero_apply, mul_zero]

def proj (k : ℕ) (u : H n) : H n :=
  let := finiteW n k
  (LinearMap.range (linearV hn hs z k)).starProjection u

lemma proj_mem (k : ℕ) (u : H n) : ∃ p, ∃ hp : p ∈ W n k, V hn hs z hp = proj hn hs z k u := by
  let := finiteW n k
  obtain ⟨p,hp⟩ := (LinearMap.range (linearV hn hs z k)).starProjection_apply_mem u
  exact ⟨p,p.property,hp⟩

lemma proj_orth (u : H n) (hp : p ∈ W n k) :
    ⟪u - proj hn hs z k u, V hn hs z hp⟫_ℝ = 0 := by
  let := finiteW n k
  exact Submodule.starProjection_inner_eq_zero (K := LinearMap.range (linearV hn hs z k))
    u _ ⟨⟨p,hp⟩,rfl⟩

lemma proj_best (u : H n) (hp : p ∈ W n k) :
    ‖u - proj hn hs z k u‖ ≤ ‖u - V hn hs z hp‖ := by
  let := finiteW n k
  let A := LinearMap.range (linearV hn hs z k)
  change ‖u - A.starProjection u‖ ≤ _
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨x,rfl⟩; exact norm_nonneg _⟩
    (⟨V hn hs z hp, ⟨⟨p,hp⟩,rfl⟩⟩ : A)

lemma layer (u : H n) (k : ℕ) : ∃ p, ∃ hp : p ∈ W n (k+1),
    V hn hs z hp = proj hn hs z (k+1) u - proj hn hs z k u ∧
    Eigenfunction z s (modeEigenvalue n k) (B z s p) := by
  obtain ⟨a,ha,ea⟩ := proj_mem hn hs z (k+1) u
  obtain ⟨b,hb,eb⟩ := proj_mem hn hs z k u
  have hb' := mono (Nat.le_succ k) hb
  have hp := Submodule.add_mem _ ha (Submodule.smul_mem _ (-1 : ℝ) hb')
  have h : V hn hs z hp = proj hn hs z (k+1) u - proj hn hs z k u := by
    rw [V_add hn hs z ha (Submodule.smul_mem _ (-1 : ℝ) hb'), V_smul hn hs z hb',
      neg_one_smul, ea, sub_eq_add_neg]
    exact congrArg (fun y => proj hn hs z (k+1) u + -y) eb
  refine ⟨_,hp,h,layer_eigen hn hs z hp (fun r hr => ?_)⟩
  have h1 := proj_orth hn hs z u (mono (Nat.le_succ k) hr)
  have h2 := proj_orth hn hs z u hr
  change ⟪u - proj hn hs z (k+1) u, V hn hs z hr⟫_ℝ = 0 at h1
  rw [h, inner_sub_left]
  rw [inner_sub_left] at h1 h2
  exact sub_eq_zero.mpr ((sub_eq_zero.mp h1).symm.trans (sub_eq_zero.mp h2))

end Modes
end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace
noncomputable section
namespace OMA.S_arxiv_1905_08203
namespace Modes

variable {n k : ℕ} {s : ℝ} {z : Space n} {p q : Space n → ℝ}

abbrev Ambient (n : ℕ) := Letter n → ℝ
def point (x : Space n) : Ambient n := fun a => letter a x

lemma poly_mul {l : ℕ} (hp : p ∈ W n k) (hq : q ∈ W n l) : p * q ∈ W n (k+l) := by
  induction hp using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => rw [add_mul]; exact Submodule.add_mem _ ih jh
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  | mem f hf =>
    obtain ⟨w,hw,rfl⟩ := hf
    have h : word w * q ∈ W n (l+w.length) := by
      clear hw
      induction w with
      | nil => simpa [word] using hq
      | cons a w ih =>
        rw [word, mul_assoc, List.length_cons, ← Nat.add_assoc]
        exact prepend a ih
    exact mono (by omega) h

def coordinate (a : Letter n) : C(Ambient n, ℝ) := ⟨fun y => y a, continuous_apply _⟩

lemma approx_continuous (G : C(Ambient n, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k, ∃ p ∈ W n k, ∀ x, |p x - G (point x)| ≤ δ := by
  let A := Algebra.adjoin ℝ (Set.range (coordinate (n := n)))
  have hA : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hxy
    exact ⟨_, ⟨coordinate a, Algebra.subset_adjoin (Set.mem_range_self a), rfl⟩, ha⟩
  obtain ⟨g,hg,he⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hA G (isCompact_closedBall (0 : Ambient n) 1) hδ
  have h : ∃ k, (fun x => g (point x)) ∈ W n k := by
    clear he
    unfold A at hg
    induction hg using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨a, rfl⟩ := hf
      refine ⟨2, ?_⟩
      change letter a ∈ _
      simpa only [word, mul_one] using word_mem [a] (k := 2) (by simp)
    | algebraMap c =>
      refine ⟨1, ?_⟩
      have hc : (fun x : Space n => algebraMap ℝ C(Ambient n, ℝ) c (point x)) =
          c • word [] := by ext; simp [word]
      rw [hc]
      exact Submodule.smul_mem _ _ (word_mem _ (by simp))
    | add _ _ _ _ ih jh =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := jh
      exact ⟨max k l, Submodule.add_mem _ (mono (le_max_left _ _) hk)
        (mono (le_max_right _ _) hl)⟩
    | mul _ _ _ _ ih jh =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := jh
      exact ⟨k+l, poly_mul hk hl⟩
  obtain ⟨k,hk⟩ := h
  refine ⟨k,_,hk,fun x => (he _ ?_).le⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun a => stereo_abs 0 x 1 a

lemma extend_test (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) (hp : IsTest p) :
    ∃ G : C(Ambient n, ℝ), ∀ x, G (point (s • (x - z))) = p x / bubble z s x := by
  obtain ⟨M,hM⟩ := hp.2.exists_bound_of_continuousOn (denom_smooth z s).continuous.continuousOn
  let δ := 1 / (|M| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  let d := fun y : Ambient n => y none + 1
  let inv := fun (y : Ambient n) (i : Fin n) => z i + y (some i) / (s * max δ (d y))
  let cut := fun y : Ambient n => min 1 (max 0 ((d y - δ) / δ))
  have hc : Continuous d := by unfold d; fun_prop
  have hden (y : Ambient n) : 0 < s * max δ (d y) :=
    mul_pos hs (hd.trans_le (le_max_left _ _))
  have hi : Continuous inv := by
    refine continuous_pi fun i => continuous_const.add ((continuous_apply _).div
      (continuous_const.mul (continuous_const.max hc)) (fun y => (hden y).ne'))
  have ht : Continuous cut := by unfold cut; fun_prop
  refine ⟨⟨fun y => cut y * (p (inv y) / bubble z s (inv y)),
    ht.mul ((hp.1.continuous.comp hi).div ((bubble_smooth hs z).continuous.comp hi)
      (fun y => (bubble_pos hn hs z _).ne'))⟩, fun x => ?_⟩
  let y := point (s • (x - z))
  change cut y * (p (inv y) / bubble z s (inv y)) = _
  have hy (a : Letter n) : y a = stereo z s a x := congrFun (pull_letter z s a) x
  have he : d y = 2 / denom z s x := by simp [d, hy, stereo, liftCoord]
  have hD := denom_pos z s x
  have hx (h : p x ≠ 0) : 2 * δ ≤ d y := by
    have hm := hM x (subset_tsupport p h)
    rw [Real.norm_of_nonneg hD.le] at hm
    rw [he]
    unfold δ
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) hD
      (hm.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))
  by_cases h : δ ≤ d y
  · have hinv : inv y = x := by
      ext i
      unfold inv
      rw [max_eq_right h, he, hy]
      simp only [stereo, liftCoord, reduceCtorEq, if_false, sub_zero]
      field_simp
      ring
    rw [hinv]
    by_cases h0 : p x = 0
    · simp [h0]
    have hh : 1 ≤ (d y - δ) / δ := by rw [le_div_iff₀ hd]; linarith [hx h0]
    rw [show cut y = 1 from min_eq_left (hh.trans (le_max_right _ _)), one_mul]
  · have h0 : p x = 0 := by by_contra h0; linarith [hx h0]
    have hh : (d y - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    simp [cut, max_eq_left hh, h0]

lemma weight_bound (hn : 3 ≤ n) (hs : 0 < s) (z : Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Space n → ℝ) (hp : MemLp p (crit n) volume),
      ‖vec hn hs z hp‖ ≤ lpNorm p (crit n) volume * C := by
  have := crit_holder hn
  have h := power_gt_one hn
  have hq : 0 < (criticalPower n - 1) / 2 := by linarith
  have hm := (bubble_mem hn hs z).norm_rpow_div (ENNReal.ofReal ((criticalPower n - 1) / 2))
  have he : (criticalPower n + 1) / ((criticalPower n - 1) / 2) = n := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 < (n : ℝ) - 2 := by linarith
    rw [div_eq_iff hq.ne']
    unfold criticalPower
    field_simp
    ring
  rw [ENNReal.toReal_ofReal hq.le, crit, ← ENNReal.ofReal_div_of_pos hq, he,
    ENNReal.ofReal_natCast] at hm
  let w := fun x => ‖bubble z s x‖ ^ ((criticalPower n - 1) / 2)
  refine ⟨lpNorm w n volume,lpNorm_nonneg,fun p hp => ?_⟩
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hp.2.ne hm.2.ne)
    (eLpNorm_smul_le_mul_eLpNorm (p := crit n) (q := n) (r := 2) hm.1 hp.1)
  rw [ENNReal.toReal_mul, toReal_eLpNorm hp.1, toReal_eLpNorm hm.1] at hh
  have he' (x : Space n) : weighted z s p x = p x * w x := by
    unfold w
    rw [weighted, Real.sqrt_eq_rpow, ← Real.rpow_mul (bubble_pos hn hs z x).le,
      Real.norm_of_nonneg (bubble_pos hn hs z x).le, mul_comm, mul_one_div]
  rw [vec, Lp.norm_toLp, funext he']
  exact hh

lemma dense (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)
    {u : Space n → ℝ} {g : Space n → Space n} (hu : HasWeakGradient u g)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, ‖vec hn hs z hu.1 - proj hn hs z (N+l) (vec hn hs z hu.1)‖ ^ 2 ≤ ε := by
  obtain ⟨C,hC,hb⟩ := weight_bound hn hs z
  let M := lpNorm (bubble z s) (crit n) volume
  have hM : 0 ≤ M := lpNorm_nonneg
  let δ := Real.sqrt ε / ((1 + M) * (C + 1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨φ,hφ,_,he⟩ := weak_approx hn hu δ hd
  obtain ⟨G,hG⟩ := extend_test hn hs z hφ
  obtain ⟨k,p,hp,ha⟩ := approx_continuous G hd
  have h1 : lpNorm (φ - B z s p) (crit n) volume ≤ δ * M := by
    have ha' (x : Space n) : ‖(φ - B z s p) x‖ ≤ (δ • bubble z s) x := by
      have h := ha (s • (x - z))
      rw [hG, abs_sub_comm] at h
      have hx := bubble_pos hn hs z x
      rw [Pi.sub_apply, B_apply, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul,
        show φ x - bubble z s x * p (s • (x-z)) =
          (φ x / bubble z s x - p (s • (x-z))) * bubble z s x by field_simp,
        abs_mul, abs_of_pos hx]
      exact mul_le_mul_of_nonneg_right h hx.le
    have h := lpNorm_mono_real ((bubble_mem hn hs z).const_smul δ) ha'
    rw [lpNorm_const_smul] at h
    change _ ≤ ‖δ‖ * M at h
    rwa [Real.norm_of_nonneg hd.le] at h
  have h2 := (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := B z s p)
    (show MemLp u (crit n) volume from hu.1) (test_mem hφ _) (crit_ge hn)).trans (add_le_add he h1)
  have hv := (regular hn hs z hp).2.1
  have heq : vec hn hs z hu.1 - V hn hs z hp = vec hn hs z (hu.1.sub hv) := by
    unfold V vec
    rw [← MemLp.toLp_sub, MemLp.toLp_eq_toLp_iff]
    exact Eventually.of_forall fun x => by simp [weighted, mul_sub]
  refine ⟨k, ?_⟩
  rw [← Real.sq_sqrt hε.le]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (proj_best hn hs z _ (mono (Nat.le_add_left k N) hp)).trans ?_
  change ‖vec hn hs z hu.1 - V hn hs z hp‖ ≤ _
  rw [heq]
  refine (hb _ _).trans ((mul_le_mul_of_nonneg_right h2 hC).trans ?_)
  calc
    _ ≤ (δ + δ * M) * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = Real.sqrt ε := by unfold δ; field_simp

end Modes
end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace
noncomputable section
namespace OMA.S_arxiv_1905_08203
namespace Modes

variable {n k : ℕ} {s : ℝ} {z : Space n} {p q : Space n → ℝ}

variable {u : Space n → ℝ} {g : Space n → Space n}
variable (hn : 3 ≤ n) (hs : 0 < s) (z : Space n)

lemma first_zero (hu : HasWeakGradient u g) (ho : orthogonalAt z s u) :
    proj hn hs z 2 (vec hn hs z hu.1) = 0 := by
  have h (p : Space n → ℝ) (hp : p ∈ W n 2) : ⟪V hn hs z hp, vec hn hs z hu.1⟫_ℝ = 0 := by
    induction hp using Submodule.span_induction with
    | zero =>
      have he : V hn hs z (Submodule.zero_mem (W n 2)) = 0 := map_zero (linearV hn hs z 2)
      rw [he, inner_zero_left]
    | add _ _ h1 h2 ih jh => rw [V_add hn hs z h1 h2, inner_add_left, ih, jh, add_zero]
    | smul c _ h1 ih => rw [V_smul hn hs z h1, real_inner_smul_left, ih, mul_zero]
    | mem f hf =>
      obtain ⟨w,hw,rfl⟩ := hf
      unfold V vec
      rw [weighted_inner hn hs z (regular_word hn hs z w).2 hu]
      cases w with
      | nil =>
        rw [B_nil]
        simpa only [Real.rpow_sub_one (bubble_pos hn hs z _).ne',
          div_mul_cancel₀ _ (bubble_pos hn hs z _).ne'] using ho.1
      | cons a w =>
        have hw' : w = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
        subst w
        obtain ⟨c,f,he,_,hh⟩ := first_mode hn hs z a
        rw [B_cons, B_nil, he]
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, mul_assoc]
        rw [integral_const_mul]
        simpa only [mul_assoc] using congrArg (c * ·) (hh u ho) |>.trans (mul_zero c)
  obtain ⟨p,hp,he⟩ := proj_mem hn hs z 2 (vec hn hs z hu.1)
  have hh := proj_orth hn hs z (vec hn hs z hu.1) hp
  rw [inner_sub_left, real_inner_comm, h p hp, ← he, zero_sub, neg_eq_zero] at hh
  exact he.symm.trans (inner_self_eq_zero.mp hh)

lemma vec_sum {l : ℕ} {f : Fin l → Space n → ℝ} {d : Fin l → ℕ}
    (hf : ∀ i, Eigenfunction z s (modeEigenvalue n (d i)) (f i)) :
    vec hn hs z (sum_modes hn hf (fun _ => 1)).2.1.1 =
      ∑ i, vec hn hs z (hf i).2.1.1 := by
  let F (i) := vec hn hs z (hf i).2.1.1
  have he : ∀ᵐ x, ∀ i, F i x = weighted z s (f i) x :=
    ae_all_iff.mpr fun i => (weighted_mem hn hs z (hf i).2.1.1).coeFn_toLp
  apply Lp.ext
  filter_upwards [(weighted_mem hn hs z (sum_modes hn hf (fun _ => 1)).2.1.1).coeFn_toLp,
    Lp.coeFn_finsetSum Finset.univ F, he] with x hx hy hz
  exact hx.trans ((show weighted z s (∑ i, (1 : ℝ) • f i) x = (∑ i, ⇑(F i)) x by
    simp [Finset.sum_apply, hz, weighted, Finset.mul_sum]).trans hy.symm)

lemma telescope (Y : H n) (N l : ℕ) :
    (∑ i : Fin l, (proj hn hs z (N+i.val+1) Y - proj hn hs z (N+i.val) Y)) =
      proj hn hs z (N+l) Y - proj hn hs z N Y := by
  let F := fun i => proj hn hs z (N+i) Y
  change (∑ i : Fin l, (F (i.val+1) - F i.val)) = F l - F 0
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1) - F i), Finset.sum_range_sub]

lemma layer_bound (hu : HasWeakGradient u g) (hk : 2 ≤ k)
    (hp : p ∈ W n (k+1)) (hf : Eigenfunction z s (modeEigenvalue n k) (B z s p))
    (he : V hn hs z hp = proj hn hs z (k+1) (vec hn hs z hu.1) -
      proj hn hs z k (vec hn hs z hu.1)) :
    ‖V hn hs z hp‖ ≤ gradientNorm g := by
  let Y := vec hn hs z hu.1
  let P := proj hn hs z k Y
  let X := V hn hs z hp
  obtain ⟨q,hq,hQ⟩ := proj_mem hn hs z k Y
  have ha := proj_orth hn hs z Y hp
  have hb := proj_orth hn hs z Y (mono (Nat.le_succ k) hq)
  have hc := proj_orth hn hs z Y hq
  change ⟪Y - proj hn hs z (k+1) Y, V hn hs z hq⟫_ℝ = 0 at hb
  rw [hQ, inner_sub_left] at hb hc
  rw [inner_sub_left] at ha
  have hx : ⟪X, Y⟫_ℝ = ⟪X, X⟫_ℝ := by
    have hd : ⟪X,P⟫_ℝ = 0 := by
      unfold X
      rw [he, inner_sub_left]
      exact sub_eq_zero.mpr ((sub_eq_zero.mp hb).symm.trans (sub_eq_zero.mp hc))
    rw [real_inner_comm, sub_eq_zero.mp ha]
    have hj : proj hn hs z (k+1) Y = X + P := (sub_eq_iff_eq_add.mp he.symm)
    rw [hj, inner_add_left, real_inner_comm X P, hd, add_zero]
  let G := gradVector hf.2.1.2.1
  have h1 : ⟪G,gradVector hu.2.1⟫_ℝ = modeEigenvalue n k * ⟪X,Y⟫_ℝ :=
    eigen_inner hn hs hf hu
  have h2 : ⟪G,G⟫_ℝ = modeEigenvalue n k * ⟪X,X⟫_ℝ := eigen_inner hn hs hf hf.2.1
  rw [hx, ← h2, real_inner_self_eq_norm_sq] at h1
  have h3 := (le_abs_self _).trans (abs_real_inner_le_norm G (gradVector hu.2.1))
  rw [h1, gradVector_norm hu.2.1] at h3
  have h4 : 1 ≤ modeEigenvalue n k := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact le_trans (one_le_mul_of_one_le_of_one_le (by
      rw [one_le_div (by linarith : 0 < (n : ℝ))]; linarith) (power_gt_one hn).le)
      (mode_high hn hk)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
  exact le_trans (show ‖X‖ ≤ ‖G‖ by
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖X‖), norm_nonneg G])
    (by nlinarith [grad_nonneg g])

end Modes
end OMA.S_arxiv_1905_08203
end

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace
noncomputable section
namespace OMA.S_arxiv_1905_08203
namespace Modes

variable {n k : ℕ} {s : ℝ} {z : Space n} {p q : Space n → ℝ}

set_option maxHeartbeats 800000 in
lemma mode_expansion (hn : 3 ≤ n) : ModeExpansion n hn := by
  intro N hN
  obtain ⟨C,hC,hB⟩ := uniform hn N
  refine ⟨(N : ℝ) * C, mul_pos (by exact_mod_cast (show 0 < N by omega)) hC,
    fun z s hs u g hu ho => ?_⟩
  let Y := vec hn hs z hu.1
  choose P hP he hf using layer hn hs z Y
  let F := fun i => B z s (P i)
  have hsum (a l : ℕ) : (∑ i : Fin l, vec hn hs z (hf (a+i.val)).2.1.1) =
      proj hn hs z (a+l) Y - proj hn hs z a Y := by
    rw [← telescope hn hs z Y a l]
    exact Finset.sum_congr rfl fun i _ => he (a+i.val)
  let d (i : Fin (N-2)) := 2 + i.val
  have hd (i : Fin (N-2)) : d i < N := by unfold d; omega
  have hd2 (i : Fin (N-2)) : 2 ≤ d i := Nat.le_add_right _ _
  let f := fun i => F (d i)
  have hlow (i) : Eigenfunction z s (modeEigenvalue n (d i)) (f i) := hf (d i)
  refine ⟨N-2,d,f,hlow,fun i j h => Fin.ext (Nat.add_left_cancel h), hd2,
    fun x => ?_, fun ε hε => ?_⟩
  · have h (i : Fin (N-2)) : |f i x| ≤ C * gradientNorm g * bubble z s x := by
      have hmem : P (d i) ∈ W n N := mono (hd i) (hP (d i))
      refine (hB z s hs _ hmem x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ hC.le) (bubble_pos hn hs z x).le)
      exact layer_bound hn hs z hu (hd2 i) (hP (d i)) (hf (d i)) (he (d i))
    refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hC.le)
        (grad_nonneg g)) (bubble_pos hn hs z x).le
  obtain ⟨l,hl⟩ := dense hn hs z hu N hε
  let e (i : Fin l) := N + i.val
  have heN (i : Fin l) : N ≤ e i := Nat.le_add_right _ _
  refine ⟨l,e,fun i => F (e i),fun i => hf (e i),
    fun i j h => Fin.ext (Nat.add_left_cancel h), heN, fun i => ?_, ?_⟩
  · simp_rw [mul_right_comm _ (F (e i) _) ((∑ j, (1 : ℝ) • f j) _)]
    rw [mode_sum_pair hn hs hlow _ (hf (e i)).2.1.1]
    exact Finset.sum_eq_zero fun j _ => by
      rw [mode_pair_zero hn hs (ne_of_lt ((hd j).trans_le (heN i))) (hlow j) (hf (e i)), mul_zero]
  change ‖Y - vec hn hs z (sum_modes hn hlow (fun _ => 1)).2.1.1 -
    ∑ i : Fin l, vec hn hs z (hf (N+i.val)).2.1.1‖ ^ 2 ≤ ε
  rw [vec_sum hn hs z hlow, hsum N l]
  have hfirst : proj hn hs z 2 Y = 0 := first_zero hn hs z hu ho
  have hsmall : (∑ i : Fin (N-2), vec hn hs z (hlow i).2.1.1) = proj hn hs z N Y := by
    have h := hsum 2 (N-2)
    rw [Nat.add_sub_of_le hN, hfirst, sub_zero] at h
    exact h
  rw [hsmall, sub_sub_sub_cancel_right]
  exact hl

end Modes
end OMA.S_arxiv_1905_08203
end

open OMA.S_arxiv_1905_08203

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08203.main := by
  intro n m hn h5 hm
  exact stability_of_tests hn (tested_of_projections hn h5 hm
    (projected_of_expansion hn h5 hm (Modes.mode_expansion hn) (select_parameters hn hm)))
