import OMAStatements.S_mo_426671

open OMA.S_mo_426671
open Set Metric Complex Filter Topology Bornology

namespace OMA.P_mo_426671

noncomputable def D : Set ℂ := ball 1 1 \ closedBall (1/2) (1/2)
noncomputable def S : Set ℂ := {z | 1/2 < z.re ∧ z.re < 1}
noncomputable def K : ℂ := (2 * Real.pi : ℝ) * I
noncomputable def A (z : ℂ) : ℂ := (z⁻¹ - 3/4) * K
noncomputable def T : Set ℂ := {z | -(Real.pi/2) < z.im ∧ z.im < Real.pi/2}
noncomputable def H : Set ℂ := {z | 0 < z.re}
noncomputable def C (z : ℂ) : ℂ := (z-1)/(z+1)
noncomputable def B (z : ℂ) : ℂ := (1+z)/(1-z)

lemma k_ne : K ≠ 0 := by
  unfold K
  exact mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) I_ne_zero

lemma circle1 (z : ℂ) : dist z 1 < 1 ↔ normSq z < 2*z.re := by
  rw [dist_eq_norm]
  have h := Complex.sq_norm (z-1)
  simp [normSq_apply, sub_re, sub_im] at h
  rw [normSq_apply]
  constructor <;> intro hz <;> nlinarith [norm_nonneg (z-1)]

lemma circle2 (z : ℂ) : (1/2 : ℝ) < dist z (1/2) ↔ z.re < normSq z := by
  rw [dist_eq_norm]
  have h := Complex.sq_norm (z-(1/2:ℂ))
  norm_num [normSq_apply, sub_re, sub_im, div_re, div_im] at h
  rw [normSq_apply]
  constructor <;> intro hz <;> nlinarith [norm_nonneg (z-(1/2:ℂ))]

lemma memD (z : ℂ) : z ∈ D ↔ z⁻¹ ∈ S := by
  simp only [D, S, mem_diff, mem_ball, mem_closedBall, not_le, mem_setOf_eq,
    circle1, circle2, inv_re]
  by_cases hz : z = 0
  · simp [hz]
  · rw [lt_div_iff₀ (normSq_pos.mpr hz), div_lt_iff₀ (normSq_pos.mpr hz)]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

lemma memS_ne {z : ℂ} (hz : z ∈ S) : z ≠ 0 := by
  intro he
  subst z
  norm_num [S] at hz

lemma memD_ne {z : ℂ} (hz : z ∈ D) : z ≠ 0 :=
  fun h => memS_ne ((memD z).mp hz) (by simp [h])

lemma hDopen : IsOpen D := isOpen_ball.sdiff isClosed_closedBall

lemma hDconn : IsConnected D := by
  have he : D = Inv.inv '' S := by
    ext z
    rw [memD]
    constructor
    · intro h
      exact ⟨z⁻¹,h,inv_inv z⟩
    · rintro ⟨w,hw,rfl⟩
      simpa using hw
  rw [he]
  have hconv : Convex ℝ S := by
    change Convex ℝ (Complex.reLm ⁻¹' (Ioo (1/2:ℝ) 1))
    exact (convex_Ioo _ _).linear_preimage _
  have hne : S.Nonempty := ⟨(3/4:ℂ), by norm_num [S, div_re, div_im]⟩
  exact (hconv.isConnected hne).image _ (fun z hz => (continuousAt_inv₀ (memS_ne hz)).continuousWithinAt)

lemma sphereD : UniformExteriorSphere D := by
  refine ⟨1/2, by norm_num, ?_⟩
  intro q hq
  have hc : q ∈ closure D := frontier_subset_closure hq
  have h1 : q ∈ closedBall 1 1 := closure_minimal (show D ⊆ closedBall 1 1 from fun x hx => ball_subset_closedBall hx.1) isClosed_closedBall hc
  change dist q 1 ≤ 1 at h1
  have h2 : (1/2:ℝ) ≤ dist q (1/2) := by
    exact closure_minimal (fun x hx => le_of_lt (lt_of_not_ge hx.2))
      (isClosed_le continuous_const (continuous_id.dist continuous_const)) hc
  have hn : q ∉ D := by
    rw [frontier, hDopen.interior_eq] at hq
    exact hq.2
  by_cases hh : dist q (1/2) = (1/2:ℝ)
  · refine ⟨1/2, ?_, hh⟩
    intro x hx hxD
    exact hxD.2 (mem_closedBall.mpr (le_of_lt (mem_ball.mp hx)))
  · have hq1 : dist q 1 = 1 := by
      by_contra h
      exact hn ⟨lt_of_le_of_ne h1 h, not_le.mpr (lt_of_le_of_ne h2 (Ne.symm hh))⟩
    let c : ℂ := 1 + (3/2)*(q-1)
    have hnorm : ‖q-1‖ = 1 := by simpa [dist_eq_norm] using hq1
    have hc1 : dist c 1 = 3/2 := by
      rw [dist_eq_norm]
      dsimp [c]
      rw [show 1 + (3/2:ℂ)*(q-1)-1 = (3/2)*(q-1) by ring, norm_mul, hnorm]
      norm_num [show (3/2:ℂ) = ((3/2:ℝ):ℂ) by norm_num]
    have hcq : dist q c = 1/2 := by
      rw [dist_eq_norm]
      dsimp [c]
      rw [show q - (1 + (3/2:ℂ)*(q-1)) = (-1/2)*(q-1) by ring, norm_mul, hnorm]
      norm_num [show (-1/2:ℂ) = ((-1/2:ℝ):ℂ) by norm_num]
    refine ⟨c, ?_, hcq⟩
    intro x hx hxD
    have h := dist_triangle c x 1
    rw [hc1, dist_comm c x] at h
    have hx1 : dist x 1 < 1 := hxD.1
    have hx2 : dist x c < 1/2 := hx
    linarith

lemma memA (z : ℂ) : A z ∈ T ↔ z ∈ D := by
  rw [memD]
  simp only [A, K, T, S, mem_setOf_eq, mul_im, mul_re, ofReal_re, ofReal_im,
    I_re, I_im, mul_zero, zero_mul, mul_one, add_zero, sub_re, sub_im]
  norm_num [div_re, div_im]
  have hp := Real.pi_pos
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> nlinarith

lemma invA (w : ℂ) (hw : w ∈ T) : A ((3/4 + w/K)⁻¹) = w := by
  unfold A
  rw [inv_inv]
  field_simp [k_ne]
  <;> ring

lemma bijA : BijOn A D T := by
  refine ⟨fun z hz => (memA z).mpr hz, ?_, ?_⟩
  · intro x hx y hy h
    unfold A at h
    exact inv_injective (sub_left_injective (mul_right_cancel₀ k_ne h))
  · intro w hw
    refine ⟨(3/4+w/K)⁻¹, (memA _).mp ?_, invA w hw⟩
    rwa [invA w hw]

lemma bijExp : BijOn Complex.exp T H := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change 0 < (Complex.exp z).re
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hz)
  · intro x hx y hy h
    have hx' : -(Real.pi/2) < x.im ∧ x.im < Real.pi/2 := hx
    have hy' : -(Real.pi/2) < y.im ∧ y.im < Real.pi/2 := hy
    exact exp_inj_of_neg_pi_lt_of_le_pi (by linarith [Real.pi_pos, hx'.1])
      (by linarith [Real.pi_pos, hx'.2]) (by linarith [Real.pi_pos, hy'.1])
      (by linarith [Real.pi_pos, hy'.2]) h
  · intro w hw
    have hp : 0 < w.re := hw
    have hn : w ≠ 0 := by rintro rfl; norm_num at hp
    refine ⟨Complex.log w, ?_, exp_log hn⟩
    change -(Real.pi/2) < (Complex.log w).im ∧ (Complex.log w).im < Real.pi/2
    rw [log_im, ← abs_lt]
    exact abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp)

lemma c_ne {z : ℂ} (hz : z ∈ H) : z + 1 ≠ 0 := by
  intro he
  have h := congrArg Complex.re he
  have hz' : 0 < z.re := hz
  simp at h
  linarith


lemma c_mem {z : ℂ} (hz : z ∈ H) : C z ∈ ball 0 1 := by
  rw [mem_ball_zero_iff, C, norm_div, div_lt_one₀ (norm_pos_iff.mpr (c_ne hz))]
  have h1 := Complex.sq_norm (z-1)
  have h2 := Complex.sq_norm (z+1)
  simp [normSq_apply, sub_re, sub_im, add_re, add_im] at h1 h2
  have hp : 0 < z.re := hz
  nlinarith [norm_nonneg (z-1), norm_nonneg (z+1)]

lemma b_ne {z : ℂ} (hz : z ∈ ball 0 1) : 1-z ≠ 0 := by
  intro he
  have h : z = 1 := by linear_combination -he
  subst z
  simpa using hz

lemma b_mem {z : ℂ} (hz : z ∈ ball 0 1) : B z ∈ H := by
  have hh := mem_ball_zero_iff.mp hz
  have hp := normSq_pos.mpr (b_ne hz)
  have hs := Complex.sq_norm z
  change 0 < ((1+z)/(1-z)).re
  rw [Complex.div_re, ← add_div, div_pos_iff]
  left
  refine ⟨?_, hp⟩
  simp [add_re, sub_re, add_im, sub_im]
  simp [normSq_apply] at hs
  nlinarith [norm_nonneg z]

lemma cb {z : ℂ} (hz : z ∈ ball 0 1) : C (B z) = z := by
  unfold C B
  field_simp [b_ne hz, c_ne (b_mem hz)]
  <;> ring

lemma bc {z : ℂ} (hz : z ∈ H) : B (C z) = z := by
  unfold B C
  field_simp [c_ne hz, b_ne (c_mem hz)]
  <;> ring

lemma bijC : BijOn C H (ball 0 1) := by
  refine ⟨fun z hz => c_mem hz, ?_, fun z hz => ⟨B z,b_mem hz,cb hz⟩⟩
  intro x hx y hy he
  rw [← bc hx, ← bc hy, he]

noncomputable def f (z : ℂ) := C (Complex.exp (A z))

lemma diff_f : DifferentiableOn ℂ f D := by
  intro z hz
  have hn := memD_ne hz
  have he : Complex.exp (A z) ∈ H := bijExp.mapsTo (bijA.mapsTo hz)
  have hd := c_ne he
  have ha : DifferentiableAt ℂ A z :=
    ((differentiableAt_id.inv hn).sub_const (3/4)).mul_const K
  exact ((ha.cexp.sub_const 1).div (ha.cexp.add_const 1) hd).differentiableWithinAt

noncomputable def p (t : ℝ) : ℂ := (t:ℂ) / (K⁻¹ + (3/4)*(t:ℂ))

lemma pzero : Tendsto p (𝓝 0) (𝓝 0) := by
  have h : K⁻¹ ≠ 0 := inv_ne_zero k_ne
  have hc : ContinuousAt p 0 := by
    unfold p
    have hden : K⁻¹ + (3/4:ℂ)*(↑(0:ℝ):ℂ) ≠ 0 := by simpa using h
    exact continuous_ofReal.continuousAt.div (continuousAt_const.add (continuousAt_const.mul continuous_ofReal.continuousAt)) hden
  have hp : p 0 = 0 := by simp [p]
  rw [← hp]
  exact hc

lemma ap {t : ℝ} (ht : t ≠ 0) : A (p t) = ((t:ℂ)⁻¹) := by
  have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  unfold A p
  rw [inv_div]
  field_simp [ht', k_ne]
  <;> ring

lemma pmem {t : ℝ} (ht : t ≠ 0) : p t ∈ D := by
  apply (memA _).mp
  rw [ap ht, ← ofReal_inv]
  change -(Real.pi/2) < ((t⁻¹:ℝ):ℂ).im ∧ ((t⁻¹:ℝ):ℂ).im < Real.pi/2
  simp [Real.pi_pos]

lemma noext : ¬ ∃ F : ℂ → ℂ, ContinuousOn F (closure D) ∧ EqOn F f D := by
  rintro ⟨F,hF,hEq⟩
  have ht : Tendsto (fun x : ℝ => p x⁻¹) atTop (𝓝 0) := pzero.comp tendsto_inv_atTop_zero
  have ht' : Tendsto (fun x : ℝ => p (-x⁻¹)) atTop (𝓝 0) :=
    pzero.comp (by simpa using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).neg)
  have hm : ∀ᶠ x : ℝ in atTop, p x⁻¹ ∈ D := (eventually_gt_atTop 0).mono fun x hx =>
    pmem (inv_ne_zero (ne_of_gt hx))
  have hm' : ∀ᶠ x : ℝ in atTop, p (-x⁻¹) ∈ D := (eventually_gt_atTop 0).mono fun x hx =>
    pmem (neg_ne_zero.mpr (inv_ne_zero (ne_of_gt hx)))
  have hz : (0:ℂ) ∈ closure D := mem_closure_of_tendsto ht hm
  have hf1 : Tendsto (fun x : ℝ => f (p x⁻¹)) atTop (𝓝 (F 0)) := by
    apply Tendsto.congr' _ ((hF 0 hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hm.mono fun x hx => subset_closure hx⟩))
    filter_upwards [hm] with x hx using hEq hx
  have hf2 : Tendsto (fun x : ℝ => f (p (-x⁻¹))) atTop (𝓝 (F 0)) := by
    apply Tendsto.congr' _ ((hF 0 hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht',hm'.mono fun x hx => subset_closure hx⟩))
    filter_upwards [hm'] with x hx using hEq hx
  have he : Tendsto (fun x : ℝ => (Real.exp (-x):ℂ)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.ofReal
  have hone : Tendsto (fun _ : ℝ => (1:ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim1 : Tendsto (fun x : ℝ => f (p x⁻¹)) atTop (𝓝 1) := by
    have h := (hone.sub he).div (hone.add he) (by norm_num : (1:ℂ)+0 ≠ 0)
    apply Tendsto.congr' _ (show Tendsto (fun x : ℝ => (1-(Real.exp (-x):ℂ))/(1+(Real.exp (-x):ℂ))) atTop (𝓝 1) by simpa [Pi.div_def] using h)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [f, ap (inv_ne_zero (ne_of_gt hx)), ← ofReal_inv, inv_inv, ← ofReal_exp, C, Real.exp_neg, ofReal_inv]
    have hn : (Real.exp x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    field_simp [hn]
    <;> ring
  have hlim2 : Tendsto (fun x : ℝ => f (p (-x⁻¹))) atTop (𝓝 (-1)) := by
    have h := (he.sub hone).div (he.add hone) (by norm_num : (0:ℂ)+1 ≠ 0)
    apply Tendsto.congr' _ (show Tendsto (fun x : ℝ => C (Real.exp (-x):ℂ)) atTop (𝓝 (-1)) by simpa [C, Pi.div_def] using h)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [f, ap (neg_ne_zero.mpr (inv_ne_zero (ne_of_gt hx))), ← ofReal_inv, inv_neg, inv_inv, ← ofReal_exp]
  have heq := (tendsto_nhds_unique hlim1 hf1).trans (tendsto_nhds_unique hf2 hlim2)
  norm_num at heq

end OMA.P_mo_426671

open OMA.P_mo_426671

theorem OMA.solution : type_of% @OMA.S_mo_426671.main := by
  refine ⟨D,f,hDopen,hDconn,?_,sphereD,⟨diff_f,bijC.comp (bijExp.comp bijA)⟩,noext⟩
  exact isBounded_ball.subset diff_subset
