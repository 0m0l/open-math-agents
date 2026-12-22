import OMAStatements.S_mo_161706

namespace OMA.P_mo_161706

open OMA.S_mo_161706 MeasureTheory Set Filter Finset Metric
open scoped Topology

variable {n : ℕ} {V u v w : Space n → ℝ} {l : ℝ}

private lemma part_cont (h : ContDiff ℝ 1 u) (i : Fin n) : Continuous (part i u) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma part_cd (h : ContDiff ℝ 2 u) (i : Fin n) : ContDiff ℝ 1 (part i u) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma part_compact (h : HasCompactSupport u) (i : Fin n) : HasCompactSupport (part i u) :=
  h.fderiv_apply ..

private lemma part_mul (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) (i : Fin n) (x : Space n) :
    part i (u*w) x = u x * part i w x + w x * part i u x := by
  simp only [part, fderiv_mul (hu.differentiable one_ne_zero x) (hw.differentiable one_ne_zero x),
    add_apply, smul_apply, smul_eq_mul]

private noncomputable def dot (u w : Space n → ℝ) (x : Space n) :=
  ∑ i, part i u x * part i w x

private lemma cci {f g : Space n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hc : HasCompactSupport g) : Integrable (fun x => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport hc.mul_left

private lemma int_dot (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) :
    Integrable (dot u w) :=
  integrable_finsetSum _ fun i _ => cci (part_cont hu i) (part_cont hw i) (part_compact hc i)

private lemma weak_eq (hV : Continuous V) (h : RealMode V l u)
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) :
    ∫ x, dot u w x + V x * u x * w x = l * ∫ x, u x * w x := by
  have hu : ContDiff ℝ 1 u := h.1.of_le (by norm_num)
  let s (i : Fin n) (x : Space n) := part i (part i u) x * w x
  have hsi (i : Fin n) : Integrable (s i) :=
    cci (part_cont (part_cd h.1 i) i) hw.continuous hc
  have hdi (i : Fin n) : Integrable (fun x => part i u x * part i w x) :=
    cci (part_cont hu i) (part_cont hw i) (part_compact hc i)
  have hs : Integrable (fun x => ∑ i, s i x) := integrable_finsetSum _ fun i _ => hsi i
  have hp : Integrable (fun x => V x * u x * w x) := cci (hV.mul hu.continuous) hw.continuous hc
  have hb (i : Fin n) : (∫ x, part i u x * part i w x) = -(∫ x, s i x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (hsi i) (hdi i)
      (cci (part_cont hu i) hw.continuous hc)
      (fun x _ => (part_cd h.1 i).differentiable one_ne_zero x)
      (fun x _ => hw.differentiable one_ne_zero x)
  rw [integral_add (int_dot hu hw hc) hp]
  unfold dot
  rw [integral_finsetSum _ (fun i _ => hdi i)]
  simp_rw [hb]
  have hs' : Integrable (fun x => -(∑ i, s i x)) := hs.neg
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hsi i), ← integral_neg,
    ← integral_add hs' hp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [s, ← Finset.sum_mul]
  linear_combination w x * h.2.2 x

private noncomputable def localEnergy (V f : Space n → ℝ) :=
  ∫ x, dot f f x + V x * (f x)^2

private noncomputable def errorDensity (u w : Space n → ℝ) (x : Space n) :=
  (u x)^2 * (∑ i, (part i w x)^2)

private lemma err_int (hu : Continuous u) (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) :
    Integrable (errorDensity u w) := by
  change Integrable (fun x => (u x)^2 * ∑ i, (part i w x)^2)
  simp_rw [Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  exact cci (hu.pow 2) ((part_cont hw i).pow 2) (by
    change HasCompactSupport (fun x => (part i w x)^2)
    simp_rw [sq]
    exact (part_compact hc i).mul_right (f' := part i w))

private lemma err_nonneg (u w : Space n → ℝ) (x : Space n) : 0 ≤ errorDensity u w x := by
  unfold errorDensity
  positivity

private lemma localized (hV : Continuous V) (hu : RealMode V l u)
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) :
    localEnergy V (u*w) = l * (∫ x, (u x*w x)^2) + ∫ x, errorDensity u w x := by
  have h₁ : ContDiff ℝ 1 u := hu.1.of_le (by norm_num)
  let t := (u*w)*w
  have ht : ContDiff ℝ 1 t := (h₁.mul hw).mul hw
  have ht' : HasCompactSupport t := hc.mul_left
  have eq := weak_eq hV hu ht ht'
  have hi : Integrable (fun x => dot u t x + V x * u x * t x) :=
    (int_dot h₁ ht ht').add (cci (hV.mul h₁.continuous) ht.continuous ht')
  have he := err_int h₁.continuous hw hc
  have local_id (x : Space n) : dot (u*w) (u*w) x + V x*((u*w) x)^2 =
      dot u t x + V x*u x*t x + errorDensity u w x := by
    have hid (i : Fin n) : part i (u*w) x * part i (u*w) x =
        part i u x * part i t x + (u x)^2 * (part i w x)^2 := by
      simp only [t, part_mul (u := u*w) (h₁.mul hw) hw, part_mul h₁ hw, Pi.mul_apply]
      ring
    simp only [dot, hid, Finset.sum_add_distrib, ← Finset.mul_sum, errorDensity, t, Pi.mul_apply]
    ring
  unfold localEnergy
  simp_rw [local_id]
  rw [integral_add hi he, eq]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  dsimp [t]
  ring

private lemma flat_limit {G : Space n → ℝ} {F : ℕ → Space n → ℝ}
    (hG : Continuous G) (hn : ∀ x, 0 ≤ G x) (hF : ∀ j x, 0 ≤ F j x)
    (hI : ∀ j, Integrable (F j)) (hlim : Tendsto (fun j => ∫ x, F j x) atTop (𝓝 0))
    (hlocal : ∀ x, ∀ᶠ j in atTop, F j x = G x) : G = 0 := by
  let f j x := ENNReal.ofReal (F j x)
  have hf (j : ℕ) : AEMeasurable (f j) volume := (hI j).aemeasurable.ennreal_ofReal
  have hh (j : ℕ) : (∫⁻ x, f j x) = ENNReal.ofReal (∫ x, F j x) :=
    (ofReal_integral_eq_lintegral_ofReal (hI j) (Eventually.of_forall (hF j))).symm
  have he (x : Space n) : liminf (fun j => f j x) atTop = ENNReal.ofReal (G x) := by
    apply Filter.Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [hlocal x] with j hj
    simp [f,hj]
  have h0 : (∫⁻ x, ENNReal.ofReal (G x)) = 0 := by
    apply le_antisymm _ zero_le
    calc (∫⁻ x, ENNReal.ofReal (G x)) = ∫⁻ x, liminf (fun j => f j x) atTop := by simp only [he]
         _ ≤ liminf (fun j => ∫⁻ x, f j x) atTop := lintegral_liminf_le' hf
         _ = 0 := by
           simp only [hh]
           simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).liminf_eq
  have hae := (lintegral_eq_zero_iff' hG.measurable.ennreal_ofReal.aemeasurable).mp h0
  refine MeasureTheory.Measure.eq_of_ae_eq (μ := volume) ?_ hG continuous_zero
  filter_upwards [hae] with x hx
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hn x)

private noncomputable def scale (j : ℕ) : ℝ := 1/((j:ℝ)+1)

private noncomputable def dilate (n j : ℕ) : Space n →L[ℝ] Space n :=
  scale j • ContinuousLinearMap.id ℝ (Space n)

private def bump (n : ℕ) : ContDiffBump (0 : Space n) := ⟨1,2,by norm_num,by norm_num⟩

private noncomputable def cutoff (n j : ℕ) : Space n → ℝ := bump n ∘ dilate n j

private lemma scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

private lemma scale_zero : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private lemma cutoff_good (j : ℕ) : ContDiff ℝ 1 (cutoff n j) ∧ HasCompactSupport (cutoff n j) := by
  refine ⟨(bump n).contDiff.comp (dilate n j).contDiff, ?_⟩
  change HasCompactSupport (fun x : Space n => bump n (scale j • x))
  exact HasCompactSupport.comp_smul (c := scale j) (bump n).hasCompactSupport (scale_pos j).ne'

private lemma part_cutoff (j : ℕ) (i : Fin n) (x : Space n) :
    part i (cutoff n j) x = scale j * part i (bump n) (dilate n j x) := by
  unfold cutoff part
  rw [fderiv_comp x ((bump n).contDiff.differentiable (n := 1) one_ne_zero _) (dilate n j).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  simp [dilate]

private lemma bump_bound (n : ℕ) : ∃ C : ℝ, ∀ i : Fin n, ∀ x, |part i (bump n) x| ≤ C := by
  let b := bump n
  have hd : Continuous (fderiv ℝ (b : Space n → ℝ)) :=
    (b.contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := ((b.hasCompactSupport.fderiv ℝ).norm.isCompact_range hd.norm).bddAbove
  refine ⟨C,fun i x => ?_⟩
  calc |part i b x| ≤ ‖fderiv ℝ (b : Space n → ℝ) x‖ * ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ :=
         by simpa only [Real.norm_eq_abs, part] using
              (fderiv ℝ (b : Space n → ℝ) x).le_opNorm (EuclideanSpace.basisFun (Fin n) ℝ i)
       _ = ‖fderiv ℝ (b : Space n → ℝ) x‖ := by simp
       _ ≤ C := hC (Set.mem_range_self x)

private lemma cutoff_flat (x : Space n) : ∀ᶠ j in atTop, cutoff n j =ᶠ[𝓝 x] 1 := by
  have hzx : Tendsto (fun j => dilate n j x) atTop (𝓝 0) := by
    simpa [dilate] using scale_zero.smul_const x
  filter_upwards [hzx (ball_mem_nhds (0 : Space n) (bump n).rIn_pos)] with j hj
  exact ((bump n).eventuallyEq_one_of_mem_ball hj).comp_tendsto ((dilate n j).continuous.tendsto x)

private lemma cutoffs (hv : Continuous v) (hI : Integrable (fun x => (v x)^2)) :
    ∃ φ : ℕ → Space n → ℝ, (∀ j, ContDiff ℝ 1 (φ j) ∧ HasCompactSupport (φ j)) ∧
      (∀ x, ∀ᶠ j in atTop, φ j =ᶠ[𝓝 x] 1) ∧
      Tendsto (fun j => ∫ x, errorDensity v (φ j) x) atTop (𝓝 0) := by
  obtain ⟨C,hb⟩ := bump_bound n
  refine ⟨cutoff n,cutoff_good,cutoff_flat,?_⟩
  let K := (n:ℝ)*C^2*(∫ x, (v x)^2)
  apply squeeze_zero (fun j => integral_nonneg (err_nonneg _ _)) (g := fun j => (scale j)^2 * K)
  · intro j
    have hi := err_int hv (cutoff_good j).1 (cutoff_good j).2
    calc (∫ x, errorDensity v (cutoff n j) x) ≤ ∫ x, ((scale j)^2*((n:ℝ)*C^2))*(v x)^2 := by
           apply integral_mono hi (hI.const_mul _)
           intro x
           have hsq (i : Fin n) : (part i (cutoff n j) x)^2 ≤ (scale j)^2*C^2 := by
             rw [part_cutoff,mul_pow]
             apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
             exact sq_le_sq' (abs_le.mp (hb i _)).1 (abs_le.mp (hb i _)).2
           unfold errorDensity
           calc _ ≤ (v x)^2 * (∑ _i : Fin n, (scale j)^2*C^2) := by gcongr; exact hsq _
                _ = _ := by simp; ring
         _ = (scale j)^2*K := by rw [integral_const_mul]; dsimp [K]; ring
  · simpa using (scale_zero.pow 2).mul_const K

private lemma nonpositive (hV : Continuous V) (hu : RealMode V 0 u) (hpos : ∀ x, 0 < u x)
    (hv : RealMode V l v) (hl : l ≤ 0) :
    (∃ c : ℝ, ∀ x, v x = c*u x) ∧ (l < 0 → v = 0) := by
  let q := v/u
  have hq : ContDiff ℝ 1 q :=
    (hv.1.of_le (by norm_num) : ContDiff ℝ 1 v).div (hu.1.of_le (by norm_num)) (fun x => (hpos x).ne')
  obtain ⟨φ,hφ,hflat,herr⟩ := cutoffs hv.1.continuous hv.2.1
  let F (j : ℕ) (x : Space n) := errorDensity u (q * φ j) x - l*(v x*φ j x)^2
  let G (x : Space n) := errorDensity u q x - l*(v x)^2
  have hnn (j x) : 0 ≤ F j x := sub_nonneg.mpr <|
    (mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg _)).trans (err_nonneg ..)
  have hi (j : ℕ) : Integrable (fun x => (v x*φ j x)^2) := by
    have hh : HasCompactSupport (v * φ j) := (hφ j).2.mul_left
    refine (((hv.1.continuous.mul (hφ j).1.continuous).pow 2).integrable_of_hasCompactSupport ?_)
    simp_rw [sq]
    exact hh.mul_right
  have hei (j : ℕ) : Integrable (errorDensity u (q*φ j)) :=
    err_int hu.1.continuous (hq.mul (hφ j).1) (hφ j).2.mul_left
  have hident (j : ℕ) : (∫ x, F j x) = ∫ x, errorDensity v (φ j) x := by
    have ht : u * (q * φ j) = v*φ j := by
      funext x
      simp only [q, Pi.mul_apply, Pi.div_apply]
      field_simp [(hpos x).ne']
    have e₀ := localized hV hu (w := q*φ j) (hq.mul (hφ j).1) (hφ j).2.mul_left
    have e := localized hV hv (hφ j).1 (hφ j).2
    rw [ht,zero_mul,zero_add] at e₀
    dsimp only [F]
    rw [integral_sub (hei j) ((hi j).const_mul _), integral_const_mul]
    linarith
  have hG : G = 0 := by
    refine flat_limit (F := F) ?_ (fun x => ?_) hnn
      (fun j => (hei j).sub ((hi j).const_mul _)) ?_ ?_
    · exact ((hu.1.continuous.pow 2).mul (continuous_finsetSum _ fun i _ =>
        (part_cont hq i).pow 2)).sub (continuous_const.mul (hv.1.continuous.pow 2))
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg _)).trans (err_nonneg ..))
    · simpa only [hident] using herr
    · intro x
      filter_upwards [hflat x] with j hj
      have heq : q*φ j =ᶠ[𝓝 x] q := by simpa using (Filter.EventuallyEq.refl (𝓝 x) q).mul hj
      have d (i : Fin n) : part i (q*φ j) x = part i q x :=
        congrArg (fun k : Space n →L[ℝ] ℝ => k _) heq.fderiv_eq
      simp [F,G,errorDensity,d,show φ j x = 1 from hj.eq_of_nhds]
  have zeros (x : Space n) : errorDensity u q x = 0 ∧ l*(v x)^2 = 0 := by
    have hx : errorDensity u q x - l*(v x)^2 = 0 := congrFun hG x
    have hnu := err_nonneg u q x
    have hnv := mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg (v x))
    constructor <;> linarith
  constructor
  · have deriv_zero (x : Space n) : fderiv ℝ q x = 0 := by
      have he := (zeros x).1
      change (u x)^2 * (∑ i, (part i q x)^2) = 0 at he
      have hsum := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (hpos x).ne')
      have each := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (part i q x))).mp hsum
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
      intro i
      exact sq_eq_zero_iff.mp (each i (Finset.mem_univ _))
    refine ⟨q 0, fun x => ?_⟩
    exact (div_eq_iff (hpos x).ne').mp <|
      is_const_of_fderiv_eq_zero (hq.differentiable one_ne_zero) deriv_zero x 0
  · intro hlt
    funext x
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (zeros x).2).resolve_left hlt.ne)

end OMA.P_mo_161706

open OMA.S_mo_161706 OMA.P_mo_161706 in
theorem OMA.solution : type_of% @OMA.S_mo_161706.main := by
  intro n _ V u hV hu hp
  constructor
  · intro l f hf hn
    by_contra! h
    have h₁ := (nonpositive hV hu hp hf.1 h.le).2 h
    have h₂ := (nonpositive hV hu hp hf.2 h.le).2 h
    exact hn (funext fun x => Complex.ext (congrFun h₁ x) (congrFun h₂ x))
  · intro f hf
    obtain ⟨a,ha⟩ := (nonpositive hV hu hp hf.1 le_rfl).1
    obtain ⟨b,hb⟩ := (nonpositive hV hu hp hf.2 le_rfl).1
    refine ⟨⟨a,b⟩,fun x => Complex.ext ?_ ?_⟩
    · simpa using ha x
    · simpa using hb x

