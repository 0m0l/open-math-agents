import OMAStatements.S_mo_423221

open MeasureTheory Set Real Filter
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace OMA.S_mo_423221

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {f g m : ℝ → α → ℝ} {I : Set ℝ} {t l r : ℝ}

lemma cut_cont (hi : ∀ s ∈ I, Integrable (f s) μ)
    (hp : ∀ s ∈ I, ∀ x, 0 ≤ f s x)
    (hc : ∀ x, ContinuousOn (fun s => f s x) I) (ht : t ∈ I) :
    Tendsto (fun s => ∫ x, min (f s x) (f t x) ∂μ) (𝓝[I] t) (𝓝 (∫ x, f t x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (f t) _ _ (hi t ht)
  · exact ae_of_all _ fun x => by
      simpa only [min_self] using (hc x t ht).tendsto.min (tendsto_const_nhds (x := f t x))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((hi s hs).inf (hi t ht)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_of_all _ (fun x => by
      rw [norm_of_nonneg (le_min (hp s hs x) (hp t ht x))]
      exact min_le_right _ _)

lemma moving_cont (hf : ∀ s ∈ I, Integrable (f s) μ)
    (hm : ∀ s ∈ I, Integrable (m s) μ)
    (hb : ∀ s ∈ I, ∀ x, |f s x| ≤ m s x)
    (hcf : ∀ x, ContinuousOn (fun s => f s x) I)
    (hcm : ∀ x, ContinuousOn (fun s => m s x) I)
    (he : ∀ s ∈ I, ∀ u ∈ I, (∫ x, m s x ∂μ) = ∫ x, m u x ∂μ) :
    ContinuousOn (fun s => ∫ x, f s x ∂μ) I := by
  intro t ht
  have h₁ := cut_cont (f := fun s x => m s x + f s x)
    (fun s hs => (hm s hs).add (hf s hs))
    (fun s hs x => by linarith [(abs_le.mp (hb s hs x)).1])
    (fun x => (hcm x).add (hcf x)) ht
  have h₂ := cut_cont (f := fun s x => m s x - f s x)
    (fun s hs => (hm s hs).sub (hf s hs))
    (fun s hs x => sub_nonneg.mpr (le_abs_self _ |>.trans (hb s hs x)))
    (fun x => (hcm x).sub (hcf x)) ht
  have h₃ := h₁.sub (tendsto_const_nhds (x := ∫ x, m t x ∂μ))
  have h₄ := (tendsto_const_nhds (x := ∫ x, m t x ∂μ)).sub h₂
  rw [integral_add (hm t ht) (hf t ht),add_sub_cancel_left] at h₃
  rw [integral_sub (hm t ht) (hf t ht),sub_sub_cancel] at h₄
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₃ h₄
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hl := integral_mono (((hm s hs).add (hf s hs)).inf ((hm t ht).add (hf t ht)))
      ((hm s hs).add (hf s hs)) inf_le_left
    change (∫ x, min (m s x + f s x) (m t x + f t x) ∂μ) ≤
      (∫ x, m s x + f s x ∂μ) at hl
    rw [integral_add (hm s hs) (hf s hs),he s hs t ht] at hl
    exact sub_le_iff_le_add'.mpr hl
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hl := integral_mono (((hm s hs).sub (hf s hs)).inf ((hm t ht).sub (hf t ht)))
      ((hm s hs).sub (hf s hs)) inf_le_left
    change (∫ x, min (m s x - f s x) (m t x - f t x) ∂μ) ≤
      (∫ x, m s x - f s x ∂μ) at hl
    rw [integral_sub (hm s hs) (hf s hs),he s hs t ht] at hl
    exact le_sub_comm.mp hl

end

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {f g m : ℝ → α → ℝ} {I : Set ℝ} {t l r : ℝ}

lemma integrate_rate [SFinite μ] (hg : Measurable (Function.uncurry g))
    (hi : ∀ t ∈ I, Integrable (f t) μ)
    (hj : ∀ t ∈ I, Integrable (g t) μ)
    (hm : ∀ t ∈ I, Integrable (m t) μ)
    (hb : ∀ t ∈ I, ∀ x, |g t x| ≤ m t x)
    (he : ∀ t ∈ I, ∀ u ∈ I, (∫ x, m t x ∂μ) = ∫ x, m u x ∂μ)
    (hc : ∀ x, ContinuousOn (fun t => g t x) I)
    (hd : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => f s x) (g t x) t)
    (hlr : l ≤ r) (hs : Icc l r ⊆ I) :
    (∫ t in l..r, ∫ x, g t x ∂μ) = (∫ x, f r x ∂μ) - ∫ x, f l x ∂μ := by
  have hl := hs (left_mem_Icc.mpr hlr)
  have hr := hs (right_mem_Icc.mpr hlr)
  have hI : ∀ᵐ t ∂volume.restrict (Ioc l r), t ∈ I :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => hs (Ioc_subset_Icc_self h)
  have hprod : Integrable (Function.uncurry g) ((volume.restrict (Ioc l r)).prod μ) := by
    rw [integrable_prod_iff hg.aestronglyMeasurable]
    refine ⟨hI.mono (fun t ht => hj t ht),?_⟩
    have hi' : Integrable (fun _ : ℝ => ∫ x, m l x ∂μ) (volume.restrict (Ioc l r)) :=
      integrableOn_const (by simp)
    refine hi'.mono' hg.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards [hI] with t ht
    rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),he l hl t ht]
    exact integral_mono (hj t ht).norm (hm t ht) (fun x => hb t ht x)
  rw [intervalIntegral.integral_of_le hlr,integral_integral_swap hprod,
    ← integral_sub (hi r hr) (hi l hl)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (∫ s in Ioc l r, g s x) = _
  rw [← intervalIntegral.integral_of_le hlr]
  rw [← uIcc_of_le hlr] at hs
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (hs ht) x) ((hc x).mono hs).intervalIntegrable

lemma exchange [SFinite μ] (ht : t ∈ Ioo l r) (hg : Measurable (Function.uncurry g))
    (hi : ∀ s ∈ Icc l r, Integrable (f s) μ)
    (hj : ∀ s ∈ Icc l r, Integrable (g s) μ)
    (hm : ∀ s ∈ Icc l r, Integrable (m s) μ)
    (hb : ∀ s ∈ Icc l r, ∀ x, |g s x| ≤ m s x)
    (he : ∀ s ∈ Icc l r, ∀ u ∈ Icc l r, (∫ x, m s x ∂μ) = ∫ x, m u x ∂μ)
    (hc : ∀ x, ContinuousOn (fun s => g s x) (Icc l r))
    (hmc : ∀ x, ContinuousOn (fun s => m s x) (Icc l r))
    (hd : ∀ s ∈ Icc l r, ∀ x, HasDerivAt (fun v => f v x) (g s x) s) :
    HasDerivAt (fun s => ∫ x, f s x ∂μ) (∫ x, g t x ∂μ) t := by
  have hc' := moving_cont hj hm hb hc hmc he
  have hsub : uIcc l t ⊆ Icc l r := by
    rw [uIcc_of_le ht.1.le]
    exact Icc_subset_Icc_right ht.2.le
  have hd' := intervalIntegral.integral_hasDerivAt_right (hc'.mono hsub).intervalIntegrable
    hg.stronglyMeasurable.integral_prod_right.stronglyMeasurableAtFilter
    (hc'.continuousAt (Icc_mem_nhds ht.1 ht.2))
  apply (hd'.add_const (∫ x, f l x ∂μ)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact (sub_add_cancel _ _).symm.trans
    (congrArg (· + (∫ x, f l x ∂μ))
      (integrate_rate hg hi hj hm hb he hc hd hs.1 (Icc_subset_Icc_right hs.2)).symm)

end

section

variable {d : ℕ} {b : E d → E d} {V : E d → ℝ} {P : Measure (E d)}
  {t l r c C : ℝ}

lemma gaussian (hc : 0 < c) : Integrable (fun x : E d => exp (-c * ‖x‖^2)) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (c : ℂ)) (by simpa using hc) 0 (0 : E d)
  convert hi.norm using 1
  ext x
  simp [Complex.norm_exp,pow_two]

lemma weight_nonneg (b : E d → E d) (u : E d) : 0 ≤ weight b u := by
  unfold weight
  positivity

noncomputable def broad (c : ℝ) (b : E d → E d) (t : ℝ) (x u : E d) :=
  weight b u * exp (-c * ‖x-u+t • b u‖^2)

noncomputable def envelope (c : ℝ) (P : Measure (E d)) (b : E d → E d) (t : ℝ) (x : E d) :=
  ∫ u, broad c b t x u ∂P

lemma broad_nonneg (c : ℝ) (b : E d → E d) (t : ℝ) (x u : E d) :
    0 ≤ broad c b t x u :=
  mul_nonneg (weight_nonneg b u) (exp_pos _).le

lemma broad_le (hc : 0 < c) (b : E d → E d) (t : ℝ) (x u : E d) :
    broad c b t x u ≤ weight b u := by
  exact mul_le_of_le_one_right (weight_nonneg _ _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)))

lemma broad_int (hb : Measurable b) (hw : Integrable (weight b) P)
    (hc : 0 < c) (t : ℝ) (x : E d) : Integrable (broad c b t x) P := by
  have hm : Measurable (broad c b t x) := by unfold broad weight; fun_prop
  apply hw.mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun u => by
    rw [norm_of_nonneg (broad_nonneg _ _ _ _ _)]
    exact broad_le hc _ _ _ _

lemma envelope_cont (hb : Measurable b) (hw : Integrable (weight b) P)
    (hc : 0 < c) (x : E d) (I : Set ℝ) :
    ContinuousOn (fun t => envelope c P b t x) I := by
  apply continuousOn_of_dominated (F := fun t u => broad c b t x u) _ _ hw
  · exact ae_of_all _ fun u => by unfold broad; fun_prop
  · exact fun t _ => (broad_int hb hw hc t x).aestronglyMeasurable
  exact fun t _ => ae_of_all _ fun u => by
    rw [norm_of_nonneg (broad_nonneg _ _ _ _ _)]
    exact broad_le hc _ _ _ _

end

section

variable {d : ℕ} {b : E d → E d} {V : E d → ℝ} {P : Measure (E d)}
  {t l r c C : ℝ}
variable [IsProbabilityMeasure P]

lemma broad_mass (c : ℝ) (b : E d → E d) (t : ℝ) (u : E d) :
    (∫ x, broad c b t x u) = weight b u * ∫ x : E d, exp (-c * ‖x‖^2) := by
  unfold broad
  rw [integral_const_mul]
  congr 1
  simp_rw [show ∀ x y z : E d, x-y+z = x-(y-z) by intros; abel]
  exact integral_sub_right_eq_self (fun x : E d => exp (-c * ‖x‖^2)) _

lemma broad_prod (hb : Measurable b) (hw : Integrable (weight b) P)
    (hc : 0 < c) (t : ℝ) :
    Integrable (Function.uncurry (broad c b t)) (volume.prod P) := by
  have hm : Measurable (Function.uncurry (broad c b t)) := by
    unfold Function.uncurry broad weight
    fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun u => ?_
    change Integrable (fun x => weight b u * exp (-c * ‖x-u+t • b u‖^2))
    simp_rw [show ∀ x y z : E d, x-y+z = x-(y-z) by intros; abel]
    exact ((gaussian hc).comp_sub_right _).const_mul _
  · change Integrable (fun u => ∫ x, ‖broad c b t x u‖) P
    simp_rw [norm_of_nonneg (broad_nonneg _ _ _ _ _),broad_mass]
    exact hw.mul_const _

lemma envelope_int (hb : Measurable b) (hw : Integrable (weight b) P)
    (hc : 0 < c) (t : ℝ) : Integrable (envelope c P b t) :=
  (broad_prod hb hw hc t).integral_prod_left

lemma envelope_eq (hb : Measurable b) (hw : Integrable (weight b) P)
    (hc : 0 < c) (s t : ℝ) :
    (∫ x, envelope c P b s x) = ∫ x, envelope c P b t x := by
  unfold envelope
  rw [integral_integral_swap (broad_prod hb hw hc s),
    integral_integral_swap (broad_prod hb hw hc t)]
  simp_rw [broad_mass]

end

section

variable {d : ℕ} {b : E d → E d} {V : E d → ℝ} {P : Measure (E d)}
  {t l r c C : ℝ}

lemma kernel_deriv (ht : 0 < t) (b : E d → E d) (x u : E d) :
    HasDerivAt (fun s => kernel b s x u) (speed b t x u) t := by
  have hz : HasDerivAt (fun s : ℝ => x-u+s • b u) (b u) t := by
    simpa using ((hasDerivAt_id' t).smul_const (b u)).const_add (x-u)
  have hn := hz.norm_sq.div ((hasDerivAt_id' t).const_mul 4) (by dsimp; positivity)
  have hp := (((hasDerivAt_id' t).const_mul (4*π)).log (by dsimp; positivity)).const_mul
    (-(d : ℝ)/2)
  convert! (hp.sub hn).exp using 1
  unfold speed kernel
  dsimp
  have hπ := pi_pos
  congr 1
  field_simp
  ring

lemma speed_cont (hl : 0 < l) (b : E d → E d) (x u : E d) :
    ContinuousOn (fun t => speed b t x u) (Icc l r) := by
  intro t h
  have ht : 0 < t := hl.trans_le h.1
  apply ContinuousAt.continuousWithinAt
  simp only [speed,kernel]
  fun_prop (disch := positivity)

lemma kernel_meas (hb : Measurable b) (t : ℝ) (x : E d) :
    Measurable (kernel b t x) := by
  unfold kernel
  fun_prop

lemma speed_meas (hb : Measurable b) (t : ℝ) (x : E d) :
    Measurable (speed b t x) := by
  unfold speed kernel
  fun_prop

lemma rho_meas [IsProbabilityMeasure P] (hb : Measurable b) :
    Measurable (Function.uncurry (rho P b)) := by
  have h : Measurable (Function.uncurry (fun z : ℝ × E d => kernel b z.1 z.2)) := by
    unfold Function.uncurry kernel
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

lemma rate_meas [IsProbabilityMeasure P] (hb : Measurable b) (hv : Measurable V) :
    Measurable (Function.uncurry (rate P b V)) := by
  have h : Measurable (Function.uncurry (fun z : ℝ × E d => speed b z.1 z.2)) := by
    unfold Function.uncurry speed kernel
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable.mul
    ((measurable_const.add (rho_meas hb).log).add (hv.comp measurable_snd))

end

section

variable {d : ℕ} {b : E d → E d} {V : E d → ℝ} {P : Measure (E d)}
  {t l r c C : ℝ}

structure Window (d : ℕ) (C t : ℝ) : Prop where
  pos : 0 < t
  one : 1 ≤ C
  cap : t ≤ C
  sq : t^2 ≤ C
  pref : |-(d : ℝ)/2 * log (4*π*t)| ≤ C
  coef : (d : ℝ)/(2*t) ≤ C
  lin : 1/(2*t) ≤ C
  quad : 1/(4*t^2) ≤ C

lemma window_exists (d : ℕ) (hl : 0 < l) (r : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc l r, Window d C t := by
  let f := fun t : ℝ => 1 + t + t^2 + |-(d : ℝ)/2 * log (4*π*t)| +
    (d : ℝ)/(2*t) + 1/(2*t) + 1/(4*t^2)
  have hc : ContinuousOn f (Icc l r) := by
    intro t h
    have ht : 0 < t := hl.trans_le h.1
    apply ContinuousAt.continuousWithinAt
    unfold f
    fun_prop (disch := positivity)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 K,le_max_left _ _,fun t h => ?_⟩
  have ht : 0 < t := hl.trans_le h.1
  have he := (le_abs_self _).trans ((hK t h).trans (le_max_right 1 K))
  unfold f at he
  have h₁ : 0 ≤ |-(d : ℝ)/2 * log (4*π*t)| := abs_nonneg _
  have h₂ : 0 ≤ (d : ℝ)/(2*t) := by positivity
  have h₃ : 0 ≤ 1/(2*t) := by positivity
  have h₄ : 0 ≤ 1/(4*t^2) := by positivity
  exact ⟨ht,le_max_left _ _,by linarith [sq_nonneg t],by linarith,by linarith [sq_nonneg t],
    by linarith [sq_nonneg t],by linarith [sq_nonneg t],by linarith [sq_nonneg t]⟩

lemma Window.Cpos (h : Window d C t) : 0 < C := zero_lt_one.trans_le h.one

lemma Window.score (h : Window d C t) (z v : E d) :
    |-(d : ℝ)/(2*t) - ⟪z,v⟫/(2*t) + ‖z‖^2/(4*t^2)| ≤
      3*C * (1+‖z‖^2) * (1+‖v‖) := by
  have ht := h.pos
  have hC := h.Cpos
  have hn : ‖z‖ ≤ 1+‖z‖^2 := by nlinarith [sq_nonneg (‖z‖-1)]
  have hp := abs_real_inner_le_norm z v
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_sub _ _) le_rfl)
  rw [abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (by positivity : 0 < 2*t),
    abs_div,abs_of_pos (by positivity : 0 < 2*t),abs_of_nonneg (by positivity : 0 ≤ ‖z‖^2/(4*t^2))]
  calc
    _ ≤ C + ((1+‖z‖^2)*‖v‖)*C + ‖z‖^2*C := by
      have h1 := mul_le_mul_of_nonneg_right
        (hp.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v))) hC.le
      refine add_le_add (add_le_add h.coef ?_) ?_
      · rw [div_eq_mul_one_div]
        exact (mul_le_mul_of_nonneg_left h.lin (abs_nonneg _)).trans h1
      · rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left h.quad (sq_nonneg _)
    _ ≤ _ := by
      nlinarith [mul_nonneg (mul_nonneg hC.le (sq_nonneg ‖z‖)) (norm_nonneg v),
        mul_nonneg hC.le (norm_nonneg v),mul_nonneg hC.le (sq_nonneg ‖z‖)]

end

section

variable {d : ℕ} {b : E d → E d} {V : E d → ℝ} {P : Measure (E d)}
  {t l r c C : ℝ}

lemma shift_sq (ht : 0 < t) (x u v : E d) :
    ‖x-u+t • v‖^2 ≤ 3 * (‖x‖^2 + ‖u‖^2 + t^2*‖v‖^2) := by
  have h := (norm_add_le (x-u) (t • v)).trans
    (add_le_add (norm_sub_le x u) le_rfl)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith [sq_nonneg (‖x‖-‖u‖),sq_nonneg (‖x‖-t*‖v‖),sq_nonneg (‖u‖-t*‖v‖)]

lemma Window.transport (h : Window d C t) (x u v : E d) :
    1+‖x‖^2 ≤ 4*C * (1+‖x-u+t • v‖^2) * (1+‖u‖^2+‖v‖^2) := by
  let z := x-u+t • v
  have he := shift_sq h.pos z (-u) (-v)
  rw [smul_neg,norm_neg,norm_neg,show z - -u + -(t • v) = x by unfold z; abel] at he
  have hC := h.Cpos
  calc
    _ ≤ 1 + 3 * (‖z‖^2 + ‖u‖^2 + t^2*‖v‖^2) := add_le_add le_rfl he
    _ ≤ 4*C * (1+‖z‖^2 + ‖u‖^2+‖v‖^2) := by
      nlinarith [h.one,mul_le_mul_of_nonneg_right h.sq (sq_nonneg ‖v‖),
        mul_le_mul_of_nonneg_right h.one (sq_nonneg ‖u‖),
        mul_le_mul_of_nonneg_right h.one (sq_nonneg ‖z‖),
        mul_nonneg hC.le (sq_nonneg ‖v‖)]
    _ ≤ _ := by
      rw [mul_assoc (4*C)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change _ ≤ (1+‖z‖^2)*(1+‖u‖^2+‖v‖^2)
      nlinarith [mul_nonneg (sq_nonneg ‖z‖) (add_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖))]

lemma Window.rough (h : Window d C t) (x u v : E d) :
    ‖x-u+t • v‖^2 / (4*t) ≤ 3*C^2 * (‖x‖^2+‖u‖^2+‖v‖^2) := by
  have ht := h.pos
  have hC := h.Cpos
  have hc : 1/(4*t) ≤ C := (one_div_le_one_div_of_le (by positivity) (show 2*t ≤ 4*t by
    linarith)).trans h.lin
  rw [div_eq_mul_one_div]
  have ht' : ‖x‖^2 + ‖u‖^2 + t^2*‖v‖^2 ≤ C*(‖x‖^2+‖u‖^2+‖v‖^2) := by
    nlinarith [mul_le_mul_of_nonneg_right h.sq (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_right h.one (add_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖u‖))]
  apply (mul_le_mul ((shift_sq ht x u v).trans
    (mul_le_mul_of_nonneg_left ht' (by norm_num))) hc (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end

section

variable {d : ℕ} {b : E d → E d} {V : E d → ℝ} {P : Measure (E d)}
  {t l r c C : ℝ}

noncomputable def width (C : ℝ) := 1/(8*C)
noncomputable def factor (C : ℝ) := (1+2/width C)^2 * exp C

lemma width_pos (h : 0 < C) : 0 < width C := by unfold width; positivity

lemma factor_pos (h : 0 < C) : 0 < factor C := by unfold factor width; positivity

lemma absorb {q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) :
    (1+q)^2 ≤ (1+2/c)^2 * exp (c*q) := by
  have hu : 1+q ≤ (1+2/c) * exp (c*q/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (c*q/2)) (by positivity))
    field_simp
    nlinarith [mul_nonneg (sq_nonneg c) hq]
  rw [show c*q = c*q/2 + c*q/2 by ring,exp_add,← pow_two,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hu 2

lemma Window.absorb (h : Window d C t) (b : E d → E d) (x u : E d) :
    (1+‖x-u+t • b u‖^2)^2 * kernel b t x u ≤
      factor C * exp (-width C * ‖x-u+t • b u‖^2) := by
  let q := ‖x-u+t • b u‖^2
  have hc := width_pos h.Cpos
  have ht := h.pos
  have hC := h.Cpos
  have hl : width C * q + width C * q ≤ q/(4*t) := by
    unfold width
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h.cap (show 0 ≤ q by unfold q; positivity)]
  unfold kernel factor
  apply (mul_le_mul_of_nonneg_right (OMA.S_mo_423221.absorb hc (sq_nonneg _))
    (exp_pos _).le).trans
  rw [mul_assoc,mul_assoc _ (exp C),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp]
  unfold q at hl
  linarith [(abs_le.mp h.pref).2]

lemma Window.score_one (h : Window d C t) (z v : E d) :
    1 + |-(d : ℝ)/(2*t) - ⟪z,v⟫/(2*t) + ‖z‖^2/(4*t^2)| ≤
      4*C * (1+‖z‖^2) * (1+‖v‖) := by
  have h₁ : 1 ≤ C * (1+‖z‖^2) * (1+‖v‖) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h.one (le_add_of_nonneg_right (sq_nonneg _)))
    (le_add_of_nonneg_right (norm_nonneg _))
  linarith [h.score z v]

end

section

variable {d : ℕ} {b : E d → E d} {V : E d → ℝ} {P : Measure (E d)}
  {t l r c C : ℝ}

noncomputable def scale (C : ℝ) := (4*C)^2 * factor C

lemma scale_pos (h : 0 < C) : 0 < scale C := by
  have := factor_pos h
  unfold scale
  positivity

lemma kernel_pos (b : E d → E d) (t : ℝ) (x u : E d) : 0 < kernel b t x u := exp_pos _

lemma Window.control (h : Window d C t) (b : E d → E d) (x u : E d) :
    (1+‖x‖^2) * (kernel b t x u + |speed b t x u|) ≤
      scale C * broad (width C) b t x u := by
  let z := x-u+t • b u
  let v := b u
  let A := -(d : ℝ)/(2*t) - ⟪z,v⟫/(2*t) + ‖z‖^2/(4*t^2)
  have hC := h.Cpos
  have hg := kernel_pos b t x u
  change (1+‖x‖^2)*(kernel b t x u + |kernel b t x u * A|) ≤ _
  rw [abs_mul,abs_of_pos hg]
  calc
    _ = (1+‖x‖^2) * (1+|A|) * kernel b t x u := by ring
    _ ≤ (4*C*(1+‖z‖^2)*(1+‖u‖^2+‖v‖^2)) *
        (4*C*(1+‖z‖^2)*(1+‖v‖)) * kernel b t x u := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (h.transport x u v) (h.score_one z v) (by positivity) (by positivity)) hg.le
    _ = ((4*C)^2 * weight b u) * ((1+‖z‖^2)^2 * kernel b t x u) := by
      unfold v weight
      ring
    _ ≤ ((4*C)^2 * weight b u) * (factor C * exp (-width C * ‖z‖^2)) :=
      mul_le_mul_of_nonneg_left (h.absorb b x u) (mul_nonneg (sq_nonneg _) (weight_nonneg b u))
    _ = _ := by unfold scale broad z; ring

lemma Window.simple (h : Window d C t) (b : E d → E d) (x u : E d) :
    kernel b t x u + |speed b t x u| ≤ scale C * weight b u := by
  have hg := kernel_pos b t x u
  apply le_trans _ ((h.control b x u).trans
    (mul_le_mul_of_nonneg_left (broad_le (width_pos h.Cpos) _ _ _ _) (scale_pos h.Cpos).le))
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

lemma Window.k_int (h : Window d C t) (hb : Measurable b) (hw : Integrable (weight b) P)
    (x : E d) : Integrable (kernel b t x) P := by
  apply (hw.const_mul (scale C)).mono' (kernel_meas hb t x).aestronglyMeasurable
  exact ae_of_all _ fun u => by
    rw [norm_of_nonneg (kernel_pos b t x u).le]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (h.simple b x u)

lemma Window.s_int (h : Window d C t) (hb : Measurable b) (hw : Integrable (weight b) P)
    (x : E d) : Integrable (speed b t x) P := by
  apply (hw.const_mul (scale C)).mono' (speed_meas hb t x).aestronglyMeasurable
  exact ae_of_all _ fun u =>
    (le_add_of_nonneg_left (kernel_pos b t x u).le).trans (h.simple b x u)

end

section

variable {d : ℕ} {b : E d → E d} {V : E d → ℝ} {P : Measure (E d)}
  {t l r c C : ℝ}

lemma local_window (d : ℕ) (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Icc (t/2) (2*t), Window d C s :=
  window_exists d (by positivity) _

lemma rho_deriv (hb : Measurable b) (hw : Integrable (weight b) P)
    (ht : 0 < t) (x : E d) :
    Integrable (speed b t x) P ∧
    HasDerivAt (fun s => rho P b s x) (∫ u, speed b t x u ∂P) t := by
  obtain ⟨C,_,h⟩ := local_window d ht
  have hi : Icc (t/2) (2*t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s => kernel b s x)
    (F' := fun s => speed b s x) hi (Eventually.of_forall fun s =>
      (kernel_meas hb s x).aestronglyMeasurable) ((h t (mem_of_mem_nhds hi)).k_int hb hw x)
    (speed_meas hb t x).aestronglyMeasurable ?_ (hw.const_mul (scale C)) ?_
  · exact ae_of_all _ fun u s hs =>
      (le_add_of_nonneg_left (kernel_pos b s x u).le).trans ((h s hs).simple b x u)
  exact ae_of_all _ fun u s hs => kernel_deriv (h s hs).pos _ _ _

variable [IsProbabilityMeasure P]

lemma pos_of_positive {f : E d → ℝ} (hf : Integrable f P) (h : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂P := by
  have hs : Function.support f = univ := eq_univ_iff_forall.mpr fun x => (h x).ne'
  rw [integral_pos_iff_support_of_nonneg (fun x => (h x).le) hf,hs]
  simp

lemma rho_pos (hb : Measurable b) (hw : Integrable (weight b) P)
    (ht : 0 < t) (x : E d) : 0 < rho P b t x := by
  obtain ⟨C,_,h⟩ := local_window d ht
  exact pos_of_positive ((h t ⟨by linarith,by linarith⟩).k_int hb hw x) (kernel_pos _ _ _)

lemma entropy_deriv (hb : Measurable b) (hw : Integrable (weight b) P)
    (ht : 0 < t) (V : E d → ℝ) (x : E d) :
    HasDerivAt (fun s => integrand P b V s x) (rate P b V t x) t := by
  have hp := rho_pos hb hw ht x
  have hd := (rho_deriv hb hw ht x).2
  convert! hd.mul ((hd.log hp.ne').add_const (V x)) using 1
  unfold rate
  field_simp
  ring

end

section

variable {d : ℕ} {b : E d → E d} {V : E d → ℝ} {P : Measure (E d)}
  {t l r c C : ℝ}
variable [IsProbabilityMeasure P]

lemma Window.log_upper (h : Window d C t) (hb : Measurable b) (hw : Integrable (weight b) P)
    (x : E d) : log (rho P b t x) ≤ C := by
  rw [log_le_iff_le_exp (rho_pos hb hw h.pos x)]
  calc
    _ ≤ ∫ _u, exp C ∂P := by
      apply integral_mono (h.k_int hb hw x) (integrable_const _)
      intro u
      apply exp_le_exp.mpr
      exact (sub_le_self _ (div_nonneg (sq_nonneg _) (by have := h.pos; positivity))).trans
        (abs_le.mp h.pref).2
    _ = _ := by simp

noncomputable def minorant (C : ℝ) (b : E d → E d) (u : E d) :=
  exp (-3*C^2*(‖u‖^2 + ‖b u‖^2))

lemma minorant_int (C : ℝ) (hb : Measurable b) : Integrable (minorant C b) P := by
  have hm : Measurable (minorant C b) := by unfold minorant; fun_prop
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  unfold minorant
  rw [norm_of_nonneg (exp_pos _).le]
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) (sq_nonneg _)) (by positivity)

lemma Window.log_lower (h : Window d C t) (hb : Measurable b) (hw : Integrable (weight b) P)
    (x : E d) : -C-3*C^2*‖x‖^2 + log (∫ u, minorant C b u ∂P) ≤ log (rho P b t x) := by
  have hi := minorant_int (P := P) C hb
  have hp := pos_of_positive hi (fun _ => exp_pos _)
  rw [le_log_iff_exp_le (rho_pos hb hw h.pos x),exp_add,exp_log hp,← integral_const_mul]
  apply integral_mono (hi.const_mul _) (h.k_int hb hw x)
  intro u
  change _ * minorant C b u ≤ kernel b t x u
  unfold minorant kernel
  rw [← exp_add,exp_le_exp]
  linarith [h.rough x u (b u),(abs_le.mp h.pref).1]

lemma log_bound (hC : 1 ≤ C) (hb : Measurable b) (hw : Integrable (weight b) P) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t, Window d C t → ∀ x, |log (rho P b t x)| ≤ D * (1+‖x‖^2) := by
  let L := log (∫ u, minorant C b u ∂P)
  have hc : 0 < C := by linarith
  refine ⟨C + 3*C^2 + |L|,by positivity,fun t h x => abs_le.mpr ⟨?_,?_⟩⟩
  · have hl : -C-3*C^2*‖x‖^2 + L ≤ log (rho P b t x) := h.log_lower hb hw x
    nlinarith [neg_le_abs L,mul_nonneg hc.le (sq_nonneg ‖x‖),
      mul_nonneg (abs_nonneg L) (sq_nonneg ‖x‖)]
  · exact (h.log_upper hb hw x).trans
      ((show C ≤ C + 3*C^2 + |L| by nlinarith [abs_nonneg L]).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))))

end

section

variable {d : ℕ} {b : E d → E d} {V : E d → ℝ} {P : Measure (E d)}
  {t l r c C : ℝ}
variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma Window.mixture (h : Window d C t) (hb : Measurable b) (hw : Integrable (weight b) P)
    (x : E d) :
    (1+‖x‖^2) * (rho P b t x + |∫ u, speed b t x u ∂P|) ≤
      scale C * envelope (width C) P b t x := by
  have hi := h.k_int hb hw x
  have hj := h.s_int hb hw x
  have hk := broad_int hb hw (width_pos h.Cpos) t x
  have he := integral_mono (((hi.add hj.abs).const_mul (1+‖x‖^2)))
    (hk.const_mul (scale C)) (fun u => h.control b x u)
  rw [integral_const_mul,integral_const_mul,integral_add' hi hj.abs] at he
  exact le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl abs_integral_le_integral_abs) (by positivity)) he

lemma entropy_control (hC : 1 ≤ C) (hb : Measurable b) (hw : Integrable (weight b) P)
    {B : ℝ} (hB : 0 ≤ B) (hV : ∀ x, |V x| ≤ B * (1+‖x‖^2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t, Window d C t → ∀ x,
      |integrand P b V t x| + |rate P b V t x| ≤ D * envelope (width C) P b t x := by
  obtain ⟨K,hK,hl⟩ := log_bound hC hb hw
  let M := 1+K+B
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M*scale C,mul_nonneg hM (scale_pos (by linarith)).le,fun t ht x => ?_⟩
  have hv := hV x
  have hm := hl t ht x
  have h₁ : |log (rho P b t x) + V x| ≤ M * (1+‖x‖^2) := by
    unfold M
    linarith [abs_add_le (log (rho P b t x)) (V x),sq_nonneg ‖x‖]
  have h₂ : |1 + log (rho P b t x) + V x| ≤ M * (1+‖x‖^2) := by
    unfold M
    rw [add_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_one]
    linarith [abs_add_le (log (rho P b t x)) (V x),sq_nonneg ‖x‖]
  have hp := rho_pos hb hw ht.pos x
  unfold integrand rate
  rw [abs_mul,abs_mul,abs_of_pos hp]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hp.le)
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)))
  rw [← add_mul,mul_comm _ (M * _),mul_assoc M,mul_assoc M]
  exact mul_le_mul_of_nonneg_left (ht.mixture hb hw x) hM

end

section

variable {d : ℕ} {b : E d → E d} {V : E d → ℝ} {P : Measure (E d)}
  {t l r c C : ℝ}
variable [IsProbabilityMeasure P]

lemma rate_cont (hb : Measurable b) (hw : Integrable (weight b) P)
    (V : E d → ℝ) (hl : 0 < l) (x : E d) :
    ContinuousOn (fun t => rate P b V t x) (Icc l r) := by
  obtain ⟨K,_,h⟩ := window_exists d hl r
  have hs : ContinuousOn (fun t => ∫ u, speed b t x u ∂P) (Icc l r) := by
    apply continuousOn_of_dominated (F := fun t => speed b t x) _ _ (hw.const_mul (scale K))
    · exact ae_of_all _ fun u => speed_cont hl b x u
    · exact fun t _ => (speed_meas hb t x).aestronglyMeasurable
    · exact fun t ht => ae_of_all _ fun u =>
        (le_add_of_nonneg_left (kernel_pos b t x u).le).trans ((h t ht).simple b x u)
  have hr : ContinuousOn (fun t => rho P b t x) (Icc l r) :=
    fun t ht => (rho_deriv hb hw (h t ht).pos x).2.continuousAt.continuousWithinAt
  exact hs.mul ((continuousOn_const.add
    (hr.log (fun t ht => (rho_pos hb hw (h t ht).pos x).ne'))).add continuousOn_const)

lemma entropy_int (hb : Measurable b) (hv : Measurable V) (hw : Integrable (weight b) P)
    (h : Window d C t) {D : ℝ} (he : ∀ x, |integrand P b V t x| + |rate P b V t x| ≤
      D * envelope (width C) P b t x) :
    Integrable (integrand P b V t) ∧ Integrable (rate P b V t) := by
  have hi := (envelope_int hb hw (width_pos h.Cpos) t).const_mul D
  have hm : Measurable (rho P b t) := (rho_meas hb).comp (measurable_const.prodMk measurable_id)
  have hn : Measurable (integrand P b V t) := hm.mul (hm.log.add hv)
  have hk : Measurable (rate P b V t) := (rate_meas hb hv).comp
    (measurable_const.prodMk measurable_id)
  exact ⟨hi.mono' hn.aestronglyMeasurable
      (ae_of_all _ fun x => (le_add_of_nonneg_right (abs_nonneg _)).trans (he x)),
    hi.mono' hk.aestronglyMeasurable
      (ae_of_all _ fun x => (le_add_of_nonneg_left (abs_nonneg _)).trans (he x))⟩

end

lemma sufficient :
    ∀ (d : ℕ) (P : Measure (E d)) [IsProbabilityMeasure P]
      (b : E d → E d) (V : E d → ℝ),
      Measurable b → Measurable V → Integrable (weight b) P →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |V x| ≤ C * (1 + ‖x‖^2)) →
      ∀ t > 0, (∀ x, 0 < rho P b t x ∧ Integrable (speed b t x) P ∧
        HasDerivAt (fun s => rho P b s x) (∫ u, speed b t x u ∂P) t ∧
        HasDerivAt (fun s => integrand P b V s x) (rate P b V t x) t) ∧
      Integrable (integrand P b V t) ∧ Integrable (rate P b V t) ∧
      HasDerivAt (fun s => ∫ x, integrand P b V s x) (∫ x, rate P b V t x) t := by
  rintro d P _ b V hb hv hw ⟨B,hB,hV⟩ t ht
  obtain ⟨C,hC,h⟩ := local_window d ht
  obtain ⟨D,_,he⟩ := entropy_control hC hb hw hB hV
  have hwi : ∀ s ∈ Icc (t/2) (2*t), Integrable (integrand P b V s) ∧
      Integrable (rate P b V s) :=
    fun s hs => entropy_int hb hv hw (h s hs) (he s (h s hs))
  have hc := width_pos (show 0 < C by linarith)
  have hI := hwi t ⟨by linarith,by linarith⟩
  refine ⟨fun x => ⟨rho_pos hb hw ht x,(rho_deriv hb hw ht x).1,
    (rho_deriv hb hw ht x).2,entropy_deriv hb hw ht V x⟩,hI.1,hI.2,?_⟩
  apply exchange (m := fun s x => D*envelope (width C) P b s x)
    (show t ∈ Ioo (t/2) (2*t) from ⟨by linarith,by linarith⟩) (rate_meas hb hv)
    (fun s hs => (hwi s hs).1) (fun s hs => (hwi s hs).2)
    (fun s _ => (envelope_int hb hw hc s).const_mul D)
    (fun s hs x => (le_add_of_nonneg_left (abs_nonneg _)).trans (he s (h s hs) x))
    _ (rate_cont hb hw V (by positivity))
    (fun x => continuousOn_const.mul (envelope_cont hb hw hc x _))
    (fun s hs x => entropy_deriv hb hw (h s hs).pos V x)
  intro s _ u _
  rw [integral_const_mul,integral_const_mul,envelope_eq hb hw hc s u]

section

variable {C t : ℝ}

lemma lin_meas : Measurable linear := by unfold linear; fun_prop

lemma Window.bare (h : Window 1 C t) (x u : E 1) :
    |speed linear t x u| ≤ 3*C * factor C * (2*(1+‖u‖^2)) := by
  let z := x-u+t • linear u
  have hv : 1+‖linear u‖ ≤ 2*(1+‖u‖^2) := by
    unfold linear
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    nlinarith [sq_nonneg (‖u‖-1)]
  have hg := kernel_pos linear t x u
  have hC := h.Cpos
  have hl : (1+‖z‖^2) * kernel linear t x u ≤ factor C := by
    apply le_trans _ ((h.absorb linear x u).trans _)
    · exact mul_le_mul_of_nonneg_right (by
        change 1+‖z‖^2 ≤ (1+‖z‖^2)^2
        nlinarith [sq_nonneg ‖z‖,sq_nonneg (‖z‖^2)]) hg.le
    exact mul_le_of_le_one_right (factor_pos hC).le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (width_pos hC).le) (sq_nonneg _)))
  simp only [speed,abs_mul,abs_of_pos hg]
  apply (mul_le_mul_of_nonneg_left (h.score z (linear u)) hg.le).trans
  rw [show kernel linear t x u * (3*C*(1+‖z‖^2)*(1+‖linear u‖)) =
    3*C*((1+‖z‖^2)*kernel linear t x u)*(1+‖linear u‖) by ring]
  have hf := factor_pos hC
  gcongr

variable {P : Measure (E 1)} [IsProbabilityMeasure P]

lemma light_kernel (ht : 0 < t) (x : E 1) : Integrable (kernel linear t x) P := by
  obtain ⟨K,_,h⟩ := local_window 1 ht
  have hh := h t ⟨by linarith,by linarith⟩
  apply (integrable_const (exp K)).mono' (kernel_meas lin_meas t x).aestronglyMeasurable
  refine ae_of_all _ fun u => ?_
  rw [norm_of_nonneg (kernel_pos _ _ _ _).le]
  exact exp_le_exp.mpr ((sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))).trans
    (abs_le.mp hh.pref).2)

lemma light_speed (hi : Integrable (fun u => ‖u‖^2) P)
    (x : E 1) : Integrable (speed linear 1 x) P ∧
    HasDerivAt (fun t => rho P linear t x) (∫ u, speed linear 1 x u ∂P) 1 := by
  obtain ⟨C,_,h⟩ := local_window 1 (show (0 : ℝ) < 1 by norm_num)
  have hn : Icc ((1:ℝ)/2) (2*1) ∈ 𝓝 (1:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s => kernel linear s x)
    (F' := fun s => speed linear s x) hn (Eventually.of_forall fun s =>
      (kernel_meas lin_meas s x).aestronglyMeasurable) (light_kernel zero_lt_one x)
    (speed_meas lin_meas 1 x).aestronglyMeasurable ?_
    ((((integrable_const (1:ℝ)).add hi).const_mul 2).const_mul (3*C * factor C)) ?_
  · exact ae_of_all _ fun u s hs => (h s hs).bare x u
  exact ae_of_all _ fun u s hs => kernel_deriv (h s hs).pos _ _ _

end

section

variable {P : Measure (E 1)} [IsProbabilityMeasure P]

lemma light_deriv (hi : Integrable (fun u => ‖u‖^2) P) (x : E 1) :
    HasDerivAt (fun t => integrand P linear quadratic t x) (rate P linear quadratic 1 x) 1 := by
  have hp : 0 < rho P linear 1 x :=
    pos_of_positive (light_kernel zero_lt_one x) (kernel_pos _ _ _)
  have hd := (light_speed hi x).2
  convert! hd.mul ((hd.log hp.ne').add_const (quadratic x)) using 1
  unfold rate
  field_simp
  ring

lemma logpi_lower : 0 ≤ log (4*π) := log_nonneg (by linarith [pi_gt_three])

lemma logpi_upper : log (4*π) ≤ 15 :=
  (log_le_sub_one_of_pos (by positivity)).trans (by linarith [pi_lt_four])

lemma quad_growth (x : E 1) : |quadratic x| ≤ 8 * (1+‖x‖^2) := by
  unfold quadratic
  exact abs_le.mpr ⟨by linarith [logpi_lower,sq_nonneg ‖x‖],
    by linarith [logpi_upper,sq_nonneg ‖x‖]⟩

lemma light_entropy (hi : Integrable (fun u => ‖u‖^2) P) {t : ℝ} (ht : 0 < t) :
    Integrable (integrand P linear quadratic t) := by
  let T := fun u : E 1 => u-t • linear u
  let zero : E 1 → E 1 := fun _ => 0
  have hm : Measurable T := by unfold T linear; fun_prop
  have hz : Measurable zero := measurable_const
  let := Measure.isProbabilityMeasure_map (μ := P) hm.aemeasurable
  have hw : Integrable (weight zero) (P.map T) := by
    have hwm : Measurable (weight zero) := by unfold weight; fun_prop
    rw [integrable_map_measure hwm.aestronglyMeasurable hm.aemeasurable]
    have hu : Integrable (fun u => 1 + (1-t/2)^2 * ‖u‖^2) P :=
      (integrable_const _).add (hi.const_mul _)
    have he : weight zero ∘ T = fun u => 1 + (1-t/2)^2 * ‖u‖^2 := by
      ext u
      have heq : T u = (1-t/2) • u := by
        unfold T linear
        rw [smul_smul,sub_smul,one_smul,mul_one_div]
      simp [weight,zero,heq,norm_smul,mul_pow]
    rwa [he]
  have hq : Measurable quadratic := by unfold quadratic; fun_prop
  have hi' := (sufficient 1 (P.map T) zero quadratic hz hq hw
    ⟨8,by norm_num,quad_growth⟩ t ht).2.1
  have he : rho (P.map T) zero t = rho P linear t := by
    ext x
    rw [rho,integral_map hm.aemeasurable (kernel_meas hz _ _).aestronglyMeasurable,rho]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      simp only [kernel,T,zero,smul_zero,add_zero]
      rw [show x - (u - t • linear u) = x-u+t • linear u by abel]
  unfold integrand at hi' ⊢
  rwa [he] at hi'

end

section

noncomputable def R (n : ℕ) : ℝ := 512*8^n
noncomputable def prob (n : ℕ) : ℝ := (1-1/512) * (1/512)^n
noncomputable def axis : E 1 := EuclideanSpace.single 0 1
noncomputable def cluster (n : ℕ) := Metric.ball (R n • axis) (1/4)
noncomputable def testBand (n : ℕ) := Metric.ball ((R n/2-2) • axis) (1/4)

lemma axis_norm : ‖axis‖ = 1 := by simp [axis]

lemma R_le (n : ℕ) : 512 ≤ R n := by
  unfold R
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

lemma R_pos (n : ℕ) : 0 < R n := by linarith [R_le n]

lemma R_gap {k n : ℕ} (h : k < n) : 8*R k ≤ R n := by
  have h' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (show k+1 ≤ n by omega)
  unfold R
  rw [pow_succ] at h'
  linarith

lemma R_mono {k n : ℕ} (h : k ≤ n) : R k ≤ R n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)

lemma prob_pos (n : ℕ) : 0 < prob n := by
  unfold prob
  exact mul_pos (by norm_num) (by positivity)

lemma prob_total : HasSum prob 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/512)
    (by norm_num)).mul_left (1-1/512)
  rw [mul_inv_cancel₀ (by norm_num)] at h
  exact h

lemma prob_second (n : ℕ) : prob n * (2*R n)^2 = (1-1/512)*(2*512)^2 * (1/8)^n := by
  unfold prob R
  rw [mul_pow,mul_pow,← pow_mul,mul_comm n, pow_mul]
  have h : ((1:ℝ)/512)^n * (8^2)^n = (1/8)^n := by rw [← mul_pow]; norm_num
  linarith

lemma prob_third (n : ℕ) : 1 ≤ prob n * (R n)^3 := by
  unfold prob R
  rw [mul_pow,← pow_mul,mul_comm n,pow_mul]
  have h : ((1:ℝ)/512)^n * (8^3)^n = 1 := by rw [← mul_pow]; norm_num
  linarith

lemma cluster_est {n : ℕ} {u : E 1} (hu : u ∈ cluster n) :
    R n - 1/4 ≤ ‖u‖ ∧ ‖u‖ ≤ R n + 1/4 := by
  have h := (abs_norm_sub_norm_le u (R n • axis)).trans_lt
    (show ‖u-R n • axis‖ < 1/4 by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hu)
  rw [norm_smul,Real.norm_eq_abs,axis_norm,abs_of_pos (R_pos _),mul_one] at h
  constructor <;> linarith [abs_lt.mp h]

lemma band_est {n : ℕ} {x : E 1} (hx : x ∈ testBand n) :
    R n/2 - 9/4 ≤ ‖x‖ ∧ ‖x‖ ≤ R n/2 - 7/4 := by
  have h := (abs_norm_sub_norm_le x ((R n/2-2) • axis)).trans_lt
    (show ‖x-(R n/2-2) • axis‖ < 1/4 by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hx)
  rw [norm_smul,Real.norm_eq_abs,axis_norm,abs_of_pos (show 0 < R n/2-2 by linarith [R_le n]),mul_one] at h
  constructor <;> linarith [abs_lt.mp h]

end

section

noncomputable def component (n : ℕ) : Measure (E 1) :=
  ENNReal.ofReal (prob n) • ProbabilityTheory.cond volume (cluster n)

noncomputable def mix : Measure (E 1) := Measure.sum component

lemma cluster_meas (n : ℕ) : MeasurableSet (cluster n) := Metric.isOpen_ball.measurableSet

lemma cluster_pos (n : ℕ) : 0 < volume (cluster n) :=
  Metric.isOpen_ball.measure_pos _ ⟨_,Metric.mem_ball_self (by norm_num)⟩

lemma component_mass (n : ℕ) : component n univ = ENNReal.ofReal (prob n) := by
  rw [component,Measure.smul_apply,ProbabilityTheory.cond_apply (cluster_meas _),inter_univ,
    ENNReal.inv_mul_cancel (cluster_pos _).ne' measure_ball_lt_top.ne,smul_eq_mul,mul_one]

instance (n : ℕ) : IsFiniteMeasure (component n) :=
  ⟨by rw [component_mass]; finiteness⟩

lemma component_real (n : ℕ) : (component n).real univ = prob n := by
  rw [measureReal_def,component_mass,ENNReal.toReal_ofReal (prob_pos _).le]

lemma component_ae (n : ℕ) : ∀ᵐ u ∂component n, u ∈ cluster n := by
  rw [ae_iff,component,Measure.smul_apply,ProbabilityTheory.cond_apply (cluster_meas _)]
  rw [show cluster n ∩ {u | u ∉ cluster n} = ∅ by ext; simp]
  simp

instance : IsProbabilityMeasure mix := by
  constructor
  rw [mix,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [component_mass]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (prob_pos n).le) prob_total.summable,
    prob_total.tsum_eq,ENNReal.ofReal_one]

lemma mix_ac : mix ≪ volume :=
  Measure.absolutelyContinuous_sum_left fun _ =>
    ProbabilityTheory.cond_absolutelyContinuous.smul_left _

lemma mix_second : Integrable (fun u => ‖u‖^2) mix := by
  have hb (n : ℕ) : ∀ᵐ u ∂component n, ‖‖u‖^2‖ ≤ (2*R n)^2 := by
    filter_upwards [component_ae n] with u hu
    rw [norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [(cluster_est hu).2,R_le n]) 2
  have hi (n : ℕ) : Integrable (fun u => ‖u‖^2) (component n) :=
    (integrable_const _).mono' (by fun_prop) (hb n)
  refine integrable_sum_measure hi ?_
  have hs := ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num)).mul_left ((1-1/512)*(2*512)^2)).summable
  apply hs.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro n
  apply (integral_mono_ae (hi n).norm (integrable_const _) (hb n)).trans
  rw [integral_const,component_real,smul_eq_mul,prob_second]

end

section

variable {n k : ℕ} {x u : E 1}

lemma lin_center (x u : E 1) :
    x-u+(1:ℝ) • linear u = x-(1/2 : ℝ) • u := by
  unfold linear
  module

lemma lin_lower (x u : E 1) :
    kernel linear 1 x u * (((‖x‖-‖u‖/2)*(‖x‖-3*‖u‖/2)-2)/4) ≤
      speed linear 1 x u := by
  unfold speed
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (kernel_pos _ _ _ _).le
  rw [lin_center,linear,norm_sub_sq_real,real_inner_smul_right,inner_sub_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),Nat.cast_one]
  linarith [(le_abs_self _).trans (abs_real_inner_le_norm x u)]

lemma speed_late (hx : x ∈ testBand n) (hu : u ∈ cluster k) (hn : n ≤ k) :
    kernel linear 1 x u * (R n/8) ≤ speed linear 1 x u := by
  apply le_trans _ (lin_lower x u)
  apply mul_le_mul_of_nonneg_left _ (kernel_pos _ _ _ _).le
  have h₁ : 1 ≤ ‖u‖/2 - ‖x‖ := by
    linarith [(cluster_est hu).1,(band_est hx).2,R_mono hn]
  have h₂ : R n ≤ 3*‖u‖/2 - ‖x‖ := by
    linarith [(cluster_est hu).1,(band_est hx).2,R_mono hn]
  nlinarith [R_le n,mul_le_mul h₁ h₂ (R_pos n).le (by linarith)]

lemma speed_nonneg (hx : x ∈ testBand n) (hu : u ∈ cluster k) :
    0 ≤ speed linear 1 x u := by
  rcases lt_or_ge k n with hn | hn
  · apply le_trans _ (lin_lower x u)
    refine mul_nonneg (kernel_pos _ _ _ _).le ?_
    have h₁ : 2 ≤ ‖x‖ - ‖u‖/2 := by
      linarith [(cluster_est hu).2,(band_est hx).1,R_gap hn,R_le n]
    have h₂ : 2 ≤ ‖x‖ - 3*‖u‖/2 := by
      linarith [(cluster_est hu).2,(band_est hx).1,R_gap hn,R_le n]
    nlinarith [mul_le_mul h₁ h₂ (by norm_num) (by linarith)]
  · exact le_trans (mul_nonneg (kernel_pos _ _ _ _).le (div_nonneg (R_pos n).le (by norm_num)))
      (speed_late hx hu hn)

end

section

variable {n k : ℕ} {x u : E 1}

lemma own_kernel (hx : x ∈ testBand n) (hu : u ∈ cluster n) :
    exp (-11) ≤ kernel linear 1 x u := by
  have h₁ := Metric.mem_ball.mp hx
  have h₂ := Metric.mem_ball.mp hu
  rw [dist_eq_norm] at h₁ h₂
  have he : x - (1/2:ℝ) • u = x - (R n/2-2) • axis -
      (1/2:ℝ) • (u - R n • axis) - (2:ℝ) • axis := by module
  have h₃ : ‖x-(1/2:ℝ) • u‖ ≤ 3 := by
    rw [he]
    apply (norm_sub_le _ _).trans
    apply le_trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [norm_smul,norm_smul,axis_norm,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by norm_num : 0 < (1/2:ℝ)),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  rw [kernel,lin_center,exp_le_exp,Nat.cast_one,mul_one]
  linarith [pow_le_pow_left₀ (norm_nonneg _) h₃ 2,logpi_upper]

lemma component_lower (n : ℕ) {f : E 1 → ℝ} {a : ℝ} (hi : Integrable f mix)
    (hp : ∀ᵐ u ∂mix, 0 ≤ f u) (h : ∀ u ∈ cluster n, a ≤ f u) :
    prob n * a ≤ ∫ u, f u ∂mix := by
  have he : component n ≤ mix := Measure.le_sum component n
  apply le_trans _ (integral_mono_measure he hp hi)
  have hl := integral_mono_ae (integrable_const a) (hi.mono_measure he)
    ((component_ae n).mono h)
  rwa [integral_const,component_real,smul_eq_mul] at hl

lemma own_rho (hx : x ∈ testBand n) :
    prob n * exp (-11) ≤ rho mix linear 1 x :=
  component_lower n (light_kernel zero_lt_one x)
    (ae_of_all _ fun _ => (kernel_pos _ _ _ _).le) (fun _ hu => own_kernel hx hu)

lemma own_speed (hx : x ∈ testBand n) :
    prob n * (exp (-11) * (R n/8)) ≤ ∫ u, speed linear 1 x u ∂mix := by
  apply component_lower n (light_speed mix_second x).1
  · rw [mix,Measure.ae_sum_iff]
    exact fun k => (component_ae k).mono fun _ hu => speed_nonneg hx hu
  intro u hu
  exact (mul_le_mul_of_nonneg_right (own_kernel hx hu)
    (div_nonneg (R_pos n).le (by norm_num))).trans (speed_late hx hu le_rfl)

end

section

variable {n k : ℕ} {x u : E 1}

lemma own_factor (hx : x ∈ testBand n) :
    R n ^ 2 / 72 ≤ 1 + log (rho mix linear 1 x) + quadratic x := by
  have hp := prob_pos n
  have hr := R_pos n
  have hl := log_le_log (mul_pos hp (exp_pos _)) (own_rho hx)
  rw [log_mul hp.ne' (exp_pos _).ne',log_exp] at hl
  have h := log_nonneg (prob_third n)
  rw [log_mul hp.ne' (pow_ne_zero _ hr.ne'),log_pow] at h
  push_cast at h
  have h₁ : R n/3 ≤ ‖x‖ := by linarith [(band_est hx).1,R_le n]
  have h₂ : 512*R n ≤ R n ^ 2 := by nlinarith [R_le n]
  unfold quadratic
  linarith [logpi_lower,pow_le_pow_left₀ (div_nonneg hr.le (by norm_num)) h₁ 2,
    R_le n,log_le_sub_one_of_pos hr]

lemma own_rate (hx : x ∈ testBand n) :
    exp (-11) / 576 ≤ rate mix linear quadratic 1 x := by
  have hp := prob_pos n
  have hr := R_pos n
  apply le_trans _ (mul_le_mul (own_speed hx) (own_factor hx) (by positivity)
    ((show 0 ≤ prob n * (exp (-11) * (R n/8)) by positivity).trans (own_speed hx)))
  linarith [mul_le_mul_of_nonneg_left (prob_third n) (exp_pos (-11)).le]

lemma band_disjoint : Pairwise (Function.onFun Disjoint testBand) := by
  intro n k h
  apply disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne h with h | h
  · linarith [(band_est hx).2,(band_est hy).1,R_gap h,R_le n]
  · linarith [(band_est hx).1,(band_est hy).2,R_gap h,R_le k]

lemma band_infinite : volume (⋃ n, testBand n) = ∞ := by
  rw [measure_iUnion band_disjoint fun _ => Metric.isOpen_ball.measurableSet]
  unfold testBand
  simp_rw [Measure.addHaar_ball_center]
  apply ENNReal.tsum_const_eq_top_of_ne_zero
  exact (Metric.isOpen_ball.measure_pos volume
    ⟨_,Metric.mem_ball_self (by norm_num)⟩).ne'

lemma divergence : ¬ Integrable (rate mix linear quadratic 1) := by
  intro hi
  have hl := hi.measure_ge_lt_top (show 0 < exp (-11)/576 by positivity)
  apply hl.not_ge
  rw [← band_infinite]
  apply measure_mono
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact own_rate hn

end

end OMA.S_mo_423221

open OMA.S_mo_423221

theorem OMA.solution : type_of% @OMA.S_mo_423221.main := by
  exact ⟨sufficient,mix,inferInstance,mix_ac,mix_second,
    fun _ ht => light_entropy mix_second ht,light_deriv mix_second,divergence⟩
