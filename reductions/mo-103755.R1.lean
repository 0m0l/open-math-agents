import OMAStatements.S_mo_103755
import Mathlib

/-! Fixed-time positivity by a localized backward Laplace test, and Brownian sign crossings on shrinking intervals. Credit: @seionwon. -/
open Set Filter MeasureTheory ProbabilityTheory OMA.S_mo_103755
open scoped ENNReal NNReal Topology Interval
noncomputable section
namespace OMA.R_mo_103755_R1


private theorem halt_le (T : ℝ≥0) (R : ℝ) (w : Paths) : halt T R w ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inl rfl)

private theorem before_halt {T s : ℝ≥0} {R : ℝ} {w : Paths} (h : s<halt T R w) : w s<R := by
  by_contra! hn
  exact h.not_ge (csInf_le (OrderBot.bddBelow _) (Or.inr ⟨h.le.trans (halt_le _ _ _),hn⟩))

private theorem halt_eq {T : ℝ≥0} {R : ℝ} {w : Paths} (h : w ∈ boundedPaths T R) :
    halt T R w = T := by
  apply le_antisymm (halt_le _ _ _)
  apply le_csInf ⟨T,Or.inl rfl⟩
  rintro s (rfl | ⟨hs,hw⟩)
  · rfl
  · exact ((h s hs).not_ge hw).elim

private theorem barrier_smooth {T a d s x : ℝ} (ha : 0<a) (hd : 0<d) (hs : s≤T) :
    ContDiffAt ℝ 2 (barrier T a d) (s,x) := by
  have h : 0 < d+a*(T-s) := add_pos_of_pos_of_nonneg hd (mul_nonneg ha.le (sub_nonneg.mpr hs))
  unfold barrier
  fun_prop (disch := first | assumption | positivity | exact h.ne')

private theorem barrier_data {σ : ℝ → ℝ} {T a d s x : ℝ} (ha : 0<a) (hd : 0<d)
    (hs : s≤T) (hx : (σ x)^2 ≤ 2*a*x) : generator σ (barrier T a d) s x ≤ 0 := by
  let v := d+a*(T-s)
  have hv : 0<v := add_pos_of_pos_of_nonneg hd (mul_nonneg ha.le (sub_nonneg.mpr hs))
  have den : HasDerivAt (fun u : ℝ => d+a*(T-u)) (-a) s := by
    apply ((hasDerivAt_const s d).add (((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul a)).congr_deriv
    ring
  have dt : HasDerivAt (fun s' => barrier T a d (s',x))
      (barrier T a d (s,x)*(1/v - a*x/v^2)) s := by
    have part := (((hasDerivAt_const s (Real.log d)).sub (den.log hv.ne')).div_const a).sub
      ((hasDerivAt_const s x).div den hv.ne')
    apply part.exp.congr_deriv
    change barrier T a d (s,x) * ((0 - -a/v)/a-(0*v-x*(-a))/v^2) = _
    field_simp [ha.ne',hv.ne']
    ring
  have dx (z : ℝ) : HasDerivAt (fun z' => barrier T a d (s,z'))
      (barrier T a d (s,z)*(-1/v)) z := by
    apply ((hasDerivAt_const z ((Real.log d-Real.log v)/a)).sub
      ((hasDerivAt_id z).div_const v)).exp.congr_deriv
    change barrier T a d (s,z)*(0-1/v) = _
    ring
  have dx' : (fun z => deriv (fun z' => barrier T a d (s,z')) z) =
      fun z => barrier T a d (s,z)*(-1/v) := funext fun z => (dx z).deriv
  unfold generator
  rw [dt.deriv,(dx x).deriv,dx',((dx x).mul_const (-1/v)).deriv]
  have he : 0 ≤ barrier T a d (s,x) := (Real.exp_pos _).le
  have hn := mul_nonpos_of_nonneg_of_nonpos (div_nonneg he (sq_nonneg v))
    (show (σ x)^2/2-a*x ≤ 0 by linarith)
  calc
    _ = barrier T a d (s,x)/v^2*((σ x)^2/2-a*x) := by field_simp [hv.ne']; ring
    _ ≤ 0 := hn

private theorem stopped_laplace {P : Measure Paths} {σ : ℝ → ℝ} {y R a d : ℝ} {T : ℝ≥0}
    (hsol : solves P y σ) (hyR : y<R) (hR : 0<R) (ha : 0<a) (hd : 0<d)
    (hsig : ∀ x ∈ Icc 0 R, (σ x)^2 ≤ 2*a*x) :
    (∫⁻ w, ENNReal.ofReal (terminal T R (barrier T a d) w) ∂P) ≤
    ENNReal.ofReal (barrier T a d (0,y)) := by
  let F := barrier (T:ℝ) a d
  have hprob := hsol.1
  obtain ⟨ht,hacc,he⟩ := hsol.2.2 T R hyR hR F (fun s hs x _ => barrier_smooth ha hd hs.2)
  have neg : accumulated σ F T R ≤ᵐ[P] 0 := by
    filter_upwards [hsol.2.1] with w hw
    let q := halt T R w
    change (∫ s in (0:ℝ)..(q:ℝ), generator σ F s (w s.toNNReal)) ≤ 0
    apply Eq.trans_le (intervalIntegral.integral_of_le (a:=(0:ℝ)) (b:=(q:ℝ)) (μ:=volume)
      (f:=fun s : ℝ => generator σ F s (w s.toNNReal)) q.2)
    apply integral_nonpos_of_ae
    have hn : ∀ᵐ s : ℝ ∂volume, s ≠ (q:ℝ) := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hn] with s hs hne
    have hs' : s.toNNReal < q := by
      simpa only [Real.toNNReal_coe] using (Real.toNNReal_lt_toNNReal_iff_of_nonneg hs.1.le).mpr (lt_of_le_of_ne hs.2 hne)
    have hnon := hw.2 s.toNNReal
    have htop : s ≤ (T:ℝ) := hs.2.trans (by exact_mod_cast halt_le T R w)
    exact barrier_data ha hd htop (hsig _ ⟨hnon,(before_halt hs').le⟩)
  have h0 (w : Paths) : halt 0 R w = 0 := le_antisymm (halt_le _ _ _) bot_le
  have init : (fun w => terminal 0 R F w - accumulated σ F 0 R w) =ᵐ[P] fun _ => F (0,y) := by
    filter_upwards [hsol.2.1] with w hw
    simp [terminal,accumulated,h0,hw.1]
  have iden := he 0 bot_le univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at iden
  rw [integral_sub ht hacc,integral_congr_ae init,integral_const,probReal_univ,one_smul] at iden
  rw [← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun w => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  linarith [integral_nonpos_of_ae neg]

/-- A quantitative boundary estimate for paths surviving below the localization ceiling.
The left multiplier is exp(-h/d), and the right side is the initial Laplace barrier. -/
theorem small_ball {P : Measure Paths} {σ : ℝ → ℝ} {y R a d h : ℝ} {T : ℝ≥0}
    (hsol : solves P y σ) (hyR : y<R) (hR : 0<R) (ha : 0<a) (hd : 0<d)
    (hsig : ∀ x ∈ Icc 0 R, (σ x)^2 ≤ 2*a*x) :
    P ({w | w T ≤ h} ∩ boundedPaths T R) * ENNReal.ofReal (Real.exp (-h/d)) ≤
      ENNReal.ofReal (barrier T a d (0,y)) := by
  let F := barrier (T:ℝ) a d
  let c := ENNReal.ofReal (Real.exp (-h/d))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have ht := (hsol.2.2 T R hyR hR F (fun s hs x _ => barrier_smooth ha hd hs.2)).1
  have incl : {w | w T≤h} ∩ boundedPaths T R ⊆ {w | c ≤ ENNReal.ofReal (terminal T R F w)} := by
    intro w hw
    have hx : w T ≤ h := hw.1
    apply ENNReal.ofReal_le_ofReal
    simp only [terminal,halt_eq hw.2,F,barrier,sub_self,mul_zero,add_zero,zero_div,zero_sub]
    exact Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right hx hd.le))
  have mark := meas_ge_le_lintegral_div (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    ht.aestronglyMeasurable.aemeasurable) hc (show c ≠ ∞ from ENNReal.ofReal_ne_top)
  exact (ENNReal.mul_le_of_le_div ((measure_mono incl).trans mark)).trans
    (stopped_laplace hsol hyR hR ha hd hsig)

private theorem zero_window {P : Measure Paths} {σ : ℝ → ℝ} {y R : ℝ} {T : ℝ≥0}
    (hsol : solves P y σ) (hhold : halfHolder σ) (hy : 0≤y)
    (hyR : y<R) (hT : 0<T) : P ({w | w T=0} ∩ boundedPaths T R) = 0 := by
  have hR : 0 < R := lt_of_le_of_lt hy hyR
  obtain ⟨K,hK,hc⟩ := hhold.2 R hR
  let a := K+1
  have ha : 0<a := by unfold a; linarith
  have bound x (hx : x ∈ Icc 0 R) : (σ x)^2 ≤ 2*a*x := by
    have h := hc x hx 0 ⟨le_rfl,hR.le⟩
    rw [hhold.1,sub_zero,sub_zero,abs_of_nonneg hx.1] at h
    unfold a
    nlinarith [mul_nonneg hK hx.1,hx.1]
  have hr (d : ℝ) (hd : 0<d) : P ({w | w T=0} ∩ boundedPaths T R) ≤
      ENNReal.ofReal (barrier T a d (0,y)) := by
    let F := barrier (T:ℝ) a d
    have hmeas := (hsol.2.2 T R hyR hR F (fun s hs x _ => barrier_smooth ha hd hs.2)).1
    calc
      P ({w | w T=0} ∩ boundedPaths T R) ≤ P {w | (1:ℝ≥0∞) ≤ ENNReal.ofReal (terminal T R F w)} := by
        apply measure_mono
        intro w hw
        have hhit : w T=0 := hw.1
        simp [terminal,halt_eq hw.2,hhit,F,barrier]
      _ ≤ ∫⁻ w, ENNReal.ofReal (terminal T R F w) ∂P := by
        simpa using meas_ge_le_lintegral_div (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          hmeas.aestronglyMeasurable.aemeasurable) (by norm_num : (1:ℝ≥0∞) ≠ 0) (by norm_num : (1:ℝ≥0∞) ≠ ∞)
      _ ≤ _ := stopped_laplace hsol hyR hR ha hd bound
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  have hv : Tendsto (fun d : ℝ => d+a*((T:ℝ)-0)) (𝓝[>] 0) (𝓝 (a*T)) := by
    have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hi.add_const (a*(T:ℝ))
  have hc0 : Tendsto (fun d : ℝ => Real.log (d+a*((T:ℝ)-0))) (𝓝[>] 0) (𝓝 (Real.log (a*T))) :=
    (Real.continuousAt_log (mul_pos ha ht).ne').tendsto.comp hv
  have hx0 : Tendsto (fun d : ℝ => y/(d+a*((T:ℝ)-0))) (𝓝[>] 0) (𝓝 (y/(a*T))) :=
    tendsto_const_nhds.div hv (mul_pos ha ht).ne'
  have lim : Tendsto (fun d : ℝ => ENNReal.ofReal (barrier T a d (0,y))) (𝓝[>] 0) (𝓝 0) := by
    have hp : 0 < 1/a := one_div_pos.mpr ha
    have id0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have pow0 : Tendsto (fun d : ℝ => d^(1/a)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_apply,Function.comp_def,Real.zero_rpow hp.ne'] using ((Real.continuous_rpow_const hp.le).tendsto 0).comp id0
    have hh := pow0.mul (Real.continuous_exp.continuousAt.tendsto.comp ((hc0.neg.div_const a).sub hx0))
    have heq : (fun d : ℝ => d^(1/a)*Real.exp (-Real.log (d+a*((T:ℝ)-0))/a-y/(d+a*((T:ℝ)-0))))
        =ᶠ[𝓝[>] 0] fun d => barrier T a d (0,y) := by
      filter_upwards [self_mem_nhdsWithin] with d hd
      rw [Real.rpow_def_of_pos hd,← Real.exp_add]
      unfold barrier
      congr 1
      ring
    have hz : Tendsto (fun d : ℝ => barrier T a d (0,y)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hh.congr' heq
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hz
  exact le_antisymm (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun d hd => hr d hd)) bot_le

theorem fixed_positive {P : Measure Paths} {σ : ℝ → ℝ} {y : ℝ}
    (hsol : solves P y σ) (hhold : halfHolder σ) (hy : 0≤y) (T : ℝ≥0) (hT : 0<T) :
    ∀ᵐ w ∂P, 0 < w T := by
  have zero : P {w | w T=0}=0 := by
    let R (n : ℕ) := y+(n:ℝ)+1
    have cover : {w : Paths | w T=0} ⊆ ⋃ n : ℕ, ({w | w T=0} ∩ boundedPaths T (R n)) := by
      intro w hw
      obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=T)).bddAbove_image w.continuous.continuousOn
      obtain ⟨n,hn⟩ := exists_nat_gt M
      refine mem_iUnion.mpr ⟨n,hw,fun s hs => ?_⟩
      have h := hM (mem_image_of_mem w ⟨bot_le,hs⟩)
      unfold R
      linarith
    apply measure_mono_null cover
    apply measure_iUnion_null
    exact fun n => zero_window hsol hhold hy (by unfold R; linarith [Nat.cast_nonneg (α:=ℝ) n]) hT
  have hz : ∀ᵐ w ∂P, w T ≠ 0 := by simpa only [ae_iff,not_not] using zero
  filter_upwards [hz,hsol.2.1] with w hw hnon
  exact lt_of_le_of_ne (hnon.2 T) hw.symm

private theorem squareHolder : halfHolder squareCoef := by
  refine ⟨by simp [squareCoef],fun R _ => ⟨4,by norm_num,?_⟩⟩
  intro x hx z hz
  have ax := Real.sq_sqrt hx.1
  have az := Real.sq_sqrt hz.1
  have sx := Real.sqrt_nonneg x
  have sz := Real.sqrt_nonneg z
  unfold squareCoef
  rcases le_total z x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg sz (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg sx (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]

private def mass : ℝ≥0∞ := gaussianReal 0 1 (Ioo (-3:ℝ) (-2)) * gaussianReal 0 1 (Ioo (0:ℝ) 1)

private theorem mass_pos : 0 < mass := by
  have pos (l u : ℝ) (h : l<u) : 0 < gaussianReal 0 1 (Ioo l u) := by
    apply pos_iff_ne_zero.mpr
    intro hzero
    have hn : volume (Ioo l u) = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hn
    linarith
  exact ENNReal.mul_pos (pos _ _ (by norm_num)).ne' (pos _ _ (by norm_num)).ne'

private theorem two_signs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    mass ≤ P {w | 0 < B 1 w ∧ B 2 w < 0} := by
  let D := fun w => B 2 w - B 1 w
  have hd : IndepFun D (B 1) P := by
    simpa only [Function.comp_def,D,one_add_one_eq_two] using (hB.indepFun_shift 1).comp (measurable_pi_apply (1:ℝ≥0))
      (measurable_pi_apply (⟨1,by simp⟩ : Iic (1:ℝ≥0)))
  have hlaw : HasLaw D (gaussianReal 0 1) P := by simpa only [D,one_add_one_eq_two] using (hB.shift 1).hasLaw_eval 1
  let A := Ioo (-3:ℝ) (-2)
  let C := Ioo (0:ℝ) 1
  have eqD : P (D ⁻¹' A) = gaussianReal 0 1 A :=
    hlaw.measure_eq (p:=fun x => x∈A) measurableSet_Ioo
  have eqC : P ((B 1) ⁻¹' C) = gaussianReal 0 1 C :=
    (hB.hasLaw_eval 1).measure_eq (p:=fun x => x∈C) measurableSet_Ioo
  have hid := hd.measure_inter_preimage_eq_mul A C measurableSet_Ioo measurableSet_Ioo
  rw [eqD,eqC] at hid
  apply hid.symm.le.trans
  apply measure_mono
  rintro w ⟨⟨hl,hu⟩,⟨hl',hu'⟩⟩
  exact ⟨hl',by change B 2 w-B 1 w < -2 at hu; change B 1 w < 1 at hu'; linarith⟩

private theorem scaled_signs {W : Measure Paths} (hw : wiener W) (s : ℝ≥0) (hs : 0<s) :
    mass ≤ W {w | 0<w s ∧ w (s*2)<0} := by
  have h := two_signs (hw.toIsPreBrownianReal.smul hs.ne')
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hc := inv_pos.mpr (Real.sqrt_pos.mpr hs')
  apply h.trans (measure_mono ?_)
  rintro w ⟨hp,hn⟩
  simp only [mul_one] at hp
  exact ⟨(mul_pos_iff_of_pos_left hc).mp hp,(lt_of_not_ge (fun h => hn.not_ge (mul_nonneg hc.le h)))⟩

private def crosses (t : ℝ≥0) : Set Paths :=
  ⋃ (s : ℝ≥0) (_ : 0<s ∧ s*2≤t), {w | 0 < w s ∧ w (s*2)<0}

private theorem crosses_open (t : ℝ≥0) : IsOpen (crosses t) := by
  apply isOpen_iUnion
  intro s
  apply isOpen_iUnion
  intro _
  have h (v : ℝ≥0) : Continuous (fun w : Paths => w v) := continuous_eval_const v
  exact (isOpen_lt (g:=fun w : Paths => w s) continuous_const (h s)).inter
    (isOpen_lt (h (s*2)) continuous_const)

private theorem crosses_mono : Monotone crosses := by
  intro a b hab w hw
  obtain ⟨s,hs⟩ := mem_iUnion.mp hw
  obtain ⟨hm,h⟩ := mem_iUnion.mp hs
  exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨⟨hm.1,hm.2.trans hab⟩,h⟩⟩

private theorem counter_returns {W : Measure Paths} (hw : wiener W) :
    0 < W.map squarePath {w | returnsAtZero w} := by
  let t (n : ℕ) : ℝ≥0 := 1/(n+1:ℝ≥0)
  have timing : Antitone t := by
    intro i j hij
    change 1/((j:ℝ≥0)+1) ≤ 1/((i:ℝ≥0)+1)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hm : ∀ n, mass ≤ W (crosses (t n)) := by
    intro n
    have ht : 0 < t n := by dsimp [t]; positivity
    let s := t n/2
    have hs : 0 < s := div_pos ht (by norm_num)
    have he : s*2=t n := by dsimp [s]; exact div_mul_cancel₀ _ (by norm_num)
    apply (scaled_signs hw s hs).trans (measure_mono ?_)
    intro w h
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨⟨hs,he.le⟩,h⟩⟩
  have hfin := hw.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hanti : Antitone (fun n => crosses (t n)) := crosses_mono.comp_antitone timing
  have hi := hanti.measure_iInter (μ:=W) (fun n => (crosses_open _).measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top W _⟩
  have hz : mass ≤ W (⋂ n, crosses (t n)) := hi.symm ▸ le_iInf hm
  have hmap : Continuous squarePath := continuous_id.mul continuous_id
  apply mass_pos.trans_le (hz.trans ((measure_mono ?_).trans (Measure.le_map_apply hmap.measurable.aemeasurable _)))
  intro w hw' u hu
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hu
  obtain ⟨s,hs⟩ := mem_iUnion.mp (mem_iInter.mp hw' n)
  obtain ⟨⟨hs,hst⟩,hp,hm⟩ := mem_iUnion.mp hs
  have hs2 : s ≤ s*2 := by simpa using (mul_le_mul_of_nonneg_left (by norm_num : (1:ℝ≥0) ≤ 2) hs.le)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hs2 w.continuous.continuousOn ⟨hm.le,hp.le⟩
  exact ⟨v,hs.trans_le hv.1,hv.2.trans (hst.trans hn.le),by simp [squarePath,he]⟩


/-- Existence of the canonical Wiener law on continuous real paths. -/
def H1 : Prop := ∃ W : Measure Paths, wiener W

/-- The stopped Itô identity for the square of canonical Brownian motion. -/
def H2 : Prop := ∀ W : Measure Paths, wiener W → solves (W.map squarePath) 0 squareCoef

theorem main : H1 → H2 → type_of% @OMA.S_mo_103755.main := by
  intro h1 h2
  obtain ⟨W,hw⟩ := h1
  exact ⟨⟨squareCoef,W.map squarePath,squareHolder,h2 W hw,counter_returns hw⟩,
    fun _ _ _ hy hhold hsol T hT => fixed_positive hsol hhold hy T hT⟩

end OMA.R_mo_103755_R1
