import OMAStatements.S_mo_115719

namespace OMA.BrownWall

open OMA.S_mo_115719 ProbabilityTheory MeasureTheory Set Filter Topology Finset
open scoped unitInterval NNReal ENNReal

private noncomputable abbrev γ := gaussianReal 0 1
private noncomputable abbrev μ (ν : Measure Bridge) [IsProbabilityMeasure ν] := γ.prod ν
private instance (ν : Measure Bridge) [IsProbabilityMeasure ν] : IsProbabilityMeasure (law ν) := by unfold law; infer_instance

private theorem smallBall (ν : Measure Bridge) [IsGaussian ν] (hc : (∫ b : Bridge, b ∂ν)=0) :
    0<ν.real (Metric.ball 0 (1/8:ℝ)) := by
  obtain ⟨b,hb⟩ := Measure.nonempty_support (μ:=ν) (IsProbabilityMeasure.ne_zero ν)
  let S := Metric.ball b (1/32:ℝ)
  have ps : 0<ν S := (Measure.mem_support_iff_forall _).mp hb _ (Metric.ball_mem_nhds b (by norm_num))
  let R := ContinuousLinearMap.rotation (E:=Bridge) (Real.pi/4)
  have rot : MeasurePreserving R (ν.prod ν) (ν.prod ν) :=
    ⟨R.continuous.measurable,IsGaussian.map_rotation_eq_self hc _⟩
  have inc : S ×ˢ S ⊆ (Prod.snd ∘ R) ⁻¹' Metric.ball 0 (1/8:ℝ) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have distxy : ‖y-x‖<1/16 := by
      have h := dist_triangle y b x
      rw [dist_comm b x,dist_eq_norm y x] at h; change dist x b<1/32 at hx; change dist y b<1/32 at hy
      linarith
    change dist (R (x,y)).2 0 < (1/8:ℝ)
    rw [dist_eq_norm]
    simp only [R,ContinuousLinearMap.rotation_apply,Real.sin_pi_div_four,Real.cos_pi_div_four,sub_zero]
    rw [show -(Real.sqrt 2/2) • x+(Real.sqrt 2/2) • y=(Real.sqrt 2/2) • (y-x) by module,norm_smul]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have c : Real.sqrt 2/2≤1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    linarith [(mul_le_of_le_one_left (norm_nonneg (y-x)) c)]
  have le := measure_mono (μ:=ν.prod ν) inc
  rw [Measure.prod_prod,(measurePreserving_snd.comp rot).measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet] at le
  exact ENNReal.toReal_pos (lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero ps.ne' ps.ne')) le).ne' (measure_ne_top _ _)

private theorem boxNormal {a : ℝ} (ha : 0≤a) :
    (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-((a+1)^2)/2) ≤ γ.real (Icc a (a+1)) := by
  rw [Measure.real_def,gaussianReal_apply_eq_integral _ (by norm_num : (1:ℝ≥0)≠0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc (fun x _ => gaussianPDFReal_nonneg _ _ x))]
  let c := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-((a+1)^2)/2)
  calc
    c = ∫ _x : ℝ in Icc a (a+1), c := by simp [setIntegral_const,measureReal_def,Real.volume_Icc]
    _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc])) (integrable_gaussianPDFReal _ _).integrableOn
      measurableSet_Icc (fun x hx => by
        simp only [c,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
        apply mul_le_mul_of_nonneg_left _ (by positivity); apply Real.exp_le_exp.mpr
        nlinarith [sq_le_sq₀ (ha.trans hx.1) (by linarith : 0≤a+1) |>.2 hx.2])

private noncomputable def M (u : Block) : ℝ := 1+|u.1|+2*‖u.2‖
private theorem Mone (u : Block) : 1≤M u := by unfold M; linarith [abs_nonneg u.1,norm_nonneg u.2]
private theorem mm (ν : Measure Bridge) [IsGaussian ν] : Integrable (fun u : Block => (M u)^2) (μ ν) := by
  have z : MemLp (fun u : Block => u.1) 2 (μ ν) :=
    (show MemLp id 2 γ from memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst
  have b : MemLp (fun u : Block => u.2) 2 (μ ν) :=
    (IsGaussian.memLp_two_id (μ:=ν)).comp_measurePreserving measurePreserving_snd
  exact ((memLp_const (1:ℝ)).add z.norm |>.add (b.norm.const_mul 2)).integrable_sq

private theorem pinBound (b : Bridge) (t : unitInterval) : |pin b t|≤2*‖b‖ := by
  have n (s : unitInterval) : |b s|≤‖b‖ := b.norm_coe_le_norm s
  have t0 := t.2.1; have t1 := t.2.2
  have h := (abs_sub (b t) ((1-(t:ℝ))*b 0+(t:ℝ)*b 1)).trans
    (add_le_add (n t) (abs_add_le _ _))
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0≤1-(t:ℝ)),abs_of_nonneg t0] at h
  unfold pin; linarith [mul_le_mul_of_nonneg_left (n 0) (sub_nonneg.mpr t1),mul_le_mul_of_nonneg_left (n 1) t0]

private noncomputable def height (u : Block) (t : unitInterval) := (t:ℝ)*u.1+pin u.2 t
private theorem heightBound (u : Block) (t : unitInterval) : height u t≤M u-1 := by
  have h := (le_abs_self (height u t)).trans (abs_add_le _ _)
  unfold height at h; rw [abs_mul,abs_of_nonneg t.2.1] at h
  unfold M height; linarith [pinBound u.2 t,mul_le_of_le_one_left (abs_nonneg u.1) t.2.2]

private theorem firstSlope (u : Block) : ∃ L : ℝ, 0≤L ∧ ∀ t : unitInterval, height u t≤1/2+L*t := by
  have h : Continuous (height u) := by unfold height pin; fun_prop
  have h0 : height u 0=0 := by simp [height,pin]
  obtain ⟨δ,hδ,near⟩ := (Metric.continuousAt_iff.mp (h.continuousAt (x:=0))) (1/2) (by norm_num)
  refine ⟨M u/δ,div_nonneg ((by norm_num : (0:ℝ)≤1).trans (Mone u)) hδ.le,fun t => ?_⟩
  by_cases lt : (t:ℝ)<δ
  · have h := near (x:=t) (by simpa [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg t.2.1] using lt)
    rw [h0,Real.dist_eq,sub_zero] at h
    linarith [le_abs_self (height u t),mul_nonneg (div_nonneg ((by norm_num : (0:ℝ)≤1).trans (Mone u)) hδ.le) t.2.1]
  · have h := mul_le_mul_of_nonneg_left (le_of_not_gt lt) (div_nonneg ((by norm_num : (0:ℝ)≤1).trans (Mone u)) hδ.le)
    rw [div_mul_cancel₀ _ hδ.ne'] at h; linarith [heightBound u t]

private theorem chanceMeas (ν : Measure Bridge) [IsProbabilityMeasure ν] (T : ℝ) : Measurable (chance ν T) := by
  let S : Set (Sample × Sample) := {p | ∀ j t, clock j t≤T → path p.1 j t-1≤path p.2 j t}
  have cls : IsClosed S := by
    dsimp only [S]; simp_rw [Set.setOf_forall]
    apply isClosed_iInter; intro j; apply isClosed_iInter; intro t; apply isClosed_iInter; intro _
    apply isClosed_le <;> unfold path pin <;> fun_prop
  exact (measurable_measure_prodMk_left (ν:=law ν) cls.measurableSet).ennreal_toReal


private noncomputable def slope (w : Sample) (L : ℝ) (j : ℕ) :=
  2*M (w j)+2*M (w (j+1))+(if j=0 then L else 0)

private def box (a : ℝ) : Set Block := Icc a (a+1) ×ˢ Metric.ball 0 (1/8:ℝ)
private def boxes (w : Sample) (L : ℝ) (n : ℕ) : Set Sample :=
  (Finset.range n : Set ℕ).pi (fun j => box (slope w L j))
private theorem boxMeas (a : ℝ) : MeasurableSet (box a) := measurableSet_Icc.prod Metric.isOpen_ball.measurableSet
private theorem slope0 (w : Sample) {L : ℝ} (h : 0≤L) (j : ℕ) : 0 ≤ slope w L j := by
  unfold slope; split <;> linarith [Mone (w j),Mone (w (j+1))]

private theorem goodBoxes (w : Sample) {L : ℝ} (L0 : 0≤L) (first : ∀ t : unitInterval, height (w 0) t≤1/2+L*t)
    {n : ℕ} {v : Sample} (hv : v∈boxes w L n) (j : ℕ) (hj : j<n) (t : unitInterval) :
    path w j t-1≤path v j t := by
  have data (i : ℕ) (hi : i<n) : slope w L i≤(v i).1 ∧ ‖(v i).2‖<1/8 := by
    have h := hv (i:=i) (mem_range.mpr hi)
    exact ⟨h.1.1,by simpa [Metric.mem_ball,dist_zero_right] using h.2⟩
  have grow (i : ℕ) (hi : i<n) : 2*M (w (i+1))≤(v i).1-(w i).1 := by
    have h := (data i hi).1
    unfold slope at h; unfold M at h ⊢; split at h <;> linarith [le_abs_self (w i).1,abs_nonneg (w i).1,norm_nonneg (w i).2]
  have pos (i : ℕ) (hi : i<n) : 0≤(v i).1-(w i).1 := by linarith [grow i hi,Mone (w (i+1))]
  have away : -(1/4:ℝ)≤pin (v j).2 t := by
    have h := (abs_le.mp (pinBound (v j).2 t)).1; linarith [(data j hj).2]
  change (∑ i ∈ range j, (2:ℝ)^i*(w i).1)+2^j*height (w j) t-1≤
    (∑ i ∈ range j, (2:ℝ)^i*(v i).1)+2^j*height (v j) t
  cases j with
  | zero =>
    simp only [sum_range_zero,pow_zero,one_mul,zero_add]
    have high : L≤(v 0).1 := by have h := (data 0 hj).1; simp [slope] at h; linarith [Mone (w 0),Mone (w 1)]
    change _≤(t:ℝ)*(v 0).1+pin (v 0).2 t
    nlinarith [first t,mul_le_mul_of_nonneg_left high t.2.1]
  | succ j =>
    have reserve : (2:ℝ)^(j+1)*M (w (j+1)) ≤
        (∑ i ∈ range (j+1), (2:ℝ)^i*(v i).1)-(∑ i ∈ range (j+1), (2:ℝ)^i*(w i).1) := by
      rw [←sum_sub_distrib,sum_range_succ,pow_succ]
      have pre : 0≤∑ i ∈ range j, ((2:ℝ)^i*(v i).1-2^i*(w i).1) :=
        sum_nonneg (fun i hi => by rw [←mul_sub]; exact mul_nonneg (by positivity) (pos i (by have := mem_range.mp hi; omega)))
      nlinarith [mul_le_mul_of_nonneg_left (grow j (by omega)) (show 0≤(2:ℝ)^j by positivity)]
    have vh : -(1/4:ℝ)≤height (v (j+1)) t := by
      unfold height; linarith [mul_nonneg t.2.1 ((slope0 w L0 _).trans (data _ hj).1)]
    have h : height (w (j+1)) t-height (v (j+1)) t ≤ M (w (j+1)) := by linarith [heightBound (w (j+1)) t]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0≤(2:ℝ)^(j+1) by positivity)]

private theorem chanceBoxes (ν : Measure Bridge) [IsProbabilityMeasure ν] (w : Sample) {L : ℝ} (L0 : 0≤L)
    (first : ∀ t : unitInterval, height (w 0) t≤1/2+L*t) (n : ℕ) {T : ℝ}
    (ht : T<∑ i ∈ range n, (4:ℝ)^i) : (law ν).real (boxes w L n)≤chance ν T w := by
  refine measureReal_mono ?_ (measure_ne_top _ _); intro v hv j t jt
  apply goodBoxes w L0 first hv j _ t
  by_contra! ge
  have le := sum_le_sum_of_subset_of_nonneg (range_mono ge) (f:=fun i => (4:ℝ)^i) (by intros; positivity)
  unfold clock at jt; linarith [mul_nonneg (show 0≤(4:ℝ)^j by positivity) t.2.1]

private noncomputable def constant (ν : Measure Bridge) :=
  (Real.sqrt (2*Real.pi))⁻¹ * ν.real (Metric.ball 0 (1/8:ℝ))
private theorem constPos (ν : Measure Bridge) [IsGaussian ν] (hc : (∫ b : Bridge, b ∂ν)=0) : 0<constant ν :=
  mul_pos (by positivity) (smallBall ν hc)

private theorem volumeBox (ν : Measure Bridge) [IsProbabilityMeasure ν] {a : ℝ} (ha : 0≤a) :
    constant ν*Real.exp (-((a+1)^2)/2)≤(μ ν).real (box a) := by
  rw [box,measureReal_prod_prod,constant,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (boxNormal ha) ENNReal.toReal_nonneg

private theorem boxesExp (ν : Measure Bridge) [IsGaussian ν] (hc : (∫ b : Bridge, b ∂ν)=0) (w : Sample)
    {L : ℝ} (L0 : 0≤L) (n : ℕ) :
    Real.exp ((n:ℝ)*Real.log (constant ν)-∑ j ∈ range n, ((slope w L j+1)^2/2)) ≤ (law ν).real (boxes w L n) := by
  have h (j : ℕ) : 0≤constant ν*Real.exp (-((slope w L j+1)^2)/2) := mul_nonneg (constPos ν hc).le (Real.exp_pos _).le
  rw [Measure.real_def,boxes,law,Measure.infinitePi_pi _ (fun i _ => boxMeas _),ENNReal.toReal_prod]
  calc
    _ = ∏ j ∈ range n, (constant ν*Real.exp (-((slope w L j+1)^2)/2)) := by
      rw [←Real.exp_log (constPos ν hc)] 
      simp_rw [←Real.exp_add,←Real.exp_sum]; congr 1
      simp [sum_add_distrib,←Finset.sum_div]; ring
    _ ≤ _ := prod_le_prod (fun j _ => h j) (fun j _ => volumeBox ν (slope0 w L0 j))

private theorem slopeCost (w : Sample) {L : ℝ} (L0 : 0≤L) (n : ℕ) :
    (∑ j ∈ range n, ((slope w L j+1)^2/2)) ≤ 16*(∑ j ∈ range (n+1), (M (w j))^2)+2*L^2+2*n := by
  let q (j : ℕ) := if j=0 then L else 0
  have sq4 (a b c e : ℝ) : (a+b+c+e)^2≤4*(a^2+b^2+c^2+e^2) := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-e),sq_nonneg (b-c),sq_nonneg (b-e),sq_nonneg (c-e)]
  have each (j : ℕ) : (slope w L j+1)^2/2 ≤ 8*(M (w j))^2+8*(M (w (j+1)))^2+2*(q j)^2+2 := by
    unfold slope; dsimp only [q]; nlinarith [sq4 (2*M (w j)) (2*M (w (j+1))) (if j=0 then L else 0) 1]
  have le := sum_le_sum (s:=range n) (fun j _ => each j)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at le
  have z : (∑ j ∈ range n, (q j)^2)≤L^2 := by
    simp only [q,ite_pow,zero_pow (by decide : 2≠0),sum_ite_eq']; split <;> first | exact le_rfl | positivity
  have h1:=sum_range_succ (fun j => (M (w j))^2) n
  have h2:=sum_range_succ' (fun j => (M (w j))^2) n
  linarith [sq_nonneg (M (w n)),sq_nonneg (M (w 0))]


private theorem rate (ν : Measure Bridge) [IsGaussian ν] (hc : (∫ b : Bridge, b ∂ν)=0) :
    ∃ C : ℝ, 0<C ∧ ∀ᵐ w ∂law ν, ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, T<∑ i ∈ range n, (4:ℝ)^i →
      Real.exp (-C*(n:ℝ))≤chance ν T w := by
  let Y (i : ℕ) (w : Sample) := (M (w i))^2
  have fM : Measurable (fun u : Block => (M u)^2) := by unfold M; fun_prop
  have mp (i : ℕ) : MeasurePreserving (fun w : Sample => w i) (law ν) (μ ν) :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ _⟩
  have int : Integrable (Y 0) (law ν) := ((mp 0).integrable_comp (mm ν).aestronglyMeasurable).2 (mm ν)
  have ind : iIndepFun Y (law ν) := iIndepFun_infinitePi (X:=fun _ u => (M u)^2) (fun _ => fM)
  have idist (i : ℕ) : IdentDistrib (Y i) (Y 0) (law ν) (law ν) := by
    have ev (j : ℕ) : HasLaw (fun w : Sample => w j) (μ ν) (law ν) := ⟨(mp j).measurable.aemeasurable,(mp j).map_eq⟩
    exact ((ev i).identDistrib (ev 0)).comp fM
  let m := ∫ w, Y 0 w ∂law ν
  have m0 : 0 ≤ m := integral_nonneg (fun _ => sq_nonneg _)
  let C := |Real.log (constant ν)|+32*(m+1)+3
  refine ⟨C,by unfold C; linarith [abs_nonneg (Real.log (constant ν))],?_⟩
  filter_upwards [strong_law_ae_real Y int (fun _ _ h => ind.indepFun h) idist] with w hw
  obtain ⟨L,L0,hL⟩ := firstSlope (w 0)
  have avg : ∀ᶠ n : ℕ in atTop, (∑ j ∈ range (n+1), Y j w) / ((n+1:ℕ):ℝ) < m+1 :=
    (tendsto_add_atTop_nat 1).eventually (hw.eventually_lt_const (by change m < m+1; linarith))
  have big : ∀ᶠ n : ℕ in atTop, 2*L^2≤(n:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [avg,big,eventually_ge_atTop 1] with n ha hb hn
  intro T ht
  have ns : (1:ℝ)≤n := by exact_mod_cast hn
  have hs := (div_lt_iff₀ (show 0<((n+1:ℕ):ℝ) by positivity)).mp ha
  dsimp only [Y] at hs; push_cast at hs
  refine le_trans (Real.exp_le_exp.mpr ?_) ((boxesExp ν hc w L0 n).trans (chanceBoxes ν w L0 hL n ht))
  unfold C
  have abslo := neg_abs_le (Real.log (constant ν))
  nlinarith [slopeCost w L0 n,mul_le_mul_of_nonneg_right abslo (show (0:ℝ)≤n by positivity),
    mul_nonneg (sub_nonneg.mpr ns) (show 0 ≤ m+1 by linarith)]

private theorem polyRate {ν : Measure Bridge} [IsProbabilityMeasure ν] {C : ℝ} (hC : 0<C)
    (h : ∀ᵐ w ∂law ν, ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, T<∑ i ∈ range n, (4:ℝ)^i →
      Real.exp (-C*(n:ℝ))≤chance ν T w) :
    ∃ A : ℕ, 0<A ∧ ∀ᵐ w ∂law ν, ∀ᶠ T : ℝ in atTop, (T^A)⁻¹≤chance ν T w := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (Real.exp (3*C)) (by norm_num : 1<(4:ℝ))
  let A := a+1
  have hA : Real.exp (3*C)≤(4:ℝ)^A := ha.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [A]; omega))
  refine ⟨A,Nat.succ_pos _,?_⟩
  filter_upwards [h] with w hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  filter_upwards [eventually_ge_atTop ((4:ℝ)^(N+1))] with T hT
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near ((one_le_pow₀ (by norm_num) : 1≤(4:ℝ)^(N+1)).trans hT) (by norm_num : 1<(4:ℝ))
  have hn : N+1≤n := by
    by_contra! hh
    exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : 1≤(4:ℝ)) (by omega : n+1≤N+1)).trans hT)) hi
  have time : T<∑ i ∈ range (n+2), (4:ℝ)^i := by
    rw [sum_range_succ]; linarith [sum_nonneg (s:=Finset.range (n+1)) (f:=fun i => (4:ℝ)^i) (fun _ _ => by positivity)]
  refine le_trans ?_ (hN (n+2) (by omega) T time)
  rw [neg_mul,Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  calc
    Real.exp (C*((n+2:ℕ):ℝ)) ≤ Real.exp ((3*C)*(n:ℝ)) := by
      apply Real.exp_le_exp.mpr; push_cast; have n1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
      nlinarith [mul_nonneg hC.le (sub_nonneg.mpr n1)]
    _ = (Real.exp (3*C))^n := by rw [mul_comm,Real.exp_nat_mul]
    _ ≤ ((4:ℝ)^A)^n := pow_le_pow_left₀ (Real.exp_pos _).le hA _
    _ = ((4:ℝ)^n)^A := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ T^A := pow_le_pow_left₀ (by positivity) lo _

end OMA.BrownWall

open MeasureTheory ProbabilityTheory Filter Topology

open OMA.S_mo_115719

theorem OMA.solution : type_of% @OMA.S_mo_115719.main := by
  classical
  intro ν _ hc _cov
  obtain ⟨C,hC,hr⟩ := OMA.BrownWall.rate ν hc
  obtain ⟨A,hA,hw⟩ := OMA.BrownWall.polyRate hC hr
  refine ⟨A,hA,?_⟩
  let S (T : ℝ) := {w : Sample | (T^A)⁻¹≤chance ν T w}
  have hm (T : ℝ) : MeasurableSet (S T) := measurableSet_le measurable_const (OMA.BrownWall.chanceMeas ν T)
  have hh := tendsto_integral_filter_of_dominated_convergence (μ:=law ν) (l:=atTop)
    (F:=fun T w => (S T).indicator (fun _ => (1:ℝ)) w) (f:=fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (Eventually.of_forall (fun T => (measurable_const.indicator (hm T)).aestronglyMeasurable))
    (Eventually.of_forall (fun T => Eventually.of_forall (fun w => by by_cases h : w∈S T <;> simp [h])))
    (integrable_const _) (by
      filter_upwards [hw] with w hw
      apply tendsto_const_nhds.congr'
      filter_upwards [hw] with T hT
      exact (Set.indicator_of_mem (show w∈S T from hT) (fun _ => (1:ℝ))).symm)
  have eqn (T : ℝ) : (∫ w, (S T).indicator (fun _ => (1:ℝ)) w ∂law ν)=(law ν).real (S T) := integral_indicator_one (hm T)
  simpa only [eqn,integral_const,probReal_univ,one_smul] using hh

