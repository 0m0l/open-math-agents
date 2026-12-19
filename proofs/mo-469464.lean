import OMAStatements.S_mo_469464
import Mathlib

namespace OMA.Aux469464
open OMA.S_mo_469464 MeasureTheory Filter Set Function
open scoped Topology ENNReal ContDiff
noncomputable def G (y : ℝ) := y * Real.smoothTransition (y-1)
noncomputable def K := deriv (deriv G)
noncomputable def P (y : ℝ) := G (2*y)/2-G y
noncomputable def D (y : ℝ) := 2*K (2*y)-K y
theorem gSmooth : ContDiff ℝ ∞ G := contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
theorem kSmooth : ContDiff ℝ ∞ K := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp gSmooth).2).2
theorem pSmooth : ContDiff ℝ ∞ P := (gSmooth.comp (contDiff_const.mul contDiff_id)).div_const 2 |>.sub gSmooth
theorem dSmooth : ContDiff ℝ ∞ D := (contDiff_const.mul (kSmooth.comp (contDiff_const.mul contDiff_id))).sub kSmooth
theorem gLow {t : ℝ} (h : t<1) : G =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [gt_mem_nhds h] with x hx
  simp [G,Real.smoothTransition.zero_of_nonpos (by linarith : x-1 ≤ 0)]
theorem gHigh {t : ℝ} (h : 2<t) : G =ᶠ[𝓝 t] id := by
  filter_upwards [lt_mem_nhds h] with x hx
  simp [G,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x-1)]
theorem kZero (y : ℝ) (hy : y ∉ Icc (1:ℝ) 2) : K y=0 := by
  rcases not_and_or.mp hy with h|h
  · simpa [K] using (gLow (lt_of_not_ge h)).deriv.deriv_eq
  · simpa [K] using (gHigh (lt_of_not_ge h)).deriv.deriv_eq
theorem pZero (y : ℝ) (hy : y ∉ Icc (1/2:ℝ) 2) : P y=0 := by
  rcases not_and_or.mp hy with h|h
  · simp [P,(gLow (by linarith : 2*y<1)).eq_of_nhds,(gLow (by linarith : y<1)).eq_of_nhds]
  · simp [P,(gHigh (by linarith : 2<2*y)).eq_of_nhds,(gHigh (by linarith : 2<y)).eq_of_nhds]
theorem dZero (y : ℝ) (hy : y ∉ Icc (1/2:ℝ) 2) : D y=0 := by
  rw [D,kZero,kZero] <;> simp_all [Set.mem_Icc] <;> grind
theorem bounds : ∃ C : ℝ, 0<C ∧ ∀ y, |K y|≤C ∧ |D y|≤C ∧ |P y|≤C := by
  obtain ⟨k,hk⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn kSmooth.continuous.continuousOn
  obtain ⟨d,hd⟩ := (isCompact_Icc (a:=(1/2:ℝ)) (b:=2)).exists_bound_of_continuousOn dSmooth.continuous.continuousOn
  obtain ⟨p,hp⟩ := (isCompact_Icc (a:=(1/2:ℝ)) (b:=2)).exists_bound_of_continuousOn pSmooth.continuous.continuousOn
  refine ⟨1+|k|+|d|+|p|,by positivity,fun y=>⟨?_,?_,?_⟩⟩
  · by_cases h : y∈Icc (1:ℝ) 2
    · have := hk y h; rw [Real.norm_eq_abs] at this; grind [le_abs_self k,abs_nonneg d,abs_nonneg p]
    · rw [kZero y h,abs_zero]; positivity
  · by_cases h : y∈Icc (1/2:ℝ) 2
    · have := hd y h; rw [Real.norm_eq_abs] at this; grind [le_abs_self d,abs_nonneg k,abs_nonneg p]
    · rw [dZero y h,abs_zero]; positivity
  · by_cases h : y∈Icc (1/2:ℝ) 2
    · have := hp y h; rw [Real.norm_eq_abs] at this; grind [le_abs_self p,abs_nonneg d,abs_nonneg k]
    · rw [pZero y h,abs_zero]; positivity
theorem massK : (∫ y, K y)=1 := by
  have es : support K ⊆ Ioc 0 3 := by
    intro y hy
    by_contra! h
    apply hy
    exact kZero _ (by simp_all [Set.mem_Ioc,Set.mem_Icc]; grind)
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc (0:ℝ) 3) (by intro x hx; exact notMem_support.mp (fun h=>hx (es h)))]
  rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤3)]
  rw [show (∫ y in (0:ℝ)..3, K y) = deriv G 3-deriv G 0 from intervalIntegral.integral_deriv_eq_sub
    (fun y _ => (contDiff_infty_iff_deriv.mp gSmooth).2.differentiable (by simp) y)
    (kSmooth.continuous.intervalIntegrable ..)]
  rw [(gHigh (by norm_num : (2:ℝ)<3)).deriv_eq,(gLow (by norm_num : (0:ℝ)<1)).deriv_eq]
  simp
theorem kLimit (f : LOne) : ∀ᵐ x : ℝ, Tendsto (fun j : ℕ => ∫ y, ((2:ℝ)^j*K (2^j*(y-x))) • f y) atTop (𝓝 (f x)) := by
  obtain ⟨C,hC,hh⟩ := bounds
  have hi := (L1.integrable_coeFn f)
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average_norm_sub hi.locallyIntegrable] with x hx
  let r (j : ℕ) : ℝ := 2/(2:ℝ)^j
  have hr : Tendsto r atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun j=>show 0<2/(2:ℝ)^j by positivity)⟩
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℝ)))
  apply tendsto_integral_smul_of_tendsto_average_norm_sub (4*C)
    ((hx.comp (Besicovitch.tendsto_filterAt volume x)).comp hr)
  · exact Eventually.of_forall fun _=>hi.integrableOn
  · apply tendsto_const_nhds.congr
    intro j
    rw [integral_const_mul,show (fun y : ℝ=> K (2^j*(y-x)))=(fun t=>K (2^j*t)) ∘ (fun y=>y+(-x)) from by ext; simp [sub_eq_add_neg]]
    change 1 = (2:ℝ)^j * ∫ y, K (2^j*(y+ -x))
    rw [integral_add_right_eq_self (fun t : ℝ => K (2^j*t)) (-x), Measure.integral_comp_mul_left,massK,smul_eq_mul,abs_of_pos (by positivity : 0<((2:ℝ)^j)⁻¹)]
    field_simp
  · filter_upwards with j y hy
    have hz : K ((2:ℝ)^j*(y-x)) ≠ 0 := by intro h; exact hy (by simp [h])
    have hb := by_contra fun h => hz (kZero _ h)
    change |y-x| ≤ 2/(2:ℝ)^j
    rw [abs_le,le_div_iff₀ (by positivity)]
    constructor
    · exact le_trans (by apply neg_nonpos.mpr; positivity : -(2/(2:ℝ)^j)≤0) (nonneg_of_mul_nonneg_right (by linarith [hb.1] : 0 ≤ (2:ℝ)^j*(y-x)) (by positivity : 0<(2:ℝ)^j))
    · nlinarith [show 1 ≤ (2:ℝ)^j*(y-x) from hb.1,show (2:ℝ)^j*(y-x) ≤ 2 from hb.2,show 0 < (2:ℝ)^j by positivity]
  · filter_upwards with j y
    rw [Real.closedBall_eq_Icc, Measure.real,Real.volume_Icc, ENNReal.toReal_ofReal (by dsimp [r]; linarith [show 0 < 2/(2:ℝ)^j by positivity])]
    rw [abs_mul,abs_of_pos (show 0<(2:ℝ)^j by positivity)]
    have eqn : x+r j-(x-r j) = 4/(2:ℝ)^j := by dsimp [r]; ring
    rw [eqn,div_div_eq_mul_div]
    nlinarith [(mul_le_mul_of_nonneg_left (hh ((2:ℝ)^j*(y-x))).1 (show 0 ≤ (2:ℝ)^j by positivity))]

noncomputable def ev (u : LOne) (k : ℝ→ℝ) : ℂ := ∫ y, u y * (k y : ℂ)
theorem evInt (u : LOne) {k : ℝ→ℝ} (hk : Continuous k) {C : ℝ} (hb : ∀ y, |k y|≤C) :
    Integrable (fun y=> u y*(k y:ℂ)) := by
  apply (L1.integrable_coeFn u).mul_bdd (Complex.continuous_ofReal.comp hk).aestronglyMeasurable
  exact Eventually.of_forall (fun y=> by simpa using hb y)
theorem evBound (u : LOne) {k : ℝ→ℝ} {C : ℝ} (hb : ∀ y, |k y|≤C) : ‖ev u k‖ ≤ C*‖u‖ := by
  rw [L1.norm_eq_integral_norm,←integral_const_mul]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn u).norm.const_mul _)
  filter_upwards with y
  simpa [norm_mul,mul_comm C] using mul_le_mul_of_nonneg_left (hb y) (norm_nonneg (u y))
noncomputable def evMap (k : ℝ→ℝ) (hk : Continuous k) (C : ℝ) (hb : ∀y,|k y|≤C) : LOne →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u=>ev u k
      map_add' := by
        intro u v
        rw [ev,ev,ev,←integral_add (evInt u hk hb) (evInt v hk hb)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with y hy
        change (u+v) y * (k y : ℂ) = u y * (k y : ℂ) + v y * (k y : ℂ)
        rw [hy]; exact add_mul _ _ _
      map_smul' := by
        intro c u
        change (∫y, (c • u) y * (k y:ℂ))= c*(∫y, u y*(k y:ℂ))
        rw [←integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c u] with y hy
        simp [hy,mul_assoc] } C (fun u=>evBound u hb)
theorem overlap {k : ℝ→ℝ} {C : ℝ} (hC : 0≤C) (hb : ∀y,|k y|≤C)
    (hs : ∀y, y∉Icc (1/2:ℝ) 2 → k y=0) (t : ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range J, |k ((2:ℝ)^j*t)| ≤ 3*C := by
  classical
  let S := (Finset.range J).filter (fun j=> (2:ℝ)^j*t∈Icc (1/2:ℝ) 2)
  have he : (∑ j ∈ Finset.range J, |k ((2:ℝ)^j*t)|) = ∑ j ∈ S, |k ((2:ℝ)^j*t)| := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro j hj hj'
    have hz : (2:ℝ)^j*t∉Icc (1/2:ℝ) 2 := fun hh=>hj' (Finset.mem_filter.mpr ⟨hj,hh⟩)
    simp [hs _ hz]
  rw [he]
  by_cases hn : S.Nonempty
  · let i := S.min' hn
    have hi : (2:ℝ)^i*t ∈ Icc (1/2:ℝ) 2 := (Finset.mem_filter.mp (S.min'_mem hn)).2
    have ht : 0≤t := nonneg_of_mul_nonneg_right (by linarith [hi.1] : 0≤(2:ℝ)^i*t) (by positivity)
    have hc : S ⊆ Finset.Icc i (i+2) := by
      intro j hj
      refine Finset.mem_Icc.mpr ⟨S.min'_le _ hj,?_⟩
      by_contra! hn'
      have hp : (2:ℝ)^(i+3) ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
      have hl := mul_le_mul_of_nonneg_right hp ht
      have hu := (Finset.mem_filter.mp hj).2.2
      rw [pow_add] at hl
      nlinarith [hi.1]
    have hcard := Finset.card_le_card hc
    rw [Nat.card_Icc] at hcard
    have hh : (S.card : ℝ) ≤ 3 := by exact_mod_cast (show S.card ≤ 3 by omega)
    calc
      _ ≤ ∑ _j ∈ S, C := Finset.sum_le_sum (fun _ _=>hb _)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hh hC
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn,hC]
theorem sumBound (u : LOne) {k : ℝ→ℝ} (hk : Continuous k) {C : ℝ} (hC : 0≤C)
    (hb : ∀y, |k y|≤C) (hs : ∀y, y∉Icc (1/2:ℝ) 2 → k y=0) (x : ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range J, ‖ev u (fun y => k ((2:ℝ)^j*(y-x)))‖ ≤ (3*C)*‖u‖ := by
  let V (j : ℕ) (y : ℝ) := u y*(k ((2:ℝ)^j*(y-x)) : ℂ)
  have hv j : Integrable (V j) := evInt u (hk.comp (by fun_prop)) (fun _=>hb _)
  calc
    _ ≤ ∑ j ∈ Finset.range J, ∫ y, ‖V j y‖ := Finset.sum_le_sum (fun j _=>norm_integral_le_integral_norm _)
    _ = ∫ y, ∑ j ∈ Finset.range J, ‖V j y‖ := (integral_finsetSum _ (fun j _=>(hv j).norm)).symm
    _ ≤ ∫ y, (3*C)*‖u y‖ := by
      apply integral_mono (integrable_finsetSum _ (fun j _=>(hv j).norm)) ((L1.integrable_coeFn u).norm.const_mul _)
      intro y
      simp only [V,norm_mul,Complex.norm_real,Real.norm_eq_abs,←Finset.mul_sum]
      simpa [mul_comm (3*C)] using mul_le_mul_of_nonneg_left (overlap hC hb hs (y-x) J) (norm_nonneg (u y))
    _ = _ := by rw [integral_const_mul,L1.norm_eq_integral_norm]


noncomputable def dil (k : ℝ→ℝ) (A x y : ℝ) := k (A*(y-x))
theorem dilCont {k : ℝ→ℝ} (hk : Continuous k) (A x : ℝ) : Continuous (dil k A x) := hk.comp (by fun_prop)
theorem pDer (y : ℝ) : HasDerivAt P (deriv G (2*y)-deriv G y) y := by
  have h := fun t=> (gSmooth.differentiable (by simp) t).hasDerivAt
  have hh := (((h (2*y)).comp y ((hasDerivAt_id y).const_mul 2)).div_const 2).sub (h y)
  convert hh using 1 <;> first | rfl | ring
theorem pDer2 (y : ℝ) : HasDerivAt (deriv P) (D y) y := by
  rw [show deriv P = fun t=>deriv G (2*t)-deriv G t from funext (fun t=>(pDer t).deriv)]
  have h := fun t=> ((contDiff_infty_iff_deriv.mp gSmooth).2.differentiable (by simp) t).hasDerivAt
  convert ((h (2*y)).comp y ((hasDerivAt_id y).const_mul 2)).sub (h y) using 1 <;> first | rfl | (unfold D K; ring)
theorem transfer (u v w : LOne) (hu : IsWeakDerivative u v) (hv : IsWeakDerivative v w)
    (A x : ℝ) (hA : 0<A) : (A:ℂ)^2*ev u (dil D A x) = ev w (dil P A x) := by
  let φ (t : ℝ) : ℂ := (P (A*(t-x)) : ℝ)
  have sm : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp (pSmooth.comp (by fun_prop))
  have hs : HasCompactSupport φ := by
    apply HasCompactSupport.intro (isCompact_Icc (a:=x) (b:=x+2/A))
    intro t ht
    have hm : A*(t-x)∉Icc (1/2:ℝ) 2 := by
      intro hh
      apply ht
      obtain ⟨hl,hr⟩ := hh
      constructor
      · have hz := nonneg_of_mul_nonneg_right (by linarith : 0≤A*(t-x)) hA
        linarith
      · have := (le_div_iff₀ hA).mpr (by linarith [mul_comm (t-x) A] : (t-x)*A≤2)
        linarith
    simp [φ,pZero _ hm]
  have hd (t : ℝ) : HasDerivAt (fun y:ℝ=> A*(y-x)) A t := by
    simpa using ((hasDerivAt_id t).sub_const x).const_mul A
  have hf : deriv φ = fun t=>((deriv P (A*(t-x))*A:ℝ):ℂ) := by
    funext t
    exact ((pSmooth.differentiable (by simp) (A*(t-x))).hasDerivAt.comp t (hd t)).ofReal_comp.deriv
  have hf2 : deriv (deriv φ) = fun t=>(A:ℂ)^2*(dil D A x t : ℂ) := by
    rw [hf]
    funext t
    calc
      _ = ((D (A*(t-x))*A*A:ℝ):ℂ) := ((((pDer2 (A*(t-x))).comp t (hd t)).mul_const A).ofReal_comp).deriv
      _ = _ := by simp [dil]; ring
  have he := hu (deriv φ) (contDiff_infty_iff_deriv.mp sm).2 hs.deriv
  rw [hv φ sm hs,neg_neg,hf2] at he
  rw [ev,←integral_const_mul]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with y
  ring
noncomputable def wt (j : ℕ) (z : ℂ) := Complex.exp (z*((2*(j:ℝ)*Real.log 2 : ℝ):ℂ))
theorem wtNorm (j : ℕ) (z : ℂ) : ‖wt j z‖ = Real.exp (z.re*(2*j*Real.log 2)) := by
  simp only [wt,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
theorem wtOne (j : ℕ) {z : ℂ} (hz : z.re=1) : ‖wt j z‖ = ((2:ℝ)^j)^2 := by
  rw [wtNorm,hz,one_mul,show 2*(j:ℝ)*Real.log 2= (2:ℕ)*(j*Real.log 2) by ring]
  rw [Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num)]
theorem wtHalf (j : ℕ) : wt j (1/2) = (((2:ℝ)^j:ℝ):ℂ) := by
  rw [wt,show (1/2:ℂ)*((2*(j:ℝ)*Real.log 2 : ℝ):ℂ)=((j*Real.log 2:ℝ):ℂ) from by push_cast; ring,←Complex.ofReal_exp,Real.exp_nat_mul,Real.exp_log (by norm_num)]
noncomputable def wave (x : ℝ) (J : ℕ) (F : ℂ→LOne) (z : ℂ) :=
  ev (F z) (dil K 1 x)+∑ j ∈ Finset.range J, wt j z * ev (F z) (dil D (2^j) x)
theorem waveHalf (x : ℝ) (J : ℕ) (F : ℂ→LOne) : wave x J F (1/2) =
    ∫ y, ((2:ℝ)^J*K (2^J*(y-x))) • F (1/2) y := by
  obtain ⟨C,hC,hh⟩ := bounds
  let u := F (1/2)
  have hi (j : ℕ) := evInt u (dilCont kSmooth.continuous ((2:ℝ)^j) x) (C:=C) (fun y=>(hh _).1)
  have hd (j : ℕ) := evInt u (dilCont dSmooth.continuous ((2:ℝ)^j) x) (C:=C) (fun y=>(hh _).2.1)
  have scaled (j : ℕ) : Integrable (fun y=>((2:ℝ)^j*K (2^j*(y-x))) • u y) := by
    convert (hi j).const_mul (((2:ℝ)^j:ℝ):ℂ) using 1
    ext y
    simp [dil,Complex.real_smul]; ring
  induction J with
  | zero =>
    simp [wave,dil,ev,Complex.real_smul,mul_comm]
  | succ j ih =>
    rw [wave,Finset.sum_range_succ,←add_assoc,←wave,ih,wtHalf,ev,←integral_const_mul]
    change (∫ y, ((2:ℝ)^j*K (2^j*(y-x))) • u y) + _ = _
    rw [←integral_add (scaled j) ((hd j).const_mul (((2:ℝ)^j:ℝ):ℂ))]
    apply integral_congr_ae
    filter_upwards with y
    simp [dil,D,pow_succ,Complex.real_smul,show 2*((2:ℝ)^j*(y-x))=((2:ℝ)^j*2)*(y-x) by ring,u]
    ring


theorem waveDiff {F : ℂ→LOne} {s : Set ℂ} (hF : DiffContOnCl ℂ F s) (x : ℝ) (J : ℕ) :
    DiffContOnCl ℂ (wave x J F) s := by
  obtain ⟨C,hC,hh⟩ := bounds
  have hk {k : ℝ→ℝ} (hc : Continuous k) (hb : ∀y,|k y|≤C) :
      DiffContOnCl ℂ (fun z=>ev (F z) k) s :=
    (evMap k hc C hb).differentiable.comp_diffContOnCl hF
  change DiffContOnCl ℂ (fun z=>wave x J F z) s
  induction J with
  | zero => simpa [wave] using hk (dilCont kSmooth.continuous 1 x) (fun y=>(hh _).1)
  | succ j ih =>
    have hw : Differentiable ℂ (wt j) := Complex.differentiable_exp.comp (differentiable_id.mul_const _)
    have hd := hk (dilCont dSmooth.continuous ((2:ℝ)^j) x) (fun y=>(hh _).2.1)
    simpa [wave,Finset.sum_range_succ,Pi.add_def,add_assoc,smul_eq_mul] using ih.add (hw.diffContOnCl.smul hd)
theorem triangle (F : ℂ→LOne) (x : ℝ) (J : ℕ) (z : ℂ) :
    ‖wave x J F z‖ ≤ ‖ev (F z) (dil K 1 x)‖+
      ∑ j ∈ Finset.range J, ‖wt j z‖*‖ev (F z) (dil D (2^j) x)‖ := by
  apply (norm_add_le ..).trans
  apply add_le_add_right
  simpa only [norm_mul] using (norm_sum_le (Finset.range J) (fun j=>wt j z * ev (F z) (dil D (2^j) x)))
theorem waveBdd (F : ℂ→LOne) (x : ℝ) (J : ℕ)
    (hB : Bornology.IsBounded (F '' {z : ℂ | z.re ∈ Icc (0:ℝ) 1})) :
    ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Ioo (0:ℝ) 1 → ‖wave x J F z‖ ≤ M := by
  obtain ⟨C,hC,hh⟩ := bounds
  obtain ⟨B,hb⟩ := hB.exists_norm_le
  refine ⟨C*B+∑ j ∈ Finset.range J, Real.exp (2*j*Real.log 2)*(C*B),?_⟩
  intro z hz
  have hu : ‖F z‖≤B := hb _ ⟨z,⟨hz.1.le,hz.2.le⟩,rfl⟩
  apply (triangle ..).trans
  apply add_le_add ((evBound (F z) (fun y=>(hh _).1)).trans (mul_le_mul_of_nonneg_left hu hC.le))
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul _ ((evBound (F z) (fun y=>(hh _).2.1)).trans (mul_le_mul_of_nonneg_left hu hC.le)) (norm_nonneg _) (Real.exp_pos _).le
  rw [wtNorm,Real.exp_le_exp]
  simpa using mul_le_mul_of_nonneg_right hz.2.le (by positivity : 0 ≤ 2*(j:ℝ)*Real.log 2)
theorem edgeL {C B : ℝ} (hC : 0<C) (hh : ∀y, |K y|≤C ∧ |D y|≤C ∧ |P y|≤C)
    (F : ℂ→LOne) (x : ℝ) (J : ℕ) (z : ℂ) (hz : z.re=0) (hb : ‖F z‖≤B) :
    ‖wave x J F z‖≤(4*C)*B := by
  apply (triangle ..).trans
  simp only [wtNorm,hz,zero_mul,Real.exp_zero,one_mul]
  have ha := evBound (F z) (k:=dil K 1 x) (fun _=>(hh _).1)
  have hd := sumBound (F z) dSmooth.continuous hC.le (fun y=>(hh _).2.1) dZero x J
  exact (add_le_add ha hd).trans (by nlinarith [mul_le_mul_of_nonneg_left hb hC.le])
theorem edgeR {C B : ℝ} (hC : 0<C) (hh : ∀y, |K y|≤C ∧ |D y|≤C ∧ |P y|≤C)
    (F : ℂ→LOne) (x : ℝ) (J : ℕ) (z : ℂ) (hz : z.re=1) (u v : LOne)
    (h₁ : IsWeakDerivative (F z) u) (h₂ : IsWeakDerivative u v)
    (hb : ‖F z‖+‖u‖+‖v‖≤B) : ‖wave x J F z‖≤(4*C)*B := by
  apply (triangle ..).trans
  have he (j : ℕ) : ‖wt j z‖*‖ev (F z) (dil D (2^j) x)‖=‖ev v (dil P (2^j) x)‖ := by
    rw [←transfer (F z) u v h₁ h₂ ((2:ℝ)^j) x (by positivity),norm_mul,norm_pow,wtOne j hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(2:ℝ)^j)]
  simp_rw [he]
  have ha := evBound (F z) (k:=dil K 1 x) (fun _=>(hh _).1)
  have hp := sumBound v pSmooth.continuous hC.le (fun y=>(hh _).2.2) pZero x J
  apply (add_le_add ha hp).trans
  have hb' : ‖F z‖+‖v‖≤ B := by linarith [norm_nonneg u]
  nlinarith [mul_le_mul_of_nonneg_left hb' hC.le,mul_nonneg hC.le (norm_nonneg (F z)),mul_nonneg hC.le (norm_nonneg v)]

end OMA.Aux469464

open OMA.Aux469464 OMA.S_mo_469464 MeasureTheory Set Filter
theorem OMA.solution : type_of% @OMA.S_mo_469464.main := by
  obtain ⟨C,hC,hh⟩ := bounds
  refine ⟨4*C,by positivity,?_⟩
  intro F g h B hB hc hd hbd _ _ _ hdata
  have hF : DiffContOnCl ℂ F (Complex.re ⁻¹' Ioo (0:ℝ) 1) := ⟨hd,by rwa [Complex.closure_preimage_re,closure_Ioo zero_ne_one]⟩
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [kLimit (F (1/2))] with x hx
  apply le_of_tendsto' hx.norm
  intro j
  rw [←waveHalf x j F]
  apply PhragmenLindelof.vertical_strip (waveDiff hF x j) _ _ _ (by norm_num : 0 ≤ (1/2:ℂ).re) (by norm_num : (1/2:ℂ).re≤1)
  · obtain ⟨M,hm⟩ := waveBdd F x j hbd
    refine ⟨0,by simpa using Real.pi_pos,0,?_⟩
    rw [Asymptotics.isBigO_iff]
    use M
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun z hz=>by simpa using hm z hz
  · intro z hz
    have he : z = (z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hz]
    apply edgeL hC hh F x j z hz
    simpa only [←he] using (hdata z.im).2.2.1
  · intro z hz
    have he : z = 1+(z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hz]
    have hh' := hdata z.im
    simp only [←he] at hh'
    exact edgeR hC hh F x j z hz _ _ hh'.1 hh'.2.1 hh'.2.2.2

