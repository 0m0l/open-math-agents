import OMAStatements.S_mo_412913

namespace OMA.GammaCorrection

open OMA.S_mo_412913 Complex Filter Topology Set MeasureTheory Metric

private theorem gamDiff {z : ℂ} (hz : 0<z.re) : DifferentiableAt ℂ Gamma z := by
  apply differentiableAt_Gamma
  intro n he
  rw [he] at hz
  simp at hz
  linarith

private theorem funDiff {z : ℂ} (hz : 0<z.re) : DifferentiableAt ℂ F z := by
  have hg := gamDiff hz
  have an : AnalyticAt ℂ Gamma z := by
    apply DifferentiableOn.analyticAt (s := {w : ℂ | 0<w.re})
    · exact fun w hw => (gamDiff hw).differentiableWithinAt
    · exact (isOpen_lt continuous_const continuous_re).mem_nhds hz
  unfold F
  have h := hg.csin.pow 2
  exact (h.mul an.deriv.differentiableAt).div h.cexp (exp_ne_zero _)

private theorem gamBound {z : ℂ} (hz : 0<z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz,Real.Gamma_eq_integral hz]
  unfold GammaIntegral
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

private theorem stripBound {x : ℝ} (hx : 2≤x) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, x≤z.re → z.re≤x+1 → ‖F z‖ ≤ C := by
  have cont : ContinuousOn Real.Gamma (Icc (x-1) (x+2)) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono (fun t ht => by
      have := ht.1; exact (show 0<t by linarith))
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image cont
  have gab (z : ℂ) (hl : x-1≤z.re) (hr : z.re≤x+2) : ‖Gamma z‖≤A :=
    (gamBound (by linarith)).trans (hA (mem_image_of_mem _ ⟨hl,hr⟩))
  let f := fun w : ℂ => sin w ^ 2 / exp (sin w ^ 2)
  have fc : Continuous f := (Complex.continuous_sin.pow 2).div ((Complex.continuous_sin.pow 2).cexp) (fun _ => exp_ne_zero _)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) A).bddAbove_image fc.norm.continuousOn
  refine ⟨max 0 (B*(2*A)),le_max_left ..,?_⟩
  intro z hl hr
  have zA := gab z (by linarith) (by linarith)
  have loc (w : ℂ) (hw : w∈ball z 1) : x-1≤w.re ∧ w.re≤x+2 := by
    have hd : ‖w-z‖ < 1 := by simpa [mem_ball,dist_eq_norm] using hw
    have he := abs_re_le_norm (w-z)
    rw [sub_re,abs_le] at he
    constructor <;> linarith [he.1,he.2]
  have hd : ‖deriv Gamma z‖≤2*A := by
    have ch := Complex.norm_deriv_le_div_of_mapsTo_ball (f := Gamma) (c := z) (R₁ := 1) (R₂ := 2*A)
      (fun w hw => (gamDiff (by linarith [(loc w hw).1])).differentiableWithinAt)
      (fun w hw => show dist (Gamma w) (Gamma z)≤2*A from
        (dist_le_norm_add_norm ..).trans (by linarith [gab w (loc w hw).1 (loc w hw).2])) (by norm_num)
    simpa using ch
  have hh : ‖f (Gamma z)‖≤B := hB (mem_image_of_mem _ (by simpa using zA : Gamma z∈closedBall 0 A))
  have eq : F z=f (Gamma z)*deriv Gamma z := by unfold F; dsimp [f]; ring
  rw [eq,norm_mul]
  exact (mul_le_mul hh hd (norm_nonneg _) ((norm_nonneg _).trans hh)).trans (le_max_right ..)

private noncomputable def w : ℂ := -(2*(Real.pi:ℂ)*I)
private noncomputable def den (z : ℂ) := exp (w*z)-1

private theorem wne : w≠0 := by simp [w,Real.pi_ne_zero,I_ne_zero]

private theorem dden (z : ℂ) : HasDerivAt den (exp (w*z)*w) z := by
  have a : HasDerivAt (fun t : ℂ => w*t) w z := by simpa using (hasDerivAt_id z).const_mul w
  exact a.cexp.sub_const 1

private theorem denVert (y : ℝ) : den ((y:ℂ)*I) = (Real.exp (2*Real.pi*y)-1 : ℂ) := by
  unfold den w
  rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 2
  linear_combination -2*(Real.pi:ℂ)*(y:ℂ)*I_sq

private theorem denPeriodic (z : ℂ) : den (1+z) = den z := by
  have eq : exp w=1 := by rw [w,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  simp [den,mul_add,exp_add,eq]

private theorem denNZ {z : ℂ} (hz : 0<z.im) : den z≠0 := by
  intro he
  have ht := congrArg norm (sub_eq_zero.mp he : exp (w*z)=1)
  simp only [norm_exp,norm_one,Real.exp_eq_one_iff] at ht
  simp [w,mul_re,mul_im] at ht
  exact hz.ne' ht

private theorem denRoots {z : ℂ} (h0 : 0≤z.re) (h1 : z.re≤1) (he : den z=0) : z=0 ∨ z=1 := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp he : exp (w*z)=1)
  have hz : z=-(n:ℂ) := by
    apply mul_left_cancel₀ wne
    rw [hn]
    unfold w; ring
  rw [hz] at h0 h1 ⊢
  simp only [neg_re,intCast_re] at h0 h1
  have a : 0≤-n := by exact_mod_cast h0
  have b : -n≤1 := by exact_mod_cast h1
  have : n=0 ∨ n= -1 := by omega
  rcases this with rfl|rfl <;> simp

private noncomputable def extension (U : ℂ → ℂ) (z : ℂ) : ℂ :=
  if den z=0 then deriv U z/deriv den z else U z/den z

private theorem extCont {U : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℂ U z)
    (van : den z=0 → U z=0) : ContinuousAt (extension U) z := by
  by_cases hz : den z=0
  · have dd : deriv den z ≠ 0 := (dden z).deriv ▸ mul_ne_zero (exp_ne_zero _) wne
    have hdc := continuousAt_dslope_same.mpr (dden z).differentiableAt
    have huc := continuousAt_dslope_same.mpr hu
    have nd : dslope den z z≠0 := by simpa using dd
    apply (huc.div hdc nd).congr_of_eventuallyEq
    filter_upwards [hdc.eventually_ne nd] with t ht
    by_cases eq : t=z
    · subst t; simp [extension,hz]
    · change extension U t = dslope U z t / dslope den z t
      rw [dslope_of_ne _ eq,dslope_of_ne _ eq]
      rw [dslope_of_ne _ eq,slope_def_field,hz,sub_zero] at ht
      have nt : den t≠0 := by intro h; simp [h] at ht
      simp [extension,nt,slope_def_field,van hz,hz]
      field_simp [sub_ne_zero.mpr eq]
  · apply (hu.continuousAt.div (dden z).continuousAt hz).congr_of_eventuallyEq
    filter_upwards [(dden z).continuousAt.eventually_ne hz] with t ht
    simp [extension,ht]

private noncomputable def symmF (x : ℝ) (z : ℂ) :=
  F ((x:ℂ)+z) + F ((x:ℂ)+1-z) - (F (x:ℂ) + F ((x:ℂ)+1))

private noncomputable def sideF (x : ℝ) (z : ℂ) := F ((x:ℂ)+z) - F ((x:ℂ)-z)
private noncomputable def G (x : ℝ) := extension (symmF x)
private noncomputable def V (x y : ℝ) := extension (sideF x) ((y:ℂ)*I)

private theorem symDiff {x : ℝ} (hx : 2≤x) {z : ℂ} (h0 : 0≤z.re) (h1 : z.re≤1) :
    DifferentiableAt ℂ (symmF x) z := by
  have a := funDiff (z := (x:ℂ)+z) (by simp only [add_re,ofReal_re]; linarith)
  have b := funDiff (z := (x:ℂ)+1-z) (by simp only [add_re,sub_re,ofReal_re,one_re]; linarith)
  exact ((a.comp z (f := fun t : ℂ => (x:ℂ)+t) (by fun_prop)).add
    (b.comp z (f := fun t : ℂ => (x:ℂ)+1-t) (by fun_prop))).sub_const _

private theorem gCont {x : ℝ} (hx : 2≤x) {z : ℂ} (h0 : 0≤z.re) (h1 : z.re≤1) :
    ContinuousAt (G x) z := by
  apply extCont (symDiff hx h0 h1)
  intro h
  rcases denRoots h0 h1 h with rfl|rfl <;> simp [symmF,add_comm]

private theorem gDiff {x : ℝ} (hx : 2≤x) {z : ℂ}
    (h0 : 0≤z.re) (h1 : z.re≤1) (hz : 0<z.im) : DifferentiableAt ℂ (G x) z := by
  apply ((symDiff hx h0 h1).div (dden z).differentiableAt (denNZ hz)).congr_of_eventuallyEq
  filter_upwards [(dden z).continuousAt.eventually_ne (denNZ hz)] with t ht
  simp [G,extension,ht]

private theorem vCont {x : ℝ} (hx : 0<x) : Continuous (V x) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let z := (y:ℂ)*I
  have zr : z.re=0 := by simp [z]
  have a := funDiff (z := (x:ℂ)+z) (by simpa [zr] using hx)
  have b := funDiff (z := (x:ℂ)-z) (by simpa [zr] using hx)
  have dd : DifferentiableAt ℂ (sideF x) z :=
    (a.comp z (f := fun t : ℂ => (x:ℂ)+t) (by fun_prop)).sub
      (b.comp z (f := fun t : ℂ => (x:ℂ)-t) (by fun_prop))
  change ContinuousAt ((extension (sideF x)) ∘ (fun y : ℝ => (y:ℂ)*I)) y
  have van (hz : den z=0) : sideF x z=0 := by
    rcases denRoots (by simp [zr]) (by simp [zr]) hz with h|h
    · simp [h,sideF]
    · rw [h,one_re] at zr; norm_num at zr
  exact (extCont dd van).comp (f := fun y : ℝ => (y:ℂ)*I) (by fun_prop)

private theorem asTrunc (x : ℝ) {R : ℝ} (hR : 0≤R) :
    truncated x R = -I * ∫ y in 0..R, V x y := by
  unfold truncated
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hR
  intro y hy
  have dn := denNZ (z := (y:ℂ)*I) (by simpa using hy.1)
  unfold V extension
  rw [if_neg dn,denVert]; rfl

private theorem sides (x : ℝ) {y : ℝ} (hy : 0<y) :
    G x (1+(y:ℂ)*I) - G x ((y:ℂ)*I) = V (x+1) y - V x y := by
  let z := (y:ℂ)*I
  have h : den z≠0 := denNZ (by simpa [z] using hy)
  change G x (1+z) - G x z = extension (sideF (x+1)) z - extension (sideF x) z
  simp only [G,extension,denPeriodic,if_neg h,symmF,sideF,ofReal_add,ofReal_one]
  rw [show (x:ℂ)+(1+z)=(x:ℂ)+1+z by ring,show (x:ℂ)+1-(1+z)=(x:ℂ)-z by ring]
  ring

private theorem bottomFun (x : ℝ) {t : ℝ} (h0 : 0<t) (h1 : t<1) :
    G x (t:ℂ) + G x ((1-t:ℝ):ℂ) = -symmF x (t:ℂ) := by
  have h (a : ℝ) (a0 : 0<a) (a1 : a<1) : den (a:ℂ)≠0 := by
    intro h
    rcases denRoots a0.le a1.le h with h|h
    · exact a0.ne' (by exact_mod_cast h)
    · exact a1.ne (by exact_mod_cast h)
  have ht := h t h0 h1
  have ht' := h (1-t) (by linarith) (by linarith)
  unfold G extension
  rw [if_neg ht,if_neg ht',ofReal_sub,ofReal_one]
  have sy : symmF x (1-(t:ℂ)) = symmF x (t:ℂ) := by
    unfold symmF
    rw [show (x:ℂ)+(1-t)=x+1-t by ring,show (x:ℂ)+1-(1-t)=x+t by ring,add_comm (F _)]
  rw [sy,show (1-(t:ℂ))=1+(-(t:ℂ)) by ring,denPeriodic]
  have en := exp_ne_zero (w*(t:ℂ))
  unfold den at ht ⊢
  rw [mul_neg,exp_neg]
  have rev : 1-exp (w*(t:ℂ)) ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp ht).symm
  field_simp [ht,en,rev] <;> ring

private noncomputable def hor (x R t : ℝ) := G x ((t:ℂ)+(R:ℂ)*I)
private noncomputable def ver (x t y : ℝ) := G x ((t:ℂ)+(y:ℂ)*I)
private noncomputable def topEdge (x R : ℝ) := ∫ t in (0:ℝ)..1, hor x R t

private theorem hcLine {x : ℝ} (hx : 2≤x) (R : ℝ) : ContinuousOn (hor x R) (Icc 0 1) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt ((G x) ∘ fun u : ℝ => (u:ℂ)+(R:ℂ)*I) t
  exact (gCont hx (by simpa using ht.1) (by simpa using ht.2)).comp (by fun_prop)

private theorem vcLine {x : ℝ} (hx : 2≤x) {t : ℝ} (t0 : 0≤t) (t1 : t≤1) :
    Continuous (ver x t) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  change ContinuousAt ((G x) ∘ fun r : ℝ => (t:ℂ)+(r:ℂ)*I) y
  exact (gCont hx (by simpa using t0) (by simpa using t1)).comp (by fun_prop)

private theorem rect {x R : ℝ} (hx : 2≤x) (hR : 0≤R) :
    truncated (x+1) R - truncated x R = topEdge x 0 - topEdge x R := by
  have cont : ContinuousOn (G x) (Icc 0 1 ×ℂ Icc 0 R) :=
    fun z hz => (gCont hx hz.1.1 hz.1.2).continuousWithinAt
  have diff : DifferentiableOn ℂ (G x) (Ioo 0 1 ×ℂ Ioo 0 R) :=
    fun z hz => (gDiff hx hz.1.1.le hz.1.2.le hz.2.1).differentiableWithinAt
  have eq := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (G x) 0 ⟨1,R⟩ (by simpa [uIcc_of_le hR] using cont) (by simpa [hR] using diff)
  change topEdge x 0-topEdge x R + I • (∫ y in 0..R, ver x 1 y) -
        I • (∫ y in 0..R, ver x 0 y)=0 at eq
  have vs : (∫ y in 0..R, ver x 1 y)-(∫ y in 0..R, ver x 0 y) =
      (∫ y in 0..R, V (x+1) y)-(∫ y in 0..R, V x y) := by
    rw [← intervalIntegral.integral_sub ((vcLine hx (by norm_num) le_rfl).intervalIntegrable ..)
        ((vcLine hx le_rfl (by norm_num)).intervalIntegrable ..),
      ← intervalIntegral.integral_sub ((vCont (x := x+1) (by linarith)).intervalIntegrable ..)
        ((vCont (x := x) (by linarith)).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro y hy
    simpa [ver] using sides x hy.1
  rw [asTrunc _ hR,asTrunc _ hR]
  simp only [smul_eq_mul] at eq
  linear_combination -eq + I*vs

private theorem bottom {x : ℝ} (hx : 2≤x) :
    topEdge x 0 = (F (x:ℂ)+F ((x:ℂ)+1))/2 - ∫ t in (0:ℝ)..1, F ((x:ℂ)+t) := by
  let f := fun t : ℝ => F ((x:ℂ)+t)
  let g := fun t : ℝ => G x (t:ℂ)
  have cf : ContinuousOn f (Icc 0 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact (funDiff (z := (x:ℂ)+t) (by simp only [add_re,ofReal_re]; linarith [ht.1])).continuousAt.comp
      (f := fun t : ℝ => (x:ℂ)+t) (by fun_prop)
  have cg : ContinuousOn g (Icc 0 1) := by
    have c := hcLine hx 0
    unfold hor at c
    simpa only [ofReal_zero,zero_mul,add_zero] using c
  have flip (A : ℝ → ℂ) :
      (∫ t in (0:ℝ)..1, A (1-t)) = ∫ t in (0:ℝ)..1, A t := by
    simpa using intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) A 1
  have ints {A : ℝ → ℂ} (ca : ContinuousOn A (Icc 0 1)) :
      IntervalIntegrable (fun t => A (1-t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    apply ca.comp (by fun_prop : ContinuousOn (fun t : ℝ => 1-t) (Icc 0 1))
    intro t ht; exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have ai {A : ℝ → ℂ} (ca : ContinuousOn A (Icc 0 1)) : IntervalIntegrable A volume 0 1 :=
    ca.intervalIntegrable_of_Icc zero_le_one
  let C := F (x:ℂ)+F ((x:ℂ)+1)
  have rel : (∫ t in (0:ℝ)..1, g t+g (1-t)) =
      ∫ t in (0:ℝ)..1, C-(f t+f (1-t)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    change G x (t:ℂ)+G x (↑(1-t:ℝ)) = _
    rw [bottomFun x ht.1 ht.2]
    dsimp [C,f,symmF]
    push_cast
    rw [show (x:ℂ)+(1-t)=x+1-t by ring]
    ring
  rw [intervalIntegral.integral_add (ai cg) (ints cg),intervalIntegral.integral_sub
    intervalIntegrable_const ((ai cf).add (ints cf)),intervalIntegral.integral_add (ai cf) (ints cf),
    flip,flip,intervalIntegral.integral_const] at rel
  simp only [sub_zero,one_smul] at rel
  have eq : topEdge x 0=∫ t in (0:ℝ)..1,g t := by simp [topEdge,hor,g]
  rw [eq]
  change _ = C/2 - ∫ t in (0:ℝ)..1, f t
  linear_combination rel/2

private theorem topZero {x : ℝ} (hx : 2≤x) :
    Tendsto (topEdge x) atTop (𝓝 0) := by
  obtain ⟨C,c0,hC⟩ := stripBound hx
  have decay : Tendsto (fun R : ℝ => 4*C/(Real.exp (2*Real.pi*R)-1)) atTop (𝓝 0) := by
    apply Tendsto.const_div_atTop
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity)))
  apply squeeze_zero_norm' _ decay
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have pos : 0<Real.exp (2*Real.pi*R)-1 := by
    apply sub_pos.mpr; exact Real.one_lt_exp_iff.mpr (by positivity)
  have est (t : ℝ) (ht : t∈Icc 0 1) : ‖hor x R t‖ ≤ 4*C/(Real.exp (2*Real.pi*R)-1) := by
    let z := (t:ℂ)+(R:ℂ)*I
    have zr : z.re=t := by simp [z]
    have zi : z.im=R := by simp [z]
    have non := denNZ (z := z) (zi ▸ hR)
    have A : ‖F ((x:ℂ)+z)‖≤C :=
      hC _ (by simp [zr,ht.1]) (by simp [zr,ht.2])
    have B : ‖F ((x:ℂ)+1-z)‖≤C :=
      hC _ (by simp only [sub_re,add_re,ofReal_re,one_re,zr]; linarith [ht.2])
        (by simp only [sub_re,add_re,ofReal_re,one_re,zr]; linarith [ht.1])
    have D : ‖F (x:ℂ)‖≤C := hC _ (by simp) (by simp)
    have E : ‖F ((x:ℂ)+1)‖≤C := hC _ (by simp) (by simp)
    have hS : ‖symmF x z‖≤4*C := (norm_sub_le ..).trans (by
      linarith [norm_add_le (F ((x:ℂ)+z)) (F ((x:ℂ)+1-z)),norm_add_le (F (x:ℂ)) (F ((x:ℂ)+1))])
    have wR : (w*z).re=2*Real.pi*R := by simp [w,mul_re,mul_im,zr,zi]
    have hden : Real.exp (2*Real.pi*R)-1≤‖den z‖ := by
      simpa [den,norm_exp,wR] using norm_sub_norm_le (exp (w*z)) 1
    change ‖extension (symmF x) z‖ ≤ _
    rw [extension,if_neg non,norm_div]
    exact div_le_div₀ (by positivity) hS pos hden
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := hor x R) (fun t ht => est t (by rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le,ht.2⟩))
  simpa [topEdge] using b

private noncomputable def fr (x : ℝ) :=
  Real.sin (Real.Gamma x)^2 * deriv Real.Gamma x / Real.exp (Real.sin (Real.Gamma x)^2)

private theorem rgDiff {s : ℝ} (hs : 0<s) : DifferentiableAt ℝ Real.Gamma s :=
  Real.differentiableAt_Gamma (fun n => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private theorem realF {x : ℝ} (hx : 0<x) : F (x:ℂ) = (fr x:ℂ) := by
  have h := (gamDiff (z := (x:ℂ)) hx).hasDerivAt.comp_ofReal
  have hr := (rgDiff hx).hasDerivAt.ofReal_comp
  have eq : (fun t : ℝ => Gamma (t:ℂ)) = (fun t => (Real.Gamma t:ℂ)) := by
    funext t; exact Gamma_ofReal t
  rw [eq] at h
  have same := h.unique hr
  simp only [F,fr,Gamma_ofReal,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_sin,Complex.ofReal_exp,same]

private theorem gammaSlope {x : ℝ} (hx : 0<x) :
    Real.log x * Real.Gamma (x+1) ≤ deriv Real.Gamma (x+1) := by
  have xp : 0<x+1 := by linarith
  have dp := ((rgDiff xp).hasDerivAt.log (Real.Gamma_pos_of_pos xp).ne')
  have h := Real.convexOn_log_Gamma.slope_le_deriv (x := x) (y := x+1) hx xp (by linarith)
    dp.differentiableAt
  rw [show deriv (Real.log ∘ Real.Gamma) (x+1)=_ from dp.deriv,slope_def_field] at h
  simp only [Function.comp_apply,Real.Gamma_add_one hx.ne',Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne',
    add_sub_cancel_right,add_sub_cancel_left,div_one] at h
  apply (le_div_iff₀ (Real.Gamma_pos_of_pos xp)).mp
  simpa only [Real.Gamma_add_one hx.ne'] using h

private theorem gammaIncreasing {s : ℝ} (hs : 2 ≤ s) : 0≤deriv Real.Gamma s := by
  have h := gammaSlope (x := s-1) (by linarith)
  rw [sub_add_cancel] at h
  exact (mul_nonneg (Real.log_nonneg (by linarith)) (Real.Gamma_pos_of_pos (by linarith)).le).trans h

private theorem frBounds {s : ℝ} (hs : 2 ≤ s) : 0≤fr s ∧ fr s ≤ deriv Real.Gamma s := by
  have ds := gammaIncreasing hs
  have sq : 0≤Real.sin (Real.Gamma s)^2 := sq_nonneg _
  have le : Real.sin (Real.Gamma s)^2≤1 := by nlinarith [Real.sin_sq_le_one (Real.Gamma s)]
  have ep : 1≤Real.exp (Real.sin (Real.Gamma s)^2) := Real.one_le_exp_iff.mpr sq
  refine ⟨by unfold fr; positivity,(div_le_iff₀ (Real.exp_pos _)).mpr ?_⟩
  calc
    _ ≤ 1*deriv Real.Gamma s := mul_le_mul_of_nonneg_right le ds
    _ ≤ _ := by rw [one_mul]; exact le_mul_of_one_le_right ds ep

private theorem rgDerCont {s : ℝ} (hs : 0<s) : ContinuousAt (deriv Real.Gamma) s := by
  have an : AnalyticAt ℂ Gamma (s:ℂ) := by
    apply DifferentiableOn.analyticAt (s := {w : ℂ | 0<w.re})
    · exact fun w hw => (gamDiff hw).differentiableWithinAt
    · exact (isOpen_lt continuous_const continuous_re).mem_nhds hs
  have h : ContDiffAt ℝ 2 Real.Gamma s := (an.contDiffAt (n := 2)).real_of_complex
  exact (h.derivWithin (m := 1) (by decide)).continuousAt

private theorem inequality {x : ℝ} (hx : 2≤x) :
    (fr x+fr (x+1))/2 - (Real.Gamma (x+1)-Real.Gamma x) ≤ (topEdge x 0).re := by
  have hxp : 0<x := by linarith
  have hxp' : 0<x+1 := by linarith
  have cp {s : ℝ} (hs : 0<s) : ContinuousAt fr s := by
    unfold fr
    have g := (Real.continuous_sin.continuousAt.comp (rgDiff hs).continuousAt).pow 2
    exact (g.mul (rgDerCont hs)).div g.rexp (Real.exp_pos _).ne'
  have iffR : (∫ t in (0:ℝ)..1, F ((x:ℂ)+t)) =
      Complex.ofReal (∫ t in (0:ℝ)..1, fr (x+t)) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change F ((x:ℂ)+(t:ℂ)) = ((fr (x+t)):ℂ)
    rw [← ofReal_add,realF (by linarith [ht.1])]
  rw [bottom hx,iffR,realF hxp,show (x:ℂ)+1=((x+1:ℝ):ℂ) by push_cast; rfl,realF hxp']
  rw [show ((fr x:ℂ)+(fr (x+1):ℂ))/2-Complex.ofReal (∫ t in (0:ℝ)..1, fr (x+t)) =
        (((fr x+fr (x+1))/2-(∫ t in (0:ℝ)..1, fr (x+t)):ℝ):ℂ) by push_cast; rfl,ofReal_re]
  apply sub_le_sub_left
  rw [intervalIntegral.integral_comp_add_left]
  simp only [add_zero]
  have le : x≤x+1 := by linarith
  have cd : ContinuousOn (deriv Real.Gamma) (Icc x (x+1)) :=
    fun s hs => (rgDerCont (by linarith [hs.1])).continuousWithinAt
  have cf : ContinuousOn fr (Icc x (x+1)) := fun s hs => (cp (by linarith [hs.1])).continuousWithinAt
  rw [← intervalIntegral.integral_deriv_eq_sub (f := Real.Gamma)
    (fun s hs => rgDiff (by rw [uIcc_of_le le] at hs; linarith [hs.1]))
    (cd.intervalIntegrable_of_Icc le)]
  exact intervalIntegral.integral_mono_on le (cf.intervalIntegrable_of_Icc le)
    (cd.intervalIntegrable_of_Icc le) (fun s hs => (frBounds (by linarith [hs.1])).2)

private theorem peak (A : ℝ) (hA : 2≤A) :
    ∃ x≥A, Real.sin (Real.Gamma (x+1))=1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.Gamma (A+1)/(2*Real.pi))
  let v := Real.pi/2+(k:ℝ)*(2*Real.pi)
  have lower : Real.Gamma (A+1)≤v := by
    dsimp [v]
    have := (div_lt_iff₀ (show 0<2*Real.pi by positivity)).mp hk
    linarith [Real.pi_pos]
  obtain ⟨m,hm⟩ := exists_nat_gt (max v (A+1))
  have um : v≤(m:ℝ) := (le_max_left ..).trans hm.le
  have am : A+1 ≤ (m:ℝ)+1 := by linarith [(le_max_right v (A+1)).trans hm.le]
  have upper : v≤Real.Gamma ((m:ℝ)+1) := by
    rw [Real.Gamma_nat_eq_factorial]; exact um.trans (by exact_mod_cast m.self_le_factorial)
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc am (Real.differentiableOn_Gamma_Ioi.continuousOn.mono
    (fun u hu => show 0<u by linarith [hu.1])) ⟨lower,upper⟩
  refine ⟨s-1,by linarith [hs.1],?_⟩
  rw [sub_add_cancel,eq]
  exact (Real.sin_add_nat_mul_two_pi _ _).trans Real.sin_pi_div_two

private theorem large (A : ℝ) : ∃ x≥A, 2≤x ∧ 1≤(topEdge x 0).re := by
  let B := max (max A 2) (Real.exp (8*Real.exp 1))
  have b2 : 2≤B := (le_max_right ..).trans (le_max_left ..)
  obtain ⟨x,bx,sin⟩ := peak B b2
  have hx : 2≤x := b2.trans bx
  have lx : 8*Real.exp 1 ≤ Real.log x := by
    have e := Real.log_le_log (Real.exp_pos _) ((le_max_right (max A 2) (Real.exp (8*Real.exp 1))).trans bx)
    simpa using e
  have h := gammaSlope (x := x) (by linarith)
  have gp : 0<Real.Gamma x := Real.Gamma_pos_of_pos (by linarith)
  have gp' : 1≤Real.Gamma (x+1) := by
    calc 1=Real.Gamma 2 := Real.Gamma_two.symm
         _ ≤ _ := Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp) (by change 2≤x+1; linarith) (by linarith)
  have fs : fr (x+1)=deriv Real.Gamma (x+1)/Real.exp 1 := by simp [fr,sin]
  have fd : 8*Real.Gamma (x+1) ≤ fr (x+1) := by
    rw [fs,le_div_iff₀ (Real.exp_pos 1)]
    nlinarith [mul_le_mul_of_nonneg_right lx (by linarith : 0≤Real.Gamma (x+1))]
  have ans := inequality hx
  refine ⟨x,(le_max_left A 2).trans ((le_max_left ..).trans bx),hx,?_⟩
  linarith [(frBounds hx).1]

private theorem negative (f : ℝ → ℂ) (tr : ∀ᶠ x in atTop, Tendsto (truncated x) atTop (𝓝 (f x))) :
    ¬ Tendsto f atTop (𝓝 0) := by
  intro lim
  have plus : Tendsto (fun x : ℝ => x+1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_id
  have sm : Tendsto (fun x : ℝ => f (x+1)-f x) atTop (𝓝 0) := by
    simpa using (lim.comp plus).sub lim
  have small := (Metric.tendsto_nhds.mp sm) 1 zero_lt_one
  obtain ⟨A,all⟩ := eventually_atTop.mp (tr.and ((plus.eventually tr).and small))
  obtain ⟨x,ax,hx,big⟩ := large A
  obtain ⟨one,two,little⟩ := all x ax
  have cond : Tendsto (fun R => truncated (x+1) R - truncated x R) atTop (𝓝 (topEdge x 0)) := by
    have hh := (tendsto_const_nhds (x := topEdge x 0) (f := (atTop : Filter ℝ))).sub (topZero hx)
    simp only [sub_zero] at hh
    exact hh.congr' ((eventually_ge_atTop (0:ℝ)).mono fun R hR => (rect hx hR).symm)
  have eq := tendsto_nhds_unique (two.sub one) cond
  change dist (f (x+1)-f x) 0 < 1 at little
  rw [eq,dist_zero_right] at little
  linarith [re_le_norm (topEdge x 0)]

private theorem integrableV {x : ℝ} (hx : 2≤x) : IntegrableOn (V x) (Ioi 0) := by
  obtain ⟨C,c0,hC⟩ := stripBound hx
  have vc := vCont (x := x) (by linarith)
  rw [← Ioc_union_Ioi_eq_Ioi (a := 0) (b := 1) zero_le_one]
  apply IntegrableOn.union (vc.intervalIntegrable 0 1).1
  apply ((integrableOn_exp_mul_Ioi (a := -(2*Real.pi)) (by linarith [Real.pi_pos]) 1).const_mul (4*C)).mono'
    vc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  have y1 : 1<y := hy
  let z := (y:ℂ)*I
  have zr : z.re=0 := by simp [z]
  have nz : den z≠0 := denNZ (by simpa [z] using (show 0<y by linarith))
  have a := hC ((x:ℂ)+z) (by simp [zr]) (by simp [zr])
  have b := hC ((x:ℂ)-z) (by simp [zr]) (by simp [zr])
  have num : ‖sideF x z‖ ≤ 2*C := (norm_sub_le ..).trans (by linarith)
  let E := Real.exp (2*Real.pi*y)
  have ey : 2≤E := by
    have p : 1≤2*Real.pi*y := by nlinarith [Real.pi_gt_three,mul_pos Real.pi_pos (sub_pos.mpr y1)]
    exact (by linarith [Real.add_one_le_exp (2*Real.pi*y)] : 2≤Real.exp (2*Real.pi*y))
  have nd : ‖den z‖=E-1 := by
    rw [denVert]
    exact_mod_cast (Complex.norm_real (E-1)).trans (Real.norm_of_nonneg (by linarith))
  change ‖extension (sideF x) z‖ ≤ 4*C*Real.exp (-(2*Real.pi)*y)
  rw [extension,if_neg nz,norm_div,nd,neg_mul,Real.exp_neg]
  change ‖sideF x z‖/(E-1) ≤ 4*C*E⁻¹
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right num (by linarith : 0≤E),mul_nonneg c0 (sub_nonneg.mpr ey)]

private theorem truncLimit {x : ℝ} (hx : 2≤x) : Tendsto (truncated x) atTop (𝓝 (correction x)) := by
  have eq : correction x = -I * ∫ y in Ioi 0, V x y := by
    unfold correction
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have dn := denNZ (z := (y:ℂ)*I) (by simpa using hy)
    unfold V extension
    rw [if_neg dn,denVert]; rfl
  rw [eq]
  apply ((intervalIntegral_tendsto_integral_Ioi 0 (integrableV hx) tendsto_id).const_mul (-I)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR using (asTrunc x hR).symm

end OMA.GammaCorrection

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412913.main) := by
  apply OMA.GammaCorrection.negative
  filter_upwards [Filter.eventually_ge_atTop (2:ℝ)] with x hx using OMA.GammaCorrection.truncLimit hx

