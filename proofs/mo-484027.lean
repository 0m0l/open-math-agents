import OMAStatements.S_mo_484027


open OMA.S_mo_484027 Set Filter MeasureTheory
open scoped Topology Interval
namespace StandingWave

noncomputable section

def weight (a : ℝ) (Q : ℝ → ℝ) (r : ℝ) := r^a*Q r
def velocity (a : ℝ) (Q V : ℝ → ℝ) (r : ℝ) := a*r^(a-1)*Q r+r^a*V r
def flux (a : ℝ) (Q V : ℝ → ℝ) (r : ℝ) :=
  Real.cosh r*weight a Q r - Real.sinh r*velocity a Q V r

theorem weightDeriv {a r : ℝ} {Q V : ℝ → ℝ} (hr : 0 < r) (dq : HasDerivAt Q (V r) r) :
    HasDerivAt (weight a Q) (velocity a Q V r) r := by
  exact (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).mul dq

private theorem scalePow {r : ℝ} (hr : 0 < r) (a : ℝ) :
    r^(a-1) = r^a/r ∧ r^(a-2) = r^a/r^2 := by
  constructor <;> rw [Real.rpow_sub hr] <;> norm_num

theorem fluxDeriv {a p r : ℝ} {Q V : ℝ → ℝ} (hr : 0 < r) (dq : HasDerivAt Q (V r) r)
    (dv : HasDerivAt V (Q r-(Q r)^(p-1)-2*a/r*V r) r) :
    HasDerivAt (flux a Q V) (density a p Q r) r := by
  have dw := weightDeriv (a:=a) hr dq
  have u := ((Real.hasDerivAt_rpow_const (p:=a-1) (Or.inl hr.ne')).const_mul a).mul dq
  have v := (Real.hasDerivAt_rpow_const (p:=a) (Or.inl hr.ne')).mul dv
  have d2 := u.add v
  apply (((Real.hasDerivAt_cosh r).mul dw).sub ((Real.hasDerivAt_sinh r).mul d2)).congr_deriv
  simp only [weight,velocity,density,Pi.add_apply,Pi.mul_apply]
  rw [show a-1-1 = a-2 by ring,(scalePow hr a).1,(scalePow hr a).2]
  field_simp <;> ring

theorem slopeSinh (r : ℝ) (hr : r ≠ 0) : dslope Real.sinh 0 r = Real.sinh r/r := by
  rw [dslope_of_ne _ hr,slope_def_field]; simp

theorem continuousSinhSlope : Continuous (dslope Real.sinh 0) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases eq : r=0
  · subst r; exact continuousAt_dslope_same.mpr (Real.hasDerivAt_sinh 0).differentiableAt
  · exact (continuousAt_dslope_of_ne eq).mpr Real.continuous_sinh.continuousAt

theorem flux0 {a : ℝ} (ha : 0 < a) (Q V : ℝ → ℝ) :
    flux a Q V 0 = 0 := by simp [flux,weight,Real.zero_rpow ha.ne']

theorem fluxCont0 {a : ℝ} (ha : 0 < a) {Q V : ℝ → ℝ}
    (cq : ContinuousOn Q (Ici 0)) (cv : ContinuousOn V (Ici 0)) :
    ContinuousWithinAt (flux a Q V) (Ici 0) 0 := by
  let f (r : ℝ) := Real.cosh r*(r^a*Q r)-dslope Real.sinh 0 r*(r^a*(a*Q r+r*V r))
  have cp : Continuous (fun r : ℝ ↦ r^a) := Real.continuous_rpow_const ha.le
  have hc : ContinuousOn f (Ici 0) := Real.continuous_cosh.continuousOn.mul
    (cp.continuousOn.mul cq) |>.sub (continuousSinhSlope.continuousOn.mul
      (cp.continuousOn.mul ((continuousOn_const.mul cq).add (continuousOn_id.mul cv))))
  have eq (r : ℝ) (hr : r ∈ Ici (0:ℝ)) : flux a Q V r = f r := by
    rcases (mem_Ici.mp hr).eq_or_lt with h | h
    · subst r; simp [f,flux0 ha,Real.zero_rpow ha.ne']
    · dsimp [flux,weight,velocity,f]; rw [slopeSinh _ h.ne',(scalePow h a).1]; field_simp <;> ring
  exact (hc.congr eq) 0 (mem_Ici.mpr le_rfl)

theorem translated {a μ : ℝ} {Q : ℝ → ℝ} (asym : Tendsto (tail a Q) atTop (𝓝 μ)) (s : ℝ) :
    Tendsto (fun r : ℝ ↦ Real.exp r*r^a*Q |r-s|) atTop (𝓝 (Real.exp s*μ)) := by
  have sub : Tendsto (fun r : ℝ ↦ r-s) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have frac : Tendsto (fun r : ℝ ↦ r/(r-s)) atTop (𝓝 1) := by
    have rat := (tendsto_inv_atTop_zero.comp sub).const_mul s
    have lim := rat.const_add 1
    apply (show Tendsto (fun r : ℝ ↦ 1+s*(r-s)⁻¹) atTop (𝓝 1) by simpa using lim).congr'
    filter_upwards [eventually_gt_atTop s] with r hr
    field_simp [sub_ne_zero.mpr hr.ne']; ring
  have power := (Real.continuousAt_rpow_const (1:ℝ) a (Or.inl one_ne_zero)).tendsto.comp frac
  have lim := (power.mul (asym.comp sub)).const_mul (Real.exp s)
  apply (show Tendsto (fun r : ℝ ↦ Real.exp s*((r/(r-s))^a*tail a Q (r-s))) atTop (𝓝 (Real.exp s*μ)) by simpa using lim).congr'
  filter_upwards [eventually_gt_atTop (max 0 s)] with r hr
  have rp : 0 < r := (le_max_left _ _).trans_lt hr
  have rs : 0 < r-s := sub_pos.mpr ((le_max_right _ _).trans_lt hr)
  rw [abs_of_pos rs,Real.div_rpow rp.le rs.le,tail]
  rw [show Real.exp r = Real.exp s*Real.exp (r-s) by rw [← Real.exp_add]; ring_nf]
  field_simp [(Real.rpow_pos_of_pos rs a).ne'] <;> ring

end
end StandingWave


open OMA.S_mo_484027 Set Filter MeasureTheory
open scoped Topology Interval
namespace StandingWave

theorem nearIntegrable {a p : ℝ} (ha : 0 < a) {Q : ℝ → ℝ}
    (cq : ContinuousOn Q (Ici 0)) (pq : ∀ r ≥ 0, 0 < Q r) :
    IntegrableOn (density a p Q) (Ioc 0 1) := by
  let g (r : ℝ) := dslope Real.sinh 0 r*(r^2*(Q r)^(p-1)-a*(a-1)*Q r)
  have qc (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ContinuousWithinAt Q (Icc 0 1) r :=
    (cq _ hr.1).mono (fun _ hx ↦ hx.1)
  have hc : ContinuousOn g (Icc 0 1) := by
    intro r hr
    have qpow := (Real.continuousAt_rpow_const (Q r) (p-1) (Or.inl (pq r hr.1).ne')).comp_continuousWithinAt (qc r hr)
    exact continuousSinhSlope.continuousWithinAt.mul (((continuousWithinAt_id.pow 2).mul qpow).sub
      (continuousWithinAt_const.mul (qc r hr)))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have int : IntegrableOn (fun r : ℝ ↦ r^(a-1)) (Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have comp := int.mul_bdd (c:=B)
    ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (show ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) 1), ‖g r‖ ≤ B by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hB r (Ioo_subset_Icc_self hr))
  apply (integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr
  apply comp.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have rp : 0 < r := hr.1
  dsimp [density,g]
  rw [slopeSinh _ rp.ne',Real.rpow_sub rp,Real.rpow_sub rp]
  norm_num; field_simp <;> ring

private theorem matchingLimit {a μ : ℝ} {Q V : ℝ → ℝ} (asym : Tendsto (tail a Q) atTop (𝓝 μ))
    (dq : ∀ r > 0, HasDerivAt Q (V r) r) {L : ℝ} (lim : Tendsto (flux a Q V) atTop (𝓝 L)) :
    μ = L := by
  let w := weight a Q
  let v := velocity a Q V
  let g (r : ℝ) := Real.exp (-r)*Real.exp (-r)
  let H (r : ℝ) := Real.exp r*(w r-v r)/2
  have tend : Tendsto g atTop (𝓝 0) := by simpa [g] using Real.tendsto_exp_neg_atTop_nhds_zero.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have ew : Tendsto (fun r ↦ Real.exp (-r)*w r) atTop (𝓝 0) := by
    have t := tend.mul asym
    apply (show Tendsto (fun r ↦ g r*tail a Q r) atTop (𝓝 0) by simpa using t).congr
    intro r; dsimp [w,weight,tail,g]; rw [Real.exp_neg]; field_simp
  have hl : Tendsto H atTop (𝓝 L) := by
    have td := (lim.sub ew).div (tend.const_sub 1) (by norm_num : (1:ℝ)-0 ≠ 0)
    apply (show Tendsto (fun r ↦ (flux a Q V r-Real.exp (-r)*w r)/(1-g r)) atTop (𝓝 L) by simpa [Pi.div_def] using td).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have big := Real.one_lt_exp_iff.mpr hr
    have ne : 1-(Real.exp r)⁻¹*(Real.exp r)⁻¹ ≠ 0 := by
      have hi : (Real.exp r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ big
      nlinarith [mul_self_lt_mul_self (inv_nonneg.mpr (Real.exp_pos r).le) hi]
    dsimp [g,H,flux,w,v]
    rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
    apply (div_eq_iff ne).2
    field_simp; ring
  have f1 (r : ℝ) (hr : 0 < r) := weightDeriv (a:=a) hr (dq r hr)
  have de (r : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-r)) r := by
    simpa using (hasDerivAt_id r).neg.exp
  let f' (r : ℝ) := -Real.exp (-r)*w r+Real.exp (-r)*v r
  let g' (r : ℝ) := -2*g r
  have df (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) : HasDerivAt (fun s ↦ Real.exp (-s)*w s) (f' r) r :=
    (de r).mul (f1 r hr)
  have dg (r : ℝ) (_ : r ∈ Ioi (0:ℝ)) : HasDerivAt g (g' r) r := by
    apply ((de r).mul (de r)).congr_deriv
    dsimp [g,g']; ring
  have nz (r : ℝ) (_ : r ∈ Ioi (0:ℝ)) : g' r ≠ 0 := by dsimp [g,g']; positivity
  have ratio : Tendsto (fun r ↦ f' r/g' r) atTop (𝓝 L) := by
    apply hl.congr
    intro r
    dsimp [f',g',g,H]; rw [Real.exp_neg]; field_simp; ring
  have res := HasDerivAt.lhopital_zero_atTop_on_Ioi df dg nz ew tend ratio
  apply tendsto_nhds_unique asym
  apply res.congr
  intro r; dsimp [g,w,tail,weight]; rw [Real.exp_neg]; field_simp <;> ring

theorem evaluate {a p μ : ℝ} {Q V : ℝ → ℝ} (ha : 0 < a)
    (cq : ContinuousOn Q (Ici 0)) (cv : ContinuousOn V (Ici 0)) (dq : ∀ r > 0, HasDerivAt Q (V r) r)
    (dv : ∀ r > 0, HasDerivAt V (Q r-(Q r)^(p-1)-2*a/r*V r) r)
    (asym : Tendsto (tail a Q) atTop (𝓝 μ)) (int : IntegrableOn (density a p Q) (Ioi 0)) :
    μ = ∫ s in Ioi (0:ℝ), density a p Q s := by
  have der (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) := fluxDeriv hr (dq r hr) (dv r hr)
  have lim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi der int
  have id := integral_Ioi_of_hasDerivAt_of_tendsto (fluxCont0 ha cq cv) der int lim
  rw [flux0 ha,sub_zero] at id
  exact (matchingLimit asym dq lim).trans id.symm

end StandingWave


open OMA.S_mo_484027 Set Filter MeasureTheory
open scoped Topology Interval
namespace StandingWave

noncomputable section

def major (a p B : ℝ) (r : ℝ) := B/2*(
  B^(p-2)*Real.exp (-(p-2)*r) + |a*(a-1)| *r^(-2:ℝ))

theorem densityCont {a p : ℝ} {Q : ℝ → ℝ} (pos : ∀ r ≥ 0, 0 < Q r)
    (cq : ContinuousOn Q (Ici 0)) : ContinuousOn (density a p Q) (Ioi 0) := by
  intro r hr
  have q : ContinuousAt Q r := (cq r (mem_Ici.mpr hr.le)).continuousAt (Ici_mem_nhds hr)
  have qpow := (Real.continuousAt_rpow_const (Q r) (p-1) (Or.inl (pos r hr.le).ne')).comp q
  exact (Real.continuous_sinh.continuousAt.mul
    (((Real.continuousAt_rpow_const r a (Or.inl hr.ne')).mul qpow).sub
      ((continuousAt_const.mul (Real.continuousAt_rpow_const r (a-2) (Or.inl hr.ne'))).mul q))).continuousWithinAt

theorem tailBound {a p B r : ℝ} {Q : ℝ → ℝ}
    (ha : 0 ≤ a) (hp : 2 < p) (hB : 0 < B) (hr : 1 ≤ r)
    (hq : 0 < Q r) (cap : tail a Q r ≤ B) :
    |density a p Q r| ≤ major a p B r := by
  have rp : 0 < r := by linarith
  have ra := Real.rpow_pos_of_pos rp a
  have large := Real.one_le_rpow hr ha
  have exp := Real.exp_pos r
  have weight : Real.exp r * Q r ≤ B := by
    exact (mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left large exp.le) hq.le).trans cap
  have small : Q r ≤ B*Real.exp (-r) := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (le_div_iff₀ exp).mpr (by linarith)
  have nonlinear := Real.rpow_le_rpow hq.le small (by linarith : 0 ≤ p-2)
  rw [Real.mul_rpow hB.le (Real.exp_pos _).le,← Real.exp_mul] at nonlinear
  rw [show -r*(p-2) = -(p-2)*r by ring] at nonlinear
  have curv (r : ℝ) (hr : 0 < r) : r^(a-2) = r^a*r^(-2:ℝ) := by rw [← Real.rpow_add hr]; congr 1 <;> ring
  have normq : Q r^(p-1) = Q r*(Q r)^(p-2) := by
    rw [← Real.rpow_one (Q r)] at ⊢
    simp only [Real.rpow_one]
    rw [show p-1 = (p-2)+1 by ring,Real.rpow_add hq,Real.rpow_one,mul_comm]
  have sh : |Real.sinh r| ≤ Real.exp r/2 := by
    rw [abs_of_pos (Real.sinh_pos_iff.mpr rp),Real.sinh_eq]; linarith [Real.exp_pos (-r)]
  have fac : density a p Q r = Real.sinh r*(r^a*Q r)*((Q r)^(p-2)-a*(a-1)*r^(-2:ℝ)) := by
    dsimp [density]; rw [curv r rp,normq]; ring
  rw [fac,abs_mul,abs_mul,abs_of_pos (mul_pos ra hq)]
  have v := Real.rpow_pos_of_pos rp (-2)
  calc
    _ ≤ (Real.exp r/2*(r^a*Q r))*(|(Q r)^(p-2)|+|a*(a-1)*r^(-2:ℝ)|) :=
      mul_le_mul (mul_le_mul_of_nonneg_right sh (mul_pos ra hq).le) (abs_sub _ _) (abs_nonneg _) (by positivity)
    _ ≤ B/2*(B^(p-2)*Real.exp (-(p-2)*r)+|a*(a-1)| *r^(-2:ℝ)) := by
      rw [abs_of_pos (Real.rpow_pos_of_pos hq _),abs_mul,abs_of_pos v]
      have m : Real.exp r/2*(r^a*Q r) ≤ B/2 := by dsimp [tail] at cap; linarith
      gcongr

theorem majorInt {p R : ℝ} (hp : 2 < p) (hr : 0 < R) (a B : ℝ) :
    IntegrableOn (major a p B) (Ioi R) ∧ (∫ x in Ioi R, major a p B x) =
    B/2*(B^(p-2)*Real.exp (-(p-2)*R)/(p-2)+|a*(a-1)|/R) := by
  have e := integrableOn_exp_mul_Ioi (by linarith : -(p-2) < 0) R
  have q := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hr
  refine ⟨((e.const_mul (B^(p-2))).add (q.const_mul |a*(a-1)|)).const_mul (B/2),?_⟩
  unfold major
  rw [integral_const_mul,integral_add (e.const_mul _) (q.const_mul _),integral_const_mul,integral_const_mul,
    integral_exp_mul_Ioi (by linarith),integral_Ioi_rpow_of_lt (by norm_num) hr]
  simp only [show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one,neg_div_neg_eq,neg_div,div_neg,neg_neg]
  ring

theorem boundedProfile {a μ : ℝ} (ha : 0 ≤ a) {Q : ℝ → ℝ} (cq : ContinuousOn Q (Ici 0))
    (lim : Tendsto (tail a Q) atTop (𝓝 μ)) : ∃ B : ℝ, 0 < B ∧ ∀ r ≥ 1, tail a Q r ≤ B := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds (lt_add_one μ)))
  have cc : ContinuousOn (tail a Q) (Icc 1 R) := by
    exact (Real.continuous_exp.continuousOn.mul (Real.continuous_rpow_const ha).continuousOn).mul
      (cq.mono (fun x hx ↦ show (0:ℝ) ≤ x from zero_le_one.trans hx.1))
  obtain ⟨H,h⟩ := isCompact_Icc.exists_bound_of_continuousOn cc
  refine ⟨max 1 (max H (μ+1)),lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro r hr
  by_cases m : r ≤ R
  · exact ((le_abs_self _).trans (h r ⟨hr,m⟩)).trans ((le_max_left ..).trans (le_max_right ..))
  · exact (hR _ (le_of_not_ge m)).le.trans ((le_max_right ..).trans (le_max_right ..))

end
end StandingWave


open OMA.S_mo_484027 StandingWave Set Filter MeasureTheory
open scoped Topology Interval

theorem OMA.solution : type_of% @OMA.S_mo_484027.main := by
  intro N p μ Q V hN hp hsub hμ pq cq cv derivs
  dsimp only
  let a := ((N:ℝ)-1)/2
  have ha : 0 < a := by
    dsimp [a]
    have h : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  intro asym
  obtain ⟨B,hB,cap⟩ := boundedProfile ha.le cq asym
  have me := (densityCont (a:=a) (p:=p) pq cq)
  have tailI (B R : ℝ) (hB : 0 < B) (hR : 1 ≤ R) (cap : ∀ r ≥ R, tail a Q r ≤ B) :
      IntegrableOn (density a p Q) (Ioi R) := by
    refine (majorInt hp (zero_lt_one.trans_le hR) a B).1.mono' ?_ ?_
    · exact (me.mono (Ioi_subset_Ioi (by linarith : 0 ≤ R))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have h := hR.trans hr.le
      exact tailBound ha.le hp hB h (pq _ (by linarith)) (cap _ hr.le)
  have int : IntegrableOn (density a p Q) (Ioi 0) := by
    have both := (nearIntegrable (p:=p) ha cq pq).union (tailI _ 1 hB le_rfl cap)
    simpa [Ioc_union_Ioi] using both
  have dq := fun r hr ↦ (derivs r hr).1
  have dv (r : ℝ) (hr : 0 < r) : HasDerivAt V (Q r-(Q r)^(p-1)-2*a/r*V r) r := by
    convert (derivs r hr).2 using 1; dsimp [a]; ring
  have exactμ := evaluate ha cq cv dq dv asym int
  refine ⟨int,exactμ,⟨B,hB,cap⟩,?_,translated asym⟩
  intro C R hC hR capR
  have h0 := zero_lt_one.trans_le hR
  have split := intervalIntegral.integral_Ioi_sub_Ioi int h0.le
  rw [← split,exactμ]
  have eq : (∫ x in Ioi (0:ℝ), density a p Q x) -
      ((∫ x in Ioi (0:ℝ), density a p Q x)-(∫ x in Ioi R,density a p Q x)) =
      ∫ x in Ioi R,density a p Q x := by ring
  rw [eq,← (majorInt hp h0 a C).2]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (majorInt hp h0 a C).1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact tailBound ha.le hp hC (hR.trans hr.le) (pq _ (h0.trans hr).le) (capR _ hr.le)
