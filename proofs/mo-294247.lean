import OMAStatements.S_mo_294247

-- Credit: @IbnouT. Mathematical and formal assistance: Codex (GPT-6).

section
open MeasureTheory Set Filter
open OMA.S_mo_294247

namespace DensityVariance
noncomputable section

private def raw (a r x : ℝ) := Real.exp (-x) * x ^ (a + r - 1)

private theorem raw_integrable {a r : ℝ} (h : 0 < a+r) :
    IntegrableOn (raw a r) (Ioi 0) := Real.GammaIntegral_convergent h

private theorem raw_total {a r : ℝ} (h : 0 < a+r) :
    (∫ x in Ioi 0, raw a r x) = Real.Gamma (a+r) :=
  (Real.Gamma_eq_integral h).symm

private theorem raw_shift {x : ℝ} (hx : 0 < x) (a r : ℝ) :
    raw a r x = raw a 0 x * x ^ r := by
  unfold raw
  rw [mul_assoc, ← Real.rpow_add hx]
  congr 2; ring

private def combination (a x : ℝ) (terms : List (ℝ × ℝ)) : ℝ :=
  (terms.map fun t => t.1 * raw a t.2 x).sum

private theorem combination_total (a : ℝ) (terms : List (ℝ × ℝ))
    (h : ∀ t ∈ terms, 0 < a + t.2) :
    IntegrableOn (fun x => combination a x terms) (Ioi 0) ∧
    (∫ x in Ioi 0, combination a x terms) =
      (terms.map fun t => t.1 * Real.Gamma (a + t.2)).sum := by
  induction terms with
  | nil => simp [combination]
  | cons t ts ih =>
    obtain ⟨hi,he⟩ := ih (fun v hv => h v (by simp [hv]))
    have ht := h t (by simp)
    have hti := (raw_integrable ht).const_mul t.1
    change IntegrableOn (fun x => t.1 * raw a t.2 x + combination a x ts) _ ∧ _
    refine ⟨hti.add hi, ?_⟩
    change (∫ x in Ioi 0, t.1 * raw a t.2 x + combination a x ts) = _
    rw [integral_add hti hi, integral_const_mul, raw_total ht, he]
    simp

private def coefficients (b c m : ℝ) : List (ℝ × ℝ) :=
  [(1,2*b), (c^2,2), (m^2,0), (-2*c,b+1), (-2*m,b), (2*c*m,1)]

private theorem square_identity {x : ℝ} (hx : 0 < x) (a b c m : ℝ) :
    combination a x (coefficients b c m) = raw a 0 x * (x^b - c*x-m)^2 := by
  have h2b : x^(2*b) = (x^b)^2 := by rw [two_mul,Real.rpow_add hx,pow_two]
  have hone : x^(b+1) = x^b * x := by rw [Real.rpow_add hx,Real.rpow_one]
  simp [combination,coefficients, raw_shift hx a (2*b),raw_shift hx a 2,
    raw_shift hx a (b+1),raw_shift hx a b,raw_shift hx a 1,h2b,hone]
  ring

private theorem nonaffine {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (c m : ℝ) :
    ¬ ∀ x : ℝ, 0 < x → x^b = c*x + m := by
  intro h
  have hlim : Tendsto (fun x : ℝ => x^b) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa [ContinuousWithinAt, Real.zero_rpow hb.ne'] using
      ((Real.continuous_rpow_const hb.le).continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)
  have hl : Tendsto (fun x : ℝ => c*x+m) (nhdsWithin 0 (Ioi 0)) (nhds m) := by
    have hh : Continuous (fun x : ℝ => c*x+m) := by fun_prop
    simpa [ContinuousWithinAt] using (hh.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)
  have eqn : (fun x : ℝ => x^b) =ᶠ[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => c*x+m) :=
    Filter.eventuallyEq_of_mem self_mem_nhdsWithin (fun x hx => h x hx)
  have hm : m = 0 := tendsto_nhds_unique hl (hlim.congr' eqn)
  have hc := h 1 (by norm_num)
  simp [hm] at hc
  have htwo := h 2 (by norm_num)
  simp [hm,←hc] at htwo
  exact hb1 ((Real.rpow_right_inj (by norm_num : (0:ℝ)<2) (by norm_num)).mp
    (by simpa using htwo : (2:ℝ)^b=2^ (1:ℝ)))

theorem residual_positive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≠ 1) :
    0 < residualVariance a b := by
  let g := gammaMoment a b
  let c := b*g/a
  let m := g-c*a
  let L := coefficients b c m
  have hi : ∀ t ∈ L, 0 < a+t.2 := by
    intro t ht
    simp only [L, coefficients,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h|h|h <;> subst t <;> dsimp <;> linarith
  obtain ⟨hint,he⟩ := combination_total a L hi
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun x => combination a x L) := by
    filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_Ioi] with x hx
    have xp : 0 < x := hx
    rw [show combination a x L = _ from square_identity xp a b c m]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos xp _).le) (sq_nonneg _)
  have pos : 0 < ∫ x in Ioi 0, combination a x L := by
    by_contra! h
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
      (le_antisymm h (integral_nonneg_of_ae hnn))
    have eqn : (fun x : ℝ => x^b) =ᵐ[volume.restrict (Ioi 0)] (fun x => c*x+m) := by
      filter_upwards [hz,self_mem_ae_restrict (μ:=volume) measurableSet_Ioi] with x hx hx0
      have xp : 0 < x := hx0
      change combination a x L = 0 at hx
      rw [show combination a x L = _ from square_identity xp a b c m] at hx
      have hr : 0 < raw a 0 x := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos xp _)
      have hh := (mul_eq_zero.mp hx).resolve_left hr.ne'
      nlinarith [sq_nonneg (x^b-c*x-m)]
    have heq := Measure.eqOn_open_of_ae_eq eqn isOpen_Ioi
      (Real.continuous_rpow_const hb.le).continuousOn (by fun_prop)
    exact nonaffine hb hb1 c m (fun x hx => heq hx)
  have G := Real.Gamma_pos_of_pos ha
  have G1 := Real.Gamma_add_one ha.ne'
  have G2 : Real.Gamma (a+2) = (a+1)*a*Real.Gamma a := by
    rw [show a+2=a+1+1 by ring,Real.Gamma_add_one (by linarith : a+1≠0),G1]
    ring
  have Gb1 : Real.Gamma (a+(b+1)) = (a+b)*Real.Gamma (a+b) := by
    rw [← add_assoc,Real.Gamma_add_one (by linarith : a+b≠0)]
  rw [he] at pos
  simp only [L, coefficients, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,one_mul] at pos
  rw [G2,Gb1,G1] at pos
  have hg : Real.Gamma (a+b) = g * Real.Gamma a := by
    dsimp [g,gammaMoment]
    field_simp
  rw [hg] at pos
  unfold residualVariance
  change 0 < (Real.Gamma (a+2*b) / Real.Gamma a - g^2 - (b*g)^2/a) / a^(2*b)
  apply div_pos _ (Real.rpow_pos_of_pos ha _)
  dsimp [m,c] at pos
  field_simp [ne_of_gt ha, ne_of_gt G] at pos ⊢
  nlinarith [pos]

theorem registered_variance {p : ℝ} (hp : 1 < p) (h2 : p ≠ 2) :
    0 < residualVariance (shape p) (powerRatio p) := by
  apply residual_positive
  · unfold shape; positivity
  · unfold powerRatio
    have h : 2 / p < 2 := (div_lt_iff₀ (by linarith : 0<p)).mpr (by linarith)
    linarith
  · unfold powerRatio
    intro h
    field_simp [show p ≠ 0 by linarith] at h
    exact h2 (by linarith)


end
end DensityVariance
end

section

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace DensityExistence

private abbrev Plane := ℝ × ℝ

private theorem regular_map {F : Plane → Plane} (hm : Measurable F)
    {s : Set Plane} (hs : MeasurableSet s) {D : Plane → Plane →L[ℝ] Plane}
    (hd : ∀ x ∈ s, HasStrictFDerivAt F (D x) x)
    (hb : ∀ x ∈ s, Function.Bijective (D x)) :
    (volume.restrict s).map F ≪ volume := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun t ht hzero => ?_
  rw [Measure.map_apply hm ht, Measure.restrict_apply (hm ht)]
  apply measure_null_of_locally_null
  intro x hx
  let e := (LinearEquiv.ofBijective (D x).toLinearMap (hb x hx.2)).toContinuousLinearEquiv
  have he : HasStrictFDerivAt F (e : Plane →L[ℝ] Plane) x := hd x hx.2
  let h := he.toOpenPartialHomeomorph F
  let v := s ∩ h.source
  have hv : MeasurableSet v := hs.inter h.open_source.measurableSet
  have dv (z) (hz : z ∈ v) := (hd z hz.1).hasFDerivAt.hasFDerivWithinAt (s := v)
  have hi : InjOn F v := h.injOn.mono inter_subset_right
  have hw := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure Plane)
    hv.nullMeasurableSet dv hi
  have hn (z) (hz : z ∈ v) : (D z).det ≠ 0 :=
    (LinearEquiv.ofBijective (D z).toLinearMap (hb z hz.1)).isUnit_det'.ne_zero
  have hac := withDensity_absolutelyContinuous'
    (aemeasurable_ofReal_abs_det_fderivWithin (volume : Measure Plane) hv dv)
    ((ae_restrict_mem hv).mono fun z hz => (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hn z hz))).ne')
  have hbnd := hac.map hm
  rw [hw] at hbnd
  have htzero := hbnd ((Measure.restrict_le_self (μ := (volume : Measure Plane))
    (s := F '' v)).absolutelyContinuous hzero)
  rw [Measure.map_apply hm ht, Measure.restrict_apply (hm ht)] at htzero
  refine ⟨(F ⁻¹' t ∩ s) ∩ h.source, inter_mem self_mem_nhdsWithin ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (h.open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source)
  · simpa only [v, inter_assoc] using htzero

private noncomputable def pairFun (p q : ℝ) (z : Plane) : Plane :=
  (z.1 ^ p + z.2 ^ p, z.1 ^ q + z.2 ^ q)

private noncomputable def row (p : ℝ) (z : Plane) : Plane →L[ℝ] ℝ :=
  (p * z.1 ^ (p - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (p * z.2 ^ (p - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem row_deriv (p : ℝ) (z : Plane) (hx : 0 < z.1) (hy : 0 < z.2) :
    HasStrictFDerivAt (fun w : Plane => w.1 ^ p + w.2 ^ p) (row p z) z :=
  (hasStrictFDerivAt_fst.rpow_const (Or.inl hx.ne')).add
    (hasStrictFDerivAt_snd.rpow_const (Or.inl hy.ne'))

private theorem row_pair_bijective (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (z : Plane) (hx : 0 < z.1) (hy : 0 < z.2) (hxy : z.1 ≠ z.2) :
    Function.Bijective ((row p z).prod (row q z)) := by
  let A := p * z.1 ^ (p - 1)
  let B := p * z.2 ^ (p - 1)
  let C := q * z.1 ^ (q - 1)
  let D := q * z.2 ^ (q - 1)
  have hd : A * D - B * C ≠ 0 := by
    have he (x : ℝ) (hx' : 0 < x) :
        x ^ (q - 1) = x ^ (p - 1) * x ^ (q - p) := by
      rw [← Real.rpow_add hx']; congr 1; ring
    have hn : z.2 ^ (q-p) ≠ z.1 ^ (q-p) := fun eq =>
      hxy ((Real.rpow_left_inj hy.le hx.le (sub_ne_zero.mpr hpq.symm)).mp eq).symm
    have ht : A * D - B * C =
        (p * q * z.1 ^ (p-1) * z.2 ^ (p-1)) * (z.2 ^ (q-p) - z.1 ^ (q-p)) := by
      dsimp [A,B,C,D]; rw [he z.1 hx, he z.2 hy]; ring
    rw [ht]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hn)
  have form (w : Plane) : ((row p z).prod (row q z)) w =
      (A*w.1+B*w.2,C*w.1+D*w.2) := by rfl
  constructor
  · intro u v h
    rw [form,form] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (A*D-B*C)*(u.1-v.1)=0 by linear_combination D*h1-B*h2)).resolve_left hd
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (A*D-B*C)*(u.2-v.2)=0 by linear_combination A*h2-C*h1)).resolve_left hd
  · intro w
    refine ⟨((D*w.1-B*w.2)/(A*D-B*C), (A*w.2-C*w.1)/(A*D-B*C)), ?_⟩
    rw [form]; apply Prod.ext <;> dsimp only <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd] <;> ring


private noncomputable abbrev U : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
private noncomputable abbrev inputs (d : ℕ) := Measure.pi (fun _ : Fin d => U)
private noncomputable def step (p : ℝ) (x : ℝ) : Plane := (x ^ p,x ^ (2*p-2))
private noncomputable def total (p : ℝ) (d : ℕ) (x : Fin d → ℝ) : Plane :=
  (∑ i, (x i) ^ p, ∑ i, (x i) ^ (2*p-2))

private theorem measurable_pair (p q : ℝ) : Measurable (pairFun p q) := by
  unfold pairFun; fun_prop
private theorem measurable_total (p : ℝ) (d : ℕ) : Measurable (total p d) := by
  unfold total; fun_prop
private theorem measurable_step (p : ℝ) : Measurable (step p) := by unfold step; fun_prop

private theorem pair_ac (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    (U.prod U).map (pairFun p q) ≪ volume := by
  let s : Set Plane := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ z.2}
  have hs : MeasurableSet s := by dsimp [s]; measurability
  have hreg := regular_map (measurable_pair p q) hs
    (D := fun z => (row p z).prod (row q z))
    (fun z hz => (row_deriv p z hz.1 hz.2.1).prodMk (row_deriv q z hz.1 hz.2.1))
    (fun z hz => row_pair_bijective p q hp hq hpq z hz.1 hz.2.1 hz.2.2)
  have hgood : ∀ᵐ z ∂U.prod U, z ∈ s := by
    apply (Measure.ae_prod_iff_ae_ae (μ := U) (ν := U) (p := fun z => z ∈ s) hs).2
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with x hx
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := 1)), U.ae_ne x] with y hy hyx
    exact ⟨hx.1,hy.1,hyx.symm⟩
  have hdom : U.prod U ≤ (volume : Measure Plane) := by
    rw [Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hdom' : U.prod U ≤ (volume : Measure Plane).restrict s := by
    calc
      U.prod U = (U.prod U).restrict s := (Measure.restrict_eq_self_of_ae_mem hgood).symm
      _ ≤ _ := Measure.restrict_mono (by rfl) hdom
  exact (hdom'.absolutelyContinuous.map (measurable_pair p q)).trans hreg

open OMA.S_mo_294247

private theorem two_ac (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    jointLaw p 2 ≪ volume := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have mp : MeasurePreserving e (inputs 2) (U.prod U) := measurePreserving_piFinTwo _
  have h : total p 2 = pairFun p (2*p-2) ∘ e := by
    funext x; simp [total, pairFun, e, Fin.sum_univ_two]
  change (inputs 2).map (total p 2) ≪ volume
  rw [h, ← Measure.map_map (measurable_pair _ _) mp.measurable, mp.map_eq]
  exact pair_ac _ _ (by linarith) (by linarith) (by intro eq; apply hp2; linarith)

private instance finite_joint (p : ℝ) (d : ℕ) : IsFiniteMeasure (jointLaw p d) := by
  change IsFiniteMeasure ((inputs d).map (total p d)); infer_instance

private theorem joint_succ (p : ℝ) (d : ℕ) :
    jointLaw p (d+1) = Measure.conv (U.map (step p)) (jointLaw p d) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have mp : MeasurePreserving e (inputs (d+1)) (U.prod (inputs d)) :=
    measurePreserving_piFinSuccAbove _ 0
  let A := fun z : Plane × Plane => z.1 + z.2
  have ma : Measurable A := by dsimp [A]; fun_prop
  have h : total p (d+1) = (A ∘ Prod.map (step p) (total p d)) ∘ e := by
    funext x; apply Prod.ext <;> simp [total, step, A, e, Fin.sum_univ_succ, Fin.tail]
  change (inputs (d+1)).map (total p (d+1)) =
    ((U.map (step p)).prod ((inputs d).map (total p d))).map A
  rw [h, ← Measure.map_map (ma.comp ((measurable_step p).prodMap (measurable_total p d))) mp.measurable,
    mp.map_eq, Measure.map_prod_map _ _ (measurable_step p) (measurable_total p d),
    Measure.map_map ma ((measurable_step p).prodMap (measurable_total p d))]

theorem joint_absolutelyContinuous (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2)
    (d : ℕ) (hd : 2 ≤ d) : jointLaw p d ≪ volume := by
  induction d, hd using Nat.le_induction with
  | base => exact two_ac p hp hp2
  | succ n _ ih => rw [joint_succ]; exact Measure.conv_absolutelyContinuous ih

theorem registered_density_exists (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ f : ℕ → ℝ → ℝ → ℝ, ∀ d : ℕ, 2 ≤ d → IsDensity p d (f d) := by
  refine ⟨fun d a b => ((jointLaw p d).rnDeriv volume (a,b)).toReal, fun d hd => ?_⟩
  refine ⟨fun _ _ => ENNReal.toReal_nonneg, (Measure.measurable_rnDeriv _ _).ennreal_toReal, ?_⟩
  calc
    jointLaw p d = volume.withDensity ((jointLaw p d).rnDeriv volume) :=
      (Measure.withDensity_rnDeriv_eq _ _ (joint_absolutelyContinuous p hp hp2 d hd)).symm
    _ = _ := by
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_ne_top (jointLaw p d) volume] with z hz
      exact (ENNReal.ofReal_toReal hz).symm

end DensityExistence
end

section
open MeasureTheory Set Filter
open OMA.S_mo_294247
namespace DensityTransform

theorem cubeFourth_characteristic (d : ℕ) (s t : ℝ) :
    (∫ z : ℝ × ℝ, Complex.exp (Complex.I * ((s*z.1+t*z.2 : ℝ) : ℂ)) ∂jointLaw 3 d) =
    cubeFourthTransform s t ^ d := by
  let U : Measure ℝ := volume.restrict (Ioo 0 1)
  let g := fun x : ℝ => Complex.exp (Complex.I * ((s : ℂ)*(x:ℂ)^3 + (t:ℂ)*(x:ℂ)^4))
  have hg : ∫ x, g x ∂U = cubeFourthTransform s t := by
    unfold cubeFourthTransform; rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  rw [← hg]
  have hh := integral_fintype_prod_eq_pow (ι := Fin d) (μ := U) g
  rw [Fintype.card_fin] at hh
  rw [← hh, jointLaw, integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  change Complex.exp (Complex.I * (((s*(∑ i, (x i) ^ (3:ℝ)) +
    t*(∑ i, (x i) ^ (2*(3:ℝ)-2))) : ℝ) : ℂ)) = ∏ i, g (x i)
  norm_num only at *
  simp only [g, ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sum]
  congr 2
  norm_cast
  simp [Finset.mul_sum, Finset.sum_add_distrib]

end DensityTransform
end

section

open MeasureTheory Set
open scoped Interval
namespace DensityOscillation

noncomputable def wave (phase : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.exp (((phase x : ℝ) : ℂ) * Complex.I)

private theorem norm_wave (phase : ℝ → ℝ) (x : ℝ) : ‖wave phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem integral_abs_deriv {a b : ℝ} {r dr : ℝ → ℝ}
    (h : ∀ x ∈ [[a,b]], HasDerivAt r (dr x) x)
    (hi : IntervalIntegrable dr volume a b)
    (hs : (∀ x ∈ [[a,b]], 0 ≤ dr x) ∨ (∀ x ∈ [[a,b]], dr x ≤ 0)) :
    (∫ x in a..b, |dr x|) ≤ |r b-r a| := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt h hi
  rcases hs with hs | hs
  · rw [intervalIntegral.integral_congr (g := dr) (fun x hx => abs_of_nonneg (hs x hx)), he]
    exact le_abs_self _
  · rw [intervalIntegral.integral_congr (g := fun x => -dr x) (fun x hx => abs_of_nonpos (hs x hx)),
      intervalIntegral.integral_neg, he]
    exact neg_le_abs _

theorem first_derivative_bound {a b K : ℝ} (hab : a ≤ b) {phase slope curvature : ℝ → ℝ}
    (hphase : ∀ x ∈ [[a,b]], HasDerivAt phase (slope x) x)
    (hslope : ∀ x ∈ [[a,b]], HasDerivAt slope (curvature x) x)
    (hcurv : ContinuousOn curvature [[a,b]])
    (hn : ∀ x ∈ [[a,b]], slope x ≠ 0)
    (hsign : (∀ x ∈ [[a,b]], 0 ≤ curvature x) ∨ (∀ x ∈ [[a,b]], curvature x ≤ 0))
    (hK : ∀ x ∈ [[a,b]], |(slope x)⁻¹| ≤ K) :
    ‖∫ x in a..b, wave phase x‖ ≤ 4*K := by
  let r := fun x => (slope x)⁻¹
  let dr := fun x => -(curvature x) / (slope x)^2
  let v := wave phase
  let dv := fun x => v x * ((slope x : ℂ) * Complex.I)
  have hsc : ContinuousOn slope [[a,b]] := fun x hx => (hslope x hx).continuousAt.continuousWithinAt
  have hpc : ContinuousOn phase [[a,b]] := fun x hx => (hphase x hx).continuousAt.continuousWithinAt
  have hrc : ContinuousOn dr [[a,b]] := hcurv.neg.div (hsc.pow 2) (fun x hx => pow_ne_zero _ (hn x hx))
  have hvc : ContinuousOn v [[a,b]] := by
    exact Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hpc).mul continuousOn_const)
  have hdc : ContinuousOn dv [[a,b]] :=
    hvc.mul ((Complex.continuous_ofReal.comp_continuousOn hsc).mul continuousOn_const)
  have hr (x) (hx : x ∈ [[a,b]]) : HasDerivAt r (dr x) x := (hslope x hx).inv (hn x hx)
  have hv (x) (hx : x ∈ [[a,b]]) : HasDerivAt v (dv x) x :=
    ((hphase x hx).ofReal_comp.mul_const Complex.I).cexp
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => (hr x hx).ofReal_comp) hv
    ((Complex.continuous_ofReal.comp_continuousOn hrc).intervalIntegrable)
    hdc.intervalIntegrable
  have he : (∫ x in a..b, (r x : ℂ) * dv x) = Complex.I * (∫ x in a..b, v x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only [r, dv]
    rw [Complex.ofReal_inv]
    have hnx : (slope x : ℂ) ≠ 0 := by exact_mod_cast hn x hx
    field_simp [hnx]
  rw [he] at hi
  have hint : ‖∫ x in a..b, (dr x : ℂ)*v x‖ ≤ |r b-r a| := by
    apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
    simp only [norm_mul, v, norm_wave, Complex.norm_real, Real.norm_eq_abs, mul_one]
    apply integral_abs_deriv hr hrc.intervalIntegrable
    rcases hsign with hs | hs
    · right; intro x hx; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hs x hx)) (sq_nonneg _)
    · left; intro x hx; exact div_nonneg (neg_nonneg.mpr (hs x hx)) (sq_nonneg _)
  have ha := hK a left_mem_uIcc
  have hb := hK b right_mem_uIcc
  have hn1 : ‖(r b : ℂ)*v b‖ ≤ K := by simpa [v,norm_wave,r] using hb
  have hn2 : ‖(r a : ℂ)*v a‖ ≤ K := by simpa [v,norm_wave,r] using ha
  have hn3 : |r b-r a| ≤ K+K := (abs_sub _ _).trans (add_le_add hb ha)
  have hbound := norm_sub_le ((r b : ℂ)*v b-(r a : ℂ)*v a) (∫ x in a..b, (dr x : ℂ)*v x)
  rw [← hi, norm_mul, Complex.norm_I, one_mul] at hbound
  have hboundary := norm_sub_le ((r b : ℂ)*v b) ((r a : ℂ)*v a)
  change ‖∫ x in a..b, v x‖ ≤ 4*K
  linarith

private def clip (a b x : ℝ) := max a (min b x)
private theorem clip_left (a b x : ℝ) : a ≤ clip a b x := le_max_left _ _
private theorem clip_right {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clip a b x ≤ b :=
  max_le hab (min_le_left _ _)
private theorem before_clip {a b c x : ℝ} (h : a < clip a b c) (hx : x ≤ clip a b c) : x ≤ c := by
  unfold clip at *; grind
private theorem after_clip {a b c x : ℝ} (h : clip a b c < b) (hx : clip a b c ≤ x) : c ≤ x := by
  unfold clip at *; grind

private noncomputable def ph (s t x : ℝ) := s*x^3+t*x^4
private noncomputable def sl (s t x : ℝ) := x^2*(3*s+4*t*x)
private noncomputable def cv (s t x : ℝ) := 6*x*(s+2*t*x)
private theorem ph_deriv (s t x : ℝ) : HasDerivAt (ph s t) (sl s t x) x := by
  unfold ph sl
  convert! (((hasDerivAt_id x).pow 3).const_mul s).add (((hasDerivAt_id x).pow 4).const_mul t) using 1; simp; ring
private theorem sl_deriv (s t x : ℝ) : HasDerivAt (sl s t) (cv s t x) x := by
  unfold sl cv
  convert! ((hasDerivAt_id x).pow 2).mul ((((hasDerivAt_id x).const_mul (4*t)).const_add (3*s))) using 1; simp; ring

private noncomputable def integralWave (s t a b : ℝ) := ∫ x in a..b, wave (ph s t) x
private theorem split_norm (s t a b c : ℝ) :
    ‖integralWave s t a c‖ ≤ ‖integralWave s t a b‖ + ‖integralWave s t b c‖ := by
  have h : Continuous (wave (ph s t)) := by unfold wave ph; fun_prop
  unfold integralWave
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable a b) (h.intervalIntegrable b c)]
  exact norm_add_le _ _
private theorem trivial_bound (s t : ℝ) {a b : ℝ} (h : a ≤ b) :
    ‖integralWave s t a b‖ ≤ b-a := by
  simpa [integralWave,abs_of_nonneg (sub_nonneg.mpr h)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := wave (ph s t)) (C := 1) (fun x _ => (norm_wave _ _).le))

private theorem segment_bound (s t : ℝ) {a b K : ℝ} (hab : a ≤ b)
    (hn : ∀ x ∈ Icc a b, sl s t x ≠ 0)
    (hK : ∀ x ∈ Icc a b, |(sl s t x)⁻¹| ≤ K)
    (hs : (∀ x ∈ Icc a b, 0 ≤ cv s t x) ∨ (∀ x ∈ Icc a b, cv s t x ≤ 0)) :
    ‖integralWave s t a b‖ ≤ 4*K := by
  rw [← uIcc_of_le hab] at hn hK hs
  exact first_derivative_bound hab (fun x _ => ph_deriv s t x) (fun x _ => sl_deriv s t x)
    (by unfold cv; fun_prop) hn hs hK

private theorem smooth_segment (s t : ℝ) {a b K : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hK0 : 0 ≤ K)
    (hbound : ∀ x ∈ Icc a b, sl s t x ≠ 0 ∧ |(sl s t x)⁻¹| ≤ K) :
    ‖integralWave s t a b‖ ≤ 8*K := by
  have bound {l u : ℝ} (hl : a ≤ l) (hu : u ≤ b) (hlu : l ≤ u)
      (hs : l < u → (∀ x ∈ Icc l u, 0 ≤ cv s t x) ∨ (∀ x ∈ Icc l u, cv s t x ≤ 0)) :
      ‖integralWave s t l u‖ ≤ 4*K := by
    rcases hlu.eq_or_lt with rfl | h
    · simp [integralWave]; positivity
    · have hsub : Icc l u ⊆ Icc a b := Icc_subset_Icc hl hu
      exact segment_bound _ _ h.le (fun x hx => (hbound x (hsub hx)).1)
        (fun x hx => (hbound x (hsub hx)).2) (hs h)
  by_cases ht : t = 0
  · subst t
    have h := bound le_rfl le_rfl hab (fun _ => by
      rcases le_total 0 s with h | h
      · left; intro x hx; simp only [cv,mul_zero,zero_mul,add_zero]; positivity [ha.trans hx.1]
      · right; intro x hx; simp only [cv,mul_zero,zero_mul,add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity [ha.trans hx.1]) h)
    linarith
  let c := -s/(2*t)
  let m := clip a b c
  have hm1 : a ≤ m := clip_left _ _ _
  have hm2 : m ≤ b := clip_right hab _
  have hc : (2*t)*c = -s := by dsimp [c]; field_simp
  have ff (x : ℝ) : cv s t x = (6*x)*(2*t)*(x-c) := by unfold cv; linear_combination (6*x)*hc
  have hleft := bound le_rfl hm2 hm1 (fun ham => by
    rcases le_total 0 t with h | h
    · right; intro x hx; rw [ff]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity [ha.trans hx.1]) (sub_nonpos.mpr (before_clip ham hx.2))
    · left; intro x hx; rw [ff]; exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity [ha.trans hx.1]) (by linarith)) (sub_nonpos.mpr (before_clip ham hx.2)))
  have hright := bound hm1 le_rfl hm2 (fun hmb => by
    rcases le_total 0 t with h | h
    · left; intro x hx; rw [ff]; exact mul_nonneg (by positivity [(ha.trans hm1).trans hx.1]) (sub_nonneg.mpr (after_clip hmb hx.1))
    · right; intro x hx; rw [ff]; exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity [(ha.trans hm1).trans hx.1]) (by linarith)) (sub_nonneg.mpr (after_clip hmb hx.1)))
  linarith [split_norm s t a m b]

private theorem estimate (s t R h : ℝ) (hR : R = max |s| |t|) (hp : 0 < h)
    (hle : h ≤ 1) (hscale : R*h^4 = 1) : ‖integralWave s t 0 1‖ ≤ 19*h := by
  have hR0 : 0 ≤ R := hR ▸ (abs_nonneg s).trans (le_max_left _ _)
  have good {a b : ℝ} (ha : h ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (hg : a < b → ∀ x ∈ Icc a b, R*h ≤ |3*s+4*t*x|) :
      ‖integralWave s t a b‖ ≤ 8*h := by
    rcases hab.eq_or_lt with rfl | hab
    · simp [integralWave]; positivity
    apply smooth_segment _ _ (hp.le.trans ha) hab.le hp.le
    intro x hx
    have hx1 := ha.trans hx.1
    have h1 : 1 ≤ |sl s t x| *h := calc
      1 = h^2*(R*h)*h := by linear_combination -hscale
      _ ≤ x^2*|3*s+4*t*x| *h := by gcongr; exact hg hab x hx
      _ = _ := by simp [sl,abs_mul,sq_abs]
    have hn : sl s t x ≠ 0 := by intro hh; norm_num [hh] at h1
    exact ⟨hn, by rw [abs_inv, inv_le_iff_one_le_mul₀ (abs_pos.mpr hn)]; linarith⟩
  have small := trivial_bound s t hp.le
  have full := split_norm s t 0 h 1
  by_cases hbig : 2*|t| ≤ |s|
  · have hs : R=|s| := by rw [hR,max_eq_left]; linarith [abs_nonneg t]
    have H := good le_rfl hle le_rfl (fun _ x hx => by
      have hx0 := hp.le.trans hx.1
      have hterm : |4*t*x| ≤ 4*|t| := by
        rw [abs_mul,abs_mul,abs_of_nonneg hx0]; norm_num; nlinarith [mul_le_mul_of_nonneg_left hx.2 (abs_nonneg t)]
      have htri := abs_sub (3*s+4*t*x) (4*t*x)
      rw [add_sub_cancel_right,abs_mul] at htri
      norm_num [abs_of_nonneg hx0] at htri
      rw [hs]; nlinarith [mul_le_mul_of_nonneg_left hx.2 (abs_nonneg t), mul_le_mul_of_nonneg_left hle (abs_nonneg s)])
    linarith
  have ht : t ≠ 0 := by intro he; simp [he] at hbig
  have htR : R ≤ 2*|t| := by rw [hR]; exact max_le (by linarith) (by linarith [abs_nonneg t])
  let r := -(3*s)/(4*t)
  let u := clip h 1 (r-h)
  let v := clip h 1 (r+h)
  have hu := clip_left h 1 (r-h)
  have hv := clip_right hle (r+h)
  have huv : u ≤ v := by dsimp [u,v,clip]; gcongr; linarith
  have hw : v-u ≤ 2*h := by
    dsimp [v,u,clip]; simp only [max_def,min_def]; split_ifs <;> linarith
  have hform (x : ℝ) : 3*s+4*t*x = (4*t)*(x-r) := by dsimp [r]; field_simp; ring
  have hfactor {x : ℝ} (hx : h ≤ |x-r|) : R*h ≤ |3*s+4*t*x| := by
    rw [hform, abs_mul, abs_mul]; norm_num
    exact mul_le_mul (by linarith [abs_nonneg t]) hx hp.le (by positivity)
  have hl := good (a := h) (b := u) le_rfl hu (clip_right hle _) (fun hlu x hx => by
    apply hfactor; have hx' := before_clip hlu hx.2
    change x ≤ r-h at hx'; exact (by linarith [neg_le_abs (x-r)]))
  have hr := good (a := v) (b := 1) (clip_left _ _ _) hv le_rfl (fun hvr x hx => by
    apply hfactor; have hx' := after_clip hvr hx.1
    change r+h ≤ x at hx'; exact (by linarith [le_abs_self (x-r)]))
  have hm := trivial_bound s t huv
  linarith [split_norm s t h u 1,split_norm s t u v 1]

open OMA.S_mo_294247
private theorem exact_integral (s t : ℝ) : cubeFourthTransform s t = integralWave s t 0 1 := by
  unfold cubeFourthTransform integralWave
  apply intervalIntegral.integral_congr
  intro x _
  simp [wave,ph,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,mul_comm Complex.I]

theorem transform_continuous : Continuous (fun z : ℝ × ℝ => cubeFourthTransform z.1 z.2) := by
  unfold cubeFourthTransform
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry; fun_prop

theorem transform_integrable_twelfth :
    Integrable (fun z : ℝ × ℝ => cubeFourthTransform z.1 z.2 ^ 12) := by
  let C : ℝ := 8*19^12
  have hi : Integrable (fun z : ℝ × ℝ => (1+‖z‖)^(-(3:ℝ))) := by
    apply integrable_one_add_norm; norm_num [Module.finrank_prod]
  apply (hi.const_mul C).mono' (transform_continuous.pow 12).aestronglyMeasurable
  filter_upwards with z
  change ‖cubeFourthTransform z.1 z.2 ^ 12‖ ≤ C * (1+‖z‖)^(-(3:ℝ))
  rw [norm_pow, exact_integral,Real.rpow_neg (by positivity)]
  simp only [Real.rpow_ofNat]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  let R := ‖z‖
  have hr : R = max |z.1| |z.2| := rfl
  have hr0 : 0 ≤ R := norm_nonneg _
  change ‖integralWave z.1 z.2 0 1‖^12 * (1+R)^3 ≤ C
  by_cases hb : 1 ≤ R
  · have hrp := lt_of_lt_of_le zero_lt_one hb
    let h := R ^ (-(1/4):ℝ)
    have hpos : 0 < h := Real.rpow_pos_of_pos hrp _
    have hsmall : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
    have hscale : R*h^4=1 := by
      dsimp [h]; rw [← Real.rpow_mul_natCast hr0]; norm_num [Real.rpow_neg hr0,hrp.ne']
    have h12 : h^12*R^3=1 := by linear_combination (norm := ring_nf) (R^2*h^8+R*h^4+1)*hscale
    have hbound := estimate z.1 z.2 R h hr hpos hsmall hscale
    calc
      _ ≤ (19*h)^12 * (2*R)^3 := by gcongr; linarith
      _ = C := by dsimp [C]; linear_combination (norm := ring_nf) 8*19^12*h12
  · have hbound : ‖integralWave z.1 z.2 0 1‖ ≤ 1 := by simpa using trivial_bound z.1 z.2 (a := 0) (b := 1) zero_le_one
    calc
      _ ≤ (1:ℝ)^12*(2:ℝ)^3 := by gcongr; linarith
      _ ≤ C := by norm_num [C]

end DensityOscillation
end

section
open MeasureTheory FourierTransform Real
open scoped SchwartzMap RealInnerProductSpace ContDiff
namespace DensityInversion

private theorem pair_fourier {f g : ℂ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, (𝓕 f x) * g x) = ∫ x, f x * (𝓕 g x) := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip (.mul ℂ ℂ) (L := innerₗ ℂ)
    continuous_fourierChar continuous_inner hf hg

private theorem pair_inverse {f g : ℂ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, (𝓕⁻ f x) * g x) = ∫ x, f x * (𝓕⁻ g x) := by
  have hflip : (-innerₗ ℂ).flip = -innerₗ ℂ := by
    ext a b; change -inner ℝ b a = -inner ℝ a b; rw [real_inner_comm]
  simpa [FourierTransformInv.fourierInv, hflip] using!
    VectorFourier.integral_bilin_fourierIntegral_eq_flip (.mul ℂ ℂ) (L := -innerₗ ℂ)
    continuous_fourierChar (show Continuous (fun p : ℂ × ℂ => -inner ℝ p.1 p.2) from continuous_inner.neg) hf hg

private theorem continuous_fourier {f : ℂ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf

theorem inversion_ae {f : ℂ → ℂ} (hf : Integrable f) (hF : Integrable (𝓕⁻ f)) :
    (𝓕 (𝓕⁻ f)) =ᵐ[volume] f := by
  apply ae_eq_of_integral_contDiff_smul_eq (continuous_fourier hF).locallyIntegrable hf.locallyIntegrable
  intro g hgd hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hg₁.toSchwartzMap hg₂
  have ID (x : ℂ) : (𝓕⁻ (𝓕 (G : ℂ → ℂ))) x = G x := by
    simpa only [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe] using
      congrArg (fun H : 𝓢(ℂ,ℂ) => H x) (fourierInv_fourier_eq G)
  calc
    _ = ∫ x, (𝓕 (𝓕⁻ f) x) * G x := by
      congr 1; funext x; change g x • _ = _ * ((g x : ℝ) : ℂ); simp [Complex.real_smul,mul_comm]
    _ = ∫ x, (𝓕⁻ f x) * (𝓕 (G : ℂ → ℂ) x) := pair_fourier hF G.integrable
    _ = ∫ x, f x * ((𝓕⁻ (𝓕 (G : ℂ → ℂ))) x) := pair_inverse hf (𝓕 G).integrable
    _ = _ := by
      simp_rw [ID]
      congr 1; funext x; change _ * ((g x : ℝ) : ℂ) = g x • _; simp [Complex.real_smul,mul_comm]

end DensityInversion
end

section

open MeasureTheory FourierTransform Real
open scoped RealInnerProductSpace ENNReal
open OMA.S_mo_294247
namespace DensityWarmup

private noncomputable abbrev law := jointLaw 3 12
private instance finite_law : IsFiniteMeasure law := by
  unfold law jointLaw; infer_instance
private noncomputable abbrev e := Complex.measurableEquivRealProd
private noncomputable abbrev C : ℝ := 2*Real.pi
private noncomputable def dens (z : ℝ × ℝ) : ℝ := (law.rnDeriv volume z).toReal
private noncomputable def f (z : ℂ) : ℂ := dens (e z)
private noncomputable def phi (u : ℝ × ℝ) : ℂ := cubeFourthTransform u.1 u.2 ^ 12
private noncomputable def ker (z : ℂ) (u : ℝ × ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((u.1*z.re+u.2*z.im : ℝ) : ℂ)) * phi u

private theorem dot (w z : ℂ) : inner ℝ w z = w.re*z.re+w.im*z.im := by
  change (z * (starRingEnd ℂ) w).re = _
  simp [Complex.mul_re]; ring

private theorem hac : law ≪ volume :=
  DensityExistence.joint_absolutelyContinuous 3 (by norm_num) (by norm_num) 12 (by norm_num)
private theorem hi : Integrable f := by
  have h : Integrable dens := by
    change Integrable (fun x : ℝ × ℝ => (law.rnDeriv volume x).toReal)
    simpa only [integrableOn_univ] using (Measure.integrableOn_toReal_rnDeriv (ν := (volume : Measure (ℝ × ℝ))) (measure_ne_top law (Set.univ)))
  exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb e.measurableEmbedding).2 h.ofReal

private theorem fourier_char (z : ℂ) : (𝓕⁻ f) z = phi (C • e z) := by
  let g := fun u : ℝ × ℝ => Complex.exp (Complex.I * (((C*z.re)*u.1+(C*z.im)*u.2 : ℝ) : ℂ))
  have hid : (∫ u, g u ∂law) = phi (C • e z) := DensityTransform.cubeFourth_characteristic 12 _ _
  rw [← hid, ← Measure.withDensity_rnDeriv_eq law volume hac,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _) g]
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp' (f := e), Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with w
  simp only [Complex.real_smul, smul_eq_mul, f, dens, g, dot,
    Complex.measurableEquivRealProd_apply, Complex.ofReal_add, Complex.ofReal_mul]
  rw [mul_comm (Complex.exp _)]; congr 2; push_cast; ring

private theorem hi_char : Integrable (𝓕⁻ f) := by
  have H : Integrable phi := DensityOscillation.transform_integrable_twelfth
  have hc : C ≠ 0 := by dsimp [C]; positivity
  have H' := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    (g := fun u : ℝ × ℝ => phi (C • u)) e.measurableEmbedding).2 (H.comp_smul hc)
  exact H'.congr (ae_of_all _ fun z => (fourier_char z).symm)

private theorem inversion_value (z : ℂ) :
    ((𝓕 (𝓕⁻ f)) z).re = cubeFourthDensity z.re z.im := by
  have hiw : (𝓕 (𝓕⁻ f)) z = ∫ w : ℂ, ker z (C • e w) := by
    rw [Real.fourier_eq']; apply integral_congr_ae; filter_upwards with w
    rw [fourier_char]; simp only [smul_eq_mul,ker]
    congr 2
    change ((-2*Real.pi*inner ℝ w z : ℝ) : ℂ)*Complex.I =
      -Complex.I * (((C*w.re)*z.re+(C*w.im)*z.im : ℝ) : ℂ)
    rw [dot]; dsimp [C]; push_cast; ring
  rw [hiw]
  have he : (∫ w : ℂ, ker z (C • e w)) = ∫ u : ℝ × ℝ, ker z (C • u) :=
    Complex.volume_preserving_equiv_real_prod.integral_comp' (f := e) (fun u : ℝ × ℝ => ker z (C • u))
  rw [he, Measure.integral_comp_smul_of_nonneg volume (ker z) C (hR := by dsimp [C]; positivity)]
  have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  rw [hd, Complex.smul_re]
  change (C^2)⁻¹ * (∫ u : ℝ × ℝ, ker z u).re = (∫ u : ℝ × ℝ, ker z u).re / C^2
  ring

theorem registered_cube_fourth : IsDensity 3 12 cubeFourthDensity := by
  let k := fun u : ℝ × ℝ => cubeFourthDensity u.1 u.2
  have hk (u : ℝ × ℝ) : k u = ((𝓕 (𝓕⁻ f)) (e.symm u)).re := by
    simpa [k,e] using (inversion_value (e.symm u)).symm
  have hc : Continuous (𝓕 (𝓕⁻ f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hi_char
  have Hcont : Continuous k := by
    rw [funext hk]; exact Complex.continuous_re.comp (hc.comp Complex.equivRealProdCLM.symm.continuous)
  have ae : k =ᵐ[volume] dens := by
    have H := (Complex.volume_preserving_equiv_real_prod.symm).quasiMeasurePreserving.ae
      (DensityInversion.inversion_ae hi hi_char)
    filter_upwards [H] with u hu
    rw [hk,hu]
    simp [f,e]
  have hnn : 0 ≤ k := by
    have hau : (fun z : ℝ × ℝ => max (k z) 0) =ᵐ[volume] k := by
      filter_upwards [ae] with u hu
      simp [hu, dens]
    have H := Measure.eq_of_ae_eq hau (Hcont.max continuous_const) Hcont
    intro u; exact (max_eq_left_iff.mp (congrFun H u))
  refine ⟨fun a b => hnn (a,b), Hcont.measurable, ?_⟩
  calc
    law = volume.withDensity (law.rnDeriv volume) := (Measure.withDensity_rnDeriv_eq _ _ hac).symm
    _ = _ := by
      apply withDensity_congr_ae
      filter_upwards [ae, Measure.rnDeriv_ne_top law volume] with u hu hz
      change law.rnDeriv volume u = ENNReal.ofReal (k u)
      rw [hu]; exact (ENNReal.ofReal_toReal hz).symm

end DensityWarmup
end

section
open Set MeasureTheory Filter
open scoped ENNReal
open OMA.S_mo_294247
namespace DensityScaling

noncomputable def totals (p : ℝ) (d : ℕ) (x : Fin d → ℝ) : ℝ × ℝ :=
  (∑ i, x i ^ p, ∑ i, x i ^ (2*p-2))
def orthant (d : ℕ) : Set (Fin d → ℝ) := univ.pi (fun _ => Ioi 0)
private def cube (d : ℕ) : Set (Fin d → ℝ) := univ.pi (fun _ => Ioo 0 1)
noncomputable def base (d : ℕ) : Measure (Fin d → ℝ) := volume.restrict (orthant d)
noncomputable def cone (p : ℝ) (d : ℕ) := (base d).map (totals p d)
def strip : Set (ℝ × ℝ) := {z | z.1 < 1}
private theorem ms : MeasurableSet strip := measurableSet_lt measurable_fst measurable_const
private theorem mo (d : ℕ) : MeasurableSet (orthant d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
private theorem mt (p : ℝ) (d : ℕ) : Measurable (totals p d) := by unfold totals; fun_prop

theorem strip_law (p : ℝ) (hp : 0 < p) (d : ℕ) :
    (jointLaw p d).restrict strip = (cone p d).restrict strip := by
  have input : Measure.pi (fun _ : Fin d => volume.restrict (Ioo (0:ℝ) 1)) =
      (volume : Measure (Fin d → ℝ)).restrict (cube d) :=
    (Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _).symm
  change ((_ : Measure (Fin d → ℝ)).map (totals p d)).restrict strip =
    ((base d).map (totals p d)).restrict strip
  rw [input, Measure.restrict_map (mt _ _) ms, Measure.restrict_map (mt _ _) ms]
  unfold base
  rw [Measure.restrict_restrict ((mt _ _) ms), Measure.restrict_restrict ((mt _ _) ms)]
  congr 2
  ext x
  change (_ ∧ ∀ i ∈ (univ : Set (Fin d)), x i ∈ Ioo (0:ℝ) 1) ↔
    (_ ∧ ∀ i ∈ (univ : Set (Fin d)), x i ∈ Ioi (0:ℝ))
  constructor
  · rintro ⟨ha,hx⟩; exact ⟨ha,fun i hi => (hx i hi).1⟩
  · rintro ⟨ha,hx⟩; refine ⟨ha,fun i _ => ⟨hx i (mem_univ i),?_⟩⟩
    change ∑ j, x j ^ p < 1 at ha
    apply (Real.rpow_lt_one_iff' (le_of_lt (hx i (mem_univ i))) hp).mp
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => x j ^ p)
      (fun j _ => Real.rpow_nonneg (le_of_lt (hx j (mem_univ j))) _) (Finset.mem_univ i)) ha

noncomputable def dilate (p r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (r ^ p * z.1, r ^ (2*p-2)*z.2)
private theorem base_scale (d : ℕ) (r : ℝ) (hr : 0 < r) :
    (base d).map (fun x => r • x) = ENNReal.ofReal ((r^d)⁻¹) • base d := by
  have hm : Measurable (fun x : Fin d → ℝ => r • x) := by fun_prop
  have pre : (fun x : Fin d → ℝ => r • x) ⁻¹' orthant d = orthant d := by
    ext x; simp [orthant, hr, mul_pos_iff_of_pos_left]
  unfold base
  rw [← pre, ← Measure.restrict_map hm (mo d), Measure.map_addHaar_smul _ hr.ne']
  simp [pre, Measure.restrict_smul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
theorem cone_scale (p : ℝ) (d : ℕ) (r : ℝ) (hr : 0 < r) :
    (cone p d).map (dilate p r) = ENNReal.ofReal ((r^d)⁻¹) • cone p d := by
  have hd : Measurable (dilate p r) := by unfold dilate; fun_prop
  have hm : Measurable (fun x : Fin d → ℝ => r • x) := by fun_prop
  have ha : (dilate p r ∘ totals p d) =ᵐ[base d] (totals p d ∘ (fun x => r • x)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin d → ℝ))) (mo d)] with x hx
    apply Prod.ext <;> dsimp [dilate,totals] <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;>
      intro i _ <;> exact (Real.mul_rpow hr.le (le_of_lt (hx i (mem_univ i)))).symm
  unfold cone
  rw [Measure.map_map hd (mt _ _), Measure.map_congr ha, ← Measure.map_map (mt _ _) hm,
    base_scale d r hr, Measure.map_smul]

private theorem weight_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (F : A → B) (hf : Measurable F) (w : B → ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity (w ∘ F)).map F = (μ.map F).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hw hf]
  rfl

private noncomputable def diagonal (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (a*z.1,b*z.2)
private theorem diag_cont (a b : ℝ) : Continuous (diagonal a b) := by unfold diagonal; fun_prop
private theorem diag_volume (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (volume : Measure (ℝ × ℝ)).map (diagonal a b) =
      ENNReal.ofReal ((a*b)⁻¹) • volume := by
  change (volume.prod volume).map (Prod.map (fun x : ℝ => a • x) (fun x : ℝ => b • x)) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul _ ha.ne', Measure.map_addHaar_smul _ hb.ne',
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  simp [Module.finrank_self,abs_of_pos (inv_pos.mpr ha),abs_of_pos (inv_pos.mpr hb),
    mul_comm]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]; rfl

/-- The exact homogeneity law for a continuous density of the unweighted power sums. -/
theorem cone_density_scaling (p : ℝ) (d : ℕ) (v : ℝ × ℝ → ℝ) (hc : Continuous v)
    (hn : ∀ z, 0 ≤ v z) (hd : cone p d = volume.withDensity (fun z => ENNReal.ofReal (v z)))
    (r : ℝ) (hr : 0 < r) (z : ℝ × ℝ) :
    (r ^ p * r ^ (2*p-2)) * v (dilate p r z) = r^d * v z := by
  let a := r^p
  let b := r^(2*p-2)
  have ha : 0 < a := Real.rpow_pos_of_pos hr _
  have hb : 0 < b := Real.rpow_pos_of_pos hr _
  let w := fun y => ENNReal.ofReal (v y)
  let u := fun y => w (diagonal a⁻¹ b⁻¹ y)
  have cw : Continuous w := ENNReal.continuous_ofReal.comp hc
  have cu : Continuous u := cw.comp (diag_cont _ _)
  have he (y) : diagonal a⁻¹ b⁻¹ (diagonal a b y) = y := by
    apply Prod.ext <;> simp [diagonal,ha.ne',hb.ne']
  have he' : u ∘ diagonal a b = w := by funext y; change w (diagonal _ _ (diagonal _ _ y)) = _; rw [he]
  have hl := weight_map (volume : Measure (ℝ × ℝ)) (diagonal a b) (diag_cont _ _).measurable u cu.measurable
  rw [he', ← hd, diag_volume a b ha hb, withDensity_smul_measure] at hl
  change (cone p d).map (dilate p r) = _ at hl
  rw [cone_scale p d r hr, hd] at hl
  rw [← withDensity_smul _ cw.measurable, ← withDensity_smul _ cu.measurable] at hl
  have hcw : Continuous ((ENNReal.ofReal ((r^d)⁻¹)) • w) := (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp cw
  have hcu : Continuous ((ENNReal.ofReal ((a*b)⁻¹)) • u) := (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp cu
  have all := Measure.eq_of_ae_eq
    ((withDensity_eq_iff_of_sigmaFinite hcw.measurable.aemeasurable hcu.measurable.aemeasurable).mp hl) hcw hcu
  have atz := congrFun all (diagonal a b z)
  change ENNReal.ofReal ((r^d)⁻¹) * ENNReal.ofReal (v (diagonal a b z)) =
    ENNReal.ofReal ((a*b)⁻¹) * ENNReal.ofReal (v (diagonal a⁻¹ b⁻¹ (diagonal a b z))) at atz
  rw [he, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at atz
  have eq := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by positivity) (hn _)) (mul_nonneg (by positivity) (hn _))).mp atz
  change (a*b)*v (diagonal a b z) = r^d*v z
  field_simp [ha.ne',hb.ne',hr.ne'] at eq ⊢
  linear_combination eq

end DensityScaling
end

section
open Set MeasureTheory Filter Real
open scoped ENNReal
open OMA.S_mo_294247 DensityScaling
namespace DensityTilt
noncomputable def mass (p : ℝ) (d : ℕ) := Gamma (1/p+1)^d
noncomputable def gammaPair (p : ℝ) (d : ℕ) : Measure (ℝ × ℝ) :=
  (cone p d).withDensity fun z => ENNReal.ofReal (exp (-z.1) / mass p d)
private theorem mass_pos (p : ℝ) (hp : 0 < p) (d : ℕ) : 0 < mass p d := by
  unfold mass; exact pow_pos (Gamma_pos_of_pos (by positivity)) _

theorem undo_tilt (p : ℝ) (hp : 0 < p) (d : ℕ) (h : ℝ × ℝ → ℝ) (hc : Continuous h)
    (hn : ∀ z, 0 ≤ h z) (hl : gammaPair p d = volume.withDensity (fun z => ENNReal.ofReal (h z))) :
    cone p d = volume.withDensity (fun z => ENNReal.ofReal (mass p d * exp z.1 * h z)) := by
  let w := fun (z : ℝ × ℝ) => ENNReal.ofReal (exp (-z.1)/mass p d)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hm := mass_pos p hp d
  have hn0 (z) : w z ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos (exp_pos _) hm)).ne'
  have hh := withDensity_inv_same (μ := cone p d) hw (ae_of_all _ hn0)
    (ae_of_all _ (fun _ => ENNReal.ofReal_ne_top))
  change (gammaPair p d).withDensity (fun z => (w z)⁻¹) = cone p d at hh
  rw [hl] at hh
  change ((volume.withDensity (ENNReal.ofReal ∘ h)).withDensity w⁻¹) = _ at hh
  rw [← withDensity_mul volume (ENNReal.continuous_ofReal.comp hc).measurable hw.inv] at hh
  rw [← hh]
  apply withDensity_congr_ae; filter_upwards with z
  change ENNReal.ofReal (h z) * (ENNReal.ofReal (exp (-z.1)/mass p d))⁻¹ = _
  rw [← ENNReal.ofReal_inv_of_pos (div_pos (exp_pos _) hm), ← ENNReal.ofReal_mul (hn z)]
  congr 1; rw [exp_neg]; field_simp

theorem tilted_section (p : ℝ) (hp : 0 < p) (d : ℕ) (h : ℝ × ℝ → ℝ) (hc : Continuous h)
    (hn : ∀ z, 0 ≤ h z) (hl : gammaPair p d = volume.withDensity (fun z => ENNReal.ofReal (h z)))
    (a b lambda : ℝ) (hpos : 0 < lambda) :
    mass p d * exp a * h (a,b) =
      mass p d * exp (lambda*a) * lambda^(1+powerRatio p-(d:ℝ)*shape p) *
        h (lambda*a, lambda^(powerRatio p)*b) := by
  let r := lambda ^ (1/p : ℝ)
  have hr : 0 < r := rpow_pos_of_pos hpos _
  have hp1 : r^p = lambda := by dsimp [r]; rw [← rpow_mul hpos.le]; field_simp; exact rpow_one _
  have hp2 : r^(2*p-2) = lambda^(powerRatio p) := by
    dsimp [r,powerRatio]; rw [← rpow_mul hpos.le]; congr 1; field_simp
  have hpd : r^d = lambda^((d:ℝ)*shape p) := by
    dsimp [r,shape]; rw [← rpow_mul_natCast hpos.le]; congr 1; ring
  let v := fun z : ℝ × ℝ => mass p d * exp z.1 * h z
  have cv : Continuous v := by dsimp [v]; fun_prop
  have hv := cone_density_scaling p d v cv (fun z => mul_nonneg (mul_nonneg (mass_pos p hp d).le (exp_pos _).le) (hn z))
    (undo_tilt p hp d h hc hn hl) r hr (a,b)
  dsimp only [v,dilate] at hv
  rw [hp1,hp2,hpd] at hv
  rw [rpow_sub hpos, rpow_add hpos, rpow_one]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hpos ((d:ℝ)*shape p))] at ⊢
  linear_combination -hv

end DensityTilt
end

section
open Real MeasureTheory
open OMA.S_mo_294247 DensityScaling DensityTilt
namespace DensitySaddle

noncomputable def k (alpha n : ℝ) := sqrt n*(n*alpha)^(n*alpha-1)*exp (-(n*alpha))/Gamma (n*alpha)

theorem saddle_coordinate (alpha beta : ℝ) (ha : 0 < alpha) (d : ℕ) (hd : 0 < d)
    (a b : ℝ) (h : 0 < a) :
    (((d:ℝ)*alpha/a)^beta*b-(d:ℝ)*gammaMoment alpha beta)/sqrt d =
    alpha^beta * centeredValue alpha beta d a b := by
  let n : ℝ := d
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hd
  have hn' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs := Real.sqrt_pos.mpr hn'
  have hs2 := Real.sq_sqrt hn'.le
  have hp := Real.rpow_pos_of_pos ha beta
  have hp' := Real.rpow_pos_of_pos h beta
  unfold centeredValue OMA.S_mo_294247.center
  rw [div_rpow (by positivity) h.le, mul_rpow hn'.le ha.le,rpow_sub hn',rpow_one]
  field_simp [hp.ne',hp'.ne',hs.ne',hn'.ne']
  linear_combination (norm := ring_nf) (alpha^beta*(d:ℝ)^beta*b-(d:ℝ)*gammaMoment alpha beta*a^beta)*(-hs2)

theorem saddle_prefactor (alpha beta : ℝ) (ha : 0 < alpha) (d : ℕ) (hd : 0 < d)
    (a : ℝ) (h : 0 < a) :
    Gamma (alpha+1)^d * exp ((d:ℝ)*alpha) * (((d:ℝ)*alpha/a)^(1+beta-(d:ℝ)*alpha)) /
      ((d:ℝ)*scale alpha beta d a) = alpha^beta/k alpha d := by
  let n : ℝ := d
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hd
  let A := n*alpha
  have hA : 0 < A := mul_pos hn ha
  have hg := Gamma_pos_of_pos hA
  have hg1 := Gamma_pos_of_pos (show 0 < alpha+1 by positivity)
  have hs := sqrt_pos.mpr hn
  have hbase : ((A/a)^(1+beta-A)) = A^(1+beta-A)*a^(A-1-beta) := by
    rw [div_rpow hA.le h.le,div_eq_mul_inv,← rpow_neg h.le]; congr 2; ring
  have hdA : A^(1+beta-A) = A^beta/A^(A-1) := by
    rw [← rpow_sub hA]; congr 1; ring
  have hroot : n ^ ((1:ℝ)/2) = sqrt n := (sqrt_eq_rpow n).symm
  have hpow : n^(beta-1/2) = n^beta/sqrt n := by rw [rpow_sub hn,hroot]
  change Gamma (alpha+1)^d*exp A*((A/a)^(1+beta-A)) /
    (n*(Gamma (alpha+1)^d/Gamma A*a^(A-1-beta)*n^(beta-1/2))) =
    alpha^beta/(sqrt n*A^(A-1)*exp (-A)/Gamma A)
  rw [hbase,hdA,hpow,exp_neg]
  have hAA : A^beta = n^beta*alpha^beta := mul_rpow hn.le ha.le
  rw [hAA]
  field_simp [hg.ne',hg1.ne', hs.ne',hn.ne', ne_of_gt (rpow_pos_of_pos hA (A-1)),
    ne_of_gt (rpow_pos_of_pos h (A-1-beta)), ne_of_gt (rpow_pos_of_pos hn beta), (exp_pos A).ne']
  ring_nf
  exact sq_sqrt hn.le

end DensitySaddle
end

section
open Real Set MeasureTheory
open scoped ENNReal
open OMA.S_mo_294247 DensityScaling DensityTilt DensitySaddle
namespace DensitySection

private theorem patch (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (d : ℕ) (hd : 2 ≤ d)
    (v : ℝ × ℝ → ℝ) (hv : Continuous v) (hn : ∀ z, 0 ≤ v z)
    (hc : cone p d = volume.withDensity (fun z => ENNReal.ofReal (v z))) :
    ∃ f : ℝ → ℝ → ℝ, IsDensity p d f ∧ ∀ a b, a < 1 → f a b = v (a,b) := by
  classical
  obtain ⟨fallback,hF⟩ := DensityExistence.registered_density_exists p hp hp2
  obtain ⟨hpos,hm,hr⟩ := hF d hd
  have ms : MeasurableSet strip := measurableSet_lt measurable_fst measurable_const
  let g := strip.piecewise v (fun z => fallback d z.1 z.2)
  refine ⟨fun a b => g (a,b), ⟨?_,hv.measurable.piecewise ms hm,?_⟩, ?_⟩
  · intro a b; by_cases H : (a,b) ∈ strip
    · simpa [g,piecewise,H] using hn (a,b)
    · simpa [g,piecewise,H] using hpos a b
  · change jointLaw p d = volume.withDensity (fun z => ENNReal.ofReal (g z))
    rw [← Measure.restrict_add_restrict_compl (μ := jointLaw p d) ms,
      ← Measure.restrict_add_restrict_compl (μ := volume.withDensity (fun z => ENNReal.ofReal (g z))) ms]
    congr 1
    · rw [strip_law p (by linarith) d, hc, restrict_withDensity ms,restrict_withDensity ms]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) ms] with z hz
      simp [g,hz]
    · rw [hr,restrict_withDensity ms.compl,restrict_withDensity ms.compl]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) ms.compl] with z hz
      simp [g,(show z ∉ strip from hz)]
  · intro a b ha; change g (a,b) = _
    simp [g, (show (a,b) ∈ strip from ha)]

/-- Recover a version of the original density from the tilted density on its mean slice. -/
theorem exact_section (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (d : ℕ) (hd : 2 ≤ d)
    (h : ℝ × ℝ → ℝ) (hc : Continuous h) (hn : ∀ z, 0 ≤ h z)
    (hl : gammaPair p d = volume.withDensity (fun z => ENNReal.ofReal (h z))) :
    let alpha := shape p
    let beta := powerRatio p
    ∃ f : ℝ → ℝ → ℝ, IsDensity p d f ∧ ∀ a b : ℝ, 0 < a → a < 1 →
      f a b / scale alpha beta d a =
        alpha^beta / k alpha d * ((d:ℝ) * h ((d:ℝ)*alpha,
          (d:ℝ)*gammaMoment alpha beta + sqrt d*(alpha^beta*centeredValue alpha beta d a b))) := by
  intro alpha beta
  have hp0 : 0 < p := by linarith
  have ha : 0 < alpha := one_div_pos.mpr hp0
  have hd0 : 0 < d := by omega
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd0
  have hm : 0 < mass p d := pow_pos (Gamma_pos_of_pos (by positivity)) _
  let v := fun z : ℝ × ℝ => mass p d * exp z.1 * h z
  obtain ⟨f,hf,he⟩ := patch p hp hp2 d hd v (by dsimp [v]; fun_prop)
    (fun z => mul_nonneg (mul_nonneg hm.le (exp_pos _).le) (hn z)) (undo_tilt p hp0 d h hc hn hl)
  refine ⟨f,hf,?_⟩
  intro a b ha0 ha1
  let R := (d:ℝ)*alpha/a
  have hR : 0 < R := div_pos (mul_pos hd' ha) ha0
  have hA : R*a = (d:ℝ)*alpha := div_mul_cancel₀ _ ha0.ne'
  have hT := tilted_section p hp0 d h hc hn hl a b R hR
  rw [hA] at hT
  have hb : R^beta*b = (d:ℝ)*gammaMoment alpha beta +
      sqrt d*(alpha^beta*centeredValue alpha beta d a b) := by
    have hS := saddle_coordinate alpha beta ha d hd0 a b ha0
    change (R^beta*b-_) / sqrt d = _ at hS
    rw [div_eq_iff (sqrt_pos.mpr hd').ne'] at hS
    linarith
  change mass p d * exp a * h (a,b) = mass p d * exp ((d:ℝ)*alpha) *
      R^(1+beta-(d:ℝ)*alpha) * h ((d:ℝ)*alpha, R^beta*b) at hT
  rw [he a b ha1]
  change mass p d*exp a*h (a,b) / _ = _
  rw [hT,hb, ← saddle_prefactor alpha beta ha d hd0 a ha0]
  change _ = (mass p d * exp ((d:ℝ)*alpha) * R^(1+beta-(d:ℝ)*alpha) /
    ((d:ℝ)*scale alpha beta d a)) * _
  rw [mul_div_assoc, div_mul_eq_div_div]
  field_simp

end DensitySection
end

section
open Set MeasureTheory Real
open scoped ENNReal
open OMA.S_mo_294247 DensityScaling DensityTilt
namespace DensityGamma

noncomputable def normalizer (p : ℝ) := Gamma (1/p+1)
noncomputable def stepTransform (p s t : ℝ) := (normalizer p : ℂ)⁻¹ *
  ∫ x in Ioi (0:ℝ), Complex.exp (-(x^p : ℝ) + Complex.I * ((s*(x^p)+t*x^(2*p-2) : ℝ) : ℂ))

theorem moment (p q : ℝ) (hp : 0 < p) (hq : -1 < q) :
    (∫ x in Ioi (0:ℝ), x^q * exp (-(x^p))) / normalizer p = gammaMoment (shape p) (q/p) := by
  rw [integral_rpow_mul_exp_neg_rpow hp hq]
  unfold normalizer gammaMoment shape
  rw [Gamma_add_one (ne_of_gt (one_div_pos.mpr hp))]
  have e : (q+1)/p = 1/p + q/p := by ring
  rw [e]; field_simp

theorem joint_transform (p : ℝ) (hp : 0 < p) (d : ℕ) (s t : ℝ) :
    (∫ z : ℝ × ℝ, Complex.exp (Complex.I * ((s*z.1+t*z.2 : ℝ) : ℂ)) ∂gammaPair p d) =
    stepTransform p s t ^ d := by
  let c := normalizer p
  let J := fun x : ℝ => Complex.exp (-(x^p : ℝ) + Complex.I * ((s*(x^p)+t*x^(2*p-2) : ℝ) : ℂ))
  let g := fun z : ℝ × ℝ => Complex.exp (Complex.I * ((s*z.1+t*z.2 : ℝ) : ℂ))
  have hpos : 0 < c := Gamma_pos_of_pos (by positivity)
  have hm : 0 < mass p d := pow_pos hpos d
  have mt : Measurable (totals p d) := by unfold totals; fun_prop
  unfold gammaPair
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le hm.le)]
  unfold cone
  rw [integral_map mt.aemeasurable (by fun_prop)]
  have hbase : base d = Measure.pi (fun _ : Fin d => volume.restrict (Ioi (0:ℝ))) :=
    Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) _
  change (∫ x, (exp (-(totals p d x).1)/mass p d) • g (totals p d x) ∂base d) =
    ((c:ℂ)⁻¹*(∫ x in Ioi (0:ℝ), J x))^d
  rw [mul_pow]
  have H := integral_fintype_prod_eq_pow (ι := Fin d) (μ := volume.restrict (Ioi (0:ℝ))) J
  rw [Fintype.card_fin] at H
  rw [← H, ← hbase, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change _ = ((c:ℂ)⁻¹)^d * (∏ i, J (x i))
  have ang : (∑ i, ((s*(x i)^p+t*(x i)^(2*p-2) : ℝ) : ℂ)) =
      ((s*(∑ i, (x i)^p)+t*(∑ i, (x i)^(2*p-2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hj : (∏ i, J (x i)) =
      Complex.exp (-((∑ i, (x i)^p : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((s*(∑ i, (x i)^p)+t*(∑ i, (x i)^(2*p-2)) : ℝ) : ℂ)) := by
    dsimp only [J]
    rw [← Complex.exp_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ang,
      ← Complex.ofReal_sum, Complex.exp_add]
  rw [hj]
  simp only [Complex.real_smul, totals, g, mass, c, normalizer, div_eq_mul_inv, inv_pow]
  push_cast
  ring

end DensityGamma
end

section
open Filter Real Set
open scoped Topology
namespace DensityStirling

private noncomputable def mainTerm (x : ℝ) := (x+1/2)*log x-x
private noncomputable def errorTerm (x : ℝ) := log (Gamma (x+1))-mainTerm x
private theorem main_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt mainTerm (log x+1/(2*x)) x := by
  unfold mainTerm
  convert! (((hasDerivAt_id x).add_const (1/2)).mul (hasDerivAt_log hx.ne')).sub (hasDerivAt_id x) using 1
  simp; field_simp; ring
private theorem recLog {z : ℝ} (hz : 0 < z) : log (Gamma (z+1)) = log (Gamma z)+log z := by
  rw [Gamma_add_one hz.ne',log_mul hz.ne' (Gamma_pos_of_pos hz).ne',add_comm]

private theorem interpolation (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |errorTerm (n+t) - errorTerm n| ≤ 2/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases ht.eq_or_lt with rfl | htp
  · simp; positivity
  have hb1 := BohrMollerup.f_add_nat_le convexOn_log_Gamma (@recLog)
    (n := n+1) (by omega) htp ht'
  have hb0 := BohrMollerup.f_add_nat_ge convexOn_log_Gamma (@recLog)
    (n := n+1) (by omega) htp
  simp only [Function.comp_apply,Nat.cast_add_one,add_sub_cancel_right] at hb1 hb0
  rw [show (n:ℝ)+1+t=n+t+1 by ring] at hb1 hb0
  have hcont : ContinuousOn mainTerm (Icc (n:ℝ) (n+t)) :=
    fun x hx => (main_deriv (hn'.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope mainTerm (fun x => log x+1/(2*x))
    (show (n:ℝ)<n+t by linarith) hcont (fun x hx => main_deriv (hn'.trans hx.1))
  rw [add_sub_cancel_left,eq_div_iff htp.ne'] at he
  have hc0 : 0 < c := hn'.trans hc.1
  have l0 := Real.log_le_log hn' hc.1.le
  have l1 := Real.log_le_log hc0 (show c ≤ n+1 by linarith [hc.2])
  have l2 : 1/(2*c) ≤ 1/(n:ℝ) := one_div_le_one_div_of_le hn' (by linarith [hc.1])
  have gap : log ((n:ℝ)+1)-log n ≤ 1/(n:ℝ) := by
    rw [← log_div (by positivity) hn'.ne']
    have H := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    convert! H using 1; field_simp; ring
  have l3 : log (n:ℝ) ≤ log (n+1:ℝ) := log_le_log hn' (by linarith)
  change log (Gamma ((n:ℝ)+t+1)) ≤ log (Gamma ((n:ℝ)+1))+t*log ((n:ℝ)+1) at hb1
  change log (Gamma ((n:ℝ)+1))+t*log n ≤ log (Gamma ((n:ℝ)+t+1)) at hb0
  have fp0 := mul_le_mul_of_nonneg_right (show log n ≤ log c+1/(2*c) by linarith [show 0 ≤ 1/(2*c) by positivity]) ht
  have fp1 := mul_le_mul_of_nonneg_right (add_le_add l1 l2) ht
  have gl := mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr l3)
  have il := mul_le_mul_of_nonneg_right ht' (show 0 ≤ 1/(n:ℝ) by positivity)
  unfold errorTerm
  apply abs_le.mpr; constructor
  · linear_combination (norm := (ring_nf; norm_num)) hb0 + fp1 + gl + il + gap - he
  · have hp0 : 0 ≤ 1/(n:ℝ) := by positivity
    linear_combination (norm := (ring_nf; norm_num)) hb1 + fp0 + gl + gap + hp0 + he

private theorem log_integer (n : ℕ) (hn : n ≠ 0) :
    errorTerm n = log (Stirling.stirlingSeq n) + log (sqrt 2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold errorTerm mainTerm Stirling.stirlingSeq
  rw [Gamma_nat_eq_factorial, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_sqrt (by positivity), log_sqrt (by positivity),
    log_mul (by positivity) hp.ne', log_pow,log_div hp.ne' (exp_pos _).ne',log_exp]
  ring

theorem real_stirling :
    Tendsto errorTerm atTop (𝓝 (log (sqrt π) + log (sqrt 2))) := by
  have hi : Tendsto (fun n : ℕ => errorTerm n) atTop (𝓝 (log (sqrt π)+log (sqrt 2))) := by
    apply ((Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).add_const (log (sqrt 2))).congr'
    filter_upwards [eventually_ne_atTop 0] with n hn using (log_integer n hn).symm
  have hf : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have herr : Tendsto (fun x : ℝ => errorTerm x-errorTerm (⌊x⌋₊:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun x : ℝ => 2/(⌊x⌋₊:ℝ))
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
      have ha := Nat.floor_le (show 0 ≤ x by linarith)
      have hb := Nat.lt_floor_add_one x
      simpa [Real.norm_eq_abs] using interpolation ⌊x⌋₊ hn (x-⌊x⌋₊) (by linarith) (by linarith)
    · exact tendsto_const_nhds.div_atTop hf
  have H := herr.add (hi.comp tendsto_nat_floor_atTop)
  simpa [Function.comp_def] using H

private theorem prefactor_as_error (alpha n : ℝ) (ha : 0 < alpha) (hn : 0 < n) :
    DensitySaddle.k alpha n = exp (-errorTerm (n*alpha)) / sqrt alpha := by
  let A := n*alpha
  have hA : 0 < A := mul_pos hn ha
  have hG : 0 < Gamma A := Gamma_pos_of_pos hA
  have hG1 : 0 < Gamma (A+1) := Gamma_pos_of_pos (by linarith)
  have H : exp (-errorTerm A) = sqrt A * A^A * exp (-A)/Gamma (A+1) := by
    unfold errorTerm mainTerm
    rw [neg_sub,exp_sub,exp_log hG1,exp_sub, mul_comm (A+1/2) (log A), ← rpow_def_of_pos hA,
      rpow_add hA,← sqrt_eq_rpow,exp_neg]
    ring
  change sqrt n*A^(A-1)*exp (-A)/Gamma A = exp (-errorTerm A)/sqrt alpha
  rw [H,Gamma_add_one hA.ne', rpow_sub hA,rpow_one]
  have hsA : sqrt A = sqrt n * sqrt alpha := sqrt_mul hn.le _
  rw [hsA]; field_simp [hA.ne',hG.ne',(sqrt_pos.mpr ha).ne']

theorem prefactor_limit (alpha : ℝ) (ha : 0 < alpha) :
    Tendsto (fun d : ℕ => DensitySaddle.k alpha d) atTop (𝓝 ((sqrt (2*π*alpha))⁻¹)) := by
  have hA : Tendsto (fun d : ℕ => (d:ℝ)*alpha) atTop atTop :=
    (tendsto_id.atTop_mul_const ha).comp tendsto_natCast_atTop_atTop
  have H := (Real.continuous_exp.continuousAt.tendsto.comp (real_stirling.comp hA).neg).div_const (sqrt alpha)
  have he : exp (-(log (sqrt π)+log (sqrt 2)))/sqrt alpha = (sqrt (2*π*alpha))⁻¹ := by
    rw [exp_neg,exp_add,exp_log (by positivity),exp_log (by positivity),
      sqrt_mul (by positivity : 0 ≤ 2*π),sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
    ring
  rw [← he]
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  exact (prefactor_as_error alpha d ha (by exact_mod_cast hd)).symm

end DensityStirling
end

section
open Real MeasureTheory Filter Set FourierTransform
open scoped Topology
namespace DensityLocalLimit
noncomputable def scaled (phi : ℂ → ℂ) (d : ℕ) (z : ℂ) := phi ((sqrt d)⁻¹ • z)^d

/-- Pointwise convergence of characteristic functions becomes convergence in the integral norm
when the central frequencies have an integrable envelope and the tails have a spectral gap. -/
theorem integral_limit {phi G : ℂ → ℂ} (hm : Continuous phi) (gm : Measurable G)
    (gi : Integrable G) {k : ℕ} (hi : Integrable (fun z => ‖phi z‖^k))
    {delta rho : ℝ} (hdelta : 0 < delta) (hr : 0 < rho) (hr1 : rho < 1)
    (gap : ∀ z, delta < ‖z‖ → ‖phi z‖ ≤ rho)
    {bound : ℂ → ℝ} (hb : Integrable bound)
    (near : ∀ d : ℕ, 0 < d → ∀ z, ‖(sqrt d)⁻¹ • z‖ ≤ delta → ‖scaled phi d z‖ ≤ bound z)
    (bn : ∀ z, 0 ≤ bound z)
    (point : ∀ z, Tendsto (fun d => scaled phi d z) atTop (𝓝 (G z))) :
    Tendsto (fun d => ∫ z, ‖scaled phi d z - G z‖) atTop (𝓝 0) ∧
      ∀ᶠ d : ℕ in atTop, Integrable (scaled phi d) := by
  classical
  let S := fun d : ℕ => {z : ℂ | ‖(sqrt d)⁻¹ • z‖ ≤ delta}
  let F := fun d : ℕ => (S d).indicator (scaled phi d)
  let err := fun d : ℕ => fun z => ‖F d z - G z‖
  have hs (d : ℕ) : MeasurableSet (S d) := by dsimp [S]; measurability
  have fm (d : ℕ) : Measurable (scaled phi d) := by unfold scaled; fun_prop
  have em (d : ℕ) : Measurable (err d) := (((fm d).indicator (hs d)).sub gm).norm
  have eb (d : ℕ) (hd : 0 < d) (z : ℂ) : err d z ≤ bound z + ‖G z‖ := by
    apply (norm_sub_le _ _).trans
    apply add_le_add_left
    by_cases hz : z ∈ S d
    · simpa [F,hz] using near d hd z hz
    · simpa [F,hz] using bn z
  have ei (d : ℕ) (hd : 0 < d) : Integrable (err d) :=
    (hb.add gi.norm).mono' (em d).aestronglyMeasurable (ae_of_all _ fun z => by
      simpa only [Pi.add_apply,Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), err] using eb d hd z)
  have he : Tendsto (fun d : ℕ => ∫ z, err d z) atTop (𝓝 0) := by
    have H := tendsto_integral_filter_of_dominated_convergence (f := fun _ : ℂ => (0:ℝ))
      (F := err) (fun z => bound z+‖G z‖)
      (Eventually.of_forall fun d => (em d).aestronglyMeasurable)
      (show ∀ᶠ d : ℕ in atTop, ∀ᵐ z, ‖err d z‖ ≤ bound z+‖G z‖ from by
        filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
        exact ae_of_all _ fun z => by
          simpa only [Real.norm_eq_abs,err,abs_of_nonneg (norm_nonneg _)] using eb d hd z)
      (hb.add gi.norm) (show ∀ᵐ z : ℂ, Tendsto (fun d => err d z) atTop (𝓝 0) from by
        apply ae_of_all; intro z
        have hsc : Tendsto (fun d : ℕ => (sqrt d)⁻¹ • z) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).smul_const z
        have hz : ∀ᶠ d : ℕ in atTop, z ∈ S d := by
          exact (show Tendsto (fun d : ℕ => ‖(sqrt d)⁻¹ • z‖) atTop (𝓝 0) by simpa using hsc.norm).eventually_le_const hdelta
        have H := ((point z).sub_const (G z)).norm
        apply (show Tendsto (fun d => ‖scaled phi d z-G z‖) atTop (𝓝 0) by simpa using H).congr'
        filter_upwards [hz] with d hd; simp [err,F,hd])
    simpa using H
  let B := fun d : ℕ => fun z : ℂ => (rho^d/rho^k)*‖phi ((sqrt d)⁻¹ • z)‖^k
  have Bi (d : ℕ) (hp : 0 < d) : Integrable (B d) := by
    have h : (sqrt (d:ℝ))⁻¹ ≠ 0 := by positivity
    exact (hi.comp_smul h).const_mul _
  have totalB (d : ℕ) : (∫ z, B d z) = ((d:ℝ)*rho^d) * ((∫ z, ‖phi z‖^k)/rho^k) := by
    dsimp only [B]; rw [integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure ℂ) (fun z => ‖phi z‖^k) (sqrt_nonneg (d:ℝ))]
    simp [Complex.finrank_real_complex, smul_eq_mul, Real.sq_sqrt]; ring
  have be : Tendsto (fun d : ℕ => ∫ z, B d z) atTop (𝓝 0) := by
    simp_rw [totalB]
    simpa using (tendsto_self_mul_const_pow_of_lt_one hr.le hr1).mul_const ((∫ z, ‖phi z‖^k)/rho^k)
  have upper (d : ℕ) (hd : k ≤ d) (z : ℂ) : ‖scaled phi d z-G z‖ ≤ err d z+B d z := by
    by_cases hz : z ∈ S d
    · change _ ≤ ‖F d z-G z‖+_
      simp only [F,indicator_of_mem hz]
      exact le_add_of_nonneg_right (by dsimp [B]; positivity)
    · have hh := gap ((sqrt d)⁻¹ • z) (lt_of_not_ge hz)
      have hbnd : ‖scaled phi d z‖ ≤ B d z := by
        change ‖_ ^ d‖ ≤ _
        rw [norm_pow,show d=k+(d-k) from (Nat.add_sub_of_le hd).symm,pow_add]
        change _ ≤ rho^(k+(d-k))/rho^k*_
        rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero k hr.ne'),mul_comm]
        gcongr
        rwa [Nat.add_sub_of_le hd]
      have H := norm_sub_le (scaled phi d z) (G z)
      simp only [err,F,indicator_of_notMem hz,zero_sub,norm_neg]
      linarith
  have Bl (d : ℕ) (hd : k ≤ d) (hp : 0 < d) : Integrable (fun z => scaled phi d z-G z) :=
    ((ei d hp).add (Bi d hp)).mono' ((fm d).sub gm).aestronglyMeasurable (ae_of_all _ (upper d hd))
  constructor
  · apply squeeze_zero' (Eventually.of_forall fun d => integral_nonneg (fun _ => norm_nonneg _))
    · filter_upwards [eventually_ge_atTop k,eventually_gt_atTop (0:ℕ)] with d hd hp
      calc
        _ ≤ ∫ z, err d z + B d z := integral_mono (Bl d hd hp).norm ((ei d hp).add (Bi d hp)) (upper d hd)
        _ = _ := integral_add (ei d hp) (Bi d hp)
    · simpa using he.add be
  · filter_upwards [eventually_ge_atTop k,eventually_gt_atTop (0:ℕ)] with d hd hp
    simpa only [← Pi.sub_def,sub_add_cancel] using (Bl d hd hp).add gi

/-- The integral norm estimate controls the inversion density uniformly in the observation. -/
theorem uniform_fourier {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hg : Integrable G)
    (hi : ∀ᶠ d in atTop, Integrable (F d))
    (hlim : Tendsto (fun d => ∫ z, ‖F d z-G z‖) atTop (𝓝 0)) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ d in atTop, ∀ x : ℂ, ‖𝓕 (F d) x-𝓕 G x‖ < eps := by
  intro eps heps
  filter_upwards [hi, hlim.eventually_lt_const heps] with d hd he
  intro x
  have hlin : 𝓕 (fun z => F d z - G z) x = 𝓕 (F d) x - 𝓕 G x := by
    simp only [Real.fourier_eq,smul_sub]
    rw [integral_sub (Real.fourierIntegral_convergent_iff x |>.mpr hd)
      (Real.fourierIntegral_convergent_iff x |>.mpr hg)]
  rw [← hlin]
  exact (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans_lt he

end DensityLocalLimit
end

section
open MeasureTheory Set
open OMA.S_mo_294247 DensityTilt DensitySaddle

namespace DensityAssembly
/-- The uniform local limit for the tilted sum at its first-coordinate mean. -/
def MeanSliceLimit (p : ℝ) : Prop :=
  let a := shape p
  let b := powerRatio p
  ∃ D : ℕ, ∃ H : ℕ → ℝ × ℝ → ℝ,
    (∀ d ≥ D, Continuous (H d) ∧ (∀ z, 0 ≤ H d z) ∧
      gammaPair p d = volume.withDensity (fun z => ENNReal.ofReal (H d z))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ d ≥ N, ∀ w : ℝ,
      |a^b / k a d * ((d:ℝ)*H d ((d:ℝ)*a,
        (d:ℝ)*gammaMoment a b+Real.sqrt d*(a^b*w))) - gaussianDensity (residualVariance a b) w| < ε

theorem original_of_mean_slice
    (localLimit : ∀ p : ℝ, 1 < p → p ≠ 2 → MeanSliceLimit p) :
    type_of% @OMA.S_mo_294247.main := by
  classical
  refine ⟨DensityWarmup.registered_cube_fourth,?_⟩
  intro p hp hp2
  dsimp only
  refine ⟨DensityVariance.registered_variance hp hp2,?_⟩
  obtain ⟨D,H,hH,limit⟩ := localLimit p hp hp2
  obtain ⟨fallback,hbase⟩ := DensityExistence.registered_density_exists p hp hp2
  let M := max D 2
  have he (d : ℕ) (hd : M ≤ d) := DensitySection.exact_section p hp hp2 d ((le_max_right D 2).trans hd)
    (H d) (hH d ((le_max_left _ _).trans hd)).1 (hH d ((le_max_left _ _).trans hd)).2.1
    (hH d ((le_max_left _ _).trans hd)).2.2
  let f := fun d => if hd : M ≤ d then (he d hd).choose else fallback d
  refine ⟨f, ?_, ?_⟩
  · intro d hd
    by_cases hm : M ≤ d
    · simpa [f,hm] using (he d hm).choose_spec.1
    · simpa [f,hm] using hbase d hd
  · intro eps heps; obtain ⟨N,hN⟩ := limit eps heps
    refine ⟨max M N, (le_max_right D 2).trans (le_max_left _ _), ?_⟩
    intro d hd a ha ha1 b _ _
    have hm : M ≤ d := (le_max_left _ _).trans hd
    rw [show f d = (he d hm).choose by simp [f,hm], (he d hm).choose_spec.2 a b ha ha1]
    exact hN d ((le_max_right _ _).trans hd) _

end DensityAssembly
end

section
open MeasureTheory Set Filter Real Complex ProbabilityTheory
open scoped ENNReal Topology
open DensityGamma OMA.S_mo_294247
namespace DensityProjection
noncomputable section

def reference (p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (Real.exp (-(x^p))/normalizer p))

def power (p r x : ℝ) := x^(p*r)

theorem positive_ae (p : ℝ) : ∀ᵐ x ∂reference p, 0 < x :=
  (withDensity_absolutelyContinuous _ _).ae_le (self_mem_ae_restrict measurableSet_Ioi)

theorem reference_moment {p : ℝ} (hp : 0 < p) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, power p r x ∂reference p) = gammaMoment (shape p) r := by
  have hc : 0 < normalizer p := Real.Gamma_pos_of_pos (by positivity)
  unfold reference
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hc.le)]
  have main := moment p (p*r) hp (by nlinarith [mul_nonneg hp.le hr])
  rw [show p*r/p = r by field_simp] at main
  rw [←main, ←integral_div]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,power]
  ring

theorem power_integrable {p : ℝ} (hp : 0 < p) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (power p r) (reference p) := by
  by_contra h
  have hm := reference_moment hp hr
  rw [integral_undef h] at hm
  have ha : 0 < shape p := one_div_pos.mpr hp
  exact (ne_of_gt (div_pos (Real.Gamma_pos_of_pos (by linarith : 0<shape p+r))
    (Real.Gamma_pos_of_pos ha))) hm.symm

theorem reference_probability {p : ℝ} (hp : 0 < p) : IsProbabilityMeasure (reference p) := by
  have h := reference_moment hp (r:=0) (le_refl _)
  have ha : Real.Gamma (shape p) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hp)).ne'
  constructor
  simpa [power,gammaMoment,ha,measureReal_def,ENNReal.toReal_eq_one_iff] using h

private def polynomial (p : ℝ) (terms : List (ℝ × ℝ)) (x : ℝ) :=
  (terms.map (fun a => a.1 * power p a.2 x)).sum

private theorem integrate_polynomial {p : ℝ} (hp : 0 < p) (terms : List (ℝ × ℝ))
    (hn : ∀ a ∈ terms, 0 ≤ a.2) :
    Integrable (polynomial p terms) (reference p) ∧
    (∫ x, polynomial p terms x ∂reference p) =
      (terms.map (fun a => a.1 * gammaMoment (shape p) a.2)).sum := by
  induction terms with
  | nil =>
    constructor
    · exact integrable_zero _ _ _
    · simp [polynomial]
  | cons t ts ih =>
    have ht := hn t (by simp)
    obtain ⟨hi,he⟩ := ih (fun a ha => hn a (by simp [ha]))
    have hti := (power_integrable hp ht).const_mul t.1
    change Integrable (fun x => t.1*power p t.2 x+polynomial p ts x) _ ∧ _
    refine ⟨hti.add hi,?_⟩
    change (∫ x, t.1*power p t.2 x+polynomial p ts x ∂_) = _
    rw [integral_add hti hi,integral_const_mul,reference_moment hp ht,he]
    simp

theorem beta_pos {p : ℝ} (hp : 1 < p) : 0 < powerRatio p := by
  unfold powerRatio
  have h := (div_lt_iff₀ (by linarith : 0 < p)).mpr (by linarith : (2:ℝ)<2*p)
  linarith

def projection (p s t x : ℝ) := s*(power p 1 x - shape p) +
  t*(power p (powerRatio p) x - gammaMoment (shape p) (powerRatio p))

def quadratic (p s t : ℝ) :=
  let a := shape p
  let b := powerRatio p
  let m := gammaMoment a b
  a*s^2 + 2*s*t*(b*m) + t^2*(gammaMoment a (2*b)-m^2)

private theorem gamma_identities {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaMoment a 0 = 1 ∧ gammaMoment a 1 = a ∧ gammaMoment a 2 = (a+1)*a ∧
    gammaMoment a (1+b) = (a+b)*gammaMoment a b := by
  have h := (Real.Gamma_pos_of_pos ha).ne'
  have G1 := Real.Gamma_add_one ha.ne'
  have G2 := Real.Gamma_add_one (show a+1≠0 by linarith)
  have Gb := Real.Gamma_add_one (show a+b≠0 by linarith)
  unfold gammaMoment
  rw [add_zero,show a+2=a+1+1 by ring,show a+(1+b)=a+b+1 by ring,G2,Gb,G1]
  field_simp; simp

theorem projection_moments {p : ℝ} (hp : 1 < p) (s t : ℝ) :
    (∫ x, projection p s t x ∂reference p) = 0 ∧
    (∫ x, (projection p s t x)^2 ∂reference p) = quadratic p s t := by
  let a := shape p
  let b := powerRatio p
  let m := gammaMoment a b
  let c := -(s*a+t*m)
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := one_div_pos.mpr hp0
  have hb : 0 < b := beta_pos hp
  obtain ⟨G0,G1,G2,Gb⟩ := gamma_identities ha hb
  have H (x : ℝ) : projection p s t x = s*power p 1 x + t*power p b x + c := by
    dsimp [projection,c,a,b,m]; ring
  constructor
  · let L : List (ℝ×ℝ) := [(s,1),(t,b),(c,0)]
    have hn : ∀ u ∈ L, 0 ≤ u.2 := by
      intro u h; simp [L] at h; rcases h with rfl|rfl|rfl <;> dsimp <;> linarith
    have he := (integrate_polynomial hp0 L hn).2
    calc
      _ = ∫ x, polynomial p L x ∂reference p := by
        apply integral_congr_ae; filter_upwards with x
        simp [H,L,polynomial,power]; ring
      _ = _ := by
        rw [he]
        change s*gammaMoment a 1+(t*gammaMoment a b+(c*gammaMoment a 0+0))=0
        rw [G1,G0]; dsimp [c,m]; ring
  · let L : List (ℝ×ℝ) := [(s^2,2),(t^2,2*b),(2*s*t,1+b),(2*s*c,1),(2*t*c,b),(c^2,0)]
    have hn : ∀ u ∈ L, 0 ≤ u.2 := by
      intro u h; simp [L] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> linarith
    have he := (integrate_polynomial hp0 L hn).2
    calc
      _ = ∫ x, polynomial p L x ∂reference p := by
        apply integral_congr_ae; filter_upwards [positive_ae p] with x hx
        have add (i j : ℝ) : power p (i+j) x = power p i x * power p j x := by
          unfold power; rw [mul_add,Real.rpow_add hx]
        have P2 : power p 2 x = (power p 1 x)^2 := by rw [show (2:ℝ)=1+1 by norm_num,add,pow_two]
        have Pb : power p (2*b) x = (power p b x)^2 := by rw [two_mul,add,pow_two]
        simp only [H,L,polynomial,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
          P2,Pb,add 1 b,show power p 0 x=1 by simp [power]]
        ring
      _ = _ := by
        rw [he]
        change _ = a*s^2+2*s*t*(b*m)+t^2*(gammaMoment a (2*b)-m^2)
        simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        change s^2*gammaMoment a 2+_ = _
        rw [G2,Gb,G1,G0]
        dsimp [c,m]; ring

end
end DensityProjection
end

section
open MeasureTheory Set Filter Real Complex ProbabilityTheory
open scoped ENNReal Topology
open DensityGamma DensityProjection OMA.S_mo_294247
namespace DensityPoint
noncomputable section

def centerPhase (p : ℝ) (z : ℂ) :=
  Complex.exp (-Complex.I * ((z.re*shape p+z.im*gammaMoment (shape p) (powerRatio p) : ℝ) : ℂ))
def centered (p : ℝ) (z : ℂ) := centerPhase p z * stepTransform p z.re z.im

theorem centered_expectation {p : ℝ} (hp : 0 < p) (z : ℂ) :
    centered p z = ∫ x, Complex.exp (Complex.I * (projection p z.re z.im x : ℂ)) ∂reference p := by
  have hc : 0 < normalizer p := Real.Gamma_pos_of_pos (by positivity)
  have he : p*powerRatio p = 2*p-2 := by unfold powerRatio; field_simp
  unfold reference centered stepTransform
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hc.le)]
  rw [←mul_assoc,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  let A : ℂ := -Complex.I * ((z.re*shape p+z.im*gammaMoment (shape p) (powerRatio p) : ℝ) : ℂ)
  let B : ℂ := -((x^p : ℝ) : ℂ)
  let D : ℂ := Complex.I * ((z.re*(x^p)+z.im*x^(2*p-2) : ℝ) : ℂ)
  have hphase : Complex.I * (projection p z.re z.im x : ℂ) = A+D := by
    simp only [projection,power,mul_one,he,A,D,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  rw [hphase,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_neg]
  change (Complex.exp A*(normalizer p : ℂ)⁻¹)*Complex.exp (B+D) =
    (Complex.exp B/(normalizer p : ℂ)) * Complex.exp (A+D)
  rw [Complex.exp_add,Complex.exp_add,div_eq_mul_inv]
  ring

theorem quadratic_positive {p : ℝ} (hp : 1 < p) (hne : p ≠ 2) {s t : ℝ}
    (hst : s ≠ 0 ∨ t ≠ 0) : 0 < quadratic p s t := by
  let a := shape p
  let b := powerRatio p
  let m := gammaMoment a b
  have ha : 0 < a := one_div_pos.mpr (by linarith)
  have hv := DensityVariance.registered_variance hp hne
  change 0 < (gammaMoment a (2*b) - m^2 - (b*m)^2/a) / a^(2*b) at hv
  have hres := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos ha _)).mp hv
  by_cases ht : t = 0
  · subst t
    have hs := hst.resolve_right (by simp)
    simpa [quadratic] using mul_pos ha (sq_pos_of_ne_zero hs)
  · have he : quadratic p s t = a*(s + t*b*m/a)^2 +
        t^2*(gammaMoment a (2*b) - m^2 - (b*m)^2/a) := by
      change a*s^2+2*s*t*(b*m)+t^2*(gammaMoment a (2*b)-m^2) = _
      field_simp [ha.ne']; ring
    rw [he]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
      (mul_pos (sq_pos_of_ne_zero ht) hres)

theorem projection_scale (p r s t x : ℝ) :
    projection p (r*s) (r*t) x = r*projection p s t x := by
  unfold projection; ring

theorem pointwise {p : ℝ} (hp : 1 < p) (hne : p ≠ 2) (z : ℂ) :
    Tendsto (fun d => DensityLocalLimit.scaled (centered p) d z)
      atTop (𝓝 (Complex.exp (-((quadratic p z.re z.im : ℝ) : ℂ)/2))) := by
  have hp0 : 0 < p := by linarith
  let _ := reference_probability hp0
  by_cases hz : z = 0
  · subst z
    have H : centered p 0 = 1 := by rw [centered_expectation hp0]; simp [projection]
    simpa [DensityLocalLimit.scaled,H,quadratic] using
      (tendsto_const_nhds (x:=(1:ℂ)) (f:=atTop (α:=ℕ)))
  have hab : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! hh; apply hz; exact Complex.ext (by simp [hh]) (by simp [hh])
  let q := quadratic p z.re z.im
  have hq : 0 < q := quadratic_positive hp hne hab
  let w := Real.sqrt q
  have hw : 0 < w := Real.sqrt_pos.mpr hq
  have hw2 : w^2=q := Real.sq_sqrt hq.le
  let X := fun x => projection p z.re z.im x / w
  have hm : Measurable X := by dsimp [X,projection,power]; fun_prop
  obtain ⟨h0,h2⟩ := projection_moments hp z.re z.im
  have X0 : (∫ x, X x ∂reference p)=0 := by dsimp [X]; rw [integral_div,h0,zero_div]
  have X2 : (∫ x, (X^2) x ∂reference p)=1 := by
    simp only [X,Pi.pow_apply,div_pow]; rw [integral_div,h2,hw2,div_self hq.ne']
  have T := tendsto_charFun_inv_sqrt_mul_pow hm.aemeasurable X0 X2 w
  have eqn (r : ℝ) : charFun ((reference p).map X) (r*w) = centered p (r • z) := by
    rw [charFun_apply_real,integral_map hm.aemeasurable (by fun_prop),centered_expectation hp0]
    apply integral_congr_ae; filter_upwards with x
    apply congrArg Complex.exp
    simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_zero,projection_scale,X,Complex.ofReal_div,Complex.ofReal_mul]
    field_simp [hw.ne']
  simp_rw [eqn] at T
  change Tendsto _ _ (𝓝 (Complex.exp (-(q:ℂ)/2)))
  simpa only [DensityLocalLimit.scaled,←Complex.ofReal_pow,hw2] using T

end
end DensityPoint
end

section
open MeasureTheory Set Filter Real Complex ProbabilityTheory
open scoped ENNReal Topology
open DensityGamma DensityProjection DensityPoint OMA.S_mo_294247
namespace DensityTaylor
noncomputable section

def polynomial (u : ℝ) : ℂ := 1 + Complex.I*u - ((u^2 : ℝ):ℂ)/2

theorem remainder (u : ℝ) : ‖Complex.exp (Complex.I*u) - polynomial u‖ ≤ 4*|u|^3 := by
  have hnorm : ‖Complex.I*(u:ℂ)‖=|u| := by simp
  by_cases h : |u| ≤ 1
  · have H := Complex.exp_bound (x:=Complex.I*u) (n:=3) (by rwa [hnorm]) (by decide)
    have he : (∑ m ∈ Finset.range 3, (Complex.I*(u:ℂ))^m / (m.factorial:ℂ)) = polynomial u := by
      simp [Finset.sum_range_succ,polynomial,mul_pow,Complex.I_sq] <;> ring
    rw [he,hnorm] at H
    norm_num at H
    linarith [pow_nonneg (abs_nonneg u) 3]
  · have h1 : 1 ≤ |u| := by linarith
    have h2 : |u| ≤ |u|^2 := by nlinarith [mul_nonneg (abs_nonneg u) (sub_nonneg.mpr h1)]
    have h3 : |u|^2 ≤ |u|^3 := by nlinarith [mul_nonneg (sq_nonneg |u|) (sub_nonneg.mpr h1)]
    have B : ‖polynomial u‖ ≤ 1 + |u| + |u|^2/2 := by
      unfold polynomial
      calc
        _ ≤ (‖(1:ℂ)‖ + ‖Complex.I*(u:ℂ)‖) + ‖((u^2:ℝ):ℂ)/2‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ = _ := by simp
    calc
      _ ≤ ‖Complex.exp (Complex.I*u)‖+‖polynomial u‖ := norm_sub_le _ _
      _ ≤ 4*|u|^3 := by rw [Complex.norm_exp_I_mul_ofReal]; linarith

def size (p x : ℝ) := |power p 1 x - shape p| +
    |power p (powerRatio p) x - gammaMoment (shape p) (powerRatio p)|

theorem size_nonnegative (p x : ℝ) : 0 ≤ size p x := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem projection_bound (p : ℝ) (z : ℂ) (x : ℝ) : |projection p z.re z.im x| ≤ ‖z‖*size p x := by
  unfold projection size
  rw [mul_add]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (abs_nonneg _))

theorem power_lp {p : ℝ} (hp : 0 < p) {r : ℝ} (hr : 0 ≤ r) :
    MemLp (power p r) 3 (reference p) := by
  have hm : Measurable (power p r) := by unfold power; fun_prop
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by norm_num)).mp
  refine (power_integrable hp (r:=r*3) (by positivity)).congr ?_
  filter_upwards [positive_ae p] with x hx
  simp only [power,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx _)]
  norm_num
  rw [←mul_assoc, Real.rpow_mul hx.le]; norm_num

theorem size_integrable {p : ℝ} (hp : 1 < p) :
    Integrable (fun x => (size p x)^3) (reference p) := by
  have hp0 : 0<p := by linarith
  let _ := reference_probability hp0
  have A := (power_lp hp0 (r:=1) (by norm_num)).sub (memLp_const (shape p))
  have B := (power_lp hp0 (beta_pos hp).le).sub (memLp_const (gammaMoment (shape p) (powerRatio p)))
  have M : MemLp (size p) 3 (reference p) := A.norm.add B.norm
  have H := M.integrable_norm_pow (p:=3) (by decide)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (size_nonnegative _ _)] using H

theorem uniform_remainder {p : ℝ} (hp : 1<p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ‖centered p z - (1 - ((quadratic p z.re z.im : ℝ) : ℂ)/2)‖ ≤ C*‖z‖^3 := by
  have hp0 : 0<p := by linarith
  let _ := reference_probability hp0
  let M := ∫ x, (size p x)^3 ∂reference p
  have M0 : 0 ≤ M := integral_nonneg fun x => pow_nonneg (size_nonnegative _ _) _
  refine ⟨4*M+1,by linarith,?_⟩
  intro z
  let L := projection p z.re z.im
  have Lm : Measurable L := by unfold L projection power; fun_prop
  have lpA := (power_lp hp0 (r:=1) (by norm_num)).sub (memLp_const (shape p))
  have lpB := (power_lp hp0 (beta_pos hp).le).sub (memLp_const (gammaMoment (shape p) (powerRatio p)))
  have lp : MemLp L 3 (reference p) := (lpA.const_smul z.re).add (lpB.const_smul z.im)
  have Li : Integrable L (reference p) := lp.integrable (by norm_num)
  have L2 : Integrable (fun x => (L x)^2) (reference p) := by
    have H := (lp.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 3)).integrable_norm_pow (p:=2) (by decide)
    simpa only [Real.norm_eq_abs,sq_abs] using H
  have I1 : Integrable (fun x => Complex.I*(L x : ℂ)) (reference p) := Li.ofReal.const_mul _
  have I2 : Integrable (fun x => ((L x ^ 2 : ℝ):ℂ)/2) (reference p) := L2.ofReal.div_const _
  have Ib : Integrable (fun x => polynomial (L x)) (reference p) :=
    ((integrable_const (1:ℂ)).add I1).sub I2
  have Ia : Integrable (fun x => Complex.exp (Complex.I*(L x : ℂ))) (reference p) := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
    filter_upwards with x; simp
  obtain ⟨hm,hv⟩ := projection_moments hp z.re z.im
  have Ie : (∫ x, polynomial (L x) ∂reference p) = 1 - ((quadratic p z.re z.im : ℝ):ℂ)/2 := by
    unfold polynomial
    have IS : Integrable (fun x => 1 + Complex.I*(L x : ℂ)) (reference p) := (integrable_const (1:ℂ)).add I1
    rw [integral_sub IS I2,integral_add (integrable_const _) I1,
      integral_const, integral_const_mul, integral_div, integral_complex_ofReal (f:=L), integral_complex_ofReal (f:=fun x => (L x)^2)]
    simp [L,hm,hv]
  rw [centered_expectation hp0,←Ie,←integral_sub Ia Ib]
  have BI := (size_integrable hp).const_mul (4*‖z‖^3)
  calc
    _ ≤ ∫ x, ‖Complex.exp (Complex.I*(L x : ℂ)) - polynomial (L x)‖ ∂reference p :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, (4*‖z‖^3)*(size p x)^3 ∂reference p := by
      apply integral_mono (Ia.sub Ib).norm BI
      intro x
      have H := pow_le_pow_left₀ (abs_nonneg _) (projection_bound p z x) 3
      rw [mul_pow] at H
      exact (remainder _).trans (by dsimp [L]; linarith)
    _ ≤ _ := by rw [integral_const_mul]; change _*M ≤ _; nlinarith [pow_nonneg (norm_nonneg z) 3]

end
end DensityTaylor
end

section
open MeasureTheory Set Filter Real Complex ProbabilityTheory
open scoped Topology
open DensityProjection DensityPoint DensityTaylor
namespace DensityEnvelope
noncomputable section

def Q (p : ℝ) (z : ℂ) := quadratic p z.re z.im

theorem Q_scale (p r : ℝ) (z : ℂ) : Q p (r • z) = r^2*Q p z := by
  simp only [Q,quadratic,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  ring

theorem coercive {p : ℝ} (hp : 1<p) (hne : p≠2) :
    ∃ c : ℝ, 0<c ∧ ∀ z : ℂ, c*‖z‖^2 ≤ Q p z := by
  have hc : Continuous (Q p) := by unfold Q quadratic; fun_prop
  obtain ⟨c,hc0,hc'⟩ := (isCompact_sphere (0:ℂ) 1).exists_forall_le' hc.continuousOn
    (a:=0) (by
      intro z hz
      apply quadratic_positive hp hne
      by_contra! h
      have : z = 0 := Complex.ext (by simp [h]) (by simp [h])
      simp [this] at hz)
  refine ⟨c,hc0,fun z => ?_⟩
  by_cases hz : z=0
  · simp [hz,Q,quadratic]
  have hn : 0<‖z‖ := norm_pos_iff.mpr hz
  have hm : ‖z‖⁻¹ • z ∈ Metric.sphere (0:ℂ) 1 := by
    simp [hn.ne']
  have H := hc' _ hm
  rw [Q_scale] at H
  field_simp [hn.ne'] at H
  linarith

theorem local_bound {p : ℝ} (hp : 1<p) (hne : p≠2) :
    ∃ c δ : ℝ, 0<c ∧ 0<δ ∧ ∀ z : ℂ, ‖z‖ ≤ δ →
      ‖centered p z‖ ≤ Real.exp (-c*‖z‖^2) := by
  obtain ⟨C,hC,H⟩ := uniform_remainder hp
  obtain ⟨a,ha,B⟩ := coercive hp hne
  have qc : Continuous (Q p) := by unfold Q quadratic; fun_prop
  have q0 : Q p 0 = 0 := by simp [Q,quadratic]
  have small : ∀ᶠ z : ℂ in 𝓝 0, Q p z < 2 :=
    qc.continuousAt.eventually_lt_const (by rw [q0]; norm_num)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp small
  let δ := min (r/2) (a/(4*C))
  have hd : 0<δ := lt_min (by positivity) (by positivity)
  refine ⟨a/4,δ,by positivity,hd,?_⟩
  intro z hz
  have hrz : ‖z‖<r := by have := (min_le_left (r/2) (a/(4*C))); dsimp [δ] at hz; linarith
  have hq := hball (a:=z) (by simpa [Metric.mem_ball] using hrz)
  change Q p z < 2 at hq
  have hz' := (le_div_iff₀ (by positivity : 0<4*C)).mp (hz.trans (min_le_right ..))
  have hcub : C*‖z‖^3 ≤ a*‖z‖^2/4 := by
    nlinarith [mul_le_mul_of_nonneg_right hz' (sq_nonneg ‖z‖)]
  have hnorm : ‖(1:ℂ) - ((Q p z:ℝ):ℂ)/2‖ = 1-Q p z/2 := by
    have eq : (1:ℂ) - ((Q p z:ℝ):ℂ)/2 = ((1-Q p z/2 : ℝ):ℂ) := by push_cast; rfl
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have Bt := B z
  have Ht := H z
  change ‖centered p z - (1-(Q p z:ℂ)/2)‖ ≤ _ at Ht
  have D := norm_le_norm_sub_add (centered p z) (1-(Q p z:ℂ)/2)
  rw [hnorm] at D
  exact le_trans (by linarith : ‖centered p z‖ ≤ -(a/4)*‖z‖^2+1) (Real.add_one_le_exp _)

theorem gaussian_integrable {c : ℝ} (hc : 0<c) :
    Integrable (fun z : ℂ => Real.exp (-c*‖z‖^2)) := by
  have H := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b:=(c:ℂ)) (by simpa using hc)
      (0:ℂ) (0:ℂ)).norm
  simpa [Complex.norm_exp,←Complex.ofReal_pow] using H

theorem scaled_envelope {p : ℝ} (hp : 1<p) (hne : p≠2) :
    ∃ δ c : ℝ, 0<δ ∧ 0<c ∧ Integrable (fun z : ℂ => Real.exp (-c*‖z‖^2)) ∧
      ∀ d : ℕ, 0<d → ∀ z : ℂ, ‖(Real.sqrt d)⁻¹ • z‖ ≤ δ →
        ‖DensityLocalLimit.scaled (centered p) d z‖ ≤ Real.exp (-c*‖z‖^2) := by
  obtain ⟨c,δ,hc,hd,B⟩ := local_bound hp hne
  refine ⟨δ,c,hd,hc,gaussian_integrable hc,?_⟩
  intro d hd' z hz
  have hn : 0<(d:ℝ) := by exact_mod_cast hd'
  have hs : 0<Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr hn
  have h := pow_le_pow_left₀ (norm_nonneg _) (B _ hz) d
  rw [←Real.exp_nat_mul] at h
  have eqn : (d:ℝ)*(-c*‖(Real.sqrt d)⁻¹ • z‖^2) = -c*‖z‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),mul_pow,inv_pow,Real.sq_sqrt hn.le]
    field_simp
  rw [eqn] at h
  simpa only [DensityLocalLimit.scaled,norm_pow] using h

end
end DensityEnvelope
end

section
open MeasureTheory Set Real
open scoped Interval
open DensityOscillation
namespace DensityCurvature
noncomputable section

/-- A short interval can contain the points with small first derivative. -/
theorem discard_slow {a b h K : ℝ} (hab : a≤b) (hh : 0<h) (hK : 0<K)
    {phase slope curvature : ℝ → ℝ}
    (hp : ∀ x ∈ Icc a b, HasDerivAt phase (slope x) x)
    (hs : ∀ x ∈ Icc a b, HasDerivAt slope (curvature x) x)
    (hc : ContinuousOn curvature (Icc a b))
    (sgn : (∀ x ∈ Icc a b, 0 ≤ curvature x) ∨ (∀ x ∈ Icc a b, curvature x ≤ 0))
    (diam : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |slope x|<K → |slope y|<K → |x-y| < 2*h) :
    ‖∫ x in a..b, wave phase x‖ ≤ 8/K+4*h := by
  have pc : ContinuousOn phase (Icc a b) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
  have wc : ContinuousOn (wave phase) (Icc a b) := by
    unfold wave; exact Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn pc).mul continuousOn_const)
  have sub {l r : ℝ} (hl : a≤l) (hr : r≤b) (hlr : l≤r) : [[l,r]] ⊆ Icc a b := by
    rw [uIcc_of_le hlr]; exact Icc_subset_Icc hl hr
  have bound {l r : ℝ} (hl : a≤l) (hr : r≤b) (hlr : l≤r)
      (good : l<r → ∀ x ∈ Icc l r, K ≤ |slope x|) :
      ‖∫ x in l..r, wave phase x‖ ≤ 4/K := by
    rcases hlr.eq_or_lt with e|hlt
    · simp [e]; positivity
    have sub' := sub hl hr hlr
    have G (x) (hx : x ∈ [[l,r]]) := good hlt x (by rwa [←uIcc_of_le hlr])
    have S := sgn.imp (fun f x hx => f x (sub' hx)) (fun f x hx => f x (sub' hx))
    have H := first_derivative_bound hlr (fun x hx => hp x (sub' hx)) (fun x hx => hs x (sub' hx))
      (hc.mono sub') (fun x hx => abs_pos.mp (hK.trans_le (G x hx))) S
      (K:=K⁻¹) (fun x hx => by rw [abs_inv]; exact inv_anti₀ hK (G x hx))
    simpa [div_eq_mul_inv] using H
  by_cases good : ∀ x ∈ Icc a b, K ≤ |slope x|
  · have B := bound (le_refl a) (le_refl b) hab (fun _ => good)
    exact B.trans (by rw [show 8/K=4/K+4/K by ring]; linarith [show 0 < 4/K by positivity])
  push Not at good
  obtain ⟨u,hu,hbad⟩ := good
  let l := max a (u-2*h)
  let r := min b (u+2*h)
  have hal : a≤l := le_max_left ..; have hrb : r≤b := min_le_left .. 
  have hlu : l≤u := max_le hu.1 (by linarith); have hur : u≤r := le_min hu.2 (by linarith)
  have hlr := hlu.trans hur
  have BL := bound (le_refl a) (hlu.trans hu.2) hal (by
    intro hlt x hx
    have e : l=u-2*h := max_eq_right (by dsimp [l] at hlt; grind)
    by_contra! hn
    have D := diam x ⟨hx.1,hx.2.trans (hlu.trans hu.2)⟩ u hu hn hbad
    rw [abs_of_nonpos (by linarith [hx.2])] at D
    linarith [hx.2])
  have BR := bound (hu.1.trans hur) (le_refl b) hrb (by
    intro hlt x hx
    have e : r=u+2*h := min_eq_right (by dsimp [r] at hlt; grind)
    by_contra! hn
    have D := diam x ⟨(hu.1.trans hur).trans hx.1,hx.2⟩ u hu hn hbad
    rw [abs_of_nonneg (by linarith [hx.1])] at D
    linarith [hx.1])
  have BM : ‖∫ x in l..r, wave phase x‖ ≤ r-l := by
    simpa [abs_of_nonneg (sub_nonneg.mpr hlr)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a:=l) (b:=r) (f:=wave phase) (C:=1)
        (fun x _ => (Complex.norm_exp_ofReal_mul_I _).le))
  have length : r-l ≤ 4*h := by
    have L : u-2*h ≤ l := le_max_right ..
    have R : r ≤ u+2*h := min_le_right ..
    linarith
  have Ii {v w : ℝ} (hv : a≤v) (hw : w≤b) (hvw : v≤w) : IntervalIntegrable (wave phase) volume v w := (wc.mono (sub hv hw hvw)).intervalIntegrable
  rw [←intervalIntegral.integral_add_adjacent_intervals (Ii (le_refl _) (hlu.trans hu.2) hal)
      (Ii hal (le_refl _) (hlr.trans hrb)),
    ←intervalIntegral.integral_add_adjacent_intervals (Ii hal hrb hlr) (Ii (hu.1.trans hur) (le_refl _) hrb)]
  apply (norm_add_le _ _).trans
  rw [show 8/K=4/K+4/K by ring]
  linarith [norm_add_le (∫ x in l..r, wave phase x) (∫ x in r..b, wave phase x)]

theorem difference_lower {a b : ℝ} {slope curvature : ℝ → ℝ} {k : ℝ}
    (hs : ∀ x ∈ Icc a b, HasDerivAt slope (curvature x) x)
    (hl : ∀ x ∈ Icc a b, k ≤ |curvature x|) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, k*|x-y| ≤ |slope x - slope y| := by
  have H {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x<y) :
      k*(y-x) ≤ |slope y-slope x| := by
    have sub := Icc_subset_Icc hx.1 hy.2
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope slope curvature hxy
      (fun v hv => (hs v (sub hv)).continuousAt.continuousWithinAt)
      (fun v hv => hs v (sub (Ioo_subset_Icc_self hv)))
    have H := hl c (sub (Ioo_subset_Icc_self hc))
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hxy),le_div_iff₀ (sub_pos.mpr hxy)] at H
    exact H
  intro x hx y hy
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_sub_comm x y,abs_sub_comm (slope x),abs_of_pos (sub_pos.mpr h)]; exact H hx hy h
  · simp
  · rw [abs_of_pos (sub_pos.mpr h)]; exact H hy hx h

end
end DensityCurvature
end

section
open MeasureTheory Set Real
open scoped Interval
open DensityOscillation DensityCurvature
namespace DensityGammaPhase
noncomputable section

def phase (b s t x : ℝ) := s*x+t*x^b
def slope (b s t x : ℝ) := s+t*b*x^(b-1)
def curvature (b t x : ℝ) := t*b*(b-1)*x^(b-2)
def factor (b : ℝ) := min (1/2) (b*|b-1|/(2*(1+b)))

theorem factor_pos {b : ℝ} (hb : 0<b) (hb1 : b≠1) : 0<factor b :=
  lt_min (by norm_num) (div_pos (mul_pos hb (abs_pos.mpr (sub_ne_zero.mpr hb1))) (by positivity))

theorem phase_deriv {x : ℝ} (hx : 0<x) (b s t : ℝ) : HasDerivAt (phase b s t) (slope b s t x) x := by
  unfold phase slope
  convert! (((hasDerivAt_id x).const_mul s).add ((Real.hasDerivAt_rpow_const (p:=b) (Or.inl hx.ne')).const_mul t)) using 1
  simp; ring

theorem slope_deriv {x : ℝ} (hx : 0<x) (b s t : ℝ) : HasDerivAt (slope b s t) (curvature b t x) x := by
  unfold slope curvature
  convert! (((Real.hasDerivAt_rpow_const (p:=b-1) (Or.inl hx.ne')).const_mul (t*b)).const_add s) using 1
  rw [show b-1-1=b-2 by ring]; ring

theorem middle_powers {b h x : ℝ} (hb : 0<b) (hb2 : b<2) (hh : 0<h) (h1 : h≤1)
    (hx : h≤x) (hx' : x≤h⁻¹) :
    x^(b-1) ≤ h⁻¹ ∧ h^2 ≤ x^(b-2) := by
  have xp := hh.trans_le hx
  by_cases x1 : x≤1
  · constructor
    · calc
        _ ≤ x^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge xp x1 (by linarith)
        _ ≤ _ := by rw [Real.rpow_neg_one]; exact inv_anti₀ hh hx
    · exact (pow_le_one₀ hh.le h1).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos xp x1 (by linarith))
  · have x1' : 1≤x := le_of_not_ge x1
    constructor
    · exact (Real.rpow_le_rpow_of_exponent_le (z:=1) x1' (by linarith)).trans (by simpa using hx')
    · have H := Real.rpow_le_rpow_of_exponent_le (y:=(-2:ℝ)) (z:=b-2) x1' (by linarith)
      apply le_trans _ H
      rw [Real.rpow_neg xp.le]; norm_num
      have hsmall : h ≤ x⁻¹ := (le_inv_comm₀ hh xp).mpr hx'
      simpa [inv_pow] using pow_le_pow_left₀ hh.le hsmall 2

/-- Uniform first- or second-derivative estimate on every subinterval of [h,1/h]. -/
theorem unweighted {b h s t l u : ℝ} (hb : 0<b) (hb1 : b≠1) (hb2 : b<2)
    (hh : 0<h) (h1 : h≤1) (freq : 1 ≤ max |s| |t| * h^5)
    (hl : h≤l) (hlu : l≤u) (hu : u≤h⁻¹) :
    ‖∫ x in l..u, wave (phase b s t) x‖ ≤ (8/factor b+4)*h := by
  let R := max |s| |t|
  let c := factor b
  let k := c*R*h^3
  let K := k*h
  have c0 : 0<c := factor_pos hb hb1
  have R0 : 0<R := by
    by_contra! hR
    have := mul_nonpos_of_nonpos_of_nonneg hR (pow_nonneg hh.le 5)
    change 1≤R*h^5 at freq
    linarith
  have k0 : 0<k := by dsimp [k]; positivity
  have K0 : 0<K := mul_pos k0 hh
  have Hx {x : ℝ} (hx : x ∈ Icc l u) := middle_powers hb hb2 hh h1 (hl.trans hx.1) (hx.2.trans hu)
  have xp {x : ℝ} (hx : x ∈ Icc l u) := hh.trans_le (hl.trans hx.1)
  have der (x : ℝ) (hx : x ∈ Icc l u) := slope_deriv (xp hx) b s t
  have C : ContinuousOn (curvature b t) (Icc l u) := by
    intro x hx
    exact (continuousAt_const.mul (Real.hasDerivAt_rpow_const (p:=b-2) (Or.inl (xp hx).ne')).continuousAt).continuousWithinAt
  have sign : (∀ x ∈ Icc l u, 0≤curvature b t x) ∨ (∀ x ∈ Icc l u, curvature b t x≤0) := by
    rcases le_total 0 (t*b*(b-1)) with H|H
    · exact Or.inl fun x hx => mul_nonneg H (Real.rpow_pos_of_pos (xp hx) _).le
    · exact Or.inr fun x hx => mul_nonpos_of_nonpos_of_nonneg H (Real.rpow_pos_of_pos (xp hx) _).le
  have diam : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, |slope b s t x|<K → |slope b s t y|<K → |x-y|<2*h := by
    by_cases small : |t| ≤ R*h/(2*(1+b))
    · have sm := (le_div_iff₀ (by positivity : 0<2*(1+b))).mp small
      have th : |t|<R := by
        have v := mul_le_of_le_one_right R0.le h1
        nlinarith [mul_nonneg (abs_nonneg t) hb.le]
      have e : R=|s| := by dsimp [R] at *; grind
      have KH : K ≤ R/2 := by
        have ch : c≤1/2 := min_le_left ..
        have KK : K=c*R*h^4 := by dsimp [K,k]; ring
        rw [KK]
        exact (mul_le_of_le_one_right (mul_nonneg c0.le R0.le) (pow_le_one₀ hh.le h1)).trans
          (by nlinarith [mul_le_mul_of_nonneg_right ch R0.le])
      intro x hx y hy hbad _
      have HX : |t*b*x^(b-1)| ≤ R/2 := by
        rw [abs_mul,abs_mul,abs_of_nonneg hb.le,abs_of_pos (Real.rpow_pos_of_pos (xp hx) _)]
        apply (mul_le_mul_of_nonneg_left (Hx hx).1 (mul_nonneg (abs_nonneg _) hb.le)).trans
        rw [←div_eq_mul_inv,div_le_iff₀ hh]
        nlinarith [abs_nonneg t]
      have A : |s| ≤ |slope b s t x| + |t*b*x^(b-1)| := by
        simpa only [slope,add_sub_cancel_right] using abs_sub (slope b s t x) (t*b*x^(b-1))
      linarith
    · have sm := (div_lt_iff₀ (by positivity : 0<2*(1+b))).mp (lt_of_not_ge small)
      have cb : c*(2*(1+b)) ≤ b*|b-1| := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
      have ck : c*(R*h) ≤ |t| * b * |b-1| := by
        nlinarith [mul_le_mul_of_nonneg_left sm.le c0.le, mul_le_mul_of_nonneg_left cb (abs_nonneg t)]
      have B (x : ℝ) (hx : x ∈ Icc l u) : k≤|curvature b t x| := by
        simp only [curvature,abs_mul,abs_of_pos hb,abs_of_pos (Real.rpow_pos_of_pos (xp hx) _)]
        calc
          k = (c*(R*h))*h^2 := by dsimp [k]; ring
          _ ≤ _ := mul_le_mul ck (Hx hx).2 (sq_nonneg _) (by positivity)
      intro x hx y hy X Y
      have v := difference_lower der B x hx y hy
      have w := abs_sub (slope b s t x) (slope b s t y)
      by_contra! bad
      have M := mul_le_mul_of_nonneg_left bad k0.le
      dsimp [K] at X Y; nlinarith
  have main := discard_slow hlu hh K0 (fun x hx => phase_deriv (xp hx) b s t) der C sign diam
  apply main.trans
  have hK : c ≤ K*h := by
    dsimp [K,k]; change 1≤R*h^5 at freq
    nlinarith [mul_le_mul_of_nonneg_left freq c0.le]
  have F : 8/K ≤ (8/c)*h := by
    rw [div_le_iff₀ K0]; field_simp [c0.ne']; nlinarith
  linarith

end
end DensityGammaPhase
end

section
open MeasureTheory Set Real
open scoped Interval Topology
namespace DensityWeight
noncomputable section

/-- Integration by parts transfers a uniform primitive bound through a positive decreasing weight. -/
theorem weighted_primitive {a b B : ℝ} (hab : a≤b) {w dw : ℝ→ℝ} {v : ℝ→ℂ}
    (hv : Continuous v) (hd : ∀ x ∈ [[a,b]], HasDerivAt w (dw x) x)
    (hi : IntervalIntegrable dw volume a b)
    (hn : ∀ x ∈ [[a,b]], dw x ≤ 0) (wb : 0≤ w b)
    (bound : ∀ x ∈ Icc a b, ‖∫ u in a..x, v u‖ ≤ B) :
    ‖∫ x in a..b, (w x:ℂ)*v x‖ ≤ B*w a := by
  let F := fun x => ∫ u in a..x, v u
  have dF (x : ℝ) : HasDerivAt F (v x) x :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  have Fcont : Continuous F := continuous_iff_continuousAt.mpr fun x => (dF x).continuousAt
  have hic : IntervalIntegrable (fun x => (dw x:ℂ)) volume a b := ⟨hi.1.ofReal,hi.2.ofReal⟩
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x hx => (hd x hx).ofReal_comp)
    (fun x _ => dF x) hic (hv.intervalIntegrable a b)
  have realI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have B0 : 0≤B := (norm_nonneg _).trans (bound a ⟨le_rfl,hab⟩)
  have err : ‖∫ x in a..b, (dw x:ℂ)*F x‖ ≤ (w a-w b)*B := by
    apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
    calc
      _ ≤ ∫ x in a..b, (-dw x)*B := by
        apply intervalIntegral.integral_mono_on hab
          (hic.mul_continuousOn Fcont.continuousOn).norm
          (hi.neg.mul_const _) 
        intro x hx
        have hn' := hn x (by rwa [uIcc_of_le hab])
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hn']
        exact mul_le_mul_of_nonneg_left (bound _ hx) (neg_nonneg.mpr hn')
      _ = _ := by rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_neg,realI]; ring
  have Fb := bound b ⟨hab,le_rfl⟩
  have Fa : F a=0 := by simp [F]
  rw [ibp,Fa,mul_zero,sub_zero]
  have N := norm_sub_le ((w b:ℂ)*F b) (∫ x in a..b, (dw x:ℂ)*F x)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg wb] at N
  change ‖F b‖ ≤ B at Fb
  nlinarith [mul_le_mul_of_nonneg_left Fb wb]

def weight (a x : ℝ) := x^(a-1)*Real.exp (-x)
def derivative (a x : ℝ) := (a-1)*x^(a-2)*Real.exp (-x) - weight a x

theorem weight_deriv {x : ℝ} (hx : 0<x) (a : ℝ) :
    HasDerivAt (weight a) (derivative a x) x := by
  unfold weight derivative
  convert! (Real.hasDerivAt_rpow_const (p:=a-1) (Or.inl hx.ne')).mul (hasDerivAt_id x).neg.exp using 1
  rw [show a-1-1=a-2 by ring]; simp [weight]; ring

theorem weight_mono {a x : ℝ} (ha : a ≤ 1) (hx : 0<x) : derivative a x ≤ 0 := by
  unfold derivative weight
  have H := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (Real.rpow_pos_of_pos hx (a-2)).le
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg H (Real.exp_pos _).le).trans
    (mul_nonneg (Real.rpow_pos_of_pos hx _).le (Real.exp_pos _).le))

end
end DensityWeight
end

section
open MeasureTheory Set Real
open scoped Interval
open DensityOscillation DensityGammaPhase DensityWeight DensityProjection DensityPoint DensityGamma OMA.S_mo_294247
namespace DensityDecay
noncomputable section

def integrand (a b s t x : ℝ) := (weight a x:ℂ)*wave (phase b s t) x

theorem representation {p : ℝ} (hp : 0<p) (s t : ℝ) :
    stepTransform p s t = ((shape p/normalizer p : ℝ):ℂ) *
      ∫ x in Ioi (0:ℝ), integrand (shape p) (powerRatio p) s t x := by
  let a := shape p
  let g := fun x : ℝ => Complex.exp (-(x^p : ℝ) + Complex.I * ((s*(x^p)+t*x^(2*p-2) : ℝ):ℂ))
  have ha : 0<a := one_div_pos.mpr hp
  change (normalizer p:ℂ)⁻¹ * (∫ x in Ioi (0:ℝ), g x) = _
  rw [← integral_comp_rpow_Ioi_of_pos (g:=g) ha, ←integral_const_mul, ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_Ioi] with x hx
  have xp : 0<x := hx
  have X : (x^a)^p=x := by rw [←Real.rpow_mul xp.le,show a*p=1 by dsimp [a,shape]; field_simp,Real.rpow_one]
  have Y : (x^a)^(2*p-2)=x^(powerRatio p) := by
    rw [←Real.rpow_mul xp.le]; congr 1; dsimp [a,shape,powerRatio]; field_simp
  simp only [g,X,Y,Complex.real_smul,integrand,weight,phase,wave,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.exp_add,Complex.ofReal_add]
  dsimp [a] at *
  rw [mul_comm Complex.I]
  ring

theorem global_bound {a b h s t : ℝ} (ha : 0<a) (ha1 : a≤1) (hb : 0<b) (hb1 : b≠1) (hb2 : b<2)
    (hh : 0<h) (h1 : h≤1) (freq : 1 ≤ max |s| |t| * h^5) :
    ‖∫ x in Ioi (0:ℝ), integrand a b s t x‖ ≤ (1/a+(8/factor b+4)+1)*h^a := by
  let f := integrand a b s t
  let v := wave (phase b s t)
  let A := 8/factor b+4
  have a0 : 0≤A := by dsimp [A]; have := factor_pos hb hb1; positivity
  have vcont : Continuous v := by unfold v wave phase; fun_prop (disch := first | exact hb.le | positivity)
  have fn {x : ℝ} (hx : 0≤x) : ‖f x‖=weight a x := by
    dsimp [f,integrand]
    rw [norm_mul,show ‖wave (phase b s t) x‖=1 from Complex.norm_exp_ofReal_mul_I _,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤weight a x from mul_nonneg (Real.rpow_nonneg hx _) (Real.exp_pos _).le)]
  have wi : IntegrableOn (weight a) (Ioi 0) := by
    unfold weight
    simpa only [mul_comm] using Real.GammaIntegral_convergent ha
  have fi : IntegrableOn f (Ioi 0) := by
    apply wi.mono' (by unfold f integrand weight wave phase; fun_prop)
    filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_Ioi] with x hx
    exact (fn (le_of_lt hx)).le
  have hl1 : 1≤h⁻¹ := (one_le_inv₀ hh).mpr h1
  have hl := h1.trans hl1
  have fh := fi.mono_set (Ioi_subset_Ioi hh.le)
  have fr := fh.mono_set (Ioi_subset_Ioi hl)
  have left : ‖∫ x in (0:ℝ)..h, f x‖ ≤ h^a/a := by
    apply (intervalIntegral.norm_integral_le_integral_norm hh.le).trans
    have fInt : IntervalIntegrable f volume 0 h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mpr
      (fi.mono_set Ioc_subset_Ioi_self)
    calc
      _ ≤ ∫ x in (0:ℝ)..h, x^(a-1) := by
        apply intervalIntegral.integral_mono_on hh.le fInt.norm (intervalIntegral.intervalIntegrable_rpow' (by linarith))
        intro x hx; rw [fn hx.1]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1 _) (Real.exp_le_one_iff.mpr (by linarith [hx.1]))
      _ = _ := by rw [integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow ha.ne',sub_zero]
  have right : ‖∫ x in Ioi h⁻¹, f x‖ ≤ h^a := by
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ x in Ioi h⁻¹, Real.exp (-x) := by
        apply integral_mono_ae fr.norm (integrableOn_exp_neg_Ioi _)
        filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_Ioi] with x hx
        have xp : 1≤x := hl1.trans (le_of_lt hx)
        rw [fn (by linarith)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          (Real.rpow_le_one_of_one_le_of_nonpos xp (by linarith))
      _ ≤ h := by
        rw [integral_exp_neg_Ioi,Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) hh]
        linarith [Real.add_one_le_exp h⁻¹]
      _ ≤ h^a := by simpa using Real.rpow_le_rpow_of_exponent_ge hh h1 ha1
  have mid : ‖∫ x in h..h⁻¹, f x‖ ≤ A*h^a := by
    have xp (x) (hx : x ∈ [[h,h⁻¹]]) : 0<x := by rw [uIcc_of_le hl] at hx; exact hh.trans_le hx.1
    have dc : ContinuousOn (derivative a) [[h,h⁻¹]] := by
      intro x hx
      have rc := (Real.hasDerivAt_rpow_const (p:=a-2) (Or.inl (xp x hx).ne')).continuousAt
      exact (((continuousAt_const.mul rc).mul continuousAt_id.neg.rexp).sub
        (weight_deriv (xp x hx) a).continuousAt).continuousWithinAt
    have H := weighted_primitive hl vcont (fun x hx => weight_deriv (xp x hx) a) dc.intervalIntegrable
      (fun x hx => weight_mono ha1 (xp x hx))
      (mul_nonneg (Real.rpow_pos_of_pos (inv_pos.mpr hh) _).le (Real.exp_pos _).le)
      (B:=A*h) (fun x hx => unweighted hb hb1 hb2 hh h1 freq (le_refl _) hx.1 hx.2)
    apply H.trans
    have R : h^a = h^(a-1)*h := by rw [←Real.rpow_add_one hh.ne']; congr 1; ring
    rw [R]
    have W : weight a h ≤ h^(a-1) := mul_le_of_le_one_right (Real.rpow_nonneg hh.le _)
      (Real.exp_le_one_iff.mpr (by linarith))
    nlinarith [mul_le_mul_of_nonneg_left W (mul_nonneg a0 hh.le)]
  change ‖∫ x in Ioi (0:ℝ), f x‖ ≤ _
  rw [←intervalIntegral.integral_interval_add_Ioi fi fh,←intervalIntegral.integral_interval_add_Ioi fh fr]
  apply (norm_add_le _ _).trans
  change _ ≤ (1/a+A+1)*h^a
  rw [div_eq_mul_inv] at left
  rw [one_div]
  nlinarith [norm_add_le (∫ x in h..h⁻¹, f x) (∫ x in Ioi h⁻¹, f x)]

end
end DensityDecay
end

section
open MeasureTheory Real Complex Set Filter
open scoped Topology ENNReal
open DensityGamma DensityProjection DensityPoint DensityDecay DensityGammaPhase OMA.S_mo_294247
namespace DensitySpectrum
noncomputable section

def pair (p x : ℝ) : ℂ := ⟨power p 1 x-shape p, power p (powerRatio p) x-gammaMoment (shape p) (powerRatio p)⟩
theorem pair_measurable (p : ℝ) : Measurable (pair p) := by
  apply Complex.measurableEquivRealProd.symm.measurable.comp (f:=fun x => (power p 1 x-shape p,power p (powerRatio p) x-gammaMoment (shape p) (powerRatio p)))
  unfold power; fun_prop

theorem as_charFun {p : ℝ} (hp : 0<p) : centered p = charFun ((reference p).map (pair p)) := by
  funext z
  rw [centered_expectation hp,charFun_apply,integral_map (pair_measurable p).aemeasurable (by fun_prop)]
  apply integral_congr_ae; filter_upwards with x
  have dot : inner ℝ (pair p x) z = projection p z.re z.im x := by
    change (z * (starRingEnd ℂ) (pair p x)).re = _
    simp [Complex.mul_re,pair,projection]; ring
  rw [dot,mul_comm Complex.I]

theorem continuous_centered {p : ℝ} (hp : 0<p) : Continuous (centered p) := by
  let _ := reference_probability hp
  rw [as_charFun hp]; exact continuous_charFun

theorem at_most_one {p : ℝ} (hp : 0<p) (z : ℂ) : ‖centered p z‖ ≤ 1 := by
  let _ := reference_probability hp
  let _ := Measure.isProbabilityMeasure_map (μ:=reference p) (pair_measurable p).aemeasurable
  rw [as_charFun hp]; exact norm_charFun_le_one _

theorem polynomial_decay {p : ℝ} (hp : 1<p) (hne : p≠2) :
    ∃ C : ℝ, 0<C ∧ ∀ z : ℂ, ‖centered p z‖ ≤ C*(1+‖z‖)^(-(shape p/5)) := by
  let a := shape p
  let b := powerRatio p
  let η := a/5
  have hp0 : 0<p := by linarith
  have ha : 0<a := one_div_pos.mpr hp0
  have ha1 : a≤1 := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp.le).trans_eq (by norm_num)
  have hb : 0<b := beta_pos hp
  have Hη : 0<η := by dsimp [η]; positivity
  have hb2 : b<2 := by dsimp [b,powerRatio]; have := div_pos (by norm_num : (0:ℝ)<2) hp0; linarith
  have hb1 : b≠1 := by intro he; dsimp [b,powerRatio] at he; field_simp at he; exact hne (by linarith)
  let B := (a/normalizer p)*(1/a+(8/factor b+4)+1)
  have normpos : 0<normalizer p := Real.Gamma_pos_of_pos (by positivity)
  have Bpos : 0<B := by dsimp [B]; have := factor_pos hb hb1; positivity
  let C := (B+1)*(3:ℝ)^η
  have Cpos : 0<C := by dsimp [C]; positivity
  refine ⟨C,Cpos,fun z => ?_⟩
  let N := 1+‖z‖
  let X := N/3
  have Npos : 0<N := by dsimp [N]; positivity
  have Xpos : 0<X := by dsimp [X]; positivity
  have identity : X^(-η) = (3:ℝ)^η * N^(-η) := by
    dsimp [X]; rw [Real.div_rpow Npos.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤3),div_inv_eq_mul]; ring
  change ‖centered p z‖ ≤ C*N^(-η)
  have tail : ‖centered p z‖ ≤ (B+1)*X^(-η) := by
    by_cases hx : X≤1
    · have hpow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos Xpos hx (neg_nonpos.mpr Hη.le)
      exact (at_most_one hp0 z).trans (by nlinarith [mul_nonneg Bpos.le (Real.rpow_pos_of_pos Xpos (-η)).le])
    · have hx1 := le_of_not_ge hx
      let h := X^(-(1/5:ℝ))
      have hh : 0<h := Real.rpow_pos_of_pos Xpos _
      have h1 : h≤1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
      have hf : h^5 = X⁻¹ := by
        rw [show h^5 = h^(5:ℝ) by norm_num]
        dsimp [h]; rw [←Real.rpow_mul Xpos.le]; norm_num [Real.rpow_neg_one]
      have xbound : X ≤ max |z.re| |z.im| := by
        have H := Complex.norm_le_abs_re_add_abs_im z
        have hR := le_max_left |z.re| |z.im|
        have hR' := le_max_right |z.re| |z.im|
        dsimp [X,N] at hx1 ⊢; linarith
      have freq : 1 ≤ max |z.re| |z.im| * h^5 := by
        rw [hf,←div_eq_mul_inv,one_le_div Xpos]; exact xbound
      have hg := global_bound ha ha1 hb hb1 hb2 hh h1 freq
      have hpow : h^a=X^(-η) := by dsimp [h,η]; rw [←Real.rpow_mul Xpos.le]; congr 1; ring
      rw [hpow] at hg
      have n : ‖centerPhase p z‖=1 := by unfold centerPhase; simp [Complex.norm_exp,Complex.mul_re]
      rw [centered,norm_mul,n,one_mul,representation hp0,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (div_pos ha normpos)]
      change (a/normalizer p)*_ ≤ _
      have hm := mul_le_mul_of_nonneg_left hg (div_pos ha normpos).le
      dsimp [B]; nlinarith [Real.rpow_pos_of_pos Xpos (-η)]
  rw [identity] at tail
  simpa [C,mul_assoc] using tail

theorem integrable_power {p : ℝ} (hp : 1<p) (hne : p≠2) :
    ∃ k : ℕ, Integrable (fun z : ℂ => ‖centered p z‖^k) := by
  have hp0 : 0<p := by linarith
  have ha : 0<shape p := one_div_pos.mpr hp0
  let η := shape p/5
  have he : 0<η := by dsimp [η]; positivity
  obtain ⟨C,hC,H⟩ := polynomial_decay hp hne
  obtain ⟨k,hk⟩ := exists_nat_gt (3/η)
  have h3 := (div_lt_iff₀ he).mp hk
  have I : Integrable (fun z : ℂ => (1+‖z‖)^(-(3:ℝ))) := by
    apply integrable_one_add_norm; norm_num
  refine ⟨k,(I.const_mul (C^k)).mono' ((continuous_centered hp0).norm.pow k).aestronglyMeasurable ?_⟩
  filter_upwards with z
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have U := pow_le_pow_left₀ (norm_nonneg _) (H z) k
  rw [mul_pow] at U
  apply U.trans; apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC.le _)
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by change -η*(k:ℝ) ≤ -3; linarith)

end
end DensitySpectrum
end

section
open Set Filter MeasureTheory Real Complex FourierTransform
open scoped Topology ComplexConjugate
open DensityGamma DensityProjection DensityPoint DensityEnvelope DensitySpectrum OMA.S_mo_294247
namespace DensityFrequencyLimit
noncomputable section

theorem large_frequencies {p : ℝ} (hp : 1<p) (hne : p≠2) :
    ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖centered p z‖ < 1/2 := by
  obtain ⟨C,_,H⟩ := polynomial_decay hp hne
  have he : 0<shape p/5 := by unfold shape; positivity
  have T := (tendsto_rpow_neg_atTop he).const_mul C
  have E : ∀ᶠ x : ℝ in atTop, C*x^(-(shape p/5)) < 1/2 :=
    T.eventually_lt_const (by norm_num)
  obtain ⟨R,hR⟩ := eventually_atTop.mp E
  exact ⟨R,fun z hz => (H z).trans_lt (hR _ (by linarith))⟩

private theorem unit_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ→ℂ}
    (hi : Integrable g μ) (hn : ∀ x, ‖g x‖=1) {m : ℂ}
    (hm : (∫ x, g x ∂μ) = m) (h1 : ‖m‖=1) : ∀ᵐ x ∂μ, g x=m := by
  let f := fun x => ‖g x-m‖^2
  have F (x) : f x=2-2*(g x*conj m).re := by
    unfold f; rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,hn,h1]; ring
  have hR : Integrable (fun x => (g x*conj m).re) μ := (hi.mul_const (conj m)).re
  have fi : Integrable f μ := by
    rw [funext F]; exact (integrable_const _).sub (hR.const_mul 2)
  have h2 : (m*conj m).re = 1 := by rw [Complex.mul_conj]; simp [Complex.normSq_eq_norm_sq,h1]
  have f0 : (∫ x, f x ∂μ)=0 := by
    simp_rw [F]
    rw [integral_sub (integrable_const (2:ℝ)) (hR.const_mul 2),integral_const_mul]
    have r : (∫ x, (g x*conj m).re ∂μ) = (∫ x, g x*conj m ∂μ).re := integral_re (hi.mul_const (conj m))
    rw [r,integral_mul_const,hm,h2]
    simp
  have Z := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun x => sq_nonneg ‖g x-m‖) fi).mp f0
  filter_upwards [Z] with x hx
  change ‖g x-m‖^2=0 at hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (g x-m)]))

theorem strict {p : ℝ} (hp : 1<p) (hne : p≠2) {z : ℂ} (hz : z≠0) : ‖centered p z‖<1 := by
  have hp0 : 0<p := by linarith
  let _ := reference_probability hp0
  let g := fun x => Complex.exp (Complex.I*(projection p z.re z.im x:ℂ))
  have gn (x) : ‖g x‖=1 := Complex.norm_exp_I_mul_ofReal _
  have gi : Integrable g (reference p) := (integrable_const (1:ℝ)).mono'
    (by unfold g projection power; fun_prop) (ae_of_all _ fun x => (gn x).le)
  by_contra! h
  have h1 := (at_most_one hp0 z).antisymm h
  have G := unit_mean gi gn (centered_expectation hp0 z).symm h1
  have mult (n : ℕ) : centered p ((n:ℝ) • z) = centered p z ^ n := by
    rw [centered_expectation hp0]
    calc
      _ = ∫ _ : ℝ, centered p z^n ∂reference p := by
        apply integral_congr_ae; filter_upwards [G] with x hx
        rw [←hx]
        simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
          Complex.natCast_re,Complex.natCast_im,mul_zero,zero_mul,sub_zero,add_zero,projection_scale,g,Complex.ofReal_mul,Complex.ofReal_natCast,←Complex.exp_nat_mul]
        congr 1; ring
      _ = _ := by simp
  obtain ⟨R,hR⟩ := large_frequencies hp hne
  have hn := norm_pos_iff.mpr hz
  obtain ⟨n,hn'⟩ := exists_nat_gt (R/‖z‖)
  have lt := (div_lt_iff₀ hn).mp hn'
  have A := hR ((n:ℝ) • z) (by simpa [norm_smul] using lt.le)
  rw [mult,norm_pow,h1,one_pow] at A
  norm_num at A

theorem spectral_gap {p δ : ℝ} (hp : 1<p) (hne : p≠2) (hδ : 0<δ) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∀ z : ℂ, δ<‖z‖ → ‖centered p z‖ ≤ ρ := by
  obtain ⟨R,hR⟩ := large_frequencies hp hne
  let K := Metric.closedBall (0:ℂ) R \ Metric.ball 0 δ
  have Kc : IsCompact K := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have H : ∀ z ∈ K, -1 < -‖centered p z‖ := by
    intro z hz
    have nz : z≠0 := by intro h; subst z; exact hz.2 (Metric.mem_ball_self hδ)
    linarith [strict hp hne nz]
  obtain ⟨c,hc,B⟩ := Kc.exists_forall_le' (continuous_centered (show 0<p by linarith)).norm.neg.continuousOn H
  refine ⟨max (1/2) (-c),lt_of_lt_of_le (by norm_num) (le_max_left ..),max_lt (by norm_num) (by linarith),?_⟩
  intro z hz
  by_cases h : R ≤ ‖z‖
  · exact (hR z h).le.trans (le_max_left ..)
  · have hm : z ∈ K := ⟨by simpa [Metric.mem_closedBall] using (le_of_not_ge h),
                          by simpa [Metric.mem_ball] using hz.le⟩
    have Bz : c≤ -‖centered p z‖ := B z hm
    exact (show ‖centered p z‖ ≤ -c by linarith).trans (le_max_right ..)

def gaussian (p : ℝ) (z : ℂ) := Complex.exp (-(Q p z:ℂ)/2)

theorem gaussian_L1 {p : ℝ} (hp : 1<p) (hne : p≠2) : Integrable (gaussian p) := by
  obtain ⟨c,hc,B⟩ := coercive hp hne
  have M : Measurable (gaussian p) := by unfold gaussian Q quadratic; fun_prop
  apply (gaussian_integrable (half_pos hc)).mono' M.aestronglyMeasurable
  filter_upwards with z
  simp only [gaussian,Complex.norm_exp,neg_div, Complex.neg_re,Complex.div_ofNat_re,Complex.ofReal_re]
  apply Real.exp_le_exp.mpr; linarith [B z]

theorem integral_convergence {p : ℝ} (hp : 1<p) (hne : p≠2) :
    Tendsto (fun d => ∫ z : ℂ, ‖DensityLocalLimit.scaled (centered p) d z-gaussian p z‖) atTop (𝓝 0) ∧
    ∀ᶠ d in atTop, Integrable (DensityLocalLimit.scaled (centered p) d) := by
  obtain ⟨δ,c,hδ,hc,hi,E⟩ := scaled_envelope hp hne
  obtain ⟨ρ,hρ,hρ',G⟩ := spectral_gap hp hne hδ
  obtain ⟨k,hk⟩ := integrable_power hp hne
  apply DensityLocalLimit.integral_limit (continuous_centered (by linarith : 0<p))
    (by unfold gaussian Q quadratic; fun_prop) (gaussian_L1 hp hne) hk hδ hρ hρ' G hi E
    (fun _ => (Real.exp_pos _).le) (pointwise hp hne)

theorem uniform_limit {p : ℝ} (hp : 1<p) (hne : p≠2) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ d : ℕ in atTop, ∀ x : ℂ,
      ‖𝓕 (DensityLocalLimit.scaled (centered p) d) x - 𝓕 (gaussian p) x‖ < ε := by
  obtain ⟨h,i⟩ := integral_convergence hp hne
  exact DensityLocalLimit.uniform_fourier (gaussian_L1 hp hne) i h

end
end DensityFrequencyLimit
end

section
open Real Complex MeasureTheory FourierTransform Set
open scoped Topology
open DensityFrequencyLimit DensityEnvelope DensityProjection OMA.S_mo_294247
namespace DensityGaussianSlice
noncomputable section

def leftover (p : ℝ) :=
  let a := shape p
  let b := powerRatio p
  let m := gammaMoment a b
  gammaMoment a (2*b) - m^2 - (b*m)^2/a

def tilt (p : ℝ) := powerRatio p * gammaMoment (shape p) (powerRatio p)/shape p

theorem leftover_eq {p : ℝ} (hp : 0<p) :
    leftover p = (shape p)^(2*powerRatio p)*residualVariance (shape p) (powerRatio p) := by
  unfold leftover residualVariance
  have h : (shape p)^(2*powerRatio p) ≠ 0 := (Real.rpow_pos_of_pos (one_div_pos.mpr hp) _).ne'
  change _ = (shape p)^(2*powerRatio p)*(_/(shape p)^(2*powerRatio p))
  field_simp [h]

theorem decompose {p : ℝ} (hp : 0<p) (s t : ℝ) :
    quadratic p s t = shape p*(s+tilt p*t)^2+leftover p*t^2 := by
  have ha : shape p ≠ 0 := (one_div_pos.mpr hp).ne'
  unfold quadratic tilt leftover; field_simp [ha]; ring

def osc (v u x : ℝ) : ℂ := Complex.exp (-(v:ℂ)/2*(x:ℂ)^2 + (-Complex.I*(u:ℂ))*(x:ℂ))
theorem gaussian_one {v : ℝ} (hv : 0<v) (u : ℝ) :
    (∫ x : ℝ, osc v u x) = ((Real.sqrt (2*Real.pi/v)*Real.exp (-(u^2)/(2*v)):ℝ):ℂ) := by
  have H := integral_cexp_quadratic (b:=-(v:ℂ)/2) (by simp; linarith) (-Complex.I*(u:ℂ)) 0
  simp only [add_zero,zero_sub] at H
  rw [show (∫ x : ℝ, osc v u x) = _ from H]
  have vp : (2*Real.pi/v:ℝ) ≥ 0 := by positivity
  have poweq : (Real.pi / -(-(v:ℂ)/2))^(1/2:ℂ) = ((Real.sqrt (2*Real.pi/v):ℝ):ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow vp]
    push_cast; congr 1; ring
  rw [poweq,Complex.ofReal_mul,Complex.ofReal_exp]
  congr 2
  push_cast
  rw [mul_pow,neg_sq,Complex.I_sq]
  field_simp; ring

def line (u : ℝ) : ℂ := ⟨0,u/(2*Real.pi)⟩
private abbrev e := Complex.measurableEquivRealProd
theorem gaussian_slice {p : ℝ} (hp : 1<p) (hne : p≠2) (u : ℝ) :
    𝓕 (gaussian p) (line u) =
    ((Real.sqrt (2*Real.pi/shape p)*Real.sqrt (2*Real.pi/leftover p)*
       Real.exp (-(u^2)/(2*leftover p)) : ℝ):ℂ) := by
  have hp0 : 0<p := by linarith
  have ha : 0<shape p := one_div_pos.mpr hp0
  have hv : 0<leftover p := by
    rw [leftover_eq hp0]
    exact mul_pos (Real.rpow_pos_of_pos ha _) (DensityVariance.registered_variance hp hne)
  let f := fun z : ℂ => Complex.exp (((-2*Real.pi*inner ℝ z (line u):ℝ):ℂ)*Complex.I)*gaussian p z
  let g := fun z : ℝ×ℝ => osc (shape p) 0 (z.1+tilt p*z.2) * osc (leftover p) u z.2
  have eqn (z : ℂ) : f z = g (e z) := by
    have dot : inner ℝ z (line u) = z.im*(u/(2*Real.pi)) := by
      change ((line u)*(starRingEnd ℂ) z).re = _; simp [line,Complex.mul_re]; ring
    have phi : -2*Real.pi*inner ℝ z (line u) = -u*z.im := by rw [dot]; field_simp
    change Complex.exp _*Complex.exp (-(Q p z:ℂ)/2) =
      osc (shape p) 0 (z.re+tilt p*z.im)*osc (leftover p) u z.im
    rw [phi]
    unfold Q osc
    rw [decompose hp0,←Complex.exp_add,←Complex.exp_add]
    congr 1; push_cast; ring
  have fi : Integrable f := by
    refine (gaussian_L1 hp hne).norm.mono' (by unfold f gaussian Q quadratic; fun_prop) ?_
    filter_upwards with z
    dsimp only [f]; rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have gi : Integrable g (volume.prod volume) := by
    apply (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb e.measurableEmbedding).1
    exact fi.congr (ae_of_all _ eqn)
  have one (t : ℝ) : (∫ s : ℝ, g (s,t)) =
      (Real.sqrt (2*Real.pi/shape p):ℂ)*osc (leftover p) u t := by
    dsimp only [g]
    rw [integral_mul_const,integral_add_right_eq_self (f:=osc (shape p) 0),gaussian_one ha]
    simp
  calc
    _ = ∫ z : ℂ, f z := by rw [Real.fourier_eq']; rfl
    _ = ∫ z : ℂ, g (e z) := integral_congr_ae (ae_of_all _ eqn)
    _ = ∫ z : ℝ×ℝ, g z := Complex.volume_preserving_equiv_real_prod.integral_comp' (f:=e) g
    _ = ∫ t : ℝ, ∫ s : ℝ, g (s,t) := integral_prod_symm g gi
    _ = _ := by simp_rw [one]; rw [integral_const_mul,gaussian_one hv,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul]; ring

end
end DensityGaussianSlice
end

section
open Set MeasureTheory Real
open scoped ENNReal
open OMA.S_mo_294247 DensityScaling DensityTilt DensityGamma DensitySpectrum DensityPoint
namespace DensityTiltAC
noncomputable section

theorem cone_ac {p : ℝ} (hp : 1<p) (hne : p≠2) {d : ℕ} (hd : 2≤d) :
    cone p d ≪ volume := by
  have hp0 : 0<p := by linarith
  have jac := DensityExistence.joint_absolutelyContinuous p hp hne d hd
  have strip_ac : (cone p d).restrict strip ≪ volume := by
    rw [←strip_law p hp0]; exact (Measure.restrict_le_self.absolutelyContinuous).trans jac
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_
  let T := fun n : ℕ => s ∩ {z : ℝ×ℝ | z.1 < (n:ℝ)+1}
  have cover : s ⊆ ⋃ n, T n := by
    intro z hz; obtain ⟨n,hn⟩ := exists_nat_gt z.1
    exact mem_iUnion.mpr ⟨n,hz,by dsimp; linarith⟩
  apply measure_mono_null cover
  apply measure_iUnion_null
  intro n
  have hT : MeasurableSet (T n) := hs.inter (measurableSet_lt measurable_fst measurable_const)
  have TN : volume (T n) = 0 := measure_mono_null inter_subset_left hzero
  let r := ((n:ℝ)+1)^(1/p)
  have hr : 0<r := Real.rpow_pos_of_pos (by positivity) _
  have er : r^p=(n:ℝ)+1 := by
    dsimp [r]; rw [←Real.rpow_mul (by positivity),show 1/p*p=1 by field_simp,Real.rpow_one]
  have hm : Measurable (dilate p r) := by unfold dilate; fun_prop
  let F := dilate p r
  have hpre : F ⁻¹' T n ⊆ strip := by
    intro z h; change z.1<1
    have hz : r^p*z.1<(n:ℝ)+1 := h.2
    rw [←er] at hz; exact (mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hr _)).mp (by simpa using hz)
  have pnull : volume (F ⁻¹' T n)=0 := by
    have h1 := Real.rpow_pos_of_pos hr p
    have h2 := Real.rpow_pos_of_pos hr (2*p-2)
    rw [←Measure.map_apply hm hT]
    change ((volume.prod volume).map (Prod.map (fun x : ℝ => r^p • x)
      (fun x : ℝ => r^(2*p-2) • x))) (T n)=0
    rw [←Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),Measure.map_addHaar_smul _ h1.ne',
      Measure.map_addHaar_smul _ h2.ne',Measure.prod_smul_left,Measure.prod_smul_right,Measure.smul_apply,Measure.smul_apply]
    change _ * (_ * volume (T n)) = 0
    rw [TN]; simp
  have m0 := strip_ac pnull
  rw [Measure.restrict_apply (hm hT),inter_eq_self_of_subset_left hpre] at m0
  rw [←Measure.map_apply hm hT,cone_scale p d r hr,Measure.smul_apply] at m0
  exact (mul_eq_zero.mp m0).resolve_left (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))

theorem gamma_ac {p : ℝ} (hp : 1<p) (hne : p≠2) {d : ℕ} (hd : 2≤d) :
    gammaPair p d ≪ volume := (withDensity_absolutelyContinuous _ _).trans (cone_ac hp hne hd)

theorem probability {p : ℝ} (hp : 0<p) (d : ℕ) : IsProbabilityMeasure (gammaPair p d) := by
  have T := joint_transform p hp d 0 0
  have h0 : stepTransform p 0 0 = 1 := by
    have H := congrFun (as_charFun hp) 0
    let _ := DensityProjection.reference_probability hp
    let _ := Measure.isProbabilityMeasure_map (μ:=DensityProjection.reference p) (pair_measurable p).aemeasurable
    simpa [centered,centerPhase] using H
  simp [h0] at T
  constructor
  simpa [measureReal_def,ENNReal.toReal_eq_one_iff] using T

end
end DensityTiltAC
end

section
open MeasureTheory FourierTransform Real Complex
open scoped ENNReal RealInnerProductSpace
open DensityGamma DensityPoint DensityLocalLimit DensityTilt DensityGaussianSlice OMA.S_mo_294247
namespace DensityReturn
noncomputable section
private abbrev e := Complex.measurableEquivRealProd
def C := 2*Real.pi
def rate (d : ℕ) := C*Real.sqrt d
def dens (p : ℝ) (d : ℕ) (z : ℝ×ℝ) := ((gammaPair p d).rnDeriv volume z).toReal
def raw (p : ℝ) (d : ℕ) (z : ℂ) : ℂ := dens p d (e z)
def H (p : ℝ) (d : ℕ) (u : ℝ×ℝ) := ((𝓕 (𝓕⁻ (raw p d))) (e.symm u)).re

theorem dot (w z : ℂ) : inner ℝ w z = w.re*z.re+w.im*z.im := by
  change (z * (starRingEnd ℂ) w).re = _
  simp [Complex.mul_re]; ring

theorem raw_integrable {p : ℝ} (hp : 0<p) (d : ℕ) : Integrable (raw p d) := by
  let _ := DensityTiltAC.probability hp d
  have h : Integrable (dens p d) := by
    change Integrable (fun x : ℝ × ℝ => ((gammaPair p d).rnDeriv volume x).toReal)
    simpa only [integrableOn_univ] using (Measure.integrableOn_toReal_rnDeriv (ν := (volume : Measure (ℝ × ℝ))) (measure_ne_top (gammaPair p d) (Set.univ)))
  exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb e.measurableEmbedding).2 h.ofReal

theorem char_eq {p : ℝ} (hp : 1<p) (hne : p≠2) {d : ℕ} (hd : 2≤d) (z : ℂ) :
    (𝓕⁻ (raw p d)) z = stepTransform p (C*z.re) (C*z.im)^d := by
  have hp0 : 0<p := by linarith
  let _ := DensityTiltAC.probability hp0 d
  let g := fun u : ℝ×ℝ => Complex.exp (Complex.I * (((C*z.re)*u.1+(C*z.im)*u.2 : ℝ):ℂ))
  have hid : (∫ u, g u ∂gammaPair p d) = stepTransform p (C*z.re) (C*z.im)^d := joint_transform p hp0 d _ _
  rw [←hid,← Measure.withDensity_rnDeriv_eq (gammaPair p d) volume (DensityTiltAC.gamma_ac hp hne hd),
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _) g]
  rw [←Complex.volume_preserving_equiv_real_prod.integral_comp' (f:=e),Real.fourierInv_eq']
  apply integral_congr_ae; filter_upwards with w
  simp only [Complex.real_smul,smul_eq_mul,raw,dens,g,dot,Complex.measurableEquivRealProd_apply,
    Complex.ofReal_add,Complex.ofReal_mul]
  rw [mul_comm (Complex.exp _)]; congr 2; push_cast; unfold C; push_cast; ring

theorem scaled_value {p : ℝ} {d : ℕ} (hd : 0<d) (z : ℂ) :
    scaled (centered p) d (rate d • z) =
    (centerPhase p (C • z) * stepTransform p (C*z.re) (C*z.im))^d := by
  have hr : 0<Real.sqrt (d:ℝ) := by positivity
  unfold scaled; rw [←mul_smul,show (Real.sqrt (d:ℝ))⁻¹*rate d=C by unfold rate; field_simp]
  simp [centered,Complex.real_smul,Complex.mul_re,Complex.mul_im]

theorem raw_transform_integrable {p : ℝ} (hp : 1<p) (hne : p≠2) {d : ℕ} (hd : 2≤d)
    (hi : Integrable (scaled (centered p) d)) : Integrable (𝓕⁻ (raw p d)) := by
  have hd0 : 0<d := by omega
  have hr : 0<rate d := by unfold rate C; positivity
  have fi := (hi.comp_smul (E:=ℂ) hr.ne').norm
  have hc : Continuous (𝓕⁻ (raw p d)) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (show Continuous (fun w : ℂ × ℂ => -inner ℝ w.1 w.2) from continuous_inner.neg)
      (raw_integrable (by linarith) d)
  apply fi.mono' hc.aestronglyMeasurable
  filter_upwards with z
  simp only [scaled_value hd0,char_eq hp hne hd,norm_pow,norm_mul]
  have hn : ‖centerPhase p (C • z)‖=1 := by unfold centerPhase; simp [Complex.norm_exp,Complex.mul_re]
  simp only [hn,one_mul,le_refl]

theorem valid {p : ℝ} (hp : 1<p) (hne : p≠2) {d : ℕ} (hd : 2≤d)
    (hi : Integrable (scaled (centered p) d)) :
    Continuous (H p d) ∧ (∀ z, 0≤ H p d z) ∧
      gammaPair p d = volume.withDensity (fun z => ENNReal.ofReal (H p d z)) := by
  have hp0 : 0<p := by linarith
  let _ := DensityTiltAC.probability hp0 d
  have hi' := raw_transform_integrable hp hne hd hi
  have hc : Continuous (𝓕 (𝓕⁻ (raw p d))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hi'
  have Hcont : Continuous (H p d) := Complex.continuous_re.comp (hc.comp Complex.equivRealProdCLM.symm.continuous)
  have ae : H p d =ᵐ[volume] dens p d := by
    have h := (Complex.volume_preserving_equiv_real_prod.symm).quasiMeasurePreserving.ae
      (DensityInversion.inversion_ae (raw_integrable hp0 d) hi')
    filter_upwards [h] with u hu
    unfold H; rw [hu]; simp [raw,e]
  have hau : (fun z : ℝ×ℝ => max (H p d z) 0) =ᵐ[volume] H p d := by
    filter_upwards [ae] with u hu; simp [hu,dens]
  have hn := Measure.eq_of_ae_eq hau (Hcont.max continuous_const) Hcont
  refine ⟨Hcont,fun u => max_eq_left_iff.mp (congrFun hn u),?_⟩
  calc
    _ = volume.withDensity ((gammaPair p d).rnDeriv volume) := (Measure.withDensity_rnDeriv_eq _ _ (DensityTiltAC.gamma_ac hp hne hd)).symm
    _ = _ := by
      apply withDensity_congr_ae
      filter_upwards [ae,Measure.rnDeriv_ne_top (gammaPair p d) volume] with u hu hz
      rw [hu]; exact (ENNReal.ofReal_toReal hz).symm

theorem slice_value {p : ℝ} (hp : 1<p) (hne : p≠2) {d : ℕ} (hd : 2≤d) (u : ℝ) :
    (d:ℝ)*H p d ((d:ℝ)*shape p,(d:ℝ)*gammaMoment (shape p) (powerRatio p)+Real.sqrt d*u) =
    (𝓕 (scaled (centered p) d) (line u)).re / C^2 := by
  let z : ℂ := ⟨(d:ℝ)*shape p,(d:ℝ)*gammaMoment (shape p) (powerRatio p)+Real.sqrt d*u⟩
  let F := scaled (centered p) d
  let K := fun w : ℂ => Complex.exp (((-2*Real.pi*inner ℝ w (line u):ℝ):ℂ)*Complex.I) * F w
  have hdpos : 0<d := by omega
  have hr : 0<rate d := by unfold rate C; positivity
  have hk (w : ℂ) : Complex.exp (((-2*Real.pi*inner ℝ w z:ℝ):ℂ)*Complex.I)*(𝓕⁻ (raw p d)) w =
      K (rate d • w) := by
    dsimp only [K,F]; rw [scaled_value (by omega : 0<d),char_eq hp hne hd,mul_pow,←mul_assoc]
    apply congrArg (· * stepTransform p (C*w.re) (C*w.im)^d)
    unfold centerPhase
    rw [←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1
    simp only [dot,line,z,rate,C,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_zero,mul_zero,zero_add]
    push_cast
    field_simp; ring
  have he : (𝓕 (𝓕⁻ (raw p d))) z = (((rate d)^2)⁻¹:ℝ) • (𝓕 F (line u)) := by
    rw [Real.fourier_eq']; change (∫ w : ℂ, _) = _
    calc
      _ = ∫ w : ℂ, K (rate d • w) := integral_congr_ae (ae_of_all _ hk)
      _ = _ := by
        rw [Measure.integral_comp_smul_of_nonneg volume K (rate d) (hR:=hr.le)]
        simp only [Complex.finrank_real_complex]
        rw [Real.fourier_eq']; rfl
  change (d:ℝ)*((𝓕 (𝓕⁻ (raw p d))) z).re = _
  rw [he,Complex.smul_re]
  change (d:ℝ)*(((rate d)^2)⁻¹*((𝓕 F (line u)).re)) = _
  unfold rate; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hD : (d:ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
  field_simp [hD,F]; rfl

end
end DensityReturn
end

section
open Real Complex Filter MeasureTheory FourierTransform
open scoped Topology
open DensitySaddle DensityReturn DensityGaussianSlice DensityFrequencyLimit DensityLocalLimit DensityPoint
open OMA.S_mo_294247
namespace DensityFinish
noncomputable section

def pref (p : ℝ) (d : ℕ) := (shape p)^(powerRatio p) / k (shape p) d / C^2
def prefLim (p : ℝ) := (shape p)^(powerRatio p) * Real.sqrt (C*shape p) / C^2
def peak (p : ℝ) := Real.sqrt (C/shape p) * Real.sqrt (C/leftover p)
def G (p w : ℝ) := (𝓕 (gaussian p) (line ((shape p)^(powerRatio p)*w))).re

theorem pref_limit {p : ℝ} (hp : 0<p) : Tendsto (pref p) atTop (𝓝 (prefLim p)) := by
  have ha : 0<shape p := one_div_pos.mpr hp
  have H := DensityStirling.prefactor_limit (shape p) ha
  have pos : 0<Real.sqrt (C*shape p) := by unfold C; positivity
  have T := ((tendsto_const_nhds (x:=(shape p)^powerRatio p)).div H (inv_ne_zero pos.ne')).div_const (C^2)
  unfold pref
  simpa [prefLim,C,div_inv_eq_mul] using T

theorem scalar_limit {p : ℝ} (hp : 1<p) (hne : p≠2) (w : ℝ) :
    |G p w| ≤ peak p ∧
      prefLim p*G p w = gaussianDensity (residualVariance (shape p) (powerRatio p)) w := by
  let a := shape p
  let b := powerRatio p
  let A := a^b
  let V := residualVariance a b
  let v := leftover p
  have V0 : 0<V := DensityVariance.registered_variance hp hne
  have hp0 : 0<p := by linarith
  have a0 : 0<a := one_div_pos.mpr hp0
  have A0 : 0<A := Real.rpow_pos_of_pos a0 _
  have C0 : 0<C := by unfold C; positivity
  have ev : v=A^2*V := by
    rw [show v=leftover p from rfl,leftover_eq hp0]
    change a^(2*b)*V = (a^b)^2*V
    rw [two_mul,Real.rpow_add a0,pow_two]
  have v0 : 0<v := ev ▸ mul_pos (sq_pos_of_pos A0) V0
  have HG : G p w = peak p * Real.exp (-(w^2)/(2*V)) := by
    unfold G
    rw [gaussian_slice hp hne,Complex.ofReal_re]
    change _ * Real.exp (-((A*w)^2)/(2*v)) = _ * Real.exp (-(w^2)/(2*V))
    rw [ev,mul_pow]; field_simp [A0.ne']; rfl
  have peak0 : 0≤peak p := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [HG,abs_mul,abs_of_nonneg peak0,abs_of_pos (Real.exp_pos _)]
  constructor
  · exact mul_le_of_le_one_right peak0 (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  · have consts : prefLim p*peak p = (Real.sqrt (C*V))⁻¹ := by
      change (A*Real.sqrt (C*a)/C^2)*(Real.sqrt (C/a)*Real.sqrt (C/v)) = _
      rw [ev,Real.sqrt_div C0.le,Real.sqrt_div C0.le,Real.sqrt_mul C0.le,Real.sqrt_mul C0.le,
        Real.sqrt_mul (sq_nonneg A),Real.sqrt_sq A0.le]
      have H := Real.sq_sqrt C0.le
      have S := Real.sqrt_pos.mpr C0
      have Sa := Real.sqrt_pos.mpr a0
      have Sv := Real.sqrt_pos.mpr V0
      field_simp [S.ne',Sa.ne',Sv.ne',A0.ne',C0.ne']
      nlinarith [congrArg (fun y : ℝ => y^2) H]
    rw [←mul_assoc,consts]
    unfold gaussianDensity
    change _ = Real.exp (-(w^2)/(2*V)) / Real.sqrt (C*V)
    ring

theorem product_error {x X y Y B e : ℝ} (he : 0<e) (hB : 0≤B) (hX : |x|≤ |X|+1)
    (hx : |x-X| < e/(2*(B+1))) (hy : |y-Y| < e/(2*(|X|+1))) (hY : |Y|≤B) :
    |x*y-X*Y|<e := by
  have A := (lt_div_iff₀ (by positivity : 0<2*(B+1))).mp hx
  have D := (lt_div_iff₀ (by positivity : 0<2*(|X|+1))).mp hy
  rw [show x*y-X*Y=x*(y-Y)+(x-X)*Y by ring]
  apply (abs_add_le ..).trans_lt
  rw [abs_mul,abs_mul]
  nlinarith [mul_le_mul_of_nonneg_right hX (abs_nonneg (y-Y)),
    mul_le_mul_of_nonneg_left hY (abs_nonneg (x-X)),abs_nonneg (x-X)]

theorem local_limit {p : ℝ} (hp : 1<p) (hne : p≠2) : DensityAssembly.MeanSliceLimit p := by
  have hp0 : 0<p := by linarith
  obtain ⟨_,hi⟩ := integral_convergence hp hne
  obtain ⟨D,hD⟩ := eventually_atTop.mp hi
  refine ⟨max D 2,H p,fun d hd => valid hp hne ((le_max_right _ _).trans hd) (hD _ ((le_max_left _ _).trans hd)),?_⟩
  intro ε he
  have B : 0≤peak p := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have T := pref_limit hp0
  have Bnd : ∀ᶠ d : ℕ in atTop, |pref p d| < |prefLim p|+1 :=
    T.abs.eventually_lt_const (by linarith)
  have S := (Metric.tendsto_nhds.mp T) (ε/(2*(peak p+1))) (by positivity)
  have U := uniform_limit hp hne (ε/(2*(|prefLim p|+1))) (by positivity)
  apply eventually_atTop.mp
  filter_upwards [Bnd,S,U,eventually_ge_atTop (2:ℕ)] with d h1 h2 h3 hd
  intro w
  let u := (shape p)^(powerRatio p)*w
  let F := (𝓕 (scaled (centered p) d) (line u)).re
  have E : |F-G p w| < ε/(2*(|prefLim p|+1)) :=
    (Complex.abs_re_le_norm (_ - _)).trans_lt (h3 (line u))
  obtain ⟨gb,eq⟩ := scalar_limit hp hne w
  have P := product_error he B h1.le (by simpa [Real.dist_eq] using h2) E gb
  rw [slice_value hp hne hd,←eq]
  change |(_/k _ d)*(F/C^2)-_| < _
  have combine : ((shape p)^(powerRatio p)/k (shape p) d)*(F/C^2) = pref p d*F := by unfold pref; ring
  rw [combine]; exact P

end
end DensityFinish
theorem OMA.solution : type_of% @OMA.S_mo_294247.main :=
  DensityAssembly.original_of_mean_slice (fun _ hp hne => DensityFinish.local_limit hp hne)
end
