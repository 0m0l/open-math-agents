import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

open MeasureTheory Set OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
open scoped ENNReal
noncomputable section

namespace ConeMarginals

private abbrev Direction := ↥(Metric.sphere (0 : Vec) 1)
private abbrev Inputs := ((ℝ × ℝ) × Direction) × Vec

private def weight (m : ℕ) (f : Density) (E B : Field) (Z : ℝ → Phase)
    (t u : ℝ) (n : Direction) (p : Vec) : ℝ≥0∞ :=
  let q := fun p : Vec => Real.sqrt (1 + ‖p‖^2)
  let v := fun p => (q p)⁻¹ • p
  let dot := fun (g h : Vec) => ∑ i, g i * h i
  let y := (Z t).1 - (t-u) • n.1
  let d := 1 - dot n.1 (v p)
  let D := 1 - dot n.1 (v (Z t).2)
  let r := |f (u,y,p)| * ((t-u)*Real.sqrt D/q p)
  let x := (‖E (u,y) + cross n.1 (B (u,y))‖ + |dot n.1 (B (u,y))|) / d
  let w := ‖B (u,y)‖
  if m = 3 then
    if 4096*d ≤ D then 0 else ENNReal.ofReal (r * (x+w))
  else if m = 0 then ENNReal.ofReal (r * (x+w))
  else if 4096*d ≤ D then
    if m = 1 then ENNReal.ofReal (r*x) else ENNReal.ofReal (r*w)
  else 0

private theorem cross_cont : Continuous (fun x : Vec × Vec => cross x.1 x.2) := by
  unfold cross
  apply Continuous.comp (PiLp.continuous_toLp 2 _)
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem dot_cont : Continuous (fun x : Vec × Vec => ∑ i, x.1 i * x.2 i) := by
  fun_prop

set_option maxHeartbeats 1000000 in
private theorem joint (m : ℕ) (f : Density) (E B : Field) (Z : ℝ → Phase)
    (hf : Measurable f) (he : Measurable E) (hb : Measurable B) (hz : Measurable Z)
    (hm : m = 1 ∨ m = 2) :
    Measurable (fun z : Inputs => weight m f E B Z z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  let t := fun z : Inputs => z.1.1.1
  let u := fun z : Inputs => z.1.1.2
  let n := fun z : Inputs => z.1.2.val
  let p := fun z : Inputs => z.2
  let q := fun p : Vec => Real.sqrt (1 + ‖p‖^2)
  let v := fun p : Vec => (q p)⁻¹ • p
  let dot := fun g h : Vec => ∑ i, g i * h i
  have ht : Measurable t := by unfold t; fun_prop
  have hu : Measurable u := by unfold u; fun_prop
  have hn : Measurable n := by unfold n; fun_prop
  have hp : Measurable p := measurable_snd
  have hq : Measurable q := by unfold q; fun_prop
  have hv : Measurable v := hq.inv.smul measurable_id
  let y := fun z => (Z (t z)).1 - (t z-u z) • n z
  have hy : Measurable y := (hz.comp ht).fst.sub ((ht.sub hu).smul hn)
  have hB := hb.comp (hu.prodMk hy)
  have hE := he.comp (hu.prodMk hy)
  have hF := hf.comp (hu.prodMk (hy.prodMk hp))
  have hd : Measurable (fun z => 1 - dot (n z) (v (p z))) :=
    measurable_const.sub (dot_cont.measurable.comp (hn.prodMk (hv.comp hp)))
  have hD : Measurable (fun z => 1 - dot (n z) (v (Z (t z)).2)) :=
    measurable_const.sub (dot_cont.measurable.comp (hn.prodMk (hv.comp (hz.comp ht).snd)))
  have hr := hF.abs.mul (((ht.sub hu).mul hD.sqrt).div (hq.comp hp))
  have hg := (hE.add (cross_cont.measurable.comp (hn.prodMk hB))).norm.add
    (dot_cont.measurable.comp (hn.prodMk hB)).abs
  have hs := measurableSet_le ((measurable_const (a := (4096 : ℝ))).mul hd) hD
  rcases hm with rfl | rfl
  · simp only [weight, show (1 : ℕ) ≠ 3 by decide, one_ne_zero, if_false, if_true]
    exact Measurable.ite hs (hr.mul (hg.div hd)).ennreal_ofReal measurable_const
  · simp only [weight, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, if_false]
    exact Measurable.ite hs (hr.mul hB.norm).ennreal_ofReal measurable_const

private def overTime (G : ℝ × ℝ → ℝ≥0∞) (t : ℝ) :=
  ∫⁻ u in Ioo 0 t, G (t,u)

private theorem overTime_meas {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    Measurable (overTime G) := by
  let S := {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1}
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have h := (hG.indicator hs).lintegral_prod_right' (ν := volume)
  convert h using 1
  ext t
  exact (lintegral_indicator measurableSet_Ioo (fun u => G (t,u))).symm

private abbrev Cone := ℝ → ℝ → Direction → Vec → ℝ≥0∞
private def mass (k : Cone) (z : (ℝ × ℝ) × Direction) := ∫⁻ p, k z.1.1 z.1.2 z.2 p
private def angle (k : Cone) (z : ℝ × ℝ) :=
  ∫⁻ n, mass k (z,n) ∂(volume : Measure Vec).toSphere

private def Regular (k : Cone) (a b : ℝ) : Prop :=
  AEMeasurable (overTime (angle k)) (volume.restrict (Icc a b)) ∧
  ∀ᵐ t ∂volume.restrict (Icc a b),
    AEMeasurable (fun u => angle k (t,u)) (volume.restrict (Ioo 0 t)) ∧
    ∀ᵐ u ∂volume.restrict (Ioo 0 t),
      AEMeasurable (fun n => mass k ((t,u),n)) (volume : Measure Vec).toSphere ∧
      ∀ᵐ n ∂(volume : Measure Vec).toSphere, AEMeasurable (k t u n) volume

-- Only values in the triangular time region affect these four assertions.
private theorem restrict_cone (k K : Cone) (a b : ℝ)
    (hK : Measurable (fun z : Inputs => K z.1.1.1 z.1.1.2 z.1.2 z.2))
    (hEq : ∀ t ∈ Icc a b, ∀ u ∈ Ioo 0 t, K t u = k t u) :
    Regular k a b := by
  have hM : Measurable (mass K) := hK.lintegral_prod_right' (ν := volume)
  have hA : Measurable (angle K) :=
    hM.lintegral_prod_right' (ν := (volume : Measure Vec).toSphere)
  have hangle (t : ℝ) (ht : t ∈ Icc a b) (u : ℝ) (hu : u ∈ Ioo 0 t) :
      angle K (t,u) = angle k (t,u) := by
    simp only [angle, mass, hEq t ht u hu]
  constructor
  · refine (overTime_meas hA).aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    unfold overTime
    exact setLIntegral_congr_fun measurableSet_Ioo (fun u hu => hangle t ht u hu)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  constructor
  · have h : Measurable (fun u => angle K (t,u)) :=
      hA.comp ((measurable_const (a := t)).prodMk measurable_id)
    refine h.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hangle t ht u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  constructor
  · have h : Measurable (fun n => ∫⁻ p, K t u n p) :=
      hM.comp ((measurable_const (a := (t,u))).prodMk measurable_id)
    rw [hEq t ht u hu] at h
    exact h.aemeasurable
  refine Filter.Eventually.of_forall fun n => ?_
  have h : Measurable (K t u n) := hK.comp ((measurable_const (a := ((t,u),n))).prodMk measurable_id)
  rw [hEq t ht u hu] at h
  exact h.aemeasurable

end ConeMarginals
open ConeMarginals

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro f E B Z T a b ha hab hbt hf he hb hz m hm
  let c := fun t : ℝ => min T (max 0 t)
  have hc : Continuous c := by unfold c; fun_prop
  have hc' (t : ℝ) : c t ∈ Icc 0 T :=
    ⟨le_min ((ha.trans hab).trans hbt) (le_max_left _ _), min_le_left _ _⟩
  let F : Density := fun z => f (c z.1, z.2)
  let U : Field := fun z => E (c z.1, z.2)
  let V : Field := fun z => B (c z.1, z.2)
  let X := Z ∘ c
  have hK := joint m F U V X
    (hf.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd) (fun z => hc' z.1)).measurable
    (he.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd) (fun z => hc' z.1)).measurable
    (hb.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd) (fun z => hc' z.1)).measurable
    (hz.comp_continuous hc hc').measurable hm
  let K := weight m F U V X
  have hEq (t : ℝ) (ht : t ∈ Icc a b) (u : ℝ) (hu : u ∈ Ioo 0 t) :
      K t u = weight m f E B Z t u := by
    have ht' : t ∈ Icc 0 T := ⟨ha.trans ht.1, ht.2.trans hbt⟩
    have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht'.2⟩
    funext n p
    have et : c t = t := by simp [c, max_eq_right ht'.1, min_eq_right ht'.2]
    have eu : c u = u := by simp [c, max_eq_right hu'.1, min_eq_right hu'.2]
    simp only [K, weight, F, U, V, X, Function.comp_apply, et, eu]
  exact restrict_cone (weight m f E B Z) K a b hK hEq
