import OMAStatements.S_mo_496114
import Mathlib

namespace W219

open Filter Topology Set OMA.S_mo_496114
open scoped ContDiff Manifold

instance fact1 : Fact ((0:ℝ) < 1) := ⟨one_pos⟩

abbrev T := AddCircle (1:ℝ)
abbrev M := T × T
abbrev E1 := E 1

def H : ℝ × ℝ ≃ₜ E1 where
  toFun p := fun i => if i.2 then p.2 else p.1
  invFun f := (f (0, false), f (0, true))
  left_inv p := by simp
  right_inv f := by
    funext ⟨i, b⟩
    fin_cases i
    cases b <;> simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    rcases i with ⟨j, b⟩
    cases b <;> simp <;> fun_prop
  continuous_invFun := by fun_prop

noncomputable def ch (a b : ℝ) : OpenPartialHomeomorph M E1 :=
  ((AddCircle.openPartialHomeomorphCoe (1:ℝ) a).prod
    (AddCircle.openPartialHomeomorphCoe (1:ℝ) b)).symm.trans H.toOpenPartialHomeomorph

lemma ch_source (a b : ℝ) (q : M) : q ∈ (ch a b).source ↔ q.1 ≠ (a : T) ∧ q.2 ≠ (b : T) := by
  simp [ch]

lemma half_ne : ((1/2 : ℝ) : T) ≠ ((0:ℝ) : T) := by
  intro h
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)] at h
  · norm_num at h
  · constructor <;> norm_num
  · constructor <;> norm_num

noncomputable def ap (q : T) : ℝ := if q = ((0:ℝ) : T) then 1/2 else 0

lemma ap_ne (q : T) : q ≠ ((ap q : ℝ) : T) := by
  unfold ap
  split_ifs with h
  · rw [h]; exact half_ne.symm
  · exact h

noncomputable instance cs : ChartedSpace E1 M where
  atlas := range (fun ab : ℝ × ℝ => ch ab.1 ab.2)
  chartAt q := ch (ap q.1) (ap q.2)
  mem_chart_source q := (ch_source _ _ _).2 ⟨ap_ne _, ap_ne _⟩
  chart_mem_atlas q := ⟨(ap q.1, ap q.2), rfl⟩

def P (v : E1) : M := ((v (0, false) : T), (v (0, true) : T))

lemma continuous_P : Continuous P := by
  unfold P
  exact Continuous.prodMk ((AddCircle.continuous_mk' 1).comp (continuous_apply _))
    ((AddCircle.continuous_mk' 1).comp (continuous_apply _))

lemma key1 (a x : ℝ) (hx : (x : T) ≠ (a : T)) :
    ∃ c : ℝ, (fun y : ℝ => ((AddCircle.equivIco 1 a (y : T) : ℝ))) =ᶠ[𝓝 x] fun y => y + c := by
  have hm : ¬ x ≡ a [PMOD (1:ℝ)] := by
    rw [AddCommGroup.not_modEq_iff_ne_mod_zmultiples]; exact hx
  refine ⟨-(toIcoDiv one_pos a x : ℝ), ?_⟩
  filter_upwards [eventuallyEq_toIcoDiv_nhds one_pos a hm] with y hy
  simp [AddCircle.equivIco, QuotientAddGroup.equivIcoMod_coe, toIcoMod, hy]
  ring

lemma keyK (a b : ℝ) (w : E1) (hw : P w ∈ (ch a b).source) :
    ∃ c : E1, (fun v => ch a b (P v)) =ᶠ[𝓝 w] fun v => v + c := by
  rw [ch_source] at hw
  obtain ⟨c1, h1⟩ := key1 a (w (0, false)) hw.1
  obtain ⟨c2, h2⟩ := key1 b (w (0, true)) hw.2
  refine ⟨fun i => if i.2 then c2 else c1, ?_⟩
  have t1 := ((continuous_apply (0, false)).continuousAt (x := w)).tendsto.eventually h1
  have t2 := ((continuous_apply (0, true)).continuousAt (x := w)).tendsto.eventually h2
  filter_upwards [t1, t2] with v hv1 hv2
  funext ⟨j, bb⟩
  fin_cases j
  cases bb
  · simpa [ch, P, H] using hv1
  · simpa [ch, P, H] using hv2

lemma keyK2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph M E1) (he : e ∈ atlas E1 M)
    (A : F →L[ℝ] E1) (a0 : E1) (x : F) (hx : P (A x + a0) ∈ e.source) :
    HasFDerivAt (fun v => e (P (A v + a0))) A x ∧
      ContDiffAt ℝ ∞ (fun v => e (P (A v + a0))) x := by
  obtain ⟨⟨a, b⟩, rfl⟩ := he
  obtain ⟨c, hc⟩ := keyK a b _ hx
  have ht : Tendsto (fun v => A v + a0) (𝓝 x) (𝓝 (A x + a0)) :=
    ((A.continuous.add continuous_const).continuousAt).tendsto
  have hev : (fun v => (ch a b) (P (A v + a0))) =ᶠ[𝓝 x] fun v => A v + a0 + c :=
    ht.eventually hc
  constructor
  · exact ((A.hasFDerivAt.add_const a0).add_const c).congr_of_eventuallyEq hev
  · exact ((A.contDiff.add contDiff_const).add contDiff_const).contDiffAt.congr_of_eventuallyEq hev

lemma trans_ok : ∀ e ∈ atlas E1 M, ∀ e' ∈ atlas E1 M,
    IsSymplecticOn (fun x => e' (e.symm x)) (e.symm.trans e').source := by
  rintro e ⟨⟨a, b⟩, rfl⟩ e' he'
  have hP : ∀ x, (ch a b).symm x = P x := fun x => rfl
  have hf : (fun v => e' (P (ContinuousLinearMap.id ℝ E1 v + 0))) =
      (fun x => e' ((ch a b).symm x)) := by
    funext v
    simp only [ContinuousLinearMap.id_apply, add_zero]
    rfl
  have key : ∀ x ∈ ((ch a b).symm.trans e').source,
      HasFDerivAt (fun x => e' ((ch a b).symm x)) (ContinuousLinearMap.id ℝ E1) x ∧
      ContDiffAt ℝ ∞ (fun x => e' ((ch a b).symm x)) x := by
    intro x hx
    have hx' : P (ContinuousLinearMap.id ℝ E1 x + 0) ∈ e'.source := by
      simp only [ContinuousLinearMap.id_apply, add_zero]
      rw [← hP x]
      exact hx.2
    rw [← hf]
    exact keyK2 e' he' (ContinuousLinearMap.id ℝ E1) 0 x hx'
  refine ⟨fun x hx => (key x hx).2.contDiffWithinAt, fun x hx u v => ?_⟩
  rw [(key x hx).1.fderiv]
  rfl

noncomputable def SL (L : ℝ) : E1 →ₗ[ℝ] E1 where
  toFun v := fun i => if i.2 then v i / L else L * v i
  map_add' v w := by
    funext i
    split_ifs <;> simp [add_div, mul_add, *]
  map_smul' s v := by
    funext i
    split_ifs <;> simp [*] <;> ring

noncomputable def SLc (L : ℝ) : E1 →L[ℝ] E1 := LinearMap.toContinuousLinearMap (SL L)

lemma SLc_apply (L : ℝ) (v : E1) : SLc L v = fun i => if i.2 then v i / L else L * v i := rfl

lemma form_SL (L : ℝ) (hL : L ≠ 0) (u v : E1) : form (SLc L u) (SLc L v) = form u v := by
  simp only [form, SLc_apply, Fin.sum_univ_one, if_true]
  simp only [Bool.false_eq_true, if_false]
  field_simp

noncomputable def half : E1 := fun _ => 1/2

noncomputable def phi (r : ℝ) : E1 → M := fun v => P (SLc (1 / (3 * r)) v + half)

lemma sum_eq (v : E1) : ∑ j, v j ^ 2 = v (0, true) ^ 2 + v (0, false) ^ 2 := by
  simp [Fintype.sum_prod_type]

lemma coord {r : ℝ} (hr : 0 < r) {v : E1} (hv : v ∈ stdBall 1 r) (i : Fin 1 × Bool) :
    |v i| < r := by
  have h1 : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ j, v j ^ 2 < r ^ 2 := hv
  exact abs_lt_of_sq_lt_sq (by linarith) hr.le

lemma ball_ok (r : ℝ) (hr : 0 < r) (hr3 : r ≤ 1/3) : IsSymplecticBall r (phi r) := by
  have hL : (1 / (3 * r)) ≠ 0 := by positivity
  refine ⟨hr, ?_, ?_, fun e he => ⟨fun x hx =>
    (keyK2 e he (SLc (1 / (3 * r))) half x hx.2).2.contDiffWithinAt, fun x hx u v => ?_⟩⟩
  · intro v hv w hw h
    simp only [phi, P, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have av1 := abs_lt.1 (coord hr hv (0, false))
    have av2 := abs_lt.1 (coord hr hv (0, true))
    have aw1 := abs_lt.1 (coord hr hw (0, false))
    have aw2 := abs_lt.1 (coord hr hw (0, true))
    simp only [SLc_apply, half, Pi.add_apply, Bool.false_eq_true, if_false, if_true] at h1 h2
    have e3 : 1 / (3 * r) * r = 1/3 := by field_simp
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)] at h1 h2
    · have k1 : v (0, false) = w (0, false) := by
        have := mul_left_cancel₀ hL (by linarith : 1 / (3 * r) * v (0, false) = 1 / (3 * r) * w (0, false))
        exact this
      have k2 : v (0, true) = w (0, true) := by
        have : v (0, true) / (1 / (3 * r)) = w (0, true) / (1 / (3 * r)) := by
          linear_combination h2
        exact (div_left_inj' hL).1 this
      funext ⟨j, bb⟩
      fin_cases j
      cases bb
      · exact k1
      · exact k2
    all_goals
      first
      | (constructor <;> (rw [div_div_eq_mul_div] <;> nlinarith))
      | (constructor <;> nlinarith [mul_pos (one_div_pos.2 (by positivity : (0:ℝ) < 3 * r)) hr])
  · exact (continuous_P.comp ((SLc _).continuous.add continuous_const)).continuousOn
  · change form (fderiv ℝ (fun v => e (P (SLc (1 / (3 * r)) v + half))) x u)
      (fderiv ℝ (fun v => e (P (SLc (1 / (3 * r)) v + half))) x v) = form u v
    rw [(keyK2 e he (SLc (1 / (3 * r))) half x hx.2).1.fderiv]
    exact form_SL _ hL u v

noncomputable def dvec : E1 := fun i => if i.2 then 0 else 1/4
noncomputable def a0 : E1 := fun i => if i.2 then 1/2 else 1/4
noncomputable def Ac : ℝ →L[ℝ] E1 := (ContinuousLinearMap.id ℝ ℝ).smulRight dvec

noncomputable def c : ℝ → M := fun t => P (Ac t + a0)

lemma c_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E1) ∞ c := by
  intro t
  rw [contMDiffAt_iff]
  refine ⟨(continuous_P.comp (Ac.continuous.add continuous_const)).continuousAt, ?_⟩
  simp only [mfld_simps]
  exact (keyK2 (chartAt E1 (c t)) (chart_mem_atlas E1 (c t)) Ac a0 t
    (mem_chart_source E1 (c t))).2.contDiffWithinAt

lemma c_ne : c 0 ≠ c 1 := by
  intro h
  simp only [c, P, Prod.mk.injEq] at h
  have h1 : ((1/4 : ℝ) : T) = ((1/2 : ℝ) : T) := by
    convert h.1 using 2 <;> (simp [Ac, a0, dvec]; try norm_num)
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)] at h1
  · norm_num at h1
  · constructor <;> norm_num
  · constructor <;> norm_num

lemma vol_le (r : ℝ) (hr : 0 < r) :
    (MeasureTheory.volume (stdBall 1 r)).toReal ≤ 4 * r ^ 2 := by
  have sub : stdBall 1 r ⊆ Icc (fun _ => -r) (fun _ => r) := fun v hv =>
    ⟨fun i => (abs_lt.1 (coord hr hv i)).1.le, fun i => (abs_lt.1 (coord hr hv i)).2.le⟩
  have hv : MeasureTheory.volume (Icc (fun _ : Fin 1 × Bool => -r) (fun _ => r)) =
      ∏ i : Fin 1 × Bool, ENNReal.ofReal (r - -r) := Real.volume_Icc_pi
  calc (MeasureTheory.volume (stdBall 1 r)).toReal
      ≤ (MeasureTheory.volume (Icc (fun _ : Fin 1 × Bool => -r) (fun _ => r))).toReal :=
        ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne (MeasureTheory.measure_mono sub)
    _ = ∏ i : Fin 1 × Bool, (r - -r) := by
        rw [hv, ENNReal.toReal_prod]
        simp
        rw [ENNReal.toReal_ofReal (by linarith)]
    _ = 4 * r ^ 2 := by
        simp [Finset.prod_const]
        ring

lemma cover (r : ℝ) (hr : 0 < r) (hr3 : r ≤ 1/3) :
    c '' Icc 0 1 ⊆ ⋃ _i : Fin 1, phi r '' stdBall 1 r := by
  rintro _ ⟨t, ht, rfl⟩
  simp only [mem_iUnion, exists_const]
  refine ⟨fun i => if i.2 then 0 else (t/4 - 1/4) * (3 * r), ?_, ?_⟩
  · simp only [stdBall, Set.mem_ofPred_eq]
    rw [sum_eq]
    simp only [if_true, Bool.false_eq_true, if_false]
    have h0 : (t/4 - 1/4)^2 ≤ 1/16 := by nlinarith [ht.1, ht.2]
    have hr2 : 0 < r^2 := by positivity
    calc (0:ℝ)^2 + ((t/4-1/4)*(3*r))^2 = (t/4-1/4)^2 * (9 * r^2) := by ring
      _ ≤ 1/16 * (9 * r^2) := by gcongr
      _ < r^2 := by linarith
  · simp only [phi, c]
    congr 1
    funext ⟨j, bb⟩
    fin_cases j
    cases bb
    · simp [SLc_apply, half, Ac, a0, dvec]
      field_simp
      ring
    · simp [SLc_apply, half, Ac, a0, dvec]

end W219

open W219 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496114.main) := by
  intro h
  have hpos := h 1 one_pos M trans_ok c c_smooth.contMDiffOn
    ⟨0, by norm_num, 1, by norm_num, c_ne⟩
  set s := sInf (OMA.S_mo_496114.coverSums 1 c) with hs
  set r : ℝ := min (1/3) (s/8) with hrdef
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  have hr3 : r ≤ 1/3 := min_le_left _ _
  have hr8 : r ≤ s/8 := min_le_right _ _
  have hexp : ((2 * ((1:ℕ):ℝ))⁻¹) = ((2:ℕ):ℝ)⁻¹ := by norm_num
  have mem : (MeasureTheory.volume (OMA.S_mo_496114.stdBall 1 r)).toReal ^ ((2 * ((1:ℕ):ℝ))⁻¹)
      ∈ OMA.S_mo_496114.coverSums 1 c :=
    ⟨1, fun _ => r, fun _ => phi r, fun _ => ball_ok r hr hr3, cover r hr hr3, by simp⟩
  have bdd : BddBelow (OMA.S_mo_496114.coverSums 1 c) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨N, rr, φ, -, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have le1 := csInf_le bdd mem
  rw [← hs, hexp] at le1
  have le2 : (MeasureTheory.volume (OMA.S_mo_496114.stdBall 1 r)).toReal ^ (((2:ℕ):ℝ)⁻¹)
      ≤ (4 * r ^ 2) ^ (((2:ℕ):ℝ)⁻¹) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg (vol_le r hr) (by positivity)
  have e4 : (4 * r ^ 2) ^ (((2:ℕ):ℝ)⁻¹) = 2 * r := by
    rw [show 4 * r ^ 2 = (2 * r) ^ 2 by ring]
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  linarith

