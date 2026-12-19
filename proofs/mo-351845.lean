import OMAStatements.S_mo_351845

open OMA.S_mo_351845
open MeasureTheory AddCircle Set
open scoped ComplexConjugate

namespace OMA.P_mo_351845

noncomputable abbrev T : ℝ := 2 * Real.pi

instance : Fact (0 < T) := ⟨by unfold T; positivity⟩

lemma monomial (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle T) = Complex.exp ((n : ℂ) * x * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  unfold T
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

lemma bridge (F : AddCircle T → ℂ) (n : ℤ) :
    fourierCoeff F n =
      (1 / T) • ∫ x in (0 : ℝ)..T, F x * Complex.exp (-(n : ℂ) * x * Complex.I) := by
  rw [fourierCoeff_eq_intervalIntegral F n 0, zero_add]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  change fourier (-n) (x : AddCircle T) • F x = F x * _
  rw [monomial, Int.cast_neg, smul_eq_mul, mul_comm]

lemma constant_coeff (a : ℂ) (n : ℤ) (hn : n ≠ 0) :
    fourierCoeff (fun _ : AddCircle T => a) n = 0 := by
  have he : (fun _ : AddCircle T => a) = fun x => a * fourier 0 x := by
    funext x
    rw [fourier_zero, mul_one]
  rw [he, fourierCoeff.const_mul, fourierCoeff_fourier]
  simp [Pi.single_apply, hn, Ne.symm hn]

lemma real_coeff (H : AddCircle T → ℂ) (hr : ∀ x, conj (H x) = H x) (n : ℤ) :
    fourierCoeff H n = conj (fourierCoeff H (-n)) := by
  unfold fourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [neg_neg, smul_eq_mul, map_mul, hr, fourier_neg]

lemma constant_of_coeff (H : C(AddCircle T, ℂ))
    (h : ∀ n : ℤ, n ≠ 0 → fourierCoeff H n = 0) :
    ∀ x, H x = fourierCoeff H 0 := by
  have hs : HasSum (fourierCoeff H) (fourierCoeff H 0) := hasSum_single 0 h
  intro x
  have ha := has_pointwise_sum_fourier_series_of_summable hs.summable x
  have hb : HasSum (fun i : ℤ => fourierCoeff H i • fourier i x)
      (fourierCoeff H 0 • fourier 0 x) :=
    hasSum_single 0 (fun i hi => by rw [h i hi, zero_smul])
  simpa [fourier_zero] using ha.unique hb

lemma surj (g : ℝ → ℝ) (hg : Continuous g)
    (hp : ∀ x, g (x + T) = g x + T) :
    Function.Surjective (fun x => Circle.exp (g x)) := by
  intro z
  let y := equivIco T (g 0) (homeomorphCircle'.symm z)
  have hy : (y : ℝ) ∈ Icc (g 0) (g T) := by
    have h := y.property
    have h0 := hp 0
    rw [zero_add] at h0
    rw [h0]
    exact ⟨h.1, h.2.le⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show 0 ≤ T by positivity) hg.continuousOn hy
  refine ⟨x, ?_⟩
  change Circle.exp (g x) = z
  rw [hx, ← homeomorphCircle'_apply_mk]
  have he : ((y : ℝ) : AddCircle T) = homeomorphCircle'.symm z := coe_equivIco
  rw [he, Homeomorph.apply_symm_apply]

end OMA.P_mo_351845

open OMA.P_mo_351845

theorem OMA.solution : type_of% @OMA.S_mo_351845.main := by
  constructor
  · intro k₀ f hk hf hline hh
    obtain ⟨a,b,hab⟩ := hline
    by_cases hb : b = 0
    · refine ⟨a, fun z => ?_⟩
      obtain ⟨t,ht⟩ := hab z
      simpa [hb] using ht
    obtain ⟨g,hg,_,hp,hh⟩ := hh
    have hper : Function.Periodic (fun x => f (Circle.exp (g x))) T := by
      intro x
      change f (Circle.exp (g (x + T))) = f (Circle.exp (g x))
      rw [hp, Circle.exp_add_two_pi]
    let F : C(AddCircle T, ℂ) :=
      ⟨hper.lift, continuous_coinduced_dom.mpr (hf.comp (Circle.exp.continuous.comp hg))⟩
    have hF (x : ℝ) : F (x : AddCircle T) = f (Circle.exp (g x)) := hper.lift_coe x
    let H : C(AddCircle T, ℂ) :=
      ⟨fun x => (F x - a) / b, (F.continuous.sub continuous_const).div_const b⟩
    have hH (x : AddCircle T) : conj (H x) = H x := by
      induction x using QuotientAddGroup.induction_on with
      | _ x =>
        change conj ((F (x : AddCircle T) - a) / b) = (F (x : AddCircle T) - a) / b
        rw [hF]
        obtain ⟨t,ht⟩ := hab (Circle.exp (g x))
        rw [ht, add_sub_cancel_left, mul_div_cancel_right₀ _ hb, Complex.conj_ofReal]
    have hdecomp : (F : AddCircle T → ℂ) =
        (fun _ => a) + (fun x => b * H x) := by
      funext x
      change F x = a + b * ((F x - a) / b)
      field_simp
      <;> ring
    have hneg (n : ℤ) (hn : n < 0) : fourierCoeff H n = 0 := by
      have hv : fourierCoeff F n = 0 := by
        rw [bridge]
        simp_rw [hF]
        rw [hh n (by omega), smul_zero]
      have hi : Integrable (fun _ : AddCircle T => a) haarAddCircle :=
        continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hj : Integrable (fun x => b * H x) haarAddCircle :=
        (continuous_const.mul H.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hdecomp, fourierCoeff.add hi hj, Pi.add_apply, constant_coeff a n (by omega),
        fourierCoeff.const_mul, zero_add] at hv
      exact (mul_eq_zero.mp hv).resolve_left hb
    have hall (n : ℤ) (hn : n ≠ 0) : fourierCoeff H n = 0 := by
      by_cases hn' : n < 0
      · exact hneg n hn'
      rw [real_coeff H hH, hneg (-n) (by omega), map_zero]
    have hc := constant_of_coeff H hall
    refine ⟨a + b * fourierCoeff H 0, fun z => ?_⟩
    obtain ⟨x,hx⟩ := surj g hg hp z
    rw [← hx, ← hF]
    have hhx := congrFun hdecomp (x : AddCircle T)
    simpa [hc] using hhx
  · constructor
    · refine ⟨id, continuous_id, strictMono_id, fun _ => rfl, ?_⟩
      intro n hn
      let F : AddCircle T → ℂ := fun x => (1 / 2 : ℂ) * (fourier 1 x + fourier (-1) x)
      have hv : fourierCoeff F n = 0 := by
        change fourierCoeff (fun x => (1 / 2 : ℂ) * ((fourier 1 : AddCircle T → ℂ) + (fourier (-1) : AddCircle T → ℂ)) x) n = 0
        have hi : Integrable (fourier (T := T) 1) haarAddCircle := (map_continuous (fourier 1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hj : Integrable (fourier (T := T) (-1)) haarAddCircle := (map_continuous (fourier (-1))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [fourierCoeff.const_mul, fourierCoeff.add hi hj, Pi.add_apply, fourierCoeff_fourier, fourierCoeff_fourier]
        simp [Pi.single_apply, show n ≠ 1 by omega, show n ≠ -1 by omega,
          show (1 : ℤ) ≠ n by omega, show (-1 : ℤ) ≠ n by omega]
      have hF (x : ℝ) : F (x : AddCircle T) = ((Circle.exp x : ℂ).re : ℂ) := by
        change (1 / 2 : ℂ) * (fourier 1 (x : AddCircle T) + fourier (-1) (x : AddCircle T)) = _
        rw [fourier_neg, monomial, Complex.re_eq_add_conj, Circle.coe_exp]
        push_cast
        ring
      rw [bridge] at hv
      simp_rw [hF] at hv
      exact (smul_eq_zero.mp hv).resolve_left (by unfold T; positivity)
    · rintro ⟨c,hc⟩
      have h1 := hc (1 : Circle)
      have h2 := hc (-1 : Circle)
      norm_num at h1 h2
      rw [← h1] at h2
      norm_num at h2
