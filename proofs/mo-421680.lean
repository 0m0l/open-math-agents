import OMAStatements.S_mo_421680
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

open OMA.S_mo_421680
open scoped Topology Interval
open Set Filter

namespace OMA.P_mo_421680

theorem quartic_deriv (a b c d x : ℝ) :
    HasDerivAt (fun t => 1 + a * t + b * t^2 + c * t^3 + d * t^4)
      (a + 2*b*x + 3*c*x^2 + 4*d*x^3) x := by
  have h := hasDerivAt_id x
  apply (((((h.const_mul a).const_add 1).add ((h.pow 2).const_mul b)).add
    ((h.pow 3).const_mul c)).add ((h.pow 4).const_mul d)).congr_deriv
  simp [id] <;> ring

theorem obstruction (A A' : ℝ → ℝ) (c : ℝ)
    (hA : ∀ s, HasDerivAt A (A' s) s) (h0 : A' 0 = 0) (hc : c ≠ 0)
    (h' : HasDerivAt A' c 0) :
    ∃ η : ℝ, 0 < η ∧
      (∀ s : ℝ, |s| < η → s ≠ 0 → A s ≠ A 0) ∧
      (∀ (β : ℝ → ℝ) (t : ℝ), |t * β t| < η → A (t * β t) = A 0 → t ≠ 0 → β t = 0) := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → A' s ≠ 0 := by
    have h := h'.eventually_ne (c := 0) hc
    rw [eventually_nhdsWithin_iff] at h
    simpa using h
  obtain ⟨η, hη, hh⟩ := Metric.eventually_nhds_iff.mp hev
  simp only [Real.dist_eq, sub_zero] at hh
  have hcont : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hn : ∀ s : ℝ, |s| < η → s ≠ 0 → A s ≠ A 0 := by
    intro s hs hne heq
    rw [abs_lt] at hs
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨x, hx, hz⟩ := exists_hasDerivAt_eq_zero hneg hcont.continuousOn heq
        (fun x _ => hA x)
      exact hh (abs_lt.mpr ⟨hs.1.trans hx.1, hx.2.trans hη⟩) hx.2.ne hz
    · obtain ⟨x, hx, hz⟩ := exists_hasDerivAt_eq_zero hpos hcont.continuousOn heq.symm
        (fun x _ => hA x)
      exact hh (abs_lt.mpr ⟨(neg_lt_zero.mpr hη).trans hx.1, hx.2.trans hs.2⟩) hx.1.ne' hz
  exact ⟨η, hη, hn, fun β t ht heq hne =>
    (mul_eq_zero.mp (not_not.mp fun h => hn _ ht h heq)).resolve_left hne⟩

theorem sphere_area (s : ℝ) (hs : |s| < 1) :
    sphereDeformArea s = 4 * Real.pi * (1 + (2 / 3) * s ^ 2 - (1 / 15) * s ^ 4) := by
  let g := fun θ : ℝ => (1 + s * Real.cos θ) * Real.sqrt (1 + 2*s*Real.cos θ+s^2) * Real.sin θ
  have hg : IntervalIntegrable g MeasureTheory.volume 0 Real.pi :=
    (show Continuous g by dsimp [g]; fun_prop).intervalIntegrable _ _
  change 2 * Real.pi * (∫ θ in (0:ℝ)..Real.pi, g θ) = _
  by_cases hz : s = 0
  · subst s
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := -Real.cos) (f' := g)
      (fun x _ => by simpa [g] using (Real.hasDerivAt_cos x).neg) hg
    rw [hi]
    simp [Real.cos_pi]
    ring
  · let u := fun θ : ℝ => 1 + 2*s*Real.cos θ+s^2
    let r := fun θ => Real.sqrt (u θ)
    let F := fun θ => -(r θ ^ 5 / 5 + (1-s^2) * r θ ^ 3 / 3) / (2*s)
    have hu : ∀ θ, 0 < u θ := by
      intro θ
      have hab : 0 ≤ |s| := abs_nonneg s
      have hb : -( |s| : ℝ) ≤ s * Real.cos θ := by
        have hp := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hab
        rw [← abs_mul, mul_one] at hp
        exact (abs_le.mp hp).1
      have hsq : 0 < (1 - |s|)^2 := sq_pos_of_pos (sub_pos.mpr hs)
      dsimp [u]
      nlinarith [sq_abs s]
    have hF (θ : ℝ) : HasDerivAt F (g θ) θ := by
      have hd : HasDerivAt u (-(2*s*Real.sin θ)) θ := by
        apply ((((Real.hasDerivAt_cos θ).const_mul (2*s)).const_add 1).add_const (s^2)).congr_deriv
        ring
      have hr := hd.sqrt (hu θ).ne'
      change HasDerivAt r (-(2*s*Real.sin θ) / (2*r θ)) θ at hr
      have hp : 0 < r θ := Real.sqrt_pos.2 (hu θ)
      have hsq : r θ^2 = u θ := Real.sq_sqrt (hu θ).le
      apply (((((hr.pow 5).div_const 5).add (((hr.pow 3).const_mul (1-s^2)).div_const 3)).neg).div_const (2*s)).congr_deriv
      change _ = (1+s*Real.cos θ)*r θ*Real.sin θ
      field_simp [hz, hp.ne']
      dsimp [u] at hsq
      ring_nf at hsq ⊢
      grind
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hg]
    have hlim := abs_lt.mp hs
    have hbeg : r 0 = 1+s := by
      change Real.sqrt (u 0) = _
      have he : u 0 = (1+s)^2 := by simp [u]; ring
      rw [he, Real.sqrt_sq (by linarith)]
    have hend : r Real.pi = 1-s := by
      change Real.sqrt (u Real.pi) = _
      have he : u Real.pi = (1-s)^2 := by simp [u, Real.cos_pi]; ring
      rw [he, Real.sqrt_sq (by linarith)]
    dsimp only [F]
    rw [hbeg, hend]
    field_simp [hz]
    ring

end OMA.P_mo_421680

open OMA.P_mo_421680

theorem OMA.solution : type_of% @OMA.S_mo_421680.main := by
  refine ⟨?_, obstruction, ?_, sphere_area, ?_, ?_⟩
  · intro k l f p q
    refine ⟨fun s => by unfold normalDeformMetricDet; ring, ?_⟩
    let a := -2*f*(k+l)
    let b := f^2*(k^2+l^2+4*k*l)+p^2+q^2
    let c := -2*f*(f^2*k*l*(k+l)+p^2*l+q^2*k)
    let d := f^4*k^2*l^2+f^2*(p^2*l^2+q^2*k^2)
    let P := fun x : ℝ => 1 + a*x + b*x^2 + c*x^3 + d*x^4
    let Q := fun x : ℝ => a + 2*b*x + 3*c*x^2 + 4*d*x^3
    have hP : ∀ x, HasDerivAt P (Q x) x := quartic_deriv a b c d
    have he : normalAreaElement k l f p q = fun x => Real.sqrt (P x) := by
      funext x
      unfold normalAreaElement
      congr 1
      dsimp [P, a, b, c, d, normalDeformMetricDet]
      ring
    have hv : P 0 = 1 := by simp [P]
    have hq : Q 0 = a := by simp [Q]
    have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < P x :=
      (hP 0).continuousAt.eventually (eventually_gt_nhds (show 0 < P 0 by rw [hv]; norm_num))
    obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp hp
    simp only [Real.dist_eq, sub_zero] at hh
    have hj := (hP 0).sqrt (show P 0 ≠ 0 by rw [hv]; norm_num)
    rw [he]
    refine ⟨?_, ⟨fun x => Q x / (2 * Real.sqrt (P x)), δ, hδ, ?_, ?_⟩⟩
    · apply hj.congr_deriv
      rw [hv, hq, Real.sqrt_one]
      dsimp [a]
      ring
    · intro x hx
      exact (hP x).sqrt (hh hx).ne'
    · have hQ : HasDerivAt Q (2*b) 0 := by
        have h := hasDerivAt_id (0:ℝ)
        apply (((((h.const_mul (2*b)).const_add a).add ((h.pow 2).const_mul (3*c))).add
          ((h.pow 3).const_mul (4*d)))).congr_deriv
        simp [id]
      have h := hQ.div (hj.const_mul 2) (by rw [hv, Real.sqrt_one]; norm_num)
      apply h.congr_deriv
      rw [hv, hq, Real.sqrt_one]
      dsimp [a, b]
      ring
  · refine ⟨?_, ?_⟩
    · have hd (x : ℝ) : HasDerivAt (fun x => Real.sin x ^ 2)
          (2 * Real.cos x * Real.sin x) x := by
        apply ((Real.hasDerivAt_sin x).pow 2).congr_deriv
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((show Continuous (fun x : ℝ => 2 * Real.cos x * Real.sin x) by fun_prop).intervalIntegrable 0 Real.pi)]
      simp
    · intro s θ φ
      have hr := ((Real.hasDerivAt_cos θ).const_mul s).const_add 1
      have hx := hr.mul (Real.hasDerivAt_sin θ)
      refine ⟨?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [sphereDeform, sphereDeformDθ]
        · apply (hx.mul_const (Real.cos φ)).congr_deriv
          ring
        · apply (hx.mul_const (Real.sin φ)).congr_deriv
          ring
        · apply (hr.mul (Real.hasDerivAt_cos θ)).congr_deriv
          ring
      · intro i
        fin_cases i <;> simp [sphereDeform, sphereDeformDφ]
        · apply ((Real.hasDerivAt_cos φ).const_mul ((1+s*Real.cos θ)*Real.sin θ)).congr_deriv
          ring
        · exact (Real.hasDerivAt_sin φ).const_mul ((1+s*Real.cos θ)*Real.sin θ)
        · exact hasDerivAt_const _ _
      · let a := (1+s*Real.cos θ)*Real.cos θ-s*Real.sin θ^2
        let b := -(1+2*s*Real.cos θ)*Real.sin θ
        let r := (1+s*Real.cos θ)*Real.sin θ
        change (a*Real.cos φ*(a*Real.cos φ)+a*Real.sin φ*(a*Real.sin φ)+b*b) *
          ((-(r*Real.sin φ))*(-(r*Real.sin φ))+r*Real.cos φ*(r*Real.cos φ)+0*0) -
          (a*Real.cos φ*(-(r*Real.sin φ))+a*Real.sin φ*(r*Real.cos φ)+b*0)^2 = _
        have hp := Real.sin_sq_add_cos_sq φ
        have hθ := Real.sin_sq_add_cos_sq θ
        have ha : a^2+b^2 = 1+2*s*Real.cos θ+s^2 := by
          dsimp [a,b]
          linear_combination (1+2*s*Real.cos θ+s^2*(Real.sin θ^2+Real.cos θ^2+1))*hθ
        calc
          _ = (a^2+b^2)*r^2 := by
            have h₁ : a*Real.cos φ*(a*Real.cos φ)+a*Real.sin φ*(a*Real.sin φ)+b*b = a^2+b^2 := by
              linear_combination a^2*hp
            have h₂ : (-(r*Real.sin φ))*(-(r*Real.sin φ))+r*Real.cos φ*(r*Real.cos φ)+0*0 = r^2 := by
              linear_combination r^2*hp
            rw [h₁, h₂]
            ring
          _ = _ := by rw [ha]; dsimp [r]; ring
  · intro s hs hn
    rw [sphere_area s hs, sphere_area 0 (by norm_num)]
    have hsq : 0 < s^2 := sq_pos_of_ne_zero hn
    have hlt : s^2 < 1 := by
      have h := abs_lt.mp hs
      nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1+s by linarith [h.1])]
    have hpos : 0 < (2/3:ℝ)*s^2-(1/15)*s^4 := by
      nlinarith [mul_pos hsq (sub_pos.mpr hlt)]
    apply mul_lt_mul_of_pos_left _ (mul_pos (by norm_num) Real.pi_pos)
    norm_num
    linarith
  · intro β t ht heq hne
    rw [sphere_area _ ht, sphere_area 0 (by norm_num)] at heq
    have hfac := (mul_right_inj' (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) Real.pi_ne_zero)).mp heq
    have h := abs_lt.mp ht
    have hlt : (t*β t)^2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1+t*β t by linarith [h.1])]
    by_contra hn
    have hp := mul_pos (sq_pos_of_ne_zero (mul_ne_zero hne hn)) (sub_pos.mpr hlt)
    nlinarith
