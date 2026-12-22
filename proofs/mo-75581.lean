import OMAStatements.S_mo_75581

open OMA.S_mo_75581
open Filter Topology

namespace OMA.P_mo_75581

def F (z : Fin 3 → ℂ) : ℂ := z 0 ^ 2 - z 1 ^ 2 * z 2

def e : Fin 3 → ℂ := ![1, 0, 0]
def v : Fin 3 → ℂ := ![0, 1, 1]
def p : Fin 3 → ℂ := ![0, 0, 1]

lemma coord_analytic (a : Fin 3 → ℂ) (i : Fin 3) :
    AnalyticAt ℂ (fun z : Fin 3 → ℂ => z i) a :=
  (ContinuousLinearMap.proj (R := ℂ) i).analyticAt a

lemma F_analytic (a : Fin 3 → ℂ) : AnalyticAt ℂ F a :=
  ((coord_analytic a 0).pow 2).sub (((coord_analytic a 1).pow 2).mul (coord_analytic a 2))

lemma line_analytic {g : (Fin 3 → ℂ) → ℂ} (hg : AnalyticAt ℂ g 0)
    (w : Fin 3 → ℂ) : AnalyticAt ℂ (fun t : ℂ => g (t • w)) 0 := by
  exact hg.comp_of_eq (by fun_prop) (by simp)

lemma line_deriv {g : (Fin 3 → ℂ) → ℂ} (hg : AnalyticAt ℂ g 0)
    (w : Fin 3 → ℂ) : deriv (fun t : ℂ => g (t • w)) 0 = fderiv ℂ g 0 w := by
  have h := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
    ((hasDerivAt_id (0 : ℂ)).smul_const w) (by simp)
  simpa [Function.comp_def] using h.deriv

lemma line_order_one {g : (Fin 3 → ℂ) → ℂ} (hg : AnalyticAt ℂ g 0)
    (hz : g 0 = 0) (w : Fin 3 → ℂ) :
    1 ≤ analyticOrderAt (fun t : ℂ => g (t • w)) 0 := by
  apply Order.one_le_iff_ne_zero.mpr
  exact (line_analytic hg w).analyticOrderAt_ne_zero.mpr (by simpa)

lemma line_order_two {g : (Fin 3 → ℂ) → ℂ} (hg : AnalyticAt ℂ g 0)
    (hz : g 0 = 0) (w : Fin 3 → ℂ) (hd : fderiv ℂ g 0 w = 0) :
    2 ≤ analyticOrderAt (fun t : ℂ => g (t • w)) 0 := by
  have hh := (line_analytic hg w)
  have hh' := hh.analyticOrderAt_deriv_add_one
  simp only [zero_smul, hz, sub_zero] at hh'
  have h1 : 1 ≤ analyticOrderAt (deriv (fun t : ℂ => g (t • w))) 0 := by
    apply Order.one_le_iff_ne_zero.mpr
    exact hh.deriv.analyticOrderAt_ne_zero.mpr ((line_deriv hg w).trans hd)
  calc
    2 = 1 + 1 := by norm_num
    _ ≤ analyticOrderAt (deriv (fun t : ℂ => g (t • w))) 0 + 1 := add_le_add_left h1 _
    _ = _ := hh'

lemma F_order_two (w : Fin 3 → ℂ) (hw : w 0 = 1) :
    analyticOrderAt (fun t : ℂ => F (t • w)) 0 = 2 := by
  have ha : AnalyticAt ℂ (fun t : ℂ => F (t • w)) 0 := line_analytic (F_analytic 0) w
  apply (ha.analyticOrderAt_eq_natCast (n := 2)).mpr
  refine ⟨fun t => 1 - t * w 1 ^ 2 * w 2, by fun_prop, by simp, .of_forall ?_⟩
  intro t
  simp [F, Pi.smul_apply, smul_eq_mul, hw]
  ring

lemma F_order_three :
    analyticOrderAt (fun t : ℂ => F (t • v)) 0 = 3 := by
  have ha : AnalyticAt ℂ (fun t : ℂ => F (t • v)) 0 := line_analytic (F_analytic 0) v
  apply (ha.analyticOrderAt_eq_natCast (n := 3)).mpr
  refine ⟨fun _ => -1, analyticAt_const, by norm_num, .of_forall ?_⟩
  intro t
  simp [F, v, Pi.smul_apply, smul_eq_mul]
  ring

lemma irreducible : IrredAt 3 F 0 := by
  refine ⟨F_analytic 0, by simp [F], ?_⟩
  intro g h hg hh he
  by_contra! hz
  have ho (w : Fin 3 → ℂ) :
      analyticOrderAt (fun t : ℂ => F (t • w)) 0 =
        analyticOrderAt (fun t : ℂ => g (t • w)) 0 +
        analyticOrderAt (fun t : ℂ => h (t • w)) 0 := by
    have hc : ContinuousAt (fun t : ℂ => t • w) 0 := by fun_prop
    have ht : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto
    exact (analyticOrderAt_congr (he.comp_tendsto ht)).trans
      (analyticOrderAt_mul (line_analytic hg w) (line_analytic hh w))
  have hn (w : Fin 3 → ℂ) (hw : w 0 = 1) :
      fderiv ℂ g 0 w ≠ 0 ∧ fderiv ℂ h 0 w ≠ 0 := by
    have H := ho w
    rw [F_order_two w hw] at H
    constructor
    · intro hd
      have H' := add_le_add (line_order_two hg hz.1 w hd) (line_order_one hh hz.2 w)
      rw [← H] at H'
      norm_num at H'
    · intro hd
      have H' := add_le_add (line_order_one hg hz.1 w) (line_order_two hh hz.2 w hd)
      rw [← H] at H'
      norm_num at H'
  have kill (L : (Fin 3 → ℂ) →L[ℂ] ℂ) (hL : ∀ w : Fin 3 → ℂ, w 0 = 1 → L w ≠ 0) :
      L v = 0 := by
    by_contra hne
    let w := e - (L e / L v) • v
    have hw : w 0 = 1 := by simp [w, e, v]
    apply hL w hw
    simp [w, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
  have H := ho v
  rw [F_order_three] at H
  have H' := add_le_add (line_order_two hg hz.1 v (kill _ fun w hw => (hn w hw).1))
    (line_order_two hh hz.2 v (kill _ fun w hw => (hn w hw).2))
  rw [← H] at H'
  norm_num at H'

lemma not_irreducible (t : ℝ) (ht : 0 < t) :
    ¬ IrredAt 3 F ((t : ℂ) • p) := by
  intro hi
  let a : Fin 3 → ℂ := (t : ℂ) • p
  let r : (Fin 3 → ℂ) → ℂ := fun z => z 2 ^ (2⁻¹ : ℂ)
  have hr : AnalyticAt ℂ r a := by
    apply AnalyticAt.cpow (coord_analytic a 2) analyticAt_const
    simpa [a, p] using Complex.ofReal_mem_slitPlane.mpr ht
  have hg : AnalyticAt ℂ (fun z : Fin 3 → ℂ => z 0 - z 1 * r z) a := (coord_analytic a 0).sub ((coord_analytic a 1).mul hr)
  have hh : AnalyticAt ℂ (fun z : Fin 3 → ℂ => z 0 + z 1 * r z) a := (coord_analytic a 0).add ((coord_analytic a 1).mul hr)
  have he : F =ᶠ[𝓝 a] fun z => (z 0 - z 1 * r z) * (z 0 + z 1 * r z) := by
    apply Filter.Eventually.of_forall
    intro z
    have H : (r z)^2 = z 2 := by
      dsimp [r]
      rw [← Complex.cpow_mul_ofNat]
      norm_num
    unfold F
    linear_combination (z 1)^2 * H
  rcases hi.2.2 _ _ hg hh he with H | H <;> exact H (by simp [a, p])

end OMA.P_mo_75581

open OMA.P_mo_75581

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75581.main) := by
  intro h
  have H := h 3 F irreducible
  have hc : ContinuousAt (fun t : ℝ => (t : ℂ) • p) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => (t : ℂ) • p) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff_ball.mp (ht.eventually H)
  have hin : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    simp [Metric.mem_ball, Real.dist_eq, abs_of_pos he]
    linarith
  exact not_irreducible (ε / 2) (by linarith) (hε _ hin (by simp [F, p]))
