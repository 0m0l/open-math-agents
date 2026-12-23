import OMAStatements.S_mo_242239

open OMA.S_mo_242239

namespace OMA.P_mo_242239

noncomputable def F (x : ℝ) : ℝ := 1 + expNegInvGlue x

lemma F_cd : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_const.add expNegInvGlue.contDiff

lemma F_pos (x : ℝ) : 0 < F x := by
  unfold F; linarith [expNegInvGlue.nonneg x]

lemma dF_neg {x : ℝ} (hx : x < 0) : deriv F x = 0 := by
  have h : F =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with z hz
    simp [F, expNegInvGlue.zero_of_nonpos (le_of_lt hz)]
  rw [h.deriv_eq]; simp

lemma step' {U : Set Pt} {p q : Pt} {a : Real.Angle} (h : Travel F U p q a)
    (x y : ℝ → ℝ) (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (beg : (x 0, y 0) = q) (inside : ∀ t ∈ Set.Icc (0:ℝ) 1, (x t, y t) ∈ U)
    {r : Pt} {b : ℝ} (hr : (x 1, y 1) = r)
    (hb : (∫ t in (0:ℝ)..1, deriv F (x t) * deriv y t) = b) :
    Travel F U p r (a + (b : Real.Angle)) := by
  subst hr; rw [← hb]; exact Travel.step h x y hx hy beg inside

lemma inv {q : Pt} {a : Real.Angle} (h : Travel F {z : Pt | z.1 ≠ 0} (-1, 0) q a) :
    q.1 < 0 ∧ a = 0 := by
  induction h with
  | start hp => exact ⟨by norm_num, rfl⟩
  | step prev x y hx hy beg inside ih =>
    obtain ⟨hq, ha⟩ := ih
    have hx0 : x 0 < 0 := by
      have := congrArg Prod.fst beg; simp at this; rw [this]; exact hq
    have hneg : ∀ t ∈ Set.Icc (0:ℝ) 1, x t < 0 := by
      intro t ht
      by_contra hc
      rw [not_lt] at hc
      have hcont : ContinuousOn x (Set.Icc 0 t) := hx.continuous.continuousOn
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 hcont ⟨hx0.le, hc⟩
      exact inside s ⟨hs.1, hs.2.trans ht.2⟩ hs0
    refine ⟨hneg 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [ha]
    have : (∫ t in (0:ℝ)..1, deriv F (x t) * deriv y t) = ∫ t in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp [dF_neg (hneg t ht)]
    rw [this]; simp

end OMA.P_mo_242239

open OMA.P_mo_242239 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242239.main) := by
  intro h
  have H := h F F_cd F_pos 0 (-1, 0) (by norm_num)
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope F (zero_lt_one' ℝ)
    F_cd.continuous.continuousOn (F_cd.differentiable (by simp)).differentiableOn
  have hd0 : deriv F ξ ≠ 0 := by
    rw [hd]
    have : F 0 = 1 := by simp [F, expNegInvGlue.zero_of_nonpos le_rfl]
    have h1 : 1 < F 1 := by unfold F; linarith [expNegInvGlue.pos_of_pos (zero_lt_one' ℝ)]
    rw [this]; intro hc; norm_num at hc; linarith
  set s : ℝ := Real.pi / deriv F ξ with hs
  have hdm1 : deriv F (-1) = 0 := dF_neg (by norm_num)
  have T0 : Travel F Set.univ ((-1:ℝ), (0:ℝ)) ((-1:ℝ), (0:ℝ)) 0 := Travel.start (Set.mem_univ _)
  have T1 := step' T0 (fun t => -1 + (ξ + 1) * t) (fun _ => (0:ℝ))
    (by fun_prop) contDiff_const (by simp) (fun _ _ => Set.mem_univ _)
    (r := (ξ, 0)) (b := 0) (by simp) (by simp)
  have T2 := step' T1 (fun _ => ξ) (fun t => s * t)
    contDiff_const (by fun_prop) (by simp) (fun _ _ => Set.mem_univ _)
    (r := (ξ, s)) (b := deriv F ξ * s) (by simp) (by simp)
  have T3 := step' T2 (fun t => ξ - (ξ + 1) * t) (fun _ => s)
    (by fun_prop) contDiff_const (by simp) (fun _ _ => Set.mem_univ _)
    (r := (-1, s)) (b := 0) (by simp) (by simp)
  have T4 := step' T3 (fun _ => (-1:ℝ)) (fun t => s - s * t)
    contDiff_const (by fun_prop) (by simp) (fun _ _ => Set.mem_univ _)
    (r := (-1, 0)) (b := 0) (by simp) (by simp [hdm1])
  have hmem : ((0:Real.Angle) + ((0:ℝ):Real.Angle) + ((deriv F ξ * s : ℝ) : Real.Angle)
      + ((0:ℝ):Real.Angle) + ((0:ℝ):Real.Angle)) ∈ hol F Set.univ (-1, 0) := T4
  rw [← H] at hmem
  have := (inv hmem).2
  have hpi : deriv F ξ * s = Real.pi := by rw [hs]; field_simp
  simp [hpi] at this
  exact Real.Angle.pi_ne_zero this
