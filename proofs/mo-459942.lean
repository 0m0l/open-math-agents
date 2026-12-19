import OMAStatements.S_mo_459942
import Mathlib

-- Problem: mo-459942
-- Upstream: https://mathoverflow.net/questions/459942
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux459942

theorem key (f f' : ℝ → ℝ) (hf : ∀ y, HasDerivAt f (f' y) y) (c y0 y : ℝ) (hy : y0 ≤ y)
    (hc : ∀ z, y0 ≤ z → f' z ≤ c) : f y ≤ f y0 + c * (y - y0) := by
  have hd : ∀ z, HasDerivAt (fun z => f z - c * z) (f' z - c) z := fun z => by
    have h := (hf z).sub ((hasDerivAt_id' z).const_mul c)
    simp only [mul_one] at h
    exact h
  have hdiff : Differentiable ℝ (fun z => f z - c * z) := fun z => (hd z).differentiableAt
  have h := antitoneOn_of_deriv_nonpos (convex_Ici y0) hdiff.continuous.continuousOn
    hdiff.differentiableOn (fun z hz => by
      rw [(hd z).deriv]
      rw [interior_Ici] at hz
      linarith [hc z (le_of_lt hz)])
  have h2 := h (Set.self_mem_Ici) (show y ∈ Set.Ici y0 from hy) hy
  simp only at h2
  linarith [mul_sub c y y0]

theorem key2 (f f' : ℝ → ℝ) (hf : ∀ y, HasDerivAt f (f' y) y) (c y0 y : ℝ) (hy : y ≤ y0)
    (hc : ∀ z, z ≤ y0 → c ≤ f' z) : f y ≤ f y0 + c * (y - y0) := by
  have hF : ∀ z, HasDerivAt (fun z => f (-z)) (-(f' (-z))) z := fun z => by
    have := (hf (-z)).scomp z (hasDerivAt_neg z)
    simp only [smul_eq_mul, neg_mul, one_mul] at this
    exact this
  have h := key (fun z => f (-z)) (fun z => -(f' (-z))) hF (-c) (-y0) (-y) (by linarith)
    (fun z hz => by linarith [hc (-z) (by linarith)])
  simp only [neg_neg] at h
  linarith [mul_sub c y y0, neg_mul c (-y - -y0), mul_sub c (-y) (-y0), mul_neg c y, mul_neg c y0]

end OMA.Aux459942

theorem OMA.solution : type_of% @OMA.S_mo_459942.main := by
  rintro ⟨u, hu, hL, C, hC, hB⟩
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu1 : ContDiff ℝ 1 (deriv u) := by
    have h2 : ContDiff ℝ (1 + 1) u := by
      have : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
      rw [this]; exact hu
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have hud' : Differentiable ℝ (deriv u) := hu1.differentiable (by norm_num)
  have hpos : ∀ x, 0 < u x := fun x => by
    have h1 := (hB x).2
    have h2 : 0 < 1 / (x ^ 2 + 1) := by positivity
    have h3 : 0 < C * u x := lt_of_lt_of_le h2 h1
    by_contra hn
    have : C * u x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC.le (not_lt.mp hn)
    linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => (1 + x ^ 2) * deriv u x + x * u x := ⟨_, rfl⟩
  have hgd : ∀ x, HasDerivAt g
      ((1 + x ^ 2) * deriv (deriv u) x + 3 * x * deriv u x + u x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add 1
    have h2 := (h1.mul (hud' x).hasDerivAt).add ((hasDerivAt_id x).mul (hud x).hasDerivAt)
    rw [hg]
    exact h2.congr_deriv (by simp only [id]; ring)
  have hga : Antitone g := antitone_of_deriv_nonpos (fun x => (hgd x).differentiableAt)
    (fun x => by rw [(hgd x).deriv]; exact hL x)
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun y => Real.cosh y * u (Real.sinh y) := ⟨_, rfl⟩
  have hkd : ∀ y, HasDerivAt k (g (Real.sinh y)) y := fun y => by
    have h2 := (Real.hasDerivAt_cosh y).mul
      ((hud (Real.sinh y)).hasDerivAt.scomp y (Real.hasDerivAt_sinh y))
    rw [hk, hg]
    have hc := Real.cosh_sq y
    refine h2.congr_deriv ?_
    simp only [smul_eq_mul, Function.comp]
    linear_combination (deriv u (Real.sinh y)) * hc
  have hkpos : ∀ y, 0 < k y := fun y => by
    rw [hk]; exact mul_pos (Real.cosh_pos y) (hpos _)
  have hg0 : ∀ x, g x = 0 := by
    intro x
    rcases lt_trichotomy (g x) 0 with h | h | h
    · exfalso
      have hy := OMA.Aux459942.key k (fun y => g (Real.sinh y)) hkd (g x) (Real.arsinh x)
        (Real.arsinh x + k (Real.arsinh x) / (-(g x)))
        (by have := div_pos (hkpos (Real.arsinh x)) (neg_pos.mpr h); linarith)
        (fun z hz => by
          have : x ≤ Real.sinh z := by
            rw [← Real.sinh_arsinh x]; exact Real.sinh_le_sinh.mpr hz
          exact hga this)
      have e : g x * (Real.arsinh x + k (Real.arsinh x) / (-(g x)) - Real.arsinh x)
          = -k (Real.arsinh x) := by
        have hne : g x ≠ 0 := ne_of_lt h
        field_simp
        ring
      rw [e] at hy
      linarith [hkpos (Real.arsinh x + k (Real.arsinh x) / (-(g x)))]
    · exact h
    · exfalso
      have hy := OMA.Aux459942.key2 k (fun y => g (Real.sinh y)) hkd (g x) (Real.arsinh x)
        (Real.arsinh x - k (Real.arsinh x) / (g x))
        (by have := div_pos (hkpos (Real.arsinh x)) h; linarith)
        (fun z hz => by
          have : Real.sinh z ≤ x := by
            rw [← Real.sinh_arsinh x]; exact Real.sinh_le_sinh.mpr hz
          exact hga this)
      have e : g x * (Real.arsinh x - k (Real.arsinh x) / (g x) - Real.arsinh x)
          = -k (Real.arsinh x) := by
        have hne : g x ≠ 0 := ne_of_gt h
        field_simp
        ring
      rw [e] at hy
      linarith [hkpos (Real.arsinh x - k (Real.arsinh x) / (g x))]
  have hkc : ∀ y, k y = k 0 := fun y =>
    is_const_of_deriv_eq_zero (fun y => (hkd y).differentiableAt)
      (fun y => by rw [(hkd y).deriv]; exact hg0 _) y 0
  have hk0 : k 0 = u 0 := by rw [hk]; simp
  have hu0 := hpos 0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * C / u 0 := ⟨_, rfl⟩
  have hy := hkc t
  rw [hk0] at hy
  have hb := (hB (Real.sinh t)).1
  have hcs := Real.cosh_sq t
  have hcp := Real.cosh_pos t
  rw [← hcs, div_le_div_iff₀ hC (by positivity)] at hb
  have hky : k t = Real.cosh t * u (Real.sinh t) := by
    rw [hk]
  have h5 : u 0 * Real.cosh t ≤ C := by
    rw [← hy, hky]
    nlinarith
  have h6 : (t + 1) / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    have := Real.add_one_le_exp t
    have := Real.exp_pos (-t)
    linarith
  have h7 : u 0 * ((t + 1) / 2) = C + u 0 / 2 := by
    rw [ht]
    field_simp
  nlinarith
