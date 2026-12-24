import OMAStatements.S_mo_496816
import Mathlib

open OMA.S_mo_496816

theorem OMA.solution : type_of% @OMA.S_mo_496816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Exact shrinking cylinder ODE and extinction time
    intro k r₀ t hk hr0
    dsimp only
    have hT_pos : 0 < r₀ ^ 2 / (2 * k) := by positivity
    have hT_zero : cylRad k r₀ (r₀ ^ 2 / (2 * k)) = 0 := by
      unfold cylRad
      have : r₀ ^ 2 - 2 * k * (r₀ ^ 2 / (2 * k)) = 0 := by field_simp; ring
      rw [this, Real.sqrt_zero]
    refine ⟨hT_pos, hT_zero, fun hlt => ?_⟩
    have hpos_in : 0 < r₀ ^ 2 - 2 * k * t := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * k)).mp hlt
      linarith
    have hrad_pos : 0 < cylRad k r₀ t := Real.sqrt_pos.mpr hpos_in
    have hlin : HasDerivAt (fun τ : ℝ => r₀ ^ 2 - 2 * k * τ) (-2 * k) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (2 * k)).const_sub (r₀ ^ 2)
      have hval : -(2 * k * 1) = -2 * k := by ring
      rwa [hval] at h1
    have hsq := hlin.sqrt hpos_in.ne'
    have hval : (-2 * k) / (2 * Real.sqrt (r₀ ^ 2 - 2 * k * t)) = -k / cylRad k r₀ t := by
      unfold cylRad; field_simp
    exact ⟨hrad_pos, by rwa [hval] at hsq⟩
  · -- (2) Differential-inequality neckpinch comparison
    intro r k t hk ht hhyp
    let f : ℝ → ℝ := fun s => r s ^ 2 + 2 * k * s
    have hderiv_le : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (2 * r s * deriv r s + 2 * k) s ∧
        2 * r s * deriv r s + 2 * k ≤ 0 := fun s hs => by
      obtain ⟨hd, hrpos, hle⟩ := hhyp s hs
      have h1 : HasDerivAt (fun τ : ℝ => r τ ^ 2) (2 * r s * deriv r s) s := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hd.hasDerivAt.fun_pow 2
      have h2 : HasDerivAt (fun τ : ℝ => 2 * k * τ) (2 * k) s := by
        simpa using (hasDerivAt_id' s).const_mul (2 * k)
      have hmul : r s * deriv r s ≤ -k := by
        have := mul_le_mul_of_nonneg_left hle hrpos.le
        have hR : r s * (-k / r s) = -k := by field_simp
        linarith
      exact ⟨h1.fun_add h2, by linarith⟩
    have hanti : AntitoneOn f (Set.Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs => (hderiv_le s hs).1.continuousAt.continuousWithinAt)
        (fun s hs => (hderiv_le s (interior_subset hs)).1.differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          rw [(hderiv_le s hs').1.deriv]; exact (hderiv_le s hs').2)
    have hft : f t ≤ f 0 := hanti ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
    have hsq_le : r t ^ 2 ≤ r 0 ^ 2 - 2 * k * t := by simp only [f] at hft; linarith
    have hr_pos : 0 < r t := (hhyp t ⟨ht, le_refl t⟩).2.1
    have hlt_T : t < r 0 ^ 2 / (2 * k) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * k)]
      nlinarith
    exact ⟨hsq_le, hlt_T⟩
  · -- (3) Catenoid minimal-surface ODE and Goldschmidt threshold on [-1, 1]
    intro c z hc
    have hd1_all : ∀ u : ℝ, HasDerivAt (catenoid c) (Real.sinh (u / c)) u := fun u => by
      unfold catenoid
      have hlin : HasDerivAt (fun s : ℝ => s / c) (1 / c) u := (hasDerivAt_id' u).div_const c
      have h := (hlin.cosh).const_mul c
      have hval : c * (Real.sinh (u / c) * (1 / c)) = Real.sinh (u / c) := by field_simp
      rwa [hval] at h
    have hderiv_eq : (fun u : ℝ => deriv (catenoid c) u) = fun u => Real.sinh (u / c) := by
      ext u; exact (hd1_all u).deriv
    have hd2 : HasDerivAt (fun u : ℝ => deriv (catenoid c) u) (Real.cosh (z / c) / c) z := by
      rw [hderiv_eq]
      have hlin : HasDerivAt (fun s : ℝ => s / c) (1 / c) z := (hasDerivAt_id' z).div_const c
      have h := hlin.sinh
      have hval : Real.cosh (z / c) * (1 / c) = Real.cosh (z / c) / c := by ring
      rwa [hval] at h
    have hode : catenoid c z * deriv (fun u : ℝ => deriv (catenoid c) u) z = 1 + (deriv (catenoid c) z) ^ 2 := by
      rw [hd2.deriv, (hd1_all z).deriv]
      unfold catenoid
      have hch : Real.cosh (z / c) ^ 2 - Real.sinh (z / c) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (z / c)
      field_simp; linarith
    have hgt1 : 1 < catenoid c 1 := by
      unfold catenoid
      have hcosh_ge1 : ∀ u : ℝ, 1 ≤ Real.cosh u := fun u => by
        rw [Real.cosh_eq]
        have hsq : 0 ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := sq_nonneg _
        have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add]; ring_nf
        have h2 : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by rw [sq, ← Real.exp_add]; ring_nf
        have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      have hsinh_ge : ∀ u : ℝ, 0 ≤ u → u ≤ Real.sinh u := fun u hu => by
        have hm : MonotoneOn (fun t : ℝ => Real.sinh t - t) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (Real.continuous_sinh.sub continuous_id).continuousOn
            (fun t _ => ((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt)
            (fun t _ => by
              rw [((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)).deriv]
              linarith [hcosh_ge1 t])
        have := hm (by simp) hu hu
        simpa using this
      have hcosh : 1 + (1 / c) ^ 2 / 2 ≤ Real.cosh (1 / c) := by
        let g : ℝ → ℝ := fun u => Real.cosh u - (1 + u ^ 2 / 2)
        have hd_g : ∀ t : ℝ, HasDerivAt g (Real.sinh t - t) t := fun t => by
          have h1 := Real.hasDerivAt_cosh t
          have h2 : HasDerivAt (fun u : ℝ => 1 + u ^ 2 / 2) t t := by
            have h := ((hasDerivAt_pow 2 t).div_const 2).const_add 1
            have hval : ((2 : ℕ) * t ^ (2 - 1)) / 2 = t := by norm_num
            rwa [hval] at h
          exact h1.fun_sub h2
        have hm : MonotoneOn g (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun t _ => (hd_g t).continuousAt.continuousWithinAt)
            (fun t _ => (hd_g t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              have ht0 : 0 ≤ t := by simpa [interior_Ici] using (interior_subset ht)
              rw [(hd_g t).deriv]; linarith [hsinh_ge t ht0])
        have h := hm (by simp) (by positivity : (0 : ℝ) ≤ 1 / c) (by positivity : (0 : ℝ) ≤ 1 / c)
        simp only [g, Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, sub_self] at h
        linarith
      have hc_ge : c * (1 + (1 / c) ^ 2 / 2) = c + 1 / (2 * c) := by field_simp
      have hamgm : 1 < c + 1 / (2 * c) := by
        have : 2 * c * (c + 1 / (2 * c)) = 2 * c ^ 2 + 1 := by field_simp
        nlinarith [sq_nonneg (c - 1 / 2)]
      nlinarith
    have heven : catenoid c (-1) = catenoid c 1 := by
      unfold catenoid; rw [neg_div, Real.cosh_neg]
    exact ⟨hd1_all z, hd2, hode, hgt1, heven⟩
  · -- (4) Smooth Dirichlet neck profile curvature at the waist
    intro ε hε
    have hd1_all : ∀ s : ℝ, HasDerivAt (neckProf ε) (6 * ε * s * (1 - s ^ 2) ^ 2) s := fun s => by
      unfold neckProf
      have hinner : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * s) s := by
        have h := (hasDerivAt_pow 2 s).const_sub 1
        have hval : -((2 : ℕ) * s ^ (2 - 1)) = -2 * s := by norm_num
        rwa [hval] at h
      have hcube : HasDerivAt (fun u : ℝ => (1 - u ^ 2) ^ 3) (3 * (1 - s ^ 2) ^ 2 * (-2 * s)) s := by
        have h := hinner.fun_pow 3
        have hval : (3 : ℕ) * (1 - s ^ 2) ^ (3 - 1) * (-2 * s) = 3 * (1 - s ^ 2) ^ 2 * (-2 * s) := by
          norm_num
        rwa [hval] at h
      have hfull := (hcube.const_mul ε).const_sub 1
      have hval : -(ε * (3 * (1 - s ^ 2) ^ 2 * (-2 * s))) = 6 * ε * s * (1 - s ^ 2) ^ 2 := by ring
      rwa [hval] at hfull
    have hderiv_eq : (fun s : ℝ => deriv (neckProf ε) s) = fun s => 6 * ε * s * (1 - s ^ 2) ^ 2 := by
      ext s; exact (hd1_all s).deriv
    have hd2 : HasDerivAt (fun s : ℝ => deriv (neckProf ε) s) (6 * ε) 0 := by
      rw [hderiv_eq]
      have h1 : HasDerivAt (fun s : ℝ => 6 * ε * s) (6 * ε) 0 := by
        have h := (hasDerivAt_id' (0 : ℝ)).const_mul (6 * ε)
        have hval : 6 * ε * 1 = 6 * ε := by ring
        rwa [hval] at h
      have h2 : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2) 0 0 := by
        have hi : HasDerivAt (fun s : ℝ => 1 - s ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_sub 1
        simpa using hi.fun_pow 2
      have hm := h1.fun_mul h2
      simpa using hm
    refine ⟨by simp [neckProf], by simp [neckProf], ?_, ?_, hd2.deriv, by rw [hd2.deriv]; linarith⟩
    · rw [(hd1_all 1).deriv]; ring
    · rw [(hd1_all 0).deriv]; ring
