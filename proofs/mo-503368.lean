import OMAStatements.S_mo_503368
import Mathlib

open OMA.S_mo_503368

private lemma deriv_hypPot_y (x y : ℝ) :
    deriv (fun t : ℝ => hypPot x t) y = y / x := by
  unfold hypPot
  have h := ((hasDerivAt_pow 2 y).div_const (2 * x)).const_add (-Real.log x)
  have hv : (2 : ℕ) * y ^ (2 - 1) / (2 * x) = y / x := by
    by_cases hx : x = 0
    · subst hx; simp
    · norm_num; field_simp [hx]
  exact (hv ▸ h).deriv

private lemma deriv_hypPot_x (x y : ℝ) (hx : 0 < x) :
    deriv (fun t : ℝ => hypPot t y) x = -1 / x - y ^ 2 / (2 * x ^ 2) := by
  unfold hypPot
  have h1 : HasDerivAt (fun t : ℝ => -Real.log t) (-1 / x) x := by
    have h := (Real.hasDerivAt_log hx.ne').fun_neg
    have hv : -x⁻¹ = -1 / x := by ring
    rwa [hv] at h
  have h2 : HasDerivAt (fun t : ℝ => y ^ 2 / (2 * t)) (-y ^ 2 / (2 * x ^ 2)) x := by
    have hden : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    have h := (hasDerivAt_const x (y ^ 2)).fun_div hden (by positivity)
    have hv : (0 * (2 * x) - y ^ 2 * 2) / (2 * x) ^ 2 = -y ^ 2 / (2 * x ^ 2) := by
      field_simp [hx.ne']; ring
    rwa [hv] at h
  have hs := h1.add h2
  have hv : -1 / x + -y ^ 2 / (2 * x ^ 2) = -1 / x - y ^ 2 / (2 * x ^ 2) := by ring
  exact (hv ▸ hs).deriv

theorem OMA.solution : type_of% @OMA.S_mo_503368.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Average Levi-Civita metric compatibility for dual connections
    intro n g dYZ dZY Y Z nY nZ nsY nsZ hsym h1 h2 heq
    have havg : g ((1 / 2 : ℝ) • (nY + nsY)) Z + g Y ((1 / 2 : ℝ) • (nZ + nsZ)) =
        (g nY Z + g Y nsZ) / 2 + (g nZ Y + g Z nsY) / 2 := by
      simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      rw [hsym nsY Z, hsym Y nZ]
      ring
    rw [havg, ← h1, ← h2, heq]; ring
  · -- (2) Hessian matrix of hypPot(x, y) = -log x + y² / (2 x)
    intro x y hx
    dsimp only
    have hgxx : deriv (fun s => deriv (fun t => hypPot t y) s) x =
        1 / x ^ 2 + y ^ 2 / x ^ 3 := by
      have hev : (fun s => deriv (fun t => hypPot t y) s) =ᶠ[nhds x]
          fun s => -1 / s - y ^ 2 / (2 * s ^ 2) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
        exact deriv_hypPot_x s y hs
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun s : ℝ => -1 / s) (1 / x ^ 2) x := by
        have h := (hasDerivAt_const x (-1 : ℝ)).fun_div (hasDerivAt_id' x) hx.ne'
        have hv : (0 * x - -1 * 1) / x ^ 2 = 1 / x ^ 2 := by ring
        rwa [hv] at h
      have h2 : HasDerivAt (fun s : ℝ => y ^ 2 / (2 * s ^ 2)) (-(y ^ 2 / x ^ 3)) x := by
        have hden : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * x) x := by
          have h := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
          have hv : (2 : ℝ) * ((2 : ℕ) * x ^ (2 - 1)) = 4 * x := by norm_num; ring
          rwa [hv] at h
        have h := (hasDerivAt_const x (y ^ 2)).fun_div hden (by positivity)
        have hv : (0 * (2 * x ^ 2) - y ^ 2 * (4 * x)) / (2 * x ^ 2) ^ 2 = -(y ^ 2 / x ^ 3) := by
          field_simp [hx.ne']; ring
        rwa [hv] at h
      have hs := h1.sub h2
      have hv : 1 / x ^ 2 - -(y ^ 2 / x ^ 3) = 1 / x ^ 2 + y ^ 2 / x ^ 3 := by ring
      exact (hv ▸ hs).deriv
    have hgxy : deriv (fun s => deriv (fun t => hypPot s t) y) x = -y / x ^ 2 := by
      have hfn : (fun s => deriv (fun t => hypPot s t) y) = fun s => y / s :=
        funext fun s => deriv_hypPot_y s y
      rw [hfn]
      have h := (hasDerivAt_const x y).fun_div (hasDerivAt_id' x) hx.ne'
      have hv : (0 * x - y * 1) / x ^ 2 = -y / x ^ 2 := by ring
      exact (hv ▸ h).deriv
    have hgyy : deriv (fun s => deriv (fun t => hypPot x t) s) y = 1 / x := by
      have hfn : (fun s => deriv (fun t => hypPot x t) s) = fun s => s / x :=
        funext fun s => deriv_hypPot_y x s
      rw [hfn]
      have h := (hasDerivAt_id' y).div_const x
      exact h.deriv
    have hdet : (1 / x ^ 2 + y ^ 2 / x ^ 3) * (1 / x) - (-y / x ^ 2) ^ 2 = 1 / x ^ 3 := by
      field_simp [hx.ne']; ring
    refine ⟨hgxx, hgxy, hgyy, ?_, ?_, ?_, ?_⟩
    · rw [hgxx]; positivity
    · rw [hgyy]; positivity
    · rw [hgxx, hgxy, hgyy, hdet]
    · rw [hgxx, hgxy, hgyy, hdet]; positivity
  · -- (3) Exact Codazzi symmetry ∂_x g_{yy} = ∂_y g_{xy}
    intro x y hx
    have hlhs : deriv (fun s => deriv (fun t => deriv (fun u => hypPot s u) t) y) x = -1 / x ^ 2 := by
      have hfn : (fun s => deriv (fun t => deriv (fun u => hypPot s u) t) y) = fun s => 1 / s :=
        funext fun s => by
          have h1 : (fun t => deriv (fun u => hypPot s u) t) = fun t => t / s :=
            funext fun t => deriv_hypPot_y s t
          rw [h1]
          exact ((hasDerivAt_id' y).div_const s).deriv
      rw [hfn]
      have h := (hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x) hx.ne'
      have hv : (0 * x - 1 * 1) / x ^ 2 = -1 / x ^ 2 := by ring
      exact (hv ▸ h).deriv
    have hrhs : deriv (fun s => deriv (fun t => deriv (fun u => hypPot t u) s) x) y = -1 / x ^ 2 := by
      have hfn : (fun s => deriv (fun t => deriv (fun u => hypPot t u) s) x) = fun s => -s / x ^ 2 :=
        funext fun s => by
          have h1 : (fun t => deriv (fun u => hypPot t u) s) = fun t => s / t :=
            funext fun t => deriv_hypPot_y t s
          rw [h1]
          have h := (hasDerivAt_const x s).fun_div (hasDerivAt_id' x) hx.ne'
          have hv : (0 * x - s * 1) / x ^ 2 = -s / x ^ 2 := by ring
          exact (hv ▸ h).deriv
      rw [hfn]
      have h := ((hasDerivAt_id' y).fun_neg).div_const (x ^ 2)
      exact h.deriv
    rw [hlhs, hrhs]
  · -- (4) 1D Legendre dual derivative (f^* )'(y₀) = x₀
    intro f df ddf g x₀ y₀ hf hdf hddf hg hinv hgx
    have hfg : HasDerivAt (fun y => f (g y)) (df x₀ * (ddf x₀)⁻¹) y₀ := by
      have h := (hgx ▸ hf).comp y₀ hg
      rw [hgx] at h
      exact h
    have hmul : HasDerivAt (fun y => g y * y) ((ddf x₀)⁻¹ * y₀ + g y₀ * 1) y₀ :=
      hg.fun_mul (hasDerivAt_id' y₀)
    have hsub := hmul.sub hfg
    have hy0 : df x₀ = y₀ := by rw [← hgx]; exact hinv y₀
    have hv : (ddf x₀)⁻¹ * y₀ + g y₀ * 1 - df x₀ * (ddf x₀)⁻¹ = x₀ := by
      rw [hgx, hy0]; ring
    exact hv ▸ hsub
