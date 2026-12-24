import OMAStatements.S_mo_128072

/-!
Liviu Nicolaescu's criterion is positivity of the leading part on the unit
sphere (https://mathoverflow.net/questions/128072). The first Lean proof and
the monomial scaling calculation below are due to @joaonevess.
https://github.com/lefttosolve2/open-math-agents/blob/37d6b6efa9fa9ef9d6abcd62ed78c6a8a73a9975/proofs/mo-128072.lean

Homogenize using the inverse radius as an extra coordinate. At inverse radius
zero we recover the leading part. Compactness makes its positivity persist in
one neighborhood of zero for every direction at once.
-/

open MvPolynomial Metric Bornology Filter Topology

private lemma eval_scale {n k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (h : p.IsHomogeneous k) (r : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    eval (fun j => (r • u) j) p = r ^ k * eval (fun j => u j) p := by
  simp only [eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support ha]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_128072.main := by
  classical
  intro n p hp
  let E := EuclideanSpace ℝ (Fin n)
  let d := p.totalDegree
  let q (i : ℕ) (u : E) := eval (fun j => u j) (homogeneousComponent i p)
  let H (z : ℝ × E) := ∑ i ∈ Finset.range (d + 1), z.1 ^ (d - i) * q i z.2
  have cont (i : ℕ) : Continuous (q i) := (homogeneousComponent i p).continuous_eval.comp
    (continuous_pi fun j => PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j)
  have hH : Continuous H := continuous_finsetSum _ fun i _ =>
    (continuous_fst.pow _).mul ((cont i).comp continuous_snd)
  have atZero (u : E) : H (0, u) = q d u := by
    change (∑ i ∈ Finset.range (d + 1), (0 : ℝ) ^ (d - i) * q i u) = _
    rw [Finset.sum_eq_single d]
    · simp
    · intro i hi hne
      have : d - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
      simp [this]
    · simp
  have near : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ u ∈ sphere (0 : E) 1, 0 < H (r, u) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro u hu
    apply hH.continuousAt.eventually
    apply lt_mem_nhds
    rw [atZero]
    exact hp u (by simpa only [mem_sphere, dist_zero_right] using hu)
  have scale (r : ℝ) (u : E) (i : ℕ) : q i (r • u) = r ^ i * q i u :=
    eval_scale (homogeneousComponent_isHomogeneous i p) r u
  have rescale (r : ℝ) (x : E) : H (r, r • x) = r ^ d * eval (fun j => x j) p := by
    have total := congrArg (eval fun j => x j) (sum_homogeneousComponent p)
    rw [← total, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [Prod.fst, Prod.snd]
    rw [scale, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by have := Finset.mem_range.mp hi; omega)]
  change ∀ᶠ x : E in cobounded E, ¬ eval (fun j => x j) p ≤ 0
  filter_upwards [(tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).eventually near,
      tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with x hx hnorm
  have unit : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
      inv_mul_cancel₀ hnorm.ne']
  have positive : 0 < H (‖x‖⁻¹, ‖x‖⁻¹ • x) := hx _ unit
  rw [rescale] at positive
  exact not_le.mpr (pos_of_mul_pos_right positive (by positivity))
