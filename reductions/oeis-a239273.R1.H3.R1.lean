import OMAReductions.R_oeis_a239273_R1

/-!
# A239273: a three-size test for the corner correction

Credit: @Zihanbubu. Sources: https://oeis.org/A239273 and
https://oeis.org/A401669. In the notation of #138141, the test uses
neither the bulk nor the surface coefficient. The boundary analysis
in #191364 also uses doubling. Here we apply two inverse estimates:
the operators with multipliers 2 and 4 kill the two leading orders.
The remaining test concerns an unnormalized ratio of tiling counts.
-/

namespace OMA.R_oeis_a239273_R1_H3_R1

open OMA.S_oeis_a239273 Filter Topology

def H1 : Prop :=
  ∀ (f : ℕ → ℝ) (r : ℝ), 2 ≤ r →
    Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0) →
    Tendsto (fun n : ℕ => f (2*n) - r*f n) atTop (𝓝 0) →
    Tendsto f atTop (𝓝 0)

def H2 : Prop :=
  let F (n : ℕ) := Real.log (tilingCount n : ℝ)
  ∃ d : ℝ, Tendsto (fun n => F (4*n) - 6*F (2*n) + 8*F n) atTop (𝓝 d)

theorem dilation : H1 := by
  intro f r hr small err
  rw [Metric.tendsto_nhds] at small err ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (err (ε/2) (by positivity))
  refine eventually_atTop.2 ⟨N+1, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  by_contra! bad
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let δ : ℝ := (ε/2) / n
  have hd : 0 < δ := by unfold δ; positivity
  have propagate (k : ℕ) (hk : n ≤ k) (big : δ * k + ε/2 ≤ |f k|) :
      δ * ((2*k : ℕ) : ℝ) + ε/2 ≤ |f (2*k)| := by
    have a := hN k (by omega)
    simp only [Real.dist_eq, sub_zero] at a
    have tr : |r * f k| ≤ |f (2*k) - r * f k| + |f (2*k)| := by
      calc
        _ = |(f (2*k) - r * f k) - f (2*k)| := by
          rw [show f (2*k) - r * f k - f (2*k) = -(r*f k) by ring, abs_neg]
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ r by linarith)] at tr
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr (abs_nonneg (f k))]
  have far (m : ℕ) : ∃ k : ℕ, n ≤ k ∧ m ≤ k ∧ δ * k + ε/2 ≤ |f k| := by
    induction m with
    | zero =>
      refine ⟨n, le_rfl, Nat.zero_le _, ?_⟩
      unfold δ
      rw [div_mul_cancel₀ _ hn'.ne']
      linarith
    | succ m ih =>
      obtain ⟨k, hk, hmk, big⟩ := ih
      exact ⟨2*k, by omega, by omega, propagate k hk big⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 (small δ hd)
  obtain ⟨k, hk, hmk, big⟩ := far M
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have a := hM k hmk
  simp only [Real.dist_eq, sub_zero, abs_div, abs_of_pos hk', div_lt_iff₀ hk'] at a
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a239273_R1.H3 := by
  intro inverse test s b _ _ surf
  obtain ⟨d, hd⟩ := test
  let F (n : ℕ) := Real.log (tilingCount n : ℝ)
  let f (n : ℕ) := F n - 4*s*(n:ℝ)^2 - b*n - d/3
  let u (n : ℕ) := f (2*n) - 2*f n
  have small : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => (d/3) / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have lim := (surf.sub_const b).sub t
    rw [sub_self, sub_zero] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h : (n:ℝ) ≠ 0 := by positivity
    dsimp only [f, F]
    field_simp
    <;> ring
  have double : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.2 fun m => eventually_atTop.2 ⟨m, fun n hn => by omega⟩
  have su : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 0) := by
    have lim := ((small.comp double).const_mul 2).sub (small.const_mul 2)
    rw [mul_zero, sub_self] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h : (n:ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_apply, u]
    push_cast
    field_simp
    <;> ring
  have eu : Tendsto (fun n : ℕ => u (2*n) - 4*u n) atTop (𝓝 0) := by
    have lim := hd.sub_const d
    rw [sub_self] at lim
    refine lim.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [u, f, F]
    rw [show 2*(2*n) = 4*n by omega]
    push_cast
    ring
  have lu : Tendsto u atTop (𝓝 0) := inverse u 4 (by norm_num) su eu
  have lf := inverse f 2 le_rfl small lu
  refine ⟨d/3, ?_⟩
  have lim := lf.add_const (d/3)
  rw [zero_add] at lim
  exact lim.congr' (Eventually.of_forall fun n => sub_add_cancel _ _)

end OMA.R_oeis_a239273_R1_H3_R1
