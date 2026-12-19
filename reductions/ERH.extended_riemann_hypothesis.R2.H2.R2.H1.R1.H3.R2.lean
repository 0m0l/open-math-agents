import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1
import Mathlib

/-!
# A one-sided boundary test for primitive character L-functions

For each integer k, use the weight (z - k i)⁻². The polynomial approximant
may vary with k and with the accuracy. We test only an upper bound on the
real part of the weighted error at rational heights on one vertical line.

Linear growth controls the circular arc of a large half disk, even though
there is no uniform bound on the coefficients of the approximants. The
maximum modulus principle applied to the exponential propagates the upper
bound. At a zero, the polynomial disappears. Rounding the height to k
makes the real part of the remaining weight strictly positive throughout
the open half strip of interest at that height.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R2

open Complex Metric Set

/-- Linear growth to the right of the critical line. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 / 2 < z.re → ‖χ.LFunction z‖ ≤ C * (1 + ‖z‖)

/-- One-sided approximation along vertical lines approaching the critical line.
Only the samples at rational heights are required. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ k : ℤ, ∀ ε : ℝ, 0 < ε →
      ∃ (σ : ℝ) (N : ℕ) (a : ℕ → ℂ), 1 / 2 < σ ∧ σ < 1 / 2 + ε ∧
        ∀ t : ℚ, let z : ℂ := σ + (t : ℝ) * I
                 let P := ∑ j ∈ Finset.range N, a j * ((j + 1 : ℕ) : ℂ) ^ (-z)
                 ((1 - χ.LFunction z * P) / (z - k * I)^2).re ≤ ε

lemma poly_diff (N : ℕ) (a : ℕ → ℂ) : Differentiable ℂ
    (fun z : ℂ => ∑ j ∈ Finset.range N, a j * ((j + 1 : ℕ) : ℂ) ^ (-z)) := by
  intro z
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have hn : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact (differentiableAt_const (a j)).mul
    (differentiableAt_id.neg.const_cpow (Or.inl hn))

lemma poly_bound (N : ℕ) (a : ℕ → ℂ) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖∑ j ∈ Finset.range N, a j * ((j + 1 : ℕ) : ℂ) ^ (-z)‖ ≤ ∑ j ∈ Finset.range N, ‖a j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos j), neg_re]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_cast; omega) (neg_nonpos.mpr hz))

/-- The real part of a quadratic reciprocal has the desired sign in a cone. -/
lemma weight_pos (s : ℂ) (hs : 1 / 2 < s.re) :
    0 < (1 / (s - (round s.im : ℂ) * I)^2).re := by
  let w := s - (round s.im : ℂ) * I
  have hw : w.re = s.re := by simp [w]
  have hi : |w.im| < w.re := by
    rw [hw]
    simpa [w] using (abs_sub_round s.im).trans_lt hs
  have hp : 0 < (w^2).re := by
    rw [sq, Complex.mul_re]
    nlinarith [sq_abs w.im, abs_nonneg w.im]
  have hn : w^2 ≠ 0 := fun e => by simp [e] at hp
  change 0 < (1 / w^2).re
  simpa only [Complex.div_re, one_re, one_im, one_mul, zero_mul, zero_div, add_zero]
    using (div_pos hp (Complex.normSq_pos.mpr hn))

lemma propagate (g : ℂ → ℂ) (hg : Differentiable ℂ g) (b : ℂ) (hb : b.re = 0)
    (σ ε B : ℝ) (hσ : 0 < σ) (hε : 0 < ε) (hB : 0 ≤ B)
    (growth : ∀ z : ℂ, σ ≤ z.re → ‖g z‖ ≤ B * (1 + ‖z - b‖))
    (edge : ∀ t : ℚ, let z : ℂ := σ + (t : ℝ) * I
                     (g z / (z - b)^2).re ≤ ε)
    (s : ℂ) (hs : σ ≤ s.re) : (g s / (s - b)^2).re ≤ ε := by
  let f := fun z : ℂ => g z / (z - b)^2
  have df (z : ℂ) (hz : σ ≤ z.re) : DifferentiableAt ℂ f z := by
    have hn : z ≠ b := by intro e; rw [e, hb] at hz; linarith
    exact (hg z).div ((differentiableAt_id.sub_const b).pow 2) (pow_ne_zero _ (sub_ne_zero.mpr hn))
  let v := fun t : ℝ => (σ : ℂ) + t * I
  have cv : Continuous v := by unfold v; fun_prop
  have cf : Continuous (fun t => (f (v t)).re) := by
    apply Complex.continuous_re.comp
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (df (v t) (by simp [v])).continuousAt.comp (cv.continuousAt)
  have line (t : ℝ) : (f (v t)).re ≤ ε :=
    Rat.denseRange_cast.induction_on (p := fun x : ℝ => (f (v x)).re ≤ ε)
      t (isClosed_le cf continuous_const) edge
  let R := max (max 1 ‖s - b‖) (2 * B / ε)
  have hR : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR' : 2 * B ≤ R * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
  have arc (z : ℂ) (hz : σ ≤ z.re) (he : ‖z - b‖ = R) : (f z).re ≤ ε := by
    refine (re_le_norm _).trans ?_
    dsimp only [f]
    rw [norm_div, norm_pow, he, div_le_iff₀ (by nlinarith : 0 < R^2)]
    refine (growth z hz).trans ?_
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hR' (by linarith : 0 ≤ R)]
  let U := {z : ℂ | σ ≤ z.re} ∩ closedBall b R
  have closed : IsClosed U :=
    (isClosed_le continuous_const Complex.continuous_re).inter isClosed_closedBall
  have D : DifferentiableOn ℂ (fun z => Complex.exp (f z)) (closure U) := by
    rw [closed.closure_eq]
    exact fun z hz => (df z hz.1).cexp.differentiableWithinAt
  have bd : Bornology.IsBounded U := isBounded_closedBall.subset inter_subset_right
  have mem : s ∈ closure U := by
    rw [closed.closure_eq]
    exact ⟨hs, mem_closedBall.mpr (by
      rw [dist_eq_norm]
      exact (le_max_right _ _).trans (le_max_left _ _))⟩
  suffices h : ‖Complex.exp (f s)‖ ≤ Real.exp ε by
    rwa [Complex.norm_exp, Real.exp_le_exp] at h
  refine Complex.norm_le_of_forall_mem_frontier_norm_le bd D.diffContOnCl ?_ mem
  intro z hz
  rw [Complex.norm_exp, Real.exp_le_exp]
  have hz' := frontier_subset_closure hz
  rw [closed.closure_eq] at hz'
  rcases eq_or_lt_of_le (show σ ≤ z.re from hz'.1) with he | he
  · have hv : v z.im = z := by simp only [v, he, re_add_im]
    simpa only [hv] using line z.im
  · refine arc z he.le (le_antisymm (by simpa [dist_eq_norm] using hz'.2) ?_)
    by_contra! hlt
    have hi : z ∈ {w : ℂ | σ < w.re} ∩ ball b R :=
      ⟨he, mem_ball.mpr (by rwa [dist_eq_norm])⟩
    have sub : {w : ℂ | σ < w.re} ∩ ball b R ⊆ U :=
      fun w hw => ⟨(show σ < w.re from hw.1).le, ball_subset_closedBall hw.2⟩
    exact hz.2 (interior_maximal sub ((Complex.isOpen_re_gt σ).inter isOpen_ball) hi)

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1.H3 := by
  intro h₁ h₂ q _ hq χ hχ s hs _ hzero
  have hn : χ ≠ 1 := by
    intro e
    change χ.conductor = q at hχ
    rw [e, DirichletCharacter.conductor_one] at hχ
    omega
  have hd := DirichletCharacter.differentiable_LFunction hn
  obtain ⟨C, hC, hL⟩ := h₁ q hq χ hχ
  let k := round s.im
  let b := (k : ℂ) * I
  let d := (1 / (s - b)^2).re
  have hp : 0 < d := weight_pos s hs
  obtain ⟨ε, he, he'⟩ := exists_between (lt_min hp (sub_pos.mpr hs))
  obtain ⟨σ, N, a, hσ, hσ', hedge⟩ := h₂ q hq χ hχ k ε he
  let P := fun z : ℂ => ∑ j ∈ Finset.range N, a j * ((j + 1 : ℕ) : ℂ) ^ (-z)
  let g := fun z : ℂ => 1 - χ.LFunction z * P z
  let A := ∑ j ∈ Finset.range N, ‖a j‖
  have hA : 0 ≤ A := by unfold A; positivity
  let B := 1 + C * (1 + ‖b‖) * A
  have hB : 0 ≤ B := by unfold B; positivity
  have hg : Differentiable ℂ g := (hd.mul (poly_diff N a)).const_sub 1
  have growth (z : ℂ) (hz : σ ≤ z.re) : ‖g z‖ ≤ B * (1 + ‖z - b‖) := by
    have ht : 1 + ‖z‖ ≤ (1 + ‖b‖) * (1 + ‖z - b‖) := by
      nlinarith [norm_le_norm_sub_add z b, mul_nonneg (norm_nonneg b) (norm_nonneg (z - b))]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    calc
      _ ≤ 1 + C * ((1 + ‖b‖) * (1 + ‖z - b‖)) * A :=
        add_le_add le_rfl (mul_le_mul
          ((hL z (hσ.trans_le hz)).trans (mul_le_mul_of_nonneg_left ht hC))
          (poly_bound N a z (by linarith)) (norm_nonneg _) (by positivity))
      _ ≤ B * (1 + ‖z - b‖) := by unfold B; linarith [norm_nonneg (z - b)]
  have bound := propagate g hg b (by simp [b]) σ ε B (by linarith) he hB growth hedge s
    (by linarith [lt_min_iff.mp he' |>.2])
  have hgs : g s = 1 := by simp [g, hzero]
  rw [hgs] at bound
  exact (not_lt_of_ge (show d ≤ ε from bound)) (lt_min_iff.mp he').1

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R2
