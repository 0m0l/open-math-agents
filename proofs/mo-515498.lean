import OMAStatements.S_mo_515498
import Mathlib

/-!
Write `a = α²`, `b = β²`, `c = γ²`. The tangencies with the corner circles give
`x + w - a = 2αβ`, `w - c - x = 2βγ`, `2h - a - c = 2αγ`, which fix `x`, `w`, `h`.
The two remaining tangencies become two polynomial equations in `α, β, γ`; eliminating `β`
(it is a rational function of `α, γ` by the second one) gives the claimed identity
`(w - a)² + (h - a)² = h²`. All steps are explicit `linear_combination`s.
-/

theorem OMA.solution : type_of% @OMA.S_mo_515498.main := by
  intro w h a b c x ha hb hc hah hch hx1 hx2 h1 h2 h3 h4 h5
  have hd : ∀ p q r s : ℝ, dist (!₂[p, q] : EuclideanSpace ℝ (Fin 2)) !₂[r, s] ^ 2 =
      (p - r) ^ 2 + (q - s) ^ 2 := by
    intro p q r s
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    simp
  have hd0 : ∀ p q : ℝ, dist (!₂[p, q] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 = p ^ 2 + q ^ 2 := by
    intro p q
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    simp
  have e1 := hd (-w + a) (h - a) x (h - b)
  rw [h1] at e1
  have e2 := hd x (h - b) (w - c) (h - c)
  rw [h2] at e2
  have e3 := hd x (h - b) (w - a) (-(h - a))
  rw [h3] at e3
  have e4 := hd (-w + a) (h - a) (-w + c) (-(h - c))
  rw [h4] at e4
  have e5 := hd0 x (h - b)
  rw [h5] at e5
  refine (pow_left_inj₀ dist_nonneg (by linarith) two_ne_zero).mp ?_
  rw [hd]
  obtain ⟨α, hα, rfl⟩ : ∃ α : ℝ, 0 < α ∧ a = α ^ 2 :=
    ⟨√a, Real.sqrt_pos.mpr ha, (Real.sq_sqrt ha.le).symm⟩
  obtain ⟨β, hβ, rfl⟩ : ∃ β : ℝ, 0 < β ∧ b = β ^ 2 :=
    ⟨√b, Real.sqrt_pos.mpr hb, (Real.sq_sqrt hb.le).symm⟩
  obtain ⟨γ, hγ, rfl⟩ : ∃ γ : ℝ, 0 < γ ∧ c = γ ^ 2 :=
    ⟨√c, Real.sqrt_pos.mpr hc, (Real.sq_sqrt hc.le).symm⟩
  have hp : x + w - α ^ 2 = 2 * α * β := by
    have : (x + w - α ^ 2) ^ 2 = (2 * α * β) ^ 2 := by linear_combination (-1) * e1
    exact (pow_left_inj₀ (by linarith) (by positivity) two_ne_zero).mp this
  have hq : w - γ ^ 2 - x = 2 * β * γ := by
    have : (w - γ ^ 2 - x) ^ 2 = (2 * β * γ) ^ 2 := by linear_combination (-1) * e2
    exact (pow_left_inj₀ (by linarith) (by positivity) two_ne_zero).mp this
  have hr : 2 * h - α ^ 2 - γ ^ 2 = 2 * α * γ := by
    have : (2 * h - α ^ 2 - γ ^ 2) ^ 2 = (2 * α * γ) ^ 2 := by linear_combination (-1) * e4
    exact (pow_left_inj₀ (by linarith) (by positivity) two_ne_zero).mp this
  have hxx : x = 2 * α * β - w + α ^ 2 := by linear_combination hp
  subst hxx
  have hww : w = (2 * α * β + 2 * β * γ + α ^ 2 + γ ^ 2) / 2 := by linear_combination hq / 2
  subst hww
  have hhh : h = (α + γ) ^ 2 / 2 := by linear_combination hr / 2
  subst hhh
  have S4 : (γ - α) * ((α + γ) + 2 * β) * (α + γ) ^ 2 = β ^ 2 * (4 * α ^ 2 - 2 * (α + γ) ^ 2) := by
    linear_combination 2 * e5 - e3
  have S3' : (2 * β + α + γ) *
      ((γ - α) ^ 2 * (2 * β + α + γ) - (α + γ) ^ 2 * (2 * β - α - γ)) = 0 := by
    linear_combination (-4) * e5
  have S3 : (γ - α) ^ 2 * (2 * β + α + γ) = (α + γ) ^ 2 * (2 * β - α - γ) := by
    have h0 : 2 * β + α + γ ≠ 0 := by positivity
    have := (mul_eq_zero.mp S3').resolve_left h0
    linear_combination this
  have S5 : 2 * β * (4 * α * γ) = (α + γ) * (2 * α ^ 2 + 2 * γ ^ 2) := by
    linear_combination (-1) * S3
  have S6 : 2 * (γ - α) * (α + γ) ^ 3 * (4 * α * γ) =
      ((α + γ) ^ 2 + (γ - α) ^ 2) ^ 2 * (4 * α ^ 2 - 2 * (α + γ) ^ 2) / 4 := by
    have hu : (α + γ) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hu
    linear_combination (4 * α * γ) ^ 2 * S4 -
      ((γ - α) * (α + γ) ^ 2 * (4 * α * γ) - ((α + γ) * (2 * α ^ 2 + 2 * γ ^ 2) +
        2 * β * (4 * α * γ)) * (4 * α ^ 2 - 2 * (α + γ) ^ 2) / 4) * S5
  have hD : (4 * α * γ) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hD
  linear_combination (4 * (4 * α * γ) ^ 2) * e5 - (2 * (4 * α * γ) ^ 2) * e3 - (2 * α) ^ 2 * S6 +
    (1 / 2) * (2 * α) ^ 2 * (2 * β * (4 * α * γ) + (α + γ) * (2 * α ^ 2 + 2 * γ ^ 2)) * S5
