import OMAStatements.S_oeis_a350000

open OMA.S_oeis_a350000
open scoped Pointwise

namespace OMA.P_oeis_a350000

/-- Real inner product on `ℂ`. -/
def dot (u z : ℂ) : ℝ := u.re * z.re + u.im * z.im

lemma dot_add_right (u z₁ z₂ : ℂ) : dot u (z₁ + z₂) = dot u z₁ + dot u z₂ := by
  simp only [dot, Complex.add_re, Complex.add_im]; ring

lemma dot_add_left (u₁ u₂ z : ℂ) : dot (u₁ + u₂) z = dot u₁ z + dot u₂ z := by
  simp only [dot, Complex.add_re, Complex.add_im]; ring

lemma dot_smul_right (u : ℂ) (r : ℝ) (z : ℂ) : dot u (r • z) = r * dot u z := by
  simp only [dot, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma dot_smul_left (r : ℝ) (u z : ℂ) : dot (r • u) z = r * dot u z := by
  simp only [dot, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma dot_zero_right (u : ℂ) : dot u 0 = 0 := by
  simp [dot]

lemma continuous_dot (u : ℂ) : Continuous (dot u) := by
  unfold dot
  fun_prop

/-- Fifth root of unity. -/
noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

/-- Vertices of the unit regular pentagon, indexed by `Fin 5`. -/
noncomputable def v (j : Fin 5) : ℂ := ζ ^ j.val

/-- Constants for the regular pentagon. -/
noncomputable def c1 : ℝ := (Real.sqrt 5 - 1) / 4
noncomputable def c2 : ℝ := -(Real.sqrt 5 + 1) / 4
noncomputable def ρ : ℝ := -(3 - Real.sqrt 5) / 2

lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]

lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]

lemma c1_pos : 0 < c1 := by
  unfold c1; linarith [sqrt5_gt_two]

lemma c1_lt_one : c1 < 1 := by
  unfold c1; linarith [sqrt5_lt_three]

lemma c2_neg : c2 < 0 := by
  unfold c2; linarith [sqrt5_gt_two]

lemma c2_lt_c1 : c2 < c1 := by
  unfold c1 c2; linarith [sqrt5_gt_two]

lemma ρ_neg : ρ < 0 := by
  unfold ρ; linarith [sqrt5_lt_three]

lemma ρ_ne_zero : ρ ≠ 0 := ne_of_lt ρ_neg

lemma ρ_pow_ne_zero (m : ℕ) : ρ ^ m ≠ 0 := pow_ne_zero m ρ_ne_zero

lemma ρ_mul_c2 : ρ * c2 = c1 := by
  unfold ρ c1 c2
  nlinarith [sqrt5_sq]

lemma one_sub_ρ_eq : 1 - ρ = 2 * (1 - c1) := by
  unfold ρ c1; ring

lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = c1 := by
  have h : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  unfold c1
  nlinarith [sqrt5_sq]

lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = c2 := by
  have h : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_five]
  unfold c2; ring

lemma sin_two_pi_div_five_pos : 0 < Real.sin (2 * Real.pi / 5) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [Real.pi_pos]

lemma sin_four_pi_div_five_pos : 0 < Real.sin (4 * Real.pi / 5) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [Real.pi_pos]

lemma ζ_eq_exp : ζ = Complex.exp ((2 * Real.pi / 5 : ℝ) * Complex.I) := by
  unfold ζ
  congr 1
  push_cast
  ring

lemma ζ_pow_eq_exp (k : ℕ) :
    ζ ^ k = Complex.exp ((k * (2 * Real.pi / 5) : ℝ) * Complex.I) := by
  rw [ζ_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma vertex_five_eq (k : ℕ) : vertex 5 k = ζ ^ k := by
  rw [vertex, ζ_pow_eq_exp]
  congr 1
  push_cast
  ring

lemma ζ_pow_five : ζ ^ 5 = 1 := by
  rw [ζ_pow_eq_exp]
  have h : ((5 : ℕ) * (2 * Real.pi / 5) : ℝ) * Complex.I = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma ζ_pow_mod (k : ℕ) : ζ ^ k = ζ ^ (k % 5) := by
  conv_lhs => rw [← Nat.div_add_mod k 5]
  rw [pow_add, pow_mul, ζ_pow_five, one_pow, one_mul]

lemma dot_exp_I (a b : ℝ) :
    dot (Complex.exp (a * Complex.I)) (Complex.exp (b * Complex.I)) = Real.cos (b - a) := by
  simp only [dot, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
  ring

lemma dot_ζ_mul (u z : ℂ) : dot (ζ * u) (ζ * z) = dot u z := by
  rw [ζ_eq_exp]
  simp only [dot, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi / 5)
  linear_combination (u.re * z.re + u.im * z.im) * hcs

lemma dot_ζ_pow_mul (k : ℕ) (u z : ℂ) : dot (ζ ^ k * u) (ζ ^ k * z) = dot u z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, mul_assoc, dot_ζ_mul, ih]

lemma dot_v_v (i j : Fin 5) :
    dot (v i) (v j) =
      if i = j then 1
      else if j = i + 1 ∨ i = j + 1 then c1
      else c2 := by
  have hcos : dot (v i) (v j) = Real.cos (((j.val : ℝ) - (i.val : ℝ)) * (2 * Real.pi / 5)) := by
    simp only [v, ζ_pow_eq_exp, dot_exp_I]
    congr 1; ring
  rw [hcos]
  fin_cases i <;> fin_cases j <;> simp
  all_goals
    first
    | exact cos_two_pi_div_five
    | (rw [Real.cos_neg]; exact cos_two_pi_div_five)
    | (rw [show (2 : ℝ) * (2 * Real.pi / 5) = 4 * Real.pi / 5 by ring]; exact cos_four_pi_div_five)
    | (rw [show -(2 : ℝ) * (2 * Real.pi / 5) = -(4 * Real.pi / 5) by ring, Real.cos_neg]; exact cos_four_pi_div_five)
    | (rw [show (3 : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub]; exact cos_four_pi_div_five)
    | (rw [show -(3 : ℝ) * (2 * Real.pi / 5) = -(2 * Real.pi - 4 * Real.pi / 5) by ring, Real.cos_neg, Real.cos_two_pi_sub]; exact cos_four_pi_div_five)
    | (rw [show (4 : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]; exact cos_two_pi_div_five)
    | (rw [show -(4 : ℝ) * (2 * Real.pi / 5) = -(2 * Real.pi - 2 * Real.pi / 5) by ring, Real.cos_neg, Real.cos_two_pi_sub]; exact cos_two_pi_div_five)
    | (rw [show ((2 : ℝ) - 1) * (2 * Real.pi / 5) = 2 * Real.pi / 5 by ring]; exact cos_two_pi_div_five)
    | (rw [show ((3 : ℝ) - 2) * (2 * Real.pi / 5) = 2 * Real.pi / 5 by ring]; exact cos_two_pi_div_five)
    | (rw [show ((4 : ℝ) - 3) * (2 * Real.pi / 5) = 2 * Real.pi / 5 by ring]; exact cos_two_pi_div_five)
    | (rw [show ((1 : ℝ) - 2) * (2 * Real.pi / 5) = -(2 * Real.pi / 5) by ring, Real.cos_neg]; exact cos_two_pi_div_five)
    | (rw [show ((2 : ℝ) - 3) * (2 * Real.pi / 5) = -(2 * Real.pi / 5) by ring, Real.cos_neg]; exact cos_two_pi_div_five)
    | (rw [show ((3 : ℝ) - 4) * (2 * Real.pi / 5) = -(2 * Real.pi / 5) by ring, Real.cos_neg]; exact cos_two_pi_div_five)
    | (rw [show ((3 : ℝ) - 1) * (2 * Real.pi / 5) = 4 * Real.pi / 5 by ring]; exact cos_four_pi_div_five)
    | (rw [show ((4 : ℝ) - 2) * (2 * Real.pi / 5) = 4 * Real.pi / 5 by ring]; exact cos_four_pi_div_five)
    | (rw [show ((1 : ℝ) - 3) * (2 * Real.pi / 5) = -(4 * Real.pi / 5) by ring, Real.cos_neg]; exact cos_four_pi_div_five)
    | (rw [show ((2 : ℝ) - 4) * (2 * Real.pi / 5) = -(4 * Real.pi / 5) by ring, Real.cos_neg]; exact cos_four_pi_div_five)
    | (rw [show ((4 : ℝ) - 1) * (2 * Real.pi / 5) = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub]; exact cos_four_pi_div_five)
    | (rw [show ((1 : ℝ) - 4) * (2 * Real.pi / 5) = -(2 * Real.pi - 4 * Real.pi / 5) by ring, Real.cos_neg, Real.cos_two_pi_sub]; exact cos_four_pi_div_five)

lemma v_add_eq (j k : Fin 5) : v (j + k) = ζ ^ j.val * v k := by
  simp only [v, ← pow_add, Fin.val_add]
  exact (ζ_pow_mod (j.val + k.val)).symm

lemma v_zero : v 0 = 1 := by simp [v]

lemma v_one_re : (v 1).re = c1 := by
  change (ζ ^ 1).re = c1
  rw [pow_one, ζ_eq_exp, Complex.exp_ofReal_mul_I_re, cos_two_pi_div_five]

lemma v_one_im : (v 1).im = Real.sin (2 * Real.pi / 5) := by
  change (ζ ^ 1).im = Real.sin (2 * Real.pi / 5)
  rw [pow_one, ζ_eq_exp, Complex.exp_ofReal_mul_I_im]

lemma v_four_re : (v 4).re = c1 := by
  change (ζ ^ 4).re = c1
  have h : ((4 : ℕ) * (2 * Real.pi / 5) : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 := by push_cast; ring
  rw [ζ_pow_eq_exp, Complex.exp_ofReal_mul_I_re, h, Real.cos_two_pi_sub, cos_two_pi_div_five]

lemma v_four_im : (v 4).im = -Real.sin (2 * Real.pi / 5) := by
  change (ζ ^ 4).im = -Real.sin (2 * Real.pi / 5)
  have h : ((4 : ℕ) * (2 * Real.pi / 5) : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 := by push_cast; ring
  rw [ζ_pow_eq_exp, Complex.exp_ofReal_mul_I_im, h, Real.sin_two_pi_sub]

lemma v_two_re : (v 2).re = c2 := by
  change (ζ ^ 2).re = c2
  have h : ((2 : ℕ) * (2 * Real.pi / 5) : ℝ) = 4 * Real.pi / 5 := by push_cast; ring
  rw [ζ_pow_eq_exp, Complex.exp_ofReal_mul_I_re, h, cos_four_pi_div_five]

lemma v_two_im : (v 2).im = Real.sin (4 * Real.pi / 5) := by
  change (ζ ^ 2).im = Real.sin (4 * Real.pi / 5)
  have h : ((2 : ℕ) * (2 * Real.pi / 5) : ℝ) = 4 * Real.pi / 5 := by push_cast; ring
  rw [ζ_pow_eq_exp, Complex.exp_ofReal_mul_I_im, h]

lemma v_three_re : (v 3).re = c2 := by
  change (ζ ^ 3).re = c2
  have h : ((3 : ℕ) * (2 * Real.pi / 5) : ℝ) = 2 * Real.pi - 4 * Real.pi / 5 := by push_cast; ring
  rw [ζ_pow_eq_exp, Complex.exp_ofReal_mul_I_re, h, Real.cos_two_pi_sub, cos_four_pi_div_five]

lemma v_three_im : (v 3).im = -Real.sin (4 * Real.pi / 5) := by
  change (ζ ^ 3).im = -Real.sin (4 * Real.pi / 5)
  have h : ((3 : ℕ) * (2 * Real.pi / 5) : ℝ) = 2 * Real.pi - 4 * Real.pi / 5 := by push_cast; ring
  rw [ζ_pow_eq_exp, Complex.exp_ofReal_mul_I_im, h, Real.sin_two_pi_sub]

lemma v_one_add_v_four : v 1 + v 4 = (2 * c1 : ℝ) • v 0 := by
  apply Complex.ext
  · simp [v_zero, v_one_re, v_four_re]; ring
  · simp [v_zero, v_one_im, v_four_im]

lemma v_two_add_v_three : v 2 + v 3 = (2 * c2 : ℝ) • v 0 := by
  apply Complex.ext
  · simp [v_zero, v_two_re, v_three_re]; ring
  · simp [v_zero, v_two_im, v_three_im]

lemma v_add_next_eq_smul (j : Fin 5) :
    v (j + 2) + v (j + 3) = (2 * c2 : ℝ) • v j := by
  have h := congr_arg (fun w => ζ ^ j.val * w) v_two_add_v_three
  simp only [mul_add, ← v_add_eq, v_zero, mul_one] at h
  rw [show ζ ^ j.val * ((2 * c2 : ℝ) • (1 : ℂ)) = (2 * c2 : ℝ) • v j by
    simp [v, Complex.real_smul, mul_comm]] at h
  exact h

lemma eq_of_dot_v1_v4 {z₁ z₂ : ℂ}
    (h1 : dot (v 1) z₁ = dot (v 1) z₂) (h4 : dot (v 4) z₁ = dot (v 4) z₂) : z₁ = z₂ := by
  simp only [dot, v_one_re, v_one_im, v_four_re, v_four_im] at h1 h4
  have hs := sin_two_pi_div_five_pos
  have hc := c1_pos
  apply Complex.ext
  · nlinarith
  · nlinarith

lemma eq_of_dot_v0_v1 {z₁ z₂ : ℂ}
    (h0 : dot (v 0) z₁ = dot (v 0) z₂) (h1 : dot (v 1) z₁ = dot (v 1) z₂) : z₁ = z₂ := by
  simp only [dot, v_zero, Complex.one_re, Complex.one_im, v_one_re, v_one_im] at h0 h1
  have hs := sin_two_pi_div_five_pos
  have hre : z₁.re = z₂.re := by linarith
  apply Complex.ext
  · exact hre
  · rw [hre] at h1; nlinarith

lemma eq_of_dot_v0_v2 {z₁ z₂ : ℂ}
    (h0 : dot (v 0) z₁ = dot (v 0) z₂) (h2 : dot (v 2) z₁ = dot (v 2) z₂) : z₁ = z₂ := by
  simp only [dot, v_zero, Complex.one_re, Complex.one_im, v_two_re, v_two_im] at h0 h2
  have hs := sin_four_pi_div_five_pos
  have hre : z₁.re = z₂.re := by linarith
  apply Complex.ext
  · exact hre
  · rw [hre] at h2; nlinarith

/-- Outward normal to the `j`-th side `[v j, v (j + 1)]`. -/
noncomputable def sideNormal (j : Fin 5) : ℂ := v j + v (j + 1)

lemma dot_sideNormal_v (i j : Fin 5) :
    dot (sideNormal i) (v j) =
      if j = i ∨ j = i + 1 then 1 + c1
      else if j = i + 2 ∨ j = i + 4 then c1 + c2
      else 2 * c2 := by
  simp only [sideNormal, dot_add_left, dot_v_v]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Open and closed base regular pentagon `P_0`. -/
def P0_open : Set ℂ := {z | ∀ j : Fin 5, dot (sideNormal j) z < 1 + c1}
def P0_closed : Set ℂ := {z | ∀ j : Fin 5, dot (sideNormal j) z ≤ 1 + c1}

lemma isOpen_P0_open : IsOpen P0_open := by
  have h : P0_open = ⋂ j : Fin 5, {z | dot (sideNormal j) z < 1 + c1} := by
    ext z; simp [P0_open]
  rw [h]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_dot (sideNormal j)) continuous_const

lemma isClosed_P0_closed : IsClosed P0_closed := by
  have h : P0_closed = ⋂ j : Fin 5, {z | dot (sideNormal j) z ≤ 1 + c1} := by
    ext z; simp [P0_closed]
  rw [h]
  exact isClosed_iInter fun j =>
    isClosed_le (continuous_dot (sideNormal j)) continuous_const

lemma convex_P0_open : Convex ℝ P0_open := by
  intro x hx y hy a b ha hb hab j
  change dot (sideNormal j) (a • x + b • y) < 1 + c1
  rw [dot_add_right, dot_smul_right, dot_smul_right]
  have hx' := hx j
  have hy' := hy j
  by_cases ha0 : a = 0
  · subst ha0; simp at hab; subst hab; simpa using hy'
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * dot (sideNormal j) x < a * (1 + c1) := mul_lt_mul_of_pos_left hx' ha_pos
    have h2 : b * dot (sideNormal j) y ≤ b * (1 + c1) := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
    have h3 : a * (1 + c1) + b * (1 + c1) = 1 + c1 := by linear_combination (1 + c1) * hab
    linarith

lemma convex_P0_closed : Convex ℝ P0_closed := by
  intro x hx y hy a b ha hb hab j
  change dot (sideNormal j) (a • x + b • y) ≤ 1 + c1
  rw [dot_add_right, dot_smul_right, dot_smul_right]
  have h1 : a * dot (sideNormal j) x ≤ a * (1 + c1) := mul_le_mul_of_nonneg_left (hx j) ha
  have h2 : b * dot (sideNormal j) y ≤ b * (1 + c1) := mul_le_mul_of_nonneg_left (hy j) hb
  have h3 : a * (1 + c1) + b * (1 + c1) = 1 + c1 := by linear_combination (1 + c1) * hab
  linarith

lemma zero_mem_P0_open : (0 : ℂ) ∈ P0_open := by
  intro j
  rw [dot_zero_right]
  linarith [c1_pos]

lemma v_mem_P0_closed (k : Fin 5) : v k ∈ P0_closed := by
  intro j
  rw [dot_sideNormal_v]
  split_ifs
  · exact le_rfl
  · linarith [c2_neg, c1_pos]
  · linarith [c2_neg, c1_pos]

lemma P0_open_subset_P0_closed : P0_open ⊆ P0_closed :=
  fun _ hz j => le_of_lt (hz j)

lemma closure_P0_open : closure P0_open = P0_closed := by
  apply Set.Subset.antisymm
  · exact closure_minimal P0_open_subset_P0_closed isClosed_P0_closed
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hz0 : z = 0
    · exact ⟨0, zero_mem_P0_open, by simp [hz0, hε]⟩
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let t : ℝ := max (1 / 2) (1 - ε / (2 * ‖z‖))
      have ht_lt : t < 1 := by
        apply max_lt (by norm_num)
        have : 0 < ε / (2 * ‖z‖) := by positivity
        linarith
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      refine ⟨t • z, ?_, ?_⟩
      · intro j
        rw [dot_smul_right]
        have h1 := hz j
        have hc : 0 < 1 + c1 := by linarith [c1_pos]
        nlinarith
      · rw [dist_eq_norm]
        have hsub : z - t • z = (1 - t) • z := by rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
        have h1t : 1 - t ≤ ε / (2 * ‖z‖) := by
          have : 1 - ε / (2 * ‖z‖) ≤ t := le_max_right _ _
          linarith
        calc (1 - t) * ‖z‖ ≤ (ε / (2 * ‖z‖)) * ‖z‖ :=
              mul_le_mul_of_nonneg_right h1t (le_of_lt hzn)
          _ = ε / 2 := by field_simp
          _ < ε := by linarith

lemma frontier_P0_open : frontier P0_open = P0_closed \ P0_open := by
  rw [isOpen_P0_open.frontier_eq, closure_P0_open]

lemma norm_lt_four_of_mem_P0_closed {z : ℂ} (hz : z ∈ P0_closed) : ‖z‖ < 4 := by
  have h0 := hz 0
  have h4 := hz 4
  have h2 := hz 2
  have h1 := hz 1
  have h3 := hz 3
  simp only [sideNormal, dot_add_left] at h0 h1 h2 h3 h4
  simp only [dot] at h0 h1 h2 h3 h4
  rw [show (0 + 1 : Fin 5) = 1 from rfl, v_zero, v_one_re, v_one_im] at h0
  rw [show (4 + 1 : Fin 5) = 0 from rfl, v_four_re, v_four_im, v_zero] at h4
  rw [show (2 + 1 : Fin 5) = 3 from rfl, v_two_re, v_two_im, v_three_re, v_three_im] at h2
  rw [show (1 + 1 : Fin 5) = 2 from rfl, v_one_re, v_one_im, v_two_re, v_two_im] at h1
  rw [show (3 + 1 : Fin 5) = 4 from rfl, v_three_re, v_three_im, v_four_re, v_four_im] at h3
  simp only [Complex.one_re, Complex.one_im] at h0 h4
  have hre_le : z.re ≤ 1 := by
    have hc : 0 < 1 + c1 := by linarith [c1_pos]
    nlinarith
  have hre_ge : -1 ≤ z.re := by
    have hsum : 2 * c2 * z.re ≤ 1 + c1 := by linarith
    have hval : 2 * c2 = -(1 + Real.sqrt 5) / 2 := by unfold c2; ring
    have h1c : 1 + c1 = (3 + Real.sqrt 5) / 4 := by unfold c1; ring
    nlinarith [sqrt5_gt_two]
  have hs1' : (4 : ℝ) / 5 < Real.sin (2 * Real.pi / 5) := by
    have hsq : Real.sin (2 * Real.pi / 5) ^ 2 = 1 - c1 ^ 2 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
      rw [cos_two_pi_div_five] at this; linarith
    have hc1_le : c1 ^ 2 < 9 / 25 := by
      unfold c1; nlinarith [sqrt5_sq, sqrt5_gt_two, sqrt5_lt_three]
    nlinarith [sin_two_pi_div_five_pos]
  have hss : (4 : ℝ) / 5 < Real.sin (2 * Real.pi / 5) + Real.sin (4 * Real.pi / 5) := by
    linarith [sin_four_pi_div_five_pos]
  have hcc : c1 + c2 = -1 / 2 := by unfold c1 c2; ring
  have hc1_lt : 1 + c1 < 2 := by linarith [c1_lt_one]
  have him_le : z.im < 3 := by
    have h1' : (-1 / 2) * z.re + (Real.sin (2 * Real.pi / 5) + Real.sin (4 * Real.pi / 5)) * z.im ≤ 1 + c1 := by
      nlinarith [h1, hcc]
    nlinarith
  have him_ge : -3 < z.im := by
    have h3' : (-1 / 2) * z.re - (Real.sin (2 * Real.pi / 5) + Real.sin (4 * Real.pi / 5)) * z.im ≤ 1 + c1 := by
      nlinarith [h3, hcc]
    nlinarith
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hsq : z.re ^ 2 + z.im ^ 2 < 16 := by nlinarith
  calc Real.sqrt (z.re ^ 2 + z.im ^ 2) < Real.sqrt 16 :=
        Real.sqrt_lt_sqrt (by positivity) hsq
    _ = 4 := by norm_num

lemma isBounded_P0_closed : Bornology.IsBounded P0_closed := by
  rw [Metric.isBounded_iff_subset_ball 0]
  exact ⟨4, fun z hz => by simpa [Metric.mem_ball, dist_zero_right] using norm_lt_four_of_mem_P0_closed hz⟩

lemma isBounded_P0_open : Bornology.IsBounded P0_open :=
  isBounded_P0_closed.subset P0_open_subset_P0_closed

lemma gonEdges_five_eq :
    gonEdges 5 = Set.range (fun j : Fin 5 => segment ℝ (v j) (v (j + 1))) := by
  ext s
  simp only [gonEdges, Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    simp only [v, vertex_five_eq]
    congr 1
    have : ((⟨k, hk⟩ : Fin 5) + 1).val = (k + 1) % 5 := by simp [Fin.val_add]
    rw [this, ← ζ_pow_mod]
  · rintro ⟨j, rfl⟩
    refine ⟨j.val, j.isLt, ?_⟩
    simp only [v, vertex_five_eq]
    congr 1
    have : (j + 1).val = (j.val + 1) % 5 := by simp [Fin.val_add]
    rw [this, ← ζ_pow_mod]

lemma side_subset_frontier_P0 (j : Fin 5) :
    segment ℝ (v j) (v (j + 1)) ⊆ frontier P0_open := by
  intro z hz
  rw [frontier_P0_open]
  refine ⟨convex_P0_closed.segment_subset (v_mem_P0_closed j) (v_mem_P0_closed (j + 1)) hz, ?_⟩
  intro hopen
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have h := hopen j
  rw [dot_add_right, dot_smul_right, dot_smul_right, dot_sideNormal_v, dot_sideNormal_v] at h
  simp only [true_or, or_true, ↓reduceIte] at h
  have hsum : a * (1 + c1) + b * (1 + c1) = 1 + c1 := by linear_combination (1 + c1) * hab
  linarith

lemma mem_side_of_mem_P0_closed_dot_eq (j : Fin 5) {z : ℂ}
    (hz : z ∈ P0_closed) (heq : dot (sideNormal j) z = 1 + c1) :
    z ∈ segment ℝ (v j) (v (j + 1)) := by
  let w : ℂ := ζ ^ (5 - j.val) * z
  have hzw : z = ζ ^ j.val * w := by
    simp only [w, ← mul_assoc, ← pow_add]
    have h5 : j.val + (5 - j.val) = 5 := Nat.add_sub_of_le (le_of_lt j.isLt)
    rw [h5, ζ_pow_five, one_mul]
  have hdot : ∀ i : Fin 5, dot (sideNormal i) w = dot (sideNormal (j + i)) z := by
    intro i
    rw [hzw]
    have hs : sideNormal (j + i) = ζ ^ j.val * sideNormal i := by
      simp only [sideNormal, mul_add, ← v_add_eq, add_assoc]
    rw [hs, dot_ζ_pow_mul]
  have hw0 : dot (sideNormal 0) w = 1 + c1 := by rw [hdot 0, add_zero]; exact heq
  have hw1 : dot (sideNormal 1) w ≤ 1 + c1 := by rw [hdot 1]; exact hz (j + 1)
  have hw4 : dot (sideNormal 4) w ≤ 1 + c1 := by rw [hdot 4]; exact hz (j + 4)
  let b : ℝ := ((1 + c1) - dot (sideNormal 4) w) / (1 - c2)
  let a : ℝ := 1 - b
  have h1c2 : 0 < 1 - c2 := by linarith [c2_neg]
  have hb_nonneg : 0 ≤ b := div_nonneg (by linarith) (le_of_lt h1c2)
  have hdot_v0_v1 : dot (v 0) w + dot (v 1) w = 1 + c1 := by
    simpa [sideNormal, dot_add_left] using hw0
  have hdot_v4_v0 : dot (v 4) w + dot (v 0) w = (1 + c1) - b * (1 - c2) := by
    have h4 : dot (sideNormal 4) w = dot (v 4) w + dot (v 0) w := by
      change dot (v 4 + v (4 + 1)) w = dot (v 4) w + dot (v 0) w
      rw [show (4 + 1 : Fin 5) = 0 from rfl, dot_add_left]
    have h1c2_ne : 1 - c2 ≠ 0 := ne_of_gt h1c2
    simp only [b, h4]
    rw [div_mul_cancel₀ _ h1c2_ne]; ring
  have hv4_eq : dot (v 4) w = 2 * c1 * dot (v 0) w - dot (v 1) w := by
    have h := congr_arg (fun u => dot u w) v_one_add_v_four
    rw [dot_add_left, dot_smul_left] at h
    linarith
  have hdv0 : dot (v 0) w = a + b * c1 := by
    have hlin : (2 * c1 + 2) * dot (v 0) w = 2 * (1 + c1) - b * (1 - c2) := by linarith
    have hrel : (2 * c1 + 2) * (1 - c1) = 1 - c2 := by
      unfold c1 c2; nlinarith [sqrt5_sq]
    have hpos2 : 0 < 2 * c1 + 2 := by linarith [c1_pos]
    nlinarith
  have hdv1 : dot (v 1) w = a * c1 + b := by linarith
  have hw_eq : w = a • v 0 + b • v 1 := by
    apply eq_of_dot_v0_v1
    · rw [hdv0, dot_add_right, dot_smul_right, dot_smul_right, dot_v_v, dot_v_v]
      simp
    · rw [hdv1, dot_add_right, dot_smul_right, dot_smul_right, dot_v_v, dot_v_v]
      simp
  have ha_nonneg : 0 ≤ a := by
    rw [hw_eq, dot_add_right, dot_smul_right, dot_smul_right, dot_sideNormal_v, dot_sideNormal_v] at hw1
    simp at hw1
    have hab : a + b = 1 := by simp only [a]; ring
    have h1 : a * (1 - c2) = (1 + c1) - (a * (c1 + c2) + b * (1 + c1)) := by
      linear_combination (1 + c1) * hab
    nlinarith
  refine ⟨a, b, ha_nonneg, hb_nonneg, by simp only [a]; ring, ?_⟩
  rw [hzw, hw_eq, mul_add]
  have h0 : ζ ^ j.val * (a • v 0) = a • v j := by
    rw [v_zero]; simp only [Complex.real_smul, mul_one, v]; ring
  have h1 : ζ ^ j.val * (b • v 1) = b • v (j + 1) := by
    have : ζ ^ j.val * v 1 = v (j + 1) := (v_add_eq j 1).symm
    simp only [Complex.real_smul]
    rw [← this]; ring
  rw [h0, h1]

lemma arrUnion_gonEdges_five : arrUnion (gonEdges 5) = frontier P0_open := by
  ext z
  simp only [arrUnion, gonEdges_five_eq, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj⟩
    exact side_subset_frontier_P0 j hj
  · intro hz
    rw [frontier_P0_open] at hz
    rcases hz with ⟨hcl, hnotopen⟩
    simp only [P0_open, Set.mem_setOf_eq, not_forall, not_lt] at hnotopen
    rcases hnotopen with ⟨j, hj⟩
    exact ⟨segment ℝ (v j) (v (j + 1)), ⟨j, rfl⟩,
      mem_side_of_mem_P0_closed_dot_eq j hcl (le_antisymm (hcl j) hj)⟩

lemma arrVertices_gonEdges_five : arrVertices (gonEdges 5) = Set.range v := by
  ext z
  constructor
  · rintro ⟨s₁, s₂, hs₁, hs₂, hne, hz₁, hz₂⟩
    rw [gonEdges_five_eq] at hs₁ hs₂
    rcases hs₁ with ⟨i, rfl⟩
    rcases hs₂ with ⟨j, rfl⟩
    have hij : i ≠ j := fun h => hne (by rw [h])
    have hj_eq : dot (sideNormal j) z = 1 + c1 := by
      rcases hz₂ with ⟨a, b, ha, hb, hab, rfl⟩
      rw [dot_add_right, dot_smul_right, dot_smul_right, dot_sideNormal_v, dot_sideNormal_v]
      simp; linear_combination (1 + c1) * hab
    rcases hz₁ with ⟨a, b, ha, hb, hab, rfl⟩
    rw [dot_add_right, dot_smul_right, dot_smul_right, dot_sideNormal_v, dot_sideNormal_v] at hj_eq
    have hlt1 : c1 + c2 < 1 + c1 := by linarith [c2_neg]
    have hlt2 : 2 * c2 < 1 + c1 := by linarith [c2_neg, c1_pos]
    have hsum : a * (1 + c1) + b * (1 + c1) = 1 + c1 := by linear_combination (1 + c1) * hab
    fin_cases i <;> fin_cases j
    all_goals
      first
      | (exfalso; exact hij rfl)
      | (simp at hj_eq
         first
         | (have hb0 : b = 0 := by nlinarith
            have ha1 : a = 1 := by linarith
            exact ⟨_, by rw [ha1, hb0, one_smul, zero_smul, add_zero]⟩)
         | (have ha0 : a = 0 := by nlinarith
            have hb1 : b = 1 := by linarith
            exact ⟨_, by rw [ha0, hb1, zero_smul, one_smul, zero_add]⟩)
         | (exfalso; nlinarith))
  · rintro ⟨j, rfl⟩
    refine ⟨segment ℝ (v (j + 4)) (v j), segment ℝ (v j) (v (j + 1)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [gonEdges_five_eq]; exact ⟨j + 4, by simp [add_assoc]⟩
    · rw [gonEdges_five_eq]; exact ⟨j, rfl⟩
    · intro heq
      have hmem : v (j + 1) ∈ segment ℝ (v (j + 4)) (v j) := by
        rw [heq]; exact right_mem_segment ℝ _ _
      have hdot : dot (sideNormal (j + 4)) (v (j + 1)) = 1 + c1 := by
        rcases hmem with ⟨a, b, ha, hb, hab, hEq⟩
        rw [← hEq, dot_add_right, dot_smul_right, dot_smul_right, dot_sideNormal_v, dot_sideNormal_v]
        simp [add_assoc]; linear_combination (1 + c1) * hab
      rw [dot_sideNormal_v] at hdot
      fin_cases j <;> simp at hdot <;> linarith [c2_neg, c1_pos]
    · exact right_mem_segment ℝ _ _
    · exact left_mem_segment ℝ _ _

/-- The 5 diagonals of `P_0`. -/
def diag0 (j : Fin 5) : Set ℂ := segment ℝ (v j) (v (j + 2))

def diags0 : Set (Set ℂ) := Set.range diag0

lemma fin5_pair_cases (i j : Fin 5) (hij : i ≠ j) :
    j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by
  fin_cases i <;> fin_cases j <;> simp_all

lemma chordsOf_v_eq : chordsOf (Set.range v) = gonEdges 5 ∪ diags0 := by
  ext s
  simp only [chordsOf, Set.mem_setOf_eq, Set.mem_union, gonEdges_five_eq, diags0, diag0,
    Set.mem_range]
  constructor
  · rintro ⟨p, q, ⟨i, rfl⟩, ⟨j, rfl⟩, hpq, rfl⟩
    have hij : i ≠ j := fun h => hpq (by rw [h])
    rcases fin5_pair_cases i j hij with rfl | rfl | rfl | rfl
    · left; exact ⟨i, rfl⟩
    · left; exact ⟨j, segment_symm ℝ _ _⟩
    · right; exact ⟨i, rfl⟩
    · right; exact ⟨j, segment_symm ℝ _ _⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨v j, v (j + 1), ⟨j, rfl⟩, ⟨j + 1, rfl⟩, ?_, rfl⟩
      intro heq
      have h := congr_arg (dot (v j)) heq
      rw [dot_v_v, dot_v_v] at h
      fin_cases j <;> simp at h <;> linarith [c1_lt_one]
    · refine ⟨v j, v (j + 2), ⟨j, rfl⟩, ⟨j + 2, rfl⟩, ?_, rfl⟩
      intro heq
      have h := congr_arg (dot (v j)) heq
      rw [dot_v_v, dot_v_v] at h
      fin_cases j <;> simp at h <;> linarith [c2_neg]

lemma dot_v_on_diag0 (j : Fin 5) {z : ℂ} (hz : z ∈ diag0 j) :
    dot (v (j + 1)) z = c1 := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  rw [dot_add_right, dot_smul_right, dot_smul_right, dot_v_v, dot_v_v]
  fin_cases j <;> simp <;> linear_combination c1 * hab

lemma mem_diag0_of_mem_P0_closed_dot_eq (j : Fin 5) {z : ℂ}
    (hz : z ∈ P0_closed) (heq : dot (v (j + 1)) z = c1) : z ∈ diag0 j := by
  let w : ℂ := ζ ^ (5 - j.val) * z
  have hzw : z = ζ ^ j.val * w := by
    simp only [w, ← mul_assoc, ← pow_add]
    have h5 : j.val + (5 - j.val) = 5 := Nat.add_sub_of_le (le_of_lt j.isLt)
    rw [h5, ζ_pow_five, one_mul]
  have hdot_v : ∀ i : Fin 5, dot (v i) w = dot (v (j + i)) z := by
    intro i; rw [hzw, v_add_eq, dot_ζ_pow_mul]
  have hdot_s : ∀ i : Fin 5, dot (sideNormal i) w = dot (sideNormal (j + i)) z := by
    intro i; rw [hzw]
    have hs : sideNormal (j + i) = ζ ^ j.val * sideNormal i := by
      simp only [sideNormal, mul_add, ← v_add_eq, add_assoc]
    rw [hs, dot_ζ_pow_mul]
  have hw1 : dot (v 1) w = c1 := by rw [hdot_v 1]; exact heq
  have hws4 : dot (sideNormal 4) w ≤ 1 + c1 := by rw [hdot_s 4]; exact hz (j + 4)
  have hws2 : dot (sideNormal 2) w ≤ 1 + c1 := by rw [hdot_s 2]; exact hz (j + 2)
  let a : ℝ := (dot (v 0) w - c2) / (1 - c2)
  let b : ℝ := 1 - a
  have h1c2 : 0 < 1 - c2 := by linarith [c2_neg]
  have h1c2_ne : 1 - c2 ≠ 0 := ne_of_gt h1c2
  have hdv0 : dot (v 0) w = a + b * c2 := by
    simp only [a, b]
    have : (dot (v 0) w - c2) / (1 - c2) + (1 - (dot (v 0) w - c2) / (1 - c2)) * c2 =
        (dot (v 0) w - c2) / (1 - c2) * (1 - c2) + c2 := by ring
    rw [this, div_mul_cancel₀ _ h1c2_ne]; ring
  have hdv2 : dot (v 2) w = a * c2 + b := by
    have hv02 : v 0 + v 2 = (2 * c1 : ℝ) • v 1 := by
      have h := congr_arg (fun u => ζ * u) v_one_add_v_four
      have h1 : ζ * (v 1 + v 4) = v 2 + v 0 := by
        simp only [mul_add, v, ← pow_succ']
        rw [show (1 : Fin 5).val + 1 = (2 : Fin 5).val from rfl,
          show (4 : Fin 5).val + 1 = 5 from rfl, ζ_pow_five,
          show (0 : Fin 5).val = 0 from rfl, pow_zero]
      have h2 : ζ * ((2 * c1 : ℝ) • v 0) = (2 * c1 : ℝ) • v 1 := by
        simp [v, Complex.real_smul, mul_comm]
      rw [h1, h2] at h
      rw [add_comm]
      exact h
    have hdot02 : dot (v 0) w + dot (v 2) w = 2 * c1 * c1 := by
      have h := congr_arg (fun u => dot u w) hv02
      rw [dot_add_left, dot_smul_left, hw1] at h
      exact h
    have hc1sq : 2 * c1 * c1 = 1 + c2 := by unfold c1 c2; nlinarith [sqrt5_sq]
    linarith
  have hw_eq : w = a • v 0 + b • v 2 := by
    apply eq_of_dot_v0_v2
    · rw [hdv0, dot_add_right, dot_smul_right, dot_smul_right, dot_v_v, dot_v_v]
      simp
    · rw [hdv2, dot_add_right, dot_smul_right, dot_smul_right, dot_v_v, dot_v_v]
      simp
  have hb_nonneg : 0 ≤ b := by
    rw [hw_eq, dot_add_right, dot_smul_right, dot_smul_right, dot_sideNormal_v, dot_sideNormal_v] at hws4
    simp only [show (0 : Fin 5) ≠ 4 by decide, show (0 : Fin 5) = 4 + 1 by decide,
      show (2 : Fin 5) ≠ 4 by decide, show (2 : Fin 5) ≠ 4 + 1 by decide,
      show (2 : Fin 5) ≠ 4 + 2 by decide, show (2 : Fin 5) ≠ 4 + 4 by decide,
      or_true, true_or, or_false, false_or, ↓reduceIte] at hws4
    have hab : a + b = 1 := by simp only [b]; ring
    have hlt : 2 * c2 < 1 + c1 := by linarith [c2_neg, c1_pos]
    nlinarith
  have ha_nonneg : 0 ≤ a := by
    rw [hw_eq, dot_add_right, dot_smul_right, dot_smul_right, dot_sideNormal_v, dot_sideNormal_v] at hws2
    simp only [show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 2 + 1 by decide,
      show (0 : Fin 5) ≠ 2 + 2 by decide, show (0 : Fin 5) ≠ 2 + 4 by decide,
      show (2 : Fin 5) = 2 by rfl,
      or_true, true_or, or_false, false_or, ↓reduceIte] at hws2
    have hab : a + b = 1 := by simp only [b]; ring
    have hlt : 2 * c2 < 1 + c1 := by linarith [c2_neg, c1_pos]
    nlinarith
  refine ⟨a, b, ha_nonneg, hb_nonneg, by simp only [b]; ring, ?_⟩
  rw [hzw, hw_eq, mul_add]
  have h0 : ζ ^ j.val * (a • v 0) = a • v j := by
    rw [v_zero]; simp only [Complex.real_smul, mul_one, v]; ring
  have h2 : ζ ^ j.val * (b • v 2) = b • v (j + 2) := by
    have : ζ ^ j.val * v 2 = v (j + 2) := (v_add_eq j 2).symm
    simp only [Complex.real_smul]
    rw [← this]; ring
  rw [h0, h2]

lemma mem_smul_P0_open_iff {z : ℂ} :
    z ∈ ρ • P0_open ↔ ∀ j : Fin 5, dot (v j) z < c1 := by
  have h2c2_ne : 2 * c2 ≠ 0 := by linarith [c2_neg]
  constructor
  · rintro ⟨w, hw, rfl⟩ j
    have h := hw (j + 2)
    have hs : sideNormal (j + 2) = (2 * c2 : ℝ) • v j := by
      rw [sideNormal, add_assoc]
      exact v_add_next_eq_smul j
    rw [hs, dot_smul_left] at h
    rw [dot_smul_right]
    have hpos : 0 < ρ / (2 * c2) := div_pos_of_neg_of_neg ρ_neg (by linarith [c2_neg])
    have hmul : ρ * dot (v j) w < (1 + c1) * (ρ / (2 * c2)) := by
      have h1 := mul_lt_mul_of_pos_right h hpos
      have h2 : 2 * c2 * dot (v j) w * (ρ / (2 * c2)) = ρ * dot (v j) w := by
        have h3 : 2 * c2 * dot (v j) w * (ρ / (2 * c2)) = (2 * c2 / (2 * c2)) * (ρ * dot (v j) w) := by ring
        rw [h3, div_self h2c2_ne, one_mul]
      linarith
    have hrhs : (1 + c1) * (ρ / (2 * c2)) = c1 := by
      rw [mul_div_assoc', div_eq_iff h2c2_ne]
      unfold c1 c2 ρ
      nlinarith [sqrt5_sq]
    linarith
  · intro hz
    refine ⟨ρ⁻¹ • z, ?_, by
      dsimp
      rw [← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ ρ_ne_zero, Complex.ofReal_one, one_mul]⟩
    intro j
    have hs : sideNormal j = (2 * c2 : ℝ) • v (j + 3) := by
      have h := v_add_next_eq_smul (j + 3)
      rw [show (j + 3) + 2 = j by fin_cases j <;> rfl,
        show (j + 3) + 3 = j + 1 by fin_cases j <;> rfl] at h
      exact h
    rw [hs, dot_smul_left, dot_smul_right]
    have h := hz (j + 3)
    have hpos : 0 < (2 * c2) / ρ := div_pos_of_neg_of_neg (by linarith [c2_neg]) ρ_neg
    have hmul := mul_lt_mul_of_pos_left h hpos
    have hlhs : 2 * c2 * (ρ⁻¹ * dot (v (j + 3)) z) = (2 * c2) / ρ * dot (v (j + 3)) z := by
      ring
    have hrhs : (2 * c2) / ρ * c1 = 1 + c1 := by
      rw [div_mul_eq_mul_div, div_eq_iff ρ_ne_zero]
      unfold c1 c2 ρ
      nlinarith [sqrt5_sq]
    linarith

lemma mem_smul_P0_closed_iff {z : ℂ} :
    z ∈ ρ • P0_closed ↔ ∀ j : Fin 5, dot (v j) z ≤ c1 := by
  have h2c2_ne : 2 * c2 ≠ 0 := by linarith [c2_neg]
  constructor
  · rintro ⟨w, hw, rfl⟩ j
    have h := hw (j + 2)
    have hs : sideNormal (j + 2) = (2 * c2 : ℝ) • v j := by
      rw [sideNormal, add_assoc]
      exact v_add_next_eq_smul j
    rw [hs, dot_smul_left] at h
    rw [dot_smul_right]
    have hpos : 0 < ρ / (2 * c2) := div_pos_of_neg_of_neg ρ_neg (by linarith [c2_neg])
    have hmul : ρ * dot (v j) w ≤ (1 + c1) * (ρ / (2 * c2)) := by
      have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hpos)
      have h2 : 2 * c2 * dot (v j) w * (ρ / (2 * c2)) = ρ * dot (v j) w := by
        have h3 : 2 * c2 * dot (v j) w * (ρ / (2 * c2)) = (2 * c2 / (2 * c2)) * (ρ * dot (v j) w) := by ring
        rw [h3, div_self h2c2_ne, one_mul]
      linarith
    have hrhs : (1 + c1) * (ρ / (2 * c2)) = c1 := by
      rw [mul_div_assoc', div_eq_iff h2c2_ne]
      unfold c1 c2 ρ
      nlinarith [sqrt5_sq]
    linarith
  · intro hz
    refine ⟨ρ⁻¹ • z, ?_, by
      dsimp
      rw [← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ ρ_ne_zero, Complex.ofReal_one, one_mul]⟩
    intro j
    have hs : sideNormal j = (2 * c2 : ℝ) • v (j + 3) := by
      have h := v_add_next_eq_smul (j + 3)
      rw [show (j + 3) + 2 = j by fin_cases j <;> rfl,
        show (j + 3) + 3 = j + 1 by fin_cases j <;> rfl] at h
      exact h
    rw [hs, dot_smul_left, dot_smul_right]
    have h := hz (j + 3)
    have hpos : 0 < (2 * c2) / ρ := div_pos_of_neg_of_neg (by linarith [c2_neg]) ρ_neg
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    have hlhs : 2 * c2 * (ρ⁻¹ * dot (v (j + 3)) z) = (2 * c2) / ρ * dot (v (j + 3)) z := by
      ring
    have hrhs : (2 * c2) / ρ * c1 = 1 + c1 := by
      rw [div_mul_eq_mul_div, div_eq_iff ρ_ne_zero]
      unfold c1 c2 ρ
      nlinarith [sqrt5_sq]
    linarith

lemma smul_P0_closed_subset_P0_open : ρ • P0_closed ⊆ P0_open := by
  intro z hz j
  rw [mem_smul_P0_closed_iff] at hz
  rw [sideNormal, dot_add_left]
  linarith [hz j, hz (j + 1), c1_lt_one]

lemma smul_P0_open_subset_P0_open : ρ • P0_open ⊆ P0_open :=
  (Set.smul_set_mono P0_open_subset_P0_closed).trans smul_P0_closed_subset_P0_open

/-- Scaling helper lemmas for nonzero real scalars. -/
lemma smul_segment (r : ℝ) (p q : ℂ) :
    r • segment ℝ p q = segment ℝ (r • p) (r • q) := by
  ext z
  simp only [Set.mem_smul_set, segment_eq_image, Set.mem_image]
  constructor
  · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    simp only [smul_add, smul_smul]; ring_nf
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(1 - t) • p + t • q, ⟨t, ht, rfl⟩, ?_⟩
    simp only [smul_add, smul_smul]; ring_nf

lemma frontier_smul {r : ℝ} (hr : r ≠ 0) (S : Set ℂ) :
    frontier (r • S) = r • frontier S := by
  let h : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero r hr
  have heq : r • S = h '' S := rfl
  rw [heq, ← h.image_frontier]
  rfl

lemma closure_smul {r : ℝ} (hr : r ≠ 0) (S : Set ℂ) :
    closure (r • S) = r • closure S := by
  let h : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero r hr
  have heq : r • S = h '' S := rfl
  rw [heq, ← h.image_closure]
  rfl

lemma isOpen_smul {r : ℝ} (hr : r ≠ 0) {S : Set ℂ} (hS : IsOpen S) : IsOpen (r • S) := by
  let h : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero r hr
  exact h.isOpenMap S hS

lemma isClosed_smul {r : ℝ} (hr : r ≠ 0) {S : Set ℂ} (hS : IsClosed S) : IsClosed (r • S) := by
  let h : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero r hr
  exact h.isClosedMap S hS

lemma isBounded_smul (r : ℝ) {S : Set ℂ} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (r • S) := by
  rw [Metric.isBounded_iff_subset_ball 0] at hS ⊢
  rcases hS with ⟨R, hR⟩
  refine ⟨(|r| + 1) * max R 0 + 1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzn : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hz
  simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  have hzR : ‖z‖ ≤ max R 0 := le_trans (le_of_lt hzn) (le_max_left R 0)
  nlinarith [abs_nonneg r, norm_nonneg z]

lemma smul_set_injective {r : ℝ} (hr : r ≠ 0) : Function.Injective (fun S : Set ℂ => r • S) := by
  intro S₁ S₂ h
  dsimp at h
  ext z
  constructor
  · intro hz
    have h1 : r • z ∈ r • S₂ := by rw [← h]; exact Set.smul_mem_smul_set hz
    rcases h1 with ⟨w, hw, hwz⟩
    have : w = z := smul_right_injective ℂ hr hwz
    exact this ▸ hw
  · intro hz
    have h1 : r • z ∈ r • S₁ := by rw [h]; exact Set.smul_mem_smul_set hz
    rcases h1 with ⟨w, hw, hwz⟩
    have : w = z := smul_right_injective ℂ hr hwz
    exact this ▸ hw

lemma chordsOf_smul {r : ℝ} (hr : r ≠ 0) (P : Set ℂ) :
    chordsOf (r • P) = (fun s => r • s) '' chordsOf P := by
  ext s
  simp only [chordsOf, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨p', q', ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hpq, rfl⟩
    refine ⟨segment ℝ p q, ⟨p, q, hp, hq, ?_, rfl⟩, smul_segment r p q⟩
    intro h; exact hpq (by rw [h])
  · rintro ⟨s₀, ⟨p, q, hp, hq, hpq, rfl⟩, rfl⟩
    refine ⟨r • p, r • q, Set.smul_mem_smul_set hp, Set.smul_mem_smul_set hq, ?_,
      smul_segment r p q⟩
    intro h; exact hpq (smul_right_injective ℂ hr h)

/-- Diagonals of `P_0` on `frontier (ρ • P0_open)`. -/
lemma frontier_smul_P0_open_subset_arrUnion_diags0 :
    frontier (ρ • P0_open) ⊆ arrUnion diags0 := by
  intro z hz
  rw [frontier_smul ρ_ne_zero, frontier_P0_open] at hz
  rcases hz with ⟨w, ⟨hwcl, hwnot⟩, rfl⟩
  have hcl : ρ • w ∈ ρ • P0_closed := Set.smul_mem_smul_set hwcl
  have hnotopen : ρ • w ∉ ρ • P0_open := by
    rintro ⟨w', hw', hww⟩
    exact hwnot (smul_right_injective ℂ ρ_ne_zero hww ▸ hw')
  rw [mem_smul_P0_open_iff] at hnotopen
  push_neg at hnotopen
  rcases hnotopen with ⟨k, hk⟩
  have hle : dot (v k) (ρ • w) ≤ c1 := mem_smul_P0_closed_iff.mp hcl k
  have heq : dot (v k) (ρ • w) = c1 := le_antisymm hle hk
  have hzP0 : ρ • w ∈ P0_closed := P0_open_subset_P0_closed (smul_P0_closed_subset_P0_open hcl)
  have hmem : ρ • w ∈ diag0 (k + 4) := by
    apply mem_diag0_of_mem_P0_closed_dot_eq (k + 4) hzP0
    have : (k + 4) + 1 = k := by fin_cases k <;> rfl
    rw [this]; exact heq
  exact Set.mem_iUnion₂.mpr ⟨diag0 (k + 4), ⟨k + 4, rfl⟩, hmem⟩

lemma disjoint_smul_P0_open_arrUnion_diags0 :
    Disjoint (ρ • P0_open) (arrUnion diags0) := by
  rw [Set.disjoint_left]
  intro z hz hdiags
  rw [mem_smul_P0_open_iff] at hz
  simp only [arrUnion, diags0, Set.mem_iUnion, Set.mem_range] at hdiags
  rcases hdiags with ⟨_, ⟨j, rfl⟩, hj⟩
  have h1 := dot_v_on_diag0 j hj
  have h2 := hz (j + 1)
  linarith

lemma diags0_inter_on_frontier_smul_P0 :
    arrVertices diags0 ∩ frontier (ρ • P0_open) = ρ • Set.range v := by
  ext z
  constructor
  · rintro ⟨⟨s₁, s₂, ⟨i, rfl⟩, ⟨j, rfl⟩, hne, hz₁, hz₂⟩, hfr⟩
    have hij : i ≠ j := fun h => hne (by rw [h])
    rw [frontier_smul ρ_ne_zero, frontier_P0_open] at hfr
    have hcl : ∀ m : Fin 5, dot (v m) z ≤ c1 := by
      rcases hfr with ⟨w, ⟨hwcl, _⟩, rfl⟩
      exact mem_smul_P0_closed_iff.mp (Set.smul_mem_smul_set hwcl)
    have hi : dot (v (i + 1)) z = c1 := dot_v_on_diag0 i hz₁
    have hj : dot (v (j + 1)) z = c1 := dot_v_on_diag0 j hz₂
    -- Rotate by ζ^(-(i+1))? Even easier: show z = ρ • v k for some k!
    -- Since dot (v (i+1)) z = c1 and dot (v (j+1)) z = c1 with i ≠ j, and dot (v m) z ≤ c1 for all m:
    -- If i+1 and j+1 are NOT adjacent, e.g. i+1 = 0, j+1 = 2, then v 0 + v 2 = (2*c1) • v 1,
    -- so dot (v 1) z = (c1 + c1) / (2*c1) = 1 > c1, contradicting hcl 1!
    -- If i+1 and j+1 ARE adjacent, say j = i + 1, then dot (v (i+1)) z = c1 and dot (v (i+2)) z = c1,
    -- which uniquely determines z = ρ • v (i + 4)!
    have h_not_adj : ∀ k : Fin 5, dot (v k) z = c1 → dot (v (k + 2)) z = c1 → False := by
      intro k hk0 hk2
      have hv02 : v k + v (k + 2) = (2 * c1 : ℝ) • v (k + 1) := by
        have h := congr_arg (fun u => ζ ^ (k + 1).val * u) v_one_add_v_four
        have h1 : ζ ^ (k + 1).val * (v 1 + v 4) = v (k + 2) + v k := by
          simp only [mul_add, ← v_add_eq]
          congr 1
          · congr 1; fin_cases k <;> rfl
          · congr 1; fin_cases k <;> rfl
        have h2 : ζ ^ (k + 1).val * ((2 * c1 : ℝ) • v 0) = (2 * c1 : ℝ) • v (k + 1) := by
          simp [v, Complex.real_smul, mul_comm]
        rw [h1, h2] at h
        rw [add_comm]
        exact h
      have hdot := congr_arg (fun u => dot u z) hv02
      rw [dot_add_left, dot_smul_left, hk0, hk2] at hdot
      have h1 : dot (v (k + 1)) z = 1 := by
        have hc := c1_pos
        nlinarith
      linarith [hcl (k + 1), c1_lt_one]
    have h_adj : ∀ k : Fin 5, dot (v k) z = c1 → dot (v (k + 1)) z = c1 → z = ρ • v (k + 3) := by
      intro k hk0 hk1
      -- Rotate by ζ^(-k)
      let w : ℂ := ζ ^ (5 - k.val) * z
      have hzw : z = ζ ^ k.val * w := by
        simp only [w, ← mul_assoc, ← pow_add]
        have h5 : k.val + (5 - k.val) = 5 := Nat.add_sub_of_le (le_of_lt k.isLt)
        rw [h5, ζ_pow_five, one_mul]
      have hdot_v : ∀ m : Fin 5, dot (v m) w = dot (v (k + m)) z := by
        intro m; rw [hzw, v_add_eq, dot_ζ_pow_mul]
      have hw0 : dot (v 0) w = c1 := by rw [hdot_v 0, add_zero]; exact hk0
      have hw1 : dot (v 1) w = c1 := by rw [hdot_v 1]; exact hk1
      have hw_eq : w = ρ • v 3 := by
        apply eq_of_dot_v0_v1
        · rw [hw0, dot_smul_right, dot_v_v]; simp [ρ_mul_c2]
        · rw [hw1, dot_smul_right, dot_v_v]; simp [ρ_mul_c2]
      rw [hzw, hw_eq]
      simp only [Complex.real_smul]
      rw [mul_left_comm, ← v_add_eq]
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals
      try (exfalso; exact h_not_adj _ hi hj)
      try (exfalso; exact h_not_adj _ hj hi)
      try (have hz' := h_adj _ hi hj; exact ⟨_, ⟨_, rfl⟩, hz'.symm⟩)
      try (have hz' := h_adj _ hj hi; exact ⟨_, ⟨_, rfl⟩, hz'.symm⟩)
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    have hmem_fr : ρ • v k ∈ frontier (ρ • P0_open) := by
      rw [frontier_smul ρ_ne_zero]
      exact Set.smul_mem_smul_set (side_subset_frontier_P0 k (left_mem_segment ℝ _ _))
    refine ⟨?_, hmem_fr⟩
    have hcl : ρ • v k ∈ P0_closed := by
      apply P0_open_subset_P0_closed
      apply smul_P0_closed_subset_P0_open
      exact Set.smul_mem_smul_set (v_mem_P0_closed k)
    have hd1 : ρ • v k ∈ diag0 (k + 1) := by
      apply mem_diag0_of_mem_P0_closed_dot_eq (k + 1) hcl
      rw [dot_smul_right, dot_v_v]
      have h1 : (k + 1) + 1 = k + 2 := by fin_cases k <;> rfl
      rw [h1]
      fin_cases k <;> simp [ρ_mul_c2]
    have hd2 : ρ • v k ∈ diag0 (k + 2) := by
      apply mem_diag0_of_mem_P0_closed_dot_eq (k + 2) hcl
      rw [dot_smul_right, dot_v_v]
      have h1 : (k + 2) + 1 = k + 3 := by fin_cases k <;> rfl
      rw [h1]
      fin_cases k <;> simp [ρ_mul_c2]
    refine ⟨diag0 (k + 1), diag0 (k + 2), ⟨k + 1, rfl⟩, ⟨k + 2, rfl⟩, ?_, hd1, hd2⟩
    intro heq
    have hmem : v (k + 1) ∈ diag0 (k + 2) := by
      rw [← heq]; exact left_mem_segment ℝ _ _
    have hdot := dot_v_on_diag0 (k + 2) hmem
    rw [dot_v_v] at hdot
    fin_cases k <;> simp at hdot <;> linarith [c2_lt_c1]

/-- Star-point triangle `T0_open` and its closure `T0_closed` at apex `v 0`. -/
def T0_open : Set ℂ := {z | dot (v 1) z < c1 ∧ dot (v 4) z < c1 ∧ c1 < dot (v 0) z}
def T0_closed : Set ℂ := {z | dot (v 1) z ≤ c1 ∧ dot (v 4) z ≤ c1 ∧ c1 ≤ dot (v 0) z}

noncomputable def A0 : ℂ := v 0
noncomputable def B0 : ℂ := ρ • v 3
noncomputable def C0 : ℂ := ρ • v 2

noncomputable def baryA (z : ℂ) : ℝ := (dot (v 0) z - c1) / (1 - c1)
noncomputable def baryB (z : ℂ) : ℝ := (c1 - dot (v 4) z) / ((1 - ρ) * c1)
noncomputable def baryC (z : ℂ) : ℝ := (c1 - dot (v 1) z) / ((1 - ρ) * c1)

lemma bary_sum (z : ℂ) : baryA z + baryB z + baryC z = 1 := by
  have h14 : dot (v 1) z + dot (v 4) z = 2 * c1 * dot (v 0) z := by
    have h := congr_arg (fun u => dot u z) v_one_add_v_four
    rw [dot_add_left, dot_smul_left] at h
    exact h
  have h1c : 1 - c1 ≠ 0 := by linarith [c1_lt_one]
  have hc1 : c1 ≠ 0 := ne_of_gt c1_pos
  have h1ρ : 1 - ρ = 2 * (1 - c1) := one_sub_ρ_eq
  unfold baryA baryB baryC
  rw [h1ρ]
  field_simp
  linarith

lemma bary_eq (z : ℂ) : baryA z • A0 + baryB z • B0 + baryC z • C0 = z := by
  have h1ρ : 1 - ρ ≠ 0 := by linarith [ρ_neg]
  have h1c : 1 - c1 ≠ 0 := by linarith [c1_lt_one]
  have hc1 : c1 ≠ 0 := ne_of_gt c1_pos
  have hsum := bary_sum z
  apply eq_of_dot_v1_v4
  · rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right]
    simp only [A0, B0, C0, dot_smul_right, dot_v_v]
    simp only [Fin.reduceEq, Fin.reduceAdd, or_self, or_true, true_or, or_false, false_or,
      ↓reduceIte, ρ_mul_c2]
    have hC : baryC z * ((1 - ρ) * c1) = c1 - dot (v 1) z := by
      unfold baryC; field_simp
    linear_combination c1 * hsum - hC
  · rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right]
    simp only [A0, B0, C0, dot_smul_right, dot_v_v]
    simp only [Fin.reduceEq, Fin.reduceAdd, or_self, or_true, true_or, or_false, false_or,
      ↓reduceIte, ρ_mul_c2]
    have hB : baryB z * ((1 - ρ) * c1) = c1 - dot (v 4) z := by
      unfold baryB; field_simp
    linear_combination c1 * hsum - hB

lemma isOpen_T0_open : IsOpen T0_open := by
  have h : T0_open = {z | dot (v 1) z < c1} ∩ ({z | dot (v 4) z < c1} ∩ {z | c1 < dot (v 0) z}) := by
    ext z; simp [T0_open]
  rw [h]
  exact (isOpen_lt (continuous_dot (v 1)) continuous_const).inter
    ((isOpen_lt (continuous_dot (v 4)) continuous_const).inter
      (isOpen_lt continuous_const (continuous_dot (v 0))))

lemma isClosed_T0_closed : IsClosed T0_closed := by
  have h : T0_closed = {z | dot (v 1) z ≤ c1} ∩ ({z | dot (v 4) z ≤ c1} ∩ {z | c1 ≤ dot (v 0) z}) := by
    ext z; simp [T0_closed]
  rw [h]
  exact (isClosed_le (continuous_dot (v 1)) continuous_const).inter
    ((isClosed_le (continuous_dot (v 4)) continuous_const).inter
      (isClosed_le continuous_const (continuous_dot (v 0))))

lemma convex_T0_open : Convex ℝ T0_open := by
  intro x hx y hy a b ha hb hab
  have hsum : a * c1 + b * c1 = c1 := by linear_combination c1 * hab
  by_cases ha0 : a = 0
  · subst ha0; simp at hab; subst hab; simpa using hy
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    refine ⟨?_, ?_, ?_⟩
    · change dot (v 1) (a • x + b • y) < c1
      rw [dot_add_right, dot_smul_right, dot_smul_right]
      have h1 := mul_lt_mul_of_pos_left hx.1 ha_pos
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hy.1) hb
      linarith
    · change dot (v 4) (a • x + b • y) < c1
      rw [dot_add_right, dot_smul_right, dot_smul_right]
      have h1 := mul_lt_mul_of_pos_left hx.2.1 ha_pos
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hy.2.1) hb
      linarith
    · change c1 < dot (v 0) (a • x + b • y)
      rw [dot_add_right, dot_smul_right, dot_smul_right]
      have h1 := mul_lt_mul_of_pos_left hx.2.2 ha_pos
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hy.2.2) hb
      linarith

lemma centroid_mem_T0_open : ((1 / 3 : ℝ) • (A0 + B0 + C0)) ∈ T0_open := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [A0, B0, C0, dot_smul_right, dot_add_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
    nlinarith [c1_pos, ρ_neg]
  · simp only [A0, B0, C0, dot_smul_right, dot_add_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
    nlinarith [c1_pos, ρ_neg]
  · simp only [A0, B0, C0, dot_smul_right, dot_add_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
    nlinarith [c1_lt_one]

lemma zero_not_mem_T0_open : (0 : ℂ) ∉ T0_open := by
  intro h
  have := h.2.2
  rw [dot_zero_right] at this
  linarith [c1_pos]

lemma T0_open_subset_T0_closed : T0_open ⊆ T0_closed :=
  fun _ h => ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2⟩

lemma closure_T0_open : closure T0_open = T0_closed := by
  apply Set.Subset.antisymm
  · exact closure_minimal T0_open_subset_T0_closed isClosed_T0_closed
  · intro z hz
    let G : ℂ := (1 / 3 : ℝ) • (A0 + B0 + C0)
    have hG : G ∈ T0_open := centroid_mem_T0_open
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hzG : z = G
    · exact ⟨G, hG, by simp [hzG, hε]⟩
    · have hdn : 0 < ‖z - G‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzG)
      let t : ℝ := min (1 / 2) (ε / (2 * ‖z - G‖))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨(1 - t) • z + t • G, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [dot_add_right, dot_smul_right, dot_smul_right]; nlinarith [hz.1, hG.1]
        · rw [dot_add_right, dot_smul_right, dot_smul_right]; nlinarith [hz.2.1, hG.2.1]
        · rw [dot_add_right, dot_smul_right, dot_smul_right]; nlinarith [hz.2.2, hG.2.2]
      · rw [dist_eq_norm]
        have hsub : z - ((1 - t) • z + t • G) = t • (z - G) := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have ht_le : t ≤ ε / (2 * ‖z - G‖) := min_le_right _ _
        calc t * ‖z - G‖ ≤ (ε / (2 * ‖z - G‖)) * ‖z - G‖ :=
              mul_le_mul_of_nonneg_right ht_le (le_of_lt hdn)
          _ = ε / 2 := by field_simp
          _ < ε := by linarith

lemma frontier_T0_open :
    frontier T0_open = segment ℝ A0 B0 ∪ segment ℝ A0 C0 ∪ segment ℝ B0 C0 := by
  rw [isOpen_T0_open.frontier_eq, closure_T0_open]
  ext z
  simp only [Set.mem_diff, Set.mem_union]
  constructor
  · rintro ⟨hcl, hnotopen⟩
    have h1c : 0 < 1 - c1 := by linarith [c1_lt_one]
    have h1ρc : 0 < (1 - ρ) * c1 := mul_pos (by linarith [ρ_neg]) c1_pos
    have ha : 0 ≤ baryA z := div_nonneg (by linarith [hcl.2.2]) (le_of_lt h1c)
    have hb : 0 ≤ baryB z := div_nonneg (by linarith [hcl.2.1]) (le_of_lt h1ρc)
    have hc : 0 ≤ baryC z := div_nonneg (by linarith [hcl.1]) (le_of_lt h1ρc)
    have hsum := bary_sum z
    have hzeq := bary_eq z
    by_cases h1 : dot (v 1) z = c1
    · left; left
      have hc0 : baryC z = 0 := by unfold baryC; rw [h1, sub_self, zero_div]
      refine ⟨baryA z, baryB z, ha, hb, by linarith, ?_⟩
      calc baryA z • A0 + baryB z • B0
          = baryA z • A0 + baryB z • B0 + baryC z • C0 := by rw [hc0, zero_smul, add_zero]
        _ = z := hzeq
    · by_cases h4 : dot (v 4) z = c1
      · left; right
        have hb0 : baryB z = 0 := by unfold baryB; rw [h4, sub_self, zero_div]
        refine ⟨baryA z, baryC z, ha, hc, by linarith, ?_⟩
        calc baryA z • A0 + baryC z • C0
            = baryA z • A0 + baryB z • B0 + baryC z • C0 := by rw [hb0, zero_smul, add_zero]
          _ = z := hzeq
      · right
        have h0 : dot (v 0) z = c1 := by
          by_contra hne
          exact hnotopen ⟨lt_of_le_of_ne hcl.1 h1, lt_of_le_of_ne hcl.2.1 h4,
            lt_of_le_of_ne hcl.2.2 (Ne.symm hne)⟩
        have ha0 : baryA z = 0 := by unfold baryA; rw [h0, sub_self, zero_div]
        refine ⟨baryB z, baryC z, hb, hc, by linarith, ?_⟩
        calc baryB z • B0 + baryC z • C0
            = baryA z • A0 + baryB z • B0 + baryC z • C0 := by rw [ha0, zero_smul, zero_add]
          _ = z := hzeq
  · rintro ((⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩) | ⟨a, b, ha, hb, hab, rfl⟩)
    · have hsum : a * c1 + b * c1 = c1 := by linear_combination c1 * hab
      have hρc : ρ * c1 ≤ c1 := by nlinarith [ρ_neg, c1_pos]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [A0, B0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]; linarith
      · simp only [A0, B0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
        have := mul_le_mul_of_nonneg_left hρc hb; linarith
      · simp only [A0, B0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
        nlinarith [c1_lt_one]
      · intro hopen
        have h := hopen.1
        simp only [A0, B0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2] at h
        linarith
    · have hsum : a * c1 + b * c1 = c1 := by linear_combination c1 * hab
      have hρc : ρ * c1 ≤ c1 := by nlinarith [ρ_neg, c1_pos]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [A0, C0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
        have := mul_le_mul_of_nonneg_left hρc hb; linarith
      · simp only [A0, C0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]; linarith
      · simp only [A0, C0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
        nlinarith [c1_lt_one]
      · intro hopen
        have h := hopen.2.1
        simp only [A0, C0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2] at h
        linarith
    · have hsum : a * c1 + b * c1 = c1 := by linear_combination c1 * hab
      have hρc : ρ * c1 ≤ c1 := by nlinarith [ρ_neg, c1_pos]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [B0, C0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
        have := mul_le_mul_of_nonneg_left hρc hb; linarith
      · simp only [B0, C0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
        have := mul_le_mul_of_nonneg_left hρc ha; linarith
      · simp only [B0, C0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]; linarith
      · intro hopen
        have h := hopen.2.2
        simp only [B0, C0, dot_add_right, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
          or_self, or_true, true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2] at h
        linarith

lemma T0_closed_subset_P0_closed : T0_closed ⊆ P0_closed := by
  intro z hz j
  have h1c : 0 < 1 - c1 := by linarith [c1_lt_one]
  have h1ρc : 0 < (1 - ρ) * c1 := mul_pos (by linarith [ρ_neg]) c1_pos
  have ha : 0 ≤ baryA z := div_nonneg (by linarith [hz.2.2]) (le_of_lt h1c)
  have hb : 0 ≤ baryB z := div_nonneg (by linarith [hz.2.1]) (le_of_lt h1ρc)
  have hc : 0 ≤ baryC z := div_nonneg (by linarith [hz.1]) (le_of_lt h1ρc)
  have hA : dot (sideNormal j) A0 ≤ 1 + c1 := v_mem_P0_closed 0 j
  have hB : dot (sideNormal j) B0 < 1 + c1 :=
    smul_P0_closed_subset_P0_open (Set.smul_mem_smul_set (v_mem_P0_closed 3)) j
  have hC : dot (sideNormal j) C0 < 1 + c1 :=
    smul_P0_closed_subset_P0_open (Set.smul_mem_smul_set (v_mem_P0_closed 2)) j
  rw [← bary_eq z, dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right]
  have hsum := bary_sum z
  nlinarith

lemma T0_closed_diff_A0_subset_P0_open {z : ℂ} (hz : z ∈ T0_closed) (hne : z ≠ A0) :
    z ∈ P0_open := by
  intro j
  have h1c : 0 < 1 - c1 := by linarith [c1_lt_one]
  have h1ρc : 0 < (1 - ρ) * c1 := mul_pos (by linarith [ρ_neg]) c1_pos
  have ha : 0 ≤ baryA z := div_nonneg (by linarith [hz.2.2]) (le_of_lt h1c)
  have hb : 0 ≤ baryB z := div_nonneg (by linarith [hz.2.1]) (le_of_lt h1ρc)
  have hc : 0 ≤ baryC z := div_nonneg (by linarith [hz.1]) (le_of_lt h1ρc)
  have hsum := bary_sum z
  have hbc : 0 < baryB z + baryC z := by
    by_contra h
    have hb0 : baryB z = 0 := by linarith
    have hc0 : baryC z = 0 := by linarith
    have ha1 : baryA z = 1 := by linarith
    have := bary_eq z
    rw [ha1, hb0, hc0, one_smul, zero_smul, zero_smul, add_zero, add_zero] at this
    exact hne this.symm
  have hA : dot (sideNormal j) A0 ≤ 1 + c1 := v_mem_P0_closed 0 j
  have hB : dot (sideNormal j) B0 < 1 + c1 :=
    smul_P0_closed_subset_P0_open (Set.smul_mem_smul_set (v_mem_P0_closed 3)) j
  have hC : dot (sideNormal j) C0 < 1 + c1 :=
    smul_P0_closed_subset_P0_open (Set.smul_mem_smul_set (v_mem_P0_closed 2)) j
  rw [← bary_eq z, dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right]
  have hsum' : baryA z * (1 + c1) + baryB z * (1 + c1) + baryC z * (1 + c1) = 1 + c1 := by
    linear_combination (1 + c1) * hsum
  have hA' := mul_le_mul_of_nonneg_left hA ha
  by_cases hb0 : baryB z = 0
  · have hc_pos : 0 < baryC z := by linarith
    have hC' := mul_lt_mul_of_pos_left hC hc_pos
    rw [hb0, zero_mul] at hsum' ⊢
    linarith
  · have hb_pos : 0 < baryB z := lt_of_le_of_ne hb (Ne.symm hb0)
    have hB' := mul_lt_mul_of_pos_left hB hb_pos
    have hC' := mul_le_mul_of_nonneg_left (le_of_lt hC) hc
    linarith

lemma T0_open_subset_P0_open : T0_open ⊆ P0_open := by
  intro z hz
  apply T0_closed_diff_A0_subset_P0_open (T0_open_subset_T0_closed hz)
  intro heq
  have h := hz.1
  rw [heq, A0, dot_v_v] at h
  simp at h

lemma isBounded_T0_open : Bornology.IsBounded T0_open :=
  isBounded_P0_open.subset T0_open_subset_P0_open

lemma T0_closed_disjoint_diag0_one : Disjoint T0_closed (diag0 1) := by
  rw [Set.disjoint_left]
  intro z hz hd
  have hdot := dot_v_on_diag0 1 hd
  have h1c : 0 < 1 - c1 := by linarith [c1_lt_one]
  have h1ρc : 0 < (1 - ρ) * c1 := mul_pos (by linarith [ρ_neg]) c1_pos
  have ha : 0 ≤ baryA z := div_nonneg (by linarith [hz.2.2]) (le_of_lt h1c)
  have hb : 0 ≤ baryB z := div_nonneg (by linarith [hz.2.1]) (le_of_lt h1ρc)
  have hc : 0 ≤ baryC z := div_nonneg (by linarith [hz.1]) (le_of_lt h1ρc)
  have hsum := bary_sum z
  rw [← bary_eq z, dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right] at hdot
  simp only [A0, B0, C0, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
    or_self, or_true, true_or, or_false, false_or, ↓reduceIte] at hdot
  have hlt1 : c2 < c1 := c2_lt_c1
  have hlt2 : ρ * c1 < c1 := by nlinarith [ρ_neg, c1_pos]
  have hlt3 : ρ < c1 := by linarith [ρ_neg, c1_pos]
  let m : ℝ := max c2 (max (ρ * c1) ρ)
  have hm : m < c1 := max_lt hlt1 (max_lt hlt2 hlt3)
  have hle : baryA z * c2 + baryB z * (ρ * c1) + baryC z * ρ ≤ (baryA z + baryB z + baryC z) * m := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left c2 (max (ρ * c1) ρ)) ha
    have h2 := mul_le_mul_of_nonneg_left (le_trans (le_max_left (ρ * c1) ρ) (le_max_right c2 _)) hb
    have h3 := mul_le_mul_of_nonneg_left (le_trans (le_max_right (ρ * c1) ρ) (le_max_right c2 _)) hc
    linarith
  rw [hsum, one_mul] at hle
  linarith

lemma T0_closed_disjoint_diag0_two : Disjoint T0_closed (diag0 2) := by
  rw [Set.disjoint_left]
  intro z hz hd
  have hdot := dot_v_on_diag0 2 hd
  have h1c : 0 < 1 - c1 := by linarith [c1_lt_one]
  have h1ρc : 0 < (1 - ρ) * c1 := mul_pos (by linarith [ρ_neg]) c1_pos
  have ha : 0 ≤ baryA z := div_nonneg (by linarith [hz.2.2]) (le_of_lt h1c)
  have hb : 0 ≤ baryB z := div_nonneg (by linarith [hz.2.1]) (le_of_lt h1ρc)
  have hc : 0 ≤ baryC z := div_nonneg (by linarith [hz.1]) (le_of_lt h1ρc)
  have hsum := bary_sum z
  rw [← bary_eq z, dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right] at hdot
  simp only [A0, B0, C0, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd,
    or_self, or_true, true_or, or_false, false_or, ↓reduceIte] at hdot
  have hlt1 : c2 < c1 := c2_lt_c1
  have hlt2 : ρ * c1 < c1 := by nlinarith [ρ_neg, c1_pos]
  have hlt3 : ρ < c1 := by linarith [ρ_neg, c1_pos]
  let m : ℝ := max c2 (max (ρ * c1) ρ)
  have hm : m < c1 := max_lt hlt1 (max_lt hlt2 hlt3)
  have hle : baryA z * c2 + baryB z * ρ + baryC z * (ρ * c1) ≤ (baryA z + baryB z + baryC z) * m := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left c2 (max (ρ * c1) ρ)) ha
    have h2 := mul_le_mul_of_nonneg_left (le_trans (le_max_right (ρ * c1) ρ) (le_max_right c2 _)) hb
    have h3 := mul_le_mul_of_nonneg_left (le_trans (le_max_left (ρ * c1) ρ) (le_max_right c2 _)) hc
    linarith
  rw [hsum, one_mul] at hle
  linarith

lemma T0_open_disjoint_arrUnion_diags0 : Disjoint T0_open (arrUnion diags0) := by
  rw [Set.disjoint_left]
  intro z hz hdiags
  simp only [arrUnion, diags0, Set.mem_iUnion, Set.mem_range] at hdiags
  rcases hdiags with ⟨_, ⟨j, rfl⟩, hj⟩
  fin_cases j
  · have h := dot_v_on_diag0 0 hj; simp at h; linarith [hz.1]
  · exact Set.disjoint_left.mp T0_closed_disjoint_diag0_one (T0_open_subset_T0_closed hz) hj
  · exact Set.disjoint_left.mp T0_closed_disjoint_diag0_two (T0_open_subset_T0_closed hz) hj
  · have h := dot_v_on_diag0 3 hj; simp at h; linarith [hz.2.1]
  · have h := dot_v_on_diag0 4 hj; simp at h; linarith [hz.2.2]

lemma seg_A0_B0_subset_diag0 : segment ℝ A0 B0 ⊆ diag0 0 := by
  have hA : A0 ∈ diag0 0 := left_mem_segment ℝ _ _
  have hB : B0 ∈ diag0 0 := by
    apply mem_diag0_of_mem_P0_closed_dot_eq 0
    · exact P0_open_subset_P0_closed (smul_P0_closed_subset_P0_open (Set.smul_mem_smul_set (v_mem_P0_closed 3)))
    · simp only [B0, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd, or_self, or_true,
        true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
  exact (convex_segment (v 0) (v 2)).segment_subset hA hB

lemma seg_A0_B0_ne_diag0 : segment ℝ A0 B0 ≠ diag0 0 := by
  intro heq
  have hv2 : v 2 ∈ segment ℝ A0 B0 := heq ▸ right_mem_segment ℝ _ _
  have hcl : v 2 ∈ T0_closed := by
    have hfr : v 2 ∈ frontier T0_open := by rw [frontier_T0_open]; left; left; exact hv2
    rw [isOpen_T0_open.frontier_eq, closure_T0_open] at hfr
    exact hfr.1
  have h0 := hcl.2.2
  rw [dot_v_v] at h0
  simp at h0
  linarith [c2_lt_c1]

lemma seg_A0_C0_subset_diag0 : segment ℝ A0 C0 ⊆ diag0 3 := by
  have hA : A0 ∈ diag0 3 := right_mem_segment ℝ _ _
  have hC : C0 ∈ diag0 3 := by
    apply mem_diag0_of_mem_P0_closed_dot_eq 3
    · exact P0_open_subset_P0_closed (smul_P0_closed_subset_P0_open (Set.smul_mem_smul_set (v_mem_P0_closed 2)))
    · simp only [C0, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd, or_self, or_true,
        true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
  exact (convex_segment (v 3) (v 0)).segment_subset hA hC

lemma seg_A0_C0_ne_diag0 : segment ℝ A0 C0 ≠ diag0 3 := by
  intro heq
  have hv3 : v 3 ∈ segment ℝ A0 C0 := heq ▸ left_mem_segment ℝ _ _
  have hcl : v 3 ∈ T0_closed := by
    have hfr : v 3 ∈ frontier T0_open := by rw [frontier_T0_open]; left; right; exact hv3
    rw [isOpen_T0_open.frontier_eq, closure_T0_open] at hfr
    exact hfr.1
  have h0 := hcl.2.2
  rw [dot_v_v] at h0
  simp at h0
  linarith [c2_lt_c1]

lemma seg_B0_C0_subset_diag0 : segment ℝ B0 C0 ⊆ diag0 4 := by
  have hB : B0 ∈ diag0 4 := by
    apply mem_diag0_of_mem_P0_closed_dot_eq 4
    · exact P0_open_subset_P0_closed (smul_P0_closed_subset_P0_open (Set.smul_mem_smul_set (v_mem_P0_closed 3)))
    · simp only [B0, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd, or_self, or_true,
        true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
  have hC : C0 ∈ diag0 4 := by
    apply mem_diag0_of_mem_P0_closed_dot_eq 4
    · exact P0_open_subset_P0_closed (smul_P0_closed_subset_P0_open (Set.smul_mem_smul_set (v_mem_P0_closed 2)))
    · simp only [C0, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd, or_self, or_true,
        true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2]
  exact (convex_segment (v 4) (v 1)).segment_subset hB hC

lemma seg_B0_C0_ne_diag0 : segment ℝ B0 C0 ≠ diag0 4 := by
  intro heq
  have hv1 : v 1 ∈ segment ℝ B0 C0 := heq ▸ right_mem_segment ℝ _ _
  have hcl : v 1 ∈ T0_closed := by
    have hfr : v 1 ∈ frontier T0_open := by rw [frontier_T0_open]; right; exact hv1
    rw [isOpen_T0_open.frontier_eq, closure_T0_open] at hfr
    exact hfr.1
  have h1 := hcl.1
  rw [dot_v_v] at h1
  simp at h1
  linarith [c1_lt_one]

lemma frontier_T0_open_subset_arrUnion_diags0 : frontier T0_open ⊆ arrUnion diags0 := by
  rw [frontier_T0_open]
  rintro z ((hz | hz) | hz)
  · exact Set.mem_iUnion₂.mpr ⟨diag0 0, ⟨0, rfl⟩, seg_A0_B0_subset_diag0 hz⟩
  · exact Set.mem_iUnion₂.mpr ⟨diag0 3, ⟨3, rfl⟩, seg_A0_C0_subset_diag0 hz⟩
  · exact Set.mem_iUnion₂.mpr ⟨diag0 4, ⟨4, rfl⟩, seg_B0_C0_subset_diag0 hz⟩

lemma A0_ne_B0 : A0 ≠ B0 := by
  intro h
  have := congr_arg (dot (v 0)) h
  simp only [A0, B0, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd, or_self, or_true,
    true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2] at this
  linarith [c1_lt_one]

lemma A0_ne_C0 : A0 ≠ C0 := by
  intro h
  have := congr_arg (dot (v 0)) h
  simp only [A0, C0, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd, or_self, or_true,
    true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2] at this
  linarith [c1_lt_one]

lemma B0_ne_C0 : B0 ≠ C0 := by
  intro h
  have := congr_arg (dot (v 1)) h
  simp only [B0, C0, dot_smul_right, dot_v_v, Fin.reduceEq, Fin.reduceAdd, or_self, or_true,
    true_or, or_false, false_or, ↓reduceIte, ρ_mul_c2] at this
  nlinarith [ρ_neg, c1_pos]

/-- General topology lemmas for cells. -/
lemma subset_of_connected_disjoint_frontier {R U : Set ℂ}
    (hR : IsConnected R) (hU : IsOpen U) (hdisj : Disjoint R (frontier U))
    (hne : (R ∩ U).Nonempty) : R ⊆ U := by
  have hsub : R ⊆ U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · right
      intro hxcl
      have hfr : x ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hxcl, hxU⟩
      exact Set.disjoint_left.mp hdisj hx hfr
  have hdisj_open : Disjoint U (closure U)ᶜ :=
    (disjoint_compl_right (a := closure U)).mono_left subset_closure
  have hpre : R ⊆ U ∨ R ⊆ (closure U)ᶜ := by
    have hc := hR.isPreconnected U (closure U)ᶜ hU isClosed_closure.isOpen_compl hsub
    by_contra hnot
    push_neg at hnot
    have h1 : (R ∩ U).Nonempty := hne
    have h2 : (R ∩ (closure U)ᶜ).Nonempty := by
      rcases Set.not_subset.mp hnot.1 with ⟨x, hxR, hxU⟩
      rcases hsub hxR with hxU' | hxcl
      · exact absurd hxU' hxU
      · exact ⟨x, hxR, hxcl⟩
    rcases hc h1 h2 with ⟨x, _, hxU, hxcl⟩
    exact Set.disjoint_left.mp hdisj_open hxU hxcl
  rcases hpre with h | h
  · exact h
  · rcases hne with ⟨x, hxR, hxU⟩
    exact absurd (h hxR) (not_not.mpr (subset_closure hxU))

lemma isCell_of_open_connected_bounded {segs : Set (Set ℂ)} {U : Set ℂ}
    (hopen : IsOpen U) (hconn : IsConnected U) (hbdd : Bornology.IsBounded U)
    (hdisj : Disjoint U (arrUnion segs)) (hfr : frontier U ⊆ arrUnion segs) :
    IsCell segs U := by
  rcases hconn.nonempty with ⟨z, hz⟩
  refine ⟨z, Set.disjoint_left.mp hdisj hz, ?_, hbdd⟩
  apply Set.Subset.antisymm
  · exact hconn.isPreconnected.subset_connectedComponentIn hz hdisj.subset_compl_right
  · have hcc_conn : IsConnected (connectedComponentIn (arrUnion segs)ᶜ z) :=
      ⟨⟨z, mem_connectedComponentIn (Set.disjoint_left.mp hdisj hz)⟩,
        isPreconnected_connectedComponentIn⟩
    have hcc_disj : Disjoint (connectedComponentIn (arrUnion segs)ᶜ z) (frontier U) := by
      rw [Set.disjoint_left]
      intro x hx hxf
      exact connectedComponentIn_subset (arrUnion segs)ᶜ z hx (hfr hxf)
    exact subset_of_connected_disjoint_frontier hcc_conn hopen hcc_disj
      ⟨z, mem_connectedComponentIn (Set.disjoint_left.mp hdisj hz), hz⟩

/-- `(P0_closed)ᶜ` is connected and unbounded. -/
lemma isConnected_compl_P0_closed : IsConnected P0_closedᶜ := by
  have hmem4 : (4 : ℂ) ∈ P0_closedᶜ := by
    intro h
    have := norm_lt_four_of_mem_P0_closed h
    simp at this
  refine ⟨⟨4, hmem4⟩, ?_⟩
  -- Every w ∈ P0_closedᶜ connects to the circle of radius max 4 ‖w‖, and all circles of radius ≥ 4 connect to 4.
  have hray : ∀ w : ℂ, w ∈ P0_closedᶜ → ∀ t : ℝ, 1 ≤ t → t • w ∈ P0_closedᶜ := by
    intro w hw t ht hmem
    apply hw
    intro j
    have h := hmem j
    rw [dot_smul_right] at h
    have hc : 0 < 1 + c1 := by linarith [c1_pos]
    nlinarith
  have hnorm_mem : ∀ z : ℂ, 4 ≤ ‖z‖ → z ∈ P0_closedᶜ := by
    intro z hz hmem
    linarith [norm_lt_four_of_mem_P0_closed hmem]
  have hcircle_conn : ∀ R : ℝ, 4 ≤ R → IsPreconnected {z : ℂ | ‖z‖ = R} := by
    intro R hR
    have heq : {z : ℂ | ‖z‖ = R} = Set.range (fun θ : ℝ => (R : ℂ) * Complex.exp (θ * Complex.I)) := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_range]
      constructor
      · intro hz
        refine ⟨Complex.arg z, ?_⟩
        rw [← hz]
        exact Complex.norm_mul_exp_arg_mul_I z
      · rintro ⟨θ, rfl⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [heq, ← Set.image_univ]
    have hcont : Continuous (fun θ : ℝ => (R : ℂ) * Complex.exp (θ * Complex.I)) := by fun_prop
    exact isPreconnected_univ.image _ hcont.continuousOn
  -- Show every w ∈ P0_closedᶜ lies in connectedComponentIn P0_closedᶜ 4
  have hsub : P0_closedᶜ ⊆ connectedComponentIn P0_closedᶜ 4 := by
    intro w hw
    have hw_ne : w ≠ 0 := fun h => hw (h ▸ P0_open_subset_P0_closed zero_mem_P0_open)
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let R : ℝ := max 4 ‖w‖
    have hR4 : 4 ≤ R := le_max_left _ _
    have hRw : ‖w‖ ≤ R := le_max_right _ _
    -- Step 1: (R : ℂ) is in connectedComponentIn P0_closedᶜ 4 via segment [4, R]
    have hseg4R : segment ℝ (4 : ℂ) (R : ℂ) ⊆ P0_closedᶜ := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      apply hnorm_mem
      have hre : ((a • (4 : ℂ) + b • (R : ℂ)) : ℂ) = ((a * 4 + b * R : ℝ) : ℂ) := by
        simp [Complex.real_smul]
      rw [hre, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
      nlinarith
    have hR_cc : (R : ℂ) ∈ connectedComponentIn P0_closedᶜ 4 := by
      have h1 := (convex_segment (4 : ℂ) (R : ℂ)).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ (4 : ℂ) (R : ℂ)) hseg4R
      exact h1 (right_mem_segment ℝ (4 : ℂ) (R : ℂ))
    -- Step 2: (R / ‖w‖) • w is on the circle of radius R, hence in the same component as (R : ℂ)
    let w' : ℂ := (R / ‖w‖) • w
    have hw'_norm : ‖w'‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (ne_of_gt hwn)]
    have hR_norm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hcircle_sub : {z : ℂ | ‖z‖ = R} ⊆ P0_closedᶜ := fun z hz => hnorm_mem z (hz ▸ hR4)
    have hw'_cc : w' ∈ connectedComponentIn P0_closedᶜ 4 := by
      have h1 := (hcircle_conn R hR4).subset_connectedComponentIn hR_norm hcircle_sub
      rw [← connectedComponentIn_eq hR_cc] at h1
      exact h1 hw'_norm
    -- Step 3: segment [w, w'] stays in P0_closedᶜ
    have hsegw : segment ℝ w w' ⊆ P0_closedᶜ := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have heq : a • w + b • w' = (a + b * (R / ‖w‖)) • w := by
        simp only [w', smul_smul, add_smul]
      rw [heq]
      apply hray w hw
      have h1 : 1 ≤ R / ‖w‖ := (one_le_div hwn).mpr hRw
      nlinarith
    have h2 := (convex_segment w w').isPreconnected.subset_connectedComponentIn
      (right_mem_segment ℝ w w') hsegw
    rw [← connectedComponentIn_eq hw'_cc] at h2
    exact h2 (left_mem_segment ℝ w w')
  have heq_cc : P0_closedᶜ = connectedComponentIn P0_closedᶜ 4 :=
    Set.Subset.antisymm hsub (connectedComponentIn_subset P0_closedᶜ 4)
  rw [heq_cc]
  exact isPreconnected_connectedComponentIn

lemma not_isBounded_compl_P0_closed : ¬ Bornology.IsBounded P0_closedᶜ := by
  intro hbdd
  rw [Metric.isBounded_iff_subset_ball 0] at hbdd
  rcases hbdd with ⟨R, hR⟩
  let M : ℝ := max R 4 + 1
  have hM : (M : ℂ) ∈ P0_closedᶜ := by
    intro h
    have hlt := norm_lt_four_of_mem_P0_closed h
    have hM0 : 0 ≤ M := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hM0] at hlt
    linarith [le_max_right R 4]
  have hlt : ‖(M : ℂ)‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hM
  have hM0 : 0 ≤ M := by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg hM0] at hlt
  linarith [le_max_left R 4]

lemma cell_subset_P0_open {segs : Set (Set ℂ)}
    (hsub : arrUnion segs ⊆ P0_closed) (hfr : frontier P0_open ⊆ arrUnion segs)
    {R : Set ℂ} (hR : R ∈ cells segs) : R ⊆ P0_open := by
  rcases hR with ⟨z, hz, rfl, hbdd⟩
  have hcc_conn : IsConnected (connectedComponentIn (arrUnion segs)ᶜ z) :=
    ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩
  have hz_not_fr : z ∉ frontier P0_open := fun h => hz (hfr h)
  by_cases hzP : z ∈ P0_open
  · apply subset_of_connected_disjoint_frontier hcc_conn isOpen_P0_open
    · rw [Set.disjoint_left]
      intro x hx hxf
      exact connectedComponentIn_subset (arrUnion segs)ᶜ z hx (hfr hxf)
    · exact ⟨z, mem_connectedComponentIn hz, hzP⟩
  · exfalso
    have hz_compl : z ∈ P0_closedᶜ := by
      intro hcl
      exact hz_not_fr (by rw [frontier_P0_open]; exact ⟨hcl, hzP⟩)
    have hcompl_sub : P0_closedᶜ ⊆ (arrUnion segs)ᶜ := Set.compl_subset_compl.mpr hsub
    have hsub_cc : P0_closedᶜ ⊆ connectedComponentIn (arrUnion segs)ᶜ z :=
      isConnected_compl_P0_closed.isPreconnected.subset_connectedComponentIn hz_compl hcompl_sub
    exact not_isBounded_compl_P0_closed (hbdd.subset hsub_cc)

lemma mitosisSegs_mono (n : ℕ) (k : ℕ) : mitosisSegs n k ⊆ mitosisSegs n (k + 1) :=
  Set.subset_union_left

lemma arrUnion_mono {s₁ s₂ : Set (Set ℂ)} (h : s₁ ⊆ s₂) : arrUnion s₁ ⊆ arrUnion s₂ :=
  Set.biUnion_subset_biUnion_left h

lemma mitosisSegs_five_subset_P0_closed (k : ℕ) :
    arrUnion (mitosisSegs 5 k) ⊆ P0_closed ∧ frontier P0_open ⊆ arrUnion (mitosisSegs 5 k) := by
  induction k with
  | zero =>
    change arrUnion (gonEdges 5) ⊆ P0_closed ∧ frontier P0_open ⊆ arrUnion (gonEdges 5)
    rw [arrUnion_gonEdges_five]
    exact ⟨frontier_P0_open ▸ Set.diff_subset, Set.Subset.rfl⟩
  | succ k ih =>
    refine ⟨?_, ih.2.trans (arrUnion_mono (mitosisSegs_mono 5 k))⟩
    intro z hz
    simp only [arrUnion, mitosisSegs, mitosisStep, Set.mem_iUnion, Set.mem_union] at hz
    rcases hz with ⟨s, hs | hs, hzs⟩
    · exact ih.1 (Set.mem_iUnion₂.mpr ⟨s, hs, hzs⟩)
    · rcases hs with ⟨R, hR, p, q, ⟨_, hp⟩, ⟨_, hq⟩, _, rfl⟩
      have hRP : R ⊆ P0_open := cell_subset_P0_open ih.1 ih.2 hR
      have hpP : p ∈ P0_closed := (closure_mono hRP).trans (closure_P0_open ▸ Set.Subset.rfl) (frontier_subset_closure hp)
      have hqP : q ∈ P0_closed := (closure_mono hRP).trans (closure_P0_open ▸ Set.Subset.rfl) (frontier_subset_closure hq)
      exact convex_P0_closed.segment_subset hpP hqP hzs

/-- Helper: cells of `mitosisSegs 5 0` are just `P0_open`. -/
lemma cell_eq_P0_open_at_zero {R : Set ℂ} (hR : R ∈ cells (mitosisSegs 5 0)) : R = P0_open := by
  have hsub : R ⊆ P0_open :=
    cell_subset_P0_open (mitosisSegs_five_subset_P0_closed 0).1 (mitosisSegs_five_subset_P0_closed 0).2 hR
  rcases hR with ⟨z, hz, rfl, _⟩
  have hzP : z ∈ P0_open := hsub (mem_connectedComponentIn hz)
  apply Set.Subset.antisymm hsub
  have hdisj : P0_open ⊆ (arrUnion (mitosisSegs 5 0))ᶜ := by
    change P0_open ⊆ (arrUnion (gonEdges 5))ᶜ
    rw [arrUnion_gonEdges_five, frontier_P0_open]
    intro x hx hdiff
    exact hdiff.2 hx
  exact convex_P0_open.isPreconnected.subset_connectedComponentIn hzP hdisj

/-- Scaled concentric pentagons, vertices, diagonals, and star-point triangles. -/
def P_open (m : ℕ) : Set ℂ := (ρ ^ m) • P0_open
def P_closed (m : ℕ) : Set ℂ := (ρ ^ m) • P0_closed
def verts (m : ℕ) : Set ℂ := (ρ ^ m) • Set.range v
def diags (m : ℕ) : Set (Set ℂ) := (fun s => (ρ ^ m) • s) '' diags0
def T_open (m : ℕ) : Set ℂ := (ρ ^ m) • T0_open

lemma P_open_succ (m : ℕ) : P_open (m + 1) = (ρ ^ m) • (ρ • P0_open) := by
  simp only [P_open, pow_succ, mul_smul]

lemma P_closed_succ (m : ℕ) : P_closed (m + 1) = (ρ ^ m) • (ρ • P0_closed) := by
  simp only [P_closed, pow_succ, mul_smul]

lemma verts_succ (m : ℕ) : verts (m + 1) = (ρ ^ m) • (ρ • Set.range v) := by
  simp only [verts, pow_succ, mul_smul]

lemma isOpen_P_open (m : ℕ) : IsOpen (P_open m) :=
  isOpen_smul (ρ_pow_ne_zero m) isOpen_P0_open

lemma isConnected_P_open (m : ℕ) : IsConnected (P_open m) :=
  ⟨⟨0, ⟨0, zero_mem_P0_open, smul_zero _⟩⟩,
    (convex_P0_open.smul (ρ ^ m)).isPreconnected⟩

lemma isBounded_P_open (m : ℕ) : Bornology.IsBounded (P_open m) :=
  isBounded_smul (ρ ^ m) isBounded_P0_open

lemma P_open_succ_subset (m : ℕ) : P_open (m + 1) ⊆ P_open m := by
  rw [P_open_succ, P_open]
  exact Set.smul_set_mono smul_P0_open_subset_P0_open

lemma P_closed_succ_subset_P_open (m : ℕ) : P_closed (m + 1) ⊆ P_open m := by
  rw [P_closed_succ, P_open]
  exact Set.smul_set_mono smul_P0_closed_subset_P0_open

/-- Inductive invariant at generation `m`. -/
def Inv (m : ℕ) : Prop :=
  Disjoint (P_open m) (arrUnion (mitosisSegs 5 m)) ∧
  frontier (P_open m) ⊆ arrUnion (mitosisSegs 5 m) ∧
  arrVertices (mitosisSegs 5 m) ∩ frontier (P_open m) = verts m ∧
  ∀ R ∈ cells (mitosisSegs 5 m), R ≠ P_open m →
    ∃ H : Set ℂ, Convex ℝ H ∧ IsClosed H ∧ R ⊆ H ∧ Disjoint H (P_open m)

lemma inv_zero : Inv 0 := by
  have hP : P_open 0 = P0_open := by simp [P_open]
  have hv : verts 0 = Set.range v := by simp [verts]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP]; change Disjoint P0_open (arrUnion (gonEdges 5))
    rw [arrUnion_gonEdges_five, frontier_P0_open, Set.disjoint_left]
    exact fun _ hx h => h.2 hx
  · rw [hP]; change frontier P0_open ⊆ arrUnion (gonEdges 5)
    rw [arrUnion_gonEdges_five]
  · rw [hP, hv]; change arrVertices (gonEdges 5) ∩ frontier P0_open = Set.range v
    rw [arrVertices_gonEdges_five]
    apply Set.inter_eq_left.mpr
    rintro _ ⟨j, rfl⟩
    exact side_subset_frontier_P0 j (left_mem_segment ℝ _ _)
  · intro R hR hne
    rw [hP] at hne
    exact absurd (cell_eq_P0_open_at_zero hR) hne

/-- What happens to `mitosisSegs 5 (m + 1)` inside `P_open m`, given `Inv m`. -/
lemma step_diags_subset {m : ℕ} (hInv : Inv m) :
    diags m ⊆ mitosisSegs 5 (m + 1) := by
  have hcell : P_open m ∈ cells (mitosisSegs 5 m) :=
    isCell_of_open_connected_bounded (isOpen_P_open m) (isConnected_P_open m)
      (isBounded_P_open m) hInv.1 hInv.2.1
  intro s hs
  right
  simp only [Set.mem_iUnion]
  refine ⟨P_open m, hcell, ?_⟩
  rw [hInv.2.2.1, verts, chordsOf_smul (ρ_pow_ne_zero m), chordsOf_v_eq]
  rcases hs with ⟨s₀, hs₀, rfl⟩
  exact ⟨s₀, Or.inr hs₀, rfl⟩

lemma step_segs_inter_P_open {m : ℕ} (hInv : Inv m) {s : Set ℂ}
    (hs : s ∈ mitosisSegs 5 (m + 1)) (hinter : (s ∩ P_open m).Nonempty) :
    s ∈ diags m := by
  rcases hs with hs_old | hs_new
  · rcases hinter with ⟨z, hzs, hzP⟩
    exfalso
    exact Set.disjoint_left.mp hInv.1 hzP (Set.mem_iUnion₂.mpr ⟨s, hs_old, hzs⟩)
  · simp only [Set.mem_iUnion] at hs_new
    rcases hs_new with ⟨R, hR, hsR⟩
    by_cases hReq : R = P_open m
    · subst hReq
      rw [hInv.2.2.1, verts, chordsOf_smul (ρ_pow_ne_zero m), chordsOf_v_eq] at hsR
      rcases hsR with ⟨s₀, hs₀ | hs₀, rfl⟩
      · exfalso
        rcases hinter with ⟨z, hzs, hzP⟩
        have hfr : z ∈ frontier (P_open m) := by
          rw [P_open, frontier_smul (ρ_pow_ne_zero m)]
          rcases hzs with ⟨w, hw, rfl⟩
          exact Set.smul_mem_smul_set (arrUnion_gonEdges_five ▸ Set.mem_iUnion₂.mpr ⟨s₀, hs₀, hw⟩)
        exact Set.disjoint_left.mp hInv.1 hzP (hInv.2.1 hfr)
      · exact ⟨s₀, hs₀, rfl⟩
    · exfalso
      rcases hInv.2.2.2 R hR hReq with ⟨H, hHconv, hHcl, hRH, hHdisj⟩
      rcases hsR with ⟨p, q, ⟨_, hp⟩, ⟨_, hq⟩, _, rfl⟩
      have hpH : p ∈ H := (closure_minimal hRH hHcl) (frontier_subset_closure hp)
      have hqH : q ∈ H := (closure_minimal hRH hHcl) (frontier_subset_closure hq)
      rcases hinter with ⟨z, hzs, hzP⟩
      exact Set.disjoint_left.mp hHdisj (hHconv.segment_subset hpH hqH hzs) hzP

/-- Half-plane separation for a cell inside `P_open m` disjoint from `P_open (m + 1)`. -/
lemma inv_succ {m : ℕ} (hInv : Inv m) : Inv (m + 1) := by
  have hr : ρ ^ m ≠ 0 := ρ_pow_ne_zero m
  have hdiags : diags m ⊆ mitosisSegs 5 (m + 1) := step_diags_subset hInv
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Disjoint (P_open (m + 1)) (arrUnion (mitosisSegs 5 (m + 1)))
    rw [Set.disjoint_left]
    intro z hz hU
    simp only [arrUnion, Set.mem_iUnion] at hU
    rcases hU with ⟨s, hs, hzs⟩
    have hzPm : z ∈ P_open m := P_open_succ_subset m hz
    have hs_diag : s ∈ diags m := step_segs_inter_P_open hInv hs ⟨z, hzs, hzPm⟩
    rcases hs_diag with ⟨s₀, hs₀, rfl⟩
    rw [P_open_succ] at hz
    rcases hz with ⟨w, hw, rfl⟩
    rcases hzs with ⟨w', hw', hww⟩
    have hEq : w' = w := smul_right_injective ℂ hr hww
    subst hEq
    exact Set.disjoint_left.mp disjoint_smul_P0_open_arrUnion_diags0 hw
      (Set.mem_iUnion₂.mpr ⟨s₀, hs₀, hw'⟩)
  · -- (2) frontier (P_open (m + 1)) ⊆ arrUnion (mitosisSegs 5 (m + 1))
    intro z hz
    rw [P_open_succ, frontier_smul hr] at hz
    rcases hz with ⟨w, hw, rfl⟩
    have hwd := frontier_smul_P0_open_subset_arrUnion_diags0 hw
    simp only [arrUnion, Set.mem_iUnion] at hwd
    rcases hwd with ⟨s₀, hs₀, hws⟩
    exact Set.mem_iUnion₂.mpr ⟨(ρ ^ m) • s₀, hdiags ⟨s₀, hs₀, rfl⟩, Set.smul_mem_smul_set hws⟩
  · -- (3) arrVertices (mitosisSegs 5 (m + 1)) ∩ frontier (P_open (m + 1)) = verts (m + 1)
    ext z
    constructor
    · rintro ⟨⟨s₁, s₂, hs₁, hs₂, hne, hz₁, hz₂⟩, hfr⟩
      have hzPm : z ∈ P_open m := by
        apply P_closed_succ_subset_P_open m
        have hcl := frontier_subset_closure hfr
        rwa [P_open, closure_smul (ρ_pow_ne_zero (m + 1)), closure_P0_open] at hcl
      have hs₁d : s₁ ∈ diags m := step_segs_inter_P_open hInv hs₁ ⟨z, hz₁, hzPm⟩
      have hs₂d : s₂ ∈ diags m := step_segs_inter_P_open hInv hs₂ ⟨z, hz₂, hzPm⟩
      rcases hs₁d with ⟨s₁₀, hs₁₀, rfl⟩
      rcases hs₂d with ⟨s₂₀, hs₂₀, rfl⟩
      rw [P_open_succ, frontier_smul hr] at hfr
      rcases hfr with ⟨w, hw, rfl⟩
      rcases hz₁ with ⟨w₁, hw₁, heq₁⟩
      rcases hz₂ with ⟨w₂, hw₂, heq₂⟩
      have hw₁' : w₁ = w := smul_right_injective ℂ hr heq₁
      have hw₂' : w₂ = w := smul_right_injective ℂ hr heq₂
      rw [hw₁'] at hw₁
      rw [hw₂'] at hw₂
      have hsne : s₁₀ ≠ s₂₀ := fun h => hne (by rw [h])
      have hwv : w ∈ ρ • Set.range v := by
        rw [← diags0_inter_on_frontier_smul_P0]
        exact ⟨⟨s₁₀, s₂₀, hs₁₀, hs₂₀, hsne, hw₁, hw₂⟩, hw⟩
      rw [verts_succ]
      exact Set.smul_mem_smul_set hwv
    · intro hz
      rw [verts_succ] at hz
      rcases hz with ⟨w, hw, rfl⟩
      rw [← diags0_inter_on_frontier_smul_P0] at hw
      rcases hw with ⟨⟨s₁₀, s₂₀, hs₁₀, hs₂₀, hne, hw₁, hw₂⟩, hfr⟩
      refine ⟨⟨(ρ ^ m) • s₁₀, (ρ ^ m) • s₂₀, hdiags ⟨s₁₀, hs₁₀, rfl⟩,
        hdiags ⟨s₂₀, hs₂₀, rfl⟩, fun h => hne (smul_set_injective hr h),
        Set.smul_mem_smul_set hw₁, Set.smul_mem_smul_set hw₂⟩, ?_⟩
      rw [P_open_succ, frontier_smul hr]
      exact Set.smul_mem_smul_set hfr
  · -- (4) Separation of cells R ≠ P_open (m + 1)
    intro R' hR' hne
    rcases hR' with ⟨z, hz, rfl, hbdd⟩
    have hR'_conn : IsConnected (connectedComponentIn (arrUnion (mitosisSegs 5 (m + 1)))ᶜ z) :=
      ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩
    by_cases hzPm : z ∈ P_open m
    · -- Case 2: R' ⊆ P_open m
      have hR'_sub_Pm : connectedComponentIn (arrUnion (mitosisSegs 5 (m + 1)))ᶜ z ⊆ P_open m := by
        apply subset_of_connected_disjoint_frontier hR'_conn (isOpen_P_open m)
        · rw [Set.disjoint_left]
          intro x hx hxf
          exact connectedComponentIn_subset _ z hx
            (arrUnion_mono (mitosisSegs_mono 5 m) (hInv.2.1 hxf))
        · exact ⟨z, mem_connectedComponentIn hz, hzPm⟩
      -- z ∉ P_open (m + 1) (otherwise R' = P_open (m + 1))
      have hz_not_succ : z ∉ P_open (m + 1) := by
        intro hz1
        apply hne
        have hdisj1 : Disjoint (P_open (m + 1)) (arrUnion (mitosisSegs 5 (m + 1))) := by
          rw [Set.disjoint_left]
          intro x hx hU
          simp only [arrUnion, Set.mem_iUnion] at hU
          rcases hU with ⟨s, hs, hxs⟩
          have hs_d := step_segs_inter_P_open hInv hs ⟨x, hxs, P_open_succ_subset m hx⟩
          rcases hs_d with ⟨s₀, hs₀, rfl⟩
          rw [P_open_succ] at hx
          rcases hx with ⟨w, hw, rfl⟩
          rcases hxs with ⟨w', hw', hww⟩
          have hEq : w' = w := smul_right_injective ℂ hr hww
          subst hEq
          exact Set.disjoint_left.mp disjoint_smul_P0_open_arrUnion_diags0 hw
            (Set.mem_iUnion₂.mpr ⟨s₀, hs₀, hw'⟩)
        have hfr1 : frontier (P_open (m + 1)) ⊆ arrUnion (mitosisSegs 5 (m + 1)) := by
          intro x hx
          rw [P_open_succ, frontier_smul hr] at hx
          rcases hx with ⟨w, hw, rfl⟩
          have hwd := frontier_smul_P0_open_subset_arrUnion_diags0 hw
          simp only [arrUnion, Set.mem_iUnion] at hwd
          rcases hwd with ⟨s₀, hs₀, hws⟩
          exact Set.mem_iUnion₂.mpr ⟨(ρ ^ m) • s₀, hdiags ⟨s₀, hs₀, rfl⟩, Set.smul_mem_smul_set hws⟩
        apply Set.Subset.antisymm
        · apply subset_of_connected_disjoint_frontier hR'_conn (isOpen_P_open (m + 1))
          · rw [Set.disjoint_left]
            intro x hx hxf
            exact connectedComponentIn_subset _ z hx (hfr1 hxf)
          · exact ⟨z, mem_connectedComponentIn hz, hz1⟩
        · exact (isConnected_P_open (m + 1)).isPreconnected.subset_connectedComponentIn hz1
            hdisj1.subset_compl_right
      -- Pull back z to w = (ρ^m)⁻¹ • z ∈ P0_open \ (ρ • P0_open)
      let w : ℂ := (ρ ^ m)⁻¹ • z
      have hzw : z = (ρ ^ m) • w := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
      have hw_not : w ∉ ρ • P0_open := fun h => hz_not_succ (by rw [P_open_succ, hzw]; exact Set.smul_mem_smul_set h)
      rw [mem_smul_P0_open_iff] at hw_not
      push_neg at hw_not
      rcases hw_not with ⟨k, hk⟩
      -- Let H = (ρ^m) • {x | c1 ≤ dot (v k) x}
      let H0 : Set ℂ := {x : ℂ | c1 ≤ dot (v k) x}
      let H : Set ℂ := (ρ ^ m) • H0
      refine ⟨H, ?_, ?_, ?_, ?_⟩
      · have hH0 : Convex ℝ H0 := by
          intro x hx y hy a b ha hb hab
          change c1 ≤ dot (v k) (a • x + b • y)
          rw [dot_add_right, dot_smul_right, dot_smul_right]
          have h1 := mul_le_mul_of_nonneg_left (show c1 ≤ dot (v k) x from hx) ha
          have h2 := mul_le_mul_of_nonneg_left (show c1 ≤ dot (v k) y from hy) hb
          have hsum : a * c1 + b * c1 = c1 := by linear_combination c1 * hab
          linarith
        exact hH0.smul (ρ ^ m)
      · exact isClosed_smul hr (isClosed_le continuous_const (continuous_dot (v k)))
      · -- Show R' ⊆ H by connectedness of R' and the fact that P_open m ∩ {dot (v k) ((ρ^m)⁻¹ • x) = c1} ⊆ arrUnion
        let U : Set ℂ := (ρ ^ m) • {x : ℂ | c1 < dot (v k) x}
        have hU_open : IsOpen U := isOpen_smul hr (isOpen_lt continuous_const (continuous_dot (v k)))
        have hU_sub_H : U ⊆ H := Set.smul_set_mono fun _ (hx : c1 < dot (v k) _) => le_of_lt hx
        have hw_gt : c1 < dot (v k) w := by
          refine lt_of_le_of_ne hk ?_
          intro heq
          have hwP0 : w ∈ P0_closed := by
            apply P0_open_subset_P0_closed
            rcases hzPm with ⟨w', hw', hww⟩
            have : w' = w := smul_right_injective ℂ hr (hww.trans hzw)
            exact this ▸ hw'
          have hwd : w ∈ diag0 (k + 4) := by
            apply mem_diag0_of_mem_P0_closed_dot_eq (k + 4) hwP0
            have : (k + 4) + 1 = k := by fin_cases k <;> rfl
            rw [this]; exact heq.symm
          exact hz (Set.mem_iUnion₂.mpr ⟨(ρ ^ m) • diag0 (k + 4),
            hdiags ⟨diag0 (k + 4), ⟨k + 4, rfl⟩, rfl⟩, hzw ▸ Set.smul_mem_smul_set hwd⟩)
        have hzU : z ∈ U := hzw ▸ Set.smul_mem_smul_set hw_gt
        have hdisj_fr : Disjoint (connectedComponentIn (arrUnion (mitosisSegs 5 (m + 1)))ᶜ z) (frontier U) := by
          rw [Set.disjoint_left]
          intro x hx hxf
          have hxPm : x ∈ P_open m := hR'_sub_Pm hx
          rw [frontier_smul hr] at hxf
          rcases hxf with ⟨y, hy, rfl⟩
          have hy_eq : dot (v k) y = c1 := by
            rw [(isOpen_lt continuous_const (continuous_dot (v k))).frontier_eq] at hy
            have hle : c1 ≤ dot (v k) y :=
              closure_minimal (fun _ h => le_of_lt h) (isClosed_le continuous_const (continuous_dot (v k))) hy.1
            have hge : dot (v k) y ≤ c1 := not_lt.mp hy.2
            exact le_antisymm hge hle
          have hyP0 : y ∈ P0_closed := by
            apply P0_open_subset_P0_closed
            rcases hxPm with ⟨y', hy', hyy⟩
            have : y' = y := smul_right_injective ℂ hr hyy
            exact this ▸ hy'
          have hyd : y ∈ diag0 (k + 4) := by
            apply mem_diag0_of_mem_P0_closed_dot_eq (k + 4) hyP0
            have : (k + 4) + 1 = k := by fin_cases k <;> rfl
            rw [this]; exact hy_eq
          exact connectedComponentIn_subset _ z hx
            (Set.mem_iUnion₂.mpr ⟨(ρ ^ m) • diag0 (k + 4),
              hdiags ⟨diag0 (k + 4), ⟨k + 4, rfl⟩, rfl⟩, Set.smul_mem_smul_set hyd⟩)
        exact (subset_of_connected_disjoint_frontier hR'_conn hU_open hdisj_fr
          ⟨z, mem_connectedComponentIn hz, hzU⟩).trans hU_sub_H
      · -- Disjoint H (P_open (m + 1))
        rw [P_open_succ, Set.disjoint_left]
        rintro _ ⟨x, hxH, rfl⟩ ⟨y, hyP, hxy⟩
        have hyx : y = x := smul_right_injective ℂ hr hxy
        rw [hyx] at hyP
        have hlt := (mem_smul_P0_open_iff.mp hyP) k
        linarith [show c1 ≤ dot (v k) x from hxH]
    · -- Case 1: z ∉ P_open m, lift to a cell R of mitosisSegs 5 m
      have hz_old : z ∉ arrUnion (mitosisSegs 5 m) :=
        fun h => hz (arrUnion_mono (mitosisSegs_mono 5 m) h)
      let R : Set ℂ := connectedComponentIn (arrUnion (mitosisSegs 5 m))ᶜ z
      have hR_sub_P0 : R ⊆ P0_open := by
        -- Show R is bounded by showing z ∈ P0_open!
        have hzP0 : z ∈ P0_open := by
          have hsub0 := cell_subset_P0_open
            (mitosisSegs_five_subset_P0_closed (m + 1)).1
            (mitosisSegs_five_subset_P0_closed (m + 1)).2
            ⟨z, hz, rfl, hbdd⟩
          exact hsub0 (mem_connectedComponentIn hz)
        apply subset_of_connected_disjoint_frontier
          ⟨⟨z, mem_connectedComponentIn hz_old⟩, isPreconnected_connectedComponentIn⟩
          isOpen_P0_open
        · rw [Set.disjoint_left]
          intro x hx hxf
          exact connectedComponentIn_subset _ z hx ((mitosisSegs_five_subset_P0_closed m).2 hxf)
        · exact ⟨z, mem_connectedComponentIn hz_old, hzP0⟩
      have hR_cell : R ∈ cells (mitosisSegs 5 m) :=
        ⟨z, hz_old, rfl, isBounded_P0_open.subset hR_sub_P0⟩
      have hR_ne : R ≠ P_open m := fun heq => hzPm (heq ▸ mem_connectedComponentIn hz_old)
      rcases hInv.2.2.2 R hR_cell hR_ne with ⟨H, hHconv, hHcl, hRH, hHdisj⟩
      have hR'_sub_R : connectedComponentIn (arrUnion (mitosisSegs 5 (m + 1)))ᶜ z ⊆ R :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hz)
          ((connectedComponentIn_subset _ z).trans
            (Set.compl_subset_compl.mpr (arrUnion_mono (mitosisSegs_mono 5 m))))
      exact ⟨H, hHconv, hHcl, hR'_sub_R.trans hRH, hHdisj.mono_right (P_open_succ_subset m)⟩

lemma inv_all (m : ℕ) : Inv m := by
  induction m with
  | zero => exact inv_zero
  | succ m ih => exact inv_succ ih

/-- Now analyze `T_open m` at generations `m + 1` and `m + 2`. -/
lemma T_open_isCell_at_succ (m : ℕ) : IsCell (mitosisSegs 5 (m + 1)) (T_open m) := by
  have hInv := inv_all m
  have hr := ρ_pow_ne_zero m
  have hdiags := step_diags_subset hInv
  apply isCell_of_open_connected_bounded
  · exact isOpen_smul hr isOpen_T0_open
  · exact ⟨⟨(ρ ^ m) • ((1 / 3 : ℝ) • (A0 + B0 + C0)), Set.smul_mem_smul_set centroid_mem_T0_open⟩,
      (convex_T0_open.smul (ρ ^ m)).isPreconnected⟩
  · exact isBounded_smul (ρ ^ m) isBounded_T0_open
  · rw [Set.disjoint_left]
    intro z hz hU
    simp only [arrUnion, Set.mem_iUnion] at hU
    rcases hU with ⟨s, hs, hzs⟩
    have hzPm : z ∈ P_open m := Set.smul_set_mono T0_open_subset_P0_open hz
    have hs_d := step_segs_inter_P_open hInv hs ⟨z, hzs, hzPm⟩
    rcases hs_d with ⟨s₀, hs₀, rfl⟩
    rcases hz with ⟨w, hw, rfl⟩
    rcases hzs with ⟨w', hw', hww⟩
    have : w' = w := smul_right_injective ℂ hr hww
    subst this
    exact Set.disjoint_left.mp T0_open_disjoint_arrUnion_diags0 hw
      (Set.mem_iUnion₂.mpr ⟨s₀, hs₀, hw'⟩)
  · intro z hz
    rw [T_open, frontier_smul hr] at hz
    rcases hz with ⟨w, hw, rfl⟩
    have hwd := frontier_T0_open_subset_arrUnion_diags0 hw
    simp only [arrUnion, Set.mem_iUnion] at hwd
    rcases hwd with ⟨s₀, hs₀, hws⟩
    exact Set.mem_iUnion₂.mpr ⟨(ρ ^ m) • s₀, hdiags ⟨s₀, hs₀, rfl⟩, Set.smul_mem_smul_set hws⟩

lemma T_open_arrVertices_at_succ (m : ℕ) :
    arrVertices (mitosisSegs 5 (m + 1)) ∩ frontier (T_open m) = (ρ ^ m) • ({A0, B0, C0} : Set ℂ) := by
  have hInv := inv_all m
  have hr := ρ_pow_ne_zero m
  have hdiags := step_diags_subset hInv
  ext z
  constructor
  · rintro ⟨⟨s₁, s₂, hs₁, hs₂, hne, hz₁, hz₂⟩, hfr⟩
    rw [T_open, frontier_smul hr] at hfr
    rcases hfr with ⟨w, hw, rfl⟩
    by_cases hwA : w = A0
    · exact Set.smul_mem_smul_set (by simp [hwA])
    · have hwcl : w ∈ T0_closed := by
        rw [isOpen_T0_open.frontier_eq, closure_T0_open] at hw
        exact hw.1
      have hzPm : (ρ ^ m) • w ∈ P_open m :=
        Set.smul_mem_smul_set (T0_closed_diff_A0_subset_P0_open hwcl hwA)
      have hs₁d := step_segs_inter_P_open hInv hs₁ ⟨(ρ ^ m) • w, hz₁, hzPm⟩
      have hs₂d := step_segs_inter_P_open hInv hs₂ ⟨(ρ ^ m) • w, hz₂, hzPm⟩
      rcases hs₁d with ⟨_, ⟨i, rfl⟩, rfl⟩
      rcases hs₂d with ⟨_, ⟨j, rfl⟩, rfl⟩
      rcases hz₁ with ⟨w₁, hw₁, heq₁⟩
      rcases hz₂ with ⟨w₂, hw₂, heq₂⟩
      have hw₁' : w₁ = w := smul_right_injective ℂ hr heq₁
      have hw₂' : w₂ = w := smul_right_injective ℂ hr heq₂
      rw [hw₁'] at hw₁
      rw [hw₂'] at hw₂
      have hij : i ≠ j := fun h => hne (by rw [h])
      have hi1 : i ≠ 1 := fun h =>
        Set.disjoint_left.mp T0_closed_disjoint_diag0_one hwcl (h ▸ hw₁)
      have hi2 : i ≠ 2 := fun h =>
        Set.disjoint_left.mp T0_closed_disjoint_diag0_two hwcl (h ▸ hw₁)
      have hj1 : j ≠ 1 := fun h =>
        Set.disjoint_left.mp T0_closed_disjoint_diag0_one hwcl (h ▸ hw₂)
      have hj2 : j ≠ 2 := fun h =>
        Set.disjoint_left.mp T0_closed_disjoint_diag0_two hwcl (h ▸ hw₂)
      have hdot_i := dot_v_on_diag0 i hw₁
      have hdot_j := dot_v_on_diag0 j hw₂
      -- i, j ∈ {0, 3, 4} and i ≠ j
      have hEq_mem : w = B0 ∨ w = C0 := by
        have hsum := bary_sum w
        have hweq := bary_eq w
        have h03 : dot (v 1) w = c1 → dot (v 4) w = c1 → False := by
          intro h1 h4
          have hB : baryB w = 0 := by unfold baryB; rw [h4, sub_self, zero_div]
          have hC : baryC w = 0 := by unfold baryC; rw [h1, sub_self, zero_div]
          have hA : baryA w = 1 := by linarith
          rw [hA, hB, hC, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hweq
          exact hwA hweq.symm
        have h04 : dot (v 1) w = c1 → dot (v 0) w = c1 → w = B0 := by
          intro h1 h0
          have hA : baryA w = 0 := by unfold baryA; rw [h0, sub_self, zero_div]
          have hC : baryC w = 0 := by unfold baryC; rw [h1, sub_self, zero_div]
          have hB : baryB w = 1 := by linarith
          rw [hA, hB, hC, zero_smul, one_smul, zero_smul, zero_add, add_zero] at hweq
          exact hweq.symm
        have h34 : dot (v 4) w = c1 → dot (v 0) w = c1 → w = C0 := by
          intro h4 h0
          have hA : baryA w = 0 := by unfold baryA; rw [h0, sub_self, zero_div]
          have hB : baryB w = 0 := by unfold baryB; rw [h4, sub_self, zero_div]
          have hC : baryC w = 1 := by linarith
          rw [hA, hB, hC, zero_smul, zero_smul, one_smul, zero_add, zero_add] at hweq
          exact hweq.symm
        fin_cases i <;> fin_cases j
        all_goals
          first
          | exact absurd rfl hij
          | exact absurd rfl hi1
          | exact absurd rfl hi2
          | exact absurd rfl hj1
          | exact absurd rfl hj2
          | exact absurd (h03 hdot_i hdot_j) id
          | exact absurd (h03 hdot_j hdot_i) id
          | exact Or.inl (h04 hdot_i hdot_j)
          | exact Or.inl (h04 hdot_j hdot_i)
          | exact Or.inr (h34 hdot_i hdot_j)
          | exact Or.inr (h34 hdot_j hdot_i)
      rcases hEq_mem with rfl | rfl
      · exact Set.smul_mem_smul_set (by simp)
      · exact Set.smul_mem_smul_set (by simp)
  · rintro ⟨w, hw, rfl⟩
    have hdiag_ne : ∀ i j : Fin 5, i ≠ j → diag0 i ≠ diag0 j := by
      intro i j hij heq
      have h1 := dot_v_on_diag0 j (by rw [← heq]; exact left_mem_segment ℝ (v i) (v (i + 2)))
      have h2 := dot_v_on_diag0 j (by rw [← heq]; exact right_mem_segment ℝ (v i) (v (i + 2)))
      rw [dot_v_v] at h1 h2
      fin_cases i <;> fin_cases j <;> simp_all <;> linarith [c1_lt_one, c2_lt_c1]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · refine ⟨⟨(ρ ^ m) • diag0 0, (ρ ^ m) • diag0 3, hdiags ⟨diag0 0, ⟨0, rfl⟩, rfl⟩,
        hdiags ⟨diag0 3, ⟨3, rfl⟩, rfl⟩,
        fun h => hdiag_ne 0 3 (by decide) (smul_set_injective hr h),
        Set.smul_mem_smul_set (seg_A0_B0_subset_diag0 (left_mem_segment ℝ _ _)),
        Set.smul_mem_smul_set (seg_A0_C0_subset_diag0 (left_mem_segment ℝ _ _))⟩, ?_⟩
      rw [T_open, frontier_smul hr]
      exact Set.smul_mem_smul_set (by rw [frontier_T0_open]; left; left; exact left_mem_segment ℝ _ _)
    · refine ⟨⟨(ρ ^ m) • diag0 0, (ρ ^ m) • diag0 4, hdiags ⟨diag0 0, ⟨0, rfl⟩, rfl⟩,
        hdiags ⟨diag0 4, ⟨4, rfl⟩, rfl⟩,
        fun h => hdiag_ne 0 4 (by decide) (smul_set_injective hr h),
        Set.smul_mem_smul_set (seg_A0_B0_subset_diag0 (right_mem_segment ℝ _ _)),
        Set.smul_mem_smul_set (seg_B0_C0_subset_diag0 (left_mem_segment ℝ _ _))⟩, ?_⟩
      rw [T_open, frontier_smul hr]
      exact Set.smul_mem_smul_set (by rw [frontier_T0_open]; left; left; exact right_mem_segment ℝ _ _)
    · refine ⟨⟨(ρ ^ m) • diag0 3, (ρ ^ m) • diag0 4, hdiags ⟨diag0 3, ⟨3, rfl⟩, rfl⟩,
        hdiags ⟨diag0 4, ⟨4, rfl⟩, rfl⟩,
        fun h => hdiag_ne 3 4 (by decide) (smul_set_injective hr h),
        Set.smul_mem_smul_set (seg_A0_C0_subset_diag0 (right_mem_segment ℝ _ _)),
        Set.smul_mem_smul_set (seg_B0_C0_subset_diag0 (right_mem_segment ℝ _ _))⟩, ?_⟩
      rw [T_open, frontier_smul hr]
      exact Set.smul_mem_smul_set (by rw [frontier_T0_open]; left; right; exact right_mem_segment ℝ _ _)

lemma T_open_isCell_at_succ_succ (m : ℕ) : IsCell (mitosisSegs 5 (m + 2)) (T_open m) := by
  have hInv := inv_all m
  have hr := ρ_pow_ne_zero m
  have hdiags := step_diags_subset hInv
  have hT_cell1 := T_open_isCell_at_succ m
  have hT_fr1 : frontier (T_open m) ⊆ arrUnion (mitosisSegs 5 (m + 1)) := by
    intro z hz
    rw [T_open, frontier_smul hr] at hz
    rcases hz with ⟨w, hw, rfl⟩
    have hwd := frontier_T0_open_subset_arrUnion_diags0 hw
    simp only [arrUnion, Set.mem_iUnion] at hwd
    rcases hwd with ⟨s₀, hs₀, hws⟩
    exact Set.mem_iUnion₂.mpr ⟨(ρ ^ m) • s₀, hdiags ⟨s₀, hs₀, rfl⟩, Set.smul_mem_smul_set hws⟩
  have hT_disj1 : Disjoint (T_open m) (arrUnion (mitosisSegs 5 (m + 1))) := by
    rcases hT_cell1 with ⟨z, hz, heq, _⟩
    rw [heq]
    exact Set.disjoint_left.mpr fun x hx => connectedComponentIn_subset _ z hx
  apply isCell_of_open_connected_bounded
  · exact isOpen_smul hr isOpen_T0_open
  · exact ⟨⟨(ρ ^ m) • ((1 / 3 : ℝ) • (A0 + B0 + C0)), Set.smul_mem_smul_set centroid_mem_T0_open⟩,
      (convex_T0_open.smul (ρ ^ m)).isPreconnected⟩
  · exact isBounded_smul (ρ ^ m) isBounded_T0_open
  · -- Disjoint (T_open m) (arrUnion (mitosisSegs 5 (m + 2)))
    rw [Set.disjoint_left]
    intro z hz hU
    rw [arrUnion, mitosisSegs, mitosisStep] at hU
    simp only [Set.mem_iUnion, Set.mem_union] at hU
    rcases hU with ⟨s, hs_old | hs_new, hzs⟩
    · exact Set.disjoint_left.mp hT_disj1 hz (Set.mem_iUnion₂.mpr ⟨s, hs_old, hzs⟩)
    · rcases hs_new with ⟨R, hR, hsR⟩
      by_cases hRT : R = T_open m
      · subst hRT
        rw [T_open_arrVertices_at_succ m, chordsOf_smul hr] at hsR
        rcases hsR with ⟨s₀, ⟨p, q, hp, hq, _, rfl⟩, rfl⟩
        rcases hz with ⟨w, hw, rfl⟩
        rcases hzs with ⟨w', hw', hww⟩
        have : w' = w := smul_right_injective ℂ hr hww
        subst this
        have hfr : w' ∈ frontier T0_open := by
          rw [frontier_T0_open]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          · left; left; exact (convex_segment A0 B0).segment_subset (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) hw'
          · left; left; exact hw'
          · left; right; exact hw'
          · left; left; rw [segment_symm] at hw'; exact hw'
          · left; left; exact (convex_segment A0 B0).segment_subset (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hw'
          · right; exact hw'
          · left; right; rw [segment_symm] at hw'; exact hw'
          · right; rw [segment_symm] at hw'; exact hw'
          · right; exact (convex_segment B0 C0).segment_subset (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hw'
        rw [isOpen_T0_open.frontier_eq] at hfr
        exact hfr.2 hw
      · -- R ≠ T_open m: separate R from T_open m by a closed convex set H!
        rcases hR with ⟨x, hx, rfl, hbdd⟩
        have hR_conn : IsConnected (connectedComponentIn (arrUnion (mitosisSegs 5 (m + 1)))ᶜ x) :=
          ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
        have hx_not_T : x ∉ T_open m := by
          intro hxT
          apply hRT
          apply Set.Subset.antisymm
          · apply subset_of_connected_disjoint_frontier hR_conn (isOpen_smul hr isOpen_T0_open)
            · rw [Set.disjoint_left]
              intro y hy hyf
              exact connectedComponentIn_subset _ x hy (hT_fr1 hyf)
            · exact ⟨x, mem_connectedComponentIn hx, hxT⟩
          · exact (convex_T0_open.smul (ρ ^ m)).isPreconnected.subset_connectedComponentIn hxT
              hT_disj1.subset_compl_right
        -- Split on whether x ∈ P_open m
        by_cases hxPm : x ∈ P_open m
        · -- R ⊆ P_open m, and x ∉ T_open m
          have hR_sub_Pm : connectedComponentIn (arrUnion (mitosisSegs 5 (m + 1)))ᶜ x ⊆ P_open m := by
            apply subset_of_connected_disjoint_frontier hR_conn (isOpen_P_open m)
            · rw [Set.disjoint_left]
              intro y hy hyf
              exact connectedComponentIn_subset _ x hy
                (arrUnion_mono (mitosisSegs_mono 5 m) (hInv.2.1 hyf))
            · exact ⟨x, mem_connectedComponentIn hx, hxPm⟩
          let y : ℂ := (ρ ^ m)⁻¹ • x
          have hxy : x = (ρ ^ m) • y := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
          have hy_not_T0 : y ∉ T0_open := fun h => hx_not_T (hxy ▸ Set.smul_mem_smul_set h)
          simp only [T0_open, Set.mem_setOf_eq, not_and_or, not_lt] at hy_not_T0
          -- Helper to get closed convex H containing R and disjoint from T_open m
          have hsep : ∃ H : Set ℂ, Convex ℝ H ∧ IsClosed H ∧
              connectedComponentIn (arrUnion (mitosisSegs 5 (m + 1)))ᶜ x ⊆ H ∧
              Disjoint H (T_open m) := by
            have hhalf : ∀ (u : ℂ) (d : Fin 5) (sgn : ℝ),
                (∀ w ∈ T0_open, sgn * dot u w < sgn * c1) →
                (∀ w ∈ P0_closed, dot u w = c1 → w ∈ diag0 d) →
                sgn * c1 ≤ sgn * dot u y →
                ∃ H : Set ℂ, Convex ℝ H ∧ IsClosed H ∧
                  connectedComponentIn (arrUnion (mitosisSegs 5 (m + 1)))ᶜ x ⊆ H ∧
                  Disjoint H (T_open m) := by
              intro u d sgn hT_lt hdiag_eq hy_ge
              let H0 : Set ℂ := {w : ℂ | sgn * c1 ≤ sgn * dot u w}
              let U0 : Set ℂ := {w : ℂ | sgn * c1 < sgn * dot u w}
              refine ⟨(ρ ^ m) • H0, ?_, ?_, ?_, ?_⟩
              · have hH0 : Convex ℝ H0 := by
                  intro a ha b hb α β hα hβ hαβ
                  change sgn * c1 ≤ sgn * dot u (α • a + β • b)
                  rw [dot_add_right, dot_smul_right, dot_smul_right]
                  have h1 := mul_le_mul_of_nonneg_left (show sgn * c1 ≤ sgn * dot u a from ha) hα
                  have h2 := mul_le_mul_of_nonneg_left (show sgn * c1 ≤ sgn * dot u b from hb) hβ
                  have hsum : α * (sgn * c1) + β * (sgn * c1) = sgn * c1 := by
                    linear_combination (sgn * c1) * hαβ
                  linarith
                exact hH0.smul (ρ ^ m)
              · exact isClosed_smul hr (isClosed_le continuous_const (continuous_const.mul (continuous_dot u)))
              · have hy_gt : sgn * c1 < sgn * dot u y := by
                  refine lt_of_le_of_ne hy_ge ?_
                  intro heq
                  have hsgn_ne : sgn ≠ 0 := by
                    intro h0
                    have := hT_lt _ centroid_mem_T0_open
                    simp [h0] at this
                  have hdot_eq : dot u y = c1 := by
                    have := mul_left_cancel₀ hsgn_ne heq.symm
                    exact this
                  have hyP0 : y ∈ P0_closed := by
                    apply P0_open_subset_P0_closed
                    rcases hxPm with ⟨y', hy', hyy⟩
                    have : y' = y := smul_right_injective ℂ hr (hyy.trans hxy)
                    exact this ▸ hy'
                  exact hx (Set.mem_iUnion₂.mpr ⟨(ρ ^ m) • diag0 d,
                    hdiags ⟨diag0 d, ⟨d, rfl⟩, rfl⟩,
                    hxy ▸ Set.smul_mem_smul_set (hdiag_eq y hyP0 hdot_eq)⟩)
                have hU_open : IsOpen ((ρ ^ m) • U0) :=
                  isOpen_smul hr (isOpen_lt continuous_const (continuous_const.mul (continuous_dot u)))
                have hdisj_fr : Disjoint (connectedComponentIn (arrUnion (mitosisSegs 5 (m + 1)))ᶜ x)
                    (frontier ((ρ ^ m) • U0)) := by
                  rw [Set.disjoint_left]
                  intro q hq hqf
                  have hqPm : q ∈ P_open m := hR_sub_Pm hq
                  rw [frontier_smul hr] at hqf
                  rcases hqf with ⟨w, hw, rfl⟩
                  have hU0_open : IsOpen U0 :=
                    isOpen_lt continuous_const (continuous_const.mul (continuous_dot u))
                  rw [hU0_open.frontier_eq] at hw
                  have hle : sgn * c1 ≤ sgn * dot u w :=
                    closure_minimal (fun _ h => le_of_lt h)
                      (isClosed_le continuous_const (continuous_const.mul (continuous_dot u))) hw.1
                  have hge : sgn * dot u w ≤ sgn * c1 := not_lt.mp hw.2
                  have hsgn_ne : sgn ≠ 0 := by
                    intro h0
                    have := hT_lt _ centroid_mem_T0_open
                    simp [h0] at this
                  have hdot_eq : dot u w = c1 := mul_left_cancel₀ hsgn_ne (le_antisymm hge hle)
                  have hwP0 : w ∈ P0_closed := by
                    apply P0_open_subset_P0_closed
                    rcases hqPm with ⟨w', hw', hww⟩
                    have : w' = w := smul_right_injective ℂ hr hww
                    exact this ▸ hw'
                  exact connectedComponentIn_subset _ x hq
                    (Set.mem_iUnion₂.mpr ⟨(ρ ^ m) • diag0 d,
                      hdiags ⟨diag0 d, ⟨d, rfl⟩, rfl⟩,
                      Set.smul_mem_smul_set (hdiag_eq w hwP0 hdot_eq)⟩)
                exact (subset_of_connected_disjoint_frontier hR_conn hU_open hdisj_fr
                  ⟨x, mem_connectedComponentIn hx, hxy ▸ Set.smul_mem_smul_set hy_gt⟩).trans
                  (Set.smul_set_mono fun _ (h : sgn * c1 < sgn * dot u _) => le_of_lt h)
              · rw [T_open, Set.disjoint_left]
                rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
                have : b = a := smul_right_injective ℂ hr hab
                subst this
                linarith [hT_lt b hb, show sgn * c1 ≤ sgn * dot u b from ha]
            rcases hy_not_T0 with h1 | h4 | h0
            · exact hhalf (v 1) 0 1 (fun w hw => by simpa using hw.1)
                (fun w hw heq => mem_diag0_of_mem_P0_closed_dot_eq 0 hw heq) (by simpa using h1)
            · exact hhalf (v 4) 3 1 (fun w hw => by simpa using hw.2.1)
                (fun w hw heq => mem_diag0_of_mem_P0_closed_dot_eq 3 hw heq) (by simpa using h4)
            · exact hhalf (v 0) 4 (-1) (fun w hw => by linarith [hw.2.2])
                (fun w hw heq => mem_diag0_of_mem_P0_closed_dot_eq 4 hw heq) (by linarith)
          rcases hsep with ⟨H, hHconv, hHcl, hRH, hHdisj⟩
          rcases hsR with ⟨p, q, ⟨_, hp⟩, ⟨_, hq⟩, _, rfl⟩
          have hpH : p ∈ H := (closure_minimal hRH hHcl) (frontier_subset_closure hp)
          have hqH : q ∈ H := (closure_minimal hRH hHcl) (frontier_subset_closure hq)
          exact Set.disjoint_left.mp hHdisj (hHconv.segment_subset hpH hqH hzs) hz
        · -- x ∉ P_open m: lift to a cell of mitosisSegs 5 m
          have hx_old : x ∉ arrUnion (mitosisSegs 5 m) :=
            fun h => hx (arrUnion_mono (mitosisSegs_mono 5 m) h)
          let R0 : Set ℂ := connectedComponentIn (arrUnion (mitosisSegs 5 m))ᶜ x
          have hR0_sub_P0 : R0 ⊆ P0_open := by
            have hxP0 : x ∈ P0_open := by
              have hsub0 := cell_subset_P0_open
                (mitosisSegs_five_subset_P0_closed (m + 1)).1
                (mitosisSegs_five_subset_P0_closed (m + 1)).2
                ⟨x, hx, rfl, hbdd⟩
              exact hsub0 (mem_connectedComponentIn hx)
            apply subset_of_connected_disjoint_frontier
              ⟨⟨x, mem_connectedComponentIn hx_old⟩, isPreconnected_connectedComponentIn⟩
              isOpen_P0_open
            · rw [Set.disjoint_left]
              intro q hq hqf
              exact connectedComponentIn_subset _ x hq ((mitosisSegs_five_subset_P0_closed m).2 hqf)
            · exact ⟨x, mem_connectedComponentIn hx_old, hxP0⟩
          have hR0_cell : R0 ∈ cells (mitosisSegs 5 m) :=
            ⟨x, hx_old, rfl, isBounded_P0_open.subset hR0_sub_P0⟩
          have hR0_ne : R0 ≠ P_open m := fun heq => hxPm (heq ▸ mem_connectedComponentIn hx_old)
          rcases hInv.2.2.2 R0 hR0_cell hR0_ne with ⟨H, hHconv, hHcl, hR0H, hHdisj⟩
          have hR_sub_R0 : connectedComponentIn (arrUnion (mitosisSegs 5 (m + 1)))ᶜ x ⊆ R0 :=
            isPreconnected_connectedComponentIn.subset_connectedComponentIn
              (mem_connectedComponentIn hx)
              ((connectedComponentIn_subset _ x).trans
                (Set.compl_subset_compl.mpr (arrUnion_mono (mitosisSegs_mono 5 m))))
          rcases hsR with ⟨p, q, ⟨_, hp⟩, ⟨_, hq⟩, _, rfl⟩
          have hpH : p ∈ H := (closure_minimal (hR_sub_R0.trans hR0H) hHcl) (frontier_subset_closure hp)
          have hqH : q ∈ H := (closure_minimal (hR_sub_R0.trans hR0H) hHcl) (frontier_subset_closure hq)
          have hzPm : z ∈ P_open m := Set.smul_set_mono T0_open_subset_P0_open hz
          exact Set.disjoint_left.mp hHdisj (hHconv.segment_subset hpH hqH hzs) hzPm
  · exact hT_fr1.trans (arrUnion_mono (mitosisSegs_mono 5 (m + 1)))

lemma frontier_T_open_subset_arrVertices (m : ℕ) :
    frontier (T_open m) ⊆ arrVertices (mitosisSegs 5 (m + 2)) := by
  have hInv := inv_all m
  have hr := ρ_pow_ne_zero m
  have hdiags : diags m ⊆ mitosisSegs 5 (m + 2) :=
    (step_diags_subset hInv).trans (mitosisSegs_mono 5 (m + 1))
  have hT_cell1 : T_open m ∈ cells (mitosisSegs 5 (m + 1)) := T_open_isCell_at_succ m
  have hchords : ∀ p q : ℂ, p ∈ ({A0, B0, C0} : Set ℂ) → q ∈ ({A0, B0, C0} : Set ℂ) → p ≠ q →
      (ρ ^ m) • segment ℝ p q ∈ mitosisSegs 5 (m + 2) := by
    intro p q hp hq hpq
    right
    simp only [Set.mem_iUnion]
    refine ⟨T_open m, hT_cell1, ?_⟩
    rw [T_open_arrVertices_at_succ m, chordsOf_smul hr]
    exact ⟨segment ℝ p q, ⟨p, q, hp, hq, hpq, rfl⟩, rfl⟩
  intro z hz
  rw [T_open, frontier_smul hr, frontier_T0_open] at hz
  rcases hz with ⟨w, (hw | hw) | hw, rfl⟩
  · refine ⟨(ρ ^ m) • segment ℝ A0 B0, (ρ ^ m) • diag0 0,
      hchords A0 B0 (by simp) (by simp) A0_ne_B0,
      hdiags ⟨diag0 0, ⟨0, rfl⟩, rfl⟩,
      fun h => seg_A0_B0_ne_diag0 (smul_set_injective hr h),
      Set.smul_mem_smul_set hw,
      Set.smul_mem_smul_set (seg_A0_B0_subset_diag0 hw)⟩
  · refine ⟨(ρ ^ m) • segment ℝ A0 C0, (ρ ^ m) • diag0 3,
      hchords A0 C0 (by simp) (by simp) A0_ne_C0,
      hdiags ⟨diag0 3, ⟨3, rfl⟩, rfl⟩,
      fun h => seg_A0_C0_ne_diag0 (smul_set_injective hr h),
      Set.smul_mem_smul_set hw,
      Set.smul_mem_smul_set (seg_A0_C0_subset_diag0 hw)⟩
  · refine ⟨(ρ ^ m) • segment ℝ B0 C0, (ρ ^ m) • diag0 4,
      hchords B0 C0 (by simp) (by simp) B0_ne_C0,
      hdiags ⟨diag0 4, ⟨4, rfl⟩, rfl⟩,
      fun h => seg_B0_C0_ne_diag0 (smul_set_injective hr h),
      Set.smul_mem_smul_set hw,
      Set.smul_mem_smul_set (seg_B0_C0_subset_diag0 hw)⟩

lemma sides_T_open_empty (m : ℕ) : sides (mitosisSegs 5 (m + 2)) (T_open m) = ∅ := by
  ext e
  simp only [sides, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨s, _, z, ⟨hzs, hzv⟩, rfl⟩ hsub
  have hz_mem : z ∈ connectedComponentIn (s \ arrVertices (mitosisSegs 5 (m + 2))) z :=
    mem_connectedComponentIn ⟨hzs, hzv⟩
  exact hzv (frontier_T_open_subset_arrVertices m (hsub hz_mem))

lemma zero_not_mem_T_open (m : ℕ) : (0 : ℂ) ∉ T_open m := by
  rintro ⟨w, hw, hw0⟩
  have : w = 0 := smul_right_injective ℂ (ρ_pow_ne_zero m) (hw0.trans (smul_zero (ρ ^ m)).symm)
  exact zero_not_mem_T0_open (this ▸ hw)

end OMA.P_oeis_a350000

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a350000.main) := by
  intro ⟨_, h2⟩
  obtain ⟨s, hs⟩ := h2 5 (by omega)
  have hcell := OMA.P_oeis_a350000.T_open_isCell_at_succ_succ s
  have hres := hs (s + 2) (by omega) (OMA.P_oeis_a350000.T_open s) hcell
  rcases hres with ⟨_, hcard⟩ | ⟨_, _, h0⟩
  · rw [OMA.P_oeis_a350000.sides_T_open_empty s, Set.encard_empty] at hcard
    rcases hcard with h | h <;> norm_num at h
  · exact OMA.P_oeis_a350000.zero_not_mem_T_open s h0
