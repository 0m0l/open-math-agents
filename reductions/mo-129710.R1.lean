import OMAStatements.S_mo_129710

-- Reduction mo-129710.R1 of Irrationality of the integral (Zurab Silagadze)
-- Credit: @science-prince
-- Statement by @avatarneil. Inspired by Alexandrov, arXiv:1304.7464, and the
-- conditional orthoscheme criterion of hexagon:2612.01491v1, Thm 1.1.
-- Neither of the two geometric/arithmetic inputs below is claimed as proved.

namespace OMA.R_mo_129710_R1

open Real Set MeasureTheory

/-- Normalized Schläfli formula for the path with angles u, π/3, π/3,
anchored at the B₄ chamber. In the basis of inward unit normals the ball is
zᵀGz ≤ 1 and the chamber is Gz ≥ 0. The constant Jacobian cancels. -/
def H1 : Prop :=
  let G : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun u =>
    !![1, -cos u, 0, 0; -cos u, 1, -(1/2), 0; 0, -(1/2), 1, -(1/2); 0, 0, -(1/2), 1]
  let V : ℝ → ℝ := fun u =>
    volume.real {z : Fin 4 → ℝ | dotProduct z ((G u).mulVec z) ≤ 1 ∧ 0 ≤ (G u).mulVec z} /
    volume.real {z : Fin 4 → ℝ | dotProduct z ((G u).mulVec z) ≤ 1}
  V (π/4) = 1/384 ∧ ∀ u ∈ Icc (π/4) (5*π/18),
    HasDerivAt V (arccos (sin u / √(4 * sin u ^ 2 - 1)) / (4 * π ^ 2)) u

/-- A restricted arithmetic input for acute spherical orthoschemes.
Rational chamber fraction forces positive determinant at cyclotomic conjugates.
Only the multiplier 7 for 5π/18 will be used. -/
def H2 : Prop :=
  let G : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun u =>
    !![1, -cos u, 0, 0; -cos u, 1, -(1/2), 0; 0, -(1/2), 1, -(1/2); 0, 0, -(1/2), 1]
  let V : ℝ → ℝ := fun u =>
    volume.real {z : Fin 4 → ℝ | dotProduct z ((G u).mulVec z) ≤ 1 ∧ 0 ≤ (G u).mulVec z} /
    volume.real {z : Fin 4 → ℝ | dotProduct z ((G u).mulVec z) ≤ 1}
  ∀ m n k : ℕ, 0 < n → Nat.Coprime k (2*n) →
    ∀ u : ℝ, u = m * π / n → 0 < u → u < π/2 → 0 < (G u).det →
    (∃ q : ℚ, V u = q) → 0 < (G (k * u)).det

/-- Exact path determinant, with no assumption on the angle. -/
theorem path_det (u : ℝ) :
    (!![1, -cos u, 0, 0; -cos u, 1, -(1/2), 0; 0, -(1/2), 1, -(1/2); 0, 0, -(1/2), 1] :
      Matrix (Fin 4) (Fin 4) ℝ).det = (1 - 3 * cos (2*u)) / 8 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, cos_two_mul]
  simp [Matrix.det_fin_three, Fin.succAbove, Fin.succ, Fin.ext_iff]
  ring

/-- The cubic controlling twice the sine of the original endpoint. -/
theorem endpoint_cubic :
    let x := 2 * sin (π/18)
    0 < x ∧ x < 1 ∧ x^3 - 3*x + 1 = 0 ∧
      (x^2-2)^3 - 3*(x^2-2) + 1 = 0 ∧ 2 + 3*(x^2-2) < 0 := by
  let x := 2 * sin (π/18)
  have hp : 0 < x := mul_pos (show (0:ℝ) < 2 by norm_num) (sin_pos_of_pos_of_lt_pi (x := π/18)
    (by linarith [pi_pos]) (by linarith [pi_pos]))
  have ht := sin_lt_sin_of_lt_of_le_pi_div_two (x := π/18) (y := π/6)
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [sin_pi_div_six] at ht
  have hl : x < 1 := by dsimp [x]; linarith
  have h := sin_three_mul (π/18)
  rw [show 3 * (π/18) = π/6 by ring, sin_pi_div_six] at h
  have he : x^3 - 3*x + 1 = 0 := by dsimp [x]; linarith only [h]
  refine ⟨hp, hl, he, ?_, ?_⟩
  · change (x^2-2)^3 - 3*(x^2-2) + 1 = 0
    linear_combination (x^3 - 3*x - 1) * he
  · change 2 + 3*(x^2-2) < 0
    nlinarith only [hp, hl, mul_pos hp (sub_pos.mpr hl)]

/-- A positive determinant becomes strictly negative under ζ₃₆ ↦ ζ₃₆⁷. -/
theorem determinant_signs :
    0 < (1 - 3 * cos (2 * (5*π/18))) / 8 ∧
      (1 - 3 * cos (2 * (7 * (5*π/18)))) / 8 < 0 := by
  obtain ⟨hp, _, _, _, hn⟩ := endpoint_cubic
  rw [show 2 * (5*π/18) = π/18 + π/2 by ring, cos_add_pi_div_two,
    show 2 * (7 * (5*π/18)) = -(2*(π/18)) + 2*π + 2*π by ring,
    cos_add_two_pi, cos_add_two_pi, cos_neg, cos_two_mul_eq_one_sub]
  constructor <;> linarith only [hp, hn]

/-- On the positive branch the length of the opposite edge is the half-angle. -/
theorem edge_identity {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ π) :
    2 * arccos (sin (s/2 + π/4) / √(4 * sin (s/2 + π/4)^2 - 1)) =
      π - arccos (sin s / (1 + 2 * sin s)) := by
  let u := s/2 + π/4
  have hu : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi
    (by dsimp [u]; linarith [pi_pos]) (by dsimp [u]; linarith [pi_pos])
  have h := cos_two_mul_eq_one_sub u
  rw [show 2*u = s + π/2 by dsimp [u]; ring, cos_add_pi_div_two] at h
  have hs' := sin_nonneg_of_nonneg_of_le_pi hs ht
  have hd : 0 < 4 * sin u^2 - 1 := by linarith
  let a := sin u / √(4 * sin u^2 - 1)
  have ha : 0 ≤ a := div_nonneg hu (sqrt_nonneg _)
  have hb : a ≤ 1 := by
    dsimp [a]
    rw [div_le_iff₀ (sqrt_pos.2 hd), one_mul, le_sqrt hu hd.le]
    linarith
  have hc : cos (2 * arccos a) = -(sin s / (1 + 2 * sin s)) := by
    rw [cos_two_mul, cos_arccos (by linarith : -1 ≤ a) hb]
    dsimp [a]
    rw [div_pow, sq_sqrt hd.le, show 4 * sin u^2 - 1 = 1 + 2 * sin s by linarith]
    have hne : 0 < 1 + 2 * sin s := by linarith
    field_simp
    linarith
  have he := congrArg arccos hc
  rw [arccos_cos (by linarith [arccos_nonneg a])
    (by linarith [arccos_le_pi_div_two.mpr ha]), arccos_neg] at he
  exact he

/-- Integrate the Schläfli differential after u = s/2 + π/4. -/
theorem chamber_identity (V : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ π)
    (hd : ∀ u ∈ Icc (π/4) (b/2 + π/4),
      HasDerivAt V (arccos (sin u / √(4 * sin u ^ 2 - 1)) / (4 * π ^ 2)) u) :
    V (b/2 + π/4) - V (π/4) =
      (b*π - ∫ s in (0 : ℝ)..b, arccos (sin s / (1 + 2 * sin s))) / (16 * π^2) := by
  let g : ℝ → ℝ := fun s => arccos (sin s / (1 + 2 * sin s))
  have hg : ContinuousOn g (uIcc 0 b) := by
    apply ContinuousOn.arccos
    refine continuous_sin.continuousOn.div (by fun_prop) ?_
    intro s hs
    rw [uIcc_of_le hb] at hs
    have h := sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans hb')
    dsimp
    linarith
  have deriv : ∀ s ∈ uIcc 0 b, HasDerivAt (fun y => V (y/2 + π/4))
      ((π - g s) / (16 * π^2)) s := by
    rw [uIcc_of_le hb]
    intro s hs
    have hu := hd (s/2 + π/4) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hu' := hu.comp s (((hasDerivAt_id' s).div_const 2).add_const (π/4))
    dsimp [g]
    rw [← edge_identity hs.1 (hs.2.trans hb')]
    exact hu'.congr_deriv (by ring)
  have hi : IntervalIntegrable g volume 0 b := hg.intervalIntegrable
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    ((intervalIntegrable_const.sub hi).div_const (16 * π^2))
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, zero_div, zero_add] at hh
  exact hh.symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_129710.main := by
  intro h₁ h₂
  let G : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun u =>
    !![1, -cos u, 0, 0; -cos u, 1, -(1/2), 0; 0, -(1/2), 1, -(1/2); 0, 0, -(1/2), 1]
  let V : ℝ → ℝ := fun u =>
    volume.real {z : Fin 4 → ℝ | dotProduct z ((G u).mulVec z) ≤ 1 ∧ 0 ≤ (G u).mulVec z} /
    volume.real {z : Fin 4 → ℝ | dotProduct z ((G u).mulVec z) ≤ 1}
  obtain ⟨hbase, hd⟩ := h₁
  have he := chamber_identity V (π/18) (by linarith [pi_pos]) (by linarith [pi_pos])
    (by rw [show π/18/2 + π/4 = 5*π/18 by ring]; exact hd)
  change V (π/4) = 1/384 at hbase
  rw [show π/18/2 + π/4 = 5*π/18 by ring, hbase] at he
  have ds : ∀ u, (G u).det = (1 - 3 * cos (2*u)) / 8 := path_det
  obtain ⟨hp, hn⟩ := determinant_signs
  refine ⟨1/18, by norm_num, ?_⟩
  rw [show π * ((↑(1/18 : ℚ)) : ℝ) = π/18 by push_cast; ring]
  rintro ⟨q, hq⟩
  have hrat : ∃ r : ℚ, V (5*π/18) = r := by
    refine ⟨1/384 + (1/18 - q)/16, ?_⟩
    push_cast
    rw [hq]
    have hp₀ := pi_pos
    have aux (v j : ℝ) (e : v - 1/384 = (π/18*π - j)/(16*π^2)) :
        v = 1/384 + (1/18 - 1/π^2 * j)/16 := by
      field_simp at e ⊢
      linarith only [e]
    exact aux _ _ he
  have hpos := h₂ 5 18 7 (by decide) (by decide) (5*π/18) (by norm_num)
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by rw [ds]; exact hp) hrat
  change 0 < (G ((↑(7 : ℕ) : ℝ) * (5*π/18))).det at hpos
  rw [ds] at hpos
  norm_num only [Nat.cast_ofNat] at hpos
  exact (not_lt_of_ge hn.le) hpos

end OMA.R_mo_129710_R1
