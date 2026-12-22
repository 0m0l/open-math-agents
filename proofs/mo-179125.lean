import OMAStatements.S_mo_179125

-- With p(t) = (t+3)(t-1)(t-2), the characteristic polynomial is
-- (t-a)(t-c)(t-b) - x^2 (t-b) - y^2 (t-a). Comparing it with p gives a + c + b = 0,
-- x^2 (b-a) = p(a) and y^2 (a-b) = p(b), and these determine the polynomial when a ≠ b.
-- The sign pattern of p then gives the two rectangles; a = b forces a = b = 1.

namespace OMA.P_mo_179125

open Polynomial

theorem cp (a c b x y t : ℝ) :
    (!![a, x, 0; x, c, y; 0, y, b] : Matrix (Fin 3) (Fin 3) ℝ).charpoly.eval t =
      (t - a) * (t - c) * (t - b) - x ^ 2 * (t - b) - y ^ 2 * (t - a) := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp [Matrix.scalar_apply]
  ring

theorem iff_eval (a c b x y : ℝ) :
    (!![a, x, 0; x, c, y; 0, y, b] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
        (X + 3) * (X - 1) * (X - 2) ↔
      ∀ t : ℝ, (t - a) * (t - c) * (t - b) - x ^ 2 * (t - b) - y ^ 2 * (t - a) =
        (t + 3) * (t - 1) * (t - 2) := by
  constructor
  · intro h t
    have := congrArg (eval t) h
    rw [cp] at this
    simpa using this
  · intro h
    apply Polynomial.funext
    intro t
    rw [cp, h]
    simp

theorem pnonneg (t : ℝ) (h : 0 ≤ (t + 3) * (t - 1) * (t - 2)) :
    (-3 ≤ t ∧ t ≤ 1) ∨ 2 ≤ t := by
  by_contra hc
  push Not at hc
  rcases lt_or_ge t (-3) with h1 | h1
  · have : 0 < (t - 1) * (t - 2) := by nlinarith
    nlinarith
  · have h2 := hc.1 h1
    have h3 := hc.2
    have : (t - 1) * (t - 2) < 0 := by nlinarith
    nlinarith

theorem pnonpos (t : ℝ) (h : (t + 3) * (t - 1) * (t - 2) ≤ 0) :
    t ≤ -3 ∨ (1 ≤ t ∧ t ≤ 2) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rcases lt_or_ge t 1 with h3 | h3
  · have : 0 < (t - 1) * (t - 2) := by nlinarith
    nlinarith
  · have h4 := h2 h3
    have : 0 < (t - 1) * (t - 2) := by nlinarith
    nlinarith

theorem forward (a c b x y : ℝ)
    (h : ∀ t : ℝ, (t - a) * (t - c) * (t - b) - x ^ 2 * (t - b) - y ^ 2 * (t - a) =
        (t + 3) * (t - 1) * (t - 2)) :
    a + c + b = 0 ∧
      ((-3 ≤ a ∧ a ≤ 1 ∧ 1 ≤ b ∧ b ≤ 2) ∨ (1 ≤ a ∧ a ≤ 2 ∧ -3 ≤ b ∧ b ≤ 1)) := by
  have e0 := h 0
  have e1 := h 1
  have em := h (-1)
  have ea := h a
  have eb := h b
  have tr : a + c + b = 0 := by linear_combination (-1 / 2 : ℝ) * (e1 + em - 2 * e0)
  refine ⟨tr, ?_⟩
  have hc : c = -a - b := by linarith
  subst hc
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  rcases lt_trichotomy a b with hab | hab | hab
  · have pa : 0 ≤ (a + 3) * (a - 1) * (a - 2) := by nlinarith
    have pb : (b + 3) * (b - 1) * (b - 2) ≤ 0 := by nlinarith
    rcases pnonneg a pa with h1 | h1 <;> rcases pnonpos b pb with h2 | h2
    · linarith
    · exact Or.inl ⟨h1.1, h1.2, h2.1, h2.2⟩
    · linarith
    · linarith
  · subst hab
    have pa : (a + 3) * (a - 1) * (a - 2) = 0 := by linear_combination -ea
    rcases mul_eq_zero.1 pa with pa | pa
    · rcases mul_eq_zero.1 pa with pa | pa
      · have : a = -3 := by linarith
        subst this
        nlinarith
      · have : a = 1 := by linarith
        subst this
        norm_num
    · have : a = 2 := by linarith
      subst this
      nlinarith
  · have pa : (a + 3) * (a - 1) * (a - 2) ≤ 0 := by nlinarith
    have pb : 0 ≤ (b + 3) * (b - 1) * (b - 2) := by nlinarith
    rcases pnonpos a pa with h1 | h1 <;> rcases pnonneg b pb with h2 | h2
    · linarith
    · linarith
    · exact Or.inr ⟨h1.1, h1.2, h2.1, h2.2⟩
    · linarith

theorem identity (a b x y : ℝ) (hab : a ≠ b)
    (hx2 : x ^ 2 * (b - a) = (a + 3) * (a - 1) * (a - 2))
    (hy2 : y ^ 2 * (a - b) = (b + 3) * (b - 1) * (b - 2)) (t : ℝ) :
    (t - a) * (t - (-a - b)) * (t - b) - x ^ 2 * (t - b) - y ^ 2 * (t - a) =
      (t + 3) * (t - 1) * (t - 2) := by
  have key : (a - b) * ((t - a) * (t - (-a - b)) * (t - b) - x ^ 2 * (t - b) - y ^ 2 * (t - a)
      - (t + 3) * (t - 1) * (t - 2)) = 0 := by
    linear_combination (t - b) * hx2 - (t - a) * hy2
  rcases mul_eq_zero.1 key with h | h
  · exact absurd (sub_eq_zero.1 h) hab
  · linarith

theorem backward (a c b : ℝ) (tr : a + c + b = 0)
    (hr : (-3 ≤ a ∧ a ≤ 1 ∧ 1 ≤ b ∧ b ≤ 2) ∨ (1 ≤ a ∧ a ≤ 2 ∧ -3 ≤ b ∧ b ≤ 1)) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      ∀ t : ℝ, (t - a) * (t - c) * (t - b) - x ^ 2 * (t - b) - y ^ 2 * (t - a) =
        (t + 3) * (t - 1) * (t - 2) := by
  have hc : c = -a - b := by linarith
  subst hc
  rcases eq_or_ne a b with hab | hab
  · subst hab
    have : a = 1 := by rcases hr with h | h <;> linarith
    subst this
    refine ⟨2, 0, by norm_num, le_refl _, fun t => by ring⟩
  · have hpa : 0 ≤ ((a + 3) * (a - 1) * (a - 2)) / (b - a) ∧
        0 ≤ ((b + 3) * (b - 1) * (b - 2)) / (a - b) := by
      rcases hr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · have hlt : a < b := lt_of_le_of_ne (by linarith) hab
        refine ⟨div_nonneg ?_ (by linarith), div_nonneg_of_nonpos ?_ (by linarith)⟩
        · have : 0 ≤ (a - 1) * (a - 2) := by nlinarith
          nlinarith
        · have : (b - 1) * (b - 2) ≤ 0 := by nlinarith
          nlinarith
      · have hlt : b < a := lt_of_le_of_ne (by linarith) (Ne.symm hab)
        refine ⟨div_nonneg_of_nonpos ?_ (by linarith), div_nonneg ?_ (by linarith)⟩
        · have : (a - 1) * (a - 2) ≤ 0 := by nlinarith
          nlinarith
        · have : 0 ≤ (b - 1) * (b - 2) := by nlinarith
          nlinarith
    have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
    refine ⟨Real.sqrt (((a + 3) * (a - 1) * (a - 2)) / (b - a)),
      Real.sqrt (((b + 3) * (b - 1) * (b - 2)) / (a - b)), Real.sqrt_nonneg _,
      Real.sqrt_nonneg _, identity a b _ _ hab ?_ ?_⟩
    · rw [Real.sq_sqrt hpa.1, div_mul_cancel₀ _ hba]
    · rw [Real.sq_sqrt hpa.2, div_mul_cancel₀ _ hab']

end OMA.P_mo_179125

open OMA.P_mo_179125 in
theorem OMA.solution : type_of% @OMA.S_mo_179125.main := by
  intro a c b
  constructor
  · rintro ⟨x, y, -, -, h⟩
    exact forward a c b x y ((iff_eval a c b x y).1 h)
  · rintro ⟨tr, hr⟩
    obtain ⟨x, y, hx, hy, h⟩ := backward a c b tr hr
    exact ⟨x, y, hx, hy, (iff_eval a c b x y).2 h⟩
