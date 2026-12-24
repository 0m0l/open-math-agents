import OMAStatements.S_mo_139913
import Mathlib

open Real OMA.S_mo_139913

theorem OMA.solution : type_of% @OMA.S_mo_139913.main := by
  intro R a b t x y u v hR h k r s
  have hr : r = Real.sqrt ((R * sin t - a) ^ 2 + (R * cos t - b) ^ 2) := rfl
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (a - h) ^ 2 + (b - k) ^ 2 := by
    rw [hr, Real.sq_sqrt (by positivity)]; simp only [h, k]; ring
  have hsc : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
  refine ⟨⟨rfl, hr0, hr2.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold F
    have h1 : HasDerivAt (fun z => R * sin z) (R * cos t) t := (hasDerivAt_sin t).const_mul R
    have h2 : HasDerivAt (fun z => R * cos z) (R * -sin t) t := (hasDerivAt_cos t).const_mul R
    have := ((((hasDerivAt_const t x).sub h1).pow 2).add (((hasDerivAt_const t y).sub h2).pow 2)).sub
      ((((hasDerivAt_const t a).sub h1).pow 2).add (((hasDerivAt_const t b).sub h2).pow 2))
    refine this.congr_deriv ?_
    norm_num
    ring
  · simp only [F, h, k, s]
    constructor
    · rintro ⟨h1, h2⟩
      have hl : (y - b) * sin t = (x - a) * cos t := by
        have : 2 * R * ((y - b) * sin t - (x - a) * cos t) = 0 := h2
        have := (mul_eq_zero.mp this).resolve_left (by positivity)
        linarith
      -- write (x - a, y - b) = λ (sin t, cos t)
      obtain ⟨lam, hlam⟩ : ∃ lam, lam = (x - a) * sin t + (y - b) * cos t := ⟨_, rfl⟩
      have hx : x - a = lam * sin t := by
        have : x - a = (x - a) * (sin t ^ 2 + cos t ^ 2) := by rw [hsc, mul_one]
        rw [this, hlam]; linear_combination (-cos t) * hl
      have hy : y - b = lam * cos t := by
        have : y - b = (y - b) * (sin t ^ 2 + cos t ^ 2) := by rw [hsc, mul_one]
        rw [this, hlam]; linear_combination (sin t) * hl
      have hq : lam * (lam - 2 * (R - a * sin t - b * cos t)) = 0 := by
        have e : x = a + lam * sin t := by linarith
        have e' : y = b + lam * cos t := by linarith
        rw [e, e'] at h1
        linear_combination h1 + (2 * lam * R - lam ^ 2) * hsc
      rcases mul_eq_zero.mp hq with h0 | h0
      · left; constructor
        · rw [h0] at hx; linarith
        · rw [h0] at hy; linarith
      · right
        have : lam = 2 * (R - a * sin t - b * cos t) := by linarith
        constructor
        · rw [← this]; linarith
        · rw [← this]; linarith
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · constructor <;> ring
      · constructor
        · linear_combination (4 * (R - a * sin t - b * cos t) ^ 2 - 4 * R * (R - a * sin t - b * cos t)) * hsc
        · ring
  · intro ha hb
    simp only [s, ha, hb]; ring
  · intro hF hrpos
    have hF' : (x - h) ^ 2 + (y - k) ^ 2 = r ^ 2 := by
      have : F a b h k x y = 0 := hF
      unfold F at this; linarith
    constructor
    · intro htan
      refine ⟨(x - h) / r, (y - k) / r, ?_, ?_, ?_, ?_⟩
      · field_simp; linarith
      · field_simp; ring
      · field_simp; ring
      · field_simp; linarith
    · rintro ⟨i, j, hij, hx, hy, hiu⟩
      rw [hx, hy]
      linear_combination r * hiu
  · intro D A B hD
    constructor
    · rintro ⟨H, K, hHK, hF, htan⟩
      unfold F at hF
      have e1 : (x - a) * H + (y - b) * K = A := by simp only [A]; linarith
      have e2 : u * H + v * K = B := by simp only [B]; linarith
      have eH : H * D = A * v - (y - b) * B := by
        simp only [D]; linear_combination v * e1 - (y - b) * e2
      have eK : K * D = (x - a) * B - A * u := by
        simp only [D]; linear_combination (x - a) * e2 - u * e1
      rw [← eH, ← eK]
      linear_combination D ^ 2 * hHK
    · intro hsum
      refine ⟨(A * v - (y - b) * B) / D, ((x - a) * B - A * u) / D, ?_, ?_, ?_⟩
      · field_simp; linarith
      · unfold F
        field_simp
        simp only [D, A, B]
        ring
      · field_simp
        simp only [D, B]
        ring
