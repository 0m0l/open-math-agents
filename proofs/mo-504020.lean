import OMAStatements.S_mo_504020
import Mathlib

namespace OMA.W224

open ComplexOrder

theorem rhs_iff (a b c : ℂ) : (c = star b ∧ ((2 * ‖b‖ : ℝ) : ℂ) ≤ a) ↔
    (c.re = b.re ∧ c.im = -b.im ∧ 2 * ‖b‖ ≤ a.re ∧ a.im = 0) := by
  rw [Complex.le_def, Complex.ext_iff]
  simp
  tauto

theorem nsq (b : ℂ) : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem cs (n b1 b2 w1 w2 A B : ℝ) (hn : n ^ 2 = b1 ^ 2 + b2 ^ 2) (hn0 : 0 ≤ n)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : w1 ^ 2 + w2 ^ 2 = A * B) :
    -(n * (A + B) / 2) ≤ b1 * w1 - b2 * w2 := by
  have h1 : (b1 * w1 - b2 * w2) ^ 2 ≤ (n * (A + B) / 2) ^ 2 := by
    have : (b1 * w1 - b2 * w2) ^ 2 ≤ n ^ 2 * (A * B) := by
      rw [hn, ← hw]; nlinarith [sq_nonneg (b1 * w2 + b2 * w1)]
    nlinarith [sq_nonneg (A - B), sq_nonneg n]
  exact (abs_le_of_sq_le_sq' h1 (by positivity)).1

theorem partA (a b c : ℂ) : (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ a + b * z + c * star z) ↔
    (c.re = b.re ∧ c.im = -b.im ∧ 2 * ‖b‖ ≤ a.re ∧ a.im = 0) := by
  have key : ∀ z : ℂ, (0 ≤ a + b * z + c * star z) ↔
      (0 ≤ a.re + (b.re + c.re) * z.re + (c.im - b.im) * z.im ∧
        a.im + (b.im + c.im) * z.re + (b.re - c.re) * z.im = 0) := by
    intro z
    rw [Complex.nonneg_iff]
    simp
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  constructor
  · intro h
    have h1 := (key 1).1 (h 1 (by simp))
    have h2 := (key (-1)).1 (h (-1) (by simp))
    have h3 := (key Complex.I).1 (h Complex.I (by simp))
    simp at h1 h2 h3
    have ha : a.im = 0 := by linarith
    have hc2 : c.im = -b.im := by linarith
    have hc1 : c.re = b.re := by linarith
    refine ⟨hc1, hc2, ?_, ha⟩
    by_cases hb : b = 0
    · subst hb; simp at hc1 ⊢; linarith
    · have hn : 0 < ‖b‖ := norm_pos_iff.2 hb
      have hz : ‖(-(star b) / (‖b‖ : ℂ))‖ = 1 := by
        simp [hn.ne']
      have h4 := (key _).1 (h _ hz)
      have e1 : (-(star b) / (‖b‖ : ℂ)).re = -b.re / ‖b‖ := by
        simp [Complex.div_re, Complex.normSq_apply]; field_simp
      have e2 : (-(star b) / (‖b‖ : ℂ)).im = b.im / ‖b‖ := by
        simp [Complex.div_im, Complex.normSq_apply]; field_simp
      rw [e1, e2, hc1, hc2] at h4
      have h5 := h4.1
      have : a.re + (b.re + b.re) * (-b.re / ‖b‖) + (-b.im - b.im) * (b.im / ‖b‖)
          = a.re - 2 * ‖b‖ := by
        field_simp
        nlinarith [nsq b]
      linarith
  · rintro ⟨hc1, hc2, ha1, ha2⟩ z hz
    rw [key]
    rw [hc1, hc2, ha2]
    refine ⟨?_, by ring⟩
    have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← nsq, hz]; norm_num
    have := cs ‖b‖ b.re b.im z.re z.im 1 1 (nsq b) (norm_nonneg b) (by norm_num) (by norm_num)
      (by rw [hz2]; norm_num)
    nlinarith

theorem valre (a b c X Y : ℂ) (hc1 : c.re = b.re) (hc2 : c.im = -b.im) (ha : a.im = 0) :
    (star X * (a * X + 2 * b * Y) + star Y * (2 * c * X + a * Y)).re =
      a.re * ((X.re ^ 2 + X.im ^ 2) + (Y.re ^ 2 + Y.im ^ 2)) +
        4 * (b.re * (X.re * Y.re + X.im * Y.im) - b.im * (X.re * Y.im - X.im * Y.re)) := by
  simp [hc1, hc2, ha]; ring

theorem valim (a b c X Y : ℂ) (hc1 : c.re = b.re) (hc2 : c.im = -b.im) (ha : a.im = 0) :
    (star X * (a * X + 2 * b * Y) + star Y * (2 * c * X + a * Y)).im = 0 := by
  simp [hc1, hc2, ha]; ring

theorem val (a b c : ℂ) (x : Fin 2 → ℂ) :
    dotProduct (star x) (Matrix.mulVec (!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ) x) =
      star (x 0) * (a * x 0 + 2 * b * x 1) + star (x 1) * (2 * c * x 0 + a * x 1) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

theorem partB (a b c : ℂ) : (!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef ↔
    (c.re = b.re ∧ c.im = -b.im ∧ 2 * ‖b‖ ≤ a.re ∧ a.im = 0) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian ↔
      (c.re = b.re ∧ c.im = -b.im ∧ a.im = 0) := by
    rw [Matrix.IsHermitian.ext_iff]
    simp [Fin.forall_fin_two, Complex.ext_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, _⟩
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  rw [hH]
  constructor
  · rintro ⟨⟨hc1, hc2, ha⟩, hq⟩
    refine ⟨hc1, hc2, ?_, ha⟩
    have h1 := hq ![(‖b‖ : ℂ), -star b]
    rw [val, Complex.nonneg_iff, valre a b c _ _ hc1 hc2 ha] at h1
    have h1' := h1.1
    simp at h1'
    have h2 := hq ![1, 0]
    rw [val, Complex.nonneg_iff, valre a b c _ _ hc1 hc2 ha] at h2
    have h2' := h2.1
    simp at h2'
    have hn := nsq b
    have hn0 := norm_nonneg b
    rcases hn0.eq_or_lt with h0 | hpos
    · rw [← h0]; linarith
    · have : 0 ≤ ‖b‖ ^ 2 * (a.re - 2 * ‖b‖) := by nlinarith
      have := nonneg_of_mul_nonneg_right this (by positivity)
      linarith
  · rintro ⟨hc1, hc2, ha1, ha⟩
    refine ⟨⟨hc1, hc2, ha⟩, fun x => ?_⟩
    rw [val, Complex.nonneg_iff, valre a b c _ _ hc1 hc2 ha, valim a b c _ _ hc1 hc2 ha]
    refine ⟨?_, rfl⟩
    have hA : 0 ≤ (x 0).re ^ 2 + (x 0).im ^ 2 := by positivity
    have hB : 0 ≤ (x 1).re ^ 2 + (x 1).im ^ 2 := by positivity
    have := cs ‖b‖ b.re b.im ((x 0).re * (x 1).re + (x 0).im * (x 1).im)
      ((x 0).re * (x 1).im - (x 0).im * (x 1).re) _ _ (nsq b) (norm_nonneg b) hA hB (by ring)
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) (add_nonneg hA hB)]

end OMA.W224

theorem OMA.solution : type_of% @OMA.S_mo_504020.main := by
  intro a b c
  rw [OMA.W224.rhs_iff]
  exact ⟨OMA.W224.partA a b c, OMA.W224.partB a b c⟩
