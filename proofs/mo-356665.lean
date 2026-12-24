import OMAStatements.S_mo_356665

-- Credit: @mjkang-estrella

namespace OMA.P_mo_356665
open OMA.S_mo_356665 Complex

theorem uniq (a b c : ℝ) (ha : 0 < a) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (h1 : (a : ℂ) * z ^ 2 + b * z + c = 0) (h2 : (a : ℂ) * w ^ 2 + b * w + c = 0) : z = w := by
  have h : (z - w) * (a * (z + w) + b) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · have := congrArg Complex.im h
    simp at this
    rcases this with h0 | h0 <;> linarith

theorem root (a b c : ℝ) (ha : 0 < a) (hd : b ^ 2 < 4 * a * c) :
    0 < (tau a b c).im ∧ (a : ℂ) * tau a b c ^ 2 + b * tau a b c + c = 0 := by
  have hD : 0 < 4 * a * c - b ^ 2 := by linarith
  have hs := Real.sq_sqrt hD.le
  have hsp := Real.sqrt_pos.2 hD
  unfold tau
  generalize Real.sqrt (4 * a * c - b ^ 2) = S at hs hsp ⊢
  refine ⟨by simp; positivity, ?_⟩
  apply Complex.ext
  · simp [pow_two]
    field_simp
    linear_combination (-1 : ℝ) * hs
  · simp [pow_two]
    field_simp
    ring

theorem moeb (a b c p q r s : ℝ) (ha : 0 < a) (hd : b ^ 2 < 4 * a * c) (hdet : p * s - q * r ≠ 0)
    (τ : ℂ) (hτ : (a : ℂ) * τ ^ 2 + b * τ + c = 0) (hpos : 0 < (p * s - q * r) * τ.im) :
    0 < a * p ^ 2 + b * p * r + c * r ^ 2 ∧
    (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) ^ 2 <
      4 * (a * p ^ 2 + b * p * r + c * r ^ 2) * (a * q ^ 2 + b * q * s + c * s ^ 2) ∧
    tau (a * p ^ 2 + b * p * r + c * r ^ 2) (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s)
      (a * q ^ 2 + b * q * s + c * s ^ 2) = (s * τ - q) / (p - r * τ) := by
  have hpr : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h
    push_neg at h
    apply hdet; rw [h.1, h.2]; ring
  have ha' : 0 < a * p ^ 2 + b * p * r + c * r ^ 2 := by
    have key : 4 * a * (a * p ^ 2 + b * p * r + c * r ^ 2) =
        (2 * a * p + b * r) ^ 2 + (4 * a * c - b ^ 2) * r ^ 2 := by ring
    rcases hpr with hp | hr
    · by_cases hr : r = 0
      · subst hr
        have : 0 < p ^ 2 := by positivity
        nlinarith
      · have : 0 < r ^ 2 := by positivity
        have : 0 < (4 * a * c - b ^ 2) * r ^ 2 := mul_pos (by linarith) this
        nlinarith [sq_nonneg (2 * a * p + b * r)]
    · have : 0 < r ^ 2 := by positivity
      have : 0 < (4 * a * c - b ^ 2) * r ^ 2 := mul_pos (by linarith) this
      nlinarith [sq_nonneg (2 * a * p + b * r)]
  have hd' : (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) ^ 2 <
      4 * (a * p ^ 2 + b * p * r + c * r ^ 2) * (a * q ^ 2 + b * q * s + c * s ^ 2) := by
    have key : 4 * (a * p ^ 2 + b * p * r + c * r ^ 2) * (a * q ^ 2 + b * q * s + c * s ^ 2) -
        (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) ^ 2 =
        (p * s - q * r) ^ 2 * (4 * a * c - b ^ 2) := by ring
    have : 0 < (p * s - q * r) ^ 2 := by positivity
    have : 0 < (p * s - q * r) ^ 2 * (4 * a * c - b ^ 2) := mul_pos this (by linarith)
    linarith
  refine ⟨ha', hd', ?_⟩
  have hτim : τ.im ≠ 0 := by
    intro h; rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hD0 : (p : ℂ) - r * τ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp at him hre
    rcases him with hr | hi
    · subst hr
      simp at hre
      apply hdet; rw [hre]; ring
    · exact hτim hi
  obtain ⟨h1, h2⟩ := root _ _ _ ha' hd'
  apply uniq _ _ _ ha' _ _ h1
  · have hn : 0 < Complex.normSq ((p : ℂ) - r * τ) := Complex.normSq_pos.2 hD0
    have : ((s * τ - q) / (p - r * τ)).im =
        (p * s - q * r) * τ.im / Complex.normSq ((p : ℂ) - r * τ) := by
      rw [Complex.div_im]
      simp
      field_simp
      ring
    rw [this]
    exact div_pos hpos hn
  · exact h2
  · set w := (s * τ - q) / (p - r * τ) with hwdef
    have hw : w * (p - r * τ) = s * τ - q := by
      rw [hwdef, div_mul_cancel₀ _ hD0]
    have key : (((a * p ^ 2 + b * p * r + c * r ^ 2 : ℝ) : ℂ) * w ^ 2 +
        ((2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s : ℝ) : ℂ) * w +
        ((a * q ^ 2 + b * q * s + c * s ^ 2 : ℝ) : ℂ)) * ((p : ℂ) - r * τ) ^ 2 = 0 := by
      push_cast
      linear_combination
        ((a * p ^ 2 + b * p * r + c * r ^ 2 : ℂ) * (w * (p - r * τ) + (s * τ - q)) +
          (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s : ℂ) * (p - r * τ)) * hw +
        ((p : ℂ) * s - q * r) ^ 2 * hτ
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hD0

end OMA.P_mo_356665

open OMA.P_mo_356665 OMA.S_mo_356665 in
theorem OMA.solution : type_of% @OMA.S_mo_356665.main := by
  refine ⟨fun a b c ha hd => root a b c ha hd, ?_, ?_, ?_⟩
  · intro z hz
    have hd : (-2 * z.re) ^ 2 < 4 * 1 * (z.re ^ 2 + z.im ^ 2) := by nlinarith [mul_pos hz hz]
    refine ⟨1, -2 * z.re, z.re ^ 2 + z.im ^ 2, one_pos, hd, ?_⟩
    obtain ⟨h1, h2⟩ := root _ _ _ one_pos hd
    refine uniq _ _ _ one_pos _ _ h1 hz h2 ?_
    apply Complex.ext <;> simp [pow_two] <;> ring
  · intro a b c a' b' c' ha hd ha' hd'
    obtain ⟨h1, e1⟩ := root a b c ha hd
    obtain ⟨h1', e1'⟩ := root a' b' c' ha' hd'
    constructor
    · intro h
      rw [← h] at e1'
      have lin : ((a' * b - a * b' : ℝ) : ℂ) * tau a b c + ((a' * c - a * c' : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination (a' : ℂ) * e1 - (a : ℂ) * e1'
      have him := congrArg Complex.im lin
      have hre := congrArg Complex.re lin
      simp at him hre
      have hb : a' * b - a * b' = 0 := by
        rcases him with h0 | h0
        · exact h0
        · exact absurd h0 h1.ne'
      rw [hb] at hre
      simp at hre
      refine ⟨a' / a, div_pos ha' ha, ?_, ?_, ?_⟩ <;> field_simp <;> linarith
    · rintro ⟨t, ht, rfl, rfl, rfl⟩
      refine uniq _ _ _ ha' _ _ h1 h1' ?_ e1'
      push_cast
      linear_combination (t : ℂ) * e1
  · intro a b c p q r s ha hd hdet
    dsimp only
    obtain ⟨h1, e1⟩ := root a b c ha hd
    have e2 : (a : ℂ) * (starRingEnd ℂ) (tau a b c) ^ 2 + b * (starRingEnd ℂ) (tau a b c) + c = 0 := by
      have := congrArg (starRingEnd ℂ) e1
      simpa using this
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · obtain ⟨A, B, C⟩ := moeb a b c p q r s ha hd hdet _ e2 (by simp; nlinarith)
      exact ⟨A, B, fun h => absurd h (lt_asymm hneg), fun _ => C⟩
    · obtain ⟨A, B, C⟩ := moeb a b c p q r s ha hd hdet _ e1 (mul_pos hpos h1)
      exact ⟨A, B, fun _ => C, fun h => absurd h (lt_asymm hpos)⟩
