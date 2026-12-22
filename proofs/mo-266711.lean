import OMAStatements.S_mo_266711
import Mathlib

theorem OMA.W229.aux266711 : ∀ (α β a c : ℂ),
    α + β = a → α * β = c → (c = 0 ∨ Complex.normSq c = 1) →
    (β = star α ↔
      (c = 0 ∧ a = 0) ∨ (c = 1 ∧ a.im = 0 ∧ a.re ^ 2 ≤ 4)) := by
  intro α β a c ha hc hcase
  subst ha hc
  obtain ⟨p, q⟩ := α
  obtain ⟨r, s⟩ := β
  have e1 : (star (⟨p, q⟩ : ℂ)) = ⟨p, -q⟩ := rfl
  rw [e1]
  simp only [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.normSq_apply] at hcase ⊢
  constructor
  · rintro ⟨hr, hs⟩
    subst r s
    rcases hcase with ⟨h1, h2⟩ | h
    · left
      have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      subst hp hq
      norm_num
    · right
      have hn : p * p - q * -q = 1 := by
        have h0 : p * (-q) + q * p = 0 := by ring
        rw [h0] at h
        have hpos : 0 ≤ p * p - q * -q := by nlinarith [sq_nonneg p, sq_nonneg q]
        nlinarith
      refine ⟨⟨hn, by ring⟩, by ring, by nlinarith [sq_nonneg q]⟩
  · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · have hr : r = -p := by linarith
      have hs : s = -q := by linarith
      subst r s
      have e2 : p ^ 2 = q ^ 2 := by nlinarith
      have e3 : p * q = 0 := by nlinarith
      have e4 : p ^ 2 * p ^ 2 = 0 := by
        calc p ^ 2 * p ^ 2 = (p * q) ^ 2 := by rw [mul_pow, e2]
          _ = 0 := by rw [e3]; ring
      have hp : p = 0 := by
        have : p ^ 2 = 0 := by simpa using e4
        simpa using this
      subst hp
      have hq : q = 0 := by nlinarith
      subst hq
      norm_num
    · have hs : s = -q := by linarith
      subst hs
      refine ⟨?_, rfl⟩
      by_cases hq : q = 0
      · subst hq
        nlinarith [sq_nonneg (p - r)]
      · have : q * (p - r) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hq
        · linarith

theorem OMA.solution : type_of% @OMA.S_mo_266711.main := OMA.W229.aux266711
