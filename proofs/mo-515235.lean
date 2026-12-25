import OMAStatements.S_mo_515235
import Mathlib

namespace OMA_H_S

lemma two_or (x : ℕ) (h : 2 ≤ x) : (x : ℚ)⁻¹ = 2⁻¹ ∨ (x : ℚ)⁻¹ ≤ 3⁻¹ := by
  rcases (show x = 2 ∨ 3 ≤ x by omega) with rfl | h
  · simp
  · exact .inr (inv_anti₀ (by norm_num) (by exact_mod_cast h))

lemma three (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : 0 < 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹) :
    (1 : ℚ) / 42 ≤ 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ := by
  wlog hab : a ≤ b generalizing a b
  · linarith [this b a hb ha (by linarith) (by omega)]
  wlog hac : a ≤ c generalizing a b c
  · linarith [this a ha c b hc hb (by linarith) (by omega) (by omega)]
  wlog hbc : b ≤ c generalizing b c
  · linarith [this b hb c hc (by linarith) hac hab (by omega)]
  rcases (show b ≤ 4 ∧ c ≤ 6 ∨ 5 ≤ b ∨ 7 ≤ c by omega) with ⟨h1, h2⟩ | h1 | h1
  · interval_cases b <;> interval_cases a <;> interval_cases c <;> revert h <;> norm_num
  · have h2 : (b : ℚ)⁻¹ ≤ 5⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h1)
    have h3 : (c : ℚ)⁻¹ ≤ 5⁻¹ := inv_anti₀ (by norm_num) (by norm_cast; omega)
    rcases two_or a ha with h4 | h4 <;> linarith
  · have h2 : (c : ℚ)⁻¹ ≤ 7⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h1)
    have : (0 : ℚ) ≤ (c : ℚ)⁻¹ := by positivity
    rcases two_or a ha with h3 | h3 <;> rcases two_or b hb with h4 | h4 <;> linarith

lemma sum_half (r : ℕ) (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i) :
    (r : ℚ) / 2 ≤ ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) := by
  have : ∑ i : Fin r, ((1:ℚ)/2) ≤ ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) :=
    Finset.sum_le_sum fun i _ => by rcases two_or _ (hm i) with h | h <;> linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

lemma bound (h r : ℕ) (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hp : 0 < 2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹)) :
    (1 : ℚ) / 42 ≤ 2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) := by
  have := sum_half r m hm
  have : ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) ≤ r := by simp [Finset.sum_nonneg]
  rcases (show 5 ≤ 4 * h + r ∨ 2 * h + r ≤ 2 ∨ h = 0 ∧ (r = 3 ∨ r = 4) by omega) with
    h1 | h1 | ⟨rfl, rfl | rfl⟩
  · qify at h1
    linarith
  · qify at h1
    linarith
  · push_cast [Fin.sum_univ_three] at hp ⊢
    linarith [three (m 0) (m 1) (m 2) (hm _) (hm _) (hm _) (by linarith)]
  · push_cast [Fin.sum_univ_four] at hp ⊢
    rcases two_or _ (hm 0) with h0 | h0 <;> rcases two_or _ (hm 1) with h1 | h1 <;>
      rcases two_or _ (hm 2) with h2 | h2 <;> rcases two_or _ (hm 3) with h3 | h3 <;> linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_515235.main := by
  refine ⟨fun g N h r m hg hN hm heq => ?_, ⟨by simp [Fin.sum_univ_three]; norm_num, fun g hg => ?_⟩,
    fun g N h r m hg hN hm _ heq => ?_⟩
  · have := hg
    qify at this hN
    have hb := OMA_H_S.bound h r m hm (by nlinarith)
    exact ⟨hb, by qify [show 1 ≤ g by omega]; nlinarith⟩
  · push_cast [Nat.cast_sub (by omega : 1 ≤ g)]
    ring
  · qify at hg hN
    have := OMA_H_S.sum_half r m hm
    have := OMA_H_S.bound h r m hm (by nlinarith)
    qify
    nlinarith
