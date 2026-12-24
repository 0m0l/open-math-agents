import OMAStatements.S_mo_515235
import Mathlib

namespace OMA_H_S

lemma inv_le (n k : ℕ) (hk : 0 < k) (h : k ≤ n) : ((n : ℚ))⁻¹ ≤ ((k : ℚ))⁻¹ :=
  inv_anti₀ (by exact_mod_cast hk) (by exact_mod_cast h)

lemma sorted (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : 0 < 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹) :
    (1 : ℚ) / 42 ≤ 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ := by
  rcases (show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with rfl | rfl | h4
  · rcases (show b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b by omega) with rfl | rfl | rfl | h5
    · have : (0:ℚ) ≤ (c : ℚ)⁻¹ := by positivity
      norm_num at h ⊢
      linarith
    · have h7 : 7 ≤ c := by
        by_contra hc
        have := inv_le 6 c (by omega) (by omega)
        norm_num at h this
        linarith
      have := inv_le c 7 (by omega) h7
      norm_num at this ⊢
      linarith
    · have h5 : 5 ≤ c := by
        by_contra hc
        have := inv_le 4 c (by omega) (by omega)
        norm_num at h this
        linarith
      have := inv_le c 5 (by omega) h5
      norm_num at this ⊢
      linarith
    · have h1 := inv_le b 5 (by omega) h5
      have h2 := inv_le c 5 (by omega) (by omega)
      norm_num at h1 h2 ⊢
      linarith
  · rcases (show b = 3 ∨ 4 ≤ b by omega) with rfl | h4
    · have h4' : 4 ≤ c := by
        by_contra hc
        have := inv_le 3 c (by omega) (by omega)
        norm_num at h this
        linarith
      have := inv_le c 4 (by omega) h4'
      norm_num at this ⊢
      linarith
    · have h1 := inv_le b 4 (by omega) h4
      have h2 := inv_le c 4 (by omega) (by omega)
      norm_num at h1 h2 ⊢
      linarith
  · have h1 := inv_le a 4 (by omega) h4
    have h2 := inv_le b 4 (by omega) (by omega)
    have h3 := inv_le c 4 (by omega) (by omega)
    norm_num at h1 h2 h3 ⊢
    linarith

lemma three (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : 0 < 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹) :
    (1 : ℚ) / 42 ≤ 1 - (a : ℚ)⁻¹ - (b : ℚ)⁻¹ - (c : ℚ)⁻¹ := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  all_goals first
    | (have := sorted a b c (by omega) (by omega) (by omega) (by linarith); linarith)
    | (have := sorted a c b (by omega) (by omega) (by omega) (by linarith); linarith)
    | (have := sorted b a c (by omega) (by omega) (by omega) (by linarith); linarith)
    | (have := sorted b c a (by omega) (by omega) (by omega) (by linarith); linarith)
    | (have := sorted c a b (by omega) (by omega) (by omega) (by linarith); linarith)
    | (have := sorted c b a (by omega) (by omega) (by omega) (by linarith); linarith)

lemma sum_half (r : ℕ) (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i) :
    (r : ℚ) / 2 ≤ ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) := by
  have : ∑ i : Fin r, ((1:ℚ)/2) ≤ ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) := by
    apply Finset.sum_le_sum
    intro i _
    have := inv_le (m i) 2 (by omega) (hm i)
    norm_num at this ⊢
    linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

lemma bound (h r : ℕ) (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i)
    (hp : 0 < 2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹)) :
    (1 : ℚ) / 42 ≤ 2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) := by
  have hs := sum_half r m hm
  have hlt : ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) ≤ r := by
    have : ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) ≤ ∑ i : Fin r, (1:ℚ) := by
      apply Finset.sum_le_sum
      intro i _
      have : (0:ℚ) ≤ ((m i : ℚ))⁻¹ := by positivity
      linarith
    simpa using this
  rcases (show 2 ≤ h ∨ h = 1 ∨ h = 0 by omega) with h2 | rfl | rfl
  · have : (2:ℚ) ≤ h := by exact_mod_cast h2
    have : (0:ℚ) ≤ r := by positivity
    linarith
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp at hp
    · have : (1:ℚ) ≤ r := by exact_mod_cast hr
      push_cast
      linarith
  · rcases (show r ≤ 2 ∨ r = 3 ∨ r = 4 ∨ 5 ≤ r by omega) with h2 | rfl | rfl | h5
    · have : (r:ℚ) ≤ 2 := by exact_mod_cast h2
      push_cast at hp
      linarith
    · simp only [Fin.sum_univ_three] at hp ⊢
      have := three (m 0) (m 1) (m 2) (hm _) (hm _) (hm _) (by push_cast at hp; linarith)
      push_cast
      linarith
    · have hex : ∃ i, 3 ≤ m i := by
        by_contra hc
        push Not at hc
        have h2 : ∀ i, m i = 2 := fun i => by
          have := hc i
          have := hm i
          omega
        simp [h2] at hp
        norm_num at hp
      obtain ⟨j, hj⟩ := hex
      have key : ∀ i, 2 ≤ m i → (1:ℚ)/2 ≤ 1 - ((m i : ℚ))⁻¹ := by
        intro i hi
        have := inv_le (m i) 2 (by omega) hi
        norm_num at this ⊢
        linarith
      have kj : (2:ℚ)/3 ≤ 1 - ((m j : ℚ))⁻¹ := by
        have := inv_le (m j) 3 (by omega) hj
        norm_num at this ⊢
        linarith
      have a0 := key 0 (hm 0)
      have a1 := key 1 (hm 1)
      have a2 := key 2 (hm 2)
      have a3 := key 3 (hm 3)
      simp only [Fin.sum_univ_four]
      push_cast
      fin_cases j <;> simp at kj <;> linarith
    · have : (5:ℚ) ≤ r := by exact_mod_cast h5
      push_cast
      linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_515235.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro g N h r m hg hN hm heq
    have hg' : (2:ℚ) ≤ g := by exact_mod_cast hg
    have hN' : (0:ℚ) < N := by exact_mod_cast hN
    have hp : 0 < 2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos hN'.le hc
      linarith
    have hb := OMA_H_S.bound h r m hm hp
    refine ⟨hb, ?_⟩
    have := mul_le_mul_of_nonneg_left hb hN'.le
    have h1 : (N:ℚ) + 84 ≤ 84 * g := by linarith
    have h2 : N + 84 ≤ 84 * g := by exact_mod_cast h1
    omega
  · simp [Fin.sum_univ_three]
    norm_num
  · intro g hg
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  · intro g N h r m hg hN hm _ heq
    have hN' : (2:ℚ) ≤ N := by exact_mod_cast hN
    have hs := OMA_H_S.sum_half r m hm
    by_cases hc : 0 ≤ 2 * (h:ℚ) - 2 + (r:ℚ)/2
    · have h1 : 2 * (2 * (h:ℚ) - 2 + (r:ℚ)/2) ≤ 2 * (g:ℚ) - 2 := by
        rw [heq]
        exact mul_le_mul hN' (by linarith) hc (by linarith)
      have h2 : 4 * (h:ℚ) + r ≤ 2 * g + 2 := by linarith
      have h3 : 4 * h + r ≤ 2 * g + 2 := by exact_mod_cast h2
      omega
    · push Not at hc
      have h1 : 4 * (h:ℚ) + r < 4 := by linarith
      have h2 : 4 * h + r < 4 := by exact_mod_cast h1
      omega
