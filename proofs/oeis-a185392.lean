import OMAStatements.S_oeis_a185392
import Mathlib
-- Credit: @pankajarm

namespace OMA.W185
open OMA.S_oeis_a185392

theorem sin_ne (N : ℕ) (hN : 0 < N) : Real.sin N ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    have : N = 0 := by exact_mod_cast hk.symm
    omega
  exact (irrational_pi.intCast_mul hk0).ne_nat N hk

theorem facts (n : ℕ) (hn : 0 < n) :
    0 < |Real.sin n| ∧ |Real.sin n| < 1 ∧ |Real.cos n| ≠ |Real.sin n| := by
  have s1 := sin_ne n hn
  have s2 := sin_ne (2 * n) (by omega)
  have s4 := sin_ne (4 * n) (by omega)
  have hs2 : Real.sin ((2 * n : ℕ) : ℝ) = 2 * Real.sin n * Real.cos n := by
    push_cast; exact Real.sin_two_mul _
  have hs4 : Real.sin ((4 * n : ℕ) : ℝ) = 2 * Real.sin (2 * n) * Real.cos (2 * n) := by
    rw [← Real.sin_two_mul]; push_cast; ring_nf
  have hc2 : Real.cos (2 * (n : ℝ)) = Real.cos n ^ 2 - Real.sin n ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  have pyth := Real.sin_sq_add_cos_sq (n : ℝ)
  refine ⟨abs_pos.2 s1, ?_, ?_⟩
  · have hc : Real.cos n ≠ 0 := by
      intro h; apply s2; rw [hs2, h]; ring
    have : Real.sin n ^ 2 < 1 := by
      have := pow_pos (abs_pos.2 hc) 2
      rw [sq_abs] at this
      linarith
    have h1 : |Real.sin n| ^ 2 < 1 := by rwa [sq_abs]
    nlinarith [abs_nonneg (Real.sin n)]
  · intro h
    apply s4
    have : Real.cos n ^ 2 = Real.sin n ^ 2 := by
      rw [← sq_abs, h, sq_abs]
    rw [hs4, hc2, this]; ring

theorem main' (n : ℕ) (hn : 0 < n) :
    (∀ j : ℕ, 0 < j → (f j < g n ↔ j < n ∨ (j = n ∧ |Real.cos n| < |Real.sin n|))) ∧
    (∀ k : ℕ, 0 < k → (g k < g n ↔ k < n)) ∧
    (∀ j : ℕ, 0 < j → f j ≠ g n) ∧
    (1 + ((Finset.Icc 1 n).filter (fun j => f j < g n)).card +
      ((Finset.Icc 1 n).filter (fun k => g k < g n)).card =
      2 * n - 1 + if |Real.cos n| < |Real.sin n| then 1 else 0) := by
  obtain ⟨sp, s1, csne⟩ := facts n hn
  have cb : ∀ x : ℝ, |Real.cos x| ≤ 1 := fun x => Real.abs_cos_le_one x
  have sb : ∀ x : ℝ, |Real.sin x| ≤ 1 := fun x => Real.abs_sin_le_one x
  have lt1 : ∀ j : ℕ, j < n → (j : ℝ) + 1 ≤ n := by
    intro j hj; exact_mod_cast hj
  have gt1 : ∀ j : ℕ, n < j → (n : ℝ) + 1 ≤ j := by
    intro j hj; exact_mod_cast hj
  have A : ∀ j : ℕ, (f j < g n ↔ j < n ∨ (j = n ∧ |Real.cos n| < |Real.sin n|)) := by
    intro j
    unfold f g
    rcases lt_trichotomy j n with h | rfl | h
    · have := lt1 j h
      have := cb j
      constructor
      · intro; exact Or.inl h
      · intro; linarith
    · simp
    · have := gt1 j h
      have := abs_nonneg (Real.cos j)
      constructor
      · intro; linarith
      · rintro (h' | ⟨h', -⟩) <;> omega
  have B : ∀ k : ℕ, (g k < g n ↔ k < n) := by
    intro k
    unfold g
    rcases lt_trichotomy k n with h | rfl | h
    · have := lt1 k h
      have := sb k
      constructor
      · intro; exact h
      · intro; linarith
    · simp
    · have := gt1 k h
      have := abs_nonneg (Real.sin k)
      constructor
      · intro; linarith
      · intro; omega
  refine ⟨fun j _ => A j, fun k _ => B k, ?_, ?_⟩
  · intro j _ he
    unfold f g at he
    rcases lt_trichotomy j n with h | rfl | h
    · have := lt1 j h
      have := cb j
      linarith
    · exact csne (by linarith)
    · have := gt1 j h
      have := abs_nonneg (Real.cos j)
      linarith
  · simp_rw [A, B]
    have e2 : (Finset.Icc 1 n).filter (fun k => k < n) = Finset.Ico 1 n := by
      ext x; simp; omega
    rw [e2, Nat.card_Ico]
    split_ifs with hc
    · have e1 : (Finset.Icc 1 n).filter (fun j => j < n ∨ (j = n ∧ True)) = Finset.Icc 1 n := by
        ext x; simp; omega
      simp only [hc] at *
      rw [e1, Nat.card_Icc]; omega
    · have e1 : (Finset.Icc 1 n).filter (fun j => j < n ∨ (j = n ∧ False)) = Finset.Ico 1 n := by
        ext x; simp; omega
      simp only [hc] at *
      rw [e1, Nat.card_Ico]; omega

end OMA.W185

theorem OMA.solution : type_of% @OMA.S_oeis_a185392.main :=
  fun n hn => OMA.W185.main' n hn
