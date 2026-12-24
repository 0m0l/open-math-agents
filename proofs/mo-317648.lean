import OMAStatements.S_mo_317648
import Mathlib

open OMA.S_mo_317648

theorem OMA.solution : type_of% @OMA.S_mo_317648.main := by
  refine ⟨?_, ?_⟩
  · intro n R _ G _ χ
    have hentry : ∀ g M i j, adMat χ g M i j = ((χ i g * (χ j g)⁻¹ : Rˣ) : R) * M i j := by
      intro g M i j
      simp only [adMat, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Units.val_mul]
          ring
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmul : ∀ g A B, adMat χ g (A * B) = adMat χ g A * adMat χ g B := by
      intro g A B
      have hinv : Matrix.diagonal (fun i : Fin n => (((χ i g)⁻¹ : Rˣ) : R)) *
          Matrix.diagonal (fun i : Fin n => (χ i g : R)) = (1 : Matrix (Fin n) (Fin n) R) := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i; exact Units.inv_mul (χ i g)
      let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal (fun i => (χ i g : R))
      let Dinv : Matrix (Fin n) (Fin n) R := Matrix.diagonal (fun i => (((χ i g)⁻¹ : Rˣ) : R))
      have hmid : Dinv * (D * (B * Dinv)) = B * Dinv := by
        rw [← Matrix.mul_assoc Dinv D, hinv, Matrix.one_mul]
      calc adMat χ g (A * B)
          = D * (A * (B * Dinv)) := by simp [adMat, D, Dinv, Matrix.mul_assoc]
        _ = D * (A * (Dinv * (D * (B * Dinv)))) := by rw [hmid]
        _ = adMat χ g A * adMat χ g B := by simp [adMat, D, Dinv, Matrix.mul_assoc]
    have hadd : ∀ g A B, adMat χ g (A + B) = adMat χ g A + adMat χ g B := by
      intro g A B; ext i j; simp [hentry, mul_add]
    have hsub : ∀ g A B, adMat χ g (A - B) = adMat χ g A - adMat χ g B := by
      intro g A B; ext i j; simp [hentry, mul_sub]
    refine ⟨hentry, ?_, ?_, hadd, ?_, ?_, hmul, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro M; ext i j; simp [hentry]
    · intro g h M; ext i j
      simp only [hentry, map_mul, mul_inv_rev, Units.val_mul]
      ring
    · intro g r M; ext i j; simp [hentry]; ring
    · intro g; ext i j
      rw [hentry, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro g A B; rw [hsub, hmul, hmul]
    · constructor
      · rw [Submodule.disjoint_def]
        intro M hD hO
        ext i j
        by_cases hij : i = j
        · subst hij; exact hO i
        · exact hD i j hij
      · rw [codisjoint_iff_le_sup]
        intro M _
        let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal (fun i => M i i)
        let O : Matrix (Fin n) (Fin n) R := M - D
        have hD : D ∈ diagSubmodule R n := fun i j hij => Matrix.diagonal_apply_ne _ hij
        have hO : O ∈ offDiagSubmodule R n := fun i => by simp [O, D]
        have hsum : D + O = M := by simp [O]
        rw [← hsum]
        exact Submodule.add_mem_sup hD hO
    · intro g M hM; ext i j
      rw [hentry]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hM i j hij]
    · intro g M hM i
      rw [hentry, hM i, mul_zero]
    · intro A B hA hB; ext i j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
      have hterm : ∀ i j, ∑ k : Fin n, A i k * B k j = if i = j then A i i * B i i else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, Finset.sum_eq_single i]
          · intro k _ hk; simp [hA i k hk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hij]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hik : i = k
          · subst hik; simp [hB i j hij]
          · simp [hA i k hik]
      have hterm' : ∀ i j, ∑ k : Fin n, B i k * A k j = if i = j then B i i * A i i else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, Finset.sum_eq_single i]
          · intro k _ hk; simp [hB i k hk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hij]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hik : i = k
          · subst hik; simp [hA i j hij]
          · simp [hB i k hik]
      rw [hterm i j, hterm' i j]
      split_ifs <;> ring
    · intro A B hA hB i
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      have h1 : ∑ k : Fin n, A i k * B k i = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hik : i = k
        · subst hik; simp [hB i]
        · simp [hA i k hik]
      have h2 : ∑ k : Fin n, B i k * A k i = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hik : i = k
        · subst hik; simp [hB i]
        · simp [hA k i (Ne.symm hik)]
      rw [h1, h2, sub_self]
  · intro k _ h2 G _ c hc χ hdet
    rw [Matrix.det_diagonal, Fin.prod_univ_two] at hdet
    have hsq : (χ 0 c : k) * (χ 0 c : k) = 1 := by
      have : χ 0 c * χ 0 c = 1 := by rw [← map_mul, hc, map_one]
      exact congrArg Units.val this
    have hne : χ 0 c ≠ χ 1 c := by
      intro heq
      rw [← heq, hsq] at hdet
      exact h2 (by linear_combination hdet)
    exact ⟨hne, fun h => hne (by rw [h])⟩
