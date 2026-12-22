import OMAStatements.S_mo_320658
import Mathlib

private lemma isType_zero {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) :
    OMA.S_mo_320658.IsType blk (0 : Matrix (Fin n) (Fin n) K) :=
  ⟨fun _ _ h => False.elim (h rfl), fun _ _ _ => rfl⟩

private lemma isType_algebraMap {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (c : K) :
    OMA.S_mo_320658.IsType blk (algebraMap K (Matrix (Fin n) (Fin n) K) c) := by
  refine ⟨fun i j hij => ?_, fun i j _ => ?_⟩
  · rw [Matrix.algebraMap_eq_diagonal] at hij
    by_cases h : i = j
    · subst h
      exact ⟨rfl, le_rfl⟩
    · simp [Matrix.diagonal, h] at hij
  · simp [Matrix.algebraMap_eq_diagonal]

private lemma isType_add {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ)
    {A B : Matrix (Fin n) (Fin n) K}
    (hA : OMA.S_mo_320658.IsType blk A) (hB : OMA.S_mo_320658.IsType blk B) :
    OMA.S_mo_320658.IsType blk (A + B) := by
  refine ⟨fun i j hij => ?_, fun i j hbij => ?_⟩
  · by_cases hAi : A i j = 0
    · apply hB.1 i j
      simpa [hAi] using hij
    · exact hA.1 i j hAi
  · simp [hA.2 i j hbij, hB.2 i j hbij]

private lemma isType_mul {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ)
    {A B : Matrix (Fin n) (Fin n) K}
    (hA : OMA.S_mo_320658.IsType blk A) (hB : OMA.S_mo_320658.IsType blk B) :
    OMA.S_mo_320658.IsType blk (A * B) := by
  refine ⟨fun i j hij => ?_, fun i j hbij => ?_⟩
  · rw [Matrix.mul_apply] at hij
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    have hAk : A i k ≠ 0 := left_ne_zero_of_mul hk
    have hBk : B k j ≠ 0 := right_ne_zero_of_mul hk
    obtain ⟨h1, h2⟩ := hA.1 i k hAk
    obtain ⟨h3, h4⟩ := hB.1 k j hBk
    exact ⟨h1.trans h3, h2.trans h4⟩
  · have hdiag : ∀ r : Fin n, (A * B) r r = A r r * B r r := by
      intro r
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single r (fun k _ hkr => ?_) (fun h => False.elim (h (Finset.mem_univ r)))
      by_cases hAk : A r k = 0
      · simp [hAk]
      · by_cases hBk : B k r = 0
        · simp [hBk]
        · exfalso
          exact hkr (le_antisymm (hB.1 k r hBk).2 (hA.1 r k hAk).2)
    rw [hdiag i, hdiag j, hA.2 i j hbij, hB.2 i j hbij]

private lemma isType_pow {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ)
    {M : Matrix (Fin n) (Fin n) K} (hM : OMA.S_mo_320658.IsType blk M) :
    ∀ k : ℕ, OMA.S_mo_320658.IsType blk (M ^ k)
  | 0 => by
      simpa [pow_zero] using isType_algebraMap (K := K) (n := n) blk 1
  | k + 1 => by
      rw [pow_succ]
      exact isType_mul blk (isType_pow blk hM k) hM

theorem OMA.solution : type_of% @OMA.S_mo_320658.main := by
  intro K _ n blk _ M hM p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add]
      exact isType_add blk hp hq
  | monomial k a =>
      rw [Polynomial.aeval_monomial]
      exact isType_mul blk (isType_algebraMap blk a) (isType_pow blk hM k)
