import OMAStatements.S_mo_317648
import Mathlib

namespace OMA_H_S
open OMA.S_mo_317648

lemma entry {R G : Type*} [CommRing R] [Group G] {n : ℕ} (χ : Fin n → G →* Rˣ) (g : G)
    (M : Matrix (Fin n) (Fin n) R) (i j) :
    adMat χ g M i j = ((χ i g * (χ j g)⁻¹ : Rˣ) : R) * M i j := by
  simp [adMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

lemma one' {R G : Type*} [CommRing R] [Group G] {n : ℕ} (χ : Fin n → G →* Rˣ) (g : G) :
    adMat χ g 1 = 1 := by
  ext i j
  rw [entry]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma mul' {R G : Type*} [CommRing R] [Group G] {n : ℕ} (χ : Fin n → G →* Rˣ) (g : G)
    (A B : Matrix (Fin n) (Fin n) R) : adMat χ g (A * B) = adMat χ g A * adMat χ g B := by
  have h : Matrix.diagonal (fun i => (((χ i g)⁻¹ : Rˣ) : R)) *
      Matrix.diagonal (fun i => (χ i g : R)) = 1 := by
    simp
  unfold adMat
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal (fun i => (((χ i g)⁻¹ : Rˣ) : R)))
    (Matrix.diagonal (fun i => (χ i g : R))), h, Matrix.one_mul]

lemma sub' {R G : Type*} [CommRing R] [Group G] {n : ℕ} (χ : Fin n → G →* Rˣ) (g : G)
    (A B : Matrix (Fin n) (Fin n) R) : adMat χ g (A - B) = adMat χ g A - adMat χ g B := by
  unfold adMat
  rw [Matrix.mul_sub, Matrix.sub_mul]

end OMA_H_S

open OMA.S_mo_317648 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_317648.main := by
  constructor
  · intro n R _ G _ χ
    refine ⟨entry χ, ?_, ?_, ?_, ?_, one' χ, mul' χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro M; ext i j; simp [entry]
    · intro g h M; ext i j
      simp only [entry, map_mul, mul_inv, Units.val_mul]
      ring
    · intro g A B; ext i j
      simp only [entry, Matrix.add_apply]
      ring
    · intro g r M; ext i j
      simp only [entry, Matrix.smul_apply, smul_eq_mul]
      ring
    · intro g A B
      rw [sub', mul', mul']
    · constructor
      · rw [Submodule.disjoint_def]
        intro M hd ho
        ext i j
        by_cases h : i = j
        · subst h; exact ho i
        · exact hd i j h
      · rw [codisjoint_iff, eq_top_iff]
        intro M _
        rw [Submodule.mem_sup]
        refine ⟨Matrix.diagonal (fun i => M i i), ?_, M - Matrix.diagonal (fun i => M i i), ?_, by abel⟩
        · intro i j h; exact Matrix.diagonal_apply_ne _ h
        · intro i; simp
    · intro g M hM; ext i j
      rw [entry]
      by_cases h : i = j
      · subst h; simp
      · simp [hM i j h]
    · intro g M hM i
      rw [entry, hM i, mul_zero]
    · intro A B hA hB
      have e : ∀ M ∈ diagSubmodule R n, M = Matrix.diagonal (fun i => M i i) := by
        intro M hM; ext i j
        by_cases h : i = j
        · subst h; simp
        · rw [Matrix.diagonal_apply_ne _ h]; exact hM i j h
      rw [e A hA, e B hB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
      congr 1; funext i; ring
    · intro A B hA hB i
      have e : A = Matrix.diagonal (fun i => A i i) := by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · rw [Matrix.diagonal_apply_ne _ h]; exact hA i j h
      rw [e]
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hB i]
  · intro k _ h2 G _ c hc χ hdet
    have key : χ 0 c ≠ χ 1 c := by
      intro h
      rw [Matrix.det_diagonal, Fin.prod_univ_two, ← h] at hdet
      have h1 : χ 0 c * χ 0 c = 1 := by rw [← map_mul, hc, map_one]
      have h3 := congrArg Units.val h1
      rw [Units.val_mul, Units.val_one, hdet] at h3
      apply h2
      linear_combination -h3
    exact ⟨key, fun h => key (by rw [h])⟩
