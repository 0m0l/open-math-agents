import OMAStatements.S_mo_292758
import Mathlib
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_292758.main := by
  intro K _ n A e J
  have hjj : OMA.S_mo_292758.j K * OMA.S_mo_292758.j K = -1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [OMA.S_mo_292758.j]
  set D : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K) :=
    diagonal (fun _ => OMA.S_mo_292758.j K) with hD
  have hDD : D * D = -1 := by
    rw [hD, diagonal_mul_diagonal]
    simp only [hjj]
    ext i k : 1
    by_cases h : i = k
    · subst h; simp
    · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hJ : J = e D := rfl
  have htr : (e A)ᵀ = e (Aᵀ.map transpose) := rfl
  have hadj : OMA.S_mo_292758.quaternionAdjoint A = -(D * Aᵀ.map transpose * D) := by
    ext i k : 1
    simp [OMA.S_mo_292758.quaternionAdjoint, OMA.S_mo_292758.quaternionConj, hD,
      diagonal_mul, mul_diagonal]
  have key : A * OMA.S_mo_292758.quaternionAdjoint A = -(A * D * Aᵀ.map transpose * D) := by
    rw [hadj, mul_neg]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hJ, ← map_mul, hDD, map_neg, map_one]
  · rintro ⟨a, b⟩
    show (D a a) b b = 0
    rw [hD, diagonal_apply_eq]
    fin_cases b <;> simp [OMA.S_mo_292758.j]
  · ext ⟨a, b⟩ ⟨c, d⟩
    show (D c a) d b = -((D a c) b d)
    by_cases hac : a = c
    · subst hac
      rw [hD, diagonal_apply_eq]
      fin_cases b <;> fin_cases d <;> simp [OMA.S_mo_292758.j]
    · rw [hD, diagonal_apply_ne _ hac, diagonal_apply_ne _ (Ne.symm hac)]
      simp
  · have hE : e A * J * (e A)ᵀ = e (A * D * Aᵀ.map transpose) := by
      rw [htr, hJ, map_mul, map_mul]
    rw [hE, hJ]
    constructor
    · intro h
      have hXD : A * D * Aᵀ.map transpose * D = -1 := by
        have := key.symm.trans h
        rw [neg_eq_iff_eq_neg] at this; exact this
      have hX : A * D * Aᵀ.map transpose = D := by
        calc A * D * Aᵀ.map transpose = -(A * D * Aᵀ.map transpose * D * D) := by
              rw [Matrix.mul_assoc (A * D * Aᵀ.map transpose) D D, hDD]; simp
          _ = D := by rw [hXD]; simp
      rw [hX]
    · intro h
      have hX : A * D * Aᵀ.map transpose = D := e.injective h
      rw [key, hX, hDD, neg_neg]
