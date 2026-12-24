import OMAStatements.S_mo_413581
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_413581

def matA : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 1, 0; 0, 0, 1]
def matB : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 1; 1, 1, 0; 0, 0, 1]

def unA : (Matrix (Fin 3) (Fin 3) ℤ)ˣ := ⟨matA, matA ^ 5, by decide, by decide⟩
def unB : (Matrix (Fin 3) (Fin 3) ℤ)ˣ := ⟨matB, matB ^ 5, by decide, by decide⟩

def gens : Fin 2 → (Matrix (Fin 3) (Fin 3) ℤ)ˣ := ![unA, unB]

lemma gens_rel : ∀ r ∈ rels, FreeGroup.lift gens r = 1 := by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, gens, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [mul_inv_eq_one]
    ext : 1
    simp only [Units.val_mul, unA, unB]
    decide
  · simp only [map_pow, FreeGroup.lift_apply_of, gens, Matrix.cons_val_zero]
    ext : 1
    simp only [Units.val_pow_eq_pow_val, Units.val_one, unA]
    decide
  · simp only [map_pow, FreeGroup.lift_apply_of, gens, Matrix.cons_val_one]
    ext : 1
    simp only [Units.val_pow_eq_pow_val, Units.val_one, unB]
    decide

def phi : PresentedGroup rels →* (Matrix (Fin 3) (Fin 3) ℤ)ˣ := PresentedGroup.toGroup gens_rel

def transl (n : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, -(n : ℤ); 0, 1, 0; 0, 0, 1]

lemma transl_succ (n : ℕ) : transl (n + 1) = transl n * transl 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transl, Matrix.mul_apply, Fin.sum_univ_succ]

lemma step_val : ((unA * unB⁻¹ : (Matrix (Fin 3) (Fin 3) ℤ)ˣ) : Matrix (Fin 3) (Fin 3) ℤ) =
    transl 1 := by
  simp only [Units.val_mul, Units.inv_mk, unA, unB, transl]
  decide

lemma pow_val (n : ℕ) :
    (((unA * unB⁻¹) ^ n : (Matrix (Fin 3) (Fin 3) ℤ)ˣ) : Matrix (Fin 3) (Fin 3) ℤ) = transl n := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [transl]
  | succ n ih => rw [pow_succ, Units.val_mul, ih, step_val, ← transl_succ]

lemma infinite_group : Infinite (PresentedGroup rels) := by
  let w : ℕ → PresentedGroup rels := fun n =>
    (PresentedGroup.of (0 : Fin 2) * (PresentedGroup.of (1 : Fin 2))⁻¹) ^ n
  have hw : ∀ n, ((phi (w n) : (Matrix (Fin 3) (Fin 3) ℤ)ˣ) : Matrix (Fin 3) (Fin 3) ℤ) 0 2
      = -(n : ℤ) := by
    intro n
    simp only [w, map_pow, map_mul, map_inv, phi, PresentedGroup.toGroup.of, gens,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pow_val]
    simp [transl]
  refine Infinite.of_injective w ?_
  intro m n h
  have := hw m
  rw [h, hw n] at this
  omega

end OMA.S_mo_413581

theorem OMA.S_mo_413581.solution_aux : ∀ (k : Type) [Field k],
    ¬ Module.Finite k (MonoidAlgebra k (PresentedGroup OMA.S_mo_413581.rels)) := by
  intro k _ hfin
  have := Module.Finite.finite_basis (MonoidAlgebra.basis (PresentedGroup OMA.S_mo_413581.rels) k)
  have hinf := OMA.S_mo_413581.infinite_group
  exact not_finite (PresentedGroup OMA.S_mo_413581.rels)

theorem OMA.solution : type_of% @OMA.S_mo_413581.main := OMA.S_mo_413581.solution_aux
