import OMAStatements.S_mo_438502
import Mathlib

open OMA.S_mo_438502

namespace OMA_mo_438502_Proof

/-- `SL(2, ℤ)`. -/
abbrev SL2 : Type := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The image of `s1`. -/
def U : SL2 := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The image of `s2`. -/
def L : SL2 := ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩

theorem U_coe : ((U : SL2) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl

theorem L_coe : ((L : SL2) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := rfl

theorem rho_rel : ∀ r ∈ rels, FreeGroup.lift ![U, L] r = 1 := by
  intro r hr
  simp only [rels, Set.mem_singleton_iff] at hr
  subst hr
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [mul_inv_eq_one]
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  simp only [Matrix.SpecialLinearGroup.coe_mul, U_coe, L_coe, Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The representation `B3 → SL(2, ℤ)`. -/
def rho : B3 →* SL2 := PresentedGroup.toGroup rho_rel

theorem esum_rel : ∀ r ∈ rels,
    FreeGroup.lift (fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
  intro r hr
  simp only [rels, Set.mem_singleton_iff] at hr
  subst hr
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [mul_inv_eq_one]

/-- The exponent sum. -/
def E : B3 →* Multiplicative ℤ := PresentedGroup.toGroup esum_rel

/-- The exponent sum, as an integer. -/
def e (x : B3) : ℤ := Multiplicative.toAdd (E x)

theorem e_mul (x y : B3) : e (x * y) = e x + e y := by simp [e]

theorem e_inv (x : B3) : e x⁻¹ = -e x := by simp [e]

theorem e_one : e 1 = 0 := by simp [e]

theorem e_s1 : e s1 = 1 := by simp [e, E, s1, PresentedGroup.toGroup.of]

theorem e_s2 : e s2 = 1 := by simp [e, E, s2, PresentedGroup.toGroup.of]

/-- The trace of the image in `SL(2, ℤ)`. -/
def T (x : B3) : ℤ := Matrix.trace ((rho x : SL2) : Matrix (Fin 2) (Fin 2) ℤ)

theorem T_conj (g x : B3) : T (g * x * g⁻¹) = T x := by
  simp only [T, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]

theorem T_expand (g x y : B3) : T (g * x * g⁻¹ * y) =
    Matrix.trace (((rho g : SL2) : Matrix (Fin 2) (Fin 2) ℤ) * ((rho x : SL2) : Matrix _ _ ℤ) *
      Matrix.adjugate ((rho g : SL2) : Matrix _ _ ℤ) * ((rho y : SL2) : Matrix _ _ ℤ)) := by
  simp only [T, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]

theorem rho_s1 : ((rho s1 : SL2) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
  simp [rho, s1, PresentedGroup.toGroup.of, U]

theorem rho_s2 : ((rho s2 : SL2) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := by
  simp [rho, s2, PresentedGroup.toGroup.of, L]

theorem rho_s1i : ((rho s1⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 0, 1] := by
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, rho_s1, Matrix.adjugate_fin_two_of]
  simp

theorem rho_s2i : ((rho s2⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] := by
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, rho_s2, Matrix.adjugate_fin_two_of]
  simp

theorem rho_b : ((rho (s1 * s2⁻¹ * s1 * s2⁻¹ * s1) : SL2) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![5, 8; 3, 5] := by
  simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, rho_s1, rho_s2i, Matrix.mul_fin_two]
  norm_num

theorem rho_bi : ((rho (s1 * s2⁻¹ * s1 * s2⁻¹ * s1)⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![5, -8; -3, 5] := by
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, rho_b, Matrix.adjugate_fin_two_of]

theorem T_one : T 1 = 2 := by simp [T]

theorem T_s1s2 : T (s1 * s2) = 1 := by
  simp only [T, map_mul, Matrix.SpecialLinearGroup.coe_mul, rho_s1, rho_s2, Matrix.mul_fin_two,
    Matrix.trace_fin_two]
  norm_num

theorem T_s1is2i : T (s1⁻¹ * s2⁻¹) = 1 := by
  simp only [T, map_mul, Matrix.SpecialLinearGroup.coe_mul, rho_s1i, rho_s2i, Matrix.mul_fin_two,
    Matrix.trace_fin_two]
  norm_num

theorem T_s1s2i : T (s1 * s2⁻¹) = 3 := by
  simp only [T, map_mul, Matrix.SpecialLinearGroup.coe_mul, rho_s1, rho_s2i, Matrix.mul_fin_two,
    Matrix.trace_fin_two]
  norm_num

/-- Conjugates of `s1` and of its inverse are parabolic: the trace against `b` or its inverse
is a binary quadratic form in the first column `(p, r)` of the conjugating matrix. -/
theorem trUB (G : SL2) :
    Matrix.trace ((G : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 1; 0, 1] *
      Matrix.adjugate (G : Matrix (Fin 2) (Fin 2) ℤ) * !![5, 8; 3, 5]) =
      10 + (3 * (G : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ^ 2 - 8 * (G : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ^ 2) := by
  have hd := G.2
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.adjugate_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  linear_combination 10 * hd

theorem trUiB (G : SL2) :
    Matrix.trace ((G : Matrix (Fin 2) (Fin 2) ℤ) * !![1, -1; 0, 1] *
      Matrix.adjugate (G : Matrix (Fin 2) (Fin 2) ℤ) * !![5, 8; 3, 5]) =
      10 - (3 * (G : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ^ 2 - 8 * (G : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ^ 2) := by
  have hd := G.2
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.adjugate_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  linear_combination 10 * hd

theorem trUBi (G : SL2) :
    Matrix.trace ((G : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 1; 0, 1] *
      Matrix.adjugate (G : Matrix (Fin 2) (Fin 2) ℤ) * !![5, -8; -3, 5]) =
      10 - (3 * (G : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ^ 2 - 8 * (G : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ^ 2) := by
  have hd := G.2
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.adjugate_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  linear_combination 10 * hd

theorem trUiBi (G : SL2) :
    Matrix.trace ((G : Matrix (Fin 2) (Fin 2) ℤ) * !![1, -1; 0, 1] *
      Matrix.adjugate (G : Matrix (Fin 2) (Fin 2) ℤ) * !![5, -8; -3, 5]) =
      10 + (3 * (G : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ^ 2 - 8 * (G : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ^ 2) := by
  have hd := G.2
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.adjugate_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  linear_combination 10 * hd

theorem no7 (p r : ℤ) : 3 * p ^ 2 - 8 * r ^ 2 ≠ 7 := by
  intro h
  have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h8
  generalize (p : ZMod 8) = x at h8
  generalize (r : ZMod 8) = y at h8
  revert x y
  decide

theorem no8 (p r : ℤ) : 3 * p ^ 2 - 8 * r ^ 2 ≠ 8 := by
  intro h
  have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h3
  generalize (p : ZMod 3) = x at h3
  generalize (r : ZMod 3) = y at h3
  revert x y
  decide

theorem no9 (p r : ℤ) : 3 * p ^ 2 - 8 * r ^ 2 ≠ -9 := by
  intro h
  have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h8
  generalize (p : ZMod 8) = x at h8
  generalize (r : ZMod 8) = y at h8
  revert x y
  decide

theorem main_proof : ¬ ∃ c : B3, TrivialClosure c ∧
    TrivialClosure (c * (s1 * s2⁻¹ * s1 * s2⁻¹ * s1)) := by
  rintro ⟨c, ⟨g, a, ha, rfl⟩, ⟨h, a', ha', hcb⟩⟩
  have hB := rho_b
  have hBi := rho_bi
  have heb : e (s1 * s2⁻¹ * s1 * s2⁻¹ * s1) = 1 := by
    simp only [e_mul, e_inv, e_s1, e_s2]; norm_num
  generalize s1 * s2⁻¹ * s1 * s2⁻¹ * s1 = b at hcb hB hBi heb
  have hE : e a + 1 = e a' := by
    have := congrArg e hcb
    simp only [e_mul, e_inv, heb] at this
    linarith
  have hT1 : T (g * a * g⁻¹ * b) = T a' := by rw [hcb, T_conj]
  have hT2 : T (h * a' * h⁻¹ * b⁻¹) = T a := by
    rw [← hcb, mul_inv_cancel_right, T_conj]
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [e_mul, e_inv, e_one, e_s1, e_s2] at hE <;>
    (try omega)
  · -- a = 1, a' = s1
    rw [T_expand, rho_s1, hBi, trUBi, T_one] at hT2
    exact no8 (((rho h : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
      (((rho h : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (by linarith)
  · -- a = s1, a' = s1 s2
    rw [T_expand, rho_s1, hB, trUB, T_s1s2] at hT1
    exact no9 (((rho g : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
      (((rho g : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (by linarith)
  · -- a = s1⁻¹, a' = 1
    rw [T_expand, rho_s1i, hB, trUiB, T_one] at hT1
    exact no8 (((rho g : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
      (((rho g : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (by linarith)
  · -- a = s1⁻¹, a' = s1 s2⁻¹
    rw [T_expand, rho_s1i, hB, trUiB, T_s1s2i] at hT1
    exact no7 (((rho g : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
      (((rho g : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (by linarith)
  · -- a = s1⁻¹ s2⁻¹, a' = s1⁻¹
    rw [T_expand, rho_s1i, hBi, trUiBi, T_s1is2i] at hT2
    exact no9 (((rho h : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
      (((rho h : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (by linarith)
  · -- a = s1 s2⁻¹, a' = s1
    rw [T_expand, rho_s1, hBi, trUBi, T_s1s2i] at hT2
    exact no7 (((rho h : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
      (((rho h : SL2) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (by linarith)

end OMA_mo_438502_Proof

theorem OMA.solution : type_of% @OMA.S_mo_438502.main :=
  OMA_mo_438502_Proof.main_proof
