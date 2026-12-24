import OMAStatements.S_mo_22949
import Mathlib

open OMA.S_mo_22949 Matrix

private lemma mem_sl2 {k : Type} [Field k] (X : Matrix (Fin 2) (Fin 2) k) :
    X ∈ sl2 k ↔ X.trace = 0 := by
  simp [sl2]

private lemma Ad_mul_right {k : Type} [Field k] (g : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k) :
    Ad g X * (g : Matrix (Fin 2) (Fin 2) k) = (g : Matrix (Fin 2) (Fin 2) k) * X := by
  simp only [Ad, Matrix.mul_assoc]
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_22949.main := by
  intro k _
  refine ⟨fun g X hX => ⟨?_, ?_⟩, fun g h X => ?_, fun g c X Y => ?_, fun g => ⟨fun H => ?_, fun H => ?_⟩⟩
  · rw [mem_sl2] at hX ⊢
    rw [Ad, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul, hX]
  · rw [Ad, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  · simp only [Ad, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  · simp only [Ad, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    have c1 := Ad_mul_right g !![0, 1; 0, 0]
    have c2 := Ad_mul_right g !![0, 0; 1, 0]
    rw [H _ ((mem_sl2 _).2 (by simp [Matrix.trace_fin_two]))] at c1
    rw [H _ ((mem_sl2 _).2 (by simp [Matrix.trace_fin_two]))] at c2
    have e1 := congrFun (congrFun c1 0) 0
    have e2 := congrFun (congrFun c1 0) 1
    have e3 := congrFun (congrFun c2 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
    refine ⟨(g : Matrix (Fin 2) (Fin 2) k) 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e1, e2, e3]
    all_goals first | exact e2.symm | exact e1.symm | exact e3 | skip
  · intro X _
    obtain ⟨a, ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 H
    have hc : (g : Matrix (Fin 2) (Fin 2) k) * X = X * (g : Matrix (Fin 2) (Fin 2) k) := by
      rw [← ha]; exact (Matrix.scalar_commute a (fun _ => Commute.all _ _) X)
    rw [Ad, hc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
