import OMAStatements.S_mo_316754
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

open OMA.S_mo_316754

namespace OMA.P_mo_316754

open Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev SO := Matrix.specialOrthogonalGroup (Fin 3) ℝ

def frame (p : POC) : Mat :=
  ![p.val.1, p.val.2, crossProduct p.val.1 p.val.2]

lemma rows (M : Mat) (i j : Fin 3) :
    (M * Mᵀ) i j = dotProduct (M i) (M j) := by
  rfl

lemma frame_mem (p : POC) : frame p ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let x := p.val.1
  let y := p.val.2
  let z := crossProduct x y
  obtain ⟨hx, hy, hxy⟩ := p.property
  change dotProduct x x = 1 at hx
  change dotProduct y y = 1 at hy
  change dotProduct x y = 0 at hxy
  have hyx : dotProduct y x = 0 := (dotProduct_comm y x).trans hxy
  have hxz : dotProduct x z = 0 := dot_self_cross x y
  have hyz : dotProduct y z = 0 := dot_cross_self x y
  have hzx : dotProduct z x = 0 := (dotProduct_comm z x).trans hxz
  have hzy : dotProduct z y = 0 := (dotProduct_comm z y).trans hyz
  have hz : dotProduct z z = 1 := by
    change dotProduct (crossProduct x y) (crossProduct x y) = 1
    rw [cross_dot_cross, hx, hy, hxy, hyx]
    simp
  apply mem_specialOrthogonalGroup_iff.mpr
  constructor
  · apply (mem_orthogonalGroup_iff (Fin 3) ℝ).mpr
    ext i j
    rw [rows]
    change dotProduct (![x, y, z] i) (![x, y, z] j) = (1 : Mat) i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.cons_val, Matrix.one_apply, hx, hy, hz, hxy, hyx, hxz, hyz, hzx, hzy]
  · change Matrix.det ![x, y, z] = 1
    rw [← triple_product_eq_det x y z, triple_product_permutation x y z,
      triple_product_permutation y z x]
    exact hz

def toSO (p : POC) : SO := ⟨frame p, frame_mem p⟩

lemma orthRows (M : SO) : M.val * M.valᵀ = 1 :=
  (mem_orthogonalGroup_iff (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp M.property).1

def fromSO (M : SO) : POC := by
  refine ⟨(M.val 0, M.val 1), ?_⟩
  have h (i j : Fin 3) : dotProduct (M.val i) (M.val j) = (1 : Mat) i j :=
    (rows M.val i j).symm.trans (congrFun (congrFun (orthRows M) i) j)
  exact ⟨by simpa using h 0 0, by simpa using h 1 1, by simpa using h 0 1⟩

lemma third_row (M : SO) : crossProduct (M.val 0) (M.val 1) = M.val 2 := by
  have hm := mem_specialOrthogonalGroup_iff.mp M.property
  have ht : M.valᵀ * M.val = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hm.1
  have ha : M.val * M.val.adjugate = 1 := by
    rw [mul_adjugate, hm.2, one_smul]
  have he : M.val.adjugate = M.valᵀ := calc
    _ = (M.valᵀ * M.val) * M.val.adjugate := by rw [ht, Matrix.one_mul]
    _ = M.valᵀ := by rw [Matrix.mul_assoc, ha, Matrix.mul_one]
  funext j
  have hj := congrFun (congrFun he j) 2
  rw [adjugate_fin_three] at hj
  rw [cross_apply]
  fin_cases j <;> simp [Matrix.cons_val] at hj ⊢ <;> linear_combination hj

lemma continuous_frame : Continuous frame := by
  have hx : Continuous (fun p : POC => p.val.1) := continuous_subtype_val.fst
  have hy : Continuous (fun p : POC => p.val.2) := continuous_subtype_val.snd
  apply continuous_matrix
  intro i j
  fin_cases i
  · exact (continuous_apply j).comp hx
  · exact (continuous_apply j).comp hy
  · change Continuous (fun p : POC => crossProduct p.val.1 p.val.2 j)
    simp_rw [cross_apply]
    fin_cases j <;> simp only [Matrix.cons_val] <;>
      exact (((continuous_apply _).comp hx).mul ((continuous_apply _).comp hy)).sub
        (((continuous_apply _).comp hx).mul ((continuous_apply _).comp hy))

end OMA.P_mo_316754

open OMA.P_mo_316754

theorem OMA.solution : type_of% @OMA.S_mo_316754.main := by
  refine ⟨{
    toFun := toSO
    invFun := fromSO
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := continuous_frame.subtype_mk frame_mem
    continuous_invFun := ?_ }⟩
  · intro p
    apply Subtype.ext
    rfl
  · intro M
    apply Subtype.ext
    change frame (fromSO M) = M.val
    ext i j
    fin_cases i
    · rfl
    · rfl
    · exact congrFun (third_row M) j
  · apply Continuous.subtype_mk
    have h : Continuous (fun M : OMA.P_mo_316754.Mat => (M 0, M 1)) :=
      (continuous_apply 0).prodMk (continuous_apply 1)
    exact h.comp (continuous_subtype_val
      (p := fun M : OMA.P_mo_316754.Mat => M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ))
