import OMAStatements.S_mo_499217
import Mathlib

namespace OMA.P_mo_499217

open OMA.S_mo_499217
open Matrix
open scoped BigOperators

theorem a {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : Circulant B) (c : ℝ) : Circulant (c • B) := by
  obtain ⟨r, h⟩ := h
  exact ⟨fun i => c * r i, fun i j => by simp [Matrix.smul_apply, h, smul_eq_mul]⟩

theorem b {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : SkewCirculant A) (c : ℝ) : SkewCirculant (c • A) := by
  obtain ⟨r, h⟩ := h
  refine ⟨fun i => c * r i, fun i j => ?_⟩
  by_cases u : i ≤ j <;> simp [Matrix.smul_apply, h, smul_eq_mul, u]

theorem d {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (v : A.PosDef) : 0 < objective A := by
  have h : (fun _ : Fin (n + 1) => (1 : ℝ)) ≠ 0 := by
    intro h
    have g := congrFun h (0 : Fin (n + 1))
    norm_num at g
  have u : 0 < ∑ i, ∑ j, A i j := by
    simpa [dotProduct, Matrix.mulVec] using v.dotProduct_mulVec_pos h
  exact div_pos u (by positivity)

theorem e {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : ℝ) : objective (c • A) = c * objective A := by
  unfold objective
  rw [← mul_div_assoc]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem s {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h : Feasible A B)
    (o : ∀ A' B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Feasible A' B' → objective A ≤ objective A') :
    (B⁻¹).trace = (n + 1 : ℕ) := by
  obtain ⟨v, w, m, q, r⟩ := h
  apply le_antisymm r
  by_contra! hlt
  have k : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have t : 0 < (B⁻¹).trace := q.inv.trace_pos
  let c : ℝ := (B⁻¹).trace / (n + 1 : ℕ)
  have p : 0 < c := div_pos t k
  have l : c < 1 := (div_lt_one k).2 hlt
  let _ : Invertible c := invertibleOfNonzero p.ne'
  have u : ((c • B)⁻¹).trace = (n + 1 : ℕ) := by
    rw [Matrix.inv_smul B c (B.isUnit_iff_isUnit_det.mp q.isUnit),
      Matrix.trace_smul, invOf_eq_inv, smul_eq_mul]
    change ((B⁻¹).trace / ((n + 1 : ℕ) : ℝ))⁻¹ * (B⁻¹).trace = _
    field_simp [t.ne', k.ne']
  have f : Feasible (c • A) (c • B) :=
    ⟨b v c, a w c,
      by rw [← smul_sub]; exact m.smul p.le, q.smul p, u.le⟩
  have g : A.PosDef := by
    simpa [add_comm B (A - B)] using q.add_posSemidef m
  have i : objective (c • A) < objective A := by
    rw [e]
    simpa using mul_lt_mul_of_pos_right l (d g)
  exact (not_lt_of_ge (o _ _ f)) i

end OMA.P_mo_499217

theorem OMA.solution : type_of% @OMA.S_mo_499217.main := by
  exact OMA.P_mo_499217.s

