import OMAStatements.S_mo_87805
import Mathlib

namespace OMA_H_S
open OMA.S_mo_87805

lemma s2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma irr5 : Irrational (Real.sqrt 5) := by
  have : Nat.Prime 5 := by norm_num
  exact_mod_cast this.irrational_sqrt
lemma inv_phi : goldenPhi⁻¹ = (Real.sqrt 5 - 1) / 2 := by
  apply inv_eq_of_mul_eq_one_right
  unfold goldenPhi
  linear_combination (1/4 : ℝ) * s2
lemma irrPhi : Irrational goldenPhi := by
  have h := (irr5.ratCast_add 1).div_ratCast (q := 2) (by norm_num)
  simpa [goldenPhi] using h
lemma irrM : Irrational (-goldenPhi⁻¹) := irrPhi.inv.neg
lemma mv (v : Fin 2 → ℝ) : catMatR.mulVec v = ![2 * v 0 + v 1, v 0 + v 1] := by
  ext i; fin_cases i <;> simp [catMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma ep : catMatR.mulVec vecPlus = lamPlus • vecPlus := by
  rw [mv]; ext i; fin_cases i <;> simp [vecPlus, goldenPhi, lamPlus]
  · linear_combination (-1/4 : ℝ) * s2
  · ring
lemma emn : catMatR.mulVec vecMinus = lamMinus • vecMinus := by
  rw [mv]; ext i; fin_cases i <;> simp [vecMinus, inv_phi, lamMinus]
  · linear_combination (-1/4 : ℝ) * s2
  · ring
lemma inj (p w : Fin 2 → ℝ) (h0 : Irrational (w 0)) (h1 : w 1 = 1) :
    Function.Injective (fun s : ℝ => toTorus2 (p + s • w)) := by
  intro a b h
  simp only [toTorus2, Prod.mk.injEq] at h
  obtain ⟨hx, hy⟩ := h
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hx hy
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  simp [h1] at hm hn
  have e : (n:ℝ) * w 0 = m := by rw [hn, hm]; ring
  by_cases hz : n = 0
  · subst hz; simp at hn; linarith
  · exact absurd e ((h0.intCast_mul hz).ne_int m)
end OMA_H_S

open OMA.S_mo_87805 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_87805.main := by
  have hs := OMA_H_S.s2
  have h0 := Real.sqrt_nonneg 5
  have hlo : 2 < Real.sqrt 5 := by nlinarith
  have hhi : Real.sqrt 5 < 3 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [catMat, Matrix.det_fin_two]
    · simp [catMat, Matrix.trace_fin_two]
    · decide
    · decide
  · intro t
    simp [catMatR, Matrix.det_fin_two]; ring
  · have hd : (Polynomial.X ^ 2 - 3 * Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    rw [Polynomial.mem_roots'] at hx
    have h := hx.2
    simp [Polynomial.IsRoot] at h
    have h' : ((x:ℝ))^2 - 3 * x + 1 = 0 := by exact_mod_cast h
    have : (Real.sqrt 5 - (2 * (x:ℝ) - 3)) * (Real.sqrt 5 + (2 * (x:ℝ) - 3)) = 0 := by
      linear_combination hs - 4 * h'
    rcases mul_eq_zero.1 this with e | e
    · exact irr5.ne_rat (2 * x - 3) (by push_cast; linarith)
    · exact irr5.ne_rat (3 - 2 * x) (by push_cast; linarith)
  · refine ⟨by simp [catMat, Matrix.det_fin_two], fun v => ⟨![v 1, v 0 - v 1], ?_⟩⟩
    ext i; fin_cases i <;> simp [catMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ep, emn, ?_⟩
    · unfold lamPlus; linarith
    · unfold lamMinus; linarith
    · unfold lamMinus; linarith
    · unfold lamPlus lamMinus; linear_combination (-1/4 : ℝ) * hs
    · unfold lamPlus lamMinus; ring
    · unfold lamPlus goldenPhi; linear_combination (-1/4 : ℝ) * hs
    · rw [inv_phi]; unfold lamMinus; linear_combination (-1/4 : ℝ) * hs
    · rw [LinearIndependent.pair_iff]
      intro a b h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      simp [vecPlus, vecMinus] at e0 e1
      rw [inv_phi] at e0; unfold goldenPhi at e0
      have hb : b = -a := by linarith
      subst hb
      have : a * Real.sqrt 5 = 0 := by linear_combination e0
      have ha : a = 0 := (mul_eq_zero.1 this).resolve_right (by positivity)
      simp [ha]
  · refine ⟨?_, ?_, ?_, ?_, map_zero _, ?_⟩
    · show Continuous (fun p : Torus2 => ((2 : ℤ) • p.1 + p.2, p.1 + p.2))
      fun_prop
    · show Continuous (fun p : Torus2 => (p.1 - p.2, -p.1 + (2 : ℤ) • p.2))
      fun_prop
    · intro p
      refine Prod.ext ?_ ?_
      · show ((2 : ℤ) • p.1 + p.2) - (p.1 + p.2) = p.1
        abel
      · show -((2 : ℤ) • p.1 + p.2) + (2:ℤ) • (p.1 + p.2) = p.2
        simp only [two_zsmul]; abel
    · intro p
      refine Prod.ext ?_ ?_
      · show (2:ℤ) • (p.1 - p.2) + (-p.1 + (2 : ℤ) • p.2) = p.1
        simp only [two_zsmul]; abel
      · show (p.1 - p.2) + (-p.1 + (2 : ℤ) • p.2) = p.2
        simp only [two_zsmul]; abel
    · intro v
      rw [mv]
      refine Prod.ext ?_ ?_
      · show (2:ℤ) • ((v 0 : ℝ) : AddCircle (1:ℝ)) + ((v 1 : ℝ) : AddCircle (1:ℝ)) = ((2 * v 0 + v 1 : ℝ) : AddCircle (1:ℝ))
        rw [two_zsmul, two_mul]; rfl
      · rfl
  · intro p t
    refine ⟨?_, ?_, inj p _ ?_ ?_, inj p _ ?_ ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, emn, smul_smul, mul_comm]
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, ep, smul_smul, mul_comm]
    · simpa [vecMinus] using irrM
    · simp [vecMinus]
    · simpa [vecPlus] using irrPhi
    · simp [vecPlus]
  · intro v hv
    constructor
    · rintro ⟨c, hc, h⟩
      rw [mv] at h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      simp at e0 e1
      have hx : v 0 = (c - 1) * v 1 := by linear_combination e1
      have hy : v 1 ≠ 0 := by
        intro hy
        apply hv
        ext i; fin_cases i
        · simp [hx, hy]
        · exact hy
      have q : (c - lamPlus) * (c - lamMinus) = 0 := by
        have : v 1 * (c^2 - 3*c + 1) = 0 := by
          rw [hx] at e0; linear_combination -e0
        have := (mul_eq_zero.1 this).resolve_left hy
        unfold lamPlus lamMinus; linear_combination this - (1/4 : ℝ) * hs
      refine ⟨v 1, hy, ?_⟩
      rcases mul_eq_zero.1 q with e | e
      · left
        have : c = lamPlus := by linarith
        ext i; fin_cases i
        · simp [vecPlus, hx, this, lamPlus, goldenPhi]; ring
        · simp [vecPlus]
      · right
        have : c = lamMinus := by linarith
        ext i; fin_cases i
        · simp [vecMinus, hx, this, lamMinus, inv_phi]; ring
        · simp [vecMinus]
    · rintro ⟨a, _, rfl | rfl⟩
      · exact ⟨lamPlus, by unfold lamPlus; linarith, by rw [Matrix.mulVec_smul, ep, smul_comm]⟩
      · exact ⟨lamMinus, by unfold lamMinus; linarith, by rw [Matrix.mulVec_smul, emn, smul_comm]⟩
  · intro v h
    rw [mv] at h
    have key : v 0 = 0 ∧ v 1 = 0 := by
      rcases h with h | h <;>
      · have e0 := congrFun h 0
        have e1 := congrFun h 1
        simp at e0 e1
        constructor <;> linarith
    ext i; fin_cases i
    · exact key.1
    · exact key.2
  · simp [catMat, Matrix.det_fin_two]
