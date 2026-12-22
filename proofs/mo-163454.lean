import OMAStatements.S_mo_163454
import Mathlib

namespace OMA.S_mo_163454_Helper

open OMA.S_mo_163454

theorem natSmul_eq {A : Type} [AddCommGroup A] (n : Nat) (x : A) :
    natSmul n x = n • x := by
  induction n with
  | zero => simp [natSmul]
  | succ n ih => simp [natSmul, ih, succ_nsmul]

end OMA.S_mo_163454_Helper

theorem OMA.solution : type_of% @OMA.S_mo_163454.main := by
  simp only [OMA.S_mo_163454_Helper.natSmul_eq, OMA.S_mo_163454.IsSL2AbHom]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · intro h
      have h' := congrArg OMA.S_mo_163454.Mat2Z.a h
      contradiction
    · intro h
      have h' := congrArg OMA.S_mo_163454.Mat2Z.a h
      contradiction
    · intro h
      have h' := congrArg OMA.S_mo_163454.Mat2Z.a h
      contradiction
  · intro A _
    constructor
    · intro s u ⟨h4s, h6u, h23⟩
      refine ⟨?_, ?_, ?_⟩
      · have h12u : (12:ℕ) • u = 0 := by
          rw [show (12:ℕ) = 2 * 6 from rfl, mul_nsmul', h6u, nsmul_zero]
        have h12s : (12:ℕ) • s = 0 := by
          rw [show (12:ℕ) = 3 * 4 from rfl, mul_nsmul', h4s, nsmul_zero]
        rw [nsmul_sub, h12u, h12s, sub_zero]
      · rw [nsmul_sub, ← h23, show (3:ℕ) • s = (2:ℕ) • s + s from succ_nsmul s 2]
        abel
      · rw [nsmul_sub, h23, show (3:ℕ) • u = (2:ℕ) • u + u from succ_nsmul u 2]
        abel
    · intro g h12g
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [smul_neg, ← mul_nsmul']
        show -((12:ℕ) • g) = 0
        rw [h12g, neg_zero]
      · rw [smul_neg, ← mul_nsmul']
        show -((12:ℕ) • g) = 0
        rw [h12g, neg_zero]
      · rw [smul_neg, smul_neg, ← mul_nsmul', ← mul_nsmul']
      · rw [show (3:ℕ) • g = (2:ℕ) • g + g from succ_nsmul g 2]
        abel
  · intro s u ⟨h4, h6, _⟩
    omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · intro A _ t
    constructor
    · rintro ⟨_, h10⟩; exact h10
    · intro h10
      refine ⟨?_, h10⟩
      rw [show (30:ℕ) = 3 * 10 from rfl, mul_nsmul', h10, nsmul_zero]
  · intro m hm
    constructor
    · intro x hx
      rcases Int.mul_eq_zero.mp hx with hm0 | hx0
      · omega
      · exact hx0
    · intro x
      have hm_pos : (0 : Int) < m := Int.natCast_pos.mpr hm
      have hmod_nonneg : 0 ≤ x % (m : Int) := Int.emod_nonneg x (by omega)
      have hmod_lt : x % (m : Int) < m := Int.emod_lt_of_pos x hm_pos
      have hdiv := Int.emod_add_mul_ediv x (m : Int)
      refine ⟨⟨(x % (m : Int)).toNat, ?_⟩, ?_, ?_⟩
      · omega
      · refine ⟨x / (m : Int), ?_⟩
        simp only
        omega
      · rintro r' ⟨q', hq'⟩
        have hr' : (r'.val : Int) < m := by have := r'.isLt; omega
        ext
        simp only
        have hq1 : q' = x / (m:Int) := by
          have h1 : (m:Int) * q' ≤ x := by omega
          have h2 : x < (m:Int) * (q' + 1) := by rw [mul_add]; omega
          have h3 : (m:Int) * (x / m) ≤ x := by omega
          have h4 : x < (m:Int) * (x / m + 1) := by rw [mul_add]; omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hl | hl
          · have : (m:Int) * (q' + 1) ≤ (m:Int) * (x / m) :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
          · have : (m:Int) * (x / m + 1) ≤ (m:Int) * q' :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
        subst hq1
        omega
