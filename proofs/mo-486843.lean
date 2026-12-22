import OMAStatements.S_mo_486843

namespace OMA.S_mo_486843

open Matrix

variable {K : Type*} [Field K] [CharZero K]

private theorem maximalFirst : MaximalInSl (@Member K _) := by
  intro A
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    constructor
    · simp [first, Matrix.trace, Fin.sum_univ_succ]
    rintro B ⟨e,f,g,h,rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [first, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  · rintro ⟨ht,h⟩
    have j := h (first 1 0 0 0) ⟨_,_,_,_,rfl⟩
    have e := h (first 0 0 0 1) ⟨_,_,_,_,rfl⟩
    have j01 := congrArg (fun M : Mat K => M 0 1) j
    have j02 := congrArg (fun M : Mat K => M 0 2) j
    have j03 := congrArg (fun M : Mat K => M 0 3) j
    have j11 := congrArg (fun M : Mat K => M 1 1) j
    have j12 := congrArg (fun M : Mat K => M 1 2) j
    have j13 := congrArg (fun M : Mat K => M 1 3) j
    have j21 := congrArg (fun M : Mat K => M 2 1) j
    have j22 := congrArg (fun M : Mat K => M 2 2) j
    have j23 := congrArg (fun M : Mat K => M 2 3) j
    have j31 := congrArg (fun M : Mat K => M 3 1) j
    have j32 := congrArg (fun M : Mat K => M 3 2) j
    have j33 := congrArg (fun M : Mat K => M 3 3) j
    have j41 := congrArg (fun M : Mat K => M 4 1) j
    have j42 := congrArg (fun M : Mat K => M 4 2) j
    have j43 := congrArg (fun M : Mat K => M 4 3) j
    have j04 := congrArg (fun M : Mat K => M 0 4) j
    have j14 := congrArg (fun M : Mat K => M 1 4) j
    have j24 := congrArg (fun M : Mat K => M 2 4) j
    have e3 := congrArg (fun M : Mat K => M 0 3) e
    have e4 := congrArg (fun M : Mat K => M 0 4) e
    clear h j e
    simp [first, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_succ] at *
    refine ⟨A 0 1,A 0 2,A 0 3,A 0 4,?_⟩
    ext i k
    fin_cases i <;> fin_cases k <;> simp [first] <;> grind

private theorem dualMax : MaximalInSl (@DualMember K _) := by
  intro A
  rw [DualMember, maximalFirst A.transpose, Matrix.trace_transpose]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h B hb
    have e := congrArg Matrix.transpose (h B.transpose hb)
    simpa [Matrix.transpose_mul] using e.symm
  · intro h B hb
    have e := congrArg Matrix.transpose (h B.transpose (by simpa [DualMember] using hb))
    simpa [Matrix.transpose_mul] using e.symm

private theorem obstruction (P Q : Mat K) (inv : Q * P = 1)
    (h : ∀ A, Member A → ∃ B, Member B ∧ P * B.transpose = A * P) : False := by
  obtain ⟨_,⟨a,b,c,d,rfl⟩,j⟩ := h (first 1 0 0 0) ⟨_,_,_,_,rfl⟩
  obtain ⟨_,⟨e,f,g,l,rfl⟩,u⟩ := h (first 0 0 0 1) ⟨_,_,_,_,rfl⟩
  have z03 := congrArg (fun M : Mat K => M 0 3) j
  have z13 := congrArg (fun M : Mat K => M 1 3) j
  have z23 := congrArg (fun M : Mat K => M 2 3) j
  have z33 := congrArg (fun M : Mat K => M 0 3) u
  have z04 := congrArg (fun M : Mat K => M 0 4) j
  have z14 := congrArg (fun M : Mat K => M 1 4) j
  have z24 := congrArg (fun M : Mat K => M 2 4) j
  have z34 := congrArg (fun M : Mat K => M 0 4) u
  have r33 := congrArg (fun M : Mat K => M 3 3) inv
  have r34 := congrArg (fun M : Mat K => M 3 4) inv
  have r44 := congrArg (fun M : Mat K => M 4 4) inv
  clear j u h inv
  simp [first, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at *
  simp [← z03, ← z13, ← z23, ← z33, ← z04, ← z14, ← z24, ← z34] at r33 r34 r44
  exact (mul_ne_zero (left_ne_zero_of_mul_eq_one r33)
    (right_ne_zero_of_mul_eq_one r44)) (mul_eq_zero.mpr r34)

end OMA.S_mo_486843

open OMA.S_mo_486843

theorem OMA.solution : type_of% @OMA.S_mo_486843.main := by
  intro K _ _
  refine ⟨?_, ?_, maximalFirst, dualMax, ?_⟩
  · unfold Function.Bijective Function.Injective Function.Surjective
    decide +kernel
  · intro a b c d
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨P,Q,inv,h⟩
    exact obstruction P Q inv h
