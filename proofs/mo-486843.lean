import OMAStatements.S_mo_486843

open OMA.S_mo_486843

namespace Centralizer486843

variable {K : Type*} [Field K]

lemma maximal [CharZero K] : MaximalInSl (@Member K _) := by
  intro A
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    constructor
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, first]
    · rintro _ ⟨e,f,g,h,rfl⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, first] <;> ring
  · rintro ⟨ht,h⟩
    have x (i j : Fin 5) := congrArg (fun M : Mat K => M i j)
      (h _ ⟨1,0,0,0,rfl⟩)
    have y (i j : Fin 5) := congrArg (fun M : Mat K => M i j)
      (h _ ⟨0,0,0,1,rfl⟩)
    have x00 := x 0 0
    have x01 := x 0 1
    have x02 := x 0 2
    have x03 := x 0 3
    have x04 := x 0 4
    have x10 := x 1 0
    have x11 := x 1 1
    have x12 := x 1 2
    have x13 := x 1 3
    have x14 := x 1 4
    have x20 := x 2 0
    have x21 := x 2 1
    have x22 := x 2 2
    have x23 := x 2 3
    have x24 := x 2 4
    have x41 := x 4 1
    have x42 := x 4 2
    have x43 := x 4 3
    have y3 := y 0 3
    have y4 := y 0 4
    clear x y h
    simp [Matrix.mul_apply, Fin.sum_univ_succ, first, Matrix.trace, Matrix.diag] at *
    have z : A 0 0 = 0 := by
      have hz : (5 : K) * A 0 0 = 0 := by
        linear_combination ht + 3 * x01 + 2 * x12 + x23 + y4
      exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
    refine ⟨A 0 1,A 0 2,A 0 3,A 0 4,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [first] <;> grind

lemma dual [CharZero K] : MaximalInSl (@DualMember K _) := by
  intro A
  unfold DualMember
  rw [maximal A.transpose, Matrix.trace_transpose]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h B hb
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose (h _ hb).symm
  · intro h B hb
    have e := h B.transpose (by simpa using hb)
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose e.symm

lemma distinctFamilies :
    ¬ ∃ P Q : Mat K, Q * P = 1 ∧
      ∀ A, Member A → ∃ B, Member B ∧ P * B.transpose = A * P := by
  rintro ⟨P,Q,inv,h⟩
  obtain ⟨_,⟨a,b,c,d,rfl⟩,hx⟩ := h _ ⟨1,0,0,0,rfl⟩
  obtain ⟨_,⟨e,f,g,k,rfl⟩,hy⟩ := h _ ⟨0,0,0,1,rfl⟩
  have col (i j : Fin 5) (hj : j = 3 ∨ j = 4) :
      Q i 0 * P 0 j = (1 : Mat K) i j := by
    have x (r : Fin 5) := congrArg (fun M : Mat K => M r j) hx
    have x0 := x 0
    have x1 := x 1
    have x2 := x 2
    have y := congrArg (fun M : Mat K => M 0 j) hy
    have v := congrArg (fun M : Mat K => M i j) inv
    rcases hj with rfl | rfl <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, first] at x0 x1 x2 y <;>
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, ← x0, ← x1, ← x2, ← y] using v
  have u := col 3 3 (.inl rfl)
  have v := col 3 4 (.inr rfl)
  have w := col 4 4 (.inr rfl)
  norm_num [Matrix.one_apply] at u v w
  rcases mul_eq_zero.mp v with hv | hv
  · simp [hv] at u
  · simp [hv] at w

end Centralizer486843

open Centralizer486843

theorem OMA.solution : type_of% @OMA.S_mo_486843.main := by
  intro K _ _
  refine ⟨?_,?_,maximal,dual,distinctFamilies⟩
  · let f : Fin 5 → Fin 5 := ![0,2,3,4,1]
    have l : Function.LeftInverse f order5 := by
      intro i
      fin_cases i <;> rfl
    have r : Function.RightInverse f order5 := by
      intro i
      fin_cases i <;> rfl
    exact ⟨l.injective,r.surjective⟩
  · intro a b c d
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
