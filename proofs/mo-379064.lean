import OMAStatements.S_mo_379064

open OMA.S_mo_379064 Complex

namespace Kauffman
noncomputable section

def U : Bend := fun p => if p.1 = p.2 then 0 else if p.1 then 1 else -I
def A : Bend := fun p => if p.1 = p.2 then 0 else if p.1 then I else 1

def C (x y : ℂ) : Crossing := x • (1 : Crossing) + y • cupCap U A

abbrev T := Matrix Triple Triple ℂ

lemma leftRow (x y : ℂ) (M : T) (a b c : Bool) (d : Triple) :
    (onLeft (C x y) * M) (a,b,c) d =
    x * M (a,b,c) d + y * U (a,b) * (M (false,true,c) d + I * M (true,false,c) d) := by
  cases a <;> cases b <;> cases c <;>
    simp [Matrix.mul_apply, Triple, Fintype.sum_prod_type, Fintype.sum_bool,
      onLeft, C, Matrix.one_apply, cupCap, U, A] <;> ring_nf <;> simp [I_sq]

lemma rightRow (x y : ℂ) (M : T) (a b c : Bool) (d : Triple) :
    (onRight (C x y) * M) (a,b,c) d =
    x * M (a,b,c) d + y * U (b,c) * (M (a,false,true) d + I * M (a,true,false) d) := by
  cases a <;> cases b <;> cases c <;>
    simp [Matrix.mul_apply, Triple, Fintype.sum_prod_type, Fintype.sum_bool,
      onRight, C, Matrix.one_apply, cupCap, U, A] <;> ring_nf <;> simp [I_sq]

set_option maxHeartbeats 1000000 in
lemma braid (x : ℂ) :
    onLeft (C x (I*x)) * onRight (C x (I*x)) * onLeft (C x (I*x)) =
    onRight (C x (I*x)) * onLeft (C x (I*x)) * onRight (C x (I*x)) := by
  suffices h : ∀ M : T, onLeft (C x (I*x)) * (onRight (C x (I*x)) * (onLeft (C x (I*x)) * M)) =
      onRight (C x (I*x)) * (onLeft (C x (I*x)) * (onRight (C x (I*x)) * M)) by
    simpa [mul_assoc] using h 1
  intro M
  ext ⟨a,b,c⟩ d : 1
  cases a <;> cases b <;> cases c <;>
    simp [leftRow, rightRow, U] <;> ring_nf <;>
    simp [show I ^ 5 = I by rw [pow_succ, I_pow_four, one_mul],
      show I ^ 6 = -1 by rw [show 6 = 4 + 2 by rfl, pow_add, I_pow_four, I_sq, one_mul],
      show I ^ 7 = -I by rw [show 7 = 4 + 3 by rfl, pow_add, I_pow_four, I_pow_three, one_mul],
      I_sq, I_pow_three, I_pow_four] <;> ring

lemma slide (x y : ℂ) : capLeft A (C x y) = capRight A (C y x) := by
  ext d ⟨a,b,c⟩ : 1
  cases d <;> cases a <;> cases b <;> cases c <;>
    simp [capLeft, capRight, Fintype.sum_bool, C, Matrix.one_apply, cupCap, U, A] <;>
    ring_nf <;> simp [I_sq, I_pow_three] <;> ring

lemma curls (x y : ℂ) :
    curlLeft U A (C x y) = y • (1 : Matrix Bool Bool ℂ) ∧
    curlRight U A (C x y) = y • (1 : Matrix Bool Bool ℂ) := by
  constructor <;> ext a b : 1 <;> cases a <;> cases b <;>
    simp [curlLeft, curlRight, Fintype.sum_bool, C, Matrix.one_apply, cupCap, U, A] <;>
    ring_nf <;> simp [I_sq, I_pow_three, I_pow_four] <;> ring

lemma invC (x y : ℂ) (h : x*y = 1) (k : x^2 + y^2 = 0) : C x y * C y x = 1 := by
  have he : cupCap U A * cupCap U A = 0 := by
    ext a b : 1
    simp [Matrix.mul_apply, Pair, Fintype.sum_prod_type, Fintype.sum_bool, cupCap, U, A]
    intro _ _
    split_ifs <;> ring
  unfold C
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    he, smul_zero, add_zero, smul_smul, h, one_smul]
  rw [add_assoc, ← add_smul, ← sq, ← sq, add_comm (y^2), k, mul_comm y x, h, one_smul, zero_smul, add_zero]

end
end Kauffman

open Kauffman

theorem OMA.solution : type_of% @OMA.S_mo_379064.main := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-I) zero_lt_two
  let y := I*x
  have h : x*y = 1 := by
    calc
      _ = I*x^2 := by unfold y; ring
      _ = 1 := by simp [hx]
  have k : x^2 + y^2 = 0 := by simp [y, mul_pow, I_sq]
  have hy : y ≠ 0 := right_ne_zero_of_mul_eq_one h
  have hi : y⁻¹ = x := (eq_inv_of_mul_eq_one_left h).symm
  have hz : y+x ≠ 0 := by
    intro e
    have q : (y+x)^2 = 2 := by
      linear_combination k + 2*h
    rw [e] at q
    norm_num at q
  refine ⟨y+x, y, 0, U, A, C x y, C y x, hz, hy, ?_, ?_, ?_, slide x y, slide y x,
    (curls x y).1, (curls x y).2, ?_, ?_, invC x y h k,
    invC y x (mul_comm y x |>.trans h) (add_comm _ _ |>.trans k), braid x, ?_, ?_, ?_⟩
  · rw [hi, div_self hz, sub_self]
  · ext a b : 1
    cases a <;> cases b <;> simp [snakeLeft, Fintype.sum_bool, Matrix.one_apply, U, A]
  · ext a b : 1
    cases a <;> cases b <;> simp [snakeRight, Fintype.sum_bool, Matrix.one_apply, U, A]
  · rw [hi]
    exact (curls y x).1
  · rw [hi]
    exact (curls y x).2
  · unfold C
    rw [add_smul, smul_add, smul_add]
    abel
  · simp [loop, Pair, Fintype.sum_prod_type, Fintype.sum_bool, A, U]
  · intro a ha
    have e := congrArg (fun M : Crossing => M (true,false) (false,true)) ha
    simp [C, Matrix.one_apply, cupCap, U, A, hy] at e
