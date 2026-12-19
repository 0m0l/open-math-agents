import OMAStatements.S_arxiv_2609_27761
import Mathlib

open OMA.S_arxiv_2609_27761

private lemma movInv {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ) (X : Square n) (Y : Square m) (e : T * X = Y * T) (hx : IsUnit X.det) (hy : IsUnit Y.det) : T * X⁻¹ = Y⁻¹ * T := by
  calc
    T * X⁻¹ = (Y⁻¹ * Y) * (T * X⁻¹) := by rw [Matrix.nonsing_inv_mul Y hy, Matrix.one_mul]
    _ = Y⁻¹ * ((Y * T) * X⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Y⁻¹ * T := by rw [← e, Matrix.mul_assoc, Matrix.mul_nonsing_inv X hx, Matrix.mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761.main := by
  intro m n h A B A' B' T a b hm hm' hf hf'
  let P := fun (X : Square n) (Y : Square m) => T * X = Y * T
  have add {X Y U V} (i : P X Y) (j : P U V) : P (X+U) (Y+V) := by simpa only [P, Matrix.mul_add, Matrix.add_mul, i, j] using (show T * X + T * U = Y * T + V * T from congrArg₂ (·+·) i j)
  have sub {X Y U V} (i : P X Y) (j : P U V) : P (X-U) (Y-V) := by simpa only [P, Matrix.mul_sub, Matrix.sub_mul] using congrArg₂ (·-·) i j
  have mul {X Y U V} (i : P X Y) (j : P U V) : P (X*U) (Y*V) := by
    change T * (X * U) = (Y * V) * T
    rw [← Matrix.mul_assoc, i, Matrix.mul_assoc, j, Matrix.mul_assoc]
  have sm (r : ℝ) {X Y} (i : P X Y) : P (r • X) (r • Y) := by simpa only [P, Matrix.mul_smul, Matrix.smul_mul] using congrArg (r • ·) i
  have one : P 1 1 := by simp [P]
  have L : P (midpointLeft h A B) (midpointLeft h A' B') := add (sub one (sm _ b)) (sm _ (mul b (add a b)))
  have M : P (OMA.S_arxiv_2609_27761.midpoint h A B) (OMA.S_arxiv_2609_27761.midpoint h A' B') := mul (movInv T _ _ L hm hm') (add (add one (sm _ a)) (sm _ (mul a (add a b))))
  have F : P (finalLeft h A B) (finalLeft h A' B') := add (sub one (sm _ b)) (sm _ (mul b (add a b)))
  exact mul (movInv T _ _ F hf hf') (add (add (add one (sm _ a)) (sm _ (mul a (add a b)))) (sm _ (mul (mul (sub a b) (add a b)) M)))
