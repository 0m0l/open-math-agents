import OMAStatements.S_mo_359530
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_359530.main := by
  intro R _ k l m e f g q h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have a : k*l*e = q*e*(k*l) := by
      rw [mul_assoc, h3, ← mul_assoc, h1]; simp only [mul_assoc]
    have b : k*l*(k*f) = q*(k*f)*(k*l) := by
      have : k*l*(k*f) = k*(k*(l*f)) := by
        have lk : ∀ x, l*(k*x) = k*(l*x) := fun x => by rw [← mul_assoc, ← h4, mul_assoc]
        rw [mul_assoc, lk]
      rw [this, h2]
      have c : k*(k*(q*f*l)) = q*(k*(k*(f*l))) := by
        have kq : ∀ x, k*(q*x) = q*(k*x) := fun x => by rw [← mul_assoc, h5, mul_assoc]
        rw [mul_assoc q, kq, kq]
      rw [c]
      have d : k*f*(k*l) = k*(k*(f*l)) := by
        have fk : ∀ x, f*(k*x) = k*(f*x) := fun x => by rw [← mul_assoc, ← h6, mul_assoc]
        rw [mul_assoc, fk]
      rw [mul_assoc q, d]
    rw [mul_add, b, a, mul_add q, add_mul, mul_assoc q e]
  · rw [mul_add, mul_assoc, add_assoc]
  · rw [neg_mul, neg_add_cancel]
  · rw [← mul_assoc, h8, one_mul]
  · rw [neg_mul, mul_neg, ← mul_assoc, h7, one_mul, add_neg_cancel]
