import OMAStatements.S_mo_279937
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279937.main := by
  intro A _ _ e f p q he hf hp hq hee hff hfe hpe hpf hqe hqf hqp D
  constructor
  · show star (e*p + f*q) = e*p + f*q
    rw [star_add, star_mul, star_mul, he, hf, hp, hq, hpe, hqf]
  · show (e*p + f*q)^2 = p^2 + q^2
    have h1 : (e*p)*(e*p) = p*p := by
      rw [mul_assoc, ← mul_assoc p, hpe, mul_assoc e p, ← mul_assoc, hee, one_mul]
    have h2 : (f*q)*(f*q) = q*q := by
      rw [mul_assoc, ← mul_assoc q, hqf, mul_assoc f q, ← mul_assoc, hff, one_mul]
    have h3 : (e*p)*(f*q) = (e*f)*(p*q) := by
      rw [mul_assoc, ← mul_assoc p, hpf, mul_assoc f p, ← mul_assoc]
    have h4 : (f*q)*(e*p) = -((e*f)*(p*q)) := by
      rw [mul_assoc, ← mul_assoc q, hqe, mul_assoc e q, ← mul_assoc, hfe, hqp, neg_mul]
    rw [sq, sq, sq, add_mul, mul_add, mul_add, h1, h2, h3, h4]
    abel
