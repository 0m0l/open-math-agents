import OMAStatements.S_mo_212367
import Mathlib

namespace OMA_H_S
variable {R : Type} [CommRing R]
def f (a b y : R) (k l : ℕ) : R := 1 - a ^ k * b ^ l * y
lemma F (a b y : R) (i i' j j' : ℕ) : (1 - (a ^ i * b ^ i') * (a ^ j * b ^ j') * y) = f a b y (i+j) (i'+j') := by
  unfold f; rw [pow_add, pow_add]; ring
lemma T (a b y : R) (n t : ℕ) : OMA.S_mo_212367.symFactor n a b ((a*b)^t*y) = ∏ k ∈ Finset.range (n+1), f a b y (k+t) (n-k+t) := by
  unfold OMA.S_mo_212367.symFactor f
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [pow_add, pow_add, mul_pow]; ring
lemma T0 (a b y : R) (n : ℕ) : OMA.S_mo_212367.symFactor n a b y = ∏ k ∈ Finset.range (n+1), f a b y (k+0) (n-k+0) := by
  rw [← T, pow_zero, one_mul]
lemma T1 (a b y : R) (n : ℕ) : OMA.S_mo_212367.symFactor n a b (a*b*y) = ∏ k ∈ Finset.range (n+1), f a b y (k+1) (n-k+1) := by
  rw [← T, pow_one]
end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_212367.main := by
  intro R _ a b y
  unfold OMA.S_mo_212367.rsFactor
  simp only [OMA_H_S.F, OMA_H_S.T, OMA_H_S.T1]
  simp only [OMA_H_S.T0]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceAdd, Nat.reduceSub, one_mul]; ac_rfl)
