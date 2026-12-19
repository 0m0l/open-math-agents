import OMAStatements.S_mo_203915
import Mathlib

private lemma tele (p : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R] [CharP R p] (f : R)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, f ^ (p ^ i)) ^ p - ∑ i ∈ Finset.range n, f ^ (p ^ i) =
      f ^ (p ^ n) - f := by
  induction n with
  | zero => simp [zero_pow hp.out.ne_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_pow_char, ← pow_mul, ← pow_succ]
    linear_combination ih

theorem OMA.solution : type_of% @OMA.S_mo_203915.main := by
  intro p _ R _ _ t n x
  intro f S
  have hT := tele p f n
  have hfp : f ^ (p ^ n) = x ^ (3 * p ^ n) + t ^ (p ^ n) * x ^ (p ^ n) := by
    simp only [f]
    rw [add_pow_char_pow, mul_pow, pow_mul]
  refine ⟨fun y hy => ?_, fun Y hY => ?_⟩
  · rw [add_pow_char, ← hfp]
    linear_combination hy + hT
  · rw [sub_pow_char, ← hfp] at *
    linear_combination hY - hT
