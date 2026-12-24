import OMAStatements.S_mo_218385
import Mathlib

-- Problem: mo-218385
-- Upstream: https://mathoverflow.net/questions/218385
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_218385

theorem OMA.solution : type_of% @OMA.S_mo_218385.main := by
  intro A B C _ _ _ _ _ _ τA τB τC f g hf hg comm h1 prod posA _
  have liftU : ∀ y, IsTraceZeroUnitary τB y → IsTraceZeroUnitary τC (g y) := by
    rintro y ⟨hl, hr, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hg, ← map_mul, hl, map_one]
    · rw [← hg, ← map_mul, hr, map_one]
    · simpa only [map_one, one_mul, h1, ht, mul_zero] using prod 1 y
  have normEq (y : B) (a : A) (b : B) :
      l2Norm τC ((f a * g b) * g y - g y * (f a * g b)) =
        l2Norm τA a * l2Norm τB (b * y - y * b) := by
    have eq : (f a * g b) * g y - g y * (f a * g b) =
        f a * g (b * y - y * b) := by
      rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc,
        ← comm a y, mul_assoc, mul_assoc]
    rw [eq]
    generalize b * y - y * b = d
    unfold l2Norm
    rw [star_mul, ← hf, ← hg, ← mul_assoc, mul_assoc (g (star d)),
      ← map_mul f, ← comm, mul_assoc, ← map_mul g, prod, Complex.mul_re,
      (posA a).2, zero_mul, sub_zero, Real.sqrt_mul (posA a).1]
  refine ⟨fun y hy => ⟨liftU y hy, fun a => comm a y, normEq y⟩, ?_⟩
  intro gamma n a b ε hε
  let K := (∑ i, l2Norm τA (a i)) + 1
  have hn (i : Fin n) : 0 ≤ l2Norm τA (a i) := Real.sqrt_nonneg _
  have hK : 0 < K := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hn i) one_pos
  obtain ⟨y, hy, small⟩ := gamma n b (ε / K) (div_pos hε hK)
  refine ⟨g y, liftU y hy, ?_⟩
  apply lt_of_le_of_lt _ ((lt_div_iff₀' hK).mp small)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [normEq]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (Finset.single_le_sum (fun j _ => hn j) hi).trans (le_add_of_nonneg_right zero_le_one)
