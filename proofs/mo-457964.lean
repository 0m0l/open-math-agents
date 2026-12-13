import OMAStatements.S_mo_457964
import Mathlib

open OMA.S_mo_457964 in
theorem OMA.solution : type_of% @OMA.S_mo_457964.main := by
  intro k G ι _ _ _ _ p _ _ _ e hc hidem _ horth hsum
  have hfc : ∀ f : MonoidAlgebra k G, ∀ x : MonoidAlgebra k G,
      fourierCoordinate f x = f * x := by
    intro f x
    unfold fourierCoordinate
    rw [← Finsupp.sum_mul, MonoidAlgebra.sum_coeff_single]
  refine ⟨{ toFun := fun f i => ⟨f * e i, by rw [mul_assoc, hidem i]⟩
            invFun := fun v => ∑ i, (v i).val
            left_inv := ?_
            right_inv := ?_ }, ?_, ?_, ?_⟩
  · intro f
    simp only
    rw [← Finset.mul_sum, hsum, mul_one]
  · intro v
    funext i
    apply Subtype.ext
    simp only
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · exact (v i).property
    · intro j _ hji
      rw [← (v j).property, mul_assoc, horth j i hji, mul_zero]
    · exact (absurd (Finset.mem_univ i) ·)
  · intro f i
    rw [hfc]
    rfl
  · intro v
    rfl
  · intro f g i
    show f * g * e i = f * e i * (g * e i)
    rw [mul_assoc f (e i), ← mul_assoc (e i) g (e i), hc i g, mul_assoc f, mul_assoc g, hidem i]
