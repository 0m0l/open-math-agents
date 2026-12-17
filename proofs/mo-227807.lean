import OMAStatements.S_mo_227807
import Mathlib.RingTheory.Adjoin.Basic

theorem OMA.solution : type_of% @OMA.S_mo_227807.main := by
  intro R M _ _ _ A hAcomm
  constructor
  · intro hmax x
    refine ⟨fun hx => ?_, fun hx a ha => hAcomm a ha x hx⟩
    let S : Set M := insert x (A : Set M)
    let B : Subalgebra R M := Algebra.adjoin R S
    have hScomm : ∀ u ∈ S, ∀ v ∈ S, u * v = v * u := by
      intro u hu v hv
      rcases hu with rfl | huA <;> rcases hv with rfl | hvA
      · rfl
      · exact (hx v hvA).symm
      · exact hx u huA
      · exact hAcomm u huA v hvA
    have hSB : ∀ u ∈ S, ∀ y ∈ B, u * y = y * u := by
      intro u hu y hy
      induction hy using Algebra.adjoin_induction with
      | mem v hv => exact hScomm u hu v hv
      | algebraMap r => exact (Algebra.commutes r u).symm
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
      | mul y₁ y₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
    have hBcomm : ∀ z ∈ B, ∀ y ∈ B, z * y = y * z := by
      intro z hz y hy
      induction hz using Algebra.adjoin_induction with
      | mem u hu => exact hSB u hu y hy
      | algebraMap r => exact Algebra.commutes r y
      | add z₁ z₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
      | mul z₁ z₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    have hAB : A ≤ B := fun a ha => Algebra.subset_adjoin (Or.inr ha)
    have hBA : B = A := hmax B hBcomm hAB
    rw [← hBA]
    exact Algebra.subset_adjoin (Or.inl rfl)
  · intro hcent B hBcomm hAB
    exact le_antisymm (fun b hb => (hcent b).mp fun a ha => hBcomm a (hAB ha) b hb) hAB
