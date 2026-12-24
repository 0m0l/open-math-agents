import OMAStatements.S_mo_379013

/-!
Source: https://mathoverflow.net/questions/379013
Credit: @Kay0k1

Finite transverse intersection model for an involution: the signed count differs from the fixed-point count by twice the signed free-orbit count, recovering the virtual two-element orbit coefficient. No general RO-graded construction.
-/

open OMA.S_mo_379013

theorem OMA.solution : type_of% @OMA.S_mo_379013.main := by
  intro X ft de τ s r ht hs hr
  have e : (∑ x, r (τ x) * s x) = ∑ x, r x * s x := by
    calc
      _ = ∑ x, r (τ x) * s (τ x) := by simp only [hs]
      _ = _ := Equiv.sum_comp (show X ≃ X from ⟨τ, τ, ht, ht⟩) (fun x => r x * s x)
  rw [two_mul]
  nth_rw 2 [← e]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← add_mul, hr]
  split <;> ring
