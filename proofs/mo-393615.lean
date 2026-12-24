import OMAStatements.S_mo_393615

open CategoryTheory Limits

-- Cantor: sending a set A of indices to the lift of (if i ∈ A then a else b), then into the index type
-- via Shrink, gives an injection from Set I into I, which Function.cantor_injective forbids.
theorem OMA.solution : type_of% @OMA.S_mo_393615.main := fun _ _ S _ ⟨a, b, hab⟩ _ => by
  classical
  refine Function.cantor_injective (fun A : Set (Σ i : Type _, i) => ⟨_, equivShrink _ (Pi.lift fun i => if i ∈ A then a else b)⟩) fun A B h => ?_
  ext i
  simp at h
  have := congrArg (· ≫ Pi.π _ i) h
  simp at this
  split_ifs at this <;> simp_all
