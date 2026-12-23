import OMAStatements.S_mo_279122
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Finset.Lattice.Fold

theorem OMA.solution : type_of% @OMA.S_mo_279122.main := by
  intro X L _ A hmono hadd
  constructor
  · intro s hs
    have heq : A (⋃ U ∈ s, U) = s.sup A := by
      classical
      induction s using Finset.induction_on with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | @insert U t hUt ih =>
        by_cases ht : t.Nonempty
        · have hunion : (⋃ V ∈ insert U t, V) = U ∪ (⋃ V ∈ t, V) := by
            ext x
            simp
          rw [hunion, hadd, ih ht, Finset.sup_insert]
        · rw [Finset.not_nonempty_iff_eq_empty] at ht
          subst ht
          have hsing : (⋃ V ∈ insert U (∅ : Finset (Set X)), V) = U := by
            ext x; simp
          rw [hsing]
          simp
    exact ⟨heq, fun W hW => (hmono hW).trans_eq heq⟩
  · intro hpt 𝒥 I I' hI hI' ⟨F, hF⟩
    have hrem : ∀ (S : Finset X) (U : Set X), A U ≤ A (U \ (S : Set X)) := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro U
        simp
      | @insert p T hpT ih =>
        intro U
        have hstep : A U ≤ A (U \ {p}) := hpt U p
        have hstep2 : A (U \ {p}) ≤ A ((U \ {p}) \ (T : Set X)) := ih (U \ {p})
        have hset : (U \ {p}) \ (T : Set X) = U \ ((insert p T : Finset X) : Set X) := by
          ext x
          simp [and_comm, and_left_comm, and_assoc]
        rw [hset] at hstep2
        exact hstep.trans hstep2
    apply le_antisymm
    · exact sup_le (le_biSup A hI) (le_biSup A hI')
    · refine iSup₂_le fun J _ => ?_
      have hsub : J \ (F : Set X) ⊆ I ∪ I' := fun x hx => hF x hx.2
      calc
        A J ≤ A (J \ (F : Set X)) := hrem F J
        _ ≤ A (I ∪ I') := hmono hsub
        _ = A I ⊔ A I' := hadd I I'
