import OMAReductions.R_oeis_a077402_R1

/-!
# Step `oeis-a077402.R1.H1`

Direct kernel evaluation of the first `51` base-3 Reverse-and-Add iterates starting at `103`.
-/

namespace A077402R1H1Proof

set_option maxRecDepth 65536 in
private lemma check_51 :
    ∀ i : Fin 51,
      ¬ OMA.S_oeis_a077402.isPalBase3
        (Nat.iterate OMA.S_oeis_a077402.revAdd3 i.val 103) := by
  unfold OMA.S_oeis_a077402.isPalBase3
  decide

end A077402R1H1Proof

theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 := by
  intro k hk
  exact A077402R1H1Proof.check_51 ⟨k, Nat.lt_succ_of_le hk⟩
