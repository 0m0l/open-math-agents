import OMAReductions.R_oeis_a212294_R1

/-!
# Step `oeis-a212294.R1.H1`

The seven twin primes `{3, 5, 7, 11, 13, 17, 19}` have subset sums covering every integer in
`[10, 65]`.
-/

namespace A212294R1H1Proof

open OMA.S_oeis_a212294

private def T : Finset ℕ := {3, 5, 7, 11, 13, 17, 19}

private lemma all_twin : ∀ p ∈ T, isTwinPrime p := by
  unfold T isTwinPrime
  decide

set_option maxRecDepth 65536 in
private lemma covers :
    ∀ k : Fin 66, 10 ≤ k.val →
      k.val ∈ T.powerset.image (fun s => ∑ p ∈ s, p) := by
  decide

end A212294R1H1Proof

theorem OMA.solution : OMA.R_oeis_a212294_R1.H1 := by
  intro n hlo hhi
  have hmem := A212294R1H1Proof.covers ⟨n, Nat.lt_succ_of_le hhi⟩ hlo
  obtain ⟨s, hs, hsum⟩ := Finset.mem_image.mp hmem
  have hsub : s ⊆ A212294R1H1Proof.T := Finset.mem_powerset.mp hs
  exact ⟨s, fun p hp => A212294R1H1Proof.all_twin p (hsub hp), hsum⟩
