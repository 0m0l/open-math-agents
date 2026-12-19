import OMAReductions.R_oeis_a236374_R1

private def sums : List ℕ := [24, 56, 96, 120]

set_option maxRecDepth 16384 in
private theorem covered : ∀ i : Fin 69, ∃ k : Fin (32+i.val),
    0 < k.val ∧ 4*k.val.totient + (32+i.val-k.val).totient ∈ sums := by
  decide +kernel

private theorem qualifying {s : ℕ} (h : s ∈ sums) :
    8 ∣ s ∧ (2^(s/8-1)*(s/8).totient-1).Prime := by
  simp [sums] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    norm_num [show Nat.totient 3 = 2 by decide, show Nat.totient 7 = 6 by decide,
      show Nat.totient 12 = 4 by decide, show Nat.totient 15 = 8 by decide]

theorem OMA.solution : OMA.R_oeis_a236374_R1.H1 := by
  intro n hn hlo
  let i : Fin 69 := ⟨n-32, by omega⟩
  have heq : 32 + i.val = n := by dsimp [i]; omega
  obtain ⟨k, hk, hs⟩ := covered i
  exact ⟨k, hk, heq ▸ k.isLt, heq ▸ qualifying hs⟩
