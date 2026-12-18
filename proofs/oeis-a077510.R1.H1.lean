import OMAReductions.R_oeis_a077510_R1

/-!
# Proof of oeis-a077510.R1.H1

For every `6 ≤ k ≤ 300`, the next prime `q > k` satisfies `q ≤ k + b(k)`, where
`b(k) ∈ {3, 4, 9, 14}` is a lower bound on `Nat.primeCounting k` obtained from
`Nat.monotone_primeCounting` evaluated at `6, 7, 23, 43`.
-/

private def primeLadder : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]

private def nextPrime (k : ℕ) : ℕ :=
  (primeLadder.find? (fun p => k < p)).getD 307

private def piLower (k : ℕ) : ℕ :=
  if 43 ≤ k then 14 else if 23 ≤ k then 9 else if 7 ≤ k then 4 else 3

private lemma all_ladder_prime : ∀ p ∈ primeLadder, p.Prime := by
  decide +kernel

private lemma nextPrime_mem (k : ℕ) : nextPrime k ∈ primeLadder := by
  unfold nextPrime
  cases h : primeLadder.find? (fun p => k < p) with
  | none => decide
  | some p => exact List.mem_of_find?_eq_some h

private lemma check_bounds : ∀ k : Fin 301, 5 < k.1 →
    k.1 < nextPrime k.1 ∧ nextPrime k.1 ≤ k.1 + piLower k.1 := by
  decide +kernel

private lemma pi_lower_le (k : ℕ) (hk : 5 < k) : piLower k ≤ Nat.primeCounting k := by
  unfold piLower
  split_ifs with h43 h23 h7
  · exact le_trans (by decide +kernel : 14 ≤ Nat.primeCounting 43) (Nat.monotone_primeCounting h43)
  · exact le_trans (by decide +kernel : 9 ≤ Nat.primeCounting 23) (Nat.monotone_primeCounting h23)
  · exact le_trans (by decide +kernel : 4 ≤ Nat.primeCounting 7) (Nat.monotone_primeCounting h7)
  · exact le_trans (by decide +kernel : 3 ≤ Nat.primeCounting 6) (Nat.monotone_primeCounting (by omega))

theorem OMA.solution : OMA.R_oeis_a077510_R1.H1 := by
  intro k hk300 hk5
  have h := check_bounds ⟨k, by omega⟩ hk5
  exact ⟨nextPrime k, all_ladder_prime _ (nextPrime_mem k), h.1, le_trans h.2 (Nat.add_le_add_left (pi_lower_le k hk5) k)⟩
