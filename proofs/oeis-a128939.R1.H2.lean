import OMAReductions.R_oeis_a128939_R1

-- Step oeis-a128939.R1.H2: the optimality half of the merged root proof proofs/oeis-a128939.lean
-- (credit to its authors as stated in its header), reworked to prove only the upper bound.
/-!
# Upper bound for OEIS A128939: largest product of partition parts congruent to 1 mod 3

Every product of parts `p % 3 = 1` summing to `n` is at most `prediction n`, by induction
on the list of parts from `p * prediction m ≤ prediction (p + m)`. That inequality is checked
directly for `p ∈ {1, 4, 7}` and reduced from `p` to `p - 6` for larger `p`. All the needed
inequalities between values of `prediction` follow from the recursion
`prediction (n + 4) = 4 * prediction n` for `4 ≤ n` plus a finite check below `8`.
-/

namespace OMA.S_oeis_a128939.Proof

open OMA.S_oeis_a128939

private lemma rec4 {n : ℕ} (h : 4 ≤ n) : prediction (n + 4) = 4 * prediction n := by
  obtain ⟨q, hq⟩ : ∃ q, n / 4 = q + 1 := ⟨n / 4 - 1, by omega⟩
  simp +arith [prediction, hq, Nat.pow_succ, show ¬ n < 4 by omega]

private lemma gen (c k : ℕ) (hb : ∀ n < 8, c * prediction n ≤ prediction (k + n)) (n : ℕ) :
    c * prediction n ≤ prediction (k + n) :=
  Nat.strongRecOn n fun n ih => if h : n < 8 then hb n h else by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [rec4 (by omega), ← Nat.add_assoc, rec4 (by omega), Nat.mul_left_comm]
    exact Nat.mul_le_mul_left 4 (ih n (by omega))

private lemma step_mul (p : ℕ) : p % 3 = 1 → ∀ m, p * prediction m ≤ prediction (p + m) :=
  Nat.strongRecOn p fun p ih hp m => by
    if h : p < 8 then
      rcases (by omega : p = 1 ∨ p = 4 ∨ p = 7) with rfl | rfl | rfl <;> exact gen _ _ (by decide) m
    else
      have h1 := Nat.mul_le_mul_right (prediction m) (show p ≤ 4 * (p - 6) by omega)
      have h2 := ih (p - 6) (by omega) (by omega) m
      have h3 := gen 4 6 (by decide) (p - 6 + m)
      rw [Nat.mul_assoc] at h1
      rw [show 6 + (p - 6 + m) = p + m by omega] at h3
      omega

end OMA.S_oeis_a128939.Proof

theorem OMA.solution : OMA.R_oeis_a128939_R1.H2 := by
  rintro n - v ⟨parts, hparts, rfl, rfl⟩
  induction parts with
  | nil => decide
  | cons p ps ih =>
    simp at *
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ih hparts.2))
      (OMA.S_oeis_a128939.Proof.step_mul _ hparts.1 _)
