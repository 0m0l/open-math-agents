import OMAReductions.R_oeis_a394500_R1

namespace A394500Finite

private def primeAt (i : Fin 11) : ℕ :=
  [2, 5, 11, 19, 23, 29, 31, 41, 43, 59, 71].getD i.val 2

private def squareBaseAt (t : Fin 7) : ℕ :=
  [2, 3, 5, 7, 11, 13, 17].getD t.val 2

private theorem primeAt_prime : ∀ i, (primeAt i).Prime := by
  decide +kernel

private theorem squareBaseAt_gt_one : ∀ t, 1 < squareBaseAt t := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- For each n in the finite interval, n - p has a nontrivial square divisor. -/
private theorem covers : ∀ j : Fin 276, ∃ i : Fin 11, ∃ t : Fin 7,
    primeAt i < j.val + 25 ∧
    squareBaseAt t * squareBaseAt t ∣ j.val + 25 - primeAt i := by
  decide +kernel

end A394500Finite

theorem OMA.solution : OMA.R_oeis_a394500_R1.H1 := by
  intro n hn300 hn24
  let j : Fin 276 := ⟨n - 25, by omega⟩
  have hj : j.val + 25 = n := by dsimp [j]; omega
  obtain ⟨i, t, hlt, hdiv⟩ := A394500Finite.covers j
  rw [hj] at hlt hdiv
  have hp := A394500Finite.primeAt_prime i
  have hq := A394500Finite.squareBaseAt_gt_one t
  refine ⟨n - A394500Finite.primeAt i, A394500Finite.primeAt i, by omega, ?_, hp, by omega⟩
  intro hk
  exact (ne_of_gt hq) (Nat.isUnit_iff.mp (hk _ hdiv))
