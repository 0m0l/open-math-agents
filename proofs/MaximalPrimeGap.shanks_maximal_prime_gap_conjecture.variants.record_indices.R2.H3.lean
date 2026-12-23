import OMAReductions.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R2

/-!
# Cofinality of maximal prime gap record indices

For any threshold `M`, the consecutive integers `(M + 2)! + 2, ..., (M + 2)! + (M + 2)` are
all composite, forcing a prime gap strictly larger than `M`. Given any prefix bound `N`, the
least index `n` whose prime gap exceeds the maximum gap on `0, ..., N` satisfies `N < n` and
`IsMaximalPrimeGapIndex n`.

Credit: @bigdegenenergy (parent reduction R2).
-/

namespace MaximalPrimeGapR2H3

private theorem primeGap_unbounded (M : ℕ) : ∃ n, M < primeGap n := by
  let B := (M + 2).factorial
  have hB : 0 < B := Nat.factorial_pos _
  have hcomp (q : ℕ) (hq₁ : B + 2 ≤ q) (hq₂ : q ≤ B + (M + 2)) : ¬ Nat.Prime q := by
    intro hq
    let d := q - B
    have hd₁ : 2 ≤ d := by dsimp [d]; omega
    have hd₂ : d ≤ M + 2 := by dsimp [d]; omega
    have hq' : B + d = q := by dsimp [d]; omega
    have hdiv : d ∣ q :=
      hq' ▸ dvd_add (Nat.dvd_factorial (by omega) hd₂) (dvd_refl d)
    rcases hq.eq_one_or_self_of_dvd d hdiv with hd | hd <;> omega
  have hex : ∃ n, B + 2 ≤ Nat.nth Nat.Prime n :=
    ⟨_, Nat.le_nth_count Nat.infinite_setOfPred_prime _⟩
  have hmin := Nat.find_spec hex
  cases hj : Nat.find hex with
  | zero =>
      rw [hj, Nat.nth_prime_zero_eq_two] at hmin
      omega
  | succ n =>
      rw [hj] at hmin
      have hlo : Nat.nth Nat.Prime n < B + 2 :=
        lt_of_not_ge (Nat.find_min hex (by rw [hj]; omega))
      have hhi : B + (M + 2) < Nat.nth Nat.Prime (n + 1) :=
        lt_of_not_ge (fun h => hcomp _ hmin h (Nat.prime_nth_prime _))
      exact ⟨n, by unfold primeGap; omega⟩

end MaximalPrimeGapR2H3

theorem OMA.solution :
    OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R2.H3 := by
  classical
  intro N
  let B := (Finset.range (N + 1)).sup primeGap
  have hex : ∃ n, B < primeGap n := MaximalPrimeGapR2H3.primeGap_unbounded B
  have hmin := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, ?_⟩
  · by_contra! h
    have hmem : Nat.find hex ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    exact hmin.not_ge (Finset.le_sup (f := primeGap) hmem)
  · intro m hm
    exact (le_of_not_gt (Nat.find_min hex hm)).trans_lt hmin
