import FormalConjectures.OEIS.«2407»

/-!
# Cuban primes via a rough-number sieve and a parity estimate

Sieve each value f(k) = 3k(k+1)+1 at its own cube root. A survivor has at
most two prime factors with multiplicity. Thus the Liouville weight is
negative for a prime and positive for a surviving composite, including a
square. The two estimates below are hypotheses, not unconditional bounds.
-/

namespace OMA.R_OeisA2407_conjecture_R3

/-- Arbitrarily late dyadic blocks contain a survivor of the sieve. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ B ≥ N, ∃ k ∈ Finset.Ico B (2 * B),
    3 * k * (k + 1) + 1 < (3 * k * (k + 1) + 1).minFac ^ 3

/-- The signed sum on the sifted set is eventually nonpositive.
This estimate alone allows empty blocks. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ B ≥ N,
    (∑ k ∈ (Finset.Ico B (2 * B)).filter (fun k =>
      3 * k * (k + 1) + 1 < (3 * k * (k + 1) + 1).minFac ^ 3),
      (-1 : ℤ) ^ (3 * k * (k + 1) + 1).primeFactorsList.length) ≤ 0

lemma composite_weight {m : ℕ} (hm : 1 < m) (hs : m < m.minFac ^ 3)
    (hc : ¬ m.Prime) : 0 < (-1 : ℤ) ^ m.primeFactorsList.length := by
  have prod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  have bound := List.pow_card_le_prod m.primeFactorsList m.minFac fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
  rw [prod] at bound
  have short : m.primeFactorsList.length < 3 := by
    by_contra! h
    exact hs.not_ge ((Nat.pow_le_pow_right (Nat.minFac_pos m) h).trans bound)
  match e : m.primeFactorsList with
  | [] => norm_num
  | [p] =>
    have hp := Nat.prime_of_mem_primeFactorsList (n := m) (p := p) (by simp [e])
    simp [e] at prod
    exact (hc (prod ▸ hp)).elim
  | [_, _] => norm_num
  | _ :: _ :: _ :: _ =>
    simp [e] at short
    omega

theorem main : H1 → H2 → type_of% @OeisA2407.conjecture := by
  intro supply parity
  obtain ⟨N, estimate⟩ := parity
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨B, hB, j, hj, hj'⟩ := supply (max N (M + 1))
  obtain ⟨hN, hM⟩ := max_le_iff.mp hB
  by_contra none
  apply (estimate B hN).not_gt
  apply Finset.sum_pos _ ⟨j, Finset.mem_filter.mpr ⟨hj, hj'⟩⟩
  intro k hk
  obtain ⟨hblock, hs⟩ := Finset.mem_filter.mp hk
  have hbk := (Finset.mem_Ico.mp hblock).1
  have hk0 : 0 < k := by omega
  have large : M < 3 * k * (k + 1) + 1 := by nlinarith
  apply composite_weight (by nlinarith) hs
  intro prime
  exact none ⟨_, ⟨prime, k, hk0, by ring⟩, large⟩

end OMA.R_OeisA2407_conjecture_R3
