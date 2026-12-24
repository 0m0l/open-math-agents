import OMAReductions.R_oeis_a004277_R1

-- Credit: @teamwong111
namespace OMA.R_oeis_a004277_R1_H2_R1

open OMA.S_oeis_a004277

/-- The finite range admits explicit consecutive-prime witnesses. -/
def H1 : Prop := ∀ k : ℕ, 100 < k → Even k → k ≤ 600 → ∃ n : ℕ, primeGap n = k

/-- For any finite sieve bound there are arbitrarily large prime left endpoints with
composite interior and no small prime factor at the right endpoint. -/
def H2 : Prop := ∀ k : ℕ, Even k → ∀ B L : ℕ, ∃ p : ℕ, L < p ∧ Nat.Prime p ∧
  (∀ i : ℕ, 0 < i → i < k → ¬ Nat.Prime (p + i)) ∧
  (∀ q ≤ B, Nat.Prime q → ¬ q ∣ p + k)

/-- For each remaining length, some sieve depth puts the least surviving candidate's
right endpoint below the square of the next untested integer. Only proper factors
are excluded, so a single genuine prime pair survives every depth. -/
def H3 : Prop := ∀ k : ℕ, 600 < k → Even k → ∃ B : ℕ,
  sInf {p : ℕ | Nat.Prime p ∧
    (∀ i : ℕ, 0 < i → i < k → ¬ Nat.Prime (p + i)) ∧
    (∀ q : ℕ, Nat.Prime q → q ∣ p + k → q < p + k → B < q)} + k < (B + 1)^2

lemma gap_from_endpoints {p k : ℕ} (hk : 0 < k) (hp : Nat.Prime p)
    (hq : Nat.Prime (p + k)) (hi : ∀ i : ℕ, 0 < i → i < k → ¬ Nat.Prime (p + i)) :
    ∃ n, primeGap n = k := by
  have hleast : IsLeast {t : ℕ | Nat.Prime t ∧ p + 1 ≤ t} (p + k) := by
    refine ⟨⟨hq, by omega⟩, ?_⟩
    intro t ht
    by_contra! ht'
    obtain ⟨hprime, hlt⟩ := ht
    exact hi (t - p) (by omega) (by omega) (by simpa [Nat.add_sub_of_le (by omega : p ≤ t)] using hprime)
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  rw [primeGap, Nat.nth_count hp, ← Nat.count_succ_eq_succ_count hp, Nat.nth_count_eq_sInf,
    hleast.csInf_eq, Nat.add_sub_cancel_left]

/-- Conversely, one pair of consecutive prime endpoints supplies the square bound.
The reduction therefore requires only one occurrence of each gap length. -/
lemma bound_from_endpoints {p k : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime (p + k))
    (hi : ∀ i : ℕ, 0 < i → i < k → ¬ Nat.Prime (p + i)) :
    ∃ B : ℕ, sInf {a : ℕ | Nat.Prime a ∧
      (∀ i : ℕ, 0 < i → i < k → ¬ Nat.Prime (a + i)) ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ a + k → q < a + k → B < q)} + k < (B + 1)^2 := by
  refine ⟨p + k, ?_⟩
  have hm : p ∈ {a : ℕ | Nat.Prime a ∧
      (∀ i : ℕ, 0 < i → i < k → ¬ Nat.Prime (a + i)) ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ a + k → q < a + k → p + k < q)} := by
    refine ⟨hp, hi, fun q hq' hd hlt => ?_⟩
    exact False.elim (hlt.ne ((Nat.prime_dvd_prime_iff_eq hq' hq).mp hd))
  exact (Nat.add_le_add_right (Nat.sInf_le hm) k).trans_lt (by nlinarith)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a004277_R1.H2 := by
  intro hfinite hsieve hbound k hk he
  by_cases hsmall : k ≤ 600
  · exact hfinite k hk he hsmall
  obtain ⟨B, hB⟩ := hbound k (by omega) he
  let S := {p : ℕ | Nat.Prime p ∧
    (∀ i : ℕ, 0 < i → i < k → ¬ Nat.Prime (p + i)) ∧
    (∀ q : ℕ, Nat.Prime q → q ∣ p + k → q < p + k → B < q)}
  obtain ⟨a, _, ha, hi, hr⟩ := hsieve k he B 0
  have hS : S.Nonempty := ⟨a, ha, hi, fun q hq hd _ => lt_of_not_ge (fun h => hr q h hq hd)⟩
  obtain ⟨hp, hI, hR⟩ := Nat.sInf_mem hS
  apply gap_from_endpoints (p := sInf S) (by omega) hp _ hI
  by_contra hc
  let m := sInf S + k
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hlow := hR m.minFac (Nat.minFac_prime (by omega : m ≠ 1)) (Nat.minFac_dvd m)
    ((Nat.not_prime_iff_minFac_lt hm).mp hc)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  change m < (B + 1)^2 at hB
  exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_left (by omega : B+1 ≤ m.minFac) 2) hsq)) hB

end OMA.R_oeis_a004277_R1_H2_R1
