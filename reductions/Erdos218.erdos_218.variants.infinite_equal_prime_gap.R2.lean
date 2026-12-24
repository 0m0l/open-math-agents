import FormalConjectures.ErdosProblems.«218»

/-!
# A counting reduction for equal consecutive prime gaps

On the block from X = 2^(m^4) to 2X, compare prime starts of short progressions
with prime starts followed by at least three further primes within distance 2m.
A start counted only by the first estimate gives the required consecutive triple.

The choice of powers comes from a heuristic. With primality of order 1/m^4,
m choices of step suggest X/m^11 progressions, while order m^3 choices of
three further offsets suggest X/m^13 four-prime clusters. The two hypotheses
use the intermediate threshold X/m^12.

Credit: @aptimass
-/

namespace OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R2

/-- A lower bound on the number of distinct starts of short prime progressions.
At scale X = 2^(m^4) all positive steps up to m are allowed. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ m ≥ M,
    let X : ℕ := 2 ^ (m ^ 4)
    X / m ^ 12 < ((Finset.Ico X (2 * X)).filter fun p =>
      p.Prime ∧ ∃ d ∈ Finset.Icc 1 m, (p + d).Prime ∧ (p + 2 * d).Prime).card

/-- An upper bound on the number of prime starts of intervals containing four
or more primes. This count allows arbitrary spacings for the four primes. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M,
    let X : ℕ := 2 ^ (m ^ 4)
    ((Finset.Ico X (2 * X)).filter fun p =>
      p.Prime ∧ 4 ≤ ((Finset.Icc p (p + 2 * m)).filter Nat.Prime).card).card ≤ X / m ^ 12

lemma next_prime {i b : ℕ} (hb : b.Prime) (hlt : Nat.nth Nat.Prime i < b)
    (hclear : ∀ q : ℕ, q.Prime → Nat.nth Nat.Prime i < q → q < b → False) :
    Nat.nth Nat.Prime (i + 1) = b := by
  apply le_antisymm
  · by_contra! h
    exact hlt.not_ge (Nat.le_nth_of_lt_nth_succ h hb)
  · by_contra! h
    exact hclear _ (Nat.prime_nth_prime _) ((Nat.nth_lt_nth
      Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self i)) h

lemma gap_of_three {p d m : ℕ} (hp : p.Prime) (hd : d ∈ Finset.Icc 1 m)
    (hq : (p + d).Prime) (hr : (p + 2 * d).Prime)
    (hfew : ((Finset.Icc p (p + 2 * m)).filter Nat.Prime).card < 4) :
    primeGap (Nat.count Nat.Prime p) = primeGap (Nat.count Nat.Prime p + 1) := by
  obtain ⟨hdpos, hdle⟩ := Finset.mem_Icc.mp hd
  let primes := (Finset.Icc p (p + 2 * m)).filter Nat.Prime
  have hsub : ({p, p + d, p + 2 * d} : Finset ℕ) ⊆ primes := by
    intro q h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by assumption⟩
  have hcard : ({p, p + d, p + 2 * d} : Finset ℕ).card = 3 := by
    have h₁ : p ≠ p + d := by omega
    have h₂ : p ≠ p + 2 * d := by omega
    have h₃ : p + d ≠ p + 2 * d := by omega
    exact Finset.card_triple_eq_three_iff.mpr ⟨h₁, h₂, h₃⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (show primes.card ≤ _ by
    rw [hcard]
    exact Nat.le_of_lt_succ hfew)
  have hloc {q : ℕ} (hprime : q.Prime) (hlo : p ≤ q) (hhi : q ≤ p + 2 * d) :
      q = p ∨ q = p + d ∨ q = p + 2 * d := by
    have hmem : q ∈ primes := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, by omega⟩, hprime⟩
    rwa [← heq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
  let i := Nat.count Nat.Prime p
  have hpidx : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have hqidx : Nat.nth Nat.Prime (i + 1) = p + d := by
    apply next_prime hq (by omega)
    intro q hprime hlo hhi
    have := hloc hprime (by omega) (by omega)
    omega
  have hridx : Nat.nth Nat.Prime (i + 1 + 1) = p + 2 * d := by
    apply next_prime hr (by omega)
    intro q hprime hlo hhi
    have := hloc hprime (by omega) (by omega)
    omega
  change Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i =
    Nat.nth Nat.Prime (i + 1 + 1) - Nat.nth Nat.Prime (i + 1)
  rw [hpidx, hqidx, hridx]
  omega

theorem main : H1 → H2 → type_of% @Erdos218.erdos_218.variants.infinite_equal_prime_gap := by
  intro hAP hCrowd
  obtain ⟨M, hupper⟩ := hCrowd
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨m, hm, hlower⟩ := hAP (max M (Nat.nth Nat.Prime N + 1))
  have hmM : M ≤ m := (le_max_left ..).trans hm
  have hmN : Nat.nth Nat.Prime N + 1 ≤ m := (le_max_right ..).trans hm
  have hlt := lt_of_le_of_lt (hupper m hmM) hlower
  obtain ⟨p, hpAP, hpCrowd⟩ := Finset.not_subset.mp (fun h => hlt.not_ge (Finset.card_le_card h))
  obtain ⟨hpRange, hp, d, hd, hq, hr⟩ := Finset.mem_filter.mp hpAP
  have hfew : ((Finset.Icc p (p + 2 * m)).filter Nat.Prime).card < 4 := by
    by_contra! h
    exact hpCrowd (Finset.mem_filter.mpr ⟨hpRange, hp, h⟩)
  refine ⟨Nat.count Nat.Prime p, gap_of_three hp hd hq hr hfew, ?_⟩
  apply (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
  rw [Nat.nth_count hp]
  have hscale : m ≤ m ^ 4 := Nat.le_self_pow (by decide) m
  exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_of_succ_le hmN) hscale)
    ((m ^ 4).lt_two_pow_self.le.trans (Finset.mem_Ico.mp hpRange).1)

end OMA.R_Erdos218_erdos_218_variants_infinite_equal_prime_gap_R2
