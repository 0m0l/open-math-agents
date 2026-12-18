import OMAReductions.R_oeis_a127329_R1
import Mathlib

/-!
# Cubic sieve for distinct prime summands of twice a prime

For each candidate lower summand `a < q`, discard the pair if either summand
has a prime factor at most the cube root of `2*q`. Each remaining summand is
prime or semiprime. The two estimates count semiprimes on opposite sides:
if at most half the pairs have a semiprime lower summand and strictly fewer
than half have a semiprime upper summand, at least one pair consists of primes.
The range through 1000 is certified by trial division.
-/
-- Credit: @nixhound

namespace OMA.R_oeis_a127329_R1_H1_R1

/-- Bound on the number of cubic-sifted pairs with a semiprime lower summand. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 6 = 1 → 1000 < q →
    let pairs := ((Finset.Ico 2 q).filter fun a => 2 * q < a.minFac ^ 3 ∧ 2 * q < (2 * q - a).minFac ^ 3)
    2 * (pairs.filter fun a => a.primeFactorsList.length = 2).card ≤ pairs.card

/-- Bound on the number of cubic-sifted pairs with a semiprime upper summand. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q % 6 = 1 → 1000 < q →
    let pairs := ((Finset.Ico 2 q).filter fun a => 2 * q < a.minFac ^ 3 ∧ 2 * q < (2 * q - a).minFac ^ 3)
    2 * (pairs.filter fun a => (2 * q - a).primeFactorsList.length = 2).card < pairs.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem midpoint_small {q : ℕ} (hq : q.Prime) (hr : q % 6 = 1) (hb : q ≤ 1000) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  let test (n : ℕ) : Bool :=
    decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun i => decide (i < 2 ∨ n % i ≠ 0))
  have spec (n : ℕ) : test n = true ↔ n.Prime := by
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Nat.lt_succ_iff]
    rw [Nat.prime_def_le_sqrt]
    refine and_congr_right (fun _ => ⟨?_, ?_⟩)
    · intro h d hd hs hdiv
      exact (h d hs).resolve_left (by omega) (Nat.mod_eq_zero_of_dvd hdiv)
    · intro h d hs
      by_cases hd : d < 2
      · exact Or.inl (by omega)
      · exact Or.inr fun hm => h d (by omega) hs (Nat.dvd_of_mod_eq_zero hm)
  let pair (n d : ℕ) := decide (0 < d ∧ d < n) && test (n - d) && test (n + d)
  let offsets := 4 :: (List.range 15).map (fun i => 6 * (i+1))
  let candidate (k : ℕ) := !test (6*k+1) || offsets.any (pair (6*k+1))
  have cert : (List.range 167).all candidate = true := by
    dsimp only [candidate, offsets, pair, test]
    decide +kernel
  have hk : q / 6 ∈ List.range 167 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp cert _ hk
  have he : 6 * (q / 6) + 1 = q := by omega
  simp only [candidate, he, (spec q).mpr hq, Bool.not_true, Bool.false_or] at h
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  simp only [pair, Bool.and_eq_true, decide_eq_true_eq, spec] at hd
  exact ⟨d, hd.1.1.1, hd.1.1.2, hd.1.2, hd.2⟩

theorem rough_prime_or_semiprime {n q : ℕ} (hn : 2 ≤ n) (hnq : n ≤ 2 * q)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → 2 * q < p ^ 3) :
    n.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a * b := by
  by_cases hp : n.Prime
  · exact Or.inl hp
  let a := n.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hdvd : a ∣ n := Nat.minFac_dvd n
  let b := n / a
  have hab : a * b = n := Nat.mul_div_cancel' hdvd
  have hb : 2 ≤ b := ha.two_le.trans (Nat.minFac_le_div (by omega) hp)
  refine Or.inr ⟨a, b, ha, ?_, hab.symm⟩
  by_contra hbprime
  have hbn : b ∣ n := hab ▸ dvd_mul_left b a
  have hc : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hac : a ≤ b.minFac := Nat.minFac_le_of_dvd hc.two_le ((Nat.minFac_dvd b).trans hbn)
  have hb2 := Nat.minFac_sq_le_self (by omega : 0 < b) hbprime
  have bound : a ^ 3 ≤ n := calc
    a ^ 3 = a * a ^ 2 := by ring
    _ ≤ a * b := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hac 2).trans hb2)
    _ = n := hab
  exact (rough a ha hdvd).not_ge (bound.trans hnq)

theorem rough_prime_or_two_factors {n q : ℕ} (hn : 2 ≤ n) (hnq : n ≤ 2 * q)
    (rough : 2 * q < n.minFac ^ 3) : n.Prime ∨ n.primeFactorsList.length = 2 := by
  obtain hp | ⟨a, b, ha, hb, rfl⟩ := rough_prime_or_semiprime hn hnq fun p hp hdvd =>
    lt_of_lt_of_le rough (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hdvd) 3)
  · exact Or.inl hp
  · right
    rw [(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq,
      List.length_append, Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb]
    rfl

theorem main : H1 → H2 → OMA.R_oeis_a127329_R1.H1 := by
  intro lower upper q hq _ hr
  by_cases small : q ≤ 1000
  · exact midpoint_small hq hr small
  have large : 1000 < q := by omega
  let pairs := ((Finset.Ico 2 q).filter fun a => 2 * q < a.minFac ^ 3 ∧ 2 * q < (2 * q - a).minFac ^ 3)
  let lo := pairs.filter fun a => a.primeFactorsList.length = 2
  let hi := pairs.filter fun a => (2 * q - a).primeFactorsList.length = 2
  have hlo : 2 * lo.card ≤ pairs.card := lower q hq hr large
  have hhi : 2 * hi.card < pairs.card := upper q hq hr large
  have outside : ¬ pairs ⊆ lo ∪ hi := by
    intro h
    have hcover := (Finset.card_le_card h).trans (Finset.card_union_le lo hi)
    omega
  obtain ⟨a, ha, hab⟩ := Finset.not_subset.mp outside
  obtain ⟨haI, hleft, hright⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha2, haq⟩ := Finset.mem_Ico.mp haI
  have hl : a.Prime := (rough_prime_or_two_factors ha2 (by omega) hleft).resolve_right fun h =>
    hab (Finset.mem_union_left hi (Finset.mem_filter.mpr ⟨ha, h⟩))
  have hu : (2 * q - a).Prime := (rough_prime_or_two_factors (by omega) (by omega) hright).resolve_right fun h =>
    hab (Finset.mem_union_right lo (Finset.mem_filter.mpr ⟨ha, h⟩))
  refine ⟨q - a, by omega, by omega, ?_, ?_⟩
  · rwa [show q - (q - a) = a by omega]
  · rwa [show q + (q - a) = 2 * q - a by omega]

end OMA.R_oeis_a127329_R1_H1_R1
