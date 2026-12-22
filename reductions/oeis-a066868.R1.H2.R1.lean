import OMAReductions.R_oeis_a066868_R1

/-!
# A moving sieve for the safe-prime translates of OEIS A066868
Credit: @Falcury

Write m = n + S_k. Weight each index by floor(log₂ m). The first estimate
counts m surviving a cube-root sieve. Every composite survivor has a prime
factor p in (m^(1/3), m^(1/2)] and a cofactor with no prime factor up to
m^(1/3). The second estimate counts incidences with p in this interval but
sieves the cofactor only up to m^(1/4). It allows composite cofactors and
can charge indices that failed the first sieve. For example, 5*7*11 is
charged at 11 even though it fails at 5.

These are sufficient quantitative hypotheses. Neither estimate is asserted
unconditionally. Their gap gives prime weight at least K/6 along arbitrarily
large initial segments, stronger than the one required hit. The weights
use the candidate itself, avoiding an assumption on growth of safe primes.
-/

namespace OMA.R_oeis_a066868_R1_H2_R1

open OMA.S_oeis_a066868 Finset

theorem mediumFactor {m : ℕ} (hm : 1 < m) (h : ¬ m.Prime) (hr : m < m.minFac^3) :
    ∃ p ∈ range m, Nat.Prime p ∧ p ∣ m ∧ p^2 ≤ m ∧ m < p^3 ∧
      m < (m/p).minFac^4 := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  refine ⟨m.minFac, mem_range.mpr ((Nat.not_prime_iff_minFac_lt hm).mp h),
    hp, Nat.minFac_dvd m, Nat.minFac_sq_le_self (by omega) h, hr, ?_⟩
  have hq : 2 ≤ m / m.minFac :=
    hp.two_le.trans (Nat.minFac_le_div (by omega) h)
  have hqp := Nat.minFac_prime (show m / m.minFac ≠ 1 by omega)
  have hqd : (m / m.minFac).minFac ∣ m :=
    (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd m))
  have hl := Nat.minFac_le_of_dvd hqp.two_le hqd
  exact hr.trans_le ((Nat.pow_le_pow_left hl 3).trans
    (Nat.pow_le_pow_right hqp.pos (by decide : 3 ≤ 4)))

/-- A deterministic inequality valid for any list of candidates above one. -/
theorem weightBound (M : ℕ → ℕ) (hM : ∀ i, 1 < M i) (K : ℕ) :
    let B := fun m : ℕ => ((range m).filter fun p =>
      p.Prime ∧ p ∣ m ∧ p^2 ≤ m ∧ m < p^3 ∧ m < (m/p).minFac^4).card
    (∑ i ∈ range K, if M i < (M i).minFac^3 then Nat.log 2 (M i) else 0) ≤
      (∑ i ∈ range K, Nat.log 2 (M i) * B (M i)) +
      ∑ i ∈ range K, if (M i).Prime then Nat.log 2 (M i) else 0 := by
  dsimp only
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs with hr hp hp
  · omega
  · obtain ⟨p,hp',h⟩ := mediumFactor (hM i) hp hr
    exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ (card_pos.mpr
      ⟨p,mem_filter.mpr ⟨hp',h⟩⟩))
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- A lower estimate for cube-root rough translates along a subsequence. -/
def H1 : Prop := ∀ n : ℕ, 60 < n →
    let M := fun i : ℕ => n + ∑ j ∈ range (i+1), Nat.nth IsSafePrime j
    ∀ K₀ : ℕ, ∃ K : ℕ, K₀ < K ∧
      11*K ≤ 6 * ∑ i ∈ range K, if M i < (M i).minFac^3 then Nat.log 2 (M i) else 0

/-- An upper estimate for medium prime factors with fourth-root rough cofactors. -/
def H2 : Prop := ∀ n : ℕ, 60 < n →
    let M := fun i : ℕ => n + ∑ j ∈ range (i+1), Nat.nth IsSafePrime j
    let B := fun m : ℕ => ((range m).filter fun p =>
      p.Prime ∧ p ∣ m ∧ p^2 ≤ m ∧ m < p^3 ∧ m < (m/p).minFac^4).card
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ < K →
      3 * (∑ i ∈ range K, Nat.log 2 (M i) * B (M i)) ≤ 5*K

theorem main : H1 → H2 → OMA.R_oeis_a066868_R1.H2 := by
  intro lower upper n hn
  let M := fun i : ℕ => n + ∑ j ∈ range (i+1), Nat.nth IsSafePrime j
  obtain ⟨K₀,hK₀⟩ := upper n hn
  obtain ⟨K,hK,hl⟩ := lower n hn K₀
  have hu := hK₀ K hK
  have bound := weightBound M (by intro i; unfold M; omega) K
  have hits : 0 < ∑ i ∈ range K, if (M i).Prime then Nat.log 2 (M i) else 0 := by
    dsimp only [M] at bound hl hu ⊢
    omega
  by_contra bad
  have zero : ∀ i, ¬ (M i).Prime := fun i h => bad ⟨i+1, by omega, h⟩
  simp [zero] at hits

end OMA.R_oeis_a066868_R1_H2_R1
