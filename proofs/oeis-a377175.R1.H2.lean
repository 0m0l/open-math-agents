import OMAReductions.R_oeis_a377175_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

-- Proof of oeis-a377175.R1.H2. Credit: @wanghaozong88.

/-!
If (−5)^k and 2^k agree modulo a prime, then the prime divides the
positive integer 25^k−4^k. For 1 ≤ k ≤ K this integer has at most 5K
distinct prime factors, so the union over the K exponents has size at
most 5K². Taking K to be the iterated integer square root of the prime
count up to N makes its relative density zero.
-/

namespace ShortOrders

/-- A positive integer below `2 ^ b` has at most `b` distinct prime factors. -/
theorem card_primeFactors_le {m b : ℕ} (hm : 0 < m) (hb : m ≤ 2 ^ b) :
    m.primeFactors.card ≤ b := by
  apply (Nat.pow_le_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
  exact (Finset.pow_card_le_prod m.primeFactors id 2
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
    ((Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)).trans hb)

/-- Bound the primes dividing one of finitely many positive, size-bounded integers. -/
theorem ncard_primes_dvd_family_le (s : Finset ℕ) (D : ℕ → ℕ) (b : ℕ)
    (hD : ∀ k ∈ s, 0 < D k ∧ D k ≤ 2 ^ b) :
    {p : ℕ | p.Prime ∧ ∃ k ∈ s, p ∣ D k}.ncard ≤ s.card * b := by
  let U := s.biUnion fun k => (D k).primeFactors
  have hsub : {p : ℕ | p.Prime ∧ ∃ k ∈ s, p ∣ D k} ⊆ (U : Set ℕ) := by
    rintro p ⟨hp, k, hk, hd⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk,
      Nat.mem_primeFactors.mpr ⟨hp, hd, (hD k hk).1.ne'⟩⟩
  have hcard := Set.ncard_le_ncard hsub U.finite_toSet
  rw [Set.ncard_coe_finset] at hcard
  exact hcard.trans (Finset.card_biUnion_le_card_mul s _ b fun k hk =>
    card_primeFactors_le (hD k hk).1 (hD k hk).2)

/-- Squaring a congruence between powers removes the sign of the base. -/
theorem dvd_power_difference {p k : ℕ} (h : (-5 : ZMod p) ^ k = 2 ^ k) :
    p ∣ 25 ^ k - 4 ^ k := by
  have hh := congrArg (fun z : ZMod p => z ^ 2) h
  change ((-5 : ZMod p) ^ k)^2 = ((2 : ZMod p)^k)^2 at hh
  rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2, pow_mul, pow_mul] at hh
  norm_num at hh
  have hc : ((4 ^ k : ℕ) : ZMod p) = ((25 ^ k : ℕ) : ZMod p) := by
    push_cast
    exact hh.symm
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by decide : 4 ≤ 25) k)).mp
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp hc)

/-- A quadratic bound for short exponents, uniform in the prime cutoff. -/
theorem short_count (N K : ℕ) :
    {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ K ∧
      (-5 : ZMod p)^k = 2^k}.ncard ≤ K * (5 * K) := by
  let s := Finset.Icc 1 K
  let D := fun k : ℕ => 25 ^ k - 4 ^ k
  have hD (k : ℕ) (hk : k ∈ s) : 0 < D k ∧ D k ≤ 2 ^ (5 * K) := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
    constructor
    · exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide : 4 < 25) (by omega))
    · calc
        D k ≤ 25 ^ k := Nat.sub_le _ _
        _ ≤ (2 ^ 5) ^ k := Nat.pow_le_pow_left (by decide) k
        _ = 2 ^ (5 * k) := (pow_mul _ _ _).symm
        _ ≤ 2 ^ (5 * K) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hhi)
  have hs : {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ K ∧
      (-5 : ZMod p)^k = 2^k} ⊆ {p : ℕ | p.Prime ∧ ∃ k ∈ s, p ∣ D k} := by
    rintro p ⟨_, hp, k, hk, hK, he⟩
    exact ⟨hp, k, Finset.mem_Icc.mpr ⟨hk, hK⟩, dvd_power_difference he⟩
  have hfinite : {p : ℕ | p.Prime ∧ ∃ k ∈ s, p ∣ D k}.Finite := by
    apply (s.biUnion fun k => (D k).primeFactors).finite_toSet.subset
    rintro p ⟨hp, k, hk, hd⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk,
      Nat.mem_primeFactors.mpr ⟨hp, hd, (hD k hk).1.ne'⟩⟩
  simpa [s] using (Set.ncard_le_ncard hs hfinite).trans
    (ncard_primes_dvd_family_le s D _ hD)

end ShortOrders

open Filter

namespace ShortOrders

/-- A count bounded quadratically in the fourth root of a growing sample
has relative density zero in that sample. -/
theorem sparse_of_quadratic_fourth_root (A B : ℕ → ℕ) (c : ℕ)
    (hB : Tendsto B atTop atTop)
    (hA : ∀ n, A n ≤ (B n).sqrt.sqrt * (c * (B n).sqrt.sqrt)) :
    Tendsto (fun n => (A n : ℝ) / (B n : ℝ)) atTop (nhds 0) := by
  have hroot : Tendsto (fun n => (B n).sqrt) atTop atTop := by
    apply tendsto_atTop.mpr
    intro i
    filter_upwards [tendsto_atTop.mp hB (i * i)] with n hn
    exact Nat.le_sqrt.mpr hn
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).comp hroot)
  filter_upwards [tendsto_atTop.mp hroot 1] with n hn
  have ht : 0 < ((B n).sqrt : ℝ) := by exact_mod_cast hn
  have hts : (B n).sqrt ^ 2 ≤ B n := Nat.sqrt_le' _
  have hm : 0 < (B n : ℝ) := by
    exact_mod_cast (show 0 < B n by nlinarith)
  have hcount : A n ≤ c * (B n).sqrt := by
    calc
      A n ≤ (B n).sqrt.sqrt * (c * (B n).sqrt.sqrt) := hA n
      _ = c * ((B n).sqrt.sqrt * (B n).sqrt.sqrt) := by ac_rfl
      _ ≤ c * (B n).sqrt := Nat.mul_le_mul_left c (Nat.sqrt_le _)
  change (A n : ℝ) / (B n : ℝ) ≤ (c : ℝ) / ((B n).sqrt : ℝ)
  apply (div_le_div_iff₀ hm ht).mpr
  exact_mod_cast (show A n * (B n).sqrt ≤ c * B n from calc
    A n * (B n).sqrt ≤ (c * (B n).sqrt) * (B n).sqrt := Nat.mul_le_mul_right _ hcount
    _ = c * ((B n).sqrt ^ 2) := by rw [pow_two, Nat.mul_assoc]
    _ ≤ c * B n := Nat.mul_le_mul_left _ hts)

/-- The short-exponent primes in the Artin sieve for -5/2 have relative density zero. -/
theorem short_density :
    Tendsto (fun N : ℕ => (({p : ℕ | p ≤ N ∧ p.Prime ∧
      ∃ k : ℕ, 0 < k ∧ k ≤ (Nat.primeCounting N).sqrt.sqrt ∧
        (-5 : ZMod p)^k = 2^k}.ncard : ℝ) / (Nat.primeCounting N : ℝ)))
      atTop (nhds 0) :=
  sparse_of_quadratic_fourth_root _ Nat.primeCounting 5 Nat.tendsto_primeCounting
    (fun N => short_count N _)

end ShortOrders

theorem OMA.solution : OMA.R_oeis_a377175_R1.H2 := ShortOrders.short_density
