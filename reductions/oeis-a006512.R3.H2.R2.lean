import OMAReductions.R_oeis_a006512_R3

/-!
Alternative reduction `oeis-a006512.R3.H2.R2` of the medium-divisor incidence bound H2 of
`oeis-a006512.R3`.

Exact computation for `2 ≤ z ≤ 44` shows the excess
`E(z) = 20*∑_{n∈R} m(n) - 19*|R| - 10*∑_{n∈R} C(m(n),2)`
is strictly negative at every tested `z` (and `E(z)*L(z)/z^5` stays between -4.5 and -0.8),
so the whole difficulty of H2 is the constant comparison
`C1 + C4 + 11*C23 ≤ 19*P` (where `Ck = #{n∈R : m n = k}` and `P = #{n∈R : n prime}`).
This file splits that comparison into two counting inputs with generous constants and proves
that they imply H2 by an exact per-element identity, valid for every `z` (no error term).
-/

namespace OMA.R_oeis_a006512_R3_H2_R2

open Finset

/-- Counting input for the classes `m ∈ {2,3}`: `13` primes per `11` weighted members,
eventually. -/
def H1 : Prop := ∀ Z : ℕ, ∃ z₀ ≥ Z, ∀ z ≥ z₀,
  let R := (Ioc (z^5/2) (z^5)).filter fun n : ℕ =>
    3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z < q
  let m := fun n : ℕ => (n.primeFactors.filter fun q => q^2 ≤ z^5).card
  11 * (R.filter fun n => m n = 2 ∨ m n = 3).card ≤ 13 * (R.filter Nat.Prime).card

/-- Counting input for the classes `m = 1` and `m = 4`: `6` primes per member, eventually. -/
def H2 : Prop := ∀ Z : ℕ, ∃ z₀ ≥ Z, ∀ z ≥ z₀,
  let R := (Ioc (z^5/2) (z^5)).filter fun n : ℕ =>
    3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z < q
  let m := fun n : ℕ => (n.primeFactors.filter fun q => q^2 ≤ z^5).card
  (R.filter fun n => m n = 1).card + (R.filter fun n => m n = 4).card ≤
    6 * (R.filter Nat.Prime).card

lemma m_zero_iff_prime {z n : ℕ} (hlo : z^5/2 < n) (hi : n ≤ z^5) (hn3 : 3 ≤ n) :
    (n.primeFactors.filter fun q => q^2 ≤ z^5).card = 0 ↔ n.Prime := by
  constructor
  · intro hm0
    by_contra hc
    have hq_mem : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
    have hq_sq : n.minFac^2 ≤ z^5 := (Nat.minFac_sq_le_self (by omega) hc).trans hi
    have hpos : 0 < (n.primeFactors.filter fun q => q^2 ≤ z^5).card :=
      card_pos.mpr ⟨n.minFac, mem_filter.mpr ⟨hq_mem, hq_sq⟩⟩
    omega
  · intro hp
    rw [hp.primeFactors, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq
    rw [mem_singleton] at hq
    subst hq
    have hz5_le : z^5 ≤ 2*(z^5/2)+1 := by omega
    have hz5_lt : z^5 < q^2 := by nlinarith
    omega

lemma point (m : ℕ → ℕ) (n : ℕ) (hm_le : m n ≤ 4) (hm0 : m n = 0 ↔ n.Prime) :
    20 * m n + (if n.Prime then 19 else 0) =
      19 + 10 * (m n).choose 2 +
        (if m n = 1 then 1 else 0) + (if m n = 4 then 1 else 0) +
        (if m n = 2 ∨ m n = 3 then 11 else 0) := by
  by_cases hp : n.Prime
  · have h0 : m n = 0 := hm0.mpr hp
    simp [hp, h0]
  · have hne : m n ≠ 0 := fun h => hp (hm0.mp h)
    have hcases : m n = 1 ∨ m n = 2 ∨ m n = 3 ∨ m n = 4 := by omega
    rcases hcases with h | h | h | h <;> (simp [hp, h]; try decide)

lemma sum_identity (R : Finset ℕ) (m : ℕ → ℕ)
    (hpt : ∀ n ∈ R,
      20 * m n + (if n.Prime then 19 else 0) =
        19 + 10 * (m n).choose 2 +
          (if m n = 1 then 1 else 0) + (if m n = 4 then 1 else 0) +
          (if m n = 2 ∨ m n = 3 then 11 else 0)) :
    20 * (∑ n ∈ R, m n) + 19 * (R.filter Nat.Prime).card =
      19 * R.card + 10 * (∑ n ∈ R, (m n).choose 2) +
        (R.filter fun n => m n = 1).card +
        (R.filter fun n => m n = 4).card +
        11 * (R.filter fun n => m n = 2 ∨ m n = 3).card := by
  have hsum := Finset.sum_congr rfl hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    Finset.sum_ite] at hsum
  simp only [Finset.card_filter] at *
  convert hsum using 1 <;> ring

theorem main : H1 → H2 → OMA.R_oeis_a006512_R3.H2 := by
  intro h1 h2 K Z hK
  obtain ⟨z₁, _, h1'⟩ := h1 Z
  obtain ⟨z₂, hz₂, h2'⟩ := h2 (max Z z₁)
  have hZ : Z ≤ z₂ := (le_max_left Z z₁).trans hz₂
  have hz12 : z₁ ≤ z₂ := (le_max_right Z z₁).trans hz₂
  refine ⟨z₂, hZ, ?_⟩
  dsimp only
  have e1 := h1' z₂ hz12
  have e2 := h2' z₂ le_rfl
  dsimp only at e1 e2
  have hpt : ∀ n ∈ (Ioc (z₂^5/2) (z₂^5)).filter (fun n : ℕ =>
      3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z₂ < q),
      20 * (n.primeFactors.filter fun q => q^2 ≤ z₂^5).card + (if n.Prime then 19 else 0) =
        19 + 10 * ((n.primeFactors.filter fun q => q^2 ≤ z₂^5).card).choose 2 +
          (if (n.primeFactors.filter fun q => q^2 ≤ z₂^5).card = 1 then 1 else 0) +
          (if (n.primeFactors.filter fun q => q^2 ≤ z₂^5).card = 4 then 1 else 0) +
          (if (n.primeFactors.filter fun q => q^2 ≤ z₂^5).card = 2 ∨
              (n.primeFactors.filter fun q => q^2 ≤ z₂^5).card = 3 then 11 else 0) := by
    intro n hn
    obtain ⟨hw, hn3, _, hr⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hw
    exact point (fun n => (n.primeFactors.filter fun q => q^2 ≤ z₂^5).card) n
      (OMA.R_oeis_a006512_R3.at_most_four (by omega) hhi hr)
      (m_zero_iff_prime hlo hhi hn3)
  have hid := sum_identity _ _ hpt
  have hcomb :
      (((Ioc (z₂^5/2) (z₂^5)).filter (fun n : ℕ =>
          3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z₂ < q)).filter
            fun n => (n.primeFactors.filter fun q => q^2 ≤ z₂^5).card = 1).card +
        (((Ioc (z₂^5/2) (z₂^5)).filter (fun n : ℕ =>
          3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z₂ < q)).filter
            fun n => (n.primeFactors.filter fun q => q^2 ≤ z₂^5).card = 4).card +
        11 * (((Ioc (z₂^5/2) (z₂^5)).filter (fun n : ℕ =>
          3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z₂ < q)).filter
            fun n => (n.primeFactors.filter fun q => q^2 ≤ z₂^5).card = 2 ∨
              (n.primeFactors.filter fun q => q^2 ≤ z₂^5).card = 3).card ≤
        19 * (((Ioc (z₂^5/2) (z₂^5)).filter (fun n : ℕ =>
          3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z₂ < q)).filter Nat.Prime).card := by
    omega
  have hex : 20 * (∑ n ∈ (Ioc (z₂^5/2) (z₂^5)).filter (fun n : ℕ =>
        3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z₂ < q),
        (n.primeFactors.filter fun q => q^2 ≤ z₂^5).card) ≤
      19 * ((Ioc (z₂^5/2) (z₂^5)).filter (fun n : ℕ =>
        3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z₂ < q)).card +
        10 * (∑ n ∈ (Ioc (z₂^5/2) (z₂^5)).filter (fun n : ℕ =>
          3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z₂ < q),
          ((n.primeFactors.filter fun q => q^2 ≤ z₂^5).card).choose 2) := by
    omega
  exact (Nat.mul_le_mul_left (K * (Nat.log 2 (z₂+1)+1)^2) hex).trans (Nat.le_add_right _ _)

end OMA.R_oeis_a006512_R3_H2_R2
