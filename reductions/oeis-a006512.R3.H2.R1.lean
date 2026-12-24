import OMAReductions.R_oeis_a006512_R3

/-!
Reduction oeis-a006512.R3.H2.R1 of the medium-divisor incidence bound H2 of oeis-a006512.R3.
Proves that m(n) = 0 iff n is a twin prime (n.Prime), establishes the exact algebraic identity
20 * ∑ m(n) + 19 * |R_prime| = 19 * |R| + 10 * ∑ choose(m(n), 2) + |R_1| + |R_4| + 11 * |R_{2,3}|,
and splits R3.H2 across the three composite regimes H1 (m = 1), H2 (m = 4), and H3 (m ∈ {2, 3}).
-/

namespace OMA.R_oeis_a006512_R3_H2_R1

open Finset

section Helpers

private lemma m_eq_zero_iff_prime {z n : ℕ} (hlo : z ^ 5 / 2 < n) (hi : n ≤ z ^ 5)
    (hn3 : 3 ≤ n) :
    (n.primeFactors.filter fun q => q ^ 2 ≤ z ^ 5).card = 0 ↔ n.Prime := by
  constructor
  · intro hm0
    by_contra hc
    have hq_mem : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
    have hq_sq : n.minFac ^ 2 ≤ z ^ 5 :=
      (Nat.minFac_sq_le_self (by omega) hc).trans hi
    have hpos : 0 < (n.primeFactors.filter fun q => q ^ 2 ≤ z ^ 5).card :=
      card_pos.mpr ⟨n.minFac, mem_filter.mpr ⟨hq_mem, hq_sq⟩⟩
    omega
  · intro hp
    rw [hp.primeFactors, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq
    rw [mem_singleton] at hq
    subst hq
    have hz5_lt : z ^ 5 < q ^ 2 := by
      have hz5_le : z ^ 5 ≤ 2 * (z ^ 5 / 2) + 1 := by omega
      nlinarith
    omega

private lemma exact_calzado_identity (z : ℕ) :
    let R := (Ioc (z ^ 5 / 2) (z ^ 5)).filter fun n : ℕ =>
      3 ≤ n ∧ (n - 2).Prime ∧ ∀ q ∈ n.primeFactors, z < q
    let m := fun n : ℕ => (n.primeFactors.filter fun q => q ^ 2 ≤ z ^ 5).card
    20 * (∑ n ∈ R, m n) + 19 * (R.filter Nat.Prime).card =
      19 * R.card + 10 * (∑ n ∈ R, (m n).choose 2) +
        (R.filter fun n => m n = 1).card +
        (R.filter fun n => m n = 4).card +
        11 * (R.filter fun n => m n = 2 ∨ m n = 3).card := by
  intro R m
  have hpoint : ∀ n ∈ R,
      20 * m n + (if n.Prime then 19 else 0) =
        19 + 10 * (m n).choose 2 +
          (if m n = 1 then 1 else 0) +
          (if m n = 4 then 1 else 0) +
          (if m n = 2 ∨ m n = 3 then 11 else 0) := by
    intro n hn
    obtain ⟨hw, hn3, _, hr⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hw
    have hm_le : m n ≤ 4 := OMA.R_oeis_a006512_R3.at_most_four (by omega) hhi hr
    have hm0_iff := m_eq_zero_iff_prime hlo hhi hn3
    by_cases hp : n.Prime
    · have hm0 : m n = 0 := hm0_iff.mpr hp
      simp [hp, hm0]
    · have hm_ne0 : m n ≠ 0 := fun h => hp (hm0_iff.mp h)
      have hm_cases : m n = 1 ∨ m n = 2 ∨ m n = 3 ∨ m n = 4 := by omega
      rcases hm_cases with h | h | h | h <;> (simp [hp, h]; try decide)
  have hsum := Finset.sum_congr rfl hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    Finset.sum_ite] at hsum
  simp only [Finset.card_filter] at *
  convert hsum using 1 <;> ring

end Helpers

def H1 : Prop :=
  ∀ K Z : ℕ, 0 < K → ∃ z₁ ≥ Z, ∀ z ≥ z₁,
    let R := (Ioc (z ^ 5 / 2) (z ^ 5)).filter fun n : ℕ =>
      3 ≤ n ∧ (n - 2).Prime ∧ ∀ q ∈ n.primeFactors, z < q
    let m := fun n : ℕ => (n.primeFactors.filter fun q => q ^ 2 ≤ z ^ 5).card
    let L := (Nat.log 2 (z + 1) + 1) ^ 2
    3 * K * L * (R.filter fun n => m n = 1).card ≤
      3 * K * L * (5 * (R.filter Nat.Prime).card) + z ^ 5

def H2 : Prop :=
  ∀ K Z : ℕ, 0 < K → ∃ z₂ ≥ Z, ∀ z ≥ z₂,
    let R := (Ioc (z ^ 5 / 2) (z ^ 5)).filter fun n : ℕ =>
      3 ≤ n ∧ (n - 2).Prime ∧ ∀ q ∈ n.primeFactors, z < q
    let m := fun n : ℕ => (n.primeFactors.filter fun q => q ^ 2 ≤ z ^ 5).card
    let L := (Nat.log 2 (z + 1) + 1) ^ 2
    3 * K * L * (R.filter fun n => m n = 4).card ≤
      3 * K * L * (R.filter Nat.Prime).card + z ^ 5

def H3 : Prop :=
  ∀ K Z : ℕ, 0 < K → ∃ z ≥ Z,
    let R := (Ioc (z ^ 5 / 2) (z ^ 5)).filter fun n : ℕ =>
      3 ≤ n ∧ (n - 2).Prime ∧ ∀ q ∈ n.primeFactors, z < q
    let m := fun n : ℕ => (n.primeFactors.filter fun q => q ^ 2 ≤ z ^ 5).card
    let L := (Nat.log 2 (z + 1) + 1) ^ 2
    3 * K * L * (11 * (R.filter fun n => m n = 2 ∨ m n = 3).card) ≤
      3 * K * L * (13 * (R.filter Nat.Prime).card) + z ^ 5

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006512_R3.H2 := by
  intro h1 h2 h3 K Z hK
  obtain ⟨z₁, hz₁, h1'⟩ := h1 K Z hK
  obtain ⟨z₂, hz₂, h2'⟩ := h2 K (max Z z₁) hK
  obtain ⟨z, hz, h3'⟩ := h3 K (max z₁ z₂) hK
  have hz_Z : Z ≤ z := (le_max_left Z z₁ |>.trans hz₂).trans ((le_max_right z₁ z₂).trans hz)
  have hz_1 : z₁ ≤ z := (le_max_left z₁ z₂).trans hz
  have hz_2 : z₂ ≤ z := (le_max_right z₁ z₂).trans hz
  refine ⟨z, hz_Z, ?_⟩
  let R := (Ioc (z ^ 5 / 2) (z ^ 5)).filter fun n : ℕ =>
    3 ≤ n ∧ (n - 2).Prime ∧ ∀ q ∈ n.primeFactors, z < q
  let m := fun n : ℕ => (n.primeFactors.filter fun q => q ^ 2 ≤ z ^ 5).card
  let L := (Nat.log 2 (z + 1) + 1) ^ 2
  have e1 := h1' z hz_1
  have e2 := h2' z hz_2
  have e3 := h3'
  change 3 * K * L * (R.filter fun n => m n = 1).card ≤
      3 * K * L * (5 * (R.filter Nat.Prime).card) + z ^ 5 at e1
  change 3 * K * L * (R.filter fun n => m n = 4).card ≤
      3 * K * L * (R.filter Nat.Prime).card + z ^ 5 at e2
  change 3 * K * L * (11 * (R.filter fun n => m n = 2 ∨ m n = 3).card) ≤
      3 * K * L * (13 * (R.filter Nat.Prime).card) + z ^ 5 at e3
  have hid := exact_calzado_identity z
  change 20 * (∑ n ∈ R, m n) + 19 * (R.filter Nat.Prime).card =
      19 * R.card + 10 * (∑ n ∈ R, (m n).choose 2) +
        (R.filter fun n => m n = 1).card +
        (R.filter fun n => m n = 4).card +
        11 * (R.filter fun n => m n = 2 ∨ m n = 3).card at hid
  have hcomb :
      3 * K * L * ((R.filter fun n => m n = 1).card +
          (R.filter fun n => m n = 4).card +
          11 * (R.filter fun n => m n = 2 ∨ m n = 3).card) ≤
        3 * K * L * (19 * (R.filter Nat.Prime).card) + 3 * z ^ 5 := by
    nlinarith [e1, e2, e3]
  have hid_mul := congrArg (fun x => 3 * K * L * x) hid
  have hfinal :
      3 * (K * L * (20 * (∑ n ∈ R, m n))) ≤
        3 * (K * L * (19 * R.card + 10 * (∑ n ∈ R, (m n).choose 2)) + z ^ 5) := by
    linarith [hid_mul, hcomb]
  change K * L * (20 * (∑ n ∈ R, m n)) ≤
      K * L * (19 * R.card + 10 * (∑ n ∈ R, (m n).choose 2)) + z ^ 5
  omega

end OMA.R_oeis_a006512_R3_H2_R1
