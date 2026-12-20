import OMAReductions.R_Catalan_pillais_conjecture_R3

-- Reduction target: https://lefttosolve.com/p/Catalan.pillais_conjecture.R3.H1

-- SPDX-License-Identifier: Apache-2.0
/-!
# Fixed gaps via seventh powers and large mixed power divisors

The idea of grouping prime multiplicities is inspired by OpenAI, §4.2,
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Rational/ProbesGrouping.lean
(split_mult and group_powers). Here we take the parity of the number of
full groups of seven after reserving one copy of each prime.

Write v = u + d and n = uv. The second branch also has a saving in height.
Indeed if n = Y Z^8 W^14 and T = Z W², then (YZW)² T^13 Z = n².
Consequently T^45 > v^7 implies (YZW)^90 v^91 < n^90 ≤ v^180.
Both finiteness statements are open here.
-/

namespace OMA.R_Catalan_pillais_conjecture_R3_H1_R1

open UniqueFactorizationMonoid Finset

/-- Fixed-gap products dividing a seventh power with a small base. -/
def H1 : Prop :=
  ∀ d C : ℕ, 0 < d →
    {u : ℕ | 0 < u ∧ u.Coprime d ∧
      ∃ x : ℕ, 0 < x ∧ u * (u + d) ∣ x ^ 7 ∧
        x ^ 90 ≤ C * (u + d) ^ 89}.Finite

/-- A large divisor made from eighth and fourteenth powers.
The size cutoff in this branch needs no adjustable constant. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d →
    {u : ℕ | 0 < u ∧ u.Coprime d ∧
      ∃ z w : ℕ, z ^ 8 * w ^ 14 ∣ u * (u + d) ∧
        (u + d) ^ 7 < (z * w ^ 2) ^ 45}.Finite

section

/-- An unpaired group of seven can use the reserved copy to make eight.
Each pair of groups accounts for a fourteenth power. -/
private lemma split_count (k : ℕ) :
    ∃ z w : ℕ, z * 8 + w * 14 ≤ k ∧ k ≤ (z + w * 2 + 1) * 7 := by
  refine ⟨((k - 1) / 7) % 2, ((k - 1) / 7) / 2, ?_⟩
  omega

private lemma grouped (s : Finset ℕ) (f : ℕ → ℕ) :
    ∃ Z W : ℕ, Z ^ 8 * W ^ 14 ∣ (∏ p ∈ s, p ^ f p) ∧
      (∏ p ∈ s, p ^ f p) ∣ ((Z * W ^ 2) * (∏ p ∈ s, p)) ^ 7 := by
  choose z w hz hw using fun p => split_count (f p)
  refine ⟨∏ p ∈ s, p ^ z p, ∏ p ∈ s, p ^ w p, ?_, ?_⟩
  · rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
    refine prod_dvd_prod_of_dvd _ _ (fun p _ => ?_)
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_dvd_pow _ (hz p)
  · simp only [← prod_pow, ← prod_mul_distrib]
    refine prod_dvd_prod_of_dvd _ _ (fun p _ => ?_)
    rw [← pow_mul, ← pow_add, ← pow_succ, ← pow_mul]
    exact pow_dvd_pow _ (hw p)

private lemma power_pair {n : ℕ} (hn : 0 < n) :
    ∃ Z W : ℕ, Z ^ 8 * W ^ 14 ∣ n ∧ n ∣ ((Z * W ^ 2) * radical n) ^ 7 := by
  have hf : UniqueFactorizationMonoid.primeFactors n = n.primeFactors := by
    ext p
    rw [UniqueFactorizationMonoid.mem_primeFactors, Nat.factors_eq, Multiset.mem_coe,
      Nat.primeFactors, List.mem_toFinset]
  have hr : radical n = ∏ p ∈ n.primeFactors, p := by
    simp only [radical, hf, id_eq]
  have h := grouped n.primeFactors n.factorization
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne', ← hr] at h
  exact h

private lemma small_divisor {T R v D : ℕ} (ht : T ^ 45 ≤ v ^ 7)
    (hr : R ^ 6 ≤ D ^ 6 * v ^ 5) : (T * R) ^ 90 ≤ D ^ 90 * v ^ 89 := by
  calc
    (T * R) ^ 90 = (T ^ 45) ^ 2 * (R ^ 6) ^ 15 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ (v ^ 7) ^ 2 * (D ^ 6 * v ^ 5) ^ 15 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left ht 2) (Nat.pow_le_pow_left hr 15)
    _ = D ^ 90 * v ^ 89 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_left_comm, ← pow_add]

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R3.H1 := by
  intro h₁ h₂ d D hd
  apply ((h₁ d (D ^ 90) hd).union (h₂ d hd)).subset
  rintro u ⟨hu, hcop, hr⟩
  have hdvd : u * (u + d) ∣ u * d * (u + d) := ⟨d, by ac_rfl⟩
  have hrad : radical (u * (u + d)) ≤ radical (u * d * (u + d)) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero radical_ne_zero) (radical_dvd_radical hdvd (by positivity))
  have hn : 0 < u * (u + d) := by positivity
  obtain ⟨Z, W, hzw, hx⟩ := power_pair hn
  rcases le_or_gt ((Z * W ^ 2) ^ 45) ((u + d) ^ 7) with hs | hs
  · obtain ⟨a, ha⟩ := hzw
    have hZ : 0 < Z := Nat.pos_of_ne_zero (fun e => hn.ne' (ha.trans (by simp [e])))
    have hW : 0 < W := Nat.pos_of_ne_zero (fun e => hn.ne' (ha.trans (by simp [e])))
    have hp : 0 < (Z * W ^ 2) * radical (u * (u + d)) :=
      Nat.mul_pos (Nat.mul_pos hZ (pow_pos hW _)) (Nat.pos_of_ne_zero radical_ne_zero)
    exact Or.inl ⟨hu, hcop, _, hp, hx,
      small_divisor hs ((Nat.pow_le_pow_left hrad 6).trans hr)⟩
  · exact Or.inr ⟨hu, hcop, Z, W, hzw, hs⟩

end
end OMA.R_Catalan_pillais_conjecture_R3_H1_R1
