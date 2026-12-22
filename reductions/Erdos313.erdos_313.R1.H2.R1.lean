import OMAReductions.R_Erdos313_erdos_313_R1

/-!
# Local cofactor congruences and prime products

A bound on the sum of reciprocals selects the first positive multiple of the prime product.
-/

open Finset

namespace OMA.R_Erdos313_erdos_313_R1_H2_R1

/-- Prime sets of unbounded cardinality with the local cofactor congruences
and a reciprocal sum strictly below three halves. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ P : Finset ℕ, k ≤ P.card ∧
    (∀ p ∈ P, p.Prime) ∧
    (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) ∧
    (∑ p ∈ P, (1 : ℚ) / p) < 3 / 2

/-- The local cofactor congruences imply divisibility by the whole prime product. -/
def H2 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
    (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) →
    (∏ p ∈ P, p) ∣ (∑ p ∈ P, ∏ q ∈ P.erase p, q) + 1

private theorem clear_reciprocals (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, (1 : ℚ) / p) * ((∏ p ∈ P, p : ℕ) : ℚ) =
      ((∑ p ∈ P, ∏ q ∈ P.erase p, q : ℕ) : ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro p hmem
  have hne : (p : ℚ) ≠ 0 := by exact_mod_cast (hp p hmem).ne_zero
  rw [← prod_erase_mul P (fun q : ℕ => (q : ℚ)) hmem]
  field_simp

theorem main : H1 → H2 → OMA.R_Erdos313_erdos_313_R1.H2 := by
  intro hsets hdiv N
  obtain ⟨P, hcard, hp, hcong, hrecip⟩ := hsets (N + 2)
  let M := ∏ p ∈ P, p
  let S := ∑ p ∈ P, ∏ q ∈ P.erase p, q
  have hpow : 2 ^ P.card ≤ M := by
    simpa only [prod_const, M] using
      (prod_le_prod' (s := P) (f := fun _ => (2 : ℕ)) (g := fun p => p)
        (fun p hmem => (hp p hmem).two_le))
  have hcardM : P.card ≤ M := Nat.lt_two_pow_self.le.trans hpow
  have hM : 2 ≤ M := by omega
  refine ⟨P, by omega, hp, ?_⟩
  change S + 1 = M
  have hM_rat : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have hM_pos : (0 : ℚ) < (M : ℚ) := by linarith
  have hS_rat : (S : ℚ) < (3 / 2 : ℚ) * (M : ℚ) := by
    rw [← clear_reciprocals P hp]
    exact mul_lt_mul_of_pos_right hrecip hM_pos
  have hlt_rat : (S : ℚ) + 1 < 2 * (M : ℚ) := by linarith
  have hlt : S + 1 < 2 * M := by exact_mod_cast hlt_rat
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) (hdiv P hp hcong) hlt

end OMA.R_Erdos313_erdos_313_R1_H2_R1
