import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2_H1_R1

/-!
# The repeated-257 branch when three divides the binary exponent

The binary component forces 97 to divide the unitary-perfect number.
If 97 occurs only once, its component forces a repeated factor of 7.
This contradicts uniqueness of the repeated odd prime 257.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem unique_repeated_seven_or_ninetyseven {n z : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h8 : padicValNat 2 n % 16 = 8) (h3 : 3 ∣ padicValNat 2 n) :
    z = 7 ∨ z = 97 := by
  by_cases h97 : z = 97
  · exact Or.inr h97
  left
  let a := padicValNat 2 n
  have hres : a % 48 = 24 := by omega
  have ha : a = 24 * (2 * (a / 48) + 1) := by omega
  have hodd : Odd (2 * (a / 48) + 1) := ⟨_, rfl⟩
  have hseed : 97 ∣ 2 ^ a + 1 := by
    calc
      97 ∣ 2 ^ 24 + 1 := by decide
      _ ∣ 2 ^ a + 1 := by
        conv_rhs => rw [ha, pow_mul]
        simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ (24 : ℕ)) 1
  have hexp : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hfactor {p : ℕ} (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have hbin := hfactor h2
  rw [hexp, Nat.add_comm] at hbin
  have hd97 : 97 ∣ n := (by decide : Nat.Coprime 97 2).dvd_of_dvd_mul_left (hseed.trans hbin)
  have hm97 : 97 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd97, hn.2.ne'⟩
  have he97 := (simple_of_unique_repeated hn.2.ne' hu).2 97 hm97 (by decide) (Ne.symm h97)
  have h98 := hfactor hm97
  rw [he97, pow_one] at h98
  have h49 : 7 ^ 2 ∣ n := (by decide : Nat.Coprime (7^2) 2).dvd_of_dvd_mul_left
    ((by decide : 7 ^ 2 ∣ 1 + 97).trans h98)
  exact ((hu 7).mp ⟨by decide, by decide, h49⟩).symm

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hu h8 _ _ e _ _ _ h3
  rcases unique_repeated_seven_or_ninetyseven hn hu h8 h3 with h | h <;> omega
