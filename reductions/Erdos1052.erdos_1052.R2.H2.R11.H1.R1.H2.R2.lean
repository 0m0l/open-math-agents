import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R2

/-- A divisor coprime to the fixed multiplier is a subproduct of the prime support. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (P : Finset ℕ), n.Coprime m → (∀ p ∈ P, p.Prime) →
    n ∣ m * (∏ p ∈ P, p) →
    ∃ T ⊆ P, n = ∏ p ∈ P \ T, p

/-- Heights admitting a complementary support after cancelling the Fermat factors. -/
def H2 : Prop :=
  {h : ℕ | 20 ≤ h ∧ h ∉ ({21, 23, 30, 32, 36, 38, 39} : Finset ℕ) ∧
    ∃ P T : Finset ℕ, T ⊆ P ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
      (2 ^ (2 ^ h) + 1 = ∏ p ∈ P \ T, p) ∧
      2 ^ 15 * (∏ p ∈ P, (p + 1)) =
        2 ^ (2 ^ h + 1) * 19683 * (∏ p ∈ T, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1.H2 := by
  intro splitSupport heights
  apply (heights.image (fun h : ℕ => (2 : ℕ) ^ h)).subset
  rintro a ⟨ha, hh, hex, ha5, S, _, _, hp, eqn⟩
  refine ⟨a.factorization 2, ?_, ha.symm⟩
  obtain ⟨P, _, good, eqP, oddP, _⟩ := Core1594323Seed.of_test (by omega : 0 < a) hp eqn
  have evenA : Even a := by
    rw [ha]
    exact Even.pow_of_ne_zero (by decide : Even 2) (by omega)
  have modThree : 2 ^ a % 3 = 1 := by
    obtain ⟨k, hk⟩ := evenA
    rw [hk, ← two_mul, pow_mul]
    exact (show (4 : ℕ) ≡ 1 [MOD 3] by decide).pow k |> fun e => by simpa [Nat.ModEq] using e
  have cop : (2 ^ a + 1).Coprime 19683 := by
    change Nat.Coprime (2 ^ a + 1) (3 ^ 9)
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
    omega
  obtain ⟨T, hT, factors⟩ := splitSupport _ _ P cop (fun p h => (good p h).1)
    (oddP ▸ dvd_mul_right _ _)
  have prodP : (∏ p ∈ P, p) = (2 ^ a + 1) * (∏ p ∈ T, p) := by
    rw [factors]
    exact (Finset.prod_sdiff hT).symm
  rw [prodP] at eqP
  have comp : 2 ^ 15 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 19683 * (∏ p ∈ T, p) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a + 1)
    calc
      _ = _ := (mul_assoc _ _ _).symm
      _ = _ := eqP
      _ = _ := by ac_rfl
  exact ⟨hh, hex, P, T, hT, good, ha ▸ factors, ha ▸ comp⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R2
