import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2

/-! Split residual prime support at a minimal divisor giving minus one modulo q. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H1_R1

/-- Uniform prime support for divisibility-minimal exponents giving minus one. -/
def H1 : Prop :=
  ∃ S : Finset ℕ, ∀ n q b k : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ≠ 2 →
    0 < k → ¬ q ∣ b → padicValNat 2 n = q ^ k * b → q ∣ 2 ^ b + 1 →
    ∀ d : ℕ, d ∣ b → q ∣ 2 ^ d + 1 → (∀ e : ℕ, e ∣ d → e < d → ¬ q ∣ 2 ^ e + 1) →
      d.primeFactors ⊆ S

/-- Uniform bound for prime multipliers available above a qualifying exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n q b k : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ≠ 2 →
    0 < k → ¬ q ∣ b → padicValNat 2 n = q ^ k * b → q ∣ 2 ^ b + 1 →
    ∀ d p : ℕ, q ∣ 2 ^ d + 1 → p.Prime → d * p ∣ b → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2.H1 := by
  classical
  rintro ⟨S, hS⟩ ⟨B, hB⟩
  refine ⟨S ∪ Finset.Iic B, ?_⟩
  intro n q b k hn hq hne hk hf ha hb
  have hex : ∃ d : ℕ, d ∣ b ∧ q ∣ 2 ^ d + 1 := ⟨b, dvd_rfl, hb⟩
  let d := Nat.find hex
  obtain ⟨hd, hqd⟩ : d ∣ b ∧ q ∣ 2 ^ d + 1 := Nat.find_spec hex
  have hmin : ∀ e : ℕ, e ∣ d → e < d → ¬ q ∣ 2 ^ e + 1 := by
    intro e he hlt hqe
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨he.trans hd, hqe⟩)) hlt
  obtain ⟨m, hm⟩ := hd
  intro p hp
  obtain ⟨hpp, hpb, hbn⟩ := Nat.mem_primeFactors.mp hp
  rcases hpp.dvd_mul.mp (hm ▸ hpb) with hpd | hpm
  · apply Finset.mem_union_left
    apply hS n q b k hn hq hne hk hf ha hb d ⟨m, hm⟩ hqd hmin
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpd, fun hz => hbn (by simp [hm, hz])⟩
  · apply Finset.mem_union_right
    apply Finset.mem_Iic.mpr
    apply hB n q b k hn hq hne hk hf ha hb d p hqd hpp
    rw [hm]
    exact Nat.mul_dvd_mul_left d hpm

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H1_R1
