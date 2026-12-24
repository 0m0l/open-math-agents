import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1

-- The component 1 + p divides the unitary divisor sum 2 * n.
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors →
    n.factorization p = 1 → 2 ∣ p + 1 → (p + 1) / 2 ∣ n

-- Count prime divisor pairs m and 2*m-1.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.divisors.filter (fun m => m.Prime ∧ m % 6 = 1 ∧ 7 ≤ m ∧ ¬ 5 ∣ m ∧
      (2*m-1).Prime ∧ n.factorization (2*m-1) = 1)).card ≤ K

-- Count composite divisors with a simple prime partner.
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.divisors.filter (fun m => ¬ m.Prime ∧ m % 6 = 1 ∧ 7 ≤ m ∧ ¬ 5 ∣ m ∧
      (2*m-1).Prime ∧ n.factorization (2*m-1) = 1)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2.H3 := by
  rintro hd ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A+B, fun n hn => ?_⟩
  let P := fun m : ℕ => m % 6 = 1 ∧ 7 ≤ m ∧ ¬ 5 ∣ m ∧
    (2*m-1).Prime ∧ n.factorization (2*m-1) = 1
  let U := n.divisors.filter (fun m => m.Prime ∧ P m)
  let V := n.divisors.filter (fun m => ¬ m.Prime ∧ P m)
  apply le_trans _ ((Finset.card_union_le U V).trans (Nat.add_le_add (hA n hn) (hB n hn)))
  apply Finset.card_le_card_of_injOn (fun p => (p+1)/2)
  · intro p hp
    obtain ⟨hmem, hmod, hge, he, h5, _⟩ := Finset.mem_filter.mp hp
    let m := (p+1)/2
    have hm : m ∈ n.divisors := Nat.mem_divisors.mpr
      ⟨hd n p hn hmem he (by omega), hn.2.ne'⟩
    have hpair : 2*m-1 = p := by dsimp [m]; omega
    have hP : P m := by
      change m % 6 = 1 ∧ 7 ≤ m ∧ ¬ 5 ∣ m ∧ _ ∧ _
      rw [hpair]
      exact ⟨by dsimp [m]; omega, by dsimp [m]; omega, by dsimp [m]; omega,
        Nat.prime_of_mem_primeFactors hmem, he⟩
    apply Finset.mem_union.mpr
    by_cases h : m.Prime
    · exact Or.inl (Finset.mem_filter.mpr ⟨hm, h, hP⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hm, h, hP⟩)
  · intro p hp q hq heq
    have hp' := (Finset.mem_filter.mp hp).2.1
    have hq' := (Finset.mem_filter.mp hq).2.1
    dsimp at heq
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H3_R1
