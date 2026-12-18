import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R2

/-- An odd square root congruent to two or three modulo five forces
the least cofactor prime to be five. -/
def H1 : Prop :=
  ∀ q e : ℕ, Odd q → Even e →
    (q ^ (e / 2) % 5 = 2 ∨ q ^ (e / 2) % 5 = 3) →
    ((1 + q ^ e) / 2).minFac = 5

/-- Bound the distinct cofactor primes from components whose square roots
are zero or plus or minus one modulo five. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let T := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q) ∧
      q ^ (n.factorization q / 2) % 5 ∈ ({0, 1, 4} : Finset ℕ))
    (T.image (fun q => ((1 + q ^ n.factorization q) / 2).minFac)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2.H1 := by
  rintro hfive ⟨K, hK⟩
  refine ⟨K + 1, fun n hn => ?_⟩
  let f := fun q : ℕ => ((1 + q ^ n.factorization q) / 2).minFac
  let T := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q) ∧
    q ^ (n.factorization q / 2) % 5 ∈ ({0, 1, 4} : Finset ℕ))
  apply le_trans (Finset.card_le_card (t := insert 5 (T.image f)) ?_)
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hK n hn) 1)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq, hne, hev⟩ := Finset.mem_filter.mp hq
    by_cases hr : q ^ (n.factorization q / 2) % 5 ∈ ({0, 1, 4} : Finset ℕ)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨q, Finset.mem_filter.mpr ⟨hq, hne, hev, hr⟩, rfl⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      apply Finset.mem_insert.mpr
      exact Or.inl (hfive q _ ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hne)
        hev (by omega))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R2
