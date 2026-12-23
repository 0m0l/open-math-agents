import OMAStatements.S_oeis_a237049

/-!
For each arity one can build distinct summands with equal divisor sums,
all avoiding a prescribed finite set of primes. Their sum and all its
dilates by factors coprime to the summands give a family of solutions.
It remains to treat the complementary residue classes.
-/

namespace OMA.R_oeis_a237049_R1

def H1 : Prop :=
  ∀ k B : ℕ, 2 ≤ k → 0 < B → ∃ x : Fin k → ℕ, Function.Injective x ∧
    (∀ i, 0 < x i ∧ (x i).Coprime B) ∧ ∃ c : ℕ, ∀ i, ∑ d ∈ (x i).divisors, d = c

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B : ℕ, 0 < B ∧ ∀ x : Fin k → ℕ, Function.Injective x →
    (∀ i, 0 < x i ∧ (x i).Coprime B) → ∀ c : ℕ, (∀ i, ∑ d ∈ (x i).divisors, d = c) →
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N < n →
      (¬∃ m : ℕ, 0 < m ∧ (∀ i, (x i).Coprime m) ∧ (∑ i, x i) * m = n) →
      ∃ y : Fin k → ℕ, Function.Injective y ∧
        (∀ i, 0 < y i) ∧ ∑ i, y i = n ∧ ∃ t : ℕ, ∏ i, (∑ d ∈ (y i).divisors, d) = t ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237049.main := by
  intro family rest k hk
  obtain ⟨B,hB,step⟩ := rest k hk
  obtain ⟨x,inj,hx,c,eq⟩ := family k B hk hB
  obtain ⟨N,hN,left⟩ := step x inj hx c eq
  refine ⟨N,hN,?_⟩
  intro n hn
  by_cases h : ∃ m : ℕ, 0 < m ∧ (∀ i, (x i).Coprime m) ∧ (∑ i, x i) * m = n
  · obtain ⟨m,hm,co,rfl⟩ := h
    refine ⟨fun i => x i * m, fun _ _ he => inj (Nat.eq_of_mul_eq_mul_right hm he),
      fun i => Nat.mul_pos (hx i).1 hm, (Finset.sum_mul ..).symm, c * (∑ d ∈ m.divisors, d), ?_⟩
    have he : ∀ i, (∑ d ∈ (x i * m).divisors, d) = c * ∑ d ∈ m.divisors, d := by
      intro i
      rw [(co i).sum_divisors_mul,eq]
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · exact left n hn h

end OMA.R_oeis_a237049_R1
