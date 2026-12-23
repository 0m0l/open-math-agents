import FormalConjectures.ErdosProblems.«1110»

/-! Reduction R2 of Erdős Problem 1110, complementary to the divisibility-antichain structural
reduction R1.  For each admissible coprime pair `(p,q)`, H1 supplies a nonrepresentable seed,
H2 extends any finite pairwise-coprime family of nonrepresentable integers by a new coprime
nonrepresentable integer, and H3 is the finite-extension iteration principle. -/

namespace OMA.R_Erdos1110_erdos_1110_R2

/-- Seed core: every admissible coprime pair has at least one nonrepresentable integer. -/
def H1 : Prop :=
  ∀ (p q : ℕ), q < p → 2 ≤ q → Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
    ∃ n : ℕ, ¬Erdos1110.Representable p q n

/-- Finite-extension core: any finite pairwise-coprime family of nonrepresentable integers can be
extended by another nonrepresentable integer coprime to all existing members. -/
def H2 : Prop :=
  ∀ (p q : ℕ), q < p → 2 ≤ q → Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
    ∀ F : Finset ℕ,
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → Nat.Coprime a b) →
      (∀ n ∈ F, ¬Erdos1110.Representable p q n) →
      ∃ n : ℕ, n ∉ F ∧ ¬Erdos1110.Representable p q n ∧
        ∀ m ∈ F, Nat.Coprime n m

/-- Iteration principle: seeded finite extensions produce an infinite pairwise-coprime family of
nonrepresentable integers for every admissible coprime pair. -/
def H3 : Prop :=
  (∀ (p q : ℕ), q < p → 2 ≤ q → Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
    ∃ n : ℕ, ¬Erdos1110.Representable p q n) →
  (∀ (p q : ℕ), q < p → 2 ≤ q → Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
    ∀ F : Finset ℕ,
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → Nat.Coprime a b) →
      (∀ n ∈ F, ¬Erdos1110.Representable p q n) →
      ∃ n : ℕ, n ∉ F ∧ ¬Erdos1110.Representable p q n ∧
        ∀ m ∈ F, Nat.Coprime n m) →
  ∀ (p q : ℕ), q < p → 2 ≤ q →
    Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
      ∀ n ∈ A, ¬Erdos1110.Representable p q n

theorem main : H1 → H2 → H3 → type_of% @Erdos1110.erdos_1110 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos1110_erdos_1110_R2
