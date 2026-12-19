import OMAReductions.R_oeis_a343387_R1

/-!
# A343387. Descent in the number of exceptional primes

A stage k writes either residual as a binary norm times k distinct primes
of class 5 or 7 modulo 8. The shift and the choice of residual may change
with every improvement. The first step is known for all sufficiently large
integers by a weighted sieve, and on an explicit initial range by calculation.
The gap between the two ranges and the descent steps are open.
-/

namespace OMA.R_oeis_a343387_R1_H2_R2

/-- Start with at most six exceptional primes and an even count. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n →
    let stage (k : ℕ) : Prop :=
      ∃ (z x y : ℕ) (P : Finset ℕ), 0 < z ∧ z^4/8 ≤ n ∧ P.card = k ∧
        (∀ p ∈ P, Nat.Prime p ∧ (p%8=5 ∨ p%8=7)) ∧
        let t := (∏ p ∈ P, p) * (x^2 + 2*y^2)
        n - z^4/8 = t ∨ 2*(n - z^4/8)+1 = t
    stage 0 ∨ stage 2 ∨ stage 4 ∨ stage 6

/-- Escape a configuration with six exceptional primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    let stage (k : ℕ) : Prop :=
      ∃ (z x y : ℕ) (P : Finset ℕ), 0 < z ∧ z^4/8 ≤ n ∧ P.card = k ∧
        (∀ p ∈ P, Nat.Prime p ∧ (p%8=5 ∨ p%8=7)) ∧
        let t := (∏ p ∈ P, p) * (x^2 + 2*y^2)
        n - z^4/8 = t ∨ 2*(n - z^4/8)+1 = t
    stage 6 → stage 0 ∨ stage 2 ∨ stage 4

/-- Escape a configuration with four exceptional primes. -/
def H3 : Prop :=
  ∀ n : ℕ, 300 < n →
    let stage (k : ℕ) : Prop :=
      ∃ (z x y : ℕ) (P : Finset ℕ), 0 < z ∧ z^4/8 ≤ n ∧ P.card = k ∧
        (∀ p ∈ P, Nat.Prime p ∧ (p%8=5 ∨ p%8=7)) ∧
        let t := (∏ p ∈ P, p) * (x^2 + 2*y^2)
        n - z^4/8 = t ∨ 2*(n - z^4/8)+1 = t
    stage 4 → stage 0 ∨ stage 2

/-- Remove the final pair of exceptional primes. -/
def H4 : Prop :=
  ∀ n : ℕ, 300 < n →
    let stage (k : ℕ) : Prop :=
      ∃ (z x y : ℕ) (P : Finset ℕ), 0 < z ∧ z^4/8 ≤ n ∧ P.card = k ∧
        (∀ p ∈ P, Nat.Prime p ∧ (p%8=5 ∨ p%8=7)) ∧
        let t := (∏ p ∈ P, p) * (x^2 + 2*y^2)
        n - z^4/8 = t ∨ 2*(n - z^4/8)+1 = t
    stage 2 → stage 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a343387_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  have h0 := h4 n hn
  have h24 := h3 n hn
  have h46 := h2 n hn
  have h6 := h1 n hn
  let stage (k : ℕ) : Prop :=
    ∃ (z x y : ℕ) (P : Finset ℕ), 0 < z ∧ z^4/8 ≤ n ∧ P.card = k ∧
      (∀ p ∈ P, Nat.Prime p ∧ (p%8=5 ∨ p%8=7)) ∧
      let t := (∏ p ∈ P, p) * (x^2 + 2*y^2)
      n - z^4/8 = t ∨ 2*(n - z^4/8)+1 = t
  have a4 : stage 0 ∨ stage 2 ∨ stage 4 := by
    rcases h6 with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    exact h46 h
  have a2 : stage 0 ∨ stage 2 := by
    rcases a4 with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    exact h24 h
  have a0 : stage 0 := a2.elim id h0
  obtain ⟨z,x,y,P,hz,hle,hc,_,he⟩ := a0
  have hP : P = ∅ := Finset.card_eq_zero.mp hc
  simp only [hP,Finset.prod_empty,one_mul] at he
  rcases he with h|h
  · by_cases hy : y = 0
    · simp [hy] at h
      exact ⟨x,1,z,by decide,hz,by omega⟩
    refine ⟨x,2*y,z,by omega,hz,?_⟩
    have hs : (2*y)^2 = 2*(2*y^2) := by ring
    omega
  · refine ⟨y,x,z,?_,hz,by omega⟩
    by_contra! hx
    have hx0 : x=0 := by omega
    simp [hx0] at h
    omega

end OMA.R_oeis_a343387_R1_H2_R2
