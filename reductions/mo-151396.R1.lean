import OMAStatements.S_mo_151396
import Mathlib.Algebra.Polynomial.Derivative

namespace OMA.R_mo_151396_R1

open Classical OMA.S_mo_151396 Polynomial

-- The curve with conductor 1600 is the rank-one base case.
def H1 : Prop :=
    let E := fermatCurve 5
    let modulus : ℕ := 1
    ∃ e : TateShafarevichClasses E ≃ ZMod modulus × ZMod modulus,
      ∀ c d : LocalCocycles E, ∃ s : LocalCocycles E,
        (∀ g, s.val g = c.val g + d.val g) ∧
        e (shaClass s) = e (shaClass c) + e (shaClass d)

-- Nomoto's integral polynomials and the Fermat-prime congruence.
def H2 : Prop :=
  ∃ f : ℕ → Polynomial ℤ, f 0 = 1 ∧ f 1 = 2*X+3 ∧
    (∀ n : ℕ,
      let j : Polynomial ℤ := (n+1 : ℕ)
      f (n+2) = (4*j+1)*(2*X+3)*f (n+1)
        - 12*(X+1)*(X+2)*derivative (f (n+1))
        - 2*j*(2*j-1)*(X^2+3*X+3)*f n) ∧
    ∀ k : ℕ, 2 ≤ k → (fermatNumber k).Prime →
      let p := fermatNumber k
      ((eval 0 (f (3*(p-1)/8)) : ℤ) : ZMod p)^4 = ((2 : ZMod p)^k)^4

-- The arithmetic implication for primes a²+1 and arbitrary candidate exponents.
def H3 : Prop :=
  ∀ f : ℕ → Polynomial ℤ, f 0 = 1 → f 1 = 2*X+3 →
    (∀ n : ℕ,
      let j : Polynomial ℤ := (n+1 : ℕ)
      f (n+2) = (4*j+1)*(2*X+3)*f (n+1)
        - 12*(X+1)*(X+2)*derivative (f (n+1))
        - 2*j*(2*j-1)*(X^2+3*X+3)*f n) →
    ∀ (p a m : ℕ), p.Prime → p = a^2+1 → 4 ∣ a → ¬ 3 ∣ a →
      (p = 17 ∨ p = 257 ∨ p = 65537 ∨ 2^32 ≤ p) →
      1 ≤ m → (2^m)^2 < p →
      ((eval 0 (f (3*(p-1)/8)) : ℤ) : ZMod p)^4 = ((2 : ZMod p)^(m+1))^4 →
    let E := fermatCurve p
    let modulus : ℕ := 2^m
    ∃ e : TateShafarevichClasses E ≃ ZMod modulus × ZMod modulus,
      ∀ c d : LocalCocycles E, ∃ s : LocalCocycles E,
        (∀ g, s.val g = c.val g + d.val g) ∧
        e (shaClass s) = e (shaClass c) + e (shaClass d)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_151396.main := by
  intro hbase hrec hspecial k hk hp
  by_cases h : k = 1
  · subst k
    exact hbase
  · have hk' : 2 ≤ k := by omega
    obtain ⟨f, hf0, hf1, hfstep, hcong⟩ := hrec
    let m := k-1
    let a := 2^(2^m)
    have hsucc : m+1 = k := by dsimp [m]; omega
    have hexp : 2^k = 2^m * 2 := by rw [← hsucc, pow_succ]
    have hform : fermatNumber k = a^2+1 := by
      change 2 ^ (2 ^ k) + 1 = (2 ^ (2 ^ m)) ^ 2 + 1
      rw [hexp, pow_mul]
    have htwo : 2 ≤ 2 ^ m := by
      have hm : 1 ≤ m := by dsimp [m]; omega
      exact Nat.pow_le_pow_right (n := 2) (by decide) hm
    have hfour : 4 ∣ a := Nat.pow_dvd_pow 2 htwo
    have hthree : ¬3 ∣ a := by
      intro hdvd
      have hn : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hdvd
      exact (by decide : ¬3 ∣ 2) hn
    have hbound : (2^m)^2 < fermatNumber k := by
      rw [hform]
      apply Nat.lt_succ_of_le
      apply Nat.pow_le_pow_left
      exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt Nat.lt_two_pow_self)
    have hrange : fermatNumber k = 17 ∨ fermatNumber k = 257 ∨
        fermatNumber k = 65537 ∨ 2^32 ≤ fermatNumber k := by
      by_cases hk2 : k = 2
      · exact Or.inl (hk2 ▸ rfl)
      by_cases hk3 : k = 3
      · exact Or.inr (Or.inl (hk3 ▸ rfl))
      by_cases hk4 : k = 4
      · exact Or.inr (Or.inr (Or.inl (hk4 ▸ rfl)))
      right; right; right
      have h5 : 5 ≤ k := by omega
      have he : 2^5 ≤ 2^k := Nat.pow_le_pow_right (by decide) h5
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) he) (Nat.le_succ _)
    apply hspecial f hf0 hf1 hfstep (fermatNumber k) a m hp hform hfour hthree hrange _ hbound
    · simpa only [hsucc] using hcong k hk' hp
    · dsimp [m]; omega

end OMA.R_mo_151396_R1
