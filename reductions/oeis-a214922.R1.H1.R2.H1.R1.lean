import OMAReductions.R_oeis_a214922_R1_H1_R2
import Mathlib.NumberTheory.SumTwoSquares

-- Reduction oeis-a214922.R1.H1.R2.H1.R1 of step oeis-a214922.R1.H1.R2.H1
--
-- Eliminates the two squares via Fermat's two-square characterization
-- (Nat.eq_sq_add_sq_iff), restricts cube shifts to even bases 2 * t (so
-- m - (2 * t) ^ 3 ≡ 1 (mod 8) is always locally admissible), and splits off
-- the finite band [4000000, 4000000000) (raising k from 125 to 198).

namespace OMA.R_oeis_a214922_R1_H1_R2_H1_R1

private lemma exists_sum_three_of_even_cube {m t : ℕ}
    (ht : (2 * t) ^ 3 ≤ m)
    (he : ∀ p ∈ (m - (2 * t) ^ 3).primeFactors, p % 4 = 3 →
      Even (padicValNat p (m - (2 * t) ^ 3))) :
    ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 3 := by
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr he
  exact ⟨x, y, 2 * t, by omega⟩

private lemma fermat_obstruction_of_not_sum_three {m t : ℕ}
    (ht : (2 * t) ^ 3 ≤ m)
    (hbad : ¬ ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 3) :
    ∃ p ∈ (m - (2 * t) ^ 3).primeFactors, p % 4 = 3 ∧
      ¬ Even (padicValNat p (m - (2 * t) ^ 3)) := by
  by_contra hall
  apply hbad
  apply exists_sum_three_of_even_cube ht
  intro p hp hp4
  by_contra hne
  exact hall ⟨p, hp, hp4, hne⟩

/-- Finite band [4,000,000, 4,000,000,000): every m ≡ 1 (mod 8) has an even-cube
shift whose prime factors p ≡ 3 (mod 4) all appear to even exponent. -/
def H1 : Prop :=
  ∀ m : ℕ, 4000000 ≤ m → m < 4000000000 → m % 8 = 1 →
    ∃ t : ℕ, (2 * t) ^ 3 ≤ m ∧
      ∀ p ∈ (m - (2 * t) ^ 3).primeFactors, p % 4 = 3 →
        Even (padicValNat p (m - (2 * t) ^ 3))

/-- Tail [4,000,000,000, (8 * (k + 1)) ^ 3) for k ≥ 198: fewer than k values
m ≡ 1 (mod 8) fail the even-cube Fermat two-square criterion. -/
def H2 : Prop :=
  ∀ k : ℕ, 198 ≤ k → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 1 ∧
      ∀ t : ℕ, (2 * t) ^ 3 ≤ m →
        ∃ p ∈ (m - (2 * t) ^ 3).primeFactors, p % 4 = 3 ∧
          ¬ Even (padicValNat p (m - (2 * t) ^ 3))) →
    S.card < k

theorem main : H1 → H2 → OMA.R_oeis_a214922_R1_H1_R2.H1 := by
  intro h₁ h₂ k hk S hS
  by_cases hne : S.Nonempty
  · have hge : ∀ m ∈ S, 4000000000 ≤ m := by
      intro m hm
      obtain ⟨hlo, _, hmod, hbad⟩ := hS m hm
      by_contra hlt
      have hlt' : m < 4000000000 := Nat.lt_of_not_ge hlt
      obtain ⟨t, ht, he⟩ := h₁ m hlo hlt' hmod
      exact hbad (exists_sum_three_of_even_cube ht he)
    obtain ⟨m₀, hm₀⟩ := hne
    have h4b : 4000000000 ≤ m₀ := hge m₀ hm₀
    have hlt₀ : m₀ < (8 * (k + 1)) ^ 3 := (hS m₀ hm₀).2.1
    have hk' : 198 ≤ k := by
      by_contra hsmall
      have hle : (8 * (k + 1)) ^ 3 ≤ (8 * 198) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      omega
    refine h₂ k hk' S ?_
    intro m hm
    obtain ⟨_, hlt, hmod, hbad⟩ := hS m hm
    exact ⟨hge m hm, hlt, hmod, fun t ht => fermat_obstruction_of_not_sum_three ht hbad⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

end OMA.R_oeis_a214922_R1_H1_R2_H1_R1
