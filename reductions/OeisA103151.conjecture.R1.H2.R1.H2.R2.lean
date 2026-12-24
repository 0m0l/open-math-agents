import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1
import Mathlib.Tactic

-- Reduction OeisA103151.conjecture.R1.H2.R1.H2.R2 of step OeisA103151.conjecture.R1.H2.R1.H2
-- Credit: @EN1AK

/-!
A decomposition in the odd case has the normalized form
`p = 6 * u + 5`, `q = 12 * v + 1`, `u + v = k`, apart from the explicit
witnesses involving the prime three.  After disposing of witnesses with
`u < 32` or `v < 32`, we split the remaining tail by the parity of `k`.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2

open OeisA103151

/-- Tail of the odd Lemoine case with even pair index. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 2 = 0 → ¬ (12 * k + 5).Prime →
    (∀ u v : ℕ, u + v = k → (u < 32 ∨ v < 32) →
      ¬ ((6 * u + 5).Prime ∧ (12 * v + 1).Prime)) →
    ∃ u v : ℕ, u + v = k ∧
      32 ≤ u ∧ 32 ≤ v ∧ (6 * u + 5).Prime ∧ (12 * v + 1).Prime

/-- Tail of the odd Lemoine case with odd pair index. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 2 = 1 → ¬ (12 * k + 5).Prime →
    (∀ u v : ℕ, u + v = k → (u < 32 ∨ v < 32) →
      ¬ ((6 * u + 5).Prime ∧ (12 * v + 1).Prime)) →
    ∃ u v : ℕ, u + v = k ∧
      32 ≤ u ∧ 32 ≤ v ∧ (6 * u + 5).Prime ∧ (12 * v + 1).Prime

lemma count_pos_iff (n : ℕ) :
    1 ≤ a n ↔ ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ 2 * p + q = 2 * n + 1 := by
  unfold a
  rw [← Nat.lt_iff_add_one_le, Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨_, hpPrime, hpOdd, hpLe, hqPrime⟩ := Finset.mem_filter.mp hp
    exact ⟨p, 2 * n + 1 - 2 * p, hpPrime, hpOdd, hqPrime, by omega⟩
  · rintro ⟨p, q, hp, hpOdd, hq, hs⟩
    have hq2 := hq.two_le
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpOdd, by omega, ?_⟩⟩
    have hqeq : 2 * n + 1 - 2 * p = q := by omega
    simpa only [hqeq] using hq

private lemma prime_mod_six {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hodd := hp.eq_two_or_odd.resolve_left h2
  have hno : p % 3 ≠ 0 := by
    intro h
    have hd := (Nat.prime_def.mp hp).2 3 (Nat.dvd_of_mod_eq_zero h)
    exact h3 (hd.resolve_left (by decide)).symm
  omega

private lemma pair_mod_six {n p q : ℕ} (hn : n % 3 = 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq : q.Prime) (hq3 : q ≠ 3)
    (hs : 2 * p + q = 2 * n + 1) : p % 6 = 5 ∧ q % 6 = 1 := by
  have hpmod := prime_mod_six hp hp2 hp3
  have hqmod := prime_mod_six hq (by omega) hq3
  omega

/-- Exact normalization of the odd case, including the use of three. -/
lemma odd_index_iff (k : ℕ) :
    1 ≤ a (6 * k + 5) ↔ (12 * k + 5).Prime ∨
      ∃ u v : ℕ, u + v = k ∧ (6 * u + 5).Prime ∧ (12 * v + 1).Prime := by
  rw [count_pos_iff]
  constructor
  · rintro ⟨p, q, hp, hp2, hq, hs⟩
    by_cases hp3 : p = 3
    · exact Or.inl ((show q = 12 * k + 5 by omega) ▸ hq)
    have hq3 : q ≠ 3 := by
      have hpOdd := hp.eq_two_or_odd.resolve_left hp2
      omega
    obtain ⟨hpmod, _⟩ := pair_mod_six (by omega) hp hp2 hp3 hq hq3 hs
    have hqmod : q % 12 = 1 := by omega
    have hpEq : 6 * (p / 6) + 5 = p := by omega
    have hqEq : 12 * (q / 12) + 1 = q := by omega
    exact Or.inr ⟨p / 6, q / 12, by omega, hpEq.symm ▸ hp, hqEq.symm ▸ hq⟩
  · rintro (hq | ⟨u, v, huv, hp, hq⟩)
    · exact ⟨3, 12 * k + 5, Nat.prime_three, by decide, hq, by omega⟩
    · exact ⟨6 * u + 5, 12 * v + 1, hp, by omega, hq, by omega⟩

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R1.H2 := by
  intro hEven hOdd n _hn hnmod _hncomp hnparity
  change 1 ≤ a n
  let k := n / 6
  have he : n = 6 * k + 5 := by dsimp [k]; omega
  rw [he, odd_index_iff]
  by_cases hthree : (12 * k + 5).Prime
  · exact Or.inl hthree
  right
  by_cases hsmallPair : ∃ u v : ℕ, u + v = k ∧ (u < 32 ∨ v < 32) ∧
      (6 * u + 5).Prime ∧ (12 * v + 1).Prime
  · obtain ⟨u, v, heq, _, hp, hq⟩ := hsmallPair
    exact ⟨u, v, heq, hp, hq⟩
  have hnoSmall : ∀ u v : ℕ, u + v = k → (u < 32 ∨ v < 32) →
      ¬ ((6 * u + 5).Prime ∧ (12 * v + 1).Prime) := by
    intro u v heq hrange hpq
    exact hsmallPair ⟨u, v, heq, hrange, hpq⟩
  have hkpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hkpar with hkpar | hkpar
  · obtain ⟨u, v, heq, _, _, hp, hq⟩ := hEven k hkpar hthree hnoSmall
    exact ⟨u, v, heq, hp, hq⟩
  · obtain ⟨u, v, heq, _, _, hp, hq⟩ := hOdd k hkpar hthree hnoSmall
    exact ⟨u, v, heq, hp, hq⟩

end OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2
