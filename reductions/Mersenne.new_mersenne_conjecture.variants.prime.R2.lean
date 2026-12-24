import FormalConjectures.Wikipedia.Mersenne
import Mathlib.Tactic.NormNum.Prime

/-! A finite verification and a cutoff reduction for the New Mersenne Conjecture. -/

namespace OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2

-- Credit: @bigdegenenergy

private lemma not_special_exception {p : ℕ} (hp : p = 11 ∨ p = 23) :
    ¬ Mersenne.Nat.IsSpecialForm p := by
  rintro ⟨k, hk⟩
  have hp' : p ≤ 23 := by omega
  have hk' : k < 5 := by
    by_contra! h
    have h2 : (2 : ℕ) ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
    have h4 : (4 : ℕ) ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) h
    norm_num at h2 h4
    rcases hk with hEq | hEq | hEq | hEq <;> omega
  interval_cases k <;> norm_num at hk <;> omega

/-- Up through 23 every odd prime exponent gives a Wagstaff prime. The Mersenne
primality and special-form tests both pass except at 11 and 23. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≤ 23 →
    ((mersenne p).Prime ↔ p ≠ 11 ∧ p ≠ 23) ∧
    (Mersenne.Nat.IsSpecialForm p ↔ p ≠ 11 ∧ p ≠ 23) ∧
    Mersenne.Nat.GivesWagstaffPrime p

/-- Open remainder: above 23, passing any pair of tests forces all three to pass. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 23 < p →
    (((mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p) ∨
     ((mersenne p).Prime ∧ Mersenne.Nat.IsSpecialForm p) ∨
     (Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p)) →
    (mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p

theorem main : H1 → H2 → type_of% @Mersenne.new_mersenne_conjecture.variants.prime := by
  intro hsmall hlarge p hp ho
  unfold Mersenne.NewMersenneConjectureStatement
  by_cases hb : p ≤ 23
  · obtain ⟨hm, hs, hw⟩ := hsmall p hp ho hb
    exact ⟨fun h => hs.mpr (hm.mp h.1), fun _ => hw, fun h => hm.mpr (hs.mp h.2)⟩
  · have tests := hlarge p hp ho (Nat.lt_of_not_ge hb)
    exact ⟨fun h => (tests (Or.inl h)).2.2,
      fun h => (tests (Or.inr (Or.inl h))).2.1,
      fun h => (tests (Or.inr (Or.inr h))).1⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The bounded case, with primality certificates and a finite special-form check. -/
lemma bounded_case : H1 := by
  intro p hp ho hb
  have hlo := hp.two_le
  have h11 := not_special_exception (p := 11) (Or.inl rfl)
  have h23 := not_special_exception (p := 23) (Or.inr rfl)
  interval_cases p <;> norm_num at hp <;> norm_num [Nat.odd_iff] at ho <;>
    norm_num [mersenne, Nat.odd_iff, Mersenne.Nat.GivesWagstaffPrime, h11, h23]
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩

end OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2
