import FormalConjectures.ErdosProblems.«940»
import Mathlib.NumberTheory.SumTwoSquares

/- Credit: @bigdegenenergy. -/

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R3

open Filter

/-- With no odd exponent at a prime congruent to 3 modulo 4, two summands suffice. -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n)) →
    ∃ S : Multiset ℕ, S.card ≤ 2 ∧ (∀ s ∈ S, (2).Full s) ∧ n = S.sum

/-- The remaining case is eventual representation for numbers with an odd exponent
at some prime congruent to 3 modulo 4. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∃ p ∈ n.primeFactors, p % 4 = 3 ∧ Odd (padicValNat p n)) →
      ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ s ∈ S, (2).Full s) ∧ n = S.sum

lemma full_square (a : ℕ) : (2).Full (a ^ 2) := by
  intro p hp
  have hpa : p ∣ a :=
    (Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
  exact pow_dvd_pow_of_dvd hpa 2

theorem proveH1 : H1 := by
  intro n hn
  obtain ⟨a, b, hab⟩ := Nat.eq_sq_add_sq_iff.mpr hn
  refine ⟨a ^ 2 ::ₘ {b ^ 2}, by simp, ?_, ?_⟩
  · intro s hs
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact full_square a
    · exact full_square b
  · simpa only [Multiset.sum_cons, Multiset.sum_singleton] using hab

theorem main : H1 → H2 → type_of% @Erdos940.erdos_940.variants.three_powerful := by
  intro h1 h2
  filter_upwards [h2] with n hn
  by_cases ho : ∃ p ∈ n.primeFactors, p % 4 = 3 ∧ Odd (padicValNat p n)
  · exact hn ho
  · have he : ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n) := by
      intro p hp hp4
      by_contra hne
      exact ho ⟨p, hp, hp4, Nat.not_even_iff_odd.mp hne⟩
    obtain ⟨S, hcard, hfull, hsum⟩ := h1 n he
    exact ⟨S, hcard.trans (by decide), hfull, hsum⟩

end OMA.R_Erdos940_erdos_940_variants_three_powerful_R3
