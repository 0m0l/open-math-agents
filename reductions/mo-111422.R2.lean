import OMAStatements.S_mo_111422
import Mathlib

/-!
Credit: @bigdegenenergy.

A prime divisor `q` of `2 ^ p - 1` gives a local obstruction if `p ^ 2` does
not divide `q - 1`: a root modulo `q` would have multiplicative order `p ^ 2`.
The open remainder is the case in which every prime divisor is `1` modulo `p ^ 2`.
-/

namespace OMA.R_mo_111422_R2

/-- The local nonresidue criterion at a prime divisor with `p ^ 2 ∤ q - 1`. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q ∣ (2 ^ p - 1) → ¬ (p ^ 2 ∣ q - 1) →
    ∀ y : ZMod q, y ^ p ≠ 2

/-- The complementary case, when no prime divisor gives the order obstruction. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (∀ q : ℕ, q.Prime → q ∣ (2 ^ p - 1) → p ^ 2 ∣ q - 1) →
    ∀ x : ZMod (2 ^ p - 1), x ^ p ≠ 2

/-- A hypothetical local root has order `p ^ 2`, which must divide `q - 1`. -/
theorem h1_proof : H1 := by
  intro p q hp hq hdiv hnd y hy
  letI : Fact q.Prime := ⟨hq⟩
  have hpos : 1 ≤ (2 : ℕ) ^ p := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).2 hdiv
  have htwo : (2 : ZMod q) ^ p = 1 := by
    have hc := congrArg (fun a : ℕ => (a : ZMod q)) (Nat.sub_add_cancel hpos)
    simpa [hz] using hc.symm
  have htwo_ne_one : (2 : ZMod q) ≠ 1 := by
    intro heq
    have heq' : (1 : ZMod q) + 1 = 1 + 0 := by
      simpa only [one_add_one_eq_two, add_zero] using heq
    exact one_ne_zero (add_left_cancel heq')
  have hy2 : y ^ (p ^ 2) = 1 := by
    rw [pow_two, pow_mul, hy, htwo]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at hy2
    exact zero_ne_one hy2
  obtain ⟨k, hk, horder⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hy2)
  have hk2 : k = 2 := by
    by_contra hn
    have hcases : k = 0 ∨ k = 1 := by omega
    have hsmall : orderOf y ∣ p := by
      rcases hcases with h | h
      · rw [horder, h, pow_zero]
        exact one_dvd p
      · rw [horder, h, pow_one]
    exact htwo_ne_one (hy.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hsmall))
  apply hnd
  rw [← hk2, ← horder]
  exact ZMod.orderOf_dvd_card_sub_one hy0

/-- Reduce a putative root modulo a witnessing prime, or use the open remainder. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_111422.main := by
  intro h1 h2 p hp x hx
  by_cases hall : ∀ q : ℕ, q.Prime → q ∣ (2 ^ p - 1) → p ^ 2 ∣ q - 1
  · exact h2 p hp hall x hx
  · push_neg at hall
    obtain ⟨q, hq, hdiv, hnd⟩ := hall
    let f := ZMod.castHom hdiv (ZMod q)
    have hy : (f x) ^ p = 2 := by
      simpa only [map_pow, map_ofNat] using congrArg f hx
    exact h1 p q hp hq hdiv hnd (f x) hy

end OMA.R_mo_111422_R2
