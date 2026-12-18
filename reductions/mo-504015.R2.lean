import OMAStatements.S_mo_504015
import Mathlib

/-!
Credit: @bigdegenenergy.

If `q ≡ 3 (mod 4)` and `p = 2*q+1` is prime, quadratic reciprocity makes
`q` a nonsquare modulo `p`: both primes are `3 (mod 4)`, and `p` is `1`
modulo `q`. The only possible orders are `1`, `2`, `q`, and `2*q`.
Euler's criterion excludes the orders dividing `q`, and `q` is not `±1`
modulo `p`, so its order is `2*q`. The complementary primes are left open.
-/

namespace OMA.R_mo_504015_R2

/-- The Sophie Germain prime case with `q ≡ 3 (mod 4)`, with the witness fixed. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 4 = 3 → (2 * q + 1).Prime →
    orderOf (q : ZMod (2 * q + 1)) = 2 * q

/-- The open remainder: primes outside the case with this explicit witness. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → (q % 4 ≠ 3 ∨ ¬ (2 * q + 1).Prime) →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1

/-- Quadratic reciprocity and Euler's criterion certify the explicit witness. -/
theorem special_case : H1 := by
  intro q hq hq4 hp
  let p : ℕ := 2 * q + 1
  change p.Prime at hp
  change orderOf (q : ZMod p) = 2 * q
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hq2 := hq.two_le
  have hp4 : p % 4 = 3 := by dsimp [p]; omega
  have hc : ((p : ℤ) : ZMod q) = 1 := by
    push_cast
    simp [p, Nat.cast_add, Nat.cast_mul]
  have hs : legendreSym q p = 1 := by
    calc
      legendreSym q p = legendreSym q 1 := by
        unfold legendreSym
        rw [hc, Int.cast_one]
      _ = 1 := legendreSym.at_one q
  have hns : ¬ IsSquare (q : ZMod p) := by
    apply (legendreSym.eq_neg_one_iff' p).mp
    rw [legendreSym.quadratic_reciprocity_three_mod_four hq4 hp4, hs]
  have hz : ∀ n : ℕ, n < p → (n : ZMod p) = 0 → n = 0 := by
    intro n hn he
    simpa only [ZMod.val_natCast_of_lt hn, ZMod.val_zero] using congrArg ZMod.val he
  have h0 : (q : ZMod p) ≠ 0 := fun he => hq.ne_zero (hz q (by dsimp [p]; omega) he)
  have hnq : (q : ZMod p) ^ q ≠ 1 := by
    intro he
    apply hns
    apply (ZMod.euler_criterion p h0).2
    have hh : p / 2 = q := by dsimp [p]; omega
    rwa [hh]
  have hn2 : (q : ZMod p) ^ 2 ≠ 1 := by
    intro he
    have hh : (q : ZMod p) ^ 2 = (1 : ZMod p) ^ 2 := by simpa only [one_pow] using he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
    · have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (show q < p by dsimp [p]; omega), ZMod.val_one] at hv
      omega
    · have hv : ((q + 1 : ℕ) : ZMod p) = 0 := by simp [h]
      have hn := hz (q + 1) (by dsimp [p]; omega) hv
      omega
  have hd := ZMod.orderOf_dvd_card_sub_one h0
  have hp' : p - 1 = 2 * q := by simp [p]
  rw [hp'] at hd
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl
  · have hdq : orderOf (q : ZMod p) ∣ q := by simpa [hab] using hb
    exact (hnq (orderOf_dvd_iff_pow_eq_one.mp hdq)).elim
  · rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
    · have hd2 : orderOf (q : ZMod p) ∣ 2 := by simp [hab]
      exact (hn2 (orderOf_dvd_iff_pow_eq_one.mp hd2)).elim
    · exact hab

theorem main : H1 → H2 → type_of% @OMA.S_mo_504015.main := by
  intro h1 h2 q hq
  by_cases h4 : q % 4 = 3
  · by_cases hp : (2 * q + 1).Prime
    · refine ⟨2 * q + 1, hp, by omega, ?_⟩
      simpa using h1 q hq h4 hp
    · exact h2 q hq (Or.inr hp)
  · exact h2 q hq (Or.inl h4)

end OMA.R_mo_504015_R2
