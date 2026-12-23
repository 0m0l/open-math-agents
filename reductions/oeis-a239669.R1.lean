import OMAStatements.S_oeis_a239669
import Mathlib

/-! The lower half amounts to a uniform bound away from the six small primes.
For the upper half, one admissible prime triple suffices for each value. -/

namespace OMA.R_oeis_a239669_R1

open OMA.S_oeis_a239669 ArithmeticFunction
open scoped ArithmeticFunction.Omega

private theorem triple_count {j t : ℕ} (ht : t.Prime) (hq : (6*2^j*t+1).Prime) :
    Ω (12*2^j*t) + Ω (12*2^j*t+2) = 6+j := by
  have twelve : Ω 12=3 := by
    rw [show (12:ℕ)=2^2*3 by decide, cardFactors_mul (by decide) (by decide),
      cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime Nat.prime_three]
  have he : 12*2^j*t+2 = 2*(6*2^j*t+1) := by ring
  rw [he, cardFactors_mul (by positivity) ht.ne_zero,
    cardFactors_mul (by decide) (pow_ne_zero _ (by decide)),
    cardFactors_mul (by decide) hq.ne_zero, cardFactors_apply_prime hq,
    cardFactors_apply_prime ht, cardFactors_apply_prime Nat.prime_two,
    cardFactors_apply_prime_pow Nat.prime_two, twelve]
  omega

/-- Beyond 13 the two even neighbors contribute at least six factors. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 13 < p → 6 ≤ Ω (p-1) + Ω (p+1)

/-- The indicated family of three linear forms simultaneously takes arbitrarily large prime values. -/
def H2 : Prop := ∀ j B : ℕ, ∃ t : ℕ, B < t ∧ t.Prime ∧
  (6*2^j*t+1).Prime ∧ (12*2^j*t+1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239669.main := by
  intro small triples
  constructor
  · intro v hv
    apply (Set.finite_Iic 13).subset
    intro n hn
    obtain ⟨hn, ha⟩ := hn
    change n ≤ 13
    by_contra! large
    have lower := Nat.add_two_le_nth_prime (n-1)
    have h := small _ (Nat.prime_nth_prime (n-1)) (by omega)
    change Ω (Nat.nth Nat.Prime (n-1)-1) + Ω (Nat.nth Nat.Prime (n-1)+1) = v at ha
    omega
  · intro v hv
    intro finite
    obtain ⟨B,hB⟩ := finite.bddAbove
    let j := v-6
    obtain ⟨t,htb,ht,hq,hp⟩ := triples j (Nat.nth Nat.Prime B)
    let p := 12*2^j*t+1
    let m := Nat.count Nat.Prime p
    have hr : Nat.nth Nat.Prime m = p := Nat.nth_count hp
    have mul : t ≤ 12*2^j*t := Nat.le_mul_of_pos_left _ (by positivity)
    have index : B < m := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp (by
      rw [hr]
      dsimp only [p]
      exact htb.trans (Nat.lt_succ_of_le mul))
    have hmember : m+1 ∈ {n : ℕ | 1 ≤ n ∧ a n = v} := by
      refine ⟨by omega, ?_⟩
      simp only [a,Nat.add_sub_cancel,hr,p]
      simpa only [Nat.add_sub_cancel, Nat.add_assoc] using
        (triple_count ht hq).trans (show 6+j=v by dsimp [j]; omega)
    have upper := hB hmember
    change m+1 ≤ B at upper
    omega

end OMA.R_oeis_a239669_R1
