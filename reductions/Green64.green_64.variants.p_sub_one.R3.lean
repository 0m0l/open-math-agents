import FormalConjectures.GreensOpenProblems.«64»

-- Reduction Green64.green_64.variants.p_sub_one.R3 of problem Green64.green_64.variants.p_sub_one
-- Any fixed 2-adic level. Write p - 1 = 2 ^ j * m with m odd, so that
-- Omega (p - 1) = j + Omega m. H1 asks for one level j at which infinitely many primes
-- 2 ^ j * m + 1 with m odd have j + Omega m odd. H2 is the bookkeeping identity
-- Omega (2 ^ j * m) = j + Omega m. Reduction R2 of the same problem is the level j = 1 only
-- (there j + Omega m is odd exactly when Omega m is even); here H1 is weaker, since any single
-- level is enough: for example the primes 4 * q + 1 with q prime (level 2), or the primes
-- 8 * m + 1 with Omega m even (level 3), would do. H1 carries the whole parity obstruction.

namespace OMA.R_Green64_green_64_variants_p_sub_one_R3

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

def H1 : Prop :=
  ∃ j : ℕ, {m : ℕ | Odd m ∧ (2 ^ j * m + 1).Prime ∧ Odd (j + Ω m)}.Infinite

def H2 : Prop :=
  ∀ j m : ℕ, Odd m → Ω (2 ^ j * m) = j + Ω m

theorem main : H1 → H2 → type_of% @Green64.green_64.variants.p_sub_one := by
  rintro ⟨j, hinf⟩ h2
  have hinj : Set.InjOn (fun m : ℕ => 2 ^ j * m + 1)
      {m : ℕ | Odd m ∧ (2 ^ j * m + 1).Prime ∧ Odd (j + Ω m)} := by
    intro a _ b _ hab
    have h : 2 ^ j * a = 2 ^ j * b := Nat.add_right_cancel hab
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero j two_ne_zero)) h
  refine (hinf.image hinj).mono ?_
  rintro p ⟨m, ⟨hm, hp, hodd⟩, rfl⟩
  refine ⟨hp, ?_⟩
  rw [Nat.add_sub_cancel, h2 j m hm]
  exact hodd

end OMA.R_Green64_green_64_variants_p_sub_one_R3
