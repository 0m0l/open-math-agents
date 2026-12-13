import OMAStatements.S_oeis_a398403
import Mathlib

/-! A five-polynomial instance of Schinzel's hypothesis H. Every polynomial
has constant coefficient 1, so t=0 witnesses admissibility for every prime.
The second step is finite algebra (irreducibility over the rationals). -/
namespace OMA.R_oeis_a398403_R2
open Polynomial OMA.S_oeis_a398403

/-- Schinzel's hypothesis H restricted to five primitive polynomials with
nonnegative integer coefficients. The no-fixed-prime condition is explicit. -/
def H1 : Prop := ∀ F : Fin 5 → ℕ[X],
  (∀ i, 0 < (F i).natDegree) →
  (∀ i, Irreducible ((F i).map (Nat.castRingHom ℚ))) →
  (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ (F i).eval t) →
  ∀ B : ℕ, ∃ t : ℕ, B < t ∧ ∀ i, ((F i).eval t).Prime

/-- Irreducibility of the actual five integer polynomials over ℚ. -/
def H2 : Prop :=
  let F : Fin 5 → ℕ[X] := ![1+18*X,
      1+12*X+108*X^2,
      1+18*X+162*X^2,
      1+12*X+180*X^2+1296*X^3+5832*X^4,
      1+8*X+120*X^2+864*X^3+3888*X^4]
  ∀ i, Irreducible ((F i).map (Nat.castRingHom ℚ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398403.main := by
  intro schinzel irr B
  let F : Fin 5 → ℕ[X] := ![1+18*X,
      1+12*X+108*X^2,
      1+18*X+162*X^2,
      1+12*X+180*X^2+1296*X^3+5832*X^4,
      1+8*X+120*X^2+864*X^3+3888*X^4]
  have evzero (i : Fin 5) : (F i).eval 0=1 := by
    fin_cases i <;> norm_num [F]
  have positive (i : Fin 5) : 0 < (F i).natDegree := by
    by_contra! h
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have h1 := congrArg (fun f : ℕ[X] => f.eval 1) he
    have h0 := congrArg (fun f : ℕ[X] => f.eval 0) he
    simp only [eval_C] at h0 h1
    rw [← h0] at h1
    fin_cases i <;> norm_num [F] at h1
  have admissible (p : ℕ) (hp : p.Prime) : ∃ t : ℕ, ∀ i, ¬ p ∣ (F i).eval t := by
    refine ⟨0, fun i => ?_⟩
    rw [evzero]
    exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  obtain ⟨t,ht,h⟩ := schinzel F positive irr admissible B
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  change ((1+18*X : ℕ[X]).eval t).Prime at h0
  change ((1+12*X+108*X^2 : ℕ[X]).eval t).Prime at h1
  change ((1+18*X+162*X^2 : ℕ[X]).eval t).Prime at h2
  change ((1+12*X+180*X^2+1296*X^3+5832*X^4 : ℕ[X]).eval t).Prime at h3
  change ((1+8*X+120*X^2+864*X^3+3888*X^4 : ℕ[X]).eval t).Prime at h4
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_natCast] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  let r := 1+18*t
  let s := 1+12*t+108*t^2
  refine ⟨r,s,by dsimp [r]; omega,h0,by dsimp [r,s]; ring,?_,?_⟩
  · refine ⟨⟨r,r,h0,h0,by ring⟩,⟨2,1+18*t+162*t^2,Nat.prime_two,h2,?_⟩,
      ⟨3,s,Nat.prime_three,h1,?_⟩⟩ <;> dsimp [r,s] <;> ring
  · refine ⟨⟨s,s,h1,h1,by ring⟩,
      ⟨2,1+12*t+180*t^2+1296*t^3+5832*t^4,Nat.prime_two,h3,?_⟩,
      ⟨3,1+8*t+120*t^2+864*t^3+3888*t^4,Nat.prime_three,h4,?_⟩⟩ <;> dsimp [s] <;> ring

end OMA.R_oeis_a398403_R2
