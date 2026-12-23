import OMAReductions.R_oeis_a082991_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27e49af5d5533844ff8ac2ad2115b78a694ce4c8/proofs/oeis-a082991.R1.H2.R1.H1.lean
-- The eventual period is global by the established natural-multiple law for Periodic.
open OMA.S_oeis_a082991 Function
namespace AlternatingPeriod

private def f (x : ℕ) := (ArithmeticFunction.sigma 1 x).totient

private lemma even_step (x k : ℕ) : u x (2*k) = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, u, if_neg (show ¬ (2*k+1)%2 = 0 by omega),
      u, if_pos (by omega),ih,iterate_succ_apply']
    rfl

private lemma periodic {L x : ℕ} (e : minimalPeriod f x = L) : Periodic (u x) (2*L) := by
  intro k
  have h (a : ℕ) : u x (2*a+2*L) = u x (2*a) := by
    rw [← mul_add,even_step,even_step,← e,iterate_add_minimalPeriod_eq]
  rcases Nat.even_or_odd k with ⟨a,rfl⟩|⟨a,rfl⟩
  · simpa only [two_mul] using h a
  have odd (j : ℕ) (hj : j%2=0) : u x (j+1) = ArithmeticFunction.sigma 1 (u x j) := by
    rw [u,if_pos hj]
  rw [show 2*a+1+2*L = 2*a+2*L+1 by omega,odd _ (by omega),h,odd _ (by omega)]

end AlternatingPeriod

open AlternatingPeriod

theorem OMA.solution : OMA.R_oeis_a082991_R1_H2_R1.H1 := by
  intro L hL x hx e
  change minimalPeriod f x = L at e
  have per := periodic e
  refine ⟨⟨by omega,0,fun k _ => per k⟩,?_⟩
  rintro p ⟨hp,N,ult⟩
  let t := N*(2*L)
  have ht : N ≤ t := Nat.le_mul_of_pos_right N (by omega)
  have qt : ∀ k, u x (k+t) = u x k := per.nat_mul N
  have allp (k : ℕ) : u x (k+p) = u x k := by
    simpa only [Nat.add_right_comm k t p,qt] using ult (k+t) (by omega)
  have back : u x p = x := by simpa [u] using allp 0
  rcases Nat.even_or_odd p with ⟨a,rfl⟩|ho
  · rw [← two_mul,even_step] at back
    have := (show IsPeriodicPt f a x from back).minimalPeriod_le (by omega)
    omega
  obtain ⟨i,hi⟩ := ho
  have bad := allp 1
  rw [add_comm 1 p,u,if_neg (show ¬ p%2=0 by omega),back] at bad
  change x.totient = ArithmeticFunction.sigma 1 x at bad
  rw [ArithmeticFunction.sigma_one_apply] at bad
  have le : x ≤ ∑ d ∈ x.divisors, d :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ (by omega))
  exact ((Nat.totient_lt x hx).not_ge (bad.symm ▸ le)).elim
