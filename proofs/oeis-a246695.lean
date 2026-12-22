import OMAStatements.S_oeis_a246695
import Mathlib.Tactic

/-! The original proof is credited to @justusklocke-cloud.
A single parity formula for every cell replaces the separate row-boundary lemmas.
Summing it gives the closed form; the recurrence and generating function follow. -/

namespace OMA.S_oeis_a246695
lemma cell (n k : ℕ) (hn : 2 ≤ n) : 8*T n k =
    2*(n:ℤ)^2+2*n+6+4*k+(-1)^k*(1+(2*(n:ℤ)+1)*(-1)^n) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases n with _ | _ | n
    · omega
    · omega
    induction k using Nat.twoStepInduction
    case zero | one =>
      cases n with
      | zero => norm_num [T]
      | succ n =>
        have h0 := ih (n+2) (by omega) (n+1) (by omega)
        have h1 := ih (n+2) (by omega) (n+2) (by omega)
        rw [T]
        obtain ⟨m,rfl|rfl⟩ := Nat.even_or_odd' n <;>
          norm_num [Nat.add_mod, Nat.mul_mod, pow_add, pow_mul] at h0 h1 ⊢ <;>
          push_cast at * <;> nlinarith
    case more k hk _ =>
      rw [T]
      norm_num [pow_add] at hk ⊢
      nlinarith [hk]


lemma sums (n j : ℕ) (hn : 2 ≤ n) : 16*(∑ k ∈ Finset.range j, T n k) =
    2*j*(2*(n:ℤ)^2+2*n+6)+4*j*(j-1)+(1-(-1)^j)*(1+(2*(n:ℤ)+1)*(-1)^n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    push_cast
    linear_combination ih + 2*cell n j hn

lemma acl (n : ℕ) : 8*a n = ((n:ℤ)+1)*((-1)^n+2*(n:ℤ)^2+4*n+7) := by
  rcases n with _ | _ | n
  · norm_num [a,T]
  · norm_num [a,T,Finset.sum_range_succ]
  · have h := sums (n+2) (n+3) (by omega)
    have sq : ((-1:ℤ)^(n+2))^2=1 := by rw [←pow_mul, mul_comm, pow_mul]; norm_num
    have q := congrArg (fun z:ℤ => (2*(n+2:ℕ)+1)*z) sq
    change 16*a (n+2) = _ at h
    norm_num [pow_add] at h q ⊢
    nlinarith
lemma rec (n : ℕ) : a (n+6) = 2*a (n+5)+a (n+4)-4*a (n+3)+a (n+2)+2*a (n+1)-a n := by
  have h (k : ℕ) := acl (n+k)
  simp only [Nat.cast_add, pow_add] at h
  apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0)
  linear_combination h 6 - 2*h 5 - h 4 + 4*h 3 - h 2 - 2*h 1 + h 0

end OMA.S_oeis_a246695

open OMA.S_oeis_a246695 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a246695.main := by
  refine ⟨?_, ?_, acl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (solve | norm_num [a,T,Finset.sum_range_succ])
    intro n hn
    obtain ⟨n,rfl⟩ : ∃ m, n=m+6 := ⟨n-6,by omega⟩
    simpa using rec n
  · rw [show ((X-1)^4*(X+1)^2 : PowerSeries ℤ) =
      C 1-C 2*X-C 1*X^2+C 4*X^3-C 1*X^4-C 2*X^5+C 1*X^6 by norm_num; ring]
    rw [show (1+X+2*X^2+X^3+X^4 : PowerSeries ℤ) =
      C 1+X+C 2*X^2+X^3+X^4 by norm_num]
    ext (_ | _ | _ | _ | _ | _ | n) <;>
      simp only [pow_succ, mul_add, mul_sub, ← mul_assoc, map_add, map_sub, coeff_succ_mul_X,
        coeff_zero_mul_X, coeff_X, coeff_mul_C, coeff_mk, coeff_C, mul_one, pow_zero] <;> norm_num
    all_goals first | (solve | norm_num [a,T,Finset.sum_range_succ]) | linear_combination rec n