import OMAReductions.R_oeis_a093811_R2

-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a093811.R2.H2.R1.H2.R1.lean (via LTS Wiki)
--   Credit: @IbnouT for the decade split of the records at offset four (H3, H4 and the first part of main).
/-! The records at offset two follow from the records at offset four. Every positive `m < 10^K-2` is either below
`10^K-4`, where the record at `10^K-4` already beats it, or one of the two numbers `10^K-4`, `10^K-3`. So a record at
`10^K-4` (H1 for the initial exponents, H3 and H4 for the others) and the two comparisons H2 are enough. The numeric
comparisons fail at `K = 4`, where `digitProductSum 9996 > digitProductSum 9998`. -/

namespace OMA.R_oeis_a093811_R2_H3_R2
open Finset OMA.S_oeis_a093811

/-- The initial records at offset four, before uniform digit bounds apply. -/
def H1 : Prop := ∀ K : ℕ, 5≤K → K≤15 → recordAt (10^K-4)

/-- The two numbers between the offsets four and two have smaller divisor sums. -/
def H2 : Prop := ∀ K : ℕ, 5≤K →
  digitProductSum (10^K-4) < digitProductSum (10^K-2) ∧
  digitProductSum (10^K-3) < digitProductSum (10^K-2)

/-- Small cofactors, where leading and trailing quotient digits can be checked. -/
def H3 : Prop := ∀ K n : ℕ, 16≤K → 10^(K-1)≤n → n<10^K-4 →
  let J : ℕ := 7
  let r : ℕ := if n%20=18 then 20 else if n%40=28 ∨ n%40=36 then 26 else 81
  81000*(∑ q∈n.divisors with q<10^J,(Nat.digits 10 (n/q)).prod)+81*r*9^K≤94000*9^K

/-- Estimates without digit tables: numbers with fewer digits, and all larger cofactors together. -/
def H4 : Prop := ∀ K n : ℕ, 16≤K → n<10^K →
  (n<10^(K-1) → 81*digitProductSum n<94*9^K) ∧
  (10^(K-1)≤n →
    let J : ℕ := 7
    let r : ℕ := if n%20=18 then 20 else if n%40=28 ∨ n%40=36 then 26 else 81
    1000*(∑ q∈n.divisors with 10^J≤q,(Nat.digits 10 (n/q)).prod)<r*9^K)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2.H3 := by
  intro finite compare small large K four
  have pos : 4<10^K := (by decide : 4<10^1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have base : recordAt (10^K-4) := by
    by_cases early : K≤15
    · exact finite K (by omega) early
    have lead : 94*9^K≤81*digitProductSum (10^K-4) := by
      obtain ⟨t,e⟩ : ∃ t,K=t+2 := ⟨K-2,by omega⟩
      have lower:=Digit93811.four_split t
      dsimp only at lower
      rw [e,lower,pow_add]
      omega
    refine ⟨by omega,?_⟩
    intro n _ before
    obtain ⟨prior,tail⟩ := large K n (by omega) (by omega)
    by_cases shorter : n<10^(K-1)
    · have h:=prior shorter
      omega
    let J : ℕ:=7
    let r : ℕ:=if n%20=18 then 20 else if n%40=28 ∨ n%40=36 then 26 else 81
    let f:=fun q => (Nat.digits 10 (n/q)).prod
    have heads : 81000*(∑ q∈n.divisors with q<10^J,f q)+81*r*9^K≤94000*9^K :=
      small K n (by omega) (by omega) before
    have tails : 1000*(∑ q∈n.divisors with 10^J≤q,f q)<r*9^K := tail (by omega)
    rw [Nat.mul_assoc 81 r] at heads
    have parts:=sum_filter_add_sum_filter_not n.divisors (fun q => q<10^J) f
    simp only [not_lt] at parts
    have total : digitProductSum n=∑ q∈n.divisors,f q :=
      (Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.digits 10 d).prod)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (fun d _ => (Nat.digits 10 d).prod))
    omega
  obtain ⟨two,three⟩ := compare K (by omega)
  refine ⟨by omega,?_⟩
  intro m mpos before
  rcases Nat.lt_or_ge m (10^K-4) with below | above
  · exact (base.2 m mpos below).trans two
  · rcases (by omega : m=10^K-4 ∨ m=10^K-3) with rfl | rfl
    · exact two
    · exact three

end OMA.R_oeis_a093811_R2_H3_R2
