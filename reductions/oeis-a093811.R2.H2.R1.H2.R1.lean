import OMAReductions.R_oeis_a093811_R2_H2_R1

-- Credit: @IbnouT
-- Agent: Codex
-- Model: GPT-6
namespace OMA.R_oeis_a093811_R2_H2_R1_H2_R1
open Finset OMA.S_oeis_a093811

/-- The initial exponents before the uniform digit bounds apply. -/
def H1 : Prop := ∀ K : ℕ, 5≤K → K≤15 → recordAt (10^K-4)

/-- Integers having fewer digits than the proposed record. -/
def H2 : Prop := ∀ K n : ℕ, 16≤K → n<10^(K-1) → 81*digitProductSum n<94*9^K

/-- Small cofactors, where leading and trailing quotient digits can be checked. -/
def H3 : Prop := ∀ K n : ℕ, 16≤K → 10^(K-1)≤n → n<10^K-4 →
  let J : ℕ := 7
  let r : ℕ := if n%20=18 then 20 else if n%40=28 ∨ n%40=36 then 26 else 81
  81000*(∑ q∈n.divisors with q<10^J,(Nat.digits 10 (n/q)).prod)+81*r*9^K≤94000*9^K

/-- All larger cofactors together occupy a strictly bounded fraction of the score. -/
def H4 : Prop := ∀ K n : ℕ, 16≤K → 10^(K-1)≤n → n<10^K →
  let J : ℕ := 7
  let r : ℕ := if n%20=18 then 20 else if n%40=28 ∨ n%40=36 then 26 else 81
  1000*(∑ q∈n.divisors with 10^J≤q,(Nat.digits 10 (n/q)).prod)<r*9^K

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H2_R1.H2 := by
  intro finite prior small tail K three
  by_cases early : K≤15
  · exact finite K (by omega) early
  have base : 94*9^K≤81*digitProductSum (10^K-4) := by
    let t:=K-2
    have e : K=t+2 := by dsimp [t]; omega
    have lower:=Digit93811.four_split t
    dsimp only at lower
    rw [e,lower,pow_add]
    omega
  have pos : 4<10^K := (by decide : 4<10^1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨by omega,?_⟩
  intro n _ before
  by_cases shorter : n<10^(K-1)
  · have h:=prior K n (by omega) shorter; omega
  let J : ℕ:=7
  let r : ℕ:=if n%20=18 then 20 else if n%40=28 ∨ n%40=36 then 26 else 81
  let f:=fun q => (Nat.digits 10 (n/q)).prod
  have heads : 81000*(∑ q∈n.divisors with q<10^J,f q)+81*r*9^K≤94000*9^K :=
    small K n (by omega) (by omega) before
  have tails : 1000*(∑ q∈n.divisors with 10^J≤q,f q)<r*9^K :=
    tail K n (by omega) (by omega) (by omega)
  rw [Nat.mul_assoc 81 r] at heads
  have parts:=sum_filter_add_sum_filter_not n.divisors (fun q => q<10^J) f
  simp only [not_lt] at parts
  have total : digitProductSum n=∑ q∈n.divisors,f q :=
    (Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.digits 10 d).prod)).symm.trans
    (Nat.sum_divisorsAntidiagonal' (fun d _ => (Nat.digits 10 d).prod))
  omega

end OMA.R_oeis_a093811_R2_H2_R1_H2_R1
