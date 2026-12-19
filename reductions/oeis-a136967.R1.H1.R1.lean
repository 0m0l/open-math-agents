import OMAReductions.R_oeis_a136967_R1

/-! Check the third through fifth columns of the square, including
carry from the lower columns. Only five length-five endings remain.
One ends in 1111 and the other four end in 21. -/
namespace OMA.R_oeis_a136967_R1_H1_R1
open OMA.S_oeis_a136967
open OMA.R_oeis_a136967_R1 (low_pair strip_one)

private def validDigit (d : ℕ) : Prop := 1 ≤ d ∧ d ≤ 4

private instance (d : ℕ) : Decidable (validDigit d) :=
  inferInstanceAs (Decidable (1 ≤ d ∧ d ≤ 4))

set_option maxRecDepth 15000 in
private theorem suffixTable : ∀ (s : Bool) (a b c : Fin 4),
    let r := (if s then 11 else 21) + 100*(a.val+1) + 1000*(b.val+1) + 10000*(c.val+1)
    validDigit (r^2 / 100 % 10) → validDigit (r^2 / 1000 % 10) →
    validDigit (r^2 / 10000 % 10) →
    r=41111 ∨ r=32421 ∨ r=42421 ∨ r=13421 ∨ r=23421 := by
  decide +kernel

private theorem suffixes {k : ℕ} (large : 10000≤k) (h : k%100=11 ∨ k%100=21)
    (hv : UsesDigits k) (hs : UsesDigits (k^2)) :
    k%100000=41111 ∨ k%100000=32421 ∨ k%100000=42421 ∨
      k%100000=13421 ∨ k%100000=23421 := by
  have vk₂ := (strip_one (strip_one hv).2).2
  have vk₄ := (strip_one (strip_one vk₂).2).2
  have vs₂ := (strip_one (strip_one hs).2).2
  have vs₄ := (strip_one (strip_one vs₂).2).2
  have largeSq : 10000≤k^2 := by nlinarith
  have digits : ∀ {x : ℕ}, 0<x → UsesDigits x → validDigit (x%10) := by
    intro x hx hx'
    have hh := hx' _ (by
      rw [Nat.digits_def' (by decide : 1<10) hx]
      exact List.mem_cons_self)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    unfold validDigit
    omega
  have kv := low_pair (by omega) vk₂
  have kv' := digits (by omega) vk₄
  have sv := low_pair (by omega) vs₂
  have sv' := digits (by omega) vs₄
  norm_num [Nat.div_div_eq_div_mul,validDigit] at kv kv' sv sv'
  let a : Fin 4 := ⟨k/100%10-1, by omega⟩
  let b : Fin 4 := ⟨k/1000%10-1, by omega⟩
  let c : Fin 4 := ⟨k/10000%10-1, by omega⟩
  let s : Bool := decide (k%100=11)
  let r := k%100000
  have low : (if s then 11 else 21) = k%100 := by
    rcases h with h|h <;> simp [s,h]
  have hr : (if s then 11 else 21) + 100*(a.val+1) + 1000*(b.val+1) + 10000*(c.val+1) = r := by
    dsimp only [a,b,c,r]
    rw [low,Nat.sub_add_cancel kv.1.1,Nat.sub_add_cancel kv.2.1,Nat.sub_add_cancel kv'.1]
    omega
  have sq : r^2%100000 = k^2%100000 := (Nat.pow_mod _ _ _).symm
  have t := suffixTable s a b c
  dsimp only at t
  rw [hr] at t
  have d₂ : validDigit (r^2/100%10) := by
    unfold validDigit
    constructor <;> omega
  have d₃ : validDigit (r^2/1000%10) := by
    unfold validDigit
    constructor <;> omega
  have d₄ : validDigit (r^2/10000%10) := by
    unfold validDigit
    constructor <;> omega
  exact t d₂ d₃ d₄

private def NoRepeatedBlock (k : ℕ) : Prop :=
  ∀ d b j : ℕ, 2≤d → 0<b → b<10^d →
    k ≠ b*(1+10^d+(10^d)^2+(10^d)^3)+(10^d)^4*j

def H1 : Prop := ∀ k : ℕ, 10000≤k → k%100000=41111 →
  UsesDigits k → UsesDigits (k^2) → NoRepeatedBlock k → False

def H2 : Prop := ∀ k : ℕ, 10000≤k →
  (k%100000=32421 ∨ k%100000=42421 ∨ k%100000=13421 ∨ k%100000=23421) →
  UsesDigits k → UsesDigits (k^2) → NoRepeatedBlock k → False

theorem main : H1 → H2 → OMA.R_oeis_a136967_R1.H1 := by
  intro h₁ h₂ k large ending _ digits sq noBlock
  rcases suffixes large ending digits sq with hs|hs
  · exact h₁ k large hs digits sq noBlock
  · exact h₂ k large hs digits sq noBlock

end OMA.R_oeis_a136967_R1_H1_R1
