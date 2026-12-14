import OMAStatements.S_oeis_a190846
import Mathlib
open OMA.S_oeis_a190846

theorem OMA.solution : type_of% @OMA.S_oeis_a190846.main := by
  intro b hb
  rw [one_mul, Nat.add_comm 1 b, Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union]
  · rw [round_eq, eq_comm, Int.floor_eq_iff]
    let p := b.primeFactors.prod id
    let q := (b+1).primeFactors.prod id
    let k := (2*p*q+(b+1))/(2*(b+1))
    have h₁ : k * (2*(b+1)) ≤ 2*p*q+(b+1) := Nat.div_mul_le_self _ _
    have h₂ : 2*p*q+(b+1) < (2*(b+1))*(k+1) := Nat.lt_mul_div_succ _ (by omega)
    change ((k : ℤ) : ℚ) ≤ (p*q : ℕ)/(1+(b:ℚ))+1/2 ∧ (p*q : ℕ)/(1+(b:ℚ))+1/2 < ((k : ℤ) : ℚ)+1
    push_cast
    have H₁ : (k : ℚ) * (2*(b+1)) ≤ 2*p*q+(b+1) := by exact_mod_cast h₁
    have H₂ : 2*(p:ℚ)*q+(b+1) < (2*((b:ℚ)+1))*(k+1) := by exact_mod_cast h₂
    constructor <;> field_simp <;> nlinarith
  · exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b)).disjoint_primeFactors
