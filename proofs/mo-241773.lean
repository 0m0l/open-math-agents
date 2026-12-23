import OMAStatements.S_mo_241773
import Mathlib

open Filter

namespace P_mo_241773

lemma val_eq (p : ℕ) [hp : Fact p.Prime] (m n : ℕ) :
    padicValRat p ((p : ℚ) ^ m / (n.factorial : ℚ)) = (m : ℤ) - padicValNat p n.factorial := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [padicValRat.div (pow_ne_zero _ hp0) hf, padicValRat.pow (p := p) (q := (p : ℚ)) (k := m), padicValRat.of_nat,
    padicValRat.of_nat, padicValNat_self]
  simp

lemma v_le (p : ℕ) [hp : Fact p.Prime] (n : ℕ) : (p - 1) * padicValNat p n.factorial ≤ n := by
  rw [sub_one_mul_padicValNat_factorial n]
  exact Nat.sub_le _ _

lemma v_two_pow (k : ℕ) : padicValNat 2 (2 ^ k).factorial = 2 ^ k - 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_factorial (p := 2) (2 ^ k)
  have hd : Nat.digits 2 (2 ^ k) = List.replicate k 0 ++ [1] := by
    have := Nat.digits_base_pow_mul (b := 2) (k := k) (m := 1) (by norm_num) (by norm_num)
    simpa using this
  rw [hd] at h
  simpa using h

end P_mo_241773

open P_mo_241773 in
theorem OMA.solution : type_of% @OMA.S_mo_241773.main := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : ∀ k : ℕ, padicValRat 2 ((2 : ℚ) ^ (2 ^ k) / ((2 ^ k).factorial : ℚ)) = 1 := by
    intro k
    have := val_eq 2 (2 ^ k) (2 ^ k)
    push_cast at this
    rw [this, padicValRat.of_nat, v_two_pow]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.cast_sub h1]
    push_cast
    ring
  refine ⟨?_, ?_, h3, ?_⟩
  · intro p hp hp2
    haveI : Fact p.Prime := ⟨hp⟩
    have hp3 : 2 ≤ p - 1 := by have := hp.two_le; omega
    refine tendsto_atTop_atTop.2 fun b => ⟨(2 * b).toNat, fun n hn => ?_⟩
    rw [val_eq p n n]
    have h1 := v_le p n
    have h2 : 2 * padicValNat p n.factorial ≤ (p - 1) * padicValNat p n.factorial :=
      Nat.mul_le_mul_right _ hp3
    omega
  · refine tendsto_atTop_atTop.2 fun b => ⟨b.toNat, fun n hn => ?_⟩
    have e : (4 : ℚ) ^ n = ((2 : ℕ) : ℚ) ^ (2 * n) := by rw [pow_mul]; norm_num
    rw [e, val_eq 2 (2 * n) n]
    have h1 := v_le 2 n
    omega
  · intro h
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 h) 2
    have := hN (2 ^ N) (Nat.lt_two_pow_self).le
    rw [h3] at this
    omega
