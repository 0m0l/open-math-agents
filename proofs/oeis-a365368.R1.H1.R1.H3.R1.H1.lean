import OMAReductions.R_oeis_a365368_R1_H1_R1_H3_R1
import Mathlib

-- Lift the 65 residues using the shift described in the parent reduction.
open OMA.S_oeis_a365368

private theorem liftOrb (r k q : ℕ) :
    orb (r + 3^k * q) k = orb r k + ((5^k * (q : ℤ) : ℤ) : ℚ) := by
  induction k generalizing q with
  | zero => simp [orb]
  | succ k ih =>
    rw [show 3^(k+1)*q = 3^k*(3*q) by rw [pow_succ, mul_assoc], orb, orb, ih, round_add_intCast]
    push_cast
    ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H3_R1.H1 := by
  intro n _ _ hr
  have hit : ∃ k : ℕ, k ≤ 8 ∧ 1 ≤ k ∧ ∃ m : ℤ, orb (n % 6561) k = m ∧
      ((n % 6561 : ℕ) : ℤ) < m := by
    generalize n % 6561 = r at hr ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨5, by decide, by decide, 130, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 3255, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 10245, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 3255, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 19895, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 6380, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 12370, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 14105, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 9505, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 12630, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 40870, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 15755, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 27995, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 29730, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 18880, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 92230, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 58230, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 22005, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 64020, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 111520, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 25130, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 43620, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 45355, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 28255, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 81380, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 31380, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 34505, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 59245, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 60980, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 37630, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 183855, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 40755, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 193505, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 118995, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 43880, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 74870, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 76605, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 47005, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 136355, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 50130, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 142145, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 53255, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 90495, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 92230, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 56380, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 159505, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 59505, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 285130, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 62630, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 106120, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 107855, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 65755, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 309245, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 68880, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 197120, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 72005, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 121745, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 123480, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 75130, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 214480, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 78255, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 220270, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 81380, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 137370, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 139105, by decide +kernel, by decide⟩
  obtain ⟨k,hk,hke,m,hm,hl⟩ := hit
  let q := 3^(8-k) * (n/6561)
  have hn : n%6561 + 3^k * q = n := by
    unfold q
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
    exact Nat.mod_add_div n 6561
  refine ⟨k,hke,m + (5^k*(q:ℤ)),?_,?_⟩
  · have hh := liftOrb (n%6561) k q
    rw [hn, hm] at hh
    rw [hh, Int.cast_add]
  · have hle : 3^k*q ≤ 5^k*q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide) k)
    have hi : (n:ℤ) ≤ ((n%6561:ℕ):ℤ) + 5^k*(q:ℤ) := by
      exact_mod_cast (show n ≤ n%6561 + 5^k*q by omega)
    linarith
