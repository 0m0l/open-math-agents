import OMAReductions.R_oeis_a365368_R1_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H1_R1.H1 := by
  intro n _ _ hr
  have hit : ∃ k : ℕ, k ≤ 8 ∧ 1 ≤ k ∧ ∃ m : ℤ, orb (n % 6561) k = m ∧
      ((n % 6561 : ℕ) : ℤ) < m := by
    generalize n % 6561 = r at hr ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨8, by decide, by decide, 5105, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 2145, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 14755, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 11745, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 5270, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 10520, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 12255, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 8395, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 29105, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 11520, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 34895, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 14645, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 26145, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 27880, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 17770, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 52255, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 20895, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 106380, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 24020, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 41770, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 43505, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 27145, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 130495, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 30270, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 89870, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 33395, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 57395, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 59130, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 36520, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 107230, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 39645, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 113020, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 42770, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 73020, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 74755, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 45895, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 130380, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 222120, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 49020, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 231770, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 52145, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 88645, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 90380, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 55270, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 58395, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 167995, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 61520, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 104270, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 106005, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 64645, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 304105, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 185355, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 67770, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 191145, by decide +kernel, by decide⟩
    · exact ⟨8, by decide, by decide, 323395, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 70895, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 119895, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 121630, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 74020, by decide +kernel, by decide⟩
    · exact ⟨7, by decide, by decide, 208505, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 77145, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 80270, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 135520, by decide +kernel, by decide⟩
    · exact ⟨6, by decide, by decide, 137255, by decide +kernel, by decide⟩
    · exact ⟨5, by decide, by decide, 83395, by decide +kernel, by decide⟩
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
