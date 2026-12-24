import OMAReductions.R_oeis_a380609_R1
import Mathlib

open OMA.S_oeis_a380609

theorem OMA.solution : OMA.R_oeis_a380609_R1.H1 := by
  intro p hp
  by_contra h
  let a := fun k : ℕ => f^[k] p
  have next (k) (hk : (a k).Prime) : (2 * a k + 1).Prime := by
    by_contra hn
    exact h ⟨k, a k, hk, rfl, hn⟩
  have step (k) (hk : (a k).Prime) : a (k + 1) = 2 * a k + 1 := by
    change f^[k + 1] p = _
    rw [Function.iterate_succ_apply']
    change gpf (2 * a k + 1) = _
    simp [gpf, (next k hk).primeFactors]
  have prime (k) : (a k).Prime := by
    induction k with
    | zero => exact hp
    | succ k ih => rw [step k ih]; exact next k ih
  have formula (k : ℕ) : a (k + 1) + 1 = 2^k * (a 1 + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [step (k+1) (prime _), pow_succ]
      nlinarith [ih]
  let q := a 1
  have oddq : Odd q := ⟨a 0, by change a (0+1) = _; rw [step 0 (prime 0)]⟩
  let k := q.totient
  have hk : 0 < k := Nat.totient_pos.mpr (prime 1).pos
  have hm : 2^k ≡ 1 [MOD q] := Nat.ModEq.pow_totient oddq.coprime_two_left
  have hq : q ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hm' : a (k+1) + 1 ≡ 0 + 1 [MOD q] := by
    rw [formula]
    simpa [q] using hm.mul (hq.add_right 1)
  have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hm')
  have hlarge : q < a (k+1) := by
    have hpow : 1 < 2^k := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
    have heq : a (k+1) + 1 = 2^k * (q+1) := formula k
    nlinarith [Nat.mul_le_mul_right (q+1) (show 2 ≤ 2^k by omega)]
  have htwo : 2 ≤ q := (prime 1).two_le
  rcases (prime (k+1)).eq_one_or_self_of_dvd q hd with hq' | hq' <;> omega
