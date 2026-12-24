import OMAReductions.R_mo_446506_R2
import Mathlib

theorem OMA.solution : OMA.R_mo_446506_R2.H2 := by
  intro r hr
  rw [Nat.eq_sq_add_sq_iff]
  refine ⟨?_, fun h p hp h3 _ => h p hp h3⟩
  intro h p hp h3
  by_cases hsmall : p*p ≤ r
  · exact h p hp h3 hsmall
  obtain ⟨pp, hd, hr0⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨m,rfl⟩ := hd
  have hm : m < p := lt_of_not_ge fun e => hsmall (Nat.mul_le_mul_left p e)
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hr0
  have sum : ∃ x y : ℕ, m = x^2 + y^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hq3
    obtain ⟨pq,hqm,_⟩ := Nat.mem_primeFactors.mp hq
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hqm
    have hqp : ¬ q ∣ p := fun d =>
      (hle.trans_lt hm).ne ((Nat.dvd_prime pp).mp d |>.resolve_left pq.ne_one)
    have hq' := h q (Nat.mem_primeFactors.mpr ⟨pq,dvd_mul_of_dvd_right hqm p,hr0⟩)
      hq3 (Nat.mul_le_mul (hle.trans hm.le) hle)
    have : Fact q.Prime := ⟨pq⟩
    rwa [padicValNat.mul pp.ne_zero hm0, padicValNat.eq_zero_of_not_dvd hqp, zero_add] at hq'
  obtain ⟨x,y,rfl⟩ := sum
  have sq (z : ℕ) : z^2 % 4 = 0 ∨ z^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have hz : z%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases z%4 <;> decide
  rw [Nat.mul_mod,h3,Nat.add_mod] at hr
  rcases sq x with hx|hx <;> rcases sq y with hy|hy <;> omega
