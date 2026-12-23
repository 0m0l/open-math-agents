import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2.H2: the quadratic window
`(2c - 1) N ≤ 2c p²`, `(2c + 1) p² ≤ 2c N` for `N = p r` with `p`, `r` prime pins down `r`:
`p < r`, `c (r - p) < p`, `p ≤ 2c (r - p)` and `2c (r - p) ≤ r`.

Cancelling `p` gives `(2c - 1) r ≤ 2c p` and `(2c + 1) p ≤ 2c r`, which give everything but
`c (r - p) < p` directly. That inequality can only fail when `c = 1` and `r = 2 p`, which is
impossible because `r` is prime.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro c N p hc hp hr hpN h1 h2
  obtain ⟨r, rfl⟩ := hpN
  have hp0 : 0 < p := hp.pos
  have hdiv : p * r / p = r := Nat.mul_div_cancel_left r hp0
  simp only [hdiv] at hr ⊢
  have hc1 : 1 ≤ c := hc
  -- cancel `p`
  have e1 : (2 * c - 1) * (p * r) = p * ((2 * c - 1) * r) := by ring
  have e2 : 2 * c * p ^ 2 = p * (2 * c * p) := by ring
  have e3 : (2 * c + 1) * p ^ 2 = p * ((2 * c + 1) * p) := by ring
  have e4 : 2 * c * (p * r) = p * (2 * c * r) := by ring
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  have k1 : (2 * c - 1) * r ≤ 2 * c * p := Nat.le_of_mul_le_mul_left h1 hp0
  have k2 : (2 * c + 1) * p ≤ 2 * c * r := Nat.le_of_mul_le_mul_left h2 hp0
  -- in terms of the products `c * r` and `c * p`
  have k1' : 2 * (c * r) ≤ 2 * (c * p) + r := by
    have : (2 * c - 1) * r + r = 2 * (c * r) := by
      rw [← Nat.succ_mul, show (2 * c - 1).succ = 2 * c by omega]; ring
    nlinarith
  have k2' : 2 * (c * p) + p ≤ 2 * (c * r) := by nlinarith
  have hpr : p < r := by
    by_contra h
    push Not at h
    have : c * r ≤ c * p := Nat.mul_le_mul_left c h
    omega
  have hsub : c * (r - p) = c * r - c * p := Nat.mul_sub c r p
  have hle : c * p ≤ c * r := Nat.mul_le_mul_left c hpr.le
  refine ⟨trivial, hpr, ?_, by omega, by omega⟩
  rw [hsub]
  by_contra hbad
  push Not at hbad
  -- `c * r ≥ c * p + p`
  have h2p : 2 * p ≤ r := by omega
  rcases Nat.lt_or_ge c 2 with hlt | hge
  · obtain rfl : c = 1 := by omega
    have hr2 : r = 2 * p := by omega
    rw [hr2] at hr
    rcases (Nat.prime_mul_iff.mp hr) with ⟨_, h⟩ | ⟨_, h⟩
    · exact hp.one_lt.ne' h
    · omega
  · have : c * (2 * p) ≤ c * r := Nat.mul_le_mul_left c h2p
    nlinarith
