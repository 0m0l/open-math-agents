import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4
import Mathlib

-- H2 of @parker-spec's reduction #104070.
-- Kummer's theorem in Mathlib counts carries when adding q to itself.
-- Appending one base-p digit preserves every such carry one place higher.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H2 := by
  intro p q i hp hi hq
  letI : Fact p.Prime := ⟨hp⟩
  have h : 0 < padicValNat p q.centralBinom :=
    one_le_padicValNat_of_dvd (Nat.centralBinom_ne_zero q) hq
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    padicValNat_choose' (p := p) (n := q) (k := q)
      (Nat.lt_succ_self (Nat.log p (q + q))), Finset.card_pos] at h
  obtain ⟨e, he⟩ := h
  have carry := (Finset.mem_filter.mp he).2
  let m := p * q + i
  have hdiv : m / p = q := by
    dsimp [m]
    rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hrem : p * (q % p ^ e) ≤ m % (p * p ^ e) := by
    rw [Nat.mod_mul (x := m) (a := p) (b := p ^ e), hdiv]
    exact Nat.le_add_left _ _
  apply dvd_of_one_le_padicValNat
  change 0 < padicValNat p m.centralBinom
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    padicValNat_choose' (p := p) (n := m) (k := m)
      (b := Nat.log p (m + m) + (e + 2)) (by omega), Finset.card_pos]
  refine ⟨e + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  rw [pow_succ']
  exact (Nat.mul_le_mul_left p carry).trans (by
    rw [Nat.mul_add]
    exact Nat.add_le_add hrem hrem)
