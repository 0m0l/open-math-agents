import OMAReductions.R_oeis_a225106_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem residues225106 (p : ℕ) : 3 ∣ p ∨ 3 ∣ p+2 ∨ 3 ∣ (p+2)+p := by
  have h := Nat.mod_lt p (by decide : 0 < 3)
  interval_cases hp : p % 3 <;> omega

theorem OMA.solution : OMA.R_oeis_a225106_R1.H1 := by
  intro p q k hp hq hk he
  have hpos : 0 < 2^k := pow_pos (by decide) _
  have hlt : p < q := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hp2 : p ≠ 2 := by
    intro ep
    have hd : 2 ∣ q^2 := by
      rw [← he, ep]
      exact dvd_add (by decide : 2 ∣ 2^2) (dvd_pow_self 2 (by omega : k ≠ 0))
    have hd' : 2 ∣ q := (by decide : Nat.Prime 2).dvd_of_dvd_pow hd
    have := (Nat.dvd_prime hq).mp hd'
    omega
  have hq2 : q ≠ 2 := by have := hp.two_le; omega
  have po := hp.eq_two_or_odd.resolve_left hp2
  have qo := hq.eq_two_or_odd.resolve_left hq2
  have hprod : (q-p)*(q+p) = 2^k := by
    have hd : q-p+p = q := Nat.sub_add_cancel hlt.le
    have hh : (q-p)*(q+p) + p^2 = q^2 := calc
      _ = (q-p+p)^2 := by rw [show q+p = (q-p)+2*p by omega]; ring
      _ = q^2 := by rw [hd]
    omega
  have hd : q-p ∣ 2^k := ⟨q+p, hprod.symm⟩
  have hs : q+p ∣ 2^k := ⟨q-p, by simpa [Nat.mul_comm] using hprod.symm⟩
  obtain ⟨a, ha, ea⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd
  obtain ⟨b, hb, eb⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hs
  have hab : a < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by
    rw [← ea, ← eb]
    have := hp.two_le
    omega)
  have ha2 : a < 2 := by
    by_contra! h
    have h1 : 4 ∣ q-p := by rw [ea]; exact pow_dvd_pow 2 h
    have h2 : 4 ∣ q+p := by rw [eb]; exact pow_dvd_pow 2 (le_trans h hab.le)
    have := Nat.mod_eq_zero_of_dvd h1
    have := Nat.mod_eq_zero_of_dvd h2
    omega
  have eqd : q-p = 2 := by
    have ea1 : a = 1 := by
      by_contra! hn
      have ea0 : a = 0 := by omega
      rw [ea0] at ea
      simp at ea
      omega
    simpa [ea1] using ea
  have eqp : q = p+2 := by omega
  have hnot : ¬ 3 ∣ q+p := by
    rw [eb]
    intro h
    have := (by decide : Nat.Prime 3).dvd_of_dvd_pow h
    omega
  have hm : 3 ∣ p ∨ 3 ∣ q ∨ 3 ∣ q+p := by simpa [eqp] using residues225106 p
  rcases hm with h | h | h
  · have := (Nat.dvd_prime hp).mp h
    omega
  · have := (Nat.dvd_prime hq).mp h
    have := hp.two_le
    omega
  · exact (hnot h).elim
