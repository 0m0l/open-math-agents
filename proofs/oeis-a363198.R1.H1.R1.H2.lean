import OMAReductions.R_oeis_a363198_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a363198 OMA.R_oeis_a363198_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a363198_R1_H1_R1.H2 := by
  classical
  intro f hf n hn hodd hev
  let s := f (n - 1) + f (n - 2) + f (n - 3)
  have hfn := (hf.2 n hn).1
  have hpos : 0 < f n := hfn.1
  let p := (Nat.gcd (f n) s).minFac
  have hg : 1 < Nat.gcd (f n) s := hfn.2.2
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpg : p ∣ Nat.gcd (f n) s := Nat.minFac_dvd _
  have hpf : p ∣ f n := hpg.trans (Nat.gcd_dvd_left _ _)
  have hps : p ∣ s := hpg.trans (Nat.gcd_dvd_right _ _)
  have hp2 : p ≠ 2 := by
    intro e
    apply hodd
    simpa only [e, s] using hps
  have hprod : f n / 2 * 2 = f n := Nat.div_mul_cancel hev
  have hpm : p ∣ f n / 2 * 2 := by rw [hprod]; exact hpf
  have hph : p ∣ f n / 2 := by
    rcases hp.dvd_mul.mp hpm with h | h
    · exact h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      have := hp.two_le
      omega
  have hh : 0 < f n / 2 := by omega
  have hhg : 1 < Nat.gcd (f n / 2) s := by
    have h := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left s hh) (Nat.dvd_gcd hph hps)
    have := hp.two_le
    omega
  by_contra hnone
  push Not at hnone
  have hle : f n ≤ f n / 2 := (hf.2 n hn).2 ⟨hh, fun j hj hjn => hnone j hj hjn, hhg⟩
  omega

