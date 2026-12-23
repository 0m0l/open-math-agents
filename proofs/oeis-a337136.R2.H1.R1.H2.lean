import OMAReductions.R_oeis_a337136_R2_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a337136 OMA.R_oeis_a337136_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a337136_R2_H1_R1.H2 := by
  classical
  intro a ha n hn hodd hev
  let s := a (n - 2) + a (n - 1)
  have hfn := (ha.2.2 n hn).1
  have hpos : 1 ≤ a n := hfn.1
  have hg : Nat.gcd (a n) s ≠ 1 := hfn.2.2
  let p := (Nat.gcd (a n) s).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpg : p ∣ Nat.gcd (a n) s := Nat.minFac_dvd _
  have hpf : p ∣ a n := hpg.trans (Nat.gcd_dvd_left _ _)
  have hps : p ∣ s := hpg.trans (Nat.gcd_dvd_right _ _)
  have hp2 : p ≠ 2 := by
    intro e
    apply hodd
    simpa only [e, s] using hps
  have hprod : a n / 2 * 2 = a n := Nat.div_mul_cancel hev
  have hpm : p ∣ a n / 2 * 2 := by rw [hprod]; exact hpf
  have hph : p ∣ a n / 2 := by
    rcases hp.dvd_mul.mp hpm with h | h
    · exact h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      have := hp.two_le
      omega
  have hh : 0 < a n / 2 := by omega
  have hhg : Nat.gcd (a n / 2) s ≠ 1 := by
    have h := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left s hh) (Nat.dvd_gcd hph hps)
    have := hp.two_le
    omega
  by_contra hnone
  have hle : a n ≤ a n / 2 := (ha.2.2 n hn).2
    ⟨hh, fun j hj => by
      have he : a j ≠ a n / 2 := by
        intro e
        apply hnone
        exact ⟨j, hj, e⟩
      exact he, hhg⟩
  omega

