import OMAReductions.R_oeis_a175764_R1
import Mathlib
open OMA.S_oeis_a175764

private theorem ff (k : ℕ) : f k = (k^2+4).minFac := by
  let m := k^2+4
  have hm : 1 < m := by dsimp [m]; omega
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have hd := Nat.minFac_dvd m
  have he := Nat.div_mul_cancel hd
  have hq : 0 < m / m.minFac := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have hs : nextLargest m = m / m.minFac := by
    apply le_antisymm
    · apply Finset.sup_le
      intro d h
      obtain ⟨hd', hlt⟩ := Nat.mem_properDivisors.mp h
      have hh := Nat.div_mul_cancel hd'
      have htwo : m / d ≠ 1 := by intro hx; rw [hx,one_mul] at hh; omega
      have hle := Nat.minFac_le_of_dvd (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨by intro hx; rw [hx,zero_mul] at hh; omega,htwo⟩) (Nat.div_dvd_of_dvd hd')
      change d ≤ m / m.minFac
      apply (Nat.le_div_iff_mul_le hp.pos).2
      nlinarith [Nat.mul_le_mul_right d hle]
    · apply Finset.le_sup (f := id)
      apply Nat.mem_properDivisors.mpr
      exact ⟨Nat.div_dvd_of_dvd hd, by nlinarith [hp.two_le]⟩
  change m / nextLargest m = m.minFac
  rw [hs]
  calc
    m / (m / m.minFac) = (m / m.minFac * m.minFac) / (m / m.minFac) := congrArg (· / (m / m.minFac)) he.symm
    _ = m.minFac := by rw [Nat.mul_comm, Nat.mul_div_cancel _ hq]

private theorem firststep (n : ℕ) (h : n % 130 = 3 ∨ n % 130 = 23 ∨ n % 130 = 55 ∨ n % 130 = 75 ∨ n % 130 = 107 ∨ n % 130 = 127) : f n = 13 := by
  rw [ff]
  let m := n^2+4
  change m.minFac = 13
  have hd : 13 ∣ m := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp [m]; rw [Nat.add_mod, Nat.pow_mod]
    have hx : n % 13 = n % 130 % 13 := by omega
    rcases h with h|h|h|h|h|h <;> rw [hx,h]
  have hl := Nat.minFac_le_of_dvd (by decide : 1 < 13) hd
  have hp := Nat.minFac_prime (by dsimp [m]; omega : m ≠ 1)
  have hh := Nat.minFac_dvd m
  have h2 : ¬ 2 ∣ m := by
    have hx : n % 2 = 1 := by omega
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hx]
    decide
  have h5 : ¬ 5 ∣ m := by
    have hx : n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 := by omega
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    rcases hx with hx|hx|hx <;> rw [hx] <;> decide
  have h3 : ¬ 3 ∣ m := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    have hb := Nat.mod_lt n (by decide : 0 < 3)
    generalize n % 3 = r at hb ⊢
    interval_cases r <;> decide
  have h7 : ¬ 7 ∣ m := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    have hb := Nat.mod_lt n (by decide : 0 < 7)
    generalize n % 7 = r at hb ⊢
    interval_cases r <;> decide
  have h11 : ¬ 11 ∣ m := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    have hb := Nat.mod_lt n (by decide : 0 < 11)
    generalize n % 11 = r at hb ⊢
    interval_cases r <;> decide
  generalize m.minFac = p at *
  interval_cases p <;> first | rfl | (exact (h2 hh).elim) | (exact (h3 hh).elim) | (exact (h5 hh).elim) | (exact (h7 hh).elim) | (exact (h11 hh).elim) | (exact ((by decide : ¬ Nat.Prime _) hp).elim)

theorem OMA.solution : OMA.R_oeis_a175764_R1.H2 := by
  intro n h
  have hn : ¬ Target n := by unfold Target; omega
  have hs := firststep n h
  have orbit : ∀ t : Fin 9, f^[t.val] 13 = (![13,173,37,1373,1217,97,9413,89,5] : Fin 9 → ℕ) t := by
    intro t; fin_cases t <;> norm_num [Function.iterate_succ_apply', ff, Nat.minFac]
  constructor
  · change Target (f^[8] (f n)); rw [hs]
    have ho := orbit (8 : Fin 9)
    change f^[8] 13 = 5 at ho
    rw [ho]
    exact Or.inr (Or.inl rfl)
  · intro t ht
    change 9 ≤ t
    by_contra! hl
    cases t with
    | zero => exact hn ht
    | succ t =>
      change Target (f^[t] (f n)) at ht
      rw [hs] at ht
      have hb : t < 8 := by omega
      interval_cases t <;> norm_num [Function.iterate_succ_apply', ff, Nat.minFac, Target] at ht
