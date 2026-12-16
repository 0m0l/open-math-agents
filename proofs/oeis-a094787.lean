import OMAStatements.S_oeis_a094787
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a094787.main := by
  intro p hp
  set M := (p - 1).factorial ^ 2
  have hM : 0 < M := by positivity
  have := hp.pos
  have ht := Nat.totient_pos.2 hM
  have h1 : M ∣ p ^ (M.totient + 1) - p := by
    have := ((Nat.ModEq.pow_totient (Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega : ¬ p ∣ (p - 1).factorial)))).mul_right p).symm
    rw [one_mul, ← pow_succ] at this
    exact (Nat.modEq_iff_dvd' (Nat.le_self_pow (by omega) p)).1 this
  have hlt : p < p ^ (M.totient + 1) := by simpa using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < M.totient + 1)
  refine ⟨p ^ (M.totient + 1) - p, by omega, ⟨hp, p, M.totient + 1, by omega, by omega⟩, ?_⟩
  rintro q ⟨hq, m, k, hk, e⟩
  by_contra! hqp
  have hq2 : q ^ 2 ∣ p ^ (M.totient + 1) - p := (pow_dvd_pow_of_dvd (hq.dvd_factorial.2 (by omega)) 2).trans h1
  have hm : q ∣ m := hq.dvd_of_dvd_pow (e ▸ dvd_add dvd_rfl ((dvd_pow_self q two_ne_zero).trans hq2))
  have := (Nat.dvd_add_left hq2).1 (e ▸ (pow_dvd_pow_of_dvd hm 2).trans (pow_dvd_pow m hk))
  have := Nat.le_of_dvd hq.pos this
  nlinarith [hq.two_le]
