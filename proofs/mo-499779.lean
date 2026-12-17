import OMAStatements.S_mo_499779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_499779.main := by
  refine ⟨by norm_num, ?_⟩
  intro p hp h
  rcases h with h | h
  · right
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h)
  · left
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h)
