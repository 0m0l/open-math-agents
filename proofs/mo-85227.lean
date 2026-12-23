import OMAStatements.S_mo_85227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_85227.main := by
  intro q h
  exact (Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at h) h).2
