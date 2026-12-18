import OMAStatements.S_mo_384849
import Mathlib

open OMA.S_mo_384849 

theorem OMA.solution : type_of% @OMA.S_mo_384849.main := fun n => Nat.exists_infinite_primes n
