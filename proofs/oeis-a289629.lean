import OMAStatements.S_oeis_a289629
import Mathlib

/-! Disproof: the pattern `(15 m, 7)` fails at `m = 2`, since
`8 ^ 30 + 7 ^ 30 = 113 * 3361 * 25741 * 12001921 * 10742679301` is a product of five distinct
primes. The largest one has a Lucas certificate with the primitive root `2`. -/

namespace OMA.D289629

theorem pb : Nat.Prime 10742679301 :=
  lucas_primality _ 2 (by reduce_mod_char) fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ :=
      (Prime.dvd_prod_iff (L := [2, 2, 3, 5, 5, 35808931]) hq.prime).1 hd
    have hr' : r.Prime := by fin_cases hr <;> norm_num
    rw [(Nat.prime_dvd_prime_iff_eq hq hr').1 hqr]
    fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide

theorem sf : Squarefree [113, 3361, 25741, 12001921, 10742679301].prod := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 ((dvd_mul_left q q).trans hd)
  have hr' : r.Prime := by fin_cases hr <;> first | exact pb | norm_num
  rw [(Nat.prime_dvd_prime_iff_eq hq hr').1 hqr] at hd
  fin_cases hr <;> norm_num at hd

end OMA.D289629

open OMA.S_oeis_a289629 OMA.D289629 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289629.main) := by
  intro h
  refine (h 2 (by norm_num)).2.2.2.2.1 ?_
  have e : E (15 * 2) 7 = (([113, 3361, 25741, 12001921, 10742679301].prod : ℕ) : ℤ) := by
    norm_num [E]
  rw [e, Int.squarefree_natCast]
  exact sf
