import OMAStatements.S_mo_511049
import Mathlib

/-! Disproof: `m = 206549846211` gives the prime `q = 341302711756649609682481`, and the order of
`2` modulo `q` is `68849948737 = m / 3`. Primality is by Lucas certificates. -/

namespace OMA.D511049

/-- Lucas test with the prime factors of `p - 1` given as a list. -/
theorem luc (p : ℕ) (a : ZMod p) (L : List ℕ) (n : ℕ) (hL : ∀ q ∈ L, q.Prime)
    (hp : p - 1 ∣ L.prod ^ n) (h1 : a ^ (p - 1) = 1) (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) :
    p.Prime :=
  lucas_primality p a h1 fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 (hq.dvd_of_dvd_pow (hd.trans hp))
    exact (Nat.prime_dvd_prime_iff_eq hq (hL r hr)).1 hqr ▸ h2 r hr

theorem p1 : Nat.Prime 587173 := by norm_num

theorem p2 : Nat.Prime 68849948737 :=
  luc _ 7 [2, 3, 23, 1063, 4889] 6 (by simp; norm_num) (by norm_num) (by reduce_mod_char) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide)

theorem pq : Nat.Prime 341302711756649609682481 :=
  luc _ 11 [2, 3, 5, 29, 1213, 587173, 68849948737] 4 (by simp [p1, p2]; norm_num) (by norm_num)
    (by reduce_mod_char) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide)

theorem dz (q m : ℕ) (h : (2 : ZMod q) ^ m = 1) : q ∣ 2 ^ m - 1 := by
  rw [← Nat.modEq_iff_dvd' Nat.one_le_two_pow, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact h.symm

end OMA.D511049

open OMA.D511049 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511049.main) := by
  intro h
  have := h 206549846211 (by norm_num)
  rw [show 8 * 206549846211 ^ 2 - 8 * 206549846211 + 1 = 341302711756649609682481 by norm_num] at this
  exact this pq (dz _ _ (by reduce_mod_char))
