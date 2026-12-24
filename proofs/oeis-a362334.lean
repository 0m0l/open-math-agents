import OMAStatements.S_oeis_a362334
import Mathlib

/-! Disproof at the prime `n = 95115423529155146975568222527593`, for which `(n + 1) / 2` is
also prime: `a (2 * n) = 2 * n - 2`, while `2 * n - 1` and `2 * n + 1` have so many small prime
factors that `φ (2 * n - 1) + φ (2 * n + 1) < 2 * n - 2`. -/

open OMA.S_oeis_a362334 Nat

namespace OMA.D362334

/-- Lucas test with the prime factors of `p - 1` listed in `L`. -/
theorem luc (p : ℕ) (a : ZMod p) (L : List ℕ) (n : ℕ) (hL : ∀ r ∈ L, r.Prime)
    (hp : p - 1 ∣ L.prod ^ n) (h1 : a ^ (p - 1) = 1)
    (h2 : ∀ r ∈ L, a ^ ((p - 1) / r) ≠ 1) : p.Prime :=
  lucas_primality _ a h1 fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 (hq.prime.dvd_of_dvd_pow (hd.trans hp))
    rw [(Nat.prime_dvd_prime_iff_eq hq (hL r hr)).1 hqr]
    exact h2 r hr

theorem p1 : Nat.Prime 2379865321 :=
  luc _ 13 [2, 3, 5, 7, 44971] 3 (by intro r hr; fin_cases hr <;> norm_num) (by decide +kernel)
    (by reduce_mod_char) (by intro r hr; fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide)

theorem p2 : Nat.Prime 28806181361 :=
  luc _ 3 [2, 5, 11, 4561, 7177] 4 (by intro r hr; fin_cases hr <;> norm_num) (by decide +kernel)
    (by reduce_mod_char) (by intro r hr; fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide)

theorem p3 : Nat.Prime 184647622524011 :=
  luc _ 2 [2, 5, 641, 28806181361] 1 (by intro r hr; fin_cases hr <;> first | exact p2 | norm_num)
    (by decide +kernel) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide)

theorem hL : ∀ r ∈ [2, 3, 1002077, 2379865321, 184647622524011], r.Prime := by
  intro r hr; fin_cases hr <;> first | exact p1 | exact p3 | norm_num

theorem pN : Nat.Prime 95115423529155146975568222527593 :=
  luc _ 5 _ 3 hL (by decide +kernel) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide)

theorem pQ : Nat.Prime 47557711764577573487784111263797 :=
  luc _ 5 _ 3 hL (by decide +kernel) (by reduce_mod_char)
    (by intro r hr; fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide)

/-- Totient bound from known prime factors and a coprime cofactor. -/
theorem tb (ps : List ℕ) (r : ℕ) (hp : ∀ p ∈ ps, p.Prime) (hc : (ps ++ [r]).Pairwise Coprime) :
    φ (ps.prod * r) ≤ (ps.map (· - 1)).prod * r := by
  induction ps with
  | nil => simpa using totient_le r
  | cons p ps ih =>
    rw [List.cons_append, List.pairwise_cons] at hc
    rw [List.prod_cons, mul_assoc, totient_mul ((coprime_list_prod_right_iff.2 fun x hx =>
      hc.1 x (by simp [hx])).mul_right (hc.1 r (by simp))), totient_prime (hp p (by simp)),
      List.map_cons, List.prod_cons, mul_assoc]
    exact Nat.mul_le_mul_left _ (ih (fun q hq => hp q (by simp [hq])) hc.2)

theorem key (n q u v : ℕ) (hn : n.Prime) (hq : q.Prime) (h : n + 1 = 2 * q) (h3 : 2 < q)
    (hu : φ (2 * n - 1) ≤ u) (hv : φ (2 * n + 1) ≤ v) (hb : u + v < 2 * n - 2) :
    ¬ a (2 * n) ≤ a (2 * n - 1) := by
  unfold a
  rw [show 2 * n + 2 = 2 * (2 * q) by omega, show 2 * n - 1 + 2 = 2 * n + 1 by omega,
    totient_two_mul_of_odd (hn.odd_of_ne_two (by omega)), totient_prime hn,
    totient_two_mul_of_even (even_two_mul q), totient_two_mul_of_odd (hq.odd_of_ne_two (by omega)),
    totient_prime hq]
  omega

end OMA.D362334

open OMA.D362334 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a362334.main) := fun h =>
  key _ _ _ _ pN pQ (by norm_num) (by norm_num)
    (tb [5, 7, 11, 17, 23, 37, 41, 47, 61, 71, 73] 56059468030168943 (by decide) (by decide))
    (tb [3, 13, 19, 29, 31, 43, 53, 59, 67, 79] 401240544603351941 (by decide) (by decide))
    (by decide +kernel) (h 95115423529155146975568222527593 (by norm_num)).1
