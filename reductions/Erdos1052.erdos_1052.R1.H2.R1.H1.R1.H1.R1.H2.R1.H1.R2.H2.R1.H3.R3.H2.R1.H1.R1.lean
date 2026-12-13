import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H2_R1
import Mathlib
/-! The catalog of Fermat factors is from fermatsearch.org. The prime
claims use Lucas certificates and the seed divisibility is checked by
modular exponentiation. A forced odd successor chain ends at a forbidden
prime or at a forbidden source for 5 or 19. -/

/-! A Fermat-prime factor forces its odd successor factors in the fixed balance. -/

namespace Erdos1052FermatPhases

open Finset

private theorem off_core_of_balance {a : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime)
    (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hr19 : r ≠ 19)
    (hd : r ∣ 2^a * 41553 * (∏ q ∈ S, q)) : r ∈ S := by
  rcases hr.dvd_mul.mp hd with hc | hprod
  · rcases hr.dvd_mul.mp hc with hpow | hconst
    · have heq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow)
      exact (hr2 heq).elim
    · rw [show (41553 : ℕ) = 3^7*19 by decide] at hconst
      rcases hr.dvd_mul.mp hconst with hpow | hdiv
      · exact (hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow hpow))).elim
      · exact (hr19 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 19)).mp hdiv)).elim
  · obtain ⟨q,hq,hdiv⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    exact ((Nat.prime_dvd_prime_iff_eq hr (hS q hq)).mp hdiv).symm ▸ hq

/-- Write the distinguished donor back into the prime support. Every odd
prime outside the constant core supplied by the seed or a successor is forced. -/
theorem forces_support {a p k : ℕ} {R : Finset ℕ}
    (hp : p.Prime ∧ p ∉ ({2,3,5,19,7,17,67,83,331,661} : Finset ℕ))
    (hpR : p ∉ R)
    (hR : ∀ q ∈ R, q.Prime ∧ q ∉ ({2,3,5,19,7,17,67,83,331,661} : Finset ℕ) ∧
      ¬ 5 ∣ q+1 ∧ ¬ 19 ∣ q+1)
    (hp5 : ¬ 5 ∣ p+1) (hpk : p+1 = 57*k)
    (he : (2^a+1)*32768*k*(∏ q ∈ R, (q+1)) = 2^a*729*p*(∏ q ∈ R, q)) :
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ≠ 19 →
      r ∣ 2^a+1 → r ∈ insert p R) ∧
    (∀ q ∈ insert p R, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ≠ 19 →
      r ∣ q+1 → r ∈ insert p R) ∧
    (∀ q ∈ insert p R,
      q ∉ ({2,3,5,19,7,17,67,83,331,661} : Finset ℕ) ∧
      (¬ 5 ∣ q+1) ∧ (19 ∣ q+1 → 3 ∣ q+1)) := by
  let S := insert p R
  have hS (q : ℕ) (hq : q ∈ S) : q.Prime := by
    rcases mem_insert.mp hq with rfl | hq
    · exact hp.1
    · exact (hR q hq).1
  have hbalance : (2^a+1)*32768*(∏ q ∈ S, (q+1)) = 2^a*41553*(∏ q ∈ S, q) := by
    dsimp [S]
    rw [prod_insert hpR (f := fun q : ℕ => q+1), prod_insert hpR (f := fun q : ℕ => q), hpk]
    calc
      _ = 57*((2^a+1)*32768*k*(∏ q ∈ R, (q+1))) := by ring
      _ = _ := by rw [he]; ring
  have hforce (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hr19 : r ≠ 19)
      (hd : r ∣ (2^a+1)*32768*(∏ q ∈ S, (q+1))) : r ∈ S := by
    rw [hbalance] at hd
    exact off_core_of_balance hS r hr hr2 hr3 hr19 hd
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hr2 hr3 hr19 hd
    exact hforce r hr hr2 hr3 hr19 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  · intro q hq r hr hr2 hr3 hr19 hd
    have hqS : q ∈ S := hq
    have hd' : r ∣ (∏ v ∈ S, (v+1)) := hd.trans (dvd_prod_of_mem (fun v => v+1) hqS)
    exact hforce r hr hr2 hr3 hr19
      (dvd_mul_of_dvd_right hd' _)
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨hp.2,hp5,fun _ => by rw [hpk]; exact dvd_mul_of_dvd_left (by decide : 3 ∣ 57) _⟩
    · exact ⟨(hR q hq).2.1,(hR q hq).2.2.1,fun hh => ((hR q hq).2.2.2 hh).elim⟩

/-- A root certificate for the Fermat number of index `b` applies to
every exponent whose two-adic valuation is exactly `b`. -/
theorem root_at_phase {a b r : ℕ} (hphase : a % 2^(b+1) = 2^b)
    (hroot : (2 : ZMod r)^(2^b) = -1) :
    r ∣ 2^a+1 := by
  have ha : a = 2^b+2^(b+1)*(a/2^(b+1)) := by
    rw [← hphase, Nat.mod_add_div]
  have hs : (2 : ZMod r)^(2^(b+1)) = 1 := by
    rw [show (2:ℕ)^(b+1) = 2^b*2 by rw [pow_succ], pow_mul, hroot]
    simp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  conv_lhs => rw [ha, pow_add, pow_mul, hroot, hs, one_pow, mul_one, neg_add_cancel]

end Erdos1052FermatPhases


/-! Lucas certificates for the Fermat phase factors and their successors. -/

namespace FermatPhasePrimes

open Finset

private theorem primeDivisor (p : ℕ) (hp : p.Prime) (xs : List (ℕ × ℕ))
    (hxs : ∀ x ∈ xs, x.1.Prime) (hd : p ∣ (xs.map (fun x => x.1 ^ x.2)).prod) :
    ∃ x ∈ xs, x.1 = p := by
  induction xs with
  | nil =>
    have h : p ∣ 1 := hd
    exact (hp.not_dvd_one h).elim
  | cons x tail ih =>
    have hd' : p ∣ x.1 ^ x.2 * (tail.map (fun x => x.1 ^ x.2)).prod := hd
    rcases hp.dvd_mul.mp hd' with h | h
    · exact ⟨x, List.mem_cons_self, ((Nat.prime_dvd_prime_iff_eq hp
        (hxs x List.mem_cons_self)).mp (hp.dvd_of_dvd_pow h)).symm⟩
    · obtain ⟨t, ht, htp⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) h
      exact ⟨t, List.mem_cons_of_mem _ ht, htp⟩

theorem primeFromFactors (p g : ℕ) (xs : List (ℕ × ℕ))
    (hprod : (xs.map (fun x => x.1 ^ x.2)).prod = p - 1)
    (hxs : ∀ x ∈ xs, x.1.Prime)
    (hfull : (g : ZMod p) ^ (p - 1) = 1)
    (hlucas : ∀ x ∈ xs, (g : ZMod p) ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) hfull
  intro q hq hd
  obtain ⟨x, hx, rfl⟩ := primeDivisor q hq xs hxs (hprod ▸ hd)
  exact hlucas x hx

theorem prime_7 : Nat.Prime 7 := by
  decide

theorem prime_13 : Nat.Prime 13 := by
  decide

theorem prime_17 : Nat.Prime 17 := by
  decide

theorem prime_29 : Nat.Prime 29 := by
  decide

theorem prime_37 : Nat.Prime 37 := by
  decide

theorem prime_41 : Nat.Prime 41 := by
  decide

theorem prime_67 : Nat.Prime 67 := by
  decide

theorem prime_73 : Nat.Prime 73 := by
  decide

theorem prime_79 : Nat.Prime 79 := by
  decide

theorem prime_89 : Nat.Prime 89 := by
  decide

theorem prime_2 : Nat.Prime 2 := by
  decide

theorem prime_5 : Nat.Prime 5 := by
  decide

theorem prime_101 : Nat.Prime 101 := by
  apply primeFromFactors 101 2 [(2, 2), (5, 2)]
  · decide +kernel
  · simp [prime_2, prime_5]
  · rw [show 101 - 1 = 100 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 101 - 1 = 100 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3 : Nat.Prime 3 := by
  decide

theorem prime_103 : Nat.Prime 103 := by
  apply primeFromFactors 103 5 [(2, 1), (3, 1), (17, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_17]
  · rw [show 103 - 1 = 102 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 103 - 1 = 102 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_23 : Nat.Prime 23 := by
  decide

theorem prime_139 : Nat.Prime 139 := by
  apply primeFromFactors 139 2 [(2, 1), (3, 1), (23, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_23]
  · rw [show 139 - 1 = 138 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 139 - 1 = 138 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_149 : Nat.Prime 149 := by
  apply primeFromFactors 149 2 [(2, 2), (37, 1)]
  · decide +kernel
  · simp [prime_2, prime_37]
  · rw [show 149 - 1 = 148 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 149 - 1 = 148 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_151 : Nat.Prime 151 := by
  apply primeFromFactors 151 6 [(2, 1), (3, 1), (5, 2)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5]
  · rw [show 151 - 1 = 150 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 151 - 1 = 150 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_157 : Nat.Prime 157 := by
  apply primeFromFactors 157 5 [(2, 2), (3, 1), (13, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_13]
  · rw [show 157 - 1 = 156 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 157 - 1 = 156 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_83 : Nat.Prime 83 := by
  decide

theorem prime_167 : Nat.Prime 167 := by
  apply primeFromFactors 167 5 [(2, 1), (83, 1)]
  · decide +kernel
  · simp [prime_2, prime_83]
  · rw [show 167 - 1 = 166 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 167 - 1 = 166 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_179 : Nat.Prime 179 := by
  apply primeFromFactors 179 2 [(2, 1), (89, 1)]
  · decide +kernel
  · simp [prime_2, prime_89]
  · rw [show 179 - 1 = 178 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 179 - 1 = 178 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_11 : Nat.Prime 11 := by
  decide

theorem prime_199 : Nat.Prime 199 := by
  apply primeFromFactors 199 3 [(2, 1), (3, 2), (11, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_11]
  · rw [show 199 - 1 = 198 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 199 - 1 = 198 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_19 : Nat.Prime 19 := by
  decide

theorem prime_419 : Nat.Prime 419 := by
  apply primeFromFactors 419 2 [(2, 1), (11, 1), (19, 1)]
  · decide +kernel
  · simp [prime_2, prime_11, prime_19]
  · rw [show 419 - 1 = 418 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 419 - 1 = 418 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_439 : Nat.Prime 439 := by
  apply primeFromFactors 439 15 [(2, 1), (3, 1), (73, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_73]
  · rw [show 439 - 1 = 438 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 439 - 1 = 438 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_877 : Nat.Prime 877 := by
  apply primeFromFactors 877 2 [(2, 2), (3, 1), (73, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_73]
  · rw [show 877 - 1 = 876 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 877 - 1 = 876 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1259 : Nat.Prime 1259 := by
  apply primeFromFactors 1259 2 [(2, 1), (17, 1), (37, 1)]
  · decide +kernel
  · simp [prime_2, prime_17, prime_37]
  · rw [show 1259 - 1 = 1258 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1259 - 1 = 1258 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1871 : Nat.Prime 1871 := by
  apply primeFromFactors 1871 14 [(2, 1), (5, 1), (11, 1), (17, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_11, prime_17]
  · rw [show 1871 - 1 = 1870 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 1871 - 1 = 1870 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2029 : Nat.Prime 2029 := by
  apply primeFromFactors 2029 2 [(2, 2), (3, 1), (13, 2)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_13]
  · rw [show 2029 - 1 = 2028 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2029 - 1 = 2028 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4057 : Nat.Prime 4057 := by
  apply primeFromFactors 4057 5 [(2, 3), (3, 1), (13, 2)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_13]
  · rw [show 4057 - 1 = 4056 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 4057 - 1 = 4056 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1511 : Nat.Prime 1511 := by
  apply primeFromFactors 1511 11 [(2, 1), (5, 1), (151, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_151]
  · rw [show 1511 - 1 = 1510 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1511 - 1 = 1510 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3023 : Nat.Prime 3023 := by
  apply primeFromFactors 3023 5 [(2, 1), (1511, 1)]
  · decide +kernel
  · simp [prime_2, prime_1511]
  · rw [show 3023 - 1 = 3022 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 3023 - 1 = 3022 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_6047 : Nat.Prime 6047 := by
  apply primeFromFactors 6047 5 [(2, 1), (3023, 1)]
  · decide +kernel
  · simp [prime_2, prime_3023]
  · rw [show 6047 - 1 = 6046 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 6047 - 1 = 6046 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_7541 : Nat.Prime 7541 := by
  apply primeFromFactors 7541 2 [(2, 2), (5, 1), (13, 1), (29, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_13, prime_29]
  · rw [show 7541 - 1 = 7540 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 7541 - 1 = 7540 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_11621 : Nat.Prime 11621 := by
  apply primeFromFactors 11621 2 [(2, 2), (5, 1), (7, 1), (83, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_7, prime_83]
  · rw [show 11621 - 1 = 11620 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 11621 - 1 = 11620 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_991 : Nat.Prime 991 := by
  apply primeFromFactors 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_11]
  · rw [show 991 - 1 = 990 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 991 - 1 = 990 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_17839 : Nat.Prime 17839 := by
  apply primeFromFactors 17839 6 [(2, 1), (3, 2), (991, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_991]
  · rw [show 17839 - 1 = 17838 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 17839 - 1 = 17838 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1667 : Nat.Prime 1667 := by
  apply primeFromFactors 1667 2 [(2, 1), (7, 2), (17, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_17]
  · rw [show 1667 - 1 = 1666 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1667 - 1 = 1666 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_23339 : Nat.Prime 23339 := by
  apply primeFromFactors 23339 2 [(2, 1), (7, 1), (1667, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_1667]
  · rw [show 23339 - 1 = 23338 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 23339 - 1 = 23338 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_35677 : Nat.Prime 35677 := by
  apply primeFromFactors 35677 2 [(2, 2), (3, 2), (991, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_991]
  · rw [show 35677 - 1 = 35676 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 35677 - 1 = 35676 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_114689 : Nat.Prime 114689 := by
  apply primeFromFactors 114689 3 [(2, 14), (7, 1)]
  · decide +kernel
  · simp [prime_2, prime_7]
  · rw [show 114689 - 1 = 114688 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 114689 - 1 = 114688 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_319489 : Nat.Prime 319489 := by
  apply primeFromFactors 319489 23 [(2, 13), (3, 1), (13, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_13]
  · rw [show 319489 - 1 = 319488 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 319489 - 1 = 319488 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_59 : Nat.Prime 59 := by
  decide

theorem prime_46021 : Nat.Prime 46021 := by
  apply primeFromFactors 46021 2 [(2, 2), (3, 1), (5, 1), (13, 1), (59, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_13, prime_59]
  · rw [show 46021 - 1 = 46020 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 46021 - 1 = 46020 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1012463 : Nat.Prime 1012463 := by
  apply primeFromFactors 1012463 5 [(2, 1), (11, 1), (46021, 1)]
  · decide +kernel
  · simp [prime_2, prime_11, prime_46021]
  · rw [show 1012463 - 1 = 1012462 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1012463 - 1 = 1012462 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2424833 : Nat.Prime 2424833 := by
  apply primeFromFactors 2424833 3 [(2, 16), (37, 1)]
  · decide +kernel
  · simp [prime_2, prime_37]
  · rw [show 2424833 - 1 = 2424832 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 2424833 - 1 = 2424832 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3653777 : Nat.Prime 3653777 := by
  apply primeFromFactors 3653777 3 [(2, 4), (7, 1), (17, 1), (19, 1), (101, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_17, prime_19, prime_101]
  · rw [show 3653777 - 1 = 3653776 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 3653777 - 1 = 3653776 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_53 : Nat.Prime 53 := by
  decide

theorem prime_26713 : Nat.Prime 26713 := by
  apply primeFromFactors 26713 10 [(2, 3), (3, 2), (7, 1), (53, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_53]
  · rw [show 26713 - 1 = 26712 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 26713 - 1 = 26712 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_5235749 : Nat.Prime 5235749 := by
  apply primeFromFactors 5235749 2 [(2, 2), (7, 2), (26713, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_26713]
  · rw [show 5235749 - 1 = 5235748 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 5235749 - 1 = 5235748 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_13631489 : Nat.Prime 13631489 := by
  apply primeFromFactors 13631489 15 [(2, 20), (13, 1)]
  · decide +kernel
  · simp [prime_2, prime_13]
  · rw [show 13631489 - 1 = 13631488 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 13631489 - 1 = 13631488 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_31 : Nat.Prime 31 := by
  decide

theorem prime_16149761 : Nat.Prime 16149761 := by
  apply primeFromFactors 16149761 6 [(2, 8), (5, 1), (11, 1), (31, 1), (37, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_11, prime_31, prime_37]
  · rw [show 16149761 - 1 = 16149760 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 16149761 - 1 = 16149760 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_291271 : Nat.Prime 291271 := by
  apply primeFromFactors 291271 15 [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (73, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_7, prime_19, prime_73]
  · rw [show 291271 - 1 = 291270 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 291271 - 1 = 291270 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3495253 : Nat.Prime 3495253 := by
  apply primeFromFactors 3495253 2 [(2, 2), (3, 1), (291271, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_291271]
  · rw [show 3495253 - 1 = 3495252 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 3495253 - 1 = 3495252 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_13981013 : Nat.Prime 13981013 := by
  apply primeFromFactors 13981013 2 [(2, 2), (3495253, 1)]
  · decide +kernel
  · simp [prime_2, prime_3495253]
  · rw [show 13981013 - 1 = 13981012 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 13981013 - 1 = 13981012 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_27962027 : Nat.Prime 27962027 := by
  apply primeFromFactors 27962027 2 [(2, 1), (13981013, 1)]
  · decide +kernel
  · simp [prime_2, prime_13981013]
  · rw [show 27962027 - 1 = 27962026 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 27962027 - 1 = 27962026 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_167772161 : Nat.Prime 167772161 := by
  apply primeFromFactors 167772161 3 [(2, 25), (5, 1)]
  · decide +kernel
  · simp [prime_2, prime_5]
  · rw [show 167772161 - 1 = 167772160 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 167772161 - 1 = 167772160 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_825753601 : Nat.Prime 825753601 := by
  apply primeFromFactors 825753601 23 [(2, 19), (3, 2), (5, 2), (7, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_7]
  · rw [show 825753601 - 1 = 825753600 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 825753601 - 1 = 825753600 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_193 : Nat.Prime 193 := by
  apply primeFromFactors 193 5 [(2, 6), (3, 1)]
  · decide +kernel
  · simp [prime_2, prime_3]
  · rw [show 193 - 1 = 192 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 193 - 1 = 192 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1214251009 : Nat.Prime 1214251009 := by
  apply primeFromFactors 1214251009 7 [(2, 21), (3, 1), (193, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_193]
  · rw [show 1214251009 - 1 = 1214251008 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1214251009 - 1 = 1214251008 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_6487031809 : Nat.Prime 6487031809 := by
  apply primeFromFactors 6487031809 7 [(2, 14), (3, 2), (29, 1), (37, 1), (41, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_29, prime_37, prime_41]
  · rw [show 6487031809 - 1 = 6487031808 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 6487031809 - 1 = 6487031808 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1201 : Nat.Prime 1201 := by
  apply primeFromFactors 1201 11 [(2, 4), (3, 1), (5, 2)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5]
  · rw [show 1201 - 1 = 1200 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1201 - 1 = 1200 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_33629 : Nat.Prime 33629 := by
  apply primeFromFactors 33629 2 [(2, 2), (7, 1), (1201, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_1201]
  · rw [show 33629 - 1 = 33628 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 33629 - 1 = 33628 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_70525124609 : Nat.Prime 70525124609 := by
  apply primeFromFactors 70525124609 3 [(2, 21), (33629, 1)]
  · decide +kernel
  · simp [prime_2, prime_33629]
  · rw [show 70525124609 - 1 = 70525124608 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 70525124609 - 1 = 70525124608 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_809 : Nat.Prime 809 := by
  apply primeFromFactors 809 3 [(2, 3), (101, 1)]
  · decide +kernel
  · simp [prime_2, prime_101]
  · rw [show 809 - 1 = 808 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 809 - 1 = 808 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_9011 : Nat.Prime 9011 := by
  apply primeFromFactors 9011 2 [(2, 1), (5, 1), (17, 1), (53, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_17, prime_53]
  · rw [show 9011 - 1 = 9010 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 9011 - 1 = 9010 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_617 : Nat.Prime 617 := by
  apply primeFromFactors 617 3 [(2, 3), (7, 1), (11, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_11]
  · rw [show 617 - 1 = 616 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 617 - 1 = 616 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_23447 : Nat.Prime 23447 := by
  apply primeFromFactors 23447 5 [(2, 1), (19, 1), (617, 1)]
  · decide +kernel
  · simp [prime_2, prime_19, prime_617]
  · rw [show 23447 - 1 = 23446 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 23447 - 1 = 23446 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_341852523707 : Nat.Prime 341852523707 := by
  apply primeFromFactors 341852523707 2 [(2, 1), (809, 1), (9011, 1), (23447, 1)]
  · decide +kernel
  · simp [prime_2, prime_809, prime_9011, prime_23447]
  · rw [show 341852523707 - 1 = 341852523706 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 341852523707 - 1 = 341852523706 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2748779069441 : Nat.Prime 2748779069441 := by
  apply primeFromFactors 2748779069441 3 [(2, 39), (5, 1)]
  · decide +kernel
  · simp [prime_2, prime_5]
  · rw [show 2748779069441 - 1 = 2748779069440 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 2748779069441 - 1 = 2748779069440 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_331 : Nat.Prime 331 := by
  apply primeFromFactors 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_11]
  · rw [show 331 - 1 = 330 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 331 - 1 = 330 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_15227 : Nat.Prime 15227 := by
  apply primeFromFactors 15227 2 [(2, 1), (23, 1), (331, 1)]
  · decide +kernel
  · simp [prime_2, prime_23, prime_331]
  · rw [show 15227 - 1 = 15226 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 15227 - 1 = 15226 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_304541 : Nat.Prime 304541 := by
  apply primeFromFactors 304541 2 [(2, 2), (5, 1), (15227, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_15227]
  · rw [show 304541 - 1 = 304540 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 304541 - 1 = 304540 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_248505457 : Nat.Prime 248505457 := by
  apply primeFromFactors 248505457 11 [(2, 4), (3, 1), (17, 1), (304541, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_17, prime_304541]
  · rw [show 248505457 - 1 = 248505456 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 248505457 - 1 = 248505456 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_994021829 : Nat.Prime 994021829 := by
  apply primeFromFactors 994021829 2 [(2, 2), (248505457, 1)]
  · decide +kernel
  · simp [prime_2, prime_248505457]
  · rw [show 994021829 - 1 = 994021828 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 994021829 - 1 = 994021828 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4306102563229 : Nat.Prime 4306102563229 := by
  apply primeFromFactors 4306102563229 2 [(2, 2), (3, 1), (19, 2), (994021829, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_19, prime_994021829]
  · rw [show 4306102563229 - 1 = 4306102563228 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 4306102563229 - 1 = 4306102563228 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_251 : Nat.Prime 251 := by
  apply primeFromFactors 251 6 [(2, 1), (5, 3)]
  · decide +kernel
  · simp [prime_2, prime_5]
  · rw [show 251 - 1 = 250 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 251 - 1 = 250 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_503 : Nat.Prime 503 := by
  apply primeFromFactors 503 5 [(2, 1), (251, 1)]
  · decide +kernel
  · simp [prime_2, prime_251]
  · rw [show 503 - 1 = 502 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 503 - 1 = 502 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1063 : Nat.Prime 1063 := by
  apply primeFromFactors 1063 3 [(2, 1), (3, 2), (59, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_59]
  · rw [show 1063 - 1 = 1062 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1063 - 1 = 1062 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4485296422913 : Nat.Prime 4485296422913 := by
  apply primeFromFactors 4485296422913 3 [(2, 23), (503, 1), (1063, 1)]
  · decide +kernel
  · simp [prime_2, prime_503, prime_1063]
  · rw [show 4485296422913 - 1 = 4485296422912 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 4485296422913 - 1 = 4485296422912 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_12704513261569 : Nat.Prime 12704513261569 := by
  apply primeFromFactors 12704513261569 11 [(2, 33), (3, 1), (17, 1), (29, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_17, prime_29]
  · rw [show 12704513261569 - 1 = 12704513261568 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 12704513261569 - 1 = 12704513261568 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_47 : Nat.Prime 47 := by
  decide

theorem prime_43 : Nat.Prime 43 := by
  decide

theorem prime_431 : Nat.Prime 431 := by
  apply primeFromFactors 431 7 [(2, 1), (5, 1), (43, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_43]
  · rw [show 431 - 1 = 430 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 431 - 1 = 430 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1597 : Nat.Prime 1597 := by
  apply primeFromFactors 1597 11 [(2, 2), (3, 1), (7, 1), (19, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_19]
  · rw [show 1597 - 1 = 1596 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 1597 - 1 = 1596 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_6389 : Nat.Prime 6389 := by
  apply primeFromFactors 6389 2 [(2, 2), (1597, 1)]
  · decide +kernel
  · simp [prime_2, prime_1597]
  · rw [show 6389 - 1 = 6388 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 6389 - 1 = 6388 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_27536591 : Nat.Prime 27536591 := by
  apply primeFromFactors 27536591 11 [(2, 1), (5, 1), (431, 1), (6389, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_431, prime_6389]
  · rw [show 27536591 - 1 = 27536590 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 27536591 - 1 = 27536590 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_12810187352747 : Nat.Prime 12810187352747 := by
  apply primeFromFactors 12810187352747 2 [(2, 1), (7, 2), (47, 1), (101, 1), (27536591, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_47, prime_101, prime_27536591]
  · rw [show 12810187352747 - 1 = 12810187352746 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 12810187352747 - 1 = 12810187352746 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_25409026523137 : Nat.Prime 25409026523137 := by
  apply primeFromFactors 25409026523137 5 [(2, 34), (3, 1), (17, 1), (29, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_17, prime_29]
  · rw [show 25409026523137 - 1 = 25409026523136 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 25409026523137 - 1 = 25409026523136 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_46179488366593 : Nat.Prime 46179488366593 := by
  apply primeFromFactors 46179488366593 11 [(2, 41), (3, 1), (7, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7]
  · rw [show 46179488366593 - 1 = 46179488366592 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 46179488366593 - 1 = 46179488366592 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_137 : Nat.Prime 137 := by
  apply primeFromFactors 137 3 [(2, 3), (17, 1)]
  · decide +kernel
  · simp [prime_2, prime_17]
  · rw [show 137 - 1 = 136 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 137 - 1 = 136 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_76861124116481 : Nat.Prime 76861124116481 := by
  apply primeFromFactors 76861124116481 7 [(2, 29), (5, 1), (11, 1), (19, 1), (137, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_11, prime_19, prime_137]
  · rw [show 76861124116481 - 1 = 76861124116480 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 76861124116481 - 1 = 76861124116480 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_30941 : Nat.Prime 30941 := by
  apply primeFromFactors 30941 2 [(2, 2), (5, 1), (7, 1), (13, 1), (17, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_7, prime_13, prime_17]
  · rw [show 30941 - 1 = 30940 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 30941 - 1 = 30940 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_38222840587 : Nat.Prime 38222840587 := by
  apply primeFromFactors 38222840587 3 [(2, 1), (3, 1), (7, 1), (67, 1), (439, 1), (30941, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_67, prime_439, prime_30941]
  · rw [show 38222840587 - 1 = 38222840586 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 38222840587 - 1 = 38222840586 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_133627050692153 : Nat.Prime 133627050692153 := by
  apply primeFromFactors 133627050692153 3 [(2, 3), (19, 1), (23, 1), (38222840587, 1)]
  · decide +kernel
  · simp [prime_2, prime_19, prime_23, prime_38222840587]
  · rw [show 133627050692153 - 1 = 133627050692152 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 133627050692153 - 1 = 133627050692152 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_151413703311361 : Nat.Prime 151413703311361 := by
  apply primeFromFactors 151413703311361 33 [(2, 30), (3, 1), (5, 1), (7, 1), (17, 1), (79, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_7, prime_17, prime_79]
  · rw [show 151413703311361 - 1 = 151413703311360 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 151413703311361 - 1 = 151413703311360 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_18773 : Nat.Prime 18773 := by
  apply primeFromFactors 18773 2 [(2, 2), (13, 1), (19, 2)]
  · decide +kernel
  · simp [prime_2, prime_13, prime_19]
  · rw [show 18773 - 1 = 18772 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 18773 - 1 = 18772 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1013 : Nat.Prime 1013 := by
  apply primeFromFactors 1013 3 [(2, 2), (11, 1), (23, 1)]
  · decide +kernel
  · simp [prime_2, prime_11, prime_23]
  · rw [show 1013 - 1 = 1012 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1013 - 1 = 1012 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_71 : Nat.Prime 71 := by
  decide

theorem prime_75403 : Nat.Prime 75403 := by
  apply primeFromFactors 75403 3 [(2, 1), (3, 2), (59, 1), (71, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_59, prime_71]
  · rw [show 75403 - 1 = 75402 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 75403 - 1 = 75402 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_611065913 : Nat.Prime 611065913 := by
  apply primeFromFactors 611065913 3 [(2, 3), (1013, 1), (75403, 1)]
  · decide +kernel
  · simp [prime_2, prime_1013, prime_75403]
  · rw [show 611065913 - 1 = 611065912 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 611065913 - 1 = 611065912 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_206487726925483 : Nat.Prime 206487726925483 := by
  apply primeFromFactors 206487726925483 2 [(2, 1), (3, 2), (18773, 1), (611065913, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_18773, prime_611065913]
  · rw [show 206487726925483 - 1 = 206487726925482 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 206487726925483 - 1 = 206487726925482 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1657 : Nat.Prime 1657 := by
  apply primeFromFactors 1657 11 [(2, 3), (3, 2), (23, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_23]
  · rw [show 1657 - 1 = 1656 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1657 - 1 = 1656 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1095981164658689 : Nat.Prime 1095981164658689 := by
  apply primeFromFactors 1095981164658689 3 [(2, 33), (7, 1), (11, 1), (1657, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_11, prime_1657]
  · rw [show 1095981164658689 - 1 = 1095981164658688 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 1095981164658689 - 1 = 1095981164658688 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_359 : Nat.Prime 359 := by
  apply primeFromFactors 359 7 [(2, 1), (179, 1)]
  · decide +kernel
  · simp [prime_2, prime_179]
  · rw [show 359 - 1 = 358 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 359 - 1 = 358 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_719 : Nat.Prime 719 := by
  apply primeFromFactors 719 11 [(2, 1), (359, 1)]
  · decide +kernel
  · simp [prime_2, prime_359]
  · rw [show 719 - 1 = 718 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 719 - 1 = 718 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2791 : Nat.Prime 2791 := by
  apply primeFromFactors 2791 6 [(2, 1), (3, 2), (5, 1), (31, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_31]
  · rw [show 2791 - 1 = 2790 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 2791 - 1 = 2790 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_16747 : Nat.Prime 16747 := by
  apply primeFromFactors 16747 2 [(2, 1), (3, 1), (2791, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_2791]
  · rw [show 16747 - 1 = 16746 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 16747 - 1 = 16746 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply primeFromFactors 3853149761 6 [(2, 6), (5, 1), (719, 1), (16747, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_719, prime_16747]
  · rw [show 3853149761 - 1 = 3853149760 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 3853149761 - 1 = 3853149760 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply primeFromFactors 1238926361552897 3 [(2, 11), (157, 1), (3853149761, 1)]
  · decide +kernel
  · simp [prime_2, prime_157, prime_3853149761]
  · rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3019 : Nat.Prime 3019 := by
  apply primeFromFactors 3019 2 [(2, 1), (3, 1), (503, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_503]
  · rw [show 3019 - 1 = 3018 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 3019 - 1 = 3018 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2405286912458753 : Nat.Prime 2405286912458753 := by
  apply primeFromFactors 2405286912458753 3 [(2, 31), (7, 1), (53, 1), (3019, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_53, prime_3019]
  · rw [show 2405286912458753 - 1 = 2405286912458752 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 2405286912458753 - 1 = 2405286912458752 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_379 : Nat.Prime 379 := by
  apply primeFromFactors 379 2 [(2, 1), (3, 3), (7, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7]
  · rw [show 379 - 1 = 378 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 379 - 1 = 378 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2917004348489729 : Nat.Prime 2917004348489729 := by
  apply primeFromFactors 2917004348489729 3 [(2, 40), (7, 1), (379, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_379]
  · rw [show 2917004348489729 - 1 = 2917004348489728 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2917004348489729 - 1 = 2917004348489728 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2389 : Nat.Prime 2389 := by
  apply primeFromFactors 2389 2 [(2, 2), (3, 1), (199, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_199]
  · rw [show 2389 - 1 = 2388 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2389 - 1 = 2388 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4945231 : Nat.Prime 4945231 := by
  apply primeFromFactors 4945231 3 [(2, 1), (3, 2), (5, 1), (23, 1), (2389, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_23, prime_2389]
  · rw [show 4945231 - 1 = 4945230 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 4945231 - 1 = 4945230 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_284489248969 : Nat.Prime 284489248969 := by
  apply primeFromFactors 284489248969 11 [(2, 3), (3, 2), (17, 1), (47, 1), (4945231, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_17, prime_47, prime_4945231]
  · rw [show 284489248969 - 1 = 284489248968 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 284489248969 - 1 = 284489248968 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_37552580863909 : Nat.Prime 37552580863909 := by
  apply primeFromFactors 37552580863909 6 [(2, 2), (3, 1), (11, 1), (284489248969, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_11, prime_284489248969]
  · rw [show 37552580863909 - 1 = 37552580863908 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 37552580863909 - 1 = 37552580863908 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_38754263451554089 : Nat.Prime 38754263451554089 := by
  apply primeFromFactors 38754263451554089 19 [(2, 3), (3, 1), (43, 1), (37552580863909, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_43, prime_37552580863909]
  · rw [show 38754263451554089 - 1 = 38754263451554088 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 38754263451554089 - 1 = 38754263451554088 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_131 : Nat.Prime 131 := by
  apply primeFromFactors 131 2 [(2, 1), (5, 1), (13, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_13]
  · rw [show 131 - 1 = 130 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 131 - 1 = 130 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4877 : Nat.Prime 4877 := by
  apply primeFromFactors 4877 2 [(2, 2), (23, 1), (53, 1)]
  · decide +kernel
  · simp [prime_2, prime_23, prime_53]
  · rw [show 4877 - 1 = 4876 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 4877 - 1 = 4876 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_733985329951 : Nat.Prime 733985329951 := by
  apply primeFromFactors 733985329951 3 [(2, 1), (3, 3), (5, 2), (23, 1), (37, 1), (131, 1), (4877, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_23, prime_37, prime_131, prime_4877]
  · rw [show 733985329951 - 1 = 733985329950 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 733985329951 - 1 = 733985329950 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_69545110012857251 : Nat.Prime 69545110012857251 := by
  apply primeFromFactors 69545110012857251 2 [(2, 1), (5, 3), (379, 1), (733985329951, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_379, prime_733985329951]
  · rw [show 69545110012857251 - 1 = 69545110012857250 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 69545110012857251 - 1 = 69545110012857250 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_77508526903108177 : Nat.Prime 77508526903108177 := by
  apply primeFromFactors 77508526903108177 5 [(2, 4), (3, 1), (43, 1), (37552580863909, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_43, prime_37552580863909]
  · rw [show 77508526903108177 - 1 = 77508526903108176 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 77508526903108177 - 1 = 77508526903108176 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_181 : Nat.Prime 181 := by
  apply primeFromFactors 181 2 [(2, 2), (3, 2), (5, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5]
  · rw [show 181 - 1 = 180 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 181 - 1 = 180 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1811 : Nat.Prime 1811 := by
  apply primeFromFactors 1811 6 [(2, 1), (5, 1), (181, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_181]
  · rw [show 1811 - 1 = 1810 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1811 - 1 = 1810 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_204393464266227713 : Nat.Prime 204393464266227713 := by
  apply primeFromFactors 204393464266227713 3 [(2, 27), (7, 2), (131, 2), (1811, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_131, prime_1811]
  · rw [show 204393464266227713 - 1 = 204393464266227712 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 204393464266227713 - 1 = 204393464266227712 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_223 : Nat.Prime 223 := by
  apply primeFromFactors 223 3 [(2, 1), (3, 1), (37, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_37]
  · rw [show 223 - 1 = 222 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 223 - 1 = 222 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1529992420282859521 : Nat.Prime 1529992420282859521 := by
  apply primeFromFactors 1529992420282859521 11 [(2, 45), (3, 1), (5, 1), (13, 1), (223, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_13, prime_223]
  · rw [show 1529992420282859521 - 1 = 1529992420282859520 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 1529992420282859521 - 1 = 1529992420282859520 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_727 : Nat.Prime 727 := by
  apply primeFromFactors 727 5 [(2, 1), (3, 1), (11, 2)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_11]
  · rw [show 727 - 1 = 726 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 727 - 1 = 726 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4363 : Nat.Prime 4363 := by
  apply primeFromFactors 4363 2 [(2, 1), (3, 1), (727, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_727]
  · rw [show 4363 - 1 = 4362 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 4363 - 1 = 4362 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2687 : Nat.Prime 2687 := by
  apply primeFromFactors 2687 5 [(2, 1), (17, 1), (79, 1)]
  · decide +kernel
  · simp [prime_2, prime_17, prime_79]
  · rw [show 2687 - 1 = 2686 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2687 - 1 = 2686 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4441 : Nat.Prime 4441 := by
  apply primeFromFactors 4441 21 [(2, 3), (3, 1), (5, 1), (37, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_37]
  · rw [show 4441 - 1 = 4440 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 4441 - 1 = 4440 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_525050549 : Nat.Prime 525050549 := by
  apply primeFromFactors 525050549 3 [(2, 2), (11, 1), (2687, 1), (4441, 1)]
  · decide +kernel
  · simp [prime_2, prime_11, prime_2687, prime_4441]
  · rw [show 525050549 - 1 = 525050548 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 525050549 - 1 = 525050548 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3603109844542291969 : Nat.Prime 3603109844542291969 := by
  apply primeFromFactors 3603109844542291969 11 [(2, 19), (3, 1), (4363, 1), (525050549, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_4363, prime_525050549]
  · rw [show 3603109844542291969 - 1 = 3603109844542291968 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 3603109844542291969 - 1 = 3603109844542291968 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4179340454199820289 : Nat.Prime 4179340454199820289 := by
  apply primeFromFactors 4179340454199820289 3 [(2, 57), (29, 1)]
  · decide +kernel
  · simp [prime_2, prime_29]
  · rw [show 4179340454199820289 - 1 = 4179340454199820288 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 4179340454199820289 - 1 = 4179340454199820288 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_127 : Nat.Prime 127 := by
  apply primeFromFactors 127 3 [(2, 1), (3, 2), (7, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7]
  · rw [show 127 - 1 = 126 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 127 - 1 = 126 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_337 : Nat.Prime 337 := by
  apply primeFromFactors 337 10 [(2, 4), (3, 1), (7, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7]
  · rw [show 337 - 1 = 336 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 337 - 1 = 336 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1289 : Nat.Prime 1289 := by
  apply primeFromFactors 1289 6 [(2, 3), (7, 1), (23, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_23]
  · rw [show 1289 - 1 = 1288 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1289 - 1 = 1288 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_649657 : Nat.Prime 649657 := by
  apply primeFromFactors 649657 5 [(2, 3), (3, 2), (7, 1), (1289, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_1289]
  · rw [show 649657 - 1 = 649656 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 649657 - 1 = 649656 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_92737 : Nat.Prime 92737 := by
  apply primeFromFactors 92737 5 [(2, 6), (3, 2), (7, 1), (23, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_23]
  · rw [show 92737 - 1 = 92736 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 92737 - 1 = 92736 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_9097024474706080249 : Nat.Prime 9097024474706080249 := by
  apply primeFromFactors 9097024474706080249 22 [(2, 3), (3, 2), (7, 2), (127, 1), (337, 1), (649657, 1), (92737, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_127, prime_337, prime_649657, prime_92737]
  · rw [show 9097024474706080249 - 1 = 9097024474706080248 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 9097024474706080249 - 1 = 9097024474706080248 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_219055085875300925441 : Nat.Prime 219055085875300925441 := by
  apply primeFromFactors 219055085875300925441 3 [(2, 61), (5, 1), (19, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_19]
  · rw [show 219055085875300925441 - 1 = 219055085875300925440 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 219055085875300925441 - 1 = 219055085875300925440 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1328165573307087716353 : Nat.Prime 1328165573307087716353 := by
  apply primeFromFactors 1328165573307087716353 7 [(2, 67), (3, 2)]
  · decide +kernel
  · simp [prime_2, prime_3]
  · rw [show 1328165573307087716353 - 1 = 1328165573307087716352 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 1328165573307087716353 - 1 = 1328165573307087716352 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_274069 : Nat.Prime 274069 := by
  apply primeFromFactors 274069 2 [(2, 2), (3, 2), (23, 1), (331, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_23, prime_331]
  · rw [show 274069 - 1 = 274068 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 274069 - 1 = 274068 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_9318347 : Nat.Prime 9318347 := by
  apply primeFromFactors 9318347 2 [(2, 1), (17, 1), (274069, 1)]
  · decide +kernel
  · simp [prime_2, prime_17, prime_274069]
  · rw [show 9318347 - 1 = 9318346 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 9318347 - 1 = 9318346 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1766730974551267606529 : Nat.Prime 1766730974551267606529 := by
  apply primeFromFactors 1766730974551267606529 11 [(2, 36), (31, 1), (89, 1), (9318347, 1)]
  · decide +kernel
  · simp [prime_2, prime_31, prime_89, prime_9318347]
  · rw [show 1766730974551267606529 - 1 = 1766730974551267606528 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 1766730974551267606529 - 1 = 1766730974551267606528 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_12497 : Nat.Prime 12497 := by
  apply primeFromFactors 12497 3 [(2, 4), (11, 1), (71, 1)]
  · decide +kernel
  · simp [prime_2, prime_11, prime_71]
  · rw [show 12497 - 1 = 12496 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 12497 - 1 = 12496 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_61 : Nat.Prime 61 := by
  decide

theorem prime_367 : Nat.Prime 367 := by
  apply primeFromFactors 367 6 [(2, 1), (3, 1), (61, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_61]
  · rw [show 367 - 1 = 366 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 367 - 1 = 366 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2203 : Nat.Prime 2203 := by
  apply primeFromFactors 2203 5 [(2, 1), (3, 1), (367, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_367]
  · rw [show 2203 - 1 = 2202 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2203 - 1 = 2202 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1783 : Nat.Prime 1783 := by
  apply primeFromFactors 1783 10 [(2, 1), (3, 4), (11, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_11]
  · rw [show 1783 - 1 = 1782 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1783 - 1 = 1782 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_6939437 : Nat.Prime 6939437 := by
  apply primeFromFactors 6939437 2 [(2, 2), (7, 1), (139, 1), (1783, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_139, prime_1783]
  · rw [show 6939437 - 1 = 6939436 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 6939437 - 1 = 6939436 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_55515497 : Nat.Prime 55515497 := by
  apply primeFromFactors 55515497 3 [(2, 3), (6939437, 1)]
  · decide +kernel
  · simp [prime_2, prime_6939437]
  · rw [show 55515497 - 1 = 55515496 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 55515497 - 1 = 55515496 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply primeFromFactors 733803839347 2 [(2, 1), (3, 1), (2203, 1), (55515497, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_2203, prime_55515497]
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 733803839347 - 1 = 733803839346 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply primeFromFactors 5704689200685129054721 21 [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_12497, prime_733803839347]
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_12857380619375557476353 : Nat.Prime 12857380619375557476353 := by
  apply primeFromFactors 12857380619375557476353 3 [(2, 64), (17, 1), (41, 1)]
  · decide +kernel
  · simp [prime_2, prime_17, prime_41]
  · rw [show 12857380619375557476353 - 1 = 12857380619375557476352 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 12857380619375557476353 - 1 = 12857380619375557476352 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2719 : Nat.Prime 2719 := by
  apply primeFromFactors 2719 3 [(2, 1), (3, 2), (151, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_151]
  · rw [show 2719 - 1 = 2718 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2719 - 1 = 2718 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1801 : Nat.Prime 1801 := by
  apply primeFromFactors 1801 11 [(2, 3), (3, 2), (5, 2)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5]
  · rw [show 1801 - 1 = 1800 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1801 - 1 = 1800 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_536699 : Nat.Prime 536699 := by
  apply primeFromFactors 536699 2 [(2, 1), (149, 1), (1801, 1)]
  · decide +kernel
  · simp [prime_2, prime_149, prime_1801]
  · rw [show 536699 - 1 = 536698 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 536699 - 1 = 536698 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_140091319777 : Nat.Prime 140091319777 := by
  apply primeFromFactors 140091319777 10 [(2, 5), (3, 1), (2719, 1), (536699, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_2719, prime_536699]
  · rw [show 140091319777 - 1 = 140091319776 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 140091319777 - 1 = 140091319776 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_46931635677864055013377 : Nat.Prime 46931635677864055013377 := by
  apply primeFromFactors 46931635677864055013377 5 [(2, 33), (3, 1), (13, 1), (140091319777, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_13, prime_140091319777]
  · rw [show 46931635677864055013377 - 1 = 46931635677864055013376 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 46931635677864055013377 - 1 = 46931635677864055013376 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_188894659314785808547841 : Nat.Prime 188894659314785808547841 := by
  apply primeFromFactors 188894659314785808547841 3 [(2, 75), (5, 1)]
  · decide +kernel
  · simp [prime_2, prime_5]
  · rw [show 188894659314785808547841 - 1 = 188894659314785808547840 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 188894659314785808547841 - 1 = 188894659314785808547840 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_109 : Nat.Prime 109 := by
  apply primeFromFactors 109 6 [(2, 2), (3, 3)]
  · decide +kernel
  · simp [prime_2, prime_3]
  · rw [show 109 - 1 = 108 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 109 - 1 = 108 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_6323 : Nat.Prime 6323 := by
  apply primeFromFactors 6323 2 [(2, 1), (29, 1), (109, 1)]
  · decide +kernel
  · simp [prime_2, prime_29, prime_109]
  · rw [show 6323 - 1 = 6322 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 6323 - 1 = 6322 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_12647 : Nat.Prime 12647 := by
  apply primeFromFactors 12647 5 [(2, 1), (6323, 1)]
  · decide +kernel
  · simp [prime_2, prime_6323]
  · rw [show 12647 - 1 = 12646 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 12647 - 1 = 12646 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_75883 : Nat.Prime 75883 := by
  apply primeFromFactors 75883 2 [(2, 1), (3, 1), (12647, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_12647]
  · rw [show 75883 - 1 = 75882 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 75883 - 1 = 75882 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_389591181597081096683521 : Nat.Prime 389591181597081096683521 := by
  apply primeFromFactors 389591181597081096683521 23 [(2, 54), (3, 1), (5, 1), (19, 1), (75883, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_19, prime_75883]
  · rw [show 389591181597081096683521 - 1 = 389591181597081096683520 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 389591181597081096683521 - 1 = 389591181597081096683520 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_839 : Nat.Prime 839 := by
  apply primeFromFactors 839 11 [(2, 1), (419, 1)]
  · decide +kernel
  · simp [prime_2, prime_419]
  · rw [show 839 - 1 = 838 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 839 - 1 = 838 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4457323664018586376077313 : Nat.Prime 4457323664018586376077313 := by
  apply primeFromFactors 4457323664018586376077313 5 [(2, 69), (3, 2), (839, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_839]
  · rw [show 4457323664018586376077313 - 1 = 4457323664018586376077312 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 4457323664018586376077313 - 1 = 4457323664018586376077312 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2887 : Nat.Prime 2887 := by
  apply primeFromFactors 2887 5 [(2, 1), (3, 1), (13, 1), (37, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_13, prime_37]
  · rw [show 2887 - 1 = 2886 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 2887 - 1 = 2886 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_5034929 : Nat.Prime 5034929 := by
  apply primeFromFactors 5034929 6 [(2, 4), (109, 1), (2887, 1)]
  · decide +kernel
  · simp [prime_2, prime_109, prime_2887]
  · rw [show 5034929 - 1 = 5034928 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 5034929 - 1 = 5034928 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_161117729 : Nat.Prime 161117729 := by
  apply primeFromFactors 161117729 3 [(2, 5), (5034929, 1)]
  · decide +kernel
  · simp [prime_2, prime_5034929]
  · rw [show 161117729 - 1 = 161117728 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 161117729 - 1 = 161117728 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1288941833 : Nat.Prime 1288941833 := by
  apply primeFromFactors 1288941833 3 [(2, 3), (161117729, 1)]
  · decide +kernel
  · simp [prime_2, prime_161117729]
  · rw [show 1288941833 - 1 = 1288941832 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 1288941833 - 1 = 1288941832 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_7482850493766970889994241 : Nat.Prime 7482850493766970889994241 := by
  apply primeFromFactors 7482850493766970889994241 21 [(2, 45), (3, 1), (5, 1), (11, 1), (1288941833, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_11, prime_1288941833]
  · rw [show 7482850493766970889994241 - 1 = 7482850493766970889994240 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 7482850493766970889994241 - 1 = 7482850493766970889994240 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_256896736668108699625062401 : Nat.Prime 256896736668108699625062401 := by
  apply primeFromFactors 256896736668108699625062401 3 [(2, 79), (5, 2), (17, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_17]
  · rw [show 256896736668108699625062401 - 1 = 256896736668108699625062400 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 256896736668108699625062401 - 1 = 256896736668108699625062400 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2531 : Nat.Prime 2531 := by
  apply primeFromFactors 2531 2 [(2, 1), (5, 1), (11, 1), (23, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_11, prime_23]
  · rw [show 2531 - 1 = 2530 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 2531 - 1 = 2530 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_281778433 : Nat.Prime 281778433 := by
  apply primeFromFactors 281778433 5 [(2, 8), (3, 1), (13, 3), (167, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_13, prime_167]
  · rw [show 281778433 - 1 = 281778432 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 281778433 - 1 = 281778432 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1204455993476722797657980929 : Nat.Prime 1204455993476722797657980929 := by
  apply primeFromFactors 1204455993476722797657980929 7 [(2, 49), (3, 1), (2531, 1), (281778433, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_2531, prime_281778433]
  · rw [show 1204455993476722797657980929 - 1 = 1204455993476722797657980928 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 1204455993476722797657980929 - 1 = 1204455993476722797657980928 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2408911986953445595315961857 : Nat.Prime 2408911986953445595315961857 := by
  apply primeFromFactors 2408911986953445595315961857 11 [(2, 50), (3, 1), (2531, 1), (281778433, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_2531, prime_281778433]
  · rw [show 2408911986953445595315961857 - 1 = 2408911986953445595315961856 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 2408911986953445595315961857 - 1 = 2408911986953445595315961856 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1847 : Nat.Prime 1847 := by
  apply primeFromFactors 1847 5 [(2, 1), (13, 1), (71, 1)]
  · decide +kernel
  · simp [prime_2, prime_13, prime_71]
  · rw [show 1847 - 1 = 1846 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1847 - 1 = 1846 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_33247 : Nat.Prime 33247 := by
  apply primeFromFactors 33247 5 [(2, 1), (3, 2), (1847, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_1847]
  · rw [show 33247 - 1 = 33246 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 33247 - 1 = 33246 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2634732075339197803231444993 : Nat.Prime 2634732075339197803231444993 := by
  apply primeFromFactors 2634732075339197803231444993 11 [(2, 67), (3, 1), (179, 1), (33247, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_179, prime_33247]
  · rw [show 2634732075339197803231444993 - 1 = 2634732075339197803231444992 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 2634732075339197803231444993 - 1 = 2634732075339197803231444992 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_487 : Nat.Prime 487 := by
  apply primeFromFactors 487 3 [(2, 1), (3, 5)]
  · decide +kernel
  · simp [prime_2, prime_3]
  · rw [show 487 - 1 = 486 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 487 - 1 = 486 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_11689 : Nat.Prime 11689 := by
  apply primeFromFactors 11689 7 [(2, 3), (3, 1), (487, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_487]
  · rw [show 11689 - 1 = 11688 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 11689 - 1 = 11688 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_7855009 : Nat.Prime 7855009 := by
  apply primeFromFactors 7855009 11 [(2, 5), (3, 1), (7, 1), (11689, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_11689]
  · rw [show 7855009 - 1 = 7855008 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 7855009 - 1 = 7855008 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4057181540151185357230047233 : Nat.Prime 4057181540151185357230047233 := by
  apply primeFromFactors 4057181540151185357230047233 3 [(2, 66), (7, 1), (7855009, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_7855009]
  · rw [show 4057181540151185357230047233 - 1 = 4057181540151185357230047232 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 4057181540151185357230047233 - 1 = 4057181540151185357230047232 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_271 : Nat.Prime 271 := by
  apply primeFromFactors 271 6 [(2, 1), (3, 3), (5, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5]
  · rw [show 271 - 1 = 270 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 271 - 1 = 270 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_5241902353849032101525979137 : Nat.Prime 5241902353849032101525979137 := by
  apply primeFromFactors 5241902353849032101525979137 3 [(2, 84), (271, 1)]
  · decide +kernel
  · simp [prime_2, prime_271]
  · rw [show 5241902353849032101525979137 - 1 = 5241902353849032101525979136 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 5241902353849032101525979137 - 1 = 5241902353849032101525979136 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3581 : Nat.Prime 3581 := by
  apply primeFromFactors 3581 2 [(2, 2), (5, 1), (179, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_179]
  · rw [show 3581 - 1 = 3580 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 3581 - 1 = 3580 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_743 : Nat.Prime 743 := by
  apply primeFromFactors 743 5 [(2, 1), (7, 1), (53, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_53]
  · rw [show 743 - 1 = 742 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 743 - 1 = 742 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1487 : Nat.Prime 1487 := by
  apply primeFromFactors 1487 5 [(2, 1), (743, 1)]
  · decide +kernel
  · simp [prime_2, prime_743]
  · rw [show 1487 - 1 = 1486 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 1487 - 1 = 1486 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2027 : Nat.Prime 2027 := by
  apply primeFromFactors 2027 2 [(2, 1), (1013, 1)]
  · decide +kernel
  · simp [prime_2, prime_1013]
  · rw [show 2027 - 1 = 2026 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 2027 - 1 = 2026 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_20756044900397 : Nat.Prime 20756044900397 := by
  apply primeFromFactors 20756044900397 2 [(2, 2), (13, 1), (151, 1), (877, 1), (1487, 1), (2027, 1)]
  · decide +kernel
  · simp [prime_2, prime_13, prime_151, prime_877, prime_1487, prime_2027]
  · rw [show 20756044900397 - 1 = 20756044900396 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 20756044900397 - 1 = 20756044900396 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_326895348124320718380574179329 : Nat.Prime 326895348124320718380574179329 := by
  apply primeFromFactors 326895348124320718380574179329 3 [(2, 42), (3581, 1), (20756044900397, 1)]
  · decide +kernel
  · simp [prime_2, prime_3581, prime_20756044900397]
  · rw [show 326895348124320718380574179329 - 1 = 326895348124320718380574179328 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 326895348124320718380574179329 - 1 = 326895348124320718380574179328 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_20399 : Nat.Prime 20399 := by
  apply primeFromFactors 20399 7 [(2, 1), (7, 1), (31, 1), (47, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_31, prime_47]
  · rw [show 20399 - 1 = 20398 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 20399 - 1 = 20398 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_520961043404985083798310879233 : Nat.Prime 520961043404985083798310879233 := by
  apply primeFromFactors 520961043404985083798310879233 3 [(2, 77), (13, 2), (20399, 1)]
  · decide +kernel
  · simp [prime_2, prime_13, prime_20399]
  · rw [show 520961043404985083798310879233 - 1 = 520961043404985083798310879232 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 520961043404985083798310879233 - 1 = 520961043404985083798310879232 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_107 : Nat.Prime 107 := by
  apply primeFromFactors 107 2 [(2, 1), (53, 1)]
  · decide +kernel
  · simp [prime_2, prime_53]
  · rw [show 107 - 1 = 106 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 107 - 1 = 106 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_863 : Nat.Prime 863 := by
  apply primeFromFactors 863 5 [(2, 1), (431, 1)]
  · decide +kernel
  · simp [prime_2, prime_431]
  · rw [show 863 - 1 = 862 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 863 - 1 = 862 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_7316007754729683197725441917976577 : Nat.Prime 7316007754729683197725441917976577 := by
  apply primeFromFactors 7316007754729683197725441917976577 3 [(2, 96), (107, 1), (863, 1)]
  · decide +kernel
  · simp [prime_2, prime_107, prime_863]
  · rw [show 7316007754729683197725441917976577 - 1 = 7316007754729683197725441917976576 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 7316007754729683197725441917976577 - 1 = 7316007754729683197725441917976576 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_173 : Nat.Prime 173 := by
  apply primeFromFactors 173 2 [(2, 2), (43, 1)]
  · decide +kernel
  · simp [prime_2, prime_43]
  · rw [show 173 - 1 = 172 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 173 - 1 = 172 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2252461 : Nat.Prime 2252461 := by
  apply primeFromFactors 2252461 2 [(2, 2), (3, 1), (5, 1), (7, 1), (31, 1), (173, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_7, prime_31, prime_173]
  · rw [show 2252461 - 1 = 2252460 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 2252461 - 1 = 2252460 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_295319 : Nat.Prime 295319 := by
  apply primeFromFactors 295319 13 [(2, 1), (149, 1), (991, 1)]
  · decide +kernel
  · simp [prime_2, prime_149, prime_991]
  · rw [show 295319 - 1 = 295318 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 295319 - 1 = 295318 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1045429261 : Nat.Prime 1045429261 := by
  apply primeFromFactors 1045429261 6 [(2, 2), (3, 1), (5, 1), (59, 1), (295319, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_59, prime_295319]
  · rw [show 1045429261 - 1 = 1045429260 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 1045429261 - 1 = 1045429260 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_15377 : Nat.Prime 15377 := by
  apply primeFromFactors 15377 3 [(2, 4), (31, 2)]
  · decide +kernel
  · simp [prime_2, prime_31]
  · rw [show 15377 - 1 = 15376 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 15377 - 1 = 15376 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_57223 : Nat.Prime 57223 := by
  apply primeFromFactors 57223 3 [(2, 1), (3, 2), (11, 1), (17, 2)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_11, prime_17]
  · rw [show 57223 - 1 = 57222 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 57223 - 1 = 57222 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_52795084261 : Nat.Prime 52795084261 := by
  apply primeFromFactors 52795084261 11 [(2, 2), (3, 1), (5, 1), (15377, 1), (57223, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_15377, prime_57223]
  · rw [show 52795084261 - 1 = 52795084260 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 52795084261 - 1 = 52795084260 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_64658705994591851009055774868504577 : Nat.Prime 64658705994591851009055774868504577 := by
  apply primeFromFactors 64658705994591851009055774868504577 3 [(2, 24), (31, 1), (2252461, 1), (1045429261, 1), (52795084261, 1)]
  · decide +kernel
  · simp [prime_2, prime_31, prime_2252461, prime_1045429261, prime_52795084261]
  · rw [show 64658705994591851009055774868504577 - 1 = 64658705994591851009055774868504576 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 64658705994591851009055774868504577 - 1 = 64658705994591851009055774868504576 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_773 : Nat.Prime 773 := by
  apply primeFromFactors 773 2 [(2, 2), (193, 1)]
  · decide +kernel
  · simp [prime_2, prime_193]
  · rw [show 773 - 1 = 772 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 773 - 1 = 772 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_329244355096077565991935730125897729 : Nat.Prime 329244355096077565991935730125897729 := by
  apply primeFromFactors 329244355096077565991935730125897729 29 [(2, 104), (3, 1), (7, 1), (773, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_773]
  · rw [show 329244355096077565991935730125897729 - 1 = 329244355096077565991935730125897728 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 329244355096077565991935730125897729 - 1 = 329244355096077565991935730125897728 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_353 : Nat.Prime 353 := by
  apply primeFromFactors 353 3 [(2, 5), (11, 1)]
  · decide +kernel
  · simp [prime_2, prime_11]
  · rw [show 353 - 1 = 352 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 353 - 1 = 352 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4231 : Nat.Prime 4231 := by
  apply primeFromFactors 4231 3 [(2, 1), (3, 2), (5, 1), (47, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_47]
  · rw [show 4231 - 1 = 4230 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 4231 - 1 = 4230 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4027913 : Nat.Prime 4027913 := by
  apply primeFromFactors 4027913 3 [(2, 3), (7, 1), (17, 1), (4231, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_17, prime_4231]
  · rw [show 4027913 - 1 = 4027912 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 4027913 - 1 = 4027912 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_5687413157 : Nat.Prime 5687413157 := by
  apply primeFromFactors 5687413157 2 [(2, 2), (353, 1), (4027913, 1)]
  · decide +kernel
  · simp [prime_2, prime_353, prime_4027913]
  · rw [show 5687413157 - 1 = 5687413156 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 5687413157 - 1 = 5687413156 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2297714915429 : Nat.Prime 2297714915429 := by
  apply primeFromFactors 2297714915429 2 [(2, 2), (101, 1), (5687413157, 1)]
  · decide +kernel
  · simp [prime_2, prime_101, prime_5687413157]
  · rw [show 2297714915429 - 1 = 2297714915428 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2297714915429 - 1 = 2297714915428 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_357393347081793620781479724788482049 : Nat.Prime 357393347081793620781479724788482049 := by
  apply primeFromFactors 357393347081793620781479724788482049 3 [(2, 68), (17, 1), (31, 1), (2297714915429, 1)]
  · decide +kernel
  · simp [prime_2, prime_17, prime_31, prime_2297714915429]
  · rw [show 357393347081793620781479724788482049 - 1 = 357393347081793620781479724788482048 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 357393347081793620781479724788482049 - 1 = 357393347081793620781479724788482048 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_7151 : Nat.Prime 7151 := by
  apply primeFromFactors 7151 7 [(2, 1), (5, 2), (11, 1), (13, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_11, prime_13]
  · rw [show 7151 - 1 = 7150 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 7151 - 1 = 7150 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_6922169 : Nat.Prime 6922169 := by
  apply primeFromFactors 6922169 3 [(2, 3), (11, 2), (7151, 1)]
  · decide +kernel
  · simp [prime_2, prime_11, prime_7151]
  · rw [show 6922169 - 1 = 6922168 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 6922169 - 1 = 6922168 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_927570647 : Nat.Prime 927570647 := by
  apply primeFromFactors 927570647 5 [(2, 1), (67, 1), (6922169, 1)]
  · decide +kernel
  · simp [prime_2, prime_67, prime_6922169]
  · rw [show 927570647 - 1 = 927570646 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 927570647 - 1 = 927570646 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_7420565177 : Nat.Prime 7420565177 := by
  apply primeFromFactors 7420565177 3 [(2, 3), (927570647, 1)]
  · decide +kernel
  · simp [prime_2, prime_927570647]
  · rw [show 7420565177 - 1 = 7420565176 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 7420565177 - 1 = 7420565176 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_549121823099 : Nat.Prime 549121823099 := by
  apply primeFromFactors 549121823099 2 [(2, 1), (37, 1), (7420565177, 1)]
  · decide +kernel
  · simp [prime_2, prime_37, prime_7420565177]
  · rw [show 549121823099 - 1 = 549121823098 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 549121823099 - 1 = 549121823098 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1033 : Nat.Prime 1033 := by
  apply primeFromFactors 1033 5 [(2, 3), (3, 1), (43, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_43]
  · rw [show 1033 - 1 = 1032 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1033 - 1 = 1032 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4133 : Nat.Prime 4133 := by
  apply primeFromFactors 4133 2 [(2, 2), (1033, 1)]
  · decide +kernel
  · simp [prime_2, prime_1033]
  · rw [show 4133 - 1 = 4132 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 4133 - 1 = 4132 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_24799 : Nat.Prime 24799 := by
  apply primeFromFactors 24799 6 [(2, 1), (3, 1), (4133, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_4133]
  · rw [show 24799 - 1 = 24798 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 24799 - 1 = 24798 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_373 : Nat.Prime 373 := by
  apply primeFromFactors 373 2 [(2, 2), (3, 1), (31, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_31]
  · rw [show 373 - 1 = 372 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 373 - 1 = 372 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_35809 : Nat.Prime 35809 := by
  apply primeFromFactors 35809 13 [(2, 5), (3, 1), (373, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_373]
  · rw [show 35809 - 1 = 35808 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 35809 - 1 = 35808 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_470881 : Nat.Prime 470881 := by
  apply primeFromFactors 470881 7 [(2, 5), (3, 3), (5, 1), (109, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_109]
  · rw [show 470881 - 1 = 470880 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 470881 - 1 = 470880 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_31078147 : Nat.Prime 31078147 := by
  apply primeFromFactors 31078147 2 [(2, 1), (3, 1), (11, 1), (470881, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_11, prime_470881]
  · rw [show 31078147 - 1 = 31078146 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 31078147 - 1 = 31078146 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2925414054537594563 : Nat.Prime 2925414054537594563 := by
  apply primeFromFactors 2925414054537594563 2 [(2, 1), (53, 1), (24799, 1), (35809, 1), (31078147, 1)]
  · decide +kernel
  · simp [prime_2, prime_53, prime_24799, prime_35809, prime_31078147]
  · rw [show 2925414054537594563 - 1 = 2925414054537594562 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 2925414054537594563 - 1 = 2925414054537594562 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_957162559180652779147348458365534081 : Nat.Prime 957162559180652779147348458365534081 := by
  apply primeFromFactors 957162559180652779147348458365534081 6 [(2, 7), (5, 1), (7, 2), (19, 1), (549121823099, 1), (2925414054537594563, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_7, prime_19, prime_549121823099, prime_2925414054537594563]
  · rw [show 957162559180652779147348458365534081 - 1 = 957162559180652779147348458365534080 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 957162559180652779147348458365534081 - 1 = 957162559180652779147348458365534080 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_9304595970494411110326649421962412033 : Nat.Prime 9304595970494411110326649421962412033 := by
  apply primeFromFactors 9304595970494411110326649421962412033 3 [(2, 120), (7, 1)]
  · decide +kernel
  · simp [prime_2, prime_7]
  · rw [show 9304595970494411110326649421962412033 - 1 = 9304595970494411110326649421962412032 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 9304595970494411110326649421962412033 - 1 = 9304595970494411110326649421962412032 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_661 : Nat.Prime 661 := by
  apply primeFromFactors 661 2 [(2, 2), (3, 1), (5, 1), (11, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_11]
  · rw [show 661 - 1 = 660 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 661 - 1 = 660 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_317 : Nat.Prime 317 := by
  apply primeFromFactors 317 2 [(2, 2), (79, 1)]
  · decide +kernel
  · simp [prime_2, prime_79]
  · rw [show 317 - 1 = 316 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 317 - 1 = 316 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_181456507 : Nat.Prime 181456507 := by
  apply primeFromFactors 181456507 3 [(2, 1), (3, 2), (7, 2), (11, 1), (59, 1), (317, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_11, prime_59, prime_317]
  · rw [show 181456507 - 1 = 181456506 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 181456507 - 1 = 181456506 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_148481934042154969241780501829489000449 : Nat.Prime 148481934042154969241780501829489000449 := by
  apply primeFromFactors 148481934042154969241780501829489000449 3 [(2, 90), (661, 1), (181456507, 1)]
  · decide +kernel
  · simp [prime_2, prime_661, prime_181456507]
  · rw [show 148481934042154969241780501829489000449 - 1 = 148481934042154969241780501829489000448 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 148481934042154969241780501829489000449 - 1 = 148481934042154969241780501829489000448 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4229 : Nat.Prime 4229 := by
  apply primeFromFactors 4229 2 [(2, 2), (7, 1), (151, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_151]
  · rw [show 4229 - 1 = 4228 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 4229 - 1 = 4228 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_16679177 : Nat.Prime 16679177 := by
  apply primeFromFactors 16679177 3 [(2, 3), (17, 1), (29, 1), (4229, 1)]
  · decide +kernel
  · simp [prime_2, prime_17, prime_29, prime_4229]
  · rw [show 16679177 - 1 = 16679176 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 16679177 - 1 = 16679176 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_333583541 : Nat.Prime 333583541 := by
  apply primeFromFactors 333583541 2 [(2, 2), (5, 1), (16679177, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_16679177]
  · rw [show 333583541 - 1 = 333583540 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 333583541 - 1 = 333583540 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_122758743089 : Nat.Prime 122758743089 := by
  apply primeFromFactors 122758743089 3 [(2, 4), (23, 1), (333583541, 1)]
  · decide +kernel
  · simp [prime_2, prime_23, prime_333583541]
  · rw [show 122758743089 - 1 = 122758743088 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 122758743089 - 1 = 122758743088 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_246947940268608417020015902258307792897 : Nat.Prime 246947940268608417020015902258307792897 := by
  apply primeFromFactors 246947940268608417020015902258307792897 3 [(2, 87), (13, 1), (122758743089, 1)]
  · decide +kernel
  · simp [prime_2, prime_13, prime_122758743089]
  · rw [show 246947940268608417020015902258307792897 - 1 = 246947940268608417020015902258307792896 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 246947940268608417020015902258307792897 - 1 = 246947940268608417020015902258307792896 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_850705917302346158658436518579420528641 : Nat.Prime 850705917302346158658436518579420528641 := by
  apply primeFromFactors 850705917302346158658436518579420528641 17 [(2, 127), (5, 1)]
  · decide +kernel
  · simp [prime_2, prime_5]
  · rw [show 850705917302346158658436518579420528641 - 1 = 850705917302346158658436518579420528640 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 850705917302346158658436518579420528641 - 1 = 850705917302346158658436518579420528640 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_937 : Nat.Prime 937 := by
  apply primeFromFactors 937 5 [(2, 3), (3, 2), (13, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_13]
  · rw [show 937 - 1 = 936 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 937 - 1 = 936 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_59467 : Nat.Prime 59467 := by
  apply primeFromFactors 59467 2 [(2, 1), (3, 1), (11, 1), (17, 1), (53, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_11, prime_17, prime_53]
  · rw [show 59467 - 1 = 59466 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 59467 - 1 = 59466 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_557205791 : Nat.Prime 557205791 := by
  apply primeFromFactors 557205791 7 [(2, 1), (5, 1), (937, 1), (59467, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_937, prime_59467]
  · rw [show 557205791 - 1 = 557205790 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 557205791 - 1 = 557205790 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_985016348367230226078056532654006730753 : Nat.Prime 985016348367230226078056532654006730753 := by
  apply primeFromFactors 985016348367230226078056532654006730753 5 [(2, 92), (3, 1), (7, 1), (17, 1), (557205791, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_17, prime_557205791]
  · rw [show 985016348367230226078056532654006730753 - 1 = 985016348367230226078056532654006730752 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 985016348367230226078056532654006730753 - 1 = 985016348367230226078056532654006730752 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_293 : Nat.Prime 293 := by
  apply primeFromFactors 293 2 [(2, 2), (73, 1)]
  · decide +kernel
  · simp [prime_2, prime_73]
  · rw [show 293 - 1 = 292 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 293 - 1 = 292 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_276593 : Nat.Prime 276593 := by
  apply primeFromFactors 276593 3 [(2, 4), (59, 1), (293, 1)]
  · decide +kernel
  · simp [prime_2, prime_59, prime_293]
  · rw [show 276593 - 1 = 276592 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 276593 - 1 = 276592 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_6195449970597928748332522715641578258433 : Nat.Prime 6195449970597928748332522715641578258433 := by
  apply primeFromFactors 6195449970597928748332522715641578258433 5 [(2, 88), (3, 3), (17, 1), (19, 1), (43, 1), (193, 1), (276593, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_17, prime_19, prime_43, prime_193, prime_276593]
  · rw [show 6195449970597928748332522715641578258433 - 1 = 6195449970597928748332522715641578258432 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 6195449970597928748332522715641578258433 - 1 = 6195449970597928748332522715641578258432 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_491 : Nat.Prime 491 := by
  apply primeFromFactors 491 2 [(2, 1), (5, 1), (7, 2)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_7]
  · rw [show 491 - 1 = 490 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 491 - 1 = 490 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_983 : Nat.Prime 983 := by
  apply primeFromFactors 983 5 [(2, 1), (491, 1)]
  · decide +kernel
  · simp [prime_2, prime_491]
  · rw [show 983 - 1 = 982 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 983 - 1 = 982 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3346902437331832346018436558958369334886401 : Nat.Prime 3346902437331832346018436558958369334886401 := by
  apply primeFromFactors 3346902437331832346018436558958369334886401 3 [(2, 111), (5, 2), (11, 1), (19, 1), (251, 1), (983, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_11, prime_19, prime_251, prime_983]
  · rw [show 3346902437331832346018436558958369334886401 - 1 = 3346902437331832346018436558958369334886400 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 3346902437331832346018436558958369334886401 - 1 = 3346902437331832346018436558958369334886400 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3032901347000164747248857685080177164813336577 : Nat.Prime 3032901347000164747248857685080177164813336577 := by
  apply primeFromFactors 3032901347000164747248857685080177164813336577 3 [(2, 147), (17, 1)]
  · decide +kernel
  · simp [prime_2, prime_17]
  · rw [show 3032901347000164747248857685080177164813336577 - 1 = 3032901347000164747248857685080177164813336576 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 3032901347000164747248857685080177164813336577 - 1 = 3032901347000164747248857685080177164813336576 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3637 : Nat.Prime 3637 := by
  apply primeFromFactors 3637 2 [(2, 2), (3, 2), (101, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_101]
  · rw [show 3637 - 1 = 3636 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 3637 - 1 = 3636 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_943951 : Nat.Prime 943951 := by
  apply primeFromFactors 943951 6 [(2, 1), (3, 1), (5, 2), (7, 1), (29, 1), (31, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_7, prime_29, prime_31]
  · rw [show 943951 - 1 = 943950 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 943951 - 1 = 943950 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_4563438810603420826872624280490561141381005313 : Nat.Prime 4563438810603420826872624280490561141381005313 := by
  apply primeFromFactors 4563438810603420826872624280490561141381005313 3 [(2, 120), (3637, 1), (943951, 1)]
  · decide +kernel
  · simp [prime_2, prime_3637, prime_943951]
  · rw [show 4563438810603420826872624280490561141381005313 - 1 = 4563438810603420826872624280490561141381005312 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 4563438810603420826872624280490561141381005313 - 1 = 4563438810603420826872624280490561141381005312 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_30223 : Nat.Prime 30223 := by
  apply primeFromFactors 30223 3 [(2, 1), (3, 2), (23, 1), (73, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_23, prime_73]
  · rw [show 30223 - 1 = 30222 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 30223 - 1 = 30222 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_9293 : Nat.Prime 9293 := by
  apply primeFromFactors 9293 2 [(2, 2), (23, 1), (101, 1)]
  · decide +kernel
  · simp [prime_2, prime_23, prime_101]
  · rw [show 9293 - 1 = 9292 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 9293 - 1 = 9292 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1051 : Nat.Prime 1051 := by
  apply primeFromFactors 1051 7 [(2, 1), (3, 1), (5, 2), (7, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_7]
  · rw [show 1051 - 1 = 1050 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 1051 - 1 = 1050 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_12613 : Nat.Prime 12613 := by
  apply primeFromFactors 12613 2 [(2, 2), (3, 1), (1051, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_1051]
  · rw [show 12613 - 1 = 12612 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 12613 - 1 = 12612 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3750803489 : Nat.Prime 3750803489 := by
  apply primeFromFactors 3750803489 3 [(2, 5), (9293, 1), (12613, 1)]
  · decide +kernel
  · simp [prime_2, prime_9293, prime_12613]
  · rw [show 3750803489 - 1 = 3750803488 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 3750803489 - 1 = 3750803488 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_308096120572890968848095925369777111595921440769 : Nat.Prime 308096120572890968848095925369777111595921440769 := by
  apply primeFromFactors 308096120572890968848095925369777111595921440769 3 [(2, 105), (67, 1), (30223, 1), (3750803489, 1)]
  · decide +kernel
  · simp [prime_2, prime_67, prime_30223, prime_3750803489]
  · rw [show 308096120572890968848095925369777111595921440769 - 1 = 308096120572890968848095925369777111595921440768 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 308096120572890968848095925369777111595921440769 - 1 = 308096120572890968848095925369777111595921440768 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2230074519853062314153571827264836150598041600001 : Nat.Prime 2230074519853062314153571827264836150598041600001 := by
  apply primeFromFactors 2230074519853062314153571827264836150598041600001 7 [(2, 149), (5, 5)]
  · decide +kernel
  · simp [prime_2, prime_5]
  · rw [show 2230074519853062314153571827264836150598041600001 - 1 = 2230074519853062314153571827264836150598041600000 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 2230074519853062314153571827264836150598041600001 - 1 = 2230074519853062314153571827264836150598041600000 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_229 : Nat.Prime 229 := by
  apply primeFromFactors 229 6 [(2, 2), (3, 1), (19, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_19]
  · rw [show 229 - 1 = 228 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 229 - 1 = 228 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_269 : Nat.Prime 269 := by
  apply primeFromFactors 269 2 [(2, 2), (67, 1)]
  · decide +kernel
  · simp [prime_2, prime_67]
  · rw [show 269 - 1 = 268 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 269 - 1 = 268 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3229 : Nat.Prime 3229 := by
  apply primeFromFactors 3229 6 [(2, 2), (3, 1), (269, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_269]
  · rw [show 3229 - 1 = 3228 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 3229 - 1 = 3228 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_12917 : Nat.Prime 12917 := by
  apply primeFromFactors 12917 2 [(2, 2), (3229, 1)]
  · decide +kernel
  · simp [prime_2, prime_3229]
  · rw [show 12917 - 1 = 12916 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 12917 - 1 = 12916 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_9920257 : Nat.Prime 9920257 := by
  apply primeFromFactors 9920257 11 [(2, 8), (3, 1), (12917, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_12917]
  · rw [show 9920257 - 1 = 9920256 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 9920257 - 1 = 9920256 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_13421 : Nat.Prime 13421 := by
  apply primeFromFactors 13421 10 [(2, 2), (5, 1), (11, 1), (61, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_11, prime_61]
  · rw [show 13421 - 1 = 13420 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 13421 - 1 = 13420 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_80527 : Nat.Prime 80527 := by
  apply primeFromFactors 80527 3 [(2, 1), (3, 1), (13421, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_13421]
  · rw [show 80527 - 1 = 80526 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 80527 - 1 = 80526 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_49765687 : Nat.Prime 49765687 := by
  apply primeFromFactors 49765687 3 [(2, 1), (3, 1), (103, 1), (80527, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_103, prime_80527]
  · rw [show 49765687 - 1 = 49765686 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 49765687 - 1 = 49765686 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_27271 : Nat.Prime 27271 := by
  apply primeFromFactors 27271 6 [(2, 1), (3, 3), (5, 1), (101, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_101]
  · rw [show 27271 - 1 = 27270 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 27271 - 1 = 27270 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_415153 : Nat.Prime 415153 := by
  apply primeFromFactors 415153 5 [(2, 4), (3, 3), (31, 2)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_31]
  · rw [show 415153 - 1 = 415152 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 415153 - 1 = 415152 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_860444447189 : Nat.Prime 860444447189 := by
  apply primeFromFactors 860444447189 2 [(2, 2), (19, 1), (27271, 1), (415153, 1)]
  · decide +kernel
  · simp [prime_2, prime_19, prime_27271, prime_415153]
  · rw [show 860444447189 - 1 = 860444447188 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 860444447189 - 1 = 860444447188 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_163 : Nat.Prime 163 := by
  apply primeFromFactors 163 2 [(2, 1), (3, 4)]
  · decide +kernel
  · simp [prime_2, prime_3]
  · rw [show 163 - 1 = 162 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 163 - 1 = 162 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_577 : Nat.Prime 577 := by
  apply primeFromFactors 577 5 [(2, 6), (3, 2)]
  · decide +kernel
  · simp [prime_2, prime_3]
  · rw [show 577 - 1 = 576 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 577 - 1 = 576 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_75821 : Nat.Prime 75821 := by
  apply primeFromFactors 75821 2 [(2, 2), (5, 1), (17, 1), (223, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_17, prime_223]
  · rw [show 75821 - 1 = 75820 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 75821 - 1 = 75820 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_151643 : Nat.Prime 151643 := by
  apply primeFromFactors 151643 2 [(2, 1), (75821, 1)]
  · decide +kernel
  · simp [prime_2, prime_75821]
  · rw [show 151643 - 1 = 151642 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 151643 - 1 = 151642 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_151977745250209 : Nat.Prime 151977745250209 := by
  apply primeFromFactors 151977745250209 17 [(2, 5), (3, 2), (37, 1), (163, 1), (577, 1), (151643, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_37, prime_163, prime_577, prime_151643]
  · rw [show 151977745250209 - 1 = 151977745250208 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 151977745250209 - 1 = 151977745250208 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_7751061099802522589358967058392886922693580423169 : Nat.Prime 7751061099802522589358967058392886922693580423169 := by
  apply primeFromFactors 7751061099802522589358967058392886922693580423169 3 [(2, 19), (229, 1), (9920257, 1), (49765687, 1), (860444447189, 1), (151977745250209, 1)]
  · decide +kernel
  · simp [prime_2, prime_229, prime_9920257, prime_49765687, prime_860444447189, prime_151977745250209]
  · rw [show 7751061099802522589358967058392886922693580423169 - 1 = 7751061099802522589358967058392886922693580423168 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 7751061099802522589358967058392886922693580423169 - 1 = 7751061099802522589358967058392886922693580423168 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_124204803210043452689216278205372864748572142206977 : Nat.Prime 124204803210043452689216278205372864748572142206977 := by
  apply primeFromFactors 124204803210043452689216278205372864748572142206977 15 [(2, 154), (3, 1), (7, 2), (37, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_37]
  · rw [show 124204803210043452689216278205372864748572142206977 - 1 = 124204803210043452689216278205372864748572142206976 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 124204803210043452689216278205372864748572142206977 - 1 = 124204803210043452689216278205372864748572142206976 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_29863 : Nat.Prime 29863 := by
  apply primeFromFactors 29863 10 [(2, 1), (3, 3), (7, 1), (79, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_79]
  · rw [show 29863 - 1 = 29862 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 29863 - 1 = 29862 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_363618066009591119386121910507749518730588867002369 : Nat.Prime 363618066009591119386121910507749518730588867002369 := by
  apply primeFromFactors 363618066009591119386121910507749518730588867002369 31 [(2, 145), (3, 1), (7, 1), (13, 1), (29863, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_13, prime_29863]
  · rw [show 363618066009591119386121910507749518730588867002369 - 1 = 363618066009591119386121910507749518730588867002368 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 363618066009591119386121910507749518730588867002369 - 1 = 363618066009591119386121910507749518730588867002368 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_11833 : Nat.Prime 11833 := by
  apply primeFromFactors 11833 5 [(2, 3), (3, 1), (17, 1), (29, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_17, prime_29]
  · rw [show 11833 - 1 = 11832 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 11833 - 1 = 11832 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_72133969 : Nat.Prime 72133969 := by
  apply primeFromFactors 72133969 17 [(2, 4), (3, 1), (127, 1), (11833, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_127, prime_11833]
  · rw [show 72133969 - 1 = 72133968 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 72133969 - 1 = 72133968 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3836232386548105510567872577199319351015739156856833 : Nat.Prime 3836232386548105510567872577199319351015739156856833 := by
  apply primeFromFactors 3836232386548105510567872577199319351015739156856833 5 [(2, 135), (3, 1), (11, 1), (37, 1), (72133969, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_11, prime_37, prime_72133969]
  · rw [show 3836232386548105510567872577199319351015739156856833 - 1 = 3836232386548105510567872577199319351015739156856832 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 3836232386548105510567872577199319351015739156856833 - 1 = 3836232386548105510567872577199319351015739156856832 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_593 : Nat.Prime 593 := by
  apply primeFromFactors 593 3 [(2, 4), (37, 1)]
  · decide +kernel
  · simp [prime_2, prime_37]
  · rw [show 593 - 1 = 592 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 593 - 1 = 592 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3559 : Nat.Prime 3559 := by
  apply primeFromFactors 3559 3 [(2, 1), (3, 1), (593, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_593]
  · rw [show 3559 - 1 = 3558 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 3559 - 1 = 3558 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_64063 : Nat.Prime 64063 := by
  apply primeFromFactors 64063 3 [(2, 1), (3, 2), (3559, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_3559]
  · rw [show 64063 - 1 = 64062 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 64063 - 1 = 64062 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_13235038053749721162769301995307025251972223086886913 : Nat.Prime 13235038053749721162769301995307025251972223086886913 := by
  apply primeFromFactors 13235038053749721162769301995307025251972223086886913 7 [(2, 148), (3, 1), (193, 1), (64063, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_193, prime_64063]
  · rw [show 13235038053749721162769301995307025251972223086886913 - 1 = 13235038053749721162769301995307025251972223086886912 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 13235038053749721162769301995307025251972223086886913 - 1 = 13235038053749721162769301995307025251972223086886912 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_941 : Nat.Prime 941 := by
  apply primeFromFactors 941 2 [(2, 2), (5, 1), (47, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_47]
  · rw [show 941 - 1 = 940 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 941 - 1 = 940 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_553309 : Nat.Prime 553309 := by
  apply primeFromFactors 553309 6 [(2, 2), (3, 1), (7, 2), (941, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_941]
  · rw [show 553309 - 1 = 553308 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 553309 - 1 = 553308 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_9959563 : Nat.Prime 9959563 := by
  apply primeFromFactors 9959563 2 [(2, 1), (3, 2), (553309, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_553309]
  · rw [show 9959563 - 1 = 9959562 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 9959563 - 1 = 9959562 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1439 : Nat.Prime 1439 := by
  apply primeFromFactors 1439 7 [(2, 1), (719, 1)]
  · decide +kernel
  · simp [prime_2, prime_719]
  · rw [show 1439 - 1 = 1438 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 1439 - 1 = 1438 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3463 : Nat.Prime 3463 := by
  apply primeFromFactors 3463 3 [(2, 1), (3, 1), (577, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_577]
  · rw [show 3463 - 1 = 3462 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 3463 - 1 = 3462 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2833 : Nat.Prime 2833 := by
  apply primeFromFactors 2833 5 [(2, 4), (3, 1), (59, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_59]
  · rw [show 2833 - 1 = 2832 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2833 - 1 = 2832 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1103 : Nat.Prime 1103 := by
  apply primeFromFactors 1103 5 [(2, 1), (19, 1), (29, 1)]
  · decide +kernel
  · simp [prime_2, prime_19, prime_29]
  · rw [show 1103 - 1 = 1102 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1103 - 1 = 1102 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_518411 : Nat.Prime 518411 := by
  apply primeFromFactors 518411 2 [(2, 1), (5, 1), (47, 1), (1103, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_47, prime_1103]
  · rw [show 518411 - 1 = 518410 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 518411 - 1 = 518410 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2937316727 : Nat.Prime 2937316727 := by
  apply primeFromFactors 2937316727 5 [(2, 1), (2833, 1), (518411, 1)]
  · decide +kernel
  · simp [prime_2, prime_2833, prime_518411]
  · rw [show 2937316727 - 1 = 2937316726 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2937316727 - 1 = 2937316726 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  apply primeFromFactors 761145015334071629 2 [(2, 2), (13, 1), (1439, 1), (3463, 1), (2937316727, 1)]
  · decide +kernel
  · simp [prime_2, prime_13, prime_1439, prime_3463, prime_2937316727]
  · rw [show 761145015334071629 - 1 = 761145015334071628 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 761145015334071629 - 1 = 761145015334071628 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_188107 : Nat.Prime 188107 := by
  apply primeFromFactors 188107 3 [(2, 1), (3, 1), (107, 1), (293, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_107, prime_293]
  · rw [show 188107 - 1 = 188106 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 188107 - 1 = 188106 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1567 : Nat.Prime 1567 := by
  apply primeFromFactors 1567 3 [(2, 1), (3, 3), (29, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_29]
  · rw [show 1567 - 1 = 1566 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1567 - 1 = 1566 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_6269 : Nat.Prime 6269 := by
  apply primeFromFactors 6269 2 [(2, 2), (1567, 1)]
  · decide +kernel
  · simp [prime_2, prime_1567]
  · rw [show 6269 - 1 = 6268 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 6269 - 1 = 6268 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_50153 : Nat.Prime 50153 := by
  apply primeFromFactors 50153 3 [(2, 3), (6269, 1)]
  · decide +kernel
  · simp [prime_2, prime_6269]
  · rw [show 50153 - 1 = 50152 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 50153 - 1 = 50152 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_5227 : Nat.Prime 5227 := by
  apply primeFromFactors 5227 2 [(2, 1), (3, 1), (13, 1), (67, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_13, prime_67]
  · rw [show 5227 - 1 = 5226 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 5227 - 1 = 5226 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_5613799 : Nat.Prime 5613799 := by
  apply primeFromFactors 5613799 15 [(2, 1), (3, 1), (179, 1), (5227, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_179, prime_5227]
  · rw [show 5613799 - 1 = 5613798 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 5613799 - 1 = 5613798 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_643620696810643 : Nat.Prime 643620696810643 := by
  apply primeFromFactors 643620696810643 2 [(2, 1), (3, 2), (127, 1), (50153, 1), (5613799, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_127, prime_50153, prime_5613799]
  · rw [show 643620696810643 - 1 = 643620696810642 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 643620696810643 - 1 = 643620696810642 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  apply primeFromFactors 8717008205877092841673 10 [(2, 3), (3, 2), (188107, 1), (643620696810643, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_188107, prime_643620696810643]
  · rw [show 8717008205877092841673 - 1 = 8717008205877092841672 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 8717008205877092841673 - 1 = 8717008205877092841672 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  apply primeFromFactors 116928085873074369829035993834596371340386703423373313 5 [(2, 16), (3, 3), (9959563, 1), (761145015334071629, 1), (8717008205877092841673, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_9959563, prime_761145015334071629, prime_8717008205877092841673]
  · rw [show 116928085873074369829035993834596371340386703423373313 - 1 = 116928085873074369829035993834596371340386703423373312 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 116928085873074369829035993834596371340386703423373313 - 1 = 116928085873074369829035993834596371340386703423373312 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_587 : Nat.Prime 587 := by
  apply primeFromFactors 587 2 [(2, 1), (293, 1)]
  · decide +kernel
  · simp [prime_2, prime_293]
  · rw [show 587 - 1 = 586 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 587 - 1 = 586 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_24870017 : Nat.Prime 24870017 := by
  apply primeFromFactors 24870017 3 [(2, 7), (331, 1), (587, 1)]
  · decide +kernel
  · simp [prime_2, prime_331, prime_587]
  · rw [show 24870017 - 1 = 24870016 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 24870017 - 1 = 24870016 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2472278649937 : Nat.Prime 2472278649937 := by
  apply primeFromFactors 2472278649937 5 [(2, 4), (3, 1), (19, 1), (109, 1), (24870017, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_19, prime_109, prime_24870017]
  · rw [show 2472278649937 - 1 = 2472278649936 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 2472278649937 - 1 = 2472278649936 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_46842071212744845599962218807393559947324348854918184961 : Nat.Prime 46842071212744845599962218807393559947324348854918184961 := by
  apply primeFromFactors 46842071212744845599962218807393559947324348854918184961 7 [(2, 135), (3, 1), (5, 1), (29, 1), (2472278649937, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_29, prime_2472278649937]
  · rw [show 46842071212744845599962218807393559947324348854918184961 - 1 = 46842071212744845599962218807393559947324348854918184960 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 46842071212744845599962218807393559947324348854918184961 - 1 = 46842071212744845599962218807393559947324348854918184960 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_241 : Nat.Prime 241 := by
  apply primeFromFactors 241 7 [(2, 4), (3, 1), (5, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5]
  · rw [show 241 - 1 = 240 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 241 - 1 = 240 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_653 : Nat.Prime 653 := by
  apply primeFromFactors 653 2 [(2, 2), (163, 1)]
  · decide +kernel
  · simp [prime_2, prime_163]
  · rw [show 653 - 1 = 652 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 653 - 1 = 652 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_634717 : Nat.Prime 634717 := by
  apply primeFromFactors 634717 2 [(2, 2), (3, 5), (653, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_653]
  · rw [show 634717 - 1 = 634716 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 634717 - 1 = 634716 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_611867189 : Nat.Prime 611867189 := by
  apply primeFromFactors 611867189 2 [(2, 2), (241, 1), (634717, 1)]
  · decide +kernel
  · simp [prime_2, prime_241, prime_634717]
  · rw [show 611867189 - 1 = 611867188 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 611867189 - 1 = 611867188 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_343390041044181900054983258125842173093877961821829176754177 : Nat.Prime 343390041044181900054983258125842173093877961821829176754177 := by
  apply primeFromFactors 343390041044181900054983258125842173093877961821829176754177 13 [(2, 167), (3, 1), (611867189, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_611867189]
  · rw [show 343390041044181900054983258125842173093877961821829176754177 - 1 = 343390041044181900054983258125842173093877961821829176754176 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 343390041044181900054983258125842173093877961821829176754177 - 1 = 343390041044181900054983258125842173093877961821829176754176 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_97 : Nat.Prime 97 := by
  decide

theorem prime_1979 : Nat.Prime 1979 := by
  apply primeFromFactors 1979 2 [(2, 1), (23, 1), (43, 1)]
  · decide +kernel
  · simp [prime_2, prime_23, prime_43]
  · rw [show 1979 - 1 = 1978 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1979 - 1 = 1978 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_5953 : Nat.Prime 5953 := by
  apply primeFromFactors 5953 7 [(2, 6), (3, 1), (31, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_31]
  · rw [show 5953 - 1 = 5952 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 5953 - 1 = 5952 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_20569603303 : Nat.Prime 20569603303 := by
  apply primeFromFactors 20569603303 5 [(2, 1), (3, 2), (97, 1), (1979, 1), (5953, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_97, prime_1979, prime_5953]
  · rw [show 20569603303 - 1 = 20569603302 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 20569603303 - 1 = 20569603302 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_492544145925433733451855533863925475950550777193174123310743553 : Nat.Prime 492544145925433733451855533863925475950550777193174123310743553 := by
  apply primeFromFactors 492544145925433733451855533863925475950550777193174123310743553 3 [(2, 174), (20569603303, 1)]
  · decide +kernel
  · simp [prime_2, prime_20569603303]
  · rw [show 492544145925433733451855533863925475950550777193174123310743553 - 1 = 492544145925433733451855533863925475950550777193174123310743552 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 492544145925433733451855533863925475950550777193174123310743553 - 1 = 492544145925433733451855533863925475950550777193174123310743552 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_170641 : Nat.Prime 170641 := by
  apply primeFromFactors 170641 17 [(2, 4), (3, 3), (5, 1), (79, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_79]
  · rw [show 170641 - 1 = 170640 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 170641 - 1 = 170640 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_21211 : Nat.Prime 21211 := by
  apply primeFromFactors 21211 2 [(2, 1), (3, 1), (5, 1), (7, 1), (101, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_7, prime_101]
  · rw [show 21211 - 1 = 21210 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 21211 - 1 = 21210 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_14126527 : Nat.Prime 14126527 := by
  apply primeFromFactors 14126527 3 [(2, 1), (3, 2), (37, 1), (21211, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_37, prime_21211]
  · rw [show 14126527 - 1 = 14126526 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 14126527 - 1 = 14126526 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_254277487 : Nat.Prime 254277487 := by
  apply primeFromFactors 254277487 5 [(2, 1), (3, 2), (14126527, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_14126527]
  · rw [show 254277487 - 1 = 254277486 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 254277487 - 1 = 254277486 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1014636747094880794614972066871046493126084253283324393917775873 : Nat.Prime 1014636747094880794614972066871046493126084253283324393917775873 := by
  apply primeFromFactors 1014636747094880794614972066871046493126084253283324393917775873 3 [(2, 164), (170641, 1), (254277487, 1)]
  · decide +kernel
  · simp [prime_2, prime_170641, prime_254277487]
  · rw [show 1014636747094880794614972066871046493126084253283324393917775873 - 1 = 1014636747094880794614972066871046493126084253283324393917775872 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1014636747094880794614972066871046493126084253283324393917775873 - 1 = 1014636747094880794614972066871046493126084253283324393917775872 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2468256835981809063232453773836025757474103798450369795022913537 : Nat.Prime 2468256835981809063232453773836025757474103798450369795022913537 := by
  apply primeFromFactors 2468256835981809063232453773836025757474103798450369795022913537 7 [(2, 209), (3, 1)]
  · decide +kernel
  · simp [prime_2, prime_3]
  · rw [show 2468256835981809063232453773836025757474103798450369795022913537 - 1 = 2468256835981809063232453773836025757474103798450369795022913536 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 2468256835981809063232453773836025757474103798450369795022913537 - 1 = 2468256835981809063232453773836025757474103798450369795022913536 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_709 : Nat.Prime 709 := by
  apply primeFromFactors 709 2 [(2, 2), (3, 1), (59, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_59]
  · rw [show 709 - 1 = 708 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 709 - 1 = 708 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_919 : Nat.Prime 919 := by
  apply primeFromFactors 919 7 [(2, 1), (3, 3), (17, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_17]
  · rw [show 919 - 1 = 918 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 919 - 1 = 918 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_32579 : Nat.Prime 32579 := by
  apply primeFromFactors 32579 6 [(2, 1), (7, 1), (13, 1), (179, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_13, prime_179]
  · rw [show 32579 - 1 = 32578 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 32579 - 1 = 32578 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1368319 : Nat.Prime 1368319 := by
  apply primeFromFactors 1368319 7 [(2, 1), (3, 1), (7, 1), (32579, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_32579]
  · rw [show 1368319 - 1 = 1368318 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 1368319 - 1 = 1368318 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_8005705634611551271269985633916919970948098093294822472135213057 : Nat.Prime 8005705634611551271269985633916919970948098093294822472135213057 := by
  apply primeFromFactors 8005705634611551271269985633916919970948098093294822472135213057 5 [(2, 171), (3, 1), (709, 1), (919, 1), (1368319, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_709, prime_919, prime_1368319]
  · rw [show 8005705634611551271269985633916919970948098093294822472135213057 - 1 = 8005705634611551271269985633916919970948098093294822472135213056 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 8005705634611551271269985633916919970948098093294822472135213057 - 1 = 8005705634611551271269985633916919970948098093294822472135213056 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1800199 : Nat.Prime 1800199 := by
  apply primeFromFactors 1800199 3 [(2, 1), (3, 3), (17, 1), (37, 1), (53, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_17, prime_37, prime_53]
  · rw [show 1800199 - 1 = 1800198 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 1800199 - 1 = 1800198 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_22953190542224652377639611826608942557783370967811443134226759681 : Nat.Prime 22953190542224652377639611826608942557783370967811443134226759681 := by
  apply primeFromFactors 22953190542224652377639611826608942557783370967811443134226759681 3 [(2, 187), (5, 1), (13, 1), (1800199, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_13, prime_1800199]
  · rw [show 22953190542224652377639611826608942557783370967811443134226759681 - 1 = 22953190542224652377639611826608942557783370967811443134226759680 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 22953190542224652377639611826608942557783370967811443134226759681 - 1 = 22953190542224652377639611826608942557783370967811443134226759680 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_124569837190956926160012901398286924947521176078042100592562667521 : Nat.Prime 124569837190956926160012901398286924947521176078042100592562667521 := by
  apply primeFromFactors 124569837190956926160012901398286924947521176078042100592562667521 31 [(2, 204), (3, 1), (5, 1), (17, 1), (19, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_17, prime_19]
  · rw [show 124569837190956926160012901398286924947521176078042100592562667521 - 1 = 124569837190956926160012901398286924947521176078042100592562667520 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 124569837190956926160012901398286924947521176078042100592562667521 - 1 = 124569837190956926160012901398286924947521176078042100592562667520 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_277 : Nat.Prime 277 := by
  apply primeFromFactors 277 5 [(2, 2), (3, 1), (23, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_23]
  · rw [show 277 - 1 = 276 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 277 - 1 = 276 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1109 : Nat.Prime 1109 := by
  apply primeFromFactors 1109 2 [(2, 2), (277, 1)]
  · decide +kernel
  · simp [prime_2, prime_277]
  · rw [show 1109 - 1 = 1108 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 1109 - 1 = 1108 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_15527 : Nat.Prime 15527 := by
  apply primeFromFactors 15527 5 [(2, 1), (7, 1), (1109, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_1109]
  · rw [show 15527 - 1 = 15526 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 15527 - 1 = 15526 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_47905779865361936656012887182939964920375512098173614759150973091841 : Nat.Prime 47905779865361936656012887182939964920375512098173614759150973091841 := by
  apply primeFromFactors 47905779865361936656012887182939964920375512098173614759150973091841 17 [(2, 207), (3, 1), (5, 1), (15527, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_15527]
  · rw [show 47905779865361936656012887182939964920375512098173614759150973091841 - 1 = 47905779865361936656012887182939964920375512098173614759150973091840 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 47905779865361936656012887182939964920375512098173614759150973091841 - 1 = 47905779865361936656012887182939964920375512098173614759150973091840 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_15391 : Nat.Prime 15391 := by
  apply primeFromFactors 15391 12 [(2, 1), (3, 4), (5, 1), (19, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_19]
  · rw [show 15391 - 1 = 15390 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 15391 - 1 = 15390 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1200499 : Nat.Prime 1200499 := by
  apply primeFromFactors 1200499 2 [(2, 1), (3, 1), (13, 1), (15391, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_13, prime_15391]
  · rw [show 1200499 - 1 = 1200498 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 1200499 - 1 = 1200498 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_811 : Nat.Prime 811 := by
  apply primeFromFactors 811 3 [(2, 1), (3, 4), (5, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5]
  · rw [show 811 - 1 = 810 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 811 - 1 = 810 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2677 : Nat.Prime 2677 := by
  apply primeFromFactors 2677 2 [(2, 2), (3, 1), (223, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_223]
  · rw [show 2677 - 1 = 2676 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2677 - 1 = 2676 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_11801 : Nat.Prime 11801 := by
  apply primeFromFactors 11801 3 [(2, 3), (5, 2), (59, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_59]
  · rw [show 11801 - 1 = 11800 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 11801 - 1 = 11800 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_311 : Nat.Prime 311 := by
  apply primeFromFactors 311 17 [(2, 1), (5, 1), (31, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_31]
  · rw [show 311 - 1 = 310 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 311 - 1 = 310 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_3733 : Nat.Prime 3733 := by
  apply primeFromFactors 3733 2 [(2, 2), (3, 1), (311, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_311]
  · rw [show 3733 - 1 = 3732 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 3733 - 1 = 3732 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_671941 : Nat.Prime 671941 := by
  apply primeFromFactors 671941 6 [(2, 2), (3, 2), (5, 1), (3733, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_3733]
  · rw [show 671941 - 1 = 671940 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 671941 - 1 = 671940 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_347 : Nat.Prime 347 := by
  apply primeFromFactors 347 2 [(2, 1), (173, 1)]
  · decide +kernel
  · simp [prime_2, prime_173]
  · rw [show 347 - 1 = 346 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 347 - 1 = 346 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_466369 : Nat.Prime 466369 := by
  apply primeFromFactors 466369 19 [(2, 6), (3, 1), (7, 1), (347, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_347]
  · rw [show 466369 - 1 = 466368 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 466369 - 1 = 466368 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_122188679 : Nat.Prime 122188679 := by
  apply primeFromFactors 122188679 7 [(2, 1), (131, 1), (466369, 1)]
  · decide +kernel
  · simp [prime_2, prime_131, prime_466369]
  · rw [show 122188679 - 1 = 122188678 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 122188679 - 1 = 122188678 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_9041962247 : Nat.Prime 9041962247 := by
  apply primeFromFactors 9041962247 5 [(2, 1), (37, 1), (122188679, 1)]
  · decide +kernel
  · simp [prime_2, prime_37, prime_122188679]
  · rw [show 9041962247 - 1 = 9041962246 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 9041962247 - 1 = 9041962246 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_54251773483 : Nat.Prime 54251773483 := by
  apply primeFromFactors 54251773483 2 [(2, 1), (3, 1), (9041962247, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_9041962247]
  · rw [show 54251773483 - 1 = 54251773482 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 54251773483 - 1 = 54251773482 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2821092221117 : Nat.Prime 2821092221117 := by
  apply primeFromFactors 2821092221117 2 [(2, 2), (13, 1), (54251773483, 1)]
  · decide +kernel
  · simp [prime_2, prime_13, prime_54251773483]
  · rw [show 2821092221117 - 1 = 2821092221116 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2821092221117 - 1 = 2821092221116 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_557 : Nat.Prime 557 := by
  apply primeFromFactors 557 2 [(2, 2), (139, 1)]
  · decide +kernel
  · simp [prime_2, prime_139]
  · rw [show 557 - 1 = 556 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 557 - 1 = 556 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_197 : Nat.Prime 197 := by
  apply primeFromFactors 197 2 [(2, 2), (7, 2)]
  · decide +kernel
  · simp [prime_2, prime_7]
  · rw [show 197 - 1 = 196 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 197 - 1 = 196 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_7477 : Nat.Prime 7477 := by
  apply primeFromFactors 7477 2 [(2, 2), (3, 1), (7, 1), (89, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_7, prime_89]
  · rw [show 7477 - 1 = 7476 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 7477 - 1 = 7476 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_5846083 : Nat.Prime 5846083 := by
  apply primeFromFactors 5846083 3 [(2, 1), (3, 1), (11, 1), (101, 1), (877, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_11, prime_101, prime_877]
  · rw [show 5846083 - 1 = 5846082 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 5846083 - 1 = 5846082 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1463886835172591 : Nat.Prime 1463886835172591 := by
  apply primeFromFactors 1463886835172591 7 [(2, 1), (5, 1), (17, 1), (197, 1), (7477, 1), (5846083, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_17, prime_197, prime_7477, prime_5846083]
  · rw [show 1463886835172591 - 1 = 1463886835172590 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 1463886835172591 - 1 = 1463886835172590 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_10914743170820508841183 : Nat.Prime 10914743170820508841183 := by
  apply primeFromFactors 10914743170820508841183 5 [(2, 1), (3, 1), (23, 1), (97, 1), (557, 1), (1463886835172591, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_23, prime_97, prime_557, prime_1463886835172591]
  · rw [show 10914743170820508841183 - 1 = 10914743170820508841182 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 10914743170820508841183 - 1 = 10914743170820508841182 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_567566644882666459741517 : Nat.Prime 567566644882666459741517 := by
  apply primeFromFactors 567566644882666459741517 2 [(2, 2), (13, 1), (10914743170820508841183, 1)]
  · decide +kernel
  · simp [prime_2, prime_13, prime_10914743170820508841183]
  · rw [show 567566644882666459741517 - 1 = 567566644882666459741516 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 567566644882666459741517 - 1 = 567566644882666459741516 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_29706591209015674430199398730679183967532062167241610762713 : Nat.Prime 29706591209015674430199398730679183967532062167241610762713 := by
  apply primeFromFactors 29706591209015674430199398730679183967532062167241610762713 3 [(2, 3), (107, 1), (811, 1), (1259, 1), (2677, 1), (11801, 1), (671941, 1), (2821092221117, 1), (567566644882666459741517, 1)]
  · decide +kernel
  · simp [prime_2, prime_107, prime_811, prime_1259, prime_2677, prime_11801, prime_671941, prime_2821092221117, prime_567566644882666459741517]
  · rw [show 29706591209015674430199398730679183967532062167241610762713 - 1 = 29706591209015674430199398730679183967532062167241610762712 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 29706591209015674430199398730679183967532062167241610762713 - 1 = 29706591209015674430199398730679183967532062167241610762712 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_375742555307671091339649531883371250243560045378559167943019977739833 : Nat.Prime 375742555307671091339649531883371250243560045378559167943019977739833 := by
  apply primeFromFactors 375742555307671091339649531883371250243560045378559167943019977739833 5 [(2, 3), (3, 1), (439, 1), (1200499, 1), (29706591209015674430199398730679183967532062167241610762713, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_439, prime_1200499, prime_29706591209015674430199398730679183967532062167241610762713]
  · rw [show 375742555307671091339649531883371250243560045378559167943019977739833 - 1 = 375742555307671091339649531883371250243560045378559167943019977739832 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 375742555307671091339649531883371250243560045378559167943019977739833 - 1 = 375742555307671091339649531883371250243560045378559167943019977739832 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_6763365995538079644113691573900682504384080816814065022974359599316993 : Nat.Prime 6763365995538079644113691573900682504384080816814065022974359599316993 := by
  apply primeFromFactors 6763365995538079644113691573900682504384080816814065022974359599316993 3 [(2, 217), (163, 1), (197, 1)]
  · decide +kernel
  · simp [prime_2, prime_163, prime_197]
  · rw [show 6763365995538079644113691573900682504384080816814065022974359599316993 - 1 = 6763365995538079644113691573900682504384080816814065022974359599316992 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 6763365995538079644113691573900682504384080816814065022974359599316993 - 1 = 6763365995538079644113691573900682504384080816814065022974359599316992 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_12940774400232307101440167241769422723345829322819474790929732919623681 : Nat.Prime 12940774400232307101440167241769422723345829322819474790929732919623681 := by
  apply primeFromFactors 12940774400232307101440167241769422723345829322819474790929732919623681 7 [(2, 229), (3, 1), (5, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5]
  · rw [show 12940774400232307101440167241769422723345829322819474790929732919623681 - 1 = 12940774400232307101440167241769422723345829322819474790929732919623680 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 12940774400232307101440167241769422723345829322819474790929732919623681 - 1 = 12940774400232307101440167241769422723345829322819474790929732919623680 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_100075322028463174917803960003016869060541080096470605049856601245089793 : Nat.Prime 100075322028463174917803960003016869060541080096470605049856601245089793 := by
  apply primeFromFactors 100075322028463174917803960003016869060541080096470605049856601245089793 3 [(2, 231), (29, 1)]
  · decide +kernel
  · simp [prime_2, prime_29]
  · rw [show 100075322028463174917803960003016869060541080096470605049856601245089793 - 1 = 100075322028463174917803960003016869060541080096470605049856601245089792 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 100075322028463174917803960003016869060541080096470605049856601245089793 - 1 = 100075322028463174917803960003016869060541080096470605049856601245089792 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_601 : Nat.Prime 601 := by
  apply primeFromFactors 601 7 [(2, 3), (3, 1), (5, 2)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5]
  · rw [show 601 - 1 = 600 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 601 - 1 = 600 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_17911 : Nat.Prime 17911 := by
  apply primeFromFactors 17911 3 [(2, 1), (3, 2), (5, 1), (199, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_199]
  · rw [show 17911 - 1 = 17910 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 17911 - 1 = 17910 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_1289593 : Nat.Prime 1289593 := by
  apply primeFromFactors 1289593 5 [(2, 3), (3, 2), (17911, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_17911]
  · rw [show 1289593 - 1 = 1289592 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 1289593 - 1 = 1289592 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_98009069 : Nat.Prime 98009069 := by
  apply primeFromFactors 98009069 2 [(2, 2), (19, 1), (1289593, 1)]
  · decide +kernel
  · simp [prime_2, prime_19, prime_1289593]
  · rw [show 98009069 - 1 = 98009068 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 98009069 - 1 = 98009068 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_9761213910603494986281795830720869047027739722070601061612088452553113601 : Nat.Prime 9761213910603494986281795830720869047027739722070601061612088452553113601 := by
  apply primeFromFactors 9761213910603494986281795830720869047027739722070601061612088452553113601 41 [(2, 197), (3, 1), (5, 2), (11, 1), (601, 1), (98009069, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_11, prime_601, prime_98009069]
  · rw [show 9761213910603494986281795830720869047027739722070601061612088452553113601 - 1 = 9761213910603494986281795830720869047027739722070601061612088452553113600 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 9761213910603494986281795830720869047027739722070601061612088452553113601 - 1 = 9761213910603494986281795830720869047027739722070601061612088452553113600 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2916513247664901672231194184906326679054237738765821706743837897199311952805889 : Nat.Prime 2916513247664901672231194184906326679054237738765821706743837897199311952805889 := by
  apply primeFromFactors 2916513247664901672231194184906326679054237738765821706743837897199311952805889 3 [(2, 252), (13, 1), (31, 1)]
  · decide +kernel
  · simp [prime_2, prime_13, prime_31]
  · rw [show 2916513247664901672231194184906326679054237738765821706743837897199311952805889 - 1 = 2916513247664901672231194184906326679054237738765821706743837897199311952805888 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 2916513247664901672231194184906326679054237738765821706743837897199311952805889 - 1 = 2916513247664901672231194184906326679054237738765821706743837897199311952805888 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_239 : Nat.Prime 239 := by
  apply primeFromFactors 239 7 [(2, 1), (7, 1), (17, 1)]
  · decide +kernel
  · simp [prime_2, prime_7, prime_17]
  · rw [show 239 - 1 = 238 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 239 - 1 = 238 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_349 : Nat.Prime 349 := by
  apply primeFromFactors 349 2 [(2, 2), (3, 1), (29, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_29]
  · rw [show 349 - 1 = 348 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 349 - 1 = 348 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_166823 : Nat.Prime 166823 := by
  apply primeFromFactors 166823 5 [(2, 1), (239, 1), (349, 1)]
  · decide +kernel
  · simp [prime_2, prime_239, prime_349]
  · rw [show 166823 - 1 = 166822 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 166823 - 1 = 166822 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_7829316209512367114436352285045953475968909194037786694784768894390715704934401 : Nat.Prime 7829316209512367114436352285045953475968909194037786694784768894390715704934401 := by
  apply primeFromFactors 7829316209512367114436352285045953475968909194037786694784768894390715704934401 3 [(2, 236), (5, 2), (17, 1), (166823, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_17, prime_166823]
  · rw [show 7829316209512367114436352285045953475968909194037786694784768894390715704934401 - 1 = 7829316209512367114436352285045953475968909194037786694784768894390715704934400 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 7829316209512367114436352285045953475968909194037786694784768894390715704934401 - 1 = 7829316209512367114436352285045953475968909194037786694784768894390715704934400 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_145666448260543773842852299140929388079413640709375829561637640681954717087039489 : Nat.Prime 145666448260543773842852299140929388079413640709375829561637640681954717087039489 := by
  apply primeFromFactors 145666448260543773842852299140929388079413640709375829561637640681954717087039489 3 [(2, 257), (17, 1), (37, 1)]
  · decide +kernel
  · simp [prime_2, prime_17, prime_37]
  · rw [show 145666448260543773842852299140929388079413640709375829561637640681954717087039489 - 1 = 145666448260543773842852299140929388079413640709375829561637640681954717087039488 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 145666448260543773842852299140929388079413640709375829561637640681954717087039489 - 1 = 145666448260543773842852299140929388079413640709375829561637640681954717087039488 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_409 : Nat.Prime 409 := by
  apply primeFromFactors 409 21 [(2, 3), (3, 1), (17, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_17]
  · rw [show 409 - 1 = 408 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals rw [show 409 - 1 = 408 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_8741 : Nat.Prime 8741 := by
  apply primeFromFactors 8741 2 [(2, 2), (5, 1), (19, 1), (23, 1)]
  · decide +kernel
  · simp [prime_2, prime_5, prime_19, prime_23]
  · rw [show 8741 - 1 = 8740 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 8741 - 1 = 8740 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_85801657 : Nat.Prime 85801657 := by
  apply primeFromFactors 85801657 13 [(2, 3), (3, 1), (409, 1), (8741, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_409, prime_8741]
  · rw [show 85801657 - 1 = 85801656 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 85801657 - 1 = 85801656 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 : Nat.Prime 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 := by
  apply primeFromFactors 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 3 [(2, 254), (85801657, 1)]
  · decide +kernel
  · simp [prime_2, prime_85801657]
  · rw [show 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 - 1 = 2483788281013398950069551842716895472418469388169137840250018522273911908790580543488 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    all_goals rw [show 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 - 1 = 2483788281013398950069551842716895472418469388169137840250018522273911908790580543488 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_39139 : Nat.Prime 39139 := by
  apply primeFromFactors 39139 7 [(2, 1), (3, 1), (11, 1), (593, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_11, prime_593]
  · rw [show 39139 - 1 = 39138 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rw [show 39139 - 1 = 39138 from by norm_num] <;> reduce_mod_char <;> decide

theorem prime_17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 : Nat.Prime 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 := by
  apply primeFromFactors 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 13 [(2, 258), (3, 3), (5, 1), (7, 1), (39139, 1)]
  · decide +kernel
  · simp [prime_2, prime_3, prime_5, prime_7, prime_39139]
  · rw [show 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 - 1 = 17130909274892224204742287276924036176273326254751752815854448838235991288094780293120 from by norm_num]; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals rw [show 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 - 1 = 17130909274892224204742287276924036176273326254751752815854448838235991288094780293120 from by norm_num] <;> reduce_mod_char <;> decide

end FermatPhasePrimes

/-! Concrete forbidden valuations from known Fermat divisors. -/

namespace Erdos1052FermatPhases

open Finset FermatPhasePrimes

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem no_listed_phase {a : ℕ} {S : Finset ℕ}
    (hseed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ≠ 19 →
      r ∣ 2^a+1 → r ∈ S)
    (hstep : ∀ q ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ≠ 19 →
      r ∣ q+1 → r ∈ S)
    (hcan : ∀ q ∈ S, q ∉ ({2,3,5,19,7,17,67,83,331,661} : Finset ℕ) ∧
      (¬ 5 ∣ q+1) ∧ (19 ∣ q+1 → 3 ∣ q+1))
    (b : ℕ) (hb : b ∈ ([7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 36, 38, 39, 40, 42, 43, 48, 52, 55, 58, 61, 62, 63, 64, 65, 66, 73, 75, 77, 81, 83, 86, 88, 90, 93, 99, 103, 107, 116, 117, 125, 132, 133, 142, 144, 146, 147, 150, 160, 164, 166, 172, 184, 195, 201, 205, 207, 215, 226, 228, 232, 250, 251, 255, 256] : List ℕ)) :
    a % 2^(b+1) ≠ 2^b := by
  intro hmod
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hr : (2 : ZMod 5704689200685129054721)^(2^(7:ℕ)) = -1 := by
      rw [show (2:ℕ)^7 = 128 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 5704689200685129054721 prime_5704689200685129054721 (by decide) (by decide) (by decide)
      (root_at_phase (b := 7) hmod hr)
    have hs1 := hstep 5704689200685129054721 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 1238926361552897)^(2^(8:ℕ)) = -1 := by
      rw [show (2:ℕ)^8 = 256 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 1238926361552897 prime_1238926361552897 (by decide) (by decide) (by decide)
      (root_at_phase (b := 8) hmod hr)
    have hs1 := hstep 1238926361552897 hs0 206487726925483 prime_206487726925483 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 206487726925483 hs1 11621 prime_11621 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs3 := hstep 11621 hs2 149 prime_149 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 149 hs3).2.1 (by decide)
  · have hr : (2 : ZMod 2424833)^(2^(9:ℕ)) = -1 := by
      rw [show (2:ℕ)^9 = 512 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 2424833 prime_2424833 (by decide) (by decide) (by decide)
      (root_at_phase (b := 9) hmod hr)
    have hs1 := hstep 2424833 hs0 1259 prime_1259 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 1259 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 6487031809)^(2^(10:ℕ)) = -1 := by
      rw [show (2:ℕ)^10 = 1024 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 6487031809 prime_6487031809 (by decide) (by decide) (by decide)
      (root_at_phase (b := 10) hmod hr)
    exact (hcan 6487031809 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 319489)^(2^(11:ℕ)) = -1 := by
      rw [show (2:ℕ)^11 = 2048 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 319489 prime_319489 (by decide) (by decide) (by decide)
      (root_at_phase (b := 11) hmod hr)
    exact (hcan 319489 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 114689)^(2^(12:ℕ)) = -1 := by
      rw [show (2:ℕ)^12 = 4096 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 114689 prime_114689 (by decide) (by decide) (by decide)
      (root_at_phase (b := 12) hmod hr)
    exact (hcan 114689 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 3603109844542291969)^(2^(13:ℕ)) = -1 := by
      rw [show (2:ℕ)^13 = 8192 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 3603109844542291969 prime_3603109844542291969 (by decide) (by decide) (by decide)
      (root_at_phase (b := 13) hmod hr)
    exact (hcan 3603109844542291969 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 116928085873074369829035993834596371340386703423373313)^(2^(14:ℕ)) = -1 := by
      rw [show (2:ℕ)^14 = 16384 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 116928085873074369829035993834596371340386703423373313 prime_116928085873074369829035993834596371340386703423373313 (by decide) (by decide) (by decide)
      (root_at_phase (b := 14) hmod hr)
    have hs1 := hstep 116928085873074369829035993834596371340386703423373313 hs0 77508526903108177 prime_77508526903108177 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 77508526903108177 hs1 38754263451554089 prime_38754263451554089 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 38754263451554089 hs2).2.1 (by decide)
  · have hr : (2 : ZMod 1214251009)^(2^(15:ℕ)) = -1 := by
      rw [show (2:ℕ)^15 = 32768 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 1214251009 prime_1214251009 (by decide) (by decide) (by decide)
      (root_at_phase (b := 15) hmod hr)
    exact (hcan 1214251009 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 825753601)^(2^(16:ℕ)) = -1 := by
      rw [show (2:ℕ)^16 = 65536 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 825753601 prime_825753601 (by decide) (by decide) (by decide)
      (root_at_phase (b := 16) hmod hr)
    have hs1 := hstep 825753601 hs0 3653777 prime_3653777 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 3653777 hs1 67 prime_67 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 67 hs2).1 (by decide)
  · have hr : (2 : ZMod 7751061099802522589358967058392886922693580423169)^(2^(17:ℕ)) = -1 := by
      rw [show (2:ℕ)^17 = 131072 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 7751061099802522589358967058392886922693580423169 prime_7751061099802522589358967058392886922693580423169 (by decide) (by decide) (by decide)
      (root_at_phase (b := 17) hmod hr)
    exact (hcan 7751061099802522589358967058392886922693580423169 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 13631489)^(2^(18:ℕ)) = -1 := by
      rw [show (2:ℕ)^18 = 262144 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 13631489 prime_13631489 (by decide) (by decide) (by decide)
      (root_at_phase (b := 18) hmod hr)
    exact (hcan 13631489 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 70525124609)^(2^(19:ℕ)) = -1 := by
      rw [show (2:ℕ)^19 = 524288 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 70525124609 prime_70525124609 (by decide) (by decide) (by decide)
      (root_at_phase (b := 19) hmod hr)
    exact (hcan 70525124609 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 4485296422913)^(2^(21:ℕ)) = -1 := by
      rw [show (2:ℕ)^21 = 2097152 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 4485296422913 prime_4485296422913 (by decide) (by decide) (by decide)
      (root_at_phase (b := 21) hmod hr)
    have hs1 := hstep 4485296422913 hs0 877 prime_877 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 877 hs1 439 prime_439 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 439 hs2).2.1 (by decide)
  · have hr : (2 : ZMod 64658705994591851009055774868504577)^(2^(22:ℕ)) = -1 := by
      rw [show (2:ℕ)^22 = 4194304 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 64658705994591851009055774868504577 prime_64658705994591851009055774868504577 (by decide) (by decide) (by decide)
      (root_at_phase (b := 22) hmod hr)
    have hs1 := hstep 64658705994591851009055774868504577 hs0 16149761 prime_16149761 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 16149761 hs1 17 prime_17 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 17 hs2).1 (by decide)
  · have hr : (2 : ZMod 167772161)^(2^(23:ℕ)) = -1 := by
      rw [show (2:ℕ)^23 = 8388608 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 167772161 prime_167772161 (by decide) (by decide) (by decide)
      (root_at_phase (b := 23) hmod hr)
    have hs1 := hstep 167772161 hs0 27962027 prime_27962027 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 27962027 hs1 7541 prime_7541 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs3 := hstep 7541 hs2 419 prime_419 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 419 hs3).2.1 (by decide)
  · have hr : (2 : ZMod 204393464266227713)^(2^(25:ℕ)) = -1 := by
      rw [show (2:ℕ)^25 = 33554432 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 204393464266227713 prime_204393464266227713 (by decide) (by decide) (by decide)
      (root_at_phase (b := 25) hmod hr)
    have hs1 := hstep 204393464266227713 hs0 4306102563229 prime_4306102563229 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 4306102563229 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 76861124116481)^(2^(26:ℕ)) = -1 := by
      rw [show (2:ℕ)^26 = 67108864 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 76861124116481 prime_76861124116481 (by decide) (by decide) (by decide)
      (root_at_phase (b := 26) hmod hr)
    have hs1 := hstep 76861124116481 hs0 12810187352747 prime_12810187352747 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 12810187352747 hs1 37 prime_37 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (by decide : ¬ 3 ∣ 37+1) ((hcan 37 hs2).2.2 (by decide))
  · have hr : (2 : ZMod 151413703311361)^(2^(27:ℕ)) = -1 := by
      rw [show (2:ℕ)^27 = 134217728 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 151413703311361 prime_151413703311361 (by decide) (by decide) (by decide)
      (root_at_phase (b := 27) hmod hr)
    have hs1 := hstep 151413703311361 hs0 179 prime_179 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 179 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 1766730974551267606529)^(2^(28:ℕ)) = -1 := by
      rw [show (2:ℕ)^28 = 268435456 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 1766730974551267606529 prime_1766730974551267606529 (by decide) (by decide) (by decide)
      (root_at_phase (b := 28) hmod hr)
    exact (hcan 1766730974551267606529 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 2405286912458753)^(2^(29:ℕ)) = -1 := by
      rw [show (2:ℕ)^29 = 536870912 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 2405286912458753 prime_2405286912458753 (by decide) (by decide) (by decide)
      (root_at_phase (b := 29) hmod hr)
    have hs1 := hstep 2405286912458753 hs0 133627050692153 prime_133627050692153 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 133627050692153 hs1 199 prime_199 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 199 hs2).2.1 (by decide)
  · have hr : (2 : ZMod 1095981164658689)^(2^(30:ℕ)) = -1 := by
      rw [show (2:ℕ)^30 = 1073741824 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 1095981164658689 prime_1095981164658689 (by decide) (by decide) (by decide)
      (root_at_phase (b := 30) hmod hr)
    exact (hcan 1095981164658689 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 46931635677864055013377)^(2^(31:ℕ)) = -1 := by
      rw [show (2:ℕ)^31 = 2147483648 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 46931635677864055013377 prime_46931635677864055013377 (by decide) (by decide) (by decide)
      (root_at_phase (b := 31) hmod hr)
    have hs1 := hstep 46931635677864055013377 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 25409026523137)^(2^(32:ℕ)) = -1 := by
      rw [show (2:ℕ)^32 = 4294967296 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 25409026523137 prime_25409026523137 (by decide) (by decide) (by decide)
      (root_at_phase (b := 32) hmod hr)
    have hs1 := hstep 25409026523137 hs0 12704513261569 prime_12704513261569 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 12704513261569 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 2748779069441)^(2^(36:ℕ)) = -1 := by
      rw [show (2:ℕ)^36 = 68719476736 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 2748779069441 prime_2748779069441 (by decide) (by decide) (by decide)
      (root_at_phase (b := 36) hmod hr)
    have hs1 := hstep 2748779069441 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 2917004348489729)^(2^(38:ℕ)) = -1 := by
      rw [show (2:ℕ)^38 = 274877906944 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 2917004348489729 prime_2917004348489729 (by decide) (by decide) (by decide)
      (root_at_phase (b := 38) hmod hr)
    exact (hcan 2917004348489729 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 46179488366593)^(2^(39:ℕ)) = -1 := by
      rw [show (2:ℕ)^39 = 549755813888 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 46179488366593 prime_46179488366593 (by decide) (by decide) (by decide)
      (root_at_phase (b := 39) hmod hr)
    have hs1 := hstep 46179488366593 hs0 1012463 prime_1012463 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 1012463 hs1 79 prime_79 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 79 hs2).2.1 (by decide)
  · have hr : (2 : ZMod 326895348124320718380574179329)^(2^(40:ℕ)) = -1 := by
      rw [show (2:ℕ)^40 = 1099511627776 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 326895348124320718380574179329 prime_326895348124320718380574179329 (by decide) (by decide) (by decide)
      (root_at_phase (b := 40) hmod hr)
    exact (hcan 326895348124320718380574179329 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 1529992420282859521)^(2^(42:ℕ)) = -1 := by
      rw [show (2:ℕ)^42 = 4398046511104 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 1529992420282859521 prime_1529992420282859521 (by decide) (by decide) (by decide)
      (root_at_phase (b := 42) hmod hr)
    have hs1 := hstep 1529992420282859521 hs0 69545110012857251 prime_69545110012857251 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 69545110012857251 hs1 341852523707 prime_341852523707 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs3 := hstep 341852523707 hs2 5235749 prime_5235749 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 5235749 hs3).2.1 (by decide)
  · have hr : (2 : ZMod 7482850493766970889994241)^(2^(43:ℕ)) = -1 := by
      rw [show (2:ℕ)^43 = 8796093022208 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 7482850493766970889994241 prime_7482850493766970889994241 (by decide) (by decide) (by decide)
      (root_at_phase (b := 43) hmod hr)
    have hs1 := hstep 7482850493766970889994241 hs0 23339 prime_23339 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 23339 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 2408911986953445595315961857)^(2^(48:ℕ)) = -1 := by
      rw [show (2:ℕ)^48 = 281474976710656 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 2408911986953445595315961857 prime_2408911986953445595315961857 (by decide) (by decide) (by decide)
      (root_at_phase (b := 48) hmod hr)
    have hs1 := hstep 2408911986953445595315961857 hs0 1204455993476722797657980929 prime_1204455993476722797657980929 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 1204455993476722797657980929 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 389591181597081096683521)^(2^(52:ℕ)) = -1 := by
      rw [show (2:ℕ)^52 = 4503599627370496 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 389591181597081096683521 prime_389591181597081096683521 (by decide) (by decide) (by decide)
      (root_at_phase (b := 52) hmod hr)
    have hs1 := hstep 389591181597081096683521 hs0 29 prime_29 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 29 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 4179340454199820289)^(2^(55:ℕ)) = -1 := by
      rw [show (2:ℕ)^55 = 36028797018963968 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 4179340454199820289 prime_4179340454199820289 (by decide) (by decide) (by decide)
      (root_at_phase (b := 55) hmod hr)
    exact (hcan 4179340454199820289 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 219055085875300925441)^(2^(58:ℕ)) = -1 := by
      rw [show (2:ℕ)^58 = 288230376151711744 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 219055085875300925441 prime_219055085875300925441 (by decide) (by decide) (by decide)
      (root_at_phase (b := 58) hmod hr)
    have hs1 := hstep 219055085875300925441 hs0 139 prime_139 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 139 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 4057181540151185357230047233)^(2^(61:ℕ)) = -1 := by
      rw [show (2:ℕ)^61 = 2305843009213693952 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 4057181540151185357230047233 prime_4057181540151185357230047233 (by decide) (by decide) (by decide)
      (root_at_phase (b := 61) hmod hr)
    have hs1 := hstep 4057181540151185357230047233 hs0 17 prime_17 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 17 hs1).1 (by decide)
  · have hr : (2 : ZMod 12857380619375557476353)^(2^(62:ℕ)) = -1 := by
      rw [show (2:ℕ)^62 = 4611686018427387904 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 12857380619375557476353 prime_12857380619375557476353 (by decide) (by decide) (by decide)
      (root_at_phase (b := 62) hmod hr)
    have hs1 := hstep 12857380619375557476353 hs0 13 prime_13 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 13 hs1 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs2).1 (by decide)
  · have hr : (2 : ZMod 1328165573307087716353)^(2^(63:ℕ)) = -1 := by
      rw [show (2:ℕ)^63 = 9223372036854775808 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 1328165573307087716353 prime_1328165573307087716353 (by decide) (by decide) (by decide)
      (root_at_phase (b := 63) hmod hr)
    have hs1 := hstep 1328165573307087716353 hs0 9097024474706080249 prime_9097024474706080249 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 9097024474706080249 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 2634732075339197803231444993)^(2^(64:ℕ)) = -1 := by
      rw [show (2:ℕ)^64 = 18446744073709551616 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 2634732075339197803231444993 prime_2634732075339197803231444993 (by decide) (by decide) (by decide)
      (root_at_phase (b := 64) hmod hr)
    have hs1 := hstep 2634732075339197803231444993 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 357393347081793620781479724788482049)^(2^(65:ℕ)) = -1 := by
      rw [show (2:ℕ)^65 = 36893488147419103232 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 357393347081793620781479724788482049 prime_357393347081793620781479724788482049 (by decide) (by decide) (by decide)
      (root_at_phase (b := 65) hmod hr)
    exact (hcan 357393347081793620781479724788482049 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 4457323664018586376077313)^(2^(66:ℕ)) = -1 := by
      rw [show (2:ℕ)^66 = 73786976294838206464 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 4457323664018586376077313 prime_4457323664018586376077313 (by decide) (by decide) (by decide)
      (root_at_phase (b := 66) hmod hr)
    have hs1 := hstep 4457323664018586376077313 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 188894659314785808547841)^(2^(73:ℕ)) = -1 := by
      rw [show (2:ℕ)^73 = 9444732965739290427392 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 188894659314785808547841 prime_188894659314785808547841 (by decide) (by decide) (by decide)
      (root_at_phase (b := 73) hmod hr)
    have hs1 := hstep 188894659314785808547841 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 520961043404985083798310879233)^(2^(75:ℕ)) = -1 := by
      rw [show (2:ℕ)^75 = 37778931862957161709568 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 520961043404985083798310879233 prime_520961043404985083798310879233 (by decide) (by decide) (by decide)
      (root_at_phase (b := 75) hmod hr)
    have hs1 := hstep 520961043404985083798310879233 hs0 17 prime_17 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 17 hs1).1 (by decide)
  · have hr : (2 : ZMod 256896736668108699625062401)^(2^(77:ℕ)) = -1 := by
      rw [show (2:ℕ)^77 = 151115727451828646838272 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 256896736668108699625062401 prime_256896736668108699625062401 (by decide) (by decide) (by decide)
      (root_at_phase (b := 77) hmod hr)
    have hs1 := hstep 256896736668108699625062401 hs0 6047 prime_6047 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 6047 hs1 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs2).1 (by decide)
  · have hr : (2 : ZMod 5241902353849032101525979137)^(2^(81:ℕ)) = -1 := by
      rw [show (2:ℕ)^81 = 2417851639229258349412352 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 5241902353849032101525979137 prime_5241902353849032101525979137 (by decide) (by decide) (by decide)
      (root_at_phase (b := 81) hmod hr)
    have hs1 := hstep 5241902353849032101525979137 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 246947940268608417020015902258307792897)^(2^(83:ℕ)) = -1 := by
      rw [show (2:ℕ)^83 = 9671406556917033397649408 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 246947940268608417020015902258307792897 prime_246947940268608417020015902258307792897 (by decide) (by decide) (by decide)
      (root_at_phase (b := 83) hmod hr)
    have hs1 := hstep 246947940268608417020015902258307792897 hs0 957162559180652779147348458365534081 prime_957162559180652779147348458365534081 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 957162559180652779147348458365534081 hs1 17 prime_17 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 17 hs2).1 (by decide)
  · have hr : (2 : ZMod 6195449970597928748332522715641578258433)^(2^(86:ℕ)) = -1 := by
      rw [show (2:ℕ)^86 = 77371252455336267181195264 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 6195449970597928748332522715641578258433 prime_6195449970597928748332522715641578258433 (by decide) (by decide) (by decide)
      (root_at_phase (b := 86) hmod hr)
    have hs1 := hstep 6195449970597928748332522715641578258433 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 148481934042154969241780501829489000449)^(2^(88:ℕ)) = -1 := by
      rw [show (2:ℕ)^88 = 309485009821345068724781056 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 148481934042154969241780501829489000449 prime_148481934042154969241780501829489000449 (by decide) (by decide) (by decide)
      (root_at_phase (b := 88) hmod hr)
    exact (hcan 148481934042154969241780501829489000449 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 985016348367230226078056532654006730753)^(2^(90:ℕ)) = -1 := by
      rw [show (2:ℕ)^90 = 1237940039285380274899124224 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 985016348367230226078056532654006730753 prime_985016348367230226078056532654006730753 (by decide) (by decide) (by decide)
      (root_at_phase (b := 90) hmod hr)
    have hs1 := hstep 985016348367230226078056532654006730753 hs0 13 prime_13 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 13 hs1 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs2).1 (by decide)
  · have hr : (2 : ZMod 7316007754729683197725441917976577)^(2^(93:ℕ)) = -1 := by
      rw [show (2:ℕ)^93 = 9903520314283042199192993792 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 7316007754729683197725441917976577 prime_7316007754729683197725441917976577 (by decide) (by decide) (by decide)
      (root_at_phase (b := 93) hmod hr)
    have hs1 := hstep 7316007754729683197725441917976577 hs0 41 prime_41 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 41 hs1 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs2).1 (by decide)
  · have hr : (2 : ZMod 329244355096077565991935730125897729)^(2^(99:ℕ)) = -1 := by
      rw [show (2:ℕ)^99 = 633825300114114700748351602688 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 329244355096077565991935730125897729 prime_329244355096077565991935730125897729 (by decide) (by decide) (by decide)
      (root_at_phase (b := 99) hmod hr)
    exact (hcan 329244355096077565991935730125897729 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 308096120572890968848095925369777111595921440769)^(2^(103:ℕ)) = -1 := by
      rw [show (2:ℕ)^103 = 10141204801825835211973625643008 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 308096120572890968848095925369777111595921440769 prime_308096120572890968848095925369777111595921440769 (by decide) (by decide) (by decide)
      (root_at_phase (b := 103) hmod hr)
    exact (hcan 308096120572890968848095925369777111595921440769 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 3346902437331832346018436558958369334886401)^(2^(107:ℕ)) = -1 := by
      rw [show (2:ℕ)^107 = 162259276829213363391578010288128 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 3346902437331832346018436558958369334886401 prime_3346902437331832346018436558958369334886401 (by decide) (by decide) (by decide)
      (root_at_phase (b := 107) hmod hr)
    have hs1 := hstep 3346902437331832346018436558958369334886401 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 4563438810603420826872624280490561141381005313)^(2^(116:ℕ)) = -1 := by
      rw [show (2:ℕ)^116 = 83076749736557242056487941267521536 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 4563438810603420826872624280490561141381005313 prime_4563438810603420826872624280490561141381005313 (by decide) (by decide) (by decide)
      (root_at_phase (b := 116) hmod hr)
    have hs1 := hstep 4563438810603420826872624280490561141381005313 hs0 29 prime_29 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 29 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 9304595970494411110326649421962412033)^(2^(117:ℕ)) = -1 := by
      rw [show (2:ℕ)^117 = 166153499473114484112975882535043072 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 9304595970494411110326649421962412033 prime_9304595970494411110326649421962412033 (by decide) (by decide) (by decide)
      (root_at_phase (b := 117) hmod hr)
    have hs1 := hstep 9304595970494411110326649421962412033 hs0 157 prime_157 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 157 hs1 79 prime_79 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 79 hs2).2.1 (by decide)
  · have hr : (2 : ZMod 850705917302346158658436518579420528641)^(2^(125:ℕ)) = -1 := by
      rw [show (2:ℕ)^125 = 42535295865117307932921825928971026432 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 850705917302346158658436518579420528641 prime_850705917302346158658436518579420528641 (by decide) (by decide) (by decide)
      (root_at_phase (b := 125) hmod hr)
    have hs1 := hstep 850705917302346158658436518579420528641 hs0 101 prime_101 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 101 hs1 17 prime_17 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 17 hs2).1 (by decide)
  · have hr : (2 : ZMod 46842071212744845599962218807393559947324348854918184961)^(2^(132:ℕ)) = -1 := by
      rw [show (2:ℕ)^132 = 5444517870735015415413993718908291383296 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 46842071212744845599962218807393559947324348854918184961 prime_46842071212744845599962218807393559947324348854918184961 (by decide) (by decide) (by decide)
      (root_at_phase (b := 132) hmod hr)
    have hs1 := hstep 46842071212744845599962218807393559947324348854918184961 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 3836232386548105510567872577199319351015739156856833)^(2^(133:ℕ)) = -1 := by
      rw [show (2:ℕ)^133 = 10889035741470030830827987437816582766592 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 3836232386548105510567872577199319351015739156856833 prime_3836232386548105510567872577199319351015739156856833 (by decide) (by decide) (by decide)
      (root_at_phase (b := 133) hmod hr)
    have hs1 := hstep 3836232386548105510567872577199319351015739156856833 hs0 4057 prime_4057 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 4057 hs1 2029 prime_2029 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 2029 hs2).2.1 (by decide)
  · have hr : (2 : ZMod 363618066009591119386121910507749518730588867002369)^(2^(142:ℕ)) = -1 := by
      rw [show (2:ℕ)^142 = 5575186299632655785383929568162090376495104 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 363618066009591119386121910507749518730588867002369 prime_363618066009591119386121910507749518730588867002369 (by decide) (by decide) (by decide)
      (root_at_phase (b := 142) hmod hr)
    exact (hcan 363618066009591119386121910507749518730588867002369 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 3032901347000164747248857685080177164813336577)^(2^(144:ℕ)) = -1 := by
      rw [show (2:ℕ)^144 = 22300745198530623141535718272648361505980416 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 3032901347000164747248857685080177164813336577 prime_3032901347000164747248857685080177164813336577 (by decide) (by decide) (by decide)
      (root_at_phase (b := 144) hmod hr)
    have hs1 := hstep 3032901347000164747248857685080177164813336577 hs0 167 prime_167 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 167 hs1 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs2).1 (by decide)
  · have hr : (2 : ZMod 13235038053749721162769301995307025251972223086886913)^(2^(146:ℕ)) = -1 := by
      rw [show (2:ℕ)^146 = 89202980794122492566142873090593446023921664 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 13235038053749721162769301995307025251972223086886913 prime_13235038053749721162769301995307025251972223086886913 (by decide) (by decide) (by decide)
      (root_at_phase (b := 146) hmod hr)
    have hs1 := hstep 13235038053749721162769301995307025251972223086886913 hs0 73 prime_73 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 73 hs1 37 prime_37 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (by decide : ¬ 3 ∣ 37+1) ((hcan 37 hs2).2.2 (by decide))
  · have hr : (2 : ZMod 2230074519853062314153571827264836150598041600001)^(2^(147:ℕ)) = -1 := by
      rw [show (2:ℕ)^147 = 178405961588244985132285746181186892047843328 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 2230074519853062314153571827264836150598041600001 prime_2230074519853062314153571827264836150598041600001 (by decide) (by decide) (by decide)
      (root_at_phase (b := 147) hmod hr)
    have hs1 := hstep 2230074519853062314153571827264836150598041600001 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 124204803210043452689216278205372864748572142206977)^(2^(150:ℕ)) = -1 := by
      rw [show (2:ℕ)^150 = 1427247692705959881058285969449495136382746624 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 124204803210043452689216278205372864748572142206977 prime_124204803210043452689216278205372864748572142206977 (by decide) (by decide) (by decide)
      (root_at_phase (b := 150) hmod hr)
    have hs1 := hstep 124204803210043452689216278205372864748572142206977 hs0 13 prime_13 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 13 hs1 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs2).1 (by decide)
  · have hr : (2 : ZMod 1014636747094880794614972066871046493126084253283324393917775873)^(2^(160:ℕ)) = -1 := by
      rw [show (2:ℕ)^160 = 1461501637330902918203684832716283019655932542976 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 1014636747094880794614972066871046493126084253283324393917775873 prime_1014636747094880794614972066871046493126084253283324393917775873 (by decide) (by decide) (by decide)
      (root_at_phase (b := 160) hmod hr)
    have hs1 := hstep 1014636747094880794614972066871046493126084253283324393917775873 hs0 79 prime_79 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 79 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 343390041044181900054983258125842173093877961821829176754177)^(2^(164:ℕ)) = -1 := by
      rw [show (2:ℕ)^164 = 23384026197294446691258957323460528314494920687616 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 343390041044181900054983258125842173093877961821829176754177 prime_343390041044181900054983258125842173093877961821829176754177 (by decide) (by decide) (by decide)
      (root_at_phase (b := 164) hmod hr)
    have hs1 := hstep 343390041044181900054983258125842173093877961821829176754177 hs0 17 prime_17 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 17 hs1).1 (by decide)
  · have hr : (2 : ZMod 8005705634611551271269985633916919970948098093294822472135213057)^(2^(166:ℕ)) = -1 := by
      rw [show (2:ℕ)^166 = 93536104789177786765035829293842113257979682750464 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 8005705634611551271269985633916919970948098093294822472135213057 prime_8005705634611551271269985633916919970948098093294822472135213057 (by decide) (by decide) (by decide)
      (root_at_phase (b := 166) hmod hr)
    have hs1 := hstep 8005705634611551271269985633916919970948098093294822472135213057 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 492544145925433733451855533863925475950550777193174123310743553)^(2^(172:ℕ)) = -1 := by
      rw [show (2:ℕ)^172 = 5986310706507378352962293074805895248510699696029696 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 492544145925433733451855533863925475950550777193174123310743553 prime_492544145925433733451855533863925475950550777193174123310743553 (by decide) (by decide) (by decide)
      (root_at_phase (b := 172) hmod hr)
    have hs1 := hstep 492544145925433733451855533863925475950550777193174123310743553 hs0 13 prime_13 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 13 hs1 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs2).1 (by decide)
  · have hr : (2 : ZMod 22953190542224652377639611826608942557783370967811443134226759681)^(2^(184:ℕ)) = -1 := by
      rw [show (2:ℕ)^184 = 24519928653854221733733552434404946937899825954937634816 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 22953190542224652377639611826608942557783370967811443134226759681 prime_22953190542224652377639611826608942557783370967811443134226759681 (by decide) (by decide) (by decide)
      (root_at_phase (b := 184) hmod hr)
    have hs1 := hstep 22953190542224652377639611826608942557783370967811443134226759681 hs0 103 prime_103 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 103 hs1 13 prime_13 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs3 := hstep 13 hs2 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs3).1 (by decide)
  · have hr : (2 : ZMod 9761213910603494986281795830720869047027739722070601061612088452553113601)^(2^(195:ℕ)) = -1 := by
      rw [show (2:ℕ)^195 = 50216813883093446110686315385661331328818843555712276103168 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 9761213910603494986281795830720869047027739722070601061612088452553113601 prime_9761213910603494986281795830720869047027739722070601061612088452553113601 (by decide) (by decide) (by decide)
      (root_at_phase (b := 195) hmod hr)
    have hs1 := hstep 9761213910603494986281795830720869047027739722070601061612088452553113601 hs0 17 prime_17 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 17 hs1).1 (by decide)
  · have hr : (2 : ZMod 124569837190956926160012901398286924947521176078042100592562667521)^(2^(201:ℕ)) = -1 := by
      rw [show (2:ℕ)^201 = 3213876088517980551083924184682325205044405987565585670602752 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 124569837190956926160012901398286924947521176078042100592562667521 prime_124569837190956926160012901398286924947521176078042100592562667521 (by decide) (by decide) (by decide)
      (root_at_phase (b := 201) hmod hr)
    have hs1 := hstep 124569837190956926160012901398286924947521176078042100592562667521 hs0 35677 prime_35677 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 35677 hs1 17839 prime_17839 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 17839 hs2).2.1 (by decide)
  · have hr : (2 : ZMod 47905779865361936656012887182939964920375512098173614759150973091841)^(2^(205:ℕ)) = -1 := by
      rw [show (2:ℕ)^205 = 51422017416287688817342786954917203280710495801049370729644032 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 47905779865361936656012887182939964920375512098173614759150973091841 prime_47905779865361936656012887182939964920375512098173614759150973091841 (by decide) (by decide) (by decide)
      (root_at_phase (b := 205) hmod hr)
    have hs1 := hstep 47905779865361936656012887182939964920375512098173614759150973091841 hs0 89 prime_89 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 89 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 2468256835981809063232453773836025757474103798450369795022913537)^(2^(207:ℕ)) = -1 := by
      rw [show (2:ℕ)^207 = 205688069665150755269371147819668813122841983204197482918576128 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 2468256835981809063232453773836025757474103798450369795022913537 prime_2468256835981809063232453773836025757474103798450369795022913537 (by decide) (by decide) (by decide)
      (root_at_phase (b := 207) hmod hr)
    have hs1 := hstep 2468256835981809063232453773836025757474103798450369795022913537 hs0 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs1).1 (by decide)
  · have hr : (2 : ZMod 6763365995538079644113691573900682504384080816814065022974359599316993)^(2^(215:ℕ)) = -1 := by
      rw [show (2:ℕ)^215 = 52656145834278593348959013841835216159447547700274555627155488768 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 6763365995538079644113691573900682504384080816814065022974359599316993 prime_6763365995538079644113691573900682504384080816814065022974359599316993 (by decide) (by decide) (by decide)
      (root_at_phase (b := 215) hmod hr)
    have hs1 := hstep 6763365995538079644113691573900682504384080816814065022974359599316993 hs0 375742555307671091339649531883371250243560045378559167943019977739833 prime_375742555307671091339649531883371250243560045378559167943019977739833 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 375742555307671091339649531883371250243560045378559167943019977739833 hs1 101 prime_101 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs3 := hstep 101 hs2 17 prime_17 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 17 hs3).1 (by decide)
  · have hr : (2 : ZMod 12940774400232307101440167241769422723345829322819474790929732919623681)^(2^(226:ℕ)) = -1 := by
      rw [show (2:ℕ)^226 = 107839786668602559178668060348078522694548577690162289924414440996864 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 12940774400232307101440167241769422723345829322819474790929732919623681 prime_12940774400232307101440167241769422723345829322819474790929732919623681 (by decide) (by decide) (by decide)
      (root_at_phase (b := 226) hmod hr)
    have hs1 := hstep 12940774400232307101440167241769422723345829322819474790929732919623681 hs0 79 prime_79 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 79 hs1).2.1 (by decide)
  · have hr : (2 : ZMod 100075322028463174917803960003016869060541080096470605049856601245089793)^(2^(228:ℕ)) = -1 := by
      rw [show (2:ℕ)^228 = 431359146674410236714672241392314090778194310760649159697657763987456 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 100075322028463174917803960003016869060541080096470605049856601245089793 prime_100075322028463174917803960003016869060541080096470605049856601245089793 (by decide) (by decide) (by decide)
      (root_at_phase (b := 228) hmod hr)
    have hs1 := hstep 100075322028463174917803960003016869060541080096470605049856601245089793 hs0 13 prime_13 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 13 hs1 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs2).1 (by decide)
  · have hr : (2 : ZMod 7829316209512367114436352285045953475968909194037786694784768894390715704934401)^(2^(232:ℕ)) = -1 := by
      rw [show (2:ℕ)^232 = 6901746346790563787434755862277025452451108972170386555162524223799296 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 7829316209512367114436352285045953475968909194037786694784768894390715704934401 prime_7829316209512367114436352285045953475968909194037786694784768894390715704934401 (by decide) (by decide) (by decide)
      (root_at_phase (b := 232) hmod hr)
    have hs1 := hstep 7829316209512367114436352285045953475968909194037786694784768894390715704934401 hs0 1871 prime_1871 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs2 := hstep 1871 hs1 13 prime_13 (by decide)
      (by decide) (by decide) (by decide +kernel)
    have hs3 := hstep 13 hs2 7 prime_7 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (hcan 7 hs3).1 (by decide)
  · have hr : (2 : ZMod 2916513247664901672231194184906326679054237738765821706743837897199311952805889)^(2^(250:ℕ)) = -1 := by
      rw [show (2:ℕ)^250 = 1809251394333065553493296640760748560207343510400633813116524750123642650624 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 2916513247664901672231194184906326679054237738765821706743837897199311952805889 prime_2916513247664901672231194184906326679054237738765821706743837897199311952805889 (by decide) (by decide) (by decide)
      (root_at_phase (b := 250) hmod hr)
    exact (hcan 2916513247664901672231194184906326679054237738765821706743837897199311952805889 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489)^(2^(251:ℕ)) = -1 := by
      rw [show (2:ℕ)^251 = 3618502788666131106986593281521497120414687020801267626233049500247285301248 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 prime_2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 (by decide) (by decide) (by decide)
      (root_at_phase (b := 251) hmod hr)
    exact (hcan 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 145666448260543773842852299140929388079413640709375829561637640681954717087039489)^(2^(255:ℕ)) = -1 := by
      rw [show (2:ℕ)^255 = 57896044618658097711785492504343953926634992332820282019728792003956564819968 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 145666448260543773842852299140929388079413640709375829561637640681954717087039489 prime_145666448260543773842852299140929388079413640709375829561637640681954717087039489 (by decide) (by decide) (by decide)
      (root_at_phase (b := 255) hmod hr)
    exact (hcan 145666448260543773842852299140929388079413640709375829561637640681954717087039489 hs0).2.1 (by decide)
  · have hr : (2 : ZMod 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121)^(2^(256:ℕ)) = -1 := by
      rw [show (2:ℕ)^256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 from by norm_num]
      reduce_mod_char
    have hs0 := hseed 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 prime_17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 (by decide) (by decide) (by decide)
      (root_at_phase (b := 256) hmod hr)
    have hs1 := hstep 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 hs0 151 prime_151 (by decide)
      (by decide) (by decide) (by decide +kernel)
    exact (by decide : ¬ 3 ∣ 151+1) ((hcan 151 hs1).2.2 (by decide))

end Erdos1052FermatPhases

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H2_R1_H1_R1

open Finset Erdos1052FermatPhases

/-- The two low phases for which no root chain is certified. -/
def H1 : Prop := ∃ A : ℕ, ∀ (a p k : ℕ) (R : Finset ℕ),
    1000 ^ 6 < a → 128 ∣ a →
    (p.Prime ∧ p ∉ ({2, 3, 5, 19, 7, 17, 67, 83, 331, 661} : Finset ℕ)) → p ∉ R →
    (∀ q ∈ R, q.Prime ∧ q ∉ ({2, 3, 5, 19, 7, 17, 67, 83, 331, 661} : Finset ℕ) ∧
      ¬ 5 ∣ q + 1 ∧ ¬ 19 ∣ q + 1) →
    ¬ 5 ∣ p + 1 → p + 1 = 57 * k → ¬ 19 ∣ k →
    (2 ^ a + 1) * 32768 * k * (∏ q ∈ R, (q + 1)) =
      2 ^ a * 729 * p * (∏ q ∈ R, q) →
    (∃ b ∈ ([20,24] : List ℕ), a % 2^(b+1) = 2^b) → a ≤ A

/-- Higher phases outside the certified catalog. -/
def H2 : Prop := ∃ A : ℕ, ∀ (a p k : ℕ) (R : Finset ℕ),
    1000 ^ 6 < a → 128 ∣ a →
    (p.Prime ∧ p ∉ ({2, 3, 5, 19, 7, 17, 67, 83, 331, 661} : Finset ℕ)) → p ∉ R →
    (∀ q ∈ R, q.Prime ∧ q ∉ ({2, 3, 5, 19, 7, 17, 67, 83, 331, 661} : Finset ℕ) ∧
      ¬ 5 ∣ q + 1 ∧ ¬ 19 ∣ q + 1) →
    ¬ 5 ∣ p + 1 → p + 1 = 57 * k → ¬ 19 ∣ k →
    (2 ^ a + 1) * 32768 * k * (∏ q ∈ R, (q + 1)) =
      2 ^ a * 729 * p * (∏ q ∈ R, q) →
    2^33 ∣ a →
    (∀ b ∈ ([36, 38, 39, 40, 42, 43, 48, 52, 55, 58, 61, 62, 63, 64, 65, 66, 73, 75, 77, 81, 83, 86, 88, 90, 93, 99, 103, 107, 116, 117, 125, 132, 133, 142, 144, 146, 147, 150, 160, 164, 166, 172, 184, 195, 201, 205, 207, 215, 226, 228, 232, 250, 251, 255, 256] : List ℕ), a % 2^(b+1) ≠ 2^b) → a ≤ A

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H2_R1.H1 := by
  classical
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max B C, ?_⟩
  intro a p k R halarge ha128 hp hpR hR hp5 hpk hk19 he
  obtain ⟨hseed,hstep,hcan⟩ := forces_support hp hpR hR hp5 hpk he
  have hno := no_listed_phase hseed hstep hcan
  by_cases hh : 2^33 ∣ a
  · have hlo : ∀ j ∈ ([36, 38, 39, 40, 42, 43, 48, 52, 55, 58, 61, 62, 63, 64, 65, 66, 73, 75, 77, 81, 83, 86, 88, 90, 93, 99, 103, 107, 116, 117, 125, 132, 133, 142, 144, 146, 147, 150, 160, 164, 166, 172, 184, 195, 201, 205, 207, 215, 226, 228, 232, 250, 251, 255, 256] : List ℕ), a % 2^(j+1) ≠ 2^j := by
      intro j hj
      have hsub : ∀ t ∈ ([36, 38, 39, 40, 42, 43, 48, 52, 55, 58, 61, 62, 63, 64, 65, 66, 73, 75, 77, 81, 83, 86, 88, 90, 93, 99, 103, 107, 116, 117, 125, 132, 133, 142, 144, 146, 147, 150, 160, 164, 166, 172, 184, 195, 201, 205, 207, 215, 226, 228, 232, 250, 251, 255, 256] : List ℕ), t ∈ ([7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 36, 38, 39, 40, 42, 43, 48, 52, 55, 58, 61, 62, 63, 64, 65, 66, 73, 75, 77, 81, 83, 86, 88, 90, 93, 99, 103, 107, 116, 117, 125, 132, 133, 142, 144, 146, 147, 150, 160, 164, 166, 172, 184, 195, 201, 205, 207, 215, 226, 228, 232, 250, 251, 255, 256] : List ℕ) := by
        decide +kernel
      exact hno j (hsub j hj)
    exact (hC a p k R halarge ha128 hp hpR hR hp5 hpk hk19 he hh hlo).trans (le_max_right _ _)
  have ha0 : a ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) halarge).ne'
  let b := a.factorization 2
  have hlo : 7 ≤ b := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp ha128
  have hhi : b < 33 := Nat.lt_of_not_ge (fun h =>
    hh ((Nat.prime_two.pow_dvd_iff_le_factorization ha0).mpr h))
  have hd : 2^b ∣ a := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mpr le_rfl
  have hnd : ¬ 2^(b+1) ∣ a := by
    intro hd'
    have h : b+1 ≤ b := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp hd'
    omega
  obtain ⟨t,ht⟩ := hd
  have htOdd : t % 2 = 1 := by
    by_contra h
    have hrep : t = 2*(t/2) := by omega
    apply hnd
    refine ⟨t/2, ?_⟩
    calc
      a = 2^b*(2*(t/2)) := ht.trans (congrArg (fun x : ℕ => 2^b*x) hrep)
      _ = _ := by rw [pow_succ, mul_assoc]
  have hphase : a % 2^(b+1) = 2^b := by
    rw [pow_succ, ht, Nat.mul_mod_mul_left, htOdd, mul_one]
  have hvalid : b ∈ List.range' 7 26 := by
    rw [List.mem_range']
    exact ⟨b-7, by omega, by omega⟩
  have hcover : ∀ j ∈ List.range' 7 26,
      j ∈ ([20,24] : List ℕ) ∨ j ∈ ([7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 36, 38, 39, 40, 42, 43, 48, 52, 55, 58, 61, 62, 63, 64, 65, 66, 73, 75, 77, 81, 83, 86, 88, 90, 93, 99, 103, 107, 116, 117, 125, 132, 133, 142, 144, 146, 147, 150, 160, 164, 166, 172, 184, 195, 201, 205, 207, 215, 226, 228, 232, 250, 251, 255, 256] : List ℕ) := by decide +kernel
  rcases hcover b hvalid with hl | hcert
  · exact (hB a p k R halarge ha128 hp hpR hR hp5 hpk hk19 he ⟨b,hl,hphase⟩).trans (le_max_left _ _)
  · exact (hno b hcert hphase).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H2_R1_H1_R1
