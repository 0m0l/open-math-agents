import OMAReductions.R_oeis_a144743_R1
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Three finite cases of OEIS A144743

For each of the indices 7, 8, and 9, the original A130282 square equation has no
integer solution in the prescribed interval. The Vieta argument from the parent
reduction reduces the interval to the short range. Selected prime divisors of
`a(n)^2 - 1` force a putative square root to be congruent to 1 or -1 at each
prime. For index 9, the thirteen selected primes give 8192 sign patterns. Of
these, nine residues lie in the required interval and all fail divisibility by
`a(9)^2 - 1`. Lucas certificates verify primality inside Lean.

The two remaining hypotheses concern index 10 and the tail starting at 11.
-/

namespace OMA.R_oeis_a144743_R1_H2_R1

namespace PrimeCertificates

private theorem prime_mem_product {q : ℕ} (hq : q.Prime) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (hd : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons p ps ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp p (by simp))).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun r hr => hp r (List.mem_cons_of_mem _ hr)) h)

/-- Lucas's test with modular exponentiation by repeated squaring. The recursion
uses at most one step per binary digit of the exponent. -/
theorem pratt (p a fuel : ℕ) (ps : List ℕ) (hp : ∀ q ∈ ps, q.Prime)
    (hprod : p-1 = ps.prod) (hsize : p-1 < 2^fuel) :
    let powMod : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun _ prev e =>
      if e = 0 then 1 else
        let t := prev (e/2)
        (t*t * (if e%2 = 0 then 1 else a)) % p)
    (Nat.cast (powMod fuel (p-1)) : ZMod p) = 1 →
    ps.all (fun q => decide ((Nat.cast (powMod fuel ((p-1)/q)) : ZMod p) ≠ 1)) = true →
    p.Prime := by
  intro powMod hpow hsmall
  have cast_powMod (k e : ℕ) (h : e < 2^k) : (Nat.cast (powMod k e) : ZMod p) = (a : ZMod p)^e := by
    induction k generalizing e with
    | zero =>
      have : e = 0 := by simpa using h
      subst e
      simp [powMod]
    | succ k ih =>
      by_cases he : e = 0
      · subst e
        simp [powMod]
      have h' : e/2 < 2^k := by rw [pow_succ] at h; omega
      have hh := ih (e/2) h'
      have hdecomp := Nat.mod_add_div e 2
      change (((if e = 0 then 1 else
        (powMod k (e/2) * powMod k (e/2) * (if e%2 = 0 then 1 else a)) % p : ℕ) : ZMod p)) = _
      rw [if_neg he, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hh, ← pow_add]
      by_cases hbit : e%2 = 0
      · simp only [if_pos hbit, Nat.cast_one, mul_one]
        congr 1
        omega
      · simp only [if_neg hbit, ← pow_succ]
        congr 1
        omega
  rw [cast_powMod _ _ hsize] at hpow
  apply lucas_primality p a hpow
  intro q hq hd
  rw [hprod] at hd
  have hqsmall := of_decide_eq_true (List.all_eq_true.mp hsmall q (prime_mem_product hq ps hp hd))
  rwa [cast_powMod _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hsize)] at hqsmall

end PrimeCertificates

namespace PrimeCertificates

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_607 : Nat.Prime 607 := by norm_num
private theorem prime_821 : Nat.Prime 821 := by norm_num
private theorem prime_857 : Nat.Prime 857 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_1193 : Nat.Prime 1193 := by
  apply pratt 1193 3 11 [2, 2, 2, 149] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_149
private theorem prime_1459 : Nat.Prime 1459 := by
  apply pratt 1459 3 11 [2, 3, 3, 3, 3, 3, 3] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_3
  exact prime_3
  exact prime_3
  exact prime_3
  exact prime_3
private theorem prime_1553 : Nat.Prime 1553 := by
  apply pratt 1553 3 11 [2, 2, 2, 2, 97] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_97
private theorem prime_1567 : Nat.Prime 1567 := by
  apply pratt 1567 3 11 [2, 3, 3, 3, 29] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_3
  exact prime_3
  exact prime_29
private theorem prime_1583 : Nat.Prime 1583 := by
  apply pratt 1583 5 11 [2, 7, 113] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  exact prime_2
  exact prime_7
  exact prime_113
private theorem prime_1697 : Nat.Prime 1697 := by
  apply pratt 1697 3 11 [2, 2, 2, 2, 2, 53] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_53
private theorem prime_1877 : Nat.Prime 1877 := by
  apply pratt 1877 2 11 [2, 2, 7, 67] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_7
  exact prime_67
private theorem prime_2003 : Nat.Prime 2003 := by
  apply pratt 2003 5 11 [2, 7, 11, 13] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_7
  exact prime_11
  exact prime_13
private theorem prime_2069 : Nat.Prime 2069 := by
  apply pratt 2069 2 12 [2, 2, 11, 47] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_11
  exact prime_47
private theorem prime_2113 : Nat.Prime 2113 := by
  apply pratt 2113 5 12 [2, 2, 2, 2, 2, 2, 3, 11] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_11
private theorem prime_2129 : Nat.Prime 2129 := by
  apply pratt 2129 3 12 [2, 2, 2, 2, 7, 19] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_7
  exact prime_19
private theorem prime_2393 : Nat.Prime 2393 := by
  apply pratt 2393 3 12 [2, 2, 2, 13, 23] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_13
  exact prime_23
private theorem prime_2399 : Nat.Prime 2399 := by
  apply pratt 2399 11 12 [2, 11, 109] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  exact prime_2
  exact prime_11
  exact prime_109
private theorem prime_2617 : Nat.Prime 2617 := by
  apply pratt 2617 5 12 [2, 2, 2, 3, 109] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_109
private theorem prime_2971 : Nat.Prime 2971 := by
  apply pratt 2971 10 12 [2, 3, 3, 3, 5, 11] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_3
  exact prime_3
  exact prime_5
  exact prime_11
private theorem prime_3221 : Nat.Prime 3221 := by
  apply pratt 3221 10 12 [2, 2, 5, 7, 23] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_5
  exact prime_7
  exact prime_23
private theorem prime_3257 : Nat.Prime 3257 := by
  apply pratt 3257 3 12 [2, 2, 2, 11, 37] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_11
  exact prime_37
private theorem prime_3557 : Nat.Prime 3557 := by
  apply pratt 3557 2 12 [2, 2, 7, 127] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_7
  exact prime_127
private theorem prime_3673 : Nat.Prime 3673 := by
  apply pratt 3673 5 12 [2, 2, 2, 3, 3, 3, 17] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_3
  exact prime_3
  exact prime_17
private theorem prime_4391 : Nat.Prime 4391 := by
  apply pratt 4391 14 13 [2, 5, 439] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  exact prime_2
  exact prime_5
  exact prime_439
private theorem prime_4787 : Nat.Prime 4787 := by
  apply pratt 4787 2 13 [2, 2393] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  exact prime_2
  exact prime_2393
private theorem prime_4799 : Nat.Prime 4799 := by
  apply pratt 4799 7 13 [2, 2399] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  exact prime_2
  exact prime_2399
private theorem prime_5701 : Nat.Prime 5701 := by
  apply pratt 5701 2 13 [2, 2, 3, 5, 5, 19] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_5
  exact prime_5
  exact prime_19
private theorem prime_6053 : Nat.Prime 6053 := by
  apply pratt 6053 2 13 [2, 2, 17, 89] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_17
  exact prime_89
private theorem prime_6101 : Nat.Prime 6101 := by
  apply pratt 6101 2 13 [2, 2, 5, 5, 61] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_5
  exact prime_5
  exact prime_61
private theorem prime_8849 : Nat.Prime 8849 := by
  apply pratt 8849 3 14 [2, 2, 2, 2, 7, 79] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_7
  exact prime_79
private theorem prime_9011 : Nat.Prime 9011 := by
  apply pratt 9011 2 14 [2, 5, 17, 53] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_5
  exact prime_17
  exact prime_53
private theorem prime_9319 : Nat.Prime 9319 := by
  apply pratt 9319 3 14 [2, 3, 1553] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_1553
private theorem prime_9941 : Nat.Prime 9941 := by
  apply pratt 9941 2 14 [2, 2, 5, 7, 71] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_5
  exact prime_7
  exact prime_71
private theorem prime_14081 : Nat.Prime 14081 := by
  apply pratt 14081 3 14 [2, 2, 2, 2, 2, 2, 2, 2, 5, 11] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_5
  exact prime_11
private theorem prime_15859 : Nat.Prime 15859 := by
  apply pratt 15859 2 14 [2, 3, 3, 881] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_3
  exact prime_881
private theorem prime_15901 : Nat.Prime 15901 := by
  apply pratt 15901 10 14 [2, 2, 3, 5, 5, 53] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_5
  exact prime_5
  exact prime_53
private theorem prime_17509 : Nat.Prime 17509 := by
  apply pratt 17509 2 15 [2, 2, 3, 1459] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_1459
private theorem prime_19559 : Nat.Prime 19559 := by
  apply pratt 19559 13 15 [2, 7, 11, 127] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_7
  exact prime_11
  exact prime_127
private theorem prime_30047 : Nat.Prime 30047 := by
  apply pratt 30047 5 15 [2, 83, 181] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  exact prime_2
  exact prime_83
  exact prime_181
private theorem prime_33941 : Nat.Prime 33941 := by
  apply pratt 33941 2 16 [2, 2, 5, 1697] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_5
  exact prime_1697
private theorem prime_39119 : Nat.Prime 39119 := by
  apply pratt 39119 11 16 [2, 19559] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  exact prime_2
  exact prime_19559
private theorem prime_42197 : Nat.Prime 42197 := by
  apply pratt 42197 2 16 [2, 2, 7, 11, 137] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_7
  exact prime_11
  exact prime_137
private theorem prime_65563 : Nat.Prime 65563 := by
  apply pratt 65563 3 17 [2, 3, 7, 7, 223] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_7
  exact prime_7
  exact prime_223
private theorem prime_66809 : Nat.Prime 66809 := by
  apply pratt 66809 6 17 [2, 2, 2, 7, 1193] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_7
  exact prime_1193
private theorem prime_67187 : Nat.Prime 67187 := by
  apply pratt 67187 2 17 [2, 7, 4799] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  exact prime_2
  exact prime_7
  exact prime_4799
private theorem prime_67883 : Nat.Prime 67883 := by
  apply pratt 67883 2 17 [2, 33941] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  exact prime_2
  exact prime_33941
private theorem prime_109819 : Nat.Prime 109819 := by
  apply pratt 109819 3 17 [2, 3, 3, 6101] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_3
  exact prime_6101
private theorem prime_114167 : Nat.Prime 114167 := by
  apply pratt 114167 5 17 [2, 13, 4391] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  exact prime_2
  exact prime_13
  exact prime_4391
private theorem prime_114889 : Nat.Prime 114889 := by
  apply pratt 114889 13 17 [2, 2, 2, 3, 4787] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_4787
private theorem prime_122399 : Nat.Prime 122399 := by
  apply pratt 122399 7 17 [2, 19, 3221] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  exact prime_2
  exact prime_19
  exact prime_3221
private theorem prime_149119 : Nat.Prime 149119 := by
  apply pratt 149119 15 18 [2, 3, 29, 857] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_29
  exact prime_857
private theorem prime_177347 : Nat.Prime 177347 := by
  apply pratt 177347 2 18 [2, 13, 19, 359] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_13
  exact prime_19
  exact prime_359
private theorem prime_203857 : Nat.Prime 203857 := by
  apply pratt 203857 5 18 [2, 2, 2, 2, 3, 31, 137] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_31
  exact prime_137
private theorem prime_214141 : Nat.Prime 214141 := by
  apply pratt 214141 6 18 [2, 2, 3, 5, 43, 83] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_5
  exact prime_43
  exact prime_83
private theorem prime_245897 : Nat.Prime 245897 := by
  apply pratt 245897 3 18 [2, 2, 2, 7, 4391] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_7
  exact prime_4391
private theorem prime_262253 : Nat.Prime 262253 := by
  apply pratt 262253 2 19 [2, 2, 65563] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_65563
private theorem prime_311981 : Nat.Prime 311981 := by
  apply pratt 311981 2 19 [2, 2, 5, 19, 821] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_5
  exact prime_19
  exact prime_821
private theorem prime_417523 : Nat.Prime 417523 := by
  apply pratt 417523 2 19 [2, 3, 7, 9941] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_7
  exact prime_9941
private theorem prime_421079 : Nat.Prime 421079 := by
  apply pratt 421079 7 19 [2, 7, 19, 1583] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_7
  exact prime_19
  exact prime_1583
private theorem prime_582317 : Nat.Prime 582317 := by
  apply pratt 582317 2 20 [2, 2, 7, 7, 2971] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_7
  exact prime_7
  exact prime_2971
private theorem prime_781681 : Nat.Prime 781681 := by
  apply pratt 781681 7 20 [2, 2, 2, 2, 3, 5, 3257] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_5
  exact prime_3257
private theorem prime_801709 : Nat.Prime 801709 := by
  apply pratt 801709 2 20 [2, 2, 3, 66809] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_66809
private theorem prime_842159 : Nat.Prime 842159 := by
  apply pratt 842159 13 20 [2, 421079] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  exact prime_2
  exact prime_421079
private theorem prime_1395593 : Nat.Prime 1395593 := by
  apply pratt 1395593 3 21 [2, 2, 2, 11, 15859] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_11
  exact prime_15859
private theorem prime_2042189 : Nat.Prime 2042189 := by
  apply pratt 2042189 2 21 [2, 2, 139, 3673] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_139
  exact prime_3673
private theorem prime_3694511 : Nat.Prime 3694511 := by
  apply pratt 3694511 7 22 [2, 5, 41, 9011] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_5
  exact prime_41
  exact prime_9011
private theorem prime_7738663 : Nat.Prime 7738663 := by
  apply pratt 7738663 3 23 [2, 3, 19, 67883] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_19
  exact prime_67883
private theorem prime_7932203 : Nat.Prime 7932203 := by
  apply pratt 7932203 2 23 [2, 1877, 2113] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  exact prime_2
  exact prime_1877
  exact prime_2113
private theorem prime_9406181 : Nat.Prime 9406181 := by
  apply pratt 9406181 2 24 [2, 2, 5, 7, 67187] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_5
  exact prime_7
  exact prime_67187
private theorem prime_26372771 : Nat.Prime 26372771 := by
  apply pratt 26372771 6 25 [2, 5, 283, 9319] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_5
  exact prime_283
  exact prime_9319
private theorem prime_38359933 : Nat.Prime 38359933 := by
  apply pratt 38359933 5 26 [2, 2, 3, 13, 245897] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_13
  exact prime_245897
private theorem prime_43053379 : Nat.Prime 43053379 := by
  apply pratt 43053379 2 26 [2, 3, 23, 311981] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_23
  exact prime_311981
private theorem prime_86103517 : Nat.Prime 86103517 := by
  apply pratt 86103517 5 27 [2, 2, 3, 19, 241, 1567] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_19
  exact prime_241
  exact prime_1567
private theorem prime_92690107 : Nat.Prime 92690107 := by
  apply pratt 92690107 3 27 [2, 3, 37, 417523] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_37
  exact prime_417523
private theorem prime_444203369 : Nat.Prime 444203369 := by
  apply pratt 444203369 3 29 [2, 2, 2, 7, 7932203] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_7
  exact prime_7932203
private theorem prime_5296612679 : Nat.Prime 5296612679 := by
  apply pratt 5296612679 7 33 [2, 7, 37, 89, 114889] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_7
  exact prime_37
  exact prime_89
  exact prime_114889
private theorem prime_12100152803 : Nat.Prime 12100152803 := by
  apply pratt 12100152803 2 34 [2, 281, 3557, 6053] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_281
  exact prime_3557
  exact prime_6053
private theorem prime_13402316861 : Nat.Prime 13402316861 := by
  apply pratt 13402316861 2 34 [2, 2, 5, 17, 37, 67, 15901] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_5
  exact prime_17
  exact prime_37
  exact prime_67
  exact prime_15901
private theorem prime_39335484547 : Nat.Prime 39335484547 := by
  apply pratt 39335484547 2 36 [2, 3, 3, 3, 3, 3, 2069, 39119] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_3
  exact prime_3
  exact prime_3
  exact prime_3
  exact prime_2069
  exact prime_39119
private theorem prime_66630505351 : Nat.Prime 66630505351 := by
  apply pratt 66630505351 7 36 [2, 3, 5, 5, 444203369] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_5
  exact prime_5
  exact prime_444203369
private theorem prime_406011889873 : Nat.Prime 406011889873 := by
  apply pratt 406011889873 5 39 [2, 2, 2, 2, 3, 3, 23, 139, 337, 2617] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_3
  exact prime_23
  exact prime_139
  exact prime_337
  exact prime_2617
private theorem prime_37871561787991 : Nat.Prime 37871561787991 := by
  apply pratt 37871561787991 3 46 [2, 3, 5, 7, 214141, 842159] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_5
  exact prime_7
  exact prime_214141
  exact prime_842159
private theorem prime_53967411600593 : Nat.Prime 53967411600593 := by
  apply pratt 53967411600593 3 46 [2, 2, 2, 2, 7, 2003, 5701, 42197] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_7
  exact prime_2003
  exact prime_5701
  exact prime_42197
private theorem prime_2330508247871021 : Nat.Prime 2330508247871021 := by
  apply pratt 2330508247871021 2 52 [2, 2, 5, 7, 41, 406011889873] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_5
  exact prime_7
  exact prime_41
  exact prime_406011889873
private theorem prime_2853152927049569 : Nat.Prime 2853152927049569 := by
  apply pratt 2853152927049569 3 52 [2, 2, 2, 2, 2, 11, 11, 11, 13, 8849, 582317] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_11
  exact prime_11
  exact prime_11
  exact prime_13
  exact prime_8849
  exact prime_582317
private theorem prime_1982026570894597099 : Nat.Prime 1982026570894597099 := by
  apply pratt 1982026570894597099 2 61 [2, 3, 3, 14081, 203857, 38359933] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_3
  exact prime_14081
  exact prime_203857
  exact prime_38359933
private theorem prime_2944453820715155209 : Nat.Prime 2944453820715155209 := by
  apply pratt 2944453820715155209 11 62 [2, 2, 2, 3, 43, 2853152927049569] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_43
  exact prime_2853152927049569
private theorem prime_8334925700605665209 : Nat.Prime 8334925700605665209 := by
  apply pratt 8334925700605665209 3 63 [2, 2, 2, 86103517, 12100152803] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_86103517
  exact prime_12100152803
private theorem prime_180680260792773944177 : Nat.Prime 180680260792773944177 := by
  apply pratt 180680260792773944177 3 68 [2, 2, 2, 2, 13, 13, 353, 2042189, 92690107] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_13
  exact prime_13
  exact prime_353
  exact prime_2042189
  exact prime_92690107
private theorem prime_180681819214178541599 : Nat.Prime 180681819214178541599 := by
  apply pratt 180681819214178541599 7 68 [2, 269, 431, 2129, 262253, 1395593] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_269
  exact prime_431
  exact prime_2129
  exact prime_262253
  exact prime_1395593
private theorem prime_226874977930243894351 : Nat.Prime 226874977930243894351 := by
  apply pratt 226874977930243894351 3 68 [2, 3, 5, 5, 11, 59, 2330508247871021] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_5
  exact prime_5
  exact prime_11
  exact prime_59
  exact prime_2330508247871021
private theorem prime_425980969986960726901 : Nat.Prime 425980969986960726901 := by
  apply pratt 425980969986960726901 2 69 [2, 2, 3, 5, 5, 83, 317, 53967411600593] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_5
  exact prime_5
  exact prime_83
  exact prime_317
  exact prime_53967411600593
private theorem prime_1290624710261367824066551 : Nat.Prime 1290624710261367824066551 := by
  apply pratt 1290624710261367824066551 3 81 [2, 3, 5, 5, 43, 157, 17509, 7738663, 9406181] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_3
  exact prime_5
  exact prime_5
  exact prime_43
  exact prime_157
  exact prime_17509
  exact prime_7738663
  exact prime_9406181
private theorem prime_2650775168739706021219187991203 : Nat.Prime 2650775168739706021219187991203 := by
  apply pratt 2650775168739706021219187991203 2 102 [2, 17, 39335484547, 1982026570894597099] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_17
  exact prime_39335484547
  exact prime_1982026570894597099
private theorem prime_1881468309755833189193873571554224729 : Nat.Prime 1881468309755833189193873571554224729 := by
  apply pratt 1881468309755833189193873571554224729 11 121 [2, 2, 2, 3, 3, 114167, 177347, 1290624710261367824066551] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_2
  exact prime_2
  exact prime_3
  exact prime_3
  exact prime_114167
  exact prime_177347
  exact prime_1290624710261367824066551
private theorem prime_148005192766346415911891512853517836122463 : Nat.Prime 148005192766346415911891512853517836122463 := by
  apply pratt 148005192766346415911891512853517836122463 5 137 [2, 59, 2944453820715155209, 425980969986960726901] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exact prime_2
  exact prime_59
  exact prime_2944453820715155209
  exact prime_425980969986960726901

theorem prime_of_mem (p : ℕ) (hp : p ∈ ([
  148005192766346415911891512853517836122463,
  1881468309755833189193873571554224729,
  2650775168739706021219187991203,
  226874977930243894351,
  180681819214178541599,
  180680260792773944177,
  8334925700605665209,
  37871561787991,
  66630505351,
  13402316861,
  5296612679,
  43053379,
  26372771
] : List ℕ)) : p.Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact prime_148005192766346415911891512853517836122463
  exact prime_1881468309755833189193873571554224729
  exact prime_2650775168739706021219187991203
  exact prime_226874977930243894351
  exact prime_180681819214178541599
  exact prime_180680260792773944177
  exact prime_8334925700605665209
  exact prime_37871561787991
  exact prime_66630505351
  exact prime_13402316861
  exact prime_5296612679
  exact prime_43053379
  exact prime_26372771

end PrimeCertificates

namespace PellChecks
open PrimeCertificates

/-- A factor p need not be coprime to the others here; it suffices that its
weight carries any congruence modulo p to one modulo the target M. -/
private theorem weightedMem (M x : ℕ) (rows : List (ℕ × ℕ))
    (weights : ∀ t ∈ rows, M ∣ t.2*t.1)
    (signs : ∀ t ∈ rows, x ≡ 1 [MOD t.1] ∨ x ≡ t.1-1 [MOD t.1]) :
    ((rows.map Prod.snd).sum*x)%M ∈ rows.foldr (fun t (zs : List ℕ) =>
      zs.flatMap fun z => [(t.2+z)%M, (t.2*(t.1-1)+z)%M]) [0] := by
  induction rows with
  | nil => simp
  | cons t ts ih =>
    rcases t with ⟨p,w⟩
    have hm := ih (fun t ht => weights t (List.mem_cons_of_mem _ ht))
      (fun t ht => signs t (List.mem_cons_of_mem _ ht))
    let z := (ts.map Prod.snd).sum*x
    have rest : z ≡ z%M [MOD M] := (Nat.mod_modEq z M).symm
    simp only [List.foldr_cons, List.mem_flatMap, List.map_cons, List.sum_cons, Nat.add_mul]
    refine ⟨z%M,hm,?_⟩
    have scaled (s : ℕ) (hs : x ≡ s [MOD p]) :
        w*x+z ≡ w*s+z%M [MOD M] :=
      (Nat.ModEq.of_dvd (weights (p,w) List.mem_cons_self) (hs.mul_left' w)).add rest
    rcases signs (p,w) List.mem_cons_self with h | h
    · have e : (w*x+z)%M = (w*1+z%M)%M := scaled 1 h
      exact List.mem_cons.mpr (Or.inl (by simpa only [Nat.mul_one] using e))
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (scaled (p-1) h))

namespace N7
set_option maxHeartbeats 5000000 in
/-- No nontrivial square can occur in the selected short Pell interval. -/
theorem exclude (c x : ℕ) (hc : 2 ≤ c) (hb : 2*c^2 ≤ 32645356640144805339284259388335434039861)
    (hs : x*x = (32645356640144805339284259388335434039861*32645356640144805339284259388335434039861-1)*(c*c-1)+1) : False := by
  let A : ℕ := 32645356640144805339284259388335434039861
  let upper : ℕ := 4170778521962994152703389186232441233731352893134108059769683
  change 2*c^2 ≤ A at hb
  change x*x = (A*A-1)*(c*c-1)+1 at hs
  have hlow : A < x := by
    have hcc : 4 ≤ c*c := Nat.mul_self_le_mul_self hc
    have hmul := Nat.mul_le_mul_left (A*A-1) (show 3 ≤ c*c-1 by omega)
    have hA : A*A < (A*A-1)*3+1 := by decide +kernel
    by_contra! h
    have hsq := Nat.mul_self_le_mul_self h
    omega
  have hhigh : x ≤ upper := by
    have hcc : c*c ≤ A/2 := by rw [pow_two] at hb; omega
    have hmul := Nat.mul_le_mul_left (A*A-1) (Nat.sub_le_sub_right hcc 1)
    have hA : (A*A-1)*(A/2-1)+1 < (upper+1)*(upper+1) := by decide +kernel
    by_contra! h
    have hsq := Nat.mul_self_le_mul_self (show upper+1 ≤ x by omega)
    omega
  have factors : (x-1)*(x+1) = (A*A-1)*(c*c-1) := by
    have hx := Nat.sub_add_cancel (show 1 ≤ x by omega)
    nlinarith only [hx, hs, congrArg (fun z : ℕ => z*x) hx]
  let moduli : List ℕ := [180680260792773944177,13402316861,3694511,149119,122399,109819,30047,607,431]
  have data : ∀ p ∈ moduli, p.Prime ∧ p ∣ A*A-1 := by
    intro p hp
    simp only [moduli, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exact ⟨prime_180680260792773944177, by decide +kernel⟩
    exact ⟨prime_13402316861, by decide +kernel⟩
    exact ⟨prime_3694511, by decide +kernel⟩
    exact ⟨prime_149119, by decide +kernel⟩
    exact ⟨prime_122399, by decide +kernel⟩
    exact ⟨prime_109819, by decide +kernel⟩
    exact ⟨prime_30047, by decide +kernel⟩
    exact ⟨prime_607, by decide +kernel⟩
    exact ⟨prime_431, by decide +kernel⟩
  have signs (p : ℕ) (hp : p ∈ moduli) : x ≡ 1 [MOD p] ∨ x ≡ p-1 [MOD p] := by
    obtain ⟨prime, div⟩ := data p hp
    have d : p ∣ (x-1)*(x+1) := factors ▸ dvd_mul_of_dvd_left div _
    rcases prime.dvd_mul.mp d with d | d
    · exact Or.inl ((Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mpr d).symm
    · right
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel prime.one_le]
      exact d.modEq_zero_nat.trans (dvd_refl p).zero_modEq_nat
  let modulus : ℕ := 140962297437800426593886422521247714705996718462675699227769887
  let rows : List (ℕ × ℕ) := [
    (180680260792773944177,983061925235746334853603075892432100502665475458938180483860),
    (13402316861,87514102971837419559994906059013587327616051027556003329802000),
    (3694511,56397380241670246038419680333271278874549198921847382231435427),
    (149119,12333338438904379494031184186017334704290795846153272539547031),
    (122399,94923450695804904951412189670412343149963378179961594109841399),
    (109819,52254847783105431361031481445287194981570824799128818470050830),
    (30047,120446834107168374625468100369771152772714738569931637167562954),
    (607,133763234471454770540491893529223531582626210600496215412183616),
    (431,5232939116020433469842651416102003330153010430168935470172432)]
  have hw : rows.all (fun t => decide (modulus ∣ t.2*t.1)) = true := by decide +kernel
  have hsum : (rows.map Prod.snd).sum ≡ 1 [MOD modulus] := by decide +kernel
  have hm := weightedMem modulus x rows
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp hw t ht))
    (fun t ht => signs t.1 (show t.1 ∈ rows.map Prod.fst from List.mem_map.mpr ⟨t,ht,rfl⟩))
  have hxm : x < modulus := lt_of_le_of_lt hhigh (by decide +kernel)
  have hx : ((rows.map Prod.snd).sum*x)%modulus = x := by
    calc
      _ = (1*x)%modulus := hsum.mul_right x
      _ = x := by rw [one_mul, Nat.mod_eq_of_lt hxm]
  rw [hx] at hm
  have checked : (rows.foldr (fun t (zs : List ℕ) =>
      zs.flatMap fun z => [(t.2+z)%modulus, (t.2*(t.1-1)+z)%modulus]) [0]).all (fun y =>
      decide (y ≤ A ∨ upper < y ∨ (y*y-1)%(A*A-1) ≠ 0)) = true := by decide +kernel
  have hexcl := ((of_decide_eq_true (List.all_eq_true.mp checked x hm)).resolve_left
    (Nat.not_le_of_lt hlow)).resolve_left (Nat.not_lt_of_ge hhigh)
  exact hexcl (by simp [hs])
end N7

namespace N8
set_option maxHeartbeats 5000000 in
/-- No nontrivial square can occur in the selected short Pell interval. -/
theorem exclude (c x : ℕ) (hc : 2 ≤ c) (hb : 2*c^2 ≤ 1065719310162246533488642668727242229836148490441005113524301742665845135502859459)
    (hs : x*x = (1065719310162246533488642668727242229836148490441005113524301742665845135502859459*1065719310162246533488642668727242229836148490441005113524301742665845135502859459-1)*(c*c-1)+1) : False := by
  let A : ℕ := 1065719310162246533488642668727242229836148490441005113524301742665845135502859459
  let upper : ℕ := 24600801381197049363151213918438058140518471381238871396753288670828672192467503525381300005973545847228768176418241116833
  change 2*c^2 ≤ A at hb
  change x*x = (A*A-1)*(c*c-1)+1 at hs
  have hlow : A < x := by
    have hcc : 4 ≤ c*c := Nat.mul_self_le_mul_self hc
    have hmul := Nat.mul_le_mul_left (A*A-1) (show 3 ≤ c*c-1 by omega)
    have hA : A*A < (A*A-1)*3+1 := by decide +kernel
    by_contra! h
    have hsq := Nat.mul_self_le_mul_self h
    omega
  have hhigh : x ≤ upper := by
    have hcc : c*c ≤ A/2 := by rw [pow_two] at hb; omega
    have hmul := Nat.mul_le_mul_left (A*A-1) (Nat.sub_le_sub_right hcc 1)
    have hA : (A*A-1)*(A/2-1)+1 < (upper+1)*(upper+1) := by decide +kernel
    by_contra! h
    have hsq := Nat.mul_self_le_mul_self (show upper+1 ≤ x by omega)
    omega
  have factors : (x-1)*(x+1) = (A*A-1)*(c*c-1) := by
    have hx := Nat.sub_add_cancel (show 1 ≤ x by omega)
    nlinarith only [hx, hs, congrArg (fun z : ℕ => z*x) hx]
  let moduli : List ℕ := [180681819214178541599,180680260792773944177,8334925700605665209,37871561787991,66630505351,13402316861,3694511,801709,781681,149119,122399]
  have data : ∀ p ∈ moduli, p.Prime ∧ p ∣ A*A-1 := by
    intro p hp
    simp only [moduli, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exact ⟨prime_180681819214178541599, by decide +kernel⟩
    exact ⟨prime_180680260792773944177, by decide +kernel⟩
    exact ⟨prime_8334925700605665209, by decide +kernel⟩
    exact ⟨prime_37871561787991, by decide +kernel⟩
    exact ⟨prime_66630505351, by decide +kernel⟩
    exact ⟨prime_13402316861, by decide +kernel⟩
    exact ⟨prime_3694511, by decide +kernel⟩
    exact ⟨prime_801709, by decide +kernel⟩
    exact ⟨prime_781681, by decide +kernel⟩
    exact ⟨prime_149119, by decide +kernel⟩
    exact ⟨prime_122399, by decide +kernel⟩
  have signs (p : ℕ) (hp : p ∈ moduli) : x ≡ 1 [MOD p] ∨ x ≡ p-1 [MOD p] := by
    obtain ⟨prime, div⟩ := data p hp
    have d : p ∣ (x-1)*(x+1) := factors ▸ dvd_mul_of_dvd_left div _
    rcases prime.dvd_mul.mp d with d | d
    · exact Or.inl ((Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mpr d).symm
    · right
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel prime.one_le]
      exact d.modEq_zero_nat.trans (dvd_refl p).zero_modEq_nat
  let modulus : ℕ := 388872499212857072802981602957080828885639977562516423919917053110886287828611520768906270399480781383466939250949261964673
  let rows : List (ℕ × ℕ) := [
    (180681819214178541599,67369588333139348249661520187330264727717186103817246976675360480383403288720476805607931208844084964977384398970045870421),
    (180680260792773944177,177477705845228413689343929358542590757130823965659561476973716398933490208241938091885938920625358542813158233207521822130),
    (8334925700605665209,131292151356036318150167299884353232123510955354248669312337462186792668996908989339291506261687612116812485130714693506811),
    (37871561787991,45459380266246414514946930327284150127241594665455226070250571091328904585270490722356406805971147265683068932931804328486),
    (66630505351,348794720706371964668901691180066218618324060731011133271272428321090465348428253316799020359577718378287544421186571276261),
    (13402316861,296630354490657216934947982086553732970399405656865480072953575027494478281033033109764769250498485683124961880861368674475),
    (3694511,292040009103649969583063684893551472046548445200500758134901777246745297885433446839055719638693240741509240572812889699421),
    (801709,217919432083663612837139085126051709325695110619385124454949731906491832772470610549220455663880450001917684425889534761796),
    (781681,378976082865470650785215131688589962497660691800612093098214964998811335355960184760156086581456713785480922164031281780604),
    (149119,183276170338317686388679826553448190063524954050749094837624786195140044585832909821275174080268170492224709732205246352760),
    (122399,193999399888360841015822536456713450056086637226794155813347944812105805663368791258024613625381706327970475612884613714874)]
  have hw : rows.all (fun t => decide (modulus ∣ t.2*t.1)) = true := by decide +kernel
  have hsum : (rows.map Prod.snd).sum ≡ 1 [MOD modulus] := by decide +kernel
  have hm := weightedMem modulus x rows
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp hw t ht))
    (fun t ht => signs t.1 (show t.1 ∈ rows.map Prod.fst from List.mem_map.mpr ⟨t,ht,rfl⟩))
  have hxm : x < modulus := lt_of_le_of_lt hhigh (by decide +kernel)
  have hx : ((rows.map Prod.snd).sum*x)%modulus = x := by
    calc
      _ = (1*x)%modulus := hsum.mul_right x
      _ = x := by rw [one_mul, Nat.mod_eq_of_lt hxm]
  rw [hx] at hm
  have checked : (rows.foldr (fun t (zs : List ℕ) =>
      zs.flatMap fun z => [(t.2+z)%modulus, (t.2*(t.1-1)+z)%modulus]) [0]).all (fun y =>
      decide (y ≤ A ∨ upper < y ∨ (y*y-1)%(A*A-1) ≠ 0)) = true := by decide +kernel
  have hexcl := ((of_decide_eq_true (List.all_eq_true.mp checked x hm)).resolve_left
    (Nat.not_le_of_lt hlow)).resolve_left (Nat.not_lt_of_ge hhigh)
  exact hexcl (by simp [hs])
end N8

end PellChecks

namespace PellChecks



set_option maxHeartbeats 5000000 in
/-- No nontrivial square can occur in the ninth short Pell interval. -/
theorem short9 (c x : ℕ) (hc : 2 ≤ c) (hb : 2*c^2 ≤ 1135757648052694627465140253134191581760179971165749023345345347544046710910774046112665696145162003908175890011456874622305117973922885618274687314786430002913221)
    (hs : x*x = (1135757648052694627465140253134191581760179971165749023345345347544046710910774046112665696145162003908175890011456874622305117973922885618274687314786430002913221*1135757648052694627465140253134191581760179971165749023345345347544046710910774046112665696145162003908175890011456874622305117973922885618274687314786430002913221-1)*(c*c-1)+1) : False := by
  let A9 : ℕ := 1135757648052694627465140253134191581760179971165749023345345347544046710910774046112665696145162003908175890011456874622305117973922885618274687314786430002913221
  let upper9 : ℕ := 855881239862475771072883843509307832009257932522489540913749204935715257149273142890732222418705163268009753377785429564623457202500363764538622172089930377885296151019429286337791114765832519266897786833653606024134025511034518991025425087401
  change 2*c^2 ≤ A9 at hb
  change x*x = (A9*A9-1)*(c*c-1)+1 at hs
  have hlow : A9 < x := by
    have hcc : 4 ≤ c*c := Nat.mul_self_le_mul_self hc
    have hmul := Nat.mul_le_mul_left (A9*A9-1) (show 3 ≤ c*c-1 by omega)
    have hA : A9*A9 < (A9*A9-1)*3+1 := by decide +kernel
    by_contra! h
    have hsq := Nat.mul_self_le_mul_self h
    omega
  have hhigh : x ≤ upper9 := by
    have hcc : c*c ≤ A9/2 := by rw [pow_two] at hb; omega
    have hmul := Nat.mul_le_mul_left (A9*A9-1) (Nat.sub_le_sub_right hcc 1)
    have hA : (A9*A9-1)*(A9/2-1)+1 < (upper9+1)*(upper9+1) := by decide +kernel
    by_contra! h
    have hsq := Nat.mul_self_le_mul_self (show upper9+1 ≤ x by omega)
    omega
  have factors : (x-1)*(x+1) = (A9*A9-1)*(c*c-1) := by
    have hx := Nat.sub_add_cancel (show 1 ≤ x by omega)
    nlinarith only [hx, hs, congrArg (fun z : ℕ => z*x) hx]
  let primes9 : List ℕ := [
    148005192766346415911891512853517836122463,
    1881468309755833189193873571554224729,
    2650775168739706021219187991203,
    226874977930243894351,
    180681819214178541599,
    180680260792773944177,
    8334925700605665209,
    37871561787991,
    66630505351,
    13402316861,
    5296612679,
    43053379,
    26372771]
  have divides : primes9.all (fun p => decide (p ∣ A9*A9-1)) = true := by decide +kernel
  have signs (p : ℕ) (hp : p ∈ primes9) : x ≡ 1 [MOD p] ∨ x ≡ p-1 [MOD p] := by
    have prime := PrimeCertificates.prime_of_mem p hp
    have hd : p ∣ A9*A9-1 := of_decide_eq_true (List.all_eq_true.mp divides p hp)
    have d : p ∣ (x-1)*(x+1) := factors ▸ dvd_mul_of_dvd_left hd _
    rcases prime.dvd_mul.mp d with h | h
    · exact Or.inl ((Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mpr h).symm
    · right
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel prime.one_le]
      exact h.modEq_zero_nat.trans (dvd_refl p).zero_modEq_nat
  let modulus : ℕ := 9268035238491724147059740839099913822654749234646692558806223679373172039466582042860229754462585384356504322849879182988970535653195730898393606205378268634171347255043715003706259448165842966039268322003893025286960363132697035046372466511101287
  let rows9 : List (ℕ × ℕ) := [
    (148005192766346415911891512853517836122463,5107306662795731808368134794633277665712615586737990483929914036735640962145746253283316667187587131234960416439024193838902824334306378228679739171512808334638984907517664015709080852250069268770875824182892764694078750918043094533442881377479186),
    (1881468309755833189193873571554224729,191607762878138062681204312086301478701660157758239196405335662689659701459115107827279990215797740426105486592260459184255124868344202643565290687333591627622981774577718002323773714914789509859464249313076302858910089521531501741438113536859427),
    (2650775168739706021219187991203,4350671722587215776741915632963050913108399878608161809054600623088149256971546305115999570177411231336828257372982806607204871765345786123790943888135347316019418107856422637223741613660034510201015150035369750791539331395800912623243862780191958),
    (226874977930243894351,2280759041928393031769746560309765933174106379878553962582990867088410645428078508562610659356041806697764778656102634608311443381860450490666858154933014050666986382341225172774016257395289977880396124135357189618714392680368765723835919760767405),
    (180681819214178541599,5769323114364919810011767494004899387583079538398785619994690345383926751463323803608357856969296245546743538437420119938872828998521004003169829551651363159655127212498937960818010615080711748775365980260470064322140315092076152365654921463571088),
    (180680260792773944177,174912994007394174791658596818075785271794637837269299288402423558347035839860327710171040890850217956212623315541600688965243929910356990294877422931493842697512495458609555542920169199667997049924091535851288364610735273058254332250183832646841),
    (8334925700605665209,8670503229113589270627423433198151973686180808227405410278739239645100593516129340804803046209753495056146722467472796917360806723570547972473257083521666080977708176768047329047601061187802022822899093833623840508905654783248699936904404858890111),
    (37871561787991,772243270242663349006758899407769436539325024238186821311744149163826369445729920889577587189744197635883254622432463665233674083165413553253356186154398933598364244028608756770861217843664839563092238510201282091247499548631981646713742184317706),
    (66630505351,3323597396976544460039097644964870452098837030751339172169748662369108020122774953475362104586590335851956917987840985310603787303623613109951156217454159620705450037107525808037818044958105795535989802229061437021897974452421158188782624342709949),
    (13402316861,9092718778198598567833648035657701641980878553849897483961817225752046419849435949825926861830074626388739799029489482662000384265067480862782024753512669509516075514307902497688609290098613574374365322942273593705915784894116033381131280862420767),
    (5296612679,8414735434288492563351169648970113301415861319481032932601017868571212359293930686484770028730867624378625444048356379475366383419626151188290355208564143612683968243274007728725218893433447076000024750255015086032626306314163125458740668236087708),
    (43053379,7649573437317021742969012466769851525120984695153454428083249704582432068873908657045382965494035699529019235856835419652474235885565802370870610073721567366163917661821017679422376355835676918651103071714872247344560281979590688639332521603605414),
    (26372771,9078293824743366411226648353915567264189521031606531291981314946984344091856494485388049902400047338456543785123394938373242140613462928750966945038221656984252936027748317881859788051303027522790362555079186329653575425075828876753136140738161450)]
  have hw : rows9.all (fun t => decide (modulus ∣ t.2*t.1)) = true := by decide +kernel
  have hsum : (rows9.map Prod.snd).sum ≡ 1 [MOD modulus] := by decide +kernel
  have hm := weightedMem modulus x rows9
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp hw t ht))
    (fun t ht => signs t.1 (show t.1 ∈ rows9.map Prod.fst from List.mem_map.mpr ⟨t,ht,rfl⟩))
  have hxm : x < modulus := lt_of_le_of_lt hhigh (by decide +kernel)
  have hx : ((rows9.map Prod.snd).sum*x)%modulus = x := by
    calc
      _ = (1*x)%modulus := hsum.mul_right x
      _ = x := by rw [one_mul, Nat.mod_eq_of_lt hxm]
  rw [hx] at hm
  have checked : (rows9.foldr (fun t (zs : List ℕ) =>
      zs.flatMap fun z => [(t.2+z)%modulus, (t.2*(t.1-1)+z)%modulus]) [0]).all (fun y =>
      decide (y ≤ A9 ∨ upper9 < y ∨ (y*y-1)%(A9*A9-1) ≠ 0)) = true := by decide +kernel
  have hexcl := ((of_decide_eq_true (List.all_eq_true.mp checked x hm)).resolve_left
    (Nat.not_le_of_lt hlow)).resolve_left (Nat.not_lt_of_ge hhigh)
  exact hexcl (by simp [hs])

end PellChecks

namespace A144743N9

/-- The smaller member of a Vieta pair satisfies the short-range bound. -/
private theorem smaller_bound (A x y : ℤ) (hA : 3 ≤ A)
    (hxy : x ≤ y) (hupper : y + x ≤ 2*A*x)
    (hrel : x^2 + y^2 + A^2 - 2*A*x*y = 2) : 2*x^2 ≤ A := by
  have hg := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hupper)
  by_contra! hbad
  have hround : A + 1 ≤ 2*x^2 := by omega
  have hmul := mul_le_mul_of_nonneg_left hround (show 0 ≤ A-1 by omega)
  nlinarith

/-- The Vieta descent in the merged A144743 reduction R1, specialized to a fixed
parameter. It turns exclusion on the short range into the original A130282
non-membership assertion for this parameter. -/
theorem original_of_short (A : ℤ) (hA : 3 ≤ A)
    (hs : ∀ c : ℤ, 2 ≤ c → 2*c^2 ≤ A →
      ¬ ∃ t : ℤ, t^2 = (A^2-1)*(c^2-1)+1) :
    ¬ ∃ k : ℤ, 1 < k ∧ k < A-1 ∧ ∃ s : ℤ, s^2 = (A^2-1)*(k^2-1)+1 := by
  rintro ⟨k, hk, hka, s, he⟩
  let a := |s|
  let c := A*k-a
  have ha : 0 ≤ a := abs_nonneg _
  have ha2 : a^2 = (A^2-1)*(k^2-1)+1 := by simpa only [a,sq_abs] using he
  have hprod : 0 ≤ A*k := mul_nonneg (by omega) (by omega)
  have hlt : a < A*k := by
    by_contra! h
    nlinarith [mul_self_le_mul_self hprod h, sq_nonneg A, sq_nonneg k]
  have hrel : c^2+k^2+A^2-2*A*c*k = 2 := by
    dsimp only [c]
    linear_combination ha2
  have hc : 2 ≤ c := by
    have hcpos : 1 ≤ c := by dsimp [c]; omega
    by_contra! hf
    have h1 : c = 1 := by omega
    rw [h1] at hrel
    have hx : 2 ≤ A-k := by omega
    nlinarith [mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) hx]
  obtain hle | hle := le_total c k
  · have hu : k+c ≤ 2*A*c := by
      nlinarith [mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ c-1 by omega)]
    apply hs c hc (smaller_bound A c k hA hle hu hrel)
    exact ⟨A*c-k, by linear_combination hrel⟩
  · have hu : c+k ≤ 2*A*k := by
      dsimp only [c]
      nlinarith [mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ k by omega)]
    apply hs k (by omega) (smaller_bound A k c hA hle hu (by linear_combination hrel))
    exact ⟨a, ha2⟩

/-- Convert a natural-number sieve to the integer short-range assertion. -/
theorem int_short_of_nat_short (A : ℕ) (hA : 3 ≤ A)
    (H : ∀ c x : ℕ, 2 ≤ c → 2*c^2 ≤ A → x*x=(A*A-1)*(c*c-1)+1 → False)
    (c : ℤ) (hc : 2 ≤ c) (hb : 2*c^2 ≤ (A:ℤ)) :
    ¬ ∃ t : ℤ, t^2 = ((A:ℤ)^2-1)*(c^2-1)+1 := by
  rintro ⟨t, ht⟩
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c by omega)
  have hm : 2 ≤ m := by exact_mod_cast hc
  apply H m t.natAbs hm (by exact_mod_cast hb)
  have hA' : 1 ≤ A*A := Nat.mul_pos (by omega) (by omega)
  have hm' : 1 ≤ m*m := Nat.mul_pos (by omega) (by omega)
  have h : ((t.natAbs*t.natAbs:ℕ):ℤ) = (((A*A-1)*(m*m-1)+1:ℕ):ℤ) := by
    rw [Nat.cast_mul, Int.natAbs_mul_self', Nat.cast_add, Nat.cast_mul, Nat.cast_sub hA',
      Nat.cast_sub hm']
    simpa only [Nat.cast_mul, Nat.cast_one, pow_two] using ht
  exact_mod_cast h

end A144743N9

open OMA.S_oeis_a144743

/-- Exclude the small partner for every integer square root, for each index 7, 8, and 9. -/
theorem short_seven_to_nine (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 9) :
    ∀ c : ℤ, 2 ≤ c → 2*c^2 ≤ a n →
      ¬ ∃ s : ℤ, s^2 = (a n^2-1)*(c^2-1)+1 := by
  interval_cases n
  · exact A144743N9.int_short_of_nat_short _ (by decide +kernel) PellChecks.N7.exclude
  · exact A144743N9.int_short_of_nat_short _ (by decide +kernel) PellChecks.N8.exclude
  · exact A144743N9.int_short_of_nat_short _ (by decide +kernel) PellChecks.short9

/-- The exclusions also hold in the whole range in the original definition of A130282. -/
theorem original_seven_to_nine (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 9) :
    ¬ ∃ k : ℤ, 1 < k ∧ k < a n-1 ∧ ∃ s : ℤ, s^2 = (a n^2-1)*(k^2-1)+1 := by
  apply A144743N9.original_of_short (a n) _ (short_seven_to_nine n lo hi)
  interval_cases n <;> decide +kernel

/-- The next individual term, amenable to an independent factorization certificate. -/
def H1 : Prop := ∀ c : ℤ, 2 ≤ c → 2*c^2 ≤ a 10 →
  ¬ ∃ s : ℤ, s^2 = (a 10^2-1)*(c^2-1)+1

/-- The remaining infinite tail. -/
def H2 : Prop := ∀ n : ℕ, 11 ≤ n → ∀ c : ℤ, 2 ≤ c → 2*c^2 ≤ a n →
  ¬ ∃ s : ℤ, s^2 = (a n^2-1)*(c^2-1)+1

theorem main : H1 → H2 → OMA.R_oeis_a144743_R1.H2 := by
  intro h10 htail n hn
  by_cases h : n ≤ 9
  · exact short_seven_to_nine n hn h
  by_cases he : n = 10
  · subst n; exact h10
  · exact htail n (by omega)

end OMA.R_oeis_a144743_R1_H2_R1
