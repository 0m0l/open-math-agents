import OMAReductions.R_oeis_a225400_R1
import Mathlib.NumberTheory.LucasPrimality

-- Each row gives an index m and a prime factorization of m(m+1).
-- A triangular divisor of T(m) comes from consecutive factors d and d+1.
-- Exactly one is odd, so enumerating divisors of the odd part gives two
-- candidate indices per divisor. The kernel checks every count and prime certificate.


namespace TriangularCertificate

open scoped Pointwise

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/oeis-a342833.lean#L163-L164 (via LTS Wiki)
private def divPowers (p e : ℕ) : List ℕ :=
  (List.range (e+1)).map fun j => p^j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/oeis-a342833.lean#L166-L171 (via LTS Wiki)
private theorem divPowers_eq (p e : ℕ) (hp : p.Prime) :
    (p^e).divisors = (divPowers p e).toFinset := by
  ext d
  simp only [Nat.mem_divisors_prime_pow hp, divPowers, List.mem_toFinset,
    List.mem_map, List.mem_range, Nat.lt_succ_iff]
  constructor <;> rintro ⟨j,hj,he⟩ <;> exact ⟨j,hj,he.symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/oeis-a342833.lean#L173-L174 (via LTS Wiki)
private def productList (xs ys : List ℕ) : List ℕ :=
  xs.flatMap fun x => ys.map (fun y => x*y)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/oeis-a342833.lean#L176-L179 (via LTS Wiki)
private theorem productList_toFinset (xs ys : List ℕ) :
    (productList xs ys).toFinset = xs.toFinset * ys.toFinset := by
  ext i
  simp [productList, Finset.mem_mul]

def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: fs => p^e * factorValue fs

def divisorList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e) :: fs => productList (divPowers p e) (divisorList fs)

def validFactors : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_) :: fs => decide p.Prime && decide (p.Coprime (factorValue fs)) && validFactors fs

private theorem productList_length (xs ys : List ℕ) :
    (productList xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [productList]
  | cons x xs ih =>
    change ((ys.map (fun y => x*y)) ++ productList xs ys).length = (xs.length + 1)*ys.length
    simp [ih, Nat.add_mul, Nat.add_comm]

theorem divisorList_spec {fs : List (ℕ × ℕ)} (h : validFactors fs = true) :
    (divisorList fs).toFinset = (factorValue fs).divisors ∧ (divisorList fs).Nodup := by
  induction fs with
  | nil => simp [factorValue, divisorList, Nat.divisors_one]
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    simp only [validFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp,hcop⟩,hs⟩ := h
    obtain ⟨heq, hnodup⟩ := ih hs
    have hset : (divisorList ((p,e)::fs)).toFinset = (factorValue ((p,e)::fs)).divisors := by
      rw [divisorList, factorValue, productList_toFinset, ← divPowers_eq p e hp, heq,
        Nat.divisors_mul]
    refine ⟨hset, ?_⟩
    apply Multiset.coe_nodup.mp
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    change (divisorList ((p,e)::fs)).toFinset.card = (divisorList ((p,e)::fs)).length
    rw [hset, factorValue, (hcop.pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp,
      ← heq, List.toFinset_card_of_nodup hnodup, divisorList, productList_length]
    simp [divPowers]

theorem dvd_mem_divisorList {fs : List (ℕ × ℕ)} (h : validFactors fs = true)
    {d : ℕ} (hd : d ∣ factorValue fs) : d ∈ divisorList fs := by
  apply List.mem_toFinset.mp
  rw [(divisorList_spec h).1]
  refine Nat.mem_divisors.mpr ⟨hd, ?_⟩
  clear hd d
  induction fs with
  | nil => decide
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    simp only [validFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.mul_ne_zero (pow_ne_zero e h.1.1.ne_zero) (ih h.2)

end TriangularCertificate

namespace TriangularCertificate

open OMA.S_oeis_a225400

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/oeis-a085780.lean#L21-L24 (via LTS Wiki)
private theorem twice_tri (i : ℕ) : 2 * tri i = i * (i + 1) := by
  unfold tri
  have h : Even (i * (i + 1)) := Nat.even_mul_succ_self i
  exact Nat.mul_div_cancel' h.two_dvd

def triangularDivisorTest (m d : ℕ) : Bool :=
  decide (1 < d) && decide (d < m) && (m * (m + 1) % (d * (d + 1)) == 0)

end TriangularCertificate

namespace TriangularCertificate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/oeis-a130651.lean#L374-L379 (via LTS Wiki)
private theorem countP_flatMap' (test : ℕ → Bool) (f : ℕ → List ℕ) :
    ∀ xs : List ℕ, (xs.flatMap f).countP test = (xs.map (fun x => (f x).countP test)).sum
  | [] => by simp
  | x :: xs => by
    rw [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons,
      countP_flatMap' test f xs]

def countDivisors (test : ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ
  | [], d => (test d).toNat
  | (p,e) :: fs, d =>
    ((divPowers p e).map fun q => countDivisors test fs (d*q)).sum

theorem countDivisors_spec (test : ℕ → Bool) (fs : List (ℕ × ℕ)) (d : ℕ) :
    countDivisors test fs d = (divisorList fs).countP (fun x => test (d*x)) := by
  induction fs generalizing d with
  | nil => simp [countDivisors, divisorList, Bool.toNat, List.countP_cons]
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    rw [countDivisors, divisorList, productList, countP_flatMap']
    simp only [ih, List.countP_map, Function.comp_def, Nat.mul_assoc]

end TriangularCertificate

namespace TriangularCertificate

open OMA.S_oeis_a225400

def oddCount (m : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], d => (triangularDivisorTest m d).toNat + (triangularDivisorTest m (d - 1)).toNat
  | (p,e) :: fs, d =>
    ((divPowers p e).map fun q => oddCount m fs (d*q)).sum

private theorem oddCount_split (m : ℕ) (fs : List (ℕ × ℕ)) (d : ℕ) :
    oddCount m fs d = countDivisors (triangularDivisorTest m) fs d +
      countDivisors (fun x => triangularDivisorTest m (x-1)) fs d := by
  induction fs generalizing d with
  | nil => rfl
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    simp only [oddCount, countDivisors, ih, List.sum_map_add]

-- The coprime cancellation and parity partition follow these sources.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/oeis-a375785.lean#L22-L56 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/reductions/Erdos1135.erdos_1135.R1.H1.R3.lean#L71-L81 (via LTS Wiki)
theorem triangular_count_odd {m e : ℕ} {fs : List (ℕ × ℕ)}
    (hm : m * (m+1) = 2^e * factorValue fs) (ho : Odd (factorValue fs))
    (hv : validFactors fs = true) : A225399 m = oddCount m fs 1 := by
  let S := (Finset.Ioo 1 m).filter (fun k => tri k ∣ tri m)
  have hs (k : ℕ) : k ∈ S ↔ triangularDivisorTest m k = true := by
    have ht : tri k ∣ tri m ↔ k * (k+1) ∣ m * (m+1) := by
      rw [← twice_tri k, ← twice_tri m, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    simp [S, triangularDivisorTest, ← Nat.dvd_iff_mod_eq_zero, ht]
  have hprod {k : ℕ} (hk : triangularDivisorTest m k = true) : k*(k+1) ∣ m*(m+1) := by
    simp only [triangularDivisorTest, Bool.and_eq_true, beq_iff_eq,
      ← Nat.dvd_iff_mod_eq_zero] at hk
    exact hk.2
  have hmem {d : ℕ} (hd : d % 2 = 1) (h : d ∣ m*(m+1)) : d ∈ divisorList fs := by
    apply dvd_mem_divisorList hv
    rw [hm] at h
    exact ((Nat.odd_iff.mpr hd).coprime_two_right.pow_right e).dvd_of_dvd_mul_left h
  obtain ⟨hset, hnd⟩ := divisorList_spec hv
  have hodd {d : ℕ} (hd : d ∈ divisorList fs) : d % 2 = 1 := by
    have hz := List.mem_toFinset.mpr hd
    rw [hset] at hz
    exact Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_divisors hz))
  rw [oddCount_split, countDivisors_spec, countDivisors_spec]
  simp only [Nat.one_mul]
  change S.card = _ + _
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun k => k % 2 = 1)]
  congr 1
  · rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    apply congrArg Finset.card
    ext k
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, hs]
    constructor
    · rintro ⟨ht, hk⟩
      exact ⟨hmem hk (dvd_trans (dvd_mul_right k (k+1)) (hprod ht)), ht⟩
    · rintro ⟨hk, ht⟩
      exact ⟨ht, hodd hk⟩
  · rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    apply Finset.card_nbij' (fun k => k+1) (fun d => d-1)
    · intro k hk
      obtain ⟨hS, hk⟩ := Finset.mem_filter.mp hk
      have ht := (hs k).mp hS
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      exact ⟨hmem (by change (k+1) % 2 = 1; change k % 2 ≠ 1 at hk; omega) (dvd_trans (dvd_mul_left (k+1) k) (hprod ht)), by simpa using ht⟩
    · intro d hd
      obtain ⟨hD, ht⟩ := List.mem_filter.mp (List.mem_toFinset.mp hd)
      exact Finset.mem_filter.mpr ⟨(hs _).mpr ht, by change (d-1) % 2 ≠ 1; have := hodd hD; omega⟩
    · intro k _; simp
    · intro d hd
      have h := hodd (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
      change d - 1 + 1 = d
      omega

end TriangularCertificate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/oeis-a118372.lean#L155-L159 (via LTS Wiki)
private def modPower (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, e, a, acc =>
    if e = 0 then acc else
      modPower n fuel (e / 2) (a * a % n) (if e % 2 = 0 then acc else acc * a % n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/oeis-a118372.lean#L161-L181 (via LTS Wiki)
private theorem modPower_spec (n fuel e a acc : ℕ) (h : e < 2 ^ fuel) :
    (modPower n fuel e a acc : ZMod n) = (acc : ZMod n) * (a : ZMod n) ^ e := by
  induction fuel generalizing e a acc with
  | zero =>
    have : e = 0 := by simpa using h
    simp [modPower, this]
  | succ fuel ih =>
    by_cases he : e = 0
    · simp [modPower, he]
    rw [modPower, if_neg he]
    have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [ih _ _ _ hdiv]
    have hp : (a : ZMod n) ^ e = (a : ZMod n) ^ (e % 2) *
        ((a : ZMod n) * a) ^ (e / 2) := by
      conv_lhs => rw [← Nat.mod_add_div e 2]
      rw [pow_add, pow_mul, pow_two]
    rw [hp]
    split_ifs with hbit
    · simp [hbit, ZMod.natCast_mod]
    · have hb : e % 2 = 1 := by omega
      simp [hb, ZMod.natCast_mod, mul_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/oeis-a118372.lean#L183-L207 (via LTS Wiki)
private theorem certifyPrime (n base fuel : ℕ) (factors : List (ℕ × ℕ)) (hn : 1 < n)
    (bound : n < 2 ^ fuel) (product : (factors.map (fun pe => pe.1 ^ pe.2)).prod = n - 1)
    (primes : ∀ pe ∈ factors, Nat.Prime pe.1)
    (whole : modPower n fuel (n - 1) base 1 = 1)
    (proper : ∀ pe ∈ factors, modPower n fuel ((n - 1) / pe.1) base 1 < n ∧
      modPower n fuel ((n - 1) / pe.1) base 1 ≠ 1) : Nat.Prime n := by
  apply lucas_primality n (base : ZMod n)
  · have hh := modPower_spec n fuel (n - 1) base 1 (by omega)
    simpa [whole] using hh.symm
  · intro q hq hd
    rw [← product] at hd
    obtain ⟨pe, hm, hdpe⟩ := hq.prime.exists_mem_multiset_map_dvd
      (s := (factors : Multiset (ℕ × ℕ))) (f := fun pe => pe.1 ^ pe.2) hd
    have hqpe := hq.dvd_of_dvd_pow hdpe
    have heq := (Nat.prime_dvd_prime_iff_eq hq (primes pe hm)).mp hqpe
    subst q
    have hh := modPower_spec n fuel ((n - 1) / pe.1) base 1
      (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
    have hv := proper pe hm
    intro eq
    rw [eq, Nat.cast_one, mul_one] at hh
    have hz : NeZero n := ⟨by omega⟩
    apply hv.2
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hv.1, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt hn] using congrArg ZMod.val hh

private theorem triangular_prime_2 : Nat.Prime 2 := by norm_num

private theorem triangular_prime_3 : Nat.Prime 3 := by norm_num

private theorem triangular_prime_5 : Nat.Prime 5 := by norm_num

private theorem triangular_prime_7 : Nat.Prime 7 := by norm_num

private theorem triangular_prime_11 : Nat.Prime 11 := by norm_num

private theorem triangular_prime_13 : Nat.Prime 13 := by norm_num

private theorem triangular_prime_17 : Nat.Prime 17 := by norm_num

private theorem triangular_prime_19 : Nat.Prime 19 := by norm_num

private theorem triangular_prime_23 : Nat.Prime 23 := by norm_num

private theorem triangular_prime_29 : Nat.Prime 29 := by norm_num

private theorem triangular_prime_31 : Nat.Prime 31 := by norm_num

private theorem triangular_prime_37 : Nat.Prime 37 := by norm_num

private theorem triangular_prime_41 : Nat.Prime 41 := by norm_num

private theorem triangular_prime_43 : Nat.Prime 43 := by norm_num

private theorem triangular_prime_47 : Nat.Prime 47 := by norm_num

private theorem triangular_prime_53 : Nat.Prime 53 := by norm_num

private theorem triangular_prime_59 : Nat.Prime 59 := by norm_num

private theorem triangular_prime_61 : Nat.Prime 61 := by norm_num

private theorem triangular_prime_67 : Nat.Prime 67 := by norm_num

private theorem triangular_prime_71 : Nat.Prime 71 := by norm_num

private theorem triangular_prime_73 : Nat.Prime 73 := by norm_num

private theorem triangular_prime_79 : Nat.Prime 79 := by norm_num

private theorem triangular_prime_89 : Nat.Prime 89 := by norm_num

private theorem triangular_prime_97 : Nat.Prime 97 := by norm_num

private theorem triangular_prime_101 : Nat.Prime 101 := by norm_num

private theorem triangular_prime_127 : Nat.Prime 127 := by norm_num

private theorem triangular_prime_131 : Nat.Prime 131 := by norm_num

private theorem triangular_prime_149 : Nat.Prime 149 := by norm_num

private theorem triangular_prime_151 : Nat.Prime 151 := by norm_num

private theorem triangular_prime_157 : Nat.Prime 157 := by norm_num

private theorem triangular_prime_181 : Nat.Prime 181 := by norm_num

private theorem triangular_prime_199 : Nat.Prime 199 := by norm_num

private theorem triangular_prime_227 : Nat.Prime 227 := by norm_num

private theorem triangular_prime_257 : Nat.Prime 257 := by norm_num

private theorem triangular_prime_337 : Nat.Prime 337 := by norm_num

private theorem triangular_prime_359 : Nat.Prime 359 := by norm_num

private theorem triangular_prime_419 : Nat.Prime 419 := by norm_num

private theorem triangular_prime_421 : Nat.Prime 421 := by norm_num

private theorem triangular_prime_457 : Nat.Prime 457 := by norm_num

private theorem triangular_prime_503 : Nat.Prime 503 := by norm_num

private theorem triangular_prime_509 : Nat.Prime 509 := by norm_num

private theorem triangular_prime_1153 : Nat.Prime 1153 := by norm_num

private theorem triangular_prime_1291 : Nat.Prime 1291 := by norm_num

private theorem triangular_prime_1709 : Nat.Prime 1709 := by norm_num

private theorem triangular_prime_1913 : Nat.Prime 1913 := by norm_num

private theorem triangular_prime_2063 : Nat.Prime 2063 := by norm_num

private theorem triangular_prime_2207 : Nat.Prime 2207 := by norm_num

private theorem triangular_prime_2557 : Nat.Prime 2557 := by norm_num

private theorem triangular_prime_2659 : Nat.Prime 2659 := by norm_num

private theorem triangular_prime_2767 : Nat.Prime 2767 := by norm_num

private theorem triangular_prime_3253 : Nat.Prime 3253 := by norm_num

private theorem triangular_prime_3851 : Nat.Prime 3851 := by norm_num

private theorem triangular_prime_4297 : Nat.Prime 4297 := by norm_num

private theorem triangular_prime_4507 : Nat.Prime 4507 := by norm_num

private theorem triangular_prime_5297 : Nat.Prime 5297 := by norm_num

private theorem triangular_prime_5443 : Nat.Prime 5443 := by norm_num

private theorem triangular_prime_6883 : Nat.Prime 6883 := by norm_num

private theorem triangular_prime_7681 : Nat.Prime 7681 := by norm_num

private theorem triangular_prime_8263 : Nat.Prime 8263 := by norm_num

private theorem triangular_prime_8573 : Nat.Prime 8573 := by norm_num

private theorem triangular_prime_9199 : Nat.Prime 9199 := by norm_num

private theorem triangular_prime_9283 : Nat.Prime 9283 := by norm_num

private theorem triangular_prime_10501 : Nat.Prime 10501 := by norm_num

private theorem triangular_prime_10987 : Nat.Prime 10987 := by norm_num

private theorem triangular_prime_12109 : Nat.Prime 12109 := by norm_num

private theorem triangular_prime_12611 : Nat.Prime 12611 := by norm_num

private theorem triangular_prime_12907 : Nat.Prime 12907 := by norm_num

private theorem triangular_prime_14779 : Nat.Prime 14779 := by norm_num

private theorem triangular_prime_31039 : Nat.Prime 31039 := by norm_num

private theorem triangular_prime_33161 : Nat.Prime 33161 := by norm_num

private theorem triangular_prime_35419 : Nat.Prime 35419 := by norm_num

private theorem triangular_prime_44131 : Nat.Prime 44131 := by norm_num

private theorem triangular_prime_48889 : Nat.Prime 48889 := by norm_num

private theorem triangular_prime_53101 : Nat.Prime 53101 := by norm_num

private theorem triangular_prime_70379 : Nat.Prime 70379 := by
  apply certifyPrime 70379 6 17 [(2, 1), (7, 1), (11, 1), (457, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_7, triangular_prime_11, triangular_prime_457]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_77477 : Nat.Prime 77477 := by
  apply certifyPrime 77477 2 17 [(2, 2), (7, 1), (2767, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_7, triangular_prime_2767]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_230431 : Nat.Prime 230431 := by
  apply certifyPrime 230431 3 18 [(2, 1), (3, 1), (5, 1), (7681, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7681]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_344293 : Nat.Prime 344293 := by
  apply certifyPrime 344293 5 19 [(2, 2), (3, 1), (13, 1), (2207, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_13, triangular_prime_2207]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_484361 : Nat.Prime 484361 := by
  apply certifyPrime 484361 3 19 [(2, 3), (5, 1), (12109, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_5, triangular_prime_12109]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_1917017 : Nat.Prime 1917017 := by
  apply certifyPrime 1917017 3 21 [(2, 3), (29, 1), (8263, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_29, triangular_prime_8263]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_2065759 : Nat.Prime 2065759 := by
  apply certifyPrime 2065759 3 21 [(2, 1), (3, 1), (344293, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_344293]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_2579419 : Nat.Prime 2579419 := by
  apply certifyPrime 2579419 2 22 [(2, 1), (3, 3), (37, 1), (1291, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_37, triangular_prime_1291]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_4655851 : Nat.Prime 4655851 := by
  apply certifyPrime 4655851 12 23 [(2, 1), (3, 1), (5, 2), (31039, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_31039]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_6733669 : Nat.Prime 6733669 := by
  apply certifyPrime 6733669 2 23 [(2, 2), (3, 1), (61, 1), (9199, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_61, triangular_prime_9199]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_11502103 : Nat.Prime 11502103 := by
  apply certifyPrime 11502103 3 24 [(2, 1), (3, 1), (1917017, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_1917017]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_15729227 : Nat.Prime 15729227 := by
  apply certifyPrime 15729227 2 24 [(2, 1), (19, 1), (359, 1), (1153, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_19, triangular_prime_359, triangular_prime_1153]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_27935107 : Nat.Prime 27935107 := by
  apply certifyPrime 27935107 2 25 [(2, 1), (3, 1), (4655851, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_4655851]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_32842961 : Nat.Prime 32842961 := by
  apply certifyPrime 32842961 3 25 [(2, 4), (5, 1), (199, 1), (2063, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_5, triangular_prime_199, triangular_prime_2063]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_47790901 : Nat.Prime 47790901 := by
  apply certifyPrime 47790901 2 26 [(2, 2), (3, 2), (5, 2), (53101, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_53101]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_62232161 : Nat.Prime 62232161 := by
  apply certifyPrime 62232161 6 26 [(2, 5), (5, 1), (101, 1), (3851, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_5, triangular_prime_101, triangular_prime_3851]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_67336691 : Nat.Prime 67336691 := by
  apply certifyPrime 67336691 2 27 [(2, 1), (5, 1), (6733669, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_5, triangular_prime_6733669]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_68468399 : Nat.Prime 68468399 := by
  apply certifyPrime 68468399 29 27 [(2, 1), (31, 1), (257, 1), (4297, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_31, triangular_prime_257, triangular_prime_4297]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_116396279 : Nat.Prime 116396279 := by
  apply certifyPrime 116396279 23 27 [(2, 1), (5297, 1), (10987, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_5297, triangular_prime_10987]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_124464323 : Nat.Prime 124464323 := by
  apply certifyPrime 124464323 2 27 [(2, 1), (62232161, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_62232161]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_136936799 : Nat.Prime 136936799 := by
  apply certifyPrime 136936799 17 28 [(2, 1), (68468399, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_68468399]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_142526057 : Nat.Prime 142526057 := by
  apply certifyPrime 142526057 3 28 [(2, 3), (503, 1), (35419, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_503, triangular_prime_35419]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_149606299 : Nat.Prime 149606299 := by
  apply certifyPrime 149606299 2 28 [(2, 1), (3, 3), (509, 1), (5443, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_509, triangular_prime_5443]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_164324161 : Nat.Prime 164324161 := by
  apply certifyPrime 164324161 23 28 [(2, 6), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_167610643 : Nat.Prime 167610643 := by
  apply certifyPrime 167610643 3 28 [(2, 1), (3, 1), (27935107, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_27935107]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_232792559 : Nat.Prime 232792559 := by
  apply certifyPrime 232792559 29 28 [(2, 1), (116396279, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_116396279]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_465585119 : Nat.Prime 465585119 := by
  apply certifyPrime 465585119 23 29 [(2, 1), (232792559, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_232792559]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_666962767 : Nat.Prime 666962767 := by
  apply certifyPrime 666962767 6 30 [(2, 1), (3, 2), (43, 1), (337, 1), (2557, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_43, triangular_prime_337, triangular_prime_2557]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_698377679 : Nat.Prime 698377679 := by
  apply certifyPrime 698377679 29 30 [(2, 1), (4507, 1), (77477, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_4507, triangular_prime_77477]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_823290761 : Nat.Prime 823290761 := by
  apply certifyPrime 823290761 3 30 [(2, 3), (5, 1), (421, 1), (48889, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_5, triangular_prime_421, triangular_prime_48889]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_855156343 : Nat.Prime 855156343 := by
  apply certifyPrime 855156343 3 30 [(2, 1), (3, 1), (142526057, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_142526057]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_856676621 : Nat.Prime 856676621 := by
  apply certifyPrime 856676621 2 30 [(2, 2), (5, 1), (89, 1), (181, 1), (2659, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_5, triangular_prime_89, triangular_prime_181, triangular_prime_2659]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_860236219 : Nat.Prime 860236219 := by
  apply certifyPrime 860236219 2 30 [(2, 1), (3, 2), (47790901, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_47790901]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_1163962801 : Nat.Prime 1163962801 := by
  apply certifyPrime 1163962801 46 31 [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_1285014931 : Nat.Prime 1285014931 := by
  apply certifyPrime 1285014931 10 31 [(2, 1), (3, 1), (5, 1), (89, 1), (181, 1), (2659, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_89, triangular_prime_181, triangular_prime_2659]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_1396755359 : Nat.Prime 1396755359 := by
  apply certifyPrime 1396755359 29 31 [(2, 1), (698377679, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_698377679]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_1742500523 : Nat.Prime 1742500523 := by
  apply certifyPrime 1742500523 2 31 [(2, 1), (7, 1), (124464323, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_7, triangular_prime_124464323]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_2998368173 : Nat.Prime 2998368173 := by
  apply certifyPrime 2998368173 2 32 [(2, 2), (3253, 1), (230431, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3253, triangular_prime_230431]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_3381618241 : Nat.Prime 3381618241 := by
  apply certifyPrime 3381618241 38 32 [(2, 6), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_3805484989 : Nat.Prime 3805484989 := by
  apply certifyPrime 3805484989 2 32 [(2, 2), (3, 1), (97, 1), (1709, 1), (1913, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_97, triangular_prime_1709, triangular_prime_1913]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_4655851201 : Nat.Prime 4655851201 := by
  apply certifyPrime 4655851201 82 33 [(2, 6), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_4698609017 : Nat.Prime 4698609017 := by
  apply certifyPrime 4698609017 3 33 [(2, 3), (151, 1), (419, 1), (9283, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_151, triangular_prime_419, triangular_prime_9283]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_5354228879 : Nat.Prime 5354228879 := by
  apply certifyPrime 5354228879 31 33 [(2, 1), (29, 1), (59, 1), (149, 1), (10501, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_29, triangular_prime_59, triangular_prime_149, triangular_prime_10501]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_10708457759 : Nat.Prime 10708457759 := by
  apply certifyPrime 10708457759 29 34 [(2, 1), (5354228879, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_5354228879]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_13385572201 : Nat.Prime 13385572201 := by
  apply certifyPrime 13385572201 37 34 [(2, 3), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_13967553601 : Nat.Prime 13967553601 := by
  apply certifyPrime 13967553601 62 34 [(2, 6), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_14316742439 : Nat.Prime 14316742439 := by
  apply certifyPrime 14316742439 23 34 [(2, 1), (14779, 1), (484361, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_14779, triangular_prime_484361]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_16062686641 : Nat.Prime 16062686641 := by
  apply certifyPrime 16062686641 79 34 [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_26771144401 : Nat.Prime 26771144401 := by
  apply certifyPrime 26771144401 67 35 [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_53542288799 : Nat.Prime 53542288799 := by
  apply certifyPrime 53542288799 29 36 [(2, 1), (47, 1), (12907, 1), (44131, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_47, triangular_prime_12907, triangular_prime_44131]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_87358471201 : Nat.Prime 87358471201 := by
  apply certifyPrime 87358471201 19 37 [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1), (31, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23, triangular_prime_31]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_118356638401 : Nat.Prime 118356638401 := by
  apply certifyPrime 118356638401 41 37 [(2, 6), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (23, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_137005268399 : Nat.Prime 137005268399 := by
  apply certifyPrime 137005268399 31 37 [(2, 1), (33161, 1), (2065759, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_33161, triangular_prime_2065759]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_214169155201 : Nat.Prime 214169155201 := by
  apply certifyPrime 214169155201 41 38 [(2, 7), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_216497080801 : Nat.Prime 216497080801 := by
  apply certifyPrime 216497080801 29 38 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (31, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_31]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

private theorem triangular_prime_274010536801 : Nat.Prime 274010536801 := by
  apply certifyPrime 274010536801 79 38 [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (23, 1), (29, 1)]
  · decide
  · decide
  · decide
  · simp [triangular_prime_2, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, triangular_prime_23, triangular_prime_29]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel

namespace TriangularCertificate

open OMA.S_oeis_a225400

private theorem certify {m n : ℕ} (e : ℕ) (fs : List (ℕ × ℕ))
    (hf : m * (m+1) = 2^e * factorValue fs) (ho : Odd (factorValue fs))
    (hv : validFactors fs = true) (hc : oddCount m fs 1 = n) : A225399 m = n :=
  (triangular_count_odd hf ho hv).trans hc

private theorem count0 : A225399 0 = 0 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count1 : A225399 3 = 1 := by
  apply certify 2 [(3, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count2 : A225399 8 = 2 := by
  apply certify 3 [(3, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count3 : A225399 14 = 3 := by
  apply certify 1 [(3, 1), (5, 1), (7, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count4 : A225399 15 = 4 := by
  apply certify 4 [(3, 1), (5, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count5 : A225399 39 = 5 := by
  apply certify 3 [(3, 1), (5, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_13, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count6 : A225399 20 = 6 := by
  apply certify 2 [(3, 1), (5, 1), (7, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count7 : A225399 44 = 7 := by
  apply certify 2 [(3, 2), (5, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_11, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count8 : A225399 35 = 8 := by
  apply certify 2 [(3, 2), (5, 1), (7, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count9 : A225399 195 = 9 := by
  apply certify 2 [(3, 1), (5, 1), (7, 2), (13, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_13, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count10 : A225399 119 = 10 := by
  apply certify 3 [(3, 1), (5, 1), (7, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_17, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count11 : A225399 104 = 11 := by
  apply certify 3 [(3, 1), (5, 1), (7, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_13, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count12 : A225399 594 = 12 := by
  apply certify 1 [(3, 3), (5, 1), (7, 1), (11, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_17, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count13 : A225399 224 = 13 := by
  apply certify 5 [(3, 2), (5, 2), (7, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count14 : A225399 384 = 14 := by
  apply certify 7 [(3, 1), (5, 1), (7, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count15 : A225399 455 = 15 := by
  apply certify 3 [(3, 1), (5, 1), (7, 1), (13, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_13, triangular_prime_19, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count16 : A225399 539 = 16 := by
  apply certify 2 [(3, 3), (5, 1), (7, 2), (11, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count17 : A225399 440 = 17 := by
  apply certify 3 [(3, 2), (5, 1), (7, 2), (11, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count18 : A225399 560 = 18 := by
  apply certify 4 [(3, 1), (5, 1), (7, 1), (11, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_17, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count19 : A225399 3080 = 19 := by
  apply certify 3 [(3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (79, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_79, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count20 : A225399 2184 = 20 := by
  apply certify 3 [(3, 1), (5, 1), (7, 1), (13, 1), (19, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_13, triangular_prime_19, triangular_prime_23, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count21 : A225399 1539 = 21 := by
  apply certify 2 [(3, 4), (5, 1), (7, 1), (11, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_19, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count22 : A225399 2015 = 22 := by
  apply certify 5 [(3, 2), (5, 1), (7, 1), (13, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_13, triangular_prime_31, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count23 : A225399 2639 = 23 := by
  apply certify 4 [(3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_29, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count24 : A225399 5264 = 24 := by
  apply certify 4 [(3, 4), (5, 1), (7, 1), (13, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_13, triangular_prime_47, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count25 : A225399 4199 = 25 := by
  apply certify 3 [(3, 1), (5, 2), (7, 1), (13, 1), (17, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_13, triangular_prime_17, triangular_prime_19, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count26 : A225399 15399 = 26 := by
  apply certify 3 [(3, 2), (5, 2), (7, 1), (11, 1), (29, 1), (59, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_29, triangular_prime_59, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count27 : A225399 13299 = 27 := by
  apply certify 2 [(3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, triangular_prime_31, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count28 : A225399 8855 = 28 := by
  apply certify 3 [(3, 3), (5, 1), (7, 1), (11, 1), (23, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_23, triangular_prime_41, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count29 : A225399 23919 = 29 := by
  apply certify 4 [(3, 1), (5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_13, triangular_prime_17, triangular_prime_23, triangular_prime_67, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count30 : A225399 2079 = 30 := by
  apply certify 5 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count31 : A225399 30744 = 31 := by
  apply certify 3 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (43, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_43, triangular_prime_61, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count32 : A225399 43680 = 32 := by
  apply certify 5 [(3, 1), (5, 1), (7, 1), (11, 2), (13, 1), (19, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count33 : A225399 36575 = 33 := by
  apply certify 5 [(3, 2), (5, 2), (7, 1), (11, 1), (19, 1), (127, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_19, triangular_prime_127, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count34 : A225399 14399 = 34 := by
  apply certify 6 [(3, 2), (5, 2), (7, 1), (11, 2), (17, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_17, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count35 : A225399 5984 = 35 := by
  apply certify 5 [(3, 2), (5, 1), (7, 1), (11, 1), (17, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_17, triangular_prime_19, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count36 : A225399 58695 = 36 := by
  apply certify 3 [(3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (23, 1), (29, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_23, triangular_prime_29, triangular_prime_43, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count37 : A225399 113399 = 37 := by
  apply certify 3 [(3, 4), (5, 2), (7, 1), (11, 1), (13, 2), (61, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_61, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count38 : A225399 47124 = 38 := by
  apply certify 2 [(3, 2), (5, 3), (7, 1), (11, 1), (13, 1), (17, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_29, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count39 : A225399 107184 = 39 := by
  apply certify 4 [(3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (29, 1), (97, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_29, triangular_prime_97, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count40 : A225399 12375 = 40 := by
  apply certify 3 [(3, 2), (5, 3), (7, 1), (11, 1), (13, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count41 : A225399 78624 = 41 := by
  apply certify 5 [(3, 3), (5, 3), (7, 1), (13, 1), (17, 1), (37, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_13, triangular_prime_17, triangular_prime_37, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count42 : A225399 98175 = 42 := by
  apply certify 7 [(3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (59, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_59, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count43 : A225399 73359 = 43 := by
  apply certify 4 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (131, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, triangular_prime_131, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count44 : A225399 111320 = 44 := by
  apply certify 3 [(3, 3), (5, 1), (7, 1), (11, 2), (19, 1), (23, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_19, triangular_prime_23, triangular_prime_31, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count45 : A225399 242879 = 45 := by
  apply certify 6 [(3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1), (157, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23, triangular_prime_157, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count46 : A225399 136936799 = 46 := by
  apply certify 5 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (136936799, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, triangular_prime_136936799, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count47 : A225399 164324160 = 47 := by
  apply certify 6 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (164324161, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, triangular_prime_164324161, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count48 : A225399 133055 = 48 := by
  apply certify 6 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (23, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_23, triangular_prime_89, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count49 : A225399 21735 = 49 := by
  apply certify 3 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, triangular_prime_23, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count50 : A225399 122759 = 50 := by
  apply certify 3 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (31, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, triangular_prime_31, triangular_prime_71, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count51 : A225399 203840 = 51 := by
  apply certify 6 [(3, 2), (5, 1), (7, 2), (11, 1), (13, 1), (29, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_29, triangular_prime_71, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count52 : A225399 2100384 = 52 := by
  apply certify 5 [(3, 3), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (8573, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_8573, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count53 : A225399 80514720 = 53 := by
  apply certify 5 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1), (11502103, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23, triangular_prime_11502103, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count54 : A225399 465585119 = 54 := by
  apply certify 5 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (465585119, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_465585119, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count55 : A225399 668304 = 55 := by
  apply certify 4 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (29, 1), (419, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_29, triangular_prime_419, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count56 : A225399 49008960 = 56 := by
  apply certify 6 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (2579419, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_2579419, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count57 : A225399 156519 = 57 := by
  apply certify 3 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (31, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_31, triangular_prime_43, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count58 : A225399 412775 = 58 := by
  apply certify 3 [(3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (19, 1), (79, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, triangular_prime_79, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count59 : A225399 9945935 = 59 := by
  apply certify 4 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 2), (23, 1), (6883, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23, triangular_prime_6883, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count60 : A225399 1915199 = 60 := by
  apply certify 6 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (59, 1), (227, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, triangular_prime_59, triangular_prime_227, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count61 : A225399 1163962800 = 61 := by
  apply certify 4 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (1163962801, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_1163962801, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count62 : A225399 1396755359 = 62 := by
  apply certify 5 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (1396755359, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_1396755359, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count63 : A225399 10151855 = 63 := by
  apply certify 4 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1), (29, 1), (12611, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23, triangular_prime_29, triangular_prime_12611, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count64 : A225399 3381618240 = 64 := by
  apply certify 6 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1), (3381618241, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23, triangular_prime_3381618241, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count65 : A225399 838053215 = 65 := by
  apply certify 5 [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (167610643, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_167610643, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count66 : A225399 14316742439 = 66 := by
  apply certify 3 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (41, 1), (14316742439, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_41, triangular_prime_14316742439, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count67 : A225399 4655851200 = 67 := by
  apply certify 6 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (4655851201, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_4655851201, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count68 : A225399 581981399 = 68 := by
  apply certify 3 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (37, 1), (15729227, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_37, triangular_prime_15729227, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count69 : A225399 740703600 = 69 := by
  apply certify 4 [(3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (67336691, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_67336691, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count70 : A225399 3160079 = 70 := by
  apply certify 4 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (79, 1), (181, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_79, triangular_prime_181, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count71 : A225399 5354228879 = 71 := by
  apply certify 4 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (5354228879, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_5354228879, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count72 : A225399 13385572200 = 72 := by
  apply certify 3 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (13385572201, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_13385572201, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count73 : A225399 1204280 = 73 := by
  apply certify 3 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1), (47, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23, triangular_prime_47, triangular_prime_73, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count74 : A225399 997682399 = 74 := by
  apply certify 5 [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (142526057, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_142526057, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count75 : A225399 10708457759 = 75 := by
  apply certify 5 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (10708457759, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_10708457759, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count76 : A225399 2842519680 = 76 := by
  apply certify 7 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (149606299, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_29, triangular_prime_149606299, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count77 : A225399 13967553600 = 77 := by
  apply certify 6 [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (13967553601, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_13967553601, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count78 : A225399 4283383104 = 78 := by
  apply certify 6 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (856676621, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_856676621, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count79 : A225399 16062686640 = 79 := by
  apply certify 4 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (16062686641, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_16062686641, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count80 : A225399 87358471200 = 80 := by
  apply certify 5 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1), (31, 1), (87358471201, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23, triangular_prime_31, triangular_prime_87358471201, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count81 : A225399 5986094400 = 81 := by
  apply certify 6 [(3, 4), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (855156343, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_855156343, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count82 : A225399 14991840864 = 82 := by
  apply certify 5 [(3, 2), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (2998368173, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_2998368173, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count83 : A225399 26771144400 = 83 := by
  apply certify 4 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (26771144401, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_26771144401, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count84 : A225399 137005268399 = 84 := by
  apply certify 4 [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (23, 1), (29, 1), (137005268399, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, triangular_prime_23, triangular_prime_29, triangular_prime_137005268399, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count85 : A225399 6425074655 = 85 := by
  apply certify 5 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (1285014931, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_1285014931, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count86 : A225399 2756159 = 86 := by
  apply certify 6 [(3, 3), (5, 1), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (29, 1), (53, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_29, triangular_prime_53, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count87 : A225399 118356638400 = 87 := by
  apply certify 6 [(3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (23, 1), (118356638401, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23, triangular_prime_118356638401, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count88 : A225399 53542288799 = 88 := by
  apply certify 5 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (53542288799, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_53542288799, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count89 : A225399 32890263119 = 89 := by
  apply certify 4 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (43, 1), (4698609017, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_43, triangular_prime_4698609017, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count90 : A225399 22652506799 = 90 := by
  apply certify 4 [(3, 2), (5, 2), (7, 1), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1), (1742500523, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_1742500523, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count91 : A225399 274010536800 = 91 := by
  apply certify 5 [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (23, 1), (29, 1), (274010536801, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_19, triangular_prime_23, triangular_prime_29, triangular_prime_274010536801, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count92 : A225399 4921839 = 92 := by
  apply certify 4 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1), (31, 1), (47, 1), (59, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_23, triangular_prime_31, triangular_prime_47, triangular_prime_59, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count93 : A225399 11338367039 = 93 := by
  apply certify 6 [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (666962767, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_666962767, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count94 : A225399 41860334879 = 94 := by
  apply certify 5 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (43, 1), (3805484989, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_43, triangular_prime_3805484989, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count95 : A225399 5287716720 = 95 := by
  apply certify 4 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (53, 1), (32842961, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_53, triangular_prime_32842961, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count96 : A225399 214169155200 = 96 := by
  apply certify 7 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (214169155201, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_214169155201, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count97 : A225399 16344488160 = 97 := by
  apply certify 5 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (860236219, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_29, triangular_prime_860236219, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count98 : A225399 216497080800 = 98 := by
  apply certify 5 [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (31, 1), (216497080801, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_31, triangular_prime_216497080801, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count99 : A225399 215289360 = 99 := by
  apply certify 4 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (41, 1), (70379, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_23, triangular_prime_41, triangular_prime_70379, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem count100 : A225399 33754921200 = 100 := by
  apply certify 4 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (41, 1), (823290761, 1)]
  · decide +kernel
  · decide +kernel
  · simp only [validFactors, triangular_prime_3, triangular_prime_5, triangular_prime_7, triangular_prime_11, triangular_prime_13, triangular_prime_17, triangular_prime_19, triangular_prime_29, triangular_prime_41, triangular_prime_823290761, decide_true, Bool.true_and, Bool.and_true]
    all_goals decide +kernel
  · decide +kernel

end TriangularCertificate

open TriangularCertificate in
theorem OMA.solution : OMA.R_oeis_a225400_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨0, count0⟩
  · exact ⟨3, count1⟩
  · exact ⟨8, count2⟩
  · exact ⟨14, count3⟩
  · exact ⟨15, count4⟩
  · exact ⟨39, count5⟩
  · exact ⟨20, count6⟩
  · exact ⟨44, count7⟩
  · exact ⟨35, count8⟩
  · exact ⟨195, count9⟩
  · exact ⟨119, count10⟩
  · exact ⟨104, count11⟩
  · exact ⟨594, count12⟩
  · exact ⟨224, count13⟩
  · exact ⟨384, count14⟩
  · exact ⟨455, count15⟩
  · exact ⟨539, count16⟩
  · exact ⟨440, count17⟩
  · exact ⟨560, count18⟩
  · exact ⟨3080, count19⟩
  · exact ⟨2184, count20⟩
  · exact ⟨1539, count21⟩
  · exact ⟨2015, count22⟩
  · exact ⟨2639, count23⟩
  · exact ⟨5264, count24⟩
  · exact ⟨4199, count25⟩
  · exact ⟨15399, count26⟩
  · exact ⟨13299, count27⟩
  · exact ⟨8855, count28⟩
  · exact ⟨23919, count29⟩
  · exact ⟨2079, count30⟩
  · exact ⟨30744, count31⟩
  · exact ⟨43680, count32⟩
  · exact ⟨36575, count33⟩
  · exact ⟨14399, count34⟩
  · exact ⟨5984, count35⟩
  · exact ⟨58695, count36⟩
  · exact ⟨113399, count37⟩
  · exact ⟨47124, count38⟩
  · exact ⟨107184, count39⟩
  · exact ⟨12375, count40⟩
  · exact ⟨78624, count41⟩
  · exact ⟨98175, count42⟩
  · exact ⟨73359, count43⟩
  · exact ⟨111320, count44⟩
  · exact ⟨242879, count45⟩
  · exact ⟨136936799, count46⟩
  · exact ⟨164324160, count47⟩
  · exact ⟨133055, count48⟩
  · exact ⟨21735, count49⟩
  · exact ⟨122759, count50⟩
  · exact ⟨203840, count51⟩
  · exact ⟨2100384, count52⟩
  · exact ⟨80514720, count53⟩
  · exact ⟨465585119, count54⟩
  · exact ⟨668304, count55⟩
  · exact ⟨49008960, count56⟩
  · exact ⟨156519, count57⟩
  · exact ⟨412775, count58⟩
  · exact ⟨9945935, count59⟩
  · exact ⟨1915199, count60⟩
  · exact ⟨1163962800, count61⟩
  · exact ⟨1396755359, count62⟩
  · exact ⟨10151855, count63⟩
  · exact ⟨3381618240, count64⟩
  · exact ⟨838053215, count65⟩
  · exact ⟨14316742439, count66⟩
  · exact ⟨4655851200, count67⟩
  · exact ⟨581981399, count68⟩
  · exact ⟨740703600, count69⟩
  · exact ⟨3160079, count70⟩
  · exact ⟨5354228879, count71⟩
  · exact ⟨13385572200, count72⟩
  · exact ⟨1204280, count73⟩
  · exact ⟨997682399, count74⟩
  · exact ⟨10708457759, count75⟩
  · exact ⟨2842519680, count76⟩
  · exact ⟨13967553600, count77⟩
  · exact ⟨4283383104, count78⟩
  · exact ⟨16062686640, count79⟩
  · exact ⟨87358471200, count80⟩
  · exact ⟨5986094400, count81⟩
  · exact ⟨14991840864, count82⟩
  · exact ⟨26771144400, count83⟩
  · exact ⟨137005268399, count84⟩
  · exact ⟨6425074655, count85⟩
  · exact ⟨2756159, count86⟩
  · exact ⟨118356638400, count87⟩
  · exact ⟨53542288799, count88⟩
  · exact ⟨32890263119, count89⟩
  · exact ⟨22652506799, count90⟩
  · exact ⟨274010536800, count91⟩
  · exact ⟨4921839, count92⟩
  · exact ⟨11338367039, count93⟩
  · exact ⟨41860334879, count94⟩
  · exact ⟨5287716720, count95⟩
  · exact ⟨214169155200, count96⟩
  · exact ⟨16344488160, count97⟩
  · exact ⟨216497080800, count98⟩
  · exact ⟨215289360, count99⟩
  · exact ⟨33754921200, count100⟩
