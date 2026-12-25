import OMAReductions.R_oeis_a242441_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a242441.R1.H2.R1 at n = 2148 (cases in [1999, 2148]). -/

namespace OMA.R_oeis_a242441_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_1999 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 1999 ∧ p.Prime ∧ p < 1999 ∧ k ^ 2 * p ≡ 1 [MOD 1999] :=
  ⟨3, 1777, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2000 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2000 ∧ p.Prime ∧ p < 2000 ∧ k ^ 2 * p ≡ 1 [MOD 2000] :=
  ⟨7, 449, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2001 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2001 ∧ p.Prime ∧ p < 2001 ∧ k ^ 2 * p ≡ 1 [MOD 2001] :=
  ⟨14, 439, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2002 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2002 ∧ p.Prime ∧ p < 2002 ∧ k ^ 2 * p ≡ 1 [MOD 2002] :=
  ⟨17, 1621, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2003 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2003 ∧ p.Prime ∧ p < 2003 ∧ k ^ 2 * p ≡ 1 [MOD 2003] :=
  ⟨5, 641, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2004 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2004 ∧ p.Prime ∧ p < 2004 ∧ k ^ 2 * p ≡ 1 [MOD 2004] :=
  ⟨7, 409, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2005 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2005 ∧ p.Prime ∧ p < 2005 ∧ k ^ 2 * p ≡ 1 [MOD 2005] :=
  ⟨14, 1381, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2006 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2006 ∧ p.Prime ∧ p < 2006 ∧ k ^ 2 * p ≡ 1 [MOD 2006] :=
  ⟨3, 223, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2007 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2007 ∧ p.Prime ∧ p < 2007 ∧ k ^ 2 * p ≡ 1 [MOD 2007] :=
  ⟨4, 1129, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2008 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2008 ∧ p.Prime ∧ p < 2008 ∧ k ^ 2 * p ≡ 1 [MOD 2008] :=
  ⟨5, 241, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2009 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2009 ∧ p.Prime ∧ p < 2009 ∧ k ^ 2 * p ≡ 1 [MOD 2009] :=
  ⟨17, 431, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2010 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2010 ∧ p.Prime ∧ p < 2010 ∧ k ^ 2 * p ≡ 1 [MOD 2010] :=
  ⟨17, 619, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2011 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2011 ∧ p.Prime ∧ p < 2011 ∧ k ^ 2 * p ≡ 1 [MOD 2011] :=
  ⟨2, 503, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2012 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2012 ∧ p.Prime ∧ p < 2012 ∧ k ^ 2 * p ≡ 1 [MOD 2012] :=
  ⟨11, 1297, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2013 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2013 ∧ p.Prime ∧ p < 2013 ∧ k ^ 2 * p ≡ 1 [MOD 2013] :=
  ⟨10, 463, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2014 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2014 ∧ p.Prime ∧ p < 2014 ∧ k ^ 2 * p ≡ 1 [MOD 2014] :=
  ⟨5, 1289, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2015 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2015 ∧ p.Prime ∧ p < 2015 ∧ k ^ 2 * p ≡ 1 [MOD 2015] :=
  ⟨8, 1039, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2016 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2016 ∧ p.Prime ∧ p < 2016 ∧ k ^ 2 * p ≡ 1 [MOD 2016] :=
  ⟨5, 1129, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2017 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2017 ∧ p.Prime ∧ p < 2017 ∧ k ^ 2 * p ≡ 1 [MOD 2017] :=
  ⟨8, 977, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2018 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2018 ∧ p.Prime ∧ p < 2018 ∧ k ^ 2 * p ≡ 1 [MOD 2018] :=
  ⟨5, 1453, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2019 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2019 ∧ p.Prime ∧ p < 2019 ∧ k ^ 2 * p ≡ 1 [MOD 2019] :=
  ⟨4, 631, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2020 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2020 ∧ p.Prime ∧ p < 2020 ∧ k ^ 2 * p ≡ 1 [MOD 2020] :=
  ⟨3, 449, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2021 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2021 ∧ p.Prime ∧ p < 2021 ∧ k ^ 2 * p ≡ 1 [MOD 2021] :=
  ⟨4, 379, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2022 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2022 ∧ p.Prime ∧ p < 2022 ∧ k ^ 2 * p ≡ 1 [MOD 2022] :=
  ⟨7, 619, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2023 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2023 ∧ p.Prime ∧ p < 2023 ∧ k ^ 2 * p ≡ 1 [MOD 2023] :=
  ⟨6, 281, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2024 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2024 ∧ p.Prime ∧ p < 2024 ∧ k ^ 2 * p ≡ 1 [MOD 2024] :=
  ⟨17, 2017, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2025 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2025 ∧ p.Prime ∧ p < 2025 ∧ k ^ 2 * p ≡ 1 [MOD 2025] :=
  ⟨14, 31, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2026 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2026 ∧ p.Prime ∧ p < 2026 ∧ k ^ 2 * p ≡ 1 [MOD 2026] :=
  ⟨3, 1801, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2027 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2027 ∧ p.Prime ∧ p < 2027 ∧ k ^ 2 * p ≡ 1 [MOD 2027] :=
  ⟨15, 1009, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2028 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2028 ∧ p.Prime ∧ p < 2028 ∧ k ^ 2 * p ≡ 1 [MOD 2028] :=
  ⟨11, 1609, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2029 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2029 ∧ p.Prime ∧ p < 2029 ∧ k ^ 2 * p ≡ 1 [MOD 2029] :=
  ⟨5, 487, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2030 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2030 ∧ p.Prime ∧ p < 2030 ∧ k ^ 2 * p ≡ 1 [MOD 2030] :=
  ⟨3, 1579, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2031 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2031 ∧ p.Prime ∧ p < 2031 ∧ k ^ 2 * p ≡ 1 [MOD 2031] :=
  ⟨4, 127, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2032 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2032 ∧ p.Prime ∧ p < 2032 ∧ k ^ 2 * p ≡ 1 [MOD 2032] :=
  ⟨3, 1129, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2033 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2033 ∧ p.Prime ∧ p < 2033 ∧ k ^ 2 * p ≡ 1 [MOD 2033] :=
  ⟨7, 83, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2034 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2034 ∧ p.Prime ∧ p < 2034 ∧ k ^ 2 * p ≡ 1 [MOD 2034] :=
  ⟨7, 1951, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2035 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2035 ∧ p.Prime ∧ p < 2035 ∧ k ^ 2 * p ≡ 1 [MOD 2035] :=
  ⟨2, 509, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2036 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2036 ∧ p.Prime ∧ p < 2036 ∧ k ^ 2 * p ≡ 1 [MOD 2036] :=
  ⟨5, 733, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2037 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2037 ∧ p.Prime ∧ p < 2037 ∧ k ^ 2 * p ≡ 1 [MOD 2037] :=
  ⟨5, 163, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2038 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2038 ∧ p.Prime ∧ p < 2038 ∧ k ^ 2 * p ≡ 1 [MOD 2038] :=
  ⟨7, 1123, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2039 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2039 ∧ p.Prime ∧ p < 2039 ∧ k ^ 2 * p ≡ 1 [MOD 2039] :=
  ⟨17, 127, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2040 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2040 ∧ p.Prime ∧ p < 2040 ∧ k ^ 2 * p ≡ 1 [MOD 2040] :=
  ⟨7, 1249, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2041 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2041 ∧ p.Prime ∧ p < 2041 ∧ k ^ 2 * p ≡ 1 [MOD 2041] :=
  ⟨2, 1531, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2042 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2042 ∧ p.Prime ∧ p < 2042 ∧ k ^ 2 * p ≡ 1 [MOD 2042] :=
  ⟨3, 227, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2043 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2043 ∧ p.Prime ∧ p < 2043 ∧ k ^ 2 * p ≡ 1 [MOD 2043] :=
  ⟨5, 1471, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2044 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2044 ∧ p.Prime ∧ p < 2044 ∧ k ^ 2 * p ≡ 1 [MOD 2044] :=
  ⟨17, 389, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2045 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2045 ∧ p.Prime ∧ p < 2045 ∧ k ^ 2 * p ≡ 1 [MOD 2045] :=
  ⟨9, 101, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2046 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2046 ∧ p.Prime ∧ p < 2046 ∧ k ^ 2 * p ≡ 1 [MOD 2046] :=
  ⟨7, 1879, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2047 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2047 ∧ p.Prime ∧ p < 2047 ∧ k ^ 2 * p ≡ 1 [MOD 2047] :=
  ⟨18, 1093, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2048 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2048 ∧ p.Prime ∧ p < 2048 ∧ k ^ 2 * p ≡ 1 [MOD 2048] :=
  ⟨11, 457, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2049 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2049 ∧ p.Prime ∧ p < 2049 ∧ k ^ 2 * p ≡ 1 [MOD 2049] :=
  ⟨8, 2017, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2050 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2050 ∧ p.Prime ∧ p < 2050 ∧ k ^ 2 * p ≡ 1 [MOD 2050] :=
  ⟨9, 1721, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2051 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2051 ∧ p.Prime ∧ p < 2051 ∧ k ^ 2 * p ≡ 1 [MOD 2051] :=
  ⟨4, 641, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2052 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2052 ∧ p.Prime ∧ p < 2052 ∧ k ^ 2 * p ≡ 1 [MOD 2052] :=
  ⟨29, 61, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2053 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2053 ∧ p.Prime ∧ p < 2053 ∧ k ^ 2 * p ≡ 1 [MOD 2053] :=
  ⟨7, 419, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2054 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2054 ∧ p.Prime ∧ p < 2054 ∧ k ^ 2 * p ≡ 1 [MOD 2054] :=
  ⟨9, 1699, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2055 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2055 ∧ p.Prime ∧ p < 2055 ∧ k ^ 2 * p ≡ 1 [MOD 2055] :=
  ⟨29, 1471, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2056 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2056 ∧ p.Prime ∧ p < 2056 ∧ k ^ 2 * p ≡ 1 [MOD 2056] :=
  ⟨3, 457, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2057 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2057 ∧ p.Prime ∧ p < 2057 ∧ k ^ 2 * p ≡ 1 [MOD 2057] :=
  ⟨2, 1543, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2058 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2058 ∧ p.Prime ∧ p < 2058 ∧ k ^ 2 * p ≡ 1 [MOD 2058] :=
  ⟨13, 1303, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2059 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2059 ∧ p.Prime ∧ p < 2059 ∧ k ^ 2 * p ≡ 1 [MOD 2059] :=
  ⟨7, 2017, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2060 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2060 ∧ p.Prime ∧ p < 2060 ∧ k ^ 2 * p ≡ 1 [MOD 2060] :=
  ⟨3, 229, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2061 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2061 ∧ p.Prime ∧ p < 2061 ∧ k ^ 2 * p ≡ 1 [MOD 2061] :=
  ⟨7, 673, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2062 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2062 ∧ p.Prime ∧ p < 2062 ∧ k ^ 2 * p ≡ 1 [MOD 2062] :=
  ⟨11, 409, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2063 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2063 ∧ p.Prime ∧ p < 2063 ∧ k ^ 2 * p ≡ 1 [MOD 2063] :=
  ⟨13, 1709, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2064 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2064 ∧ p.Prime ∧ p < 2064 ∧ k ^ 2 * p ≡ 1 [MOD 2064] :=
  ⟨5, 1321, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2065 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2065 ∧ p.Prime ∧ p < 2065 ∧ k ^ 2 * p ≡ 1 [MOD 2065] :=
  ⟨2, 1549, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2066 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2066 ∧ p.Prime ∧ p < 2066 ∧ k ^ 2 * p ≡ 1 [MOD 2066] :=
  ⟨3, 1607, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2067 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2067 ∧ p.Prime ∧ p < 2067 ∧ k ^ 2 * p ≡ 1 [MOD 2067] :=
  ⟨14, 1951, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2068 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2068 ∧ p.Prime ∧ p < 2068 ∧ k ^ 2 * p ≡ 1 [MOD 2068] :=
  ⟨5, 1489, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2069 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2069 ∧ p.Prime ∧ p < 2069 ∧ k ^ 2 * p ≡ 1 [MOD 2069] :=
  ⟨8, 97, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2070 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2070 ∧ p.Prime ∧ p < 2070 ∧ k ^ 2 * p ≡ 1 [MOD 2070] :=
  ⟨19, 1531, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2071 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2071 ∧ p.Prime ∧ p < 2071 ∧ k ^ 2 * p ≡ 1 [MOD 2071] :=
  ⟨8, 809, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2072 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2072 ∧ p.Prime ∧ p < 2072 ∧ k ^ 2 * p ≡ 1 [MOD 2072] :=
  ⟨5, 1409, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2073 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2073 ∧ p.Prime ∧ p < 2073 ∧ k ^ 2 * p ≡ 1 [MOD 2073] :=
  ⟨4, 907, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2074 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2074 ∧ p.Prime ∧ p < 2074 ∧ k ^ 2 * p ≡ 1 [MOD 2074] :=
  ⟨3, 461, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2075 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2075 ∧ p.Prime ∧ p < 2075 ∧ k ^ 2 * p ≡ 1 [MOD 2075] :=
  ⟨8, 1459, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2076 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2076 ∧ p.Prime ∧ p < 2076 ∧ k ^ 2 * p ≡ 1 [MOD 2076] :=
  ⟨5, 1993, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2077 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2077 ∧ p.Prime ∧ p < 2077 ∧ k ^ 2 * p ≡ 1 [MOD 2077] :=
  ⟨5, 997, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2078 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2078 ∧ p.Prime ∧ p < 2078 ∧ k ^ 2 * p ≡ 1 [MOD 2078] :=
  ⟨17, 151, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2079 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2079 ∧ p.Prime ∧ p < 2079 ∧ k ^ 2 * p ≡ 1 [MOD 2079] :=
  ⟨5, 499, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2080 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2080 ∧ p.Prime ∧ p < 2080 ∧ k ^ 2 * p ≡ 1 [MOD 2080] :=
  ⟨9, 1361, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2081 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2081 ∧ p.Prime ∧ p < 2081 ∧ k ^ 2 * p ≡ 1 [MOD 2081] :=
  ⟨4, 1951, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2082 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2082 ∧ p.Prime ∧ p < 2082 ∧ k ^ 2 * p ≡ 1 [MOD 2082] :=
  ⟨11, 499, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2083 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2083 ∧ p.Prime ∧ p < 2083 ∧ k ^ 2 * p ≡ 1 [MOD 2083] :=
  ⟨2, 521, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2084 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2084 ∧ p.Prime ∧ p < 2084 ∧ k ^ 2 * p ≡ 1 [MOD 2084] :=
  ⟨3, 1621, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2085 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2085 ∧ p.Prime ∧ p < 2085 ∧ k ^ 2 * p ≡ 1 [MOD 2085] :=
  ⟨8, 619, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2086 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2086 ∧ p.Prime ∧ p < 2086 ∧ k ^ 2 * p ≡ 1 [MOD 2086] :=
  ⟨5, 751, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2087 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2087 ∧ p.Prime ∧ p < 2087 ∧ k ^ 2 * p ≡ 1 [MOD 2087] :=
  ⟨5, 167, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2088 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2088 ∧ p.Prime ∧ p < 2088 ∧ k ^ 2 * p ≡ 1 [MOD 2088] :=
  ⟨7, 1321, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2089 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2089 ∧ p.Prime ∧ p < 2089 ∧ k ^ 2 * p ≡ 1 [MOD 2089] :=
  ⟨2, 1567, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2090 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2090 ∧ p.Prime ∧ p < 2090 ∧ k ^ 2 * p ≡ 1 [MOD 2090] :=
  ⟨3, 929, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2091 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2091 ∧ p.Prime ∧ p < 2091 ∧ k ^ 2 * p ≡ 1 [MOD 2091] :=
  ⟨2, 523, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2092 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2092 ∧ p.Prime ∧ p < 2092 ∧ k ^ 2 * p ≡ 1 [MOD 2092] :=
  ⟨25, 241, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2093 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2093 ∧ p.Prime ∧ p < 2093 ∧ k ^ 2 * p ≡ 1 [MOD 2093] :=
  ⟨4, 1439, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2094 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2094 ∧ p.Prime ∧ p < 2094 ∧ k ^ 2 * p ≡ 1 [MOD 2094] :=
  ⟨5, 1759, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2095 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2095 ∧ p.Prime ∧ p < 2095 ∧ k ^ 2 * p ≡ 1 [MOD 2095] :=
  ⟨4, 131, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2096 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2096 ∧ p.Prime ∧ p < 2096 ∧ k ^ 2 * p ≡ 1 [MOD 2096] :=
  ⟨3, 233, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2097 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2097 ∧ p.Prime ∧ p < 2097 ∧ k ^ 2 * p ≡ 1 [MOD 2097] :=
  ⟨13, 1489, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2098 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2098 ∧ p.Prime ∧ p < 2098 ∧ k ^ 2 * p ≡ 1 [MOD 2098] :=
  ⟨5, 1091, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2099 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2099 ∧ p.Prime ∧ p < 2099 ∧ k ^ 2 * p ≡ 1 [MOD 2099] :=
  ⟨11, 1249, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2100 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2100 ∧ p.Prime ∧ p < 2100 ∧ k ^ 2 * p ≡ 1 [MOD 2100] :=
  ⟨13, 1429, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2101 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2101 ∧ p.Prime ∧ p < 2101 ∧ k ^ 2 * p ≡ 1 [MOD 2101] :=
  ⟨3, 467, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2102 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2102 ∧ p.Prime ∧ p < 2102 ∧ k ^ 2 * p ≡ 1 [MOD 2102] :=
  ⟨5, 1009, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2103 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2103 ∧ p.Prime ∧ p < 2103 ∧ k ^ 2 * p ≡ 1 [MOD 2103] :=
  ⟨5, 673, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2104 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2104 ∧ p.Prime ∧ p < 2104 ∧ k ^ 2 * p ≡ 1 [MOD 2104] :=
  ⟨11, 313, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2105 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2105 ∧ p.Prime ∧ p < 2105 ∧ k ^ 2 * p ≡ 1 [MOD 2105] :=
  ⟨2, 1579, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2106 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2106 ∧ p.Prime ∧ p < 2106 ∧ k ^ 2 * p ≡ 1 [MOD 2106] :=
  ⟨5, 337, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2107 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2107 ∧ p.Prime ∧ p < 2107 ∧ k ^ 2 * p ≡ 1 [MOD 2107] :=
  ⟨3, 1873, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2108 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2108 ∧ p.Prime ∧ p < 2108 ∧ k ^ 2 * p ≡ 1 [MOD 2108] :=
  ⟨3, 937, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2109 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2109 ∧ p.Prime ∧ p < 2109 ∧ k ^ 2 * p ≡ 1 [MOD 2109] :=
  ⟨7, 1033, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2110 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2110 ∧ p.Prime ∧ p < 2110 ∧ k ^ 2 * p ≡ 1 [MOD 2110] :=
  ⟨9, 521, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2111 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2111 ∧ p.Prime ∧ p < 2111 ∧ k ^ 2 * p ≡ 1 [MOD 2111] :=
  ⟨11, 977, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2112 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2112 ∧ p.Prime ∧ p < 2112 ∧ k ^ 2 * p ≡ 1 [MOD 2112] :=
  ⟨17, 2017, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2113 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2113 ∧ p.Prime ∧ p < 2113 ∧ k ^ 2 * p ≡ 1 [MOD 2113] :=
  ⟨21, 1447, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2114 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2114 ∧ p.Prime ∧ p < 2114 ∧ k ^ 2 * p ≡ 1 [MOD 2114] :=
  ⟨19, 1423, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2115 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2115 ∧ p.Prime ∧ p < 2115 ∧ k ^ 2 * p ≡ 1 [MOD 2115] :=
  ⟨4, 661, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2116 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2116 ∧ p.Prime ∧ p < 2116 ∧ k ^ 2 * p ≡ 1 [MOD 2116] :=
  ⟨13, 601, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2117 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2117 ∧ p.Prime ∧ p < 2117 ∧ k ^ 2 * p ≡ 1 [MOD 2117] :=
  ⟨3, 941, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2118 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2118 ∧ p.Prime ∧ p < 2118 ∧ k ^ 2 * p ≡ 1 [MOD 2118] :=
  ⟨11, 2083, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2119 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2119 ∧ p.Prime ∧ p < 2119 ∧ k ^ 2 * p ≡ 1 [MOD 2119] :=
  ⟨7, 173, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2120 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2120 ∧ p.Prime ∧ p < 2120 ∧ k ^ 2 * p ≡ 1 [MOD 2120] :=
  ⟨9, 1361, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2121 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2121 ∧ p.Prime ∧ p < 2121 ∧ k ^ 2 * p ≡ 1 [MOD 2121] :=
  ⟨20, 631, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2122 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2122 ∧ p.Prime ∧ p < 2122 ∧ k ^ 2 * p ≡ 1 [MOD 2122] :=
  ⟨7, 563, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2123 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2123 ∧ p.Prime ∧ p < 2123 ∧ k ^ 2 * p ≡ 1 [MOD 2123] :=
  ⟨6, 59, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2124 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2124 ∧ p.Prime ∧ p < 2124 ∧ k ^ 2 * p ≡ 1 [MOD 2124] :=
  ⟨7, 997, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2125 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2125 ∧ p.Prime ∧ p < 2125 ∧ k ^ 2 * p ≡ 1 [MOD 2125] :=
  ⟨3, 1889, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2126 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2126 ∧ p.Prime ∧ p < 2126 ∧ k ^ 2 * p ≡ 1 [MOD 2126] :=
  ⟨15, 463, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2127 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2127 ∧ p.Prime ∧ p < 2127 ∧ k ^ 2 * p ≡ 1 [MOD 2127] :=
  ⟨5, 1021, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2128 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2128 ∧ p.Prime ∧ p < 2128 ∧ k ^ 2 * p ≡ 1 [MOD 2128] :=
  ⟨11, 809, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2129 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2129 ∧ p.Prime ∧ p < 2129 ∧ k ^ 2 * p ≡ 1 [MOD 2129] :=
  ⟨2, 1597, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2130 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2130 ∧ p.Prime ∧ p < 2130 ∧ k ^ 2 * p ≡ 1 [MOD 2130] :=
  ⟨7, 739, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2131 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2131 ∧ p.Prime ∧ p < 2131 ∧ k ^ 2 * p ≡ 1 [MOD 2131] :=
  ⟨9, 1789, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2132 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2132 ∧ p.Prime ∧ p < 2132 ∧ k ^ 2 * p ≡ 1 [MOD 2132] :=
  ⟨11, 881, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2133 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2133 ∧ p.Prime ∧ p < 2133 ∧ k ^ 2 * p ≡ 1 [MOD 2133] :=
  ⟨22, 877, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2134 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2134 ∧ p.Prime ∧ p < 2134 ∧ k ^ 2 * p ≡ 1 [MOD 2134] :=
  ⟨19, 467, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2135 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2135 ∧ p.Prime ∧ p < 2135 ∧ k ^ 2 * p ≡ 1 [MOD 2135] :=
  ⟨4, 1201, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2136 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2136 ∧ p.Prime ∧ p < 2136 ∧ k ^ 2 * p ≡ 1 [MOD 2136] :=
  ⟨5, 769, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2137 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2137 ∧ p.Prime ∧ p < 2137 ∧ k ^ 2 * p ≡ 1 [MOD 2137] :=
  ⟨6, 653, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2138 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2138 ∧ p.Prime ∧ p < 2138 ∧ k ^ 2 * p ≡ 1 [MOD 2138] :=
  ⟨3, 1663, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2139 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2139 ∧ p.Prime ∧ p < 2139 ∧ k ^ 2 * p ≡ 1 [MOD 2139] :=
  ⟨10, 877, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2140 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2140 ∧ p.Prime ∧ p < 2140 ∧ k ^ 2 * p ≡ 1 [MOD 2140] :=
  ⟨9, 1321, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2141 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2141 ∧ p.Prime ∧ p < 2141 ∧ k ^ 2 * p ≡ 1 [MOD 2141] :=
  ⟨14, 1999, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2142 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2142 ∧ p.Prime ∧ p < 2142 ∧ k ^ 2 * p ≡ 1 [MOD 2142] :=
  ⟨13, 1597, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2143 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2143 ∧ p.Prime ∧ p < 2143 ∧ k ^ 2 * p ≡ 1 [MOD 2143] :=
  ⟨5, 1543, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2144 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2144 ∧ p.Prime ∧ p < 2144 ∧ k ^ 2 * p ≡ 1 [MOD 2144] :=
  ⟨3, 953, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2145 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2145 ∧ p.Prime ∧ p < 2145 ∧ k ^ 2 * p ≡ 1 [MOD 2145] :=
  ⟨2, 1609, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2146 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2146 ∧ p.Prime ∧ p < 2146 ∧ k ^ 2 * p ≡ 1 [MOD 2146] :=
  ⟨9, 53, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2147 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2147 ∧ p.Prime ∧ p < 2147 ∧ k ^ 2 * p ≡ 1 [MOD 2147] :=
  ⟨18, 1597, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩
private theorem exists_2148 : ∃ k p : ℕ, 0 < k ∧ k ^ 2 < 2148 ∧ p.Prime ∧ p < 2148 ∧ k ^ 2 * p ≡ 1 [MOD 2148] :=
  ⟨5, 1117, by norm_num, by norm_num, (by norm_num), by norm_num, by decide⟩

private theorem block_1999_2023 (n : ℕ) (hlo : 1999 ≤ n) (hhi : n ≤ 2023) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_1999
  · exact exists_2000
  · exact exists_2001
  · exact exists_2002
  · exact exists_2003
  · exact exists_2004
  · exact exists_2005
  · exact exists_2006
  · exact exists_2007
  · exact exists_2008
  · exact exists_2009
  · exact exists_2010
  · exact exists_2011
  · exact exists_2012
  · exact exists_2013
  · exact exists_2014
  · exact exists_2015
  · exact exists_2016
  · exact exists_2017
  · exact exists_2018
  · exact exists_2019
  · exact exists_2020
  · exact exists_2021
  · exact exists_2022
  · exact exists_2023
private theorem block_2024_2048 (n : ℕ) (hlo : 2024 ≤ n) (hhi : n ≤ 2048) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2024
  · exact exists_2025
  · exact exists_2026
  · exact exists_2027
  · exact exists_2028
  · exact exists_2029
  · exact exists_2030
  · exact exists_2031
  · exact exists_2032
  · exact exists_2033
  · exact exists_2034
  · exact exists_2035
  · exact exists_2036
  · exact exists_2037
  · exact exists_2038
  · exact exists_2039
  · exact exists_2040
  · exact exists_2041
  · exact exists_2042
  · exact exists_2043
  · exact exists_2044
  · exact exists_2045
  · exact exists_2046
  · exact exists_2047
  · exact exists_2048
private theorem block_2049_2073 (n : ℕ) (hlo : 2049 ≤ n) (hhi : n ≤ 2073) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2049
  · exact exists_2050
  · exact exists_2051
  · exact exists_2052
  · exact exists_2053
  · exact exists_2054
  · exact exists_2055
  · exact exists_2056
  · exact exists_2057
  · exact exists_2058
  · exact exists_2059
  · exact exists_2060
  · exact exists_2061
  · exact exists_2062
  · exact exists_2063
  · exact exists_2064
  · exact exists_2065
  · exact exists_2066
  · exact exists_2067
  · exact exists_2068
  · exact exists_2069
  · exact exists_2070
  · exact exists_2071
  · exact exists_2072
  · exact exists_2073
private theorem block_2074_2098 (n : ℕ) (hlo : 2074 ≤ n) (hhi : n ≤ 2098) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2074
  · exact exists_2075
  · exact exists_2076
  · exact exists_2077
  · exact exists_2078
  · exact exists_2079
  · exact exists_2080
  · exact exists_2081
  · exact exists_2082
  · exact exists_2083
  · exact exists_2084
  · exact exists_2085
  · exact exists_2086
  · exact exists_2087
  · exact exists_2088
  · exact exists_2089
  · exact exists_2090
  · exact exists_2091
  · exact exists_2092
  · exact exists_2093
  · exact exists_2094
  · exact exists_2095
  · exact exists_2096
  · exact exists_2097
  · exact exists_2098
private theorem block_2099_2123 (n : ℕ) (hlo : 2099 ≤ n) (hhi : n ≤ 2123) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2099
  · exact exists_2100
  · exact exists_2101
  · exact exists_2102
  · exact exists_2103
  · exact exists_2104
  · exact exists_2105
  · exact exists_2106
  · exact exists_2107
  · exact exists_2108
  · exact exists_2109
  · exact exists_2110
  · exact exists_2111
  · exact exists_2112
  · exact exists_2113
  · exact exists_2114
  · exact exists_2115
  · exact exists_2116
  · exact exists_2117
  · exact exists_2118
  · exact exists_2119
  · exact exists_2120
  · exact exists_2121
  · exact exists_2122
  · exact exists_2123
private theorem block_2124_2148 (n : ℕ) (hlo : 2124 ≤ n) (hhi : n ≤ 2148) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  interval_cases n
  · exact exists_2124
  · exact exists_2125
  · exact exists_2126
  · exact exists_2127
  · exact exists_2128
  · exact exists_2129
  · exact exists_2130
  · exact exists_2131
  · exact exists_2132
  · exact exists_2133
  · exact exists_2134
  · exact exists_2135
  · exact exists_2136
  · exact exists_2137
  · exact exists_2138
  · exact exists_2139
  · exact exists_2140
  · exact exists_2141
  · exact exists_2142
  · exact exists_2143
  · exact exists_2144
  · exact exists_2145
  · exact exists_2146
  · exact exists_2147
  · exact exists_2148

private theorem of_range (n : ℕ) (hlo : 1999 ≤ n) (hN : n ≤ 2148) :
    ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n] := by
  rcases Nat.lt_or_ge n 2024 with h2024 | h2024
  · exact block_1999_2023 n hlo (Nat.lt_succ_iff.mp h2024)
  rcases Nat.lt_or_ge n 2049 with h2049 | h2049
  · exact block_2024_2048 n h2024 (Nat.lt_succ_iff.mp h2049)
  rcases Nat.lt_or_ge n 2074 with h2074 | h2074
  · exact block_2049_2073 n h2049 (Nat.lt_succ_iff.mp h2074)
  rcases Nat.lt_or_ge n 2099 with h2099 | h2099
  · exact block_2074_2098 n h2074 (Nat.lt_succ_iff.mp h2099)
  rcases Nat.lt_or_ge n 2124 with h2124 | h2124
  · exact block_2099_2123 n h2099 (Nat.lt_succ_iff.mp h2124)
  exact block_2124_2148 n h2124 hN

def H1 : Prop := ∀ n : ℕ, 1998 < n → n ≤ 2148 → ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

def H2 : Prop := ∀ n : ℕ, 2148 < n → ∃ k p : ℕ, 0 < k ∧ k ^ 2 < n ∧ p.Prime ∧ p < n ∧ k ^ 2 * p ≡ 1 [MOD n]

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1999 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a242441_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2148
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a242441_R1_H2_R1_H2_R1
