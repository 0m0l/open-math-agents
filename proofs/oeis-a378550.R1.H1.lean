import OMAReductions.R_oeis_a378550_R1
import Mathlib

-- Step oeis-a378550.R1.H1: a(n) = pow2Ind(n) + nondefInd(n) for 1 <= n <= 10000.

namespace OMA.A378550H1

open OMA.S_oeis_a378550

/-!
The divisor sum is computed by pairing each divisor `d` with `n / d`: `sig n k` adds, for `d = 1, ..., k` dividing
`n`, the value `d` when `d * d = n`, `d + n / d` when `d * d < n`, and nothing otherwise. It equals `sigma 1 n`
whenever `n ≤ k * k` (`sigma_eq_sig`; the pairing is `Nat.sum_div_divisors`). With `k = 100` this covers
`n ≤ 10000`, the bounded search for a power of 2 is replaced by membership in the list of the 14 powers below
10000, and the kernel checks the resulting Boolean identity in blocks of 1000.
-/

def g (n d : ℕ) : ℕ := if d * d = n then d else if d * d < n then d + n / d else 0

def sig (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sig n k + (if n % (k + 1) = 0 then g n (k + 1) else 0)

theorem sig_eq (n k : ℕ) : sig n k = ∑ d ∈ Finset.Icc 1 k, if d ∣ n then g n d else 0 := by
  induction k with
  | zero => simp [sig]
  | succ k ih =>
    rw [sig, ih, Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.dvd_iff_mod_eq_zero]

theorem g_split (n d : ℕ) (hd : d ∈ n.divisors) :
    g n d = (if d * d ≤ n then d else 0) + (if n < (n / d) * (n / d) then n / d else 0) := by
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  obtain ⟨e, rfl⟩ := (Nat.mem_divisors.mp hd).1
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  unfold g
  have f1 : d * d = d * e ↔ d = e := ⟨fun h => Nat.eq_of_mul_eq_mul_left hd0 h, fun h => by rw [h]⟩
  have f2 : d * d < d * e ↔ d < e :=
    ⟨fun h => by by_contra hc; have hc := Nat.le_of_not_lt hc; nlinarith, fun h => by nlinarith⟩
  have f3 : d * d ≤ d * e ↔ d ≤ e :=
    ⟨fun h => by by_contra hc; have hc := Nat.lt_of_not_le hc; nlinarith, fun h => by nlinarith⟩
  have f4 : d * e < e * e ↔ d < e :=
    ⟨fun h => by by_contra hc; have hc := Nat.le_of_not_lt hc; nlinarith, fun h => by nlinarith⟩
  simp only [Nat.mul_div_cancel_left e hd0, f1, f2, f3, f4]
  split_ifs <;> omega

theorem sum_g (n : ℕ) : ∑ d ∈ n.divisors, g n d = ∑ d ∈ n.divisors, d := by
  have h2 := Nat.sum_div_divisors n (fun x => if n < x * x then x else 0)
  beta_reduce at h2
  rw [Finset.sum_congr rfl (g_split n), Finset.sum_add_distrib, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> omega

theorem sigma_eq_sig (n k : ℕ) (hn : 0 < n) (hk : n ≤ k * k) :
    ArithmeticFunction.sigma 1 n = sig n k := by
  rw [ArithmeticFunction.sigma_one_apply, ← sum_g, sig_eq, ← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    exact Nat.mem_divisors.mpr ⟨hd.2, by omega⟩
  · intro d hd hnd
    have hdn := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hkd : k < d := by
      by_contra hc
      exact hnd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, by omega⟩, hdn⟩)
    have hlt : n < d * d := by nlinarith
    unfold g
    rw [if_neg (by omega), if_neg (by omega)]

def pows : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]

theorem pow_iff (n : ℕ) (hn : n ≤ 10000) : (∃ k < n + 1, n = 2 ^ k) ↔ n ∈ pows := by
  constructor
  · rintro ⟨k, -, rfl⟩
    have hk : k < 14 := by
      by_contra hc
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 14 ≤ k by omega)
      omega
    interval_cases k <;> simp [pows]
  · intro h
    simp only [pows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨6, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num⟩
    · exact ⟨9, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num⟩
    · exact ⟨11, by norm_num, by norm_num⟩
    · exact ⟨12, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num⟩

def okb (n : ℕ) : Bool :=
  decide ((if 2 * n ≤ sig n 100 + 1 then 1 else 0) =
    (if n ∈ pows then 1 else 0) + (if 2 * n ≤ sig n 100 then 1 else 0))

def allok (lo len : ℕ) : Bool := (List.range len).all fun i => okb (lo + i)

theorem blk (lo len : ℕ) (h : allok lo len = true) (n : ℕ) (h1 : lo ≤ n) (h2 : n < lo + len) :
    okb n = true := by
  have h3 := List.all_eq_true.mp h (n - lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_cancel' h1] at h3

def c0 : PLift (allok 1 1000 = true) := ⟨by decide +kernel⟩
def c1 : PLift (allok 1001 1000 = true) := ⟨by decide +kernel⟩
def c2 : PLift (allok 2001 1000 = true) := ⟨by decide +kernel⟩
def c3 : PLift (allok 3001 1000 = true) := ⟨by decide +kernel⟩
def c4 : PLift (allok 4001 1000 = true) := ⟨by decide +kernel⟩
def c5 : PLift (allok 5001 1000 = true) := ⟨by decide +kernel⟩
def c6 : PLift (allok 6001 1000 = true) := ⟨by decide +kernel⟩
def c7 : PLift (allok 7001 1000 = true) := ⟨by decide +kernel⟩
def c8 : PLift (allok 8001 1000 = true) := ⟨by decide +kernel⟩
def c9 : PLift (allok 9001 1000 = true) := ⟨by decide +kernel⟩

theorem fin : OMA.R_oeis_a378550_R1.H1 := by
  intro n h1 h2
  have hok : okb n = true := by
    have hc : (1 ≤ n ∧ n < 1001) ∨ (1001 ≤ n ∧ n < 2001) ∨ (2001 ≤ n ∧ n < 3001) ∨ (3001 ≤ n ∧ n < 4001) ∨ (4001 ≤ n ∧ n < 5001) ∨ (5001 ≤ n ∧ n < 6001) ∨ (6001 ≤ n ∧ n < 7001) ∨ (7001 ≤ n ∧ n < 8001) ∨ (8001 ≤ n ∧ n < 9001) ∨ (9001 ≤ n ∧ n < 10001) := by omega
    rcases hc with h | h | h | h | h | h | h | h | h | h
    · exact blk 1 1000 c0.down n (by omega) (by omega)
    · exact blk 1001 1000 c1.down n (by omega) (by omega)
    · exact blk 2001 1000 c2.down n (by omega) (by omega)
    · exact blk 3001 1000 c3.down n (by omega) (by omega)
    · exact blk 4001 1000 c4.down n (by omega) (by omega)
    · exact blk 5001 1000 c5.down n (by omega) (by omega)
    · exact blk 6001 1000 c6.down n (by omega) (by omega)
    · exact blk 7001 1000 c7.down n (by omega) (by omega)
    · exact blk 8001 1000 c8.down n (by omega) (by omega)
    · exact blk 9001 1000 c9.down n (by omega) (by omega)
  have hP := of_decide_eq_true hok
  unfold a pow2Ind nondefInd
  rw [sigma_eq_sig n 100 (by omega) (by omega)]
  simp only [pow_iff n (by omega)]
  exact hP

end OMA.A378550H1

theorem OMA.solution : OMA.R_oeis_a378550_R1.H1 := OMA.A378550H1.fin
