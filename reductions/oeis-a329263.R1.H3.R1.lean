import OMAReductions.R_oeis_a329263_R1

-- Reduction oeis-a329263.R1.H3.R1 of step oeis-a329263.R1.H2
-- Credit: @MBimrose; generic descent machinery
-- copied with credit from the merged reduction `reductions/oeis-a329263.R1.H4.R1.lean` (or PR #135384).

/-!
H3 (step of the merged reduction `oeis-a329263.R1`): every start `y ≥ 2`
with `y % 512` in the 98-class list `L2` (`≡ 5,6 (mod 8)` classes) reaches a smaller
value under `f n = if n % 8 = 0 then n / 8 else 8 * (n / 8 + n + 1)`.

Everything already kernel-checked in the merged reduction `oeis-a329263.R1.H4.R1` is
copied below (with credit): every start `2 ≤ n < 888` descends (`descent_small`) and a
prefix of `18*m` accelerated steps containing `m` division steps forces descent
(`descent_of_div_rate`).  What remains is exactly the low-division-rate case, split by the
number of divisions in the first 36 accelerated steps: H1 is the `c 36 y = 0` case, H2 the
`c 36 y = 1` case (the low-rate condition forces `c 36 y < 2`).

A residue-class descent modulo 512 cannot remove H1/H2: the affine trace of the orbit of `512*s + ρ` is
only valid through three division steps (the coefficient loses a factor of 8 at every
division branch), so division positions deeper in an orbit are not determined by `y % 512`.
-/

namespace OMA.R_oeis_a329263_R1_H3_R1

open OMA.S_oeis_a329263
open Finset
open scoped BigOperators

lemma two_steps (n : ℕ) (hn : n % 8 ≠ 0) : (f^[2]) n = n + n / 8 + 1 := by
  show f (f n) = _
  have h : f n = 8 * (n + n / 8 + 1) := by
    rw [f, if_neg hn]
    congr 1
    omega
  rw [h, f, if_pos (by omega)]
  omega

section

variable (a : ℕ → ℕ) (ha : ∀ x, a x = if x % 8 = 0 then x / 8 else x + x / 8 + 1)
variable (c : ℕ → ℕ → ℕ)
variable (hc0 : ∀ n, c 0 n = 0)
variable (hcS : ∀ k n, c (k + 1) n = c k n + if (a^[k]) n % 8 = 0 then 1 else 0)

include ha in
theorem acc_iter_is_original (k n : ℕ) : ∃ t, (f^[t]) n = (a^[k]) n := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    rw [Function.iterate_succ_apply' a k n]
    rw [ha]
    split_ifs with h
    · refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply' f t n, ht, f, if_pos h]
    · refine ⟨2 + t, ?_⟩
      rw [Function.iterate_add_apply, ht]
      exact two_steps _ h

include hc0 hcS in
theorem divCount_le (k n : ℕ) : c k n ≤ k := by
  induction k with
  | zero => simp [hc0]
  | succ k ih =>
    rw [hcS]
    split_ifs <;> omega

include ha hc0 hcS in
theorem acc_iter_bound (k n : ℕ) (h : ∀ i < k, 888 ≤ (a^[i]) n) :
    128 ^ k * ((a^[k]) n + 8) ≤
      17 ^ (c k n) * 144 ^ (k - c k n) * (n + 8) := by
  induction k with
  | zero => simp [hc0]
  | succ k ih =>
    have hb := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hm := h k (Nat.lt_succ_self k)
    have hd := divCount_le a c hc0 hcS k n
    rw [Function.iterate_succ_apply' a k n, pow_succ 128, hcS]
    by_cases hz : (a^[k]) n % 8 = 0
    · rw [if_pos hz, show k + 1 - (c k n + 1) = k - c k n by omega,
        pow_succ 17]
      have hs : 128 * (a ((a^[k]) n) + 8) ≤ 17 * ((a^[k]) n + 8) := by
        rw [ha, if_pos hz]
        omega
      calc
        _ = 128 ^ k * (128 * (a ((a^[k]) n) + 8)) := by ring
        _ ≤ 128 ^ k * (17 * ((a^[k]) n + 8)) := Nat.mul_le_mul_left _ hs
        _ = 17 * (128 ^ k * ((a^[k]) n + 8)) := by ring
        _ ≤ 17 * (17 ^ (c k n) * 144 ^ (k - c k n) * (n + 8)) :=
          Nat.mul_le_mul_left _ hb
        _ = _ := by ring
    · simp only [if_neg hz, Nat.add_zero]
      rw [show k + 1 - c k n = k - c k n + 1 by omega, pow_succ 144]
      have hs : 128 * (a ((a^[k]) n) + 8) ≤ 144 * ((a^[k]) n + 8) := by
        rw [ha, if_neg hz]
        omega
      calc
        _ = 128 ^ k * (128 * (a ((a^[k]) n) + 8)) := by ring
        _ ≤ 128 ^ k * (144 * ((a^[k]) n + 8)) := Nat.mul_le_mul_left _ hs
        _ = 144 * (128 ^ k * ((a^[k]) n + 8)) := by ring
        _ ≤ 144 * (17 ^ (c k n) * 144 ^ (k - c k n) * (n + 8)) :=
          Nat.mul_le_mul_left _ hb
        _ = _ := by ring

private theorem product_small (m d : ℕ) (hm : 0 < m) (hd : m ≤ d)
    (hk : d ≤ 18 * m) :
    17 ^ d * 144 ^ (18 * m - d) < 128 ^ (18 * m) := by
  let e := d - m
  have he : d = m + e := by dsimp [e]; omega
  have hs : e + (18 * m - d) = 17 * m := by dsimp [e]; omega
  have hfactor : (17 : ℕ) * 144 ^ 17 < 128 ^ 18 := by decide +kernel
  have hp : (17 : ℕ) ^ d = 17 ^ m * 17 ^ e := by rw [← pow_add, ← he]
  calc
    _ = 17 ^ m * (17 ^ e * 144 ^ (18 * m - d)) := by rw [hp, Nat.mul_assoc]
    _ ≤ 17 ^ m * (144 ^ e * 144 ^ (18 * m - d)) := by
      gcongr
      decide
    _ = (17 * 144 ^ 17) ^ m := by rw [← pow_add, hs, mul_pow, pow_mul]
    _ < (128 ^ 18) ^ m := Nat.pow_lt_pow_left hfactor (by omega)
    _ = _ := by rw [pow_mul]

include ha hc0 hcS in
/-- At least one division per eighteen moves on a prefix of length `18*m` forces a drop. -/
theorem descent_of_div_rate (n m : ℕ) (hn : 888 ≤ n) (hm : 0 < m)
    (hd : m ≤ c (18*m) n) : ∃ k, (f^[k]) n < n := by
  by_contra! h
  have hb (i : ℕ) : n ≤ (a^[i]) n := by
    obtain ⟨t, ht⟩ := acc_iter_is_original a ha i n
    rw [← ht]
    exact h t
  have hs := acc_iter_bound a ha c hc0 hcS (18*m) n (fun i _ => hn.trans (hb i))
  have hlt := Nat.mul_lt_mul_of_pos_right
    (product_small _ _ hm hd (divCount_le a c hc0 hcS _ n)) (by omega : 0 < n + 8)
  have hge := Nat.mul_le_mul_left (128 ^ (18*m)) (Nat.add_le_add_right (hb (18*m)) 8)
  exact (not_lt_of_ge hge) (hs.trans_lt hlt)

end

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem smallCertificate :
    ((List.range 886).all (fun i => (List.range 164).any
      (fun k => decide ((f^[k]) (i + 2) < i + 2)))) = true := by
  decide +kernel

theorem descent_small (n : ℕ) (hn : 2 ≤ n) (hs : n < 888) : ∃ k, (f^[k]) n < n := by
  have h := List.all_eq_true.mp smallCertificate (n-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn] at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  exact ⟨k, of_decide_eq_true hk⟩

/-- Low-rate H3 starts with no division in the first 36 accelerated steps. -/
def H1 : Prop :=
  let a := (fun x : ℕ => if x % 8 = 0 then x / 8 else x + x / 8 + 1)
  let c := (fun (k n : ℕ) => ∑ i ∈ range k, if (a^[i]) n % 8 = 0 then 1 else 0)
  ∀ y : ℕ, 888 ≤ y → y % 512 ∈ ([5, 13, 22, 29, 30, 38, 45, 46, 53, 54, 61, 62, 70, 77, 86, 93, 101, 102, 109, 110, 117, 118, 125, 133, 134, 141, 150, 158, 165, 166, 173, 174, 181, 182, 190, 197, 198, 205, 221, 222, 229, 230, 237, 238, 245, 253, 254, 261, 262, 269, 278, 285, 286, 293, 294, 301, 302, 310, 317, 318, 325, 326, 333, 342, 349, 350, 357, 358, 365, 373, 374, 381, 382, 389, 390, 397, 406, 413, 414, 421, 422, 430, 437, 438, 445, 446, 453, 454, 470, 477, 478, 485, 493, 494, 501, 502, 509, 510] : List ℕ) →
    (∀ m : ℕ, 0 < m → c (18 * m) y < m) → c 36 y = 0 → ∃ k, (f^[k]) y < y

/-- Low-rate H3 starts with exactly one division in the first 36 accelerated steps. -/
def H2 : Prop :=
  let a := (fun x : ℕ => if x % 8 = 0 then x / 8 else x + x / 8 + 1)
  let c := (fun (k n : ℕ) => ∑ i ∈ range k, if (a^[i]) n % 8 = 0 then 1 else 0)
  ∀ y : ℕ, 888 ≤ y → y % 512 ∈ ([5, 13, 22, 29, 30, 38, 45, 46, 53, 54, 61, 62, 70, 77, 86, 93, 101, 102, 109, 110, 117, 118, 125, 133, 134, 141, 150, 158, 165, 166, 173, 174, 181, 182, 190, 197, 198, 205, 221, 222, 229, 230, 237, 238, 245, 253, 254, 261, 262, 269, 278, 285, 286, 293, 294, 301, 302, 310, 317, 318, 325, 326, 333, 342, 349, 350, 357, 358, 365, 373, 374, 381, 382, 389, 390, 397, 406, 413, 414, 421, 422, 430, 437, 438, 445, 446, 453, 454, 470, 477, 478, 485, 493, 494, 501, 502, 509, 510] : List ℕ) →
    (∀ m : ℕ, 0 < m → c (18 * m) y < m) → c 36 y = 1 → ∃ k, (f^[k]) y < y

theorem main : H1 → H2 → OMA.R_oeis_a329263_R1.H3 := by
  intro h1 h2 n hn hr
  by_cases hs : n < 888
  · exact descent_small n hn hs
  have hlo : 888 ≤ n := by omega
  let a := (fun x : ℕ => if x % 8 = 0 then x / 8 else x + x / 8 + 1)
  let c := (fun (k n : ℕ) => ∑ i ∈ range k, if (a^[i]) n % 8 = 0 then 1 else 0)
  by_cases hslow : ∀ m : ℕ, 0 < m → c (18 * m) n < m
  · have hd : c 36 n < 2 := hslow 2 (by decide)
    by_cases hz : c 36 n = 0
    · exact h1 n hlo hr hslow hz
    · have hone : c 36 n = 1 :=
        Nat.le_antisymm (Nat.le_of_lt_succ hd) (Nat.pos_of_ne_zero hz)
      exact h2 n hlo hr hslow hone
  · push Not at hslow
    obtain ⟨m, hm, hd⟩ := hslow
    by_contra hnd
    exact hnd (descent_of_div_rate a (fun _ => rfl) c (fun u => by simp [c])
      (fun k u => sum_range_succ _ k) n m hlo hm hd)

end OMA.R_oeis_a329263_R1_H3_R1
