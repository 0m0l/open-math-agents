import OMAReductions.R_mse_3206134_R2_H1_R2
import Mathlib

-- Step mse-3206134.R2.H1.R2.H1: hypothesis H1 of reduction mse-3206134.R2.H1.R2
-- From a <= 100 and ((n - 1) d - 1)^2 < 4a we get (n - 1) d <= 20, so 6 <= n <= 21 and 1 <= d <= 4.
-- The remaining 1367 progressions are checked by the kernel: each product is below 10^60 and its
-- decimal digit list (computed by a fuelled digit function, equal to Nat.digits) is not a palindrome.

namespace MSE3206134H1

/-- Decimal digits, least significant first, with fuel `f`. -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, m => if m = 0 then [] else m % 10 :: dg f (m / 10)

theorem dg_eq : ∀ f m : ℕ, m < 10 ^ f → dg f m = Nat.digits 10 m := by
  intro f
  induction f with
  | zero =>
    intro m hm
    have h0 : m = 0 := by simpa using hm
    subst h0
    simp [dg]
  | succ f ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0
      simp [dg]
    · have hlt : m / 10 < 10 ^ f := by
        rw [pow_succ] at hm
        omega
      have hd : dg (f + 1) m = m % 10 :: dg f (m / 10) := by
        simp [dg, h0]
      rw [hd, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih (m / 10) hlt]

/-- The product of the progression as a list product. -/
def prodAP (n a d : ℕ) : ℕ := ((List.range n).map (fun i => a + i * d)).prod

theorem prod_eq (n a d : ℕ) : ∏ i ∈ Finset.range n, (a + i * d) = prodAP n a d := by
  induction n with
  | zero => simp [prodAP]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    first
      | simp [prodAP, List.range_succ, List.prod_append]
      | (rw [prodAP, prodAP, List.range_succ, List.map_append, List.prod_append]
         simp)

/-- Bool checker over the finite box n < 22, d < 5, a < 101. -/
def chk : Bool :=
  (List.range 22).all fun n => (List.range 5).all fun d => (List.range 101).all fun a =>
    !(decide (6 ≤ n) && decide (0 < a) && decide (0 < d) && decide (((n - 1) * d - 1) ^ 2 < 4 * a)) ||
      (decide (prodAP n a d < 10 ^ 60) && ((dg 60 (prodAP n a d)).reverse != dg 60 (prodAP n a d)))

theorem hchk : chk = true := by decide +kernel

theorem key (n a d : ℕ) (hn22 : n < 22) (hd5 : d < 5) (ha101 : a < 101) (hn : 6 ≤ n) (ha : 0 < a)
    (hd : 0 < d) (h : ((n - 1) * d - 1) ^ 2 < 4 * a) :
    prodAP n a d < 10 ^ 60 ∧ (dg 60 (prodAP n a d)).reverse ≠ dg 60 (prodAP n a d) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk n
    (List.mem_range.mpr hn22)) d (List.mem_range.mpr hd5)) a (List.mem_range.mpr ha101)
  first
    | simpa [hn, ha, hd, h] using h1
    | (simp [hn, ha, hd, h] at h1
       exact ⟨h1.1, h1.2⟩)

end MSE3206134H1

theorem OMA.solution : OMA.R_mse_3206134_R2_H1_R2.H1 := by
  unfold OMA.R_mse_3206134_R2_H1_R2.H1
  intro n a d hn ha hd ha100 h
  have hm : (n - 1) * d - 1 < 20 := by
    by_contra hc
    rw [not_lt] at hc
    have h20 : 20 ^ 2 ≤ ((n - 1) * d - 1) ^ 2 := by
      first
        | exact Nat.pow_le_pow_left hc 2
        | nlinarith
    omega
  have h1 : n - 1 ≤ (n - 1) * d := by
    first
      | exact Nat.le_mul_of_pos_right (n - 1) hd
      | nlinarith
  have h5 : 5 * d ≤ (n - 1) * d := by
    first
      | exact Nat.mul_le_mul_right d (by omega)
      | nlinarith [show 5 ≤ n - 1 by omega]
  have hn' : n < 22 := by omega
  have hd' : d < 5 := by omega
  obtain ⟨hlt, hne⟩ := MSE3206134H1.key n a d hn' hd' (by omega) hn ha hd h
  unfold OMA.S_mse_3206134.IsPalindrome
  rw [MSE3206134H1.prod_eq, ← MSE3206134H1.dg_eq 60 _ hlt]
  exact hne
