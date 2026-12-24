import OMAStatements.S_oeis_a295320
import Mathlib

/-!
# A295320: Barker's recurrence

Same argument as the merged proof (closed form by induction in ℚ, then substitution), with the
two parity classes handled uniformly. Writing s for the parity selector and K for the number of
selected i ≤ m, the selected terms are i = 2j − s (j = 1..K), whose sum is `F n K s` below.
For a(x) one has s = (x+1) mod 2 and K = x/4 = (x − x mod 4)/4, so along n, n−4, n−8, n−12 the
values are a cubic in n with leading coefficient 1/24 and fixed lower coefficients; the third
difference with step 4 is the same constant for both residue classes, so `ring` closes the
recurrence once `Nat.add_mod` identifies the residues.
-/

namespace PA295320

def F (n K s : ℚ) : ℚ := n * (K * (K + 1) - s * K) - 2 * K * (K + 1) * (2 * K + 1) / 3 + 2 * s * K * (K + 1) - s ^ 2 * K

theorem S (n m s : ℕ) (hs : s < 2) (hm : m ≤ n) :
    ((∑ i ∈ Finset.Icc 1 m, i * (n - i) * ((i + s + 1) % 2) : ℕ) : ℚ) = F n ((m + s) / 2 : ℕ) s := by
  induction m with
  | zero => simp [F, show s / 2 = 0 by omega]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega), Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (show m + 1 ≤ n by omega)]
    rcases Nat.mod_two_eq_zero_or_one (m + s) with h | h
    · rw [show (m + 1 + s + 1) % 2 = 0 by omega, show (m + 1 + s) / 2 = (m + s) / 2 by omega]
      simp
    · have e : (m : ℚ) + 1 + s = 2 * ((m + s) / 2 : ℕ) + 2 := by norm_cast; omega
      rw [show (m + 1 + s + 1) % 2 = 1 by omega, show (m + 1 + s) / 2 = (m + s) / 2 + 1 by omega]
      simp only [F]
      push_cast
      linear_combination (n - m - 3 + s - 2 * ((m + s) / 2 : ℕ) : ℚ) * e

theorem closed (x : ℕ) :
    (OMA.S_oeis_a295320.a x : ℚ) = F x ((x - (x % 4 : ℕ)) / 4) ((x + 1) % 2 : ℕ) := by
  rw [show ((x : ℚ) - (x % 4 : ℕ)) / 4 = (((x - 1) / 2 + (x + 1) % 2) / 2 : ℕ) by
    rw [div_eq_iff (by norm_num), sub_eq_iff_eq_add]; norm_cast; omega, ← S x _ _ (by omega) (by omega)]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by simp at hi; congr 1; omega)

end PA295320

theorem OMA.solution : type_of% @OMA.S_oeis_a295320.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  qify
  simp [PA295320.closed, PA295320.F, Nat.add_mod]
  ring
