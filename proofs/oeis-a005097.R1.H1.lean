import OMAReductions.R_oeis_a005097_R1
import Mathlib

-- Step oeis-a005097.R1.H1

namespace OeisA005097H1
/-- A sound primality test; it finds the primes below 195364. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && Nat.blt n 195364 && Nat.beq (n.gcd (n - 1 - (n - 1 - 441)).factorial) 1
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h.1.1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h4 : m ≤ 441 := by nlinarith [h.1.2]
  have h5 : m < n := by nlinarith
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by omega : m ≤ n - 1 - (n - 1 - 441)))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
/-- The `a ≤ 179` with `2 a + 1` prime. -/
def xs : List ℕ :=
  [1, 2, 3, 5, 6, 8, 9, 11, 14, 15, 18, 20, 21, 23, 26, 29, 30, 33, 35, 36, 39, 41, 44, 48, 50, 51,
  53, 54, 56, 63, 65, 68, 69, 74, 75, 78, 81, 83, 86, 89, 90, 95, 96, 98, 99, 105, 111, 113, 114,
  116, 119, 120, 125, 128, 131, 134, 135, 138, 140, 141, 146, 153, 155, 156, 158, 165, 168, 173,
  174, 176, 179]
lemma W : (xs.all fun a => Nat.ble 1 a && Nat.ble a 179 && pb (2 * a + 1)) = true := by
  decide +kernel
/-- The test for one `n`: `2 (n - a) + 1` is prime for some `a` in `xs`. -/
def r (n : ℕ) : Bool :=
  xs.any fun a => Nat.blt a n && pb (2 * (n - a) + 1)
lemma T : ((List.range 97232).all fun k => r (2 + k)) = true := by
  decide +kernel
end OeisA005097H1
open OeisA005097H1 in
theorem OMA.solution : OMA.R_oeis_a005097_R1.H1 := fun n h1 h2 => by
  have h := List.all_eq_true.1 T (n - 2) (List.mem_range.2 (by omega))
  rw [show 2 + (n - 2) = n by omega] at h
  simp only [r, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨a, ha, b, c⟩ := h
  have w := List.all_eq_true.1 W a ha
  simp only [Bool.and_eq_true, Nat.ble_eq] at w
  exact ⟨a, n - a, w.1.2, ⟨w.1.1, L w.2⟩, ⟨by omega, L c⟩, by omega⟩
