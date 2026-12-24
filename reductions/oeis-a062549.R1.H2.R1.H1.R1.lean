import OMAReductions.R_oeis_a062549_R1_H2_R1

/-!
Extend the parent's prime-square certificate from 251 to 383. The
computation checks every index before modular stabilization for each
new prime. The checker's correctness is the parent's scan_sound lemma.
Source: https://oeis.org/A062549
-/

namespace OMA.R_oeis_a062549_R1_H2_R1_H1_R1

open OMA.S_oeis_a062549 OMA.R_oeis_a062549_R1_H2_R1

private def scan (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | i+1, j, f, s =>
    (s != 0) && scan m i (j+1) (f*(j+1)%m) ((s+f*(j+1))%m)

private def checkPrime (p : ℕ) : Prop :=
  p.Prime → scan (p^2) (2*p) 0 1 1 = true

private instance (p : ℕ) : Decidable (checkPrime p) := by
  unfold checkPrime
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block₀ : ∀ i : Fin 44, checkPrime (252 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block₁ : ∀ i : Fin 44, checkPrime (296 + i.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block₂ : ∀ i : Fin 44, checkPrime (340 + i.val) := by decide +kernel

private theorem checkedPrime (p : ℕ) (lo : 251 < p) (hi : p ≤ 383) :
    checkPrime p := by
  by_cases h : p < 296
  · simpa [show 252 + (p - 252) = p by omega] using block₀ ⟨p - 252, by omega⟩
  by_cases h' : p < 340
  · simpa [show 296 + (p - 296) = p by omega] using block₁ ⟨p - 296, by omega⟩
  · simpa [show 340 + (p - 340) = p by omega] using block₂ ⟨p - 340, by omega⟩

theorem noSquareInWindow (p j : ℕ) (hp : p.Prime) (lo : 251 < p)
    (hi : p ≤ 383) (hj : j < 2*p) : ¬ p^2 ∣ S j := by
  have h := checkedPrime p lo hi hp
  have one : 1 < p^2 := by nlinarith [hp.two_le]
  have init : scan (p^2) (2*p) 0 (Nat.factorial 0 % p^2) (S 0 % p^2) = true := by
    simpa only [show S 0 = 1 by decide, Nat.factorial_zero, Nat.mod_eq_of_lt one] using h
  simpa only [Nat.zero_add] using
    scan_sound (p^2) (scan (p^2)) (fun _ _ _ _ => rfl) (2*p) 0 init j hj

/-- Before stabilization, only largest prime factors above 383 remain. -/
def H1 : Prop := ∀ n : ℕ, 2 < n →
  let p := largestPrimeFactor (S n)
  383 < p → n < 2*p-1 → ¬ p^2 ∣ S n

/-- At and after stabilization, only the single endpoint needs checking. -/
def H2 : Prop := ∀ n : ℕ, 2 < n →
  let p := largestPrimeFactor (S n)
  383 < p → 2*p-1 ≤ n → ¬ p^2 ∣ S (2*p-1)

theorem main : H1 → H2 → OMA.R_oeis_a062549_R1_H2_R1.H1 := by
  intro early late n hn p hlo
  by_cases hp : p ≤ 383
  · have pPrime : p.Prime :=
      (largest_spec (Nat.le_of_dvd (S_positive n) (S_even (by omega)))).1
    have hj : min n (2*p-1) < 2*p :=
      lt_of_le_of_lt (min_le_right _ _) (by omega)
    exact noSquareInWindow p _ pPrime hlo hp hj
  · by_cases h : n < 2*p-1
    · rw [min_eq_left h.le]
      exact early n hn (by omega) h
    · rw [min_eq_right (by omega : 2*p-1 ≤ n)]
      exact late n hn (by omega) (by omega)

end OMA.R_oeis_a062549_R1_H2_R1_H1_R1
