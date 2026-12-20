import OMAStatements.S_oeis_a302334

/-!
# A smooth approximation and a binomial kernel for A302334

H1 follows on paper by taking the midpoint of the Dusart and
Rosser–Schoenfeld envelopes and continuing it below 20 by its tangent.
H2 is a distributional inequality independent of the primes. The
quadratic binomial score and its fourth-moment bound suffice. H3 is
a finite calculation with natural numbers.

Credit: @vubui
-/

namespace OMA.R_oeis_a302334_R2
open Finset OMA.S_oeis_a302334

/-- Smooth approximation of the zero-indexed sequence of primes. -/
def H1 : Prop := ∃ g : ℕ → ℝ,
  (∀ k, |g (k+2)-2*g (k+1)+g k| ≤ 1/10) ∧
  ∀ k, |(Nat.nth Nat.Prime k:ℝ)-g k| ≤ (k+1)/4 + 120*2^19*(1/2:ℝ)^k

/-- Smoothing any data within this envelope controls the real curvature. -/
def H2 : Prop := ∀ f g : ℕ → ℝ,
  (∀ k, |g (k+2)-2*g (k+1)+g k| ≤ 1/10) →
  (∀ k, |f k-g k| ≤ (k+1)/4 + 120*2^19*(1/2:ℝ)^k) →
  let B (n : ℕ) := (∑ k ∈ range (2*n-2+1), ((2*n-2).choose k:ℝ)*f k) / 2^(2*n-2)
  ∀ n : ℕ, 48 ≤ n → |B (n+2)-2*B (n+1)+B n| ≤ 1

/-- The 47 initial integer second differences, computed from their defining rows. -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n → n < 48 →
  -2 ≤ (a (n+2):ℤ)-2*(a (n+1):ℤ)+a n ∧ (a (n+2):ℤ)-2*(a (n+1):ℤ)+a n ≤ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a302334.main := by
  intro envelope kernel small n hn
  by_cases low : n < 48
  · exact small n hn low
  obtain ⟨g, smooth, close⟩ := envelope
  let B (j : ℕ) := (∑ k ∈ range (2*j-2+1), ((2*j-2).choose k:ℝ)*(Nat.nth Nat.Prime k:ℝ)) /
    2^(2*j-2)
  have h : |B (n+2)-2*B (n+1)+B n| ≤ 1 :=
    kernel (fun k => (Nat.nth Nat.Prime k:ℝ)) g smooth close n (by omega)
  have rounded (j : ℕ) : (a j:ℤ) = ⌊B j⌋ := by
    let m := 2*j-2
    let top := ∑ k ∈ range (m+1), m.choose k * Nat.nth Nat.Prime k
    have eqn : B j = (top:ℝ) / ((2^m:ℕ):ℝ) := by simp [B,top,m,Nat.cast_sum]
    rw [eqn, Int.floor_div_natCast, Int.floor_natCast]
    change ((top / 2^m : ℕ):ℤ) = (top:ℤ) / ((2^m:ℕ):ℤ)
    exact Int.natCast_ediv ..
  have hb (j : ℕ) : ((a j:ℤ):ℝ) ≤ B j ∧ B j < ((a j:ℤ):ℝ)+1 := by
    rw [rounded]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have h0 := hb n
  have h1 := hb (n+1)
  have h2 := hb (n+2)
  rw [abs_le] at h
  have lo : (-3:ℝ) < ((a (n+2):ℤ):ℝ) - 2*((a (n+1):ℤ):ℝ) + ((a n:ℤ):ℝ) := by linarith
  have hi : ((a (n+2):ℤ):ℝ) - 2*((a (n+1):ℤ):ℝ) + ((a n:ℤ):ℝ) < 3 := by linarith
  have l : (-3:ℤ) < (a (n+2):ℤ) - 2*(a (n+1):ℤ) + (a n:ℤ) := by exact_mod_cast lo
  have r : (a (n+2):ℤ) - 2*(a (n+1):ℤ) + (a n:ℤ) < 3 := by exact_mod_cast hi
  omega

end OMA.R_oeis_a302334_R2
