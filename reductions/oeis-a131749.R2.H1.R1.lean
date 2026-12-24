import OMAReductions.R_oeis_a131749_R2

-- Reduction of oeis-a131749.R2.H1
-- Credit: @bmbernie
-- A ternary bound at quarter depth and a barrier computed from parity alone.
-- A hypothetical 2 at half depth must trace back through even entries only.

namespace OMA.R_oeis_a131749_R2_H1_R1

open OMA.S_oeis_a131749

/-- Control the magnitudes only down to the alphabet {0,1,2}. -/
def H1 : Prop :=
  ∀ power : ℕ, let w := 64 * 2 ^ power
    ∀ j : ℕ, w ≤ j → j + w / 4 ≤ 2 * w → table (w / 4) j ≤ 2

/-- Start with the low bits of the semiprimes and iterate adjacent XOR.
Every backwards path from half depth to quarter depth encounters a one. -/
def H2 : Prop :=
  ∀ bit : ℕ → ℕ → ℕ,
    (∀ j, bit 0 j = Nat.nth IsSemiprime j % 2) →
    (∀ i j, bit (i + 1) j = (bit i j + bit i (j + 1)) % 2) →
    ∀ power : ℕ, let w := 64 * 2 ^ power
      ∀ path : ℕ → ℕ, w ≤ path 0 → path 0 + w / 2 ≤ 2 * w →
        (∀ t < w / 4, path (t + 1) = path t ∨ path (t + 1) = path t + 1) →
        ∃ t ≤ w / 4, bit (w / 2 - t) (path t) = 1

lemma ternary_cone {w : ℕ}
    (initial : ∀ j, w ≤ j → j + w / 4 ≤ 2 * w → table (w / 4) j ≤ 2)
    (i : ℕ) (hi : w / 4 ≤ i) :
    ∀ j, w ≤ j → j + i ≤ 2 * w → table i j ≤ 2 := by
  induction i, hi using Nat.le_induction with
  | base => exact initial
  | succ i _ ih =>
    intro j hj hji
    have hl := ih j hj (by omega)
    have hr := ih (j + 1) (by omega) (by omega)
    change Nat.dist (table i (j + 1)) (table i j) ≤ 2
    unfold Nat.dist
    omega

theorem main : H1 → H2 → OMA.R_oeis_a131749_R2.H1 := by
  intro bound barrier power
  let w := 64 * 2 ^ power
  have hw : 64 ≤ w := by
    have hp : 0 < 2 ^ power := by positivity
    dsimp [w]
    omega
  have step (i j : ℕ) : table (i + 1) j % 2 =
      (table i j % 2 + table i (j + 1) % 2) % 2 := by
    change Nat.dist (table i (j + 1)) (table i j) % 2 = _
    unfold Nat.dist
    omega
  refine ⟨w / 2, le_rfl, ?_⟩
  intro j hj hfit
  change w ≤ j at hj
  change j + w / 2 ≤ 2 * w at hfit
  by_contra! large
  obtain ⟨path, start, move⟩ := OMA.R_oeis_a131749_R2.ancestral_path (w / 2 - 1) j
  have stay : ∀ t < w / 4, path (t + 1) = path t ∨ path (t + 1) = path t + 1 :=
    fun t ht ↦ (move t (by omega)).1
  obtain ⟨t, ht, odd⟩ := barrier (fun i k ↦ table i k % 2) (fun _ ↦ rfl) step power path
    (by change w ≤ path 0; omega) (by change path 0 + w / 2 ≤ 2 * w; omega) stay
  change table (w / 2 - t) (path t) % 2 = 1 at odd
  change t ≤ w / 4 at ht
  have trace (s : ℕ) (hs : s ≤ w / 4) :
      j ≤ path s ∧ path s ≤ j + s ∧ 1 < table (w / 2 - s) (path s) := by
    induction s with
    | zero => simpa [start] using large
    | succ s ih =>
      obtain ⟨lo, hi, big⟩ := ih (by omega)
      obtain ⟨moves, cost⟩ := move s (by omega)
      rw [show w / 2 - 1 + 1 = w / 2 by omega,
        show w / 2 - 1 - s = w / 2 - (s + 1) by omega] at cost
      exact ⟨by omega, by omega, by omega⟩
  obtain ⟨lo, hi, big⟩ := trace t ht
  have small := ternary_cone (w := w) (bound power) (w / 2 - t) (by omega)
    (path t) (by omega) (by omega)
  omega

end OMA.R_oeis_a131749_R2_H1_R1
