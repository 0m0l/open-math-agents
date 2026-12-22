import OMAReductions.R_oeis_a350742_R1

/-!
# Reduction for `oeis-a350742.R1.H1` (Deep halving at `s.1 ≡ 7 mod 8`, `s.2 ≡ 0 mod 4`)

Target (`OMA.R_oeis_a350742_R1.H1`):
  `∀ B : ℕ, ∃ K : ℕ, ∀ t : ℕ, let s := step^[t] (1, 0); K ≤ s.2 → s.1 % 8 = 7 → s.2 % 4 = 0 → B ≤ ordCompl[2] (s.1 + (s.2 + 1) ^ 2)`

## Structural mechanism proved unconditionally here
1. **5-bit shallow-halving bound (`shallow_32`)**: For any natural `n` with `n % 32 ≠ 0`
   (i.e. `v₂(n) ≤ 4`), we prove `n ≤ 16 * ordCompl[2] n` directly from
   `OMA.R_oeis_a350742_R1.halve` and `OMA.R_oeis_a350742_R1.stop`.
2. **Unconditional elimination when the sum is not divisible by 32**: Whenever `16 * B ≤ s.2` and
   `(s.1 + (s.2 + 1)^2) % 32 ≠ 0` (covering both `v₂ = 3` and `v₂ = 4`), we have
   `16 * B ≤ s.2 ≤ (s.2 + 1)^2 ≤ s.1 + (s.2 + 1)^2 ≤ 16 * ordCompl[2] (s.1 + (s.2 + 1)^2)`,
   so `B ≤ ordCompl[2] (s.1 + (s.2 + 1)^2)` unconditionally!
3. **Clean mod-8 refinement**: The surviving `32 ∣ s.1 + (s.2 + 1)^2` events split by
   `s.2 % 8 ∈ {0, 4}` (where `(s.2 + 1)^2 % 32` is constrained by `s.2 % 8`).

## Remaining hypotheses
- `H1`: Deep halving (`32 ∣ s.1 + (s.2 + 1)^2`) when `s.2 % 8 = 0`.
- `H2`: Deep halving (`32 ∣ s.1 + (s.2 + 1)^2`) when `s.2 % 8 = 4`.
-/

namespace A350742R1H1Helpers

theorem shallow_32 (n : ℕ) (hn : n % 32 ≠ 0) : n ≤ 16 * ordCompl[2] n := by
  by_cases h1 : n % 2 = 0
  · rw [OMA.R_oeis_a350742_R1.halve n (by omega) h1]
    by_cases h2 : n / 2 % 2 = 0
    · rw [OMA.R_oeis_a350742_R1.halve _ (by omega) h2]
      by_cases h3 : n / 2 / 2 % 2 = 0
      · rw [OMA.R_oeis_a350742_R1.halve _ (by omega) h3]
        by_cases h4 : n / 2 / 2 / 2 % 2 = 0
        · rw [OMA.R_oeis_a350742_R1.halve _ (by omega) h4,
            OMA.R_oeis_a350742_R1.stop _ (by omega)]
          omega
        · rw [OMA.R_oeis_a350742_R1.stop _ h4]
          omega
      · rw [OMA.R_oeis_a350742_R1.stop _ h3]
        omega
    · rw [OMA.R_oeis_a350742_R1.stop _ h2]
      omega
  · rw [OMA.R_oeis_a350742_R1.stop _ h1]
    omega

end A350742R1H1Helpers

namespace OMA.R_oeis_a350742_R1_H1_R1

open OMA.S_oeis_a350742

/-- Deep halving (`32 ∣ s.1 + (s.2 + 1)^2`) at `s.2 ≡ 0 (mod 8)`. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ t : ℕ, let s := step^[t] (1, 0)
    K ≤ s.2 →
    s.2 % 8 = 0 →
    (s.1 + (s.2 + 1) ^ 2) % 32 = 0 →
    B ≤ ordCompl[2] (s.1 + (s.2 + 1) ^ 2)

/-- Deep halving (`32 ∣ s.1 + (s.2 + 1)^2`) at `s.2 ≡ 4 (mod 8)`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ t : ℕ, let s := step^[t] (1, 0)
    K ≤ s.2 →
    s.2 % 8 = 4 →
    (s.1 + (s.2 + 1) ^ 2) % 32 = 0 →
    B ≤ ordCompl[2] (s.1 + (s.2 + 1) ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a350742_R1.H1 := by
  intro h1 h2 B
  obtain ⟨K1, hK1⟩ := h1 B
  obtain ⟨K2, hK2⟩ := h2 B
  refine ⟨max (max K1 K2) (16 * B), ?_⟩
  intro t
  dsimp only
  intro hs h7 h4
  by_cases h32 : ((step^[t] (1, 0)).1 + ((step^[t] (1, 0)).2 + 1) ^ 2) % 32 = 0
  · by_cases h8 : (step^[t] (1, 0)).2 % 8 = 0
    · exact hK1 t (by omega) h8 h32
    · exact hK2 t (by omega) (by omega) h32
  · have hsh := A350742R1H1Helpers.shallow_32 _ h32
    have hsq : (step^[t] (1, 0)).2 ≤ ((step^[t] (1, 0)).2 + 1) ^ 2 := by nlinarith
    omega

end OMA.R_oeis_a350742_R1_H1_R1
