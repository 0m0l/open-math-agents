import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Peel the eventual exponent-packaging off Lichtman Thm 1.1 (arXiv 2211.09641).
-- H1 is the canonical count-form smooth shifted primes core; H2 is the elementary
-- comparison x ^ (999999/1000000) <= x / (log x) ^ k, true eventually for every k.

namespace OMA.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R2

open Filter

/-- Count-form of Lichtman's smooth shifted primes theorem: for some polylog power `k`,
eventually there is a set `P` of primes `p <= x` with `p-1` being `x ^ (284312/1000000)`-smooth
and `|P| >= x / (log x) ^ k`. -/
def H1 : Prop := ∃ k : ℕ, ∀ᶠ x : ℕ in atTop, ∃ P : Finset ℕ,
  (x:ℝ) / Real.log (x:ℝ) ^ k ≤ (P.card : ℝ) ∧ ∀ p ∈ P, p.Prime ∧ p≤x ∧
    ∀ q : ℕ, q.Prime → q ∣ p-1 → (q:ℝ) ≤ (x:ℝ)^((284312:ℝ)/1000000)

/-- Elementary comparison: for every polylog power `k`, eventually
`x ^ (999999/1000000) <= x / (log x) ^ k`. -/
def H2 : Prop := ∀ k : ℕ, ∀ᶠ x : ℕ in atTop,
  (x:ℝ)^((999999:ℝ)/1000000) ≤ (x:ℝ) / Real.log (x:ℝ) ^ k

theorem main : H1 → H2 → OMA.R_Erdos821_erdos_821_variants_lichtman_R1.H1 := by
  rintro ⟨k, hk⟩ h2
  unfold OMA.R_Erdos821_erdos_821_variants_lichtman_R1.H1
  filter_upwards [hk, h2 k] with x hx hcomp
  obtain ⟨P, hP, hsmooth⟩ := hx
  exact ⟨P, le_trans hcomp hP, hsmooth⟩

end OMA.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R2
