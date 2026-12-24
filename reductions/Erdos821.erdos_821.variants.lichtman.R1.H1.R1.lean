import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Sub-reduction of the fixed-exponent supply lemma `R1.H1` into
    (H1) the clean Lichtman density kernel, with an existential polylog
    power so the `O(1)` constant of Lichtman is not pinned, and
    (H2) the elementary asymptotic bridge that a fixed power of log is
    eventually dominated by `x ^ (1/1000000)`. The bridge `main`
    combines the two eventually-statements pointwise. -/

namespace OMA.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R1
open Finset Filter
open scoped Classical

/-- Clean Lichtman supply kernel: there is a polylog power `C` such that
    eventually there are at least `x / (log x)^C` primes `p ≤ x` whose
    shifts `p-1` are `x ^ (284312/1000000)`-smooth. -/
def H1 : Prop := ∃ C : ℕ, ∀ᶠ x : ℕ in atTop, ∃ P : Finset ℕ,
  (x:ℝ)/(Real.log x)^C ≤ P.card ∧ ∀ p ∈ P, p.Prime ∧ p≤x ∧
    ∀ q : ℕ, q.Prime → q ∣ p-1 → (q:ℝ) ≤ (x:ℝ)^((284312:ℝ)/1000000)

/-- Elementary asymptotic bridge: for every fixed polylog power `C`,
    eventually `x ^ (999999/1000000) ≤ x / (log x)^C`. -/
def H2 : Prop := ∀ C : ℕ, ∀ᶠ x : ℕ in atTop,
  (x:ℝ)^((999999:ℝ)/1000000) ≤ (x:ℝ)/(Real.log x)^C

theorem main : H1 → H2 → OMA.R_Erdos821_erdos_821_variants_lichtman_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos821_erdos_821_variants_lichtman_R1.H1
  obtain ⟨C, hC⟩ := h1
  filter_upwards [hC, h2 C] with x hx1 hineq
  obtain ⟨P, hcard, hQ⟩ := hx1
  exact ⟨P, hineq.trans hcard, hQ⟩

end OMA.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R1
