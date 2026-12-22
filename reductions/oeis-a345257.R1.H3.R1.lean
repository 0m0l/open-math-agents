import OMAReductions.R_oeis_a345257_R1

/-!
# Reduction of OEIS A345257.R1.H3

Reduces the optimality of `tiefenbruck` over all measurable strategies `alice bob : Hats → ℕ`
to two clean, independent obligations:

1. `H1`: finite-coordinate cylinder approximation — every measurable strategy pair can be
   upper-bounded within any `ε > 0` by a finite-horizon strategy pair `f g : (Fin N → Bool) → Fin N`.
2. `H2`: purely finitary combinatorial optimality bound — no finite-`N` strategy pair beats
   `winProbability tiefenbruck tiefenbruck`.

`main` closes via `ENNReal.le_of_forall_pos_le_add`.
-/

namespace OMA.R_oeis_a345257_R1_H3_R1

open OMA.S_oeis_a345257 MeasureTheory
open scoped ENNReal

/-- Any measurable strategy pair can be approximated within `ε > 0` by finite-`N` strategies. -/
def H1 : Prop :=
  ∀ alice bob : Hats → ℕ, Measurable alice → Measurable bob →
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (N : ℕ) (f g : (Fin N → Bool) → Fin N),
        winProbability alice bob ≤
          ((Finset.univ.filter (fun p : (Fin N → Bool) × (Fin N → Bool) =>
            p.1 (f p.2) = true ∧ p.2 (g p.1) = true)).card : ℝ≥0∞) / 4 ^ N + ε

/-- Purely finitary optimality bound for finite-horizon strategies on `Fin N → Bool`. -/
def H2 : Prop :=
  ∀ (N : ℕ) (f g : (Fin N → Bool) → Fin N),
    ((Finset.univ.filter (fun p : (Fin N → Bool) × (Fin N → Bool) =>
      p.1 (f p.2) = true ∧ p.2 (g p.1) = true)).card : ℝ≥0∞) / 4 ^ N ≤
      winProbability tiefenbruck tiefenbruck

theorem main : H1 → H2 → OMA.R_oeis_a345257_R1.H3 := by
  intro h1 h2 alice bob ha hb
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨N, f, g, hbound⟩ := h1 alice bob ha hb ε (ENNReal.coe_pos.mpr hε)
  exact hbound.trans (add_le_add (h2 N f g) le_rfl)

end OMA.R_oeis_a345257_R1_H3_R1
