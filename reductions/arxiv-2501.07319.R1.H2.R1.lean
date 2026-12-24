-- Credit: @MBimrose
import OMAReductions.R_arxiv_2501_07319_R1

/-!
# Splitting the open core H2 of reductions/arxiv-2501.07319.R1.lean

The parent reduction reduces Conjecture A of arXiv:2501.07319 to `H1` (ordinary power
persistence, the theorem of Martinez-Bernal, Morey and Villarreal 2012) and `H2` (the
genuine homological-shift core, `G ≠ ⊥`, `1 ≤ i ≤ k`).

Inside `H2` three regimes behave very differently:

* `i > n`: there is no `i`-face at all (a face is an `i`-element subset of `Fin n`), hence
  `shiftIdeal J i = ⊥` for every `J`, and the inclusion is an equality of empty/`⊥`
  quotient spectra — a decidable bookkeeping branch.
* `i = 1`: the 1st homological strong persistence property, proved for edge ideals in the
  source paper (arXiv:2501.07319).
* `2 ≤ i ≤ n`: the only genuinely open regime.

This reduction isolates the first branch (`H1`, trivially provable, a new step) and the
second (`H2`, the source paper's theorem) from the open core (`H3`).
-/

namespace OMA.R_arxiv_2501_07319_R1_H2_R1

open OMA.S_arxiv_2501_07319

/-- The `i > n` branch: no `i`-faces exist, so both homological shift ideals are `⊥`. -/
def H1 : Prop := ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → n < i → 1 ≤ i → i ≤ k →
    associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ k) i) ⊆
      associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ (k + 1)) i)

/-- The `i = 1` branch: the 1st homological strong persistence property of the source
(arXiv:2501.07319, proved there for edge ideals). -/
def H2 : Prop := ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ),
    G ≠ ⊥ → 1 ≤ k →
    associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ k) 1) ⊆
      associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ (k + 1)) 1)

/-- The open core: homological degrees `2 ≤ i ≤ n` (so `n ≥ 2`) with `i ≤ k`. -/
def H3 : Prop := ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 2 ≤ i → i ≤ n → i ≤ k →
    associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ k) i) ⊆
      associatedToQuotient (shiftIdeal ((edgeIdeal K G) ^ (k + 1)) i)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2501_07319_R1.H2 := by
  intro h1 h2 h3 n K inst G i k hG hi hik
  by_cases hgt : n < i
  · exact h1 n K G i k hG hgt hi hik
  · push Not at hgt
    by_cases hone : i = 1
    · rw [hone] at hik ⊢
      exact h2 n K G k hG hik
    · exact h3 n K G i k hG (by omega) hgt hik

end OMA.R_arxiv_2501_07319_R1_H2_R1
