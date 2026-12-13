import OMAReductions.R_Erdos628_erdos_628_R1_H2_R1

-- Reduction Erdos628.erdos_628.R1.H2.R1.H1.R1 of step Erdos628.erdos_628.R1.H2.R1.H1
-- Credit: @EN1AK

/-!
Split the clique-containing critical case by the distance between the two requested
chromatic numbers.  The first range is the one covered by Theorem 1.10 of Longbrake
and Tariq, arXiv:2406.15164.  The second isolates the genuinely wide-range remainder.
-/

namespace OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

/-- The narrow range, where `k ≤ 2*a+1`. -/
def H1 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    G.chromaticNumber = (k : ℕ∞) → G.CliqueFree k →
    (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < (k : ℕ∞)) →
    ∀ a b : ℕ, 3 ≤ a → a ≤ b → a + b = k + 1 →
    G.CliqueFree b → (¬ G.CliqueFree a) →
    (∀ s : Finset (Fin n), G.IsNClique a s →
      b - 1 ≤ (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card) →
    k ≤ 2 * a + 1 →
    ∃ s : Set (Fin n), (G.induce s).chromaticNumber ≥ (a : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞)

/-- The complementary wide range. -/
def H2 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    G.chromaticNumber = (k : ℕ∞) → G.CliqueFree k →
    (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < (k : ℕ∞)) →
    ∀ a b : ℕ, 3 ≤ a → a ≤ b → a + b = k + 1 →
    G.CliqueFree b → (¬ G.CliqueFree a) →
    (∀ s : Finset (Fin n), G.IsNClique a s →
      b - 1 ≤ (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card) →
    2 * a + 2 ≤ k →
    ∃ s : Set (Fin n), (G.induce s).chromaticNumber ≥ (a : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞)

theorem main : H1 → H2 → OMA.R_Erdos628_erdos_628_R1_H2_R1.H1 := by
  intro narrow wide n k G hχ hk hcrit a b ha hab hsum hfreeB hnotfreeA hcommon
  by_cases h : k ≤ 2 * a + 1
  · exact narrow n k G hχ hk hcrit a b ha hab hsum hfreeB hnotfreeA hcommon h
  · exact wide n k G hχ hk hcrit a b ha hab hsum hfreeB hnotfreeA hcommon (by omega)

end OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1
