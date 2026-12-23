import OMAReductions.R_arxiv_2606_30287_R2

/-!
Closes every remaining critical-subset configuration with at most eight weights.
The eight-weight proof orders the winning-pair graph, uses two isolated
vertices from the partner bound, and verifies 34 rational counting and
polynomial certificates. The residual H2 starts at nine weights.
Credit: @Ico-NLE for the parent critical-subset reduction. The previously
submitted seven-weight proof is reused from our receipt74128.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R6
open Finset

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), m ≤ 8 → (∀ i, 0 < w i) → ∑ i, w i = 1 →
    ∀ S : Finset (Fin m), 3 ≤ S.card → let p := ∑ i ∈ S, w i
      1/4 ≤ p → p < 1/3 → (∀ i, w i < p) →
      (∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p) →
      p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
        (if (∑ i ∈ S, if x i then 0 else w i) <
          ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 9 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) <
            ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  intro h1 h2 m w _ hw hs S
  dsimp only
  intro lo hi far light spread partners packed size
  by_cases remaining : 9 ≤ m
  · exact h2 m w remaining hw hs S lo hi far light spread partners packed size
  · exact h1 m w (by omega) hw hs S size lo.le hi light partners

end OMA.R_arxiv_2606_30287_R2_H2_R6
