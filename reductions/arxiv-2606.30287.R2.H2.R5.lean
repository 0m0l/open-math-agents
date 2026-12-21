import OMAReductions.R_arxiv_2606_30287_R2

/-!
Closes every remaining critical-subset configuration with at most seven weights.
The seven-weight proof finds two isolated vertices in the winning-pair graph.
A kernel-checked certificate for graphs on the other five vertices bounds
the counts of winning triples and quadruples. A positive Bernstein certificate
then proves the strict Bernoulli tail bound throughout 1/4 <= p < 1/3.
The residual H2 starts at eight weights.
Credit: @Ico-NLE for the parent critical-subset reduction. The previously
submitted six-coordinate obstruction is reused from our receipt74055.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R5
open Finset

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), m ≤ 7 → (∀ i, 0 < w i) → ∑ i, w i = 1 →
    ∀ S : Finset (Fin m), 3 ≤ S.card → let p := ∑ i ∈ S, w i
      1/4 ≤ p → p < 1/3 → (∀ i, w i < p) →
      (∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p) →
      p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
        (if (∑ i ∈ S, if x i then 0 else w i) <
          ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 8 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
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
  by_cases remaining : 8 ≤ m
  · exact h2 m w remaining hw hs S lo hi far light spread partners packed size
  · exact h1 m w (by omega) hw hs S size lo.le hi light partners

end OMA.R_arxiv_2606_30287_R2_H2_R5
