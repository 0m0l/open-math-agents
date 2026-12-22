import OMAReductions.R_arxiv_2606_30287_R2

/-!
Discharges the two-coordinate critical-subset case whenever all but one
positive weight is equal, in arbitrary dimension. The proved hypothesis
also handles every larger critical subset. Together with proof receipt76060,
this removes the one-exception family from both critical-subset branches.
The remaining hypothesis and the full conjecture remain open.

Credit: @Ico-NLE for parent PR42953 and independent non-Lean results covering
all but three equal weights. This elementary one-exception formalization
uses binomial mass ratios and reuses our verified binomial CDF argument,
proof receipt73824. It does not claim a new mathematical discovery.
-/

namespace OMA.R_arxiv_2606_30287_R2_H1_R3

open Finset

private theorem subset_event {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m))
    (x : Fin m → Bool) :
    ((∑ i ∈ S, w i) < ∑ i, w i * (if x i then 1 else 0)) ↔
      ((∑ i ∈ S, if x i then 0 else w i) <
        ∑ i ∈ Sᶜ, if x i then w i else 0) := by
  have htotal := sum_add_sum_compl S (fun i => w i * (if x i then 1 else 0))
  have hin : (∑ i ∈ S, w i * (if x i then 1 else 0)) +
      (∑ i ∈ S, if x i then 0 else w i) = ∑ i ∈ S, w i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases x i <;> simp
  have hout : (∑ i ∈ Sᶜ, w i * (if x i then 1 else 0)) =
      ∑ i ∈ Sᶜ, if x i then w i else 0 := by
    apply sum_congr rfl
    intro i _
    cases x i <;> simp
  rw [hout] at htotal
  constructor <;> intro h <;> linarith

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), (∀ j, 0 < w j) → (∑ j, w j)=1 →
    ∀ S : Finset (Fin m), let p := ∑ j ∈ S, w j
      1/4 < p → p < 1/3 → (∀ j, w j < p) → 2 ≤ S.card →
      (∃ i : Fin m, ∃ a : ℝ, 0 < a ∧ ∀ j, j ≠ i → w j=a) →
      p ≤ ∑ x : Fin m → Bool, (∏ j, if x j then p else 1-p)*
        (if p < ∑ j, w j*(if x j then 1 else 0) then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        S.card = 2 →
        ¬ (∃ i : Fin m, ∃ a : ℝ, 0 < a ∧ ∀ j, j ≠ i → w j=a) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H1 := by
  intro h1 h2
  classical
  intro m w hm hw ht S
  dsimp only
  intro hp hp3 hcorner hsmall hvar hpartner hfour hcard
  by_cases hex : ∃ i : Fin m, ∃ a : ℝ, 0 < a ∧ ∀ j, j ≠ i → w j=a
  · have h := h1 m w hw ht S hp hp3 hsmall (by omega) hex
    simpa only [subset_event] using h
  · exact h2 m w hm hw ht S hp hp3 hcorner hsmall hvar hpartner hfour hcard hex

end OMA.R_arxiv_2606_30287_R2_H1_R3
