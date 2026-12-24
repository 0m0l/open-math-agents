import OMAReductions.R_arxiv_2606_30287_R2

/-!
Resolves the all-but-two-equal family throughout 0 <= p <= 1/3,
with arbitrary dimension, arbitrary exceptional weights, and zero
coordinates allowed. Also proves the strict upper-strip bound needed
by the parent reduction.
The remaining critical-subset hypothesis excludes this entire family.
The full weighted Bernoulli conjecture remains open.

Credit: @Ico-NLE for parent PR42953 and the independent non-Lean
two-exception argument and finite checker at commit
73f3a94556e8b85b2e5fbd232763715b61dcfbd9. This formalization combines
our elementary reflection and bulk bounds, receipts76117 and76169,
with a new lower-bias formula and kernel-checked finite certificates.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R14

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
  (∀ (m : ℕ) (w : Fin m → ℝ), (∀ k, 0 ≤ w k) → (∑ k, w k)=1 →
    ∀ p : ℝ, 1/4 ≤ p → p < 1/3 → (∀ k, w k < p) →
    (∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ,
      0 < a ∧ ∀ k, k ≠ i → k ≠ j → w k=a) →
    p ≤ ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p)*
      (if p < ∑ k, w k*(if x k then 1 else 0) then 1 else 0)) ∧
  (∀ p : ℝ, 0 ≤ p → p ≤ 1/3 → ∀ (m : ℕ) (w : Fin m → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i)=1 →
    (∃ a : ℝ, 0 < a ∧ ∃ S : Finset (Fin m), S.card ≤ 2 ∧
      ∀ i, i ∉ S → w i=0 ∨ w i=a) →
    p ≤ OMA.S_arxiv_2606_30287.probAboveMean m w p)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        ¬ (∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ,
          0 < a ∧ ∀ k, k ≠ i → k ≠ j → w k=a) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  intro h1 h2
  classical
  intro m w hm hw ht S
  dsimp only
  intro hp hp3 hcorner hsmall hvar hpartner hfour hcard
  by_cases hex : ∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ,
      0 < a ∧ ∀ k, k ≠ i → k ≠ j → w k=a
  · have h := h1.1 m w (fun k => (hw k).le) ht (∑ k ∈ S, w k) hp.le hp3 hsmall hex
    simpa only [subset_event] using h
  · exact h2 m w hm hw ht S hp hp3 hcorner hsmall hvar hpartner hfour hcard hex

end OMA.R_arxiv_2606_30287_R2_H2_R14
