import OMAReductions.R_arxiv_2606_30287_R2

/-!
An elementary binomial reflection bound resolves a two-exception family in
arbitrary dimension. If the ordinary weight is a and the exceptional total
is B, the sufficient condition is (1-2p) B >= 2(1-p) a. In particular B >= 4a
suffices throughout 0 < p <= 1/3. The residual critical-subset hypothesis
excludes this family. The full weighted Bernoulli conjecture remains open.

Credit: @Ico-NLE for parent PR42953 and the independent complementary-head
argument in weighted_bernoulli_two_exceptions.md at commit
73f3a94556e8b85b2e5fbd232763715b61dcfbd9. That argument uses an analytic
CDF bound and the sufficient ratio six. Here reflected binomial masses give
the stronger sufficient ratio four directly, with a Lean kernel proof.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R12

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
  ∀ (m : ℕ) (w : Fin m → ℝ), (∑ k, w k)=1 →
    ∀ p : ℝ, 0 < p → p ≤ 1/2 →
    (∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ,
      0 < a ∧ 2*(1-p)*a ≤ (1-2*p)*(w i+w j) ∧ ∀ k, k ≠ i → k ≠ j → w k=a) →
    p ≤ ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p)*
      (if p < ∑ k, w k*(if x k then 1 else 0) then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        ¬ (∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ,
          0 < a ∧ 2*(1-s)*a ≤ (1-2*s)*(w i+w j) ∧ ∀ k, k ≠ i → k ≠ j → w k=a) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  intro h1 h2
  classical
  intro m w hm hw ht S
  dsimp only
  intro hp hp3 hcorner hsmall hvar hpartner hfour hcard
  let s := ∑ k ∈ S, w k
  by_cases hex : ∃ i j : Fin m, i ≠ j ∧ ∃ a : ℝ,
      0 < a ∧ 2*(1-s)*a ≤ (1-2*s)*(w i+w j) ∧ ∀ k, k ≠ i → k ≠ j → w k=a
  · have h := h1 m w ht s (by dsimp [s]; linarith) (by dsimp [s]; linarith) hex
    simpa only [s,subset_event] using h
  · exact h2 m w hm hw ht S hp hp3 hcorner hsmall hvar hpartner hfour hcard hex

end OMA.R_arxiv_2606_30287_R2_H2_R12
