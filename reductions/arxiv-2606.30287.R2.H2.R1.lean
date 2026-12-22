import OMAReductions.R_arxiv_2606_30287_R2

/-!
An explicit all-dimension band below one third for the strict weighted
Bernoulli tail, leaving only the complementary biases in the parent leaf.

Mathematical source: Yuanhongde Wang, Open Math & TCS Problems,
bernoulli-2606.30287/report.md, DOI 10.5281/zenodo.24922207,
https://github.com/zianyan233/mo-open-problems-notes, CC BY 4.0.
The balanced-subset argument gives a surplus choose(m,2)/3^m at one third;
a bias Lipschitz estimate extends it by m/(2*3^m).
The parent reduction and its subset-event formulation are due to @Ico-NLE.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R1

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
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    ∀ p : ℝ, 0 ≤ p → p < 1 / 3 → (∀ i, w i < p) →
      1 / 3 - p ≤ (m : ℝ) / (2 * (3 : ℝ)^m) →
      p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) *
        (if p < ∑ i, w i * (if x i then 1 else 0) then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        (m : ℝ) / (2 * (3 : ℝ)^m) < 1/3 - s →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  intro h1 h2
  classical
  intro m w hm hw ht S
  dsimp only
  intro hs hs3 hcorner hsmall hvar hpartner hfour hcard
  by_cases hgap : 1 / 3 - (∑ i ∈ S, w i) ≤ (m : ℝ) / (2 * (3 : ℝ)^m)
  · have hh := h1 m w hm (fun i => (hw i).le) ht (∑ i ∈ S, w i)
      (by linarith) hs3 hsmall hgap
    simpa only [subset_event] using hh
  · exact h2 m w hm hw ht S hs hs3 hcorner hsmall hvar hpartner hfour hcard (lt_of_not_ge hgap)

end OMA.R_arxiv_2606_30287_R2_H2_R1
