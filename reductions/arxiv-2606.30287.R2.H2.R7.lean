import OMAReductions.R_arxiv_2606_30287_R2

/-!
Subset certificates in every dimension for the weighted Bernoulli problem.
Only a chosen set T of coordinates needs to be considered. If every group
of k+1 coordinates in T has weight greater than the bias, its binomial
success count provides a lower bound for the full winning probability.
The certified counts include four coordinates with k=1, eight with k=2,
seven with k=2 above bias 2/7, and all k at least three with k <= |T|*p.
The residual excludes all these certificates, including those using only
part of the weights. Credit: @Ico-NLE for the parent subset-event reduction.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R7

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
  ∀ (m k : ℕ) (w : Fin m → ℝ) (T : Finset (Fin m)), (∀ i, 0 ≤ w i) →
    ∀ p : ℝ, 1/4 ≤ p → p ≤ 1/3 →
      ((k=1 ∧ 4 ≤ T.card) ∨ (k=2 ∧ 8 ≤ T.card) ∨
        (k=2 ∧ 7 ≤ T.card ∧ 2/7 ≤ p) ∨ (3 ≤ k ∧ (k:ℝ) ≤ T.card*p)) →
      (∀ U : Finset (Fin m), U ⊆ T → U.card=k+1 → p < ∑ i ∈ U, w i) →
      p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p)*
        (if p < ∑ i, w i*(if x i then 1 else 0) then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        (∀ (T : Finset (Fin m)) (k : ℕ),
          ((k=1 ∧ 4 ≤ T.card) ∨ (k=2 ∧ 8 ≤ T.card) ∨
            (k=2 ∧ 7 ≤ T.card ∧ 2/7 ≤ s) ∨ (3 ≤ k ∧ (k:ℝ) ≤ T.card*s)) →
          ∃ U : Finset (Fin m), U ⊆ T ∧ U.card=k+1 ∧ (∑ i ∈ U, w i) ≤ s) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  intro h1 h2
  classical
  intro m w hm hw ht S
  dsimp only
  intro hs hs3 hcorner hsmall hvar hpartner hfour hcard
  let s := ∑ i ∈ S, w i
  by_cases hcert : ∃ (T : Finset (Fin m)) (k : ℕ),
      ((k=1 ∧ 4 ≤ T.card) ∨ (k=2 ∧ 8 ≤ T.card) ∨
        (k=2 ∧ 7 ≤ T.card ∧ 2/7 ≤ s) ∨ (3 ≤ k ∧ (k:ℝ) ≤ T.card*s)) ∧
      (∀ U : Finset (Fin m), U ⊆ T → U.card=k+1 → s < ∑ i ∈ U, w i)
  · obtain ⟨T,k,hcase,hwin⟩ := hcert
    have h := h1 m k w T (fun i => (hw i).le) s hs.le hs3.le hcase hwin
    simpa only [s, subset_event] using h
  · apply h2 m w hm hw ht S hs hs3 hcorner hsmall hvar hpartner hfour hcard
    intro T k hcase
    by_contra! hnone
    exact hcert ⟨T,k,hcase,hnone⟩

end OMA.R_arxiv_2606_30287_R2_H2_R7
