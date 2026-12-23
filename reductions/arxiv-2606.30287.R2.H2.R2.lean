import OMAReductions.R_arxiv_2606_30287_R2

/-!
A binomial-tail certificate for the weighted Bernoulli problem in every
dimension. If k is an integer at least three, k is at most m*p, and each
weight exceeds p/(k+1), the strict winning probability is at least one third.
This includes every equal-weight instance in the parent leaf.

The fixed-mean binomial comparison is classical, see Anderson and Samuels,
Some Inequalities Among Binomial and Poisson Probabilities, 1967.
The proof uses an explicit mean-preserving differentiable path and a
three-trial recurrence at bias one third.
The parent reduction and its subset-event formulation are due to @Ico-NLE.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R2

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
  ∀ (m k : ℕ) (w : Fin m → ℝ), 3 ≤ k →
    ∀ p : ℝ, 0 ≤ p → p ≤ 1/3 → (k:ℝ) ≤ m*p →
      (∀ i, p < (k+1:ℝ)*w i) →
      1/3 ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p)*
        (if p < ∑ i, w i*(if x i then 1 else 0) then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        (∀ k : ℕ, 3 ≤ k → (k:ℝ) ≤ m*s → ∃ i, (k+1:ℝ)*w i ≤ s) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  intro h1 h2
  classical
  intro m w hm hw ht S
  dsimp only
  intro hs hs3 hcorner hsmall hvar hpartner hfour hcard
  by_cases hcert : ∃ k : ℕ, 3 ≤ k ∧ (k:ℝ) ≤ m*(∑ i ∈ S, w i) ∧
      ∀ i, (∑ j ∈ S, w j) < (k+1:ℝ)*w i
  · obtain ⟨k,hk,hmean,hmin⟩ := hcert
    have h := hs3.le.trans (h1 m k w hk (∑ i ∈ S, w i) (by linarith) hs3.le hmean hmin)
    simpa only [subset_event] using h
  · apply h2 m w hm hw ht S hs hs3 hcorner hsmall hvar hpartner hfour hcard
    intro k hk hmean
    by_contra! hmin
    exact hcert ⟨k,hk,hmean,hmin⟩

end OMA.R_arxiv_2606_30287_R2_H2_R2
