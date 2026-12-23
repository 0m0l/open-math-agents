import OMAReductions.R_arxiv_2606_30287_R2

/-!
Any nonnegative weight vector with n >= 212 selected coordinates of weight
at least 1/(n+4) has strict weighted tail at least one third throughout
1/4 <= p <= 1/3. Additional nonnegative coordinates are allowed.
Normalization is not needed for this sufficient bound.
The remaining critical-subset hypothesis excludes this entire family.
The full weighted Bernoulli conjecture remains open.
Credit: @Ico-NLE for parent PR42953; the fixed-mean interpolation extends
our binomial proof receipt73824 by allowing two extra counts above the mean.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R13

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
  ∀ (m n : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) →
    ∀ e : Fin n ↪ Fin m, 212 ≤ n →
    ∀ p : ℝ, 1/4 ≤ p → p ≤ 1/3 → (∀ i, 1/(n+4:ℝ) ≤ w (e i)) →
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
        ¬ (∃ n : ℕ, ∃ e : Fin n ↪ Fin m, 212 ≤ n ∧ ∀ i, 1/(n+4:ℝ) ≤ w (e i)) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  intro h1 h2
  classical
  intro m w hm hw ht S
  dsimp only
  intro hp hp3 hcorner hsmall hvar hpartner hfour hcard
  by_cases hex : ∃ n : ℕ, ∃ e : Fin n ↪ Fin m, 212 ≤ n ∧ ∀ i, 1/(n+4:ℝ) ≤ w (e i)
  · obtain ⟨n,e,hn,hmin⟩ := hex
    have h := h1 m n w (fun i => (hw i).le) e hn (∑ i ∈ S, w i) hp.le hp3.le hmin
    have hh := hp3.le.trans h
    simpa only [subset_event] using hh
  · exact h2 m w hm hw ht S hp hp3 hcorner hsmall hvar hpartner hfour hcard hex

end OMA.R_arxiv_2606_30287_R2_H2_R13
