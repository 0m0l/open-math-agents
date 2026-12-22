import OMAReductions.R_arxiv_2606_30287_R2

/-!
Every weighted threshold graph with at least seven edges and without a
common endpoint contains one of the sufficient five- or seven-vertex patterns.
Consequently, a remaining Bernoulli counterexample has at most six winning
pairs, or all winning pairs share one coordinate. Ordered pairs are counted
twice, explaining the cutoff twelve. Both residual probability bounds remain open.
Credit: @IcoNLE, parent reduction PR42953. The event certificates reuse our
verified proof receipt74752; the threshold-graph classification is new here.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R10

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
  ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) →
    ∀ p : ℝ, 1/4 ≤ p → p ≤ 1 →
    ¬ (∃ v : Fin m, ∀ a b : Fin m, a ≠ b → p < w a+w b → a=v ∨ b=v) →
    13 ≤ ((Finset.univ : Finset (Fin m × Fin m)).filter
        (fun q => q.1 ≠ q.2 ∧ p < w q.1+w q.2)).card →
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
        ((Finset.univ : Finset (Fin m × Fin m)).filter
        (fun q => q.1 ≠ q.2 ∧ s < w q.1+w q.2)).card ≤ 12 →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H3 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        (∃ v : Fin m, ∀ a b : Fin m, a ≠ b → s < w a+w b → a=v ∨ b=v) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2606_30287_R2.H2 := by
  intro h1 h2 h3
  classical
  intro m w hm hw ht S
  dsimp only
  intro hs hs3 hcorner hsmall hvar hpartner hfour hcard
  let s := ∑ i ∈ S, w i
  by_cases hcount : ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun q => q.1 ≠ q.2 ∧ s < w q.1+w q.2)).card ≤ 12
  · exact h2 m w hm hw ht S hs hs3 hcorner hsmall hvar hpartner hfour hcard hcount
  · by_cases hstar : ∃ v : Fin m, ∀ a b : Fin m,
        a ≠ b → s < w a+w b → a=v ∨ b=v
    · exact h3 m w hm hw ht S hs hs3 hcorner hsmall hvar hpartner hfour hcard hstar
    · have h := h1 m w (fun i => (hw i).le) s hs.le (by linarith) hstar (by omega)
      simpa only [s, subset_event] using h

end OMA.R_arxiv_2606_30287_R2_H2_R10
