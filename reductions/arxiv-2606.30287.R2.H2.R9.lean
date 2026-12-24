import OMAReductions.R_arxiv_2606_30287_R2

/-!
Two sufficient winning-pair patterns in arbitrary dimension.
The first is a four-leaf star with two extra edges from one leaf.
The second is a six-leaf star with one extra edge between leaves.
Their Bernoulli event probabilities are at least the bias throughout
the interval from one quarter to one. Restricting to these coordinates
gives a dimension-independent certificate for a strict weighted win.
The residual excludes both patterns and remains open.
Credit: @Ico-NLE for the parent critical-subset reduction.
The marginalization argument reuses our submission receipt 74250.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R9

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
      ((∃ e : Fin 5 ↪ Fin m,
        (∀ i : Fin 4, p < w (e 0)+w (e i.succ)) ∧
          p < w (e 1)+w (e 2) ∧ p < w (e 1)+w (e 3)) ∨
       (∃ e : Fin 7 ↪ Fin m,
        (∀ i : Fin 6, p < w (e 0)+w (e i.succ)) ∧ p < w (e 1)+w (e 2))) →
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
        (¬ ∃ e : Fin 5 ↪ Fin m,
          (∀ i : Fin 4, s < w (e 0)+w (e i.succ)) ∧
            s < w (e 1)+w (e 2) ∧ s < w (e 1)+w (e 3)) →
        (¬ ∃ e : Fin 7 ↪ Fin m,
          (∀ i : Fin 6, s < w (e 0)+w (e i.succ)) ∧ s < w (e 1)+w (e 2)) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  intro h1 h2
  classical
  intro m w hm hw ht S
  dsimp only
  intro hs hs3 hcorner hsmall hvar hpartner hfour hcard
  let s := ∑ i ∈ S, w i
  by_cases h5 : ∃ e : Fin 5 ↪ Fin m,
      (∀ i : Fin 4, s < w (e 0)+w (e i.succ)) ∧
        s < w (e 1)+w (e 2) ∧ s < w (e 1)+w (e 3)
  · have h := h1 m w (fun i => (hw i).le) s hs.le (by linarith) (Or.inl h5)
    simpa only [s, subset_event] using h
  · by_cases h7 : ∃ e : Fin 7 ↪ Fin m,
        (∀ i : Fin 6, s < w (e 0)+w (e i.succ)) ∧ s < w (e 1)+w (e 2)
    · have h := h1 m w (fun i => (hw i).le) s hs.le (by linarith) (Or.inr h7)
      simpa only [s, subset_event] using h
    · exact h2 m w hm hw ht S hs hs3 hcorner hsmall hvar hpartner hfour hcard h5 h7

end OMA.R_arxiv_2606_30287_R2_H2_R9
