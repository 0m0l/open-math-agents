import OMAStatements.S_arxiv_2609_30257
import Mathlib

namespace OMA.S_arxiv_2609_30257.P
open OMA.S_arxiv_2609_30257

lemma desc_cons_sub (a : ℕ) (l : List ℕ) : (descents l).Sublist (descents (a :: l)) := by
  cases l with
  | nil => simp [descents]
  | cons b l => simp only [descents]; exact List.sublist_cons_self _ _

lemma desc_sub {s l : List ℕ} (h : s.Sublist l) :
    (descents s).Sublist (descents l) ∧ ∀ a, (descents (a :: s)).Sublist (descents (a :: l)) := by
  induction h with
  | slnil => exact ⟨List.Sublist.slnil, fun a => by simp [descents]⟩
  | @cons s l' y h ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨ih1.trans (desc_cons_sub y l'), fun a => ?_⟩
    cases s with
    | nil => simp [descents]
    | cons c s'' =>
      have hy := ih2 y
      simp only [descents] at hy ⊢
      by_cases hc : decide (c ≤ a) = decide (y ≤ a)
      · rw [hc]
        exact List.Sublist.cons_cons _ ((List.sublist_cons_self _ _).trans hy)
      · have : decide (c ≤ a) = decide (c ≤ y) := by
          by_cases h1 : y ≤ a <;> by_cases h2 : c ≤ a <;> simp_all <;> omega
        rw [this]
        exact hy.trans (List.sublist_cons_self _ _)
  | @cons_cons s l' y h ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨ih2 y, fun a => ?_⟩
    simp only [descents]
    exact List.Sublist.cons_cons _ (ih2 y)

lemma desc_map (m : ℕ) (l : List ℕ) : descents (l.map (m + ·)) = descents l := by
  induction l with
  | nil => simp [descents]
  | cons a l ih =>
    cases l with
    | nil => simp [descents]
    | cons b l =>
      simp only [List.map_cons, descents] at ih ⊢
      rw [ih]
      simp

end OMA.S_arxiv_2609_30257.P

open OMA.S_arxiv_2609_30257 OMA.S_arxiv_2609_30257.P in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30257.main := by
  rintro u v t ⟨m, n, σ, τ, π, -, -, -, -, -, h1, h2, hu, hv, ht⟩
  subst hu hv ht
  constructor
  · rw [← h1]; exact (desc_sub (List.filter_sublist)).1
  · rw [← desc_map m τ, ← h2]; exact (desc_sub (List.filter_sublist)).1
