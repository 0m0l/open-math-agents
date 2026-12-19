import OMAReductions.R_arxiv_1812_06288_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Step arxiv-1812.06288.R1.H2: hypothesis H2 of reduction arxiv-1812.06288.R1
-- Credit: @bigfish170
-- Ordered pairs fibred by metric lines; each fibre has size at most r.

open OMA.S_arxiv_1812_06288

private lemma mem_line_left {V : Type} [MetricSpace V] (x y : V) : x ∈ line x y := by
  refine Or.inr (Or.inl ?_)
  simp [dist_self]

private lemma mem_line_right {V : Type} [MetricSpace V] (x y : V) : y ∈ line x y := by
  refine Or.inr (Or.inr ?_)
  simp [dist_self]

theorem OMA.solution : OMA.R_arxiv_1812_06288_R1.H2 := by
  intro V _ _ r hbound
  classical
  let P : Finset (V × V) := (Finset.univ : Finset V).offDiag
  have hPcard : P.card = Fintype.card V * (Fintype.card V - 1) := by
    simp [P, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]
  let f : V × V → Set V := fun p => line p.1 p.2
  have hfiber : ∀ L ∈ P.image f, (P.filter fun p => f p = L).card ≤ r := by
    intro L hL
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hL
    have hne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
    have hsub : P.filter (fun p => f p = f q) ⊆ (f q).toFinset.offDiag := by
      intro p hp
      obtain ⟨hpP, hline⟩ := Finset.mem_filter.mp hp
      have hne' : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hpP).2.2
      have hx : p.1 ∈ f q := by
        have : p.1 ∈ f p := mem_line_left p.1 p.2
        rwa [← hline]
      have hy : p.2 ∈ f q := by
        have : p.2 ∈ f p := mem_line_right p.1 p.2
        rwa [← hline]
      exact Finset.mem_offDiag.mpr ⟨Set.mem_toFinset.mpr hx, Set.mem_toFinset.mpr hy, hne'⟩
    have hle : (P.filter fun p => f p = f q).card ≤ (f q).toFinset.offDiag.card :=
      Finset.card_le_card hsub
    have hoff : (f q).toFinset.offDiag.card = (f q).ncard * ((f q).ncard - 1) := by
      simp [f, Finset.offDiag_card, Set.ncard_eq_toFinset_card', Nat.mul_sub_one]
    have hr : (f q).ncard * ((f q).ncard - 1) ≤ r := hbound q.1 q.2 hne
    exact le_trans hle (hoff.symm ▸ hr)
  have hmain := Finset.card_le_mul_card_image P r hfiber
  have himg : (P.image f).card ≤ (lines V).ncard := by
    have hsub : P.image f ⊆ (lines V).toFinset := by
      intro L hL
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      exact Set.mem_toFinset.mpr ⟨p.1, p.2, hne, rfl⟩
    have := Finset.card_le_card hsub
    rwa [← Set.ncard_eq_toFinset_card'] at this
  calc
    Fintype.card V * (Fintype.card V - 1) = P.card := hPcard.symm
    _ ≤ (P.image f).card * r := by
      simpa [mul_comm] using hmain
    _ ≤ (lines V).ncard * r := Nat.mul_le_mul_right _ himg
