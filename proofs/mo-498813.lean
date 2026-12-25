import OMAStatements.S_mo_498813
import Mathlib

namespace OMA_Helpers

theorem key {α : Type*} (r : α → α → Prop) (hwf : WellFounded r) (g : α → ℝ)
    (hg : Function.Injective g) (H : Set α)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → (r x y ↔ g x < g y)) : H.Countable := by
  classical
  have hq : ∀ x : {x | x ∈ H ∧ ∃ y ∈ H, r x y}, ∃ q : ℚ, g x < q ∧
      ∀ y ∈ H, r x y → (q : ℝ) < g y := by
    rintro ⟨x, hx, hne⟩
    have hne' : {y | y ∈ H ∧ r x y}.Nonempty := hne
    have hmS := hwf.min_mem _ hne'
    have hxm : x ≠ hwf.min _ hne' := by
      intro h
      have h2 := hmS.2
      rw [← h] at h2
      exact hwf.asymmetric x x h2 h2
    have hlt : g x < g (hwf.min _ hne') := (hH x hx _ hmS.1 hxm).1 hmS.2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    refine ⟨q, hq1, fun y hy hry => ?_⟩
    by_cases hym : y = hwf.min _ hne'
    · rw [hym]; exact hq2
    · have hmem : y ∈ {y | y ∈ H ∧ r x y} := ⟨hy, hry⟩
      have hnot : ¬ r y (hwf.min _ hne') := hwf.not_lt_min _ hmem
      have : ¬ g y < g (hwf.min _ hne') := fun h => hnot ((hH y hy _ hmS.1 hym).2 h)
      linarith [not_lt.mp this]
  choose q hq1 hq2 using hq
  have hc1 : ({x | x ∈ H ∧ ∃ y ∈ H, r x y} : Set α).Countable := by
    show Countable _
    refine Function.Injective.countable (f := q) ?_
    intro a b hab
    by_contra hne
    have hne' : (a : α) ≠ b := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne (hg.ne hne') with h | h
    · have h1 := hq2 a b b.2.1 ((hH a a.2.1 b b.2.1 hne').2 h)
      have h2 := hq1 b
      rw [hab] at h1
      linarith
    · have h1 := hq2 b a a.2.1 ((hH b b.2.1 a a.2.1 (Ne.symm hne')).2 h)
      have h2 := hq1 a
      rw [hab] at h2
      linarith
  have hc2 : ({x | x ∈ H ∧ ∀ y ∈ H, ¬ r x y} : Set α).Subsingleton := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    by_contra hne
    rcases lt_or_gt_of_ne (hg.ne hne) with h | h
    · exact hx' y hy ((hH x hx y hy hne).2 h)
    · exact hy' x hx ((hH y hy x hx (Ne.symm hne)).2 h)
  refine (hc1.union hc2.countable).mono ?_
  intro x hx
  by_cases h : ∃ y ∈ H, r x y
  · exact Or.inl ⟨hx, h⟩
  · push_neg at h
    exact Or.inr ⟨hx, h⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_498813.main := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (ℕ → Bool) → ℝ, Function.Injective f :=
    ⟨_, Cardinal.cantorFunction_injective (c := 1/3) (by norm_num) (by norm_num)⟩
  let r := @WellOrderingRel (ℕ → Bool)
  have hwo : IsWellOrder (ℕ → Bool) r := WellOrderingRel.isWellOrder
  refine ⟨fun x y => decide (r x y ↔ f x < f y), ?_, ?_⟩
  · intro x y
    by_cases hxy : x = y
    · rw [hxy]
    · simp only [decide_eq_decide]
      have hA : r x y ∨ r y x := by
        rcases trichotomous_of r x y with h | h | h
        · exact Or.inl h
        · exact absurd h hxy
        · exact Or.inr h
      have hB : ¬ (r x y ∧ r y x) := fun h => asymm h.1 h.2
      have hC := lt_or_gt_of_ne (hf.ne hxy)
      have hD : ¬ (f x < f y ∧ f y < f x) := fun h => lt_asymm h.1 h.2
      tauto
  · intro H b hH
    cases b
    · apply OMA_Helpers.key r hwo.wf (fun x => - f x) (fun a b h => hf (neg_inj.mp h)) H
      intro x hx y hy hxy
      have := hH x hx y hy hxy
      simp only [decide_eq_false_iff_not] at this
      have hC := lt_or_gt_of_ne (hf.ne hxy)
      have hD : ¬ (f x < f y ∧ f y < f x) := fun h => lt_asymm h.1 h.2
      show r x y ↔ -f x < -f y
      rw [neg_lt_neg_iff]
      tauto
    · apply OMA_Helpers.key r hwo.wf f hf H
      intro x hx y hy hxy
      simpa using hH x hx y hy hxy
