import OMAStatements.S_mo_38221
import Mathlib

theorem OMA.sub_le {n : ℕ} (x y : Finset (Fin n)) :
    x.card ≤ (symmDiff x y).card + y.card := by
  have h : x ⊆ symmDiff x y ∪ y := by
    intro a ha
    by_cases hb : a ∈ y
    · simp [hb]
    · simp [Finset.mem_symmDiff, ha, hb]
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

theorem OMA.mem_iff (n p r : ℕ) (x : Finset (Fin n)) :
    ((∀ y : Finset (Fin n), y.card ≤ p → 0 < (symmDiff x y).card) ∧
      ∃ y : Finset (Fin n), y.card ≤ p ∧ (symmDiff x y).card ≤ r) ↔
    (p < x.card ∧ x.card ≤ p + r) := by
  constructor
  · rintro ⟨h1, y, hy, hr⟩
    have hp : p < x.card := by
      by_contra h
      push_neg at h
      have := h1 x h
      simp at this
    refine ⟨hp, ?_⟩
    have := OMA.sub_le x y
    omega
  · rintro ⟨hp, hr⟩
    refine ⟨fun y hy => ?_, ?_⟩
    · have := OMA.sub_le x y
      omega
    · obtain ⟨y, hyx, hyc⟩ := Finset.exists_subset_card_eq (show p ≤ x.card by omega)
      refine ⟨y, hyc.le, ?_⟩
      have e : symmDiff x y = x \ y := symmDiff_of_ge hyx
      have := Finset.card_sdiff_add_card_eq_card hyx
      rw [e]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_38221.main := by
  intro n p r
  have key : OMA.S_mo_38221.boundary n (OMA.S_mo_38221.ball n p) r =
      OMA.S_mo_38221.ball n (p + r) \ OMA.S_mo_38221.ball n p := by
    ext x
    simp only [OMA.S_mo_38221.boundary, OMA.S_mo_38221.ball, OMA.S_mo_38221.dist,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    rw [OMA.mem_iff]
    omega
  refine ⟨key, ?_⟩
  rw [key]
  have e2 : OMA.S_mo_38221.ball n (p + r) \ OMA.S_mo_38221.ball n p =
      Finset.univ.filter (fun x : Finset (Fin n) => x.card ∈ Finset.Ioc p (p + r)) := by
    ext x
    simp only [OMA.S_mo_38221.ball, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  rw [e2, Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Ioc p (p + r))
    (by intro x hx; simpa using hx)]
  apply Finset.sum_congr rfl
  intro i hi
  have e3 : Finset.filter (fun x : Finset (Fin n) => x.card = i)
      (Finset.univ.filter (fun x : Finset (Fin n) => x.card ∈ Finset.Ioc p (p + r))) =
      Finset.powersetCard i Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ hi, h⟩
  rw [e3, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
