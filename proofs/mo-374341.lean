import OMAStatements.S_mo_374341
import Mathlib

open OMA.S_mo_374341

namespace OMA.P_mo_374341

lemma exists_greatest {K : ℕ} (x y : Fin K → ℕ) (h : x ≠ y) :
    ∃ i, IsGreatest {j | x j ≠ y j} i := by
  have hne : (Finset.univ.filter (fun j => x j ≠ y j)).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact ⟨j, by simp [hj]⟩
  refine ⟨(Finset.univ.filter (fun j => x j ≠ y j)).max' hne, ?_, ?_⟩
  · have := Finset.max'_mem _ hne
    simpa using this
  · intro j hj
    exact Finset.le_max' _ j (by simpa using hj)

lemma eq_above {K : ℕ} {x y : Fin K → ℕ} {i : Fin K} (h : IsGreatest {j | x j ≠ y j} i)
    {j : Fin K} (hj : i < j) : x j = y j := by
  by_contra hne
  exact absurd (h.2 hne) (not_le.mpr hj)

lemma symm_set {K : ℕ} (x y : Fin K → ℕ) : {j | x j ≠ y j} = {j | y j ≠ x j} := by
  ext j; simp [ne_comm]

end OMA.P_mo_374341

open OMA.P_mo_374341 in
theorem OMA.solution : type_of% @OMA.S_mo_374341.main := by
  intro K
  refine ⟨fun x => Or.inl rfl, ?_, ?_, ?_⟩
  · intro x y hxy hyx
    rcases hxy with h | ⟨hne, i, hi, hlt⟩
    · exact h
    rcases hyx with h | ⟨_, i', hi', hlt'⟩
    · exact h.symm
    rw [← symm_set] at hi'
    have := hi.unique hi'
    subst this
    omega
  · intro x y z hxy hyz
    rcases hxy with rfl | ⟨hne1, i1, hi1, hlt1⟩
    · exact hyz
    rcases hyz with rfl | ⟨hne2, i2, hi2, hlt2⟩
    · exact Or.inr ⟨hne1, i1, hi1, hlt1⟩
    -- both strict
    set i := max i1 i2 with hidef
    have habove : ∀ j, i < j → x j = z j := by
      intro j hj
      rw [eq_above hi1 (lt_of_le_of_lt (le_max_left _ _) hj),
        eq_above hi2 (lt_of_le_of_lt (le_max_right _ _) hj)]
    have hat : z i < x i := by
      rcases lt_trichotomy i1 i2 with h | h | h
      · have hi : i = i2 := max_eq_right h.le
        rw [hi, eq_above hi1 h]; exact hlt2
      · have hi : i = i1 := by rw [hidef, h, max_self]
        rw [hi]; rw [h] at hlt1 ⊢; omega
      · have hi : i = i1 := max_eq_left h.le
        rw [hi, ← eq_above hi2 h]; exact hlt1
    right
    refine ⟨fun h => by rw [h] at hat; exact lt_irrefl _ hat, i, ⟨?_, ?_⟩, hat⟩
    · show x i ≠ z i; omega
    · intro j hj
      by_contra hlt
      exact hj (habove j (not_le.mp hlt))
  · intro x y
    by_cases h : x = y
    · exact Or.inl (Or.inl h)
    obtain ⟨i, hi⟩ := exists_greatest x y h
    have hxi : x i ≠ y i := hi.1
    rcases lt_or_gt_of_ne hxi with hlt | hlt
    · right; right
      refine ⟨Ne.symm h, i, ?_, hlt⟩
      rw [← symm_set]; exact hi
    · left; right
      exact ⟨h, i, hi, hlt⟩
