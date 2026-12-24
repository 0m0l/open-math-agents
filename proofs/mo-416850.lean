import OMAStatements.S_mo_416850
import Mathlib
-- ID: mo-416850
-- UTC: 2026-12-22T16:19:50Z
-- SHA: d1feea1ce6f17e01679faffbba3ef3f709eafd7a
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_416850.main := by
  let CH := Cardinal.continuum.{0} = Cardinal.aleph.{0} 1
  let τ : TopologicalSpace ℝ := {
    IsOpen := fun U => ¬ CH → (0 : ℝ) ∈ U → Uᶜ.Countable
    isOpen_univ := by simp
    isOpen_inter := by
      intro U V hU hV h h0
      rw [Set.compl_inter]
      exact (hU h h0.1).union (hV h h0.2)
    isOpen_sUnion := by
      intro S hS h h0
      obtain ⟨U, hU, hz⟩ := Set.mem_sUnion.mp h0
      exact (hS U hU h hz).mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hU))
  }
  refine ⟨ℝ, τ, ?_, ?_, ?_⟩
  · have hs (x : ℝ) (hx : x ≠ 0) : IsOpen ({x} : Set ℝ) := by
      intro _ h
      exact (hx (Set.mem_singleton_iff.mp h).symm).elim
    have hc (x : ℝ) : IsOpen ({x} : Set ℝ)ᶜ := by
      intro _ _
      rw [compl_compl]
      exact Set.countable_singleton _
    constructor
    intro x y hxy
    by_cases h : x = 0
    · exact ⟨{y}ᶜ, {y}, hc y, hs y (by exact fun e => hxy (h.trans e.symm)),
        hxy, rfl, disjoint_compl_left⟩
    · exact ⟨{x}, {x}ᶜ, hs x h, hc x, rfl, Ne.symm hxy, disjoint_compl_right⟩
  · intro h A x hx
    have ho : IsOpen ({x} : Set ℝ) := fun hn => (hn h).elim
    obtain ⟨y, hy, ha⟩ := mem_closure_iff.mp hx {x} ho rfl
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact ⟨{x}, Set.singleton_subset_iff.mpr ha, Set.countable_singleton _, subset_closure rfl⟩
  · intro hn ht
    have hz : (0 : ℝ) ∈ closure ({0}ᶜ : Set ℝ) := by
      apply mem_closure_iff.mpr
      intro U ho hu
      have hc : Uᶜ.Countable := ho hn hu
      by_contra he
      apply Set.not_countable_univ (α := ℝ)
      apply (hc.insert 0).mono
      intro x _
      by_cases h : x = 0
      · exact Or.inl h
      · exact Or.inr fun hx => he ⟨x, hx, h⟩
    obtain ⟨B, hB, hc, hb⟩ := ht _ _ hz
    have ho : IsOpen Bᶜ := by
      intro _ _
      rwa [compl_compl]
    obtain ⟨x, hx, h⟩ := mem_closure_iff.mp hb Bᶜ ho (fun h => hB h rfl)
    exact hx h
