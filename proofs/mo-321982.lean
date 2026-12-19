import OMAStatements.S_mo_321982

-- Problem: Jones' lemma (MathOverflow 321982)
-- Upstream: formal-conjectures statements/mo-321982.lean (declaration OMA.S_mo_321982.main)
-- Credit: @yhay81
-- Every subset A of the closed discrete set D is closed, so normality separates A from D \ A by
-- disjoint open sets U_A, V_A. A ↦ U_A ∩ Q (Q a countable dense set) is injective, so
-- 2^#D ≤ 2^ℵ₀; if D were uncountable then 2^ℵ₁ ≤ 2^#D ≤ 2^ℵ₀.

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_321982.main := by
  classical
  intro X _ _ _ hcard D hD hdisc
  by_contra hnc
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense X
  have hcl : ∀ A : Set D, IsClosed ((↑) '' A : Set X) := fun A => (isClosed_discrete A).trans hD
  have hsep : ∀ A : Set D, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ ((↑) '' A : Set X) ⊆ U ∧
      ((↑) '' Aᶜ : Set X) ⊆ V ∧ Disjoint U V := fun A =>
    normal_separation (hcl A) (hcl Aᶜ) (by
      rw [Set.disjoint_image_iff Subtype.val_injective]
      exact disjoint_compl_right)
  choose U V hU hV hAU hAV hUV using hsep
  let Φ : Set D → Set Q := fun A => {q | (q : X) ∈ U A}
  have hΦ : Function.Injective Φ := by
    intro A B hAB
    by_contra hne
    -- symmetric argument: find a point in one set but not the other
    have key : ∀ A B : Set D, Φ A = Φ B → ∀ a ∈ A, a ∈ B := by
      intro A B hAB a ha
      by_contra hb
      have ha1 : (a : X) ∈ U A := hAU A ⟨a, ha, rfl⟩
      have ha2 : (a : X) ∈ V B := hAV B ⟨a, hb, rfl⟩
      obtain ⟨q, hq1, hq2⟩ := hQd.inter_open_nonempty (U A ∩ V B) ((hU A).inter (hV B))
        ⟨a, ha1, ha2⟩
      have hqA : (⟨q, hq2⟩ : Q) ∈ Φ A := hq1.1
      rw [hAB] at hqA
      exact Set.disjoint_left.1 (hUV B) hqA hq1.2
    exact hne (Set.Subset.antisymm (key A B hAB) (key B A hAB.symm))
  have h1 : #(Set D) ≤ #(Set Q) := mk_le_of_injective hΦ
  rw [mk_set, mk_set] at h1
  have hD1 : aleph 1 ≤ #D := by
    rw [aleph_one_le_iff, ← not_le, le_aleph0_iff_set_countable]
    exact hnc
  have hQ0 : #Q ≤ aleph0 := le_aleph0_iff_set_countable.2 hQc
  have : (2 : Cardinal) ^ aleph 1 ≤ 2 ^ aleph0 :=
    calc (2 : Cardinal) ^ aleph 1 ≤ 2 ^ #D := power_le_power_left two_ne_zero hD1
      _ ≤ 2 ^ #Q := h1
      _ ≤ 2 ^ aleph0 := power_le_power_left two_ne_zero hQ0
  exact absurd hcard (not_lt.2 this)
