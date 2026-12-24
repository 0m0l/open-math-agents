import OMAStatements.S_mo_412330

open TopologicalSpace

namespace StalkProof

theorem liftZero {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    (M : I → Type*) [∀ i, Zero (M i)]
    (ψ : ∀ {i j : I}, i ≤ j → M i → M j)
    (comp : ∀ {i j k : I} (a : i ≤ j) (b : j ≤ k) (v : M i),
      ψ (a.trans b) v = ψ b (ψ a v))
    (zero : ∀ {i j : I} (a : i ≤ j), ψ a 0 = 0)
    (i : I) (G : Finset (M i))
    (gen : ∀ {j : I} (a : i ≤ j), (∀ g ∈ G, ψ a g = 0) → ∀ v : M i, ψ a v = 0)
    (van : ∀ v : M i, ∃ j : I, ∃ a : i ≤ j, ψ a v = 0) :
    ∃ j : I, ∃ a : i ≤ j, ∀ v : M i, ψ a v = 0 := by
  classical
  suffices h : ∃ j : I, ∃ a : i ≤ j, ∀ g ∈ G, ψ a g = 0 by
    obtain ⟨j, a, hj⟩ := h
    exact ⟨j, a, gen a hj⟩
  clear gen
  induction G using Finset.induction_on with
  | empty => exact ⟨i, le_rfl, by simp⟩
  | @insert g G _ ih =>
    obtain ⟨j, a, hj⟩ := van g
    obtain ⟨k, b, hk⟩ := ih
    obtain ⟨l, c, d⟩ := exists_ge_ge j k
    refine ⟨l, a.trans c, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [comp a c, hj, zero]
    · rw [comp b d, hk v hv, zero]

end StalkProof

theorem OMA.solution : type_of% @OMA.S_mo_412330.main := by
  classical
  refine ⟨StalkProof.liftZero, ?_, ?_⟩
  · intro X _ _ I _ _ F _ φ generic comp zero fg spread van i
    let P (S : Set X) := ∃ j : I, ∃ a : i ≤ j, ∀ x ∈ S, ∀ v : F i x, φ a x v = 0
    have join {S T R : Set X} (hs : P S) (ht : P T) (cover : R ⊆ S ∪ T) : P R := by
      obtain ⟨j, a, hj⟩ := hs
      obtain ⟨k, b, hk⟩ := ht
      obtain ⟨l, c, d⟩ := exists_ge_ge j k
      refine ⟨l, a.trans c, fun x hx v => ?_⟩
      rcases cover hx with h | h
      · rw [comp a c, hj x h v, zero]
      · rw [comp b d, hk x h v, zero]
    have allClosed (Z : Closeds X) : P Z := by
      induction Z using WellFoundedLT.induction with
      | ind Z ih =>
        have cut (U : Set X) (hu : IsOpen U) (hne : ((Z : Set X) ∩ U).Nonempty) :
            P ((Z : Set X) \ U) := by
          apply ih ⟨_, Z.isClosed.sdiff hu⟩
          refine lt_of_le_not_ge (show (Z : Set X) \ U ⊆ Z from Set.diff_subset) ?_
          obtain ⟨x, hx, hxu⟩ := hne
          exact fun h => (h hx).2 hxu
        by_contra bad
        have irr : IsIrreducible (Z : Set X) := by
          constructor
          · by_contra he
            exact bad ⟨i, le_rfl, fun x hx => (he ⟨x, hx⟩).elim⟩
          · intro U V hu hv hU hV
            by_contra he
            apply bad
            apply join (cut U hu hU) (cut V hv hV)
            intro x hx
            by_cases h : x ∈ U
            · exact Or.inr ⟨hx, fun hvx => he ⟨x, hx, h, hvx⟩⟩
            · exact Or.inl ⟨hx, h⟩
        obtain ⟨η, hη, hc⟩ := generic Z Z.isClosed irr
        obtain ⟨G, gen⟩ := fg i η
        obtain ⟨j, a, hj⟩ := StalkProof.liftZero (fun k => F k η)
          (fun h => φ h η) (fun a b => comp a b η) (fun a => zero a η) i G gen (van η i)
        obtain ⟨U, hu, hηu, kill⟩ := spread a Z η Z.isClosed irr hη hc hj
        have part : P ((Z : Set X) ∩ U) := ⟨j, a, kill⟩
        apply bad
        apply join (cut U hu ⟨η, hη, hηu⟩) part
        intro x hx
        by_cases h : x ∈ U
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl ⟨hx, h⟩
    obtain ⟨j, a, hj⟩ := allClosed ⟨Set.univ, isClosed_univ⟩
    exact ⟨j, a, fun x => hj x (Set.mem_univ x)⟩
  · letI : TopologicalSpace Bool := ⊤
    have full (S : Set Bool) (hs : IsClosed S) (x : Bool) (hx : x ∈ S) :
        S = Set.univ := by
      rcases (TopologicalSpace.isOpen_top_iff _).mp hs.isOpen_compl with h | h
      · apply Set.eq_univ_of_forall
        intro y
        by_contra hy
        have hm : y ∈ Sᶜ := hy
        rw [h] at hm
        exact hm
      · exact absurd hx (show x ∉ S from (h.symm ▸ Set.mem_univ x : x ∈ Sᶜ))
    refine ⟨Bool, inferInstance, inferInstance, ℕ, inferInstance, inferInstance,
      fun _ _ => ℕ, inferInstance, fun _ _ v => v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Z hz hir
      obtain ⟨x, hx⟩ := hir.1
      refine ⟨x, hx, ?_⟩
      exact (full _ isClosed_closure x (subset_closure (Set.mem_singleton x))).trans
        (full Z hz x hx).symm
    · intros
      rfl
    · intros
      rfl
    · intro i x
      refine ⟨{1}, ?_⟩
      intro j a h
      exact absurd (h 1 (by simp)) Nat.one_ne_zero
    · intro i j a Z η hz hir hη hc h
      exact absurd (h 1) Nat.one_ne_zero
    · intro x hx
      have h : (!x) ∈ ({x} : Set Bool) := by
        rw [full _ hx x rfl]
        exact Set.mem_univ _
      cases x <;> simp at h
    · exact ⟨true, 0, 1, fun _ _ => Nat.one_ne_zero⟩
