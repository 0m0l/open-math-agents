import OMAStatements.S_mo_40284

open OMA.S_mo_40284

private lemma finite_of_zariskiClosed1_ne_univ {k : Type} [Field k] {S : Set k}
    (hS : IsZariskiClosed1 S) (hne : S ≠ Set.univ) : S.Finite := by
  classical
  rcases hS with ⟨I, rfl⟩
  have hex : ∃ p ∈ I, p ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext x
    simp only [Set.mem_univ, iff_true]
    intro p hp
    rw [h p hp, Polynomial.eval_zero]
  rcases hex with ⟨p, hpI, hp0⟩
  have hsub : {x : k | ∀ q ∈ I, q.eval x = 0} ⊆ (p.roots.toFinset : Set k) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0,
      Polynomial.IsRoot.def]
    exact hx p hpI
  exact (p.roots.toFinset.finite_toSet).subset hsub

theorem OMA.solution : type_of% @OMA.S_mo_40284.main := by
  intro k _ _
  constructor
  · refine ⟨{MvPolynomial.X 0 - MvPolynomial.X 1}, ?_⟩
    ext ⟨x, y⟩
    simp [sub_eq_zero]
  · intro hclosed
    have h01 : ((0 : k), (1 : k)) ∉ {q : k × k | q.1 = q.2} := by
      simp
    rcases hclosed (0, 1) h01 with ⟨U, V, hU, hV, hmem, hdisj⟩
    have hU_ne : Uᶜ ≠ Set.univ := by
      intro h
      have : (0 : k) ∈ Uᶜ := h ▸ Set.mem_univ 0
      exact this hmem.1
    have hV_ne : Vᶜ ≠ Set.univ := by
      intro h
      have : (1 : k) ∈ Vᶜ := h ▸ Set.mem_univ 1
      exact this hmem.2
    have hUfin : Uᶜ.Finite := finite_of_zariskiClosed1_ne_univ hU hU_ne
    have hVfin : Vᶜ.Finite := finite_of_zariskiClosed1_ne_univ hV hV_ne
    have hunion : (Uᶜ ∪ Vᶜ).Finite := hUfin.union hVfin
    obtain ⟨x, hx⟩ := (Set.infinite_univ.sdiff hunion).nonempty
    have hxU : x ∈ U := by
      by_contra h
      exact hx.2 (Or.inl h)
    have hxV : x ∈ V := by
      by_contra h
      exact hx.2 (Or.inr h)
    exact Set.disjoint_left.mp hdisj (show (x, x) ∈ U ×ˢ V from ⟨hxU, hxV⟩) rfl
