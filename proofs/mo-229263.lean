import OMAStatements.S_mo_229263

open OMA.S_mo_229263

namespace OMA.P_mo_229263

open scoped InnerProductSpace

lemma key {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : H →ₗ.[ℂ] H) (hd : Dense (N.domain : Set H)) (hs : N.IsFormalAdjoint N)
    (x : N.domain) (z : H) (h : ∀ u : N.domain, ⟪z, (u : H)⟫_ℂ = ⟪(x : H), N u⟫_ℂ) :
    N x = z := by
  have hle := hs.le_adjoint hd
  rw [hle.2 (x := x) (y := ⟨x, hle.1 x.2⟩) rfl]
  exact LinearPMap.adjoint_apply_eq hd _ h

end OMA.P_mo_229263

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_229263.main := by
  intro H _ _ _ N hd hs ⟨Q, R, S, h1, h2, h3, h4⟩
  apply le_antisymm
  · have hle := hs.le_adjoint hd
    have hc : _root_.IsClosed (N.adjoint.graph : Set (H × H)) := LinearPMap.adjoint_isClosed hd
    exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hle) hc
  · intro p hp
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 hp
    set v := p.1
    set w := p.2
    have hadj : ∀ u : N.domain, ⟪w, (u : H)⟫_ℂ = ⟪v, N u⟫_ℂ := by
      intro u
      rw [← hy2, ← hy1]
      exact LinearPMap.adjoint_isFormalAdjoint hd y u
    -- Q u ∈ dom N with N (Q u) = u - R u
    have hQ : ∀ u : N.domain, ∃ hq : Q u ∈ N.domain, N ⟨Q u, hq⟩ = (u : H) - R u := by
      intro u
      obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff _).1 (h1 u)
      have hz1' : (z : H) = Q u := hz1
      have hq : Q u ∈ N.domain := by rw [← hz1']; exact z.2
      have : z = ⟨Q u, hq⟩ := Subtype.ext hz1'
      exact ⟨hq, by rw [← this]; exact hz2⟩
    have hv : v = ContinuousLinearMap.adjoint Q w + ContinuousLinearMap.adjoint R v := by
      apply hd.eq_of_inner_left ℂ
      intro u hu
      obtain ⟨hq, hNq⟩ := hQ ⟨u, hu⟩
      have e1 := hadj ⟨Q u, hq⟩
      rw [hNq] at e1
      simp only at e1
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left, e1, inner_sub_right]
      ring
    let f : H → H × H := fun a =>
      (ContinuousLinearMap.adjoint Q a + ContinuousLinearMap.adjoint R v,
        a - ContinuousLinearMap.adjoint S a + ContinuousLinearMap.adjoint S w)
    have hf : Continuous f := by fun_prop
    have hmaps : Set.MapsTo f (N.domain : Set H) (N.graph : Set (H × H)) := by
      intro a ha
      have hm : ContinuousLinearMap.adjoint Q a + ContinuousLinearMap.adjoint R v ∈ N.domain :=
        N.domain.add_mem (h3 ⟨a, ha⟩) (h4 v)
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
      refine ⟨⟨_, hm⟩, rfl, ?_⟩
      apply OMA.P_mo_229263.key N hd hs
      intro u
      have e2 := h2 u
      have e3 := hadj u
      simp only
      rw [inner_add_left, inner_add_left, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, e2,
        inner_sub_right]
      have e4 : ContinuousLinearMap.adjoint R v = v - ContinuousLinearMap.adjoint Q w := by
        rw [eq_sub_iff_add_eq']; exact hv.symm
      have e5 : ⟪ContinuousLinearMap.adjoint R v, N u⟫_ℂ = ⟪w, S u⟫_ℂ := by
        rw [e4, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, e2, inner_sub_right, ← e3]
        ring
      rw [e5]
    have hw : w ∈ closure (N.domain : Set H) := hd w
    have := map_mem_closure hf hw hmaps
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    have hfw : f w = p := by
      simp only [f, sub_add_cancel]
      rw [← hv]
    rw [hfw] at this
    exact this
