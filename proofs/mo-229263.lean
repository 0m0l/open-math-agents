import OMAStatements.S_mo_229263

namespace OMA.P_mo_229263

private lemma eq_of_inner_eq_on_dense {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} (hD : Dense (D : Set H))
    {a b : H} (h : ∀ u : D, inner ℂ a (u : H) = inner ℂ b (u : H)) : a = b := by
  have hsub : ∀ u : H, u ∈ (D : Set H) → inner ℂ (a - b) u = 0 := by
    intro u hu
    rw [inner_sub_left, h ⟨u, hu⟩, sub_self]
  have hcont : Continuous (fun u : H => inner ℂ (a - b) u) :=
    continuous_const.inner continuous_id
  have hall : ∀ u : H, inner ℂ (a - b) u = 0 := by
    intro u
    have hmem : u ∈ closure (D : Set H) := hD u
    have hclosed : IsClosed {u : H | inner ℂ (a - b) u = 0} :=
      isClosed_eq hcont continuous_const
    exact closure_minimal hsub hclosed hmem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (a - b)))

theorem proof : type_of% @OMA.S_mo_229263.main := by
  intro H _ _ _ N hDense hSymm ⟨Q, R, S, hNQ, hQN, hQadj, hRadj⟩
  apply le_antisymm
  · -- N.graph.topologicalClosure ≤ N.adjoint.graph
    have hle_op : N ≤ N.adjoint := hSymm.le_adjoint hDense
    have hle : N.graph ≤ N.adjoint.graph := by
      rintro ⟨u, v⟩ huv
      rcases (LinearPMap.mem_graph_iff (f := N)).mp huv with ⟨hu, h1, h2⟩
      dsimp at h1 h2; subst h1; subst h2
      rw [LinearPMap.mem_graph_iff]
      exact ⟨⟨hu, hle_op.1 hu.2⟩, rfl, (hle_op.2 rfl).symm⟩
    have hclosed : IsClosed (N.adjoint.graph : Set (H × H)) :=
      N.adjoint_isClosed hDense
    exact Submodule.topologicalClosure_minimal N.graph hle hclosed
  · -- N.adjoint.graph ≤ N.graph.topologicalClosure
    rintro ⟨x, y⟩ hxy
    rcases (LinearPMap.mem_graph_iff (f := N.adjoint)).mp hxy with ⟨hx, hx1, hx2⟩
    dsimp at hx1 hx2
    subst hx1; subst hx2
    -- Extract adjoint relation: ∀ u : N.domain, inner ℂ (N.adjoint hx) u = inner ℂ hx (N u)
    have hadj : ∀ u : N.domain, inner ℂ (N.adjoint hx) (u : H) = inner ℂ (hx : H) (N u) :=
      fun u => (N.adjoint_isFormalAdjoint hDense) hx u
    -- Symmetry relation: ∀ u v : N.domain, inner ℂ (N u) v = inner ℂ u (N v)
    have hsym : ∀ u v : N.domain, inner ℂ (N u) (v : H) = inner ℂ (u : H) (N v) :=
      fun u v => hSymm u v
    -- 1. Q† (N.adjoint hx) + R† hx = hx
    have hx_eq : ContinuousLinearMap.adjoint Q (N.adjoint hx) + ContinuousLinearMap.adjoint R (hx : H) = (hx : H) := by
      apply eq_of_inner_eq_on_dense hDense
      intro u
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left]
      rcases (LinearPMap.mem_graph_iff (f := N)).mp (hNQ u) with ⟨w, hw1, hw2⟩
      dsimp at hw1 hw2
      rw [← hw1, hadj w, hw2, inner_sub_right, sub_add_cancel]
    -- 2. For all v : N.domain, N ⟨Q† v, hQadj v⟩ = v - S† v
    have hNQadj : ∀ v : N.domain, N ⟨ContinuousLinearMap.adjoint Q v, hQadj v⟩ =
        (v : H) - ContinuousLinearMap.adjoint S v := by
      intro v
      apply eq_of_inner_eq_on_dense hDense
      intro u
      rw [hsym ⟨ContinuousLinearMap.adjoint Q v, hQadj v⟩ u,
        ContinuousLinearMap.adjoint_inner_left, hQN u, inner_sub_right,
        inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
    -- 3. N.adjoint hx - S† (N.adjoint hx) + N ⟨R† hx, hRadj hx⟩ = N.adjoint hx
    have hy_eq : N.adjoint hx - ContinuousLinearMap.adjoint S (N.adjoint hx) +
        N ⟨ContinuousLinearMap.adjoint R (hx : H), hRadj (hx : H)⟩ = N.adjoint hx := by
      apply eq_of_inner_eq_on_dense hDense
      intro u
      rw [inner_add_left, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
        ← inner_sub_right, ← hQN u, ← ContinuousLinearMap.adjoint_inner_left,
        hsym ⟨ContinuousLinearMap.adjoint R (hx : H), hRadj (hx : H)⟩ u, ← inner_add_left,
        hx_eq, hadj u]
    -- 4. Continuous map Φ : H → H × H sending N.domain into N.graph and N.adjoint hx to (hx, N.adjoint hx)
    let Φ : H → H × H := fun v =>
      (ContinuousLinearMap.adjoint Q v + ContinuousLinearMap.adjoint R (hx : H),
       v - ContinuousLinearMap.adjoint S v + N ⟨ContinuousLinearMap.adjoint R (hx : H), hRadj (hx : H)⟩)
    have hΦ_cont : Continuous Φ :=
      ((ContinuousLinearMap.adjoint Q).continuous.add continuous_const).prodMk
        ((continuous_id.sub (ContinuousLinearMap.adjoint S).continuous).add continuous_const)
    have hΦ_y : Φ (N.adjoint hx) = ((hx : H), N.adjoint hx) := Prod.ext hx_eq hy_eq
    have hΦ_mem : ∀ v ∈ (N.domain : Set H), Φ v ∈ (N.graph : Set (H × H)) := by
      intro v hv
      have hdom : ContinuousLinearMap.adjoint Q v + ContinuousLinearMap.adjoint R (hx : H) ∈ N.domain :=
        N.domain.add_mem (hQadj ⟨v, hv⟩) (hRadj (hx : H))
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
      refine ⟨⟨ContinuousLinearMap.adjoint Q v + ContinuousLinearMap.adjoint R (hx : H), hdom⟩, rfl, ?_⟩
      have hadd : N ⟨ContinuousLinearMap.adjoint Q v + ContinuousLinearMap.adjoint R (hx : H), hdom⟩ =
          N ⟨ContinuousLinearMap.adjoint Q v, hQadj ⟨v, hv⟩⟩ +
            N ⟨ContinuousLinearMap.adjoint R (hx : H), hRadj (hx : H)⟩ :=
        N.map_add ⟨ContinuousLinearMap.adjoint Q v, hQadj ⟨v, hv⟩⟩
          ⟨ContinuousLinearMap.adjoint R (hx : H), hRadj (hx : H)⟩
      rw [hadd, hNQadj ⟨v, hv⟩]
    have hclos : Φ (N.adjoint hx) ∈ closure (N.graph : Set (H × H)) := by
      have h1 : Φ (N.adjoint hx) ∈ Φ '' closure (N.domain : Set H) := ⟨N.adjoint hx, hDense (N.adjoint hx), rfl⟩
      have h2 : Φ '' closure (N.domain : Set H) ⊆ closure (Φ '' (N.domain : Set H)) :=
        image_closure_subset_closure_image hΦ_cont
      have h3 : closure (Φ '' (N.domain : Set H)) ⊆ closure (N.graph : Set (H × H)) :=
        closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact hΦ_mem v hv)
      exact h3 (h2 h1)
    rw [hΦ_y] at hclos
    exact hclos

end OMA.P_mo_229263

theorem OMA.solution : type_of% @OMA.S_mo_229263.main :=
  OMA.P_mo_229263.proof
