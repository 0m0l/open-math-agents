import OMAStatements.S_mo_136828

private lemma separation_contra
    {M Mtilde : Type} [TopologicalSpace M] [TopologicalSpace Mtilde]
    {p : Mtilde → M} {τ : Mtilde → Mtilde}
    {S : Set M} {Stilde U₁ U₂ : Set Mtilde}
    (hMtilde : IsConnected (Set.univ : Set Mtilde))
    (hp_open : IsOpenMap p)
    (hp_closed : IsClosedMap p)
    (hτ_cont : Continuous τ)
    (hτ_inv : ∀ x, τ (τ x) = x)
    (hp_fib : ∀ x y, p x = p y → x = y ∨ x = τ y)
    (hSc_conn : IsConnected Sᶜ)
    (hStilde_closed : IsClosed Stilde)
    (hdisj : Disjoint Stilde (τ '' Stilde))
    (hp_pre : p ⁻¹' S = Stilde ∪ τ '' Stilde)
    (hU₁_open : IsOpen U₁)
    (hU₂_open : IsOpen U₂)
    (hU₁_ne : U₁.Nonempty)
    (hU₂_ne : U₂.Nonempty)
    (hU_disj : Disjoint U₁ U₂)
    (hU_union : U₁ ∪ U₂ = Stildeᶜ)
    (hτS_sub : τ '' Stilde ⊆ U₁) : False := by
  have hU₂_sub_Sc : p '' U₂ ⊆ Sᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxS
    have hxpre : x ∈ Stilde ∪ τ '' Stilde := by
      rw [← hp_pre]
      exact hxS
    rcases hxpre with hx1 | hx2
    · have : x ∈ Stildeᶜ := by rw [← hU_union]; exact Or.inr hx
      exact this hx1
    · exact Set.disjoint_left.mp hU_disj (hτS_sub hx2) hx
  have hcl_sub : p '' closure U₂ ∩ Sᶜ ⊆ p '' U₂ := by
    rintro y ⟨⟨x, hxcl, rfl⟩, hySc⟩
    have hx_not_pre : x ∉ Stilde ∪ τ '' Stilde := by
      rw [← hp_pre]
      exact hySc
    have hx_union : x ∈ U₁ ∪ U₂ := by
      rw [hU_union]
      intro hxS
      exact hx_not_pre (Or.inl hxS)
    rcases hx_union with hx1 | hx2
    · exfalso
      have hne := (mem_closure_iff.mp hxcl) U₁ hU₁_open hx1
      rcases hne with ⟨z, hz1, hz2⟩
      exact Set.disjoint_left.mp hU_disj hz1 hz2
    · exact ⟨x, hx2, rfl⟩
  have hSc_sub_pU₂ : Sᶜ ⊆ p '' U₂ := by
    have h1 : IsOpen (p '' U₂) := hp_open U₂ hU₂_open
    have h2 : IsOpen (p '' closure U₂)ᶜ := (hp_closed (closure U₂) isClosed_closure).isOpen_compl
    have hcov : Sᶜ ⊆ p '' U₂ ∪ (p '' closure U₂)ᶜ := by
      intro y hy
      by_cases hmem : y ∈ p '' closure U₂
      · exact Or.inl (hcl_sub ⟨hmem, hy⟩)
      · exact Or.inr hmem
    have hne1 : (Sᶜ ∩ p '' U₂).Nonempty := by
      rcases hU₂_ne with ⟨x, hx⟩
      exact ⟨p x, hU₂_sub_Sc ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
    intro y hy
    by_contra hy_not
    have hy_compl : y ∈ (p '' closure U₂)ᶜ := by
      intro hmem
      exact hy_not (hcl_sub ⟨hmem, hy⟩)
    have hne2 : (Sᶜ ∩ (p '' closure U₂)ᶜ).Nonempty := ⟨y, hy, hy_compl⟩
    rcases hSc_conn.2 (p '' U₂) (p '' closure U₂)ᶜ h1 h2 hcov hne1 hne2 with ⟨z, _, hz1, hz2⟩
    exact hz2 (Set.image_mono subset_closure hz1)
  have hU₁_diff_sub : U₁ \ (τ '' Stilde) ⊆ τ '' U₂ := by
    rintro z ⟨hz1, hz_not_τS⟩
    have hz_not_S : z ∉ Stilde := by
      have : z ∈ Stildeᶜ := by rw [← hU_union]; exact Or.inl hz1
      exact this
    have hpz_Sc : p z ∈ Sᶜ := by
      intro hpzS
      have : z ∈ Stilde ∪ τ '' Stilde := by rw [← hp_pre]; exact hpzS
      rcases this with h | h
      · exact hz_not_S h
      · exact hz_not_τS h
    rcases hSc_sub_pU₂ hpz_Sc with ⟨u, hu2, hpu⟩
    rcases hp_fib z u hpu.symm with rfl | rfl
    · exact False.elim (Set.disjoint_left.mp hU_disj hz1 hu2)
    · exact ⟨u, hu2, rfl⟩
  have hclU₁_not_sub : ¬ closure U₁ ⊆ U₁ := by
    intro hsub
    have hcl_eq : closure U₁ = U₁ := Set.Subset.antisymm hsub subset_closure
    have hU₁_closed : IsClosed U₁ := closure_eq_iff_isClosed.mp hcl_eq
    have hcov : (Set.univ : Set Mtilde) ⊆ U₁ ∪ U₁ᶜ := by
      intro x _; exact em (x ∈ U₁)
    have hne1 : ((Set.univ : Set Mtilde) ∩ U₁).Nonempty := by
      rcases hU₁_ne with ⟨x, hx⟩; exact ⟨x, trivial, hx⟩
    have hne2 : ((Set.univ : Set Mtilde) ∩ U₁ᶜ).Nonempty := by
      rcases hU₂_ne with ⟨x, hx⟩
      exact ⟨x, trivial, fun hx1 => Set.disjoint_left.mp hU_disj hx1 hx⟩
    rcases hMtilde.2 U₁ U₁ᶜ hU₁_open hU₁_closed.isOpen_compl hcov hne1 hne2 with ⟨z, _, hz1, hz2⟩
    exact hz2 hz1
  rw [Set.not_subset] at hclU₁_not_sub
  rcases hclU₁_not_sub with ⟨w, hw_cl, hw_not_U₁⟩
  have hw_not_U₂ : w ∉ U₂ := by
    intro hw2
    rcases (mem_closure_iff.mp hw_cl) U₂ hU₂_open hw2 with ⟨z, hz2, hz1⟩
    exact Set.disjoint_left.mp hU_disj hz1 hz2
  have hw_Stilde : w ∈ Stilde := by
    by_contra hw_not
    have : w ∈ U₁ ∪ U₂ := by rw [hU_union]; exact hw_not
    rcases this with h1 | h2
    · exact hw_not_U₁ h1
    · exact hw_not_U₂ h2
  have hτS_closed : IsClosed (τ '' Stilde) := by
    have heq : τ '' Stilde = τ ⁻¹' Stilde := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [hτ_inv] using hy
      · intro hx
        exact ⟨τ x, hx, hτ_inv x⟩
    rw [heq]
    exact hStilde_closed.preimage hτ_cont
  have hw_cl_diff : w ∈ closure (U₁ \ (τ '' Stilde)) := by
    rw [mem_closure_iff]
    intro W hW hwW
    have hw_not_τS : w ∉ τ '' Stilde := Set.disjoint_left.mp hdisj hw_Stilde
    have hW' : IsOpen (W ∩ (τ '' Stilde)ᶜ) := hW.inter hτS_closed.isOpen_compl
    rcases (mem_closure_iff.mp hw_cl) (W ∩ (τ '' Stilde)ᶜ) hW' ⟨hwW, hw_not_τS⟩ with
      ⟨z, ⟨hzW, hz_not_τS⟩, hz1⟩
    exact ⟨z, hzW, hz1, hz_not_τS⟩
  have hw_cl_τU₂ : w ∈ closure (τ '' U₂) := closure_mono hU₁_diff_sub hw_cl_diff
  have hτw_cl_U₂ : τ w ∈ closure U₂ := by
    have h1 : τ w ∈ closure (τ '' (τ '' U₂)) :=
      image_closure_subset_closure_image hτ_cont ⟨w, hw_cl_τU₂, rfl⟩
    have h2 : τ '' (τ '' U₂) ⊆ U₂ := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [hτ_inv]
      exact hu
    exact closure_mono h2 h1
  have hτw_U₁ : τ w ∈ U₁ := hτS_sub ⟨w, hw_Stilde, rfl⟩
  rcases (mem_closure_iff.mp hτw_cl_U₂) U₁ hU₁_open hτw_U₁ with ⟨z, hz1, hz2⟩
  exact Set.disjoint_left.mp hU_disj hz1 hz2

theorem OMA.solution : type_of% @OMA.S_mo_136828.main := by
  intro M Mtilde _ _ p τ S Stilde hMtilde _ hp_open hp_closed hτ_cont hτ_inv _ hp_fib
    _ hSc_conn hStilde_closed hStilde_conn hdisj hp_pre
  constructor
  · rcases hStilde_conn.1 with ⟨x, hx⟩
    refine ⟨τ x, ?_⟩
    intro hmem
    exact Set.disjoint_left.mp hdisj hmem ⟨x, hx, rfl⟩
  · intro U V hU hV hsub hUne hVne
    by_contra h_empty
    let U₁ := U ∩ Stildeᶜ
    let U₂ := V ∩ Stildeᶜ
    have hU₁_open : IsOpen U₁ := hU.inter hStilde_closed.isOpen_compl
    have hU₂_open : IsOpen U₂ := hV.inter hStilde_closed.isOpen_compl
    have hU₁_ne : U₁.Nonempty := by
      rcases hUne with ⟨x, hxS, hxU⟩; exact ⟨x, hxU, hxS⟩
    have hU₂_ne : U₂.Nonempty := by
      rcases hVne with ⟨x, hxS, hxV⟩; exact ⟨x, hxV, hxS⟩
    have hU_disj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact h_empty ⟨x, hx1.2, hx1.1, hx2.1⟩
    have hU_union : U₁ ∪ U₂ = Stildeᶜ := by
      ext x
      constructor
      · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
      · intro hx
        rcases hsub hx with hxU | hxV
        · exact Or.inl ⟨hxU, hx⟩
        · exact Or.inr ⟨hxV, hx⟩
    have hτS_conn : IsConnected (τ '' Stilde) := hStilde_conn.image τ hτ_cont.continuousOn
    have hτS_sub_union : τ '' Stilde ⊆ U₁ ∪ U₂ := by
      rw [hU_union]
      intro x hx hxS
      exact Set.disjoint_left.mp hdisj hxS hx
    by_cases h1 : (τ '' Stilde ∩ U₁).Nonempty
    · have hτS_sub_U₁ : τ '' Stilde ⊆ U₁ := by
        intro x hx
        by_contra hx_not
        have hx2 : x ∈ U₂ := by
          rcases hτS_sub_union hx with h | h
          · exact False.elim (hx_not h)
          · exact h
        rcases hτS_conn.2 U₁ U₂ hU₁_open hU₂_open hτS_sub_union h1 ⟨x, hx, hx2⟩ with
          ⟨z, _, hz1, hz2⟩
        exact Set.disjoint_left.mp hU_disj hz1 hz2
      exact separation_contra hMtilde hp_open hp_closed hτ_cont hτ_inv hp_fib hSc_conn
        hStilde_closed hdisj hp_pre hU₁_open hU₂_open hU₁_ne hU₂_ne hU_disj hU_union hτS_sub_U₁
    · have hτS_sub_U₂ : τ '' Stilde ⊆ U₂ := by
        intro x hx
        rcases hτS_sub_union hx with hx1 | hx2
        · exact False.elim (h1 ⟨x, hx, hx1⟩)
        · exact hx2
      exact separation_contra hMtilde hp_open hp_closed hτ_cont hτ_inv hp_fib hSc_conn
        hStilde_closed hdisj hp_pre hU₂_open hU₁_open hU₂_ne hU₁_ne hU_disj.symm
        (by rw [Set.union_comm]; exact hU_union) hτS_sub_U₂
