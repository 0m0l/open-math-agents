import OMAStatements.S_mo_495770

theorem OMA.solution : type_of% @OMA.S_mo_495770.main := by
  let g : Circle → ℝ × ℝ := fun z => ((z : ℂ).re, (z : ℂ).im)
  let f : Circle ⊕ Circle → ℝ × ℝ := Sum.elim g g
  have hg_cont : Continuous g :=
    (Complex.continuous_re.comp continuous_subtype_val).prodMk
      (Complex.continuous_im.comp continuous_subtype_val)
  have hg_inj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply Complex.ext
    · exact congrArg Prod.fst hab
    · exact congrArg Prod.snd hab
  refine ⟨f, hg_cont.sumElim hg_cont, ?_, ?_, ?_⟩
  · intro s
    cases s with
    | inl z =>
      refine ⟨Set.range Sum.inl, isOpen_range_inl.mem_nhds ⟨z, rfl⟩, ?_⟩
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      exact congrArg Sum.inl (hg_inj hab)
    | inr z =>
      refine ⟨Set.range Sum.inr, isOpen_range_inr.mem_nhds ⟨z, rfl⟩, ?_⟩
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      exact congrArg Sum.inr (hg_inj hab)
  · intro t
    have hfun : (fun θ : ℝ => g (Circle.exp θ)) = fun θ : ℝ => (Real.cos θ, Real.sin θ) := by
      ext θ <;> simp [g, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hderiv : HasDerivAt (fun θ : ℝ => (Real.cos θ, Real.sin θ)) (-Real.sin t, Real.cos t) t :=
      (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
    have hne : (-Real.sin t, Real.cos t) ≠ (0, 0) := by
      intro h
      have h1 : Real.sin t = 0 := by
        have := congrArg Prod.fst h
        linarith
      have h2 : Real.cos t = 0 := congrArg Prod.snd h
      have h3 := Real.sin_sq_add_cos_sq t
      rw [h1, h2] at h3
      norm_num at h3
    refine ⟨?_, ?_, hne⟩
    · simpa [f, hfun] using hderiv
    · simpa [f, hfun] using hderiv
  · have hrange_eq : Set.range f = Set.range g := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        cases s with
        | inl z => exact ⟨z, rfl⟩
        | inr z => exact ⟨z, rfl⟩
      · rintro ⟨z, rfl⟩
        exact ⟨Sum.inl z, rfl⟩
    have hconn_range : ConnectedSpace (Set.range f) := by
      have hconn_set : IsConnected (Set.range f) := by
        rw [hrange_eq]
        exact isConnected_range hg_cont
      exact Subtype.connectedSpace hconn_set
    have hcard_range : Nat.card (ConnectedComponents (Set.range f)) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    have hcard_dom : Nat.card (ConnectedComponents (Circle ⊕ Circle)) = 2 := by
      have hcont_b : Continuous (Sum.elim (fun _ : Circle => false) (fun _ : Circle => true)) :=
        continuous_const.sumElim continuous_const
      let e : ConnectedComponents (Circle ⊕ Circle) ≃ Bool :=
        { toFun := Quotient.lift (Sum.elim (fun _ => false) (fun _ => true)) (by
            intro a b hab
            have hab' : a ∈ connectedComponent b := by
              have : connectedComponent a = connectedComponent b := hab
              rw [← this]
              exact mem_connectedComponent
            have hconn : IsConnected (connectedComponent b) := isConnected_connectedComponent
            have hpre := hconn.image _ hcont_b.continuousOn
            exact hpre.isPreconnected.subsingleton
              ⟨a, hab', rfl⟩ ⟨b, mem_connectedComponent, rfl⟩)
          invFun := fun b =>
            match b with
            | false => ConnectedComponents.mk (Sum.inl 1)
            | true => ConnectedComponents.mk (Sum.inr 1)
          left_inv := by
            intro c
            refine Quotient.inductionOn' c fun s => ?_
            cases s with
            | inl z =>
              change ConnectedComponents.mk (Sum.inl 1) = ConnectedComponents.mk (Sum.inl z)
              exact Quotient.sound (connectedComponent_eq
                ((isConnected_univ.image Sum.inl continuous_inl.continuousOn).subset_connectedComponent
                  ⟨1, Set.mem_univ _, rfl⟩ ⟨z, Set.mem_univ _, rfl⟩))
            | inr z =>
              change ConnectedComponents.mk (Sum.inr 1) = ConnectedComponents.mk (Sum.inr z)
              exact Quotient.sound (connectedComponent_eq
                ((isConnected_univ.image Sum.inr continuous_inr.continuousOn).subset_connectedComponent
                  ⟨1, Set.mem_univ _, rfl⟩ ⟨z, Set.mem_univ _, rfl⟩))
          right_inv := by
            intro b
            cases b <;> rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [hcard_range, hcard_dom]
    omega
