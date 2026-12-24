import OMAStatements.S_mo_215388

private def lineTwoOrigins : TopologicalSpace (Option ℝ) where
  IsOpen s :=
    IsOpen (Option.some ⁻¹' s) ∧
      (none ∈ s → ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x| < ε → x ≠ 0 → Option.some x ∈ s)
  isOpen_univ := ⟨isOpen_univ, fun _ => ⟨1, one_pos, fun _ _ _ => trivial⟩⟩
  isOpen_inter s t hs ht := by
    refine ⟨hs.1.inter ht.1, fun hmem => ?_⟩
    rcases hs.2 hmem.1 with ⟨ε₁, hε₁, h1⟩
    rcases ht.2 hmem.2 with ⟨ε₂, hε₂, h2⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x hx hne => ?_⟩
    exact ⟨h1 x (lt_of_lt_of_le hx (min_le_left _ _)) hne,
      h2 x (lt_of_lt_of_le hx (min_le_right _ _)) hne⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun hmem => ?_⟩
    · rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun s hs => (hS s hs).1
    · rcases hmem with ⟨s, hs, hnone⟩
      rcases (hS s hs).2 hnone with ⟨ε, hε, hx⟩
      exact ⟨ε, hε, fun x hlt hne => ⟨s, hs, hx x hlt hne⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_215388.main := by
  refine ⟨Option ℝ, lineTwoOrigins, ?_, ?_⟩
  · let _ : TopologicalSpace (Option ℝ) := lineTwoOrigins
    intro x
    cases x with
    | some r =>
      let U : Set (Option ℝ) := Set.range Option.some
      have hUopen : IsOpen U := by
        refine ⟨?_, fun h => by rcases h with ⟨y, hy⟩; simp at hy⟩
        have : Option.some ⁻¹' U = Set.univ := by ext y; simp [U]
        rw [this]
        exact isOpen_univ
      refine ⟨U, hUopen, ⟨r, rfl⟩, ⟨?_⟩⟩
      refine
        { toFun := fun u => u.1.getD 0
          invFun := fun y => ⟨Option.some y, y, rfl⟩
          left_inv := fun u => by
            rcases u with ⟨v, y, rfl⟩
            rfl
          right_inv := fun y => rfl
          continuous_toFun := ?_
          continuous_invFun := ?_ }
      · rw [continuous_def]
        intro V hV
        let W : Set (Option ℝ) := Option.some '' V
        have hWopen : IsOpen W := by
          refine ⟨?_, fun h => by rcases h with ⟨y, _, hy⟩; simp at hy⟩
          have : Option.some ⁻¹' W = V := Set.preimage_image_eq V (Option.some_injective ℝ)
          rw [this]
          exact hV
        have hpre : (fun u : U => u.1.getD 0) ⁻¹' V = Subtype.val ⁻¹' W := by
          ext ⟨v, y, rfl⟩
          simp [W]
        rw [hpre]
        exact hWopen.preimage continuous_subtype_val
      · rw [continuous_def]
        intro S hS
        rw [isOpen_induced_iff] at hS
        rcases hS with ⟨W, hW, rfl⟩
        exact hW.1
    | none =>
      let U : Set (Option ℝ) := {u : Option ℝ | u ≠ Option.some 0}
      have hUopen : IsOpen U := by
        refine ⟨?_, fun _ => ⟨1, one_pos, fun x _ hne => by simp [U, hne]⟩⟩
        have : Option.some ⁻¹' U = ({0} : Set ℝ)ᶜ := by ext y; simp [U]
        rw [this]
        exact isClosed_singleton.isOpen_compl
      refine ⟨U, hUopen, by simp [U], ⟨?_⟩⟩
      let f : U → ℝ := fun u => u.1.getD 0
      let g : ℝ → U := fun y =>
        if hy : y = 0 then ⟨none, by simp [U]⟩ else ⟨Option.some y, by simp [U, hy]⟩
      refine
        { toFun := f
          invFun := g
          left_inv := fun u => by
            rcases u with ⟨v, hv⟩
            cases v with
            | none => simp [f, g]
            | some y =>
              have hy : y ≠ 0 := by intro h; exact hv (by simp [h])
              simp [f, g, hy]
          right_inv := fun y => by
            by_cases hy : y = 0
            · subst hy; simp [f, g]
            · simp [f, g, hy]
          continuous_toFun := ?_
          continuous_invFun := ?_ }
      · rw [continuous_def]
        intro V hV
        let W : Set (Option ℝ) := {u : Option ℝ | u.getD 0 ∈ V}
        have hWopen : IsOpen W := by
          refine ⟨?_, fun hnone => ?_⟩
          · have : Option.some ⁻¹' W = V := by ext y; simp [W]
            rw [this]
            exact hV
          · have h0 : (0 : ℝ) ∈ V := hnone
            rcases Metric.isOpen_iff.mp hV 0 h0 with ⟨ε, hε, hball⟩
            refine ⟨ε, hε, fun x hx _ => ?_⟩
            have : x ∈ Metric.ball (0 : ℝ) ε := by simpa [Metric.mem_ball, Real.dist_eq] using hx
            exact hball this
        have hpre : f ⁻¹' V = Subtype.val ⁻¹' W := rfl
        rw [hpre]
        exact hWopen.preimage continuous_subtype_val
      · rw [continuous_def]
        intro S hS
        rw [isOpen_induced_iff] at hS
        rcases hS with ⟨W, hW, rfl⟩
        rw [Metric.isOpen_iff]
        intro y hy
        by_cases hy0 : y = 0
        · subst hy0
          have hnone : none ∈ W := by simpa [g] using hy
          rcases hW.2 hnone with ⟨ε, hε, hx⟩
          refine ⟨ε, hε, fun z hz => ?_⟩
          by_cases hz0 : z = 0
          · subst hz0; simpa [g] using hnone
          · have hlt : |z| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hz
            simpa [g, hz0] using hx z hlt hz0
        · have hsome : Option.some y ∈ W := by simpa [g, hy0] using hy
          have hopen : IsOpen ((Option.some ⁻¹' W) ∩ ({0} : Set ℝ)ᶜ) :=
            hW.1.inter isClosed_singleton.isOpen_compl
          rcases Metric.isOpen_iff.mp hopen y ⟨hsome, hy0⟩ with ⟨ε, hε, hball⟩
          refine ⟨ε, hε, fun z hz => ?_⟩
          have hzmem := hball hz
          have hz0 : z ≠ 0 := hzmem.2
          simpa [g, hz0] using hzmem.1
  · let _ : TopologicalSpace (Option ℝ) := lineTwoOrigins
    intro ht2
    have hne : (none : Option ℝ) ≠ Option.some 0 := by simp
    rcases t2_separation hne with ⟨U, V, hU, hV, hnone, hzero, hdisj⟩
    rcases hU.2 hnone with ⟨ε₁, hε₁, h1⟩
    rcases Metric.isOpen_iff.mp hV.1 0 hzero with ⟨ε₂, hε₂, h2⟩
    let x : ℝ := min ε₁ ε₂ / 2
    have hxpos : 0 < x := by positivity
    have hxne : x ≠ 0 := ne_of_gt hxpos
    have hx1 : |x| < ε₁ := by
      rw [abs_of_pos hxpos]
      have : x < min ε₁ ε₂ := half_lt_self (lt_min hε₁ hε₂)
      exact lt_of_lt_of_le this (min_le_left _ _)
    have hx2 : x ∈ Metric.ball (0 : ℝ) ε₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hxpos]
      have : x < min ε₁ ε₂ := half_lt_self (lt_min hε₁ hε₂)
      exact lt_of_lt_of_le this (min_le_right _ _)
    have hUmem : Option.some x ∈ U := h1 x hx1 hxne
    have hVmem : Option.some x ∈ V := h2 hx2
    exact Set.disjoint_left.mp hdisj hUmem hVmem
