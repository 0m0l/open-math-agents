import OMAStatements.S_mo_98793

open CategoryTheory Limits Preadditive ZeroObject OMA.S_mo_98793

section Helpers

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

private def s9 {m : ℕ} {X A : C} (E : Extension m X A) : ExtensionHom E E where
  hom _ := 𝟙 _
  comm_left := Category.comp_id _
  comm_mid _ _ := by rw [Category.comp_id, Category.id_comp]
  comm_right := Category.id_comp _

private def r9 {m : ℕ} {X A : C} {E₁ E₂ E₃ : Extension m X A}
    (φ : ExtensionHom E₁ E₂) (ψ : ExtensionHom E₂ E₃) : ExtensionHom E₁ E₃ where
  hom k := φ.hom k ≫ ψ.hom k
  comm_left := by rw [← Category.assoc, φ.comm_left, ψ.comm_left]
  comm_mid k hk := by
    rw [← Category.assoc, φ.comm_mid k hk, Category.assoc, ψ.comm_mid k hk, ← Category.assoc]
  comm_right := by rw [Category.assoc, ψ.comm_right, φ.comm_right]

private noncomputable def r4 {m' : ℕ} {X A B : C} (E : Extension (m' + 1) X A) (g : A ⟶ B)
    (k : Fin (m' + 2)) : C :=
  if k.val = 0 then pushout g E.leftHom else E.obj k

private noncomputable def q4 {m' : ℕ} {X A B : C} (E : Extension (m' + 1) X A) (g : A ⟶ B)
    (k : ℕ) (hk : 0 < k) (hkm : k < m' + 2) :
    E.obj ⟨k, hkm⟩ ≅ r4 E g ⟨k, hkm⟩ :=
  eqToIso (if_neg (by show k ≠ 0; omega)).symm

private noncomputable def q9 {m' : ℕ} {X A B : C} (E : Extension (m' + 1) X A)
    (g : A ⟶ B) : pushout g E.leftHom ≅ r4 E g ⟨0, Nat.zero_lt_succ _⟩ :=
  eqToIso (if_pos rfl).symm

private noncomputable def q6 {m' : ℕ} {X A B : C} (E : Extension (m' + 1) X A) (g : A ⟶ B) :
    ∀ (k : ℕ) (hk : k < m' + 1), r4 E g ⟨k, by omega⟩ ⟶ r4 E g ⟨k + 1, by omega⟩
  | 0, hk =>
    (q9 E g).inv ≫
      (pushout.desc 0 (E.midHom 0 (Nat.zero_lt_succ m'))
        (by rw [comp_zero, E.exact.2.2.1.choose]) :
          pushout g E.leftHom ⟶ E.obj ⟨1, by omega⟩) ≫
      (q4 E g 1 (Nat.zero_lt_succ 0) (by omega)).hom
  | k' + 1, hk =>
    (q4 E g (k' + 1) (Nat.zero_lt_succ k') (by omega)).inv ≫
      E.midHom (k' + 1) hk ≫
      (q4 E g (k' + 2) (Nat.zero_lt_succ (k' + 1)) (by omega)).hom

private noncomputable def q2 :
    ∀ {m : ℕ} {X A B : C}, Extension m X A → (A ⟶ B) → Extension m X B
  | 0, X, A, B, E, g =>
    let Q := pushout g E.leftHom
    let inl : B ⟶ Q := pushout.inl g E.leftHom
    let inr : E.obj ⟨0, Nat.zero_lt_succ 0⟩ ⟶ Q := pushout.inr g E.leftHom
    let p' : Q ⟶ X := pushout.desc 0 E.rightHom (by rw [comp_zero, E.exact.2.2.choose])
    haveI : Mono E.leftHom := E.exact.1
    haveI : Epi E.rightHom := E.exact.2.1
    { obj := fun _ => Q
      leftHom := inl
      midHom := fun _ hk => absurd hk (Nat.not_lt_zero _)
      rightHom := p'
      exact := by
        refine ⟨Abelian.mono_inl_of_isColimit _ _ (colimit.isColimit (span g E.leftHom)),
          epi_of_epi_fac (pushout.inr_desc 0 E.rightHom _ : inr ≫ p' = E.rightHom),
          pushout.inl_desc _ _ _, ?_⟩
        rw [ShortComplex.exact_iff_mono_cokernel_desc]
        let cmap : cokernel E.leftHom ⟶ cokernel inl :=
          cokernel.map E.leftHom inl g inr pushout.condition.symm
        have : IsIso cmap :=
          isIso_cokernel_map_of_isPushout (IsPushout.of_hasPushout g E.leftHom).flip
        have hfac : cmap ≫ cokernel.desc inl p' (pushout.inl_desc _ _ _) =
            cokernel.desc E.leftHom E.rightHom E.exact.2.2.choose := by
          rw [← cancel_epi (cokernel.π E.leftHom)]
          dsimp only [cmap, p', inr, inl]
          rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, pushout.inr_desc,
            cokernel.π_desc]
        have : Mono (cmap ≫ cokernel.desc inl p' (pushout.inl_desc _ _ _)) := by
          rw [hfac]; exact E.exact.2.2.choose_spec.mono_cokernelDesc
        have : Mono (inv cmap ≫ (cmap ≫
            cokernel.desc inl p' (pushout.inl_desc _ _ _))) := inferInstance
        simpa using this }
  | m' + 1, X, A, B, E, g =>
    haveI : Mono E.leftHom := E.exact.1
    haveI : Epi E.rightHom := E.exact.2.1
    let d0 : pushout g E.leftHom ⟶ E.obj ⟨1, by omega⟩ :=
      pushout.desc 0 (E.midHom 0 (Nat.zero_lt_succ m'))
        (by rw [comp_zero, E.exact.2.2.1.choose])
    let leftHom : B ⟶ r4 E g ⟨0, Nat.zero_lt_succ _⟩ :=
      pushout.inl g E.leftHom ≫ (q9 E g).hom
    { obj := r4 E g
      leftHom := leftHom
      midHom := q6 E g
      rightHom := (q4 E g (m' + 1) (Nat.zero_lt_succ m') (Nat.lt_succ_self _)).inv ≫ E.rightHom
      exact := by
        have h_zero : q6 E g 0 (Nat.zero_lt_succ m') =
            (q9 E g).inv ≫ d0 ≫ (q4 E g 1 (Nat.zero_lt_succ _) (by omega)).hom := rfl
        have h_ne : ∀ (k : ℕ) (hk0 : 0 < k) (hk : k < m' + 1),
            q6 E g k hk =
              (q4 E g k hk0 (by omega)).inv ≫ E.midHom k hk ≫
                (q4 E g (k + 1) (by omega) (by omega)).hom := fun k hk0 hk => by
          cases k with
          | zero => exact absurd hk0 (Nat.lt_irrefl _)
          | succ k' => rfl
        have h_next : ∀ {R₀ R₁ : C} (d : E.obj ⟨0, Nat.zero_lt_succ (m' + 1)⟩ ⟶ R₀)
            (u : R₀ ⟶ R₁) (w0 : E.leftHom ≫ d = 0) (w1 : d ≫ u = 0),
            (ShortComplex.mk d u w1).Exact →
            ∃ w1' : (pushout.desc 0 d (by rw [comp_zero, w0]) :
                pushout g E.leftHom ⟶ R₀) ≫ u = 0,
              (ShortComplex.mk (pushout.desc 0 d (by rw [comp_zero, w0]) :
                pushout g E.leftHom ⟶ R₀) u w1').Exact := by
          intro R₀ R₁ d u w0 w1 hex
          let d' : pushout g E.leftHom ⟶ R₀ :=
            pushout.desc 0 d (by rw [comp_zero, w0])
          have hw1' : d' ≫ u = 0 := by
            apply pushout.hom_ext
            · dsimp only [d']; rw [pushout.inl_desc_assoc, zero_comp, comp_zero]
            · dsimp only [d']; rw [pushout.inr_desc_assoc, w1, comp_zero]
          refine ⟨hw1', ?_⟩
          rw [ShortComplex.exact_iff_mono_cokernel_desc]
          have hcok : d ≫ cokernel.π d' = 0 := by
            have h := congrArg (pushout.inr g E.leftHom ≫ ·) (cokernel.condition d')
            dsimp only [d'] at h ⊢
            rw [pushout.inr_desc_assoc] at h
            exact h.trans comp_zero
          let cmap : cokernel d ⟶ cokernel d' := cokernel.desc d (cokernel.π d') hcok
          have hkiso : IsIso cmap := by
            refine ⟨cokernel.desc d' (cokernel.π d) (by
              apply pushout.hom_ext
              · dsimp only [d']; rw [pushout.inl_desc_assoc, zero_comp, comp_zero]
              · dsimp only [d']; rw [pushout.inr_desc_assoc, cokernel.condition, comp_zero]),
              ?_, ?_⟩
            · rw [← cancel_epi (cokernel.π d)]
              dsimp only [cmap]
              rw [cokernel.π_desc_assoc, cokernel.π_desc, Category.comp_id]
            · rw [← cancel_epi (cokernel.π d')]
              dsimp only [cmap]
              rw [cokernel.π_desc_assoc, cokernel.π_desc, Category.comp_id]
          have hfac : cmap ≫ cokernel.desc d' u hw1' = cokernel.desc d u w1 := by
            rw [← cancel_epi (cokernel.π d)]
            dsimp only [cmap]
            rw [cokernel.π_desc_assoc, cokernel.π_desc, cokernel.π_desc]
          have : Mono (cmap ≫ cokernel.desc d' u hw1') := by
            rw [hfac]; exact hex.mono_cokernelDesc
          have hcomp : Mono (inv cmap ≫ (cmap ≫ cokernel.desc d' u hw1')) := inferInstance
          rw [IsIso.inv_hom_id_assoc] at hcomp
          exact hcomp
        refine ⟨have : Mono (pushout.inl g E.leftHom) :=
            Abelian.mono_inl_of_isColimit _ _ (colimit.isColimit (span g E.leftHom))
          mono_comp _ _, inferInstance, ?_, ?_, ?_⟩
        · have hw : leftHom ≫ q6 E g 0 (Nat.zero_lt_succ m') = 0 := by
            rw [h_zero]
            dsimp only [leftHom, d0]
            simp only [Category.assoc, Iso.hom_inv_id_assoc, pushout.inl_desc_assoc,
              zero_comp]
          refine ⟨hw, ?_⟩
          have hstep : (ShortComplex.mk (pushout.inl g E.leftHom) d0
              (pushout.inl_desc _ _ _)).Exact := by
            rw [ShortComplex.exact_iff_mono_cokernel_desc]
            let cmap : cokernel E.leftHom ⟶ cokernel (pushout.inl g E.leftHom) :=
              cokernel.map E.leftHom (pushout.inl g E.leftHom) g
                (pushout.inr g E.leftHom) pushout.condition.symm
            have : IsIso cmap :=
              isIso_cokernel_map_of_isPushout (IsPushout.of_hasPushout g E.leftHom).flip
            have hfac : cmap ≫ cokernel.desc (pushout.inl g E.leftHom) d0
                (pushout.inl_desc _ _ _) =
                cokernel.desc E.leftHom (E.midHom 0 (Nat.zero_lt_succ m'))
                  E.exact.2.2.1.choose := by
              rw [← cancel_epi (cokernel.π E.leftHom)]
              dsimp only [cmap, d0]
              rw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, pushout.inr_desc,
                cokernel.π_desc]
            have : Mono (cmap ≫ cokernel.desc (pushout.inl g E.leftHom) d0
                (pushout.inl_desc _ _ _)) := by
              rw [hfac]; exact E.exact.2.2.1.choose_spec.mono_cokernelDesc
            have hcomp : Mono (inv cmap ≫ (cmap ≫
                cokernel.desc (pushout.inl g E.leftHom) d0
                  (pushout.inl_desc _ _ _))) := inferInstance
            rw [IsIso.inv_hom_id_assoc] at hcomp
            exact hcomp
          have hsc : ShortComplex.mk leftHom (q6 E g 0 (Nat.zero_lt_succ m')) hw ≅
              ShortComplex.mk (pushout.inl g E.leftHom) d0
                (pushout.inl_desc _ _ _) :=
            ShortComplex.isoMk (Iso.refl B) (q9 E g).symm
              (q4 E g 1 (Nat.zero_lt_succ _) (by omega)).symm
              (by dsimp only [leftHom, Iso.symm]
                  rw [Iso.refl_hom, Category.id_comp, Category.assoc, Iso.hom_inv_id,
                    Category.comp_id])
              (by dsimp only [Iso.symm]; rw [h_zero, Category.assoc, Category.assoc,
                    Iso.hom_inv_id, Category.comp_id])
          exact (ShortComplex.exact_iff_of_iso hsc).2 hstep
        · intro k hk
          cases m' with
          | zero => exact absurd hk (Nat.not_lt_zero _)
          | succ m'' =>
            by_cases hk0 : k = 0
            · rcases hk0 with rfl
              have h2 := h_ne 1 (Nat.zero_lt_succ 0) (by omega)
              have hex := h_next (E.midHom 0 (Nat.zero_lt_succ _)) (E.midHom 1 (by omega))
                E.exact.2.2.1.choose (E.exact.2.2.2.1 0 (Nat.zero_lt_succ _)).choose
                (E.exact.2.2.2.1 0 (Nat.zero_lt_succ _)).choose_spec
              have hw : q6 E g 0 (Nat.zero_lt_succ _) ≫ q6 E g 1 (by omega) = 0 := by
                rw [h_zero, h2]
                dsimp only [d0]
                simp only [Category.assoc, Iso.hom_inv_id_assoc]
                rw [reassoc_of% hex.choose, zero_comp, comp_zero]
              refine ⟨hw, ?_⟩
              have hsc : ShortComplex.mk (q6 E g 0 (Nat.zero_lt_succ _))
                    (q6 E g 1 (by omega)) hw ≅
                  ShortComplex.mk d0 (E.midHom 1 (by omega)) hex.choose :=
                ShortComplex.isoMk (q9 E g).symm
                  (q4 E g 1 (Nat.zero_lt_succ _) (by omega)).symm
                  (q4 E g 2 (Nat.zero_lt_succ _) (by omega)).symm
                  (by dsimp only [Iso.symm]; rw [h_zero, Category.assoc, Category.assoc,
                        Iso.hom_inv_id, Category.comp_id])
                  (by dsimp only [Iso.symm]; rw [h2, Category.assoc, Category.assoc,
                        Iso.hom_inv_id, Category.comp_id])
              exact (ShortComplex.exact_iff_of_iso hsc).2 hex.choose_spec
            · have h1 := h_ne k (by omega) (by omega)
              have h2 := h_ne (k + 1) (by omega) (by omega)
              have hex := E.exact.2.2.2.1 k hk
              have hw : q6 E g k (by omega) ≫ q6 E g (k + 1) (by omega) = 0 := by
                rw [h1, h2]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
                rw [reassoc_of% hex.choose, zero_comp, comp_zero]
              refine ⟨hw, ?_⟩
              have hsc : ShortComplex.mk (q6 E g k (by omega))
                    (q6 E g (k + 1) (by omega)) hw ≅
                  ShortComplex.mk (E.midHom k (by omega)) (E.midHom (k + 1) (by omega)) hex.choose :=
                ShortComplex.isoMk (q4 E g k (by omega) (by omega)).symm
                  (q4 E g (k + 1) (by omega) (by omega)).symm
                  (q4 E g (k + 2) (by omega) (by omega)).symm
                  (by dsimp only [Iso.symm]; rw [h1]; simp)
                  (by dsimp only [Iso.symm]; rw [h2]; simp)
              exact (ShortComplex.exact_iff_of_iso hsc).2 hex.choose_spec
        · cases m' with
          | zero =>
            have hex := h_next (E.midHom 0 (Nat.zero_lt_succ 0)) E.rightHom
              E.exact.2.2.1.choose E.exact.2.2.2.2.choose E.exact.2.2.2.2.choose_spec
            have hw : q6 E g 0 (Nat.zero_lt_succ 0) ≫
                ((q4 E g 1 (Nat.zero_lt_succ 0) (Nat.lt_succ_self _)).inv ≫ E.rightHom) = 0 := by
              rw [h_zero]; simp [d0, hex.choose]
            refine ⟨hw, ?_⟩
            have hsc : ShortComplex.mk (q6 E g 0 (Nat.zero_lt_succ 0))
                  ((q4 E g 1 (Nat.zero_lt_succ 0) (Nat.lt_succ_self _)).inv ≫ E.rightHom) hw ≅
                ShortComplex.mk d0 E.rightHom hex.choose :=
              ShortComplex.isoMk (q9 E g).symm
                (q4 E g 1 (Nat.zero_lt_succ 0) (Nat.lt_succ_self _)).symm (Iso.refl X)
                (by dsimp only [Iso.symm]; rw [h_zero]; simp) (by simp)
            exact (ShortComplex.exact_iff_of_iso hsc).2 hex.choose_spec
          | succ m'' =>
            have hlast := h_ne (m'' + 1) (Nat.zero_lt_succ m'') (Nat.lt_succ_self _)
            have hw : q6 E g (m'' + 1) (Nat.lt_succ_self _) ≫
                ((q4 E g (m'' + 2) (Nat.zero_lt_succ _) (Nat.lt_succ_self _)).inv ≫
                  E.rightHom) = 0 := by
              rw [hlast]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
              rw [E.exact.2.2.2.2.choose, comp_zero]
            refine ⟨hw, ?_⟩
            have hsc : ShortComplex.mk (q6 E g (m'' + 1) (Nat.lt_succ_self _))
                  ((q4 E g (m'' + 2) (Nat.zero_lt_succ _) (Nat.lt_succ_self _)).inv ≫
                    E.rightHom) hw ≅
                ShortComplex.mk (E.midHom (m'' + 1) (Nat.lt_succ_self _)) E.rightHom
                  E.exact.2.2.2.2.choose :=
              ShortComplex.isoMk
                (q4 E g (m'' + 1) (Nat.zero_lt_succ _) (by omega)).symm
                (q4 E g (m'' + 2) (Nat.zero_lt_succ _) (Nat.lt_succ_self _)).symm (Iso.refl X)
                (by dsimp only [Iso.symm]; rw [hlast]; simp) (by simp)
            exact (ShortComplex.exact_iff_of_iso hsc).2 E.exact.2.2.2.2.choose_spec }

private noncomputable def r1 {m' : ℕ} {X A B : C} {E₁ E₂ : Extension (m' + 1) X A}
    (φ : ExtensionHom E₁ E₂) (g : A ⟶ B) (k : Fin (m' + 2)) :
    r4 E₁ g k ⟶ r4 E₂ g k :=
  if hk : k.val = 0 then
    (eqToIso (if_pos hk)).hom ≫
      pushout.desc
        (pushout.inl g E₂.leftHom)
        (φ.hom ⟨0, Nat.zero_lt_succ _⟩ ≫ pushout.inr g E₂.leftHom)
        (by rw [← Category.assoc, φ.comm_left, pushout.condition]) ≫
      (eqToIso (if_pos hk)).inv
  else
    (eqToIso (if_neg hk)).hom ≫ φ.hom k ≫ (eqToIso (if_neg hk)).inv

private noncomputable def t7 :
    ∀ {m : ℕ} {X A B : C} {E₁ E₂ : Extension m X A},
      ExtensionHom E₁ E₂ → (g : A ⟶ B) → ExtensionHom (q2 E₁ g) (q2 E₂ g)
  | 0, X, A, B, E₁, E₂, φ, g =>
    { hom := fun _ =>
        (pushout.desc
          (pushout.inl g E₂.leftHom)
          (φ.hom ⟨0, Nat.zero_lt_succ 0⟩ ≫ pushout.inr g E₂.leftHom)
          (by rw [← Category.assoc, φ.comm_left, pushout.condition]) :
            pushout g E₁.leftHom ⟶ pushout g E₂.leftHom)
      comm_left := by
        dsimp only [q2]
        rw [pushout.inl_desc]
      comm_mid := fun _ hk => absurd hk (Nat.not_lt_zero _)
      comm_right := by
        dsimp only [q2]
        apply pushout.hom_ext
        · rw [pushout.inl_desc_assoc, pushout.inl_desc, pushout.inl_desc]
        · rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
            φ.comm_right, pushout.inr_desc] }
  | m' + 1, X, A, B, E₁, E₂, φ, g =>
    { hom := r1 φ g
      comm_left := by
        dsimp only [q2]
        have h1 : r1 φ g ⟨0, Nat.zero_lt_succ _⟩ =
            (q9 E₁ g).inv ≫
              pushout.desc
                (pushout.inl g E₂.leftHom)
                (φ.hom ⟨0, Nat.zero_lt_succ _⟩ ≫ pushout.inr g E₂.leftHom)
                (by rw [← Category.assoc, φ.comm_left, pushout.condition]) ≫
              (q9 E₂ g).hom := by
          dsimp only [r1]; rw [dif_pos rfl]; rfl
        rw [h1, Category.assoc, Iso.hom_inv_id_assoc, pushout.inl_desc_assoc]
      comm_mid := fun k hk => by
        by_cases hk0 : k = 0
        · rcases hk0 with rfl
          dsimp only [q2]
          have h_zero₁ : q6 E₁ g 0 (Nat.zero_lt_succ m') =
              (q9 E₁ g).inv ≫
                (pushout.desc 0 (E₁.midHom 0 (Nat.zero_lt_succ m'))
                  (by rw [comp_zero, E₁.exact.2.2.1.choose]) :
                    pushout g E₁.leftHom ⟶ E₁.obj ⟨1, by omega⟩) ≫
                (q4 E₁ g 1 (Nat.zero_lt_succ _) (by omega)).hom := rfl
          have h_zero₂ : q6 E₂ g 0 (Nat.zero_lt_succ m') =
              (q9 E₂ g).inv ≫
                (pushout.desc 0 (E₂.midHom 0 (Nat.zero_lt_succ m'))
                  (by rw [comp_zero, E₂.exact.2.2.1.choose]) :
                    pushout g E₂.leftHom ⟶ E₂.obj ⟨1, by omega⟩) ≫
                (q4 E₂ g 1 (Nat.zero_lt_succ _) (by omega)).hom := rfl
          rw [h_zero₁, h_zero₂]
          have h0 : r1 φ g ⟨0, Nat.zero_lt_succ _⟩ =
              (q9 E₁ g).inv ≫
                pushout.desc
                  (pushout.inl g E₂.leftHom)
                  (φ.hom ⟨0, Nat.zero_lt_succ _⟩ ≫ pushout.inr g E₂.leftHom)
                  (by rw [← Category.assoc, φ.comm_left, pushout.condition]) ≫
                (q9 E₂ g).hom := by
            dsimp only [r1]; rw [dif_pos rfl]; rfl
          have h1 : r1 φ g ⟨1, by omega⟩ =
              (q4 E₁ g 1 (Nat.zero_lt_succ _) (by omega)).inv ≫ φ.hom ⟨1, by omega⟩ ≫
                (q4 E₂ g 1 (Nat.zero_lt_succ _) (by omega)).hom := by
            dsimp only [r1]; rw [dif_neg (by omega)]; rfl
          rw [h0, h1]
          have hcore :
              (pushout.desc 0 (E₁.midHom 0 (Nat.zero_lt_succ m'))
                (by rw [comp_zero, E₁.exact.2.2.1.choose]) :
                  pushout g E₁.leftHom ⟶ E₁.obj ⟨1, by omega⟩) ≫
                φ.hom ⟨1, by omega⟩ =
              pushout.desc
                (pushout.inl g E₂.leftHom)
                (φ.hom ⟨0, Nat.zero_lt_succ _⟩ ≫ pushout.inr g E₂.leftHom)
                (by rw [← Category.assoc, φ.comm_left, pushout.condition]) ≫
                (pushout.desc 0 (E₂.midHom 0 (Nat.zero_lt_succ m'))
                  (by rw [comp_zero, E₂.exact.2.2.1.choose]) :
                    pushout g E₂.leftHom ⟶ E₂.obj ⟨1, by omega⟩) := by
            apply pushout.hom_ext
            · simp only [pushout.inl_desc_assoc, zero_comp, pushout.inl_desc]
            · rw [pushout.inr_desc_assoc, φ.comm_mid 0 hk,
                pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hcore]
        · dsimp only [q2]
          have hne₁ : q6 E₁ g k hk =
              (q4 E₁ g k (by omega) (by omega)).inv ≫ E₁.midHom k hk ≫
                (q4 E₁ g (k + 1) (by omega) (by omega)).hom := by
            cases k with
            | zero => exact absurd rfl hk0
            | succ k' => rfl
          have hne₂ : q6 E₂ g k hk =
              (q4 E₂ g k (by omega) (by omega)).inv ≫ E₂.midHom k hk ≫
                (q4 E₂ g (k + 1) (by omega) (by omega)).hom := by
            cases k with
            | zero => exact absurd rfl hk0
            | succ k' => rfl
          rw [hne₁, hne₂]
          have h0 : r1 φ g ⟨k, by omega⟩ =
              (q4 E₁ g k (by omega) (by omega)).inv ≫ φ.hom ⟨k, by omega⟩ ≫
                (q4 E₂ g k (by omega) (by omega)).hom := by
            dsimp only [r1]; rw [dif_neg (by omega)]; rfl
          have h1 : r1 φ g ⟨k + 1, by omega⟩ =
              (q4 E₁ g (k + 1) (by omega) (by omega)).inv ≫ φ.hom ⟨k + 1, by omega⟩ ≫
                (q4 E₂ g (k + 1) (by omega) (by omega)).hom := by
            dsimp only [r1]; rw [dif_neg (by omega)]; rfl
          rw [h0, h1]
          simp [φ.comm_mid k hk]
      comm_right := by
        dsimp only [q2]
        have h1 : r1 φ g ⟨m' + 1, Nat.lt_succ_self _⟩ =
            (q4 E₁ g (m' + 1) (Nat.zero_lt_succ _) (Nat.lt_succ_self _)).inv ≫
              φ.hom ⟨m' + 1, Nat.lt_succ_self _⟩ ≫
              (q4 E₂ g (m' + 1) (Nat.zero_lt_succ _) (Nat.lt_succ_self _)).hom := by
          dsimp only [r1]; rw [dif_neg (by omega)]; rfl
        rw [h1]
        simp [φ.comm_right] }

private noncomputable def r5 {m' : ℕ} {X A B : C} (E : Extension (m' + 1) X A)
    (g : A ⟶ B) : pushout g E.leftHom ≅ (q2 E g).obj ⟨0, Nat.zero_lt_succ _⟩ :=
  q9 E g

private noncomputable def r0 {m' : ℕ} {X A B : C} (E : Extension (m' + 1) X A)
    (g : A ⟶ B) (k : ℕ) (hk0 : 0 < k) (hk : k < m' + 2) :
    E.obj ⟨k, hk⟩ ≅ (q2 E g).obj ⟨k, hk⟩ :=
  q4 E g k hk0 hk

private lemma t6 {m' : ℕ} {X A B : C} (E : Extension (m' + 1) X A) (g : A ⟶ B) :
    (q2 E g).leftHom = pushout.inl g E.leftHom ≫ (r5 E g).hom := rfl

private lemma s7 {m' : ℕ} {X A B : C} (E : Extension (m' + 1) X A)
    (g : A ⟶ B) (hk : 0 < m' + 1) :
    (r5 E g).hom ≫ (q2 E g).midHom 0 hk =
      pushout.desc 0 (E.midHom 0 hk) (by rw [comp_zero, E.exact.2.2.1.choose]) ≫
        (r0 E g 1 (Nat.zero_lt_succ 0) (by omega)).hom := by
  dsimp only [q2, r5, r0, q6]
  rw [Iso.hom_inv_id_assoc]

private lemma s8 {m' : ℕ} {X A B : C} (E : Extension (m' + 1) X A)
    (g : A ⟶ B) (k : ℕ) (hk0 : 0 < k) (hk : k < m' + 1) :
    (r0 E g k hk0 (by omega)).hom ≫ (q2 E g).midHom k hk =
      E.midHom k hk ≫ (r0 E g (k + 1) (Nat.zero_lt_succ k) (by omega)).hom := by
  cases k with
  | zero => exact absurd rfl (Nat.ne_of_gt hk0)
  | succ k' =>
    dsimp only [q2, r0, q6]
    rw [Iso.hom_inv_id_assoc]

private lemma t5 {m' : ℕ} {X A B : C} (E : Extension (m' + 1) X A) (g : A ⟶ B) :
    (r0 E g (m' + 1) (Nat.zero_lt_succ m') (Nat.lt_succ_self _)).hom ≫
        (q2 E g).rightHom =
      E.rightHom := by
  dsimp only [q2, r0]
  rw [Iso.hom_inv_id_assoc]

private noncomputable def q8 {m' : ℕ} {X A Y : C} (E : Extension (m' + 1) X A)
    (g : Y ⟶ X) (k : ℕ) (hk : k < m' + 1) :
    (E.pullback g).obj ⟨k, by omega⟩ ≅ E.obj ⟨k, by omega⟩ :=
  pbIso E g k hk

private noncomputable def r2 {m' : ℕ} {X A Y : C} (E : Extension (m' + 1) X A)
    (g : Y ⟶ X) :
    (E.pullback g).obj ⟨m' + 1, Nat.lt_succ_self _⟩ ≅ pullback E.rightHom g :=
  pbIsoLast E g

private lemma t3 {m' : ℕ} {X A Y : C} (E : Extension (m' + 1) X A) (g : Y ⟶ X) :
    (E.pullback g).leftHom ≫ (q8 E g 0 (Nat.zero_lt_succ m')).hom = E.leftHom := by
  dsimp only [Extension.pullback, q8]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma s5 {m' : ℕ} {X A Y : C} (E : Extension (m' + 1) X A) (g : Y ⟶ X)
    (k : ℕ) (hk : k < m' + 1) (hkm : k ≠ m') :
    (E.pullback g).midHom k hk ≫ (q8 E g (k + 1) (by omega)).hom =
      (q8 E g k hk).hom ≫ E.midHom k hk := by
  dsimp only [Extension.pullback, q8, pbMidHom]
  rw [dif_neg hkm, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma s6 {m' : ℕ} {X A Y : C} (E : Extension (m' + 1) X A) (g : Y ⟶ X) :
    (E.pullback g).midHom m' (Nat.lt_succ_self m') ≫ (r2 E g).hom =
      (q8 E g m' (Nat.lt_succ_self m')).hom ≫
        pullback.lift (E.midHom m' (Nat.lt_succ_self m')) 0
          (by rw [E.exact.2.2.2.2.choose, zero_comp]) := by
  dsimp only [Extension.pullback, q8, r2, pbMidHom]
  rw [dif_pos rfl]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id]

private lemma t2 {m' : ℕ} {X A Y : C} (E : Extension (m' + 1) X A) (g : Y ⟶ X) :
    (E.pullback g).rightHom =
      (r2 E g).hom ≫ pullback.snd E.rightHom g := rfl

private lemma v4 {I : Type v} (S : ShortComplex (Discrete I ⥤ C))
    (hS : ∀ i : I, (S.map ((evaluation (Discrete I) C).obj ⟨i⟩)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  ext ⟨i⟩
  change 𝟙 (S.homology.obj ⟨i⟩) = 0
  rw [← IsZero.iff_id_eq_zero]
  have hi := hS i
  rw [ShortComplex.exact_iff_isZero_homology] at hi
  exact hi.of_iso (S.mapHomologyIso ((evaluation (Discrete I) C).obj ⟨i⟩)).symm

private lemma s0 [HasCoproducts.{v} C] [AB4 C] {I : Type v}
    {X₁ X₂ X₃ : I → C} (f : ∀ i, X₁ i ⟶ X₂ i) (g : ∀ i, X₂ i ⟶ X₃ i)
    (h : ∀ i, ∃ w : f i ≫ g i = 0, (ShortComplex.mk (f i) (g i) w).Exact) :
    ∃ w : Limits.Sigma.map f ≫ Limits.Sigma.map g = 0,
      (ShortComplex.mk (Limits.Sigma.map f) (Limits.Sigma.map g) w).Exact := by
  have hw : Limits.Sigma.map f ≫ Limits.Sigma.map g = 0 := by
    apply Limits.Sigma.hom_ext
    intro i
    rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, ← Category.assoc, (h i).choose,
      zero_comp, comp_zero]
  refine ⟨hw, ?_⟩
  let φ₁ : Discrete.functor X₁ ⟶ Discrete.functor X₂ := Discrete.natTrans (fun i => f i.as)
  let φ₂ : Discrete.functor X₂ ⟶ Discrete.functor X₃ := Discrete.natTrans (fun i => g i.as)
  let S : ShortComplex (Discrete I ⥤ C) :=
    ShortComplex.mk φ₁ φ₂ (by ext ⟨i⟩; exact (h i).choose)
  have hS : S.Exact := by
    apply v4
    intro i
    exact (h i).choose_spec
  exact colim.exact_mapShortComplex hS (coproductIsCoproduct _) (coproductIsCoproduct _)
    (coproductIsCoproduct _) (Limits.Sigma.map f) (Limits.Sigma.map g)
    (fun ⟨i⟩ => Limits.Sigma.ι_map f i) (fun ⟨i⟩ => Limits.Sigma.ι_map g i)

private lemma t4 [HasCoproducts.{v} C] [AB4 C] {I : Type v}
    {X₁ X₂ : I → C} (f : ∀ i, X₁ i ⟶ X₂ i) (hf : ∀ i, Mono (f i)) :
    Mono (Limits.Sigma.map f) := by
  let α : Discrete.functor X₁ ⟶ Discrete.functor X₂ := Discrete.natTrans (fun i => f i.as)
  have : ∀ j : Discrete I, Mono (α.app j) := fun ⟨i⟩ => hf i
  have hα : Mono α := NatTrans.mono_of_mono_app α
  exact colim.map_mono' α (coproductIsCoproduct _) (coproductIsCoproduct _)
    (Limits.Sigma.map f) (fun ⟨i⟩ => Limits.Sigma.ι_map f i)

omit [Abelian C] in
private lemma t9 [HasCoproducts.{v} C] {I : Type v}
    {X₁ X₂ : I → C} (f : ∀ i, X₁ i ⟶ X₂ i) (hf : ∀ i, Epi (f i)) :
    Epi (Limits.Sigma.map f) := by
  let β : Discrete.functor X₁ ⟶ Discrete.functor X₂ := Discrete.natTrans (fun i => f i.as)
  have : ∀ j : Discrete I, Epi (β.app j) := fun ⟨i⟩ => hf i
  exact colim.map_epi' β (Cofan.mk (∐ X₁) (Limits.Sigma.ι X₁)) (coproductIsCoproduct X₂)
    (Limits.Sigma.map f) (fun ⟨i⟩ => Limits.Sigma.ι_map f i)

private noncomputable def q0 [HasCoproducts.{v} C] [AB4 C]
    {m : ℕ} {I : Type v} {X : I → C} {A : C} (E : ∀ i : I, Extension m (X i) A) :
    Extension m (∐ X) (∐ fun _ : I => A) where
  obj k := ∐ fun i => (E i).obj k
  leftHom := Limits.Sigma.map (fun i => (E i).leftHom)
  midHom k hk := Limits.Sigma.map (fun i => (E i).midHom k hk)
  rightHom := Limits.Sigma.map (fun i => (E i).rightHom)
  exact := by
    cases m with
    | zero =>
      exact ⟨t4 _ (fun i => (E i).exact.1),
        t9 _ (fun i => (E i).exact.2.1),
        s0 _ _ (fun i => (E i).exact.2.2)⟩
    | succ m' =>
      refine ⟨t4 _ (fun i => (E i).exact.1),
        t9 _ (fun i => (E i).exact.2.1),
        s0 _ _ (fun i => (E i).exact.2.2.1),
        fun k hk => s0 _ _ (fun i => (E i).exact.2.2.2.1 k hk),
        s0 _ _ (fun i => (E i).exact.2.2.2.2)⟩

private noncomputable def t8 [HasCoproducts.{v} C] [AB4 C]
    {m : ℕ} {I : Type v} {X : I → C} {A : C} {E₁ E₂ : ∀ i : I, Extension m (X i) A}
    (φ : ∀ i : I, ExtensionHom (E₁ i) (E₂ i)) :
    ExtensionHom (q0 E₁) (q0 E₂) where
  hom k := Limits.Sigma.map (fun i => (φ i).hom k)
  comm_left := by
    apply Limits.Sigma.hom_ext; intro i
    dsimp only [q0]
    rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, ← Category.assoc, (φ i).comm_left,
      Limits.Sigma.ι_map]
  comm_mid k hk := by
    apply Limits.Sigma.hom_ext; intro i
    dsimp only [q0]
    rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc,
      Limits.Sigma.ι_map, ← Category.assoc, (φ i).comm_mid k hk, Category.assoc]
  comm_right := by
    apply Limits.Sigma.hom_ext; intro i
    dsimp only [q0]
    rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, ← Category.assoc, (φ i).comm_right,
      Limits.Sigma.ι_map]

private lemma v5 (S₁ S₂ : ShortComplex C)
    (h₁ : S₁.Exact) (h₂ : S₂.Exact) :
    ∃ w : biprod.map S₁.f S₂.f ≫ biprod.map S₁.g S₂.g = 0,
      (ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g) w).Exact := by
  have hw : biprod.map S₁.f S₂.f ≫ biprod.map S₁.g S₂.g = 0 := by
    apply biprod.hom_ext <;> simp [S₁.zero, S₂.zero]
  refine ⟨hw, ?_⟩
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro Z u hu
  have hu₁ : (u ≫ biprod.fst) ≫ S₁.g = 0 := by
    have h := congrArg (· ≫ biprod.fst) hu
    simpa [Category.assoc] using h
  have hu₂ : (u ≫ biprod.snd) ≫ S₂.g = 0 := by
    have h := congrArg (· ≫ biprod.snd) hu
    simpa [Category.assoc] using h
  rcases h₁.exact_up_to_refinements (u ≫ biprod.fst) hu₁ with ⟨Z₁, π₁, hπ₁, x₁, hx₁⟩
  rcases h₂.exact_up_to_refinements (π₁ ≫ u ≫ biprod.snd) (by rw [Category.assoc, hu₂, comp_zero])
    with ⟨Z₂, π₂, hπ₂, x₂, hx₂⟩
  refine ⟨Z₂, π₂ ≫ π₁, epi_comp π₂ π₁, biprod.lift (π₂ ≫ x₁) x₂, ?_⟩
  apply biprod.hom_ext
  · simp [← hx₁]
  · simp [← hx₂]

private lemma v1 (B₁ B₂ B₃ B₄ : C) :
    ∃ w : (biprod.desc 0 (biprod.inl : B₂ ⟶ B₂ ⊞ B₃) : B₁ ⊞ B₂ ⟶ B₂ ⊞ B₃) ≫
        (biprod.desc 0 (biprod.inl : B₃ ⟶ B₃ ⊞ B₄) : B₂ ⊞ B₃ ⟶ B₃ ⊞ B₄) = 0,
      (ShortComplex.mk
        (biprod.desc 0 (biprod.inl : B₂ ⟶ B₂ ⊞ B₃) : B₁ ⊞ B₂ ⟶ B₂ ⊞ B₃)
        (biprod.desc 0 (biprod.inl : B₃ ⟶ B₃ ⊞ B₄) : B₂ ⊞ B₃ ⟶ B₃ ⊞ B₄) w).Exact := by
  have hw : (biprod.desc 0 (biprod.inl : B₂ ⟶ B₂ ⊞ B₃) : B₁ ⊞ B₂ ⟶ B₂ ⊞ B₃) ≫
      (biprod.desc 0 (biprod.inl : B₃ ⟶ B₃ ⊞ B₄) : B₂ ⊞ B₃ ⟶ B₃ ⊞ B₄) = 0 := by
    apply biprod.hom_ext' <;> simp
  refine ⟨hw, ?_⟩
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro Z u hu
  have husnd : u ≫ biprod.snd = 0 := by
    have h := congrArg (· ≫ (biprod.fst : B₃ ⊞ B₄ ⟶ B₃)) hu
    have hdesc : (biprod.desc 0 (biprod.inl : B₃ ⟶ B₃ ⊞ B₄) : B₂ ⊞ B₃ ⟶ B₃ ⊞ B₄) ≫
        biprod.fst = biprod.snd := by
      apply biprod.hom_ext' <;> simp
    rw [Category.assoc, hdesc, zero_comp] at h
    exact h
  refine ⟨Z, 𝟙 Z, inferInstance, biprod.lift (0 : Z ⟶ B₁) (u ≫ biprod.fst), ?_⟩
  apply biprod.hom_ext <;> simp [husnd]

private lemma w4 {P Q R : C} (f : P ⟶ R) (g : Q ⟶ R) [Epi f] :
    Epi (pullback.snd f g) := by
  rw [epi_iff_surjective_up_to_refinements]
  intro Z u
  rcases surjective_up_to_refinements_of_epi f (u ≫ g) with ⟨Z', π, hπ, v, hv⟩
  refine ⟨Z', π, hπ, pullback.lift v (π ≫ u) (by rw [← hv, Category.assoc]),
    (pullback.lift_snd _ _ _).symm⟩

private noncomputable def v3 {X A : C} {E₁ E₀ : Extension 0 X A}
    (φ : ExtensionHom E₁ E₀) : ExtensionHom E₀ E₁ :=
  let f : E₁.obj ⟨0, Nat.zero_lt_succ 0⟩ ⟶ E₀.obj ⟨0, Nat.zero_lt_succ 0⟩ :=
    φ.hom ⟨0, Nat.zero_lt_succ 0⟩
  have hmono0 : Mono E₀.leftHom := E₀.exact.1
  have hepi1 : Epi E₁.rightHom := E₁.exact.2.1
  have hmono : Mono f := by
    apply mono_of_cancel_zero
    intro Z u hu
    have hu_right : u ≫ E₁.rightHom = 0 := by
      rw [← φ.comm_right, ← Category.assoc, hu, zero_comp]
    rcases E₁.exact.2.2.choose_spec.exact_up_to_refinements u hu_right with
      ⟨Z', π, hπ, a, ha⟩
    have ha0 : a ≫ E₀.leftHom = 0 := by
      rw [← φ.comm_left, ← Category.assoc, ← ha, Category.assoc, hu, comp_zero]
    have ha_zero : a = 0 := (cancel_mono E₀.leftHom).mp (by simpa using ha0)
    rw [ha_zero, zero_comp] at ha
    exact (cancel_epi π).mp (by simpa using ha)
  have hepi : Epi f := by
    rw [epi_iff_surjective_up_to_refinements]
    intro Z u
    rcases surjective_up_to_refinements_of_epi E₁.rightHom (u ≫ E₀.rightHom) with
      ⟨Z', π, hπ, v, hv⟩
    have hdiff : (v ≫ f - π ≫ u) ≫ E₀.rightHom = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, φ.comm_right, ← hv, Category.assoc, sub_self]
    rcases E₀.exact.2.2.choose_spec.exact_up_to_refinements (v ≫ f - π ≫ u) hdiff with
      ⟨Z'', π', hπ', a, ha⟩
    refine ⟨Z'', π' ≫ π, epi_comp π' π, π' ≫ v - a ≫ E₁.leftHom, ?_⟩
    dsimp only [f] at ha ⊢
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc, φ.comm_left, ← ha,
      Preadditive.comp_sub, sub_sub_cancel]
  have : IsIso f := isIso_of_mono_of_epi f
  { hom := fun k =>
      (eqToIso (by congr 1; exact Fin.eq_zero k)).hom ≫ inv f ≫
        (eqToIso (by congr 1; exact (Fin.eq_zero k).symm)).hom
    comm_left := by
      simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
      rw [IsIso.comp_inv_eq, φ.comm_left]
    comm_mid := fun _ hk => absurd hk (Nat.not_lt_zero _)
    comm_right := by
      simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
      rw [IsIso.inv_comp_eq, φ.comm_right] }

private noncomputable abbrev q3 {m' : ℕ} {X A : C} (E₀ : Extension (m' + 1) X A)
    (k : ℕ) : C :=
  if h : k < m' + 1 then E₀.obj ⟨k, by omega⟩ else 0

private noncomputable abbrev q5 {m' : ℕ} {X A : C} (E₀ : Extension (m' + 1) X A)
    (k : ℕ) : C :=
  match k with
  | 0 => 0
  | k' + 1 => q3 E₀ k'

private noncomputable def v2 {m' : ℕ} {X A : C} {E₁ E₀ : Extension (m' + 1) X A}
    (φ : ExtensionHom E₁ E₀) :
    Σ E₁' : Extension (m' + 1) X A,
      ExtensionHom E₁' E₁ × { φ' : ExtensionHom E₁' E₀ // ∀ k : Fin (m' + 2), Epi (φ'.hom k) } :=
  let E₁' : Extension (m' + 1) X A :=
    { obj := fun k => E₁.obj k ⊞ (q5 E₀ k.val ⊞ q3 E₀ k.val)
      leftHom := E₁.leftHom ≫ biprod.inl
      midHom := fun k hk =>
        biprod.map (E₁.midHom k hk)
          (biprod.desc 0 (biprod.inl : q3 E₀ k ⟶ q5 E₀ (k + 1) ⊞ q3 E₀ (k + 1)))
      rightHom := biprod.desc E₁.rightHom 0
      exact := by
        have hmono : Mono (E₁.leftHom ≫ biprod.inl :
            A ⟶ E₁.obj ⟨0, Nat.zero_lt_succ _⟩ ⊞ (q5 E₀ 0 ⊞ q3 E₀ 0)) := by
          have : Mono E₁.leftHom := E₁.exact.1
          have : Mono (biprod.inl :
              E₁.obj ⟨0, Nat.zero_lt_succ _⟩ ⟶
                E₁.obj ⟨0, Nat.zero_lt_succ _⟩ ⊞ (q5 E₀ 0 ⊞ q3 E₀ 0)) :=
            mono_of_mono_fac (biprod.inl_fst : _ ≫ biprod.fst = 𝟙 _)
          exact mono_comp _ _
        have hepi : Epi (biprod.desc E₁.rightHom 0 :
            E₁.obj ⟨m' + 1, Nat.lt_succ_self _⟩ ⊞ (q5 E₀ (m' + 1) ⊞ q3 E₀ (m' + 1)) ⟶ X) := by
          have : Epi E₁.rightHom := E₁.exact.2.1
          exact epi_of_epi_fac (biprod.inl_desc E₁.rightHom 0)
        refine ⟨hmono, hepi, ?_, ?_, ?_⟩
        · have hw0 : (E₁.leftHom ≫ biprod.inl :
              A ⟶ E₁.obj ⟨0, Nat.zero_lt_succ _⟩ ⊞ (q5 E₀ 0 ⊞ q3 E₀ 0)) ≫
              biprod.map (E₁.midHom 0 (Nat.zero_lt_succ _))
                (biprod.desc 0 (biprod.inl : q3 E₀ 0 ⟶ q5 E₀ 1 ⊞ q3 E₀ 1)) = 0 := by
            rw [Category.assoc, biprod.inl_map, ← Category.assoc, E₁.exact.2.2.1.choose, zero_comp]
          refine ⟨hw0, ?_⟩
          rw [ShortComplex.exact_iff_exact_up_to_refinements]
          intro Z u hu
          have husnd_snd : (u ≫ biprod.snd) ≫ biprod.snd = 0 := by
            have h1 := congrArg (· ≫ biprod.snd) hu
            dsimp only at h1
            rw [Category.assoc, biprod.map_snd, zero_comp] at h1
            have h2 := congrArg (· ≫ (biprod.fst : q5 E₀ 1 ⊞ q3 E₀ 1 ⟶ q5 E₀ 1)) h1
            have hdesc : (biprod.desc 0 (biprod.inl : q3 E₀ 0 ⟶ q5 E₀ 1 ⊞ q3 E₀ 1) :
                q5 E₀ 0 ⊞ q3 E₀ 0 ⟶ q5 E₀ 1 ⊞ q3 E₀ 1) ≫ biprod.fst = biprod.snd := by
              apply biprod.hom_ext'
              · rw [← Category.assoc, biprod.inl_desc, zero_comp, biprod.inl_snd]
              · rw [← Category.assoc, biprod.inr_desc, biprod.inl_fst, biprod.inr_snd]
            rw [Category.assoc, Category.assoc, hdesc, zero_comp, ← Category.assoc] at h2
            exact h2
          have husnd : u ≫ biprod.snd = 0 := by
            apply biprod.hom_ext
            · exact IsZero.eq_of_tgt (isZero_zero C) _ _
            · simpa using husnd_snd
          have hufst : (u ≫ biprod.fst) ≫ E₁.midHom 0 (Nat.zero_lt_succ _) = 0 := by
            have h1 := congrArg (· ≫ biprod.fst) hu
            dsimp only at h1
            rw [Category.assoc, biprod.map_fst, zero_comp, ← Category.assoc] at h1
            exact h1
          rcases E₁.exact.2.2.1.choose_spec.exact_up_to_refinements (u ≫ biprod.fst) hufst with
            ⟨Z', π, hπ, a, ha⟩
          refine ⟨Z', π, hπ, a, ?_⟩
          dsimp only at ha ⊢
          apply biprod.hom_ext
          · simp only [Category.assoc, biprod.inl_fst, Category.comp_id]
            rw [← ha]
          · simp only [Category.assoc, biprod.inl_snd, comp_zero]
            rw [husnd, comp_zero]
        · intro k hk
          have hex₁ := E₁.exact.2.2.2.1 k hk
          have hex₂ := v1 (q5 E₀ k) (q3 E₀ k) (q3 E₀ (k + 1)) (q3 E₀ (k + 2))
          exact v5
            (ShortComplex.mk (E₁.midHom k (by omega)) (E₁.midHom (k + 1) (by omega)) hex₁.choose)
            (ShortComplex.mk (biprod.desc 0 (biprod.inl : q3 E₀ k ⟶ q5 E₀ (k + 1) ⊞ q3 E₀ (k + 1)))
              (biprod.desc 0 (biprod.inl : q3 E₀ (k + 1) ⟶ q5 E₀ (k + 2) ⊞ q3 E₀ (k + 2))) hex₂.choose)
            hex₁.choose_spec hex₂.choose_spec
        · have hwm : biprod.map (E₁.midHom m' (Nat.lt_succ_self _))
              (biprod.desc (0 : q5 E₀ m' ⟶ q5 E₀ (m' + 1) ⊞ q3 E₀ (m' + 1))
                (biprod.inl : q3 E₀ m' ⟶ q5 E₀ (m' + 1) ⊞ q3 E₀ (m' + 1))) ≫
              (biprod.desc E₁.rightHom 0 :
                E₁.obj ⟨m' + 1, Nat.lt_succ_self _⟩ ⊞ (q5 E₀ (m' + 1) ⊞ q3 E₀ (m' + 1)) ⟶ X) = 0 := by
            apply biprod.hom_ext'
            · simp [E₁.exact.2.2.2.2.choose]
            · simp
          refine ⟨hwm, ?_⟩
          rw [ShortComplex.exact_iff_exact_up_to_refinements]
          intro Z u hu
          have hufst : (u ≫ biprod.fst) ≫ E₁.rightHom = 0 := by
            have hdesc : biprod.fst ≫ E₁.rightHom =
                (biprod.desc E₁.rightHom 0 :
                  E₁.obj ⟨m' + 1, Nat.lt_succ_self _⟩ ⊞
                    (q5 E₀ (m' + 1) ⊞ q3 E₀ (m' + 1)) ⟶ X) := by
              apply biprod.hom_ext' <;> simp
            rw [Category.assoc, hdesc]
            exact hu
          rcases E₁.exact.2.2.2.2.choose_spec.exact_up_to_refinements (u ≫ biprod.fst) hufst with
            ⟨Z', π, hπ, b, hb⟩
          refine ⟨Z', π, hπ, biprod.lift b (biprod.lift 0 (π ≫ u ≫ biprod.snd ≫ biprod.fst)), ?_⟩
          dsimp only at hb ⊢
          apply biprod.hom_ext
          · simp [← hb]
          · simp only [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
            apply biprod.hom_ext
            · simp
            · have : (u ≫ biprod.snd) ≫ biprod.snd = 0 := by
                have hzero : q3 E₀ (m' + 1) = 0 := by
                  dsimp only [q3]; rw [dif_neg (Nat.lt_irrefl _)]
                exact IsZero.eq_of_tgt (by rw [hzero]; exact isZero_zero C) _ _
              simp [this] }
  let leftMap : ∀ k : ℕ, q5 E₀ k ⟶ E₀.obj ⟨min k (m' + 1), by omega⟩ := fun k =>
    match k with
    | 0 => 0
    | k' + 1 =>
      if h : k' < m' + 1 then
        eqToHom (by dsimp only [q5, q3]; rw [dif_pos h]) ≫
          E₀.midHom k' h ≫ eqToHom (by congr 1; ext; dsimp; omega)
      else 0
  let rightMap : ∀ k : ℕ, q3 E₀ k ⟶ E₀.obj ⟨min k (m' + 1), by omega⟩ := fun k =>
    if h : k < m' + 1 then
      eqToHom (by dsimp only [q3]; rw [dif_pos h]; congr 1; ext; dsimp; omega)
    else 0
  let φ'hom : ∀ k : Fin (m' + 2), E₁'.obj k ⟶ E₀.obj k := fun k =>
    biprod.desc (φ.hom k)
      (biprod.desc
        (leftMap k.val ≫ eqToHom (by congr 1; ext; dsimp; omega))
        (rightMap k.val ≫ eqToHom (by congr 1; ext; dsimp; omega)))
  let π₁ : ExtensionHom E₁' E₁ :=
    { hom := fun _ => biprod.fst
      comm_left := by dsimp only [E₁']; rw [Category.assoc, biprod.inl_fst, Category.comp_id]
      comm_mid := fun k hk => by dsimp only [E₁']; rw [biprod.map_fst]
      comm_right := by dsimp only [E₁']; apply biprod.hom_ext' <;> simp }
  let φ' : ExtensionHom E₁' E₀ :=
    { hom := φ'hom
      comm_left := by
        dsimp only [E₁', φ'hom]
        rw [Category.assoc, biprod.inl_desc, φ.comm_left]
      comm_mid := fun k hk => by
        dsimp only [E₁', φ'hom]
        apply biprod.hom_ext'
        · simp [φ.comm_mid k hk]
        · apply biprod.hom_ext'
          · rw [biprod.inr_map_assoc, biprod.inl_desc_assoc, zero_comp,
              biprod.inr_desc_assoc, biprod.inl_desc_assoc]
            cases k with
            | zero => exact IsZero.eq_of_src (isZero_zero C) _ _
            | succ k' =>
              dsimp only [leftMap]
              simp only [dif_pos (by omega : k' < m' + 1), Category.assoc, eqToHom_trans_assoc,
                eqToHom_refl, Category.id_comp]
              rw [(E₀.exact.2.2.2.1 k' (by omega)).choose, comp_zero]
          · rw [biprod.inr_map_assoc, biprod.inr_desc_assoc,
              biprod.inr_desc, biprod.inl_desc,
              biprod.inr_desc_assoc, biprod.inr_desc_assoc]
            dsimp only [rightMap, leftMap]
            simp only [dif_pos hk, Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.comp_id]
      comm_right := by
        dsimp only [E₁', φ'hom]
        apply biprod.hom_ext'
        · simp [φ.comm_right]
        · apply biprod.hom_ext'
          · rw [biprod.inr_desc_assoc, biprod.inl_desc_assoc]
            dsimp only [leftMap]
            simp only [dif_pos (Nat.lt_succ_self m'), Category.assoc, eqToHom_trans_assoc,
              eqToHom_refl, Category.id_comp]
            rw [E₀.exact.2.2.2.2.choose, comp_zero, biprod.inr_desc, comp_zero]
          · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc]
            dsimp only [rightMap]
            simp only [dif_neg (Nat.lt_irrefl _), zero_comp, biprod.inr_desc, comp_zero] }
  ⟨E₁', π₁, φ', by
    intro k
    by_cases hk : k.val < m' + 1
    · have hsplit : (biprod.inr ≫ biprod.inr : q3 E₀ k.val ⟶ E₁'.obj k) ≫ φ'.hom k =
          eqToHom (by dsimp only [q3]; rw [dif_pos hk]) := by
        dsimp only [φ', φ'hom, E₁', rightMap]
        simp only [Category.assoc, biprod.inr_desc, dif_pos hk, eqToHom_trans]
      have : Epi (eqToHom (by dsimp only [q3]; rw [dif_pos hk]) :
          q3 E₀ k.val ⟶ E₀.obj k) := inferInstance
      exact epi_of_epi_fac hsplit
    · have hkm : k = ⟨m' + 1, Nat.lt_succ_self _⟩ := by
        ext; dsimp; have := k.isLt; omega
      subst hkm
      rw [epi_iff_surjective_up_to_refinements]
      intro Z u
      have : Epi E₁.rightHom := E₁.exact.2.1
      rcases surjective_up_to_refinements_of_epi E₁.rightHom (u ≫ E₀.rightHom) with
        ⟨Z₁, π₁', hπ₁', v, hv⟩
      have hdiff : (π₁' ≫ u - v ≫ φ.hom ⟨m' + 1, Nat.lt_succ_self _⟩) ≫ E₀.rightHom = 0 := by
        rw [Preadditive.sub_comp, Category.assoc, Category.assoc, φ.comm_right, ← hv, sub_self]
      rcases E₀.exact.2.2.2.2.choose_spec.exact_up_to_refinements _ hdiff with
        ⟨Z₂, π₂, hπ₂, w, hw⟩
      refine ⟨Z₂, π₂ ≫ π₁', epi_comp π₂ π₁',
        biprod.lift (π₂ ≫ v)
          (biprod.lift (w ≫ eqToHom (by dsimp only [q5, q3]; rw [dif_pos (Nat.lt_succ_self m')]))
            0), ?_⟩
      dsimp only [φ', φ'hom, E₁', leftMap]
      simp only [biprod.lift_desc, dif_pos (Nat.lt_succ_self m'), Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp,
        zero_comp, add_zero]
      dsimp only at hw
      rw [← hw, Preadditive.comp_sub, add_sub_cancel]⟩

private lemma t1
    {B₀ B₁ C₀ C₁ D₀ D₁ XB XD Y : C}
    (f₀ : B₀ ⟶ C₀) (g₀ : D₀ ⟶ C₀) (f₁ : B₁ ⟶ C₁) (g₁ : D₁ ⟶ C₁)
    (dB : B₀ ⟶ B₁) (dC : C₀ ⟶ C₁) (dD : D₀ ⟶ D₁)
    (vB : B₁ ⟶ XB) (vD : D₁ ⟶ XD)
    (v : pullback f₁ g₁ ⟶ Y)
    (hf : dB ≫ f₁ = f₀ ≫ dC) (hg : dD ≫ g₁ = g₀ ≫ dC)
    (hw : pullback.lift (pullback.fst f₀ g₀ ≫ dB)
        (pullback.snd f₀ g₀ ≫ dD)
        (by rw [Category.assoc, hf, Category.assoc, hg, pullback.condition_assoc]) ≫ v = 0)
    (hvxB : ∀ {W : C} (x : W ⟶ pullback f₁ g₁), x ≫ v = 0 →
      (x ≫ pullback.fst f₁ g₁) ≫ vB = 0)
    (hvxD : ∀ {W : C} (x : W ⟶ pullback f₁ g₁), x ≫ v = 0 →
      (x ≫ pullback.snd f₁ g₁) ≫ vD = 0)
    (hB : ∃ wB : dB ≫ vB = 0, (ShortComplex.mk dB vB wB).Exact)
    (hD : ∃ wD : dD ≫ vD = 0, (ShortComplex.mk dD vD wD).Exact)
    (hprev : ∀ {W : C} (u : W ⟶ C₀), u ≫ dC = 0 →
      ∃ (W' : C) (π : W' ⟶ W) (_ : Epi π) (b : W' ⟶ B₀),
        b ≫ dB = 0 ∧ b ≫ f₀ = π ≫ u) :
    ∃ w : pullback.lift (pullback.fst f₀ g₀ ≫ dB)
        (pullback.snd f₀ g₀ ≫ dD)
        (by rw [Category.assoc, hf, Category.assoc, hg, pullback.condition_assoc]) ≫ v = 0,
      (ShortComplex.mk
        (pullback.lift (pullback.fst f₀ g₀ ≫ dB)
          (pullback.snd f₀ g₀ ≫ dD)
          (by rw [Category.assoc, hf, Category.assoc, hg, pullback.condition_assoc]))
        v w).Exact := by
  refine ⟨hw, ?_⟩
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro Z x hx
  dsimp only at hx
  rcases hB.choose_spec.exact_up_to_refinements (x ≫ pullback.fst f₁ g₁) (hvxB x hx) with
    ⟨Z₁, π₁, hπ₁, b₁, hb₁⟩
  rcases hD.choose_spec.exact_up_to_refinements
    (π₁ ≫ x ≫ pullback.snd f₁ g₁) (by rw [Category.assoc, hvxD x hx, comp_zero]) with
    ⟨Z₂, π₂, hπ₂, d₂, hd₂⟩
  dsimp only at hb₁ hd₂
  have hdisc : (π₂ ≫ b₁ ≫ f₀ - d₂ ≫ g₀) ≫ dC = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, ← hf, Category.assoc, ← hg,
      ← Category.assoc b₁ dB f₁, ← hb₁, ← Category.assoc d₂ dD g₁, ← hd₂]
    simp only [Category.assoc, pullback.condition, sub_self]
  rcases hprev (π₂ ≫ b₁ ≫ f₀ - d₂ ≫ g₀) hdisc with ⟨Z₃, π₃, hπ₃, b₀, hb₀_dB, hb₀_f⟩
  have hpi : Epi (π₃ ≫ π₂ ≫ π₁) := inferInstance
  refine ⟨Z₃, π₃ ≫ π₂ ≫ π₁, hpi,
    pullback.lift (π₃ ≫ π₂ ≫ b₁ - b₀) (π₃ ≫ d₂) (by
      simp only [Preadditive.sub_comp, Category.assoc, hb₀_f, Preadditive.comp_sub,
        sub_sub_cancel]),
    ?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      Preadditive.sub_comp, hb₀_dB, sub_zero, ← hb₁]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, ← hd₂]

private noncomputable def v6 {m' : ℕ} {X A : C} {E₁ E₂ E₀ : Extension (m' + 1) X A}
    (φ : ExtensionHom E₁ E₀) (ψ : ExtensionHom E₂ E₀)
    (hepi : ∀ k : Fin (m' + 2), Epi (φ.hom k)) :
    Σ F : Extension (m' + 1) X A, ExtensionHom F E₁ × ExtensionHom F E₂ :=
  let obj : Fin (m' + 2) → C := fun k => pullback (φ.hom k) (ψ.hom k)
  let leftHom : A ⟶ obj ⟨0, Nat.zero_lt_succ _⟩ :=
    pullback.lift E₁.leftHom E₂.leftHom (by rw [φ.comm_left, ψ.comm_left])
  let midHom : ∀ k : ℕ, (hk : k < m' + 1) → obj ⟨k, by omega⟩ ⟶ obj ⟨k + 1, by omega⟩ :=
    fun k hk =>
      pullback.lift (pullback.fst _ _ ≫ E₁.midHom k hk)
        (pullback.snd _ _ ≫ E₂.midHom k hk)
        (by rw [Category.assoc, Category.assoc, φ.comm_mid k hk, ψ.comm_mid k hk,
          pullback.condition_assoc])
  let rightHom : obj ⟨m' + 1, Nat.lt_succ_self _⟩ ⟶ X :=
    pullback.fst _ _ ≫ E₁.rightHom
  have hprev : ∀ (k : ℕ) (hk : k < m' + 1) {W : C} (u : W ⟶ E₀.obj ⟨k, by omega⟩),
      u ≫ E₀.midHom k hk = 0 →
      ∃ (W' : C) (π : W' ⟶ W) (_ : Epi π) (b : W' ⟶ E₁.obj ⟨k, by omega⟩),
        b ≫ E₁.midHom k hk = 0 ∧ b ≫ φ.hom ⟨k, by omega⟩ = π ≫ u := by
    intro k hk W u hu
    cases k with
    | zero =>
      rcases E₀.exact.2.2.1.choose_spec.exact_up_to_refinements u hu with ⟨W', π, hπ, a, ha⟩
      dsimp only at ha
      refine ⟨W', π, hπ, a ≫ E₁.leftHom, ?_, ?_⟩
      · rw [Category.assoc, E₁.exact.2.2.1.choose, comp_zero]
      · rw [Category.assoc, φ.comm_left, ← ha]
    | succ k' =>
      rcases (E₀.exact.2.2.2.1 k' (by omega)).choose_spec.exact_up_to_refinements u hu with
        ⟨W₁, π₁, hπ₁, c, hc⟩
      dsimp only at hc
      let idx : Fin (m' + 2) := ⟨k', by omega⟩
      have : Epi (φ.hom idx) := hepi idx
      rcases surjective_up_to_refinements_of_epi (φ.hom idx) c with
        ⟨W₂, π₂, hπ₂, x, hx⟩
      refine ⟨W₂, π₂ ≫ π₁, epi_comp π₂ π₁, x ≫ E₁.midHom k' (by omega), ?_, ?_⟩
      · rw [Category.assoc, (E₁.exact.2.2.2.1 k' (by omega)).choose, comp_zero]
      · rw [Category.assoc, φ.comm_mid k' (by omega), ← Category.assoc, ← hx, Category.assoc,
          ← hc, Category.assoc]
  let F : Extension (m' + 1) X A :=
    { obj := obj
      leftHom := leftHom
      midHom := midHom
      rightHom := rightHom
      exact := by
        have hmono : Mono leftHom := by
          have : Mono E₁.leftHom := E₁.exact.1
          exact mono_of_mono_fac (pullback.lift_fst E₁.leftHom E₂.leftHom _)
        have hepi_r : Epi rightHom := by
          have hright : rightHom = pullback.snd _ _ ≫ E₂.rightHom := by
            dsimp only [rightHom]
            rw [← φ.comm_right, ← ψ.comm_right, pullback.condition_assoc]
          rw [hright]
          have : Epi (φ.hom ⟨m' + 1, Nat.lt_succ_self _⟩) := hepi ⟨m' + 1, Nat.lt_succ_self _⟩
          have : Epi (pullback.snd (φ.hom ⟨m' + 1, Nat.lt_succ_self _⟩)
              (ψ.hom ⟨m' + 1, Nat.lt_succ_self _⟩)) :=
            w4 _ _
          have : Epi E₂.rightHom := E₂.exact.2.1
          exact epi_comp _ _
        refine ⟨hmono, hepi_r, ?_, ?_, ?_⟩
        · have hw0 : leftHom ≫ midHom 0 (Nat.zero_lt_succ _) = 0 := by
            apply pullback.hom_ext
            · dsimp only [leftHom, midHom]
              rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
                E₁.exact.2.2.1.choose, zero_comp]
            · dsimp only [leftHom, midHom]
              rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
                E₂.exact.2.2.1.choose, zero_comp]
          refine ⟨hw0, ?_⟩
          rw [ShortComplex.exact_iff_exact_up_to_refinements]
          intro Z x hx
          have hx₁ : (x ≫ pullback.fst _ _) ≫ E₁.midHom 0 (Nat.zero_lt_succ _) = 0 := by
            have h := congrArg (· ≫ pullback.fst _ _) hx
            dsimp only [midHom] at h
            rw [Category.assoc, pullback.lift_fst, zero_comp, ← Category.assoc] at h
            exact h
          have hx₂ : (x ≫ pullback.snd _ _) ≫ E₂.midHom 0 (Nat.zero_lt_succ _) = 0 := by
            have h := congrArg (· ≫ pullback.snd _ _) hx
            dsimp only [midHom] at h
            rw [Category.assoc, pullback.lift_snd, zero_comp, ← Category.assoc] at h
            exact h
          rcases E₁.exact.2.2.1.choose_spec.exact_up_to_refinements
            (x ≫ pullback.fst _ _) hx₁ with ⟨Z₁, π₁, hπ₁, a₁, ha₁⟩
          rcases E₂.exact.2.2.1.choose_spec.exact_up_to_refinements
            (π₁ ≫ x ≫ pullback.snd _ _) (by rw [Category.assoc, hx₂, comp_zero]) with
            ⟨Z₂, π₂, hπ₂, a₂, ha₂⟩
          change Z₁ ⟶ A at a₁
          change Z₂ ⟶ A at a₂
          dsimp only at ha₁ ha₂
          have ha_eq : π₂ ≫ a₁ = a₂ := by
            have : Mono E₀.leftHom := E₀.exact.1
            rw [← cancel_mono E₀.leftHom]
            conv_lhs => rw [Category.assoc, ← φ.comm_left]
            conv_rhs => rw [← ψ.comm_left]
            rw [← Category.assoc a₁, ← ha₁, ← Category.assoc a₂, ← ha₂]
            simp only [Category.assoc]
            rw [pullback.condition]
          refine ⟨Z₂, π₂ ≫ π₁, epi_comp π₂ π₁, a₂, ?_⟩
          apply pullback.hom_ext
          · dsimp only [leftHom]
            rw [Category.assoc, Category.assoc a₂, pullback.lift_fst, ← ha_eq,
              Category.assoc π₂ a₁ E₁.leftHom, ← ha₁, Category.assoc]
          · dsimp only [leftHom]
            rw [Category.assoc, Category.assoc a₂, pullback.lift_snd, ← ha₂,
              Category.assoc]
        · intro k hk
          exact t1
            (φ.hom ⟨k, by omega⟩) (ψ.hom ⟨k, by omega⟩)
            (φ.hom ⟨k + 1, by omega⟩) (ψ.hom ⟨k + 1, by omega⟩)
            (E₁.midHom k (by omega)) (E₀.midHom k (by omega)) (E₂.midHom k (by omega))
            (E₁.midHom (k + 1) (by omega)) (E₂.midHom (k + 1) (by omega))
            (midHom (k + 1) (by omega))
            (φ.comm_mid k (by omega)) (ψ.comm_mid k (by omega))
            (by
              apply pullback.hom_ext
              · dsimp only [midHom]
                rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
                  Category.assoc, (E₁.exact.2.2.2.1 k hk).choose, comp_zero, zero_comp]
              · dsimp only [midHom]
                rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
                  Category.assoc, (E₂.exact.2.2.2.1 k hk).choose, comp_zero, zero_comp])
            (fun x hx => by
              have h := congrArg (· ≫ pullback.fst _ _) hx
              dsimp only [midHom] at h
              rw [Category.assoc, pullback.lift_fst, zero_comp, ← Category.assoc] at h
              exact h)
            (fun x hx => by
              have h := congrArg (· ≫ pullback.snd _ _) hx
              dsimp only [midHom] at h
              rw [Category.assoc, pullback.lift_snd, zero_comp, ← Category.assoc] at h
              exact h)
            (E₁.exact.2.2.2.1 k hk) (E₂.exact.2.2.2.1 k hk) (hprev k (by omega))
        · exact t1
            (φ.hom ⟨m', by omega⟩) (ψ.hom ⟨m', by omega⟩)
            (φ.hom ⟨m' + 1, Nat.lt_succ_self _⟩) (ψ.hom ⟨m' + 1, Nat.lt_succ_self _⟩)
            (E₁.midHom m' (Nat.lt_succ_self _)) (E₀.midHom m' (Nat.lt_succ_self _))
            (E₂.midHom m' (Nat.lt_succ_self _))
            E₁.rightHom E₂.rightHom rightHom
            (φ.comm_mid m' (Nat.lt_succ_self _)) (ψ.comm_mid m' (Nat.lt_succ_self _))
            (by
              dsimp only [rightHom]
              rw [pullback.lift_fst_assoc, Category.assoc, E₁.exact.2.2.2.2.choose,
                comp_zero])
            (fun x hx => by simpa [rightHom, Category.assoc] using hx)
            (fun x hx => by
              have hright : rightHom = pullback.snd _ _ ≫ E₂.rightHom := by
                dsimp only [rightHom]
                rw [← φ.comm_right, ← ψ.comm_right, pullback.condition_assoc]
              rw [hright, ← Category.assoc] at hx
              exact hx)
            E₁.exact.2.2.2.2 E₂.exact.2.2.2.2 (hprev m' (Nat.lt_succ_self _)) }
  let p₁ : ExtensionHom F E₁ :=
    { hom := fun k => pullback.fst (φ.hom k) (ψ.hom k)
      comm_left := by dsimp only [F, leftHom]; rw [pullback.lift_fst]
      comm_mid := fun k hk => by dsimp only [F, midHom]; rw [pullback.lift_fst]
      comm_right := rfl }
  let p₂ : ExtensionHom F E₂ :=
    { hom := fun k => pullback.snd (φ.hom k) (ψ.hom k)
      comm_left := by dsimp only [F, leftHom]; rw [pullback.lift_snd]
      comm_mid := fun k hk => by dsimp only [F, midHom]; rw [pullback.lift_snd]
      comm_right := by
        dsimp only [F, rightHom]
        rw [← φ.comm_right, ← ψ.comm_right, pullback.condition_assoc] }
  ⟨F, p₁, p₂⟩

private noncomputable def v7 :
    ∀ {m : ℕ} {X A : C} {E₁ E₂ E₀ : Extension m X A},
      ExtensionHom E₁ E₀ → ExtensionHom E₂ E₀ →
      Σ F : Extension m X A, ExtensionHom F E₁ × ExtensionHom F E₂
  | 0, _, _, _, E₂, _, φ, ψ =>
    ⟨E₂, r9 ψ (v3 φ), s9 E₂⟩
  | _ + 1, _, _, _, _, _, φ, ψ =>
    let cov := v2 φ
    let pb := v6 cov.2.2.1 ψ cov.2.2.2
    ⟨pb.1, r9 pb.2.1 cov.2.1, pb.2.2⟩

private def t0 {m : ℕ} {X A : C} (E₁ E₂ : Extension m X A) : Prop :=
  ∃ F : Extension m X A, Nonempty (ExtensionHom F E₁) ∧ Nonempty (ExtensionHom F E₂)

private lemma w3 {m : ℕ} {X A : C} {E₁ E₂ : Extension m X A}
    (h : Quot.mk (fun E E' : Extension m X A => Nonempty (ExtensionHom E E')) E₁ =
      Quot.mk (fun E E' : Extension m X A => Nonempty (ExtensionHom E E')) E₂) :
    t0 E₁ E₂ := by
  let P : Quot (fun E E' : Extension m X A => Nonempty (ExtensionHom E E')) → Prop :=
    Quot.lift (fun E => t0 E₁ E) (fun _ _ ⟨hab⟩ => propext ⟨
      fun ⟨F, ⟨α⟩, ⟨β⟩⟩ => ⟨F, ⟨α⟩, ⟨r9 β hab⟩⟩,
      fun ⟨F, ⟨α⟩, ⟨β⟩⟩ => by
        rcases v7 β hab with ⟨G, γ₁, γ₂⟩
        exact ⟨G, ⟨r9 γ₁ α⟩, ⟨γ₂⟩⟩⟩)
  have h1 : P (Quot.mk _ E₁) := ⟨E₁, ⟨s9 E₁⟩, ⟨s9 E₁⟩⟩
  rw [h] at h1
  exact h1

private noncomputable def q1 [HasCoproducts.{v} C] (I : Type v) (A : C) :
    (∐ fun _ : I => A) ⟶ A :=
  Limits.Sigma.desc (fun _ => 𝟙 A)

omit [Abelian C] in
private lemma w2 [HasCoproducts.{v} C] {I : Type v} {A : C} (j : I) :
    Limits.Sigma.ι (fun _ : I => A) j ≫ q1 I A = 𝟙 A := by
  dsimp only [q1]
  rw [Limits.Sigma.ι_desc]

omit [Abelian C] in
private lemma v9 [HasCoproducts.{v} C] {I : Type v} {A : C} (j : I)
    {Y : C} (g : A ⟶ Y) :
    Limits.Sigma.ι (fun _ : I => A) j ≫ q1 I A ≫ g = g := by
  rw [← Category.assoc, w2, Category.id_comp]

private noncomputable def q7 [HasCoproducts.{v} C] [AB4 C] {m : ℕ} {I : Type v} {X : I → C}
    {A : C} (E : ∀ i : I, Extension m (X i) A) (k : Fin (m + 1)) (i : I) :
    (E i).obj k ⟶ (q0 E).obj k :=
  Limits.Sigma.ι (fun j => (E j).obj k) i

private noncomputable def r6 [HasCoproducts.{v} C] [AB4 C] {m : ℕ} {I : Type v} {X : I → C}
    {A : C} (E : ∀ i : I, Extension m (X i) A) (k : Fin (m + 1)) {Y : C}
    (f : ∀ i : I, (E i).obj k ⟶ Y) :
    (q0 E).obj k ⟶ Y :=
  Limits.Sigma.desc f

private lemma s4 [HasCoproducts.{v} C] [AB4 C] {m : ℕ} {I : Type v} {X : I → C}
    {A : C} (E : ∀ i : I, Extension m (X i) A) (k : Fin (m + 1)) {Y : C}
    {f g : (q0 E).obj k ⟶ Y}
    (h : ∀ i : I, q7 E k i ≫ f = q7 E k i ≫ g) : f = g :=
  Limits.Sigma.hom_ext f g h

private lemma r8 [HasCoproducts.{v} C] [AB4 C] {m : ℕ} {I : Type v} {X : I → C}
    {A : C} (E : ∀ i : I, Extension m (X i) A) (k : Fin (m + 1)) {Y : C}
    (f : ∀ i : I, (E i).obj k ⟶ Y) (i : I) :
    q7 E k i ≫ r6 E k f = f i :=
  Limits.Sigma.ι_desc f i

private lemma s3 [HasCoproducts.{v} C] [AB4 C] {m : ℕ} {I : Type v} {X : I → C}
    {A : C} (E : ∀ i : I, Extension m (X i) A) (k : Fin (m + 1)) {Y Z : C}
    (f : ∀ i : I, (E i).obj k ⟶ Y) (g : Y ⟶ Z) (i : I) :
    q7 E k i ≫ r6 E k f ≫ g = f i ≫ g := by
  rw [← Category.assoc, r8]

private lemma s2 [HasCoproducts.{v} C] [AB4 C] {m : ℕ} {I : Type v} {X : I → C}
    {A : C} (E : ∀ i : I, Extension m (X i) A) (i : I) :
    (E i).leftHom ≫ q7 E ⟨0, Nat.zero_lt_succ m⟩ i =
      Limits.Sigma.ι (fun _ => A) i ≫ (q0 E).leftHom := by
  dsimp only [q7, q0]
  rw [Limits.Sigma.ι_map]

private lemma w7 [HasCoproducts.{v} C] [AB4 C] {m : ℕ} {I : Type v} {X : I → C}
    {A : C} (E : ∀ i : I, Extension m (X i) A) (k : ℕ) (hk : k < m) (i : I) :
    (E i).midHom k hk ≫ q7 E ⟨k + 1, by omega⟩ i =
      q7 E ⟨k, by omega⟩ i ≫ (q0 E).midHom k hk := by
  dsimp only [q7, q0]
  rw [Limits.Sigma.ι_map]

private lemma r7 [HasCoproducts.{v} C] [AB4 C] {m : ℕ} {I : Type v}
    {X : I → C} {A : C} (E : ∀ i : I, Extension m (X i) A) (k : ℕ) (hk : k < m)
    {Y : C} (g : (q0 E).obj ⟨k + 1, by omega⟩ ⟶ Y) (i : I) :
    (E i).midHom k hk ≫ q7 E ⟨k + 1, by omega⟩ i ≫ g =
      q7 E ⟨k, by omega⟩ i ≫ (q0 E).midHom k hk ≫ g := by
  rw [← Category.assoc, w7, Category.assoc]

private lemma s1 [HasCoproducts.{v} C] [AB4 C] {m : ℕ} {I : Type v} {X : I → C}
    {A : C} (E : ∀ i : I, Extension m (X i) A) (i : I) :
    q7 E ⟨m, Nat.lt_succ_self m⟩ i ≫ (q0 E).rightHom =
      (E i).rightHom ≫ Limits.Sigma.ι X i := by
  dsimp only [q7, q0]
  rw [Limits.Sigma.ι_map]

private noncomputable def v8 [HasCoproducts.{v} C] [AB4 C]
    {I : Type v} {X : I → C} {A : C} :
    ∀ {m : ℕ} (E : ∀ i : I, Extension m (X i) A) (j : I),
      ExtensionHom (E j)
        ((q2 (q0 E) (q1 I A)).pullback (Limits.Sigma.ι X j))
  | 0, E, j =>
    let base : (E j).obj ⟨0, Nat.zero_lt_succ 0⟩ ⟶
        pullback (q2 (q0 E) (q1 I A)).rightHom
          (Limits.Sigma.ι X j) :=
      pullback.lift
        (q7 E ⟨0, Nat.zero_lt_succ 0⟩ j ≫
          pushout.inr (q1 I A) (q0 E).leftHom)
        (E j).rightHom
        (by
          dsimp only [q2]
          rw [Category.assoc, pushout.inr_desc, s1])
    { hom := fun k => (eqToIso (by congr 1; exact Fin.eq_zero k)).hom ≫ base
      comm_left := by
        dsimp only [Extension.pullback, base]
        rw [eqToIso_refl, Iso.refl_hom, Category.id_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
          dsimp only [q2]
          rw [← Category.assoc, s2, Category.assoc, ← pushout.condition,
            ← Category.assoc]
          dsimp only [q1]
          rw [Limits.Sigma.ι_desc, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd,
            (E j).exact.2.2.choose]
      comm_mid := fun _ hk => absurd hk (Nat.not_lt_zero _)
      comm_right := by
        dsimp only [Extension.pullback, base]
        rw [eqToIso_refl, Iso.refl_hom, Category.id_comp, pullback.lift_snd] }
  | m' + 1, E, j =>
    let homNat : ∀ (k : ℕ) (hk : k < m' + 2),
        (E j).obj ⟨k, hk⟩ ⟶
          ((q2 (q0 E) (q1 I A)).pullback
            (Limits.Sigma.ι X j)).obj ⟨k, hk⟩ := fun k hk =>
      if h0 : k = 0 then
        eqToHom (by subst h0; rfl) ≫
          q7 E ⟨0, Nat.zero_lt_succ _⟩ j ≫
          pushout.inr (q1 I A) (q0 E).leftHom ≫
          (r5 (q0 E) (q1 I A)).hom ≫
          (q8 (q2 (q0 E) (q1 I A))
            (Limits.Sigma.ι X j) 0 (Nat.zero_lt_succ _)).inv ≫
          eqToHom (by subst h0; rfl)
      else if hl : k < m' + 1 then
        q7 E ⟨k, hk⟩ j ≫
          (r0 (q0 E) (q1 I A) k (Nat.pos_of_ne_zero h0) hk).hom ≫
          (q8 (q2 (q0 E) (q1 I A))
            (Limits.Sigma.ι X j) k hl).inv
      else
        eqToHom (by congr 1; ext; dsimp; omega) ≫
          pullback.lift
            (q7 E ⟨m' + 1, Nat.lt_succ_self _⟩ j ≫
              (r0 (q0 E) (q1 I A) (m' + 1)
                (Nat.zero_lt_succ _) (Nat.lt_succ_self _)).hom)
            (E j).rightHom
            (by rw [Category.assoc, t5, s1]) ≫
          (r2 (q2 (q0 E) (q1 I A)) (Limits.Sigma.ι X j)).inv ≫
          eqToHom (by congr 1; ext; dsimp; omega)
    { hom := fun k => homNat k.val k.isLt
      comm_left := by
        dsimp only [homNat]
        rw [dif_pos rfl]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [← cancel_mono (q8 (q2 (q0 E) (q1 I A))
            (Limits.Sigma.ι X j) 0 (Nat.zero_lt_succ m')).hom,
          Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, t3, t6]
        rw [← Category.assoc _ (q7 E ⟨0, Nat.zero_lt_succ _⟩ j), s2,
          Category.assoc (Limits.Sigma.ι _ j),
          ← Category.assoc _ (pushout.inr _ _) (r5 _ _).hom,
          ← pushout.condition, Category.assoc (q1 I A), v9]
      comm_mid := fun k hk => by
        by_cases hk0 : k = 0 <;> by_cases hkm : k = m'
        · rcases hk0 with rfl
          have hm0 : m' = 0 := hkm.symm
          subst hm0
          dsimp only [homNat]
          rw [dif_pos rfl, dif_neg (by omega), dif_neg (by omega)]
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rw [← cancel_mono (r2 (q2 (q0 E) (q1 I A))
              (Limits.Sigma.ι X j)).hom, Category.assoc,
            Category.assoc, Iso.inv_hom_id, Category.comp_id,
            Category.assoc _ _ (r2 _ _).hom, s6]
          conv_rhs =>
            rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst]
            rw [s7 (q0 E) (q1 I A) (Nat.zero_lt_succ 0),
              ← Category.assoc _ (pushout.desc _ _ _),
              pushout.inr_desc, r7]
          · simp only [Category.assoc, pullback.lift_snd, comp_zero,
              (E j).exact.2.2.2.2.choose]
        · rcases hk0 with rfl
          dsimp only [homNat]
          rw [dif_pos rfl, dif_neg (by omega), dif_pos (by omega)]
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rw [← cancel_mono (q8 (q2 (q0 E) (q1 I A))
              (Limits.Sigma.ι X j) 1 (by omega)).hom,
            Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            Category.assoc _ _ (q8 _ _ 1 _).hom,
            s5 (q2 (q0 E) (q1 I A))
              (Limits.Sigma.ι X j) 0 hk hkm,
            Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
            s7 (q0 E) (q1 I A) hk,
            ← Category.assoc _ (pushout.desc _ _ _),
            pushout.inr_desc, r7]
        · subst hkm
          dsimp only [homNat]
          rw [dif_neg hk0, dif_pos hk, dif_neg (by omega), dif_neg (by omega)]
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rw [← cancel_mono (r2 (q2 (q0 E) (q1 I A))
              (Limits.Sigma.ι X j)).hom, Category.assoc,
            Category.assoc, Iso.inv_hom_id, Category.comp_id,
            Category.assoc _ _ (r2 _ _).hom, s6]
          conv_rhs =>
            rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst]
            rw [s8 (q0 E) (q1 I A) k
                (Nat.pos_of_ne_zero hk0) hk,
              r7]
          · simp only [Category.assoc, pullback.lift_snd, comp_zero,
              (E j).exact.2.2.2.2.choose]
        · dsimp only [homNat]
          rw [dif_neg hk0, dif_pos hk, dif_neg (by omega), dif_pos (by omega)]
          rw [← cancel_mono (q8 (q2 (q0 E) (q1 I A))
              (Limits.Sigma.ι X j) (k + 1) (by omega)).hom,
            Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            Category.assoc _ _ (q8 _ _ (k + 1) _).hom,
            s5 (q2 (q0 E) (q1 I A))
              (Limits.Sigma.ι X j) k hk hkm,
            Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
            s8 (q0 E) (q1 I A) k
              (Nat.pos_of_ne_zero hk0) hk,
            r7]
      comm_right := by
        dsimp only [homNat]
        rw [dif_neg (Nat.succ_ne_zero m'), dif_neg (Nat.lt_irrefl _)]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
        rw [t2, Iso.inv_hom_id_assoc, pullback.lift_snd] }

private noncomputable def r3 [HasCoproducts.{v} C] {m' : ℕ} {I : Type v} {X : I → C} {A : C}
    (E : Extension (m' + 1) (∐ X) A) (i : I) (k : ℕ) (hk : k < m' + 2) :
    (E.pullback (Limits.Sigma.ι X i)).obj ⟨k, hk⟩ ⟶ E.obj ⟨k, hk⟩ :=
  if hkl : k < m' + 1 then
    (q8 E (Limits.Sigma.ι X i) k hkl).hom
  else
    eqToHom (congrArg (E.pullback (Limits.Sigma.ι X i)).obj (Fin.ext (by dsimp; omega))) ≫
      (r2 E (Limits.Sigma.ι X i)).hom ≫
      pullback.fst E.rightHom (Limits.Sigma.ι X i) ≫
      eqToHom (congrArg E.obj (Fin.ext (by dsimp; omega)))

private lemma w6 [HasCoproducts.{v} C] {m' : ℕ} {I : Type v} {X : I → C} {A : C}
    (E : Extension (m' + 1) (∐ X) A) (i : I) :
    (E.pullback (Limits.Sigma.ι X i)).leftHom ≫ r3 E i 0 (Nat.zero_lt_succ _) = E.leftHom := by
  dsimp only [r3]
  rw [dif_pos (Nat.zero_lt_succ _), t3]

private lemma v0 [HasCoproducts.{v} C] {m' : ℕ} {I : Type v} {X : I → C} {A : C}
    (E : Extension (m' + 1) (∐ X) A) (i : I) (k : ℕ) (hk : k < m' + 1) :
    (E.pullback (Limits.Sigma.ι X i)).midHom k hk ≫ r3 E i (k + 1) (by omega) =
      r3 E i k (by omega) ≫ E.midHom k hk := by
  dsimp only [r3]
  by_cases hkm : k = m'
  · subst hkm
    rw [dif_neg (Nat.lt_irrefl _), dif_pos (Nat.lt_succ_self _)]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← Category.assoc _ (r2 E (Limits.Sigma.ι X i)).hom _,
      s6, Category.assoc, pullback.lift_fst]
  · rw [dif_pos (by omega), dif_pos hk]
    exact s5 E (Limits.Sigma.ι X i) k hk hkm

private lemma w5 [HasCoproducts.{v} C] {m' : ℕ} {I : Type v} {X : I → C} {A : C}
    (E : Extension (m' + 1) (∐ X) A) (i : I) :
    r3 E i (m' + 1) (Nat.lt_succ_self _) ≫ E.rightHom =
      (E.pullback (Limits.Sigma.ι X i)).rightHom ≫ Limits.Sigma.ι X i := by
  dsimp only [r3]
  rw [dif_neg (Nat.lt_irrefl _)]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
  rw [t2, Category.assoc, pullback.condition]

private noncomputable def w8 [HasCoproducts.{v} C] [AB4 C]
    {I : Type v} {X : I → C} {A : C} :
    ∀ {m : ℕ} (E : Extension m (∐ X) A),
      ExtensionHom
        (q2 (q0 (fun i => E.pullback (Limits.Sigma.ι X i))) (q1 I A)) E
  | 0, E =>
    let q : ∀ i : I,
        (E.pullback (Limits.Sigma.ι X i)).obj ⟨0, Nat.zero_lt_succ 0⟩ ⟶
          E.obj ⟨0, Nat.zero_lt_succ 0⟩ :=
      fun i => pullback.fst E.rightHom (Limits.Sigma.ι X i)
    have hcomm : q1 I A ≫ E.leftHom =
        (q0 (fun i => E.pullback (Limits.Sigma.ι X i))).leftHom ≫
          r6 (fun i => E.pullback (Limits.Sigma.ι X i)) ⟨0, Nat.zero_lt_succ 0⟩ q := by
      apply Limits.Sigma.hom_ext; intro i
      dsimp only [q1]
      rw [Limits.Sigma.ι_desc_assoc, Category.id_comp, ← Category.assoc, ← s2,
        Category.assoc, r8]
      dsimp only [q, Extension.pullback]
      rw [pullback.lift_fst]
    { hom := fun k =>
        (pushout.desc E.leftHom
            (r6 (fun i => E.pullback (Limits.Sigma.ι X i)) ⟨0, Nat.zero_lt_succ 0⟩ q)
            hcomm :
          pushout (q1 I A)
            (q0 (fun i => E.pullback (Limits.Sigma.ι X i))).leftHom ⟶
            E.obj ⟨0, Nat.zero_lt_succ 0⟩) ≫
          (eqToIso (by congr 1; exact (Fin.eq_zero k).symm)).hom
      comm_left := by
        dsimp only [q2]
        rw [eqToIso_refl, Iso.refl_hom, Category.comp_id, pushout.inl_desc]
      comm_mid := fun _ hk => absurd hk (Nat.not_lt_zero _)
      comm_right := by
        dsimp only [q2]
        rw [eqToIso_refl, Iso.refl_hom, Category.comp_id]
        apply pushout.hom_ext
        · rw [pushout.inl_desc_assoc, E.exact.2.2.choose, pushout.inl_desc]
        · rw [pushout.inr_desc_assoc, pushout.inr_desc]
          apply s4; intro i
          rw [s3, s1]
          dsimp only [q, Extension.pullback]
          rw [pullback.condition] }
  | m' + 1, E =>
    have hcomm : q1 I A ≫ E.leftHom =
        (q0 (fun i => E.pullback (Limits.Sigma.ι X i))).leftHom ≫
          r6 (fun i => E.pullback (Limits.Sigma.ι X i)) ⟨0, Nat.zero_lt_succ _⟩
            (fun i => r3 E i 0 (Nat.zero_lt_succ _)) := by
      apply Limits.Sigma.hom_ext; intro i
      dsimp only [q1]
      rw [Limits.Sigma.ι_desc_assoc, Category.id_comp, ← Category.assoc, ← s2,
        Category.assoc, r8, w6]
    let homNat : ∀ (k : ℕ) (hk : k < m' + 2),
        (q2 (q0 (fun i => E.pullback (Limits.Sigma.ι X i)))
          (q1 I A)).obj ⟨k, hk⟩ ⟶ E.obj ⟨k, hk⟩ := fun k hk =>
      if h0 : k = 0 then
        eqToHom (by subst h0; rfl) ≫
          (r5 (q0 (fun i => E.pullback (Limits.Sigma.ι X i)))
            (q1 I A)).inv ≫
          pushout.desc E.leftHom
            (r6 (fun i => E.pullback (Limits.Sigma.ι X i)) ⟨0, Nat.zero_lt_succ _⟩
              (fun i => r3 E i 0 (Nat.zero_lt_succ _))) hcomm ≫
          eqToHom (by subst h0; rfl)
      else
        (r0 (q0 (fun i => E.pullback (Limits.Sigma.ι X i)))
          (q1 I A) k (Nat.pos_of_ne_zero h0) hk).inv ≫
          r6 (fun i => E.pullback (Limits.Sigma.ι X i)) ⟨k, hk⟩ (fun i => r3 E i k hk)
    { hom := fun k => homNat k.val k.isLt
      comm_left := by
        dsimp only [homNat]
        rw [dif_pos rfl]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [t6, Category.assoc, Iso.hom_inv_id_assoc, pushout.inl_desc]
      comm_mid := fun k hk => by
        by_cases hk0 : k = 0
        · rcases hk0 with rfl
          dsimp only [homNat]
          rw [dif_pos rfl, dif_neg (by omega)]
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rw [← cancel_epi (r5 (q0 (fun i => E.pullback (Limits.Sigma.ι X i)))
              (q1 I A)).hom, Category.assoc, Iso.hom_inv_id_assoc,
            ← Category.assoc (r5 (q0 (fun i => E.pullback (Limits.Sigma.ι X i)))
              (q1 I A)).hom,
            s7 (q0 (fun i => E.pullback (Limits.Sigma.ι X i)))
              (q1 I A) hk,
            Category.assoc, Iso.hom_inv_id_assoc]
          apply pushout.hom_ext
          · rw [pushout.inl_desc_assoc, zero_comp, pushout.inl_desc_assoc,
              E.exact.2.2.1.choose]
          · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc]
            apply s4; intro i
            rw [s3, ← r7, r8, v0 E i 0 hk]
        · dsimp only [homNat]
          rw [dif_neg hk0, dif_neg (by omega)]
          rw [← cancel_epi (r0 (q0 (fun i => E.pullback (Limits.Sigma.ι X i)))
              (q1 I A) k (Nat.pos_of_ne_zero hk0) (by omega)).hom,
            Category.assoc, Iso.hom_inv_id_assoc,
            ← Category.assoc (r0 (q0 (fun i => E.pullback (Limits.Sigma.ι X i)))
              (q1 I A) k (Nat.pos_of_ne_zero hk0) (by omega)).hom,
            s8 (q0 (fun i => E.pullback (Limits.Sigma.ι X i)))
              (q1 I A) k (Nat.pos_of_ne_zero hk0) hk,
            Category.assoc, Iso.hom_inv_id_assoc]
          apply s4; intro i
          rw [← r7, r8, s3, v0 E i k hk]
      comm_right := by
        dsimp only [homNat]
        rw [dif_neg (Nat.succ_ne_zero m')]
        rw [← cancel_epi (r0 (q0 (fun i => E.pullback (Limits.Sigma.ι X i)))
            (q1 I A) (m' + 1) (Nat.zero_lt_succ m') (Nat.lt_succ_self _)).hom,
          Category.assoc, Iso.hom_inv_id_assoc, t5]
        apply s4; intro i
        rw [s3, w5 E i, s1] }

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_98793.main := by
  intro C _ _ _ _ n A I X
  cases n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro ξ₁ ξ₂ h
      have h' : ∀ i : I, Limits.Sigma.ι X i ≫ ξ₁.down = Limits.Sigma.ι X i ≫ ξ₂.down :=
        fun i => congrArg ULift.down (congrFun h i)
      cases ξ₁; cases ξ₂
      congr 1
      apply Limits.Sigma.hom_ext
      exact h'
    · intro f
      refine ⟨⟨Limits.Sigma.desc (fun i => (f i).down)⟩, funext fun i => ?_⟩
      dsimp only [pullbackExt]
      congr 1
      exact Limits.Sigma.ι_desc _ _
  | succ m =>
    let Φ : YonedaExt (m + 1) (∐ X) A → ∀ i : I, YonedaExt (m + 1) (X i) A :=
      fun ξ i => pullbackExt (m + 1) (Limits.Sigma.ι X i) ξ
    let Ψ : (∀ i : I, YonedaExt (m + 1) (X i) A) → YonedaExt (m + 1) (∐ X) A :=
      fun f => Quot.mk _ (q2 (q0 (fun i => Quot.out (f i))) (q1 I A))
    refine ⟨?_, ?_⟩
    · intro ξ₁ ξ₂ h
      suffices ∀ ξ : YonedaExt (m + 1) (∐ X) A, Ψ (Φ ξ) = ξ by
        dsimp only at h
        change Φ ξ₁ = Φ ξ₂ at h
        rw [← this ξ₁, ← this ξ₂, h]
      intro ξ
      induction ξ using Quot.ind with
      | _ E =>
        dsimp only [Ψ, Φ, pullbackExt]
        have hspan : ∀ i : I,
            t0 (Quot.out (Quot.mk _ (E.pullback (Limits.Sigma.ι X i))))
              (E.pullback (Limits.Sigma.ι X i)) :=
          fun i =>
            w3 (Quot.out_eq (Quot.mk _ (E.pullback (Limits.Sigma.ι X i))))
        let F : ∀ i : I, Extension m (X i) A := fun i => (hspan i).choose
        let α : ∀ i : I,
            ExtensionHom (F i) (Quot.out (Quot.mk _ (E.pullback (Limits.Sigma.ι X i)))) :=
          fun i => (hspan i).choose_spec.1.some
        let β : ∀ i : I, ExtensionHom (F i) (E.pullback (Limits.Sigma.ι X i)) :=
          fun i => (hspan i).choose_spec.2.some
        have h1 : (Quot.mk _ (q2 (q0 F) (q1 I A)) :
              YonedaExt (m + 1) (∐ X) A) =
            Quot.mk _ (q2 (q0 (fun i =>
              Quot.out (Quot.mk _ (E.pullback (Limits.Sigma.ι X i))))) (q1 I A)) :=
          Quot.sound ⟨t7 (t8 α) (q1 I A)⟩
        have h2 : (Quot.mk _ (q2 (q0 F) (q1 I A)) :
              YonedaExt (m + 1) (∐ X) A) =
            Quot.mk _ (q2 (q0 (fun i =>
              E.pullback (Limits.Sigma.ι X i))) (q1 I A)) :=
          Quot.sound ⟨t7 (t8 β) (q1 I A)⟩
        have h3 : (Quot.mk _ (q2 (q0 (fun i =>
              E.pullback (Limits.Sigma.ι X i))) (q1 I A)) :
              YonedaExt (m + 1) (∐ X) A) = Quot.mk _ E :=
          Quot.sound ⟨w8 E⟩
        exact h1.symm.trans (h2.trans h3)
    · intro f
      refine ⟨Ψ f, funext fun j => ?_⟩
      dsimp only [Φ, Ψ, pullbackExt]
      have h0 : (Quot.mk _ (Quot.out (f j)) : YonedaExt (m + 1) (X j) A) =
          Quot.mk _ ((q2 (q0 (fun i => Quot.out (f i)))
            (q1 I A)).pullback (Limits.Sigma.ι X j)) :=
        Quot.sound ⟨v8 (fun i => Quot.out (f i)) j⟩
      have h1 : (Quot.mk _ (Quot.out (f j)) : YonedaExt (m + 1) (X j) A) = f j :=
        Quot.out_eq (f j)
      exact h0.symm.trans h1
