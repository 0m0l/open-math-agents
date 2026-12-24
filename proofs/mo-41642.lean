import OMAStatements.S_mo_41642

open OMA.S_mo_41642

namespace OMA.P_mo_41642

open CategoryTheory Limits ZeroObject CochainComplex HomComplex HomologicalComplex

variable {C : Type*} [Category C] [Abelian C]

lemma epi_toCycles' (A : CochainComplex C ℤ) (q p : ℤ) (hqp : q + 1 = p) (hA : A.ExactAt p) :
    Epi (A.toCycles q p) := by
  have hi : (ComplexShape.up ℤ).prev p = q := by simp; lia
  have hk : (ComplexShape.up ℤ).next p = p + 1 := by simp
  have h1 := ((A.exactAt_iff' q p (p + 1) hi hk).1 hA).epi_toCycles
  have h2 : Epi (A.toCycles q p ≫ (A.cyclesIsoSc' q p (p + 1) hi hk).hom) := by
    rw [toCycles_cyclesIsoSc'_hom]; exact h1
  have e : A.toCycles q p = (A.toCycles q p ≫ (A.cyclesIsoSc' q p (p + 1) hi hk).hom) ≫
      (A.cyclesIsoSc' q p (p + 1) hi hk).inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

lemma sc_shortExact (A : CochainComplex C ℤ) (q p : ℤ) (hqp : q + 1 = p) (hA : A.ExactAt p) :
    (ShortComplex.mk (A.iCycles q) (A.toCycles q p)
      (by rw [← cancel_mono (A.iCycles p)]; simp)).ShortExact := by
  have := epi_toCycles' A q p hqp hA
  let S' := ShortComplex.mk (A.iCycles q) (A.d q p) (A.iCycles_d q p)
  have hS' : S'.Exact :=
    ShortComplex.exact_of_f_is_kernel S' (A.cyclesIsKernel q p (by simp; lia))
  let φ : ShortComplex.mk (A.iCycles q) (A.toCycles q p)
      (by rw [← cancel_mono (A.iCycles p)]; simp) ⟶ S' :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := A.iCycles p, comm₁₂ := by simp [S'], comm₂₃ := by simp [S'] }
  have : Mono φ.τ₃ := by dsimp [φ]; infer_instance
  have : Epi φ.τ₁ := by dsimp [φ]; infer_instance
  have : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
  exact { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hS' }

lemma contract (A : CochainComplex C ℤ) (hA : A.Acyclic) (hZ : ∀ n, Injective (A.cycles n)) :
    ∃ h : Cochain A A (-1), δ (-1) 0 h = Cochain.ofHom (𝟙 A) := by
  let Sp : ∀ (q p : ℤ) (hqp : q + 1 = p), (ShortComplex.mk (A.iCycles q) (A.toCycles q p)
      (by rw [← cancel_mono (A.iCycles p)]; simp)).Splitting := fun q p hqp => by
    have := hZ q
    exact (sc_shortExact A q p hqp (hA p)).splittingOfInjective
  refine ⟨Cochain.mk (fun p q hpq => (Sp p (p + 1) rfl).r ≫ (Sp q p (by lia)).s), ?_⟩
  ext q
  rw [δ_v (-1) 0 (neg_add_cancel 1) _ q q (add_zero q) (q - 1) (q + 1) (by lia) rfl]
  have e1 := (Sp (q - 1) q (by lia)).s_g
  have e2 := (Sp (q + 1) (q + 1 + 1) rfl).f_r
  have e3 := (Sp q (q + 1) rfl).id
  dsimp at e1 e2 e3
  simp only [Cochain.mk_v, Cochain.ofHom_v, HomologicalComplex.id_f, Int.negOnePow_zero,
    one_smul]
  simp only [← A.toCycles_i (q - 1) q, ← A.toCycles_i q (q + 1), Category.assoc,
    reassoc_of% e1, reassoc_of% e2]
  exact e3

lemma homotopy_of_contr {A L : CochainComplex C ℤ} (h : Cochain A A (-1))
    (hh : δ (-1) 0 h = Cochain.ofHom (𝟙 A)) (f : A ⟶ L) : Nonempty (Homotopy f 0) := by
  have H : Homotopy (𝟙 A) 0 := (Cochain.equivHomotopy _ _).symm ⟨h, by simp [hh]⟩
  exact ⟨(Homotopy.ofEq (by simp)).trans ((H.compRight f).trans (Homotopy.ofEq (by simp)))⟩

lemma acyclic_of_contr (J : CochainComplex C ℤ) (h : Cochain J J (-1))
    (hh : δ (-1) 0 h = Cochain.ofHom (𝟙 J)) : J.Acyclic := fun n => by
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have H : Homotopy (𝟙 J) 0 := (Cochain.equivHomotopy _ _).symm ⟨h, by simp [hh]⟩
  simpa using H.homologyMap_eq n

lemma cycles_injective (J : CochainComplex C ℤ) (h : Cochain J J (-1))
    (hh : δ (-1) 0 h = Cochain.ofHom (𝟙 J)) (n : ℤ) [Injective (J.X n)] :
    Injective (J.cycles n) := by
  have e := Cochain.congr_v hh n n (add_zero n)
  rw [δ_v (-1) 0 (neg_add_cancel 1) _ n n (add_zero n) (n - 1) (n + 1) (by lia) rfl] at e
  simp only [Cochain.ofHom_v, HomologicalComplex.id_f, Int.negOnePow_zero, one_smul] at e
  have e' := congrArg (fun x => J.iCycles n ≫ x) e
  simp only [Preadditive.comp_add, iCycles_d_assoc, zero_comp, add_zero, Category.comp_id] at e'
  exact Retract.injective
    { i := J.iCycles n
      r := J.liftCycles (h.v n (n - 1) (by lia) ≫ J.d (n - 1) n) (n + 1) (by simp) (by simp)
      retract := by rw [← cancel_mono (J.iCycles n)]; simpa using e' }

lemma embed [EnoughInjectives C] (A : CochainComplex C ℤ) :
    ∃ (J : CochainComplex C ℤ) (ι : A ⟶ J), (∀ n, Mono (ι.f n)) ∧ (∀ n, Injective (J.X n)) ∧
      ∃ h : Cochain J J (-1), δ (-1) 0 h = Cochain.ofHom (𝟙 J) := by
  let E : ℤ → C := fun n => Injective.under (A.X n)
  let J : CochainComplex C ℤ := CochainComplex.of (fun n => E n ⊞ E (n + 1))
    (fun n => biprod.snd ≫ biprod.inl) (fun n => by simp)
  let ι : A ⟶ J :=
    { f := fun n => (biprod.lift (Injective.ι (A.X n)) (A.d n (n + 1) ≫ Injective.ι (A.X (n + 1))) :
        A.X n ⟶ E n ⊞ E (n + 1))
      comm' := by
        rintro i j (rfl : i + 1 = j)
        simp only [J, CochainComplex.of_d]
        ext <;> simp [E] }
  refine ⟨J, ι, fun n => ?_, fun n => ?_, ?_⟩
  · have : Mono (ι.f n ≫ (biprod.fst : E n ⊞ E (n + 1) ⟶ E n)) := by
      simp only [ι, biprod.lift_fst]; infer_instance
    exact mono_of_mono _ (biprod.fst : E n ⊞ E (n + 1) ⟶ E n)
  · show Injective (E n ⊞ E (n + 1))
    infer_instance
  · refine ⟨Cochain.mk (fun p q hpq => (biprod.fst ≫ eqToHom (congrArg E (by lia : p = q + 1)) ≫
      biprod.inr : E p ⊞ E (p + 1) ⟶ E q ⊞ E (q + 1))), ?_⟩
    ext1 p
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by lia⟩
    rw [δ_v (-1) 0 (neg_add_cancel 1) _ (m + 1) (m + 1) (add_zero _) m (m + 1 + 1) (by lia) rfl]
    simp only [Cochain.mk_v, J, CochainComplex.of_d, Cochain.ofHom_v, HomologicalComplex.id_f,
      Int.negOnePow_zero, one_smul, eqToHom_refl, Category.id_comp]
    ext <;> simp

lemma cobound {K L : CochainComplex C ℤ}
    (H : ∀ φ : K ⟶ L⟦(1 : ℤ)⟧, Nonempty (Homotopy φ 0)) (z : Cocycle K L 1) :
    ∃ α : Cochain K L 0, δ 0 1 α = z.1 := by
  let w : Cochain K (L⟦(1 : ℤ)⟧) 0 := z.1.rightShift 1 0 (zero_add 1)
  have hw : δ 0 1 w = 0 := by
    rw [Cochain.δ_rightShift _ 1 0 1 (zero_add 1) 2 (by norm_num)]
    simp
  let φ : K ⟶ L⟦(1 : ℤ)⟧ := Cocycle.homOf (Cocycle.mk w 1 (zero_add 1) hw)
  obtain ⟨h⟩ := H φ
  obtain ⟨f, hf⟩ := Cochain.equivHomotopy _ _ h
  have hφ : Cochain.ofHom φ = w := Cocycle.cochain_ofHom_homOf_eq_coe _
  rw [hφ, Cochain.ofHom_zero, add_zero] at hf
  refine ⟨(1 : ℤ).negOnePow • f.rightUnshift 0 (by lia), ?_⟩
  rw [δ_units_smul, Cochain.δ_rightUnshift f 0 (by lia) 1 0 (zero_add 1), ← hf, smul_smul,
    Int.units_mul_self, one_smul]
  exact Cochain.rightUnshift_rightShift _ _ _ _

theorem key [EnoughInjectives C] (k : ℕ) : ∀ (A : CochainComplex C ℤ), A.Acyclic →
    (∀ n, HasInjectiveDimensionLT (A.cycles n) (k + 1)) →
    ∀ (L : CochainComplex C ℤ), (∀ n, Injective (L.X n)) →
      ∀ (f : A ⟶ L), Nonempty (Homotopy f 0) := by
  induction k with
  | zero =>
    intro A hA hZ L hL f
    obtain ⟨h, hh⟩ := contract A hA (fun n => injective_iff_hasInjectiveDimensionLT_one.2 (hZ n))
    exact homotopy_of_contr h hh f
  | succ k ih =>
    intro A hA hZ L hL f
    obtain ⟨J, ι, hι, hJ, h, hh⟩ := embed A
    have : Mono ι := HomologicalComplex.mono_of_mono_f ι hι
    let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ι }
    have hJa : J.Acyclic := acyclic_of_contr J h hh
    have hQa : (cokernel ι).Acyclic := fun i => by
      refine hS.exactAt_X₃ i ?_ ?_
      · exact ((hJa i).isZero_homology).epi _
      · intro j _
        exact ((hA j).isZero_homology).mono _
    have hQZ : ∀ n, HasInjectiveDimensionLT ((cokernel ι).cycles n) (k + 1) := by
      intro n
      have hepi : Epi (cyclesMap (cokernel.π ι) n) := by
        have : Epi ((cokernel.π ι).f (n - 1)) := by
          change Epi ((HomologicalComplex.eval C _ (n - 1)).map (cokernel.π ι)); infer_instance
        have := epi_toCycles' (cokernel ι) (n - 1) n (by lia) (hQa n)
        have fac : J.toCycles (n - 1) n ≫ cyclesMap (cokernel.π ι) n =
            (cokernel.π ι).f (n - 1) ≫ (cokernel ι).toCycles (n - 1) n := by
          rw [← cancel_mono ((cokernel ι).iCycles n)]
          simp
        have : Epi (J.toCycles (n - 1) n ≫ cyclesMap (cokernel.π ι) n) := by
          rw [fac]; infer_instance
        exact epi_of_epi (J.toCycles (n - 1) n) _
      have hT : (ShortComplex.mk (cyclesMap ι n) (cyclesMap (cokernel.π ι) n)
          (by rw [← cyclesMap_comp, cokernel.condition, cyclesMap_zero])).ShortExact :=
        { exact := cycles_left_exact S hS.exact n }
      have : Injective (J.X n) := hJ n
      have hJZ : HasInjectiveDimensionLT (J.cycles n) (k + 1) := by
        have := cycles_injective J h hh n
        exact hasInjectiveDimensionLT_of_ge _ 1 (k + 1) (by lia)
      exact hT.hasInjectiveDimensionLT_X₃ (k + 1) hJZ (hZ n)
    have sq : CommSq f ι (0 : L ⟶ 0) (0 : J ⟶ 0) := ⟨by simp⟩
    have hl' : ∀ n, ∃ l : J.X n ⟶ L.X n, ι.f n ≫ l = f.f n := fun n => by
      have := hL n
      have := hι n
      exact ⟨Injective.factorThru (f.f n) (ι.f n), Injective.comp_factorThru _ _⟩
    let hsq : ∀ n, (sq.map (HomologicalComplex.eval _ _ n)).LiftStruct := fun n =>
      { l := (hl' n).choose
        fac_left := (hl' n).choose_spec
        fac_right := by
          apply IsZero.eq_of_tgt
          exact (HomologicalComplex.eval C _ n).map_isZero (isZero_zero _) }
    let β := Lifting.cocycle₁ sq hsq (cokernelIsCokernel ι)
      (KernelFork.IsLimit.ofId (0 : L ⟶ 0) rfl) (hπ := by simp) (hι := by simp)
    obtain ⟨α, hα⟩ : ∃ α : Cochain (cokernel ι) L 0, δ 0 1 α = β.1 := by
      apply cobound
      intro φ
      refine ih (cokernel ι) hQa hQZ (L⟦(1 : ℤ)⟧) (fun n => ?_) φ
      exact (hL (n + 1) : _)
    have hl := Lifting.hasLift sq hsq _ _ α hα
    have H : Homotopy (𝟙 J) 0 := (Cochain.equivHomotopy _ _).symm ⟨h, by simp [hh]⟩
    exact ⟨(Homotopy.ofEq (by simp [sq.fac_left])).trans
      (((H.compRight sq.lift).compLeft ι).trans (Homotopy.ofEq (by simp)))⟩

end OMA.P_mo_41642

theorem OMA.solution : type_of% @OMA.S_mo_41642.main := by
  intro C _ _ _ ⟨d, hd⟩ I hI
  exact ⟨fun {K} f hK => OMA.P_mo_41642.key d K hK (fun n => hd _) I hI f⟩
