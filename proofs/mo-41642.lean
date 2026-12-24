import OMAStatements.S_mo_41642

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.HomComplex HomologicalComplex

namespace OMA_Helpers

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A I : CochainComplex C ℤ}

noncomputable def seq (A : CochainComplex C ℤ) (i j : ℤ) : ShortComplex C :=
  ShortComplex.mk (A.iCycles i) (A.toCycles i j) (by
    rw [← cancel_mono (A.iCycles j), Category.assoc, toCycles_i, iCycles_d, zero_comp])

lemma ses (ha : A.Acyclic) (i j : ℤ) (h : i + 1 = j) : (seq A i j).ShortExact := by
  have hn : (ComplexShape.up ℤ).next i = j := by simp [h]
  have hp : (ComplexShape.up ℤ).prev j = i := by simp [← h]
  have he := (A.exactAt_iff' i j (j+1) hp (by simp)).mp (ha j)
  have hepi : Epi (A.toCycles i j) := by
    have e := (A.toCycles_cyclesIsoSc'_hom i j (j+1) hp (by simp))
    rw [← epi_comp_iff_of_isIso _ (A.cyclesIsoSc' i j (j+1) hp (by simp)).hom, e]
    exact he.epi_toCycles
  let T := ShortComplex.mk _ _ (A.iCycles_d i j)
  have ht : T.Exact := ShortComplex.exact_of_f_is_kernel T (A.cyclesIsKernel i j hn)
  let f : seq A i j ⟶ T := ShortComplex.homMk (𝟙 _) (𝟙 _) (A.iCycles j)
    (by simp [seq, T]) (by simp [seq, T])
  have : Epi f.τ₁ := inferInstanceAs (Epi (𝟙 (A.cycles i)))
  have : IsIso f.τ₂ := inferInstanceAs (IsIso (𝟙 (A.X i)))
  have : Mono f.τ₃ := inferInstanceAs (Mono (A.iCycles j))
  exact { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mpr ht
          mono_f := inferInstanceAs (Mono (A.iCycles i))
          epi_g := hepi }

lemma injCycles (hd : OMA.S_mo_41642.FiniteHomologicalDimension C)
    (ha : A.Acyclic) (hi : ∀ n, Injective (A.X n)) (i : ℤ) : Injective (A.cycles i) := by
  obtain ⟨d, hd⟩ := hd
  rw [injective_iff_hasInjectiveDimensionLT_one]
  suffices ∀ (k n : ℕ), k + n = d → ∀ j, HasInjectiveDimensionLE (A.cycles j) n from
    this d 0 (by simp) i
  intro k
  induction k with
  | zero =>
    intro n hn j
    rw [Nat.zero_add] at hn
    subst n
    exact hd _
  | succ k ih =>
    intro n hn j
    exact ((ses ha (j-1) j (by omega)).hasInjectiveDimensionLT_X₃_iff n
      (hi _)).mpr (ih (n+1) (by omega) (j-1))

lemma contract (hd : OMA.S_mo_41642.FiniteHomologicalDimension C)
    (ha : A.Acyclic) (hi : ∀ n, Injective (A.X n)) :
    ∃ b : Cochain A A (-1), δ (-1) 0 b = Cochain.ofHom (𝟙 A) := by
  have hinj (i j : ℤ) : Injective (seq A i j).X₁ := injCycles hd ha hi i
  let sp := fun i j h => (ses ha i j h).splittingOfInjective
  let r : ∀ i, A.X i ⟶ A.cycles i := fun i => (sp i (i+1) rfl).r
  let s : ∀ i j, i + 1 = j → (A.cycles j ⟶ A.X i) := fun i j h => (sp i j h).s
  have hr (i) : A.iCycles i ≫ r i = 𝟙 _ := (sp i (i+1) rfl).f_r
  have hs (i j) (h) : s i j h ≫ A.toCycles i j = 𝟙 _ := (sp i j h).s_g
  let b : Cochain A A (-1) := Cochain.mk fun i j h => r i ≫ s j i (by omega)
  refine ⟨b, Cochain.ext _ _ ?_⟩
  intro i j h
  have e : j = i := by omega
  revert h
  rw [e]
  intro h
  rw [δ_v (-1) 0 (neg_add_cancel 1) b i i (add_zero i) (i-1) (i+1) rfl rfl,
    Int.negOnePow_zero, one_smul, Cochain.ofHom_v, HomologicalComplex.id_f]
  change (r i ≫ s (i-1) i (by omega)) ≫ A.d (i-1) i + A.d i (i+1) ≫ r (i+1) ≫ s i (i+1) rfl = _
  rw [← A.toCycles_i (i-1) i, ← A.toCycles_i i (i+1), Category.assoc,
    ← Category.assoc (s (i-1) i (by omega)), hs (i-1) i (by omega), Category.id_comp, Category.assoc,
    ← Category.assoc (A.iCycles _), hr, Category.id_comp]
  exact (sp i (i+1) rfl).id

def Boundaries (A I : CochainComplex C ℤ) : Prop :=
  ∀ (n : ℤ) (z : Cochain A I n), δ n (n+1) z = 0 →
    ∃ b : Cochain A I (n-1), δ (n-1) n b = z

lemma base (hd : OMA.S_mo_41642.FiniteHomologicalDimension C)
    (ha : A.Acyclic) (hi : ∀ n, Injective (A.X n)) : Boundaries A I := by
  obtain ⟨b, hb⟩ := contract hd ha hi
  intro n z hz
  refine ⟨n.negOnePow • b.comp z (by omega), ?_⟩
  rw [δ_units_smul, δ_comp b z _ 0 (n+1) n (by omega) (by omega) rfl, hz, hb,
    Cochain.comp_zero, zero_add, Cochain.id_comp, smul_smul]
  simp [Int.units_mul_self]

lemma step {S : ShortComplex (CochainComplex C ℤ)} (hs : S.ShortExact)
    (hi : ∀ n, Injective (I.X n)) (h₂ : Boundaries S.X₂ I) (h₃ : Boundaries S.X₃ I) :
    Boundaries S.X₁ I := by
  intro n z hz
  have se (p : ℤ) := hs.map_of_exact (HomologicalComplex.eval C (ComplexShape.up ℤ) p)
  have eg' (p : ℤ) := (se p).epi_g
  have mf (p : ℤ) : Mono (S.f.f p) := (se p).mono_f
  have eg (p : ℤ) : Epi (S.g.f p) := (se p).epi_g
  let y : Cochain S.X₂ I n := Cochain.mk fun p q h =>
    Injective.factorThru (z.v p q h) (S.f.f p)
  have hy : (Cochain.ofHom S.f).comp y (zero_add n) = z := by
    refine Cochain.ext _ _ fun p q h => ?_
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
    exact Injective.comp_factorThru _ _
  have hw : (Cochain.ofHom S.f).comp (δ n (n+1) y) (zero_add _) = 0 := by
    rw [← δ_ofHom_comp, hy, hz]
  have hw' (p q : ℤ) (h) : S.f.f p ≫ (δ n (n+1) y).v p q h = 0 := by
    simpa only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.zero_v] using
      Cochain.congr_v hw p q h
  let w : Cochain S.X₃ I (n+1) := Cochain.mk fun p q h =>
    (se p).exact.desc ((δ n (n+1) y).v p q h) (hw' p q h)
  have ew : (Cochain.ofHom S.g).comp w (zero_add _) = δ n (n+1) y := by
    refine Cochain.ext _ _ fun p q h => ?_
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
    exact (se p).exact.g_desc _ (hw' p q h)
  have cw : δ (n+1) (n+1+1) w = 0 := by
    have e := congrArg (δ (n+1) (n+1+1)) ew
    rw [δ_ofHom_comp, δ_δ] at e
    refine Cochain.ext _ _ fun p q h => ?_
    rw [← cancel_epi (S.g.f p)]
    simpa only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.zero_v, comp_zero]
      using Cochain.congr_v e p q h
  have ex := h₃ _ w cw
  rw [add_sub_cancel_right] at ex
  obtain ⟨v, hv⟩ := ex
  obtain ⟨b, hb⟩ := h₂ n (y - (Cochain.ofHom S.g).comp v (zero_add _)) (by
    rw [δ_sub, δ_ofHom_comp, hv, ew, sub_self])
  refine ⟨(Cochain.ofHom S.f).comp b (zero_add _), ?_⟩
  rw [δ_ofHom_comp, hb]
  refine Cochain.ext _ _ fun p q h => ?_
  have e := Cochain.congr_v hy p q h
  simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.sub_v,
    Preadditive.comp_sub, ← Category.assoc] at e ⊢
  have ez : S.f.f p ≫ S.g.f p = 0 := (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) p)).zero
  rw [ez, zero_comp, sub_zero, e]

variable [EnoughInjectives C]

lemma allBoundaries (hd : OMA.S_mo_41642.FiniteHomologicalDimension C)
    (hi : ∀ n, Injective (I.X n)) (d : ℕ) (ha : A.Acyclic)
    (hdim : ∀ n, HasInjectiveDimensionLE (A.X n) d) : Boundaries A I := by
  induction d generalizing A with
  | zero =>
    exact base hd ha (fun i => injective_iff_hasInjectiveDimensionLT_one.mpr (hdim i))
  | succ d ih =>
    let Z : CochainComplex C ℤ := HomologicalComplex.zero
    let D := mappingCone (𝟙 (cm5b.I A))
    let f : A ⟶ D ⊞ Z := cm5b.i (0 : A ⟶ Z)
    have mf : Mono f := by unfold f; infer_instance
    have hz : IsZero Z := HomologicalComplex.isZero_zero
    have hz' : Z.Acyclic := acyclic_of_isZero _ hz
    have ac : (D ⊞ Z).Acyclic := fun i =>
      (quasiIsoAt_iff_exactAt' (cm5b.p A Z) i (hz' i)).mp inferInstance
    have qi : QuasiIso f := ⟨fun i => (quasiIsoAt_iff_exactAt f i (ha i)).mpr (ac i)⟩
    let e : D ≅ D ⊞ Z := ⟨biprod.inl, biprod.fst, by simp, by
      apply biprod.hom_ext
      · simp
      · exact hz.eq_of_tgt _ _⟩
    have inj (n) : Injective ((D ⊞ Z).X n) := by
      have : Injective (D.X n) := by unfold D; infer_instance
      exact Injective.of_iso ((HomologicalComplex.eval C (ComplexShape.up ℤ) n).mapIso e) this
    let S := ShortComplex.mk _ _ (cokernel.condition f)
    have hs : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
      mono_f := mf
      epi_g := inferInstanceAs (Epi (cokernel.π f)) }
    refine step hs hi (base hd ac inj) (ih (hs.acyclic_X₃ qi) ?_)
    intro n
    have hn := hs.map_of_exact (HomologicalComplex.eval C (ComplexShape.up ℤ) n)
    exact (hn.hasInjectiveDimensionLT_X₃_iff d (inj n)).mpr (hdim n)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_41642.main := by
  intro C _ _ _ hd I hi
  constructor
  intro A f ha
  obtain ⟨d, h⟩ := hd
  obtain ⟨b, hb⟩ := OMA_Helpers.allBoundaries ⟨d, h⟩ hi d ha
    (fun n => h (A.X n)) 0 (Cochain.ofHom f) (δ_ofHom f)
  refine ⟨(Cochain.equivHomotopy f 0).symm ⟨b, ?_⟩⟩
  simpa using hb.symm
