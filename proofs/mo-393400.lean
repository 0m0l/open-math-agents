import OMAStatements.S_mo_393400
import Mathlib

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory Pretriangulated

namespace OMA.P_mo_393400

universe w u v

variable {D : Type u} [Category.{v} D] [Abelian D] [HasDerivedCategory.{w} D]

lemma single_homology_isZero (X : D) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((homologyFunctor D i).obj ((singleFunctor D 0).obj X)) := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact isZero_of_isGE _ 0 i h
  · exact isZero_of_isLE _ 0 i h

lemma realize {X C : D}
    (φ : (singleFunctor D 0).obj C ⟶ ((singleFunctor D 0).obj X)⟦(1:ℤ)⟧) :
    ∃ (Z : D) (j : X ⟶ Z) (q : Z ⟶ C) (hjq : j ≫ q = 0)
      (hE : (ShortComplex.mk j q hjq).ShortExact), hE.singleδ = φ := by
  obtain ⟨W, a, b, hT⟩ := distinguished_cocone_triangle₂ φ
  have hW : ∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor D i).obj W) := fun i hi =>
    (HomologySequence.exact₂ _ hT i).isZero_of_both_isZero
      (single_homology_isZero X i hi) (single_homology_isZero C i hi)
  have : W.IsGE 0 := (isGE_iff W 0).2 (fun i hi => hW i (by omega))
  have : W.IsLE 0 := (isLE_iff W 0).2 (fun i hi => hW i (by omega))
  obtain ⟨Z, ⟨eZ⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE W 0
  let j : X ⟶ Z := (singleFunctor D 0).preimage (a ≫ eZ.hom)
  let q : Z ⟶ C := (singleFunctor D 0).preimage (eZ.inv ≫ b)
  have hj : (singleFunctor D 0).map j = a ≫ eZ.hom := Functor.map_preimage _ _
  have hq : (singleFunctor D 0).map q = eZ.inv ≫ b := Functor.map_preimage _ _
  have hT' : Triangle.mk ((singleFunctor D 0).map j) ((singleFunctor D 0).map q) φ ∈
      distTriang _ := by
    refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) eZ.symm (Iso.refl _)
      ?_ ?_ ?_)
    · show (singleFunctor D 0).map j ≫ eZ.inv = 𝟙 _ ≫ a
      rw [hj, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · show (singleFunctor D 0).map q ≫ 𝟙 _ = eZ.inv ≫ b
      rw [hq, Category.comp_id]
    · show φ ≫ (𝟙 ((singleFunctor D 0).obj X))⟦(1:ℤ)⟧' = 𝟙 _ ≫ φ
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  have hjq : j ≫ q = 0 := by
    apply (singleFunctor D 0).map_injective
    rw [Functor.map_comp, Functor.map_zero]
    exact comp_distTriang_mor_zero₁₂ _ hT'
  have hH : ((ShortComplex.mk j q hjq).map (singleFunctor D 0 ⋙ homologyFunctor D 0)).ShortExact := by
    have hex := HomologySequence.exact₂ _ hT' 0
    have hmono : Mono ((homologyFunctor D 0).map ((singleFunctor D 0).map j)) := by
      have h1 := (HomologySequence.mono_homologyMap_mor₁_iff _ hT' (-1) 0).2
        (IsZero.eq_of_src (single_homology_isZero C (-1) (by omega)) _ _)
      exact h1
    have hepi : Epi ((homologyFunctor D 0).map ((singleFunctor D 0).map q)) := by
      have h1 := (HomologySequence.epi_homologyMap_mor₂_iff _ hT' 0 1).2
        (IsZero.eq_of_tgt (single_homology_isZero X 1 (by omega)) _ _)
      exact h1
    exact ShortComplex.ShortExact.mk' hex hmono hepi
  have hE : (ShortComplex.mk j q hjq).ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_ hH
    exact ShortComplex.isoMk ((singleFunctorCompHomologyFunctorIso D 0).app _)
      ((singleFunctorCompHomologyFunctorIso D 0).app _)
      ((singleFunctorCompHomologyFunctorIso D 0).app _)
      ((singleFunctorCompHomologyFunctorIso D 0).hom.naturality j).symm
      ((singleFunctorCompHomologyFunctorIso D 0).hom.naturality q).symm
  refine ⟨Z, j, q, hjq, hE, ?_⟩
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism _ _ hT'
    hE.singleTriangle_distinguished (𝟙 _) (𝟙 _) (by
      show (singleFunctor D 0).map j ≫ 𝟙 _ = 𝟙 _ ≫ (singleFunctor D 0).map j
      rw [Category.comp_id, Category.id_comp])
  change (singleFunctor D 0).obj C ⟶ (singleFunctor D 0).obj C at c
  have hc₁' : (singleFunctor D 0).map q ≫ c = (singleFunctor D 0).map q := by
    have h := hc₁
    change (singleFunctor D 0).map q ≫ c = 𝟙 _ ≫ (singleFunctor D 0).map q at h
    rw [Category.id_comp] at h
    exact h
  have hc₂' : φ = c ≫ hE.singleδ := by
    have h := hc₂
    change φ ≫ (𝟙 ((singleFunctor D 0).obj X))⟦(1:ℤ)⟧' = c ≫ hE.singleδ at h
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  have hc : c = 𝟙 _ := by
    have h0 : hE.singleTriangle.mor₂ ≫ (c - 𝟙 _) = 0 := by
      change (singleFunctor D 0).map q ≫ (c - 𝟙 _) = 0
      rw [Preadditive.comp_sub, hc₁', Category.comp_id, sub_self]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hE.singleTriangle_distinguished _ h0
    have hg0 : g = 0 := by
      have : TStructure.t.IsLE (((singleFunctor D 0).obj X)⟦(1:ℤ)⟧) (-1) :=
        TStructure.t.isLE_shift _ 0 1 (-1)
      exact TStructure.t.zero (X := ((singleFunctor D 0).obj X)⟦(1:ℤ)⟧)
        (Y := (singleFunctor D 0).obj C) g (-1) 0 (by omega)
    have hg' : c - 𝟙 ((singleFunctor D 0).obj C) = 0 := by
      rw [hg0, comp_zero] at hg
      exact hg
    exact sub_eq_zero.mp hg'
  rw [hc₂', hc, Category.id_comp]

omit [HasDerivedCategory.{w} D] in
lemma chase (S : ShortComplex D) (hS : S.ShortExact)
    {X Y Z : D} {j : X ⟶ Z} {q : Z ⟶ S.X₃} {i : Y ⟶ X} {p : X ⟶ S.X₁}
    {hjq : j ≫ q = 0} {hip : i ≫ p = 0}
    (hE : (ShortComplex.mk j q hjq).ShortExact) (hE2 : (ShortComplex.mk i p hip).ShortExact)
    (k : Z ⟶ S.X₂) (hkg : k ≫ S.g = q) (hjk : j ≫ k = p ≫ S.f) :
    ∃ hk : (i ≫ j) ≫ k = 0, (ShortComplex.mk (i ≫ j) k hk).ShortExact ∧
      IsPushout j p k S.f := by
  have hfm : Mono S.f := hS.mono_f
  have hjm : Mono j := hE.mono_f
  have him : Mono i := hE2.mono_f
  have hqe : Epi q := hE.epi_g
  have hpe : Epi p := hE2.epi_g
  have hk : (i ≫ j) ≫ k = 0 := by
    rw [Category.assoc, hjk, ← Category.assoc, hip, zero_comp]
  refine ⟨hk, ?_, ?_⟩
  · refine ShortComplex.ShortExact.mk' ?_ (mono_comp i j) ?_
    · rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro T z hz
      have hz' : z ≫ k = 0 := hz
      have hzq : z ≫ q = 0 := by rw [← hkg, ← Category.assoc, hz', zero_comp]
      obtain ⟨T1, π1, hπ1, x, hx⟩ := hE.exact.exact_up_to_refinements z hzq
      have hx' : π1 ≫ z = x ≫ j := hx
      have hxp : x ≫ p = 0 := by
        rw [← cancel_mono S.f, zero_comp, Category.assoc, ← hjk, ← Category.assoc, ← hx',
          Category.assoc, hz', comp_zero]
      obtain ⟨T2, π2, hπ2, y, hy⟩ := hE2.exact.exact_up_to_refinements x hxp
      have hy' : π2 ≫ x = y ≫ i := hy
      refine ⟨T2, π2 ≫ π1, epi_comp _ _, y, ?_⟩
      show (π2 ≫ π1) ≫ z = y ≫ i ≫ j
      rw [Category.assoc, hx', ← Category.assoc, hy', Category.assoc]
    · show Epi k
      rw [epi_iff_surjective_up_to_refinements]
      intro T b
      obtain ⟨T1, π1, hπ1, z, hz⟩ := surjective_up_to_refinements_of_epi q (b ≫ S.g)
      have hb : (π1 ≫ b - z ≫ k) ≫ S.g = 0 := by
        rw [Preadditive.sub_comp, Category.assoc, hz, Category.assoc, hkg, sub_self]
      have ha' : hS.exact.lift _ hb ≫ S.f = π1 ≫ b - z ≫ k := hS.exact.lift_f _ _
      obtain ⟨T2, π2, hπ2, x, hx⟩ := surjective_up_to_refinements_of_epi p (hS.exact.lift _ hb)
      refine ⟨T2, π2 ≫ π1, epi_comp _ _, π2 ≫ z + x ≫ j, ?_⟩
      have e1 : x ≫ j ≫ k = π2 ≫ (π1 ≫ b - z ≫ k) := by
        rw [hjk, ← Category.assoc, ← hx, Category.assoc, ha']
      simp only [Category.assoc, Preadditive.add_comp, Preadditive.comp_sub, e1]
      abel
  · have sq : CommSq j p k S.f := ⟨hjk⟩
    refine ⟨sq, ⟨sq.isColimitEquivIsColimitCokernelCofork.symm ?_⟩⟩
    have hex : sq.shortComplex.Exact := by
      rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro T (x : T ⟶ Z ⊞ S.X₁) hx
      have hx' : x ≫ biprod.desc k S.f = 0 := hx
      have h1 : (x ≫ biprod.fst) ≫ k + (x ≫ biprod.snd) ≫ S.f = 0 := by
        rw [← hx', biprod.desc_eq, Preadditive.comp_add]
        simp only [Category.assoc]
      have hq1 : (x ≫ biprod.fst) ≫ q = 0 := by
        rw [← hkg, ← Category.assoc, eq_neg_of_add_eq_zero_left h1, Preadditive.neg_comp,
          Category.assoc, S.zero, comp_zero, neg_zero]
      obtain ⟨T1, π1, hπ1, y, hy⟩ := hE.exact.exact_up_to_refinements _ hq1
      have hy' : π1 ≫ x ≫ biprod.fst = y ≫ j := hy
      refine ⟨T1, π1, hπ1, y, ?_⟩
      show π1 ≫ x = y ≫ biprod.lift j (-p)
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst]
        exact hy'
      · rw [Category.assoc, Category.assoc, biprod.lift_snd, ← cancel_mono S.f]
        have e2 : (x ≫ biprod.snd) ≫ S.f = -((x ≫ biprod.fst) ≫ k) :=
          eq_neg_of_add_eq_zero_right h1
        calc (π1 ≫ x ≫ biprod.snd) ≫ S.f = π1 ≫ ((x ≫ biprod.snd) ≫ S.f) := by
              simp only [Category.assoc]
          _ = -((π1 ≫ x ≫ biprod.fst) ≫ k) := by
              rw [e2, Preadditive.comp_neg]; simp only [Category.assoc]
          _ = -(y ≫ j ≫ k) := by rw [hy']; simp only [Category.assoc]
          _ = (y ≫ (-p)) ≫ S.f := by
              rw [hjk, Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc]
    have hepi : Epi sq.shortComplex.g := by
      show Epi (biprod.desc k S.f)
      rw [epi_iff_surjective_up_to_refinements]
      intro T b
      obtain ⟨T1, π1, hπ1, z, hz⟩ := surjective_up_to_refinements_of_epi q (b ≫ S.g)
      have hb : (π1 ≫ b - z ≫ k) ≫ S.g = 0 := by
        rw [Preadditive.sub_comp, Category.assoc, hz, Category.assoc, hkg, sub_self]
      have ha' : hS.exact.lift _ hb ≫ S.f = π1 ≫ b - z ≫ k := hS.exact.lift_f _ _
      refine ⟨T1, π1, hπ1, biprod.lift z (hS.exact.lift _ hb), ?_⟩
      rw [biprod.lift_desc, ha']
      abel
    exact hex.gIsCokernel

theorem main_thm : ∀ {D : Type u} [Category.{v} D] [Abelian D]
      (S : ShortComplex D) (hS : S.ShortExact)
      {Y X : D} (i : Y ⟶ X) (p : X ⟶ S.X₁) (hi : i ≫ p = 0),
      (ShortComplex.mk i p hi).ShortExact →
        letI : HasExt.{max u v} D := HasExt.standard D
        Function.Bijective (fun e : Ext S.X₃ X 1 => e.comp (Ext.mk₀ p) (add_zero 1)) →
        ∃ (Z : D) (j : X ⟶ Z) (q : Z ⟶ S.X₃) (k : Z ⟶ S.X₂)
          (hj : j ≫ q = 0) (hk : (i ≫ j) ≫ k = 0),
          (ShortComplex.mk j q hj).ShortExact ∧
          (ShortComplex.mk (i ≫ j) k hk).ShortExact ∧
          k ≫ S.g = q ∧ IsPushout j p k S.f := by
  intro D _ _ S hS Y X i p hi hE2 hbij
  have : HasExt.{max u v} D := HasExt.standard D
  let := HasDerivedCategory.standard D
  have hfm : Mono S.f := hS.mono_f
  obtain ⟨e, he⟩ := hbij.2 hS.extClass
  have he' : e.comp (Ext.mk₀ p) (add_zero 1) = hS.extClass := he
  obtain ⟨Z, j, q, hjq, hE, hδ⟩ := realize e.hom
  have hcls : hE.extClass = e := Ext.ext (by rw [hE.extClass_hom]; exact hδ)
  have h1 : (Ext.mk₀ q).comp hS.extClass (zero_add 1) = 0 := by
    rw [← he', ← hcls]
    exact hE.comp_extClass_assoc (Ext.mk₀ p) (h := add_zero 1)
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ Z hS (Ext.mk₀ q) (zero_add 1) h1
  obtain ⟨k₀, rfl⟩ := (Ext.mk₀_bijective Z S.X₂).2 x₂
  rw [Ext.mk₀_comp_mk₀] at hx₂
  have hk₀ : k₀ ≫ S.g = q := (Ext.mk₀_bijective Z S.X₃).1 hx₂
  have hjk₀ : (j ≫ k₀) ≫ S.g = 0 := by rw [Category.assoc, hk₀, hjq]
  have hα : hS.exact.lift (j ≫ k₀) hjk₀ ≫ S.f = j ≫ k₀ := hS.exact.lift_f _ _
  let φ : ShortComplex.mk j q hjq ⟶ S :=
    { τ₁ := hS.exact.lift (j ≫ k₀) hjk₀
      τ₂ := k₀
      τ₃ := 𝟙 _
      comm₁₂ := hα
      comm₂₃ := by
        show k₀ ≫ S.g = q ≫ 𝟙 _
        rw [hk₀, Category.comp_id] }
  have hnat : hE.extClass.comp (Ext.mk₀ (hS.exact.lift (j ≫ k₀) hjk₀)) (add_zero 1) =
      (Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality hE hS φ
  rw [Ext.mk₀_id_comp, hcls] at hnat
  have h2 : hE.extClass.comp (Ext.mk₀ (p - hS.exact.lift (j ≫ k₀) hjk₀)) (add_zero 1) = 0 := by
    rw [hcls, sub_eq_add_neg, Ext.mk₀_add, Ext.comp_add, Ext.mk₀_neg, Ext.comp_neg, he', hnat,
      add_neg_cancel]
  obtain ⟨x₃, hx₃⟩ := Ext.contravariant_sequence_exact₁ hE S.X₁ _ (add_zero 1) h2
  obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective Z S.X₁).2 x₃
  rw [Ext.mk₀_comp_mk₀] at hx₃
  have hjh : j ≫ h = p - hS.exact.lift (j ≫ k₀) hjk₀ := (Ext.mk₀_bijective X S.X₁).1 hx₃
  have hkg : (k₀ + h ≫ S.f) ≫ S.g = q := by
    rw [Preadditive.add_comp, Category.assoc, S.zero, comp_zero, add_zero, hk₀]
  have hjk : j ≫ (k₀ + h ≫ S.f) = p ≫ S.f := by
    rw [Preadditive.comp_add, ← Category.assoc j h, hjh, Preadditive.sub_comp, hα]
    abel
  obtain ⟨hk, hSES, hPO⟩ := chase S hS hE hE2 _ hkg hjk
  exact ⟨Z, j, q, _, hjq, hk, hE, hSES, hkg, hPO⟩

end OMA.P_mo_393400

theorem OMA.solution : type_of% @OMA.S_mo_393400.main := by
  exact OMA.P_mo_393400.main_thm
