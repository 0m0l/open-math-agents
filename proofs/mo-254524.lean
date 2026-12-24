import OMAStatements.S_mo_254524

/-!
# Common refinements of factorizations in positive Ext degree
Source: https://mathoverflow.net/questions/254524
Credit: @asieke
-/

namespace ExtCowedges
open OMA.S_mo_254524
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open HomologicalComplex CategoryTheory.Category DerivedCategory
universe w v u t
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X A B Y : C} {p q : ℕ}

noncomputable section

omit [HasExt C] in
theorem killRoof [HasDerivedCategory.{t} C]
    {L : CochainComplex C ℤ} {n : ℤ} [L.IsStrictlyLE n] (hn : n < 0)
    (φ : Q.obj ((single C (ComplexShape.up ℤ) 0).obj X) ⟶ Q.obj L) :
    ∃ (P : C) (π : P ⟶ X), Epi π ∧
      Q.map ((single C (ComplexShape.up ℤ) 0).map π) ≫ φ = 0 := by
  obtain ⟨K, s, hs, g, rfl⟩ := right_fac φ
  have hq : QuasiIso s := by rw [← isIso_Q_map_iff_quasiIso]; exact hs
  let π := K.homologyπ 0 ≫ homologyMap s 0 ≫
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X).hom
  refine ⟨K.cycles 0, π, by dsimp [π]; infer_instance, ?_⟩
  let i := mkHomFromSingle (K.iCycles 0) (by intro k _; simp)
  have h : (single C (ComplexShape.up ℤ) 0).map π = i ≫ s := by
    apply HomologicalComplex.from_single_hom_ext
    dsimp only [i, π]
    rw [single_map_f_self, comp_f, mkHomFromSingle_f, assoc, assoc, assoc,
      homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom_assoc,
      ← singleObjCyclesSelfIso_inv_iCycles, Iso.hom_inv_id_assoc, cyclesMap_i]
  have hz : i ≫ g = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    exact (L.isZero_of_isStrictlyLE n 0 hn).eq_of_tgt _ _
  erw [h, Q.map_comp, assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, hz, Q.map_zero]

theorem kill (e : Ext X Y (p + 1)) :
    ∃ (P : C) (π : P ⟶ X), Epi π ∧ (Ext.mk₀ π).comp e (zero_add _) = 0 := by
  let := HasDerivedCategory.standard C
  let s := ((DerivedCategory.singleFunctors C).shiftIso (p + 1) (-(p + 1)) 0
    (by lia)).hom.app Y
  obtain ⟨P, π, hπ, h⟩ := killRoof (X := X)
    (L := (CochainComplex.singleFunctor C (-(p + 1))).obj Y) (n := -(p + 1))
    (by lia) (e.hom ≫ s)
  refine ⟨P, π, hπ, ?_⟩
  apply Ext.ext
  rw [← cancel_mono s, Ext.zero_hom, zero_comp, ← Ext.singleFunctor_map_comp_hom, assoc]
  exact h

omit [HasExt C] in
theorem seq {P : C} (π : P ⟶ X) [Epi π] : (ShortComplex.kernelSequence π).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel π) (by infer_instance) (by change Epi π; infer_instance)

def boundary {P : C} (π : P ⟶ X) [Epi π] : Ext X (kernel π) 1 :=
  (seq π).extClass

theorem liftExt {P : C} (π : P ⟶ X) [Epi π] (e : Ext X A (p+1))
    (he : (Ext.mk₀ π).comp e (zero_add _) = 0) :
    ∃ a : Ext (kernel π) A p, (boundary π).comp a (Nat.add_comm 1 p) = e :=
  Ext.contravariant_sequence_exact₃ (seq π) _ e he (Nat.add_comm 1 p)

theorem refineBoundary {P P' : C} (π : P ⟶ X) (r : P' ⟶ P) [Epi π] [Epi r] :
    (boundary (r ≫ π)).comp
      (Ext.mk₀ (kernel.map (r ≫ π) π r (𝟙 X) (comp_id _))) (add_zero _) = boundary π := by
  let f : ShortComplex.kernelSequence (r ≫ π) ⟶ ShortComplex.kernelSequence π :=
    ShortComplex.Hom.mk (kernel.map (r ≫ π) π r (𝟙 X) (comp_id _)) r (𝟙 X)
      (kernel.lift_ι _ _ _) (comp_id _).symm
  have h := (seq (r ≫ π)).extClass_naturality (seq π) f
  exact h.trans (Ext.mk₀_id_comp (boundary π))

/-- If two connecting images agree, an epimorphic refinement
makes the original positive-degree classes agree. -/
theorem equalize {P : C} (π : P ⟶ X) [Epi π]
    (a b : Ext (kernel π) Y (p+1))
    (hab : (boundary π).comp a (Nat.add_comm 1 _) =
      (boundary π).comp b (Nat.add_comm 1 _)) :
    ∃ (P' : C) (r : P' ⟶ P) (_ : Epi r) (k : kernel (r ≫ π) ⟶ kernel π),
      (boundary (r ≫ π)).comp (Ext.mk₀ k) (add_zero _) = boundary π ∧
      (Ext.mk₀ k).comp a (zero_add _) = (Ext.mk₀ k).comp b (zero_add _) := by
  have hd : (boundary π).comp (a - b) (Nat.add_comm 1 _) = 0 := by
    rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, hab, add_neg_cancel]
  obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₁ (seq π) Y (a - b)
    (Nat.add_comm 1 _) hd
  change Ext P Y (p+1) at u
  change (Ext.mk₀ (kernel.ι π)).comp u (zero_add _) = a - b at hu
  obtain ⟨P', r, hr, hr'⟩ := kill u
  let k := kernel.map (r ≫ π) π r (𝟙 X) (comp_id _)
  refine ⟨P', r, hr, k, refineBoundary π r, ?_⟩
  have hk : k ≫ kernel.ι π = kernel.ι (r ≫ π) ≫ r := kernel.lift_ι _ _ _
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg, ← Ext.comp_neg, ← Ext.comp_add, ← sub_eq_add_neg, ← hu,
    Ext.mk₀_comp_mk₀_assoc, hk, ← Ext.mk₀_comp_mk₀_assoc, hr', Ext.comp_zero]

theorem killBoth (a : Ext X A (p+1)) (c : Ext X B (p+1)) :
    ∃ (P : C) (π : P ⟶ X) (_ : Epi π),
      (Ext.mk₀ π).comp a (zero_add _) = 0 ∧ (Ext.mk₀ π).comp c (zero_add _) = 0 := by
  obtain ⟨P₁, π₁, h₁, h₁'⟩ := kill a
  obtain ⟨P, r, hr, hr'⟩ := kill ((Ext.mk₀ π₁).comp c (zero_add _))
  refine ⟨P, r ≫ π₁, by infer_instance, ?_, ?_⟩
  · rw [← Ext.mk₀_comp_mk₀_assoc, h₁', Ext.comp_zero]
  · rw [Ext.mk₀_comp_mk₀_assoc] at hr'
    exact hr'

theorem factor (p q : ℕ) {n : ℕ} (hn : p + q = n) (e : Ext X Y n) :
    ∃ (A : C) (a : Ext X A p) (b : Ext A Y q), a.comp b hn = e := by
  induction p generalizing X n with
  | zero =>
    have h : n = q := by omega
    subst h
    exact ⟨X, Ext.mk₀ (𝟙 X), e, Ext.mk₀_id_comp _⟩
  | succ p ih =>
    have h : n = p + q + 1 := by omega
    subst h
    obtain ⟨P, π, hπ, he⟩ := kill e
    obtain ⟨a, ha⟩ := liftExt π e he
    obtain ⟨A, b, c, hbc⟩ := ih rfl a
    refine ⟨A, (boundary π).comp b (Nat.add_comm 1 _), c, ?_⟩
    rw [Ext.comp_assoc _ _ _ (Nat.add_comm 1 p) (show p + q = p + q from rfl)
      (show 1 + p + q = p + q + 1 by omega), hbc]
    exact ha

theorem appBoundary {P : C} (π : P ⟶ X) [Epi π]
    (a : Ext (kernel π) A p) (b : Ext A Y q) :
    ((boundary π).comp a (Nat.add_comm 1 p)).comp b (show p+1+q = p+q+1 by omega) =
    (boundary π).comp (a.comp b rfl) (Nat.add_comm 1 _) :=
  Ext.comp_assoc _ _ _ _ rfl (by omega)

theorem common (a : Ext X A p) (b : Ext A Y (q+1))
    (c : Ext X B p) (d : Ext B Y (q+1))
    (eq : a.comp b rfl = c.comp d rfl) :
    ∃ (D : C) (z : Ext X D p) (f : D ⟶ A) (g : D ⟶ B),
      z.comp (Ext.mk₀ f) (add_zero _) = a ∧
      z.comp (Ext.mk₀ g) (add_zero _) = c ∧
      (Ext.mk₀ f).comp b (zero_add _) = (Ext.mk₀ g).comp d (zero_add _) := by
  induction p generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 a
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 c
    refine ⟨X, Ext.mk₀ (𝟙 X), f, g, Ext.mk₀_id_comp _, Ext.mk₀_id_comp _, ?_⟩
    have eq' : ∀ (n : ℕ) (h : 0 + (q+1) = n),
        (Ext.mk₀ f).comp b h = (Ext.mk₀ g).comp d h := by
      intro n h
      subst h
      exact eq
    exact eq' _ (zero_add _)
  | succ p ih =>
    obtain ⟨P, π, hπ, ha, hc⟩ := killBoth a c
    obtain ⟨a', rfl⟩ := liftExt π a ha
    obtain ⟨c', rfl⟩ := liftExt π c hc
    have eq' : ∀ (n : ℕ) (h : p+1+(q+1) = n),
        ((boundary π).comp a' (Nat.add_comm _ _)).comp b h =
        ((boundary π).comp c' (Nat.add_comm _ _)).comp d h := by
      intro n h
      subst h
      exact eq
    have eq₁ := eq' (p+(q+1)+1) (by omega)
    rw [appBoundary, appBoundary] at eq₁
    obtain ⟨P', r, hr, k, hk, he⟩ := equalize π _ _ eq₁
    have eq₂ : ((Ext.mk₀ k).comp a' (zero_add _)).comp b rfl =
        ((Ext.mk₀ k).comp c' (zero_add _)).comp d rfl := by
      rw [Ext.comp_assoc (Ext.mk₀ k) a' b (zero_add _) rfl (show 0 + p + (q+1) = p + (q+1) by omega),
          Ext.comp_assoc (Ext.mk₀ k) c' d (zero_add _) rfl (show 0 + p + (q+1) = p + (q+1) by omega)]
      exact he
    obtain ⟨D, z, f, g, hf, hg, hfg⟩ := ih _ _ eq₂
    refine ⟨D, (boundary (r ≫ π)).comp z (Nat.add_comm 1 p), f, g, ?_, ?_, hfg⟩
    · rw [Ext.comp_assoc_of_third_deg_zero, hf, ← Ext.comp_assoc_of_second_deg_zero, hk]
    · rw [Ext.comp_assoc_of_third_deg_zero, hg, ← Ext.comp_assoc_of_second_deg_zero, hk]

theorem constOnFiber {Z : Type t} (F : ∀ A : C, Ext X A p → Ext A Y q → Z)
    (h : ∀ (A B : C) (f : A ⟶ B) (a : Ext X A p) (b : Ext B Y q),
      F B (a.comp (Ext.mk₀ f) (add_zero _)) b = F A a ((Ext.mk₀ f).comp b (zero_add _)))
    (a : Ext X A p) (b : Ext A Y q) (c : Ext X B p) (d : Ext B Y q)
    (eq : a.comp b rfl = c.comp d rfl) : F A a b = F B c d := by
  cases q with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 d
    have h₁ := h _ _ f a (Ext.mk₀ (𝟙 Y))
    have h₂ := h _ _ g c (Ext.mk₀ (𝟙 Y))
    rw [Ext.comp_mk₀_id] at h₁ h₂
    exact h₁.symm.trans ((congrArg (fun x => F Y x (Ext.mk₀ (𝟙 Y))) eq).trans h₂)
  | succ q =>
    obtain ⟨D, z, f, g, hf, hg, he⟩ := common a b c d eq
    rw [← hf, ← hg, h, h, he]

theorem universal (X Y : C) (p q : ℕ) : ProductCoend.{w,v,u,t} X Y p q := by
  refine ⟨fun A B f a b => Ext.comp_assoc_of_second_deg_zero _ _ _ _, ?_⟩
  intro Z F h
  choose S a b he using fun e : Ext X Y (p+q) => factor p q rfl e
  refine ⟨fun e => F (S e) (a e) (b e), ?_, ?_⟩
  · exact fun A x y => constOnFiber F h _ _ _ _ (he (x.comp y rfl))
  · intro g hg
    funext e
    exact (congrArg g (he e)).symm.trans (hg _ _ _)

theorem finiteRefinement (X Y : C) (p q : ℕ) : Refinement X Y p (q+1) := by
  intro s e
  induction s with
  | zero =>
    intro A a b _
    obtain ⟨D, z, w, hw⟩ := factor p (q+1) rfl e
    exact ⟨D, z, w, hw, fun i => Fin.elim0 i⟩
  | succ s ih =>
    intro A a b h
    obtain ⟨D, z, w, hw, hd⟩ := ih (fun i => A i.succ) (fun i => a i.succ)
      (fun i => b i.succ) (fun i => h i.succ)
    obtain ⟨E, z', f, g, hf, hg, he⟩ := common z w (a 0) (b 0) (hw.trans (h 0).symm)
    refine ⟨E, z', (Ext.mk₀ f).comp w (zero_add _), ?_, ?_⟩
    · rw [← Ext.comp_assoc_of_second_deg_zero, hf, hw]
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨g, hg, he.symm⟩
      | succ i =>
        obtain ⟨k, hk, hk'⟩ := hd i
        refine ⟨f ≫ k, ?_, ?_⟩
        · rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hf, hk]
        · rw [← Ext.mk₀_comp_mk₀_assoc, hk']

open CategoryTheory.MonoidalCategory Opposite

omit [HasExt C] in
theorem chain [MonoidalCategory C] [MonoidalPreadditive C]
    (X : C) (P : ProjectiveResolution Y) : ChainCoend X P := by
  unfold ChainCoend
  intro T Z F
  refine ⟨?_, ?_⟩
  case refine_2 =>
    rintro ⟨e, he, _⟩
    constructor
    · intro i A B g f
      erw [← he, ← he, T.map_comp, assoc]
    · intro i j A f
      rw [← he, ← he, T.map_comp]
      erw [assoc, e.comm, assoc]
      rfl
  rintro ⟨h, hd⟩
  let e : (T.mapHomologicalComplex _).obj P.complex ⟶ Z :=
    { f := fun i => F i _ (𝟙 _)
      comm' := by
        intro i j _
        change F i _ (𝟙 _) ≫ Z.d i j = T.map (P.complex.d i j) ≫ F j _ (𝟙 _)
        rw [hd, h, id_comp, comp_id] }
  refine ⟨e, ?_, ?_⟩
  · intro i A f
    change T.map f ≫ F i _ (𝟙 _) = F i A f
    rw [h, comp_id]
  · intro e' he'
    apply HomologicalComplex.hom_ext
    intro i
    have hi := he' i _ (𝟙 _)
    erw [T.map_id, id_comp] at hi
    exact hi

omit [HasExt C] in
theorem cochain (R : Type t) [Ring R] [Linear R C]
    (P : ProjectiveResolution X) (Y : C) : CochainCoend R P Y := by
  unfold CochainCoend
  intro H Z F
  refine ⟨?_, ?_⟩
  case refine_2 =>
    rintro ⟨e, he, _⟩
    constructor
    · intro i A B f g
      erw [← he, ← he, op_comp, H.map_comp, assoc]
    · intro i j A f
      rw [← he, ← he, op_comp, H.map_comp]
      erw [assoc, e.comm, assoc]
      rfl
  rintro ⟨h, hd⟩
  let e : P.complex.linearYonedaObj R Y ⟶ Z :=
    { f := fun i => F i _ (𝟙 _)
      comm' := by
        intro i j _
        change F i _ (𝟙 _) ≫ Z.d i j = H.map (P.complex.d j i).op ≫ F j _ (𝟙 _)
        rw [hd, h, id_comp, comp_id] }
  refine ⟨e, ?_, ?_⟩
  · intro i A f
    change H.map f.op ≫ F i _ (𝟙 _) = F i A f
    rw [h, id_comp]
  · intro e' he'
    apply HomologicalComplex.hom_ext
    intro i
    have hi := he' i _ (𝟙 _)
    erw [op_id, H.map_id, id_comp] at hi
    exact hi

end
end ExtCowedges

open CategoryTheory CategoryTheory.MonoidalCategory ExtCowedges

theorem OMA.solution : type_of% @OMA.S_mo_254524.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _ _ X Y p q
    exact ⟨universal X Y p q, finiteRefinement X Y p q⟩
  · intro C _ _ _ R _ _ X Y P
    exact ⟨cochain R P Y, fun n => ⟨P.isoExt n Y⟩⟩
  · intro C _ _ _ _ _ X Y P
    exact ⟨chain X P, fun n => ⟨P.isoLeftDerivedObj ((tensoringLeft C).obj X) n⟩⟩
