import OMAStatements.S_mo_303854
import Mathlib

/-!
Disproof of mo-303854.

Model category used: `M` = bounded below cochain complexes of rational vector spaces with Quillen's
structure of Mathlib (cofibrations = monomorphisms, weak equivalences = quasi-isomorphisms).
`F` is the zero simplicial object, `G n` is the exact complex `ℚ → V n → V n / ℚ` in degrees 0, 1, 2,
where `V n` is the space of rational functions on the `n + 1` vertices of the `n`-simplex and `ℚ` is
embedded as the constant functions. Every `0 → G n` is a monomorphism and a quasi-isomorphism, the
colimit of `G` over the simplex category is `ℚ` in degree 0, and `0 → ℚ` is not a quasi-isomorphism.
-/

namespace OMA.P303854

open CategoryTheory Limits HomotopicalAlgebra
open CochainComplex.Plus.modelCategoryQuillen ZeroObject

/-- Simplicial rational vector spaces. -/
abbrev A : Type 1 := SimplexCategoryᵒᵖ ⥤ ModuleCat.{0} ℚ

/-- The simplicial vector space of rational functions on the vertices. -/
noncomputable def V : A where
  obj n := ModuleCat.of ℚ (Fin (n.unop.len + 1) → ℚ)
  map f := ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ f.unop.toOrderHom)
  map_id n := by ext; rfl
  map_comp f g := by ext; rfl

/-- The constant simplicial vector space. -/
noncomputable def U : A := (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- The inclusion of the constant functions. -/
noncomputable def c : U ⟶ V where
  app n := ModuleCat.ofHom (LinearMap.pi (fun _ => LinearMap.id))
  naturality n m f := by ext; rfl

lemma V_map_apply {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x : Fin (n.unop.len + 1) → ℚ)
    (i : Fin (m.unop.len + 1)) :
    (V.map f).hom x i = x (f.unop.toOrderHom i) := rfl

/-- Every cocone on `V` is zero. -/
lemma cocone_V_zero (s : Cocone V) (n : SimplexCategoryᵒᵖ) : s.ι.app n = 0 := by
  have h0 : s.ι.app (Opposite.op (SimplexCategory.mk 0)) = 0 := by
    have e0 := s.ι.naturality (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 0).op
    have e1 := s.ι.naturality (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 1).op
    refine ModuleCat.hom_ext (LinearMap.ext fun (y : Fin 1 → ℚ) => ?_)
    obtain ⟨q, rfl⟩ : ∃ q : ℚ, y = fun _ => q :=
      ⟨y 0, funext fun i => congrArg y (Subsingleton.elim i 0)⟩
    have hy : (fun _ : Fin 1 => q) = (V.map (SimplexCategory.const (SimplexCategory.mk 0)
        (SimplexCategory.mk 1) 0).op).hom (fun j : Fin 2 => if j = 0 then q else 0) := by
      funext i
      rw [V_map_apply]
      simp
    have hz : (0 : Fin 1 → ℚ) = (V.map (SimplexCategory.const (SimplexCategory.mk 0)
        (SimplexCategory.mk 1) 1).op).hom (fun j : Fin 2 => if j = 0 then q else 0) := by
      funext i
      rw [V_map_apply]
      simp
    have a0 := congrArg (fun g => g.hom (fun j : Fin 2 => if j = 0 then q else 0)) e0
    have a1 := congrArg (fun g => g.hom (fun j : Fin 2 => if j = 0 then q else 0)) e1
    simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.comp_id] at a0 a1
    have a0' : (s.ι.app (Opposite.op (SimplexCategory.mk 0))).hom
        ((V.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 0).op).hom
          (fun j : Fin 2 => if j = 0 then q else 0)) = _ := a0
    have a1' : (s.ι.app (Opposite.op (SimplexCategory.mk 0))).hom
        ((V.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 1).op).hom
          (fun j : Fin 2 => if j = 0 then q else 0)) = _ := a1
    change (s.ι.app (Opposite.op (SimplexCategory.mk 0))).hom (fun _ : Fin 1 => q) = 0
    rw [hy, a0', ← a1', ← hz]
    exact map_zero _
  have e := s.ι.naturality (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op
  simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.comp_id] at e
  rw [← e, h0, comp_zero]


/-- The terms of the complex `U → V → W` in degrees 0, 1, 2. -/
noncomputable def KX : ℤ → A
  | Int.ofNat 0 => U
  | Int.ofNat 1 => V
  | Int.ofNat 2 => cokernel c
  | Int.ofNat (_ + 3) => 0
  | Int.negSucc _ => 0

/-- The differentials. -/
noncomputable def Kd : ∀ n : ℤ, KX n ⟶ KX (n + 1)
  | Int.ofNat 0 => c
  | Int.ofNat 1 => cokernel.π c
  | Int.ofNat (_ + 2) => 0
  | Int.negSucc _ => 0

lemma Ksq : ∀ n : ℤ, Kd n ≫ Kd (n + 1) = 0
  | Int.ofNat 0 => cokernel.condition c
  | Int.ofNat 1 => comp_zero
  | Int.ofNat (_ + 2) => zero_comp
  | Int.negSucc _ => zero_comp

/-- The complex `U → V → W` of simplicial vector spaces. -/
noncomputable def K : CochainComplex A ℤ := CochainComplex.of KX Kd Ksq

/-- The simplicial object of cochain complexes (not yet restricted to bounded below ones). -/
noncomputable def G' : SimplexCategoryᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℚ) ℤ := K.asFunctor


lemma G'_plus (n : SimplexCategoryᵒᵖ) : CochainComplex.plus (ModuleCat.{0} ℚ) (G'.obj n) := by
  rw [CochainComplex.plus_iff]
  refine ⟨0, ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
  exact (Functor.isZero_iff (0 : A)).1 (isZero_zero A) n

/-- The simplicial object of bounded below cochain complexes. -/
noncomputable def G : SimplicialObject (CochainComplex.Plus (ModuleCat.{0} ℚ)) :=
  ObjectProperty.lift _ G' G'_plus

/-- The model category used: bounded below cochain complexes of rational vector spaces. -/
abbrev M : Type 1 := CochainComplex.Plus (ModuleCat.{0} ℚ)

/-- The complex `G'.obj n`, that is `0 → ℚ → V_n → V_n / ℚ → 0`, is exact. -/
lemma Kd01 : K.d 0 1 = c := by
  change CochainComplex.of.d KX Kd 0 (0 + 1) = Kd 0
  exact CochainComplex.of_d KX Kd 0

lemma Kd12 : K.d 1 2 = cokernel.π c := by
  change CochainComplex.of.d KX Kd 1 (1 + 1) = Kd 1
  exact CochainComplex.of_d KX Kd 1

theorem G'_exactAt0 (n : SimplexCategoryᵒᵖ) : (G'.obj n).ExactAt 0 := by
  rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  refine ⟨0, ?_⟩
  have h1 : (c.app n).hom x = 0 := by
    have : (G'.obj n).d 0 1 = c.app n := congrArg (fun t => t.app n) Kd01
    rw [← this]
    exact hx
  have h2 : x = (0 : ℚ) := congrFun h1 0
  rw [map_zero]
  exact h2.symm

theorem G'_exactAt2 (n : SimplexCategoryᵒᵖ) : (G'.obj n).ExactAt 2 := by
  rw [HomologicalComplex.exactAt_iff' _ 1 2 3 (by simp) (by simp)]
  have hg : (G'.obj n).d 2 3 = 0 := by
    have h : K.d 2 3 = 0 := by
      change CochainComplex.of.d KX Kd 2 (2 + 1) = Kd 2
      exact CochainComplex.of_d KX Kd 2
    exact congrArg (fun t => t.app n) h
  rw [ShortComplex.exact_iff_epi _ hg]
  have h12 : (G'.obj n).d 1 2 = (cokernel.π c).app n := congrArg (fun t => t.app n) Kd12
  change Epi ((G'.obj n).d 1 2)
  rw [h12]
  exact (NatTrans.epi_iff_epi_app (cokernel.π c)).1 inferInstance n

theorem G'_exactAt1 (n : SimplexCategoryᵒᵖ) : (G'.obj n).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
  have hf : (G'.obj n).d 0 1 = c.app n := congrArg (fun t => t.app n) Kd01
  have hg : (G'.obj n).d 1 2 = (cokernel.π c).app n := congrArg (fun t => t.app n) Kd12
  have hc : IsColimit ((CokernelCofork.ofπ (cokernel.π c) (cokernel.condition c)).map
      ((evaluation SimplexCategoryᵒᵖ (ModuleCat.{0} ℚ)).obj n)) :=
    CokernelCofork.mapIsColimit _ (cokernelIsCokernel c) _
  have key : ∀ (f : (G'.obj n).X 0 ⟶ (G'.obj n).X 1) (g : (G'.obj n).X 1 ⟶ (G'.obj n).X 2)
      (w : f ≫ g = 0), f = c.app n → g = (cokernel.π c).app n →
      (ShortComplex.mk f g w).Exact := by
    rintro f g w rfl rfl
    exact ShortComplex.exact_of_g_is_cokernel _ hc
  exact key _ _ _ hf hg

/-- The complex `G'.obj n`, that is `0 → ℚ → V_n → V_n / ℚ → 0`, is exact. -/
theorem G'_exactAt (n : SimplexCategoryᵒᵖ) : ∀ i : ℤ, (G'.obj n).ExactAt i
  | Int.ofNat 0 => G'_exactAt0 n
  | Int.ofNat 1 => G'_exactAt1 n
  | Int.ofNat 2 => G'_exactAt2 n
  | Int.ofNat (_ + 3) =>
    HomologicalComplex.ExactAt.of_isZero ((Functor.isZero_iff (0 : A)).1 (isZero_zero A) n)
  | Int.negSucc _ =>
    HomologicalComplex.ExactAt.of_isZero ((Functor.isZero_iff (0 : A)).1 (isZero_zero A) n)

/-- Every `G.obj n` is acyclic. -/
theorem G_acyclic (n : SimplexCategoryᵒᵖ) : WeakEquivalence (0 : (0 : M) ⟶ G.obj n) := by
  rw [HomotopicalAlgebra.weakEquivalence_iff]
  change QuasiIso ((CochainComplex.Plus.ι _).map (0 : (0 : M) ⟶ G.obj n))
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_exactAt _ _ ?h]
  · exact G'_exactAt n i
  · apply HomologicalComplex.ExactAt.of_isZero
    exact Functor.map_isZero (CochainComplex.Plus.ι _ ⋙ HomologicalComplex.eval _ _ i)
      (isZero_zero M)

/-- The terms of the candidate colimit: `ℚ` in degree 0. -/
noncomputable def PX : ℤ → ModuleCat.{0} ℚ
  | Int.ofNat 0 => ModuleCat.of ℚ ℚ
  | Int.ofNat (_ + 1) => 0
  | Int.negSucc _ => 0

/-- The candidate colimit: `ℚ` in degree 0 with zero differentials. -/
noncomputable def P : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  CochainComplex.of PX (fun _ => 0) (fun _ => zero_comp)

lemma P_d (i j : ℤ) : P.d i j = 0 := by
  change CochainComplex.of.d PX (fun _ => 0) i j = 0
  unfold CochainComplex.of.d
  split_ifs <;> simp

/-- The components of the legs of the candidate colimit cocone. -/
noncomputable def legf (n : SimplexCategoryᵒᵖ) : ∀ i : ℤ, (G'.obj n).X i ⟶ P.X i
  | Int.ofNat 0 => 𝟙 (ModuleCat.of ℚ ℚ)
  | Int.ofNat (_ + 1) => 0
  | Int.negSucc _ => 0

lemma legf_comm (n : SimplexCategoryᵒᵖ) : ∀ i : ℤ, (G'.obj n).d i (i + 1) ≫ legf n (i + 1) = 0
  | Int.ofNat _ => comp_zero
  | Int.negSucc 0 => ((Functor.isZero_iff (0 : A)).1 (isZero_zero A) n).eq_of_src _ _
  | Int.negSucc (_ + 1) => comp_zero

/-- The legs of the candidate colimit cocone. -/
noncomputable def leg (n : SimplexCategoryᵒᵖ) : G'.obj n ⟶ P where
  f := legf n
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [P_d, comp_zero, legf_comm]

lemma P_plus : CochainComplex.plus (ModuleCat.{0} ℚ) P := by
  rw [CochainComplex.plus_iff]
  refine ⟨0, ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
  exact isZero_zero _

/-- The candidate colimit as an object of `M`. -/
noncomputable def Pp : M := ⟨P, P_plus⟩

lemma P_not_exact : ¬ P.ExactAt 0 := by
  rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro h
  obtain ⟨x, hx⟩ := h (1 : ℚ) (by
    change (P.d 0 1).hom (1 : ℚ) = 0
    rw [P_d]
    rfl)
  change (P.d (-1) 0).hom x = (1 : ℚ) at hx
  rw [P_d] at hx
  exact (zero_ne_one (α := ℚ)) hx

lemma Pp_not_acyclic : ¬ WeakEquivalence (0 : (0 : M) ⟶ Pp) := by
  rw [HomotopicalAlgebra.weakEquivalence_iff]
  change ¬ QuasiIso ((CochainComplex.Plus.ι _).map (0 : (0 : M) ⟶ Pp))
  rw [quasiIso_iff]
  intro h
  have hz : ((CochainComplex.Plus.ι _).obj (0 : M)).ExactAt 0 := by
    apply HomologicalComplex.ExactAt.of_isZero
    exact Functor.map_isZero (CochainComplex.Plus.ι _ ⋙ HomologicalComplex.eval _ _ 0)
      (isZero_zero M)
  exact P_not_exact ((quasiIsoAt_iff_exactAt _ _ hz).1 (h 0))

lemma leg_nat {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    ∀ i : ℤ, (G'.map f).f i ≫ legf m i = legf n i
  | Int.ofNat 0 => Category.id_comp _
  | Int.ofNat (_ + 1) => comp_zero
  | Int.negSucc _ => comp_zero

/-- The candidate colimit cocone. -/
noncomputable def cG : Cocone G where
  pt := Pp
  ι :=
    { app := fun n => ObjectProperty.homMk (leg n)
      naturality := fun n m f => by
        apply ObjectProperty.hom_ext
        refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
        exact (leg_nat f i).trans (Category.comp_id _).symm }

lemma s_f1 (s : Cocone G) (n : SimplexCategoryᵒᵖ) : (s.ι.app n).hom.f 1 = 0 := by
  let s' : Cocone V :=
    { pt := s.pt.obj.X 1
      ι :=
        { app := fun n => (s.ι.app n).hom.f 1
          naturality := fun n m f => by
            have h := congrArg (fun t => t.hom.f 1) (s.ι.naturality f)
            exact h } }
  exact cocone_V_zero s' n

lemma s_f2 (s : Cocone G) (n : SimplexCategoryᵒᵖ) : (s.ι.app n).hom.f 2 = 0 := by
  have hepi : Epi ((cokernel.π c).app n) :=
    (NatTrans.epi_iff_epi_app (cokernel.π c)).1 inferInstance n
  have h12 : (G'.obj n).d 1 2 = (cokernel.π c).app n := congrArg (fun t => t.app n) Kd12
  have hcomm := (s.ι.app n).hom.comm 1 2
  rw [s_f1, zero_comp] at hcomm
  have h0 : (cokernel.π c).app n ≫ (s.ι.app n).hom.f 2 = 0 := by
    rw [← h12]
    exact hcomm.symm
  exact (cancel_epi ((cokernel.π c).app n)).1 (h0.trans comp_zero.symm)

/-- The components of the map induced by a cocone. -/
noncomputable def descf (s : Cocone G) : ∀ i : ℤ, P.X i ⟶ s.pt.obj.X i
  | Int.ofNat 0 => (s.ι.app (Opposite.op (SimplexCategory.mk 0))).hom.f 0
  | Int.ofNat (_ + 1) => 0
  | Int.negSucc _ => 0

lemma descf_comm (s : Cocone G) : ∀ i : ℤ, descf s i ≫ s.pt.obj.d i (i + 1) = 0
  | Int.ofNat 0 => by
    have h := (s.ι.app (Opposite.op (SimplexCategory.mk 0))).hom.comm 0 1
    rw [s_f1, comp_zero] at h
    exact h
  | Int.ofNat (_ + 1) => zero_comp
  | Int.negSucc _ => zero_comp

/-- The map induced by a cocone. -/
noncomputable def descP (s : Cocone G) : P ⟶ s.pt.obj where
  f := descf s
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [P_d, zero_comp, descf_comm]

lemma fac_aux (s : Cocone G) (n : SimplexCategoryᵒᵖ) :
    ∀ i : ℤ, legf n i ≫ descf s i = (s.ι.app n).hom.f i
  | Int.ofNat 0 => by
    have h := congrArg (fun t => t.hom.f 0)
      (s.ι.naturality (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op)
    exact h.trans (Category.comp_id _)
  | Int.ofNat 1 => zero_comp.trans (s_f1 s n).symm
  | Int.ofNat 2 => zero_comp.trans (s_f2 s n).symm
  | Int.ofNat (_ + 3) => ((Functor.isZero_iff (0 : A)).1 (isZero_zero A) n).eq_of_src _ _
  | Int.negSucc _ => ((Functor.isZero_iff (0 : A)).1 (isZero_zero A) n).eq_of_src _ _

lemma uniq_aux (s : Cocone G) (m : Pp ⟶ s.pt) (hm : ∀ n, cG.ι.app n ≫ m = s.ι.app n) :
    ∀ i : ℤ, m.hom.f i = descf s i
  | Int.ofNat 0 => by
    have h := congrArg (fun t => t.hom.f 0) (hm (Opposite.op (SimplexCategory.mk 0)))
    exact (Category.id_comp _).symm.trans h
  | Int.ofNat (_ + 1) => (isZero_zero _).eq_of_src _ _
  | Int.negSucc _ => (isZero_zero _).eq_of_src _ _

/-- The cocone `cG` is a colimit cocone. -/
theorem cG_isColimit : Nonempty (IsColimit cG) :=
  ⟨{ desc := fun s => ObjectProperty.homMk (descP s)
     fac := fun s n => by
       apply ObjectProperty.hom_ext
       refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
       exact fac_aux s n i
     uniq := fun s m hm => by
       apply ObjectProperty.hom_ext
       refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
       exact uniq_aux s m hm i }⟩

/-- `G` has a colimit and this colimit is not acyclic. -/
theorem G_colim : ∃ cG : Cocone G, Nonempty (IsColimit cG) ∧
    ¬ WeakEquivalence (0 : (0 : M) ⟶ cG.pt) :=
  ⟨cG, cG_isColimit, Pp_not_acyclic⟩

/-- A simplicial object of `M` that is acyclic in every simplicial degree and has a colimit that
is not acyclic. -/
theorem key : ∃ (G : SimplicialObject M) (cG : Cocone G), Nonempty (IsColimit cG) ∧
    (∀ n : SimplexCategoryᵒᵖ, WeakEquivalence (0 : (0 : M) ⟶ G.obj n)) ∧
    ¬ WeakEquivalence (0 : (0 : M) ⟶ cG.pt) := by
  obtain ⟨cG, h1, h2⟩ := G_colim
  exact ⟨G, cG, h1, G_acyclic, h2⟩

end OMA.P303854

open CategoryTheory Limits HomotopicalAlgebra
open CochainComplex.Plus.modelCategoryQuillen ZeroObject

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303854.main) := by
  intro h
  obtain ⟨G, cG, ⟨hG⟩, h1, h2⟩ := OMA.P303854.key
  let F : SimplicialObject OMA.P303854.M := (Functor.const _).obj 0
  let ν : F ⟶ G := { app := fun n => 0, naturality := by intros; simp }
  let cF : Cocone F := { pt := 0, ι := { app := fun _ => 0, naturality := by intros; simp } }
  have hF : IsColimit cF :=
    { desc := fun s => 0
      fac := fun s j => (isZero_zero OMA.P303854.M).eq_of_src _ _
      uniq := fun s m _ => (isZero_zero OMA.P303854.M).eq_of_src _ _ }
  have h3 := h OMA.P303854.M F G ν (fun n => ⟨?_, h1 n⟩) cF cG hF hG
  · have h4 : hF.desc (Cocone.mk cG.pt (ν ≫ cG.ι)) = (0 : (0 : OMA.P303854.M) ⟶ cG.pt) :=
      (isZero_zero OMA.P303854.M).eq_of_src _ _
    rw [h4] at h3
    exact h2 h3
  · change Cofibration (0 : (0 : OMA.P303854.M) ⟶ G.obj n)
    rw [CochainComplex.Plus.modelCategoryQuillen.cofibration_iff]
    infer_instance
