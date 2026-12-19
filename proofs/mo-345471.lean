import OMAStatements.S_mo_345471
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace OMA.P_mo_345471

section Abstract

variable {C : Type*} [Category C] [Preadditive C] {E' : Type*} [Category E'] [Preadditive E']

/-- A decomposition of `W` through members of the family `Q`. -/
structure Dec {ι : Type*} (Q : ι → C) (W : C) where
  n : ℕ
  s : Fin n → ι
  r : ∀ k, W ⟶ Q (s k)
  i : ∀ k, Q (s k) ⟶ W
  sum_eq : ∑ k, r k ≫ i k = 𝟙 W

variable {ι : Type*} {Q : ι → C}

/-- Build a decomposition from any finite index type. -/
noncomputable def Dec.ofFintype {W : C} {κ : Type*} [Fintype κ] (s : κ → ι)
    (r : ∀ k, W ⟶ Q (s k)) (i : ∀ k, Q (s k) ⟶ W) (h : ∑ k, r k ≫ i k = 𝟙 W) : Dec Q W where
  n := Fintype.card κ
  s := fun k => s ((Fintype.equivFin κ).symm k)
  r := fun k => r _
  i := fun k => i _
  sum_eq := by
    rw [← h]
    exact Fintype.sum_equiv (Fintype.equivFin κ).symm _ _ (fun _ => rfl)

/-- The commutation condition for a family of maps on `Q`. -/
def Comm (H₁ H₂ : C ⥤ E') (θ : ∀ s, H₁.obj (Q s) ⟶ H₂.obj (Q s)) : Prop :=
  ∀ s t (c : Q s ⟶ Q t), H₁.map c ≫ θ t = θ s ≫ H₂.map c

/-- The map built from a decomposition. -/
noncomputable def sm (H₁ H₂ : C ⥤ E') (θ : ∀ s, H₁.obj (Q s) ⟶ H₂.obj (Q s)) {W : C}
    (d : Dec Q W) : H₁.obj W ⟶ H₂.obj W :=
  ∑ k, H₁.map (d.r k) ≫ θ (d.s k) ≫ H₂.map (d.i k)

variable {H₁ H₂ H₃ : C ⥤ E'} [H₁.Additive] [H₂.Additive] [H₃.Additive]

lemma swap_sum (θ : ∀ s, H₁.obj (Q s) ⟶ H₂.obj (Q s)) (hθ : Comm H₁ H₂ θ) {W W' : C}
    (d : Dec Q W) (d' : Dec Q W') (f : W ⟶ W') :
    ∑ k, H₁.map (d.r k) ≫ θ (d.s k) ≫ H₂.map (d.i k ≫ f) =
      ∑ l, H₁.map (f ≫ d'.r l) ≫ θ (d'.s l) ≫ H₂.map (d'.i l) := by
  have h1 : ∀ k, H₁.map (d.r k) ≫ θ (d.s k) ≫ H₂.map (d.i k ≫ f) =
      ∑ l, H₁.map (d.r k ≫ d.i k ≫ f ≫ d'.r l) ≫ θ (d'.s l) ≫ H₂.map (d'.i l) := by
    intro k
    have e : d.i k ≫ f = ∑ l, (d.i k ≫ f ≫ d'.r l) ≫ d'.i l := by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, d'.sum_eq, Category.comp_id]
    rw [e, Functor.map_sum, Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Functor.map_comp, ← Category.assoc (θ (d.s k)), ← hθ, Functor.map_comp (H₁) (d.r k),
      Category.assoc, Category.assoc]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← Preadditive.sum_comp, ← Functor.map_sum]
  congr 2
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, d.sum_eq, Category.id_comp]

lemma sm_nat (θ : ∀ s, H₁.obj (Q s) ⟶ H₂.obj (Q s)) (hθ : Comm H₁ H₂ θ) {W W' : C}
    (d : Dec Q W) (d' : Dec Q W') (f : W ⟶ W') :
    sm H₁ H₂ θ d ≫ H₂.map f = H₁.map f ≫ sm H₁ H₂ θ d' := by
  unfold sm
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [Category.assoc, ← Functor.map_comp]
  have := swap_sum θ hθ d d' f
  simp only [Functor.map_comp] at this ⊢
  simpa only [Category.assoc] using this

lemma sm_comp (θ : ∀ s, H₁.obj (Q s) ⟶ H₂.obj (Q s)) (hθ : Comm H₁ H₂ θ)
    (φ : ∀ s, H₂.obj (Q s) ⟶ H₃.obj (Q s)) {W : C} (d : Dec Q W) :
    sm H₁ H₂ θ d ≫ sm H₂ H₃ φ d = sm H₁ H₃ (fun s => θ s ≫ φ s) d := by
  unfold sm
  rw [Preadditive.sum_comp]
  have h1 : ∀ k, (H₁.map (d.r k) ≫ θ (d.s k) ≫ H₂.map (d.i k)) ≫
      ∑ l, H₂.map (d.r l) ≫ φ (d.s l) ≫ H₃.map (d.i l) =
      ∑ l, H₁.map (d.r k ≫ d.i k ≫ d.r l) ≫ θ (d.s l) ≫ φ (d.s l) ≫ H₃.map (d.i l) := by
    intro k
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have h := hθ _ _ (d.i k ≫ d.r l)
    simp only [Functor.map_comp, Category.assoc] at h ⊢
    rw [reassoc_of% h]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← Preadditive.sum_comp, ← Functor.map_sum]
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp, d.sum_eq, Category.id_comp]

lemma sm_id {W : C} (d : Dec Q W) : sm H₁ H₁ (fun s => 𝟙 (H₁.obj (Q s))) d = 𝟙 _ := by
  unfold sm
  simp only [Category.id_comp, ← Functor.map_comp]
  rw [← Functor.map_sum, d.sum_eq, CategoryTheory.Functor.map_id]

lemma sm_Q (θ : ∀ s, H₁.obj (Q s) ⟶ H₂.obj (Q s)) (hθ : Comm H₁ H₂ θ) (s : ι)
    (d : Dec Q (Q s)) : sm H₁ H₂ θ d = θ s := by
  unfold sm
  have h1 : ∀ k, H₁.map (d.r k) ≫ θ (d.s k) ≫ H₂.map (d.i k) =
      H₁.map (d.r k ≫ d.i k) ≫ θ s := by
    intro k
    rw [← hθ, Functor.map_comp, Category.assoc]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Preadditive.sum_comp, ← Functor.map_sum,
    d.sum_eq, CategoryTheory.Functor.map_id, Category.id_comp]

lemma app_eq_sm (α : H₁ ⟶ H₂) {W : C} (d : Dec Q W) :
    α.app W = sm H₁ H₂ (fun s => α.app (Q s)) d := by
  unfold sm
  have h1 : ∀ k, H₁.map (d.r k) ≫ α.app (Q (d.s k)) ≫ H₂.map (d.i k) =
      H₁.map (d.r k ≫ d.i k) ≫ α.app W := by
    intro k
    rw [← α.naturality, Functor.map_comp, Category.assoc]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Preadditive.sum_comp, ← Functor.map_sum,
    d.sum_eq, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Uniqueness: transformations agreeing on `Q` agree. -/
lemma natTrans_ext_of_dec (hd : ∀ W, Nonempty (Dec Q W)) (α β : H₁ ⟶ H₂)
    (h : ∀ s, α.app (Q s) = β.app (Q s)) : α = β := by
  ext W
  obtain ⟨d⟩ := hd W
  rw [app_eq_sm α d, app_eq_sm β d]
  simp only [h]

lemma comm_inv (θ : ∀ s, H₁.obj (Q s) ≅ H₂.obj (Q s)) (hθ : Comm H₁ H₂ (fun s => (θ s).hom)) :
    Comm H₂ H₁ (fun s => (θ s).inv) := by
  intro s t c
  rw [← cancel_epi (θ s).hom, Iso.hom_inv_id_assoc, ← reassoc_of% (hθ s t c), Iso.hom_inv_id,
    Category.comp_id]

/-- Existence: commuting isomorphisms on `Q` extend. -/
lemma exists_iso_of_dec (hd : ∀ W, Nonempty (Dec Q W)) (θ : ∀ s, H₁.obj (Q s) ≅ H₂.obj (Q s))
    (hθ : Comm H₁ H₂ (fun s => (θ s).hom)) :
    ∃ α : H₁ ≅ H₂, ∀ s, α.hom.app (Q s) = (θ s).hom := by
  have hθ' := comm_inv θ hθ
  let d : ∀ W, Dec Q W := fun W => (hd W).some
  refine ⟨NatIso.ofComponents (fun W =>
    { hom := sm H₁ H₂ (fun s => (θ s).hom) (d W)
      inv := sm H₂ H₁ (fun s => (θ s).inv) (d W)
      hom_inv_id := by
        rw [sm_comp _ hθ]
        simp only [Iso.hom_inv_id]
        exact sm_id _
      inv_hom_id := by
        rw [sm_comp _ hθ']
        simp only [Iso.inv_hom_id]
        exact sm_id _ }) (fun f => (sm_nat _ hθ _ _ f).symm), fun s => ?_⟩
  exact sm_Q _ hθ s _

end Abstract

end OMA.P_mo_345471

namespace OMA.P_mo_345471

open OMA.S_mo_345471 ZeroObject

section Concrete

abbrev KK := ZMod 2
abbrev VV := FGModuleCat.{0} KK
abbrev AA := Discrete Bool ⥤ VV
abbrev DD := Discrete Bool ⥤ AA

lemma unit_endo (c : 𝟙_ VV ⟶ 𝟙_ VV) : c = 0 ∨ c = 𝟙 _ := by
  have hx : ∀ x : KK, x = 0 ∨ x = 1 := by decide
  rcases hx (c.hom.hom (1 : KK)) with h | h
  · left
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact h
  · right
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact h

noncomputable def bvec (W : VV) (k : Fin (Module.finrank KK W)) : 𝟙_ VV ⟶ W :=
  ObjectProperty.homMk (ModuleCat.ofHom
    (LinearMap.toSpanSingleton KK W (Module.finBasis KK W k)))

noncomputable def bcoord (W : VV) (k : Fin (Module.finrank KK W)) : W ⟶ 𝟙_ VV :=
  ObjectProperty.homMk (ModuleCat.ofHom ((Module.finBasis KK W).coord k))

lemma hom_sum_apply {W W' : VV} {ι : Type*} (s : Finset ι) (f : ι → (W ⟶ W')) (x : W) :
    (∑ k ∈ s, f k).hom.hom x = ∑ k ∈ s, (f k).hom.hom x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

lemma bsum (W : VV) : ∑ k, bcoord W k ≫ bvec W k = 𝟙 W := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [hom_sum_apply]
  show ∑ k, ((Module.finBasis KK W).coord k x) • (Module.finBasis KK W k) = x
  simp only [Module.Basis.coord_apply]
  exact (Module.finBasis KK W).sum_repr x

/-- The unit at position `b`, zero elsewhere. -/
noncomputable def pt : Bool → Bool → VV
  | false, false => 𝟙_ VV
  | true, true => 𝟙_ VV
  | false, true => 0
  | true, false => 0

lemma pt_isZero (b : Bool) : IsZero (pt b (!b)) := by
  cases b
  · exact isZero_zero VV
  · exact isZero_zero VV

noncomputable def P (b : Bool) : AA := Discrete.functor (pt b)

noncomputable def rc (Y : AA) :
    (b c : Bool) → Fin (Module.finrank KK (Y.obj ⟨b⟩)) → (Y.obj ⟨c⟩ ⟶ pt b c)
  | false, false, k => bcoord _ k
  | true, true, k => bcoord _ k
  | false, true, _ => 0
  | true, false, _ => 0

noncomputable def ic (Y : AA) :
    (b c : Bool) → Fin (Module.finrank KK (Y.obj ⟨b⟩)) → (pt b c ⟶ Y.obj ⟨c⟩)
  | false, false, k => bvec _ k
  | true, true, k => bvec _ k
  | false, true, _ => 0
  | true, false, _ => 0

noncomputable def decB (Y : AA) : Dec P Y :=
  Dec.ofFintype (κ := Σ b : Bool, Fin (Module.finrank KK (Y.obj ⟨b⟩))) (fun k => k.1)
    (fun k => Discrete.natTrans (fun c => rc Y k.1 c.as k.2))
    (fun k => Discrete.natTrans (fun c => ic Y k.1 c.as k.2))
    (by
      apply NatTrans.ext
      funext ⟨c⟩
      rw [NatTrans.app_sum, Fintype.sum_sigma, Fintype.sum_bool]
      cases c
      · show (∑ k, rc Y true false k ≫ ic Y true false k) +
          (∑ k, rc Y false false k ≫ ic Y false false k) = 𝟙 _
        simp only [rc, ic, comp_zero, Finset.sum_const_zero, zero_add]
        exact bsum _
      · show (∑ k, rc Y true true k ≫ ic Y true true k) +
          (∑ k, rc Y false true k ≫ ic Y false true k) = 𝟙 _
        simp only [rc, ic, comp_zero, Finset.sum_const_zero, add_zero]
        exact bsum _)

lemma P_hom (s t : Bool) (c : P s ⟶ P t) : c = 0 ∨ ∃ h : s = t, c = eqToHom (congrArg P h) := by
  cases s <;> cases t
  · rcases unit_endo (c.app ⟨false⟩) with h | h
    · left
      apply NatTrans.ext
      funext ⟨b⟩
      cases b
      · rw [NatTrans.app_zero]
        exact h
      · exact (isZero_zero VV).eq_of_src _ _
    · right
      refine ⟨rfl, ?_⟩
      apply NatTrans.ext
      funext ⟨b⟩
      cases b
      · rw [eqToHom_refl, NatTrans.id_app]
        exact h
      · exact (isZero_zero VV).eq_of_src _ _
  · left
    apply NatTrans.ext
    funext ⟨b⟩
    cases b
    · exact (isZero_zero VV).eq_of_tgt _ _
    · exact (isZero_zero VV).eq_of_src _ _
  · left
    apply NatTrans.ext
    funext ⟨b⟩
    cases b
    · exact (isZero_zero VV).eq_of_src _ _
    · exact (isZero_zero VV).eq_of_tgt _ _
  · rcases unit_endo (c.app ⟨true⟩) with h | h
    · left
      apply NatTrans.ext
      funext ⟨b⟩
      cases b
      · exact (isZero_zero VV).eq_of_src _ _
      · rw [NatTrans.app_zero]
        exact h
    · right
      refine ⟨rfl, ?_⟩
      apply NatTrans.ext
      funext ⟨b⟩
      cases b
      · exact (isZero_zero VV).eq_of_src _ _
      · rw [eqToHom_refl, NatTrans.id_app]
        exact h

lemma comm_P {E' : Type*} [Category E'] [Preadditive E'] {H₁ H₂ : AA ⥤ E'} [H₁.Additive]
    [H₂.Additive] (θ : ∀ s, H₁.obj (P s) ⟶ H₂.obj (P s)) : Comm H₁ H₂ θ := by
  intro s t c
  rcases P_hom s t c with h | ⟨rfl, h⟩
  · simp [h]
  · simp [h]

/-- The tensor functor `T(X, Y)(j)(i) = X i ⊗ Y j`. -/
noncomputable def T : AA × AA ⥤ DD :=
  (Functor.const (Discrete Bool)).prod
    ((Functor.whiskeringRight (Discrete Bool) VV AA).obj (Functor.const (Discrete Bool))) ⋙ tensor DD

/-- A morphism of pairs. -/
abbrev pm {X X' Y Y' : AA} (f : X ⟶ X') (g : Y ⟶ Y') : ((X, Y) : AA × AA) ⟶ (X', Y') := (f, g)

lemma T_map_app {X X' Y Y' : AA} (f : X ⟶ X') (g : Y ⟶ Y') (j : Discrete Bool) :
    (T.map (pm f g)).app j = f ⊗ₘ (Functor.const (Discrete Bool)).map (g.app j) := rfl

lemma T_map_app_app {X X' Y Y' : AA} (f : X ⟶ X') (g : Y ⟶ Y') (j i : Discrete Bool) :
    ((T.map (pm f g)).app j).app i = f.app i ⊗ₘ g.app j := rfl

lemma T_map_id_app {X X' : AA} (f : X ⟶ X') (Y : AA) (j : Discrete Bool) :
    (T.map (pm f (𝟙 Y))).app j = f ▷ (Functor.const (Discrete Bool)).obj (Y.obj j) := by
  rw [T_map_app, NatTrans.id_app, CategoryTheory.Functor.map_id, tensorHom_id]

lemma isZero_tensor (X : AA) {W : VV} (hW : IsZero W) :
    IsZero (X ⊗ (Functor.const (Discrete Bool)).obj W) :=
  Functor.isZero _ (fun i => Functor.map_isZero (tensorLeft (X.obj i)) hW)

instance (X : AA) : (fixLeft T X).Additive where
  map_add {Y Y' g g'} := by
    apply NatTrans.ext
    funext ⟨j⟩
    apply NatTrans.ext
    funext ⟨i⟩
    show 𝟙 (X.obj ⟨i⟩) ⊗ₘ (g.app ⟨j⟩ + g'.app ⟨j⟩) =
      𝟙 (X.obj ⟨i⟩) ⊗ₘ g.app ⟨j⟩ + 𝟙 (X.obj ⟨i⟩) ⊗ₘ g'.app ⟨j⟩
    exact MonoidalPreadditive.tensor_add _ _ _

instance (Y : AA) : (fixRight T Y).Additive where
  map_add {X X' f f'} := by
    apply NatTrans.ext
    funext ⟨j⟩
    apply NatTrans.ext
    funext ⟨i⟩
    show (f.app ⟨i⟩ + f'.app ⟨i⟩) ⊗ₘ 𝟙 (Y.obj ⟨j⟩) =
      f.app ⟨i⟩ ⊗ₘ 𝟙 (Y.obj ⟨j⟩) + f'.app ⟨i⟩ ⊗ₘ 𝟙 (Y.obj ⟨j⟩)
    exact MonoidalPreadditive.add_tensor _ _ _

lemma pres_of_eval2 {B' : Type*} [Category B'] (Φ : B' ⥤ DD)
    (h : ∀ j i : Bool, PreservesFiniteColimits
      (Φ ⋙ (evaluation (Discrete Bool) AA).obj ⟨j⟩ ⋙ (evaluation (Discrete Bool) VV).obj ⟨i⟩)) :
    PreservesFiniteColimits Φ := by
  constructor
  intro J _ _
  apply preservesColimitsOfShape_of_evaluation
  rintro ⟨j⟩
  apply preservesColimitsOfShape_of_evaluation
  rintro ⟨i⟩
  exact (h j i).preservesFiniteColimits J

instance (X : AA) : PreservesFiniteColimits (fixLeft T X) := by
  apply pres_of_eval2
  intro j i
  have e : (evaluation (Discrete Bool) VV).obj ⟨j⟩ ⋙ tensorLeft (X.obj ⟨i⟩) ≅
      fixLeft T X ⋙ (evaluation (Discrete Bool) AA).obj ⟨j⟩ ⋙
        (evaluation (Discrete Bool) VV).obj ⟨i⟩ :=
    NatIso.ofComponents (fun Y => Iso.refl _) (by
      intro Y Y' g
      show X.obj ⟨i⟩ ◁ g.app ⟨j⟩ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 (X.obj ⟨i⟩) ⊗ₘ g.app ⟨j⟩
      rw [Category.comp_id, Category.id_comp, id_tensorHom])
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso e⟩

instance (Y : AA) : PreservesFiniteColimits (fixRight T Y) := by
  apply pres_of_eval2
  intro j i
  have e : (evaluation (Discrete Bool) VV).obj ⟨i⟩ ⋙ tensorRight (Y.obj ⟨j⟩) ≅
      fixRight T Y ⋙ (evaluation (Discrete Bool) AA).obj ⟨j⟩ ⋙
        (evaluation (Discrete Bool) VV).obj ⟨i⟩ :=
    NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X X' f
      show f.app ⟨i⟩ ▷ Y.obj ⟨j⟩ ≫ 𝟙 _ = 𝟙 _ ≫ f.app ⟨i⟩ ⊗ₘ 𝟙 (Y.obj ⟨j⟩)
      rw [Category.comp_id, Category.id_comp, tensorHom_id])
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso e⟩

lemma T_biadd : IsBiAdditiveRightExact T :=
  ⟨fun X => ⟨inferInstance, inferInstance⟩, fun Y => ⟨inferInstance, inferInstance⟩⟩

end Concrete

end OMA.P_mo_345471

namespace OMA.P_mo_345471

open OMA.S_mo_345471 ZeroObject

section UP

noncomputable def ptb : (b : Bool) → (pt b b ≅ 𝟙_ VV)
  | false => Iso.refl _
  | true => Iso.refl _

noncomputable def cb (b : Bool) : (Functor.const (Discrete Bool)).obj (pt b b) ≅ 𝟙_ AA :=
  (Functor.const (Discrete Bool)).mapIso (ptb b)

noncomputable def uX (b : Bool) (X : AA) : X ⊗ (Functor.const (Discrete Bool)).obj (pt b b) ≅ X :=
  whiskerLeftIso X (cb b) ≪≫ ρ_ X

lemma uX_nat_inv (b : Bool) {X X' : AA} (f : X ⟶ X') :
    f ≫ (uX b X').inv = (uX b X).inv ≫ f ▷ (Functor.const (Discrete Bool)).obj (pt b b) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  simp only [uX, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]

lemma isIso_colim_ι {E : Type*} [Category E] [Preadditive E]
    (K : Discrete Bool ⥤ E) [HasColimit K] (b : Bool) (hz : IsZero (K.obj ⟨!b⟩)) :
    IsIso (colimit.ι K ⟨b⟩) := by
  cases b
  · let s : Cocone K := ⟨K.obj ⟨false⟩, Discrete.natTrans (fun j => match j with
      | ⟨false⟩ => 𝟙 _
      | ⟨true⟩ => 0)⟩
    refine ⟨⟨colimit.desc K s, colimit.ι_desc s ⟨false⟩, ?_⟩⟩
    apply colimit.hom_ext
    rintro ⟨_ | _⟩
    · rw [colimit.ι_desc_assoc, Category.comp_id]
      exact Category.id_comp _
    · exact hz.eq_of_src _ _
  · let s : Cocone K := ⟨K.obj ⟨true⟩, Discrete.natTrans (fun j => match j with
      | ⟨false⟩ => 0
      | ⟨true⟩ => 𝟙 _)⟩
    refine ⟨⟨colimit.desc K s, colimit.ι_desc s ⟨true⟩, ?_⟩⟩
    apply colimit.hom_ext
    rintro ⟨_ | _⟩
    · exact hz.eq_of_src _ _
    · rw [colimit.ι_desc_assoc, Category.comp_id]
      exact Category.id_comp _

variable {E : Type 1} [LargeCategory E] [Abelian E] (F : AA × AA ⥤ E)

noncomputable def Ghat : DD ⥤ (Discrete Bool ⥤ E) where
  obj Z := Discrete.functor (fun j => F.obj (Z.obj ⟨j⟩, P j))
  map φ := Discrete.natTrans (fun j => F.map (φ.app j, 𝟙 (P j.as)))
  map_id Z := by
    apply NatTrans.ext
    funext ⟨j⟩
    exact F.map_id (Z.obj ⟨j⟩, P j)
  map_comp φ ψ := by
    apply NatTrans.ext
    funext ⟨j⟩
    simp only [NatTrans.comp_app, Discrete.natTrans_app]
    rw [← F.map_comp]
    congr 1

noncomputable def GG : DD ⥤ E := Ghat F ⋙ colim

lemma GG_additive (hR : ∀ Y : AA, (fixRight F Y).Additive) : (GG F).Additive where
  map_add {Z Z' f g} := by
    apply colimit.hom_ext
    rintro ⟨j⟩
    show colimit.ι _ ⟨j⟩ ≫ colimMap ((Ghat F).map (f + g)) =
      colimit.ι _ ⟨j⟩ ≫ (colimMap ((Ghat F).map f) + colimMap ((Ghat F).map g))
    rw [ι_colimMap, Preadditive.comp_add, ι_colimMap, ι_colimMap, ← Preadditive.add_comp]
    congr 1
    exact (hR (P j)).map_add

lemma GG_pres (hR : ∀ Y : AA, PreservesFiniteColimits (fixRight F Y)) :
    PreservesFiniteColimits (GG F) := by
  have : PreservesFiniteColimits (Ghat F) := by
    constructor
    intro J _ _
    apply preservesColimitsOfShape_of_evaluation
    rintro ⟨j⟩
    have e : (evaluation (Discrete Bool) AA).obj ⟨j⟩ ⋙ fixRight F (P j) ≅
        Ghat F ⋙ (evaluation (Discrete Bool) E).obj ⟨j⟩ :=
      NatIso.ofComponents (fun Z => Iso.refl _) (by
        intro Z Z' φ
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
    haveI := hR (P j)
    exact preservesColimitsOfShape_of_natIso e
  unfold GG
  infer_instance

lemma Ghat_obj_isZero (hR : ∀ Y : AA, (fixRight F Y).Additive) (X : AA) (b : Bool) :
    IsZero (((Ghat F).obj (T.obj (X, P b))).obj ⟨!b⟩) := by
  haveI := hR (P (!b))
  exact Functor.map_isZero (fixRight F (P (!b))) (isZero_tensor X (pt_isZero b))

noncomputable def θF (hR : ∀ Y : AA, (fixRight F Y).Additive) (b : Bool) :
    ((Functor.curry.obj F).flip).obj (P b) ≅ ((Functor.curry.obj (T ⋙ GG F)).flip).obj (P b) :=
  NatIso.ofComponents (fun X =>
    F.mapIso (Iso.prod (uX b X).symm (Iso.refl (P b))) ≪≫
      @asIso _ _ _ _ (colimit.ι ((Ghat F).obj (T.obj (X, P b))) ⟨b⟩)
        (isIso_colim_ι _ b (Ghat_obj_isZero F hR X b))) (by
    intro X X' f
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom,
      Iso.refl_hom, Category.assoc]
    show F.map (pm f (𝟙 (P b))) ≫ F.map (pm (uX b X').inv (𝟙 (P b))) ≫
        colimit.ι ((Ghat F).obj (T.obj (X', P b))) (⟨b⟩ : Discrete Bool) =
      F.map (pm (uX b X).inv (𝟙 (P b))) ≫
        colimit.ι ((Ghat F).obj (T.obj (X, P b))) (⟨b⟩ : Discrete Bool) ≫
        colimMap ((Ghat F).map (T.map (pm f (𝟙 (P b)))))
    erw [ι_colimMap]
    have key : pm f (𝟙 (P b)) ≫ pm (uX b X').inv (𝟙 (P b)) =
        pm (uX b X).inv (𝟙 (P b)) ≫
          pm (f ▷ (Functor.const (Discrete Bool)).obj ((P b).obj ⟨b⟩)) (𝟙 (P b)) := by
      simp only [pm, prod_comp, Category.comp_id]
      congr 1
    have key2 : F.map (pm f (𝟙 (P b))) ≫ F.map (pm (uX b X').inv (𝟙 (P b))) =
        F.map (pm (uX b X).inv (𝟙 (P b))) ≫
          ((Ghat F).map (T.map (pm f (𝟙 (P b))))).app ⟨b⟩ := by
      show _ = F.map (pm (uX b X).inv (𝟙 (P b))) ≫
        F.map (pm ((T.map (pm f (𝟙 (P b)))).app ⟨b⟩) (𝟙 (P b)))
      rw [T_map_id_app, ← F.map_comp, ← F.map_comp]
      exact congrArg F.map key
    exact ((reassoc_of% key2) _).trans (Category.assoc _ _ _))

lemma flipCurry_additive {M : AA × AA ⥤ E} (h : ∀ X, (fixLeft M X).Additive) :
    ((Functor.curry.obj M).flip).Additive where
  map_add {Y Y' g g'} := by
    apply NatTrans.ext
    funext X
    exact (h X).map_add

noncomputable def uncurryIso {M N : AA × AA ⥤ E}
    (α : (Functor.curry.obj M).flip ≅ (Functor.curry.obj N).flip) : M ≅ N :=
  NatIso.ofComponents (fun p => (α.app p.2).app p.1) (by
    rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
    have hM : M.map (pm f g) = M.map (pm f (𝟙 Y)) ≫ M.map (pm (𝟙 X') g) := by
      rw [← M.map_comp]
      simp
    have hN : N.map (pm f g) = N.map (pm f (𝟙 Y)) ≫ N.map (pm (𝟙 X') g) := by
      rw [← N.map_comp]
      simp
    have h1 : M.map (pm f (𝟙 Y)) ≫ (α.hom.app Y).app X' =
        (α.hom.app Y).app X ≫ N.map (pm f (𝟙 Y)) :=
      (α.hom.app Y).naturality f
    have h2 : M.map (pm (𝟙 X') g) ≫ (α.hom.app Y').app X' =
        (α.hom.app Y).app X' ≫ N.map (pm (𝟙 X') g) :=
      NatTrans.congr_app (α.hom.naturality g) X'
    show M.map (pm f g) ≫ (α.hom.app Y').app X' = (α.hom.app Y).app X ≫ N.map (pm f g)
    rw [hM, hN, Category.assoc, h2, reassoc_of% h1])

lemma exists_e (hF : IsBiAdditiveRightExact F) :
    ∃ (G : DD ⥤ E), G.Additive ∧ PreservesFiniteColimits G ∧ Nonempty (T ⋙ G ≅ F) := by
  have hRa : ∀ Y : AA, (fixRight F Y).Additive := fun Y => (hF.2 Y).1
  have hRp : ∀ Y : AA, PreservesFiniteColimits (fixRight F Y) := fun Y => (hF.2 Y).2
  haveI hGa : (GG F).Additive := GG_additive F hRa
  have hGp : PreservesFiniteColimits (GG F) := GG_pres F hRp
  haveI : ((Functor.curry.obj F).flip).Additive := flipCurry_additive (fun X => (hF.1 X).1)
  haveI : ((Functor.curry.obj (T ⋙ GG F)).flip).Additive := flipCurry_additive (fun X =>
    ⟨fun {Y Y' g g'} => (inferInstance : (fixLeft T X ⋙ GG F).Additive).map_add⟩)
  obtain ⟨α, -⟩ := exists_iso_of_dec (H₁ := (Functor.curry.obj F).flip)
    (H₂ := (Functor.curry.obj (T ⋙ GG F)).flip) (Q := P) (fun Y => ⟨decB Y⟩) (θF F hRa)
    (comm_P _)
  exact ⟨GG F, hGa, hGp, ⟨(uncurryIso α).symm⟩⟩

end UP

end OMA.P_mo_345471

namespace OMA.P_mo_345471

open OMA.S_mo_345471 ZeroObject

section Uniq

noncomputable def rD (Z : DD) :
    (b c : Bool) → (Z.obj ⟨c⟩ ⟶ Z.obj ⟨b⟩ ⊗ (Functor.const (Discrete Bool)).obj (pt b c))
  | false, false => (ρ_ _).inv
  | true, true => (ρ_ _).inv
  | false, true => 0
  | true, false => 0

noncomputable def iD (Z : DD) :
    (b c : Bool) → (Z.obj ⟨b⟩ ⊗ (Functor.const (Discrete Bool)).obj (pt b c) ⟶ Z.obj ⟨c⟩)
  | false, false => (ρ_ _).hom
  | true, true => (ρ_ _).hom
  | false, true => 0
  | true, false => 0

noncomputable def decD (Z : DD) : Dec (fun p : AA × Bool => T.obj (p.1, P p.2)) Z :=
  Dec.ofFintype (κ := Bool) (fun b => (Z.obj ⟨b⟩, b))
    (fun b => Discrete.natTrans (fun c => rD Z b c.as))
    (fun b => Discrete.natTrans (fun c => iD Z b c.as))
    (by
      apply NatTrans.ext
      funext ⟨c⟩
      rw [NatTrans.app_sum, Fintype.sum_bool]
      cases c
      · show rD Z true false ≫ iD Z true false + rD Z false false ≫ iD Z false false = 𝟙 _
        simp only [rD, iD, comp_zero, zero_add]
        exact Iso.inv_hom_id _
      · show rD Z true true ≫ iD Z true true + rD Z false true ≫ iD Z false true = 𝟙 _
        simp only [rD, iD, comp_zero, add_zero]
        exact Iso.inv_hom_id _)

lemma isZero_T (X : AA) (b c : Bool) (h : IsZero (pt b c)) : IsZero ((T.obj (X, P b)).obj ⟨c⟩) :=
  isZero_tensor X h

lemma rho_aux {W W' : AA} (g : W ⊗ 𝟙_ AA ⟶ W' ⊗ 𝟙_ AA) :
    g = ((ρ_ W).inv ≫ g ≫ (ρ_ W').hom) ▷ 𝟙_ AA := by
  rw [whiskerRight_id]
  simp

lemma D_hom (X X' : AA) (s t : Bool) (c : T.obj (X, P s) ⟶ T.obj (X', P t)) :
    c = 0 ∨ ∃ (h : s = t) (a : X ⟶ X'), c = T.map (pm a (eqToHom (congrArg P h))) := by
  cases s <;> cases t
  · right
    refine ⟨rfl, (ρ_ X).inv ≫ c.app ⟨false⟩ ≫ (ρ_ X').hom, ?_⟩
    apply NatTrans.ext
    funext ⟨j⟩
    cases j
    · rw [eqToHom_refl, T_map_id_app]
      show c.app ⟨false⟩ = ((ρ_ X).inv ≫ c.app ⟨false⟩ ≫ (ρ_ X').hom) ▷ 𝟙_ AA
      exact rho_aux _
    · exact (isZero_T X false true (isZero_zero VV)).eq_of_src _ _
  · left
    apply NatTrans.ext
    funext ⟨j⟩
    cases j
    · exact (isZero_T X' true false (isZero_zero VV)).eq_of_tgt _ _
    · exact (isZero_T X false true (isZero_zero VV)).eq_of_src _ _
  · left
    apply NatTrans.ext
    funext ⟨j⟩
    cases j
    · exact (isZero_T X true false (isZero_zero VV)).eq_of_src _ _
    · exact (isZero_T X' false true (isZero_zero VV)).eq_of_tgt _ _
  · right
    refine ⟨rfl, (ρ_ X).inv ≫ c.app ⟨true⟩ ≫ (ρ_ X').hom, ?_⟩
    apply NatTrans.ext
    funext ⟨j⟩
    cases j
    · exact (isZero_T X true false (isZero_zero VV)).eq_of_src _ _
    · rw [eqToHom_refl, T_map_id_app]
      show c.app ⟨true⟩ = ((ρ_ X).inv ≫ c.app ⟨true⟩ ≫ (ρ_ X').hom) ▷ 𝟙_ AA
      exact rho_aux _

variable {E : Type 1} [LargeCategory E] [Abelian E] (F : AA × AA ⥤ E)

lemma comm_D {G₁ G₂ : DD ⥤ E} [G₁.Additive] [G₂.Additive] (e₁ : T ⋙ G₁ ≅ F)
    (e₂ : T ⋙ G₂ ≅ F) :
    Comm (Q := fun p : AA × Bool => T.obj (p.1, P p.2)) G₁ G₂
      (fun p => (e₁.app (p.1, P p.2) ≪≫ e₂.symm.app (p.1, P p.2)).hom) := by
  rintro ⟨X, s⟩ ⟨X', t⟩ c
  rcases D_hom X X' s t c with h | ⟨h, a, hc⟩
  · simp [h]
  · subst h
    subst hc
    simp only [eqToHom_refl, Iso.trans_hom, Iso.app_hom, Iso.symm_hom]
    have h1 : G₁.map (T.map (pm a (𝟙 (P s)))) ≫ e₁.hom.app (X', P s) =
        e₁.hom.app (X, P s) ≫ F.map (pm a (𝟙 (P s))) := e₁.hom.naturality (pm a (𝟙 (P s)))
    have h2 : F.map (pm a (𝟙 (P s))) ≫ e₂.inv.app (X', P s) =
        e₂.inv.app (X, P s) ≫ G₂.map (T.map (pm a (𝟙 (P s)))) :=
      e₂.inv.naturality (pm a (𝟙 (P s)))
    rw [reassoc_of% h1, h2, Category.assoc]

/-- Currying a natural transformation, then flipping. -/
noncomputable def fc {M N : AA × AA ⥤ E} (μ : M ⟶ N) : (Functor.curry.obj M).flip ⟶ (Functor.curry.obj N).flip where
  app Y :=
    { app := fun X => μ.app (X, Y)
      naturality := fun X X' f => μ.naturality ((f, 𝟙 Y) : (X, Y) ⟶ (X', Y)) }
  naturality Y Y' g := by
    apply NatTrans.ext
    funext X
    exact μ.naturality ((𝟙 X, g) : (X, Y) ⟶ (X, Y'))

lemma uniq_part (hF : IsBiAdditiveRightExact F) (G₁ G₂ : DD ⥤ E) [G₁.Additive] [G₂.Additive]
    (e₁ : T ⋙ G₁ ≅ F) (e₂ : T ⋙ G₂ ≅ F) :
    ∃! (η : G₁ ≅ G₂), Functor.whiskerLeft T η.hom ≫ e₂.hom = e₁.hom := by
  obtain ⟨η, hη⟩ := exists_iso_of_dec (Q := fun p : AA × Bool => T.obj (p.1, P p.2))
    (fun Z => ⟨decD Z⟩) (fun p => e₁.app (p.1, P p.2) ≪≫ e₂.symm.app (p.1, P p.2))
    (comm_D F e₁ e₂)
  haveI : ((Functor.curry.obj F).flip).Additive := flipCurry_additive (fun X => (hF.1 X).1)
  haveI : ((Functor.curry.obj (T ⋙ G₁)).flip).Additive := flipCurry_additive (fun X =>
    ⟨fun {Y Y' g g'} => (inferInstance : (fixLeft T X ⋙ G₁).Additive).map_add⟩)
  refine ⟨η, ?_, ?_⟩
  · have key := natTrans_ext_of_dec (Q := P) (fun Y => ⟨decB Y⟩)
      (fc (Functor.whiskerLeft T η.hom ≫ e₂.hom)) (fc e₁.hom) (fun b => by
        apply NatTrans.ext
        funext X
        show η.hom.app (T.obj (X, P b)) ≫ e₂.hom.app (X, P b) = e₁.hom.app (X, P b)
        rw [hη (X, b)]
        simp)
    apply NatTrans.ext
    funext ⟨X, Y⟩
    exact congrArg (fun β => (β.app Y).app X) key
  · intro η' hη'
    apply Iso.ext
    apply natTrans_ext_of_dec (Q := fun p : AA × Bool => T.obj (p.1, P p.2)) (fun Z => ⟨decD Z⟩)
    rintro ⟨X, b⟩
    rw [hη (X, b)]
    have h' : η'.hom.app (T.obj (X, P b)) ≫ e₂.hom.app (X, P b) = e₁.hom.app (X, P b) :=
      NatTrans.congr_app hη' (X, P b)
    rw [← cancel_mono (e₂.hom.app (X, P b)), h']
    simp

theorem T_isDeligne : IsDeligneTensorProduct T := by
  refine ⟨T_biadd, ?_⟩
  intro E _ _ F hF
  exact ⟨exists_e F hF, fun G₁ G₂ _ _ _ _ e₁ e₂ => uniq_part F hF G₁ G₂ e₁ e₂⟩

end Uniq

section NotEss

noncomputable def Z0 : DD := Discrete.functor (fun j => Discrete.functor (fun i => pt j i))

lemma finrank_iso {W W' : VV} (e : W ≅ W') : Module.finrank KK W = Module.finrank KK W' :=
  (FGModuleCat.isoToLinearEquiv e).finrank_eq

lemma finrank_isZero {W : VV} (h : IsZero W) : Module.finrank KK W = 0 := by
  have hx : ∀ x : W, x = 0 := by
    intro x
    have := congrArg (fun f : W ⟶ W => f.hom.hom x) (h.eq_of_src (𝟙 W) 0)
    exact this
  haveI : Subsingleton W := ⟨fun x y => by rw [hx x, hx y]⟩
  exact Module.finrank_zero_of_subsingleton

lemma finrank_unit : Module.finrank KK (𝟙_ VV) = 1 :=
  Module.finrank_self KK

lemma finrank_tensor (W W' : VV) :
    Module.finrank KK (W ⊗ W' : VV) = Module.finrank KK W * Module.finrank KK W' :=
  Module.finrank_tensorProduct

lemma not_essSurj : ¬ T.EssSurj := by
  intro h
  obtain ⟨⟨X, Y⟩, ⟨e⟩⟩ := h.mem_essImage Z0
  have key : ∀ j i : Bool, Module.finrank KK (X.obj ⟨i⟩) * Module.finrank KK (Y.obj ⟨j⟩) =
      Module.finrank KK (pt j i) := by
    intro j i
    rw [← finrank_tensor]
    exact finrank_iso (W := X.obj ⟨i⟩ ⊗ Y.obj ⟨j⟩) (W' := pt j i) ((e.app ⟨j⟩).app ⟨i⟩)
  have h1 := key false false
  have h2 := key true true
  have h3 := key true false
  rw [show pt false false = 𝟙_ VV from rfl, finrank_unit] at h1
  rw [show pt true true = 𝟙_ VV from rfl, finrank_unit] at h2
  rw [finrank_isZero (show IsZero (pt true false) from isZero_zero VV)] at h3
  have ha := Nat.eq_one_of_mul_eq_one_right h1
  have hb := Nat.eq_one_of_mul_eq_one_left h2
  rw [ha, hb] at h3
  exact absurd h3 (by norm_num)

end NotEss

theorem main_thm : ∃ (A B D : Type 1) (_ : LargeCategory A) (_ : LargeCategory B)
    (_ : LargeCategory D) (_ : Abelian A) (_ : Abelian B) (_ : Abelian D)
    (T : A × B ⥤ D), IsDeligneTensorProduct T ∧ ¬ T.EssSurj :=
  ⟨AA, AA, DD, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, T, T_isDeligne, not_essSurj⟩

end OMA.P_mo_345471

theorem OMA.solution : type_of% @OMA.S_mo_345471.main := by
  exact OMA.P_mo_345471.main_thm
