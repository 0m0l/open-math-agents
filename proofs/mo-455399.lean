import OMAStatements.S_mo_455399
import Mathlib

open CategoryTheory Simplicial Opposite Limits MonoidalCategory SSet
/-!
# Disproof of MO 455399
-/

namespace OMA.P_mo_455399

open OMA.S_mo_455399

/-! ## Section 1: Evaluation lemmas for `collapseMid` and `outerEdge` -/

lemma natTrans_app_eq {X Y : SSet.{0}} {f g : X ⟶ Y} (h : f = g)
    (n : SimplexCategoryᵒᵖ) (x : X.obj n) : f.app n x = g.app n x := by
  subst h; rfl

lemma stdSimplex_zero_eq {n : SimplexCategoryᵒᵖ} (x y : (Δ[0] : SSet.{0}).obj n) : x = y :=
  stdSimplex.objEquiv.injective <|
    SimplexCategory.Hom.ext _ _ <|
      OrderHom.ext _ _ <| funext fun _ => Subsingleton.elim (α := Fin 1) _ _

lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

lemma joinEnd_obj_len (n : SimplexCategory) : (joinEnd.obj n).len = n.len + 2 := by
  dsimp [joinEnd, AugmentedSimplexCategory.tensorObjOf]
  omega

lemma collapseMid_apply_zero (n : SimplexCategory) :
    (collapseMid n).toOrderHom ⟨0, by rw [joinEnd_obj_len]; omega⟩ = (0 : Fin 3) := by
  dsimp [collapseMid, collapseMidAux, WithInitial.down, MonoidalCategoryStruct.whiskerRight,
    MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.tensorObj,
    AugmentedSimplexCategory.tensorHom, AugmentedSimplexCategory.tensorHomOf,
    AugmentedSimplexCategory.tensorObj, AugmentedSimplexCategory.tensorObjOf,
    WithInitial.incl, SimplexCategory.const]
  simp only [Category.comp_id]
  ext
  erw [SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
  simp only [SimplexCategory.id_toOrderHom]
  erw [SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
  simp only [Fin.val_zero, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.eqToHom_toOrderHom]
  erw [OrderHom.coe_mk]
  simp [Fin.addCases]
  split_ifs with h0
  · ext; simp
  · exfalso; apply h0; rfl

lemma collapseMid_apply_mid (n : SimplexCategory) (k : Fin ((joinEnd.obj n).len + 1))
    (hk0 : 0 < k.val) (hkl : k.val < n.len + 2) :
    (collapseMid n).toOrderHom k = (1 : Fin 3) := by
  dsimp [collapseMid, collapseMidAux, WithInitial.down, MonoidalCategoryStruct.whiskerRight,
    MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.tensorObj,
    AugmentedSimplexCategory.tensorHom, AugmentedSimplexCategory.tensorHomOf,
    AugmentedSimplexCategory.tensorObj, AugmentedSimplexCategory.tensorObjOf,
    WithInitial.incl, SimplexCategory.const]
  simp only [Category.comp_id]
  ext
  erw [SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
  simp only [SimplexCategory.id_toOrderHom]
  erw [SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
  simp only [OrderHom.comp_coe, Function.comp_apply, SimplexCategory.eqToHom_toOrderHom]
  erw [OrderHom.coe_mk]
  simp [Fin.addCases]
  have hle : k.val ≤ n.len + 1 := by omega
  rw [dif_pos hle]
  split_ifs with h0
  · exfalso; have := congrArg Fin.val h0; change k.val = 0 at this; omega
  · rfl

lemma collapseMid_apply_last (n : SimplexCategory) :
    (collapseMid n).toOrderHom ⟨n.len + 2, by rw [joinEnd_obj_len]; omega⟩ = (2 : Fin 3) := by
  dsimp [collapseMid, collapseMidAux, WithInitial.down, MonoidalCategoryStruct.whiskerRight,
    MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.tensorObj,
    AugmentedSimplexCategory.tensorHom, AugmentedSimplexCategory.tensorHomOf,
    AugmentedSimplexCategory.tensorObj, AugmentedSimplexCategory.tensorObjOf,
    WithInitial.incl, SimplexCategory.const]
  simp only [Category.comp_id]
  ext
  erw [SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
  simp [Fin.addCases]

lemma outerEdge_apply_zero (n : SimplexCategory) :
    ((outerEdge n).toOrderHom (0 : Fin 2)).val = 0 := by
  dsimp [outerEdge, outerEdgeAux, WithInitial.down, MonoidalCategoryStruct.whiskerRight,
    MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.tensorObj,
    AugmentedSimplexCategory.tensorHom, AugmentedSimplexCategory.tensorHomOf,
    AugmentedSimplexCategory.tensorObj, AugmentedSimplexCategory.tensorObjOf]
  simp only [Category.comp_id]
  erw [SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
  erw [Category.id_comp]
  simp [SimplexCategory.comp_toOrderHom, SimplexCategory.eqToHom_toOrderHom, Fin.addCases]

lemma outerEdge_apply_one (n : SimplexCategory) :
    ((outerEdge n).toOrderHom (1 : Fin 2)).val = n.len + 2 := by
  dsimp [outerEdge, outerEdgeAux, WithInitial.down, MonoidalCategoryStruct.whiskerRight,
    MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.tensorObj,
    AugmentedSimplexCategory.tensorHom, AugmentedSimplexCategory.tensorHomOf,
    AugmentedSimplexCategory.tensorObj, AugmentedSimplexCategory.tensorObjOf]
  simp only [Category.comp_id]
  erw [SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]
  simp [Fin.addCases]

/-! ## Section 2: Poset nerves, `mkHomNerve`, isofibrations, and discrete opfibrations -/

lemma nerve_preorder_ext {P : Type} [Preorder P] {n : ℕ}
    {σ₁ σ₂ : ComposableArrows P n} (h : ∀ i : Fin (n + 1), σ₁.obj i = σ₂.obj i) :
    σ₁ = σ₂ := by
  refine CategoryTheory.Functor.ext h ?_
  intro i j f
  apply Subsingleton.elim

lemma nerve_map_obj {P : Type} [Preorder P] {m n : SimplexCategory}
    (g : m ⟶ n) (σ : (nerve P).obj (op n)) (i : Fin (m.len + 1)) :
    ((nerve P).map g.op σ).obj i = σ.obj (g.toOrderHom i) := rfl

lemma nerveMap_app_obj {P Q : Type} [Preorder P] [Preorder Q]
    (f : P →o Q) {n : SimplexCategory} (σ : (nerve P).obj (op n)) (i : Fin (n.len + 1)) :
    ((nerveMap f.monotone.functor).app (op n) σ).obj i = f (σ.obj i) := rfl

lemma hom_nerve_preorder_ext {X : SSet.{0}} {P : Type} [Preorder P]
    {α β : X ⟶ nerve P}
    (h : ∀ x : X _⦋0⦌, (α.app (op ⦋0⦌) x).obj (0 : Fin 1) = (β.app (op ⦋0⦌) x).obj (0 : Fin 1)) :
    α = β := by
  apply SSet.hom_ext
  rintro ⟨m⟩
  apply TypeCat.Hom.ext
  apply TypeCat.Fun.ext
  funext s
  change (α.app (op m) s : ComposableArrows P m.len) =
    (β.app (op m) s : ComposableArrows P m.len)
  refine nerve_preorder_ext (P := P) fun i => ?_
  have hα := congrArg (fun τ : ComposableArrows P 0 => τ.obj (0 : Fin 1))
    (ConcreteCategory.congr_hom (α.naturality (SimplexCategory.const ⦋0⦌ m i).op) s)
  have hβ := congrArg (fun τ : ComposableArrows P 0 => τ.obj (0 : Fin 1))
    (ConcreteCategory.congr_hom (β.naturality (SimplexCategory.const ⦋0⦌ m i).op) s)
  simp only [types_comp_apply, nerve_map_obj] at hα hβ
  have hi : (SimplexCategory.const ⦋0⦌ m i).toOrderHom (0 : Fin 1) = i := rfl
  rw [hi] at hα hβ
  rw [← hα, ← hβ, h]

/-- Build a morphism `X ⟶ nerve P` into the nerve of a preorder from a map on 0-simplices
that sends every 1-simplex to a `≤`-pair. -/
def mkHomNerve {X : SSet.{0}} {P : Type} [Preorder P]
    (φ : X _⦋0⦌ → P)
    (hφ : ∀ e : X _⦋1⦌,
      φ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e) ≤
        φ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e)) :
    X ⟶ nerve P where
  app n := TypeCat.ofHom fun s =>
    ({ toFun := fun i => φ (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op s)
       monotone' := fun i j hij => by
         let g : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkHom
           { toFun := fun t => if t = 0 then i else j
             monotone' := fun a b hab => by
               fin_cases a <;> fin_cases b <;> simp [hij] at hab ⊢ }
         have h0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) ≫ g =
             SimplexCategory.const ⦋0⦌ n.unop i := by
           ext t; fin_cases t; rfl
         have h1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) ≫ g =
             SimplexCategory.const ⦋0⦌ n.unop j := by
           ext t; fin_cases t; rfl
         have h := hφ (X.map g.op s)
         have h0' : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op (X.map g.op s) =
             X.map (SimplexCategory.const ⦋0⦌ n.unop i).op s := by
           rw [← types_comp_apply (X.map g.op), ← X.map_comp, ← op_comp, h0]
         have h1' : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op (X.map g.op s) =
             X.map (SimplexCategory.const ⦋0⦌ n.unop j).op s := by
           rw [← types_comp_apply (X.map g.op), ← X.map_comp, ← op_comp, h1]
         rw [h0', h1'] at h
         exact h } : Fin (n.unop.len + 1) →o P).monotone.functor
  naturality m n f := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext s
    refine nerve_preorder_ext (P := P) fun i => ?_
    change φ (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op (X.map f s)) =
      φ (X.map (SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom i)).op s)
    have hc : SimplexCategory.const ⦋0⦌ n.unop i ≫ f.unop =
        SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom i) := by
      ext t; fin_cases t; rfl
    have hf : f ≫ (SimplexCategory.const ⦋0⦌ n.unop i).op =
        (SimplexCategory.const ⦋0⦌ n.unop i ≫ f.unop).op := rfl
    rw [← types_comp_apply (X.map f), ← X.map_comp, hf, hc]

lemma mkHomNerve_app_zero {X : SSet.{0}} {P : Type} [Preorder P]
    (φ : X _⦋0⦌ → P)
    (hφ : ∀ e : X _⦋1⦌,
      φ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e) ≤
        φ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e))
    (x : X _⦋0⦌) :
    ((mkHomNerve φ hφ).app (op ⦋0⦌) x).obj (0 : Fin 1) = φ x := by
  change φ (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1)).op x) = φ x
  have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
    ext t; fin_cases t; rfl
  rw [hc, op_id, X.map_id]
  rfl

/-- Every monotone map between posets induces an isofibration on nerves. -/
lemma poset_isIsofibration {P Q : Type} [PartialOrder P] [PartialOrder Q] (f : P →o Q) :
    IsIsofibration (nerveMap f.monotone.functor) := by
  constructor
  · rw [innerFibration_iff]
    intro _ _ _ h
    obtain @⟨n, i, h0, hn⟩ := h
    refine ⟨fun {top bot} sq => ?_⟩
    have hv_mem : ∀ k : Fin (n + 3),
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k)) ∈
          (Λ[n + 2, i] : Δ[n + 2].Subcomplex).obj (op ⦋0⦌) := by
      intro k
      rw [horn_obj_zero]
      trivial
    let v : Fin (n + 3) → P := fun k =>
      (top.app (op ⦋0⦌) ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k),
        hv_mem k⟩).obj (0 : Fin 1)
    have hstep : ∀ k : ℕ, (hk : k + 1 < n + 3) → v ⟨k, by omega⟩ ≤ v ⟨k + 1, hk⟩ := by
      intro k hk
      let edge : ⦋1⦌ ⟶ ⦋n + 2⦌ := SimplexCategory.mkHom
        { toFun := fun t => if t = 0 then ⟨k, by omega⟩ else ⟨k + 1, hk⟩
          monotone' := fun a b hab => by
            fin_cases a <;> fin_cases b <;> simp at hab ⊢ }
      have hedge_mem : stdSimplex.objEquiv.symm edge ∈
          (Λ[n + 2, i] : Δ[n + 2].Subcomplex).obj (op ⦋1⦌) := by
        rw [mem_horn_iff]
        intro huniv
        have hfull : ∀ j : Fin (n + 3),
            j ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm edge)) ∪ {i} := by
          rw [huniv]; intro j; trivial
        by_cases hk0 : k = 0
        · have hlast := hfull (Fin.last (n + 2))
          rcases hlast with ⟨t, ht⟩ | hEq
          · have htv : (edge.toOrderHom t).val = n + 2 := congrArg Fin.val ht
            fin_cases t <;>
              (simp [edge, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom,
                SimplexCategory.Hom.mk, hk0] at htv; try omega)
          · exact (ne_of_lt hn) hEq.symm
        · have hzero := hfull (0 : Fin (n + 3))
          rcases hzero with ⟨t, ht⟩ | hEq
          · have htv : (edge.toOrderHom t).val = 0 := congrArg Fin.val ht
            fin_cases t <;>
              (dsimp [edge, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom,
                SimplexCategory.Hom.mk] at htv; erw [OrderHom.coe_mk] at htv;
               simp at htv; try omega)
          · exact (ne_of_gt h0) hEq.symm
      let τ : ComposableArrows P 1 := top.app (op ⦋1⦌) ⟨stdSimplex.objEquiv.symm edge, hedge_mem⟩
      have h0e : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) ≫ edge =
          SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ ⟨k, by change k < n + 3; omega⟩ := by
        ext t; fin_cases t; rfl
      have h1e : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) ≫ edge =
          SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ ⟨k + 1, hk⟩ := by
        ext t; fin_cases t; rfl
      have hv0 : τ.obj (0 : Fin 2) = v ⟨k, by omega⟩ := by
        have hnat := congrArg (fun s : ComposableArrows P 0 => s.obj (0 : Fin 1))
          (ConcreteCategory.congr_hom
            (top.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op)
            ⟨stdSimplex.objEquiv.symm edge, hedge_mem⟩)
        change (top.app (op ⦋0⦌)
            ((Λ[n + 2, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op
              ⟨stdSimplex.objEquiv.symm edge, hedge_mem⟩)).obj (0 : Fin 1) =
          ((nerve P).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op τ).obj (0 : Fin 1) at hnat
        have hsub : (Λ[n + 2, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op
            ⟨stdSimplex.objEquiv.symm edge, hedge_mem⟩ =
            ⟨stdSimplex.objEquiv.symm
              (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ ⟨k, by change k < n + 3; omega⟩),
              hv_mem ⟨k, by omega⟩⟩ := by
          apply Subtype.ext
          change Δ[n + 2].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op
              (stdSimplex.objEquiv.symm edge) = _
          rw [stdSimplex.map_objEquiv_symm]
          exact congrArg stdSimplex.objEquiv.symm h0e
        rw [hsub, nerve_map_obj] at hnat
        exact hnat.symm
      have hv1 : τ.obj (1 : Fin 2) = v ⟨k + 1, hk⟩ := by
        have hnat := congrArg (fun s : ComposableArrows P 0 => s.obj (0 : Fin 1))
          (ConcreteCategory.congr_hom
            (top.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op)
            ⟨stdSimplex.objEquiv.symm edge, hedge_mem⟩)
        change (top.app (op ⦋0⦌)
            ((Λ[n + 2, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op
              ⟨stdSimplex.objEquiv.symm edge, hedge_mem⟩)).obj (0 : Fin 1) =
          ((nerve P).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op τ).obj (0 : Fin 1) at hnat
        have hsub : (Λ[n + 2, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op
            ⟨stdSimplex.objEquiv.symm edge, hedge_mem⟩ =
            ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ ⟨k + 1, hk⟩),
              hv_mem ⟨k + 1, hk⟩⟩ := by
          apply Subtype.ext
          change Δ[n + 2].map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op
              (stdSimplex.objEquiv.symm edge) = _
          rw [stdSimplex.map_objEquiv_symm]
          exact congrArg stdSimplex.objEquiv.symm h1e
        rw [hsub, nerve_map_obj] at hnat
        exact hnat.symm
      rw [← hv0, ← hv1]
      exact leOfHom (τ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    have hv_mono : Monotone v := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
      have haux : ∀ d (k : ℕ) (hk : k + d < n + 3),
          v ⟨k, by omega⟩ ≤ v ⟨k + d, hk⟩ := by
        intro d
        induction d with
        | zero => intro k hk; exact le_rfl
        | succ d ih =>
          intro k hk
          exact (ih k (by omega)).trans (hstep (k + d) (by omega))
      have hb : b = ⟨a.val + d, by omega⟩ := Fin.ext hd
      rw [hb]
      exact haux d a.val (by omega)
    let liftHom : Δ[n + 2] ⟶ nerve P := SSet.yonedaEquiv.symm hv_mono.functor
    refine ⟨⟨liftHom, ?_, ?_⟩⟩
    · refine hom_nerve_preorder_ext fun x => ?_
      obtain ⟨k, hk⟩ : ∃ k : Fin (n + 3),
          x = ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k), hv_mem k⟩ := by
        refine ⟨(stdSimplex.objEquiv x.1).toOrderHom (0 : Fin 1), Subtype.ext ?_⟩
        apply stdSimplex.objEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext t; fin_cases t; rfl
      subst hk
      have h1 : (Λ[n + 2, i].ι ≫ liftHom).app (op ⦋0⦌)
          ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k), hv_mem k⟩ =
          (nerve P).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k).op hv_mono.functor := by
        change liftHom.app (op ⦋0⦌)
          (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k)) = _
        exact SSet.yonedaEquiv_symm_app_objEquiv_symm (X := nerve P) (n := ⦋n + 2⦌)
          hv_mono.functor _
      rw [h1]
      rfl
    · refine hom_nerve_preorder_ext fun x => ?_
      obtain ⟨k, rfl⟩ : ∃ k : Fin (n + 3),
          x = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k) := by
        refine ⟨(stdSimplex.objEquiv x).toOrderHom (0 : Fin 1), ?_⟩
        apply stdSimplex.objEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext t; fin_cases t; rfl
      have hsq := congrArg (fun s : ComposableArrows Q 0 => s.obj (0 : Fin 1))
        (ConcreteCategory.congr_hom
          (congrArg (fun g : (Λ[n + 2, i] : SSet.{0}) ⟶ nerve Q => g.app (op ⦋0⦌)) sq.w)
          ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k), hv_mem k⟩)
      have hL : ((liftHom ≫ nerveMap f.monotone.functor).app (op ⦋0⦌)
          (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k))).obj (0 : Fin 1) =
          f (v k) := by
        have h1 : liftHom.app (op ⦋0⦌)
            (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k)) =
            (nerve P).map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ k).op hv_mono.functor :=
          SSet.yonedaEquiv_symm_app_objEquiv_symm (X := nerve P) (n := ⦋n + 2⦌)
            hv_mono.functor _
        change ((nerveMap f.monotone.functor).app (op ⦋0⦌) (liftHom.app (op ⦋0⦌) _)).obj 0 = _
        rw [h1]
        rfl
      rw [hL]
      exact hsq
  · refine ⟨fun {top bot} sq => ?_⟩
    let x₀ : P := (top.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).obj (0 : Fin 1)
    let liftHom : nerve TwoIso ⟶ nerve P :=
      nerveMap ((CategoryTheory.Functor.const TwoIso).obj x₀)
    have hbot0 : (bot.app (op ⦋0⦌) (ComposableArrows.mk₀ TwoIso.zero)).obj (0 : Fin 1) =
        f x₀ := by
      have hsq := congrArg (fun s : ComposableArrows Q 0 => s.obj (0 : Fin 1))
        (ConcreteCategory.congr_hom
          (congrArg (fun g : (Δ[0] : SSet.{0}) ⟶ nerve Q => g.app (op ⦋0⦌)) sq.w)
          (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
      have hw : walkingIsoZero.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
          ComposableArrows.mk₀ TwoIso.zero := by
        have h := SSet.yonedaEquiv_symm_app_objEquiv_symm (X := nerve TwoIso) (n := ⦋0⦌)
          (ComposableArrows.mk₀ TwoIso.zero) (𝟙 ⦋0⦌)
        rw [op_id, (nerve TwoIso).map_id] at h
        exact h
      simp only [NatTrans.comp_app, types_comp_apply, hw, nerveMap_app_obj] at hsq
      exact hsq.symm
    have hbot1 : (bot.app (op ⦋0⦌) (ComposableArrows.mk₀ TwoIso.one)).obj (0 : Fin 1) =
        f x₀ := by
      let e01 : ComposableArrows TwoIso 1 :=
        ComposableArrows.mk₁ (X₀ := TwoIso.zero) (X₁ := TwoIso.one) PUnit.unit
      let e10 : ComposableArrows TwoIso 1 :=
        ComposableArrows.mk₁ (X₀ := TwoIso.one) (X₁ := TwoIso.zero) PUnit.unit
      have hle01 :
          (bot.app (op ⦋0⦌) (ComposableArrows.mk₀ TwoIso.zero)).obj (0 : Fin 1) ≤
          (bot.app (op ⦋0⦌) (ComposableArrows.mk₀ TwoIso.one)).obj (0 : Fin 1) := by
        have h0 := congrArg (fun s : ComposableArrows Q 0 => s.obj (0 : Fin 1))
          (ConcreteCategory.congr_hom
            (bot.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op) e01)
        have h1 := congrArg (fun s : ComposableArrows Q 0 => s.obj (0 : Fin 1))
          (ConcreteCategory.congr_hom
            (bot.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op) e01)
        change (bot.app (op ⦋0⦌)
            ((nerve TwoIso).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e01)).obj 0 =
          (bot.app (op ⦋1⦌) e01).obj 0 at h0
        change (bot.app (op ⦋0⦌)
            ((nerve TwoIso).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e01)).obj 0 =
          (bot.app (op ⦋1⦌) e01).obj 1 at h1
        have he0 : (nerve TwoIso).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e01 =
            ComposableArrows.mk₀ TwoIso.zero := ComposableArrows.ext₀ rfl
        have he1 : (nerve TwoIso).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e01 =
            ComposableArrows.mk₀ TwoIso.one := ComposableArrows.ext₀ rfl
        rw [he0] at h0; rw [he1] at h1
        rw [h0, h1]
        exact leOfHom ((bot.app (op ⦋1⦌) e01).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
      have hle10 :
          (bot.app (op ⦋0⦌) (ComposableArrows.mk₀ TwoIso.one)).obj (0 : Fin 1) ≤
          (bot.app (op ⦋0⦌) (ComposableArrows.mk₀ TwoIso.zero)).obj (0 : Fin 1) := by
        have h0 := congrArg (fun s : ComposableArrows Q 0 => s.obj (0 : Fin 1))
          (ConcreteCategory.congr_hom
            (bot.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op) e10)
        have h1 := congrArg (fun s : ComposableArrows Q 0 => s.obj (0 : Fin 1))
          (ConcreteCategory.congr_hom
            (bot.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op) e10)
        change (bot.app (op ⦋0⦌)
            ((nerve TwoIso).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e10)).obj 0 =
          (bot.app (op ⦋1⦌) e10).obj 0 at h0
        change (bot.app (op ⦋0⦌)
            ((nerve TwoIso).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e10)).obj 0 =
          (bot.app (op ⦋1⦌) e10).obj 1 at h1
        have he0 : (nerve TwoIso).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e10 =
            ComposableArrows.mk₀ TwoIso.one := ComposableArrows.ext₀ rfl
        have he1 : (nerve TwoIso).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e10 =
            ComposableArrows.mk₀ TwoIso.zero := ComposableArrows.ext₀ rfl
        rw [he0] at h0; rw [he1] at h1
        rw [h0, h1]
        exact leOfHom ((bot.app (op ⦋1⦌) e10).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
      exact (le_antisymm hle10 hle01).trans hbot0
    refine ⟨⟨liftHom, ?_, ?_⟩⟩
    · refine hom_nerve_preorder_ext fun x => ?_
      have hx : x = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := stdSimplex_zero_eq _ _
      subst hx
      have hw : walkingIsoZero.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
          ComposableArrows.mk₀ TwoIso.zero := by
        have h := SSet.yonedaEquiv_symm_app_objEquiv_symm (X := nerve TwoIso) (n := ⦋0⦌)
          (ComposableArrows.mk₀ TwoIso.zero) (𝟙 ⦋0⦌)
        rw [op_id, (nerve TwoIso).map_id] at h
        exact h
      change (liftHom.app (op ⦋0⦌) (walkingIsoZero.app (op ⦋0⦌) _)).obj 0 = x₀
      rw [hw]
      rfl
    · refine hom_nerve_preorder_ext fun x => ?_
      have hx : x = ComposableArrows.mk₀ (x.obj (0 : Fin 1)) := ComposableArrows.ext₀ rfl
      rw [hx]
      cases hobj : x.obj (0 : Fin 1) with
      | zero => exact hbot0.symm
      | one => exact hbot1.symm

/-- A discrete opfibration of posets induces an exponentiable fibration on nerves: every
factorization simplicial set is isomorphic to `Δ[0]`, hence has a unique-point (contractible)
geometric realization. -/
lemma discreteOpfib_isExponentiable {P Q : Type} [PartialOrder P] [PartialOrder Q] (f : P →o Q)
    (hfib : ∀ (x : P) (y : Q), f x ≤ y → ∃! z : P, x ≤ z ∧ f z = y) :
    IsExponentiableFibration (nerveMap f.monotone.functor) := by
  refine ⟨poset_isIsofibration f, fun σ e he => ?_⟩
  have he0 : f (e.obj (0 : Fin 2)) = σ.obj (0 : Fin 3) := by
    have := congrArg (fun τ : ComposableArrows Q 1 => τ.obj (0 : Fin 2)) he
    have hδ0 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Fin 2) = 0 := by decide
    simpa [nerveMap_app_obj, nerve_map_obj, hδ0] using this
  have he1 : f (e.obj (1 : Fin 2)) = σ.obj (2 : Fin 3) := by
    have := congrArg (fun τ : ComposableArrows Q 1 => τ.obj (1 : Fin 2)) he
    have hδ1 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom (1 : Fin 2) = 2 := by decide
    simpa [nerveMap_app_obj, nerve_map_obj, hδ1] using this
  have hσ01 : σ.obj (0 : Fin 3) ≤ σ.obj (1 : Fin 3) :=
    leOfHom (σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)))
  have hσ12 : σ.obj (1 : Fin 3) ≤ σ.obj (2 : Fin 3) :=
    leOfHom (σ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  have he01 : e.obj (0 : Fin 2) ≤ e.obj (1 : Fin 2) :=
    leOfHom (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  obtain ⟨z, ⟨hz0, hfz⟩, hz_uniq⟩ := hfib (e.obj (0 : Fin 2)) (σ.obj (1 : Fin 3)) (he0 ▸ hσ01)
  have hz1 : z ≤ e.obj (1 : Fin 2) := by
    obtain ⟨w, ⟨hzw, hfw⟩, _⟩ := hfib z (σ.obj (2 : Fin 3)) (hfz ▸ hσ12)
    obtain ⟨_, _, hw_uniq⟩ := hfib (e.obj (0 : Fin 2)) (σ.obj (2 : Fin 3))
      (he0 ▸ (hσ01.trans hσ12))
    have hwe : w = e.obj (1 : Fin 2) :=
      (hw_uniq w ⟨hz0.trans hzw, hfw⟩).trans (hw_uniq (e.obj (1 : Fin 2)) ⟨he01, he1⟩).symm
    exact hwe ▸ hzw
  have huniq : ∀ n : SimplexCategoryᵒᵖ,
      Unique ((FactSimp (nerveMap f.monotone.functor) σ e).obj n) := by
    rintro ⟨m⟩
    let v : Fin ((joinEnd.obj m).len + 1) →o P :=
      { toFun := fun k =>
          if k.val = 0 then e.obj (0 : Fin 2)
          else if k.val = m.len + 2 then e.obj (1 : Fin 2)
          else z
        monotone' := fun a b hab => by
          have hlen := joinEnd_obj_len m
          have ha : a.val ≤ m.len + 2 := by have := a.isLt; omega
          have hb : b.val ≤ m.len + 2 := by have := b.isLt; omega
          have hab' : a.val ≤ b.val := Fin.le_def.mp hab
          dsimp only
          split_ifs with h1 h2 h3 h4 h5 h6
          · exact le_rfl
          · exact he01
          · exact hz0
          · omega
          · exact le_rfl
          · omega
          · omega
          · exact hz1
          · exact le_rfl }
    let vσ : (nerve P).obj (op (joinEnd.obj m)) := v.monotone.functor
    let τ₀ : (FactSimp (nerveMap f.monotone.functor) σ e).obj (op m) :=
      ⟨vσ,
        by
          change (nerveMap f.monotone.functor).app (op (joinEnd.obj m)) vσ =
            (nerve Q).map (collapseMid m).op σ
          refine nerve_preorder_ext (P := Q) (n := (joinEnd.obj m).len) fun k => ?_
          rw [nerveMap_app_obj, nerve_map_obj]
          have hlen := joinEnd_obj_len m
          have hk : k.val ≤ m.len + 2 := by have := k.isLt; omega
          by_cases hk0 : k.val = 0
          · have hkEq : k = ⟨0, by rw [joinEnd_obj_len]; omega⟩ := Fin.ext hk0
            rw [hkEq, collapseMid_apply_zero]
            simp [vσ, v, he0]
          · by_cases hkl : k.val = m.len + 2
            · have hkEq : k = ⟨m.len + 2, by rw [joinEnd_obj_len]; omega⟩ := Fin.ext hkl
              rw [hkEq, collapseMid_apply_last]
              simp [vσ, v, he1]
            · have hk0' : k ≠ 0 := fun h => hk0 (congrArg Fin.val h)
              simp [vσ, v, hk0', hkl, collapseMid_apply_mid m k (by omega) (by omega), hfz],
        by
          change (nerve P).map (outerEdge m).op vσ = e
          refine nerve_preorder_ext (P := P) (n := 1) fun j => ?_
          rw [nerve_map_obj]
          fin_cases j
          · dsimp [vσ, v]
            erw [OrderHom.coe_mk]
            rw [outerEdge_apply_zero m]
            rfl
          · dsimp [vσ, v]
            erw [OrderHom.coe_mk]
            rw [outerEdge_apply_one m]
            simp⟩
    refine ⟨⟨τ₀⟩, fun τ => Subtype.ext ?_⟩
    let τ1 : ComposableArrows P (joinEnd.obj m).len := τ.1
    change τ1 = (τ₀.1 : ComposableArrows P (joinEnd.obj m).len)
    refine nerve_preorder_ext (P := P) (n := (joinEnd.obj m).len) fun k => ?_
    have hτ0 : τ1.obj ⟨0, by rw [joinEnd_obj_len]; omega⟩ = e.obj (0 : Fin 2) := by
      have h := congrArg (fun s : ComposableArrows P 1 => s.obj (0 : Fin 2)) τ.2.2
      rw [nerve_map_obj] at h
      have hidx : (outerEdge m).toOrderHom (0 : Fin 2) = ⟨0, by rw [joinEnd_obj_len]; omega⟩ :=
        Fin.ext (outerEdge_apply_zero m)
      rw [hidx] at h
      exact h
    have hτl : τ1.obj ⟨m.len + 2, by rw [joinEnd_obj_len]; omega⟩ = e.obj (1 : Fin 2) := by
      have h := congrArg (fun s : ComposableArrows P 1 => s.obj (1 : Fin 2)) τ.2.2
      rw [nerve_map_obj] at h
      have hidx : (outerEdge m).toOrderHom (1 : Fin 2) =
          ⟨m.len + 2, by rw [joinEnd_obj_len]; omega⟩ :=
        Fin.ext (outerEdge_apply_one m)
      rw [hidx] at h
      exact h
    have hlen := joinEnd_obj_len m
    have hk : k.val ≤ m.len + 2 := by have := k.isLt; omega
    by_cases hk0 : k.val = 0
    · have hkEq : k = ⟨0, by rw [joinEnd_obj_len]; omega⟩ := Fin.ext hk0
      rw [hkEq]
      simpa [τ₀, vσ, v] using hτ0
    · by_cases hkl : k.val = m.len + 2
      · have hkEq : k = ⟨m.len + 2, by rw [joinEnd_obj_len]; omega⟩ := Fin.ext hkl
        rw [hkEq]
        simpa [τ₀, vσ, v] using hτl
      · have hle : e.obj (0 : Fin 2) ≤ τ1.obj k := by
          rw [← hτ0]
          exact leOfHom (τ1.map (homOfLE (Fin.le_def.mpr (Nat.zero_le _))))
        have hfk : f (τ1.obj k) = σ.obj (1 : Fin 3) := by
          have h := congrArg (fun s : ComposableArrows Q (joinEnd.obj m).len => s.obj k) τ.2.1
          rw [nerveMap_app_obj, nerve_map_obj,
            collapseMid_apply_mid m k (by omega) (by omega)] at h
          exact h
        have hEqz : τ1.obj k = z := hz_uniq (τ1.obj k) ⟨hle, hfk⟩
        have hk0' : k ≠ 0 := fun h => hk0 (congrArg Fin.val h)
        simpa [τ₀, vσ, v, hk0, hk0', hkl] using hEqz
  have hzero : ∀ n : SimplexCategoryᵒᵖ, Unique ((Δ[0] : SSet.{0}).obj n) := fun n =>
    ⟨⟨stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)⟩,
      fun x => stdSimplex_zero_eq _ _⟩
  let iso : FactSimp (nerveMap f.monotone.functor) σ e ≅ (Δ[0] : SSet.{0}) :=
    NatIso.ofComponents
      (fun n => @Equiv.toIso _ _ (@Equiv.ofUnique _ _ (huniq n) (hzero n)))
      (fun {X Y} g => by
        ext x
        exact (hzero Y).uniq _ |>.trans ((hzero Y).uniq _).symm)
  let heq : SSet.toTop.obj (FactSimp (nerveMap f.monotone.functor) σ e) ≃ₜ
      SSet.toTop.obj (Δ[0] : SSet.{0}) :=
    TopCat.homeoOfIso (SSet.toTop.mapIso iso)
  have : Unique (SSet.toTop.obj (FactSimp (nerveMap f.monotone.functor) σ e)) := heq.unique
  exact inferInstance

/-! ## Section 3: The 3/4/5-element poset counterexample -/

/-- The 4-element poset `P_C = {0 < a < 2, b < 2}` over `Fin 3`. -/
inductive PC : Type where
  | c0 | ca | cb | c2
  deriving DecidableEq

def pcLe (x y : PC) : Bool :=
  match x, y with
  | .c0, .c0 => true
  | .c0, .ca => true
  | .c0, .c2 => true
  | .ca, .ca => true
  | .ca, .c2 => true
  | .cb, .cb => true
  | .cb, .c2 => true
  | .c2, .c2 => true
  | _, _ => false

instance : PartialOrder PC where
  le x y := pcLe x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

instance : DecidableRel (· ≤ · : PC → PC → Prop) := fun x y =>
  inferInstanceAs (Decidable (pcLe x y = true))

def p₀ : PC →o Fin 3 where
  toFun
    | .c0 => 0
    | .ca => 1
    | .cb => 1
    | .c2 => 2
  monotone' x y := by cases x <;> cases y <;> decide

/-- The 5-element poset `P_E = {0* < a* < 2₁, b* < 2₂}` over `P_C`. -/
inductive PE : Type where
  | e0 | ea | eb | e21 | e22
  deriving DecidableEq

def peLe (x y : PE) : Bool :=
  match x, y with
  | .e0, .e0 => true
  | .e0, .ea => true
  | .e0, .e21 => true
  | .ea, .ea => true
  | .ea, .e21 => true
  | .eb, .eb => true
  | .eb, .e22 => true
  | .e21, .e21 => true
  | .e22, .e22 => true
  | _, _ => false

instance : PartialOrder PE where
  le x y := peLe x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

instance : DecidableRel (· ≤ · : PE → PE → Prop) := fun x y =>
  inferInstanceAs (Decidable (peLe x y = true))

def q₀ : PE →o PC where
  toFun
    | .e0 => .c0
    | .ea => .ca
    | .eb => .cb
    | .e21 => .c2
    | .e22 => .c2
  monotone' x y := by cases x <;> cases y <;> decide

/-- The 4-element pushforward poset `P_R = {r0 < r1, r0 < r21, r22}` over `Fin 3`. -/
inductive PR : Type where
  | r0 | r1 | r21 | r22
  deriving DecidableEq

def prLe (x y : PR) : Bool :=
  match x, y with
  | .r0, .r0 => true
  | .r0, .r1 => true
  | .r0, .r21 => true
  | .r1, .r1 => true
  | .r21, .r21 => true
  | .r22, .r22 => true
  | _, _ => false

instance : PartialOrder PR where
  le x y := prLe x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

instance : DecidableRel (· ≤ · : PR → PR → Prop) := fun x y =>
  inferInstanceAs (Decidable (prLe x y = true))

def r₀ : PR →o Fin 3 where
  toFun
    | .r0 => 0
    | .r1 => 1
    | .r21 => 2
    | .r22 => 2
  monotone' x y := by cases x <;> cases y <;> decide

def pSimp : nerve PC ⟶ nerve (Fin 3) := nerveMap p₀.monotone.functor
def qSimp : nerve PE ⟶ nerve PC := nerveMap q₀.monotone.functor
def rSimp : nerve PR ⟶ nerve (Fin 3) := nerveMap r₀.monotone.functor

lemma p₀_discreteOpfib : ∀ (x : PC) (y : Fin 3), p₀ x ≤ y → ∃! z : PC, x ≤ z ∧ p₀ z = y := by
  intro x y hxy
  cases x <;> fin_cases y
  · exact ⟨.c0, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact ⟨.ca, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact ⟨.c2, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact absurd hxy (by decide)
  · exact ⟨.ca, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact ⟨.c2, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact absurd hxy (by decide)
  · exact ⟨.cb, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact ⟨.c2, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact ⟨.c2, ⟨rfl, rfl⟩, fun z ⟨h1, _⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide)⟩

lemma q₀_discreteOpfib : ∀ (x : PE) (y : PC), q₀ x ≤ y → ∃! z : PE, x ≤ z ∧ q₀ z = y := by
  intro x y hxy
  cases x <;> cases y
  · exact ⟨.e0, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact ⟨.ea, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact absurd hxy (by decide)
  · exact ⟨.e21, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact absurd hxy (by decide)
  · exact ⟨.ea, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact absurd hxy (by decide)
  · exact ⟨.e21, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact ⟨.eb, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact ⟨.e22, ⟨rfl, rfl⟩, fun z ⟨h1, h2⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)⟩
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact ⟨.e21, ⟨rfl, rfl⟩, fun z ⟨h1, _⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide)⟩
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact ⟨.e22, ⟨rfl, rfl⟩, fun z ⟨h1, _⟩ => by
      cases z <;> first | rfl | (exfalso; revert h1; decide)⟩

lemma pSimp_isExponentiable : IsExponentiableFibration pSimp :=
  discreteOpfib_isExponentiable p₀ p₀_discreteOpfib

lemma qSimp_isExponentiable : IsExponentiableFibration qSimp :=
  discreteOpfib_isExponentiable q₀ q₀_discreteOpfib

/-! ## Section 4: `rSimp` is the pushforward `p_* q` -/

/-- Lift a 0-simplex `t` of `T.left` and a compatible `c : PC` into `pullback T.hom pSimp`. -/
noncomputable def pbVertex {T : Over (nerve (Fin 3))} (t : T.left _⦋0⦌) (c : PC)
    (h : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) = p₀ c) :
    (Limits.pullback T.hom pSimp) _⦋0⦌ :=
  SSet.yonedaEquiv <|
    Limits.pullback.lift (SSet.yonedaEquiv.symm t)
      ((SSet.yonedaEquiv (X := nerve PC) (n := ⦋0⦌)).symm (ComposableArrows.mk₀ c)) <| by
      refine hom_nerve_preorder_ext fun x => ?_
      have hx : x = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := stdSimplex_zero_eq _ _
      subst hx
      have ht : (SSet.yonedaEquiv.symm t).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = t := by
        have h1 := SSet.yonedaEquiv_symm_app_objEquiv_symm (X := T.left) (n := ⦋0⦌) t (𝟙 ⦋0⦌)
        rw [op_id, T.left.map_id] at h1
        exact h1
      have hc : ((SSet.yonedaEquiv (X := nerve PC) (n := ⦋0⦌)).symm
          (ComposableArrows.mk₀ c)).app (op ⦋0⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = ComposableArrows.mk₀ c := by
        have h1 := SSet.yonedaEquiv_symm_app_objEquiv_symm (X := nerve PC) (n := ⦋0⦌)
          (ComposableArrows.mk₀ c) (𝟙 ⦋0⦌)
        rw [op_id, (nerve PC).map_id] at h1
        exact h1
      change (T.hom.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm t).app (op ⦋0⦌) _)).obj 0 =
        (pSimp.app (op ⦋0⦌)
          (((SSet.yonedaEquiv (X := nerve PC) (n := ⦋0⦌)).symm
            (ComposableArrows.mk₀ c)).app (op ⦋0⦌) _)).obj 0
      rw [ht, hc]
      exact h

lemma pbVertex_fst {T : Over (nerve (Fin 3))} (t : T.left _⦋0⦌) (c : PC)
    (h : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) = p₀ c) :
    (Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌) (pbVertex t c h) = t := by
  dsimp only [pbVertex]
  rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_fst, Equiv.apply_symm_apply]

lemma pbVertex_snd {T : Over (nerve (Fin 3))} (t : T.left _⦋0⦌) (c : PC)
    (h : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) = p₀ c) :
    ((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) (pbVertex t c h)).obj (0 : Fin 1) = c := by
  dsimp only [pbVertex]
  rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_snd]
  erw [Equiv.apply_symm_apply]
  rfl

lemma pbVertex_eq_of_fst_snd {T : Over (nerve (Fin 3))}
    (u : (Limits.pullback T.hom pSimp) _⦋0⦌) :
    u = pbVertex ((Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌) u)
      (((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u).obj (0 : Fin 1)) (by
        have hc := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
          (natTrans_app_eq (Limits.pullback.condition (f := T.hom) (g := pSimp)) (op ⦋0⦌) u)
        exact hc) := by
  apply SSet.yonedaEquiv.symm.injective
  dsimp [pbVertex]
  rw [Equiv.symm_apply_apply]
  apply Limits.pullback.hom_ext
  · rw [Limits.pullback.lift_fst]
    apply SSet.yonedaEquiv.injective
    simp
  · rw [Limits.pullback.lift_snd]
    refine hom_nerve_preorder_ext fun x => ?_
    have hx : x = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := stdSimplex_zero_eq _ _
    subst hx
    have hL : ((SSet.yonedaEquiv.symm u ≫ Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
        (Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u := by
      change (Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌)
        ((SSet.yonedaEquiv.symm u).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = _
      have hu : (SSet.yonedaEquiv.symm u).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = u := by
        have h1 := SSet.yonedaEquiv_symm_app_objEquiv_symm
          (X := Limits.pullback T.hom pSimp) (n := ⦋0⦌) u (𝟙 ⦋0⦌)
        rw [op_id, (Limits.pullback T.hom pSimp).map_id] at h1
        exact h1
      rw [hu]
    have hR : ((SSet.yonedaEquiv (X := nerve PC) (n := ⦋0⦌)).symm
        (ComposableArrows.mk₀ (((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u).obj 0))).app
        (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
        ComposableArrows.mk₀ (((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u).obj 0) := by
      have h1 := SSet.yonedaEquiv_symm_app_objEquiv_symm (X := nerve PC) (n := ⦋0⦌)
        (ComposableArrows.mk₀ (((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u).obj 0)) (𝟙 ⦋0⦌)
      rw [op_id, (nerve PC).map_id] at h1
      exact h1
    rw [hL, hR]
    rfl

/-- Lift a 1-simplex `e` of `T.left` and a compatible `c₁ ≤ c₂` in `PC` into
`pullback T.hom pSimp`. -/
noncomputable def pbEdge {T : Over (nerve (Fin 3))} (e : T.left _⦋1⦌) {c₁ c₂ : PC}
    (hc : c₁ ≤ c₂)
    (h0 : (T.hom.app (op ⦋1⦌) e).obj (0 : Fin 2) = p₀ c₁)
    (h1 : (T.hom.app (op ⦋1⦌) e).obj (1 : Fin 2) = p₀ c₂) :
    (Limits.pullback T.hom pSimp) _⦋1⦌ :=
  SSet.yonedaEquiv <|
    Limits.pullback.lift (SSet.yonedaEquiv.symm e)
      ((SSet.yonedaEquiv (X := nerve PC) (n := ⦋1⦌)).symm
        (ComposableArrows.mk₁ (homOfLE hc))) <| by
      apply SSet.yonedaEquiv.injective
      refine nerve_preorder_ext fun j => ?_
      simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, pSimp, nerveMap_app_obj]
      fin_cases j
      · exact h0
      · exact h1

lemma pbEdge_face0 {T : Over (nerve (Fin 3))} (e : T.left _⦋1⦌) {c₁ c₂ : PC}
    (hc : c₁ ≤ c₂)
    (h0 : (T.hom.app (op ⦋1⦌) e).obj (0 : Fin 2) = p₀ c₁)
    (h1 : (T.hom.app (op ⦋1⦌) e).obj (1 : Fin 2) = p₀ c₂) :
    (Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op
        (pbEdge e hc h0 h1) =
      pbVertex (T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e) c₁ (by
        have hnat := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
          (ConcreteCategory.congr_hom
            (T.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op) e)
        simp only [types_comp_apply, nerve_map_obj] at hnat
        exact hnat.trans h0) := by
  have h := pbVertex_eq_of_fst_snd
    ((Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op
      (pbEdge e hc h0 h1))
  have hfst : (Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌)
      ((Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op
        (pbEdge e hc h0 h1)) =
      T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e := by
    have hnat := ConcreteCategory.congr_hom
      ((Limits.pullback.fst T.hom pSimp).naturality
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op) (pbEdge e hc h0 h1)
    simp only [types_comp_apply] at hnat
    have h1' : (Limits.pullback.fst T.hom pSimp).app (op ⦋1⦌) (pbEdge e hc h0 h1) = e := by
      dsimp only [pbEdge]
      rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_fst, Equiv.apply_symm_apply]
    rw [hnat, h1']
  have hsnd : ((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌)
      ((Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op
        (pbEdge e hc h0 h1))).obj (0 : Fin 1) = c₁ := by
    have hnat := ConcreteCategory.congr_hom
      ((Limits.pullback.snd T.hom pSimp).naturality
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op) (pbEdge e hc h0 h1)
    simp only [types_comp_apply] at hnat
    have h1' : (Limits.pullback.snd T.hom pSimp).app (op ⦋1⦌) (pbEdge e hc h0 h1) =
        ComposableArrows.mk₁ (homOfLE hc) := by
      dsimp only [pbEdge]
      rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_snd]
      erw [Equiv.apply_symm_apply]
    rw [hnat, h1']
    rfl
  rw [h]
  congr 1

lemma pbEdge_face1 {T : Over (nerve (Fin 3))} (e : T.left _⦋1⦌) {c₁ c₂ : PC}
    (hc : c₁ ≤ c₂)
    (h0 : (T.hom.app (op ⦋1⦌) e).obj (0 : Fin 2) = p₀ c₁)
    (h1 : (T.hom.app (op ⦋1⦌) e).obj (1 : Fin 2) = p₀ c₂) :
    (Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op
        (pbEdge e hc h0 h1) =
      pbVertex (T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e) c₂ (by
        have hnat := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
          (ConcreteCategory.congr_hom
            (T.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op) e)
        simp only [types_comp_apply, nerve_map_obj] at hnat
        exact hnat.trans h1) := by
  have h := pbVertex_eq_of_fst_snd
    ((Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op
      (pbEdge e hc h0 h1))
  have hfst : (Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌)
      ((Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op
        (pbEdge e hc h0 h1)) =
      T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e := by
    have hnat := ConcreteCategory.congr_hom
      ((Limits.pullback.fst T.hom pSimp).naturality
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op) (pbEdge e hc h0 h1)
    simp only [types_comp_apply] at hnat
    have h1' : (Limits.pullback.fst T.hom pSimp).app (op ⦋1⦌) (pbEdge e hc h0 h1) = e := by
      dsimp only [pbEdge]
      rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_fst, Equiv.apply_symm_apply]
    rw [hnat, h1']
  have hsnd : ((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌)
      ((Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op
        (pbEdge e hc h0 h1))).obj (0 : Fin 1) = c₂ := by
    have hnat := ConcreteCategory.congr_hom
      ((Limits.pullback.snd T.hom pSimp).naturality
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op) (pbEdge e hc h0 h1)
    simp only [types_comp_apply] at hnat
    have h1' : (Limits.pullback.snd T.hom pSimp).app (op ⦋1⦌) (pbEdge e hc h0 h1) =
        ComposableArrows.mk₁ (homOfLE hc) := by
      dsimp only [pbEdge]
      rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_snd]
      erw [Equiv.apply_symm_apply]
    rw [hnat, h1']
    rfl
  rw [h]
  congr 1

lemma psi_over_q₀ {T : Over (nerve (Fin 3))}
    (Ψ : (Over.pullback pSimp).obj T ⟶ Over.mk qSimp)
    (t : T.left _⦋0⦌) (c : PC)
    (h : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) = p₀ c) :
    q₀ ((Ψ.left.app (op ⦋0⦌) (pbVertex t c h)).obj (0 : Fin 1)) = c := by
  have hw := congrArg (fun τ : ComposableArrows PC 0 => τ.obj (0 : Fin 1))
    (natTrans_app_eq (Over.w Ψ) (op ⦋0⦌) (pbVertex t c h))
  change q₀ ((Ψ.left.app (op ⦋0⦌) (pbVertex t c h)).obj (0 : Fin 1)) =
    ((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) (pbVertex t c h)).obj (0 : Fin 1) at hw
  rw [pbVertex_snd] at hw
  exact hw

lemma psi_mono_edge {T : Over (nerve (Fin 3))}
    (Ψ : (Over.pullback pSimp).obj T ⟶ Over.mk qSimp)
    (e : T.left _⦋1⦌) {c₁ c₂ : PC} (hc : c₁ ≤ c₂)
    (h0 : (T.hom.app (op ⦋1⦌) e).obj (0 : Fin 2) = p₀ c₁)
    (h1 : (T.hom.app (op ⦋1⦌) e).obj (1 : Fin 2) = p₀ c₂)
    (h0' : (T.hom.app (op ⦋0⦌)
      (T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e)).obj (0 : Fin 1) = p₀ c₁)
    (h1' : (T.hom.app (op ⦋0⦌)
      (T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e)).obj (0 : Fin 1) = p₀ c₂) :
    (Ψ.left.app (op ⦋0⦌)
        (pbVertex (T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e) c₁ h0')).obj 0 ≤
      (Ψ.left.app (op ⦋0⦌)
        (pbVertex (T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e) c₂ h1')).obj 0 := by
  let u := pbEdge e hc h0 h1
  have hnat0 := congrArg (fun τ : ComposableArrows PE 0 => τ.obj (0 : Fin 1))
    (ConcreteCategory.congr_hom
      (Ψ.left.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op) u)
  have hnat1 := congrArg (fun τ : ComposableArrows PE 0 => τ.obj (0 : Fin 1))
    (ConcreteCategory.congr_hom
      (Ψ.left.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op) u)
  simp only [types_comp_apply, Over.pullback_obj_left, Over.mk_left, nerve_map_obj] at hnat0 hnat1
  have hf0 : (Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op u =
      pbVertex (T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e) c₁ h0' :=
    pbEdge_face0 e hc h0 h1
  have hf1 : (Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op u =
      pbVertex (T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e) c₂ h1' :=
    pbEdge_face1 e hc h0 h1
  rw [hf0] at hnat0; rw [hf1] at hnat1
  rw [hnat0, hnat1]
  exact leOfHom ((Ψ.left.app (op ⦋1⦌) u).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

/-- Vertex map for the forward pushforward equivalence. -/
noncomputable def pushforwardToVert {T : Over (nerve (Fin 3))}
    (Ψ : (Over.pullback pSimp).obj T ⟶ Over.mk qSimp) (t : T.left _⦋0⦌) : PR :=
  if h0 : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) = (0 : Fin 3) then PR.r0
  else if h1 : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) = (1 : Fin 3) then PR.r1
  else
    have h2 : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) = p₀ PC.c2 := by
      rcases fin3_cases ((T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1)) with h | h | h
      · exact absurd h h0
      · exact absurd h h1
      · exact h
    if (Ψ.left.app (op ⦋0⦌) (pbVertex t PC.c2 h2)).obj (0 : Fin 1) = PE.e21
    then PR.r21 else PR.r22

lemma pushforwardToVert_eq_0 {T : Over (nerve (Fin 3))}
    (Ψ : (Over.pullback pSimp).obj T ⟶ Over.mk qSimp) (t : T.left _⦋0⦌)
    (h : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) = (0 : Fin 3)) :
    pushforwardToVert Ψ t = PR.r0 := by
  simp [pushforwardToVert, h]

lemma pushforwardToVert_eq_1 {T : Over (nerve (Fin 3))}
    (Ψ : (Over.pullback pSimp).obj T ⟶ Over.mk qSimp) (t : T.left _⦋0⦌)
    (h : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) = (1 : Fin 3)) :
    pushforwardToVert Ψ t = PR.r1 := by
  simp [pushforwardToVert, h]

lemma pushforwardToVert_eq_2 {T : Over (nerve (Fin 3))}
    (Ψ : (Over.pullback pSimp).obj T ⟶ Over.mk qSimp) (t : T.left _⦋0⦌)
    (h : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) = (2 : Fin 3)) :
    pushforwardToVert Ψ t =
      if (Ψ.left.app (op ⦋0⦌) (pbVertex t PC.c2 h)).obj (0 : Fin 1) = PE.e21
      then PR.r21 else PR.r22 := by
  have h0 : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) ≠ (0 : Fin 3) := by rw [h]; decide
  have h1 : (T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) ≠ (1 : Fin 3) := by rw [h]; decide
  simp [pushforwardToVert, h0, h1]

/-- Forward map of the pushforward equivalence `Hom(p^* T, q) → Hom(T, r)`. -/
noncomputable def pushforwardTo {T : Over (nerve (Fin 3))}
    (Ψ : (Over.pullback pSimp).obj T ⟶ Over.mk qSimp) :
    T ⟶ Over.mk rSimp := by
  have hφ : ∀ e : T.left _⦋1⦌,
      pushforwardToVert Ψ (T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e) ≤
        pushforwardToVert Ψ (T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e) := by
    intro e
    set t0 := T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e
    set t1 := T.left.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e
    have hnat0 : (T.hom.app (op ⦋0⦌) t0).obj (0 : Fin 1) = (T.hom.app (op ⦋1⦌) e).obj 0 := by
      have h := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
        (ConcreteCategory.congr_hom
          (T.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op) e)
      simp only [types_comp_apply, nerve_map_obj] at h
      exact h
    have hnat1 : (T.hom.app (op ⦋0⦌) t1).obj (0 : Fin 1) = (T.hom.app (op ⦋1⦌) e).obj 1 := by
      have h := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
        (ConcreteCategory.congr_hom
          (T.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op) e)
      simp only [types_comp_apply, nerve_map_obj] at h
      exact h
    have hle : (T.hom.app (op ⦋0⦌) t0).obj 0 ≤ (T.hom.app (op ⦋0⦌) t1).obj 0 := by
      rw [hnat0, hnat1]
      exact leOfHom ((T.hom.app (op ⦋1⦌) e).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    rcases fin3_cases ((T.hom.app (op ⦋0⦌) t0).obj (0 : Fin 1)) with hd0 | hd0 | hd0 <;>
      rcases fin3_cases ((T.hom.app (op ⦋0⦌) t1).obj (0 : Fin 1)) with hd1 | hd1 | hd1
    · rw [pushforwardToVert_eq_0 Ψ t0 hd0, pushforwardToVert_eq_0 Ψ t1 hd1]
    · rw [pushforwardToVert_eq_0 Ψ t0 hd0, pushforwardToVert_eq_1 Ψ t1 hd1]; exact rfl
    · rw [pushforwardToVert_eq_0 Ψ t0 hd0, pushforwardToVert_eq_2 Ψ t1 hd1]
      have hm := psi_mono_edge Ψ e (show PC.c0 ≤ PC.c2 from rfl)
        (hnat0.symm.trans hd0) (hnat1.symm.trans hd1) hd0 hd1
      have hq0 := psi_over_q₀ Ψ t0 PC.c0 hd0
      have hq1 := psi_over_q₀ Ψ t1 PC.c2 hd1
      cases hv0 : (Ψ.left.app (op ⦋0⦌) (pbVertex t0 PC.c0 hd0)).obj 0 <;>
        cases hv1 : (Ψ.left.app (op ⦋0⦌) (pbVertex t1 PC.c2 hd1)).obj 0 <;>
        (rw [hv0] at hq0 hm; rw [hv1] at hq1 hm;
         first
         | exact rfl
         | (exfalso; revert hq0; decide)
         | (exfalso; revert hq1; decide)
         | (exfalso; revert hm; decide))
    · rw [hd0, hd1] at hle; exact absurd hle (by decide)
    · rw [pushforwardToVert_eq_1 Ψ t0 hd0, pushforwardToVert_eq_1 Ψ t1 hd1]
    · have hma := psi_mono_edge Ψ e (show PC.ca ≤ PC.c2 from rfl)
        (hnat0.symm.trans hd0) (hnat1.symm.trans hd1) hd0 hd1
      have hmb := psi_mono_edge Ψ e (show PC.cb ≤ PC.c2 from rfl)
        (hnat0.symm.trans hd0) (hnat1.symm.trans hd1) hd0 hd1
      have hqa := psi_over_q₀ Ψ t0 PC.ca hd0
      have hqb := psi_over_q₀ Ψ t0 PC.cb hd0
      have hq1 := psi_over_q₀ Ψ t1 PC.c2 hd1
      cases hva : (Ψ.left.app (op ⦋0⦌) (pbVertex t0 PC.ca hd0)).obj 0 <;>
        cases hvb : (Ψ.left.app (op ⦋0⦌) (pbVertex t0 PC.cb hd0)).obj 0 <;>
        cases hv1 : (Ψ.left.app (op ⦋0⦌) (pbVertex t1 PC.c2 hd1)).obj 0 <;>
        (rw [hva] at hqa hma; rw [hvb] at hqb hmb; rw [hv1] at hq1 hma hmb;
         first
         | (exfalso; revert hqa; decide)
         | (exfalso; revert hqb; decide)
         | (exfalso; revert hq1; decide)
         | (exfalso; revert hma; decide)
         | (exfalso; revert hmb; decide))
    · rw [hd0, hd1] at hle; exact absurd hle (by decide)
    · rw [hd0, hd1] at hle; exact absurd hle (by decide)
    · rw [pushforwardToVert_eq_2 Ψ t0 hd0, pushforwardToVert_eq_2 Ψ t1 hd1]
      have hm : (Ψ.left.app (op ⦋0⦌) (pbVertex t0 PC.c2 hd0)).obj 0 ≤
          (Ψ.left.app (op ⦋0⦌) (pbVertex t1 PC.c2 hd1)).obj 0 :=
        psi_mono_edge Ψ e (show PC.c2 ≤ PC.c2 from rfl)
          (hnat0.symm.trans hd0) (hnat1.symm.trans hd1) hd0 hd1
      have hq0 := psi_over_q₀ Ψ t0 PC.c2 hd0
      have hq1 := psi_over_q₀ Ψ t1 PC.c2 hd1
      cases hv0 : (Ψ.left.app (op ⦋0⦌) (pbVertex t0 PC.c2 hd0)).obj 0 <;>
        cases hv1 : (Ψ.left.app (op ⦋0⦌) (pbVertex t1 PC.c2 hd1)).obj 0 <;>
        (simp only [hv0] at hq0 hm; simp only [hv1] at hq1 hm;
         first
         | (simp; done)
         | (exfalso; revert hq0; decide)
         | (exfalso; revert hq1; decide)
         | (exfalso; revert hm; decide))
  refine Over.homMk (mkHomNerve (pushforwardToVert Ψ) hφ) ?_
  refine hom_nerve_preorder_ext fun t => ?_
  change r₀ (((mkHomNerve (pushforwardToVert Ψ) hφ).app (op ⦋0⦌) t).obj 0) =
    (T.hom.app (op ⦋0⦌) t).obj 0
  rw [mkHomNerve_app_zero]
  rcases fin3_cases ((T.hom.app (op ⦋0⦌) t).obj (0 : Fin 1)) with hd | hd | hd
  · rw [pushforwardToVert_eq_0 Ψ t hd, hd]; rfl
  · rw [pushforwardToVert_eq_1 Ψ t hd, hd]; rfl
  · rw [pushforwardToVert_eq_2 Ψ t hd, hd]; split_ifs <;> rfl

lemma pushforwardTo_app_zero {T : Over (nerve (Fin 3))}
    (Ψ : (Over.pullback pSimp).obj T ⟶ Over.mk qSimp) (t : T.left _⦋0⦌) :
    ((pushforwardTo Ψ).left.app (op ⦋0⦌) t).obj (0 : Fin 1) = pushforwardToVert Ψ t := by
  dsimp [pushforwardTo]
  simp only [Over.homMk_left]
  rw [mkHomNerve_app_zero]

/-- Backward map of the pushforward equivalence `Hom(T, r) → Hom(p^* T, q)`. -/
noncomputable def pushforwardInv {T : Over (nerve (Fin 3))}
    (Φ : T ⟶ Over.mk rSimp) :
    (Over.pullback pSimp).obj T ⟶ Over.mk qSimp := by
  let φ : (Limits.pullback T.hom pSimp) _⦋0⦌ → PE := fun u =>
    match ((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u).obj (0 : Fin 1) with
    | .c0 => PE.e0
    | .ca => PE.ea
    | .cb => PE.eb
    | .c2 => if (Φ.left.app (op ⦋0⦌)
                  ((Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌) u)).obj (0 : Fin 1) = PR.r21
             then PE.e21 else PE.e22
  have hφ : ∀ e : (Limits.pullback T.hom pSimp) _⦋1⦌,
      φ ((Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e) ≤
        φ ((Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e) := by
    intro e
    set u0 := (Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e
    set u1 := (Limits.pullback T.hom pSimp).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e
    have hc_le :
        ((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u0).obj 0 ≤
        ((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u1).obj 0 := by
      have h0 := congrArg (fun τ : ComposableArrows PC 0 => τ.obj (0 : Fin 1))
        (ConcreteCategory.congr_hom
          ((Limits.pullback.snd T.hom pSimp).naturality
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op) e)
      have h1 := congrArg (fun τ : ComposableArrows PC 0 => τ.obj (0 : Fin 1))
        (ConcreteCategory.congr_hom
          ((Limits.pullback.snd T.hom pSimp).naturality
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op) e)
      simp only [types_comp_apply, nerve_map_obj] at h0 h1
      rw [h0, h1]
      exact leOfHom (((Limits.pullback.snd T.hom pSimp).app (op ⦋1⦌) e).map
        (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    have hr_le :
        (Φ.left.app (op ⦋0⦌) ((Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌) u0)).obj 0 ≤
        (Φ.left.app (op ⦋0⦌) ((Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌) u1)).obj 0 := by
      let g : Limits.pullback T.hom pSimp ⟶ nerve PR := Limits.pullback.fst T.hom pSimp ≫ Φ.left
      have h0 := congrArg (fun τ : ComposableArrows PR 0 => τ.obj (0 : Fin 1))
        (ConcreteCategory.congr_hom
          (g.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op) e)
      have h1 := congrArg (fun τ : ComposableArrows PR 0 => τ.obj (0 : Fin 1))
        (ConcreteCategory.congr_hom
          (g.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op) e)
      simp only [g, NatTrans.comp_app, types_comp_apply, nerve_map_obj] at h0 h1
      rw [h0, h1]
      exact leOfHom ((g.app (op ⦋1⦌) e).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    have hcomp0 :
        r₀ ((Φ.left.app (op ⦋0⦌) ((Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌) u0)).obj 0) =
        p₀ (((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u0).obj 0) := by
      have hw := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
        (natTrans_app_eq (Over.w Φ) (op ⦋0⦌) ((Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌) u0))
      have hpb := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
        (natTrans_app_eq (Limits.pullback.condition (f := T.hom) (g := pSimp)) (op ⦋0⦌) u0)
      exact hw.trans hpb
    have hcomp1 :
        r₀ ((Φ.left.app (op ⦋0⦌) ((Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌) u1)).obj 0) =
        p₀ (((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u1).obj 0) := by
      have hw := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
        (natTrans_app_eq (Over.w Φ) (op ⦋0⦌) ((Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌) u1))
      have hpb := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
        (natTrans_app_eq (Limits.pullback.condition (f := T.hom) (g := pSimp)) (op ⦋0⦌) u1)
      exact hw.trans hpb
    dsimp only [φ]
    generalize hc0 : ((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u0).obj 0 =
      v0 at hc_le hcomp0 ⊢
    generalize hc1 : ((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u1).obj 0 =
      v1 at hc_le hcomp1 ⊢
    generalize hr0 : (Φ.left.app (op ⦋0⦌)
      ((Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌) u0)).obj 0 = rv0 at hr_le hcomp0 ⊢
    generalize hr1 : (Φ.left.app (op ⦋0⦌)
      ((Limits.pullback.fst T.hom pSimp).app (op ⦋0⦌) u1)).obj 0 = rv1 at hr_le hcomp1 ⊢
    cases v0 <;> cases v1 <;> cases rv0 <;> cases rv1 <;>
      first
      | exact rfl
      | (exfalso; revert hc_le; decide)
      | (exfalso; revert hr_le; decide)
      | (exfalso; revert hcomp0; decide)
      | (exfalso; revert hcomp1; decide)
  refine Over.homMk (mkHomNerve φ hφ) ?_
  refine hom_nerve_preorder_ext fun u => ?_
  change q₀ (((mkHomNerve φ hφ).app (op ⦋0⦌) u).obj 0) =
    ((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u).obj 0
  rw [mkHomNerve_app_zero]
  dsimp only [φ]
  cases ((Limits.pullback.snd T.hom pSimp).app (op ⦋0⦌) u).obj 0
  · rfl
  · rfl
  · rfl
  · split_ifs <;> rfl

lemma pbVertex_eq_of_eq {T : Over (nerve (Fin 3))} {t₁ t₂ : T.left _⦋0⦌} {c₁ c₂ : PC}
    {h₁ : (T.hom.app (op ⦋0⦌) t₁).obj (0 : Fin 1) = p₀ c₁}
    {h₂ : (T.hom.app (op ⦋0⦌) t₂).obj (0 : Fin 1) = p₀ c₂}
    (ht : t₁ = t₂) (hc : c₁ = c₂) :
    pbVertex t₁ c₁ h₁ = pbVertex t₂ c₂ h₂ := by
  subst ht; subst hc; rfl

lemma isPushforward_rSimp : IsPushforward pSimp (Over.mk qSimp) (Over.mk rSimp) := by
  refine ⟨NatIso.ofComponents (fun T => ?_) (fun {T₁ T₂} f => ?_)⟩
  · refine @Equiv.toIso _ _
      { toFun := pushforwardTo
        invFun := pushforwardInv
        left_inv := fun Ψ => by
          apply Over.OverMorphism.ext
          refine hom_nerve_preorder_ext (P := PE) fun u => ?_
          dsimp [pushforwardInv, pushforwardTo]
          simp only [Over.homMk_left]
          rw [mkHomNerve_app_zero]
          have hq : q₀ ((Ψ.left.app (op ⦋0⦌) u).obj 0) =
              ((Limits.pullback.snd T.unop.hom pSimp).app (op ⦋0⦌) u).obj 0 :=
            congrArg (fun τ : ComposableArrows PC 0 => τ.obj (0 : Fin 1))
              (natTrans_app_eq (Over.w Ψ) (op ⦋0⦌) u)
          cases hc : ((Limits.pullback.snd T.unop.hom pSimp).app (op ⦋0⦌) u).obj 0
          · rw [hc] at hq
            cases hv : (Ψ.left.app (op ⦋0⦌) u).obj 0 <;>
              (simp only [hv] at hq; first | rfl | (exfalso; revert hq; decide))
          · rw [hc] at hq
            cases hv : (Ψ.left.app (op ⦋0⦌) u).obj 0 <;>
              (simp only [hv] at hq; first | rfl | (exfalso; revert hq; decide))
          · rw [hc] at hq
            cases hv : (Ψ.left.app (op ⦋0⦌) u).obj 0 <;>
              (simp only [hv] at hq; first | rfl | (exfalso; revert hq; decide))
          · rw [hc] at hq
            rw [mkHomNerve_app_zero]
            have ht2 : (T.unop.hom.app (op ⦋0⦌)
                ((Limits.pullback.fst T.unop.hom pSimp).app (op ⦋0⦌) u)).obj 0 = (2 : Fin 3) := by
              have hpb := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
                (natTrans_app_eq
                  (Limits.pullback.condition (f := T.unop.hom) (g := pSimp)) (op ⦋0⦌) u)
              change (T.unop.hom.app (op ⦋0⦌)
                  ((Limits.pullback.fst T.unop.hom pSimp).app (op ⦋0⦌) u)).obj 0 =
                p₀ (((Limits.pullback.snd T.unop.hom pSimp).app (op ⦋0⦌) u).obj 0) at hpb
              rw [hc] at hpb
              exact hpb
            have hEq : pbVertex ((Limits.pullback.fst T.unop.hom pSimp).app (op ⦋0⦌) u)
                PC.c2 ht2 = u :=
              (pbVertex_eq_of_eq rfl hc.symm).trans (pbVertex_eq_of_fst_snd u).symm
            rw [pushforwardToVert_eq_2 Ψ _ ht2, hEq]
            cases hv : (Ψ.left.app (op ⦋0⦌) u).obj 0 <;>
              (simp only [hv] at hq; first | (simp; done) | (exfalso; revert hq; decide))
        right_inv := fun Φ => by
          apply Over.OverMorphism.ext
          refine hom_nerve_preorder_ext (P := PR) fun t => ?_
          rw [pushforwardTo_app_zero]
          have hw := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
            (natTrans_app_eq (Over.w Φ) (op ⦋0⦌) t)
          change r₀ ((Φ.left.app (op ⦋0⦌) t).obj 0) = (T.unop.hom.app (op ⦋0⦌) t).obj 0 at hw
          rcases fin3_cases ((T.unop.hom.app (op ⦋0⦌) t).obj (0 : Fin 1)) with hd | hd | hd
          · rw [pushforwardToVert_eq_0 _ t hd]
            rw [hd] at hw
            cases hr : (Φ.left.app (op ⦋0⦌) t).obj 0 <;>
              (simp only [hr] at hw; first | rfl | (exfalso; revert hw; decide))
          · rw [pushforwardToVert_eq_1 _ t hd]
            rw [hd] at hw
            cases hr : (Φ.left.app (op ⦋0⦌) t).obj 0 <;>
              (simp only [hr] at hw; first | rfl | (exfalso; revert hw; decide))
          · rw [pushforwardToVert_eq_2 _ t hd]
            rw [hd] at hw
            have hd' : (T.unop.hom.app (op ⦋0⦌) t).obj (0 : Fin 1) = p₀ PC.c2 := hd
            have hinv : ((pushforwardInv Φ).left.app (op ⦋0⦌) (pbVertex t PC.c2 hd')).obj 0 =
                if (Φ.left.app (op ⦋0⦌) t).obj 0 = PR.r21 then PE.e21 else PE.e22 := by
              dsimp [pushforwardInv]
              simp only [Over.homMk_left]
              rw [mkHomNerve_app_zero]
              rw [pbVertex_snd, pbVertex_fst]
            erw [hinv]
            cases hr : (Φ.left.app (op ⦋0⦌) t).obj 0 <;>
              (simp only [hr] at hw; first | (simp; done) | (exfalso; revert hw; decide)) }
  · apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext Ψ
    apply Over.OverMorphism.ext
    refine hom_nerve_preorder_ext (P := PR) fun t => ?_
    change ((pushforwardTo ((Over.pullback pSimp).map f.unop ≫ Ψ)).left.app (op ⦋0⦌) t).obj 0 =
      ((pushforwardTo Ψ).left.app (op ⦋0⦌) (f.unop.left.app (op ⦋0⦌) t)).obj 0
    rw [pushforwardTo_app_zero, pushforwardTo_app_zero]
    have hfw : (T₁.unop.hom.app (op ⦋0⦌) (f.unop.left.app (op ⦋0⦌) t)).obj 0 =
        (T₂.unop.hom.app (op ⦋0⦌) t).obj 0 := by
      have h := congrArg (fun τ : ComposableArrows (Fin 3) 0 => τ.obj (0 : Fin 1))
        (natTrans_app_eq (Over.w f.unop) (op ⦋0⦌) t)
      exact h
    rcases fin3_cases ((T₂.unop.hom.app (op ⦋0⦌) t).obj (0 : Fin 1)) with hd2 | hd2 | hd2
    · have hd1 : (T₁.unop.hom.app (op ⦋0⦌) (f.unop.left.app (op ⦋0⦌) t)).obj 0 = 0 :=
        hfw.trans hd2
      rw [pushforwardToVert_eq_0 _ t hd2, pushforwardToVert_eq_0 _ _ hd1]
    · have hd1 : (T₁.unop.hom.app (op ⦋0⦌) (f.unop.left.app (op ⦋0⦌) t)).obj 0 = 1 :=
        hfw.trans hd2
      rw [pushforwardToVert_eq_1 _ t hd2, pushforwardToVert_eq_1 _ _ hd1]
    · have hd1 : (T₁.unop.hom.app (op ⦋0⦌) (f.unop.left.app (op ⦋0⦌) t)).obj 0 = 2 :=
        hfw.trans hd2
      rw [pushforwardToVert_eq_2 _ t hd2, pushforwardToVert_eq_2 _ _ hd1]
      have hpbmap : ((Over.pullback pSimp).map f.unop).left.app (op ⦋0⦌)
          (pbVertex t PC.c2 hd2) =
          pbVertex (f.unop.left.app (op ⦋0⦌) t) PC.c2 hd1 := by
        have h := pbVertex_eq_of_fst_snd
          (((Over.pullback pSimp).map f.unop).left.app (op ⦋0⦌) (pbVertex t PC.c2 hd2))
        have hfst : (Limits.pullback.fst T₁.unop.hom pSimp).app (op ⦋0⦌)
            (((Over.pullback pSimp).map f.unop).left.app (op ⦋0⦌) (pbVertex t PC.c2 hd2)) =
            f.unop.left.app (op ⦋0⦌) t := by
          have hc := natTrans_app_eq
            (Limits.pullback.lift_fst (f := T₁.unop.hom) (g := pSimp)
              (Limits.pullback.fst T₂.unop.hom pSimp ≫ f.unop.left)
              (Limits.pullback.snd T₂.unop.hom pSimp) (by simp [Limits.pullback.condition]))
            (op ⦋0⦌) (pbVertex t PC.c2 hd2)
          simp only [NatTrans.comp_app, types_comp_apply, Over.pullback_map_left] at hc ⊢
          rw [hc]
          erw [pbVertex_fst]
        have hsnd : ((Limits.pullback.snd T₁.unop.hom pSimp).app (op ⦋0⦌)
            (((Over.pullback pSimp).map f.unop).left.app (op ⦋0⦌) (pbVertex t PC.c2 hd2))).obj 0 =
            PC.c2 := by
          have hc := congrArg (fun τ : ComposableArrows PC 0 => τ.obj (0 : Fin 1))
            (natTrans_app_eq
              (Limits.pullback.lift_snd (f := T₁.unop.hom) (g := pSimp)
                (Limits.pullback.fst T₂.unop.hom pSimp ≫ f.unop.left)
                (Limits.pullback.snd T₂.unop.hom pSimp) (by simp [Limits.pullback.condition]))
              (op ⦋0⦌) (pbVertex t PC.c2 hd2))
          simp only [NatTrans.comp_app, types_comp_apply, Over.pullback_map_left] at hc ⊢
          rw [hc]
          erw [pbVertex_snd]
        rw [h]
        congr 1
      change (if (Ψ.left.app (op ⦋0⦌)
          (((Over.pullback pSimp).map f.unop).left.app (op ⦋0⦌) (pbVertex t PC.c2 hd2))).obj 0 =
            PE.e21 then PR.r21 else PR.r22) = _
      rw [hpbmap]

/-! ## Section 5: `rSimp` is NOT an exponentiable fibration -/

lemma not_isExponentiable_rSimp : ¬ IsExponentiableFibration rSimp := by
  intro ⟨_, hflat⟩
  let σ₀ : (nerve (Fin 3)) _⦋2⦌ := (OrderHom.id : Fin 3 →o Fin 3).monotone.functor
  let e₀ : (nerve PR) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (show PR.r0 ≤ PR.r21 from rfl))
  have he₀ : rSimp.app (op ⦋1⦌) e₀ =
      (nerve (Fin 3)).map (SimplexCategory.δ (1 : Fin 3)).op σ₀ := by
    refine nerve_preorder_ext (P := Fin 3) fun j => ?_
    dsimp only [rSimp]
    rw [nerveMap_app_obj, nerve_map_obj]
    fin_cases j <;> rfl
  have hcontr : ContractibleSpace (SSet.toTop.obj (FactSimp rSimp σ₀ e₀)) := hflat σ₀ e₀ he₀
  have hempty_simp : ∀ n : SimplexCategoryᵒᵖ, IsEmpty ((FactSimp rSimp σ₀ e₀).obj n) := by
    rintro ⟨m⟩
    refine ⟨fun τ => ?_⟩
    let τ1 : ComposableArrows PR (joinEnd.obj m).len := τ.1
    have hτ1 : r₀ (τ1.obj ⟨1, by rw [joinEnd_obj_len]; omega⟩) = (1 : Fin 3) := by
      have h := congrArg (fun s : ComposableArrows (Fin 3) (joinEnd.obj m).len =>
        s.obj ⟨1, by rw [joinEnd_obj_len]; omega⟩) τ.2.1
      dsimp only [rSimp] at h
      rw [nerveMap_app_obj, nerve_map_obj,
        collapseMid_apply_mid m ⟨1, by rw [joinEnd_obj_len]; omega⟩
          (by dsimp; omega) (by dsimp; omega)] at h
      exact h
    have hτl : τ1.obj ⟨m.len + 2, by rw [joinEnd_obj_len]; omega⟩ = PR.r21 := by
      have h := congrArg (fun s : ComposableArrows PR 1 => s.obj (1 : Fin 2)) τ.2.2
      rw [nerve_map_obj] at h
      have hidx : (outerEdge m).toOrderHom (1 : Fin 2) =
          ⟨m.len + 2, by rw [joinEnd_obj_len]; omega⟩ := Fin.ext (outerEdge_apply_one m)
      rw [hidx] at h
      exact h
    have hle : τ1.obj ⟨1, by rw [joinEnd_obj_len]; omega⟩ ≤
        τ1.obj ⟨m.len + 2, by rw [joinEnd_obj_len]; omega⟩ :=
      leOfHom (τ1.map (homOfLE (Fin.le_def.mpr (by dsimp; omega))))
    rw [hτl] at hle
    cases hv : τ1.obj ⟨1, by rw [joinEnd_obj_len]; omega⟩ <;>
      (rw [hv] at hτ1 hle;
       first | (exfalso; revert hτ1; decide) | (exfalso; revert hle; decide))
  let emptyMap : FactSimp rSimp σ₀ e₀ ⟶ TopCat.toSSet.obj (TopCat.of PEmpty) :=
    { app := fun n => TypeCat.ofHom fun x => (hempty_simp n).elim x
      naturality := fun _ _ _ => TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun x =>
        (hempty_simp _).elim x }
  let toEmpty : SSet.toTop.obj (FactSimp rSimp σ₀ e₀) ⟶ TopCat.of PEmpty :=
    (sSetTopAdj.homEquiv _ _).symm emptyMap
  obtain ⟨hv⟩ := hcontr.hequiv_unit'
  exact (toEmpty (hv.invFun ())).elim

lemma disproof_aux : ¬ (type_of% @OMA.S_mo_455399.main) := by
  intro hmain
  exact not_isExponentiable_rSimp
    (hmain (nerve (Fin 3)) (nerve PC) (nerve PE) pSimp qSimp
      pSimp_isExponentiable qSimp_isExponentiable (Over.mk rSimp) isPushforward_rSimp)

end OMA.P_mo_455399

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455399.main) :=
  OMA.P_mo_455399.disproof_aux
