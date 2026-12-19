import OMAStatements.S_mo_161190

open CategoryTheory HomotopicalAlgebra Limits Opposite
open SSet SSet.modelCategoryQuillen
open OMA.S_mo_161190
open scoped Simplicial

namespace OMA.Ray

abbrev D (T : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj T

def discSimplex {T : Type} (n : ℕ) (t : T) : Δ[n] ⟶ D T where
  app _ := TypeCat.ofHom fun _ => t
  naturality := by intros; rfl

lemma val_discSimplex {T : Type} (n : ℕ) (t : T) :
    SSet.yonedaEquiv (discSimplex n t) = t := rfl

lemma disc_face {T : Type} {n : ℕ} (j : Fin (n + 2)) (f : Δ[n+1] ⟶ D T) :
    SSet.yonedaEquiv (stdSimplex.δ j ≫ f) = SSet.yonedaEquiv f := by
  rw [stdSimplex.yonedaEquiv_δ_comp]
  rfl

lemma discKan (T : Type) : (D T).KanComplex := by
  rw [KanComplex.iff]
  intro n i f hf
  have hex : ∃ j : Fin (n + 2), j ≠ i := by
    by_cases h : (0 : Fin (n + 2)) = i
    · exact ⟨1, by rw [← h]; simp⟩
    · exact ⟨0, h⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨discSimplex _ (SSet.yonedaEquiv (f k hk)), ?_⟩
  intro j hj
  apply SSet.yonedaEquiv.injective
  rw [disc_face, val_discSimplex]
  obtain rfl | hne := eq_or_ne k j
  · rfl
  cases n with
  | zero =>
    exfalso
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  | succ m =>
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hf.δ_pred_comp k j hk hj hlt
      simpa only [disc_face] using congrArg SSet.yonedaEquiv h
    · have h := hf.δ_pred_comp j k hj hk hgt
      simpa only [disc_face] using (congrArg SSet.yonedaEquiv h).symm

lemma edgeColor {S : SSet.{0}} {T : Type} (f : S ⟶ D T) {a b : S _⦋0⦌}
    (e : S.Edge a b) : f.app _ a = f.app _ b := by
  let e' := e.map f
  exact e'.src_eq.symm.trans e'.tgt_eq

lemma extendColor {S Z : SSet.{0}} {T : Type} (i : S ⟶ Z) (g : S ⟶ D T)
    (hi : (fibrations SSet.{0}).llp i) : ∃ k : Z ⟶ D T, i ≫ k = g := by
  have : (D T).KanComplex := discKan T
  have hf : fibrations SSet.{0} (terminal.from (D T)) :=
    (HomotopicalAlgebra.fibration_iff _).mp inferInstance
  have := hi (terminal.from (D T)) hf
  have sq : CommSq g i (terminal.from (D T)) (terminal.from Z) := ⟨Subsingleton.elim _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

lemma src_face {S : SSet.{0}} (g : Δ[1] ⟶ S) :
    SSet.yonedaEquiv (stdSimplex.δ 1 ≫ g) = S.δ (1 : Fin 2) (SSet.yonedaEquiv g) :=
  stdSimplex.yonedaEquiv_δ_comp _ _

lemma tgt_face {S : SSet.{0}} (g : Δ[1] ⟶ S) :
    SSet.yonedaEquiv (stdSimplex.δ 0 ≫ g) = S.δ (0 : Fin 2) (SSet.yonedaEquiv g) :=
  stdSimplex.yonedaEquiv_δ_comp _ _

lemma calcFace (i : Fin 2) (j k : Fin 3)
    (hh : SimplexCategory.δ i ≫ SimplexCategory.δ j = SimplexCategory.δ i ≫ SimplexCategory.δ k) :
    stdSimplex.{0}.δ i ≫ stdSimplex.δ j = stdSimplex.δ i ≫ stdSimplex.δ k := by
  exact (stdSimplex.{0}.map_comp (SimplexCategory.δ i) (SimplexCategory.δ j)).symm.trans
    ((congrArg (fun x : ⦋0⦌ ⟶ ⦋2⦌ => stdSimplex.{0}.map x) hh).trans
      (stdSimplex.{0}.map_comp (SimplexCategory.δ i) (SimplexCategory.δ k)))

lemma compEdge {S : SSet.{0}} [S.KanComplex] {a b c : S _⦋0⦌}
    (e : S.Edge a b) (f : S.Edge b c) : Nonempty (S.Edge a c) := by
  let ge : Δ[1] ⟶ S := SSet.yonedaEquiv.symm e.edge
  let gf : Δ[1] ⟶ S := SSet.yonedaEquiv.symm f.edge
  have hs : stdSimplex.δ 1 ≫ ge = SSet.yonedaEquiv.symm a := by
    apply SSet.yonedaEquiv.injective
    simpa only [src_face, ge, Equiv.apply_symm_apply] using e.src_eq
  have hm : stdSimplex.δ 0 ≫ ge = stdSimplex.δ 1 ≫ gf := by
    apply SSet.yonedaEquiv.injective
    simpa only [tgt_face, src_face, ge, gf, Equiv.apply_symm_apply] using e.tgt_eq.trans f.src_eq.symm
  have ht : stdSimplex.δ 0 ≫ gf = SSet.yonedaEquiv.symm c := by
    apply SSet.yonedaEquiv.injective
    simpa only [tgt_face, gf, Equiv.apply_symm_apply] using f.tgt_eq
  let h := horn₂₁.isPushout.desc ge gf hm
  obtain ⟨g, hg⟩ := KanComplex.hornFilling h
  have he : stdSimplex.δ (2 : Fin 3) ≫ g = ge := by
    rw [← horn.ι_ι 1 2 (by simp), Category.assoc, ← hg]
    exact horn₂₁.isPushout.inl_desc _ _ _
  have hf : stdSimplex.δ (0 : Fin 3) ≫ g = gf := by
    rw [← horn.ι_ι 1 0 (by simp), Category.assoc, ← hg]
    exact horn₂₁.isPushout.inr_desc _ _ _
  refine ⟨⟨SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ g), ?_, ?_⟩⟩
  · change S.δ (1 : Fin 2) _ = a
    rw [← src_face, ← Category.assoc, calcFace 1 1 2 (by decide), Category.assoc,
      he, hs, Equiv.apply_symm_apply]
  · change S.δ (0 : Fin 2) _ = c
    rw [← tgt_face, ← Category.assoc, calcFace 0 1 0 (by decide), Category.assoc,
      hf, ht, Equiv.apply_symm_apply]

def zeroMap (d : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ d := (d.unop.const ⦋0⦌ 0).op

def fromV {T : Type} {S : SSet.{0}} (v : T → S _⦋0⦌) : D T ⟶ S where
  app d := TypeCat.ofHom fun t => S.map (zeroMap d) (v t)
  naturality := by
    intro d e f
    ext t
    change S.map (zeroMap e) (v t) = S.map f (S.map (zeroMap d) (v t))
    have h : zeroMap d ≫ f = zeroMap e := Subsingleton.elim _ _
    rw [← h, Functor.map_comp]
    rfl

def inclV : D (Fin 2) ⟶ (Δ[1] : SSet.{0}) :=
  fromV stdSimplex.obj₀Equiv.symm

lemma inclAt (d : SimplexCategoryᵒᵖ) (i : Fin 2) :
    inclV.app d i = stdSimplex.const 1 i d := by
  change (Δ[1] : SSet).map (zeroMap d) (stdSimplex.obj₀Equiv.symm i) = _
  rw [stdSimplex.obj₀Equiv_symm_apply]
  rfl

instance : Mono inclV := by
  have : ∀ d, Mono (inclV.app d) := by
    intro d
    apply (CategoryTheory.mono_iff_injective _).mpr
    intro a b h
    change inclV.app d a = inclV.app d b at h
    rw [inclAt, inclAt] at h
    exact congrArg (fun x => stdSimplex.asOrderHom x 0) h
  exact NatTrans.mono_of_mono_app _

lemma fromV_comp {T : Type} {S Z : SSet.{0}} (v : T → S _⦋0⦌) (f : S ⟶ Z) :
    fromV v ≫ f = fromV (fun t => f.app _ (v t)) := by
  ext d t
  exact ConcreteCategory.congr_hom (f.naturality (zeroMap d)) (v t)

lemma fromV_zero {T : Type} {S : SSet.{0}} (v : T → S _⦋0⦌) (t : T) :
    (fromV v).app (op ⦋0⦌) t = v t := by
  change S.map (zeroMap (op ⦋0⦌)) (v t) = v t
  have hz : zeroMap (op ⦋0⦌) = 𝟙 _ := Subsingleton.elim _ _
  have hm : S.map (𝟙 (op ⦋0⦌)) = 𝟙 _ := S.map_id _
  rw [hz, hm]
  rfl

lemma vertex_eval {S : SSet.{0}} (g : Δ[1] ⟶ S) (i : Fin 2) :
    g.app _ (stdSimplex.obj₀Equiv.symm i) = S.δ i.rev (SSet.yonedaEquiv g) := by
  fin_cases i
  · change _ = S.δ (1 : Fin 2) _
    rw [← src_face, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  · change _ = S.δ (0 : Fin 2) _
    rw [← tgt_face, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl

lemma liftEdge {Z Y : SSet.{0}} {p : Z ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p) {a b : Z _⦋0⦌}
    (e : Y.Edge (p.app _ a) (p.app _ b)) : Nonempty (Z.Edge a b) := by
  let v : Fin 2 → Z _⦋0⦌ := fun k => if k = 0 then a else b
  let g : Δ[1] ⟶ Y := SSet.yonedaEquiv.symm e.edge
  have h : ∀ i, g.app _ (stdSimplex.obj₀Equiv.symm i) = p.app _ (v i) := by
    intro i
    rw [vertex_eval, Equiv.apply_symm_apply]
    fin_cases i
    · exact e.src_eq
    · exact e.tgt_eq
  have sq : CommSq (fromV v) inclV p g := by
    constructor
    rw [fromV_comp, inclV, fromV_comp]
    congr 1
    funext i
    exact (h i).symm
  have : HasLiftingProperty inclV p := hp _ (inferInstanceAs (Mono inclV))
  have hh (i : Fin 2) : sq.lift.app _ (stdSimplex.obj₀Equiv.symm i) = v i := by
    have hhi := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (op ⦋0⦌)) i
    change sq.lift.app _ ((fromV stdSimplex.obj₀Equiv.symm).app (op ⦋0⦌) i) =
      (fromV v).app (op ⦋0⦌) i at hhi
    rw [fromV_zero, fromV_zero] at hhi
    exact hhi
  refine ⟨⟨SSet.yonedaEquiv sq.lift, ?_, ?_⟩⟩
  · change Z.δ (1 : Fin 2) _ = a
    exact (vertex_eval sq.lift 0).symm.trans (hh 0)
  · change Z.δ (0 : Fin 2) _ = b
    exact (vertex_eval sq.lift 1).symm.trans (hh 1)

abbrev Row (d : SimplexCategoryᵒᵖ) :=
  {t : Fin (d.unop.len + 1) → ℕ // ∀ i j, t i ≤ t j + 1}

def pull {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e) (t : Row d) : Row e :=
  ⟨fun i => t.val (f.unop.toOrderHom i), fun _ _ => t.property _ _⟩

def imageHom {A B : Type} (f : A → B) : sSupHom (Set A) (Set B) where
  toFun S := f '' S
  map_sSup' S := by
    ext b
    simp [Set.sSup_eq_sUnion]
    constructor
    · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩; exact ⟨s, hs, x, hx, rfl⟩
    · rintro ⟨s, hs, x, hx, rfl⟩; exact ⟨x, ⟨s, hs, hx⟩, rfl⟩

local instance : Category.{0} CompleteLat.{0} := supLatCategory

def X : SimplicialSupLat.{0} where
  obj d := CompleteLat.of (Set (Row d))
  map f := imageHom (pull f)
  map_id d := by
    change imageHom (pull (𝟙 d)) = sSupHom.id (Set (Row d))
    apply DFunLike.ext
    intro S
    change pull (𝟙 d) '' S = S
    have h : pull (𝟙 d) = id := by
      funext t
      apply Subtype.ext
      rfl
    rw [h, Set.image_id]
  map_comp f g := by
    change imageHom (pull (f ≫ g)) = sSupHom.comp (imageHom (pull g)) (imageHom (pull f))
    apply DFunLike.ext
    intro S
    change pull (f ≫ g) '' S = pull g '' (pull f '' S)
    rw [Set.image_image]
    rfl

abbrev UX := simplicialForget.obj X

abbrev row0 (n : ℕ) : Row (op ⦋0⦌) := ⟨fun _ => n, fun _ _ => Nat.le_succ _⟩

abbrev V (n : ℕ) : Set (Row (op ⦋0⦌)) := {row0 n}

abbrev W : Set (Row (op ⦋0⦌)) := ⨆ n, V n

def step (n : ℕ) : Row (op ⦋1⦌) :=
  ⟨fun i => n + i.val, by
    intro i j
    change n + i.val ≤ n + j.val + 1
    have hi : i.val < 2 := i.isLt
    omega⟩

def stepEdge (n : ℕ) : UX.Edge (V n) (V (n + 1)) := by
  refine ⟨({step n} : Set (Row (op ⦋1⦌))), ?_, ?_⟩
  · change pull (SimplexCategory.δ (1 : Fin 2)).op '' {step n} = {row0 n}
    rw [Set.image_singleton]
    congr 1
    apply Subtype.ext
    funext i
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  · change pull (SimplexCategory.δ (0 : Fin 2)).op '' {step n} = {row0 (n + 1)}
    rw [Set.image_singleton]
    congr 1
    apply Subtype.ext
    funext i
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

def mark (d : SimplexCategoryᵒᵖ) (S : Set (Row d)) : Prop :=
  ∃ b : ℕ, ∀ t ∈ S, t.val 0 ≤ b

def coloring : UX ⟶ D Prop where
  app d := TypeCat.ofHom (mark d)
  naturality := by
    intro d e f
    ext S
    change mark e (pull f '' S) = mark d S
    apply propext
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b + 1, fun t ht => ?_⟩
      have h := hb (pull f t) (Set.mem_image_of_mem _ ht)
      exact (t.property 0 (f.unop.toOrderHom 0)).trans (Nat.add_le_add_right h 1)
    · rintro ⟨b, hb⟩
      refine ⟨b + 1, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact (t.property (f.unop.toOrderHom 0) 0).trans (Nat.add_le_add_right (hb t ht) 1)

lemma marksDiffer : mark _ (V 0) ≠ mark _ W := by
  intro h
  have h0 : mark _ (V 0) := ⟨0, by simp⟩
  obtain ⟨b, hb⟩ := h.mp h0
  have hm : row0 (b + 1) ∈ W :=
    (le_iSup V (b + 1)) (Set.mem_singleton _)
  exact (Nat.not_succ_le_self _) (hb _ hm)

lemma joinsEdge {Y : SimplicialSupLat.{0}} (f : X ⟶ Y)
    [(simplicialForget.obj Y).KanComplex] :
    Nonempty ((simplicialForget.obj Y).Edge
      ((simplicialForget.map f).app _ (V 0))
      ((simplicialForget.map f).app _ W)) := by
  let UY := simplicialForget.obj Y
  let F := simplicialForget.map f
  have h (n : ℕ) : Nonempty (UY.Edge (F.app _ (V 0)) (F.app _ (V n))) := by
    induction n with
    | zero => exact ⟨Edge.id _⟩
    | succ n ih => exact ih.elim fun e => compEdge e ((stepEdge n).map F)
  classical
  let e (n : ℕ) := (h n).some
  let c (n : ℕ) : ↥(Y.obj (op ⦋1⦌)) := (e n).edge
  let f₀ : sSupHom (Set (Row (op ⦋0⦌))) (↥(Y.obj (op ⦋0⦌))) := f.app _
  let d₀ : sSupHom (↥(Y.obj (op ⦋1⦌))) (↥(Y.obj (op ⦋0⦌))) := Y.map (SimplexCategory.δ (0 : Fin 2)).op
  let d₁ : sSupHom (↥(Y.obj (op ⦋1⦌))) (↥(Y.obj (op ⦋0⦌))) := Y.map (SimplexCategory.δ (1 : Fin 2)).op
  refine ⟨⟨(⨆ n, c n : ↥(Y.obj (op ⦋1⦌))), ?_, ?_⟩⟩
  · change d₁ (⨆ n, c n) = f₀ (V 0)
    rw [map_iSup]
    have hs (n : ℕ) : d₁ (c n) = f₀ (V 0) := (e n).src_eq
    simp only [hs, iSup_const]
  · change d₀ (⨆ n, c n) = f₀ (⨆ n, V n)
    rw [map_iSup, map_iSup]
    congr 1
    funext n
    exact (e n).tgt_eq

end OMA.Ray

open OMA.Ray

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161190.main) := by
  intro h
  obtain ⟨Y, f, hY, hf⟩ := h.2 X
  obtain ⟨e⟩ := joinsEdge f
  obtain ⟨Z, i, p, hp, hi, hrlp⟩ := hf
  rw [hp] at e
  obtain ⟨e'⟩ := liftEdge hrlp e
  obtain ⟨k, hk⟩ := extendColor i coloring hi
  apply marksDiffer
  have he := edgeColor k e'
  change (i ≫ k).app _ (V 0) = (i ≫ k).app _ W at he
  rw [hk] at he
  exact he
