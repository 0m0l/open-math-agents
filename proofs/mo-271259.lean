import OMAStatements.S_mo_271259
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_271259
universe u

namespace QuotientProof
noncomputable section

variable {W : Scheme.{u}}
variable {S X Y T D : Scheme.{u}} {G : FlatAffineGroupScheme S}
  {sX : X ⟶ S} {sY : Y ⟶ S} {sT : T ⟶ S}
  {α : SchemeAction G sX} {β : SchemeAction G sY}

variable {A B Z : Scheme.{u}}

lemma isoSection {i : A ⟶ B} [Mono i] (r : B ⟶ A) (h : r ≫ i = 𝟙 B) : IsIso i :=
  ⟨r, by rw [← cancel_mono i, Category.assoc, h, Category.comp_id, Category.id_comp], h⟩

lemma denseImage (f : A ⟶ B) : IsSchemeTheoreticallyDominant f.toImage := by
  let k := f.toImage.imageι ≫ f.imageι
  have e : f.toImage.toImage ≫ k = f := by
    rw [show k = _ from rfl, ← Category.assoc, Scheme.Hom.toImage_imageι,
      Scheme.Hom.toImage_imageι]
  have h : k.ker ≤ f.imageι.ker := by
    change k.ker ≤ f.ker.subschemeι.ker
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact (f.toImage.toImage.le_ker_comp k).trans (by rw [e])
  have : IsClosedImmersion k := by unfold k; infer_instance
  have : IsIso f.toImage.imageι := by
    apply isoSection (IsClosedImmersion.lift k f.imageι h)
    rw [← cancel_mono f.imageι, Category.assoc, Category.id_comp]
    exact IsClosedImmersion.lift_fac _ _ _
  constructor
  have hh := f.toImage.imageι.ker_eq_bot_of_isIso
  change f.toImage.ker.subschemeι.ker = ⊥ at hh
  rwa [Scheme.IdealSheafData.ker_subschemeι] at hh

def Descend (P : MorphismProperty Scheme.{u}) : Prop :=
  ∀ {A B Z : Scheme.{u}} (p : A ⟶ B) (i : Z ⟶ A),
    Flat p → Surjective p → IsAffineHom p → P i →
    (∀ (D : Scheme.{u}) (z : D ⟶ Z) (a : D ⟶ A), z ≫ i ≫ p = a ≫ p →
      ∃ b : D ⟶ Z, b ≫ i = a) →
    ∃ (C : Scheme.{u}) (j : C ⟶ B), P j ∧
      (∃ r : Z ⟶ C, r ≫ j = i ≫ p) ∧
      ∃ b : pullback j p ⟶ Z, b ≫ i = pullback.snd j p

lemma closedDescend : Descend @IsClosedImmersion.{u} := by
  intro A B Z p i hp hs ha hi sat
  let f := i ≫ p
  let j := f.imageι
  refine ⟨_, j, inferInstance, ⟨f.toImage, f.toImage_imageι⟩, ?_⟩
  let q := pullback.fst j p
  let a := pullback.snd j p
  let t := pullback.snd f.toImage q
  have : IsSchemeTheoreticallyDominant f.toImage := denseImage f
  have : QuasiCompact f.toImage := by
    apply QuasiCompact.of_comp _ f.imageι
  have : IsSchemeTheoreticallyDominant t := by unfold t q; infer_instance
  obtain ⟨b,hb⟩ := sat _ (pullback.fst f.toImage q) (t ≫ a) (by
    change pullback.fst f.toImage q ≫ f = _
    rw [Category.assoc, show a ≫ p = q ≫ j from pullback.condition.symm,
      ← Category.assoc t q, show t ≫ q = _ from (pullback.condition (f := f.toImage) (g := q)).symm,
      Category.assoc, show f.toImage ≫ j = f from f.toImage_imageι])
  have h := b.le_ker_comp i
  rw [hb, Scheme.Hom.ker_comp, t.ker_eq_bot, Scheme.IdealSheafData.map_bot] at h
  exact ⟨_, IsClosedImmersion.lift_fac i a h⟩

lemma openDescend : Descend @IsOpenImmersion.{u} := by
  intro A B Z p i hp hs ha hi sat
  have e : p ⁻¹' Set.range (i ≫ p) = Set.range i := by
    rw [← Scheme.Pullback.range_snd]
    obtain ⟨b,hb⟩ := sat _ (pullback.fst (i ≫ p) p) (pullback.snd (i ≫ p) p)
      (pullback.condition (f := i ≫ p) (g := p))
    refine Set.Subset.antisymm ?_ ?_
    · rw [← hb]
      exact Set.range_comp_subset_range (⇑b) (⇑i)
    · rw [Scheme.Pullback.range_snd]
      rintro _ ⟨z,rfl⟩
      exact ⟨z,rfl⟩
  let U : B.Opens := ⟨Set.range (i ≫ p), (Flat.isQuotientMap_of_surjective p).isOpen_preimage.mp
    (by rw [e]; exact i.isOpenMap.isOpen_range)⟩
  refine ⟨_, U.ι, inferInstance, ⟨_, IsOpenImmersion.lift_fac U.ι (i ≫ p) ?_⟩,
    ⟨_, IsOpenImmersion.lift_fac i (pullback.snd U.ι p) ?_⟩⟩
  · rw [U.range_ι]
    exact Set.Subset.rfl
  · rw [Scheme.Pullback.range_snd, U.range_ι]
    exact e.le

lemma descendFactor (p : A ⟶ B) [Flat p] [Surjective p] [IsAffineHom p]
    (j : Z ⟶ B) [Mono j] (w : W ⟶ B)
    (r : pullback w p ⟶ Z) (h : r ≫ j = pullback.fst w p ≫ w) :
    ∃ u : W ⟶ Z, u ≫ j = w := by
  let a := pullback.fst w p
  let b := pullback.fst w j
  let v := pullback.lift a r h.symm
  have hv : v ≫ b = a := pullback.lift_fst _ _ _
  have : IsIso b := by
    apply MorphismProperty.of_pullback_fst_of_descendsAlong
      (P := MorphismProperty.isomorphisms Scheme)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := a)
      ⟨⟨by unfold a; infer_instance, by unfold a; infer_instance⟩, by unfold a; infer_instance⟩
    change IsIso (pullback.fst a b)
    exact isoSection (pullback.lift (𝟙 _) v (by rw [Category.id_comp, hv]))
      (pullback.lift_fst _ _ _)
  refine ⟨inv b ≫ pullback.snd w j, ?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, show pullback.fst w j = b from rfl,
    IsIso.inv_hom_id, Category.id_comp]

lemma equiv (f : EquivariantHom G α β) (g : D ⟶ G.carrier) (x : D ⟶ X)
    (h : g ≫ G.struct = x ≫ sX) :
    (pullback.lift g x h ≫ α.act) ≫ f.hom =
      pullback.lift g (x ≫ f.hom) (by rw [Category.assoc, f.hom_struct, h]) ≫ β.act := by
  rw [Category.assoc, ← f.equivariant, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc, pullback.map, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]

lemma saturated (f : EquivariantHom G α β) (ξ : QuotientStackObj G β sT)
    (z : D ⟶ pullback ξ.map.hom f.hom) (a : D ⟶ ξ.torsor.carrier)
    (e : z ≫ pullback.fst ξ.map.hom f.hom ≫ ξ.torsor.pi = a ≫ ξ.torsor.pi) :
    ∃ b : D ⟶ pullback ξ.map.hom f.hom, b ≫ pullback.fst ξ.map.hom f.hom = a := by
  let p := ξ.torsor.pi
  let y := z ≫ pullback.fst ξ.map.hom f.hom
  let x := z ≫ pullback.snd ξ.map.hom f.hom
  have he : x ≫ f.hom = y ≫ ξ.map.hom := by
    unfold x y
    rw [Category.assoc, Category.assoc, pullback.condition]
  let k := pullback.lift ξ.torsor.act.act (pullback.snd G.struct (p ≫ sT))
    ξ.torsor.pi_invariant
  have : IsIso k := ξ.torsor.actionShear_isIso
  let d := pullback.lift a y (show a ≫ p = y ≫ p by unfold y; rw [Category.assoc]; exact e.symm)
  let r := d ≫ inv k
  have hr : r ≫ k = d := by simp [r]
  have h₁ : r ≫ ξ.torsor.act.act = a := by
    simpa only [k, d, p, Category.assoc, pullback.lift_fst, pullback.lift_snd] using congrArg (· ≫ pullback.fst p p) hr
  have h₂ : r ≫ pullback.snd G.struct (p ≫ sT) = y := by
    simpa only [k, d, p, Category.assoc, pullback.lift_fst, pullback.lift_snd] using congrArg (· ≫ pullback.snd p p) hr
  let g := r ≫ pullback.fst G.struct (p ≫ sT)
  have hg : g ≫ G.struct = y ≫ p ≫ sT := by
    unfold g
    rw [Category.assoc, pullback.condition, ← Category.assoc r, h₂]
  have hx : g ≫ G.struct = x ≫ sX := by
    rw [← f.hom_struct, ← Category.assoc, he, Category.assoc y, ξ.map.hom_struct]
    exact hg
  have hr' : pullback.lift g y hg = r := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · rw [pullback.lift_snd, h₂]
  have h : (pullback.lift g x hx ≫ α.act) ≫ f.hom = a ≫ ξ.map.hom := by
    rw [equiv f, ← h₁, ← hr', equiv ξ.map]
    congr 1
    apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd, he]
  exact ⟨_, pullback.lift_fst a _ h.symm⟩

def monoLift (f : EquivariantHom G α β) [Mono f.hom] (ξ : QuotientStackObj G β sT)
    (w : W ⟶ T) (x : pullback w ξ.torsor.pi ⟶ X)
    (h : x ≫ f.hom = pullback.snd w ξ.torsor.pi ≫ ξ.map.hom) :
    QuotientFiberLift G f ξ w where
  lift := x
  lift_comp := h
  lift_struct := by
    rw [← f.hom_struct, ← Category.assoc, h, Category.assoc, ξ.map.hom_struct]
  lift_equivariant := by
    apply (cancel_mono f.hom).mp
    simp only [Category.assoc, h, pullback.lift_snd_assoc, ← f.equivariant, ← ξ.map.equivariant]
    rw [← Category.assoc _ _ β.act, ← Category.assoc _ _ β.act]
    congr 1
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.map, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, h]

lemma quotient (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (monoP : ∀ {U V : Scheme.{u}} (i : U ⟶ V), P i → Mono i)
    (desc : Descend P) (f : EquivariantHom G α β) (hf : P f.hom) :
    QuotientMapHasProperty G f P := by
  intro T sT ξ
  have : Mono f.hom := monoP _ hf
  have : Flat ξ.torsor.pi := ξ.torsor.isFlat
  have : Surjective ξ.torsor.pi := ξ.torsor.isSurjective
  have : IsAffineHom ξ.torsor.pi := ξ.torsor.isAffine
  obtain ⟨C,j,hj,⟨r,hr⟩,b,hb⟩ := desc ξ.torsor.pi (pullback.fst ξ.map.hom f.hom)
    ξ.torsor.isFlat ξ.torsor.isSurjective ξ.torsor.isAffine
    (P.pullback_fst _ _ hf) (fun _ => saturated f ξ)
  have : Mono j := monoP _ hj
  let L := monoLift f ξ j (b ≫ pullback.snd ξ.map.hom f.hom) (by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hb])
  refine ⟨C, j, L, hj, ?_⟩
  intro W w l
  let z := pullback.lift (pullback.snd w ξ.torsor.pi) l.lift l.lift_comp.symm
  obtain ⟨u,hu⟩ := descendFactor ξ.torsor.pi j w (z ≫ r) (by
    rw [Category.assoc, hr, ← Category.assoc, show z ≫ _ = _ from pullback.lift_fst _ _ _,
      pullback.condition])
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · apply (cancel_mono f.hom).mp
    rw [Category.assoc, L.lift_comp, pullback.lift_snd_assoc, l.lift_comp]
  · rintro v ⟨hv, _⟩
    exact (cancel_mono j).mp (hv.trans hu.symm)

def regular (G : FlatAffineGroupScheme S) : SchemeAction G G.struct where
  act := G.mul
  act_struct := G.mul_struct.trans pullback.condition
  one_act := G.one_mul
  mul_act := G.mul_assoc

lemma combine (α : SchemeAction G sX) (p : D ⟶ pullback G.struct G.struct)
    (q u v : D ⟶ pullback G.struct sX)
    (hpq : p ≫ pullback.snd _ _ = q ≫ pullback.fst _ _)
    (hu : u ≫ pullback.fst _ _ = p ≫ G.mul)
    (hu' : u ≫ pullback.snd _ _ = q ≫ pullback.snd _ _)
    (hv : v ≫ pullback.fst _ _ = p ≫ pullback.fst _ _)
    (hv' : v ≫ pullback.snd _ _ = q ≫ α.act) :
    u ≫ α.act = v ≫ α.act := by
  let r := pullback.lift (f := pullback.fst G.struct G.struct ≫ G.struct) (g := sX)
    p (q ≫ pullback.snd _ _) (by
      rw [pullback.condition, ← Category.assoc, hpq, Category.assoc,
        pullback.condition, Category.assoc])
  have e := congrArg (r ≫ ·) α.mul_act
  rw [← Category.assoc _ _ α.act, ← Category.assoc r _ α.act] at e
  refine Eq.trans ?_ (e.trans ?_)
  · congr 1
    apply pullback.hom_ext <;>
      simp only [r, Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, Category.comp_id, hu, hu']
  · congr 1
    apply pullback.hom_ext
    · simp only [r, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hv]
    · rw [Category.assoc, pullback.lift_snd, hv', ← Category.assoc r]
      congr 1
      apply pullback.hom_ext <;>
        simp only [r, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, hpq]

lemma rightUnit (G : FlatAffineGroupScheme S) (v : D ⟶ pullback G.struct G.struct)
    (a : D ⟶ G.carrier) (ha : v ≫ pullback.fst _ _ = a)
    (hb : v ≫ pullback.snd _ _ = a ≫ G.struct ≫ G.one) : v ≫ G.mul = a := by
  have e := congrArg (a ≫ ·) G.mul_one
  rw [← Category.assoc, Category.comp_id a] at e
  refine Eq.trans ?_ e
  congr 1
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, ha, hb, Category.comp_id]

lemma cancelPair (G : FlatAffineGroupScheme S) (p q u : D ⟶ pullback G.struct G.struct)
    (hpq : p ≫ pullback.snd _ _ = q ≫ pullback.fst _ _)
    (hu : u ≫ pullback.fst _ _ = p ≫ G.mul)
    (hu' : u ≫ pullback.snd _ _ = q ≫ pullback.snd _ _)
    (hq : q ≫ G.mul = (q ≫ pullback.fst _ _) ≫ G.struct ≫ G.one) :
    u ≫ G.mul = p ≫ pullback.fst _ _ := by
  let a := p ≫ pullback.fst G.struct G.struct
  have h : q ≫ G.mul = a ≫ G.struct ≫ G.one := by
    unfold a
    rw [hq, ← hpq, Category.assoc, Category.assoc p (pullback.fst _ _),
      pullback.condition_assoc]
  let v := pullback.lift (f := G.struct) (g := G.struct) a (q ≫ G.mul)
    (by simp only [h, Category.assoc, G.one_struct, Category.comp_id])
  exact (combine (regular G) p q u v hpq hu hu' (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)).trans (rightUnit G v a (pullback.lift_fst _ _ _)
      ((pullback.lift_snd _ _ _).trans h))

section Free
variable (G : FlatAffineGroupScheme S) (sT : T ⟶ S)

abbrev proj := pullback.snd G.struct sT
abbrev coord := pullback.fst G.struct sT

def pair : pullback G.struct (proj G sT ≫ sT) ⟶ pullback G.struct G.struct :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ coord G sT) (by
    rw [Category.assoc, show coord G sT ≫ G.struct = proj G sT ≫ sT from pullback.condition,
      pullback.condition])

def translation : pullback G.struct (proj G sT ≫ sT) ⟶ pullback G.struct sT :=
  pullback.lift (pair G sT ≫ G.mul) (pullback.snd _ _ ≫ proj G sT) (by
    unfold pair
    rw [Category.assoc, G.mul_struct, pullback.lift_fst_assoc,
      pullback.condition, Category.assoc])

lemma trFirst : translation G sT ≫ coord G sT = pair G sT ≫ G.mul :=
  pullback.lift_fst _ _ _

lemma trSecond : translation G sT ≫ proj G sT =
    pullback.snd G.struct (proj G sT ≫ sT) ≫ proj G sT :=
  pullback.lift_snd _ _ _

def freeAct : SchemeAction G (proj G sT ≫ sT) where
  act := translation G sT
  act_struct := by rw [← Category.assoc, trSecond, Category.assoc]
  one_act := by
    apply pullback.hom_ext
    · have h := congrArg (coord G sT ≫ ·) G.one_mul
      rw [← Category.assoc, Category.comp_id (coord G sT)] at h
      rw [Category.assoc, trFirst, ← Category.assoc _ _ G.mul, Category.id_comp (coord G sT)]
      refine Eq.trans ?_ h
      congr 1
      apply pullback.hom_ext <;>
        simp only [pair, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_snd_assoc, Category.comp_id, Category.id_comp, coord, proj,
          pullback.condition_assoc]
    · rw [Category.assoc, trSecond, pullback.lift_snd_assoc, Category.id_comp]
  mul_act := by
    apply pullback.hom_ext
    · rw [Category.assoc _ _ (coord G sT), Category.assoc _ _ (coord G sT), trFirst,
        ← Category.assoc _ _ G.mul, ← Category.assoc _ _ G.mul]
      let p := pullback.fst (pullback.fst G.struct G.struct ≫ G.struct) (proj G sT ≫ sT)
      let t := pullback.snd (pullback.fst G.struct G.struct ≫ G.struct) (proj G sT ≫ sT)
      let r := pullback.lift (p ≫ pullback.snd G.struct G.struct) t
        (show _ ≫ G.struct = t ≫ proj G sT ≫ sT by
          rw [Category.assoc, ← pullback.condition (f := G.struct) (g := G.struct)]
          exact pullback.condition)
      apply combine (regular G) p (r ≫ pair G sT)
      all_goals
        simp only [regular, pair, translation, r, p, t, pullback.map,
          Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_snd_assoc, Category.comp_id, coord]
    · simp only [Category.assoc, trSecond, pullback.map, pullback.lift_snd_assoc,
        Category.id_comp]

def shear := pullback.lift (translation G sT) (pullback.snd G.struct (proj G sT ≫ sT))
  (trSecond G sT)

abbrev left := pullback.fst (proj G sT) (proj G sT)
abbrev right := pullback.snd (proj G sT) (proj G sT)

def diffPair : pullback (proj G sT) (proj G sT) ⟶ pullback G.struct G.struct :=
  pullback.lift (left G sT ≫ coord G sT) (right G sT ≫ coord G sT ≫ G.inv) (by
    simp only [Category.assoc, G.inv_struct, coord, pullback.condition]
    exact pullback.condition_assoc (f := proj G sT) (g := proj G sT) sT)

def unshear : pullback (proj G sT) (proj G sT) ⟶ pullback G.struct (proj G sT ≫ sT) :=
  pullback.lift (diffPair G sT ≫ G.mul) (right G sT) (by
    rw [Category.assoc, G.mul_struct, pullback.condition]
    unfold diffPair
    rw [pullback.lift_snd_assoc, Category.assoc, Category.assoc, G.inv_struct,
      show coord G sT ≫ G.struct = proj G sT ≫ sT from pullback.condition])

lemma shearIso : IsIso (shear G sT) := by
  refine ⟨unshear G sT, ?_, ?_⟩
  · apply pullback.hom_ext
    · simp only [unshear, Category.assoc, pullback.lift_fst, Category.id_comp]
      rw [← Category.assoc _ _ G.mul]
      let b := pullback.snd G.struct (proj G sT ≫ sT) ≫ coord G sT
      let q := b ≫ pullback.lift (𝟙 _) G.inv
        (show 𝟙 _ ≫ G.struct = G.inv ≫ G.struct by rw [Category.id_comp, G.inv_struct])
      refine (cancelPair G (pair G sT) q _ ?_ ?_ ?_ ?_).trans (pullback.lift_fst _ _ _)
      · simp only [q, b, pair, Category.assoc, pullback.lift_snd, pullback.lift_fst,
          Category.comp_id]
      · simp only [shear, diffPair, left, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc, trFirst]
      · simp only [q, b, shear, diffPair, right, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc]
      · simp only [q, Category.assoc, G.mul_inv, pullback.lift_fst_assoc, Category.id_comp]
    · simp only [unshear, shear, right, Category.assoc, pullback.lift_snd, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [shear, Category.assoc, pullback.lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, trFirst, ← Category.assoc _ _ G.mul]
        let b := right G sT ≫ coord G sT
        let q := b ≫ pullback.lift G.inv (𝟙 _)
          (show G.inv ≫ G.struct = 𝟙 _ ≫ G.struct by rw [Category.id_comp, G.inv_struct])
        refine (cancelPair G (diffPair G sT) q _ ?_ ?_ ?_ ?_).trans (pullback.lift_fst _ _ _)
        · simp only [diffPair, q, b, Category.assoc, pullback.lift_snd, pullback.lift_fst]
        · simp only [unshear, pair, Category.assoc, pullback.lift_fst]
        · simp only [q, b, unshear, pair, Category.assoc, pullback.lift_snd,
            pullback.lift_snd_assoc, Category.comp_id]
        · simp only [q, Category.assoc, G.inv_mul, pullback.lift_fst_assoc]
          rw [← Category.assoc G.inv, G.inv_struct]
      · rw [Category.assoc, trSecond]
        unfold unshear
        rw [pullback.lift_snd_assoc]
        exact pullback.condition.symm
    · simp only [shear, unshear, right, Category.assoc, pullback.lift_snd, Category.id_comp]

def unitSec : T ⟶ pullback G.struct sT :=
  pullback.lift (sT ≫ G.one) (𝟙 _) (by
    rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp])

lemma unitSec_proj : unitSec G sT ≫ proj G sT = 𝟙 T := pullback.lift_snd _ _ _

lemma baseSnd (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (h : P G.struct) : P (proj G sT) := P.pullback_snd _ _ h

def free : GTorsor G sT where
  carrier := pullback G.struct sT
  pi := proj G sT
  act := freeAct G sT
  pi_invariant := trSecond G sT
  isSurjective := by
    constructor
    intro x
    exact ⟨unitSec G sT x, show (unitSec G sT ≫ proj G sT) x = x by rw [unitSec_proj]; rfl⟩
  isFlat := by
    have := G.isFlat
    unfold proj
    infer_instance
  isAffine := baseSnd G sT @IsAffineHom G.isAffine
  actionShear_isIso := shearIso G sT

end Free

def obj (β : SchemeAction G sY) : QuotientStackObj G β sY where
  torsor := free G sY
  map := {
    hom := β.act
    hom_struct := β.act_struct
    equivariant := by
      symm
      apply combine β (pair G sY) (pullback.snd G.struct (proj G sY ≫ sY))
      · exact pullback.lift_snd _ _ _
      · exact trFirst _ _
      · exact trSecond _ _
      · simp only [pullback.map, pullback.lift_fst, Category.comp_id, free, pair]
      · simp only [pullback.map, pullback.lift_snd, free]
  }

def coords (f : EquivariantHom G α β) :
    pullback f.hom (proj G sY) ⟶ pullback G.struct sX :=
  pullback.lift (pullback.snd _ _ ≫ coord G sY) (pullback.fst _ _) (by
    rw [Category.assoc, show coord G sY ≫ G.struct = proj G sY ≫ sY from pullback.condition,
      ← pullback.condition_assoc, f.hom_struct])

lemma coords_comp (f : EquivariantHom G α β) :
    (coords f ≫ α.act) ≫ f.hom = pullback.snd f.hom (proj G sY) ≫ β.act := by
  rw [Category.assoc, ← f.equivariant, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [coords, pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id, coord]
  · simp only [coords, pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    exact pullback.condition

lemma moveCoords (f : EquivariantHom G α β)
    (r : D ⟶ pullback G.struct (proj G sY ≫ sY)) (x : D ⟶ X)
    (h : x ≫ f.hom = (r ≫ translation G sY) ≫ proj G sY) :
    (pullback.lift x (r ≫ translation G sY) h ≫ coords f) ≫ pullback.fst _ _ =
      (r ≫ pair G sY) ≫ G.mul ∧
    (pullback.lift x (r ≫ translation G sY) h ≫ coords f) ≫ pullback.snd _ _ = x := by
  unfold coords
  constructor
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc, Category.assoc, trFirst,
      Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst]

def canonical (f : EquivariantHom G α β) : QuotientFiberLift G f (obj β) f.hom where
  lift := coords f ≫ α.act
  lift_comp := coords_comp f
  lift_struct := by
    change (coords f ≫ α.act) ≫ sX = pullback.snd f.hom (proj G sY) ≫ proj G sY ≫ sY
    rw [Category.assoc, α.act_struct]
    unfold coords
    rw [pullback.lift_snd_assoc, ← pullback.condition_assoc, f.hom_struct]
  lift_equivariant := by
    symm
    dsimp only [obj, free]
    rw [← Category.assoc _ _ α.act]
    let t := pullback.snd f.hom (proj G sY)
    let r := pullback.map G.struct (t ≫ proj G sY ≫ sY) G.struct (proj G sY ≫ sY)
      (𝟙 G.carrier) t (𝟙 S) (by simp) (by simp)
    apply combine α (r ≫ pair G sY)
      (pullback.snd G.struct (t ≫ proj G sY ≫ sY) ≫ coords f)
    · simp only [pair, r, t, pullback.map, coords, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, pullback.lift_fst]
    · exact (moveCoords f r _ _).1
    · refine (moveCoords f r _ _).2.trans ?_
      simp only [coords, Category.assoc, pullback.lift_snd, t]
    · simp only [pair, r, t, pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
    · simp only [t, pullback.map, Category.assoc, pullback.lift_snd]

def atOne (G : FlatAffineGroupScheme S) (sY : Y ⟶ S) (w : W ⟶ Y) :
    W ⟶ pullback w (proj G sY) :=
  pullback.lift (𝟙 _) (w ≫ unitSec G sY) (by
    rw [Category.assoc, unitSec_proj, Category.comp_id, Category.id_comp])

def value (f : EquivariantHom G α β) {w : W ⟶ Y}
    (l : QuotientFiberLift G f (obj β) w) : W ⟶ X :=
  atOne G sY w ≫ l.lift

lemma value_comp (f : EquivariantHom G α β) {w : W ⟶ Y}
    (l : QuotientFiberLift G f (obj β) w) : value f l ≫ f.hom = w := by
  have e : l.lift ≫ f.hom = pullback.snd w (proj G sY) ≫ β.act := l.lift_comp
  change (atOne G sY w ≫ l.lift) ≫ f.hom = w
  have eq : unitSec G sY ≫ β.act = 𝟙 Y := β.one_act
  exact (Category.assoc _ _ _).trans ((congrArg (atOne G sY w ≫ ·) e).trans (by
    unfold atOne
    rw [pullback.lift_snd_assoc, Category.assoc, eq, Category.comp_id]))

lemma atOne_coords (f : EquivariantHom G α β) :
    atOne G sY f.hom ≫ coords f =
      pullback.lift (sX ≫ G.one) (𝟙 X)
        (show _ ≫ G.struct = _ ≫ sX by
          rw [Category.assoc, G.one_struct, Category.comp_id, Category.id_comp]) := by
  apply pullback.hom_ext
  · simp only [atOne, coords, coord, unitSec, Category.assoc, pullback.lift_fst,
      pullback.lift_snd_assoc]
    rw [← Category.assoc, f.hom_struct]
  · simp only [atOne, coords, Category.assoc, pullback.lift_snd, pullback.lift_fst]

lemma naturalOne {C : Scheme.{u}} (w : W ⟶ Y) (j : C ⟶ Y)
    (u : W ⟶ C) (h : u ≫ j = w) :
    atOne G sY w ≫ pullback.lift (pullback.fst w (proj G sY) ≫ u)
      (pullback.snd w (proj G sY)) (by rw [Category.assoc, h, pullback.condition]) =
      u ≫ atOne G sY j := by
  apply pullback.hom_ext
  · simp only [atOne, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.id_comp, Category.comp_id]
  · simp only [atOne, Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, h]

lemma inverseValue (f : EquivariantHom G α β) {C : Scheme.{u}} (j : C ⟶ Y)
    (l : QuotientFiberLift G f (obj β) j) (u : X ⟶ C) (hu : u ≫ j = f.hom)
    (e : pullback.lift (pullback.fst f.hom (proj G sY) ≫ u)
      (pullback.snd f.hom (proj G sY)) (by rw [Category.assoc, hu, pullback.condition]; rfl) ≫
      l.lift = (canonical f).lift) :
    u ≫ value f l = 𝟙 X := by
  have eq := congrArg (atOne G sY f.hom ≫ ·) e
  refine Eq.trans ?_ (eq.trans ?_)
  · refine (Category.assoc u (atOne G sY j) l.lift).symm.trans ?_
    have h := naturalOne (G := G) (sY := sY) f.hom j u hu
    exact (congrArg (· ≫ l.lift) h.symm).trans (Category.assoc _ _ _)
  change atOne G sY f.hom ≫ coords f ≫ α.act = 𝟙 X
  rw [← Category.assoc, atOne_coords]
  exact α.one_act

lemma recover (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (monoP : ∀ {U V : Scheme.{u}} (i : U ⟶ V), P i → Mono i)
    (f : EquivariantHom G α β) (h : QuotientMapHasProperty G f P) : P f.hom := by
  obtain ⟨C,j,l,hj,H⟩ := h Y sY (obj β)
  obtain ⟨u,⟨hu,e⟩,_⟩ := H X f.hom (canonical f)
  have : Mono j := monoP j hj
  have : IsIso u := by
    refine ⟨value f l, inverseValue f j l u hu e, ?_⟩
    rw [← cancel_mono j, Category.assoc, hu, value_comp, Category.id_comp]
  rw [← hu]
  exact (P.cancel_left_of_respectsIso u j).mpr hj

lemma result (P : MorphismProperty Scheme.{u}) [P.RespectsIso] [P.IsStableUnderBaseChange]
    (monoP : ∀ {U V : Scheme.{u}} (i : U ⟶ V), P i → Mono i)
    (desc : Descend P) (f : EquivariantHom G α β) :
    QuotientMapHasProperty G f P ↔ P f.hom :=
  ⟨recover P monoP f, quotient P monoP desc f⟩

end
end QuotientProof

open QuotientProof

theorem OMA.solution : type_of% @OMA.S_mo_271259.main := by
  intro S G X Y sX sY actX actY f
  exact ⟨result @IsOpenImmersion (fun i _ => by infer_instance) openDescend f,
    result @IsClosedImmersion (fun i _ => by infer_instance) closedDescend f⟩
