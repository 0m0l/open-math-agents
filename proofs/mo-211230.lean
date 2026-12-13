/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Evan Smith (@evnsnclr), PR #226348 (statement commit b07977e1cf414eb13f704ce8756a1f15088d4e5a), based on the MathOverflow question by Simp (https://mathoverflow.net/questions/211230).
Proof adapted from Evan Smith (@evnsnclr), lefttosolve2/open-math-agents PR #227788.
Source: https://github.com/evnsnclr/open-math-agents/blob/068ccdf70a6b4cb62dce0f91743200f5243af663/proofs/mo-211230.lean
Source commit: 068ccdf70a6b4cb62dce0f91743200f5243af663
Changes: added attribution, normalized line endings, and updated deprecated syntax and proof-local declarations.
-/

import OMAStatements.S_mo_211230
import Mathlib.Order.Fin.InsertNth

/-
Crux. For every universe u, every simplicial space X in TopCat.{u} whose
levels are compactly generated and Hausdorff, every integer m ≥ 0, every
tuple q of m points in the fat realization of the constant one-point
simplicial space, every t ∈ [0,1], and every p ∈ |X|fat, the following
rule gives a well-defined point R(t,q,p) ∈ |X|fat and is jointly
continuous on the compactly generated product of these parameter spaces.
Represent p by a level-n label x and simplex weights w. Regard w and
each q_j as a partition of [0,1] by its cumulative weights, retaining
distinct cuts. Refine the partition of w by adjoining t times every cut
of every q_j, keeping 0 and 1. Use the lengths of the resulting intervals
as the new weights and pull x back along the monotone map sending each
new interval to the original interval containing its interior. For every
simplicial map X ⟶ Y, refinement commutes with the induced map on
realizations. At t = 0 it is the identity in p. At t = 1 its underlying
partition is the union of the partition of p and those of all q_j.
-/

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Topology
open Topology

universe u v w r

namespace OMA.FatProof


open OMA.S_mo_211230

abbrev simplex (n : SemiSimplexCategory) := SemiSimplexCategory.toSimplexCategory.obj n

abbrev Cell (X : SimplicialSpace.{u}) (n : SemiSimplexCategory) :=
  X.obj (op (simplex n)) × stdSimplex ℝ (Fin (n.len + 1))

abbrev Cells (X : SimplicialSpace.{u}) := Σ n, Cell X n

abbrev vertexMap {n m : SemiSimplexCategory} (f : n ⟶ m) : Fin (n.len + 1) → Fin (m.len + 1) :=
  SemiSimplexCategory.homEquiv f

abbrev face {n m : SemiSimplexCategory} (f : n ⟶ m) : simplex n ⟶ simplex m :=
  SemiSimplexCategory.toSimplexCategory.map f

inductive FaceRel (X : SimplicialSpace.{u}) : Cells X → Cells X → Prop
  | slide {n m : SemiSimplexCategory} (f : n ⟶ m) (x : X.obj (op (simplex m)))
      (w : stdSimplex ℝ (Fin (n.len + 1))) :
      FaceRel X ⟨n, X.map (face f).op x, w⟩ ⟨m, x, stdSimplex.map (vertexMap f) w⟩

abbrev Model (X : SimplicialSpace.{u}) := Quot (FaceRel X)

noncomputable abbrev bifunctor (X : SimplicialSpace.{u}) :=
  ((whiskeringLeft _ _ _).obj SemiSimplexCategory.toSimplexCategory.op ⋙
    (whiskeringRight _ _ _).obj
      (prod.functor ⋙ (whiskeringLeft _ _ _).obj
        (SemiSimplexCategory.toSimplexCategory ⋙ SimplexCategory.toTop))).obj X

abbrev Mixed (X : SimplicialSpace.{u}) (m n : SemiSimplexCategory) :=
  X.obj (op (simplex m)) × stdSimplex ℝ (Fin (n.len + 1))

abbrev cellFst (X : SimplicialSpace.{u}) (m n : SemiSimplexCategory) :
    TopCat.of (Mixed X m n) ⟶ X.obj (op (simplex m)) :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

noncomputable abbrev cellSnd (X : SimplicialSpace.{u}) (m n : SemiSimplexCategory) :
    TopCat.of (Mixed X m n) ⟶ SimplexCategory.toTop.{u}.obj (simplex n) :=
  TopCat.ofHom ⟨fun p => ULift.up p.2, continuous_uliftUp.comp continuous_snd⟩

noncomputable def mixedCell (X : SimplicialSpace.{u}) (m n : SemiSimplexCategory) :
    TopCat.of (Mixed X m n) ≅ (bifunctor X |>.obj (op m)).obj n :=
  (TopCat.isoOfHomeo (X := TopCat.of (Mixed X m n))
    (Y := TopCat.of (X.obj (op (simplex m)) × SimplexCategory.toTop.{u}.obj (simplex n)))
    (Homeomorph.prodCongr (Homeomorph.refl _) Homeomorph.ulift.symm)) ≪≫
    (TopCat.prodIsoProd (X.obj (op (simplex m))) (SimplexCategory.toTop.obj (simplex n))).symm

noncomputable abbrev liftCell (X : SimplicialSpace.{u}) (n : SemiSimplexCategory) := mixedCell X n n

@[simp]
lemma mixedCell_hom_fst (X : SimplicialSpace.{u}) (m n : SemiSimplexCategory) :
    (mixedCell X m n).hom ≫ Limits.prod.fst = cellFst X m n := by
  unfold mixedCell
  erw [Iso.trans_hom, Category.assoc]
  change _ ≫ (TopCat.prodIsoProd _ _).inv ≫ Limits.prod.fst = _
  erw [TopCat.prodIsoProd_inv_fst]
  rfl

@[simp]
lemma mixedCell_hom_snd (X : SimplicialSpace.{u}) (m n : SemiSimplexCategory) :
    (mixedCell X m n).hom ≫ Limits.prod.snd = cellSnd X m n := by
  unfold mixedCell
  erw [Iso.trans_hom, Category.assoc]
  change _ ≫ (TopCat.prodIsoProd _ _).inv ≫ Limits.prod.snd = _
  erw [TopCat.prodIsoProd_inv_snd]
  rfl

noncomputable def pullLabel (X : SimplicialSpace.{u}) {n m : SemiSimplexCategory} (f : n ⟶ m) :
    TopCat.of (X.obj (op (simplex m)) × stdSimplex ℝ (Fin (n.len + 1))) ⟶
      TopCat.of (Cell X n) :=
  TopCat.ofHom ⟨fun p => (X.map (face f).op p.1, p.2),
    ((X.map (face f).op).hom.continuous.comp continuous_fst).prodMk continuous_snd⟩

noncomputable def pushWeight (X : SimplicialSpace.{u}) {n m : SemiSimplexCategory} (f : n ⟶ m) :
    TopCat.of (X.obj (op (simplex m)) × stdSimplex ℝ (Fin (n.len + 1))) ⟶
      TopCat.of (Cell X m) :=
  TopCat.ofHom ⟨fun p => (p.1, stdSimplex.map (vertexMap f) p.2),
    continuous_fst.prodMk ((stdSimplex.continuous_map _).comp continuous_snd)⟩

lemma pullLabel_hom (X : SimplicialSpace.{u}) {n m : SemiSimplexCategory} (f : n ⟶ m) :
    (mixedCell X m n).hom ≫ (bifunctor X |>.map f.op).app n =
      pullLabel X f ≫ (liftCell X n).hom := by
  change (mixedCell X m n).hom ≫ Limits.prod.map (X.map (face f).op) (𝟙 _) = _
  apply Limits.prod.hom_ext
  · erw [Category.assoc, Limits.prod.map_fst, ← Category.assoc, mixedCell_hom_fst]
    erw [Category.assoc]
    erw [mixedCell_hom_fst X n n]
    rfl
  · erw [Category.assoc, Limits.prod.map_snd, Category.comp_id, mixedCell_hom_snd]
    erw [Category.assoc]
    erw [mixedCell_hom_snd X n n]
    rfl

lemma pushWeight_hom (X : SimplicialSpace.{u}) {n m : SemiSimplexCategory} (f : n ⟶ m) :
    (mixedCell X m n).hom ≫ (bifunctor X |>.obj (op m)).map f =
      pushWeight X f ≫ (liftCell X m).hom := by
  change (mixedCell X m n).hom ≫ Limits.prod.map (𝟙 _) (SimplexCategory.toTop.map (face f)) = _
  apply Limits.prod.hom_ext
  · erw [Category.assoc, Limits.prod.map_fst, Category.comp_id, mixedCell_hom_fst]
    erw [Category.assoc]
    erw [mixedCell_hom_fst X m m]
    rfl
  · erw [Category.assoc, Limits.prod.map_snd, ← Category.assoc, mixedCell_hom_snd]
    erw [Category.assoc]
    erw [mixedCell_hom_snd X m m]
    rfl

noncomputable def ι (X : SimplicialSpace.{u}) (n : SemiSimplexCategory) :
    TopCat.of (Cell X n) ⟶ fatRealization.obj X :=
  (liftCell X n).hom ≫ coend.ι (bifunctor X) n

theorem iota_slide (X : SimplicialSpace.{u}) {n m : SemiSimplexCategory} (f : n ⟶ m)
    (x : X.obj (op (simplex m))) (w : stdSimplex ℝ (Fin (n.len + 1))) :
    ι X n (X.map (face f).op x, w) = ι X m (x, stdSimplex.map (vertexMap f) w) := by
  have h : pullLabel X f ≫ ι X n = pushWeight X f ≫ ι X m := by
    unfold ι
    erw [← Category.assoc, ← pullLabel_hom, Category.assoc, coend.condition,
      ← Category.assoc, pushWeight_hom, Category.assoc]
  exact ConcreteCategory.congr_hom h (x, w)

noncomputable def modelToFat (X : SimplicialSpace.{u}) :
    TopCat.of (Model X) ⟶ fatRealization.obj X :=
  TopCat.ofHom ⟨Quot.lift (fun p : Cells X => ι X p.1 p.2)
    (fun _ _ h => by cases h with | slide f x w => exact iota_slide X f x w),
    continuous_quot_lift _ (continuous_sigma_iff.2 fun n => (ι X n).hom.continuous)⟩

def modelIota (X : SimplicialSpace.{u}) (n : SemiSimplexCategory) :
    TopCat.of (Cell X n) ⟶ TopCat.of (Model X) :=
  TopCat.ofHom ⟨fun p => Quot.mk _ ⟨n, p⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

theorem slide_hom (X : SimplicialSpace.{u}) {n m : SemiSimplexCategory} (f : n ⟶ m) :
    (bifunctor X |>.map f.op).app n ≫ (liftCell X n).inv ≫ modelIota X n =
      (bifunctor X |>.obj (op m)).map f ≫ (liftCell X m).inv ≫ modelIota X m := by
  apply (cancel_epi (mixedCell X m n).hom).mp
  calc
    _ = pullLabel X f ≫ modelIota X n := by
      erw [← Category.assoc, pullLabel_hom, Category.assoc, Iso.hom_inv_id_assoc]
    _ = pushWeight X f ≫ modelIota X m := by
      ext ⟨x, w⟩
      exact Quot.sound (FaceRel.slide f x w)
    _ = _ := by
      erw [← Category.assoc, pushWeight_hom, Category.assoc, Iso.hom_inv_id_assoc]

noncomputable def fatToModel (X : SimplicialSpace.{u}) :
    fatRealization.obj X ⟶ TopCat.of (Model X) :=
  coend.desc (F := bifunctor X) (fun n => (liftCell X n).inv ≫ modelIota X n)
    (fun _ _ f => slide_hom X f)

@[simp]
theorem iota_fatToModel (X : SimplicialSpace.{u}) (n : SemiSimplexCategory) :
    ι X n ≫ fatToModel X = modelIota X n := by
  unfold ι fatToModel
  erw [Category.assoc, coend.ι_desc, Iso.hom_inv_id_assoc]

@[simp]
theorem modelIota_modelToFat (X : SimplicialSpace.{u}) (n : SemiSimplexCategory) :
    modelIota X n ≫ modelToFat X = ι X n := rfl

noncomputable def fatIsoModel (X : SimplicialSpace.{u}) :
    fatRealization.obj X ≅ TopCat.of (Model X) where
  hom := fatToModel X
  inv := modelToFat X
  hom_inv_id := by
    apply coend.hom_ext
    intro n
    erw [← cancel_epi (liftCell X n).hom]
    change ι X n ≫ (fatToModel X ≫ modelToFat X) = ι X n ≫ 𝟙 _
    erw [← Category.assoc, iota_fatToModel, modelIota_modelToFat]
  inv_hom_id := by
    ext p
    induction p using Quot.ind with
    | mk q =>
      obtain ⟨n, p⟩ := q
      exact ConcreteCategory.congr_hom
        (by rw [← Category.assoc, modelIota_modelToFat, iota_fatToModel] :
          modelIota X n ≫ (modelToFat X ≫ fatToModel X) = modelIota X n) p

lemma map_at_image {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    {f : a → b} (hf : Function.Injective f) (w : stdSimplex ℝ a) (i : a) :
    stdSimplex.map f w (f i) = w i := by
  change FunOnFinite.linearMap ℝ ℝ f w (f i) = w i
  rw [FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_single i ?_ (by simp)
  intro j hj hji
  exact (hji (hf (Finset.mem_filter.mp hj).2)).elim

lemma map_off_image {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (f : a → b) (w : stdSimplex ℝ a) {j : b} (hj : j ∉ Set.range f) :
    stdSimplex.map f w j = 0 := by
  change FunOnFinite.linearMap ℝ ℝ f w j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun i hi => (hj ⟨i, (Finset.mem_filter.mp hi).2⟩).elim

lemma map_injective {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    {f : a → b} (hf : Function.Injective f) : Function.Injective (stdSimplex.map (S := ℝ) f) := by
  intro w v h
  apply stdSimplex.ext
  funext i
  simpa only [map_at_image hf] using congrArg (fun z : stdSimplex ℝ b => z (f i)) h

noncomputable def support {a : Type*} [Fintype a] (w : stdSimplex ℝ a) : Finset a :=
  open Classical in Finset.univ.filter fun i => 0 < w i

lemma mem_support {a : Type*} [Fintype a] (w : stdSimplex ℝ a) (i : a) :
    i ∈ support w ↔ 0 < w i := by
  classical
  simp [support]

lemma support_nonempty {a : Type*} [Fintype a] (w : stdSimplex ℝ a) : (support w).Nonempty := by
  by_contra! h
  have hz : ∀ i, w i = 0 := fun i =>
    le_antisymm (le_of_not_gt fun hi => (Finset.notMem_empty i) (h ▸ (mem_support w i).mpr hi)) (stdSimplex.zero_le w i)
  have hs := stdSimplex.sum_eq_one w
  simp [hz] at hs

lemma support_sum {a : Type*} [Fintype a] (w : stdSimplex ℝ a) :
    ∑ i ∈ support w, w i = 1 := by
  rw [← stdSimplex.sum_eq_one w]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact le_antisymm (le_of_not_gt ((mem_support w i).not.mp hi)) (stdSimplex.zero_le w i)

lemma support_map {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    {f : a → b} (hf : Function.Injective f) (w : stdSimplex ℝ a) :
    support (stdSimplex.map f w) = (support w).image f := by
  ext j
  rw [mem_support, Finset.mem_image]
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    rw [map_at_image hf]
    exact ⟨fun h => ⟨i, (mem_support w i).mpr h, rfl⟩,
      fun ⟨k, hk, e⟩ => hf e ▸ (mem_support w k).mp hk⟩
  · rw [map_off_image f w hj]
    exact ⟨fun h => (lt_irrefl _ h).elim, fun ⟨i, _, hi⟩ => (hj ⟨i, hi⟩).elim⟩

noncomputable def supportDim {n : SemiSimplexCategory}
    (w : stdSimplex ℝ (Fin (n.len + 1))) : SemiSimplexCategory :=
  ⟨(support w).card - 1⟩

lemma support_card {n : SemiSimplexCategory} (w : stdSimplex ℝ (Fin (n.len + 1))) :
    (support w).card = (supportDim w).len + 1 := by
  have := Finset.card_pos.mpr (support_nonempty w)
  change (support w).card = (support w).card - 1 + 1
  omega

noncomputable def supportIso {n : SemiSimplexCategory}
    (w : stdSimplex ℝ (Fin (n.len + 1))) :
    Fin ((supportDim w).len + 1) ≃o (support w) :=
  (support w).orderIsoOfFin (support_card w)

noncomputable def supportFace {n : SemiSimplexCategory}
    (w : stdSimplex ℝ (Fin (n.len + 1))) : supportDim w ⟶ n :=
  SemiSimplexCategory.homEquiv.symm ((support w).orderEmbOfFin (support_card w))

lemma supportFace_range {n : SemiSimplexCategory} (w : stdSimplex ℝ (Fin (n.len + 1))) :
    Set.range (vertexMap (supportFace w)) = (support w : Set _) := by
  change Set.range (SemiSimplexCategory.homEquiv
    (SemiSimplexCategory.homEquiv.symm _)) = _
  rw [Equiv.apply_symm_apply]
  exact Finset.range_orderEmbOfFin _ _

noncomputable def supportWeights {n : SemiSimplexCategory}
    (w : stdSimplex ℝ (Fin (n.len + 1))) :
    stdSimplex ℝ (Fin ((supportDim w).len + 1)) :=
  ⟨fun i => w (supportIso w i), fun i => stdSimplex.zero_le w _, by
    calc
      _ = ∑ i : support w, w i :=
        Fintype.sum_equiv (supportIso w).toEquiv _ _ (fun i => rfl)
      _ = ∑ i ∈ support w, w i := Finset.sum_attach _ _
      _ = 1 := support_sum w⟩

lemma supportWeights_pos {n : SemiSimplexCategory}
    (w : stdSimplex ℝ (Fin (n.len + 1))) (i : Fin ((supportDim w).len + 1)) :
    0 < supportWeights w i :=
  (mem_support w _).mp (supportIso w i).2

lemma map_supportWeights {n : SemiSimplexCategory}
    (w : stdSimplex ℝ (Fin (n.len + 1))) :
    stdSimplex.map (vertexMap (supportFace w)) (supportWeights w) = w := by
  apply stdSimplex.ext
  funext j
  by_cases hj : j ∈ Set.range (vertexMap (supportFace w))
  · obtain ⟨i, rfl⟩ := hj
    rw [map_at_image (SemiSimplexCategory.homEquiv (supportFace w)).injective]
    rfl
  · rw [map_off_image _ _ hj]
    rw [supportFace_range] at hj
    exact (le_antisymm (le_of_not_gt ((mem_support w j).not.mp hj)) (stdSimplex.zero_le w j)).symm


noncomputable def normalize {X : SimplicialSpace.{u}} (p : Cells X) : Cells X :=
  ⟨supportDim p.2.2, X.map (face (supportFace p.2.2)).op p.2.1, supportWeights p.2.2⟩

lemma normalize_of_positive_face {X : SimplicialSpace.{u}} {n m : SemiSimplexCategory}
    (f : n ⟶ m) (x : X.obj (op (simplex m))) (w : stdSimplex ℝ (Fin (n.len + 1)))
    (v : stdSimplex ℝ (Fin (m.len + 1))) (hv : stdSimplex.map (vertexMap f) w = v)
    (hpos : ∀ i, 0 < w i) :
    normalize (X := X) ⟨m, x, v⟩ = ⟨n, X.map (face f).op x, w⟩ := by
  have hww : support w = Finset.univ := by
    ext i
    simp [mem_support, hpos]
  have hf := (SemiSimplexCategory.homEquiv f).injective
  have hsu : support v = Finset.univ.image (vertexMap f) := by
    rw [← hv, support_map hf, hww]
  have hd : n = supportDim v := by
    apply SemiSimplexCategory.ext
    have hcard := congrArg Finset.card hsu
    rw [support_card, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  subst n
  have hr : Set.range (vertexMap f) = Set.range (vertexMap (supportFace v)) := by
    rw [supportFace_range, hsu]
    exact (Finset.coe_image.trans (by simp)).symm
  have hface : f = supportFace v := by
    apply SemiSimplexCategory.homEquiv.injective
    exact OrderEmbedding.range_inj.mp hr
  subst f
  have he := map_injective (SemiSimplexCategory.homEquiv (supportFace v)).injective
    (hv.trans (map_supportWeights v).symm)
  rw [he]
  rfl

lemma normalize_slide {X : SimplicialSpace.{u}} {n m : SemiSimplexCategory}
    (f : n ⟶ m) (x : X.obj (op (simplex m))) (w : stdSimplex ℝ (Fin (n.len + 1))) :
    normalize (X := X) ⟨n, X.map (face f).op x, w⟩ =
      normalize ⟨m, x, stdSimplex.map (vertexMap f) w⟩ := by
  have hw : stdSimplex.map (vertexMap (supportFace w ≫ f)) (supportWeights w) =
      stdSimplex.map (vertexMap f) w := by
    calc
      _ = stdSimplex.map (vertexMap f)
          (stdSimplex.map (vertexMap (supportFace w)) (supportWeights w)) :=
        (stdSimplex.map_comp_apply _ _ _).symm
      _ = _ := congrArg (stdSimplex.map (vertexMap f)) (map_supportWeights w)
  rw [normalize_of_positive_face (supportFace w ≫ f) x _ _ hw (supportWeights_pos w)]
  dsimp [normalize]
  simp only [Functor.map_comp, op_comp, ConcreteCategory.comp_apply]

noncomputable def normalPoint (X : SimplicialSpace.{u}) : Model X → Cells X :=
  Quot.lift normalize (fun _ _ h => by
    cases h with
    | slide f x w => exact normalize_slide f x w)

lemma normal_represents {X : SimplicialSpace.{u}} (p : Cells X) :
    Quot.mk (FaceRel X) (normalize p) = Quot.mk _ p := by
  obtain ⟨n, x, w⟩ := p
  change Quot.mk (FaceRel X) ⟨supportDim w, X.map (face (supportFace w)).op x, supportWeights w⟩ =
    Quot.mk (FaceRel X) ⟨n, x, w⟩
  conv_rhs => rw [← map_supportWeights w]
  exact Quot.sound (FaceRel.slide (supportFace w) x (supportWeights w))

lemma mk_eq_iff_normalize_eq {X : SimplicialSpace.{u}} {p q : Cells X} :
    Quot.mk (FaceRel X) p = Quot.mk _ q ↔ normalize p = normalize q := by
  constructor
  · exact congrArg (normalPoint X)
  · intro h
    rw [← normal_represents p, ← normal_represents q, h]


noncomputable def cumulative {n : ℕ} (w : stdSimplex ℝ (Fin n)) (t : ℕ) : ℝ :=
  ∑ i : Fin n with i.val < t, w i

lemma prefix_mono {n : ℕ} (w : stdSimplex ℝ (Fin n)) : Monotone (cumulative w) := by
  intro a b h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hi h
  · exact fun i _ _ => stdSimplex.zero_le w i

@[simp]
lemma prefix_zero {n : ℕ} (w : stdSimplex ℝ (Fin n)) : cumulative w 0 = 0 := by
  simp [cumulative]

@[simp]
lemma prefix_full {n : ℕ} (w : stdSimplex ℝ (Fin n)) : cumulative w n = 1 := by
  simp [cumulative, Fin.is_lt]

lemma prefix_step {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) :
    cumulative w (i.val + 1) = cumulative w i.val + w i := by
  unfold cumulative
  have h :
      (Finset.univ.filter fun j : Fin n => j.val < i.val + 1) =
        insert i (Finset.univ.filter fun j : Fin n => j.val < i.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [← Fin.val_inj]
    omega
  rw [h, Finset.sum_insert (by simp), add_comm]

lemma continuous_prefix {n : ℕ} (t : ℕ) :
    Continuous (fun w : stdSimplex ℝ (Fin n) => cumulative w t) := by
  unfold cumulative
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_subtype_val)

lemma prefix_map {n m : ℕ} (f : Fin n → Fin m) (w : stdSimplex ℝ (Fin n)) (t : ℕ) :
    cumulative (stdSimplex.map f w) t = ∑ i : Fin n with (f i).val < t, w i := by
  classical
  unfold cumulative
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma prefix_eq_of_map {n m : ℕ} (f : Fin n ↪o Fin m) (w : stdSimplex ℝ (Fin n))
    (i : Fin n) :
    cumulative (stdSimplex.map f w) (f i).val = cumulative w i.val := by
  rw [prefix_map, cumulative]
  apply Finset.sum_congr
  · ext j
    simp
  · simp

noncomputable def cuts {n : ℕ} (w : stdSimplex ℝ (Fin n)) : Finset ℝ :=
  open Classical in (Finset.univ : Finset (Fin (n + 1))).image (fun i => cumulative w i.val)

lemma mem_cuts {n : ℕ} {w : stdSimplex ℝ (Fin n)} {c : ℝ} :
    c ∈ cuts w ↔ ∃ k : ℕ, k ≤ n ∧ cumulative w k = c := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    exact ⟨i, by omega, hi⟩
  · rintro ⟨k, hk, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩

lemma cuts_map {n m : ℕ} (f : Fin n ↪o Fin m) (w : stdSimplex ℝ (Fin n)) :
    cuts (stdSimplex.map f w) = cuts w := by
  classical
  ext c
  simp only [mem_cuts]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h : ∃ i : Fin n, k ≤ (f i).val
    · have hn : ∃ i : ℕ, ∃ hi : i < n, k ≤ (f ⟨i, hi⟩).val := by
        obtain ⟨i, hi⟩ := h
        exact ⟨i, i.isLt, hi⟩
      let i : Fin n := ⟨Nat.find hn, (Nat.find_spec hn).choose⟩
      have hi : k ≤ (f i).val := (Nat.find_spec hn).choose_spec
      refine ⟨i, Nat.le_of_lt i.isLt, ?_⟩
      rw [prefix_map, cumulative]
      apply Finset.sum_congr
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          by_contra! hj'
          change j.val < Nat.find hn at hj
          exact Nat.not_lt_of_ge (Nat.find_min' hn ⟨j.isLt, by simpa using hj'⟩) hj
        · intro hj
          exact Fin.lt_def.mp (f.lt_iff_lt.mp (Fin.lt_def.mpr (lt_of_lt_of_le hj hi)))
      · simp
    · refine ⟨n, le_rfl, ?_⟩
      have hh : ∀ j : Fin n, (f j).val < k :=
        fun j => lt_of_not_ge (fun hj => h ⟨j, hj⟩)
      simp [prefix_map, hh]
  · rintro ⟨k, hk, rfl⟩
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact ⟨m, le_rfl, by simp⟩
    · let i : Fin n := ⟨k, hk⟩
      exact ⟨(f i).val, Nat.le_of_lt (f i).isLt, prefix_eq_of_map f w i⟩

lemma simplex_eq_of_cumulative {n : ℕ} {v w : stdSimplex ℝ (Fin n)}
    (h : ∀ k ≤ n, cumulative v k = cumulative w k) : v = w := by
  apply Subtype.ext
  funext i
  have h₀ := h i.val (Nat.le_of_lt i.isLt)
  have h₁ := h (i.val + 1) i.isLt
  rw [prefix_step, prefix_step] at h₁
  change v i = w i
  rw [h₀] at h₁
  exact add_left_cancel h₁

def weightsOfCuts {n : ℕ} (c : Fin (n + 1) → ℝ) (hc : Monotone c)
    (h₀ : c 0 = 0) (h₁ : c (Fin.last n) = 1) : stdSimplex ℝ (Fin n) :=
  ⟨fun i => c i.succ - c i.castSucc, by
    constructor
    · exact fun i => sub_nonneg.mpr (hc i.castSucc_le_succ)
    · rw [Finset.sum_sub_distrib]
      have h := (Fin.sum_univ_castSucc c).symm.trans (Fin.sum_univ_succ c)
      linarith⟩

lemma cumulative_weightsOfCuts {n : ℕ} (c : Fin (n + 1) → ℝ) (hc : Monotone c)
    (h₀ : c 0 = 0) (h₁ : c (Fin.last n) = 1) (k : Fin (n + 1)) :
    cumulative (weightsOfCuts c hc h₀ h₁) k.val = c k := by
  induction k using Fin.induction with
  | zero => simpa using h₀.symm
  | succ i ih =>
    rw [Fin.val_succ, prefix_step]
    change cumulative (weightsOfCuts c hc h₀ h₁) i.castSucc.val +
      (c i.succ - c i.castSucc) = c i.succ
    rw [ih]
    ring

noncomputable def cutVector {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin (n + 1)) : ℝ :=
  cumulative w i.val

noncomputable def splitCuts {n : ℕ} (w : stdSimplex ℝ (Fin n))
    (i : Fin n) (s : ℝ) : Fin (n + 2) → ℝ :=
  Fin.insertNth i.castSucc.succ (α := fun _ => ℝ) s (cutVector w)

lemma splitCuts_mono {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (h₀ : cumulative w i.val ≤ s) (h₁ : s ≤ cumulative w (i.val + 1)) :
    Monotone (splitCuts w i s) :=
  Fin.insertNth_monotone ((prefix_mono w).comp fun _ _ h => h) i s h₀ h₁

@[simp]
lemma splitCuts_same {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ) :
    splitCuts w i s i.castSucc.succ = s :=
  Fin.insertNth_apply_same _ _ _

@[simp]
lemma splitCuts_succAbove {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (j : Fin (n + 1)) : splitCuts w i s (i.castSucc.succ.succAbove j) = cutVector w j :=
  Fin.insertNth_apply_succAbove _ _ _ _

@[simp]
lemma splitCuts_zero {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ) :
    splitCuts w i s 0 = 0 := by
  simpa [cutVector] using splitCuts_succAbove w i s 0

@[simp]
lemma splitCuts_last {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ) :
    splitCuts w i s (Fin.last (n + 1)) = 1 := by
  have h : i.castSucc.succ ≤ (Fin.last n).castSucc := by
    change i.val + 1 ≤ n
    exact i.isLt
  simpa [cutVector, Fin.succAbove_of_le_castSucc _ _ h] using
    splitCuts_succAbove w i s (Fin.last n)

noncomputable def splitWeight {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (h₀ : cumulative w i.val ≤ s) (h₁ : s ≤ cumulative w (i.val + 1)) :
    stdSimplex ℝ (Fin (n + 1)) :=
  weightsOfCuts (splitCuts w i s) (splitCuts_mono w i s h₀ h₁) (splitCuts_zero ..)
    (splitCuts_last ..)

lemma cumulative_splitWeight {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (h₀ : cumulative w i.val ≤ s) (h₁ : s ≤ cumulative w (i.val + 1))
    (k : Fin (n + 2)) :
    cumulative (splitWeight w i s h₀ h₁) k.val = splitCuts w i s k :=
  cumulative_weightsOfCuts _ _ _ _ k

lemma cuts_splitWeight {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (h₀ : cumulative w i.val ≤ s) (h₁ : s ≤ cumulative w (i.val + 1)) :
    cuts (splitWeight w i s h₀ h₁) = open Classical in insert s (cuts w) := by
  classical
  ext a
  simp only [cuts, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  simp only [cumulative_splitWeight]
  constructor
  · rintro ⟨j, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove i.castSucc.succ j with rfl | ⟨k, rfl⟩
    · simp
    · exact Or.inr ⟨k, (splitCuts_succAbove w i s k).symm⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨i.castSucc.succ, splitCuts_same ..⟩
    · exact ⟨i.castSucc.succ.succAbove k, splitCuts_succAbove ..⟩

def cutPiece {n : ℕ} (i : Fin n) : Set ((stdSimplex ℝ (Fin n)) × ℝ) :=
  {p | cumulative p.1 i.val ≤ p.2 ∧ p.2 ≤ cumulative p.1 (i.val + 1)}

lemma isClosed_cutPiece {n : ℕ} (i : Fin n) : IsClosed (cutPiece i) :=
  (isClosed_le ((continuous_prefix i.val).comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd ((continuous_prefix (i.val + 1)).comp continuous_fst))

lemma continuous_splitCuts {n : ℕ} (i : Fin n) :
    Continuous (fun p : stdSimplex ℝ (Fin n) × ℝ => splitCuts p.1 i p.2) := by
  apply continuous_pi
  intro j
  rcases Fin.eq_self_or_eq_succAbove i.castSucc.succ j with rfl | ⟨k, rfl⟩
  · simpa only [splitCuts_same] using (continuous_snd :
      Continuous (fun p : stdSimplex ℝ (Fin n) × ℝ => p.2))
  · simp only [splitCuts_succAbove, cutVector]
    exact (continuous_prefix k.val).comp continuous_fst

lemma continuous_splitWeight {n : ℕ} (i : Fin n) :
    Continuous (fun p : cutPiece i => splitWeight p.val.1 i p.val.2 p.prop.1 p.prop.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun p : cutPiece i =>
    splitCuts p.val.1 i p.val.2 j.succ - splitCuts p.val.1 i p.val.2 j.castSucc)
  exact (((continuous_apply _).comp (continuous_splitCuts i)).comp continuous_subtype_val).sub
    (((continuous_apply _).comp (continuous_splitCuts i)).comp continuous_subtype_val)

abbrev compactTest (K : CompHaus.{u}) : Type u := K

lemma generated_eq_k (A : Type v) [TopologicalSpace A] :
    TopologicalSpace.generatedBy compactTest.{u} (Y := A) =
      TopologicalSpace.compactlyGenerated.{u} A :=
  TopologicalSpace.generatedBy_eq_coinduced _

lemma compact_test_product (K L : CompHaus.{u}) :
    IsGeneratedBy compactTest.{u} (K × L) :=
  inferInstanceAs (IsGeneratedBy compactTest.{u} (compactTest (CompHaus.of (K × L))))

lemma kContinuous_iff {A : Type v} {B : Type w} [TopologicalSpace A] [tB : TopologicalSpace B]
    (f : A → B) :
    Continuous[TopologicalSpace.compactlyGenerated.{u} A, tB] f ↔
      ContinuousGeneratedBy compactTest.{u} f := by
  rw [← generated_eq_k]
  exact WithGeneratedByTopology.continuous_from_iff f

lemma kContinuous_iff_continuous {A : Type v} {B : Type w}
    [tA : TopologicalSpace A] [TopologicalSpace B] [UCompactlyGeneratedSpace.{u} A]
    (f : A → B) : ContinuousGeneratedBy compactTest.{u} f ↔ Continuous f := by
  rw [← kContinuous_iff, ← eq_compactlyGenerated (X := A)]

lemma kContinuous_prod_lift_right {X : Type v} {X' : Type w} {Y : Type r}
    {Z : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} X']
    {q : X' → X} (hq : IsQuotientMap q) {g : Y × X → Z}
    (h : ContinuousGeneratedBy compactTest.{u} (fun p : Y × X' => g (p.1, q p.2))) :
    ContinuousGeneratedBy compactTest.{u} g := by
  let (K : CompHaus.{u}) : LocallyCompactSpace (compactTest K) := by
    let : CompactSpace (compactTest K) := K.is_compact
    let : T2Space (compactTest K) := K.is_hausdorff
    let : WeaklyLocallyCompactSpace (compactTest K) := instWeaklyLocallyCompactSpaceOfCompactSpace
    let : R1Space (compactTest K) := @T2Space.r1Space _ _ ‹T2Space (compactTest K)›
    exact @WeaklyLocallyCompactSpace.locallyCompactSpace _ _ ‹R1Space (compactTest K)›
      ‹WeaklyLocallyCompactSpace (compactTest K)›
  let (K L : CompHaus.{u}) : IsGeneratedBy compactTest.{u} (K × L) :=
    compact_test_product K L
  let F : ContinuousMapGeneratedBy compactTest.{u} (Y × X') Z := ⟨_, h⟩
  let F' := ContinuousMapGeneratedBy.curryEquiv F
  have hs (x : X) : ContinuousGeneratedBy compactTest.{u} (fun y : Y => g (y, x)) := by
    obtain ⟨x', rfl⟩ := hq.surjective x
    exact (F' x').prop
  let G : X → ContinuousMapGeneratedBy compactTest.{u} Y Z := fun x => ⟨_, hs x⟩
  have hG : Continuous G := by
    rw [hq.continuous_iff]
    exact (kContinuous_iff_continuous _).mp F'.prop
  let G' : ContinuousMapGeneratedBy compactTest.{u} X
      (ContinuousMapGeneratedBy compactTest.{u} Y Z) := ⟨G, hG.continuousGeneratedBy⟩
  exact (ContinuousMapGeneratedBy.curryEquiv.symm G').prop

lemma kContinuous_prod_lift_left {X : Type v} {X' : Type w} {Y : Type r}
    {Z : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} X']
    {q : X' → X} (hq : IsQuotientMap q) {g : X × Y → Z}
    (h : ContinuousGeneratedBy compactTest.{u} (fun p : X' × Y => g (q p.1, p.2))) :
    ContinuousGeneratedBy compactTest.{u} g := by
  have hs : ContinuousGeneratedBy compactTest.{u}
      (fun p : Y × X' => (g ∘ Prod.swap) (p.1, q p.2)) :=
    h.comp continuous_swap.continuousGeneratedBy
  exact (kContinuous_prod_lift_right hq hs).comp continuous_swap.continuousGeneratedBy

lemma kContinuous_prod_lift {X X' Y Y' Z : Type v}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} X'] [UCompactlyGeneratedSpace.{u} Y']
    {q : X' → X} {q' : Y' → Y} (hq : IsQuotientMap q) (hq' : IsQuotientMap q')
    {g : X × Y → Z}
    (h : ContinuousGeneratedBy compactTest.{u} (fun p : X' × Y' => g (q p.1, q' p.2))) :
    ContinuousGeneratedBy compactTest.{u} g := by
  apply kContinuous_prod_lift_left hq
  exact kContinuous_prod_lift_right (g := fun p : X' × Y => g (q p.1, p.2)) hq' h

set_option maxHeartbeats 1000000 in
lemma eq_common_face {X : SimplicialSpace.{u}} {n m : SemiSimplexCategory}
    (x : X.obj (op (simplex n))) (y : X.obj (op (simplex m)))
    (w : stdSimplex ℝ (Fin (n.len + 1))) (v : stdSimplex ℝ (Fin (m.len + 1))) :
    Quot.mk (FaceRel X) ⟨n, x, w⟩ = Quot.mk (FaceRel X) ⟨m, y, v⟩ ↔
      ∃ (k : SemiSimplexCategory) (f : k ⟶ n) (g : k ⟶ m)
        (a : stdSimplex ℝ (Fin (k.len + 1))),
        w = stdSimplex.map (vertexMap f) a ∧ v = stdSimplex.map (vertexMap g) a ∧
          X.map (face f).op x = X.map (face g).op y := by
  constructor
  · intro h
    have aux (p q : Cells X) (f : p.1 ⟶ n) (g : q.1 ⟶ m)
        (hp : w = stdSimplex.map (vertexMap f) p.2.2)
        (hq : v = stdSimplex.map (vertexMap g) q.2.2)
        (hpx : p.2.1 = X.map (face f).op x) (hqy : q.2.1 = X.map (face g).op y)
        (e : p = q) :
        ∃ (k : SemiSimplexCategory) (f : k ⟶ n) (g : k ⟶ m)
          (a : stdSimplex ℝ (Fin (k.len + 1))),
          w = stdSimplex.map (vertexMap f) a ∧ v = stdSimplex.map (vertexMap g) a ∧
            X.map (face f).op x = X.map (face g).op y := by
      subst q
      exact ⟨p.1, f, g, p.2.2, hp, hq, hpx.symm.trans hqy⟩
    exact aux (normalize ⟨n, x, w⟩) (normalize ⟨m, y, v⟩) (supportFace w) (supportFace v) (map_supportWeights w).symm
      (map_supportWeights v).symm rfl rfl (mk_eq_iff_normalize_eq.mp h)
  · rintro ⟨k, f, g, a, rfl, rfl, h⟩
    calc
      _ = Quot.mk (FaceRel X) ⟨k, X.map (face f).op x, a⟩ :=
        (Quot.sound (FaceRel.slide f x a)).symm
      _ = Quot.mk (FaceRel X) ⟨k, X.map (face g).op y, a⟩ :=
        congrArg (fun z => Quot.mk (FaceRel X) ⟨k, z, a⟩) h
      _ = _ := Quot.sound (FaceRel.slide g y a)

def mapCells {X Y : SimplicialSpace.{u}} (f : X ⟶ Y) : Cells X → Cells Y :=
  fun p => ⟨p.1, f.app _ p.2.1, p.2.2⟩

lemma continuous_mapCells {X Y : SimplicialSpace.{u}} (f : X ⟶ Y) :
    Continuous (mapCells f) := by
  apply continuous_sigma_iff.mpr
  intro n
  apply continuous_sigmaMk.comp
  exact ((f.app _).hom.continuous.comp continuous_fst).prodMk continuous_snd

lemma mapCells_relation {X Y : SimplicialSpace.{u}} (f : X ⟶ Y) {p q : Cells X}
    (h : FaceRel X p q) : FaceRel Y (mapCells f p) (mapCells f q) := by
  cases h with
  | slide g x w =>
    have e := ConcreteCategory.congr_hom (f.naturality (face g).op) x
    change f.app _ (X.map (face g).op x) = Y.map (face g).op (f.app _ x) at e
    dsimp [mapCells]
    rw [e]
    exact FaceRel.slide g _ w

def mapModel {X Y : SimplicialSpace.{u}} (f : X ⟶ Y) : Model X → Model Y :=
  Quot.map (mapCells f) (fun _ _ => mapCells_relation f)

lemma continuous_mapModel {X Y : SimplicialSpace.{u}} (f : X ⟶ Y) :
    Continuous (mapModel f) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_mapCells f))

lemma normalize_mapCells {X Y : SimplicialSpace.{u}} (f : X ⟶ Y) (p : Cells X) :
    normalize (mapCells f p) = mapCells f (normalize p) := by
  obtain ⟨n, x, w⟩ := p
  have e := ConcreteCategory.congr_hom (f.naturality (face (supportFace w)).op) x
  change f.app _ (X.map (face (supportFace w)).op x) =
    Y.map (face (supportFace w)).op (f.app _ x) at e
  dsimp [mapCells, normalize]
  rw [e]
lemma face_dim_le {k n : SemiSimplexCategory} (f : k ⟶ n) : k.len ≤ n.len := by
  have h := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv f).injective
  simpa using h

lemma finite_faces (k n : SemiSimplexCategory) : Finite (k ⟶ n) :=
  Finite.of_injective (fun f : k ⟶ n => vertexMap f)
    (fun _ _ e => SemiSimplexCategory.homEquiv.injective (DFunLike.coe_injective e))

lemma isClosed_cellEquality (X : SimplicialSpace.{u})
    [∀ k : SimplexCategoryᵒᵖ, T2Space (X.obj k)] (n m : SemiSimplexCategory) :
    IsClosed {p : Cell X n × Cell X m |
      Quot.mk (FaceRel X) ⟨n, p.1⟩ = Quot.mk (FaceRel X) ⟨m, p.2⟩} := by
  let weights (k : SemiSimplexCategory) (f : k ⟶ n) (g : k ⟶ m) :=
    fun a : stdSimplex ℝ (Fin (k.len + 1)) => (stdSimplex.map (vertexMap f) a,
      stdSimplex.map (vertexMap g) a)
  let cellSet (k : SemiSimplexCategory) (f : k ⟶ n) (g : k ⟶ m) :
      Set (Cell X n × Cell X m) :=
    {p | (p.1.2, p.2.2) ∈ Set.range (weights k f g)} ∩
      {p | X.map (face f).op p.1.1 = X.map (face g).op p.2.1}
  have eq :
      {p : Cell X n × Cell X m |
        Quot.mk (FaceRel X) ⟨n, p.1⟩ = Quot.mk (FaceRel X) ⟨m, p.2⟩} =
      ⋃ (i : Fin (n.len + 1)) (f : SemiSimplexCategory.mk i.val ⟶ n)
        (g : SemiSimplexCategory.mk i.val ⟶ m), cellSet _ f g := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨k, f, g, a, h₁, h₂, h₃⟩ := (eq_common_face ..).mp h
      obtain ⟨d⟩ := k
      exact ⟨⟨d, Nat.lt_succ_of_le (face_dim_le f)⟩, f, g,
        ⟨⟨a, Prod.ext h₁.symm h₂.symm⟩, h₃⟩⟩
    · rintro ⟨i, f, g, ⟨a, e⟩, h⟩
      exact (eq_common_face ..).mpr ⟨_, f, g, a,
        (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm, h⟩
  rw [eq]
  refine isClosed_iUnion_of_finite fun i => ?_
  let := finite_faces (SemiSimplexCategory.mk i.val) n
  let := finite_faces (SemiSimplexCategory.mk i.val) m
  refine isClosed_iUnion_of_finite fun f => isClosed_iUnion_of_finite fun g => ?_
  have hc : Continuous (weights (SemiSimplexCategory.mk i.val) f g) :=
    (stdSimplex.continuous_map _).prodMk (stdSimplex.continuous_map _)
  exact ((isCompact_range hc).isClosed.preimage (continuous_fst.snd.prodMk
    continuous_snd.snd)).inter (isClosed_eq
      ((X.map (face f).op).hom.continuous.comp continuous_fst.fst)
      ((X.map (face g).op).hom.continuous.comp continuous_snd.fst))


lemma splitCuts_before {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (j : Fin (n + 2)) (h : j.val ≤ i.val) :
    splitCuts w i s j = cumulative w j.val := by
  have hj : j < i.castSucc.succ := by
    change j.val < i.val + 1
    omega
  have e := splitCuts_succAbove w i s (j.castPred (Fin.ne_last_of_lt hj))
  rw [Fin.succAbove_castPred_of_lt _ _ hj] at e
  exact e

lemma splitCuts_after {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (j : Fin (n + 2)) (h : i.val + 1 < j.val) :
    splitCuts w i s j = cumulative w (j.val - 1) := by
  have hj : i.castSucc.succ < j := h
  have e := splitCuts_succAbove w i s (j.pred (Fin.ne_zero_of_lt hj))
  rw [Fin.succAbove_pred_of_lt _ _ hj] at e
  exact e

lemma splitWeight_left {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (h₀ : cumulative w i.val ≤ s) (h₁ : s ≤ cumulative w (i.val + 1)) :
    splitWeight w i s h₀ h₁ i.castSucc = s - cumulative w i.val := by
  change splitCuts w i s i.castSucc.succ - splitCuts w i s i.castSucc.castSucc = _
  rw [splitCuts_same, splitCuts_before _ _ _ _ (by rfl)]
  rfl

lemma splitWeight_right {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (h₀ : cumulative w i.val ≤ s) (h₁ : s ≤ cumulative w (i.val + 1)) :
    splitWeight w i s h₀ h₁ i.succ = cumulative w (i.val + 1) - s := by
  change splitCuts w i s i.succ.succ - splitCuts w i s i.succ.castSucc = _
  rw [Fin.castSucc_succ, splitCuts_same, splitCuts_after _ _ _ _ (by simp)]
  simp

lemma splitWeight_other {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (h₀ : cumulative w i.val ≤ s) (h₁ : s ≤ cumulative w (i.val + 1))
    (j : Fin n) (h : j ≠ i) :
    splitWeight w i s h₀ h₁ (i.succ.succAbove j) = w j := by
  rcases lt_or_gt_of_ne h with hj | hj
  · have ha : j.castSucc < i.succ := by
      change j.val < i.val + 1
      exact Nat.lt_succ_of_le (Nat.le_of_lt hj)
    rw [Fin.succAbove_of_castSucc_lt _ _ ha]
    change splitCuts w i s j.castSucc.succ - splitCuts w i s j.castSucc.castSucc = _
    rw [splitCuts_before _ _ _ _ (Nat.succ_le_of_lt hj),
      splitCuts_before _ _ _ _ (Nat.le_of_lt hj)]
    change cumulative w (j.val + 1) - cumulative w j.val = w j
    rw [prefix_step]
    ring
  · have ha : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hj
    rw [Fin.succAbove_of_le_castSucc _ _ ha]
    change splitCuts w i s j.succ.succ - splitCuts w i s j.succ.castSucc = _
    rw [splitCuts_after _ _ _ _ (by simpa using Nat.succ_lt_succ (Nat.lt_succ_of_lt hj)),
      splitCuts_after _ _ _ _ (by simpa using Nat.succ_lt_succ hj)]
    change cumulative w (j.val + 1 + 1 - 1) - cumulative w (j.val + 1 - 1) = w j
    simp only [Nat.add_sub_cancel]
    rw [prefix_step]
    ring

lemma splitWeight_succAbove {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (h₀ : cumulative w i.val ≤ s) (h₁ : s ≤ cumulative w (i.val + 1))
    (j : Fin n) :
    splitWeight w i s h₀ h₁ (i.succ.succAbove j) =
      if j = i then s - cumulative w i.val else w j := by
  split
  · subst j
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp), splitWeight_left]
  · exact splitWeight_other w i s h₀ h₁ j ‹_›

noncomputable def duplicateEmbedding {n m : ℕ} (f : Fin n ↪o Fin m) (i : Fin n) :
    Fin (n + 1) ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono
    (Fin.insertNth i.succ (α := fun _ => Fin (m + 1)) (f i).succ
      (fun j => (f i).succ.succAbove (f j))) <| by
    apply (Fin.strictMono_insertNth_iff _ _ _).mpr
    refine ⟨(Fin.strictMono_succAbove _).comp f.strictMono, ?_, ?_⟩
    · intro j hj
      apply (Fin.succAbove_lt_iff_castSucc_lt _ _).mpr
      change (f j).val < (f i).val + 1
      exact Nat.lt_succ_of_le (f.monotone (show j ≤ i from Nat.le_of_lt_succ hj))
    · intro j hj
      apply (Fin.lt_succAbove_iff_le_castSucc _ _).mpr
      change (f i).val + 1 ≤ (f j).val
      exact Nat.succ_le_of_lt (f.strictMono (show i < j from hj))

@[simp]
lemma duplicateEmbedding_succ {n m : ℕ} (f : Fin n ↪o Fin m) (i : Fin n) :
    duplicateEmbedding f i i.succ = (f i).succ :=
  show Fin.insertNth i.succ (α := fun _ => Fin (m + 1)) (f i).succ
    (fun j => (f i).succ.succAbove (f j)) i.succ = (f i).succ
  from Fin.insertNth_apply_same _ _ _

@[simp]
lemma duplicateEmbedding_succAbove {n m : ℕ} (f : Fin n ↪o Fin m) (i j : Fin n) :
    duplicateEmbedding f i (i.succ.succAbove j) = (f i).succ.succAbove (f j) :=
  show Fin.insertNth i.succ (α := fun _ => Fin (m + 1)) (f i).succ
    (fun j => (f i).succ.succAbove (f j)) (i.succ.succAbove j) = _
  from Fin.insertNth_apply_succAbove _ _ _ _

lemma duplicateEmbedding_comm {n m : ℕ} (f : Fin n ↪o Fin m) (i : Fin n)
    (j : Fin (n + 1)) :
    (f i).predAbove (duplicateEmbedding f i j) = f (i.predAbove j) := by
  rcases Fin.eq_self_or_eq_succAbove i.succ j with rfl | ⟨k, rfl⟩
  · simp
  · simp only [duplicateEmbedding_succAbove]
    rw [show (f i).predAbove ((f i).succ.succAbove (f k)) = f k from ?_,
      show i.predAbove (i.succ.succAbove k) = k from ?_]
    all_goals
      apply (Fin.strictMono_succAbove _).injective
      rw [Fin.succ_succAbove_predAbove]
      exact Fin.succAbove_ne _ _

lemma prefix_succ_eq_of_map {n m : ℕ} (f : Fin n ↪o Fin m) (w : stdSimplex ℝ (Fin n))
    (i : Fin n) :
    cumulative (stdSimplex.map f w) ((f i).val + 1) = cumulative w (i.val + 1) := by
  rw [prefix_step, prefix_step, prefix_eq_of_map f w i, map_at_image f.injective]

lemma duplicateEmbedding_weight {n m : ℕ} (f : Fin n ↪o Fin m) (w : stdSimplex ℝ (Fin n))
    (i : Fin n) (s : ℝ) (h₀ : cumulative w i.val ≤ s) (h₁ : s ≤ cumulative w (i.val + 1))
    (h₀' : cumulative (stdSimplex.map f w) (f i).val ≤ s)
    (h₁' : s ≤ cumulative (stdSimplex.map f w) ((f i).val + 1)) :
    stdSimplex.map (duplicateEmbedding f i) (splitWeight w i s h₀ h₁) =
      splitWeight (stdSimplex.map f w) (f i) s h₀' h₁' := by
  apply stdSimplex.ext
  funext j
  rcases Fin.eq_self_or_eq_succAbove (f i).succ j with rfl | ⟨k, rfl⟩
  · rw [← duplicateEmbedding_succ f i,
      map_at_image (duplicateEmbedding f i).injective, splitWeight_right,
      duplicateEmbedding_succ, splitWeight_right, prefix_succ_eq_of_map f w i]
  · by_cases hk : k ∈ Set.range f
    · obtain ⟨l, rfl⟩ := hk
      rw [← duplicateEmbedding_succAbove f i l, map_at_image (duplicateEmbedding f i).injective,
        splitWeight_succAbove, duplicateEmbedding_succAbove, splitWeight_succAbove,
        prefix_eq_of_map f w i, map_at_image f.injective]
      simp only [f.injective.eq_iff]
    · have hj : (f i).succ.succAbove k ∉ Set.range (duplicateEmbedding f i) := by
        rintro ⟨l, hl⟩
        rcases Fin.eq_self_or_eq_succAbove i.succ l with rfl | ⟨a, rfl⟩
        · rw [duplicateEmbedding_succ] at hl
          exact Fin.succAbove_ne _ _ hl.symm
        · rw [duplicateEmbedding_succAbove] at hl
          exact hk ⟨a, (Fin.strictMono_succAbove _).injective hl⟩
      have hne : k ≠ f i := fun h => hk ⟨i, h.symm⟩
      rw [map_off_image _ _ hj, splitWeight_succAbove, if_neg hne, map_off_image _ _ hk]

lemma splitWeight_at_right {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) :
    splitWeight w i (cumulative w (i.val + 1)) (prefix_mono w (Nat.le_succ _)) le_rfl =
      stdSimplex.map (Fin.succAboveOrderEmb i.succ) w := by
  apply stdSimplex.ext
  funext j
  rcases Fin.eq_self_or_eq_succAbove i.succ j with rfl | ⟨k, rfl⟩
  · rw [splitWeight_right, sub_self]
    exact (map_off_image _ _ (fun ⟨j, h⟩ => Fin.succAbove_ne _ _ h)).symm
  · rw [splitWeight_succAbove]
    change _ = stdSimplex.map (Fin.succAboveOrderEmb i.succ) w
      ((Fin.succAboveOrderEmb i.succ) k)
    rw [map_at_image (Fin.succAboveOrderEmb i.succ).injective]
    split
    · subst k
      rw [prefix_step]
      ring
    · rfl

lemma splitWeight_at_left {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) :
    splitWeight w i (cumulative w i.val) le_rfl (prefix_mono w (Nat.le_succ _)) =
      stdSimplex.map (Fin.succAboveOrderEmb i.castSucc) w := by
  apply stdSimplex.ext
  funext j
  rcases Fin.eq_self_or_eq_succAbove i.castSucc j with rfl | ⟨k, rfl⟩
  · rw [splitWeight_left, sub_self]
    exact (map_off_image _ _ (fun ⟨j, h⟩ => Fin.succAbove_ne _ _ h)).symm
  · change _ = stdSimplex.map (Fin.succAboveOrderEmb i.castSucc) w
      ((Fin.succAboveOrderEmb i.castSucc) k)
    rw [map_at_image (Fin.succAboveOrderEmb i.castSucc).injective]
    rcases lt_trichotomy k i with hk | rfl | hk
    · have he : i.castSucc.succAbove k = i.succ.succAbove k := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hk),
          Fin.succAbove_of_castSucc_lt _ _ (show k.val < i.val + 1 from Nat.lt_succ_of_lt hk)]
      rw [he]
      exact splitWeight_other _ _ _ _ _ _ (ne_of_lt hk)
    · rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, splitWeight_right, prefix_step]
      ring
    · have he : i.castSucc.succAbove k = i.succ.succAbove k := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hk.le),
          Fin.succAbove_of_le_castSucc _ _ (show i.val + 1 ≤ k.val from Nat.succ_le_of_lt hk)]
      rw [he]
      exact splitWeight_other _ _ _ _ _ _ (ne_of_gt hk)

lemma exists_cutPiece {n : ℕ} (w : stdSimplex ℝ (Fin n)) (s : unitInterval) :
    ∃ i : Fin n, (w, (s : ℝ)) ∈ cutPiece i := by
  have hn : 0 < n := by
    by_contra! h
    have e : n = 0 := by omega
    subst n
    simpa using stdSimplex.sum_eq_one w
  have hex : ∃ i : ℕ, i < n ∧ (s : ℝ) ≤ cumulative w (i + 1) := by
    refine ⟨n - 1, by omega, ?_⟩
    rw [show n - 1 + 1 = n by omega, prefix_full]
    exact s.prop.2
  let i : Fin n := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  refine ⟨i, ?_, (Nat.find_spec hex).2⟩
  change cumulative w (Nat.find hex) ≤ (s : ℝ)
  cases h : Nat.find hex with
  | zero =>
    rw [prefix_zero]
    exact s.prop.1
  | succ k =>
    apply le_of_lt
    by_contra! hk
    exact Nat.find_min hex (by omega) ⟨by have := i.isLt; change Nat.find hex < n at this; omega, hk⟩

def skipVertex (n : SemiSimplexCategory) (i : Fin (n.len + 2)) :
    n ⟶ SemiSimplexCategory.mk (n.len + 1) :=
  SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i)

noncomputable def insertOnPiece (X : SimplicialSpace.{u}) (n : SemiSimplexCategory)
    (p : Cell X n) (s : ℝ) (i : Fin (n.len + 1)) (h : (p.2, s) ∈ cutPiece i) :
    Model X :=
  Quot.mk _ ⟨SemiSimplexCategory.mk (n.len + 1), X.map (SimplexCategory.σ i).op p.1,
    splitWeight p.2 i s h.1 h.2⟩

lemma insertOnPiece_left (X : SimplicialSpace.{u}) (n : SemiSimplexCategory)
    (p : Cell X n) (i : Fin (n.len + 1))
    (h : (p.2, cumulative p.2 i.val) ∈ cutPiece i) :
    insertOnPiece X n p (cumulative p.2 i.val) i h = Quot.mk (FaceRel X) ⟨n, p⟩ := by
  unfold insertOnPiece
  rw [splitWeight_at_left]
  have e := (Quot.sound (FaceRel.slide (X := X) (skipVertex n i.castSucc)
    (X.map (SimplexCategory.σ i).op p.1) p.2)).symm
  change _ = Quot.mk (FaceRel X) ⟨_, p⟩
  apply e.trans
  have he : face (skipVertex n i.castSucc) ≫ SimplexCategory.σ i = 𝟙 (simplex n) :=
    SimplexCategory.δ_comp_σ_self
  have he' : X.map (SimplexCategory.σ i).op ≫ X.map (face (skipVertex n i.castSucc)).op =
      𝟙 (X.obj (op (simplex n))) := by
    erw [← Functor.map_comp, ← op_comp, he, op_id]
    exact X.map_id _
  have hp := ConcreteCategory.congr_hom he' p.1
  erw [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hp
  exact congrArg (fun z => Quot.mk (FaceRel X) ⟨n, z, p.2⟩) hp

lemma insertOnPiece_right (X : SimplicialSpace.{u}) (n : SemiSimplexCategory)
    (p : Cell X n) (i : Fin (n.len + 1))
    (h : (p.2, cumulative p.2 (i.val + 1)) ∈ cutPiece i) :
    insertOnPiece X n p (cumulative p.2 (i.val + 1)) i h = Quot.mk (FaceRel X) ⟨n, p⟩ := by
  unfold insertOnPiece
  rw [splitWeight_at_right]
  have e := (Quot.sound (FaceRel.slide (X := X) (skipVertex n i.succ)
    (X.map (SimplexCategory.σ i).op p.1) p.2)).symm
  apply e.trans
  have he : face (skipVertex n i.succ) ≫ SimplexCategory.σ i = 𝟙 (simplex n) :=
    SimplexCategory.δ_comp_σ_succ
  have he' : X.map (SimplexCategory.σ i).op ≫ X.map (face (skipVertex n i.succ)).op =
      𝟙 (X.obj (op (simplex n))) := by
    erw [← Functor.map_comp, ← op_comp, he, op_id]
    exact X.map_id _
  have hp := ConcreteCategory.congr_hom he' p.1
  erw [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hp
  exact congrArg (fun z => Quot.mk (FaceRel X) ⟨n, z, p.2⟩) hp

lemma insertOnPiece_eq_of_lt (X : SimplicialSpace.{u}) (n : SemiSimplexCategory)
    (p : Cell X n) (s : ℝ) {i j : Fin (n.len + 1)} (hij : i < j)
    (hi : (p.2, s) ∈ cutPiece i) (hj : (p.2, s) ∈ cutPiece j) :
    insertOnPiece X n p s i hi = insertOnPiece X n p s j hj := by
  have h := prefix_mono p.2 (show i.val + 1 ≤ j.val from hij)
  have h₁ : s = cumulative p.2 (i.val + 1) := le_antisymm hi.2 (h.trans hj.1)
  have h₂ : s = cumulative p.2 j.val := le_antisymm (hi.2.trans h) hj.1
  calc
    _ = Quot.mk (FaceRel X) ⟨n, p⟩ := by
      subst s
      exact insertOnPiece_right X n p i hi
    _ = _ := by
      revert hj
      rw [h₂]
      exact fun hj => (insertOnPiece_left X n p j hj).symm

noncomputable def insertOnChart (X : SimplicialSpace.{u}) (n : SemiSimplexCategory)
    (p : Cell X n) (s : unitInterval) : Model X :=
  insertOnPiece X n p s (exists_cutPiece p.2 s).choose (exists_cutPiece p.2 s).choose_spec

lemma insertOnChart_eq (X : SimplicialSpace.{u}) (n : SemiSimplexCategory)
    (p : Cell X n) (s : unitInterval) (i : Fin (n.len + 1)) (h : (p.2, (s : ℝ)) ∈ cutPiece i) :
    insertOnChart X n p s = insertOnPiece X n p s i h := by
  unfold insertOnChart
  have hh := (exists_cutPiece p.2 s).choose_spec
  rcases lt_trichotomy (exists_cutPiece p.2 s).choose i with hl | he | hg
  · exact insertOnPiece_eq_of_lt X n p s hl hh h
  · subst i
    rfl
  · exact (insertOnPiece_eq_of_lt X n p s hg h hh).symm

lemma continuous_insertOnChart (X : SimplicialSpace.{u}) (n : SemiSimplexCategory) :
    Continuous (fun p : Cell X n × unitInterval => insertOnChart X n p.1 p.2) := by
  let cov (i : Fin (n.len + 1)) : Set (Cell X n × unitInterval) :=
    (fun p => (p.1.2, (p.2 : ℝ))) ⁻¹' cutPiece i
  have hc : Continuous (fun p : Cell X n × unitInterval => (p.1.2, (p.2 : ℝ))) :=
    continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd)
  have hcov : ⋃ i, cov i = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact exists_cutPiece p.1.2 p.2
  refine (locallyFinite_of_finite cov).continuous hcov
    (fun i => (isClosed_cutPiece i).preimage hc) fun i => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  let g : cov i → cutPiece i := fun p => ⟨(p.val.1.2, p.val.2), p.prop⟩
  have hg : Continuous g := (hc.comp continuous_subtype_val).subtype_mk _
  have he (p : cov i) : insertOnChart X n p.val.1 p.val.2 =
      insertOnPiece X n p.val.1 p.val.2 i p.prop :=
    insertOnChart_eq X n p.val.1 p.val.2 i p.prop
  change Continuous (fun p : cov i => insertOnChart X n p.val.1 p.val.2)
  simp_rw [he]
  let f : cov i → Cell X (SemiSimplexCategory.mk (n.len + 1)) :=
    fun p => (X.map (SimplexCategory.σ i).op p.val.1.1, splitWeight p.val.1.2 i
      p.val.2 p.prop.1 p.prop.2)
  have hx : Continuous (fun p : cov i => p.val.1.1) := continuous_subtype_val.fst.fst
  have hf : Continuous f := ((X.map (SimplexCategory.σ i).op).hom.continuous.comp hx).prodMk
    ((continuous_splitWeight i).comp hg)
  exact continuous_quot_mk.comp
    ((continuous_sigmaMk (i := SemiSimplexCategory.mk (n.len + 1))).comp hf)

noncomputable def duplicateFace {n m : SemiSimplexCategory} (f : n ⟶ m) (i : Fin (n.len + 1)) :
    SemiSimplexCategory.mk (n.len + 1) ⟶ SemiSimplexCategory.mk (m.len + 1) :=
  SemiSimplexCategory.homEquiv.symm (duplicateEmbedding (SemiSimplexCategory.homEquiv f) i)

lemma duplicateFace_comm {n m : SemiSimplexCategory} (f : n ⟶ m) (i : Fin (n.len + 1)) :
    face (duplicateFace f i) ≫ SimplexCategory.σ (vertexMap f i) =
      SimplexCategory.σ i ≫ face f := by
  ext j : 3
  exact duplicateEmbedding_comm (SemiSimplexCategory.homEquiv f) i j

lemma insertOnChart_slide (X : SimplicialSpace.{u}) {n m : SemiSimplexCategory} (f : n ⟶ m)
    (x : X.obj (op (simplex m))) (w : stdSimplex ℝ (Fin (n.len + 1))) (s : unitInterval) :
    insertOnChart X n (X.map (face f).op x, w) s =
      insertOnChart X m (x, stdSimplex.map (vertexMap f) w) s := by
  obtain ⟨i, hi⟩ := exists_cutPiece w s
  have hj : (stdSimplex.map (vertexMap f) w, (s : ℝ)) ∈ cutPiece (vertexMap f i) := by
    change cumulative (stdSimplex.map (vertexMap f) w) (vertexMap f i).val ≤ (s : ℝ) ∧
      (s : ℝ) ≤ cumulative (stdSimplex.map (vertexMap f) w) ((vertexMap f i).val + 1)
    rw [prefix_eq_of_map (SemiSimplexCategory.homEquiv f) w i,
      prefix_succ_eq_of_map (SemiSimplexCategory.homEquiv f) w i]
    exact hi
  rw [insertOnChart_eq _ _ _ _ i hi, insertOnChart_eq _ _ _ _ (vertexMap f i) hj]
  unfold insertOnPiece
  have hw := duplicateEmbedding_weight (SemiSimplexCategory.homEquiv f) w i s
    hi.1 hi.2 hj.1 hj.2
  have hx : X.map (face (duplicateFace f i)).op
        (X.map (SimplexCategory.σ (vertexMap f i)).op x) =
      X.map (SimplexCategory.σ i).op (X.map (face f).op x) := by
    have e : X.map (SimplexCategory.σ (vertexMap f i)).op ≫
        X.map (face (duplicateFace f i)).op =
        X.map (face f).op ≫ X.map (SimplexCategory.σ i).op := by
      erw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, duplicateFace_comm]
      rfl
    have he := ConcreteCategory.congr_hom e x
    erw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at he
    exact he
  exact (congrArg₂ (fun y a => Quot.mk (FaceRel X) ⟨_, y, a⟩) hx.symm rfl).trans
    ((Quot.sound (FaceRel.slide (duplicateFace f i) _ _)).trans
      (congrArg (fun a => Quot.mk (FaceRel X) ⟨_, _, a⟩) hw))

noncomputable def insertCut {X : SimplicialSpace.{u}} (s : unitInterval) : Model X → Model X :=
  Quot.lift (fun p : Cells X => insertOnChart X p.1 p.2 s) (fun _ _ h => by
    cases h with
    | slide f x w => exact insertOnChart_slide X f x w s)

lemma continuous_insertCut (X : SimplicialSpace.{u}) :
    Continuous (fun p : unitInterval × Model X => insertCut p.1 p.2) := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  let h := Homeomorph.sigmaProdDistrib (X := Cell X) (Y := unitInterval)
  let g : (Σ i, Cell X i × unitInterval) → Model X :=
    fun ⟨i, p, s⟩ => insertOnChart X i p s
  have hg : Continuous g := continuous_sigma_iff.mpr (continuous_insertOnChart X)
  exact (hg.comp h.continuous).comp continuous_swap

abbrev terminalSimplicial : SimplicialSpace.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of PUnit.{u + 1})

noncomputable def prependWeight {n : ℕ} (t : unitInterval) (w : stdSimplex ℝ (Fin n)) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨Fin.cons (t : ℝ) (fun i => (1 - (t : ℝ)) * w i), by
    constructor
    · intro j
      refine Fin.cases t.prop.1 (fun i => ?_) j
      exact mul_nonneg (sub_nonneg.mpr t.prop.2) (stdSimplex.zero_le w i)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.mul_sum, stdSimplex.sum_eq_one w]
      ring⟩

lemma continuous_prependWeight {n : ℕ} :
    Continuous (fun p : unitInterval × stdSimplex ℝ (Fin n) => prependWeight p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  refine Fin.cases (continuous_subtype_val.comp continuous_fst) (fun i => ?_) j
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd)

def prependFace {n m : SemiSimplexCategory} (f : n ⟶ m) :
    SemiSimplexCategory.mk (n.len + 1) ⟶ SemiSimplexCategory.mk (m.len + 1) :=
  SemiSimplexCategory.homEquiv.symm <|
    OrderEmbedding.ofStrictMono (Fin.cons 0 (fun i => (vertexMap f i).succ)) <|
      Fin.strictMono_cons.mpr ⟨fun _ => Fin.succ_pos _, Fin.strictMono_succ.comp
        (SemiSimplexCategory.homEquiv f).strictMono⟩

@[simp]
lemma prependFace_zero {n m : SemiSimplexCategory} (f : n ⟶ m) :
    vertexMap (prependFace f) 0 = 0 := rfl

@[simp]
lemma prependFace_succ {n m : SemiSimplexCategory} (f : n ⟶ m) (i : Fin (n.len + 1)) :
    vertexMap (prependFace f) i.succ = (vertexMap f i).succ := rfl

lemma prependWeight_map {n m : SemiSimplexCategory} (f : n ⟶ m) (t : unitInterval)
    (w : stdSimplex ℝ (Fin (n.len + 1))) :
    stdSimplex.map (vertexMap (prependFace f)) (prependWeight t w) =
      prependWeight t (stdSimplex.map (vertexMap f) w) := by
  apply stdSimplex.ext
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · have e := map_at_image (f := vertexMap (prependFace f))
        (SemiSimplexCategory.homEquiv (prependFace f)).injective (prependWeight t w) 0
    rw [prependFace_zero] at e
    exact e
  · by_cases h : j ∈ Set.range (vertexMap f)
    · obtain ⟨i, rfl⟩ := h
      have e := map_at_image (f := vertexMap (prependFace f))
        (SemiSimplexCategory.homEquiv (prependFace f)).injective
        (prependWeight t w) i.succ
      rw [prependFace_succ] at e
      rw [e]
      change (1 - (t : ℝ)) * w i =
        (1 - (t : ℝ)) * stdSimplex.map (vertexMap f) w (vertexMap f i)
      rw [map_at_image (SemiSimplexCategory.homEquiv f).injective]
    · have hj : j.succ ∉ Set.range (vertexMap (prependFace f)) := by
        rintro ⟨i, hi⟩
        refine Fin.cases ?_ (fun k => ?_) i hi
        · intro hz
          exact Fin.succ_ne_zero j ((prependFace_zero f).symm.trans hz).symm
        · intro hk
          exact h ⟨k, Fin.succ_injective _ (by simpa only [prependFace_succ] using hk)⟩
      rw [map_off_image _ _ hj]
      change _ = (1 - (t : ℝ)) * stdSimplex.map (vertexMap f) w j
      rw [map_off_image _ _ h, mul_zero]

noncomputable def prependCell (t : unitInterval) (p : Cells terminalSimplicial.{u}) :
    Cells terminalSimplicial.{u} :=
  ⟨SemiSimplexCategory.mk (p.1.len + 1), PUnit.unit, prependWeight t p.2.2⟩

noncomputable def prependPoint (t : unitInterval) : Model terminalSimplicial.{u} →
    Model terminalSimplicial.{u} :=
  Quot.lift (fun p => Quot.mk _ (prependCell t p)) (fun _ _ h => by
    cases h with
    | slide f x w =>
      rename_i n m
      change Quot.mk (FaceRel terminalSimplicial.{u})
          ⟨SemiSimplexCategory.mk (n.len + 1), PUnit.unit, prependWeight t w⟩ =
        Quot.mk (FaceRel terminalSimplicial.{u})
          ⟨SemiSimplexCategory.mk (m.len + 1), PUnit.unit,
            prependWeight t (stdSimplex.map (vertexMap f) w)⟩
      rw [← prependWeight_map]
      exact Quot.sound (FaceRel.slide (X := terminalSimplicial.{u}) (prependFace f) PUnit.unit (prependWeight t w)))

lemma continuous_prependPoint :
    Continuous (fun p : unitInterval × Model terminalSimplicial.{u} =>
      prependPoint p.1 p.2) := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  let h := (Homeomorph.sigmaProdDistrib (X := Cell terminalSimplicial.{u})
    (Y := unitInterval))
  suffices h' : Continuous (fun p : (Cells terminalSimplicial.{u}) × unitInterval =>
      Quot.mk (FaceRel terminalSimplicial.{u}) (prependCell p.2 p.1)) from
    h'.comp continuous_swap
  let g : (Σ i, Cell terminalSimplicial.{u} i × unitInterval) →
      Model terminalSimplicial.{u} := fun ⟨i, p, t⟩ =>
    Quot.mk _ (prependCell t ⟨i, p⟩)
  have hg : Continuous g := by
    apply continuous_sigma_iff.mpr
    intro n
    apply continuous_quot_mk.comp
    let f : Cell terminalSimplicial.{u} n × unitInterval →
        Cell terminalSimplicial.{u} (SemiSimplexCategory.mk (n.len + 1)) :=
      fun p => (PUnit.unit, prependWeight p.2 p.1.2)
    have hf : Continuous f := continuous_const.prodMk (continuous_prependWeight.comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    exact (continuous_sigmaMk (i := SemiSimplexCategory.mk (n.len + 1))).comp hf
  convert hg.comp h.continuous using 1
  funext p
  rcases p with ⟨⟨n, p⟩, t⟩
  simp only [Function.comp_apply, h, Homeomorph.sigmaProdDistrib_apply]
  rfl

def prependInclusion (n : SemiSimplexCategory) : n ⟶ SemiSimplexCategory.mk (n.len + 1) :=
  SemiSimplexCategory.homEquiv.symm (Fin.succOrderEmb (n.len + 1))

lemma prependWeight_zero (n : SemiSimplexCategory) (w : stdSimplex ℝ (Fin (n.len + 1))) :
    prependWeight 0 w = stdSimplex.map (vertexMap (prependInclusion n)) w := by
  apply stdSimplex.ext
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change 0 = stdSimplex.map (vertexMap (prependInclusion n)) w 0
    symm
    exact map_off_image _ _ (fun ⟨i, h⟩ => Fin.succ_ne_zero i h)
  · change (1 - (0 : ℝ)) * w i =
      stdSimplex.map (vertexMap (prependInclusion n)) w (vertexMap (prependInclusion n) i)
    rw [map_at_image (SemiSimplexCategory.homEquiv (prependInclusion n)).injective]
    ring

def terminalBase : Model terminalSimplicial.{u} :=
  Quot.mk _ ⟨SemiSimplexCategory.mk 0, PUnit.unit, stdSimplex.vertex 0⟩

def firstVertex (n : SemiSimplexCategory) : SemiSimplexCategory.mk 0 ⟶ n := by
  let f : Fin 1 ↪o Fin (n.len + 1) :=
    OrderEmbedding.ofStrictMono (fun _ : Fin 1 => 0)
      (fun i j h => (not_lt_of_ge (le_of_eq (Subsingleton.elim j i)) h).elim)
  exact SemiSimplexCategory.homEquiv.symm f

lemma prependWeight_one (n : SemiSimplexCategory) (w : stdSimplex ℝ (Fin (n.len + 1))) :
    prependWeight 1 w =
      stdSimplex.map (vertexMap (firstVertex (SemiSimplexCategory.mk (n.len + 1))))
        (stdSimplex.vertex 0) := by
  apply stdSimplex.ext
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · have h := map_at_image
      (f := vertexMap (firstVertex (SemiSimplexCategory.mk (n.len + 1))))
      (SemiSimplexCategory.homEquiv _).injective (stdSimplex.vertex (0 : Fin 1)) 0
    change (stdSimplex.map _ (stdSimplex.vertex 0)) 0 = _ at h
    change 1 = _
    rw [h]
    change 1 = (stdSimplex.vertex (0 : Fin 1) : Fin 1 → ℝ) 0
    simp
  · have e := map_off_image
      (vertexMap (firstVertex (SemiSimplexCategory.mk (n.len + 1)))) (stdSimplex.vertex 0)
      (j := i.succ) (fun ⟨a, h⟩ => Fin.succ_ne_zero i h.symm)
    change (1 - (1 : ℝ)) * w i = _
    rw [e]
    ring

@[simp]
lemma prependPoint_zero (p : Model terminalSimplicial.{u}) : prependPoint 0 p = p := by
  induction p using Quot.ind with
  | mk q =>
    obtain ⟨n, x, w⟩ := q
    change Quot.mk (FaceRel terminalSimplicial.{u})
      ⟨SemiSimplexCategory.mk (n.len + 1), PUnit.unit, prependWeight 0 w⟩ = _
    rw [prependWeight_zero]
    exact (Quot.sound (FaceRel.slide (X := terminalSimplicial.{u}) (prependInclusion n)
      PUnit.unit w)).symm

@[simp]
lemma prependPoint_one (p : Model terminalSimplicial.{u}) :
    prependPoint 1 p = terminalBase.{u} := by
  induction p using Quot.ind with
  | mk q =>
    obtain ⟨n, x, w⟩ := q
    change Quot.mk (FaceRel terminalSimplicial.{u})
      ⟨SemiSimplexCategory.mk (n.len + 1), PUnit.unit, prependWeight 1 w⟩ = _
    rw [prependWeight_one]
    exact (Quot.sound (FaceRel.slide (X := terminalSimplicial.{u})
      (firstVertex (SemiSimplexCategory.mk (n.len + 1))) PUnit.unit (stdSimplex.vertex 0))).symm

noncomputable def terminalContraction :
    ContinuousMap.Homotopy (ContinuousMap.id (Model terminalSimplicial.{u}))
      (.const _ terminalBase.{u}) where
  toFun p := prependPoint p.1 p.2
  continuous_toFun := continuous_prependPoint
  map_zero_left := prependPoint_zero
  map_one_left := prependPoint_one


noncomputable def modelCuts {X : SimplicialSpace.{u}} : Model X → Finset ℝ :=
  Quot.lift (fun p : Cells X => cuts p.2.2) (fun _ _ h => by
    cases h with
    | slide f x w => exact (cuts_map (SemiSimplexCategory.homEquiv f) w).symm)

@[simp]
lemma modelCuts_mapModel {X Y : SimplicialSpace.{u}} (f : X ⟶ Y) (p : Model X) :
    modelCuts (mapModel f p) = modelCuts p := by
  induction p using Quot.ind with
  | mk p => rfl

lemma modelCuts_insertCut {X : SimplicialSpace.{u}} (s : unitInterval) (p : Model X) :
    modelCuts (insertCut s p) = open Classical in insert (s : ℝ) (modelCuts p) := by
  induction p using Quot.ind with
  | mk p =>
    rcases p with ⟨n, x, w⟩
    obtain ⟨i, hi⟩ := exists_cutPiece w s
    change modelCuts (insertOnChart X n (x, w) s) = _
    rw [insertOnChart_eq X n (x, w) s i hi]
    exact cuts_splitWeight w i s hi.1 hi.2

lemma insertCut_eq_self {X : SimplicialSpace.{u}} (s : unitInterval) (p : Model X)
    (hs : (s : ℝ) ∈ modelCuts p) : insertCut s p = p := by
  induction p using Quot.ind with
  | mk p =>
    rcases p with ⟨n, x, w⟩
    change (s : ℝ) ∈ cuts w at hs
    obtain ⟨k, hk⟩ := mem_cuts.mp hs
    change insertOnChart X n (x, w) s = _
    by_cases hk' : k < n.len + 1
    · let i : Fin (n.len + 1) := ⟨k, hk'⟩
      have e : (s : ℝ) = cumulative w i.val := hk.2.symm
      have hi : (w, (s : ℝ)) ∈ cutPiece i := by
        change cumulative w i.val ≤ (s : ℝ) ∧ (s : ℝ) ≤ cumulative w (i.val + 1)
        rw [e]
        exact ⟨le_rfl, prefix_mono w (Nat.le_succ _)⟩
      rw [insertOnChart_eq X n (x, w) s i hi]
      revert hi
      show ∀ hi, insertOnPiece X n (x, w) (s : ℝ) i hi = _
      rw [e]
      exact insertOnPiece_left X n (x, w) i
    · let i : Fin (n.len + 1) := Fin.last n.len
      have e : (s : ℝ) = cumulative w (i.val + 1) := by
        have h : k = i.val + 1 := by
          change k = n.len + 1
          omega
        exact hk.2.symm.trans (congrArg (cumulative w) h)
      have hi : (w, (s : ℝ)) ∈ cutPiece i := by
        change cumulative w i.val ≤ (s : ℝ) ∧ (s : ℝ) ≤ cumulative w (i.val + 1)
        rw [e]
        exact ⟨prefix_mono w (Nat.le_succ _), le_rfl⟩
      rw [insertOnChart_eq X n (x, w) s i hi]
      revert hi
      show ∀ hi, insertOnPiece X n (x, w) (s : ℝ) i hi = _
      rw [e]
      exact insertOnPiece_right X n (x, w) i

lemma mapModel_insertCut {X Y : SimplicialSpace.{u}} (f : X ⟶ Y) (s : unitInterval)
    (p : Model X) : mapModel f (insertCut s p) = insertCut s (mapModel f p) := by
  induction p using Quot.ind with
  | mk p =>
    rcases p with ⟨n, x, w⟩
    obtain ⟨i, hi⟩ := exists_cutPiece w s
    change mapModel f (insertOnChart X n (x, w) s) =
      insertOnChart Y n (f.app _ x, w) s
    rw [insertOnChart_eq X n (x, w) s i hi, insertOnChart_eq Y n (f.app _ x, w) s i hi]
    have e := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ i).op) x
    change f.app _ (X.map (SimplexCategory.σ i).op x) =
      Y.map (SimplexCategory.σ i).op (f.app _ x) at e
    exact congrArg (fun y => Quot.mk (FaceRel Y) ⟨SemiSimplexCategory.mk (n.len + 1), y,
      splitWeight w i s hi.1 hi.2⟩) e


lemma cumulative_strict_of_pos {n : ℕ} {w : stdSimplex ℝ (Fin n)}
    (hw : ∀ i, 0 < w i) : StrictMono (cutVector w) := by
  intro i j hij
  have h : i.val < j.val := hij
  have h' : i.val < n := by omega
  let k : Fin n := ⟨i.val, h'⟩
  exact lt_of_lt_of_le (show cumulative w k.val < cumulative w (k.val + 1) by
    rw [prefix_step]; exact lt_add_of_pos_right _ (hw k)) (prefix_mono w (show i.val + 1 ≤ j.val by omega))

lemma cuts_card_of_pos {n : ℕ} {w : stdSimplex ℝ (Fin n)}
    (hw : ∀ i, 0 < w i) : (cuts w).card = n + 1 := by
  classical
  change (Finset.univ.image (cutVector w)).card = n + 1
  rw [Finset.card_image_of_injective _ (cumulative_strict_of_pos hw).injective, Finset.card_univ, Fintype.card_fin]

lemma eq_weights_of_cuts {n : ℕ} {w z : stdSimplex ℝ (Fin n)}
    (hw : ∀ i, 0 < w i) (hz : ∀ i, 0 < z i) (e : cuts w = cuts z) : w = z := by
  apply simplex_eq_of_cumulative
  intro k hk
  have e₁ := (cuts w).orderEmbOfFin_unique (cuts_card_of_pos hw)
    (fun i => mem_cuts.mpr ⟨i.val, by omega, rfl⟩) (cumulative_strict_of_pos hw)
  have e₂ := (cuts w).orderEmbOfFin_unique (cuts_card_of_pos hw)
    (f := cutVector z) (fun i => e ▸ mem_cuts.mpr ⟨i.val, by omega, rfl⟩)
    (cumulative_strict_of_pos hz)
  exact congrFun (e₁.trans e₂.symm) ⟨k, by omega⟩

abbrev vertexHom {n m : SemiSimplexCategory} (f : simplex n ⟶ simplex m) :
    Fin (n.len + 1) → Fin (m.len + 1) := f.toOrderHom

def IntervalRefines {n m : ℕ} (v : stdSimplex ℝ (Fin n)) (w : stdSimplex ℝ (Fin m))
    (f : Fin n → Fin m) : Prop :=
  ∀ i, cumulative w (f i).val ≤ cumulative v i.val ∧
    cumulative v (i.val + 1) ≤ cumulative w ((f i).val + 1)

lemma IntervalRefines.trans {n m k : ℕ} {v : stdSimplex ℝ (Fin n)}
    {w : stdSimplex ℝ (Fin m)} {z : stdSimplex ℝ (Fin k)}
    {f : Fin n → Fin m} {g : Fin m → Fin k} (h : IntervalRefines v w f)
    (h' : IntervalRefines w z g) : IntervalRefines v z (g ∘ f) :=
  fun i => ⟨(h' (f i)).1.trans (h i).1, (h i).2.trans (h' (f i)).2⟩

lemma intervalRefines_face {n m : ℕ} (f : Fin n ↪o Fin m) (v : stdSimplex ℝ (Fin n)) :
    IntervalRefines v (stdSimplex.map f v) f := by
  intro i
  rw [prefix_eq_of_map, prefix_succ_eq_of_map]
  exact ⟨le_rfl, le_rfl⟩

lemma intervalRefines_unique {n m : ℕ} {v : stdSimplex ℝ (Fin n)} {w : stdSimplex ℝ (Fin m)}
    {f g : Fin n → Fin m} (h : IntervalRefines v w f) (h' : IntervalRefines v w g)
    (hv : ∀ i, 0 < v i) : f = g := by
  funext i
  have hpos : cumulative v i.val < cumulative v (i.val + 1) := by
    rw [prefix_step]
    exact lt_add_of_pos_right _ (hv i)
  rcases lt_trichotomy (f i) (g i) with hlt | heq | hlt
  · have hc := prefix_mono w (show (f i).val + 1 ≤ (g i).val from hlt)
    linarith [(h i).2, (h' i).1]
  · exact heq
  · have hc := prefix_mono w (show (g i).val + 1 ≤ (f i).val from hlt)
    linarith [(h' i).2, (h i).1]

lemma split_refines {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin n) (s : ℝ)
    (h₀ : cumulative w i.val ≤ s) (h₁ : s ≤ cumulative w (i.val + 1)) :
    IntervalRefines (splitWeight w i s h₀ h₁) w (i.predAbove) := by
  intro j
  change _ ≤ cumulative (splitWeight w i s h₀ h₁) j.castSucc.val ∧
    cumulative (splitWeight w i s h₀ h₁) j.succ.val ≤ _
  rw [cumulative_splitWeight, cumulative_splitWeight]
  by_cases h : j ≤ i.castSucc
  · rw [Fin.predAbove_of_le_castSucc _ _ h, splitCuts_before _ _ _ _ h]
    change cumulative w j.val ≤ cumulative w j.val ∧
      splitCuts w i s j.succ ≤ cumulative w (j.val + 1)
    refine ⟨le_rfl, ?_⟩
    rcases lt_or_eq_of_le h with he | rfl
    · rw [splitCuts_before _ _ _ _ (by exact he)]
      exact le_rfl
    · rwa [splitCuts_same]
  · have hj : i.val < j.val := Nat.lt_of_not_ge h
    rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge h),
      splitCuts_after w i s j.succ (by change i.val + 1 < j.val + 1; omega)]
    change cumulative w (j.val - 1) ≤ splitCuts w i s j.castSucc ∧
      cumulative w (j.val + 1 - 1) ≤ cumulative w (j.val - 1 + 1)
    refine ⟨?_, by simp [Nat.sub_add_cancel (show 1 ≤ j.val by omega)]⟩
    by_cases he : j.val = i.val + 1
    · have hindex : j.castSucc = i.castSucc.succ := Fin.ext he
      rw [hindex, splitCuts_same, he, Nat.add_sub_cancel]
      exact h₀
    · rw [splitCuts_after _ _ _ _ (by exact Nat.lt_of_le_of_ne hj (Ne.symm he))]
      exact le_rfl

def Refines (X : SimplicialSpace.{u}) {n : SemiSimplexCategory} (x : X.obj (op (simplex n)))
    (w : stdSimplex ℝ (Fin (n.len + 1))) (p : Model X) : Prop :=
  ∃ (m : SemiSimplexCategory) (f : simplex m ⟶ simplex n)
    (v : stdSimplex ℝ (Fin (m.len + 1))),
    IntervalRefines v w (vertexHom f) ∧
    p = Quot.mk (FaceRel X) ⟨m, X.map f.op x, v⟩

lemma refines_refl (X : SimplicialSpace.{u}) (p : Cells X) :
    Refines X p.2.1 p.2.2 (Quot.mk (FaceRel X) p) := by
  obtain ⟨n, x, w⟩ := p
  refine ⟨n, 𝟙 _, w, fun i => ⟨le_rfl, le_rfl⟩, ?_⟩
  simp

lemma Refines.insertCut {X : SimplicialSpace.{u}} {n : SemiSimplexCategory}
    {x : X.obj (op (simplex n))} {w : stdSimplex ℝ (Fin (n.len + 1))} {p : Model X}
    (h : Refines X x w p) (s : unitInterval) : Refines X x w (insertCut s p) := by
  obtain ⟨m, f, v, hf, rfl⟩ := h
  obtain ⟨i, hi⟩ := exists_cutPiece v s
  change Refines X x w (insertOnChart X m (X.map f.op x, v) s)
  rw [insertOnChart_eq _ _ _ _ i hi]
  refine ⟨SemiSimplexCategory.mk (m.len + 1), SimplexCategory.σ i ≫ f,
    splitWeight v i s hi.1 hi.2, (split_refines v i s hi.1 hi.2).trans hf, ?_⟩
  unfold insertOnPiece
  erw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  rfl

lemma Refines.positive {X : SimplicialSpace.{u}} {n : SemiSimplexCategory}
    {x : X.obj (op (simplex n))} {w : stdSimplex ℝ (Fin (n.len + 1))} {p : Model X}
    (h : Refines X x w p) :
    ∃ (m : SemiSimplexCategory) (f : simplex m ⟶ simplex n)
      (v : stdSimplex ℝ (Fin (m.len + 1))), (∀ i, 0 < v i) ∧
      IntervalRefines v w (vertexHom f) ∧ p = Quot.mk (FaceRel X) ⟨m, X.map f.op x, v⟩ := by
  obtain ⟨m, f, v, hf, rfl⟩ := h
  refine ⟨supportDim v, face (supportFace v) ≫ f, supportWeights v, supportWeights_pos v, ?_, ?_⟩
  · have e := intervalRefines_face (SemiSimplexCategory.homEquiv (supportFace v)) (supportWeights v)
    rw [map_supportWeights] at e
    exact e.trans hf
  · simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (normal_represents _).symm

lemma Refines.eq_of_cuts {X : SimplicialSpace.{u}} {n : SemiSimplexCategory}
    {x : X.obj (op (simplex n))} {w : stdSimplex ℝ (Fin (n.len + 1))} {p q : Model X}
    (hp : Refines X x w p) (hq : Refines X x w q) (hc : modelCuts p = modelCuts q) : p = q := by
  obtain ⟨m, f, v, hv, hf, rfl⟩ := hp.positive
  obtain ⟨k, g, z, hz, hg, rfl⟩ := hq.positive
  change cuts v = cuts z at hc
  have e : m = k := by
    apply SemiSimplexCategory.ext
    have h := congrArg Finset.card hc
    rw [cuts_card_of_pos hv, cuts_card_of_pos hz] at h
    omega
  subst k
  have h := eq_weights_of_cuts hv hz hc
  subst z
  have e : f = g := SimplexCategory.Hom.ext _ _ (DFunLike.coe_injective (intervalRefines_unique hf hg hv))
  rw [e]



noncomputable def refineList {X : SimplicialSpace.{u}} (l : List unitInterval) (p : Model X) :
    Model X := l.foldr insertCut p

lemma modelCuts_refineList {X : SimplicialSpace.{u}} (l : List unitInterval) (p : Model X) :
    modelCuts (refineList l p) =
      open Classical in (l.map ((↑) : unitInterval → ℝ)).toFinset ∪ modelCuts p := by
  classical
  induction l with
  | nil => simp [refineList]
  | cons s l ih =>
    change modelCuts (insertCut s (refineList l p)) = _
    rw [modelCuts_insertCut, ih]
    simp

lemma Refines.refineList {X : SimplicialSpace.{u}} {n : SemiSimplexCategory}
    {x : X.obj (op (simplex n))} {w : stdSimplex ℝ (Fin (n.len + 1))} {p : Model X}
    (hp : Refines X x w p) (l : List unitInterval) : Refines X x w (refineList l p) := by
  induction l with
  | nil => exact hp
  | cons s l ih => exact ih.insertCut s

lemma refineList_eq {X : SimplicialSpace.{u}} {l l' : List unitInterval}
    (h : l.toFinset = l'.toFinset) (p : Model X) : refineList l p = refineList l' p := by
  classical
  induction p using Quot.ind with
  | mk p =>
    apply ((refines_refl X p).refineList l).eq_of_cuts ((refines_refl X p).refineList l')
    rw [modelCuts_refineList, modelCuts_refineList]
    congr 1
    ext c
    simpa only [List.mem_toFinset, List.mem_map] using
      (show (∃ s ∈ l.toFinset, (s : ℝ) = c) ↔ (∃ s ∈ l'.toFinset, (s : ℝ) = c) by rw [h])

lemma refineList_eq_self {X : SimplicialSpace.{u}} (l : List unitInterval) (p : Model X)
    (h : ∀ s ∈ l, (s : ℝ) ∈ modelCuts p) : refineList l p = p := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change insertCut s (refineList l p) = p
    rw [ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    exact insertCut_eq_self s p (h s (List.mem_cons_self ..))

lemma mapModel_refineList {X Y : SimplicialSpace.{u}} (f : X ⟶ Y)
    (l : List unitInterval) (p : Model X) :
    mapModel f (refineList l p) = refineList l (mapModel f p) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change mapModel f (insertCut s (refineList l p)) = insertCut s (refineList l (mapModel f p))
    rw [mapModel_insertCut, ih]

set_option maxHeartbeats 1000000 in
lemma continuous_refineList {A : Type v} [TopologicalSpace A] (X : SimplicialSpace.{u})
    (l : List C(A, unitInterval)) (f : C(A, Model X)) :
    Continuous (fun a => refineList (l.map (fun g => g a)) (f a)) := by
  induction l with
  | nil => exact f.continuous
  | cons s l ih =>
    exact (continuous_insertCut X).comp (s.continuous.prodMk ih)

noncomputable def cutTime {n : ℕ} (w : stdSimplex ℝ (Fin n)) (i : Fin (n + 1)) : unitInterval :=
  ⟨cumulative w i.val, by
    constructor
    · simpa only [prefix_zero] using prefix_mono w (Nat.zero_le i.val)
    · simpa only [prefix_full] using prefix_mono w (show i.val ≤ n by omega)⟩

lemma continuous_cutTime {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun w : stdSimplex ℝ (Fin n) => cutTime w i) :=
  (continuous_prefix _).subtype_mk _

lemma modelCuts_mem_unitInterval {X : SimplicialSpace.{u}} (p : Model X)
    {s : ℝ} (hs : s ∈ modelCuts p) : s ∈ unitInterval := by
  induction p using Quot.ind with
  | mk p =>
    obtain ⟨n, x, w⟩ := p
    change s ∈ cuts w at hs
    obtain ⟨k, hk, rfl⟩ := mem_cuts.mp hs
    exact (cutTime w ⟨k, by omega⟩).prop

lemma modelCuts_zero {X : SimplicialSpace.{u}} (p : Model X) : 0 ∈ modelCuts p := by
  induction p using Quot.ind with
  | mk p => exact mem_cuts.mpr ⟨0, Nat.zero_le _, prefix_zero _⟩

noncomputable def scaleTime (t s : unitInterval) : unitInterval :=
  ⟨(t : ℝ) * (s : ℝ), unitInterval.mul_mem t.prop s.prop⟩

lemma continuous_scaleTime : Continuous (fun p : unitInterval × unitInterval => scaleTime p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

noncomputable def allCuts {J : Type u} [Fintype J] {X : J → SimplicialSpace.{u}}
    (q : ∀ j, Model (X j)) : Finset ℝ :=
  open Classical in Finset.univ.biUnion (fun j => modelCuts (q j))

noncomputable def movingCuts {J : Type u} [Fintype J] {X : J → SimplicialSpace.{u}}
    (t : unitInterval) (q : ∀ j, Model (X j)) : Finset unitInterval :=
  open Classical in (allCuts q).attach.image (fun s =>
    scaleTime t ⟨s.1, by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp s.prop
      exact modelCuts_mem_unitInterval (q j) hj⟩)

lemma mem_movingCuts {J : Type u} [Fintype J] {X : J → SimplicialSpace.{u}}
    (t : unitInterval) (q : ∀ j, Model (X j)) (s : unitInterval) :
    s ∈ movingCuts t q ↔ ∃ (j : J) (c : unitInterval), (c : ℝ) ∈ modelCuts (q j) ∧ scaleTime t c = s := by
  classical
  unfold movingCuts
  constructor
  · rintro h
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hc
    exact ⟨j, ⟨c, modelCuts_mem_unitInterval (q j) hj⟩, hj, rfl⟩
  · rintro ⟨j, c, hc, rfl⟩
    exact Finset.mem_image.mpr
      ⟨⟨c, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hc⟩⟩, Finset.mem_attach _ _, rfl⟩

noncomputable def refineFamily {J : Type u} [Fintype J] {X : J → SimplicialSpace.{u}}
    (t : unitInterval) (q : ∀ j, Model (X j)) (j : J) : Model (X j) :=
  refineList (movingCuts t q).toList (q j)

lemma refineFamily_zero {J : Type u} [Fintype J] {X : J → SimplicialSpace.{u}}
    (q : ∀ j, Model (X j)) (j : J) : refineFamily 0 q j = q j := by
  apply refineList_eq_self
  intro s hs
  obtain ⟨i, c, hc, rfl⟩ := (mem_movingCuts 0 q s).mp (Finset.mem_toList.mp hs)
  simpa [scaleTime] using modelCuts_zero (q j)

lemma refineFamily_eq_self {J : Type u} [Fintype J] {X : J → SimplicialSpace.{u}}
    (q : ∀ j, Model (X j)) (j : J) (h : ∀ i, modelCuts (q i) = modelCuts (q j)) :
    refineFamily 1 q j = q j := by
  apply refineList_eq_self
  intro s hs
  obtain ⟨i, c, hc, rfl⟩ := (mem_movingCuts 1 q s).mp (Finset.mem_toList.mp hs)
  simpa [scaleTime, h i] using hc

lemma modelCuts_refineFamily_one {J : Type u} [Fintype J] {X : J → SimplicialSpace.{u}}
    (q : ∀ j, Model (X j)) (j : J) : modelCuts (refineFamily 1 q j) = allCuts q := by
  classical
  unfold refineFamily
  rw [modelCuts_refineList]
  have h : ((movingCuts 1 q).toList.map ((↑) : unitInterval → ℝ)).toFinset = allCuts q := by
    ext c
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, mem_movingCuts]
    constructor
    · rintro ⟨s, ⟨i, t, ht, rfl⟩, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa [scaleTime] using ht⟩
    · intro hc
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
      let s : unitInterval := ⟨c, modelCuts_mem_unitInterval (q i) hi⟩
      exact ⟨s, ⟨i, s, hi, Subtype.ext (by simp [scaleTime])⟩, rfl⟩
  rw [h, Finset.union_eq_left.mpr]
  intro c hc
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hc⟩



lemma mapModel_id (X : SimplicialSpace.{u}) (p : Model X) : mapModel (𝟙 X) p = p := by
  induction p using Quot.ind
  rfl

lemma mapModel_comp {X Y Z : SimplicialSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (p : Model X) :
    mapModel (f ≫ g) p = mapModel g (mapModel f p) := by
  induction p using Quot.ind
  rfl

lemma modelToFat_natural {X Y : SimplicialSpace.{u}} (f : X ⟶ Y) (p : Model X) :
    modelToFat Y (mapModel f p) = fatRealization.map f (modelToFat X p) := by
  induction p using Quot.ind with
  | mk q =>
    obtain ⟨n, x, w⟩ := q
    change ι Y n (f.app _ x, w) = fatRealization.map f (ι X n (x, w))
    let B := (whiskeringLeft _ _ _).obj SemiSimplexCategory.toSimplexCategory.op ⋙
      (whiskeringRight _ _ _).obj
        (prod.functor ⋙ (whiskeringLeft _ _ _).obj
          (SemiSimplexCategory.toSimplexCategory ⋙ SimplexCategory.toTop))
    let α : bifunctor X ⟶ bifunctor Y := B.map f
    have hc : fatRealization.map f = coend.map α := rfl
    have h : ι X n ≫ fatRealization.map f =
        TopCat.ofHom ⟨fun p : Cell X n => ((f.app _) p.1, p.2),
          ((f.app _).hom.continuous.comp continuous_fst).prodMk continuous_snd⟩ ≫ ι Y n := by
      unfold ι
      erw [hc, Category.assoc, coend.ι_map, ← Category.assoc, ← Category.assoc]
      congr 1
      change (liftCell X n).hom ≫ Limits.prod.map (f.app _) (𝟙 _) = _
      apply Limits.prod.hom_ext
      · erw [Category.assoc, Limits.prod.map_fst, ← Category.assoc, mixedCell_hom_fst,
          Category.assoc, mixedCell_hom_fst]
        rfl
      · erw [Category.assoc, Limits.prod.map_snd, Category.comp_id, mixedCell_hom_snd,
          Category.assoc, mixedCell_hom_snd]
        rfl
    exact (ConcreteCategory.congr_hom h (x, w)).symm

lemma point_has_positive_cell (X : SimplicialSpace.{u}) (p : Model X) :
    ∃ (n : SemiSimplexCategory) (x : (X.obj (op (simplex n)))) (w : stdSimplex ℝ (Fin (n.len + 1))),
      (∀ i, 0 < w i) ∧ p = Quot.mk (FaceRel X) ⟨n, x, w⟩ := by
  induction p using Quot.ind with
  | mk q =>
    obtain ⟨n, x, w⟩ := q
    exact ⟨supportDim w, _, supportWeights w, supportWeights_pos w, (normal_represents _).symm⟩

lemma normalize_positive {X : SimplicialSpace.{u}} {n : SemiSimplexCategory}
    (x : X.obj (op (simplex n))) (w : stdSimplex ℝ (Fin (n.len + 1))) (hw : ∀ i, 0 < w i) :
    normalize (X := X) ⟨n, x, w⟩ = ⟨n, x, w⟩ := by
  have h := normalize_of_positive_face (𝟙 n) x w w (by
    change stdSimplex.map id w = w
    simp) hw
  simpa using h

lemma label_eq_of_positive {X : SimplicialSpace.{u}} {n : SemiSimplexCategory}
    {x y : X.obj (op (simplex n))} {w : stdSimplex ℝ (Fin (n.len + 1))} (hw : ∀ i, 0 < w i)
    (h : Quot.mk (FaceRel X) ⟨n, x, w⟩ = Quot.mk (FaceRel X) ⟨n, y, w⟩) : x = y := by
  have e := mk_eq_iff_normalize_eq.mp h
  rw [normalize_positive _ _ hw, normalize_positive _ _ hw] at e
  exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp e).2)

lemma exists_label_of_cuts_eq {X : SimplicialSpace.{u}} {n : SemiSimplexCategory}
    {w : stdSimplex ℝ (Fin (n.len + 1))} (hw : ∀ i, 0 < w i) {p : Model X}
    (h : modelCuts p = cuts w) : ∃ x : X.obj (op (simplex n)), p = Quot.mk (FaceRel X) ⟨n, x, w⟩ := by
  obtain ⟨m, x, v, hv, rfl⟩ := point_has_positive_cell X p
  change cuts v = cuts w at h
  have e : m = n := by
    apply SemiSimplexCategory.ext
    have he := congrArg Finset.card h
    rw [cuts_card_of_pos hv, cuts_card_of_pos hw] at he
    omega
  subst m
  rw [eq_weights_of_cuts hv hw h]
  exact ⟨x, rfl⟩

def terminalProjection (X : SimplicialSpace.{u}) : X ⟶ terminalSimplicial.{u} where
  app _ := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  naturality _ _ _ := by ext; rfl

lemma modelCuts_eq_iff_terminal {X Y : SimplicialSpace.{u}} (p : Model X) (q : Model Y) :
    modelCuts p = modelCuts q ↔
      mapModel (terminalProjection X) p = mapModel (terminalProjection Y) q := by
  constructor
  · intro h
    obtain ⟨n, x, w, hw, rfl⟩ := point_has_positive_cell X p
    obtain ⟨y, rfl⟩ := exists_label_of_cuts_eq hw h.symm
    rfl
  · intro h
    simpa using congrArg modelCuts h

section Diagram

variable {J : Type u} [SmallCategory J] (D : J ⥤ SimplicialSpace.{u})

noncomputable abbrev LimitSpace := limit D ⋙ kification

noncomputable def projection (j : J) : LimitSpace D ⟶ D.obj j :=
  whiskerLeft (limit D) kificationInclusion ≫ limit.π D j

def levelCondition (n : SimplexCategoryᵒᵖ) (x : ∀ j, (D.obj j).obj n) : Prop :=
  ∀ ⦃i j⦄ (f : i ⟶ j), (D.map f).app n (x i) = x j

abbrev LevelFamily (n : SimplexCategoryᵒᵖ) := { x : ∀ j, (D.obj j).obj n // levelCondition D n x }

noncomputable def levelHomeo (n : SimplexCategoryᵒᵖ) :
    (limit D).obj n ≃ₜ LevelFamily D n :=
  TopCat.homeoOfIso (limitObjIsoLimitCompEvaluation D n ≪≫
    limit.isoLimitCone ⟨TopCat.limitCone (D ⋙ (evaluation _ _).obj n), TopCat.limitConeIsLimit _⟩)

lemma levelHomeo_apply (n : SimplexCategoryᵒᵖ) (x : (limit D).obj n) (j : J) :
    (levelHomeo D n x).val j = (projection D j).app n x := by
  have h₁ := limit.isoLimitCone_hom_π
    ⟨TopCat.limitCone (D ⋙ (evaluation _ _).obj n), TopCat.limitConeIsLimit _⟩ j
  have h₂ := limitObjIsoLimitCompEvaluation_hom_π D j n
  have h := ConcreteCategory.congr_hom
    (show (limitObjIsoLimitCompEvaluation D n).hom ≫
        (limit.isoLimitCone ⟨TopCat.limitCone (D ⋙ (evaluation _ _).obj n), TopCat.limitConeIsLimit _⟩).hom ≫
          (TopCat.limitCone (D ⋙ (evaluation _ _).obj n)).π.app j = (limit.π D j).app n by
      rw [h₁, h₂]) x
  exact h

lemma levelHomeo_symm_apply (n : SimplexCategoryᵒᵖ) (x : LevelFamily D n) (j : J) :
    (projection D j).app n ((levelHomeo D n).symm x) = x.val j := by
  rw [← levelHomeo_apply, Homeomorph.apply_symm_apply]

def compatible (q : ∀ j, Model (D.obj j)) : Prop :=
  ∀ ⦃i j⦄ (f : i ⟶ j), mapModel (D.map f) (q i) = q j

def synchronized (q : ∀ j, Model (D.obj j)) : Prop :=
  compatible D q ∧ ∀ i j, modelCuts (q i) = modelCuts (q j)

abbrev ModelFamily := { q : ∀ j, Model (D.obj j) // compatible D q }
abbrev SyncedFamily := { q : ∀ j, Model (D.obj j) // synchronized D q }

lemma projection_comp {i j : J} (f : i ⟶ j) :
    projection D i ≫ D.map f = projection D j := by
  rw [projection, Category.assoc, limit.w, projection]

noncomputable def compareFamily (p : Model (LimitSpace D)) : ModelFamily D :=
  ⟨fun j => mapModel (projection D j) p, fun {i j} f => by rw [← mapModel_comp, projection_comp]⟩

lemma continuous_compareFamily : Continuous (compareFamily D) :=
  (continuous_pi fun _ => continuous_mapModel _).subtype_mk _

lemma synchronized_compareFamily (p : Model (LimitSpace D)) : synchronized D (compareFamily D p).val :=
  ⟨(compareFamily D p).prop, fun i j => by simp [compareFamily]⟩

lemma compareFamily_injective [Nonempty J] : Function.Injective (compareFamily D) := by
  intro p q h
  obtain ⟨n, x, w, hw, rfl⟩ := point_has_positive_cell _ p
  have hcuts : modelCuts q = cuts w := by
    let j : J := Classical.choice ‹Nonempty J›
    have e := congrArg (fun x : ModelFamily D => modelCuts (x.val j)) h
    simp only [compareFamily, modelCuts_mapModel] at e
    exact e.symm
  obtain ⟨y, rfl⟩ := exists_label_of_cuts_eq hw hcuts
  apply congrArg (fun z => Quot.mk (FaceRel (LimitSpace D)) ⟨n, z, w⟩)
  apply (levelHomeo D (op (simplex n))).injective
  apply Subtype.ext
  funext j
  exact (levelHomeo_apply D _ x j).trans
    ((label_eq_of_positive hw (congrArg (fun x : ModelFamily D => x.val j) h)).trans
      (levelHomeo_apply D _ y j).symm)

lemma compareFamily_exists [Nonempty J] (q : SyncedFamily D) :
    ∃ p : Model (LimitSpace D), (compareFamily D p).val = q.val := by
  classical
  let j : J := Classical.choice ‹Nonempty J›
  obtain ⟨n, x, w, hw, hx⟩ := point_has_positive_cell _ (q.val j)
  have h (i : J) : ∃ x : (D.obj i).obj (op (simplex n)),
      q.val i = Quot.mk (FaceRel (D.obj i)) ⟨n, x, w⟩ := by
    apply exists_label_of_cuts_eq hw
    rw [q.prop.2 i j, hx]
    rfl
  choose y hy using h
  have hc : levelCondition D (op (simplex n)) y := by
    intro i k f
    apply label_eq_of_positive hw
    have e := q.prop.1 f
    rw [hy i, hy k] at e
    exact e
  refine ⟨Quot.mk _ ⟨n, (levelHomeo D _).symm ⟨y, hc⟩, w⟩, ?_⟩
  funext i
  change Quot.mk (FaceRel (D.obj i)) ⟨n, (projection D i).app _
    ((levelHomeo D _).symm ⟨y, hc⟩), w⟩ = q.val i
  rw [levelHomeo_symm_apply]
  exact (hy i).symm

noncomputable def assemble [Nonempty J] (q : SyncedFamily D) : Model (LimitSpace D) :=
  Classical.choose (compareFamily_exists D q)

lemma compareFamily_assemble [Nonempty J] (q : SyncedFamily D) :
    (compareFamily D (assemble D q)).val = q.val :=
  Classical.choose_spec (compareFamily_exists D q)

lemma assemble_eq [Nonempty J] (q : SyncedFamily D) (p : Model (LimitSpace D))
    (h : (compareFamily D p).val = q.val) : assemble D q = p :=
  compareFamily_injective D (Subtype.ext ((compareFamily_assemble D q).trans h.symm))

end Diagram


lemma compactlyGenerated_prod_compact {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] [UCompactlyGeneratedSpace.{max u v} A]
    [CompactSpace B] [T2Space B] : UCompactlyGeneratedSpace.{max u v} (A × B) := by
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Z _ f hf
  let q : (Σ p : (K : CompHaus.{max u v}) × C(K, A), p.1) → A :=
    fun ⟨⟨_, g⟩, x⟩ => g x
  have hq : IsQuotientMap q := by
    refine ⟨⟨eq_compactlyGenerated (X := A)⟩, ?_⟩
    intro x
    exact ⟨⟨⟨CompHaus.of PUnit.{max u v + 1}, ⟨fun _ => x, continuous_const⟩⟩, PUnit.unit⟩, rfl⟩
  apply hq.continuous_lift_prod_left
  let e := Homeomorph.sigmaProdDistrib
    (X := fun p : (K : CompHaus.{max u v}) × C(K, A) => (p.1 : Type (max u v))) (Y := B)
  apply e.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  rintro ⟨K, g⟩
  let K' : CompHaus.{max u v} := CompHaus.of (K × ULift.{max u v} B)
  let g' : C(K', A × B) := ⟨fun p => (g p.1, p.2.down),
    (g.continuous.comp continuous_fst).prodMk (continuous_uliftDown.comp continuous_snd)⟩
  exact (hf K' g').comp (continuous_fst.prodMk (continuous_uliftUp.comp continuous_snd))

lemma cells_compactlyGenerated (X : SimplicialSpace.{u})
    [∀ n : SimplexCategoryᵒᵖ, CompactlyGeneratedSpace (X.obj n)] :
    UCompactlyGeneratedSpace.{u} (Cells X) := by
  let instCell (n : SemiSimplexCategory) : UCompactlyGeneratedSpace.{u} (Cell X n) :=
    compactlyGenerated_prod_compact
  infer_instance

lemma model_compactlyGenerated (X : SimplicialSpace.{u})
    [∀ n : SimplexCategoryᵒᵖ, CompactlyGeneratedSpace (X.obj n)] :
    UCompactlyGeneratedSpace.{u} (Model X) := by
  let := cells_compactlyGenerated X
  exact uCompactlyGeneratedSpace_of_coinduced continuous_quot_mk rfl

lemma kContinuous_pi_lift_aux (I : Type u) [Finite I] :
    ∀ {A B : I → Type u} [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
      [∀ i, UCompactlyGeneratedSpace.{u} (A i)]
      {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
      {q : ∀ i, A i → B i} (_hq : ∀ i, IsQuotientMap (q i)) {g : Y × (∀ i, B i) → Z},
      ContinuousGeneratedBy compactTest.{u} (fun p : Y × (∀ i, A i) =>
        g (p.1, fun i => q i (p.2 i))) →
      ContinuousGeneratedBy compactTest.{u} g := by
  classical
  refine Finite.induction_empty_option (P := fun I =>
    ∀ {A B : I → Type u} [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
      [∀ i, UCompactlyGeneratedSpace.{u} (A i)]
      {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
      {q : ∀ i, A i → B i} (_hq : ∀ i, IsQuotientMap (q i)) {g : Y × (∀ i, B i) → Z},
      ContinuousGeneratedBy compactTest.{u} (fun p : Y × (∀ i, A i) =>
        g (p.1, fun i => q i (p.2 i))) →
      ContinuousGeneratedBy compactTest.{u} g) ?_ ?_ ?_ I
  · intro I I' e ih A B tA tB cg Y Z tY tZ q hq g hg
    let zA := Homeomorph.piCongrLeft (Y := A) e
    let zB := Homeomorph.piCongrLeft (Y := B) e
    have he (a : ∀ i, A (e i)) :
        zB (fun i => q (e i) (a i)) = fun j => q j (zA a j) := by
      funext j
      obtain ⟨i, rfl⟩ := e.surjective j
      simp only [zA, zB, Homeomorph.piCongrLeft_apply_apply]
    have h := ih (Y := Y) (Z := Z) (q := fun i => q (e i)) (fun i => hq (e i))
      (g := fun p => g (p.1, zB p.2)) (by
        simp only [he]
        exact hg.comp (continuous_fst.prodMk (zA.continuous.comp continuous_snd)).continuousGeneratedBy)
    have he' := h.comp
      (continuous_fst.prodMk (zB.symm.continuous.comp continuous_snd)).continuousGeneratedBy
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using he'
  · intro A B tA tB cg Y Z tY tZ q hq g hg
    let a : ∀ i, A i := fun i => nomatch i
    let e : Y × (∀ i, B i) → Y × (∀ i, A i) := fun p => (p.1, a)
    have he : Continuous e := continuous_fst.prodMk continuous_const
    convert hg.comp he.continuousGeneratedBy using 1
    funext p
    exact congrArg (fun b => g (p.1, b)) (Subsingleton.elim _ _)
  · intro I _ ih A B tA tB cg Y Z tY tZ q hq g hg
    let combo {C : Option I → Type u} (a : C none) (b : ∀ i, C (some i)) : ∀ i, C i
      | none => a
      | some i => b i
    let G : (Y × A none) × (∀ i, B (some i)) → Z :=
      fun p => g (p.1.1, combo (q none p.1.2) p.2)
    have hG : ContinuousGeneratedBy compactTest.{u} G := by
      apply ih (q := fun i => q (some i)) (fun i => hq (some i))
      have h : Continuous (fun p : (Y × A none) × (∀ i, A (some i)) =>
          (p.1.1, combo p.1.2 p.2)) := by
        apply continuous_fst.fst.prodMk
        apply continuous_pi
        intro i
        cases i with
        | none => exact continuous_fst.snd
        | some i => exact (continuous_apply i).comp continuous_snd
      have e : (fun p : (Y × A none) × (∀ i, A (some i)) =>
          G (p.1, fun i => q (some i) (p.2 i))) =
          (fun p : Y × (∀ i, A i) => g (p.1, fun i => q i (p.2 i))) ∘
            (fun p => (p.1.1, combo p.1.2 p.2)) := by
        funext p
        apply congrArg (fun b => g (p.1.1, b))
        funext i
        cases i <;> rfl
      rw [e]
      exact hg.comp h.continuousGeneratedBy
    let G' : (Y × (∀ i, B (some i))) × B none → Z :=
      fun p => g (p.1.1, combo p.2 p.1.2)
    have hG' : ContinuousGeneratedBy compactTest.{u} G' := by
      apply kContinuous_prod_lift_right (hq none)
      exact hG.comp (continuous_fst.fst.prodMk continuous_snd |>.prodMk continuous_fst.snd).continuousGeneratedBy
    have h : Continuous (fun p : Y × (∀ i, B i) =>
        ((p.1, fun i => p.2 (some i)), p.2 none)) :=
      (continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (some i)).comp continuous_snd)).prodMk
        ((continuous_apply none).comp continuous_snd)
    convert hG'.comp h.continuousGeneratedBy using 1
    funext p
    apply congrArg (fun b => g (p.1, b))
    funext i
    cases i <;> rfl

lemma kContinuous_pi_lift {I : Type u} [Finite I]
    {A B : I → Type u} [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, UCompactlyGeneratedSpace.{u} (A i)]
    {Z : Type u} [TopologicalSpace Z]
    {q : ∀ i, A i → B i} (hq : ∀ i, IsQuotientMap (q i)) {g : (∀ i, B i) → Z}
    (h : ContinuousGeneratedBy compactTest.{u} (fun a : ∀ i, A i =>
      g (fun i => q i (a i)))) : ContinuousGeneratedBy compactTest.{u} g := by
  have H := kContinuous_pi_lift_aux I hq (Y := PUnit.{u + 1}) (g := g ∘ Prod.snd)
    (h.comp continuous_snd.continuousGeneratedBy)
  exact H.comp (continuous_const (y := PUnit.unit) |>.prodMk continuous_id).continuousGeneratedBy


lemma continuous_to_k {A : Type v} {B : Type w}
    [TopologicalSpace A] [TopologicalSpace B] (f : A → B) (hf : Continuous f) :
    Continuous[TopologicalSpace.compactlyGenerated.{u} A,
      TopologicalSpace.compactlyGenerated.{u} B] f := by
  apply @continuous_from_compactlyGenerated A B inferInstance
    (TopologicalSpace.compactlyGenerated.{u} B) f
  intro K g
  let e : (Σ p : (S : CompHaus.{u}) × C(S, B), p.1) → B :=
    fun ⟨⟨_, g⟩, x⟩ => g x
  suffices ∀ i : (S : CompHaus.{u}) × C(S, B),
      Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} B]
      (fun x : i.1 => e ⟨i, x⟩) from this ⟨K, ⟨f ∘ g, hf.comp g.continuous⟩⟩
  rw [← @continuous_sigma_iff]
  apply continuous_coinduced_rng

lemma quotient_restrictClosed {A : Type v} {B : Type w} [TopologicalSpace A]
    [TopologicalSpace B] {q : A → B} (hq : IsQuotientMap q) {s : Set B} (hs : IsClosed s) :
    IsQuotientMap (s.restrictPreimage q) := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨fun b => ?_, fun k => ?_⟩
  · obtain ⟨a, e⟩ := hq.surjective b.val
    exact ⟨⟨a, show q a ∈ s from e ▸ b.prop⟩, Subtype.ext e⟩
  · constructor
    · exact fun hk => hk.preimage (Continuous.restrictPreimage hq.continuous)
    · intro hk
      have himg : IsClosed ((Subtype.val : s → B) '' k) := by
        apply (isQuotientMap_iff_isClosed.mp hq).2 _ |>.mpr
        have e : q ⁻¹' ((Subtype.val : s → B) '' k) =
            (Subtype.val : (q ⁻¹' s) → A) '' ((s.restrictPreimage q) ⁻¹' k) := by
          ext a
          constructor
          · rintro ⟨b, hb, e⟩
            have ha : q a ∈ s := e ▸ b.prop
            have eq : b = s.restrictPreimage q ⟨a, ha⟩ := Subtype.ext e
            refine ⟨⟨a, ha⟩, ?_, rfl⟩
            change s.restrictPreimage q ⟨a, ha⟩ ∈ k
            rwa [← eq]
          · rintro ⟨a', ha', rfl⟩
            exact ⟨s.restrictPreimage q a', ha', rfl⟩
        rw [e]
        exact (hs.preimage hq.continuous).isClosedEmbedding_subtypeVal.isClosedMap _ hk
      simpa using himg.preimage (continuous_subtype_val (p := (· ∈ s)))

lemma continuous_into_k_from_test {B : Type w}
    [TopologicalSpace B] (K : CompHaus.{u}) (f : C(K, B)) :
    Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} B] f := by
  let e : (Σ p : (S : CompHaus.{u}) × C(S, B), p.1) → B :=
    fun ⟨⟨_, g⟩, x⟩ => g x
  suffices ∀ i : (S : CompHaus.{u}) × C(S, B),
      Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} B]
      (fun x : i.1 => e ⟨i, x⟩) from this ⟨K, f⟩
  rw [← @continuous_sigma_iff]
  apply continuous_coinduced_rng

lemma continuous_k_to_original (A : Type v) [t : TopologicalSpace A] :
    Continuous[TopologicalSpace.compactlyGenerated.{u} A, t] (id : A → A) :=
  continuous_from_compactlyGenerated _ (fun _ g => g.continuous)

lemma kTopology_compactlyGenerated (A : Type u) [t : TopologicalSpace A] :
    @UCompactlyGeneratedSpace.{u} A (TopologicalSpace.compactlyGenerated.{u} A) := by
  let s := @TopologicalSpace.compactlyGenerated.{u} A t
  let k (T : TopologicalSpace A) := @TopologicalSpace.generatedBy _ compactTest.{u} _ A T
  have e : @TopologicalSpace.compactlyGenerated.{u} A s = s := calc
    @TopologicalSpace.compactlyGenerated.{u} A s = k s := (@generated_eq_k.{u,u} A s).symm
    _ = k (k t) := congrArg k (@generated_eq_k.{u,u} A t).symm
    _ = k t := @TopologicalSpace.generatedBy_generatedBy _ compactTest.{u} _ A t
    _ = s := @generated_eq_k.{u,u} A t
  exact @UCompactlyGeneratedSpace.mk _ s e.ge

lemma kPi_quotient {I : Type u} [Finite I] {A B : I → Type u}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, UCompactlyGeneratedSpace.{u} (A i)]
    {q : ∀ i, A i → B i} (hq : ∀ i, IsQuotientMap (q i)) :
    @IsQuotientMap (∀ i, A i) (∀ i, B i)
      (TopologicalSpace.compactlyGenerated.{u} (∀ i, A i))
      (TopologicalSpace.compactlyGenerated.{u} (∀ i, B i)) (fun a i => q i (a i)) := by
  let s₀ : TopologicalSpace (∀ i, A i) := Pi.topologicalSpace
  let t₀ : TopologicalSpace (∀ i, B i) := Pi.topologicalSpace
  have h₀ : @Continuous _ _ s₀ t₀ (fun a i => q i (a i)) :=
    continuous_pi fun i => (hq i).continuous.comp (continuous_apply i)
  let s := @TopologicalSpace.compactlyGenerated.{u} _ s₀
  let t := @TopologicalSpace.compactlyGenerated.{u} _ t₀
  let g (a : ∀ i, A i) (i : I) := q i (a i)
  let a := TopologicalSpace.coinduced g s
  change @IsQuotientMap _ _ s t g
  refine @IsQuotientMap.mk _ _ s t g (@IsCoinducing.mk _ _ s t g ?_) (fun b => ?_)
  · change t = a
    apply le_antisymm
    · have hg : @Continuous _ _ s a g := continuous_coinduced_rng
      have hh := (@kContinuous_iff.{u,u,u} (∀ i, A i) (∀ i, B i) s₀ a g).mp hg
      have h : @ContinuousGeneratedBy _ compactTest.{u} _ (∀ i, B i) t₀ (∀ i, B i) a id :=
        @kContinuous_pi_lift I _ A B _ _ _ (∀ i, B i) a q hq id hh
      have hid : @Continuous _ _ t a id :=
        (@kContinuous_iff.{u,u,u} (∀ i, B i) (∀ i, B i) t₀ a id).mpr h
      exact (@continuous_id_iff_le _ t a).mp hid
    · have h : @Continuous _ _ s t g := @continuous_to_k.{u,u,u} _ _ s₀ t₀ g h₀
      exact (@continuous_iff_coinduced_le _ _ g s t).mp h
  · choose c hc using fun i => (hq i).surjective (b i)
    exact ⟨c, funext hc⟩

def piChart {I : Type u} {K : I → Type v} {A : (i : I) → K i → Type w}
    (k : ∀ i, K i) (p : ∀ i, A i (k i)) (i : I) : Sigma (A i) :=
  ⟨k i, p i⟩

lemma isOpenEmbedding_piChart {I : Type u} [Finite I] {K : I → Type v}
    {A : (i : I) → K i → Type w} [∀ i j, TopologicalSpace (A i j)] (k : ∀ i, K i) :
    IsOpenEmbedding (piChart (A := A) k) :=
  IsOpenEmbedding.piMap fun _ => IsOpenEmbedding.sigmaMk

lemma continuous_prod_piChart {I : Type u} [Finite I] {K : I → Type v}
    {A : (i : I) → K i → Type w} [∀ i j, TopologicalSpace (A i j)]
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {g : Y × (∀ i, Sigma (A i)) → Z}
    (h : ∀ k, Continuous (fun p : Y × (∀ i, A i (k i)) => g (p.1, piChart k p.2))) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro p
  let k (i : I) := (p.2 i).1
  let q : Y × (∀ i, A i (k i)) := (p.1, fun i => (p.2 i).2)
  have he := (IsOpenEmbedding.id (X := Y)).prodMap (isOpenEmbedding_piChart (A := A) k)
  exact (he.continuousAt_iff (x := q)).mp (h k |>.continuousAt)

lemma isClosed_piChart {I : Type u} [Finite I] {K : I → Type v}
    {A : (i : I) → K i → Type w} [∀ i j, TopologicalSpace (A i j)]
    {s : Set (∀ i, Sigma (A i))}
    (h : ∀ k, IsClosed ((piChart (A := A) k) ⁻¹' s)) : IsClosed s := by
  apply isOpen_compl_iff.mp
  have e : sᶜ = ⋃ k, piChart (A := A) k '' ((piChart (A := A) k) ⁻¹' s)ᶜ := by
    ext p
    constructor
    · intro hp
      refine Set.mem_iUnion.mpr ⟨fun i => (p i).1, fun i => (p i).2, ?_, rfl⟩
      exact hp
    · intro hp
      obtain ⟨k, z, hz, rfl⟩ := Set.mem_iUnion.mp hp
      exact hz
  rw [e]
  apply isOpen_iUnion
  intro k
  exact (isOpenEmbedding_piChart (A := A) k).isOpenMap _ (h k).isOpen_compl

lemma continuous_restrict_piChart {I : Type u} [Finite I] {K : I → Type v}
    {A : (i : I) → K i → Type w} [∀ i j, TopologicalSpace (A i j)]
    {s : Set (∀ i, Sigma (A i))} {Z : Type*} [TopologicalSpace Z]
    {g : s → Z}
    (h : ∀ k, Continuous (g ∘ s.restrictPreimage (piChart (A := A) k))) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro p
  let k (i : I) := (p.val i).1
  let q : (piChart (A := A) k) ⁻¹' s := ⟨fun i => (p.val i).2, p.prop⟩
  have he := (isOpenEmbedding_piChart (A := A) k).restrictPreimage s
  exact (he.continuousAt_iff (x := q)).mp (h k |>.continuousAt)



lemma exists_face_of_positive_cuts {m n : SemiSimplexCategory}
    {w : stdSimplex ℝ (Fin (m.len + 1))} {v : stdSimplex ℝ (Fin (n.len + 1))}
    (hw : ∀ i, 0 < w i) (e : cuts w = cuts v) :
    ∃ f : m ⟶ n, stdSimplex.map (vertexMap f) w = v := by
  have hv : cuts (supportWeights v) = cuts v := by
    rw [← cuts_map (SemiSimplexCategory.homEquiv (supportFace v)), map_supportWeights]
  have hc := e.trans hv.symm
  have h : m = supportDim v := by
    apply SemiSimplexCategory.ext
    have he := congrArg Finset.card hc
    rw [cuts_card_of_pos hw, cuts_card_of_pos (supportWeights_pos v)] at he
    omega
  subst m
  rw [eq_weights_of_cuts hw (supportWeights_pos v) hc]
  exact ⟨supportFace v, map_supportWeights v⟩

lemma kContinuous_of_closed_cover {I : Type*} [Finite I] {A Z : Type u}
    [TopologicalSpace A] [TopologicalSpace Z] {s : I → Set A} {g : A → Z}
    (hs : ∀ i, IsClosed (s i)) (hcover : ⋃ i, s i = Set.univ)
    (h : ∀ i, ContinuousGeneratedBy compactTest.{u} (g ∘ (Subtype.val : s i → A))) :
    ContinuousGeneratedBy compactTest.{u} g := by
  intro K f
  let s' (i : I) := f ⁻¹' s i
  have hs' (i : I) : IsClosed (s' i) := (hs i).preimage f.continuous
  have hcover' : ⋃ i, s' i = Set.univ := by
    change ⋃ i, f ⁻¹' s i = _
    rw [← Set.preimage_iUnion, hcover, Set.preimage_univ]
  apply (locallyFinite_of_finite s').continuous hcover' hs'
  intro i
  apply continuousOn_iff_continuous_domRestrict.mpr
  let : CompactSpace (s' i) := isCompact_iff_compactSpace.mp (hs' i).isCompact
  let K' : CompHaus.{u} := CompHaus.of (s' i)
  let f' : C(K', s i) :=
    ⟨(s i).restrictPreimage f, Continuous.restrictPreimage f.continuous⟩
  have hi := h i
  exact hi (i := K') f'

section Diagram

variable {J : Type u} [SmallCategory J] (D : J ⥤ SimplicialSpace.{u})

abbrev ChartFamily (n : J → SemiSimplexCategory) := ∀ j, Cell (D.obj j) (n j)

def chartQuot {n : J → SemiSimplexCategory} (p : ChartFamily D n) :
    ∀ j, Model (D.obj j) :=
  fun j => Quot.mk (FaceRel (D.obj j)) ⟨n j, p j⟩

def faceLabels {n : J → SemiSimplexCategory} {m : SemiSimplexCategory}
    (f : ∀ j, m ⟶ n j) (p : ChartFamily D n) :
      ∀ j, (D.obj j).obj (op (simplex m)) :=
  fun j => (D.obj j).map (face (f j)).op (p j).1

lemma continuous_faceLabels {n : J → SemiSimplexCategory} {m : SemiSimplexCategory}
    (f : ∀ j, m ⟶ n j) : Continuous (faceLabels D f) :=
  continuous_pi fun j => ((D.obj j).map (face (f j)).op).hom.continuous.comp
    (continuous_fst.comp (continuous_apply j))

noncomputable def faceWeights {n : J → SemiSimplexCategory} {m : SemiSimplexCategory} (f : ∀ j, m ⟶ n j)
    (w : stdSimplex ℝ (Fin (m.len + 1))) : ∀ j, stdSimplex ℝ (Fin ((n j).len + 1)) :=
  fun j => stdSimplex.map (vertexMap (f j)) w

def facePiece {n : J → SemiSimplexCategory} {m : SemiSimplexCategory} (f : ∀ j, m ⟶ n j) :
    Set (ChartFamily D n) :=
  {p | (fun j => (p j).2) ∈ Set.range (faceWeights f) ∧
    levelCondition D (op (simplex m)) (faceLabels D f p)}

lemma isClosed_facePiece [∀ j (k : SimplexCategoryᵒᵖ), T2Space ((D.obj j).obj k)]
    {n : J → SemiSimplexCategory} {m : SemiSimplexCategory} (f : ∀ j, m ⟶ n j) :
    IsClosed (facePiece D f) := by
  apply IsClosed.inter
  · exact (isCompact_range (continuous_pi fun j => stdSimplex.continuous_map _ : Continuous (faceWeights f))).isClosed.preimage
      (continuous_pi fun j => continuous_snd.comp (continuous_apply j))
  · change IsClosed {p | ∀ ⦃i j : J⦄ (g : i ⟶ j), (D.map g).app _ (faceLabels D f p i) = faceLabels D f p j}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun g => ?_
    exact isClosed_eq ((D.map g).app _ |>.hom.continuous.comp
      ((continuous_apply i).comp (continuous_faceLabels D f)))
      ((continuous_apply j).comp (continuous_faceLabels D f))

lemma chartQuot_face {n : J → SemiSimplexCategory} {m : SemiSimplexCategory} (f : ∀ j, m ⟶ n j)
    (p : ChartFamily D n) (w : stdSimplex ℝ (Fin (m.len + 1)))
    (hw : faceWeights f w = fun j => (p j).2) (j : J) :
    chartQuot D p j = Quot.mk (FaceRel (D.obj j)) ⟨m, faceLabels D f p j, w⟩ := by
  have e : stdSimplex.map (vertexMap (f j)) w = (p j).2 := congrFun hw j
  change Quot.mk (FaceRel (D.obj j)) ⟨n j, (p j).1, (p j).2⟩ =
    Quot.mk (FaceRel (D.obj j)) ⟨m, (D.obj j).map (face (f j)).op (p j).1, w⟩
  rw [← e]
  exact (Quot.sound (FaceRel.slide (f j) (p j).1 w)).symm

lemma synchronized_of_mem_facePiece {n : J → SemiSimplexCategory} {m : SemiSimplexCategory}
    (f : ∀ j, m ⟶ n j) {p : ChartFamily D n} (hp : p ∈ facePiece D f) :
    synchronized D (chartQuot D p) := by
  obtain ⟨⟨w, hw⟩, hc⟩ := hp
  refine ⟨?_, fun i j => ?_⟩
  · intro i j g
    rw [chartQuot_face D f p w hw i, chartQuot_face D f p w hw j]
    exact congrArg (fun z => Quot.mk (FaceRel (D.obj j)) ⟨m, z, w⟩) (hc g)
  · rw [chartQuot_face D f p w hw i, chartQuot_face D f p w hw j]
    rfl

lemma mem_some_facePiece {n : J → SemiSimplexCategory} (j₀ : J) {p : ChartFamily D n}
    (hp : synchronized D (chartQuot D p)) :
    ∃ (m : Fin ((n j₀).len + 1)) (f : ∀ j, SemiSimplexCategory.mk m.val ⟶ n j), p ∈ facePiece D f := by
  classical
  let w := supportWeights (p j₀).2
  let m := supportDim (p j₀).2
  have hw : ∀ i, 0 < w i := supportWeights_pos _
  have h (j : J) : cuts w = cuts (p j).2 := by
    rw [← cuts_map (SemiSimplexCategory.homEquiv (supportFace (p j₀).2)), map_supportWeights]
    exact hp.2 j₀ j
  choose f hf using fun j => exists_face_of_positive_cuts hw (h j)
  have he : faceWeights f w = fun j => (p j).2 := funext hf
  have hc : levelCondition D (op (simplex m)) (faceLabels D f p) := by
    intro i j g
    apply label_eq_of_positive hw
    have H := hp.1 g
    rw [chartQuot_face D f p w he i, chartQuot_face D f p w he j] at H
    exact H
  let r : Fin ((n j₀).len + 1) := ⟨m.len, Nat.lt_succ_of_le (face_dim_le (f j₀))⟩
  exact ⟨r, f, ⟨⟨w, he⟩, hc⟩⟩

def faceCases {n : J → SemiSimplexCategory} (j : J) :=
  Σ m : Fin ((n j).len + 1), ∀ k, SemiSimplexCategory.mk m.val ⟶ n k

omit [SmallCategory J] in
lemma finite_faceCases [Finite J] {n : J → SemiSimplexCategory} (j : J) :
    Finite (faceCases (n := n) j) := by
  let (m : Fin ((n j).len + 1)) (k : J) := finite_faces (SemiSimplexCategory.mk m.val) (n k)
  unfold faceCases
  infer_instance

lemma isClosed_chart_synchronized [Finite J] [Nonempty J]
    [∀ j (k : SimplexCategoryᵒᵖ), T2Space ((D.obj j).obj k)]
    (n : J → SemiSimplexCategory) :
    IsClosed {p : ChartFamily D n | synchronized D (chartQuot D p)} := by
  let j₀ : J := Classical.choice ‹Nonempty J›
  let := finite_faceCases (n := n) j₀
  have e : {p : ChartFamily D n | synchronized D (chartQuot D p)} =
      ⋃ f : faceCases (n := n) j₀, facePiece D f.2 := by
    ext p
    constructor
    · intro h
      obtain ⟨m, f, hf⟩ := mem_some_facePiece D j₀ h
      exact Set.mem_iUnion.mpr ⟨⟨m, f⟩, hf⟩
    · intro h
      obtain ⟨f, hf⟩ := Set.mem_iUnion.mp h
      exact synchronized_of_mem_facePiece D f.2 hf
  rw [e]
  exact isClosed_iUnion_of_finite fun f => isClosed_facePiece D f.2

noncomputable def retractVertex {m n : SemiSimplexCategory} (f : m ⟶ n)
    (i : Fin (n.len + 1)) : Fin (m.len + 1) :=
  open Classical in if h : ∃ k, vertexMap f k = i then h.choose else 0

lemma retractVertex_leftInverse {m n : SemiSimplexCategory} (f : m ⟶ n) :
    Function.LeftInverse (retractVertex f) (vertexMap f) := by
  intro i
  unfold retractVertex
  rw [dif_pos ⟨i, rfl⟩]
  exact (SemiSimplexCategory.homEquiv f).injective (Exists.choose_spec (⟨i, rfl⟩ : ∃ k, vertexMap f k = vertexMap f i))

lemma faceWeights_recover {n : J → SemiSimplexCategory} {m : SemiSimplexCategory}
    (f : ∀ j, m ⟶ n j) (j : J) {p : ChartFamily D n}
    {w : stdSimplex ℝ (Fin (m.len + 1))} (hw : faceWeights f w = fun j => (p j).2) :
    stdSimplex.map (retractVertex (f j)) (p j).2 = w := by
  rw [← congrFun hw j]
  change stdSimplex.map (retractVertex (f j)) (stdSimplex.map (vertexMap (f j)) w) = w
  rw [stdSimplex.map_comp_apply]
  have h : retractVertex (f j) ∘ vertexMap (f j) = id := funext (retractVertex_leftInverse (f j))
  rw [h]
  simp

noncomputable def assembleChart [Nonempty J] {n : J → SemiSimplexCategory}
    (p : {p : ChartFamily D n | synchronized D (chartQuot D p)}) : Model (LimitSpace D) :=
  assemble D ⟨chartQuot D p.val, p.prop⟩

lemma kContinuous_assembleChart [Nonempty J] [Finite J]
    [∀ j (k : SimplexCategoryᵒᵖ), T2Space ((D.obj j).obj k)] (n : J → SemiSimplexCategory) :
    ContinuousGeneratedBy compactTest.{u} (assembleChart D (n := n)) := by
  let j₀ : J := Classical.choice ‹Nonempty J›
  let := finite_faceCases (n := n) j₀
  let s : Set (ChartFamily D n) := {p | synchronized D (chartQuot D p)}
  let s' (f : faceCases (n := n) j₀) : Set s := Subtype.val ⁻¹' facePiece D f.2
  apply kContinuous_of_closed_cover (s := s')
  · exact fun f => (isClosed_facePiece D f.2).preimage continuous_subtype_val
  · ext p
    constructor
    · exact fun _ => Set.mem_univ _
    · intro _
      obtain ⟨m, f, hf⟩ := mem_some_facePiece D j₀ p.prop
      exact Set.mem_iUnion.mpr ⟨⟨m, f⟩, hf⟩
  · intro f K g
    let m := SemiSimplexCategory.mk f.1.val
    let p (x : K) : ChartFamily D n := (g x).val.val
    have hp : Continuous p :=
      continuous_subtype_val.comp (continuous_subtype_val.comp g.continuous)
    let x (k : K) : LevelFamily D (op (simplex m)) :=
      ⟨faceLabels D f.2 (p k), (g k).prop.2⟩
    have hx : Continuous x :=
      ((continuous_faceLabels D f.2).comp hp).subtype_mk _
    let y (k : K) : (LimitSpace D).obj (op (simplex m)) := (levelHomeo D _).symm (x k)
    have hy : Continuous y :=
      continuous_into_k_from_test K ⟨_, (levelHomeo D _).symm.continuous.comp hx⟩
    let w (k : K) := stdSimplex.map (retractVertex (f.2 j₀)) (p k j₀).2
    have hw : Continuous w := (stdSimplex.continuous_map _).comp
      (continuous_snd.comp ((continuous_apply j₀).comp hp))
    have H := (modelIota (LimitSpace D) m).hom.continuous.comp (hy.prodMk hw)
    convert H using 1
    funext k
    apply assemble_eq
    funext j
    obtain ⟨v, hv⟩ := (g k).prop.1
    have e := faceWeights_recover D f.2 j₀ hv
    change Quot.mk (FaceRel (D.obj j)) ⟨m, (projection D j).app _ (y k), w k⟩ =
      chartQuot D (p k) j
    change w k = v at e
    rw [e, chartQuot_face D f.2 (p k) v hv j]
    exact congrArg (fun z => Quot.mk (FaceRel (D.obj j)) ⟨m, z, v⟩) (levelHomeo_symm_apply D _ (x k) j)

end Diagram


section Moving

variable {J : Type u} [SmallCategory J] [Fintype J] (D : J ⥤ SimplicialSpace.{u})

abbrev RawFamily := ∀ i : J, Cells (D.obj i)

def rawQuot (q : RawFamily D) (i : J) : Model (D.obj i) :=
  Quot.mk (FaceRel (D.obj i)) (q i)

set_option maxHeartbeats 1500000 in
lemma continuous_refineFamily_chart
    (n : J → SemiSimplexCategory) (j : J) :
    Continuous (fun p : unitInterval × (∀ i, Cell (D.obj i) (n i)) =>
      refineFamily p.1 (rawQuot D (piChart n p.2)) j) := by
  classical
  let A := unitInterval × (∀ i, Cell (D.obj i) (n i))
  let cut (i : J) (k : Fin ((n i).len + 2)) : C(A, unitInterval) :=
    ⟨fun p => scaleTime p.1 (cutTime (p.2 i).2 k), continuous_scaleTime.comp
      (continuous_fst.prodMk ((continuous_cutTime k).comp
        (continuous_snd.comp ((continuous_apply i).comp continuous_snd))))⟩
  let l := (Finset.univ : Finset J).toList.flatMap
    (fun i => (List.finRange ((n i).len + 2)).map (cut i))
  let f : C(A, Model (D.obj j)) :=
    ⟨fun p => rawQuot D (piChart n p.2) j, continuous_quot_mk.comp
      (continuous_sigmaMk.comp ((continuous_apply j).comp continuous_snd))⟩
  convert continuous_refineList (D.obj j) l f using 1
  funext p
  apply refineList_eq
  ext s
  simp only [Finset.mem_toList, mem_movingCuts, List.mem_toFinset, List.mem_map, l,
    List.mem_flatMap, Finset.mem_univ, true_and, List.mem_finRange]
  constructor
  · rintro ⟨i, c, hc, rfl⟩
    change (c : ℝ) ∈ cuts (p.2 i).2 at hc
    obtain ⟨k, hk, he⟩ := mem_cuts.mp hc
    let k' : Fin ((n i).len + 2) := ⟨k, by omega⟩
    have he' : cutTime (p.2 i).2 k' = c := Subtype.ext he
    exact ⟨cut i k', ⟨i, k', rfl⟩, congrArg (scaleTime p.1) he'⟩
  · rintro ⟨_, ⟨i, k, rfl⟩, rfl⟩
    refine ⟨i, cutTime (p.2 i).2 k, ?_, rfl⟩
    change ((cutTime (p.2 i).2 k : unitInterval) : ℝ) ∈ cuts (p.2 i).2
    exact mem_cuts.mpr ⟨k.val, by omega, rfl⟩

set_option maxHeartbeats 1500000 in
lemma kContinuous_refineFamily
    [∀ (i : J) (n : SimplexCategoryᵒᵖ), CompactlyGeneratedSpace ((D.obj i).obj n)] (j : J) :
    ContinuousGeneratedBy compactTest.{u}
      (fun p : unitInterval × (∀ i, Model (D.obj i)) => refineFamily p.1 p.2 j) := by
  let A (i : J) := Cells (D.obj i)
  let B (i : J) := Model (D.obj i)
  let (i : J) : UCompactlyGeneratedSpace.{u} (A i) := cells_compactlyGenerated (D.obj i)
  let Y := ULift.{u} unitInterval
  let q (i : J) : A i → B i := Quot.mk (FaceRel (D.obj i))
  have hq (i : J) : IsQuotientMap (q i) := isQuotientMap_quot_mk
  let g : Y × (∀ i, B i) → B j := fun p => refineFamily p.1.down p.2 j
  have hc : Continuous (fun p : unitInterval × RawFamily D =>
      refineFamily p.1 (rawQuot D p.2) j) :=
    continuous_prod_piChart (g := fun p : unitInterval × RawFamily D =>
      refineFamily p.1 (rawQuot D p.2) j) (fun n => continuous_refineFamily_chart D n j)
  let e : Y × (∀ i, A i) → unitInterval × RawFamily D := fun p => (p.1.down, p.2)
  have he : Continuous e := (continuous_uliftDown.comp continuous_fst).prodMk continuous_snd
  have hp : ContinuousGeneratedBy compactTest.{u} (fun p : Y × (∀ i, A i) =>
      g (p.1, fun i => q i (p.2 i))) := (hc.comp he).continuousGeneratedBy
  have hg : ContinuousGeneratedBy compactTest.{u} g :=
    @kContinuous_pi_lift_aux J inferInstance A B _ _ _ Y (B j) _ _ q hq g hp
  let E : unitInterval × (∀ i, B i) → Y × (∀ i, B i) := fun p => (ULift.up p.1, p.2)
  have hE : Continuous E := (continuous_uliftUp.comp continuous_fst).prodMk continuous_snd
  have hh : ContinuousGeneratedBy compactTest.{u} (g ∘ E) := hg.comp hE.continuousGeneratedBy
  exact hh

noncomputable def move (t : unitInterval) (q : ModelFamily D) : ModelFamily D :=
  ⟨refineFamily t q.val, fun {i j} f => by
    unfold refineFamily
    rw [mapModel_refineList, q.prop f]⟩

lemma move_zero (q : ModelFamily D) : move D 0 q = q := by
  exact Subtype.ext (funext (fun j => refineFamily_zero q.val j))

noncomputable def synchronize (q : ModelFamily D) : SyncedFamily D :=
  ⟨(move D 1 q).val, (move D 1 q).prop, fun i j => by
    change modelCuts (refineFamily 1 q.val i) = modelCuts (refineFamily 1 q.val j)
    rw [modelCuts_refineFamily_one, modelCuts_refineFamily_one]⟩

lemma synchronize_compareFamily (p : Model (LimitSpace D)) :
    (synchronize D (compareFamily D p)).val = (compareFamily D p).val := by
  funext j
  exact refineFamily_eq_self (compareFamily D p).val j (fun i => (synchronized_compareFamily D p).2 i j)

lemma kContinuous_move
    [∀ (i : J) (n : SimplexCategoryᵒᵖ), CompactlyGeneratedSpace ((D.obj i).obj n)] :
    ContinuousGeneratedBy compactTest.{u} (fun p : unitInterval × ModelFamily D => move D p.1 p.2) := by
  intro K f
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact kContinuous_refineFamily D j (i := K)
    ⟨fun k => ((f k).1, (f k).2.val),
      f.continuous.fst.prodMk (continuous_subtype_val.comp f.continuous.snd)⟩

lemma kContinuous_synchronize
    [∀ (i : J) (n : SimplexCategoryᵒᵖ), CompactlyGeneratedSpace ((D.obj i).obj n)] :
    ContinuousGeneratedBy compactTest.{u} (synchronize D) := by
  intro K f
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (kContinuous_move D (i := K)
    ⟨fun x => (1, f x), continuous_const.prodMk f.continuous⟩)

end Moving


lemma kContinuous_restrict_piChart {I : Type u} [Finite I] {K : I → Type v}
    {A : (i : I) → K i → Type u} [∀ i j, TopologicalSpace (A i j)]
    {s : Set (∀ i, Sigma (A i))} {Z : Type u} [TopologicalSpace Z] {g : s → Z}
    (h : ∀ k, ContinuousGeneratedBy compactTest.{u}
      (g ∘ s.restrictPreimage (piChart (A := A) k))) :
    ContinuousGeneratedBy compactTest.{u} g := by
  classical
  intro L f
  rw [continuous_iff_continuousAt]
  intro x
  let p := f x
  let k (i : I) := (p.val i).1
  let c := s.restrictPreimage (piChart (A := A) k)
  have ho : IsOpenEmbedding c := (isOpenEmbedding_piChart (A := A) k).restrictPreimage s
  have hc : IsClosedEmbedding c :=
    (IsClosedEmbedding.piMap fun i => (IsClosedEmbedding.sigmaMk : IsClosedEmbedding
      (Sigma.mk (β := A i) (k i)))).restrictPreimage s
  let U := f ⁻¹' Set.range c
  have hUo : IsOpen U := ho.isOpen_range.preimage f.continuous
  have hUc : IsClosed U := hc.isClosed_range.preimage f.continuous
  let : CompactSpace U := isCompact_iff_compactSpace.mp hUc.isCompact
  let l (y : U) : (piChart (A := A) k) ⁻¹' s := Classical.choose y.prop
  have hl (y : U) : c (l y) = f y.val := Classical.choose_spec y.prop
  have hcl : Continuous l := ho.isEmbedding.continuous_iff.mpr (by
    have e : c ∘ l = f ∘ (Subtype.val : U → L) := funext hl
    rw [e]
    exact f.continuous.comp continuous_subtype_val)
  have htest := h k (i := CompHaus.of U) ⟨l, hcl⟩
  have hht : Continuous (fun y : U => g (f y.val)) := by
    change Continuous (fun y : U => g (c (l y))) at htest
    simpa only [hl] using htest
  let x' : U := ⟨x, ⟨⟨fun i => (p.val i).2, p.prop⟩, rfl⟩⟩
  exact (hUo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := x')).mp hht.continuousAt

lemma closed_subtype_compactlyGenerated {A : Type u} [TopologicalSpace A]
    [UCompactlyGeneratedSpace.{u} A] {s : Set A} (hs : IsClosed s) :
    UCompactlyGeneratedSpace.{u} s := by
  apply uCompactlyGeneratedSpace_of_isClosed
  intro t ht
  have hi : IsClosed (Subtype.val '' t : Set A) := by
    apply UCompactlyGeneratedSpace.isClosed
    intro K f
    let U := f ⁻¹' s
    have hU : IsClosed U := hs.preimage f.continuous
    let : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
    let g : C(CompHaus.of U, s) := ⟨s.restrictPreimage f, f.continuous.restrictPreimage⟩
    convert hU.isClosedEmbedding_subtypeVal.isClosedMap _ (ht _ g) using 1
    ext x
    constructor
    · rintro ⟨y, hy, e⟩
      have hx : f x ∈ s := e ▸ y.prop
      let x' : U := ⟨x, hx⟩
      have he : g x' = y := Subtype.ext e.symm
      exact ⟨x', show g x' ∈ t from he ▸ hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g y, hy, rfl⟩
  simpa using hi.preimage (continuous_subtype_val (p := (· ∈ s)))

lemma kContinuous_quotient_restrict {A B Z : Type u} [tA : TopologicalSpace A]
    [tB : TopologicalSpace B] [TopologicalSpace Z] {q : A → B}
    (hq : @IsQuotientMap _ _ (TopologicalSpace.compactlyGenerated.{u} A)
      (TopologicalSpace.compactlyGenerated.{u} B) q)
    {s : Set B} (hs : IsClosed (q ⁻¹' s)) {g : s → Z}
    (hg : ContinuousGeneratedBy compactTest.{u} (g ∘ s.restrictPreimage q)) :
    ContinuousGeneratedBy compactTest.{u} g := by
  let AK := kSpace (TopCat.of A)
  let BK := kSpace (TopCat.of B)
  let Q : AK → BK := q
  have hQ : IsQuotientMap Q := hq
  let S : Set BK := s
  let inc : AK → A := id
  have hinc : Continuous inc := @continuous_k_to_original.{u,u} A tA
  have hS' : IsClosed (Q ⁻¹' S) := hs.preimage hinc
  have hS : IsClosed S := hQ.isCoinducing.isClosed_preimage.mp hS'
  have hQ' := quotient_restrictClosed hQ hS
  let : UCompactlyGeneratedSpace.{u} AK := kTopology_compactlyGenerated A
  let : UCompactlyGeneratedSpace.{u} (Q ⁻¹' S) := closed_subtype_compactlyGenerated hS'
  let G : S → Z := g
  have hG' : Continuous (G ∘ S.restrictPreimage Q) := by
    apply (kContinuous_iff_continuous _).mp
    intro K f
    let e : (Q ⁻¹' S) → (q ⁻¹' s) := id
    have he : Continuous e := (hinc.comp continuous_subtype_val).subtype_mk _
    exact hg (i := K) ⟨e ∘ f, he.comp f.continuous⟩
  have hG : Continuous G := hQ'.continuous_iff.mpr hG'
  intro K f
  let F : K → S := f
  have hF : Continuous F := by
    let f₀ : C(K, B) := ⟨fun x => (f x).val, continuous_subtype_val.comp f.continuous⟩
    have hf₀ : Continuous (show K → BK from f₀) :=
      @continuous_into_k_from_test.{u,u} B tB K f₀
    exact hf₀.subtype_mk _
  exact hG.comp hF



section Diagram

variable {J : Type u} [SmallCategory J] (D : J ⥤ SimplicialSpace.{u})

abbrev FatFamily := {q : ∀ j, fatRealization.obj (D.obj j) //
  ∀ ⦃i j⦄ (f : i ⟶ j), fatRealization.map (D.map f) (q i) = q j}

noncomputable def rawTargetHomeo : ↥(limit (D ⋙ fatRealization)) ≃ₜ FatFamily D :=
  TopCat.homeoOfIso (limit.isoLimitCone
    ⟨TopCat.limitCone (D ⋙ fatRealization), TopCat.limitConeIsLimit _⟩)

lemma rawTargetHomeo_apply (p : ↥(limit (D ⋙ fatRealization))) (j : J) :
    (rawTargetHomeo D p).val j = limit.π (D ⋙ fatRealization) j p := by
  exact ConcreteCategory.congr_hom (limit.isoLimitCone_hom_π
    ⟨TopCat.limitCone (D ⋙ fatRealization), TopCat.limitConeIsLimit _⟩ j) p

noncomputable def familyHomeo : ModelFamily D ≃ₜ FatFamily D where
  toFun q := ⟨fun j => modelToFat _ (q.val j), fun {i j} f => by
    rw [← modelToFat_natural, q.prop f]⟩
  invFun q := ⟨fun j => fatToModel _ (q.val j), fun {i j} f => by
    let e (k : J) := TopCat.homeoOfIso (fatIsoModel (D.obj k))
    apply (e j).symm.injective
    change modelToFat _ (mapModel (D.map f) ((e i) (q.val i))) =
      (e j).symm ((e j) (q.val j))
    rw [modelToFat_natural, Homeomorph.symm_apply_apply]
    change fatRealization.map (D.map f) ((e i).symm ((e i) (q.val i))) = _
    rw [Homeomorph.symm_apply_apply]
    exact q.prop f⟩
  left_inv q := Subtype.ext (funext fun j =>
    (TopCat.homeoOfIso (fatIsoModel (D.obj j))).apply_symm_apply (q.val j))
  right_inv q := Subtype.ext (funext fun j =>
    (TopCat.homeoOfIso (fatIsoModel (D.obj j))).symm_apply_apply (q.val j))
  continuous_toFun := (continuous_pi fun j => (modelToFat (D.obj j)).hom.continuous.comp
    ((continuous_apply j).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_pi fun j => (fatToModel (D.obj j)).hom.continuous.comp
    ((continuous_apply j).comp continuous_subtype_val)).subtype_mk _

noncomputable def sourceHomeo : kSpace (fatRealization.obj (LimitSpace D)) ≃ₜ
    kSpace (TopCat.of (Model (LimitSpace D))) :=
  TopCat.homeoOfIso (kification.mapIso (fatIsoModel _))

noncomputable def targetHomeo : kSpace (TopCat.of (ModelFamily D)) ≃ₜ
    kSpace (limit (D ⋙ fatRealization)) :=
  TopCat.homeoOfIso (kification.mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (ModelFamily D)) (Y := limit (D ⋙ fatRealization))
      ((familyHomeo D).trans (rawTargetHomeo D).symm)))

set_option maxHeartbeats 1000000 in
lemma compareFamily_identifies (p : kSpace (fatRealization.obj (LimitSpace D))) :
    targetHomeo D (compareFamily D (sourceHomeo D p)) = comparison D p := by
  change (rawTargetHomeo D).symm (familyHomeo D (compareFamily D (fatToModel _ p))) =
    comparison D p
  apply (rawTargetHomeo D).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  funext j
  change modelToFat _ (mapModel (projection D j) (fatToModel _ p)) =
    (rawTargetHomeo D (comparison D p)).val j
  rw [modelToFat_natural]
  have e := (TopCat.homeoOfIso (fatIsoModel (LimitSpace D))).symm_apply_apply p
  change modelToFat _ (fatToModel _ p) = p at e
  rw [e]
  let c : Cone (D ⋙ fatRealization) :=
    { pt := fatRealization.obj (LimitSpace D)
      π :=
        { app := fun j => fatRealization.map (projection D j)
          naturality := by
            intro i j f
            change 𝟙 _ ≫ _ = fatRealization.map _ ≫ fatRealization.map (D.map f)
            rw [Category.id_comp, ← Functor.map_comp, projection_comp] } }
  exact (ConcreteCategory.congr_hom (limit.lift_π c j) p).symm.trans
    (rawTargetHomeo_apply D (comparison D p) j).symm

end Diagram


lemma continuous_k_of_generated {A B : Type u} [tA : TopologicalSpace A] [tB : TopologicalSpace B]
    {f : A → B} (hf : ContinuousGeneratedBy compactTest.{u} f) :
    Continuous (show kSpace (TopCat.of A) → kSpace (TopCat.of B) from f) := by
  exact @continuous_from_compactlyGenerated A B tA
    (@TopologicalSpace.compactlyGenerated.{u} B tB) f (fun K g =>
      @continuous_into_k_from_test.{u,u} B tB K ⟨f ∘ g, hf (i := K) g⟩)

lemma continuous_k_cylinder {A B : Type u} [tA : TopologicalSpace A] [tB : TopologicalSpace B]
    {f : unitInterval × A → B} (hf : ContinuousGeneratedBy compactTest.{u} f) :
    Continuous (show unitInterval × kSpace (TopCat.of A) → kSpace (TopCat.of B) from f) := by
  let AK := kSpace (TopCat.of A)
  let BK := kSpace (TopCat.of B)
  let : UCompactlyGeneratedSpace.{u} AK := kTopology_compactlyGenerated A
  let : UCompactlyGeneratedSpace.{u} (AK × unitInterval) := compactlyGenerated_prod_compact
  let inc : AK → A := id
  have hinc : Continuous inc := @continuous_k_to_original.{u,u} A tA
  let F : AK × unitInterval → BK := fun p => f p.swap
  have hF : Continuous F := by
    apply (kContinuous_iff_continuous _).mp
    intro K g
    let G : C(K, unitInterval × A) :=
      ⟨fun x => ((g x).2, (g x).1), g.continuous.snd.prodMk
        (hinc.comp g.continuous.fst)⟩
    exact continuous_into_k_from_test K ⟨f ∘ G, hf (i := K) G⟩
  exact hF.comp continuous_swap

section Diagram

variable {J : Type u} [SmallCategory J] (D : J ⥤ SimplicialSpace.{u})

lemma kContinuous_assemble [Finite J] [Nonempty J]
    [∀ (i : J) (n : SimplexCategoryᵒᵖ), CompactlyGeneratedSpace ((D.obj i).obj n)]
    [∀ (i : J) (n : SimplexCategoryᵒᵖ), T2Space ((D.obj i).obj n)] :
    ContinuousGeneratedBy compactTest.{u} (assemble D) := by
  let (j : J) : UCompactlyGeneratedSpace.{u} (Cells (D.obj j)) := cells_compactlyGenerated _
  let s : Set (∀ j, Model (D.obj j)) := {q | synchronized D q}
  have hq := kPi_quotient (q := fun i => Quot.mk (FaceRel (D.obj i)))
    (fun _ => isQuotientMap_quot_mk)
  apply kContinuous_quotient_restrict hq (s := s)
  · apply isClosed_piChart (A := fun j n => Cell (D.obj j) n)
    exact isClosed_chart_synchronized D
  · apply kContinuous_restrict_piChart (A := fun j n => Cell (D.obj j) n)
    exact kContinuous_assembleChart D

noncomputable abbrev KSource := kSpace (TopCat.of (Model (LimitSpace D)))
noncomputable abbrev KTarget := kSpace (TopCat.of (ModelFamily D))

noncomputable def kCompareFamily : C(KSource D, KTarget D) := by
  have h := (continuous_compareFamily D).continuousGeneratedBy (X := compactTest.{u})
  have hc := continuous_k_of_generated h
  exact ⟨compareFamily D, hc⟩

noncomputable def modelEquiv [Fintype J] [Nonempty J]
    [∀ (i : J) (n : SimplexCategoryᵒᵖ), CompactlyGeneratedSpace ((D.obj i).obj n)]
    [∀ (i : J) (n : SimplexCategoryᵒᵖ), T2Space ((D.obj i).obj n)] :
    ContinuousMap.HomotopyEquiv (KSource D) (KTarget D) where
  toFun := kCompareFamily D
  invFun := by
    have hc := continuous_k_of_generated ((kContinuous_assemble D).comp (kContinuous_synchronize D))
    exact ⟨assemble D ∘ synchronize D, hc⟩
  left_inv := by
    have h : ∀ p : KSource D, assemble D (synchronize D (compareFamily D p)) = p :=
      fun p => assemble_eq D _ p (synchronize_compareFamily D p).symm
    refine ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id (KSource D))).cast ?_ rfl⟩
    exact (ContinuousMap.ext h).symm
  right_inv := by
    have hc := continuous_k_cylinder (kContinuous_move D)
    refine ⟨({ toFun := fun p : unitInterval × KTarget D => move D p.1 p.2
               continuous_toFun := hc
               map_zero_left := move_zero D
               map_one_left := fun p => (Subtype.ext (compareFamily_assemble D (synchronize D p))).symm }
      : ContinuousMap.Homotopy (ContinuousMap.id (KTarget D)) _).symm⟩

noncomputable def emptyTerminalIso [IsEmpty J] : LimitSpace D ≅ terminalSimplicial.{u} := by
  apply NatIso.ofComponents (fun n => ?_) (fun f => ?_)
  · let p : LevelFamily D n := ⟨fun i => isEmptyElim i, fun {i} => isEmptyElim i⟩
    let x : (LimitSpace D).obj n := (levelHomeo D n).symm p
    have hx (y : (LimitSpace D).obj n) : x = y :=
      (levelHomeo D n).injective (Subtype.ext (funext fun i => isEmptyElim i))
    let A := (LimitSpace D).obj n
    let B := terminalSimplicial.{u}.obj n
    let f : A ⟶ B := ConcreteCategory.ofHom (X := A) (Y := B) ⟨fun _ => PUnit.unit, continuous_const⟩
    let g : B ⟶ A := ConcreteCategory.ofHom (X := B) (Y := A) ⟨fun _ => x, continuous_const⟩
    exact
      { hom := f
        inv := g
        hom_inv_id := by ext y; exact hx y
        inv_hom_id := by ext y; exact @Subsingleton.elim PUnit inferInstance _ _ }
  · ext x
    exact @Subsingleton.elim PUnit inferInstance _ _

noncomputable def emptyEquiv [IsEmpty J] :
    ContinuousMap.HomotopyEquiv (kSpace (fatRealization.obj (LimitSpace D))) (KTarget D) := by
  let e : kSpace (fatRealization.obj (LimitSpace D)) ≃ₜ
      kSpace (TopCat.of (Model terminalSimplicial.{u})) :=
    TopCat.homeoOfIso (kification.mapIso
      (fatRealization.mapIso (emptyTerminalIso D) ≪≫ fatIsoModel _))
  let p : KTarget D := ⟨fun i => isEmptyElim i, fun {i} => isEmptyElim i⟩
  let a : kSpace (TopCat.of (Model terminalSimplicial.{u})) := terminalBase
  have ht := continuous_prependPoint.{u}.continuousGeneratedBy (X := compactTest.{u})
  have hc := continuous_k_cylinder ht
  have h : ContinuousMap.Homotopy (ContinuousMap.id (kSpace (TopCat.of (Model terminalSimplicial.{u}))))
      (.const _ a) :=
    { toFun := fun p => prependPoint p.1 p.2
      continuous_toFun := hc
      map_zero_left := prependPoint_zero
      map_one_left := prependPoint_one }
  let R : ContinuousMap.HomotopyEquiv (kSpace (TopCat.of (Model terminalSimplicial.{u}))) (KTarget D) :=
    { toFun := .const _ p
      invFun := .const _ a
      left_inv := ⟨h.symm⟩
      right_inv := by
        rw [show (ContinuousMap.const (kSpace (TopCat.of (Model terminalSimplicial.{u}))) p).comp
          (.const _ a) = ContinuousMap.id _ from
            ContinuousMap.ext (fun z => Subtype.ext (funext fun i => isEmptyElim i))] }
  exact e.toHomotopyEquiv.trans R

end Diagram
end OMA.FatProof

open OMA.FatProof OMA.S_mo_211230 in
theorem OMA.solution : type_of% @OMA.S_mo_211230.main := by
  classical
  intro J _ _ D h
  let (j : J) (n : SimplexCategoryᵒᵖ) : CompactlyGeneratedSpace ((D.obj j).obj n) := (h j n).1
  let (j : J) (n : SimplexCategoryᵒᵖ) : T2Space ((D.obj j).obj n) := (h j n).2
  by_cases hn : Nonempty J
  · let := hn
    refine ⟨((sourceHomeo D).toHomotopyEquiv.trans (modelEquiv D)).trans
      (targetHomeo D).toHomotopyEquiv, ?_⟩
    exact ContinuousMap.ext (compareFamily_identifies D)
  · let : IsEmpty J := not_nonempty_iff.mp hn
    refine ⟨(emptyEquiv D).trans (targetHomeo D).toHomotopyEquiv, ?_⟩
    apply ContinuousMap.ext
    intro x
    apply (targetHomeo D).symm.injective
    exact Subtype.ext (funext fun i => isEmptyElim i)
