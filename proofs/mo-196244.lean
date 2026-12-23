import OMAStatements.S_mo_196244

open OMA.S_mo_196244
open CategoryTheory TopologicalSpace Opposite Topology

namespace OMA.P_mo_196244

abbrev D := Topology.WithUpperSet (Fin 2 × Fin 2)

def lo : D := Topology.WithUpperSet.toUpperSet (0, 0)
def hi : D := Topology.WithUpperSet.toUpperSet (1, 1)
def p : D := Topology.WithUpperSet.toUpperSet (0, 1)
def q : D := Topology.WithUpperSet.toUpperSet (1, 0)

instance : PartialOrder D := inferInstanceAs (PartialOrder (Fin 2 × Fin 2))
instance : DecidableEq D := inferInstanceAs (DecidableEq (Fin 2 × Fin 2))

lemma lo_le (x : D) : lo ≤ x := by
  revert x
  change ∀ x : Fin 2 × Fin 2, (0, 0) ≤ x
  decide

lemma le_hi (x : D) : x ≤ hi := by
  revert x
  change ∀ x : Fin 2 × Fin 2, x ≤ (1, 1)
  decide

lemma middle_eq {a b : D} (ha : a ≠ lo) (hb : b ≠ hi) (h : a ≤ b) : a = b := by
  revert a b
  change ∀ a b : Fin 2 × Fin 2, a ≠ (0, 0) → b ≠ (1, 1) → a ≤ b → a = b
  decide

abbrev X := TopCat.of D
abbrev Y := TopCat.of {x : D // x ≠ hi}

def i : Y ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def V : Opens X := ⟨{x | x ≠ lo}, Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (by
  intro a b hab ha hb
  exact ha (le_antisymm (hb ▸ hab) (lo_le a)))⟩

def basic (x : D) : Opens X :=
  ⟨Set.Ici x, Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (isUpperSet_Ici x)⟩

lemma upper {U : Opens X} {a b : D} (h : a ≤ b) (ha : a ∈ U) : b ∈ U :=
  Topology.IsUpperSet.isOpen_iff_isUpperSet.mp U.isOpen h ha

lemma spec {a b : D} (h : a ≤ b) : b ⤳ a :=
  Topology.IsUpperSet.specializes_iff_le.mpr h

lemma subeq {U : Opens X} (f : TopCat.of U ⟶ TopCat.of ℤ)
    (a b : U) (h : a.val ≤ b.val) : f a = f b :=
  ((IsInducing.subtypeVal.specializes_iff.mp (spec h)).map f.hom.continuous).eq.symm

lemma subeqY {U : Opens Y} (f : TopCat.of U ⟶ TopCat.of ℤ)
    (a b : U) (h : a.val.val ≤ b.val.val) : f a = f b :=
  ((IsInducing.subtypeVal.specializes_iff.mp
    (IsInducing.subtypeVal.specializes_iff.mp (spec h))).map f.hom.continuous).eq.symm

def rings (T : TopCat.{0}) : CategoryTheory.Sheaf (Opens.grothendieckTopology T) RingCat.{0} :=
  ⟨TopCat.presheafToTopCommRing T (TopCommRingCat.of ℤ) ⋙ forget₂ CommRingCat RingCat,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat) _).mpr
      (TopCat.sheafToTop (X := T) (TopCat.of ℤ)).property⟩

def incl (U : Opens X) : TopCat.of ((Opens.map i).obj U) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun y => ⟨y.val.val, y.property⟩,
    (show Continuous (fun y : (Opens.map i).obj U => y.val.val) from
      continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

instance : (Opens.map i).IsContinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map i)
    (coverPreserving_opens_map i)

def alpha : rings X ⟶ ((Opens.map i).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj (rings Y) where
  hom :=
    { app := fun U => RingCat.ofHom {
        toFun := fun f => incl U.unop ≫ f
        map_one' := rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
      naturality := by intros; ext f; apply TopCat.ext; intro y; rfl }

noncomputable def F : SheafOfModules.{0} (rings X) :=
  (SheafOfModules.pushforward alpha).obj (SheafOfModules.unit (rings Y))

noncomputable def phi : SheafOfModules.unit (rings X) ⟶ F :=
  SheafOfModules.unitToPushforwardObjUnit alpha

abbrev W (U : Opens X) := (Opens.map i).obj U

lemma local_surj : TopCat.Presheaf.IsLocallySurjective
    ((SheafOfModules.toSheaf (rings X)).map phi).hom := by
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hx
  have e : basic x ≤ U := fun y hy => upper hy hx
  refine ⟨basic x, e, ?_, show x ≤ x from le_rfl⟩
  change (TopCat.of (W U) ⟶ TopCat.of ℤ) at t
  by_cases h : x = hi
  · refine ⟨TopCat.ofHom (ContinuousMap.const _ 0), ?_⟩
    apply TopCat.ext
    intro y
    exact (y.val.property (le_antisymm (le_hi _) (h ▸ y.property))).elim
  · let a : W U := ⟨⟨x, h⟩, hx⟩
    refine ⟨TopCat.ofHom (ContinuousMap.const _ (t a)), ?_⟩
    apply TopCat.ext
    intro y
    exact subeqY t a ⟨y.val, e y.property⟩ y.property

lemma discreteW : DiscreteTopology (W V) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro y
  apply isOpen_induced_iff.mpr
  refine ⟨(Subtype.val : {x : D // x ≠ hi} → D) ⁻¹' Set.Ici y.val.val,
    isOpen_induced_iff.mpr ⟨Set.Ici y.val.val,
      Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (isUpperSet_Ici y.val.val), rfl⟩, ?_⟩
  ext z
  constructor
  · intro h
    exact Set.mem_singleton_iff.mpr (Subtype.ext (Subtype.ext
      (middle_eq y.property z.val.property h).symm))
  · rintro rfl
    change z.val.val ≤ z.val.val
    exact le_rfl

def t : TopCat.of (W V) ⟶ TopCat.of ℤ := TopCat.ofHom
  ⟨fun y => (Topology.WithUpperSet.ofUpperSet y.val.val).1.val,
    by letI := discreteW; exact continuous_of_discreteTopology⟩

def wp : W V := ⟨⟨p, by decide⟩, by change p ≠ lo; decide⟩
def wq : W V := ⟨⟨q, by decide⟩, by change q ≠ lo; decide⟩

lemma ne_t : t wp ≠ t wq := by change (0 : ℤ) ≠ 1; decide

end OMA.P_mo_196244

open OMA.P_mo_196244

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_196244.main := by
  refine ⟨X, rings X, F, phi, local_surj, lo, V, ?_, ?_, ?_, ?_⟩
  · intro U h
    exact top_unique (fun x _ => upper (lo_le x) h)
  · intro h
    obtain ⟨s, hs⟩ := h t
    change (TopCat.of V ⟶ TopCat.of ℤ) at s
    have hp := congrArg (fun f : TopCat.of (W V) ⟶ TopCat.of ℤ => f wp) hs
    have hq := congrArg (fun f : TopCat.of (W V) ⟶ TopCat.of ℤ => f wq) hs
    change s ⟨p, wp.property⟩ = t wp at hp
    change s ⟨q, wq.property⟩ = t wq at hq
    exact ne_t (hp.symm.trans ((subeq s _ ⟨hi, by change hi ≠ lo; decide⟩ (le_hi p)).trans
      ((subeq s _ ⟨hi, by change hi ≠ lo; decide⟩ (le_hi q)).symm.trans hq)))
  · intro s
    change (TopCat.of V ⟶ TopCat.of ℤ) at s
    refine ⟨TopCat.ofHom (ContinuousMap.const _ (s ⟨hi, by change hi ≠ lo; decide⟩)), ?_⟩
    exact TopCat.ext (fun y => (subeq s y ⟨hi, by change hi ≠ lo; decide⟩ (le_hi y.val)).symm)
  · intro h
    obtain ⟨s, hs⟩ := h t
    change (TopCat.of (W ⊤) ⟶ TopCat.of ℤ) at s
    have hp := congrArg (fun f : TopCat.of (W V) ⟶ TopCat.of ℤ => f wp) hs
    have hq := congrArg (fun f : TopCat.of (W V) ⟶ TopCat.of ℤ => f wq) hs
    let a : W ⊤ := ⟨⟨lo, by decide⟩, trivial⟩
    let b : W ⊤ := ⟨wp.val, trivial⟩
    let c : W ⊤ := ⟨wq.val, trivial⟩
    change s b = t wp at hp
    change s c = t wq at hq
    exact ne_t (hp.symm.trans ((subeqY s a b (lo_le p)).symm.trans
      ((subeqY s a c (lo_le q)).trans hq)))
