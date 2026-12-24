import OMAStatements.S_mo_196215
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_196215 CategoryTheory

universe u

namespace X411W2

/-! ### The Mathlib category attached to an additive category -/

/-- The type of objects, used to carry the Mathlib category structure. -/
def AC (C : AdditiveCategory.{u}) : Type u := C.Obj

instance catInst (C : AdditiveCategory.{u}) : Category.{u} (AC C) where
  Hom X Y := C.Hom X Y
  id X := C.id X
  comp f g := C.comp g f
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  assoc f g h := C.assoc h g f

instance homZero (C : AdditiveCategory.{u}) (X Y : AC C) : Zero (X ⟶ Y) := ⟨C.zero X Y⟩
instance homAdd (C : AdditiveCategory.{u}) (X Y : AC C) : Add (X ⟶ Y) := ⟨fun f g => C.add f g⟩
instance homNeg (C : AdditiveCategory.{u}) (X Y : AC C) : Neg (X ⟶ Y) := ⟨fun f => C.neg f⟩

instance homGroup (C : AdditiveCategory.{u}) (X Y : AC C) : AddCommGroup (X ⟶ Y) where
  add_assoc f g h := C.add_assoc f g h
  add_comm f g := C.add_comm f g
  zero_add f := C.zero_add f
  add_zero f := (C.add_comm _ _).trans (C.zero_add f)
  neg_add_cancel f := C.neg_add_cancel f
  nsmul := nsmulRec
  zsmul := zsmulRec

instance preaddInst (C : AdditiveCategory.{u}) : Preadditive (AC C) where
  add_comp _ _ _ f f' g := C.comp_add g f f'
  comp_add _ _ _ f g g' := C.add_comp g g' f

/-- The zero object. -/
def zo (C : AdditiveCategory.{u}) : AC C := C.zeroObj

variable {C : AdditiveCategory.{u}}

/-! ### Kernels and cokernels -/

section Ker
variable {K X Y Q : AC C}

lemma ker_w {k : K ⟶ X} {f : X ⟶ Y} (h : IsKernel C k f) : k ≫ f = 0 := h.1

lemma ker_lift {k : K ⟶ X} {f : X ⟶ Y} (h : IsKernel C k f) {W : AC C} (t : W ⟶ X)
    (ht : t ≫ f = 0) : ∃ u : W ⟶ K, u ≫ k = t := (h.2 t ht).exists

lemma ker_mono {k : K ⟶ X} {f : X ⟶ Y} (h : IsKernel C k f) {W : AC C} (a b : W ⟶ K)
    (e : a ≫ k = b ≫ k) : a = b := by
  have hw : (b ≫ k) ≫ f = 0 := by rw [Category.assoc, ker_w h, Limits.comp_zero]
  exact (h.2 (b ≫ k) hw).unique e rfl

lemma mk_ker {k : K ⟶ X} {f : X ⟶ Y} (w : k ≫ f = 0)
    (l : ∀ (W : AC C) (t : W ⟶ X), t ≫ f = 0 → ∃ u : W ⟶ K, u ≫ k = t)
    (m : ∀ (W : AC C) (a : W ⟶ K), a ≫ k = 0 → a = 0) : IsKernel C k f := by
  refine ⟨w, ?_⟩
  intro (W : AC C) (t : W ⟶ X) ht
  obtain ⟨u, hu⟩ := l W t ht
  refine ⟨u, hu, ?_⟩
  intro (v : W ⟶ K) hv
  have := m W (v - u) (by
    rw [Preadditive.sub_comp, sub_eq_zero]; exact Eq.trans hv hu.symm)
  have h2 : v = u := sub_eq_zero.1 this
  exact h2

lemma coker_w {q : Y ⟶ Q} {f : X ⟶ Y} (h : IsCokernel C q f) : f ≫ q = 0 := h.1

lemma coker_desc {q : Y ⟶ Q} {f : X ⟶ Y} (h : IsCokernel C q f) {W : AC C} (t : Y ⟶ W)
    (ht : f ≫ t = 0) : ∃ u : Q ⟶ W, q ≫ u = t := (h.2 t ht).exists

lemma coker_epi {q : Y ⟶ Q} {f : X ⟶ Y} (h : IsCokernel C q f) {W : AC C} (a b : Q ⟶ W)
    (e : q ≫ a = q ≫ b) : a = b := by
  have hw : f ≫ (q ≫ b) = 0 := by rw [← Category.assoc, coker_w h, Limits.zero_comp]
  exact (h.2 (q ≫ b) hw).unique e rfl

lemma mk_coker {q : Y ⟶ Q} {f : X ⟶ Y} (w : f ≫ q = 0)
    (l : ∀ (W : AC C) (t : Y ⟶ W), f ≫ t = 0 → ∃ u : Q ⟶ W, q ≫ u = t)
    (m : ∀ (W : AC C) (a : Q ⟶ W), q ≫ a = 0 → a = 0) : IsCokernel C q f := by
  refine ⟨w, ?_⟩
  intro (W : AC C) (t : Y ⟶ W) ht
  obtain ⟨u, hu⟩ := l W t ht
  refine ⟨u, hu, ?_⟩
  intro (v : Q ⟶ W) hv
  have := m W (v - u) (by
    rw [Preadditive.comp_sub, sub_eq_zero]; exact Eq.trans hv hu.symm)
  have h2 : v = u := sub_eq_zero.1 this
  exact h2

end Ker

/-! ### Isomorphisms -/

lemma iso_data {X Y : AC C} {f : X ⟶ Y} (h : C.IsIso f) :
    ∃ g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y := h

lemma ker_iso {X Y Z X' Y' Z' : AC C} {i : X ⟶ Y} {p : Y ⟶ Z} {i' : X' ⟶ Y'} {p' : Y' ⟶ Z'}
    (fX : X ⟶ X') (fY : Y ⟶ Y') (fZ : Z ⟶ Z')
    (hX : C.IsIso fX) (hY : C.IsIso fY) (hZ : C.IsIso fZ)
    (h1 : i ≫ fY = fX ≫ i') (h2 : p ≫ fZ = fY ≫ p') (h : IsKernel C i p) :
    IsKernel C i' p' := by
  obtain ⟨gX, x1, x2⟩ := iso_data hX
  obtain ⟨gY, y1, y2⟩ := iso_data hY
  obtain ⟨gZ, z1, z2⟩ := iso_data hZ
  have h1' : i' ≫ gY = gX ≫ i := by
    calc i' ≫ gY = (gX ≫ fX) ≫ i' ≫ gY := by rw [x2, Category.id_comp]
      _ = gX ≫ (fX ≫ i') ≫ gY := by simp only [Category.assoc]
      _ = gX ≫ i ≫ (fY ≫ gY) := by rw [← h1]; simp only [Category.assoc]
      _ = _ := by rw [y1, Category.comp_id]
  have h2' : p' ≫ gZ = gY ≫ p := by
    calc p' ≫ gZ = (gY ≫ fY) ≫ p' ≫ gZ := by rw [y2, Category.id_comp]
      _ = gY ≫ (fY ≫ p') ≫ gZ := by simp only [Category.assoc]
      _ = gY ≫ p ≫ (fZ ≫ gZ) := by rw [← h2]; simp only [Category.assoc]
      _ = _ := by rw [z1, Category.comp_id]
  refine mk_ker ?_ ?_ ?_
  · calc i' ≫ p' = i' ≫ (gY ≫ fY) ≫ p' := by rw [y2, Category.id_comp]
      _ = (i' ≫ gY) ≫ (fY ≫ p') := by simp only [Category.assoc]
      _ = gX ≫ (i ≫ p) ≫ fZ := by rw [h1', ← h2]; simp only [Category.assoc]
      _ = 0 := by rw [ker_w h]; simp
  · intro W t ht
    obtain ⟨u, hu⟩ := ker_lift h (t ≫ gY) (by
      rw [Category.assoc, ← h2', ← Category.assoc, ht, Limits.zero_comp])
    refine ⟨u ≫ fX, ?_⟩
    rw [Category.assoc, ← h1, ← Category.assoc, hu, Category.assoc, y2, Category.comp_id]
  · intro W a ha
    have : a ≫ gX = 0 := by
      apply ker_mono h
      rw [Category.assoc, ← h1', ← Category.assoc, ha, Limits.zero_comp, Limits.zero_comp]
    calc a = a ≫ gX ≫ fX := by rw [x2, Category.comp_id]
      _ = 0 := by rw [← Category.assoc, this, Limits.zero_comp]

/-! ### The opposite additive category -/

/-- The opposite of an additive category. -/
def opC (C : AdditiveCategory.{u}) : AdditiveCategory.{u} where
  Obj := C.Obj
  Hom X Y := C.Hom Y X
  id X := C.id X
  comp g f := C.comp f g
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  assoc h g f := (C.assoc f g h).symm
  zero X Y := C.zero Y X
  add f g := C.add f g
  neg f := C.neg f
  add_assoc f g h := C.add_assoc f g h
  add_comm f g := C.add_comm f g
  zero_add f := C.zero_add f
  neg_add_cancel f := C.neg_add_cancel f
  comp_add g f f' := C.add_comp f f' g
  add_comp g g' f := C.comp_add f g g'
  comp_zero g := C.zero_comp g
  zero_comp g := C.comp_zero g
  zeroObj := C.zeroObj
  zeroObj_id := C.zeroObj_id
  biproduct := C.biproduct
  inl := C.fst
  inr := C.snd
  fst := C.inl
  snd := C.inr
  fst_inl := C.fst_inl
  snd_inr := C.snd_inr
  fst_inr := C.snd_inl
  snd_inl := C.fst_inr
  inl_fst_add_inr_snd := C.inl_fst_add_inr_snd

lemma coker_iso {X Y Z X' Y' Z' : AC C} {i : X ⟶ Y} {p : Y ⟶ Z} {i' : X' ⟶ Y'} {p' : Y' ⟶ Z'}
    (fX : X ⟶ X') (fY : Y ⟶ Y') (fZ : Z ⟶ Z')
    (hX : C.IsIso fX) (hY : C.IsIso fY) (hZ : C.IsIso fZ)
    (h1 : i ≫ fY = fX ≫ i') (h2 : p ≫ fZ = fY ≫ p') (h : IsCokernel C p i) :
    IsCokernel C p' i' := by
  obtain ⟨gX, x1, x2⟩ := iso_data hX
  obtain ⟨gY, y1, y2⟩ := iso_data hY
  obtain ⟨gZ, z1, z2⟩ := iso_data hZ
  have h1' : i' ≫ gY = gX ≫ i := by
    calc i' ≫ gY = (gX ≫ fX) ≫ i' ≫ gY := by rw [x2, Category.id_comp]
      _ = gX ≫ (fX ≫ i') ≫ gY := by simp only [Category.assoc]
      _ = gX ≫ i ≫ (fY ≫ gY) := by rw [← h1]; simp only [Category.assoc]
      _ = _ := by rw [y1, Category.comp_id]
  have h2' : p' ≫ gZ = gY ≫ p := by
    calc p' ≫ gZ = (gY ≫ fY) ≫ p' ≫ gZ := by rw [y2, Category.id_comp]
      _ = gY ≫ (fY ≫ p') ≫ gZ := by simp only [Category.assoc]
      _ = gY ≫ p ≫ (fZ ≫ gZ) := by rw [← h2]; simp only [Category.assoc]
      _ = _ := by rw [z1, Category.comp_id]
  exact ker_iso (C := opC C) (X := (Z : C.Obj)) (Y := (Y : C.Obj)) (Z := (X : C.Obj))
    (X' := (Z' : C.Obj)) (Y' := (Y' : C.Obj)) (Z' := (X' : C.Obj)) (i := p) (p := i)
    (i' := p') (p' := i') gZ gY gX ⟨fZ, z1, z2⟩ ⟨fY, y1, y2⟩ ⟨fX, x1, x2⟩ h2'.symm h1'.symm h

/-! ### Biproducts -/

/-- The biproduct object. -/
def bi (X Y : AC C) : AC C := C.biproduct X Y
def il (X Y : AC C) : X ⟶ bi X Y := C.inl X Y
def ir (X Y : AC C) : Y ⟶ bi X Y := C.inr X Y
def pl (X Y : AC C) : bi X Y ⟶ X := C.fst X Y
def pr (X Y : AC C) : bi X Y ⟶ Y := C.snd X Y

section Bi
variable (X Y : AC C)
@[simp] lemma il_pl : il X Y ≫ pl X Y = 𝟙 X := C.fst_inl X Y
@[simp] lemma ir_pr : ir X Y ≫ pr X Y = 𝟙 Y := C.snd_inr X Y
@[simp] lemma ir_pl : ir X Y ≫ pl X Y = 0 := C.fst_inr X Y
@[simp] lemma il_pr : il X Y ≫ pr X Y = 0 := C.snd_inl X Y
@[simp] lemma il_pl' {W : AC C} (f : X ⟶ W) : il X Y ≫ pl X Y ≫ f = f := by
  rw [← Category.assoc, il_pl, Category.id_comp]
@[simp] lemma ir_pr' {W : AC C} (f : Y ⟶ W) : ir X Y ≫ pr X Y ≫ f = f := by
  rw [← Category.assoc, ir_pr, Category.id_comp]
@[simp] lemma ir_pl' {W : AC C} (f : X ⟶ W) : ir X Y ≫ pl X Y ≫ f = 0 := by
  rw [← Category.assoc, ir_pl, Limits.zero_comp]
@[simp] lemma il_pr' {W : AC C} (f : Y ⟶ W) : il X Y ≫ pr X Y ≫ f = 0 := by
  rw [← Category.assoc, il_pr, Limits.zero_comp]
lemma bi_total : pl X Y ≫ il X Y + pr X Y ≫ ir X Y = 𝟙 (bi X Y) := C.inl_fst_add_inr_snd X Y
variable {X Y}
lemma bi_hom_ext {W : AC C} {f g : W ⟶ bi X Y} (h1 : f ≫ pl X Y = g ≫ pl X Y)
    (h2 : f ≫ pr X Y = g ≫ pr X Y) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← bi_total, Preadditive.comp_add,
    Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, h1, h2]
lemma bi_hom_ext' {W : AC C} {f g : bi X Y ⟶ W} (h1 : il X Y ≫ f = il X Y ≫ g)
    (h2 : ir X Y ≫ f = ir X Y ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← bi_total, Preadditive.add_comp,
    Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, h1, h2]
end Bi

/-! ### Split pairs -/

/-- Splitting data for a pair of maps. -/
def SplitD {X Y Z : AC C} (i : X ⟶ Y) (p : Y ⟶ Z) : Prop :=
  ∃ (r : Y ⟶ X) (s : Z ⟶ Y), i ≫ r = 𝟙 X ∧ s ≫ p = 𝟙 Z ∧ i ≫ p = 0 ∧ s ≫ r = 0 ∧
    r ≫ i + p ≫ s = 𝟙 Y

lemma SplitD.op {X Y Z : AC C} {i : X ⟶ Y} {p : Y ⟶ Z} (h : SplitD i p) :
    SplitD (C := opC C) (X := (Z : C.Obj)) (Y := (Y : C.Obj)) (Z := (X : C.Obj)) p i := by
  obtain ⟨r, s, h1, h2, h3, h4, h5⟩ := h
  exact ⟨s, r, h2, h1, h3, h4, (add_comm (p ≫ s) (r ≫ i)).trans h5⟩

lemma SplitD.ker {X Y Z : AC C} {i : X ⟶ Y} {p : Y ⟶ Z} (h : SplitD i p) : IsKernel C i p := by
  obtain ⟨r, s, h1, h2, h3, h4, h5⟩ := h
  refine mk_ker h3 (fun W t ht => ⟨t ≫ r, ?_⟩) (fun W a ha => ?_)
  · rw [Category.assoc, eq_sub_of_add_eq h5, Preadditive.comp_sub, ← Category.assoc t p s, ht]
    simp
  · rw [← Category.comp_id a, ← h1, ← Category.assoc, ha, Limits.zero_comp]

lemma SplitD.split {X Y Z : AC C} {i : X ⟶ Y} {p : Y ⟶ Z} (h : SplitD i p) :
    IsSplitConflation C i p := by
  refine ⟨h.ker, h.op.ker, ?_⟩
  obtain ⟨r, s, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, h1⟩

lemma split_data {X Y Z : AC C} {i : X ⟶ Y} {p : Y ⟶ Z} (h : IsSplitConflation C i p) :
    SplitD i p := by
  obtain ⟨hk, hc, r, hr⟩ := h
  have hr : i ≫ r = 𝟙 X := hr
  obtain ⟨s, hs⟩ := coker_desc hc (𝟙 Y - r ≫ i) (by
    rw [Preadditive.comp_sub, ← Category.assoc, hr]; simp)
  have h2 : s ≫ p = 𝟙 Z := by
    apply coker_epi hc
    rw [← Category.assoc, hs, Preadditive.sub_comp, Category.assoc, ker_w hk]; simp
  have h4 : s ≫ r = 0 := by
    apply coker_epi hc
    rw [← Category.assoc, hs, Preadditive.sub_comp, Category.assoc, hr]; simp
  exact ⟨r, s, hr, h2, ker_w hk, h4, by rw [hs]; abel⟩

lemma split_iff {X Y Z : AC C} {i : X ⟶ Y} {p : Y ⟶ Z} :
    IsSplitConflation C i p ↔ SplitD i p := ⟨split_data, SplitD.split⟩

lemma split_iso {X Y Z X' Y' Z' : AC C} {i : X ⟶ Y} {p : Y ⟶ Z} {i' : X' ⟶ Y'} {p' : Y' ⟶ Z'}
    (fX : X ⟶ X') (fY : Y ⟶ Y') (fZ : Z ⟶ Z')
    (hX : C.IsIso fX) (hY : C.IsIso fY) (hZ : C.IsIso fZ)
    (h1 : i ≫ fY = fX ≫ i') (h2 : p ≫ fZ = fY ≫ p') (h : IsSplitConflation C i p) :
    IsSplitConflation C i' p' := by
  refine ⟨ker_iso fX fY fZ hX hY hZ h1 h2 h.1, coker_iso fX fY fZ hX hY hZ h1 h2 h.2.1, ?_⟩
  obtain ⟨hk, hc, r, hr⟩ := h
  have hr : i ≫ r = 𝟙 X := hr
  obtain ⟨gX, x1, x2⟩ := iso_data hX
  obtain ⟨gY, y1, y2⟩ := iso_data hY
  refine ⟨gY ≫ r ≫ fX, ?_⟩
  show i' ≫ gY ≫ r ≫ fX = 𝟙 X'
  calc i' ≫ gY ≫ r ≫ fX = (gX ≫ fX) ≫ i' ≫ gY ≫ r ≫ fX := by rw [x2, Category.id_comp]
    _ = gX ≫ (fX ≫ i') ≫ gY ≫ r ≫ fX := by simp only [Category.assoc]
    _ = gX ≫ i ≫ (fY ≫ gY) ≫ r ≫ fX := by rw [← h1]; simp only [Category.assoc]
    _ = gX ≫ (i ≫ r) ≫ fX := by rw [y1]; simp only [Category.assoc, Category.id_comp]
    _ = 𝟙 X' := by rw [hr, Category.id_comp, x2]

lemma split_id (X : AC C) : SplitD (𝟙 X) (0 : X ⟶ zo C) := by
  refine ⟨𝟙 X, 0, by simp, ?_, by simp, by simp, by simp⟩
  rw [Limits.zero_comp]
  exact C.zeroObj_id.symm

lemma split_comp {X Y Z W U : AC C} {i : X ⟶ Y} {p : Y ⟶ W} {j : Y ⟶ Z} {q : Z ⟶ U}
    (h1 : SplitD i p) (h2 : SplitD j q) :
    ∃ (V : AC C) (r : Z ⟶ V), SplitD (i ≫ j) r := by
  obtain ⟨r, s, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨r', s', b1, b2, b3, b4, b5⟩ := h2
  refine ⟨bi W U, r' ≫ p ≫ il W U + q ≫ ir W U, r' ≫ r,
    pl W U ≫ s ≫ j + pr W U ≫ s', ?_, ?_, ?_, ?_, ?_⟩
  · simp [reassoc_of% b1, a1]
  · apply bi_hom_ext' <;> apply bi_hom_ext <;>
      simp [reassoc_of% b1, b2, reassoc_of% b3, reassoc_of% b4, reassoc_of% a2]
  · simp [reassoc_of% b1, reassoc_of% a3, reassoc_of% b3]
  · simp [reassoc_of% b1, a4, reassoc_of% b4]
  · have : r' ≫ (r ≫ i + p ≫ s) ≫ j + q ≫ s' = 𝟙 Z := by rw [a5, Category.id_comp, b5]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, il_pl', il_pr',
      ir_pl', ir_pr', Limits.comp_zero, add_zero, zero_add] at this ⊢
    rw [← this]; abel

lemma split_push {X Y Z X' : AC C} {i : X ⟶ Y} {p : Y ⟶ Z} (f : X ⟶ X') (h : SplitD i p) :
    ∃ (Y' : AC C) (i' : X' ⟶ Y') (g : Y ⟶ Y') (p' : Y' ⟶ Z),
      IsPushout C i f g i' ∧ SplitD i' p' := by
  obtain ⟨r, s, a1, a2, a3, a4, a5⟩ := h
  refine ⟨bi X' Z, il X' Z, r ≫ f ≫ il X' Z + p ≫ ir X' Z, pr X' Z, ⟨?_, ?_⟩, ?_⟩
  · show i ≫ (r ≫ f ≫ il X' Z + p ≫ ir X' Z) = f ≫ il X' Z
    simp [reassoc_of% a1, reassoc_of% a3]
  · intro (W : AC C) (v₁ : Y ⟶ W) (v₂ : X' ⟶ W) hv
    have hv : i ≫ v₁ = f ≫ v₂ := hv
    refine ⟨(pl X' Z ≫ v₂ + pr X' Z ≫ s ≫ v₁ : bi X' Z ⟶ W), ⟨?_, ?_⟩, ?_⟩
    · show (r ≫ f ≫ il X' Z + p ≫ ir X' Z) ≫ (pl X' Z ≫ v₂ + pr X' Z ≫ s ≫ v₁) = v₁
      have : (r ≫ i + p ≫ s) ≫ v₁ = v₁ := by rw [a5, Category.id_comp]
      simpa [← hv] using this
    · show il X' Z ≫ (pl X' Z ≫ v₂ + pr X' Z ≫ s ≫ v₁) = v₂
      simp
    · intro (h : bi X' Z ⟶ W) ⟨h1, h2⟩
      have h1 : (r ≫ f ≫ il X' Z + p ≫ ir X' Z) ≫ h = v₁ := h1
      have h2 : il X' Z ≫ h = v₂ := h2
      apply bi_hom_ext'
      · simp [h2]
      · rw [← h1]; simp [reassoc_of% a4, reassoc_of% a2]
  · exact ⟨pl X' Z, ir X' Z, by simp, by simp, by simp, by simp, bi_total _ _⟩

/-- The split exact structure. -/
def splitE (C : AdditiveCategory.{u}) : ExactStructure C where
  conflation i p := IsSplitConflation C i p
  isKernel_of_conflation h := h.1
  isCokernel_of_conflation h := h.2.1
  closed_under_iso fX fY fZ hX hY hZ h1 h2 h := split_iso fX fY fZ hX hY hZ h1 h2 h
  id_inflation X := (split_id (C := C) X).split
  id_deflation X := (split_id (C := opC C) X).op.split
  comp_inflation h1 h2 := by
    obtain ⟨V, r, h⟩ := split_comp (split_data h1) (split_data h2)
    exact ⟨V, r, h.split⟩
  comp_deflation {X Y Z W U i p j q} h1 h2 := by
    obtain ⟨V, r, h⟩ := split_comp (C := opC C) (split_data h2).op (split_data h1).op
    exact ⟨V, r, SplitD.split (SplitD.op h)⟩
  pushout_inflation f h := by
    obtain ⟨Y', i', g, p', h1, h2⟩ := split_push f (split_data h)
    exact ⟨Y', i', g, p', h1, h2.split⟩
  pullback_deflation f h := by
    obtain ⟨Y', i', g, p', h1, h2⟩ := split_push (C := opC C) f (split_data h).op
    exact ⟨Y', p', g, i', h1, SplitD.split (SplitD.op h2)⟩

lemma isIso_mk {X Y : AC C} (f : X ⟶ Y) (g : Y ⟶ X) (h1 : f ≫ g = 𝟙 X) (h2 : g ≫ f = 𝟙 Y) :
    C.IsIso f := ⟨g, h1, h2⟩

lemma isIso_id (X : AC C) : C.IsIso (𝟙 X) := ⟨𝟙 X, C.id_comp _, C.id_comp _⟩

lemma split_min (E' : ExactStructure C) {X Y Z : AC C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : SplitD i p) : E'.conflation i p := by
  have hc : IsCokernel C p i := h.split.2.1
  obtain ⟨r, s, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨Y', i', g, p', ⟨hw, hp⟩, hc'⟩ :=
    E'.pushout_inflation (0 : zo C ⟶ X) (E'.id_deflation Z)
  change AC C at Y'
  change X ⟶ Y' at i'
  change Z ⟶ Y' at g
  change Y' ⟶ Z at p'
  have hck := E'.isCokernel_of_conflation hc'
  have hz : ∀ {W : AC C} (a b : zo C ⟶ W), a = b := by
    intro W a b
    have h0 : 𝟙 (zo C) = 0 := C.zeroObj_id
    rw [← Category.id_comp a, ← Category.id_comp b, h0, Limits.zero_comp, Limits.zero_comp]
  obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := hp (Z := Y) s i (hz _ _)
  change Y' ⟶ Y at φ
  have hφ1 : g ≫ φ = s := hφ1
  have hφ2 : i' ≫ φ = i := hφ2
  have hii : φ ≫ (r ≫ i' + p ≫ g) = 𝟙 Y' := by
    refine (hp (Z := Y') g i' (hz _ _)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · show g ≫ φ ≫ (r ≫ i' + p ≫ g) = g
      rw [reassoc_of% hφ1]; simp [reassoc_of% a4, reassoc_of% a2]
    · show i' ≫ φ ≫ (r ≫ i' + p ≫ g) = i'
      rw [reassoc_of% hφ2]; simp [reassoc_of% a1, reassoc_of% a3]
    · exact Category.comp_id g
    · exact Category.comp_id i'
  have hii' : (r ≫ i' + p ≫ g) ≫ φ = 𝟙 Y := by
    simp only [Preadditive.add_comp, Category.assoc, hφ1, hφ2, a5]
  obtain ⟨ψ, hψ⟩ := coker_desc hck (φ ≫ p) (by rw [reassoc_of% hφ2, a3])
  obtain ⟨χ, hχ⟩ := coker_desc hc ((r ≫ i' + p ≫ g) ≫ p') (by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, reassoc_of% a1,
      reassoc_of% a3, Limits.zero_comp, add_zero]
    exact coker_w hck)
  refine E'.closed_under_iso (𝟙 X) φ ψ (isIso_id X) (isIso_mk _ _ hii hii') (isIso_mk ψ χ ?_ ?_)
    ?_ ?_ hc'
  · apply coker_epi hck
    rw [reassoc_of% hψ, hχ, reassoc_of% hii, Category.comp_id]
  · apply coker_epi hc
    rw [reassoc_of% hχ, hψ, reassoc_of% hii', Category.comp_id]
  · show i' ≫ φ = 𝟙 X ≫ i
    rw [hφ2, Category.id_comp]
  · exact hψ

/-! ### The maximal exact structure of a quasi-abelian category -/

section Push
variable {X Y X' P : AC C}

lemma mk_push {i : X ⟶ Y} {f : X ⟶ X'} {q₁ : Y ⟶ P} {q₂ : X' ⟶ P} (w : i ≫ q₁ = f ≫ q₂)
    (l : ∀ (W : AC C) (v₁ : Y ⟶ W) (v₂ : X' ⟶ W), i ≫ v₁ = f ≫ v₂ →
      ∃ h : P ⟶ W, q₁ ≫ h = v₁ ∧ q₂ ≫ h = v₂)
    (m : ∀ (W : AC C) (h : P ⟶ W), q₁ ≫ h = 0 → q₂ ≫ h = 0 → h = 0) :
    IsPushout C i f q₁ q₂ := by
  refine ⟨w, ?_⟩
  intro (W : AC C) (v₁ : Y ⟶ W) (v₂ : X' ⟶ W) hv
  obtain ⟨h, h1, h2⟩ := l W v₁ v₂ hv
  refine ⟨h, ⟨h1, h2⟩, ?_⟩
  intro (k : P ⟶ W) ⟨k1, k2⟩
  have k1 : q₁ ≫ k = v₁ := k1
  have k2 : q₂ ≫ k = v₂ := k2
  have := m W (k - h) (by rw [Preadditive.comp_sub, k1, h1, sub_self])
    (by rw [Preadditive.comp_sub, k2, h2, sub_self])
  have h3 : k = h := sub_eq_zero.1 this
  exact h3

lemma push_w {i : X ⟶ Y} {f : X ⟶ X'} {q₁ : Y ⟶ P} {q₂ : X' ⟶ P}
    (h : IsPushout C i f q₁ q₂) : i ≫ q₁ = f ≫ q₂ := h.1

lemma push_desc {i : X ⟶ Y} {f : X ⟶ X'} {q₁ : Y ⟶ P} {q₂ : X' ⟶ P}
    (h : IsPushout C i f q₁ q₂) {W : AC C} (v₁ : Y ⟶ W) (v₂ : X' ⟶ W) (hv : i ≫ v₁ = f ≫ v₂) :
    ∃ h : P ⟶ W, q₁ ≫ h = v₁ ∧ q₂ ≫ h = v₂ := (h.2 v₁ v₂ hv).exists

lemma push_ext {i : X ⟶ Y} {f : X ⟶ X'} {q₁ : Y ⟶ P} {q₂ : X' ⟶ P}
    (h : IsPushout C i f q₁ q₂) {W : AC C} (a b : P ⟶ W) (h1 : q₁ ≫ a = q₁ ≫ b)
    (h2 : q₂ ≫ a = q₂ ≫ b) : a = b := by
  have hv : i ≫ q₁ ≫ b = f ≫ q₂ ≫ b := by
    rw [← Category.assoc, push_w h, Category.assoc]
  exact (h.2 (q₁ ≫ b) (q₂ ≫ b) hv).unique ⟨h1, h2⟩ ⟨rfl, rfl⟩

end Push

/-- The category has cokernels. -/
def HasCok (C : AdditiveCategory.{u}) : Prop :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y), ∃ (Q : C.Obj) (q : C.Hom Y Q), IsCokernel C q f

/-- Kernels are stable under pushout. -/
def PushKer (C : AdditiveCategory.{u}) : Prop :=
  ∀ {W X Y P : C.Obj} {i : C.Hom W X} {f : C.Hom W Y} {q₁ : C.Hom X P} {q₂ : C.Hom Y P},
    (∃ (Z : C.Obj) (g : C.Hom X Z), IsKernel C i g) → IsPushout C i f q₁ q₂ →
    ∃ (Z' : C.Obj) (g' : C.Hom P Z'), IsKernel C q₂ g'

lemma push_exists (hc : HasCok C) {X Y X' : AC C} (i : X ⟶ Y) (f : X ⟶ X') :
    ∃ (P : AC C) (q₁ : Y ⟶ P) (q₂ : X' ⟶ P), IsPushout C i f q₁ q₂ := by
  obtain ⟨Q, q, hq⟩ := hc (i ≫ il Y X' - f ≫ ir Y X')
  change AC C at Q
  change bi Y X' ⟶ Q at q
  have hw := coker_w hq
  rw [Preadditive.sub_comp, sub_eq_zero] at hw
  refine ⟨Q, il Y X' ≫ q, ir Y X' ≫ q, mk_push (by simpa using hw) ?_ ?_⟩
  · intro W v₁ v₂ hv
    obtain ⟨u, hu⟩ := coker_desc hq (pl Y X' ≫ v₁ + pr Y X' ≫ v₂) (by
      simp [hv])
    exact ⟨u, by simp [hu], by simp [hu]⟩
  · intro W h h1 h2
    apply coker_epi hq
    apply bi_hom_ext' <;> simp_all

/-- A kernel is the kernel of its cokernel. -/
lemma ker_of_coker {X Y Q Z : AC C} {i : X ⟶ Y} {g : Y ⟶ Z} {q : Y ⟶ Q}
    (h : IsKernel C i g) (hq : IsCokernel C q i) : IsKernel C i q := by
  obtain ⟨u, hu⟩ := coker_desc hq g (ker_w h)
  refine mk_ker (coker_w hq) (fun W t ht => ker_lift h t ?_) (fun W a ha => ?_)
  · rw [← hu, reassoc_of% ht, Limits.zero_comp]
  · exact ker_mono h _ _ (by rw [ha, Limits.zero_comp])

/-- Kernel-cokernel pairs. -/
def KC {X Y Z : AC C} (i : X ⟶ Y) (p : Y ⟶ Z) : Prop := IsKernel C i p ∧ IsCokernel C p i

lemma KC.op {X Y Z : AC C} {i : X ⟶ Y} {p : Y ⟶ Z} (h : KC i p) :
    KC (C := opC C) (X := (show C.Obj from Z)) (Y := (show C.Obj from Y))
      (Z := (show C.Obj from X)) p i := ⟨h.2, h.1⟩

lemma kc_push (hc : HasCok C) (hk : PushKer C) {X Y Z X' : AC C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (f : X ⟶ X') (h : KC i p) :
    ∃ (Y' : AC C) (i' : X' ⟶ Y') (g : Y ⟶ Y') (p' : Y' ⟶ Z),
      IsPushout C i f g i' ∧ KC i' p' := by
  obtain ⟨P, g, i', hP⟩ := push_exists hc i f
  obtain ⟨Z', g', hg'⟩ := hk ⟨_, _, h.1⟩ hP
  obtain ⟨p', h1, h2⟩ := push_desc hP p 0 (by rw [ker_w h.1, Limits.comp_zero])
  have hcok : IsCokernel C p' i' := by
    refine mk_coker h2 (fun W t ht => ?_) (fun W a ha => ?_)
    · obtain ⟨u, hu⟩ := coker_desc h.2 (g ≫ t) (by
        rw [← Category.assoc, push_w hP, Category.assoc, ht, Limits.comp_zero])
      refine ⟨u, push_ext hP _ _ ?_ ?_⟩
      · rw [reassoc_of% h1, hu]
      · rw [reassoc_of% h2, ht, Limits.zero_comp]
    · apply coker_epi h.2
      rw [← h1, Category.assoc, ha, Limits.comp_zero, Limits.comp_zero]
  exact ⟨P, i', g, p', hP, ker_of_coker hg' hcok, hcok⟩

lemma kc_comp (hc : HasCok C) (hk : PushKer C) {X Y Z W U : AC C} {i : X ⟶ Y} {p : Y ⟶ W}
    {j : Y ⟶ Z} {q : Z ⟶ U} (h1 : KC i p) (h2 : KC j q) :
    ∃ (V : AC C) (r : Z ⟶ V), KC (i ≫ j) r := by
  obtain ⟨P, p', j', hP⟩ := push_exists hc j p
  obtain ⟨Z', g', hg'⟩ := hk ⟨_, _, h2.1⟩ hP
  obtain ⟨v, hv1, hv2⟩ := push_desc hP q 0 (by rw [ker_w h2.1, Limits.comp_zero])
  have hw : (i ≫ j) ≫ p' = 0 := by
    rw [Category.assoc, push_w hP, ← Category.assoc, ker_w h1.1, Limits.zero_comp]
  refine ⟨P, p', mk_ker hw (fun T t ht => ?_) (fun T a ha => ?_),
    mk_coker hw (fun T t ht => ?_) (fun T a ha => ?_)⟩
  · obtain ⟨w, hw⟩ := ker_lift h2.1 t (by rw [← hv1, reassoc_of% ht, Limits.zero_comp])
    obtain ⟨x, hx⟩ := ker_lift h1.1 w (by
      apply ker_mono hg'
      rw [Category.assoc, ← push_w hP, reassoc_of% hw, ht, Limits.zero_comp])
    exact ⟨x, by rw [reassoc_of% hx, hw]⟩
  · apply ker_mono h1.1
    apply ker_mono h2.1
    rw [Category.assoc, ha, Limits.zero_comp, Limits.zero_comp]
  · obtain ⟨x, hx⟩ := coker_desc h1.2 (j ≫ t) (by rw [← Category.assoc, ht])
    obtain ⟨y, hy1, hy2⟩ := push_desc hP t x hx.symm
    exact ⟨y, hy1⟩
  · apply push_ext hP
    · rw [ha, Limits.comp_zero]
    · apply coker_epi h1.2
      rw [← reassoc_of% (push_w hP), ha, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]

/-- The maximal exact structure. -/
def maxE (C : AdditiveCategory.{u}) (hc : HasCok C) (hk : PushKer C) (hc' : HasCok (opC C))
    (hk' : PushKer (opC C)) : ExactStructure C where
  conflation i p := IsKernel C i p ∧ IsCokernel C p i
  isKernel_of_conflation h := h.1
  isCokernel_of_conflation h := h.2
  closed_under_iso fX fY fZ hX hY hZ h1 h2 h :=
    ⟨ker_iso fX fY fZ hX hY hZ h1 h2 h.1, coker_iso fX fY fZ hX hY hZ h1 h2 h.2⟩
  id_inflation X :=
    ⟨(split_id (C := C) X).split.1, (split_id (C := C) X).split.2.1⟩
  id_deflation X :=
    ⟨(split_id (C := opC C) X).split.2.1, (split_id (C := opC C) X).split.1⟩
  comp_inflation h1 h2 := kc_comp hc hk h1 h2
  comp_deflation h1 h2 := by
    obtain ⟨V, r, h⟩ := kc_comp (C := opC C) hc' hk' (KC.op h2) (KC.op h1)
    exact ⟨V, r, h.2, h.1⟩
  pushout_inflation f h := kc_push hc hk f h
  pullback_deflation f h := by
    obtain ⟨Y', i', g, p', h1, h2⟩ := kc_push (C := opC C) hc' hk' f (KC.op h)
    exact ⟨Y', p', g, i', h1, h2.2, h2.1⟩

lemma part2 (C : AdditiveCategory.{u}) :
      ∃ E : ExactStructure C,
        (∀ {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z),
          E.conflation i p ↔ IsSplitConflation C i p) ∧
        (∀ (E' : ExactStructure C) {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z),
          E.conflation i p → E'.conflation i p) :=
  ⟨splitE C, fun _ _ => Iff.rfl, fun E' _ _ _ _ _ h => split_min E' (split_data h)⟩

lemma part3 (Q : QuasiAbelianCategory.{u}) :
      ∃ E : ExactStructure Q.toAdditiveCategory,
        (∀ {X Y Z : Q.Obj} (i : Q.Hom X Y) (p : Q.Hom Y Z),
          E.conflation i p ↔
            IsKernel Q.toAdditiveCategory i p ∧ IsCokernel Q.toAdditiveCategory p i) ∧
        (∀ (E' : ExactStructure Q.toAdditiveCategory) {X Y Z : Q.Obj}
            (i : Q.Hom X Y) (p : Q.Hom Y Z),
          E'.conflation i p → E.conflation i p) :=
  ⟨maxE Q.toAdditiveCategory Q.hasCokernel Q.pushout_kernel (fun f => Q.hasKernel f)
    (fun h1 h2 => Q.pullback_cokernel h1 h2), fun _ _ => Iff.rfl,
    fun E' _ _ _ _ _ h => ⟨E'.isKernel_of_conflation h, E'.isCokernel_of_conflation h⟩⟩

/-! ### Complexes in the language of the Mathlib category -/

/-- The object in degree `n`. -/
def ob (X : BoundedChainComplex C) (n : ℤ) : AC C := X.obj n
/-- The differential in degree `n`. -/
def dd (X : BoundedChainComplex C) (n : ℤ) : ob X n ⟶ ob X (n + 1) := X.d n
/-- The components of a chain map. -/
def cf {X Y : BoundedChainComplex C} (f : ChainMap X Y) (n : ℤ) : ob X n ⟶ ob Y n := f.f n

@[simp] lemma dd_dd (X : BoundedChainComplex C) (n : ℤ) : dd X n ≫ dd X (n + 1) = 0 :=
  X.d_comp_d n

@[simp] lemma dd_dd' (X : BoundedChainComplex C) (n : ℤ) {W : AC C} (f : ob X (n + 1 + 1) ⟶ W) :
    dd X n ≫ dd X (n + 1) ≫ f = 0 := by
  rw [← Category.assoc, dd_dd, Limits.zero_comp]

/-- Null-homotopy data in categorical language. -/
def Htp {X Y : BoundedChainComplex C} (u : ∀ n, ob X n ⟶ ob Y n) : Prop :=
  ∃ h : ∀ n : ℤ, ob X (n + 1) ⟶ ob Y n,
    ∀ n : ℤ, u (n + 1) = h n ≫ dd Y n + dd X (n + 1) ≫ h (n + 1)

lemma htp_iff {X Y : BoundedChainComplex C} (f g : ChainMap X Y) :
    ChainHomotopy f g ↔ Htp (fun n => cf f n - cf g n) := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, fun n => (sub_eq_add_neg _ _).trans (hh n)⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, fun n => (sub_eq_add_neg (cf f (n + 1)) (cf g (n + 1))).symm.trans (hh n)⟩

lemma contr_iff (X : BoundedChainComplex C) :
    IsContractible C X ↔ Htp (X := X) (Y := X) (fun n => 𝟙 (ob X n)) := by
  unfold IsContractible
  rw [htp_iff]
  have : (fun n => cf (ChainMap.idMap X) n - cf (⟨fun n => C.zero (X.obj n) (X.obj n),
      fun n => by rw [C.comp_zero, C.zero_comp]⟩ : ChainMap X X) n) = fun n => 𝟙 (ob X n) := by
    funext n
    exact sub_zero (𝟙 (ob X n))
  rw [this]

lemma Htp.neg {X Y : BoundedChainComplex C} {u : ∀ n, ob X n ⟶ ob Y n} (h : Htp u) :
    Htp (fun n => - u n) := by
  obtain ⟨h, hh⟩ := h
  refine ⟨fun n => - h n, fun n => ?_⟩
  simp only [hh n, Preadditive.neg_comp, Preadditive.comp_neg]; abel

lemma Htp.add {X Y : BoundedChainComplex C} {u v : ∀ n, ob X n ⟶ ob Y n} (h : Htp u)
    (k : Htp v) : Htp (fun n => u n + v n) := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨k, hk⟩ := k
  refine ⟨fun n => h n + k n, fun n => ?_⟩
  simp only [hh n, hk n, Preadditive.add_comp, Preadditive.comp_add]; abel

lemma Htp.congr {X Y : BoundedChainComplex C} {u v : ∀ n, ob X n ⟶ ob Y n} (h : Htp u)
    (e : ∀ n, u n = v n) : Htp v := (funext e : u = v) ▸ h

lemma htp_exact {X Y : BoundedChainComplex C} {f g : ChainMap X Y}
    (h : Quot.mk (@ChainHomotopy C X Y) f = Quot.mk _ g) : Htp (fun n => cf f n - cf g n) := by
  have h' := Quot.eqvGen_exact h
  induction h' with
  | rel a b hab => exact (htp_iff a b).1 hab
  | refl a => exact ⟨fun _ => 0, fun n => by simp⟩
  | symm a b hab ih => exact (ih (Quot.eqvGen_sound hab)).neg.congr (fun n => by simp)
  | trans a b c hab hbc ih1 ih2 =>
    exact ((ih1 (Quot.eqvGen_sound hab)).add (ih2 (Quot.eqvGen_sound hbc))).congr
      (fun n => by simp)

/-! ### Contractible cones -/

lemma shift_exists {P : ℤ → Type u} (a : ∀ n, P (n + 1)) :
    ∃ a' : ∀ n, P n, ∀ n, a' (n + 1) = a n := by
  have key : ∀ (k n : ℤ) (h : k + 1 = n + 1), h ▸ a k = a n := by
    intro k n h
    obtain rfl : k = n := by omega
    rfl
  exact ⟨fun m => (Int.sub_add_cancel m 1) ▸ a (m - 1), fun n => key _ _ _⟩

/-- The differential of the cone. -/
def dcone {X Y : BoundedChainComplex C} (f : ChainMap X Y) (n : ℤ) :
    bi (ob X (n + 1)) (ob Y n) ⟶ bi (ob X (n + 1 + 1)) (ob Y (n + 1)) :=
  (pl (ob X (n + 1)) (ob Y n) ≫ (- dd X (n + 1))) ≫
        il (ob X (n + 1 + 1)) (ob Y (n + 1)) +
      (pl (ob X (n + 1)) (ob Y n) ≫ cf f (n + 1) + pr (ob X (n + 1)) (ob Y n) ≫ dd Y n) ≫
        ir (ob X (n + 1 + 1)) (ob Y (n + 1))

lemma cone_components {X Y : BoundedChainComplex C} (f : ChainMap X Y)
    (hc : IsContractible C (mappingCone f)) :
    ∃ (a : ∀ n, ob X (n + 1 + 1) ⟶ ob X (n + 1)) (b : ∀ n, ob Y (n + 1) ⟶ ob X (n + 1))
      (k : ∀ n, ob Y (n + 1) ⟶ ob Y n),
      (∀ n, 𝟙 _ = - (a n ≫ dd X (n + 1)) - dd X (n + 1 + 1) ≫ a (n + 1)
        + cf f (n + 1 + 1) ≫ b (n + 1)) ∧
      (∀ n, b n ≫ dd X (n + 1) = dd Y (n + 1) ≫ b (n + 1)) ∧
      (∀ n, 𝟙 _ = b n ≫ cf f (n + 1) + k n ≫ dd Y n + dd Y (n + 1) ≫ k (n + 1)) := by
  obtain ⟨H, hH⟩ := (contr_iff _).1 hc
  have key : ∀ (H : ∀ n : ℤ, bi (ob X (n + 1 + 1)) (ob Y (n + 1)) ⟶ bi (ob X (n + 1)) (ob Y n))
      (_ : ∀ n, 𝟙 (bi (ob X (n + 1 + 1)) (ob Y (n + 1))) =
        H n ≫ dcone f n + dcone f (n + 1) ≫ H (n + 1)),
    ∃ (a : ∀ n, ob X (n + 1 + 1) ⟶ ob X (n + 1)) (b : ∀ n, ob Y (n + 1) ⟶ ob X (n + 1))
      (k : ∀ n, ob Y (n + 1) ⟶ ob Y n),
      (∀ n, 𝟙 _ = - (a n ≫ dd X (n + 1)) - dd X (n + 1 + 1) ≫ a (n + 1)
        + cf f (n + 1 + 1) ≫ b (n + 1)) ∧
      (∀ n, b n ≫ dd X (n + 1) = dd Y (n + 1) ≫ b (n + 1)) ∧
      (∀ n, 𝟙 _ = b n ≫ cf f (n + 1) + k n ≫ dd Y n + dd Y (n + 1) ≫ k (n + 1)) := by
    intro H hH
    refine ⟨fun n => il _ _ ≫ H n ≫ pl _ _, fun n => ir _ _ ≫ H n ≫ pl _ _,
      fun n => ir _ _ ≫ H n ≫ pr _ _, fun n => ?_, fun n => ?_, fun n => ?_⟩
    · have h := congrArg (fun t => il _ _ ≫ t ≫ pl _ _) (hH n)
      simp only [dcone] at h
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, il_pl, ir_pl,
        il_pl', il_pr', Limits.comp_zero, add_zero, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.id_comp, Category.comp_id] at h ⊢
      rw [h]; abel
    · have h := congrArg (fun t => ir _ _ ≫ t ≫ pl _ _) (hH n)
      simp only [dcone] at h
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, il_pl, ir_pl,
        ir_pl', ir_pr', Limits.comp_zero, add_zero, zero_add, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.id_comp, Category.comp_id, neg_zero] at h ⊢
      exact eq_of_sub_eq_zero (by rw [← neg_eq_zero, h]; abel)
    · have h := congrArg (fun t => ir _ _ ≫ t ≫ pr _ _) (hH n)
      simp only [dcone] at h
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, il_pr, ir_pr,
        ir_pl', ir_pr', Limits.comp_zero, zero_add, Preadditive.neg_comp,
        Preadditive.comp_neg, Category.id_comp, Category.comp_id, neg_zero] at h ⊢
      exact h
  exact key H hH

lemma iso_of_contr {X Y : BoundedChainComplex C} (f : ChainMap X Y)
    (hc : IsContractible C (mappingCone f)) :
    (HomotopyCat C).IsIso (X := X) (Y := Y) (Quot.mk (@ChainHomotopy C X Y) f) := by
  obtain ⟨a, b, k, h1, h2, h3⟩ := cone_components f hc
  obtain ⟨g, hg⟩ := shift_exists (P := fun m => ob Y m ⟶ ob X m) b
  obtain ⟨a', ha'⟩ := shift_exists (P := fun m => ob X (m + 1) ⟶ ob X m) a
  have hcomm : ∀ m, g m ≫ dd X m = dd Y m ≫ g (m + 1) := by
    intro m
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by ring⟩
    rw [hg, hg, h2]
  let G : ChainMap Y X := ⟨g, hcomm⟩
  refine ⟨Quot.mk _ G, ?_, ?_⟩
  · refine Quot.sound ((htp_iff _ _).2 ⟨a', fun m => ?_⟩)
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by ring⟩
    show cf f (n + 1 + 1) ≫ g (n + 1 + 1) - 𝟙 _ = _
    rw [ha', ha', hg, h1 n]; abel
  · refine Quot.sound ((htp_iff _ _).2 ⟨fun n => - k n, fun n => ?_⟩)
    show g (n + 1) ≫ cf f (n + 1) - 𝟙 _ = _
    rw [hg, h3 n]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg]; abel

/-! ### Acyclic complexes -/

/-- Acyclicity in categorical language. -/
lemma acyc_iff (E : ExactStructure C) (X : BoundedChainComplex C) : IsAcyclic E X ↔
    ∃ (Z : ℤ → AC C) (m : ∀ n, Z n ⟶ ob X n) (e : ∀ n, ob X n ⟶ Z (n + 1)),
      (∀ n, e n ≫ m (n + 1) = dd X n) ∧ ∀ n, E.conflation (m n) (e n) := Iff.rfl

lemma contr_of_split {X : BoundedChainComplex C} (E : ExactStructure C)
    (hE : ∀ {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z),
        E.conflation i p ↔ IsSplitConflation C i p) (h : IsAcyclic E X) :
    IsContractible C X := by
  obtain ⟨Z, m, e, h1, h2⟩ := (acyc_iff E X).1 h
  choose r s a1 a2 a3 a4 a5 using fun n => split_data ((hE _ _).1 (h2 n))
  refine (contr_iff X).2 ⟨fun n => r (n + 1) ≫ s n, fun n => ?_⟩
  simp only [← h1, Category.assoc]
  rw [reassoc_of% (a2 n), reassoc_of% (a1 (n + 1 + 1)), a5]

/-- The zero map from the zero complex. -/
def zmap (X : BoundedChainComplex C) : ChainMap (zeroComplex C) X where
  f n := C.zero _ _
  comm n := by rw [C.comp_zero, C.zero_comp]

lemma zo_ext {W : AC C} (a b : zo C ⟶ W) : a = b := by
  have h0 : 𝟙 (zo C) = 0 := C.zeroObj_id
  rw [← Category.id_comp a, ← Category.id_comp b, h0, Limits.zero_comp, Limits.zero_comp]

lemma zo_ext' {W : AC C} (a b : W ⟶ zo C) : a = b := by
  have h0 : 𝟙 (zo C) = 0 := C.zeroObj_id
  rw [← Category.comp_id a, ← Category.comp_id b, h0, Limits.comp_zero, Limits.comp_zero]

lemma zmap_qis (E : ExactStructure C) (X : BoundedChainComplex C) (h : IsAcyclic E X) :
    IsQuasiIso E (Quot.mk (@ChainHomotopy C (zeroComplex C) X) (zmap X)) := by
  refine ⟨zmap X, rfl, ?_⟩
  obtain ⟨Z, m, e, h1, h2⟩ := (acyc_iff E X).1 h
  refine (acyc_iff E _).2 ⟨Z, fun n => m n ≫ ir (zo C) (ob X n),
    fun n => pr (zo C) (ob X n) ≫ e n, fun n => ?_, fun n => ?_⟩
  · have hd : (pl (zo C) (ob X n) ≫ (-(0 : zo C ⟶ zo C))) ≫ il (zo C) (ob X (n + 1)) +
        (pl (zo C) (ob X n) ≫ (0 : zo C ⟶ ob X (n + 1)) + pr (zo C) (ob X n) ≫ dd X n) ≫
          ir (zo C) (ob X (n + 1)) =
        (pr (zo C) (ob X n) ≫ e n) ≫ m (n + 1) ≫ ir (zo C) (ob X (n + 1)) := by
      rw [← h1 n]; simp
    exact hd.symm
  · refine E.closed_under_iso (𝟙 (Z n)) (ir (zo C) (ob X n)) (𝟙 (Z (n + 1)))
      (isIso_id _) (isIso_mk _ (pr (zo C) (ob X n)) (ir_pr _ _) ?_) (isIso_id _) ?_ ?_ (h2 n)
    · show pr (zo C) (ob X n) ≫ ir (zo C) (ob X n) = 𝟙 (bi (zo C) (ob X n))
      rw [← bi_total, zo_ext' (pl (zo C) (ob X n)) 0]; simp
    · show m n ≫ ir (zo C) (ob X n) = 𝟙 _ ≫ m n ≫ ir (zo C) (ob X n)
      rw [Category.id_comp]
    · show e n ≫ 𝟙 _ = ir (zo C) (ob X n) ≫ pr (zo C) (ob X n) ≫ e n
      rw [Category.comp_id, ir_pr']

lemma conf_zero (E : ExactStructure C) {X Y Z : AC C} (hX : IsZeroObj C X) (hY : IsZeroObj C Y)
    (hZ : IsZeroObj C Z) (i : X ⟶ Y) (p : Y ⟶ Z) : E.conflation i p := by
  have hX : 𝟙 X = 0 := hX
  have hY : 𝟙 Y = 0 := hY
  have hZ : 𝟙 Z = 0 := hZ
  have hi : ∀ {W : AC C}, 𝟙 W = 0 → C.IsIso (0 : zo C ⟶ W) := fun hW =>
    isIso_mk 0 0 (zo_ext _ _) (by rw [hW, Limits.zero_comp])
  refine E.closed_under_iso (0 : zo C ⟶ X) (0 : zo C ⟶ Y) (0 : zo C ⟶ Z) (hi hX) (hi hY) (hi hZ)
    ?_ ?_ (E.id_inflation (zo C))
  · exact zo_ext _ _
  · exact zo_ext _ _

lemma isZero_of_eq {W : AC C} (h : W = zo C) : IsZeroObj C W := by
  subst h; exact C.zeroObj_id

lemma three_d {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z) (h : C.comp p i = C.zero X Z)
    (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    dd (conflationComplex i p h) n = 0 := by
  have : (conflationComplex i p h).d n = C.zero _ _ := by simp [conflationComplex, h0, h1]
  exact this

section Three
variable {X Y Z : AC C} (i : X ⟶ Y) (p : Y ⟶ Z)

/-- The cycle objects of the three-term complex. -/
def cyc (X Z : AC C) (n : ℤ) : AC C := if n = 1 then X else if n = 2 then Z else zo C

/-- The inclusions of the cycle objects. -/
def cycM (h : C.comp p i = C.zero X Z) (n : ℤ) :
    cyc X Z n ⟶ ob (conflationComplex i p h) n :=
  if h1 : n = 1 then by subst h1; exact i
  else if h2 : n = 2 then by subst h2; exact 𝟙 Z
  else 0

/-- The projections on the cycle objects. -/
def cycE (h : C.comp p i = C.zero X Z) (n : ℤ) :
    ob (conflationComplex i p h) n ⟶ cyc X Z (n + 1) :=
  if h1 : n = 0 then by subst h1; exact 𝟙 X
  else if h2 : n = 1 then by subst h2; exact p
  else 0

lemma three_acyclic (E : ExactStructure C) (hE : E.conflation i p) (h : C.comp p i = C.zero X Z) :
    IsAcyclic E (conflationComplex i p h) := by
  refine (acyc_iff E _).2 ⟨cyc X Z, cycM i p h, cycE i p h, fun n => ?_, fun n => ?_⟩
  · by_cases h0 : n = 0
    · subst h0
      exact Category.id_comp i
    by_cases h1 : n = 1
    · subst h1
      exact Category.comp_id p
    have e1 : cycE i p h n = 0 := by simp [cycE, h0, h1]
    rw [e1, three_d i p h n h0 h1, Limits.zero_comp]
  · by_cases h0 : n = 0
    · subst h0
      exact E.id_deflation X
    by_cases h1 : n = 1
    · subst h1
      exact hE
    by_cases h2 : n = 2
    · subst h2
      exact E.id_inflation Z
    apply conf_zero E
    · exact isZero_of_eq (by simp [cyc, h1, h2])
    · exact (conflationComplex i p h).bounded n (by
        show n < 0 ∨ 2 < n
        omega)
    · exact isZero_of_eq (by
        unfold cyc
        rw [if_neg (by omega), if_neg (by omega)])

lemma three_split (h : C.comp p i = C.zero X Z)
    (hc : IsContractible C (conflationComplex i p h)) : ∃ r : Y ⟶ X, i ≫ r = 𝟙 X := by
  obtain ⟨k, hk⟩ := (contr_iff _).1 hc
  refine ⟨k 0, ?_⟩
  have h1 := hk (-1)
  rw [three_d i p h (-1) (by decide) (by decide), Limits.comp_zero, zero_add] at h1
  exact h1.symm

end Three

lemma contr_of_iso_zero {X : BoundedChainComplex C}
    (h : (HomotopyCat C).Isomorphic X (zeroComplex C)) : IsContractible C X := by
  obtain ⟨f, g, h1, -⟩ := h
  induction f using Quot.inductionOn with | _ f => ?_
  induction g using Quot.inductionOn with | _ g => ?_
  have h2 := htp_exact (f := ChainMap.compMap g f) (g := ChainMap.idMap X) h1
  refine (contr_iff X).2 (h2.neg.congr fun n => ?_)
  have e0 : ∀ (a : ob X n ⟶ zo C) (b : zo C ⟶ ob X n), a ≫ b = 0 := fun a b => by
    rw [zo_ext' a 0, Limits.zero_comp]
  have e1 : cf (ChainMap.compMap g f) n = 0 := e0 (cf f n) (cf g n)
  have e2 : cf (ChainMap.idMap X) n = 𝟙 _ := rfl
  rw [e1, e2]
  simp

/-! ### The universal property of the localization -/

section Loc
variable {E : ExactStructure C}

lemma append_mk {X Y Z : BoundedChainComplex C} (q : DerivedZigzag E Y Z)
    (p : DerivedZigzag E X Y) :
    derivedAppendLeft q (Quot.mk (@DerivedRel C E X Y) p) =
      Quot.mk (@DerivedRel C E X Z) (q.append p) := by
  induction q with
  | nil => rfl
  | fwd f r ih => simp only [derivedAppendLeft, DerivedZigzag.append]; rw [ih]; rfl
  | bwd s hs r ih => simp only [derivedAppendLeft, DerivedZigzag.append]; rw [ih]; rfl

lemma loc_iso {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y) (hs : IsQuasiIso E s) :
    (DerivedCat C E).IsIso ((locFunctor C E).map s) :=
  ⟨Quot.mk _ (.bwd s hs (.nil _)), Quot.sound (DerivedRel.bwd_fwd s hs (.nil _)),
    Quot.sound (DerivedRel.fwd_bwd s hs (.nil _))⟩

lemma inv_unique {T : RawCategory.{u}} {X Y : T.Obj} {f : T.Hom X Y} {g g' : T.Hom Y X}
    (h1 : T.comp g f = T.id X) (h2 : T.comp f g' = T.id Y) : g = g' := by
  rw [← T.comp_id g, ← h2, T.assoc, h1, T.id_comp]

lemma map_heq {A B : RawCategory.{u}} {F G : CatFunctor A B} (h : F = G) {X Y : A.Obj}
    (f : A.Hom X Y) : HEq (F.map f) (G.map f) := by subst h; rfl

lemma loc_uniq {T : RawCategory.{u}} (G G' : CatFunctor (DerivedCat C E) T)
    (h : CatFunctor.compCat G (locFunctor C E) = CatFunctor.compCat G' (locFunctor C E)) :
    G = G' := by
  obtain ⟨o, m, mi, mc⟩ := G
  obtain ⟨o', m', mi', mc'⟩ := G'
  obtain rfl : o = o' := congrArg CatFunctor.obj h
  have hf : ∀ {X Y : BoundedChainComplex C} (f : (HomotopyCat C).Hom X Y),
      m ((locFunctor C E).map f) = m' ((locFunctor C E).map f) := fun f =>
    eq_of_heq (map_heq h f)
  have hz : ∀ {X Y : BoundedChainComplex C} (p : DerivedZigzag E X Y),
      m (X := X) (Y := Y) (Quot.mk (@DerivedRel C E X Y) p) =
        m' (X := X) (Y := Y) (Quot.mk (@DerivedRel C E X Y) p) := by
    intro X Y p
    induction p with
    | nil => exact (mi _).trans (mi' _).symm
    | fwd f p ih =>
      have e1 := mc ((locFunctor C E).map f) (Quot.mk (@DerivedRel C E _ _) p)
      have e2 := mc' ((locFunctor C E).map f) (Quot.mk (@DerivedRel C E _ _) p)
      exact (e1.trans (congrArg₂ T.comp (hf f) ih)).trans e2.symm
    | @bwd Y Z s hs p ih =>
      let b : (DerivedCat C E).Hom Y Z := Quot.mk (@DerivedRel C E _ _) (.bwd s hs (.nil _))
      have hb1 : (DerivedCat C E).comp b ((locFunctor C E).map s) = (DerivedCat C E).id _ :=
        Quot.sound (DerivedRel.bwd_fwd s hs (.nil _))
      have hb2 : (DerivedCat C E).comp ((locFunctor C E).map s) b = (DerivedCat C E).id _ :=
        Quot.sound (DerivedRel.fwd_bwd s hs (.nil _))
      have hb : m b = m' b := by
        apply inv_unique (f := m ((locFunctor C E).map s))
        · exact ((mc _ _).symm.trans (congrArg m hb1)).trans (mi _)
        · exact ((congrArg (fun t => T.comp t (m' b)) (hf s)).trans
            ((mc' _ _).symm.trans (congrArg m' hb2))).trans (mi' _)
      have e1 := mc b (Quot.mk (@DerivedRel C E _ _) p)
      have e2 := mc' b (Quot.mk (@DerivedRel C E _ _) p)
      exact (e1.trans (congrArg₂ T.comp hb ih)).trans e2.symm
  have : @m = @m' := by
    funext X Y f
    induction f using Quot.inductionOn with | _ p => exact hz p
  subst this
  rfl

variable {T : RawCategory.{u}} (F : CatFunctor (HomotopyCat C) T)
  (inv : ∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
    IsQuasiIso E s → T.Hom (F.obj Y) (F.obj X))

/-- The action of a functor on zigzags. -/
def zz : ∀ {X Y : BoundedChainComplex C}, DerivedZigzag E X Y → T.Hom (F.obj X) (F.obj Y)
  | _, _, .nil X => T.id (F.obj X)
  | _, _, .fwd f p => T.comp (F.map f) (zz p)
  | _, _, .bwd s hs p => T.comp (inv s hs) (zz p)

lemma zz_nil (X : BoundedChainComplex C) :
    zz F inv (.nil X : DerivedZigzag E X X) = T.id (F.obj X) := by simp only [zz]

lemma zz_fwd {X Y Z : BoundedChainComplex C} (f : (HomotopyCat C).Hom Y Z)
    (p : DerivedZigzag E X Y) : zz F inv (.fwd f p) = T.comp (F.map f) (zz F inv p) := by
  simp only [zz]

lemma zz_bwd {X Y Z : BoundedChainComplex C} (s : (HomotopyCat C).Hom Z Y)
    (hs : IsQuasiIso E s) (p : DerivedZigzag E X Y) :
    zz F inv (.bwd s hs p) = T.comp (inv s hs) (zz F inv p) := by
  simp only [zz]

lemma zz_append {X Y Z : BoundedChainComplex C} (q : DerivedZigzag E Y Z)
    (p : DerivedZigzag E X Y) :
    zz F inv (q.append p) = T.comp (zz F inv q) (zz F inv p) := by
  induction q with
  | nil => rw [zz_nil]; exact (T.id_comp (zz F inv p)).symm
  | fwd f r ih =>
    refine (zz_fwd F inv f (r.append p)).trans ?_
    rw [ih, zz_fwd, T.assoc]
  | bwd s hs r ih =>
    refine (zz_bwd F inv s hs (r.append p)).trans ?_
    rw [ih, zz_bwd, T.assoc]

lemma zz_rel (h1 : ∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y)
      (hs : IsQuasiIso E s), T.comp (inv s hs) (F.map s) = T.id (F.obj X))
    (h2 : ∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y)
      (hs : IsQuasiIso E s), T.comp (F.map s) (inv s hs) = T.id (F.obj Y))
    {X Y : BoundedChainComplex C} {p q : DerivedZigzag E X Y} (h : DerivedRel E p q) :
    zz F inv p = zz F inv q := by
  induction h with
  | fwd_id p =>
    rw [zz_fwd]
    exact (congrArg (fun t => T.comp t (zz F inv p)) (F.map_id _)).trans (T.id_comp _)
  | fwd_comp g f p =>
    rw [zz_fwd, zz_fwd, zz_fwd]
    exact (congrArg (fun t => T.comp t (zz F inv p)) (F.map_comp g f)).trans
      (T.assoc _ _ _).symm
  | bwd_fwd s hs p => rw [zz_bwd, zz_fwd, T.assoc, h1, T.id_comp]
  | fwd_bwd s hs p => rw [zz_fwd, zz_bwd, T.assoc, h2, T.id_comp]
  | cong_fwd f _ ih => rw [zz_fwd, zz_fwd, ih]
  | cong_bwd s hs _ ih => rw [zz_bwd, zz_bwd, ih]

lemma loc_exists (hF : ∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
      IsQuasiIso E s → T.IsIso (F.map s)) :
    ∃ G : CatFunctor (DerivedCat C E) T, CatFunctor.compCat G (locFunctor C E) = F := by
  choose inv h1 h2 using @hF
  refine ⟨{ obj := F.obj
            map := fun {X Y} => Quot.lift (fun p => zz F (fun s hs => inv s hs) p)
              (fun p q h => zz_rel F _ (fun s hs => h1 s hs) (fun s hs => h2 s hs) h)
            map_id := fun X => zz_nil F _ X
            map_comp := ?_ }, ?_⟩
  · intro X Y Z g f
    induction g using Quot.inductionOn with | _ g => ?_
    induction f using Quot.inductionOn with | _ f => ?_
    have : (DerivedCat C E).comp (Quot.mk (@DerivedRel C E _ _) g)
        (Quot.mk (@DerivedRel C E _ _) f) = Quot.mk _ (g.append f) := append_mk g f
    rw [this]
    exact zz_append F _ g f
  · obtain ⟨o, m, mi, mc⟩ := F
    have : ∀ {X Y : BoundedChainComplex C} (f : (HomotopyCat C).Hom X Y),
        T.comp (m f) (T.id (o X)) = m f := fun f => T.comp_id _
    unfold CatFunctor.compCat locFunctor
    congr 1
    funext X Y f
    exact (zz_fwd _ _ f (.nil X)).trans
      ((congrArg (fun t => T.comp (m f) t) (zz_nil _ _ X)).trans (this f))

end Loc

lemma part4 (C : AdditiveCategory.{u}) (E : ExactStructure C) :
      (∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
        IsQuasiIso E s → (DerivedCat C E).IsIso ((locFunctor C E).map s)) ∧
      (∀ (T : RawCategory.{u}) (F : CatFunctor (HomotopyCat C) T),
        (∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
          IsQuasiIso E s → T.IsIso (F.map s)) →
        ∃! G : CatFunctor (DerivedCat C E) T,
          CatFunctor.compCat G (locFunctor C E) = F) ∧
      (∀ {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z) (hE : E.conflation i p),
        ¬ IsSplitConflation C i p →
        (DerivedCat C E).Isomorphic
          (conflationComplex i p (E.isKernel_of_conflation hE).1) (zeroComplex C) ∧
        ¬ (HomotopyCat C).Isomorphic
          (conflationComplex i p (E.isKernel_of_conflation hE).1) (zeroComplex C)) := by
  refine ⟨fun s hs => loc_iso s hs, fun T F hF => ?_, fun i p hE hns => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨G, hG⟩ := loc_exists F hF
    exact ⟨G, hG, fun G' hG' => loc_uniq _ _ (Eq.trans hG' hG.symm)⟩
  · obtain ⟨g, h1, h2⟩ := loc_iso _ (zmap_qis E _
      (three_acyclic (C := C) i p E hE (E.isKernel_of_conflation hE).1))
    exact ⟨g, _, h2, h1⟩
  · obtain ⟨r, hr⟩ := three_split (C := C) i p _ (contr_of_iso_zero h)
    exact hns ⟨E.isKernel_of_conflation hE, E.isCokernel_of_conflation hE, r, hr⟩

/-! ### Contractible complexes under weak idempotent completeness -/

/-- A splitting of the canonical idempotent in degree `n`. -/
def Spl (X : BoundedChainComplex C) (h : ∀ n : ℤ, ob X (n + 1) ⟶ ob X n) (n : ℤ) : Prop :=
  ∃ (Z : AC C) (m : Z ⟶ ob X n) (r : ob X n ⟶ Z), m ≫ r = 𝟙 Z ∧ r ≫ m = 𝟙 _ - dd X n ≫ h n

section WIC
variable {X : BoundedChainComplex C} {h : ∀ n : ℤ, ob X (n + 1) ⟶ ob X n}
  (hh : ∀ n, 𝟙 (ob X (n + 1)) = h n ≫ dd X n + dd X (n + 1) ≫ h (n + 1))

include hh in
lemma dhd (n : ℤ) : dd X n ≫ h n ≫ dd X n = dd X n := by
  have := congrArg (fun t => dd X n ≫ t) (hh n)
  simp only [Category.comp_id, Preadditive.comp_add, dd_dd', add_zero] at this
  exact this.symm

include hh in
lemma spl_succ (hw : IsWeaklyIdempotentComplete C) (n : ℤ) (hs : Spl X h n) :
    Spl X h (n + 1) := by
  obtain ⟨Z, m, r, h1, h2⟩ := hs
  obtain ⟨K, k, hk⟩ := hw.2 m r h1
  change AC C at K
  change K ⟶ ob X n at k
  obtain ⟨e, he⟩ := ker_lift hk (𝟙 _ - r ≫ m) (by
    rw [Preadditive.sub_comp, Category.assoc, h1]; simp)
  have he' : e ≫ k = dd X n ≫ h n := by rw [he, h2]; abel
  have hke : k ≫ e = 𝟙 K := by
    apply ker_mono hk
    rw [Category.assoc, he, Preadditive.comp_sub, ← Category.assoc k r m, ker_w hk]; simp
  refine ⟨K, k ≫ dd X n, h n ≫ e, ?_, ?_⟩
  · calc (k ≫ dd X n) ≫ h n ≫ e = k ≫ (dd X n ≫ h n) ≫ e := by simp only [Category.assoc]
      _ = (k ≫ e) ≫ (k ≫ e) := by rw [← he']; simp only [Category.assoc]
      _ = 𝟙 K := by rw [hke, Category.id_comp]
  · calc (h n ≫ e) ≫ k ≫ dd X n = h n ≫ (e ≫ k) ≫ dd X n := by simp only [Category.assoc]
      _ = h n ≫ dd X n := by rw [he', Category.assoc, dhd hh]
      _ = _ := by rw [hh n]; abel

include hh in
lemma spl_all (hw : IsWeaklyIdempotentComplete C) (n : ℤ) : Spl X h n := by
  have hlow : ∀ n, n < X.lo → Spl X h n := by
    intro n hn
    have hz : 𝟙 (ob X n) = 0 := X.bounded n (Or.inl hn)
    refine ⟨zo C, 0, 0, zo_ext _ _, ?_⟩
    rw [← Category.comp_id (𝟙 (ob X n) - dd X n ≫ h n), hz, Limits.comp_zero, Limits.comp_zero]
  by_cases hn : n < X.lo
  · exact hlow n hn
  · have hle : X.lo - 1 ≤ n := by omega
    induction n, hle using Int.leInduction with
    | base => exact hlow _ (by omega)
    | succ n _ ih =>
      apply spl_succ hh hw
      by_cases hn' : n < X.lo
      · exact hlow n hn'
      · exact ih hn'

end WIC

lemma split_of_contr {X : BoundedChainComplex C} (E : ExactStructure C)
    (hE : ∀ {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z),
        E.conflation i p ↔ IsSplitConflation C i p)
    (hw : IsWeaklyIdempotentComplete C) (hc : IsContractible C X) : IsAcyclic E X := by
  obtain ⟨h, hh⟩ := (contr_iff X).1 hc
  replace hh : ∀ n, 𝟙 (ob X (n + 1)) = h n ≫ dd X n + dd X (n + 1) ≫ h (n + 1) := hh
  choose Z m r h1 h2 using spl_all hh hw
  have h2' : ∀ n, r (n + 1) ≫ m (n + 1) = h n ≫ dd X n := fun n => by
    rw [h2, hh n]; abel
  have hmd : ∀ n, m n ≫ dd X n = 0 := fun n => by
    calc m n ≫ dd X n = m n ≫ (r n ≫ m n) ≫ dd X n := by
          rw [Category.assoc, reassoc_of% (h1 n)]
      _ = m n ≫ (dd X n - dd X n ≫ h n ≫ dd X n) := by
          rw [h2, Preadditive.sub_comp, Category.id_comp, Category.assoc]
      _ = 0 := by rw [dhd hh, sub_self, Limits.comp_zero]
  have hdm : ∀ n, (dd X n ≫ r (n + 1)) ≫ m (n + 1) = dd X n := fun n => by
    rw [Category.assoc, h2', dhd hh]
  have hmh : ∀ n, m (n + 1) ≫ h n ≫ dd X n = m (n + 1) := fun n => by
    rw [← h2', reassoc_of% (h1 (n + 1))]
  refine (acyc_iff E X).2 ⟨Z, m, fun n => dd X n ≫ r (n + 1), hdm, fun n => (hE _ _).2 ?_⟩
  apply SplitD.split
  refine ⟨r n, m (n + 1) ≫ h n, h1 n, ?_, ?_, ?_, ?_⟩
  · calc (m (n + 1) ≫ h n) ≫ dd X n ≫ r (n + 1) = (m (n + 1) ≫ h n ≫ dd X n) ≫ r (n + 1) := by
          simp only [Category.assoc]
      _ = 𝟙 _ := by rw [hmh, h1]
  · rw [← Category.assoc, hmd, Limits.zero_comp]
  · calc (m (n + 1) ≫ h n) ≫ r n = ((m (n + 1) ≫ h n) ≫ r n) ≫ (m n ≫ r n) := by
          rw [h1, Category.comp_id]
      _ = m (n + 1) ≫ h n ≫ (r n ≫ m n) ≫ r n := by simp only [Category.assoc]
      _ = (m (n + 1) ≫ h n - (m (n + 1) ≫ h n ≫ dd X n) ≫ h n) ≫ r n := by
          rw [h2]
          simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
            Category.id_comp]
      _ = 0 := by rw [hmh, sub_self, Limits.zero_comp]
  · calc r n ≫ m n + (dd X n ≫ r (n + 1)) ≫ m (n + 1) ≫ h n
        = r n ≫ m n + ((dd X n ≫ r (n + 1)) ≫ m (n + 1)) ≫ h n := by simp only [Category.assoc]
      _ = 𝟙 _ := by rw [hdm, h2]; abel

lemma part5 (C : AdditiveCategory.{u}) (E : ExactStructure C)
      (hE : ∀ {X Y Z : C.Obj} (i : C.Hom X Y) (p : C.Hom Y Z),
        E.conflation i p ↔ IsSplitConflation C i p) :
      (∀ X : BoundedChainComplex C, IsAcyclic E X → IsContractible C X) ∧
      (∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
        IsQuasiIso E s → (HomotopyCat C).IsIso s) ∧
      (∃ R : CatFunctor (DerivedCat C E) (HomotopyCat C),
        CatFunctor.compCat R (locFunctor C E) = CatFunctor.idCat (HomotopyCat C) ∧
        CatFunctor.compCat (locFunctor C E) R = CatFunctor.idCat (DerivedCat C E)) ∧
      (IsWeaklyIdempotentComplete C →
        ∀ X : BoundedChainComplex C, IsAcyclic E X ↔ IsContractible C X) := by
  have hq : ∀ {X Y : BoundedChainComplex C} (s : (HomotopyCat C).Hom X Y),
      IsQuasiIso E s → (HomotopyCat C).IsIso s := by
    rintro X Y s ⟨f, rfl, hf⟩
    exact iso_of_contr f (contr_of_split E hE hf)
  refine ⟨fun X hX => contr_of_split E hE hX, hq, ?_,
    fun hw X => ⟨fun hX => contr_of_split E hE hX, fun hX => split_of_contr E hE hw hX⟩⟩
  obtain ⟨R, hR⟩ := loc_exists (E := E) (CatFunctor.idCat (HomotopyCat C)) (fun s hs => hq s hs)
  refine ⟨R, hR, loc_uniq _ _ ?_⟩
  exact congrArg (fun F => CatFunctor.compCat (locFunctor C E) F) hR

/-! ### Banach modules -/

section Banach
variable (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The space of square summable sequences. -/
abbrev L2 : Type := lp (fun _ : ℕ => A) 2

variable {A}

lemma two_pos' : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num

lemma norm_diag_le (n : ℕ) (a : A) : ‖((n + 1 : ℝ)⁻¹) • a‖ ≤ ‖a‖ := by
  rw [norm_smul]
  have h1 : ‖((n + 1 : ℝ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact mul_le_of_le_one_left (norm_nonneg _) h1

lemma mem_diag (x : L2 A) : Memℓp (fun n : ℕ => ((n + 1 : ℝ)⁻¹) • x n) 2 :=
  memℓp_gen_iff two_pos' |>.2 <| Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => Real.rpow_le_rpow (norm_nonneg _) (norm_diag_le n (x n)) two_pos'.le)
    ((memℓp_gen_iff two_pos').1 (lp.memℓp x))

/-- The diagonal operator with entries `1 / (n + 1)`. -/
noncomputable def diagLin : L2 A →ₗ[A] L2 A where
  toFun x := ⟨fun n => ((n + 1 : ℝ)⁻¹) • x n, mem_diag x⟩
  map_add' x y := by
    ext n
    exact smul_add _ _ _
  map_smul' a x := by
    ext n
    show ((n + 1 : ℝ)⁻¹) • (a * x n) = a * (((n + 1 : ℝ)⁻¹) • x n)
    rw [mul_smul_comm]

lemma diagLin_norm (x : L2 A) : ‖diagLin x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) two_pos').1 ?_
  rw [lp.norm_rpow_eq_tsum two_pos', lp.norm_rpow_eq_tsum two_pos']
  exact Summable.tsum_le_tsum
    (fun n => Real.rpow_le_rpow (norm_nonneg _) (norm_diag_le n (x n)) two_pos'.le)
    ((memℓp_gen_iff two_pos').1 (lp.memℓp (diagLin x))) ((memℓp_gen_iff two_pos').1 (lp.memℓp x))

/-- The bounded diagonal operator. -/
noncomputable def diagOp : L2 A →L[A] L2 A :=
  ⟨diagLin, AddMonoidHomClass.continuous_of_bound diagLin 1 diagLin_norm⟩

lemma diagOp_apply (x : L2 A) (n : ℕ) : diagOp x n = ((n + 1 : ℝ)⁻¹) • x n := rfl

lemma diagOp_single (n : ℕ) (a : A) :
    diagOp (lp.single (E := fun _ : ℕ => A) 2 n ((n + 1 : ℝ) • a)) =
      lp.single (E := fun _ : ℕ => A) 2 n a := by
  ext m
  rw [diagOp_apply]
  by_cases h : m = n
  · subst h
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    simp only [lp.single_apply_self]
    rw [smul_smul, inv_mul_cancel₀ hm, one_smul]
  · simp [Pi.single_eq_of_ne h]

lemma diagOp_inj {x y : L2 A} (h : diagOp x = diagOp y) : x = y := by
  ext n
  have h1 := congrArg (fun z : L2 A => z n) h
  simp only [diagOp_apply] at h1
  exact smul_right_injective A (inv_ne_zero (by positivity : (n + 1 : ℝ) ≠ 0)) h1

lemma diagOp_epi {N : Type} [NormedAddCommGroup N] [Module A N] (f g : L2 A →L[A] N)
    (h : ∀ x, f (diagOp x) = g (diagOp x)) : f = g := by
  ext x
  have hs := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
  have hf := hs.map f f.continuous
  have hg := hs.map g g.continuous
  have heq : (⇑f ∘ fun i => lp.single (E := fun _ : ℕ => A) 2 i (x i)) =
      (⇑g ∘ fun i => lp.single (E := fun _ : ℕ => A) 2 i (x i)) := by
    funext n
    have h1 := h (lp.single (E := fun _ : ℕ => A) 2 n ((n + 1 : ℝ) • x n))
    rw [diagOp_single] at h1
    exact h1
  rw [heq] at hf
  exact hf.unique hg

lemma mem_inv : Memℓp (fun n : ℕ => ((n + 1 : ℝ)⁻¹) • (1 : A)) 2 := by
  rw [memℓp_gen_iff two_pos']
  have h : Summable (fun n : ℕ => (1 / (n + 1 : ℝ)) ^ (2 : ℕ)) := by
    have h0 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have h1 := (summable_nat_add_iff 1).mpr h0
    refine h1.congr (fun n => ?_)
    simp [one_div, inv_pow]
  refine (h.mul_right (‖(1 : A)‖ ^ 2)).congr (fun n => ?_)
  rw [norm_smul, ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, one_div, norm_inv,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]

lemma diagOp_not_surj [Nontrivial A] : ¬ ∀ y : L2 A, ∃ x, diagOp x = y := by
  intro h
  obtain ⟨x, hx⟩ := h ⟨_, mem_inv⟩
  have h1 : ∀ n, x n = 1 := by
    intro n
    have := congrArg (fun z : L2 A => z n) hx
    simp only [diagOp_apply] at this
    exact smul_right_injective A (inv_ne_zero (by positivity : (n + 1 : ℝ) ≠ 0)) this
  have hs := (memℓp_gen_iff two_pos').1 (lp.memℓp x)
  have ht := hs.tendsto_atTop_zero
  simp only [h1] at ht
  have h2 := tendsto_nhds_unique ht tendsto_const_nhds
  have h3 : 0 < ‖(1 : A)‖ := norm_pos_iff.2 one_ne_zero
  have h4 := Real.rpow_pos_of_pos h3 (2 : ENNReal).toReal
  linarith

variable (A)

/-- The Banach module of square summable sequences. -/
noncomputable def L2M : BanachModule A where
  carrier := L2 A

lemma not_abelian [Nontrivial A] : ¬ IsAbelianCategory (banachModCat A) := by
  rintro ⟨-, -, h, -⟩
  let T : (banachModCat A).Hom (L2M A) (L2M A) := ULift.up (diagOp (A := A))
  have hmono : IsMono (banachModCat A) T := by
    intro (W : BanachModule A) g₁ g₂ e
    apply ULift.down_injective
    refine ContinuousLinearMap.ext fun w => ?_
    have e1 := congrArg ULift.down e
    exact diagOp_inj (DFunLike.congr_fun e1 w)
  have hepi : ∀ {Z : BanachModule A} (g₁ g₂ : (banachModCat A).Hom (L2M A) Z),
      (banachModCat A).comp g₁ T = (banachModCat A).comp g₂ T → g₁ = g₂ := by
    intro Z g₁ g₂ e
    apply ULift.down_injective
    have e1 := congrArg ULift.down e
    exact diagOp_epi (N := Z.carrier) g₁.down g₂.down (fun x => DFunLike.congr_fun e1 x)
  obtain ⟨Z, g, hw, hg⟩ := h T hmono
  have hg0 : g = (banachModCat A).zero _ _ :=
    hepi g _ (hw.trans ((banachModCat A).zero_comp T).symm)
  obtain ⟨S, hS, -⟩ := hg ((banachModCat A).id (L2M A)) (by
    rw [hg0]; exact (banachModCat A).zero_comp _)
  have hS' := congrArg ULift.down hS
  exact diagOp_not_surj (A := A) fun y => ⟨S.down y, DFunLike.congr_fun hS' y⟩

lemma abelian_of_subsingleton [Subsingleton A] : IsAbelianCategory (banachModCat A) := by
  have hM : ∀ M : BanachModule A, Subsingleton M.carrier := fun M => by
    refine ⟨fun x y => ?_⟩
    rw [← one_smul A x, ← one_smul A y, Subsingleton.elim (1 : A) 0, zero_smul, zero_smul]
  have hH : ∀ (M N : BanachModule A) (f g : (banachModCat A).Hom M N), f = g := by
    intro M N f g
    apply ULift.down_injective
    refine ContinuousLinearMap.ext fun x => ?_
    exact (hM N).elim _ _
  have hker : ∀ {X Y Z : (banachModCat A).Obj} (k : (banachModCat A).Hom X Y)
      (f : (banachModCat A).Hom Y Z), IsKernel (banachModCat A) k f := fun k f =>
    ⟨hH _ _ _ _, fun _ _ => ⟨(banachModCat A).zero _ _, hH _ _ _ _, fun _ _ => hH _ _ _ _⟩⟩
  have hcok : ∀ {X Y Z : (banachModCat A).Obj} (k : (banachModCat A).Hom X Y)
      (f : (banachModCat A).Hom Y Z), IsCokernel (banachModCat A) f k := fun k f =>
    ⟨hH _ _ _ _, fun _ _ => ⟨(banachModCat A).zero _ _, hH _ _ _ _, fun _ _ => hH _ _ _ _⟩⟩
  exact ⟨fun {X Y} f => ⟨X, (banachModCat A).id X, hker _ _⟩,
    fun {X Y} f => ⟨Y, (banachModCat A).id Y, hcok _ _⟩,
    fun {X Y} f _ => ⟨Y, (banachModCat A).id Y, hker _ _⟩,
    fun {X Y} f _ => ⟨X, (banachModCat A).id X, hcok _ _⟩⟩

lemma part1 : IsAbelianCategory (banachModCat A) ↔ Subsingleton A := by
  constructor
  · intro h
    by_contra hn
    rw [not_subsingleton_iff_nontrivial] at hn
    exact not_abelian A h
  · intro h
    exact abelian_of_subsingleton A

end Banach

end X411W2

theorem OMA.solution : type_of% @OMA.S_mo_196215.main :=
  ⟨fun A _ _ _ => X411W2.part1 A, X411W2.part2, X411W2.part3, X411W2.part4, X411W2.part5⟩
