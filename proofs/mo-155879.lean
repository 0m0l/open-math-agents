import OMAStatements.S_mo_155879
import Mathlib

namespace OMA.W3001d

open CategoryTheory Simplicial Opposite SSet

noncomputable section

/-- Simplices of Delta 2 with its boundary collapsed to a point. -/
def Xobj (n : SimplexCategoryᵒᵖ) : Type :=
  Option {f : n.unop ⟶ ⦋2⦌ // Function.Surjective f.toOrderHom}

abbrev Xsub (n : SimplexCategoryᵒᵖ) := {f : n.unop ⟶ ⦋2⦌ // Function.Surjective f.toOrderHom}

open Classical in
def Xstep {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (f : Xsub n) : Xobj m :=
  if h : Function.Surjective (θ.unop ≫ f.1).toOrderHom then some ⟨θ.unop ≫ f.1, h⟩ else none

lemma Xstep_pos {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (f : Xsub n)
    (h : Function.Surjective (θ.unop ≫ f.1).toOrderHom) : Xstep θ f = some ⟨θ.unop ≫ f.1, h⟩ :=
  dif_pos h

lemma Xstep_neg {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (f : Xsub n)
    (h : ¬ Function.Surjective (θ.unop ≫ f.1).toOrderHom) : Xstep θ f = none :=
  dif_neg h

def Xmap {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : Xobj n) : Xobj m :=
  Option.bind x (Xstep θ)

lemma surj_of_comp {a b c : SimplexCategory} (g : a ⟶ b) (f : b ⟶ c)
    (h : Function.Surjective (g ≫ f).toOrderHom) : Function.Surjective f.toOrderHom := by
  intro y
  obtain ⟨x, hx⟩ := h y
  exact ⟨g.toOrderHom x, hx⟩

lemma Xmap_id (n : SimplexCategoryᵒᵖ) (x : Xobj n) : Xmap (𝟙 n) x = x := by
  rcases x with _ | f
  · rfl
  · have h1 : Function.Surjective ((𝟙 n).unop ≫ f.1).toOrderHom := by
      rw [unop_id, Category.id_comp]
      exact f.2
    show Xstep (𝟙 n) f = some f
    rw [Xstep_pos _ _ h1]
    congr 1
    apply Subtype.ext
    simp

lemma Xmap_comp {n m k : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (θ' : m ⟶ k) (x : Xobj n) :
    Xmap (θ ≫ θ') x = Xmap θ' (Xmap θ x) := by
  rcases x with _ | f
  · rfl
  · show Xstep (θ ≫ θ') f = Option.bind (Xstep θ f) (Xstep θ')
    by_cases h : Function.Surjective (θ.unop ≫ f.1).toOrderHom
    · rw [Xstep_pos _ _ h]
      show _ = Xstep θ' _
      by_cases h2 : Function.Surjective (θ'.unop ≫ θ.unop ≫ f.1).toOrderHom
      · have h3 : Function.Surjective ((θ ≫ θ').unop ≫ f.1).toOrderHom := by
          rw [unop_comp, Category.assoc]
          exact h2
        rw [Xstep_pos _ _ h3, Xstep_pos _ _ h2]
        congr 1
      · have h3 : ¬ Function.Surjective ((θ ≫ θ').unop ≫ f.1).toOrderHom := by
          rw [unop_comp, Category.assoc]
          exact h2
        rw [Xstep_neg _ _ h3, Xstep_neg _ _ h2]
    · have h' : ¬ Function.Surjective ((θ ≫ θ').unop ≫ f.1).toOrderHom := by
        intro h''
        apply h
        rw [unop_comp, Category.assoc] at h''
        exact surj_of_comp _ _ h''
      rw [Xstep_neg _ _ h', Xstep_neg _ _ h]
      rfl

def X : SSet.{0} where
  obj n := Xobj n
  map θ := ↾(Xmap θ)
  map_id n := by
    ext x
    exact Xmap_id n x
  map_comp θ θ' := by
    ext x
    exact Xmap_comp θ θ' x

abbrev Ch (n : SimplexCategory) := PartialOrder.NonemptyFiniteChains (ULift.{0} (Fin (n.len + 1)))

def lastv {n : SimplexCategory} (s : Ch n) : Fin (n.len + 1) :=
  (s.finset.image ULift.down).max' (s.nonempty.image _)

lemma lastv_mono {n : SimplexCategory} : Monotone (lastv (n := n)) := fun _ _ h =>
  Finset.max'_subset _ (Finset.image_subset_image h)

def βapp (n : SimplexCategory) : SimplexCategory.sd.{0}.obj n ⟶ stdSimplex.{0}.obj n where
  app k := ↾fun x => stdSimplex.objMk ⟨fun i => lastv (x.obj i),
    fun _ _ h => lastv_mono (x.map (homOfLE h)).le⟩
  naturality k k' θ := by
    ext x
    rfl

lemma lastv_image {n m : SimplexCategory} (g : n ⟶ m) (s : Ch n) (t : Ch m)
    (ht : ∀ y, y ∈ t.finset ↔ ∃ x, x ∈ s.finset ∧ ULift.up (g.toOrderHom x.down) = y) :
    lastv t = g.toOrderHom (lastv s) := by
  unfold lastv
  have e : t.finset.image ULift.down = (s.finset.image ULift.down).image g.toOrderHom := by
    ext z
    simp only [Finset.mem_image, ht]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.down, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  simp only [e]
  rw [Finset.max'_image g.toOrderHom.monotone]

def β : SimplexCategory.sd.{0} ⟶ stdSimplex.{0} ⋙ 𝟭 SSet.{0} where
  app n := βapp n
  naturality n m g := by
    ext k x
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact lastv_image g _ _ (fun y => PartialOrder.NonemptyFiniteChains.mem_map_iff _ _ y)

/-- The last vertex map. -/
def lv : SSet.sd.{0} ⟶ 𝟭 SSet.{0} :=
  SSet.sd.descOfIsLeftKanExtension SSet.stdSimplex.sdIso.inv (𝟭 SSet.{0}) β

lemma lv_fac (n : SimplexCategory) :
    SSet.stdSimplex.sdIso.inv.app n ≫ lv.app (stdSimplex.obj n) = βapp n :=
  SSet.sd.descOfIsLeftKanExtension_fac_app SSet.stdSimplex.sdIso.inv (𝟭 SSet.{0}) β n

lemma lv_nat {Y Z : SSet.{0}} (g : Y ⟶ Z) : SSet.sd.map g ≫ lv.app Z = lv.app Y ≫ g :=
  lv.naturality g

abbrev E (n : ℕ) : Type := ↑(SimplexCategory.toPartOrd.{0}.obj ⦋n⦌)
abbrev C (n : ℕ) : Type := PartialOrder.NonemptyFiniteChains (E n)
def up' {n : ℕ} (a : Fin (n + 1)) : E n := ULift.up a

instance (n : ℕ) : DecidableEq (E n) := inferInstanceAs (DecidableEq (ULift.{0} (Fin (n + 1))))

/-- The chain given by a nonempty finite set of vertices. -/
def mkCh {n : ℕ} (S : Finset (Fin (n + 1))) (hS : S.Nonempty) : C n where
  finset := S.image up'
  nonempty := hS.image _
  comparable a b := le_total (α := Fin (n + 1)) a.1.down b.1.down

lemma mem_mkCh {n : ℕ} (S : Finset (Fin (n + 1))) (hS : S.Nonempty) (a : Fin (n + 1)) :
    up' a ∈ (mkCh S hS).finset ↔ a ∈ S := by
  simp only [mkCh, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, h⟩
    have : b = a := congrArg ULift.down h
    exact this ▸ hb
  · intro h
    exact ⟨a, h, rfl⟩

lemma ch_ext {n : ℕ} (s t : C n) (h : ∀ a : Fin (n + 1), up' a ∈ s.finset ↔ up' a ∈ t.finset) :
    s = t := by
  apply PartialOrder.NonemptyFiniteChains.ext
  ext a
  exact h a.down

lemma mem_map_mkCh {n m : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) (S : Finset (Fin (n + 1))) (hS : S.Nonempty)
    (a : Fin (m + 1)) :
    up' a ∈ ((mkCh S hS).map (SimplexCategory.toPartOrd.{0}.map g).hom).finset ↔
      ∃ x ∈ S, g.toOrderHom x = a := by
  rw [PartialOrder.NonemptyFiniteChains.mem_map_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x.down, (mem_mkCh S hS x.down).mp hx, congrArg ULift.down h⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨up' y, (mem_mkCh S hS y).mpr hy, rfl⟩

lemma mkCh_mono {n : ℕ} {S T : Finset (Fin (n + 1))} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : S ⊆ T) : mkCh S hS ≤ mkCh T hT := by
  show (mkCh S hS).finset ⊆ (mkCh T hT).finset
  exact Finset.image_subset_image h

lemma lastv_spec {n : SimplexCategory} (s : Ch n) (i : Fin (n.len + 1)) (h1 : ULift.up i ∈ s.finset)
    (h2 : ∀ y ∈ s.finset, y.down ≤ i) : lastv s = i := by
  unfold lastv
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact h2 z hz
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem ULift.down h1)

lemma lastv_Iic {n : ℕ} (i : Fin (n + 1)) : lastv (n := ⦋n⦌) (mkCh (Finset.Iic i) Finset.nonempty_Iic) = i := by
  apply lastv_spec
  · exact (mem_mkCh _ _ i).mpr (Finset.mem_Iic.mpr le_rfl)
  · intro y hy
    exact Finset.mem_Iic.mp ((mem_mkCh _ _ y.down).mp hy)

lemma arrows_ext {P : Type} [PartialOrder P] {k : ℕ} (F G : Fin (k + 1) ⥤ P)
    (h : ∀ i, F.obj i = G.obj i) : F = G :=
  CategoryTheory.Functor.ext h (fun _ _ _ => Subsingleton.elim _ _)

def σ2 : (SimplexCategory.sd.{0}.obj ⦋2⦌).obj (op ⦋2⦌) :=
  (show Monotone (fun i : Fin 3 => mkCh (Finset.Iic i) Finset.nonempty_Iic) from
    fun _ _ h => mkCh_mono _ _ (Finset.Iic_subset_Iic.mpr h)).functor

def ρ1 : (SimplexCategory.sd.{0}.obj ⦋1⦌).obj (op ⦋1⦌) :=
  (show Monotone (fun i : Fin 2 => mkCh (Finset.Iic i) Finset.nonempty_Iic) from
    fun _ _ h => mkCh_mono _ _ (Finset.Iic_subset_Iic.mpr h)).functor

def pt0 : (SimplexCategory.sd.{0}.obj ⦋0⦌).obj (op ⦋0⦌) :=
  (show Monotone (fun _ : Fin 1 => mkCh (Finset.univ : Finset (Fin 1)) Finset.univ_nonempty) from
    fun _ _ _ => le_rfl).functor

def top1 : (SimplexCategory.sd.{0}.obj ⦋1⦌).obj (op ⦋0⦌) :=
  (show Monotone (fun _ : Fin 1 => mkCh (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty) from
    fun _ _ _ => le_rfl).functor

abbrev I (n : SimplexCategory) : SimplexCategory.sd.{0}.obj n ⟶ SSet.sd.obj (SSet.stdSimplex.obj n) :=
  SSet.stdSimplex.sdIso.inv.app n

lemma Inat {n m : SimplexCategory} (g : n ⟶ m) :
    SimplexCategory.sd.map g ≫ I m = I n ≫ SSet.sd.map (SSet.stdSimplex.map g) :=
  SSet.stdSimplex.sdIso.inv.naturality g

abbrev c0 : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0
abbrev c1 : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const ⦋0⦌ ⦋2⦌ 1
abbrev c1' : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
abbrev d2 : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 2
abbrev s0 : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.σ 0
abbrev φ : ⦋2⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.δ 0


lemma sdobj_map_obj {n : SimplexCategory} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : (SimplexCategory.sd.{0}.obj n).obj k) (i : Fin (k'.unop.len + 1)) :
    (((SimplexCategory.sd.{0}.obj n).map θ) x).obj i = x.obj (θ.unop.toOrderHom i) := rfl

lemma sdmap_app_obj {n m : SimplexCategory} (g : n ⟶ m) (k : SimplexCategoryᵒᵖ)
    (x : (SimplexCategory.sd.{0}.obj n).obj k) (i : Fin (k.unop.len + 1)) :
    (((SimplexCategory.sd.{0}.map g).app k) x).obj i = (x.obj i).map (SimplexCategory.toPartOrd.{0}.map g).hom := rfl

lemma σ2_obj (i : Fin 3) : σ2.obj i = mkCh (Finset.Iic i) Finset.nonempty_Iic := rfl
lemma ρ1_obj (i : Fin 2) : ρ1.obj i = mkCh (Finset.Iic i) Finset.nonempty_Iic := rfl
lemma pt0_obj (i : Fin 1) : pt0.obj i = mkCh (Finset.univ : Finset (Fin 1)) Finset.univ_nonempty := rfl
lemma top1_obj (i : Fin 1) : top1.obj i = mkCh (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty := rfl


lemma E4 : c1 = c1' ≫ d2 := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  fin_cases i
  rfl

lemma E1 : SSet.stdSimplex.map d2 ≫ SSet.yonedaEquiv.symm σ2 = SSet.yonedaEquiv.symm ρ1 ≫ SimplexCategory.sd.map d2 := by
  rw [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_comp]
  congr 1
  apply arrows_ext
  show ∀ i : Fin 2, _
  intro i
  apply ch_ext
  intro a
  simp only [sdobj_map_obj, sdmap_app_obj, σ2_obj, ρ1_obj, mem_map_mkCh, mem_mkCh]
  revert a i
  decide

lemma E2 : SSet.yonedaEquiv.symm ρ1 ≫ SimplexCategory.sd.map s0 =
    SSet.stdSimplex.map s0 ≫ SSet.yonedaEquiv.symm pt0 := by
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_naturality_left]
  congr 1
  apply arrows_ext
  show ∀ i : Fin 2, _
  intro i
  apply ch_ext
  intro a
  simp only [sdobj_map_obj, sdmap_app_obj, ρ1_obj, pt0_obj, mem_map_mkCh, mem_mkCh]
  all_goals (revert a i; decide)

lemma E3 : SSet.stdSimplex.map c0 ≫ SSet.yonedaEquiv.symm σ2 =
    SSet.yonedaEquiv.symm pt0 ≫ SimplexCategory.sd.map c0 := by
  rw [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_comp]
  congr 1

lemma E5 : SSet.yonedaEquiv.symm top1 ≫ SimplexCategory.sd.map s0 = SSet.yonedaEquiv.symm pt0 := by
  rw [SSet.yonedaEquiv_symm_comp]
  congr 1
  apply arrows_ext
  show ∀ i : Fin 1, _
  intro i
  apply ch_ext
  intro a
  simp only [sdmap_app_obj, top1_obj, pt0_obj, mem_map_mkCh, mem_mkCh]
  all_goals (revert a i; decide)

lemma E7 : SSet.stdSimplex.map c1' ≫ SSet.yonedaEquiv.symm ρ1 = SSet.yonedaEquiv.symm top1 := by
  rw [SSet.yonedaEquiv_symm_naturality_left]
  congr 1

lemma E6 : SSet.yonedaEquiv.symm σ2 ≫ βapp ⦋2⦌ = 𝟙 _ := by
  rw [SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_stdSimplex_id]
  congr 1
  apply SSet.stdSimplex.ext
  intro i
  exact lastv_Iic i

lemma id2_surj : Function.Surjective (𝟙 ⦋2⦌ : ⦋2⦌ ⟶ ⦋2⦌).toOrderHom := fun y => ⟨y, rfl⟩

def ι0 : X.obj (op ⦋2⦌) := some ⟨𝟙 ⦋2⦌, id2_surj⟩

def ι : SSet.stdSimplex.obj ⦋2⦌ ⟶ X := SSet.yonedaEquiv.symm ι0

lemma X_map (θ : (op ⦋2⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋2⦌) (x : X.obj (op ⦋2⦌)) : X.map θ x = Xmap θ x := rfl

lemma hι : SSet.stdSimplex.map d2 ≫ ι = SSet.stdSimplex.map s0 ≫ SSet.stdSimplex.map c0 ≫ ι := by
  unfold ι
  rw [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_naturality_left,
    SSet.yonedaEquiv_symm_naturality_left]
  congr 1

lemma hφ : SSet.stdSimplex.map φ ≫ ι ≠ ι := by
  unfold ι
  rw [SSet.yonedaEquiv_symm_naturality_left]
  intro h
  have h' := SSet.yonedaEquiv.symm.injective h
  have h1 : X.map φ.op ι0 = none := by
    show Xstep φ.op ⟨𝟙 ⦋2⦌, id2_surj⟩ = none
    apply Xstep_neg
    intro h
    obtain ⟨x, hx⟩ := h 0
    have : ∀ x : Fin 3, (φ ≫ 𝟙 ⦋2⦌ : ⦋2⦌ ⟶ ⦋2⦌).toOrderHom x ≠ 0 := by decide
    exact this x hx
  rw [h1] at h'
  exact Option.some_ne_none _ h'.symm

lemma Lnerve {V : Type} [PartialOrder V] (g : SSet.stdSimplex.obj ⦋2⦌ ⟶ nerve V)
    (h : SSet.stdSimplex.map c0 ≫ g = SSet.stdSimplex.map c1 ≫ g) :
    SSet.stdSimplex.map φ ≫ g = g := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  rw [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_naturality_left] at h
  rw [SSet.yonedaEquiv_symm_naturality_left]
  have h' := SSet.yonedaEquiv.symm.injective h
  have h0 : x.obj 0 = x.obj 1 := congrArg (fun y : ComposableArrows V 0 => y.obj 0) h'
  congr 1
  apply arrows_ext
  show ∀ i : Fin 3, _
  intro i
  fin_cases i
  · exact h0.symm
  · rfl
  · rfl

abbrev σm : SSet.stdSimplex.obj ⦋2⦌ ⟶ SimplexCategory.sd.{0}.obj ⦋2⦌ := SSet.yonedaEquiv.symm σ2
abbrev ρm : SSet.stdSimplex.obj ⦋1⦌ ⟶ SimplexCategory.sd.{0}.obj ⦋1⦌ := SSet.yonedaEquiv.symm ρ1
abbrev ptm : SSet.stdSimplex.obj ⦋0⦌ ⟶ SimplexCategory.sd.{0}.obj ⦋0⦌ := SSet.yonedaEquiv.symm pt0
abbrev topm : SSet.stdSimplex.obj ⦋0⦌ ⟶ SimplexCategory.sd.{0}.obj ⦋1⦌ :=
  SSet.yonedaEquiv.symm top1

def T : SSet.stdSimplex.obj ⦋2⦌ ⟶ SSet.sd.obj X := σm ≫ I ⦋2⦌ ≫ SSet.sd.map ι
def A : SSet.stdSimplex.obj ⦋2⦌ ⟶ SSet.sd.obj (SSet.sd.obj X) := σm ≫ I ⦋2⦌ ≫ SSet.sd.map T
def w : SSet.stdSimplex.obj ⦋0⦌ ⟶ X := SSet.stdSimplex.map c0 ≫ ι
def W : SSet.stdSimplex.obj ⦋0⦌ ⟶ SSet.sd.obj X := ptm ≫ I ⦋0⦌ ≫ SSet.sd.map w

lemma Inat' {n m : SimplexCategory} (g : n ⟶ m) {Z : SSet.{0}} (h : SSet.sd.obj (SSet.stdSimplex.obj m) ⟶ Z) :
    SimplexCategory.sd.map g ≫ I m ≫ h = I n ≫ SSet.sd.map (SSet.stdSimplex.map g) ≫ h := by
  rw [← Category.assoc, Inat, Category.assoc]

lemma C1 : SSet.stdSimplex.map c0 ≫ T = W := by
  simp only [T, W, w]
  rw [← Category.assoc, E3, Category.assoc, Inat', ← Functor.map_comp]

lemma C0 : SSet.stdSimplex.map c0 ≫ A = ptm ≫ I ⦋0⦌ ≫ SSet.sd.map W := by
  simp only [A]
  rw [← Category.assoc, E3, Category.assoc, Inat', ← Functor.map_comp, C1]

lemma C2 : SSet.stdSimplex.map d2 ≫ T = SSet.stdSimplex.map s0 ≫ W := by
  simp only [T, W]
  rw [← Category.assoc, E1, Category.assoc, Inat', ← Functor.map_comp, hι, Functor.map_comp,
    ← Inat', ← Category.assoc, E2, Category.assoc]
  rfl

lemma C3 : SSet.stdSimplex.map c1 ≫ A = ptm ≫ I ⦋0⦌ ≫ SSet.sd.map W := by
  have e : SSet.stdSimplex.map c1 = SSet.stdSimplex.map c1' ≫ SSet.stdSimplex.map d2 := by
    rw [E4]
    exact SSet.stdSimplex.map_comp c1' d2
  simp only [A]
  rw [e, Category.assoc, ← Category.assoc (SSet.stdSimplex.map d2), E1,
    Category.assoc, Inat', ← Category.assoc, E7, ← Functor.map_comp, C2, Functor.map_comp,
    ← Inat', ← Category.assoc, E5]

lemma lv_fac' {Z : SSet.{0}} (h : SSet.stdSimplex.obj ⦋2⦌ ⟶ Z) :
    σm ≫ I ⦋2⦌ ≫ lv.app (SSet.stdSimplex.obj ⦋2⦌) ≫ h = h := by
  rw [← Category.assoc (I ⦋2⦌), lv_fac, ← Category.assoc, E6, Category.id_comp]

lemma claimA : A ≫ lv.app (SSet.sd.obj X) ≫ lv.app X = ι := by
  simp only [A]
  rw [Category.assoc, Category.assoc, ← Category.assoc (SSet.sd.map T), lv_nat, Category.assoc,
    lv_fac']
  simp only [T]
  rw [Category.assoc, Category.assoc, lv_nat, lv_fac']

theorem aux : ¬ (∀ X : SSet.{0}, ∃ (V : Type) (_ : PartialOrder V),
    ∃ f : SSet.sd.obj (SSet.sd.obj X) ⟶ nerve V, Mono f) := by
  intro hmain
  obtain ⟨V, inst, f, hf⟩ := hmain X
  have hc : SSet.stdSimplex.map c0 ≫ A = SSet.stdSimplex.map c1 ≫ A := C0.trans C3.symm
  have key := Lnerve (A ≫ f) (by simpa only [Category.assoc] using congrArg (· ≫ f) hc)
  have hab : SSet.stdSimplex.map φ ≫ A = A := by
    rw [← cancel_mono f, Category.assoc]
    exact key
  apply hφ
  rw [← claimA, ← Category.assoc, hab]

end

end OMA.W3001d

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155879.main) := OMA.W3001d.aux

