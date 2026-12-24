import OMAStatements.S_arxiv_2304_12167
import Mathlib

open CategoryTheory Bicategory

namespace OMA_Helpers
open OMA.S_arxiv_2304_12167

universe t w v u

instance homCat {C : Type u} [CatBicategory.{t, w, v, u} C] {a b : C} (f g : a ⟶ b) :
    Category.{t} (f ⟶ g) := CatBicategory.hom2Cat f g

/-- 3-morphisms with their boundary. -/
structure Cell {C : Type u} [CatBicategory.{t, w, v, u} C] {a b : C} (f g : a ⟶ b) where
  s : f ⟶ g
  t : f ⟶ g
  m : s ⟶ t

section
variable {C : Type u} [CatBicategory.{t, w, v, u} C]

theorem Cell.ofEq {a b : C} {f g : a ⟶ b} {A B A' B' : f ⟶ g} (x : A ⟶ B) (y : A' ⟶ B')
    (q : A = A') (p : B = B') (h : x ≫ eqToHom p = eqToHom q ≫ y) :
    Cell.mk A B x = Cell.mk A' B' y := by
  subst q p
  simp at h
  rw [h]

def ci {a b : C} {f g : a ⟶ b} (η : f ⟶ g) : Cell f g := ⟨η, η, 𝟙 η⟩
def vc {a b : C} {f g h : a ⟶ b} (x : Cell f g) (y : Cell g h) : Cell f h :=
  ⟨x.s ≫ y.s, x.t ≫ y.t, CatBicategory.hcomp x.m y.m⟩
def wL {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (x : Cell g h) : Cell (f ≫ g) (f ≫ h) :=
  ⟨f ◁ x.s, f ◁ x.t, CatBicategory.whiskerL3 f x.m⟩
def wR {a b c : C} {f g : a ⟶ b} (x : Cell f g) (h : b ⟶ c) : Cell (f ≫ h) (g ≫ h) :=
  ⟨x.s ▷ h, x.t ▷ h, CatBicategory.whiskerR3 h x.m⟩

theorem ci_vc {a b : C} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    vc (ci η) (ci θ) = ci (η ≫ θ) := by
  simp only [vc, ci]; congr 1; exact CatBicategory.hcomp_id η θ
theorem wL_ci {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    wL f (ci η) = ci (f ◁ η) := by
  simp only [wL, ci]; congr 1; exact CatBicategory.whiskerL3_id f η
theorem wR_ci {a b c : C} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    wR (ci η) h = ci (η ▷ h) := by
  simp only [wR, ci]; congr 1; exact CatBicategory.whiskerR3_id h η
theorem vc_assoc {a b : C} {f g h k : a ⟶ b} (x : Cell f g) (y : Cell g h) (z : Cell h k) :
    vc (vc x y) z = vc x (vc y z) :=
  Cell.ofEq _ _ _ _ (CatBicategory.hcomp_assoc_nat x.m y.m z.m)
theorem id_vc {a b : C} {f g : a ⟶ b} (x : Cell f g) : vc (ci (𝟙 f)) x = x :=
  Cell.ofEq _ _ _ _ (CatBicategory.hcomp_id_comp_nat x.m)
theorem vc_id {a b : C} {f g : a ⟶ b} (x : Cell f g) : vc x (ci (𝟙 g)) = x :=
  Cell.ofEq _ _ _ _ (CatBicategory.hcomp_comp_id_nat x.m)

theorem conjR {a b : C} {f g f' g' : a ⟶ b} (x : Cell f g) (y : Cell f' g') (p : g ≅ g')
    (q : f ≅ f') (h : vc x (ci p.hom) = vc (ci q.hom) y) :
    x = vc (ci q.hom) (vc y (ci p.inv)) := by
  rw [← vc_assoc, ← h, vc_assoc, ci_vc, p.hom_inv_id, vc_id]
theorem conjL {a b : C} {f g f' g' : a ⟶ b} (x : Cell f g) (y : Cell f' g') (p : g ≅ g')
    (q : f ≅ f') (h : vc x (ci p.hom) = vc (ci q.hom) y) :
    y = vc (ci q.inv) (vc x (ci p.hom)) := by
  rw [h, ← vc_assoc, ci_vc, q.inv_hom_id, id_vc]

abbrev cellCat (a b : C) : Category (a ⟶ b) where
  Hom f g := Cell f g
  id f := ci (𝟙 f)
  comp x y := vc x y
  id_comp x := id_vc x
  comp_id x := vc_id x
  assoc x y z := vc_assoc x y z

def ciIso {a b : C} {f g : a ⟶ b} (p : f ≅ g) : @Iso _ (cellCat a b) f g :=
  @Iso.mk _ (cellCat a b) f g (ci p.hom) (ci p.inv)
    ((ci_vc _ _).trans (congrArg ci p.hom_inv_id)) ((ci_vc _ _).trans (congrArg ci p.inv_hom_id))

theorem wL_vc {a b c : C} (f : a ⟶ b) {g h k : b ⟶ c} (x : Cell g h) (y : Cell h k) :
    wL f (vc x y) = vc (wL f x) (wL f y) :=
  Cell.ofEq _ _ _ _ (CatBicategory.whiskerL3_hcomp_nat f x.m y.m)
theorem wR_vc {a b c : C} {f g h : a ⟶ b} (x : Cell f g) (y : Cell g h) (k : b ⟶ c) :
    wR (vc x y) k = vc (wR x k) (wR y k) :=
  Cell.ofEq _ _ _ _ (CatBicategory.whiskerR3_hcomp_nat k x.m y.m)
theorem id_wL {a b : C} {f g : a ⟶ b} (x : Cell f g) :
    wL (𝟙 a) x = vc (ci (λ_ f).hom) (vc x (ci (λ_ g).inv)) :=
  conjR _ _ _ _ (Cell.ofEq _ _ _ _ (CatBicategory.lunit_nat x.m))
theorem wR_id {a b : C} {f g : a ⟶ b} (x : Cell f g) :
    wR x (𝟙 b) = vc (ci (ρ_ f).hom) (vc x (ci (ρ_ g).inv)) :=
  conjR _ _ _ _ (Cell.ofEq _ _ _ _ (CatBicategory.runit_nat x.m))
theorem comp_wL {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) {h k : c ⟶ d} (x : Cell h k) :
    wL (f ≫ g) x = vc (ci (α_ f g h).hom) (vc (wL f (wL g x)) (ci (α_ f g k).inv)) :=
  conjR _ _ _ _ (Cell.ofEq _ _ _ _ (CatBicategory.α_nat_right f g x.m))
theorem wR_comp {a b c d : C} {f k : a ⟶ b} (x : Cell f k) (g : b ⟶ c) (h : c ⟶ d) :
    wR x (g ≫ h) = vc (ci (α_ f g h).inv) (vc (wR (wR x g) h) (ci (α_ k g h).hom)) :=
  conjL _ _ _ _ (Cell.ofEq _ _ _ _ (CatBicategory.α_nat_left g h x.m))
theorem w_assoc {a b c d : C} (f : a ⟶ b) {g k : b ⟶ c} (x : Cell g k) (h : c ⟶ d) :
    wR (wL f x) h = vc (ci (α_ f g h).hom) (vc (wL f (wR x h)) (ci (α_ f k h).inv)) :=
  conjR _ _ _ _ (Cell.ofEq _ _ _ _ (CatBicategory.α_nat_mid f h x.m))
theorem w_exch {a b c : C} {f g : a ⟶ b} {h k : b ⟶ c} (x : Cell f g) (y : Cell h k) :
    vc (wL f y) (wR x k) = vc (wR x h) (wL g y) :=
  Cell.ofEq _ _ _ _ (CatBicategory.whisker_exchange_nat x.m y.m)
theorem pent {a b c d e : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    vc (wR (ci (α_ f g h).hom) i) (vc (ci (α_ f (g ≫ h) i).hom) (wL f (ci (α_ g h i).hom))) =
      vc (ci (α_ (f ≫ g) h i).hom) (ci (α_ f g (h ≫ i)).hom) := by
  simp only [ci_vc, wL_ci, wR_ci, Bicategory.pentagon]
theorem tri {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    vc (ci (α_ f (𝟙 b) g).hom) (wL f (ci (λ_ g).hom)) = wR (ci (ρ_ f).hom) g := by
  simp only [ci_vc, wL_ci, wR_ci, Bicategory.triangle]
end

/-- The bicategory whose 2-morphisms are 3-morphisms of `C` with their boundary. -/
def CB (C : Type u) := C

instance cbi (C : Type u) [CatBicategory.{t, w, v, u} C] : Bicategory (CB C) where
  Hom a b := @Quiver.Hom C _ a b
  id a := @CategoryStruct.id C _ a
  comp {a b c} f g := @CategoryStruct.comp C _ a b c f g
  homCategory a b := @cellCat C _ a b
  whiskerLeft {a b c} f _ _ x := @wL C _ a b c f _ _ x
  whiskerRight {a b c _ _} x h := @wR C _ a b c _ _ x h
  associator {a b c d} f g h := ciIso (@Bicategory.associator C _ a b c d f g h)
  leftUnitor {a b} f := ciIso (@Bicategory.leftUnitor C _ a b f)
  rightUnitor {a b} f := ciIso (@Bicategory.rightUnitor C _ a b f)
  whiskerLeft_id {a b c} f g := (@wL_ci C _ a b c f g g _).trans
    (congrArg ci (@Bicategory.whiskerLeft_id C _ a b c f g))
  whiskerLeft_comp {a b c} f _ _ _ x y := @wL_vc C _ a b c f _ _ _ x y
  id_whiskerLeft {a b _ _} x := @id_wL C _ a b _ _ x
  comp_whiskerLeft {a b c d} f g _ _ x := @comp_wL C _ a b c d f g _ _ x
  id_whiskerRight {a b c} f g := (@wR_ci C _ a b c f f _ g).trans
    (congrArg ci (@Bicategory.id_whiskerRight C _ a b c f g))
  comp_whiskerRight {a b c _ _ _} x y k := @wR_vc C _ a b c _ _ _ x y k
  whiskerRight_id {a b _ _} x := @wR_id C _ a b _ _ x
  whiskerRight_comp {a b c d _ _} x g h := @wR_comp C _ a b c d _ _ x g h
  whisker_assoc {a b c d} f _ _ x h := @w_assoc C _ a b c d f _ _ x h
  whisker_exchange {a b c _ _ _ _} x y := @w_exch C _ a b c _ _ _ _ x y
  pentagon {a b c d e} f g h i := @pent C _ a b c d e f g h i
  triangle {a b c} f g := @tri C _ a b c f g

section
variable {B : Type u} [Bicategory.{w, v} B] {x y z : B} (f : x ⟶ y) (r : y ⟶ x)
  (n : 𝟙 x ⟶ f ≫ r) (c : r ≫ f ⟶ 𝟙 y)

theorem key1 {g : z ⟶ x} {h : z ⟶ y} (N : g ≫ f ⟶ h) :
    ((ρ_ g).inv ≫ (g ◁ n) ≫ (α_ g f r).inv ≫ (N ▷ r)) ▷ f ≫
      (α_ h r f).hom ≫ (h ◁ c) ≫ (ρ_ h).hom =
    (g ◁ ((λ_ f).inv ≫ (n ▷ f) ≫ (α_ f r f).hom ≫ (f ◁ c) ≫ (ρ_ f).hom)) ≫ N := by
  calc _ = 𝟙 _ ⊗≫ g ◁ n ▷ f ⊗≫ (N ▷ (r ≫ f) ≫ h ◁ c) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ◁ n ▷ f ⊗≫ ((g ≫ f) ◁ c ≫ N ▷ 𝟙 y) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

theorem key2 {g : z ⟶ x} {h : z ⟶ y} (M : g ⟶ h ≫ r) :
    (ρ_ g).inv ≫ (g ◁ n) ≫ (α_ g f r).inv ≫
      (((M ▷ f) ≫ (α_ h r f).hom ≫ (h ◁ c) ≫ (ρ_ h).hom) ▷ r) =
    M ≫ (h ◁ ((ρ_ r).inv ≫ (r ◁ n) ≫ (α_ r f r).inv ≫ (c ▷ r) ≫ (λ_ r).hom)) := by
  calc _ = 𝟙 _ ⊗≫ (g ◁ n ≫ M ▷ (f ≫ r)) ⊗≫ h ◁ c ▷ r ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (M ▷ 𝟙 x ≫ (h ≫ r) ◁ n) ⊗≫ h ◁ c ▷ r ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

theorem key3 {g : x ⟶ z} {h : y ⟶ z} (N : r ≫ g ⟶ h) :
    (r ◁ ((λ_ g).inv ≫ (n ▷ g) ≫ (α_ f r g).hom ≫ (f ◁ N))) ≫
      (α_ r f h).inv ≫ (c ▷ h) ≫ (λ_ h).hom =
    (((ρ_ r).inv ≫ (r ◁ n) ≫ (α_ r f r).inv ≫ (c ▷ r) ≫ (λ_ r).hom) ▷ g) ≫ N := by
  calc _ = 𝟙 _ ⊗≫ r ◁ n ▷ g ⊗≫ ((r ≫ f) ◁ N ≫ c ▷ h) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r ◁ n ▷ g ⊗≫ (c ▷ (r ≫ g) ≫ 𝟙 y ◁ N) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

theorem key4 {g : x ⟶ z} {h : y ⟶ z} (M : g ⟶ f ≫ h) :
    (λ_ g).inv ≫ (n ▷ g) ≫ (α_ f r g).hom ≫
      (f ◁ ((r ◁ M) ≫ (α_ r f h).inv ≫ (c ▷ h) ≫ (λ_ h).hom)) =
    M ≫ (((λ_ f).inv ≫ (n ▷ f) ≫ (α_ f r f).hom ≫ (f ◁ c) ≫ (ρ_ f).hom) ▷ h) := by
  calc _ = 𝟙 _ ⊗≫ (n ▷ g ≫ (f ≫ r) ◁ M) ⊗≫ f ◁ c ▷ h ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 x ◁ M ≫ n ▷ (f ≫ h)) ⊗≫ f ◁ c ▷ h ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by bicategory
end

section
variable {C : Type u} [CatBicategory.{t, w, v, u} C]

theorem hc {a b : C} {f g h : a ⟶ b} {η₁ η₂ η₃ : f ⟶ g} {θ₁ θ₂ θ₃ : g ⟶ h}
    (σ₁ : η₁ ⟶ η₂) (σ₂ : η₂ ⟶ η₃) (τ₁ : θ₁ ⟶ θ₂) (τ₂ : θ₂ ⟶ θ₃) :
    (CatBicategory.hcomp σ₁ τ₁ ≫ CatBicategory.hcomp σ₂ τ₂ : (η₁ ≫ θ₁) ⟶ (η₃ ≫ θ₃)) =
      CatBicategory.hcomp (σ₁ ≫ σ₂) (τ₁ ≫ τ₂) :=
  (CatBicategory.hcomp_comp σ₁ σ₂ τ₁ τ₂).symm

theorem hi {a b : C} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (CatBicategory.hcomp (𝟙 η) (𝟙 θ) : (η ≫ θ) ⟶ (η ≫ θ)) = 𝟙 (η ≫ θ) :=
  CatBicategory.hcomp_id η θ

theorem hl {a b : C} {f g h : a ⟶ b} {η η' : f ⟶ g} (e : η ≅ η') (N : g ⟶ h) :
    (CatBicategory.hcomp e.hom (𝟙 N) ≫ CatBicategory.hcomp e.inv (𝟙 N) :
      (η ≫ N) ⟶ (η ≫ N)) = 𝟙 (η ≫ N) := by
  rw [hc, e.hom_inv_id, Category.id_comp, hi]

theorem hr {a b : C} {f g h : a ⟶ b} {η η' : g ⟶ h} (e : η ≅ η') (N : f ⟶ g) :
    (CatBicategory.hcomp (𝟙 N) e.hom ≫ CatBicategory.hcomp (𝟙 N) e.inv :
      (N ≫ η) ⟶ (N ≫ η)) = 𝟙 (N ≫ η) := by
  rw [hc, e.hom_inv_id, Category.id_comp, hi]

def pre {a b : C} {f g : a ⟶ b} (η : f ⟶ g) (h : a ⟶ b) : (g ⟶ h) ⥤ (f ⟶ h) where
  obj N := η ≫ N
  map σ := CatBicategory.hcomp (𝟙 η) σ
  map_id N := hi _ _
  map_comp σ τ := by rw [hc, Category.id_comp]

def post {a b : C} {g h : a ⟶ b} (f : a ⟶ b) (η : g ⟶ h) : (f ⟶ g) ⥤ (f ⟶ h) where
  obj N := N ≫ η
  map σ := CatBicategory.hcomp σ (𝟙 η)
  map_id N := hi _ _
  map_comp σ τ := by rw [hc, Category.id_comp]

def preIso {a b : C} {f g : a ⟶ b} {η η' : f ⟶ g} (e : η ≅ η') (h : a ⟶ b) :
    pre η h ≅ pre η' h :=
  NatIso.ofComponents
    (fun N => ⟨CatBicategory.hcomp e.hom (𝟙 N), CatBicategory.hcomp e.inv (𝟙 N),
      hl e N, hl e.symm N⟩)
    (fun σ => by simp only [pre]; rw [hc, hc]; simp)

def postIso {a b : C} {g h : a ⟶ b} {η η' : g ⟶ h} (e : η ≅ η') (f : a ⟶ b) :
    post f η ≅ post f η' :=
  NatIso.ofComponents
    (fun N => ⟨CatBicategory.hcomp (𝟙 N) e.hom, CatBicategory.hcomp (𝟙 N) e.inv,
      hr e N, hr e.symm N⟩)
    (fun σ => by simp only [post]; rw [hc, hc]; simp)

theorem fext {a b a' b' : C} {f g : a ⟶ b} {f' g' : a' ⟶ b'} (F G : (f ⟶ g) ⥤ (f' ⟶ g'))
    (h : ∀ (N N' : f ⟶ g) (σ : N ⟶ N'),
      Cell.mk _ _ (F.map σ) = Cell.mk _ _ (G.map σ)) : F = G := by
  refine CategoryTheory.Functor.hext (fun N => congrArg Cell.s (h N N (𝟙 N))) ?_
  intro N N' σ
  have := h N N' σ
  simp only [Cell.mk.injEq] at this
  exact this.2.2

theorem pre_id {a b : C} (f g : a ⟶ b) : pre (𝟙 f) g = 𝟭 _ :=
  fext _ _ fun _ _ σ => id_vc ⟨_, _, σ⟩
theorem post_id {a b : C} (f g : a ⟶ b) : post f (𝟙 g) = 𝟭 _ :=
  fext _ _ fun _ _ σ => vc_id ⟨_, _, σ⟩

def wLIso {a b c : C} (f : a ⟶ b) {g : b ⟶ c} {η : g ⟶ g} (e : η ≅ 𝟙 g) :
    f ◁ η ≅ 𝟙 (f ≫ g) :=
  (Iso.mk (CatBicategory.whiskerL3 f e.hom) (CatBicategory.whiskerL3 f e.inv)
    ((CatBicategory.whiskerL3_comp f e.hom e.inv).symm.trans
      ((congrArg _ e.hom_inv_id).trans (CatBicategory.whiskerL3_id f _)))
    ((CatBicategory.whiskerL3_comp f e.inv e.hom).symm.trans
      ((congrArg _ e.inv_hom_id).trans (CatBicategory.whiskerL3_id f _))) :
      f ◁ η ≅ f ◁ 𝟙 g) ≪≫ eqToIso (Bicategory.whiskerLeft_id f g)

def wRIso {a b c : C} {f : a ⟶ b} (g : b ⟶ c) {η : f ⟶ f} (e : η ≅ 𝟙 f) :
    η ▷ g ≅ 𝟙 (f ≫ g) :=
  (Iso.mk (CatBicategory.whiskerR3 g e.hom) (CatBicategory.whiskerR3 g e.inv)
    ((CatBicategory.whiskerR3_comp g e.hom e.inv).symm.trans
      ((congrArg _ e.hom_inv_id).trans (CatBicategory.whiskerR3_id g _)))
    ((CatBicategory.whiskerR3_comp g e.inv e.hom).symm.trans
      ((congrArg _ e.inv_hom_id).trans (CatBicategory.whiskerR3_id g _))) :
      η ▷ g ≅ 𝟙 f ▷ g) ≪≫ eqToIso (Bicategory.id_whiskerRight f g)

variable {x y z : C} (f : x ⟶ y) (adj : WeakRightAdj f)

theorem comp1 (g : z ⟶ x) (h : z ⟶ y) :
    phiFunctor f adj g h ⋙ phiInvFunctor f adj g h = pre (g ◁ ((λ_ f).inv ≫ (adj.unit ▷ f) ≫
      (α_ f adj.fR f).hom ≫ (f ◁ adj.counit) ≫ (ρ_ f).hom)) h := by
  refine fext _ _ fun N N' σ => ?_
  have k := @key1 (CB C) _ x y z f adj.fR (ci adj.unit) (ci adj.counit) g h ⟨N, N', σ⟩
  change vc (wR (vc (ci _) (vc (wL _ (ci _)) (vc (ci _) (wR _ _)))) _)
    (vc (ci _) (vc (wL _ (ci _)) (ci _))) = vc (wL _ (vc (ci _) (vc (wR (ci _) _)
      (vc (ci _) (vc (wL _ (ci _)) (ci _)))))) _ at k
  simp only [wL_ci, wR_ci, ci_vc] at k
  exact k

theorem comp2 (g : z ⟶ x) (h : z ⟶ y) :
    phiInvFunctor f adj g h ⋙ phiFunctor f adj g h = post g (h ◁ ((ρ_ adj.fR).inv ≫
      (adj.fR ◁ adj.unit) ≫ (α_ adj.fR f adj.fR).inv ≫ (adj.counit ▷ adj.fR) ≫
      (λ_ adj.fR).hom)) := by
  refine fext _ _ fun N N' σ => ?_
  have k := @key2 (CB C) _ x y z f adj.fR (ci adj.unit) (ci adj.counit) g h ⟨N, N', σ⟩
  change vc (ci _) (vc (wL _ (ci _)) (vc (ci _) (wR (vc (wR _ _) (vc (ci _)
    (vc (wL _ (ci _)) (ci _)))) _))) = vc _ (wL _ (vc (ci _) (vc (wL _ (ci _))
      (vc (ci _) (vc (wR (ci _) _) (ci _)))))) at k
  simp only [wL_ci, wR_ci, ci_vc] at k
  exact k

theorem comp3 (g : x ⟶ z) (h : y ⟶ z) :
    psiFunctor f adj g h ⋙ psiInvFunctor f adj g h = pre (((ρ_ adj.fR).inv ≫
      (adj.fR ◁ adj.unit) ≫ (α_ adj.fR f adj.fR).inv ≫ (adj.counit ▷ adj.fR) ≫
      (λ_ adj.fR).hom) ▷ g) h := by
  refine fext _ _ fun N N' σ => ?_
  have k := @key3 (CB C) _ x y z f adj.fR (ci adj.unit) (ci adj.counit) g h ⟨N, N', σ⟩
  change vc (wL _ (vc (ci _) (vc (wR (ci _) _) (vc (ci _) (wL _ _)))))
    (vc (ci _) (vc (wR (ci _) _) (ci _))) = vc (wR (vc (ci _) (vc (wL _ (ci _))
      (vc (ci _) (vc (wR (ci _) _) (ci _))))) _) _ at k
  simp only [wL_ci, wR_ci, ci_vc] at k
  exact k

theorem comp4 (g : x ⟶ z) (h : y ⟶ z) :
    psiInvFunctor f adj g h ⋙ psiFunctor f adj g h = post g (((λ_ f).inv ≫ (adj.unit ▷ f) ≫
      (α_ f adj.fR f).hom ≫ (f ◁ adj.counit) ≫ (ρ_ f).hom) ▷ h) := by
  refine fext _ _ fun N N' σ => ?_
  have k := @key4 (CB C) _ x y z f adj.fR (ci adj.unit) (ci adj.counit) g h ⟨N, N', σ⟩
  change vc (ci _) (vc (wR (ci _) _) (vc (ci _) (wL _ (vc (wL _ _) (vc (ci _)
    (vc (wR (ci _) _) (ci _))))))) = vc _ (wR (vc (ci _) (vc (wR (ci _) _)
      (vc (ci _) (vc (wL _ (ci _)) (ci _))))) _) at k
  simp only [wL_ci, wR_ci, ci_vc] at k
  exact k

end
end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_12167.main := by
  intro C _ x y z f adj
  refine ⟨fun g h => ?_, fun g h => ?_⟩
  · exact ⟨CategoryTheory.Equivalence.mk (OMA.S_arxiv_2304_12167.phiFunctor f adj g h)
      (OMA.S_arxiv_2304_12167.phiInvFunctor f adj g h)
      (eqToIso (comp1 f adj g h) ≪≫ preIso (wLIso g adj.snakeL) h ≪≫
        eqToIso (pre_id _ _)).symm
      (eqToIso (comp2 f adj g h) ≪≫ postIso (wLIso h adj.snakeR) g ≪≫
        eqToIso (post_id _ _)), rfl, rfl⟩
  · exact ⟨CategoryTheory.Equivalence.mk (OMA.S_arxiv_2304_12167.psiFunctor f adj g h)
      (OMA.S_arxiv_2304_12167.psiInvFunctor f adj g h)
      (eqToIso (comp3 f adj g h) ≪≫ preIso (wRIso g adj.snakeR) h ≪≫
        eqToIso (pre_id _ _)).symm
      (eqToIso (comp4 f adj g h) ≪≫ postIso (wRIso h adj.snakeL) g ≪≫
        eqToIso (post_id _ _)), rfl, rfl⟩
