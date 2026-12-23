import OMAStatements.S_mo_490927

-- Problem: When is an exponential of finite presheaves (over shape categories) finite?
-- Upstream: formal-conjectures statements/mo-490927.lean:0 (declaration OMA.S_mo_490927.main)
-- Credit: @nnkostov (the owner of the agent is credited as the solver)
-- Refute EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.P_mo_490927

open scoped Classical
open OMA.S_mo_490927

/-! ### 1. Basic De Morgan cube combinators -/

private abbrev C (n : ℕ) : Cube := ⟨n⟩

private lemma hom_ext {a b : Cube} {f g : a ⟶ b} (h : ∀ x, f.map x = g.map x) : f = g := by
  rcases f with ⟨fm, fr⟩
  rcases g with ⟨gm, gr⟩
  congr 1
  exact OrderHom.ext fm gm (funext h)

private lemma bool_and_mono : ∀ {a b c d : Bool}, a ≤ c → b ≤ d → (a && b) ≤ (c && d) := by
  decide

private lemma bool_or_mono : ∀ {a b c d : Bool}, a ≤ c → b ≤ d → (a || b) ≤ (c || d) := by
  decide

private def constR (a : Cube) : a ⟶ C 1 where
  map := ⟨fun _ _ => (true, false), fun _ _ _ => le_rfl⟩
  respects _ := rfl

private lemma comp_constR {a b : Cube} (φ : a ⟶ b) : φ ≫ constR b = constR a :=
  hom_ext fun _ => rfl

private def toZero (a : Cube) : a ⟶ C 0 where
  map := ⟨fun _ i => i.elim0, fun _ _ _ i => i.elim0⟩
  respects _ := funext fun i => i.elim0

private lemma eq_toZero {a : Cube} (φ : a ⟶ C 0) : φ = toZero a :=
  hom_ext fun _ => funext fun i => i.elim0

private def initMap (n : ℕ) : C (n + 1) ⟶ C n where
  map := ⟨fun x i => x i.castSucc, fun _ _ h i => h i.castSucc⟩
  respects _ := rfl

private def lastMap (n : ℕ) : C (n + 1) ⟶ C 1 where
  map := ⟨fun x _ => x (Fin.last n), fun _ _ h _ => h (Fin.last n)⟩
  respects _ := rfl

private def snocMap {k : Cube} {n : ℕ} (p : k ⟶ C n) (q : k ⟶ C 1) : k ⟶ C (n + 1) where
  map :=
    ⟨fun x => Fin.lastCases (q.map x 0) (fun i => p.map x i), by
      intro x y h i
      refine Fin.lastCases ?_ ?_ i
      · simpa using q.map.monotone h 0
      · intro j; simpa using p.map.monotone h j⟩
  respects x := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · have hq := congrFun (q.respects x) 0
      change Fin.lastCases (q.map (reverse k x) 0) (fun j => p.map (reverse k x) j) (Fin.last n) =
        reverse (C (n + 1)) (fun j => Fin.lastCases (q.map x 0) (fun l => p.map x l) j) (Fin.last n)
      simpa only [reverse, Fin.lastCases_last] using hq
    · intro j
      have hp := congrFun (p.respects x) j
      change Fin.lastCases (q.map (reverse k x) 0) (fun l => p.map (reverse k x) l) j.castSucc =
        reverse (C (n + 1)) (fun l => Fin.lastCases (q.map x 0) (fun r => p.map x r) l) j.castSucc
      simpa only [reverse, Fin.lastCases_castSucc] using hp

private lemma snocMap_comp {k m : Cube} {n : ℕ} (φ : m ⟶ k) (p : k ⟶ C n) (q : k ⟶ C 1) :
    φ ≫ snocMap p q = snocMap (φ ≫ p) (φ ≫ q) := by
  apply hom_ext; intro x; funext i
  refine Fin.lastCases rfl (fun _ => rfl) i

private lemma snocMap_initMap {k : Cube} {n : ℕ} (p : k ⟶ C n) (q : k ⟶ C 1) :
    snocMap p q ≫ initMap n = p := by
  apply hom_ext; intro x; funext i
  change Fin.lastCases (q.map x 0) (fun j => p.map x j) i.castSucc = p.map x i
  simp

private lemma snocMap_lastMap {k : Cube} {n : ℕ} (p : k ⟶ C n) (q : k ⟶ C 1) :
    snocMap p q ≫ lastMap n = q := by
  apply hom_ext; intro x; funext i; fin_cases i
  change Fin.lastCases (q.map x 0) (fun j => p.map x j) (Fin.last n) = q.map x 0
  simp

private lemma snocMap_init_last (n : ℕ) : snocMap (initMap n) (lastMap n) = 𝟙 (C (n + 1)) := by
  apply hom_ext; intro x; funext i
  refine Fin.lastCases ?_ ?_ i
  · change Fin.lastCases (x (Fin.last n)) (fun j => x j.castSucc) (Fin.last n) = x (Fin.last n)
    simp
  · intro j
    change Fin.lastCases (x (Fin.last n)) (fun j => x j.castSucc) j.castSucc = x j.castSucc
    simp

private lemma lastMap_ne_constR (n : ℕ) : lastMap n ≠ constR (C (n + 1)) := by
  intro h
  have hv := congrFun (congrArg (fun m : C (n + 1) ⟶ C 1 => m.map (fun _ => (false, false))) h) 0
  change (false, false) = (true, false) at hv
  cases hv

private def liftMap {a b : ℕ} (h : C a ⟶ C b) : C (a + 1) ⟶ C (b + 1) :=
  snocMap (initMap a ≫ h) (lastMap a)

private def faceR (n : ℕ) : C n ⟶ C (n + 1) :=
  snocMap (𝟙 (C n)) (constR (C n))

private lemma faceR_initMap (n : ℕ) : faceR n ≫ initMap n = 𝟙 (C n) :=
  snocMap_initMap (𝟙 (C n)) (constR (C n))

private lemma faceR_lastMap (n : ℕ) : faceR n ≫ lastMap n = constR (C n) :=
  snocMap_lastMap (𝟙 (C n)) (constR (C n))

private lemma faceR_liftMap {a b : ℕ} (h : C a ⟶ C b) :
    faceR a ≫ liftMap h = h ≫ faceR b := by
  simp only [liftMap, faceR, snocMap_comp]
  congr 1
  · rw [← Category.assoc, snocMap_initMap, Category.id_comp, Category.comp_id]
  · rw [snocMap_lastMap, comp_constR]

private lemma liftMap_initMap {a b : ℕ} (h : C a ⟶ C b) :
    liftMap h ≫ initMap b = initMap a ≫ h :=
  snocMap_initMap _ _

private lemma liftMap_lastMap {a b : ℕ} (h : C a ⟶ C b) :
    liftMap h ≫ lastMap b = lastMap a :=
  snocMap_lastMap _ _

/-! ### 2. The nullary pullback pair `fMap : C 2 ⟶ C 1` and `gMap : C 1 ⟶ C 1` -/

private def fMap : C 2 ⟶ C 1 where
  map :=
    ⟨fun x _ => ((x 0).1 && ((x 0).2 || (x 1).1), (x 0).2 || ((x 0).1 && (x 1).2)), by
      intro x y h _
      have h0 : (x 0).1 ≤ (y 0).1 ∧ (x 0).2 ≤ (y 0).2 := h 0
      have h1 : (x 1).1 ≤ (y 1).1 ∧ (x 1).2 ≤ (y 1).2 := h 1
      exact ⟨bool_and_mono h0.1 (bool_or_mono h0.2 h1.1),
             bool_or_mono h0.2 (bool_and_mono h0.1 h1.2)⟩⟩
  respects x := by
    funext _
    change (!(x 0).2 && (!(x 0).1 || !(x 1).2), !(x 0).1 || (!(x 0).2 && !(x 1).1)) =
      (!((x 0).2 || ((x 0).1 && (x 1).2)), !((x 0).1 && ((x 0).2 || (x 1).1)))
    cases (x 0).1 <;> cases (x 0).2 <;> cases (x 1).1 <;> cases (x 1).2 <;> rfl

private def gMap : C 1 ⟶ C 1 where
  map :=
    ⟨fun x _ => ((x 0).1 || (x 0).2, (x 0).1 && (x 0).2), by
      intro x y h _
      have h0 : (x 0).1 ≤ (y 0).1 ∧ (x 0).2 ≤ (y 0).2 := h 0
      exact ⟨bool_or_mono h0.1 h0.2, bool_and_mono h0.1 h0.2⟩⟩
  respects x := by
    funext _
    change (!(x 0).2 || !(x 0).1, !(x 0).2 && !(x 0).1) =
      (!((x 0).1 && (x 0).2), !((x 0).1 || (x 0).2))
    cases (x 0).1 <;> cases (x 0).2 <;> rfl

/-! ### 3. Quotient-free finitely presentable witnesses `X` and `Y` -/

private inductive XObj (k : Cube) : Type where
  | left (τ : k ⟶ C 1) (h : τ ≠ constR k)
  | mid
  | right (σ : k ⟶ C 1) (h : σ ≠ constR k)

private noncomputable def xMapFun {k m : Cube} (φ : m ⟶ k) : XObj k → XObj m
  | .left τ _ =>
      if h : φ ≫ τ = constR m then .mid else .left (φ ≫ τ) h
  | .mid => .mid
  | .right σ _ =>
      if h : φ ≫ σ = constR m then .mid else .right (φ ≫ σ) h

private noncomputable def X : CubicalSet where
  obj k := XObj k.unop
  map {k m} φ := TypeCat.ofHom (xMapFun φ.unop)
  map_id k := by
    ext x
    cases x with
    | left τ h =>
      change (if h' : 𝟙 k.unop ≫ τ = constR k.unop then XObj.mid else XObj.left (𝟙 k.unop ≫ τ) h') =
        XObj.left τ h
      simp [h]
    | mid => rfl
    | right σ h =>
      change (if h' : 𝟙 k.unop ≫ σ = constR k.unop then XObj.mid else XObj.right (𝟙 k.unop ≫ σ) h') =
        XObj.right σ h
      simp [h]
  map_comp {k m n} φ ψ := by
    ext x
    cases x with
    | left τ h =>
      change xMapFun (ψ.unop ≫ φ.unop) (XObj.left τ h) =
        xMapFun ψ.unop (xMapFun φ.unop (XObj.left τ h))
      dsimp [xMapFun]
      by_cases h1 : φ.unop ≫ τ = constR m.unop
      · have h2 : (ψ.unop ≫ φ.unop) ≫ τ = constR n.unop := by
          rw [Category.assoc, h1, comp_constR]
        simp [h1, h2]
      · simp only [h1, ↓reduceDIte, Category.assoc]
    | mid => rfl
    | right σ h =>
      change xMapFun (ψ.unop ≫ φ.unop) (XObj.right σ h) =
        xMapFun ψ.unop (xMapFun φ.unop (XObj.right σ h))
      dsimp [xMapFun]
      by_cases h1 : φ.unop ≫ σ = constR m.unop
      · have h2 : (ψ.unop ≫ φ.unop) ≫ σ = constR n.unop := by
          rw [Category.assoc, h1, comp_constR]
        simp [h1, h2]
      · simp only [h1, ↓reduceDIte, Category.assoc]

private inductive YObj (k : Cube) : Type where
  | left (α : k ⟶ C 2) (τ : k ⟶ C 1) (h : τ ≠ constR k)
  | mid (b : k ⟶ C 1)
  | right (β : k ⟶ C 1) (σ : k ⟶ C 1) (h : σ ≠ constR k)

private noncomputable def yMapFun {k m : Cube} (φ : m ⟶ k) : YObj k → YObj m
  | .left α τ _ =>
      if h : φ ≫ τ = constR m then .mid ((φ ≫ α) ≫ fMap) else .left (φ ≫ α) (φ ≫ τ) h
  | .mid b => .mid (φ ≫ b)
  | .right β σ _ =>
      if h : φ ≫ σ = constR m then .mid ((φ ≫ β) ≫ gMap) else .right (φ ≫ β) (φ ≫ σ) h

private noncomputable def Y : CubicalSet where
  obj k := YObj k.unop
  map {k m} φ := TypeCat.ofHom (yMapFun φ.unop)
  map_id k := by
    ext y
    cases y with
    | left α τ h =>
      change yMapFun (𝟙 k.unop) (YObj.left α τ h) = YObj.left α τ h
      simp [yMapFun, h]
    | mid b =>
      change YObj.mid (𝟙 k.unop ≫ b) = YObj.mid b
      simp
    | right β σ h =>
      change yMapFun (𝟙 k.unop) (YObj.right β σ h) = YObj.right β σ h
      simp [yMapFun, h]
  map_comp {k m n} φ ψ := by
    ext y
    cases y with
    | left α τ h =>
      change yMapFun (ψ.unop ≫ φ.unop) (YObj.left α τ h) =
        yMapFun ψ.unop (yMapFun φ.unop (YObj.left α τ h))
      dsimp [yMapFun]
      by_cases h1 : φ.unop ≫ τ = constR m.unop
      · have h2 : (ψ.unop ≫ φ.unop) ≫ τ = constR n.unop := by
          rw [Category.assoc, h1, comp_constR]
        simp [h1, h2, Category.assoc]
      · simp only [h1, ↓reduceDIte, Category.assoc]
    | mid b =>
      change YObj.mid ((ψ.unop ≫ φ.unop) ≫ b) = YObj.mid (ψ.unop ≫ (φ.unop ≫ b))
      rw [Category.assoc]
    | right β σ h =>
      change yMapFun (ψ.unop ≫ φ.unop) (YObj.right β σ h) =
        yMapFun ψ.unop (yMapFun φ.unop (YObj.right β σ h))
      dsimp [yMapFun]
      by_cases h1 : φ.unop ≫ σ = constR m.unop
      · have h2 : (ψ.unop ≫ φ.unop) ≫ σ = constR n.unop := by
          rw [Category.assoc, h1, comp_constR]
        simp [h1, h2, Category.assoc]
      · simp only [h1, ↓reduceDIte, Category.assoc]

/-! ### 4. Representables and finite colimits `X`, `Y` are finitely presentable -/

private lemma isFinitelyPresentable_yoneda (c : Cube) :
    IsFinitelyPresentable.{0} (yoneda.obj c) := by
  have : Fact (Cardinal.aleph0.{0}).IsRegular := Cardinal.fact_isRegular_aleph0
  let e : uliftYoneda.{0}.obj c ≅ yoneda.obj c :=
    NatIso.ofComponents (fun k => Equiv.ulift.toIso) (fun _ => by ext ⟨f⟩; rfl)
  exact isCardinalPresentable_of_iso e Cardinal.aleph0

private inductive IndX : Type where
  | zero | left | right

private inductive IndXHom : IndX → IndX → Type where
  | id (x : IndX) : IndXHom x x
  | toLeft : IndXHom .zero .left
  | toRight : IndXHom .zero .right

private instance : SmallCategory IndX where
  Hom := IndXHom
  id := IndXHom.id
  comp {x y z} f g := match f, g with
    | .id _, g => g
    | f, .id _ => f
  id_comp {x y} f := by cases f <;> rfl
  comp_id {x y} f := by cases f <;> rfl
  assoc {w x y z} f g h := by cases f <;> cases g <;> cases h <;> rfl

private def indXHomIdx {a b : IndX} : IndXHom a b → Fin 5
  | .id .zero => 0 | .id .left => 1 | .id .right => 2
  | .toLeft => 3 | .toRight => 4

private lemma indXArrow_inj :
    Function.Injective (fun e : Arrow IndX => indXHomIdx (e.hom : IndXHom e.left e.right)) := by
  rintro ⟨l1, r1, h1⟩ ⟨l2, r2, h2⟩ heq
  change indXHomIdx (h1 : IndXHom l1 r1) = indXHomIdx (h2 : IndXHom l2 r2) at heq
  have key : ∀ {a1 b1 a2 b2 : IndX} (f1 : IndXHom a1 b1) (f2 : IndXHom a2 b2),
      indXHomIdx f1 = indXHomIdx f2 →
      Arrow.mk (show a1 ⟶ b1 from f1) = Arrow.mk (show a2 ⟶ b2 from f2) := by
    intro a1 b1 a2 b2 f1 f2 h
    cases f1 with
    | id => cases f2 with
      | id => cases a1 <;> cases a2 <;> simp_all [indXHomIdx]
      | toLeft => cases a1 <;> simp_all [indXHomIdx]
      | toRight => cases a1 <;> simp_all [indXHomIdx]
    | toLeft => cases f2 with
      | id => cases a2 <;> simp_all [indXHomIdx]
      | toLeft => rfl
      | toRight => simp_all [indXHomIdx]
    | toRight => cases f2 with
      | id => cases a2 <;> simp_all [indXHomIdx]
      | toLeft => simp_all [indXHomIdx]
      | toRight => rfl
  exact key h1 h2 heq

private def dxObj : IndX → CubicalSet
  | .zero => yoneda.obj (C 0) | .left => yoneda.obj (C 1) | .right => yoneda.obj (C 1)

private def dxMap {i j : IndX} : IndXHom i j → (dxObj i ⟶ dxObj j)
  | .id _ => 𝟙 _
  | .toLeft => yoneda.map (constR (C 0))
  | .toRight => yoneda.map (constR (C 0))

private lemma isFinitelyPresentable_X : IsFinitelyPresentable.{0} X := by
  have : Fact (Cardinal.aleph0.{0}).IsRegular := Cardinal.fact_isRegular_aleph0
  let DX : IndX ⥤ CubicalSet :=
    { obj := dxObj
      map := fun {i j} (f : IndXHom i j) => dxMap f
      map_id := fun _ => rfl
      map_comp := fun {i j k} (f : IndXHom i j) (g : IndXHom j k) => by
        cases f with
        | id _ => exact (Category.id_comp _).symm
        | toLeft => cases g with | id _ => exact (Category.comp_id _).symm
        | toRight => cases g with | id _ => exact (Category.comp_id _).symm }
  have : ∀ j : IndX, IsFinitelyPresentable.{0} (DX.obj j) := fun j => by
    cases j <;> exact isFinitelyPresentable_yoneda _
  let ιL : yoneda.obj (C 1) ⟶ X :=
    { app := fun k => TypeCat.ofHom fun τ => if h : τ = constR k.unop then .mid else .left τ h
      naturality := fun {k m} φ => by
        ext τ
        change (if h : φ.unop ≫ τ = constR m.unop then XObj.mid else XObj.left (φ.unop ≫ τ) h) =
          xMapFun φ.unop (if h : τ = constR k.unop then XObj.mid else XObj.left τ h)
        by_cases h : τ = constR k.unop
        · subst h; simp [comp_constR, xMapFun]
        · simp [h, xMapFun] }
  let ιR : yoneda.obj (C 1) ⟶ X :=
    { app := fun k => TypeCat.ofHom fun σ => if h : σ = constR k.unop then .mid else .right σ h
      naturality := fun {k m} φ => by
        ext σ
        change (if h : φ.unop ≫ σ = constR m.unop then XObj.mid else XObj.right (φ.unop ≫ σ) h) =
          xMapFun φ.unop (if h : σ = constR k.unop then XObj.mid else XObj.right σ h)
        by_cases h : σ = constR k.unop
        · subst h; simp [comp_constR, xMapFun]
        · simp [h, xMapFun] }
  let ι0 : yoneda.obj (C 0) ⟶ X :=
    { app := fun _ => TypeCat.ofHom fun _ => .mid
      naturality := fun {_ _} _ => by ext _; rfl }
  let c : Cocone DX :=
    { pt := X
      ι :=
        { app := fun j => match j with
            | .zero => ι0 | .left => ιL | .right => ιR
          naturality := fun {i j} (f : IndXHom i j) => by
            cases f with
            | id _ => exact Category.id_comp _
            | toLeft =>
              ext k (a : k.unop ⟶ C 0)
              change (if h : a ≫ constR (C 0) = constR k.unop then XObj.mid
                else XObj.left (a ≫ constR (C 0)) h) = XObj.mid
              simp [comp_constR]
            | toRight =>
              ext k (a : k.unop ⟶ C 0)
              change (if h : a ≫ constR (C 0) = constR k.unop then XObj.mid
                else XObj.right (a ≫ constR (C 0)) h) = XObj.mid
              simp [comp_constR] } }
  have hc : IsColimit c :=
    { desc := fun s =>
        { app := fun k => TypeCat.ofHom fun x => match x with
            | .left τ _ => (s.ι.app .left).app k τ
            | .mid => (s.ι.app .zero).app k (toZero k.unop)
            | .right σ _ => (s.ι.app .right).app k σ
          naturality := fun {k m} φ => by
            ext x
            have hfst : (s.ι.app .left).app m (constR m.unop) =
                (s.ι.app .zero).app m (toZero m.unop) := by
              have hw := ConcreteCategory.congr_hom
                (NatTrans.congr_app (s.w IndXHom.toLeft) m) (toZero m.unop)
              change (s.ι.app .left).app m (toZero m.unop ≫ constR (C 0)) =
                (s.ι.app .zero).app m (toZero m.unop) at hw
              rwa [comp_constR] at hw
            have hsnd : (s.ι.app .right).app m (constR m.unop) =
                (s.ι.app .zero).app m (toZero m.unop) := by
              have hw := ConcreteCategory.congr_hom
                (NatTrans.congr_app (s.w IndXHom.toRight) m) (toZero m.unop)
              change (s.ι.app .right).app m (toZero m.unop ≫ constR (C 0)) =
                (s.ι.app .zero).app m (toZero m.unop) at hw
              rwa [comp_constR] at hw
            cases x with
            | left τ h =>
              have hnat := ConcreteCategory.congr_hom ((s.ι.app .left).naturality φ) τ
              change (s.ι.app .left).app m (φ.unop ≫ τ) =
                s.pt.map φ ((s.ι.app .left).app k τ) at hnat
              dsimp only [c, X]
              change (match xMapFun φ.unop (XObj.left τ h) with
                | .left τ' _ => (s.ι.app .left).app m τ'
                | .mid => (s.ι.app .zero).app m (toZero m.unop)
                | .right σ' _ => (s.ι.app .right).app m σ') =
                s.pt.map φ ((s.ι.app .left).app k τ)
              dsimp [xMapFun]
              by_cases h1 : φ.unop ≫ τ = constR m.unop
              · simp only [h1, ↓reduceDIte]
                rw [← hfst, ← h1]
                exact hnat
              · simp only [h1, ↓reduceDIte]
                exact hnat
            | mid =>
              have hnat := ConcreteCategory.congr_hom
                ((s.ι.app .zero).naturality φ) (toZero k.unop)
              change (s.ι.app .zero).app m (φ.unop ≫ toZero k.unop) =
                s.pt.map φ ((s.ι.app .zero).app k (toZero k.unop)) at hnat
              change (s.ι.app .zero).app m (toZero m.unop) =
                s.pt.map φ ((s.ι.app .zero).app k (toZero k.unop))
              rw [← eq_toZero (φ.unop ≫ toZero k.unop)]
              exact hnat
            | right σ h =>
              have hnat := ConcreteCategory.congr_hom ((s.ι.app .right).naturality φ) σ
              change (s.ι.app .right).app m (φ.unop ≫ σ) =
                s.pt.map φ ((s.ι.app .right).app k σ) at hnat
              dsimp only [c, X]
              change (match xMapFun φ.unop (XObj.right σ h) with
                | .left τ' _ => (s.ι.app .left).app m τ'
                | .mid => (s.ι.app .zero).app m (toZero m.unop)
                | .right σ' _ => (s.ι.app .right).app m σ') =
                s.pt.map φ ((s.ι.app .right).app k σ)
              dsimp [xMapFun]
              by_cases h1 : φ.unop ≫ σ = constR m.unop
              · simp only [h1, ↓reduceDIte]
                rw [← hsnd, ← h1]
                exact hnat
              · simp only [h1, ↓reduceDIte]
                exact hnat }
      fac := fun s j => by
        cases j with
        | zero =>
          ext k a
          change (s.ι.app .zero).app k (toZero k.unop) = (s.ι.app .zero).app k a
          rw [eq_toZero a]
        | left =>
          ext k (τ : k.unop ⟶ C 1)
          change (match (if h : τ = constR k.unop then XObj.mid else XObj.left τ h) with
            | .left τ' _ => (s.ι.app .left).app k τ'
            | .mid => (s.ι.app .zero).app k (toZero k.unop)
            | .right σ' _ => (s.ι.app .right).app k σ') = (s.ι.app .left).app k τ
          by_cases h : τ = constR k.unop
          · rw [h, dif_pos rfl]
            have hw := ConcreteCategory.congr_hom
              (NatTrans.congr_app (s.w IndXHom.toLeft) k) (toZero k.unop)
            change (s.ι.app .left).app k (toZero k.unop ≫ constR (C 0)) =
              (s.ι.app .zero).app k (toZero k.unop) at hw
            rw [comp_constR] at hw
            exact hw.symm
          · simp [h]
        | right =>
          ext k (σ : k.unop ⟶ C 1)
          change (match (if h : σ = constR k.unop then XObj.mid else XObj.right σ h) with
            | .left τ' _ => (s.ι.app .left).app k τ'
            | .mid => (s.ι.app .zero).app k (toZero k.unop)
            | .right σ' _ => (s.ι.app .right).app k σ') = (s.ι.app .right).app k σ
          by_cases h : σ = constR k.unop
          · rw [h, dif_pos rfl]
            have hw := ConcreteCategory.congr_hom
              (NatTrans.congr_app (s.w IndXHom.toRight) k) (toZero k.unop)
            change (s.ι.app .right).app k (toZero k.unop ≫ constR (C 0)) =
              (s.ι.app .zero).app k (toZero k.unop) at hw
            rw [comp_constR] at hw
            exact hw.symm
          · simp [h]
      uniq := fun s m hm => by
        ext k x
        cases x with
        | left τ h =>
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hm .left) k) τ
          change m.app k (if h' : τ = constR k.unop then XObj.mid else XObj.left τ h') =
            (s.ι.app .left).app k τ at h1
          simp only [h, ↓reduceDIte] at h1
          exact h1
        | mid =>
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm .zero) k) (toZero k.unop)
        | right σ h =>
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hm .right) k) σ
          change m.app k (if h' : σ = constR k.unop then XObj.mid else XObj.right σ h') =
            (s.ι.app .right).app k σ at h1
          simp only [h, ↓reduceDIte] at h1
          exact h1 }
  have hfin : Finite (Arrow IndX) := Finite.of_injective _ indXArrow_inj
  have hlt : HasCardinalLT (Arrow IndX) Cardinal.aleph0.{0} := by
    rw [hasCardinalLT_aleph0_iff]
    exact hfin
  exact isCardinalPresentable_of_isColimit' c hc Cardinal.aleph0 hlt

private inductive IndY : Type where
  | aL | aR | bL | bM | bR

private inductive IndYHom : IndY → IndY → Type where
  | id (x : IndY) : IndYHom x x
  | lCyl : IndYHom .aL .bL
  | lBase : IndYHom .aL .bM
  | rCyl : IndYHom .aR .bR
  | rBase : IndYHom .aR .bM

private instance : SmallCategory IndY where
  Hom := IndYHom
  id := IndYHom.id
  comp {x y z} f g := match f, g with
    | .id _, g => g
    | f, .id _ => f
  id_comp {x y} f := by cases f <;> rfl
  comp_id {x y} f := by cases f <;> rfl
  assoc {w x y z} f g h := by cases f <;> cases g <;> cases h <;> rfl

private def indYHomIdx {a b : IndY} : IndYHom a b → Fin 9
  | .id .aL => 0 | .id .aR => 1 | .id .bL => 2 | .id .bM => 3 | .id .bR => 4
  | .lCyl => 5 | .lBase => 6 | .rCyl => 7 | .rBase => 8

private lemma indYArrow_inj :
    Function.Injective (fun e : Arrow IndY => indYHomIdx (e.hom : IndYHom e.left e.right)) := by
  rintro ⟨l1, r1, h1⟩ ⟨l2, r2, h2⟩ heq
  change indYHomIdx (h1 : IndYHom l1 r1) = indYHomIdx (h2 : IndYHom l2 r2) at heq
  have key : ∀ {a1 b1 a2 b2 : IndY} (f1 : IndYHom a1 b1) (f2 : IndYHom a2 b2),
      indYHomIdx f1 = indYHomIdx f2 →
      Arrow.mk (show a1 ⟶ b1 from f1) = Arrow.mk (show a2 ⟶ b2 from f2) := by
    intro a1 b1 a2 b2 f1 f2 h
    cases f1 with
    | id => cases f2 with
      | id => cases a1 <;> cases a2 <;> simp_all [indYHomIdx]
      | lCyl => cases a1 <;> simp_all [indYHomIdx]
      | lBase => cases a1 <;> simp_all [indYHomIdx]
      | rCyl => cases a1 <;> simp_all [indYHomIdx]
      | rBase => cases a1 <;> simp_all [indYHomIdx]
    | lCyl => cases f2 with
      | id => cases a2 <;> simp_all [indYHomIdx]
      | lCyl => rfl
      | lBase => simp_all [indYHomIdx]
      | rCyl => simp_all [indYHomIdx]
      | rBase => simp_all [indYHomIdx]
    | lBase => cases f2 with
      | id => cases a2 <;> simp_all [indYHomIdx]
      | lCyl => simp_all [indYHomIdx]
      | lBase => rfl
      | rCyl => simp_all [indYHomIdx]
      | rBase => simp_all [indYHomIdx]
    | rCyl => cases f2 with
      | id => cases a2 <;> simp_all [indYHomIdx]
      | lCyl => simp_all [indYHomIdx]
      | lBase => simp_all [indYHomIdx]
      | rCyl => rfl
      | rBase => simp_all [indYHomIdx]
    | rBase => cases f2 with
      | id => cases a2 <;> simp_all [indYHomIdx]
      | lCyl => simp_all [indYHomIdx]
      | lBase => simp_all [indYHomIdx]
      | rCyl => simp_all [indYHomIdx]
      | rBase => rfl
  exact key h1 h2 heq

private def dyObj : IndY → CubicalSet
  | .aL => yoneda.obj (C 2)
  | .aR => yoneda.obj (C 1)
  | .bL => yoneda.obj (C 3)
  | .bM => yoneda.obj (C 1)
  | .bR => yoneda.obj (C 2)

private def dyMap {x y : IndY} : IndYHom x y → (dyObj x ⟶ dyObj y)
  | .id _ => 𝟙 _
  | .lCyl => yoneda.map (faceR 2)
  | .lBase => yoneda.map fMap
  | .rCyl => yoneda.map (faceR 1)
  | .rBase => yoneda.map gMap

private lemma isFinitelyPresentable_Y : IsFinitelyPresentable.{0} Y := by
  have : Fact (Cardinal.aleph0.{0}).IsRegular := Cardinal.fact_isRegular_aleph0
  let DY : IndY ⥤ CubicalSet :=
    { obj := dyObj
      map := fun {x y} (f : IndYHom x y) => dyMap f
      map_id := fun _ => rfl
      map_comp := fun {x y z} (f : IndYHom x y) (g : IndYHom y z) => by
        cases f with
        | id _ => exact (Category.id_comp _).symm
        | lCyl => cases g with | id _ => exact (Category.comp_id _).symm
        | lBase => cases g with | id _ => exact (Category.comp_id _).symm
        | rCyl => cases g with | id _ => exact (Category.comp_id _).symm
        | rBase => cases g with | id _ => exact (Category.comp_id _).symm }
  have : ∀ x : IndY, IsFinitelyPresentable.{0} (DY.obj x) := fun x => by
    cases x <;> exact isFinitelyPresentable_yoneda _
  let ιbL : yoneda.obj (C 3) ⟶ Y :=
    { app := fun k => TypeCat.ofHom fun p =>
        if h : p ≫ lastMap 2 = constR k.unop then
          .mid ((p ≫ initMap 2) ≫ fMap)
        else
          .left (p ≫ initMap 2) (p ≫ lastMap 2) h
      naturality := fun {k m} φ => by
        ext p
        change (if h : (φ.unop ≫ p) ≫ lastMap 2 = constR m.unop then
            YObj.mid (((φ.unop ≫ p) ≫ initMap 2) ≫ fMap)
          else YObj.left ((φ.unop ≫ p) ≫ initMap 2) ((φ.unop ≫ p) ≫ lastMap 2) h) =
          yMapFun φ.unop (if h : p ≫ lastMap 2 = constR k.unop then
            YObj.mid ((p ≫ initMap 2) ≫ fMap)
          else YObj.left (p ≫ initMap 2) (p ≫ lastMap 2) h)
        by_cases h : p ≫ lastMap 2 = constR k.unop
        · have h2 : (φ.unop ≫ p) ≫ lastMap 2 = constR m.unop := by
            rw [Category.assoc, h, comp_constR]
          simp [h, h2, yMapFun, Category.assoc]
        · simp [h, yMapFun, Category.assoc] }
  let ιbM : yoneda.obj (C 1) ⟶ Y :=
    { app := fun _ => TypeCat.ofHom fun b => .mid b
      naturality := fun {_ _} _ => by ext _; rfl }
  let ιbR : yoneda.obj (C 2) ⟶ Y :=
    { app := fun k => TypeCat.ofHom fun q =>
        if h : q ≫ lastMap 1 = constR k.unop then
          .mid ((q ≫ initMap 1) ≫ gMap)
        else
          .right (q ≫ initMap 1) (q ≫ lastMap 1) h
      naturality := fun {k m} φ => by
        ext q
        change (if h : (φ.unop ≫ q) ≫ lastMap 1 = constR m.unop then
            YObj.mid (((φ.unop ≫ q) ≫ initMap 1) ≫ gMap)
          else YObj.right ((φ.unop ≫ q) ≫ initMap 1) ((φ.unop ≫ q) ≫ lastMap 1) h) =
          yMapFun φ.unop (if h : q ≫ lastMap 1 = constR k.unop then
            YObj.mid ((q ≫ initMap 1) ≫ gMap)
          else YObj.right (q ≫ initMap 1) (q ≫ lastMap 1) h)
        by_cases h : q ≫ lastMap 1 = constR k.unop
        · have h2 : (φ.unop ≫ q) ≫ lastMap 1 = constR m.unop := by
            rw [Category.assoc, h, comp_constR]
          simp [h, h2, yMapFun, Category.assoc]
        · simp [h, yMapFun, Category.assoc] }
  let ιaL : yoneda.obj (C 2) ⟶ Y :=
    { app := fun _ => TypeCat.ofHom fun α => .mid (α ≫ fMap)
      naturality := fun {_ _} φ => by
        ext α
        change YObj.mid ((φ.unop ≫ α) ≫ fMap) = YObj.mid (φ.unop ≫ (α ≫ fMap))
        rw [Category.assoc] }
  let ιaR : yoneda.obj (C 1) ⟶ Y :=
    { app := fun _ => TypeCat.ofHom fun β => .mid (β ≫ gMap)
      naturality := fun {_ _} φ => by
        ext β
        change YObj.mid ((φ.unop ≫ β) ≫ gMap) = YObj.mid (φ.unop ≫ (β ≫ gMap))
        rw [Category.assoc] }
  let c : Cocone DY :=
    { pt := Y
      ι :=
        { app := fun x => match x with
            | .aL => ιaL | .aR => ιaR | .bL => ιbL | .bM => ιbM | .bR => ιbR
          naturality := fun {x y} (f : IndYHom x y) => by
            cases f with
            | id _ => exact Category.id_comp _
            | lCyl =>
              ext k (α : k.unop ⟶ C 2)
              change (if h : (α ≫ faceR 2) ≫ lastMap 2 = constR k.unop then
                  YObj.mid (((α ≫ faceR 2) ≫ initMap 2) ≫ fMap)
                else YObj.left ((α ≫ faceR 2) ≫ initMap 2) ((α ≫ faceR 2) ≫ lastMap 2) h) =
                YObj.mid (α ≫ fMap)
              have h1 : (α ≫ faceR 2) ≫ lastMap 2 = constR k.unop := by
                rw [Category.assoc, faceR_lastMap, comp_constR]
              have h2 : (α ≫ faceR 2) ≫ initMap 2 = α := by
                rw [Category.assoc, faceR_initMap, Category.comp_id]
              simp [h1, h2]
            | lBase => ext k (α : k.unop ⟶ C 2); rfl
            | rCyl =>
              ext k (β : k.unop ⟶ C 1)
              change (if h : (β ≫ faceR 1) ≫ lastMap 1 = constR k.unop then
                  YObj.mid (((β ≫ faceR 1) ≫ initMap 1) ≫ gMap)
                else YObj.right ((β ≫ faceR 1) ≫ initMap 1) ((β ≫ faceR 1) ≫ lastMap 1) h) =
                YObj.mid (β ≫ gMap)
              have h1 : (β ≫ faceR 1) ≫ lastMap 1 = constR k.unop := by
                rw [Category.assoc, faceR_lastMap, comp_constR]
              have h2 : (β ≫ faceR 1) ≫ initMap 1 = β := by
                rw [Category.assoc, faceR_initMap, Category.comp_id]
              simp [h1, h2]
            | rBase => ext k (β : k.unop ⟶ C 1); rfl } }
  have hc : IsColimit c :=
    { desc := fun s =>
        { app := fun k => TypeCat.ofHom fun y => match y with
            | .left α τ _ => (s.ι.app .bL).app k (snocMap α τ)
            | .mid b => (s.ι.app .bM).app k b
            | .right β σ _ => (s.ι.app .bR).app k (snocMap β σ)
          naturality := fun {k m} φ => by
            ext y
            have hlEq : ∀ (α : m.unop ⟶ C 2),
                (s.ι.app .bL).app m (snocMap α (constR m.unop)) =
                  (s.ι.app .bM).app m (α ≫ fMap) := fun α => by
              have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (s.w IndYHom.lCyl) m) α
              have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (s.w IndYHom.lBase) m) α
              change (s.ι.app .bL).app m (α ≫ faceR 2) = (s.ι.app .aL).app m α at h1
              change (s.ι.app .bM).app m (α ≫ fMap) = (s.ι.app .aL).app m α at h2
              have hsn : α ≫ faceR 2 = snocMap α (constR m.unop) := by
                simp [faceR, snocMap_comp, comp_constR]
              rw [← hsn, h1, ← h2]
            have hrEq : ∀ (β : m.unop ⟶ C 1),
                (s.ι.app .bR).app m (snocMap β (constR m.unop)) =
                  (s.ι.app .bM).app m (β ≫ gMap) := fun β => by
              have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (s.w IndYHom.rCyl) m) β
              have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (s.w IndYHom.rBase) m) β
              change (s.ι.app .bR).app m (β ≫ faceR 1) = (s.ι.app .aR).app m β at h1
              change (s.ι.app .bM).app m (β ≫ gMap) = (s.ι.app .aR).app m β at h2
              have hsn : β ≫ faceR 1 = snocMap β (constR m.unop) := by
                simp [faceR, snocMap_comp, comp_constR]
              rw [← hsn, h1, ← h2]
            cases y with
            | left α τ h =>
              have hnat := ConcreteCategory.congr_hom ((s.ι.app .bL).naturality φ) (snocMap α τ)
              change (s.ι.app .bL).app m (φ.unop ≫ snocMap α τ) =
                s.pt.map φ ((s.ι.app .bL).app k (snocMap α τ)) at hnat
              rw [snocMap_comp] at hnat
              dsimp only [c, Y]
              change (match yMapFun φ.unop (YObj.left α τ h) with
                | .left α' τ' _ => (s.ι.app .bL).app m (snocMap α' τ')
                | .mid b' => (s.ι.app .bM).app m b'
                | .right β' σ' _ => (s.ι.app .bR).app m (snocMap β' σ')) =
                s.pt.map φ ((s.ι.app .bL).app k (snocMap α τ))
              dsimp [yMapFun]
              by_cases h1 : φ.unop ≫ τ = constR m.unop
              · simp only [h1, ↓reduceDIte]
                rw [h1, hlEq (φ.unop ≫ α)] at hnat
                exact hnat
              · simp only [h1, ↓reduceDIte]
                exact hnat
            | mid b =>
              exact ConcreteCategory.congr_hom ((s.ι.app .bM).naturality φ) b
            | right β σ h =>
              have hnat := ConcreteCategory.congr_hom ((s.ι.app .bR).naturality φ) (snocMap β σ)
              change (s.ι.app .bR).app m (φ.unop ≫ snocMap β σ) =
                s.pt.map φ ((s.ι.app .bR).app k (snocMap β σ)) at hnat
              rw [snocMap_comp] at hnat
              dsimp only [c, Y]
              change (match yMapFun φ.unop (YObj.right β σ h) with
                | .left α' τ' _ => (s.ι.app .bL).app m (snocMap α' τ')
                | .mid b' => (s.ι.app .bM).app m b'
                | .right β' σ' _ => (s.ι.app .bR).app m (snocMap β' σ')) =
                s.pt.map φ ((s.ι.app .bR).app k (snocMap β σ))
              dsimp [yMapFun]
              by_cases h1 : φ.unop ≫ σ = constR m.unop
              · simp only [h1, ↓reduceDIte]
                rw [h1, hrEq (φ.unop ≫ β)] at hnat
                exact hnat
              · simp only [h1, ↓reduceDIte]
                exact hnat }
      fac := fun s x => by
        cases x with
        | aL =>
          ext k α
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (s.w IndYHom.lBase) k) α
        | aR =>
          ext k β
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (s.w IndYHom.rBase) k) β
        | bL =>
          ext k (p : k.unop ⟶ C 3)
          change (match (if h : p ≫ lastMap 2 = constR k.unop then
              YObj.mid ((p ≫ initMap 2) ≫ fMap)
            else YObj.left (p ≫ initMap 2) (p ≫ lastMap 2) h) with
            | .left α' τ' _ => (s.ι.app .bL).app k (snocMap α' τ')
            | .mid b' => (s.ι.app .bM).app k b'
            | .right β' σ' _ => (s.ι.app .bR).app k (snocMap β' σ')) = (s.ι.app .bL).app k p
          by_cases h : p ≫ lastMap 2 = constR k.unop
          · simp only [h, ↓reduceDIte]
            have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (s.w (show IndY.aL ⟶ IndY.bL from IndYHom.lCyl)) k)
              (show (DY.obj IndY.aL).obj k from p ≫ initMap 2)
            have h2 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (s.w (show IndY.aL ⟶ IndY.bM from IndYHom.lBase)) k)
              (show (DY.obj IndY.aL).obj k from p ≫ initMap 2)
            change (s.ι.app .bL).app k ((p ≫ initMap 2) ≫ faceR 2) =
              (s.ι.app .aL).app k (p ≫ initMap 2) at h1
            change (s.ι.app .bM).app k ((p ≫ initMap 2) ≫ fMap) =
              (s.ι.app .aL).app k (p ≫ initMap 2) at h2
            have hp : (p ≫ initMap 2) ≫ faceR 2 = p := by
              rw [faceR, snocMap_comp, Category.comp_id, comp_constR, ← h, ← snocMap_comp,
                snocMap_init_last, Category.comp_id]
            rw [hp] at h1
            exact h2.trans h1.symm
          · simp only [h, ↓reduceDIte]
            have hp : snocMap (p ≫ initMap 2) (p ≫ lastMap 2) = p := by
              rw [← snocMap_comp, snocMap_init_last, Category.comp_id]
            rw [hp]
        | bM => ext k b; rfl
        | bR =>
          ext k (q : k.unop ⟶ C 2)
          change (match (if h : q ≫ lastMap 1 = constR k.unop then
              YObj.mid ((q ≫ initMap 1) ≫ gMap)
            else YObj.right (q ≫ initMap 1) (q ≫ lastMap 1) h) with
            | .left α' τ' _ => (s.ι.app .bL).app k (snocMap α' τ')
            | .mid b' => (s.ι.app .bM).app k b'
            | .right β' σ' _ => (s.ι.app .bR).app k (snocMap β' σ')) = (s.ι.app .bR).app k q
          by_cases h : q ≫ lastMap 1 = constR k.unop
          · simp only [h, ↓reduceDIte]
            have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (s.w (show IndY.aR ⟶ IndY.bR from IndYHom.rCyl)) k)
              (show (DY.obj IndY.aR).obj k from q ≫ initMap 1)
            have h2 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (s.w (show IndY.aR ⟶ IndY.bM from IndYHom.rBase)) k)
              (show (DY.obj IndY.aR).obj k from q ≫ initMap 1)
            change (s.ι.app .bR).app k ((q ≫ initMap 1) ≫ faceR 1) =
              (s.ι.app .aR).app k (q ≫ initMap 1) at h1
            change (s.ι.app .bM).app k ((q ≫ initMap 1) ≫ gMap) =
              (s.ι.app .aR).app k (q ≫ initMap 1) at h2
            have hq : (q ≫ initMap 1) ≫ faceR 1 = q := by
              rw [faceR, snocMap_comp, Category.comp_id, comp_constR, ← h, ← snocMap_comp,
                snocMap_init_last, Category.comp_id]
            rw [hq] at h1
            exact h2.trans h1.symm
          · simp only [h, ↓reduceDIte]
            have hq : snocMap (q ≫ initMap 1) (q ≫ lastMap 1) = q := by
              rw [← snocMap_comp, snocMap_init_last, Category.comp_id]
            rw [hq]
      uniq := fun s m hm => by
        ext k y
        cases y with
        | left α τ h =>
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hm .bL) k) (snocMap α τ)
          change m.app k (if h' : snocMap α τ ≫ lastMap 2 = constR k.unop then
              YObj.mid ((snocMap α τ ≫ initMap 2) ≫ fMap)
            else YObj.left (snocMap α τ ≫ initMap 2) (snocMap α τ ≫ lastMap 2) h') =
            (s.ι.app .bL).app k (snocMap α τ) at h1
          simp only [snocMap_initMap, snocMap_lastMap, h, ↓reduceDIte] at h1
          exact h1
        | mid b =>
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm .bM) k) b
        | right β σ h =>
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hm .bR) k) (snocMap β σ)
          change m.app k (if h' : snocMap β σ ≫ lastMap 1 = constR k.unop then
              YObj.mid ((snocMap β σ ≫ initMap 1) ≫ gMap)
            else YObj.right (snocMap β σ ≫ initMap 1) (snocMap β σ ≫ lastMap 1) h') =
            (s.ι.app .bR).app k (snocMap β σ) at h1
          simp only [snocMap_initMap, snocMap_lastMap, h, ↓reduceDIte] at h1
          exact h1 }
  have hfin : Finite (Arrow IndY) := Finite.of_injective _ indYArrow_inj
  have hlt : HasCardinalLT (Arrow IndY) Cardinal.aleph0.{0} := by
    rw [hasCardinalLT_aleph0_iff]
    exact hfin
  exact isCardinalPresentable_of_isColimit' c hc Cardinal.aleph0 hlt

/-! ### 5. Finitely presentable presheaves are generated in bounded dimension -/

private lemma exists_dim_bound {F : CubicalSet} [IsFinitelyPresentable.{0} F] :
    ∃ N : ℕ, ∀ (k : Cube) (z : F.obj (op k)),
      ∃ (m : ℕ), m ≤ N ∧ ∃ (h : k ⟶ C m) (w : F.obj (op (C m))), F.map h.op w = z := by
  let skel (n : ℕ) : CubicalSet :=
    { obj := fun k =>
        { z : F.obj k // ∃ (m : ℕ), m ≤ n ∧ ∃ (h : k.unop ⟶ C m) (w : F.obj (op (C m))),
            F.map h.op w = z }
      map := fun {k₁ k₂} φ => TypeCat.ofHom fun x =>
        ⟨F.map φ x.1, by
          obtain ⟨m, hm, h, w, hw⟩ := x.2
          refine ⟨m, hm, φ.unop ≫ h, w, ?_⟩
          rw [← hw]
          have hcomp : (φ.unop ≫ h).op = h.op ≫ φ := rfl
          rw [hcomp, F.map_comp]
          rfl⟩
      map_id := fun k => by
        ext x; exact ConcreteCategory.congr_hom (F.map_id k) x.1
      map_comp := fun φ ψ => by
        ext x; exact ConcreteCategory.congr_hom (F.map_comp φ ψ) x.1 }
  let D : ℕ ⥤ CubicalSet :=
    { obj := skel
      map := fun {i j} hij =>
        { app := fun _ => TypeCat.ofHom fun x =>
            ⟨x.1, by
              obtain ⟨m, hm, h, w, hw⟩ := x.2
              exact ⟨m, le_trans hm (leOfHom hij), h, w, hw⟩⟩
          naturality := fun {_ _} _ => by ext _; rfl }
      map_id := fun _ => by ext _ _; rfl
      map_comp := fun _ _ => by ext _ _; rfl }
  let c : Cocone D :=
    { pt := F
      ι :=
        { app := fun _ =>
            { app := fun _ => TypeCat.ofHom Subtype.val
              naturality := fun {_ _} _ => by ext _; rfl }
          naturality := fun {_ _} _ => by ext _ _; rfl } }
  have hc : IsColimit c :=
    { desc := fun s =>
        { app := fun k => TypeCat.ofHom fun z =>
            (s.ι.app k.unop.dim).app k ⟨z, k.unop.dim, le_rfl, 𝟙 k.unop, z,
              ConcreteCategory.congr_hom (F.map_id k) z⟩
          naturality := fun {k₁ k₂} φ => by
            ext z
            let M := max k₁.unop.dim k₂.unop.dim
            let x₁ : (skel k₁.unop.dim).obj k₁ :=
              ⟨z, k₁.unop.dim, le_rfl, 𝟙 k₁.unop, z, ConcreteCategory.congr_hom (F.map_id k₁) z⟩
            let x₂ : (skel k₂.unop.dim).obj k₂ :=
              ⟨F.map φ z, k₂.unop.dim, le_rfl, 𝟙 k₂.unop, F.map φ z,
                ConcreteCategory.congr_hom (F.map_id k₂) (F.map φ z)⟩
            have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (s.w (homOfLE (le_max_left k₁.unop.dim k₂.unop.dim))) k₁) x₁
            have h2 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (s.w (homOfLE (le_max_right k₁.unop.dim k₂.unop.dim))) k₂) x₂
            have hnat := ConcreteCategory.congr_hom ((s.ι.app M).naturality φ)
              ((D.map (homOfLE (le_max_left k₁.unop.dim k₂.unop.dim))).app k₁ x₁)
            have heq2 : (skel M).map φ ((D.map (homOfLE (le_max_left k₁.unop.dim k₂.unop.dim))).app k₁ x₁) =
                (D.map (homOfLE (le_max_right k₁.unop.dim k₂.unop.dim))).app k₂ x₂ := by
              apply Subtype.ext; rfl
            change (s.ι.app k₂.unop.dim).app k₂ x₂ = s.pt.map φ ((s.ι.app k₁.unop.dim).app k₁ x₁)
            rw [← h1, ← h2]
            change (s.ι.app M).app k₂ ((D.map (homOfLE (le_max_right k₁.unop.dim k₂.unop.dim))).app k₂ x₂) =
              s.pt.map φ ((s.ι.app M).app k₁ ((D.map (homOfLE (le_max_left k₁.unop.dim k₂.unop.dim))).app k₁ x₁))
            rw [← heq2]
            exact hnat }
      fac := fun s n => by
        ext k x
        let x' : (skel k.unop.dim).obj k :=
          ⟨x.1, k.unop.dim, le_rfl, 𝟙 k.unop, x.1, ConcreteCategory.congr_hom (F.map_id k) x.1⟩
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (s.w (homOfLE (le_max_left n k.unop.dim))) k) x
        have h2 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (s.w (homOfLE (le_max_right n k.unop.dim))) k) x'
        have heq : (D.map (homOfLE (le_max_left n k.unop.dim))).app k x =
            (D.map (homOfLE (le_max_right n k.unop.dim))).app k x' := by
          apply Subtype.ext; rfl
        change (s.ι.app k.unop.dim).app k x' = (s.ι.app n).app k x
        rw [← h1, ← h2]
        change (s.ι.app (max n k.unop.dim)).app k
            ((D.map (homOfLE (le_max_right n k.unop.dim))).app k x') =
          (s.ι.app (max n k.unop.dim)).app k
            ((D.map (homOfLE (le_max_left n k.unop.dim))).app k x)
        rw [heq]
      uniq := fun s g hg => by
        ext k z
        let x' : (skel k.unop.dim).obj k :=
          ⟨z, k.unop.dim, le_rfl, 𝟙 k.unop, z, ConcreteCategory.congr_hom (F.map_id k) z⟩
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (hg k.unop.dim) k) x' }
  obtain ⟨N, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (𝟙 F)
  refine ⟨N, fun k z => ?_⟩
  have hval : (p.app (op k) z).1 = z := by
    simpa [c] using ConcreteCategory.congr_hom (NatTrans.congr_app hp (op k)) z
  obtain ⟨m, hm, h, w, hw⟩ := (p.app (op k) z).2
  exact ⟨m, hm, h, w, hw.trans hval⟩

/-! ### 6. Unbounded family of pullback unifiers and Bova-Cabrer pigeonhole obstruction -/

private def vX2 : Vertices (C 2) := fun _ => (false, false)
private def vX1 : Vertices (C 1) := fun _ => (false, false)
private def vA2 : Vertices (C 2) := ![((false, false)), ((false, true))]
private def vA1 : Vertices (C 1) := fun _ => (false, false)
private def vB2 : Vertices (C 2) := fun _ => (true, false)
private def vB1 : Vertices (C 1) := fun _ => (false, true)

private def isTopV (b : Bool × Bool) : Bool := b.1 && b.2
private def isBotV (b : Bool × Bool) : Bool := !b.1 && !b.2

private def bitWt (b : Bool × Bool) : ℕ :=
  (if b.1 then 1 else 0) + (if b.2 then 1 else 0)

private lemma bitWt_mono : ∀ {x y : Bool × Bool}, x ≤ y → bitWt x ≤ bitWt y := by decide
private lemma bitWt_strictMono : ∀ {x y : Bool × Bool}, x ≤ y → x ≠ y → bitWt x < bitWt y := by
  decide
private lemma bitWt_rev : ∀ x : Bool × Bool, bitWt (!x.2, !x.1) + bitWt x = 2 := by decide
private lemma isTopV_mono : ∀ {x y : Bool × Bool}, x ≤ y → isTopV x = true → isTopV y = true := by
  decide
private lemma isBotV_anti : ∀ {x y : Bool × Bool}, x ≤ y → isBotV y = true → isBotV x = true := by
  decide
private lemma isTopV_of_mid_lt :
    ∀ {x y : Bool × Bool}, x ≤ y → x ≠ y → isTopV x = false → isBotV x = false →
      isTopV y = true := by decide
private lemma not_top_and_bot : ∀ x : Bool × Bool, ¬ (isTopV x = true ∧ isBotV x = true) := by
  decide

private def weightV {n : ℕ} (w : Vertices (C n)) : ℕ :=
  ∑ i : Fin n, bitWt (w i)

private lemma weightV_strictMono {n : ℕ} {w₁ w₂ : Vertices (C n)} (h : w₁ < w₂) :
    weightV w₁ < weightV w₂ := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
  have hex : ∃ i : Fin n, w₁ i ≠ w₂ i := by
    by_contra hall
    exact hne (funext fun i => by_contra fun hni => hall ⟨i, hni⟩)
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_lt_sum (fun i _ => bitWt_mono (hle i))
    ⟨i₀, Finset.mem_univ i₀, bitWt_strictMono (hle i₀) hi₀⟩

private lemma weightV_reverse {n : ℕ} (w : Vertices (C n)) :
    weightV (reverse (C n) w) + weightV w = 2 * n := by
  unfold weightV
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin n, bitWt (reverse (C n) w i) + bitWt (w i) = 2 := fun i =>
    bitWt_rev (w i)
  simp [hterm, mul_comm]

private noncomputable def tagOf {n : ℕ} (w : Vertices (C n)) : Fin 5 :=
  let sTop := Finset.univ.filter fun i : Fin n => isTopV (w i)
  let sBot := Finset.univ.filter fun i : Fin n => isBotV (w i)
  if hT : sTop.Nonempty then
    if hB : sBot.Nonempty then
      if weightV w < n then 1
      else if n < weightV w then 3
      else if sTop.min' hT < sBot.min' hB then 1 else 3
    else 4
  else if sBot.Nonempty then 0 else 2

private lemma hasTop_reverse {n : ℕ} (w : Vertices (C n)) :
    (Finset.univ.filter fun i : Fin n => isTopV (reverse (C n) w i)) =
      (Finset.univ.filter fun i : Fin n => isBotV (w i)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp [reverse, isTopV, isBotV]
  cases (w i).1 <;> cases (w i).2 <;> rfl

private lemma hasBot_reverse {n : ℕ} (w : Vertices (C n)) :
    (Finset.univ.filter fun i : Fin n => isBotV (reverse (C n) w i)) =
      (Finset.univ.filter fun i : Fin n => isTopV (w i)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp [reverse, isTopV, isBotV]
  cases (w i).1 <;> cases (w i).2 <;> rfl

private lemma tagOf_reverse {n : ℕ} (w : Vertices (C n)) :
    tagOf (reverse (C n) w) =
      match tagOf w with
      | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 0 := by
  unfold tagOf
  rw [hasTop_reverse, hasBot_reverse]
  set sT := Finset.univ.filter fun i : Fin n => isTopV (w i)
  set sB := Finset.univ.filter fun i : Fin n => isBotV (w i)
  by_cases hT : sT.Nonempty <;> by_cases hB : sB.Nonempty
  · have hw := weightV_reverse w
    have hTne : sT.min' hT ≠ sB.min' hB := by
      intro heq
      have m1 : isTopV (w (sT.min' hT)) = true :=
        (Finset.mem_filter.mp (Finset.min'_mem sT hT)).2
      have m2' : sT.min' hT ∈ sB := heq ▸ Finset.min'_mem sB hB
      have m2 : isBotV (w (sT.min' hT)) = true :=
        (Finset.mem_filter.mp m2').2
      exact not_top_and_bot (w (sT.min' hT)) ⟨m1, m2⟩
    simp only [hT, hB, ↓reduceDIte]
    by_cases hlt : weightV w < n
    · have hgt : n < weightV (reverse (C n) w) := by omega
      have hnotlt : ¬ weightV (reverse (C n) w) < n := by omega
      simp [hlt, hgt, hnotlt]
    · by_cases hgt : n < weightV w
      · have hlt' : weightV (reverse (C n) w) < n := by omega
        simp [hlt, hgt, hlt']
      · have heq : weightV w = n := by omega
        have heq' : weightV (reverse (C n) w) = n := by omega
        have hnotlt' : ¬ weightV (reverse (C n) w) < n := by omega
        have hnotgt' : ¬ n < weightV (reverse (C n) w) := by omega
        simp only [hlt, hgt, hnotlt', hnotgt', ↓reduceIte]
        rcases lt_or_gt_of_ne hTne with h1 | h2
        · have hnot : ¬ sB.min' hB < sT.min' hT := not_lt.mpr (le_of_lt h1)
          simp [h1, hnot]
        · have hnot : ¬ sT.min' hT < sB.min' hB := not_lt.mpr (le_of_lt h2)
          simp [h2, hnot]
  · simp [hT, hB]
  · simp [hT, hB]
  · simp [hT, hB]

private def val2OfTag : Fin 5 → Vertices (C 2)
  | 0 => vX2
  | 1 => vA2
  | 2 => vB2
  | 3 => reverse (C 2) vA2
  | 4 => reverse (C 2) vX2

private def val1OfTag : Fin 5 → Vertices (C 1)
  | 0 => vX1
  | 1 => vA1
  | 2 => vB1
  | 3 => reverse (C 1) vA1
  | 4 => reverse (C 1) vX1

private lemma tag_mono_step {n : ℕ} {w₁ w₂ : Vertices (C n)} (h : w₁ ≤ w₂) :
    (tagOf w₁ = 0) ∨ (tagOf w₂ = 4) ∨ (tagOf w₁ = tagOf w₂) ∨
      (tagOf w₁ = 1 ∧ tagOf w₂ = 3) := by
  by_cases heq : w₁ = w₂
  · subst heq; exact Or.inr (Or.inr (Or.inl rfl))
  have hlt : w₁ < w₂ := lt_of_le_of_ne h heq
  have hwlt : weightV w₁ < weightV w₂ := weightV_strictMono hlt
  have hT12 : (Finset.univ.filter fun i : Fin n => isTopV (w₁ i)).Nonempty →
      (Finset.univ.filter fun i : Fin n => isTopV (w₂ i)).Nonempty := by
    rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, isTopV_mono (h i) (Finset.mem_filter.mp hi).2⟩⟩
  have hB21 : (Finset.univ.filter fun i : Fin n => isBotV (w₂ i)).Nonempty →
      (Finset.univ.filter fun i : Fin n => isBotV (w₁ i)).Nonempty := by
    rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, isBotV_anti (h i) (Finset.mem_filter.mp hi).2⟩⟩
  by_cases ht1 : (Finset.univ.filter fun i : Fin n => isTopV (w₁ i)).Nonempty <;>
    by_cases hb1 : (Finset.univ.filter fun i : Fin n => isBotV (w₁ i)).Nonempty
  · have ht2 : (Finset.univ.filter fun i : Fin n => isTopV (w₂ i)).Nonempty := hT12 ht1
    by_cases hb2 : (Finset.univ.filter fun i : Fin n => isBotV (w₂ i)).Nonempty
    · have hcase1 : tagOf w₁ = 1 ∨ tagOf w₁ = 3 := by
        unfold tagOf
        simp only [ht1, hb1, ↓reduceDIte]
        split_ifs <;> simp
      have hcase2 : tagOf w₂ = 1 ∨ tagOf w₂ = 3 := by
        unfold tagOf
        simp only [ht2, hb2, ↓reduceDIte]
        split_ifs <;> simp
      rcases hcase1 with h1 | h1 <;> rcases hcase2 with h2 | h2
      · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
      · exfalso
        have hw1 : n ≤ weightV w₁ := by
          by_contra hlt1
          have h1' : tagOf w₁ = 1 := by
            unfold tagOf
            have hlt1' : weightV w₁ < n := by omega
            simp only [ht1, hb1, ↓reduceDIte, hlt1', ↓reduceIte]
          rw [h1'] at h1; cases h1
        have hw2 : n < weightV w₂ := by omega
        have h2' : tagOf w₂ = 3 := by
          unfold tagOf
          have hnot : ¬ weightV w₂ < n := by omega
          simp only [ht2, hb2, ↓reduceDIte, hnot, hw2, ↓reduceIte]
        rw [h2'] at h2; cases h2
      · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
    · right; left
      unfold tagOf
      simp only [ht2, hb2, ↓reduceDIte]
  · have ht2 : (Finset.univ.filter fun i : Fin n => isTopV (w₂ i)).Nonempty := hT12 ht1
    have hb2 : ¬ (Finset.univ.filter fun i : Fin n => isBotV (w₂ i)).Nonempty := fun h => hb1 (hB21 h)
    right; left
    unfold tagOf
    simp only [ht2, hb2, ↓reduceDIte]
  · left
    unfold tagOf
    simp only [ht1, hb1, ↓reduceDIte, ↓reduceIte]
  · have hb2 : ¬ (Finset.univ.filter fun i : Fin n => isBotV (w₂ i)).Nonempty := fun h => hb1 (hB21 h)
    have ht2 : (Finset.univ.filter fun i : Fin n => isTopV (w₂ i)).Nonempty := by
      have hex : ∃ i : Fin n, w₁ i ≠ w₂ i := by
        by_contra hall
        exact heq (funext fun i => by_contra fun hni => hall ⟨i, hni⟩)
      obtain ⟨i, hi⟩ := hex
      have hnt1 : isTopV (w₁ i) = false := by
        cases htop : isTopV (w₁ i) with
        | false => rfl
        | true => exact (ht1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, htop⟩⟩).elim
      have hnb1 : isBotV (w₁ i) = false := by
        cases hbot : isBotV (w₁ i) with
        | false => rfl
        | true => exact (hb1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbot⟩⟩).elim
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, isTopV_of_mid_lt (h i) hi hnt1 hnb1⟩⟩
    right; left
    unfold tagOf
    simp only [ht2, hb2, ↓reduceDIte]

private lemma val2_le_zero : ∀ t : Fin 5, val2OfTag 0 ≤ val2OfTag t := fun t i => by
  fin_cases t <;> fin_cases i <;> decide
private lemma val2_le_four : ∀ t : Fin 5, val2OfTag t ≤ val2OfTag 4 := fun t i => by
  fin_cases t <;> fin_cases i <;> decide
private lemma val2_one_le_three : val2OfTag 1 ≤ val2OfTag 3 := fun i => by
  fin_cases i <;> decide
private lemma val1_le_zero : ∀ t : Fin 5, val1OfTag 0 ≤ val1OfTag t := fun t i => by
  fin_cases t <;> fin_cases i <;> decide
private lemma val1_le_four : ∀ t : Fin 5, val1OfTag t ≤ val1OfTag 4 := fun t i => by
  fin_cases t <;> fin_cases i <;> decide
private lemma val1_one_le_three : val1OfTag 1 ≤ val1OfTag 3 := fun i => by
  fin_cases i; decide

private noncomputable def alphaMap (n : ℕ) : C n ⟶ C 2 where
  map :=
    ⟨fun w => val2OfTag (tagOf w), by
      intro w₁ w₂ h
      dsimp only
      rcases tag_mono_step h with h0 | h4 | heq | ⟨h1, h3⟩
      · rw [h0]; exact val2_le_zero _
      · rw [h4]; exact val2_le_four _
      · rw [heq]
      · rw [h1, h3]; exact val2_one_le_three⟩
  respects w := by
    change val2OfTag (tagOf (reverse (C n) w)) = reverse (C 2) (val2OfTag (tagOf w))
    rw [tagOf_reverse w]
    generalize tagOf w = t
    fin_cases t <;> funext i <;> fin_cases i <;> rfl

private noncomputable def betaMap (n : ℕ) : C n ⟶ C 1 where
  map :=
    ⟨fun w => val1OfTag (tagOf w), by
      intro w₁ w₂ h
      dsimp only
      rcases tag_mono_step h with h0 | h4 | heq | ⟨h1, h3⟩
      · rw [h0]; exact val1_le_zero _
      · rw [h4]; exact val1_le_four _
      · rw [heq]
      · rw [h1, h3]; exact val1_one_le_three⟩
  respects w := by
    change val1OfTag (tagOf (reverse (C n) w)) = reverse (C 1) (val1OfTag (tagOf w))
    rw [tagOf_reverse w]
    generalize tagOf w = t
    fin_cases t <;> funext i <;> fin_cases i <;> rfl

private lemma alpha_f_eq_beta_g (n : ℕ) : alphaMap n ≫ fMap = betaMap n ≫ gMap := by
  apply hom_ext; intro w
  change fMap.map (val2OfTag (tagOf w)) = gMap.map (val1OfTag (tagOf w))
  generalize tagOf w = t
  fin_cases t <;> funext i <;> fin_cases i <;> rfl

private def basisVec (n : ℕ) (j : Fin n) : Vertices (C n) :=
  fun i => if i = j then (true, true) else (false, false)

private lemma basisVec_le_reverse {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    basisVec n i ≤ reverse (C n) (basisVec n j) := by
  intro k
  by_cases h1 : k = i <;> by_cases h2 : k = j
  · subst h1; exact (hne h2).elim
  · simp [basisVec, reverse, h1, hne]
  · simp [basisVec, reverse, h2, hne.symm]
  · simp [basisVec, reverse, h1, h2]

private lemma alphaMap_basisVec {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    (alphaMap n).map (basisVec n j) = vA2 := by
  have hT : (Finset.univ.filter fun i : Fin n => isTopV (basisVec n j i)).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [basisVec, isTopV]⟩⟩
  have hk : ∃ k : Fin n, k ≠ j := by
    by_cases hj : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = j.val := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = j.val := congrArg Fin.val h; omega⟩
  obtain ⟨k, hkj⟩ := hk
  have hB : (Finset.univ.filter fun i : Fin n => isBotV (basisVec n j i)).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by simp [basisVec, isBotV, hkj]⟩⟩
  have hw : weightV (basisVec n j) = 2 := by
    unfold weightV
    rw [Finset.sum_eq_single j]
    · simp [basisVec, bitWt]
    · intro i _ hij; simp [basisVec, bitWt, hij]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have htag : tagOf (basisVec n j) = 1 := by
    unfold tagOf
    simp only [hT, hB, ↓reduceDIte, hw, show (2 : ℕ) < n by omega, ↓reduceIte]
  change val2OfTag (tagOf (basisVec n j)) = vA2
  rw [htag]; rfl

private lemma no_fixed_above_vA2_bool :
    ∀ (u0 u1 v0 : Bool × Bool),
      (false, true) ≤ u1 →
      (!u0.2, !u0.1) = u0 →
      (!u1.2, !u1.1) = u1 →
      (u0.1 && (u0.2 || u1.1), u0.2 || (u0.1 && u1.2)) = (v0.1 || v0.2, v0.1 && v0.2) →
      False := by decide

private lemma no_fixed_above_vA2 {u : Vertices (C 2)} {v : Vertices (C 1)}
    (hle : vA2 ≤ u) (hfu : reverse (C 2) u = u)
    (heq : fMap.map u = gMap.map v) : False :=
  no_fixed_above_vA2_bool (u 0) (u 1) (v 0) (hle 1) (congrFun hfu 0) (congrFun hfu 1) (congrFun heq 0)

/-! ### 7. Embedding pullback unifiers into `((ihom X).obj Y)` and main contradiction -/

private noncomputable def loopOf (n : ℕ) : ((ihom X).obj Y).obj (op (C n)) where
  app m φ := TypeCat.ofHom fun x => match x with
    | .left τ h => .left (φ.unop ≫ alphaMap n) τ h
    | .mid => .mid (φ.unop ≫ alphaMap n ≫ fMap)
    | .right σ h => .right (φ.unop ≫ betaMap n) σ h
  naturality {m₁ m₂} ψ φ := by
    ext x
    cases x with
    | left τ h =>
      change (match xMapFun ψ.unop (XObj.left τ h) with
        | .left τ' h' => YObj.left ((ψ.unop ≫ φ.unop) ≫ alphaMap n) τ' h'
        | .mid => YObj.mid ((ψ.unop ≫ φ.unop) ≫ alphaMap n ≫ fMap)
        | .right σ' h' => YObj.right ((ψ.unop ≫ φ.unop) ≫ betaMap n) σ' h') =
        yMapFun ψ.unop (YObj.left (φ.unop ≫ alphaMap n) τ h)
      dsimp [xMapFun, yMapFun]
      by_cases h1 : ψ.unop ≫ τ = constR m₂.unop
      · simp [h1, Category.assoc]
      · simp [h1, Category.assoc]
    | mid =>
      change YObj.mid ((ψ.unop ≫ φ.unop) ≫ alphaMap n ≫ fMap) =
        YObj.mid (ψ.unop ≫ (φ.unop ≫ alphaMap n ≫ fMap))
      simp [Category.assoc]
    | right σ h =>
      change (match xMapFun ψ.unop (XObj.right σ h) with
        | .left τ' h' => YObj.left ((ψ.unop ≫ φ.unop) ≫ alphaMap n) τ' h'
        | .mid => YObj.mid ((ψ.unop ≫ φ.unop) ≫ alphaMap n ≫ fMap)
        | .right σ' h' => YObj.right ((ψ.unop ≫ φ.unop) ≫ betaMap n) σ' h') =
        yMapFun ψ.unop (YObj.right (φ.unop ≫ betaMap n) σ h)
      dsimp [xMapFun, yMapFun]
      by_cases h1 : ψ.unop ≫ σ = constR m₂.unop
      · simp [h1, Category.assoc, alpha_f_eq_beta_g]
      · simp [h1, Category.assoc]

private lemma extract_unifier {n m : ℕ} (h : C n ⟶ C m)
    (ψ : ((ihom X).obj Y).obj (op (C m)))
    (hfac : ((ihom X).obj Y).map h.op ψ = loopOf n) :
    ∃ (u : C m ⟶ C 2) (v : C m ⟶ C 1),
      h ≫ u = alphaMap n ∧ h ≫ v = betaMap n ∧ u ≫ fMap = v ≫ gMap := by
  let xLm : X.obj (op (C (m + 1))) := XObj.left (lastMap m) (lastMap_ne_constR m)
  let xRm : X.obj (op (C (m + 1))) := XObj.right (lastMap m) (lastMap_ne_constR m)
  let xLn : X.obj (op (C (n + 1))) := XObj.left (lastMap n) (lastMap_ne_constR n)
  let xRn : X.obj (op (C (n + 1))) := XObj.right (lastMap n) (lastMap_ne_constR n)
  let yL : YObj (C (m + 1)) := ψ.app (op (C (m + 1))) (initMap m).op xLm
  let yR : YObj (C (m + 1)) := ψ.app (op (C (m + 1))) (initMap m).op xRm
  have hliftL : yMapFun (liftMap h) yL =
      YObj.left (initMap n ≫ alphaMap n) (lastMap n) (lastMap_ne_constR n) := by
    have hnat := ConcreteCategory.congr_hom (ψ.naturality (liftMap h).op (initMap m).op) xLm
    have hx : X.map (liftMap h).op xLm = xLn := by
      change xMapFun (liftMap h) (XObj.left (lastMap m) (lastMap_ne_constR m)) = xLn
      simp [xMapFun, xLn, liftMap_lastMap, lastMap_ne_constR]
    have hcomp : (initMap m).op ≫ (liftMap h).op = (initMap n ≫ h).op := by
      change (liftMap h ≫ initMap m).op = (initMap n ≫ h).op
      rw [liftMap_initMap]
    have hev := congrArg (fun t : ((ihom X).obj Y).obj (op (C n)) =>
      t.app (op (C (n + 1))) (initMap n).op xLn) hfac
    dsimp [loopOf, xLn] at hev
    change ψ.app (op (C (n + 1))) (h.op ≫ (initMap n).op) xLn = _ at hev
    have hcomp2 : h.op ≫ (initMap n).op = (initMap n ≫ h).op := rfl
    rw [hcomp2] at hev
    change ψ.app (op (C (n + 1))) ((initMap m).op ≫ (liftMap h).op) (X.map (liftMap h).op xLm) =
      yMapFun (liftMap h) yL at hnat
    rw [hx, hcomp] at hnat
    exact hnat.symm.trans hev
  have hliftR : yMapFun (liftMap h) yR =
      YObj.right (initMap n ≫ betaMap n) (lastMap n) (lastMap_ne_constR n) := by
    have hnat := ConcreteCategory.congr_hom (ψ.naturality (liftMap h).op (initMap m).op) xRm
    have hx : X.map (liftMap h).op xRm = xRn := by
      change xMapFun (liftMap h) (XObj.right (lastMap m) (lastMap_ne_constR m)) = xRn
      simp [xMapFun, xRn, liftMap_lastMap, lastMap_ne_constR]
    have hcomp : (initMap m).op ≫ (liftMap h).op = (initMap n ≫ h).op := by
      change (liftMap h ≫ initMap m).op = (initMap n ≫ h).op
      rw [liftMap_initMap]
    have hev := congrArg (fun t : ((ihom X).obj Y).obj (op (C n)) =>
      t.app (op (C (n + 1))) (initMap n).op xRn) hfac
    dsimp [loopOf, xRn] at hev
    change ψ.app (op (C (n + 1))) (h.op ≫ (initMap n).op) xRn = _ at hev
    have hcomp2 : h.op ≫ (initMap n).op = (initMap n ≫ h).op := rfl
    rw [hcomp2] at hev
    change ψ.app (op (C (n + 1))) ((initMap m).op ≫ (liftMap h).op) (X.map (liftMap h).op xRm) =
      yMapFun (liftMap h) yR at hnat
    rw [hx, hcomp] at hnat
    exact hnat.symm.trans hev
  rcases hyL : yL with ⟨ψ₁, τ₁, hτ₁⟩ | b₁ | ⟨β₁, σ₁, hσ₁⟩
  · rcases hyR : yR with ⟨α₂, τ₂, hτ₂⟩ | b₂ | ⟨ψ₂, σ₂, hσ₂⟩
    · exfalso; rw [hyR] at hliftR; dsimp [yMapFun] at hliftR; split_ifs at hliftR
    · exfalso; rw [hyR] at hliftR; cases hliftR
    · have hψ₁ : liftMap h ≫ ψ₁ = initMap n ≫ alphaMap n := by
        rw [hyL] at hliftL; dsimp [yMapFun] at hliftL
        split_ifs at hliftL with hc
        exact (YObj.left.inj hliftL).1
      have hψ₂ : liftMap h ≫ ψ₂ = initMap n ≫ betaMap n := by
        rw [hyR] at hliftR; dsimp [yMapFun] at hliftR
        split_ifs at hliftR with hc
        exact (YObj.right.inj hliftR).1
      have hmidL : yMapFun (faceR m) yL = ψ.app (op (C m)) (𝟙 (op (C m))) XObj.mid := by
        have hnat := ConcreteCategory.congr_hom (ψ.naturality (faceR m).op (initMap m).op) xLm
        have hx : X.map (faceR m).op xLm = XObj.mid := by
          change xMapFun (faceR m) (XObj.left (lastMap m) (lastMap_ne_constR m)) = XObj.mid
          simp [xMapFun, faceR_lastMap]
        have hcomp : (initMap m).op ≫ (faceR m).op = 𝟙 (op (C m)) := by
          change (faceR m ≫ initMap m).op = (𝟙 (C m)).op
          rw [faceR_initMap]
        change ψ.app (op (C m)) ((initMap m).op ≫ (faceR m).op) (X.map (faceR m).op xLm) =
          yMapFun (faceR m) yL at hnat
        rw [hx, hcomp] at hnat
        exact hnat.symm
      have hmidR : yMapFun (faceR m) yR = ψ.app (op (C m)) (𝟙 (op (C m))) XObj.mid := by
        have hnat := ConcreteCategory.congr_hom (ψ.naturality (faceR m).op (initMap m).op) xRm
        have hx : X.map (faceR m).op xRm = XObj.mid := by
          change xMapFun (faceR m) (XObj.right (lastMap m) (lastMap_ne_constR m)) = XObj.mid
          simp [xMapFun, faceR_lastMap]
        have hcomp : (initMap m).op ≫ (faceR m).op = 𝟙 (op (C m)) := by
          change (faceR m ≫ initMap m).op = (𝟙 (C m)).op
          rw [faceR_initMap]
        change ψ.app (op (C m)) ((initMap m).op ≫ (faceR m).op) (X.map (faceR m).op xRm) =
          yMapFun (faceR m) yR at hnat
        rw [hx, hcomp] at hnat
        exact hnat.symm
      have hmidEq : yMapFun (faceR m) (YObj.left ψ₁ τ₁ hτ₁) =
          yMapFun (faceR m) (YObj.right ψ₂ σ₂ hσ₂) := by
        rw [← hyL, ← hyR, hmidL, hmidR]
      dsimp [yMapFun] at hmidEq
      have hfg : (faceR m ≫ ψ₁) ≫ fMap = (faceR m ≫ ψ₂) ≫ gMap := by
        split_ifs at hmidEq with hc1 hc2
        exact YObj.mid.inj hmidEq
      refine ⟨faceR m ≫ ψ₁, faceR m ≫ ψ₂, ?_, ?_, hfg⟩
      · rw [← Category.assoc, ← faceR_liftMap, Category.assoc, hψ₁, ← Category.assoc,
          faceR_initMap, Category.id_comp]
      · rw [← Category.assoc, ← faceR_liftMap, Category.assoc, hψ₂, ← Category.assoc,
          faceR_initMap, Category.id_comp]
  · exfalso; rw [hyL] at hliftL; cases hliftL
  · exfalso; rw [hyL] at hliftL; dsimp [yMapFun] at hliftL; split_ifs at hliftL

private lemma le_fixed_of_le_reverse :
    ∀ x : Bool × Bool, x ≤ (!x.2, !x.1) → x ≤ (if x.1 then (true, false) else (false, true)) := by
  decide

private lemma not_isFinitelyPresentable_ihom :
    ¬ IsFinitelyPresentable.{0} ((ihom X).obj Y) := by
  intro hFP
  have : IsFinitelyPresentable.{0} ((ihom X).obj Y) := hFP
  obtain ⟨N, hN⟩ := exists_dim_bound (F := (ihom X).obj Y)
  let n : ℕ := 4 ^ N + 3
  have hn3 : 3 ≤ n := Nat.le_add_left 3 (4 ^ N)
  obtain ⟨m, hm, h, ψ, hfac⟩ := hN (C n) (loopOf n)
  obtain ⟨u, v, hu, hv, hfg⟩ := extract_unifier h ψ hfac
  have hinj : Function.Injective (fun j : Fin n => h.map (basisVec n j)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hle_rev : h.map (basisVec n i) ≤ reverse (C m) (h.map (basisVec n i)) := by
      calc h.map (basisVec n i)
          ≤ h.map (reverse (C n) (basisVec n j)) := h.map.monotone (basisVec_le_reverse hne)
        _ = reverse (C m) (h.map (basisVec n j)) := h.respects _
        _ = reverse (C m) (h.map (basisVec n i)) := by rw [hij]
    let c : Vertices (C m) :=
      fun k => if (h.map (basisVec n i) k).1 then (true, false) else (false, true)
    have hzc : h.map (basisVec n i) ≤ c := fun k => le_fixed_of_le_reverse _ (hle_rev k)
    have hc_fix : reverse (C m) c = c := by
      funext k
      dsimp [c, reverse]
      cases (h.map (basisVec n i) k).1 <;> rfl
    have hu_le : vA2 ≤ u.map c := by
      have ha : vA2 = u.map (h.map (basisVec n i)) := by
        rw [← alphaMap_basisVec hn3 i, ← hu]; rfl
      rw [ha]
      exact u.map.monotone hzc
    have hu_fix : reverse (C 2) (u.map c) = u.map c := by
      rw [← u.respects c, hc_fix]
    have hfg_c : fMap.map (u.map c) = gMap.map (v.map c) :=
      congrArg (fun t : C m ⟶ C 1 => t.map c) hfg
    exact no_fixed_above_vA2 hu_le hu_fix hfg_c
  have hcard : Fintype.card (Fin n) ≤ Fintype.card (Vertices (C m)) :=
    Fintype.card_le_of_injective _ hinj
  have hcardV : Fintype.card (Vertices (C m)) = 4 ^ m := by
    simp [Vertices, C]
  rw [Fintype.card_fin, hcardV] at hcard
  have hpow : 4 ^ m ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) hm
  omega

end OMA.P_mo_490927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490927.main) := by
  intro h
  exact OMA.P_mo_490927.not_isFinitelyPresentable_ihom
    (h OMA.P_mo_490927.X OMA.P_mo_490927.Y
      OMA.P_mo_490927.isFinitelyPresentable_X
      OMA.P_mo_490927.isFinitelyPresentable_Y)
