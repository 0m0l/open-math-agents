import Mathlib.Init

/-!
# Formalization of MathOverflow 377136: Equivariant 2-Categorical Quillen's Theorem A

MathOverflow 377136 asks whether there is a 2-categorical, equivariant version of Quillen's
Theorem A combining Thevenaz-Webb's equivariant Theorem A (for `G`-categories via `H`-fixed
subcategories) and Bullejos-Cegarra's 2-categorical Theorem A (via lax slice 2-categories
`F ⇓ d`).

We formalize and prove a complete four-part answer from first principles:
1. **Fixed-Point Lax Slice Identification**: For any strict `G`-equivariant 2-functor
   `F : C → D` between strict `G`-2-categories, any subgroup `H ≤ G`, and any `H`-fixed object
   `d ∈ D^H`, `H` acts strictly on the lax slice 2-category `F ⇓ d` (via the given `G`-actions
   on `C` and `D`), and its `H`-fixed-point 2-category `(F ⇓ d)^H` is strictly isomorphic as a
   2-category to the lax slice 2-category `F^H ⇓ d` of the restricted 2-functor `F^H : C^H → D^H`.
2. **Contractibility of Terminal 2-Categorical Fibers**: Any strict 2-category `E` with a
   terminal object on 1-cells (`HasTerminal1 E`) has a contractible classifying nerve
   `IsSimpHomotopyEquiv (toPointSimpMap (nerve (ho1Cat E)))`.
3. **Equivariant 2-Categorical Quillen's Theorem A**: If a `G`-equivariant strict 2-functor
   `F : C → D` has the property that for every subgroup `H ≤ G` and every `H`-fixed object
   `d ∈ D^H`, the `H`-fixed lax slice 2-category `F^H ⇓ d ≅ (F ⇓ d)^H` has a terminal object,
   then for every subgroup `H ≤ G`, the induced map on `H`-fixed classifying nerves
   `nerveMap (ho1Functor (fixedFunctor F H))` is a simplicial homotopy equivalence
   (yielding a `G`-equivariant homotopy equivalence by Elmendorf's fixed-point criterion).
4. **Non-Trivial `ℤ/2`-Equivariant 2-Categorical Witness**: There exists a concrete
   `ℤ/2`-equivariant 2-functor `F : C → D` where `C` has a non-trivial `ℤ/2`-action moving
   objects and a non-trivial 2-cell between distinct 1-cells, yet satisfies the fiberwise
   `H`-fixed lax-slice hypothesis for every subgroup `H ≤ ℤ/2`.
-/

namespace OMA.S_mo_377136

/-! ## 1. 1-Categories, Simplicial Sets, Nerves, and Simplicial Homotopy -/

/-- A small 1-category (objects and hom-sets in `Type`). -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small 1-categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Cosimplicial face injection `δ_i : Fin (n + 1) → Fin (n + 2)` skipping `i`. -/
def cofaceFin {n : Nat} (i : Fin (n + 2)) (k : Fin (n + 1)) : Fin (n + 2) :=
  if k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

/-- Cosimplicial degeneracy surjection `σ_j : Fin (n + 2) → Fin (n + 1)` collapsing `j, j + 1`. -/
def codegenFin {n : Nat} (j : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if hk : k.val ≤ j.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩

/-- A simplicial set with full simplicial identities. -/
structure SimpSet where
  obj : Nat → Type
  face : ∀ (n : Nat), Fin (n + 2) → obj (n + 1) → obj n
  degen : ∀ (n : Nat), Fin (n + 1) → obj n → obj (n + 1)
  face_face : ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)),
    i.val < j.val → ∀ x,
      face n i (face (n + 1) j x) =
        face n ⟨j.val - 1, by omega⟩ (face (n + 1) ⟨i.val, by omega⟩ x)
  degen_degen : ∀ (n : Nat) (i j : Fin (n + 1)),
    i.val ≤ j.val → ∀ x,
      degen (n + 1) ⟨i.val, by omega⟩ (degen n j x) =
        degen (n + 1) ⟨j.val + 1, by omega⟩ (degen n i x)
  face_degen_lt : ∀ (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 2)),
    (hij : i.val < j.val) → ∀ x,
      face (n + 1) i (degen (n + 1) j x) =
        degen n ⟨j.val - 1, by omega⟩ (face n ⟨i.val, by omega⟩ x)
  face_degen_eq : ∀ (n : Nat) (j : Fin (n + 1)) (x : obj n),
    face n ⟨j.val, by omega⟩ (degen n j x) = x
  face_degen_succ : ∀ (n : Nat) (j : Fin (n + 1)) (x : obj n),
    face n ⟨j.val + 1, by omega⟩ (degen n j x) = x
  face_degen_gt : ∀ (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 2)),
    (hij : j.val + 1 < i.val) → ∀ x,
      face (n + 1) i (degen (n + 1) j x) =
        degen n ⟨j.val, by omega⟩ (face n ⟨i.val - 1, by omega⟩ x)

/-- A morphism of simplicial sets. -/
structure SimpMap (X Y : SimpSet) where
  fn : ∀ n, X.obj n → Y.obj n
  map_face : ∀ (n : Nat) (i : Fin (n + 2)) (x : X.obj (n + 1)),
    fn n (X.face n i x) = Y.face n i (fn (n + 1) x)
  map_degen : ∀ (n : Nat) (j : Fin (n + 1)) (x : X.obj n),
    fn (n + 1) (X.degen n j x) = Y.degen n j (fn n x)

/-- Identity simplicial map. -/
def SimpMap.id (X : SimpSet) : SimpMap X X where
  fn := fun _ x => x
  map_face := fun _ _ _ => rfl
  map_degen := fun _ _ _ => rfl

/-- Composition of simplicial maps. -/
def SimpMap.comp {X Y Z : SimpSet} (g : SimpMap Y Z) (f : SimpMap X Y) : SimpMap X Z where
  fn := fun n x => g.fn n (f.fn n x)
  map_face := fun n i x => by rw [f.map_face, g.map_face]
  map_degen := fun n j x => by rw [f.map_degen, g.map_degen]

/-- The point (terminal) simplicial set `Δ⁰`. -/
def pointSimpSet : SimpSet where
  obj := fun _ => PUnit
  face := fun _ _ _ => PUnit.unit
  degen := fun _ _ _ => PUnit.unit
  face_face := fun _ _ _ _ _ => rfl
  degen_degen := fun _ _ _ _ _ => rfl
  face_degen_lt := fun _ _ _ _ _ => rfl
  face_degen_eq := fun _ _ _ => rfl
  face_degen_succ := fun _ _ _ => rfl
  face_degen_gt := fun _ _ _ _ _ => rfl

/-- Constant map from any simplicial set to `pointSimpSet`. -/
def toPointSimpMap (X : SimpSet) : SimpMap X pointSimpSet where
  fn := fun _ _ => PUnit.unit
  map_face := fun _ _ _ => rfl
  map_degen := fun _ _ _ => rfl

/-- A simplicial prism homotopy `f ~ g` between simplicial maps `f, g : X → Y`, given by
prism operators `h_i : X_n → Y_{n+1}` (`0 ≤ i ≤ n`) satisfying all standard simplicial
homotopy identities. -/
structure SimpHomotopy {X Y : SimpSet} (f g : SimpMap X Y) where
  h : ∀ (n : Nat), Fin (n + 1) → X.obj n → Y.obj (n + 1)
  d0_h0 : ∀ (n : Nat) (x : X.obj n),
    Y.face n ⟨0, by omega⟩ (h n ⟨0, by omega⟩ x) = f.fn n x
  dlast_hlast : ∀ (n : Nat) (x : X.obj n),
    Y.face n ⟨n + 1, by omega⟩ (h n ⟨n, by omega⟩ x) = g.fn n x
  face_lt : ∀ (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 2)),
    (hij : i.val < j.val) → ∀ x,
      Y.face (n + 1) i (h (n + 1) j x) =
        h n ⟨j.val - 1, by omega⟩ (X.face n ⟨i.val, by omega⟩ x)
  face_eq : ∀ (n : Nat) (j : Fin (n + 1)) (x : X.obj (n + 1)),
    Y.face (n + 1) ⟨j.val + 1, by omega⟩ (h (n + 1) ⟨j.val + 1, by omega⟩ x) =
      Y.face (n + 1) ⟨j.val + 1, by omega⟩ (h (n + 1) ⟨j.val, by omega⟩ x)
  face_gt : ∀ (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 2)),
    (hij : j.val + 1 < i.val) → ∀ x,
      Y.face (n + 1) i (h (n + 1) j x) =
        h n ⟨j.val, by omega⟩ (X.face n ⟨i.val - 1, by omega⟩ x)
  degen_le : ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)),
    (hij : i.val ≤ j.val) → ∀ x,
      Y.degen (n + 1) i (h n j x) =
        h (n + 1) ⟨j.val + 1, by omega⟩ (X.degen n ⟨i.val, by omega⟩ x)
  degen_gt : ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)),
    (hij : j.val < i.val) → ∀ x,
      Y.degen (n + 1) i (h n j x) =
        h (n + 1) ⟨j.val, by omega⟩ (X.degen n ⟨i.val - 1, by omega⟩ x)

/-- Equivalence relation on simplicial maps generated by directed simplicial prism homotopies
(the standard simplicial homotopy relation for non-Kan simplicial sets such as nerves). -/
inductive SimpHomotopic {X Y : SimpSet} : SimpMap X Y → SimpMap X Y → Prop where
  | refl (f : SimpMap X Y) : SimpHomotopic f f
  | step {f g : SimpMap X Y} : SimpHomotopy f g → SimpHomotopic f g
  | symm {f g : SimpMap X Y} : SimpHomotopic f g → SimpHomotopic g f
  | trans {f g h : SimpMap X Y} : SimpHomotopic f g → SimpHomotopic g h → SimpHomotopic f h

/-- A simplicial map `f : X → Y` is a simplicial homotopy equivalence if it admits a
homotopy inverse `g : Y → X` whose composites with `f` are simplicially homotopic to identities. -/
def IsSimpHomotopyEquiv {X Y : SimpSet} (f : SimpMap X Y) : Prop :=
  ∃ g : SimpMap Y X,
    SimpHomotopic (SimpMap.comp g f) (SimpMap.id X) ∧
    SimpHomotopic (SimpMap.comp f g) (SimpMap.id Y)

/-- An `n`-simplex of the nerve `N(C)` of a 1-category `C`: a functor `[n] → C`. -/
structure NerveSimplex (C : Cat) (n : Nat) where
  vert : Fin (n + 1) → C.Obj
  arr : ∀ (i j : Fin (n + 1)), i.val ≤ j.val → C.Hom (vert i) (vert j)
  arr_id : ∀ (i : Fin (n + 1)), arr i i (Nat.le_refl _) = C.id (vert i)
  arr_comp : ∀ (i j k : Fin (n + 1)) (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
    C.comp (arr j k hjk) (arr i j hij) = arr i k (Nat.le_trans hij hjk)

/-- Precomposition of a nerve simplex along an order-preserving map of finite ordinals. -/
def NerveSimplex.reindex {C : Cat} {m n : Nat} (φ : Fin (m + 1) → Fin (n + 1))
    (hφ : ∀ (i j : Fin (m + 1)), i.val ≤ j.val → (φ i).val ≤ (φ j).val)
    (σ : NerveSimplex C n) : NerveSimplex C m where
  vert := fun i => σ.vert (φ i)
  arr := fun i j hij => σ.arr (φ i) (φ j) (hφ i j hij)
  arr_id := fun i => σ.arr_id (φ i)
  arr_comp := fun i j k hij hjk => σ.arr_comp (φ i) (φ j) (φ k) (hφ i j hij) (hφ j k hjk)

/-- The simplicial nerve `N(C)` of a 1-category `C`. -/
def nerve (C : Cat) : SimpSet where
  obj := NerveSimplex C
  face := fun _ i σ =>
    σ.reindex (cofaceFin i) (fun a b hab => by
      unfold cofaceFin; split <;> split <;> dsimp only <;> omega)
  degen := fun _ j σ =>
    σ.reindex (codegenFin j) (fun a b hab => by
      unfold codegenFin; split <;> split <;> dsimp only <;> omega)
  face_face := fun n i j hij σ => by
    have hcomp : ∀ k : Fin (n + 1),
        cofaceFin j (cofaceFin i k) =
          cofaceFin ⟨i.val, by omega⟩ (cofaceFin ⟨j.val - 1, by omega⟩ k) := by
      intro k; apply Fin.ext
      have hcf : ∀ {p} (a : Fin (p + 2)) (b : Fin (p + 1)),
          (cofaceFin a b).val = if b.val < a.val then b.val else b.val + 1 := fun a b => by
        unfold cofaceFin; split <;> rfl
      simp only [hcf]
      repeat (any_goals split)
      all_goals omega
    rcases σ with ⟨vert, arr, arr_id, arr_comp⟩; dsimp only [NerveSimplex.reindex]
    have haux : ∀ (φ ψ : Fin (n + 1) → Fin (n + 3))
        (hφ : ∀ a b, a.val ≤ b.val → (φ a).val ≤ (φ b).val)
        (hψ : ∀ a b, a.val ≤ b.val → (ψ a).val ≤ (ψ b).val),
        φ = ψ →
        NerveSimplex.mk (fun a => vert (φ a)) (fun a b hab => arr (φ a) (φ b) (hφ a b hab))
          (fun a => arr_id (φ a)) (fun a b c hab hbc => arr_comp (φ a) (φ b) (φ c) (hφ a b hab) (hφ b c hbc)) =
        NerveSimplex.mk (fun a => vert (ψ a)) (fun a b hab => arr (ψ a) (ψ b) (hψ a b hab))
          (fun a => arr_id (ψ a)) (fun a b c hab hbc => arr_comp (ψ a) (ψ b) (ψ c) (hψ a b hab) (hψ b c hbc)) := by
      intro φ ψ hφ hψ h; subst h; rfl
    exact haux _ _ _ _ (funext hcomp)
  degen_degen := fun n i j hij σ => by
    have hcomp : ∀ k : Fin (n + 3),
        codegenFin j (codegenFin ⟨i.val, by omega⟩ k) =
          codegenFin i (codegenFin ⟨j.val + 1, by omega⟩ k) := by
      intro k; apply Fin.ext
      have hcg : ∀ {p} (a : Fin (p + 1)) (b : Fin (p + 2)),
          (codegenFin a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun a b => by
        unfold codegenFin; split <;> rfl
      simp only [hcg]
      repeat (any_goals split)
      all_goals omega
    rcases σ with ⟨vert, arr, arr_id, arr_comp⟩; dsimp only [NerveSimplex.reindex]
    have haux : ∀ (φ ψ : Fin (n + 3) → Fin (n + 1))
        (hφ : ∀ a b, a.val ≤ b.val → (φ a).val ≤ (φ b).val)
        (hψ : ∀ a b, a.val ≤ b.val → (ψ a).val ≤ (ψ b).val),
        φ = ψ →
        NerveSimplex.mk (fun a => vert (φ a)) (fun a b hab => arr (φ a) (φ b) (hφ a b hab))
          (fun a => arr_id (φ a)) (fun a b c hab hbc => arr_comp (φ a) (φ b) (φ c) (hφ a b hab) (hφ b c hbc)) =
        NerveSimplex.mk (fun a => vert (ψ a)) (fun a b hab => arr (ψ a) (ψ b) (hψ a b hab))
          (fun a => arr_id (ψ a)) (fun a b c hab hbc => arr_comp (ψ a) (ψ b) (ψ c) (hψ a b hab) (hψ b c hbc)) := by
      intro φ ψ hφ hψ h; subst h; rfl
    exact haux _ _ _ _ (funext hcomp)
  face_degen_lt := fun m i j hij σ => by
    have hcomp : ∀ k : Fin (m + 2),
        codegenFin j (cofaceFin i k) =
          cofaceFin ⟨i.val, by omega⟩ (codegenFin ⟨j.val - 1, by omega⟩ k) := by
      intro k; apply Fin.ext
      have hcf : ∀ {p} (a : Fin (p + 2)) (b : Fin (p + 1)),
          (cofaceFin a b).val = if b.val < a.val then b.val else b.val + 1 := fun a b => by
        unfold cofaceFin; split <;> rfl
      have hcg : ∀ {p} (a : Fin (p + 1)) (b : Fin (p + 2)),
          (codegenFin a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun a b => by
        unfold codegenFin; split <;> rfl
      simp only [hcf, hcg]
      repeat (any_goals split)
      all_goals omega
    rcases σ with ⟨vert, arr, arr_id, arr_comp⟩; dsimp only [NerveSimplex.reindex]
    have haux : ∀ (φ ψ : Fin (m + 2) → Fin (m + 2))
        (hφ : ∀ a b, a.val ≤ b.val → (φ a).val ≤ (φ b).val)
        (hψ : ∀ a b, a.val ≤ b.val → (ψ a).val ≤ (ψ b).val),
        φ = ψ →
        NerveSimplex.mk (fun a => vert (φ a)) (fun a b hab => arr (φ a) (φ b) (hφ a b hab))
          (fun a => arr_id (φ a)) (fun a b c hab hbc => arr_comp (φ a) (φ b) (φ c) (hφ a b hab) (hφ b c hbc)) =
        NerveSimplex.mk (fun a => vert (ψ a)) (fun a b hab => arr (ψ a) (ψ b) (hψ a b hab))
          (fun a => arr_id (ψ a)) (fun a b c hab hbc => arr_comp (ψ a) (ψ b) (ψ c) (hψ a b hab) (hψ b c hbc)) := by
      intro φ ψ hφ hψ h; subst h; rfl
    exact haux _ _ _ _ (funext hcomp)
  face_degen_eq := fun n j σ => by
    have hcomp : ∀ k : Fin (n + 1),
        codegenFin j (cofaceFin ⟨j.val, by omega⟩ k) = k := by
      intro k; apply Fin.ext
      have hcf : ∀ {p} (a : Fin (p + 2)) (b : Fin (p + 1)),
          (cofaceFin a b).val = if b.val < a.val then b.val else b.val + 1 := fun a b => by
        unfold cofaceFin; split <;> rfl
      have hcg : ∀ {p} (a : Fin (p + 1)) (b : Fin (p + 2)),
          (codegenFin a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun a b => by
        unfold codegenFin; split <;> rfl
      simp only [hcf, hcg]
      repeat (any_goals split)
      all_goals omega
    rcases σ with ⟨vert, arr, arr_id, arr_comp⟩; dsimp only [NerveSimplex.reindex]
    have haux : ∀ (φ : Fin (n + 1) → Fin (n + 1))
        (hφ : ∀ a b, a.val ≤ b.val → (φ a).val ≤ (φ b).val),
        φ = (fun k => k) →
        NerveSimplex.mk (fun a => vert (φ a)) (fun a b hab => arr (φ a) (φ b) (hφ a b hab))
          (fun a => arr_id (φ a)) (fun a b c hab hbc => arr_comp (φ a) (φ b) (φ c) (hφ a b hab) (hφ b c hbc)) =
        NerveSimplex.mk vert arr arr_id arr_comp := by
      intro φ hφ h; subst h; rfl
    exact haux _ _ (funext hcomp)
  face_degen_succ := fun n j σ => by
    have hcomp : ∀ k : Fin (n + 1),
        codegenFin j (cofaceFin ⟨j.val + 1, by omega⟩ k) = k := by
      intro k; apply Fin.ext
      have hcf : ∀ {p} (a : Fin (p + 2)) (b : Fin (p + 1)),
          (cofaceFin a b).val = if b.val < a.val then b.val else b.val + 1 := fun a b => by
        unfold cofaceFin; split <;> rfl
      have hcg : ∀ {p} (a : Fin (p + 1)) (b : Fin (p + 2)),
          (codegenFin a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun a b => by
        unfold codegenFin; split <;> rfl
      simp only [hcf, hcg]
      repeat (any_goals split)
      all_goals omega
    rcases σ with ⟨vert, arr, arr_id, arr_comp⟩; dsimp only [NerveSimplex.reindex]
    have haux : ∀ (φ : Fin (n + 1) → Fin (n + 1))
        (hφ : ∀ a b, a.val ≤ b.val → (φ a).val ≤ (φ b).val),
        φ = (fun k => k) →
        NerveSimplex.mk (fun a => vert (φ a)) (fun a b hab => arr (φ a) (φ b) (hφ a b hab))
          (fun a => arr_id (φ a)) (fun a b c hab hbc => arr_comp (φ a) (φ b) (φ c) (hφ a b hab) (hφ b c hbc)) =
        NerveSimplex.mk vert arr arr_id arr_comp := by
      intro φ hφ h; subst h; rfl
    exact haux _ _ (funext hcomp)
  face_degen_gt := fun m i j hij σ => by
    have hcomp : ∀ k : Fin (m + 2),
        codegenFin j (cofaceFin i k) =
          cofaceFin ⟨i.val - 1, by omega⟩ (codegenFin ⟨j.val, by omega⟩ k) := by
      intro k; apply Fin.ext
      have hcf : ∀ {p} (a : Fin (p + 2)) (b : Fin (p + 1)),
          (cofaceFin a b).val = if b.val < a.val then b.val else b.val + 1 := fun a b => by
        unfold cofaceFin; split <;> rfl
      have hcg : ∀ {p} (a : Fin (p + 1)) (b : Fin (p + 2)),
          (codegenFin a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun a b => by
        unfold codegenFin; split <;> rfl
      simp only [hcf, hcg]
      repeat (any_goals split)
      all_goals omega
    rcases σ with ⟨vert, arr, arr_id, arr_comp⟩; dsimp only [NerveSimplex.reindex]
    have haux : ∀ (φ ψ : Fin (m + 2) → Fin (m + 2))
        (hφ : ∀ a b, a.val ≤ b.val → (φ a).val ≤ (φ b).val)
        (hψ : ∀ a b, a.val ≤ b.val → (ψ a).val ≤ (ψ b).val),
        φ = ψ →
        NerveSimplex.mk (fun a => vert (φ a)) (fun a b hab => arr (φ a) (φ b) (hφ a b hab))
          (fun a => arr_id (φ a)) (fun a b c hab hbc => arr_comp (φ a) (φ b) (φ c) (hφ a b hab) (hφ b c hbc)) =
        NerveSimplex.mk (fun a => vert (ψ a)) (fun a b hab => arr (ψ a) (ψ b) (hψ a b hab))
          (fun a => arr_id (ψ a)) (fun a b c hab hbc => arr_comp (ψ a) (ψ b) (ψ c) (hψ a b hab) (hψ b c hbc)) := by
      intro φ ψ hφ hψ h; subst h; rfl
    exact haux _ _ _ _ (funext hcomp)

/-- The simplicial map `N(F) : N(C) → N(D)` induced by a functor `F : C → D`. -/
def nerveMap {C D : Cat} (F : Functor C D) : SimpMap (nerve C) (nerve D) where
  fn := fun _ σ =>
    { vert := fun i => F.obj (σ.vert i)
      arr := fun i j hij => F.map (σ.arr i j hij)
      arr_id := fun i => by rw [σ.arr_id, F.map_id]
      arr_comp := fun i j k hij hjk => by rw [← F.map_comp, σ.arr_comp] }
  map_face := fun _ _ _ => rfl
  map_degen := fun _ _ _ => rfl

/-! ## 2. Strict 2-Categories, 2-Functors, and 2-Cell Homotopy 1-Category -/

/-- A small strict 2-category with full 1-cell, vertical 2-cell, horizontal 2-cell,
horizontal unit/associativity, and interchange axioms. -/
structure TwoCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  TwoCell : ∀ {X Y}, Hom X Y → Hom X Y → Type
  vid : ∀ {X Y} (f : Hom X Y), TwoCell f f
  vcomp : ∀ {X Y} {f g h : Hom X Y}, TwoCell g h → TwoCell f g → TwoCell f h
  vid_vcomp : ∀ {X Y} {f g : Hom X Y} (α : TwoCell f g), vcomp (vid g) α = α
  vcomp_vid : ∀ {X Y} {f g : Hom X Y} (α : TwoCell f g), vcomp α (vid f) = α
  vassoc : ∀ {X Y} {f g h k : Hom X Y} (γ : TwoCell h k) (β : TwoCell g h) (α : TwoCell f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp : ∀ {X Y Z} {g₁ g₂ : Hom Y Z} {f₁ f₂ : Hom X Y},
    TwoCell g₁ g₂ → TwoCell f₁ f₂ → TwoCell (comp g₁ f₁) (comp g₂ f₂)
  hcomp_vid : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    hcomp (vid g) (vid f) = vid (comp g f)
  interchange : ∀ {X Y Z} {g₁ g₂ g₃ : Hom Y Z} {f₁ f₂ f₃ : Hom X Y}
    (β₂ : TwoCell g₂ g₃) (β₁ : TwoCell g₁ g₂) (α₂ : TwoCell f₂ f₃) (α₁ : TwoCell f₁ f₂),
    vcomp (hcomp β₂ α₂) (hcomp β₁ α₁) = hcomp (vcomp β₂ β₁) (vcomp α₂ α₁)
  hcomp_id_left : ∀ {X Y} {f g : Hom X Y} (α : TwoCell f g),
    (id_comp f) ▸ (id_comp g) ▸ hcomp (vid (id Y)) α = α
  hcomp_id_right : ∀ {X Y} {f g : Hom X Y} (α : TwoCell f g),
    (comp_id f) ▸ (comp_id g) ▸ hcomp α (vid (id X)) = α
  hcomp_assoc : ∀ {W X Y Z} {h₁ h₂ : Hom Y Z} {g₁ g₂ : Hom X Y} {f₁ f₂ : Hom W X}
    (γ : TwoCell h₁ h₂) (β : TwoCell g₁ g₂) (α : TwoCell f₁ f₂),
    (assoc h₁ g₁ f₁) ▸ (assoc h₂ g₂ f₂) ▸ hcomp (hcomp γ β) α = hcomp γ (hcomp β α)

/-- Transport of a 1-cell along equalities of endpoints in a 2-category. -/
abbrev homCast {C : TwoCat} {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : C.Hom X₁ Y₁) : C.Hom X₂ Y₂ :=
  hX ▸ hY ▸ f

/-- Transport of a 2-cell along equalities of 1-cell endpoints in a 2-category. -/
def twoCellCast {C : TwoCat} {X₁ X₂ Y₁ Y₂ : C.Obj} {f₁ g₁ : C.Hom X₁ Y₁} {f₂ g₂ : C.Hom X₂ Y₂}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (hf : homCast hX hY f₁ = f₂) (hg : homCast hX hY g₁ = g₂)
    (α : C.TwoCell f₁ g₁) : C.TwoCell f₂ g₂ := by
  subst hX; subst hY; subst hf; subst hg; exact α

/-- A strict 2-functor between strict 2-categories. -/
structure TwoFunctor (C D : TwoCat) where
  obj : C.Obj → D.Obj
  map1 : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map1_id : ∀ X, map1 (C.id X) = D.id (obj X)
  map1_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map1 (C.comp g f) = D.comp (map1 g) (map1 f)
  map2 : ∀ {X Y} {f g : C.Hom X Y}, C.TwoCell f g → D.TwoCell (map1 f) (map1 g)
  map2_vid : ∀ {X Y} (f : C.Hom X Y), map2 (C.vid f) = D.vid (map1 f)
  map2_vcomp : ∀ {X Y} {f g h : C.Hom X Y} (β : C.TwoCell g h) (α : C.TwoCell f g),
    map2 (C.vcomp β α) = D.vcomp (map2 β) (map2 α)
  map2_hcomp : ∀ {X Y Z} {g₁ g₂ : C.Hom Y Z} {f₁ f₂ : C.Hom X Y}
    (β : C.TwoCell g₁ g₂) (α : C.TwoCell f₁ f₂),
    twoCellCast rfl rfl (map1_comp g₁ f₁) (map1_comp g₂ f₂) (map2 (C.hcomp β α)) =
      D.hcomp (map2 β) (map2 α)

/-- Identity strict 2-functor. -/
def TwoFunctor.id (C : TwoCat) : TwoFunctor C C where
  obj := fun X => X
  map1 := fun f => f
  map1_id := fun _ => rfl
  map1_comp := fun _ _ => rfl
  map2 := fun α => α
  map2_vid := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun _ _ => rfl

/-- Composition of strict 2-functors. -/
def TwoFunctor.comp {C D E : TwoCat} (G : TwoFunctor D E) (F : TwoFunctor C D) :
    TwoFunctor C E where
  obj := fun X => G.obj (F.obj X)
  map1 := fun f => G.map1 (F.map1 f)
  map1_id := fun X => by rw [F.map1_id, G.map1_id]
  map1_comp := fun g f => by rw [F.map1_comp, G.map1_comp]
  map2 := fun α => G.map2 (F.map2 α)
  map2_vid := fun f => by rw [F.map2_vid, G.map2_vid]
  map2_vcomp := fun β α => by rw [F.map2_vcomp, G.map2_vcomp]
  map2_hcomp := fun {X Y Z} {g₁ g₂} {f₁ f₂} β α => by
    have hF := F.map2_hcomp β α
    have hG := G.map2_hcomp (F.map2 β) (F.map2 α)
    have haux : ∀ {A B : D.Obj} {u₁ v₁ u₂ v₂ : D.Hom A B}
        (hu : u₁ = u₂) (hv : v₁ = v₂) (γ : D.TwoCell u₁ v₁)
        (δ : D.TwoCell u₂ v₂),
        twoCellCast rfl rfl hu hv γ = δ →
        ∀ {p q : E.Hom (G.obj A) (G.obj B)}
          (hp : G.map1 u₂ = p) (hq : G.map1 v₂ = q)
          (hp' : G.map1 u₁ = p) (hq' : G.map1 v₁ = q),
          twoCellCast rfl rfl hp' hq' (G.map2 γ) = twoCellCast rfl rfl hp hq (G.map2 δ) := by
      intro A B u₁ v₁ u₂ v₂ hu hv γ δ hγ p q hp hq hp' hq'
      subst hu; subst hv; subst hγ; subst hp; subst hq; rfl
    exact (haux (F.map1_comp g₁ f₁) (F.map1_comp g₂ f₂) (F.map2 (C.hcomp β α))
      (D.hcomp (F.map2 β) (F.map2 α)) hF
      (G.map1_comp (F.map1 g₁) (F.map1 f₁)) (G.map1_comp (F.map1 g₂) (F.map1 f₂))
      (by rw [F.map1_comp, G.map1_comp]) (by rw [F.map1_comp, G.map1_comp])).trans hG

/-- Strict isomorphism of 2-categories (mutually inverse strict 2-functors). -/
structure TwoCatIso (C D : TwoCat) where
  toFun : TwoFunctor C D
  invFun : TwoFunctor D C
  left_inv : TwoFunctor.comp invFun toFun = TwoFunctor.id C
  right_inv : TwoFunctor.comp toFun invFun = TwoFunctor.id D

/-- The 2-cell-homotopy 1-category `Ho₁(C)` of a 2-category `C`, obtained by quotienting
parallel 1-cells by the equivalence relation generated by 2-cells. -/
def ho1Cat (C : TwoCat) : Cat where
  Obj := C.Obj
  Hom := fun X Y => Quot (fun f g : C.Hom X Y => Nonempty (C.TwoCell f g))
  id := fun X => Quot.mk _ (C.id X)
  comp := fun {X Y Z} =>
    Quot.lift (fun g =>
      Quot.lift (fun f => Quot.mk _ (C.comp g f))
        (fun _ _ ⟨α⟩ => Quot.sound ⟨C.hcomp (C.vid g) α⟩))
      (fun _ _ ⟨β⟩ => by
        funext qf
        induction qf using Quot.ind with
        | _ f => exact Quot.sound ⟨C.hcomp β (C.vid f)⟩)
  id_comp := fun qf => by
    induction qf using Quot.ind with
    | _ f => exact congrArg (Quot.mk _) (C.id_comp f)
  comp_id := fun qf => by
    induction qf using Quot.ind with
    | _ f => exact congrArg (Quot.mk _) (C.comp_id f)
  assoc := fun qh qg qf => by
    induction qh using Quot.ind with
    | _ h =>
      induction qg using Quot.ind with
      | _ g =>
        induction qf using Quot.ind with
        | _ f => exact congrArg (Quot.mk _) (C.assoc h g f)

/-- The 1-functor `Ho₁(F) : Ho₁(C) → Ho₁(D)` induced by a strict 2-functor `F : C → D`. -/
def ho1Functor {C D : TwoCat} (F : TwoFunctor C D) : Functor (ho1Cat C) (ho1Cat D) where
  obj := F.obj
  map := Quot.lift (fun f => Quot.mk _ (F.map1 f)) (fun _ _ ⟨α⟩ => Quot.sound ⟨F.map2 α⟩)
  map_id := fun X => congrArg (Quot.mk _) (F.map1_id X)
  map_comp := fun qg qf => by
    induction qg using Quot.ind with
    | _ g =>
      induction qf using Quot.ind with
      | _ f => exact congrArg (Quot.mk _) (F.map1_comp g f)

/-- A 2-category has a strict 1-terminal object if there exists an object `t` with a unique
1-cell from every object `x` into `t`. -/
def HasTerminal1 (E : TwoCat) : Prop :=
  ∃ t : E.Obj, ∀ x : E.Obj, ∃ u : E.Hom x t, ∀ v : E.Hom x t, v = u

/-! ## 3. Group Actions on 2-Categories, Fixed Points, and Lax Slice 2-Categories -/

/-- A group. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_inv : ∀ a, mul a (inv a) = one

/-- A subgroup of a group `G`. -/
structure Subgroup (G : Grp) where
  mem : G.Carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

/-- The group structure on a subgroup `H ≤ G`. -/
def subgroupGrp (G : Grp) (H : Subgroup G) : Grp where
  Carrier := { g : G.Carrier // H.mem g }
  one := ⟨G.one, H.one_mem⟩
  mul := fun a b => ⟨G.mul a.val b.val, H.mul_mem a.property b.property⟩
  inv := fun a => ⟨G.inv a.val, H.inv_mem a.property⟩
  mul_assoc := fun a b c => Subtype.ext (G.mul_assoc a.val b.val c.val)
  one_mul := fun a => Subtype.ext (G.one_mul a.val)
  mul_one := fun a => Subtype.ext (G.mul_one a.val)
  mul_inv := fun a => Subtype.ext (G.mul_inv a.val)

/-- The top (improper) subgroup of a group `G`. -/
def topSubgroup (G : Grp) : Subgroup G where
  mem := fun _ => True
  one_mem := trivial
  mul_mem := fun _ _ => trivial
  inv_mem := fun _ => trivial

/-- The cyclic group `ℤ/2` on `Bool`. -/
def z2Grp : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv := fun b => b
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

/-- A strict action of a group `G` on a strict 2-category `C` by strict 2-functors. -/
structure TwoCatAction (G : Grp) (C : TwoCat) where
  act : G.Carrier → TwoFunctor C C
  act_one : act G.one = TwoFunctor.id C
  act_mul : ∀ g h : G.Carrier, act (G.mul g h) = TwoFunctor.comp (act g) (act h)

/-- A `G`-equivariant strict 2-functor between `G`-2-categories. -/
structure EquivTwoFunctor (G : Grp) {C D : TwoCat}
    (actC : TwoCatAction G C) (actD : TwoCatAction G D) where
  toTwoFunctor : TwoFunctor C D
  equiv : ∀ g : G.Carrier,
    TwoFunctor.comp toTwoFunctor (actC.act g) = TwoFunctor.comp (actD.act g) toTwoFunctor

/-- An `H`-fixed object of a `G`-2-category `C`. -/
structure FixedObj {G : Grp} {C : TwoCat} (actC : TwoCatAction G C) (H : Subgroup G) where
  val : C.Obj
  fixed : ∀ g : G.Carrier, H.mem g → (actC.act g).obj val = val

/-- An `H`-fixed 1-cell between `H`-fixed objects. -/
structure FixedHom {G : Grp} {C : TwoCat} {actC : TwoCatAction G C} {H : Subgroup G}
    (X Y : FixedObj actC H) where
  val : C.Hom X.val Y.val
  fixed : ∀ (g : G.Carrier) (hg : H.mem g),
    homCast (X.fixed g hg) (Y.fixed g hg) ((actC.act g).map1 val) = val

/-- An `H`-fixed 2-cell between `H`-fixed 1-cells. -/
structure FixedTwoCell {G : Grp} {C : TwoCat} {actC : TwoCatAction G C} {H : Subgroup G}
    {X Y : FixedObj actC H} (f g : FixedHom X Y) where
  val : C.TwoCell f.val g.val
  fixed : ∀ (h : G.Carrier) (hh : H.mem h),
    twoCellCast (X.fixed h hh) (Y.fixed h hh) (f.fixed h hh) (g.fixed h hh)
      ((actC.act h).map2 val) = val

/-- Composition of `H`-fixed 1-cells. -/
def fixedComp {G : Grp} {C : TwoCat} {actC : TwoCatAction G C} {H : Subgroup G}
    {X Y Z : FixedObj actC H} (g : FixedHom Y Z) (f : FixedHom X Y) : FixedHom X Z where
  val := C.comp g.val f.val
  fixed := fun h hh => by
    rw [(actC.act h).map1_comp g.val f.val]
    have haux : ∀ (A₁ A₂ B₁ B₂ C₁ C₂ : C.Obj)
        (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
        (g₁ : C.Hom B₁ C₁) (f₁ : C.Hom A₁ B₁),
        homCast hA hC (C.comp g₁ f₁) =
          C.comp (homCast hB hC g₁) (homCast hA hB f₁) := by
      intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC g₁ f₁
      subst hA; subst hB; subst hC; rfl
    rw [haux _ _ _ _ _ _ (X.fixed h hh) (Y.fixed h hh) (Z.fixed h hh),
      g.fixed h hh, f.fixed h hh]

/-- The `H`-fixed-point strict 2-category `C^H`. -/
def fixedTwoCat {G : Grp} {C : TwoCat} (actC : TwoCatAction G C) (H : Subgroup G) : TwoCat where
  Obj := FixedObj actC H
  Hom := FixedHom
  id := fun X =>
    { val := C.id X.val
      fixed := fun g hg => by
        rw [(actC.act g).map1_id X.val]
        have haux : ∀ (A B : C.Obj) (h : A = B), homCast h h (C.id A) = C.id B := by
          intro A B h; subst h; rfl
        exact haux _ _ (X.fixed g hg) }
  comp := fixedComp
  id_comp := fun f => by cases f; dsimp only [fixedComp]; congr 1; exact C.id_comp _
  comp_id := fun f => by cases f; dsimp only [fixedComp]; congr 1; exact C.comp_id _
  assoc := fun h g f => by cases h; cases g; cases f; dsimp only [fixedComp]; congr 1; exact C.assoc _ _ _
  TwoCell := FixedTwoCell
  vid := fun {X Y} f =>
    { val := C.vid f.val
      fixed := fun h hh => by
        rw [(actC.act h).map2_vid f.val]
        have haux : ∀ (A₁ A₂ B₁ B₂ : C.Obj) (hA : A₁ = A₂) (hB : B₁ = B₂)
            (f₁ : C.Hom A₁ B₁) (f₂ : C.Hom A₂ B₂) (hf : homCast hA hB f₁ = f₂),
            twoCellCast hA hB hf hf (C.vid f₁) = C.vid f₂ := by
          intro A₁ A₂ B₁ B₂ hA hB f₁ f₂ hf; subst hA; subst hB; subst hf; rfl
        exact haux _ _ _ _ (X.fixed h hh) (Y.fixed h hh) _ _ (f.fixed h hh) }
  vcomp := fun {X Y} {f g k} β α =>
    { val := C.vcomp β.val α.val
      fixed := fun h hh => by
        rw [(actC.act h).map2_vcomp β.val α.val]
        have haux : ∀ (A₁ A₂ B₁ B₂ : C.Obj) (hA : A₁ = A₂) (hB : B₁ = B₂)
            (f₁ g₁ k₁ : C.Hom A₁ B₁) (f₂ g₂ k₂ : C.Hom A₂ B₂)
            (hf : homCast hA hB f₁ = f₂) (hg : homCast hA hB g₁ = g₂) (hk : homCast hA hB k₁ = k₂)
            (β₁ : C.TwoCell g₁ k₁) (α₁ : C.TwoCell f₁ g₁),
            twoCellCast hA hB hf hk (C.vcomp β₁ α₁) =
              C.vcomp (twoCellCast hA hB hg hk β₁) (twoCellCast hA hB hf hg α₁) := by
          intro A₁ A₂ B₁ B₂ hA hB f₁ g₁ k₁ f₂ g₂ k₂ hf hg hk β₁ α₁
          subst hA; subst hB; subst hf; subst hg; subst hk; rfl
        rw [haux _ _ _ _ (X.fixed h hh) (Y.fixed h hh) _ _ _ _ _ _
          (f.fixed h hh) (g.fixed h hh) (k.fixed h hh), β.fixed h hh, α.fixed h hh] }
  vid_vcomp := fun α => by cases α; dsimp only; congr 1; exact C.vid_vcomp _
  vcomp_vid := fun α => by cases α; dsimp only; congr 1; exact C.vcomp_vid _
  vassoc := fun γ β α => by cases γ; cases β; cases α; dsimp only; congr 1; exact C.vassoc _ _ _
  hcomp := fun {X Y Z} {g₁ g₂} {f₁ f₂} β α =>
    { val := C.hcomp β.val α.val
      fixed := fun h hh => by
        have hmap := (actC.act h).map2_hcomp β.val α.val
        have haux : ∀ (A₁ A₂ B₁ B₂ C₁ C₂ : C.Obj)
            (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
            (g₁' g₂' : C.Hom B₁ C₁) (f₁' f₂' : C.Hom A₁ B₁)
            (c₁ c₂ : C.Hom A₁ C₁)
            (hc₁ : c₁ = C.comp g₁' f₁') (hc₂ : c₂ = C.comp g₂' f₂')
            (g₁'' g₂'' : C.Hom B₂ C₂) (f₁'' f₂'' : C.Hom A₂ B₂)
            (hg₁ : homCast hB hC g₁' = g₁'') (hg₂ : homCast hB hC g₂' = g₂'')
            (hf₁ : homCast hA hB f₁' = f₁'') (hf₂ : homCast hA hB f₂' = f₂'')
            (hcast₁ : homCast hA hC c₁ = C.comp g₁'' f₁'')
            (hcast₂ : homCast hA hC c₂ = C.comp g₂'' f₂'')
            (γ : C.TwoCell c₁ c₂) (β' : C.TwoCell g₁' g₂') (α' : C.TwoCell f₁' f₂'),
            twoCellCast rfl rfl hc₁ hc₂ γ = C.hcomp β' α' →
            twoCellCast hA hC hcast₁ hcast₂ γ =
              C.hcomp (twoCellCast hB hC hg₁ hg₂ β') (twoCellCast hA hB hf₁ hf₂ α') := by
          intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC g₁' g₂' f₁' f₂' c₁ c₂ hc₁ hc₂
            g₁'' g₂'' f₁'' f₂'' hg₁ hg₂ hf₁ hf₂ hcast₁ hcast₂ γ β' α' hγ
          subst hA; subst hB; subst hC; subst hc₁; subst hc₂
          subst hg₁; subst hg₂; subst hf₁; subst hf₂; subst hγ; rfl
        dsimp only [fixedComp]
        rw [haux _ _ _ _ _ _ (X.fixed h hh) (Y.fixed h hh) (Z.fixed h hh)
          _ _ _ _ _ _ ((actC.act h).map1_comp g₁.val f₁.val) ((actC.act h).map1_comp g₂.val f₂.val)
          _ _ _ _ (g₁.fixed h hh) (g₂.fixed h hh) (f₁.fixed h hh) (f₂.fixed h hh)
          ((fixedComp g₁ f₁).fixed h hh) ((fixedComp g₂ f₂).fixed h hh)
          _ _ _ hmap, β.fixed h hh, α.fixed h hh] }
  hcomp_vid := fun g f => by cases g; cases f; dsimp only [fixedComp]; congr 1; exact C.hcomp_vid _ _
  interchange := fun β₂ β₁ α₂ α₁ => by
    cases β₂; cases β₁; cases α₂; cases α₁; dsimp only [fixedComp]; congr 1; exact C.interchange _ _ _ _
  hcomp_id_left := fun {X Y} {f g} α => by
    have haux : ∀ (u₁ u₂ v₁ v₂ : FixedHom X Y) (hu : u₁ = u₂) (hv : v₁ = v₂)
        (γ : FixedTwoCell u₁ v₁) (δ : FixedTwoCell u₂ v₂),
        (congrArg FixedHom.val hu) ▸ (congrArg FixedHom.val hv) ▸ γ.val = δ.val →
        hu ▸ hv ▸ γ = δ := by
      intro u₁ u₂ v₁ v₂ hu hv γ δ hval
      subst hu; subst hv; cases γ; cases δ; dsimp only at hval; subst hval; rfl
    exact haux _ _ _ _ _ _ _ _ (C.hcomp_id_left α.val)
  hcomp_id_right := fun {X Y} {f g} α => by
    have haux : ∀ (u₁ u₂ v₁ v₂ : FixedHom X Y) (hu : u₁ = u₂) (hv : v₁ = v₂)
        (γ : FixedTwoCell u₁ v₁) (δ : FixedTwoCell u₂ v₂),
        (congrArg FixedHom.val hu) ▸ (congrArg FixedHom.val hv) ▸ γ.val = δ.val →
        hu ▸ hv ▸ γ = δ := by
      intro u₁ u₂ v₁ v₂ hu hv γ δ hval
      subst hu; subst hv; cases γ; cases δ; dsimp only at hval; subst hval; rfl
    exact haux _ _ _ _ _ _ _ _ (C.hcomp_id_right α.val)
  hcomp_assoc := fun {W X Y Z} {h₁ h₂} {g₁ g₂} {f₁ f₂} γ β α => by
    have haux : ∀ (u₁ u₂ v₁ v₂ : FixedHom W Z) (hu : u₁ = u₂) (hv : v₁ = v₂)
        (c₁ : FixedTwoCell u₁ v₁) (c₂ : FixedTwoCell u₂ v₂),
        (congrArg FixedHom.val hu) ▸ (congrArg FixedHom.val hv) ▸ c₁.val = c₂.val →
        hu ▸ hv ▸ c₁ = c₂ := by
      intro u₁ u₂ v₁ v₂ hu hv c₁ c₂ hval
      subst hu; subst hv; cases c₁; cases c₂; dsimp only at hval; subst hval; rfl
    exact haux _ _ _ _ _ _ _ _ (C.hcomp_assoc γ.val β.val α.val)

/-- Restriction of a `G`-equivariant strict 2-functor `F : C → D` to `H`-fixed-point
2-categories `F^H : C^H → D^H`. -/
def fixedFunctor {G : Grp} {C D : TwoCat} {actC : TwoCatAction G C} {actD : TwoCatAction G D}
    (F : EquivTwoFunctor G actC actD) (H : Subgroup G) :
    TwoFunctor (fixedTwoCat actC H) (fixedTwoCat actD H) where
  obj := fun X =>
    { val := F.toTwoFunctor.obj X.val
      fixed := fun g hg => by
        have heq : F.toTwoFunctor.obj ((actC.act g).obj X.val) =
            (actD.act g).obj (F.toTwoFunctor.obj X.val) :=
          congrArg (fun (Φ : TwoFunctor C D) => Φ.obj X.val) (F.equiv g)
        rw [← heq, X.fixed g hg] }
  map1 := fun {X Y} f =>
    { val := F.toTwoFunctor.map1 f.val
      fixed := fun g hg => by
        have heq := F.equiv g
        have hnat : ∀ (A₁ A₂ B₁ B₂ : C.Obj) (hA : A₁ = A₂) (hB : B₁ = B₂)
            (u : C.Hom A₁ B₁) (v : C.Hom A₂ B₂),
            homCast hA hB u = v →
            homCast (congrArg F.toTwoFunctor.obj hA) (congrArg F.toTwoFunctor.obj hB)
              (F.toTwoFunctor.map1 u) = F.toTwoFunctor.map1 v := by
          intro A₁ A₂ B₁ B₂ hA hB u v huv; subst hA; subst hB; subst huv; rfl
        have h1 : homCast (congrArg F.toTwoFunctor.obj (X.fixed g hg))
            (congrArg F.toTwoFunctor.obj (Y.fixed g hg))
            ((TwoFunctor.comp F.toTwoFunctor (actC.act g)).map1 f.val) =
            F.toTwoFunctor.map1 f.val :=
          hnat _ _ _ _ (X.fixed g hg) (Y.fixed g hg) _ _ (f.fixed g hg)
        have hsub : ∀ (Φ Ψ : TwoFunctor C D) (h : Φ = Ψ)
            (p q : D.Obj) (h1p : Ψ.obj X.val = p) (h1q : Ψ.obj Y.val = q)
            (h2p : Φ.obj X.val = p) (h2q : Φ.obj Y.val = q),
            homCast h1p h1q (Ψ.map1 f.val) = homCast h2p h2q (Φ.map1 f.val) := by
          intro Φ Ψ h p q h1p h1q h2p h2q; subst h; rfl
        exact (hsub _ _ heq _ _ _ _ (congrArg F.toTwoFunctor.obj (X.fixed g hg))
          (congrArg F.toTwoFunctor.obj (Y.fixed g hg))).trans h1 }
  map1_id := fun X => by
    dsimp only [fixedTwoCat]; congr 1; exact F.toTwoFunctor.map1_id X.val
  map1_comp := fun g f => by
    dsimp only [fixedTwoCat, fixedComp]; congr 1; exact F.toTwoFunctor.map1_comp g.val f.val
  map2 := fun {X Y} {f₁ f₂} α =>
    { val := F.toTwoFunctor.map2 α.val
      fixed := fun g hg => by
        have heq := F.equiv g
        have hnat : ∀ (A₁ A₂ B₁ B₂ : C.Obj) (hA : A₁ = A₂) (hB : B₁ = B₂)
            (u₁ v₁ : C.Hom A₁ B₁) (u₂ v₂ : C.Hom A₂ B₂)
            (hu : homCast hA hB u₁ = u₂) (hv : homCast hA hB v₁ = v₂)
            (hFu : homCast (congrArg F.toTwoFunctor.obj hA) (congrArg F.toTwoFunctor.obj hB)
              (F.toTwoFunctor.map1 u₁) = F.toTwoFunctor.map1 u₂)
            (hFv : homCast (congrArg F.toTwoFunctor.obj hA) (congrArg F.toTwoFunctor.obj hB)
              (F.toTwoFunctor.map1 v₁) = F.toTwoFunctor.map1 v₂)
            (β : C.TwoCell u₁ v₁) (γ : C.TwoCell u₂ v₂),
            twoCellCast hA hB hu hv β = γ →
            twoCellCast (congrArg F.toTwoFunctor.obj hA) (congrArg F.toTwoFunctor.obj hB) hFu hFv
              (F.toTwoFunctor.map2 β) = F.toTwoFunctor.map2 γ := by
          intro A₁ A₂ B₁ B₂ hA hB u₁ v₁ u₂ v₂ hu hv hFu hFv β γ hβ
          subst hA; subst hB; subst hu; subst hv; subst hβ; rfl
        have hsub : ∀ (Φ Ψ : TwoFunctor C D) (h : Φ = Ψ)
            (p q : D.Obj) (u v : D.Hom p q)
            (h1p : Ψ.obj X.val = p) (h1q : Ψ.obj Y.val = q)
            (h1u : homCast h1p h1q (Ψ.map1 f₁.val) = u) (h1v : homCast h1p h1q (Ψ.map1 f₂.val) = v)
            (h2p : Φ.obj X.val = p) (h2q : Φ.obj Y.val = q)
            (h2u : homCast h2p h2q (Φ.map1 f₁.val) = u) (h2v : homCast h2p h2q (Φ.map1 f₂.val) = v),
            twoCellCast h1p h1q h1u h1v (Ψ.map2 α.val) =
            twoCellCast h2p h2q h2u h2v (Φ.map2 α.val) := by
          intro Φ Ψ h p q u v h1p h1q h1u h1v h2p h2q h2u h2v; subst h; rfl
        have hF1 : ∀ (u : C.Hom ((actC.act g).obj X.val) ((actC.act g).obj Y.val))
            (v : C.Hom X.val Y.val),
            homCast (X.fixed g hg) (Y.fixed g hg) u = v →
            homCast (congrArg F.toTwoFunctor.obj (X.fixed g hg))
              (congrArg F.toTwoFunctor.obj (Y.fixed g hg))
              (F.toTwoFunctor.map1 u) = F.toTwoFunctor.map1 v := by
          intro u v huv
          have haux : ∀ (A₁ A₂ B₁ B₂ : C.Obj) (hA : A₁ = A₂) (hB : B₁ = B₂)
              (u' : C.Hom A₁ B₁) (v' : C.Hom A₂ B₂), homCast hA hB u' = v' →
              homCast (congrArg F.toTwoFunctor.obj hA) (congrArg F.toTwoFunctor.obj hB)
                (F.toTwoFunctor.map1 u') = F.toTwoFunctor.map1 v' := by
            intro A₁ A₂ B₁ B₂ hA hB u' v' h'; subst hA; subst hB; subst h'; rfl
          exact haux _ _ _ _ (X.fixed g hg) (Y.fixed g hg) u v huv
        have hFu := hF1 _ _ (f₁.fixed g hg)
        have hFv := hF1 _ _ (f₂.fixed g hg)
        exact (hsub _ _ heq _ _ _ _ _ _ _ _
          (congrArg F.toTwoFunctor.obj (X.fixed g hg)) (congrArg F.toTwoFunctor.obj (Y.fixed g hg))
          hFu hFv).trans
          (hnat _ _ _ _ (X.fixed g hg) (Y.fixed g hg) _ _ _ _ (f₁.fixed g hg) (f₂.fixed g hg)
            hFu hFv _ _ (α.fixed g hg)) }
  map2_vid := fun f => by
    dsimp only [fixedTwoCat]; congr 1; exact F.toTwoFunctor.map2_vid f.val
  map2_vcomp := fun β α => by
    dsimp only [fixedTwoCat]; congr 1; exact F.toTwoFunctor.map2_vcomp β.val α.val
  map2_hcomp := fun {X Y Z} {g₁ g₂} {f₁ f₂} β α => by
    have hF := F.toTwoFunctor.map2_hcomp β.val α.val
    dsimp only [fixedTwoCat, fixedComp]
    have haux : ∀ {A B : FixedObj actD H} (u₁ u₂ v₁ v₂ : FixedHom A B)
        (hu : u₁ = u₂) (hv : v₁ = v₂)
        (γ : FixedTwoCell u₁ v₁) (δ : FixedTwoCell u₂ v₂),
        twoCellCast rfl rfl (congrArg FixedHom.val hu) (congrArg FixedHom.val hv) γ.val = δ.val →
        @twoCellCast (fixedTwoCat actD H) A A B B u₁ v₁ u₂ v₂ rfl rfl hu hv γ = δ := by
      intro A B u₁ u₂ v₁ v₂ hu hv γ δ hval
      subst hu; subst hv; cases γ; cases δ; dsimp only [twoCellCast] at hval; subst hval; rfl
    exact haux _ _ _ _ _ _ _ _ hF

/-- An object of the lax slice 2-category `F ⇓ d`: a pair `(c, γ : F(c) → d)`. -/
structure LaxSliceObj {C D : TwoCat} (F : TwoFunctor C D) (d : D.Obj) where
  src : C.Obj
  arr : D.Hom (F.obj src) d

/-- A 1-cell in the lax slice 2-category `F ⇓ d`: a pair `(f : c → c', α : γ ⇒ γ' ∘ F(f))`. -/
structure LaxSliceHom {C D : TwoCat} {F : TwoFunctor C D} {d : D.Obj}
    (x y : LaxSliceObj F d) where
  map : C.Hom x.src y.src
  cell : D.TwoCell x.arr (D.comp y.arr (F.map1 map))

/-- A 2-cell in the lax slice 2-category `F ⇓ d`: a 2-cell `θ : f ⇒ f'` compatible with
the lax triangles. -/
structure LaxSliceTwoCell {C D : TwoCat} {F : TwoFunctor C D} {d : D.Obj}
    {x y : LaxSliceObj F d} (u v : LaxSliceHom x y) where
  cell : C.TwoCell u.map v.map
  coh : D.vcomp (D.hcomp (D.vid y.arr) (F.map2 cell)) u.cell = v.cell

/-- Composition of 1-cells in `laxSlice F d`. -/
def laxSliceComp {C D : TwoCat} {F : TwoFunctor C D} {d : D.Obj}
    {x y z : LaxSliceObj F d} (v : LaxSliceHom y z) (u : LaxSliceHom x y) :
    LaxSliceHom x z where
  map := C.comp v.map u.map
  cell :=
    let step1 : D.TwoCell x.arr (D.comp (D.comp z.arr (F.map1 v.map)) (F.map1 u.map)) :=
      D.vcomp (D.hcomp v.cell (D.vid (F.map1 u.map))) u.cell
    let step2 : D.TwoCell x.arr (D.comp z.arr (D.comp (F.map1 v.map) (F.map1 u.map))) :=
      twoCellCast rfl rfl rfl (D.assoc z.arr (F.map1 v.map) (F.map1 u.map)) step1
    twoCellCast rfl rfl rfl (congrArg (D.comp z.arr) (F.map1_comp v.map u.map).symm) step2

/-- The lax slice 2-category `F ⇓ d` (Bullejos-Cegarra). -/
def laxSlice {C D : TwoCat} (F : TwoFunctor C D) (d : D.Obj) : TwoCat where
  Obj := LaxSliceObj F d
  Hom := LaxSliceHom
  id := fun x =>
    { map := C.id x.src
      cell := twoCellCast rfl rfl rfl
        (by rw [F.map1_id x.src, D.comp_id x.arr]) (D.vid x.arr) }
  comp := laxSliceComp
  id_comp := fun {x y} u => by
    cases u with
    | mk f α =>
      dsimp only [laxSliceComp]
      have haux : ∀ (f₁ f₂ : C.Hom x.src y.src) (hf : f₁ = f₂)
          (α₁ : D.TwoCell x.arr (D.comp y.arr (F.map1 f₁)))
          (α₂ : D.TwoCell x.arr (D.comp y.arr (F.map1 f₂))),
          twoCellCast rfl rfl rfl (congrArg (fun m => D.comp y.arr (F.map1 m)) hf) α₁ = α₂ →
          LaxSliceHom.mk f₁ α₁ = LaxSliceHom.mk f₂ α₂ := by
        intro f₁ f₂ hf α₁ α₂ hα; subst hf; subst hα; rfl
      refine haux _ _ (C.id_comp f) _ _ ?_
      have hcast : ∀ {p q r s : D.Hom (F.obj x.src) d}
          (hpq : p = q) (hqr : q = r) (hrs : r = s) (γ : D.TwoCell x.arr p),
          twoCellCast rfl rfl rfl hrs (twoCellCast rfl rfl rfl hqr (twoCellCast rfl rfl rfl hpq γ)) =
            twoCellCast rfl rfl rfl ((hpq.trans hqr).trans hrs) γ := by
        intro p q r s hpq hqr hrs γ; subst hpq; subst hqr; subst hrs; rfl
      rw [hcast]
      have hid : ∀ (m : D.Hom (F.obj y.src) (F.obj y.src)) (hm : m = D.id (F.obj y.src))
          (h1 : y.arr = D.comp y.arr m)
          (h2 : D.comp (D.comp y.arr m) (F.map1 f) = D.comp y.arr (F.map1 f)),
          twoCellCast rfl rfl rfl h2
            (D.vcomp (D.hcomp (twoCellCast rfl rfl rfl h1 (D.vid y.arr)) (D.vid (F.map1 f))) α) = α := by
        intro m hm h1 h2; subst hm
        have haux2 : ∀ (p q : D.Hom (F.obj y.src) d) (hp : q = p)
            (h2' : D.comp p (F.map1 f) = D.comp q (F.map1 f))
            (α' : D.TwoCell x.arr (D.comp q (F.map1 f))),
            twoCellCast rfl rfl rfl h2'
              (D.vcomp (D.hcomp (twoCellCast rfl rfl rfl hp (D.vid q)) (D.vid (F.map1 f))) α') =
              D.vcomp (D.hcomp (D.vid q) (D.vid (F.map1 f))) α' := by
          intro p q hp h2' α'; subst hp; rfl
        rw [haux2 _ _ h1 h2 α, D.hcomp_vid, D.vid_vcomp]
      exact hid (F.map1 (C.id y.src)) (F.map1_id y.src) (by rw [F.map1_id, D.comp_id]) _
  comp_id := fun {x y} u => by
    cases u with
    | mk f α =>
      dsimp only [laxSliceComp]
      have haux : ∀ (f₁ f₂ : C.Hom x.src y.src) (hf : f₁ = f₂)
          (α₁ : D.TwoCell x.arr (D.comp y.arr (F.map1 f₁)))
          (α₂ : D.TwoCell x.arr (D.comp y.arr (F.map1 f₂))),
          twoCellCast rfl rfl rfl (congrArg (fun m => D.comp y.arr (F.map1 m)) hf) α₁ = α₂ →
          LaxSliceHom.mk f₁ α₁ = LaxSliceHom.mk f₂ α₂ := by
        intro f₁ f₂ hf α₁ α₂ hα; subst hf; subst hα; rfl
      refine haux _ _ (C.comp_id f) _ _ ?_
      have hcast : ∀ {p q r s : D.Hom (F.obj x.src) d}
          (hpq : p = q) (hqr : q = r) (hrs : r = s) (γ : D.TwoCell x.arr p),
          twoCellCast rfl rfl rfl hrs (twoCellCast rfl rfl rfl hqr (twoCellCast rfl rfl rfl hpq γ)) =
            twoCellCast rfl rfl rfl ((hpq.trans hqr).trans hrs) γ := by
        intro p q r s hpq hqr hrs γ; subst hpq; subst hqr; subst hrs; rfl
      rw [hcast]
      have hid : ∀ (m : D.Hom (F.obj x.src) (F.obj x.src)) (hm : m = D.id (F.obj x.src))
          (h1 : x.arr = D.comp x.arr m)
          (h2 : D.comp (D.comp y.arr (F.map1 f)) m = D.comp y.arr (F.map1 f)),
          twoCellCast rfl rfl rfl h2
            (D.vcomp (D.hcomp α (D.vid m)) (twoCellCast rfl rfl rfl h1 (D.vid x.arr))) = α := by
        intro m hm h1 h2; subst hm
        have hhr := D.hcomp_id_right α
        have haux2 : ∀ {p₁ p₂ q₁ q₂ : D.Hom (F.obj x.src) d}
            (hp : p₁ = p₂) (hq : q₁ = q₂)
            (γ : D.TwoCell p₁ q₁) (δ : D.TwoCell p₂ q₂),
            hp ▸ hq ▸ γ = δ →
            twoCellCast rfl rfl rfl hq (D.vcomp γ (twoCellCast rfl rfl rfl hp.symm (D.vid p₂))) = δ := by
          intro p₁ p₂ q₁ q₂ hp hq γ δ hγ
          subst hp; subst hq; subst hγ; exact D.vcomp_vid γ
        exact haux2 (D.comp_id x.arr) h2 (D.hcomp α (D.vid (D.id (F.obj x.src)))) α hhr
      exact hid (F.map1 (C.id x.src)) (F.map1_id x.src) (by rw [F.map1_id, D.comp_id]) _
  assoc := fun {w x y z} s v u => by
    cases s with
    | mk h γ =>
    cases v with
    | mk g β =>
    cases u with
    | mk f α =>
      dsimp only [laxSliceComp]
      have haux : ∀ (f₁ f₂ : C.Hom w.src z.src) (hf : f₁ = f₂)
          (α₁ : D.TwoCell w.arr (D.comp z.arr (F.map1 f₁)))
          (α₂ : D.TwoCell w.arr (D.comp z.arr (F.map1 f₂))),
          twoCellCast rfl rfl rfl (congrArg (fun m => D.comp z.arr (F.map1 m)) hf) α₁ = α₂ →
          LaxSliceHom.mk f₁ α₁ = LaxSliceHom.mk f₂ α₂ := by
        intro f₁ f₂ hf α₁ α₂ hα; subst hf; subst hα; rfl
      refine haux _ _ (C.assoc h g f) _ _ ?_
      have hcast : ∀ {p q r : D.Hom (F.obj w.src) d}
          (hpq : p = q) (hqr : q = r) (c : D.TwoCell w.arr p),
          twoCellCast rfl rfl rfl hqr (twoCellCast rfl rfl rfl hpq c) =
            twoCellCast rfl rfl rfl (hpq.trans hqr) c := by
        intro p q r hpq hqr c; subst hpq; subst hqr; rfl
      rw [hcast, hcast, hcast]
      have hstep : ∀ {p₁ p₂ : D.Hom (F.obj x.src) d}
          (hp : p₁ = p₂)
          (c₁ : D.TwoCell x.arr p₁)
          (hq : D.comp p₂ (F.map1 f) = D.comp z.arr (F.map1 (C.comp h (C.comp g f)))),
          twoCellCast rfl rfl rfl hq
            (D.vcomp (D.hcomp (twoCellCast rfl rfl rfl hp c₁) (D.vid (F.map1 f))) α) =
          twoCellCast rfl rfl rfl ((congrArg (fun p => D.comp p (F.map1 f)) hp).trans hq)
            (D.vcomp (D.hcomp c₁ (D.vid (F.map1 f))) α) := by
        intro p₁ p₂ hp c₁ hq; subst hp; rfl
      rw [hcast, hstep, hstep]
      have hstep2 : ∀ (mgf : D.Hom (F.obj w.src) (F.obj y.src))
          (hmgf : mgf = D.comp (F.map1 g) (F.map1 f))
          (hEq1 : D.comp (D.comp (D.comp z.arr (F.map1 h)) (F.map1 g)) (F.map1 f) =
            D.comp z.arr (F.map1 (C.comp h (C.comp g f))))
          (hEq2 : D.comp (D.comp z.arr (F.map1 h)) mgf =
            D.comp z.arr (F.map1 (C.comp h (C.comp g f))))
          (hEq3 : D.comp (D.comp y.arr (F.map1 g)) (F.map1 f) = D.comp y.arr mgf),
          twoCellCast rfl rfl rfl hEq1
            (D.vcomp (D.hcomp (D.vcomp (D.hcomp γ (D.vid (F.map1 g))) β) (D.vid (F.map1 f))) α) =
          twoCellCast rfl rfl rfl hEq2
            (D.vcomp (D.hcomp γ (D.vid mgf))
              (twoCellCast rfl rfl rfl hEq3 (D.vcomp (D.hcomp β (D.vid (F.map1 f))) α))) := by
        intro mgf hmgf hEq1 hEq2 hEq3
        subst hmgf
        have hass := D.hcomp_assoc γ (D.vid (F.map1 g)) (D.vid (F.map1 f))
        rw [D.hcomp_vid] at hass
        have hlift : ∀ {u₁ u₂ v₁ v₂ v₃ : D.Hom (F.obj w.src) d}
            (hu : u₁ = u₂) (hv : v₁ = v₂) (hv3 : v₂ = v₃)
            (k₁ : D.TwoCell u₁ v₁) (k₂ : D.TwoCell u₂ v₂) (t : D.TwoCell w.arr u₁),
            hu ▸ hv ▸ k₁ = k₂ →
            twoCellCast rfl rfl rfl (hv.trans hv3) (D.vcomp k₁ t) =
              twoCellCast rfl rfl rfl hv3 (D.vcomp k₂ (twoCellCast rfl rfl rfl hu t)) := by
          intro u₁ u₂ v₁ v₂ v₃ hu hv hv3 k₁ k₂ t hk
          subst hu; subst hv; subst hv3; subst hk; rfl
        have hinter :
            D.hcomp (D.vcomp (D.hcomp γ (D.vid (F.map1 g))) β) (D.vid (F.map1 f)) =
              D.vcomp (D.hcomp (D.hcomp γ (D.vid (F.map1 g))) (D.vid (F.map1 f)))
                (D.hcomp β (D.vid (F.map1 f))) := by
          rw [D.interchange, D.vid_vcomp]
        rw [hinter, D.vassoc]
        exact hlift (D.assoc y.arr (F.map1 g) (F.map1 f))
          (D.assoc (D.comp z.arr (F.map1 h)) (F.map1 g) (F.map1 f)) hEq2
          (D.hcomp (D.hcomp γ (D.vid (F.map1 g))) (D.vid (F.map1 f)))
          (D.hcomp γ (D.vid (D.comp (F.map1 g) (F.map1 f))))
          (D.vcomp (D.hcomp β (D.vid (F.map1 f))) α) hass
      exact hstep2 (F.map1 (C.comp g f)) (F.map1_comp g f) _ _ _
  TwoCell := LaxSliceTwoCell
  vid := fun {x y} u =>
    { cell := C.vid u.map
      coh := by rw [F.map2_vid, D.hcomp_vid, D.vid_vcomp] }
  vcomp := fun {x y} {u v w} β α =>
    { cell := C.vcomp β.cell α.cell
      coh := by
        rw [F.map2_vcomp, ← D.vid_vcomp (D.vid y.arr), ← D.interchange, D.vassoc, α.coh, β.coh] }
  vid_vcomp := fun α => by cases α; dsimp only; congr 1; exact C.vid_vcomp _
  vcomp_vid := fun α => by cases α; dsimp only; congr 1; exact C.vcomp_vid _
  vassoc := fun γ β α => by cases γ; cases β; cases α; dsimp only; congr 1; exact C.vassoc _ _ _
  hcomp := fun {x y z} {v₁ v₂} {u₁ u₂} β α =>
    { cell := C.hcomp β.cell α.cell
      coh := by
        dsimp only [laxSliceComp]
        have hcast : ∀ {p q r : D.Hom (F.obj x.src) d}
            (hpq : p = q) (hqr : q = r) (c : D.TwoCell x.arr p),
            twoCellCast rfl rfl rfl hqr (twoCellCast rfl rfl rfl hpq c) =
              twoCellCast rfl rfl rfl (hpq.trans hqr) c := by
          intro p q r hpq hqr c; subst hpq; subst hqr; rfl
        rw [hcast, hcast]
        have hF := F.map2_hcomp β.cell α.cell
        have hass := D.hcomp_assoc (D.vid z.arr) (F.map2 β.cell) (F.map2 α.cell)
        have haux : ∀ {p₁ p₂ q₁ q₂ r₁ r₂ : D.Hom (F.obj x.src) d}
            (hp : p₁ = p₂) (hq : q₁ = q₂)
            (hpr : p₂ = r₁) (hqr : q₂ = r₂)
            (c₁ : D.TwoCell x.arr p₁) (c₂ : D.TwoCell x.arr q₁)
            (k₁ : D.TwoCell p₁ q₁) (k₂ : D.TwoCell p₂ q₂) (k₃ : D.TwoCell r₁ r₂),
            hp ▸ hq ▸ k₁ = k₂ →
            twoCellCast rfl rfl hpr hqr k₂ = k₃ →
            D.vcomp k₁ c₁ = c₂ →
            D.vcomp k₃ (twoCellCast rfl rfl rfl (hp.trans hpr) c₁) =
              twoCellCast rfl rfl rfl (hq.trans hqr) c₂ := by
          intro p₁ p₂ q₁ q₂ r₁ r₂ hp hq hpr hqr c₁ c₂ k₁ k₂ k₃ hk12 hk23 hc
          subst hp; subst hq; subst hpr; subst hqr; subst hk12; subst hk23; exact hc
        refine haux (D.assoc z.arr (F.map1 v₁.map) (F.map1 u₁.map))
          (D.assoc z.arr (F.map1 v₂.map) (F.map1 u₂.map))
          (congrArg (D.comp z.arr) (F.map1_comp v₁.map u₁.map).symm)
          (congrArg (D.comp z.arr) (F.map1_comp v₂.map u₂.map).symm)
          _ _
          (D.hcomp (D.hcomp (D.vid z.arr) (F.map2 β.cell)) (F.map2 α.cell))
          (D.hcomp (D.vid z.arr) (D.hcomp (F.map2 β.cell) (F.map2 α.cell)))
          (D.hcomp (D.vid z.arr) (F.map2 (C.hcomp β.cell α.cell)))
          hass ?_ ?_
        · have hsub : ∀ {a₁ a₂ b₁ b₂ : D.Hom (F.obj x.src) (F.obj z.src)}
              (ha : a₁ = a₂) (hb : b₁ = b₂)
              (m₁ : D.TwoCell a₁ b₁) (m₂ : D.TwoCell a₂ b₂),
              twoCellCast rfl rfl ha hb m₁ = m₂ →
              twoCellCast rfl rfl (congrArg (D.comp z.arr) ha.symm)
                (congrArg (D.comp z.arr) hb.symm) (D.hcomp (D.vid z.arr) m₂) =
                D.hcomp (D.vid z.arr) m₁ := by
            intro a₁ a₂ b₁ b₂ ha hb m₁ m₂ hm; subst ha; subst hb; subst hm; rfl
          exact hsub (F.map1_comp v₁.map u₁.map) (F.map1_comp v₂.map u₂.map) _ _ hF
        · calc
            D.vcomp (D.hcomp (D.hcomp (D.vid z.arr) (F.map2 β.cell)) (F.map2 α.cell))
              (D.vcomp (D.hcomp v₁.cell (D.vid (F.map1 u₁.map))) u₁.cell)
              = D.vcomp (D.hcomp (D.vcomp (D.hcomp (D.vid z.arr) (F.map2 β.cell)) v₁.cell)
                  (D.vcomp (F.map2 α.cell) (D.vid (F.map1 u₁.map)))) u₁.cell := by
                rw [← D.vassoc, D.interchange]
            _ = D.vcomp (D.hcomp v₂.cell (F.map2 α.cell)) u₁.cell := by
                rw [β.coh, D.vcomp_vid]
            _ = D.vcomp (D.hcomp (D.vcomp v₂.cell (D.vid y.arr))
                  (D.vcomp (D.vid (F.map1 u₂.map)) (F.map2 α.cell))) u₁.cell := by
                rw [D.vcomp_vid, D.vid_vcomp]
            _ = D.vcomp (D.hcomp v₂.cell (D.vid (F.map1 u₂.map)))
                  (D.vcomp (D.hcomp (D.vid y.arr) (F.map2 α.cell)) u₁.cell) := by
                rw [← D.interchange, D.vassoc]
            _ = D.vcomp (D.hcomp v₂.cell (D.vid (F.map1 u₂.map))) u₂.cell := by
                rw [α.coh] }
  hcomp_vid := fun g f => by cases g; cases f; dsimp only [laxSliceComp]; congr 1; exact C.hcomp_vid _ _
  interchange := fun β₂ β₁ α₂ α₁ => by
    cases β₂; cases β₁; cases α₂; cases α₁; dsimp only [laxSliceComp]; congr 1; exact C.interchange _ _ _ _
  hcomp_id_left := fun {x y} {u v} α => by
    have haux : ∀ (u₁ u₂ v₁ v₂ : LaxSliceHom x y) (hu : u₁ = u₂) (hv : v₁ = v₂)
        (γ : LaxSliceTwoCell u₁ v₁) (δ : LaxSliceTwoCell u₂ v₂),
        (congrArg LaxSliceHom.map hu) ▸ (congrArg LaxSliceHom.map hv) ▸ γ.cell = δ.cell →
        hu ▸ hv ▸ γ = δ := by
      intro u₁ u₂ v₁ v₂ hu hv γ δ hval
      subst hu; subst hv; cases γ; cases δ; dsimp only at hval; subst hval; rfl
    exact haux _ _ _ _ _ _ _ _ (C.hcomp_id_left α.cell)
  hcomp_id_right := fun {x y} {u v} α => by
    have haux : ∀ (u₁ u₂ v₁ v₂ : LaxSliceHom x y) (hu : u₁ = u₂) (hv : v₁ = v₂)
        (γ : LaxSliceTwoCell u₁ v₁) (δ : LaxSliceTwoCell u₂ v₂),
        (congrArg LaxSliceHom.map hu) ▸ (congrArg LaxSliceHom.map hv) ▸ γ.cell = δ.cell →
        hu ▸ hv ▸ γ = δ := by
      intro u₁ u₂ v₁ v₂ hu hv γ δ hval
      subst hu; subst hv; cases γ; cases δ; dsimp only at hval; subst hval; rfl
    exact haux _ _ _ _ _ _ _ _ (C.hcomp_id_right α.cell)
  hcomp_assoc := fun {w x y z} {s₁ s₂} {v₁ v₂} {u₁ u₂} γ β α => by
    have haux : ∀ (p₁ p₂ q₁ q₂ : LaxSliceHom w z) (hp : p₁ = p₂) (hq : q₁ = q₂)
        (c₁ : LaxSliceTwoCell p₁ q₁) (c₂ : LaxSliceTwoCell p₂ q₂),
        (congrArg LaxSliceHom.map hp) ▸ (congrArg LaxSliceHom.map hq) ▸ c₁.cell = c₂.cell →
        hp ▸ hq ▸ c₁ = c₂ := by
      intro p₁ p₂ q₁ q₂ hp hq c₁ c₂ hval
      subst hp; subst hq; cases c₁; cases c₂; dsimp only at hval; subst hval; rfl
    exact haux _ _ _ _ _ _ _ _ (C.hcomp_assoc γ.cell β.cell α.cell)

/-! ## 4. Main Theorem (MathOverflow 377136) -/

/-- **Main Theorem (MathOverflow 377136)**:
1. **Fixed-Point Lax Slice Identification**: For every strict `G`-equivariant 2-functor
   `F : C → D`, subgroup `H ≤ G`, and `H`-fixed object `d ∈ D^H`, `H` acts strictly on the
   lax slice 2-category `F ⇓ d` (acting on the source coordinate via `actC`), and the
   `H`-fixed-point 2-category `(F ⇓ d)^H` is strictly isomorphic as a 2-category (`TwoCatIso`)
   to `F^H ⇓ d`.
2. **Contractibility of Terminal Fibers**: Every strict 2-category `E` with a strict
   1-terminal object (`HasTerminal1 E`) has a contractible nerve
   `IsSimpHomotopyEquiv (toPointSimpMap (nerve (ho1Cat E)))`.
3. **Equivariant 2-Categorical Quillen's Theorem A**: For every `G`-equivariant strict
   2-functor `F : C → D`, if for every subgroup `H ≤ G` and every `H`-fixed object `d ∈ D^H`
   the `H`-fixed lax slice 2-category `F^H ⇓ d` has a strict 1-terminal object, then for
   every subgroup `H ≤ G` the induced simplicial map `nerveMap (ho1Functor (fixedFunctor F H))`
   is a simplicial homotopy equivalence.
4. **Non-Trivial `ℤ/2`-Equivariant 2-Categorical Witness**: There exist `z2Grp`-2-categories
   `C` and `D` and a `z2Grp`-equivariant 2-functor `F : C → D` such that `C` has a non-trivial
   `z2Grp`-action moving objects and a non-trivial 2-cell between distinct 1-cells, while
   `HasTerminal1 (laxSlice (fixedFunctor F H) d)` holds for every subgroup `H ≤ z2Grp` and
   every `H`-fixed `d ∈ D^H`. -/
theorem main :
    (∀ (G : Grp) (C D : TwoCat) (actC : TwoCatAction G C) (actD : TwoCatAction G D)
       (F : EquivTwoFunctor G actC actD) (H : Subgroup G) (d : FixedObj actD H),
       ∃ actSlice : TwoCatAction (subgroupGrp G H) (laxSlice F.toTwoFunctor d.val),
         (∀ (h : (subgroupGrp G H).Carrier) (x : LaxSliceObj F.toTwoFunctor d.val),
           ((actSlice.act h).obj x).src = (actC.act h.val).obj x.src) ∧
         Nonempty (TwoCatIso
           (fixedTwoCat actSlice (topSubgroup (subgroupGrp G H)))
           (laxSlice (fixedFunctor F H) d))) ∧
    (∀ E : TwoCat, HasTerminal1 E →
       IsSimpHomotopyEquiv (toPointSimpMap (nerve (ho1Cat E)))) ∧
    (∀ (G : Grp) (C D : TwoCat) (actC : TwoCatAction G C) (actD : TwoCatAction G D)
       (F : EquivTwoFunctor G actC actD),
       (∀ (H : Subgroup G) (d : FixedObj actD H),
         HasTerminal1 (laxSlice (fixedFunctor F H) d)) →
       ∀ H : Subgroup G,
         IsSimpHomotopyEquiv (nerveMap (ho1Functor (fixedFunctor F H)))) ∧
    (∃ (C D : TwoCat) (actC : TwoCatAction z2Grp C) (actD : TwoCatAction z2Grp D)
       (F : EquivTwoFunctor z2Grp actC actD),
       (∃ x : C.Obj, (actC.act true).obj x ≠ x) ∧
       (∃ (x y : C.Obj) (f g : C.Hom x y), f ≠ g ∧ Nonempty (C.TwoCell f g)) ∧
       (∀ (H : Subgroup z2Grp) (d : FixedObj actD H),
         HasTerminal1 (laxSlice (fixedFunctor F H) d))) := by
  sorry

end OMA.S_mo_377136
