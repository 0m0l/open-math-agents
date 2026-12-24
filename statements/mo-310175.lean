import Mathlib.Init

/-!
# Explicit Data for Eₙ-Monoidal Model, Relative, and Simplicial Categories (MO 310175)

We formalize from first principles the three questions of MO 310175 on explicit
`E₁`-, `E₂`-, and `Eₙ`-monoidal structures for relative, simplicial, and monoidal
categories (without requiring biclosedness):

1. **Explicit `E₁`-Monoidal Data on Relative & Simplicial Categories (No Biclosedness)**:
   - A `RelMonoidalCat` (a strict monoidal small category equipped with a wide subcategory
     `W` of weak equivalences closed under `⊗`, with no biclosedness assumption) canonically
     induces a strict monoidal structure on its zig-zag homotopy category `Ho(R)` with the
     exact same unit and tensor product on objects.
   - A `SimpMonoidalCat` (a simplicially enriched strict monoidal category, with no
     biclosedness assumption) canonically induces both a strict monoidal structure on its
     homotopy category `π₀(X)` (with the same unit and tensor product on objects) and a
     relative tensor functor `Rel(X × X) → Rel(X)` on Barwick–Kan relativizations preserving
     Cartesian weak equivalences.
2. **Not All `E₂` Enhancements Come from On-the-Nose Braidings (and `E₂` vs. `E₃`/Symmetric)**:
   - We construct the explicit relative monoidal category `wordInvRelMon` on `List Bool`
     ordered by equal letter counts and inversion number `inv(u) ≤ inv(v)` (with all
     morphisms in `W`). Its homotopy category `Ho(wordInvRelMon)` is **strictly symmetric
     monoidal** (hence `E₂`- and `E∞`-monoidal), yet `wordInvRelMon.mon` admits **no
     on-the-nose braiding** (indeed `Hom([true] ⊗ [false], [false] ⊗ [true])` is empty).
   - We also construct `intBraidMonCat` (objects `Int`, `Hom m n = PLift (m = n) × Int`,
     braiding `β_{m,n} = m * n`), a genuine braided (`E₂`) monoidal category that is
     strictly non-symmetric (`β_{1,1} ∘ β_{1,1} ≠ id`).
3. **Connectedness of Function Complexes vs. `Eₙ`-Monoidality & Stabilization Threshold**:
   - **Not Necessary**: The symmetric monoidal groupoid `bZ2MonCat` (`B(ℤ/2)`) is strictly
     symmetric monoidal (hence `Eₙ` for all `n`), yet `π₀` of its hom-simplicial-set
     `Hom(*, *)` has 2 distinct components (not even 0-connected).
   - **Not Sufficient without Coherence**: On `intBraidMonCat`, the constant family
     `γ_{m,n} = 1` gives natural isomorphisms `m ⊗ n ≃ n ⊗ m` for all `m, n`, yet violates
     the hexagon coherence axiom.
   - **Positive Stabilization (Thin / Contractible Homs ⇒ Automatic Coherence)**: For any
     strict monoidal category whose hom-sets are subsingletons, any family of morphisms
     `β_{x,y} : x ⊗ y → y ⊗ x` automatically upgrades to a symmetric braiding.
-/

namespace OMA.S_mo_310175

/-! ## Section 1: Small Categories, Strict Monoidal Categories, and Braidings -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Transport a morphism along equalities of domain and codomain. -/
def homCast {C : SmallCat} {x₁ x₂ y₁ y₂ : C.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : C.Hom x₁ y₁) : C.Hom x₂ y₂ :=
  hx ▸ hy ▸ f

/-- A strict monoidal small category (no biclosedness assumed). -/
structure StrictMonCat where
  cat : SmallCat
  unit : cat.Obj
  tensorObj : cat.Obj → cat.Obj → cat.Obj
  tensorHom : ∀ {x₁ y₁ x₂ y₂ : cat.Obj},
    cat.Hom x₁ y₁ → cat.Hom x₂ y₂ → cat.Hom (tensorObj x₁ x₂) (tensorObj y₁ y₂)
  tensor_id : ∀ x y : cat.Obj, tensorHom (cat.id x) (cat.id y) = cat.id (tensorObj x y)
  tensor_comp : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : cat.Obj}
    (g₁ : cat.Hom y₁ z₁) (f₁ : cat.Hom x₁ y₁) (g₂ : cat.Hom y₂ z₂) (f₂ : cat.Hom x₂ y₂),
    tensorHom (cat.comp g₁ f₁) (cat.comp g₂ f₂) =
      cat.comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  tensor_assoc : ∀ x y z : cat.Obj,
    tensorObj (tensorObj x y) z = tensorObj x (tensorObj y z)
  left_unit : ∀ x : cat.Obj, tensorObj unit x = x
  right_unit : ∀ x : cat.Obj, tensorObj x unit = x
  tensorHom_assoc : ∀ {x₁ y₁ x₂ y₂ x₃ y₃ : cat.Obj}
    (f : cat.Hom x₁ y₁) (g : cat.Hom x₂ y₂) (h : cat.Hom x₃ y₃),
    homCast (tensor_assoc x₁ x₂ x₃) (tensor_assoc y₁ y₂ y₃) (tensorHom (tensorHom f g) h) =
      tensorHom f (tensorHom g h)
  tensorHom_left_unit : ∀ {x y : cat.Obj} (f : cat.Hom x y),
    homCast (left_unit x) (left_unit y) (tensorHom (cat.id unit) f) = f
  tensorHom_right_unit : ∀ {x y : cat.Obj} (f : cat.Hom x y),
    homCast (right_unit x) (right_unit y) (tensorHom f (cat.id unit)) = f

/-- An on-the-nose braiding (`E₂` structure) on a strict monoidal category. -/
structure Braiding (M : StrictMonCat) where
  beta : ∀ x y : M.cat.Obj, M.cat.Hom (M.tensorObj x y) (M.tensorObj y x)
  betaInv : ∀ x y : M.cat.Obj, M.cat.Hom (M.tensorObj y x) (M.tensorObj x y)
  left_inv : ∀ x y : M.cat.Obj, M.cat.comp (betaInv x y) (beta x y) = M.cat.id (M.tensorObj x y)
  right_inv : ∀ x y : M.cat.Obj, M.cat.comp (beta x y) (betaInv x y) = M.cat.id (M.tensorObj y x)
  nat : ∀ {x₁ y₁ x₂ y₂ : M.cat.Obj} (f : M.cat.Hom x₁ y₁) (g : M.cat.Hom x₂ y₂),
    M.cat.comp (beta y₁ y₂) (M.tensorHom f g) = M.cat.comp (M.tensorHom g f) (beta x₁ x₂)
  hex1 : ∀ x y z : M.cat.Obj,
    M.cat.comp (M.tensorHom (M.cat.id y) (beta x z))
               (homCast (M.tensor_assoc x y z) (M.tensor_assoc y x z)
                 (M.tensorHom (beta x y) (M.cat.id z))) =
      homCast rfl (M.tensor_assoc y z x) (beta x (M.tensorObj y z))
  hex2 : ∀ x y z : M.cat.Obj,
    M.cat.comp (M.tensorHom (beta x z) (M.cat.id y))
               (homCast (M.tensor_assoc x y z).symm (M.tensor_assoc x z y).symm
                 (M.tensorHom (M.cat.id x) (beta y z))) =
      homCast rfl (M.tensor_assoc z x y).symm (beta (M.tensorObj x y) z)

/-- A braiding is symmetric (`E∞` / `E₃`) if `β_{y,x} ∘ β_{x,y} = id`. -/
def Braiding.IsSymmetric {M : StrictMonCat} (B : Braiding M) : Prop :=
  ∀ x y : M.cat.Obj, M.cat.comp (B.beta y x) (B.beta x y) = M.cat.id (M.tensorObj x y)

/-! ## Section 2: Relative Monoidal Categories & Zig-Zag Homotopy Category `Ho(R)` -/

/-- A small relative category `(C, W)`. -/
structure RelCat where
  cat : SmallCat
  W : ∀ {x y : cat.Obj}, cat.Hom x y → Prop
  W_id : ∀ x : cat.Obj, W (cat.id x)
  W_comp : ∀ {x y z : cat.Obj} {g : cat.Hom y z} {f : cat.Hom x y},
    W g → W f → W (cat.comp g f)

/-- A relative functor preserving weak equivalences. -/
structure RelFunctor (A B : RelCat) where
  toFunctor : CatFunctor A.cat B.cat
  map_W : ∀ {x y : A.cat.Obj} {f : A.cat.Hom x y}, A.W f → B.W (toFunctor.map f)

/-- Explicit `E₁`-monoidal data on a relative category (no biclosedness required):
    a strict monoidal structure whose tensor product preserves weak equivalences. -/
structure RelMonoidalCat where
  mon : StrictMonCat
  W : ∀ {x y : mon.cat.Obj}, mon.cat.Hom x y → Prop
  W_id : ∀ x : mon.cat.Obj, W (mon.cat.id x)
  W_comp : ∀ {x y z : mon.cat.Obj} {g : mon.cat.Hom y z} {f : mon.cat.Hom x y},
    W g → W f → W (mon.cat.comp g f)
  W_tensor : ∀ {x₁ y₁ x₂ y₂ : mon.cat.Obj}
    {f : mon.cat.Hom x₁ y₁} {g : mon.cat.Hom x₂ y₂},
    W f → W g → W (mon.tensorHom f g)

/-- Underlying relative category of a `RelMonoidalCat`. -/
def RelMonoidalCat.toRelCat (R : RelMonoidalCat) : RelCat where
  cat := R.mon.cat
  W := R.W
  W_id := R.W_id
  W_comp := R.W_comp

/-- Zig-zag paths of morphisms in `C` and formal inverses of morphisms in `W`. -/
inductive ZigZag (R : RelCat) : R.cat.Obj → R.cat.Obj → Type where
  | nil (x : R.cat.Obj) : ZigZag R x x
  | fwd {x y z : R.cat.Obj} (f : R.cat.Hom x y) (rest : ZigZag R y z) : ZigZag R x z
  | bwd {x y z : R.cat.Obj} (w : R.cat.Hom y x) (hw : R.W w) (rest : ZigZag R y z) : ZigZag R x z

/-- Concatenation of zig-zags. -/
def ZigZag.append {R : RelCat} {x y z : R.cat.Obj} :
    ZigZag R x y → ZigZag R y z → ZigZag R x z
  | .nil _, q => q
  | .fwd f rest, q => .fwd f (rest.append q)
  | .bwd w hw rest, q => .bwd w hw (rest.append q)

/-- Congruence relation defining the homotopy category `Ho(R) = C[W⁻¹]`. -/
inductive HoRel (R : RelCat) : ∀ {x y : R.cat.Obj}, ZigZag R x y → ZigZag R x y → Prop where
  | fwd_id {x y : R.cat.Obj} (p : ZigZag R x y) :
      HoRel R (.fwd (R.cat.id x) p) p
  | fwd_comp {x y z w : R.cat.Obj} (f : R.cat.Hom x y) (g : R.cat.Hom y z) (p : ZigZag R z w) :
      HoRel R (.fwd f (.fwd g p)) (.fwd (R.cat.comp g f) p)
  | bwd_fwd {x y z : R.cat.Obj} (w : R.cat.Hom x y) (hw : R.W w) (p : ZigZag R x z) :
      HoRel R (.fwd w (.bwd w hw p)) p
  | fwd_bwd {x y z : R.cat.Obj} (w : R.cat.Hom y x) (hw : R.W w) (p : ZigZag R x z) :
      HoRel R (.bwd w hw (.fwd w p)) p
  | cong_fwd {x y z : R.cat.Obj} (f : R.cat.Hom x y) {p q : ZigZag R y z} :
      HoRel R p q → HoRel R (.fwd f p) (.fwd f q)
  | cong_bwd {x y z : R.cat.Obj} (w : R.cat.Hom y x) (hw : R.W w) {p q : ZigZag R y z} :
      HoRel R p q → HoRel R (.bwd w hw p) (.bwd w hw q)

/-- The homotopy category `Ho(R) = C[W⁻¹]` of a relative category `R`. -/
def HoCat (R : RelCat) : SmallCat where
  Obj := R.cat.Obj
  Hom := fun x y => Quot (HoRel R (x := x) (y := y))
  id := fun x => Quot.mk (HoRel R) (.nil x)
  comp := fun g f =>
    Quot.lift (fun p =>
      Quot.lift (fun q => Quot.mk (HoRel R) (p.append q))
        (fun _ _ hq => Quot.sound (by
          have hr : ∀ {a b c : R.cat.Obj} (u : ZigZag R a b) {v₁ v₂ : ZigZag R b c},
              HoRel R v₁ v₂ → HoRel R (u.append v₁) (u.append v₂) := by
            intro a b c u v₁ v₂ hv
            induction u with
            | nil _ => exact hv
            | fwd e _ ih => exact HoRel.cong_fwd e (ih hv)
            | bwd w hw _ ih => exact HoRel.cong_bwd w hw (ih hv)
          exact hr p hq)) g)
      (fun _ _ hp => by
        induction g using Quot.ind with
        | _ q =>
          have hl : ∀ {a b c : R.cat.Obj} {u₁ u₂ : ZigZag R a b} (v : ZigZag R b c),
              HoRel R u₁ u₂ → HoRel R (u₁.append v) (u₂.append v) := by
            intro a b c u₁ u₂ v hu
            induction hu with
            | fwd_id p => exact HoRel.fwd_id (p.append v)
            | fwd_comp e₁ e₂ p => exact HoRel.fwd_comp e₁ e₂ (p.append v)
            | bwd_fwd w hw p => exact HoRel.bwd_fwd w hw (p.append v)
            | fwd_bwd w hw p => exact HoRel.fwd_bwd w hw (p.append v)
            | cong_fwd e _ ih => exact HoRel.cong_fwd e (ih v)
            | cong_bwd w hw _ ih => exact HoRel.cong_bwd w hw (ih v)
          exact Quot.sound (hl q hp)) f
  id_comp := fun f => by
    induction f using Quot.ind with
    | _ p =>
      have hnil : ∀ {a b : R.cat.Obj} (u : ZigZag R a b), u.append (.nil b) = u := by
        intro a b u
        induction u with
        | nil _ => rfl
        | fwd e _ ih => exact congrArg (ZigZag.fwd e) ih
        | bwd w hw _ ih => exact congrArg (ZigZag.bwd w hw) ih
      exact congrArg (Quot.mk (HoRel R)) (hnil p)
  comp_id := fun f => by
    induction f using Quot.ind with
    | _ _ => rfl
  assoc := fun h g f => by
    induction f using Quot.ind with
    | _ p =>
      induction g using Quot.ind with
      | _ q =>
        induction h using Quot.ind with
        | _ r =>
          have hassoc : ∀ {a b c d : R.cat.Obj}
              (u : ZigZag R a b) (v : ZigZag R b c) (w : ZigZag R c d),
              (u.append v).append w = u.append (v.append w) := by
            intro a b c d u v w
            induction u with
            | nil _ => rfl
            | fwd e _ ih => exact congrArg (ZigZag.fwd e) (ih v)
            | bwd e he _ ih => exact congrArg (ZigZag.bwd e he) (ih v)
          exact congrArg (Quot.mk (HoRel R)) (hassoc p q r).symm

/-! ## Section 3: Simplicial Monoidal Categories, `π₀`, and Barwick–Kan Relativization -/

/-- Monotone maps `[m] → [n]` in the simplex category `Δ`. -/
structure SimplexMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity in `Δ`. -/
def SimplexMap.id (n : Nat) : SimplexMap n n where
  toFun := fun i => i
  mono := fun _ _ h => h

/-- Composition in `Δ`. -/
def SimplexMap.comp {k m n : Nat} (g : SimplexMap m n) (f : SimplexMap k m) :
    SimplexMap k n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun i j h => g.mono (f.toFun i) (f.toFun j) (f.mono i j h)

/-- Vertex `0` in `Δ¹`. -/
def SimplexMap.face1 : SimplexMap 0 1 where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩
  mono := fun _ _ _ => Nat.le_refl 0

/-- Vertex `1` in `Δ¹`. -/
def SimplexMap.face0 : SimplexMap 0 1 where
  toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩
  mono := fun _ _ _ => Nat.le_refl 1

/-- Explicit `E₁`-monoidal data on a simplicially enriched category (no biclosedness required). -/
structure SimpMonoidalCat where
  Obj : Type
  Hom : Nat → Obj → Obj → Type
  id : ∀ (n : Nat) (x : Obj), Hom n x x
  comp : ∀ {n : Nat} {x y z : Obj}, Hom n y z → Hom n x y → Hom n x z
  id_comp : ∀ {n : Nat} {x y : Obj} (f : Hom n x y), comp (id n y) f = f
  comp_id : ∀ {n : Nat} {x y : Obj} (f : Hom n x y), comp f (id n x) = f
  assoc : ∀ {n : Nat} {w x y z : Obj} (h : Hom n y z) (g : Hom n x y) (f : Hom n w x),
    comp (comp h g) f = comp h (comp g f)
  reindex : ∀ {m n : Nat} {x y : Obj}, SimplexMap m n → Hom n x y → Hom m x y
  reindex_id : ∀ {n : Nat} {x y : Obj} (f : Hom n x y), reindex (SimplexMap.id n) f = f
  reindex_comp : ∀ {k m n : Nat} {x y : Obj} (g : SimplexMap m n) (f : SimplexMap k m)
    (u : Hom n x y), reindex (SimplexMap.comp g f) u = reindex f (reindex g u)
  reindex_map_id : ∀ {m n : Nat} {x : Obj} (α : SimplexMap m n),
    reindex α (id n x) = id m x
  reindex_map_comp : ∀ {m n : Nat} {x y z : Obj} (α : SimplexMap m n)
    (g : Hom n y z) (f : Hom n x y),
    reindex α (comp g f) = comp (reindex α g) (reindex α f)
  unit : Obj
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {n : Nat} {x₁ y₁ x₂ y₂ : Obj},
    Hom n x₁ y₁ → Hom n x₂ y₂ → Hom n (tensorObj x₁ x₂) (tensorObj y₁ y₂)
  tensor_id : ∀ (n : Nat) (x y : Obj), tensorHom (id n x) (id n y) = id n (tensorObj x y)
  tensor_comp : ∀ {n : Nat} {x₁ y₁ z₁ x₂ y₂ z₂ : Obj}
    (g₁ : Hom n y₁ z₁) (f₁ : Hom n x₁ y₁) (g₂ : Hom n y₂ z₂) (f₂ : Hom n x₂ y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  tensor_reindex : ∀ {m n : Nat} {x₁ y₁ x₂ y₂ : Obj} (α : SimplexMap m n)
    (f : Hom n x₁ y₁) (g : Hom n x₂ y₂),
    reindex α (tensorHom f g) = tensorHom (reindex α f) (reindex α g)
  tensor_assoc : ∀ x y z : Obj, tensorObj (tensorObj x y) z = tensorObj x (tensorObj y z)
  left_unit : ∀ x : Obj, tensorObj unit x = x
  right_unit : ∀ x : Obj, tensorObj x unit = x
  tensorHom_assoc : ∀ {n : Nat} {x₁ y₁ x₂ y₂ x₃ y₃ : Obj}
    (f : Hom n x₁ y₁) (g : Hom n x₂ y₂) (h : Hom n x₃ y₃),
    (tensor_assoc x₁ x₂ x₃ ▸ tensor_assoc y₁ y₂ y₃ ▸ tensorHom (tensorHom f g) h) =
      tensorHom f (tensorHom g h)
  tensorHom_left_unit : ∀ {n : Nat} {x y : Obj} (f : Hom n x y),
    (left_unit x ▸ left_unit y ▸ tensorHom (id n unit) f) = f
  tensorHom_right_unit : ∀ {n : Nat} {x y : Obj} (f : Hom n x y),
    (right_unit x ▸ right_unit y ▸ tensorHom f (id n unit)) = f

/-- 1-simplex path relation on 0-morphisms of a simplicial monoidal category. -/
def SimpHomEdge (X : SimpMonoidalCat) {x y : X.Obj} (f g : X.Hom 0 x y) : Prop :=
  ∃ e : X.Hom 1 x y, X.reindex SimplexMap.face1 e = f ∧ X.reindex SimplexMap.face0 e = g

/-- Homotopy category `π₀(X)` of a simplicial monoidal category. -/
def pi0Cat (X : SimpMonoidalCat) : SmallCat where
  Obj := X.Obj
  Hom := fun x y => Quot (SimpHomEdge X (x := x) (y := y))
  id := fun x => Quot.mk (SimpHomEdge X) (X.id 0 x)
  comp := fun g f =>
    Quot.lift (fun f0 =>
      Quot.lift (fun g0 => Quot.mk (SimpHomEdge X) (X.comp g0 f0))
        (fun _ _ ⟨e, h1, h0⟩ => by
          let toZero1 : SimplexMap 1 0 := ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ _ _ => Nat.le_refl 0⟩
          have hf1 : SimplexMap.comp toZero1 SimplexMap.face1 = SimplexMap.id 0 := by
            change SimplexMap.mk _ _ = SimplexMap.mk _ _
            congr 1; funext i
            exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm
          have hf0 : SimplexMap.comp toZero1 SimplexMap.face0 = SimplexMap.id 0 := by
            change SimplexMap.mk _ _ = SimplexMap.mk _ _
            congr 1; funext i
            exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm
          exact Quot.sound ⟨X.comp e (X.reindex toZero1 f0),
            by rw [X.reindex_map_comp, ← X.reindex_comp, hf1, X.reindex_id, h1],
            by rw [X.reindex_map_comp, ← X.reindex_comp, hf0, X.reindex_id, h0]⟩) g)
      (fun _ _ ⟨e, h1, h0⟩ => by
        induction g using Quot.ind with
        | _ g0 =>
          let toZero1 : SimplexMap 1 0 := ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ _ _ => Nat.le_refl 0⟩
          have hf1 : SimplexMap.comp toZero1 SimplexMap.face1 = SimplexMap.id 0 := by
            change SimplexMap.mk _ _ = SimplexMap.mk _ _
            congr 1; funext i
            exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm
          have hf0 : SimplexMap.comp toZero1 SimplexMap.face0 = SimplexMap.id 0 := by
            change SimplexMap.mk _ _ = SimplexMap.mk _ _
            congr 1; funext i
            exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm
          exact Quot.sound ⟨X.comp (X.reindex toZero1 g0) e,
            by rw [X.reindex_map_comp, ← X.reindex_comp, hf1, X.reindex_id, h1],
            by rw [X.reindex_map_comp, ← X.reindex_comp, hf0, X.reindex_id, h0]⟩) f
  id_comp := fun f => by
    induction f using Quot.ind with
    | _ f0 => exact congrArg (Quot.mk (SimpHomEdge X)) (X.id_comp f0)
  comp_id := fun f => by
    induction f using Quot.ind with
    | _ f0 => exact congrArg (Quot.mk (SimpHomEdge X)) (X.comp_id f0)
  assoc := fun h g f => by
    induction f using Quot.ind with
    | _ f0 =>
      induction g using Quot.ind with
      | _ g0 =>
        induction h using Quot.ind with
        | _ h0 => exact congrArg (Quot.mk (SimpHomEdge X)) (X.assoc h0 g0 f0)

/-- Morphisms in Barwick–Kan relativization `Rel(X) = (∫_{Δᵒᵖ} X, W_cart)`. -/
def RelSimpHom (X : SimpMonoidalCat) (a b : Nat × X.Obj) : Type :=
  SimplexMap b.1 a.1 × X.Hom b.1 a.2 b.2

/-- Cartesian weak equivalences in `Rel(X)`. -/
inductive RelSimpW (X : SimpMonoidalCat) : ∀ {a b : Nat × X.Obj}, RelSimpHom X a b → Prop where
  | cart (m n : Nat) (x : X.Obj) (α : SimplexMap n m) :
      RelSimpW X (a := (m, x)) (b := (n, x)) (α, X.id n x)

/-- Barwick–Kan relativization `Rel(X)` as a relative category. -/
def relCatOfSimpMon (X : SimpMonoidalCat) : RelCat where
  cat :=
    { Obj := Nat × X.Obj
      Hom := RelSimpHom X
      id := fun a => (SimplexMap.id a.1, X.id a.1 a.2)
      comp := fun bg af => (SimplexMap.comp af.1 bg.1, X.comp bg.2 (X.reindex bg.1 af.2))
      id_comp := fun af => by
        cases af with
        | mk α f =>
          show (SimplexMap.comp α (SimplexMap.id _), X.comp (X.id _ _) (X.reindex (SimplexMap.id _) f)) = (α, f)
          rw [X.reindex_id, X.id_comp]; rfl
      comp_id := fun af => by
        cases af with
        | mk α f =>
          show (SimplexMap.comp (SimplexMap.id _) α, X.comp f (X.reindex α (X.id _ _))) = (α, f)
          rw [X.reindex_map_id, X.comp_id]; rfl
      assoc := fun ch bg af => by
        cases af with
        | mk α f =>
          cases bg with
          | mk β g =>
            cases ch with
            | mk γ h =>
              show (SimplexMap.comp α (SimplexMap.comp β γ),
                    X.comp (X.comp h (X.reindex γ g)) (X.reindex (SimplexMap.comp β γ) f)) =
                   (SimplexMap.comp (SimplexMap.comp α β) γ,
                    X.comp h (X.reindex γ (X.comp g (X.reindex β f))))
              rw [X.reindex_map_comp, X.reindex_comp, X.assoc]; rfl }
  W := fun f => RelSimpW X f
  W_id := fun a => RelSimpW.cart a.1 a.1 a.2 (SimplexMap.id a.1)
  W_comp := fun hg hf => by
    cases hf with
    | cart m n x α =>
      cases hg with
      | cart _ k _ β =>
        show RelSimpW X (a := (m, x)) (b := (k, x))
          (SimplexMap.comp α β, X.comp (X.id k x) (X.reindex β (X.id n x)))
        rw [X.reindex_map_id, X.id_comp]
        exact RelSimpW.cart m k x (SimplexMap.comp α β)

/-- Morphisms in Barwick–Kan relativization `Rel(X × X)`. -/
def RelSimpProdHom (X : SimpMonoidalCat) (a b : Nat × (X.Obj × X.Obj)) : Type :=
  SimplexMap b.1 a.1 × (X.Hom b.1 a.2.1 b.2.1 × X.Hom b.1 a.2.2 b.2.2)

/-- Cartesian weak equivalences in `Rel(X × X)`. -/
inductive RelSimpProdW (X : SimpMonoidalCat) :
    ∀ {a b : Nat × (X.Obj × X.Obj)}, RelSimpProdHom X a b → Prop where
  | cart (m n : Nat) (x y : X.Obj) (α : SimplexMap n m) :
      RelSimpProdW X (a := (m, (x, y))) (b := (n, (x, y))) (α, (X.id n x, X.id n y))

/-- Barwick–Kan relativization `Rel(X × X)` as a relative category. -/
def relCatOfSimpProd (X : SimpMonoidalCat) : RelCat where
  cat :=
    { Obj := Nat × (X.Obj × X.Obj)
      Hom := RelSimpProdHom X
      id := fun a => (SimplexMap.id a.1, (X.id a.1 a.2.1, X.id a.1 a.2.2))
      comp := fun bg af =>
        (SimplexMap.comp af.1 bg.1,
         (X.comp bg.2.1 (X.reindex bg.1 af.2.1), X.comp bg.2.2 (X.reindex bg.1 af.2.2)))
      id_comp := fun af => by
        cases af with
        | mk α fg =>
          cases fg with
          | mk f g =>
            show (SimplexMap.comp α (SimplexMap.id _),
                  (X.comp (X.id _ _) (X.reindex (SimplexMap.id _) f),
                   X.comp (X.id _ _) (X.reindex (SimplexMap.id _) g))) = (α, (f, g))
            rw [X.reindex_id, X.reindex_id, X.id_comp, X.id_comp]; rfl
      comp_id := fun af => by
        cases af with
        | mk α fg =>
          cases fg with
          | mk f g =>
            show (SimplexMap.comp (SimplexMap.id _) α,
                  (X.comp f (X.reindex α (X.id _ _)),
                   X.comp g (X.reindex α (X.id _ _)))) = (α, (f, g))
            rw [X.reindex_map_id, X.reindex_map_id, X.comp_id, X.comp_id]; rfl
      assoc := fun ch bg af => by
        cases af with
        | mk α f12 =>
          cases bg with
          | mk β g12 =>
            cases ch with
            | mk γ h12 =>
              show (SimplexMap.comp α (SimplexMap.comp β γ),
                    (X.comp (X.comp h12.1 (X.reindex γ g12.1)) (X.reindex (SimplexMap.comp β γ) f12.1),
                     X.comp (X.comp h12.2 (X.reindex γ g12.2)) (X.reindex (SimplexMap.comp β γ) f12.2))) =
                   (SimplexMap.comp (SimplexMap.comp α β) γ,
                    (X.comp h12.1 (X.reindex γ (X.comp g12.1 (X.reindex β f12.1))),
                     X.comp h12.2 (X.reindex γ (X.comp g12.2 (X.reindex β f12.2)))))
              rw [X.reindex_map_comp, X.reindex_map_comp, X.reindex_comp, X.reindex_comp,
                  X.assoc, X.assoc]; rfl }
  W := fun f => RelSimpProdW X f
  W_id := fun a => RelSimpProdW.cart a.1 a.1 a.2.1 a.2.2 (SimplexMap.id a.1)
  W_comp := fun hg hf => by
    cases hf with
    | cart m n x y α =>
      cases hg with
      | cart _ k _ _ β =>
        show RelSimpProdW X (a := (m, (x, y))) (b := (k, (x, y)))
          (SimplexMap.comp α β,
           (X.comp (X.id k x) (X.reindex β (X.id n x)),
            X.comp (X.id k y) (X.reindex β (X.id n y))))
        rw [X.reindex_map_id, X.reindex_map_id, X.id_comp, X.id_comp]
        exact RelSimpProdW.cart m k x y (SimplexMap.comp α β)

/-! ## Section 4: Explicit Counterexamples for Questions 2 & 3 -/

/-- Count of `false` entries in a `Bool` word. -/
def countFalse : List Bool → Nat
  | [] => 0
  | false :: xs => countFalse xs + 1
  | true :: xs => countFalse xs

/-- Count of `true` entries in a `Bool` word. -/
def countTrue : List Bool → Nat
  | [] => 0
  | false :: xs => countTrue xs
  | true :: xs => countTrue xs + 1

/-- Inversion number of a `Bool` word: number of pairs `(i < j)` with `w[i] = true, w[j] = false`. -/
def invCount : List Bool → Nat
  | [] => 0
  | false :: xs => invCount xs
  | true :: xs => countFalse xs + invCount xs

/-- The relative monoidal category `wordInvRelMon` on `List Bool`:
    strict tensor = concatenation, morphisms `u → v` exist iff `u, v` have equal letter
    counts and `invCount u ≤ invCount v`, and all morphisms are weak equivalences. -/
def wordInvRelMon : RelMonoidalCat where
  mon :=
    { cat :=
        { Obj := List Bool
          Hom := fun u v => PLift (countFalse u = countFalse v ∧ countTrue u = countTrue v ∧ invCount u ≤ invCount v)
          id := fun _ => ⟨⟨rfl, rfl, Nat.le_refl _⟩⟩
          comp := fun g f => ⟨⟨f.down.1.trans g.down.1, f.down.2.1.trans g.down.2.1,
                               Nat.le_trans f.down.2.2 g.down.2.2⟩⟩
          id_comp := fun _ => rfl
          comp_id := fun _ => rfl
          assoc := fun _ _ _ => rfl }
      unit := []
      tensorObj := fun u v => u ++ v
      tensorHom := fun {u₁ v₁ u₂ v₂} f g => by
        have hcf : ∀ u v : List Bool, countFalse (u ++ v) = countFalse u + countFalse v := by
          intro u v
          induction u with
          | nil => exact (Nat.zero_add _).symm
          | cons b u ih =>
            cases b
            · show countFalse (u ++ v) + 1 = (countFalse u + 1) + countFalse v; rw [ih]; omega
            · exact ih
        have hct : ∀ u v : List Bool, countTrue (u ++ v) = countTrue u + countTrue v := by
          intro u v
          induction u with
          | nil => exact (Nat.zero_add _).symm
          | cons b u ih =>
            cases b
            · exact ih
            · show countTrue (u ++ v) + 1 = (countTrue u + 1) + countTrue v; rw [ih]; omega
        have hinv : ∀ u v : List Bool,
            invCount (u ++ v) = invCount u + invCount v + countTrue u * countFalse v := by
          intro u v
          induction u with
          | nil =>
            show invCount v = 0 + invCount v + 0 * countFalse v
            rw [Nat.zero_add, Nat.zero_mul, Nat.add_zero]
          | cons b u ih =>
            cases b
            · exact ih
            · show countFalse (u ++ v) + invCount (u ++ v) =
                   (countFalse u + invCount u) + invCount v + (countTrue u + 1) * countFalse v
              rw [hcf, ih, Nat.add_mul, Nat.one_mul]; omega
        exact ⟨⟨by rw [hcf, hcf, f.down.1, g.down.1],
                by rw [hct, hct, f.down.2.1, g.down.2.1],
                by
                  rw [hinv, hinv, f.down.2.1, g.down.1]
                  exact Nat.add_le_add_right (Nat.add_le_add f.down.2.2 g.down.2.2) _⟩⟩
      tensor_id := fun _ _ => rfl
      tensor_comp := fun _ _ _ _ => rfl
      tensor_assoc := List.append_assoc
      left_unit := List.nil_append
      right_unit := List.append_nil
      tensorHom_assoc := fun _ _ _ => Subsingleton.elim _ _
      tensorHom_left_unit := fun _ => Subsingleton.elim _ _
      tensorHom_right_unit := fun _ => Subsingleton.elim _ _ }
  W := fun _ => True
  W_id := fun _ => trivial
  W_comp := fun _ _ => trivial
  W_tensor := fun _ _ => trivial

/-- The `ℤ`-braided monoidal groupoid `intBraidMonCat`: objects `Int`,
    `Hom m n = PLift (m = n) × Int`, tensor `m + n`, non-symmetric braiding `β_{m,n} = m * n`. -/
def intBraidMonCat : StrictMonCat where
  cat :=
    { Obj := Int
      Hom := fun m n => PLift (m = n) × Int
      id := fun _ => (⟨rfl⟩, 0)
      comp := fun g f => (⟨f.1.down.trans g.1.down⟩, g.2 + f.2)
      id_comp := fun f => by
        cases f with
        | mk _ k =>
          apply Prod.ext
          · rfl
          · exact Int.zero_add k
      comp_id := fun f => by
        cases f with
        | mk _ k =>
          apply Prod.ext
          · rfl
          · exact Int.add_zero k
      assoc := fun h g f => by
        apply Prod.ext
        · rfl
        · exact Int.add_assoc h.2 g.2 f.2 }
  unit := 0
  tensorObj := Int.add
  tensorHom := fun f g => (⟨(congrArg (fun a => Int.add a _) f.1.down).trans (congrArg (Int.add _) g.1.down)⟩, f.2 + g.2)
  tensor_id := fun _ _ => rfl
  tensor_comp := fun g₁ f₁ g₂ f₂ => by
    apply Prod.ext
    · rfl
    · change (g₁.2 + f₁.2) + (g₂.2 + f₂.2) = (g₁.2 + g₂.2) + (f₁.2 + f₂.2)
      omega
  tensor_assoc := Int.add_assoc
  left_unit := Int.zero_add
  right_unit := Int.add_zero
  tensorHom_assoc := fun {x₁ _ x₂ _ x₃ _} f g h => by
    cases f with
    | mk hf kf =>
      cases g with
      | mk hg kg =>
        cases h with
        | mk hh kh =>
          cases hf with
          | up hf =>
            cases hg with
            | up hg =>
              cases hh with
              | up hh =>
                subst hf; subst hg; subst hh
                have hcast : ∀ {a b : Int} (hab : a = b) (k : Int),
                    homCast (C := { Obj := Int, Hom := fun m n => PLift (m = n) × Int,
                                    id := fun _ => (⟨rfl⟩, 0),
                                    comp := fun g f => (⟨f.1.down.trans g.1.down⟩, g.2 + f.2),
                                    id_comp := fun f => by cases f; apply Prod.ext; rfl; exact Int.zero_add _,
                                    comp_id := fun f => by cases f; apply Prod.ext; rfl; exact Int.add_zero _,
                                    assoc := fun h g f => by apply Prod.ext; rfl; exact Int.add_assoc h.2 g.2 f.2 })
                      hab hab (⟨rfl⟩, k) = (⟨rfl⟩, k) := by
                  intro a b hab k; subst hab; rfl
                exact (hcast (Int.add_assoc x₁ x₂ x₃) (kf + kg + kh)).trans
                  (congrArg (fun z => (PLift.up rfl, z)) (Int.add_assoc kf kg kh))
  tensorHom_left_unit := fun {x _} f => by
    cases f with
    | mk hf kf =>
      cases hf with
      | up hf =>
        subst hf
        have hcast : ∀ {a b : Int} (hab : a = b) (k : Int),
            homCast (C := { Obj := Int, Hom := fun m n => PLift (m = n) × Int,
                            id := fun _ => (⟨rfl⟩, 0),
                            comp := fun g f => (⟨f.1.down.trans g.1.down⟩, g.2 + f.2),
                            id_comp := fun f => by cases f; apply Prod.ext; rfl; exact Int.zero_add _,
                            comp_id := fun f => by cases f; apply Prod.ext; rfl; exact Int.add_zero _,
                            assoc := fun h g f => by apply Prod.ext; rfl; exact Int.add_assoc h.2 g.2 f.2 })
              hab hab (⟨rfl⟩, k) = (⟨rfl⟩, k) := by
          intro a b hab k; subst hab; rfl
        exact (hcast (Int.zero_add x) (0 + kf)).trans
          (congrArg (fun z => (PLift.up rfl, z)) (Int.zero_add kf))
  tensorHom_right_unit := fun {x _} f => by
    cases f with
    | mk hf kf =>
      cases hf with
      | up hf =>
        subst hf
        have hcast : ∀ {a b : Int} (hab : a = b) (k : Int),
            homCast (C := { Obj := Int, Hom := fun m n => PLift (m = n) × Int,
                            id := fun _ => (⟨rfl⟩, 0),
                            comp := fun g f => (⟨f.1.down.trans g.1.down⟩, g.2 + f.2),
                            id_comp := fun f => by cases f; apply Prod.ext; rfl; exact Int.zero_add _,
                            comp_id := fun f => by cases f; apply Prod.ext; rfl; exact Int.add_zero _,
                            assoc := fun h g f => by apply Prod.ext; rfl; exact Int.add_assoc h.2 g.2 f.2 })
              hab hab (⟨rfl⟩, k) = (⟨rfl⟩, k) := by
          intro a b hab k; subst hab; rfl
        exact (hcast (Int.add_zero x) (kf + 0)).trans
          (congrArg (fun z => (PLift.up rfl, z)) (Int.add_zero kf))

/-- The symmetric monoidal groupoid `B(ℤ/2)` viewed as a discrete simplicial monoidal
    category: single object `()`, `Hom n () () = Bool` with XOR composition. -/
def bZ2SimpMon : SimpMonoidalCat where
  Obj := Unit
  Hom := fun _ _ _ => Bool
  id := fun _ _ => false
  comp := fun g f => xor g f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
  reindex := fun _ f => f
  reindex_id := fun _ => rfl
  reindex_comp := fun _ _ _ => rfl
  reindex_map_id := fun _ => rfl
  reindex_map_comp := fun _ _ _ => rfl
  unit := ()
  tensorObj := fun _ _ => ()
  tensorHom := fun f g => xor f g
  tensor_id := fun _ _ _ => rfl
  tensor_comp := fun g₁ f₁ g₂ f₂ => by cases g₁ <;> cases f₁ <;> cases g₂ <;> cases f₂ <;> rfl
  tensor_reindex := fun _ _ _ => rfl
  tensor_assoc := fun _ _ _ => rfl
  left_unit := fun _ => rfl
  right_unit := fun _ => rfl
  tensorHom_assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
  tensorHom_left_unit := fun f => by cases f <;> rfl
  tensorHom_right_unit := fun f => by cases f <;> rfl

/-- Underlying strict monoidal 1-category of `bZ2SimpMon` (level 0). -/
def bZ2MonCat : StrictMonCat where
  cat :=
    { Obj := Unit
      Hom := fun _ _ => Bool
      id := fun _ => false
      comp := fun g f => xor g f
      id_comp := fun f => by cases f <;> rfl
      comp_id := fun f => by cases f <;> rfl
      assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl }
  unit := ()
  tensorObj := fun _ _ => ()
  tensorHom := fun f g => xor f g
  tensor_id := fun _ _ => rfl
  tensor_comp := fun g₁ f₁ g₂ f₂ => by cases g₁ <;> cases f₁ <;> cases g₂ <;> cases f₂ <;> rfl
  tensor_assoc := fun _ _ _ => rfl
  left_unit := fun _ => rfl
  right_unit := fun _ => rfl
  tensorHom_assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
  tensorHom_left_unit := fun f => by cases f <;> rfl
  tensorHom_right_unit := fun f => by cases f <;> rfl

/-! ## Section 5: Main Theorem (MO 310175) -/

/-- Main Theorem (MO 310175 — Explicit Data for `Eₙ`-Monoidal Relative, Simplicial, and
    Monoidal Categories):
    1. **Explicit `E₁`-Monoidal Data without Biclosedness**:
       - Every `RelMonoidalCat` `R` induces a `StrictMonCat` on `HoCat R.toRelCat` with
         matching unit and object-level tensor product.
       - Every `SimpMonoidalCat` `X` induces a `StrictMonCat` on `pi0Cat X` (with matching
         unit and object-level tensor product) AND a relative tensor functor
         `Rel(X × X) → Rel(X)` sending `(n, (x, y)) ↦ (n, x ⊗ y)`.
    2. **Not All `E₂` Enhancements Come from Strict/On-the-Nose Braidings (`E₂` vs. `E₃`)**:
       - On `wordInvRelMon`, the induced homotopy monoidal category on `HoCat wordInvRelMon.toRelCat`
         admits a **symmetric braiding** (hence `E₂`- and `E∞`-monoidal), yet
         `wordInvRelMon.mon` admits **no on-the-nose braiding**.
       - `intBraidMonCat` admits a genuine braiding `B : Braiding intBraidMonCat` that is
         **not symmetric** (`¬ B.IsSymmetric`).
    3. **Function-Complex Connectedness vs. `Eₙ`-Monoidality & Stabilization Threshold**:
       - **Not Necessary**: `bZ2MonCat` admits a symmetric braiding, yet `(pi0Cat bZ2SimpMon).Hom () ()`
         has two distinct connected components (not 0-connected).
       - **Not Sufficient without Coherence**: On `intBraidMonCat`, the family
         `γ m n := (⟨Int.add_comm m n⟩, 1)` gives isomorphisms `m ⊗ n ≃ n ⊗ m` for all
         `m, n`, yet violates the hexagon coherence axiom.
       - **Positive Stabilization (Thin / Contractible Homs ⇒ Automatic Coherence)**: For any
         `StrictMonCat` `M` with subsingleton hom-sets, any family `β : ∀ x y, M.cat.Hom (x ⊗ y) (y ⊗ x)`
         canonically extends to a symmetric braiding `B : Braiding M` with `B.beta = β`. -/
theorem main :
    -- (1) Explicit E₁-monoidal data on relative and simplicial categories (no biclosedness)
    ((∀ R : RelMonoidalCat,
        ∃ M : StrictMonCat,
          M.cat = HoCat R.toRelCat ∧
          HEq M.unit R.mon.unit ∧
          HEq M.tensorObj R.mon.tensorObj) ∧
     (∀ X : SimpMonoidalCat,
        (∃ M : StrictMonCat,
          M.cat = pi0Cat X ∧
          HEq M.unit X.unit ∧
          HEq M.tensorObj X.tensorObj) ∧
        (∃ F : RelFunctor (relCatOfSimpProd X) (relCatOfSimpMon X),
          ∀ a : Nat × (X.Obj × X.Obj), F.toFunctor.obj a = (a.1, X.tensorObj a.2.1 a.2.2)))) ∧
    -- (2) Not all E₂ enhancements are represented by on-the-nose braidings; braided ≠ symmetric
    ((∃ (M : StrictMonCat) (B : Braiding M),
        M.cat = HoCat wordInvRelMon.toRelCat ∧
        HEq M.unit wordInvRelMon.mon.unit ∧
        HEq M.tensorObj wordInvRelMon.mon.tensorObj ∧
        B.IsSymmetric) ∧
     ¬ Nonempty (Braiding wordInvRelMon.mon) ∧
     (∃ B : Braiding intBraidMonCat, ¬ B.IsSymmetric)) ∧
    -- (3) Function-complex connectedness vs. Eₙ-monoidality & thin-hom stabilization
    ((∃ B : Braiding bZ2MonCat, B.IsSymmetric) ∧
     (∃ a b : (pi0Cat bZ2SimpMon).Hom () (), a ≠ b) ∧
     (let γ : ∀ m n : Int, intBraidMonCat.cat.Hom (m + n) (n + m) := fun m n => (⟨Int.add_comm m n⟩, 1)
      (∀ m n : Int, ∃ inv : intBraidMonCat.cat.Hom (n + m) (m + n),
        intBraidMonCat.cat.comp inv (γ m n) = intBraidMonCat.cat.id (m + n) ∧
        intBraidMonCat.cat.comp (γ m n) inv = intBraidMonCat.cat.id (n + m)) ∧
      (¬ ∃ B : Braiding intBraidMonCat, B.beta = γ)) ∧
     (∀ (M : StrictMonCat),
        (∀ (x y : M.cat.Obj) (f g : M.cat.Hom x y), f = g) →
        ∀ β : ∀ x y : M.cat.Obj, M.cat.Hom (M.tensorObj x y) (M.tensorObj y x),
          ∃ B : Braiding M, B.beta = β ∧ B.IsSymmetric)) := by
  sorry

end OMA.S_mo_310175
