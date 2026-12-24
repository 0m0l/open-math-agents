import Mathlib

/-!
# MathOverflow 268617: Does stabilization preserve the property of being a full subcategory?

Source: https://mathoverflow.net/questions/268617

We formalize the complete answer to MathOverflow 268617 as a sharp dichotomy depending on the
ambient category in which the sequential colimit `C[x⁻¹] = colim (C → C → ⋯)` along `x ⊗ -`
is formed:

1. **In `Cat_∞` (sequential colimit of quasicategories in `SSet`)**: **YES.**
   For any sequential diagrams `C_diag, D_diag : ℕ ⥤ SSet` of quasicategories and any morphism
   `α : C_diag ⟶ D_diag` that is levelwise fully faithful (inducing weak homotopy equivalences on
   all right mapping spaces `Hom^R`), the sequential colimits `colimit C_diag` and `colimit D_diag`
   are quasicategories and `colimMap α` is fully faithful. Moreover, for any strong (non-strict)
   symmetric monoidal fully faithful functor `F : C ⥤ D` between symmetric monoidal categories and
   any `x : C`, the induced map on stabilized Hom-sets
   `colim_r Hom_C(x^{⊗ (k + r)} ⊗ a, x^{⊗ (m + r)} ⊗ b) →`
   `colim_r Hom_D(F(x)^{⊗ (k + r)} ⊗ F a, F(x)^{⊗ (m + r)} ⊗ F b)` is bijective.

2. **In `Pr^L` (Robalo stabilization of presentably symmetric monoidal categories)**: **NO.**
   In `Pr^L`, the sequential colimit `colim_{Pr^L} (C → C → ⋯)` along `x ⊗ -` is modeled by the
   homotopy limit of right adjoints `lim (⋯ → C → C)` along `Ω_x = ihom x`. There exist locally
   finitely presentable closed symmetric monoidal categories `C` and `D`, a fully faithful,
   colimit-preserving, strong symmetric monoidal functor `F : C ⥤ D` with right adjoint `G`, and a
   finitely presentable (compact) symmetric object `x : C` (with `F(x)` also finitely presentable)
   such that the induced stabilization functor `F[x⁻¹] : C[x⁻¹]_{Pr^L} ⥤ D[F(x)⁻¹]_{Pr^L}` (the
   left adjoint to the levelwise right adjoint `G[x⁻¹]`) is neither full nor faithful.
-/

namespace OMA.S_mo_268617

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory SSet Simplicial Opposite

universe u v

/-- Underlying function of `extendLastOrderHom`: fix `Fin.last` and apply `f` on `castSucc`. -/
abbrev extendLastFun {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) → Fin (n + 2) :=
  Fin.lastCases (Fin.last (n + 1)) (fun i => (f i).castSucc)

/-- Extend an order-preserving map `Fin (m + 1) →o Fin (n + 1)` to `Fin (m + 2) →o Fin (n + 2)`
by fixing the last element. -/
abbrev extendLastOrderHom {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) :
    Fin (m + 2) →o Fin (n + 2) :=
  ⟨extendLastFun f,
    Fin.lastCases
      (Fin.lastCases (fun _ => le_rfl)
        (fun j h => absurd h (not_le_of_gt (Fin.castSucc_lt_last j))))
      (fun i => Fin.lastCases
        (fun _ =>
          Eq.mpr (congrArg (fun z => extendLastFun f i.castSucc ≤ z) Fin.lastCases_last)
            (Fin.le_last _))
        (fun j h =>
          Eq.mpr (congrArg₂ (· ≤ ·) (Fin.lastCases_castSucc i) (Fin.lastCases_castSucc j))
            (Fin.castSucc_le_castSucc_iff.mpr
              (f.monotone (Fin.castSucc_le_castSucc_iff.mp h)))))⟩

/-- Extend a morphism `a ⟶ b` in `SimplexCategory` to `⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌` by fixing the
last vertex. -/
abbrev extendLast {a b : SimplexCategory} (f : a ⟶ b) : ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ :=
  SimplexCategory.Hom.mk (extendLastOrderHom f.toOrderHom)

/-- Underlying subtype of `n`-simplices of `RightMappingSpace X a b`. -/
abbrev RightMappingSimplex (X : SSet.{u}) (a b : X _⦋0⦌) (n : ℕ) : Type u :=
  { σ : X _⦋n + 1⦌ //
      X.δ (Fin.last (n + 1)) σ = X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op a ∧
      X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op σ = b }

/-- The right mapping space `Hom^R_X(a, b)` of a simplicial set `X` between 0-simplices `a` and
`b`: an `n`-simplex is an `(n + 1)`-simplex of `X` whose last face is constant at `a` and whose
last vertex is `b`. -/
def RightMappingSpace (X : SSet.{u}) (a b : X _⦋0⦌) : SSet.{u} where
  obj Δ := RightMappingSimplex X a b Δ.unop.len
  map {Δ₁ Δ₂} f :=
    ↾fun σ =>
      ⟨X.map (extendLast f.unop).op σ.1,
        ⟨Eq.trans
            (Eq.trans
              (ConcreteCategory.congr_hom
                (Eq.symm (X.map_comp (extendLast f.unop).op
                  (SimplexCategory.δ (Fin.last (Δ₂.unop.len + 1))).op)) σ.1)
              (Eq.trans
                (ConcreteCategory.congr_hom
                  (congrArg (fun g => X.map (Quiver.Hom.op g))
                    (SimplexCategory.Hom.ext
                      (SimplexCategory.δ (Fin.last (Δ₂.unop.len + 1)) ≫ extendLast f.unop)
                      (f.unop ≫ SimplexCategory.δ (Fin.last (Δ₁.unop.len + 1)))
                      (OrderHom.ext _ _ (funext (fun i =>
                        Eq.trans
                          (congrArg (extendLastFun f.unop.toOrderHom)
                            (congrFun Fin.succAbove_last i))
                          (Eq.trans
                            (Fin.lastCases_castSucc i)
                            (Eq.symm (congrFun Fin.succAbove_last (f.unop.toOrderHom i)))))))))
                  σ.1)
                (ConcreteCategory.congr_hom
                  (X.map_comp (SimplexCategory.δ (Fin.last (Δ₁.unop.len + 1))).op f.unop.op) σ.1)))
            (Eq.trans (congrArg (X.map f) σ.2.1)
              (Eq.trans
                (ConcreteCategory.congr_hom
                  (Eq.symm (X.map_comp (SimplexCategory.const ⦋Δ₁.unop.len⦌ ⦋0⦌ 0).op f)) a)
                (ConcreteCategory.congr_hom
                  (congrArg (fun g => X.map (Quiver.Hom.op g))
                    (SimplexCategory.Hom.ext
                      (f.unop ≫ SimplexCategory.const ⦋Δ₁.unop.len⦌ ⦋0⦌ 0)
                      (SimplexCategory.const ⦋Δ₂.unop.len⦌ ⦋0⦌ 0)
                      (OrderHom.ext _ _ (funext (fun _ => rfl))))) a))),
          Eq.trans
            (ConcreteCategory.congr_hom
              (Eq.symm (X.map_comp (extendLast f.unop).op
                (SimplexCategory.const ⦋0⦌ ⦋Δ₂.unop.len + 1⦌ (Fin.last (Δ₂.unop.len + 1))).op))
              σ.1)
            (Eq.trans
              (ConcreteCategory.congr_hom
                (congrArg (fun g => X.map (Quiver.Hom.op g))
                  (SimplexCategory.Hom.ext
                    (SimplexCategory.const ⦋0⦌ ⦋Δ₂.unop.len + 1⦌ (Fin.last (Δ₂.unop.len + 1)) ≫
                      extendLast f.unop)
                    (SimplexCategory.const ⦋0⦌ ⦋Δ₁.unop.len + 1⦌ (Fin.last (Δ₁.unop.len + 1)))
                    (OrderHom.ext _ _ (funext (fun _ =>
                      (Fin.lastCases_last :
                        extendLastFun f.unop.toOrderHom (Fin.last (Δ₂.unop.len + 1)) =
                          Fin.last (Δ₁.unop.len + 1))))))) σ.1)
              σ.2.2)⟩⟩
  map_id Δ :=
    congrArg TypeCat.ofHom (funext (fun σ => Subtype.ext
      (Eq.trans
        (ConcreteCategory.congr_hom
          (congrArg (fun g => X.map (Quiver.Hom.op g))
            (SimplexCategory.Hom.ext (extendLast (𝟙 Δ.unop)) (𝟙 ⦋Δ.unop.len + 1⦌)
              (OrderHom.ext _ _ (funext
                (Fin.lastCases
                  (Fin.lastCases_last :
                    extendLastFun (SimplexCategory.Hom.toOrderHom (𝟙 Δ.unop))
                      (Fin.last (Δ.unop.len + 1)) = Fin.last (Δ.unop.len + 1))
                  (fun i =>
                    (Fin.lastCases_castSucc i :
                      extendLastFun (SimplexCategory.Hom.toOrderHom (𝟙 Δ.unop))
                        i.castSucc = i.castSucc))))))) σ.1)
        (ConcreteCategory.congr_hom (X.map_id (op ⦋Δ.unop.len + 1⦌)) σ.1))))
  map_comp {Δ₁ Δ₂ Δ₃} f g :=
    congrArg TypeCat.ofHom (funext (fun σ => Subtype.ext
      (Eq.trans
        (ConcreteCategory.congr_hom
          (congrArg (fun h => X.map (Quiver.Hom.op h))
            (SimplexCategory.Hom.ext
              (extendLast (f ≫ g).unop)
              (extendLast g.unop ≫ extendLast f.unop)
              (OrderHom.ext _ _ (funext
                (Fin.lastCases
                  (Eq.trans
                    (Fin.lastCases_last :
                      extendLastFun (f ≫ g).unop.toOrderHom (Fin.last (Δ₃.unop.len + 1)) =
                        Fin.last (Δ₁.unop.len + 1))
                    (Eq.symm (Eq.trans
                      (congrArg (extendLastFun f.unop.toOrderHom)
                        (Fin.lastCases_last :
                          extendLastFun g.unop.toOrderHom (Fin.last (Δ₃.unop.len + 1)) =
                            Fin.last (Δ₂.unop.len + 1)))
                      (Fin.lastCases_last :
                        extendLastFun f.unop.toOrderHom (Fin.last (Δ₂.unop.len + 1)) =
                          Fin.last (Δ₁.unop.len + 1)))))
                  (fun i =>
                    Eq.trans
                      (Fin.lastCases_castSucc i :
                        extendLastFun (f ≫ g).unop.toOrderHom i.castSucc =
                          ((f ≫ g).unop.toOrderHom i).castSucc)
                      (Eq.symm (Eq.trans
                        (congrArg (extendLastFun f.unop.toOrderHom)
                          (Fin.lastCases_castSucc i :
                            extendLastFun g.unop.toOrderHom i.castSucc =
                              (g.unop.toOrderHom i).castSucc))
                        (Fin.lastCases_castSucc (g.unop.toOrderHom i) :
                          extendLastFun f.unop.toOrderHom (g.unop.toOrderHom i).castSucc =
                            (f.unop.toOrderHom (g.unop.toOrderHom i)).castSucc))))))))) σ.1)
        (ConcreteCategory.congr_hom
          (X.map_comp (extendLast f.unop).op (extendLast g.unop).op) σ.1))))

/-- The map on right mapping spaces induced by a morphism of simplicial sets. -/
def rightMappingSpaceMap {X Y : SSet.{u}} (F : X ⟶ Y) (a b : X _⦋0⦌) :
    RightMappingSpace X a b ⟶ RightMappingSpace Y (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b) where
  app Δ :=
    ↾(fun σ : RightMappingSimplex X a b Δ.unop.len =>
      (⟨F.app (op ⦋Δ.unop.len + 1⦌) σ.1,
        ⟨Eq.trans
            (Eq.symm (ConcreteCategory.congr_hom
              (F.naturality (SimplexCategory.δ (Fin.last (Δ.unop.len + 1))).op) σ.1))
            (Eq.trans (congrArg (F.app (op ⦋Δ.unop.len⦌)) σ.2.1)
              (ConcreteCategory.congr_hom
                (F.naturality (SimplexCategory.const ⦋Δ.unop.len⦌ ⦋0⦌ 0).op) a)),
          Eq.trans
            (Eq.symm (ConcreteCategory.congr_hom
              (F.naturality
                (SimplexCategory.const ⦋0⦌ ⦋Δ.unop.len + 1⦌ (Fin.last (Δ.unop.len + 1))).op) σ.1))
            (congrArg (F.app (op ⦋0⦌)) σ.2.2)⟩⟩ :
        RightMappingSimplex Y (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b) Δ.unop.len))
  naturality Δ₁ Δ₂ f :=
    congrArg TypeCat.ofHom (funext (fun (σ : RightMappingSimplex X a b Δ₁.unop.len) =>
      Subtype.ext (show F.app (op ⦋Δ₂.unop.len + 1⦌) (X.map (extendLast f.unop).op σ.1) =
          Y.map (extendLast f.unop).op (F.app (op ⦋Δ₁.unop.len + 1⦌) σ.1) from
        ConcreteCategory.congr_hom (F.naturality (extendLast f.unop).op) σ.1)))

/-- Push forward a pointed `n`-simplex along a morphism of simplicial sets. -/
def mapPtSimplex {K L : SSet.{u}} (φ : K ⟶ L) {n : ℕ} {e : K _⦋0⦌}
    (f : K.PtSimplex n e) : L.PtSimplex n (φ.app (op ⦋0⦌) e) where
  map := f.map ≫ φ
  comm :=
    let e0 : (Subcomplex.ofSimplex e : SSet.{u}) _⦋0⦌ := ⟨e, Subcomplex.mem_ofSimplex_obj e⟩
    let fe0 : (Subcomplex.ofSimplex (φ.app (op ⦋0⦌) e) : SSet.{u}) _⦋0⦌ :=
      ⟨φ.app (op ⦋0⦌) e, Subcomplex.mem_ofSimplex_obj (φ.app (op ⦋0⦌) e)⟩
    Eq.trans (Eq.symm (Category.assoc (boundary n).ι f.map φ))
      (Eq.trans (congrArg (· ≫ φ) f.comm)
        (Eq.trans (congrArg (· ≫ φ) (SSet.const_comp e0 (Subcomplex.ofSimplex e).ι))
          (Eq.trans (SSet.const_comp e φ)
            (Eq.symm (SSet.const_comp fe0 (Subcomplex.ofSimplex (φ.app (op ⦋0⦌) e)).ι)))))

/-- Push forward a `PtSimplex.RelStruct` homotopy along a morphism of simplicial sets. -/
def mapRelStruct {K L : SSet.{u}} (φ : K ⟶ L) {n : ℕ} {e : K _⦋0⦌}
    {f g : K.PtSimplex n e} {i : Fin (n + 1)} (r : SSet.PtSimplex.RelStruct f g i) :
    SSet.PtSimplex.RelStruct (mapPtSimplex φ f) (mapPtSimplex φ g) i where
  map := r.map ≫ φ
  δ_castSucc_map :=
    Eq.trans (Eq.symm (Category.assoc _ r.map φ)) (congrArg (· ≫ φ) r.δ_castSucc_map)
  δ_succ_map :=
    Eq.trans (Eq.symm (Category.assoc _ r.map φ)) (congrArg (· ≫ φ) r.δ_succ_map)
  δ_map_of_lt j hj :=
    Eq.trans (Eq.symm (Category.assoc _ r.map φ))
      (Eq.trans (congrArg (· ≫ φ) (r.δ_map_of_lt j hj)) (SSet.const_comp e φ))
  δ_map_of_gt j hj :=
    Eq.trans (Eq.symm (Category.assoc _ r.map φ))
      (Eq.trans (congrArg (· ≫ φ) (r.δ_map_of_gt j hj)) (SSet.const_comp e φ))

/-- Simplicial homotopy classes of pointed `n`-simplices (`π_n(K, e)` for Kan complexes). -/
def KanPi (n : ℕ) (K : SSet.{u}) (e : K _⦋0⦌) : Type u :=
  Quot (fun f g : K.PtSimplex n e => Nonempty (SSet.PtSimplex.RelStruct f g (Fin.last n)))

/-- Induced map on `KanPi n` along a morphism of simplicial sets. -/
def mapKanPi (n : ℕ) {K L : SSet.{u}} (φ : K ⟶ L) (e : K _⦋0⦌) :
    KanPi n K e → KanPi n L (φ.app (op ⦋0⦌) e) :=
  Quot.map (mapPtSimplex φ) (fun _ _ ⟨r⟩ => ⟨mapRelStruct φ r⟩)

/-- A morphism of simplicial sets is a weak homotopy equivalence if it induces bijections on
`π₀` and on `π_{n+1}` at every basepoint for all `n : ℕ`. -/
def IsWeakHomotopyEquiv {K L : SSet.{u}} (φ : K ⟶ L) : Prop :=
  Function.Bijective (SSet.mapπ₀ φ) ∧
  ∀ (n : ℕ) (e : K _⦋0⦌), Function.Bijective (mapKanPi (n + 1) φ e)

/-- A morphism of quasicategories is fully faithful if it induces weak homotopy equivalences
on all right mapping spaces. -/
def IsFullyFaithfulQuasi {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ a b : X _⦋0⦌, IsWeakHomotopyEquiv (rightMappingSpaceMap F a b)

/-- Iterated left tensoring `x ⊗ (x ⊗ ⋯ ⊗ c)` in a monoidal category. -/
def iterLeft {C : Type u} [Category.{v} C] [MonoidalCategory C] (x : C) (n : ℕ) (c : C) : C :=
  match n with
  | 0 => c
  | n + 1 => x ⊗ iterLeft x n c

/-- Canonical isomorphism `F(x)^{⊗ n} ⊗ F(c) ≅ F(x^{⊗ n} ⊗ c)` for a strong monoidal functor. -/
def iterLeftIso {C D : Type u} [Category.{v} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (x : C) (n : ℕ) (c : C) :
    iterLeft (F.obj x) n (F.obj c) ≅ F.obj (iterLeft x n c) :=
  match n with
  | 0 => Iso.refl (F.obj c)
  | n + 1 =>
      whiskerLeftIso (F.obj x) (iterLeftIso F x n c) ≪≫
        Functor.Monoidal.μIso F x (iterLeft x n c)

/-- Clean relation defining `CatStabHomSet`: `(r, f) ∼ (r + 1, x ◁ f)`. -/
def CatStabHomRel {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (x a b : C) (m k : ℕ)
    (p q : Σ r : ℕ, iterLeft x (k + r) a ⟶ iterLeft x (m + r) b) : Prop :=
  ∃ _ : q.1 = p.1 + 1, HEq q.2 (x ◁ p.2)

/-- Stabilized Hom-set `colim_r Hom_C(x^{⊗ (k + r)} ⊗ a, x^{⊗ (m + r)} ⊗ b)`. -/
def CatStabHomSet {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (x a b : C) (m k : ℕ) : Type v :=
  Quot (CatStabHomRel x a b m k)

/-- Induced map on stabilized Hom-set representatives for a strong monoidal functor `F : C ⥤ D`. -/
def catStabHomMap {C D : Type u} [Category.{v} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (x a b : C) (m k : ℕ)
    (p : Σ r : ℕ, iterLeft x (k + r) a ⟶ iterLeft x (m + r) b) :
    Σ r : ℕ, iterLeft (F.obj x) (k + r) (F.obj a) ⟶ iterLeft (F.obj x) (m + r) (F.obj b) :=
  ⟨p.1, (iterLeftIso F x (k + p.1) a).hom ≫ F.map p.2 ≫ (iterLeftIso F x (m + p.1) b).inv⟩

/-- Objects of the `Pr^L` stabilization `lim (⋯ → C → C)` along `Ω : C ⥤ C`:
sequences `(E_n)_{n ∈ ℕ}` with structure isomorphisms `E_n ≅ Ω(E_{n + 1})`. -/
structure PrLStabObj {C : Type u} [Category.{v} C] (Ω : C ⥤ C) where
  obj : ℕ → C
  equiv : ∀ n : ℕ, obj n ≅ Ω.obj (obj (n + 1))

/-- Morphisms of `Ω`-spectra in `PrLStabObj Ω`. -/
def PrLStabHom {C : Type u} [Category.{v} C] {Ω : C ⥤ C}
    (E E' : PrLStabObj Ω) : Type v :=
  { hom : ∀ n : ℕ, E.obj n ⟶ E'.obj n //
      ∀ n : ℕ, hom n ≫ (E'.equiv n).hom = (E.equiv n).hom ≫ Ω.map (hom (n + 1)) }

/-- Category instance on `PrLStabObj Ω`. -/
instance instCategoryPrLStabObj {C : Type u} [Category.{v} C] (Ω : C ⥤ C) :
    Category.{v} (PrLStabObj Ω) where
  Hom := PrLStabHom
  id E :=
    ⟨fun n => 𝟙 (E.obj n),
      fun n =>
        Eq.trans (Category.id_comp (E.equiv n).hom)
          (Eq.trans (Eq.symm (Category.comp_id (E.equiv n).hom))
            (congrArg ((E.equiv n).hom ≫ ·) (Eq.symm (Ω.map_id (E.obj (n + 1))))))⟩
  comp f g :=
    ⟨fun n => f.1 n ≫ g.1 n,
      fun n =>
        Eq.trans (Category.assoc (f.1 n) (g.1 n) _)
          (Eq.trans (congrArg (f.1 n ≫ ·) (g.2 n))
            (Eq.trans (Eq.symm (Category.assoc (f.1 n) _ _))
              (Eq.trans (congrArg (· ≫ _) (f.2 n))
                (Eq.trans (Category.assoc _ _ _)
                  (congrArg (_ ≫ ·) (Eq.symm (Ω.map_comp (f.1 (n + 1)) (g.1 (n + 1)))))))))⟩
  id_comp f := Subtype.ext (funext (fun n => Category.id_comp (f.1 n)))
  comp_id f := Subtype.ext (funext (fun n => Category.comp_id (f.1 n)))
  assoc f g k := Subtype.ext (funext (fun n => Category.assoc (f.1 n) (g.1 n) (k.1 n)))

/-- The levelwise right-adjoint functor `G[x⁻¹] : D[F(x)⁻¹]_{Pr^L} ⥤ C[x⁻¹]_{Pr^L}` induced by a
right adjoint `G : D ⥤ C` and a mate isomorphism `γ : Ω_D ⋙ G ≅ G ⋙ Ω_C`. -/
def prLStabMapRight {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {ΩC : C ⥤ C} {ΩD : D ⥤ D} (G : D ⥤ C) (γ : ΩD ⋙ G ≅ G ⋙ ΩC) :
    PrLStabObj ΩD ⥤ PrLStabObj ΩC where
  obj E :=
    { obj := fun n => G.obj (E.obj n)
      equiv := fun n => G.mapIso (E.equiv n) ≪≫ γ.app (E.obj (n + 1)) }
  map {E _} f :=
    ⟨fun n => G.map (f.1 n),
      fun n =>
        Eq.trans (Eq.symm (Category.assoc _ _ _))
          (Eq.trans
            (congrArg (· ≫ γ.hom.app _)
              (Eq.trans (Eq.symm (G.map_comp _ _))
                (Eq.trans (congrArg G.map (f.2 n)) (G.map_comp _ _))))
            (Eq.trans (Category.assoc _ _ _)
              (Eq.trans
                (congrArg (G.map (E.equiv n).hom ≫ ·) (γ.hom.naturality (f.1 (n + 1))))
                (Eq.symm (Category.assoc _ _ _)))))⟩
  map_id E := Subtype.ext (funext (fun n => G.map_id (E.obj n)))
  map_comp f g := Subtype.ext (funext (fun n => G.map_comp (f.1 n) (g.1 n)))

/-- `γ : ihom (F x) ⋙ G ≅ G ⋙ ihom x` is the canonical mate of the monoidal structure
`μ F x _ : F x ⊗ F c ⟶ F (x ⊗ c)` under the adjunction `adj : F ⊣ G`. -/
def IsCanonicalMate {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    [MonoidalCategory C] [MonoidalClosed C] [MonoidalCategory D] [MonoidalClosed D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] (adj : F ⊣ G) (x : C)
    (γ : ihom (F.obj x) ⋙ G ≅ G ⋙ ihom x) : Prop :=
  ∀ d : D,
    Functor.LaxMonoidal.μ F x (G.obj ((ihom (F.obj x)).obj d)) ≫
      F.map (x ◁ γ.hom.app d) ≫
      F.map ((ihom.ev x).app (G.obj d)) ≫
      adj.counit.app d =
    (F.obj x ◁ adj.counit.app ((ihom (F.obj x)).obj d)) ≫ (ihom.ev (F.obj x)).app d

/-- The cyclic permutation `(1 2 3)` on `(x ⊗ x) ⊗ x` in a braided monoidal category. -/
def cyclicPerm {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (x : C) : (x ⊗ x) ⊗ x ⟶ (x ⊗ x) ⊗ x :=
  (β_ x x).hom ▷ x ≫ (α_ x x x).hom ≫ x ◁ (β_ x x).hom ≫ (α_ x x x).inv

/-- Complete answer to MathOverflow 268617:
1. In `Cat_∞`, sequential colimits of quasicategories preserve full faithfulness (and for strong
   symmetric monoidal functors of 1-categories, the induced map on stabilized Hom-sets is
   bijective).
2. In `Pr^L`, Robalo's stabilization `C[x⁻¹]_{Pr^L} = lim_{Ω_x} C` does NOT preserve full
   faithfulness: there is a fully faithful, colimit-preserving, strong symmetric monoidal functor
   `F : C ⥤ D` between locally finitely presentable closed symmetric monoidal categories and a
   finitely presentable symmetric object `x : C` (with `F(x)` finitely presentable) whose induced
   `Pr^L`-stabilization functor `F[x⁻¹]` is neither full nor faithful. -/
theorem main :
    (∀ (C_diag D_diag : ℕ ⥤ SSet.{0})
      [∀ n : ℕ, Quasicategory (C_diag.obj n)] [∀ n : ℕ, Quasicategory (D_diag.obj n)]
      (α : C_diag ⟶ D_diag),
      (∀ n : ℕ, IsFullyFaithfulQuasi (α.app n)) →
      Quasicategory (Limits.colimit C_diag) ∧
      Quasicategory (Limits.colimit D_diag) ∧
      IsFullyFaithfulQuasi (Limits.colimMap α)) ∧
    (∀ {C D : Type 1} [Category.{0} C] [Category.{0} D]
      [MonoidalCategory C] [SymmetricCategory C]
      [MonoidalCategory D] [SymmetricCategory D]
      (F : C ⥤ D) [F.Braided],
      F.Full ∧ F.Faithful →
      ∀ (x a b : C) (m k : ℕ),
        ∃ (φ : CatStabHomSet x a b m k →
            CatStabHomSet (F.obj x) (F.obj a) (F.obj b) m k),
          (∀ p, φ (Quot.mk _ p) = Quot.mk _ (catStabHomMap F x a b m k p)) ∧
          Function.Bijective φ) ∧
    (∃ (C : Type 1) (_ : Category.{0} C) (D : Type 1) (_ : Category.{0} D)
      (_ : IsLocallyFinitelyPresentable.{0} C) (_ : IsLocallyFinitelyPresentable.{0} D)
      (_ : MonoidalCategory C) (_ : SymmetricCategory C) (_ : MonoidalClosed C)
      (_ : MonoidalCategory D) (_ : SymmetricCategory D) (_ : MonoidalClosed D)
      (F : C ⥤ D) (G : D ⥤ C) (adj : F ⊣ G)
      (_ : F.Braided) (_ : PreservesColimits F)
      (x : C) (_ : IsFinitelyPresentable.{0} x) (_ : IsFinitelyPresentable.{0} (F.obj x))
      (γ : ihom (F.obj x) ⋙ G ≅ G ⋙ ihom x)
      (F_stab : PrLStabObj (ihom x) ⥤ PrLStabObj (ihom (F.obj x))),
      F.Full ∧ F.Faithful ∧
      cyclicPerm x = 𝟙 ((x ⊗ x) ⊗ x) ∧
      IsCanonicalMate adj x γ ∧
      Nonempty (F_stab ⊣ prLStabMapRight G γ) ∧
      ¬ F_stab.Full ∧ ¬ F_stab.Faithful) := by
  sorry

end OMA.S_mo_268617
