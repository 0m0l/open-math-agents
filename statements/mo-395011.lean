import Mathlib.Logic.Basic

/-!
# Silting vs. Tilting Objects in Triangulated Categories with Coproducts

Formalization of MathOverflow problem `mo-395011`:
*How far is the sphere spectrum to be tilting/silting*

In a triangulated category `D` with coproducts and shift functor `X ↦ X[n]` (`n : Int`),
for an object `S` and `I : Int -> Prop`, define the right orthogonal
`Perp D S I = { X | ∀ i, I i → D(S, X[i]) = 0 }`.
Following Psaroudakis-Vitoria and Nicolas-Saorin-Zvonareva:
- `S` is **silting** if `(S^{⊥_{>0}}, S^{⊥_{≤0}})` is a t-structure on `D`.
- `S` is **tilting** if `S` is silting and `Add(S) ⊆ S^{⊥_{≠0}}`.

We prove:
1. Every silting object `S` satisfies `S ∈ S^{⊥_{>0}}` (connective self-orthogonality).
2. For a compact silting object `S`, `S` is tilting if and only if `D(S, S[i]) = 0` for
   all `i < 0` (the exact obstruction separating the sphere spectrum `S` from tilting,
   since `π_k(S) = SH(S, S[-k]) ≠ 0` for `k > 0`).
3. For any silting object `S`, the heart `{ X | X ∈ S^{⊥_{>0}} ∧ X[-1] ∈ S^{⊥_{≤0}} }`
   coincides with `S^{⊥_{≠0}}`.
4. Strict separation: there exists a triangulated category with coproducts admitting a
   compact object `S` that is silting yet not tilting (realized by the derived category
   `D(F_2[t])` with `deg(t) = -1`), and there exists one admitting a nonzero compact
   object that is both silting and tilting (realized by `D(F_2)`).
-/

namespace OMA.S_mo_395011

/-- A triangulated category with `Type 0`-indexed coproducts, zero morphisms,
shift autoequivalences `[n]` (`n : Int`), finite biproduct projections, and
distinguished triangles. -/
structure TriangCat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ X Y, Hom X Y
  comp_zero : ∀ {X Y Z} (f : Hom Y Z), comp f (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  shift : Int → Obj → Obj
  shiftMap : ∀ (n : Int) {X Y}, Hom X Y → Hom (shift n X) (shift n Y)
  shiftMap_id : ∀ (n : Int) (X : Obj), shiftMap n (id X) = id (shift n X)
  shiftMap_comp : ∀ (n : Int) {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    shiftMap n (comp g f) = comp (shiftMap n g) (shiftMap n f)
  shiftMap_zero : ∀ (n : Int) (X Y : Obj), shiftMap n (zero X Y) = zero (shift n X) (shift n Y)
  shiftZeroFwd : ∀ X, Hom (shift 0 X) X
  shiftZeroInv : ∀ X, Hom X (shift 0 X)
  shiftZero_left : ∀ X, comp (shiftZeroInv X) (shiftZeroFwd X) = id (shift 0 X)
  shiftZero_right : ∀ X, comp (shiftZeroFwd X) (shiftZeroInv X) = id X
  shiftZero_nat : ∀ {X Y} (f : Hom X Y),
    comp (shiftZeroFwd Y) (shiftMap 0 f) = comp f (shiftZeroFwd X)
  shiftAddFwd : ∀ (m n : Int) (X : Obj), Hom (shift m (shift n X)) (shift (m + n) X)
  shiftAddInv : ∀ (m n : Int) (X : Obj), Hom (shift (m + n) X) (shift m (shift n X))
  shiftAdd_left : ∀ (m n : Int) (X : Obj),
    comp (shiftAddInv m n X) (shiftAddFwd m n X) = id (shift m (shift n X))
  shiftAdd_right : ∀ (m n : Int) (X : Obj),
    comp (shiftAddFwd m n X) (shiftAddInv m n X) = id (shift (m + n) X)
  shiftAdd_nat : ∀ (m n : Int) {X Y} (f : Hom X Y),
    comp (shiftAddFwd m n Y) (shiftMap m (shiftMap n f)) =
      comp (shiftMap (m + n) f) (shiftAddFwd m n X)
  coprod : ∀ (I : Type 0), (I → Obj) → Obj
  inl : ∀ {I : Type 0} {F : I → Obj} (i : I), Hom (F i) (coprod I F)
  desc : ∀ {I : Type 0} {F : I → Obj} {Y : Obj}, (∀ i, Hom (F i) Y) → Hom (coprod I F) Y
  desc_inl : ∀ {I : Type 0} {F : I → Obj} {Y : Obj} (f : ∀ i, Hom (F i) Y) (i : I),
    comp (desc f) (inl i) = f i
  desc_unique : ∀ {I : Type 0} {F : I → Obj} {Y : Obj} (f : ∀ i, Hom (F i) Y)
    (g : Hom (coprod I F) Y), (∀ i, comp g (inl i) = f i) → g = desc f
  finCoprod_ext : ∀ (n : Nat) (F : Fin n → Obj),
    ∃ proj : ∀ k : Fin n, Hom (coprod (Fin n) F) (F k),
      ∀ (W : Obj) (f : Hom W (coprod (Fin n) F)),
        (∀ k : Fin n, comp (proj k) f = zero W (F k)) → f = zero W (coprod (Fin n) F)
  DistTriangle : ∀ (X Y Z : Obj), Hom X Y → Hom Y Z → Hom Z (shift 1 X) → Prop
  tr1_cone : ∀ {X Y : Obj} (f : Hom X Y),
    ∃ (Z : Obj) (g : Hom Y Z) (h : Hom Z (shift 1 X)), DistTriangle X Y Z f g h
  tr2_rot : ∀ {X Y Z : Obj} {u : Hom X Y} {v : Hom Y Z} {w : Hom Z (shift 1 X)},
    DistTriangle X Y Z u v w → DistTriangle Y Z (shift 1 X) v w (shiftMap 1 u)
  tr_exact_hom : ∀ {X Y Z W : Obj} {u : Hom X Y} {v : Hom Y Z} {w : Hom Z (shift 1 X)},
    DistTriangle X Y Z u v w → ∀ (g : Hom W Y),
      comp v g = zero W Z → ∃ h : Hom W X, comp u h = g

/-- Right orthogonal class `S^{⊥_I} = { X | ∀ i ∈ I, D(S, X[i]) = 0 }`. -/
def Perp (D : TriangCat) (S : D.Obj) (I : Int → Prop) (X : D.Obj) : Prop :=
  ∀ i : Int, I i → ∀ f : D.Hom S (D.shift i X), f = D.zero S (D.shift i X)

/-- A t-structure `(U, V)` on a triangulated category `D`. -/
def IsTStructure (D : TriangCat) (U V : D.Obj → Prop) : Prop :=
  (∀ X, U X → U (D.shift 1 X)) ∧
  (∀ Y, V Y → V (D.shift (-1) Y)) ∧
  (∀ X Y, U X → V Y → ∀ f : D.Hom X Y, f = D.zero X Y) ∧
  (∀ X, ∃ (UX VX : D.Obj), U UX ∧ V VX ∧
    ∃ (u : D.Hom UX X) (v : D.Hom X VX) (w : D.Hom VX (D.shift 1 UX)),
      D.DistTriangle UX X VX u v w)

/-- An object `S` is silting if `(S^{⊥_{>0}}, S^{⊥_{≤0}})` is a t-structure. -/
def IsSilting (D : TriangCat) (S : D.Obj) : Prop :=
  IsTStructure D (Perp D S (fun i => i > 0)) (Perp D S (fun i => i ≤ 0))

/-- Membership in the additive closure `Add(S)` (retracts of coproducts of copies of `S`). -/
def InAdd (D : TriangCat) (S X : D.Obj) : Prop :=
  ∃ (I : Type 0) (s : D.Hom X (D.coprod I (fun _ => S)))
    (r : D.Hom (D.coprod I (fun _ => S)) X), D.comp r s = D.id X

/-- An object `S` is tilting if it is silting and `Add(S) ⊆ S^{⊥_{≠0}}`. -/
def IsTilting (D : TriangCat) (S : D.Obj) : Prop :=
  IsSilting D S ∧ ∀ X, InAdd D S X → Perp D S (fun i => i ≠ 0) X

/-- An object `S` is compact if every morphism from `S` into a coproduct factors
through a finite sub-coproduct. -/
def IsCompactObj (D : TriangCat) (S : D.Obj) : Prop :=
  ∀ (I : Type 0) (F : I → D.Obj) (f : D.Hom S (D.coprod I F)),
    ∃ (l : List I) (g : D.Hom S (D.coprod (Fin l.length) (fun k => F (l.get k)))),
      D.comp (D.desc (fun k : Fin l.length => D.inl (l.get k))) g = f

/-- Main theorem for `mo-395011`:
1. Every silting object `S` lies in `S^{⊥_{>0}}`.
2. A compact silting object `S` is tilting iff `D(S, S[i]) = 0` for all `i < 0`.
3. The heart of the silting t-structure `(S^{⊥_{>0}}, S^{⊥_{≤0}})` is `S^{⊥_{≠0}}`.
4. Strict separation: there exists a triangulated category with coproducts having a
   compact object that is silting yet not tilting (sphere-spectrum phenomenon), as well as
   one having a nonzero compact object that is both silting and tilting. -/
theorem main :
    (∀ (D : TriangCat) (S : D.Obj), IsSilting D S → Perp D S (fun i => i > 0) S) ∧
    (∀ (D : TriangCat) (S : D.Obj), IsCompactObj D S → IsSilting D S →
      (IsTilting D S ↔
        ∀ i : Int, i < 0 → ∀ f : D.Hom S (D.shift i S), f = D.zero S (D.shift i S))) ∧
    (∀ (D : TriangCat) (S : D.Obj), IsSilting D S → ∀ X : D.Obj,
      (Perp D S (fun i => i > 0) X ∧ Perp D S (fun i => i ≤ 0) (D.shift (-1) X)) ↔
        Perp D S (fun i => i ≠ 0) X) ∧
    (∃ (D : TriangCat) (S : D.Obj),
      IsCompactObj D S ∧ IsSilting D S ∧ ¬ IsTilting D S) ∧
    (∃ (D : TriangCat) (S : D.Obj),
      IsCompactObj D S ∧ IsSilting D S ∧ IsTilting D S ∧
      ∃ f : D.Hom S S, f ≠ D.zero S S) := by
  sorry

end OMA.S_mo_395011
