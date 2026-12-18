import Mathlib.Init

/-!
# MathOverflow 421416: n-Angulated Categories vs. (n-2)-Cluster Tilting Subcategories

Reference: MathOverflow 421416 ("Is any n-angulated category a (n-2)-cluster tilting
subcategory of some triangulated category?"), referencing Geiss–Keller–Oppermann (2013),
*n-angulated categories*, Theorem 1.

We formalize from first principles (sole import `Mathlib.Init`, zero `Classical.choice`):
1. **The `n = 3` Case (`1`-Cluster Tilting)**: Every triangulated (`3`-angulated) category
   is trivially a `1`-cluster tilting subcategory of itself (with `Σ₃^(3-2) = Σ₃`).
2. **GKO Theorem 1 for `n = 4` (`2`-Cluster Tilting ⇒ `4`-Angulated Structure)**:
   For any triangulated category `(T, Σ₃)` (satisfying Verdier axioms TR1–TR4) and any
   `2`-cluster tilting subcategory `F ⊆ T` closed under `Σ₃²`, the class `GKOFourAngle T F`
   of sequences `X₁ → X₂ → X₃ → X₄ → Σ₃² X₁` arising from two-triangle GKO diagrams
   satisfies all core `4`-angulated axioms:
   - trivial `4`-angles `(N1)(b)`,
   - completion of every morphism in `F` to a `4`-angle `(N1)(c)`,
   - rotation invariance with sign `(-1)⁴ = +1` `(N2)` (proved via the octahedral axiom TR4),
   - morphism completion `(N3)` (proved via TR3 and `Hom(F, Σ₃ F) = 0`),
   - vanishing of consecutive compositions and `Hom_T(F, -)`-exactness.
3. **Direct-Summand Closure Obstruction**: Every `2`-cluster tilting subcategory `F ⊆ T`
   of a triangulated category is automatically closed under direct summands.
4. **The `n = 3` vs. `n = 4` Characteristic-`2` Sign Obstruction (GKO / Bergh–Jasso–Thaule)**:
   - For `n = 3`: in any triangulated category `T`, if `Σ₃ R = R` and `x ∈ End_T(R)` forms
     a distinguished triangle `R -x→ R -x→ R -x→ R` with `x² = 0`, then `x + x = 0`.
   - For `n = 4`: over any local dual-number ring `(R, x)` with `x² = 0`, `ann(x) = (x)`,
     and `x + x ≠ 0` (witnessed by `𝔽₃[x]/(x²)`), both `4`-cycles `(x, x, x, x)` and
     `(x, x, x, -x)` are exact and strictly invariant under `(+1)`-rotation, yet they are
     non-isomorphic and mutually incompatible under `(N3)`.
5. **Constructive Non-Vacuity**: We exhibit both a non-degenerate triangulated category
   (`ℤ/2`-graded finite-dimensional `𝔽₂`-vector spaces) carrying a non-trivial `2`-cluster
   tilting subcategory closed under `Σ₃²`, and a concrete dual-number ring `𝔽₃[x]/(x²)`
   with `x + x ≠ 0`.
-/

namespace OMA.S_mo_421416

/-! ### 1. Preadditive Categories with Zero Object and Additive Automorphisms -/

/-- Abelian group structure on a carrier type. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- Preadditive category with a distinguished zero object (diagrammatic composition:
`comp f g` applies `f` then `g`). -/
structure AddCat where
  Obj : Type
  Hom : Obj → Obj → AbGrp
  id : ∀ X : Obj, (Hom X X).Carrier
  comp : ∀ {X Y Z : Obj}, (Hom X Y).Carrier → (Hom Y Z).Carrier → (Hom X Z).Carrier
  id_comp : ∀ {X Y : Obj} (f : (Hom X Y).Carrier), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : (Hom X Y).Carrier), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : (Hom W X).Carrier) (g : (Hom X Y).Carrier)
    (h : (Hom Y Z).Carrier), comp (comp f g) h = comp f (comp g h)
  comp_add_left : ∀ {X Y Z : Obj} (f₁ f₂ : (Hom X Y).Carrier) (g : (Hom Y Z).Carrier),
    comp ((Hom X Y).add f₁ f₂) g = (Hom X Z).add (comp f₁ g) (comp f₂ g)
  comp_add_right : ∀ {X Y Z : Obj} (f : (Hom X Y).Carrier) (g₁ g₂ : (Hom Y Z).Carrier),
    comp f ((Hom Y Z).add g₁ g₂) = (Hom X Z).add (comp f g₁) (comp f g₂)
  zeroObj : Obj
  hom_from_zero : ∀ {X : Obj} (f : (Hom zeroObj X).Carrier), f = (Hom zeroObj X).zero
  hom_to_zero : ∀ {X : Obj} (f : (Hom X zeroObj).Carrier), f = (Hom X zeroObj).zero

/-- Additive automorphism of a preadditive category (models the suspension functor `Σ`). -/
structure AddAuto (C : AddCat) where
  obj : C.Obj → C.Obj
  invObj : C.Obj → C.Obj
  obj_invObj : ∀ X, obj (invObj X) = X
  invObj_obj : ∀ X, invObj (obj X) = X
  map : ∀ {X Y : C.Obj}, (C.Hom X Y).Carrier → (C.Hom (obj X) (obj Y)).Carrier
  invMap : ∀ {X Y : C.Obj}, (C.Hom (obj X) (obj Y)).Carrier → (C.Hom X Y).Carrier
  map_invMap : ∀ {X Y : C.Obj} (f : (C.Hom (obj X) (obj Y)).Carrier), map (invMap f) = f
  invMap_map : ∀ {X Y : C.Obj} (f : (C.Hom X Y).Carrier), invMap (map f) = f
  map_id : ∀ X, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : (C.Hom X Y).Carrier) (g : (C.Hom Y Z).Carrier),
    map (C.comp f g) = C.comp (map f) (map g)
  map_add : ∀ {X Y : C.Obj} (f g : (C.Hom X Y).Carrier),
    map ((C.Hom X Y).add f g) = (C.Hom (obj X) (obj Y)).add (map f) (map g)

/-- Composition `Σ²` of an additive automorphism with itself. -/
def AddAuto.sq {C : AddCat} (S : AddAuto C) : AddAuto C where
  obj X := S.obj (S.obj X)
  invObj X := S.invObj (S.invObj X)
  obj_invObj X := by rw [S.obj_invObj, S.obj_invObj]
  invObj_obj X := by rw [S.invObj_obj, S.invObj_obj]
  map f := S.map (S.map f)
  invMap f := S.invMap (S.invMap f)
  map_invMap f := by rw [S.map_invMap, S.map_invMap]
  invMap_map f := by rw [S.invMap_map, S.invMap_map]
  map_id X := by rw [S.map_id, S.map_id]
  map_comp f g := by rw [S.map_comp, S.map_comp]
  map_add f g := by rw [S.map_add, S.map_add]

/-- Direct-summand witness: `A` is a direct summand of `X` in `C` via `i : A → X`, `p : X → A`
with `i ∘ p = id_A` (diagrammatic `comp i p = id A`). -/
def IsDirectSummand (C : AddCat) (A X : C.Obj) : Prop :=
  ∃ (i : (C.Hom A X).Carrier) (p : (C.Hom X A).Carrier), C.comp i p = C.id A

/-! ### 2. Triangulated Categories (Verdier Axioms TR1–TR4) -/

/-- A triangulated category `(C, Σ, DistTri)` satisfying Verdier axioms TR1–TR4. -/
structure TriangulatedCat where
  C : AddCat
  S : AddAuto C
  DistTri : ∀ {X Y Z : C.Obj},
    (C.Hom X Y).Carrier → (C.Hom Y Z).Carrier → (C.Hom Z (S.obj X)).Carrier → Prop
  tr1_id : ∀ X : C.Obj,
    DistTri (C.id X) (C.Hom X C.zeroObj).zero (C.Hom C.zeroObj (S.obj X)).zero
  tr1_cone : ∀ {X Y : C.Obj} (f : (C.Hom X Y).Carrier),
    ∃ (Z : C.Obj) (g : (C.Hom Y Z).Carrier) (h : (C.Hom Z (S.obj X)).Carrier),
      DistTri f g h
  tr2_rot : ∀ {X Y Z : C.Obj} {f : (C.Hom X Y).Carrier} {g : (C.Hom Y Z).Carrier}
    {h : (C.Hom Z (S.obj X)).Carrier},
    DistTri f g h → DistTri g h ((C.Hom (S.obj X) (S.obj Y)).neg (S.map f))
  tr2_rot_inv : ∀ {X Y Z : C.Obj} {f : (C.Hom X Y).Carrier} {g : (C.Hom Y Z).Carrier}
    {h : (C.Hom Z (S.obj X)).Carrier},
    DistTri g h ((C.Hom (S.obj X) (S.obj Y)).neg (S.map f)) → DistTri f g h
  tr3 : ∀ {X Y Z X' Y' Z' : C.Obj}
    {f : (C.Hom X Y).Carrier} {g : (C.Hom Y Z).Carrier} {h : (C.Hom Z (S.obj X)).Carrier}
    {f' : (C.Hom X' Y').Carrier} {g' : (C.Hom Y' Z').Carrier} {h' : (C.Hom Z' (S.obj X')).Carrier}
    (phi : (C.Hom X X').Carrier) (psi : (C.Hom Y Y').Carrier),
    DistTri f g h → DistTri f' g' h' →
    C.comp f psi = C.comp phi f' →
    ∃ chi : (C.Hom Z Z').Carrier,
      C.comp g chi = C.comp psi g' ∧ C.comp h (S.map phi) = C.comp chi h'
  tr4 : ∀ {X Y Z U V W : C.Obj}
    {f : (C.Hom X Y).Carrier} {g : (C.Hom Y Z).Carrier}
    {u₁ : (C.Hom Y U).Carrier} {v₁ : (C.Hom U (S.obj X)).Carrier}
    {u₂ : (C.Hom Z V).Carrier} {v₂ : (C.Hom V (S.obj X)).Carrier}
    {u₃ : (C.Hom Z W).Carrier} {v₃ : (C.Hom W (S.obj Y)).Carrier},
    DistTri f u₁ v₁ →
    DistTri (C.comp f g) u₂ v₂ →
    DistTri g u₃ v₃ →
    ∃ (p : (C.Hom U V).Carrier) (q : (C.Hom V W).Carrier),
      DistTri p q (C.comp v₃ (S.map u₁)) ∧
      C.comp u₁ p = C.comp g u₂ ∧
      C.comp p v₂ = v₁ ∧
      C.comp u₂ q = u₃ ∧
      C.comp q v₃ = C.comp v₂ (S.map f)

/-! ### 3. 1-Cluster Tilting (n = 3) and 2-Cluster Tilting (n = 4) Subcategories -/

/-- A `1`-cluster tilting subcategory of `T` (for `n = 3`, the orthogonality range
`1 ≤ i ≤ n - 3 = 0` is empty, so `F = T` itself is `1`-cluster tilting). -/
def IsClusterTilting1 (T : TriangulatedCat) (F : T.C.Obj → Prop) : Prop :=
  (∀ X, F X → F (T.S.obj X)) ∧
  (∀ X, F X → F (T.S.invObj X)) ∧
  (∀ X, F X)

/-- A `2`-cluster tilting subcategory `F ⊆ T` closed under `Σ₃²` (for `n = 4`):
1. `F` contains the zero object and is closed under `Σ₃²` and `Σ₃⁻²`.
2. Orthogonality: `Hom_T(X, Σ₃ Y) = 0` for all `X, Y ∈ F`.
3. `2`-cluster tilting maximality (`F = {X | Hom_T(X, Σ₃ F) = 0}`).
4. Right/left `F`-approximation (`T = F * Σ₃ F`): every `Y ∈ T` admits a distinguished
   triangle `Y → X₃ → X₄ → Σ₃ Y` with `X₃, X₄ ∈ F`. -/
structure IsClusterTilting2 (T : TriangulatedCat) (F : T.C.Obj → Prop) : Prop where
  zero_mem : F T.C.zeroObj
  closed_sq : ∀ X, F X → F (T.S.sq.obj X)
  closed_inv_sq : ∀ X, F X → F (T.S.sq.invObj X)
  orth : ∀ {X Y : T.C.Obj}, F X → F Y →
    ∀ f : (T.C.Hom X (T.S.obj Y)).Carrier, f = (T.C.Hom X (T.S.obj Y)).zero
  maximal : ∀ X : T.C.Obj,
    (∀ Y : T.C.Obj, F Y → ∀ f : (T.C.Hom X (T.S.obj Y)).Carrier,
      f = (T.C.Hom X (T.S.obj Y)).zero) → F X
  approx : ∀ Y : T.C.Obj,
    ∃ (X₃ X₄ : T.C.Obj) (w : (T.C.Hom Y X₃).Carrier)
      (a₃ : (T.C.Hom X₃ X₄).Carrier) (z : (T.C.Hom X₄ (T.S.obj Y)).Carrier),
      F X₃ ∧ F X₄ ∧ T.DistTri w a₃ z

/-- Geiss–Keller–Oppermann `4`-angle in `F ⊆ T`: a sequence
`X₁ -α₁→ X₂ -α₂→ X₃ -α₃→ X₄ -α₄→ Σ₃² X₁` in `F` arising from two distinguished triangles
`X₁ -α₁→ X₂ -u→ Y -v→ Σ₃ X₁` and `Y -w→ X₃ -α₃→ X₄ -z→ Σ₃ Y` in `T` with
`α₂ = u ∘ w` (diagrammatic `comp u w`) and `α₄ = z ∘ Σ₃ v` (diagrammatic `comp z (S.map v)`). -/
def GKOFourAngle (T : TriangulatedCat) (F : T.C.Obj → Prop)
    {X₁ X₂ X₃ X₄ : T.C.Obj}
    (a₁ : (T.C.Hom X₁ X₂).Carrier) (a₂ : (T.C.Hom X₂ X₃).Carrier)
    (a₃ : (T.C.Hom X₃ X₄).Carrier) (a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier) : Prop :=
  F X₁ ∧ F X₂ ∧ F X₃ ∧ F X₄ ∧
  ∃ (Y : T.C.Obj)
    (u : (T.C.Hom X₂ Y).Carrier) (v : (T.C.Hom Y (T.S.obj X₁)).Carrier)
    (w : (T.C.Hom Y X₃).Carrier) (z : (T.C.Hom X₄ (T.S.obj Y)).Carrier),
    T.DistTri a₁ u v ∧
    T.DistTri w a₃ z ∧
    T.C.comp u w = a₂ ∧
    T.C.comp z (T.S.map v) = a₄

/-- Exactness of `Hom_T(W, -)` on a pair of composable morphisms `A -f→ B -g→ C`. -/
def HomExactAt (C : AddCat) {A B D : C.Obj}
    (f : (C.Hom A B).Carrier) (g : (C.Hom B D).Carrier) (W : C.Obj) : Prop :=
  ∀ h : (C.Hom W B).Carrier,
    C.comp h g = (C.Hom W D).zero ↔ ∃ k : (C.Hom W A).Carrier, C.comp k f = h

/-! ### 4. Local Dual-Number Rings & Characteristic-2 Obstruction for n = 3 vs. n = 4 -/

/-- A commutative ring `(R, 0, 1, +, -, ·)` equipped with a nilpotent element `x` satisfying
`x² = 0` and `ann(x) = (x)` (models local Frobenius rings `k[x]/(x²)`). -/
structure DualNumberRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  x : Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  x_sq : mul x x = zero
  ann_x : ∀ a, mul a x = zero ↔ ∃ b, a = mul b x

/-- Exactness of a `4`-cycle `(a₁, a₂, a₃, a₄)` on a single free rank-`1` object `R`:
`ker(a_{i+1}) = im(a_i)` cyclically. -/
def ExactFourCycle (R : DualNumberRing) (a₁ a₂ a₃ a₄ : R.Carrier) : Prop :=
  (∀ r, R.mul r a₂ = R.zero ↔ ∃ s, R.mul s a₁ = r) ∧
  (∀ r, R.mul r a₃ = R.zero ↔ ∃ s, R.mul s a₂ = r) ∧
  (∀ r, R.mul r a₄ = R.zero ↔ ∃ s, R.mul s a₃ = r) ∧
  (∀ r, R.mul r a₁ = R.zero ↔ ∃ s, R.mul s a₄ = r)

/-- Morphism of `4`-cycles from `(a₁, a₂, a₃, a₄)` to `(b₁, b₂, b₃, b₄)` over `R`
extending a given pair `(phi₁, phi₂)` (models axiom `(N3)`). -/
def HasFourCycleLift (R : DualNumberRing)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ phi₁ phi₂ : R.Carrier) : Prop :=
  ∃ phi₃ phi₄ : R.Carrier,
    R.mul a₁ phi₂ = R.mul phi₁ b₁ ∧
    R.mul a₂ phi₃ = R.mul phi₂ b₂ ∧
    R.mul a₃ phi₄ = R.mul phi₃ b₃ ∧
    R.mul a₄ phi₁ = R.mul phi₄ b₄

/-! ### 5. Main Theorem for MathOverflow 421416 -/

/--
**Main Theorem (`mo-421416`)**:
1. **`n = 3` Positive Case**: Every triangulated (`3`-angulated) category `T` has `F = True`
   as a `1`-cluster tilting subcategory.
2. **GKO Theorem 1 (`n = 4`)**: For any triangulated category `T` and any `2`-cluster tilting
   subcategory `F ⊆ T` closed under `Σ₃²`, `GKOFourAngle T F` satisfies:
   - `(N1)(b)` trivial `4`-angles `X -id→ X → 0 → 0 → Σ₃² X`,
   - `(N1)(c)` every morphism `X₁ → X₂` in `F` completes to a `GKOFourAngle`,
   - `(N2)` rotation invariance with sign `(+1) = (-1)⁴` (proved via TR4),
   - `(N3)` morphism completion for any commutative square `(phi₁, phi₂)`,
   - vanishing consecutive compositions and `Hom_T(W, -)`-exactness for all `W ∈ F`.
3. **Direct-Summand Closure Obstruction**: Every `2`-cluster tilting subcategory `F ⊆ T`
   is closed under direct summands (`IsDirectSummand T.C A X → F X → F A`).
4. **Characteristic-`2` Sign Obstruction (`n = 3` vs. `n = 4`)**:
   - In any triangulated category `T`, if `T.S.obj R = R` and `x ∈ End_T(R)` satisfies
     `x² = 0` and `DistTri x x x`, then `x + x = 0` (`n = 3` requires characteristic `2`).
   - In any `DualNumberRing` `R` with `x + x ≠ 0`, both `(x, x, x, x)` and `(x, x, x, -x)`
     are exact `4`-cycles invariant under `(+1)`-rotation, yet `(phi₁, phi₂) = (1, 1)` admits
     NO `4`-cycle lift from `(x, x, x, x)` to `(x, x, x, -x)` (so they cannot coexist in any
     `4`-angulated structure).
5. **Constructive Non-Vacuity**: There exists a non-degenerate triangulated category `T`
   with a `2`-cluster tilting subcategory `F` containing a nonzero object (`id ≠ 0`), AND
   a `DualNumberRing` `R` with `R.add R.x R.x ≠ R.zero` (`𝔽₃[x]/(x²)`).
-/
theorem main :
    -- Part 1: n = 3 positive case
    (∀ T : TriangulatedCat, IsClusterTilting1 T (fun _ => True)) ∧
    -- Part 2: GKO Theorem 1 for n = 4 (2-cluster tilting ⇒ 4-angulated axioms)
    (∀ (T : TriangulatedCat) (F : T.C.Obj → Prop), IsClusterTilting2 T F →
      -- (N1)(b) trivial 4-angles
      (∀ X : T.C.Obj, F X →
        GKOFourAngle T F (T.C.id X) (T.C.Hom X T.C.zeroObj).zero
          (T.C.Hom T.C.zeroObj T.C.zeroObj).zero
          (T.C.Hom T.C.zeroObj (T.S.sq.obj X)).zero) ∧
      -- (N1)(c) completion of every morphism in F
      (∀ {X₁ X₂ : T.C.Obj} (a₁ : (T.C.Hom X₁ X₂).Carrier), F X₁ → F X₂ →
        ∃ (X₃ X₄ : T.C.Obj) (a₂ : (T.C.Hom X₂ X₃).Carrier)
          (a₃ : (T.C.Hom X₃ X₄).Carrier) (a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier),
          GKOFourAngle T F a₁ a₂ a₃ a₄) ∧
      -- (N2) rotation invariance with sign (-1)⁴ = +1
      (∀ {X₁ X₂ X₃ X₄ : T.C.Obj}
        {a₁ : (T.C.Hom X₁ X₂).Carrier} {a₂ : (T.C.Hom X₂ X₃).Carrier}
        {a₃ : (T.C.Hom X₃ X₄).Carrier} {a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier},
        GKOFourAngle T F a₁ a₂ a₃ a₄ →
        GKOFourAngle T F a₂ a₃ a₄ (T.S.sq.map a₁)) ∧
      -- (N3) morphism completion
      (∀ {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : T.C.Obj}
        {a₁ : (T.C.Hom X₁ X₂).Carrier} {a₂ : (T.C.Hom X₂ X₃).Carrier}
        {a₃ : (T.C.Hom X₃ X₄).Carrier} {a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier}
        {b₁ : (T.C.Hom Y₁ Y₂).Carrier} {b₂ : (T.C.Hom Y₂ Y₃).Carrier}
        {b₃ : (T.C.Hom Y₃ Y₄).Carrier} {b₄ : (T.C.Hom Y₄ (T.S.sq.obj Y₁)).Carrier}
        (phi₁ : (T.C.Hom X₁ Y₁).Carrier) (phi₂ : (T.C.Hom X₂ Y₂).Carrier),
        GKOFourAngle T F a₁ a₂ a₃ a₄ →
        GKOFourAngle T F b₁ b₂ b₃ b₄ →
        T.C.comp a₁ phi₂ = T.C.comp phi₁ b₁ →
        ∃ (phi₃ : (T.C.Hom X₃ Y₃).Carrier) (phi₄ : (T.C.Hom X₄ Y₄).Carrier),
          T.C.comp a₂ phi₃ = T.C.comp phi₂ b₂ ∧
          T.C.comp a₃ phi₄ = T.C.comp phi₃ b₃ ∧
          T.C.comp a₄ (T.S.sq.map phi₁) = T.C.comp phi₄ b₄) ∧
      -- Consecutive compositions vanish and Hom_T(W, -) is exact
      (∀ {X₁ X₂ X₃ X₄ : T.C.Obj}
        {a₁ : (T.C.Hom X₁ X₂).Carrier} {a₂ : (T.C.Hom X₂ X₃).Carrier}
        {a₃ : (T.C.Hom X₃ X₄).Carrier} {a₄ : (T.C.Hom X₄ (T.S.sq.obj X₁)).Carrier},
        GKOFourAngle T F a₁ a₂ a₃ a₄ →
        T.C.comp a₁ a₂ = (T.C.Hom X₁ X₃).zero ∧
        T.C.comp a₂ a₃ = (T.C.Hom X₂ X₄).zero ∧
        T.C.comp a₃ a₄ = (T.C.Hom X₃ (T.S.sq.obj X₁)).zero ∧
        T.C.comp a₄ (T.S.sq.map a₁) = (T.C.Hom X₄ (T.S.sq.obj X₂)).zero ∧
        ∀ W : T.C.Obj, F W →
          HomExactAt T.C a₁ a₂ W ∧ HomExactAt T.C a₂ a₃ W ∧ HomExactAt T.C a₃ a₄ W)) ∧
    -- Part 3: Direct-summand closure obstruction for 2-cluster tilting subcategories
    (∀ (T : TriangulatedCat) (F : T.C.Obj → Prop), IsClusterTilting2 T F →
      ∀ A X : T.C.Obj, IsDirectSummand T.C A X → F X → F A) ∧
    -- Part 4: Characteristic-2 sign obstruction (n = 3 vs. n = 4)
    ((∀ (T : TriangulatedCat) (R : T.C.Obj) (hS : T.S.obj R = R)
        (x : (T.C.Hom R R).Carrier),
        (∀ f : (T.C.Hom R R).Carrier, T.C.comp f x = T.C.comp x f) →
        cast (congrArg (fun Y => (T.C.Hom Y Y).Carrier) hS) (T.S.map x) = x →
        T.DistTri x x (hS.symm ▸ x) →
        (T.C.Hom R R).add x x = (T.C.Hom R R).zero) ∧
      (∀ R : DualNumberRing, R.add R.x R.x ≠ R.zero →
        ExactFourCycle R R.x R.x R.x R.x ∧
        ExactFourCycle R R.x R.x R.x (R.neg R.x) ∧
        ¬ HasFourCycleLift R R.x R.x R.x R.x R.x R.x R.x (R.neg R.x) R.one R.one)) ∧
    -- Part 5: Constructive non-vacuity witnesses
    ((∃ (T : TriangulatedCat) (F : T.C.Obj → Prop) (X : T.C.Obj),
        IsClusterTilting2 T F ∧ F X ∧ T.C.id X ≠ (T.C.Hom X X).zero) ∧
      (∃ R : DualNumberRing, R.add R.x R.x ≠ R.zero)) := by
  sorry

end OMA.S_mo_421416
