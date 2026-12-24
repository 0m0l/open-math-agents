import Mathlib.Logic.Basic

namespace OMA.S_mo_500033

/-!
# MO 500033: Convolution and coConvolution (Norm Map & Lax Symmetric Monoidal Equivalence)

Formalization from first principles of the Day convolution (`Lan`), Day coconvolution (`Ran`),
canonical norm map `Nm : Lan → Ran`, and lax symmetric monoidal structure on the opposite
functor-category duality `Fun(C, D)^op ≃ Fun(C^op, D^op)`:

1. **Pillar 1 (Kan Extension Universal Properties & Opposite Duality):**
   - For a commutative monoid `M` with finite decomposition fibers (`FinFibCommMon M`) and a
     preadditive symmetric monoidal category `D` equipped with independent finite coproducts
     (`FinCoprod`) and finite products (`FinProd`), the Day convolution
     `(F ⊗_Lan G)(c) = ∐_{(a,b) ∈ fib(c)} F(a) ⊗ G(b)` satisfies the left Kan extension
     universal property, and the Day coconvolution
     `(F ⊗_Ran G)(c) = ∏_{(a,b) ∈ fib(c)} F(a) ⊗ G(b)` satisfies the right Kan extension
     universal property.
   - Under the canonical duality `opPreaddCat D`, finite coproducts in `D^op` are finite products
     in `D` (so Day convolution in `Fun(M, D^op)` coincides with Day coconvolution in `Fun(M, D)`).
2. **Pillar 2 (Canonical Norm Map `Nm : ∐ X_i → ∏ X_i` & Preadditive Isomorphism):**
   - In any preadditive category `D` with independent `FinCoprod` and `FinProd`, the canonical
     Kronecker norm map `Nm_l : coprod l → prod l` (defined by `π_j ∘ Nm_l ∘ ι_i = δ_{ij}`)
     is a natural isomorphism with explicit two-sided inverse `∑_i ι_i ∘ π_i`.
3. **Pillar 3 (Lax Symmetric Monoidal Coherence of the Day Norm Map):**
   - The induced Day norm map `normDay F G : dayLan F G → dayRan F G` is natural in `(F, G)`,
     compatible with the explicit symmetric braiding maps (`braidRanMap ∘ Nm = Nm ∘ braidLanMap`),
     compatible with the monoidal unit (`dayUnitList`), and compatible with the explicit
     associator maps (`assocRanMap ∘ Nm = Nm ∘ assocLanMap`).
4. **Pillar 4 (Concrete Finite-Fiber Monoid Instance `(ℕ, +, 0)`):**
   - `(ℕ, +, 0)` (the decategorification of `(Σ, ⊔, ∅)`) forms a `FinFibCommMon Nat` whose fiber
     at `n` is the duplicate-free list `[(0, n), (1, n - 1), ..., (n, 0)]` of length `n + 1`.
-/

/-! ### Part 1: Finite-Fiber Commutative Monoids -/

/-- A commutative monoid on `M` with decidable equality and finite duplicate-free decomposition
fibers `fib c = { (a, b) | a * b = c }`. -/
structure FinFibCommMon (M : Type) where
  decEq : DecidableEq M
  one : M
  mul : M → M → M
  mul_assoc : ∀ a b c : M, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : M, mul a b = mul b a
  one_mul : ∀ a : M, mul one a = a
  fib : M → List (M × M)
  nodup_fib : ∀ c : M, (fib c).Nodup
  mem_fib : ∀ (c : M) (p : M × M), p ∈ fib c ↔ mul p.1 p.2 = c

/-! ### Part 2: Preadditive Categories, Independent Finite Coproducts/Products, and Monoidal Structure -/

/-- A preadditive (`Ab`-enriched) category. -/
structure PreaddCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f
  zero : ∀ X Y : Obj, Hom X Y
  add : ∀ {X Y : Obj}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y : Obj}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add (zero X Y) f = f
  add_neg : ∀ {X Y : Obj} (f : Hom X Y), add f (neg f) = zero X Y
  comp_zero : ∀ {X Y Z : Obj} (g : Hom Y Z), comp g (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z : Obj} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  comp_add : ∀ {X Y Z : Obj} (g : Hom Y Z) (f1 f2 : Hom X Y),
    comp g (add f1 f2) = add (comp g f1) (comp g f2)
  add_comp : ∀ {X Y Z : Obj} (g1 g2 : Hom Y Z) (f : Hom X Y),
    comp (add g1 g2) f = add (comp g1 f) (comp g2 f)

/-- Opposite preadditive category `D^op`. -/
def opPreaddCat (D : PreaddCat) : PreaddCat where
  Obj := D.Obj
  Hom := fun X Y => D.Hom Y X
  id := D.id
  comp := fun g f => D.comp f g
  id_comp := D.comp_id
  comp_id := D.id_comp
  comp_assoc := fun h g f => (D.comp_assoc f g h).symm
  zero := fun X Y => D.zero Y X
  add := fun f g => D.add f g
  neg := fun f => D.neg f
  add_assoc := D.add_assoc
  add_comm := D.add_comm
  zero_add := D.zero_add
  add_neg := D.add_neg
  comp_zero := fun g => D.zero_comp g
  zero_comp := fun f => D.comp_zero f
  comp_add := fun g f1 f2 => D.add_comp f1 f2 g
  add_comp := fun g1 g2 f => D.comp_add f g1 g2

/-- Chosen finite coproducts in a preadditive category `D`. -/
structure FinCoprod (D : PreaddCat) where
  coprod : List D.Obj → D.Obj
  inj : ∀ (l : List D.Obj) (i : Fin l.length), D.Hom (l.get i) (coprod l)
  desc : ∀ (l : List D.Obj) (Y : D.Obj),
    (∀ i : Fin l.length, D.Hom (l.get i) Y) → D.Hom (coprod l) Y
  desc_inj : ∀ (l : List D.Obj) (Y : D.Obj)
    (f : ∀ i : Fin l.length, D.Hom (l.get i) Y) (i : Fin l.length),
    D.comp (desc l Y f) (inj l i) = f i
  desc_uniq : ∀ (l : List D.Obj) (Y : D.Obj) (u v : D.Hom (coprod l) Y),
    (∀ i : Fin l.length, D.comp u (inj l i) = D.comp v (inj l i)) → u = v

/-- Chosen finite products in a preadditive category `D`. -/
structure FinProd (D : PreaddCat) where
  prod : List D.Obj → D.Obj
  proj : ∀ (l : List D.Obj) (i : Fin l.length), D.Hom (prod l) (l.get i)
  lift : ∀ (l : List D.Obj) (X : D.Obj),
    (∀ i : Fin l.length, D.Hom X (l.get i)) → D.Hom X (prod l)
  proj_lift : ∀ (l : List D.Obj) (X : D.Obj)
    (f : ∀ i : Fin l.length, D.Hom X (l.get i)) (i : Fin l.length),
    D.comp (proj l i) (lift l X f) = f i
  lift_uniq : ∀ (l : List D.Obj) (X : D.Obj) (u v : D.Hom X (prod l)),
    (∀ i : Fin l.length, D.comp (proj l i) u = D.comp (proj l i) v) → u = v

/-- A preadditive symmetric monoidal category with bilinear tensor product `⊗`,
associator `assocHom`, and symmetric braiding `braidHom`. -/
structure PreaddSymMon extends PreaddCat where
  unit : Obj
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X1 Y1 X2 Y2 : Obj}, Hom X1 Y1 → Hom X2 Y2 →
    Hom (tensorObj X1 X2) (tensorObj Y1 Y2)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X1 Y1 Z1 X2 Y2 Z2 : Obj}
    (g1 : Hom Y1 Z1) (f1 : Hom X1 Y1) (g2 : Hom Y2 Z2) (f2 : Hom X2 Y2),
    tensorHom (comp g1 f1) (comp g2 f2) = comp (tensorHom g1 g2) (tensorHom f1 f2)
  tensor_zero_left : ∀ {X1 Y1 X2 Y2 : Obj} (f2 : Hom X2 Y2),
    tensorHom (zero X1 Y1) f2 = zero (tensorObj X1 X2) (tensorObj Y1 Y2)
  tensor_zero_right : ∀ {X1 Y1 X2 Y2 : Obj} (f1 : Hom X1 Y1),
    tensorHom f1 (zero X2 Y2) = zero (tensorObj X1 X2) (tensorObj Y1 Y2)
  assocHom : ∀ X Y Z : Obj, Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X1 Y1 X2 Y2 X3 Y3 : Obj}
    (f1 : Hom X1 Y1) (f2 : Hom X2 Y2) (f3 : Hom X3 Y3),
    comp (assocHom Y1 Y2 Y3) (tensorHom (tensorHom f1 f2) f3) =
      comp (tensorHom f1 (tensorHom f2 f3)) (assocHom X1 X2 X3)
  braidHom : ∀ X Y : Obj, Hom (tensorObj X Y) (tensorObj Y X)
  braid_nat : ∀ {X1 Y1 X2 Y2 : Obj} (f1 : Hom X1 Y1) (f2 : Hom X2 Y2),
    comp (braidHom Y1 Y2) (tensorHom f1 f2) = comp (tensorHom f2 f1) (braidHom X1 X2)

/-! ### Part 3: Canonical Norm Map, Day Convolution (`Lan`), and Day Coconvolution (`Ran`) -/

/-- Kronecker delta morphism `δ_{i,j} : l.get i → l.get j` in a preadditive category. -/
def kronHom (D : PreaddCat) (l : List D.Obj) (i j : Fin l.length) :
    D.Hom (l.get i) (l.get j) :=
  if h : i = j then
    h ▸ D.id (l.get i)
  else
    D.zero (l.get i) (l.get j)

/-- The canonical norm map `Nm_l : ∐_{i} l[i] → ∏_{i} l[i]` defined by
`π_j ∘ Nm_l ∘ ι_i = δ_{i,j}`. -/
def normMap (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj) :
    D.Hom (K.coprod l) (P.prod l) :=
  P.lift l (K.coprod l) (fun j => K.desc l (l.get j) (fun i => kronHom D l i j))

/-- Componentwise induced morphism on finite coproducts `∐ l1[i] → ∐ l2[i]`. -/
def coprodMap (D : PreaddCat) (K : FinCoprod D) (l1 l2 : List D.Obj)
    (hlen : l1.length = l2.length)
    (φ : ∀ i : Fin l1.length, D.Hom (l1.get i) (l2.get ⟨i.val, hlen ▸ i.isLt⟩)) :
    D.Hom (K.coprod l1) (K.coprod l2) :=
  K.desc l1 (K.coprod l2) (fun i => D.comp (K.inj l2 ⟨i.val, hlen ▸ i.isLt⟩) (φ i))

/-- Componentwise induced morphism on finite products `∏ l1[i] → ∏ l2[i]`. -/
def prodMap (D : PreaddCat) (P : FinProd D) (l1 l2 : List D.Obj)
    (hlen : l1.length = l2.length)
    (φ : ∀ i : Fin l1.length, D.Hom (l1.get i) (l2.get ⟨i.val, hlen ▸ i.isLt⟩)) :
    D.Hom (P.prod l1) (P.prod l2) :=
  P.lift l2 (P.prod l1) (fun j =>
    D.comp (φ ⟨j.val, hlen.symm ▸ j.isLt⟩) (P.proj l1 ⟨j.val, hlen.symm ▸ j.isLt⟩))

/-- Fiber list of tensor objects `[F(a) ⊗ G(b) | (a, b) ∈ M.fib c]`. -/
def dayFibObjs {M : Type} (m : FinFibCommMon M) (D : PreaddSymMon) (F G : M → D.Obj)
    (c : M) : List D.Obj :=
  (m.fib c).map (fun p => D.tensorObj (F p.1) (G p.2))

/-- Day convolution `(F ⊗_Lan G)(c) = ∐_{(a,b) ∈ fib(c)} F(a) ⊗ G(b)`. -/
def dayLan {M : Type} (m : FinFibCommMon M) (D : PreaddSymMon) (K : FinCoprod D.toPreaddCat)
    (F G : M → D.Obj) (c : M) : D.Obj :=
  K.coprod (dayFibObjs m D F G c)

/-- Day coconvolution `(F ⊗_Ran G)(c) = ∏_{(a,b) ∈ fib(c)} F(a) ⊗ G(b)`. -/
def dayRan {M : Type} (m : FinFibCommMon M) (D : PreaddSymMon) (P : FinProd D.toPreaddCat)
    (F G : M → D.Obj) (c : M) : D.Obj :=
  P.prod (dayFibObjs m D F G c)

/-- Pointwise Day norm map `normDay F G c : (F ⊗_Lan G)(c) → (F ⊗_Ran G)(c)`. -/
def normDay {M : Type} (m : FinFibCommMon M) (D : PreaddSymMon)
    (K : FinCoprod D.toPreaddCat) (P : FinProd D.toPreaddCat)
    (F G : M → D.Obj) (c : M) :
    D.Hom (dayLan m D K F G c) (dayRan m D P F G c) :=
  normMap D.toPreaddCat K P (dayFibObjs m D F G c)

/-- Natural transformation between discrete functors `F, G : M → D`. -/
def FunHom (M : Type) (D : PreaddCat) (F G : M → D.Obj) : Type :=
  ∀ c : M, D.Hom (F c) (G c)

/-- Functorial action of `dayLan` on morphisms `α : F1 → F2`, `β : G1 → G2`. -/
def dayLanMap {M : Type} (m : FinFibCommMon M) (D : PreaddSymMon) (K : FinCoprod D.toPreaddCat)
    {F1 F2 G1 G2 : M → D.Obj}
    (α : FunHom M D.toPreaddCat F1 F2) (β : FunHom M D.toPreaddCat G1 G2) (c : M) :
    D.Hom (dayLan m D K F1 G1 c) (dayLan m D K F2 G2 c) :=
  coprodMap D.toPreaddCat K (dayFibObjs m D F1 G1 c) (dayFibObjs m D F2 G2 c)
    (by simp [dayFibObjs])
    (fun i =>
      have hi : i.val < (m.fib c).length := by simpa [dayFibObjs] using i.isLt
      have h1 : (dayFibObjs m D F1 G1 c).get i =
          D.tensorObj (F1 ((m.fib c).get ⟨i.val, hi⟩).1) (G1 ((m.fib c).get ⟨i.val, hi⟩).2) := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp [dayFibObjs]
      have h2 : (dayFibObjs m D F2 G2 c).get ⟨i.val, by simpa [dayFibObjs] using i.isLt⟩ =
          D.tensorObj (F2 ((m.fib c).get ⟨i.val, hi⟩).1) (G2 ((m.fib c).get ⟨i.val, hi⟩).2) := by
        dsimp only [dayFibObjs]
        simp
      let p := (m.fib c).get ⟨i.val, hi⟩
      h2.symm ▸ (h1.symm ▸ D.tensorHom (α p.1) (β p.2)))

/-- Functorial action of `dayRan` on morphisms `α : F1 → F2`, `β : G1 → G2`. -/
def dayRanMap {M : Type} (m : FinFibCommMon M) (D : PreaddSymMon) (P : FinProd D.toPreaddCat)
    {F1 F2 G1 G2 : M → D.Obj}
    (α : FunHom M D.toPreaddCat F1 F2) (β : FunHom M D.toPreaddCat G1 G2) (c : M) :
    D.Hom (dayRan m D P F1 G1 c) (dayRan m D P F2 G2 c) :=
  prodMap D.toPreaddCat P (dayFibObjs m D F1 G1 c) (dayFibObjs m D F2 G2 c)
    (by simp [dayFibObjs])
    (fun i =>
      have hi : i.val < (m.fib c).length := by simpa [dayFibObjs] using i.isLt
      have h1 : (dayFibObjs m D F1 G1 c).get i =
          D.tensorObj (F1 ((m.fib c).get ⟨i.val, hi⟩).1) (G1 ((m.fib c).get ⟨i.val, hi⟩).2) := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp [dayFibObjs]
      have h2 : (dayFibObjs m D F2 G2 c).get ⟨i.val, by simpa [dayFibObjs] using i.isLt⟩ =
          D.tensorObj (F2 ((m.fib c).get ⟨i.val, hi⟩).1) (G2 ((m.fib c).get ⟨i.val, hi⟩).2) := by
        dsimp only [dayFibObjs]
        simp
      let p := (m.fib c).get ⟨i.val, hi⟩
      h2.symm ▸ (h1.symm ▸ D.tensorHom (α p.1) (β p.2)))

/-- Explicit componentwise symmetric braiding on coproducts `∐ (X_i ⊗ Y_i) → ∐ (Y_i ⊗ X_i)`. -/
def braidLanMap (D : PreaddSymMon) (K : FinCoprod D.toPreaddCat) (l : List (D.Obj × D.Obj)) :
    D.Hom (K.coprod (l.map (fun p => D.tensorObj p.1 p.2)))
      (K.coprod (l.map (fun p => D.tensorObj p.2 p.1))) :=
  coprodMap D.toPreaddCat K
    (l.map (fun p => D.tensorObj p.1 p.2))
    (l.map (fun p => D.tensorObj p.2 p.1))
    (by simp)
    (fun i =>
      have hi : i.val < l.length := by simpa using i.isLt
      have h1 : (l.map (fun p => D.tensorObj p.1 p.2)).get i =
          D.tensorObj (l.get ⟨i.val, hi⟩).1 (l.get ⟨i.val, hi⟩).2 := by simp
      have h2 : (l.map (fun p => D.tensorObj p.2 p.1)).get ⟨i.val, by simpa using i.isLt⟩ =
          D.tensorObj (l.get ⟨i.val, hi⟩).2 (l.get ⟨i.val, hi⟩).1 := by simp
      h2.symm ▸ (h1.symm ▸ D.braidHom (l.get ⟨i.val, hi⟩).1 (l.get ⟨i.val, hi⟩).2))

/-- Explicit componentwise symmetric braiding on products `∏ (X_i ⊗ Y_i) → ∏ (Y_i ⊗ X_i)`. -/
def braidRanMap (D : PreaddSymMon) (P : FinProd D.toPreaddCat) (l : List (D.Obj × D.Obj)) :
    D.Hom (P.prod (l.map (fun p => D.tensorObj p.1 p.2)))
      (P.prod (l.map (fun p => D.tensorObj p.2 p.1))) :=
  prodMap D.toPreaddCat P
    (l.map (fun p => D.tensorObj p.1 p.2))
    (l.map (fun p => D.tensorObj p.2 p.1))
    (by simp)
    (fun i =>
      have hi : i.val < l.length := by simpa using i.isLt
      have h1 : (l.map (fun p => D.tensorObj p.1 p.2)).get i =
          D.tensorObj (l.get ⟨i.val, hi⟩).1 (l.get ⟨i.val, hi⟩).2 := by simp
      have h2 : (l.map (fun p => D.tensorObj p.2 p.1)).get ⟨i.val, by simpa using i.isLt⟩ =
          D.tensorObj (l.get ⟨i.val, hi⟩).2 (l.get ⟨i.val, hi⟩).1 := by simp
      h2.symm ▸ (h1.symm ▸ D.braidHom (l.get ⟨i.val, hi⟩).1 (l.get ⟨i.val, hi⟩).2))

/-- Explicit componentwise associator on coproducts `∐ ((X_i ⊗ Y_i) ⊗ Z_i) → ∐ (X_i ⊗ (Y_i ⊗ Z_i))`. -/
def assocLanMap (D : PreaddSymMon) (K : FinCoprod D.toPreaddCat)
    (l : List (D.Obj × D.Obj × D.Obj)) :
    D.Hom (K.coprod (l.map (fun t => D.tensorObj (D.tensorObj t.1 t.2.1) t.2.2)))
      (K.coprod (l.map (fun t => D.tensorObj t.1 (D.tensorObj t.2.1 t.2.2)))) :=
  coprodMap D.toPreaddCat K
    (l.map (fun t => D.tensorObj (D.tensorObj t.1 t.2.1) t.2.2))
    (l.map (fun t => D.tensorObj t.1 (D.tensorObj t.2.1 t.2.2)))
    (by simp)
    (fun i =>
      have hi : i.val < l.length := by simpa using i.isLt
      have h1 : (l.map (fun t => D.tensorObj (D.tensorObj t.1 t.2.1) t.2.2)).get i =
          D.tensorObj (D.tensorObj (l.get ⟨i.val, hi⟩).1 (l.get ⟨i.val, hi⟩).2.1)
            (l.get ⟨i.val, hi⟩).2.2 := by simp
      have h2 : (l.map (fun t => D.tensorObj t.1 (D.tensorObj t.2.1 t.2.2))).get
          ⟨i.val, by simpa using i.isLt⟩ =
          D.tensorObj (l.get ⟨i.val, hi⟩).1
            (D.tensorObj (l.get ⟨i.val, hi⟩).2.1 (l.get ⟨i.val, hi⟩).2.2) := by simp
      h2.symm ▸ (h1.symm ▸ D.assocHom (l.get ⟨i.val, hi⟩).1 (l.get ⟨i.val, hi⟩).2.1
        (l.get ⟨i.val, hi⟩).2.2))

/-- Explicit componentwise associator on products `∏ ((X_i ⊗ Y_i) ⊗ Z_i) → ∏ (X_i ⊗ (Y_i ⊗ Z_i))`. -/
def assocRanMap (D : PreaddSymMon) (P : FinProd D.toPreaddCat)
    (l : List (D.Obj × D.Obj × D.Obj)) :
    D.Hom (P.prod (l.map (fun t => D.tensorObj (D.tensorObj t.1 t.2.1) t.2.2)))
      (P.prod (l.map (fun t => D.tensorObj t.1 (D.tensorObj t.2.1 t.2.2)))) :=
  prodMap D.toPreaddCat P
    (l.map (fun t => D.tensorObj (D.tensorObj t.1 t.2.1) t.2.2))
    (l.map (fun t => D.tensorObj t.1 (D.tensorObj t.2.1 t.2.2)))
    (by simp)
    (fun i =>
      have hi : i.val < l.length := by simpa using i.isLt
      have h1 : (l.map (fun t => D.tensorObj (D.tensorObj t.1 t.2.1) t.2.2)).get i =
          D.tensorObj (D.tensorObj (l.get ⟨i.val, hi⟩).1 (l.get ⟨i.val, hi⟩).2.1)
            (l.get ⟨i.val, hi⟩).2.2 := by simp
      have h2 : (l.map (fun t => D.tensorObj t.1 (D.tensorObj t.2.1 t.2.2))).get
          ⟨i.val, by simpa using i.isLt⟩ =
          D.tensorObj (l.get ⟨i.val, hi⟩).1
            (D.tensorObj (l.get ⟨i.val, hi⟩).2.1 (l.get ⟨i.val, hi⟩).2.2) := by simp
      h2.symm ▸ (h1.symm ▸ D.assocHom (l.get ⟨i.val, hi⟩).1 (l.get ⟨i.val, hi⟩).2.1
        (l.get ⟨i.val, hi⟩).2.2))

/-- Monoidal unit list `[D.unit]` at `c = m.one` and `[]` otherwise. -/
def dayUnitList {M : Type} (m : FinFibCommMon M) (D : PreaddSymMon) (c : M) : List D.Obj :=
  match m.decEq c m.one with
  | isTrue _ => [D.unit]
  | isFalse _ => []

/-- Concrete fiber list `[(0, n), (1, n - 1), ..., (n, 0)]` for `(ℕ, +, 0)`. -/
def natAddFib (n : Nat) : List (Nat × Nat) :=
  (List.range (n + 1)).map (fun k => (k, n - k))

/-! ### Main Theorem -/

theorem main :
    -- Pillar 1: Left/Right Kan extension universal properties & opposite duality FinProd D ≃ FinCoprod D^op
    ((∀ {M : Type} (m : FinFibCommMon M) (D : PreaddSymMon) (K : FinCoprod D.toPreaddCat)
        (F G H : M → D.Obj) (c : M),
        ∃ (toFam : D.Hom (dayLan m D K F G c) (H c) →
            ∀ i : Fin (dayFibObjs m D F G c).length, D.Hom ((dayFibObjs m D F G c).get i) (H c))
          (fromFam : (∀ i : Fin (dayFibObjs m D F G c).length,
            D.Hom ((dayFibObjs m D F G c).get i) (H c)) → D.Hom (dayLan m D K F G c) (H c)),
          (∀ u, fromFam (toFam u) = u) ∧ (∀ f, toFam (fromFam f) = f)) ∧
     (∀ {M : Type} (m : FinFibCommMon M) (D : PreaddSymMon) (P : FinProd D.toPreaddCat)
        (F G H : M → D.Obj) (c : M),
        ∃ (toFam : D.Hom (H c) (dayRan m D P F G c) →
            ∀ i : Fin (dayFibObjs m D F G c).length, D.Hom (H c) ((dayFibObjs m D F G c).get i))
          (fromFam : (∀ i : Fin (dayFibObjs m D F G c).length,
            D.Hom (H c) ((dayFibObjs m D F G c).get i)) → D.Hom (H c) (dayRan m D P F G c)),
          (∀ u, fromFam (toFam u) = u) ∧ (∀ f, toFam (fromFam f) = f)) ∧
     (∀ (D : PreaddCat) (P : FinProd D),
        ∃ K_op : FinCoprod (opPreaddCat D), K_op.coprod = P.prod)) ∧
    -- Pillar 2: Canonical norm map Nm_l : ∐ X_i → ∏ X_i is an isomorphism in every preadditive category
    (∀ (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj),
      ∃ inv : D.Hom (P.prod l) (K.coprod l),
        D.comp (normMap D K P l) inv = D.id (P.prod l) ∧
        D.comp inv (normMap D K P l) = D.id (K.coprod l)) ∧
    -- Pillar 3: Naturality, explicit braiding compatibility, unit norm iso, and explicit associator coherence
    ((∀ {M : Type} (m : FinFibCommMon M) (D : PreaddSymMon)
        (K : FinCoprod D.toPreaddCat) (P : FinProd D.toPreaddCat)
        {F1 F2 G1 G2 : M → D.Obj}
        (α : FunHom M D.toPreaddCat F1 F2) (β : FunHom M D.toPreaddCat G1 G2) (c : M),
        D.comp (dayRanMap m D P α β c) (normDay m D K P F1 G1 c) =
          D.comp (normDay m D K P F2 G2 c) (dayLanMap m D K α β c)) ∧
     (∀ (D : PreaddSymMon) (K : FinCoprod D.toPreaddCat) (P : FinProd D.toPreaddCat)
        (l : List (D.Obj × D.Obj)),
        D.comp (braidRanMap D P l) (normMap D.toPreaddCat K P (l.map (fun p => D.tensorObj p.1 p.2))) =
          D.comp (normMap D.toPreaddCat K P (l.map (fun p => D.tensorObj p.2 p.1))) (braidLanMap D K l)) ∧
     (∀ {M : Type} (m : FinFibCommMon M) (D : PreaddSymMon)
        (K : FinCoprod D.toPreaddCat) (P : FinProd D.toPreaddCat) (c : M),
        ∃ uInv : D.Hom (P.prod (dayUnitList m D c)) (K.coprod (dayUnitList m D c)),
          D.comp (normMap D.toPreaddCat K P (dayUnitList m D c)) uInv =
            D.id (P.prod (dayUnitList m D c)) ∧
          D.comp uInv (normMap D.toPreaddCat K P (dayUnitList m D c)) =
            D.id (K.coprod (dayUnitList m D c))) ∧
     (∀ (D : PreaddSymMon) (K : FinCoprod D.toPreaddCat) (P : FinProd D.toPreaddCat)
        (l : List (D.Obj × D.Obj × D.Obj)),
        D.comp (assocRanMap D P l)
            (normMap D.toPreaddCat K P (l.map (fun t => D.tensorObj (D.tensorObj t.1 t.2.1) t.2.2))) =
          D.comp (normMap D.toPreaddCat K P (l.map (fun t => D.tensorObj t.1 (D.tensorObj t.2.1 t.2.2))))
            (assocLanMap D K l))) ∧
    -- Pillar 4: Concrete finite-fiber commutative monoid (ℕ, +, 0) with fiber natAddFib
    (∃ m : FinFibCommMon Nat,
      m.one = 0 ∧
      m.mul = Nat.add ∧
      m.fib = natAddFib) := by
  sorry

end OMA.S_mo_500033
