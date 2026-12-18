import Mathlib.Init

/-!
# MO-510193: How much does the cosimplicial commutative ring F(X, Z) know about the space X?

We formalize cosimplicial commutative rings, simplicial sets, the function cosimplicial
commutative ring `F(X, R)` of a simplicial set `X` with coefficients in a commutative ring `R`,
the induced cochain complex and cocycle/coboundary structure, the Alexander-Whitney cup product,
triple Massey products, and the Steenrod cup-1 product (and resulting Steenrod operation
`Sq^{n-1} : H^n(A) -> H^{2n-1}(A)` in characteristic 2), all defined intrinsically from the
cosimplicial commutative ring structure alone.

Our main theorem (`OMA.S_mo_510193.main`) establishes that:
1. Every cosimplicial commutative ring canonically determines a strict differential graded
   algebra (via its cochain complex and Alexander-Whitney cup product), and every morphism
   of cosimplicial commutative rings strictly preserves coboundaries, cup products, and
   triple Massey products.
2. Every cosimplicial commutative ring of characteristic 2 (in particular `F(X, F_2)`)
   canonically carries the Steenrod cup-1 product satisfying the Hirsch coboundary identity,
   inducing a well-defined and natural Steenrod operation `Sq^{n-1} : H^n(A) -> H^{2n-1}(A)`
   determined entirely by the cosimplicial commutative ring structure.
3. For every simplicial set `X`, `F(X, Z)` and `F(X, F_2)` are cosimplicial commutative rings
   with `F(X, F_2)` of characteristic 2, and `F(X, Z)` canonically maps onto `F(X, F_2)` via
   mod-2 reduction.
4. On the concrete classifying simplicial set `B(Z/2) x B(Z/2)`, the cosimplicial Steenrod
   operation `Sq^1 : H^2(F(X, F_2)) -> H^3(F(X, F_2))` is genuinely non-trivial.
-/

namespace OMA.S_mo_510193

/-- A commutative ring with unity, defined from first principles. -/
structure CRing where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A unital ring homomorphism between commutative rings. -/
structure RingHom (A B : CRing) where
  toFun : A.R → B.R
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- The field of two elements `F_2` as a commutative ring. -/
def F2Ring : CRing where
  R := Bool
  zero := false
  one := true
  add := xor
  neg := fun b => b
  mul := and
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

/-- The ring of integers `Z` as a commutative ring. -/
def ZRing : CRing where
  R := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- A cosimplicial commutative ring. -/
structure CosimpCRing where
  obj : Nat → CRing
  coface : ∀ n, Fin (n + 2) → RingHom (obj n) (obj (n + 1))
  codegen : ∀ n, Fin (n + 1) → RingHom (obj (n + 1)) (obj n)
  coface_coface : ∀ n (i : Fin (n + 2)) (j : Fin (n + 3)), i.val < j.val →
    ∀ x, (coface (n + 1) j).toFun ((coface n i).toFun x) =
         (coface (n + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).toFun
           ((coface n ⟨j.val - 1, by omega⟩).toFun x)
  codegen_codegen : ∀ n (i j : Fin (n + 1)), i.val ≤ j.val →
    ∀ x, (codegen n j).toFun ((codegen (n + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).toFun x) =
         (codegen n i).toFun ((codegen (n + 1) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).toFun x)
  codegen_coface_lt : ∀ n (i : Fin (n + 2)) (j : Fin (n + 2)), i.val < j.val →
    ∀ x, (codegen (n + 1) j).toFun
           ((coface (n + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).toFun x) =
         (coface n i).toFun ((codegen n ⟨j.val - 1, by omega⟩).toFun x)
  codegen_coface_eq : ∀ n (j : Fin (n + 1)),
    ∀ x, (codegen n j).toFun ((coface n ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).toFun x) = x
  codegen_coface_succ : ∀ n (j : Fin (n + 1)),
    ∀ x, (codegen n j).toFun ((coface n ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).toFun x) = x
  codegen_coface_gt : ∀ n (i : Fin (n + 3)) (j : Fin (n + 1)), j.val + 1 < i.val →
    ∀ x, (codegen (n + 1) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).toFun ((coface (n + 1) i).toFun x) =
         (coface n ⟨i.val - 1, by omega⟩).toFun ((codegen n j).toFun x)

/-- A morphism of cosimplicial commutative rings. -/
structure CosimpCRingHom (A B : CosimpCRing) where
  level : ∀ n, RingHom (A.obj n) (B.obj n)
  comm_coface : ∀ n (i : Fin (n + 2)) x,
    (level (n + 1)).toFun ((A.coface n i).toFun x) =
    (B.coface n i).toFun ((level n).toFun x)
  comm_codegen : ∀ n (j : Fin (n + 1)) x,
    (level n).toFun ((A.codegen n j).toFun x) =
    (B.codegen n j).toFun ((level (n + 1)).toFun x)

/-- A cosimplicial commutative ring has characteristic 2 if `x + x = 0` in every degree. -/
def IsChar2 (A : CosimpCRing) : Prop :=
  ∀ n (x : (A.obj n).R), (A.obj n).add x x = (A.obj n).zero

/-- A simplicial set. -/
structure SimpSet where
  obj : Nat → Type
  face : ∀ n, Fin (n + 2) → obj (n + 1) → obj n
  degen : ∀ n, Fin (n + 1) → obj n → obj (n + 1)
  face_face : ∀ n (i : Fin (n + 2)) (j : Fin (n + 3)), i.val < j.val →
    ∀ s, face n i (face (n + 1) j s) =
         face n ⟨j.val - 1, by omega⟩ (face (n + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s)
  degen_degen : ∀ n (i j : Fin (n + 1)), i.val ≤ j.val →
    ∀ s, degen (n + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (degen n j s) =
         degen (n + 1) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (degen n i s)
  face_degen_lt : ∀ n (i : Fin (n + 2)) (j : Fin (n + 2)), i.val < j.val →
    ∀ s, face (n + 1) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (degen (n + 1) j s) =
         degen n ⟨j.val - 1, by omega⟩ (face n i s)
  face_degen_eq : ∀ n (j : Fin (n + 1)),
    ∀ s, face n ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (degen n j s) = s
  face_degen_succ : ∀ n (j : Fin (n + 1)),
    ∀ s, face n ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (degen n j s) = s
  face_degen_gt : ∀ n (i : Fin (n + 3)) (j : Fin (n + 1)), j.val + 1 < i.val →
    ∀ s, face (n + 1) i (degen (n + 1) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ s) =
         degen n j (face n ⟨i.val - 1, by omega⟩ s)

/-- Pointwise function ring `X -> R`. -/
def funcRing (X : Type) (C : CRing) : CRing where
  R := X → C.R
  zero := fun _ => C.zero
  one := fun _ => C.one
  add := fun f g x => C.add (f x) (g x)
  neg := fun f x => C.neg (f x)
  mul := fun f g x => C.mul (f x) (g x)
  add_assoc := fun f g h => funext fun x => C.add_assoc (f x) (g x) (h x)
  zero_add := fun f => funext fun x => C.zero_add (f x)
  add_comm := fun f g => funext fun x => C.add_comm (f x) (g x)
  add_left_neg := fun f => funext fun x => C.add_left_neg (f x)
  mul_assoc := fun f g h => funext fun x => C.mul_assoc (f x) (g x) (h x)
  one_mul := fun f => funext fun x => C.one_mul (f x)
  mul_comm := fun f g => funext fun x => C.mul_comm (f x) (g x)
  left_distrib := fun f g h => funext fun x => C.left_distrib (f x) (g x) (h x)

/-- The cosimplicial commutative ring `F(X, R)` of `R`-valued functions on a simplicial set `X`. -/
def funcCosimpCRing (X : SimpSet) (C : CRing) : CosimpCRing where
  obj := fun n => funcRing (X.obj n) C
  coface := fun n i =>
    { toFun := fun f s => f (X.face n i s)
      map_zero := rfl
      map_one := rfl
      map_add := fun _ _ => rfl
      map_neg := fun _ => rfl
      map_mul := fun _ _ => rfl }
  codegen := fun n j =>
    { toFun := fun f s => f (X.degen n j s)
      map_zero := rfl
      map_one := rfl
      map_add := fun _ _ => rfl
      map_neg := fun _ => rfl
      map_mul := fun _ _ => rfl }
  coface_coface := fun n i j hij f => funext fun s => congrArg f (X.face_face n i j hij s)
  codegen_codegen := fun n i j hij f => funext fun s => congrArg f (X.degen_degen n i j hij s)
  codegen_coface_lt := fun n i j hij f => funext fun s => congrArg f (X.face_degen_lt n i j hij s)
  codegen_coface_eq := fun n j f => funext fun s => congrArg f (X.face_degen_eq n j s)
  codegen_coface_succ := fun n j f => funext fun s => congrArg f (X.face_degen_succ n j s)
  codegen_coface_gt := fun n i j hij f => funext fun s => congrArg f (X.face_degen_gt n i j hij s)

/-- Sign multiplier `(-1)^k * x` in a commutative ring. -/
def signMul (C : CRing) (k : Nat) (x : C.R) : C.R :=
  if k % 2 = 0 then x else C.neg x

/-- Finite sum `sum_{i=0}^{m-1} f(i)` in a commutative ring. -/
def ringSum (C : CRing) : ∀ m, (Fin m → C.R) → C.R
  | 0, _ => C.zero
  | m + 1, f => C.add (ringSum C m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨m, Nat.lt_succ_self m⟩)

/-- Cochain coboundary `delta(x) = sum_{i=0}^{n+1} (-1)^i d^i(x)` of a cosimplicial ring. -/
def coboundary (A : CosimpCRing) (n : Nat) (x : (A.obj n).R) : (A.obj (n + 1)).R :=
  ringSum (A.obj (n + 1)) (n + 2) (fun i => signMul (A.obj (n + 1)) i.val ((A.coface n i).toFun x))

/-- An `n`-cocycle in a cosimplicial commutative ring. -/
def IsCocycle (A : CosimpCRing) (n : Nat) (x : (A.obj n).R) : Prop :=
  coboundary A n x = (A.obj (n + 1)).zero

/-- An `n`-coboundary in a cosimplicial commutative ring. -/
def IsCoboundary (A : CosimpCRing) : ∀ n, (A.obj n).R → Prop
  | 0, x => x = (A.obj 0).zero
  | n + 1, x => ∃ y : (A.obj n).R, coboundary A n y = x

/-- Back-padding coface operator `A^p -> A^{p+q}`: applies `d^{p+1}, d^{p+2}, ..., d^{p+q}`. -/
def padBack (A : CosimpCRing) (p : Nat) : ∀ q, (A.obj p).R → (A.obj (p + q)).R
  | 0, x => x
  | q + 1, x => (A.coface (p + q) ⟨p + q + 1, Nat.lt_succ_self _⟩).toFun (padBack A p q x)

/-- Front-padding coface operator `A^q -> A^{p+q}`: applies `d^0` `p` times. -/
def padFront (A : CosimpCRing) : ∀ p q, (A.obj q).R → (A.obj (p + q)).R
  | 0, q, y => by rw [Nat.zero_add]; exact y
  | p + 1, q, y =>
      have h : p + q + 1 = p + 1 + q := by omega
      h ▸ (A.coface (p + q) ⟨0, Nat.zero_lt_succ _⟩).toFun (padFront A p q y)

/-- Alexander-Whitney cup product `A^p x A^q -> A^{p+q}` defined purely from `CosimpCRing`. -/
def cup (A : CosimpCRing) (p q : Nat) (x : (A.obj p).R) (y : (A.obj q).R) : (A.obj (p + q)).R :=
  (A.obj (p + q)).mul (padBack A p q x) (padFront A p q y)

/-- Repeated insertion coface `(d^{j+1})^r : A^p -> A^{p+r}` used in Steenrod's cup-1 product. -/
def padGap (A : CosimpCRing) (j : Nat) : ∀ p r, j < p → (A.obj p).R → (A.obj (p + r)).R
  | _, 0, _, x => x
  | p, r + 1, hj, x =>
      (A.coface (p + r) ⟨j + 1, by omega⟩).toFun (padGap A j p r hj x)

/-- First factor `u_{j,p,q}^* : A^p -> A^{p+q-1}` in Steenrod's cup-1 product. -/
def cup1Left (A : CosimpCRing) (p q : Nat) (j : Fin p) (hq : 1 ≤ q)
    (x : (A.obj p).R) : (A.obj (p + q - 1)).R :=
  have h : p + (q - 1) = p + q - 1 := by omega
  h ▸ padGap A j.val p (q - 1) j.isLt x

/-- Second factor `v_{j,p,q}^* : A^q -> A^{p+q-1}` in Steenrod's cup-1 product. -/
def cup1Right (A : CosimpCRing) (p q : Nat) (j : Fin p) (hq : 1 ≤ q)
    (y : (A.obj q).R) : (A.obj (p + q - 1)).R :=
  have h : j.val + (q + (p - 1 - j.val)) = p + q - 1 := by omega
  h ▸ padFront A j.val (q + (p - 1 - j.val)) (padBack A q (p - 1 - j.val) y)

/-- Steenrod's cup-1 product `A^p x A^q -> A^{p+q-1}` (for `p, q >= 1`), defined purely
    from the cosimplicial commutative ring structure. -/
def cup1 (A : CosimpCRing) (p q : Nat) (hq : 1 ≤ q)
    (x : (A.obj p).R) (y : (A.obj q).R) : (A.obj (p + q - 1)).R :=
  ringSum (A.obj (p + q - 1)) p (fun j =>
    (A.obj (p + q - 1)).mul (cup1Left A p q j hq x) (cup1Right A p q j hq y))

/-- Triple Massey product relation `w in <a, b, c>` in a cosimplicial commutative ring. -/
def InMasseyTriple (A : CosimpCRing) (p q r : Nat)
    (x : (A.obj p).R) (y : (A.obj q).R) (z : (A.obj r).R)
    (w : (A.obj (p + q + r - 1)).R) : Prop :=
  ∃ (_hpq : 1 ≤ p + q) (_hqr : 1 ≤ q + r),
  IsCocycle A p x ∧ IsCocycle A q y ∧ IsCocycle A r z ∧
  ∃ (s : (A.obj (p + q - 1)).R) (t : (A.obj (q + r - 1)).R),
    (have h1 : p + q - 1 + 1 = p + q := by omega
     h1 ▸ coboundary A (p + q - 1) s = cup A p q x y) ∧
    (have h2 : q + r - 1 + 1 = q + r := by omega
     h2 ▸ coboundary A (q + r - 1) t = cup A q r y z) ∧
    (have h3 : (p + q - 1) + r = p + q + r - 1 := by omega
     have h4 : p + (q + r - 1) = p + q + r - 1 := by omega
     w = (A.obj (p + q + r - 1)).add
           (h3 ▸ cup A (p + q - 1) r s z)
           (signMul (A.obj (p + q + r - 1)) (p + 1) (h4 ▸ cup A p (q + r - 1) x t)))

/-- Group multiplication on `Z/2 x Z/2` represented as `Bool x Bool`. -/
def z2ProdMul (a b : Bool × Bool) : Bool × Bool :=
  (xor a.1 b.1, xor a.2 b.2)

/-- Face map of the nerve simplicial set `B(Z/2 x Z/2)`. -/
def nerveZ2ProdFace (n : Nat) (i : Fin (n + 2)) (s : Fin (n + 1) → Bool × Bool) :
    Fin n → Bool × Bool :=
  fun k =>
    if i.val = 0 then
      s ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    else if k.val + 1 < i.val then
      s ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    else if k.val + 1 = i.val then
      z2ProdMul (s ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (s ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
    else
      s ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

/-- Degeneracy map of the nerve simplicial set `B(Z/2 x Z/2)`. -/
def nerveZ2ProdDegen (n : Nat) (j : Fin (n + 1)) (s : Fin n → Bool × Bool) :
    Fin (n + 1) → Bool × Bool :=
  fun k =>
    if hlt : k.val < j.val then
      s ⟨k.val, by omega⟩
    else if heq : k.val = j.val then
      (false, false)
    else
      s ⟨k.val - 1, by omega⟩

/-- Main theorem for MO-510193: the cosimplicial commutative ring `F(X, R)` intrinsically
    determines the cochain dg-algebra (and triple Massey products) over any commutative ring,
    and the Steenrod `cup1` product and operation `Sq^{n-1} : H^n -> H^{2n-1}` over `F_2`,
    which is genuinely non-trivial on `B(Z/2) x B(Z/2)`. -/
theorem main :
    -- (1) Strict dg-algebra structure and naturality of coboundary, cup product, and triple Massey products
    (∀ (A : CosimpCRing) (n : Nat) (x : (A.obj n).R),
      coboundary A (n + 1) (coboundary A n x) = (A.obj (n + 2)).zero) ∧
    (∀ (A : CosimpCRing) (p q r : Nat) (x : (A.obj p).R) (y : (A.obj q).R) (z : (A.obj r).R),
      (have h : p + q + r = p + (q + r) := Nat.add_assoc p q r
       h ▸ cup A (p + q) r (cup A p q x y) z) = cup A p (q + r) x (cup A q r y z)) ∧
    (∀ (A : CosimpCRing) (p q : Nat) (x : (A.obj p).R) (y : (A.obj q).R),
      coboundary A (p + q) (cup A p q x y) =
        (A.obj (p + q + 1)).add
          (have h1 : p + 1 + q = p + q + 1 := by omega
           h1 ▸ cup A (p + 1) q (coboundary A p x) y)
          (signMul (A.obj (p + q + 1)) p (cup A p (q + 1) x (coboundary A q y)))) ∧
    (∀ (A B : CosimpCRing) (f : CosimpCRingHom A B),
      (∀ n x, (f.level (n + 1)).toFun (coboundary A n x) = coboundary B n ((f.level n).toFun x)) ∧
      (∀ p q x y, (f.level (p + q)).toFun (cup A p q x y) =
        cup B p q ((f.level p).toFun x) ((f.level q).toFun y)) ∧
      (∀ p q r x y z w, InMasseyTriple A p q r x y z w →
        InMasseyTriple B p q r ((f.level p).toFun x) ((f.level q).toFun y)
          ((f.level r).toFun z) ((f.level (p + q + r - 1)).toFun w))) ∧
    -- (2) Steenrod cup-1 Hirsch identity, well-definedness of Sq^{n-1}, and naturality in char 2
    (∀ (A : CosimpCRing), IsChar2 A →
      (∀ (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (x : (A.obj p).R) (y : (A.obj q).R),
        (have h : p + q - 1 + 1 = p + q := by omega
         h ▸ coboundary A (p + q - 1) (cup1 A p q hq x y)) =
        (A.obj (p + q)).add
          ((A.obj (p + q)).add
            (have h1 : (p + 1) + q - 1 = p + q := by omega
             h1 ▸ cup1 A (p + 1) q hq (coboundary A p x) y)
            (have h2 : p + (q + 1) - 1 = p + q := by omega
             h2 ▸ cup1 A p (q + 1) (Nat.le_trans hq (Nat.le_succ q)) x (coboundary A q y)))
          ((A.obj (p + q)).add
            (cup A p q x y)
            (have h3 : q + p = p + q := Nat.add_comm q p
             h3 ▸ cup A q p y x))) ∧
      (∀ (n : Nat) (hn : 1 ≤ n) (x y : (A.obj n).R),
        IsCocycle A n x → IsCocycle A n y →
        IsCocycle A (n + n - 1) (cup1 A n n hn x x) ∧
        (IsCoboundary A n ((A.obj n).add x ((A.obj n).neg y)) →
          IsCoboundary A (n + n - 1)
            ((A.obj (n + n - 1)).add (cup1 A n n hn x x)
              ((A.obj (n + n - 1)).neg (cup1 A n n hn y y)))))) ∧
    (∀ (A B : CosimpCRing) (f : CosimpCRingHom A B) (p q : Nat) (hq : 1 ≤ q) x y,
      (f.level (p + q - 1)).toFun (cup1 A p q hq x y) =
      cup1 B p q hq ((f.level p).toFun x) ((f.level q).toFun y)) ∧
    -- (3) Mod-2 reduction F(X, Z) -> F(X, F_2), characteristic 2 of F(X, F_2), and non-triviality of Sq^1
    (∀ (X : SimpSet),
      IsChar2 (funcCosimpCRing X F2Ring) ∧
      ∃ r : CosimpCRingHom (funcCosimpCRing X ZRing) (funcCosimpCRing X F2Ring),
        ∀ n (g : ((funcCosimpCRing X ZRing).obj n).R) (s : X.obj n),
          (r.level n).toFun g s = (Int.emod (g s) (2 : Int) != (0 : Int))) ∧
    (∃ (X : SimpSet),
      X.obj = (fun n => Fin n → Bool × Bool) ∧
      X.face ≍ nerveZ2ProdFace ∧
      X.degen ≍ nerveZ2ProdDegen ∧
      ∃ u : ((funcCosimpCRing X F2Ring).obj 2).R,
        IsCocycle (funcCosimpCRing X F2Ring) 2 u ∧
        IsCocycle (funcCosimpCRing X F2Ring) 3 (cup1 (funcCosimpCRing X F2Ring) 2 2 (Nat.le_succ 1) u u) ∧
        ¬ IsCoboundary (funcCosimpCRing X F2Ring) 3
            (cup1 (funcCosimpCRing X F2Ring) 2 2 (Nat.le_succ 1) u u)) := by
  sorry

end OMA.S_mo_510193
