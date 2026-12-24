import Mathlib.Logic.Equiv.Defs

/-!
# Bound Quiver of Sections: The DGA Version (MathOverflow 258339)

Formalization of the differential graded algebra (DGA) analogue of the bound quiver of
sections for a finite collection of objects `L : Fin n → C.Obj` in a dg-category `C`
over a commutative ring `R`, addressing MathOverflow question 258339:
  https://mathoverflow.net/questions/258339

Given `L = (L_0, ..., L_{n-1})` in a dg-category `C`, the endomorphism complex
`Λ = End^•_C(⨁_i L_i)` is a `ℤ`-graded DGA equipped with complete orthogonal
dg-idempotents `e_0, ..., e_{n-1}` whose Peirce corners recover `Hom^•_C(L_i, L_j)`.

We formulate:
1. The universal property of the free path DGA `PathDGA R Q` of a dg-quiver `Q` on
   `Fin n` vertices.
2. The canonical bound dg-quiver presentation `(Q(L), I(L))` of `Λ = End^•_C(⨁_i L_i)`:
   a homogeneous two-sided dg-ideal `I(L) ⊆ PathDGA R Q(L)` yielding an idempotent-
   preserving DGA isomorphism `PathDGA R Q(L) / I(L) ≅ Λ` and an induced `H^0`
   `R`-algebra isomorphism `H^0(PathDGA R Q(L) / I(L)) ≅ H^0(Λ)` recovering the
   classical bound quiver of sections algebra.
3. A negative witness showing that two 2-object dg-categories can have isomorphic
   classical `H^0` endomorphism algebras while their endomorphism DGAs admit no
   quasi-isomorphism in either direction (proving that higher-degree arrows and the
   dg-differential are strictly necessary).
4. A non-degenerate positive witness with nonzero differential, non-commutative
   multiplication, and nontrivial off-diagonal classes in both `H^0` and `H^1`.
-/

namespace OMA.S_mo_258339

/-- Commutative unital ring. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Parity of an integer (`true` for even, `false` for odd), avoiding `BEq` typeclasses. -/
def intParity : Int → Bool
  | Int.ofNat n => Nat.beq (n % 2) 0
  | Int.negSucc n => Nat.beq (n % 2) 1

/-- Koszul sign `(-1)^k` in a commutative ring `R`. -/
def signPow (R : CRing) (k : Int) : R.Carrier :=
  if intParity k then R.one else R.neg R.one

/-- Small `ℤ`-graded differential graded category over a commutative ring `R`,
    presented via total morphism spaces with homogeneous degree predicates and the
    Koszul parity involution `parity` agreeing with `(-1)^k` in degree `k`. -/
structure DGCategory (R : CRing) where
  Obj : Type
  Hom : Obj → Obj → Type
  zero : ∀ {X Y}, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  smul : ∀ {X Y}, R.Carrier → Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y} (f : Hom X Y), add zero f = f
  add_neg : ∀ {X Y} (f : Hom X Y), add f (neg f) = zero
  smul_add : ∀ {X Y} (r : R.Carrier) (f g : Hom X Y), smul r (add f g) = add (smul r f) (smul r g)
  add_smul : ∀ {X Y} (r s : R.Carrier) (f : Hom X Y), smul (R.add r s) f = add (smul r f) (smul s f)
  mul_smul : ∀ {X Y} (r s : R.Carrier) (f : Hom X Y), smul (R.mul r s) f = smul r (smul s f)
  one_smul : ∀ {X Y} (f : Hom X Y), smul R.one f = f
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  add_comp : ∀ {X Y Z} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)
  comp_smul : ∀ {X Y Z} (r : R.Carrier) (g : Hom Y Z) (f : Hom X Y),
    comp g (smul r f) = smul r (comp g f)
  smul_comp : ∀ {X Y Z} (r : R.Carrier) (g : Hom Y Z) (f : Hom X Y),
    comp (smul r g) f = smul r (comp g f)
  InDeg : ∀ {X Y}, Int → Hom X Y → Prop
  inDeg_zero : ∀ {X Y} (k : Int), InDeg k (zero (X := X) (Y := Y))
  inDeg_add : ∀ {X Y} {k : Int} {f g : Hom X Y}, InDeg k f → InDeg k g → InDeg k (add f g)
  inDeg_neg : ∀ {X Y} {k : Int} {f : Hom X Y}, InDeg k f → InDeg k (neg f)
  inDeg_smul : ∀ {X Y} {k : Int} (r : R.Carrier) {f : Hom X Y}, InDeg k f → InDeg k (smul r f)
  inDeg_id : ∀ X, InDeg 0 (id X)
  inDeg_comp : ∀ {X Y Z} {k l : Int} {g : Hom Y Z} {f : Hom X Y},
    InDeg k g → InDeg l f → InDeg (k + l) (comp g f)
  parity : ∀ {X Y}, Hom X Y → Hom X Y
  parity_add : ∀ {X Y} (f g : Hom X Y), parity (add f g) = add (parity f) (parity g)
  parity_smul : ∀ {X Y} (r : R.Carrier) (f : Hom X Y), parity (smul r f) = smul r (parity f)
  parity_parity : ∀ {X Y} (f : Hom X Y), parity (parity f) = f
  parity_id : ∀ X, parity (id X) = id X
  parity_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    parity (comp g f) = comp (parity g) (parity f)
  parity_inDeg : ∀ {X Y} {k : Int} {f : Hom X Y},
    InDeg k f → parity f = smul (signPow R k) f
  d : ∀ {X Y}, Hom X Y → Hom X Y
  d_add : ∀ {X Y} (f g : Hom X Y), d (add f g) = add (d f) (d g)
  d_smul : ∀ {X Y} (r : R.Carrier) (f : Hom X Y), d (smul r f) = smul r (d f)
  d_d : ∀ {X Y} (f : Hom X Y), d (d f) = zero
  d_id : ∀ X, d (id X) = zero
  d_inDeg : ∀ {X Y} {k : Int} {f : Hom X Y}, InDeg k f → InDeg (k + 1) (d f)
  d_parity : ∀ {X Y} (f : Hom X Y), d (parity f) = neg (parity (d f))
  d_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    d (comp g f) = add (comp (d g) f) (comp (parity g) (d f))

/-- Differential graded `R`-algebra (DGA). -/
structure DGA (R : CRing) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  mul_smul_right : ∀ r x y, mul x (smul r y) = smul r (mul x y)
  smul_mul_left : ∀ r x y, mul (smul r x) y = smul r (mul x y)
  InDeg : Int → Carrier → Prop
  inDeg_zero : ∀ k, InDeg k zero
  inDeg_add : ∀ {k x y}, InDeg k x → InDeg k y → InDeg k (add x y)
  inDeg_neg : ∀ {k x}, InDeg k x → InDeg k (neg x)
  inDeg_smul : ∀ {k} r {x}, InDeg k x → InDeg k (smul r x)
  inDeg_one : InDeg 0 one
  inDeg_mul : ∀ {k l x y}, InDeg k x → InDeg l y → InDeg (k + l) (mul x y)
  parity : Carrier → Carrier
  parity_add : ∀ x y, parity (add x y) = add (parity x) (parity y)
  parity_smul : ∀ r x, parity (smul r x) = smul r (parity x)
  parity_parity : ∀ x, parity (parity x) = x
  parity_one : parity one = one
  parity_mul : ∀ x y, parity (mul x y) = mul (parity x) (parity y)
  parity_inDeg : ∀ {k x}, InDeg k x → parity x = smul (signPow R k) x
  d : Carrier → Carrier
  d_add : ∀ x y, d (add x y) = add (d x) (d y)
  d_smul : ∀ r x, d (smul r x) = smul r (d x)
  d_d : ∀ x, d (d x) = zero
  d_one : d one = zero
  d_inDeg : ∀ {k x}, InDeg k x → InDeg (k + 1) (d x)
  d_parity : ∀ x, d (parity x) = neg (parity (d x))
  d_mul : ∀ x y, d (mul x y) = add (mul (d x) y) (mul (parity x) (d y))

/-- Morphism of DGAs over `R`. -/
structure DGAlgHom {R : CRing} (A B : DGA R) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)
  map_smul : ∀ r x, toFun (A.smul r x) = B.smul r (toFun x)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)
  map_inDeg : ∀ {k x}, A.InDeg k x → B.InDeg k (toFun x)
  map_parity : ∀ x, toFun (A.parity x) = B.parity (toFun x)
  map_d : ∀ x, toFun (A.d x) = B.d (toFun x)

/-- Isomorphism of DGAs over `R`. -/
structure DGAlgIso {R : CRing} (A B : DGA R) where
  fwd : DGAlgHom A B
  bwd : DGAlgHom B A
  bwd_fwd : ∀ x, bwd.toFun (fwd.toFun x) = x
  fwd_bwd : ∀ y, fwd.toFun (bwd.toFun y) = y

/-- Degree-`k` cocycles in a DGA. -/
def IsCocycle {R : CRing} (A : DGA R) (k : Int) (x : A.Carrier) : Prop :=
  A.InDeg k x ∧ A.d x = A.zero

/-- Degree-`k` coboundaries in a DGA. -/
def IsCoboundary {R : CRing} (A : DGA R) (k : Int) (x : A.Carrier) : Prop :=
  A.InDeg k x ∧ ∃ y, A.InDeg (k - 1) y ∧ A.d y = x

/-- Quasi-isomorphism of DGAs (induces a bijection on `H^k` for every `k : Int`). -/
def IsQuasiIso {R : CRing} {A B : DGA R} (f : DGAlgHom A B) : Prop :=
  ∀ k : Int,
    (∀ y, IsCocycle B k y →
      ∃ x, IsCocycle A k x ∧ IsCoboundary B k (B.add (f.toFun x) (B.neg y))) ∧
    (∀ x, IsCocycle A k x → IsCoboundary B k (f.toFun x) → IsCoboundary A k x)

/-- Unital `R`-algebra isomorphism between zeroth cohomologies `H^0(A)` and `H^0(B)`,
    stated directly via cocycle representatives modulo coboundaries. -/
structure H0AlgIso {R : CRing} (A B : DGA R) where
  fwd : { x : A.Carrier // IsCocycle A 0 x } → { y : B.Carrier // IsCocycle B 0 y }
  bwd : { y : B.Carrier // IsCocycle B 0 y } → { x : A.Carrier // IsCocycle A 0 x }
  fwd_resp : ∀ x₁ x₂, IsCoboundary A 0 (A.add x₁.1 (A.neg x₂.1)) →
    IsCoboundary B 0 (B.add (fwd x₁).1 (B.neg (fwd x₂).1))
  bwd_resp : ∀ y₁ y₂, IsCoboundary B 0 (B.add y₁.1 (B.neg y₂.1)) →
    IsCoboundary A 0 (A.add (bwd y₁).1 (A.neg (bwd y₂).1))
  bwd_fwd : ∀ x, IsCoboundary A 0 (A.add (bwd (fwd x)).1 (A.neg x.1))
  fwd_bwd : ∀ y, IsCoboundary B 0 (B.add (fwd (bwd y)).1 (B.neg y.1))
  map_one : IsCoboundary B 0
    (B.add (fwd ⟨A.one, A.inDeg_one, A.d_one⟩).1 (B.neg B.one))
  map_add : ∀ x₁ x₂, IsCoboundary B 0
    (B.add (fwd ⟨A.add x₁.1 x₂.1, A.inDeg_add x₁.2.1 x₂.2.1,
      by rw [A.d_add, x₁.2.2, x₂.2.2, A.zero_add]⟩).1
      (B.neg (B.add (fwd x₁).1 (fwd x₂).1)))
  map_smul : ∀ r x, IsCoboundary B 0
    (B.add (fwd ⟨A.smul r x.1, A.inDeg_smul r x.2.1,
      by rw [A.d_smul, x.2.2]
         have h0 : A.smul r A.zero = A.zero := by
           have h := A.smul_add r A.zero A.zero
           rw [A.zero_add] at h
           have h2 := congrArg (fun t => A.add t (A.neg (A.smul r A.zero))) h
           rw [A.add_neg, A.add_assoc, A.add_neg, A.add_comm _ A.zero, A.zero_add] at h2
           exact h2.symm
         exact h0⟩).1
      (B.neg (B.smul r (fwd x).1)))
  map_mul : ∀ x₁ x₂, IsCoboundary B 0
    (B.add (fwd ⟨A.mul x₁.1 x₂.1, A.inDeg_mul x₁.2.1 x₂.2.1,
      by rw [A.d_mul, x₁.2.2, x₂.2.2]
         have hz1 : ∀ u, A.mul A.zero u = A.zero := fun u => by
           have h := A.add_mul A.zero A.zero u
           rw [A.zero_add] at h
           have h2 := congrArg (fun t => A.add t (A.neg (A.mul A.zero u))) h
           rw [A.add_neg, A.add_assoc, A.add_neg, A.add_comm _ A.zero, A.zero_add] at h2
           exact h2.symm
         have hz2 : ∀ u, A.mul u A.zero = A.zero := fun u => by
           have h := A.mul_add u A.zero A.zero
           rw [A.zero_add] at h
           have h2 := congrArg (fun t => A.add t (A.neg (A.mul u A.zero))) h
           rw [A.add_neg, A.add_assoc, A.add_neg, A.add_comm _ A.zero, A.zero_add] at h2
           exact h2.symm
         rw [hz1, hz2, A.zero_add]⟩).1
      (B.neg (B.mul (fwd x₁).1 (fwd x₂).1)))

/-- Finite sum in an additive monoid indexed by `Fin n`. -/
def finSum {α : Type} (zero : α) (add : α → α → α) : ∀ {n : Nat}, (Fin n → α) → α
  | 0, _ => zero
  | n + 1, f => add (finSum zero add (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Complete system of orthogonal degree-0 dg-idempotents in a DGA `A`. -/
structure OrthDGIdempotents {R : CRing} (A : DGA R) (n : Nat) where
  e : Fin n → A.Carrier
  inDeg : ∀ i, A.InDeg 0 (e i)
  d_e : ∀ i, A.d (e i) = A.zero
  idem : ∀ i, A.mul (e i) (e i) = e i
  orth : ∀ i j, i ≠ j → A.mul (e i) (e j) = A.zero
  sum_one : finSum A.zero A.add e = A.one

/-- Differential graded quiver on `Fin n` vertices: for each pair `(i, j)` of vertices,
    a cochain complex of arrows from `i` to `j` over `R`. -/
structure DGQuiver (R : CRing) (n : Nat) where
  Arr : Fin n → Fin n → Type
  zero : ∀ {i j}, Arr i j
  add : ∀ {i j}, Arr i j → Arr i j → Arr i j
  neg : ∀ {i j}, Arr i j → Arr i j
  smul : ∀ {i j}, R.Carrier → Arr i j → Arr i j
  add_assoc : ∀ {i j} (a b c : Arr i j), add (add a b) c = add a (add b c)
  add_comm : ∀ {i j} (a b : Arr i j), add a b = add b a
  zero_add : ∀ {i j} (a : Arr i j), add zero a = a
  add_neg : ∀ {i j} (a : Arr i j), add a (neg a) = zero
  smul_add : ∀ {i j} (r : R.Carrier) (a b : Arr i j), smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ {i j} (r s : R.Carrier) (a : Arr i j), smul (R.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ {i j} (r s : R.Carrier) (a : Arr i j), smul (R.mul r s) a = smul r (smul s a)
  one_smul : ∀ {i j} (a : Arr i j), smul R.one a = a
  InDeg : ∀ {i j}, Int → Arr i j → Prop
  inDeg_zero : ∀ {i j} (k : Int), InDeg k (zero (i := i) (j := j))
  inDeg_add : ∀ {i j} {k : Int} {a b : Arr i j}, InDeg k a → InDeg k b → InDeg k (add a b)
  inDeg_neg : ∀ {i j} {k : Int} {a : Arr i j}, InDeg k a → InDeg k (neg a)
  inDeg_smul : ∀ {i j} {k : Int} (r : R.Carrier) {a : Arr i j}, InDeg k a → InDeg k (smul r a)
  parity : ∀ {i j}, Arr i j → Arr i j
  parity_add : ∀ {i j} (a b : Arr i j), parity (add a b) = add (parity a) (parity b)
  parity_smul : ∀ {i j} (r : R.Carrier) (a : Arr i j), parity (smul r a) = smul r (parity a)
  parity_parity : ∀ {i j} (a : Arr i j), parity (parity a) = a
  parity_inDeg : ∀ {i j} {k : Int} {a : Arr i j}, InDeg k a → parity a = smul (signPow R k) a
  d : ∀ {i j}, Arr i j → Arr i j
  d_add : ∀ {i j} (a b : Arr i j), d (add a b) = add (d a) (d b)
  d_smul : ∀ {i j} (r : R.Carrier) (a : Arr i j), d (smul r a) = smul r (d a)
  d_d : ∀ {i j} (a : Arr i j), d (d a) = zero
  d_inDeg : ∀ {i j} {k : Int} {a : Arr i j}, InDeg k a → InDeg (k + 1) (d a)
  d_parity : ∀ {i j} (a : Arr i j), d (parity a) = neg (parity (d a))

/-- Representation of a dg-quiver `Q` inside a DGA `A` equipped with orthogonal
    dg-idempotents `E`: sends each arrow `a : i → j` to an element of `e_j A e_i`
    preserving `R`-linearity, grading, parity, and differential. -/
structure DGQuiverRep {R : CRing} {n : Nat} (Q : DGQuiver R n) (A : DGA R)
    (E : OrthDGIdempotents A n) where
  mapArr : ∀ {i j}, Q.Arr i j → A.Carrier
  map_zero : ∀ {i j}, mapArr (Q.zero (i := i) (j := j)) = A.zero
  map_add : ∀ {i j} (a b : Q.Arr i j), mapArr (Q.add a b) = A.add (mapArr a) (mapArr b)
  map_smul : ∀ {i j} (r : R.Carrier) (a : Q.Arr i j), mapArr (Q.smul r a) = A.smul r (mapArr a)
  map_inDeg : ∀ {i j k} {a : Q.Arr i j}, Q.InDeg k a → A.InDeg k (mapArr a)
  map_parity : ∀ {i j} (a : Q.Arr i j), mapArr (Q.parity a) = A.parity (mapArr a)
  map_d : ∀ {i j} (a : Q.Arr i j), mapArr (Q.d a) = A.d (mapArr a)
  left_idem : ∀ {i j} (a : Q.Arr i j), A.mul (E.e j) (mapArr a) = mapArr a
  right_idem : ∀ {i j} (a : Q.Arr i j), A.mul (mapArr a) (E.e i) = mapArr a

/-- Homogeneous two-sided dg-ideal in a DGA `A`. -/
structure DGIdeal {R : CRing} (A : DGA R) where
  mem : A.Carrier → Prop
  zero_mem : mem A.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (A.add x y)
  neg_mem : ∀ {x}, mem x → mem (A.neg x)
  smul_mem : ∀ r {x}, mem x → mem (A.smul r x)
  mul_left_mem : ∀ x {y}, mem y → mem (A.mul x y)
  mul_right_mem : ∀ {x} y, mem x → mem (A.mul x y)
  parity_mem : ∀ {x}, mem x → mem (A.parity x)
  d_mem : ∀ {x}, mem x → mem (A.d x)

/-- Universal property characterizing the free path DGA `P` of a dg-quiver `Q`:
    `P` carries canonical orthogonal dg-idempotents `E_P` and arrow inclusion `ι`,
    such that every representation `(E, ρ)` of `Q` in any DGA `A` extends uniquely
    to a DGA homomorphism `Φ : P → A`. -/
structure IsFreePathDGA {R : CRing} {n : Nat} (Q : DGQuiver R n) (P : DGA R) where
  idems : OrthDGIdempotents P n
  incl : DGQuiverRep Q P idems
  extend : ∀ (A : DGA R) (E : OrthDGIdempotents A n), DGQuiverRep Q A E →
    DGAlgHom P A
  extend_idem : ∀ (A : DGA R) (E : OrthDGIdempotents A n) (ρ : DGQuiverRep Q A E) (i : Fin n),
    (extend A E ρ).toFun (idems.e i) = E.e i
  extend_arr : ∀ (A : DGA R) (E : OrthDGIdempotents A n) (ρ : DGQuiverRep Q A E)
      {i j : Fin n} (a : Q.Arr i j),
    (extend A E ρ).toFun (incl.mapArr a) = ρ.mapArr a
  extend_unique : ∀ (A : DGA R) (E : OrthDGIdempotents A n) (ρ : DGQuiverRep Q A E)
      (Φ : DGAlgHom P A),
    (∀ i, Φ.toFun (idems.e i) = E.e i) →
    (∀ {i j} (a : Q.Arr i j), Φ.toFun (incl.mapArr a) = ρ.mapArr a) →
    ∀ x, Φ.toFun x = (extend A E ρ).toFun x

/-- Universal property characterizing the quotient DGA `B = A / I` by a dg-ideal `I`. -/
structure IsQuotDGA {R : CRing} (A : DGA R) (I : DGIdeal A) (B : DGA R) where
  proj : DGAlgHom A B
  proj_surj : ∀ y, ∃ x, proj.toFun x = y
  proj_ker : ∀ x, proj.toFun x = B.zero ↔ I.mem x
  proj_inDeg : ∀ {k y}, B.InDeg k y → ∃ x, A.InDeg k x ∧ proj.toFun x = y

/-- Canonical dg-quiver of sections associated to a finite collection `L : Fin n → C.Obj`
    in a dg-category `C`: vertices are `Fin n` and arrows `i → j` are `C.Hom (L i) (L j)`. -/
def sectionDGQuiver {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj) :
    DGQuiver R n where
  Arr i j := C.Hom (L i) (L j)
  zero := C.zero
  add := C.add
  neg := C.neg
  smul := C.smul
  add_assoc := C.add_assoc
  add_comm := C.add_comm
  zero_add := C.zero_add
  add_neg := C.add_neg
  smul_add := C.smul_add
  add_smul := C.add_smul
  mul_smul := C.mul_smul
  one_smul := C.one_smul
  InDeg := C.InDeg
  inDeg_zero := C.inDeg_zero
  inDeg_add := C.inDeg_add
  inDeg_neg := C.inDeg_neg
  inDeg_smul := C.inDeg_smul
  parity := C.parity
  parity_add := C.parity_add
  parity_smul := C.parity_smul
  parity_parity := C.parity_parity
  parity_inDeg := C.parity_inDeg
  d := C.d
  d_add := C.d_add
  d_smul := C.d_smul
  d_d := C.d_d
  d_inDeg := C.d_inDeg
  d_parity := C.d_parity

/-- A DGA `Λ` equipped with orthogonal dg-idempotents `E` models the endomorphism DGA
    `End^•_C(⨁_i L_i)` when its Peirce corners `e_j Λ e_i` are canonically isomorphic
    as cochain complexes to `C.Hom (L i) (L j)` and multiplication corresponds to
    composition in `C`. -/
structure IsEndDGA {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj)
    (Λ : DGA R) where
  idems : OrthDGIdempotents Λ n
  entry : ∀ (i j : Fin n), Λ.Carrier → C.Hom (L i) (L j)
  embed : ∀ (i j : Fin n), C.Hom (L i) (L j) → Λ.Carrier
  entry_embed_same : ∀ i j f, entry i j (embed i j f) = f
  entry_embed_diff : ∀ i j i' j' f, (i ≠ i' ∨ j ≠ j') → entry i' j' (embed i j f) = C.zero
  ext : ∀ x y, (∀ i j, entry i j x = entry i j y) → x = y
  entry_zero : ∀ i j, entry i j Λ.zero = C.zero
  entry_add : ∀ i j x y, entry i j (Λ.add x y) = C.add (entry i j x) (entry i j y)
  entry_smul : ∀ i j r x, entry i j (Λ.smul r x) = C.smul r (entry i j x)
  entry_d : ∀ i j x, entry i j (Λ.d x) = C.d (entry i j x)
  entry_parity : ∀ i j x, entry i j (Λ.parity x) = C.parity (entry i j x)
  inDeg_iff : ∀ k x, Λ.InDeg k x ↔ ∀ i j, C.InDeg k (entry i j x)
  entry_idems_same : ∀ i, entry i i (idems.e i) = C.id (L i)
  entry_idems_diff : ∀ i p q, (p ≠ i ∨ q ≠ i) → entry p q (idems.e i) = C.zero
  embed_comp : ∀ i j k (g : C.Hom (L j) (L k)) (f : C.Hom (L i) (L j)),
    Λ.mul (embed j k g) (embed i j f) = embed i k (C.comp g f)
  embed_id : ∀ i, embed i i (C.id (L i)) = idems.e i

/-- Main theorem for MathOverflow 258339 (*Bound quiver of section -- the dga version?*):
    1. Every dg-quiver `Q` admits a free path DGA `P` satisfying `IsFreePathDGA Q P`.
    2. For every dg-category `C` over `R` and finite collection `L : Fin n → C.Obj`,
       there exist the endomorphism DGA `Λ = End^•_C(⨁_i L_i)` (satisfying `IsEndDGA C L Λ`),
       the free path DGA `P` on the canonical dg-quiver of sections `sectionDGQuiver C L`,
       a homogeneous two-sided dg-ideal `I` of relations in `P` containing all composition
       and unit relations, and its quotient DGA `QAlg = P / I`, together with an
       idempotent-preserving DGA isomorphism `QAlg ≅ Λ` and an induced `H^0` algebra
       isomorphism `H^0(QAlg) ≅ H^0(Λ)`.
    3. Negative witness: two 2-object dg-categories with isomorphic `H^0` endomorphism
       algebras whose endomorphism DGAs admit no quasi-isomorphism in either direction.
    4. Non-degenerate positive witness: a 2-object dg-category whose endomorphism DGA
       has nonzero differential, non-commutative multiplication, and nontrivial
       off-diagonal classes in both `H^0` and `H^1`. -/
theorem main :
    (∀ (R : CRing) (n : Nat) (Q : DGQuiver R n),
      ∃ (P : DGA R), Nonempty (IsFreePathDGA Q P)) ∧
    (∀ (R : CRing) (C : DGCategory R) (n : Nat) (L : Fin n → C.Obj),
      ∃ (Λ : DGA R) (hΛ : IsEndDGA C L Λ)
        (P : DGA R) (hP : IsFreePathDGA (sectionDGQuiver C L) P)
        (I : DGIdeal P) (QAlg : DGA R) (hQ : IsQuotDGA P I QAlg)
        (iso : DGAlgIso QAlg Λ),
        (∀ i j k (g : C.Hom (L j) (L k)) (f : C.Hom (L i) (L j)),
          I.mem (P.add (P.mul (hP.incl.mapArr g) (hP.incl.mapArr f))
            (P.neg (hP.incl.mapArr (C.comp g f))))) ∧
        (∀ i, I.mem (P.add (hP.incl.mapArr (C.id (L i))) (P.neg (hP.idems.e i)))) ∧
        (∀ i, iso.fwd.toFun (hQ.proj.toFun (hP.idems.e i)) = hΛ.idems.e i) ∧
        Nonempty (H0AlgIso QAlg Λ)) ∧
    (∃ (R : CRing) (C₁ C₂ : DGCategory R) (L₁ : Fin 2 → C₁.Obj) (L₂ : Fin 2 → C₂.Obj)
       (Λ₁ Λ₂ : DGA R),
      Nonempty (IsEndDGA C₁ L₁ Λ₁) ∧
      Nonempty (IsEndDGA C₂ L₂ Λ₂) ∧
      Nonempty (H0AlgIso Λ₁ Λ₂) ∧
      (∀ f : DGAlgHom Λ₁ Λ₂, ¬ IsQuasiIso f) ∧
      (∀ g : DGAlgHom Λ₂ Λ₁, ¬ IsQuasiIso g)) ∧
    (∃ (R : CRing) (C : DGCategory R) (L : Fin 2 → C.Obj) (Λ : DGA R) (hΛ : IsEndDGA C L Λ),
      (∃ x, Λ.InDeg 0 x ∧ Λ.d x ≠ Λ.zero) ∧
      (∃ x y, Λ.InDeg 0 x ∧ Λ.InDeg 0 y ∧ Λ.mul x y ≠ Λ.mul y x) ∧
      (∃ x, IsCocycle Λ 0 x ∧ ¬ IsCoboundary Λ 0 x ∧
        Λ.mul (hΛ.idems.e ⟨1, Nat.lt_succ_self 1⟩)
          (Λ.mul x (hΛ.idems.e ⟨0, Nat.zero_lt_succ 1⟩)) = x) ∧
      (∃ x, IsCocycle Λ 1 x ∧ ¬ IsCoboundary Λ 1 x ∧
        Λ.mul (hΛ.idems.e ⟨1, Nat.lt_succ_self 1⟩)
          (Λ.mul x (hΛ.idems.e ⟨0, Nat.zero_lt_succ 1⟩)) = x)) := by
  sorry

end OMA.S_mo_258339
