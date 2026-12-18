import Mathlib.Logic.Equiv.Defs

/-!
# Nelson Natural Number Objects in Categories (`mo-71386`)

Formalizes the mathematical resolution of MathOverflow 71386
(*Nelson natural number objects in a topos (say)*):

1. **Universal Property Rigidity of Lawvere NNOs**: In any category with a
   terminal object, any two Lawvere natural number objects are uniquely
   isomorphic (so being a Lawvere NNO is a universal property up to unique
   isomorphism).
2. **Parameterized NNOs Force Total Exponentiation**: In any category with
   finite products (even without cartesian closedness or topos structure),
   a parameterized NNO automatically admits internal total addition,
   multiplication, and exponentiation morphisms satisfying the primitive
   recursive equations—blocking Nelson's predicative restriction on
   exponentiation.
3. **Non-Universality of Weak Arithmetic (`Q`) & Predicative Initial Segments**:
   Even in `Type` (where `Nat` is a standard NNO), there exists a concrete
   constructive non-standard model `M` of Robinson's `Q` (`Option Nat`) that
   admits no successor-preserving map into `Nat` (hence is not isomorphic to
   `Nat`), fails the global law `0 * x = 0`, yet contains a predicative
   initial segment `I ⊆ M` closed under `0, S, +, *` forming a commutative
   semiring.
4. **Polynomially Bounded Category (`PolyCat`) & Bounded Recursion**:
   There exists a non-degenerate finite-product category (`PolyCat` on `Nat^n`)
   with an internal arithmetic object `(N, z, s, +, *)` (`z ≠ s ∘ z`) that
   admits no internal total exponentiation morphism and hence no parameterized
   Lawvere NNO structure on `(N, z, s)`, while `PolyCat` nevertheless supports
   unique additively-bounded (predicative) recursion sufficient to define `+`
   and `*`.
-/

namespace OMA.S_mo_71386

/-! ## 1. Categories, Finite Products, and Natural Number Objects -/

/-- A small category with morphism composition in standard mathematical order `g ∘ f`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B} (f : Hom A B), comp f (id A) = f
  comp_assoc : ∀ {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)

/-- A terminal object in a small category. -/
structure TerminalObj (C : SmallCat) where
  obj : C.Obj
  bang : (A : C.Obj) → C.Hom A obj
  bang_uniq : ∀ {A : C.Obj} (f : C.Hom A obj), f = bang A

/-- A binary product `A × B` in a small category. -/
structure BinProd (C : SmallCat) (A B : C.Obj) where
  obj : C.Obj
  fst : C.Hom obj A
  snd : C.Hom obj B
  pair : {X : C.Obj} → C.Hom X A → C.Hom X B → C.Hom X obj
  fst_pair : ∀ {X : C.Obj} (f : C.Hom X A) (g : C.Hom X B),
    C.comp fst (pair f g) = f
  snd_pair : ∀ {X : C.Obj} (f : C.Hom X A) (g : C.Hom X B),
    C.comp snd (pair f g) = g
  pair_uniq : ∀ {X : C.Obj} (f : C.Hom X A) (g : C.Hom X B) (h : C.Hom X obj),
    C.comp fst h = f → C.comp snd h = g → h = pair f g

/-- A category equipped with chosen finite products (terminal object and binary products). -/
structure FinProdCat where
  C : SmallCat
  term : TerminalObj C
  prod : (A B : C.Obj) → BinProd C A B

/-- Functorial action of binary product on morphisms: `f × g : A × B → A' × B'`. -/
def prodMap (F : FinProdCat) {A A' B B' : F.C.Obj}
    (f : F.C.Hom A A') (g : F.C.Hom B B') :
    F.C.Hom (F.prod A B).obj (F.prod A' B').obj :=
  (F.prod A' B').pair
    (F.C.comp f (F.prod A B).fst)
    (F.C.comp g (F.prod A B).snd)

/-- A Lawvere natural number object in a category with a terminal object. -/
structure LawvereNNO (C : SmallCat) (T : TerminalObj C) where
  obj : C.Obj
  zero : C.Hom T.obj obj
  succ : C.Hom obj obj
  iter : ∀ {X : C.Obj}, C.Hom T.obj X → C.Hom X X → C.Hom obj X
  iter_zero : ∀ {X : C.Obj} (x0 : C.Hom T.obj X) (f : C.Hom X X),
    C.comp (iter x0 f) zero = x0
  iter_succ : ∀ {X : C.Obj} (x0 : C.Hom T.obj X) (f : C.Hom X X),
    C.comp (iter x0 f) succ = C.comp f (iter x0 f)
  iter_uniq : ∀ {X : C.Obj} (x0 : C.Hom T.obj X) (f : C.Hom X X)
    (h : C.Hom obj X),
    C.comp h zero = x0 → C.comp h succ = C.comp f h → h = iter x0 f

/-- A morphism of Lawvere NNOs preserving `zero` and `succ`. -/
structure NNOMor (C : SmallCat) (T : TerminalObj C)
    (N1 N2 : LawvereNNO C T) where
  hom : C.Hom N1.obj N2.obj
  map_zero : C.comp hom N1.zero = N2.zero
  map_succ : C.comp hom N1.succ = C.comp N2.succ hom

/-- An isomorphism of Lawvere NNOs. -/
structure NNOIso (C : SmallCat) (T : TerminalObj C)
    (N1 N2 : LawvereNNO C T) where
  toMor : NNOMor C T N1 N2
  invMor : NNOMor C T N2 N1
  inv_to : C.comp invMor.hom toMor.hom = C.id N1.obj
  to_inv : C.comp toMor.hom invMor.hom = C.id N2.obj

/-- A parameterized natural number object in a finite-product category. -/
structure ParamNNO (F : FinProdCat) where
  obj : F.C.Obj
  zero : F.C.Hom F.term.obj obj
  succ : F.C.Hom obj obj
  prec : ∀ {A X : F.C.Obj},
    F.C.Hom A X → F.C.Hom X X → F.C.Hom (F.prod A obj).obj X
  prec_zero : ∀ {A X : F.C.Obj} (g : F.C.Hom A X) (f : F.C.Hom X X),
    F.C.comp (prec g f)
      ((F.prod A obj).pair (F.C.id A) (F.C.comp zero (F.term.bang A))) = g
  prec_succ : ∀ {A X : F.C.Obj} (g : F.C.Hom A X) (f : F.C.Hom X X),
    F.C.comp (prec g f) (prodMap F (F.C.id A) succ) =
      F.C.comp f (prec g f)
  prec_uniq : ∀ {A X : F.C.Obj} (g : F.C.Hom A X) (f : F.C.Hom X X)
    (h : F.C.Hom (F.prod A obj).obj X),
    F.C.comp h
      ((F.prod A obj).pair (F.C.id A) (F.C.comp zero (F.term.bang A))) = g →
    F.C.comp h (prodMap F (F.C.id A) succ) = F.C.comp f h →
    h = prec g f

/-- Internal addition and multiplication on `(N, z, s)` in a finite-product category. -/
structure InternalArith (F : FinProdCat) (N : F.C.Obj)
    (z : F.C.Hom F.term.obj N) (s : F.C.Hom N N) where
  add : F.C.Hom (F.prod N N).obj N
  mul : F.C.Hom (F.prod N N).obj N
  add_zero : F.C.comp add
    ((F.prod N N).pair (F.C.id N) (F.C.comp z (F.term.bang N))) = F.C.id N
  add_succ : F.C.comp add (prodMap F (F.C.id N) s) = F.C.comp s add
  mul_zero : F.C.comp mul
    ((F.prod N N).pair (F.C.id N) (F.C.comp z (F.term.bang N))) =
      F.C.comp z (F.term.bang N)
  mul_succ : F.C.comp mul (prodMap F (F.C.id N) s) =
    F.C.comp add ((F.prod N N).pair mul (F.prod N N).fst)

/-- Internal total exponentiation on an internal arithmetic object `(N, z, s, +, *)`. -/
structure InternalExp (F : FinProdCat) (N : F.C.Obj)
    (z : F.C.Hom F.term.obj N) (s : F.C.Hom N N)
    (A : InternalArith F N z s) where
  exp : F.C.Hom (F.prod N N).obj N
  exp_zero : F.C.comp exp
    ((F.prod N N).pair (F.C.id N) (F.C.comp z (F.term.bang N))) =
      F.C.comp (F.C.comp s z) (F.term.bang N)
  exp_succ : F.C.comp exp (prodMap F (F.C.id N) s) =
    F.C.comp A.mul ((F.prod N N).pair exp (F.prod N N).fst)

/-! ## 2. Robinson's `Q` and Predicative Commutative Semiring Initial Segments -/

/-- A model of Robinson's weak arithmetic `Q` in `Type`. -/
structure RobinsonQModel where
  Carrier : Type
  zero : Carrier
  succ : Carrier → Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  q1 : ∀ x, succ x ≠ zero
  q2 : ∀ x y, succ x = succ y → x = y
  q3 : ∀ x, x ≠ zero → ∃ y, x = succ y
  q4 : ∀ x, add x zero = x
  q5 : ∀ x y, add x (succ y) = succ (add x y)
  q6 : ∀ x, mul x zero = zero
  q7 : ∀ x y, mul x (succ y) = add (mul x y) x

/-- A predicative cut (initial segment) inside a `RobinsonQModel` that is closed
    under `0, S, +, *` and satisfies the commutative semiring laws. -/
structure CommSemiringCut (M : RobinsonQModel) where
  mem : M.Carrier → Prop
  mem_zero : mem M.zero
  mem_succ : ∀ x, mem x → mem (M.succ x)
  mem_add : ∀ x y, mem x → mem y → mem (M.add x y)
  mem_mul : ∀ x y, mem x → mem y → mem (M.mul x y)
  add_comm : ∀ x y, mem x → mem y → M.add x y = M.add y x
  add_assoc : ∀ x y z, mem x → mem y → mem z →
    M.add (M.add x y) z = M.add x (M.add y z)
  zero_add : ∀ x, mem x → M.add M.zero x = x
  mul_comm : ∀ x y, mem x → mem y → M.mul x y = M.mul y x
  mul_assoc : ∀ x y z, mem x → mem y → mem z →
    M.mul (M.mul x y) z = M.mul x (M.mul y z)
  zero_mul : ∀ x, mem x → M.mul M.zero x = M.zero
  left_distrib : ∀ x y z, mem x → mem y → mem z →
    M.mul x (M.add y z) = M.add (M.mul x y) (M.mul x z)

/-! ## 3. The Polynomially Bounded Category `PolyCat` -/

/-- Sum of coordinates of a vector `Fin n → Nat`. -/
def vecSum {n : Nat} (v : Fin n → Nat) : Nat :=
  Fin.foldl n (fun acc i => acc + v i) 0

/-- A polynomially bounded map `Nat^m → Nat^n`. -/
structure PolyHom (m n : Nat) where
  fn : (Fin m → Nat) → (Fin n → Nat)
  polyBound : ∃ C d : Nat, ∀ v : Fin m → Nat,
    vecSum (fn v) ≤ C * (vecSum v + 1) ^ d

/-- A step function `f : Nat^m × Nat → Nat` is additively bounded when each
    step increases the accumulator by at most a polynomial in the parameter `a`. -/
def AdditiveBoundedStep (m : Nat) (f : PolyHom (m + 1) 1) : Prop :=
  ∃ C d : Nat, ∀ (a : Fin m → Nat) (y : Nat),
    f.fn (Fin.addCases a (fun _ => y)) ⟨0, Nat.zero_lt_one⟩ ≤
      y + C * (vecSum a + 1) ^ d

/-- Main theorem resolving MathOverflow 71386:
    1. Lawvere NNOs are unique up to unique isomorphism in any category with a
       terminal object.
    2. Every parameterized NNO in a finite-product category admits internal
       total addition, multiplication, and exponentiation.
    3. Robinson's `Q` admits a non-standard model `M` in `Type` with no
       successor-preserving map to `Nat` and failing `0 * x = 0`, yet containing
       a commutative semiring initial segment closed under `0, S, +, *`.
    4. There exists a non-degenerate finite-product category (`PolyCat` on
       `Nat^n`) with an internal arithmetic object `(N, z, s, +, *)` (`z ≠ s ∘ z`)
       admitting no internal total exponentiation morphism and hence no
       parameterized Lawvere NNO structure on `(N, z, s)`, while `PolyCat`
       supports unique additively-bounded (predicative) recursion. -/
theorem main :
    (∀ (C : SmallCat) (T : TerminalObj C) (N1 N2 : LawvereNNO C T),
      Nonempty (NNOIso C T N1 N2) ∧
        ∀ (f g : NNOMor C T N1 N2), f.hom = g.hom) ∧
    (∀ (F : FinProdCat) (N : ParamNNO F),
      ∃ (A : InternalArith F N.obj N.zero N.succ),
        Nonempty (InternalExp F N.obj N.zero N.succ A)) ∧
    (∃ (M : RobinsonQModel),
      (¬ ∃ f : M.Carrier → Nat, ∀ x, f (M.succ x) = f x + 1) ∧
      (∃ x : M.Carrier, M.mul M.zero x ≠ M.zero) ∧
      Nonempty (CommSemiringCut M)) ∧
    (∃ (F : FinProdCat)
       (N : F.C.Obj)
       (z : F.C.Hom F.term.obj N)
       (s : F.C.Hom N N)
       (A : InternalArith F N z s),
      z ≠ F.C.comp s z ∧
      (¬ Nonempty (InternalExp F N z s A)) ∧
      (¬ ∃ (P : ParamNNO F) (hN : P.obj = N),
        (hN ▸ P.zero) = z ∧ (hN ▸ P.succ) = s)) ∧
    (∀ (m : Nat) (g : PolyHom m 1) (f : PolyHom (m + 1) 1),
      AdditiveBoundedStep m f →
      ∃ (h : PolyHom (m + 1) 1),
        (∀ a : Fin m → Nat,
          h.fn (Fin.addCases a (fun _ => 0)) ⟨0, Nat.zero_lt_one⟩ =
            g.fn a ⟨0, Nat.zero_lt_one⟩) ∧
        (∀ (a : Fin m → Nat) (y : Nat),
          h.fn (Fin.addCases a (fun _ => y + 1)) ⟨0, Nat.zero_lt_one⟩ =
            f.fn (Fin.addCases a (fun _ =>
              h.fn (Fin.addCases a (fun _ => y)) ⟨0, Nat.zero_lt_one⟩))
              ⟨0, Nat.zero_lt_one⟩) ∧
        (∀ (h' : PolyHom (m + 1) 1),
          (∀ a : Fin m → Nat,
            h'.fn (Fin.addCases a (fun _ => 0)) ⟨0, Nat.zero_lt_one⟩ =
              g.fn a ⟨0, Nat.zero_lt_one⟩) →
          (∀ (a : Fin m → Nat) (y : Nat),
            h'.fn (Fin.addCases a (fun _ => y + 1)) ⟨0, Nat.zero_lt_one⟩ =
              f.fn (Fin.addCases a (fun _ =>
                h'.fn (Fin.addCases a (fun _ => y)) ⟨0, Nat.zero_lt_one⟩))
                ⟨0, Nat.zero_lt_one⟩) →
          h'.fn = h.fn)) := by
  sorry

end OMA.S_mo_71386
