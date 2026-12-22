import Mathlib.Init

/-!
# Quantum Drinfeld-Sokolov Reduction of a Whittaker Module (mo-61977)

First-principles formalization of finite quantum Drinfeld-Sokolov (Kostant-Skryabin)
reduction of Whittaker modules for Lie algebras and the principal sl_2 embedding:

1. General Lie-Algebraic qDS / Whittaker Functor: For any Lie algebra g over a commutative
   ring R, Lie subalgebra m subset g, and Lie character chi : m -> R (vanishing on [m, m]),
   the finite qDS reduction Wh_chi(M) = {v in M | forall x in m, x . v = chi(x) v} is an
   R-submodule of M, functorial in g-module homomorphisms, and preserved by all g-endomorphisms
   (inducing the W-algebra / central operator action). Over an integral domain on a torsion-free
   module, no nonzero vector in Wh_chi(M) can be x-nilpotent when chi(x) != 0 (so finite-dimensional
   or highest-weight modules vanish under non-degenerate qDS), and Wh_chi(M) cap Wh_eta(M) = {0}
   whenever chi != eta.
2. Principal sl_2 Lie Algebra & Casimir Centrality: Construct sl_2(R) = R x R x R from first
   principles, verify the Lie algebra axioms and sl_2-triple relations, and prove that for any
   sl_2(R)-module M the Casimir operator Omega = 4 f e + h^2 + 2 h equals 4 e f + h^2 - 2 h,
   commutes with all of sl_2(R), and preserves Wh_chi(M).
3. Exact Kostant-Skryabin Reduction of Standard sl_2 Whittaker Modules M_{chi, omega}: Over any
   characteristic-0 integral domain R with 4 chi invertible, construct the infinite-dimensional
   Whittaker module M_{chi, omega} on the polynomial algebra R[x] (via Horner shift), prove it is
   a genuine sl_2(R)-module with Casimir eigenvalue omega, and prove:
   - Matching character: p in Wh_chi(M_{chi, omega}) <-> p is a constant polynomial (1-dimensional
     qDS reduction, on which the W-algebra generator Omega acts by the scalar omega);
   - Mismatched character: for every eta != chi, Wh_eta(M_{chi, omega}) = {0}.
-/

namespace OMA.S_mo_61977

/-- Commutative ring axioms on a carrier R without custom structures. -/
def IsCommRing (R : Type) (z o : R) (add : R → R → R) (neg : R → R) (mul : R → R → R) : Prop :=
  (∀ x y z0, add (add x y) z0 = add x (add y z0)) ∧
  (∀ x y, add x y = add y x) ∧
  (∀ x, add z x = x) ∧
  (∀ x, add (neg x) x = z) ∧
  (∀ x y z0, mul (mul x y) z0 = mul x (mul y z0)) ∧
  (∀ x y, mul x y = mul y x) ∧
  (∀ x, mul o x = x) ∧
  (∀ x y z0, mul x (add y z0) = add (mul x y) (mul x z0))

/-- Integral domain axioms: commutative ring with 1 != 0 and no zero divisors. -/
def IsIntegralDomain (R : Type) (z o : R) (add : R → R → R) (neg : R → R) (mul : R → R → R) :
    Prop :=
  IsCommRing R z o add neg mul ∧ o ≠ z ∧ ∀ x y, mul x y = z → x = z ∨ y = z

/-- Natural number multiple in an additive monoid. -/
def natMul {A : Type} (z : A) (add : A → A → A) : Nat → A → A
  | 0, _ => z
  | n + 1, x => add (natMul z add n x) x

/-- Power of a ring element. -/
def rpow {R : Type} (o : R) (mul : R → R → R) (x : R) : Nat → R
  | 0 => o
  | n + 1 => mul (rpow o mul x n) x

/-- n-fold iteration of an operator. -/
def iterOp {A : Type} (f : A → A) : Nat → A → A
  | 0, v => v
  | n + 1, v => f (iterOp f n v)

/-- Left R-module axioms on a carrier V. -/
def IsRModule (R : Type) (o : R) (addR mulR : R → R → R)
    (V : Type) (zV : V) (addV : V → V → V) (negV : V → V) (smul : R → V → V) : Prop :=
  (∀ u v w, addV (addV u v) w = addV u (addV v w)) ∧
  (∀ u v, addV u v = addV v u) ∧
  (∀ u, addV zV u = u) ∧
  (∀ u, addV (negV u) u = zV) ∧
  (∀ a u v, smul a (addV u v) = addV (smul a u) (smul a v)) ∧
  (∀ a b u, smul (addR a b) u = addV (smul a u) (smul b u)) ∧
  (∀ a b u, smul (mulR a b) u = smul a (smul b u)) ∧
  (∀ u, smul o u = u)

/-- R-linear map between R-modules. -/
def IsRLinear {R V W : Type} (addV : V → V → V) (smulV : R → V → V)
    (addW : W → W → W) (smulW : R → W → W) (f : V → W) : Prop :=
  (∀ u v, f (addV u v) = addW (f u) (f v)) ∧
  (∀ a u, f (smulV a u) = smulW a (f u))

/-- Lie algebra axioms over R. -/
def IsLieAlgebra (R : Type) (o : R) (addR mulR : R → R → R)
    (g : Type) (zg : g) (addg : g → g → g) (negg : g → g) (smulg : R → g → g)
    (br : g → g → g) : Prop :=
  IsRModule R o addR mulR g zg addg negg smulg ∧
  (∀ x y w, br (addg x y) w = addg (br x w) (br y w)) ∧
  (∀ a x y, br (smulg a x) y = smulg a (br x y)) ∧
  (∀ x y w, br x (addg y w) = addg (br x y) (br x w)) ∧
  (∀ a x y, br x (smulg a y) = smulg a (br x y)) ∧
  (∀ x, br x x = zg) ∧
  (∀ x y w, addg (br x (br y w)) (addg (br y (br w x)) (br w (br x y))) = zg)

/-- Lie algebra module (representation) over R. -/
def IsLieModule {R g M : Type} (o : R) (addR mulR : R → R → R)
    (addg : g → g → g) (smulg : R → g → g) (br : g → g → g)
    (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
    (act : g → M → M) : Prop :=
  IsRModule R o addR mulR M zM addM negM smulM ∧
  (∀ x y v, act (addg x y) v = addM (act x v) (act y v)) ∧
  (∀ a x v, act (smulg a x) v = smulM a (act x v)) ∧
  (∀ x u v, act x (addM u v) = addM (act x u) (act x v)) ∧
  (∀ a x v, act x (smulM a v) = smulM a (act x v)) ∧
  (∀ x y v, act (br x y) v = addM (act x (act y v)) (negM (act y (act x v))))

/-- Homomorphism of Lie algebra modules. -/
def IsLieModuleHom {R g M N : Type}
    (addM : M → M → M) (smulM : R → M → M) (actM : g → M → M)
    (addN : N → N → N) (smulN : R → N → N) (actN : g → N → N)
    (phi : M → N) : Prop :=
  IsRLinear addM smulM addN smulN phi ∧
  (∀ x v, phi (actM x v) = actN x (phi v))

/-- Lie character on a subalgebra predicate m subset g: R-linear on m and vanishing on [m, m]. -/
def IsLieChar {R g : Type} (z : R) (addR mulR : R → R → R)
    (addg : g → g → g) (smulg : R → g → g) (br : g → g → g)
    (m : g → Prop) (chi : g → R) : Prop :=
  (∀ x y, m x → m y → chi (addg x y) = addR (chi x) (chi y)) ∧
  (∀ a x, m x → chi (smulg a x) = mulR a (chi x)) ∧
  (∀ x y, m x → m y → chi (br x y) = z)

/-- Finite quantum Drinfeld-Sokolov / Whittaker vector predicate Wh_chi(M). -/
def IsWhittakerVec {R g M : Type} (smulM : R → M → M) (act : g → M → M)
    (m : g → Prop) (chi : g → R) (v : M) : Prop :=
  ∀ x, m x → act x v = smulM (chi x) v

/-- Carrier of the 3-dimensional Lie algebra sl_2(R) with basis (e, h, f). -/
def Sl2 (R : Type) : Type := R × R × R

def sl2Zero {R : Type} (z : R) : Sl2 R := (z, z, z)

def sl2Add {R : Type} (add : R → R → R) (x y : Sl2 R) : Sl2 R :=
  (add x.1 y.1, add x.2.1 y.2.1, add x.2.2 y.2.2)

def sl2Neg {R : Type} (neg : R → R) (x : Sl2 R) : Sl2 R :=
  (neg x.1, neg x.2.1, neg x.2.2)

def sl2Smul {R : Type} (mul : R → R → R) (a : R) (x : Sl2 R) : Sl2 R :=
  (mul a x.1, mul a x.2.1, mul a x.2.2)

def sl2E {R : Type} (z o : R) : Sl2 R := (o, z, z)
def sl2H {R : Type} (z o : R) : Sl2 R := (z, o, z)
def sl2F {R : Type} (z o : R) : Sl2 R := (z, z, o)

/-- Standard Lie bracket on sl_2(R): [h, e] = 2e, [h, f] = -2f, [e, f] = h. -/
def sl2Bracket {R : Type} (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (x y : Sl2 R) : Sl2 R :=
  let two (t : R) : R := add t t
  (two (add (mul x.2.1 y.1) (neg (mul x.1 y.2.1))),
   add (mul x.1 y.2.2) (neg (mul x.2.2 y.1)),
   two (add (mul x.2.2 y.2.1) (neg (mul x.2.1 y.2.2))))

/-- sl_2 Casimir operator Omega = 4 f e + h^2 + 2 h. -/
def sl2Casimir {R M : Type} (z o : R) (addM : M → M → M)
    (act : Sl2 R → M → M) (v : M) : M :=
  let e := sl2E z o
  let h := sl2H z o
  let f := sl2F z o
  let fe := act f (act e v)
  let fe2 := addM fe fe
  addM (addM fe2 fe2) (addM (act h (act h v)) (addM (act h v) (act h v)))

/-- Alternative sl_2 Casimir operator Omega' = 4 e f + h^2 - 2 h. -/
def sl2CasimirAlt {R M : Type} (z o : R) (addM : M → M → M) (negM : M → M)
    (act : Sl2 R → M → M) (v : M) : M :=
  let e := sl2E z o
  let h := sl2H z o
  let f := sl2F z o
  let ef := act e (act f v)
  let ef2 := addM ef ef
  addM (addM ef2 ef2) (addM (act h (act h v)) (negM (addM (act h v) (act h v))))

/-- Polynomials over R represented as lists of coefficients modulo trailing zeros. -/
def polyCoeff {R : Type} (z : R) : List R → Nat → R
  | [], _ => z
  | a :: _, 0 => a
  | _ :: p, n + 1 => polyCoeff z p n

def PolyRel {R : Type} (z : R) (p q : List R) : Prop :=
  ∀ n, polyCoeff z p n = polyCoeff z q n

def Poly (R : Type) (z : R) : Type := Quot (PolyRel z)

def polyAddList {R : Type} (add : R → R → R) : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => add a b :: polyAddList add p q

def polyNegList {R : Type} (neg : R → R) : List R → List R
  | [] => []
  | a :: p => neg a :: polyNegList neg p

def polySmulList {R : Type} (mul : R → R → R) (c : R) : List R → List R
  | [] => []
  | a :: p => mul c a :: polySmulList mul c p

/-- Horner shift p(x) -> p(x + t) on coefficient lists. -/
def polyShiftList {R : Type} (z : R) (add mul : R → R → R) (t : R) : List R → List R
  | [] => []
  | a :: p =>
    let q := polyShiftList z add mul t p
    polyAddList add [a] (polyAddList add (polySmulList mul t q) (z :: q))

/-- Action of (e, h, f) on a polynomial list for the Kostant Whittaker module M_{chi, omega}. -/
def whitEList {R : Type} (z : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (o chi : R) (p : List R) : List R :=
  let negTwo := neg (add o o)
  polySmulList mul chi (polyShiftList z add mul negTwo p)

def whitHList {R : Type} (z : R) (p : List R) : List R := z :: p

def whitFList {R : Type} (z o : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (omega inv4chi : R) (p : List R) : List R :=
  let two := add o o
  let q := polyShiftList z add mul two p
  let xq := z :: q
  let x2q := z :: z :: q
  let num := polyAddList add (polySmulList mul omega q)
               (polyNegList neg (polyAddList add x2q (polySmulList mul two xq)))
  polySmulList mul inv4chi num

/-- Full sl_2(R)-action on polynomial lists for M_{chi, omega}. -/
def whitActList {R : Type} (z o : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (chi omega inv4chi : R) (x : Sl2 R) (p : List R) : List R :=
  polyAddList add
    (polySmulList mul x.1 (whitEList z add neg mul o chi p))
    (polyAddList add
      (polySmulList mul x.2.1 (whitHList z p))
      (polySmulList mul x.2.2 (whitFList z o add neg mul omega inv4chi p)))

theorem main :
    /- Part 1: General Lie-Algebraic Quantum Drinfeld-Sokolov / Whittaker Reduction -/
    (∀ (R g M : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
       (addg : g → g → g) (smulg : R → g → g) (br : g → g → g)
       (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
       (act : g → M → M) (m : g → Prop) (chi : g → R),
       IsCommRing R z o addR negR mulR →
       IsLieModule o addR mulR addg smulg br zM addM negM smulM act →
       IsWhittakerVec smulM act m chi zM ∧
       (∀ u v, IsWhittakerVec smulM act m chi u → IsWhittakerVec smulM act m chi v →
               IsWhittakerVec smulM act m chi (addM u v)) ∧
       (∀ a u, IsWhittakerVec smulM act m chi u →
               IsWhittakerVec smulM act m chi (smulM a u)) ∧
       (∀ (N : Type) (addN : N → N → N) (smulN : R → N → N) (actN : g → N → N) (phi : M → N),
          IsLieModuleHom addM smulM act addN smulN actN phi →
          ∀ v, IsWhittakerVec smulM act m chi v → IsWhittakerVec smulN actN m chi (phi v)) ∧
       (∀ (C : M → M), IsLieModuleHom addM smulM act addM smulM act C →
          ∀ v, IsWhittakerVec smulM act m chi v → IsWhittakerVec smulM act m chi (C v)) ∧
       (∀ (v : M), IsWhittakerVec smulM act m chi v →
          ∀ (x : g), m x → ∀ (n : Nat), iterOp (act x) n v = smulM (rpow o mulR (chi x) n) v) ∧
       (IsIntegralDomain R z o addR negR mulR →
        (∀ (c : R) (w : M), smulM c w = zM → c = z ∨ w = zM) →
        (∀ (v : M) (x : g) (n : Nat),
           m x → chi x ≠ z → IsWhittakerVec smulM act m chi v →
           iterOp (act x) n v = zM → v = zM) ∧
        (∀ (eta : g → R) (x : g) (v : M),
           m x → chi x ≠ eta x →
           IsWhittakerVec smulM act m chi v →
           IsWhittakerVec smulM act m eta v → v = zM))) ∧
    /- Part 2: First-Principles sl_2(R) Lie Algebra and Casimir Centrality on qDS -/
    (∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R),
       IsCommRing R z o addR negR mulR →
       IsLieAlgebra R o addR mulR (Sl2 R)
         (sl2Zero z) (sl2Add addR) (sl2Neg negR) (sl2Smul mulR) (sl2Bracket addR negR mulR) ∧
       sl2Bracket addR negR mulR (sl2H z o) (sl2E z o) =
         sl2Add addR (sl2E z o) (sl2E z o) ∧
       sl2Bracket addR negR mulR (sl2H z o) (sl2F z o) =
         sl2Neg negR (sl2Add addR (sl2F z o) (sl2F z o)) ∧
       sl2Bracket addR negR mulR (sl2E z o) (sl2F z o) = sl2H z o ∧
       (∀ (M : Type) (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
          (act : Sl2 R → M → M),
          IsLieModule o addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
            zM addM negM smulM act →
          (∀ v, sl2Casimir z o addM act v = sl2CasimirAlt z o addM negM act v) ∧
          IsLieModuleHom addM smulM act addM smulM act (sl2Casimir z o addM act) ∧
          (∀ (m : Sl2 R → Prop) (chi : Sl2 R → R) (v : M),
            IsWhittakerVec smulM act m chi v →
            IsWhittakerVec smulM act m chi (sl2Casimir z o addM act v)))) ∧
    /- Part 3: Exact Kostant-Skryabin qDS Reduction of Standard sl_2 Whittaker Modules M_{chi, omega} -/
    (∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
       (chi omega inv4chi : R),
       IsIntegralDomain R z o addR negR mulR →
       (∀ n : Nat, 0 < n → natMul z addR n o ≠ z) →
       mulR (addR (addR o o) (addR o o)) (mulR chi inv4chi) = o →
       ∃ (zP : Poly R z) (addP : Poly R z → Poly R z → Poly R z) (negP : Poly R z → Poly R z)
         (smulP : R → Poly R z → Poly R z) (actP : Sl2 R → Poly R z → Poly R z),
         (zP = Quot.mk (PolyRel z) []) ∧
         (∀ p q, addP (Quot.mk (PolyRel z) p) (Quot.mk (PolyRel z) q) =
                 Quot.mk (PolyRel z) (polyAddList addR p q)) ∧
         (∀ a p, smulP a (Quot.mk (PolyRel z) p) =
                 Quot.mk (PolyRel z) (polySmulList mulR a p)) ∧
         (∀ x p, actP x (Quot.mk (PolyRel z) p) =
                 Quot.mk (PolyRel z) (whitActList z o addR negR mulR chi omega inv4chi x p)) ∧
         IsLieModule o addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
           zP addP negP smulP actP ∧
         (∀ p, sl2Casimir z o addP actP p = smulP omega p) ∧
         (∀ (chiMap : Sl2 R → R),
            chiMap (sl2E z o) = chi →
            IsLieChar z addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
              (fun x => x.2.1 = z ∧ x.2.2 = z) chiMap →
            (∀ p, IsWhittakerVec smulP actP (fun x => x.2.1 = z ∧ x.2.2 = z) chiMap p ↔
                  ∃ a : R, p = Quot.mk (PolyRel z) [a])) ∧
         (∀ (etaMap : Sl2 R → R),
            etaMap (sl2E z o) ≠ chi →
            IsLieChar z addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
              (fun x => x.2.1 = z ∧ x.2.2 = z) etaMap →
            (∀ p, IsWhittakerVec smulP actP (fun x => x.2.1 = z ∧ x.2.2 = z) etaMap p →
                  p = zP))) := by
  sorry

end OMA.S_mo_61977
