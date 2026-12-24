import Mathlib.Init

namespace OMA.S_mo_313069

/-!
# Universal Enveloping Algebra of an $L_\infty$ Algebra (Lada–Markl)

This file formalizes the mathematical structure underlying the Lada–Markl
universal enveloping $A(m)$-algebra $\mathcal{U}_L(L)$ of an $L(m)$-algebra $L$,
its monoidal box product $A \Box B$, and the precise relationship between the
resulting coalgebra structure $\Delta : \mathcal{U}_L(L) \to \mathcal{U}_L(L) \Box \mathcal{U}_L(L)$
in $(\mathcal{A}(m), \Box, 1)$ and $A_\infty$-coalgebra / $A_\infty$-bialgebra
structures on the underlying space:

1. **Symmetrization Functor $(-)_L : \mathcal{A}(3) \to \mathcal{L}(3)$**:
   For any minimal $A(3)$-algebra $(A, \mu_2, \mu_3)$ over a commutative ring $R$,
   antisymmetrizing $\mu_2$ and $\mu_3$ yields an $L(3)$-algebra $A_L$ satisfying
   alternativity, the Jacobi identity, and the arity-4 homotopy-Jacobi identity,
   functorially on morphisms.
2. **Coalgebra & Automatic Compatibility in $(\mathcal{A}(3), \Box, 0)$**:
   For any universal enveloping $A(3)$-algebra $(U, \eta)$ of an $L(3)$-algebra $L$
   and any Lada–Markl box product $(P, i_1, i_2)$ of $U$ with itself, there exists
   a unique $A(3)$-morphism $\Delta : U \to P$ with
   $\Delta(\eta(x)) = i_1(\eta(x)) + i_2(\eta(x))$. Hence $\Delta$ is automatically
   strictly compatible with $(\mu_2, \mu_3)$, strictly cocommutative, strictly
   counital, and (for any triple box product $P_3$) strictly coassociative.
3. **Obstruction at $m \ge 3$ ($A \Box B \not\cong A \otimes B$)**:
   Unlike the associative case $m = 2$, the mixed Lada–Markl relations $S_{AB}$
   only annihilate the antisymmetrized mixed brackets in $P_L$, not individual
   mixed ternary operations. For the rank-1 trivial $A(3)$-algebra
   $T = \mathbb{Z}_{\mathrm{triv}}$ ($\mu_2 = 0, \mu_3 = 0$) and any box product
   $(P, i_1, i_2)$ of $T$ with itself, the five elements
   $i_1(1), i_2(1), \mu_3^P(i_1(1), i_1(1), i_2(1)), \mu_3^P(i_1(1), i_2(1), i_1(1)), \mu_3^P(i_2(1), i_1(1), i_1(1))$
   are $\mathbb{Z}$-linearly independent in $P$. Consequently $T \Box T$ admits no
   $\mathbb{Z}$-linear injection into $\mathbb{Z}^4$ (nor into $T \otimes_{\mathbb{Z}} T \cong \mathbb{Z}$),
   so a coalgebra in $(\mathcal{A}(3), \Box, 0)$ is not equivalent to an
   $A_\infty$-coalgebra $\{\omega^i : U \to U^{\otimes i}\}$ on the underlying module.
4. **Positive Contrast at $m = 2$**:
   In the classical associative case $m = 2$, the universal enveloping algebra
   $\mathbb{Z}[t]$ of the rank-1 abelian Lie algebra carries a strict coassociative,
   cocommutative, counital coalgebra $\Delta : \mathbb{Z}[t] \to \mathbb{Z}[t] \otimes_{\mathbb{Z}} \mathbb{Z}[t]$
   that is strictly compatible with multiplication (a strict $A_\infty$-bialgebra).
-/

/-- Commutative unital ring structure from first principles. -/
structure CommRingData (R : Type) where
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

/-- The commutative ring of integers. -/
abbrev ringInt : CommRingData Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- Module over a commutative ring `R`. -/
structure RModule {R : Type} (cR : CommRingData R) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (cR.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (cR.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul cR.one x = x

/-- Subtraction in an `RModule`. -/
def RModule.sub {R : Type} {cR : CommRingData R} (M : RModule cR)
    (x y : M.Carrier) : M.Carrier :=
  M.add x (M.neg y)

/-- An $R$-linear map between modules. -/
structure RLinearMap {R : Type} {cR : CommRingData R} (M N : RModule cR) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Minimal $A(3)$-algebra over `R`: an associative binary product `mu2` and a
trilinear ternary operation `mu3` satisfying the arity-4 Stasheff identity. -/
structure A3Alg {R : Type} (cR : CommRingData R) where
  mod : RModule cR
  mu2 : mod.Carrier → mod.Carrier → mod.Carrier
  mu3 : mod.Carrier → mod.Carrier → mod.Carrier → mod.Carrier
  mu2_add_left : ∀ x y z, mu2 (mod.add x y) z = mod.add (mu2 x z) (mu2 y z)
  mu2_add_right : ∀ x y z, mu2 x (mod.add y z) = mod.add (mu2 x y) (mu2 x z)
  mu2_smul_left : ∀ r x y, mu2 (mod.smul r x) y = mod.smul r (mu2 x y)
  mu2_smul_right : ∀ r x y, mu2 x (mod.smul r y) = mod.smul r (mu2 x y)
  mu3_add_1 : ∀ x y z w, mu3 (mod.add x y) z w = mod.add (mu3 x z w) (mu3 y z w)
  mu3_add_2 : ∀ x y z w, mu3 x (mod.add y z) w = mod.add (mu3 x y w) (mu3 x z w)
  mu3_add_3 : ∀ x y z w, mu3 x y (mod.add z w) = mod.add (mu3 x y z) (mu3 x y w)
  mu3_smul_1 : ∀ r x y z, mu3 (mod.smul r x) y z = mod.smul r (mu3 x y z)
  mu3_smul_2 : ∀ r x y z, mu3 x (mod.smul r y) z = mod.smul r (mu3 x y z)
  mu3_smul_3 : ∀ r x y z, mu3 x y (mod.smul r z) = mod.smul r (mu3 x y z)
  mu2_assoc : ∀ x y z, mu2 (mu2 x y) z = mu2 x (mu2 y z)
  stasheff4 : ∀ a b c d,
    mod.add
      (mod.add
        (mod.add
          (mod.sub (mu2 (mu3 a b c) d) (mu3 (mu2 a b) c d))
          (mu3 a (mu2 b c) d))
        (mod.neg (mu3 a b (mu2 c d))))
      (mu2 a (mu3 b c d)) = mod.zero

/-- Strict morphism of $A(3)$-algebras. -/
structure A3Hom {R : Type} {cR : CommRingData R} (A B : A3Alg cR) where
  toLinear : RLinearMap A.mod B.mod
  map_mu2 : ∀ x y, toLinear.toFun (A.mu2 x y) = B.mu2 (toLinear.toFun x) (toLinear.toFun y)
  map_mu3 : ∀ x y z,
    toLinear.toFun (A.mu3 x y z) =
      B.mu3 (toLinear.toFun x) (toLinear.toFun y) (toLinear.toFun z)

/-- Identity morphism of $A(3)$-algebras. -/
def A3Hom.id {R : Type} {cR : CommRingData R} (A : A3Alg cR) : A3Hom A A where
  toLinear := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  map_mu2 := fun _ _ => rfl
  map_mu3 := fun _ _ _ => rfl

/-- Composition of $A(3)$-algebra morphisms. -/
def A3Hom.comp {R : Type} {cR : CommRingData R} {A B C : A3Alg cR}
    (g : A3Hom B C) (f : A3Hom A B) : A3Hom A C where
  toLinear :=
    { toFun := fun x => g.toLinear.toFun (f.toLinear.toFun x)
      map_add := fun x y => by rw [f.toLinear.map_add, g.toLinear.map_add]
      map_smul := fun r x => by rw [f.toLinear.map_smul, g.toLinear.map_smul] }
  map_mu2 := fun x y => by dsimp only; rw [f.map_mu2, g.map_mu2]
  map_mu3 := fun x y z => by dsimp only; rw [f.map_mu3, g.map_mu3]

/-- Predicate asserting that `(l2, l3)` defines a minimal $L(3)$-algebra structure
($3$-term $L_\infty$-algebra with $l_1 = 0$) on an `RModule`. -/
def IsL3Structure {R : Type} {cR : CommRingData R} (M : RModule cR)
    (l2 : M.Carrier → M.Carrier → M.Carrier)
    (l3 : M.Carrier → M.Carrier → M.Carrier → M.Carrier) : Prop :=
  (∀ x y z, l2 (M.add x y) z = M.add (l2 x z) (l2 y z)) ∧
  (∀ x y z, l2 x (M.add y z) = M.add (l2 x y) (l2 x z)) ∧
  (∀ r x y, l2 (M.smul r x) y = M.smul r (l2 x y)) ∧
  (∀ r x y, l2 x (M.smul r y) = M.smul r (l2 x y)) ∧
  (∀ x, l2 x x = M.zero) ∧
  (∀ x y z, M.add (M.add (l2 (l2 x y) z) (l2 (l2 y z) x)) (l2 (l2 z x) y) = M.zero) ∧
  (∀ x y z w, l3 (M.add x y) z w = M.add (l3 x z w) (l3 y z w)) ∧
  (∀ x y z w, l3 x (M.add y z) w = M.add (l3 x y w) (l3 x z w)) ∧
  (∀ x y z w, l3 x y (M.add z w) = M.add (l3 x y z) (l3 x y w)) ∧
  (∀ r x y z, l3 (M.smul r x) y z = M.smul r (l3 x y z)) ∧
  (∀ r x y z, l3 x (M.smul r y) z = M.smul r (l3 x y z)) ∧
  (∀ r x y z, l3 x y (M.smul r z) = M.smul r (l3 x y z)) ∧
  (∀ x y, l3 x x y = M.zero) ∧
  (∀ x y, l3 x y y = M.zero) ∧
  (∀ a b c d,
    M.sub
      (M.add
        (M.add
          (M.sub (l2 (l3 a b c) d) (l2 (l3 a b d) c))
          (l2 (l3 a c d) b))
        (M.neg (l2 (l3 b c d) a)))
      (M.add
        (M.add
          (M.add
            (M.add
              (M.sub (l3 (l2 a b) c d) (l3 (l2 a c) b d))
              (l3 (l2 a d) b c))
            (l3 (l2 b c) a d))
          (M.neg (l3 (l2 b d) a c)))
        (l3 (l2 c d) a b)) = M.zero)

/-- Minimal $L(3)$-algebra ($3$-term $L_\infty$-algebra with $l_1 = 0$) over `R`. -/
structure L3Alg {R : Type} (cR : CommRingData R) where
  mod : RModule cR
  l2 : mod.Carrier → mod.Carrier → mod.Carrier
  l3 : mod.Carrier → mod.Carrier → mod.Carrier → mod.Carrier
  isL3 : IsL3Structure mod l2 l3

/-- Symmetrized binary bracket $l_2(x, y) = \mu_2(x, y) - \mu_2(y, x)$ on an $A(3)$-algebra. -/
def symL2 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y : A.mod.Carrier) : A.mod.Carrier :=
  A.mod.sub (A.mu2 x y) (A.mu2 y x)

/-- Symmetrized ternary bracket $l_3(x, y, z) = \sum_{\sigma \in S_3} \mathrm{sgn}(\sigma) \mu_3(x_{\sigma(1)}, x_{\sigma(2)}, x_{\sigma(3)})$. -/
def symL3 {R : Type} {cR : CommRingData R} (A : A3Alg cR)
    (x y z : A.mod.Carrier) : A.mod.Carrier :=
  A.mod.add
    (A.mod.add
      (A.mod.sub (A.mu3 x y z) (A.mu3 x z y))
      (A.mod.sub (A.mu3 y z x) (A.mu3 y x z)))
    (A.mod.sub (A.mu3 z x y) (A.mu3 z y x))

/-- Predicate asserting that an $R$-linear map `L → A` is an $L(3)$-morphism into the
symmetrized $L(3)$-algebra `A_L`. -/
def IsL3HomToSym {R : Type} {cR : CommRingData R} (L : L3Alg cR) (A : A3Alg cR)
    (f : RLinearMap L.mod A.mod) : Prop :=
  (∀ x y, f.toFun (L.l2 x y) = symL2 A (f.toFun x) (f.toFun y)) ∧
  (∀ x y z, f.toFun (L.l3 x y z) = symL3 A (f.toFun x) (f.toFun y) (f.toFun z))

/-- Universal enveloping $A(3)$-algebra of an $L(3)$-algebra `L`:
an $A(3)$-algebra `U` together with an $L(3)$-morphism `eta : L → U_L`
satisfying the left-adjoint universal property. -/
def IsUniversalEnvelopingA3 {R : Type} {cR : CommRingData R}
    (L : L3Alg cR) (U : A3Alg cR) (eta : RLinearMap L.mod U.mod) : Prop :=
  IsL3HomToSym L U eta ∧
  ∀ (A : A3Alg cR) (f : RLinearMap L.mod A.mod),
    IsL3HomToSym L A f →
    (∃ g : A3Hom U A,
      (∀ x, g.toLinear.toFun (eta.toFun x) = f.toFun x) ∧
      (∀ g' : A3Hom U A,
        (∀ x, g'.toLinear.toFun (eta.toFun x) = f.toFun x) →
        ∀ u, g'.toLinear.toFun u = g.toLinear.toFun u))

/-- Lada–Markl mixed symmetrization relations $S_{AB}$ for two $A(3)$-morphisms
`f : A → C`, `g : B → C`: all mixed symmetrized $l_2$ and $l_3$ brackets vanish in `C_L`. -/
def SatisfiesMixedRelations {R : Type} {cR : CommRingData R} {A B C : A3Alg cR}
    (f : A3Hom A C) (g : A3Hom B C) : Prop :=
  (∀ a b, symL2 C (f.toLinear.toFun a) (g.toLinear.toFun b) = C.mod.zero) ∧
  (∀ a1 a2 b,
    symL3 C (f.toLinear.toFun a1) (f.toLinear.toFun a2) (g.toLinear.toFun b) = C.mod.zero) ∧
  (∀ a b1 b2,
    symL3 C (f.toLinear.toFun a) (g.toLinear.toFun b1) (g.toLinear.toFun b2) = C.mod.zero)

/-- Universal property of the Lada–Markl monoidal box product `A □ B`:
$A \Box B = \mathcal{F}_3(X_A \oplus X_B)/(R_A, S_{AB}, R_B)$. -/
def IsBoxProduct {R : Type} {cR : CommRingData R}
    (A B P : A3Alg cR) (iA : A3Hom A P) (iB : A3Hom B P) : Prop :=
  SatisfiesMixedRelations iA iB ∧
  ∀ (C : A3Alg cR) (f : A3Hom A C) (g : A3Hom B C),
    SatisfiesMixedRelations f g →
    (∃ h : A3Hom P C,
      ((∀ a, h.toLinear.toFun (iA.toLinear.toFun a) = f.toLinear.toFun a) ∧
       (∀ b, h.toLinear.toFun (iB.toLinear.toFun b) = g.toLinear.toFun b)) ∧
      (∀ h' : A3Hom P C,
        (∀ a, h'.toLinear.toFun (iA.toLinear.toFun a) = f.toLinear.toFun a) →
        (∀ b, h'.toLinear.toFun (iB.toLinear.toFun b) = g.toLinear.toFun b) →
        ∀ p, h'.toLinear.toFun p = h.toLinear.toFun p))

/-- Mixed symmetrization relations for three $A(3)$-morphisms into `C`. -/
def SatisfiesTripleMixed {R : Type} {cR : CommRingData R} {A B D C : A3Alg cR}
    (f : A3Hom A C) (g : A3Hom B C) (k : A3Hom D C) : Prop :=
  SatisfiesMixedRelations f g ∧
  SatisfiesMixedRelations f k ∧
  SatisfiesMixedRelations g k ∧
  (∀ a b d,
    symL3 C (f.toLinear.toFun a) (g.toLinear.toFun b) (k.toLinear.toFun d) = C.mod.zero)

/-- Universal property of the triple Lada–Markl box product `A □ B □ D`. -/
def IsTripleBoxProduct {R : Type} {cR : CommRingData R}
    (A B D P3 : A3Alg cR) (j1 : A3Hom A P3) (j2 : A3Hom B P3) (j3 : A3Hom D P3) : Prop :=
  SatisfiesTripleMixed j1 j2 j3 ∧
  ∀ (C : A3Alg cR) (f : A3Hom A C) (g : A3Hom B C) (k : A3Hom D C),
    SatisfiesTripleMixed f g k →
    (∃ h : A3Hom P3 C,
      ((∀ a, h.toLinear.toFun (j1.toLinear.toFun a) = f.toLinear.toFun a) ∧
       (∀ b, h.toLinear.toFun (j2.toLinear.toFun b) = g.toLinear.toFun b) ∧
       (∀ d, h.toLinear.toFun (j3.toLinear.toFun d) = k.toLinear.toFun d)) ∧
      (∀ h' : A3Hom P3 C,
        (∀ a, h'.toLinear.toFun (j1.toLinear.toFun a) = f.toLinear.toFun a) →
        (∀ b, h'.toLinear.toFun (j2.toLinear.toFun b) = g.toLinear.toFun b) →
        (∀ d, h'.toLinear.toFun (j3.toLinear.toFun d) = k.toLinear.toFun d) →
        ∀ p, h'.toLinear.toFun p = h.toLinear.toFun p))

/-- The rank-1 free $\mathbb{Z}$-module. -/
abbrev trivZMod : RModule ringInt where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

/-- The rank-1 trivial $A(3)$-algebra $T = \mathbb{Z}_{\mathrm{triv}}$ ($\mu_2 = 0, \mu_3 = 0$). -/
abbrev trivA3Z : A3Alg ringInt where
  mod := trivZMod
  mu2 := fun _ _ => 0
  mu3 := fun _ _ _ => 0
  mu2_add_left := fun _ _ _ => rfl
  mu2_add_right := fun _ _ _ => rfl
  mu2_smul_left := fun r _ _ => (Int.mul_zero r).symm
  mu2_smul_right := fun r _ _ => (Int.mul_zero r).symm
  mu3_add_1 := fun _ _ _ _ => rfl
  mu3_add_2 := fun _ _ _ _ => rfl
  mu3_add_3 := fun _ _ _ _ => rfl
  mu3_smul_1 := fun r _ _ _ => (Int.mul_zero r).symm
  mu3_smul_2 := fun r _ _ _ => (Int.mul_zero r).symm
  mu3_smul_3 := fun r _ _ _ => (Int.mul_zero r).symm
  mu2_assoc := fun _ _ _ => rfl
  stasheff4 := fun _ _ _ _ => rfl

/-- The free $\mathbb{Z}$-module $\mathbb{Z}^4$ (used to state the non-embedding obstruction). -/
abbrev z4Mod : RModule ringInt where
  Carrier := Int × Int × Int × Int
  zero := (0, 0, 0, 0)
  add := fun u v => (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)
  neg := fun u => (-u.1, -u.2.1, -u.2.2.1, -u.2.2.2)
  smul := fun r u => (r * u.1, r * u.2.1, r * u.2.2.1, r * u.2.2.2)
  add_assoc := fun u v w => by simp only [Int.add_assoc]
  zero_add := fun u => by simp only [Int.zero_add]
  add_comm := fun u v => by simp only [Int.add_comm]
  add_left_neg := fun u => by simp only [Int.add_left_neg]
  smul_add := fun r u v => by simp only [Int.mul_add]
  add_smul := fun r s u => by simp only [Int.add_mul]
  mul_smul := fun r s u => by simp only [Int.mul_assoc]
  one_smul := fun u => by simp only [Int.one_mul]

/-- Binomial coefficient $\binom{n}{k}$ for the classical $m = 2$ comultiplication on $\mathbb{Z}[t]$. -/
def binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Finite sum $\sum_{i=0}^{n} f(i)$ in $\mathbb{Z}$. -/
def sumFin : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n + 1, f => sumFin n f + f (n + 1)

/-- Polynomial multiplication on $\mathbb{Z}[t]$ represented by coefficient sequences `Nat → Int`. -/
def polyMul (p q : Nat → Int) : Nat → Int :=
  fun n => sumFin n (fun k => p k * q (n - k))

/-- Classical comultiplication $\Delta : \mathbb{Z}[t] \to \mathbb{Z}[t] \otimes_{\mathbb{Z}} \mathbb{Z}[t]$
sending $t^n \mapsto \sum_{i+j=n} \binom{n}{i} t^i \otimes t^j$ (coefficient at $(i, j)$ is $\binom{i+j}{i} p_{i+j}$). -/
def polyDelta (p : Nat → Int) : Nat → Nat → Int :=
  fun i j => binom (i + j) i * p (i + j)

/-- Tensor-product multiplication on $\mathbb{Z}[t] \otimes_{\mathbb{Z}} \mathbb{Z}[t]$. -/
def polyTensorMul (F G : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j =>
    sumFin i (fun a => sumFin j (fun b => F a b * G (i - a) (j - b)))

/-- Classical counit $\varepsilon : \mathbb{Z}[t] \to \mathbb{Z}$ sending $p \mapsto p(0)$. -/
def polyCounit (p : Nat → Int) : Int := p 0

/--
Main theorem resolving the Lada–Markl universal enveloping algebra coalgebra
and $A_\infty$-bialgebra question (`mo-313069`):

1. **Symmetrization Functor $(-)_L : \mathcal{A}(3) \to \mathcal{L}(3)$**:
   For every commutative ring `R` and every `A : A3Alg R`, `(symL2 A, symL3 A)`
   forms a valid `L3Alg R`, and every `A3Hom A B` preserves `symL2` and `symL3`.
2. **Coalgebra & Automatic Compatibility in $(\mathcal{A}(3), \Box, 0)$**:
   For every universal enveloping $A(3)$-algebra `(U, eta)` of `L` and every box
   product `(P, i1, i2)` of `U` with itself, there exists a unique $A(3)$-morphism
   `Delta : A3Hom U P` with `Delta(eta(x)) = i1(eta(x)) + i2(eta(x))` (hence
   automatically strictly compatible with `mu2` and `mu3`), and `Delta` is strictly
   cocommutative (`tau ∘ Delta = Delta`) and strictly counital (`pi1 ∘ Delta = id`,
   `pi2 ∘ Delta = id`).
3. **Strict Coassociativity in $(\mathcal{A}(3), \Box, 0)$**:
   Given in addition a triple box product `(P3, j1, j2, j3)` of `(U, U, U)` with
   canonical binary-to-triple injections `j12`, `j23` and induced iterated maps
   `dLeft = Delta □ id` and `dRight = id □ Delta`, the two iterated
   comultiplications `dLeft ∘ Delta` and `dRight ∘ Delta` from `U` to `P3` are
   strictly equal.
4. **Obstruction at $m \ge 3$ ($A \Box B \not\cong A \otimes B$)**:
   For `trivA3Z` ($\mathbb{Z}_{\mathrm{triv}}$) and any box product `(P, i1, i2)`
   of `trivA3Z` with itself, the five elements
   `i1(1)`, `i2(1)`, `mu3(i1(1), i1(1), i2(1))`, `mu3(i1(1), i2(1), i1(1))`,
   `mu3(i2(1), i1(1), i1(1))` are $\mathbb{Z}$-linearly independent in `P`, and
   there is no injective $\mathbb{Z}$-linear map `P.mod → z4Mod`.
5. **Positive Contrast at $m = 2$ ($\mathbb{Z}[t]$ Strict Bialgebra)**:
   For `polyDelta` on $\mathbb{Z}[t] \cong \mathcal{U}(\mathbb{Z}_{\mathrm{ab}})$,
   `polyDelta` is strictly coassociative, cocommutative, counital, and strictly
   compatible with `polyMul` (`polyDelta (polyMul p q) = polyTensorMul (polyDelta p) (polyDelta q)`).
-/
theorem main :
    (∀ {R : Type} (cR : CommRingData R) (A : A3Alg cR),
      IsL3Structure A.mod (symL2 A) (symL3 A) ∧
      (∀ (B : A3Alg cR) (f : A3Hom A B),
        (∀ x y, f.toLinear.toFun (symL2 A x y) = symL2 B (f.toLinear.toFun x) (f.toLinear.toFun y)) ∧
        (∀ x y z,
          f.toLinear.toFun (symL3 A x y z) =
            symL3 B (f.toLinear.toFun x) (f.toLinear.toFun y) (f.toLinear.toFun z)))) ∧
    (∀ {R : Type} (cR : CommRingData R)
      (L : L3Alg cR) (U : A3Alg cR) (eta : RLinearMap L.mod U.mod)
      (P : A3Alg cR) (i1 i2 : A3Hom U P),
      IsUniversalEnvelopingA3 L U eta →
      IsBoxProduct U U P i1 i2 →
      ∃ Delta : A3Hom U P,
        (∀ x,
          Delta.toLinear.toFun (eta.toFun x) =
            P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x))) ∧
        (∀ Delta' : A3Hom U P,
          (∀ x,
            Delta'.toLinear.toFun (eta.toFun x) =
              P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x))) →
          ∀ u, Delta'.toLinear.toFun u = Delta.toLinear.toFun u) ∧
        (∀ (tau : A3Hom P P),
          (∀ u, tau.toLinear.toFun (i1.toLinear.toFun u) = i2.toLinear.toFun u) →
          (∀ u, tau.toLinear.toFun (i2.toLinear.toFun u) = i1.toLinear.toFun u) →
          ∀ u, (A3Hom.comp tau Delta).toLinear.toFun u = Delta.toLinear.toFun u) ∧
        (∀ (pi1 pi2 : A3Hom P U),
          (∀ u, pi1.toLinear.toFun (i1.toLinear.toFun u) = u) →
          (∀ u, pi1.toLinear.toFun (i2.toLinear.toFun u) = U.mod.zero) →
          (∀ u, pi2.toLinear.toFun (i1.toLinear.toFun u) = U.mod.zero) →
          (∀ u, pi2.toLinear.toFun (i2.toLinear.toFun u) = u) →
          (∀ u, (A3Hom.comp pi1 Delta).toLinear.toFun u = (A3Hom.id U).toLinear.toFun u) ∧
          (∀ u, (A3Hom.comp pi2 Delta).toLinear.toFun u = (A3Hom.id U).toLinear.toFun u))) ∧
    (∀ {R : Type} (cR : CommRingData R)
      (L : L3Alg cR) (U : A3Alg cR) (eta : RLinearMap L.mod U.mod)
      (P : A3Alg cR) (i1 i2 : A3Hom U P)
      (P3 : A3Alg cR) (j1 j2 j3 : A3Hom U P3)
      (Delta : A3Hom U P) (j12 j23 dLeft dRight : A3Hom P P3),
      IsUniversalEnvelopingA3 L U eta →
      IsBoxProduct U U P i1 i2 →
      IsTripleBoxProduct U U U P3 j1 j2 j3 →
      (∀ x,
        Delta.toLinear.toFun (eta.toFun x) =
          P.mod.add (i1.toLinear.toFun (eta.toFun x)) (i2.toLinear.toFun (eta.toFun x))) →
      (∀ u, j12.toLinear.toFun (i1.toLinear.toFun u) = j1.toLinear.toFun u) →
      (∀ u, j12.toLinear.toFun (i2.toLinear.toFun u) = j2.toLinear.toFun u) →
      (∀ u, j23.toLinear.toFun (i1.toLinear.toFun u) = j2.toLinear.toFun u) →
      (∀ u, j23.toLinear.toFun (i2.toLinear.toFun u) = j3.toLinear.toFun u) →
      (∀ u, dLeft.toLinear.toFun (i1.toLinear.toFun u) =
        (A3Hom.comp j12 Delta).toLinear.toFun u) →
      (∀ u, dLeft.toLinear.toFun (i2.toLinear.toFun u) = j3.toLinear.toFun u) →
      (∀ u, dRight.toLinear.toFun (i1.toLinear.toFun u) = j1.toLinear.toFun u) →
      (∀ u, dRight.toLinear.toFun (i2.toLinear.toFun u) =
        (A3Hom.comp j23 Delta).toLinear.toFun u) →
      ∀ u, (A3Hom.comp dLeft Delta).toLinear.toFun u =
           (A3Hom.comp dRight Delta).toLinear.toFun u) ∧
    (∀ (P : A3Alg ringInt) (i1 i2 : A3Hom trivA3Z P),
      IsBoxProduct trivA3Z trivA3Z P i1 i2 →
      (∀ c1 c2 c3 c4 c5 : Int,
        P.mod.add
          (P.mod.add
            (P.mod.add
              (P.mod.add
                (P.mod.smul c1 (i1.toLinear.toFun 1))
                (P.mod.smul c2 (i2.toLinear.toFun 1)))
              (P.mod.smul c3 (P.mu3 (i1.toLinear.toFun 1) (i1.toLinear.toFun 1) (i2.toLinear.toFun 1))))
            (P.mod.smul c4 (P.mu3 (i1.toLinear.toFun 1) (i2.toLinear.toFun 1) (i1.toLinear.toFun 1))))
          (P.mod.smul c5 (P.mu3 (i2.toLinear.toFun 1) (i1.toLinear.toFun 1) (i1.toLinear.toFun 1)))
          = P.mod.zero →
        c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0) ∧
      (¬ ∃ (emb : RLinearMap P.mod z4Mod),
        ∀ x y, emb.toFun x = emb.toFun y → x = y)) ∧
    (∀ (p q : Nat → Int),
      (∀ i j k,
        binom (i + j) i * polyDelta p (i + j) k =
        binom (j + k) j * polyDelta p i (j + k)) ∧
      (∀ i j, polyDelta p i j = polyDelta p j i) ∧
      (∀ i, polyDelta p i 0 = p i ∧ polyDelta p 0 i = p i ∧ polyCounit p = p 0) ∧
      (∀ i j, polyDelta (polyMul p q) i j = polyTensorMul (polyDelta p) (polyDelta q) i j)) := by
  sorry

end OMA.S_mo_313069
