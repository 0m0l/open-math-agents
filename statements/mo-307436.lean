import Mathlib.Init

/-!
# Indecomposable Modules for the Big Quantum Group U_q(sl_2) at a Root of Unity (mo-307436)

First-principles formalization of the structural representation theory of the big
(De Concini-Kac) quantum group U_q(sl_2) at a root of unity, contrasting it with the
small quantum group u_q(sl_2):

1. De Concini-Kac Center: Over any commutative ring R with unit q, the quantum Casimir
   operator C = (q - q^-1)^2 F E + q K + q^-1 K^-1 commutes with E, F, K, K^-1 and equals
   (q - q^-1)^2 E F + q^-1 K + q K^-1. At a root of unity (q^(2l) = 1 and sum_{j<l} q^(2j) = 0),
   K^l commutes with all generators, and (q - q^-1)(E^l F - F E^l) = 0 and
   (q - q^-1)(E F^l - F^l E) = 0 (so E^l, F^l are central whenever q - q^-1 is invertible).
2. Central Character Obstruction: Over an integral domain R, if a central operator acts
   by distinct scalars on two U_q(sl_2)-modules, every U_q(sl_2)-module homomorphism between
   them is identically zero.
3. Unbounded Non-Restricted Indecomposable Family V_{m,l}(lambda, a): For every m >= 1,
   l >= 2 (with q^2 a primitive l-th root of unity and q - q^-1 invertible), unit lambda,
   and parameter a in R, the explicit (m * l)-dimensional module V_{m,l}(lambda, a) is a
   genuine U_q(sl_2)-module that is indecomposable (its only idempotent U_q(sl_2)-endomorphisms
   are 0 and id), satisfies F^l != 0 whenever a != 0 or m >= 2 (hence does not factor through
   the small quantum group u_q(sl_2)), and for m = 1 yields pairwise non-isomorphic
   indecomposable modules with Hom = 0 whenever a_1 != a_2 or lambda_1^l != lambda_2^l.
-/

namespace OMA.S_mo_307436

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

/-- R-linear map between two R-modules. -/
def IsRLinear {R V W : Type} (addV : V → V → V) (smulV : R → V → V)
    (addW : W → W → W) (smulW : R → W → W) (f : V → W) : Prop :=
  (∀ u v, f (addV u v) = addW (f u) (f v)) ∧
  (∀ a u, f (smulV a u) = smulW a (f u))

/-- Power of a ring element. -/
def rpow {R : Type} (o : R) (mul : R → R → R) (x : R) : Nat → R
  | 0 => o
  | n + 1 => mul (rpow o mul x n) x

/-- Finite geometric sum sum_{j=0}^{n-1} r^j in R. -/
def geomSum {R : Type} (z o : R) (add mul : R → R → R) (r : R) : Nat → R
  | 0 => z
  | n + 1 => add (geomSum z o add mul r n) (rpow o mul r n)

/-- n-fold composition of an endomorphism. -/
def iterOp {V : Type} (f : V → V) : Nat → V → V
  | 0, v => v
  | n + 1, v => f (iterOp f n v)

/-- Representation of the big (De Concini-Kac) quantum group U_q(sl_2) on an R-module V. -/
def IsUqSl2Module {R V : Type} (o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (q qInv : R) (zV : V) (addV : V → V → V) (negV : V → V) (smul : R → V → V)
    (E F K KInv : V → V) : Prop :=
  IsRModule R o addR mulR V zV addV negV smul ∧
  IsRLinear addV smul addV smul E ∧
  IsRLinear addV smul addV smul F ∧
  IsRLinear addV smul addV smul K ∧
  IsRLinear addV smul addV smul KInv ∧
  (∀ v, K (KInv v) = v) ∧
  (∀ v, KInv (K v) = v) ∧
  (∀ v, K (E v) = smul (mulR q q) (E (K v))) ∧
  (∀ v, K (F v) = smul (mulR qInv qInv) (F (K v))) ∧
  (∀ v, smul (addR q (negR qInv)) (addV (E (F v)) (negV (F (E v)))) =
        addV (K v) (negV (KInv v)))

/-- Homomorphism of U_q(sl_2)-modules. -/
def IsUqSl2Hom {R V1 V2 : Type}
    (addV1 : V1 → V1 → V1) (smul1 : R → V1 → V1) (E1 F1 K1 KInv1 : V1 → V1)
    (addV2 : V2 → V2 → V2) (smul2 : R → V2 → V2) (E2 F2 K2 KInv2 : V2 → V2)
    (phi : V1 → V2) : Prop :=
  IsRLinear addV1 smul1 addV2 smul2 phi ∧
  (∀ v, phi (E1 v) = E2 (phi v)) ∧
  (∀ v, phi (F1 v) = F2 (phi v)) ∧
  (∀ v, phi (K1 v) = K2 (phi v)) ∧
  (∀ v, phi (KInv1 v) = KInv2 (phi v))

/-- Quantum Casimir operator C = (q - q^-1)^2 F E + q K + q^-1 K^-1. -/
def casimirOp {R V : Type} (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (q qInv : R) (addV : V → V → V) (smul : R → V → V)
    (E F K KInv : V → V) (v : V) : V :=
  addV (smul (mulR (addR q (negR qInv)) (addR q (negR qInv))) (F (E v)))
       (addV (smul q (K v)) (smul qInv (KInv v)))

/-- Alternative quantum Casimir form C' = (q - q^-1)^2 E F + q^-1 K + q K^-1. -/
def casimirOpAlt {R V : Type} (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (q qInv : R) (addV : V → V → V) (smul : R → V → V)
    (E F K KInv : V → V) (v : V) : V :=
  addV (smul (mulR (addR q (negR qInv)) (addR q (negR qInv))) (E (F v)))
       (addV (smul qInv (K v)) (smul q (KInv v)))

/-- Carrier type for the (m * l)-dimensional semi-cyclic Jordan module V_{m,l}(lambda, a). -/
def Vml (R : Type) (m l : Nat) : Type := Fin m → Fin l → R

/-- Pointwise zero on V_{m,l}. -/
def vmlZero {R : Type} (z : R) (m l : Nat) : Vml R m l := fun _ _ => z

/-- Pointwise addition on V_{m,l}. -/
def vmlAdd {R : Type} (add : R → R → R) {m l : Nat} (u v : Vml R m l) : Vml R m l :=
  fun r j => add (u r j) (v r j)

/-- Pointwise negation on V_{m,l}. -/
def vmlNeg {R : Type} (neg : R → R) {m l : Nat} (u : Vml R m l) : Vml R m l :=
  fun r j => neg (u r j)

/-- Pointwise scalar multiplication on V_{m,l}. -/
def vmlSmul {R : Type} (mul : R → R → R) {m l : Nat} (c : R) (u : Vml R m l) : Vml R m l :=
  fun r j => mul c (u r j)

/-- Partial sum sum_{i=0}^{k-1} (lambda * q^(-2i) - lambda^-1 * q^(2i)). -/
def vmlCoeffSum {R : Type} (z o : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (q qInv lam lamInv : R) : Nat → R
  | 0 => z
  | k + 1 =>
    add (vmlCoeffSum z o add neg mul q qInv lam lamInv k)
        (add (mul lam (rpow o mul (mul qInv qInv) k))
             (neg (mul lamInv (rpow o mul (mul q q) k))))

/-- E-action coefficient c_k = (q - q^-1)^-1 * sum_{i=0}^{k-1} (lambda q^(-2i) - lambda^-1 q^(2i)). -/
def vmlCoeff {R : Type} (z o : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (q qInv d lam lamInv : R) (k : Nat) : R :=
  mul d (vmlCoeffSum z o add neg mul q qInv lam lamInv k)

/-- K-action on V_{m,l}(lambda, a): K(v)_{r,j} = lambda * q^(-2j) * v_{r,j}. -/
def vmlK {R : Type} (o : R) (mul : R → R → R) (qInv lam : R) {m l : Nat}
    (v : Vml R m l) : Vml R m l :=
  fun r j => mul (mul lam (rpow o mul (mul qInv qInv) j.val)) (v r j)

/-- K^-1-action on V_{m,l}(lambda, a): K^-1(v)_{r,j} = lambda^-1 * q^(2j) * v_{r,j}. -/
def vmlKInv {R : Type} (o : R) (mul : R → R → R) (q lamInv : R) {m l : Nat}
    (v : Vml R m l) : Vml R m l :=
  fun r j => mul (mul lamInv (rpow o mul (mul q q) j.val)) (v r j)

/-- F-action on V_{m,l}(lambda, a): shift j -> j+1, with Jordan block J_m(a) on wrap-around. -/
def vmlF {R : Type} (z : R) (add mul : R → R → R) (a : R) {m l : Nat} (hl : 0 < l)
    (v : Vml R m l) : Vml R m l :=
  fun r j =>
    if j.val = 0 then
      add (mul a (v r ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩))
          (if r.val = 0 then z
           else v ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
                  ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩)
    else
      v r ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

/-- E-action on V_{m,l}(lambda, a): shift j+1 -> j scaled by c_{j+1}, annihilating j = 0. -/
def vmlE {R : Type} (z o : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (q qInv d lam lamInv : R) {m l : Nat} (v : Vml R m l) : Vml R m l :=
  fun r j =>
    if h : j.val + 1 < l then
      mul (vmlCoeff z o add neg mul q qInv d lam lamInv (j.val + 1)) (v r ⟨j.val + 1, h⟩)
    else
      z

theorem main :
    /- Part 1: De Concini-Kac Center of U_q(sl_2) at a Root of Unity -/
    (∀ (R V : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
       (q qInv : R) (zV : V) (addV : V → V → V) (negV : V → V) (smul : R → V → V)
       (E F K KInv : V → V),
       IsCommRing R z o addR negR mulR →
       mulR q qInv = o →
       IsUqSl2Module o addR negR mulR q qInv zV addV negV smul E F K KInv →
       (∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv v =
             casimirOpAlt addR negR mulR q qInv addV smul E F K KInv v) ∧
       (∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (E v) =
             E (casimirOp addR negR mulR q qInv addV smul E F K KInv v)) ∧
       (∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (F v) =
             F (casimirOp addR negR mulR q qInv addV smul E F K KInv v)) ∧
       (∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (K v) =
             K (casimirOp addR negR mulR q qInv addV smul E F K KInv v)) ∧
       (∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (KInv v) =
             KInv (casimirOp addR negR mulR q qInv addV smul E F K KInv v)) ∧
       (∀ (l : Nat), 0 < l →
         rpow o mulR (mulR q q) l = o →
         geomSum z o addR mulR (mulR q q) l = z →
         (∀ v, iterOp K l (E v) = E (iterOp K l v)) ∧
         (∀ v, iterOp K l (F v) = F (iterOp K l v)) ∧
         (∀ v, iterOp K l (K v) = K (iterOp K l v)) ∧
         (∀ v, iterOp K l (KInv v) = KInv (iterOp K l v)) ∧
         (∀ v, K (iterOp E l v) = iterOp E l (K v)) ∧
         (∀ v, K (iterOp F l v) = iterOp F l (K v)) ∧
         (∀ v, smul (addR q (negR qInv))
                 (addV (iterOp E l (F v)) (negV (F (iterOp E l v)))) = zV) ∧
         (∀ v, smul (addR q (negR qInv))
                 (addV (E (iterOp F l v)) (negV (iterOp F l (E v)))) = zV))) ∧
    /- Part 2: Central Character Separation Obstruction -/
    (∀ (R V1 V2 : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
       (zV1 : V1) (addV1 : V1 → V1 → V1) (negV1 : V1 → V1) (smul1 : R → V1 → V1)
       (zV2 : V2) (addV2 : V2 → V2 → V2) (negV2 : V2 → V2) (smul2 : R → V2 → V2)
       (Z1 : V1 → V1) (Z2 : V2 → V2) (phi : V1 → V2) (alpha1 alpha2 : R),
       IsIntegralDomain R z o addR negR mulR →
       IsRModule R o addR mulR V1 zV1 addV1 negV1 smul1 →
       IsRModule R o addR mulR V2 zV2 addV2 negV2 smul2 →
       IsRLinear addV1 smul1 addV2 smul2 phi →
       (∀ v, phi (Z1 v) = Z2 (phi v)) →
       (∀ v, Z1 v = smul1 alpha1 v) →
       (∀ v, Z2 v = smul2 alpha2 v) →
       alpha1 ≠ alpha2 →
       (∀ (c : R) (w : V2), smul2 c w = zV2 → c = z ∨ w = zV2) →
       ∀ v, phi v = zV2) ∧
    /- Part 3: Unbounded Non-Restricted Indecomposable Family V_{m,l}(lambda, a) -/
    (∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
       (q qInv d : R) (l : Nat),
       IsIntegralDomain R z o addR negR mulR →
       mulR q qInv = o →
       mulR (addR q (negR qInv)) d = o →
       (hl2 : 2 ≤ l) →
       rpow o mulR (mulR q q) l = o →
       geomSum z o addR mulR (mulR q q) l = z →
       (∀ (i j : Fin l), i ≠ j →
         rpow o mulR (mulR q q) i.val ≠ rpow o mulR (mulR q q) j.val) →
       (∀ (m : Nat), 0 < m → ∀ (lam lamInv a : R),
         mulR lam lamInv = o →
         let hl : 0 < l := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hl2
         let E := vmlE z o addR negR mulR q qInv d lam lamInv (m := m) (l := l)
         let F := vmlF z addR mulR a hl (m := m)
         let K := vmlK o mulR qInv lam (m := m) (l := l)
         let KInv := vmlKInv o mulR q lamInv (m := m) (l := l)
         IsUqSl2Module o addR negR mulR q qInv
           (vmlZero z m l) (vmlAdd addR) (vmlNeg negR) (vmlSmul mulR) E F K KInv ∧
         (∀ (P : Vml R m l → Vml R m l),
           IsUqSl2Hom (vmlAdd addR) (vmlSmul mulR) E F K KInv
                      (vmlAdd addR) (vmlSmul mulR) E F K KInv P →
           (∀ v, P (P v) = P v) →
           (∀ v, P v = vmlZero z m l) ∨ (∀ v, P v = v)) ∧
         ((a ≠ z ∨ 2 ≤ m) → ∃ v : Vml R m l, iterOp F l v ≠ vmlZero z m l)) ∧
       (∀ (lam1 lamInv1 a1 lam2 lamInv2 a2 : R),
         mulR lam1 lamInv1 = o →
         mulR lam2 lamInv2 = o →
         (a1 ≠ a2 ∨ rpow o mulR lam1 l ≠ rpow o mulR lam2 l) →
         let hl : 0 < l := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hl2
         ∀ (phi : Vml R 1 l → Vml R 1 l),
           IsUqSl2Hom (vmlAdd addR) (vmlSmul mulR)
             (vmlE z o addR negR mulR q qInv d lam1 lamInv1)
             (vmlF z addR mulR a1 hl)
             (vmlK o mulR qInv lam1)
             (vmlKInv o mulR q lamInv1)
             (vmlAdd addR) (vmlSmul mulR)
             (vmlE z o addR negR mulR q qInv d lam2 lamInv2)
             (vmlF z addR mulR a2 hl)
             (vmlK o mulR qInv lam2)
             (vmlKInv o mulR q lamInv2)
             phi →
           ∀ v, phi v = vmlZero z 1 l)) := by
  sorry

end OMA.S_mo_307436
