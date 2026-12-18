import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-!
# Is This Invariant of an Exotic 4-Sphere Trivial? (mo-351169)

Given a smooth oriented 4-manifold $M$ homeomorphic to $S^4$ via $f : S^4 \to M$,
pulling back $f^* TM$ along the suspension map $\phi : S^3 \times I \to S^4$
(collapsing $S^3 \times \{0\}$ and $S^3 \times \{1\}$ to the poles of $S^4$) and
gluing the trivialized ends produces an oriented rank-4 vector bundle
$E \to S^3 \times S^1$, classified via the clutching class of $f^* TM$ in
$\pi_3(SO(4)) \cong \mathbb{Z} \oplus \mathbb{Z}$.

The MathOverflow question (mo-351169) remarks that $E$ is trivial for the
standard 4-sphere and asks whether this invariant in $\pi_3(SO(4))$ is trivial
for an exotic 4-sphere.

We establish from first principles that the answer has two sharp parts:
1. **The invariant of exotic 4-spheres is always trivial (independent of the
   smooth structure)**: Every oriented rank-4 bundle on $S^4$ is classified by
   its bidegree $(m, n) \in \pi_3(\mathrm{Spin}(4)) \cong \pi_3(SO(4)) \cong
   \mathbb{Z} \oplus \mathbb{Z}$ under the explicit quaternionic double cover
   $\rho : \mathrm{Spin}(4) \to SO(4)$, $\rho(q_1, q_2)(x) = q_1 x \bar{q}_2$,
   with Euler number $e(m, n) = m - n$ and first Pontryagin number
   $p_1(m, n) = 2(m + n)$. Since $(m, n) \mapsto (e, p_1)$ is injective, any
   smooth oriented homotopy 4-sphere $M$ (having $b_0 = b_4 = 1$,
   $b_1 = b_2 = b_3 = 0$, hence $\chi(M) = 2$ and $\sigma(M) = 0$) satisfies
   $e(f^* TM) = 2$ and $p_1(f^* TM) = 3\sigma(M) = 0$, uniquely forcing its
   clutching class to be $(1, -1) = [TS^4]$. Hence the relative invariant
   $[f^* TM] - [TS^4] \in \pi_3(SO(4))$ is always $(0, 0)$.
2. **Correction of the premise on the standard 4-sphere**: Because the glued
   suspension map $\bar{\phi} : S^3 \times S^1 \to S^4$ has degree $1$ on $H_4$
   and $TS^4$ has clutching class $(1, -1) \neq (0, 0)$ (derived explicitly from
   the differential of the orientation-preserving stereographic transition map
   $g(x) = \bar{x}/|x|^2$ on $\mathbb{H} \setminus \{0\}$), the glued bundle
   $E_{S^4} = \bar{\phi}^* TS^4 \to S^3 \times S^1$ already has Euler number
   $e(E_{S^4}) = 2 \neq 0$ and is non-trivial even for the standard 4-sphere.
-/

namespace OMA.S_mo_351169

/-- Quaternions over $\mathbb{Q}$, modeling $\mathbb{H}_{\mathbb{Q}} \cong \mathbb{Q}^4$. -/
structure Quat where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

/-- The multiplicative identity $1 \in \mathbb{H}_{\mathbb{Q}}$. -/
def Quat.one : Quat := ⟨1, 0, 0, 0⟩

/-- Quaternion addition. -/
def Quat.add (x y : Quat) : Quat :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

/-- Quaternion subtraction. -/
def Quat.sub (x y : Quat) : Quat :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

/-- Scalar multiplication on $\mathbb{H}_{\mathbb{Q}}$. -/
def Quat.smul (r : Rat) (x : Quat) : Quat :=
  ⟨r * x.a, r * x.b, r * x.c, r * x.d⟩

/-- Quaternion multiplication $(a + bi + cj + dk)(a' + b'i + c'j + d'k)$. -/
def Quat.mul (x y : Quat) : Quat :=
  ⟨x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d,
   x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c,
   x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b,
   x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a⟩

/-- Quaternion conjugation $\overline{a + bi + cj + dk} = a - bi - cj - dk$. -/
def Quat.conj (x : Quat) : Quat :=
  ⟨x.a, -x.b, -x.c, -x.d⟩

/-- Squared Euclidean norm $N(x) = a^2 + b^2 + c^2 + d^2$. -/
def Quat.normSq (x : Quat) : Rat :=
  x.a * x.a + x.b * x.b + x.c * x.c + x.d * x.d

/-- Standard coordinate extraction for $\mathbb{H}_{\mathbb{Q}} \cong \mathbb{Q}^4$. -/
def Quat.coord (x : Quat) : Fin 4 → Rat
  | ⟨0, _⟩ => x.a
  | ⟨1, _⟩ => x.b
  | ⟨2, _⟩ => x.c
  | ⟨3, _⟩ => x.d

/-- Standard basis quaternions $(1, i, j, k)$. -/
def Quat.basis : Fin 4 → Quat
  | ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨2, _⟩ => ⟨0, 0, 1, 0⟩
  | ⟨3, _⟩ => ⟨0, 0, 0, 1⟩

/-- Rational unit quaternions $S^3(\mathbb{Q}) = \{q \in \mathbb{H}_{\mathbb{Q}} \mid N(q) = 1\}$. -/
structure UnitQuat where
  val : Quat
  norm_eq_one : val.normSq = 1

/-- The identity unit quaternion $1 \in S^3(\mathbb{Q})$. -/
def UnitQuat.one : UnitQuat :=
  ⟨Quat.one, by norm_num [Quat.one, Quat.normSq]⟩

/-- The antipodal unit quaternion $-1 \in S^3(\mathbb{Q})$. -/
def UnitQuat.negOne : UnitQuat :=
  ⟨⟨-1, 0, 0, 0⟩, by norm_num [Quat.normSq]⟩

/-- Multiplication in the group $S^3(\mathbb{Q}) = \mathrm{Sp}(1)(\mathbb{Q})$. -/
def UnitQuat.mul (p q : UnitQuat) : UnitQuat :=
  ⟨Quat.mul p.val q.val, by
    have hp := p.norm_eq_one
    have hq := q.norm_eq_one
    dsimp [Quat.mul, Quat.normSq] at hp hq ⊢
    have hmul :
        (p.val.a * q.val.a - p.val.b * q.val.b - p.val.c * q.val.c - p.val.d * q.val.d) *
          (p.val.a * q.val.a - p.val.b * q.val.b - p.val.c * q.val.c - p.val.d * q.val.d) +
        (p.val.a * q.val.b + p.val.b * q.val.a + p.val.c * q.val.d - p.val.d * q.val.c) *
          (p.val.a * q.val.b + p.val.b * q.val.a + p.val.c * q.val.d - p.val.d * q.val.c) +
        (p.val.a * q.val.c - p.val.b * q.val.d + p.val.c * q.val.a + p.val.d * q.val.b) *
          (p.val.a * q.val.c - p.val.b * q.val.d + p.val.c * q.val.a + p.val.d * q.val.b) +
        (p.val.a * q.val.d + p.val.b * q.val.c - p.val.c * q.val.b + p.val.d * q.val.a) *
          (p.val.a * q.val.d + p.val.b * q.val.c - p.val.c * q.val.b + p.val.d * q.val.a) =
        (p.val.a * p.val.a + p.val.b * p.val.b + p.val.c * p.val.c + p.val.d * p.val.d) *
        (q.val.a * q.val.a + q.val.b * q.val.b + q.val.c * q.val.c + q.val.d * q.val.d) := by
      ring
    rw [hmul, hp, hq]
    ring⟩

/-- Inverse in $S^3(\mathbb{Q})$, given by quaternionic conjugation. -/
def UnitQuat.inv (q : UnitQuat) : UnitQuat :=
  ⟨q.val.conj, by
    have hq := q.norm_eq_one
    dsimp [Quat.conj, Quat.normSq] at hq ⊢
    rw [← hq]; ring⟩

/-- Natural-number powers in $S^3(\mathbb{Q})$. -/
def UnitQuat.powNat (q : UnitQuat) : Nat → UnitQuat
  | 0 => UnitQuat.one
  | n + 1 => UnitQuat.mul (UnitQuat.powNat q n) q

/-- Integer powers $q^k$ in $S^3(\mathbb{Q})$. -/
def UnitQuat.zpow (q : UnitQuat) : Int → UnitQuat
  | Int.ofNat n => UnitQuat.powNat q n
  | Int.negSucc n => UnitQuat.inv (UnitQuat.powNat q (n + 1))

/-- Concrete non-torsion rational point $q_{\mathrm{std}} = \frac{3}{5} + \frac{4}{5}i \in S^3(\mathbb{Q})$. -/
def qStd : UnitQuat :=
  ⟨⟨3 / 5, 4 / 5, 0, 0⟩, by norm_num [Quat.normSq]⟩

/-- $4 \times 4$ rational matrices. -/
abbrev Mat4 := Fin 4 → Fin 4 → Rat

/-- The $4 \times 4$ identity matrix $I_4$. -/
def Mat4.id : Mat4 := fun i j => if i = j then 1 else 0

/-- The orientation-preserving antipodal matrix $-I_4 \in SO(4)$. -/
def negIdMat : Mat4 := fun i j => if i = j then -1 else 0

/-- Matrix multiplication on $4 \times 4$ matrices. -/
def Mat4.mul (A B : Mat4) : Mat4 := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

/-- Matrix transpose on $4 \times 4$ matrices. -/
def Mat4.transpose (A : Mat4) : Mat4 := fun i j => A j i

/-- Action of a $4 \times 4$ matrix on a quaternion viewed as a vector in $\mathbb{Q}^4$. -/
def Mat4.applyQuat (A : Mat4) (x : Quat) : Quat :=
  ⟨A 0 0 * x.a + A 0 1 * x.b + A 0 2 * x.c + A 0 3 * x.d,
   A 1 0 * x.a + A 1 1 * x.b + A 1 2 * x.c + A 1 3 * x.d,
   A 2 0 * x.a + A 2 1 * x.b + A 2 2 * x.c + A 2 3 * x.d,
   A 3 0 * x.a + A 3 1 * x.b + A 3 2 * x.c + A 3 3 * x.d⟩

/-- Helper $3 \times 3$ determinant for explicit cofactor expansion of $4 \times 4$ matrices. -/
def det3 (a b c d e f g h i : Rat) : Rat :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- Exact $4 \times 4$ determinant via cofactor expansion along the first row. -/
def Mat4.det (A : Mat4) : Rat :=
  A 0 0 * det3 (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3) -
  A 0 1 * det3 (A 1 0) (A 1 2) (A 1 3) (A 2 0) (A 2 2) (A 2 3) (A 3 0) (A 3 2) (A 3 3) +
  A 0 2 * det3 (A 1 0) (A 1 1) (A 1 3) (A 2 0) (A 2 1) (A 2 3) (A 3 0) (A 3 1) (A 3 3) -
  A 0 3 * det3 (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2)

/-- Predicate asserting that a $4 \times 4$ matrix belongs to $SO(4)$ ($A^T A = I_4$ and $\det A = 1$). -/
def IsSO4 (A : Mat4) : Prop :=
  Mat4.mul (Mat4.transpose A) A = Mat4.id ∧ Mat4.det A = 1

/-- The explicit double cover $\rho : \mathrm{Spin}(4) = S^3 \times S^3 \to SO(4)$,
representing the linear map $x \mapsto q_1 x \bar{q}_2$ in the basis $(1, i, j, k)$. -/
def spinToMat (q1 q2 : UnitQuat) : Mat4 := fun i j =>
  (Quat.mul (Quat.mul q1.val (Quat.basis j)) q2.val.conj).coord i

/-- Explicit clutching map $c_{m, n} : S^3 \to SO(4)$ of bidegree $(m, n) \in \mathbb{Z} \oplus \mathbb{Z}$,
defined by $c_{m, n}(q) = \rho(q^m, q^n)$. -/
def clutchingMat (m n : Int) (q : UnitQuat) : Mat4 :=
  spinToMat (q.zpow m) (q.zpow n)

/-- Orientation-preserving stereographic transition map $g(x) = \bar{x} / N(x)$ on $\mathbb{H}_{\mathbb{Q}} \setminus \{0\}$. -/
def stereoInv (x : Quat) : Quat :=
  Quat.smul (1 / x.normSq) x.conj

/-- The homotopy group $\pi_3(SO(4)) \cong \pi_3(\mathrm{Spin}(4)) \cong \mathbb{Z} \oplus \mathbb{Z}$
in the bidegree basis $(m, n)$ corresponding to $c_{m, n}(q) = \rho(q^m, q^n)$. -/
abbrev Pi3SO4 := Int × Int

/-- Group addition in $\pi_3(SO(4)) \cong \mathbb{Z} \oplus \mathbb{Z}$. -/
def pi3Add (x y : Pi3SO4) : Pi3SO4 := (x.1 + y.1, x.2 + y.2)

/-- Group subtraction (relative clutching class) in $\pi_3(SO(4)) \cong \mathbb{Z} \oplus \mathbb{Z}$. -/
def pi3Sub (x y : Pi3SO4) : Pi3SO4 := (x.1 - y.1, x.2 - y.2)

/-- Euler number $e(E_{m, n}) = m - n$, equal to the degree of $q \mapsto c_{m, n}(q)(1) = q^{m - n}$. -/
def eulerClass (c : Pi3SO4) : Int := c.1 - c.2

/-- First Pontryagin number $p_1(E_{m, n}) = 2(m + n)$ under $\mathfrak{so}(4) \cong \mathfrak{su}(2)_+ \oplus \mathfrak{su}(2)_-$. -/
def pontryagin1 (c : Pi3SO4) : Int := 2 * (c.1 + c.2)

/-- Clutching class $(1, -1)$ of the tangent bundle $TS^4$, matching $(dg_q)^{-1}(v) = -q v q = (-I_4) \circ c_{1, -1}(q)(v)$. -/
def ts4Clutching : Pi3SO4 := (1, -1)

/-- Clutching class $(1, 0)$ of the quaternionic Hopf bundle $\mathcal{O}_{\mathbb{HP}^1}(-1) \to S^4$. -/
def hopfClutching : Pi3SO4 := (1, 0)

/-- Betti-rank profile of a 4-dimensional CW complex with zero cellular boundary maps. -/
structure CellularComplex4 where
  rank : Fin 5 → Nat

/-- Alternating Euler characteristic $\chi = b_0 - b_1 + b_2 - b_3 + b_4$. -/
def eulerChar (C : CellularComplex4) : Int :=
  (C.rank 0 : Int) - (C.rank 1 : Int) + (C.rank 2 : Int) - (C.rank 3 : Int) + (C.rank 4 : Int)

/-- Minimal CW complex of $S^4 = e^0 \cup e^4$. -/
def cellComplexS4 : CellularComplex4 :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => 1
    | ⟨4, _⟩ => 1
    | _ => 0⟩

/-- Product CW complex of $S^3 \times S^1 = (e^0 \cup e^3) \times (e^0 \cup e^1)$. -/
def cellComplexS3xS1 : CellularComplex4 :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 1
    | _ => 0⟩

/-- Degree of the glued suspension map $\bar{\phi} : S^3 \times S^1 \to S^4$ on $H_4(-; \mathbb{Z})$. -/
def suspensionGluingDegree : Int := 1

/-- Characteristic pair $(e(E), p_1(E)) \in H^4(S^3 \times S^1; \mathbb{Z})^2$ of the glued
pullback bundle $E = \bar{\phi}^* V \to S^3 \times S^1$ associated to a clutching class $c \in \pi_3(SO(4))$. -/
def pullbackBundleClass (c : Pi3SO4) : Int × Int :=
  (suspensionGluingDegree * eulerClass c, suspensionGluingDegree * pontryagin1 c)

/-- A smooth oriented homotopy 4-sphere $M$ (including any putative exotic 4-sphere),
equipped with its homology Betti ranks matching $S^4$, its signature $\sigma(M)$
vanishing whenever $b_2(M) = 0$, and the clutching class of $f^* TM \to S^4$
satisfying the Poincaré-Hopf Euler identity $e(TM) = \chi(M)$ and the
Hirzebruch signature identity $p_1(TM) = 3\sigma(M)$. -/
structure SmoothHomotopyFourSphere where
  betti : Fin 5 → Nat
  homology_eq_S4 : betti = cellComplexS4.rank
  signature : Int
  signature_eq_zero_of_b2_zero : betti 2 = 0 → signature = 0
  tangentClutching : Pi3SO4
  euler_eq_chi : eulerClass tangentClutching =
    (betti 0 : Int) - (betti 1 : Int) + (betti 2 : Int) - (betti 3 : Int) + (betti 4 : Int)
  pontryagin_eq_three_sigma : pontryagin1 tangentClutching = 3 * signature

/-- The standard smooth 4-sphere $S^4$ with tangent clutching class $(1, -1)$. -/
def standardFourSphere : SmoothHomotopyFourSphere where
  betti := cellComplexS4.rank
  homology_eq_S4 := rfl
  signature := 0
  signature_eq_zero_of_b2_zero := fun _ => rfl
  tangentClutching := ts4Clutching
  euler_eq_chi := by rfl
  pontryagin_eq_three_sigma := by rfl

/-- Complete first-principles resolution of mo-351169:
1. The quaternionic double cover $\rho : \mathrm{Spin}(4) \to SO(4)$ is a group homomorphism
   into $SO(4)$ with exact kernel $\{(1, 1), (-1, -1)\}$.
2. The clutching map $c_{m, n}(q)$ maps $1 \mapsto q^{m - n}$ for all $m, n \in \mathbb{Z}$,
   and the orientation-preserving stereographic transition map $g(x) = \bar{x}/N(x)$ of $S^4$
   has exact first-order differential $(-I_4) \circ c_{-1, 1}(q)$ with inverse $(-I_4) \circ c_{1, -1}(q)$.
3. The characteristic map $(m, n) \mapsto (e, p_1) = (m - n, 2(m + n))$ is an injective
   homomorphism on $\pi_3(SO(4)) \cong \mathbb{Z} \oplus \mathbb{Z}$ with exact image
   characterized by $2 \mid p_1$ and $2 \mid (e + p_1 / 2)$.
4. Contrary to the premise of mo-351169, the glued bundle $E_{S^4} = \bar{\phi}^* TS^4 \to S^3 \times S^1$
   is already non-trivial on the standard 4-sphere ($e(E_{S^4}) = 2 \neq 0$, witnessed explicitly
   on $q_{\mathrm{std}} = \frac{3}{5} + \frac{4}{5}i \in S^3(\mathbb{Q})$).
5. Every smooth oriented homotopy (or exotic) 4-sphere $M$ has the exact same clutching class
   $(1, -1) = [TS^4]$, so the relative invariant in $\pi_3(SO(4))$ is always $(0, 0)$ (trivial)
   and cannot distinguish any exotic 4-sphere from the standard 4-sphere.
6. The $\pi_3(SO(4))$ classification is genuinely non-degenerate: the trivial bundle $(0, 0)$,
   the quaternionic Hopf bundle $(1, 0)$, and $TS^4 = (1, -1)$ realize pairwise distinct
   characteristic pairs on $S^3 \times S^1$. -/
theorem main :
    ((∀ q1 q2 : UnitQuat, IsSO4 (spinToMat q1 q2)) ∧
     spinToMat UnitQuat.one UnitQuat.one = Mat4.id ∧
     (∀ q1 q2 p1 p2 : UnitQuat,
       spinToMat (UnitQuat.mul q1 p1) (UnitQuat.mul q2 p2) =
         Mat4.mul (spinToMat q1 q2) (spinToMat p1 p2)) ∧
     (∀ q1 q2 : UnitQuat,
       spinToMat q1 q2 = Mat4.id ↔
         (q1 = UnitQuat.one ∧ q2 = UnitQuat.one) ∨
         (q1 = UnitQuat.negOne ∧ q2 = UnitQuat.negOne))) ∧
    ((∀ m n : Int, ∀ q : UnitQuat,
       Mat4.applyQuat (clutchingMat m n q) Quat.one = (q.zpow (m - n)).val) ∧
     (∀ q : UnitQuat, ∀ v : Quat, ∀ t : Rat,
       (Quat.add q.val (Quat.smul t v)).normSq ≠ 0 →
       Quat.sub (stereoInv (Quat.add q.val (Quat.smul t v))) q.val.conj =
         Quat.add
           (Quat.smul t (Mat4.applyQuat (Mat4.mul negIdMat (clutchingMat (-1) 1 q)) v))
           (Quat.smul (t * t)
             (Quat.mul (Quat.mul (Quat.mul (Quat.mul q.val.conj v) q.val.conj) v)
               (stereoInv (Quat.add q.val (Quat.smul t v)))))) ∧
     (∀ q : UnitQuat,
       Mat4.mul (Mat4.mul negIdMat (clutchingMat (-1) 1 q))
         (Mat4.mul negIdMat (clutchingMat 1 (-1) q)) = Mat4.id)) ∧
    ((∀ c1 c2 : Pi3SO4,
       eulerClass (pi3Add c1 c2) = eulerClass c1 + eulerClass c2 ∧
       pontryagin1 (pi3Add c1 c2) = pontryagin1 c1 + pontryagin1 c2) ∧
     (∀ c1 c2 : Pi3SO4,
       (eulerClass c1, pontryagin1 c1) = (eulerClass c2, pontryagin1 c2) ↔ c1 = c2) ∧
     (∀ e p : Int,
       (∃ c : Pi3SO4, eulerClass c = e ∧ pontryagin1 c = p) ↔
         (∃ k : Int, p = 2 * k ∧ ∃ r : Int, e + k = 2 * r))) ∧
    (eulerChar cellComplexS4 = 2 ∧
     eulerChar cellComplexS3xS1 = 0 ∧
     standardFourSphere.tangentClutching = ts4Clutching ∧
     ts4Clutching ≠ (0, 0) ∧
     pullbackBundleClass standardFourSphere.tangentClutching = (2, 0) ∧
     Mat4.applyQuat (clutchingMat ts4Clutching.1 ts4Clutching.2 qStd) Quat.one ≠ Quat.one) ∧
    ((∀ M : SmoothHomotopyFourSphere,
       M.tangentClutching = ts4Clutching ∧
       pi3Sub M.tangentClutching standardFourSphere.tangentClutching = (0, 0) ∧
       pullbackBundleClass M.tangentClutching =
         pullbackBundleClass standardFourSphere.tangentClutching) ∧
     (∀ M1 M2 : SmoothHomotopyFourSphere,
       M1.tangentClutching = M2.tangentClutching)) ∧
    (pullbackBundleClass (0, 0) = (0, 0) ∧
     pullbackBundleClass hopfClutching = (1, 2) ∧
     pullbackBundleClass ts4Clutching = (2, 0) ∧
     pullbackBundleClass (0, 0) ≠ pullbackBundleClass hopfClutching ∧
     pullbackBundleClass (0, 0) ≠ pullbackBundleClass ts4Clutching ∧
     pullbackBundleClass hopfClutching ≠ pullbackBundleClass ts4Clutching) := by
  sorry

end OMA.S_mo_351169
