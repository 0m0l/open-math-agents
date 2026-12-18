import Mathlib.Logic.Basic

/-!
# Blowups and Group Actions (MathOverflow 135865)

Let $X$ be a smooth projective variety over $\mathbb{C}$ equipped with an action of a finite
group $G$, let $Z \subset X$ be a $G$-stable smooth closed subscheme of codimension $r \ge 1$
(in particular, the fixed-point locus $Z = X^G$), and let $\pi : Y = \mathrm{Bl}_Z X \to X$ be
the blowup of $X$ along $Z$ with exceptional divisor $j : E = \mathbb{P}(N_{Z/X}) \hookrightarrow Y$
and bundle projection $p : E \to Z$.

Even when $G$ acts nontrivially on the exceptional divisor $E = \mathbb{P}(N_{Z/X})$, the
tautological hyperplane class $\xi = c_1(\mathcal{O}_E(1)) = -j^*[E] \in H^2(E)$ and all Chern
classes $c_k(N_{Z/X}) \in H^{2k}(Z)$ are $G$-invariant. Consequently:
1. On the projective bundle cohomology ring $H^*(E) \cong H^*(Z)[\xi]/(P(\xi))$, $G$ acts
   strictly coefficientwise through its action on $H^*(Z)$, with $\xi$ fixed.
2. On the complement $\ker(\pi_*) \cong \bigoplus_{i=1}^{r-1} H^{*-2i}(Z)$ of $\pi^* H^*(X)$
   in $H^*(Y)$, $G$ acts purely as $(r - 1)$ degree-shifted copies of its representation on
   $H^*(Z)$, with no twist from the action on the projective fibers of $E \to Z$.
3. In particular, when $Z = X^G$ is the fixed-point locus (so $G$ acts trivially on $H^*(Z)$),
   $G$ acts trivially on both $H^*(E)$ and the entire complement of $H^*(X)$ in $H^*(Y)$,
   even when $G$ acts nontrivially on $E$.
4. For a general $G$-stable subscheme $Z$ (e.g. $G = \mathbb{Z}/2\mathbb{Z}$ swapping two points
   of codimension $r$), $G$ acts nontrivially on the complement with trace
   $(r - 1) \cdot \mathrm{Tr}(g \mid H^*(Z))$.
-/

namespace OMA.S_mo_135865

/-! ### Part 1: Groups, Commutative Rings, and Equivariant Cohomology Rings -/

/-- A group structure on a type `G`. -/
structure GroupData (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- A commutative ring structure on a type `R`. -/
structure CommRingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero

/-- Subtraction in a `CommRingData`. -/
def CommRingData.sub {R : Type} (CR : CommRingData R) (a b : R) : R :=
  CR.add a (CR.neg b)

/-- Finite sum over `Fin n` in a `CommRingData`. -/
def finSum {R : Type} (CR : CommRingData R) : {n : Nat} → (Fin n → R) → R
  | 0, _ => CR.zero
  | n + 1, f => CR.add (finSum CR (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-- A contravariant `G`-action by ring automorphisms on a commutative ring `R`,
modeling the pullback action $g \mapsto g^*$ on a cohomology ring $H^*(Z)$. -/
structure CohomRing (G R : Type) where
  grp : GroupData G
  ring : CommRingData R
  pull : G → R → R
  pull_one : ∀ x, pull grp.one x = x
  pull_mul : ∀ g h x, pull (grp.mul g h) x = pull h (pull g x)
  pull_zero : ∀ g, pull g ring.zero = ring.zero
  pull_one_ring : ∀ g, pull g ring.one = ring.one
  pull_add : ∀ g x y, pull g (ring.add x y) = ring.add (pull g x) (pull g y)
  pull_neg : ∀ g x, pull g (ring.neg x) = ring.neg (pull g x)
  pull_ring_mul : ∀ g x y, pull g (ring.mul x y) = ring.mul (pull g x) (pull g y)

/-- An element `x : R` is `G`-invariant under pullback if `g^* x = x` for all `g : G`. -/
def IsGInvariant {G R : Type} (H : CohomRing G R) (x : R) : Prop :=
  ∀ g : G, H.pull g x = x

/-- `G` acts trivially on `H` if every element of `R` is `G`-invariant. -/
def IsTrivialAction {G R : Type} (H : CohomRing G R) : Prop :=
  ∀ (g : G) (x : R), H.pull g x = x

/-! ### Part 2: Projective Bundle Cohomology Ring $H^*(E) = H^*(Z)[\xi]/(P(\xi))$ -/

/-- Elements of the projective bundle cohomology ring
$H^*(E) = H^*(Z)[\xi]/(\xi^r - \sum_{k=0}^{r-1} a_k \xi^k)$ represented in the
Leray–Hirsch basis $\{1, \xi, \dots, \xi^{r-1}\}$ over $H^*(Z)$.
Here $a_k = -c_{r-k}(N_{Z/X}) \in H^*(Z)$ are the negated Chern classes of the normal bundle. -/
abbrev ProjBundleElem (R : Type) (r : Nat) := Fin r → R

/-- Zero element of $H^*(E)$. -/
def pbZero {R : Type} (CR : CommRingData R) (r : Nat) : ProjBundleElem R r :=
  fun _ => CR.zero

/-- Additive identity of $H^*(E)$ as a ring: $1 = p^*(1) \cdot \xi^0$ (for $r \ge 1$). -/
def pbOne {R : Type} (CR : CommRingData R) (r : Nat) : ProjBundleElem R r :=
  fun i => if i.val = 0 then CR.one else CR.zero

/-- Pointwise addition in $H^*(E)$. -/
def pbAdd {R : Type} (CR : CommRingData R) {r : Nat}
    (f g : ProjBundleElem R r) : ProjBundleElem R r :=
  fun i => CR.add (f i) (g i)

/-- Pointwise negation in $H^*(E)$. -/
def pbNeg {R : Type} (CR : CommRingData R) {r : Nat}
    (f : ProjBundleElem R r) : ProjBundleElem R r :=
  fun i => CR.neg (f i)

/-- Scalar multiplication by $x \in H^*(Z)$ (via $p^*(x) \cdot f$). -/
def pbSmul {R : Type} (CR : CommRingData R) {r : Nat}
    (x : R) (f : ProjBundleElem R r) : ProjBundleElem R r :=
  fun i => CR.mul x (f i)

/-- Pullback map $p^* : H^*(Z) \to H^*(E)$ sending $x \mapsto x \cdot 1$. -/
def pPull {R : Type} (CR : CommRingData R) (r : Nat) (x : R) : ProjBundleElem R r :=
  fun i => if i.val = 0 then x else CR.zero

/-- Multiplication by the tautological hyperplane class $\xi = c_1(\mathcal{O}_E(1))$ in
$H^*(Z)[\xi]/(\xi^r - \sum_{k=0}^{r-1} a_k \xi^k)$, using the companion relation
$\xi^r = \sum_{k=0}^{r-1} a_k \xi^k$. -/
def mulXi {R : Type} (CR : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (f : ProjBundleElem R r) : ProjBundleElem R r :=
  fun i =>
    let top := f ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    let lead := CR.mul (a i) top
    if h : i.val = 0 then
      lead
    else
      CR.add (f ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) i.isLt⟩)
        lead

/-- Iterated multiplication by $\xi^k$. -/
def mulXiPow {R : Type} (CR : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) : Nat → ProjBundleElem R r → ProjBundleElem R r
  | 0, f => f
  | k + 1, f => mulXi CR hr a (mulXiPow CR hr a k f)

/-- The $k$-th power $\xi^k \in H^*(E)$. -/
def xiPow {R : Type} (CR : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (k : Nat) : ProjBundleElem R r :=
  mulXiPow CR hr a k (pbOne CR r)

/-- The tautological class $\xi = \xi^1 = c_1(\mathcal{O}_E(1)) \in H^*(E)$. -/
def xiClass {R : Type} (CR : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) : ProjBundleElem R r :=
  xiPow CR hr a 1

/-- Finite sum of elements in $H^*(E)$ indexed by `Fin n`. -/
def pbFinSum {R : Type} (CR : CommRingData R) {r : Nat} :
    {n : Nat} → (Fin n → ProjBundleElem R r) → ProjBundleElem R r
  | 0, _ => pbZero CR r
  | n + 1, F => pbAdd CR (pbFinSum CR (fun i : Fin n => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (F ⟨n, Nat.lt_succ_self n⟩)

/-- Full polynomial multiplication in $H^*(E) = H^*(Z)[\xi]/(\xi^r - \sum_{k=0}^{r-1} a_k \xi^k)$:
$(f \cdot g) = \sum_{j=0}^{r-1} g_j \cdot (\xi^j \cdot f)$. -/
def pbMul {R : Type} (CR : CommRingData R) {r : Nat} (hr : 0 < r)
    (a : Fin r → R) (f g : ProjBundleElem R r) : ProjBundleElem R r :=
  pbFinSum CR (fun j : Fin r => pbSmul CR (g j) (mulXiPow CR hr a j.val f))

/-- Coefficientwise pullback action of $G$ on $H^*(E)$ induced by the $G$-action on $H^*(Z)$
and the $G$-invariance of $\xi$. -/
def pbPull {G R : Type} (H : CohomRing G R) {r : Nat}
    (g : G) (f : ProjBundleElem R r) : ProjBundleElem R r :=
  fun i => H.pull g (f i)

/-! ### Part 3: Equivariant Blowup Cohomology Splitting $H^*(Y) \cong H^*(X) \oplus \bigoplus_{i=1}^{r-1} H^{*-2i}(Z)$ -/

/-- The complement module $\bigoplus_{i=1}^{r-1} H^{*-2i}(Z)$, indexed by `Fin (r - 1)`. -/
abbrev BlowupComp (RZ : Type) (r : Nat) := Fin (r - 1) → RZ

/-- Coefficientwise $G$-action on the complement $\bigoplus_{i=1}^{r-1} H^{*-2i}(Z)$,
acting solely via the induced action of $G$ on $H^*(Z)$. -/
def compPull {G RZ : Type} (HZ : CohomRing G RZ) {r : Nat}
    (g : G) (b : BlowupComp RZ r) : BlowupComp RZ r :=
  fun i => HZ.pull g (b i)

/-- Embedding $\bigoplus_{i=1}^{r-1} H^{*-2i}(Z) \hookrightarrow H^*(E)$ sending
$(b_0, \dots, b_{r-2}) \mapsto \sum_{k=0}^{r-2} p^*(b_k) \cdot \xi^k$ (degree $< r - 1$ in $\xi$). -/
def embedLower {RZ : Type} (CRZ : CommRingData RZ) {r : Nat}
    (b : BlowupComp RZ r) : ProjBundleElem RZ r :=
  fun i =>
    if h : i.val < r - 1 then
      b ⟨i.val, h⟩
    else
      CRZ.zero

/-- Equivariant blowup cohomology datum for $\pi : Y = \mathrm{Bl}_Z X \to X$ with
exceptional divisor $j : E = \mathbb{P}(N_{Z/X}) \hookrightarrow Y$ of codimension $r \ge 1$.
Captures the standard functoriality, projection formula, self-intersection formula
$j^* j_*(\alpha) = -\xi \cdot \alpha$, and Mayer–Vietoris kernel exactness. -/
structure BlowupCohomData (G RX RY RZ : Type) (r : Nat) (hr : 0 < r) where
  HX : CohomRing G RX
  HY : CohomRing G RY
  HZ : CohomRing G RZ
  same_grp_XY : HX.grp = HY.grp
  same_grp_XZ : HX.grp = HZ.grp
  chernNeg : Fin r → RZ
  chern_invariant : ∀ k : Fin r, IsGInvariant HZ (chernNeg k)
  piPull : RX → RY
  piPush : RY → RX
  jPull : RY → ProjBundleElem RZ r
  jPush : ProjBundleElem RZ r → RY
  piPull_add : ∀ x₁ x₂, piPull (HX.ring.add x₁ x₂) = HY.ring.add (piPull x₁) (piPull x₂)
  piPull_neg : ∀ x, piPull (HX.ring.neg x) = HY.ring.neg (piPull x)
  piPush_add : ∀ y₁ y₂, piPush (HY.ring.add y₁ y₂) = HX.ring.add (piPush y₁) (piPush y₂)
  piPush_neg : ∀ y, piPush (HY.ring.neg y) = HX.ring.neg (piPush y)
  jPull_add : ∀ y₁ y₂, jPull (HY.ring.add y₁ y₂) = pbAdd HZ.ring (jPull y₁) (jPull y₂)
  jPull_neg : ∀ y, jPull (HY.ring.neg y) = pbNeg HZ.ring (jPull y)
  piPull_equiv : ∀ g x, HY.pull g (piPull x) = piPull (HX.pull g x)
  piPush_equiv : ∀ g y, HX.pull g (piPush y) = piPush (HY.pull g y)
  jPull_equiv : ∀ g y, pbPull HZ g (jPull y) = jPull (HY.pull g y)
  jPush_equiv : ∀ g α, HY.pull g (jPush α) = jPush (pbPull HZ g α)
  /-- Birational projection formula $\pi_* \circ \pi^* = \mathrm{id}_{H^*(X)}$. -/
  piPush_piPull : ∀ x, piPush (piPull x) = x
  /-- Vanishing of pushforward on classes of $\xi$-degree $< r - 1$: $\pi_* j_*(\sum_{k=0}^{r-2} p^* b_k \xi^k) = 0$. -/
  piPush_jPush_lower : ∀ b : BlowupComp RZ r, piPush (jPush (embedLower HZ.ring b)) = HX.ring.zero
  /-- Self-intersection formula $j^* j_*(\alpha) = -\xi \cdot \alpha$ in $H^*(E)$. -/
  self_intersection : ∀ α : ProjBundleElem RZ r,
    jPull (jPush α) = pbNeg HZ.ring (mulXi HZ.ring hr chernNeg α)
  /-- Commutativity $j^* \circ \pi^* = p^* \circ i^*$: pullback from $X$ has zero positive $\xi$-coefficients. -/
  jPull_piPull_pos : ∀ (x : RX) (k : Fin (r - 1)),
    jPull (piPull x) ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = HZ.ring.zero
  /-- Blowup Mayer–Vietoris exactness: a class in $\ker(\pi_*)$ whose positive $\xi$-coefficients on $E$ vanish is zero. -/
  blowup_exact : ∀ y : RY,
    piPush y = HX.ring.zero →
    (∀ k : Fin (r - 1), jPull y ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = HZ.ring.zero) →
    y = HY.ring.zero

/-- The canonical injection $\Phi : \bigoplus_{i=1}^{r-1} H^{*-2i}(Z) \to H^*(Y)$
given by $\Phi(b) = j_*(\sum_{k=0}^{r-2} p^* b_k \cdot \xi^k)$. -/
def blowupPhi {G RX RY RZ : Type} {r : Nat} {hr : 0 < r}
    (D : BlowupCohomData G RX RY RZ r hr) (b : BlowupComp RZ r) : RY :=
  D.jPush (embedLower D.HZ.ring b)

/-- The canonical blowup map $\Theta : H^*(X) \times \bigoplus_{i=1}^{r-1} H^{*-2i}(Z) \to H^*(Y)$
given by $\Theta(x, b) = \pi^*(x) + \Phi(b)$. -/
def blowupTheta {G RX RY RZ : Type} {r : Nat} {hr : 0 < r}
    (D : BlowupCohomData G RX RY RZ r hr) (x : RX) (b : BlowupComp RZ r) : RY :=
  D.HY.ring.add (D.piPull x) (blowupPhi D b)

/-- The explicit complement projection $\Psi : H^*(Y) \to \bigoplus_{i=1}^{r-1} H^{*-2i}(Z)$
extracting the negative of the positive $\xi$-coefficients of $j^*(y - \pi^*(\pi_* y))$. -/
def blowupPsi {G RX RY RZ : Type} {r : Nat} {hr : 0 < r}
    (D : BlowupCohomData G RX RY RZ r hr) (y : RY) : BlowupComp RZ r :=
  fun k =>
    D.HZ.ring.neg
      (D.jPull (D.HY.ring.sub y (D.piPull (D.piPush y)))
        ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)

/-! ### Part 4: Geometric Witness 1 — Nontrivial $G$-Action on $E = \mathbb{P}^1$, Trivial on $H^*(E)$ -/

/-- The cyclic group $\mathbb{Z}/2\mathbb{Z}$ modeled on `Bool` (`false` = identity, `true` = generator $\sigma$). -/
def z2Group : GroupData Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_left_inv := by intro a; cases a <;> rfl
  mul_right_inv := by intro a; cases a <;> rfl

/-- Standard commutative ring structure on `Int`. -/
def intCommRing : CommRingData Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero

/-- Projective equivalence relation on nonzero pairs in $\mathbb{Z}^2 \setminus \{(0,0)\}$,
modeling $\mathbb{P}^1(\mathbb{Q}) \subset \mathbb{P}^1(\mathbb{C}) = E$. -/
def ProjEquiv (p q : Int × Int) : Prop :=
  p.1 * q.2 = q.1 * p.2

/-- Linear action of $G = \mathbb{Z}/2\mathbb{Z}$ on the normal fiber $N_{Z/X, 0} \cong \mathbb{C}^2$
with distinct weights $(+1, -1)$: $\sigma(u, v) = (u, -v)$. -/
def z2ActNormal (g : Bool) (p : Int × Int) : Int × Int :=
  if g then (p.1, -p.2) else p

/-- Trivial `Z/2Z`-cohomology ring $H^*(\mathrm{pt}) = \mathbb{Z}$ at the isolated fixed point $Z = \{0\}$. -/
def ptCohomZ2 : CohomRing Bool Int where
  grp := z2Group
  ring := intCommRing
  pull := fun _ x => x
  pull_one := fun _ => rfl
  pull_mul := fun _ _ _ => rfl
  pull_zero := fun _ => rfl
  pull_one_ring := fun _ => rfl
  pull_add := fun _ _ _ => rfl
  pull_neg := fun _ _ => rfl
  pull_ring_mul := fun _ _ _ => rfl

/-! ### Part 5: Geometric Witness 2 — $G$-Stable Non-Fixed Subscheme $Z = \{p_1, p_2\}$ & Trace Formula -/

/-- Product commutative ring structure on $\mathbb{Z} \times \mathbb{Z}$, modeling $H^0(\{p_1, p_2\})$. -/
def intProdRing : CommRingData (Int × Int) where
  zero := (0, 0)
  one := (1, 1)
  add := fun a b => (a.1 + b.1, a.2 + b.2)
  neg := fun a => (-a.1, -a.2)
  mul := fun a b => (a.1 * b.1, a.2 * b.2)
  add_assoc := fun a b c => by simp [Int.add_assoc]
  zero_add := fun a => by simp [Int.zero_add]
  add_zero := fun a => by simp [Int.add_zero]
  add_left_neg := fun a => by simp [Int.add_left_neg]
  add_comm := fun a b => by simp [Int.add_comm]
  mul_assoc := fun a b c => by simp [Int.mul_assoc]
  one_mul := fun a => by simp [Int.one_mul]
  mul_one := fun a => by simp [Int.mul_one]
  mul_comm := fun a b => by simp [Int.mul_comm]
  left_distrib := fun a b c => by simp [Int.mul_add]
  right_distrib := fun a b c => by simp [Int.add_mul]
  zero_mul := fun a => by simp [Int.zero_mul]
  mul_zero := fun a => by simp [Int.mul_zero]

/-- Swap action of $G = \mathbb{Z}/2\mathbb{Z}$ on $H^0(\{p_1, p_2\}) = \mathbb{Z} \times \mathbb{Z}$. -/
def swapPull (g : Bool) (a : Int × Int) : Int × Int :=
  if g then (a.2, a.1) else a

/-- Equivariant cohomology ring $H^0(\{p_1, p_2\}) = \mathbb{Z} \times \mathbb{Z}$ under the
$\mathbb{Z}/2\mathbb{Z}$ swap action. -/
def twoPtCohomZ2 : CohomRing Bool (Int × Int) where
  grp := z2Group
  ring := intProdRing
  pull := swapPull
  pull_one := fun _ => rfl
  pull_mul := by intro g h a; cases g <;> cases h <;> rfl
  pull_zero := by intro g; cases g <;> rfl
  pull_one_ring := by intro g; cases g <;> rfl
  pull_add := by intro g x y; cases g <;> rfl
  pull_neg := by intro g x; cases g <;> rfl
  pull_ring_mul := by intro g x y; cases g <;> rfl

/-- Trace of an integer matrix indexed by `Fin n`. -/
def matTrace {n : Nat} (M : Fin n → Fin n → Int) : Int :=
  finSum intCommRing (fun i : Fin n => M i i)

/-- Block-diagonal matrix representing the action of `g` on `k` copies of an `n`-dimensional
representation `M`, indexed by `Fin (k * n)` (using quotient/remainder coordinates). -/
def copiesMat (k n : Nat) (M : Fin n → Fin n → Int) : Fin (k * n) → Fin (k * n) → Int :=
  fun i j =>
    if h : 0 < n then
      if i.val / n = j.val / n then
        M ⟨i.val % n, Nat.mod_lt _ h⟩ ⟨j.val % n, Nat.mod_lt _ h⟩
      else
        0
    else
      0

/-- Direct-sum block-diagonal matrix `A ⊕ B` of size `(m + n) × (m + n)`. -/
def directSumMat {m n : Nat} (A : Fin m → Fin m → Int) (B : Fin n → Fin n → Int) :
    Fin (m + n) → Fin (m + n) → Int :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < m then 0
      else B ⟨i.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
             ⟨j.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩

/-- Identity matrix of size `n × n` over `Int`. -/
def idMat (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i.val = j.val then 1 else 0

/-- Main theorem answering MathOverflow 135865 (blowups and group actions):
1. **Equivariant Projective Bundle Ring ($H^*(E)$)**: When the Chern classes of $N_{Z/X}$ are
   $G$-invariant, `pbPull` is a contravariant group action by ring automorphisms on
   $H^*(E) = H^*(Z)[\xi]/(P(\xi))$, the hyperplane class $\xi$ and all its powers $\xi^k$ are
   $G$-invariant, $p^*$ is $G$-equivariant, $P(\xi) = 0$ holds, every element has a unique
   Leray–Hirsch expansion $\sum_{i=0}^{r-1} p^*(f_i) \xi^i$, and if $G$ acts trivially on $H^*(Z)$
   then $G$ acts trivially on all of $H^*(E)$.
2. **Equivariant Blowup Splitting ($H^*(Y) \cong H^*(X) \oplus \bigoplus_{i=1}^{r-1} H^{*-2i}(Z)$)**:
   The blowup map $\Theta(x, b) = \pi^*(x) + \Phi(b)$ is a $G$-equivariant bijection with explicit
   inverse $y \mapsto (\pi_* y, \Psi y)$, where $G$ acts on the complement $\ker(\pi_*)$ purely
   as $(r - 1)$ copies of $H^*(Z)$ via `compPull`. In particular, if $G$ acts trivially on $H^*(Z)$
   (e.g. $Z = X^G$), then $G$ acts trivially on the entire complement $\ker(\pi_*)$ and
   $g^* y - y = \pi^*(g^*(\pi_* y) - \pi_* y) \in \pi^*(H^*(X))$ for all $y \in H^*(Y)$.
3. **Geometric Witness 1 ($Z = X^G = \{0\}$, $r = 2$)**: $\mathbb{Z}/2\mathbb{Z}$ acts
   well-definedly and nontrivially on $E = \mathbb{P}^1$ (moving $[1:1]$ to $[1:-1] \ne [1:1]$),
   yet acts trivially on $H^*(E) = \mathbb{Z}[\xi]/(\xi^2)$ and on the blowup complement.
4. **Geometric Witness 2 ($G$-stable non-fixed $Z = \{p_1, p_2\}$, $r = 3$)**:
   $\mathbb{Z}/2\mathbb{Z}$ acts nontrivially on $H^*(E)$ and on the blowup complement
   $(\mathbb{Z} \times \mathbb{Z})^2$, with explicit $\pm 1$-eigenspace decomposition after
   multiplying by $2$.
5. **Equivariant Trace Formula**: On $H^*(Y) \cong H^*(X) \oplus \bigoplus_{i=1}^{r-1} H^{*-2i}(Z)$,
   $\mathrm{Tr}(g \mid H^*(Y)) = \mathrm{Tr}(g \mid H^*(X)) + (r - 1) \cdot \mathrm{Tr}(g \mid H^*(Z))$,
   which specializes for $Z = X^G$ (trivial action on $H^*(Z)$ of rank $n$) to
   $\mathrm{Tr}(g \mid H^*(X)) + (r - 1) \cdot n$. -/
theorem main :
    -- (1) Equivariant Projective Bundle Ring H*(E) = H*(Z)[xi]/(P(xi))
    (∀ (G R : Type) (H : CohomRing G R) (r : Nat) (hr : 0 < r)
      (a : Fin r → R), (∀ k, IsGInvariant H (a k)) →
      -- (1a) Contravariant group action with inverse
      (∀ f : ProjBundleElem R r, pbPull H H.grp.one f = f) ∧
      (∀ (g h : G) (f : ProjBundleElem R r), pbPull H (H.grp.mul g h) f = pbPull H h (pbPull H g f)) ∧
      (∀ (g : G) (f : ProjBundleElem R r), pbPull H (H.grp.inv g) (pbPull H g f) = f) ∧
      (∀ (g : G) (f : ProjBundleElem R r), pbPull H g (pbPull H (H.grp.inv g) f) = f) ∧
      -- (1b) Ring automorphism properties
      (∀ g, pbPull H g (pbOne H.ring r) = pbOne H.ring r) ∧
      (∀ (g : G) (f₁ f₂ : ProjBundleElem R r), pbPull H g (pbAdd H.ring f₁ f₂) = pbAdd H.ring (pbPull H g f₁) (pbPull H g f₂)) ∧
      (∀ g f₁ f₂, pbPull H g (pbMul H.ring hr a f₁ f₂) =
        pbMul H.ring hr a (pbPull H g f₁) (pbPull H g f₂)) ∧
      -- (1c) Invariance of xi and xi^k, equivariance of p*
      (∀ g, pbPull H g (xiClass H.ring hr a) = xiClass H.ring hr a) ∧
      (∀ g k, pbPull H g (xiPow H.ring hr a k) = xiPow H.ring hr a k) ∧
      (∀ g x, pbPull H g (pPull H.ring r x) = pPull H.ring r (H.pull g x)) ∧
      -- (1d) Characteristic Chern relation xi^r = sum_{k=0}^{r-1} a_k xi^k
      (xiPow H.ring hr a r =
        pbFinSum H.ring (fun k : Fin r => pbSmul H.ring (a k) (xiPow H.ring hr a k.val))) ∧
      -- (1e) Leray-Hirsch basis decomposition and uniqueness
      (∀ f : ProjBundleElem R r,
        pbFinSum H.ring (fun k : Fin r => pbSmul H.ring (f k) (xiPow H.ring hr a k.val)) = f) ∧
      (∀ f₁ f₂ : ProjBundleElem R r,
        pbFinSum H.ring (fun k : Fin r => pbSmul H.ring (f₁ k) (xiPow H.ring hr a k.val)) =
        pbFinSum H.ring (fun k : Fin r => pbSmul H.ring (f₂ k) (xiPow H.ring hr a k.val)) →
        f₁ = f₂) ∧
      -- (1f) Trivial action on H*(Z) implies trivial action on H*(E)
      (IsTrivialAction H → ∀ (g : G) (f : ProjBundleElem R r), pbPull H g f = f)) ∧
    -- (2) Equivariant Blowup Cohomology Splitting H*(Y) = H*(X) (+) (r-1) copies of H*(Z)
    (∀ (G RX RY RZ : Type) (r : Nat) (hr : 0 < r)
      (D : BlowupCohomData G RX RY RZ r hr),
      -- (2a) Two-sided inverse of Theta
      (∀ x b, D.piPush (blowupTheta D x b) = x) ∧
      (∀ x b, blowupPsi D (blowupTheta D x b) = b) ∧
      (∀ y, blowupTheta D (D.piPush y) (blowupPsi D y) = y) ∧
      -- (2b) G-equivariance of Phi, Theta, and Psi (complement acts strictly via H*(Z))
      (∀ g b, D.HY.pull g (blowupPhi D b) = blowupPhi D (compPull D.HZ g b)) ∧
      (∀ g x b, D.HY.pull g (blowupTheta D x b) =
        blowupTheta D (D.HX.pull g x) (compPull D.HZ g b)) ∧
      (∀ g y, compPull D.HZ g (blowupPsi D y) = blowupPsi D (D.HY.pull g y)) ∧
      -- (2c) Fixed-point locus case: trivial action on H*(Z) => trivial on entire complement ker(pi_*)
      (IsTrivialAction D.HZ →
        (∀ g b, D.HY.pull g (blowupPhi D b) = blowupPhi D b) ∧
        (∀ g y, D.piPush y = D.HX.ring.zero → D.HY.pull g y = y) ∧
        (∀ g y, D.HY.ring.sub (D.HY.pull g y) y =
          D.piPull (D.HX.ring.sub (D.HX.pull g (D.piPush y)) (D.piPush y))))) ∧
    -- (3) Geometric Witness 1: Z/2Z acts nontrivially on E = P^1 yet trivially on H*(E) & complement
    ((∀ g p q, ProjEquiv p q → ProjEquiv (z2ActNormal g p) (z2ActNormal g q)) ∧
      (∃ p : Int × Int, ¬ ProjEquiv (z2ActNormal true p) p) ∧
      (∀ (g : Bool) (f : ProjBundleElem Int 2), pbPull ptCohomZ2 g f = f) ∧
      (∀ (g : Bool) (b : BlowupComp Int 2), compPull ptCohomZ2 g b = b)) ∧
    -- (4) Geometric Witness 2: G-stable non-fixed Z = {p_1, p_2} (codim r = 3)
    ((∃ f : ProjBundleElem (Int × Int) 3, pbPull twoPtCohomZ2 true f ≠ f) ∧
      (∃ b : BlowupComp (Int × Int) 3, compPull twoPtCohomZ2 true b ≠ b) ∧
      (∀ b : BlowupComp (Int × Int) 3,
        let bPlus : BlowupComp (Int × Int) 3 := fun i => intProdRing.add (b i) (compPull twoPtCohomZ2 true b i)
        let bMinus : BlowupComp (Int × Int) 3 := fun i => intProdRing.sub (b i) (compPull twoPtCohomZ2 true b i)
        compPull twoPtCohomZ2 true bPlus = bPlus ∧
        (∀ i, compPull twoPtCohomZ2 true bMinus i = intProdRing.neg (bMinus i)) ∧
        (∀ i, intProdRing.add (bPlus i) (bMinus i) = intProdRing.add (b i) (b i)))) ∧
    -- (5) Equivariant Trace Formula: Tr(g | H*(Y)) = Tr(g | H*(X)) + (r - 1) * Tr(g | H*(Z))
    ((∀ (m n k : Nat) (AX : Fin m → Fin m → Int) (AZ : Fin n → Fin n → Int),
        matTrace (directSumMat AX (copiesMat k n AZ)) =
          matTrace AX + (k : Int) * matTrace AZ) ∧
      (∀ (m n k : Nat) (AX : Fin m → Fin m → Int),
        matTrace (directSumMat AX (copiesMat k n (idMat n))) =
          matTrace AX + (k : Int) * (n : Int))) := by
  sorry

end OMA.S_mo_135865
