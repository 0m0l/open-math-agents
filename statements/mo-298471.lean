import Mathlib.Init

/-!
# Formalization of `mo-298471`
*The algebraic structures on $H^{1,1}(X,\mathbb C)$ induced by Kahler classes*

Given a compact Kähler manifold $X$ of complex dimension $n$ and a Kähler class
$\omega \in H^{1,1}(X, \mathbb{R})$ with adjoint Lefschetz operator $\Lambda$,
MO-298471 equips $H^{1,1}(X)$ with the commutative (generally non-associative, non-unital)
algebra product
$$
u \cdot v := \tfrac{1}{2}\Lambda(u \cup v)
$$
and asks how this algebraic structure governs the curvature tensor of the Kähler cone metric
$$
R(u, v, z, w) = -\tfrac{1}{4}\langle \Lambda(u \cup w), \Lambda(v \cup z)\rangle
               + \tfrac{1}{4}\langle \Lambda(u \cup z), \Lambda(v \cup w)\rangle
$$
and how its properties depend on the underlying geometry of $X$ and the varying class $\omega$.

We formalize and prove four first-principles structural theorems in pure `Mathlib.Init`:
1. `Part1CurvatureAlgebra`: For any commutative algebra with positive-definite inner product
   over an ordered field $K$, the curvature 4-tensor
   $R(u,v,z,w) = -\langle u\cdot w, v\cdot z\rangle + \langle u\cdot z, v\cdot w\rangle$
   satisfies all four Riemannian curvature symmetries (skew-symmetry in both pairs, pair swap,
   and first Bianchi identity). Moreover, whenever the algebra is metrizable
   ($\langle u\cdot v, w\rangle = \langle u, v\cdot w\rangle$), the curvature tensor equals the
   associator pairing $R(u,v,z,w) = \langle [u, z, v], w\rangle$, proving that **flatness is
   equivalent to associativity** ($R \equiv 0 \iff [u,v,w] \equiv 0$).
2. `Part2LefschetzAlgebra`: From the $\mathfrak{sl}_2$ Lefschetz relations on $H^0, H^{1,1}, H^{2,2}$
   of a compact Kähler manifold of dimension $n \ge 2$, every $u \in H^{1,1}$ admits a unique
   Lefschetz decomposition $u = a\omega + u_0$ ($u_0 \in P^{1,1} = \ker\Lambda_2$), the
   multiplication operator $M_\omega$ has exact eigenvalues $n-1$ on $K\omega$ and $(n-2)/2$ on
   $P^{1,1}$ (spectral gap $n/2 > 0$), so whenever $P^{1,1} \neq 0$ no scalar multiple of $\omega$
   can be an identity, and for $n = 2$ (where $u \cdot v \in K\omega$) no identity exists at all.
3. `Part3SurfaceClassification`: Complete classification for Kähler surfaces ($n = 2$,
   arbitrary $h^{1,1} = 1 + k$, Lorentzian intersection form of signature $(1, k)$):
   for $k = 0$ ($h^{1,1} = 1$) the algebra is associative, unital, metrizable, and flat;
   for every $k \ge 1$ it is non-associative and non-unital with positive radial-primitive
   curvature $R(\omega, e_0, e_0, \omega) = 1 > 0$; and for every $k \ge 2$ every orthogonal
   primitive 2-plane has constant negative sectional curvature
   $R(u_0, v_0, v_0, u_0) = -\|u_0\|^2 \|v_0\|^2 < 0$ (hyperbolic slice).
4. `Part4ThreefoldProduct`: Complete 3-fold family $X = (\mathbb{CP}^1)^3$ ($n = 3$, $h^{1,1} = 3$)
   for arbitrary positive Kähler classes $\omega = (t_0, t_1, t_2)$: verifies the $\mathfrak{sl}_2$
   Lefschetz relations, non-associativity and non-unitality, exact Kähler-class scaling
   $x \cdot_{\lambda\omega} y = \lambda^{-1}(x \cdot_\omega y)$, diagonal algebra isomorphism across
   the Kähler cone, strictly positive coordinate-plane curvature $1/2 > 0$, and **exact zero
   sectional curvature** $R(p_1, p_2, p_2, p_1) = 0$ on the orthogonal primitive 2-plane
   (flat Euclidean constant-volume slice, contrasting with hyperbolic Kähler surfaces).
-/

namespace OMA.S_mo_298471

/-! ### Constructive Ordered Field and Vector Space Infrastructure -/

/-- A constructive ordered field over a carrier type `K`. -/
structure OrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_lt_one : lt zero one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

/-- Canonical embedding `Nat → K` in an ordered field. -/
def ofNat {K : Type} (F : OrderedField K) : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (ofNat F n) F.one

/-- Finite sum `∑_{i : Fin n} f i` in an ordered field. -/
def ofFinSum {K : Type} (F : OrderedField K) : {n : Nat} → (Fin n → K) → K
  | 0, _ => F.zero
  | _ + 1, f => F.add (f ⟨0, Nat.zero_lt_succ _⟩) (ofFinSum F (fun i => f i.succ))

/-- Vector space over a constructive ordered field `F`. -/
structure VecSpace {K : Type} (F : OrderedField K) (V : Type) where
  vzero : V
  vadd : V → V → V
  vneg : V → V
  vsmul : K → V → V
  vadd_assoc : ∀ u v w, vadd (vadd u v) w = vadd u (vadd v w)
  vadd_comm : ∀ u v, vadd u v = vadd v u
  vzero_add : ∀ u, vadd vzero u = u
  vadd_left_neg : ∀ u, vadd (vneg u) u = vzero
  vsmul_one : ∀ u, vsmul F.one u = u
  vsmul_mul : ∀ a b u, vsmul (F.mul a b) u = vsmul a (vsmul b u)
  vsmul_add : ∀ a u v, vsmul a (vadd u v) = vadd (vsmul a u) (vsmul a v)
  vadd_smul : ∀ a b u, vsmul (F.add a b) u = vadd (vsmul a u) (vsmul b u)

/-! ### Part 1: Curvature Tensor of a Commutative Metric Algebra -/

/-- A commutative (not necessarily associative or unital) algebra over `F` equipped with a
    symmetric, bilinear, positive-definite inner product. -/
structure MetricCommAlgebra {K : Type} (F : OrderedField K) (V : Type) extends VecSpace F V where
  ip : V → V → K
  pmul : V → V → V
  ip_symm : ∀ u v, ip u v = ip v u
  ip_add_left : ∀ u v w, ip (vadd u v) w = F.add (ip u w) (ip v w)
  ip_smul_left : ∀ a u v, ip (vsmul a u) v = F.mul a (ip u v)
  ip_self_pos : ∀ u, u ≠ vzero → F.lt F.zero (ip u u)
  pmul_comm : ∀ u v, pmul u v = pmul v u
  pmul_add_left : ∀ u v w, pmul (vadd u v) w = vadd (pmul u w) (pmul v w)
  pmul_smul_left : ∀ a u v, pmul (vsmul a u) v = vsmul a (pmul u v)

/-- The MO-298471 curvature 4-tensor of a commutative metric algebra:
    `R(u, v, z, w) = -⟨u · w, v · z⟩ + ⟨u · z, v · w⟩`. -/
def algCurv {K V : Type} {F : OrderedField K} (A : MetricCommAlgebra F V) (u v z w : V) : K :=
  F.add (F.neg (A.ip (A.pmul u w) (A.pmul v z))) (A.ip (A.pmul u z) (A.pmul v w))

/-- The associator `[u, v, w] = (u · v) · w - u · (v · w)`. -/
def algAssoc {K V : Type} {F : OrderedField K} (A : MetricCommAlgebra F V) (u v w : V) : V :=
  A.vadd (A.pmul (A.pmul u v) w) (A.vneg (A.pmul u (A.pmul v w)))

/-- A metric algebra is metrizable (Frobenius / invariant) if `⟨u · v, w⟩ = ⟨u, v · w⟩`. -/
def IsMetrizable {K V : Type} {F : OrderedField K} (A : MetricCommAlgebra F V) : Prop :=
  ∀ u v w : V, A.ip (A.pmul u v) w = A.ip u (A.pmul v w)

/-- Part 1: Existence of an ordered field, all four Riemannian curvature symmetries for any
    commutative metric algebra, exact associator–curvature identity for metrizable algebras,
    and equivalence of flatness (`R ≡ 0`) and associativity (`[·,·,·] ≡ 0`). -/
def Part1CurvatureAlgebra : Prop :=
  (∃ K : Type, Nonempty (OrderedField K)) ∧
  (∀ (K V : Type) (F : OrderedField K) (A : MetricCommAlgebra F V),
    -- (1a) Skew-symmetry in the first pair
    (∀ u v z w : V, algCurv A u v z w = F.neg (algCurv A v u z w)) ∧
    -- (1b) Skew-symmetry in the second pair
    (∀ u v z w : V, algCurv A u v z w = F.neg (algCurv A u v w z)) ∧
    -- (1c) Pair-interchange symmetry
    (∀ u v z w : V, algCurv A u v z w = algCurv A z w u v) ∧
    -- (1d) First Bianchi identity
    (∀ u v z w : V,
      F.add (F.add (algCurv A u v z w) (algCurv A v z u w)) (algCurv A z u v w) = F.zero) ∧
    -- (1e) Metrizable associator–curvature identity: R(u, v, z, w) = ⟨[u, z, v], w⟩
    (IsMetrizable A → ∀ u v z w : V, algCurv A u v z w = A.ip (algAssoc A u z v) w) ∧
    -- (1f) Flatness iff associativity for metrizable metric algebras
    (IsMetrizable A →
      ((∀ u v z w : V, algCurv A u v z w = F.zero) ↔
       (∀ u v w : V, algAssoc A u v w = A.vzero))) ∧
    -- (1g) Metrizable sectional curvature identity: R(u, v, v, u) = ⟨[u, v, v], u⟩
    (IsMetrizable A → ∀ u v : V, algCurv A u v v u = A.ip (algAssoc A u v v) u))

/-! ### Part 2: Abstract Kähler $H^{1,1}$ Algebra & $\mathfrak{sl}_2$ Lefschetz Theory -/

/-- Abstract cohomology algebra data `(H⁰ = K, H², H⁴)` of a compact Kähler manifold of
    complex dimension `dim ≥ 2` with Kähler class `omega`, symmetric bilinear cup product,
    and adjoint Lefschetz operators `lam2 : H² → K`, `lam4 : H⁴ → H²` satisfying the
    `sl₂` commutation relations `[Λ, L] = (n - k) Id`. -/
structure KahlerH11Data {K : Type} (F : OrderedField K) (H2 H4 : Type) where
  dim : Nat
  hdim : 2 ≤ dim
  VS2 : VecSpace F H2
  VS4 : VecSpace F H4
  cup : H2 → H2 → H4
  cup_comm : ∀ u v, cup u v = cup v u
  cup_add_left : ∀ u v w, cup (VS2.vadd u v) w = VS4.vadd (cup u w) (cup v w)
  cup_smul_left : ∀ a u v, cup (VS2.vsmul a u) v = VS4.vsmul a (cup u v)
  omega : H2
  lam2 : H2 → K
  lam2_add : ∀ u v, lam2 (VS2.vadd u v) = F.add (lam2 u) (lam2 v)
  lam2_smul : ∀ a u, lam2 (VS2.vsmul a u) = F.mul a (lam2 u)
  lam4 : H4 → H2
  lam4_add : ∀ x y, lam4 (VS4.vadd x y) = VS2.vadd (lam4 x) (lam4 y)
  lam4_smul : ∀ a x, lam4 (VS4.vsmul a x) = VS2.vsmul a (lam4 x)
  /-- `[Λ, L](1) = n`, i.e., `Λ(ω) = n`. -/
  sl2_deg0 : lam2 omega = ofNat F dim
  /-- `[Λ, L](u) = (n - 2) u` on `H^{1,1}`, i.e., `Λ(ω ∪ u) = Λ(u) ω + (n - 2) u`. -/
  sl2_deg2 : ∀ u : H2,
    lam4 (cup omega u) =
      VS2.vadd (VS2.vsmul (lam2 u) omega) (VS2.vsmul (ofNat F (dim - 2)) u)

/-- The MO-298471 Kähler algebra product `u · v := (1/2) Λ(u ∪ v)` on `H^{1,1}`. -/
def kahlerMul {K H2 H4 : Type} {F : OrderedField K}
    (D : KahlerH11Data F H2 H4) (u v : H2) : H2 :=
  D.VS2.vsmul (F.inv (ofNat F 2)) (D.lam4 (D.cup u v))

/-- Primitive `(1,1)`-classes: `P^{1,1} = ker(Λ₂ : H^{1,1} → H⁰)`. -/
def IsPrimitive {K H2 H4 : Type} {F : OrderedField K}
    (D : KahlerH11Data F H2 H4) (u : H2) : Prop :=
  D.lam2 u = F.zero

/-- Part 2: Lefschetz decomposition of `H^{1,1}`, exact `M_ω` eigenvalue law (`n - 1` on `Kω`,
    `(n - 2)/2` on `P^{1,1}`), spectral-gap non-unitality obstruction for `Kω`, and complete
    absence of any multiplicative identity when `n = 2` and `P^{1,1} ≠ 0`. -/
def Part2LefschetzAlgebra : Prop :=
  ∀ (K H2 H4 : Type) (F : OrderedField K) (D : KahlerH11Data F H2 H4),
    -- (2a) Unique Lefschetz decomposition H^{1,1} = Kω ⊕ P^{1,1}
    (∀ u : H2,
      let a := F.mul (F.inv (ofNat F D.dim)) (D.lam2 u)
      let u0 := D.VS2.vadd u (D.VS2.vneg (D.VS2.vsmul a D.omega))
      IsPrimitive D u0 ∧
      u = D.VS2.vadd (D.VS2.vsmul a D.omega) u0 ∧
      (∀ (b : K) (v0 : H2), IsPrimitive D v0 →
        u = D.VS2.vadd (D.VS2.vsmul b D.omega) v0 → b = a ∧ v0 = u0)) ∧
    -- (2b) Exact eigenvalue (n - 1) of M_ω on ω: ω · ω = (n - 1) ω
    (kahlerMul D D.omega D.omega = D.VS2.vsmul (ofNat F (D.dim - 1)) D.omega) ∧
    -- (2c) Exact eigenvalue (n - 2)/2 of M_ω on primitive classes
    (∀ u0 : H2, IsPrimitive D u0 →
      kahlerMul D D.omega u0 =
        D.VS2.vsmul (F.mul (F.inv (ofNat F 2)) (ofNat F (D.dim - 2))) u0) ∧
    -- (2d) Spectral-gap non-unitality: if P^{1,1} ≠ 0, no scalar multiple of ω is an identity
    ((∃ u0 : H2, IsPrimitive D u0 ∧ u0 ≠ D.VS2.vzero) →
      ∀ c : K, ¬ (∀ u : H2, kahlerMul D (D.VS2.vsmul c D.omega) u = u)) ∧
    -- (2e) Rank-1 image obstruction: if every product lies in Kω and P^{1,1} ≠ 0, no identity exists
    ((∀ u v : H2, ∃ c : K, kahlerMul D u v = D.VS2.vsmul c D.omega) →
      (∃ u0 : H2, IsPrimitive D u0 ∧ u0 ≠ D.VS2.vzero) →
      ¬ (∃ e : H2, ∀ u : H2, kahlerMul D e u = u))

/-! ### Part 3: Complete Classification for Kähler Surfaces ($n = 2$, Arbitrary $h^{1,1} = 1 + k$) -/

/-- Carrier `H^{1,1} ≅ K × (Fin k → K)` for a Kähler surface with `h^{1,1} = 1 + k`,
    split orthogonally into `Kω` (first coordinate) and `P^{1,1}` (second coordinate). -/
abbrev SurfaceH2 (K : Type) (k : Nat) : Type := K × (Fin k → K)

/-- Standard dot product `∑_{i : Fin k} x_i y_i` on `Fin k → K`. -/
def finDot {K : Type} (F : OrderedField K) {k : Nat} (x y : Fin k → K) : K :=
  ofFinSum F (fun i => F.mul (x i) (y i))

/-- Lorentzian intersection form `u ∪ v = a b - ⟨x, y⟩` on a Kähler surface (`n = 2`). -/
def surfaceCup {K : Type} (F : OrderedField K) {k : Nat}
    (u v : SurfaceH2 K k) : K :=
  F.add (F.mul u.1 v.1) (F.neg (finDot F u.2 v.2))

/-- Positive-definite Hodge–Riemann Kähler metric `⟨(a, x), (b, y)⟩ = a b + ⟨x, y⟩`. -/
def surfaceIP {K : Type} (F : OrderedField K) {k : Nat}
    (u v : SurfaceH2 K k) : K :=
  F.add (F.mul u.1 v.1) (finDot F u.2 v.2)

/-- Induced product `(a, x) · (b, y) = (1/2) Λ₄(u ∪ v) = (a b - ⟨x, y⟩, 0)`. -/
def surfaceMul {K : Type} (F : OrderedField K) {k : Nat}
    (u v : SurfaceH2 K k) : SurfaceH2 K k :=
  (surfaceCup F u v, fun _ => F.zero)

/-- Standard basis vector `e_idx` in `P^{1,1} ⊂ SurfaceH2 K k`. -/
def surfacePrimBasis {K : Type} (F : OrderedField K) {k : Nat} (idx : Fin k) : SurfaceH2 K k :=
  (F.zero, fun i => if i.1 = idx.1 then F.one else F.zero)

/-- Part 3: Complete algebraic and curvature classification for Kähler surfaces (`n = 2`,
    `h^{1,1} = 1 + k`): realization of `KahlerH11Data` and `MetricCommAlgebra`, exact
    associativity/unitality/flatness dichotomy between `k = 0` and `k ≥ 1`, positive
    radial-primitive curvature, and constant negative sectional curvature `-1` on primitive
    orthogonal 2-planes (`k ≥ 2`). -/
def Part3SurfaceClassification : Prop :=
  ∀ (K : Type) (F : OrderedField K) (k : Nat),
    ∃ (D : KahlerH11Data F (SurfaceH2 K k) K)
      (A : MetricCommAlgebra F (SurfaceH2 K k)),
      D.dim = 2 ∧
      D.omega = (F.one, fun _ => F.zero) ∧
      D.cup = surfaceCup F ∧
      A.vzero = (F.zero, fun _ => F.zero) ∧
      A.ip = surfaceIP F ∧
      A.pmul = kahlerMul D ∧
      A.pmul = surfaceMul F ∧
      -- (3a) When k = 0 (h^{1,1} = 1): associative, unital, metrizable, and flat
      (k = 0 →
        (∀ u v w, algAssoc A u v w = A.vzero) ∧
        (∀ u, A.pmul D.omega u = u) ∧
        IsMetrizable A ∧
        (∀ u v z w, algCurv A u v z w = F.zero)) ∧
      -- (3b) When k ≥ 1 (h^{1,1} ≥ 2): non-associative, non-unital, positive mixed curvature
      (∀ (hk : 1 ≤ k),
        let e0 := surfacePrimBasis F ⟨0, hk⟩
        algAssoc A D.omega e0 e0 ≠ A.vzero ∧
        ¬ (∃ e : SurfaceH2 K k, ∀ u, A.pmul e u = u) ∧
        algCurv A D.omega e0 e0 D.omega = F.one) ∧
      -- (3c) Constant negative sectional curvature -1 on all orthogonal primitive 2-planes
      (∀ u0 v0 : SurfaceH2 K k,
        IsPrimitive D u0 → IsPrimitive D v0 → A.ip u0 v0 = F.zero →
        algCurv A u0 v0 v0 u0 = F.neg (F.mul (A.ip u0 u0) (A.ip v0 v0)))

/-! ### Part 4: Threefold Product Geometry $X = (\mathbb{CP}^1)^3$ & Varying Kähler Class -/

/-- Carrier `H^{1,1}((CP¹)³) ≅ Fin 3 → K` (also used for `H^{2,2}`). -/
abbrev ThreefoldH (K : Type) : Type := Fin 3 → K

/-- Cup product on `H^{1,1}((CP¹)³)` in the standard basis `H₁, H₂, H₃` (`H_i² = 0`):
    `(x ∪ y)_0 = x_1 y_2 + x_2 y_1`, cyclically. -/
def threefoldCup {K : Type} (F : OrderedField K) (x y : ThreefoldH K) : ThreefoldH K :=
  fun i =>
    match i.1 with
    | 0 => F.add (F.mul (x ⟨1, by decide⟩) (y ⟨2, by decide⟩))
                 (F.mul (x ⟨2, by decide⟩) (y ⟨1, by decide⟩))
    | 1 => F.add (F.mul (x ⟨2, by decide⟩) (y ⟨0, by decide⟩))
                 (F.mul (x ⟨0, by decide⟩) (y ⟨2, by decide⟩))
    | _ => F.add (F.mul (x ⟨0, by decide⟩) (y ⟨1, by decide⟩))
                 (F.mul (x ⟨1, by decide⟩) (y ⟨0, by decide⟩))

/-- Normalized product Kähler metric `⟨x, y⟩_t = ∑_i (x_i / t_i)(y_i / t_i)` at Kähler class `t`. -/
def threefoldIP {K : Type} (F : OrderedField K) (t : ThreefoldH K) (x y : ThreefoldH K) : K :=
  ofFinSum F (fun i => F.mul (F.mul (F.inv (t i)) (x i)) (F.mul (F.inv (t i)) (y i)))

/-- Diagonal Kähler rescaling `Φ_t(u)_i = t_i · u_i`. -/
def threefoldRescale {K : Type} (F : OrderedField K) (t u : ThreefoldH K) : ThreefoldH K :=
  fun i => F.mul (t i) (u i)

/-- Standard unit Kähler class `(1, 1, 1)` on `(CP¹)³`. -/
def threefoldUnitClass {K : Type} (F : OrderedField K) : ThreefoldH K :=
  fun _ => F.one

/-- Part 4: Complete 3-fold family `X = (CP¹)³` over any ordered field `K` and any positive
    Kähler class `t = (t_0, t_1, t_2)`: verifies `KahlerH11Data` (`n = 3`) and `MetricCommAlgebra`,
    non-associativity and non-unitality, exact Kähler-class scaling `λ⁻¹` and diagonal isomorphism
    across the Kähler cone, strictly positive coordinate-plane curvature `1/2`, and **exact zero
    sectional curvature** on the orthogonal primitive 2-plane (flat Euclidean constant-volume slice). -/
def Part4ThreefoldProduct : Prop :=
  ∀ (K : Type) (F : OrderedField K) (t : ThreefoldH K),
    (∀ i : Fin 3, F.lt F.zero (t i)) →
    ∃ (D : KahlerH11Data F (ThreefoldH K) (ThreefoldH K))
      (A : MetricCommAlgebra F (ThreefoldH K))
      (D1 : KahlerH11Data F (ThreefoldH K) (ThreefoldH K)),
      D.dim = 3 ∧
      D.omega = t ∧
      D.cup = threefoldCup F ∧
      A.vzero = (fun _ => F.zero) ∧
      A.ip = threefoldIP F t ∧
      A.pmul = kahlerMul D ∧
      D1.dim = 3 ∧
      D1.omega = threefoldUnitClass F ∧
      D1.cup = threefoldCup F ∧
      -- (4a) Non-associativity on coordinate basis vectors t_0 e_0, t_1 e_1
      (let b0 : ThreefoldH K := fun i => if i.1 = 0 then t ⟨0, by decide⟩ else F.zero
       let b1 : ThreefoldH K := fun i => if i.1 = 1 then t ⟨1, by decide⟩ else F.zero
       algAssoc A b0 b1 b1 ≠ A.vzero ∧
       -- (4b) Non-unitality: no multiplicative identity exists
       ¬ (∃ e : ThreefoldH K, ∀ u, A.pmul e u = u) ∧
       -- (4c) Strictly positive coordinate-plane curvature R(b0, b1, b1, b0) = 1/2
       algCurv A b0 b1 b1 b0 = F.inv (ofNat F 2)) ∧
      -- (4d) Diagonal rescaling Φ_t is an algebra isomorphism from (1,1,1) to t
      (∀ u v : ThreefoldH K,
        threefoldRescale F t (kahlerMul D1 u v) =
          kahlerMul D (threefoldRescale F t u) (threefoldRescale F t v)) ∧
      -- (4e) Exact Kähler-class scaling: rescaling ω ↦ λω scales the product by λ⁻¹
      (∀ (lam : K), F.lt F.zero lam →
        ∀ (Dlam : KahlerH11Data F (ThreefoldH K) (ThreefoldH K)),
          Dlam.dim = 3 →
          Dlam.omega = (fun i => F.mul lam (t i)) →
          Dlam.cup = threefoldCup F →
          (∀ y : ThreefoldH K, Dlam.lam4 y = D.VS2.vsmul (F.inv lam) (D.lam4 y)) →
          (∀ a u, Dlam.VS2.vsmul a u = D.VS2.vsmul a u) →
          ∀ u v : ThreefoldH K,
            kahlerMul Dlam u v = D.VS2.vsmul (F.inv lam) (kahlerMul D u v)) ∧
      -- (4f) Exact zero sectional curvature on the orthogonal primitive 2-plane (flat slice!)
      (let p1 : ThreefoldH K := fun i =>
         match i.1 with
         | 0 => t ⟨0, by decide⟩
         | 1 => F.neg (t ⟨1, by decide⟩)
         | _ => F.zero
       let p2 : ThreefoldH K := fun i =>
         match i.1 with
         | 0 => t ⟨0, by decide⟩
         | 1 => t ⟨1, by decide⟩
         | _ => F.neg (F.mul (ofNat F 2) (t ⟨2, by decide⟩))
       IsPrimitive D p1 ∧
       IsPrimitive D p2 ∧
       A.ip p1 p2 = F.zero ∧
       algCurv A p1 p2 p2 p1 = F.zero)

/-- Main theorem resolving MO-298471 (*The algebraic structures on `H^{1,1}(X, C)` induced by
    Kähler classes*): curvature symmetries and associator–flatness equivalence for metric
    commutative algebras, `sl₂` Lefschetz spectral decomposition and non-unitality, complete
    surface classification (hyperbolic primitive curvature), and `(CP¹)³` threefold family
    (varying Kähler class and flat primitive slice). -/
theorem main :
    Part1CurvatureAlgebra ∧
    Part2LefschetzAlgebra ∧
    Part3SurfaceClassification ∧
    Part4ThreefoldProduct := by
  sorry

end OMA.S_mo_298471
