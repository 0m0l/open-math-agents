import Mathlib.Init

/-!
# Self-Dual Equations Elliptic Complex (`mo-272663`)

Formalizes from first principles the Atiyah–Hitchin–Singer / Freed–Uhlenbeck self-dual
deformation complex on an oriented Riemannian 4-manifold $M$ with principal $SU(2)$-bundle $\eta$:
$$0 \longrightarrow \Omega^0(\mathrm{ad}\,\eta) \xrightarrow{\;d_A\;} \Omega^1(\mathrm{ad}\,\eta)
  \xrightarrow{\;d_A^-\;} \Omega^2_-(\mathrm{ad}\,\eta) \longrightarrow 0$$
and its Atiyah–Singer index computation across four pillars:

1. **4D Exterior Algebra, Hodge Star, and $\Lambda^2 = \Lambda^2_+ \oplus \Lambda^2_-$ Splitting**:
   Explicit 4D wedge product $\wedge : \Lambda^1 \times \Lambda^1 \to \Lambda^2$, Hodge star
   $\star : \Lambda^2 \to \Lambda^2$ with $\star^2 = \mathrm{id}$, orthogonal projectors
   $P_\pm = \frac{1}{2}(\mathrm{id} \pm \star)$, and the explicit 3D isomorphism
   $(\pi_-, \iota_-)$ between $\Lambda^2_-$ and $R^3$.
2. **Ellipticity via Exactness of the Principal Symbol Complex**:
   For every covector $\xi \in R^4$ with invertible squared norm $\|\xi\|^2 = \sum_i \xi_i^2$,
   the principal symbol sequence
   $0 \to R \xrightarrow{\sigma_0(\xi)} R^4 \xrightarrow{\sigma_1(\xi)} R^3 \to 0$
   (with $\sigma_0(\xi)(f) = f \xi$ and $\sigma_1(\xi)(\alpha) = \pi_-(\xi \wedge \alpha)$)
   is a cochain complex ($\sigma_1 \circ \sigma_0 = 0$) admitting an explicit Hodge-theoretic
   contracting homotopy $(h_1(\xi), h_2(\xi))$ satisfying $h_1 \circ \sigma_0 = \mathrm{id}$,
   $\sigma_0 \circ h_1 + h_2 \circ \sigma_1 = \mathrm{id}$, and $\sigma_1 \circ h_2 = \mathrm{id}$.
3. **Curvature Obstruction ($d_A^- \circ d_A = 0 \iff F_A^- = 0$), $\mathfrak{su}(2)$ Center,
   and Linearization $d_1 P = d_A^-$**:
   For any connection $A$ on an abstract Lie-algebra-valued de Rham complex with curvature
   $d_A^1 \circ d_A^0 = \mathrm{ad}_{F_A}$, $(P_- \circ d_A^1 \circ d_A^0)(s) = \mathrm{ad}_{F_A^-}(s)$,
   and for $\mathfrak{su}(2) \cong (R^3, \times)$ the center is trivial so $d_A^- \circ d_A = 0$
   iff $F_A^- = 0$; moreover, linearizing $F_{A + t a}^- = F_A^- + t\,d_A^- a + t^2 (a \wedge a)^-$
   yields the Freed–Uhlenbeck differential $d_1 P(a) = d_A^- a$.
4. **Atiyah–Singer Topological Index via Truncated Formal Power Series in $(x_1, x_2)$**:
   Working in the truncated polynomial ring $R[x_1, x_2]/\mathfrak{m}^5$ over any commutative ring
   $R$ with $2$ and $3$ invertible:
   - $\mathrm{ch}(\Lambda^0 - \Lambda^1 + \Lambda^2_-) = (1 - e^{x_1})(1 - e^{-x_2}) + (1 - e^{-x_1})(1 - e^{x_2})$;
   - $\mathrm{ch}(\Lambda^0 - \Lambda^1 + \Lambda^2_-) \cdot \mathrm{Td}(TM \otimes \mathbb{C})
      = x_1 x_2 \cdot (-2 + \frac{1}{2} x_1 x_2 - \frac{1}{6}(x_1^2 + x_2^2)) \pmod{\mathfrak{m}^5}$;
   - For a rank-2 $SU(2)$-bundle $E = L \oplus L^{-1}$ ($c_1 = 0$, $c_2 = -y^2$),
     $\mathrm{ch}(\mathrm{ad}\,\eta \otimes \mathbb{C}) = \mathrm{ch}(E)\,\mathrm{ch}(E^*) - 1 = 3 - 4 c_2$;
   - Combining with Gauss–Bonnet $\chi = e[M] = 2 - 2 b_1 + b_2^+ + b_2^-$ and Hirzebruch
     signature $\sigma = \frac{1}{3} p_1[M] = b_2^+ - b_2^-$ gives the Atiyah–Hitchin–Singer index
     $\mathrm{ind}(D_A) = 3(1 - b_1 + b_2^-) + 8 c_2(\eta)[M] = 3(1 - b_1 + b_2^-) - 8 k$
     (with $k = -c_2(\eta)[M]$ for self-dual instantons) and expected moduli dimension
     $8k - 3(1 - b_1 + b_2^-)$.
-/

namespace OMA.S_mo_272663

/-! ### Section 1: Commutative Ring with `1/2` and `1/3` -/

structure CRingInv6 (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv2 : R
  inv3 : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  two_mul_inv2 : mul (add one one) inv2 = one
  three_mul_inv3 : mul (add (add one one) one) inv3 = one

def subR {R : Type} (rR : CRingInv6 R) (a b : R) : R :=
  rR.add a (rR.neg b)

def natR {R : Type} (rR : CRingInv6 R) : Nat → R
  | 0 => rR.zero
  | n + 1 => rR.add (natR rR n) rR.one

def intR {R : Type} (rR : CRingInv6 R) : Int → R
  | Int.ofNat n => natR rR n
  | Int.negSucc n => rR.neg (natR rR (n + 1))

/-! ### Section 2: 4D Exterior Algebra, Hodge Star, and $\Lambda^2 = \Lambda^2_+ \oplus \Lambda^2_-$ -/

/-- A 1-form (or covector) in $\Lambda^1(R^4) \cong R^4$. -/
structure Form1 (R : Type) where
  f0 : R
  f1 : R
  f2 : R
  f3 : R

/-- A 2-form in $\Lambda^2(R^4) \cong R^6$ in basis $(e_{01}, e_{02}, e_{03}, e_{12}, e_{13}, e_{23})$. -/
structure Form2 (R : Type) where
  w01 : R
  w02 : R
  w03 : R
  w12 : R
  w13 : R
  w23 : R

/-- A 3-component vector in $R^3$ (used for $\Lambda^2_-$ and for $\mathfrak{su}(2)$). -/
structure Vec3 (R : Type) where
  v0 : R
  v1 : R
  v2 : R

def form1Add {R : Type} (rR : CRingInv6 R) (u v : Form1 R) : Form1 R :=
  ⟨rR.add u.f0 v.f0, rR.add u.f1 v.f1, rR.add u.f2 v.f2, rR.add u.f3 v.f3⟩

def form1Smul {R : Type} (rR : CRingInv6 R) (c : R) (u : Form1 R) : Form1 R :=
  ⟨rR.mul c u.f0, rR.mul c u.f1, rR.mul c u.f2, rR.mul c u.f3⟩

def form1Dot {R : Type} (rR : CRingInv6 R) (u v : Form1 R) : R :=
  rR.add (rR.add (rR.mul u.f0 v.f0) (rR.mul u.f1 v.f1))
         (rR.add (rR.mul u.f2 v.f2) (rR.mul u.f3 v.f3))

def form2Add {R : Type} (rR : CRingInv6 R) (a b : Form2 R) : Form2 R :=
  ⟨rR.add a.w01 b.w01, rR.add a.w02 b.w02, rR.add a.w03 b.w03,
   rR.add a.w12 b.w12, rR.add a.w13 b.w13, rR.add a.w23 b.w23⟩

def form2Neg {R : Type} (rR : CRingInv6 R) (a : Form2 R) : Form2 R :=
  ⟨rR.neg a.w01, rR.neg a.w02, rR.neg a.w03, rR.neg a.w12, rR.neg a.w13, rR.neg a.w23⟩

def form2Smul {R : Type} (rR : CRingInv6 R) (c : R) (a : Form2 R) : Form2 R :=
  ⟨rR.mul c a.w01, rR.mul c a.w02, rR.mul c a.w03,
   rR.mul c a.w12, rR.mul c a.w13, rR.mul c a.w23⟩

/-- Exterior wedge product $\wedge : \Lambda^1(R^4) \times \Lambda^1(R^4) \to \Lambda^2(R^4)$. -/
def wedge11 {R : Type} (rR : CRingInv6 R) (u v : Form1 R) : Form2 R :=
  ⟨subR rR (rR.mul u.f0 v.f1) (rR.mul u.f1 v.f0),
   subR rR (rR.mul u.f0 v.f2) (rR.mul u.f2 v.f0),
   subR rR (rR.mul u.f0 v.f3) (rR.mul u.f3 v.f0),
   subR rR (rR.mul u.f1 v.f2) (rR.mul u.f2 v.f1),
   subR rR (rR.mul u.f1 v.f3) (rR.mul u.f3 v.f1),
   subR rR (rR.mul u.f2 v.f3) (rR.mul u.f3 v.f2)⟩

/-- Hodge star operator $\star : \Lambda^2(R^4) \to \Lambda^2(R^4)$. -/
def hodgeStar2 {R : Type} (rR : CRingInv6 R) (w : Form2 R) : Form2 R :=
  ⟨w.w23, rR.neg w.w13, w.w12, w.w03, rR.neg w.w02, w.w01⟩

/-- Self-dual projector $P_+ = \frac{1}{2}(\mathrm{id} + \star) : \Lambda^2 \to \Lambda^2_+$. -/
def projSD {R : Type} (rR : CRingInv6 R) (w : Form2 R) : Form2 R :=
  form2Smul rR rR.inv2 (form2Add rR w (hodgeStar2 rR w))

/-- Anti-self-dual projector $P_- = \frac{1}{2}(\mathrm{id} - \star) : \Lambda^2 \to \Lambda^2_-$. -/
def projASD {R : Type} (rR : CRingInv6 R) (w : Form2 R) : Form2 R :=
  form2Smul rR rR.inv2 (form2Add rR w (form2Neg rR (hodgeStar2 rR w)))

/-- Coordinates of the anti-self-dual part $\pi_- : \Lambda^2(R^4) \to R^3$. -/
def piASD {R : Type} (rR : CRingInv6 R) (w : Form2 R) : Vec3 R :=
  ⟨rR.mul rR.inv2 (subR rR w.w01 w.w23),
   rR.mul rR.inv2 (rR.add w.w02 w.w13),
   rR.mul rR.inv2 (subR rR w.w03 w.w12)⟩

/-- Embedding of anti-self-dual coordinates $\iota_- : R^3 \hookrightarrow \Lambda^2_-(R^4) \subset \Lambda^2(R^4)$. -/
def iotaASD {R : Type} (rR : CRingInv6 R) (b : Vec3 R) : Form2 R :=
  ⟨b.v0, b.v1, b.v2, rR.neg b.v2, b.v1, rR.neg b.v0⟩

/-- Interior product $\iota_\xi : \Lambda^2(R^4) \to \Lambda^1(R^4)$. -/
def interior12 {R : Type} (rR : CRingInv6 R) (xi : Form1 R) (w : Form2 R) : Form1 R :=
  ⟨rR.neg (rR.add (rR.add (rR.mul xi.f1 w.w01) (rR.mul xi.f2 w.w02)) (rR.mul xi.f3 w.w03)),
   subR rR (rR.mul xi.f0 w.w01) (rR.add (rR.mul xi.f2 w.w12) (rR.mul xi.f3 w.w13)),
   subR rR (rR.add (rR.mul xi.f0 w.w02) (rR.mul xi.f1 w.w12)) (rR.mul xi.f3 w.w23),
   rR.add (rR.add (rR.mul xi.f0 w.w03) (rR.mul xi.f1 w.w13)) (rR.mul xi.f2 w.w23)⟩

/-! ### Section 3: Principal Symbol Complex and Contracting Homotopy -/

/-- Principal symbol $\sigma_0(\xi) : \Lambda^0 \to \Lambda^1$ of $d$. -/
def sym0 {R : Type} (rR : CRingInv6 R) (xi : Form1 R) (f : R) : Form1 R :=
  form1Smul rR f xi

/-- Principal symbol $\sigma_1(\xi) : \Lambda^1 \to \Lambda^2_-$ of $d_- = P_- \circ d$. -/
def sym1 {R : Type} (rR : CRingInv6 R) (xi : Form1 R) (alpha : Form1 R) : Vec3 R :=
  piASD rR (wedge11 rR xi alpha)

/-- First contracting homotopy map $h_1(\xi) : \Lambda^1 \to \Lambda^0$. -/
def symHomotopy1 {R : Type} (rR : CRingInv6 R) (xi : Form1 R) (normSqInv : R) (alpha : Form1 R) : R :=
  rR.mul normSqInv (form1Dot rR xi alpha)

/-- Second contracting homotopy map $h_2(\xi) : \Lambda^2_- \to \Lambda^1$. -/
def symHomotopy2 {R : Type} (rR : CRingInv6 R) (xi : Form1 R) (normSqInv : R) (beta : Vec3 R) : Form1 R :=
  form1Smul rR (rR.mul (rR.add rR.one rR.one) normSqInv) (interior12 rR xi (iotaASD rR beta))

/-! ### Section 4: Covariant Exterior Derivative, Curvature Obstruction & Linearization $d_1 P$ -/

/-- Cross product on $R^3 \cong \mathfrak{su}(2)$. -/
def su2Bracket {R : Type} (rR : CRingInv6 R) (u v : Vec3 R) : Vec3 R :=
  ⟨subR rR (rR.mul u.v1 v.v2) (rR.mul u.v2 v.v1),
   subR rR (rR.mul u.v2 v.v0) (rR.mul u.v0 v.v2),
   subR rR (rR.mul u.v0 v.v1) (rR.mul u.v1 v.v0)⟩

/-- Abstract gauge-theoretic connection data on a graded $\mathrm{ad}\,\eta$-valued complex
$\Omega^0 \xrightarrow{d_A^0} \Omega^1 \xrightarrow{d_A^1} \Omega^2$ with anti-self-dual
projector $P_- : \Omega^2 \to \Omega^2$, curvature action $\mathrm{ad}_{F_A}$, and quadratic
perturbation $F_{A + t a} = F_A + t\,d_A^1 a + t^2\,Q(a, a)$. -/
structure GaugeConnection {R : Type} (rR : CRingInv6 R) where
  O0 : Type
  O1 : Type
  O2 : Type
  add2 : O2 → O2 → O2
  smul2 : R → O2 → O2
  dA0 : O0 → O1
  dA1 : O1 → O2
  Pminus : O2 → O2
  Pminus_add : ∀ x y, Pminus (add2 x y) = add2 (Pminus x) (Pminus y)
  Pminus_smul : ∀ c x, Pminus (smul2 c x) = smul2 c (Pminus x)
  adF : O0 → O2
  adFminus : O0 → O2
  dA_sq : ∀ s, dA1 (dA0 s) = adF s
  Pminus_adF : ∀ s, Pminus (adF s) = adFminus s
  F0 : O2
  quadCurv : O1 → O2
  perturbedCurv : R → O1 → O2
  perturbedCurv_eq : ∀ t a,
    perturbedCurv t a =
      add2 (add2 F0 (smul2 t (dA1 a))) (smul2 (rR.mul t t) (quadCurv a))

/-! ### Section 5: Truncated Formal Power Series $R[x_1, x_2]/\mathfrak{m}^5$ and Atiyah–Singer Index -/

/-- Truncated bivariate polynomial in $(x_1, x_2)$ of total degree $\le 4$. -/
structure Poly2Deg4 (R : Type) where
  c00 : R
  c10 : R
  c01 : R
  c20 : R
  c11 : R
  c02 : R
  c30 : R
  c21 : R
  c12 : R
  c03 : R
  c40 : R
  c31 : R
  c22 : R
  c13 : R
  c04 : R

def p2Add {R : Type} (rR : CRingInv6 R) (p q : Poly2Deg4 R) : Poly2Deg4 R :=
  ⟨rR.add p.c00 q.c00, rR.add p.c10 q.c10, rR.add p.c01 q.c01,
   rR.add p.c20 q.c20, rR.add p.c11 q.c11, rR.add p.c02 q.c02,
   rR.add p.c30 q.c30, rR.add p.c21 q.c21, rR.add p.c12 q.c12, rR.add p.c03 q.c03,
   rR.add p.c40 q.c40, rR.add p.c31 q.c31, rR.add p.c22 q.c22, rR.add p.c13 q.c13, rR.add p.c04 q.c04⟩

def p2Neg {R : Type} (rR : CRingInv6 R) (p : Poly2Deg4 R) : Poly2Deg4 R :=
  ⟨rR.neg p.c00, rR.neg p.c10, rR.neg p.c01,
   rR.neg p.c20, rR.neg p.c11, rR.neg p.c02,
   rR.neg p.c30, rR.neg p.c21, rR.neg p.c12, rR.neg p.c03,
   rR.neg p.c40, rR.neg p.c31, rR.neg p.c22, rR.neg p.c13, rR.neg p.c04⟩

def p2Sub {R : Type} (rR : CRingInv6 R) (p q : Poly2Deg4 R) : Poly2Deg4 R :=
  p2Add rR p (p2Neg rR q)

def p2Const {R : Type} (rR : CRingInv6 R) (c : R) : Poly2Deg4 R :=
  ⟨c, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero,
   rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero⟩

/-- Truncated Cauchy product in $R[x_1, x_2]/\mathfrak{m}^5$. -/
def p2Mul {R : Type} (rR : CRingInv6 R) (p q : Poly2Deg4 R) : Poly2Deg4 R :=
  let a := rR.add
  let m := rR.mul
  { c00 := m p.c00 q.c00
    c10 := a (m p.c00 q.c10) (m p.c10 q.c00)
    c01 := a (m p.c00 q.c01) (m p.c01 q.c00)
    c20 := a (a (m p.c00 q.c20) (m p.c10 q.c10)) (m p.c20 q.c00)
    c11 := a (a (a (m p.c00 q.c11) (m p.c10 q.c01)) (m p.c01 q.c10)) (m p.c11 q.c00)
    c02 := a (a (m p.c00 q.c02) (m p.c01 q.c01)) (m p.c02 q.c00)
    c30 := a (a (a (m p.c00 q.c30) (m p.c10 q.c20)) (m p.c20 q.c10)) (m p.c30 q.c00)
    c21 := a (a (a (a (a (m p.c00 q.c21) (m p.c10 q.c11)) (m p.c01 q.c20))
                    (m p.c20 q.c01)) (m p.c11 q.c10)) (m p.c21 q.c00)
    c12 := a (a (a (a (a (m p.c00 q.c12) (m p.c10 q.c02)) (m p.c01 q.c11))
                    (m p.c11 q.c01)) (m p.c02 q.c10)) (m p.c12 q.c00)
    c03 := a (a (a (m p.c00 q.c03) (m p.c01 q.c02)) (m p.c02 q.c01)) (m p.c03 q.c00)
    c40 := a (a (a (a (m p.c00 q.c40) (m p.c10 q.c30)) (m p.c20 q.c20)) (m p.c30 q.c10)) (m p.c40 q.c00)
    c31 := a (a (a (a (a (a (a (m p.c00 q.c31) (m p.c10 q.c21)) (m p.c01 q.c30))
                          (m p.c20 q.c11)) (m p.c11 q.c20)) (m p.c30 q.c01)) (m p.c21 q.c10)) (m p.c31 q.c00)
    c22 := a (a (a (a (a (a (a (a (m p.c00 q.c22) (m p.c10 q.c12)) (m p.c01 q.c21))
                            (m p.c20 q.c02)) (m p.c11 q.c11)) (m p.c02 q.c20))
                        (m p.c21 q.c01)) (m p.c12 q.c10)) (m p.c22 q.c00)
    c13 := a (a (a (a (a (a (a (m p.c00 q.c13) (m p.c10 q.c03)) (m p.c01 q.c12))
                          (m p.c11 q.c02)) (m p.c02 q.c11)) (m p.c12 q.c01)) (m p.c03 q.c10)) (m p.c13 q.c00)
    c04 := a (a (a (a (m p.c00 q.c04) (m p.c01 q.c03)) (m p.c02 q.c02)) (m p.c03 q.c01)) (m p.c04 q.c00) }

/-- Truncated exponential $e^{a x_1 + b x_2} = \sum_{k=0}^{4} \frac{(a x_1 + b x_2)^k}{k!} \in R[x_1, x_2]/\mathfrak{m}^5$. -/
def p2ExpLin {R : Type} (rR : CRingInv6 R) (a b : R) : Poly2Deg4 R :=
  let lin : Poly2Deg4 R :=
    ⟨rR.zero, a, b, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero,
     rR.zero, rR.zero, rR.zero, rR.zero, rR.zero⟩
  let sq := p2Mul rR lin lin
  let cu := p2Mul rR sq lin
  let qu := p2Mul rR cu lin
  let inv6 := rR.mul rR.inv2 rR.inv3
  let inv24 := rR.mul (rR.mul rR.inv2 rR.inv2) inv6
  let sc (c : R) (p : Poly2Deg4 R) : Poly2Deg4 R := p2Mul rR (p2Const rR c) p
  p2Add rR (p2Add rR (p2Add rR (p2Add rR (p2Const rR rR.one) lin) (sc rR.inv2 sq)) (sc inv6 cu))
           (sc inv24 qu)

/-- Truncated Todd series $\mathrm{Td}(a x_1 + b x_2) = 1 + \frac{1}{2} t + \frac{1}{12} t^2 + b_4 t^4$
with arbitrary degree-4 coefficient $b_4$ (demonstrating $b_4$ drops out in 4D). -/
def p2ToddLin {R : Type} (rR : CRingInv6 R) (b4 a b : R) : Poly2Deg4 R :=
  let lin : Poly2Deg4 R :=
    ⟨rR.zero, a, b, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero,
     rR.zero, rR.zero, rR.zero, rR.zero, rR.zero⟩
  let sq := p2Mul rR lin lin
  let qu := p2Mul rR sq sq
  let inv12 := rR.mul (rR.mul rR.inv2 rR.inv2) rR.inv3
  let sc (c : R) (p : Poly2Deg4 R) : Poly2Deg4 R := p2Mul rR (p2Const rR c) p
  p2Add rR (p2Add rR (p2Add rR (p2Const rR rR.one) (sc rR.inv2 lin)) (sc inv12 sq)) (sc b4 qu)

/-- Chern character of the untwisted self-dual symbol $\Lambda^0 - \Lambda^1 + \Lambda^2_-$
in terms of Chern roots $\pm x_1, \pm x_2$ of $TM \otimes \mathbb{C}$. -/
def chSelfDualSymbol {R : Type} (rR : CRingInv6 R) : Poly2Deg4 R :=
  let e1 := p2ExpLin rR rR.one rR.zero
  let em1 := p2ExpLin rR (rR.neg rR.one) rR.zero
  let e2 := p2ExpLin rR rR.zero rR.one
  let em2 := p2ExpLin rR rR.zero (rR.neg rR.one)
  let e1m2 := p2ExpLin rR rR.one (rR.neg rR.one)
  let e2m1 := p2ExpLin rR (rR.neg rR.one) rR.one
  let lambda0 := p2Const rR rR.one
  let lambda1 := p2Add rR (p2Add rR e1 em1) (p2Add rR e2 em2)
  let lambda2m := p2Add rR (p2Const rR rR.one) (p2Add rR e1m2 e2m1)
  p2Add rR (p2Sub rR lambda0 lambda1) lambda2m

/-- Complexified tangent bundle Todd class $\mathrm{Td}(TM \otimes \mathbb{C}) =
\mathrm{Td}(x_1)\,\mathrm{Td}(-x_1)\,\mathrm{Td}(x_2)\,\mathrm{Td}(-x_2)$. -/
def tdComplexTangent {R : Type} (rR : CRingInv6 R) (b4 : R) : Poly2Deg4 R :=
  p2Mul rR
    (p2Mul rR (p2ToddLin rR b4 rR.one rR.zero) (p2ToddLin rR b4 (rR.neg rR.one) rR.zero))
    (p2Mul rR (p2ToddLin rR b4 rR.zero rR.one) (p2ToddLin rR b4 rR.zero (rR.neg rR.one)))

/-- Characteristic class $e = x_1 x_2$ in $R[x_1, x_2]/\mathfrak{m}^5$. -/
def p2Euler {R : Type} (rR : CRingInv6 R) : Poly2Deg4 R :=
  ⟨rR.zero, rR.zero, rR.zero, rR.zero, rR.one, rR.zero,
   rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero⟩

/-- Characteristic class $p_1 = x_1^2 + x_2^2$ in $R[x_1, x_2]/\mathfrak{m}^5$. -/
def p2Pontryagin1 {R : Type} (rR : CRingInv6 R) : Poly2Deg4 R :=
  ⟨rR.zero, rR.zero, rR.zero, rR.one, rR.zero, rR.one,
   rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero, rR.zero⟩

/-- Truncated cohomology of a 4-manifold $H^{\text{even}}(M; R) = R \oplus H^2 \oplus H^4$
represented by degree-0 and degree-4 pieces (since $c_1(\mathrm{ad}\,\eta) = 0$ and the
untwisted AHS class has zero $H^2$ component). -/
structure CohomEven4 (R : Type) where
  deg0 : R
  deg4 : R

def cohomMul {R : Type} (rR : CRingInv6 R) (a b : CohomEven4 R) : CohomEven4 R :=
  ⟨rR.mul a.deg0 b.deg0, rR.add (rR.mul a.deg0 b.deg4) (rR.mul a.deg4 b.deg0)⟩

/-- Chern character of a rank-2 $SU(2)$-bundle $E$ with $c_1 = 0$, $c_2 = c_2(E)$:
$\mathrm{ch}(E) = 2 - c_2(E) \in H^0 \oplus H^4$. -/
def chSU2Fund {R : Type} (rR : CRingInv6 R) (c2 : R) : CohomEven4 R :=
  ⟨rR.add rR.one rR.one, rR.neg c2⟩

/-- Complexified adjoint Chern character $\mathrm{ch}(\mathrm{ad}\,\eta \otimes \mathbb{C})
= \mathrm{ch}(E)\,\mathrm{ch}(E^*) - 1$. -/
def chSU2Adjoint {R : Type} (rR : CRingInv6 R) (c2 : R) : CohomEven4 R :=
  let prod := cohomMul rR (chSU2Fund rR c2) (chSU2Fund rR c2)
  ⟨subR rR prod.deg0 rR.one, prod.deg4⟩

/-- The reduced untwisted Atiyah–Singer class $-2 + \frac{1}{2} e - \frac{1}{6} p_1 \in H^0 \oplus H^4$
extracted from dividing $\mathrm{ch}(\Lambda^0 - \Lambda^1 + \Lambda^2_-)\,\mathrm{Td}(TM \otimes \mathbb{C})$
by $e = x_1 x_2$. -/
def ahsUntwistedClass {R : Type} (rR : CRingInv6 R) (eVal p1Val : R) : CohomEven4 R :=
  ⟨rR.neg (rR.add rR.one rR.one),
   subR rR (rR.mul rR.inv2 eVal) (rR.mul (rR.mul rR.inv2 rR.inv3) p1Val)⟩

/-! ### Main Theorem -/

theorem main :
    -- Pillar 1: 4D Hodge star involution, SD/ASD projectors, and 3D ASD isomorphism
    (∀ (R : Type) (rR : CRingInv6 R) (w : Form2 R) (b : Vec3 R),
      hodgeStar2 rR (hodgeStar2 rR w) = w ∧
      projSD rR (projSD rR w) = projSD rR w ∧
      projASD rR (projASD rR w) = projASD rR w ∧
      hodgeStar2 rR (projSD rR w) = projSD rR w ∧
      hodgeStar2 rR (projASD rR w) = form2Neg rR (projASD rR w) ∧
      form2Add rR (projSD rR w) (projASD rR w) = w ∧
      piASD rR (iotaASD rR b) = b ∧
      iotaASD rR (piASD rR w) = projASD rR w) ∧
    -- Pillar 2: Principal symbol complex exactness (ellipticity via contracting homotopy)
    (∀ (R : Type) (rR : CRingInv6 R) (xi : Form1 R) (normSqInv : R),
      rR.mul (form1Dot rR xi xi) normSqInv = rR.one →
      (∀ f : R, sym1 rR xi (sym0 rR xi f) = ⟨rR.zero, rR.zero, rR.zero⟩) ∧
      (∀ f : R, symHomotopy1 rR xi normSqInv (sym0 rR xi f) = f) ∧
      (∀ alpha : Form1 R,
        form1Add rR
          (sym0 rR xi (symHomotopy1 rR xi normSqInv alpha))
          (symHomotopy2 rR xi normSqInv (sym1 rR xi alpha)) = alpha) ∧
      (∀ beta : Vec3 R,
        sym1 rR xi (symHomotopy2 rR xi normSqInv beta) = beta)) ∧
    -- Pillar 3: Curvature obstruction d_A^- o d_A = 0 <=> ad_{F_A^-} = 0, trivial center of su(2),
    -- and linearization d_1 P = d_A^-
    (∀ (R : Type) (rR : CRingInv6 R),
      (∀ (G : GaugeConnection rR) (s : G.O0), G.Pminus (G.dA1 (G.dA0 s)) = G.adFminus s) ∧
      (∀ w : Vec3 R,
        (∀ s : Vec3 R, su2Bracket rR w s = ⟨rR.zero, rR.zero, rR.zero⟩) ↔
          w = ⟨rR.zero, rR.zero, rR.zero⟩) ∧
      (∀ (G : GaugeConnection rR) (t : R) (a : G.O1),
        G.Pminus (G.perturbedCurv t a) =
          G.add2 (G.add2 (G.Pminus G.F0) (G.smul2 t (G.Pminus (G.dA1 a))))
                 (G.smul2 (rR.mul t t) (G.Pminus (G.quadCurv a))))) ∧
    -- Pillar 4: Atiyah-Singer formal power series derivation of the AHS index 3(1 - b1 + b2^-) - 8k
    (∀ (R : Type) (rR : CRingInv6 R) (b4 : R),
      let e1 := p2ExpLin rR rR.one rR.zero
      let em1 := p2ExpLin rR (rR.neg rR.one) rR.zero
      let e2 := p2ExpLin rR rR.zero rR.one
      let em2 := p2ExpLin rR rR.zero (rR.neg rR.one)
      let oneP := p2Const rR rR.one
      -- 4a: Exact factorization of ch(Lambda^0 - Lambda^1 + Lambda^2_-)
      chSelfDualSymbol rR =
        p2Add rR (p2Mul rR (p2Sub rR oneP e1) (p2Sub rR oneP em2))
                 (p2Mul rR (p2Sub rR oneP em1) (p2Sub rR oneP e2)) ∧
      -- 4b: Exact Atiyah-Singer integrand identity ch(symbol) * Td(TM_C) = e * (-2 + e/2 - p1/6)
      p2Mul rR (chSelfDualSymbol rR) (tdComplexTangent rR b4) =
        p2Mul rR (p2Euler rR)
          (p2Add rR (p2Const rR (rR.neg (rR.add rR.one rR.one)))
            (p2Sub rR (p2Mul rR (p2Const rR rR.inv2) (p2Euler rR))
                      (p2Mul rR (p2Const rR (rR.mul rR.inv2 rR.inv3)) (p2Pontryagin1 rR)))) ∧
      -- 4c: Adjoint SU(2) Chern character ch(ad eta_C) = 3 - 4 c2
      (∀ c2 : R,
        chSU2Adjoint rR c2 = ⟨natR rR 3, rR.neg (rR.mul (natR rR 4) c2)⟩) ∧
      -- 4d: Twisted AHS topological index in terms of Betti numbers and instanton charge k = -c2
      (∀ (b1 b2p b2m k : Int),
        let chi := intR rR (2 - 2 * b1 + b2p + b2m)
        let sig := intR rR (b2p - b2m)
        let p1Val := rR.mul (natR rR 3) sig
        let c2Val := rR.neg (intR rR k)
        (cohomMul rR (chSU2Adjoint rR c2Val) (ahsUntwistedClass rR chi p1Val)).deg4 =
          intR rR (3 * (1 - b1 + b2m) - 8 * k))) := by
  sorry

end OMA.S_mo_272663
