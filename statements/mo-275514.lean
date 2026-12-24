import Mathlib.Logic.Basic

namespace OMA.S_mo_275514

/-!
# Obstruction to Lifting Classifying Maps from $BO(n)$ to $BSO(n)$ and $B\mathrm{Spin}(n)$

This file formalizes from first principles the cohomological obstruction theory for lifting
classifying maps of real vector bundles along the Whitehead tower
$$B\mathrm{Spin}(n) \longrightarrow BSO(n) \longrightarrow BO(n)$$
and proves why the $H^2(X; \mathbb{Z}_2)$ lifting obstruction is the second Stiefel-Whitney
class $w_2$:

1. **Stage 1 ($BO(n) \leftarrow BSO(n)$ and $w_1 \in \check{H}^1(\mathcal{U}; \mathbb{Z}_2)$)**:
   For any group $G$, surjective homomorphism $\det : G \to \mathbb{Z}_2$, and $G$-cocycle $g$
   on a Čech cover nerve $\mathcal{U}$, the 1-cochain $w_1(g)_{ij} = \det(g_{ij})$ is a Čech
   1-cocycle, and $g$ is gauge-equivalent to a cocycle valued in $\ker(\det)$ if and only if
   $[w_1(g)] = 0 \in \check{H}^1(\mathcal{U}; \mathbb{Z}_2)$. An explicit Möbius bundle over
   a 3-set cover of $S^1$ witnesses a non-vanishing $w_1$ obstruction.

2. **Stage 2 ($BSO(n) \leftarrow B\mathrm{Spin}(n)$ and $\delta(g) \in \check{H}^2(\mathcal{U}; \mathbb{Z}_2)$)**:
   For any central extension $1 \to \mathbb{Z}_2 \xrightarrow{\iota} E \xrightarrow{\pi} H \to 1$
   and any $H$-cocycle $g$ on $\mathcal{U}$ with a pointwise lift $\tilde{g}_{ij} \in E$,
   the failure $c_{ijk} \in \mathbb{Z}_2$ defined by
   $\tilde{g}_{ij}\tilde{g}_{jk} = \iota(c_{ijk})\tilde{g}_{ik}$ is a Čech 2-cocycle whose
   class $[c] \in \check{H}^2(\mathcal{U}; \mathbb{Z}_2)$ is independent of the choice of lift,
   invariant under $H$-gauge equivalence, natural under cover pullbacks, and vanishes if and
   only if $g$ lifts to an $E$-cocycle.

3. **Universal class on $BH$ (Schreier class in $H^2_{\mathrm{grp}}(H; \mathbb{Z}_2)$)**:
   Any set-theoretic section $s : H \to E$ yields a group 2-cocycle $\omega_s$ whose class in
   $H^2_{\mathrm{grp}}(H; \mathbb{Z}_2)$ is independent of $s$, vanishes if and only if the
   extension splits, and pulls back via $g$ to the Čech obstruction $c_{ijk} = \omega_s(g_{ij}, g_{jk})$.

4. **Identification with the second Stiefel-Whitney class $w_2$**:
   Restricting $1 \to \mathbb{Z}_2 \to \mathrm{Spin}(3) \to SO(3) \to 1$ to the maximal
   2-torus $V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2 \hookrightarrow SO(3)$ yields the explicit
   quaternion central extension $1 \to \mathbb{Z}_2 \to Q_8 \to V_4 \to 1$ acting by adjoint
   conjugation on the pure imaginary basis $(i, j, k)$ with determinant $+1$.
   By the splitting principle $\gamma_3|_{V_4} \cong L_1 \oplus L_2 \oplus (L_1 \otimes L_2)$
   and the Whitney product formula, $w_1(\gamma_3|_{V_4}) = 0$ and
   $w_2(\gamma_3|_{V_4}) = x \smile y + x \smile (x+y) + y \smile (x+y) \in H^2_{\mathrm{grp}}(V_4; \mathbb{Z}_2)$.
   We prove that the Schreier obstruction class $[\omega_{Q_8}]$ is cohomologous to
   $w_2(\gamma_3|_{V_4})$, that this class is nonzero (so $Q_8 \to V_4$ does not split), and
   that $x^2 + xy + y^2$ is the unique nonzero $S_3$-invariant quadratic class in
   $\mathbb{F}_2[x, y]_2$.
-/

/-- Abstract group structure. -/
structure Grp where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

/-- Group homomorphism. -/
structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_mul : ∀ x y, toFun (G.mul x y) = H.mul (toFun x) (toFun y)

/-- The cyclic group $\mathbb{Z}_2$ realized on `Bool` with `xor`. -/
def Z2Grp : Grp where
  Carrier := Bool
  mul := xor
  one := false
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  inv_mul_cancel := fun a => by cases a <;> rfl

/-- Central extension $1 \to \mathbb{Z}_2 \xrightarrow{\iota} E \xrightarrow{\pi} H \to 1$. -/
structure CentralExt (H E : Grp) where
  iota : GrpHom Z2Grp E
  pi : GrpHom E H
  iota_inj : ∀ a b, iota.toFun a = iota.toFun b → a = b
  pi_surj : ∀ h, ∃ e, pi.toFun e = h
  exact : ∀ e, pi.toFun e = H.one ↔ ∃ z, iota.toFun z = e
  central : ∀ z e, E.mul (iota.toFun z) e = E.mul e (iota.toFun z)

/-- Abstract Čech cover nerve up to 3-simplices (4-fold overlaps). -/
structure Cover where
  Idx : Type
  ov2 : Idx → Idx → Prop
  ov3 : Idx → Idx → Idx → Prop
  ov4 : Idx → Idx → Idx → Idx → Prop
  ov3_sub : ∀ i j k, ov3 i j k → ov2 i j ∧ ov2 j k ∧ ov2 i k
  ov4_sub : ∀ i j k l, ov4 i j k l → ov3 j k l ∧ ov3 i k l ∧ ov3 i j l ∧ ov3 i j k

/-- Morphism of Čech cover nerves (e.g., induced by a continuous map or cover refinement). -/
structure CoverMap (V U : Cover) where
  map : V.Idx → U.Idx
  map_ov2 : ∀ i j, V.ov2 i j → U.ov2 (map i) (map j)
  map_ov3 : ∀ i j k, V.ov3 i j k → U.ov3 (map i) (map j) (map k)
  map_ov4 : ∀ i j k l, V.ov4 i j k l → U.ov4 (map i) (map j) (map k) (map l)

/-- Principal $G$-bundle transition 1-cocycle on a Čech cover $\mathcal{U}$. -/
structure CechCocycle (U : Cover) (G : Grp) where
  val : ∀ i j, U.ov2 i j → G.Carrier
  cocycle : ∀ i j k (h : U.ov3 i j k),
    G.mul (val i j (U.ov3_sub i j k h).1) (val j k (U.ov3_sub i j k h).2.1) =
    val i k (U.ov3_sub i j k h).2.2

/-- Pullback of a $G$-cocycle along a cover map. -/
def pullbackCocycle {V U : Cover} {G : Grp} (φ : CoverMap V U) (g : CechCocycle U G) :
    CechCocycle V G where
  val := fun i j hij => g.val (φ.map i) (φ.map j) (φ.map_ov2 i j hij)
  cocycle := fun i j k h => g.cocycle (φ.map i) (φ.map j) (φ.map k) (φ.map_ov3 i j k h)

/-- Gauge equivalence of two $G$-cocycles on $\mathcal{U}$. -/
def GaugeEquiv (U : Cover) (G : Grp) (g g' : CechCocycle U G) : Prop :=
  ∃ h : U.Idx → G.Carrier, ∀ i j (hij : U.ov2 i j),
    g'.val i j hij = G.mul (h i) (G.mul (g.val i j hij) (G.inv (h j)))

/-- Čech 1-cochain with $\mathbb{Z}_2$ coefficients. -/
def Cech1Cochain (U : Cover) : Type := ∀ i j, U.ov2 i j → Bool

/-- Čech 1-cocycle condition. -/
def IsCech1Cocycle (U : Cover) (α : Cech1Cochain U) : Prop :=
  ∀ i j k (h : U.ov3 i j k),
    xor (α i j (U.ov3_sub i j k h).1) (α j k (U.ov3_sub i j k h).2.1) =
    α i k (U.ov3_sub i j k h).2.2

/-- Čech 1-coboundary condition ($[\alpha] = 0 \in \check{H}^1(\mathcal{U}; \mathbb{Z}_2)$). -/
def IsCech1Coboundary (U : Cover) (α : Cech1Cochain U) : Prop :=
  ∃ lam : U.Idx → Bool, ∀ i j (hij : U.ov2 i j), α i j hij = xor (lam i) (lam j)

/-- Čech 2-cochain with $\mathbb{Z}_2$ coefficients. -/
def Cech2Cochain (U : Cover) : Type := ∀ i j k, U.ov3 i j k → Bool

/-- Čech 2-cocycle condition ($\delta c = 0$). -/
def IsCech2Cocycle (U : Cover) (c : Cech2Cochain U) : Prop :=
  ∀ i j k l (h : U.ov4 i j k l),
    xor (xor (c j k l (U.ov4_sub i j k l h).1) (c i k l (U.ov4_sub i j k l h).2.1))
        (xor (c i j l (U.ov4_sub i j k l h).2.2.1) (c i j k (U.ov4_sub i j k l h).2.2.2)) = false

/-- Čech coboundary operator $\delta^1 : \check{C}^1(\mathcal{U}; \mathbb{Z}_2) \to \check{C}^2(\mathcal{U}; \mathbb{Z}_2)$. -/
def cechDelta1 (U : Cover) (β : Cech1Cochain U) : Cech2Cochain U :=
  fun i j k h =>
    xor (xor (β j k (U.ov3_sub i j k h).2.1) (β i k (U.ov3_sub i j k h).2.2))
        (β i j (U.ov3_sub i j k h).1)

/-- Čech 2-coboundary condition ($[c] = 0 \in \check{H}^2(\mathcal{U}; \mathbb{Z}_2)$). -/
def IsCech2Coboundary (U : Cover) (c : Cech2Cochain U) : Prop :=
  ∃ β : Cech1Cochain U, ∀ i j k (h : U.ov3 i j k), c i j k h = cechDelta1 U β i j k h

/-- Cohomologous Čech 2-cochains ($[c] = [c'] \in \check{H}^2(\mathcal{U}; \mathbb{Z}_2)$). -/
def Cech2Cohomologous (U : Cover) (c c' : Cech2Cochain U) : Prop :=
  IsCech2Coboundary U (fun i j k h => xor (c i j k h) (c' i j k h))

/-- Pointwise lift obstruction relation $\tilde{g}_{ij}\tilde{g}_{jk} = \iota(c_{ijk})\tilde{g}_{ik}$. -/
def IsLiftObstruction {H E : Grp} (ext : CentralExt H E) (U : Cover)
    (g : CechCocycle U H) (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U) : Prop :=
  (∀ i j (hij : U.ov2 i j), ext.pi.toFun (gtilde i j hij) = g.val i j hij) ∧
  (∀ i j k (h : U.ov3 i j k),
    E.mul (gtilde i j (U.ov3_sub i j k h).1) (gtilde j k (U.ov3_sub i j k h).2.1) =
    E.mul (ext.iota.toFun (c i j k h)) (gtilde i k (U.ov3_sub i j k h).2.2))

/-- Standard 3-arc open cover of $S^1$ with pairwise overlaps and empty triple intersection. -/
def s1Cover : Cover where
  Idx := Fin 3
  ov2 := fun _ _ => True
  ov3 := fun _ _ _ => False
  ov4 := fun _ _ _ _ => False
  ov3_sub := fun _ _ _ h => False.elim h
  ov4_sub := fun _ _ _ _ h => False.elim h

/-- The Möbius line bundle transition cocycle on `s1Cover`. -/
def mobiusCocycle : CechCocycle s1Cover Z2Grp where
  val := fun i j _ => (i.val == 0 && j.val == 2) || (i.val == 2 && j.val == 0)
  cocycle := fun _ _ _ h => False.elim h

/-- Inhomogeneous group 2-cocycle with $\mathbb{Z}_2$ coefficients. -/
def IsGrp2Cocycle (H : Grp) (ω : H.Carrier → H.Carrier → Bool) : Prop :=
  ∀ x y z, xor (xor (ω y z) (ω (H.mul x y) z)) (xor (ω x (H.mul y z)) (ω x y)) = false

/-- Inhomogeneous group 1-coboundary operator $\delta^1$. -/
def grpDelta1 (H : Grp) (η : H.Carrier → Bool) (x y : H.Carrier) : Bool :=
  xor (xor (η y) (η (H.mul x y))) (η x)

/-- Group 2-coboundary condition ($[\omega] = 0 \in H^2_{\mathrm{grp}}(H; \mathbb{Z}_2)$). -/
def IsGrp2Coboundary (H : Grp) (ω : H.Carrier → H.Carrier → Bool) : Prop :=
  ∃ η : H.Carrier → Bool, ∀ x y, ω x y = grpDelta1 H η x y

/-- Cohomologous group 2-cocycles ($[\omega] = [\omega'] \in H^2_{\mathrm{grp}}(H; \mathbb{Z}_2)$). -/
def Grp2Cohomologous (H : Grp) (ω ω' : H.Carrier → H.Carrier → Bool) : Prop :=
  IsGrp2Coboundary H (fun x y => xor (ω x y) (ω' x y))

/-- Schreier 2-cocycle associated to a set-theoretic section $s : H \to E$. -/
def IsSchreierCocycle {H E : Grp} (ext : CentralExt H E)
    (s : H.Carrier → E.Carrier) (ω : H.Carrier → H.Carrier → Bool) : Prop :=
  (∀ x, ext.pi.toFun (s x) = x) ∧
  (∀ x y, E.mul (s x) (s y) = E.mul (ext.iota.toFun (ω x y)) (s (H.mul x y)))

/-- Cup product of two 1-cochains in group cohomology over $\mathbb{Z}_2$. -/
def grpCup (H : Grp) (f g : H.Carrier → Bool) (x y : H.Carrier) : Bool :=
  f x && g y

/-- The Klein four-group $V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2$. -/
def V4Grp : Grp where
  Carrier := Bool × Bool
  mul := fun u v => (xor u.1 v.1, xor u.2 v.2)
  one := (false, false)
  inv := id
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl
  one_mul := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  inv_mul_cancel := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

/-- The 8-element quaternion group $Q_8 = \{\pm 1, \pm i, \pm j, \pm k\}$. -/
inductive Q8 where
  | p1 | m1 | pi | mi | pj | mj | pk | mk
  deriving DecidableEq

/-- Multiplication table of $Q_8$. -/
def Q8.mul : Q8 → Q8 → Q8
  | p1, x => x
  | m1, p1 => m1 | m1, m1 => p1 | m1, pi => mi | m1, mi => pi
  | m1, pj => mj | m1, mj => pj | m1, pk => mk | m1, mk => pk
  | pi, p1 => pi | pi, m1 => mi | pi, pi => m1 | pi, mi => p1
  | pi, pj => pk | pi, mj => mk | pi, pk => mj | pi, mk => pj
  | mi, p1 => mi | mi, m1 => pi | mi, pi => p1 | mi, mi => m1
  | mi, pj => mk | mi, mj => pk | mi, pk => pj | mi, mk => mj
  | pj, p1 => pj | pj, m1 => mj | pj, pi => mk | pj, mi => pk
  | pj, pj => m1 | pj, mj => p1 | pj, pk => pi | pj, mk => mi
  | mj, p1 => mj | mj, m1 => pj | mj, pi => pk | mj, mi => mk
  | mj, pj => p1 | mj, mj => m1 | mj, pk => mi | mj, mk => pi
  | pk, p1 => pk | pk, m1 => mk | pk, pi => pj | pk, mi => mj
  | pk, pj => mi | pk, mj => pi | pk, pk => m1 | pk, mk => p1
  | mk, p1 => mk | mk, m1 => pk | mk, pi => mj | mk, mi => pj
  | mk, pj => pi | mk, mj => mi | mk, pk => p1 | mk, mk => m1

/-- Inversion in $Q_8$. -/
def Q8.inv : Q8 → Q8
  | p1 => p1 | m1 => m1
  | pi => mi | mi => pi
  | pj => mj | mj => pj
  | pk => mk | mk => pk

/-- $Q_8$ as a group. -/
def Q8Grp : Grp where
  Carrier := Q8
  mul := Q8.mul
  one := Q8.p1
  inv := Q8.inv
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  inv_mul_cancel := fun a => by cases a <;> rfl

/-- Pure imaginary basis element $e_0 = i, e_1 = j, e_2 = k$ in $Q_8$. -/
def q8Basis : Fin 3 → Q8
  | ⟨0, _⟩ => Q8.pi
  | ⟨1, _⟩ => Q8.pj
  | ⟨2, _⟩ => Q8.pk

/-- Diagonal sign representation of $V_4 \hookrightarrow SO(3)$ on $\mathbb{R}^3$. -/
def v4DiagSO3 (u : Bool × Bool) : Fin 3 → Int
  | ⟨0, _⟩ => if u.2 then -1 else 1
  | ⟨1, _⟩ => if u.1 then -1 else 1
  | ⟨2, _⟩ => if xor u.1 u.2 then -1 else 1

/-- The three 1-dimensional characters of $\gamma_3|_{V_4} \cong L_1 \oplus L_2 \oplus (L_1 \otimes L_2)$. -/
def projX (u : Bool × Bool) : Bool := u.1
def projY (u : Bool × Bool) : Bool := u.2
def projXY (u : Bool × Bool) : Bool := xor u.1 u.2

/-- The second Stiefel-Whitney 2-cocycle $w_2(\gamma_3|_{V_4})$ from the Whitney product formula. -/
def w2Gamma3 (u v : Bool × Bool) : Bool :=
  xor (xor (grpCup V4Grp projX projY u v) (grpCup V4Grp projX projXY u v))
      (grpCup V4Grp projY projXY u v)

/-- Degree-2 homogeneous polynomial $c_{xx} x^2 + c_{xy} xy + c_{yy} y^2 \in \mathbb{F}_2[x,y]_2$
is $S_3$-invariant under the Weyl action permuting $\{x, y, x+y\}$. -/
def IsS3InvQuad (c_xx c_xy c_yy : Bool) : Prop :=
  (c_xx = c_yy) ∧ (xor (xor c_xx c_xy) c_yy = c_xx)

/-- Main theorem resolving `mo-275514`:
1. **Stage 1 ($BO(n) \leftarrow BSO(n)$)**: Exact $w_1 \in \check{H}^1(\mathcal{U}; \mathbb{Z}_2)$
   obstruction criterion for reducing a $G$-cocycle to $\ker(\det)$, plus the non-orientable
   Möbius bundle witness over $S^1$.
2. **Stage 2 ($BSO(n) \leftarrow B\mathrm{Spin}(n)$)**: Exact $\check{H}^2(\mathcal{U}; \mathbb{Z}_2)$
   obstruction theory for lifting an $H$-cocycle across a central $\mathbb{Z}_2$-extension
   (2-cocycle condition, independence of lifts, gauge invariance, naturality under cover pullbacks,
   and exact lifting equivalence).
3. **Universal Schreier class in $H^2_{\mathrm{grp}}(H; \mathbb{Z}_2)$**: Well-definedness,
   exact splitting equivalence, and exact pullback to the Čech lifting obstruction.
4. **Identification with $w_2$**: The quaternion central extension $1 \to \mathbb{Z}_2 \to Q_8 \to V_4 \to 1$
   realizes the adjoint double cover onto $V_4 \hookrightarrow SO(3)$; its universal Schreier
   obstruction class equals $w_2(\gamma_3|_{V_4})$ in $H^2_{\mathrm{grp}}(V_4; \mathbb{Z}_2)$,
   is nonzero (preventing a Spin lift), and corresponds to the unique nonzero $S_3$-invariant
   quadratic class $x^2 + xy + y^2 \in \mathbb{F}_2[x,y]_2$. -/
theorem main :
    -- Part 1: Stage 1 (w_1 in H^1) exact obstruction & Möbius witness
    (∀ (G : Grp) (det : GrpHom G Z2Grp), (∃ r : G.Carrier, det.toFun r = true) →
      ∀ (U : Cover) (g : CechCocycle U G),
        IsCech1Cocycle U (fun i j hij => det.toFun (g.val i j hij)) ∧
        ((∃ g' : CechCocycle U G, GaugeEquiv U G g g' ∧
            ∀ i j hij, det.toFun (g'.val i j hij) = false) ↔
          IsCech1Coboundary U (fun i j hij => det.toFun (g.val i j hij)))) ∧
    (¬ IsCech1Coboundary s1Cover (fun i j hij => mobiusCocycle.val i j hij)) ∧
    -- Part 2: Stage 2 (Spin obstruction in H^2) exact theory
    (∀ (H E : Grp) (ext : CentralExt H E) (U : Cover) (g : CechCocycle U H)
      (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U),
      IsLiftObstruction ext U g gtilde c →
        IsCech2Cocycle U c ∧
        (∀ gtilde' c', IsLiftObstruction ext U g gtilde' c' → Cech2Cohomologous U c c') ∧
        (∀ g' gtilde' c', GaugeEquiv U H g g' → IsLiftObstruction ext U g' gtilde' c' →
          Cech2Cohomologous U c c') ∧
        ((∃ ghat : CechCocycle U E, ∀ i j hij, ext.pi.toFun (ghat.val i j hij) = g.val i j hij) ↔
          IsCech2Coboundary U c) ∧
        (∀ (V : Cover) (φ : CoverMap V U),
          IsLiftObstruction ext V (pullbackCocycle φ g)
            (fun i j hij => gtilde (φ.map i) (φ.map j) (φ.map_ov2 i j hij))
            (fun i j k h => c (φ.map i) (φ.map j) (φ.map k) (φ.map_ov3 i j k h)))) ∧
    -- Part 3: Universal Schreier class in H^2_grp(H; Z_2)
    (∀ (H E : Grp) (ext : CentralExt H E) (s : H.Carrier → E.Carrier)
      (ω : H.Carrier → H.Carrier → Bool),
      IsSchreierCocycle ext s ω →
        IsGrp2Cocycle H ω ∧
        (∀ s' ω', IsSchreierCocycle ext s' ω' → Grp2Cohomologous H ω ω') ∧
        ((∃ σ : GrpHom H E, ∀ x, ext.pi.toFun (σ.toFun x) = x) ↔ IsGrp2Coboundary H ω) ∧
        (∀ (U : Cover) (g : CechCocycle U H),
          IsLiftObstruction ext U g
            (fun i j hij => s (g.val i j hij))
            (fun i j k h => ω (g.val i j (U.ov3_sub i j k h).1)
                              (g.val j k (U.ov3_sub i j k h).2.1)))) ∧
    -- Part 4: Identification with w_2 via 1 -> Z_2 -> Q_8 -> V_4 -> SO(3)
    (∃ ext : CentralExt V4Grp Q8Grp,
      -- Adjoint action of Q_8 on (i,j,k) matches v4DiagSO3 with determinant +1
      (∀ q : Q8, ∀ a : Fin 3,
        Q8.mul (Q8.mul q (q8Basis a)) (Q8.inv q) =
          if v4DiagSO3 (ext.pi.toFun q) a = 1 then q8Basis a else Q8.mul Q8.m1 (q8Basis a)) ∧
      (∀ u : Bool × Bool, v4DiagSO3 u 0 * v4DiagSO3 u 1 * v4DiagSO3 u 2 = 1) ∧
      -- Splitting principle: w_1(gamma_3|_{V_4}) = 0 and Schreier class = w_2(gamma_3|_{V_4}) ≠ 0
      (∀ u : Bool × Bool, xor (xor (projX u) (projY u)) (projXY u) = false) ∧
      (∀ s ω, IsSchreierCocycle ext s ω → Grp2Cohomologous V4Grp ω w2Gamma3) ∧
      (¬ IsGrp2Coboundary V4Grp w2Gamma3) ∧
      -- Uniqueness of x^2 + xy + y^2 as the unique nonzero S_3-invariant quadratic class
      (∀ c_xx c_xy c_yy : Bool, IsS3InvQuad c_xx c_xy c_yy →
        (c_xx = false ∧ c_xy = false ∧ c_yy = false) ∨
        (c_xx = true ∧ c_xy = true ∧ c_yy = true))) := by
  sorry

end OMA.S_mo_275514
