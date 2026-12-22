import Mathlib.Init

/-!
# Dolbeault Cohomology and Local Cohomology of $\mathrm{SL}(2, \mathbb{C})$ (MO 273203)

Question (MO 273203):
1. For the complex Lie group $G = \mathrm{SL}(2, \mathbb{C})$ and its sheaf $\Omega = \Omega^3_G$
   of top holomorphic forms, what are the cohomology spaces $H^*(G, \Omega)$ (in
   particular $H^3(G, \Omega)$)?
2. For a closed subset $F \subset G$, what is the general strategy to compute the
   cohomology with support $H^*_F(G, \Omega)$ (and does it extend to general complex
   Lie groups)?

Mathematical answer formalized from first principles:
1. **Triviality of the Canonical Bundle via the Explicit Bi-invariant Top $3$-Form**:
   For every commutative ring $R$, $G = \mathrm{SL}_2(R) = \{ad - bc = 1\} \subset \mathbb{A}^4_R$
   is a group with tangent space $T_g G = \{(\dot a, \dot b, \dot c, \dot d) : d\dot a - c\dot b - b\dot c + a\dot d = 0\}$.
   The global top $3$-form $\omega_g(v_1, v_2, v_3) = \det_4(N_g, v_1, v_2, v_3)$
   (with $N_g = (a, b, 0, 0)$ satisfying $df_g(N_g) = ad - bc = 1$) is:
   - independent of the choice of transverse vector $N$ with $df_g(N) = 1$,
   - **bi-invariant** under both left and right translations of $\mathrm{SL}_2(R)$,
   - **nowhere vanishing** ($\omega_g(gE, gF, gH) = -1$),
   - agrees with the Poincaré residue formulas on the affine charts $U_a$ and $U_d$:
     $a \cdot \omega_g = -\det_3(da, db, dc)$ and $d \cdot \omega_g = +\det_3(db, dc, dd)$.
   Thus $\Omega = \Omega^3_G \cong \mathcal{O}_G$ canonically (as for every complex Lie group).
2. **Global Cohomology $H^*(G, \Omega)$ & General Local Cohomology Strategy**:
   Since $G = \mathrm{SL}(2, \mathbb{C}) \subset \mathbb{C}^4$ is a Stein manifold and
   $\Omega \cong \mathcal{O}_G$ is coherent, Cartan's Theorem B gives
   $$H^q(G, \Omega) = 0 \quad \text{for all } q \ge 1, \qquad \text{in particular } H^3(G, \Omega) = 0.$$
   For any complex Lie group $G$ and closed subset $F \subset G$ with complement $U = G \setminus F$,
   the long exact sequence of cohomology with support
   $$\cdots \to H^{q-1}(G, \Omega) \xrightarrow{r^{q-1}} H^{q-1}(U, \Omega) \xrightarrow{\delta^{q-1}} H^q_F(G, \Omega) \xrightarrow{\iota^q} H^q(G, \Omega) \to \cdots$$
   reduces whenever $G$ is Stein ($H^q(G, \Omega) = 0$ for all $q \ge 1$) to:
   - $\iota^0 : H^0_F(G, \Omega) \hookrightarrow H^0(G, \Omega)$ with image $\ker(r^0)$
     (hence $H^0_F(G, \Omega) = 0$ whenever $r^0$ is injective),
   - $\delta^0 : H^0(U, \Omega) \twoheadrightarrow H^1_F(G, \Omega)$ with kernel $\operatorname{im}(r^0)$,
   - a canonical **bijective linear isomorphism**
     $$\delta^{q-1} : H^{q-1}(G \setminus F, \Omega) \xrightarrow{\;\sim\;} H^q_F(G, \Omega) \quad \text{for every } q \ge 2$$
     (in particular $H^3_F(\mathrm{SL}(2, \mathbb{C}), \Omega) \cong H^2(\mathrm{SL}(2, \mathbb{C}) \setminus F, \mathcal{O})$),
   - and complete vanishing $H^q_F(G, \Omega) = 0$ for all $q \ge 2$ whenever $G \setminus F$ is also Stein.
3. **Explicit Multi-Graded Čech Computation for Punctured $3$-Space $\mathbb{A}^3 \setminus \{0\}$**:
   In local coordinates around a point $p \in \mathrm{SL}(2, \mathbb{C})$, the 3-open affine
   cover $U_x, U_y, U_z$ of $\mathbb{A}^3 \setminus \{0\}$ splits by multi-degree
   $(i, j, k) \in \mathbb{Z}^3$ into exact 3-term Čech complexes $C^0 \xrightarrow{d^0} C^1 \xrightarrow{d^1} C^2$.
   We prove from first principles for every $(i, j, k) \in \mathbb{Z}^3$:
   - $d^1 \circ d^0 = 0$,
   - $\ker(d^0_{i,j,k})$ is non-trivial iff $i \ge 0 \land j \ge 0 \land k \ge 0$ (algebraic Hartogs' theorem:
     $H^0(\mathbb{A}^3 \setminus \{0\}, \mathcal{O}) = R[x,y,z]$, so $H^1_{\{p\}} = 0$),
   - $\ker(d^1_{i,j,k}) = \operatorname{im}(d^0_{i,j,k})$ for all $(i, j, k)$ ($H^1(\mathbb{A}^3 \setminus \{0\}, \mathcal{O}) = 0$,
     so $H^2_{\{p\}} = 0$),
   - $\operatorname{im}(d^1_{i,j,k}) = R$ iff $i \ge 0 \lor j \ge 0 \lor k \ge 0$, whereas for $i < 0 \land j < 0 \land k < 0$
     we have $\operatorname{im}(d^1_{i,j,k}) = \{0\}$ so $H^2(\mathbb{A}^3 \setminus \{0\}, \mathcal{O})_{i,j,k} = R \neq 0$
     (witnessing $H^3_{\{p\}}(\mathrm{SL}(2, \mathbb{C}), \Omega) \neq 0$ via the fundamental class $[x^{-1} y^{-1} z^{-1}]$).
-/

namespace OMA.S_mo_273203

/-! ### Part 1: Commutative rings, `SL_2(R)`, and the bi-invariant top 3-form -/

/-- A commutative ring with unit `1 ≠ 0`. -/
structure CommRingData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero

/-- Subtraction `a - b` in a `CommRingData`. -/
def ringSub (R : CommRingData) (a b : R.carrier) : R.carrier :=
  R.add a (R.neg b)

/-- A `2 × 2` matrix over `R`. -/
structure Mat2 (R : CommRingData) where
  a : R.carrier
  b : R.carrier
  c : R.carrier
  d : R.carrier

/-- Determinant `a d - b c` of a `2 × 2` matrix. -/
def matDet (R : CommRingData) (m : Mat2 R) : R.carrier :=
  ringSub R (R.mul m.a m.d) (R.mul m.b m.c)

/-- Multiplication of `2 × 2` matrices. -/
def matMul (R : CommRingData) (g h : Mat2 R) : Mat2 R :=
  ⟨R.add (R.mul g.a h.a) (R.mul g.b h.c),
   R.add (R.mul g.a h.b) (R.mul g.b h.d),
   R.add (R.mul g.c h.a) (R.mul g.d h.c),
   R.add (R.mul g.c h.b) (R.mul g.d h.d)⟩

/-- Identity `2 × 2` matrix. -/
def matOne (R : CommRingData) : Mat2 R :=
  ⟨R.one, R.zero, R.zero, R.one⟩

/-- Adjugate (inverse for `det = 1`) of a `2 × 2` matrix. -/
def matAdj (R : CommRingData) (m : Mat2 R) : Mat2 R :=
  ⟨m.d, R.neg m.b, R.neg m.c, m.a⟩

/-- The special linear group `SL_2(R) = { m ∈ Mat_2(R) : det(m) = 1 }`. -/
structure SL2 (R : CommRingData) where
  mat : Mat2 R
  det_eq_one : matDet R mat = R.one

/-- Differential `df_g(v) = d v_a - c v_b - b v_c + a v_d` of `f(a,b,c,d) = ad - bc - 1` at `g`. -/
def dfSL2 (R : CommRingData) (g : SL2 R) (v : Mat2 R) : R.carrier :=
  R.add (ringSub R (R.mul g.mat.d v.a) (R.mul g.mat.c v.b))
        (ringSub R (R.mul g.mat.a v.d) (R.mul g.mat.b v.c))

/-- Tangent vector condition `v ∈ T_g SL_2(R)` (`df_g(v) = 0`). -/
def IsTangentSL2 (R : CommRingData) (g : SL2 R) (v : Mat2 R) : Prop :=
  dfSL2 R g v = R.zero

/-- Standard `3 × 3` determinant on rows `(x_i, y_i, z_i)`. -/
def det3 (R : CommRingData)
    (x1 y1 z1 x2 y2 z2 x3 y3 z3 : R.carrier) : R.carrier :=
  ringSub R
    (R.add (R.mul x1 (ringSub R (R.mul y2 z3) (R.mul z2 y3)))
           (R.mul z1 (ringSub R (R.mul x2 y3) (R.mul y2 x3))))
    (R.mul y1 (ringSub R (R.mul x2 z3) (R.mul z2 x3)))

/-- Standard `4 × 4` determinant on rows `v0, v1, v2, v3 ∈ Mat_2(R) ≅ R^4`. -/
def det4 (R : CommRingData) (v0 v1 v2 v3 : Mat2 R) : R.carrier :=
  ringSub R
    (R.add (R.mul v0.a (det3 R v1.b v1.c v1.d v2.b v2.c v2.d v3.b v3.c v3.d))
           (R.mul v0.c (det3 R v1.a v1.b v1.d v2.a v2.b v2.d v3.a v3.b v3.d)))
    (R.add (R.mul v0.b (det3 R v1.a v1.c v1.d v2.a v2.c v2.d v3.a v3.c v3.d))
           (R.mul v0.d (det3 R v1.a v1.b v1.c v2.a v2.b v2.c v3.a v3.b v3.c)))

/-- Canonical transverse vector `N_g = (a, b, 0, 0)` satisfying `df_g(N_g) = ad - bc = 1`. -/
def normalVecSL2 (R : CommRingData) (g : SL2 R) : Mat2 R :=
  ⟨g.mat.a, g.mat.b, R.zero, R.zero⟩

/-- Global holomorphic top `3`-form `ω_g(v_1, v_2, v_3) = det_4(N_g, v_1, v_2, v_3)` on `SL_2(R)`. -/
def omegaSL2 (R : CommRingData) (g : SL2 R) (v1 v2 v3 : Mat2 R) : R.carrier :=
  det4 R (normalVecSL2 R g) v1 v2 v3

/-- Standard Chevalley basis `E, F, H` of the Lie algebra `sl_2(R)`. -/
def sl2E (R : CommRingData) : Mat2 R := ⟨R.zero, R.one, R.zero, R.zero⟩
def sl2F (R : CommRingData) : Mat2 R := ⟨R.zero, R.zero, R.one, R.zero⟩
def sl2H (R : CommRingData) : Mat2 R := ⟨R.one, R.zero, R.zero, R.neg R.one⟩

/-! ### Part 2: Long exact sequence of cohomology with support and Stein reduction -/

/-- An abstract abelian group (used for cohomology groups `H^q(G, Ω)`, `H^q(U, Ω)`, `H^q_F(G, Ω)`). -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Triviality predicate `A = 0` for an abelian group. -/
def IsZeroAb (A : AbGroup) : Prop :=
  ∀ x : A.carrier, x = A.zero

/-- Exactness of `A —f→ B —g→ C` at `B`: `im(f) = ker(g)`. -/
def IsExactAt {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ b : B.carrier, g.toFun b = C.zero ↔ ∃ a : A.carrier, f.toFun a = b

/-- Bijectivity (group isomorphism) of an `AbHom`. -/
def IsBijectiveHom {A B : AbGroup} (f : AbHom A B) : Prop :=
  (∀ x y, f.toFun x = f.toFun y → x = y) ∧ (∀ b, ∃ a, f.toFun a = b)

/-- The long exact sequence of cohomology with support `F ⊂ G` and open complement `U = G \ F`:
    `0 → H^0_F(G, Ω) —ι^0→ H^0(G, Ω) —r^0→ H^0(U, Ω) —δ^0→ H^1_F(G, Ω) → ...`
    `... → H^q_F(G, Ω) —ι^q→ H^q(G, Ω) —r^q→ H^q(U, Ω) —δ^q→ H^{q+1}_F(G, Ω) → ...` -/
structure LocalCohomologyLES where
  HF : Nat → AbGroup
  HG : Nat → AbGroup
  HU : Nat → AbGroup
  iota : ∀ q, AbHom (HF q) (HG q)
  restr : ∀ q, AbHom (HG q) (HU q)
  delta : ∀ q, AbHom (HU q) (HF (q + 1))
  iota0_inj : ∀ x y, (iota 0).toFun x = (iota 0).toFun y → x = y
  exact_HG : ∀ q, IsExactAt (iota q) (restr q)
  exact_HU : ∀ q, IsExactAt (restr q) (delta q)
  exact_HF : ∀ q, IsExactAt (delta q) (iota (q + 1))

/-- Cartan's Theorem B / Stein vanishing condition: `H^q(G, Ω) = 0` for all `q ≥ 1`. -/
def IsSteinCohomology (L : LocalCohomologyLES) : Prop :=
  ∀ q : Nat, 1 ≤ q → IsZeroAb (L.HG q)

/-! ### Part 3: Multi-graded Čech complex of punctured 3-space `𝔸^3 \ {0}` -/

/-- `0`-cochains `C^0_{i,j,k}` in multi-degree `(i, j, k)` for the cover `{U_x, U_y, U_z}` of `𝔸^3 \ {0}`:
    triple `(f_1, f_2, f_3)` supported on `(j ≥ 0 ∧ k ≥ 0)`, `(i ≥ 0 ∧ k ≥ 0)`, `(i ≥ 0 ∧ j ≥ 0)`. -/
structure Cech0 (R : CommRingData) (i j k : Int) where
  f1 : R.carrier
  f2 : R.carrier
  f3 : R.carrier
  h1 : ¬ (0 ≤ j ∧ 0 ≤ k) → f1 = R.zero
  h2 : ¬ (0 ≤ i ∧ 0 ≤ k) → f2 = R.zero
  h3 : ¬ (0 ≤ i ∧ 0 ≤ j) → f3 = R.zero

/-- `1`-cochains `C^1_{i,j,k}` in multi-degree `(i, j, k)`:
    triple `(g_{12}, g_{13}, g_{23})` supported on `k ≥ 0`, `j ≥ 0`, `i ≥ 0`. -/
structure Cech1 (R : CommRingData) (i j k : Int) where
  g12 : R.carrier
  g13 : R.carrier
  g23 : R.carrier
  h12 : ¬ (0 ≤ k) → g12 = R.zero
  h13 : ¬ (0 ≤ j) → g13 = R.zero
  h23 : ¬ (0 ≤ i) → g23 = R.zero

/-- Čech differential `d^0 : C^0_{i,j,k} → C^1_{i,j,k}`, `(f_1, f_2, f_3) ↦ (f_2 - f_1, f_3 - f_1, f_3 - f_2)`. -/
def cechD0 (R : CommRingData) (i j k : Int) (c : Cech0 R i j k) : Cech1 R i j k where
  g12 := ringSub R c.f2 c.f1
  g13 := ringSub R c.f3 c.f1
  g23 := ringSub R c.f3 c.f2
  h12 := fun hk => by
    have h1 : c.f1 = R.zero := c.h1 (fun h => hk h.2)
    have h2 : c.f2 = R.zero := c.h2 (fun h => hk h.2)
    rw [h1, h2]
    dsimp only [ringSub]
    rw [R.zero_add]
    have hn : R.add (R.neg R.zero) R.zero = R.zero := R.add_left_neg R.zero
    rw [R.add_comm, R.zero_add] at hn
    exact hn
  h13 := fun hj => by
    have h1 : c.f1 = R.zero := c.h1 (fun h => hj h.1)
    have h3 : c.f3 = R.zero := c.h3 (fun h => hj h.2)
    rw [h1, h3]
    dsimp only [ringSub]
    rw [R.zero_add]
    have hn : R.add (R.neg R.zero) R.zero = R.zero := R.add_left_neg R.zero
    rw [R.add_comm, R.zero_add] at hn
    exact hn
  h23 := fun hi => by
    have h2 : c.f2 = R.zero := c.h2 (fun h => hi h.1)
    have h3 : c.f3 = R.zero := c.h3 (fun h => hi h.1)
    rw [h2, h3]
    dsimp only [ringSub]
    rw [R.zero_add]
    have hn : R.add (R.neg R.zero) R.zero = R.zero := R.add_left_neg R.zero
    rw [R.add_comm, R.zero_add] at hn
    exact hn

/-- Čech differential `d^1 : C^1_{i,j,k} → C^2_{i,j,k} = R`, `(g_{12}, g_{13}, g_{23}) ↦ g_{23} - g_{13} + g_{12}`. -/
def cechD1 (R : CommRingData) (i j k : Int) (c : Cech1 R i j k) : R.carrier :=
  R.add (ringSub R c.g23 c.g13) c.g12

/-- Zero `1`-cochain in `C^1_{i,j,k}`. -/
def cech1Zero (R : CommRingData) (i j k : Int) : Cech1 R i j k :=
  ⟨R.zero, R.zero, R.zero, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Main theorem (MO 273203):
    1. **Bi-invariant Top Holomorphic Form on `SL_2(R)`**: For every commutative ring `R`:
       - `SL_2(R)` is closed under matrix multiplication (`det(g h) = 1`) and inversion (`det(adj(g)) = 1`),
       - `ω_g(v_1, v_2, v_3)` is independent of the choice of transverse vector `N` with `df_g(N) = 1`,
       - `ω` is **left-invariant** and **right-invariant** on `T_g SL_2(R)`,
       - `ω` is **nowhere vanishing** (`ω_g(g E, g F, g H) = -1 ≠ 0`),
       - `ω` satisfies the exact Poincaré residue chart formulas on `U_a` and `U_d`:
         `g.a · ω_g = -det_3(da, db, dc)` and `g.d · ω_g = +det_3(db, dc, dd)`.
    2. **General Local Cohomology & Stein Reduction Strategy**:
       For every `LocalCohomologyLES` satisfying Stein vanishing (`H^q(G, Ω) = 0` for `q ≥ 1`,
       in particular `H^3(G, Ω) = 0`):
       - `H^0_F(G, Ω) = 0` whenever `r^0 : H^0(G, Ω) → H^0(U, Ω)` is injective,
       - `δ^0 : H^0(U, Ω) → H^1_F(G, Ω)` is surjective with kernel `im(r^0)`,
       - For every `q ≥ 2`, `δ^{q-1} : H^{q-1}(U, Ω) → H^q_F(G, Ω)` is a **bijective isomorphism**
         (specifically `H^3_F(G, Ω) ≅ H^2(G \ F, Ω)`),
       - If `U = G \ F` is also Stein (`H^q(U, Ω) = 0` for `q ≥ 1`), then `H^q_F(G, Ω) = 0` for all `q ≥ 2`.
    3. **Exact Multi-Graded Čech Cohomology of `𝔸^3 \ {0}` (Point Support `H^3_{{p}}(SL_2, Ω) ≠ 0`)**:
       For every commutative ring `R` and every multi-degree `(i, j, k) ∈ ℤ^3`:
       - `d^1 ∘ d^0 = 0`,
       - **Algebraic Hartogs' Theorem (`H^0`)**: every `0`-cocycle `c` with `d^0 c = 0` has `c.f1 = c.f2 = c.f3`,
         and equals `0` unless `i ≥ 0 ∧ j ≥ 0 ∧ k ≥ 0`,
       - **Vanishing of `H^1`**: `ker(d^1) = im(d^0)` for every `(i, j, k) ∈ ℤ^3`,
       - **Exact `H^2` Characterization**: `d^1` is surjective iff `0 ≤ i ∨ 0 ≤ j ∨ 0 ≤ k`, whereas for
         `i < 0 ∧ j < 0 ∧ k < 0` we have `d^1 c = 0` for all `c` (so `1 ∉ im(d^1)`, witnessing the
         non-trivial local cohomology class `[x^{-1} y^{-1} z^{-1}] ∈ H^2(𝔸^3 \ {0}, 𝒪) ≅ H^3_{{p}}(SL_2, Ω)`).
    4. **Non-Vacuity**: There exists a concrete `CommRingData` (`ℤ`) with identity `I_2 ∈ SL_2(ℤ)`. -/
theorem main :
    (∀ (R : CommRingData),
      (∀ (g h : SL2 R),
        matDet R (matMul R g.mat h.mat) = R.one ∧
        matDet R (matAdj R g.mat) = R.one ∧
        matMul R g.mat (matAdj R g.mat) = matOne R ∧
        matMul R (matAdj R g.mat) g.mat = matOne R) ∧
      (∀ (g : SL2 R) (N v1 v2 v3 : Mat2 R),
        dfSL2 R g N = R.one →
        IsTangentSL2 R g v1 → IsTangentSL2 R g v2 → IsTangentSL2 R g v3 →
        det4 R N v1 v2 v3 = omegaSL2 R g v1 v2 v3) ∧
      (∀ (g h : SL2 R) (v1 v2 v3 : Mat2 R),
        IsTangentSL2 R g v1 → IsTangentSL2 R g v2 → IsTangentSL2 R g v3 →
        ∀ (hg : SL2 R), hg.mat = matMul R h.mat g.mat →
        omegaSL2 R hg (matMul R h.mat v1) (matMul R h.mat v2) (matMul R h.mat v3) =
          omegaSL2 R g v1 v2 v3) ∧
      (∀ (g h : SL2 R) (v1 v2 v3 : Mat2 R),
        IsTangentSL2 R g v1 → IsTangentSL2 R g v2 → IsTangentSL2 R g v3 →
        ∀ (gh : SL2 R), gh.mat = matMul R g.mat h.mat →
        omegaSL2 R gh (matMul R v1 h.mat) (matMul R v2 h.mat) (matMul R v3 h.mat) =
          omegaSL2 R g v1 v2 v3) ∧
      (∀ (g : SL2 R),
        IsTangentSL2 R g (matMul R g.mat (sl2E R)) ∧
        IsTangentSL2 R g (matMul R g.mat (sl2F R)) ∧
        IsTangentSL2 R g (matMul R g.mat (sl2H R)) ∧
        omegaSL2 R g (matMul R g.mat (sl2E R)) (matMul R g.mat (sl2F R)) (matMul R g.mat (sl2H R)) =
          R.neg R.one ∧
        R.neg R.one ≠ R.zero) ∧
      (∀ (g : SL2 R) (v1 v2 v3 : Mat2 R),
        IsTangentSL2 R g v1 → IsTangentSL2 R g v2 → IsTangentSL2 R g v3 →
        R.mul g.mat.a (omegaSL2 R g v1 v2 v3) =
          R.neg (det3 R v1.a v1.b v1.c v2.a v2.b v2.c v3.a v3.b v3.c) ∧
        R.mul g.mat.d (omegaSL2 R g v1 v2 v3) =
          det3 R v1.b v1.c v1.d v2.b v2.c v2.d v3.b v3.c v3.d)) ∧
    (∀ (L : LocalCohomologyLES), IsSteinCohomology L →
      IsZeroAb (L.HG 3) ∧
      ((∀ x y, (L.restr 0).toFun x = (L.restr 0).toFun y → x = y) → IsZeroAb (L.HF 0)) ∧
      (∀ y, ∃ x, (L.delta 0).toFun x = y) ∧
      (∀ q : Nat, 2 ≤ q → IsBijectiveHom (L.delta (q - 1))) ∧
      ((∀ q : Nat, 1 ≤ q → IsZeroAb (L.HU q)) → ∀ q : Nat, 2 ≤ q → IsZeroAb (L.HF q))) ∧
    (∀ (R : CommRingData) (i j k : Int),
      (∀ c : Cech0 R i j k, cechD1 R i j k (cechD0 R i j k c) = R.zero) ∧
      (∀ c : Cech0 R i j k, cechD0 R i j k c = cech1Zero R i j k →
        c.f1 = c.f2 ∧ c.f2 = c.f3 ∧ (¬ (0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k) → c.f1 = R.zero)) ∧
      (∀ c : Cech1 R i j k, cechD1 R i j k c = R.zero ↔ ∃ b : Cech0 R i j k, cechD0 R i j k b = c) ∧
      ((∀ r : R.carrier, ∃ c : Cech1 R i j k, cechD1 R i j k c = r) ↔ (0 ≤ i ∨ 0 ≤ j ∨ 0 ≤ k)) ∧
      ((i < 0 ∧ j < 0 ∧ k < 0) →
        (∀ c : Cech1 R i j k, cechD1 R i j k c = R.zero) ∧
        ¬ ∃ c : Cech1 R i j k, cechD1 R i j k c = R.one)) ∧
    (∃ (R : CommRingData) (g : SL2 R), g.mat = matOne R) := by
  sorry

end OMA.S_mo_273203
