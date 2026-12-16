import Mathlib.Init

/-!
# Explicit Bar-Resolution 2-Cycles for $H_2(\Gamma; \mathbb{Z})$ via the Universal Coefficient Theorem

Formalization of MathOverflow 223580 (*Second homology of mapping class group via universal
coefficient theorem*): constructing explicit bar-resolution 2-cycles (both torus commutator cycles
and higher-genus surface cycles $(B\rho)_*([\Sigma_h])$) representing dual generators of
$H_2(\Gamma; \mathbb{Z}) \cong \mathbb{Z}^2$ corresponding to the Euler class and the Meyer
signature cocycle under the Universal Coefficient Theorem Kronecker pairing.

The formalization is organized into three pillars:
1. **Bar Resolution & UCT Kronecker Pairing**: First-principles bar complex
   $C_3^{\mathrm{bar}}(G) \xrightarrow{\partial_3} C_2^{\mathrm{bar}}(G) \xrightarrow{\partial_2} C_1^{\mathrm{bar}}(G)$,
   proving $\partial_2 \circ \partial_3 = 0$, well-definedness of the Kronecker pairing
   $\langle \cdot, \cdot \rangle : H^2(G; \mathbb{Z}) \times H_2(G; \mathbb{Z}) \to \mathbb{Z}$
   on cocycles/cycles modulo coboundaries/boundaries, and functorial naturality
   $\langle f^* c, z \rangle = \langle c, f_* z \rangle$ under group homomorphisms.
2. **Explicit Surface Bar 2-Cycles, Torelli Fiber Vanishing & UCT Dual-Basis Extraction**:
   Explicit commutator chain $\kappa(a, b)$ with $\partial_2(\kappa(a, b)) = -[[a, b]]$,
   the canonical genus-$h$ surface bar 2-cycle $z_{\Sigma_h}(\rho)$ for any surface relation
   $\prod_{i=1}^h [a_i, b_i] = 1$ in $G$, the torus 2-cycle $[a \mid b] - [b \mid a]$ for
   commuting elements, automatic vanishing of any pulled-back symplectic cocycle on any
   Torelli/Birman fiber 2-cycle, and UCT dual-basis extraction from any unimodular
   $2 \times 2$ Kronecker pairing matrix.
3. **Concrete Non-Abelian Realization ($\Gamma = H_3(\mathbb{Z}) \times \mathbb{Z}^2$)**:
   Explicit non-abelian group $\Gamma = H_3(\mathbb{Z}) \times \mathbb{Z}^2$ with Birman-type
   fiber inclusion $\iota : H_3(\mathbb{Z}) \hookrightarrow \Gamma$ and symplectic projection
   $\rho_{\mathrm{Sp}} : \Gamma \to \mathbb{Z}^2$ satisfying $\rho_{\mathrm{Sp}} \circ \iota = 1$,
   explicit non-bilinear primitive Euler-type 2-cocycle $e$ on $H_3(\mathbb{Z})$ and pulled-back
   Meyer-type 2-cocycle $\sigma = \rho_{\mathrm{Sp}}^*(\sigma_{\mathrm{Sp}})$, and explicit
   bar 2-cycles (including a genuine genus-2 surface bar 2-cycle with non-trivial commutators)
   whose Kronecker pairing matrix is unimodular.
-/

namespace OMA.S_mo_223580

/-! ## Pillar 1: Groups, Bar Resolution, and Universal Coefficient Pairing -/

/-- A group presented from first principles. -/
structure GroupData where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A homomorphism between two groups. -/
structure GroupHom (G H : GroupData) where
  toFun : G.carrier → H.carrier
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- Formal $\mathbb{Z}$-linear combinations of 1-simplices $[a]$ in the bar resolution. -/
abbrev BarChain1 (G : GroupData) := List (Int × G.carrier)

/-- Formal $\mathbb{Z}$-linear combinations of 2-simplices $[a \mid b]$ in the bar resolution. -/
abbrev BarChain2 (G : GroupData) := List (Int × G.carrier × G.carrier)

/-- Formal $\mathbb{Z}$-linear combinations of 3-simplices $[a \mid b \mid c]$ in the bar resolution. -/
abbrev BarChain3 (G : GroupData) := List (Int × G.carrier × G.carrier × G.carrier)

/-- Scalar multiplication of a bar 2-chain by an integer. -/
def scaleChain2 {G : GroupData} (k : Int) (z : BarChain2 G) : BarChain2 G :=
  z.map (fun t => (k * t.1, t.2))

/-- Sum of two bar 2-chains. -/
def addChain2 {G : GroupData} (z1 z2 : BarChain2 G) : BarChain2 G :=
  z1 ++ z2

/-- Functorial pushforward $f_* : C_2^{\mathrm{bar}}(G) \to C_2^{\mathrm{bar}}(H)$. -/
def pushChain2 {G H : GroupData} (f : GroupHom G H) (z : BarChain2 G) : BarChain2 H :=
  z.map (fun t => (t.1, f.toFun t.2.1, f.toFun t.2.2))

/-- Kronecker evaluation of a 1-cochain on a bar 1-chain. -/
def evalChain1 (G : GroupData) (f : G.carrier → Int) : BarChain1 G → Int
  | [] => 0
  | (k, x) :: xs => k * f x + evalChain1 G f xs

/-- Kronecker evaluation of a 2-cochain on a bar 2-chain. -/
def evalChain2 (G : GroupData) (c : G.carrier → G.carrier → Int) : BarChain2 G → Int
  | [] => 0
  | (k, x, y) :: xs => k * c x y + evalChain2 G c xs

/-- A bar 1-chain is zero in $\mathbb{Z}[G]$ iff every 1-cochain evaluates to $0$. -/
def IsZeroChain1 (G : GroupData) (z : BarChain1 G) : Prop :=
  ∀ f : G.carrier → Int, evalChain1 G f z = 0

/-- The bar boundary map $\partial_2([a \mid b]) = [b] - [ab] + [a]$. -/
def barD2 (G : GroupData) : BarChain2 G → BarChain1 G
  | [] => []
  | (k, a, b) :: xs => (k, b) :: (-k, G.mul a b) :: (k, a) :: barD2 G xs

/-- The bar boundary map $\partial_3([a \mid b \mid c]) = [b \mid c] - [ab \mid c] + [a \mid bc] - [a \mid b]$. -/
def barD3 (G : GroupData) : BarChain3 G → BarChain2 G
  | [] => []
  | (k, a, b, c) :: xs =>
      (k, b, c) :: (-k, G.mul a b, c) :: (k, a, G.mul b c) :: (-k, a, b) :: barD3 G xs

/-- A bar 2-cycle is a 2-chain in $\ker \partial_2$. -/
def IsBarCycle2 (G : GroupData) (z : BarChain2 G) : Prop :=
  IsZeroChain1 G (barD2 G z)

/-- A bar 2-boundary is a 2-chain equivalent in $\mathbb{Z}[G^2]$ to $\partial_3(w)$ for some 3-chain $w$. -/
def IsBarBoundary2 (G : GroupData) (z : BarChain2 G) : Prop :=
  ∃ w : BarChain3 G, ∀ c : G.carrier → G.carrier → Int,
    evalChain2 G c z = evalChain2 G c (barD3 G w)

/-- The inhomogeneous 2-cocycle condition $\delta^2 c = 0$. -/
def IsCocycle2 (G : GroupData) (c : G.carrier → G.carrier → Int) : Prop :=
  ∀ a b d : G.carrier, c b d - c (G.mul a b) d + c a (G.mul b d) - c a b = 0

/-- A 2-coboundary $c(a, b) = f(b) - f(ab) + f(a)$. -/
def IsCoboundary2 (G : GroupData) (c : G.carrier → G.carrier → Int) : Prop :=
  ∃ f : G.carrier → Int, ∀ a b : G.carrier, c a b = f b - f (G.mul a b) + f a

/-- Pullback of a 2-cochain along a group homomorphism. -/
def pullbackCocycle2 {G H : GroupData} (f : GroupHom G H)
    (c : H.carrier → H.carrier → Int) : G.carrier → G.carrier → Int :=
  fun a b => c (f.toFun a) (f.toFun b)

/-! ## Pillar 2: Explicit Surface Bar 2-Cycles & UCT Dual-Basis Extraction -/

/-- The group commutator $[a, b] = a b a^{-1} b^{-1}$. -/
def groupComm (G : GroupData) (a b : G.carrier) : G.carrier :=
  G.mul (G.mul (G.mul a b) (G.inv a)) (G.inv b)

/-- Explicit bar 2-chain $\kappa(a, b)$ whose boundary is $-[[a, b]]$. -/
def commBarChain (G : GroupData) (a b : G.carrier) : BarChain2 G :=
  [ (1, a, b),
    (1, G.mul a b, G.inv a),
    (1, G.mul (G.mul a b) (G.inv a), G.inv b),
    (-1, a, G.inv a),
    (-1, b, G.inv b),
    (-2, G.one, G.one) ]

/-- Running product $\mathrm{acc} \cdot \prod_{i=1}^h [a_i, b_i]$. -/
def commProdAux (G : GroupData) (acc : G.carrier) : List (G.carrier × G.carrier) → G.carrier
  | [] => acc
  | (a, b) :: rest => commProdAux G (G.mul acc (groupComm G a b)) rest

/-- Auxiliary builder for the genus-$h$ surface bar 2-chain. -/
def surfaceBarChainAux (G : GroupData) (acc : G.carrier) :
    List (G.carrier × G.carrier) → BarChain2 G
  | [] => []
  | (a, b) :: rest =>
      commBarChain G a b ++
      [(1, acc, groupComm G a b)] ++
      surfaceBarChainAux G (G.mul acc (groupComm G a b)) rest

/-- Canonical bar 2-chain representing $(B\rho)_*([\Sigma_h])$ for a surface relation $\prod_{i=1}^h [a_i, b_i] = 1$. -/
def surfaceBarCycle (G : GroupData) (pairs : List (G.carrier × G.carrier)) : BarChain2 G :=
  surfaceBarChainAux G G.one pairs

/-- Canonical torus bar 2-cycle $[a \mid b] - [b \mid a]$ for a commuting pair $ab = ba$. -/
def torusBarCycle (G : GroupData) (a b : G.carrier) : BarChain2 G :=
  [(1, a, b), (-1, b, a)]

/-! ## Pillar 3: Concrete Non-Abelian Model $\Gamma = H_3(\mathbb{Z}) \times \mathbb{Z}^2$ -/

/-- Elements of the discrete Heisenberg group $H_3(\mathbb{Z})$. -/
structure Heis3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

/-- Multiplication in $H_3(\mathbb{Z})$: $(x_1, y_1, z_1)(x_2, y_2, z_2) = (x_1+x_2, y_1+y_2, z_1+z_2+x_1 y_2)$. -/
def heis3Mul (a b : Heis3) : Heis3 :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩

/-- Inverse in $H_3(\mathbb{Z})$. -/
def heis3Inv (a : Heis3) : Heis3 :=
  ⟨-a.x, -a.y, -a.z + a.x * a.y⟩

/-- Identity element in $H_3(\mathbb{Z})$. -/
def heis3One : Heis3 := ⟨0, 0, 0⟩

/-- The discrete Heisenberg group $H_3(\mathbb{Z})$ as a `GroupData`. -/
def heis3Group : GroupData where
  carrier := Heis3
  one := heis3One
  mul := heis3Mul
  inv := heis3Inv
  mul_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [heis3Mul, Heis3.mk.injEq]
    refine ⟨by omega, by omega, ?_⟩
    rw [Int.add_mul, Int.mul_add]
    omega
  one_mul := fun a => by
    cases a
    simp only [heis3Mul, heis3One, Int.zero_mul, Heis3.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  mul_one := fun a => by
    cases a
    simp only [heis3Mul, heis3One, Int.mul_zero, Heis3.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  inv_mul := fun a => by
    cases a
    simp only [heis3Mul, heis3Inv, heis3One, Int.neg_mul, Heis3.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  mul_inv := fun a => by
    cases a
    simp only [heis3Mul, heis3Inv, heis3One, Int.mul_neg, Heis3.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩

/-- The abelian group $\mathbb{Z}^2$ as a `GroupData`. -/
def z2Group : GroupData where
  carrier := Int × Int
  one := (0, 0)
  mul := fun a b => (a.1 + b.1, a.2 + b.2)
  inv := fun a => (-a.1, -a.2)
  mul_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
  one_mul := fun a => by
    cases a; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
  mul_one := fun a => by
    cases a; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
  inv_mul := fun a => by
    cases a; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
  mul_inv := fun a => by
    cases a; simp only [Prod.mk.injEq]; exact ⟨by omega, by omega⟩

/-- Elements of the model mapping-class-type extension $\Gamma = H_3(\mathbb{Z}) \times \mathbb{Z}^2$. -/
structure ModelGamma where
  fiber : Heis3
  u : Int
  v : Int
  deriving DecidableEq

/-- Multiplication on $\Gamma = H_3(\mathbb{Z}) \times \mathbb{Z}^2$. -/
def modelGammaMul (a b : ModelGamma) : ModelGamma :=
  ⟨heis3Mul a.fiber b.fiber, a.u + b.u, a.v + b.v⟩

/-- Inverse on $\Gamma = H_3(\mathbb{Z}) \times \mathbb{Z}^2$. -/
def modelGammaInv (a : ModelGamma) : ModelGamma :=
  ⟨heis3Inv a.fiber, -a.u, -a.v⟩

/-- Identity element on $\Gamma = H_3(\mathbb{Z}) \times \mathbb{Z}^2$. -/
def modelGammaOne : ModelGamma := ⟨heis3One, 0, 0⟩

/-- The model group $\Gamma = H_3(\mathbb{Z}) \times \mathbb{Z}^2$ as a `GroupData`. -/
def modelGammaGroup : GroupData where
  carrier := ModelGamma
  one := modelGammaOne
  mul := modelGammaMul
  inv := modelGammaInv
  mul_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [modelGammaMul, ModelGamma.mk.injEq]
    exact ⟨heis3Group.mul_assoc _ _ _, by omega, by omega⟩
  one_mul := fun a => by
    cases a
    simp only [modelGammaMul, modelGammaOne, ModelGamma.mk.injEq]
    exact ⟨heis3Group.one_mul _, by omega, by omega⟩
  mul_one := fun a => by
    cases a
    simp only [modelGammaMul, modelGammaOne, ModelGamma.mk.injEq]
    exact ⟨heis3Group.mul_one _, by omega, by omega⟩
  inv_mul := fun a => by
    cases a
    simp only [modelGammaMul, modelGammaInv, modelGammaOne, ModelGamma.mk.injEq]
    exact ⟨heis3Group.inv_mul _, by omega, by omega⟩
  mul_inv := fun a => by
    cases a
    simp only [modelGammaMul, modelGammaInv, modelGammaOne, ModelGamma.mk.injEq]
    exact ⟨heis3Group.mul_inv _, by omega, by omega⟩

/-- Birman/Torelli-type fiber inclusion $\iota : H_3(\mathbb{Z}) \hookrightarrow \Gamma$. -/
def modelFiberIncl : GroupHom heis3Group modelGammaGroup where
  toFun := fun h => ⟨h, 0, 0⟩
  map_mul := fun _ _ => rfl

/-- Symplectic-type base projection $\rho_{\mathrm{Sp}} : \Gamma \to \mathbb{Z}^2$. -/
def modelSpRep : GroupHom modelGammaGroup z2Group where
  toFun := fun g => (g.u, g.v)
  map_mul := fun _ _ => rfl

/-- Primitive non-bilinear Euler-type 2-cocycle on $H_3(\mathbb{Z})$:
    $c_{\mathrm{prim}}(a, b) = x_1 z_2 + \frac{x_1(x_1 - 1)}{2} y_2$. -/
def heisEulerCocycle (a b : Heis3) : Int :=
  a.x * b.z + (a.x * (a.x - 1) / 2) * b.y

/-- Euler-type 2-cocycle on $\Gamma = H_3(\mathbb{Z}) \times \mathbb{Z}^2$. -/
def modelEulerCocycle (a b : ModelGamma) : Int :=
  heisEulerCocycle a.fiber b.fiber

/-- Symplectic 2-cocycle on the base $\mathbb{Z}^2$: $\sigma_{\mathrm{Sp}}((u_1, v_1), (u_2, v_2)) = u_1 v_2$. -/
def baseMeyerCocycle (p q : Int × Int) : Int :=
  p.1 * q.2

/-- Explicit genus-2 surface generators in $\Gamma$ inside the Birman/Torelli fiber $H_3(\mathbb{Z})$. -/
def modelFiberSurfacePairs : List (ModelGamma × ModelGamma) :=
  [ (⟨⟨1, 0, 0⟩, 0, 0⟩, ⟨⟨0, 2, 0⟩, 0, 0⟩),
    (⟨⟨2, 0, 0⟩, 0, 0⟩, ⟨⟨0, -1, 0⟩, 0, 0⟩) ]

/-- Explicit base commuting generators in $\Gamma$ for the Meyer-dual torus cycle. -/
def modelBaseGenA : ModelGamma := ⟨heis3One, 1, 0⟩
def modelBaseGenB : ModelGamma := ⟨heis3One, 0, 1⟩

/-! ## Main Theorem -/

/--
**Main Theorem (MO 223580: Explicit Bar-Resolution 2-Cycles for $H_2(\Gamma; \mathbb{Z})$ via UCT)**:
1. **Bar Resolution & UCT Pairing**: For every group $G$, $\partial_2 \circ \partial_3 = 0$,
   the Kronecker pairing vanishes on (cocycle, boundary) and (coboundary, cycle) pairs, and
   pushforward/pullback along any group homomorphism preserves cycles, cocycles, and the pairing.
2. **Explicit Surface & Torus Bar 2-Cycles, Torelli Vanishing & UCT Dual Basis**:
   - Every surface relation $\prod_{i=1}^h [a_i, b_i] = 1$ produces an explicit bar 2-cycle
     `surfaceBarCycle G pairs` in $Z_2^{\mathrm{bar}}(G)$; every commuting pair $ab = ba$ produces
     the torus bar 2-cycle $[a \mid b] - [b \mid a]$.
   - Any 2-cocycle pulled back along $\rho_{\mathrm{Sp}} : G \to G_{\mathrm{Sp}}$ vanishes on
     the pushforward of every bar 2-cycle from any subgroup $\iota : F \to G$ with
     $\rho_{\mathrm{Sp}} \circ \iota = 1$.
   - Any two 2-cocycles $e, \sigma$ and two bar 2-cycles $z_1, z_2$ with nonzero $2 \times 2$
     Kronecker determinant $\Delta \ne 0$ are $\mathbb{Z}$-linearly independent in $H^2$ and $H_2$;
     when $\Delta \in \{1, -1\}$, explicit $\mathbb{Z}$-linear combinations $z_e^*, z_\sigma^*$
     of $z_1, z_2$ form exact bar-resolution UCT dual cycles satisfying
     $\langle e, z_e^* \rangle = 1$, $\langle \sigma, z_e^* \rangle = 0$,
     $\langle e, z_\sigma^* \rangle = 0$, $\langle \sigma, z_\sigma^* \rangle = 1$.
3. **Concrete Non-Abelian Realization ($\Gamma = H_3(\mathbb{Z}) \times \mathbb{Z}^2$)**:
   $\Gamma$ is genuinely non-abelian with $\rho_{\mathrm{Sp}} \circ \iota = 1$,
   `modelEulerCocycle` and $\sigma = \rho_{\mathrm{Sp}}^*(\mathrm{baseMeyerCocycle})$ are
   2-cocycles, the explicit genus-2 surface chain `surfaceBarCycle modelGammaGroup modelFiberSurfacePairs`
   (whose two individual commutators are nontrivial) and the explicit torus chain
   `torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB` are bar 2-cycles with unimodular
   pairing matrix $\operatorname{diag}(-1, 1)$, yielding explicit UCT dual bar 2-cycles
   $(z_e^*, z_\sigma^*)$ for $(e, \sigma)$.
-/
theorem main :
    -- Pillar 1: Bar complex, UCT pairing well-definedness, and naturality
    (∀ (G : GroupData),
      (∀ w : BarChain3 G, IsBarCycle2 G (barD3 G w)) ∧
      (∀ c z, IsCocycle2 G c → IsBarBoundary2 G z → evalChain2 G c z = 0) ∧
      (∀ c z, IsCoboundary2 G c → IsBarCycle2 G z → evalChain2 G c z = 0)) ∧
    (∀ (G H : GroupData) (f : GroupHom G H),
      (∀ z, IsBarCycle2 G z → IsBarCycle2 H (pushChain2 f z)) ∧
      (∀ c, IsCocycle2 H c → IsCocycle2 G (pullbackCocycle2 f c)) ∧
      (∀ c z, evalChain2 G (pullbackCocycle2 f c) z = evalChain2 H c (pushChain2 f z))) ∧
    -- Pillar 2: Explicit surface/torus bar 2-cycles, Torelli vanishing, and UCT dual-basis extraction
    (∀ (G : GroupData),
      (∀ pairs : List (G.carrier × G.carrier),
        commProdAux G G.one pairs = G.one → IsBarCycle2 G (surfaceBarCycle G pairs)) ∧
      (∀ a b : G.carrier, G.mul a b = G.mul b a → IsBarCycle2 G (torusBarCycle G a b))) ∧
    (∀ (F G Gsp : GroupData) (ι : GroupHom F G) (ρ : GroupHom G Gsp)
      (σSp : Gsp.carrier → Gsp.carrier → Int) (z : BarChain2 F),
      (∀ x : F.carrier, ρ.toFun (ι.toFun x) = Gsp.one) →
      IsBarCycle2 F z →
      evalChain2 G (pullbackCocycle2 ρ σSp) (pushChain2 ι z) = 0) ∧
    (∀ (G : GroupData) (e σ : G.carrier → G.carrier → Int) (z1 z2 : BarChain2 G),
      IsCocycle2 G e → IsCocycle2 G σ →
      IsBarCycle2 G z1 → IsBarCycle2 G z2 →
      let a := evalChain2 G e z1
      let b := evalChain2 G e z2
      let c := evalChain2 G σ z1
      let d := evalChain2 G σ z2
      let det := a * d - b * c
      (det ≠ 0 →
        (∀ m n : Int, IsBarBoundary2 G (addChain2 (scaleChain2 m z1) (scaleChain2 n z2)) →
          m = 0 ∧ n = 0) ∧
        (∀ m n : Int, IsCoboundary2 G (fun x y => m * e x y + n * σ x y) →
          m = 0 ∧ n = 0)) ∧
      ((det = 1 ∨ det = -1) →
        ∃ ze zσ : BarChain2 G,
          IsBarCycle2 G ze ∧ IsBarCycle2 G zσ ∧
          evalChain2 G e ze = 1 ∧ evalChain2 G σ ze = 0 ∧
          evalChain2 G e zσ = 0 ∧ evalChain2 G σ zσ = 1)) ∧
    -- Pillar 3: Concrete non-abelian realization Γ = H_3(Z) × Z^2 with genus-2 surface & torus cycles
    ((∃ x y : ModelGamma, modelGammaGroup.mul x y ≠ modelGammaGroup.mul y x) ∧
     (∀ x : Heis3, modelSpRep.toFun (modelFiberIncl.toFun x) = z2Group.one) ∧
     IsCocycle2 modelGammaGroup modelEulerCocycle ∧
     IsCocycle2 z2Group baseMeyerCocycle ∧
     (let p1 := (⟨⟨1, 0, 0⟩, 0, 0⟩ : ModelGamma)
      let q1 := (⟨⟨0, 2, 0⟩, 0, 0⟩ : ModelGamma)
      let p2 := (⟨⟨2, 0, 0⟩, 0, 0⟩ : ModelGamma)
      let q2 := (⟨⟨0, -1, 0⟩, 0, 0⟩ : ModelGamma)
      groupComm modelGammaGroup p1 q1 ≠ modelGammaGroup.one ∧
      groupComm modelGammaGroup p2 q2 ≠ modelGammaGroup.one ∧
      commProdAux modelGammaGroup modelGammaGroup.one modelFiberSurfacePairs = modelGammaGroup.one) ∧
     (let zFiber := surfaceBarCycle modelGammaGroup modelFiberSurfacePairs
      let zBase := torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB
      let σΓ := pullbackCocycle2 modelSpRep baseMeyerCocycle
      IsBarCycle2 modelGammaGroup zFiber ∧
      IsBarCycle2 modelGammaGroup zBase ∧
      evalChain2 modelGammaGroup modelEulerCocycle zFiber = -1 ∧
      evalChain2 modelGammaGroup σΓ zFiber = 0 ∧
      evalChain2 modelGammaGroup modelEulerCocycle zBase = 0 ∧
      evalChain2 modelGammaGroup σΓ zBase = 1 ∧
      (∃ ze zσ : BarChain2 modelGammaGroup,
        IsBarCycle2 modelGammaGroup ze ∧ IsBarCycle2 modelGammaGroup zσ ∧
        evalChain2 modelGammaGroup modelEulerCocycle ze = 1 ∧
        evalChain2 modelGammaGroup σΓ ze = 0 ∧
        evalChain2 modelGammaGroup modelEulerCocycle zσ = 0 ∧
        evalChain2 modelGammaGroup σΓ zσ = 1))) := by
  sorry

end OMA.S_mo_223580
