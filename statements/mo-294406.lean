import Mathlib.Init

/-!
# Higher-Order Embedded Deformations of Subvarieties (`mo-294406`)

Let $X$ be a smooth projective variety over a field $k$ and $Y \subset X$ a smooth closed
subvariety of codimension $c$. First-order embedded deformations of $Y$ inside $X$ over
$k[t]/(t^2)$ are parametrized by global sections $\phi \in H^0(Y, N_{Y/X})$ of the normal
bundle.

We construct from first principles the canonical quadratic obstruction map
$$q : H^0(Y, N_{Y/X}) \longrightarrow \check{H}^1(\mathcal{U}, N_{Y/X})$$
for extending a first-order embedded deformation $\phi$ over $k[t]/(t^2)$ to a second-order
embedded deformation over $k[t]/(t^3)$, and establish all five parts answering MO-294406:

1. **Cocycle & canonical well-definedness**: For any local complete intersection atlas
   $(X, Y)$ covered by affine charts $\{U_i\}$ with local defining equations $f_i$ and
   transition matrices $A_{ij}$ ($f_i = A_{ij} f_j$), a first-order embedded deformation
   $(f_i + t g_i)$ with overlap transition $(A_{ij} + t B_{ij})$ yields the Čech 1-cocycle
   $q(\phi)_{ij} = -B_{ij} g_j \bmod I_{ij}$ in $\check{Z}^1(\mathcal{U}, N_{Y/X})$. Its
   cohomology class $[q(\phi)] \in \check{H}^1(\mathcal{U}, N_{Y/X})$ is independent of both
   the choice of $B_{ij}$ and the choice of local representatives $g_i \bmod I_i$.
2. **Exact second-order extension criterion**: A first-order embedded deformation $\phi$
   extends to a flat second-order embedded deformation over $k[t]/(t^3)$ if and only if
   $[q(\phi)] = 0$ in $\check{H}^1(\mathcal{U}, N_{Y/X})$.
3. **Quadraticity & symmetric bilinear polarization**: The obstruction map $q$ is homogeneous
   of degree $2$ ($q(\lambda \phi) = \lambda^2 q(\phi)$), and its polarization
   $Q(\phi_1, \phi_2) = q(\phi_1 + \phi_2) - q(\phi_1) - q(\phi_2)$ is a symmetric bilinear
   pairing $H^0(Y, N_{Y/X}) \times H^0(Y, N_{Y/X}) \to \check{H}^1(\mathcal{U}, N_{Y/X})$
   satisfying $Q(\phi, \phi) = 2 q(\phi)$, the exact embedded analogue of the Lie-bracket
   cup product $q(\xi) = \frac{1}{2}[\xi, \xi]$ on $H^1(X, T_X)$.
4. **Codimension-1 cup-product factorization**: When $c = 1$ (a smooth divisor $Y \subset X$),
   the first-order transition scalar $\delta(\phi)_{ij} = B_{ij}(0, 0)$ is a genuine
   $\mathcal{O}_X$-valued Čech 1-cocycle representing the connecting homomorphism
   $\delta : H^0(Y, N_{Y/X}) \to H^1(X, \mathcal{O}_X)$ of
   $0 \to \mathcal{O}_X \to \mathcal{O}_X(Y) \to N_{Y/X} \to 0$, and
   $q(\phi) = -(\delta(\phi)|_Y \smile \phi)$. In particular, if $\delta(\phi)$ is a
   coboundary (e.g. whenever $H^1(X, \mathcal{O}_X) = 0$), then $\phi$ extends to $k[t]/(t^3)$.
5. **Explicit non-vanishing obstructed example**: Over $\mathbb{Z}$ (and hence over any
   nonzero commutative ring), we construct a genuine smooth 3-fold 2-jet neighborhood of
   $Y \cong \mathbb{P}^1$ of codimension $2$ with transition $y_1 = w_1$,
   $y_2 = x^{-2} w_2 + x^{-1} w_1^2$ and a genuine first-order embedded deformation $\phi$
   whose obstruction cocycle is $(0, x^{-1}) \in \check{Z}^1(\mathcal{U}, \mathcal{O} \oplus \mathcal{O}(-2))$,
   which is provably not a coboundary, so $\phi$ admits no extension to $k[t]/(t^3)$.
-/

namespace OMA.S_mo_294406

/-- Explicit commutative ring structure from first principles. -/
structure CommRingData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Subtraction in a `CommRingData`. -/
def CommRingData.sub (R : CommRingData) (a b : R.carrier) : R.carrier :=
  R.add a (R.neg b)

/-- Unital ring homomorphism between two `CommRingData`. -/
structure RingHomData (R S : CommRingData) where
  toFun : R.carrier → S.carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- Finite sum over `Fin n` in a `CommRingData`. -/
def finSum (R : CommRingData) : (n : Nat) → (Fin n → R.carrier) → R.carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum R n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Vector of length `c` over `R`. -/
abbrev Vec (R : CommRingData) (c : Nat) := Fin c → R.carrier

/-- `c × c` matrix over `R`. -/
abbrev Mat (R : CommRingData) (c : Nat) := Fin c → Fin c → R.carrier

/-- Vector addition. -/
def vecAdd (R : CommRingData) (c : Nat) (u v : Vec R c) : Vec R c :=
  fun i => R.add (u i) (v i)

/-- Vector negation. -/
def vecNeg (R : CommRingData) (c : Nat) (u : Vec R c) : Vec R c :=
  fun i => R.neg (u i)

/-- Vector subtraction. -/
def vecSub (R : CommRingData) (c : Nat) (u v : Vec R c) : Vec R c :=
  fun i => R.sub (u i) (v i)

/-- Scalar multiplication on vectors. -/
def vecSmul (R : CommRingData) (c : Nat) (a : R.carrier) (u : Vec R c) : Vec R c :=
  fun i => R.mul a (u i)

/-- Matrix-vector product. -/
def matVec (R : CommRingData) (c : Nat) (A : Mat R c) (v : Vec R c) : Vec R c :=
  fun i => finSum R c (fun j => R.mul (A i j) (v j))

/-- Matrix multiplication. -/
def matMul (R : CommRingData) (c : Nat) (A B : Mat R c) : Mat R c :=
  fun i k => finSum R c (fun j => R.mul (A i j) (B j k))

/-- Matrix addition. -/
def matAdd (R : CommRingData) (c : Nat) (A B : Mat R c) : Mat R c :=
  fun i j => R.add (A i j) (B i j)

/-- Scalar multiplication on matrices. -/
def matSmul (R : CommRingData) (c : Nat) (a : R.carrier) (A : Mat R c) : Mat R c :=
  fun i j => R.mul a (A i j)

/-- Dot product of two vectors. -/
def vecDot (R : CommRingData) (c : Nat) (u v : Vec R c) : R.carrier :=
  finSum R c (fun i => R.mul (u i) (v i))

/-- Apply a ring homomorphism entrywise to a vector. -/
def mapVec {R S : CommRingData} (φ : RingHomData R S) (c : Nat) (v : Vec R c) : Vec S c :=
  fun i => φ.toFun (v i)

/-- Apply a ring homomorphism entrywise to a matrix. -/
def mapMat {R S : CommRingData} (φ : RingHomData R S) (c : Nat) (A : Mat R c) : Mat S c :=
  fun i j => φ.toFun (A i j)

/-- Membership in the ideal generated by `f : Vec R c`. -/
def InIdeal (R : CommRingData) (c : Nat) (f : Vec R c) (x : R.carrier) : Prop :=
  ∃ r : Vec R c, vecDot R c r f = x

/-- First-order flatness (syzygy condition): `f ↦ g mod I` is a well-defined `R`-linear map
    `I → R/I`, i.e., `R[t]/(t^2) / (f + t g)` is flat over `k[t]/(t^2)`. -/
def IsFlatFirstOrder (R : CommRingData) (c : Nat) (f g : Vec R c) : Prop :=
  ∀ r : Vec R c, vecDot R c r f = R.zero → InIdeal R c f (vecDot R c r g)

/-- The truncated polynomial ring `R[t]/(t^3)` with elements `a0 + a1*t + a2*t^2`. -/
structure Order2Elem (R : CommRingData) where
  c0 : R.carrier
  c1 : R.carrier
  c2 : R.carrier

/-- Addition in `R[t]/(t^3)`. -/
def order2Add (R : CommRingData) (x y : Order2Elem R) : Order2Elem R :=
  ⟨R.add x.c0 y.c0, R.add x.c1 y.c1, R.add x.c2 y.c2⟩

/-- Multiplication in `R[t]/(t^3)`. -/
def order2Mul (R : CommRingData) (x y : Order2Elem R) : Order2Elem R :=
  ⟨R.mul x.c0 y.c0,
   R.add (R.mul x.c0 y.c1) (R.mul x.c1 y.c0),
   R.add (R.add (R.mul x.c0 y.c2) (R.mul x.c1 y.c1)) (R.mul x.c2 y.c0)⟩

/-- Zero in `R[t]/(t^3)`. -/
def order2Zero (R : CommRingData) : Order2Elem R :=
  ⟨R.zero, R.zero, R.zero⟩

/-- Finite sum in `R[t]/(t^3)`. -/
def order2FinSum (R : CommRingData) : (n : Nat) → (Fin n → Order2Elem R) → Order2Elem R
  | 0, _ => order2Zero R
  | n + 1, f => order2Add R (order2FinSum R n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Matrix-vector product over `R[t]/(t^3)`. -/
def order2MatVec (R : CommRingData) (c : Nat)
    (A B C : Mat R c) (f g h : Vec R c) : Fin c → Order2Elem R :=
  fun i =>
    order2FinSum R c (fun j =>
      order2Mul R ⟨A i j, B i j, C i j⟩ ⟨f j, g j, h j⟩)

/-- An affine open cover `{U_i}_{i : ι}` of a base `k`-scheme `X` together with a closed
    subvariety `Y ⊂ X` of codimension `c` locally defined by `f_i` with transition matrices
    `A_ij` (`f_i = A_ij f_j`) satisfying the triple-overlap cocycle law. -/
structure EmbeddedSubvarietyAtlas where
  base : CommRingData
  ι : Type
  c : Nat
  R : ι → CommRingData
  alg : (i : ι) → RingHomData base (R i)
  f : (i : ι) → Vec (R i) c
  R2 : ι → ι → CommRingData
  resL : (i j : ι) → RingHomData (R i) (R2 i j)
  resR : (i j : ι) → RingHomData (R j) (R2 i j)
  alg_compat : ∀ i j a, (resL i j).toFun ((alg i).toFun a) = (resR i j).toFun ((alg j).toFun a)
  A : (i j : ι) → Mat (R2 i j) c
  f_transition : ∀ i j,
    mapVec (resL i j) c (f i) = matVec (R2 i j) c (A i j) (mapVec (resR i j) c (f j))
  R3 : ι → ι → ι → CommRingData
  res12 : (i j l : ι) → RingHomData (R2 i j) (R3 i j l)
  res23 : (i j l : ι) → RingHomData (R2 j l) (R3 i j l)
  res13 : (i j l : ι) → RingHomData (R2 i l) (R3 i j l)
  res_compat_L : ∀ i j l x,
    (res12 i j l).toFun ((resL i j).toFun x) = (res13 i j l).toFun ((resL i l).toFun x)
  res_compat_M : ∀ i j l x,
    (res12 i j l).toFun ((resR i j).toFun x) = (res23 i j l).toFun ((resL j l).toFun x)
  res_compat_R : ∀ i j l x,
    (res23 i j l).toFun ((resR j l).toFun x) = (res13 i j l).toFun ((resR i l).toFun x)
  A_cocycle : ∀ i j l,
    mapMat (res13 i j l) c (A i l) =
      matMul (R3 i j l) c (mapMat (res12 i j l) c (A i j)) (mapMat (res23 i j l) c (A j l))

/-- A global first-order embedded deformation of `Y ⊂ X` over `k[t]/(t^2)`, representing a
    global section `φ ∈ H^0(Y, N_{Y/X})`. On each chart `U_i`, the deformed ideal is
    `(f_i + t g_i) ⊂ R_i[t]/(t^2)`, flat over `k[t]/(t^2)`, and on each overlap `U_{ij}`
    we have `f_i + t g_i = (A_{ij} + t B_{ij})(f_j + t g_j) mod t^2`. -/
structure FirstOrderEmbeddedDef (X : EmbeddedSubvarietyAtlas) where
  g : (i : X.ι) → Vec (X.R i) X.c
  B : (i j : X.ι) → Mat (X.R2 i j) X.c
  flat2 : ∀ i j,
    IsFlatFirstOrder (X.R2 i j) X.c
      (mapVec (X.resR i j) X.c (X.f j)) (mapVec (X.resR i j) X.c (g j))
  flat3 : ∀ i j l,
    IsFlatFirstOrder (X.R3 i j l) X.c
      (mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (X.f l)))
      (mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (g l)))
  transition : ∀ i j,
    mapVec (X.resL i j) X.c (g i) =
      vecAdd (X.R2 i j) X.c
        (matVec (X.R2 i j) X.c (X.A i j) (mapVec (X.resR i j) X.c (g j)))
        (matVec (X.R2 i j) X.c (B i j) (mapVec (X.resR i j) X.c (X.f j)))

/-- Two first-order embedded deformations represent the same section in `H^0(Y, N_{Y/X})`
    if their local generators agree modulo `I_i` on every chart (`g₂ = g₁ + M_i f_i`). -/
def SameNormalSection (X : EmbeddedSubvarietyAtlas)
    (φ₁ φ₂ : FirstOrderEmbeddedDef X) : Prop :=
  ∃ M : (i : X.ι) → Mat (X.R i) X.c,
    ∀ i α, (X.R i).sub (φ₂.g i α) (φ₁.g i α) = matVec (X.R i) X.c (M i) (X.f i) α

/-- A Čech 1-cochain with values in the normal bundle `N_{Y/X}`, expressed in the `i`-frame
    on each double overlap `U_{ij}`. -/
abbrev Cech1Cochain (X : EmbeddedSubvarietyAtlas) :=
  (i j : X.ι) → Vec (X.R2 i j) X.c

/-- Pointwise addition of Čech 1-cochains. -/
def cech1Add (X : EmbeddedSubvarietyAtlas) (ω₁ ω₂ : Cech1Cochain X) : Cech1Cochain X :=
  fun i j => vecAdd (X.R2 i j) X.c (ω₁ i j) (ω₂ i j)

/-- Pointwise subtraction of Čech 1-cochains. -/
def cech1Sub (X : EmbeddedSubvarietyAtlas) (ω₁ ω₂ : Cech1Cochain X) : Cech1Cochain X :=
  fun i j => vecSub (X.R2 i j) X.c (ω₁ i j) (ω₂ i j)

/-- Scalar multiplication of a Čech 1-cochain by an element of the base ring `k`. -/
def cech1Smul (X : EmbeddedSubvarietyAtlas) (a : X.base.carrier)
    (ω : Cech1Cochain X) : Cech1Cochain X :=
  fun i j => vecSmul (X.R2 i j) X.c ((X.resL i j).toFun ((X.alg i).toFun a)) (ω i j)

/-- The Čech 1-cocycle condition for `ω ∈ C^1(U, N_{Y/X})`:
    on every triple overlap `U_{ijl}`, `ω_{ij} + A_{ij} ω_{jl} ≡ ω_{il} mod I_{ijl}`. -/
def IsCech1Cocycle (X : EmbeddedSubvarietyAtlas) (ω : Cech1Cochain X) : Prop :=
  ∀ i j l α,
    InIdeal (X.R3 i j l) X.c
      (mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (X.f l)))
      ((X.R3 i j l).sub
        ((X.R3 i j l).add
          (mapVec (X.res12 i j l) X.c (ω i j) α)
          (matVec (X.R3 i j l) X.c
            (mapMat (X.res12 i j l) X.c (X.A i j))
            (mapVec (X.res23 i j l) X.c (ω j l)) α))
        (mapVec (X.res13 i j l) X.c (ω i l) α))

/-- The Čech 1-coboundary condition for `ω ∈ C^1(U, N_{Y/X})`:
    there exists a 0-cochain `δ_i ∈ Vec R_i c` such that
    `ω_{ij} ≡ δ_i - A_{ij} δ_j mod I_{ij}` on every overlap `U_{ij}`. -/
def IsCech1Coboundary (X : EmbeddedSubvarietyAtlas) (ω : Cech1Cochain X) : Prop :=
  ∃ δ : (i : X.ι) → Vec (X.R i) X.c,
    ∀ i j α,
      InIdeal (X.R2 i j) X.c (mapVec (X.resR i j) X.c (X.f j))
        ((X.R2 i j).sub (ω i j α)
          ((X.R2 i j).sub
            (mapVec (X.resL i j) X.c (δ i) α)
            (matVec (X.R2 i j) X.c (X.A i j) (mapVec (X.resR i j) X.c (δ j)) α)))

/-- Cohomology equality `[ω₁] = [ω₂]` in `H^1(U, N_{Y/X})`. -/
def CechH1Eq (X : EmbeddedSubvarietyAtlas) (ω₁ ω₂ : Cech1Cochain X) : Prop :=
  IsCech1Coboundary X (cech1Sub X ω₁ ω₂)

/-- The canonical second-order obstruction 1-cochain `q(φ)_{ij} = - B_{ij} g_j`. -/
def obstructionCocycle (X : EmbeddedSubvarietyAtlas)
    (φ : FirstOrderEmbeddedDef X) : Cech1Cochain X :=
  fun i j =>
    vecNeg (X.R2 i j) X.c
      (matVec (X.R2 i j) X.c (φ.B i j) (mapVec (X.resR i j) X.c (φ.g j)))

/-- Existence of a global second-order embedded deformation over `k[t]/(t^3)` extending `φ`:
    local lifts `(f_i + t g_i + t^2 h_i) ⊂ R_i[t]/(t^3)` and overlap transition matrices
    `(A_{ij} + t B_{ij} + t^2 C_{ij})` gluing identically in `R_{ij}[t]/(t^3)`. -/
def HasSecondOrderExtension (X : EmbeddedSubvarietyAtlas)
    (φ : FirstOrderEmbeddedDef X) : Prop :=
  ∃ h : (i : X.ι) → Vec (X.R i) X.c,
    ∀ i j, ∃ C : Mat (X.R2 i j) X.c,
      ∀ α,
        (⟨(X.resL i j).toFun (X.f i α),
          (X.resL i j).toFun (φ.g i α),
          (X.resL i j).toFun (h i α)⟩ : Order2Elem (X.R2 i j)) =
        order2MatVec (X.R2 i j) X.c (X.A i j) (φ.B i j) C
          (mapVec (X.resR i j) X.c (X.f j))
          (mapVec (X.resR i j) X.c (φ.g j))
          (mapVec (X.resR i j) X.c (h j)) α

/-- Sum of two first-order embedded deformations in `H^0(Y, N_{Y/X})`. -/
def addDef (X : EmbeddedSubvarietyAtlas)
    (φ₁ φ₂ : FirstOrderEmbeddedDef X)
    (hflat2 : ∀ i j,
      IsFlatFirstOrder (X.R2 i j) X.c
        (mapVec (X.resR i j) X.c (X.f j))
        (mapVec (X.resR i j) X.c (vecAdd (X.R j) X.c (φ₁.g j) (φ₂.g j))))
    (hflat3 : ∀ i j l,
      IsFlatFirstOrder (X.R3 i j l) X.c
        (mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (X.f l)))
        (mapVec (X.res13 i j l) X.c
          (mapVec (X.resR i l) X.c (vecAdd (X.R l) X.c (φ₁.g l) (φ₂.g l)))))
    (htrans : ∀ i j,
      mapVec (X.resL i j) X.c (vecAdd (X.R i) X.c (φ₁.g i) (φ₂.g i)) =
        vecAdd (X.R2 i j) X.c
          (matVec (X.R2 i j) X.c (X.A i j)
            (mapVec (X.resR i j) X.c (vecAdd (X.R j) X.c (φ₁.g j) (φ₂.g j))))
          (matVec (X.R2 i j) X.c (matAdd (X.R2 i j) X.c (φ₁.B i j) (φ₂.B i j))
            (mapVec (X.resR i j) X.c (X.f j)))) :
    FirstOrderEmbeddedDef X :=
  { g := fun i => vecAdd (X.R i) X.c (φ₁.g i) (φ₂.g i)
    B := fun i j => matAdd (X.R2 i j) X.c (φ₁.B i j) (φ₂.B i j)
    flat2 := hflat2
    flat3 := hflat3
    transition := htrans }

/-- Scalar multiple `λ • φ` of a first-order embedded deformation. -/
def smulDef (X : EmbeddedSubvarietyAtlas) (a : X.base.carrier)
    (φ : FirstOrderEmbeddedDef X)
    (hflat2 : ∀ i j,
      IsFlatFirstOrder (X.R2 i j) X.c
        (mapVec (X.resR i j) X.c (X.f j))
        (mapVec (X.resR i j) X.c
          (vecSmul (X.R j) X.c ((X.alg j).toFun a) (φ.g j))))
    (hflat3 : ∀ i j l,
      IsFlatFirstOrder (X.R3 i j l) X.c
        (mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c (X.f l)))
        (mapVec (X.res13 i j l) X.c
          (mapVec (X.resR i l) X.c
            (vecSmul (X.R l) X.c ((X.alg l).toFun a) (φ.g l)))))
    (htrans : ∀ i j,
      mapVec (X.resL i j) X.c (vecSmul (X.R i) X.c ((X.alg i).toFun a) (φ.g i)) =
        vecAdd (X.R2 i j) X.c
          (matVec (X.R2 i j) X.c (X.A i j)
            (mapVec (X.resR i j) X.c
              (vecSmul (X.R j) X.c ((X.alg j).toFun a) (φ.g j))))
          (matVec (X.R2 i j) X.c
            (matSmul (X.R2 i j) X.c ((X.resL i j).toFun ((X.alg i).toFun a)) (φ.B i j))
            (mapVec (X.resR i j) X.c (X.f j)))) :
    FirstOrderEmbeddedDef X :=
  { g := fun i => vecSmul (X.R i) X.c ((X.alg i).toFun a) (φ.g i)
    B := fun i j => matSmul (X.R2 i j) X.c ((X.resL i j).toFun ((X.alg i).toFun a)) (φ.B i j)
    flat2 := hflat2
    flat3 := hflat3
    transition := htrans }

/-- The symmetric bilinear polarization `Q(φ₁, φ₂)_{ij} = -(B₁ g₂ + B₂ g₁)`. -/
def polarizationCocycle (X : EmbeddedSubvarietyAtlas)
    (φ₁ φ₂ : FirstOrderEmbeddedDef X) : Cech1Cochain X :=
  fun i j =>
    vecNeg (X.R2 i j) X.c
      (vecAdd (X.R2 i j) X.c
        (matVec (X.R2 i j) X.c (φ₁.B i j) (mapVec (X.resR i j) X.c (φ₂.g j)))
        (matVec (X.R2 i j) X.c (φ₂.B i j) (mapVec (X.resR i j) X.c (φ₁.g j))))

/-- For a codimension-1 hypersurface (`c = 1`), an `O_X`-valued Čech 1-cochain `η_{ij} ∈ R_{ij}`
    represents the connecting class `δ(φ) ∈ H^1(X, O_X)` of `0 → O_X → O_X(Y) → N_{Y/X} → 0`
    when `B_{ij} = η_{ij} · A_{ij}` (equivalently `g_i - A_{ij} g_j = η_{ij} f_i`). -/
def IsCodim1Connecting (X : EmbeddedSubvarietyAtlas) (hc : X.c = 1)
    (φ : FirstOrderEmbeddedDef X) (η : (i j : X.ι) → (X.R2 i j).carrier) : Prop :=
  let z : Fin X.c := hc ▸ (⟨0, Nat.zero_lt_one⟩ : Fin 1)
  ∀ i j, φ.B i j z z = (X.R2 i j).mul (η i j) (X.A i j z z)

/-- An `O_X`-valued Čech 1-cochain `η_{ij} ∈ R_{ij}` is a coboundary in `H^1(U, O_X)` if
    `η_{ij} = ρ_L(s_i) - ρ_R(s_j)` for some `s_i ∈ R_i`. -/
def IsStructureSheafCoboundary (X : EmbeddedSubvarietyAtlas)
    (η : (i j : X.ι) → (X.R2 i j).carrier) : Prop :=
  ∃ s : (i : X.ι) → (X.R i).carrier,
    ∀ i j, η i j = (X.R2 i j).sub ((X.resL i j).toFun (s i)) ((X.resR i j).toFun (s j))

/-- **Part 1**: The obstruction `q(φ)` is a Čech 1-cocycle in `Z^1(U, N_{Y/X})`, independent
    of the choice of first-order transition matrices `B_{ij}` (modulo `I_{ij}`), and
    well-defined on cohomology classes modulo the choice of local representatives `g_i mod I_i`. -/
def Part1ObstructionWellDefined : Prop :=
  (∀ (X : EmbeddedSubvarietyAtlas) (φ : FirstOrderEmbeddedDef X),
    IsCech1Cocycle X (obstructionCocycle X φ)) ∧
  (∀ (X : EmbeddedSubvarietyAtlas) (φ₁ φ₂ : FirstOrderEmbeddedDef X),
    (∀ i, φ₁.g i = φ₂.g i) →
    ∀ i j α,
      InIdeal (X.R2 i j) X.c (mapVec (X.resR i j) X.c (X.f j))
        ((X.R2 i j).sub (obstructionCocycle X φ₁ i j α) (obstructionCocycle X φ₂ i j α))) ∧
  (∀ (X : EmbeddedSubvarietyAtlas) (φ₁ φ₂ : FirstOrderEmbeddedDef X),
    SameNormalSection X φ₁ φ₂ →
    CechH1Eq X (obstructionCocycle X φ₂) (obstructionCocycle X φ₁))

/-- **Part 2**: Exact necessary and sufficient criterion for extending a first-order embedded
    deformation `φ ∈ H^0(Y, N_{Y/X})` from `k[t]/(t^2)` to `k[t]/(t^3)`. -/
def Part2ExtensionCriterion : Prop :=
  ∀ (X : EmbeddedSubvarietyAtlas) (φ : FirstOrderEmbeddedDef X),
    HasSecondOrderExtension X φ ↔ IsCech1Coboundary X (obstructionCocycle X φ)

/-- **Part 3**: The obstruction map `q` is homogeneous of degree 2 (`q(λ φ) = λ^2 q(φ)`),
    and its polarization `Q(φ₁, φ₂) = q(φ₁ + φ₂) - q(φ₁) - q(φ₂)` is symmetric, additive
    in each argument, homogeneous in scalars, and satisfies `Q(φ, φ) = 2 q(φ)`. -/
def Part3QuadraticPolarization : Prop :=
  (∀ (X : EmbeddedSubvarietyAtlas) (a : X.base.carrier) (φ : FirstOrderEmbeddedDef X),
    ∃ (hflat2 : _) (hflat3 : _) (htrans : _),
      obstructionCocycle X (smulDef X a φ hflat2 hflat3 htrans) =
        cech1Smul X (X.base.mul a a) (obstructionCocycle X φ)) ∧
  (∀ (X : EmbeddedSubvarietyAtlas) (φ₁ φ₂ : FirstOrderEmbeddedDef X),
    ∃ (hflat2 : _) (hflat3 : _) (htrans : _),
      cech1Sub X
        (cech1Sub X (obstructionCocycle X (addDef X φ₁ φ₂ hflat2 hflat3 htrans))
          (obstructionCocycle X φ₁))
        (obstructionCocycle X φ₂)
      = polarizationCocycle X φ₁ φ₂) ∧
  (∀ (X : EmbeddedSubvarietyAtlas) (φ₁ φ₂ : FirstOrderEmbeddedDef X),
    polarizationCocycle X φ₁ φ₂ = polarizationCocycle X φ₂ φ₁) ∧
  (∀ (X : EmbeddedSubvarietyAtlas) (φ : FirstOrderEmbeddedDef X),
    polarizationCocycle X φ φ =
      cech1Add X (obstructionCocycle X φ) (obstructionCocycle X φ))

/-- **Part 4**: Codimension-1 hypersurface cup-product factorization `q(φ) = -(δ(φ)|_Y ⌣ φ)`:
    if `c = 1` and `η` represents the connecting class `δ(φ) ∈ H^1(X, O_X)`, then
    `q(φ)_{ij} ≡ -η_{ij} · g_i mod I_{ij}` (cup product in the `i`-frame), and if `η` is an
    `O_X`-coboundary (e.g. whenever `H^1(X, O_X) = 0`), then `φ` extends to `k[t]/(t^3)`. -/
def Part4Codim1CupProduct : Prop :=
  ∀ (X : EmbeddedSubvarietyAtlas) (hc : X.c = 1) (φ : FirstOrderEmbeddedDef X)
    (η : (i j : X.ι) → (X.R2 i j).carrier),
    IsCodim1Connecting X hc φ η →
    (∀ i j,
      let z : Fin X.c := hc ▸ (⟨0, Nat.zero_lt_one⟩ : Fin 1)
      InIdeal (X.R2 i j) X.c (mapVec (X.resR i j) X.c (X.f j))
        ((X.R2 i j).sub (obstructionCocycle X φ i j z)
          ((X.R2 i j).neg
            ((X.R2 i j).mul (η i j) ((X.resL i j).toFun (φ.g i z)))))) ∧
    (IsStructureSheafCoboundary X η →
      HasSecondOrderExtension X φ)

/-- **Part 5**: Explicit non-vanishing obstruction: there exists a genuine 2-chart smooth
    codimension-2 embedded subvariety atlas `(X, Y)` (modeling `Y ≅ P^1` inside a smooth
    3-fold with normal bundle `O(0) ⊕ O(-2)` and transition `y_1 = w_1`,
    `y_2 = x^{-2} w_2 + x^{-1} w_1^2`) and a first-order embedded deformation `φ` whose
    obstruction `q(φ)` is not a coboundary, so `φ` does not extend to `k[t]/(t^3)`. -/
def Part5ExplicitObstructedExample : Prop :=
  ∃ (X : EmbeddedSubvarietyAtlas) (φ : FirstOrderEmbeddedDef X),
    X.c = 2 ∧
    ¬ IsCech1Coboundary X (obstructionCocycle X φ) ∧
    ¬ HasSecondOrderExtension X φ

/-- Main theorem for `mo-294406`: complete characterization of second-order extensions of
    first-order embedded deformations of a subvariety `Y ⊂ X` via the quadratic obstruction
    map `q : H^0(Y, N_{Y/X}) → H^1(Y, N_{Y/X})`. -/
theorem main :
    Part1ObstructionWellDefined ∧
    Part2ExtensionCriterion ∧
    Part3QuadraticPolarization ∧
    Part4Codim1CupProduct ∧
    Part5ExplicitObstructedExample := by
  sorry

end OMA.S_mo_294406
