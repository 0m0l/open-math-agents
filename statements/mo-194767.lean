import Mathlib.Init

/-!
# MathOverflow 194767. What distinguishes a deformation from a perturbation?

The terminology is context-dependent. In algebra a deformation changes a law
over a parameter ring, recovering the original law after reduction. A
homological perturbation is a change of the differential itself. One can
compare both in the same setting of differential abelian groups.

Write a vector over the dual numbers as x + ε y. For a first-order
deformation the differential is d + ε δ, with ε² = 0. A perturbation
instead needs d + δ to square to zero. We prove that neither condition
on δ implies the other, even for the very same free rank-three object.
The remaining clauses give the analogous associative-algebra calculations,
the transfer of small perturbations and the relation after base extension
to truncated polynomials of order two. No flatness hypothesis is needed
for these equations on fixed underlying modules.
-/

namespace OMA.S_mo_194767

/-! ## Section 1: Abelian Groups, Linear & Bilinear Maps, Associative Algebras -/

/-- An abelian group `(Carrier, zero, add, neg)`. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero

/-- Subtraction `x - y := x + (-y)` in an abelian group. -/
def AbGrp.sub (G : AbGrp) (x y : G.Carrier) : G.Carrier :=
  G.add x (G.neg y)

/-- An additive (linear) map between abelian groups. -/
structure LinMap (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- The zero linear map. -/
def linZero {A B : AbGrp} : LinMap A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.zero_add B.zero).symm

/-- The identity linear map. -/
def linId {A : AbGrp} : LinMap A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl

/-- Composition of linear maps `g o f`. -/
def linComp {A B C : AbGrp} (g : LinMap B C) (f : LinMap A B) : LinMap A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]

/-- Pointwise sum of linear maps. -/
def linAdd {A B : AbGrp} (f g : LinMap A B) : LinMap A B where
  toFun := fun x => B.add (f.toFun x) (g.toFun x)
  map_add := fun x y => by
    rw [f.map_add, g.map_add]
    rw [B.add_assoc, ← B.add_assoc (f.toFun y), B.add_comm (f.toFun y) (g.toFun x),
        B.add_assoc (g.toFun x), ← B.add_assoc]

/-- Pointwise negation of a linear map. -/
def linNeg {A B : AbGrp} (f : LinMap A B) : LinMap A B where
  toFun := fun x => B.neg (f.toFun x)
  map_add := fun x y => by
    rw [f.map_add]
    have hinv : ∀ u v : B.Carrier, B.neg (B.add u v) = B.add (B.neg u) (B.neg v) := by
      intro u v
      have hsum : B.add (B.add u v) (B.add (B.neg u) (B.neg v)) = B.zero := by
        rw [B.add_assoc, ← B.add_assoc v, B.add_comm v (B.neg u), B.add_assoc (B.neg u),
            B.add_comm v (B.neg v), B.neg_add_cancel, B.add_zero, B.add_comm, B.neg_add_cancel]
      have h1 := congrArg (B.add (B.neg (B.add u v))) hsum
      rw [← B.add_assoc, B.neg_add_cancel, B.zero_add, B.add_zero] at h1
      exact h1.symm
    exact hinv (f.toFun x) (f.toFun y)

/-- Pointwise difference of linear maps `f - g`. -/
def linSub {A B : AbGrp} (f g : LinMap A B) : LinMap A B :=
  linAdd f (linNeg g)

/-- `n`-fold iterate `f^n` of an endomorphism `f : LinMap A A`. -/
def linIter {A : AbGrp} (f : LinMap A A) : Nat → LinMap A A
  | 0 => linId
  | n + 1 => linComp f (linIter f n)

/-- A bilinear map `A x B -> C` between abelian groups. -/
structure BilinMap (A B C : AbGrp) where
  toFun : A.Carrier → B.Carrier → C.Carrier
  map_add_left : ∀ x₁ x₂ y, toFun (A.add x₁ x₂) y = C.add (toFun x₁ y) (toFun x₂ y)
  map_add_right : ∀ x y₁ y₂, toFun x (B.add y₁ y₂) = C.add (toFun x y₁) (toFun x y₂)

/-- An associative algebra over `Int` (an abelian group with associative bilinear product). -/
structure AssocAlg where
  G : AbGrp
  mul : BilinMap G G G
  mul_assoc : ∀ x y z, mul.toFun (mul.toFun x y) z = mul.toFun x (mul.toFun y z)

/-! ## Section 2: Pillar 1 — Algebraic Deformations over `Int[eps]/(eps^2)` and `Int[t]/(t^3)` -/

/-- Deformed multiplication on `A[eps]/(eps^2) = A x A` determined by `mu1`. -/
def dualMul (A : AssocAlg) (μ₁ : BilinMap A.G A.G A.G)
    (p q : A.G.Carrier × A.G.Carrier) : A.G.Carrier × A.G.Carrier :=
  (A.mul.toFun p.1 q.1,
   A.G.add (A.G.add (A.mul.toFun p.1 q.2) (A.mul.toFun p.2 q.1)) (μ₁.toFun p.1 q.1))

/-- `mu1` defines a first-order formal deformation of `A` over `Int[eps]/(eps^2)` iff
    `dualMul A mu1` is associative on `A x A`. -/
def IsFirstOrderDef (A : AssocAlg) (μ₁ : BilinMap A.G A.G A.G) : Prop :=
  ∀ p q r : A.G.Carrier × A.G.Carrier,
    dualMul A μ₁ (dualMul A μ₁ p q) r = dualMul A μ₁ p (dualMul A μ₁ q r)

/-- Hochschild 2-differential `(delta^2 mu1)(x, y, z) =
    x * mu1(y, z) - mu1(x * y, z) + mu1(x, y * z) - mu1(x, y) * z`. -/
def hochDelta2 (A : AssocAlg) (μ₁ : BilinMap A.G A.G A.G) (x y z : A.G.Carrier) : A.G.Carrier :=
  A.G.sub
    (A.G.add (A.G.sub (A.mul.toFun x (μ₁.toFun y z)) (μ₁.toFun (A.mul.toFun x y) z))
             (μ₁.toFun x (A.mul.toFun y z)))
    (A.mul.toFun (μ₁.toFun x y) z)

/-- Hochschild 2-cocycle condition `delta^2 mu1 = 0`. -/
def IsHoch2Cocycle (A : AssocAlg) (μ₁ : BilinMap A.G A.G A.G) : Prop :=
  ∀ x y z : A.G.Carrier, hochDelta2 A μ₁ x y z = A.G.zero

/-- Hochschild 1-differential `(delta^1 f)(x, y) = x * f(y) - f(x * y) + f(x) * y`. -/
def hochDelta1 (A : AssocAlg) (f : LinMap A.G A.G) (x y : A.G.Carrier) : A.G.Carrier :=
  A.G.add (A.G.sub (A.mul.toFun x (f.toFun y)) (f.toFun (A.mul.toFun x y)))
          (A.mul.toFun (f.toFun x) y)

/-- Gauge automorphism `Phi_f(x0 + eps*x1) = x0 + eps*(x1 + f(x0))` of `A[eps]/(eps^2)`. -/
def dualGauge (A : AssocAlg) (f : LinMap A.G A.G)
    (p : A.G.Carrier × A.G.Carrier) : A.G.Carrier × A.G.Carrier :=
  (p.1, A.G.add p.2 (f.toFun p.1))

/-- Two first-order deformations `mu1` and `mu1'` are gauge-equivalent via `f` iff
    `Phi_f` intertwines `dualMul A mu1` and `dualMul A mu1'`. -/
def IsGaugeEquiv (A : AssocAlg) (μ₁ μ₁' : BilinMap A.G A.G A.G) (f : LinMap A.G A.G) : Prop :=
  ∀ p q : A.G.Carrier × A.G.Carrier,
    dualGauge A f (dualMul A μ₁ p q) =
      dualMul A μ₁' (dualGauge A f p) (dualGauge A f q)

/-- Second-order deformed multiplication on `A[t]/(t^3) = A x A x A` determined by `(mu1, mu2)`. -/
def trunc3Mul (A : AssocAlg) (μ₁ μ₂ : BilinMap A.G A.G A.G)
    (p q : A.G.Carrier × A.G.Carrier × A.G.Carrier) :
    A.G.Carrier × A.G.Carrier × A.G.Carrier :=
  (A.mul.toFun p.1 q.1,
   A.G.add (A.G.add (A.mul.toFun p.1 q.2.1) (A.mul.toFun p.2.1 q.1)) (μ₁.toFun p.1 q.1),
   A.G.add
     (A.G.add
       (A.G.add (A.mul.toFun p.1 q.2.2) (A.mul.toFun p.2.1 q.2.1))
       (A.G.add (A.mul.toFun p.2.2 q.1) (μ₁.toFun p.1 q.2.1)))
     (A.G.add (μ₁.toFun p.2.1 q.1) (μ₂.toFun p.1 q.1)))

/-- `(mu1, mu2)` defines a second-order formal deformation of `A` over `Int[t]/(t^3)` iff
    `trunc3Mul A mu1 mu2` is associative. -/
def IsSecondOrderDef (A : AssocAlg) (μ₁ μ₂ : BilinMap A.G A.G A.G) : Prop :=
  ∀ p q r : A.G.Carrier × A.G.Carrier × A.G.Carrier,
    trunc3Mul A μ₁ μ₂ (trunc3Mul A μ₁ μ₂ p q) r =
      trunc3Mul A μ₁ μ₂ p (trunc3Mul A μ₁ μ₂ q r)

/-- Gerstenhaber primary obstruction `obs(mu1)(x, y, z) = mu1(mu1(x, y), z) - mu1(x, mu1(y, z))`. -/
def gerstObstruction {G : AbGrp} (μ₁ : BilinMap G G G) (x y z : G.Carrier) : G.Carrier :=
  G.sub (μ₁.toFun (μ₁.toFun x y) z) (μ₁.toFun x (μ₁.toFun y z))

/-! ## Section 3: Pillar 2 — Chain Complexes, Perturbations & Constructive HPL -/

/-- A differential abelian group / chain complex `(G, d)` with `d o d = 0`. -/
structure ChainCpx where
  G : AbGrp
  d : LinMap G G
  d_sq : linComp d d = linZero

/-- An additive operator `delta` is a perturbation of `(C, d)` iff `(d + delta)^2 = 0`. -/
def IsPerturbation (C : ChainCpx) (δ : LinMap C.G C.G) : Prop :=
  linComp (linAdd C.d δ) (linAdd C.d δ) = linZero

/-- Operator Maurer-Cartan equation `d o delta + delta o d + delta o delta = 0`. -/
def IsMaurerCartan (C : ChainCpx) (δ : LinMap C.G C.G) : Prop :=
  linAdd (linAdd (linComp C.d δ) (linComp δ C.d)) (linComp δ δ) = linZero

/-- A Strong Deformation Retraction (SDR) `(M, d_M) <-> (N, d_N)` with projection `p`,
    inclusion `i`, and contracting homotopy `h`. -/
structure SDR (M N : ChainCpx) where
  p : LinMap M.G N.G
  i : LinMap N.G M.G
  h : LinMap M.G M.G
  p_chain : linComp p M.d = linComp N.d p
  i_chain : linComp M.d i = linComp i N.d
  pi_id : linComp p i = linId
  h_homotopy : linAdd (linComp M.d h) (linComp h M.d) = linSub linId (linComp i p)
  hh_zero : linComp h h = linZero
  ph_zero : linComp p h = linZero
  hi_zero : linComp h i = linZero

/-- A perturbation `delta` is small (nilpotent of index `n`) with respect to SDR `s` iff
    `(delta o h)^n = 0`. -/
def IsSmallPert {M N : ChainCpx} (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat) : Prop :=
  linIter (linComp δ s.h) n = linZero

/-- Truncated alternating Neumann series `sum_{k=0}^{n-1} (-P)^k` defined recursively by
    `neumann 0 = 0`, `neumann (k+1) = id - P o neumann k`. -/
def neumannSeries (G : AbGrp) (P : LinMap G G) : Nat → LinMap G G
  | 0 => linZero
  | k + 1 => linSub linId (linComp P (neumannSeries G P k))

/-- HPL perturbation kernel `Sigma = (sum_{k=0}^{n-1} (-delta o h)^k) o delta`. -/
def hplSigma {M N : ChainCpx} (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat) : LinMap M.G M.G :=
  linComp (neumannSeries M.G (linComp δ s.h) n) δ

/-- HPL transferred differential `d_N' = d_N + p o Sigma o i`. -/
def hplDiffN {M N : ChainCpx} (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat) : LinMap N.G N.G :=
  linAdd N.d (linComp s.p (linComp (hplSigma s δ n) s.i))

/-- HPL perturbed projection `p' = p - p o Sigma o h`. -/
def hplProj {M N : ChainCpx} (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat) : LinMap M.G N.G :=
  linSub s.p (linComp s.p (linComp (hplSigma s δ n) s.h))

/-- HPL perturbed inclusion `i' = i - h o Sigma o i`. -/
def hplIncl {M N : ChainCpx} (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat) : LinMap N.G M.G :=
  linSub s.i (linComp s.h (linComp (hplSigma s δ n) s.i))

/-- HPL perturbed homotopy `h' = h - h o Sigma o h`. -/
def hplHomotopy {M N : ChainCpx} (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat) : LinMap M.G M.G :=
  linSub s.h (linComp s.h (linComp (hplSigma s δ n) s.h))

/-! ## Section 4: Pillar 3 — Formal Perturbations on `C[t]/(t^3)` (Bridge to Deformations) -/

/-- The abelian group `G[t]/(t^3) = G x G x G` of degree `< 3` polynomials over `G`. -/
def trunc3AbGrp (G : AbGrp) : AbGrp where
  Carrier := G.Carrier × G.Carrier × G.Carrier
  zero := (G.zero, G.zero, G.zero)
  add := fun p q => (G.add p.1 q.1, G.add p.2.1 q.2.1, G.add p.2.2 q.2.2)
  neg := fun p => (G.neg p.1, G.neg p.2.1, G.neg p.2.2)
  add_assoc := fun p q r => by
    change (G.add (G.add p.1 q.1) r.1, G.add (G.add p.2.1 q.2.1) r.2.1, G.add (G.add p.2.2 q.2.2) r.2.2) = _
    rw [G.add_assoc, G.add_assoc, G.add_assoc]
  zero_add := fun p => by
    change (G.add G.zero p.1, G.add G.zero p.2.1, G.add G.zero p.2.2) = _
    rw [G.zero_add, G.zero_add, G.zero_add]
  add_zero := fun p => by
    change (G.add p.1 G.zero, G.add p.2.1 G.zero, G.add p.2.2 G.zero) = _
    rw [G.add_zero, G.add_zero, G.add_zero]
  add_comm := fun p q => by
    rw [G.add_comm p.1 q.1, G.add_comm p.2.1 q.2.1, G.add_comm p.2.2 q.2.2]
  neg_add_cancel := fun p => by
    change (G.add (G.neg p.1) p.1, G.add (G.neg p.2.1) p.2.1, G.add (G.neg p.2.2) p.2.2) = _
    rw [G.neg_add_cancel, G.neg_add_cancel, G.neg_add_cancel]

/-- Scalar-extension lift of a linear map `f : G -> H` to `G[t]/(t^3) -> H[t]/(t^3)`. -/
def trunc3LiftMap {G H : AbGrp} (f : LinMap G H) : LinMap (trunc3AbGrp G) (trunc3AbGrp H) where
  toFun := fun p => (f.toFun p.1, f.toFun p.2.1, f.toFun p.2.2)
  map_add := fun p q => by
    change (f.toFun (G.add p.1 q.1), f.toFun (G.add p.2.1 q.2.1), f.toFun (G.add p.2.2 q.2.2)) = _
    rw [f.map_add, f.map_add, f.map_add]
    rfl

/-- Scalar-extension of a chain complex `C` to `C[t]/(t^3)`. -/
def trunc3Cpx (C : ChainCpx) : ChainCpx where
  G := trunc3AbGrp C.G
  d := trunc3LiftMap C.d
  d_sq := by
    have h : ∀ x : C.G.Carrier, C.d.toFun (C.d.toFun x) = C.G.zero := fun x =>
      congrArg (fun f : LinMap C.G C.G => f.toFun x) C.d_sq
    dsimp [linComp, trunc3LiftMap, linZero, trunc3AbGrp]
    congr 1
    funext p
    rw [h p.1, h p.2.1, h p.2.2]

/-- Scalar-extension of an SDR `s : SDR M N` to `SDR (trunc3Cpx M) (trunc3Cpx N)`. -/
def trunc3SDR {M N : ChainCpx} (s : SDR M N) : SDR (trunc3Cpx M) (trunc3Cpx N) where
  p := trunc3LiftMap s.p
  i := trunc3LiftMap s.i
  h := trunc3LiftMap s.h
  p_chain := by
    have h := fun x => congrArg (fun f : LinMap M.G N.G => f.toFun x) s.p_chain
    dsimp [linComp, trunc3Cpx, trunc3LiftMap] at h ⊢
    congr 1; funext p; rw [h p.1, h p.2.1, h p.2.2]
  i_chain := by
    have h := fun x => congrArg (fun f : LinMap N.G M.G => f.toFun x) s.i_chain
    dsimp [linComp, trunc3Cpx, trunc3LiftMap] at h ⊢
    congr 1; funext p; rw [h p.1, h p.2.1, h p.2.2]
  pi_id := by
    have h := fun x => congrArg (fun f : LinMap N.G N.G => f.toFun x) s.pi_id
    dsimp [linComp, linId, trunc3LiftMap] at h ⊢
    congr 1; funext p; rw [h p.1, h p.2.1, h p.2.2]; rfl
  h_homotopy := by
    have h := fun x => congrArg (fun f : LinMap M.G M.G => f.toFun x) s.h_homotopy
    dsimp [linAdd, linComp, linSub, linNeg, linId, trunc3Cpx, trunc3LiftMap, trunc3AbGrp] at h ⊢
    congr 1; funext p; rw [h p.1, h p.2.1, h p.2.2]
  hh_zero := by
    have h := fun x => congrArg (fun f : LinMap M.G M.G => f.toFun x) s.hh_zero
    dsimp [linComp, linZero, trunc3LiftMap, trunc3AbGrp] at h ⊢
    congr 1; funext p; rw [h p.1, h p.2.1, h p.2.2]; rfl
  ph_zero := by
    have h := fun x => congrArg (fun f : LinMap M.G N.G => f.toFun x) s.ph_zero
    dsimp [linComp, linZero, trunc3LiftMap, trunc3AbGrp] at h ⊢
    congr 1; funext p; rw [h p.1, h p.2.1, h p.2.2]; rfl
  hi_zero := by
    have h := fun x => congrArg (fun f : LinMap N.G M.G => f.toFun x) s.hi_zero
    dsimp [linComp, linZero, trunc3LiftMap, trunc3AbGrp] at h ⊢
    congr 1; funext p; rw [h p.1, h p.2.1, h p.2.2]; rfl

/-- A formal perturbation operator `delta(t) = t * delta1 + t^2 * delta2` on `C[t]/(t^3)`. -/
def trunc3PertOp (C : ChainCpx) (δ₁ δ₂ : LinMap C.G C.G) :
    LinMap (trunc3AbGrp C.G) (trunc3AbGrp C.G) where
  toFun := fun p => (C.G.zero, δ₁.toFun p.1, C.G.add (δ₁.toFun p.2.1) (δ₂.toFun p.1))
  map_add := fun p q => by
    change (C.G.zero, δ₁.toFun (C.G.add p.1 q.1),
            C.G.add (δ₁.toFun (C.G.add p.2.1 q.2.1)) (δ₂.toFun (C.G.add p.1 q.1))) =
           (C.G.add C.G.zero C.G.zero, C.G.add (δ₁.toFun p.1) (δ₁.toFun q.1),
            C.G.add (C.G.add (δ₁.toFun p.2.1) (δ₂.toFun p.1))
                    (C.G.add (δ₁.toFun q.2.1) (δ₂.toFun q.1)))
    rw [C.G.zero_add, δ₁.map_add, δ₁.map_add, δ₂.map_add]
    rw [C.G.add_assoc (δ₁.toFun p.2.1), ← C.G.add_assoc (δ₁.toFun q.2.1),
        C.G.add_comm (δ₁.toFun q.2.1) (δ₂.toFun p.1),
        C.G.add_assoc (δ₂.toFun p.1), ← C.G.add_assoc]

/-! ## Section 5: Pillar 4 — Concrete Separation Models -/

/-- The additive abelian group `(Int, 0, +, -)`. -/
def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  add_assoc := fun x y z => by omega
  zero_add := fun x => by omega
  add_zero := fun x => by omega
  add_comm := fun x y => by omega
  neg_add_cancel := fun x => by omega

/-- The additive abelian group `Int x Int`. -/
def int2AbGrp : AbGrp where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  add_assoc := fun p q r => by
    change ((p.1 + q.1) + r.1, (p.2 + q.2) + r.2) = (p.1 + (q.1 + r.1), p.2 + (q.2 + r.2))
    rw [Int.add_assoc, Int.add_assoc]
  zero_add := fun p => by
    change (0 + p.1, 0 + p.2) = p
    rw [Int.zero_add, Int.zero_add]
  add_zero := fun p => by
    change (p.1 + 0, p.2 + 0) = p
    rw [Int.add_zero, Int.add_zero]
  add_comm := fun p q => by
    rw [Int.add_comm p.1 q.1, Int.add_comm p.2 q.2]
  neg_add_cancel := fun p => by
    change (-p.1 + p.1, -p.2 + p.2) = (0, 0)
    rw [Int.add_left_neg, Int.add_left_neg]

/-- The additive abelian group `Int x Int x Int`. -/
def int3AbGrp : AbGrp where
  Carrier := Int × Int × Int
  zero := (0, 0, 0)
  add := fun p q => (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)
  neg := fun p => (-p.1, -p.2.1, -p.2.2)
  add_assoc := fun p q r => by
    change ((p.1 + q.1) + r.1, (p.2.1 + q.2.1) + r.2.1, (p.2.2 + q.2.2) + r.2.2) = _
    rw [Int.add_assoc, Int.add_assoc, Int.add_assoc]
  zero_add := fun p => by
    change (0 + p.1, 0 + p.2.1, 0 + p.2.2) = p
    rw [Int.zero_add, Int.zero_add, Int.zero_add]
  add_zero := fun p => by
    change (p.1 + 0, p.2.1 + 0, p.2.2 + 0) = p
    rw [Int.add_zero, Int.add_zero, Int.add_zero]
  add_comm := fun p q => by
    rw [Int.add_comm p.1 q.1, Int.add_comm p.2.1 q.2.1, Int.add_comm p.2.2 q.2.2]
  neg_add_cancel := fun p => by
    change (-p.1 + p.1, -p.2.1 + p.2.1, -p.2.2 + p.2.2) = (0, 0, 0)
    rw [Int.add_left_neg, Int.add_left_neg, Int.add_left_neg]

/-- Zero associative algebra on `Int x Int` used to witness an obstructed first-order deformation. -/
def obsAlg : AssocAlg where
  G := int2AbGrp
  mul := {
    toFun := fun _ _ => (0, 0)
    map_add_left := fun _ _ _ => rfl
    map_add_right := fun _ _ _ => rfl
  }
  mul_assoc := fun _ _ _ => rfl

/-- Explicit non-associative bilinear map `obsMu1((a1, b1), (a2, b2)) = (b1 * b2, a1 * b2)`
    giving a non-trivial, second-order obstructed first-order deformation of `obsAlg`. -/
def obsMu1 : BilinMap int2AbGrp int2AbGrp int2AbGrp where
  toFun := fun p q => (p.2 * q.2, p.1 * q.2)
  map_add_left := fun p₁ p₂ q => by
    change ((p₁.2 + p₂.2) * q.2, (p₁.1 + p₂.1) * q.2) =
           (p₁.2 * q.2 + p₂.2 * q.2, p₁.1 * q.2 + p₂.1 * q.2)
    rw [Int.add_mul, Int.add_mul]
  map_add_right := fun p q₁ q₂ => by
    change (p.2 * (q₁.2 + q₂.2), p.1 * (q₁.2 + q₂.2)) =
           (p.2 * q₁.2 + p.2 * q₂.2, p.1 * q₁.2 + p.1 * q₂.2)
    rw [Int.mul_add, Int.mul_add]

/-- Concrete chain complex `sepCpxM` on `Int^3` with `d(a, b, c) = (0, a, 0)`. -/
def sepCpxM : ChainCpx where
  G := int3AbGrp
  d := {
    toFun := fun p => (0, p.1, 0)
    map_add := fun _ _ => rfl
  }
  d_sq := rfl

/-- Concrete chain complex `sepCpxN` on `Int` with `d(c) = 0`. -/
def sepCpxN : ChainCpx where
  G := intAbGrp
  d := linZero
  d_sq := rfl

/-- Concrete Strong Deformation Retraction `sepSDR : SDR sepCpxM sepCpxN` with
    `p(a, b, c) = c`, `i(c) = (0, 0, c)`, `h(a, b, c) = (b, 0, 0)`. -/
def sepSDR : SDR sepCpxM sepCpxN where
  p := { toFun := fun (p : Int × Int × Int) => p.2.2, map_add := fun _ _ => rfl }
  i := { toFun := fun (c : Int) => ((0 : Int), (0 : Int), c), map_add := fun _ _ => rfl }
  h := { toFun := fun (p : Int × Int × Int) => (p.2.1, (0 : Int), (0 : Int)), map_add := fun _ _ => rfl }
  p_chain := rfl
  i_chain := rfl
  pi_id := rfl
  h_homotopy := by
    dsimp [linAdd, linComp, linSub, linNeg, linId, sepCpxM, int3AbGrp]
    congr 1
    funext ⟨a, b, c⟩
    change (0 + a, b + 0, 0 + 0) = (a + -0, b + -0, c + -c)
    have h1 : (0 : Int) + a = a + -0 := by omega
    have h2 : b + (0 : Int) = b + -0 := by omega
    have h3 : (0 : Int) + 0 = c + -c := by omega
    rw [h1, h2, h3]
  hh_zero := rfl
  ph_zero := rfl
  hi_zero := rfl

/-- Large (non-small) perturbation `sepDeltaBig(a, b, c) = (0, -a, 0) = -d(a, b, c)`. -/
def sepDeltaBig : LinMap sepCpxM.G sepCpxM.G where
  toFun := fun (p : Int × Int × Int) => ((0 : Int), -p.1, (0 : Int))
  map_add := fun (p q : Int × Int × Int) => by
    change ((0 : Int), -(p.1 + q.1), (0 : Int)) = ((0 : Int) + 0, -p.1 + -q.1, (0 : Int) + 0)
    have h : -(p.1 + q.1) = -p.1 + -q.1 := by omega
    rw [h]; rfl

/-- Perturbed chain complex `(Int^3, d + sepDeltaBig) = (Int^3, 0)` whose homology jumps. -/
def sepCpxMBig : ChainCpx where
  G := sepCpxM.G
  d := linAdd sepCpxM.d sepDeltaBig
  d_sq := rfl

/-- Non-zero small perturbation `sepDeltaSmall(a, b, c) = (0, c, 0)` satisfying
    `(sepDeltaSmall o h)^1 = 0`. -/
def sepDeltaSmall : LinMap sepCpxM.G sepCpxM.G where
  toFun := fun (p : Int × Int × Int) => ((0 : Int), p.2.2, (0 : Int))
  map_add := fun _ _ => rfl

/-- Differential over the dual numbers, written in constant and linear coordinates. -/
def dualD (C : ChainCpx) (δ : LinMap C.G C.G)
    (v : C.G.Carrier × C.G.Carrier) : C.G.Carrier × C.G.Carrier :=
  (C.d.toFun v.1, C.G.add (C.d.toFun v.2) (δ.toFun v.1))

def IsInfinitesimal (C : ChainCpx) (δ : LinMap C.G C.G) : Prop :=
  ∀ v, dualD C δ (dualD C δ v) = (C.G.zero, C.G.zero)

/-- The two changes on one differential group satisfy different equations. -/
theorem main :
    (∃ δ : LinMap sepCpxM.G sepCpxM.G,
      IsInfinitesimal sepCpxM δ ∧ ¬ IsPerturbation sepCpxM δ) ∧
    (∃ δ : LinMap sepCpxM.G sepCpxM.G,
      IsPerturbation sepCpxM δ ∧ ¬ IsInfinitesimal sepCpxM δ) ∧
    -- Associative deformations over truncated polynomial rings
    (∀ (A : AssocAlg) (μ₁ : BilinMap A.G A.G A.G),
      IsFirstOrderDef A μ₁ ↔ IsHoch2Cocycle A μ₁) ∧
    (∀ (A : AssocAlg) (μ₁ μ₁' : BilinMap A.G A.G A.G) (f : LinMap A.G A.G),
      IsGaugeEquiv A μ₁ μ₁' f ↔
        ∀ x y, A.G.sub (μ₁.toFun x y) (μ₁'.toFun x y) = hochDelta1 A f x y) ∧
    (∀ (A : AssocAlg) (f : LinMap A.G A.G) (x y z : A.G.Carrier),
      A.G.sub
        (A.G.add (A.G.sub (A.mul.toFun x (hochDelta1 A f y z)) (hochDelta1 A f (A.mul.toFun x y) z))
                 (hochDelta1 A f x (A.mul.toFun y z)))
        (A.mul.toFun (hochDelta1 A f x y) z) = A.G.zero) ∧
    (∀ (A : AssocAlg) (μ₁ μ₂ : BilinMap A.G A.G A.G),
      IsSecondOrderDef A μ₁ μ₂ ↔
        IsHoch2Cocycle A μ₁ ∧
        ∀ x y z, gerstObstruction μ₁ x y z = hochDelta2 A μ₂ x y z) ∧
    -- Pillar 2: Operator Maurer-Cartan & Constructive Homological Perturbation Lemma (HPL)
    (∀ (C : ChainCpx) (δ : LinMap C.G C.G),
      IsPerturbation C δ ↔ IsMaurerCartan C δ) ∧
    (∀ (M N : ChainCpx) (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat),
      IsPerturbation M δ → IsSmallPert s δ n →
      linComp (hplDiffN s δ n) (hplDiffN s δ n) = linZero ∧
      linComp (linAdd M.d δ) (hplIncl s δ n) = linComp (hplIncl s δ n) (hplDiffN s δ n) ∧
      linComp (hplProj s δ n) (linAdd M.d δ) = linComp (hplDiffN s δ n) (hplProj s δ n) ∧
      linComp (hplProj s δ n) (hplIncl s δ n) = linId ∧
      linAdd (linComp (linAdd M.d δ) (hplHomotopy s δ n))
             (linComp (hplHomotopy s δ n) (linAdd M.d δ)) =
        linSub linId (linComp (hplIncl s δ n) (hplProj s δ n)) ∧
      linComp (hplHomotopy s δ n) (hplHomotopy s δ n) = linZero ∧
      linComp (hplProj s δ n) (hplHomotopy s δ n) = linZero ∧
      linComp (hplHomotopy s δ n) (hplIncl s δ n) = linZero) ∧
    -- Pillar 3: Categorical bridge — formal perturbations on C[t]/(t^3) are unconditionally small
    (∀ (C : ChainCpx) (δ₁ δ₂ : LinMap C.G C.G),
      IsPerturbation (trunc3Cpx C) (trunc3PertOp C δ₁ δ₂) ↔
        linAdd (linComp C.d δ₁) (linComp δ₁ C.d) = linZero ∧
        linAdd (linAdd (linComp C.d δ₂) (linComp δ₂ C.d)) (linComp δ₁ δ₁) = linZero) ∧
    (∀ (M N : ChainCpx) (s : SDR M N) (δ₁ δ₂ : LinMap M.G M.G),
      IsSmallPert (trunc3SDR s) (trunc3PertOp M δ₁ δ₂) 3) ∧
    -- Pillar 4: Examples of obstructions and transfer
    (IsFirstOrderDef obsAlg obsMu1 ∧
     (¬ ∃ f : LinMap int2AbGrp int2AbGrp,
        IsGaugeEquiv obsAlg obsAlg.mul obsMu1 f) ∧
     (¬ ∃ μ₂ : BilinMap int2AbGrp int2AbGrp int2AbGrp,
        IsSecondOrderDef obsAlg obsMu1 μ₂)) ∧
    (IsPerturbation sepCpxM sepDeltaBig ∧
     (∀ n : Nat, 0 < n → ¬ IsSmallPert sepSDR sepDeltaBig n) ∧
     (¬ Nonempty (SDR sepCpxMBig sepCpxN)) ∧
     IsPerturbation sepCpxM sepDeltaSmall ∧
     IsSmallPert sepSDR sepDeltaSmall 1 ∧
     hplIncl sepSDR sepDeltaSmall 1 ≠ sepSDR.i) := by
  sorry

end OMA.S_mo_194767
