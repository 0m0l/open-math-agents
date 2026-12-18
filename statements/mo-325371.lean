import Mathlib.Init

/-!
# Core of the Jordan Quiver Variety (MathOverflow 325371)

First-principles formalization of the geometry of the central fiber (Nakajima
Lagrangian core / punctual Quot scheme) `Λ(n, r) = π⁻¹(0)` of the Hilbert–Chow /
Uhlenbeck morphism `π : M_θ(n, r) → M_0(n, r)` for the framed Jordan quiver
variety (Gieseker moduli space) with dimension vector `(v, w) = (n, r)` and
stability parameter `θ < 0`:

1. **Pillar 1 (Exact Punctual Quot Identification & Free GL_n-Action)**:
   For any field `K` and any `n, r : Nat`, every `θ < 0`-stable ADHM quadruple
   `(B₁, B₂, i, j)` satisfying `[B₁, B₂] + i j = 0` and lying in the central
   fiber `π⁻¹(0)` satisfies `j = 0` and `[B₁, B₂] = 0`. Moreover, `GL_n(K)`
   preserves the moment map, stability, and central fiber conditions, and acts
   freely on stable quadruples.

2. **Pillar 2 (Exact Structure of `Λ(1, r) ≅ ℙ^{r-1}`)**:
   For `n = 1` and every `r ≥ 1`, `Λ(1, r)` consists precisely of quadruples
   `(0, 0, i, 0)` with `i ≠ 0`, and `GL_1`-orbits in `Λ(1, r)` correspond
   bijectively to projective space `ℙ^{r-1}(K)` (smooth, irreducible, of
   dimension `r - 1 = (1/2) dim M_θ(1, r) - 1`).

3. **Pillar 3 (Regular Nilpotent Open Chart `Λ^{reg}_{a₀}(n, r) ≃ 𝔸^{nr - 1}`
   and Dimension Formula)**:
   For every `n ≥ 1`, `r ≥ 1`, and column index `a₀ : Fin r`, the cyclic
   regular-nilpotent chart `B₁ = J_n`, `i_{n-1, a₀} ≠ 0` of `Λ(n, r)` is in
   exact bijection (modulo `GL_n`) with `K^{n-1} × K^{n(r-1)} ≅ 𝔸^{nr - 1}`,
   with `(n - 1) + n * (r - 1) = n * r - 1` and `2 * (n * r - 1) + 2 = 2 * n * r`.

4. **Pillar 4 (Sharp Smoothness vs. Singularity Dichotomy for `r = 1` vs. `r ≥ 2`)**:
   - For `n = 2, r = 1`, no central-fiber point can have `B₁ = B₂ = 0`, and
     `Λ(2, 1)` is in exact bijection with `ℙ¹(K)` (smooth of dimension `1`).
   - For every `n ≥ 2` and `r ≥ n` (in particular, `n = 2` and EVERY `r ≥ 2`),
     the zero-matrix point `p₀ = (0, 0, i₀, 0)` lies in `Λ(n, r)`, and its
     Zariski tangent space `T_{p₀} Λ(n, r)` (modulo infinitesimal `gl_n` gauge
     action) is in explicit bijection with `K^{n² + n r - 2}` (for `n = 2`,
     `K^{2r + 2}`), strictly exceeding `dim Λ(n, r) = n r - 1` (`n² + n r - 2 > n r - 1`).
     Hence, unlike `r = 1`, `Λ(2, r)` is already singular for every `r ≥ 2`.
-/

namespace OMA.S_mo_325371

/-! ## Section 1: Fields and Linear Algebra over `Fin` -/

/-- A commutative field from first principles. -/
structure FieldData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

/-- `m × n` matrix over a field `K`. -/
abbrev Mat (K : FieldData) (m n : Nat) := Fin m → Fin n → K.carrier

/-- Finite sum `∑_{i : Fin n} f i` in `K`. -/
def finSum (K : FieldData) : (n : Nat) → (Fin n → K.carrier) → K.carrier
  | 0, _ => K.zero
  | n + 1, f =>
      K.add (finSum K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (f ⟨n, Nat.lt_succ_self n⟩)

/-- Zero `m × n` matrix. -/
def matZero (K : FieldData) (m n : Nat) : Mat K m n :=
  fun _ _ => K.zero

/-- Identity `n × n` matrix. -/
def matId (K : FieldData) (n : Nat) : Mat K n n :=
  fun a b => if a.val = b.val then K.one else K.zero

/-- Matrix addition. -/
def matAdd (K : FieldData) {m n : Nat} (A B : Mat K m n) : Mat K m n :=
  fun a b => K.add (A a b) (B a b)

/-- Matrix negation. -/
def matNeg (K : FieldData) {m n : Nat} (A : Mat K m n) : Mat K m n :=
  fun a b => K.neg (A a b)

/-- Matrix scalar multiplication. -/
def matSmul (K : FieldData) {m n : Nat} (c : K.carrier) (A : Mat K m n) : Mat K m n :=
  fun a b => K.mul c (A a b)

/-- Matrix multiplication `A * B`. -/
def matMul (K : FieldData) {l m n : Nat} (A : Mat K l m) (B : Mat K m n) : Mat K l n :=
  fun a c => finSum K m (fun b => K.mul (A a b) (B b c))

/-- Matrix commutator `[A, B] = A B - B A`. -/
def matComm (K : FieldData) {n : Nat} (A B : Mat K n n) : Mat K n n :=
  matAdd K (matMul K A B) (matNeg K (matMul K B A))

/-- Matrix trace `Tr(A) = ∑_a A_{a, a}`. -/
def matTrace (K : FieldData) {n : Nat} (A : Mat K n n) : K.carrier :=
  finSum K n (fun a => A a a)

/-- Matrix-vector multiplication `A v`. -/
def matVec (K : FieldData) {m n : Nat} (A : Mat K m n) (v : Fin n → K.carrier) : Fin m → K.carrier :=
  fun a => finSum K n (fun b => K.mul (A a b) (v b))

/-- Evaluation of a word `w ∈ {B₁, B₂}^*` on two `n × n` matrices. -/
def wordEval (K : FieldData) {n : Nat} (B1 B2 : Mat K n n) : List Bool → Mat K n n
  | [] => matId K n
  | false :: ws => matMul K B1 (wordEval K B1 B2 ws)
  | true :: ws => matMul K B2 (wordEval K B1 B2 ws)

/-! ## Section 2: ADHM Quiver Variety, Stability, Central Fiber, and `GL_n` Action -/

/-- An ADHM representation `(B₁, B₂, i, j)` of the framed Jordan quiver with
    dimension vector `(n, r)`. -/
structure ADHMQuadruple (K : FieldData) (n r : Nat) where
  B1 : Mat K n n
  B2 : Mat K n n
  i : Mat K n r
  j : Mat K r n

/-- ADHM moment map equation `[B₁, B₂] + i j = 0`. -/
def IsMomentZero {K : FieldData} {n r : Nat} (Q : ADHMQuadruple K n r) : Prop :=
  matAdd K (matComm K Q.B1 Q.B2) (matMul K Q.i Q.j) = matZero K n n

/-- Linear subspace predicate on `K^n`. -/
def IsSubspace (K : FieldData) (n : Nat) (S : (Fin n → K.carrier) → Prop) : Prop :=
  S (fun _ => K.zero) ∧
  (∀ u v, S u → S v → S (fun a => K.add (u a) (v a))) ∧
  (∀ c v, S v → S (fun a => K.mul c (v a)))

/-- Nakajima `θ < 0` stability: every `(B₁, B₂)`-invariant subspace of `K^n`
    containing all columns of `i` equals `K^n`. -/
def IsStable {K : FieldData} {n r : Nat} (Q : ADHMQuadruple K n r) : Prop :=
  ∀ S : (Fin n → K.carrier) → Prop,
    IsSubspace K n S →
    (∀ v, S v → S (matVec K Q.B1 v)) →
    (∀ v, S v → S (matVec K Q.B2 v)) →
    (∀ b : Fin r, S (fun a => Q.i a b)) →
    ∀ v : Fin n → K.carrier, S v

/-- Central fiber (nullcone `π⁻¹(0)`) condition on an ADHM quadruple:
    all `j w(B₁, B₂) i` invariants vanish, `Tr(B₁) = Tr(B₂) = 0`, and every
    word of length `n` in `B₁, B₂` vanishes (simultaneous nilpotency). -/
def InCentralFiber {K : FieldData} {n r : Nat} (Q : ADHMQuadruple K n r) : Prop :=
  (∀ w : List Bool, matMul K Q.j (matMul K (wordEval K Q.B1 Q.B2 w) Q.i) = matZero K r r) ∧
  matTrace K Q.B1 = K.zero ∧
  matTrace K Q.B2 = K.zero ∧
  (∀ w : List Bool, w.length = n → wordEval K Q.B1 Q.B2 w = matZero K n n)

/-- Combined predicate for a point representing a class in the central fiber `Λ(n, r)`. -/
def IsCentralPoint {K : FieldData} {n r : Nat} (Q : ADHMQuadruple K n r) : Prop :=
  IsMomentZero Q ∧ IsStable Q ∧ InCentralFiber Q

/-- An invertible `n × n` matrix `g ∈ GL_n(K)`. -/
structure GLMat (K : FieldData) (n : Nat) where
  val : Mat K n n
  inv : Mat K n n
  mul_inv : matMul K val inv = matId K n
  inv_mul : matMul K inv val = matId K n

/-- Gauge action of `GL_n(K)` on ADHM quadruples:
    `g · (B₁, B₂, i, j) = (g B₁ g⁻¹, g B₂ g⁻¹, g i, j g⁻¹)`. -/
def glAct {K : FieldData} {n r : Nat} (g : GLMat K n) (Q : ADHMQuadruple K n r) :
    ADHMQuadruple K n r where
  B1 := matMul K (matMul K g.val Q.B1) g.inv
  B2 := matMul K (matMul K g.val Q.B2) g.inv
  i := matMul K g.val Q.i
  j := matMul K Q.j g.inv

/-- `GL_n(K)`-orbit equivalence of two ADHM quadruples. -/
def GLOrbitEquiv {K : FieldData} {n r : Nat} (Q1 Q2 : ADHMQuadruple K n r) : Prop :=
  ∃ g : GLMat K n, glAct g Q1 = Q2

/-- Projective proportionality of two nonzero vectors in `K^r`. -/
def ProjEquiv (K : FieldData) {r : Nat} (u v : Fin r → K.carrier) : Prop :=
  ∃ c : K.carrier, c ≠ K.zero ∧ ∀ a : Fin r, v a = K.mul c (u a)

/-! ## Section 3: Regular Nilpotent Open Chart `Λ^{reg}_{a₀}(n, r) ≃ 𝔸^{nr - 1}` -/

/-- Upper-shift regular nilpotent Jordan block `J_n` of size `n × n`. -/
def jordanBlock (K : FieldData) (n : Nat) : Mat K n n :=
  fun a b => if a.val + 1 = b.val then K.one else K.zero

/-- Strictly upper-triangular Toeplitz matrix `∑_{k=1}^{n-1} c_{k-1} J_n^k`
    (general nilpotent matrix commuting with `J_n`). -/
def nilpToeplitz (K : FieldData) (n : Nat) (c : Fin (n - 1) → K.carrier) : Mat K n n :=
  fun a b =>
    if h : a.val < b.val then
      c ⟨b.val - a.val - 1, by omega⟩
    else
      K.zero

/-- Insert a fixed column `col` at position `a₀ : Fin r` into an `n × (r - 1)` matrix. -/
def insertCol {K : FieldData} {n r : Nat} (a0 : Fin r)
    (col : Fin n → K.carrier) (M : Fin n → Fin (r - 1) → K.carrier) : Mat K n r :=
  fun a b =>
    if h1 : b.val = a0.val then col a
    else if h2 : b.val < a0.val then M a ⟨b.val, by omega⟩
    else M a ⟨b.val - 1, by omega⟩

/-- Standard last basis vector `e_{n-1} ∈ K^n` (for `n ≥ 1`). -/
def lastBasisVec (K : FieldData) (n : Nat) : Fin n → K.carrier :=
  fun a => if a.val + 1 = n then K.one else K.zero

/-- Explicit affine chart map `Φ : K^{n-1} × K^{n(r-1)} → Λ^{reg}_{a₀}(n, r)`. -/
def regChartMap (K : FieldData) (n r : Nat) (a0 : Fin r)
    (c : Fin (n - 1) → K.carrier) (M : Fin n → Fin (r - 1) → K.carrier) :
    ADHMQuadruple K n r where
  B1 := jordanBlock K n
  B2 := nilpToeplitz K n c
  i := insertCol a0 (lastBasisVec K n) M
  j := matZero K r n

/-! ## Section 4: Zero-Matrix Singular Point & Zariski Tangent Space -/

/-- Canonical full-rank framing matrix `i₀ = [I_n | 0] : K^r → K^n` for `n ≤ r`. -/
def stdFraming (K : FieldData) (n r : Nat) : Mat K n r :=
  fun a b => if a.val = b.val then K.one else K.zero

/-- The zero-matrix point `p₀(n, r) = (0, 0, [I_n | 0], 0) ∈ Λ(n, r)` for `n ≤ r`. -/
def originQuad (K : FieldData) (n r : Nat) : ADHMQuadruple K n r where
  B1 := matZero K n n
  B2 := matZero K n n
  i := stdFraming K n r
  j := matZero K r n

/-- First-order Zariski tangent vector `(dB₁, dB₂, di, dj)` to the central fiber
    at `Q = (B₁, B₂, i, j)` (satisfying the linearized moment map, trace-zero,
    and linearized `j i = 0` equations). -/
structure CentralFiberTangent (K : FieldData) {n r : Nat} (Q : ADHMQuadruple K n r) where
  dB1 : Mat K n n
  dB2 : Mat K n n
  di : Mat K n r
  dj : Mat K r n
  lin_moment :
    matAdd K (matAdd K (matComm K dB1 Q.B2) (matComm K Q.B1 dB2))
             (matAdd K (matMul K di Q.j) (matMul K Q.i dj)) = matZero K n n
  lin_trace1 : matTrace K dB1 = K.zero
  lin_trace2 : matTrace K dB2 = K.zero
  lin_ji : matAdd K (matMul K dj Q.i) (matMul K Q.j di) = matZero K r r

/-- Equivalence of tangent vectors modulo the infinitesimal `gl_n(K)` gauge action. -/
def TangentGaugeEquiv {K : FieldData} {n r : Nat} {Q : ADHMQuadruple K n r}
    (v1 v2 : CentralFiberTangent K Q) : Prop :=
  ∃ A : Mat K n n,
    v2.dB1 = matAdd K v1.dB1 (matComm K A Q.B1) ∧
    v2.dB2 = matAdd K v1.dB2 (matComm K A Q.B2) ∧
    v2.di = matAdd K v1.di (matMul K A Q.i) ∧
    v2.dj = matAdd K v1.dj (matNeg K (matMul K Q.j A))

/-- Explicit coordinate parameterization of the quotient Zariski tangent space
    `T_{p₀} Λ(n, r)` by `sl_n(K) × sl_n(K) × Mat_{n × (r - n)}(K)` of dimension
    `2(n² - 1) + n(r - n) = n² + n r - 2`. -/
def tangentCoordDim (n r : Nat) : Nat :=
  2 * (n * n - 1) + n * (r - n)

/-! ## Section 5: Main Theorem -/

/--
Main Theorem for MathOverflow 325371 (*Core of the Jordan quiver variety*):

1. **Exact Punctual Quot Identification & Free `GL_n`-Action**:
   Every point `Q ∈ Λ(n, r)` satisfies `Q.j = 0` and `[Q.B₁, Q.B₂] = 0`; `GL_n`
   preserves `IsCentralPoint` and acts freely on every stable quadruple.
2. **Exact Characterization of `Λ(1, r) ≅ ℙ^{r-1}`**:
   For `n = 1` and `r ≥ 1`, every `Q ∈ Λ(1, r)` has `B₁ = B₂ = 0`, `j = 0`, and
   `i ≠ 0`; two points lie in the same `GL_1`-orbit iff their framing vectors
   are projectively proportional; and every nonzero `v ∈ K^r` arises from a
   point in `Λ(1, r)`.
3. **Regular Nilpotent Affine Chart `Λ^{reg}_{a₀}(n, r) ≃ 𝔸^{nr - 1}` & Dimension**:
   For all `n ≥ 1`, `r ≥ 1`, and `a₀ : Fin r`, `regChartMap` lands in `Λ(n, r)`,
   is injective modulo `GL_n`, surjects onto all `GL_n`-orbits of stable
   central-fiber quadruples `(J_n, nilpToeplitz c, i, 0)` with `i_{n-1, a₀} ≠ 0`,
   and satisfies `(n - 1) + n * (r - 1) = n * r - 1` and
   `2 * (n * r - 1) + 2 = 2 * n * r`.
4. **Sharp Smoothness vs. Singularity Dichotomy (`r = 1` vs. `r ≥ 2`)**:
   - At `n = 2, r = 1`: no point in `Λ(2, 1)` has `B₁ = B₂ = 0`, and under
     decidable field equality, `GL_2`-orbits in `Λ(2, 1)` are in exact bijection
     with `ℙ¹(K)` (smooth of dimension `1`).
   - For all `n ≥ 2` and `r ≥ n` (in particular `n = 2` and every `r ≥ 2`):
     `originQuad K n r` lies in `Λ(n, r)`, there is a canonical gauge-invariant
     bijection between `T_{p₀} Λ(n, r) / gl_n` and `Fin (tangentCoordDim n r) → K`,
     and `tangentCoordDim n r = n * n + n * r - 2 > n * r - 1`.
5. **Non-Vacuity**: There exists a concrete field `K : FieldData` with decidable
   equality.
-/
theorem main :
    -- Pillar 1: Punctual Quot identification, GL_n invariance, and free action
    (∀ (K : FieldData) (n r : Nat) (Q : ADHMQuadruple K n r),
      (IsCentralPoint Q → Q.j = matZero K r n ∧ matComm K Q.B1 Q.B2 = matZero K n n) ∧
      (∀ g : GLMat K n, IsCentralPoint Q → IsCentralPoint (glAct g Q)) ∧
      (IsStable Q → ∀ g : GLMat K n, glAct g Q = Q → g.val = matId K n)) ∧
    -- Pillar 2: Exact bijection Λ(1, r) ≅ ℙ^{r-1}
    (∀ (K : FieldData) (r : Nat), 1 ≤ r →
      (∀ Q : ADHMQuadruple K 1 r, IsCentralPoint Q →
        Q.B1 = matZero K 1 1 ∧ Q.B2 = matZero K 1 1 ∧ Q.j = matZero K r 1 ∧
        ∃ a : Fin r, Q.i ⟨0, Nat.zero_lt_one⟩ a ≠ K.zero) ∧
      (∀ Q1 Q2 : ADHMQuadruple K 1 r, IsCentralPoint Q1 → IsCentralPoint Q2 →
        (GLOrbitEquiv Q1 Q2 ↔
          ProjEquiv K (Q1.i ⟨0, Nat.zero_lt_one⟩) (Q2.i ⟨0, Nat.zero_lt_one⟩))) ∧
      (∀ v : Fin r → K.carrier, (∃ a : Fin r, v a ≠ K.zero) →
        ∃ Q : ADHMQuadruple K 1 r, IsCentralPoint Q ∧ Q.i ⟨0, Nat.zero_lt_one⟩ = v)) ∧
    -- Pillar 3: Regular nilpotent open chart Λ^{reg}_{a₀}(n, r) ≃ 𝔸^{nr - 1} & dimension formula
    (∀ (K : FieldData) (n r : Nat), (hn : 1 ≤ n) → 1 ≤ r → ∀ (a0 : Fin r),
      (∀ c M, IsCentralPoint (regChartMap K n r a0 c M)) ∧
      (∀ c1 M1 c2 M2,
        GLOrbitEquiv (regChartMap K n r a0 c1 M1) (regChartMap K n r a0 c2 M2) →
        c1 = c2 ∧ M1 = M2) ∧
      (∀ (c : Fin (n - 1) → K.carrier) (i : Mat K n r),
        i ⟨n - 1, by omega⟩ a0 ≠ K.zero →
        ∃ M : Fin n → Fin (r - 1) → K.carrier,
          GLOrbitEquiv ⟨jordanBlock K n, nilpToeplitz K n c, i, matZero K r n⟩
                       (regChartMap K n r a0 c M)) ∧
      ((n - 1) + n * (r - 1) = n * r - 1 ∧ 2 * (n * r - 1) + 2 = 2 * n * r)) ∧
    -- Pillar 4a: Smoothness & non-existence of zero-matrix point for n = 2, r = 1
    (∀ (K : FieldData),
      (∀ Q : ADHMQuadruple K 2 1, IsCentralPoint Q →
        ¬ (Q.B1 = matZero K 2 2 ∧ Q.B2 = matZero K 2 2)) ∧
      ((∀ a b : K.carrier, Decidable (a = b)) →
        (∀ lam mu : K.carrier, (lam ≠ K.zero ∨ mu ≠ K.zero) →
          IsCentralPoint
            ⟨matSmul K lam (jordanBlock K 2), matSmul K mu (jordanBlock K 2),
             fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩) ∧
        (∀ lam1 mu1 lam2 mu2 : K.carrier,
          (lam1 ≠ K.zero ∨ mu1 ≠ K.zero) → (lam2 ≠ K.zero ∨ mu2 ≠ K.zero) →
          (GLOrbitEquiv
            ⟨matSmul K lam1 (jordanBlock K 2), matSmul K mu1 (jordanBlock K 2),
             fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩
            ⟨matSmul K lam2 (jordanBlock K 2), matSmul K mu2 (jordanBlock K 2),
             fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩ ↔
           ∃ c : K.carrier, c ≠ K.zero ∧ lam2 = K.mul c lam1 ∧ mu2 = K.mul c mu1)) ∧
        (∀ Q : ADHMQuadruple K 2 1, IsCentralPoint Q →
          ∃ lam mu : K.carrier, (lam ≠ K.zero ∨ mu ≠ K.zero) ∧
            GLOrbitEquiv Q
              ⟨matSmul K lam (jordanBlock K 2), matSmul K mu (jordanBlock K 2),
               fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩))) ∧
    -- Pillar 4b: Singularity at p₀(n, r) for all n ≥ 2, r ≥ n (in particular n = 2, every r ≥ 2)
    (∀ (K : FieldData) (n r : Nat), 2 ≤ n → n ≤ r →
      IsCentralPoint (originQuad K n r) ∧
      (∃ (toCoord : CentralFiberTangent K (originQuad K n r) →
            (Fin (tangentCoordDim n r) → K.carrier))
         (fromCoord : (Fin (tangentCoordDim n r) → K.carrier) →
            CentralFiberTangent K (originQuad K n r)),
        (∀ v1 v2, TangentGaugeEquiv v1 v2 ↔ toCoord v1 = toCoord v2) ∧
        (∀ x, toCoord (fromCoord x) = x)) ∧
      tangentCoordDim n r = n * n + n * r - 2 ∧
      n * r - 1 < tangentCoordDim n r) ∧
    -- Non-vacuity witness
    (∃ K : FieldData, Nonempty (∀ a b : K.carrier, Decidable (a = b))) := by
  sorry

end OMA.S_mo_325371
