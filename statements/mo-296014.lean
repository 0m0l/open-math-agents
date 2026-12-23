import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Fintype.Sum

/-!
# Quillen Superconnection Transgression for Quasi-Isomorphic Cochain Complexes (MO 296014)

Given two bounded cochain complexes of vector bundles with connections `(E^•, d_E, ∇_E)` and
`(F^•, d_F, ∇_F)` on a smooth compact manifold `X` and a quasi-isomorphism `φ : E^• → F^•`,
the Chern characters `ch(E^•, ∇_E) = str(exp(-∇_E^2))` and `ch(F^•, ∇_F) = str(exp(-∇_F^2))`
differ by an exact form `dH`, where `H` is constructed explicitly via Quillen's superconnection
transgression formula on the acyclic mapping cone `Cone(φ)`.

We formalize this from first principles in three pillars over any finite-dimensional differential
graded-commutative `ℚ`-algebra `(Ω, d)` (modeling `Ω^•(X)`):
1. **Quillen Superconnection Calculus & Rational Gaussian-Moment Transgression**:
   On `ℤ/2`-graded `Ω`-valued matrices with Koszul-signed product `⋆` and supertrace `str`, we
   prove the super-Bianchi identity `[A_t, F_t] = 0`, the exact differential transgression
   recurrence `d(Q_r) = -(r + 1) P_{r+1} + 2 P_{r-1}` when `v ⋆ v = I`, and the closed-form
   rational transgression identity `d(H) = ch(∇)` for `H = ∑_{j=0}^m (j!/2) Q_{2j+1}`.
2. **Mapping Cone Reduction for Quasi-Isomorphisms**:
   For any cochain map `φ : (E, d_E, A_E) → (F, d_F, A_F)` whose mapping cone `Cone(φ)` admits a
   contracting homotopy `h` (`d_C ⋆ h + h ⋆ d_C = I`, `h ⋆ h = 0`), we prove `d_C ⋆ d_C = 0`,
   `ch(Cone(φ), A_C) = ch(F, A_F) - ch(E, A_E)`, and the explicit transgression formula
   `ch(E, A_E) - ch(F, A_F) = d(-H(A_C, d_C + h))`.
3. **Concrete Non-Vacuous Realization**:
   On the concrete 2-dimensional de Rham algebra `ℚ[x]/(x^2) ⊗ Λ^•(dx, dy)`, we exhibit a
   quasi-isomorphism between bundles with connections `A_E = x dy` (`R_E = dx ∧ dy ≠ 0`) and
   `A_F = 0`, verifying `ch(E, A_E) - ch(F, A_F) ≠ 0` and exact transgression by `-H`.
-/

namespace OMA.S_mo_296014

/-- A finite-dimensional differential graded-commutative `ℚ`-algebra `(Ω, d)` with parity
involution `σ` (acting by `(-1)^k` on `k`-forms), modeling the de Rham complex `Ω^•(X)`. -/
structure GradedDGA (Ω : Type) [Ring Ω] [Algebra ℚ Ω] where
  /-- Top form degree (manifold dimension). -/
  dim : ℕ
  /-- Predicate for homogeneous `k`-forms. -/
  IsDeg : ℕ → Ω → Prop
  zero_mem : ∀ k, IsDeg k 0
  one_mem : IsDeg 0 1
  add_mem : ∀ k {a b}, IsDeg k a → IsDeg k b → IsDeg k (a + b)
  neg_mem : ∀ k {a}, IsDeg k a → IsDeg k (-a)
  smul_mem : ∀ k (q : ℚ) {a}, IsDeg k a → IsDeg k (q • a)
  mul_mem : ∀ {p q a b}, IsDeg p a → IsDeg q b → IsDeg (p + q) (a * b)
  vanish_above : ∀ {k a}, dim < k → IsDeg k a → a = 0
  /-- Parity involution `σ(ω) = (-1)^k ω` on `k`-forms. -/
  σ : Ω → Ω
  σ_add : ∀ a b, σ (a + b) = σ a + σ b
  σ_mul : ∀ a b, σ (a * b) = σ a * σ b
  σ_one : σ 1 = 1
  σ_smul : ∀ (q : ℚ) a, σ (q • a) = q • σ a
  σ_invol : ∀ a, σ (σ a) = a
  σ_deg : ∀ {k a}, IsDeg k a → σ a = ((-1 : ℤ) ^ k) • a
  comm_even_left : ∀ {a b}, σ a = a → a * b = b * a
  anticomm_odd : ∀ {a b}, σ a = -a → σ b = -b → a * b = -(b * a)
  /-- Exterior derivative `d`. -/
  d : Ω → Ω
  d_add : ∀ a b, d (a + b) = d a + d b
  d_smul : ∀ (q : ℚ) a, d (q • a) = q • d a
  d_sq : ∀ a, d (d a) = 0
  d_deg : ∀ {k a}, IsDeg k a → IsDeg (k + 1) (d a)
  d_σ : ∀ a, d (σ a) = -(σ (d a))
  d_mul : ∀ a b, d (a * b) = d a * b + σ a * d b

/-- `ℤ/2`-graded `Ω`-valued matrices of super-rank `(p, q)`. -/
abbrev SMat (p q : ℕ) (Ω : Type) := (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → Ω

/-- Parity of an index in `Fin p ⊕ Fin q` (`0` for even, `1` for odd). -/
def idxPar {p q : ℕ} : Fin p ⊕ Fin q → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Supertrace sign of an index in `Fin p ⊕ Fin q` (`+1` for even, `-1` for odd). -/
def idxSign {p q : ℕ} : Fin p ⊕ Fin q → ℤ
  | .inl _ => 1
  | .inr _ => -1

/-- Identity supermatrix. -/
def sMatId {p q : ℕ} {Ω : Type} [Zero Ω] [One Ω] : SMat p q Ω :=
  fun i j => if i = j then 1 else 0

/-- Koszul-signed supermatrix product in `Ω^• ⊗̂ End(E^+ ⊕ E^-)`. -/
def sMatMul {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M N : SMat p q Ω) : SMat p q Ω :=
  fun i k => ∑ j : Fin p ⊕ Fin q,
    M i j * (if idxPar i = idxPar j then N j k else D.σ (N j k))

/-- Entrywise exterior derivative on supermatrices. -/
def sMatDiff {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M : SMat p q Ω) : SMat p q Ω :=
  fun i j => D.d (M i j)

/-- Supertrace `str(M) = ∑_i (-1)^{|i|} M_{ii}`. -/
def sMatStr {p q : ℕ} {Ω : Type} [AddCommGroup Ω] (M : SMat p q Ω) : Ω :=
  ∑ i : Fin p ⊕ Fin q, idxSign i • M i i

/-- Even-block predicate (off-diagonal blocks vanish). -/
def IsEvenBlock {p q : ℕ} {Ω : Type} [Zero Ω] (M : SMat p q Ω) : Prop :=
  ∀ i j, idxPar i ≠ idxPar j → M i j = 0

/-- Odd-block predicate (diagonal blocks vanish). -/
def IsOddBlock {p q : ℕ} {Ω : Type} [Zero Ω] (M : SMat p q Ω) : Prop :=
  ∀ i j, idxPar i = idxPar j → M i j = 0

/-- Homogeneous form-degree predicate on supermatrices. -/
def IsMatDeg {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (k : ℕ) (M : SMat p q Ω) : Prop :=
  ∀ i j, D.IsDeg k (M i j)

/-- Supermatrix power `M^{⋆k}`. -/
def sMatPow {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M : SMat p q Ω) : ℕ → SMat p q Ω
  | 0 => sMatId
  | k + 1 => sMatMul D M (sMatPow D M k)

/-- Noncommutative binomial coefficient `W(k, r)`: sum of all words of length `k` in `(X, Y)`
containing exactly `r` occurrences of `Y` (the coefficient of `t^r` in `(X + t Y)^{⋆k}`). -/
def ncPowCoeff {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (X Y : SMat p q Ω) : ℕ → ℕ → SMat p q Ω
  | 0, 0 => sMatId
  | 0, _ + 1 => 0
  | k + 1, 0 => sMatMul D X (ncPowCoeff D X Y k 0)
  | k + 1, r + 1 =>
      sMatMul D X (ncPowCoeff D X Y k (r + 1)) + sMatMul D Y (ncPowCoeff D X Y k r)

/-- Curvature `R = dA + A ⋆ A` of a connection `1`-form `A`. -/
def curv {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (A : SMat p q Ω) : SMat p q Ω :=
  sMatDiff D A + sMatMul D A A

/-- Covariant derivative `∇(v) = dv + A ⋆ v + v ⋆ A` of an odd `0`-form endomorphism `v`. -/
def covDiff {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (A v : SMat p q Ω) : SMat p q Ω :=
  sMatDiff D v + sMatMul D A v + sMatMul D v A

/-- Chern character `ch(∇) = str(exp(-R)) = ∑_{k=0}^m ((-1)^k / k!) str(R^{⋆k})`. -/
def chernChar {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (A : SMat p q Ω) : Ω :=
  ∑ k ∈ Finset.range (D.dim + 1),
    (((-1 : ℚ) ^ k) / (Nat.factorial k : ℚ)) • sMatStr (sMatPow D (curv D A) k)

/-- Coefficient `P_r` of `t^r` in `str(exp(-(R + t ∇(v))))`. -/
def quillenP {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (A v : SMat p q Ω) (r : ℕ) : Ω :=
  ∑ k ∈ Finset.range (D.dim + 1),
    (((-1 : ℚ) ^ k) / (Nat.factorial k : ℚ)) •
      sMatStr (ncPowCoeff D (curv D A) (covDiff D A v) k r)

/-- Coefficient `Q_r` of `t^r` in `str(v ⋆ exp(-(R + t ∇(v))))`. -/
def quillenQ {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (A v : SMat p q Ω) (r : ℕ) : Ω :=
  ∑ k ∈ Finset.range (D.dim + 1),
    (((-1 : ℚ) ^ k) / (Nat.factorial k : ℚ)) •
      sMatStr (sMatMul D v (ncPowCoeff D (curv D A) (covDiff D A v) k r))

/-- Explicit Quillen transgression form `H(A, v) = ∑_{j=0}^m (j!/2) Q_{2j+1}` via rational
odd Gaussian moments `∫_0^∞ t^{2j+1} e^{-t^2} dt = j!/2`. -/
def quillenTransgression {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (A v : SMat p q Ω) : Ω :=
  ∑ j ∈ Finset.range (D.dim + 1),
    ((Nat.factorial j : ℚ) / 2) • quillenQ D A v (2 * j + 1)

/-- Convert a mapping-cone index in `Fin (qE + pF) ⊕ Fin (pE + qF)` to the tagged sum
`(Fin pE ⊕ Fin qE) ⊕ (Fin pF ⊕ Fin qF)`, encoding the degree-1 shift on `E`. -/
def coneIdx {pE qE pF qF : ℕ} :
    Fin (qE + pF) ⊕ Fin (pE + qF) → (Fin pE ⊕ Fin qE) ⊕ (Fin pF ⊕ Fin qF)
  | .inl i => Fin.addCases (fun a => .inl (.inr a)) (fun b => .inr (.inl b)) i
  | .inr j => Fin.addCases (fun a => .inl (.inl a)) (fun b => .inr (.inr b)) j

/-- Mapping-cone differential `d_C = [[-d_E, 0], [φ, d_F]]` on `Cone(φ) = E[1] ⊕ F`. -/
def coneDiff {pE qE pF qF : ℕ} {Ω : Type} [Neg Ω] [Zero Ω]
    (dE : SMat pE qE Ω) (dF : SMat pF qF Ω)
    (φ : (Fin pF ⊕ Fin qF) → (Fin pE ⊕ Fin qE) → Ω) :
    SMat (qE + pF) (pE + qF) Ω :=
  fun i j =>
    match coneIdx i, coneIdx j with
    | .inl a, .inl b => -(dE a b)
    | .inr a, .inl b => φ a b
    | .inl _, .inr _ => 0
    | .inr a, .inr b => dF a b

/-- Direct-sum connection `A_C = A_E[1] ⊕ A_F` on `Cone(φ) = E[1] ⊕ F`. -/
def coneConn {pE qE pF qF : ℕ} {Ω : Type} [Zero Ω]
    (AE : SMat pE qE Ω) (AF : SMat pF qF Ω) :
    SMat (qE + pF) (pE + qF) Ω :=
  fun i j =>
    match coneIdx i, coneIdx j with
    | .inl a, .inl b => AE a b
    | .inr a, .inr b => AF a b
    | _, _ => 0

/-- Concrete 2-dimensional de Rham algebra `ℚ[x]/(x^2) ⊗ Λ^•(dx, dy)`:
an element `(f0, f1, fx0, fx1, fy0, fy1, fxy0, fxy1)` represents
`(f0 + f1 x) + (fx0 + fx1 x) dx + (fy0 + fy1 x) dy + (fxy0 + fxy1 x) dx ∧ dy`. -/
structure ToyForm where
  f0 : ℚ
  f1 : ℚ
  fx0 : ℚ
  fx1 : ℚ
  fy0 : ℚ
  fy1 : ℚ
  fxy0 : ℚ
  fxy1 : ℚ
  deriving DecidableEq

/-- The 1-form `x dy` in `ToyForm`. -/
def toyXdy : ToyForm := ⟨0, 0, 0, 0, 0, 1, 0, 0⟩

/-- The 2-form `dx ∧ dy` in `ToyForm`. -/
def toyDxDy : ToyForm := ⟨0, 0, 0, 0, 0, 0, 1, 0⟩

/-- Main theorem for MO 296014: Quillen's superconnection transgression formula for
quasi-isomorphic cochain complexes of vector bundles with connections. -/
theorem main :
    -- Pillar 1: Quillen superconnection calculus & exact rational Gaussian-moment transgression
    (∀ (Ω : Type) [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω) (p q : ℕ)
        (A v : SMat p q Ω),
        IsEvenBlock A → IsMatDeg D 1 A →
        IsOddBlock v → IsMatDeg D 0 v →
        -- 1a. Super-Bianchi identity for F_t = R + t ∇(v) + t^2 v^2 at every t ∈ ℚ
        (∀ t : ℚ,
          let At : SMat p q Ω := A + t • v
          let Ft : SMat p q Ω := sMatDiff D At + sMatMul D At At
          sMatDiff D Ft + sMatMul D At Ft - sMatMul D Ft At = 0) ∧
        -- 1b. When v ⋆ v = I, exact transgression recurrence & closed-form formula d(H) = ch(∇)
        (sMatMul D v v = sMatId →
          quillenP D A v 0 = chernChar D A ∧
          (∀ r : ℕ,
            D.d (quillenQ D A v (r + 1)) =
              (2 : ℚ) • quillenP D A v r - ((r + 2 : ℕ) : ℚ) • quillenP D A v (r + 2)) ∧
          D.d (quillenTransgression D A v) = chernChar D A)) ∧
    -- Pillar 2: Mapping cone reduction & explicit transgression for quasi-isomorphic complexes
    (∀ (Ω : Type) [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
        (pE qE pF qF : ℕ)
        (dE AE : SMat pE qE Ω) (dF AF : SMat pF qF Ω)
        (φ : (Fin pF ⊕ Fin qF) → (Fin pE ⊕ Fin qE) → Ω),
        IsOddBlock dE → IsMatDeg D 0 dE → sMatMul D dE dE = 0 →
        IsEvenBlock AE → IsMatDeg D 1 AE →
        IsOddBlock dF → IsMatDeg D 0 dF → sMatMul D dF dF = 0 →
        IsEvenBlock AF → IsMatDeg D 1 AF →
        -- φ is an even 0-form cochain map: d_F φ = φ d_E
        (∀ i j, idxPar i ≠ idxPar j → φ i j = 0) →
        (∀ i j, D.IsDeg 0 (φ i j)) →
        (∀ i k, ∑ j, dF i j * φ j k = ∑ j, φ i j * dE j k) →
        -- 2a. Cone differential squares to zero and cone Chern character equals ch(F) - ch(E)
        sMatMul D (coneDiff dE dF φ) (coneDiff dE dF φ) = 0 ∧
        chernChar D (coneConn AE AF) = chernChar D AF - chernChar D AE ∧
        -- 2b. Given any contracting homotopy h of Cone(φ), H = -H_Quillen(A_C, d_C + h) satisfies
        --     ch(E, A_E) - ch(F, A_F) = d(H)
        (∀ h : SMat (qE + pF) (pE + qF) Ω,
          IsOddBlock h → IsMatDeg D 0 h →
          sMatMul D (coneDiff dE dF φ) h + sMatMul D h (coneDiff dE dF φ) = sMatId →
          sMatMul D h h = 0 →
          chernChar D AE - chernChar D AF =
            D.d (-(quillenTransgression D (coneConn AE AF) (coneDiff dE dF φ + h))))) ∧
    -- Pillar 3: Concrete non-vacuous realization on ToyForm = ℚ[x]/(x^2) ⊗ Λ^•(dx, dy)
    (∃ (_ : Ring ToyForm) (_ : Algebra ℚ ToyForm) (D : GradedDGA ToyForm),
      D.dim = 2 ∧
      D.d toyXdy = toyDxDy ∧
      toyDxDy ≠ 0 ∧
      let AE : SMat 1 0 ToyForm := fun _ _ => toyXdy
      let AF : SMat 1 0 ToyForm := 0
      let φ : (Fin 1 ⊕ Fin 0) → (Fin 1 ⊕ Fin 0) → ToyForm := fun _ _ => 1
      let h : SMat (0 + 1) (1 + 0) ToyForm :=
        fun i j => match i, j with | .inr _, .inl _ => 1 | _, _ => 0
      chernChar D AE - chernChar D AF = -toyDxDy ∧
      chernChar D AE - chernChar D AF ≠ 0 ∧
      chernChar D AE - chernChar D AF =
        D.d (-(quillenTransgression D (coneConn AE AF) (coneDiff 0 0 φ + h)))) := by
  sorry

end OMA.S_mo_296014
