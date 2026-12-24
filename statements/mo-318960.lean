import Mathlib.Algebra.Field.Basic

/-!
# MathOverflow 318960: Algebraic Theta-Functions of Level 2 on a Legendre Elliptic Curve

Formalization of Mumford's level-2 theta group `G(D)`, its explicit action on
`H^0(E, D) = <1, 1/x>`, and the canonical algebraic theta-functions for the
Legendre elliptic curve `E : y^2 = x(x - 1)(x - λ)` (`λ ∈ k \ {0, 1}`,
`char(k) ≠ 2`) with ample divisor `D = 2 P_0` (`P_0 = (0, 0)`).

We formalize from first principles:
1. The 2-torsion group `E2 = {∞, P_0, P_1, P_λ}` with its Klein four-group law `e2Add`,
   and the geometric translation maps `transX`, `transY` on affine points of
   `E : y^2 = x(x - 1)(x - λ)`.
2. The canonical rational functions `canonFn` with `div(f_P) = 2(P + P_0) - 2 P_0`:
   `f_∞ = 1`, `f_{P_0} = 1/x`, `f_{P_1} = (x - λ)/x`, `f_{P_λ} = (x - 1)/x`,
   and the exact 2-cocycle `thetaCocycle` satisfying
   `f_P(x) * f_Q(T_P^*(x)) = ω(P, Q) * f_{P+Q}(x)`.
3. The theta group `G(D)` (`ThetaElem`, `thetaOne`, `thetaMul`, `thetaInv`) as a
   non-abelian central extension `1 → k^* → G(D) → E[2] → 0` whose commutator
   pairing is the nondegenerate alternating Weil pairing `weilPairing`.
4. The space of global sections `H^0(E, D) = <1, 1/x>` (`SectionH0`, `evalSection`)
   and the explicit Mumford action `thetaAct` satisfying
   `((P, c * f_P) · s)(x) = c * f_P(x) * s(T_P^*(x))`, forming an irreducible
   weight-1 representation of `G(D)` over `k`.
5. Mumford's canonical algebraic theta-functions `theta0`, `theta1` when
   `μ^2 = λ` and `ν^2 = 1 - λ`, realizing the standard level-2 Schrödinger
   representation of the Heisenberg group `G(D)`.
-/

namespace OMA.S_mo_318960

/-- The 2-torsion subgroup `E[2] = {∞, P_0, P_1, P_λ}` of `E : y^2 = x(x - 1)(x - λ)`. -/
inductive E2 where
  | inf
  | p0
  | p1
  | plam

/-- Group addition on the 2-torsion subgroup `E[2]` (Klein four-group). -/
def e2Add : E2 → E2 → E2
  | .inf, q => q
  | p, .inf => p
  | .p0, .p0 => .inf
  | .p1, .p1 => .inf
  | .plam, .plam => .inf
  | .p0, .p1 => .plam
  | .p1, .p0 => .plam
  | .p0, .plam => .p1
  | .plam, .p0 => .p1
  | .p1, .plam => .p0
  | .plam, .p1 => .p0

/-- Affine Legendre elliptic curve equation `y^2 = x(x - 1)(x - λ)`. -/
def OnLegendre {k : Type} [Field k] (lam x y : k) : Prop :=
  y * y = x * (x - 1) * (x - lam)

/-- Translation `T_P^*(x) = x(Q + P)` on the `x`-coordinate by `P ∈ E[2]`. -/
def transX {k : Type} [Field k] (lam : k) : E2 → k → k
  | .inf, x => x
  | .p0, x => lam / x
  | .p1, x => (x - lam) / (x - 1)
  | .plam, x => lam * (x - 1) / (x - lam)

/-- Translation `T_P^*(y) = y(Q + P)` on the `y`-coordinate by `P ∈ E[2]`. -/
def transY {k : Type} [Field k] (lam : k) : E2 → k → k → k
  | .inf, _, y => y
  | .p0, x, y => -(lam * y) / (x * x)
  | .p1, x, y => -((1 - lam) * y) / ((x - 1) * (x - 1))
  | .plam, x, y => -(lam * (lam - 1) * y) / ((x - lam) * (x - lam))

/-- Canonical rational function `f_P ∈ k(E)^*` with `div(f_P) = 2(P + P_0) - 2 P_0`. -/
def canonFn {k : Type} [Field k] (lam : k) : E2 → k → k
  | .inf, _ => 1
  | .p0, x => 1 / x
  | .p1, x => (x - lam) / x
  | .plam, x => (x - 1) / x

/-- The 2-cocycle `ω(P, Q) ∈ k^*` satisfying `f_P(x) * f_Q(T_P^*(x)) = ω(P, Q) * f_{P+Q}(x)`. -/
def thetaCocycle {k : Type} [Field k] (lam : k) : E2 → E2 → k
  | .inf, _ => 1
  | _, .inf => 1
  | .p0, .p0 => 1 / lam
  | .p0, .p1 => -1
  | .p0, .plam => -(1 / lam)
  | .p1, .p0 => 1
  | .p1, .p1 => 1 - lam
  | .p1, .plam => 1 - lam
  | .plam, .p0 => 1 / lam
  | .plam, .p1 => lam - 1
  | .plam, .plam => (lam - 1) / lam

/-- The alternating Weil pairing `e_D : E[2] × E[2] → {±1} ⊂ k^*`. -/
def weilPairing {k : Type} [Field k] : E2 → E2 → k
  | .inf, _ => 1
  | _, .inf => 1
  | .p0, .p0 => 1
  | .p1, .p1 => 1
  | .plam, .plam => 1
  | .p0, .p1 => -1
  | .p1, .p0 => -1
  | .p0, .plam => -1
  | .plam, .p0 => -1
  | .p1, .plam => -1
  | .plam, .p1 => -1

/-- An element `(P, c * f_P)` of the theta group `G(D)` (valid when `scalar ≠ 0`). -/
structure ThetaElem (k : Type) where
  pt : E2
  scalar : k

/-- Identity element `(∞, 1)` of `G(D)`. -/
def thetaOne {k : Type} [Field k] : ThetaElem k :=
  ⟨.inf, 1⟩

/-- Group multiplication `(P, f) · (Q, h) = (P + Q, f * T_P^*(h))` on `G(D)`. -/
def thetaMul {k : Type} [Field k] (lam : k) (g h : ThetaElem k) : ThetaElem k :=
  ⟨e2Add g.pt h.pt, g.scalar * h.scalar * thetaCocycle lam g.pt h.pt⟩

/-- Group inverse in `G(D)`. -/
def thetaInv {k : Type} [Field k] (lam : k) (g : ThetaElem k) : ThetaElem k :=
  ⟨g.pt, (g.scalar * thetaCocycle lam g.pt g.pt)⁻¹⟩

/-- An element `c0 * 1 + c1 * (1/x)` of `H^0(E, 2 P_0) = <1, 1/x>`. -/
structure SectionH0 (k : Type) where
  c0 : k
  c1 : k

/-- Evaluation of a section `s = c0 + c1 / x ∈ H^0(E, 2 P_0)` at `x`. -/
def evalSection {k : Type} [Field k] (s : SectionH0 k) (x : k) : k :=
  s.c0 + s.c1 / x

/-- Scalar multiplication on `H^0(E, 2 P_0)`. -/
def smulSection {k : Type} [Field k] (a : k) (s : SectionH0 k) : SectionH0 k :=
  ⟨a * s.c0, a * s.c1⟩

/-- Addition on `H^0(E, 2 P_0)`. -/
def addSection {k : Type} [Field k] (s t : SectionH0 k) : SectionH0 k :=
  ⟨s.c0 + t.c0, s.c1 + t.c1⟩

/-- Explicit action of `G(D)` on `H^0(E, 2 P_0) = <1, 1/x>`. -/
def thetaAct {k : Type} [Field k] (lam : k) (g : ThetaElem k) (s : SectionH0 k) : SectionH0 k :=
  match g.pt with
  | .inf => ⟨g.scalar * s.c0, g.scalar * s.c1⟩
  | .p0 => ⟨g.scalar * (s.c1 / lam), g.scalar * s.c0⟩
  | .p1 => ⟨g.scalar * (s.c0 + s.c1), g.scalar * (-(lam * s.c0) - s.c1)⟩
  | .plam => ⟨g.scalar * (s.c0 + s.c1 / lam), g.scalar * (-s.c0 - s.c1)⟩

/-- First canonical algebraic theta-function `θ_0(x) = 1 + μ/x` (where `μ^2 = λ`). -/
def theta0 {k : Type} [Field k] (mu : k) : SectionH0 k :=
  ⟨1, mu⟩

/-- Second canonical algebraic theta-function `θ_1(x) = ((1 + μ)/ν)(1 - μ/x)`. -/
def theta1 {k : Type} [Field k] (mu nu : k) : SectionH0 k :=
  ⟨(1 + mu) / nu, -((1 + mu) * mu / nu)⟩

/--
Complete characterization of the level-2 theta group `G(D)`, its action on
`H^0(E, D) = <1, 1/x>`, and the canonical algebraic theta-functions for
`E : y^2 = x(x - 1)(x - λ)` and `D = 2 P_0`.
-/
theorem main :
    ∀ {k : Type} [Field k] (lam : k),
      (2 : k) ≠ 0 → lam ≠ 0 → lam ≠ 1 →
      -- 1. Geometric 2-torsion translations preserve `E` and satisfy the `E[2]` group law.
      (∀ (P Q : E2) (x y : k),
        OnLegendre lam x y → x ≠ 0 → x ≠ 1 → x ≠ lam →
        OnLegendre lam (transX lam P x) (transY lam P x y) ∧
        transX lam P (transX lam Q x) = transX lam (e2Add P Q) x ∧
        transY lam P (transX lam Q x) (transY lam Q x y) = transY lam (e2Add P Q) x y) ∧
      -- 2. Function-field 2-cocycle identity for `div(f_P) = 2(P + P_0) - 2 P_0`.
      (∀ (P Q : E2) (x : k),
        x ≠ 0 → x ≠ 1 → x ≠ lam →
        canonFn lam P x * canonFn lam Q (transX lam P x) =
          thetaCocycle lam P Q * canonFn lam (e2Add P Q) x) ∧
      -- 3. `G(D)` is a group with commutator given by the Weil pairing and center `k^*`.
      (∀ (g h r : ThetaElem k),
        (g.scalar ≠ 0 → h.scalar ≠ 0 → (thetaMul lam g h).scalar ≠ 0) ∧
        (g.scalar ≠ 0 → (thetaInv lam g).scalar ≠ 0) ∧
        thetaMul lam (thetaMul lam g h) r = thetaMul lam g (thetaMul lam h r) ∧
        thetaMul lam thetaOne g = g ∧
        thetaMul lam g thetaOne = g ∧
        (g.scalar ≠ 0 → thetaMul lam g (thetaInv lam g) = thetaOne) ∧
        (g.scalar ≠ 0 → thetaMul lam (thetaInv lam g) g = thetaOne) ∧
        thetaMul lam g h = thetaMul lam ⟨.inf, weilPairing g.pt h.pt⟩ (thetaMul lam h g)) ∧
      (∀ (g : ThetaElem k), g.scalar ≠ 0 →
        ((∀ (h : ThetaElem k), h.scalar ≠ 0 → thetaMul lam g h = thetaMul lam h g) ↔
          g.pt = .inf)) ∧
      -- 4. Exact Mumford action of `G(D)` on `H^0(E, D) = <1, 1/x>` and irreducibility.
      (∀ (g h : ThetaElem k) (s : SectionH0 k),
        (∀ (x : k), x ≠ 0 → x ≠ 1 → x ≠ lam →
          evalSection (thetaAct lam g s) x =
            g.scalar * canonFn lam g.pt x * evalSection s (transX lam g.pt x)) ∧
        thetaAct lam thetaOne s = s ∧
        thetaAct lam (thetaMul lam g h) s = thetaAct lam g (thetaAct lam h s)) ∧
      (¬ ∃ (v : SectionH0 k),
        (v.c0 ≠ 0 ∨ v.c1 ≠ 0) ∧
        ∀ (g : ThetaElem k), g.scalar ≠ 0 →
          ∃ (a : k), thetaAct lam g v = smulSection a v) ∧
      -- 5. Canonical algebraic theta-functions and Schrödinger representation of `G(D)`.
      (∀ (mu nu : k), mu * mu = lam → nu * nu = 1 - lam →
        let g0 : ThetaElem k := ⟨.p0, mu⟩
        let g1 : ThetaElem k := ⟨.p1, nu⁻¹⟩
        let t0 : SectionH0 k := theta0 mu
        let t1 : SectionH0 k := theta1 mu nu
        thetaMul lam g0 g0 = thetaOne ∧
        thetaMul lam g1 g1 = thetaOne ∧
        thetaMul lam g0 g1 = thetaMul lam ⟨.inf, -1⟩ (thetaMul lam g1 g0) ∧
        thetaAct lam g0 t0 = t0 ∧
        thetaAct lam g0 t1 = smulSection (-1) t1 ∧
        thetaAct lam g1 t0 = t1 ∧
        thetaAct lam g1 t1 = t0 ∧
        ∀ (s : SectionH0 k), ∃ (a b : k),
          s = addSection (smulSection a t0) (smulSection b t1) ∧
          ∀ (a' b' : k),
            s = addSection (smulSection a' t0) (smulSection b' t1) →
            a' = a ∧ b' = b) := by
  sorry

end OMA.S_mo_318960
