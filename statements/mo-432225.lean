import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Basic

/-!
# Formalization of MO-432225

Malkoun's Weyl- and SU(2)-equivariant polynomial map on regular Cartan triples:

Given a finite crystallographic root system `Δ` in a real Euclidean Cartan
subalgebra `t = ℝ^r` (arising from a compact semisimple Lie group `G` with
maximal torus `T` and Weyl group `W`), an integral weight `λ ∈ t*` with Weyl
orbit `O = W · λ`, and a regular Cartan triple `x ∈ (t ⊗ ℝ^3)_0` (meaning
`α(x) ≠ 0 ∈ ℝ^3` for all `α ∈ Δ`), choose for each root `α ∈ Δ` a Hopf lift
`(u_α, v_α) ∈ ℂ^2 \ {0}` of `α(x) ∈ ℝ^3 \ {0}` and set `h_α(t) = u_α t - v_α`.
For each `λ' ∈ O`, define the complex polynomial

  `p_{λ'}(x; t) = ∏_{α ∈ Δ} h_α(t)^{max(0, ⟨H_α, λ'⟩)}`.

We establish from first principles:
1. Existence and projective uniqueness of Hopf lifts (hence well-definedness of
   `p_{λ'}(x)` up to `ℂˣ`, independent of the choice of Hopf lifts), together
   with antipodal linear independence of `h_{α(x)}` and `h_{(-α)(x)}`.
2. Constant formal degree `d(λ') = d(λ)` across the Weyl orbit `O`, exact
   non-vanishing and degree bound `natDegree (p_{λ'}(x)) ≤ d(λ)`, exact
   Weyl-equivariance `p_{λ'}(w · x) ∼ p_{w⁻¹ · λ'}(x)`, and exact
   SU(2)-equivariance `p_{λ'}(g · x) ∼ su2PolyAct g d(λ) (p_{λ'}(x))`.
3. Concrete specialization to the root system `A_{n-1}` (`G = SU(n)`, `n ≥ 2`)
   and fundamental weight `λ = e_0`: the map recovers the Atiyah–Sutcliffe
   polynomials `p_{e_k}(x; t) = ∏_{j ≠ k} h_{x_k - x_j}(t)` of formal degree
   `n - 1`, and for `n = 2` (`A_1`) the two polynomials `(p_{e_0}, p_{e_1})`
   are always `ℂ`-linearly independent.
-/

namespace OMA.S_mo_432225

open scoped BigOperators
open Polynomial

/-- The Hopf map `π : ℂ² → ℝ³`,
`π(u, v) = (2 Re(u v̄), 2 Im(u v̄), |u|² - |v|²)`. -/
def hopfMap (u v : ℂ) : Fin 3 → ℝ :=
  fun i =>
    match i with
    | ⟨0, _⟩ => 2 * (u * star v).re
    | ⟨1, _⟩ => 2 * (u * star v).im
    | ⟨2, _⟩ => Complex.normSq u - Complex.normSq v

/-- The linear polynomial `h_{(u,v)}(t) = u t - v ∈ ℂ[t]` attached to a Hopf lift. -/
noncomputable def hopfFactor (u v : ℂ) : Polynomial ℂ :=
  C u * X - C v

/-- Projective equivalence of complex polynomials: `Q = c · P` for some `c ∈ ℂˣ`. -/
def PolyProjEq (P Q : Polynomial ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ Q = C c * P

/-- Elements of `SU(2)`, represented as `[[a, b], [-b̄, ā]]` with `|a|² + |b|² = 1`. -/
structure SU2 where
  a : ℂ
  b : ℂ
  det_one : Complex.normSq a + Complex.normSq b = 1

/-- Adjoint action of `SU(2)` on `ℝ³ ≅ su(2)` (via conjugation `g H(w) g*`). -/
def su2Ad (g : SU2) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let z : ℂ := (w 0 : ℂ) + Complex.I * (w 1 : ℂ)
  let z' : ℂ := g.a ^ 2 * z - g.b ^ 2 * star z - 2 * g.a * g.b * (w 2 : ℂ)
  fun i =>
    match i with
    | ⟨0, _⟩ => z'.re
    | ⟨1, _⟩ => z'.im
    | ⟨2, _⟩ =>
      (Complex.normSq g.a - Complex.normSq g.b) * w 2 +
        2 * (g.a * star g.b * z).re

/-- Homogenized Möbius action of `SU(2)` on polynomials of formal degree `d`:
`∑_{k ≤ d} c_k t^k ↦ ∑_{k ≤ d} c_k (a t + b̄)^k (-b t + ā)^{d - k}`. -/
noncomputable def su2PolyAct (g : SU2) (d : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (d + 1),
    C (P.coeff k) * (C g.a * X + C (star g.b)) ^ k *
      (C (-g.b) * X + C (star g.a)) ^ (d - k)

/-- Standard Euclidean inner product on `ℝ^r`. -/
def dot {r : ℕ} (u v : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, u i * v i

/-- Orthogonal reflection across the hyperplane `α^⊥` in `ℝ^r`. -/
noncomputable def rootRefl {r : ℕ} (α v : Fin r → ℝ) : Fin r → ℝ :=
  fun i => v i - (2 * dot α v / dot α α) * α i

/-- A finite crystallographic root system in the Euclidean Cartan space `ℝ^r`. -/
structure RootSys (r : ℕ) where
  roots : Finset (Fin r → ℝ)
  nonzero : ∀ α ∈ roots, α ≠ 0
  refl_mem : ∀ α ∈ roots, ∀ β ∈ roots, rootRefl α β ∈ roots
  pair_int : ∀ α ∈ roots, ∀ β ∈ roots, ∃ k : ℤ, 2 * dot α β / dot α α = (k : ℝ)

/-- An integral weight `λ` for a root system `R` satisfies `⟨H_α, λ⟩ ∈ ℤ` for all `α ∈ Δ`. -/
def IsIntegralWeight {r : ℕ} (R : RootSys r) (lam : Fin r → ℝ) : Prop :=
  ∀ α ∈ R.roots, ∃ k : ℤ, 2 * dot α lam / dot α α = (k : ℝ)

/-- Elements of the Weyl group represented as finite words in root reflections. -/
abbrev WeylWord {r : ℕ} (R : RootSys r) := List { α : Fin r → ℝ // α ∈ R.roots }

/-- Action of a Weyl word on `ℝ^r` by composition of orthogonal reflections. -/
noncomputable def weylAct {r : ℕ} {R : RootSys r} : WeylWord R → (Fin r → ℝ) → (Fin r → ℝ)
  | [], v => v
  | α :: ws, v => rootRefl α.1 (weylAct ws v)

/-- Inverse of a Weyl word (reversing the sequence of reflections). -/
def weylInv {r : ℕ} {R : RootSys r} (w : WeylWord R) : WeylWord R :=
  w.reverse

/-- A Cartan triple `x ∈ t ⊗ ℝ³`, represented as `Fin 3 → (Fin r → ℝ)`. -/
abbrev CartanTriple (r : ℕ) := Fin 3 → (Fin r → ℝ)

/-- Evaluation of a root `α ∈ t*` on a Cartan triple `x ∈ t ⊗ ℝ³`, giving a vector in `ℝ³`. -/
def evalRoot {r : ℕ} (α : Fin r → ℝ) (x : CartanTriple r) : Fin 3 → ℝ :=
  fun j => dot α (x j)

/-- A Cartan triple `x` is regular if `α(x) ≠ 0 ∈ ℝ³` for every root `α ∈ Δ`. -/
def IsRegular {r : ℕ} (R : RootSys r) (x : CartanTriple r) : Prop :=
  ∀ α ∈ R.roots, evalRoot α x ≠ 0

/-- Weyl group action on Cartan triples (acting componentwise on `t`). -/
noncomputable def weylActTriple {r : ℕ} {R : RootSys r} (w : WeylWord R)
    (x : CartanTriple r) : CartanTriple r :=
  fun j => weylAct w (x j)

/-- `SU(2)` adjoint action on Cartan triples (acting on the `ℝ³` factor). -/
def su2ActTriple {r : ℕ} (g : SU2) (x : CartanTriple r) : CartanTriple r :=
  fun j i => su2Ad g (fun k => x k i) j

/-- A valid assignment of Hopf lifts `(u_α, v_α) ∈ ℂ² \ {0}` for a regular Cartan triple `x`. -/
def IsHopfLiftTable {r : ℕ} (R : RootSys r) (x : CartanTriple r)
    (L : (Fin r → ℝ) → ℂ × ℂ) : Prop :=
  ∀ α ∈ R.roots, L α ≠ (0, 0) ∧ hopfMap (L α).1 (L α).2 = evalRoot α x

/-- The non-negative integer exponent `max(0, ⟨H_α, λ⟩)` for an integral weight `λ`. -/
noncomputable def posWeightExp {r : ℕ} (α lam : Fin r → ℝ) : ℕ :=
  Int.toNat (Int.floor (2 * dot α lam / dot α α))

/-- Formal degree `d(λ) = ∑_{α ∈ Δ} max(0, ⟨H_α, λ⟩)` of Malkoun's polynomial `p_λ`. -/
noncomputable def malkounDeg {r : ℕ} (R : RootSys r) (lam : Fin r → ℝ) : ℕ :=
  ∑ α ∈ R.roots, posWeightExp α lam

/-- Malkoun's polynomial `p_{λ'}(x; t) = ∏_{α ∈ Δ} h_α(t)^{max(0, ⟨H_α, λ'⟩)}`. -/
noncomputable def malkounPoly {r : ℕ} (R : RootSys r) (L : (Fin r → ℝ) → ℂ × ℂ)
    (lam' : Fin r → ℝ) : Polynomial ℂ :=
  ∏ α ∈ R.roots, (hopfFactor (L α).1 (L α).2) ^ (posWeightExp α lam')

/-- Standard basis vector `e_i ∈ ℝ^n`. -/
def stdBasis (n : ℕ) (i : Fin n) : Fin n → ℝ :=
  fun k => if k = i then 1 else 0

/-- The root `e_i - e_j ∈ ℝ^n` of type `A_{n-1}`. -/
def rootA (n : ℕ) (i j : Fin n) : Fin n → ℝ :=
  fun k => stdBasis n i k - stdBasis n j k

/-- The finite set of roots `Δ(A_{n-1}) = {e_i - e_j | i ≠ j}` in `ℝ^n`. -/
noncomputable def rootsA (n : ℕ) : Finset (Fin n → ℝ) :=
  letI := Classical.decEq (Fin n → ℝ)
  ((Finset.univ : Finset (Fin n)).offDiag).image (fun p => rootA n p.1 p.2)

/-- Main theorem establishing the Hopf-lift well-definedness, antipodal linear
independence, constant orbit formal degree, Weyl- and SU(2)-equivariance of
Malkoun's map `F_O`, and its exact recovery of the Atiyah–Sutcliffe map for
`A_{n-1}` (`SU(n)`). -/
theorem main :
    -- (1) Hopf lift existence, projective uniqueness, and antipodal linear independence
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      (∃ u v : ℂ, (u, v) ≠ (0, 0) ∧ hopfMap u v = w) ∧
      (∀ u₁ v₁ u₂ v₂ : ℂ,
        (u₁, v₁) ≠ (0, 0) → (u₂, v₂) ≠ (0, 0) →
        hopfMap u₁ v₁ = w → hopfMap u₂ v₂ = w →
        PolyProjEq (hopfFactor u₁ v₁) (hopfFactor u₂ v₂)) ∧
      (∀ u v : ℂ, (u, v) ≠ (0, 0) → hopfMap u v = w →
        hopfMap (-star v) (star u) = -w ∧
        ∀ c₁ c₂ : ℂ,
          C c₁ * hopfFactor u v + C c₂ * hopfFactor (-star v) (star u) = 0 →
          c₁ = 0 ∧ c₂ = 0)) ∧
    -- (2) Well-definedness, constant orbit degree, Weyl-equivariance, and SU(2)-equivariance
    (∀ (r : ℕ) (R : RootSys r) (lam : Fin r → ℝ),
      IsIntegralWeight R lam →
      ∀ (x : CartanTriple r), IsRegular R x →
      -- (2a) Lift table exists and `malkounPoly` is projectively independent of lift choices
      (∃ L, IsHopfLiftTable R x L) ∧
      (∀ L₁ L₂, IsHopfLiftTable R x L₁ → IsHopfLiftTable R x L₂ →
        ∀ w : WeylWord R,
          PolyProjEq (malkounPoly R L₁ (weylAct w lam)) (malkounPoly R L₂ (weylAct w lam))) ∧
      -- (2b) Non-vanishing, constant formal degree on the Weyl orbit, and degree bound
      (∀ L, IsHopfLiftTable R x L → ∀ w : WeylWord R,
        malkounDeg R (weylAct w lam) = malkounDeg R lam ∧
        malkounPoly R L (weylAct w lam) ≠ 0 ∧
        (malkounPoly R L (weylAct w lam)).natDegree ≤ malkounDeg R lam) ∧
      -- (2c) Weyl-equivariance: `p_{λ'}(w · x) ∼ p_{w⁻¹ · λ'}(x)`
      (∀ (w : WeylWord R),
        IsRegular R (weylActTriple w x) ∧
        ∀ L L', IsHopfLiftTable R x L → IsHopfLiftTable R (weylActTriple w x) L' →
          ∀ u : WeylWord R,
            PolyProjEq (malkounPoly R L (weylAct (weylInv w ++ u) lam))
              (malkounPoly R L' (weylAct u lam))) ∧
      -- (2d) SU(2)-equivariance: `p_{λ'}(g · x) ∼ su2PolyAct g d(λ) (p_{λ'}(x))`
      (∀ (g : SU2),
        IsRegular R (su2ActTriple g x) ∧
        ∀ L L', IsHopfLiftTable R x L → IsHopfLiftTable R (su2ActTriple g x) L' →
          ∀ u : WeylWord R,
            PolyProjEq (su2PolyAct g (malkounDeg R lam) (malkounPoly R L (weylAct u lam)))
              (malkounPoly R L' (weylAct u lam)))) ∧
    -- (3) Concrete specialization to `A_{n-1}` (`SU(n)`): Atiyah–Sutcliffe recovery & `A_1` independence
    (∀ (n : ℕ) (hn : 2 ≤ n),
      ∃ (RA : RootSys n),
        RA.roots = rootsA n ∧
        IsIntegralWeight RA (stdBasis n ⟨0, by omega⟩) ∧
        (∀ k : Fin n, ∃ w : WeylWord RA, weylAct w (stdBasis n ⟨0, by omega⟩) = stdBasis n k) ∧
        (∀ k : Fin n, malkounDeg RA (stdBasis n k) = n - 1) ∧
        (∀ (x : CartanTriple n) (L : (Fin n → ℝ) → ℂ × ℂ),
          IsRegular RA x → IsHopfLiftTable RA x L →
          ∀ k : Fin n,
            malkounPoly RA L (stdBasis n k) =
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase k,
                hopfFactor (L (rootA n k j)).1 (L (rootA n k j)).2) ∧
        (n = 2 → ∀ (x : CartanTriple n) (L : (Fin n → ℝ) → ℂ × ℂ),
          IsRegular RA x → IsHopfLiftTable RA x L →
          ∀ c₁ c₂ : ℂ,
            C c₁ * malkounPoly RA L (stdBasis n ⟨0, by omega⟩) +
              C c₂ * malkounPoly RA L (stdBasis n ⟨1, by omega⟩) = 0 →
            c₁ = 0 ∧ c₂ = 0)) := by
  sorry

end OMA.S_mo_432225
