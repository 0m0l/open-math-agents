import Mathlib.Algebra.Field.Basic

namespace OMA.S_mo_231065

/-- The `2 × 2` Plücker minor of two vectors `u, v : I → K` at coordinates `(i, j)`. -/
def plucker2 {K I : Type*} [Field K] (u v : I → K) (i j : I) : K :=
  u i * v j - u j * v i

/-- The `3 × 3` Plücker minor of three vectors `u, v, w : I → K` at coordinates `(i, j, k)`.
Its non-vanishing for some `(i, j, k)` is the exact condition for `([u], [v], [w])` to lie
in the domain of the rational map `φ₃ : (ℙ^N)^3 ⇢ Gr(3, N + 1)`. -/
def plucker3 {K I : Type*} [Field K] (u v w : I → K) (i j k : I) : K :=
  u i * (v j * w k - v k * w j) -
    u j * (v i * w k - v k * w i) +
    u k * (v i * w j - v j * w i)

/-- Linear dependence of two vectors `u, v : I → K`. -/
def LinDep2 {K I : Type*} [Field K] (u v : I → K) : Prop :=
  ∃ a b : K, (a, b) ≠ (0, 0) ∧ ∀ i : I, a * u i + b * v i = 0

/-- Linear dependence (collinearity in `ℙ(K^I)`) of three vectors `u, v, w : I → K`. -/
def LinDep3 {K I : Type*} [Field K] (u v w : I → K) : Prop :=
  ∃ a b c : K, (a, b, c) ≠ (0, 0, 0) ∧ ∀ i : I, a * u i + b * v i + c * w i = 0

/--
Algebraic-geometric resolution analysis of the rational spanning map
`φ₃ : X³ ⇢ Gr(3, N + 1)` compared with `φ₂ : X² ⇢ Gr(2, N + 1)`:

1. **Indeterminacy locus & strict collinear obstruction (`l = 2` vs. `l = 3`)**:
   - `φ₂` fails to be defined at `(u, v)` iff all `2 × 2` Plücker minors vanish iff `u, v` are
     linearly dependent (so for nonzero vectors, purely the diagonal `Δ₁₂`).
   - `φ₃` fails to be defined at `(u, v, w)` iff all `3 × 3` Plücker minors vanish iff `u, v, w`
     are linearly dependent (collinear). Unlike `l = 2`, whenever two linearly independent
     vectors `u, v` exist, the triple `(u, v, u + v)` is pairwise linearly independent
     (outside all diagonals `Δ₁₂ ∪ Δ₁₃ ∪ Δ₂₃`) yet still lies in the indeterminacy locus of `φ₃`
     (the strict collinear / trisecant locus).
2. **Resolution along pairwise diagonals (`Δ₁₂ \ Δ₁₂₃`)**:
   Along a first-order tangent deformation `u₀ + t • w` approaching `(u₀, u₀, v₃)`,
   `plucker3 u₀ (u₀ + t • w) v₃ = t · plucker3 u₀ w v₃`, so dividing by `t ≠ 0` resolves `φ₃`
   on `Bl_{Δ₁₂}` to the plane `span(u₀, w, v₃)` whenever `v₃ ∉ span(u₀, w)`.
3. **Small-diagonal (`Δ₁₂₃`) resolution dichotomy (transverse vs. collinear tangents)**:
   For two 2-jets `p₂(ε) = p₀ + ε w₁ + ε² q₁` and `p₃(ε) = p₀ + ε w₂ + ε² q₂` through `p₀`:
   - `plucker3 p₀ (p₂ ε) (p₃ ε)` expands as
     `ε² · plucker3 p₀ w₁ w₂ + ε³ · (plucker3 p₀ w₁ q₂ + plucker3 p₀ q₁ w₂) + ε⁴ · plucker3 p₀ q₁ q₂`,
     resolving on `Bl_{Δ₁₂₃}` to the tangent 2-plane `span(p₀, w₁, w₂)` when `p₀, w₁, w₂`
     are linearly independent.
   - When the tangent directions are collinear (`w₂ = λ w₁`), the `ε²` leading term vanishes
     identically (leaving a residual rank-1 indeterminacy locus on `Bl_{Δ₁₂₃}`), and the
     `ε³` leading term reduces to `plucker3 p₀ w₁ (q₂ - λ q₁)` (controlled by the second
     fundamental form).
4. **Curvilinear Vandermonde resolution (osculating 2-plane)**:
   Along any 2-jet `p(t) = p₀ + t w + t² q` evaluated at `t₁, t₂, t₃`,
   `plucker3 (p t₁) (p t₂) (p t₃) = (t₂ - t₁)(t₃ - t₁)(t₃ - t₂) · plucker3 p₀ w q`,
   resolving `φ₃` along the curvilinear locus to the osculating 2-plane `span(p₀, w, q)`.
-/
theorem main :
    (∀ (K I : Type) [Field K] (u v w : I → K),
      (LinDep2 u v ↔ ∀ i j : I, plucker2 u v i j = 0) ∧
      (LinDep3 u v w ↔ ∀ i j k : I, plucker3 u v w i j k = 0) ∧
      (¬ LinDep2 u v →
        ¬ LinDep2 u (fun i => u i + v i) ∧
        ¬ LinDep2 v (fun i => u i + v i) ∧
        (∀ i j k : I, plucker3 u v (fun r => u r + v r) i j k = 0))) ∧
    (∀ (K I : Type) [Field K] (u0 w v3 : I → K) (t : K) (i j k : I),
      plucker3 u0 (fun r => u0 r + t * w r) v3 i j k = t * plucker3 u0 w v3 i j k) ∧
    (∀ (K I : Type) [Field K] (p0 w1 w2 q1 q2 : I → K) (ε lam : K) (i j k : I),
      plucker3 p0
        (fun r => p0 r + ε * w1 r + ε * ε * q1 r)
        (fun r => p0 r + ε * w2 r + ε * ε * q2 r) i j k =
        (ε * ε) * plucker3 p0 w1 w2 i j k +
        (ε * ε * ε) * (plucker3 p0 w1 q2 i j k + plucker3 p0 q1 w2 i j k) +
        (ε * ε * ε * ε) * plucker3 p0 q1 q2 i j k ∧
      plucker3 p0
        (fun r => p0 r + ε * w1 r + ε * ε * q1 r)
        (fun r => p0 r + ε * (lam * w1 r) + ε * ε * q2 r) i j k =
        (ε * ε * ε) * plucker3 p0 w1 (fun r => q2 r - lam * q1 r) i j k +
        (ε * ε * ε * ε) * plucker3 p0 q1 q2 i j k) ∧
    (∀ (K I : Type) [Field K] (p0 w q : I → K) (t1 t2 t3 : K) (i j k : I),
      plucker3
        (fun r => p0 r + t1 * w r + t1 * t1 * q r)
        (fun r => p0 r + t2 * w r + t2 * t2 * q r)
        (fun r => p0 r + t3 * w r + t3 * t3 * q r) i j k =
      (t2 - t1) * (t3 - t1) * (t3 - t2) * plucker3 p0 w q i j k) := by
  sorry

end OMA.S_mo_231065
