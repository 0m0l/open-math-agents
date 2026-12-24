import Mathlib

/-!
# Bridgeland stability to Fukaya stability on an elliptic curve: geometric proof of no slope-decreasing morphisms

Source: https://mathoverflow.net/questions/452966

We formalize the symplectic / Fukaya-category side of Bridgeland stability on an elliptic curve
`E_τ = ℂ / Λ_τ` (`Λ_τ = ℤ + ℤ τ`, `Im τ > 0`) equipped with complex structure `J(v) = i v`,
symplectic form `ω_λ(u, v) = λ Im(conj u * v)` (`λ > 0`), compatible Kahler metric
`g_λ(u, v) = ω_λ(u, J v)`, and holomorphic volume form `Ω = c dz` (`c ≠ 0`).

Semistable objects correspond to graded special Lagrangians: simple closed geodesics (straight
lines in `ℂ / Λ_τ` minimizing `g_λ`-length in their homology class) equipped with a real phase
lift `φ ∈ ℝ` satisfying the calibration condition `exp (-i π φ) * c * w ∈ ℝ_{>0}`.

For any pair `(L₁, L₂)`, the Floer cochain space `FloerHom τ c d L₁ L₂` is built from the
intersections of `L₁` (after an exact Hamiltonian Morse perturbation when `L₁` and `L₂` have the
same underlying circle) with `L₂`, graded by Seidel's Maslov index defined via the canonical
counterclockwise short path in the Lagrangian Grassmannian `Lag(ℂ, ω)`.

The main theorem establishes:
1. `ω_λ` is skew-symmetric and every 1-dimensional direction is Lagrangian, `g_λ` is positive
   definite, and every straight line minimizes `g_λ`-length in its homology class among `C^1` curves.
2. The perturbation used in the coincident parallel case is exact Hamiltonian (zero signed
   symplectic area) and carries an exact continuous Seidel grading.
3. Whenever `L₁.phase > L₂.phase`, the degree-0 Floer morphism space `FloerHom τ c 0 L₁ L₂` vanishes.
4. For transverse pairs, lifted lines in `ℂ` intersect uniquely (ruling out holomorphic bigons),
   the intersection count on `E_τ` is `|m₁ n₂ - n₁ m₂|`, the Seidel Maslov index satisfies Serre
   duality `μ(L₁, L₂) + μ(L₂, L₁) = 1`, `dim Hom^0 = |m₁ n₂ - n₁ m₂|` when
   `L₁.phase < L₂.phase < L₁.phase + 1`, and `dim Hom^1 = |m₁ n₂ - n₁ m₂|` when
   `L₂.phase < L₁.phase < L₂.phase + 1`.
5. For any `L`, the self-Floer cohomology recovers `H^*(S^1; ℂ)`: `dim Hom^0(L, L) = 1`,
   `dim Hom^1(L, L) = 1`, and `Hom^d(L, L) = 0` for `d ∉ {0, 1}`.
-/

namespace OMA.S_mo_452966

/-- The period lattice `Λ_τ = ℤ + ℤ τ` inside `ℂ`. -/
def lattice (τ : ℂ) : AddSubgroup ℂ where
  carrier := {z : ℂ | ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * τ}
  add_mem' := by
    rintro _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩

/-- Constant symplectic form `ω_λ(u, v) = λ Im(conj u * v)` on `ℂ`. -/
def sympForm (lam : ℝ) (u v : ℂ) : ℝ :=
  lam * (star u * v).im

/-- Compatible Riemannian Kahler metric `g_λ(u, v) = ω_λ(u, i v)` on `ℂ`. -/
def kahlerMetric (lam : ℝ) (u v : ℂ) : ℝ :=
  sympForm lam u (Complex.I * v)

/-- Straight line in `ℂ` representing homology class `m + n τ` starting at `z₀`. -/
def straightCurve (τ z₀ : ℂ) (m n : ℤ) (t : ℝ) : ℂ :=
  z₀ + (t : ℂ) * ((m : ℂ) + (n : ℂ) * τ)

/-- The `g_λ`-length of a curve `γ : ℝ → ℂ` on `[0, 1]`. -/
noncomputable def curveLength (lam : ℝ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (kahlerMetric lam (deriv γ t) (deriv γ t))

/-- A graded special Lagrangian on the elliptic curve `ℂ ⧸ lattice τ` with holomorphic 1-form
`Ω = c dz`. -/
structure GradedSpecialLag (τ c : ℂ) where
  /-- Base point in the universal cover `ℂ`. -/
  base : ℂ
  /-- First integer homology coordinate. -/
  m : ℤ
  /-- Second integer homology coordinate. -/
  n : ℤ
  /-- Primitivity so that the straight line projects to a simple closed curve. -/
  coprime : Int.gcd m n = 1
  /-- Real phase lift `φ ∈ ℝ` (Seidel grading). -/
  phase : ℝ
  /-- Special Lagrangian calibration: `exp (-i π φ) * c * (m + n τ)` is positive real. -/
  calibrated_re :
    0 < (Complex.exp (-(Real.pi * phase : ℂ) * Complex.I) *
      (c * ((m : ℂ) + (n : ℂ) * τ))).re
  calibrated_im :
    (Complex.exp (-(Real.pi * phase : ℂ) * Complex.I) *
      (c * ((m : ℂ) + (n : ℂ) * τ))).im = 0

/-- Direction vector `m + n τ` of a graded special Lagrangian. -/
def GradedSpecialLag.vec {τ c : ℂ} (L : GradedSpecialLag τ c) : ℂ :=
  (L.m : ℂ) + (L.n : ℂ) * τ

/-- Underlying simple closed geodesic in the torus `ℂ ⧸ lattice τ`. -/
def GradedSpecialLag.curveSet {τ c : ℂ} (L : GradedSpecialLag τ c) : Set (ℂ ⧸ lattice τ) :=
  {p | ∃ t : ℝ, QuotientAddGroup.mk (straightCurve τ L.base L.m L.n t) = p}

/-- Canonical counterclockwise short-path angle `δ ∈ (0, 1)` (in multiples of `π`) rotating
the unoriented Lagrangian line `ℝ · v₁` to `ℝ · v₂` in `Lag(ℂ, ω)`. -/
noncomputable def shortPathAngle (v₁ v₂ : ℂ) : ℝ :=
  if 0 < (v₂ / v₁).im then Complex.arg (v₂ / v₁) / Real.pi
  else Complex.arg (-(v₂ / v₁)) / Real.pi

/-- Seidel's Maslov degree of a transverse intersection between graded tangent lines
`(v₁, φ₁)` and `(v₂, φ₂)`, given by lifting the canonical short path in `Lag(ℂ, ω)`. -/
noncomputable def seidelMaslovDeg (v₁ v₂ : ℂ) (φ₁ φ₂ : ℝ) : ℤ :=
  Int.floor (φ₁ + shortPathAngle v₁ v₂ - φ₂)

/-- Exact Hamiltonian sinusoidal perturbation of a straight line `L` with amplitude `ε`. -/
noncomputable def perturbedCurve (τ : ℂ) (ε : ℝ) {c : ℂ} (L : GradedSpecialLag τ c) (t : ℝ) : ℂ :=
  L.base + ((t : ℂ) + Complex.I * (ε * Real.sin (2 * Real.pi * t) : ℂ)) * L.vec

/-- Velocity vector of the Hamiltonian-perturbed curve at parameter `t`. -/
noncomputable def perturbedTangent (τ : ℂ) (ε : ℝ) {c : ℂ} (L : GradedSpecialLag τ c) (t : ℝ) : ℂ :=
  (1 + Complex.I * (2 * Real.pi * ε * Real.cos (2 * Real.pi * t) : ℂ)) * L.vec

/-- Continuous Seidel phase lift along the Hamiltonian-perturbed curve at parameter `t`. -/
noncomputable def perturbedPhase (ε : ℝ) {τ c : ℂ} (L : GradedSpecialLag τ c) (t : ℝ) : ℝ :=
  L.phase + Real.arctan (2 * Real.pi * ε * Real.cos (2 * Real.pi * t)) / Real.pi

/-- Small positive perturbation amplitude staying strictly inside the tubular neighborhood
of `L` in `ℂ ⧸ lattice τ`. -/
noncomputable def pertScale (τ : ℂ) {c : ℂ} (L : GradedSpecialLag τ c) : ℝ :=
  τ.im / (2 * ‖L.vec‖ ^ 2)

/-- Effective Hamiltonian perturbation amplitude for the pair `(L₁, L₂)`: zero unless
`L₁` and `L₂` are parallel and coincide as subsets of `ℂ ⧸ lattice τ`. -/
noncomputable def effEps (τ : ℂ) {c : ℂ} (L₁ L₂ : GradedSpecialLag τ c) : ℝ :=
  by
    classical
    exact if L₁.m * L₂.n - L₁.n * L₂.m = 0 ∧ L₁.curveSet = L₂.curveSet
      then pertScale τ L₁ else 0

/-- Parameters `t ∈ [0, 1)` where the (perturbed when coincident) curve `L₁` intersects `L₂`
in the elliptic curve `ℂ ⧸ lattice τ`. -/
def IntersectionParam (τ c : ℂ) (L₁ L₂ : GradedSpecialLag τ c) : Type :=
  {t : ℝ // 0 ≤ t ∧ t < 1 ∧
    QuotientAddGroup.mk (perturbedCurve τ (effEps τ L₁ L₂) L₁ t) ∈ L₂.curveSet}

/-- Seidel Maslov degree of an intersection generator in `CF^*(L₁, L₂)`. -/
noncomputable def intersectionDeg (τ c : ℂ) (L₁ L₂ : GradedSpecialLag τ c)
    (t : IntersectionParam τ c L₁ L₂) : ℤ :=
  seidelMaslovDeg
    (perturbedTangent τ (effEps τ L₁ L₂) L₁ t.1)
    L₂.vec
    (perturbedPhase (effEps τ L₁ L₂) L₁ t.1)
    L₂.phase

/-- The degree-`d` Floer morphism space `CF^d(L₁, L₂) = HF^d(L₁, L₂)` over `ℂ`. -/
abbrev FloerHom (τ c : ℂ) (d : ℤ) (L₁ L₂ : GradedSpecialLag τ c) : Type :=
  {t : IntersectionParam τ c L₁ L₂ // intersectionDeg τ c L₁ L₂ t = d} →₀ ℂ

theorem main :
    ∀ (τ c : ℂ) (lam : ℝ), 0 < τ.im → c ≠ 0 → 0 < lam →
      -- (1) Symplectic / Kahler structure and length minimization of special Lagrangians
      ((∀ u v : ℂ, sympForm lam u v = -sympForm lam v u) ∧
       (∀ v : ℂ, sympForm lam v v = 0) ∧
       (∀ v : ℂ, v ≠ 0 → 0 < kahlerMetric lam v v) ∧
       (∀ (L : GradedSpecialLag τ c),
         curveLength lam (straightCurve τ L.base L.m L.n) = Real.sqrt lam * ‖L.vec‖) ∧
       (∀ (L : GradedSpecialLag τ c) (γ : ℝ → ℂ),
         ContDiff ℝ 1 γ → γ 1 - γ 0 = L.vec →
           curveLength lam (straightCurve τ L.base L.m L.n) ≤ curveLength lam γ)) ∧
      -- (2) Exact Hamiltonian perturbation and continuous Seidel grading
      (∀ (L₁ L₂ : GradedSpecialLag τ c),
        (∫ t in (0 : ℝ)..1,
          sympForm lam L₁.vec
            (perturbedCurve τ (effEps τ L₁ L₂) L₁ t -
              straightCurve τ L₁.base L₁.m L₁.n t)) = 0 ∧
        (∀ t : ℝ, HasDerivAt (perturbedCurve τ (effEps τ L₁ L₂) L₁)
          (perturbedTangent τ (effEps τ L₁ L₂) L₁ t) t) ∧
        (∀ t : ℝ,
          0 < (Complex.exp (-(Real.pi * perturbedPhase (effEps τ L₁ L₂) L₁ t : ℂ) * Complex.I) *
            (c * perturbedTangent τ (effEps τ L₁ L₂) L₁ t)).re ∧
          (Complex.exp (-(Real.pi * perturbedPhase (effEps τ L₁ L₂) L₁ t : ℂ) * Complex.I) *
            (c * perturbedTangent τ (effEps τ L₁ L₂) L₁ t)).im = 0)) ∧
      -- (3) Main vanishing theorem: no slope-decreasing degree-0 morphisms
      (∀ (L₁ L₂ : GradedSpecialLag τ c),
        L₂.phase < L₁.phase → Subsingleton (FloerHom τ c 0 L₁ L₂)) ∧
      -- (4) Transverse geometry: no bigons, intersection count, Serre duality, and exact dimensions
      (∀ (L₁ L₂ : GradedSpecialLag τ c), L₁.m * L₂.n - L₁.n * L₂.m ≠ 0 →
        (∃! z : ℂ,
          (∃ t₁ : ℝ, z = straightCurve τ L₁.base L₁.m L₁.n t₁) ∧
          (∃ t₂ : ℝ, z = straightCurve τ L₂.base L₂.m L₂.n t₂)) ∧
        Nonempty (IntersectionParam τ c L₁ L₂ ≃ Fin (Int.natAbs (L₁.m * L₂.n - L₁.n * L₂.m))) ∧
        ((seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase : ℝ) =
          L₁.phase + shortPathAngle L₁.vec L₂.vec - L₂.phase) ∧
        seidelMaslovDeg L₁.vec L₂.vec L₁.phase L₂.phase +
          seidelMaslovDeg L₂.vec L₁.vec L₂.phase L₁.phase = 1 ∧
        (L₁.phase < L₂.phase → L₂.phase < L₁.phase + 1 →
          Module.finrank ℂ (FloerHom τ c 0 L₁ L₂) = Int.natAbs (L₁.m * L₂.n - L₁.n * L₂.m)) ∧
        (L₂.phase < L₁.phase → L₁.phase < L₂.phase + 1 →
          Module.finrank ℂ (FloerHom τ c 1 L₁ L₂) = Int.natAbs (L₁.m * L₂.n - L₁.n * L₂.m))) ∧
      -- (5) Self-Floer cohomology recovers H^*(S^1; ℂ)
      (∀ (L : GradedSpecialLag τ c),
        Module.finrank ℂ (FloerHom τ c 0 L L) = 1 ∧
        Module.finrank ℂ (FloerHom τ c 1 L L) = 1 ∧
        ∀ d : ℤ, d ≠ 0 → d ≠ 1 → Subsingleton (FloerHom τ c d L L)) := by
  sorry

end OMA.S_mo_452966
