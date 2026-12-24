import Mathlib

/-!
# Penrose and Salamon Twistor Spaces and the Signature Obstruction on Minkowski Spacetime

Source: https://mathoverflow.net/questions/289050
This formalization captures the exact algebraic core of the question body and the two comments
comparing Penrose's twistor space for complexified Minkowski spacetime with Salamon's twistor
space for quaternionic (pseudo-)Kähler manifolds:
1. Complexified Minkowski spacetime `MinkC = C^4` with quadratic form `minkQ (t, x, y, z) =
   t^2 - x^2 - y^2 - z^2`, linear isomorphism `pauliMap : MinkC ≃ₗ[C] Matrix (Fin 2) (Fin 2) C`
   satisfying `det (pauliMap p) = minkQ p`, and characterization of real Minkowski space `R^{1,3}`
   as the `2 × 2` Hermitian matrices.
2. Penrose twistor space `Twist = C^2 × C^2` (dimension 4, projectivizing to `CP^3`): each matrix
   `X ∈ M_2(C)` gives a 2-dimensional graph subspace `penrosePlane X` (a projective line `CP^1`
   in `CP^3`), the assignment `X ↦ penrosePlane X` is injective, and two projective lines
   `P(penrosePlane (pauliMap p))` and `P(penrosePlane (pauliMap q))` intersect nontrivially if
   and only if `p` and `q` are null-separated (`minkQ (p - q) = 0`).
3. Lorentz invariance: conjugation `X ↦ g * X * gᴴ` by `g ∈ SL(2, C)` preserves `det` and
   Hermiticity, and thus preserves null separation.
4. Salamon's fiber twistor space on the model quaternion space `H = R^4`: the unit sphere
   `S^2 ⊂ Im(H)` embeds injectively into the orthogonal complex structures
   `{J ∈ End_R(H) | J^2 = -I ∧ ∀ u v, qDotR (J u) (J v) = qDotR u v}` with the standard
   `i, j, k` quaternion relations, giving the `S^2` (i.e. `CP^1`) fiber over each point.
5. Signature obstruction (from the comments): `(1, 3)` is not of the form `(4a, 4b)` for any
   `a, b : N`, and moreover Minkowski space `R^{1,3}` admits no `η`-orthogonal almost complex
   structure `J` (`J^2 = -I`), hence no quaternionic pseudo-Kähler structure.

Not formalized here: curved manifolds, differential integrability of the twistor almost complex
structure, the identification `S^2 ≅ CP^1` as complex manifolds, and the conformal compactification.

Credit: @yhay81
-/

namespace OMA.S_mo_289050

/-- Complexified Minkowski spacetime `ℂ^4`. -/
abbrev MinkC := ℂ × ℂ × ℂ × ℂ

/-- Complexified Minkowski quadratic form `t^2 - x^2 - y^2 - z^2`. -/
def minkQ (p : MinkC) : ℂ := p.1 ^ 2 - p.2.1 ^ 2 - p.2.2.1 ^ 2 - p.2.2.2 ^ 2

/-- Linear equivalence `ℂ^4 ≃ M_2(ℂ)` via Pauli matrices. -/
noncomputable def pauliMap : MinkC ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun p := Matrix.of ![![p.1 + p.2.2.2, p.2.1 + Complex.I * p.2.2.1],
                         ![p.2.1 - Complex.I * p.2.2.1, p.1 - p.2.2.2]]
  invFun M := ((M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / 2,
               (M 0 1 - M 1 0) / (2 * Complex.I), (M 0 0 - M 1 1) / 2)
  map_add' p q := by
    ext i j; rw [Matrix.add_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c p := by
    ext i j; rw [RingHom.id_apply, Matrix.smul_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  left_inv p := by
    refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ (by simp)))
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [hI]; ring
  right_inv M := by
    ext i j
    have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hI] <;> ring

/-- Penrose twistor space `ℂ^2 × ℂ^2`. -/
abbrev Twist := (Fin 2 → ℂ) × (Fin 2 → ℂ)

/-- Linear embedding `w ↦ (w, X w)` whose image is the graph 2-plane of `X`. -/
noncomputable def graphEmbed (X : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] Twist where
  toFun w := (w, X.mulVec w)
  map_add' u v := Prod.ext rfl (Matrix.mulVec_add X u v)
  map_smul' c u := Prod.ext rfl (Matrix.mulVec_smul X c u)

/-- The Penrose twistor 2-plane `Γ_X = {(w, X w) | w ∈ ℂ^2} ⊂ ℂ^4`. -/
noncomputable def penrosePlane (X : Matrix (Fin 2) (Fin 2) ℂ) : Submodule ℂ Twist :=
  LinearMap.range (graphEmbed X)

/-- Real quaternion space `ℝ^4` for the flat model of Salamon's twistor fiber. -/
abbrev QuatR := ℝ × ℝ × ℝ × ℝ

/-- Standard Euclidean inner product on `ℝ^4`. -/
noncomputable def qDotR (a b : QuatR) : ℝ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2

/-- Real quaternion multiplication on `ℝ^4`. -/
noncomputable def qMulR (a b : QuatR) : QuatR :=
  (a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2,
   a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1,
   a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

/-- Left multiplication by a quaternion as an `ℝ`-linear endomorphism of `ℝ^4`. -/
noncomputable def qLeft (q : QuatR) : QuatR →ₗ[ℝ] QuatR where
  toFun u := qMulR q u
  map_add' u v := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [qMulR, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c u := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [qMulR, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

/-- Real Minkowski inner product of signature `(1, 3)` on `ℝ^4`. -/
noncomputable def minkDotR (u v : QuatR) : ℝ :=
  u.1 * v.1 - u.2.1 * v.2.1 - u.2.2.1 * v.2.2.1 - u.2.2.2 * v.2.2.2

theorem main : ∀ (p q : MinkC) (X Y : Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ),
    Module.finrank ℂ MinkC = 4 ∧
    Module.finrank ℂ Twist = 4 ∧
    (pauliMap p).det = minkQ p ∧
    ((pauliMap p).conjTranspose = pauliMap p ↔
      p.1.im = 0 ∧ p.2.1.im = 0 ∧ p.2.2.1.im = 0 ∧ p.2.2.2.im = 0) ∧
    (Module.finrank ℂ (penrosePlane X) = 2) ∧
    (penrosePlane X = penrosePlane Y → X = Y) ∧
    ((∃ z : Twist, z ≠ 0 ∧ z ∈ penrosePlane (pauliMap p) ∧ z ∈ penrosePlane (pauliMap q)) ↔
      minkQ (p - q) = 0) ∧
    ((g.1 * X * g.1.conjTranspose).det = X.det ∧
     (X.conjTranspose = X → (g.1 * X * g.1.conjTranspose).conjTranspose = g.1 * X * g.1.conjTranspose)) ∧
    ((∀ a : QuatR, a.1 = 0 → qDotR a a = 1 →
      qLeft a ∘ₗ qLeft a = -LinearMap.id ∧
      (∀ u v : QuatR, qDotR (qLeft a u) (qLeft a v) = qDotR u v) ∧
      (∀ u v : QuatR, qDotR (qLeft a u) v = -qDotR u (qLeft a v))) ∧
     Function.Injective qLeft ∧
     qLeft (0, 1, 0, 0) ∘ₗ qLeft (0, 0, 1, 0) = qLeft (0, 0, 0, 1) ∧
     qLeft (0, 0, 1, 0) ∘ₗ qLeft (0, 1, 0, 0) = -qLeft (0, 0, 0, 1)) ∧
    (¬ ∃ a b : ℕ, 4 * a = 1 ∧ 4 * b = 3) ∧
    (¬ ∃ J : QuatR →ₗ[ℝ] QuatR,
      J ∘ₗ J = -LinearMap.id ∧ ∀ u v : QuatR, minkDotR (J u) (J v) = minkDotR u v) := by
  sorry

end OMA.S_mo_289050
