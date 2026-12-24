import Mathlib

/-!
# Octonions, the exceptional Jordan algebra h_3(O) (dim 27), OP^1 = S^8, and OP^2 involutions in F_4

Source: https://mathoverflow.net/questions/239628
The question describes defining the octonionic projective plane `OP^2` inside the exceptional
Lie group `F_4 = Aut(h_3(O))` acting on the 27-dimensional real exceptional Jordan algebra
`h_3(O)` as order-2 automorphisms whose `-1`-eigenspace has real dimension 16, together with
`OP^1` inside `h_2(O) subset h_3(O)`.

Conventions mapped to Mathlib:
- `Oct := Quaternion Real x Quaternion Real` is the Cayley-Dickson octonion algebra over `Real`,
  with multiplication `(a, b) * (c, d) = (a * c - star d * b, d * a + b * star c)`, conjugation
  `octStar (a, b) = (star a, -b)`, and squared norm `octNormSq (a, b) = normSq a + normSq b`.
- `J3O := (Real x Real x Real) x (Oct x Oct x Oct)` models Hermitian `3 x 3` octonion matrices
  `[[r1, x3, x2*], [x3*, r2, x1], [x2, x1*, r3]]`, with Jordan product `jMul`, trace `jTrace`,
  and Freudenthal cubic determinant `jDet`.
- `jSigma1, jSigma2, jSigma3 : J3O ->ₗ[Real] J3O` are the three order-2 Peirce reflections
  associated to the three orthogonal primitive idempotents `P1, P2, P3 in OP^2`
  (conjugations by `diag(-1, 1, 1)`, `diag(1, -1, 1)`, `diag(1, 1, -1)`).
- `op1Embed (t, x) = ((t, 1 - t, 0), (0, 0, x))` embeds `S^8 = {(t, x) in R x O | (2t-1)^2 + ||2x||^2 = 1}`
  into the rank-1 idempotents of `J3O`.
- `main` proves:
  1. `Oct` satisfies norm multiplicativity (Degen's 8-square identity), both alternative laws,
     trace associativity `re((x*y)*z) = re(x*(y*z))`, and non-associativity;
  2. `J3O` has real dimension 27, `jMul` is commutative with unit `jOne`, and `jSigma1, jSigma2, jSigma3`
     are pairwise distinct order-2 automorphisms of `(J3O, jMul, jTrace, jDet)` whose `-1`-eigenspace
     has exact real dimension 16 and whose `+1`-eigenspace has exact real dimension 11;
  3. the Peirce decomposition for `P1` splits `J3O` into eigenspaces of `L_{P1}` with eigenvalues
     `1, 1/2, 0` of exact real dimensions `1, 16, 10`;
  4. `op1Embed` maps the 8-sphere `{(t, x) in R x O | (2t - 1)^2 + 4 * octNormSq x = 1}` injectively
     into the rank-1 Jordan idempotents `{P in J3O | jMul P P = P /\ jTrace P = 1 /\ jDet P = 0}`.

Note: we do not formalize the full Lie group structure of `F_4, E_6, E_7, E_8`, Clifford algebras
`C_8, C_9, C_10, C_14`, or the bioctonionic/quaternionic/octonionic planes for `E_6, E_7, E_8`.

Credit: @yhay81
-/

namespace OMA.S_mo_239628

/-- Cayley-Dickson octonions `𝕆 = ℍ × ℍ` over `ℝ`. -/
abbrev Oct : Type := Quaternion ℝ × Quaternion ℝ

/-- Octonion multiplication `(a, b) * (c, d) = (a c - d* b, d a + b c*)`. -/
noncomputable def octMul (x y : Oct) : Oct :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

/-- Octonion conjugation `(a, b)* = (a*, -b)`. -/
def octStar (x : Oct) : Oct :=
  (star x.1, -x.2)

/-- Octonion squared Euclidean norm `‖(a, b)‖² = ‖a‖² + ‖b‖²`. -/
def octNormSq (x : Oct) : ℝ :=
  Quaternion.normSq x.1 + Quaternion.normSq x.2

/-- Octonion real inner product `⟨x, y⟩ = Re(x y*)`. -/
noncomputable def octDot (x y : Oct) : ℝ :=
  (octMul x (octStar y)).1.re

/-- Real vector space `h₃(𝕆)` of `3 × 3` Hermitian octonion matrices
`((r₁, r₂, r₃), (x₁, x₂, x₃))`. -/
abbrev J3O : Type := (ℝ × ℝ × ℝ) × (Oct × Oct × Oct)

/-- Identity matrix `I₃ ∈ h₃(𝕆)`. -/
noncomputable def jOne : J3O := ((1, 1, 1), (0, 0, 0))

/-- First coordinate idempotent `E₁₁ ∈ OP² ⊂ h₃(𝕆)`. -/
noncomputable def jE1 : J3O := ((1, 0, 0), (0, 0, 0))

/-- Jordan product `A ∘ B = (A B + B A) / 2` on `h₃(𝕆)`. -/
noncomputable def jMul (A B : J3O) : J3O :=
  let (r1, r2, r3) := A.1
  let (s1, s2, s3) := B.1
  let (x1, x2, x3) := A.2
  let (y1, y2, y3) := B.2
  let d1 := r1 * s1 + octDot x3 y3 + octDot x2 y2
  let d2 := r2 * s2 + octDot x1 y1 + octDot x3 y3
  let d3 := r3 * s3 + octDot x2 y2 + octDot x1 y1
  let o1 := ((r2 + r3) / 2) • y1 + ((s2 + s3) / 2) • x1 +
    ((1 : ℝ) / 2) • (octMul (octStar x3) (octStar y2) + octMul (octStar y3) (octStar x2))
  let o2 := ((r3 + r1) / 2) • y2 + ((s3 + s1) / 2) • x2 +
    ((1 : ℝ) / 2) • (octMul (octStar x1) (octStar y3) + octMul (octStar y1) (octStar x3))
  let o3 := ((r1 + r2) / 2) • y3 + ((s1 + s2) / 2) • x3 +
    ((1 : ℝ) / 2) • (octMul (octStar x2) (octStar y1) + octMul (octStar y2) (octStar x1))
  ((d1, d2, d3), (o1, o2, o3))

/-- Trace `r₁ + r₂ + r₃` on `h₃(𝕆)`. -/
def jTrace (A : J3O) : ℝ :=
  A.1.1 + A.1.2.1 + A.1.2.2

/-- Freudenthal cubic determinant on `h₃(𝕆)`. -/
noncomputable def jDet (A : J3O) : ℝ :=
  let (r1, r2, r3) := A.1
  let (x1, x2, x3) := A.2
  r1 * r2 * r3 - r1 * octNormSq x1 - r2 * octNormSq x2 - r3 * octNormSq x3 +
    2 * (octMul (octMul x1 x2) x3).1.re

/-- Order-2 Peirce reflection `σ₁` (conjugation by `diag(-1, 1, 1)`) on `h₃(𝕆)`. -/
def jSigma1 : J3O →ₗ[ℝ] J3O where
  toFun A := (A.1, (A.2.1, -A.2.2.1, -A.2.2.2))
  map_add' A B := by simp [add_comm]
  map_smul' c A := by simp

/-- Order-2 Peirce reflection `σ₂` (conjugation by `diag(1, -1, 1)`) on `h₃(𝕆)`. -/
def jSigma2 : J3O →ₗ[ℝ] J3O where
  toFun A := (A.1, (-A.2.1, A.2.2.1, -A.2.2.2))
  map_add' A B := by simp [add_comm]
  map_smul' c A := by simp

/-- Order-2 Peirce reflection `σ₃` (conjugation by `diag(1, 1, -1)`) on `h₃(𝕆)`. -/
def jSigma3 : J3O →ₗ[ℝ] J3O where
  toFun A := (A.1, (-A.2.1, -A.2.2.1, A.2.2.2))
  map_add' A B := by simp [add_comm]
  map_smul' c A := by simp

/-- Left multiplication operator `L_{E₁₁} : h₃(𝕆) →ₗ[ℝ] h₃(𝕆)`. -/
noncomputable def jLeftE1 : J3O →ₗ[ℝ] J3O where
  toFun A := jMul jE1 A
  map_add' A B := by
    rcases A with ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩
    rcases B with ⟨⟨s1, s2, s3⟩, ⟨y1, y2, y3⟩⟩
    simp only [jMul, jE1, octDot, octMul, octStar, Prod.fst_zero, Prod.snd_zero, star_zero,
      mul_zero, zero_mul, sub_zero, add_zero, Quaternion.re_zero, zero_add, neg_zero,
      Prod.mk_add_mk, smul_add, Prod.fst_add, Prod.snd_add, smul_zero, one_mul, zero_div]
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext (by simp) (Prod.ext ?_ ?_))
    · simp [← Prod.zero_eq_mk]
    · simp [← Prod.zero_eq_mk]
  map_smul' c A := by
    rcases A with ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩
    simp only [jMul, jE1, octDot, octMul, octStar, Prod.fst_zero, Prod.snd_zero, star_zero,
      mul_zero, zero_mul, sub_zero, add_zero, Quaternion.re_zero, zero_add, neg_zero,
      Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul,
      smul_zero, mul_zero, one_mul, zero_div]
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext (by simp) (Prod.ext ?_ ?_))
    · simp [smul_smul]; rw [mul_comm]
    · simp [smul_smul]; rw [mul_comm]

/-- Embedding of `OP¹ = S⁸` into the rank-1 idempotents of `h₃(𝕆)`. -/
noncomputable def op1Embed (p : ℝ × Oct) : J3O :=
  ((p.1, 1 - p.1, 0), (0, 0, p.2))

/-- Octonion algebra laws, dimension-27 exceptional Jordan algebra `h₃(𝕆)` with three distinct
order-2 `F₄` automorphisms having `-1`-eigenspace dimension 16 and `+1`-eigenspace dimension 11,
Peirce decomposition `(1, 16, 10)` for `E₁₁`, and the `OP¹ = S⁸` rank-1 idempotent embedding. -/
theorem main : (∀ x y z : Oct, octNormSq (octMul x y) = octNormSq x * octNormSq y ∧ octMul (octMul x x) y = octMul x (octMul x y) ∧ octMul (octMul y x) x = octMul y (octMul x x) ∧ (octMul (octMul x y) z).1.re = (octMul x (octMul y z)).1.re) ∧ (∃ x y z : Oct, octMul (octMul x y) z ≠ octMul x (octMul y z)) ∧ Module.finrank ℝ J3O = 27 ∧ (∀ A B : J3O, jMul A B = jMul B A ∧ jMul jOne A = A) ∧ jSigma1 ≠ jSigma2 ∧ jSigma2 ≠ jSigma3 ∧ jSigma1 ≠ jSigma3 ∧ (∀ σ ∈ ({jSigma1, jSigma2, jSigma3} : Set (J3O →ₗ[ℝ] J3O)), σ.comp σ = LinearMap.id ∧ (∀ A B : J3O, σ (jMul A B) = jMul (σ A) (σ B) ∧ jTrace (σ A) = jTrace A ∧ jDet (σ A) = jDet A) ∧ Module.finrank ℝ (LinearMap.ker (σ + (LinearMap.id : J3O →ₗ[ℝ] J3O))) = 16 ∧ Module.finrank ℝ (LinearMap.ker (σ - (LinearMap.id : J3O →ₗ[ℝ] J3O))) = 11) ∧ (Module.finrank ℝ (LinearMap.ker (jLeftE1 - (LinearMap.id : J3O →ₗ[ℝ] J3O))) = 1 ∧ Module.finrank ℝ (LinearMap.ker (jLeftE1 - ((1 : ℝ) / 2) • (LinearMap.id : J3O →ₗ[ℝ] J3O))) = 16 ∧ Module.finrank ℝ (LinearMap.ker jLeftE1) = 10) ∧ (Function.Injective op1Embed ∧ ∀ p : ℝ × Oct, (2 * p.1 - 1) ^ 2 + 4 * octNormSq p.2 = 1 → jMul (op1Embed p) (op1Embed p) = op1Embed p ∧ jTrace (op1Embed p) = 1 ∧ jDet (op1Embed p) = 0) := by
  sorry

end OMA.S_mo_239628
