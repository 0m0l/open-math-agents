import OMAReductions.R_oeis_a266734_R1
import Mathlib

open MvPolynomial

noncomputable section

private abbrev Laurent := AddMonoidAlgebra ℚ (ℤ × ℤ)
private abbrev Bivariate := MvPolynomial (Fin 2) ℚ

private def laurentCT : Laurent →ₗ[ℚ] ℚ :=
  (Finsupp.lapply (0, 0)).comp (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

private def eulerLinear (d : (ℤ × ℤ) →+ ℤ) : Laurent →ₗ[ℚ] Laurent :=
  (Finsupp.lsum ℚ (fun i => (d i : ℚ) • AddMonoidAlgebra.lsingle i)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

private lemma eulerLinear_single (d : (ℤ × ℤ) →+ ℤ) (i : ℤ × ℤ) (r : ℚ) :
    eulerLinear d (AddMonoidAlgebra.single i r) =
      AddMonoidAlgebra.single i ((d i : ℚ) * r) := by
  simp [eulerLinear]

/-- A logarithmic derivative multiplies each Laurent monomial by its exponent in one direction. -/
private def euler (d : (ℤ × ℤ) →+ ℤ) : Derivation ℚ Laurent Laurent :=
  Derivation.mk' (eulerLinear d) (by
    intro p q
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p₁ p₂ h₁ h₂ =>
      simp only [add_mul, map_add, h₁, h₂, smul_add, add_smul]
      abel
    | single i r =>
      induction q using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add q₁ q₂ h₁ h₂ =>
        simp only [mul_add, map_add, h₁, h₂, smul_add, add_smul]
        abel
      | single j s =>
        simp only [smul_eq_mul, AddMonoidAlgebra.single_mul_single, eulerLinear_single,
          map_add, Int.cast_add]
        rw [add_comm j i, ← AddMonoidAlgebra.single_add]
        congr 1
        ring)

private lemma euler_single (d : (ℤ × ℤ) →+ ℤ) (i : ℤ × ℤ) (r : ℚ) :
    euler d (AddMonoidAlgebra.single i r) =
      AddMonoidAlgebra.single i ((d i : ℚ) * r) :=
  eulerLinear_single d i r

private lemma laurentCT_euler (d : (ℤ × ℤ) →+ ℤ) (p : Laurent) :
    laurentCT (euler d p) = 0 := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single i r =>
    by_cases h : i = (0, 0)
    · subst i
      change laurentCT (euler d (AddMonoidAlgebra.single 0 r)) = 0
      simp [euler_single]
    · rw [euler_single]
      change (Finsupp.single i ((d i : ℚ) * r)) (0, 0) = 0
      rw [Finsupp.single_apply, if_neg h]

private abbrev dx := euler (AddMonoidHom.fst ℤ ℤ)
private abbrev dy := euler (AddMonoidHom.snd ℤ ℤ)

private abbrev x : Laurent := AddMonoidAlgebra.single (1, 0) 1
private abbrev y : Laurent := AddMonoidAlgebra.single (0, 1) 1
private abbrev z : Laurent := AddMonoidAlgebra.single (-1, -1) 1

private lemma xyz : x * y * z = 1 := by
  simp only [x, y, z, AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
  congr 1

private lemma dx_x : dx x = x := by simp [x, dx, euler_single]
private lemma dx_y : dx y = 0 := by simp [y, dx, euler_single]
private lemma dx_z : dx z = -z := by simp [z, dx, euler_single, AddMonoidAlgebra.single_neg]
private lemma dy_x : dy x = 0 := by simp [x, dy, euler_single]
private lemma dy_y : dy y = y := by simp [y, dy, euler_single]
private lemma dy_z : dy z = -z := by simp [z, dy, euler_single, AddMonoidAlgebra.single_neg]

private abbrev u : Laurent := x + y + z
private abbrev v : Laurent := x * y + x * z + y * z
private abbrev discriminant : Laurent := (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2
private abbrev weight : Laurent := (-(1 / 6) : ℚ) • discriminant

private def evaluate : Bivariate →ₐ[ℚ] Laurent :=
  aeval (fun i : Fin 2 => if i = 0 then u else v)

private lemma aeval_derivation (s : Fin 2 → Laurent) (D : Derivation ℚ Laurent Laurent)
    (f : Bivariate) :
    D (aeval s f) = D (s 0) * aeval s (pderiv 0 f) + D (s 1) * aeval s (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [pderiv_C, map_zero, mul_zero, add_zero, aeval_C, Derivation.map_algebraMap]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    fin_cases i <;>
      simp [smul_eq_mul, pderiv_X, hp] <;> ring

private lemma evaluate_chain (D : Derivation ℚ Laurent Laurent) (f : Bivariate) :
    D (evaluate f) = D u * evaluate (pderiv 0 f) + D v * evaluate (pderiv 1 f) := by
  unfold evaluate
  rw [aeval_derivation]
  norm_num

private lemma evaluate_X0 : evaluate (X 0) = u := by simp [evaluate]
private lemma evaluate_X1 : evaluate (X 1) = v := by simp [evaluate]

private def vectorField (a b : Laurent) : Derivation ℚ Laurent Laurent := a • dx + b • dy

private lemma vectorField_apply (a b F : Laurent) :
    vectorField a b F = a * dx F + b * dy F := by
  simp [vectorField, smul_eq_mul]

/-- The constant term of the weighted divergence vanishes by the two logarithmic derivatives. -/
private lemma laurentCT_weighted (a b c F : Laurent)
    (hdiv : dx a + dy b = 2 * c)
    (hΔ : vectorField a b discriminant = 6 * c * discriminant) :
    laurentCT (weight * (vectorField a b F + 8 * c * F)) = 0 := by
  have hw : vectorField a b weight = 6 * c * weight := by
    change vectorField a b ((-(1 / 6) : ℚ) • discriminant) =
      6 * c * ((-(1 / 6) : ℚ) • discriminant)
    rw [Derivation.map_smul, hΔ, mul_smul_comm]
  have hproduct :
      dx (a * (weight * F)) + dy (b * (weight * F)) =
        (dx a + dy b) * (weight * F) + vectorField a b weight * F +
          weight * vectorField a b F := by
    simp only [Derivation.leibniz, vectorField_apply, smul_eq_mul]
    ring
  have htotal :
      dx (a * (weight * F)) + dy (b * (weight * F)) =
        weight * (vectorField a b F + 8 * c * F) := by
    rw [hproduct, hdiv, hw]
    ring
  rw [← htotal, map_add, laurentCT_euler, laurentCT_euler, add_zero]

private abbrev a₁ : Laurent := 3 * x - u
private abbrev b₁ : Laurent := 3 * y - u
private abbrev a₂ : Laurent := v - 3 * (y * z)
private abbrev b₂ : Laurent := v - 3 * (x * z)

private abbrev D₁ := vectorField a₁ b₁
private abbrev D₂ := vectorField a₂ b₂

private lemma D₁_values : D₁ u = 2 * u ^ 2 - 6 * v ∧ D₁ v = u * v - 9 := by
  constructor <;>
    simp only [D₁, vectorField_apply, a₁, b₁, u, v, map_add, Derivation.leibniz,
      smul_eq_mul, dx_x, dx_y, dx_z, dy_x, dy_y, dy_z]
  · ring
  · linear_combination -9 * xyz

private lemma D₂_values : D₂ u = u * v - 9 ∧ D₂ v = 2 * v ^ 2 - 6 * u := by
  constructor <;>
    simp only [D₂, vectorField_apply, a₂, b₂, u, v, map_add, Derivation.leibniz,
      smul_eq_mul, dx_x, dx_y, dx_z, dy_x, dy_y, dy_z]
  · linear_combination -9 * xyz
  · linear_combination (-6 * (x + y + z)) * xyz

private lemma derivation_three (D : Derivation ℚ Laurent Laurent) : D 3 = 0 :=
  D.map_natCast 3

private lemma divergence₁ : dx a₁ + dy b₁ = 2 * u := by
  simp only [a₁, b₁, u, map_sub, map_add, Derivation.leibniz, smul_eq_mul,
    derivation_three, dx_x, dx_y, dx_z, dy_x, dy_y, dy_z]
  ring

private lemma divergence₂ : dx a₂ + dy b₂ = 2 * v := by
  simp only [a₂, b₂, v, map_sub, map_add, Derivation.leibniz, smul_eq_mul,
    derivation_three, dx_x, dx_y, dx_z, dy_x, dy_y, dy_z]
  ring

private lemma discriminant₁ : D₁ discriminant = 6 * u * discriminant := by
  simp only [D₁, vectorField_apply, a₁, b₁, discriminant, u, pow_two, Derivation.leibniz,
    smul_eq_mul, map_sub, dx_x, dx_y, dx_z, dy_x, dy_y, dy_z]
  ring

private lemma discriminant₂ : D₂ discriminant = 6 * v * discriminant := by
  simp only [D₂, vectorField_apply, a₂, b₂, discriminant, v, pow_two, Derivation.leibniz,
    smul_eq_mul, map_sub, dx_x, dx_y, dx_z, dy_x, dy_y, dy_z]
  ring

theorem OMA.solution : OMA.R_oeis_a266734_R1.H2 := by
  change ∀ f : Bivariate,
    laurentCT (weight * evaluate
      ((2 * X 0 ^ 2 - 6 * X 1) * pderiv 0 f + (X 0 * X 1 - 9) * pderiv 1 f +
        8 * X 0 * f)) = 0 ∧
    laurentCT (weight * evaluate
      ((X 0 * X 1 - 9) * pderiv 0 f + (2 * X 1 ^ 2 - 6 * X 0) * pderiv 1 f +
        8 * X 1 * f)) = 0
  intro f
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, evaluate_X0, evaluate_X1]
  constructor
  · rw [← D₁_values.1, ← D₁_values.2, ← evaluate_chain D₁ f]
    exact laurentCT_weighted a₁ b₁ u (evaluate f) divergence₁ discriminant₁
  · rw [← D₂_values.1, ← D₂_values.2, ← evaluate_chain D₂ f]
    exact laurentCT_weighted a₂ b₂ v (evaluate f) divergence₂ discriminant₂
