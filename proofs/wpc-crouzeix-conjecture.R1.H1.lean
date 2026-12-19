import OMAReductions.R_wpc_crouzeix_conjecture_R1

/-!
# Proof of `wpc-crouzeix-conjecture.R1.H1` (Crouzeix's 2004 Theorem for 2 x 2 Matrices)

We prove that for every 2 x 2 complex matrix `A` and every non-constant complex polynomial `p`,
`‖Polynomial.aeval A p‖ ≤ 2 * sSup ((fun z => ‖p.eval z‖) '' numericalRange A)`.

The proof is completely elementary and avoids elliptic integrals or general conformal mapping:
1. **2 x 2 Schur unitary triangularization**: we find an eigenvalue `l1` over `ℂ`, normalize an
   eigenvector, complete it to an orthonormal basis with real nonnegative `(0, 1)` entry `t ≥ 0`,
   and use unitary invariance of both the numerical range and spectral operator norm to reduce to
   `A = ![![l1, t], ![0, l2]]`.
2. **Exact 2 x 2 norm criterion**: for an upper-triangular matrix `M = ![![α, γ], ![0, β]]` with
   `‖α‖ ≤ 1` and `‖β‖ ≤ 1`, completing the square gives `‖M‖ ≤ 2` whenever
   `4 * ‖γ‖^2 ≤ (4 - ‖α‖^2) * (4 - ‖β‖^2)`.
3. **Normal (`t = 0`) and Jordan (`l1 = l2, t > 0`) cases**: the diagonal case is immediate; in
   the Jordan case, the disk `closedBall l1 (t / 2)` lies in `numericalRange A`, and the Schwarz
   lemma on the unit disk yields `‖q'(0)‖ ≤ 1 - ‖q(0)‖^2`, whence `16 * ‖q'(0)‖^2 ≤ (4 - ‖q(0)‖^2)^2`.
4. **Distinct eigenvalues (`l1 ≠ l2, t > 0`)**: affine normalization sends `l1, l2` to `±1` and
   puts the ellipse `E(t') = {x + i y : x^2 / a^2 + y^2 / b^2 ≤ 1}` (`b = t'/2, a = √(1 + b^2)`)
   inside the numerical range.
   - For `t' ≤ 3/2`, `t'^2 * ‖α - β‖^2 ≤ (9/4) * (‖α‖ + ‖β‖)^2 ≤ (4 - ‖α‖^2) * (4 - ‖β‖^2)` holds
     purely algebraically from `‖α‖, ‖β‖ ≤ 1`.
   - For `t' > 3/2`, setting `R = a + b > 2`, `r = 2 / R ∈ (0, 1)`, `u = 1 / R^2 ∈ (0, 1/4)`, the
     explicit degree-5 polynomial
     `ψ(w) = (R / 2) * ((1 - 2 * u^2) * w + u * w^3 + 2 * u^2 * w^5) / (1 + 2 * u^2 + 32 * u^4)`
     maps the unit circle into `E(t')` and satisfies `ψ(±r) = ±1`. Applying the Maximum Modulus
     Principle and Schwarz lemma to `q ∘ ψ` gives `‖(α - β) / (1 - star α * β)‖ ≤ 2r / (1 + r^2)`,
     which by an exact sum-of-squares algebraic identity yields
     `‖α - β‖^2 ≤ (4 r^2 / (4 - r^2)^2) * (4 - ‖α‖^2) * (4 - ‖β‖^2) = t'^{-2} * (4 - ‖α‖^2) * (4 - ‖β‖^2)`.
-/

open OMA.S_wpc_crouzeix_conjecture
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexConjugate

namespace Crouzeix2x2

/- ### Part 1: Basic Euclidean space and 2 x 2 matrix helpers -/

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Vec2 := EuclideanSpace ℂ (Fin 2)

private lemma toEuclideanCLM_apply (M : Mat2) (u : Vec2) (i : Fin 2) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M u).ofLp i =
      M i 0 * u.ofLp 0 + M i 1 * u.ofLp 1 := by
  fin_cases i <;>
    simp [Matrix.toEuclideanCLM, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma norm_sq_vec2 (u : Vec2) :
    ‖u‖ ^ 2 = ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma inner_vec2 (u v : Vec2) :
    inner ℂ u v = star (u.ofLp 0) * v.ofLp 0 + star (u.ofLp 1) * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private noncomputable def mkVec2 (x y : ℂ) : Vec2 :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm ![x, y]

private lemma mkVec2_apply_0 (x y : ℂ) : (mkVec2 x y).ofLp 0 = x := rfl
private lemma mkVec2_apply_1 (x y : ℂ) : (mkVec2 x y).ofLp 1 = y := rfl

private lemma norm_mkVec2_eq_one {x y : ℂ} (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) :
    ‖mkVec2 x y‖ = 1 := by
  have hsq : ‖mkVec2 x y‖ ^ 2 = 1 := by
    rw [norm_sq_vec2, mkVec2_apply_0, mkVec2_apply_1, h]
  nlinarith [norm_nonneg (mkVec2 x y)]

private def triMat (a b c : ℂ) : Mat2 :=
  Matrix.of ![![a, c], ![0, b]]

/- ### Part 2: Exact 2 x 2 upper-triangular norm criterion -/

private lemma norm_triMat_le_two {α β γ : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    (hγ : 4 * ‖γ‖ ^ 2 ≤ (4 - ‖α‖ ^ 2) * (4 - ‖β‖ ^ 2)) :
    ‖triMat α β γ‖ ≤ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun u => ?_)
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (triMat α β γ) u‖ ^ 2 ≤
      (2 * ‖u‖) ^ 2 := by
    rw [norm_sq_vec2, toEuclideanCLM_apply, toEuclideanCLM_apply, mul_pow, norm_sq_vec2]
    simp only [triMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, zero_mul, zero_add]
    set x := ‖u.ofLp 0‖
    set y := ‖u.ofLp 1‖
    set a := ‖α‖
    set b := ‖β‖
    set g := ‖γ‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hg : 0 ≤ g := norm_nonneg _
    have htri : ‖α * u.ofLp 0 + γ * u.ofLp 1‖ ≤ a * x + g * y := by
      calc ‖α * u.ofLp 0 + γ * u.ofLp 1‖
          ≤ ‖α * u.ofLp 0‖ + ‖γ * u.ofLp 1‖ := norm_add_le _ _
        _ = a * x + g * y := by rw [norm_mul, norm_mul]
    have h1 : ‖α * u.ofLp 0 + γ * u.ofLp 1‖ ^ 2 ≤ (a * x + g * y) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : ‖β * u.ofLp 1‖ ^ 2 = b ^ 2 * y ^ 2 := by
      rw [norm_mul, mul_pow]
    have h4a : 0 < 4 - a ^ 2 := by nlinarith
    have hkey : 0 ≤ (4 - a ^ 2) * (4 * (x ^ 2 + y ^ 2) - ((a * x + g * y) ^ 2 + b ^ 2 * y ^ 2)) := by
      have hid : (4 - a ^ 2) * (4 * (x ^ 2 + y ^ 2) - ((a * x + g * y) ^ 2 + b ^ 2 * y ^ 2)) =
          ((4 - a ^ 2) * x - a * g * y) ^ 2 + ((4 - a ^ 2) * (4 - b ^ 2) - 4 * g ^ 2) * y ^ 2 := by
        ring
      rw [hid]
      nlinarith [sq_nonneg ((4 - a ^ 2) * x - a * g * y), sq_nonneg y]
    have hdiff : 0 ≤ 4 * (x ^ 2 + y ^ 2) - ((a * x + g * y) ^ 2 + b ^ 2 * y ^ 2) :=
      nonneg_of_mul_nonneg_right hkey h4a
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

private lemma norm_triMat_diag_le {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    ‖triMat α β 0‖ ≤ 2 := by
  apply norm_triMat_le_two hα hβ
  simp only [norm_zero, sq, mul_zero]
  nlinarith [norm_nonneg α, norm_nonneg β]

/- ### Part 3: Unitary invariance and 2 x 2 Schur triangularization -/

private lemma unitary_norm_mulVec (U : Mat2) (hU : Uᴴ * U = 1) (u : Vec2) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U u‖ = ‖u‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U u‖ ^ 2 = ‖u‖ ^ 2 := by
    have hinner : inner ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U u)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U u) = inner ℂ u u := by
      have h00 : star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0 = 1 := by
        have h := congr_fun (congr_fun hU 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      have h01 : star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1 = 0 := by
        have h := congr_fun (congr_fun hU 0) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      have h10 : star (U 0 1) * U 0 0 + star (U 1 1) * U 1 0 = 0 := by
        have h := congr_fun (congr_fun hU 1) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      have h11 : star (U 0 1) * U 0 1 + star (U 1 1) * U 1 1 = 1 := by
        have h := congr_fun (congr_fun hU 1) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      rw [inner_vec2, inner_vec2, toEuclideanCLM_apply, toEuclideanCLM_apply]
      simp only [star_add, star_mul']
      linear_combination
        star (u.ofLp 0) * u.ofLp 0 * h00 +
        star (u.ofLp 0) * u.ofLp 1 * h01 +
        star (u.ofLp 1) * u.ofLp 0 * h10 +
        star (u.ofLp 1) * u.ofLp 1 * h11
    have hL : (‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U u‖ ^ 2 : ℂ) =
        inner ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U u)
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U u) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    have hR : (‖u‖ ^ 2 : ℂ) = inner ℂ u u := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    exact_mod_cast (hL.trans (hinner.trans hR.symm))
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

private lemma toEuclideanCLM_mul (A B : Mat2) (u : Vec2) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (A * B) u =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) B u) := by
  ext i
  simp [toEuclideanCLM_apply, Matrix.mul_apply, Fin.sum_univ_two]
  try ring

private lemma inner_conjTranspose_left (U : Mat2) (u v : Vec2) :
    inner ℂ u (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Uᴴ v) =
      inner ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U u) v := by
  rw [inner_vec2, inner_vec2, toEuclideanCLM_apply, toEuclideanCLM_apply,
    toEuclideanCLM_apply, toEuclideanCLM_apply]
  simp only [Matrix.conjTranspose_apply, star_add, star_mul', star_star]
  ring

private lemma numericalRange_unitary_conj (A U : Mat2) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    numericalRange (Uᴴ * A * U) = numericalRange A := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) U u, ?_, ?_⟩
    · rw [unitary_norm_mulVec U hU u, hu]
    · rw [Matrix.mul_assoc, toEuclideanCLM_mul, inner_conjTranspose_left, toEuclideanCLM_mul]
  · rintro ⟨v, hv, rfl⟩
    have hUh : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa using hU'
    refine ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Uᴴ v, ?_, ?_⟩
    · rw [unitary_norm_mulVec Uᴴ hUh v, hv]
    · rw [Matrix.mul_assoc, toEuclideanCLM_mul, inner_conjTranspose_left,
        toEuclideanCLM_mul, ← toEuclideanCLM_mul U Uᴴ v, hU']
      simp [Matrix.toEuclideanCLM]

private lemma norm_unitary_conj (M U : Mat2) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    ‖Uᴴ * M * U‖ = ‖M‖ := by
  have hUh : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa using hU'
  have hle : ∀ (X V : Mat2), Vᴴ * V = 1 → V * Vᴴ = 1 → ‖Vᴴ * X * V‖ ≤ ‖X‖ := by
    intro X V hV hV'
    have hVh : (Vᴴ)ᴴ * Vᴴ = 1 := by simpa using hV'
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun u => ?_)
    rw [Matrix.mul_assoc, toEuclideanCLM_mul, unitary_norm_mulVec Vᴴ hVh,
      toEuclideanCLM_mul]
    calc ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) V u)‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X‖ *
          ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) V u‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X‖ * ‖u‖ := by
            rw [unitary_norm_mulVec V hV]
  apply le_antisymm (hle M U hU hU')
  have hM : M = (Uᴴ)ᴴ * (Uᴴ * M * U) * Uᴴ := by
    simp only [Matrix.conjTranspose_conjTranspose]
    calc M = 1 * M * 1 := by simp
      _ = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hU']
      _ = U * (Uᴴ * M * U) * Uᴴ := by simp [Matrix.mul_assoc]
  conv_lhs => rw [hM]
  exact hle (Uᴴ * M * U) Uᴴ hUh (by simpa using hU)

private lemma aeval_unitary_conj (A U : Mat2) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (p : Polynomial ℂ) :
    Polynomial.aeval (Uᴴ * A * U) p = Uᴴ * Polynomial.aeval A p * U := by
  let φ : Mat2 →ₐ[ℂ] Mat2 :=
    { toFun := fun M => Uᴴ * M * U
      map_one' := by simp [hU]
      map_mul' := fun M N => by
        calc Uᴴ * (M * N) * U = Uᴴ * M * 1 * N * U := by simp [Matrix.mul_assoc]
          _ = Uᴴ * M * (U * Uᴴ) * N * U := by rw [hU']
          _ = (Uᴴ * M * U) * (Uᴴ * N * U) := by simp [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c => by
        simp [Algebra.algebraMap_eq_smul_one, hU] }
  exact Polynomial.aeval_algHom_apply φ A p

private lemma exists_schur_form (A : Mat2) :
    ∃ (U : Mat2) (l1 l2 : ℂ) (t : ℝ),
      0 ≤ t ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * A * U = triMat l1 l2 (t : ℂ) := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  let q : Polynomial ℂ :=
    Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C (a * d - b * c)
  have hdeg : q.degree ≠ 0 := by
    have hmon : q.Monic := by
      dsimp [q]
      rw [sub_eq_add_neg, add_assoc]
      refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) ?_
      have h1 : (-(Polynomial.C (a + d) * Polynomial.X)).degree < (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
        rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
        calc (Polynomial.C (a + d) * Polynomial.X).degree
            ≤ (Polynomial.C (a + d)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < 2 := by norm_num
      have h2 : (Polynomial.C (a * d - b * c)).degree < (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h1 h2)
    have hnat : q.natDegree = 2 := by
      have h1 : (-(Polynomial.C (a + d) * Polynomial.X) + Polynomial.C (a * d - b * c)).degree <
          (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · rw [Polynomial.degree_neg]
          calc (Polynomial.C (a + d) * Polynomial.X).degree
              ≤ (Polynomial.C (a + d)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
            _ < 2 := by norm_num
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
      have hd : q.degree = (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
        dsimp [q]
        rw [sub_eq_add_neg, add_assoc]
        exact Polynomial.degree_add_eq_left_of_degree_lt h1
      rw [Polynomial.degree_X_pow] at hd
      exact Polynomial.natDegree_eq_of_degree_eq_some hd
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨l1, hl1⟩ := IsAlgClosed.exists_root q hdeg
  have hchar : (a - l1) * (d - l1) = b * c := by
    have hev : l1 ^ 2 - (a + d) * l1 + (a * d - b * c) = 0 := by
      simpa [q, Polynomial.IsRoot] using hl1
    linear_combination hev
  have heig : ∃ w0 w1 : ℂ, (w0 ≠ 0 ∨ w1 ≠ 0) ∧
      a * w0 + b * w1 = l1 * w0 ∧ c * w0 + d * w1 = l1 * w1 := by
    by_cases hb : b ≠ 0
    · refine ⟨b, l1 - a, Or.inl hb, by ring, ?_⟩
      linear_combination -hchar
    · push_neg at hb
      by_cases hd : d = l1
      · refine ⟨0, 1, Or.inr one_ne_zero, by simp [hb], by simp [hd]⟩
      · have ha : a = l1 := by
          have : (a - l1) * (d - l1) = 0 := by rw [hchar, hb, zero_mul]
          rcases mul_eq_zero.mp this with h1 | h2
          · exact sub_eq_zero.mp h1
          · exact absurd (sub_eq_zero.mp h2) hd
        refine ⟨l1 - d, c, Or.inl (sub_ne_zero.mpr (Ne.symm hd)), ?_, by ring⟩
        rw [ha, hb]
        ring
  obtain ⟨w0, w1, hw_ne, hAw0, hAw1⟩ := heig
  let r : ℝ := Real.sqrt (‖w0‖ ^ 2 + ‖w1‖ ^ 2)
  have hr_pos : 0 < r := by
    apply Real.sqrt_pos.mpr
    rcases hw_ne with h0 | h1
    · have : 0 < ‖w0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
      linarith [sq_nonneg ‖w1‖]
    · have : 0 < ‖w1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
      linarith [sq_nonneg ‖w0‖]
  have hr_sq : r ^ 2 = ‖w0‖ ^ 2 + ‖w1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let v0 : ℂ := w0 / (r : ℂ)
  let v1 : ℂ := w1 / (r : ℂ)
  have hv_norm : star v0 * v0 + star v1 * v1 = 1 := by
    have h0 : star v0 * v0 = (‖w0‖ ^ 2 : ℂ) / (r : ℂ) ^ 2 := by
      dsimp [v0]
      rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq, Complex.conj_mul']
    have h1 : star v1 * v1 = (‖w1‖ ^ 2 : ℂ) / (r : ℂ) ^ 2 := by
      dsimp [v1]
      rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq, Complex.conj_mul']
    rw [h0, h1, ← add_div]
    have hnum : (‖w0‖ ^ 2 : ℂ) + (‖w1‖ ^ 2 : ℂ) = (r : ℂ) ^ 2 := by
      exact_mod_cast hr_sq.symm
    rw [hnum, div_self (pow_ne_zero 2 hr_ne)]
  have hAv0 : a * v0 + b * v1 = l1 * v0 := by
    dsimp [v0, v1]
    field_simp [hr_ne]
    linear_combination hAw0
  have hAv1 : c * v0 + d * v1 = l1 * v1 := by
    dsimp [v0, v1]
    field_simp [hr_ne]
    linear_combination hAw1
  let u0_raw : ℂ := -star v1
  let u1_raw : ℂ := star v0
  let off_raw : ℂ := star v0 * (a * u0_raw + b * u1_raw) + star v1 * (c * u0_raw + d * u1_raw)
  let t : ℝ := ‖off_raw‖
  let ω : ℂ := if off_raw = 0 then 1 else (t : ℂ) / off_raw
  have hω_unit : star ω * ω = 1 := by
    by_cases h0 : off_raw = 0
    · simp [ω, h0]
    · dsimp [ω]
      rw [if_neg h0, map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.conj_mul']
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne'
      simp [t, sq, div_self (mul_ne_zero ht_ne ht_ne)]
  have hω_off : ω * off_raw = (t : ℂ) := by
    by_cases h0 : off_raw = 0
    · simp [ω, t, h0]
    · dsimp [ω]
      rw [if_neg h0, div_mul_cancel₀ _ h0]
  let u0 : ℂ := ω * u0_raw
  let u1 : ℂ := ω * u1_raw
  let U : Mat2 := Matrix.of ![![v0, u0], ![v1, u1]]
  have hU_mul : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, u0, u1, u0_raw, u1_raw]
    · exact hv_norm
    · ring
    · ring
    · simp only [Complex.star_def] at hω_unit hv_norm
      calc (starRingEnd ℂ) ω * v1 * (ω * (starRingEnd ℂ) v1) +
            (starRingEnd ℂ) ω * v0 * (ω * (starRingEnd ℂ) v0)
          = ((starRingEnd ℂ) ω * ω) * ((starRingEnd ℂ) v0 * v0 + (starRingEnd ℂ) v1 * v1) := by ring
        _ = 1 := by rw [hω_unit, hv_norm, mul_one]
  have hU_mul' : U * Uᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, u0, u1, u0_raw, u1_raw]
    · simp only [Complex.star_def] at hω_unit hv_norm
      calc v0 * (starRingEnd ℂ) v0 + ω * (starRingEnd ℂ) v1 * ((starRingEnd ℂ) ω * v1)
          = (starRingEnd ℂ) v0 * v0 + ((starRingEnd ℂ) ω * ω) * ((starRingEnd ℂ) v1 * v1) := by ring
        _ = 1 := by rw [hω_unit, one_mul, hv_norm]
    · simp only [Complex.star_def] at hω_unit
      calc v0 * (starRingEnd ℂ) v1 - ω * (starRingEnd ℂ) v1 * ((starRingEnd ℂ) ω * v0)
          = v0 * (starRingEnd ℂ) v1 * (1 - (starRingEnd ℂ) ω * ω) := by ring
        _ = 0 := by rw [hω_unit, sub_self, mul_zero]
    · simp only [Complex.star_def] at hω_unit
      calc v1 * (starRingEnd ℂ) v0 - ω * (starRingEnd ℂ) v0 * ((starRingEnd ℂ) ω * v1)
          = v1 * (starRingEnd ℂ) v0 * (1 - (starRingEnd ℂ) ω * ω) := by ring
        _ = 0 := by rw [hω_unit, sub_self, mul_zero]
    · simp only [Complex.star_def] at hω_unit hv_norm
      calc v1 * (starRingEnd ℂ) v1 + ω * (starRingEnd ℂ) v0 * ((starRingEnd ℂ) ω * v0)
          = ((starRingEnd ℂ) ω * ω) * ((starRingEnd ℂ) v0 * v0) + (starRingEnd ℂ) v1 * v1 := by ring
        _ = 1 := by rw [hω_unit, one_mul, hv_norm]
  let l2 : ℂ := star u0 * (a * u0 + b * u1) + star u1 * (c * u0 + d * u1)
  refine ⟨U, l1, l2, t, norm_nonneg _, hU_mul, hU_mul', ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [triMat, U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · have : (star v0 * a + star v1 * c) * v0 + (star v0 * b + star v1 * d) * v1 =
        star v0 * (a * v0 + b * v1) + star v1 * (c * v0 + d * v1) := by ring
    change (star v0 * a + star v1 * c) * v0 + (star v0 * b + star v1 * d) * v1 = l1
    rw [this, hAv0, hAv1]
    linear_combination l1 * hv_norm
  · have : (star v0 * a + star v1 * c) * u0 + (star v0 * b + star v1 * d) * u1 = ω * off_raw := by
      dsimp [u0, u1, off_raw]
      ring
    change (star v0 * a + star v1 * c) * u0 + (star v0 * b + star v1 * d) * u1 = (t : ℂ)
    rw [this, hω_off]
  · have : (star u0 * a + star u1 * c) * v0 + (star u0 * b + star u1 * d) * v1 =
        star u0 * (a * v0 + b * v1) + star u1 * (c * v0 + d * v1) := by ring
    change (star u0 * a + star u1 * c) * v0 + (star u0 * b + star u1 * d) * v1 = 0
    rw [this, hAv0, hAv1]
    simp [u0, u1, u0_raw, u1_raw]
    ring
  · change (star u0 * a + star u1 * c) * u0 + (star u0 * b + star u1 * d) * u1 = l2
    dsimp [l2]
    ring

/- ### Part 4: Polynomial evaluation on upper-triangular 2 x 2 matrices -/

private lemma aeval_triMat_same (a c : ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (triMat a a c) p =
      triMat (p.eval a) (p.eval a) (c * p.derivative.eval a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, Polynomial.eval_add, Polynomial.derivative_add, Polynomial.eval_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triMat, mul_add]
  | monomial n r =>
    have hpow : ∀ k : ℕ, (triMat a a c) ^ k = triMat (a ^ k) (a ^ k) (c * (k : ℂ) * a ^ (k - 1)) := by
      intro k
      induction k with
      | zero =>
        ext i j
        fin_cases i <;> fin_cases j <;> simp [triMat]
      | succ k ih =>
        rw [pow_succ, ih]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [triMat, Matrix.mul_apply, Fin.sum_univ_two]
        · ring
        · cases k with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            rw [pow_succ]
            ring
        · ring
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      hpow n, Polynomial.eval_monomial, Polynomial.derivative_monomial, Polynomial.eval_monomial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triMat]
    ring

private lemma aeval_triMat_diff (a b c : ℂ) (hab : a ≠ b) (p : Polynomial ℂ) :
    Polynomial.aeval (triMat a b c) p =
      triMat (p.eval a) (p.eval b) (c * ((p.eval a - p.eval b) / (a - b))) := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, Polynomial.eval_add, Polynomial.eval_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triMat]
    field_simp [hsub]
    ring
  | monomial n r =>
    have hpow : ∀ k : ℕ, (triMat a b c) ^ k =
        triMat (a ^ k) (b ^ k) (c * ((a ^ k - b ^ k) / (a - b))) := by
      intro k
      induction k with
      | zero =>
        ext i j
        fin_cases i <;> fin_cases j <;> simp [triMat]
      | succ k ih =>
        rw [pow_succ, ih]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [triMat, Matrix.mul_apply, Fin.sum_univ_two]
        · ring
        · field_simp [hsub]
          ring
        · ring
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      hpow n, Polynomial.eval_monomial, Polynomial.eval_monomial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triMat]
    ring

/- ### Part 5: Explicit numerical-range containments (disk and ellipse) -/

private lemma disk_subset_numericalRange_jordan (a : ℂ) {t : ℝ} (ht : 0 < t)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    a + ((t / 2 : ℝ) : ℂ) * w ∈ numericalRange (triMat a a (t : ℂ)) := by
  let ρ : ℝ := ‖w‖
  have hρ0 : 0 ≤ ρ := norm_nonneg w
  have hρ1 : ρ ≤ 1 := hw
  let ω : ℂ := if w = 0 then 1 else w / (ρ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    by_cases h0 : w = 0
    · simp [ω, h0]
    · dsimp [ω]
      rw [if_neg h0, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0]
      exact div_self (norm_pos_iff.mpr h0).ne'
  have hω_mul : (ρ : ℂ) * ω = w := by
    by_cases h0 : w = 0
    · simp [ω, ρ, h0]
    · dsimp [ω]
      rw [if_neg h0, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne')]
  let s : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le : s ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith
  let r1 : ℝ := Real.sqrt ((1 + s) / 2)
  let r2 : ℝ := Real.sqrt ((1 - s) / 2)
  have hr1_sq : r1 ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
  have hr2_sq : r2 ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
  have hr12 : r1 * r2 = ρ / 2 := by
    have hsq : (r1 * r2) ^ 2 = (ρ / 2) ^ 2 := by
      rw [mul_pow, hr1_sq, hr2_sq]
      have hs_sq : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
      nlinarith
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  let u : Vec2 := mkVec2 (r1 : ℂ) ((r2 : ℂ) * ω)
  have hu_norm : ‖u‖ = 1 := by
    apply norm_mkVec2_eq_one
    rw [norm_mul, Complex.norm_real, Complex.norm_real, hω_norm, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      hr1_sq, hr2_sq]
    ring
  refine ⟨u, hu_norm, ?_⟩
  rw [inner_vec2, toEuclideanCLM_apply, toEuclideanCLM_apply]
  simp only [u, mkVec2_apply_0, mkVec2_apply_1, triMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul, zero_add]
  have hω_sq : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω_norm]
    norm_num
  have hr_sum : (r1 : ℂ) ^ 2 + (r2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by linarith [hr1_sq, hr2_sq] : r1 ^ 2 + r2 ^ 2 = 1)
  have hr_prod : (r1 : ℂ) * (r2 : ℂ) = ((ρ / 2 : ℝ) : ℂ) := by
    exact_mod_cast hr12
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  have h1 : (r1 : ℂ) * (a * (r1 : ℂ) + (t : ℂ) * ((r2 : ℂ) * ω)) +
      (r2 : ℂ) * (starRingEnd ℂ) ω * (a * ((r2 : ℂ) * ω)) =
      a * ((r1 : ℂ) ^ 2 + (r2 : ℂ) ^ 2 * ((starRingEnd ℂ) ω * ω)) +
      (t : ℂ) * ((r1 : ℂ) * (r2 : ℂ)) * ω := by
    ring
  rw [Complex.star_def] at hω_sq
  rw [h1, hω_sq, mul_one, hr_sum, mul_one, hr_prod]
  push_cast
  calc a + (t : ℂ) * ((ρ : ℂ) / 2) * ω
      = a + (t : ℂ) / 2 * ((ρ : ℂ) * ω) := by ring
    _ = a + (t : ℂ) / 2 * w := by rw [hω_mul]

private lemma ellipse_subset_numericalRange_diff (l1 l2 : ℂ) (hdiff : l1 ≠ l2)
    {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hell : (z.re) ^ 2 / (1 + (t / ‖l1 - l2‖) ^ 2) + (z.im) ^ 2 / (t / ‖l1 - l2‖) ^ 2 ≤ 1) :
    (l1 + l2) / 2 + ((l1 - l2) / 2) * z ∈ numericalRange (triMat l1 l2 (t : ℂ)) := by
  let δ : ℂ := (l1 - l2) / 2
  have hδ_ne : δ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hdiff) two_ne_zero
  have hδ_norm : ‖δ‖ = ‖l1 - l2‖ / 2 := by
    simp [δ]
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ_ne
  let b : ℝ := t / (2 * ‖δ‖)
  have hb_eq : b = t / ‖l1 - l2‖ := by
    dsimp [b]
    rw [hδ_norm]
    field_simp
  have hb_pos : 0 < b := div_pos ht (by positivity)
  have hell' : z.re ^ 2 / (1 + b ^ 2) + z.im ^ 2 / b ^ 2 ≤ 1 := by
    rwa [hb_eq]
  let a2 : ℝ := 1 + b ^ 2
  have ha2_pos : 0 < a2 := by positivity
  have hdisc : 0 ≤ a2 * b ^ 2 - b ^ 2 * z.re ^ 2 - a2 * z.im ^ 2 := by
    have hmul : (z.re ^ 2 / a2 + z.im ^ 2 / b ^ 2) * (a2 * b ^ 2) ≤ 1 * (a2 * b ^ 2) :=
      mul_le_mul_of_nonneg_right hell' (by positivity)
    have hsimp : (z.re ^ 2 / a2 + z.im ^ 2 / b ^ 2) * (a2 * b ^ 2) =
        b ^ 2 * z.re ^ 2 + a2 * z.im ^ 2 := by
      field_simp [ha2_pos.ne', hb_pos.ne']
    linarith
  let s : ℝ := z.re / a2
  have hs_abs : s ^ 2 ≤ 1 := by
    have hre_sq : z.re ^ 2 ≤ a2 := by
      have : z.re ^ 2 / a2 ≤ 1 := by
        have hnn : 0 ≤ z.im ^ 2 / b ^ 2 := by positivity
        linarith
      exact (div_le_one ha2_pos).mp this
    have ha2_ge : 1 ≤ a2 := by dsimp [a2]; nlinarith
    rw [div_pow, div_le_one (pow_pos ha2_pos 2)]
    nlinarith
  have hval : (z.re - s) ^ 2 + z.im ^ 2 ≤ b ^ 2 * (1 - s ^ 2) := by
    have hdiff_eq : b ^ 2 * (1 - s ^ 2) - ((z.re - s) ^ 2 + z.im ^ 2) =
        (a2 * b ^ 2 - b ^ 2 * z.re ^ 2 - a2 * z.im ^ 2) / a2 := by
      dsimp [s, a2]
      field_simp [ha2_pos.ne']
      ring
    have hnn : 0 ≤ (a2 * b ^ 2 - b ^ 2 * z.re ^ 2 - a2 * z.im ^ 2) / a2 :=
      div_nonneg hdisc ha2_pos.le
    linarith
  let f : ℝ → ℝ := fun x => (z.re - x) ^ 2 + z.im ^ 2 - b ^ 2 * (1 - x ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have hf_s : f s ≤ 0 := by dsimp [f]; linarith
  have hf_one : 0 ≤ f 1 := by dsimp [f]; nlinarith
  have hs_le1 : s ≤ 1 := by nlinarith
  have hs_ge_neg1 : -1 ≤ s := by nlinarith
  obtain ⟨x0, hx0_mem, hx0_eq⟩ := intermediate_value_Icc hs_le1 hf_cont.continuousOn ⟨hf_s, hf_one⟩
  have hx0_lo : -1 ≤ x0 := le_trans hs_ge_neg1 hx0_mem.1
  have hx0_hi : x0 ≤ 1 := hx0_mem.2
  have hx0_eq' : (z.re - x0) ^ 2 + z.im ^ 2 = b ^ 2 * (1 - x0 ^ 2) := by
    dsimp [f] at hx0_eq
    linarith
  let r1 : ℝ := Real.sqrt ((1 + x0) / 2)
  let r2 : ℝ := Real.sqrt ((1 - x0) / 2)
  have hr1_sq : r1 ^ 2 = (1 + x0) / 2 := Real.sq_sqrt (by linarith)
  have hr2_sq : r2 ^ 2 = (1 - x0) / 2 := Real.sq_sqrt (by linarith)
  have hr12_sq : (2 * b * r1 * r2) ^ 2 = (z.re - x0) ^ 2 + z.im ^ 2 := by
    calc (2 * b * r1 * r2) ^ 2 = 4 * b ^ 2 * r1 ^ 2 * r2 ^ 2 := by ring
      _ = 4 * b ^ 2 * ((1 + x0) / 2) * ((1 - x0) / 2) := by rw [hr1_sq, hr2_sq]
      _ = b ^ 2 * (1 - x0 ^ 2) := by ring
      _ = (z.re - x0) ^ 2 + z.im ^ 2 := hx0_eq'.symm
  let w : ℂ := ⟨z.re - x0, z.im⟩
  have hw_norm_sq : ‖w‖ ^ 2 = (2 * b * r1 * r2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [w]
    linarith [hr12_sq]
  have hw_norm : ‖w‖ = 2 * b * r1 * r2 :=
    (pow_left_inj₀ (norm_nonneg w) (by positivity) two_ne_zero).mp hw_norm_sq
  let ωw : ℂ := if w = 0 then 1 else w / (‖w‖ : ℂ)
  have hωw_norm : ‖ωw‖ = 1 := by
    by_cases h0 : w = 0
    · simp [ωw, h0]
    · dsimp [ωw]
      rw [if_neg h0, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
      exact div_self (norm_pos_iff.mpr h0).ne'
  have hωw_mul : (2 * b * r1 * r2 : ℂ) * ωw = w := by
    by_cases h0 : w = 0
    · have : 2 * b * r1 * r2 = 0 := by rw [← hw_norm, h0, norm_zero]
      have : (2 * b * r1 * r2 : ℂ) = 0 := by exact_mod_cast this
      simp [ωw, h0, this]
    · dsimp [ωw]
      rw [if_neg h0]
      have hcast : (2 * b * r1 * r2 : ℂ) = (‖w‖ : ℂ) := by exact_mod_cast hw_norm.symm
      rw [hcast, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne')]
  let ωδ : ℂ := δ / (‖δ‖ : ℂ)
  have hωδ_norm : ‖ωδ‖ = 1 := by
    dsimp [ωδ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg δ)]
    exact div_self hδ_pos.ne'
  let ω : ℂ := ωw * ωδ
  have hω_norm : ‖ω‖ = 1 := by rw [norm_mul, hωw_norm, hωδ_norm, mul_one]
  let u : Vec2 := mkVec2 (r1 : ℂ) ((r2 : ℂ) * ω)
  have hu_norm : ‖u‖ = 1 := by
    apply norm_mkVec2_eq_one
    rw [norm_mul, Complex.norm_real, Complex.norm_real, hω_norm, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      hr1_sq, hr2_sq]
    ring
  refine ⟨u, hu_norm, ?_⟩
  rw [inner_vec2, toEuclideanCLM_apply, toEuclideanCLM_apply]
  simp only [u, mkVec2_apply_0, mkVec2_apply_1, triMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul, zero_add]
  have hω_sq : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω_norm]
    norm_num
  have hr1_c : (r1 : ℂ) ^ 2 = ((1 + x0) / 2 : ℂ) := by exact_mod_cast hr1_sq
  have hr2_c : (r2 : ℂ) ^ 2 = ((1 - x0) / 2 : ℂ) := by exact_mod_cast hr2_sq
  have htw : (t : ℂ) * ((r1 : ℂ) * (r2 : ℂ)) * ω = δ * w := by
    have ht_eq : (t : ℂ) = 2 * (b : ℂ) * (‖δ‖ : ℂ) := by
      have : t = 2 * b * ‖δ‖ := by
        dsimp [b]
        field_simp [hδ_pos.ne']
      exact_mod_cast this
    have hδ_eq : (‖δ‖ : ℂ) * ωδ = δ := by
      dsimp [ωδ]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hδ_pos.ne')]
    calc (t : ℂ) * ((r1 : ℂ) * (r2 : ℂ)) * ω
        = (2 * (b : ℂ) * (‖δ‖ : ℂ)) * ((r1 : ℂ) * (r2 : ℂ)) * (ωw * ωδ) := by rw [ht_eq]
      _ = ((‖δ‖ : ℂ) * ωδ) * ((2 * (b : ℂ) * (r1 : ℂ) * (r2 : ℂ)) * ωw) := by ring
      _ = δ * w := by
        rw [hδ_eq]
        simpa [mul_assoc] using congrArg (δ * ·) hωw_mul
  have hz_eq : (x0 : ℂ) + w = z := by
    apply Complex.ext <;> simp [w]
  rw [Complex.star_def] at hω_sq
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  calc (r1 : ℂ) * (l1 * (r1 : ℂ) + (t : ℂ) * ((r2 : ℂ) * ω)) +
        (r2 : ℂ) * (starRingEnd ℂ) ω * (l2 * ((r2 : ℂ) * ω))
      = l1 * (r1 : ℂ) ^ 2 + l2 * (r2 : ℂ) ^ 2 * ((starRingEnd ℂ) ω * ω) +
        (t : ℂ) * ((r1 : ℂ) * (r2 : ℂ)) * ω := by ring
    _ = l1 * ((1 + x0) / 2 : ℂ) + l2 * ((1 - x0) / 2 : ℂ) * 1 + δ * w := by
        rw [hω_sq, hr1_c, hr2_c, htw]
    _ = (l1 + l2) / 2 + δ * ((x0 : ℂ) + w) := by
        dsimp [δ]
        ring
    _ = (l1 + l2) / 2 + ((l1 - l2) / 2) * z := by
        rw [hz_eq]

/- ### Part 6: Schwarz lemma consequences on the unit disk -/

private lemma mobius_norm_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖(z - a) / (1 - star a * z)‖ < 1 := by
  have hden_pos : 0 < ‖1 - star a * z‖ := by
    have h1 : ‖star a * z‖ < 1 := by
      rw [norm_mul, norm_star]
      nlinarith [norm_nonneg a, norm_nonneg z]
    have h2 : 1 - ‖star a * z‖ ≤ ‖1 - star a * z‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (star a * z)
    linarith
  rw [norm_div, div_lt_one hden_pos]
  have hid : ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]

private lemma mobius_den_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - star a * z ≠ 0 := by
  intro h
  have h1 : ‖star a * z‖ = 1 := by
    have : star a * z = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one]
  rw [norm_mul, norm_star] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

private lemma schwarz_deriv_bound (q : Polynomial ℂ)
    (hq : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖q.eval z‖ ≤ 1) :
    ‖q.derivative.eval 0‖ ≤ 1 - ‖q.eval 0‖ ^ 2 := by
  have hfor_c : ∀ c : ℝ, 0 < c → c < 1 →
      c * ‖q.derivative.eval 0‖ ≤ 1 - c ^ 2 * ‖q.eval 0‖ ^ 2 := by
    intro c hc0 hc1
    let a : ℂ := (c : ℂ) * q.eval 0
    have ha : ‖a‖ < 1 := by
      dsimp [a]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      have h0 : ‖q.eval 0‖ ≤ 1 := hq 0 (by simp)
      nlinarith
    let f : ℂ → ℂ := fun z => ((c : ℂ) * q.eval z - a) / (1 - star a * ((c : ℂ) * q.eval z))
    have hq_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(c : ℂ) * q.eval z‖ < 1 := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      have hqz : ‖q.eval z‖ ≤ 1 := hq z hz.le
      nlinarith
    have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
      intro z hz
      have hden : 1 - star a * ((c : ℂ) * q.eval z) ≠ 0 :=
        mobius_den_ne_zero ha (hq_lt z hz)
      have hnum : DifferentiableAt ℂ (fun w => (c : ℂ) * q.eval w - a) z :=
        ((differentiableAt_const _).mul q.differentiableAt).sub (differentiableAt_const _)
      have hden_d : DifferentiableAt ℂ (fun w => 1 - star a * ((c : ℂ) * q.eval w)) z :=
        (differentiableAt_const _).sub ((differentiableAt_const _).mul
          ((differentiableAt_const _).mul q.differentiableAt))
      exact (hnum.div hden_d hden).differentiableWithinAt
    have hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (mobius_norm_lt_one ha (hq_lt z hz)).le
    have hf0 : f 0 = 0 := by simp [f, a]
    have hbound : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ ‖z‖ :=
      fun z hz => Complex.norm_le_norm_of_mapsTo_ball hf_diff hf_maps hf0 hz
    have hderiv_num : HasDerivAt (fun w => (c : ℂ) * q.eval w - a)
        ((c : ℂ) * q.derivative.eval 0) 0 := by
      have hq' := q.hasDerivAt 0
      simpa using (hq'.const_mul (c : ℂ)).sub_const a
    have hderiv_den : HasDerivAt (fun w => 1 - star a * ((c : ℂ) * q.eval w))
        (-(star a * ((c : ℂ) * q.derivative.eval 0))) 0 := by
      have hq' := q.hasDerivAt 0
      exact ((hq'.const_mul (c : ℂ)).const_mul (star a)).const_sub (1 : ℂ)
    have hden0 : 1 - star a * a ≠ 0 := mobius_den_ne_zero ha ha
    have hderiv_f : HasDerivAt f (((c : ℂ) * q.derivative.eval 0) / (1 - star a * a)) 0 := by
      have hdiv := hderiv_num.div hderiv_den (by simpa [a] using hden0)
      have hval : ((c : ℂ) * q.derivative.eval 0 * (1 - star a * ((c : ℂ) * q.eval 0)) -
          ((c : ℂ) * q.eval 0 - a) * -(star a * ((c : ℂ) * q.derivative.eval 0))) /
          (1 - star a * ((c : ℂ) * q.eval 0)) ^ 2 =
          ((c : ℂ) * q.derivative.eval 0) / (1 - star a * a) := by
        change ((c : ℂ) * q.derivative.eval 0 * (1 - star a * a) -
          (a - a) * -(star a * ((c : ℂ) * q.derivative.eval 0))) /
          (1 - star a * a) ^ 2 = ((c : ℂ) * q.derivative.eval 0) / (1 - star a * a)
        field_simp [hden0]
        ring
      rwa [hval] at hdiv
    have hslope : ‖((c : ℂ) * q.derivative.eval 0) / (1 - star a * a)‖ ≤ 1 := by
      have htend : Filter.Tendsto (fun n : ℕ => ‖f ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) /
          ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)‖) Filter.atTop
          (nhds ‖((c : ℂ) * q.derivative.eval 0) / (1 - star a * a)‖) := by
        have hslope_t := hderiv_f.tendsto_slope_zero
        have hseq : Filter.Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 2) : ℝ) : ℂ))
            Filter.atTop (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
              have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
              exact this.congr fun n => by simp [Nat.cast_add]
            have h2 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h1
            exact h2.congr (fun n => rfl) |>.trans (by simp)
          · filter_upwards with n
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
            positivity
        have hcomp := (hslope_t.comp hseq).norm
        refine hcomp.congr fun n => ?_
        simp [hf0, div_eq_inv_mul]
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
      have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have ht_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hnorm_t : ‖((1 / ((n : ℝ) + 2) : ℝ) : ℂ)‖ = 1 / ((n : ℝ) + 2) := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      rw [norm_div, hnorm_t, div_le_one ht_pos]
      have hb := hbound ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) (by rwa [hnorm_t])
      rwa [hnorm_t] at hb
    have hden_eq : ‖1 - star a * a‖ = 1 - c ^ 2 * ‖q.eval 0‖ ^ 2 := by
      have ha_sq : star a * a = ((c ^ 2 * ‖q.eval 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        dsimp [a]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
        push_cast
        ring
      rw [ha_sq]
      have hsub : (1 : ℂ) - ((c ^ 2 * ‖q.eval 0‖ ^ 2 : ℝ) : ℂ) =
          ((1 - c ^ 2 * ‖q.eval 0‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg]
      have h0 : ‖q.eval 0‖ ≤ 1 := hq 0 (by simp)
      have h02 : ‖q.eval 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (q.eval 0)]
      nlinarith
    have hden_pos : 0 < 1 - c ^ 2 * ‖q.eval 0‖ ^ 2 := by
      have h0 : ‖q.eval 0‖ ≤ 1 := hq 0 (by simp)
      have h02 : ‖q.eval 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (q.eval 0)]
      nlinarith
    rw [norm_div, hden_eq, div_le_one hden_pos, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc0.le] at hslope
    exact hslope
  have htend : Filter.Tendsto (fun n : ℕ =>
      (1 - (1 - 1 / ((n : ℝ) + 2)) ^ 2 * ‖q.eval 0‖ ^ 2) -
      (1 - 1 / ((n : ℝ) + 2)) * ‖q.derivative.eval 0‖) Filter.atTop
      (nhds ((1 - ‖q.eval 0‖ ^ 2) - ‖q.derivative.eval 0‖)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
      exact this.congr fun n => by simp [Nat.cast_add]
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h0
    have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((h1.pow 2).mul (tendsto_const_nhds (x := ‖q.eval 0‖ ^ 2)))).sub
      (h1.mul (tendsto_const_nhds (x := ‖q.derivative.eval 0‖))))
    simpa using h2
  have hge : 0 ≤ (1 - ‖q.eval 0‖ ^ 2) - ‖q.derivative.eval 0‖ := by
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
    have hc0 : 0 < (1 : ℝ) - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    have hc1 : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    linarith [hfor_c _ hc0 hc1]
  linarith

private lemma schwarz_pick_symm (h : Polynomial ℂ)
    (hh : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖h.eval z‖ ≤ 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let α := (c : ℂ) * h.eval (r : ℂ)
    let β := (c : ℂ) * h.eval (-(r : ℂ))
    ‖β - α‖ ≤ (2 * r / (1 + r ^ 2)) * ‖1 - star α * β‖ := by
  intro α β
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1
  have hnr_norm : ‖(-(r : ℂ))‖ < 1 := by
    rw [norm_neg]
    exact hr_norm
  have hα : ‖α‖ < 1 := by
    dsimp [α]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    have := hh (r : ℂ) hr_norm.le
    nlinarith
  have hβ : ‖β‖ < 1 := by
    dsimp [β]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    have := hh (-(r : ℂ)) hnr_norm.le
    nlinarith
  let m : ℂ → ℂ := fun z => (z + (r : ℂ)) / (1 + (r : ℂ) * z)
  have hm_den : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + (r : ℂ) * z ≠ 0 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h := mobius_den_ne_zero (a := -(r : ℂ)) (z := z) hnr_norm hz
    simpa [Complex.star_def, sub_neg_eq_add] using h
  have hm_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖m z‖ < 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h := mobius_norm_lt_one (a := -(r : ℂ)) (z := z) hnr_norm hz
    simpa [m, Complex.star_def, sub_neg_eq_add] using h
  have hch_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(c : ℂ) * h.eval (m z)‖ < 1 := by
    intro z hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    have := hh (m z) (hm_lt z hz).le
    nlinarith
  let Φ : ℂ → ℂ := fun z =>
    ((c : ℂ) * h.eval (m z) - α) / (1 - star α * ((c : ℂ) * h.eval (m z)))
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 1) := by
    intro z hz
    have hm_diff : DifferentiableAt ℂ m z :=
      (differentiableAt_id.add (differentiableAt_const _)).div
        ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
        (hm_den z hz)
    have hhm_diff : DifferentiableAt ℂ (fun w => (c : ℂ) * h.eval (m w)) z :=
      (differentiableAt_const _).mul (h.differentiableAt.comp z hm_diff)
    have hden_ne : 1 - star α * ((c : ℂ) * h.eval (m z)) ≠ 0 :=
      mobius_den_ne_zero hα (hch_lt z hz)
    exact ((hhm_diff.sub (differentiableAt_const _)).div
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul hhm_diff))
      hden_ne).differentiableWithinAt
  have hΦ_maps : Set.MapsTo Φ (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (mobius_norm_lt_one hα (hch_lt z hz)).le
  have hΦ0 : Φ 0 = 0 := by simp [Φ, m, α]
  let z0 : ℂ := ((-2 * r / (1 + r ^ 2) : ℝ) : ℂ)
  have hz0_norm : ‖z0‖ = 2 * r / (1 + r ^ 2) := by
    dsimp [z0]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_eq_neg_self.mpr]
    · ring
    · have : 0 ≤ 2 * r / (1 + r ^ 2) := by positivity
      have hneg : -2 * r / (1 + r ^ 2) = -(2 * r / (1 + r ^ 2)) := by ring
      linarith
  have hz0_lt : ‖z0‖ < 1 := by
    rw [hz0_norm, div_lt_one (by positivity)]
    nlinarith [sq_nonneg (1 - r)]
  have hm_z0 : m z0 = -(r : ℂ) := by
    dsimp [m, z0]
    have h1 : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
    have h2 : (1 - (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by nlinarith : (0 : ℝ) < 1 - r ^ 2).ne'
    push_cast
    field_simp [h1]
    have hden_z0 : 1 + (r : ℂ) ^ 2 + -(2 * (r : ℂ) ^ 2) = 1 - (r : ℂ) ^ 2 := by ring
    rw [hden_z0, div_eq_iff h2]
    ring
  have hΦ_z0 : Φ z0 = (β - α) / (1 - star α * β) := by
    dsimp [Φ, β]
    rw [hm_z0]
  have hle := Complex.norm_le_norm_of_mapsTo_ball hΦ_diff hΦ_maps hΦ0 hz0_lt
  rw [hΦ_z0, hz0_norm, norm_div] at hle
  have hden_pos : 0 < ‖1 - star α * β‖ := norm_pos_iff.mpr (mobius_den_ne_zero hα hβ)
  exact (div_le_iff₀ hden_pos).mp hle

/- ### Part 7: Algebraic bridge from Schwarz-Pick to the 2 x 2 norm criterion -/

private lemma algebraic_small_t {t a b : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 3 / 2)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    t ^ 2 * (a + b) ^ 2 ≤ (4 - a ^ 2) * (4 - b ^ 2) := by
  have h9 : 9 * (a + b) ^ 2 ≤ 4 * (4 - a ^ 2) * (4 - b ^ 2) := by
    have hid : 4 * (4 - a ^ 2) * (4 - b ^ 2) - 9 * (a + b) ^ 2 =
        4 * (1 - a ^ 2) * (1 - b ^ 2) + 21 * (1 - a ^ 2) + 21 * (1 - b ^ 2) +
        18 * (1 - a * b) := by ring
    have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h1b : 0 ≤ 1 - b ^ 2 := by nlinarith
    have hab : 0 ≤ 1 - a * b := by nlinarith
    nlinarith [mul_nonneg h1a h1b]
  have ht2 : t ^ 2 ≤ 9 / 4 := by nlinarith
  nlinarith [sq_nonneg (a + b)]

private lemma algebraic_schwarz_pick_bridge {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    (hsp : ‖β - α‖ ≤ (2 * r / (1 + r ^ 2)) * ‖1 - star α * β‖) :
    (4 - r ^ 2) ^ 2 * ‖α - β‖ ^ 2 ≤ 4 * r ^ 2 * (4 - ‖α‖ ^ 2) * (4 - ‖β‖ ^ 2) := by
  set a := ‖α‖
  set b := ‖β‖
  set d := ‖α - β‖
  have ha0 : 0 ≤ a := norm_nonneg α
  have hb0 : 0 ≤ b := norm_nonneg β
  have hd0 : 0 ≤ d := norm_nonneg (α - β)
  have hd_tri : d ≤ a + b := by
    simpa [d, a, b] using norm_sub_le α β
  have hid_mob : ‖1 - star α * β‖ ^ 2 = d ^ 2 + (1 - a ^ 2) * (1 - b ^ 2) := by
    have : ‖1 - star α * β‖ ^ 2 - ‖β - α‖ ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) := by
      simp only [a, b, Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hba : ‖β - α‖ = d := norm_sub_rev β α
    rw [hba] at this
    linarith
  have hd_sp : (1 - r ^ 2) ^ 2 * d ^ 2 ≤ 4 * r ^ 2 * (1 - a ^ 2) * (1 - b ^ 2) := by
    have hsp' : d ≤ (2 * r / (1 + r ^ 2)) * ‖1 - star α * β‖ := by
      rwa [norm_sub_rev] at hsp
    have hsq : d ^ 2 ≤ (2 * r / (1 + r ^ 2)) ^ 2 * ‖1 - star α * β‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ hd0 hsp' 2
      rwa [mul_pow] at h1
    rw [hid_mob] at hsq
    have hden : 0 < (1 + r ^ 2) ^ 2 := by positivity
    have hmul : d ^ 2 * (1 + r ^ 2) ^ 2 ≤ 4 * r ^ 2 * (d ^ 2 + (1 - a ^ 2) * (1 - b ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hsq hden.le
      have hsimp : (2 * r / (1 + r ^ 2)) ^ 2 * (d ^ 2 + (1 - a ^ 2) * (1 - b ^ 2)) * (1 + r ^ 2) ^ 2 =
          4 * r ^ 2 * (d ^ 2 + (1 - a ^ 2) * (1 - b ^ 2)) := by
        field_simp [hden.ne']
        ring
      linarith
    nlinarith
  set P := (4 - a ^ 2) * (4 - b ^ 2)
  set Q1 := (1 - a ^ 2) * (1 - b ^ 2)
  have ha2 : a ^ 2 ≤ 1 := by nlinarith only [ha0, hα]
  have hb2 : b ^ 2 ≤ 1 := by nlinarith only [hb0, hβ]
  have hr2 : r ^ 2 < 1 := by nlinarith only [hr0, hr1]
  have hP_pos : 0 < P := by dsimp [P]; nlinarith only [ha2, hb2]
  have hQ1_nn : 0 ≤ Q1 := by dsimp [Q1]; nlinarith only [ha2, hb2]
  by_contra hlt
  push_neg at hlt
  have hltP : 4 * r ^ 2 * P < (4 - r ^ 2) ^ 2 * d ^ 2 := by
    dsimp [P]
    linarith only [hlt]
  have h1 : (4 - r ^ 2) ^ 2 * Q1 > (1 - r ^ 2) ^ 2 * P := by
    have h4r : 0 < 4 * r ^ 2 := by positivity
    have hmul1 : 4 * r ^ 2 * ((4 - r ^ 2) ^ 2 * Q1) ≥ (4 - r ^ 2) ^ 2 * ((1 - r ^ 2) ^ 2 * d ^ 2) := by
      have := mul_le_mul_of_nonneg_left hd_sp (sq_nonneg (4 - r ^ 2))
      nlinarith only [this]
    have hmul2 : (1 - r ^ 2) ^ 2 * ((4 - r ^ 2) ^ 2 * d ^ 2) >
        (1 - r ^ 2) ^ 2 * (4 * r ^ 2 * P) := by
      have h1r : 0 < (1 - r ^ 2) ^ 2 := by nlinarith only [hr2]
      exact mul_lt_mul_of_pos_left hltP h1r
    nlinarith only [hmul1, hmul2, h4r]
  have h2 : (4 - r ^ 2) ^ 2 * (a + b) ^ 2 > 4 * r ^ 2 * P := by
    have hd2 : d ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hd0 hd_tri 2
    nlinarith only [hd2, hltP, sq_nonneg (4 - r ^ 2)]
  set u := Real.sqrt (Q1 / P)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = Q1 / P := Real.sq_sqrt (div_nonneg hQ1_nn hP_pos.le)
  have hu_le : u ≤ 1 / 4 := by
    have hqp : Q1 / P ≤ 1 / 16 := by
      rw [div_le_iff₀ hP_pos]
      dsimp [P, Q1]
      have h1 : 0 ≤ (4 - a ^ 2) * (4 - b ^ 2) - 16 * (1 - a ^ 2) * (1 - b ^ 2) := by
        have hid : (4 - a ^ 2) * (4 - b ^ 2) - 16 * (1 - a ^ 2) * (1 - b ^ 2) =
            12 * (a ^ 2 * (1 - b ^ 2) + b ^ 2 * (1 - a ^ 2)) + 9 * a ^ 2 * b ^ 2 := by ring
        rw [hid]
        nlinarith only [ha2, hb2, sq_nonneg a, sq_nonneg b]
      linarith
    have : u ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by linarith only [hu_sq, hqp]
    nlinarith only [hu_nn, this]
  have hu_gt : (1 - r ^ 2) / (4 - r ^ 2) < u := by
    have h4r_pos : 0 < 4 - r ^ 2 := by linarith only [hr2]
    have h1r_nn : 0 ≤ (1 - r ^ 2) / (4 - r ^ 2) := div_nonneg (by linarith only [hr2]) h4r_pos.le
    have hsq : ((1 - r ^ 2) / (4 - r ^ 2)) ^ 2 < u ^ 2 := by
      rw [hu_sq, div_pow, div_lt_div_iff₀ (pow_pos h4r_pos 2) hP_pos]
      linarith only [h1]
    nlinarith only [hu_nn, h1r_nn, hsq]
  have h1u_pos : 0 < 1 - u := by linarith
  have h14u_nn : 0 ≤ 1 - 4 * u := by linarith
  have hr2_ge : (1 - 4 * u) / (1 - u) < r ^ 2 := by
    have h4r_pos : 0 < 4 - r ^ 2 := by nlinarith
    have hcross : 1 - r ^ 2 < u * (4 - r ^ 2) := (div_lt_iff₀ h4r_pos).mp hu_gt
    rw [div_lt_iff₀ h1u_pos]
    linarith
  have hv_gt : r ^ 2 / (4 - r ^ 2) ^ 2 < (a + b) ^ 2 / (4 * P) := by
    have h4r_pos : 0 < 4 - r ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ (pow_pos h4r_pos 2) (by positivity)]
    linarith
  have hmono : ((1 - 4 * u) / (1 - u)) / (4 - (1 - 4 * u) / (1 - u)) ^ 2 ≤
      r ^ 2 / (4 - r ^ 2) ^ 2 := by
    set x := (1 - 4 * u) / (1 - u)
    set y := r ^ 2
    have hx0 : 0 ≤ x := div_nonneg h14u_nn h1u_pos.le
    have hy1 : y < 1 := hr2
    have hxy : x < y := hr2_ge
    have h4x : 0 < 4 - x := by linarith only [hxy, hy1]
    have h4y : 0 < 4 - y := by linarith only [hy1]
    rw [div_le_div_iff₀ (pow_pos h4x 2) (pow_pos h4y 2)]
    have hid : y * (4 - x) ^ 2 - x * (4 - y) ^ 2 = (y - x) * (16 - x * y) := by ring
    have h16 : 0 ≤ 16 - x * y := by nlinarith only [hx0, hy1, hxy]
    have hprod : 0 ≤ (y - x) * (16 - x * y) := mul_nonneg (by linarith only [hxy]) h16
    linarith only [hid, hprod]
  have hsimp_x : ((1 - 4 * u) / (1 - u)) / (4 - (1 - 4 * u) / (1 - u)) ^ 2 =
      (1 - 4 * u) * (1 - u) / 9 := by
    have h4x : 4 - (1 - 4 * u) / (1 - u) = 3 / (1 - u) := by
      field_simp [h1u_pos.ne']
      ring
    rw [h4x]
    field_simp [h1u_pos.ne']
    ring
  have hstrict : (1 - 4 * u) * (1 - u) / 9 < (a + b) ^ 2 / (4 * P) := by
    linarith only [hmono, hv_gt, hsimp_x]
  have hmul_P : 4 * P * (1 - 5 * u + 4 * u ^ 2) < 9 * (a + b) ^ 2 := by
    have := mul_lt_mul_of_pos_right hstrict (show (0 : ℝ) < 36 * P by positivity)
    have hL : (1 - 4 * u) * (1 - u) / 9 * (36 * P) = 4 * P * (1 - 5 * u + 4 * u ^ 2) := by ring
    have hR : (a + b) ^ 2 / (4 * P) * (36 * P) = 9 * (a + b) ^ 2 := by
      field_simp [hP_pos.ne']
      ring
    linarith only [this, hL, hR]
  have hu_P : P * u = Real.sqrt (P * Q1) := by
    have : (P * u) ^ 2 = P * Q1 := by
      rw [mul_pow, hu_sq]
      field_simp [hP_pos.ne']
    have hnn : 0 ≤ P * u := mul_nonneg hP_pos.le hu_nn
    rw [← Real.sqrt_sq hnn, this]
  have hu2_P : P * u ^ 2 = Q1 := by
    rw [hu_sq]
    field_simp [hP_pos.ne']
  have hcontra : 4 * (P + 4 * Q1) - 9 * (a + b) ^ 2 < 20 * Real.sqrt (P * Q1) := by
    have hexp : 4 * P * (1 - 5 * u + 4 * u ^ 2) = 4 * (P + 4 * Q1) - 20 * Real.sqrt (P * Q1) := by
      calc 4 * P * (1 - 5 * u + 4 * u ^ 2)
          = 4 * P - 20 * (P * u) + 16 * (P * u ^ 2) := by ring
        _ = 4 * (P + 4 * Q1) - 20 * Real.sqrt (P * Q1) := by rw [hu_P, hu2_P]; ring
    linarith only [hmul_P, hexp]
  have hR_nn : 0 ≤ 4 * (P + 4 * Q1) - 9 * (a + b) ^ 2 := by
    have hid : 4 * (P + 4 * Q1) - 9 * (a + b) ^ 2 =
        20 * (1 - a ^ 2) * (1 - b ^ 2) + 21 * (1 - a ^ 2) + 21 * (1 - b ^ 2) +
        18 * (1 - a * b) := by
      dsimp [P, Q1]
      ring
    have h1a : 0 ≤ 1 - a ^ 2 := by linarith only [ha2]
    have h1b : 0 ≤ 1 - b ^ 2 := by linarith only [hb2]
    have hab : 0 ≤ 1 - a * b := by nlinarith only [ha0, hb0, hα, hβ]
    nlinarith only [hid, h1a, h1b, hab, mul_nonneg h1a h1b]
  have hsq_pos : 400 * (P * Q1) ≤ (4 * (P + 4 * Q1) - 9 * (a + b) ^ 2) ^ 2 := by
    have hid : (4 * (P + 4 * Q1) - 9 * (a + b) ^ 2) ^ 2 - 400 * (P * Q1) =
        (a - b) ^ 2 * (1440 + 81 * a ^ 2 + 81 * b ^ 2 + 1638 * a * b + 360 * a ^ 2 * b ^ 2) := by
      dsimp [P, Q1]
      ring
    have hfac : 0 ≤ 1440 + 81 * a ^ 2 + 81 * b ^ 2 + 1638 * a * b + 360 * a ^ 2 * b ^ 2 := by
      nlinarith only [mul_nonneg ha0 hb0, sq_nonneg a, sq_nonneg b, sq_nonneg (a * b)]
    nlinarith only [hid, mul_nonneg (sq_nonneg (a - b)) hfac]
  have hsq_lt : (4 * (P + 4 * Q1) - 9 * (a + b) ^ 2) ^ 2 < (20 * Real.sqrt (P * Q1)) ^ 2 :=
    pow_lt_pow_left₀ hcontra hR_nn two_ne_zero
  have h20 : (20 * Real.sqrt (P * Q1)) ^ 2 = 400 * (P * Q1) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hP_pos.le hQ1_nn)]
    ring
  linarith only [hsq_pos, hsq_lt, h20]

/- ### Part 8: Degree-5 polynomial map from the unit circle into the ellipse (`R > 2`) -/

private noncomputable def psiPoly (R : ℝ) : Polynomial ℂ :=
  let u : ℝ := 1 / R ^ 2
  let c : ℂ := ((R / (2 * (1 + 2 * u ^ 2 + 32 * u ^ 4)) : ℝ) : ℂ)
  Polynomial.C c *
    (Polynomial.C ((1 - 2 * u ^ 2 : ℝ) : ℂ) * Polynomial.X +
     Polynomial.C (u : ℂ) * Polynomial.X ^ 3 +
     Polynomial.C ((2 * u ^ 2 : ℝ) : ℂ) * Polynomial.X ^ 5)

private lemma psiPoly_eval_two_div {R : ℝ} (hR : 2 < R) :
    (psiPoly R).eval ((2 / R : ℝ) : ℂ) = 1 := by
  have hR0 : R ≠ 0 := by linarith
  have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0
  have hden : (1 + 2 * (1 / R ^ 2) ^ 2 + 32 * (1 / R ^ 2) ^ 4 : ℝ) ≠ 0 := by positivity
  have hden_c : ((1 + 2 * (1 / R ^ 2) ^ 2 + 32 * (1 / R ^ 2) ^ 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden
  simp only [psiPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  push_cast
  field_simp [hR_c]
  have hne : ((R : ℂ) ^ 4 * ((R : ℂ) ^ 4 + 2) + 32) ≠ 0 := by
    have : (0 : ℝ) < R ^ 4 * (R ^ 4 + 2) + 32 := by positivity
    exact_mod_cast this.ne'
  rw [div_eq_iff hne]
  ring

private lemma psiPoly_eval_neg_two_div {R : ℝ} (hR : 2 < R) :
    (psiPoly R).eval (-((2 / R : ℝ) : ℂ)) = -1 := by
  have hodd : ∀ z : ℂ, (psiPoly R).eval (-z) = -(psiPoly R).eval z := by
    intro z
    simp only [psiPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  rw [hodd, psiPoly_eval_two_div hR]

private lemma psiPoly_unit_circle_in_ellipse {R : ℝ} (hR : 2 < R)
    {w : ℂ} (hw : ‖w‖ = 1) :
    let b : ℝ := (R - 1 / R) / 2
    ((psiPoly R).eval w).re ^ 2 / (1 + b ^ 2) + ((psiPoly R).eval w).im ^ 2 / b ^ 2 ≤ 1 := by
  intro b
  have hR_pos : 0 < R := by linarith
  let u : ℝ := 1 / R ^ 2
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < 1 / 4 := by
    dsimp [u]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let M : ℝ := 1 + 2 * u ^ 2 + 32 * u ^ 4
  have hM_pos : 0 < M := by positivity
  let W : ℂ := ((1 - 2 * u ^ 2 : ℝ) : ℂ) * w + (u : ℂ) * w ^ 3 + ((2 * u ^ 2 : ℝ) : ℂ) * w ^ 5
  have heval : (psiPoly R).eval w = ((R / (2 * M) : ℝ) : ℂ) * W := by
    simp [psiPoly, W, u, M]
  have ha_eq : 1 + b ^ 2 = (R / 2) ^ 2 * (1 + u) ^ 2 := by
    dsimp [b, u]
    field_simp [hR_pos.ne']
    ring
  have hb_eq : b ^ 2 = (R / 2) ^ 2 * (1 - u) ^ 2 := by
    dsimp [b, u]
    field_simp [hR_pos.ne']
  have hre : ((psiPoly R).eval w).re = (R / (2 * M)) * W.re := by
    rw [heval, Complex.re_ofReal_mul]
  have him : ((psiPoly R).eval w).im = (R / (2 * M)) * W.im := by
    rw [heval, Complex.im_ofReal_mul]
  have h1u_pos : 0 < 1 - u := by linarith
  have h1pu_pos : 0 < 1 + u := by linarith
  have hgoal_red : (1 - u) ^ 2 * W.re ^ 2 + (1 + u) ^ 2 * W.im ^ 2 ≤ (1 - u ^ 2) ^ 2 * M ^ 2 := by
    have hW_norm_sq : W.re ^ 2 + W.im ^ 2 = ‖W‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hW_re_sq : W.re ^ 2 - W.im ^ 2 = (W ^ 2).re := by
      have : W ^ 2 = W * W := sq W
      rw [this, Complex.mul_re]
      ring
    have hcombine : (1 - u) ^ 2 * W.re ^ 2 + (1 + u) ^ 2 * W.im ^ 2 =
        (1 + u ^ 2) * (W.re ^ 2 + W.im ^ 2) - 2 * u * (W.re ^ 2 - W.im ^ 2) := by
      ring
    rw [hcombine, hW_norm_sq, hW_re_sq]
    have hw_star : star w * w = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hw]
      norm_num
    have hre_pow_le : ∀ k : ℕ, |(w ^ k).re| ≤ 1 := by
      intro k
      calc |(w ^ k).re| ≤ ‖w ^ k‖ := Complex.abs_re_le_norm _
        _ = ‖w‖ ^ k := norm_pow _ _
        _ = 1 := by rw [hw, one_pow]
    have hnormW_eq : (‖W‖ ^ 2 : ℝ) =
        (1 - 3 * u ^ 2 + 8 * u ^ 4) +
        (2 * u) * (w ^ 2).re +
        (4 * u ^ 2 - 8 * u ^ 4) * (w ^ 4).re := by
      have hW_c : (‖W‖ ^ 2 : ℂ) = star W * W := by
        rw [Complex.star_def, Complex.conj_mul']
      have hre_sym : ∀ k : ℕ, (w ^ k + star w ^ k) = ((2 * (w ^ k).re : ℝ) : ℂ) := by
        intro k
        have : star w ^ k = star (w ^ k) := (map_pow (starRingEnd ℂ) w k).symm
        rw [this, Complex.star_def, Complex.add_conj]
      have hstarW : star W =
          ((1 - 2 * u ^ 2 : ℝ) : ℂ) * star w + (u : ℂ) * star w ^ 3 +
          ((2 * u ^ 2 : ℝ) : ℂ) * star w ^ 5 := by
        dsimp [W]
        simp only [Complex.star_def, map_add, map_mul, map_pow, Complex.conj_ofReal]
      have hexp : star W * W =
          ((1 - 3 * u ^ 2 + 8 * u ^ 4 : ℝ) : ℂ) +
          (u : ℂ) * (w ^ 2 + star w ^ 2) +
          ((2 * u ^ 2 - 4 * u ^ 4 : ℝ) : ℂ) * (w ^ 4 + star w ^ 4) := by
        rw [hstarW]
        dsimp [W]
        set wb : ℂ := star w
        have h1 : wb * w = 1 := hw_star
        have h3 : wb ^ 3 * w ^ 3 = 1 := by
          calc wb ^ 3 * w ^ 3 = (wb * w) ^ 3 := by ring
            _ = 1 := by rw [h1, one_pow]
        have h5 : wb ^ 5 * w ^ 5 = 1 := by
          calc wb ^ 5 * w ^ 5 = (wb * w) ^ 5 := by ring
            _ = 1 := by rw [h1, one_pow]
        have h13 : wb * w ^ 3 = w ^ 2 := by
          calc wb * w ^ 3 = (wb * w) * w ^ 2 := by ring
            _ = w ^ 2 := by rw [h1, one_mul]
        have h31 : wb ^ 3 * w = wb ^ 2 := by
          calc wb ^ 3 * w = wb ^ 2 * (wb * w) := by ring
            _ = wb ^ 2 := by rw [h1, mul_one]
        have h15 : wb * w ^ 5 = w ^ 4 := by
          calc wb * w ^ 5 = (wb * w) * w ^ 4 := by ring
            _ = w ^ 4 := by rw [h1, one_mul]
        have h51 : wb ^ 5 * w = wb ^ 4 := by
          calc wb ^ 5 * w = wb ^ 4 * (wb * w) := by ring
            _ = wb ^ 4 := by rw [h1, mul_one]
        have h35 : wb ^ 3 * w ^ 5 = w ^ 2 := by
          calc wb ^ 3 * w ^ 5 = (wb ^ 3 * w ^ 3) * w ^ 2 := by ring
            _ = w ^ 2 := by rw [h3, one_mul]
        have h53 : wb ^ 5 * w ^ 3 = wb ^ 2 := by
          calc wb ^ 5 * w ^ 3 = wb ^ 2 * (wb ^ 3 * w ^ 3) := by ring
            _ = wb ^ 2 := by rw [h3, mul_one]
        change (((1 - 2 * u ^ 2 : ℝ) : ℂ) * wb + (u : ℂ) * wb ^ 3 +
            ((2 * u ^ 2 : ℝ) : ℂ) * wb ^ 5) *
            (((1 - 2 * u ^ 2 : ℝ) : ℂ) * w + (u : ℂ) * w ^ 3 +
            ((2 * u ^ 2 : ℝ) : ℂ) * w ^ 5) =
          ((1 - 3 * u ^ 2 + 8 * u ^ 4 : ℝ) : ℂ) +
          (u : ℂ) * (w ^ 2 + wb ^ 2) +
          ((2 * u ^ 2 - 4 * u ^ 4 : ℝ) : ℂ) * (w ^ 4 + wb ^ 4)
        push_cast
        linear_combination
          (1 - 2 * (u : ℂ) ^ 2) ^ 2 * h1 +
          (u : ℂ) ^ 2 * h3 +
          4 * (u : ℂ) ^ 4 * h5 +
          (1 - 2 * (u : ℂ) ^ 2) * (u : ℂ) * h13 +
          (1 - 2 * (u : ℂ) ^ 2) * (u : ℂ) * h31 +
          2 * (1 - 2 * (u : ℂ) ^ 2) * (u : ℂ) ^ 2 * h15 +
          2 * (1 - 2 * (u : ℂ) ^ 2) * (u : ℂ) ^ 2 * h51 +
          2 * (u : ℂ) ^ 3 * h35 +
          2 * (u : ℂ) ^ 3 * h53
      rw [hre_sym 2, hre_sym 4] at hexp
      have hfinal : (‖W‖ ^ 2 : ℂ) =
          (((1 - 3 * u ^ 2 + 8 * u ^ 4) + (2 * u) * (w ^ 2).re +
            (4 * u ^ 2 - 8 * u ^ 4) * (w ^ 4).re : ℝ) : ℂ) := by
        rw [hW_c, hexp]
        push_cast
        ring
      exact_mod_cast hfinal
    have hW2_re : (W ^ 2).re =
        (1 - 4 * u ^ 2 + 4 * u ^ 4) * (w ^ 2).re +
        (2 * u - 4 * u ^ 3) * (w ^ 4).re +
        (5 * u ^ 2 - 8 * u ^ 4) * (w ^ 6).re +
        (4 * u ^ 3) * (w ^ 8).re +
        (4 * u ^ 4) * (w ^ 10).re := by
      have hW2 : W ^ 2 =
          ((1 - 4 * u ^ 2 + 4 * u ^ 4 : ℝ) : ℂ) * w ^ 2 +
          ((2 * u - 4 * u ^ 3 : ℝ) : ℂ) * w ^ 4 +
          ((5 * u ^ 2 - 8 * u ^ 4 : ℝ) : ℂ) * w ^ 6 +
          ((4 * u ^ 3 : ℝ) : ℂ) * w ^ 8 +
          ((4 * u ^ 4 : ℝ) : ℂ) * w ^ 10 := by
        dsimp [W]
        push_cast
        ring
      rw [hW2]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
    rw [hnormW_eq, hW2_re]
    have hexpand :
        (1 + u ^ 2) * ((1 - 3 * u ^ 2 + 8 * u ^ 4) + (2 * u) * (w ^ 2).re +
          (4 * u ^ 2 - 8 * u ^ 4) * (w ^ 4).re) -
        2 * u * ((1 - 4 * u ^ 2 + 4 * u ^ 4) * (w ^ 2).re +
          (2 * u - 4 * u ^ 3) * (w ^ 4).re +
          (5 * u ^ 2 - 8 * u ^ 4) * (w ^ 6).re +
          (4 * u ^ 3) * (w ^ 8).re +
          (4 * u ^ 4) * (w ^ 10).re) =
        (1 - u ^ 2) ^ 2 + (4 * u ^ 4 + 8 * u ^ 6) +
        (10 * u ^ 3 - 8 * u ^ 5) * (w ^ 2).re +
        (4 * u ^ 4 - 8 * u ^ 6) * (w ^ 4).re +
        (-(10 * u ^ 3 - 16 * u ^ 5)) * (w ^ 6).re +
        (-(8 * u ^ 4)) * (w ^ 8).re +
        (-(8 * u ^ 5)) * (w ^ 10).re := by
      ring
    rw [hexpand]
    have hu2_lt : u ^ 2 < 1 / 16 := by nlinarith only [hu_pos, hu_lt]
    have hc2 : (10 * u ^ 3 - 8 * u ^ 5) * (w ^ 2).re ≤ 10 * u ^ 3 - 8 * u ^ 5 := by
      have hpos : 0 ≤ 10 * u ^ 3 - 8 * u ^ 5 := by
        have : 10 * u ^ 3 - 8 * u ^ 5 = u ^ 3 * (10 - 8 * u ^ 2) := by ring
        rw [this]; exact mul_nonneg (pow_nonneg hu_pos.le 3) (by linarith only [hu2_lt])
      have hle : (w ^ 2).re ≤ 1 := (abs_le.mp (hre_pow_le 2)).2
      simpa [mul_one] using mul_le_mul_of_nonneg_left hle hpos
    have hc4 : (4 * u ^ 4 - 8 * u ^ 6) * (w ^ 4).re ≤ 4 * u ^ 4 - 8 * u ^ 6 := by
      have hpos : 0 ≤ 4 * u ^ 4 - 8 * u ^ 6 := by
        have : 4 * u ^ 4 - 8 * u ^ 6 = u ^ 4 * (4 - 8 * u ^ 2) := by ring
        rw [this]; exact mul_nonneg (pow_nonneg hu_pos.le 4) (by linarith only [hu2_lt])
      have hle : (w ^ 4).re ≤ 1 := (abs_le.mp (hre_pow_le 4)).2
      simpa [mul_one] using mul_le_mul_of_nonneg_left hle hpos
    have hc6 : (-(10 * u ^ 3 - 16 * u ^ 5)) * (w ^ 6).re ≤ 10 * u ^ 3 - 16 * u ^ 5 := by
      have hpos : 0 ≤ 10 * u ^ 3 - 16 * u ^ 5 := by
        have : 10 * u ^ 3 - 16 * u ^ 5 = u ^ 3 * (10 - 16 * u ^ 2) := by ring
        rw [this]; exact mul_nonneg (pow_nonneg hu_pos.le 3) (by linarith only [hu2_lt])
      have hge : -1 ≤ (w ^ 6).re := (abs_le.mp (hre_pow_le 6)).1
      have := mul_le_mul_of_nonneg_left (show -(w ^ 6).re ≤ 1 by linarith only [hge]) hpos
      linarith only [this]
    have hc8 : (-(8 * u ^ 4)) * (w ^ 8).re ≤ 8 * u ^ 4 := by
      have hpos : 0 ≤ 8 * u ^ 4 := by positivity
      have hge : -1 ≤ (w ^ 8).re := (abs_le.mp (hre_pow_le 8)).1
      have := mul_le_mul_of_nonneg_left (show -(w ^ 8).re ≤ 1 by linarith only [hge]) hpos
      linarith only [this]
    have hc10 : (-(8 * u ^ 5)) * (w ^ 10).re ≤ 8 * u ^ 5 := by
      have hpos : 0 ≤ 8 * u ^ 5 := by positivity
      have hge : -1 ≤ (w ^ 10).re := (abs_le.mp (hre_pow_le 10)).1
      have := mul_le_mul_of_nonneg_left (show -(w ^ 10).re ≤ 1 by linarith only [hge]) hpos
      linarith only [this]
    have htri : (1 - u ^ 2) ^ 2 + (4 * u ^ 4 + 8 * u ^ 6) +
        (10 * u ^ 3 - 8 * u ^ 5) * (w ^ 2).re +
        (4 * u ^ 4 - 8 * u ^ 6) * (w ^ 4).re +
        (-(10 * u ^ 3 - 16 * u ^ 5)) * (w ^ 6).re +
        (-(8 * u ^ 4)) * (w ^ 8).re +
        (-(8 * u ^ 5)) * (w ^ 10).re ≤
        (1 - u ^ 2) ^ 2 + 20 * u ^ 3 + 16 * u ^ 4 := by
      have hu5 : 0 ≤ 16 * u ^ 5 := by positivity
      linarith
    have hpoly : (1 - u ^ 2) ^ 2 + 20 * u ^ 3 + 16 * u ^ 4 ≤ (1 - u ^ 2) ^ 2 * M ^ 2 := by
      dsimp [M]
      have h1 : (1 - u ^ 2) ^ 2 * (1 + 2 * u ^ 2 + 32 * u ^ 4) ^ 2 -
          ((1 - u ^ 2) ^ 2 + 20 * u ^ 3 + 16 * u ^ 4) =
          u ^ 2 * ((2 - 5 * u) ^ 2 + 18 * u ^ 2) +
          u ^ 4 * (1 - 4 * u ^ 2) +
          u ^ 8 * (836 - 1920 * u ^ 2) +
          1024 * u ^ 12 := by
        ring
      have h2 : 0 ≤ 1 - 4 * u ^ 2 := by linarith only [hu2_lt]
      have h3 : 0 ≤ 836 - 1920 * u ^ 2 := by linarith only [hu2_lt]
      have h4 : 0 ≤ u ^ 2 * ((2 - 5 * u) ^ 2 + 18 * u ^ 2) := by positivity
      have h5 : 0 ≤ u ^ 4 * (1 - 4 * u ^ 2) := mul_nonneg (pow_nonneg hu_pos.le 4) h2
      have h6 : 0 ≤ u ^ 8 * (836 - 1920 * u ^ 2) := mul_nonneg (pow_nonneg hu_pos.le 8) h3
      have h7 : 0 ≤ 1024 * u ^ 12 := by positivity
      linarith only [h1, h4, h5, h6, h7]
    linarith only [htri, hpoly]
  rw [hre, him, ha_eq, hb_eq]
  have h1u2_pos : 0 < 1 - u ^ 2 := by nlinarith only [hu_pos, hu_lt]
  have hden_pos : 0 < (1 - u ^ 2) ^ 2 * M ^ 2 :=
    mul_pos (pow_pos h1u2_pos 2) (pow_pos hM_pos 2)
  have hlhs : ((R / (2 * M)) * W.re) ^ 2 / ((R / 2) ^ 2 * (1 + u) ^ 2) +
      ((R / (2 * M)) * W.im) ^ 2 / ((R / 2) ^ 2 * (1 - u) ^ 2) =
      ((1 - u) ^ 2 * W.re ^ 2 + (1 + u) ^ 2 * W.im ^ 2) / ((1 - u ^ 2) ^ 2 * M ^ 2) := by
    field_simp [hR_pos.ne', hM_pos.ne', h1u_pos.ne', h1pu_pos.ne', h1u2_pos.ne']
    ring
  rw [hlhs, div_le_one hden_pos]
  exact hgoal_red

/- ### Part 9: Main theorem for normalized upper-triangular 2 x 2 matrices -/

private lemma crouzeix_triMat_normalized (l1 l2 : ℂ) {t : ℝ} (ht : 0 ≤ t)
    (p : Polynomial ℂ)
    (hp : ∀ z ∈ numericalRange (triMat l1 l2 (t : ℂ)), ‖p.eval z‖ ≤ 1) :
    ‖Polynomial.aeval (triMat l1 l2 (t : ℂ)) p‖ ≤ 2 := by
  have hdiag0 : l1 ∈ numericalRange (triMat l1 l2 (t : ℂ)) := by
    refine ⟨mkVec2 1 0, norm_mkVec2_eq_one (by simp), ?_⟩
    rw [inner_vec2, toEuclideanCLM_apply, toEuclideanCLM_apply]
    simp [mkVec2_apply_0, mkVec2_apply_1, triMat]
  have hdiag1 : l2 ∈ numericalRange (triMat l1 l2 (t : ℂ)) := by
    refine ⟨mkVec2 0 1, norm_mkVec2_eq_one (by simp), ?_⟩
    rw [inner_vec2, toEuclideanCLM_apply, toEuclideanCLM_apply]
    simp [mkVec2_apply_0, mkVec2_apply_1, triMat]
  have hα1 : ‖p.eval l1‖ ≤ 1 := hp l1 hdiag0
  have hβ1 : ‖p.eval l2‖ ≤ 1 := hp l2 hdiag1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · by_cases heq : l1 = l2
    · subst heq
      rw [aeval_triMat_same]
      simpa using norm_triMat_diag_le hα1 hα1
    · rw [aeval_triMat_diff _ _ _ heq]
      simpa using norm_triMat_diag_le hα1 hβ1
  · by_cases heq : l1 = l2
    · subst heq
      rw [aeval_triMat_same]
      let q : Polynomial ℂ := p.comp (Polynomial.C ((t / 2 : ℝ) : ℂ) * Polynomial.X + Polynomial.C l1)
      have hq_bound : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖q.eval w‖ ≤ 1 := by
        intro w hw
        have hmem := disk_subset_numericalRange_jordan l1 ht_pos hw
        simpa [q, Polynomial.eval_comp, add_comm] using hp _ hmem
      have hq0 : q.eval 0 = p.eval l1 := by
        simp [q, Polynomial.eval_comp]
      have hq'0 : q.derivative.eval 0 = ((t / 2 : ℝ) : ℂ) * p.derivative.eval l1 := by
        have hd : q.derivative =
            (p.derivative.comp (Polynomial.C ((t / 2 : ℝ) : ℂ) * Polynomial.X + Polynomial.C l1)) *
            Polynomial.C ((t / 2 : ℝ) : ℂ) := by
          dsimp [q]
          rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C,
            add_zero, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X, mul_one, mul_comm]
        rw [hd]
        simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_add]
        ring
      have hsp := schwarz_deriv_bound q hq_bound
      rw [hq0, hq'0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hsp
      apply norm_triMat_le_two hα1 hα1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have h1 : t * ‖p.derivative.eval l1‖ ≤ 2 * (1 - ‖p.eval l1‖ ^ 2) := by linarith
      have h2 : 4 * (t * ‖p.derivative.eval l1‖) ^ 2 ≤ 16 * (1 - ‖p.eval l1‖ ^ 2) ^ 2 := by
        have hnn : 0 ≤ t * ‖p.derivative.eval l1‖ := by positivity
        nlinarith [pow_le_pow_left₀ hnn h1 2]
      have h3 : 16 * (1 - ‖p.eval l1‖ ^ 2) ^ 2 ≤ (4 - ‖p.eval l1‖ ^ 2) * (4 - ‖p.eval l1‖ ^ 2) := by
        have ha2 : ‖p.eval l1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p.eval l1), hα1]
        have hid : (4 - ‖p.eval l1‖ ^ 2) * (4 - ‖p.eval l1‖ ^ 2) - 16 * (1 - ‖p.eval l1‖ ^ 2) ^ 2 =
            3 * ‖p.eval l1‖ ^ 2 * (8 - 5 * ‖p.eval l1‖ ^ 2) := by ring
        nlinarith [sq_nonneg ‖p.eval l1‖]
      linarith
    · rw [aeval_triMat_diff _ _ _ heq]
      apply norm_triMat_le_two hα1 hβ1
      let δ : ℂ := (l1 - l2) / 2
      have hδ_ne : δ ≠ 0 := div_ne_zero (sub_ne_zero.mpr heq) two_ne_zero
      have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ_ne
      let t' : ℝ := t / ‖δ‖
      have ht'_pos : 0 < t' := div_pos ht_pos hδ_pos
      have hγ_norm : ‖(t : ℂ) * ((p.eval l1 - p.eval l2) / (l1 - l2))‖ =
          (t' / 2) * ‖p.eval l1 - p.eval l2‖ := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have h2δ : ‖l1 - l2‖ = 2 * ‖δ‖ := by
          have : l1 - l2 = 2 * δ := by dsimp [δ]; ring
          rw [this, norm_mul]
          norm_num
        rw [h2δ]
        dsimp [t']
        field_simp [hδ_pos.ne']
      rw [hγ_norm]
      have hgoal : t' ^ 2 * ‖p.eval l1 - p.eval l2‖ ^ 2 ≤
          (4 - ‖p.eval l1‖ ^ 2) * (4 - ‖p.eval l2‖ ^ 2) := by
        by_cases ht'_le : t' ≤ 3 / 2
        · have htri : ‖p.eval l1 - p.eval l2‖ ^ 2 ≤ (‖p.eval l1‖ + ‖p.eval l2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
          have halg := algebraic_small_t ht'_pos.le ht'_le (norm_nonneg _) hα1 (norm_nonneg _) hβ1
          nlinarith [sq_nonneg t']
        · push_neg at ht'_le
          let q : Polynomial ℂ :=
            p.comp (Polynomial.C δ * Polynomial.X + Polynomial.C ((l1 + l2) / 2))
          have hq1 : q.eval 1 = p.eval l1 := by
            simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, mul_one, δ]
            congr 1
            ring
          have hqm1 : q.eval (-1) = p.eval l2 := by
            simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, mul_neg_one, δ]
            congr 1
            ring
          let b : ℝ := t' / 2
          have hb_eq : b = t / ‖l1 - l2‖ := by
            dsimp [b, t', δ]
            rw [norm_div]
            norm_num
            field_simp [norm_pos_iff.mpr (sub_ne_zero.mpr heq) |>.ne']
          let R : ℝ := Real.sqrt (1 + b ^ 2) + b
          have hR_gt2 : 2 < R := by
            have hb_gt : 3 / 4 < b := by dsimp [b]; linarith
            have hsq : (5 / 4 : ℝ) < Real.sqrt (1 + b ^ 2) := by
              rw [Real.lt_sqrt (by norm_num)]
              nlinarith
            linarith
          have hR_pos : 0 < R := by linarith
          have hR_diff : R - 1 / R = t' := by
            have hsq : Real.sqrt (1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
            have hprod : (Real.sqrt (1 + b ^ 2) + b) * (Real.sqrt (1 + b ^ 2) - b) = 1 := by
              nlinarith
            have hinv : 1 / R = Real.sqrt (1 + b ^ 2) - b := by
              rw [div_eq_iff hR_pos.ne']
              simpa [R, mul_comm] using hprod.symm
            rw [hinv]
            dsimp [R, b]
            ring
          let r : ℝ := 2 / R
          have hr0 : 0 < r := by positivity
          have hr1 : r < 1 := by
            dsimp [r]
            rw [div_lt_one hR_pos]
            exact hR_gt2
          let h : Polynomial ℂ := q.comp (psiPoly R)
          have hh_circle : ∀ w : ℂ, ‖w‖ = 1 → ‖h.eval w‖ ≤ 1 := by
            intro w hw
            have hell := psiPoly_unit_circle_in_ellipse hR_gt2 hw
            have hbb : (R - 1 / R) / 2 = t / ‖l1 - l2‖ := by
              rw [hR_diff, ← hb_eq]
            rw [hbb] at hell
            have hmem := ellipse_subset_numericalRange_diff l1 l2 heq ht_pos hell
            have hval : h.eval w = p.eval ((l1 + l2) / 2 + δ * (psiPoly R).eval w) := by
              simp only [h, q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_X]
              congr 1
              ring
            rw [hval]
            exact hp _ hmem
          have hh_disk : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖h.eval w‖ ≤ 1 := by
            intro w hw
            have hdiff : DiffContOnCl ℂ (fun z => h.eval z) (Metric.ball (0 : ℂ) 1) :=
              h.differentiable.diffContOnCl
            have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖h.eval z‖ ≤ 1 := by
              intro z hz
              rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hz
              exact hh_circle z hz
            have hmem : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
              rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
              exact hw
            exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
              hdiff hfront hmem
          have hhr : h.eval (r : ℂ) = p.eval l1 := by
            simp only [h, Polynomial.eval_comp, r, psiPoly_eval_two_div hR_gt2, hq1]
          have hhnr : h.eval (-(r : ℂ)) = p.eval l2 := by
            simp only [h, Polynomial.eval_comp, r, psiPoly_eval_neg_two_div hR_gt2, hqm1]
          have hfor_c : ∀ c : ℝ, 0 < c → c < 1 →
              (4 - r ^ 2) ^ 2 * (c ^ 2 * ‖p.eval l1 - p.eval l2‖ ^ 2) ≤
              4 * r ^ 2 * (4 - c ^ 2 * ‖p.eval l1‖ ^ 2) * (4 - c ^ 2 * ‖p.eval l2‖ ^ 2) := by
            intro c hc0 hc1
            have hsp := schwarz_pick_symm h hh_disk hr0 hr1 hc0 hc1
            rw [hhr, hhnr] at hsp
            have hαc : ‖(c : ℂ) * p.eval l1‖ ≤ 1 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
              nlinarith
            have hβc : ‖(c : ℂ) * p.eval l2‖ ≤ 1 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
              nlinarith
            have hbr := algebraic_schwarz_pick_bridge hr0 hr1 hαc hβc hsp
            have hdiff_c : ‖(c : ℂ) * p.eval l1 - (c : ℂ) * p.eval l2‖ ^ 2 =
                c ^ 2 * ‖p.eval l1 - p.eval l2‖ ^ 2 := by
              rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le, mul_pow]
            have hα_c2 : ‖(c : ℂ) * p.eval l1‖ ^ 2 = c ^ 2 * ‖p.eval l1‖ ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le, mul_pow]
            have hβ_c2 : ‖(c : ℂ) * p.eval l2‖ ^ 2 = c ^ 2 * ‖p.eval l2‖ ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le, mul_pow]
            rw [hdiff_c, hα_c2, hβ_c2] at hbr
            exact hbr
          have hbridge_lim : (4 - r ^ 2) ^ 2 * ‖p.eval l1 - p.eval l2‖ ^ 2 ≤
              4 * r ^ 2 * (4 - ‖p.eval l1‖ ^ 2) * (4 - ‖p.eval l2‖ ^ 2) := by
            have htend : Filter.Tendsto (fun n : ℕ =>
                4 * r ^ 2 * (4 - (1 - 1 / ((n : ℝ) + 2)) ^ 2 * ‖p.eval l1‖ ^ 2) *
                  (4 - (1 - 1 / ((n : ℝ) + 2)) ^ 2 * ‖p.eval l2‖ ^ 2) -
                (4 - r ^ 2) ^ 2 * ((1 - 1 / ((n : ℝ) + 2)) ^ 2 * ‖p.eval l1 - p.eval l2‖ ^ 2))
                Filter.atTop
                (nhds (4 * r ^ 2 * (4 - ‖p.eval l1‖ ^ 2) * (4 - ‖p.eval l2‖ ^ 2) -
                  (4 - r ^ 2) ^ 2 * ‖p.eval l1 - p.eval l2‖ ^ 2)) := by
              have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
                have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
                exact this.congr fun n => by simp [Nat.cast_add]
              have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
                simpa using tendsto_const_nhds.sub h0
              have h2 := (((tendsto_const_nhds (x := 4 * r ^ 2)).mul
                ((tendsto_const_nhds (x := (4 : ℝ))).sub
                  ((h1.pow 2).mul (tendsto_const_nhds (x := ‖p.eval l1‖ ^ 2))))).mul
                ((tendsto_const_nhds (x := (4 : ℝ))).sub
                  ((h1.pow 2).mul (tendsto_const_nhds (x := ‖p.eval l2‖ ^ 2))))).sub
                ((tendsto_const_nhds (x := (4 - r ^ 2) ^ 2)).mul
                  ((h1.pow 2).mul (tendsto_const_nhds (x := ‖p.eval l1 - p.eval l2‖ ^ 2))))
              simpa using h2
            have hge : 0 ≤ 4 * r ^ 2 * (4 - ‖p.eval l1‖ ^ 2) * (4 - ‖p.eval l2‖ ^ 2) -
                (4 - r ^ 2) ^ 2 * ‖p.eval l1 - p.eval l2‖ ^ 2 := by
              refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
              have hc0 : 0 < (1 : ℝ) - 1 / ((n : ℝ) + 2) := by
                have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
                  rw [div_lt_one (by positivity)]
                  linarith
                linarith
              have hc1 : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := by
                have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
                linarith
              linarith [hfor_c _ hc0 hc1]
            linarith
          have hratio : (4 - r ^ 2) ^ 2 = 4 * r ^ 2 * t' ^ 2 := by
            rw [← hR_diff]
            dsimp [r]
            field_simp [hR_pos.ne']
            ring
          rw [hratio] at hbridge_lim
          have h4r2 : 0 < 4 * r ^ 2 := by positivity
          nlinarith
      linarith

end Crouzeix2x2

theorem OMA.solution : OMA.R_wpc_crouzeix_conjecture_R1.H1 := by
  intro A p hp_deg hbdd
  obtain ⟨U, l1, l2, t, ht, hU, hU', hT⟩ := Crouzeix2x2.exists_schur_form A
  have hW : numericalRange (Crouzeix2x2.triMat l1 l2 (t : ℂ)) = numericalRange A := by
    rw [← hT, Crouzeix2x2.numericalRange_unitary_conj A U hU hU']
  have hnorm : ‖Polynomial.aeval (Crouzeix2x2.triMat l1 l2 (t : ℂ)) p‖ = ‖Polynomial.aeval A p‖ := by
    rw [← hT, Crouzeix2x2.aeval_unitary_conj A U hU hU' p,
      Crouzeix2x2.norm_unitary_conj _ U hU hU']
  rw [← hnorm, ← hW]
  rw [← hW] at hbdd
  let S : ℝ := sSup ((fun z : ℂ => ‖p.eval z‖) '' numericalRange (Crouzeix2x2.triMat l1 l2 (t : ℂ)))
  have hdiag0 : l1 ∈ numericalRange (Crouzeix2x2.triMat l1 l2 (t : ℂ)) := by
    refine ⟨Crouzeix2x2.mkVec2 1 0, Crouzeix2x2.norm_mkVec2_eq_one (by simp), ?_⟩
    rw [Crouzeix2x2.inner_vec2, Crouzeix2x2.toEuclideanCLM_apply, Crouzeix2x2.toEuclideanCLM_apply]
    simp [Crouzeix2x2.mkVec2_apply_0, Crouzeix2x2.mkVec2_apply_1, Crouzeix2x2.triMat]
  have hS_nn : 0 ≤ S :=
    le_trans (norm_nonneg (p.eval l1)) (le_csSup hbdd ⟨l1, hdiag0, rfl⟩)
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hp_zero : ∀ z ∈ numericalRange (Crouzeix2x2.triMat l1 l2 (t : ℂ)), p.eval z = 0 := by
      intro z hz
      have hle : ‖p.eval z‖ ≤ 0 := by
        rw [hS0]
        exact le_csSup hbdd ⟨z, hz, rfl⟩
      exact norm_le_zero_iff.mp hle
    have hdiag1 : l2 ∈ numericalRange (Crouzeix2x2.triMat l1 l2 (t : ℂ)) := by
      refine ⟨Crouzeix2x2.mkVec2 0 1, Crouzeix2x2.norm_mkVec2_eq_one (by simp), ?_⟩
      rw [Crouzeix2x2.inner_vec2, Crouzeix2x2.toEuclideanCLM_apply, Crouzeix2x2.toEuclideanCLM_apply]
      simp [Crouzeix2x2.mkVec2_apply_0, Crouzeix2x2.mkVec2_apply_1, Crouzeix2x2.triMat]
    have h1 : p.eval l1 = 0 := hp_zero l1 hdiag0
    have h2 : p.eval l2 = 0 := hp_zero l2 hdiag1
    have hzero_mat : Polynomial.aeval (Crouzeix2x2.triMat l1 l2 (t : ℂ)) p = 0 := by
      by_cases heq : l1 = l2
      · subst heq
        rw [Crouzeix2x2.aeval_triMat_same, h1]
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [Crouzeix2x2.triMat]
        · have hp_eq0 : p = 0 := by
            by_contra hpne
            have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
            have hsub : (fun r : ℝ => l1 + ((t / 2 : ℝ) : ℂ) * (r : ℂ)) '' Set.Icc (0 : ℝ) 1 ⊆
                (p.roots.toFinset : Set ℂ) := by
              rintro _ ⟨r, hr, rfl⟩
              rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpne,
                Polynomial.IsRoot]
              apply hp_zero
              apply Crouzeix2x2.disk_subset_numericalRange_jordan l1 ht_pos
              rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
              exact hr.2
            have hinj : Function.Injective (fun r : ℝ => l1 + ((t / 2 : ℝ) : ℂ) * (r : ℂ)) := by
              intro r1 r2 h
              have ht2 : ((t / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
              have : (r1 : ℂ) = (r2 : ℂ) := mul_left_cancel₀ ht2 (add_left_cancel h)
              exact_mod_cast this
            exact (hinf.image hinj.injOn).mono hsub (Finset.finite_toSet _)
          simp [hp_eq0]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Crouzeix2x2.triMat]
      · rw [Crouzeix2x2.aeval_triMat_diff _ _ _ heq, h1, h2]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Crouzeix2x2.triMat]
    rw [hzero_mat, norm_zero]
    change 0 ≤ 2 * S
    linarith
  · let q : Polynomial ℂ := Polynomial.C ((S⁻¹ : ℝ) : ℂ) * p
    have hq_bound : ∀ z ∈ numericalRange (Crouzeix2x2.triMat l1 l2 (t : ℂ)), ‖q.eval z‖ ≤ 1 := by
      intro z hz
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
      have hle : ‖p.eval z‖ ≤ S := le_csSup hbdd ⟨z, hz, rfl⟩
      calc S⁻¹ * ‖p.eval z‖ ≤ S⁻¹ * S := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hS_pos.le)
        _ = 1 := inv_mul_cancel₀ hS_pos.ne'
    have hq_norm := Crouzeix2x2.crouzeix_triMat_normalized l1 l2 ht q hq_bound
    have hqa : Polynomial.aeval (Crouzeix2x2.triMat l1 l2 (t : ℂ)) q =
        ((S⁻¹ : ℝ) : ℂ) • Polynomial.aeval (Crouzeix2x2.triMat l1 l2 (t : ℂ)) p := by
      simp [q, Algebra.algebraMap_eq_smul_one]
    rw [hqa, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)] at hq_norm
    have := mul_le_mul_of_nonneg_left hq_norm hS_pos.le
    calc ‖Polynomial.aeval (Crouzeix2x2.triMat l1 l2 (t : ℂ)) p‖
        = S * (S⁻¹ * ‖Polynomial.aeval (Crouzeix2x2.triMat l1 l2 (t : ℂ)) p‖) := by
            field_simp [hS_pos.ne']
      _ ≤ S * 2 := this
      _ = 2 * S := mul_comm S 2
