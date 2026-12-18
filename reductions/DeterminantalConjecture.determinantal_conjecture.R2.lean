import FormalConjectures.Wikipedia.DeterminantalConjecture

/-!
A Cayley chart turns a separating direction for the determinant polygon into strict
polynomial inequalities. Gaussian rational parameters suffice because a strict
violation persists on a neighborhood. Both spectra and the chart may vary together.
The chart coverage H1 is proved below. The remaining arithmetic inequality H2 is
equivalent to the full conjecture.
-/

open Matrix
open scoped BigOperators ComplexOrder

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R2

/-- A scalar phase lets a single Cayley chart cover all relative eigenbases. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (U : unitary (Matrix n n ℂ)),
    ∃ (z : ℂ) (X : Matrix n n ℂ), z * star z = 1 ∧
      let K := X - star X
      (1 + K).det ≠ 0 ∧ (1 - K) = z • ((1 + K) * U.val)

/-- For each Gaussian rational chart, spectra, and direction, one permutation
attains at least the projected determinant. No matrix inverse occurs in this test. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n]
    (x : Matrix n n (ℚ × ℚ)) (a b : n → ℚ × ℚ) (t : ℚ × ℚ),
    let c (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩
    let X : Matrix n n ℂ := fun i j => c (x i j)
    let K := X - star X
    let D := 1 + K
    let B := 1 - K
    ∃ σ : Equiv.Perm n,
      (c t * (D * diagonal (fun i => c (a i)) * star D +
        B * diagonal (fun i => c (b i)) * star B).det).re ≤
      (c t * (D.det * (star D).det) * ∏ i, (c (a i) + c (b (σ i)))).re

theorem gaussian_dense : DenseRange (fun q : ℚ × ℚ => (⟨q.1, q.2⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.toHomeomorph.surjective.denseRange.comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous

private theorem complex_test (h : H2) {n : Type} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (a b : n → ℂ) (t : ℂ) :
    let K := X - star X
    let D := 1 + K
    let B := 1 - K
    ∃ σ : Equiv.Perm n,
      (t * (D * diagonal a * star D + B * diagonal b * star B).det).re ≤
        (t * (D.det * (star D).det) * ∏ i, (a i + b (σ i))).re := by
  classical
  let P := Matrix n n ℂ × (n → ℂ) × (n → ℂ) × ℂ
  let K (p : P) := p.1 - star p.1
  let D (p : P) := 1 + K p
  let B (p : P) := 1 - K p
  let lhs (p : P) := (p.2.2.2 * (D p * diagonal p.2.1 * star (D p) +
    B p * diagonal p.2.2.1 * star (B p)).det).re
  let rhs (σ : Equiv.Perm n) (p : P) := (p.2.2.2 * ((D p).det * (star (D p)).det) *
    ∏ i, (p.2.1 i + p.2.2.1 (σ i))).re
  have hD : Continuous D := by dsimp [D, K, P]; fun_prop
  have hB : Continuous B := by dsimp [B, K, P]; fun_prop
  have hl : Continuous lhs := by dsimp only [lhs]; fun_prop
  have hr (σ) : Continuous (rhs σ) := by dsimp only [rhs]; fun_prop
  have closed : IsClosed {p : P | ∃ σ, lhs p ≤ rhs σ p} := by
    rw [show {p : P | ∃ σ, lhs p ≤ rhs σ p} = ⋃ σ, {p | lhs p ≤ rhs σ p} by ext; simp]
    exact isClosed_iUnion_of_finite fun σ => isClosed_le hl (hr σ)
  have vectors := DenseRange.piMap (fun _ : n => gaussian_dense)
  have matrices := DenseRange.piMap (fun _ : n => vectors)
  exact isClosed_property (matrices.prodMap (vectors.prodMap (vectors.prodMap gaussian_dense)))
    closed (fun q => h n q.1 q.2.1 q.2.2.1 q.2.2.2) (X, a, b, t)

-- The relative-unitary identity follows the argument of @desenyon in reduction R1.
private theorem det_unitary_conj {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    (U.val * M * star U.val).det = M.det := by
  have h := congrArg Matrix.det (Unitary.coe_mul_star_self U)
  simp only [Matrix.det_mul, Matrix.det_one] at h ⊢
  linear_combination M.det * h

private theorem relative_det {n : Type} [Fintype n] [DecidableEq n]
    (a b : n → ℂ) (U V : unitary (Matrix n n ℂ)) :
    (U.val * diagonal a * star U.val + V.val * diagonal b * star V.val).det =
      (diagonal a + (star U * V).val * diagonal b * star (star U * V).val).det := by
  rw [← det_unitary_conj U (diagonal a + _)]
  congr 1
  have hu : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, mul_add, add_mul,
    mul_assoc, hu, mul_one]
  rw [← mul_assoc U.val (star U.val), hu, one_mul]

-- The support evaluation and separation argument follow @1tomaszmiller's R1.H2.R1.
private theorem real_linear_complex (f : ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    f z = ((⟨f 1, -f Complex.I⟩ : ℂ) * z).re := by
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp
  calc
    f z = f (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg f hz.symm
    _ = _ := by
      rw [map_add, map_smul, map_smul]
      simp [Complex.mul_re, smul_eq_mul]; ring

/-- Multiplying a unitary by a phase preserves its diagonal conjugations and
moves its spectrum away from the missing point of the Cayley chart. -/
theorem phase_chart : H1 := by
  classical
  intro n _ _ U
  have : Nontrivial Circle := ⟨1, -1, fun h => by
    have e := congrArg (fun t : Circle => (t : ℂ)) h
    norm_num at e⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  have finite_bad : ((fun t : Circle => (t : ℂ)) ⁻¹' spectrum ℂ (-U.val)).Finite :=
    (-U.val).finite_spectrum.preimage Circle.coe_injective.injOn
  obtain ⟨s, hs⟩ := finite_bad.exists_notMem
  have hunit := spectrum.notMem_iff.mp (show (s : ℂ) ∉ spectrum ℂ (-U.val) from hs)
  let z := (s : ℂ)⁻¹
  let Q := z • U.val
  let A := 1 + Q
  have hz : z * star z = 1 := by
    change (↑(s⁻¹) : ℂ) * (starRingEnd ℂ) (↑(s⁻¹) : ℂ) = 1
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hQ : Q * star Q = 1 := by
    simp only [Q, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (star z) z, hz, one_smul]
    exact Unitary.coe_mul_star_self U
  have hAeq : A = z • (algebraMap ℂ (Matrix n n ℂ) (s : ℂ) - -U.val) := by
    simp [A, Q, z, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
  have hA : IsUnit A.det := by
    rw [hAeq, det_smul]
    exact ((inv_ne_zero (Circle.coe_ne_zero s)).isUnit.pow _).mul
      ((isUnit_iff_isUnit_det _).mp hunit)
  let X := A⁻¹
  have hAX : A * X = 1 := mul_nonsing_inv _ hA
  have hXA : X * A = 1 := nonsing_inv_mul _ hA
  have hQstar : Q * star A = A := by simp [A, mul_add, hQ, add_comm]
  have hstar : star X = X * Q := by
    calc
      star X = (X * A) * star X := by rw [hXA, one_mul]
      _ = X * (Q * (star A * star X)) := by rw [← mul_assoc Q, hQstar, mul_assoc]
      _ = X * Q := by rw [← star_mul, hXA, star_one, mul_one]
  have hsum : X + star X = 1 := by
    rw [hstar]
    simpa [A, mul_add] using hXA
  have hD : 1 + (X - star X) = (2 : ℂ) • X := by
    rw [show (2 : ℂ) • X = X + X by rw [← one_add_one_eq_two, add_smul, one_smul]]
    rw [← hsum]
    abel
  have hB : 1 - (X - star X) = (2 : ℂ) • star X := by
    rw [show (2 : ℂ) • star X = star X + star X by rw [← one_add_one_eq_two, add_smul, one_smul]]
    rw [← hsum]
    abel
  refine ⟨z, X, hz, ?_, ?_⟩
  · rw [hD, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (A.isUnit_nonsing_inv_det hA).ne_zero
  · rw [hB, hD, hstar, smul_mul_assoc, smul_comm z (2 : ℂ)]
    simp [Q]

theorem main : H1 → H2 → type_of% @DeterminantalConjecture.determinantal_conjecture := by
  classical
  intro chart arithmetic n _ _ a b U V
  simp only [Unitary.coe_star]
  rw [relative_det]
  let W := star U * V
  let M := diagonal a + W.val * diagonal b * star W.val
  let p (σ : Equiv.Perm n) := ∏ i, (a i + b (σ i))
  change M.det ∈ convexHull ℝ (Set.range p)
  obtain ⟨z, X, hz, hd, hb⟩ := chart n W
  let D := 1 + (X - star X)
  let B := 1 - (X - star X)
  change D.det ≠ 0 at hd
  change B = z • (D * W.val) at hb
  have hcong : D * diagonal a * star D + B * diagonal b * star B = D * M * star D := by
    simp only [hb, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (star z) z, hz, one_smul]
    simp only [M, star_mul, mul_add, add_mul, mul_assoc]
  let s := D.det * (star D).det
  have hs : s ≠ 0 := by
    change D.det * D.conjTranspose.det ≠ 0
    rw [det_conjTranspose]
    exact mul_ne_zero hd (star_ne_zero.mpr hd)
  by_contra outside
  obtain ⟨f, u, hvertices, hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (Set.range p)) ((Set.finite_range p).isCompact_convexHull ℝ).isClosed outside
  let t : ℂ := ⟨f 1, -f Complex.I⟩
  obtain ⟨σ, hσ⟩ := complex_test arithmetic X a b (t / s)
  change (t / s * (D * diagonal a * star D + B * diagonal b * star B).det).re ≤
    (t / s * s * p σ).re at hσ
  rw [hcong, det_mul, det_mul] at hσ
  have he : t / s * (D.det * M.det * (star D).det) = t * M.det := by
    rw [show D.det * M.det * (star D).det = s * M.det by dsimp [s]; ring, ← mul_assoc,
      div_mul_cancel₀ _ hs]
  rw [he, div_mul_cancel₀ _ hs] at hσ
  change ((⟨f 1, -f Complex.I⟩ : ℂ) * M.det).re ≤ _ at hσ
  have hv := (hvertices (p σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)).trans hu
  apply hv.not_ge
  change f.toLinearMap M.det ≤ f.toLinearMap (p σ)
  rw [real_linear_complex f.toLinearMap M.det, real_linear_complex f.toLinearMap (p σ)]
  exact hσ

/-- Every chart gives a genuine unitary. Thus a violating rational tuple also
gives a counterexample to the original determinant assertion. -/
theorem arithmetic_iff : H2 ↔ type_of% @DeterminantalConjecture.determinantal_conjecture := by
  classical
  refine ⟨main phase_chart, ?_⟩
  intro original n _ _ x a b t
  let c (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩
  let X : Matrix n n ℂ := fun i j => c (x i j)
  let K := X - star X
  let D := 1 + K
  let B := 1 - K
  have hK : star K = -K := by simp [K, neg_sub]
  have hD : star D = B := by simp [D, B, hK, sub_eq_add_neg]
  have hB : star B = D := by rw [← hD, star_star]
  have gram : star D * D = 1 + star K * K := by
    rw [hD, hK]
    dsimp only [B, D]
    noncomm_ring
  have hpos := (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self K)).isUnit
  change IsUnit (1 + star K * K) at hpos
  rw [← gram, isUnit_iff_isUnit_det, det_mul] at hpos
  have hd : IsUnit D.det := (right_ne_zero_of_mul hpos.ne_zero).isUnit
  have commuteDB : B * D = D * B := by dsimp [D, B]; noncomm_ring
  let Q := D⁻¹ * B
  have hDQ : D * Q = B := by rw [← mul_assoc, D.mul_nonsing_inv hd, one_mul]
  have hi : D⁻¹ * D = 1 := D.nonsing_inv_mul hd
  have q_unit : Q ∈ unitary (Matrix n n ℂ) := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change (D⁻¹ * B) * star (D⁻¹ * B) = 1
    calc
      _ = D⁻¹ * (B * D) * star D⁻¹ := by rw [star_mul, hB]; simp only [mul_assoc]
      _ = (D⁻¹ * D) * (star D * star D⁻¹) := by rw [commuteDB, hD]; simp only [mul_assoc]
      _ = 1 := by rw [← star_mul, hi, star_one, one_mul]
  let U : unitary (Matrix n n ℂ) := ⟨Q, q_unit⟩
  let M := diagonal (c ∘ a) + Q * diagonal (c ∘ b) * star Q
  let p (σ : Equiv.Perm n) := ∏ i, (c (a i) + c (b (σ i)))
  have hin : M.det ∈ convexHull ℝ (Set.range p) := by
    have h := original n (c ∘ a) (c ∘ b) 1 U
    simp only [OneMemClass.coe_one, star_one, one_mul, mul_one, Unitary.coe_star] at h
    exact h
  let s := D.det * (star D).det
  let L := Complex.reLm.comp (LinearMap.mulLeft ℝ (c t * s))
  obtain ⟨σ, _, hmax⟩ := Finset.univ.exists_max_image (fun τ => L (p τ)) Finset.univ_nonempty
  have sub : Set.range p ⊆ {v | L v ≤ L (p σ)} := by
    rintro _ ⟨τ, rfl⟩; exact hmax τ (Finset.mem_univ _)
  have bound : L M.det ≤ L (p σ) := convexHull_min sub (convex_halfSpace_le L.isLinear _) hin
  have congruence : D * diagonal (c ∘ a) * star D + B * diagonal (c ∘ b) * star B =
      D * M * star D := by
    rw [← hDQ]
    simp only [M, star_mul, mul_add, add_mul, mul_assoc]
  refine ⟨σ, ?_⟩
  change (c t * (D * diagonal (c ∘ a) * star D + B * diagonal (c ∘ b) * star B).det).re ≤
    (c t * s * p σ).re
  change (c t * s * M.det).re ≤ (c t * s * p σ).re at bound
  rw [congruence, det_mul, det_mul]
  rwa [show c t * (D.det * M.det * (star D).det) = c t * s * M.det by dsimp [s]; ring]

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R2
