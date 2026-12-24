import OMAReductions.R_oeis_a273134_R2

/-!
# A273134: Gauss–Legendre representations and quaternion rotations

For odd n, write 2n as a sum of three squares. Halving the even coordinate
and taking the half-sum and half-difference of the odd pair gives a diagonal
representation. For even n, write n/2 as three squares. With three positive
coordinates one can choose any of them as the common diagonal entry. Distinct
choices give distinct ordered solutions. If all three are equal, let p be an
odd prime divisor of their common value. A norm-p integral quaternion rotates
a signed body diagonal to an integral vector of norm squared 3p². Suitable
signs ensure the new coordinates do not all have magnitude p. This proves the
entire 6 mod 16 branch above 6, including all of its exceptional square rays.

The three-squares development below is adapted, with attribution retained,
from Juan Pablo Traverso Gianini's Apache-2.0 project (revision
783ec66b0db2ff2acf75cc2cd22a9e69737411b5):
https://github.com/jtraverso/three-squares-gauss-legendre .
The original modules have been combined for single-file verification.

For an odd prime p, a suitable norm-p quaternion has a matrix entry prime
to p. Permuting and signing a primitive input triple forces an output
coordinate prime to p. Its diagonal tuple differs from every p-scaled
tuple. Iterating this argument eliminates all nonsquarefree indices in the
nonexceptional congruence classes.
The quaternion rotation and application to A273134 are by QYshen-0521 with Codex.
-/

/-! Adaptation to Lean 4.33.1 of the Apache-2.0 Gauss–Legendre proof by Juan Pablo Traverso Gianini, revision 783ec66b0db2ff2acf75cc2cd22a9e69737411b5. See https://github.com/jtraverso/three-squares-gauss-legendre. -/
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A small value of a positive definite ternary form

`exists_qf_lt_two`: a positive definite integral ternary quadratic form of determinant at most `2`
takes a value smaller than `2` at a nonzero integer vector. The ellipsoid `{q < 2}` is the preimage
of a Euclidean ball under the linear map of the `LDLᵀ` decomposition of the form, so its volume is
`(4/3) π 2^{3/2} / √det ≥ 8π/3 > 8`, and Minkowski's convex body theorem applies to `ℤ³`.
-/


namespace ThreeSquares

open MeasureTheory Matrix Real

/-- The quadratic form `xᵀ A x` of an integer matrix. -/
def qf (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ x)

theorem symm_entries {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A 1 0 = A 0 1 ∧ A 2 0 = A 0 2 ∧ A 2 1 = A 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun hA 0) 1; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 0) 2; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 1) 2; simpa [transpose_apply] using this

theorem qf_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qf A x = A 0 0 * x 0 ^ 2 + A 1 1 * x 1 ^ 2 + A 2 2 * x 2 ^ 2 + 2 * A 0 1 * x 0 * x 1 +
      2 * A 0 2 * x 0 * x 2 + 2 * A 1 2 * x 1 * x 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [qf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem det_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A.det = A 0 0 * A 1 1 * A 2 2 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 0 * A 1 2 ^ 2 -
      A 0 1 ^ 2 * A 2 2 - A 0 2 ^ 2 * A 1 1 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  rw [det_fin_three, h10, h20, h21]
  ring

/-- The real quadratic form with the coefficients of `A`. -/
def qr (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : ℝ :=
  (A 0 0 : ℝ) * y 0 ^ 2 + (A 1 1 : ℝ) * y 1 ^ 2 + (A 2 2 : ℝ) * y 2 ^ 2 +
    2 * (A 0 1 : ℝ) * y 0 * y 1 + 2 * (A 0 2 : ℝ) * y 0 * y 2 + 2 * (A 1 2 : ℝ) * y 1 * y 2

theorem qr_intCast {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qr A (fun i => (x i : ℝ)) = (qf A x : ℝ) := by
  rw [qf_expand hA]
  simp only [qr]
  push_cast
  ring

theorem qr_neg (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : qr A (-y) = qr A y := by
  simp only [qr, Pi.neg_apply]
  ring

/-- The leading minors of a positive definite integral form are positive. -/
theorem minors_pos {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) :
    0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
  have h1 := hpos ![1, 0, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [qf_expand hA] at h1
  simp at h1
  refine ⟨h1, ?_⟩
  have h2 := hpos ![-A 0 1, A 0 0, 0] (by
    intro h; have := congrFun h 1; simp at this; omega)
  rw [qf_expand hA] at h2
  simp at h2
  have key : 0 < A 0 0 * (A 0 0 * A 1 1 - A 0 1 ^ 2) := by nlinarith
  exact pos_of_mul_pos_right key h1.le

set_option maxHeartbeats 4000000 in
-- the `LDLᵀ` identity and the volume computation exceed the default heartbeat budget
/-- **A small value.** A positive definite integral ternary form of determinant at most `2` takes a
value smaller than `2` at a nonzero integer vector. -/
theorem exists_qf_lt_two {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : 0 < A.det) (hdet2 : A.det ≤ 2) :
    ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ qf A x < 2 := by
  obtain ⟨ha0, hM0⟩ := minors_pos hA hpos
  rw [det_expand hA] at hdet hdet2
  have ha : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast ha0
  have hM : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2 := by exact_mod_cast hM0
  have hD : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) := by exact_mod_cast hdet
  have hD2 : (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) ≤ 2 := by exact_mod_cast hdet2
  set a : ℝ := (A 0 0 : ℝ) with ha_def
  set b : ℝ := (A 0 1 : ℝ) with hb_def
  set c : ℝ := (A 0 2 : ℝ) with hc_def
  set d : ℝ := (A 1 1 : ℝ) with hd_def
  set e : ℝ := (A 1 2 : ℝ) with he_def
  set f : ℝ := (A 2 2 : ℝ) with hf_def
  set M : ℝ := a * d - b ^ 2 with hM_def
  set D : ℝ := a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d with hD_def
  -- the `LDLᵀ` decomposition
  have hldl : ∀ y : Fin 3 → ℝ, qr A y = a * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
      M / a * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + D / M * y 2 ^ 2 := by
    intro y
    simp only [qr]
    rw [← ha_def, ← hb_def, ← hc_def, ← hd_def, ← he_def, ← hf_def]
    field_simp
    rw [hM_def, hD_def]
    ring
  have hqr_nonneg : ∀ y, 0 ≤ qr A y := by
    intro y
    rw [hldl]
    have h1 : 0 ≤ M / a := div_nonneg hM.le ha.le
    have h2 : 0 ≤ D / M := div_nonneg hD.le hM.le
    positivity
  -- the linear map
  set s₁ := Real.sqrt a
  set s₂ := Real.sqrt (M / a)
  set s₃ := Real.sqrt (D / M)
  have hs₁ : s₁ ^ 2 = a := Real.sq_sqrt ha.le
  have hs₂ : s₂ ^ 2 = M / a := Real.sq_sqrt (div_nonneg hM.le ha.le)
  have hs₃ : s₃ ^ 2 = D / M := Real.sq_sqrt (div_nonneg hD.le hM.le)
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    !![s₁, s₁ * (b / a), s₁ * (c / a); 0, s₂, s₂ * ((a * e - b * c) / M); 0, 0, s₃]
  have hT : ∀ y : Fin 3 → ℝ, ∑ i, (T *ᵥ y) i ^ 2 = qr A y := by
    intro y
    rw [hldl]
    have hsum : ∑ i, (T *ᵥ y) i ^ 2 = s₁ ^ 2 * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
        s₂ ^ 2 * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + s₃ ^ 2 * y 2 ^ 2 := by
      simp [T, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsum, hs₁, hs₂, hs₃]
  have hdetT : T.det = s₁ * s₂ * s₃ := by
    simp [T, det_fin_three]
  have hs_pos : 0 < s₁ * s₂ * s₃ := by
    have := Real.sqrt_pos.mpr ha
    have := Real.sqrt_pos.mpr (div_pos hM ha)
    have := Real.sqrt_pos.mpr (div_pos hD hM)
    positivity
  have hdetT_sq : (s₁ * s₂ * s₃) ^ 2 = D := by
    rw [mul_pow, mul_pow, hs₁, hs₂, hs₃]
    field_simp
  -- the convex body
  set S : Set (Fin 3 → ℝ) := {y | qr A y < 2} with hS
  set B : Set (Fin 3 → ℝ) := {z | (∑ i, |z i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) < Real.sqrt 2} with hB
  have hSB : S = (Matrix.toLin' T) ⁻¹' B := by
    ext y
    simp only [hS, hB, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply]
    have hsum : ∑ i, |(T *ᵥ y) i| ^ (2 : ℝ) = qr A y := by
      rw [← hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_two, sq_abs]
    rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_lt_sqrt_iff (hqr_nonneg y)]
  have hvolB : volume B = ENNReal.ofReal (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    rw [hB, MeasureTheory.volume_sum_rpow_lt (Fin 3) (by norm_num : (1 : ℝ) ≤ 2) (Real.sqrt 2)]
    simp only [Fintype.card_fin]
    have g1 : Real.Gamma (1 / 2 + 1) = Real.sqrt π / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    have g2 : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 * Real.sqrt π / 4 := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), g1]
      ring
    rw [g1, g2, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have hpi0 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    exact hpi
  have hdet0 : LinearMap.det (Matrix.toLin' T) ≠ 0 := by
    rw [LinearMap.det_toLin', hdetT]; exact hs_pos.ne'
  have hvolS : volume S = ENNReal.ofReal ((s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3))) := by
    rw [hSB, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet0, hvolB,
      LinearMap.det_toLin', hdetT, abs_of_pos (inv_pos.mpr hs_pos),
      ← ENNReal.ofReal_mul (inv_pos.mpr hs_pos).le]
  -- the volume exceeds `8`
  have hbig : (8 : ℝ) < (s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hle : s₁ * s₂ * s₃ ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq hs_pos.le, hdetT_sq]
      exact Real.sqrt_le_sqrt hD2
    rw [inv_mul_eq_div, lt_div_iff₀ hs_pos]
    have hpi := Real.pi_gt_three
    calc 8 * (s₁ * s₂ * s₃) ≤ 8 * Real.sqrt 2 := by linarith
      _ < Real.sqrt 2 ^ 3 * (4 * π / 3) := by
        rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, h2]
        nlinarith
  -- Minkowski
  have hconv : Convex ℝ S := by
    have hcvx : ConvexOn ℝ Set.univ (qr A) := by
      refine ⟨convex_univ, fun y _ z _ s t hs ht hst => ?_⟩
      have key : s * qr A y + t * qr A z - qr A (s • y + t • z) = s * t * qr A (y - z) := by
        have ht' : t = 1 - s := by linarith
        subst ht'
        simp only [qr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have := hqr_nonneg (y - z)
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg hs ht) this]
    have := hcvx.convex_lt 2
    simpa [hS] using this
  have hsymm : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    simp only [hS, Set.mem_ofPred_eq] at hy ⊢
    rwa [qr_neg]
  let L := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hmemL : ∀ m : Fin 3 → ℤ, (fun i => (m i : ℝ)) ∈ L := fun m =>
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨m i, by simp⟩)
  have hcoordL : ∀ x : L, ∀ i, ∃ m : ℤ, (m : ℝ) = (x : Fin 3 → ℝ) i := by
    intro x i
    obtain ⟨m, hm⟩ := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mp x.2 i
    exact ⟨m, by simpa [Pi.basisFun_repr] using hm⟩
  have : Countable L := by
    refine Function.Surjective.countable (f := fun m : Fin 3 → ℤ => (⟨_, hmemL m⟩ : L)) ?_
    intro x
    choose m hm using hcoordL x
    exact ⟨m, Subtype.ext (funext fun i => hm i)⟩
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have : Matrix.of (Pi.basisFun ℝ (Fin 3)) = 1 := by
      ext i j
      simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, det_one, abs_one, ENNReal.ofReal_one]
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hF, Module.finrank_fin_fun, one_mul, hvolS]
    rw [show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hbig
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hvol
  -- an integer vector
  choose m hm using hcoordL x
  refine ⟨m, ?_, ?_⟩
  · intro h0
    apply hx0
    ext i
    have := hm i
    rw [h0] at this
    simp only [Pi.zero_apply, Int.cast_zero] at this
    rw [← this]
    rfl
  · have hx : (x : Fin 3 → ℝ) = fun i => (m i : ℝ) := funext fun i => (hm i).symm
    have h := hxS
    simp only [hS, Set.mem_ofPred_eq] at h
    rw [hx, qr_intCast hA] at h
    exact_mod_cast h

end ThreeSquares
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Positive definite unimodular ternary forms

`exists_eq_transpose_mul`: a positive definite integral ternary quadratic form of determinant `1` is
equivalent to `x² + y² + z²`, i.e. its matrix is `Pᵀ P` for an integer matrix `P`. A vector `v₁`
with `q(v₁) = 1` exists by `exists_qf_lt_two`; applied to the form `q(x) + B(v₁, x)²` (determinant
`2`) it gives `v₂` with `q(v₂) = 1` and `B(v₁, v₂) = 0`; the vector `w = adj(A) (v₁ × v₂)` completes
an orthonormal basis.
-/


namespace ThreeSquares

open Matrix

/-- The bilinear form `xᵀ A y`. -/
def bf (A : Matrix (Fin 3) (Fin 3) ℤ) (x y : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ y)

/-- The cross product. -/
def cr (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem bf_symm {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x y : Fin 3 → ℤ) :
    bf A x y = bf A y x := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [bf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem bf_self (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : bf A x x = qf A x := rfl

theorem det_add_vecMulVec (A : Matrix (Fin 3) (Fin 3) ℤ) (c : Fin 3 → ℤ) :
    (A + vecMulVec c c).det = A.det + c ⬝ᵥ (adjugate A *ᵥ c) := by
  simp [det_fin_three, adjugate_fin_three, vecMulVec_apply, dotProduct, mulVec,
    Fin.sum_univ_three]
  ring

theorem cr_dot_left (u v : Fin 3 → ℤ) : u ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

theorem cr_dot_right (u v : Fin 3 → ℤ) : v ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

/-- `(v₁ × v₂)ᵀ adj(A) (v₁ × v₂)` is the Gram determinant of `v₁, v₂`. -/
theorem cr_adj_cr {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (v₁ v₂ : Fin 3 → ℤ) :
    cr v₁ v₂ ⬝ᵥ (adjugate A *ᵥ cr v₁ v₂) = qf A v₁ * qf A v₂ - bf A v₁ v₂ ^ 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp [cr, qf, bf, adjugate_fin_three, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

/-- `A (adj(A) u) = u` for `det A = 1`. -/
theorem mulVec_adjugate_mulVec {A : Matrix (Fin 3) (Fin 3) ℤ} (hdet : A.det = 1)
    (u : Fin 3 → ℤ) : A *ᵥ (adjugate A *ᵥ u) = u := by
  rw [mulVec_mulVec, mul_adjugate, hdet, one_smul, one_mulVec]

set_option maxHeartbeats 4000000 in
-- the construction of the orthonormal basis exceeds the default heartbeat budget
/-- **Unimodular ternary forms.** A positive definite integral ternary form of determinant `1` has
matrix `Pᵀ P` for an integer matrix `P`. -/
theorem exists_eq_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, A = Pᵀ * P := by
  -- a vector of norm one
  obtain ⟨v₁, hv₁0, hv₁⟩ := exists_qf_lt_two hA hpos (by rw [hdet]; norm_num)
    (by rw [hdet]; norm_num)
  have hq₁ : qf A v₁ = 1 := by have := hpos v₁ hv₁0; omega
  -- a second one, orthogonal to the first
  set c := A *ᵥ v₁ with hc
  set A' := A + vecMulVec c c with hA'def
  have hA' : A'ᵀ = A' := by
    rw [hA'def, transpose_add, hA, transpose_vecMulVec]
  have hcx : ∀ x, c ⬝ᵥ x = bf A v₁ x := by
    intro x
    rw [hc, bf_symm hA, bf, dotProduct_comm]
  have hqA' : ∀ x, qf A' x = qf A x + (c ⬝ᵥ x) ^ 2 := by
    intro x
    simp [qf, hA'def, dotProduct, mulVec, vecMulVec_apply,
      Fin.sum_univ_three]
    ring
  have hposA' : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A' x := by
    intro x hx
    rw [hqA']
    have := hpos x hx
    positivity
  have hdetA' : A'.det = 2 := by
    rw [hA'def, det_add_vecMulVec, hdet, hc, mulVec_mulVec, adjugate_mul, hdet, one_smul,
      one_mulVec, dotProduct_comm, ← qf, hq₁]
    norm_num
  obtain ⟨v₂, hv₂0, hv₂⟩ := exists_qf_lt_two hA' hposA' (by rw [hdetA']; norm_num)
    (by rw [hdetA'])
  rw [hqA'] at hv₂
  have hq₂pos := hpos v₂ hv₂0
  set t := (c ⬝ᵥ v₂) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hq₂ : qf A v₂ = 1 := by omega
  have hb₁₂ : bf A v₁ v₂ = 0 := by
    have : t = 0 := by omega
    rw [ht] at this
    rw [← hcx]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- the third vector
  set u := cr v₁ v₂ with hu
  set w := adjugate A *ᵥ u with hw
  have hAw : A *ᵥ w = u := mulVec_adjugate_mulVec hdet u
  have hbw : ∀ v, bf A v w = v ⬝ᵥ u := by
    intro v; rw [bf, hAw]
  have hw₁ : bf A v₁ w = 0 := by rw [hbw, hu, cr_dot_left]
  have hw₂ : bf A v₂ w = 0 := by rw [hbw, hu, cr_dot_right]
  have hqw : qf A w = 1 := by
    rw [← bf_self, hbw, hw, dotProduct_comm, hu, cr_adj_cr hA, hq₁, hq₂, hb₁₂]
    norm_num
  -- the basis matrix
  let cols : Fin 3 → Fin 3 → ℤ := ![v₁, v₂, w]
  let V : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => cols j i
  have hentry : ∀ j k, (Vᵀ * A * V) j k = bf A (cols j) (cols k) := by
    intro j k
    simp only [V, bf, Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec,
      Fin.sum_univ_three]
    ring
  have hgram : Vᵀ * A * V = 1 := by
    ext j k
    rw [hentry]
    fin_cases j <;> fin_cases k <;>
      simp [cols, bf_self, hq₁, hq₂, hqw, hb₁₂, hw₁, hw₂, bf_symm hA v₂ v₁,
        bf_symm hA w v₁, bf_symm hA w v₂]
  have hdetV : V.det * V.det = 1 := by
    have := congrArg Matrix.det hgram
    rw [det_mul, det_mul, det_transpose, hdet, det_one, mul_one] at this
    exact this
  have hunit : IsUnit V.det := isUnit_iff_exists_inv.mpr ⟨V.det, hdetV⟩
  refine ⟨V⁻¹, ?_⟩
  have hVP : V * V⁻¹ = 1 := mul_nonsing_inv V hunit
  calc A = (V * V⁻¹)ᵀ * A * (V * V⁻¹) := by rw [hVP, transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = (V⁻¹)ᵀ * (Vᵀ * A * V) * V⁻¹ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (V⁻¹)ᵀ * V⁻¹ := by rw [hgram, Matrix.mul_one]

/-- The diagonal entries of a positive definite integral ternary form of determinant `1` are sums
of three squares. -/
theorem sum_three_sq_of_unimodular {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) (k : Fin 3) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = A k k := by
  obtain ⟨P, hP⟩ := exists_eq_transpose_mul hA hpos hdet
  refine ⟨P 0 k, P 1 k, P 2 k, ?_⟩
  rw [hP, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [transpose_apply]
  ring

end ThreeSquares
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A unimodular form representing `n`

`sum_three_sq_of_dvd`: if `a ≥ 1`, `d = a n − 1 > 0` and `d ∣ 1 + n b²`, then with
`c = (1 + n b²) / d` the matrix `[[a, b, 1], [b, c, 0], [1, 0, n]]` is positive definite of
determinant `1` (`a d q(x, y, z) = d (a x + b y + z)² + a y² + (b y − d z)²`), so its diagonal entry
`n` is a sum of three squares (`sum_three_sq_of_unimodular`).
-/


namespace ThreeSquares

open Matrix

set_option maxHeartbeats 4000000 in
-- the positivity argument for the explicit matrix exceeds the default heartbeat budget
theorem sum_three_sq_of_dvd (n : ℕ) {a b : ℤ} (ha : 0 < a) (hd : 0 < a * n - 1)
    (hdvd : a * n - 1 ∣ 1 + n * b ^ 2) : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨c, hc⟩ := hdvd
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![a, b, 1; b, c, 0; 1, 0, (n : ℤ)]
  have hA : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : A.det = 1 := by
    simp [A, det_fin_three]
    linear_combination -hc
  have hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x := by
    intro x hx
    rw [qf_expand hA]
    simp only [A, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one]
    set d := a * n - 1 with hd_def
    have key : a * d * (a * x 0 ^ 2 + c * x 1 ^ 2 + (n : ℤ) * x 2 ^ 2 + 2 * b * x 0 * x 1 +
        2 * 1 * x 0 * x 2 + 2 * 0 * x 1 * x 2) =
        d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 := by
      rw [hd_def] at hc ⊢
      linear_combination (-(a * x 1 ^ 2)) * hc
    by_contra hQ
    push Not at hQ
    have had : 0 < a * d := mul_pos ha hd
    have hS : d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 ≤ 0 := by
      rw [← key]
      exact mul_nonpos_of_nonneg_of_nonpos had.le hQ
    have t1 : 0 ≤ d * (a * x 0 + b * x 1 + x 2) ^ 2 := by positivity
    have t2 : 0 ≤ a * x 1 ^ 2 := by positivity
    have t3 : 0 ≤ (b * x 1 - d * x 2) ^ 2 := by positivity
    have e2 : a * x 1 ^ 2 = 0 := by linarith
    have e3 : (b * x 1 - d * x 2) ^ 2 = 0 := by linarith
    have e1 : d * (a * x 0 + b * x 1 + x 2) ^ 2 = 0 := by linarith
    have hx1 : x 1 = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h ha.ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have hx2 : x 2 = 0 := by
      have h := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e3
      rw [hx1, mul_zero, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hd.ne'
      · exact h
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact absurd h hd.ne'
      · have h' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        rw [hx1, hx2, mul_zero, add_zero, add_zero] at h'
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' ha.ne'
        · exact h''
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_unimodular hA hpos hdet 2
  exact ⟨x, y, z, by rw [hxyz]; rfl⟩

end ThreeSquares
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The parameters of the unimodular form

`exists_param`: for `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)` there are `a ≥ 1` and `b` with
`a n − 1 > 0` and `a n − 1 ∣ 1 + n b²`. Take a prime `p` in a suitable residue class modulo `4n`
(Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_zmodEq`) so that `n ∣ p + 1` (respectively
`n ∣ 2p + 1`) and `−n` is a square modulo `p` (quadratic reciprocity for the Jacobi symbol); then
`a n − 1 = p` (respectively `2p`).
-/


namespace ThreeSquares

/-- `n` is a unit modulo a prime `p` when `n ∣ s p + 1`. -/
theorem natCast_ne_zero_of_dvd {n p : ℕ} (hp : p.Prime) {s : ℤ} (hs : (n : ℤ) ∣ s * p + 1) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have h1 : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mp (by exact_mod_cast h)
  have h2 : (p : ℤ) ∣ 1 := by
    have := dvd_trans h1 hs
    have h3 : (p : ℤ) ∣ s * p + 1 - s * p := dvd_sub this (dvd_mul_left _ _)
    simpa using h3
  have := Int.eq_one_of_dvd_one (by positivity) h2
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-- A square root of `−n⁻¹` modulo a prime `p` with `p ∤ n` and `J(−n | p) = 1`. -/
theorem exists_b_of_prime {n p : ℕ} (hp : p.Prime) (hn0 : (n : ZMod p) ≠ 0)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) : ∃ b : ℤ, (p : ℤ) ∣ 1 + n * b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hr' : r * r = -(n : ZMod p) := by rw [← hr]; push_cast; ring
  set t : ZMod p := r * (n : ZMod p)⁻¹
  have ht : 1 + (n : ZMod p) * t ^ 2 = 0 := by
    calc 1 + (n : ZMod p) * t ^ 2 = 1 + (r * r) * ((n : ZMod p) * (n : ZMod p)⁻¹) *
          (n : ZMod p)⁻¹ := by simp only [t]; ring
      _ = 0 := by rw [hr', mul_inv_cancel₀ hn0, mul_one, neg_mul, mul_inv_cancel₀ hn0]; ring
  refine ⟨(t.val : ℤ), ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id]
  exact ht

/-- The parameters from a prime `p` with `n ∣ p + 1` and `J(−n | p) = 1`. -/
theorem param_of_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : (n : ℤ) ∣ p + 1)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨a, ha⟩ := hnp
  obtain ⟨b, hb⟩ := exists_b_of_prime hp
    (natCast_ne_zero_of_dvd hp (s := 1) ⟨a, by rw [one_mul]; exact ha⟩) hJ
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : (n : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * n - 1 = p := by linarith
  exact ⟨a, b, hapos, by rw [hd]; exact hp0, by rw [hd]; exact hb⟩

theorem prime_odd_of_mod_four {p : ℕ} (hp4 : p % 4 = 1) : Odd p :=
  Nat.odd_iff.mpr (by omega)

/-- **Case `n ≡ 1 (mod 4)`.** -/
theorem param_one_mod_four {n : ℕ} (hn : n % 4 = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) ((4 * (4 * k + 1) : ℕ) : ℤ) :=
    ⟨2 * ((4 * k + 1 : ℕ) : ℤ) - 1, -(4 * (k : ℤ)), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 1) : ℕ) : ℤ) ∣ p - (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  have hnp : ((4 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨4 * m + 2, by push_cast; linarith⟩
  have hp4 : p % 4 = 1 := by
    obtain ⟨m, hm⟩ := hdvd
    have h' : (p : ℤ) = 8 * k + 1 + 4 * ((4 * k + 1) * m) := by linarith
    have : (p : ℤ) % 4 = 1 := by omega
    omega
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 1 : ℕ) : ℤ)) = -1 * ((4 * k + 1 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one (prime_odd_of_mod_four hp4), ZMod.χ₄_nat_one_mod_four hp4, one_mul,
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((4 * k + 1 : ℕ) : ℤ) = (-1) % ((4 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hnp
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four (by omega)]

/-- **Case `n ≡ 2 (mod 4)`.** -/
theorem param_two_mod_four {n : ℕ} (hn : n % 4 = 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (((4 * k + 2 : ℕ) : ℤ) - 1) ((4 * (4 * k + 2) : ℕ) : ℤ) :=
    ⟨((4 * k + 2 : ℕ) : ℤ) - 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 2) : ℕ) : ℤ) ∣ p - (((4 * k + 2 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hnp : ((4 * k + 2 : ℕ) : ℤ) ∣ p + 1 := ⟨4 * m + 1, by push_cast; linarith⟩
  have hp8 : (p : ℤ) % 8 = (4 * k + 1) % 8 := by
    have h' : (p : ℤ) = 4 * k + 1 + 8 * ((2 * k + 1) * m) := by linarith
    omega
  have hp4 : p % 4 = 1 := by omega
  -- `n = 2 (2k + 1)`
  have hm' : ((2 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hnp
    exact ⟨2 * t, by push_cast at ht ⊢; linarith⟩
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 2 : ℕ) : ℤ)) = -1 * (2 * ((2 * k + 1 : ℕ) : ℤ)) by push_cast; ring,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one (prime_odd_of_mod_four hp4),
    ZMod.χ₄_nat_one_mod_four hp4, one_mul, jacobiSym.at_two (prime_odd_of_mod_four hp4),
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((2 * k + 1 : ℕ) : ℤ) = (-1) % ((2 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hm'
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : p % 8 = 1 := by omega
    simp [h1, show p % 2 = 1 by omega, show (2 * (j + j) + 1) % 4 = 1 by omega]
  · have h5 : p % 8 = 5 := by omega
    simp [h5, show p % 2 = 1 by omega, show (2 * (2 * j + 1) + 1) % 4 = 3 by omega]

/-- **Case `n ≡ 3 (mod 8)`.** -/
theorem param_three_mod_eight {n : ℕ} (hn : n % 8 = 3) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 3 := ⟨n / 8, by omega⟩
  have hcop : IsCoprime ((4 * k + 1 : ℕ) : ℤ) ((4 * (8 * k + 3) : ℕ) : ℤ) :=
    ⟨8 * (k : ℤ) + 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨q, hq2, hq, hqmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (by omega) hcop
  have hdvd : ((4 * (8 * k + 3) : ℕ) : ℤ) ∣ q - ((4 * k + 1 : ℕ) : ℤ) :=
    (Int.ModEq.dvd hqmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hq4 : q % 4 = 1 := by
    have h' : (q : ℤ) = 4 * k + 1 + 4 * ((8 * k + 3) * m) := by linarith
    have : (q : ℤ) % 4 = 1 := by omega
    omega
  have hnq : ((8 * k + 3 : ℕ) : ℤ) ∣ 2 * q + 1 := ⟨8 * m + 1, by push_cast; linarith⟩
  -- `J(−n | q) = 1`
  have hJ : jacobiSym (-(((8 * k + 3 : ℕ) : ℤ))) q = 1 := by
    have hn_odd : Odd (8 * k + 3) := Nat.odd_iff.mpr (by omega)
    rw [show -(((8 * k + 3 : ℕ) : ℤ)) = -1 * ((8 * k + 3 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (prime_odd_of_mod_four hq4), ZMod.χ₄_nat_one_mod_four hq4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hn_odd]
    have hmod : (q : ℤ) % ((8 * k + 3 : ℕ) : ℤ) =
        ((4 * k + 1 : ℕ) : ℤ) % ((8 * k + 3 : ℕ) : ℤ) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨4 * m, by push_cast; linarith⟩
    rw [jacobiSym.mod_left' hmod]
    -- `J(2 | n) J((n − 1)/2 | n) = J(−1 | n)`
    have h2 : jacobiSym 2 (8 * k + 3) = -1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show (8 * k + 3) % 2 = 1 by omega, show (8 * k + 3) % 8 = 3 by omega]
    have hm1 : jacobiSym (-1) (8 * k + 3) = -1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_three_mod_four (by omega)]
    have hprod : jacobiSym 2 (8 * k + 3) * jacobiSym ((4 * k + 1 : ℕ) : ℤ) (8 * k + 3) =
        jacobiSym (-1) (8 * k + 3) := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨1, by push_cast; ring⟩
    rw [h2, hm1] at hprod
    linarith
  -- a root modulo `q`, made odd
  obtain ⟨b₀, hb₀⟩ := exists_b_of_prime hq
    (natCast_ne_zero_of_dvd hq (s := 2) (by simpa [mul_comm] using hnq)) hJ
  have hq_odd : Odd (q : ℤ) := by
    have : Odd q := prime_odd_of_mod_four hq4
    exact_mod_cast this
  obtain ⟨b, hb_odd, hqb⟩ : ∃ b : ℤ, Odd b ∧ (q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := by
    rcases Int.even_or_odd b₀ with hb | hb
    · refine ⟨b₀ + q, hb.add_odd hq_odd, ?_⟩
      have : 1 + ((8 * k + 3 : ℕ) : ℤ) * (b₀ + q) ^ 2 =
          (1 + ((8 * k + 3 : ℕ) : ℤ) * b₀ ^ 2) + q * (((8 * k + 3 : ℕ) : ℤ) * (2 * b₀ + q)) := by
        ring
      rw [this]
      exact dvd_add hb₀ (dvd_mul_right _ _)
    · exact ⟨b₀, hb, hb₀⟩
  have hn_odd : Odd (((8 * k + 3 : ℕ) : ℤ)) := ⟨4 * k + 1, by push_cast; ring⟩
  have h2b : (2 : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 :=
    even_iff_two_dvd.mp (odd_one.add_odd (hn_odd.mul (hb_odd.pow)))
  have hcop2 : IsCoprime (2 : ℤ) q := by
    obtain ⟨j, hj⟩ := hq_odd
    exact ⟨-j, 1, by rw [hj]; ring⟩
  have h2q : (2 * q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := IsCoprime.mul_dvd hcop2 h2b hqb
  obtain ⟨a, ha⟩ := hnq
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hn0 : (0 : ℤ) < ((8 * k + 3 : ℕ) : ℤ) := by positivity
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : ((8 * k + 3 : ℕ) : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * ((8 * k + 3 : ℕ) : ℤ) - 1 = 2 * q := by linarith
  exact ⟨a, b, hapos, by rw [hd]; positivity, by rw [hd]; exact h2q⟩

/-- **The parameters.** For `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)`. -/
theorem exists_param {n : ℕ} (hn4 : n % 4 ≠ 0) (hn8 : n % 8 ≠ 7) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3) with h | h | h
  · exact param_one_mod_four h
  · exact param_two_mod_four h
  · exact param_three_mod_eight h

end ThreeSquares
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The three squares theorem

**Gauss–Legendre.** A natural number is a sum of three squares if and only if it is not of the form
`4^a (8 b + 7)` (`sum_three_sq_iff`). Necessity: squares are `0, 1, 4 (mod 8)`, and a sum of three
squares divisible by `4` has all three terms even. Sufficiency: remove factors `4`, then use the
unimodular form of `ThreeSquaresLib.Construct` with the parameters of `ThreeSquaresLib.Arith`.
-/


namespace ThreeSquares

theorem sum_three_sq_emod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  intro h
  apply key x y z
  have h' : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 8) = ((7 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simpa using h
  push_cast at h'
  exact h'

theorem even_of_sum_three_sq_four_dvd {x y z : ℤ} (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
      (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by decide
  have h0 : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by exact_mod_cast h)
  push_cast at h0
  have even_of : ∀ w : ℤ, ((w : ZMod 4) = 0 ∨ (w : ZMod 4) = 2) → 2 ∣ w := by
    intro w hw
    rcases hw with hw | hw
    · have : (4 : ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd w 4).mp hw
      exact dvd_trans (by norm_num) this
    · have hw' : ((w - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hw]; ring
      have : (4 : ℤ) ∣ w - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hw'
      have : (2 : ℤ) ∣ w - 2 := dvd_trans (by norm_num) this
      have := dvd_add this (dvd_refl (2 : ℤ))
      simpa using this
  obtain ⟨hx, hy, hz⟩ := key _ _ _ h0
  exact ⟨even_of x hx, even_of y hy, even_of z hz⟩

/-- **Necessity.** No number of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem not_sum_three_sq (a b : ℕ) :
    ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 ≠ 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    intro x y z h
    apply sum_three_sq_emod_eight_ne_seven x y z
    rw [h]
    omega
  | succ a ih =>
    intro x y z h
    have h4 : (4 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2 := by
      rw [h]; exact ⟨4 ^ a * (8 * b + 7), by ring⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := even_of_sum_three_sq_four_dvd h4
    apply ih x' y' z'
    have : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = 4 * (4 ^ a * (8 * b + 7)) := by
      rw [← mul_assoc, ← pow_succ']
      linarith [h]
    linarith

/-- **Sufficiency.** A natural number not of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem sum_three_sq_of_not (n : ℕ) (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : n % 4 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      have hm : ¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7) := by
        rintro ⟨a, b, rfl⟩
        exact h ⟨a + 1, b, by ring⟩
      obtain ⟨x, y, z, hxyz⟩ := ih m (by omega) hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; rw [← hxyz]; ring⟩
    · have h8 : n % 8 ≠ 7 := by
        intro h8
        exact h ⟨0, n / 8, by omega⟩
      obtain ⟨a, b, ha, hd, hdvd⟩ := exists_param h4 h8
      exact sum_three_sq_of_dvd n ha hd hdvd

/-- **The three squares theorem (Gauss–Legendre).** -/
theorem sum_three_sq_iff (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩ ⟨a, b, rfl⟩
    exact not_sum_three_sq a b x y z (by exact_mod_cast hxyz)
  · intro h
    obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n h
    refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = n := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs]
      exact hxyz
    exact_mod_cast this

/-- Every `n ≡ 3 (mod 8)` is a sum of three integer squares. -/
theorem exists_sum_sq_of_mod_eight_eq_three (n : ℕ) (hn : n % 8 = 3) :
    ∃ x : Fin 3 → ℤ, ∑ i, x i ^ 2 = n := by
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n (by
    rintro ⟨a, b, rfl⟩
    rcases a with _ | a
    · simp at hn
    · have h4 : 4 ∣ 4 ^ (a + 1) * (8 * b + 7) := ⟨4 ^ a * (8 * b + 7), by ring⟩
      omega)
  exact ⟨![x, y, z], by simp [Fin.sum_univ_three, hxyz]⟩

end ThreeSquares
namespace SunRot
lemma signs (x y z p : ℤ) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ t u : ℤ, t^2=1 ∧ u^2=1 ∧ (x+y*t+z*u)^2 ≠ p^2 := by
  by_contra! h
  have h₁ := h 1 1 (by norm_num) (by norm_num)
  have h₂ := h 1 (-1) (by norm_num) (by norm_num)
  have h₃ := h (-1) 1 (by norm_num) (by norm_num)
  have h₄ := h (-1) (-1) (by norm_num) (by norm_num)
  apply mul_ne_zero hy hz
  nlinarith only [h₁,h₂,h₃,h₄]

lemma rotate (a b c d p : ℤ) (h : a^2+b^2+c^2+d^2=p)
    (ho : p%2=1) (hn : a*b+c*d ≠ 0) :
    ∃ x y z : ℕ, x^2+y^2+z^2=3*p.toNat^2 ∧ z^2≠p.toNat^2 := by
  have hp : 0 ≤ p := by nlinarith only [h,sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have cast : (p.toNat:ℤ)=p := Int.toNat_of_nonneg hp
  have diag : a^2-b^2-c^2+d^2 ≠ 0 := by omega
  obtain ⟨t,u,ht,hu,ne⟩ := signs (2*(b*d-a*c)) (2*(c*d+a*b)) (a^2-b^2-c^2+d^2) p
    (by grind) diag
  let X := a^2+b^2-c^2-d^2+2*(b*c-a*d)*t+2*(b*d+a*c)*u
  let Y := 2*(b*c+a*d)+(a^2-b^2+c^2-d^2)*t+2*(c*d-a*b)*u
  let Z := 2*(b*d-a*c)+2*(c*d+a*b)*t+(a^2-b^2-c^2+d^2)*u
  have norm : X^2+Y^2+Z^2 = (a^2+b^2+c^2+d^2)^2*(1+t^2+u^2) := by
    dsimp [X,Y,Z]; ring
  rw [ht,hu,h] at norm
  refine ⟨X.natAbs,Y.natAbs,Z.natAbs,?_,?_⟩
  · have q : ((X.natAbs^2+Y.natAbs^2+Z.natAbs^2:ℕ):ℤ)=3*(p.toNat:ℤ)^2 := by
      push_cast; rw [sq_abs,sq_abs,sq_abs,cast]; linarith only [norm]
    exact_mod_cast q
  · intro he
    have q := congrArg (fun m : ℕ => (m:ℤ)) he
    push_cast at q
    rw [sq_abs,cast] at q
    exact ne q

lemma prime_rotation {p : ℕ} (hp : p.Prime) (ho : p%2=1) :
    ∃ x y z : ℕ, x^2+y^2+z^2=3*p^2 ∧ z^2≠p^2 := by
  have ns (t : ℕ) : t^2 ≠ p := by
    intro ht
    have dv : t ∣ p := ⟨t,by rw [← ht,pow_two]⟩
    rcases (Nat.dvd_prime hp).mp dv with e | e
    · subst t; simp [hp.ne_one.symm] at ht
    · subst t; nlinarith [hp.two_le]
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have pairs : a*b+c*d≠0 ∨ a*c+b*d≠0 ∨ a*d+b*c≠0 := by
    by_contra! no
    obtain ⟨h₁,h₂,h₃⟩ := no
    simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero] at h₁ h₂ h₃
    rcases h₁ with ⟨h1,h2⟩
    rcases h₂ with ⟨h3,h4⟩
    rcases h₃ with ⟨h5,h6⟩
    rcases h1 with e|e <;> rcases h2 with f|f <;> rcases h3 with g|g <;> rcases h4 with i|i <;>
      rcases h5 with j|j <;> rcases h6 with k|k <;> simp_all [hp.ne_zero.symm]
  have run (w x y z : ℕ) (he : w^2+x^2+y^2+z^2=p) (ne : w*x+y*z≠0) :
      ∃ a b c : ℕ, a^2+b^2+c^2=3*p^2 ∧ c^2≠p^2 := by
    simpa using rotate w x y z p (by exact_mod_cast he) (by exact_mod_cast ho) (by exact_mod_cast ne)
  rcases pairs with e | e | e
  · exact run a b c d h e
  · exact run a c b d (by omega) e
  · exact run a d b c (by omega) e

end SunRot
namespace SunRep
open OMA.S_oeis_a273134

lemma bounded (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have b := Set.finite_Iic n
  refine (b.prod (b.prod (b.prod b))).subset ?_
  rintro ⟨x,y,z,w⟩ ⟨_,_,he⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  change x^2+y^2+z^2+w^2=n at he
  have h (t : ℕ) := Nat.le_self_pow (by decide : 2 ≠ 0) t
  have := h x
  have := h y
  have := h z
  have := h w
  omega

lemma pos_of {n x y z w : ℕ} (h : P n x y z w) : 0<a n :=
  (Set.ncard_pos (bounded n)).mpr ⟨(x,y,z,w),h⟩

lemma diag {n x y z : ℕ} (hy : y<z) (he : 2*x^2+y^2+z^2=n) : P n x y z x := by
  refine ⟨hy,⟨10*(x+y+z+x),by ring⟩,by omega⟩

lemma from_three (r s t : ℕ) (hs : 0<s) (ht : 0<t) :
    ∃ y z, P (2*(r^2+s^2+t^2)) r y z r := by
  by_cases e : s≤t
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le e
    exact ⟨j,s+(s+j),diag (by omega) (by ring)⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ s by omega)
    exact ⟨j,t+(t+j),diag (by omega) (by ring)⟩

lemma two_diagonal {r s t m : ℕ} (h : r^2+s^2+t^2=m) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (hne : r≠s ∨ r≠t ∨ s≠t) : 1<a (2*m) := by
  have first (i j k : ℕ) (hv : i^2+j^2+k^2=m) (hj : 0<j) (hk : 0<k) :
      ∃ y z, P (2*m) i y z i := hv ▸ from_three i j k hj hk
  have pair (i j : ℕ) (e : i≠j) (pi : ∃ y z, P (2*m) i y z i)
      (pj : ∃ y z, P (2*m) j y z j) : 1<a (2*m) := by
    obtain ⟨b,c,pa⟩ := pi
    obtain ⟨d,f,pb⟩ := pj
    exact (Set.one_lt_ncard (bounded _)).mpr ⟨(i,b,c,i),pa,(j,d,f,j),pb,fun h => e (congrArg Prod.fst h)⟩
  have p := first r s t h hs ht
  have q := first s r t (by omega) hr ht
  have w := first t r s (by omega) hr hs
  rcases hne with e|e|e
  · exact pair _ _ e p q
  · exact pair _ _ e p w
  · exact pair _ _ e q w

lemma no_binary_three (u v : ℕ) : (u^2+v^2)%8 ≠ 3 := by
  rw [Nat.add_mod,Nat.pow_mod u,Nat.pow_mod v]
  have : u%8 < 8 := Nat.mod_lt _ (by decide)
  have : v%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases u%8 <;> interval_cases v%8 <;> decide

lemma odd_square {p : ℕ} (h : p%2=1) : p^2%8=1 := by
  rw [Nat.pow_mod]
  have : p%8<8 := Nat.mod_lt _ (by decide)
  interval_cases e : p%8 <;> first | decide | omega

lemma ternary (m : ℕ) (h₄ : m%4≠0) (h₈ : m%8≠7) :
    ∃ a b c : ℕ, a^2+b^2+c^2=m := by
  apply (ThreeSquares.sum_three_sq_iff m).mpr
  rintro ⟨j,b,rfl⟩
  cases j with
  | zero => simp at h₈
  | succ j => rw [pow_succ',mul_assoc] at h₄; omega

lemma positive_three {r s t m : ℕ} (h : r^2+s^2+t^2=m) (h₂ : ¬∃ i j : ℕ, i^2+j^2=m) :
    0<r ∧ 0<s ∧ 0<t := by
  by_contra! hm
  by_cases er : r=0
  · exact h₂ ⟨s,t,by simpa [er] using h⟩
  by_cases es : s=0
  · exact h₂ ⟨r,t,by simpa [es] using h⟩
  have et : t=0 := by grind
  exact h₂ ⟨r,s,by simpa [et] using h⟩

lemma square_triple {s : ℕ} (ho : s%2=1) (hs : s≠1) : 1<a (6*s^2) := by
  obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd hs
  have hodd : p%2=1 := hp.eq_two_or_odd.resolve_left (by rintro rfl; omega)
  obtain ⟨r,i,j,h,hj⟩ := SunRot.prime_rotation hp hodd
  have mod8 : (3*p^2)%8=3 := by rw [Nat.mul_mod,odd_square hodd]
  obtain ⟨rr,ii,jj⟩ := positive_three h (by rintro ⟨b,c,bc⟩; exact no_binary_three b c (bc ▸ mod8))
  have hk' : 0<k := by
    by_contra! bad
    have k0 : k=0 := by omega
    simp [k0] at hk
    omega
  have neq : r≠i ∨ r≠j := by
    by_contra! e
    obtain ⟨rfl,rfl⟩ := e
    exact hj (by omega)
  have ne : r*k≠i*k ∨ r*k≠j*k ∨ i*k≠j*k := by
    simpa [Nat.mul_left_inj hk'.ne'] using neq.imp_right Or.inl
  have qq : 2*(3*p^2*k^2)=6*s^2 := by rw [hk]; ring
  rw [← qq]
  apply two_diagonal (r:=r*k) (s:=i*k) (t:=j*k) _ (by positivity) (by positivity) (by positivity) ne
  rw [←h]; ring

lemma all_six {n : ℕ} (hn : n%16=6) (big : 6<n) : 1<a n := by
  let m := n/2
  have hm : n=2*m := by dsimp [m]; omega
  have md : m%8=3 := by omega
  obtain ⟨r,s,t,h⟩ := ternary m (by omega) (by omega)
  obtain ⟨rr,ss,tt⟩ := positive_three h (by rintro ⟨b,c,bc⟩; exact no_binary_three b c (bc ▸ md))
  by_cases e : r=s ∧ r=t
  · obtain ⟨rfl,rfl⟩ := e
    have e₁ : n=6*r^2 := by omega
    have e₂ : r%2=1 := by
      by_contra! bad
      obtain ⟨k,hk⟩ : ∃ k, r=2*k := ⟨r/2,by omega⟩
      rw [hk] at e₁
      have : n=24*k^2 := by rw [e₁]; ring
      omega
    simpa only [e₁] using square_triple e₂ (by rintro rfl; omega)
  · rw [hm]
    exact two_diagonal h rr ss tt (by tauto)

lemma nonbinary {n : ℕ} (hn : n%4=2) (hc : n%16≠14)
    (nb : ¬∃ i j : ℕ, i^2+j^2=n/2) (big : 6<n) : 1<a n := by
  let m := n/2
  have hm : n=2*m := by dsimp [m]; omega
  obtain ⟨r,s,t,h⟩ := ternary m (by omega) (by omega)
  obtain ⟨rr,ss,tt⟩ := positive_three h nb
  by_cases e : r=s ∧ r=t
  · obtain ⟨rfl,rfl⟩ := e
    apply all_six _ big
    have e₁ : n=6*r^2 := by omega
    have e₂ : r%2=1 := by
      by_contra! bad
      obtain ⟨k,hk⟩ : ∃ k, r=2*k := ⟨r/2,by omega⟩
      rw [hk] at e₁
      have : n=24*k^2 := by rw [e₁]; ring
      omega
    have := odd_square e₂
    omega
  · rw [hm]
    exact two_diagonal h rr ss tt (by tauto)
end SunRep
namespace SunRep
open OMA.S_oeis_a273134

lemma odd_layout (m a b c : ℕ) (hm : m%2=1) (h : a^2+b^2+c^2=2*m) :
    (a%2=0 ∧ b%2=1 ∧ c%2=1) ∨ (b%2=0 ∧ a%2=1 ∧ c%2=1) ∨
    (c%2=0 ∧ a%2=1 ∧ b%2=1) := by
  have par (t : ℕ) : (t%2=0 ∧ t^2%4=0) ∨ (t%2=1 ∧ t^2%4=1) := by
    rw [Nat.pow_mod]
    have : t%4<4 := Nat.mod_lt _ (by decide)
    interval_cases e : t%4 <;> omega
  rcases par a with ha|ha <;> rcases par b with hb|hb <;> rcases par c with hc|hc <;> omega

lemma pos_odd {n : ℕ} (hn : n%2=1) : 0<a n := by
  obtain ⟨a,b,c,h⟩ := ternary (2*n) (by omega) (by omega)
  have make (i j k : ℕ) (he : i^2+j^2+k^2=2*n) (hi : i%2=0) (hj : j%2=1) (hk : k%2=1) :
      0<OMA.S_oeis_a273134.a n := by
    obtain ⟨r,er⟩ : ∃ r, i=2*r := ⟨i/2,by omega⟩
    obtain ⟨s,es⟩ : ∃ s, j=2*s+1 := ⟨j/2,by omega⟩
    obtain ⟨t,et⟩ : ∃ t, k=2*t+1 := ⟨k/2,by omega⟩
    rw [er,es,et] at he
    by_cases e : s≤t
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le e
      exact pos_of (diag (n:=n) (x:=r) (y:=q) (z:=s+(s+q)+1) (by omega) (by nlinarith only [he]))
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ s by omega)
      exact pos_of (diag (n:=n) (x:=r) (y:=q) (z:=t+(t+q)+1) (by omega) (by nlinarith only [he]))
  rcases odd_layout _ _ _ _ hn h with ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩
  · exact make a b c h e f g
  · exact make b a c (by omega) e f g
  · exact make c a b (by omega) e f g

lemma pos_even {n : ℕ} (hn : n%4=2) (hc : n%16≠14) : 0<a n := by
  let m := n/2
  have hm : n=2*m := by dsimp [m]; omega
  obtain ⟨r,s,t,h⟩ := ternary m (by omega) (by omega)
  by_cases sq : ∃ k : ℕ, k^2=m
  · obtain ⟨k,he⟩ := sq
    have nz : 0<k := by
      by_contra! bad
      have hk : k=0 := by omega
      rw [hk] at he
      norm_num at he
      omega
    apply pos_of (x:=k) (y:=0) (z:=k) (w:=0)
    exact ⟨nz,⟨15*k,by ring⟩,by simp; omega⟩
  · have go (i j k : ℕ) (eqn : i^2+j^2+k^2=m) (hp : 0<j) (hq : 0<k) : 0<a n := by
      obtain ⟨y,z,p⟩ := from_three i j k hp hq
      rw [eqn,←hm] at p
      exact pos_of p
    by_cases rr : r=0 <;> by_cases ss : s=0 <;> by_cases tt : t=0
    all_goals first
      | exact go r s t h (by omega) (by omega)
      | exact go s r t (by omega) (by omega) (by omega)
      | exact go t r s (by omega) (by omega) (by omega)
      | exact False.elim (sq ⟨r,by simpa [*] using h⟩)
      | exact False.elim (sq ⟨s,by simpa [*] using h⟩)
      | exact False.elim (sq ⟨t,by simpa [*] using h⟩)
end SunRep
namespace SunPrimitive

lemma quaternion {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℕ, a^2+b^2+c^2+d^2=p ∧ a*b+c*d≠0 := by
  have ns (t : ℕ) : t^2 ≠ p := by
    intro ht
    have dv : t ∣ p := ⟨t,by rw [← ht,pow_two]⟩
    rcases (Nat.dvd_prime hp).mp dv with e | e
    · subst t; simp [hp.ne_one.symm] at ht
    · subst t; nlinarith [hp.two_le]
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have pairs : a*b+c*d≠0 ∨ a*c+b*d≠0 ∨ a*d+b*c≠0 := by
    by_contra! no
    obtain ⟨h₁,h₂,h₃⟩ := no
    simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero] at h₁ h₂ h₃
    rcases h₁ with ⟨h1,h2⟩
    rcases h₂ with ⟨h3,h4⟩
    rcases h₃ with ⟨h5,h6⟩
    rcases h1 with e|e <;> rcases h2 with f|f <;> rcases h3 with g|g <;> rcases h4 with i|i <;>
      rcases h5 with j|j <;> rcases h6 with k|k <;> simp_all [hp.ne_zero.symm]
  rcases pairs with h'|h'|h'
  · exact ⟨a,b,c,d,h,h'⟩
  · exact ⟨a,c,b,d,by omega,h'⟩
  · exact ⟨a,d,b,c,by omega,h'⟩

lemma odd_prime_ne_two_dvd {p : ℕ} (hp : p.Prime) (ho : p%2=1) : ¬p∣2 := by
  intro dv
  have := Nat.le_of_dvd (by decide : 0<2) dv
  have := hp.two_le
  omega

lemma rotate {p M : ℕ} (hp : p.Prime) (ho : p%2=1) (r s t : ℕ)
    (h : r^2+s^2+t^2=M) (hs : ¬p∣s) :
    ∃ i j k : ℕ, i^2+j^2+k^2=p^2*M ∧ ¬p∣k := by
  obtain ⟨a,b,c,d,hp',hc⟩ := quaternion hp
  have hn : 2*(c*d+a*b) ≤ p := by
    have s₁ : 2*(a*b)≤a^2+b^2 := by
      have i : 2*((a:ℤ)*b)≤(a:ℤ)^2+(b:ℤ)^2 := by nlinarith only [sq_nonneg ((a:ℤ)-b)]
      exact_mod_cast i
    have s₂ : 2*(c*d)≤c^2+d^2 := by
      have i : 2*((c:ℤ)*d)≤(c:ℤ)^2+(d:ℤ)^2 := by nlinarith only [sq_nonneg ((c:ℤ)-d)]
      exact_mod_cast i
    omega
  have lt : 2*(c*d+a*b)<p := by omega
  have kn : ¬p∣2*(c*d+a*b) := fun eqn => (not_lt_of_ge (Nat.le_of_dvd (by omega) eqn)) lt
  let K : ℤ := 2*((c:ℤ)*d+a*b)
  let W : ℤ := ((a:ℤ)^2-b^2-c^2+d^2)*t
  let U : ℤ := 2*((b:ℤ)*d-a*c)*r
  have kD : ¬(p:ℤ)∣K := by dsimp [K]; exact_mod_cast kn
  have sD : ¬(p:ℤ)∣(s:ℤ) := by exact_mod_cast hs
  have twoD : ¬(p:ℤ)∣2 := by exact_mod_cast odd_prime_ne_two_dvd hp ho
  have ip : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have choose : ∃ q : ℤ, q^2=(s:ℤ)^2 ∧ ¬(p:ℤ)∣(U+K*q+W) := by
    by_cases z : (p:ℤ)∣(U+K*(s:ℤ)+W)
    · refine ⟨-(s:ℤ),by ring,?_⟩
      intro z'
      have pd : (p:ℤ)∣2*(K*(s:ℤ)) := by
        rw [show 2*(K*(s:ℤ))=(U+K*(s:ℤ)+W)-(U+K*(-(s:ℤ))+W) by ring]
        exact dvd_sub z z'
      rcases (ip.dvd_mul.mp pd).resolve_left twoD |> ip.dvd_mul.mp with e|e
      · exact kD e
      · exact sD e
    · exact ⟨(s:ℤ),rfl,z⟩
  obtain ⟨q,hq,nd⟩ := choose
  let X : ℤ := ((a:ℤ)^2+b^2-c^2-d^2)*r+2*(b*c-a*d)*q+2*(b*d+a*c)*t
  let Y : ℤ := 2*((b:ℤ)*c+a*d)*r+(a^2-b^2+c^2-d^2)*q+2*(c*d-a*b)*t
  let Z : ℤ := U+K*q+W
  have norm : X^2+Y^2+Z^2=((a:ℤ)^2+b^2+c^2+d^2)^2*((r:ℤ)^2+q^2+t^2) := by
    dsimp [X,Y,Z,U,K,W]; ring
  have e₁ : (a:ℤ)^2+b^2+c^2+d^2=p := by exact_mod_cast hp'
  have e₂ : (r:ℤ)^2+(s:ℤ)^2+(t:ℤ)^2=M := by exact_mod_cast h
  rw [hq,e₁,e₂] at norm
  refine ⟨X.natAbs,Y.natAbs,Z.natAbs,?_,?_⟩
  · have out : ((X.natAbs^2+Y.natAbs^2+Z.natAbs^2 : ℕ):ℤ)=(p:ℤ)^2*M := by
      push_cast; rwa [sq_abs,sq_abs,sq_abs]
    exact_mod_cast out
  · intro dv
    exact nd (Int.natAbs_dvd_natAbs.mp (by simpa using dv : (p:ℤ).natAbs∣Z.natAbs))

lemma primitive {p M : ℕ} (hp : p.Prime) (ho : p%2=1) (base : ∃ a b c : ℕ, a^2+b^2+c^2=M)
    (nd : ¬p^2∣M) : ∃ i j k : ℕ, i^2+j^2+k^2=p^2*M ∧ ¬p∣k := by
  obtain ⟨r,s,t,h⟩ := base
  by_cases hs : p∣s
  · by_cases hr : p∣r
    · have ht : ¬p∣t := by
        rintro ⟨k,rfl⟩
        obtain ⟨a,rfl⟩ := hr
        obtain ⟨b,rfl⟩ := hs
        exact nd ⟨a^2+b^2+k^2,by rw [←h]; ring⟩
      exact rotate hp ho r t s (by omega) ht
    · exact rotate hp ho s r t (by omega) hr
  · exact rotate hp ho r s t h hs
end SunPrimitive

namespace SunPrimitive
open OMA.S_oeis_a273134 SunRep

lemma solution_of_pos {n : ℕ} (h : 0<a n) :
    ∃ x y z w, P n x y z w := by
  obtain ⟨⟨x,y,z,w⟩,ht⟩ := (Set.ncard_pos (bounded n)).mp h
  exact ⟨x,y,z,w,ht⟩

lemma scale {n k x y z w : ℕ} (hk : 0<k) (h : P n x y z w) :
    P (k^2*n) (k*x) (k*y) (k*z) (k*w) := by
  obtain ⟨lt,⟨v,hv⟩,he⟩ := h
  refine ⟨Nat.mul_lt_mul_of_pos_left lt hk,⟨k*v,?_⟩,?_⟩
  · calc
      _ = k^2*((x+8*y+8*z+15*w)^2+(6*(x+y+z+w))^2) := by ring
      _ = _ := by rw [hv]; ring
  · rw [←he]; ring

lemma monotonic {k : ℕ} (hk : 0<k) (n : ℕ) : a n ≤ a (k^2*n) := by
  unfold a
  refine Set.ncard_le_ncard_of_injOn
    (fun (t : ℕ × ℕ × ℕ × ℕ) => (k*t.1,k*t.2.1,k*t.2.2.1,k*t.2.2.2)) ?_ ?_ (bounded _)
  · rintro ⟨x,y,z,w⟩ h
    exact scale hk h
  · rintro ⟨x,y,z,w⟩ _ ⟨i,j,l,m⟩ _ h
    simpa only [Prod.mk.injEq,Nat.mul_right_inj hk.ne'] using h

lemma separate {p m x y z w : ℕ} (hp : 0<p) (pos : 0<a m)
    (pr : P (p^2*m) x y z w) (nd : ¬(p∣x ∧ p∣y ∧ p∣z ∧ p∣w)) : 1<a (p^2*m) := by
  obtain ⟨a,b,c,d,h⟩ := solution_of_pos pos
  refine (Set.one_lt_ncard (bounded _)).mpr ⟨(x,y,z,w),pr,(p*a,p*b,p*c,p*d),scale hp h,?_⟩
  intro eqn
  simp only [Prod.mk.injEq] at eqn
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eqn
  exact nd ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

lemma odd_primitive {p n : ℕ} (ho : n%2=1) (a b c : ℕ) (h : a^2+b^2+c^2=2*n)
    (nd : ¬(p∣a ∧ p∣b ∧ p∣c)) : ∃ x y z, P n x y z x ∧ ¬(p∣x ∧ p∣y ∧ p∣z) := by
  have make (i j k : ℕ) (he : i^2+j^2+k^2=2*n) (hi : i%2=0) (hj : j%2=1) (hk : k%2=1)
      (non : ¬(p∣i ∧ p∣j ∧ p∣k)) : ∃ x y z, P n x y z x ∧ ¬(p∣x ∧ p∣y ∧ p∣z) := by
    obtain ⟨r,er⟩ : ∃ r, i=2*r := ⟨i/2,by omega⟩
    obtain ⟨s,es⟩ : ∃ s, j=2*s+1 := ⟨j/2,by omega⟩
    obtain ⟨t,et⟩ : ∃ t, k=2*t+1 := ⟨k/2,by omega⟩
    rw [er,es,et] at he
    by_cases e : s≤t
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le e
      refine ⟨r,q,s+(s+q)+1,diag (by omega) (by nlinarith only [he]),?_⟩
      rintro ⟨dv,dq,ds⟩
      apply non
      refine ⟨er ▸ dvd_mul_of_dvd_right dv 2,?_,?_⟩
      · simpa [show s+(s+q)+1-q=j by omega] using Nat.dvd_sub ds dq
      · simpa [show s+(s+q)+1+q=k by omega] using dvd_add ds dq
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ s by omega)
      refine ⟨r,q,t+(t+q)+1,diag (by omega) (by nlinarith only [he]),?_⟩
      rintro ⟨dv,dq,ds⟩
      apply non
      refine ⟨er ▸ dvd_mul_of_dvd_right dv 2,?_,?_⟩
      · simpa [show t+(t+q)+1+q=j by omega] using dvd_add ds dq
      · simpa [show t+(t+q)+1-q=k by omega] using Nat.dvd_sub ds dq
  rcases odd_layout _ _ _ _ ho h with ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩
  · exact make a b c h e f g nd
  · exact make b a c (by omega) e f g (by tauto)
  · exact make c a b (by omega) e f g (by tauto)

lemma even_primitive {p m : ℕ} (hp : p.Prime) (ho : p%2=1) (a b c : ℕ)
    (he : a^2+b^2+c^2=p^2*m) (nd : ¬(p∣a ∧ p∣b ∧ p∣c)) :
    ∃ x y z, P (2*(p^2*m)) x y z x ∧ ¬(p∣x ∧ p∣y ∧ p∣z) := by
  have keep (i j k : ℕ) (h : i^2+j^2+k^2=p^2*m) (hj : 0<j) (hk : 0<k)
      (non : ¬(p∣i ∧ p∣j ∧ p∣k)) :
      ∃ x y z, P (2*(p^2*m)) x y z x ∧ ¬(p∣x ∧ p∣y ∧ p∣z) := by
    have getback (q : ℕ) (d : p∣2*q) := (hp.dvd_mul.mp d).resolve_left (odd_prime_ne_two_dvd hp ho)
    by_cases e : j≤k
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le e
      refine ⟨i,q,j+(j+q),diag (by omega) (by rw [←h]; ring),?_⟩
      rintro ⟨di,dq,ds⟩
      apply non
      refine ⟨di,getback j ?_,getback (j+q) ?_⟩
      · simpa only [show j+(j+q)-q=2*j by omega] using Nat.dvd_sub ds dq
      · simpa only [show j+(j+q)+q=2*(j+q) by omega] using dvd_add ds dq
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
      refine ⟨i,q,k+(k+q),diag (by omega) (by rw [←h]; ring),?_⟩
      rintro ⟨di,dq,ds⟩
      apply non
      refine ⟨di,getback (k+q) ?_,getback k ?_⟩
      · simpa only [show k+(k+q)+q=2*(k+q) by omega] using dvd_add ds dq
      · simpa only [show k+(k+q)-q=2*k by omega] using Nat.dvd_sub ds dq
  have force (v : ℕ) (eqn : v^2=p^2*m) : p∣v := by
    have d : p∣v^2 := by rw [eqn]; exact ⟨p*m,by ring⟩
    exact hp.dvd_of_dvd_pow d
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases hc : c=0
  all_goals first
    | exact keep a b c he (by omega) (by omega) nd
    | exact keep b a c (by omega) (by omega) (by omega) (by tauto)
    | exact keep c a b (by omega) (by omega) (by omega) (by tauto)
    | exact False.elim (nd (by simp [*]; exact force a (by simpa [*] using he)))
    | exact False.elim (nd (by simp [*]; exact force b (by simpa [*] using he)))
    | exact False.elim (nd (by simp [*]; exact force c (by simpa [*] using he)))
    | exact False.elim (nd (by simp [*]))
end SunPrimitive

namespace SunPrimitive
open OMA.S_oeis_a273134 SunRep

lemma scaled_residues {p m : ℕ} (ho : p%2=1) :
    (p^2*m)%8=m%8 ∧ (m%2=0 → (p^2*m)%16=m%16) := by
  have hh := odd_square ho
  refine ⟨by rw [Nat.mul_mod,hh,one_mul,Nat.mod_mod],?_⟩
  intro e
  obtain ⟨k,kk⟩ : ∃ k, p^2=8*k+1 := ⟨p^2/8,by omega⟩
  obtain ⟨j,jj⟩ : ∃ j, m=2*j := ⟨m/2,by omega⟩
  rw [kk,jj,show (8*k+1)*(2*j)=2*j+16*(k*j) by ring]
  omega

lemma square_multiplier {p : ℕ} (hp : p.Prime) (ho : p%2=1) (n : ℕ)
    (dom : n%4≠0) (exc : n%16≠14) (div : p^2∣n) : 1<a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m,hm⟩ := div
    obtain ⟨res8,res16⟩ := scaled_residues (m:=m) ho
    rw [←hm] at res8 res16
    have mdom : m%4≠0 := by omega
    have mex : m%16≠14 := by
      intro e
      have := res16 (by omega)
      omega
    have gt : 1<p^2 := by nlinarith [hp.two_le]
    have lt : m<n := by
      have mt : 0 < m := by omega
      rw [hm]
      nlinarith
    by_cases jd : p^2∣m
    · have old := ih m lt mdom mex jd
      have g := monotonic hp.pos m
      rw [←hm] at g
      omega
    by_cases odd : m%2=1
    · have nt : n%2=1 := by omega
      have ndiv : ¬p^2∣2*m := by
        have cop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (odd_prime_ne_two_dvd hp ho)
        exact fun d => jd ((cop.pow_left 2).dvd_of_dvd_mul_left d)
      obtain ⟨i,j,k,he,dk⟩ := primitive hp ho (ternary (2*m) (by omega) (by omega)) ndiv
      have he' : i^2+j^2+k^2=2*n := by rw [he,hm]; ring
      obtain ⟨x,y,z,h,d⟩ := odd_primitive nt i j k he' (by tauto)
      rw [hm] at h ⊢
      exact separate hp.pos (pos_odd odd) h (by tauto)
    · have me : m%4=2 := by omega
      let M := m/2
      have e : m=2*M := by dsimp [M]; omega
      have nm : ¬p^2∣M := fun dv => jd (e ▸ dvd_mul_of_dvd_right dv 2)
      obtain ⟨i,j,k,he,dk⟩ := primitive hp ho (ternary M (by omega) (by omega)) nm
      obtain ⟨x,y,z,h,d⟩ := even_primitive hp ho i j k he (by tauto)
      have he' : 2*(p^2*M)=p^2*m := by rw [e]; ring
      rw [he'] at h
      rw [hm]
      exact separate hp.pos (pos_even me mex) h (by tauto)

theorem squareful {n : ℕ} (dom : n%4≠0) (exc : n%16≠14) (sq : ¬Squarefree n) : 1<a n := by
  rw [Nat.squarefree_iff_prime_squarefree] at sq
  push Not at sq
  obtain ⟨p,hp,d⟩ := sq
  have ho := hp.eq_two_or_odd.resolve_left (by rintro rfl; norm_num at d; omega)
  exact square_multiplier hp ho n dom exc (by simpa [pow_two] using d)

end SunPrimitive

theorem OMA.solution : OMA.R_oeis_a273134_R2.H3 := by
  intro n big not_four not_fourteen
  constructor
  · by_cases odd : n%2=1
    · exact SunRep.pos_odd odd
    · exact SunRep.pos_even (by omega) not_fourteen
  · rintro (ns|⟨he,nb⟩)
    · exact SunPrimitive.squareful not_four not_fourteen ns
    · exact SunRep.nonbinary he not_fourteen nb (by omega)
