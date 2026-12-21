import OMAReductions.R_mo_469330_R1

/-!
# Harish-Chandra Multiplicity-One Bound for Irreducible Unitary Representations of SL(2, R)

We prove `OMA.R_mo_469330_R1.H3`: for every strongly continuous, topologically irreducible unitary
representation `ρ` of `SL(2, ℝ)` on a complex Hilbert space `H`, and every integer weight `m`,
the `SO(2)`-weight subspace `H_m` has dimension at most `1` (so `n = 2` witnesses the finite
multiplicity bound).

The proof uses the Gelfand-pair method on `(SL(2, ℝ), SO(2))` without Haar measure on `SL(2, ℝ)` or
Lie algebras:
1. Elementary 2x2 Cartan `K A K` decomposition of `SL(2, ℝ)` and the anti-involution
   `σ(g) = J gᵀ J⁻¹` fixing both `SO(2)` and positive diagonal matrices pointwise.
2. Construction of the self-adjoint orthogonal projection `P_m : H →L[ℂ] H` onto the closed
   weight subspace `H_m` via the Bochner interval integral over `[0, 2π]`.
3. Definition of the compressed operators `T_g := P_m ∘ ρ(g)|_{H_m} : H_m →L[ℂ] H_m`, proof that
   `T_{σ(g)} = T_g`, commutativity `T_g T_h = T_h T_g`, and adjoint identity `(T_g)† = T_{g⁻¹}`.
4. Topological irreducibility of the family `{T_g}` on `H_m` deduced from irreducibility of `ρ`.
5. Schur's lemma for commuting self-adjoint operators via the continuous functional calculus `cfc`,
   showing every `T_g` is scalar and therefore `dim H_m ≤ 1`.
-/

namespace OMA.P_mo_469330_R1_H3

open scoped InnerProductSpace
open OMA.S_mo_469330 MeasureTheory

local instance : TopologicalSpace SL2 :=
  TopologicalSpace.induced (fun A : SL2 => (A : Matrix (Fin 2) (Fin 2) ℝ)) inferInstance

/- ### Section 1: Rotations, Diagonals, Anti-Involution, and Cartan KAK Decomposition -/

private lemma sl2_ext {g h : SL2}
    (h00 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    (h01 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1)
    (h10 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0)
    (h11 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1) :
    g = h := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma rotation_zero : S_mo_469330.rotation 0 = 1 := by
  apply sl2_ext <;> simp [S_mo_469330.rotation]

private lemma rotation_add (s t : ℝ) : S_mo_469330.rotation (s + t) = S_mo_469330.rotation s * S_mo_469330.rotation t := by
  apply sl2_ext <;>
    rw [Matrix.SpecialLinearGroup.coe_mul] <;>
    simp [S_mo_469330.rotation, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private lemma rotation_inv (t : ℝ) : (S_mo_469330.rotation t)⁻¹ = S_mo_469330.rotation (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← rotation_add, add_neg_cancel, rotation_zero]

private lemma rotation_periodic (t : ℝ) : S_mo_469330.rotation (t + 2 * Real.pi) = S_mo_469330.rotation t := by
  apply sl2_ext <;>
    simp [S_mo_469330.rotation, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma continuous_rotation : Continuous S_mo_469330.rotation := by
  rw [continuous_induced_rng]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact Real.continuous_cos
  · exact Real.continuous_sin.neg
  · exact Real.continuous_sin
  · exact Real.continuous_cos

private noncomputable def diagMat (r : ℝ) (hr : 0 < r) : SL2 :=
  ⟨!![r, 0; 0, r⁻¹], by
    rw [Matrix.det_fin_two]
    simp [hr.ne']⟩

private noncomputable def sigma (g : SL2) : SL2 :=
  ⟨!![(g : Matrix (Fin 2) (Fin 2) ℝ) 0 0, -((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0);
      -((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1), (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1], by
    rw [Matrix.det_fin_two]
    have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := g.prop
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith⟩

private lemma sigma_mul (g h : SL2) : sigma (g * h) = sigma h * sigma g := by
  apply sl2_ext <;>
    rw [Matrix.SpecialLinearGroup.coe_mul] <;>
    simp [sigma, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sigma_rotation (t : ℝ) : sigma (S_mo_469330.rotation t) = S_mo_469330.rotation t := by
  apply sl2_ext <;> simp [sigma, S_mo_469330.rotation]

private lemma sigma_diagMat (r : ℝ) (hr : 0 < r) : sigma (diagMat r hr) = diagMat r hr := by
  apply sl2_ext <;> simp [sigma, diagMat]

private lemma exists_kak (g : SL2) :
    ∃ (t₁ r : ℝ) (hr : 0 < r) (t₂ : ℝ), g = S_mo_469330.rotation t₁ * diagMat r hr * S_mo_469330.rotation t₂ := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ)
  have hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h := g.prop
    rwa [Matrix.det_fin_two] at h
  set a : ℝ := A 0 0 ^ 2 + A 1 0 ^ 2
  set b : ℝ := A 0 0 * A 0 1 + A 1 0 * A 1 1
  set d : ℝ := A 0 1 ^ 2 + A 1 1 ^ 2
  set z : ℂ := ⟨a - d, 2 * b⟩
  set φ : ℝ := Complex.arg z / 2
  have hz_eq : (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  have hz_re : ‖z‖ * Real.cos (2 * φ) = a - d := by
    have h := congrArg Complex.re hz_eq
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at h
    have h2 : 2 * φ = Complex.arg z := by ring
    rw [h2]
    exact h
  have hz_im : ‖z‖ * Real.sin (2 * φ) = 2 * b := by
    have h := congrArg Complex.im hz_eq
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at h
    have h2 : 2 * φ = Complex.arg z := by ring
    rw [h2]
    exact h
  set B : SL2 := g * S_mo_469330.rotation φ
  set b00 : ℝ := (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b01 : ℝ := (B : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set b10 : ℝ := (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set b11 : ℝ := (B : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hb00 : b00 = A 0 0 * Real.cos φ + A 0 1 * Real.sin φ := by
    simp [b00, B, A, S_mo_469330.rotation, Matrix.mul_apply, Fin.sum_univ_two]
  have hb01 : b01 = -A 0 0 * Real.sin φ + A 0 1 * Real.cos φ := by
    simp [b01, B, A, S_mo_469330.rotation, Matrix.mul_apply, Fin.sum_univ_two]
  have hb10 : b10 = A 1 0 * Real.cos φ + A 1 1 * Real.sin φ := by
    simp [b10, B, A, S_mo_469330.rotation, Matrix.mul_apply, Fin.sum_univ_two]
  have hb11 : b11 = -A 1 0 * Real.sin φ + A 1 1 * Real.cos φ := by
    simp [b11, B, A, S_mo_469330.rotation, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_orth : b00 * b01 + b10 * b11 = 0 := by
    have hcos2 : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := Real.cos_two_mul' φ
    have hsin2 : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
    have hkey : 2 * (b00 * b01 + b10 * b11) =
        (2 * b) * Real.cos (2 * φ) - (a - d) * Real.sin (2 * φ) := by
      rw [hb00, hb01, hb10, hb11, hcos2, hsin2]
      dsimp only [a, b, d]
      ring
    rw [← hz_im, ← hz_re] at hkey
    linarith
  have hB_det : b00 * b11 - b01 * b10 = 1 := by
    have h := B.prop
    rwa [Matrix.det_fin_two] at h
  set lam1 : ℝ := b00 ^ 2 + b10 ^ 2
  set lam2 : ℝ := b01 ^ 2 + b11 ^ 2
  have hlam_prod : lam1 * lam2 = 1 := by
    have hid : lam1 * lam2 = (b00 * b11 - b01 * b10) ^ 2 + (b00 * b01 + b10 * b11) ^ 2 := by
      dsimp only [lam1, lam2]; ring
    rw [hid, hB_det, hB_orth]
    norm_num
  have hlam1_nonneg : 0 ≤ lam1 := by dsimp only [lam1]; positivity
  have hlam1_pos : 0 < lam1 := lt_of_le_of_ne hlam1_nonneg (fun h => by rw [← h, zero_mul] at hlam_prod; norm_num at hlam_prod)
  set r : ℝ := Real.sqrt lam1
  have hr : 0 < r := Real.sqrt_pos.mpr hlam1_pos
  have hr_sq : r ^ 2 = lam1 := Real.sq_sqrt hlam1_nonneg
  have hlam2_eq : lam2 = (r ^ 2)⁻¹ := by
    rw [hr_sq]
    exact eq_inv_of_mul_eq_one_right hlam_prod
  set u0 : ℝ := b00 * r⁻¹
  set u1 : ℝ := b10 * r⁻¹
  set v0 : ℝ := b01 * r
  set v1 : ℝ := b11 * r
  have hu_sq : u0 ^ 2 + u1 ^ 2 = 1 := by
    have h : u0 ^ 2 + u1 ^ 2 = lam1 * (r ^ 2)⁻¹ := by dsimp only [u0, u1, lam1]; ring
    rw [h, hr_sq, mul_inv_cancel₀ hlam1_pos.ne']
  have hv_sq : v0 ^ 2 + v1 ^ 2 = 1 := by
    have h : v0 ^ 2 + v1 ^ 2 = lam2 * r ^ 2 := by dsimp only [v0, v1, lam2]; ring
    rw [h, hlam2_eq, inv_mul_cancel₀ (pow_pos hr 2).ne']
  have huv_det : u0 * v1 - v0 * u1 = 1 := by
    have h : u0 * v1 - v0 * u1 = (b00 * b11 - b01 * b10) * (r⁻¹ * r) := by
      dsimp only [u0, u1, v0, v1]; ring
    rw [h, hB_det, inv_mul_cancel₀ hr.ne', mul_one]
  have hsum_sq : (v0 + u1) ^ 2 + (v1 - u0) ^ 2 = 0 := by
    linear_combination hv_sq + hu_sq - 2 * huv_det
  have hv0_sq : (v0 + u1) ^ 2 = 0 := by
    have h1 : 0 ≤ (v0 + u1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (v1 - u0) ^ 2 := sq_nonneg _
    linarith
  have hv1_sq : (v1 - u0) ^ 2 = 0 := by linarith
  have hv0_eq : v0 = -u1 := by linarith [sq_eq_zero_iff.mp hv0_sq]
  have hv1_eq : v1 = u0 := by linarith [sq_eq_zero_iff.mp hv1_sq]
  set w : ℂ := ⟨u0, u1⟩
  have hw_norm : ‖w‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change Real.sqrt (u0 ^ 2 + u1 ^ 2) = 1
    rw [hu_sq, Real.sqrt_one]
  set t₁ : ℝ := Complex.arg w
  have hw_eq : Complex.exp ((t₁ : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have hcos_t1 : Real.cos t₁ = u0 := by
    have h := congrArg Complex.re hw_eq
    simpa [Complex.exp_ofReal_mul_I_re, w] using h
  have hsin_t1 : Real.sin t₁ = u1 := by
    have h := congrArg Complex.im hw_eq
    simpa [Complex.exp_ofReal_mul_I_im, w] using h
  refine ⟨t₁, r, hr, -φ, ?_⟩
  have hB_eq : B = S_mo_469330.rotation t₁ * diagMat r hr := by
    apply sl2_ext
    · change b00 = (↑(S_mo_469330.rotation t₁ * diagMat r hr) : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simp only [S_mo_469330.rotation, diagMat, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
      rw [hcos_t1]
      dsimp only [u0]
      field_simp [hr.ne']
    · change b01 = (↑(S_mo_469330.rotation t₁ * diagMat r hr) : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simp only [S_mo_469330.rotation, diagMat, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
      rw [hsin_t1, ← neg_eq_iff_eq_neg.mpr hv0_eq]
      dsimp only [v0]
      field_simp [hr.ne']
    · change b10 = (↑(S_mo_469330.rotation t₁ * diagMat r hr) : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simp only [S_mo_469330.rotation, diagMat, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
      rw [hsin_t1]
      dsimp only [u1]
      field_simp [hr.ne']
    · change b11 = (↑(S_mo_469330.rotation t₁ * diagMat r hr) : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simp only [S_mo_469330.rotation, diagMat, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
      rw [hcos_t1, ← hv1_eq]
      dsimp only [v1]
      field_simp [hr.ne']
  calc g = g * 1 := (mul_one g).symm
    _ = g * (S_mo_469330.rotation φ * S_mo_469330.rotation (-φ)) := by rw [← rotation_add, add_neg_cancel, rotation_zero]
    _ = B * S_mo_469330.rotation (-φ) := by rw [mul_assoc]
    _ = S_mo_469330.rotation t₁ * diagMat r hr * S_mo_469330.rotation (-φ) := by rw [hB_eq]

/- ### Section 2: Unitarity, Weight Subspace, and Orthogonal Weight Projection -/

section NormedRep

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable (ρ : SL2 →* (H ≃L[ℂ] H))

private lemma rho_mul (g h : SL2) (v : H) : ρ (g * h) v = ρ g (ρ h v) := by
  rw [map_mul]
  rfl

private lemma rho_one (v : H) : ρ 1 v = v := by
  rw [map_one]
  rfl

private lemma rho_norm (hiso : ∀ g, Isometry (ρ g)) (g : SL2) (v : H) : ‖ρ g v‖ = ‖v‖ :=
  (hiso g).norm_map_of_map_zero (map_zero (ρ g)) v

private def weightSubspace (m : ℤ) : Submodule ℂ H where
  carrier := { v : H | hasWeight ρ m v }
  zero_mem' := fun t => by simp
  add_mem' := fun {x y} hx hy t => by
    change ρ (S_mo_469330.rotation t) (x + y) =
      Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) • (x + y)
    rw [map_add, hx t, hy t, smul_add]
  smul_mem' := fun c {x} hx t => by
    change ρ (S_mo_469330.rotation t) (c • x) =
      Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) • (c • x)
    rw [map_smul, hx t, smul_comm]

private lemma weightSubspace_isClosed (m : ℤ) :
    IsClosed (weightSubspace ρ m : Set H) := by
  have hset : (weightSubspace ρ m : Set H) =
      ⋂ t : ℝ, (((ρ (S_mo_469330.rotation t)).toContinuousLinearMap -
        Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ H).ker : Set H) := by
    ext v
    simp only [SetLike.mem_coe, weightSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, hasWeight, Set.mem_iInter, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, sub_eq_zero]
  rw [hset]
  exact isClosed_iInter fun t =>
    ((ρ (S_mo_469330.rotation t)).toContinuousLinearMap -
      Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ H).isClosed_ker

private noncomputable def weightIntegrand (m : ℤ) (v : H) (t : ℝ) : H :=
  Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) • ρ (S_mo_469330.rotation t) v

private lemma continuous_weightIntegrand (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (m : ℤ) (v : H) : Continuous (weightIntegrand ρ m v) := by
  have h1 : Continuous (fun t : ℝ => Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have h2 : Continuous (fun t : ℝ => ρ (S_mo_469330.rotation t) v) :=
    hc.comp (continuous_rotation.prodMk continuous_const)
  exact h1.smul h2

private lemma periodic_weightIntegrand (m : ℤ) (v : H) :
    Function.Periodic (weightIntegrand ρ m v) (2 * Real.pi) := by
  intro t
  unfold weightIntegrand
  rw [rotation_periodic]
  have hexp : Complex.exp (-(m : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) := by
    have hsplit : -(m : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (-(m : ℂ) * (t : ℂ) * Complex.I) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

private lemma norm_exp_neg_mul_I (m : ℤ) (t : ℝ) :
    ‖Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
  have h : -(m : ℂ) * (t : ℂ) * Complex.I = (((-(m : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private noncomputable def weightProjFun (m : ℤ) (v : H) : H :=
  (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) • ∫ t in (0 : ℝ)..(2 * Real.pi), weightIntegrand ρ m v t

private noncomputable def weightProj (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := weightProjFun ρ m
      map_add' := fun u v => by
        unfold weightProjFun
        have hfun : weightIntegrand ρ m (u + v) =
            fun t => weightIntegrand ρ m u t + weightIntegrand ρ m v t := by
          ext t
          simp [weightIntegrand, map_add, smul_add]
        rw [hfun, intervalIntegral.integral_add
          ((continuous_weightIntegrand ρ hc m u).intervalIntegrable _ _)
          ((continuous_weightIntegrand ρ hc m v).intervalIntegrable _ _), smul_add]
      map_smul' := fun c v => by
        unfold weightProjFun
        have hfun : weightIntegrand ρ m (c • v) = fun t => c • weightIntegrand ρ m v t := by
          ext t
          dsimp only [weightIntegrand]
          rw [map_smul, smul_comm]
        simp only [RingHom.id_apply]
        rw [hfun, intervalIntegral.integral_smul, smul_comm] }
    1
    (fun v => by
      change ‖weightProjFun ρ m v‖ ≤ 1 * ‖v‖
      rw [one_mul]
      unfold weightProjFun
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hbd : ‖∫ t in (0 : ℝ)..(2 * Real.pi), weightIntegrand ρ m v t‖ ≤
          ‖v‖ * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => ?_)
        unfold weightIntegrand
        rw [norm_smul, norm_exp_neg_mul_I, one_mul, rho_norm ρ hiso]
      have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
        rw [sub_zero, abs_of_pos (by positivity)]
      rw [habs] at hbd
      calc (2 * Real.pi)⁻¹ * ‖∫ t in (0 : ℝ)..(2 * Real.pi), weightIntegrand ρ m v t‖
          ≤ (2 * Real.pi)⁻¹ * (‖v‖ * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ‖v‖ := by field_simp [Real.pi_ne_zero])

private lemma weightProj_apply (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (v : H) :
    weightProj ρ hc hiso m v =
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) •
        ∫ t in (0 : ℝ)..(2 * Real.pi), weightIntegrand ρ m v t := rfl

private lemma weightProj_rho_rotation (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (s : ℝ) (v : H) :
    weightProj ρ hc hiso m (ρ (S_mo_469330.rotation s) v) =
      Complex.exp ((m : ℂ) * (s : ℂ) * Complex.I) • weightProj ρ hc hiso m v := by
  rw [weightProj_apply, weightProj_apply]
  have hfun : weightIntegrand ρ m (ρ (S_mo_469330.rotation s) v) =
      fun t => Complex.exp ((m : ℂ) * (s : ℂ) * Complex.I) •
        weightIntegrand ρ m v (t + s) := by
    ext t
    simp only [weightIntegrand, ← rho_mul, ← rotation_add, smul_smul]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun, intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_add_right (f := weightIntegrand ρ m v) s,
    zero_add, add_comm (2 * Real.pi) s,
    (periodic_weightIntegrand ρ m v).intervalIntegral_add_eq s 0, zero_add, smul_comm]

private lemma weightProj_eq_self [CompleteSpace H]
    (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) {v : H} (hv : v ∈ weightSubspace ρ m) :
    weightProj ρ hc hiso m v = v := by
  rw [weightProj_apply]
  have hfun : weightIntegrand ρ m v = fun _ => v := by
    ext t
    unfold weightIntegrand
    rw [hv t, smul_smul, ← Complex.exp_add]
    have hzero : -(m : ℂ) * (t : ℂ) * Complex.I + (m : ℂ) * (t : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero, one_smul]
  rw [hfun, intervalIntegral.integral_const, sub_zero]
  have hsmul : (2 * Real.pi : ℝ) • v = ((2 * Real.pi : ℝ) : ℂ) • v :=
    (algebraMap_smul ℂ (2 * Real.pi) v).symm
  rw [hsmul, smul_smul]
  have hmul : (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    norm_cast
    exact inv_mul_cancel₀ (by positivity)
  rw [hmul, one_smul]

end NormedRep

section InnerRep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (ρ : SL2 →* (H ≃L[ℂ] H))

private lemma rho_inner (hiso : ∀ g, Isometry (ρ g)) (g : SL2) (u v : H) :
    ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ := by
  let U : H →ₗᵢ[ℂ] H := ⟨(ρ g).toLinearMap, fun x => rho_norm ρ hiso g x⟩
  exact U.inner_map_map u v

private lemma rho_inner_left (hiso : ∀ g, Isometry (ρ g)) (g : SL2) (u v : H) :
    ⟪ρ g u, v⟫_ℂ = ⟪u, ρ g⁻¹ v⟫_ℂ := by
  have h := rho_inner ρ hiso g u (ρ g⁻¹ v)
  rw [← rho_mul, mul_inv_cancel, rho_one] at h
  exact h

private lemma rho_inner_right (hiso : ∀ g, Isometry (ρ g)) (g : SL2) (u v : H) :
    ⟪u, ρ g v⟫_ℂ = ⟪ρ g⁻¹ u, v⟫_ℂ := by
  have h := rho_inner_left ρ hiso g⁻¹ u v
  rw [inv_inv] at h
  exact h.symm

end InnerRep

section HilbertRep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ρ : SL2 →* (H ≃L[ℂ] H))

private lemma rho_rotation_weightProj (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (s : ℝ) (v : H) :
    ρ (S_mo_469330.rotation s) (weightProj ρ hc hiso m v) =
      Complex.exp ((m : ℂ) * (s : ℂ) * Complex.I) • weightProj ρ hc hiso m v := by
  rw [weightProj_apply, map_smul]
  have hcomm := (((ρ (S_mo_469330.rotation s)).toContinuousLinearMap).restrictScalars ℝ).intervalIntegral_comp_comm
    ((continuous_weightIntegrand ρ hc m v).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  change (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) •
      (((ρ (S_mo_469330.rotation s)).toContinuousLinearMap).restrictScalars ℝ)
        (∫ t in (0 : ℝ)..(2 * Real.pi), weightIntegrand ρ m v t) = _
  rw [← hcomm]
  have hfun : (fun t => (((ρ (S_mo_469330.rotation s)).toContinuousLinearMap).restrictScalars ℝ) (weightIntegrand ρ m v t)) =
      fun t => Complex.exp ((m : ℂ) * (s : ℂ) * Complex.I) •
        weightIntegrand ρ m v (t + s) := by
    ext t
    change ρ (S_mo_469330.rotation s) (weightIntegrand ρ m v t) = _
    dsimp only [weightIntegrand]
    rw [map_smul, ← rho_mul, ← rotation_add, add_comm s t, smul_smul]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun, intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_add_right (f := weightIntegrand ρ m v) s,
    zero_add, add_comm (2 * Real.pi) s,
    (periodic_weightIntegrand ρ m v).intervalIntegral_add_eq s 0, zero_add, smul_comm]

private lemma weightProj_mem (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (v : H) :
    weightProj ρ hc hiso m v ∈ weightSubspace ρ m :=
  fun s => rho_rotation_weightProj ρ hc hiso m s v

private lemma inner_weightProj_left (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (u v : H) :
    ⟪weightProj ρ hc hiso m u, v⟫_ℂ = ⟪u, weightProj ρ hc hiso m v⟫_ℂ := by
  have hinner_right : ∀ x y : H,
      ⟪x, weightProj ρ hc hiso m y⟫_ℂ =
        (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) * ⟪x, ρ (S_mo_469330.rotation t) y⟫_ℂ := by
    intro x y
    rw [weightProj_apply, inner_smul_right]
    congr 1
    have hcomm := ((innerSL ℂ x).restrictScalars ℝ).intervalIntegral_comp_comm
      ((continuous_weightIntegrand ρ hc m y).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    change (∫ t in (0 : ℝ)..(2 * Real.pi), ⟪x, weightIntegrand ρ m y t⟫_ℂ) =
      ⟪x, ∫ t in (0 : ℝ)..(2 * Real.pi), weightIntegrand ρ m y t⟫_ℂ at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    dsimp only [weightIntegrand]
    rw [inner_smul_right]
  rw [← inner_conj_symm (weightProj ρ hc hiso m u) v, hinner_right u v, hinner_right v u,
    map_mul]
  have hreal_conj : starRingEnd ℂ (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) =
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [hreal_conj]
  congr 1
  have hint_vu : IntervalIntegrable
      (fun t => Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) * ⟪v, ρ (S_mo_469330.rotation t) u⟫_ℂ)
      volume 0 (2 * Real.pi) := by
    have hcont : Continuous
        (fun t => innerSL ℂ v (weightIntegrand ρ m u t)) :=
      (innerSL ℂ v).continuous.comp (continuous_weightIntegrand ρ hc m u)
    simpa [innerSL_apply_apply, weightIntegrand, inner_smul_right] using
      hcont.intervalIntegrable 0 (2 * Real.pi)
  have hconj_int :
      starRingEnd ℂ (∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) * ⟪v, ρ (S_mo_469330.rotation t) u⟫_ℂ) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) *
          ⟪v, ρ (S_mo_469330.rotation t) u⟫_ℂ) := by
    simpa using (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_vu).symm
  rw [hconj_int]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun t => Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) * ⟪u, ρ (S_mo_469330.rotation t) v⟫_ℂ)
    (a := 0) (b := 2 * Real.pi) (2 * Real.pi)
  rw [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  rw [map_mul, inner_conj_symm]
  have hexp_sub : Complex.exp (-(m : ℂ) * ((2 * Real.pi - s : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.exp (-(m : ℂ) * (s : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]
    have hsplit : -(m : ℂ) * ((2 * Real.pi - s : ℝ) : ℂ) * Complex.I =
        starRingEnd ℂ (-(m : ℂ) * (s : ℂ) * Complex.I) +
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hrot_sub : S_mo_469330.rotation (2 * Real.pi - s) = (S_mo_469330.rotation s)⁻¹ := by
    rw [rotation_inv]
    have h : 2 * Real.pi - s = (-s) + 2 * Real.pi := by ring
    rw [h, rotation_periodic]
  rw [hexp_sub, hrot_sub, rho_inner_right ρ hiso, inv_inv]

/- ### Section 3: Compressed Operators `T_g`, Commutativity, and Adjoints -/

private noncomputable def compOp (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (g : SL2) :
    weightSubspace ρ m →L[ℂ] weightSubspace ρ m :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨weightProj ρ hc hiso m (ρ g u.1), weightProj_mem ρ hc hiso m _⟩
      map_add' := fun u v => by
        ext
        simp [map_add]
      map_smul' := fun c u => by
        ext
        simp [map_smul] }
    1
    (fun u => by
      change ‖weightProj ρ hc hiso m (ρ g u.1)‖ ≤ 1 * ‖u.1‖
      rw [one_mul]
      have h1 : ‖weightProj ρ hc hiso m (ρ g u.1)‖ ≤ 1 * ‖ρ g u.1‖ := by
        simpa using (weightProj ρ hc hiso m).le_opNorm (ρ g u.1) |> fun h =>
          h.trans (mul_le_mul_of_nonneg_right
            (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _))
      rwa [one_mul, rho_norm ρ hiso] at h1)

private lemma compOp_coe (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (g : SL2) (u : weightSubspace ρ m) :
    (compOp ρ hc hiso m g u : H) = weightProj ρ hc hiso m (ρ g u.1) := rfl

private lemma compOp_rotation_left (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (s : ℝ) (g : SL2) (u : weightSubspace ρ m) :
    compOp ρ hc hiso m (S_mo_469330.rotation s * g) u =
      Complex.exp ((m : ℂ) * (s : ℂ) * Complex.I) • compOp ρ hc hiso m g u := by
  ext
  simp only [compOp_coe, Submodule.coe_smul_of_tower, rho_mul]
  exact weightProj_rho_rotation ρ hc hiso m s (ρ g u.1)

private lemma compOp_rotation_right (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (g : SL2) (s : ℝ) (u : weightSubspace ρ m) :
    compOp ρ hc hiso m (g * S_mo_469330.rotation s) u =
      Complex.exp ((m : ℂ) * (s : ℂ) * Complex.I) • compOp ρ hc hiso m g u := by
  ext
  simp only [compOp_coe, Submodule.coe_smul_of_tower, rho_mul, u.2 s, map_smul]

private lemma compOp_sigma (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (g : SL2) :
    compOp ρ hc hiso m (sigma g) = compOp ρ hc hiso m g := by
  obtain ⟨t₁, r, hr, t₂, rfl⟩ := exists_kak g
  ext u
  have hsig : sigma (S_mo_469330.rotation t₁ * diagMat r hr * S_mo_469330.rotation t₂) =
      S_mo_469330.rotation t₂ * diagMat r hr * S_mo_469330.rotation t₁ := by
    rw [sigma_mul, sigma_mul, sigma_rotation, sigma_diagMat, sigma_rotation, mul_assoc]
  rw [hsig, compOp_rotation_right, compOp_rotation_left,
    compOp_rotation_right, compOp_rotation_left, smul_comm]

private lemma compOp_mul_integral (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (g h : SL2) (u : weightSubspace ρ m) :
    ((compOp ρ hc hiso m g * compOp ρ hc hiso m h) u : H) =
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) •
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) •
            (compOp ρ hc hiso m (g * S_mo_469330.rotation t * h) u : H) := by
  change weightProj ρ hc hiso m (ρ g (weightProj ρ hc hiso m (ρ h u.1))) = _
  let L : H →L[ℝ] H := ((weightProj ρ hc hiso m).comp (ρ g).toContinuousLinearMap).restrictScalars ℝ
  change L (weightProj ρ hc hiso m (ρ h u.1)) = _
  rw [weightProj_apply]
  have hsmul : L ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) •
      ∫ t in (0 : ℝ)..(2 * Real.pi), weightIntegrand ρ m (ρ h u.1) t) =
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) •
      L (∫ t in (0 : ℝ)..(2 * Real.pi), weightIntegrand ρ m (ρ h u.1) t) :=
    ((weightProj ρ hc hiso m).comp (ρ g).toContinuousLinearMap).map_smul _ _
  rw [hsmul]
  congr 1
  have hcomm := L.intervalIntegral_comp_comm
    ((continuous_weightIntegrand ρ hc m (ρ h u.1)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  rw [← hcomm]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  change weightProj ρ hc hiso m (ρ g (weightIntegrand ρ m (ρ h u.1) t)) = _
  dsimp only [weightIntegrand]
  rw [map_smul, map_smul, ← rho_mul, ← rho_mul]
  rfl

private lemma compOp_comm (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) (g h : SL2) :
    Commute (compOp ρ hc hiso m g) (compOp ρ hc hiso m h) := by
  ext u
  rw [compOp_mul_integral ρ hc hiso m g h u]
  have hstep :
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) •
          (compOp ρ hc hiso m (g * S_mo_469330.rotation t * h) u : H)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I) •
          (compOp ρ hc hiso m (sigma h * S_mo_469330.rotation t * sigma g) u : H) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have hsig : sigma (g * S_mo_469330.rotation t * h) = sigma h * S_mo_469330.rotation t * sigma g := by
      rw [sigma_mul, sigma_mul, sigma_rotation, mul_assoc]
    rw [← compOp_sigma ρ hc hiso m (g * S_mo_469330.rotation t * h), hsig]
  rw [hstep, ← compOp_mul_integral ρ hc hiso m (sigma h) (sigma g) u,
    compOp_sigma, compOp_sigma]

private lemma compOp_star (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hiso : ∀ g, Isometry (ρ g)) (m : ℤ) [CompleteSpace (weightSubspace ρ m)] (g : SL2) :
    star (compOp ρ hc hiso m g) = compOp ρ hc hiso m g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  change ⟪weightProj ρ hc hiso m (ρ g⁻¹ u.1), v.1⟫_ℂ =
    ⟪u.1, weightProj ρ hc hiso m (ρ g v.1)⟫_ℂ
  rw [inner_weightProj_left ρ hc hiso m, weightProj_eq_self ρ hc hiso m v.2,
    rho_inner_left ρ hiso, inv_inv, ← inner_weightProj_left ρ hc hiso m,
    weightProj_eq_self ρ hc hiso m u.2]

/- ### Section 4: Topological Irreducibility of `{T_g}` on `H_m` -/

private lemma compOp_irreducible (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hirr : irreducible ρ) (hiso : ∀ g, Isometry (ρ g)) (m : ℤ)
    [CompleteSpace (weightSubspace ρ m)]
    (W : Submodule ℂ (weightSubspace ρ m)) (hW_closed : IsClosed (W : Set (weightSubspace ρ m)))
    (hW_ne : W ≠ ⊥) (hW_inv : ∀ g : SL2, ∀ w ∈ W, compOp ρ hc hiso m g w ∈ W) :
    W = ⊤ := by
  have : CompleteSpace W := hW_closed.completeSpace_coe
  let S : Set H := { x : H | ∃ (g : SL2) (w : weightSubspace ρ m), w ∈ W ∧ x = ρ g w.1 }
  let U : Submodule ℂ H := (Submodule.span ℂ S).topologicalClosure
  have hU_closed : IsClosed (U : Set H) := (Submodule.span ℂ S).isClosed_topologicalClosure
  have hU_inv : ∀ h : SL2, ∀ x ∈ U, ρ h x ∈ U := by
    intro h
    have hpre_closed : IsClosed ((U.comap (ρ h).toLinearMap : Submodule ℂ H) : Set H) :=
      hU_closed.preimage (ρ h).continuous
    have hspan_le : (Submodule.span ℂ S : Set H) ⊆ (U.comap (ρ h).toLinearMap : Set H) := by
      change Submodule.span ℂ S ≤ U.comap (ρ h).toLinearMap
      rw [Submodule.span_le]
      rintro x ⟨g, w, hw, rfl⟩
      change ρ h (ρ g w.1) ∈ U
      rw [← rho_mul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h * g, w, hw, rfl⟩)
    intro x hx
    exact closure_minimal hspan_le hpre_closed hx
  have hU_ne : U ≠ ⊥ := by
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    intro hbot
    have hw_mem : w.1 ∈ U := by
      have h1 : w.1 ∈ S := ⟨1, w, hwW, (rho_one ρ w.1).symm⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span h1)
    rw [hbot, Submodule.mem_bot] at hw_mem
    exact hw0 (Subtype.ext hw_mem)
  have hU_top : U = ⊤ := (hirr U hU_closed hU_inv).resolve_left hU_ne
  have horth_bot : Wᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    let K : Submodule ℂ H := (innerSL ℂ v.1).ker
    have hK_closed : IsClosed (K : Set H) := (innerSL ℂ v.1).isClosed_ker
    have hS_le : (Submodule.span ℂ S : Set H) ⊆ (K : Set H) := by
      change Submodule.span ℂ S ≤ K
      rw [Submodule.span_le]
      rintro x ⟨g, w, hw, rfl⟩
      change ⟪v.1, ρ g w.1⟫_ℂ = 0
      rw [← weightProj_eq_self ρ hc hiso m v.2, inner_weightProj_left ρ hc hiso m]
      have hmem : compOp ρ hc hiso m g w ∈ W := hW_inv g w hw
      have h0 : ⟪compOp ρ hc hiso m g w, v⟫_ℂ = 0 := hv (compOp ρ hc hiso m g w) hmem
      have h0' : ⟪v, compOp ρ hc hiso m g w⟫_ℂ = 0 := by
        rw [← inner_conj_symm, h0, map_zero]
      exact h0'
    have hU_le : (U : Set H) ⊆ (K : Set H) := closure_minimal hS_le hK_closed
    have hv_mem : v.1 ∈ K := hU_le (by rw [hU_top]; exact Submodule.mem_top)
    have hvv : ⟪v.1, v.1⟫_ℂ = 0 := hv_mem
    exact Subtype.ext (inner_self_eq_zero.mp hvv)
  rw [eq_top_iff]
  intro z _
  obtain ⟨y, hy, w, hw, rfl⟩ := W.exists_add_mem_mem_orthogonal z
  rw [horth_bot, Submodule.mem_bot] at hw
  rw [hw, add_zero]
  exact hy

/- ### Section 5: Schur's Lemma via Continuous Functional Calculus and Dimension Bound -/

private lemma hilbert_selfAdjoint_comm_eq_scalar
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {ι : Type*} (T : ι → (E →L[ℂ] E))
    (hT_irr : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → W ≠ ⊥ →
      (∀ i, ∀ w ∈ W, T i w ∈ W) → W = ⊤)
    (S : E →L[ℂ] E) (hS : IsSelfAdjoint S) (hcomm : ∀ i, Commute S (T i)) :
    ∃ r : ℝ, S = algebraMap ℝ (E →L[ℂ] E) r := by
  have : Nontrivial (E →L[ℂ] E) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨⟨1, 0, fun h => hx ?_⟩⟩
    simpa using congrArg (fun A : E →L[ℂ] E => A x) h
  obtain ⟨z, hz⟩ := spectrum.nonempty S
  have hz_re : z = (z.re : ℂ) := hS.mem_spectrum_eq_re hz
  have hr1 : z.re ∈ spectrum ℝ S := by
    rw [spectrum.mem_iff] at hz ⊢
    have hmap : algebraMap ℝ (E →L[ℂ] E) z.re = algebraMap ℂ (E →L[ℂ] E) (z.re : ℂ) :=
      IsScalarTower.algebraMap_apply ℝ ℂ (E →L[ℂ] E) z.re
    rw [hmap, ← hz_re]
    exact hz
  have hspec_eq : ∀ r ∈ spectrum ℝ S, r = z.re := by
    intro r hr
    by_contra hne
    have hsplit : ∀ a b : ℝ, a ∈ spectrum ℝ S → b ∈ spectrum ℝ S → a < b → False := by
      intro a b ha hb hab
      let mid : ℝ := (a + b) / 2
      let φ : ℝ → ℝ := fun t => max 0 (mid - t)
      let ψ : ℝ → ℝ := fun t => max 0 (t - mid)
      have hφ_cont : ContinuousOn φ (spectrum ℝ S) :=
        (continuous_const.max (continuous_const.sub continuous_id)).continuousOn
      have hψ_cont : ContinuousOn ψ (spectrum ℝ S) :=
        (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
      have hφ_ne : cfc φ S ≠ 0 := by
        intro h0
        have heq : cfc φ S = cfc (0 : ℝ → ℝ) S := by rw [h0, cfc_zero]
        have heqOn := eqOn_of_cfc_eq_cfc heq hφ_cont continuousOn_const hS
        have hval := heqOn ha
        simp only [φ, Pi.zero_apply] at hval
        have hpos : 0 < mid - a := by dsimp only [mid]; linarith
        linarith [le_max_right (0 : ℝ) (mid - a)]
      have hψ_ne : cfc ψ S ≠ 0 := by
        intro h0
        have heq : cfc ψ S = cfc (0 : ℝ → ℝ) S := by rw [h0, cfc_zero]
        have heqOn := eqOn_of_cfc_eq_cfc heq hψ_cont continuousOn_const hS
        have hval := heqOn hb
        simp only [ψ, Pi.zero_apply] at hval
        have hpos : 0 < b - mid := by dsimp only [mid]; linarith
        linarith [le_max_right (0 : ℝ) (b - mid)]
      have hmul_zero : cfc φ S * cfc ψ S = 0 := by
        rw [← cfc_mul φ ψ S hφ_cont hψ_cont]
        have hpt : (fun t => φ t * ψ t) = (0 : ℝ → ℝ) := by
          ext t
          simp only [φ, ψ, Pi.zero_apply]
          rcases le_total t mid with ht | ht
          · rw [max_eq_left (by linarith : t - mid ≤ 0), mul_zero]
          · rw [max_eq_left (by linarith : mid - t ≤ 0), zero_mul]
        rw [hpt, cfc_zero]
      let W : Submodule ℂ E := (cfc φ S).ker
      have hW_closed : IsClosed (W : Set E) := (cfc φ S).isClosed_ker
      have hW_inv : ∀ i, ∀ w ∈ W, T i w ∈ W := by
        intro i w hw
        change (cfc φ S) (T i w) = 0
        have hc_i : Commute (cfc φ S) (T i) := (hcomm i).cfc_real φ
        have hmul_app : (cfc φ S) (T i w) = T i ((cfc φ S) w) :=
          congrArg (fun A => A w) hc_i.eq
        rw [hmul_app, show (cfc φ S) w = 0 from hw, map_zero]
      have hW_ne : W ≠ ⊥ := by
        have hex : ∃ u : E, (cfc ψ S) u ≠ 0 := by
          by_contra h
          push Not at h
          exact hψ_ne (ContinuousLinearMap.ext h)
        obtain ⟨u, hu⟩ := hex
        intro hbot
        have hmem : (cfc ψ S) u ∈ W := by
          change (cfc φ S) ((cfc ψ S) u) = 0
          exact congrArg (fun A => A u) hmul_zero
        rw [hbot, Submodule.mem_bot] at hmem
        exact hu hmem
      have hW_top : W = ⊤ := hT_irr W hW_closed hW_ne hW_inv
      have hφ_zero : cfc φ S = 0 := by
        ext u
        have hmem : u ∈ W := by rw [hW_top]; exact Submodule.mem_top
        exact hmem
      exact hφ_ne hφ_zero
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsplit r z.re hr hr1 hlt
    · exact hsplit z.re r hr1 hr hgt
  refine ⟨z.re, ?_⟩
  rw [← cfc_id ℝ S hS, ← cfc_const z.re S hS]
  exact cfc_congr (fun r hr => hspec_eq r hr)

private lemma compOp_eq_scalar (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))
    (hirr : irreducible ρ) (hiso : ∀ g, Isometry (ρ g)) (m : ℤ)
    [CompleteSpace (weightSubspace ρ m)] [Nontrivial (weightSubspace ρ m)] (g : SL2) :
    ∃ μ : ℂ, compOp ρ hc hiso m g = μ • (1 : weightSubspace ρ m →L[ℂ] weightSubspace ρ m) := by
  let T := compOp ρ hc hiso m
  let A : weightSubspace ρ m →L[ℂ] weightSubspace ρ m := ((2 : ℂ)⁻¹) • (T g + T g⁻¹)
  let B : weightSubspace ρ m →L[ℂ] weightSubspace ρ m := ((2 * Complex.I : ℂ)⁻¹) • (T g - T g⁻¹)
  have hA_sa : IsSelfAdjoint A := by
    change star (((2 : ℂ)⁻¹) • (T g + T g⁻¹)) = ((2 : ℂ)⁻¹) • (T g + T g⁻¹)
    rw [ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ, map_add,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
    dsimp only [T]
    rw [compOp_star, compOp_star, inv_inv, add_comm]
    congr 1
    simp [map_ofNat]
  have hB_sa : IsSelfAdjoint B := by
    change star (((2 * Complex.I : ℂ)⁻¹) • (T g - T g⁻¹)) = ((2 * Complex.I : ℂ)⁻¹) • (T g - T g⁻¹)
    rw [ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ, map_sub,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
    dsimp only [T]
    rw [compOp_star, compOp_star, inv_inv]
    have hconj : starRingEnd ℂ ((2 * Complex.I : ℂ)⁻¹) = -((2 * Complex.I : ℂ)⁻¹) := by
      simp [map_ofNat, mul_comm]
    rw [hconj, neg_smul, ← smul_neg, neg_sub]
  have hA_comm : ∀ h : SL2, Commute A (T h) := by
    intro h
    rw [Commute, SemiconjBy]
    refine ContinuousLinearMap.ext fun u => ?_
    have h1 : (T g * T h) u = (T h * T g) u :=
      congrArg (fun X => X u) (compOp_comm ρ hc hiso m g h).eq
    have h2 : (T g⁻¹ * T h) u = (T h * T g⁻¹) u :=
      congrArg (fun X => X u) (compOp_comm ρ hc hiso m g⁻¹ h).eq
    change (((2 : ℂ)⁻¹) • (T g (T h u) + T g⁻¹ (T h u))) =
      T h (((2 : ℂ)⁻¹) • (T g u + T g⁻¹ u))
    rw [map_smul, map_add]
    exact congrArg (((2 : ℂ)⁻¹) • ·) (congrArg₂ (· + ·) h1 h2)
  have hB_comm : ∀ h : SL2, Commute B (T h) := by
    intro h
    rw [Commute, SemiconjBy]
    refine ContinuousLinearMap.ext fun u => ?_
    have h1 : (T g * T h) u = (T h * T g) u :=
      congrArg (fun X => X u) (compOp_comm ρ hc hiso m g h).eq
    have h2 : (T g⁻¹ * T h) u = (T h * T g⁻¹) u :=
      congrArg (fun X => X u) (compOp_comm ρ hc hiso m g⁻¹ h).eq
    change (((2 * Complex.I : ℂ)⁻¹) • (T g (T h u) - T g⁻¹ (T h u))) =
      T h (((2 * Complex.I : ℂ)⁻¹) • (T g u - T g⁻¹ u))
    rw [map_smul, map_sub]
    exact congrArg (((2 * Complex.I : ℂ)⁻¹) • ·) (congrArg₂ (· - ·) h1 h2)
  have hT_irr : ∀ W : Submodule ℂ (weightSubspace ρ m),
      IsClosed (W : Set (weightSubspace ρ m)) → W ≠ ⊥ →
      (∀ h, ∀ w ∈ W, T h w ∈ W) → W = ⊤ :=
    compOp_irreducible ρ hc hirr hiso m
  obtain ⟨a, ha⟩ := hilbert_selfAdjoint_comm_eq_scalar T hT_irr A hA_sa hA_comm
  obtain ⟨b, hb⟩ := hilbert_selfAdjoint_comm_eq_scalar T hT_irr B hB_sa hB_comm
  have hT_eq : T g = A + Complex.I • B := by
    refine ContinuousLinearMap.ext fun u => ?_
    change T g u = (2 : ℂ)⁻¹ • (T g u + T g⁻¹ u) +
      Complex.I • ((2 * Complex.I : ℂ)⁻¹ • (T g u - T g⁻¹ u))
    have hI : Complex.I * (2 * Complex.I : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      field_simp [Complex.I_ne_zero]
    rw [smul_smul, hI, smul_add, smul_sub]
    module
  refine ⟨(a : ℂ) + Complex.I * (b : ℂ), ?_⟩
  change T g = _
  rw [hT_eq, ha, hb, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ← algebraMap_smul ℂ a (1 : weightSubspace ρ m →L[ℂ] weightSubspace ρ m),
    ← algebraMap_smul ℂ b (1 : weightSubspace ρ m →L[ℂ] weightSubspace ρ m),
    smul_smul, ← add_smul]
  rfl

end HilbertRep

end OMA.P_mo_469330_R1_H3

theorem OMA.solution : OMA.R_mo_469330_R1.H3 := by
  intro H _ _ _ ρ hc hirr hiso m _
  refine ⟨2, ?_⟩
  rintro ⟨v, hv_li, hv_w⟩
  let x : OMA.P_mo_469330_R1_H3.weightSubspace ρ m := ⟨v 0, hv_w 0⟩
  let y : OMA.P_mo_469330_R1_H3.weightSubspace ρ m := ⟨v 1, hv_w 1⟩
  have hx_ne : x ≠ 0 := by
    intro hx0
    exact hv_li.ne_zero (0 : Fin 2) (congrArg Subtype.val hx0)
  have : Nontrivial (OMA.P_mo_469330_R1_H3.weightSubspace ρ m) := ⟨⟨x, 0, hx_ne⟩⟩
  have : CompleteSpace (OMA.P_mo_469330_R1_H3.weightSubspace ρ m) :=
    (OMA.P_mo_469330_R1_H3.weightSubspace_isClosed ρ m).completeSpace_coe
  let L : Submodule ℂ (OMA.P_mo_469330_R1_H3.weightSubspace ρ m) := Submodule.span ℂ {x}
  have : FiniteDimensional ℂ L :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton x)
  have hL_closed : IsClosed (L : Set (OMA.P_mo_469330_R1_H3.weightSubspace ρ m)) :=
    L.closed_of_finiteDimensional
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hx_mem : x ∈ L := Submodule.subset_span (Set.mem_singleton x)
    rw [hbot, Submodule.mem_bot] at hx_mem
    exact hx_ne hx_mem
  have hL_inv : ∀ g : OMA.S_mo_469330.SL2, ∀ w ∈ L,
      OMA.P_mo_469330_R1_H3.compOp ρ hc hiso m g w ∈ L := by
    intro g w hw
    obtain ⟨μ, hμ⟩ := OMA.P_mo_469330_R1_H3.compOp_eq_scalar ρ hc hirr hiso m g
    rw [hμ]
    simpa using L.smul_mem μ hw
  have hL_top : L = ⊤ :=
    OMA.P_mo_469330_R1_H3.compOp_irreducible ρ hc hirr hiso m L hL_closed hL_ne hL_inv
  have hy_mem : y ∈ Submodule.span ℂ {x} := by
    change y ∈ L
    rw [hL_top]
    exact Submodule.mem_top
  obtain ⟨c, hc_eq⟩ := Submodule.mem_span_singleton.mp hy_mem
  have hv_eq : c • v 0 = v 1 := congrArg Subtype.val hc_eq
  have hsum : (∑ i : Fin 2, (![c, (-1 : ℂ)] i) • v i) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      neg_one_smul, hv_eq, add_neg_cancel]
  have hcoeff := Fintype.linearIndependent_iff.mp hv_li ![c, (-1 : ℂ)] hsum (1 : Fin 2)
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcoeff
  norm_num at hcoeff
