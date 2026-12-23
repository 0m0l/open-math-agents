import OMAStatements.S_mo_280106
import Mathlib

namespace OMA.Pf_mo_280106

open MeasureTheory OMA.S_mo_280106
open scoped BigOperators Matrix

theorem gauss_neg {d : ℕ} (lam : ℝ) (K : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    gaussianDensity lam K (-x) = gaussianDensity lam K x := by
  unfold gaussianDensity
  simp [Matrix.mulVec_neg]

theorem joint_neg {d n : ℕ} (ν lam : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (μ₀ : Fin d → ℝ) (index : Fin n → Fin d) (p : MvPolynomial (Upper d) ℝ) (hn : Odd n)
    (y : (Fin d → ℝ) × (Upper d → ℝ)) :
    jointIntegrand ν lam W μ₀ index p ((μ₀ + μ₀) - y.1, y.2) =
      - jointIntegrand ν lam W μ₀ index p y := by
  obtain ⟨μ, z⟩ := y
  have h1 : (μ₀ + μ₀) - μ - μ₀ = -(μ - μ₀) := by abel
  simp only [jointIntegrand, h1, gauss_neg]
  have h2 : (∏ i : Fin n, (-(μ - μ₀)) (index i)) = - ∏ i : Fin n, (μ - μ₀) (index i) := by
    simp only [Pi.neg_apply, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hn.neg_one_pow]
    ring
  rw [h2]; ring

theorem main_odd {d n : ℕ} (ν lam : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (μ₀ : Fin d → ℝ) (index : Fin n → Fin d) (p : MvPolynomial (Upper d) ℝ) (hn : Odd n) :
    (∫ y, jointIntegrand ν lam W μ₀ index p y) = 0 := by
  have e : MeasurePreserving
      (fun y : (Fin d → ℝ) × (Upper d → ℝ) => ((μ₀ + μ₀) - y.1, y.2)) volume volume := by
    have := (Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) (μ₀ + μ₀)).prod
      (MeasurePreserving.id (volume : Measure (Upper d → ℝ)))
    exact this
  have h := MeasurePreserving.integral_comp' (f := ((MeasurableEquiv.subLeft (μ₀ + μ₀)).prodCongr
    (MeasurableEquiv.refl (Upper d → ℝ)))) e (jointIntegrand ν lam W μ₀ index p)
  have h3 : (∫ y, jointIntegrand ν lam W μ₀ index p y) =
      - ∫ y, jointIntegrand ν lam W μ₀ index p y := by
    calc (∫ y, jointIntegrand ν lam W μ₀ index p y)
        = ∫ y : (Fin d → ℝ) × (Upper d → ℝ),
            jointIntegrand ν lam W μ₀ index p ((μ₀ + μ₀) - y.1, y.2) := h.symm
      _ = ∫ y, - jointIntegrand ν lam W μ₀ index p y :=
          integral_congr_ae (Filter.Eventually.of_forall fun y =>
            joint_neg ν lam W μ₀ index p hn y)
      _ = - ∫ y, jointIntegrand ν lam W μ₀ index p y := integral_neg _
  linarith

theorem mvGamma_pos (d : ℕ) (a : ℝ) (ha : ((d : ℝ) - 1) / 2 < a) :
    0 < multivariateGamma d a := by
  unfold multivariateGamma
  apply mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
  apply Finset.prod_pos
  intro j _
  apply Real.Gamma_pos_of_pos
  have h2 : (j.val : ℝ) + 1 ≤ d := by exact_mod_cast j.isLt
  linarith

theorem wishart_shift {d : ℕ} (ν : ℝ) (W K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef)
    (hW : W.PosDef) (r : ℕ) (hν : (d : ℝ) - 1 < ν - 2 * (r : ℝ)) :
    wishartDensity ν W K = K.det ^ r *
      (multivariateGamma d (ν / 2 - (r : ℝ)) /
        ((2 : ℝ) ^ (r * d) * W.det ^ r * multivariateGamma d (ν / 2))) *
      wishartDensity (ν - 2 * (r : ℝ)) W K := by
  have hA := hK.det_pos
  have hB := hW.det_pos
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hG1 := mvGamma_pos d (ν / 2) (by linarith)
  have hG2 := mvGamma_pos d (ν / 2 - (r : ℝ)) (by linarith)
  have e1 : (ν - 2 * (r : ℝ)) / 2 = ν / 2 - (r : ℝ) := by ring
  unfold wishartDensity
  simp only [if_pos hK]
  rw [e1]
  have h1 : K.det ^ ((ν - (d : ℝ) - 1) / 2) =
      K.det ^ r * K.det ^ ((ν - 2 * (r : ℝ) - (d : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hA]; congr 1; ring
  have h2 : (2 : ℝ) ^ (ν * (d : ℝ) / 2) =
      (2 : ℝ) ^ (r * d) * (2 : ℝ) ^ ((ν - 2 * (r : ℝ)) * (d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
  have h3 : W.det ^ (ν / 2) = W.det ^ r * W.det ^ (ν / 2 - (r : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hB]; congr 1; ring
  rw [h1, h2, h3]
  have p1 := Real.rpow_pos_of_pos hB (ν / 2 - (r : ℝ))
  have p2 := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) ((ν - 2 * (r : ℝ)) * (d : ℝ) / 2)
  field_simp
  rw [e1, div_self hG2.ne']

/-- The Gaussian moment integrand for a fixed precision matrix. -/
noncomputable def gm {d n : ℕ} (lam : ℝ) (K : Matrix (Fin d) (Fin d) ℝ) (index : Fin n → Fin d) :
    (Fin d → ℝ) → ℝ :=
  fun x => (∏ i : Fin n, x (index i)) * gaussianDensity lam K x

theorem one_of_sq {t : ℝ} (ht : 0 < t) (h : t ^ 2 = 1) : t = 1 := by
  apply le_antisymm
  · by_contra hc
    rw [not_le] at hc
    nlinarith
  · by_contra hc
    rw [not_le] at hc
    nlinarith

/-- Normalisation of the Gaussian density for a positive definite precision matrix. -/
theorem gauss_norm {d : ℕ} (lam : ℝ) (hlam : 0 < lam) (K : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.PosDef) : (∫ x, gaussianDensity lam K x) = 1 := by
  have hH := hK.isHermitian
  set U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) with hU
  set ev : Fin d → ℝ := hH.eigenvalues with hev
  have hevpos : ∀ i, 0 < ev i := fun i => hK.eigenvalues_pos i
  have hUU : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hUU' : U * Uᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hKs : K = U * Matrix.diagonal ev * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  have hdetU : |U.det| = 1 := by
    have h1 : U.det * U.det = 1 := by
      have := congrArg Matrix.det hUU
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      exact this
    have h2 : |U.det| * |U.det| = 1 := by rw [← abs_mul, h1, abs_one]
    exact one_of_sq (by
      rcases (abs_nonneg U.det).lt_or_eq with h | h
      · exact h
      · rw [← h] at h2; simp at h2) (by rw [sq]; exact h2)
  have hdetU0 : U.det ≠ 0 := by
    intro h; rw [h] at hdetU; simp at hdetU
  have hmap : Measure.map (Matrix.toLin' U) (volume : Measure (Fin d → ℝ)) = volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdetU0, abs_inv, hdetU]
    simp
  have hquad : ∀ y : Fin d → ℝ, dotProduct (U *ᵥ y) (K *ᵥ (U *ᵥ y)) = ∑ i, ev i * y i ^ 2 := by
    intro y
    have e1 : K *ᵥ (U *ᵥ y) = U *ᵥ (Matrix.diagonal ev *ᵥ y) := by
      rw [hKs, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
    rw [e1, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
      show (Uᵀ * U)ᵀ = 1 by rw [hUU, Matrix.transpose_one], Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcont : Continuous (gaussianDensity lam K) := by
    unfold gaussianDensity
    fun_prop
  have hstep : (∫ x, gaussianDensity lam K x) =
      ∫ y, gaussianDensity lam K (Matrix.toLin' U y) := by
    conv_lhs => rw [← hmap]
    exact integral_map (LinearMap.continuous_of_finiteDimensional _).measurable.aemeasurable
      hcont.aestronglyMeasurable
  rw [hstep]
  have hexp : ∀ y : Fin d → ℝ, gaussianDensity lam K (Matrix.toLin' U y) =
      (Real.sqrt (lam ^ d * K.det) / ((2 * Real.pi) ^ ((d : ℝ) / 2))) *
        ∏ i, Real.exp (-(lam * ev i / 2) * (y i) ^ 2) := by
    intro y
    unfold gaussianDensity
    rw [Matrix.toLin'_apply, hquad, ← Real.exp_sum]
    congr 2
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_const_mul,
    integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) => Real.exp (-(lam * ev i / 2) * t ^ 2))]
  simp only [integral_gaussian]
  have hdet : K.det = ∏ i, ev i := by
    have := hH.det_eq_prod_eigenvalues
    simpa using this
  have hP : 0 < ∏ i, ev i := Finset.prod_pos fun i _ => hevpos i
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  apply one_of_sq
  · apply mul_pos
    · apply div_pos
      · apply Real.sqrt_pos.mpr
        rw [hdet]; positivity
      · exact Real.rpow_pos_of_pos h2pi _
    · apply Finset.prod_pos
      intro i _
      apply Real.sqrt_pos.mpr
      have := hevpos i
      positivity
  · rw [mul_pow, div_pow, Real.sq_sqrt (by rw [hdet]; positivity), ← Finset.prod_pow]
    have e2 : ((2 * Real.pi) ^ ((d : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi.le, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    have e3 : ∀ i, Real.sqrt (Real.pi / (lam * ev i / 2)) ^ 2 = (2 * Real.pi) / (lam * ev i) := by
      intro i
      have := hevpos i
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    simp only [e3]
    have e4 : ∏ i, (lam * ev i) = lam ^ d * ∏ i, ev i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [e2, Finset.prod_div_distrib, e4, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdet]
    have := pow_pos h2pi d
    have := pow_pos hlam d
    field_simp

/-- Monomial indexed by a finite set of slots. -/
noncomputable def ge_mono {d n : ℕ} (index : Fin n → Fin d) (S : Finset (Fin n))
    (x : Fin d → ℝ) : ℝ :=
  ∏ i ∈ S, x (index i)

/-- Fixed-point-free involutions of `S`, extended by the identity. -/
def ge_inv {n : ℕ} (S : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => ∀ i, σ (σ i) = i ∧ (i ∈ S → σ i ≠ i) ∧ (i ∉ S → σ i = i))

/-- Pairing sum over the slots in `S`. -/
noncomputable def ge_Q {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (index : Fin n → Fin d)
    (S : Finset (Fin n)) : ℝ :=
  ∑ σ ∈ ge_inv S, ∏ i ∈ S, if i < σ i then A (index i) (index (σ i)) else 1

theorem ge_mem_inv {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    σ ∈ ge_inv S ↔ ∀ i, σ (σ i) = i ∧ (i ∈ S → σ i ≠ i) ∧ (i ∉ S → σ i = i) := by
  simp [ge_inv]

theorem ge_inv_empty {n : ℕ} : ge_inv (∅ : Finset (Fin n)) = {1} := by
  ext σ
  rw [ge_mem_inv, Finset.mem_singleton]
  constructor
  · intro h
    ext i
    rw [(h i).2.2 (by simp)]
    simp
  · rintro rfl i
    simp

theorem ge_Q_empty {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (index : Fin n → Fin d) :
    ge_Q A index ∅ = 1 := by
  simp [ge_Q, ge_inv_empty]

theorem ge_swap_fwd {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) (h1 : σ a = b) (h2 : σ b = a)
    (i : Fin n) : (Equiv.swap a b * σ) i = if i = a then a else if i = b then b else σ i := by
  rw [Equiv.Perm.mul_apply]
  by_cases hia : i = a
  · subst hia; simp [h1]
  by_cases hib : i = b
  · subst hib; simp [h2, hia]
  rw [if_neg hia, if_neg hib]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; apply hib; apply σ.injective; rw [h, h2]
  · intro h; apply hia; apply σ.injective; rw [h, h1]

theorem ge_swap_bwd {n : ℕ} (τ : Equiv.Perm (Fin n)) (a b : Fin n) (h1 : τ a = a) (h2 : τ b = b)
    (i : Fin n) : (Equiv.swap a b * τ) i = if i = a then b else if i = b then a else τ i := by
  rw [Equiv.Perm.mul_apply]
  by_cases hia : i = a
  · subst hia; simp [h1]
  by_cases hib : i = b
  · subst hib; simp [h2, hia]
  rw [if_neg hia, if_neg hib]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; apply hia; apply τ.injective; rw [h, h1]
  · intro h; apply hib; apply τ.injective; rw [h, h2]

theorem ge_inv_fwd {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) (hab : b ≠ a)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ ge_inv S) (h1 : σ a = b) :
    Equiv.swap a b * σ ∈ ge_inv ((S.erase a).erase b) := by
  rw [ge_mem_inv] at hσ ⊢
  have h2 : σ b = a := by rw [← h1]; exact (hσ a).1
  intro i
  have hi := hσ i
  by_cases hia : i = a
  · subst hia
    simp [ge_swap_fwd σ i b h1 h2]
  by_cases hib : i = b
  · subst hib
    simp [ge_swap_fwd σ a i h1 h2, hia]
  have e1 : (Equiv.swap a b * σ) i = σ i := by
    rw [ge_swap_fwd σ a b h1 h2, if_neg hia, if_neg hib]
  have n1 : σ i ≠ a := by
    intro h; apply hib; apply σ.injective; rw [h, h2]
  have n2 : σ i ≠ b := by
    intro h; apply hia; apply σ.injective; rw [h, h1]
  have e2 : (Equiv.swap a b * σ) (σ i) = σ (σ i) := by
    rw [ge_swap_fwd σ a b h1 h2, if_neg n1, if_neg n2]
  rw [e1, e2]
  refine ⟨hi.1, fun hm => hi.2.1 ?_, fun hm => hi.2.2 ?_⟩
  · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
  · intro hS; apply hm
    exact Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, hS⟩⟩

theorem ge_inv_bwd {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) (hab : b ≠ a) (ha : a ∈ S)
    (hb : b ∈ S) (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ ge_inv ((S.erase a).erase b)) :
    Equiv.swap a b * τ ∈ ge_inv S ∧ (Equiv.swap a b * τ) a = b := by
  rw [ge_mem_inv] at hτ ⊢
  have h1 : τ a = a := (hτ a).2.2 (by simp)
  have h2 : τ b = b := (hτ b).2.2 (by simp)
  refine ⟨?_, by simp [ge_swap_bwd τ a b h1 h2]⟩
  intro i
  have hi := hτ i
  by_cases hia : i = a
  · subst hia
    simp [ge_swap_bwd τ i b h1 h2, hab, ha]
  by_cases hib : i = b
  · subst hib
    simp [ge_swap_bwd τ a i h1 h2, hia, hb, Ne.symm hia]
  have e1 : (Equiv.swap a b * τ) i = τ i := by
    rw [ge_swap_bwd τ a b h1 h2, if_neg hia, if_neg hib]
  have n1 : τ i ≠ a := by
    intro h; apply hia; apply τ.injective; rw [h, h1]
  have n2 : τ i ≠ b := by
    intro h; apply hib; apply τ.injective; rw [h, h2]
  have e2 : (Equiv.swap a b * τ) (τ i) = τ (τ i) := by
    rw [ge_swap_bwd τ a b h1 h2, if_neg n1, if_neg n2]
  rw [e1, e2]
  refine ⟨hi.1, fun hm => hi.2.1 ?_, fun hm => hi.2.2 ?_⟩
  · exact Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, hm⟩⟩
  · intro hS; apply hm
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS)

theorem ge_Q_rec {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ k l, A k l = A l k)
    (index : Fin n → Fin d) (S : Finset (Fin n)) (a : Fin n) (ha : a ∈ S) :
    ge_Q A index S =
      ∑ b ∈ S.erase a, A (index b) (index a) * ge_Q A index ((S.erase a).erase b) := by
  unfold ge_Q
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => σ a) (t := S.erase a)]
  · apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hb
    rw [Finset.mul_sum]
    apply Finset.sum_nbij' (fun σ => Equiv.swap a b * σ) (fun τ => Equiv.swap a b * τ)
    · intro σ hσ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hσ
      exact ge_inv_fwd S a b hba σ h1 h2
    · intro τ hτ
      exact Finset.mem_filter.mpr (ge_inv_bwd S a b hba ha hbS τ hτ)
    · intro σ _
      simp [← mul_assoc]
    · intro τ _
      simp [← mul_assoc]
    · intro σ hσ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hσ
      have h1' := (ge_mem_inv S σ).mp h1
      have h3 : σ b = a := by rw [← h2]; exact (h1' a).1
      rw [← Finset.mul_prod_erase S _ ha, ← Finset.mul_prod_erase (S.erase a) _ hb, ← mul_assoc]
      congr 1
      · rw [h2, h3]
        rcases lt_or_gt_of_ne hba with h | h
        · simp [h, h.not_gt]
        · simp [h, h.not_gt, hA (index a) (index b)]
      · apply Finset.prod_congr rfl
        intro i hi
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [ge_swap_fwd σ a b h2 h3, if_neg hia, if_neg hib]
  · intro σ hσ
    have h1' := (ge_mem_inv S σ).mp hσ
    exact Finset.mem_erase.mpr ⟨(h1' a).2.1 ha, by
      by_contra hc
      have := (h1' (σ a)).2.2 hc
      rw [(h1' a).1] at this
      exact (h1' a).2.1 ha this.symm⟩
theorem ge_coer {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin d → ℝ, c * ∑ i, x i ^ 2 ≤ dotProduct x (K *ᵥ x) := by
  have hq : Continuous (fun x : Fin d → ℝ => dotProduct x (K *ᵥ x)) := by fun_prop
  by_cases hne : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty
  · obtain ⟨x0, hx0, hmin⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hne hq.continuousOn
    have hx0ne : x0 ≠ 0 := by
      rintro rfl
      simp at hx0
    have hpos : 0 < dotProduct x0 (K *ᵥ x0) := by
      simpa using hK.dotProduct_mulVec_pos hx0ne
    have key : ∀ x : Fin d → ℝ,
        dotProduct x0 (K *ᵥ x0) * ‖x‖ ^ 2 ≤ dotProduct x (K *ᵥ x) := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp
      · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hmem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
          simp [norm_smul, hn.ne']
        have h1 : dotProduct x0 (K *ᵥ x0) ≤ dotProduct (‖x‖⁻¹ • x) (K *ᵥ (‖x‖⁻¹ • x)) :=
          hmin hmem
        have e : dotProduct (‖x‖⁻¹ • x) (K *ᵥ (‖x‖⁻¹ • x)) =
            (‖x‖⁻¹) ^ 2 * dotProduct x (K *ᵥ x) := by
          simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        rw [e] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
        have e2 : (‖x‖⁻¹) ^ 2 * dotProduct x (K *ᵥ x) * ‖x‖ ^ 2 = dotProduct x (K *ᵥ x) := by
          field_simp
        rw [e2] at h2
        exact h2
    refine ⟨dotProduct x0 (K *ᵥ x0) / ((d : ℝ) + 1), by positivity, fun x => ?_⟩
    have h2 : ∑ i, x i ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
      calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            have h3 := norm_le_pi_norm x i
            rw [Real.norm_eq_abs] at h3
            calc x i ^ 2 = |x i| ^ 2 := (sq_abs _).symm
              _ ≤ ‖x‖ ^ 2 := by gcongr
        _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
    have h3 := key x
    have h4 : (0 : ℝ) ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h5 : (0 : ℝ) ≤ ‖x‖ ^ 2 := sq_nonneg _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le, mul_nonneg hpos.le h5,
      mul_nonneg (mul_nonneg hpos.le h5) (Nat.cast_nonneg d : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      exact hne ⟨‖x‖⁻¹ • x, by simp [norm_smul, (norm_pos_iff.mpr hx).ne']⟩
    subst hx
    simp

theorem ge_gauss_nonneg {d : ℕ} (lam : ℝ) (K : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    0 ≤ gaussianDensity lam K x := by
  unfold gaussianDensity
  positivity

theorem ge_gauss_cont {d : ℕ} (lam : ℝ) (K : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (gaussianDensity lam K) := by
  unfold gaussianDensity
  fun_prop

theorem ge_gauss_le {d : ℕ} (lam : ℝ) (hlam : 0 < lam) (K : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.PosDef) : ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ x : Fin d → ℝ,
      gaussianDensity lam K x ≤ C * ∏ i, Real.exp (-b * x i ^ 2) := by
  obtain ⟨c, hc, hcx⟩ := ge_coer K hK
  refine ⟨Real.sqrt (lam ^ d * K.det) / ((2 * Real.pi) ^ ((d : ℝ) / 2)), lam * c / 2,
    by positivity, by positivity, fun x => ?_⟩
  unfold gaussianDensity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have h1 : ∑ i, -(lam * c / 2) * x i ^ 2 = -(lam / 2) * (c * ∑ i, x i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  have := hcx x
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ lam / 2)]

theorem ge_int1 (N : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => (1 + |t|) ^ N * Real.exp (-b * t ^ 2)) := by
  have h1 : ∀ m : ℕ, Integrable (fun t : ℝ => |t| ^ m * Real.exp (-b * t ^ 2)) := by
    intro m
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := (m : ℝ))
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)).norm
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    simp [Real.rpow_natCast, abs_of_pos (Real.exp_pos _)]
  have h2 : (fun t : ℝ => (1 + |t|) ^ N * Real.exp (-b * t ^ 2)) =
      fun t => ∑ m ∈ Finset.range (N + 1),
        (N.choose m : ℝ) * (|t| ^ m * Real.exp (-b * t ^ 2)) := by
    funext t
    rw [add_comm, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    simp only [one_pow, mul_one]
    ring
  rw [h2]
  exact integrable_finsetSum _ fun m _ => (h1 m).const_mul _

/-- Polynomial growth weight. -/
noncomputable def ge_P {d : ℕ} (x : Fin d → ℝ) : ℝ := ∏ k, (1 + |x k|)

theorem ge_P_one {d : ℕ} (x : Fin d → ℝ) : 1 ≤ ge_P x :=
  Finset.one_le_prod fun i _ => by have := abs_nonneg (x i); linarith

theorem ge_P_coord {d : ℕ} (x : Fin d → ℝ) (k : Fin d) : |x k| ≤ ge_P x := by
  unfold ge_P
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have h1 : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase k, (1 + |x j|) :=
    Finset.one_le_prod fun i _ => by have := abs_nonneg (x i); linarith
  have h2 := abs_nonneg (x k)
  nlinarith

theorem ge_int {d : ℕ} (lam : ℝ) (hlam : 0 < lam) (K : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.PosDef) (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) (N : ℕ)
    (hb : ∀ x, |f x| ≤ ge_P x ^ N) :
    Integrable (fun x => f x * gaussianDensity lam K x) := by
  obtain ⟨C, b, hC, hb0, hg⟩ := ge_gauss_le lam hlam K hK
  have hdom : Integrable (fun x : Fin d → ℝ =>
      C * ∏ i, ((1 + |x i|) ^ N * Real.exp (-b * x i ^ 2))) :=
    (Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) =>
      (1 + |t|) ^ N * Real.exp (-b * t ^ 2)) (μ := fun _ => volume)
      (fun _ => ge_int1 N hb0)).const_mul C
  refine hdom.mono' ((hf.mul (ge_gauss_cont lam K)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ge_gauss_nonneg lam K x),
    Finset.prod_mul_distrib, Finset.prod_pow]
  have h1 := hb x
  have h2 := hg x
  have h3 := ge_gauss_nonneg lam K x
  have h4 : (0 : ℝ) ≤ ge_P x ^ N := by have := ge_P_one x; positivity
  calc |f x| * gaussianDensity lam K x
      ≤ ge_P x ^ N * (C * ∏ i, Real.exp (-b * x i ^ 2)) :=
        mul_le_mul h1 h2 h3 h4
    _ = C * ((∏ i, (1 + |x i|)) ^ N * ∏ i, Real.exp (-b * x i ^ 2)) := by
        unfold ge_P; ring

theorem ge_mono_cont {d n : ℕ} (index : Fin n → Fin d) (S : Finset (Fin n)) :
    Continuous (ge_mono index S) := by
  unfold ge_mono
  fun_prop

theorem ge_mono_bound {d n : ℕ} (index : Fin n → Fin d) (S : Finset (Fin n))
    (x : Fin d → ℝ) : |ge_mono index S x| ≤ ge_P x ^ S.card := by
  unfold ge_mono
  rw [Finset.abs_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ge_P_coord x (index i)

theorem ge_mono_int {d n : ℕ} (lam : ℝ) (hlam : 0 < lam) (K : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.PosDef) (index : Fin n → Fin d) (S : Finset (Fin n)) :
    Integrable (fun x => ge_mono index S x * gaussianDensity lam K x) :=
  ge_int lam hlam K hK _ (ge_mono_cont index S) S.card (ge_mono_bound index S)

theorem ge_xmono_int {d n : ℕ} (lam : ℝ) (hlam : 0 < lam) (K : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.PosDef) (index : Fin n → Fin d) (S : Finset (Fin n)) (k : Fin d) :
    Integrable (fun x => (x k * ge_mono index S x) * gaussianDensity lam K x) := by
  refine ge_int lam hlam K hK _ ((continuous_apply k).mul (ge_mono_cont index S)) (S.card + 1)
    fun x => ?_
  rw [abs_mul, pow_succ, mul_comm]
  exact mul_le_mul (ge_mono_bound index S x) (ge_P_coord x k) (abs_nonneg _)
    (by have := ge_P_one x; positivity)
theorem ge_stein {d n : ℕ} (lam : ℝ) (hlam : 0 < lam) (K : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.PosDef) (index : Fin n → Fin d) (T : Finset (Fin n)) (k : Fin d) :
    (∫ x, (x k * ge_mono index T x) * gaussianDensity lam K x) =
      ∑ i ∈ T, ((lam * K.det)⁻¹ * K.adjugate (index i) k) *
        ∫ x, ge_mono index (T.erase i) x * gaussianDensity lam K x := by
  have hdet := hK.det_pos
  have hKt : Kᵀ = K := Matrix.IsSymm.eq (by simpa using hK.isHermitian)
  set v : Fin d → ℝ := fun j => (lam * K.det)⁻¹ * K.adjugate j k with hv
  have hKv : K *ᵥ v = fun j => lam⁻¹ * (if j = k then 1 else 0) := by
    funext j
    have h1 : (K * K.adjugate) j k = K.det * (if j = k then 1 else 0) := by
      rw [Matrix.mul_adjugate]
      simp [Matrix.one_apply]
    rw [Matrix.mul_apply] at h1
    simp only [Matrix.mulVec, dotProduct, hv]
    calc ∑ l, K j l * ((lam * K.det)⁻¹ * K.adjugate l k)
        = (lam * K.det)⁻¹ * ∑ l, K j l * K.adjugate l k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = lam⁻¹ * (if j = k then 1 else 0) := by
          rw [h1]
          field_simp
  have hxKv : ∀ x : Fin d → ℝ, lam * dotProduct x (K *ᵥ v) = x k := by
    intro x
    rw [hKv]
    simp only [dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    field_simp
  have hsym : ∀ x : Fin d → ℝ, dotProduct v (K *ᵥ x) = dotProduct x (K *ᵥ v) := by
    intro x
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKt, dotProduct_comm]
  have hquad : ∀ (x : Fin d → ℝ) (t : ℝ), dotProduct (x + t • v) (K *ᵥ (x + t • v)) =
      dotProduct x (K *ᵥ x) + t * (2 * dotProduct x (K *ᵥ v)) +
        t ^ 2 * dotProduct v (K *ᵥ v) := by
    intro x t
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
    ring
  have hg : ∀ x : Fin d → ℝ, HasLineDerivAt ℝ (gaussianDensity lam K)
      (-(x k * gaussianDensity lam K x)) x v := by
    intro x
    unfold HasLineDerivAt
    have ha : HasDerivAt (fun t : ℝ => dotProduct x (K *ᵥ x) +
        t * (2 * dotProduct x (K *ᵥ v)) + t ^ 2 * dotProduct v (K *ᵥ v))
        (2 * dotProduct x (K *ᵥ v)) 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (2 * dotProduct x (K *ᵥ v))).const_add
        (dotProduct x (K *ᵥ x))).add
        (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (dotProduct v (K *ᵥ v)))
      exact h.congr_deriv (by simp)
    have h2 := (((ha.const_mul (-lam)).div_const 2).exp).const_mul
      (Real.sqrt (lam ^ d * K.det) / ((2 * Real.pi) ^ ((d : ℝ) / 2)))
    have e : (fun t : ℝ => gaussianDensity lam K (x + t • v)) = fun t : ℝ =>
        Real.sqrt (lam ^ d * K.det) / ((2 * Real.pi) ^ ((d : ℝ) / 2)) *
          Real.exp (-lam * (dotProduct x (K *ᵥ x) +
            t * (2 * dotProduct x (K *ᵥ v)) + t ^ 2 * dotProduct v (K *ᵥ v)) / 2) := by
      funext t
      unfold gaussianDensity
      rw [hquad]
    rw [e]
    refine h2.congr_deriv ?_
    unfold gaussianDensity
    rw [← hxKv x]
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  have hf : ∀ x : Fin d → ℝ, HasLineDerivAt ℝ (ge_mono index T)
      (∑ i ∈ T, ge_mono index (T.erase i) x * v (index i)) x v := by
    intro x
    unfold HasLineDerivAt
    have h := HasDerivAt.fun_finsetProd (u := T)
      (f := fun i (t : ℝ) => x (index i) + t * v (index i)) (f' := fun i => v (index i))
      (x := (0 : ℝ)) (fun i _ => by
        have h0 := ((hasDerivAt_id' (0 : ℝ)).mul_const (v (index i))).const_add (x (index i))
        exact h0.congr_deriv (by simp))
    have e : (fun t : ℝ => ge_mono index T (x + t • v)) =
        fun t : ℝ => ∏ i ∈ T, (x (index i) + t * v (index i)) := by
      funext t
      unfold ge_mono
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e]
    refine h.congr_deriv ?_
    unfold ge_mono
    simp
  have hI1 : Integrable (fun x : Fin d → ℝ =>
      (∑ i ∈ T, ge_mono index (T.erase i) x * v (index i)) * gaussianDensity lam K x) := by
    have h := integrable_finsetSum T (fun i _ =>
      (ge_mono_int lam hlam K hK index (T.erase i)).const_mul (v (index i)))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hI2 : Integrable (fun x : Fin d → ℝ =>
      ge_mono index T x * -(x k * gaussianDensity lam K x)) := by
    refine (ge_xmono_int lam hlam K hK index T k).neg.congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply]
    ring
  have ibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Fin d → ℝ)))
    (f := ge_mono index T)
    (f' := fun x => ∑ i ∈ T, ge_mono index (T.erase i) x * v (index i))
    (g := gaussianDensity lam K) (g' := fun x => -(x k * gaussianDensity lam K x)) (v := v)
    (B := ContinuousLinearMap.mul ℝ ℝ) hI1 hI2 (ge_mono_int lam hlam K hK index T)
    (fun x _ => hf x) (fun x _ => hg x)
  simp only [ContinuousLinearMap.mul_apply'] at ibp
  calc (∫ x, (x k * ge_mono index T x) * gaussianDensity lam K x)
      = -∫ x, ge_mono index T x * -(x k * gaussianDensity lam K x) := by
        rw [← integral_neg]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    _ = ∫ x, (∑ i ∈ T, ge_mono index (T.erase i) x * v (index i)) * gaussianDensity lam K x := by
        rw [ibp, neg_neg]
    _ = ∫ x, ∑ i ∈ T, v (index i) * (ge_mono index (T.erase i) x * gaussianDensity lam K x) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring)
    _ = ∑ i ∈ T, ∫ x, v (index i) * (ge_mono index (T.erase i) x * gaussianDensity lam K x) :=
        integral_finsetSum T fun i _ =>
          (ge_mono_int lam hlam K hK index (T.erase i)).const_mul (v (index i))
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]

theorem ge_moment {d n : ℕ} (lam : ℝ) (hlam : 0 < lam) (K : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.PosDef) (index : Fin n → Fin d) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      (∫ x, ge_mono index S x * gaussianDensity lam K x) =
        ((lam * K.det)⁻¹) ^ (m / 2) * ge_Q K.adjugate index S := by
  have hKt : Kᵀ = K := Matrix.IsSymm.eq (by simpa using hK.isHermitian)
  have hAsym : ∀ k l, K.adjugate k l = K.adjugate l k := by
    intro k l
    have h := Matrix.adjugate_transpose K
    rw [hKt] at h
    exact (congrFun (congrFun h k) l).symm
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp only [Finset.card_empty] at hS
      subst hS
      simp [ge_mono, ge_Q_empty, gauss_norm lam hlam K hK]
    · have e1 : ∀ x : Fin d → ℝ, ge_mono index S x * gaussianDensity lam K x =
          (x (index a) * ge_mono index (S.erase a) x) * gaussianDensity lam K x := fun x => by
        unfold ge_mono
        rw [Finset.mul_prod_erase S (fun i => x (index i)) ha]
      rw [integral_congr_ae (Filter.Eventually.of_forall e1), ge_stein lam hlam K hK,
        ge_Q_rec _ hAsym index S a ha, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have h1 := Finset.card_erase_of_mem hb
      have h2 := Finset.card_erase_of_mem ha
      have h3 := Finset.card_pos.mpr ⟨b, hb⟩
      rw [ih _ (by omega) _ rfl]
      have h4 : m / 2 = ((S.erase a).erase b).card / 2 + 1 := by omega
      rw [h4, pow_succ]
      ring

theorem ge_eval {d r : ℕ} (z : Upper d → ℝ) (index : Fin (2 * r) → Fin d) :
    MvPolynomial.eval z (adjugatePairingPolynomial index) =
      ge_Q (symmetricMatrix z).adjugate index Finset.univ := by
  have hadj : ∀ i j, MvPolynomial.eval z ((symmetricMatrix
      (MvPolynomial.X : Upper d → MvPolynomial (Upper d) ℝ)).adjugate i j) =
      (symmetricMatrix z).adjugate i j := by
    intro i j
    have h1 := RingHom.map_adjugate (MvPolynomial.eval z)
      (symmetricMatrix (MvPolynomial.X : Upper d → MvPolynomial (Upper d) ℝ))
    have h2 : (MvPolynomial.eval z).mapMatrix
        (symmetricMatrix (MvPolynomial.X : Upper d → MvPolynomial (Upper d) ℝ)) =
        symmetricMatrix z := by
      ext i j
      simp [symmetricMatrix]
    rw [h2] at h1
    rw [← h1]
    rfl
  unfold adjugatePairingPolynomial ge_Q
  simp only [map_sum, map_prod, hadj]
  apply Finset.sum_congr
  · ext σ
    simp [ge_inv]
  · intro σ _
    rw [Finset.prod_filter]

/-- CORE 1 (Isserlis): even Gaussian moments are pairings of the inverse precision. -/
theorem gauss_even {d r : ℕ} (lam : ℝ) (hlam : 0 < lam) (z : Upper d → ℝ)
    (hK : (symmetricMatrix z).PosDef) (index : Fin (2 * r) → Fin d) :
    (∫ x, gm lam (symmetricMatrix z) index x) =
      (lam ^ r * (symmetricMatrix z).det ^ r)⁻¹ *
        MvPolynomial.eval z (adjugatePairingPolynomial index) := by
  have h := ge_moment lam hlam _ hK index (2 * r) Finset.univ (by simp)
  have e1 : (2 * r) / 2 = r := by omega
  rw [e1] at h
  have e2 : ∀ x : Fin d → ℝ, gm lam (symmetricMatrix z) index x =
      ge_mono index Finset.univ x * gaussianDensity lam (symmetricMatrix z) x := fun x => rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall e2), h, ge_eval, inv_pow, mul_pow]

/-- truncated binomial polynomial -/
noncomputable def wm_T (a : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((∏ j ∈ Finset.range k, (a + (j : ℝ))) / (k.factorial : ℝ)) * Polynomial.X ^ k

theorem wm_iterDeriv_rpow (k : ℕ) (a : ℝ) (x : ℝ) (hx : x < 1) :
    iteratedDeriv k (fun y : ℝ => (1 - y) ^ (-a)) x =
      (∏ j ∈ Finset.range k, (a + (j : ℝ))) * (1 - x) ^ (-a - (k : ℝ)) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have h1 : deriv (fun y : ℝ => (1 - y) ^ (-a)) =ᶠ[nhds x] fun y => a * (1 - y) ^ (-(a + 1)) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      have h := ((hasDerivAt_id y).const_sub 1).rpow_const (p := -a)
        (Or.inl (by simpa using (sub_pos.mpr hy).ne'))
      simp only [id] at h
      have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ (-a)) (a * (1 - y) ^ (-(a + 1))) y := by
        convert h using 1
        rw [show -a - 1 = -(a + 1) by ring]
        ring
      exact h2.deriv
    rw [Filter.EventuallyEq.iteratedDeriv_eq k h1, iteratedDeriv_const_mul_field, ih (a + 1),
      Finset.prod_range_succ']
    push_cast
    rw [show -(a + 1) - (k : ℝ) = -a - ((k : ℝ) + 1) by ring]
    have : ∀ j : ℕ, a + 1 + (j : ℝ) = a + ((j : ℝ) + 1) := fun j => by ring
    simp only [this]
    ring

theorem wm_poly_iterDeriv (p : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun x => p.eval x) 0 = (n.factorial : ℝ) * p.coeff n := by
  have h : ∀ (n : ℕ) (p : Polynomial ℝ), deriv^[n] (fun x => p.eval x) =
      fun x => (Polynomial.derivative^[n] p).eval x := by
    intro n
    induction n with
    | zero => intro p; rfl
    | succ n ih =>
      intro p
      rw [Function.iterate_succ, Function.comp_apply, Function.iterate_succ, Function.comp_apply,
        ← ih]
      congr 1
      funext x
      exact Polynomial.deriv p
  rw [iteratedDeriv_eq_iterate, h]
  simp only
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

theorem wm_T_coeff (a : ℝ) (n k : ℕ) (hk : k ≤ n) :
    (wm_T a n).coeff k = (∏ j ∈ Finset.range k, (a + (j : ℝ))) / (k.factorial : ℝ) := by
  unfold wm_T
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h

theorem wm_deriv (q : Polynomial ℝ) (hq : q.eval 0 = 0) (a : ℝ) (n : ℕ) :
    iteratedDeriv n (fun s => (1 - q.eval s) ^ (-a)) 0 =
      (n.factorial : ℝ) * ((wm_T a n).comp q).coeff n := by
  set G : ℝ → ℝ := fun x => (1 - x) ^ (-a) - (wm_T a n).eval x with hG
  have hpoly : ∀ p : Polynomial ℝ, AnalyticAt ℝ (fun x : ℝ => p.eval x) 0 := fun p =>
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p) 0 (Set.mem_univ _)
  have hφ : AnalyticAt ℝ (fun x : ℝ => (1 - x) ^ (-a)) 0 := by
    have h1 : AnalyticAt ℝ (fun x : ℝ => Real.exp (Real.log (1 - x) * (-a))) 0 := by
      apply AnalyticAt.rexp'
      apply AnalyticAt.mul _ analyticAt_const
      have hl : AnalyticAt ℝ Real.log ((1 : ℝ) - 0) := analyticAt_log (by norm_num)
      exact AnalyticAt.fun_comp hl (analyticAt_const.sub analyticAt_id)
    refine h1.congr ?_
    filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
    rw [Real.rpow_def_of_pos (sub_pos.mpr hy)]
  have hT : AnalyticAt ℝ (fun x : ℝ => (wm_T a n).eval x) 0 := hpoly _
  have hGa : AnalyticAt ℝ G 0 := hφ.sub hT
  have hord : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt G 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hGa]
    intro i hi
    have e : G = (fun x : ℝ => (1 - x) ^ (-a)) - (fun x : ℝ => (wm_T a n).eval x) := rfl
    rw [e, iteratedDeriv_sub hφ.contDiffAt hT.contDiffAt, wm_iterDeriv_rpow i a 0 (by norm_num),
      wm_poly_iterDeriv, wm_T_coeff a n i (by omega)]
    have : (i.factorial : ℝ) ≠ 0 := by positivity
    simp
    field_simp
    simp
  obtain ⟨R, hR, hGR⟩ := (natCast_le_analyticOrderAt hGa).mp hord
  obtain ⟨q1, hq1⟩ : Polynomial.X ∣ q := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hq
  set F : ℝ → ℝ := fun s => G (q.eval s) with hF
  have hqa : AnalyticAt ℝ (fun s : ℝ => q.eval s) 0 := hpoly _
  have hq1a : AnalyticAt ℝ (fun s : ℝ => q1.eval s) 0 := hpoly _
  have hFa : AnalyticAt ℝ F 0 := by
    have : AnalyticAt ℝ G (q.eval 0) := by rw [hq]; exact hGa
    exact AnalyticAt.fun_comp this hqa
  have hRq : AnalyticAt ℝ (fun s : ℝ => R (q.eval s)) 0 := by
    have : AnalyticAt ℝ R (q.eval 0) := by rw [hq]; exact hR
    exact AnalyticAt.fun_comp this hqa
  have hFord : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt F 0 := by
    rw [natCast_le_analyticOrderAt hFa]
    refine ⟨fun s => q1.eval s ^ (n + 1) * R (q.eval s), (hq1a.pow _).mul hRq, ?_⟩
    have hc : Filter.Tendsto (fun s : ℝ => q.eval s) (nhds 0) (nhds 0) := by
      have := (Polynomial.continuous q).tendsto 0
      rwa [hq] at this
    filter_upwards [hc.eventually hGR] with s hs
    simp only [hF]
    rw [hs, hq1]
    simp only [sub_zero, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have hF0 : iteratedDeriv n F 0 = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hFa).mp hFord n (Nat.lt_succ_self n)
  have hPa : AnalyticAt ℝ (fun s : ℝ => ((wm_T a n).comp q).eval s) 0 := hpoly _
  have e : (fun s => (1 - q.eval s) ^ (-a)) = F + fun s : ℝ => ((wm_T a n).comp q).eval s := by
    funext s
    simp [hF, hG, Polynomial.eval_comp]
  rw [e, iteratedDeriv_add hFa.contDiffAt hPa.contDiffAt, hF0, zero_add, wm_poly_iterDeriv]
/-- bordered matrix: corner `x`, border `v`, block `A`. -/
def wm_bord {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j => Fin.cases (Fin.cases x v j) (fun i' => Fin.cases (v i') (fun j' => A i' j') j) i

@[simp] theorem wm_bord_00 {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    wm_bord x v A 0 0 = x := rfl
@[simp] theorem wm_bord_0s {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (j : Fin d) : wm_bord x v A 0 j.succ = v j := rfl
@[simp] theorem wm_bord_s0 {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) : wm_bord x v A i.succ 0 = v i := rfl
@[simp] theorem wm_bord_ss {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : wm_bord x v A i.succ j.succ = A i j := rfl

theorem wm_bord_eta {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hM : M.IsHermitian) :
    M = wm_bord (M 0 0) (fun j => M 0 j.succ) (M.submatrix Fin.succ Fin.succ) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · rfl
  · rfl
  · simp only [wm_bord_s0]
    have := congrFun (congrFun hM 0) i'.succ
    simpa [Matrix.conjTranspose_apply] using this
  · rfl

theorem wm_bord_herm {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsHermitian) : (wm_bord x v A).IsHermitian := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · have := congrFun (congrFun hA i') j'
    simpa [Matrix.conjTranspose_apply] using this

theorem wm_bord_quad {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin (d + 1) → ℝ) :
    y ⬝ᵥ (wm_bord x v A *ᵥ y) = x * y 0 ^ 2 + 2 * y 0 * (v ⬝ᵥ Fin.tail y) +
      Fin.tail y ⬝ᵥ (A *ᵥ Fin.tail y) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, wm_bord_00, wm_bord_0s, wm_bord_s0,
    wm_bord_ss, Fin.tail]
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 : ∑ i : Fin d, y i.succ * (v i * y 0) = y 0 * ∑ i : Fin d, v i * y i.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  ring

/-- completing the square -/
theorem wm_bord_square {d : ℕ} (x : ℝ) (v w : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsHermitian) (hw : A *ᵥ w = v) (y : Fin (d + 1) → ℝ) :
    y ⬝ᵥ (wm_bord x v A *ᵥ y) = (x - v ⬝ᵥ w) * y 0 ^ 2 +
      (Fin.tail y + y 0 • w) ⬝ᵥ (A *ᵥ (Fin.tail y + y 0 • w)) := by
  rw [wm_bord_quad]
  have hT : Aᵀ = A := by
    have := hA.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h1 : w ⬝ᵥ (A *ᵥ Fin.tail y) = v ⬝ᵥ Fin.tail y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, hw]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hw, h1]
  rw [dotProduct_comm (Fin.tail y) v, dotProduct_comm w v]
  ring

theorem wm_bord_sub {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (wm_bord x v A).submatrix Fin.succ Fin.succ = A := by
  ext i j; rfl

theorem wm_bord_posDef_block {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (h : (wm_bord x v A).PosDef) : A.PosDef := by
  have := h.submatrix (Fin.succ_injective d)
  rwa [wm_bord_sub] at this

theorem wm_bord_posDef_iff {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosDef) : (wm_bord x v A).PosDef ↔ 0 < x - v ⬝ᵥ (A⁻¹ *ᵥ v) := by
  have hw : A *ᵥ (A⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mulVec]
  constructor
  · intro h
    have h2 := h.dotProduct_mulVec_pos (x := Fin.cons 1 (-(A⁻¹ *ᵥ v))) (by
      intro h0
      have := congrFun h0 0
      simp at this)
    rw [star_trivial, wm_bord_square x v _ A hA.isHermitian hw] at h2
    simpa using h2
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (wm_bord_herm x v A hA.isHermitian) ?_
    intro y hy
    rw [star_trivial, wm_bord_square x v _ A hA.isHermitian hw]
    by_cases h0 : y 0 = 0
    · have hne : Fin.tail y + y 0 • (A⁻¹ *ᵥ v) ≠ 0 := by
        rw [h0, zero_smul, add_zero]
        intro ht
        apply hy
        funext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simpa using h0
        · simpa [Fin.tail] using congrFun ht i'
      have := hA.dotProduct_mulVec_pos hne
      rw [star_trivial] at this
      simp only [h0, zero_smul, add_zero] at this ⊢
      simpa using this
    · have h1 : 0 < (x - v ⬝ᵥ (A⁻¹ *ᵥ v)) * y 0 ^ 2 := mul_pos h (by positivity)
      have h2 := hA.posSemidef.dotProduct_mulVec_nonneg (Fin.tail y + y 0 • (A⁻¹ *ᵥ v))
      rw [star_trivial] at h2
      linarith

/-- Schur complement with respect to the corner. -/
theorem wm_bord_schur {d : ℕ} (s : ℝ) (b : Fin d → ℝ) (S2 : Matrix (Fin d) (Fin d) ℝ)
    (h : (wm_bord s b S2).PosDef) :
    0 < s ∧ (S2 - s⁻¹ • Matrix.vecMulVec b b).PosDef := by
  have hs : 0 < s := by
    have := h.diag_pos (i := 0)
    simpa using this
  refine ⟨hs, ?_⟩
  have hS2 := wm_bord_posDef_block s b S2 h
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · refine Matrix.IsHermitian.sub hS2.isHermitian ?_
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro y hy
    have h2 := h.dotProduct_mulVec_pos (x := Fin.cons (-(s⁻¹ * (b ⬝ᵥ y))) y) (by
      intro h0
      apply hy
      funext i
      simpa using congrFun h0 i.succ)
    rw [star_trivial, wm_bord_quad] at h2
    have hv : y ⬝ᵥ (Matrix.vecMulVec b b *ᵥ y) = (b ⬝ᵥ y) * (b ⬝ᵥ y) := by
      have e0 : (b ⬝ᵥ y) * (b ⬝ᵥ y) = ∑ i, ∑ j, (b i * y i) * (b j * y j) := by
        simp only [dotProduct]
        exact Finset.sum_mul_sum _ _ _ _
      rw [e0]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, hv]
    simp only [Fin.cons_zero, Fin.tail_cons, smul_eq_mul] at h2 ⊢
    have e : s * (-(s⁻¹ * (b ⬝ᵥ y))) ^ 2 + 2 * (-(s⁻¹ * (b ⬝ᵥ y))) * (b ⬝ᵥ y) =
        - (s⁻¹ * ((b ⬝ᵥ y) * (b ⬝ᵥ y))) := by
      field_simp
      ring
    linarith

/-- reindexing of the bordered matrix as a block matrix -/
theorem wm_bord_blocks {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    wm_bord x v A = (Matrix.fromBlocks A (Matrix.of fun i (_ : PUnit.{1}) => v i)
      (Matrix.of fun (_ : PUnit.{1}) j => v j) (Matrix.of fun (_ _ : PUnit.{1}) => x)).submatrix
        ((finSuccEquiv d).trans (Equiv.optionEquivSumPUnit.{0, 0} (Fin d)))
        ((finSuccEquiv d).trans (Equiv.optionEquivSumPUnit.{0, 0} (Fin d))) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [finSuccEquiv_succ, finSuccEquiv_zero]

theorem wm_bord_det₁ {d : ℕ} (x : ℝ) (v : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det ≠ 0) : (wm_bord x v A).det = A.det * (x - v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (Ne.isUnit hA)
  rw [wm_bord_blocks, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  congr 1
  exact Finset.sum_comm

theorem wm_bord_det₂ {d : ℕ} (s : ℝ) (b : Fin d → ℝ) (S2 : Matrix (Fin d) (Fin d) ℝ)
    (hs : s ≠ 0) : (wm_bord s b S2).det = s * (S2 - s⁻¹ • Matrix.vecMulVec b b).det := by
  let _ : Invertible (Matrix.of fun (_ _ : PUnit.{1}) => s) :=
    ⟨Matrix.of fun _ _ => s⁻¹, by ext; simp [Matrix.mul_apply, hs],
      by ext; simp [Matrix.mul_apply, hs]⟩
  have hinv : ⅟(Matrix.of fun (_ _ : PUnit.{1}) => s) = Matrix.of fun _ _ => s⁻¹ := rfl
  rw [wm_bord_blocks, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₂₂, hinv]
  congr 1
  · rw [Matrix.det_unique]; rfl
  · congr 1
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
    ring

theorem wm_bord_trace {d : ℕ} (s x : ℝ) (b v : Fin d → ℝ) (S2 A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (wm_bord s b S2 * wm_bord x v A) =
      s * x + 2 * (b ⬝ᵥ v) + Matrix.trace (S2 * A) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, wm_bord_00,
    wm_bord_0s, wm_bord_s0, wm_bord_ss, dotProduct, Finset.sum_add_distrib]
  ring
def wm_iota (d : ℕ) : PUnit.{1} ⊕ (Fin d ⊕ Upper d) → Upper (d + 1) :=
  Sum.elim (fun _ => ⟨(0, 0), le_refl _⟩)
    (Sum.elim (fun j => ⟨(0, j.succ), Fin.zero_le _⟩)
      (fun u => ⟨(u.1.1.succ, u.1.2.succ), Fin.succ_le_succ_iff.mpr u.2⟩))

theorem wm_iota_bij (d : ℕ) : Function.Bijective (wm_iota d) := by
  constructor
  · rintro (_ | j | ⟨⟨a, b⟩, hab⟩) (_ | j' | ⟨⟨a', b'⟩, hab'⟩) h <;>
      simp [wm_iota, Subtype.ext_iff, Prod.ext_iff, Fin.succ_ne_zero] at h ⊢
    · exact (Fin.succ_ne_zero _ h.symm).elim
    · exact (Fin.succ_ne_zero _ h.1.symm).elim
    · exact h
    · exact (Fin.succ_ne_zero _ h.1.symm).elim
    · exact h
  · rintro ⟨⟨i, j⟩, h⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact ⟨Sum.inl PUnit.unit, rfl⟩
      | succ j => exact ⟨Sum.inr (Sum.inl j), rfl⟩
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ j => exact ⟨Sum.inr (Sum.inr ⟨(i, j), Fin.succ_le_succ_iff.mp h⟩), rfl⟩

noncomputable def wm_e (d : ℕ) : PUnit.{1} ⊕ (Fin d ⊕ Upper d) ≃ Upper (d + 1) :=
  Equiv.ofBijective _ (wm_iota_bij d)

noncomputable def wm_Psi (d : ℕ) :
    (Upper (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) × (Upper d → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (wm_e d)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique PUnit.{1} ℝ)
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)))

theorem wm_Psi_apply (d : ℕ) (z : Upper (d + 1) → ℝ) :
    wm_Psi d z = (z (wm_iota d (Sum.inl PUnit.unit)), fun j => z (wm_iota d (Sum.inr (Sum.inl j))),
      fun u => z (wm_iota d (Sum.inr (Sum.inr u)))) := rfl

theorem wm_Psi_mp (d : ℕ) : MeasurePreserving (wm_Psi d) volume volume := by
  have h1 := MeasurePreserving.symm _
    (volume_measurePreserving_piCongrLeft (fun _ : Upper (d + 1) => ℝ) (wm_e d))
  have h2 := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : PUnit.{1} ⊕ (Fin d ⊕ Upper d) => ℝ)
  have h3 := volume_preserving_funUnique PUnit.{1} ℝ
  have h4 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Upper d => ℝ)
  exact (h1.trans h2).trans (h3.prod h4)

theorem wm_symm_bord (d : ℕ) (z : Upper (d + 1) → ℝ) :
    symmetricMatrix z =
      wm_bord (wm_Psi d z).1 (wm_Psi d z).2.1 (symmetricMatrix (wm_Psi d z).2.2) := by
  rw [wm_Psi_apply]
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp only [wm_bord_00, symmetricMatrix]
    congr 1
  · simp only [wm_bord_0s, symmetricMatrix]
    congr 1
  · simp only [wm_bord_s0, symmetricMatrix]
    congr 1
  · simp only [wm_bord_ss, symmetricMatrix]
    congr 1
    apply Subtype.ext
    rcases le_total i' j' with h | h
    · simp [upperIndex, wm_iota, min_eq_left h, max_eq_right h,
        min_eq_left (Fin.succ_le_succ_iff.mpr h), max_eq_right (Fin.succ_le_succ_iff.mpr h)]
    · simp [upperIndex, wm_iota, min_eq_right h, max_eq_left h,
        min_eq_right (Fin.succ_le_succ_iff.mpr h), max_eq_left (Fin.succ_le_succ_iff.mpr h)]

theorem wm_symm_cont (d : ℕ) : Continuous (fun z : Upper d → ℝ => symmetricMatrix z) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_apply _

theorem wm_inv_meas (d : ℕ) (i j : Fin d) :
    Measurable (fun z : Upper d → ℝ => (symmetricMatrix z)⁻¹ i j) := by
  have h1 : Measurable (fun z : Upper d → ℝ => (symmetricMatrix z).det) :=
    (wm_symm_cont d).matrix_det.measurable
  have h2 : Measurable (fun z : Upper d → ℝ => (symmetricMatrix z).adjugate i j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp
      (wm_symm_cont d).matrix_adjugate)).measurable
  have e : (fun z : Upper d → ℝ => (symmetricMatrix z)⁻¹ i j) =
      fun z => ((symmetricMatrix z).det)⁻¹ * (symmetricMatrix z).adjugate i j := by
    funext z
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact h1.inv.mul h2

theorem wm_posDef_empty (M : Matrix (Fin 0) (Fin 0) ℝ) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i; exact i.elim0) ?_
  intro x hx
  exact absurd (funext fun i => i.elim0) hx

theorem wm_pd_iff (d : ℕ) (z : Upper (d + 1) → ℝ) :
    (symmetricMatrix z).PosDef ↔ (symmetricMatrix (wm_Psi d z).2.2).PosDef ∧
      0 < (wm_Psi d z).1 - (wm_Psi d z).2.1 ⬝ᵥ
        ((symmetricMatrix (wm_Psi d z).2.2)⁻¹ *ᵥ (wm_Psi d z).2.1) := by
  rw [wm_symm_bord]
  constructor
  · intro h
    have hA := wm_bord_posDef_block _ _ _ h
    exact ⟨hA, (wm_bord_posDef_iff _ _ _ hA).mp h⟩
  · rintro ⟨hA, hx⟩
    exact (wm_bord_posDef_iff _ _ _ hA).mpr hx

theorem wm_meas (d : ℕ) : MeasurableSet {z : Upper d → ℝ | (symmetricMatrix z).PosDef} := by
  induction d with
  | zero =>
    have : {z : Upper 0 → ℝ | (symmetricMatrix z).PosDef} = Set.univ := by
      ext z; simp [wm_posDef_empty]
    rw [this]; exact MeasurableSet.univ
  | succ d ih =>
    have : {z : Upper (d + 1) → ℝ | (symmetricMatrix z).PosDef} = wm_Psi d ⁻¹'
        {p : ℝ × (Fin d → ℝ) × (Upper d → ℝ) | (symmetricMatrix p.2.2).PosDef ∧
          0 < p.1 - p.2.1 ⬝ᵥ ((symmetricMatrix p.2.2)⁻¹ *ᵥ p.2.1)} := by
      ext z
      exact wm_pd_iff d z
    rw [this]
    apply (wm_Psi d).measurable
    apply MeasurableSet.inter
    · exact measurable_snd.snd ih
    · have hf : Measurable (fun p : ℝ × (Fin d → ℝ) × (Upper d → ℝ) =>
          p.1 - p.2.1 ⬝ᵥ ((symmetricMatrix p.2.2)⁻¹ *ᵥ p.2.1)) := by
        simp only [dotProduct, Matrix.mulVec]
        exact measurable_fst.sub (Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_snd.fst).mul
          (Finset.measurable_sum _ fun j _ =>
            ((wm_inv_meas d i j).comp measurable_snd.snd).mul
              ((measurable_pi_apply j).comp measurable_snd.fst)))
      exact measurableSet_lt measurable_const hf
theorem wm_inner (c s α D E : ℝ) (hs : 0 < s) (hα : -1 < α) (hD : 0 < D) :
    ∫⁻ x : ℝ, ENNReal.ofReal
        (if 0 < x - c then ((x - c) * D) ^ α * Real.exp (-(s * x + E) / 2) else 0) =
      ENNReal.ofReal (D ^ α * Real.exp (-(s * c + E) / 2) *
        ((1 / (s / 2)) ^ (α + 1) * Real.Gamma (α + 1))) := by
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := α + 1) (r := s / 2) (by linarith)
    (by positivity)
  have hpos : 0 < (1 / (s / 2)) ^ (α + 1) * Real.Gamma (α + 1) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  have hint : IntegrableOn (fun t : ℝ => t ^ (α + 1 - 1) * Real.exp (-(s / 2 * t)))
      (Set.Ioi 0) := by
    by_contra h
    rw [integral_undef h] at key
    linarith
  rw [← lintegral_add_right_eq_self _ c]
  have e1 : ∀ x : ℝ, ENNReal.ofReal
      (if 0 < x + c - c then ((x + c - c) * D) ^ α * Real.exp (-(s * (x + c) + E) / 2) else 0) =
      (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal ((D ^ α * Real.exp (-(s * c + E) / 2)) *
        (x ^ (α + 1 - 1) * Real.exp (-(s / 2 * x))))) x := by
    intro x
    rw [add_sub_cancel_right]
    by_cases hx : 0 < x
    · rw [if_pos hx, Set.indicator_of_mem (Set.mem_Ioi.mpr hx), Real.mul_rpow hx.le hD.le]
      congr 1
      rw [show -(s * (x + c) + E) / 2 = -(s * c + E) / 2 + -(s / 2 * x) by ring, Real.exp_add,
        show α + 1 - 1 = α by ring]
      ring
    · rw [if_neg hx, Set.indicator_of_notMem (by simpa using hx)]
      simp
  simp only [e1]
  rw [lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _), integral_const_mul, key]
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun x hx => ?_
  have hx' : (0 : ℝ) < x := hx
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hD.le _) (Real.exp_pos _).le)
    (mul_nonneg (Real.rpow_nonneg hx'.le _) (Real.exp_pos _).le)

theorem wm_gaussv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (s : ℝ) (hs : 0 < s)
    (b : Fin d → ℝ) :
    ∫⁻ v : Fin d → ℝ, ENNReal.ofReal
        (Real.exp (-(s * (v ⬝ᵥ (A⁻¹ *ᵥ v)) + 2 * (b ⬝ᵥ v)) / 2)) =
      ENNReal.ofReal (Real.exp ((b ⬝ᵥ (A *ᵥ b)) / (2 * s)) *
        ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (s ^ d * A⁻¹.det))) := by
  have hM : A⁻¹.PosDef := hA.inv
  have hMT : A⁻¹ᵀ = A⁻¹ := by
    have := hM.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hdet : 0 < A⁻¹.det := hM.det_pos
  set m : Fin d → ℝ := s⁻¹ • (A *ᵥ b) with hm
  have hMm : A⁻¹ *ᵥ m = s⁻¹ • b := by
    rw [hm, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mulVec]
  have hc0 : 0 < Real.sqrt (s ^ d * A⁻¹.det) / (2 * Real.pi) ^ ((d : ℝ) / 2) :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by positivity) _)
  have hnorm := gauss_norm s hs A⁻¹ hM
  have hint : Integrable (gaussianDensity s A⁻¹) := by
    by_contra h
    rw [integral_undef h] at hnorm
    norm_num at hnorm
  set g : (Fin d → ℝ) → ENNReal := fun u => ENNReal.ofReal (Real.exp ((b ⬝ᵥ (A *ᵥ b)) / (2 * s)) *
        ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (s ^ d * A⁻¹.det)) *
          gaussianDensity s A⁻¹ u) with hg
  have e1 : ∀ v : Fin d → ℝ, ENNReal.ofReal
      (Real.exp (-(s * (v ⬝ᵥ (A⁻¹ *ᵥ v)) + 2 * (b ⬝ᵥ v)) / 2)) = g (v + m) := by
    intro v
    simp only [hg]
    congr 1
    unfold gaussianDensity
    have h1 : m ⬝ᵥ (A⁻¹ *ᵥ v) = s⁻¹ * (b ⬝ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, hMm, smul_dotProduct,
        smul_eq_mul]
    have h2 : (v + m) ⬝ᵥ (A⁻¹ *ᵥ (v + m)) = v ⬝ᵥ (A⁻¹ *ᵥ v) + 2 * s⁻¹ * (b ⬝ᵥ v) +
        s⁻¹ * s⁻¹ * (b ⬝ᵥ (A *ᵥ b)) := by
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hMm, h1, dotProduct_smul,
        smul_eq_mul]
      rw [dotProduct_comm v b, hm, smul_dotProduct, smul_eq_mul, dotProduct_comm (A *ᵥ b) b]
      ring
    rw [h2]
    have hsq := Real.sqrt_pos.mpr (show 0 < s ^ d * A⁻¹.det by positivity)
    have hpi : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    rw [show Real.exp (b ⬝ᵥ A *ᵥ b / (2 * s)) *
          ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (s ^ d * A⁻¹.det)) *
        (Real.sqrt (s ^ d * A⁻¹.det) / (2 * Real.pi) ^ ((d : ℝ) / 2) *
          Real.exp (-s * (v ⬝ᵥ A⁻¹ *ᵥ v + 2 * s⁻¹ * b ⬝ᵥ v + s⁻¹ * s⁻¹ * b ⬝ᵥ A *ᵥ b) / 2)) =
        Real.exp (b ⬝ᵥ A *ᵥ b / (2 * s)) *
          Real.exp (-s * (v ⬝ᵥ A⁻¹ *ᵥ v + 2 * s⁻¹ * b ⬝ᵥ v + s⁻¹ * s⁻¹ * b ⬝ᵥ A *ᵥ b) / 2) by
      field_simp, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [lintegral_congr e1, lintegral_add_right_eq_self g m]
  simp only [hg]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _),
    integral_const_mul, hnorm, mul_one]
  refine Filter.Eventually.of_forall fun u => ?_
  unfold gaussianDensity
  positivity
/-- unnormalised Wishart kernel with precision matrix `S`. -/
noncomputable def wm_ker {d : ℕ} (ν : ℝ) (S K : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  open Classical in
  if K.PosDef then K.det ^ ((ν - (d : ℝ) - 1) / 2) * Real.exp (-(Matrix.trace (S * K)) / 2)
  else 0

noncomputable def wm_C (d : ℕ) (ν : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (2 : ℝ) ^ (ν * (d : ℝ) / 2) * S.det ^ (-(ν / 2)) * multivariateGamma d (ν / 2)

theorem wm_ker_nonneg {d : ℕ} (ν : ℝ) (S K : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ wm_ker ν S K := by
  unfold wm_ker
  split_ifs with h
  · exact mul_nonneg (Real.rpow_nonneg h.det_pos.le _) (Real.exp_pos _).le
  · exact le_rfl

theorem wm_ker_meas (d : ℕ) (ν : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun z : Upper d → ℝ => wm_ker ν S (symmetricMatrix z)) := by
  unfold wm_ker
  refine Measurable.ite (wm_meas d) ?_ measurable_const
  have h1 : Measurable (fun z : Upper d → ℝ => (symmetricMatrix z).det) :=
    (wm_symm_cont d).matrix_det.measurable
  have h2 : Measurable (fun z : Upper d → ℝ => Matrix.trace (S * symmetricMatrix z)) :=
    (Continuous.matrix_trace (continuous_const.matrix_mul (wm_symm_cont d))).measurable
  exact (h1.pow_const _).mul (Real.measurable_exp.comp (h2.neg.div_const 2))

theorem wm_symm_bord' (d : ℕ) (p : ℝ × (Fin d → ℝ) × (Upper d → ℝ)) :
    symmetricMatrix ((wm_Psi d).symm p) = wm_bord p.1 p.2.1 (symmetricMatrix p.2.2) := by
  rw [wm_symm_bord, MeasurableEquiv.apply_symm_apply]

theorem wm_trace_vmv {d : ℕ} (b : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (Matrix.vecMulVec b b * A) = b ⬝ᵥ (A *ᵥ b) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem wm_const (d : ℕ) (ν s D' : ℝ) (hs : 0 < s) (hD : 0 < D') :
    ((1 / (s / 2)) ^ ((ν - (d : ℝ)) / 2) * Real.Gamma ((ν - (d : ℝ)) / 2)) *
        ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (s ^ d)) *
        ((2 : ℝ) ^ (ν * (d : ℝ) / 2) * D' ^ (-(ν / 2)) * multivariateGamma d (ν / 2)) =
      (2 : ℝ) ^ (ν * ((d + 1 : ℕ) : ℝ) / 2) * (s * D') ^ (-(ν / 2)) *
        multivariateGamma (d + 1) (ν / 2) := by
  have e1 : (1 / (s / 2)) ^ ((ν - (d : ℝ)) / 2) =
      (2 : ℝ) ^ ((ν - (d : ℝ)) / 2) * s ^ (-((ν - (d : ℝ)) / 2)) := by
    rw [show 1 / (s / 2) = 2 * s⁻¹ by field_simp, Real.mul_rpow two_pos.le (inv_pos.2 hs).le,
      Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  have e2 : (2 * Real.pi) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) :=
    Real.mul_rpow two_pos.le Real.pi_pos.le
  have e3 : Real.sqrt (s ^ d) = s ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1; ring
  have e4 : (s * D') ^ (-(ν / 2)) = s ^ (-(ν / 2)) * D' ^ (-(ν / 2)) :=
    Real.mul_rpow hs.le hD.le
  have e5 : multivariateGamma (d + 1) (ν / 2) =
      Real.pi ^ (((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) - 1) / 4) *
        ((∏ j : Fin d, Real.Gamma (ν / 2 - (j.val : ℝ) / 2)) *
          Real.Gamma (ν / 2 - (d : ℝ) / 2)) := by
    unfold multivariateGamma
    rw [Fin.prod_univ_castSucc]
    simp
  have e6 : (2 : ℝ) ^ (ν * ((d + 1 : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ ((ν - (d : ℝ)) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (ν * (d : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  have e7 : s ^ (-(ν / 2)) = s ^ (-((ν - (d : ℝ)) / 2)) / s ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_sub hs]
    congr 1; ring
  have e8 : Real.pi ^ (((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) - 1) / 4) =
      Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) * ((d : ℝ) - 1) / 4) := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1; push_cast; ring
  have e9 : Real.Gamma ((ν - (d : ℝ)) / 2) = Real.Gamma (ν / 2 - (d : ℝ) / 2) := by
    congr 1; ring
  rw [e5, e1, e2, e3, e4, e6, e7, e8, e9]
  unfold multivariateGamma
  ring

theorem wm_norm_step (d : ℕ)
    (ih : ∀ (ν : ℝ) (S : Matrix (Fin d) (Fin d) ℝ), (d : ℝ) - 1 < ν → S.PosDef →
      ∫⁻ z : Upper d → ℝ, ENNReal.ofReal (wm_ker ν S (symmetricMatrix z)) =
        ENNReal.ofReal (wm_C d ν S))
    (ν s : ℝ) (b : Fin d → ℝ) (S2 : Matrix (Fin d) (Fin d) ℝ) (hν : (d : ℝ) < ν)
    (hS : (wm_bord s b S2).PosDef) :
    ∫⁻ z : Upper (d + 1) → ℝ,
        ENNReal.ofReal (wm_ker ν (wm_bord s b S2) (symmetricMatrix z)) =
      ENNReal.ofReal (wm_C (d + 1) ν (wm_bord s b S2)) := by
  obtain ⟨hs, hS'⟩ := wm_bord_schur s b S2 hS
  set S' := S2 - s⁻¹ • Matrix.vecMulVec b b with hS'def
  set α : ℝ := (ν - ((d + 1 : ℕ) : ℝ) - 1) / 2 with hαdef
  have hα1 : α + 1 = (ν - (d : ℝ)) / 2 := by rw [hαdef]; push_cast; ring
  have hα : -1 < α := by
    have : 0 < α + 1 := by rw [hα1]; linarith
    linarith
  set G : ℝ := (1 / (s / 2)) ^ (α + 1) * Real.Gamma (α + 1) with hG
  have hGpos : 0 < G :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  set K1 : ℝ := G * ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (s ^ d)) with hK1
  have hsd : 0 < Real.sqrt (s ^ d) := Real.sqrt_pos.mpr (by positivity)
  have hK1pos : 0 < K1 :=
    mul_pos hGpos (div_pos (Real.rpow_pos_of_pos (by positivity) _) hsd)
  set f : (Upper (d + 1) → ℝ) → ENNReal :=
    fun z => ENNReal.ofReal (wm_ker ν (wm_bord s b S2) (symmetricMatrix z)) with hf
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (wm_ker_meas (d + 1) ν _)
  set F : ℝ × (Fin d → ℝ) × (Upper d → ℝ) → ENNReal := fun p => f ((wm_Psi d).symm p) with hF
  have hFm : Measurable F := hfm.comp (wm_Psi d).symm.measurable
  have hFval : ∀ p, F p = ENNReal.ofReal
      (wm_ker ν (wm_bord s b S2) (wm_bord p.1 p.2.1 (symmetricMatrix p.2.2))) := by
    intro p
    simp only [hF, hf]
    rw [wm_symm_bord']
  have step1 : ∫⁻ z, f z = ∫⁻ p, F p :=
    ((MeasurePreserving.symm _ (wm_Psi_mp d)).lintegral_comp hfm).symm
  have step2 : ∫⁻ p, F p = ∫⁻ y : (Fin d → ℝ) × (Upper d → ℝ), ∫⁻ x : ℝ, F (x, y) :=
    lintegral_prod_symm _ hFm.aemeasurable
  have hHm : Measurable (fun y : (Fin d → ℝ) × (Upper d → ℝ) => ∫⁻ x : ℝ, F (x, y)) :=
    hFm.lintegral_prod_left'
  have step3 : ∫⁻ y : (Fin d → ℝ) × (Upper d → ℝ), ∫⁻ x : ℝ, F (x, y) =
      ∫⁻ z' : Upper d → ℝ, ∫⁻ v : Fin d → ℝ, ∫⁻ x : ℝ, F (x, v, z') :=
    lintegral_prod_symm _ hHm.aemeasurable
  have hpt : ∀ z' : Upper d → ℝ, ∫⁻ v : Fin d → ℝ, ∫⁻ x : ℝ, F (x, v, z') =
      ENNReal.ofReal K1 * ENNReal.ofReal (wm_ker ν S' (symmetricMatrix z')) := by
    intro z'
    by_cases hA : (symmetricMatrix z').PosDef
    · set A := symmetricMatrix z' with hAdef
      have hD : 0 < A.det := hA.det_pos
      have hDα : 0 < A.det ^ α := Real.rpow_pos_of_pos hD _
      have hx : ∀ v : Fin d → ℝ, ∫⁻ x : ℝ, F (x, v, z') = ENNReal.ofReal
          (A.det ^ α * Real.exp (-(s * (v ⬝ᵥ (A⁻¹ *ᵥ v)) +
            (2 * (b ⬝ᵥ v) + Matrix.trace (S2 * A))) / 2) * G) := by
        intro v
        rw [hG, ← wm_inner (v ⬝ᵥ (A⁻¹ *ᵥ v)) s α A.det
          (2 * (b ⬝ᵥ v) + Matrix.trace (S2 * A)) hs hα hD]
        refine lintegral_congr fun x => ?_
        rw [hFval]
        congr 1
        simp only
        unfold wm_ker
        by_cases hx : 0 < x - v ⬝ᵥ (A⁻¹ *ᵥ v)
        · rw [if_pos ((wm_bord_posDef_iff _ _ _ hA).mpr hx), if_pos hx,
            wm_bord_det₁ _ _ _ hD.ne', wm_bord_trace, mul_comm A.det, add_assoc]
        · rw [if_neg (fun h => hx ((wm_bord_posDef_iff _ _ _ hA).mp h)), if_neg hx]
      have e : ∀ v : Fin d → ℝ, ENNReal.ofReal
          (A.det ^ α * Real.exp (-(s * (v ⬝ᵥ (A⁻¹ *ᵥ v)) +
            (2 * (b ⬝ᵥ v) + Matrix.trace (S2 * A))) / 2) * G) =
          ENNReal.ofReal (A.det ^ α * G * Real.exp (-(Matrix.trace (S2 * A)) / 2)) *
            ENNReal.ofReal (Real.exp (-(s * (v ⬝ᵥ (A⁻¹ *ᵥ v)) + 2 * (b ⬝ᵥ v)) / 2)) := by
        intro v
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show -(s * (v ⬝ᵥ (A⁻¹ *ᵥ v)) + (2 * (b ⬝ᵥ v) + Matrix.trace (S2 * A))) / 2 =
          -(Matrix.trace (S2 * A)) / 2 + -(s * (v ⬝ᵥ (A⁻¹ *ᵥ v)) + 2 * (b ⬝ᵥ v)) / 2 by ring,
          Real.exp_add]
        ring
      rw [lintegral_congr hx, lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        wm_gaussv A hA s hs b, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hK1pos.le]
      congr 1
      unfold wm_ker
      rw [if_pos hA]
      have t1 : Matrix.trace (S' * A) = Matrix.trace (S2 * A) - s⁻¹ * (b ⬝ᵥ (A *ᵥ b)) := by
        rw [hS'def, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
          wm_trace_vmv, smul_eq_mul]
      have t2 : A⁻¹.det = (A.det)⁻¹ := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have hsD : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hD
      have t3 : Real.sqrt (s ^ d * A⁻¹.det) = Real.sqrt (s ^ d) * (Real.sqrt A.det)⁻¹ := by
        rw [t2, Real.sqrt_mul (by positivity), Real.sqrt_inv]
      have t4 : A.det ^ ((ν - (d : ℝ) - 1) / 2) = A.det ^ α * Real.sqrt A.det := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD]
        congr 1
        rw [hαdef]; push_cast; ring
      have t5 : Real.exp (-(Matrix.trace (S' * A)) / 2) =
          Real.exp (-(Matrix.trace (S2 * A)) / 2) * Real.exp ((b ⬝ᵥ (A *ᵥ b)) / (2 * s)) := by
        rw [← Real.exp_add, t1]
        congr 1
        field_simp
        ring
      rw [t3, t4, t5, hK1]
      field_simp
    · have hx : ∀ (v : Fin d → ℝ) (x : ℝ), F (x, v, z') = 0 := by
        intro v x
        rw [hFval]
        unfold wm_ker
        rw [if_neg (fun h => hA (wm_bord_posDef_block _ _ _ h))]
        simp
      simp only [hx, lintegral_zero]
      unfold wm_ker
      rw [if_neg hA]
      simp
  rw [show (∫⁻ z : Upper (d + 1) → ℝ,
      ENNReal.ofReal (wm_ker ν (wm_bord s b S2) (symmetricMatrix z))) = ∫⁻ z, f z from rfl,
    step1, step2, step3, lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ih ν S' (by linarith) hS', ← ENNReal.ofReal_mul hK1pos.le]
  congr 1
  unfold wm_C
  rw [wm_bord_det₂ s b S2 hs.ne', hK1, hG, hα1]
  exact wm_const d ν s S'.det hs hS'.det_pos

theorem wm_norm (d : ℕ) : ∀ (ν : ℝ) (S : Matrix (Fin d) (Fin d) ℝ), (d : ℝ) - 1 < ν → S.PosDef →
    ∫⁻ z : Upper d → ℝ, ENNReal.ofReal (wm_ker ν S (symmetricMatrix z)) =
      ENNReal.ofReal (wm_C d ν S) := by
  induction d with
  | zero =>
    intro ν S _ _
    have : IsEmpty (Upper 0) := ⟨fun u => u.1.1.elim0⟩
    have hv : (volume : Measure (Upper 0 → ℝ)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_univ]; simp
    rw [lintegral_unique, hv, mul_one]
    congr 1
    unfold wm_ker wm_C multivariateGamma
    rw [if_pos (wm_posDef_empty _)]
    simp
  | succ d ih =>
    intro ν S hν hS
    have hSe := wm_bord_eta S hS.isHermitian
    rw [hSe] at hS ⊢
    exact wm_norm_step d ih ν _ _ _ (by push_cast at hν; linarith) hS
/-- the symmetric matrix pairing with the coordinates -/
noncomputable def wm_theta {d : ℕ} (t : Upper d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (if i = j then 1 else (1 / 2 : ℝ)) * t (upperIndex i j)

theorem wm_upperIndex_comm {d : ℕ} (i j : Fin d) : upperIndex i j = upperIndex j i := by
  apply Subtype.ext
  simp [upperIndex, min_comm, max_comm]

theorem wm_sum_upper {d : ℕ} (g : Upper d → ℝ) :
    ∑ i, ∑ j, (if i = j then 1 else (1 / 2 : ℝ)) * g (upperIndex i j) = ∑ u, g u := by
  have key : ∀ i j : Fin d, (if i = j then 1 else (1 / 2 : ℝ)) * g (upperIndex i j) =
      (if i ≤ j then g (upperIndex i j) / 2 else 0) +
        (if j ≤ i then g (upperIndex j i) / 2 else 0) := by
    intro i j
    rw [wm_upperIndex_comm j i]
    rcases lt_trichotomy i j with h | h | h
    · simp [h.ne, h.le, not_le.mpr h]
      ring
    · subst h
      simp
    · simp [h.ne', h.le, not_le.mpr h]
      ring
  simp only [key, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j ≤ i then g (upperIndex j i) / 2 else 0)]
  have h2 : ∑ u : Upper d, g u = ∑ i, ∑ j, if i ≤ j then g (upperIndex i j) else 0 := by
    rw [← Fintype.sum_prod_type
      (f := fun p : Fin d × Fin d => if p.1 ≤ p.2 then g (upperIndex p.1 p.2) else 0),
      ← Finset.sum_filter,
      Finset.sum_subtype (Finset.univ.filter fun p : Fin d × Fin d => p.1 ≤ p.2)
        (p := fun p => p.1 ≤ p.2) (by simp)]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    apply Subtype.ext
    simp [upperIndex, min_eq_left u.2, max_eq_right u.2]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem wm_trace_theta {d : ℕ} (t z : Upper d → ℝ) :
    Matrix.trace (wm_theta t * symmetricMatrix z) = ∑ u, t u * z u := by
  rw [← wm_sum_upper (fun u => t u * z u)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, wm_theta, symmetricMatrix]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [wm_upperIndex_comm j i]
  ring

theorem wm_theta_herm {d : ℕ} (t : Upper d → ℝ) : (wm_theta t).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, wm_theta, star_trivial, wm_upperIndex_comm j i,
    eq_comm (a := j)]

theorem wm_theta_smul {d : ℕ} (s : ℝ) (t : Upper d → ℝ) : wm_theta (s • t) = s • wm_theta t := by
  ext i j
  simp only [wm_theta, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

noncomputable def wm_q (d : ℕ) (W : Matrix (Fin d) (Fin d) ℝ) : MvPolynomial (Upper d) ℝ :=
  1 - Matrix.det (1 - W.map MvPolynomial.C * (2 • traceParameter d))

theorem wm_taylor_eq {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    wishartTaylor ν W m = ∑ k ∈ Finset.range (m + 1),
      MvPolynomial.C ((∏ j ∈ Finset.range k, (ν / 2 + (j : ℝ))) / (k.factorial : ℝ)) *
        wm_q d W ^ k := rfl

theorem wm_eval_q {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (t : Upper d → ℝ) :
    MvPolynomial.eval t (wm_q d W) = 1 - Matrix.det (1 - W * (2 • wm_theta t)) := by
  unfold wm_q
  rw [map_sub, map_one, RingHom.map_det]
  congr 2
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.smul_apply, map_sub, map_mul, map_nsmul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, traceParameter, wm_theta]
  congr 1
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem wm_ker_tilt {d : ℕ} (ν : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (t z : Upper d → ℝ) :
    wm_ker ν S (symmetricMatrix z) * Real.exp (∑ u, t u * z u) =
      wm_ker ν (S - 2 • wm_theta t) (symmetricMatrix z) := by
  unfold wm_ker
  split_ifs with h
  · rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, wm_trace_theta,
      mul_assoc, ← Real.exp_add]
    congr 2
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · simp

theorem wm_dens_eq {d : ℕ} (ν : ℝ) (W K : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef) :
    wishartDensity ν W K = wm_ker ν W⁻¹ K / wm_C d ν W⁻¹ := by
  have e : (W⁻¹.det) ^ (-(ν / 2)) = W.det ^ (ν / 2) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hW.det_pos.le,
      Real.rpow_neg hW.det_pos.le, inv_inv]
  unfold wishartDensity wm_ker wm_C
  rw [e]
  split_ifs with h
  · rfl
  · simp

theorem wm_of_lint {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hm : Measurable f) (R : ℝ) (hR : 0 ≤ R)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal R) :
    Integrable f μ ∧ ∫ x, f x ∂μ = R := by
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0), h]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hm.aestronglyMeasurable, h, ENNReal.toReal_ofReal hR]

theorem wm_dens_meas {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef) :
    Measurable (fun z : Upper d → ℝ => wishartDensity ν W (symmetricMatrix z)) := by
  have : (fun z : Upper d → ℝ => wishartDensity ν W (symmetricMatrix z)) =
      fun z => wm_ker ν W⁻¹ (symmetricMatrix z) / wm_C d ν W⁻¹ :=
    funext fun z => wm_dens_eq ν W _ hW
  rw [this]
  exact (wm_ker_meas d ν _).div_const _

theorem wm_C_pos {d : ℕ} (ν : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (hν : (d : ℝ) - 1 < ν) : 0 < wm_C d ν S :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hS.det_pos _))
    (mvGamma_pos d (ν / 2) (by linarith))

theorem wm_dens_nonneg {d : ℕ} (ν : ℝ) (W K : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef)
    (hν : (d : ℝ) - 1 < ν) : 0 ≤ wishartDensity ν W K := by
  rw [wm_dens_eq ν W K hW]
  exact div_nonneg (wm_ker_nonneg _ _ _) (wm_C_pos ν _ hW.inv hν).le

/-- the Laplace transform of the Wishart density -/
theorem wm_mgf_lint {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef)
    (hν : (d : ℝ) - 1 < ν) (t : Upper d → ℝ) (ht : (W⁻¹ - 2 • wm_theta t).PosDef) :
    ∫⁻ z : Upper d → ℝ, ENNReal.ofReal
        (wishartDensity ν W (symmetricMatrix z) * Real.exp (∑ u, t u * z u)) =
      ENNReal.ofReal ((1 - MvPolynomial.eval t (wm_q d W)) ^ (-(ν / 2))) := by
  have hC := wm_C_pos ν _ hW.inv hν
  have e1 : ∀ z : Upper d → ℝ, ENNReal.ofReal
      (wishartDensity ν W (symmetricMatrix z) * Real.exp (∑ u, t u * z u)) =
      ENNReal.ofReal (wm_C d ν W⁻¹)⁻¹ *
        ENNReal.ofReal (wm_ker ν (W⁻¹ - 2 • wm_theta t) (symmetricMatrix z)) := by
    intro z
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hC).le, ← wm_ker_tilt, wm_dens_eq ν W _ hW]
    congr 1
    ring
  rw [lintegral_congr e1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, wm_norm d ν _ hν ht,
    ← ENNReal.ofReal_mul (inv_pos.mpr hC).le]
  congr 1
  have hWu : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  have hfac : W⁻¹ - 2 • wm_theta t = W⁻¹ * (1 - W * (2 • wm_theta t)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hWu,
      Matrix.one_mul]
  have ha : 0 < W⁻¹.det := hW.inv.det_pos
  have hab : 0 < W⁻¹.det * (1 - W * (2 • wm_theta t)).det := by
    rw [← Matrix.det_mul, ← hfac]; exact ht.det_pos
  have hb : 0 < (1 - W * (2 • wm_theta t)).det := by
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  rw [wm_eval_q, sub_sub_cancel]
  unfold wm_C
  rw [hfac, Matrix.det_mul, Real.mul_rpow ha.le hb.le]
  have h1 := Real.rpow_pos_of_pos ha (-(ν / 2))
  have h2 := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) (ν * (d : ℝ) / 2)
  have h3 := mvGamma_pos d (ν / 2) (by linarith)
  field_simp
theorem wm_det_pos {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef)
    (t : Upper d → ℝ) (ht : (W⁻¹ - 2 • wm_theta t).PosDef) :
    0 < 1 - MvPolynomial.eval t (wm_q d W) := by
  have hWu : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  have hfac : W⁻¹ - 2 • wm_theta t = W⁻¹ * (1 - W * (2 • wm_theta t)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hWu,
      Matrix.one_mul]
  have ha : 0 < W⁻¹.det := hW.inv.det_pos
  have hab : 0 < W⁻¹.det * (1 - W * (2 • wm_theta t)).det := by
    rw [← Matrix.det_mul, ← hfac]; exact ht.det_pos
  rw [wm_eval_q, sub_sub_cancel]
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith

theorem wm_pd_lower {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin d → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) := by
  have hH := hS.isHermitian
  set U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) with hU
  set ev : Fin d → ℝ := hH.eigenvalues with hev
  have hevpos : ∀ i, 0 < ev i := fun i => hS.eigenvalues_pos i
  have hUU : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hUU' : U * Uᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hKs : S = U * Matrix.diagonal ev * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  have hquad : ∀ y : Fin d → ℝ, dotProduct (U *ᵥ y) (S *ᵥ (U *ᵥ y)) = ∑ i, ev i * y i ^ 2 := by
    intro y
    have e1 : S *ᵥ (U *ᵥ y) = U *ᵥ (Matrix.diagonal ev *ᵥ y) := by
      rw [hKs, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
    rw [e1, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
      show (Uᵀ * U)ᵀ = 1 by rw [hUU, Matrix.transpose_one], Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnorm : ∀ y : Fin d → ℝ, dotProduct (U *ᵥ y) (U *ᵥ y) = ∑ i, y i ^ 2 := by
    intro y
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
      show (Uᵀ * U)ᵀ = 1 by rw [hUU, Matrix.transpose_one], Matrix.one_mulVec]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : 0 ≤ ∑ i, (ev i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (hevpos i)).le
  refine ⟨(1 + ∑ i, (ev i)⁻¹)⁻¹, by positivity, fun x => ?_⟩
  have hx : x = U *ᵥ (Uᵀ *ᵥ x) := by rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
  rw [hx, hquad, hnorm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hci : (1 + ∑ i, (ev i)⁻¹)⁻¹ ≤ ev i := by
    apply inv_le_of_inv_le₀ (hevpos i)
    have := Finset.single_le_sum (f := fun i => (ev i)⁻¹)
      (fun j _ => (inv_pos.mpr (hevpos j)).le) (Finset.mem_univ i)
    linarith
  exact mul_le_mul_of_nonneg_right hci (sq_nonneg _)

theorem wm_quad_upper {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ (∑ i, ∑ j, |M i j|) * (x ⬝ᵥ x) := by
  have e : x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, x i * (M i j * x j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hk : ∀ k, x k * x k ≤ x ⬝ᵥ x := fun k =>
    Finset.single_le_sum (f := fun k => x k * x k) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  rw [e]
  calc |∑ i, ∑ j, x i * (M i j * x j)| ≤ ∑ i, ∑ j, |x i * (M i j * x j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |M i j| * (x ⬝ᵥ x) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, show |x i| * (|M i j| * |x j|) = |M i j| * (|x i| * |x j|) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 := hk i
        have h2 := hk j
        have h3 : |x i| * |x i| = x i * x i := abs_mul_abs_self _
        have h4 : |x j| * |x j| = x j * x j := abs_mul_abs_self _
        nlinarith [sq_nonneg (|x i| - |x j|)]
    _ = (∑ i, ∑ j, |M i j|) * (x ⬝ᵥ x) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm

theorem wm_pd_open {d : ℕ} (S Θ0 : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (hΘ : Θ0.IsHermitian) : ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r| < ε → (S - r • Θ0).PosDef := by
  obtain ⟨c, hc, hlow⟩ := wm_pd_lower S hS
  set C : ℝ := ∑ i, ∑ j, |Θ0 i j| with hCdef
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨c / (C + 1), by positivity, fun r hr => ?_⟩
  have hherm : (S - r • Θ0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      hS.isHermitian.eq, hΘ.eq, star_trivial]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm ?_
  intro x hx
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  have hxx : 0 < x ⬝ᵥ x := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
    intro h0
    exact hx (dotProduct_self_eq_zero.mp h0.symm)
  have h1 := hlow x
  have h2 := wm_quad_upper Θ0 x
  have h3 : |r| * (C + 1) < c := by rwa [lt_div_iff₀ (by positivity)] at hr
  have h4 : r * (x ⬝ᵥ (Θ0 *ᵥ x)) ≤ |r| * (C * (x ⬝ᵥ x)) :=
    calc r * (x ⬝ᵥ (Θ0 *ᵥ x)) ≤ |r * (x ⬝ᵥ (Θ0 *ᵥ x))| := le_abs_self _
      _ = |r| * |x ⬝ᵥ (Θ0 *ᵥ x)| := abs_mul _ _
      _ ≤ |r| * (C * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg r)
  have h5 : |r| * C < c := by nlinarith [abs_nonneg r]
  have h6 : |r| * (C * (x ⬝ᵥ x)) < c * (x ⬝ᵥ x) := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right h5 hxx
  linarith

/-- the Wishart law as a measure -/
noncomputable def wm_mu {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    Measure (Upper d → ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (wishartDensity ν W (symmetricMatrix z)))

noncomputable def wm_X {d : ℕ} (t : Upper d → ℝ) : (Upper d → ℝ) → ℝ :=
  fun z => ∑ u, t u * z u

theorem wm_int_iff {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef)
    (hν : (d : ℝ) - 1 < ν) (g : (Upper d → ℝ) → ℝ) :
    Integrable g (wm_mu ν W) ↔
      Integrable (fun z => g z * wishartDensity ν W (symmetricMatrix z)) := by
  unfold wm_mu
  have h := integrable_withDensity_iff (μ := (volume : Measure (Upper d → ℝ)))
    (f := fun z => ENNReal.ofReal (wishartDensity ν W (symmetricMatrix z)))
    (wm_dens_meas ν W hW).ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) (g := g)
  simp only [ENNReal.toReal_ofReal (wm_dens_nonneg ν W _ hW hν)] at h
  exact h

theorem wm_int_eq {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef)
    (hν : (d : ℝ) - 1 < ν) (g : (Upper d → ℝ) → ℝ) :
    ∫ z, g z ∂(wm_mu ν W) = ∫ z, g z * wishartDensity ν W (symmetricMatrix z) := by
  unfold wm_mu
  have h := integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure (Upper d → ℝ)))
    (f := fun z => ENNReal.ofReal (wishartDensity ν W (symmetricMatrix z)))
    (wm_dens_meas ν W hW).ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g
  simp only [ENNReal.toReal_ofReal (wm_dens_nonneg ν W _ hW hν), smul_eq_mul] at h
  rw [h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)

theorem wm_X_cont {d : ℕ} (t : Upper d → ℝ) : Continuous (wm_X t) := by
  unfold wm_X
  exact continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_apply u)

theorem wm_exp_fact {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef)
    (hν : (d : ℝ) - 1 < ν) (s : ℝ) (t : Upper d → ℝ)
    (hpd : (W⁻¹ - 2 • wm_theta (s • t)).PosDef) :
    Integrable (fun z => Real.exp (s * wm_X t z)) (wm_mu ν W) ∧
      ProbabilityTheory.mgf (wm_X t) (wm_mu ν W) s =
        (1 - MvPolynomial.eval (s • t) (wm_q d W)) ^ (-(ν / 2)) := by
  have hpos := wm_det_pos W hW (s • t) hpd
  have e : ∀ z : Upper d → ℝ, ∑ u, (s • t) u * z u = s * wm_X t z := by
    intro z
    unfold wm_X
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by simp [mul_assoc]
  have hl := wm_mgf_lint ν W hW hν (s • t) hpd
  simp only [e] at hl
  have hm : Measurable (fun z : Upper d → ℝ =>
      wishartDensity ν W (symmetricMatrix z) * Real.exp (s * wm_X t z)) :=
    (wm_dens_meas ν W hW).mul
      (Real.continuous_exp.comp (continuous_const.mul (wm_X_cont t))).measurable
  obtain ⟨h1, h2⟩ := wm_of_lint volume _
    (fun z => mul_nonneg (wm_dens_nonneg ν W _ hW hν) (Real.exp_pos _).le) hm _
    (Real.rpow_nonneg hpos.le _) hl
  constructor
  · rw [wm_int_iff ν W hW hν]
    simpa only [mul_comm] using h1
  · unfold ProbabilityTheory.mgf
    rw [wm_int_eq ν W hW hν, ← h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)

theorem wm_interior {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef) (t : Upper d → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, |s| < ε → (W⁻¹ - 2 • wm_theta (s • t)).PosDef := by
  obtain ⟨ε, hε, h⟩ := wm_pd_open W⁻¹ (wm_theta t) hW.inv (wm_theta_herm t)
  refine ⟨ε / 2, by positivity, fun s hs => ?_⟩
  have e : 2 • wm_theta (s • t) = (2 * s) • wm_theta t := by
    rw [wm_theta_smul]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [e]
  apply h
  rw [abs_mul, abs_two]
  linarith

/-- restriction of a polynomial to the line through `t` -/
noncomputable def wm_line {d : ℕ} (t : Upper d → ℝ) :
    MvPolynomial (Upper d) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval (fun u => Polynomial.C (t u) * Polynomial.X)

theorem wm_line_eval {d : ℕ} (t : Upper d → ℝ) (p : MvPolynomial (Upper d) ℝ) (s : ℝ) :
    (wm_line t p).eval s = MvPolynomial.eval (s • t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [wm_line]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p u hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    simp only [wm_line, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]
    ring

theorem wm_line_taylor {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (t : Upper d → ℝ) (n : ℕ) :
    (wm_T (ν / 2) n).comp (wm_line t (wm_q d W)) = wm_line t (wishartTaylor ν W n) := by
  rw [wm_taylor_eq]
  unfold wm_T
  simp [wm_line, Polynomial.sum_comp]

/-- the moments along a line -/
theorem wm_moment_line {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef)
    (hν : (d : ℝ) - 1 < ν) (t : Upper d → ℝ) (n : ℕ) :
    0 ∈ interior (ProbabilityTheory.integrableExpSet (wm_X t) (wm_mu ν W)) ∧
    ∫ z, wm_X t z ^ n * wishartDensity ν W (symmetricMatrix z) =
      (n.factorial : ℝ) * (wm_line t (wishartTaylor ν W n)).coeff n := by
  obtain ⟨ε, hε, hpd⟩ := wm_interior W hW t
  have hint : 0 ∈ interior (ProbabilityTheory.integrableExpSet (wm_X t) (wm_mu ν W)) := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) fun s hs => ?_
    exact (wm_exp_fact ν W hW hν s t (hpd s (abs_lt.mpr hs))).1
  refine ⟨hint, ?_⟩
  have hev : ProbabilityTheory.mgf (wm_X t) (wm_mu ν W) =ᶠ[nhds 0]
      fun s => (1 - (wm_line t (wm_q d W)).eval s) ^ (-(ν / 2)) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with s hs
    rw [(wm_exp_fact ν W hW hν s t (hpd s (abs_lt.mpr hs))).2, wm_line_eval]
  have hq0 : (wm_line t (wm_q d W)).eval 0 = 0 := by
    have h0 : wm_theta (0 : Upper d → ℝ) = 0 := by
      ext i j
      simp [wm_theta]
    rw [wm_line_eval, wm_eval_q, zero_smul, h0]
    simp
  have h1 := ProbabilityTheory.iteratedDeriv_mgf_zero hint n
  rw [hev.iteratedDeriv_eq n, wm_deriv _ hq0 (ν / 2) n, wm_line_taylor, wm_int_eq ν W hW hν]
    at h1
  rw [h1]
  rfl
theorem wm_line_coeff {d : ℕ} (t : Upper d → ℝ) (p : MvPolynomial (Upper d) ℝ) (n : ℕ) :
    (wm_line t p).coeff n = ∑ e ∈ p.support,
      if (e.sum fun _ k => k) = n then p.coeff e * ∏ u, t u ^ e u else 0 := by
  have hm : ∀ (e : Upper d →₀ ℕ) (c : ℝ), wm_line t (MvPolynomial.monomial e c) =
      Polynomial.C (c * ∏ u, t u ^ e u) * Polynomial.X ^ (e.sum fun _ k => k) := by
    intro e c
    unfold wm_line
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by intro i; simp),
      Finsupp.sum_fintype _ _ (by intro i; rfl)]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_pow,
      ← map_prod, map_mul, Polynomial.algebraMap_eq]
    ring
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : (e.sum fun _ k => k) = n
  · rw [if_pos h, if_pos h.symm, mul_one]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), mul_zero]

theorem wm_mono_int {d : ℕ} (hd : 0 < d) (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef)
    (hν : (d : ℝ) - 1 < ν) (k : Upper d → ℕ) :
    Integrable (fun z : Upper d → ℝ =>
      (∏ u, z u ^ k u) * wishartDensity ν W (symmetricMatrix z)) := by
  have : Nonempty (Upper d) := ⟨⟨(⟨0, hd⟩, ⟨0, hd⟩), le_refl _⟩⟩
  set n := ∑ u, k u with hn
  have h1 : ∀ u : Upper d, Integrable (fun z : Upper d → ℝ =>
      |z u| ^ n * wishartDensity ν W (symmetricMatrix z)) := by
    intro u
    have h := ProbabilityTheory.integrable_pow_abs_of_mem_interior_integrableExpSet
      (wm_moment_line ν W hW hν (Pi.single u 1) 0).1 n
    rw [wm_int_iff ν W hW hν] at h
    have e : ∀ z : Upper d → ℝ, wm_X (Pi.single u 1) z = z u := by
      intro z
      simp [wm_X, Pi.single_apply]
    simpa only [e] using h
  have hg : Integrable (fun z : Upper d → ℝ =>
      ∑ u, |z u| ^ n * wishartDensity ν W (symmetricMatrix z)) :=
    integrable_finsetSum _ fun u _ => h1 u
  have hmeas : Measurable (fun z : Upper d → ℝ =>
      (∏ u, z u ^ k u) * wishartDensity ν W (symmetricMatrix z)) :=
    (Finset.measurable_prod _ fun u _ => (measurable_pi_apply u).pow_const _).mul
      (wm_dens_meas ν W hW)
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have hdn := wm_dens_nonneg ν W (symmetricMatrix z) hW hν
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdn, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hdn
  obtain ⟨u0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun u => |z u|)
    Finset.univ_nonempty
  calc |∏ u, z u ^ k u| = ∏ u, |z u| ^ k u := by
        rw [Finset.abs_prod]
        exact Finset.prod_congr rfl fun u _ => abs_pow _ _
    _ ≤ ∏ u, |z u0| ^ k u :=
        Finset.prod_le_prod (fun u _ => pow_nonneg (abs_nonneg _) _)
          (fun u _ => pow_le_pow_left₀ (abs_nonneg _) (hmax u (Finset.mem_univ u)) _)
    _ = |z u0| ^ n := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ ∑ u, |z u| ^ n :=
        Finset.single_le_sum (f := fun u => |z u| ^ n)
          (fun u _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ u0)

theorem wm_mono {d : ℕ} (hd : 0 < d) (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef)
    (hν : (d : ℝ) - 1 < ν) (e0 : Upper d →₀ ℕ) :
    ∫ z : Upper d → ℝ, (∏ u, z u ^ e0 u) * wishartDensity ν W (symmetricMatrix z) =
      (∏ u, ((e0 u).factorial : ℝ)) *
        (wishartTaylor ν W (e0.sum fun _ k => k)).coeff e0 := by
  classical
  have hsum : (e0.sum fun _ k => k) = ∑ u, e0 u := Finsupp.sum_fintype _ _ (by intro i; rfl)
  set n := (e0.sum fun _ k => k) with hn
  set Q := wishartTaylor ν W n with hQ
  set m' : (Upper d → ℕ) → ℝ := fun k =>
    ∫ z : Upper d → ℝ, (∏ u, z u ^ k u) * wishartDensity ν W (symmetricMatrix z) with hm'
  have hline : ∀ t : Upper d → ℝ,
      ∑ k ∈ Finset.piAntidiag Finset.univ n,
        ((Nat.multinomial Finset.univ k : ℕ) : ℝ) * m' k * ∏ u, t u ^ k u =
      (n.factorial : ℝ) * (wm_line t Q).coeff n := by
    intro t
    rw [← (wm_moment_line ν W hW hν t n).2]
    have e1 : ∀ z : Upper d → ℝ, wm_X t z ^ n * wishartDensity ν W (symmetricMatrix z) =
        ∑ k ∈ Finset.piAntidiag Finset.univ n,
          (((Nat.multinomial Finset.univ k : ℕ) : ℝ) * ∏ u, t u ^ k u) *
            ((∏ u, z u ^ k u) * wishartDensity ν W (symmetricMatrix z)) := by
      intro z
      unfold wm_X
      rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_pow, Finset.prod_mul_distrib]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e1),
      integral_finsetSum _ fun k _ => (wm_mono_int hd ν W hW hν k).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    ring
  set PL : MvPolynomial (Upper d) ℝ := ∑ k ∈ Finset.piAntidiag Finset.univ n,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k)
      (((Nat.multinomial Finset.univ k : ℕ) : ℝ) * m' k) with hPL
  set PR : MvPolynomial (Upper d) ℝ := ∑ e ∈ Q.support,
    if (e.sum fun _ k => k) = n then
      MvPolynomial.monomial e ((n.factorial : ℝ) * Q.coeff e) else 0 with hPR
  have hEq : PL = PR := by
    apply MvPolynomial.funext
    intro t
    rw [hPL, hPR, map_sum, map_sum]
    have e2 : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset (Upper d)) n,
        MvPolynomial.eval t (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k)
          (((Nat.multinomial Finset.univ k : ℕ) : ℝ) * m' k)) =
        ((Nat.multinomial Finset.univ k : ℕ) : ℝ) * m' k * ∏ u, t u ^ k u := by
      intro k _
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by intro i; simp)]
      rfl
    rw [Finset.sum_congr rfl e2, hline t, wm_line_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : (e.sum fun _ k => k) = n
    · rw [if_pos h, if_pos h, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (by intro i; simp)]
      ring
    · rw [if_neg h, if_neg h, map_zero, mul_zero]
  have hc := congrArg (MvPolynomial.coeff e0) hEq
  have hL : MvPolynomial.coeff e0 PL =
      ((Nat.multinomial Finset.univ (⇑e0) : ℕ) : ℝ) * m' (⇑e0) := by
    rw [hPL, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (⇑e0)]
    · rw [MvPolynomial.coeff_monomial, if_pos]
      ext u; rfl
    · intro k _ hk
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h
      apply hk
      rw [← h]; rfl
    · intro h
      exfalso
      apply h
      rw [Finset.mem_piAntidiag]
      exact ⟨hsum.symm, fun i _ => Finset.mem_univ i⟩
  have hR : MvPolynomial.coeff e0 PR = (n.factorial : ℝ) * Q.coeff e0 := by
    rw [hPR, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single e0]
    · rw [if_pos rfl, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro e _ he
      by_cases h : (e.sum fun _ k => k) = n
      · rw [if_pos h, MvPolynomial.coeff_monomial, if_neg he]
      · rw [if_neg h, MvPolynomial.coeff_zero]
    · intro h
      rw [if_pos rfl, MvPolynomial.coeff_monomial, if_pos rfl,
        MvPolynomial.notMem_support_iff.mp h, mul_zero]
  rw [hL, hR] at hc
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Upper d)) (⇑e0)
  rw [← hsum] at hspec
  have hspec' : (∏ u, ((e0 u).factorial : ℝ)) * ((Nat.multinomial Finset.univ (⇑e0) : ℕ) : ℝ) =
      (n.factorial : ℝ) := by
    rw [← hspec]; push_cast; rfl
  have hpos : (0 : ℝ) < ((Nat.multinomial Finset.univ (⇑e0) : ℕ) : ℝ) := by
    exact_mod_cast Nat.multinomial_pos (Finset.univ : Finset (Upper d)) (⇑e0)
  rw [← hspec'] at hc
  have : ((Nat.multinomial Finset.univ (⇑e0) : ℕ) : ℝ) * m' (⇑e0) =
      ((Nat.multinomial Finset.univ (⇑e0) : ℕ) : ℝ) *
        ((∏ u, ((e0 u).factorial : ℝ)) * Q.coeff e0) := by
    rw [hc]; ring
  exact mul_left_cancel₀ hpos.ne' this
/-- CORE 2: polynomial moments of the Wishart density. -/
theorem wishart_moment {d : ℕ} (hd : 0 < d) (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (hW : W.PosDef) (hν : (d : ℝ) - 1 < ν) (p : MvPolynomial (Upper d) ℝ) :
    (∫ z : Upper d → ℝ, MvPolynomial.eval z p * wishartDensity ν W (symmetricMatrix z)) =
      wishartMoment ν W p := by
  have e1 : ∀ z : Upper d → ℝ, MvPolynomial.eval z p * wishartDensity ν W (symmetricMatrix z) =
      ∑ e ∈ p.support, p.coeff e *
        ((∏ u, z u ^ e u) * wishartDensity ν W (symmetricMatrix z)) := by
    intro z
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e1),
    integral_finsetSum _ fun (e : Upper d →₀ ℕ) _ => (wm_mono_int hd ν W hW hν (fun u => e u)).const_mul _]
  unfold wishartMoment
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_const_mul, wm_mono hd ν W hW hν e, mul_assoc]
  congr 2
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro u _ hu
  rw [Finsupp.notMem_support_iff.mp hu]
  simp

theorem ji_upper_comm {d : ℕ} (i j : Fin d) : upperIndex i j = upperIndex j i := by
  apply Subtype.ext
  simp [upperIndex, min_comm, max_comm]

theorem ji_symm {d : ℕ} (z : Upper d → ℝ) : (symmetricMatrix z).IsHermitian := by
  ext i j
  simp [symmetricMatrix, ji_upper_comm i j]

theorem ji_cont_K {d : ℕ} : Continuous (fun z : Upper d → ℝ => symmetricMatrix z) := by
  refine continuous_matrix fun i j => ?_
  exact continuous_apply _

theorem ji_pd_iff {d : ℕ} (z : Upper d → ℝ) : (symmetricMatrix z).PosDef ↔
    (∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ (symmetricMatrix z *ᵥ x)) ∧ (symmetricMatrix z).det ≠ 0 := by
  constructor
  · intro hK
    refine ⟨fun x => ?_, hK.det_pos.ne'⟩
    have := hK.posSemidef.dotProduct_mulVec_nonneg x
    simpa using this
  · rintro ⟨h1, h2⟩
    have hpsd : (symmetricMatrix z).PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ji_symm z) (fun x => by simpa using h1 x)
    exact hpsd.posDef_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h2))

theorem ji_meas_pd {d : ℕ} : MeasurableSet {z : Upper d → ℝ | (symmetricMatrix z).PosDef} := by
  have e : {z : Upper d → ℝ | (symmetricMatrix z).PosDef} =
      (⋂ x : Fin d → ℝ, {z | 0 ≤ x ⬝ᵥ (symmetricMatrix z *ᵥ x)}) ∩
        {z | (symmetricMatrix z).det ≠ 0} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ji_pd_iff z
  rw [e]
  apply MeasurableSet.inter
  · apply IsClosed.measurableSet
    apply isClosed_iInter
    intro x
    exact isClosed_le continuous_const
      (continuous_const.dotProduct (ji_cont_K.matrix_mulVec continuous_const))
  · apply IsOpen.measurableSet
    exact isOpen_ne_fun ji_cont_K.matrix_det continuous_const

/-- Orthogonal diagonalisation of a positive definite matrix. -/
theorem ji_spectral {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) :
    ∃ (U : Matrix (Fin d) (Fin d) ℝ) (ev : Fin d → ℝ), (∀ i, 0 < ev i) ∧ Uᵀ * U = 1 ∧
      U * Uᵀ = 1 ∧ K = U * Matrix.diagonal ev * Uᵀ ∧ K.det = ∏ i, ev i ∧ K.trace = ∑ i, ev i := by
  have hH := hK.isHermitian
  set U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) with hU
  set ev : Fin d → ℝ := hH.eigenvalues with hev
  have hevpos : ∀ i, 0 < ev i := fun i => hK.eigenvalues_pos i
  have hUU : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hUU' : U * Uᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hKs : K = U * Matrix.diagonal ev * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  refine ⟨U, ev, hevpos, hUU, hUU', hKs, ?_, ?_⟩
  · have := hH.det_eq_prod_eigenvalues
    simpa using this
  · conv_lhs => rw [hKs]
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]

theorem ji_quad_lower {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (x : Fin d → ℝ) :
    A.det * (x ⬝ᵥ x) ≤ A.trace ^ (d - 1) * (x ⬝ᵥ (A *ᵥ x)) := by
  obtain ⟨U, ev, hev, hUU, hUU', hKs, hdet, htr⟩ := ji_spectral A hA
  set y : Fin d → ℝ := Uᵀ *ᵥ x with hy
  have hx : x = U *ᵥ y := by
    rw [hy, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
  have hquad : dotProduct (U *ᵥ y) (A *ᵥ (U *ᵥ y)) = ∑ i, ev i * y i ^ 2 := by
    have e1 : A *ᵥ (U *ᵥ y) = U *ᵥ (Matrix.diagonal ev *ᵥ y) := by
      rw [hKs, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
    rw [e1, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
      show (Uᵀ * U)ᵀ = 1 by rw [hUU, Matrix.transpose_one], Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnorm : dotProduct (U *ᵥ y) (U *ᵥ y) = ∑ i, y i ^ 2 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
      show (Uᵀ * U)ᵀ = 1 by rw [hUU, Matrix.transpose_one], Matrix.one_mulVec]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hx, hquad, hnorm, hdet, htr, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hS : ∀ k, ev k ≤ ∑ j, ev j := fun k =>
    Finset.single_le_sum (fun j _ => (hev j).le) (Finset.mem_univ k)
  have h1 : ∏ k ∈ Finset.univ.erase i, ev k ≤ (∑ j, ev j) ^ (d - 1) := by
    calc ∏ k ∈ Finset.univ.erase i, ev k ≤ ∏ k ∈ Finset.univ.erase i, (∑ j, ev j) :=
          Finset.prod_le_prod (fun k _ => (hev k).le) (fun k _ => hS k)
      _ = (∑ j, ev j) ^ (d - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin]
  rw [← Finset.mul_prod_erase Finset.univ ev (Finset.mem_univ i)]
  have h2 : 0 ≤ ev i * y i ^ 2 := mul_nonneg (hev i).le (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

theorem ji_trace_lower {d : ℕ} (A K : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hK : K.PosDef) :
    A.det * K.trace ≤ A.trace ^ (d - 1) * (A * K).trace := by
  obtain ⟨U, ev, hev, hUU, hUU', hKs, hdet, htr⟩ := ji_spectral K hK
  have e1 : (A * K).trace = ∑ i, ev i * (Uᵀ * A * U) i i := by
    rw [hKs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  have e2 : ∀ i, A.det ≤ A.trace ^ (d - 1) * (Uᵀ * A * U) i i := by
    intro i
    have h := ji_quad_lower A hA (U *ᵥ Pi.single i 1)
    have h1 : (U *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ Pi.single i 1) = 1 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
        show (Uᵀ * U)ᵀ = 1 by rw [hUU, Matrix.transpose_one], Matrix.one_mulVec]
      simp
    have h2 : (U *ᵥ Pi.single i 1) ⬝ᵥ (A *ᵥ (U *ᵥ Pi.single i 1)) = (Uᵀ * A * U) i i := by
      rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
        ← Matrix.mulVec_transpose]
      have hAT : Aᵀ = A := by
        have := hA.isHermitian
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
      simp [Matrix.transpose_mul, Matrix.mul_assoc, hAT]
    rw [h1, h2, mul_one] at h
    exact h
  rw [htr, e1, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [mul_le_mul_of_nonneg_left (e2 i) (hev i).le]

theorem ji_trace_lower' {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : Matrix (Fin d) (Fin d) ℝ, K.PosDef → c * K.trace ≤ (A * K).trace := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨1, one_pos, fun K _ => by simp [Matrix.trace]⟩
  have htr : 0 < A.trace := by
    obtain ⟨U, ev, hev, -, -, -, -, htr⟩ := ji_spectral A hA
    rw [htr]
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    exact Finset.sum_pos (fun i _ => hev i) Finset.univ_nonempty
  have hT : 0 < A.trace ^ (d - 1) := pow_pos htr _
  refine ⟨A.det / A.trace ^ (d - 1), div_pos hA.det_pos hT, fun K hK => ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hT]
  linarith [ji_trace_lower A K hA hK]

/-- Entries of a positive definite matrix are bounded by its trace. -/
theorem ji_entry_le {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) (i j : Fin d) :
    |K i j| ≤ K.trace := by
  have hsym : K j i = K i j := by
    have := congrFun (congrFun hK.isHermitian i) j
    simpa using this
  have hdiag : ∀ k, 0 ≤ K k k := by
    intro k
    have := hK.posSemidef.dotProduct_mulVec_nonneg (Pi.single k 1)
    simpa using this
  have hle : ∀ k, K k k ≤ K.trace := fun k =>
    Finset.single_le_sum (f := fun k => K k k) (fun l _ => hdiag l) (Finset.mem_univ k)
  have h1 := hK.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hK.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.col_apply] at h1 h2
  rw [hsym] at h1 h2
  rw [abs_le]
  constructor <;> linarith [hle i, hle j, hdiag i, hdiag j]

theorem ji_z_le {d : ℕ} (z : Upper d → ℝ) (hK : (symmetricMatrix z).PosDef) (u : Upper d) :
    |z u| ≤ (symmetricMatrix z).trace := by
  have h := ji_entry_le _ hK u.1.1 u.1.2
  have e : upperIndex u.1.1 u.1.2 = u := by
    apply Subtype.ext
    simp [upperIndex, min_eq_left u.2, max_eq_right u.2]
  simpa [symmetricMatrix, e] using h

theorem ji_poly_growth {d : ℕ} (p : MvPolynomial (Upper d) ℝ) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ (z : Upper d → ℝ) (t : ℝ), 0 ≤ t → (∀ u, |z u| ≤ t) →
      |MvPolynomial.eval z p| ≤ C * (1 + t) ^ m := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨|a|, 0, abs_nonneg a, fun z t _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨C1, m1, hC1, h1⟩ := hp
    obtain ⟨C2, m2, hC2, h2⟩ := hq
    refine ⟨C1 + C2, m1 + m2, add_nonneg hC1 hC2, fun z t ht0 ht => ?_⟩
    have hb : (1 : ℝ) ≤ 1 + t := by linarith
    have e1 : (1 + t) ^ m1 ≤ (1 + t) ^ (m1 + m2) := pow_le_pow_right₀ hb (Nat.le_add_right _ _)
    have e2 : (1 + t) ^ m2 ≤ (1 + t) ^ (m1 + m2) := pow_le_pow_right₀ hb (Nat.le_add_left _ _)
    rw [map_add]
    calc |MvPolynomial.eval z p + MvPolynomial.eval z q|
        ≤ |MvPolynomial.eval z p| + |MvPolynomial.eval z q| := abs_add_le _ _
      _ ≤ C1 * (1 + t) ^ m1 + C2 * (1 + t) ^ m2 := add_le_add (h1 z t ht0 ht) (h2 z t ht0 ht)
      _ ≤ C1 * (1 + t) ^ (m1 + m2) + C2 * (1 + t) ^ (m1 + m2) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hC1) (mul_le_mul_of_nonneg_left e2 hC2)
      _ = (C1 + C2) * (1 + t) ^ (m1 + m2) := by ring
  | mul_X p u hp =>
    obtain ⟨C, m, hC, h⟩ := hp
    refine ⟨C, m + 1, hC, fun z t ht0 ht => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h z t ht0 ht) ((ht u).trans (by linarith)) (abs_nonneg _)
      (mul_nonneg hC (pow_nonneg (by linarith) _))

theorem ji_pow_le_exp (c : ℝ) (hc : 0 < c) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ^ M ≤ C * Real.exp (c * t) := by
  refine ⟨(M.factorial : ℝ) / c ^ M, by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hc.le ht) M
  have hf : (0 : ℝ) < (M.factorial : ℝ) := by positivity
  have hcM : 0 < c ^ M := pow_pos hc M
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hcM]
  linarith

theorem ji_exp_absorb (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      s ^ ((n : ℝ) / 2) * Real.exp (-lam * s / 2) ≤ C * Real.exp (-lam * s / 4) := by
  obtain ⟨C, hC, h⟩ := ji_pow_le_exp (lam / 4) (by positivity) n
  refine ⟨1 + C, by linarith, fun s hs => ?_⟩
  have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  have h1 : s ^ ((n : ℝ) / 2) ≤ (1 + C) * Real.exp (lam / 4 * s) := by
    have he : 1 ≤ Real.exp (lam / 4 * s) := Real.one_le_exp (by positivity)
    rcases le_total s 1 with h01 | h01
    · have : s ^ ((n : ℝ) / 2) ≤ 1 := Real.rpow_le_one hs h01 hn
      nlinarith
    · have : s ^ ((n : ℝ) / 2) ≤ s ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h01 (by linarith)
      rw [Real.rpow_natCast] at this
      nlinarith [h s hs]
  have e : Real.exp (-lam * s / 4) = Real.exp (lam / 4 * s) * Real.exp (-lam * s / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

theorem ji_prod_le {d n : ℕ} (x : Fin d → ℝ) (index : Fin n → Fin d) :
    |∏ i : Fin n, x (index i)| ≤ (x ⬝ᵥ x) ^ ((n : ℝ) / 2) := by
  have hq : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : ∀ j, |x j| ≤ Real.sqrt (x ⬝ᵥ x) := by
    intro j
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    simp only [dotProduct]
    have := Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ j)
    simpa [sq] using this
  rw [Finset.abs_prod]
  calc ∏ i : Fin n, |x (index i)| ≤ ∏ i : Fin n, Real.sqrt (x ⬝ᵥ x) :=
        Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => h1 _)
    _ = (x ⬝ᵥ x) ^ ((n : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul hq]
        congr 1; ring

theorem ji_trace_nonneg {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) : 0 ≤ K.trace := by
  obtain ⟨U, ev, hev, -, -, -, -, htr⟩ := ji_spectral K hK
  rw [htr]
  exact Finset.sum_nonneg fun i _ => (hev i).le

theorem ji_poly_absorb {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef) (n : ℕ)
    (p : MvPolynomial (Upper d) ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Upper d → ℝ, (symmetricMatrix z).PosDef →
      ((symmetricMatrix z).trace ^ (d - 1)) ^ ((n : ℝ) / 2) * |MvPolynomial.eval z p| ≤
        C * Real.exp ((W⁻¹ * symmetricMatrix z).trace / 4) := by
  obtain ⟨c, hc, hcK⟩ := ji_trace_lower' W⁻¹ hW.inv
  obtain ⟨C0, m, hC0, hp⟩ := ji_poly_growth p
  obtain ⟨C1, hC1, hexp⟩ := ji_pow_le_exp (c / 4) (by positivity) ((d - 1) * n + m)
  refine ⟨(C0 + 1) * C1 * Real.exp (c / 4), by positivity, fun z hK => ?_⟩
  have ht0 : 0 ≤ (symmetricMatrix z).trace := ji_trace_nonneg _ hK
  have h4 : c * (symmetricMatrix z).trace ≤ (W⁻¹ * symmetricMatrix z).trace := hcK _ hK
  have h2 := hp z (symmetricMatrix z).trace ht0 (fun u => ji_z_le z hK u)
  generalize (symmetricMatrix z).trace = t at ht0 h4 h2 ⊢
  have hb : (1 : ℝ) ≤ 1 + t := by linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (t ^ (d - 1)) ^ ((n : ℝ) / 2) ≤ (1 + t) ^ ((d - 1) * n) := by
    have a1 : t ^ (d - 1) ≤ (1 + t) ^ (d - 1) := pow_le_pow_left₀ ht0 (by linarith) _
    have a2 : (t ^ (d - 1)) ^ ((n : ℝ) / 2) ≤ ((1 + t) ^ (d - 1)) ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow (pow_nonneg ht0 _) a1 (by positivity)
    have a3 : ((1 + t) ^ (d - 1)) ^ ((n : ℝ) / 2) ≤ ((1 + t) ^ (d - 1)) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb) (by linarith)
    rw [Real.rpow_natCast, ← pow_mul] at a3
    exact a2.trans a3
  have h3 := hexp (1 + t) (by linarith)
  have hpos : (0 : ℝ) ≤ (1 + t) ^ ((d - 1) * n) := pow_nonneg (by linarith) _
  have hpos2 : (0 : ℝ) ≤ (1 + t) ^ ((d - 1) * n + m) := pow_nonneg (by linarith) _
  calc (t ^ (d - 1)) ^ ((n : ℝ) / 2) * |MvPolynomial.eval z p|
      ≤ (1 + t) ^ ((d - 1) * n) * (C0 * (1 + t) ^ m) := mul_le_mul h1 h2 (abs_nonneg _) hpos
    _ = C0 * (1 + t) ^ ((d - 1) * n + m) := by rw [pow_add]; ring
    _ ≤ (C0 + 1) * (C1 * Real.exp (c / 4 * (1 + t))) :=
        mul_le_mul (by linarith) h3 hpos2 (by linarith)
    _ = (C0 + 1) * C1 * Real.exp (c / 4) * Real.exp (c * t / 4) := by
        rw [show c / 4 * (1 + t) = c / 4 + c * t / 4 by ring, Real.exp_add]; ring
    _ ≤ (C0 + 1) * C1 * Real.exp (c / 4) * Real.exp ((W⁻¹ * symmetricMatrix z).trace / 4) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem ji_meas_wishart {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun z : Upper d → ℝ => wishartDensity ν W (symmetricMatrix z)) := by
  unfold wishartDensity
  refine Measurable.ite ji_meas_pd ?_ measurable_const
  have h1 : Continuous fun z : Upper d → ℝ => (symmetricMatrix z).det := ji_cont_K.matrix_det
  have h2 : Continuous fun z : Upper d → ℝ => Matrix.trace (W⁻¹ * symmetricMatrix z) :=
    (continuous_const.matrix_mul ji_cont_K).matrix_trace
  exact (((h1.measurable.pow_const _).mul (h2.measurable.neg.div_const 2).exp).div_const _)

theorem ji_cont_gauss {d : ℕ} (lam : ℝ) (μ₀ : Fin d → ℝ) :
    Continuous (fun y : (Fin d → ℝ) × (Upper d → ℝ) =>
      gaussianDensity lam (symmetricMatrix y.2) (y.1 - μ₀)) := by
  unfold gaussianDensity
  have hK : Continuous fun y : (Fin d → ℝ) × (Upper d → ℝ) => symmetricMatrix y.2 :=
    ji_cont_K.comp continuous_snd
  have hx : Continuous fun y : (Fin d → ℝ) × (Upper d → ℝ) => y.1 - μ₀ :=
    continuous_fst.sub continuous_const
  have h1 := hK.matrix_det
  have h2 := hx.dotProduct (hK.matrix_mulVec hx)
  exact ((continuous_const.mul h1).sqrt.div_const _).mul
    (((continuous_const.mul h2).div_const 2).rexp)

theorem ji_joint_eq {d n : ℕ} (ν lam : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (μ₀ : Fin d → ℝ)
    (index : Fin n → Fin d) (p : MvPolynomial (Upper d) ℝ) :
    jointIntegrand ν lam W μ₀ index p = fun y =>
      (∏ i : Fin n, (y.1 - μ₀) (index i)) * MvPolynomial.eval y.2 p *
        gaussianDensity lam (symmetricMatrix y.2) (y.1 - μ₀) *
          wishartDensity ν W (symmetricMatrix y.2) := by
  funext ⟨μ, z⟩
  rfl

theorem ji_meas_joint {d n : ℕ} (ν lam : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (μ₀ : Fin d → ℝ)
    (index : Fin n → Fin d) (p : MvPolynomial (Upper d) ℝ) :
    Measurable (jointIntegrand ν lam W μ₀ index p) := by
  rw [ji_joint_eq]
  refine ((Measurable.mul ?_ ?_).mul (ji_cont_gauss lam μ₀).measurable).mul
    ((ji_meas_wishart ν W).comp measurable_snd)
  · exact (continuous_finsetProd _ fun i _ =>
      ((continuous_apply (index i)).comp (continuous_fst.sub continuous_const))).measurable
  · exact ((MvPolynomial.continuous_eval p).comp continuous_snd).measurable

theorem ji_norm_pos {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef)
    (hν : (d : ℝ) - 1 < ν) :
    0 < (2 : ℝ) ^ (ν * (d : ℝ) / 2) * W.det ^ (ν / 2) * multivariateGamma d (ν / 2) := by
  have h1 := mvGamma_pos d (ν / 2) (by linarith)
  have h2 := Real.rpow_pos_of_pos hW.det_pos (ν / 2)
  have h3 := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) (ν * (d : ℝ) / 2)
  positivity

theorem ji_wishart_nonneg {d : ℕ} (ν : ℝ) (W K : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef)
    (hν : (d : ℝ) - 1 < ν) : 0 ≤ wishartDensity ν W K := by
  unfold wishartDensity
  split_ifs with hK
  · have h1 := ji_norm_pos ν W hW hν
    have h2 := Real.rpow_pos_of_pos hK.det_pos ((ν - (d : ℝ) - 1) / 2)
    positivity
  · exact le_rfl

theorem ji_gauss_nonneg {d : ℕ} (lam : ℝ) (K : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    0 ≤ gaussianDensity lam K x := by
  unfold gaussianDensity
  positivity

theorem ji_wishart_int {d : ℕ} (hd : 0 < d) (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (hW : W.PosDef) (hν : (d : ℝ) - 1 < ν) :
    Integrable (fun z : Upper d → ℝ => wishartDensity ν W (symmetricMatrix z)) := by
  have h := wishart_moment hd ν W hW hν 1
  have h1 : wishartMoment ν W (1 : MvPolynomial (Upper d) ℝ) = 1 := by
    simp [wishartMoment, wishartTaylor, MvPolynomial.support_one]
  rw [h1] at h
  simp only [map_one, one_mul] at h
  exact Integrable.of_integral_ne_zero (by rw [h]; exact one_ne_zero)

theorem ji_dom_integrable {d : ℕ} (hd : 0 < d) (ν lam : ℝ) (hlam : 0 < lam)
    (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef) (μ₀ : Fin d → ℝ) (hν : (d : ℝ) - 1 < ν) :
    Integrable (fun y : (Fin d → ℝ) × (Upper d → ℝ) =>
      gaussianDensity lam (symmetricMatrix y.2) (y.1 - μ₀) *
        wishartDensity ν W (symmetricMatrix y.2)) := by
  have hmeas : Measurable (fun y : (Fin d → ℝ) × (Upper d → ℝ) =>
      gaussianDensity lam (symmetricMatrix y.2) (y.1 - μ₀) *
        wishartDensity ν W (symmetricMatrix y.2)) :=
    (ji_cont_gauss lam μ₀).measurable.mul ((ji_meas_wishart ν W).comp measurable_snd)
  have hae : AEStronglyMeasurable (fun y : (Fin d → ℝ) × (Upper d → ℝ) =>
      gaussianDensity lam (symmetricMatrix y.2) (y.1 - μ₀) *
        wishartDensity ν W (symmetricMatrix y.2))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Upper d → ℝ))) :=
    hmeas.aestronglyMeasurable
  have hgi : ∀ z : Upper d → ℝ, (symmetricMatrix z).PosDef →
      Integrable (fun μ : Fin d → ℝ => gaussianDensity lam (symmetricMatrix z) (μ - μ₀)) := by
    intro z hK
    have : Integrable (gaussianDensity lam (symmetricMatrix z)) :=
      Integrable.of_integral_ne_zero (by rw [gauss_norm lam hlam _ hK]; exact one_ne_zero)
    exact this.comp_sub_right μ₀
  refine (integrable_prod_iff' hae).mpr ⟨?_, ?_⟩
  · refine Filter.Eventually.of_forall fun z => ?_
    show Integrable (fun x : Fin d → ℝ => gaussianDensity lam (symmetricMatrix z) (x - μ₀) *
      wishartDensity ν W (symmetricMatrix z))
    by_cases hK : (symmetricMatrix z).PosDef
    · exact (hgi z hK).mul_const _
    · have : wishartDensity ν W (symmetricMatrix z) = 0 := by simp [wishartDensity, hK]
      simp only [this, mul_zero]
      exact integrable_zero _ _ _
  · have e : (fun z : Upper d → ℝ => ∫ μ : Fin d → ℝ,
        ‖gaussianDensity lam (symmetricMatrix z) (μ - μ₀) *
          wishartDensity ν W (symmetricMatrix z)‖) =
        fun z => wishartDensity ν W (symmetricMatrix z) := by
      funext z
      by_cases hK : (symmetricMatrix z).PosDef
      · have hw0 := ji_wishart_nonneg ν W (symmetricMatrix z) hW hν
        have e2 : ∀ μ : Fin d → ℝ, ‖gaussianDensity lam (symmetricMatrix z) (μ - μ₀) *
            wishartDensity ν W (symmetricMatrix z)‖ =
            gaussianDensity lam (symmetricMatrix z) (μ - μ₀) *
              wishartDensity ν W (symmetricMatrix z) := fun μ =>
          Real.norm_of_nonneg (mul_nonneg (ji_gauss_nonneg _ _ _) hw0)
        simp only [e2]
        rw [integral_mul_const,
          integral_sub_right_eq_self (gaussianDensity lam (symmetricMatrix z)) μ₀,
          gauss_norm lam hlam _ hK, one_mul]
      · simp [wishartDensity, hK]
    show Integrable (fun z : Upper d → ℝ => ∫ μ : Fin d → ℝ,
        ‖gaussianDensity lam (symmetricMatrix z) (μ - μ₀) *
          wishartDensity ν W (symmetricMatrix z)‖)
    rw [e]
    exact ji_wishart_int hd ν W hW hν

theorem ji_pointwise {d n : ℕ} (ν lam : ℝ) (hlam : 0 < lam)
    (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef) (μ₀ : Fin d → ℝ)
    (index : Fin n → Fin d) (p : MvPolynomial (Upper d) ℝ)
    (hν : (d : ℝ) + (n : ℝ) - 1 < ν) :
    ∃ C : ℝ, ∀ y : (Fin d → ℝ) × (Upper d → ℝ),
      ‖jointIntegrand ν lam W μ₀ index p y‖ ≤
        C * (gaussianDensity (lam / 2) (symmetricMatrix y.2) (y.1 - μ₀) *
          wishartDensity (ν - (n : ℝ)) ((2 : ℝ) • W) (symmetricMatrix y.2)) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hW2 : ((2 : ℝ) • W).PosDef := hW.smul two_pos
  obtain ⟨C1, hC1, hA⟩ := ji_exp_absorb lam hlam n
  obtain ⟨C3, hC3, hB⟩ := ji_poly_absorb W hW n p
  have hN1 := ji_norm_pos ν W hW (by linarith)
  have hN2 := ji_norm_pos (ν - (n : ℝ)) ((2 : ℝ) • W) hW2 (by linarith)
  generalize hN1e : (2 : ℝ) ^ (ν * (d : ℝ) / 2) * W.det ^ (ν / 2) * multivariateGamma d (ν / 2)
    = N1 at hN1
  generalize hN2e : (2 : ℝ) ^ ((ν - (n : ℝ)) * (d : ℝ) / 2) * ((2 : ℝ) • W).det ^ ((ν - (n : ℝ)) / 2) *
    multivariateGamma d ((ν - (n : ℝ)) / 2) = N2 at hN2
  refine ⟨C1 * C3 * Real.sqrt (2 ^ d) * N2 / N1, ?_⟩
  rintro ⟨μ, z⟩
  rw [ji_joint_eq]
  by_cases hK : (symmetricMatrix z).PosDef
  swap
  · simp [wishartDensity, hK]
  have hD := hK.det_pos
  have hs : 0 ≤ (μ - μ₀) ⬝ᵥ (symmetricMatrix z *ᵥ (μ - μ₀)) := ((ji_pd_iff z).mp hK).1 _
  have ht := ji_trace_nonneg _ hK
  have hq : 0 ≤ (μ - μ₀) ⬝ᵥ (μ - μ₀) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hP := ji_prod_le (μ - μ₀) index
  have hql := ji_quad_lower _ hK (μ - μ₀)
  have hAs := hA _ hs
  have hBz := hB z hK
  have hinv : (((2 : ℝ) • W)⁻¹ * symmetricMatrix z).trace =
      (W⁻¹ * symmetricMatrix z).trace / 2 := by
    rw [Matrix.inv_smul W (2 : ℝ) ((Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit), Matrix.smul_mul,
      Matrix.trace_smul]
    simp only [invOf_eq_inv, smul_eq_mul]
    ring
  simp only [gaussianDensity, wishartDensity, if_pos hK, hinv, hN1e, hN2e]
  generalize (symmetricMatrix z).det = D at hD hql ⊢
  generalize (μ - μ₀) ⬝ᵥ (symmetricMatrix z *ᵥ (μ - μ₀)) = s at hs hql hAs ⊢
  generalize (symmetricMatrix z).trace = t at ht hql hBz ⊢
  generalize (W⁻¹ * symmetricMatrix z).trace = τ at hBz ⊢
  generalize (μ - μ₀) ⬝ᵥ (μ - μ₀) = q at hq hql hP ⊢
  generalize (∏ i : Fin n, (μ - μ₀) (index i)) = P at hP ⊢
  generalize MvPolynomial.eval z p = b at hBz ⊢
  have hT : 0 ≤ t ^ (d - 1) := pow_nonneg ht _
  have hq1 : q ≤ t ^ (d - 1) * s / D := by
    rw [le_div_iff₀ hD]; linarith
  have hDn : 0 < D ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hD _
  have hq2 : q ^ ((n : ℝ) / 2) ≤
      (t ^ (d - 1)) ^ ((n : ℝ) / 2) * s ^ ((n : ℝ) / 2) / D ^ ((n : ℝ) / 2) := by
    have := Real.rpow_le_rpow hq hq1 (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
    rwa [Real.div_rpow (mul_nonneg hT hs) hD.le, Real.mul_rpow hT hs] at this
  have hsq : Real.sqrt (lam ^ d * D) / (2 * Real.pi) ^ ((d : ℝ) / 2) = Real.sqrt (2 ^ d) *
      (Real.sqrt ((lam / 2) ^ d * D) / (2 * Real.pi) ^ ((d : ℝ) / 2)) := by
    rw [← mul_div_assoc, ← Real.sqrt_mul (by positivity)]
    congr 2
    rw [div_pow]
    field_simp
  have hDe : D ^ ((ν - (d : ℝ) - 1) / 2) =
      D ^ ((n : ℝ) / 2) * D ^ ((ν - (n : ℝ) - (d : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hD]; congr 1; ring
  have hDv : 0 < D ^ ((ν - (n : ℝ) - (d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hD _
  have h2pi : (0 : ℝ) < (2 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hg0 : 0 ≤ Real.sqrt ((lam / 2) ^ d * D) / (2 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
  rw [hsq, hDe]
  generalize Real.sqrt ((lam / 2) ^ d * D) / (2 * Real.pi) ^ ((d : ℝ) / 2) = g0 at hg0 ⊢
  have hr2 : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  generalize Real.sqrt (2 ^ d) = r2 at hr2 ⊢
  rw [Real.norm_eq_abs]
  have hsn : 0 ≤ s ^ ((n : ℝ) / 2) := Real.rpow_nonneg hs _
  have hTn : 0 ≤ (t ^ (d - 1)) ^ ((n : ℝ) / 2) := Real.rpow_nonneg hT _
  have hP2 := hP.trans hq2
  have e1 : Real.exp (-(lam / 2) * s / 2) = Real.exp (-lam * s / 4) := by congr 1; ring
  have e2 : Real.exp (-(τ / 2) / 2) = Real.exp (τ / 4) * Real.exp (-τ / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  generalize D ^ ((n : ℝ) / 2) = Dn at hDn hP2 ⊢
  generalize D ^ ((ν - (n : ℝ) - (d : ℝ) - 1) / 2) = Dv at hDv ⊢
  generalize s ^ ((n : ℝ) / 2) = sn at hsn hAs hP2 ⊢
  generalize (t ^ (d - 1)) ^ ((n : ℝ) / 2) = Tn at hTn hBz hP2 ⊢
  have hE1 := Real.exp_pos (-lam * s / 2)
  have hE1' := Real.exp_pos (-lam * s / 4)
  have hE2 := Real.exp_pos (-τ / 2)
  have hE4 := Real.exp_pos (τ / 4)
  generalize Real.exp (-lam * s / 2) = E1 at hE1 hAs ⊢
  generalize Real.exp (-lam * s / 4) = E1' at hE1' hAs ⊢
  generalize Real.exp (-τ / 2) = E2 at hE2 ⊢
  generalize Real.exp (τ / 4) = E4 at hE4 hBz ⊢
  have hw : 0 ≤ Dn * Dv * E2 / N1 := by positivity
  have hg : 0 ≤ r2 * g0 * E1 := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hg]
  have hb0 := abs_nonneg b
  have hrest : 0 ≤ r2 * g0 * Dv / N1 := by positivity
  calc |P| * |b| * (r2 * g0 * E1) * (Dn * Dv * E2 / N1)
      ≤ (Tn * sn / Dn) * |b| * (r2 * g0 * E1) * (Dn * Dv * E2 / N1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hP2 hb0) hg) hw
    _ = (sn * E1) * (Tn * |b|) * (E2 * (r2 * g0 * Dv / N1)) := by
        field_simp
    _ ≤ (C1 * E1') * (C3 * E4) * (E2 * (r2 * g0 * Dv / N1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hAs hBz (mul_nonneg hTn hb0) (by positivity))
          (by positivity)
    _ = C1 * C3 * r2 * N2 / N1 * (g0 * E1' * (Dv * (E4 * E2) / N2)) := by
        field_simp

/-- CORE 3: joint integrability. -/
theorem joint_integrable {d n : ℕ} (hd : 0 < d) (ν lam : ℝ) (hlam : 0 < lam)
    (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef) (μ₀ : Fin d → ℝ)
    (index : Fin n → Fin d) (p : MvPolynomial (Upper d) ℝ)
    (hν : (d : ℝ) + (n : ℝ) - 1 < ν) :
    Integrable (jointIntegrand ν lam W μ₀ index p) := by
  obtain ⟨C, hC⟩ := ji_pointwise ν lam hlam W hW μ₀ index p hν
  have hdom := ji_dom_integrable hd (ν - (n : ℝ)) (lam / 2) (by positivity) ((2 : ℝ) • W)
    (hW.smul two_pos) μ₀ (by linarith)
  exact Integrable.mono' (hdom.const_mul C)
    (ji_meas_joint ν lam W μ₀ index p).aestronglyMeasurable (Filter.Eventually.of_forall hC)

theorem main_even {d : ℕ} (hd : 0 < d) (ν lam : ℝ) (hlam : 0 < lam)
    (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef) (μ₀ : Fin d → ℝ) (r : ℕ)
    (index : Fin (2 * r) → Fin d) (p : MvPolynomial (Upper d) ℝ)
    (hν : (d : ℝ) + 2 * (r : ℝ) - 1 < ν) :
    (∫ y, jointIntegrand ν lam W μ₀ index p y) =
      momentScale ν lam W r *
        wishartMoment (ν - 2 * (r : ℝ)) W (p * adjugatePairingPolynomial index) := by
  have hint := joint_integrable hd ν lam hlam W hW μ₀ index p (by push_cast; linarith)
  have hν' : (d : ℝ) - 1 < ν - 2 * (r : ℝ) := by linarith
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [show (∫ y, jointIntegrand ν lam W μ₀ index p y) =
      ∫ z, ∫ μ, jointIntegrand ν lam W μ₀ index p (μ, z) from integral_prod_symm _ hint]
  have key : ∀ z : Upper d → ℝ, (∫ μ, jointIntegrand ν lam W μ₀ index p (μ, z)) =
      momentScale ν lam W r * (MvPolynomial.eval z (p * adjugatePairingPolynomial index) *
        wishartDensity (ν - 2 * (r : ℝ)) W (symmetricMatrix z)) := by
    intro z
    have h0 : ∀ μ : Fin d → ℝ, jointIntegrand ν lam W μ₀ index p (μ, z) =
        (MvPolynomial.eval z p * wishartDensity ν W (symmetricMatrix z)) *
          gm lam (symmetricMatrix z) index (μ - μ₀) := by
      intro μ; simp only [jointIntegrand, gm]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h0), integral_const_mul,
      integral_sub_right_eq_self (gm lam (symmetricMatrix z) index) μ₀]
    by_cases hK : (symmetricMatrix z).PosDef
    · rw [gauss_even lam hlam z hK index, wishart_shift ν W _ hK hW r hν']
      unfold momentScale
      rw [map_mul]
      have hA := hK.det_pos
      have hB := hW.det_pos
      have hG1 := mvGamma_pos d (ν / 2) (by linarith)
      field_simp
    · simp [wishartDensity, hK]
  rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_const_mul,
    wishart_moment hd (ν - 2 * (r : ℝ)) W hW hν']

end OMA.Pf_mo_280106

theorem OMA.solution : type_of% @OMA.S_mo_280106.main := by
  intro d ν lam W μ₀ hd hlam hW hν
  exact ⟨fun n index p h =>
      ⟨OMA.Pf_mo_280106.joint_integrable hd ν lam hlam W hW μ₀ index p h,
        fun hn => OMA.Pf_mo_280106.main_odd ν lam W μ₀ index p hn⟩,
    fun r index p h => OMA.Pf_mo_280106.main_even hd ν lam hlam W hW μ₀ r index p h⟩
