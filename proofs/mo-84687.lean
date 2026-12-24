import OMAStatements.S_mo_84687
import Mathlib

open MeasureTheory

namespace OMA.W3070

open OMA.S_mo_84687

abbrev OffIdx (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

lemma integral_gauss_prod {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∫ a : ι → ℝ, Real.exp (-(∑ i, c i * (a i) ^ 2)) =
      ∏ i : ι, Real.sqrt (Real.pi / c i) := by
  have hfn : (fun a : ι → ℝ => Real.exp (-(∑ i, c i * (a i) ^ 2))) =
      (fun a : ι → ℝ => ∏ i : ι, Real.exp (-(c i * (a i) ^ 2))) := by
    ext a
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hfn]
  have hprod := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : ι => (volume : Measure ℝ))
    (fun (i : ι) (t : ℝ) => Real.exp (-(c i * t ^ 2)))
  rw [show (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι => (volume : Measure ℝ)) from rfl]
  rw [hprod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simpa [neg_mul] using integral_gaussian (c i)

def eqv (m : ℕ) : Fin m ⊕ OffIdx m ≃ UpperIdx m where
  toFun s := Sum.elim (fun i => ⟨(i, i), le_refl i⟩) (fun o => ⟨o.1, le_of_lt o.2⟩) s
  invFun q := if h : q.1.1 = q.1.2 then Sum.inl q.1.1 else Sum.inr ⟨q.1, lt_of_le_of_ne q.2 h⟩
  left_inv s := by
    rcases s with i | o
    · simp
    · have : ¬ o.1.1 = o.1.2 := ne_of_lt o.2
      simp [this]
  right_inv q := by
    obtain ⟨⟨i, j⟩, h⟩ := q
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

noncomputable def Phi (m : ℕ) : (Fin m → ℝ) × (OffIdx m → ℝ) ≃ᵐ (UpperIdx m → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ OffIdx m => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : UpperIdx m => ℝ) (eqv m))

lemma Phi_mp (m : ℕ) : MeasurePreserving (Phi m) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : UpperIdx m => ℝ) (eqv m)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ OffIdx m => ℝ))

lemma Phi_diag {m : ℕ} (d : Fin m → ℝ) (b : OffIdx m → ℝ) (i : Fin m) (h : i ≤ i) :
    Phi m (d, b) ⟨(i, i), h⟩ = d i := by
  change MeasurableEquiv.piCongrLeft (fun _ : UpperIdx m => ℝ) (eqv m)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ OffIdx m => ℝ)).symm (d, b))
    (eqv m (Sum.inl i)) = d i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

lemma Phi_off {m : ℕ} (d : Fin m → ℝ) (b : OffIdx m → ℝ) (o : OffIdx m) (h : o.1.1 ≤ o.1.2) :
    Phi m (d, b) ⟨o.1, h⟩ = b o := by
  change MeasurableEquiv.piCongrLeft (fun _ : UpperIdx m => ℝ) (eqv m)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ OffIdx m => ℝ)).symm (d, b))
    (eqv m (Sum.inr o)) = b o
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

lemma sum_sym_split (m : ℕ) (g : Fin m → Fin m → ℝ) (hg : ∀ i j, g i j = g j i) :
    ∑ i, ∑ j, g i j = ∑ i, g i i + 2 * ∑ o : OffIdx m, g o.1.1 o.1.2 := by
  have hoff : ∑ o : OffIdx m, g o.1.1 o.1.2 = ∑ i, ∑ j, if i < j then g i j else 0 := by
    rw [← Fintype.sum_prod_type' (fun i j => if i < j then g i j else 0)]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) (fun p : Fin m × Fin m => g p.1 p.2)).symm
  have hlow : (∑ i, ∑ j, if j < i then g i j else 0) = ∑ i, ∑ j, if i < j then g i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hg]
  have hdiag : (∑ i, ∑ j, if i = j then g i j else 0) = ∑ i, g i i := by
    simp
  have hsplit : ∀ i j, g i j = (if i < j then g i j else 0) + (if i = j then g i j else 0) +
      (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  calc ∑ i, ∑ j, g i j = ∑ i, ∑ j, ((if i < j then g i j else 0) + (if i = j then g i j else 0) +
        (if j < i then g i j else 0)) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsplit i j))
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [hlow, hdiag, hoff]
        ring

lemma card_off (m : ℕ) : (Fintype.card (OffIdx m) : ℝ) * 2 = (m : ℝ) * m - m := by
  have := sum_sym_split m (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
  simp at this
  linarith

lemma toSymm_diag {m : ℕ} (a : UpperIdx m → ℝ) (i : Fin m) :
    toSymm a i i = a ⟨(i, i), le_refl i⟩ := by
  simp [toSymm]

lemma toSymm_off1 {m : ℕ} (a : UpperIdx m → ℝ) (o : OffIdx m) :
    toSymm a o.1.1 o.1.2 = a ⟨o.1, le_of_lt o.2⟩ := by
  simp [toSymm, le_of_lt o.2]

lemma toSymm_off2 {m : ℕ} (a : UpperIdx m → ℝ) (o : OffIdx m) :
    toSymm a o.1.2 o.1.1 = a ⟨o.1, le_of_lt o.2⟩ := by
  simp [toSymm, not_le.mpr o.2]

lemma trace_toSymm {m : ℕ} (a : UpperIdx m → ℝ) :
    Matrix.trace (toSymm a) = ∑ i, a ⟨(i, i), le_refl i⟩ := by
  simp [Matrix.trace, toSymm_diag]

lemma trace_toSymm_sq {m : ℕ} (a : UpperIdx m → ℝ) :
    Matrix.trace (toSymm a * toSymm a) =
      ∑ i, (a ⟨(i, i), le_refl i⟩) ^ 2 + 2 * ∑ o : OffIdx m, (a ⟨o.1, le_of_lt o.2⟩) ^ 2 := by
  have h1 : Matrix.trace (toSymm a * toSymm a) = ∑ i, ∑ j, toSymm a i j * toSymm a j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h1, sum_sym_split m _ (fun i j => mul_comm _ _)]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [toSymm_diag, sq]
  · congr 1
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [toSymm_off1, toSymm_off2, sq]

lemma weight_Phi (m : ℕ) (x : ℝ) (d : Fin m → ℝ) (b : OffIdx m → ℝ) :
    weight x (Phi m (d, b)) =
      Real.exp (-(1 / 2 : ℝ) * ∑ i, (d i) ^ 2 - x * (∑ i, d i) ^ 2) *
        Real.exp (-(∑ o, (b o) ^ 2)) := by
  simp only [weight]
  rw [trace_toSymm, trace_toSymm_sq]
  simp only [Phi_diag, Phi_off]
  rw [← Real.exp_add]
  congr 1
  ring

lemma Z_eq (m : ℕ) (x : ℝ) :
    Z m x = (∫ d : Fin m → ℝ, Real.exp (-(1 / 2 : ℝ) * ∑ i, (d i) ^ 2 - x * (∑ i, d i) ^ 2)) *
      (∫ b : OffIdx m → ℝ, Real.exp (-(∑ o, (b o) ^ 2))) := by
  unfold Z
  rw [← (Phi_mp m).integral_comp']
  have : (fun z : (Fin m → ℝ) × (OffIdx m → ℝ) => weight x (Phi m z)) =
      (fun z => Real.exp (-(1 / 2 : ℝ) * ∑ i, (z.1 i) ^ 2 - x * (∑ i, z.1 i) ^ 2) *
        Real.exp (-(∑ o, (z.2 o) ^ 2))) := by
    funext z
    exact weight_Phi m x z.1 z.2
  rw [this, Measure.volume_eq_prod]
  exact integral_prod_mul
    (fun d : Fin m → ℝ => Real.exp (-(1 / 2 : ℝ) * ∑ i, (d i) ^ 2 - x * (∑ i, d i) ^ 2))
    (fun b : OffIdx m → ℝ => Real.exp (-(∑ o, (b o) ^ 2)))

lemma P_eq (m : ℕ) :
    ∫ b : OffIdx m → ℝ, Real.exp (-(∑ o, (b o) ^ 2)) =
      Real.sqrt Real.pi ^ Fintype.card (OffIdx m) := by
  have := integral_gauss_prod (fun _ : OffIdx m => (1 : ℝ))
  simp only [one_mul, div_one] at this
  rw [this, Finset.prod_const, Finset.card_univ]


lemma householder_change {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    ∫ a : Fin m → ℝ,
      Real.exp (-(1 / 2 : ℝ) * ∑ i, (a i) ^ 2 - x * (∑ i, a i) ^ 2) =
    ∫ a : Fin m → ℝ,
      Real.exp (-(∑ i : Fin m, (if i = ⟨0, by omega⟩ then (1 / 2 : ℝ) + m * x else 1 / 2) * (a i) ^ 2)) := by
  have hm0 : (0 : ℕ) < m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_gt1 : 1 < Real.sqrt m := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let z : Fin m := ⟨0, hm0⟩
  let u : Fin m → ℝ := fun _ => (Real.sqrt m)⁻¹
  let e0 : Fin m → ℝ := fun i => if i = z then 1 else 0
  let w : Fin m → ℝ := fun i => u i - e0 i
  have hsum_u : ∑ i : Fin m, u i = Real.sqrt m := by
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_inv_eq_iff_eq_mul₀ hsqrt_pos.ne', Real.mul_self_sqrt hm_pos.le]
  have hsum_e0 : ∑ i : Fin m, e0 i = 1 := by
    simp [e0]
  have hsum_w : ∑ i : Fin m, w i = Real.sqrt m - 1 := by
    simp only [w, Finset.sum_sub_distrib, hsum_u, hsum_e0]
  have hsum_w_sq : ∑ i : Fin m, (w i) ^ 2 = 2 * (Real.sqrt m - 1) / Real.sqrt m := by
    have h1 : ∀ i : Fin m, (w i) ^ 2 = (u i) ^ 2 - 2 * u i * e0 i + (e0 i) ^ 2 := by
      intro i; dsimp [w]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsu2 : ∑ i : Fin m, (u i) ^ 2 = 1 := by
      simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [inv_pow, Real.sq_sqrt hm_pos.le]
      field_simp [hm_pos.ne']
    have hse2 : ∑ i : Fin m, (e0 i) ^ 2 = 1 := by
      have : ∀ i : Fin m, (e0 i) ^ 2 = e0 i := fun i => by by_cases h : i = z <;> simp [e0, h]
      simp_rw [this]; exact hsum_e0
    have hsue : ∑ i : Fin m, 2 * u i * e0 i = 2 * (Real.sqrt m)⁻¹ := by
      have : ∀ i : Fin m, 2 * u i * e0 i = if i = z then 2 * (Real.sqrt m)⁻¹ else 0 := by
        intro i; by_cases h : i = z <;> simp [u, e0, h]
      simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hsu2, hse2, hsue]
    field_simp [hsqrt_pos.ne']
    ring
  let c : ℝ := ∑ i : Fin m, (w i) ^ 2
  have hc_pos : 0 < c := by
    change 0 < ∑ i : Fin m, (w i) ^ 2
    rw [hsum_w_sq]
    positivity
  let H : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun a i => a i - (2 / c) * (∑ j, a j * w j) * w i
      map_add' := fun a b => by
        ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r a => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]; ring }
  have hH_inv : ∀ a, H (H a) = a := by
    intro a
    have hdot : ∑ j, H a j * w j = -(∑ j, a j * w j) := by
      have : ∀ j, H a j * w j = a j * w j - (2 / c) * (∑ k, a k * w k) * (w j) ^ 2 := by
        intro j; simp only [H, LinearMap.coe_mk, AddHom.coe_mk]; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change ∑ j, a j * w j - (2 / c) * (∑ k, a k * w k) * c = -(∑ j, a j * w j)
      field_simp [hc_pos.ne']
      ring
    ext i
    change H a i - (2 / c) * (∑ j, H a j * w j) * w i = a i
    rw [hdot]
    change a i - (2 / c) * (∑ j, a j * w j) * w i - (2 / c) * (-(∑ j, a j * w j)) * w i = a i
    ring
  let He : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofLinearMap H H (LinearMap.ext hH_inv) (LinearMap.ext hH_inv)
  have hdet : |LinearMap.det (He : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))| = 1 := by
    have hsq : (LinearMap.det (He : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp]
      have hcomp : (He : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).comp (He : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = LinearMap.id :=
        LinearMap.ext hH_inv
      rw [hcomp, LinearMap.det_id]
    have habs : |LinearMap.det (He : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))| ^ 2 = 1 := by
      rw [sq_abs, hsq]
    nlinarith [abs_nonneg (LinearMap.det (He : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))]
  let Hme : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := He.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving Hme volume volume := by
    refine ⟨Hme.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply Hme.measurable hs]
    change volume (He ⁻¹' s) = volume s
    rw [Measure.addHaar_preimage_linearEquiv volume He s]
    have hdet_symm : |LinearMap.det (He.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))| = 1 := hdet
    simp [hdet_symm]
  have hcomp := hmp.integral_comp'
    (fun a : Fin m → ℝ => Real.exp (-(1 / 2 : ℝ) * ∑ i, (a i) ^ 2 - x * (∑ i, a i) ^ 2))
  rw [← hcomp]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  change Real.exp (-(1 / 2 : ℝ) * ∑ i, (He a i) ^ 2 - x * (∑ i, He a i) ^ 2) = _
  congr 1
  have hnorm : ∑ i, (He a i) ^ 2 = ∑ i, (a i) ^ 2 := by
    have : ∀ i, (He a i) ^ 2 = (a i) ^ 2 - 2 * ((2 / c) * (∑ j, a j * w j)) * (a i * w i) +
        ((2 / c) * (∑ j, a j * w j)) ^ 2 * (w i) ^ 2 := by
      intro i; change (H a i) ^ 2 = _; simp only [H, LinearMap.coe_mk, AddHom.coe_mk]; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change ∑ i, (a i) ^ 2 - 2 * ((2 / c) * (∑ j, a j * w j)) * (∑ i, a i * w i) +
        ((2 / c) * (∑ j, a j * w j)) ^ 2 * c = ∑ i, (a i) ^ 2
    field_simp [hc_pos.ne']
    ring
  have hsum_H : ∑ i, He a i = Real.sqrt m * a z := by
    have : ∀ i, He a i = a i - (2 / c) * (∑ j, a j * w j) * w i := fun _ => rfl
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2c : (2 / c) * (∑ i, w i) = Real.sqrt m := by
      change (2 / (∑ i : Fin m, (w i) ^ 2)) * (∑ i, w i) = Real.sqrt m
      rw [hsum_w_sq, hsum_w]
      have hne : Real.sqrt m - 1 ≠ 0 := by linarith
      field_simp [hsqrt_pos.ne', hne]
    have hdot_aw : ∑ j, a j * w j = (Real.sqrt m)⁻¹ * (∑ j, a j) - a z := by
      have : ∀ j, a j * w j = (Real.sqrt m)⁻¹ * a j - a j * e0 j := by
        intro j; dsimp [w, u]; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hae : ∑ j, a j * e0 j = a z := by
        have : ∀ j, a j * e0 j = if j = z then a j else 0 := by
          intro j; by_cases h : j = z <;> simp [e0, h]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hae]
    rw [mul_assoc, mul_comm (∑ j, a j * w j), ← mul_assoc, h2c, hdot_aw]
    field_simp [hsqrt_pos.ne']
    ring
  rw [hnorm, hsum_H, mul_pow, Real.sq_sqrt hm_pos.le]
  have hsplit : ∑ i : Fin m, (if i = z then (1 / 2 : ℝ) + m * x else 1 / 2) * (a i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i, (a i) ^ 2 + m * x * (a z) ^ 2 := by
    have : ∀ i : Fin m, (if i = z then (1 / 2 : ℝ) + m * x else 1 / 2) * (a i) ^ 2 =
        (1 / 2 : ℝ) * (a i) ^ 2 + if i = z then m * x * (a i) ^ 2 else 0 := by
      intro i; by_cases h : i = z <;> simp [h]; ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsplit]
  ring

lemma diag_integral : ∀ (m : ℕ) (x : ℝ), 0 ≤ x →
    ∫ a : Fin m → ℝ,
      Real.exp (-(1 / 2 : ℝ) * ∑ i, (a i) ^ 2 - x * (∑ i, a i) ^ 2) =
    (2 * Real.pi) ^ ((m : ℝ) / 2) / Real.sqrt (1 + 2 * m * x) := by
  intro m x hx
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_zero, zero_mul, add_zero,
        Real.sqrt_one, div_one, Finset.univ_eq_empty, Finset.sum_empty]
      rw [integral_const, smul_eq_mul]
      rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) from rfl]
      simp [Measure.real]
    · have h1 : (fun a : Fin 1 → ℝ => Real.exp (-(1 / 2 : ℝ) * ∑ i, (a i) ^ 2 - x * (∑ i, a i) ^ 2)) =
          (fun a : Fin 1 → ℝ => Real.exp (-(∑ i : Fin 1, ((1 / 2 : ℝ) + x) * (a i) ^ 2))) := by
        ext a; simp; ring_nf
      rw [h1, integral_gauss_prod (fun _ : Fin 1 => 1 / 2 + x)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, Nat.cast_one,
        mul_one]
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_div (by positivity)]
      congr 1
      field_simp [(by linarith : (1 : ℝ) + 2 * x ≠ 0)]
  · rw [householder_change hm x]
    rw [integral_gauss_prod (ι := Fin m) _]
    have hprod : ∏ i : Fin m, Real.sqrt (Real.pi / (if i = ⟨0, by omega⟩ then (1 / 2 : ℝ) + m * x else 1 / 2)) =
        Real.sqrt (Real.pi / (1 / 2 + m * x)) * (Real.sqrt (2 * Real.pi)) ^ (m - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
      simp only [if_true]
      congr 1
      have hcongr : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
          Real.sqrt (Real.pi / (if i = ⟨0, by omega⟩ then (1 / 2 : ℝ) + m * x else 1 / 2)) =
          Real.sqrt (2 * Real.pi) := by
        intro i hi
        have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
        simp only [hne, if_false]
        congr 1; ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    have hsqrt1 : Real.sqrt (Real.pi / (1 / 2 + m * x)) = Real.sqrt (2 * Real.pi) / Real.sqrt (1 + 2 * m * x) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      have hpos : 0 < 1 + 2 * (m : ℝ) * x := by positivity
      field_simp [hpos.ne']
    rw [hsqrt1, div_mul_eq_mul_div, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring

end OMA.W3070

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_84687.main := by
  intro m x y hx
  have hD := OMA.W3070.diag_integral m x hx
  have hD0 := OMA.W3070.diag_integral m 0 le_rfl
  have hZx := OMA.W3070.Z_eq m x
  have hZ0 := OMA.W3070.Z_eq m 0
  rw [hD, OMA.W3070.P_eq] at hZx
  rw [hD0, OMA.W3070.P_eq] at hZ0
  simp only [mul_zero, add_zero, Real.sqrt_one, div_one] at hZ0
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hA : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hS : 0 < Real.sqrt (1 + 2 * (m : ℝ) * x) := Real.sqrt_pos.mpr (by positivity)
  have hP : 0 < Real.sqrt Real.pi ^ Fintype.card (OMA.W3070.OffIdx m) := pow_pos hpi _
  have hZxpos : 0 < OMA.S_mo_84687.Z m x := by
    rw [hZx]; exact mul_pos (div_pos hA hS) hP
  have hZ0pos : 0 < OMA.S_mo_84687.Z m 0 := by
    rw [hZ0]; exact mul_pos hA hP
  refine ⟨hZxpos, ?_, ?_, ?_⟩
  · rw [hZ0]
    simp only [Real.rpow_eq_pow]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    have hc := OMA.W3070.card_off m
    have hm : (((m * (m - 1) : ℕ)) : ℝ) = (m : ℝ) * m - m := by
      rcases m with _ | k
      · simp
      · push_cast [Nat.add_sub_cancel]; ring
    rw [hm]; linarith
  · rw [hZx, hZ0]
    field_simp [hA.ne', hS.ne', hP.ne']
  · unfold OMA.S_mo_84687.Fm OMA.S_mo_84687.expDet
    have hint : (fun a : OMA.S_mo_84687.UpperIdx m → ℝ =>
        |Matrix.det (y • (1 : Matrix (Fin m) (Fin m) ℝ) + OMA.S_mo_84687.toSymm a)| *
          Real.exp (-x * (Matrix.trace (OMA.S_mo_84687.toSymm a)) ^ 2) *
            OMA.S_mo_84687.weight 0 a) =
        (fun a => |Matrix.det (y • (1 : Matrix (Fin m) (Fin m) ℝ) + OMA.S_mo_84687.toSymm a)| *
          OMA.S_mo_84687.weight x a) := by
      funext a
      simp only [OMA.S_mo_84687.weight]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hint]
    field_simp [hZxpos.ne', hZ0pos.ne']
