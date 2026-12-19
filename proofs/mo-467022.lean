import OMAStatements.S_mo_467022

/-!
# Proof of mo-467022: Anti-concentration of polynomials on the unit sphere

For `n = m + 1 ≥ 2` and `d ≥ 1`, we prove the anti-concentration bound with explicit exponent
`c = 1 / (10 * d)` via:
1. `Var(P) = 1 ⇒ ∃ u ∈ S^{n-1}, |P(u)| ≥ 1` (and `d ≥ 1`, since `d = 0` gives variance `0`).
2. A Householder reflection `R : E n ≃ₗᵢ[ℝ] E n` sending `e₀ ↦ u`, preserving `volume`.
3. `Measure.toSphere_apply'` and `Measure.toSphere_apply_univ` expressing the sphere probability
   as a ratio of unit-ball cone volume to unit-ball volume.
4. Cartesian product splitting `E (m + 1) ≃ᵐ ℝ × (Fin m → ℝ)` preserving Lebesgue measure,
   cutting off the thin cylinder `‖y'‖ ≤ δ` (volume `≤ 2 * δ * vol(B_m)`).
5. On each fiber `y'` with `δ < r = ‖y'‖ ≤ 1`, rational stereographic parameterization
   `y₀ = (r / 2) * (t⁻¹ - t)` on `t ∈ [δ/3, 3/δ]` reducing `(1 + t²) ^ d * P(R(y / ‖y‖))`
   to a degree-`≤ 2d` univariate polynomial `Q(t)` with `|Q(0)| ≥ 1`, bounded via
   `lintegral_deriv_eq_volume_image_of_antitoneOn` and greedy separated points plus Lagrange
   interpolation at `0`.
6. Optimizing `δ = (1 / 2) * ε ^ (1 / (10 * d))` for `0 < ε ≤ 1`, with direct cases for
   `ε > 1` and `ε = 0`.
-/

namespace Mo467022Proof

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Pointwise ENNReal NNReal BigOperators

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Continuity, probability measure, and variance-1 lower bound -/

lemma evalS_continuous {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (OMA.S_mo_467022.evalS P) := by
  have hcoord : ∀ i : Fin n,
      Continuous (fun x : sphere (0 : E n) 1 => (x : E n) i) := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_subtype_val
  have heq : OMA.S_mo_467022.evalS P =
      fun x : sphere (0 : E n) 1 =>
        ∑ s ∈ P.support, P.coeff s * ∏ i : Fin n, ((x : E n) i) ^ (s i) := by
    ext x
    exact MvPolynomial.eval_eq' (fun i => (x : E n) i) P
  rw [heq]
  refine continuous_finsetSum _ fun s _ => Continuous.mul continuous_const ?_
  refine continuous_finsetProd _ fun i _ => (hcoord i).pow (s i)

lemma nontrivial_E {n : ℕ} (hn : 2 ≤ n) : Nontrivial (E n) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), 0, ?_⟩⟩
  intro h
  have h0 : (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : E n) ⟨0, by omega⟩ =
      (0 : E n) ⟨0, by omega⟩ := congrFun (congrArg WithLp.ofLp h) ⟨0, by omega⟩
  simp at h0

lemma toSphere_univ_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (volume : Measure (E n)).toSphere Set.univ ≠ 0 := by
  have : Nontrivial (E n) := nontrivial_E hn
  intro h
  exact Measure.toSphere_ne_zero (μ := (volume : Measure (E n)))
    (Measure.measure_univ_eq_zero.mp h)

lemma toSphere_univ_lt_top {n : ℕ} :
    (volume : Measure (E n)).toSphere Set.univ < ⊤ :=
  measure_lt_top _ _

lemma unifSphere_isProbabilityMeasure {n : ℕ} (hn : 2 ≤ n) :
    IsProbabilityMeasure (OMA.S_mo_467022.unifSphere n) := by
  refine ⟨?_⟩
  simp only [OMA.S_mo_467022.unifSphere, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (toSphere_univ_ne_zero hn) (toSphere_univ_lt_top.ne)

lemma d_pos_of_variance_one {n d : ℕ} (hn : 2 ≤ n) {P : MvPolynomial (Fin n) ℝ}
    (hd : P.totalDegree = d)
    (hvar : variance (OMA.S_mo_467022.evalS P) (OMA.S_mo_467022.unifSphere n) = 1) :
    1 ≤ d := by
  by_contra hlt
  have hd0 : P.totalDegree = 0 := by omega
  have hPC : P = MvPolynomial.C (P.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
  have : IsProbabilityMeasure (OMA.S_mo_467022.unifSphere n) :=
    unifSphere_isProbabilityMeasure hn
  have heval : OMA.S_mo_467022.evalS P =
      fun x : sphere (0 : E n) 1 => (0 : sphere (0 : E n) 1 → ℝ) x + P.coeff 0 := by
    ext x
    rw [OMA.S_mo_467022.evalS, hPC, MvPolynomial.eval_C]
    simp
  rw [heval, variance_add_const (X := (0 : sphere (0 : E n) 1 → ℝ))
    aestronglyMeasurable_const (P.coeff 0), variance_zero] at hvar
  norm_num at hvar

lemma exists_point_ge_one {n : ℕ} (hn : 2 ≤ n) {P : MvPolynomial (Fin n) ℝ}
    (hvar : variance (OMA.S_mo_467022.evalS P) (OMA.S_mo_467022.unifSphere n) = 1) :
    ∃ u : sphere (0 : E n) 1, 1 ≤ |OMA.S_mo_467022.evalS P u| := by
  have : IsProbabilityMeasure (OMA.S_mo_467022.unifSphere n) :=
    unifSphere_isProbabilityMeasure hn
  have : CompactSpace (sphere (0 : E n) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E n) 1)
  have hne : (Set.univ : Set (sphere (0 : E n) 1)).Nonempty := by
    refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), ?_⟩, Set.mem_univ _⟩
    simp
  have hcont : Continuous (OMA.S_mo_467022.evalS P) := evalS_continuous P
  obtain ⟨u, _, hu_max⟩ :=
    isCompact_univ.exists_isMaxOn hne hcont.abs.continuousOn
  refine ⟨u, ?_⟩
  set M : ℝ := |OMA.S_mo_467022.evalS P u|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hbound : ∀ x : sphere (0 : E n) 1, ‖OMA.S_mo_467022.evalS P x‖ ≤ M := fun x =>
    hu_max (Set.mem_univ x)
  have hLp : MemLp (OMA.S_mo_467022.evalS P) 2 (OMA.S_mo_467022.unifSphere n) :=
    MemLp.of_bound hcont.aestronglyMeasurable M (Eventually.of_forall hbound)
  have hv_eq := variance_eq_sub hLp
  rw [hvar] at hv_eq
  have hsq_ge : 1 ≤ ∫ x, (OMA.S_mo_467022.evalS P x) ^ 2 ∂(OMA.S_mo_467022.unifSphere n) := by
    have hsq_nonneg : 0 ≤ (∫ x, OMA.S_mo_467022.evalS P x ∂(OMA.S_mo_467022.unifSphere n)) ^ 2 :=
      sq_nonneg _
    have hpow : (OMA.S_mo_467022.evalS P) ^ 2 =
        fun x => (OMA.S_mo_467022.evalS P x) ^ 2 := rfl
    rw [hpow] at hv_eq
    linarith
  have hsq_int : Integrable (fun x => (OMA.S_mo_467022.evalS P x) ^ 2)
      (OMA.S_mo_467022.unifSphere n) := hLp.integrable_sq
  have hsq_le : ∫ x, (OMA.S_mo_467022.evalS P x) ^ 2 ∂(OMA.S_mo_467022.unifSphere n) ≤ M ^ 2 := by
    calc ∫ x, (OMA.S_mo_467022.evalS P x) ^ 2 ∂(OMA.S_mo_467022.unifSphere n)
        ≤ ∫ _, M ^ 2 ∂(OMA.S_mo_467022.unifSphere n) := by
          refine integral_mono hsq_int (integrable_const (M ^ 2)) fun x => ?_
          have hx : |OMA.S_mo_467022.evalS P x| ≤ M := hbound x
          rw [← sq_abs (OMA.S_mo_467022.evalS P x)]
          nlinarith [abs_nonneg (OMA.S_mo_467022.evalS P x)]
      _ = M ^ 2 := by simp
  nlinarith

/-! ### Section 2: Householder reflection sending `e₀` to a unit vector `u` -/

noncomputable def e0 (m : ℕ) : E (m + 1) :=
  EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)

lemma norm_e0 (m : ℕ) : ‖e0 m‖ = 1 := by
  simp [e0]

lemma exists_isometry_e0_to_u {m : ℕ} (u : E (m + 1)) (hu : ‖u‖ = 1) :
    ∃ R : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1), R (e0 m) = u := by
  by_cases h : u = e0 m
  · refine ⟨LinearIsometryEquiv.refl ℝ (E (m + 1)), ?_⟩
    simp [h]
  · set v : E (m + 1) := u - e0 m
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr h
    have hv_norm_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    refine ⟨Submodule.reflection (ℝ ∙ v)ᗮ, ?_⟩
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    have hnorm_sq : ‖v‖ ^ 2 = 2 - 2 * inner ℝ u (e0 m) := by
      have h1 := norm_sub_sq_real u (e0 m)
      rw [hu, norm_e0] at h1
      linarith
    have hinner : inner ℝ v (e0 m) = inner ℝ u (e0 m) - 1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_e0]
      ring
    have hcoeff : inner ℝ v (e0 m) / ‖v‖ ^ 2 + inner ℝ v (e0 m) / ‖v‖ ^ 2 = -1 := by
      have hnum : (2 : ℝ) * inner ℝ v (e0 m) = -(‖v‖ ^ 2) := by linarith
      field_simp [hv_norm_ne]
      linarith
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [two_smul, ← add_smul, hcoeff, neg_one_smul]
    simp only [v]
    abel

/-! ### Section 3: 1D polynomial anti-concentration via greedy separated points + Lagrange -/

lemma exists_separated_points {D : ℕ} {Eset : Set ℝ} {r : ℝ}
    (hr : 0 < r) (hvol : ENNReal.ofReal ((D : ℝ) * (2 * r)) < volume Eset) :
    ∀ k : ℕ, k ≤ D + 1 →
      ∃ v : Fin k → ℝ, (∀ i, v i ∈ Eset) ∧ (∀ i j, i ≠ j → r ≤ |v i - v j|) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨v, hvE, hvsep⟩ := ih (by omega)
    set U : Set ℝ := ⋃ i : Fin k, Set.Ioo (v i - r) (v i + r)
    have hU_le : volume U ≤ ENNReal.ofReal ((D : ℝ) * (2 * r)) := by
      calc volume U
          ≤ ∑' i : Fin k, volume (Set.Ioo (v i - r) (v i + r)) := measure_iUnion_le _
        _ = ∑ i : Fin k, volume (Set.Ioo (v i - r) (v i + r)) := tsum_fintype _
        _ = ∑ _i : Fin k, ENNReal.ofReal (2 * r) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Real.volume_Ioo]
            congr 1
            ring
        _ = (k : ENNReal) * ENNReal.ofReal (2 * r) := by simp
        _ = ENNReal.ofReal ((k : ℝ) * (2 * r)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((D : ℝ) * (2 * r)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hkD : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : k ≤ D)
            nlinarith
    have hnot_sub : ¬ Eset ⊆ U := by
      intro hsub
      exact (hvol.trans_le (measure_mono hsub)).not_ge hU_le
    rw [Set.not_subset] at hnot_sub
    obtain ⟨x, hxE, hxU⟩ := hnot_sub
    have hx_sep : ∀ i : Fin k, r ≤ |x - v i| := by
      intro i
      have hnot_mem : x ∉ Set.Ioo (v i - r) (v i + r) := fun hmem =>
        hxU (Set.mem_iUnion.mpr ⟨i, hmem⟩)
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot_mem
      rcases hnot_mem with hle | hge
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith)]
        linarith
    let v' : Fin (k + 1) → ℝ := fun i =>
      if h : i.val < k then v ⟨i.val, h⟩ else x
    refine ⟨v', ?_, ?_⟩
    · intro i
      dsimp only [v']
      split_ifs with h
      · exact hvE ⟨i.val, h⟩
      · exact hxE
    · intro i j hij
      dsimp only [v']
      by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp only [hi, hj, ↓reduceDIte]
      · apply hvsep
        intro heq
        apply hij
        exact Fin.ext (Fin.mk.inj heq)
      · rw [abs_sub_comm]
        exact hx_sep ⟨i.val, hi⟩
      · exact hx_sep ⟨j.val, hj⟩
      · exfalso
        apply hij
        exact Fin.ext (by omega)

lemma poly_sublevel_measure_le {D : ℕ} (hD : 1 ≤ D) {Q : Polynomial ℝ}
    (hdeg : Q.natDegree ≤ D) (hQ0 : 1 ≤ |Q.eval 0|)
    {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    volume {t : ℝ | t ∈ Set.Icc 0 T ∧ |Q.eval t| ≤ α} ≤
      ENNReal.ofReal (2 * ((D : ℝ) + 1) ^ 2 * T * α ^ ((1 : ℝ) / (D : ℝ))) := by
  set Eset : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 T ∧ |Q.eval t| ≤ α}
  have hE_sub : Eset ⊆ Set.Icc 0 T := fun _ ht => ht.1
  have hE_fin : volume Eset ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hE_sub)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  set μE : ℝ := (volume Eset).toReal
  have hμE_nonneg : 0 ≤ μE := ENNReal.toReal_nonneg
  have hvol_eq : volume Eset = ENNReal.ofReal μE := (ENNReal.ofReal_toReal hE_fin).symm
  rw [hvol_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hμ0 : μE = 0
  · rw [hμ0]
    positivity
  have hμ_pos : 0 < μE := lt_of_le_of_ne hμE_nonneg (Ne.symm hμ0)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by linarith
  set r : ℝ := μE / (2 * ((D : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  have hvol_lt : ENNReal.ofReal ((D : ℝ) * (2 * r)) < volume Eset := by
    rw [hvol_eq, ENNReal.ofReal_lt_ofReal_iff hμ_pos]
    have hcalc : (D : ℝ) * (2 * r) = ((D : ℝ) / ((D : ℝ) + 1)) * μE := by
      dsimp only [r]
      field_simp [hD1_pos.ne']
    rw [hcalc]
    have hfrac : (D : ℝ) / ((D : ℝ) + 1) < 1 := by
      rw [div_lt_one hD1_pos]
      linarith
    nlinarith
  obtain ⟨v, hvE, hvsep⟩ := exists_separated_points hr_pos hvol_lt (D + 1) le_rfl
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (D + 1))) := by
    intro i _ j _ hij
    by_contra hne
    have hsep := hvsep i j hne
    rw [hij, sub_self, abs_zero] at hsep
    linarith
  have hQ_deg : Q.degree < ((Finset.univ : Finset (Fin (D + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (by omega : Q.natDegree < D + 1))
  have hinterp := Lagrange.eq_interpolate hv_inj hQ_deg
  rw [Lagrange.interpolate_eq_sum] at hinterp
  have heval0 : Q.eval 0 =
      ∑ i : Fin (D + 1),
        (Q.eval (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j)) *
          (∏ j ∈ Finset.univ.erase i, (0 - v j)) := by
    conv_lhs => rw [hinterp]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  have h1_le : 1 ≤ ((D : ℝ) + 1) * (α * T ^ D / r ^ D) := by
    calc (1 : ℝ) ≤ |Q.eval 0| := hQ0
      _ = |∑ i : Fin (D + 1),
            (Q.eval (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j)) *
              (∏ j ∈ Finset.univ.erase i, (0 - v j))| := by rw [heval0]
      _ ≤ ∑ i : Fin (D + 1),
            |(Q.eval (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j)) *
              (∏ j ∈ Finset.univ.erase i, (0 - v j))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (D + 1), (α * T ^ D / r ^ D) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hcard : (Finset.univ.erase i : Finset (Fin (D + 1))).card = D := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
          have hnum : |∏ j ∈ Finset.univ.erase i, (0 - v j)| ≤ T ^ D := by
            rw [Finset.abs_prod]
            calc ∏ j ∈ Finset.univ.erase i, |0 - v j|
                ≤ ∏ _j ∈ Finset.univ.erase i, T := by
                  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
                  have hvj := (hvE j).1
                  rw [zero_sub, abs_neg, abs_of_nonneg hvj.1]
                  exact hvj.2
              _ = T ^ D := by rw [Finset.prod_const, hcard]
          have hden : r ^ D ≤ |∏ j ∈ Finset.univ.erase i, (v i - v j)| := by
            rw [Finset.abs_prod]
            calc r ^ D = ∏ _j ∈ Finset.univ.erase i, r := by rw [Finset.prod_const, hcard]
              _ ≤ ∏ j ∈ Finset.univ.erase i, |v i - v j| := by
                  refine Finset.prod_le_prod (fun _ _ => hr_pos.le) fun j hj => ?_
                  exact hvsep i j (Finset.ne_of_mem_erase hj).symm
          have hrD_pos : 0 < r ^ D := pow_pos hr_pos D
          have hden_pos : 0 < |∏ j ∈ Finset.univ.erase i, (v i - v j)| :=
            lt_of_lt_of_le hrD_pos hden
          rw [abs_mul, abs_div]
          calc |Q.eval (v i)| / |∏ j ∈ Finset.univ.erase i, (v i - v j)| *
                |∏ j ∈ Finset.univ.erase i, (0 - v j)|
              = |Q.eval (v i)| * |∏ j ∈ Finset.univ.erase i, (0 - v j)| /
                |∏ j ∈ Finset.univ.erase i, (v i - v j)| := by ring
            _ ≤ (α * T ^ D) / r ^ D := by
                have htop : |Q.eval (v i)| * |∏ j ∈ Finset.univ.erase i, (0 - v j)| ≤ α * T ^ D :=
                  mul_le_mul (hvE i).2 hnum (abs_nonneg _) hα.le
                exact div_le_div₀ (by positivity) htop hrD_pos hden
      _ = ((D : ℝ) + 1) * (α * T ^ D / r ^ D) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rfl
  have hrD_pos : 0 < r ^ D := pow_pos hr_pos D
  have hrD_le : r ^ D ≤ ((D : ℝ) + 1) * α * T ^ D := by
    have hmul : 1 * r ^ D ≤ ((D : ℝ) + 1) * (α * T ^ D / r ^ D) * r ^ D :=
      mul_le_mul_of_nonneg_right h1_le hrD_pos.le
    rw [one_mul] at hmul
    have hsimp : ((D : ℝ) + 1) * (α * T ^ D / r ^ D) * r ^ D = ((D : ℝ) + 1) * α * T ^ D := by
      field_simp [hrD_pos.ne']
    linarith
  have hμD_le : μE ^ D ≤ (2 * ((D : ℝ) + 1) ^ 2 * T) ^ D * α := by
    have h2D1_pos : (0 : ℝ) < (2 * ((D : ℝ) + 1)) ^ D := by positivity
    have hpow_eq : μE ^ D = r ^ D * (2 * ((D : ℝ) + 1)) ^ D := by
      dsimp only [r]
      rw [div_pow]
      field_simp [h2D1_pos.ne']
    have hD_exp : ((D : ℝ) + 1) * (2 * ((D : ℝ) + 1)) ^ D ≤ (2 * ((D : ℝ) + 1) ^ 2) ^ D := by
      have h1 : ((D : ℝ) + 1) * (2 * ((D : ℝ) + 1)) ^ D =
          2 ^ D * ((D : ℝ) + 1) ^ (D + 1) := by
        rw [mul_pow, pow_succ]
        ring
      have h2 : (2 * ((D : ℝ) + 1) ^ 2) ^ D = 2 ^ D * ((D : ℝ) + 1) ^ (2 * D) := by
        rw [mul_pow, ← pow_mul, mul_comm 2 D]
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_right₀ (by linarith) (by omega)
    calc μE ^ D = r ^ D * (2 * ((D : ℝ) + 1)) ^ D := hpow_eq
      _ ≤ (((D : ℝ) + 1) * α * T ^ D) * (2 * ((D : ℝ) + 1)) ^ D :=
          mul_le_mul_of_nonneg_right hrD_le h2D1_pos.le
      _ = (((D : ℝ) + 1) * (2 * ((D : ℝ) + 1)) ^ D) * (T ^ D * α) := by ring
      _ ≤ (2 * ((D : ℝ) + 1) ^ 2) ^ D * (T ^ D * α) :=
          mul_le_mul_of_nonneg_right hD_exp (by positivity)
      _ = (2 * ((D : ℝ) + 1) ^ 2 * T) ^ D * α := by
          rw [mul_pow (2 * ((D : ℝ) + 1) ^ 2) T D]
          ring
  have hrpow := Real.rpow_le_rpow (by positivity) hμD_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (D : ℝ))
  have hlhs : (μE ^ D) ^ ((1 : ℝ) / (D : ℝ)) = μE := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμE_nonneg, mul_one_div_cancel hD_pos.ne', Real.rpow_one]
  have hrhs : ((2 * ((D : ℝ) + 1) ^ 2 * T) ^ D * α) ^ ((1 : ℝ) / (D : ℝ)) =
      2 * ((D : ℝ) + 1) ^ 2 * T * α ^ ((1 : ℝ) / (D : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hα.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hD_pos.ne', Real.rpow_one]
  linarith

/-! ### Section 4: Rational stereographic curve polynomial -/

noncomputable def coordPoly {m : ℕ} (u b : E (m + 1)) (i : Fin (m + 1)) : Polynomial ℝ :=
  Polynomial.C (u i) * (1 - Polynomial.X ^ 2) + Polynomial.C (2 * b i) * Polynomial.X

lemma coordPoly_natDegree_le {m : ℕ} (u b : E (m + 1)) (i : Fin (m + 1)) :
    (coordPoly u b i).natDegree ≤ 2 := by
  unfold coordPoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_X_pow_le 2
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_X_le).trans (by omega)

lemma coordPoly_eval {m : ℕ} (u b : E (m + 1)) (i : Fin (m + 1)) (t : ℝ) :
    (coordPoly u b i).eval t = u i * (1 - t ^ 2) + 2 * b i * t := by
  simp [coordPoly]

noncomputable def stereoPoly {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℝ) (d : ℕ)
    (u b : E (m + 1)) : Polynomial ℝ :=
  ∑ s ∈ P.support,
    Polynomial.C (P.coeff s) *
      (1 + Polynomial.X ^ 2) ^ (d - ∑ i : Fin (m + 1), s i) *
      ∏ i : Fin (m + 1), (coordPoly u b i) ^ (s i)

lemma natDegree_finset_sum_le {ι : Type*} (S : Finset ι) (g : ι → Polynomial ℝ) (N : ℕ)
    (hg : ∀ s ∈ S, (g s).natDegree ≤ N) :
    (∑ s ∈ S, g s).natDegree ≤ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s)) (ih fun b hb => hg b (Finset.mem_insert_of_mem hb)))

lemma stereoPoly_natDegree_le {m d : ℕ} {P : MvPolynomial (Fin (m + 1)) ℝ}
    (hd : P.totalDegree = d) (u b : E (m + 1)) :
    (stereoPoly P d u b).natDegree ≤ 2 * d := by
  unfold stereoPoly
  refine natDegree_finset_sum_le P.support _ (2 * d) fun s hs => ?_
  have hs_sum : ∑ i : Fin (m + 1), s i ≤ d := by
    have h1 : ∑ i : Fin (m + 1), s i = s.sum (fun _ e => e) :=
      (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
    rw [h1, ← hd]
    exact MvPolynomial.le_totalDegree hs
  have h1x2 : ((1 : Polynomial ℝ) + Polynomial.X ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (Polynomial.natDegree_X_pow_le 2))
  have hpow1 : (((1 : Polynomial ℝ) + Polynomial.X ^ 2) ^ (d - ∑ i : Fin (m + 1), s i)).natDegree ≤
      (d - ∑ i : Fin (m + 1), s i) * 2 :=
    Polynomial.natDegree_pow_le_of_le _ h1x2
  have hprod : (∏ i : Fin (m + 1), (coordPoly u b i) ^ (s i)).natDegree ≤
      (∑ i : Fin (m + 1), s i) * 2 := by
    calc (∏ i : Fin (m + 1), (coordPoly u b i) ^ (s i)).natDegree
        ≤ ∑ i : Fin (m + 1), ((coordPoly u b i) ^ (s i)).natDegree :=
          Polynomial.natDegree_prod_le Finset.univ (fun i => (coordPoly u b i) ^ (s i))
      _ ≤ ∑ i : Fin (m + 1), s i * 2 :=
          Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le_of_le _ (coordPoly_natDegree_le u b i)
      _ = (∑ i : Fin (m + 1), s i) * 2 := (Finset.sum_mul _ _ _).symm
  have hmul1 : (Polynomial.C (P.coeff s) *
      (1 + Polynomial.X ^ 2) ^ (d - ∑ i : Fin (m + 1), s i)).natDegree ≤
      (d - ∑ i : Fin (m + 1), s i) * 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans hpow1
  have hmul2 := Polynomial.natDegree_mul_le (p := Polynomial.C (P.coeff s) *
      (1 + Polynomial.X ^ 2) ^ (d - ∑ i : Fin (m + 1), s i))
      (q := ∏ i : Fin (m + 1), (coordPoly u b i) ^ (s i))
  omega

lemma stereoPoly_eval {m d : ℕ} {P : MvPolynomial (Fin (m + 1)) ℝ}
    (hd : P.totalDegree = d) (u b : E (m + 1)) (t : ℝ) :
    (stereoPoly P d u b).eval t =
      (1 + t ^ 2) ^ d *
        MvPolynomial.eval (fun i => (u i * (1 - t ^ 2) + 2 * b i * t) / (1 + t ^ 2)) P := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  rw [MvPolynomial.eval_eq', Finset.mul_sum]
  unfold stereoPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_sum : ∑ i : Fin (m + 1), s i ≤ d := by
    have h1 : ∑ i : Fin (m + 1), s i = s.sum (fun _ e => e) :=
      (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
    rw [h1, ← hd]
    exact MvPolynomial.le_totalDegree hs
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod,
    coordPoly_eval]
  have hprod_div : ∏ i : Fin (m + 1), ((u i * (1 - t ^ 2) + 2 * b i * t) / (1 + t ^ 2)) ^ (s i) =
      (∏ i : Fin (m + 1), (u i * (1 - t ^ 2) + 2 * b i * t) ^ (s i)) /
        (1 + t ^ 2) ^ (∑ i : Fin (m + 1), s i) := by
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_div]
  have hpow_split : (1 + t ^ 2) ^ d =
      (1 + t ^ 2) ^ (d - ∑ i : Fin (m + 1), s i) * (1 + t ^ 2) ^ (∑ i : Fin (m + 1), s i) := by
    rw [← pow_add, Nat.sub_add_cancel hs_sum]
  have hden_pow : (1 + t ^ 2) ^ (∑ i : Fin (m + 1), s i) ≠ 0 := pow_ne_zero _ hden
  rw [hpow_split]
  field_simp [hden_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => by ring

lemma stereoPoly_eval_zero {m d : ℕ} {P : MvPolynomial (Fin (m + 1)) ℝ}
    (hd : P.totalDegree = d) (u b : E (m + 1)) :
    (stereoPoly P d u b).eval 0 = MvPolynomial.eval (fun i => u i) P := by
  rw [stereoPoly_eval hd u b 0]
  simp

/-! ### Section 5: 1D fiber measure bound via rational stereographic reparameterization -/

noncomputable def splitEquiv (m : ℕ) : E (m + 1) ≃ᵐ ℝ × (Fin m → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)

lemma splitEquiv_measurePreserving (m : ℕ) :
    MeasurePreserving (splitEquiv m) volume (volume.prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)

lemma splitEquiv_symm_apply {m : ℕ} (y0 : ℝ) (y' : Fin m → ℝ) :
    (splitEquiv m).symm (y0, y') = WithLp.toLp 2 (Fin.cons y0 y') := by
  ext k
  change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (y0, y')) k =
    (Fin.cons y0 y' : Fin (m + 1) → ℝ) k
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) 0 y0 y' k =
    (Fin.cons y0 y' : Fin (m + 1) → ℝ) k
  rw [Fin.insertNth_zero']

lemma norm_sq_cons {m : ℕ} (y0 : ℝ) (y' : Fin m → ℝ) :
    ‖WithLp.toLp 2 (Fin.cons y0 y' : Fin (m + 1) → ℝ)‖ ^ 2 =
      y0 ^ 2 + ‖WithLp.toLp 2 y'‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ => ℝ), PiLp.norm_sq_eq_of_L2 (fun _ => ℝ), Fin.sum_univ_succ]
  simp [Real.norm_eq_abs, sq_abs]

lemma fiber_measure_le {m d : ℕ} (hd1 : 1 ≤ d) {P : MvPolynomial (Fin (m + 1)) ℝ}
    (hd : P.totalDegree = d) (R : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1))
    (hRe0 : 1 ≤ |MvPolynomial.eval (fun i => (R (e0 m)) i) P|)
    {δ ε : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hε_pos : 0 < ε)
    (y' : Fin m → ℝ) (hr_gt : δ < ‖WithLp.toLp 2 y'‖) (hr_le : ‖WithLp.toLp 2 y'‖ ≤ 1) :
    volume {y0 : ℝ | y0 ∈ Set.Icc (-1 : ℝ) 1 ∧
      |MvPolynomial.eval (fun i =>
        (R (‖(splitEquiv m).symm (y0, y')‖⁻¹ • (splitEquiv m).symm (y0, y'))) i) P| ≤ ε} ≤
      ENNReal.ofReal (180 * (2 * (d : ℝ) + 1) ^ 2 / δ ^ 4 * ε ^ ((1 : ℝ) / (2 * (d : ℝ)))) := by
  set r : ℝ := ‖WithLp.toLp 2 y'‖
  have hr_pos : 0 < r := lt_trans hδ_pos hr_gt
  set T : ℝ := 3 / δ
  have hT_ge6 : 6 ≤ T := by
    dsimp only [T]
    rw [le_div_iff₀ hδ_pos]
    linarith
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  set w : E (m + 1) := WithLp.toLp 2 (Fin.cons (0 : ℝ) (fun j : Fin m => y' j / r))
  set Q : Polynomial ℝ := stereoPoly P d (R (e0 m)) (R w)
  set α : ℝ := (2 * T ^ 2) ^ d * ε
  have hα_pos : 0 < α := by positivity
  set Et : Set ℝ := {t : ℝ | t ∈ Set.Icc (δ / 3) T ∧ |Q.eval t| ≤ α}
  set φ : ℝ → ℝ := fun t => (r / 2) * (t⁻¹ - t)
  have hsub : {y0 : ℝ | y0 ∈ Set.Icc (-1 : ℝ) 1 ∧
      |MvPolynomial.eval (fun i =>
        (R (‖(splitEquiv m).symm (y0, y')‖⁻¹ • (splitEquiv m).symm (y0, y'))) i) P| ≤ ε} ⊆
      φ '' Et := by
    intro y0 ⟨hy0_Icc, hy0_P⟩
    set s : ℝ := Real.sqrt (y0 ^ 2 + r ^ 2)
    have hsq_pos : 0 < y0 ^ 2 + r ^ 2 := by positivity
    have hs_sq : s ^ 2 = y0 ^ 2 + r ^ 2 := Real.sq_sqrt hsq_pos.le
    have hs_gt_abs : |y0| < s := by
      have h1 : |y0| ^ 2 < s ^ 2 := by rw [sq_abs, hs_sq]; nlinarith
      nlinarith [abs_nonneg y0, Real.sqrt_nonneg (y0 ^ 2 + r ^ 2)]
    have hsp_pos : 0 < s + y0 := by linarith [neg_abs_le y0]
    have hsm_pos : 0 < s - y0 := by linarith [le_abs_self y0]
    have hs_le2 : s ≤ 2 := by
      have h1 : y0 ^ 2 + r ^ 2 ≤ 2 ^ 2 := by
        have hy0_sq : y0 ^ 2 ≤ 1 := by nlinarith [hy0_Icc.1, hy0_Icc.2]
        have hr_sq : r ^ 2 ≤ 1 := by nlinarith
        linarith
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt h1
    set t : ℝ := r / (s + y0)
    have ht_pos : 0 < t := div_pos hr_pos hsp_pos
    have ht_eq_sub : t = (s - y0) / r := by
      dsimp only [t]
      field_simp [hsp_pos.ne', hr_pos.ne']
      nlinarith [hs_sq]
    have hφt : φ t = y0 := by
      dsimp only [φ]
      have ht_inv : t⁻¹ = (s + y0) / r := by dsimp only [t]; rw [inv_div]
      rw [ht_inv, ht_eq_sub]
      field_simp [hr_pos.ne']
      ring
    have ht_lo : δ / 3 ≤ t := by
      dsimp only [t]
      have hsp_le3 : s + y0 ≤ 3 := by linarith [hy0_Icc.2]
      calc δ / 3 ≤ r / 3 := by linarith
        _ ≤ r / (s + y0) := div_le_div_of_nonneg_left hr_pos.le hsp_pos hsp_le3
    have ht_hi : t ≤ T := by
      rw [ht_eq_sub]
      dsimp only [T]
      have hsm_le3 : s - y0 ≤ 3 := by linarith [hy0_Icc.1]
      calc (s - y0) / r ≤ 3 / r := div_le_div_of_nonneg_right hsm_le3 hr_pos.le
        _ ≤ 3 / δ := div_le_div_of_nonneg_left (by norm_num) hδ_pos hr_gt.le
    have hy_norm : ‖(splitEquiv m).symm (y0, y')‖ = r * (1 + t ^ 2) / (2 * t) := by
      have hsq : ‖(splitEquiv m).symm (y0, y')‖ ^ 2 = (r * (1 + t ^ 2) / (2 * t)) ^ 2 := by
        rw [splitEquiv_symm_apply, norm_sq_cons, ← hφt]
        dsimp only [φ]
        field_simp [ht_pos.ne']
        ring
      have hrhs_pos : 0 ≤ r * (1 + t ^ 2) / (2 * t) := by positivity
      nlinarith [norm_nonneg ((splitEquiv m).symm (y0, y'))]
    have hvec : ‖(splitEquiv m).symm (y0, y')‖⁻¹ • (splitEquiv m).symm (y0, y') =
        ((1 - t ^ 2) / (1 + t ^ 2)) • e0 m + (2 * t / (1 + t ^ 2)) • w := by
      rw [hy_norm, splitEquiv_symm_apply]
      ext k
      refine Fin.cases ?_ ?_ k
      · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.cons_zero,
          e0, EuclideanSpace.single, PiLp.single_apply, ite_true, w]
        rw [← hφt]
        dsimp only [φ]
        have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
        field_simp [hr_pos.ne', ht_pos.ne', h1t2]
        ring
      · intro j
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.cons_succ,
          e0, EuclideanSpace.single, PiLp.single_apply, Fin.succ_ne_zero, ite_false, w]
        have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
        field_simp [hr_pos.ne', ht_pos.ne', h1t2]
        ring
    have hRvec : ∀ i : Fin (m + 1),
        (R (‖(splitEquiv m).symm (y0, y')‖⁻¹ • (splitEquiv m).symm (y0, y'))) i =
          ((R (e0 m)) i * (1 - t ^ 2) + 2 * (R w) i * t) / (1 + t ^ 2) := by
      intro i
      rw [hvec, map_add, map_smul, map_smul]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [h1t2]
    have hQ_eval : |Q.eval t| ≤ α := by
      dsimp only [Q]
      rw [stereoPoly_eval hd (R (e0 m)) (R w) t, abs_mul, abs_of_nonneg (by positivity)]
      have hfun :
          (fun i : Fin (m + 1) => ((R (e0 m)) i * (1 - t ^ 2) + 2 * (R w) i * t) / (1 + t ^ 2)) =
          (fun i : Fin (m + 1) =>
            (R (‖(splitEquiv m).symm (y0, y')‖⁻¹ • (splitEquiv m).symm (y0, y'))) i) :=
        funext fun i => (hRvec i).symm
      rw [hfun]
      have h1t2_le : (1 + t ^ 2) ^ d ≤ (2 * T ^ 2) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        nlinarith
      exact mul_le_mul h1t2_le hy0_P (abs_nonneg _) (by positivity)
    exact ⟨t, ⟨⟨ht_lo, ht_hi⟩, hQ_eval⟩, hφt⟩
  have hEt_meas : MeasurableSet Et := by
    refine measurableSet_Icc.inter ?_
    exact isClosed_le Q.continuous.abs continuous_const |>.measurableSet
  have hφ_anti : AntitoneOn φ Et := by
    intro a ha b hb hab
    have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha.1.1
    have hinv : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos hab
    dsimp only [φ]
    nlinarith
  have hφ_deriv : ∀ t ∈ Et, HasDerivWithinAt φ (-(r / 2) * ((t ^ 2)⁻¹ + 1)) Et t := by
    intro t ht
    have ht_ne : t ≠ 0 := (lt_of_lt_of_le (by positivity) ht.1.1).ne'
    have hd1_t : HasDerivAt (fun x : ℝ => x⁻¹ - x) (-(t ^ 2)⁻¹ - 1) t :=
      (hasDerivAt_inv ht_ne).sub (hasDerivAt_id t)
    have hd2_t : HasDerivAt φ ((r / 2) * (-(t ^ 2)⁻¹ - 1)) t :=
      hd1_t.const_mul (r / 2)
    have heq_d : (r / 2) * (-(t ^ 2)⁻¹ - 1) = -(r / 2) * ((t ^ 2)⁻¹ + 1) := by ring
    rw [heq_d] at hd2_t
    exact hd2_t.hasDerivWithinAt
  have hvol_img : volume (φ '' Et) ≤ ENNReal.ofReal (5 / δ ^ 2) * volume Et := by
    rw [← lintegral_deriv_eq_volume_image_of_antitoneOn hEt_meas hφ_deriv hφ_anti]
    calc ∫⁻ t in Et, ENNReal.ofReal (-(-(r / 2) * ((t ^ 2)⁻¹ + 1)))
        ≤ ∫⁻ _t in Et, ENNReal.ofReal (5 / δ ^ 2) := by
          refine setLIntegral_mono' hEt_meas fun t ht => ENNReal.ofReal_le_ofReal ?_
          have ht_lo : δ / 3 ≤ t := ht.1.1
          have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
          have ht2 : δ ^ 2 / 9 ≤ t ^ 2 := by nlinarith
          have hinv_le : (t ^ 2)⁻¹ ≤ 9 / δ ^ 2 := by
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          have hone_le : (1 : ℝ) ≤ 1 / δ ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          have hneg : -(-(r / 2) * ((t ^ 2)⁻¹ + 1)) = (r / 2) * ((t ^ 2)⁻¹ + 1) := by ring
          rw [hneg]
          have h10 : 9 / δ ^ 2 + 1 / δ ^ 2 = 10 / δ ^ 2 := by ring
          have hsum_le : (t ^ 2)⁻¹ + 1 ≤ 10 / δ ^ 2 := by linarith
          calc (r / 2) * ((t ^ 2)⁻¹ + 1) ≤ (1 / 2) * (10 / δ ^ 2) :=
                mul_le_mul (by linarith) hsum_le (by positivity) (by positivity)
            _ = 5 / δ ^ 2 := by ring
      _ = ENNReal.ofReal (5 / δ ^ 2) * volume Et := setLIntegral_const Et _
  have hEt_sub : Et ⊆ {t : ℝ | t ∈ Set.Icc 0 T ∧ |Q.eval t| ≤ α} := fun t ht =>
    ⟨⟨le_trans (by positivity) ht.1.1, ht.1.2⟩, ht.2⟩
  have hQ0 : 1 ≤ |Q.eval 0| := by
    dsimp only [Q]
    rw [stereoPoly_eval_zero hd]
    exact hRe0
  have hQ_deg : Q.natDegree ≤ 2 * d := stereoPoly_natDegree_le hd (R (e0 m)) (R w)
  have hvol_Et : volume Et ≤
      ENNReal.ofReal (2 * ((2 * d : ℕ) + 1 : ℝ) ^ 2 * T * α ^ ((1 : ℝ) / ((2 * d : ℕ) : ℝ))) :=
    (measure_mono hEt_sub).trans
      (poly_sublevel_measure_le (D := 2 * d) (by omega) hQ_deg hQ0 hT_pos hα_pos)
  have hα_rpow : α ^ ((1 : ℝ) / ((2 * d : ℕ) : ℝ)) ≤ 2 * T * ε ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
    have hcast : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
    rw [hcast]
    have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      linarith
    have hα_le : α ≤ (2 * T) ^ (2 * d) * ε := by
      dsimp only [α]
      refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
      calc (2 * T ^ 2) ^ d ≤ ((2 * T) ^ 2) ^ d := by
            refine pow_le_pow_left₀ (by positivity) ?_ d
            nlinarith
        _ = (2 * T) ^ (2 * d) := by rw [← pow_mul]
    calc α ^ ((1 : ℝ) / (2 * (d : ℝ)))
        ≤ ((2 * T) ^ (2 * d) * ε) ^ ((1 : ℝ) / (2 * (d : ℝ))) :=
          Real.rpow_le_rpow hα_pos.le hα_le (by positivity)
      _ = ((2 * T) ^ (2 * d)) ^ ((1 : ℝ) / (2 * (d : ℝ))) * ε ^ ((1 : ℝ) / (2 * (d : ℝ))) :=
          Real.mul_rpow (by positivity) hε_pos.le
      _ = 2 * T * ε ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have hmul : ((2 * d : ℕ) : ℝ) * ((1 : ℝ) / (2 * (d : ℝ))) = 1 := by
            rw [hcast, mul_one_div_cancel h2d_pos.ne']
          rw [hmul, Real.rpow_one]
  calc volume {y0 : ℝ | y0 ∈ Set.Icc (-1 : ℝ) 1 ∧
        |MvPolynomial.eval (fun i =>
          (R (‖(splitEquiv m).symm (y0, y')‖⁻¹ • (splitEquiv m).symm (y0, y'))) i) P| ≤ ε}
      ≤ volume (φ '' Et) := measure_mono hsub
    _ ≤ ENNReal.ofReal (5 / δ ^ 2) * volume Et := hvol_img
    _ ≤ ENNReal.ofReal (5 / δ ^ 2) *
        ENNReal.ofReal (2 * ((2 * d : ℕ) + 1 : ℝ) ^ 2 * T * α ^ ((1 : ℝ) / ((2 * d : ℕ) : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal ((5 / δ ^ 2) *
        (2 * ((2 * d : ℕ) + 1 : ℝ) ^ 2 * T * α ^ ((1 : ℝ) / ((2 * d : ℕ) : ℝ)))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (180 * (2 * (d : ℝ) + 1) ^ 2 / δ ^ 4 * ε ^ ((1 : ℝ) / (2 * (d : ℝ)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hcast2 : (((2 * d : ℕ) : ℝ) + 1) = 2 * (d : ℝ) + 1 := by push_cast; ring
        rw [hcast2]
        calc (5 / δ ^ 2) * (2 * (2 * (d : ℝ) + 1) ^ 2 * T * α ^ ((1 : ℝ) / ((2 * d : ℕ) : ℝ)))
            ≤ (5 / δ ^ 2) * (2 * (2 * (d : ℝ) + 1) ^ 2 * T *
                (2 * T * ε ^ ((1 : ℝ) / (2 * (d : ℝ))))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hα_rpow (by positivity)
          _ = 180 * (2 * (d : ℝ) + 1) ^ 2 / δ ^ 4 * ε ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
              dsimp only [T]
              field_simp [hδ_pos.ne']
              ring

/-! ### Section 6: Global volume bound on the cone and proof of the main theorem -/

lemma measurable_mvEval_sphere_map {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℝ)
    (R : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    Measurable (fun p : ℝ × (Fin m → ℝ) =>
      |MvPolynomial.eval (fun i =>
        (R (‖(splitEquiv m).symm p‖⁻¹ • (splitEquiv m).symm p)) i) P|) := by
  have hmap : Measurable (fun p : ℝ × (Fin m → ℝ) =>
      R (‖(splitEquiv m).symm p‖⁻¹ • (splitEquiv m).symm p)) := by
    refine R.continuous.measurable.comp ?_
    exact (continuous_norm.measurable.comp (splitEquiv m).symm.measurable).inv.smul
      (splitEquiv m).symm.measurable
  have hcoord : ∀ i : Fin (m + 1), Measurable (fun p : ℝ × (Fin m → ℝ) =>
      (R (‖(splitEquiv m).symm p‖⁻¹ • (splitEquiv m).symm p)) i) := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) i).measurable.comp hmap
  have heq : (fun p : ℝ × (Fin m → ℝ) =>
      MvPolynomial.eval (fun i =>
        (R (‖(splitEquiv m).symm p‖⁻¹ • (splitEquiv m).symm p)) i) P) =
      fun p => ∑ s ∈ P.support, P.coeff s *
        ∏ i : Fin (m + 1), ((R (‖(splitEquiv m).symm p‖⁻¹ • (splitEquiv m).symm p)) i) ^ (s i) := by
    ext p
    exact MvPolynomial.eval_eq' _ P
  refine continuous_abs.measurable.comp ?_
  rw [heq]
  refine Finset.measurable_sum _ fun s _ => Measurable.mul measurable_const ?_
  refine Finset.measurable_prod _ fun i _ => (hcoord i).pow_const (s i)

lemma volume_preimage_closedBall {m : ℕ} (r : ℝ) :
    volume {y' : Fin m → ℝ | ‖WithLp.toLp 2 y'‖ ≤ r} =
      volume (Metric.closedBall (0 : E m) r) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  rw [← hmp.map_eq, (MeasurableEquiv.toLp 2 (Fin m → ℝ)).map_apply]
  congr 1
  ext y'
  simp [Metric.mem_closedBall, dist_zero_right]

lemma volume_closedBall_scale {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    volume (Metric.closedBall (0 : E m) δ) ≤
      ENNReal.ofReal δ * volume (Metric.closedBall (0 : E m) 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  gcongr
  rw [← ENNReal.ofReal_pow hδ0]
  exact ENNReal.ofReal_le_ofReal (pow_le_of_le_one hδ0 hδ1 (by omega))

lemma anticonc_pos_le_one {m d : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d)
    {P : MvPolynomial (Fin (m + 1)) ℝ} (hd : P.totalDegree = d)
    (hvar : variance (OMA.S_mo_467022.evalS P) (OMA.S_mo_467022.unifSphere (m + 1)) = 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ((OMA.S_mo_467022.unifSphere (m + 1)) {x | |OMA.S_mo_467022.evalS P x| ≤ ε}).toReal ≤
      ((1 + 2880 * (2 * (d : ℝ) + 1) ^ 2) *
        (volume (Metric.closedBall (0 : E m) 1)).toReal /
        (volume (Metric.ball (0 : E (m + 1)) 1)).toReal) *
        ε ^ ((1 : ℝ) / (10 * (d : ℝ))) := by
  have hn : 2 ≤ m + 1 := by omega
  obtain ⟨u, hu_ge⟩ := exists_point_ge_one hn hvar
  have hu_norm : ‖(u : E (m + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  obtain ⟨R, hRe0_eq⟩ := exists_isometry_e0_to_u (u : E (m + 1)) hu_norm
  have hRe0 : 1 ≤ |MvPolynomial.eval (fun i => (R (e0 m)) i) P| := by
    rw [hRe0_eq]
    exact hu_ge
  set A : Set (sphere (0 : E (m + 1)) 1) := {x | |OMA.S_mo_467022.evalS P x| ≤ ε}
  have hA_meas : MeasurableSet A :=
    (isClosed_le (evalS_continuous P).abs continuous_const).measurableSet
  have hdim_pos : (0 : ℝ) < ((Module.finrank ℝ (E (m + 1)) : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 0 < m + 1)
  have hball_ne0 : volume (Metric.ball (0 : E (m + 1)) 1) ≠ 0 :=
    (isOpen_ball.measure_ne_zero _ (Metric.nonempty_ball.mpr zero_lt_one))
  have hball_lt_top : volume (Metric.ball (0 : E (m + 1)) 1) < ⊤ := measure_ball_lt_top
  have hball_toReal_pos : 0 < (volume (Metric.ball (0 : E (m + 1)) 1)).toReal :=
    ENNReal.toReal_pos hball_ne0 hball_lt_top.ne
  have hprob_eq : ((OMA.S_mo_467022.unifSphere (m + 1)) A).toReal =
      (volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A))).toReal /
        (volume (Metric.ball (0 : E (m + 1)) 1)).toReal := by
    simp only [OMA.S_mo_467022.unifSphere, Measure.smul_apply, smul_eq_mul]
    rw [Measure.toSphere_apply' volume hA_meas, Measure.toSphere_apply_univ volume]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    field_simp [hdim_pos.ne', hball_toReal_pos.ne']
  rw [hprob_eq]
  set δ : ℝ := (1 / 2 : ℝ) * ε ^ ((1 : ℝ) / (10 * (d : ℝ)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    have hrp : ε ^ ((1 : ℝ) / (10 * (d : ℝ))) ≤ 1 :=
      Real.rpow_le_one hε_pos.le hε_le (by positivity)
    linarith
  have hδ_le1 : δ ≤ 1 := by linarith
  set Cone : Set (E (m + 1)) :=
    {y : E (m + 1) | 0 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧
      |MvPolynomial.eval (fun i => (R (‖y‖⁻¹ • y)) i) P| ≤ ε}
  have hcone_le : volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A)) ≤ volume Cone := by
    have hRmp : MeasurePreserving R.toHomeomorph.toMeasurableEquiv volume volume :=
      R.measurePreserving
    conv_lhs => rw [← hRmp.map_eq, R.toHomeomorph.toMeasurableEquiv.map_apply]
    refine measure_mono fun y hy => ?_
    change R y ∈ Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A) at hy
    rw [Set.mem_smul] at hy
    obtain ⟨c, hc, x, hx, hcx⟩ := hy
    obtain ⟨xs, hxsA, rfl⟩ := hx
    have hx_norm : ‖(xs : E (m + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp xs.2
    have hy_norm : ‖y‖ = c := by
      rw [← R.norm_map y, ← hcx, norm_smul, Real.norm_of_nonneg hc.1.le, hx_norm, mul_one]
    refine ⟨by rw [hy_norm]; exact hc.1, by rw [hy_norm]; exact hc.2.le, ?_⟩
    have hRunit : R (‖y‖⁻¹ • y) = (xs : E (m + 1)) := by
      rw [map_smul, ← hcx, hy_norm, smul_smul, inv_mul_cancel₀ hc.1.ne', one_smul]
    simp only [hRunit]
    exact hxsA
  set C1 : Set (ℝ × (Fin m → ℝ)) :=
    Set.Icc (-1 : ℝ) 1 ×ˢ {y' : Fin m → ℝ | ‖WithLp.toLp 2 y'‖ ≤ δ}
  set C2 : Set (ℝ × (Fin m → ℝ)) :=
    {p : ℝ × (Fin m → ℝ) | δ < ‖WithLp.toLp 2 p.2‖ ∧ ‖WithLp.toLp 2 p.2‖ ≤ 1 ∧
      p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      |MvPolynomial.eval (fun i =>
        (R (‖(splitEquiv m).symm p‖⁻¹ • (splitEquiv m).symm p)) i) P| ≤ ε}
  have hsplit_sub : (splitEquiv m).symm ⁻¹' Cone ⊆ C1 ∪ C2 := by
    intro ⟨y0, y'⟩ hy
    change (splitEquiv m).symm (y0, y') ∈ Cone at hy
    have hnorm_le1 : ‖(splitEquiv m).symm (y0, y')‖ ≤ 1 := hy.2.1
    have hnsq : y0 ^ 2 + ‖WithLp.toLp 2 y'‖ ^ 2 ≤ 1 := by
      have h1 : ‖(splitEquiv m).symm (y0, y')‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg ((splitEquiv m).symm (y0, y'))]
      rw [splitEquiv_symm_apply, norm_sq_cons] at h1
      exact h1
    have hy0_Icc : y0 ∈ Set.Icc (-1 : ℝ) 1 := by
      have hy0_sq : y0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖WithLp.toLp 2 y'‖]
      exact ⟨by nlinarith, by nlinarith⟩
    have hy'_le1 : ‖WithLp.toLp 2 y'‖ ≤ 1 := by
      have hy'_sq : ‖WithLp.toLp 2 y'‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg y0]
      nlinarith [norm_nonneg (WithLp.toLp 2 y')]
    by_cases hδ_case : ‖WithLp.toLp 2 y'‖ ≤ δ
    · exact Or.inl ⟨hy0_Icc, hδ_case⟩
    · exact Or.inr ⟨lt_of_not_ge hδ_case, hy'_le1, hy0_Icc, hy.2.2⟩
  have hvol_Cone_eq : volume Cone = (volume.prod volume) ((splitEquiv m).symm ⁻¹' Cone) := by
    rw [← (splitEquiv_measurePreserving m).symm.map_eq, (splitEquiv m).symm.map_apply]
  have hC1_vol : (volume.prod volume) C1 ≤
      ENNReal.ofReal (ε ^ ((1 : ℝ) / (10 * (d : ℝ)))) *
        volume (Metric.closedBall (0 : E m) 1) := by
    dsimp only [C1]
    rw [Measure.prod_prod, Real.volume_Icc, volume_preimage_closedBall]
    have h2eq : (1 : ℝ) - (-1) = 2 := by norm_num
    rw [h2eq]
    calc ENNReal.ofReal 2 * volume (Metric.closedBall (0 : E m) δ)
        ≤ ENNReal.ofReal 2 * (ENNReal.ofReal δ * volume (Metric.closedBall (0 : E m) 1)) := by
          gcongr
          exact volume_closedBall_scale hm hδ_pos.le hδ_le1
      _ = (ENNReal.ofReal 2 * ENNReal.ofReal δ) * volume (Metric.closedBall (0 : E m) 1) := by
          ring
      _ = ENNReal.ofReal (2 * δ) * volume (Metric.closedBall (0 : E m) 1) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
      _ = ENNReal.ofReal (ε ^ ((1 : ℝ) / (10 * (d : ℝ)))) *
          volume (Metric.closedBall (0 : E m) 1) := by
          congr 2
          dsimp only [δ]
          ring
  have hC2_meas : MeasurableSet C2 := by
    have hnorm2 : Measurable (fun p : ℝ × (Fin m → ℝ) => ‖WithLp.toLp 2 p.2‖) :=
      continuous_norm.measurable.comp
        ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp measurable_snd)
    have h1 : MeasurableSet {p : ℝ × (Fin m → ℝ) | δ < ‖WithLp.toLp 2 p.2‖} :=
      measurableSet_lt measurable_const hnorm2
    have h2 : MeasurableSet {p : ℝ × (Fin m → ℝ) | ‖WithLp.toLp 2 p.2‖ ≤ 1} :=
      measurableSet_le hnorm2 measurable_const
    have h3 : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Icc (-1 : ℝ) 1} :=
      measurableSet_Icc.preimage measurable_fst
    have h4 : MeasurableSet {p : ℝ × (Fin m → ℝ) |
        |MvPolynomial.eval (fun i =>
          (R (‖(splitEquiv m).symm p‖⁻¹ • (splitEquiv m).symm p)) i) P| ≤ ε} :=
      measurableSet_le (measurable_mvEval_sphere_map P R) measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  set M_val : ℝ := 180 * (2 * (d : ℝ) + 1) ^ 2 / δ ^ 4 * ε ^ ((1 : ℝ) / (2 * (d : ℝ)))
  have hM_eq : M_val = 2880 * (2 * (d : ℝ) + 1) ^ 2 * ε ^ ((1 : ℝ) / (10 * (d : ℝ))) := by
    dsimp only [M_val, δ]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hpow4 : ((1 / 2 : ℝ) * ε ^ ((1 : ℝ) / (10 * (d : ℝ)))) ^ 4 =
        (1 / 16 : ℝ) * ε ^ ((4 : ℝ) / (10 * (d : ℝ))) := by
      rw [mul_pow, ← Real.rpow_natCast (ε ^ _), ← Real.rpow_mul hε_pos.le]
      have hexp : (1 : ℝ) / (10 * (d : ℝ)) * (4 : ℕ) = 4 / (10 * (d : ℝ)) := by
        push_cast; ring
      rw [hexp]
      norm_num
    rw [hpow4]
    have hdiv_rpow : ε ^ ((1 : ℝ) / (2 * (d : ℝ))) / ε ^ ((4 : ℝ) / (10 * (d : ℝ))) =
        ε ^ ((1 : ℝ) / (10 * (d : ℝ))) := by
      rw [← Real.rpow_sub hε_pos]
      congr 1
      field_simp [hd_pos.ne']
      ring
    have hne : ε ^ ((4 : ℝ) / (10 * (d : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hε_pos _).ne'
    calc 180 * (2 * (d : ℝ) + 1) ^ 2 / ((1 / 16 : ℝ) * ε ^ ((4 : ℝ) / (10 * (d : ℝ)))) *
          ε ^ ((1 : ℝ) / (2 * (d : ℝ)))
        = 2880 * (2 * (d : ℝ) + 1) ^ 2 *
          (ε ^ ((1 : ℝ) / (2 * (d : ℝ))) / ε ^ ((4 : ℝ) / (10 * (d : ℝ)))) := by
          field_simp [hne]
          ring
      _ = 2880 * (2 * (d : ℝ) + 1) ^ 2 * ε ^ ((1 : ℝ) / (10 * (d : ℝ))) := by rw [hdiv_rpow]
  have hB1_meas : MeasurableSet {y' : Fin m → ℝ | ‖WithLp.toLp 2 y'‖ ≤ 1} :=
    measurableSet_le (continuous_norm.measurable.comp (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable)
      measurable_const
  have hC2_vol : (volume.prod volume) C2 ≤
      ENNReal.ofReal M_val * volume (Metric.closedBall (0 : E m) 1) := by
    rw [Measure.prod_apply_symm hC2_meas]
    calc ∫⁻ y' : Fin m → ℝ, volume ((fun y0 => (y0, y')) ⁻¹' C2) ∂volume
        ≤ ∫⁻ y' : Fin m → ℝ,
            Set.indicator {y' : Fin m → ℝ | ‖WithLp.toLp 2 y'‖ ≤ 1}
              (fun _ => ENNReal.ofReal M_val) y' ∂volume := by
          refine lintegral_mono fun y' => ?_
          by_cases h1 : ‖WithLp.toLp 2 y'‖ ≤ 1
          · rw [Set.indicator_of_mem (show y' ∈ {y' : Fin m → ℝ | ‖WithLp.toLp 2 y'‖ ≤ 1} from h1)]
            by_cases hδ : δ < ‖WithLp.toLp 2 y'‖
            · have hfib : (fun y0 => (y0, y')) ⁻¹' C2 =
                  {y0 : ℝ | y0 ∈ Set.Icc (-1 : ℝ) 1 ∧
                    |MvPolynomial.eval (fun i =>
                      (R (‖(splitEquiv m).symm (y0, y')‖⁻¹ • (splitEquiv m).symm (y0, y'))) i) P| ≤ ε} := by
                ext y0
                simp only [Set.mem_preimage, Set.mem_ofPred_eq, C2]
                tauto
              rw [hfib]
              exact fiber_measure_le hd1 hd R hRe0 hδ_pos hδ_half hε_pos y' hδ h1
            · have hempty : (fun y0 => (y0, y')) ⁻¹' C2 = ∅ := by
                ext y0
                simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
                  C2]
                intro hmem
                exact hδ hmem.1
              rw [hempty, measure_empty]
              exact bot_le
          · rw [Set.indicator_of_notMem (show y' ∉ {y' : Fin m → ℝ | ‖WithLp.toLp 2 y'‖ ≤ 1} from h1)]
            have hempty : (fun y0 => (y0, y')) ⁻¹' C2 = ∅ := by
              ext y0
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
                C2]
              intro hmem
              exact h1 hmem.2.1
            rw [hempty, measure_empty]
      _ = ENNReal.ofReal M_val * volume {y' : Fin m → ℝ | ‖WithLp.toLp 2 y'‖ ≤ 1} := by
          rw [lintegral_indicator hB1_meas, setLIntegral_const]
      _ = ENNReal.ofReal M_val * volume (Metric.closedBall (0 : E m) 1) := by
          rw [volume_preimage_closedBall]
  have hCone_bound : volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A)) ≤
      ENNReal.ofReal ((1 + 2880 * (2 * (d : ℝ) + 1) ^ 2) * ε ^ ((1 : ℝ) / (10 * (d : ℝ)))) *
        volume (Metric.closedBall (0 : E m) 1) := by
    calc volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A))
        ≤ volume Cone := hcone_le
      _ = (volume.prod volume) ((splitEquiv m).symm ⁻¹' Cone) := hvol_Cone_eq
      _ ≤ (volume.prod volume) (C1 ∪ C2) := measure_mono hsplit_sub
      _ ≤ (volume.prod volume) C1 + (volume.prod volume) C2 := measure_union_le C1 C2
      _ ≤ ENNReal.ofReal (ε ^ ((1 : ℝ) / (10 * (d : ℝ)))) * volume (Metric.closedBall (0 : E m) 1) +
          ENNReal.ofReal M_val * volume (Metric.closedBall (0 : E m) 1) := add_le_add hC1_vol hC2_vol
      _ = (ENNReal.ofReal (ε ^ ((1 : ℝ) / (10 * (d : ℝ)))) + ENNReal.ofReal M_val) *
          volume (Metric.closedBall (0 : E m) 1) := (add_mul _ _ _).symm
      _ = ENNReal.ofReal ((1 + 2880 * (2 * (d : ℝ) + 1) ^ 2) * ε ^ ((1 : ℝ) / (10 * (d : ℝ)))) *
          volume (Metric.closedBall (0 : E m) 1) := by
          rw [hM_eq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring
  have hrhs_ne_top :
      ENNReal.ofReal ((1 + 2880 * (2 * (d : ℝ) + 1) ^ 2) * ε ^ ((1 : ℝ) / (10 * (d : ℝ)))) *
        volume (Metric.closedBall (0 : E m) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have htoReal : (volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A))).toReal ≤
      (1 + 2880 * (2 * (d : ℝ) + 1) ^ 2) * ε ^ ((1 : ℝ) / (10 * (d : ℝ))) *
        (volume (Metric.closedBall (0 : E m) 1)).toReal := by
    have h1 := ENNReal.toReal_mono hrhs_ne_top hCone_bound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  calc (volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A))).toReal /
        (volume (Metric.ball (0 : E (m + 1)) 1)).toReal
      ≤ ((1 + 2880 * (2 * (d : ℝ) + 1) ^ 2) * ε ^ ((1 : ℝ) / (10 * (d : ℝ))) *
          (volume (Metric.closedBall (0 : E m) 1)).toReal) /
          (volume (Metric.ball (0 : E (m + 1)) 1)).toReal :=
        div_le_div_of_nonneg_right htoReal hball_toReal_pos.le
    _ = ((1 + 2880 * (2 * (d : ℝ) + 1) ^ 2) *
          (volume (Metric.closedBall (0 : E m) 1)).toReal /
          (volume (Metric.ball (0 : E (m + 1)) 1)).toReal) *
          ε ^ ((1 : ℝ) / (10 * (d : ℝ))) := by ring

end Mo467022Proof

theorem OMA.solution : type_of% @OMA.S_mo_467022.main := by
  intro n d hn
  by_cases hd0 : d = 0
  · refine ⟨1, zero_lt_one, 1, fun P hdeg hvar _ _ => ?_⟩
    have hd1 := Mo467022Proof.d_pos_of_variance_one hn hdeg hvar
    omega
  · have hd1 : 1 ≤ d := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    set c : ℝ := (1 : ℝ) / (10 * (d : ℝ))
    have hc_pos : 0 < c := by
      dsimp only [c]
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      positivity
    set K0 : ℝ := (1 + 2880 * (2 * (d : ℝ) + 1) ^ 2) *
      (MeasureTheory.volume (Metric.closedBall (0 : Mo467022Proof.E m) 1)).toReal /
      (MeasureTheory.volume (Metric.ball (0 : Mo467022Proof.E (m + 1)) 1)).toReal
    set c' : ℝ := max 1 K0
    have hc'_ge1 : 1 ≤ c' := le_max_left 1 K0
    have hc'_geK0 : K0 ≤ c' := le_max_right 1 K0
    have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
    refine ⟨c, hc_pos, c', fun P hdeg hvar ε hε => ?_⟩
    have hpos_bound : ∀ η : ℝ, 0 < η → η ≤ 1 →
        ((OMA.S_mo_467022.unifSphere (m + 1)) {x | |OMA.S_mo_467022.evalS P x| ≤ η}).toReal ≤
          c' * η ^ c := fun η hη_pos hη_le =>
      (Mo467022Proof.anticonc_pos_le_one hm hd1 hdeg hvar hη_pos hη_le).trans
        (mul_le_mul_of_nonneg_right hc'_geK0 (Real.rpow_nonneg hη_pos.le c))
    rcases lt_or_eq_of_le hε with hε_pos | rfl
    · by_cases hε_le1 : ε ≤ 1
      · exact hpos_bound ε hε_pos hε_le1
      · have hε_gt1 : 1 < ε := lt_of_not_ge hε_le1
        have : MeasureTheory.IsProbabilityMeasure (OMA.S_mo_467022.unifSphere (m + 1)) :=
          Mo467022Proof.unifSphere_isProbabilityMeasure hn
        have hprob_le1 : ((OMA.S_mo_467022.unifSphere (m + 1))
            {x | |OMA.S_mo_467022.evalS P x| ≤ ε}).toReal ≤ 1 := by
          have h1 : (OMA.S_mo_467022.unifSphere (m + 1))
              {x | |OMA.S_mo_467022.evalS P x| ≤ ε} ≤ 1 := by
            rw [← MeasureTheory.measure_univ (μ := OMA.S_mo_467022.unifSphere (m + 1))]
            exact MeasureTheory.measure_mono (Set.subset_univ _)
          have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
          simpa using h2
        have hrpow_ge1 : 1 ≤ ε ^ c := Real.one_le_rpow hε_gt1.le hc_pos.le
        nlinarith
    · rw [Real.zero_rpow hc_pos.ne', mul_zero]
      by_contra hlt
      set L : ℝ := ((OMA.S_mo_467022.unifSphere (m + 1))
        {x | |OMA.S_mo_467022.evalS P x| ≤ 0}).toReal
      have hL_pos : 0 < L := lt_of_not_ge hlt
      set η : ℝ := min 1 ((L / (2 * c')) ^ (10 * d))
      have hη_pos : 0 < η := lt_min zero_lt_one (pow_pos (div_pos hL_pos (by linarith)) _)
      have hη_le1 : η ≤ 1 := min_le_left _ _
      have hη_le2 : η ≤ (L / (2 * c')) ^ (10 * d) := min_le_right _ _
      have hmono : L ≤ ((OMA.S_mo_467022.unifSphere (m + 1))
          {x | |OMA.S_mo_467022.evalS P x| ≤ η}).toReal := by
        have : MeasureTheory.IsProbabilityMeasure (OMA.S_mo_467022.unifSphere (m + 1)) :=
          Mo467022Proof.unifSphere_isProbabilityMeasure hn
        refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_
        exact MeasureTheory.measure_mono fun x hx => le_trans hx hη_pos.le
      have hbd : L ≤ c' * η ^ c := hmono.trans (hpos_bound η hη_pos hη_le1)
      have hηc : η ^ c ≤ L / (2 * c') := by
        calc η ^ c ≤ ((L / (2 * c')) ^ (10 * d)) ^ c :=
              Real.rpow_le_rpow hη_pos.le hη_le2 hc_pos.le
          _ = L / (2 * c') := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
              have hexp : ((10 * d : ℕ) : ℝ) * c = 1 := by
                dsimp only [c]
                push_cast
                field_simp [hd_pos.ne']
              rw [hexp, Real.rpow_one]
      have hcontr : L ≤ L / 2 := by
        calc L ≤ c' * η ^ c := hbd
          _ ≤ c' * (L / (2 * c')) := mul_le_mul_of_nonneg_left hηc hc'_pos.le
          _ = L / 2 := by field_simp [hc'_pos.ne']
      linarith
