import OMAStatements.S_mo_391285
import Mathlib

open Filter MeasureTheory Set intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_391285.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Self-adjoint matrix spectral lower bound via orthonormal eigenbasis.
    intro m R hR κ
    let b := hR.eigenvectorBasis
    have hdiag : ∀ v : Fin m → ℝ,
        ∑ i : Fin m, ∑ j : Fin m, v i * R i j * v j =
          ∑ k : Fin m, hR.eigenvalues k * ((b.repr (WithLp.toLp 2 v)) k) ^ 2 := by
      intro v
      let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
      have hlhs : ∑ i : Fin m, ∑ j : Fin m, v i * R i j * v j =
          inner ℝ w (WithLp.toLp 2 (R.mulVec v)) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Matrix.mulVec, w]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hspec : WithLp.toLp 2 (R.mulVec v) =
          ∑ k : Fin m, (hR.eigenvalues k * b.repr w k) • b k := by
        have hw : w = ∑ k : Fin m, b.repr w k • b k := (b.sum_repr w).symm
        have hlin : WithLp.toLp 2 (R.mulVec (∑ k : Fin m, b.repr w k • (b k).ofLp)) =
            ∑ k : Fin m, b.repr w k • WithLp.toLp 2 (R.mulVec (b k).ofLp) := by
          simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
          ext i; simp [Finset.sum_apply]
        have heq_v : v = ∑ k : Fin m, b.repr w k • (b k).ofLp := by
          have := congrArg WithLp.ofLp hw
          simpa [w] using this
        rw [heq_v, hlin]
        refine Finset.sum_congr rfl fun k _ => ?_
        have heig := hR.mulVec_eigenvectorBasis k
        rw [heig]
        change (b.repr w k) • (hR.eigenvalues k • b k) = (hR.eigenvalues k * b.repr w k) • b k
        rw [smul_smul, mul_comm]
      rw [hlhs, hspec, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right]
      have hbk : inner ℝ w (b k) = b.repr w k := by
        rw [real_inner_comm]
        exact (b.repr_apply_apply w k).symm
      rw [hbk]; ring
    have hnorm : ∀ v : Fin m → ℝ,
        ∑ i : Fin m, (v i) ^ 2 = ∑ k : Fin m, ((b.repr (WithLp.toLp 2 v)) k) ^ 2 := by
      intro v
      let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
      have h1 : ‖w‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => by simp [w, Real.norm_eq_abs, sq_abs]
      have h2 : ‖b.repr w‖ ^ 2 = ‖w‖ ^ 2 := by rw [b.repr.norm_map]
      have h3 : ‖b.repr w‖ ^ 2 = ∑ k : Fin m, (b.repr w k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ => by simp [Real.norm_eq_abs, sq_abs]
      linarith
    constructor
    · intro hge v
      rw [hnorm v, hdiag v, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_right (hge k) (sq_nonneg _)
    · intro hray k
      let v : Fin m → ℝ := (b k).ofLp
      have hv := hray v
      have hrepr : ∀ j : Fin m, b.repr (WithLp.toLp 2 v) j = if j = k then 1 else 0 := by
        intro j
        rw [show WithLp.toLp 2 v = b k from rfl, b.repr_self, PiLp.single_apply]
      rw [hnorm v, hdiag v] at hv
      simp_rw [hrepr] at hv
      simpa [ite_pow] using hv
  · -- 2. Constant-curvature tensor and Ricci/scalar lower bounds.
    intro n hn κ
    dsimp only
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j k l
      by_cases h1 : i = k <;> by_cases h2 : j = l <;> by_cases h3 : i = l <;> by_cases h4 : j = k <;>
        simp [h1, h2, h3, h4, eq_comm] <;> ring
    · intro i j k l
      by_cases h1 : i = k <;> by_cases h2 : j = l <;> by_cases h3 : i = l <;> by_cases h4 : j = k <;>
        simp [h1, h2, h3, h4, eq_comm] <;> ring
    · intro j l
      by_cases hjl : j = l
      · subst hjl
        simp only [ite_true, mul_one]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        have hsq : ∑ i : Fin n, (if i = j then (1 : ℝ) else 0) * (if j = i then (1 : ℝ) else 0) = 1 := by
          have : ∀ i : Fin n, (if i = j then (1 : ℝ) else 0) * (if j = i then (1 : ℝ) else 0) =
              if i = j then (1 : ℝ) else 0 := fun i => by by_cases h : i = j <;> simp [h]
          simp_rw [this]; simp
        rw [hsq]; simp; ring
      · simp only [hjl, ite_false, mul_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hij : i = j <;> by_cases hil : i = l <;> simp [hjl, hij, hil]
    · have hric : ∀ j : Fin n, ∑ i : Fin n,
          κ * ((if i = i then (1 : ℝ) else 0) * (if j = j then (1 : ℝ) else 0) -
               (if i = j then (1 : ℝ) else 0) * (if j = i then (1 : ℝ) else 0)) =
          (n - 1 : ℝ) * κ := by
        intro j
        simp only [ite_true, mul_one]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        have hsq : ∑ i : Fin n, (if i = j then (1 : ℝ) else 0) * (if j = i then (1 : ℝ) else 0) = 1 := by
          have : ∀ i : Fin n, (if i = j then (1 : ℝ) else 0) * (if j = i then (1 : ℝ) else 0) =
              if i = j then (1 : ℝ) else 0 := fun i => by by_cases h : i = j <;> simp [h]
          simp_rw [this]; simp
        rw [hsq]; simp; ring
      rw [Finset.sum_congr rfl fun j _ => hric j]
      simp [Finset.sum_const]; ring
    · intro K hK
      have hric_lb : ∀ j : Fin n, (n - 1 : ℝ) * κ ≤ ∑ i ∈ Finset.univ.erase j, K i j := by
        intro j
        calc (n - 1 : ℝ) * κ
            = ∑ _i ∈ Finset.univ.erase j, κ := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                  Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          _ ≤ ∑ i ∈ Finset.univ.erase j, K i j :=
                Finset.sum_le_sum fun i hi => hK i j (Finset.ne_of_mem_erase hi)
      refine ⟨hric_lb, ?_⟩
      calc (n : ℝ) * ((n : ℝ) - 1) * κ
          = ∑ _j : Fin n, (n - 1 : ℝ) * κ := by simp; ring
        _ ≤ ∑ j : Fin n, ∑ i ∈ Finset.univ.erase j, K i j :=
              Finset.sum_le_sum fun j _ => hric_lb j
  · -- 3. Hessian Cauchy-Schwarz, Bochner 1-form bound, and Lichnerowicz scalar bound.
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    refine ⟨?_, ?_, ?_⟩
    · intro H
      have hcs : (H.trace) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, H i i ^ 2 := by
        have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (H i i - H j j) ^ 2 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
        have hexp : ∑ i : Fin n, ∑ j : Fin n, (H i i - H j j) ^ 2 =
            2 * (n : ℝ) * (∑ i : Fin n, H i i ^ 2) - 2 * (∑ i : Fin n, H i i) ^ 2 := by
          have h1 : ∀ i j : Fin n, (H i i - H j j) ^ 2 = H i i ^ 2 + H j j ^ 2 - 2 * (H i i * H j j) := fun i j => by ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
          rw [← Finset.mul_sum]; ring
        change (∑ i : Fin n, H i i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, H i i ^ 2
        linarith
      have hoff : ∑ i : Fin n, H i i ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, H i j ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (fun j _ => sq_nonneg (H i j)) (Finset.mem_univ i)
      refine ⟨(div_le_iff₀ hn_pos).mpr (by nlinarith), ?_⟩
      intro hH
      constructor
      · intro heq
        have hdiag_eq : ∑ i : Fin n, H i i ^ 2 = (H.trace) ^ 2 / (n : ℝ) := by
          have : (H.trace) ^ 2 / (n : ℝ) ≤ ∑ i : Fin n, H i i ^ 2 := (div_le_iff₀ hn_pos).mpr (by nlinarith)
          linarith
        have hoff_zero : ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, H i j ^ 2) = 0 := by
          have hsplit : ∑ i : Fin n, ∑ j : Fin n, H i j ^ 2 =
              (∑ i : Fin n, H i i ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, H i j ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
          linarith
        have hoff_entry : ∀ i j : Fin n, i ≠ j → H i j = 0 := by
          intro i j hij
          have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
            Finset.sum_nonneg fun l _ => sq_nonneg (H k l))).mp hoff_zero i (Finset.mem_univ i)
          have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (H i l))).mp
            hi0 j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
          exact eq_zero_of_pow_eq_zero hj0
        let c : ℝ := H.trace / (n : ℝ)
        have hvar_zero : ∑ i : Fin n, (H i i - c) ^ 2 = 0 := by
          have hexp : ∑ i : Fin n, (H i i - c) ^ 2 =
              (∑ i : Fin n, H i i ^ 2) - 2 * c * H.trace + (n : ℝ) * c ^ 2 := by
            have h1 : ∀ i : Fin n, (H i i - c) ^ 2 = H i i ^ 2 - 2 * c * H i i + c ^ 2 := fun i => by ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            simp [Matrix.trace, Matrix.diag]
          rw [hexp, hdiag_eq]
          dsimp [c]; field_simp [hn_pos.ne']; ring
        have hdiag_c : ∀ i : Fin n, H i i = c := by
          intro i
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (H k k - c))).mp
            hvar_zero i (Finset.mem_univ i)
          linarith [eq_zero_of_pow_eq_zero this]
        refine ⟨c, ?_⟩
        ext i j
        by_cases hij : i = j
        · subst hij; simp [hdiag_c i]
        · simp [hij, hoff_entry i j hij]
      · rintro ⟨c, rfl⟩
        simp [Matrix.trace, Matrix.diag, Matrix.one_apply, ite_pow]
        field_simp [hn_pos.ne']
    · intro κ E_rough E_ric lam norm_sq _ hEr hRic heq hns
      nlinarith
    · intro κ I_hess I_ric I_grad lam I_f _ hlam hIf hgrad hhess hric heq
      have h1 : lam ^ 2 * I_f / (n : ℝ) + (n - 1 : ℝ) * κ * (lam * I_f) ≤ lam ^ 2 * I_f := by
        rw [hgrad] at hric heq; linarith
      have h2 : (lam ^ 2 / (n : ℝ) + (n - 1 : ℝ) * κ * lam) ≤ lam ^ 2 :=
        le_of_mul_le_mul_right (by linarith [show (lam ^ 2 / (n : ℝ)) * I_f = lam ^ 2 * I_f / (n : ℝ) by ring]) hIf
      have h3 : (n - 1 : ℝ) * κ * lam ≤ lam ^ 2 * ((n - 1 : ℝ) / (n : ℝ)) := by
        have : lam ^ 2 - lam ^ 2 / (n : ℝ) = lam ^ 2 * ((n - 1 : ℝ) / (n : ℝ)) := by
          field_simp [hn_pos.ne']
        linarith
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h4 : κ * lam ≤ lam ^ 2 / (n : ℝ) :=
        le_of_mul_le_mul_left (by linarith [show (n - 1 : ℝ) * (lam ^ 2 / (n : ℝ)) = lam ^ 2 * ((n - 1 : ℝ) / (n : ℝ)) by ring]) hn1_pos
      have h5 : κ ≤ lam / (n : ℝ) := by
        have hmul : lam * κ ≤ lam * (lam / (n : ℝ)) := by
          calc lam * κ = κ * lam := mul_comm _ _
            _ ≤ lam ^ 2 / (n : ℝ) := h4
            _ = lam * (lam / (n : ℝ)) := by ring
        exact le_of_mul_le_mul_left hmul hlam
      exact (le_div_iff₀ hn_pos).mp h5 |>.trans_eq' (mul_comm _ _)
  · -- 4. Sharp round 2-sphere S^2(a) eigenvalues and integration by parts.
    intro a ha
    dsimp only
    have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro φ _
      simp [deriv_const]
    · intro φ hφ
      have hsin_ne : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
      have h1 : deriv Real.cos = fun θ => -Real.sin θ := funext fun θ => (Real.hasDerivAt_cos θ).deriv
      rw [h1]
      have hd : HasDerivAt (fun θ => Real.sin θ * -Real.sin θ)
          (Real.cos φ * -Real.sin φ + Real.sin φ * -Real.cos φ) φ :=
        (Real.hasDerivAt_sin φ).mul ((Real.hasDerivAt_sin φ).neg)
      rw [hd.deriv]
      field_simp [ha2_ne, hsin_ne]; ring
    · intro φ hφ
      have hsin_ne : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
      have h1 : deriv (fun θ => 3 * (Real.cos θ) ^ 2 - 1) =
          fun θ => -6 * Real.cos θ * Real.sin θ := funext fun θ =>
        ((((Real.hasDerivAt_cos θ).pow 2).const_mul 3).sub_const 1).congr_deriv (by ring) |>.deriv
      rw [h1]
      have hprod : (fun θ => Real.sin θ * (-6 * Real.cos θ * Real.sin θ)) =
          fun θ => -6 * Real.cos θ * (Real.sin θ) ^ 2 := by ext θ; ring
      rw [hprod]
      have hd : HasDerivAt (fun θ => -6 * Real.cos θ * (Real.sin θ) ^ 2)
          ((6 * Real.sin φ) * (Real.sin φ) ^ 2 +
            (-6 * Real.cos φ) * (2 * Real.sin φ * Real.cos φ)) φ :=
        (((Real.hasDerivAt_cos φ).const_mul (-6)).congr_deriv (by ring)).mul
          (((Real.hasDerivAt_sin φ).pow 2).congr_deriv (by simp [pow_one]))
      rw [hd.deriv]
      have hpyth : (Real.sin φ) ^ 2 = 1 - (Real.cos φ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq φ]
      field_simp [ha2_ne, hsin_ne]
      rw [hpyth]; ring
    · intro f hf
      have hf'_C1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
      have hf_cont : Continuous f := hf.continuous
      have hdf_cont : Continuous (deriv f) := hf'_C1.continuous
      have hd2f_cont : Continuous (deriv (deriv f)) := hf'_C1.continuous_deriv le_rfl
      have hG_d : ∀ φ : ℝ, HasDerivAt (fun θ => Real.sin θ * deriv f θ)
          (Real.cos φ * deriv f φ + Real.sin φ * deriv (deriv f) φ) φ := fun φ =>
        (Real.hasDerivAt_sin φ).mul (hf'_C1.differentiable one_ne_zero φ).hasDerivAt
      have hcongr : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc 0 Real.pi →
          -(1 / (a ^ 2 * Real.sin φ)) * deriv (fun θ => Real.sin θ * deriv f θ) φ *
            f φ * Real.sin φ =
          -(1 / a ^ 2) * (deriv (fun θ => Real.sin θ * deriv f θ) φ * f φ) := by
        have hne_pi : ∀ᵐ φ ∂volume, φ ≠ Real.pi := by rw [ae_iff]; simp
        filter_upwards [hne_pi] with φ hφne hφ
        rw [Set.uIoc_of_le Real.pi_pos.le] at hφ
        have hs : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_of_le_of_ne hφ.2 hφne)).ne'
        field_simp [ha2_ne, hs]
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul]
      have hprod_d : ∀ φ : ℝ, HasDerivAt (fun θ => (Real.sin θ * deriv f θ) * f θ)
          (deriv (fun θ => Real.sin θ * deriv f θ) φ * f φ +
            (deriv f φ) ^ 2 * Real.sin φ) φ := fun φ => by
        have := (hG_d φ).mul (hf.differentiable (by norm_num) φ).hasDerivAt
        refine this.congr_deriv ?_
        rw [(hG_d φ).deriv]; ring
      have hcG : Continuous (fun φ => deriv (fun θ => Real.sin θ * deriv f θ) φ) := by
        have heq : deriv (fun θ => Real.sin θ * deriv f θ) =
            fun φ => Real.cos φ * deriv f φ + Real.sin φ * deriv (deriv f) φ :=
          funext fun φ => (hG_d φ).deriv
        rw [heq]
        exact (Real.continuous_cos.mul hdf_cont).add (Real.continuous_sin.mul hd2f_cont)
      have hc1 : Continuous (fun φ => deriv (fun θ => Real.sin θ * deriv f θ) φ * f φ) :=
        hcG.mul hf_cont
      have hc2 : Continuous (fun φ => (deriv f φ) ^ 2 * Real.sin φ) :=
        (hdf_cont.pow 2).mul Real.continuous_sin
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun φ _ => hprod_d φ) ((hc1.add hc2).intervalIntegrable 0 Real.pi)
      have hbd : (Real.sin Real.pi * deriv f Real.pi) * f Real.pi -
          (Real.sin 0 * deriv f 0) * f 0 = 0 := by simp [Real.sin_pi]
      rw [hbd] at hftc
      have hsplit := intervalIntegral.integral_add (μ := volume)
        (hc1.intervalIntegrable 0 Real.pi) (hc2.intervalIntegrable 0 Real.pi)
      have hneg : (∫ x in (0 : ℝ)..Real.pi, deriv (fun θ => Real.sin θ * deriv f θ) x * f x) =
          -(∫ x in (0 : ℝ)..Real.pi, (deriv f x) ^ 2 * Real.sin x) := by linarith
      rw [hneg]; ring
    · intro f hf
      have hibp : (∫ φ in (0 : ℝ)..Real.pi,
            -(1 / (a ^ 2 * Real.sin φ)) * deriv (fun θ => Real.sin θ * deriv f θ) φ *
              f φ * Real.sin φ) =
          (1 / a ^ 2) * ∫ φ in (0 : ℝ)..Real.pi, (deriv f φ) ^ 2 * Real.sin φ := by
        have hf'_C1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
        have hG_d : ∀ φ : ℝ, HasDerivAt (fun θ => Real.sin θ * deriv f θ)
            (Real.cos φ * deriv f φ + Real.sin φ * deriv (deriv f) φ) φ := fun φ =>
          (Real.hasDerivAt_sin φ).mul (hf'_C1.differentiable one_ne_zero φ).hasDerivAt
        have hcongr : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc 0 Real.pi →
            -(1 / (a ^ 2 * Real.sin φ)) * deriv (fun θ => Real.sin θ * deriv f θ) φ *
              f φ * Real.sin φ =
            -(1 / a ^ 2) * (deriv (fun θ => Real.sin θ * deriv f θ) φ * f φ) := by
          have hne_pi : ∀ᵐ φ ∂volume, φ ≠ Real.pi := by rw [ae_iff]; simp
          filter_upwards [hne_pi] with φ hφne hφ
          rw [Set.uIoc_of_le Real.pi_pos.le] at hφ
          have hs : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ.1 (lt_of_le_of_ne hφ.2 hφne)).ne'
          field_simp [ha2_ne, hs]
        rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul]
        have hprod_d : ∀ φ : ℝ, HasDerivAt (fun θ => (Real.sin θ * deriv f θ) * f θ)
            (deriv (fun θ => Real.sin θ * deriv f θ) φ * f φ +
              (deriv f φ) ^ 2 * Real.sin φ) φ := fun φ => by
          have := (hG_d φ).mul (hf.differentiable (by norm_num) φ).hasDerivAt
          refine this.congr_deriv ?_
          rw [(hG_d φ).deriv]; ring
        have hcG : Continuous (fun φ => deriv (fun θ => Real.sin θ * deriv f θ) φ) := by
          have heq : deriv (fun θ => Real.sin θ * deriv f θ) =
              fun φ => Real.cos φ * deriv f φ + Real.sin φ * deriv (deriv f) φ :=
            funext fun φ => (hG_d φ).deriv
          rw [heq]
          exact (Real.continuous_cos.mul hf'_C1.continuous).add
            (Real.continuous_sin.mul (hf'_C1.continuous_deriv le_rfl))
        have hc1 : IntervalIntegrable (fun φ => deriv (fun θ => Real.sin θ * deriv f θ) φ * f φ) volume 0 Real.pi :=
          (hcG.mul hf.continuous).intervalIntegrable 0 Real.pi
        have hc2 : IntervalIntegrable (fun φ => (deriv f φ) ^ 2 * Real.sin φ) volume 0 Real.pi :=
          ((hf'_C1.continuous.pow 2).mul Real.continuous_sin).intervalIntegrable 0 Real.pi
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun φ _ => hprod_d φ) ((hcG.mul hf.continuous).add ((hf'_C1.continuous.pow 2).mul Real.continuous_sin) |>.intervalIntegrable 0 Real.pi)
        have hbd : (Real.sin Real.pi * deriv f Real.pi) * f Real.pi -
            (Real.sin 0 * deriv f 0) * f 0 = 0 := by simp [Real.sin_pi]
        rw [hbd] at hftc
        have hsplit := intervalIntegral.integral_add (μ := volume) hc1 hc2
        have hneg : (∫ x in (0 : ℝ)..Real.pi, deriv (fun θ => Real.sin θ * deriv f θ) x * f x) =
            -(∫ x in (0 : ℝ)..Real.pi, (deriv f x) ^ 2 * Real.sin x) := by linarith
        rw [hneg]; ring
      rw [hibp]
      refine mul_nonneg (by positivity) ?_
      exact intervalIntegral.integral_nonneg Real.pi_pos.le fun φ hφ =>
        mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)
