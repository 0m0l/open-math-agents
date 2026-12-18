import OMAStatements.S_mo_378122

namespace OMA_mo_378122

open OMA.S_mo_378122

/-! ### Part 1: Special symmetric Frobenius implies semisimple -/

private lemma isSemisimpleRing_of_isSSF {k A : Type} [Field k] [Ring A] [Algebra k A]
    (h : IsSpecialSymmetricFrobenius k A) : IsSemisimpleRing A := by
  obtain ⟨ε, _, hε_symm, n, e, f, hdual, β, hβ, hmul⟩ := h
  have hcas : ∑ i : Fin n, e i * f i = β • (1 : A) := by
    have h1 := hmul 1
    simp only [comul, one_mul, map_sum, LinearMap.mul'_apply] at h1
    exact h1
  have hrepr_eq : ∀ (a : A) (i j : Fin n), f.repr (f i * a) j = e.repr (a * e j) i := by
    intro a i j
    have hL : ε (e j * (f i * a)) = f.repr (f i * a) j := by
      have hfrep := (f.sum_repr (f i * a)).symm
      conv_lhs => rw [hfrep]
      simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_sum, map_smul, smul_eq_mul, hdual]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h0; exact (h0 (Finset.mem_univ j)).elim
    have hR : ε ((a * e j) * f i) = e.repr (a * e j) i := by
      have herep := (e.sum_repr (a * e j)).symm
      conv_lhs => rw [herep]
      simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul, hdual]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [hli]
      · intro h0; exact (h0 (Finset.mem_univ i)).elim
    rw [← hL, ← hR, ← mul_assoc, hε_symm (e j * f i) a, mul_assoc]
  rw [IsSemisimpleRing, isSemisimpleModule_iff]
  refine ⟨fun I => ?_⟩
  obtain ⟨J, hJ⟩ := Submodule.exists_isCompl (I.restrictScalars k)
  let π : A →ₗ[k] A := (I.restrictScalars k).subtype.comp ((I.restrictScalars k).projectionOnto J hJ)
  have hπ_mem : ∀ x : A, π x ∈ I := fun x => ((I.restrictScalars k).projectionOnto J hJ x).2
  have hπ_id : ∀ x ∈ I, π x = x := fun x hx =>
    congr_arg Subtype.val (Submodule.projectionOnto_apply_left hJ ⟨x, hx⟩)
  let π' : A →ₗ[A] A :=
    { toFun := fun x => β⁻¹ • ∑ i : Fin n, e i * π (f i * x)
      map_add' := fun x y => by
        simp only [mul_add, map_add, Finset.sum_add_distrib, smul_add]
      map_smul' := fun a x => by
        simp only [smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ i : Fin n, e i * π (f i * (a * x)) =
            a * ∑ j : Fin n, e j * π (f j * x) := by
          calc ∑ i : Fin n, e i * π (f i * (a * x))
              = ∑ i : Fin n, e i * π ((f i * a) * x) := by
                refine Finset.sum_congr rfl (fun i _ => by rw [mul_assoc])
            _ = ∑ i : Fin n, e i * π ((∑ j : Fin n, f.repr (f i * a) j • f j) * x) := by
                refine Finset.sum_congr rfl (fun i _ => by rw [f.sum_repr])
            _ = ∑ i : Fin n, ∑ j : Fin n, f.repr (f i * a) j • (e i * π (f j * x)) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul,
                  Finset.mul_sum, Algebra.mul_smul_comm]
            _ = ∑ j : Fin n, ∑ i : Fin n, e.repr (a * e j) i • (e i * π (f j * x)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
                rw [hrepr_eq a i j]
            _ = ∑ j : Fin n, (∑ i : Fin n, e.repr (a * e j) i • e i) * π (f j * x) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                simp only [Finset.sum_mul, Algebra.smul_mul_assoc]
            _ = ∑ j : Fin n, (a * e j) * π (f j * x) := by
                refine Finset.sum_congr rfl (fun j _ => by rw [e.sum_repr])
            _ = a * ∑ j : Fin n, e j * π (f j * x) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => by rw [mul_assoc])
        rw [hsum, Algebra.mul_smul_comm] }
  have hπ'_mem : ∀ x : A, π' x ∈ I := by
    intro x
    change β⁻¹ • ∑ i : Fin n, e i * π (f i * x) ∈ I
    rw [Algebra.smul_def]
    refine I.smul_mem _ (I.sum_mem (fun i _ => I.smul_mem (e i) (hπ_mem (f i * x))))
  have hπ'_id : ∀ x ∈ I, π' x = x := by
    intro x hx
    change β⁻¹ • ∑ i : Fin n, e i * π (f i * x) = x
    have hterms : ∀ i : Fin n, e i * π (f i * x) = (e i * f i) * x := fun i => by
      rw [hπ_id (f i * x) (I.smul_mem (f i) hx), mul_assoc]
    simp_rw [hterms, ← Finset.sum_mul, hcas, Algebra.smul_mul_assoc, one_mul,
      inv_smul_smul₀ hβ]
  refine ⟨LinearMap.ker π', ?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x ⟨hxI, hxK⟩
    have hxK' : π' x = 0 := LinearMap.mem_ker.mp hxK
    rw [← hπ'_id x hxI, hxK']
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    have hx : x = π' x + (x - π' x) := by abel
    rw [hx]
    refine Submodule.add_mem_sup (hπ'_mem x) ?_
    rw [LinearMap.mem_ker, map_sub, hπ'_id (π' x) (hπ'_mem x), sub_self]

/-! ### Part 2: Frobenius's theorem for finite-dimensional real division algebras -/

private lemma exists_sq_neg_of_real_divisionRing {D : Type} [DivisionRing D] [Algebra ℝ D]
    [FiniteDimensional ℝ D] (x : D) :
    ∃ t r : ℝ, r ≤ 0 ∧ (x - t • (1 : D)) ^ 2 = r • (1 : D) := by
  have hint : IsIntegral ℝ x := Algebra.IsIntegral.isIntegral x
  let p : Polynomial ℝ := minpoly ℝ x
  have hp_irred : Irreducible p := minpoly.irreducible hint
  have hp_monic : p.Monic := minpoly.monic hint
  have hp_deg : 0 < p.natDegree := minpoly.natDegree_pos hint
  have hpc_deg : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hp_deg)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℝ ℂ)) hpc_deg
  have hzeval : Polynomial.aeval z p = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  by_cases him : z.im = 0
  · have hz_eq : z = algebraMap ℝ ℂ z.re := by
      apply Complex.ext <;> simp [him]
    have hpeval_re : p.eval z.re = 0 := by
      have h1 : (algebraMap ℝ ℂ) (p.eval z.re) = 0 := by
        rw [← Polynomial.eval₂_at_apply, ← Polynomial.aeval_def, ← hz_eq]
        exact hzeval
      exact (algebraMap ℝ ℂ).injective (by simpa using h1)
    let q : Polynomial ℝ := Polynomial.X - Polynomial.C z.re
    have hqdvd : q ∣ p := Polynomial.dvd_iff_isRoot.mpr hpeval_re
    have hq_monic : q.Monic := Polynomial.monic_X_sub_C z.re
    have hq_nu : ¬ IsUnit q := by
      intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp [q] at h0
    have hpeq : p = q := by
      obtain ⟨c, hc⟩ := hqdvd
      have hcu : IsUnit c := (hp_irred.isUnit_or_isUnit hc).resolve_left hq_nu
      have hcd : c.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcu
      have hc_eq : c = Polynomial.C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hcd
      have hlc : c.coeff 0 = 1 := by
        have h1 : p.leadingCoeff = 1 := hp_monic.leadingCoeff
        rw [hc, Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul, hc_eq,
          Polynomial.leadingCoeff_C] at h1
        exact h1
      rw [hc, hc_eq, hlc, map_one, mul_one]
    have hx_eq : x - z.re • (1 : D) = 0 := by
      have h0 := minpoly.aeval ℝ x
      change Polynomial.aeval x p = 0 at h0
      rw [hpeq] at h0
      simpa [q, Algebra.smul_def] using h0
    exact ⟨z.re, 0, le_refl 0, by rw [hx_eq]; simp⟩
  · let q : Polynomial ℝ := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
    have hq_monic : q.Monic := by
      have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2).Monic :=
        (Polynomial.monic_X_sub_C z.re).pow 2
      have hdeg_lt : (Polynomial.C (z.im ^ 2)).degree < ((Polynomial.X - Polynomial.C z.re) ^ 2).degree := by
        have hd2 : ((Polynomial.X - Polynomial.C z.re) ^ 2).natDegree = 2 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
        rw [Polynomial.degree_eq_natDegree h1.ne_zero, hd2]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      exact h1.add_of_left hdeg_lt
    have hq_deg : q.natDegree = 2 := by
      have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2).Monic :=
        (Polynomial.monic_X_sub_C z.re).pow 2
      have hd2 : ((Polynomial.X - Polynomial.C z.re) ^ 2).natDegree = 2 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
      have hdeg_lt : (Polynomial.C (z.im ^ 2)).natDegree < ((Polynomial.X - Polynomial.C z.re) ^ 2).natDegree := by
        rw [hd2, Polynomial.natDegree_C]; omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt, hd2]
    have hq_eval_z : Polynomial.aeval z q = 0 := by
      simp only [q, map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Complex.coe_algebraMap]
      apply Complex.ext <;> simp [sq]
    have hqdvd : q ∣ p := by
      let r : Polynomial ℝ := p %ₘ q
      have hr_eval : Polynomial.aeval z r = 0 := by
        have hdiv := Polynomial.modByMonic_add_div p q
        have h1 := congr_arg (Polynomial.aeval z) hdiv
        simp only [map_add, map_mul, hq_eval_z, zero_mul, add_zero, hzeval] at h1
        exact h1
      have hr_zero : r = 0 := by
        by_contra hr0
        have hr_deg : r.natDegree < 2 := by
          have h1 := Polynomial.degree_modByMonic_lt p hq_monic
          rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hq_monic.ne_zero,
            hq_deg] at h1
          exact_mod_cast h1
        have hr_eq : r = Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · simp
          · have hgt : r.natDegree < k + 2 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        rw [hr_eq] at hr_eval
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Complex.coe_algebraMap] at hr_eval
        have him0 := congr_arg Complex.im hr_eval
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.zero_im] at him0
        have hc1 : r.coeff 1 = 0 := (mul_eq_zero.mp him0).resolve_right him
        have hre0 := congr_arg Complex.re hr_eval
        simp only [hc1, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_re,
          Complex.zero_re] at hre0
        exact hr0 (by rw [hr_eq, hc1, hre0]; simp)
      refine ⟨p /ₘ q, ?_⟩
      have hdiv := Polynomial.modByMonic_add_div p q
      change r + q * (p /ₘ q) = p at hdiv
      rw [hr_zero, zero_add] at hdiv
      exact hdiv.symm
    have hq_nu : ¬ IsUnit q := by
      intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    have hpeq : p = q := by
      obtain ⟨c, hc⟩ := hqdvd
      have hcu : IsUnit c := (hp_irred.isUnit_or_isUnit hc).resolve_left hq_nu
      have hcd : c.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcu
      have hc_eq : c = Polynomial.C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hcd
      have hlc : c.coeff 0 = 1 := by
        have h1 : p.leadingCoeff = 1 := hp_monic.leadingCoeff
        rw [hc, Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul, hc_eq,
          Polynomial.leadingCoeff_C] at h1
        exact h1
      rw [hc, hc_eq, hlc, map_one, mul_one]
    have h0 := minpoly.aeval ℝ x
    change Polynomial.aeval x p = 0 at h0
    rw [hpeq] at h0
    simp only [q, map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have hsq : (x - z.re • (1 : D)) ^ 2 = (-(z.im ^ 2)) • (1 : D) := by
      have h1 : (x - z.re • (1 : D)) ^ 2 + (z.im ^ 2) • (1 : D) = 0 := by
        simpa [Algebra.smul_def] using h0
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h1
    exact ⟨z.re, -(z.im ^ 2), by nlinarith, hsq⟩

private lemma frobenius_real_divisionRing (D : Type) [DivisionRing D] [Algebra ℝ D]
    [FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] Quaternion ℝ) := by
  let isPure : D → Prop := fun x => ∃ r : ℝ, r ≤ 0 ∧ x ^ 2 = r • (1 : D)
  have h1_inj : ∀ a b : ℝ, a • (1 : D) = b • (1 : D) → a = b := by
    intro a b h
    have h0 : (a - b) • (1 : D) = 0 := by rw [sub_smul, h, sub_self]
    have h1 : a - b = 0 := (smul_eq_zero.mp h0).resolve_right one_ne_zero
    linarith
  have hpure_smul : ∀ (a : ℝ) (x : D), isPure x → isPure (a • x) := by
    rintro a x ⟨r, hr, hx⟩
    refine ⟨a ^ 2 * r, by nlinarith [sq_nonneg a], ?_⟩
    rw [sq, smul_mul_smul_comm, ← sq (a := x), hx, smul_smul, ← sq]
  have hpure_zero : isPure (0 : D) := ⟨0, le_refl 0, by simp⟩
  have hpure_inter_one : ∀ (a : ℝ), isPure (a • (1 : D)) → a = 0 := by
    rintro a ⟨r, hr, ha⟩
    have h1 : (a * a) • (1 : D) = r • (1 : D) := by
      rw [sq, smul_mul_smul_comm, mul_one] at ha
      exact ha
    have h2 : a * a = r := h1_inj _ _ h1
    nlinarith [sq_nonneg a]
  have hpure_add : ∀ x y : D, isPure x → isPure y → isPure (x + y) := by
    intro x y hx hy
    by_cases hx0 : x = 0
    · simpa [hx0] using hy
    by_cases hy0 : y = 0
    · simpa [hy0] using hx
    by_cases hdep : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ Submodule.span ℝ ({(1 : D)} : Set D)
    · rcases hdep with ⟨a, b, hab, hmem⟩
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      by_cases ha : a = 0
      · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
        rw [ha, zero_smul, zero_add] at hc
        have hy1 : y = (b⁻¹ * c) • (1 : D) := by
          rw [mul_smul, hc, inv_smul_smul₀ hb]
        have h0 := hpure_inter_one (b⁻¹ * c) (hy1 ▸ hy)
        exact (hy0 (by rw [hy1, h0, zero_smul])).elim
      · by_cases hb : b = 0
        · rw [hb, zero_smul, add_zero] at hc
          have hx1 : x = (a⁻¹ * c) • (1 : D) := by
            rw [mul_smul, hc, inv_smul_smul₀ ha]
          have h0 := hpure_inter_one (a⁻¹ * c) (hx1 ▸ hx)
          exact (hx0 (by rw [hx1, h0, zero_smul])).elim
        · -- x = -(b/a) y + (c/a) 1
          have hxe : x = (c / a) • (1 : D) + (-(b / a)) • y := by
            have h1 : a • x = c • (1 : D) - b • y := eq_sub_of_add_eq hc.symm
            have h2 := congr_arg (fun z : D => a⁻¹ • z) h1
            simp only [inv_smul_smul₀ ha, smul_sub, smul_smul] at h2
            rw [h2, sub_eq_add_neg, ← neg_smul]
            congr 2 <;> ring
          rcases hx with ⟨rx, hrx, hxsq⟩
          rcases hy with ⟨ry, hry, hysq⟩
          have h1 : rx • (1 : D) = ((c / a) ^ 2 + (-(b / a)) ^ 2 * ry) • (1 : D) +
              (2 * (c / a) * (-(b / a))) • y := by
            have hcalc : ((c / a) • (1 : D) + (-(b / a)) • y) ^ 2 =
                ((c / a) ^ 2 + (-(b / a)) ^ 2 * ry) • (1 : D) +
                (2 * (c / a) * (-(b / a))) • y := by
              rw [sq, add_mul, mul_add, mul_add]
              have h11 : ((c / a) • (1 : D)) * ((c / a) • (1 : D)) = ((c / a) ^ 2) • (1 : D) := by
                rw [smul_mul_smul_comm, one_mul, sq]
              have h22 : ((-(b / a)) • y) * ((-(b / a)) • y) = ((-(b / a)) ^ 2 * ry) • (1 : D) := by
                rw [smul_mul_smul_comm, ← sq (a := y), hysq, smul_smul, ← sq]
              have h12 : ((c / a) • (1 : D)) * ((-(b / a)) • y) = ((c / a) * -(b / a)) • y := by
                rw [smul_mul_smul_comm, one_mul]
              have h21 : ((-(b / a)) • y) * ((c / a) • (1 : D)) = (-(b / a) * (c / a)) • y := by
                rw [smul_mul_smul_comm, mul_one]
              rw [h11, h22, h12, h21]
              have hmid : ((c / a) * -(b / a)) • y + (-(b / a) * (c / a)) • y =
                  (2 * (c / a) * -(b / a)) • y := by
                rw [← add_smul]; congr 1; ring
              rw [add_smul]
              calc ((c / a) ^ 2) • (1 : D) + ((c / a) * -(b / a)) • y +
                    ((-(b / a) * (c / a)) • y + ((-(b / a)) ^ 2 * ry) • (1 : D))
                  = ((c / a) ^ 2) • (1 : D) + ((-(b / a)) ^ 2 * ry) • (1 : D) +
                    (((c / a) * -(b / a)) • y + (-(b / a) * (c / a)) • y) := by abel
                _ = ((c / a) ^ 2) • (1 : D) + ((-(b / a)) ^ 2 * ry) • (1 : D) +
                    (2 * (c / a) * -(b / a)) • y := by rw [hmid]
            rw [← hxsq, hxe, hcalc]
          have hc0 : c = 0 := by
            by_contra hc_ne
            have hcoeff : 2 * (c / a) * (-(b / a)) ≠ 0 := by
              have hca : c / a ≠ 0 := div_ne_zero hc_ne ha
              have hba : b / a ≠ 0 := div_ne_zero hb ha
              exact mul_ne_zero (mul_ne_zero two_ne_zero hca) (neg_ne_zero.mpr hba)
            have hy_one : y = ((2 * (c / a) * (-(b / a)))⁻¹ *
                (rx - ((c / a) ^ 2 + (-(b / a)) ^ 2 * ry))) • (1 : D) := by
              have h2 : (2 * (c / a) * (-(b / a))) • y =
                  (rx - ((c / a) ^ 2 + (-(b / a)) ^ 2 * ry)) • (1 : D) := by
                rw [sub_smul]
                exact (eq_sub_of_add_eq' h1.symm)
              rw [mul_smul, ← h2, inv_smul_smul₀ hcoeff]
            have hyp : isPure (((2 * (c / a) * (-(b / a)))⁻¹ *
                (rx - ((c / a) ^ 2 + (-(b / a)) ^ 2 * ry))) • (1 : D)) := by
              rw [← hy_one]; exact ⟨ry, hry, hysq⟩
            have h0 := hpure_inter_one _ hyp
            exact hy0 (by rw [hy_one, h0, zero_smul])
          have hxy : x + y = (1 - b / a) • y := by
            rw [hxe, hc0, zero_div, zero_smul, zero_add, sub_smul, one_smul, neg_smul]
            abel
          rw [hxy]
          exact hpure_smul _ y ⟨ry, hry, hysq⟩
    · -- 1, x, y are ℝ-linearly independent
      obtain ⟨t1, r1, hr1, h1sq⟩ := exists_sq_neg_of_real_divisionRing (x + y)
      obtain ⟨t2, r2, hr2, h2sq⟩ := exists_sq_neg_of_real_divisionRing (x - y)
      rcases hx with ⟨rx, _, hxsq⟩
      rcases hy with ⟨ry, _, hysq⟩
      have hadd_sq : ∀ (w : D) (t r : ℝ), (w - t • (1 : D)) ^ 2 = r • (1 : D) →
          w ^ 2 = (2 * t) • w + (r - t ^ 2) • (1 : D) := by
        intro w t r hw
        have h := hw
        rw [sq, sub_mul, mul_sub, mul_sub] at h
        have htsq : (t • (1 : D)) * (t • (1 : D)) = (t ^ 2) • (1 : D) := by
          rw [smul_mul_smul_comm, one_mul, sq]
        have hwt : w * (t • (1 : D)) = t • w := by rw [mul_smul_comm, mul_one]
        have htw : (t • (1 : D)) * w = t • w := by rw [smul_mul_assoc, one_mul]
        rw [htsq, hwt, htw, ← sq] at h
        have h2t : t • w + t • w = (2 * t) • w := by rw [← add_smul]; congr 1; ring
        have h2 : w ^ 2 - (2 * t) • w + (t ^ 2) • (1 : D) = r • (1 : D) := by
          rw [← h2t]
          calc w ^ 2 - (t • w + t • w) + (t ^ 2) • (1 : D)
              = w ^ 2 - t • w - (t • w - (t ^ 2) • (1 : D)) := by abel
            _ = r • (1 : D) := h
        have h3 : w ^ 2 - (2 * t) • w = r • (1 : D) - (t ^ 2) • (1 : D) :=
          eq_sub_of_add_eq h2
        rw [← sub_smul] at h3
        exact eq_add_of_sub_eq' h3
      have hadd1 : (x + y) ^ 2 = (2 * t1) • (x + y) + (r1 - t1 ^ 2) • (1 : D) :=
        hadd_sq (x + y) t1 r1 h1sq
      have hadd2 : (x - y) ^ 2 = (2 * t2) • (x - y) + (r2 - t2 ^ 2) • (1 : D) :=
        hadd_sq (x - y) t2 r2 h2sq
      have hsum_sq : (x + y) ^ 2 + (x - y) ^ 2 = (2 * rx + 2 * ry) • (1 : D) := by
        have h1 : (x + y) ^ 2 + (x - y) ^ 2 = (2 : ℝ) • x ^ 2 + (2 : ℝ) • y ^ 2 := by
          simp only [sq, add_mul, mul_add, sub_mul, mul_sub, two_smul]
          abel
        rw [h1, hxsq, hysq, smul_smul, smul_smul, ← add_smul]
      have hcomb : (2 * t1 + 2 * t2) • x + (2 * t1 - 2 * t2) • y =
          (2 * rx + 2 * ry - (r1 - t1 ^ 2) - (r2 - t2 ^ 2)) • (1 : D) := by
        have h1 : (2 * t1) • (x + y) + (2 * t2) • (x - y) +
            ((r1 - t1 ^ 2) + (r2 - t2 ^ 2)) • (1 : D) = (2 * rx + 2 * ry) • (1 : D) := by
          rw [add_smul, ← hsum_sq, hadd1, hadd2]
          abel
        have h2 : (2 * t1 + 2 * t2) • x + (2 * t1 - 2 * t2) • y =
            (2 * t1) • (x + y) + (2 * t2) • (x - y) := by
          rw [add_smul, sub_smul, smul_add, smul_sub]
          abel
        rw [h2]
        have h3 := eq_sub_of_add_eq h1
        rw [← sub_smul] at h3
        refine h3.trans ?_
        congr 1; ring
      have ht_zero : 2 * t1 + 2 * t2 = 0 ∧ 2 * t1 - 2 * t2 = 0 := by
        by_contra hne
        have hor : 2 * t1 + 2 * t2 ≠ 0 ∨ 2 * t1 - 2 * t2 ≠ 0 := by
          by_cases h1 : 2 * t1 + 2 * t2 = 0
          · exact Or.inr (fun h2 => hne ⟨h1, h2⟩)
          · exact Or.inl h1
        exact hdep ⟨2 * t1 + 2 * t2, 2 * t1 - 2 * t2, hor,
          Submodule.mem_span_singleton.mpr ⟨_, hcomb.symm⟩⟩
      have ht1 : t1 = 0 := by linarith
      rw [ht1, zero_smul, sub_zero] at h1sq
      exact ⟨r1, hr1, h1sq⟩
  let V : Submodule ℝ D :=
    { carrier := {x | isPure x}
      add_mem' := fun hx hy => hpure_add _ _ hx hy
      zero_mem' := hpure_zero
      smul_mem' := fun a _ hx => hpure_smul a _ hx }
  -- Extract the scalar r(v) ≤ 0 with v^2 = r(v) • 1 for v ∈ V
  have hV_sq : ∀ v : V, ∃ r : ℝ, r ≤ 0 ∧ v.1 ^ 2 = r • (1 : D) := fun v => v.2
  choose rV hrV_le hrV_eq using hV_sq
  have hrV_unique : ∀ (v : V) (r : ℝ), v.1 ^ 2 = r • (1 : D) → r = rV v := fun v r hr =>
    h1_inj r (rV v) (hr.symm.trans (hrV_eq v))
  let B : V → V → ℝ := fun u v => -((rV (u + v) - rV u - rV v) / 2)
  have hB_anticomm : ∀ u v : V, u.1 * v.1 + v.1 * u.1 = (-2 * B u v) • (1 : D) := by
    intro u v
    have h1 : u.1 * v.1 + v.1 * u.1 = (u + v).1 ^ 2 - u.1 ^ 2 - v.1 ^ 2 := by
      change u.1 * v.1 + v.1 * u.1 = (u.1 + v.1) ^ 2 - u.1 ^ 2 - v.1 ^ 2
      simp only [sq, add_mul, mul_add]
      abel
    rw [h1, hrV_eq (u + v), hrV_eq u, hrV_eq v, ← sub_smul, ← sub_smul]
    congr 1
    simp only [B]
    ring
  have hB_self : ∀ u : V, B u u = -rV u := by
    intro u
    have h1 : ((2 : ℝ) • u).1 ^ 2 = (4 * rV u) • (1 : D) := by
      change ((2 : ℝ) • u.1) ^ 2 = _
      rw [sq, smul_mul_smul_comm, ← sq (a := u.1), hrV_eq u, smul_smul]
      congr 1; ring
    have h2 : rV (u + u) = 4 * rV u := by
      have huu : u + u = (2 : ℝ) • u := by rw [← two_smul ℝ u]
      rw [huu]
      exact (hrV_unique ((2 : ℝ) • u) (4 * rV u) h1).symm
    simp only [B, h2]
    ring
  have hB_self_pos : ∀ u : V, u ≠ 0 → 0 < B u u := by
    intro u hu
    rw [hB_self]
    have hle : rV u ≤ 0 := hrV_le u
    have hne : rV u ≠ 0 := by
      intro h0
      have hsq0 : u.1 ^ 2 = 0 := by rw [hrV_eq u, h0, zero_smul]
      have hu0 : u.1 = 0 := by
        rw [sq] at hsq0
        exact (mul_eq_zero.mp hsq0).elim id id
      exact hu (Subtype.ext hu0)
    have hlt : rV u < 0 := lt_of_le_of_ne hle hne
    linarith
  have hB_add_left : ∀ u1 u2 v : V, B (u1 + u2) v = B u1 v + B u2 v := by
    intro u1 u2 v
    have h1 : (-2 * B (u1 + u2) v) • (1 : D) = (-2 * (B u1 v + B u2 v)) • (1 : D) := by
      rw [← hB_anticomm (u1 + u2) v]
      have h2 : (u1 + u2).1 * v.1 + v.1 * (u1 + u2).1 =
          (u1.1 * v.1 + v.1 * u1.1) + (u2.1 * v.1 + v.1 * u2.1) := by
        change (u1.1 + u2.1) * v.1 + v.1 * (u1.1 + u2.1) = _
        rw [add_mul, mul_add]; abel
      rw [h2, hB_anticomm u1 v, hB_anticomm u2 v, ← add_smul]
      congr 1; ring
    have h2 := h1_inj _ _ h1
    linarith
  have hB_smul_left : ∀ (a : ℝ) (u v : V), B (a • u) v = a * B u v := by
    intro a u v
    have h1 : (-2 * B (a • u) v) • (1 : D) = (-2 * (a * B u v)) • (1 : D) := by
      rw [← hB_anticomm (a • u) v]
      have h2 : (a • u).1 * v.1 + v.1 * (a • u).1 = a • (u.1 * v.1 + v.1 * u.1) := by
        change (a • u.1) * v.1 + v.1 * (a • u.1) = _
        rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
      rw [h2, hB_anticomm u v, smul_smul]
      congr 1; ring
    have h2 := h1_inj _ _ h1
    linarith
  have hB_symm : ∀ u v : V, B u v = B v u := by
    intro u v
    simp only [B, add_comm u v]
    ring
  -- Every x : D decomposes as t • 1 + v with v ∈ V
  have hdecomp : ∀ x : D, ∃ (t : ℝ) (v : V), x = t • (1 : D) + v.1 := by
    intro x
    obtain ⟨t, r, hr, hsq⟩ := exists_sq_neg_of_real_divisionRing x
    refine ⟨t, ⟨x - t • (1 : D), r, hr, hsq⟩, ?_⟩
    change x = t • (1 : D) + (x - t • (1 : D))
    abel
  -- Case split on V
  by_cases hV0 : ∀ v : V, v = 0
  · -- Case 1: D ≃ₐ[ℝ] ℝ
    left
    have hbij : Function.Bijective (Algebra.ofId ℝ D) := by
      refine ⟨(algebraMap ℝ D).injective, fun x => ?_⟩
      obtain ⟨t, v, rfl⟩ := hdecomp x
      rw [hV0 v]
      exact ⟨t, by simp [Algebra.smul_def]⟩
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId ℝ D) hbij).symm⟩
  · push Not at hV0
    obtain ⟨u0, hu0⟩ := hV0
    let c0 : ℝ := (Real.sqrt (B u0 u0))⁻¹
    let iV : V := c0 • u0
    have hi_sq : iV.1 ^ 2 = -(1 : D) := by
      have hpos : 0 < B u0 u0 := hB_self_pos u0 hu0
      have h1 : B iV iV = 1 := by
        rw [hB_smul_left, hB_symm, hB_smul_left, hB_symm]
        simp only [c0]
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
      have h2 : rV iV = -1 := by linarith [hB_self iV]
      rw [hrV_eq iV, h2, neg_smul, one_smul]
    have hi_B : B iV iV = 1 := by
      have h1 : rV iV = -1 := hrV_unique iV (-1) (by simpa using hi_sq) |>.symm
      linarith [hB_self iV]
    by_cases hV1 : ∀ v : V, ∃ s : ℝ, v = s • iV
    · -- Case 2: D ≃ₐ[ℝ] ℂ
      right; left
      let φ : ℂ →ₐ[ℝ] D :=
        { toFun := fun z => z.re • (1 : D) + z.im • iV.1
          map_one' := by simp
          map_mul' := fun z w => by
            simp only [Complex.mul_re, Complex.mul_im, sub_smul, add_smul]
            rw [add_mul, mul_add, mul_add]
            have h11 : (z.re • (1 : D)) * (w.re • (1 : D)) = (z.re * w.re) • (1 : D) := by
              rw [smul_mul_smul_comm, one_mul]
            have h12 : (z.re • (1 : D)) * (w.im • iV.1) = (z.re * w.im) • iV.1 := by
              rw [smul_mul_smul_comm, one_mul]
            have h21 : (z.im • iV.1) * (w.re • (1 : D)) = (z.im * w.re) • iV.1 := by
              rw [smul_mul_smul_comm, mul_one]
            have h22 : (z.im • iV.1) * (w.im • iV.1) = -((z.im * w.im) • (1 : D)) := by
              rw [smul_mul_smul_comm, ← sq, hi_sq, smul_neg]
            rw [h11, h12, h21, h22]
            abel
          map_zero' := by simp
          map_add' := fun z w => by
            simp only [Complex.add_re, Complex.add_im, add_smul]
            abel
          commutes' := fun r => by simp [Algebra.smul_def] }
      have hφ_bij : Function.Bijective φ := by
        refine ⟨(RingHom.injective φ.toRingHom), fun x => ?_⟩
        obtain ⟨t, v, rfl⟩ := hdecomp x
        obtain ⟨s, rfl⟩ := hV1 v
        exact ⟨⟨t, s⟩, by simp [φ]⟩
      exact ⟨(AlgEquiv.ofBijective φ hφ_bij).symm⟩
    · -- Case 3: D ≃ₐ[ℝ] Quaternion ℝ
      right; right
      push Not at hV1
      obtain ⟨v0, hv0⟩ := hV1
      let v1 : V := v0 - B v0 iV • iV
      have hv1_ne : v1 ≠ 0 := by
        intro h0
        exact hv0 (B v0 iV) (sub_eq_zero.mp h0)
      have hv1_orth : B v1 iV = 0 := by
        have hsub : v1 = v0 + (-B v0 iV) • iV := by
          apply Subtype.ext
          change v0.1 - (B v0 iV • iV).1 = v0.1 + ((-B v0 iV) • iV).1
          simp only [SetLike.val_smul, neg_smul, sub_eq_add_neg]
        rw [hsub, hB_add_left, hB_smul_left (-B v0 iV) iV iV, hi_B]
        ring
      let c1 : ℝ := (Real.sqrt (B v1 v1))⁻¹
      let jV : V := c1 • v1
      have hj_B : B jV jV = 1 := by
        have hpos : 0 < B v1 v1 := hB_self_pos v1 hv1_ne
        rw [hB_smul_left, hB_symm, hB_smul_left, hB_symm]
        simp only [c1]
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
      have hj_sq : jV.1 ^ 2 = -(1 : D) := by
        have h2 : rV jV = -1 := by linarith [hB_self jV]
        rw [hrV_eq jV, h2, neg_smul, one_smul]
      have hij_orth : B iV jV = 0 := by
        rw [hB_symm, hB_smul_left, hv1_orth, mul_zero]
      have hij_anti : iV.1 * jV.1 + jV.1 * iV.1 = 0 := by
        rw [hB_anticomm iV jV, hij_orth, mul_zero, zero_smul]
      have hji : jV.1 * iV.1 = -(iV.1 * jV.1) := eq_neg_of_add_eq_zero_right hij_anti
      let k : D := iV.1 * jV.1
      have hk_sq : k ^ 2 = -(1 : D) := by
        calc k ^ 2 = iV.1 * (jV.1 * iV.1) * jV.1 := by simp only [k, sq, mul_assoc]
          _ = -(iV.1 ^ 2 * jV.1 ^ 2) := by rw [hji]; simp only [sq, mul_neg, neg_mul, mul_assoc]
          _ = -(1 : D) := by rw [hi_sq, hj_sq]; simp
      let kV : V := ⟨k, -1, by norm_num, by simpa using hk_sq⟩
      have hk_B : B kV kV = 1 := by
        have h1 : rV kV = -1 := (hrV_unique kV (-1) (by simpa using hk_sq)).symm
        linarith [hB_self kV]
      have hik : iV.1 * k = -jV.1 := by
        calc iV.1 * k = iV.1 ^ 2 * jV.1 := by simp only [k, sq, mul_assoc]
          _ = -jV.1 := by rw [hi_sq, neg_one_mul]
      have hki : k * iV.1 = jV.1 := by
        calc k * iV.1 = iV.1 * (jV.1 * iV.1) := by simp only [k, mul_assoc]
          _ = -(iV.1 ^ 2 * jV.1) := by rw [hji]; simp only [sq, mul_neg, mul_assoc]
          _ = jV.1 := by rw [hi_sq, neg_one_mul, neg_neg]
      have hjk : jV.1 * k = iV.1 := by
        calc jV.1 * k = (jV.1 * iV.1) * jV.1 := by simp only [k, mul_assoc]
          _ = -(iV.1 * jV.1 ^ 2) := by rw [hji]; simp only [sq, neg_mul, mul_assoc]
          _ = iV.1 := by rw [hj_sq, mul_neg_one, neg_neg]
      have hkj : k * jV.1 = -iV.1 := by
        calc k * jV.1 = iV.1 * jV.1 ^ 2 := by simp only [k, sq, mul_assoc]
          _ = -iV.1 := by rw [hj_sq, mul_neg_one]
      have hik_B : B iV kV = 0 := by
        have h1 : (-2 * B iV kV) • (1 : D) = (0 : ℝ) • (1 : D) := by
          rw [← hB_anticomm iV kV]
          change iV.1 * k + k * iV.1 = 0 • (1 : D)
          rw [hik, hki, neg_add_cancel, zero_smul]
        linarith [h1_inj _ _ h1]
      have hjk_B : B jV kV = 0 := by
        have h1 : (-2 * B jV kV) • (1 : D) = (0 : ℝ) • (1 : D) := by
          rw [← hB_anticomm jV kV]
          change jV.1 * k + k * jV.1 = 0 • (1 : D)
          rw [hjk, hkj, add_neg_cancel, zero_smul]
        linarith [h1_inj _ _ h1]
      have hV_span : ∀ w : V, w = B w iV • iV + B w jV • jV + B w kV • kV := by
        intro w
        let w0 : V := w - B w iV • iV - B w jV • jV - B w kV • kV
        have hw0_eq : w0 = w + (-B w iV) • iV + (-B w jV) • jV + (-B w kV) • kV := by
          apply Subtype.ext
          change w.1 - (B w iV • iV).1 - (B w jV • jV).1 - (B w kV • kV).1 =
            w.1 + ((-B w iV) • iV).1 + ((-B w jV) • jV).1 + ((-B w kV) • kV).1
          simp only [SetLike.val_smul, neg_smul, sub_eq_add_neg]
        have hw0_i : B w0 iV = 0 := by
          rw [hw0_eq, hB_add_left, hB_add_left, hB_add_left,
            hB_smul_left (-B w iV) iV iV, hB_smul_left (-B w jV) jV iV,
            hB_smul_left (-B w kV) kV iV, hi_B, hB_symm jV iV, hij_orth, hB_symm kV iV, hik_B]
          ring
        have hw0_j : B w0 jV = 0 := by
          rw [hw0_eq, hB_add_left, hB_add_left, hB_add_left,
            hB_smul_left (-B w iV) iV jV, hB_smul_left (-B w jV) jV jV,
            hB_smul_left (-B w kV) kV jV, hij_orth, hj_B, hB_symm kV jV, hjk_B]
          ring
        have hw0_k : B w0 kV = 0 := by
          rw [hw0_eq, hB_add_left, hB_add_left, hB_add_left,
            hB_smul_left (-B w iV) iV kV, hB_smul_left (-B w jV) jV kV,
            hB_smul_left (-B w kV) kV kV, hik_B, hjk_B, hk_B]
          ring
        have hwi : w0.1 * iV.1 = -(iV.1 * w0.1) :=
          eq_neg_of_add_eq_zero_left (by rw [hB_anticomm w0 iV, hw0_i, mul_zero, zero_smul])
        have hwj : w0.1 * jV.1 = -(jV.1 * w0.1) :=
          eq_neg_of_add_eq_zero_left (by rw [hB_anticomm w0 jV, hw0_j, mul_zero, zero_smul])
        have hwk : w0.1 * k = -(k * w0.1) :=
          eq_neg_of_add_eq_zero_left (by
            have h := hB_anticomm w0 kV
            rw [hw0_k, mul_zero, zero_smul] at h
            exact h)
        have hcomm : w0.1 * k = k * w0.1 := by
          calc w0.1 * k = (w0.1 * iV.1) * jV.1 := by simp only [k, mul_assoc]
            _ = -(iV.1 * (w0.1 * jV.1)) := by rw [hwi, neg_mul, mul_assoc]
            _ = iV.1 * jV.1 * w0.1 := by rw [hwj, mul_neg, neg_neg, mul_assoc]
            _ = k * w0.1 := rfl
        have h2kw : (2 : ℝ) • (k * w0.1) = 0 := by
          rw [two_smul]
          calc k * w0.1 + k * w0.1 = w0.1 * k + k * w0.1 := by rw [hcomm]
            _ = 0 := by rw [hwk, neg_add_cancel]
        have hkw0 : k * w0.1 = 0 := (smul_eq_zero.mp h2kw).resolve_left two_ne_zero
        have hk_ne : k ≠ 0 := by
          intro h0
          rw [h0, zero_pow two_ne_zero] at hk_sq
          exact one_ne_zero (neg_eq_zero.mp hk_sq.symm)
        have hw0_zero : w0 = 0 := Subtype.ext ((mul_eq_zero.mp hkw0).resolve_left hk_ne)
        have hsub0 : w - B w iV • iV - B w jV • jV - B w kV • kV = 0 := hw0_zero
        have hgoal : w = B w iV • iV + B w jV • jV + B w kV • kV := by
          have h1 : w - (B w iV • iV + B w jV • jV + B w kV • kV) = 0 := by
            calc w - (B w iV • iV + B w jV • jV + B w kV • kV)
                = w - B w iV • iV - B w jV • jV - B w kV • kV := by abel
              _ = 0 := hsub0
          exact eq_of_sub_eq_zero h1
        exact hgoal
      let φ : Quaternion ℝ →ₐ[ℝ] D :=
        { toFun := fun q => q.re • (1 : D) + q.imI • iV.1 + q.imJ • jV.1 + q.imK • k
          map_one' := by
            change (1 : Quaternion ℝ).re • (1 : D) + (1 : Quaternion ℝ).imI • iV.1 +
              (1 : Quaternion ℝ).imJ • jV.1 + (1 : Quaternion ℝ).imK • k = 1
            simp only [Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
              Quaternion.imK_one, one_smul, zero_smul, add_zero]
          map_mul' := fun p q => by
            change (p * q).re • (1 : D) + (p * q).imI • iV.1 + (p * q).imJ • jV.1 + (p * q).imK • k =
              (p.re • (1 : D) + p.imI • iV.1 + p.imJ • jV.1 + p.imK • k) *
              (q.re • (1 : D) + q.imI • iV.1 + q.imJ • jV.1 + q.imK • k)
            simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
              Quaternion.imK_mul, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]
            have hii : iV.1 * iV.1 = -(1 : D) := by simpa [sq] using hi_sq
            have hjj : jV.1 * jV.1 = -(1 : D) := by simpa [sq] using hj_sq
            have hkk : k * k = -(1 : D) := by simpa [sq] using hk_sq
            have hij_eq : iV.1 * jV.1 = k := rfl
            rw [hii, hjj, hkk, hij_eq, hji, hik, hki, hjk, hkj]
            simp only [smul_neg, add_smul, sub_smul]
            abel
          map_zero' := by
            change (0 : Quaternion ℝ).re • (1 : D) + (0 : Quaternion ℝ).imI • iV.1 +
              (0 : Quaternion ℝ).imJ • jV.1 + (0 : Quaternion ℝ).imK • k = 0
            simp only [Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
              Quaternion.imK_zero, zero_smul, add_zero]
          map_add' := fun p q => by
            change (p + q).re • (1 : D) + (p + q).imI • iV.1 + (p + q).imJ • jV.1 + (p + q).imK • k = _
            simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
              Quaternion.imK_add, add_smul]
            abel
          commutes' := fun r => by
            have hr : algebraMap ℝ (Quaternion ℝ) r = ⟨r, 0, 0, 0⟩ := rfl
            change (algebraMap ℝ (Quaternion ℝ) r).re • (1 : D) +
              (algebraMap ℝ (Quaternion ℝ) r).imI • iV.1 +
              (algebraMap ℝ (Quaternion ℝ) r).imJ • jV.1 +
              (algebraMap ℝ (Quaternion ℝ) r).imK • k = algebraMap ℝ D r
            rw [hr]
            dsimp only
            simp [Algebra.smul_def] }
      have hφ_bij : Function.Bijective φ := by
        refine ⟨RingHom.injective φ.toRingHom, fun x => ?_⟩
        obtain ⟨t, v, rfl⟩ := hdecomp x
        have hv := congr_arg Subtype.val (hV_span v)
        refine ⟨⟨t, B v iV, B v jV, B v kV⟩, ?_⟩
        change t • (1 : D) + B v iV • iV.1 + B v jV • jV.1 + B v kV • k = t • (1 : D) + v.1
        rw [hv]
        simp only [Submodule.coe_add, SetLike.val_smul]
        abel
      exact ⟨(AlgEquiv.ofBijective φ hφ_bij).symm⟩

/-! ### Part 3: Converse — building special symmetric Frobenius structures (with β = 1) -/

private def IsSSF1 (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ ε : A →ₗ[k] k,
    (∀ a : A, (∀ b : A, ε (a * b) = 0) → a = 0) ∧
    (∀ a b : A, ε (a * b) = ε (b * a)) ∧
    ∃ (n : ℕ) (e f : Module.Basis (Fin n) k A),
      (∀ i j, ε (e i * f j) = if i = j then 1 else 0) ∧
      ∀ a : A, LinearMap.mul' k A (comul e f a) = a

private lemma isSSF_of_isSSF1 {k A : Type} [Field k] [Ring A] [Algebra k A]
    (h : IsSSF1 k A) : IsSpecialSymmetricFrobenius k A := by
  obtain ⟨ε, hnd, hsym, n, e, f, hdual, hmul⟩ := h
  exact ⟨ε, hnd, hsym, n, e, f, hdual, 1, one_ne_zero, fun a => by simpa using hmul a⟩

private lemma isSSF1_of_algEquiv {k A B : Type} [Field k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (φ : A ≃ₐ[k] B) (h : IsSSF1 k B) : IsSSF1 k A := by
  obtain ⟨ε, hnd, hsym, n, e, f, hdual, hmul⟩ := h
  refine ⟨ε.comp φ.toLinearMap, ?_, ?_, n, e.map φ.symm.toLinearEquiv,
    f.map φ.symm.toLinearEquiv, ?_, ?_⟩
  · intro a ha
    have h0 : φ a = 0 := hnd (φ a) (fun b => by
      have := ha (φ.symm b)
      simpa using this)
    exact φ.injective (by simpa using h0)
  · intro a b
    simpa [map_mul] using hsym (φ a) (φ b)
  · intro i j
    simpa [map_mul] using hdual i j
  · intro a
    have h1 := hmul (φ a)
    simp only [comul, map_sum, LinearMap.mul'_apply] at h1 ⊢
    apply φ.injective
    simpa [map_sum, map_mul] using h1

private lemma isSSF1_of_subsingleton {k A : Type} [Field k] [Ring A] [Algebra k A]
    [Subsingleton A] : IsSSF1 k A := by
  let e : Module.Basis (Fin 0) k A :=
    Module.Basis.mk (linearIndependent_empty_type (R := k) (v := (Fin.elim0 : Fin 0 → A))) (by
      intro x _; exact Subsingleton.elim x 0 ▸ Submodule.zero_mem _)
  refine ⟨0, fun a _ => Subsingleton.elim a 0, fun _ _ => rfl, 0, e, e,
    fun i => Fin.elim0 i, fun a => Subsingleton.elim _ a⟩

private lemma isSSF1_prod {k A B : Type} [Field k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (hA : IsSSF1 k A) (hB : IsSSF1 k B) : IsSSF1 k (A × B) := by
  obtain ⟨εA, hndA, hsymA, nA, eA, fA, hdualA, hmulA⟩ := hA
  obtain ⟨εB, hndB, hsymB, nB, eB, fB, hdualB, hmulB⟩ := hB
  let ε : A × B →ₗ[k] k := εA.comp (LinearMap.fst k A B) + εB.comp (LinearMap.snd k A B)
  let eAB : Module.Basis (Fin nA ⊕ Fin nB) k (A × B) := eA.prod eB
  let fAB : Module.Basis (Fin nA ⊕ Fin nB) k (A × B) := fA.prod fB
  let e : Module.Basis (Fin (nA + nB)) k (A × B) := eAB.reindex finSumFinEquiv
  let f : Module.Basis (Fin (nA + nB)) k (A × B) := fAB.reindex finSumFinEquiv
  refine ⟨ε, ?_, ?_, nA + nB, e, f, ?_, ?_⟩
  · intro ⟨a, b⟩ hab
    apply Prod.ext
    · exact hndA a (fun a' => by simpa [ε] using hab (a', 0))
    · exact hndB b (fun b' => by simpa [ε] using hab (0, b'))
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [ε, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.fst_mul, Prod.snd_mul, hsymA a1 a2, hsymB b1 b2]
  · intro i j
    simp only [e, f, Module.Basis.reindex_apply, eAB, fAB]
    cases hi : finSumFinEquiv.symm i with
    | inl i1 =>
      cases hj : finSumFinEquiv.symm j with
      | inl j1 =>
        have hij : i = j ↔ i1 = j1 := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
          · intro h; subst h; exact finSumFinEquiv.symm.injective (hi.trans hj.symm)
        simp [ε, hdualA, hij]
      | inr j2 =>
        have hij : i ≠ j := by
          intro h; subst h; rw [hi] at hj; exact Sum.inl_ne_inr hj
        simp [ε, hij]
    | inr i2 =>
      cases hj : finSumFinEquiv.symm j with
      | inl j1 =>
        have hij : i ≠ j := by
          intro h; subst h; rw [hi] at hj; exact Sum.inr_ne_inl hj
        simp [ε, hij]
      | inr j2 =>
        have hij : i = j ↔ i2 = j2 := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
          · intro h; subst h; exact finSumFinEquiv.symm.injective (hi.trans hj.symm)
        simp [ε, hdualB, hij]
  · intro ⟨a, b⟩
    simp only [comul, map_sum, LinearMap.mul'_apply, e, f, Module.Basis.reindex_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    have hA' := hmulA a
    have hB' := hmulB b
    simp only [comul, map_sum, LinearMap.mul'_apply] at hA' hB'
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_mul, Equiv.symm_apply_apply, eAB, fAB,
        Module.Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr, Function.comp_apply,
        Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      exact hA'
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_mul, Equiv.symm_apply_apply, eAB, fAB,
        Module.Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr, Function.comp_apply,
        Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]
      exact hB'

private lemma isSSF1_pi_fin (k : Type) [Field k] :
    ∀ (m : ℕ) (F : Fin m → Type) [∀ i, Ring (F i)] [∀ i, Algebra k (F i)],
      (∀ i, IsSSF1 k (F i)) → IsSSF1 k (Π i : Fin m, F i)
  | 0, F, _, _, _ => isSSF1_of_subsingleton
  | m + 1, F, _, _, hF => by
    let φ : (Π i : Fin (m + 1), F i) ≃ₐ[k] F 0 × (Π j : Fin m, F j.succ) :=
      { toFun := fun x => (x 0, fun j => x j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact isSSF1_of_algEquiv φ (isSSF1_prod (hF 0) (isSSF1_pi_fin k m (fun j => F j.succ)
      (fun j => hF j.succ)))

private lemma isSSF1_self (k : Type) [Field k] : IsSSF1 k k := by
  let e : Module.Basis (Fin 1) k k :=
    Module.Basis.singleton (Fin 1) k
  refine ⟨LinearMap.id, fun a ha => by simpa using ha 1, fun a b => mul_comm a b, 1, e, e,
    fun i j => by fin_cases i; fin_cases j; simp [e],
    fun a => by simp [comul, e]⟩

private lemma isSSF1_real_complex : IsSSF1 ℝ ℂ := by
  let ε : ℂ →ₗ[ℝ] ℝ := (2 : ℝ) • Complex.reCLM.toLinearMap
  let e' : Module.Basis (Fin 2) ℝ ℂ := Complex.basisOneI
  let f' : Module.Basis (Fin 2) ℝ ℂ :=
    e'.unitsSMul (fun i => if i = 0 then Units.mk0 (2⁻¹ : ℝ) (by norm_num)
      else Units.mk0 (-(2⁻¹ : ℝ)) (by norm_num))
  refine ⟨ε, ?_, ?_, 2, e', f', ?_, ?_⟩
  · intro a ha
    have h1 := ha 1
    have h2 := ha Complex.I
    simp only [ε, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, Complex.reCLM_apply,
      mul_one, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, zero_sub,
      smul_eq_mul] at h1 h2
    apply Complex.ext
    · change a.re = 0; linarith
    · change a.im = 0; linarith
  · intro a b; rw [mul_comm]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ε, e', f', Module.Basis.unitsSMul_apply, Complex.coe_basisOneI]
  · intro a
    simp only [comul, map_sum, LinearMap.mul'_apply]
    rw [Fin.sum_univ_two]
    simp only [e', f', Module.Basis.unitsSMul_apply, Complex.coe_basisOneI, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Units.smul_def,
      Units.val_mk0, Algebra.mul_smul_comm, mul_one, neg_smul, mul_assoc, Complex.I_mul_I,
      mul_neg, smul_neg, neg_neg]
    rw [← add_smul]
    norm_num

private lemma isSSF1_real_quaternion : IsSSF1 ℝ (Quaternion ℝ) := by
  let ε : Quaternion ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => 4 * q.re
      map_add' := fun p q => by simp; ring
      map_smul' := fun r q => by simp; ring }
  let q0 : Quaternion ℝ := ⟨1, 0, 0, 0⟩
  let q1 : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let q2 : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let q3 : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  let qB : Fin 4 → Quaternion ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => q0
    | ⟨1, _⟩ => q1
    | ⟨2, _⟩ => q2
    | ⟨3, _⟩ => q3
  have hlin_val : ∀ c : Fin 4 → ℝ,
      ∑ i : Fin 4, c i • qB i = ⟨c 0, c 1, c 2, c 3⟩ := by
    intro c
    rw [Fin.sum_univ_four]
    ext
    · change c 0 * 1 + c 1 * 0 + c 2 * 0 + c 3 * 0 = c 0; ring
    · change c 0 * 0 + c 1 * 1 + c 2 * 0 + c 3 * 0 = c 1; ring
    · change c 0 * 0 + c 1 * 0 + c 2 * 1 + c 3 * 0 = c 2; ring
    · change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 1 = c 3; ring
  have hqB_li : LinearIndependent ℝ qB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [hlin_val] at hc
    have h0 : c 0 = 0 := congr_arg QuaternionAlgebra.re hc
    have h1 : c 1 = 0 := congr_arg QuaternionAlgebra.imI hc
    have h2 : c 2 = 0 := congr_arg QuaternionAlgebra.imJ hc
    have h3 : c 3 = 0 := congr_arg QuaternionAlgebra.imK hc
    intro i; fin_cases i <;> assumption
  have hqB_span : ⊤ ≤ Submodule.span ℝ (Set.range qB) := by
    intro q _
    have hq : q = ∑ i : Fin 4, (![q.re, q.imI, q.imJ, q.imK] i) • qB i := by
      rw [hlin_val]
      ext <;> rfl
    rw [hq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let e : Module.Basis (Fin 4) ℝ (Quaternion ℝ) := Module.Basis.mk hqB_li hqB_span
  let f : Module.Basis (Fin 4) ℝ (Quaternion ℝ) :=
    e.unitsSMul (fun i => if i = 0 then Units.mk0 ((4 : ℝ)⁻¹) (by norm_num)
      else Units.mk0 (-((4 : ℝ)⁻¹)) (by norm_num))
  have hmul_re : ∀ p q : Quaternion ℝ,
      (p * q).re = p.re * q.re - p.imI * q.imI - p.imJ * q.imJ - p.imK * q.imK :=
    fun p q => Quaternion.re_mul p q
  refine ⟨ε, ?_, ?_, 4, e, f, ?_, ?_⟩
  · intro q hq
    have h0 := hq q0
    have h1 := hq q1
    have h2 := hq q2
    have h3 := hq q3
    simp only [ε, LinearMap.coe_mk, AddHom.coe_mk] at h0 h1 h2 h3
    rw [hmul_re] at h0 h1 h2 h3
    simp only [q0, q1, q2, q3] at h0 h1 h2 h3
    ext
    · change q.re = 0; linarith
    · change q.imI = 0; linarith
    · change q.imJ = 0; linarith
    · change q.imK = 0; linarith
  · intro p q
    simp only [ε, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hmul_re, hmul_re]
    ring
  · intro i j
    have hre_smul : ∀ (r : ℝ) (q : Quaternion ℝ), (r • q).re = r * q.re := fun _ _ => rfl
    fin_cases i <;> fin_cases j <;> (
      simp only [ε, LinearMap.coe_mk, AddHom.coe_mk, e, f, Module.Basis.unitsSMul_apply,
        Module.Basis.coe_mk, qB, Fin.isValue, ↓reduceIte, Units.smul_def,
        Algebra.mul_smul_comm]
      rw [hre_smul, hmul_re]
      simp [q0, q1, q2, q3])
  · intro a
    simp only [comul, map_sum, LinearMap.mul'_apply]
    rw [Fin.sum_univ_four]
    have h0sq : q0 = 1 := rfl
    have h1sq : q1 * q1 = -1 := by
      ext
      · rw [hmul_re]; change (0 : ℝ) * 0 - 1 * 1 - 0 * 0 - 0 * 0 = -1; norm_num
      · rw [Quaternion.imI_mul]; change (0 : ℝ) * 1 + 1 * 0 + 0 * 0 - 0 * 0 = -0; norm_num
      · rw [Quaternion.imJ_mul]; change (0 : ℝ) * 0 - 1 * 0 + 0 * 0 + 0 * 1 = -0; norm_num
      · rw [Quaternion.imK_mul]; change (0 : ℝ) * 0 + 1 * 0 - 0 * 1 + 0 * 0 = -0; norm_num
    have h2sq : q2 * q2 = -1 := by
      ext
      · rw [hmul_re]; change (0 : ℝ) * 0 - 0 * 0 - 1 * 1 - 0 * 0 = -1; norm_num
      · rw [Quaternion.imI_mul]; change (0 : ℝ) * 0 + 0 * 0 + 1 * 0 - 0 * 1 = -0; norm_num
      · rw [Quaternion.imJ_mul]; change (0 : ℝ) * 1 - 0 * 0 + 1 * 0 + 0 * 0 = -0; norm_num
      · rw [Quaternion.imK_mul]; change (0 : ℝ) * 0 + 0 * 1 - 1 * 0 + 0 * 0 = -0; norm_num
    have h3sq : q3 * q3 = -1 := by
      ext
      · rw [hmul_re]; change (0 : ℝ) * 0 - 0 * 0 - 0 * 0 - 1 * 1 = -1; norm_num
      · rw [Quaternion.imI_mul]; change (0 : ℝ) * 0 + 0 * 0 + 0 * 1 - 1 * 0 = -0; norm_num
      · rw [Quaternion.imJ_mul]; change (0 : ℝ) * 0 - 0 * 1 + 0 * 0 + 1 * 0 = -0; norm_num
      · rw [Quaternion.imK_mul]; change (0 : ℝ) * 1 + 0 * 0 - 0 * 0 + 1 * 0 = -0; norm_num
    have ht0 : a * e 0 * f 0 = (4 : ℝ)⁻¹ • a := by
      simp [e, f, Module.Basis.unitsSMul_apply, qB, h0sq, Algebra.mul_smul_comm]
    have ht1 : a * e 1 * f 1 = (4 : ℝ)⁻¹ • a := by
      have hf1 : f 1 = (-(4 : ℝ)⁻¹) • q1 := by
        simp [e, f, Module.Basis.unitsSMul_apply, qB]
      have he1 : e 1 = q1 := by simp [e, qB]
      rw [he1, hf1, Algebra.mul_smul_comm, mul_assoc, h1sq, mul_neg_one, smul_neg, neg_smul, neg_neg]
    have ht2 : a * e 2 * f 2 = (4 : ℝ)⁻¹ • a := by
      have hf2 : f 2 = (-(4 : ℝ)⁻¹) • q2 := by
        simp [e, f, Module.Basis.unitsSMul_apply, qB]
      have he2 : e 2 = q2 := by simp [e, qB]
      rw [he2, hf2, Algebra.mul_smul_comm, mul_assoc, h2sq, mul_neg_one, smul_neg, neg_smul, neg_neg]
    have ht3 : a * e 3 * f 3 = (4 : ℝ)⁻¹ • a := by
      have hf3 : f 3 = (-(4 : ℝ)⁻¹) • q3 := by
        simp [e, f, Module.Basis.unitsSMul_apply, qB]
      have he3 : e 3 = q3 := by simp [e, qB]
      rw [he3, hf3, Algebra.mul_smul_comm, mul_assoc, h3sq, mul_neg_one, smul_neg, neg_smul, neg_neg]
    rw [ht0, ht1, ht2, ht3, ← add_smul, ← add_smul, ← add_smul]
    norm_num

private lemma isSSF1_matrix {k D : Type} [Field k] [CharZero k] [Ring D] [Algebra k D]
    (hD : IsSSF1 k D) (d : ℕ) : IsSSF1 k (Matrix (Fin d) (Fin d) D) := by
  by_cases hd : d = 0
  · subst hd
    exact isSSF1_of_subsingleton
  have hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd
  obtain ⟨εD, hndD, hsymD, s, eD, fD, hdualD, hmulD⟩ := hD
  have hcasD : ∑ r : Fin s, eD r * fD r = 1 := by
    have h1 := hmulD 1
    simp only [comul, one_mul, map_sum, LinearMap.mul'_apply] at h1
    exact h1
  let ε : Matrix (Fin d) (Fin d) D →ₗ[k] k :=
    { toFun := fun M => (d : k) * ∑ i : Fin d, εD (M i i)
      map_add' := fun A B => by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c A => by
        simp only [Matrix.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
  let idxEquiv : (Fin d × Fin d) × Fin s ≃ Fin (d * d * s) :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin s))).trans finProdFinEquiv
  let eFun : (Fin d × Fin d) × Fin s → Matrix (Fin d) (Fin d) D :=
    fun p => Matrix.single p.1.1 p.1.2 (eD p.2)
  let fFun : (Fin d × Fin d) × Fin s → Matrix (Fin d) (Fin d) D :=
    fun p => (d : k)⁻¹ • Matrix.single p.1.2 p.1.1 (fD p.2)
  have he_li : LinearIndependent k eFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨⟨i, j⟩, r⟩
    have hij := congr_fun (congr_fun hc i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, eFun] at hij
    have hsum : (∑ p : (Fin d × Fin d) × Fin s, c p • Matrix.single p.1.1 p.1.2 (eD p.2) i j) =
        ∑ r' : Fin s, c ((i, j), r') • eD r' := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, j)]
      · refine Finset.sum_congr rfl (fun r' _ => by simp [Matrix.single])
      · intro pq _ hpq
        refine Finset.sum_eq_zero (fun r' _ => ?_)
        have : ¬ (pq.1 = i ∧ pq.2 = j) := fun h => hpq (Prod.ext h.1 h.2)
        simp [Matrix.single, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum] at hij
    exact Fintype.linearIndependent_iff.mp eD.linearIndependent _ hij r
  have hf_li : LinearIndependent k fFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨⟨i, j⟩, r⟩
    have hji := congr_fun (congr_fun hc j) i
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply,
      fFun, smul_smul] at hji
    have hsum : (∑ p : (Fin d × Fin d) × Fin s,
          (c p * (d : k)⁻¹) • Matrix.single p.1.2 p.1.1 (fD p.2) j i) =
        ∑ r' : Fin s, (c ((i, j), r') * (d : k)⁻¹) • fD r' := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, j)]
      · refine Finset.sum_congr rfl (fun r' _ => by simp [Matrix.single])
      · intro pq _ hpq
        refine Finset.sum_eq_zero (fun r' _ => ?_)
        have : ¬ (pq.2 = j ∧ pq.1 = i) := fun h => hpq (Prod.ext h.2 h.1)
        simp [Matrix.single, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum] at hji
    have h0 := Fintype.linearIndependent_iff.mp fD.linearIndependent _ hji r
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hd_ne)
  have he_span : ⊤ ≤ Submodule.span k (Set.range eFun) := by
    intro M _
    have hM : M = ∑ p : (Fin d × Fin d) × Fin s, eD.repr (M p.1.1 p.1.2) p.2 • eFun p := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, eFun]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, j)]
      · simp [Matrix.single]
      · intro pq _ hpq
        refine Finset.sum_eq_zero (fun r' _ => ?_)
        have : ¬ (pq.1 = i ∧ pq.2 = j) := fun h => hpq (Prod.ext h.1 h.2)
        simp [Matrix.single, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hM]
    exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
  have hf_span : ⊤ ≤ Submodule.span k (Set.range fFun) := by
    intro M _
    have hM : M = ∑ p : (Fin d × Fin d) × Fin s,
        ((d : k) * fD.repr (M p.1.2 p.1.1) p.2) • fFun p := by
      ext j i
      simp only [Matrix.sum_apply, Matrix.smul_apply, fFun, smul_smul]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (i, j)]
      · have hmul_inv : ∀ r : Fin s, (d : k) * fD.repr (M j i) r * (d : k)⁻¹ = fD.repr (M j i) r :=
          fun r => by rw [mul_right_comm, mul_inv_cancel₀ hd_ne, one_mul]
        simp [Matrix.single, hmul_inv]
      · intro pq _ hpq
        refine Finset.sum_eq_zero (fun r' _ => ?_)
        have : ¬ (pq.2 = j ∧ pq.1 = i) := fun h => hpq (Prod.ext h.2 h.1)
        simp [Matrix.single, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hM]
    exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
  let e : Module.Basis (Fin (d * d * s)) k (Matrix (Fin d) (Fin d) D) :=
    (Module.Basis.mk he_li he_span).reindex idxEquiv
  let f : Module.Basis (Fin (d * d * s)) k (Matrix (Fin d) (Fin d) D) :=
    (Module.Basis.mk hf_li hf_span).reindex idxEquiv
  refine ⟨ε, ?_, ?_, d * d * s, e, f, ?_, ?_⟩
  · intro A hA
    ext i j
    refine hndD (A i j) (fun x => ?_)
    have h0 := hA (Matrix.single j i x)
    simp only [ε, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply] at h0
    have hsum : ∑ l : Fin d, εD (∑ m : Fin d, A l m * Matrix.single j i x m l) = εD (A i j * x) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [Matrix.single]
        · intro m _ hmj; simp [Matrix.single, Ne.symm hmj]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro l _ hli
        have hinner : ∑ m : Fin d, A l m * Matrix.single j i x m l = 0 :=
          Finset.sum_eq_zero (fun m _ => by simp [Matrix.single, Ne.symm hli])
        rw [hinner, map_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_left hd_ne
  · intro A B
    simp only [ε, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, map_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsymD _ _))
  · intro a b
    simp only [e, f, Module.Basis.reindex_apply, Module.Basis.coe_mk]
    let p := idxEquiv.symm a
    let q := idxEquiv.symm b
    have hab : a = b ↔ p = q := ⟨fun h => by simp [p, q, h], fun h => idxEquiv.symm.injective h⟩
    change ε (eFun p * fFun q) = if a = b then 1 else 0
    simp only [hab]
    simp only [ε, LinearMap.coe_mk, AddHom.coe_mk, eFun, fFun, Algebra.mul_smul_comm,
      map_smul, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
    have hmul_single : ∀ i : Fin d,
        (Matrix.single p.1.1 p.1.2 (eD p.2) * Matrix.single q.1.2 q.1.1 (fD q.2)) i i =
        if p.1.1 = i ∧ q.1.1 = i ∧ p.1.2 = q.1.2 then eD p.2 * fD q.2 else 0 := by
      intro i
      simp only [Matrix.mul_apply, Matrix.single]
      by_cases h1 : p.1.1 = i ∧ q.1.1 = i ∧ p.1.2 = q.1.2
      · rcases h1 with ⟨hp1, hq1, hp2⟩
        rw [Finset.sum_eq_single p.1.2]
        · simp [hp1, hq1, hp2]
        · intro m _ hmp; simp [Ne.symm hmp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [h1, if_false]
        refine Finset.sum_eq_zero (fun m _ => ?_)
        by_cases hm : p.1.1 = i ∧ p.1.2 = m
        · have hnot : ¬ (q.1.2 = m ∧ q.1.1 = i) := fun h =>
            h1 ⟨hm.1, h.2, hm.2.trans h.1.symm⟩
          simp [hm, hnot]
        · simp [hm]
    simp_rw [hmul_single]
    by_cases hpq1 : p.1 = q.1
    · have hp1 : p.1.1 = q.1.1 := congr_arg Prod.fst hpq1
      have hp2 : p.1.2 = q.1.2 := congr_arg Prod.snd hpq1
      rw [Finset.sum_eq_single p.1.1]
      · simp only [hp1, hp2, and_self, if_true, hdualD]
        have heq : p = q ↔ p.2 = q.2 :=
          ⟨fun h => congr_arg Prod.snd h, fun h => Prod.ext hpq1 h⟩
        simp [heq]
      · intro i _ hip
        have : ¬ (p.1.1 = i ∧ q.1.1 = i ∧ p.1.2 = q.1.2) := fun h => hip h.1.symm
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hne : p ≠ q := fun h => hpq1 (congr_arg Prod.fst h)
      simp only [hne, if_false]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have : ¬ (p.1.1 = i ∧ q.1.1 = i ∧ p.1.2 = q.1.2) := fun h =>
        hpq1 (Prod.ext (h.1.trans h.2.1.symm) h.2.2)
      simp [this]
  · intro A
    simp only [comul, map_sum, LinearMap.mul'_apply, e, f, Module.Basis.reindex_apply,
      Module.Basis.coe_mk]
    rw [Equiv.sum_comp idxEquiv.symm (fun p => A * eFun p * fFun p)]
    have hcas : ∑ p : (Fin d × Fin d) × Fin s, eFun p * fFun p = 1 := by
      ext i j
      simp only [Matrix.sum_apply, eFun, fFun, Algebra.mul_smul_comm, Matrix.smul_apply]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · have hinner : ∀ l : Fin d, ∑ r : Fin s,
              (d : k)⁻¹ • (Matrix.single i l (eD r) * Matrix.single l i (fD r)) i i =
              (d : k)⁻¹ • (1 : D) := by
            intro l
            have hterm : ∀ r : Fin s,
                (Matrix.single i l (eD r) * Matrix.single l i (fD r)) i i = eD r * fD r := by
              intro r
              simp only [Matrix.mul_apply, Matrix.single]
              rw [Finset.sum_eq_single l]
              · simp
              · intro m _ hml; simp [Ne.symm hml]
              · intro h; exact (h (Finset.mem_univ l)).elim
            simp_rw [hterm, ← Finset.smul_sum, hcasD]
          simp_rw [hinner]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Matrix.one_apply_eq]
          rw [← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
        · intro i' _ hi'
          refine Finset.sum_eq_zero (fun l _ => Finset.sum_eq_zero (fun r _ => ?_))
          have h0 : (Matrix.single i' l (eD r) * Matrix.single l i' (fD r)) i i = 0 := by
            simp only [Matrix.mul_apply, Matrix.single]
            exact Finset.sum_eq_zero (fun m _ => by simp [hi'])
          rw [h0, smul_zero]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · simp only [Matrix.one_apply_ne hij]
        refine Finset.sum_eq_zero (fun i' _ => Finset.sum_eq_zero (fun l _ =>
          Finset.sum_eq_zero (fun r _ => ?_)))
        have h0 : (Matrix.single i' l (eD r) * Matrix.single l i' (fD r)) i j = 0 := by
          simp only [Matrix.mul_apply, Matrix.single]
          refine Finset.sum_eq_zero (fun m _ => ?_)
          by_cases h1 : i' = i
          · subst h1; simp [hij]
          · simp [h1]
        rw [h0, smul_zero]
    have hmulA : ∀ p : (Fin d × Fin d) × Fin s, A * eFun p * fFun p = A * (eFun p * fFun p) :=
      fun p => mul_assoc A (eFun p) (fFun p)
    simp_rw [hmulA, ← Finset.mul_sum, hcas, mul_one]

/-! ### Part 4: Grouping factors in a finite product of real matrix algebras -/

private lemma group_real_factors {m : ℕ} (D : Fin m → Type) (d : Fin m → ℕ)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra ℝ (D i)] [∀ i, FiniteDimensional ℝ (D i)] :
    ∃ (a b c : ℕ) (p : Fin a → ℕ) (q : Fin b → ℕ) (r : Fin c → ℕ),
      Nonempty ((Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) ≃ₐ[ℝ]
        (Π i, Matrix (Fin (p i)) (Fin (p i)) ℝ) ×
        (Π i, Matrix (Fin (q i)) (Fin (q i)) ℂ) ×
        (Π i, Matrix (Fin (r i)) (Fin (r i)) (Quaternion ℝ))) := by
  induction m with
  | zero =>
    refine ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, ⟨?_⟩⟩
    exact
        { toFun := fun _ => (fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i)
          invFun := fun _ i => Fin.elim0 i
          left_inv := fun x => Subsingleton.elim _ x
          right_inv := fun x => Subsingleton.elim _ x
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_add' := fun _ _ => Subsingleton.elim _ _
          commutes' := fun _ => Subsingleton.elim _ _ }
  | succ m ih =>
    obtain ⟨a, b, c, p, q, r, ⟨eTail⟩⟩ := ih (fun j => D j.succ) (fun j => d j.succ)
    let splitHead : (Π i : Fin (m + 1), Matrix (Fin (d i)) (Fin (d i)) (D i)) ≃ₐ[ℝ]
        Matrix (Fin (d 0)) (Fin (d 0)) (D 0) ×
        (Π j : Fin m, Matrix (Fin (d j.succ)) (Fin (d j.succ)) (D j.succ)) :=
      { toFun := fun x => (x 0, fun j => x j.succ)
        invFun := fun y => Fin.cons y.1 y.2
        left_inv := fun x => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    rcases frobenius_real_divisionRing (D 0) with h0 | h0 | h0
    · rcases h0 with ⟨e0⟩
      let p' : Fin (a + 1) → ℕ := Fin.cons (d 0) p
      let eMat : Matrix (Fin (d 0)) (Fin (d 0)) (D 0) ≃ₐ[ℝ] Matrix (Fin (d 0)) (Fin (d 0)) ℝ :=
        AlgEquiv.mapMatrix e0
      let step1 := splitHead.trans (AlgEquiv.prodCongr eMat eTail)
      let regroup : (Matrix (Fin (d 0)) (Fin (d 0)) ℝ ×
          ((Π i : Fin a, Matrix (Fin (p i)) (Fin (p i)) ℝ) ×
           (Π i : Fin b, Matrix (Fin (q i)) (Fin (q i)) ℂ) ×
           (Π i : Fin c, Matrix (Fin (r i)) (Fin (r i)) (Quaternion ℝ)))) ≃ₐ[ℝ]
          ((Π i : Fin (a + 1), Matrix (Fin (p' i)) (Fin (p' i)) ℝ) ×
           (Π i : Fin b, Matrix (Fin (q i)) (Fin (q i)) ℂ) ×
           (Π i : Fin c, Matrix (Fin (r i)) (Fin (r i)) (Quaternion ℝ))) :=
        { toFun := fun x => (Fin.cons x.1 x.2.1, x.2.2.1, x.2.2.2)
          invFun := fun y => (y.1 0, (fun j => y.1 j.succ), y.2.1, y.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨y1, y2, y3⟩ => by
            refine Prod.ext ?_ rfl
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          map_mul' := fun x y => by
            refine Prod.ext ?_ rfl
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          map_add' := fun x y => by
            refine Prod.ext ?_ rfl
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          commutes' := fun s => by
            refine Prod.ext ?_ rfl
            funext i; refine Fin.cases rfl (fun _ => rfl) i }
      exact ⟨a + 1, b, c, p', q, r, ⟨step1.trans regroup⟩⟩
    · rcases h0 with ⟨e0⟩
      let q' : Fin (b + 1) → ℕ := Fin.cons (d 0) q
      let eMat : Matrix (Fin (d 0)) (Fin (d 0)) (D 0) ≃ₐ[ℝ] Matrix (Fin (d 0)) (Fin (d 0)) ℂ :=
        AlgEquiv.mapMatrix e0
      let step1 := splitHead.trans (AlgEquiv.prodCongr eMat eTail)
      let regroup : (Matrix (Fin (d 0)) (Fin (d 0)) ℂ ×
          ((Π i : Fin a, Matrix (Fin (p i)) (Fin (p i)) ℝ) ×
           (Π i : Fin b, Matrix (Fin (q i)) (Fin (q i)) ℂ) ×
           (Π i : Fin c, Matrix (Fin (r i)) (Fin (r i)) (Quaternion ℝ)))) ≃ₐ[ℝ]
          ((Π i : Fin a, Matrix (Fin (p i)) (Fin (p i)) ℝ) ×
           (Π i : Fin (b + 1), Matrix (Fin (q' i)) (Fin (q' i)) ℂ) ×
           (Π i : Fin c, Matrix (Fin (r i)) (Fin (r i)) (Quaternion ℝ))) :=
        { toFun := fun x => (x.2.1, Fin.cons x.1 x.2.2.1, x.2.2.2)
          invFun := fun y => (y.2.1 0, y.1, (fun j => y.2.1 j.succ), y.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨y1, y2, y3⟩ => by
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          map_mul' := fun x y => by
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          map_add' := fun x y => by
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          commutes' := fun s => by
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            funext i; refine Fin.cases rfl (fun _ => rfl) i }
      exact ⟨a, b + 1, c, p, q', r, ⟨step1.trans regroup⟩⟩
    · rcases h0 with ⟨e0⟩
      let r' : Fin (c + 1) → ℕ := Fin.cons (d 0) r
      let eMat : Matrix (Fin (d 0)) (Fin (d 0)) (D 0) ≃ₐ[ℝ]
          Matrix (Fin (d 0)) (Fin (d 0)) (Quaternion ℝ) := AlgEquiv.mapMatrix e0
      let step1 := splitHead.trans (AlgEquiv.prodCongr eMat eTail)
      let regroup : (Matrix (Fin (d 0)) (Fin (d 0)) (Quaternion ℝ) ×
          ((Π i : Fin a, Matrix (Fin (p i)) (Fin (p i)) ℝ) ×
           (Π i : Fin b, Matrix (Fin (q i)) (Fin (q i)) ℂ) ×
           (Π i : Fin c, Matrix (Fin (r i)) (Fin (r i)) (Quaternion ℝ)))) ≃ₐ[ℝ]
          ((Π i : Fin a, Matrix (Fin (p i)) (Fin (p i)) ℝ) ×
           (Π i : Fin b, Matrix (Fin (q i)) (Fin (q i)) ℂ) ×
           (Π i : Fin (c + 1), Matrix (Fin (r' i)) (Fin (r' i)) (Quaternion ℝ))) :=
        { toFun := fun x => (x.2.1, x.2.2.1, Fin.cons x.1 x.2.2.2)
          invFun := fun y => (y.2.2 0, y.1, y.2.1, fun j => y.2.2 j.succ)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨y1, y2, y3⟩ => by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          map_mul' := fun x y => by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          map_add' := fun x y => by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          commutes' := fun s => by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            funext i; refine Fin.cases rfl (fun _ => rfl) i }
      exact ⟨a, b, c + 1, p, q, r', ⟨step1.trans regroup⟩⟩

/-! ### Part 5: Main theorem -/

private theorem main_proof : type_of% @OMA.S_mo_378122.main := by
  refine ⟨?_, ?_⟩
  · intro A _ _ _
    constructor
    · intro hSSF
      have : IsSemisimpleRing A := isSemisimpleRing_of_isSSF hSSF
      obtain ⟨m, D, d, _, _, _, _, ⟨eAW⟩⟩ :=
        IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite ℝ A
      obtain ⟨a, b, c, p, q, r, ⟨eGrp⟩⟩ := group_real_factors D d
      exact ⟨a, b, c, p, q, r, ⟨eAW.trans eGrp⟩⟩
    · rintro ⟨a, b, c, p, q, r, ⟨e⟩⟩
      refine isSSF_of_isSSF1 (isSSF1_of_algEquiv e ?_)
      refine isSSF1_prod ?_ (isSSF1_prod ?_ ?_)
      · exact isSSF1_pi_fin ℝ a (fun i => Matrix (Fin (p i)) (Fin (p i)) ℝ)
          (fun i => isSSF1_matrix (isSSF1_self ℝ) (p i))
      · exact isSSF1_pi_fin ℝ b (fun i => Matrix (Fin (q i)) (Fin (q i)) ℂ)
          (fun i => isSSF1_matrix isSSF1_real_complex (q i))
      · exact isSSF1_pi_fin ℝ c (fun i => Matrix (Fin (r i)) (Fin (r i)) (Quaternion ℝ))
          (fun i => isSSF1_matrix isSSF1_real_quaternion (r i))
  · intro A _ _ _
    constructor
    · intro hSSF
      have : IsSemisimpleRing A := isSemisimpleRing_of_isSSF hSSF
      obtain ⟨n, d, _, ⟨e⟩⟩ :=
        IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
      exact ⟨n, d, ⟨e⟩⟩
    · rintro ⟨n, d, ⟨e⟩⟩
      refine isSSF_of_isSSF1 (isSSF1_of_algEquiv e ?_)
      exact isSSF1_pi_fin ℂ n (fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ)
        (fun i => isSSF1_matrix (isSSF1_self ℂ) (d i))

end OMA_mo_378122

theorem OMA.solution : type_of% @OMA.S_mo_378122.main := OMA_mo_378122.main_proof
