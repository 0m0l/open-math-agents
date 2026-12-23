import OMAStatements.S_mo_241744

namespace OMA.P_mo_241744

open scoped BigOperators
open Polynomial OMA.S_mo_241744

private theorem quadratic_degree (a b c : ℂ) :
    (quadratic a b c).natDegree ≤ 2 := by
  unfold quadratic
  apply natDegree_add_le_of_degree_le _ (by simp)
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  · exact (natDegree_C_mul_le _ _).trans (by simp)

private theorem productVariation_degree {k : ℕ} (p : Fin k → Polynomial ℂ)
    (hp : ∀ i, (p i).natDegree ≤ 2) {z dz : Polynomial ℂ}
    (hz : z.natDegree ≤ 2) (hdz : dz.natDegree ≤ 2) :
    (productVariation p z dz).natDegree ≤ 2 * k := by
  unfold productVariation
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin k, 2 := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · exact hdz
      · exact (natDegree_sub_le _ _).trans (max_le hz (hp j))
    _ = 2 * k := by simp [Nat.mul_comm]

private theorem linearized_section {k : ℕ} (hk : 0 < k) {x y Q : Polynomial ℂ}
    (hx : x.natDegree = k) (hy : y.natDegree = k) (hxy : IsCoprime x y)
    (hQ : Q.natDegree ≤ 2 * k) (dA : ℂ) :
    ∃! dxy : Polynomial ℂ × Polynomial ℂ,
      dxy.1.natDegree ≤ k ∧ dxy.2.natDegree ≤ k ∧ dxy.1.coeff k = dA ∧
      y * dxy.1 + x * dxy.2 = Q := by
  have hxdeg : x.natDegree ≠ 0 := hx.trans_ne hk.ne'
  have hx0 : x ≠ 0 := fun h => hxdeg (by simp [h])
  have hlead : x.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hx0
  have hxcoeff : x.coeff k = x.leadingCoeff := by rw [leadingCoeff, hx]
  have hrel := hxy.isRelPrime
  obtain ⟨s, v, hbez⟩ := hxy
  -- Reduce the Bezout solution modulo x, then set the leading coefficient.
  let w := (v * Q) % x
  let q := (v * Q) / x
  let L := C (dA / x.leadingCoeff)
  let dx := w + L * x
  let dy := s * Q + y * (q - L)
  have hw : w.natDegree < k := hx ▸ natDegree_mod_lt (v * Q) hxdeg
  have hmod : w + x * q = v * Q := EuclideanDomain.mod_add_div _ _
  have hdx : dx.natDegree ≤ k :=
    natDegree_add_le_of_degree_le hw.le ((natDegree_C_mul_le _ _).trans hx.le)
  have hdxcoeff : dx.coeff k = dA := by
    simp only [dx, L, coeff_add, coeff_eq_zero_of_natDegree_lt hw, zero_add,
      coeff_C_mul, hxcoeff, div_mul_cancel₀ _ hlead]
  have hsolve : y * dx + x * dy = Q := by
    dsimp only [dx, dy]
    linear_combination y * hmod + Q * hbez
  have hdy : dy.natDegree ≤ k := by
    by_cases h : dy = 0
    · simp [h]
    have hmul : x * dy = Q - y * dx := by linear_combination hsolve
    have hbound : (x * dy).natDegree ≤ 2 * k := by
      rw [hmul]
      exact (natDegree_sub_le _ _).trans (max_le hQ
        (natDegree_mul_le.trans (by omega)))
    rw [natDegree_mul hx0 h, hx] at hbound
    omega
  refine ⟨(dx, dy), ⟨hdx, hdy, hdxcoeff, hsolve⟩, ?_⟩
  rintro ⟨u, v'⟩ ⟨hu, -, hucoeff, huv⟩
  change u.natDegree ≤ k at hu
  change u.coeff k = dA at hucoeff
  change y * u + x * v' = Q at huv
  have hdiff : y * (u - dx) = x * (dy - v') := by
    linear_combination huv - hsolve
  have hdvd : x ∣ u - dx := hrel.dvd_of_dvd_mul_left ⟨dy - v', hdiff⟩
  -- The difference is divisible by x and its coefficient at degree k is zero.
  have heq : u = dx := by
    apply sub_eq_zero.mp
    by_contra hne
    have hlow := natDegree_le_of_dvd hdvd hne
    have hhigh := (natDegree_sub_le u dx).trans (max_le hu hdx)
    have hdeg : (u - dx).natDegree = k := by omega
    have hlead' : (u - dx).leadingCoeff = 0 := by
      simp [leadingCoeff, hdeg, hucoeff, hdxcoeff]
    exact (leadingCoeff_ne_zero.mpr hne) hlead'
  have heq' : v' = dy := by
    apply mul_left_cancel₀ hx0
    rw [heq] at huv
    exact add_left_cancel (huv.trans hsolve.symm)
  exact Prod.ext heq heq'

private theorem normSq_derivative {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => Complex.normSq (f s))
      (2 * ((f t).re * f'.re + (f t).im * f'.im)) t := by
  have hr : HasDerivAt (fun s => (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hi : HasDerivAt (fun s => (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  simpa only [Complex.normSq_apply, Pi.add_def, Pi.mul_def] using!
    ((hr.mul hr).add (hi.mul hi)).congr_deriv (by ring)

private theorem product_derivative {k : ℕ} {f : Fin k → ℝ → ℝ}
    {d : Fin k → ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (f i) (d i) t) (hn : ∀ i, f i t ≠ 0) :
    HasDerivAt (fun s => ∏ i : Fin k, f i s)
      ((∏ i : Fin k, f i t) * (∑ i : Fin k, d i / f i t)) t := by
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hf i)
  apply hp.congr_deriv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_eq_mul, ← Finset.prod_erase_mul _ _ hi, mul_assoc]
  congr 1
  field_simp [hn i]

private theorem factor_identity (r d n q db : ℝ) (hd : d ≠ 0) (hf : r + d ≠ 0)
    (hn : n ≠ 0) (hsq : d ^ 2 = r ^ 2 + n) :
    (db + (r * db + q) / d) / (r + d) = db / d + ((d - r) / d) * (q / n) := by
  have hquot : (d - r) / n = 1 / (r + d) := by
    apply (div_eq_div_iff hn hf).2
    nlinarith only [hsq]
  calc
    _ = db / d + q / d / (r + d) := by
      field_simp [hd, hf]
      ring
    _ = db / d + (q / d) * (1 / (r + d)) := by rw [one_div, div_eq_mul_inv (q / d)]
    _ = _ := by
      rw [← hquot]
      simp only [div_eq_mul_inv]
      ring

private theorem real_identity (k : ℕ) (a₀ : Fin k → ℂ) (b₀ : Fin k → ℝ)
    (a A : ℝ → ℂ) (b : ℝ → ℝ) (t : ℝ) (da dA : ℂ) (db : ℝ)
    (ha : HasDerivAt a da t) (hA : HasDerivAt A dA t) (hb : HasDerivAt b db t)
    (haw : ∀ i, a t ≠ a₀ i)
    (hconstraint : ∀ᶠ s in nhds t, Complex.normSq (A s) =
      ∏ i : Fin k, (b s - b₀ i + delta (a s) (a₀ i) (b s) (b₀ i))) :
    let sum := ∑ i : Fin k,
      (db + deriv (fun s => delta (a s) (a₀ i) (b s) (b₀ i)) t) /
        (b t - b₀ i + delta (a t) (a₀ i) (b t) (b₀ i))
    (2 * dA / A t).re = sum ∧
      sum = gamma a₀ b₀ (a t) (b t) * db + (deltaCoefficient a₀ b₀ (a t) (b t) * da).re := by
  let r (i : Fin k) (s : ℝ) := b s - b₀ i
  let w (i : Fin k) (s : ℝ) := a s - a₀ i
  let d (i : Fin k) (s : ℝ) := delta (a s) (a₀ i) (b s) (b₀ i)
  let q (i : Fin k) := (w i t).re * da.re + (w i t).im * da.im
  let d' (i : Fin k) := (r i t * db + q i) / d i t
  let f (i : Fin k) (s : ℝ) := r i s + d i s
  have hn (i : Fin k) : 0 < Complex.normSq (w i t) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr (haw i))
  have hd (i : Fin k) : 0 < d i t := Real.sqrt_pos.2 (by positivity [hn i])
  have hd_sq (i : Fin k) : d i t ^ 2 = r i t ^ 2 + Complex.normSq (w i t) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (hn i).le)
  have hf (i : Fin k) : 0 < f i t := by
    have h : -(d i t) < r i t :=
      Real.neg_sqrt_lt_of_sq_lt (lt_add_of_pos_right _ (hn i))
    dsimp only [f]
    linarith only [h]
  have hdr (i : Fin k) : HasDerivAt (r i) db t := hb.sub_const _
  have hd' (i : Fin k) : HasDerivAt (d i) (d' i) t := by
    have ht := ((hdr i).pow 2).add (normSq_derivative (ha.sub_const (a₀ i)))
    have hs := ht.sqrt (show r i t ^ 2 + Complex.normSq (w i t) ≠ 0 by positivity [hn i])
    apply hs.congr_deriv
    change (_ + 2 * q i) / (2 * d i t) = d' i
    unfold d'
    field_simp [(hd i).ne']
    ring
  have hdf (i : Fin k) : HasDerivAt (f i) (db + d' i) t := (hdr i).add (hd' i)
  have hprod := product_derivative hdf (fun i => (hf i).ne')
  have hnorm := normSq_derivative hA
  have hc : Complex.normSq (A t) = ∏ i : Fin k, f i t :=
    Filter.EventuallyEq.eq_of_nhds hconstraint
  have hnorm0 : Complex.normSq (A t) ≠ 0 := by
    rw [hc]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hf i).ne')
  have hderiv := hnorm.unique (hprod.congr_of_eventuallyEq hconstraint)
  have hfactor (i : Fin k) :
      (db + d' i) / f i t = (1 / d i t) * db +
        (((↑((d i t - r i t) / d i t) : ℂ) / w i t) * da).re := by
    have hre :
        (((↑((d i t - r i t) / d i t) : ℂ) / w i t) * da).re =
          ((d i t - r i t) / d i t) * (q i / Complex.normSq (w i t)) := by
      rw [show ((↑((d i t - r i t) / d i t) : ℂ) / w i t) * da =
          (↑((d i t - r i t) / d i t) : ℂ) * (da / w i t) by
            simp only [div_eq_mul_inv]
            ring]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.div_re, q, add_div]
      ring
    rw [hre, one_div_mul_eq_div]
    exact factor_identity _ _ _ _ _ (hd i).ne' (hf i).ne' (hn i).ne' (hd_sq i)
  let sum := ∑ i : Fin k, (db + deriv (d i) t) / f i t
  change (2 * dA / A t).re = sum ∧ sum = _
  have hsum : sum = ∑ i : Fin k, (db + d' i) / f i t := by
    unfold sum
    exact Finset.sum_congr rfl (fun i _ => by rw [(hd' i).deriv])
  rw [hsum]
  constructor
  · have hreal : (2 * dA / A t).re =
        (2 * ((A t).re * dA.re + (A t).im * dA.im)) / Complex.normSq (A t) := by
      simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero, add_zero]
      ring
    rw [hreal]
    apply (div_eq_iff hnorm0).2
    simpa only [hc, mul_comm (∑ i : Fin k, (db + d' i) / f i t)] using hderiv
  · rw [gamma, deltaCoefficient, Finset.sum_mul, Finset.sum_mul]
    simp only [Complex.re_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hfactor i)

end OMA.P_mo_241744

theorem OMA.solution : type_of% @OMA.S_mo_241744.main := by
  constructor
  · intro k hk p a b c x y hp hx hy hxy _ da db dc dA
    exact OMA.P_mo_241744.linearized_section hk hx hy hxy
      (OMA.P_mo_241744.productVariation_degree p hp
        (OMA.P_mo_241744.quadratic_degree a b c) (OMA.P_mo_241744.quadratic_degree da db dc)) dA
  · exact OMA.P_mo_241744.real_identity
