import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1_H4_R1

-- Credit: @GusEllerm

open Finset MeasureTheory Set
open scoped Topology

namespace DensityMVT

private noncomputable def e (ξ u : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ξ * u : ℝ) : ℂ))

private theorem norm_e (ξ u : ℝ) : ‖e ξ u‖ = 1 := by
  unfold e
  rw [show Complex.I * ((ξ * u : ℝ) : ℂ) = ((ξ * u : ℝ) : ℂ) * Complex.I by ring]
  exact Complex.norm_exp_ofReal_mul_I (ξ * u)

private theorem star_e (ξ u : ℝ) : star (e ξ u) = e (-ξ) u := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

private theorem e_mul_e (ξ₁ ξ₂ u : ℝ) : e ξ₁ u * e ξ₂ u = e (ξ₁ + ξ₂) u := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

private theorem e_add (ξ u v : ℝ) : e ξ (u + v) = e ξ u * e ξ v := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

private theorem cpow_neg_I_eq_e {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n : ℂ) ^ (-(Complex.I * (x : ℂ))) = e (-Real.log n) x := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]
  unfold e
  congr 1
  push_cast; ring

private theorem hasDerivAt_e (ξ u : ℝ) :
    HasDerivAt (fun t : ℝ => e ξ t) (Complex.I * (ξ : ℂ) * e ξ u) u := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((ξ * t : ℝ) : ℂ)) (Complex.I * (ξ : ℂ)) u := by
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hmul := h0.const_mul (Complex.I * (ξ : ℂ))
    simpa [mul_assoc] using hmul
  simpa [e, mul_comm] using h1.cexp

private noncomputable def triInt (L ξ : ℝ) : ℂ :=
  ∫ u in (-L)..L, (((1 - |u| / L : ℝ) : ℂ) * e ξ u)

private theorem triInt_pos_half (L ξ : ℝ) (hL : 0 < L) (hξ : ξ ≠ 0) :
    (∫ u in (0 : ℝ)..L, (((1 - u / L : ℝ) : ℂ) * e ξ u)) =
      -(1 / (Complex.I * (ξ : ℂ))) +
        (1 - e ξ L) / ((L : ℂ) * ((ξ : ℂ) ^ 2)) := by
  let a : ℂ := Complex.I * (ξ : ℂ)
  have ha : a ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  let F : ℝ → ℂ := fun u =>
    (((1 - u / L : ℝ) : ℂ) * e ξ u) / a + e ξ u / ((L : ℂ) * a ^ 2)
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (((1 - u / L : ℝ) : ℂ) * e ξ u) u := by
    intro u
    have hlin : HasDerivAt (fun t : ℝ => ((1 - t / L : ℝ) : ℂ)) (-(1 / (L : ℂ))) u := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ) / (L : ℂ)) (-(1 / (L : ℂ))) u := by
        simpa using (hasDerivAt_const u (1 : ℂ)).fun_sub (h0.div_const (L : ℂ))
      convert h1 using 1
      ext t; push_cast; rfl
    have he := hasDerivAt_e ξ u
    have hp1 : HasDerivAt (fun t => (((1 - t / L : ℝ) : ℂ) * e ξ t) / a)
        (((-(1 / (L : ℂ))) * e ξ u + ((1 - u / L : ℝ) : ℂ) * (a * e ξ u)) / a) u :=
      (hlin.mul he).div_const a
    have hp2 : HasDerivAt (fun t => e ξ t / ((L : ℂ) * a ^ 2))
        ((a * e ξ u) / ((L : ℂ) * a ^ 2)) u :=
      he.div_const ((L : ℂ) * a ^ 2)
    have hsum := hp1.fun_add hp2
    have hdeq : ((-(1 / (L : ℂ))) * e ξ u + ((1 - u / L : ℝ) : ℂ) * (a * e ξ u)) / a +
        (a * e ξ u) / ((L : ℂ) * a ^ 2) = ((1 - u / L : ℝ) : ℂ) * e ξ u := by
      field_simp [ha, hL']
      ring
    exact hdeq ▸ hsum
  have hcont : Continuous (fun u : ℝ => (((1 - u / L : ℝ) : ℂ) * e ξ u)) := by
    unfold e; fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hF_deriv u) (hcont.intervalIntegrable 0 L)
  rw [hint]
  have ha2 : a ^ 2 = -((ξ : ℂ) ^ 2) := by
    dsimp [a]; rw [mul_pow, Complex.I_sq]; ring
  have he0 : e ξ 0 = 1 := by simp [e]
  have h1L : (1 - L / L : ℝ) = 0 := by rw [div_self hL.ne', sub_self]
  dsimp [F]
  rw [h1L, he0, ha2]
  simp only [Complex.ofReal_zero, zero_mul, zero_div, zero_add, zero_div, sub_zero,
    Complex.ofReal_one, one_mul]
  field_simp [ha, hL', hξ']
  ring

private theorem triInt_eq (L ξ : ℝ) (hL : 0 < L) (hξ : ξ ≠ 0) :
    triInt L ξ = (((2 - 2 * Real.cos (ξ * L)) / (L * ξ ^ 2) : ℝ) : ℂ) := by
  have hcont : Continuous (fun u : ℝ => (((1 - |u| / L : ℝ) : ℂ) * e ξ u)) := by
    unfold e; fun_prop
  unfold triInt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-L) 0) (hcont.intervalIntegrable 0 L)]
  have hpos : (∫ u in (0 : ℝ)..L, (((1 - |u| / L : ℝ) : ℂ) * e ξ u)) =
      ∫ u in (0 : ℝ)..L, (((1 - u / L : ℝ) : ℂ) * e ξ u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hL.le] at hu
    rw [abs_of_nonneg hu.1]
  have hneg : (∫ u in (-L)..(0 : ℝ), (((1 - |u| / L : ℝ) : ℂ) * e ξ u)) =
      ∫ v in (0 : ℝ)..L, (((1 - v / L : ℝ) : ℂ) * e (-ξ) v) := by
    have hsub := intervalIntegral.integral_comp_neg
      (f := fun v : ℝ => (((1 - |v| / L : ℝ) : ℂ) * e (-ξ) v)) (a := -L) (b := 0)
    simp only [neg_zero, neg_neg] at hsub
    have hlhs : (∫ u in (-L)..(0 : ℝ), (((1 - |u| / L : ℝ) : ℂ) * e ξ u)) =
        ∫ u in (-L)..(0 : ℝ), (((1 - |-u| / L : ℝ) : ℂ) * e (-ξ) (-u)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [abs_neg]; congr 1; unfold e; congr 1; push_cast; ring
    rw [hlhs, hsub]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hL.le] at hv
    rw [abs_of_nonneg hv.1]
  rw [hpos, hneg, triInt_pos_half L ξ hL hξ, triInt_pos_half L (-ξ) hL (neg_ne_zero.mpr hξ)]
  have hcos : e ξ L + e (-ξ) L = ((2 * Real.cos (ξ * L) : ℝ) : ℂ) := by
    unfold e
    rw [show Complex.I * ((ξ * L : ℝ) : ℂ) = ((ξ * L : ℝ) : ℂ) * Complex.I by ring,
        show Complex.I * ((-ξ * L : ℝ) : ℂ) = -(((ξ * L : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
    have hmul : (Complex.cos ↑(ξ * L) + Complex.sin ↑(ξ * L) * Complex.I) *
        (Complex.cos ↑(ξ * L) - Complex.sin ↑(ξ * L) * Complex.I) = 1 := by
      have hsq : (Complex.cos ↑(ξ * L) + Complex.sin ↑(ξ * L) * Complex.I) *
          (Complex.cos ↑(ξ * L) - Complex.sin ↑(ξ * L) * Complex.I) =
          Complex.cos ↑(ξ * L) ^ 2 - Complex.sin ↑(ξ * L) ^ 2 * Complex.I ^ 2 := by ring
      rw [hsq, Complex.I_sq]
      linear_combination Complex.cos_sq_add_sin_sq (↑(ξ * L) : ℂ)
    have hinv : (Complex.cos ↑(ξ * L) + Complex.sin ↑(ξ * L) * Complex.I)⁻¹ =
        Complex.cos ↑(ξ * L) - Complex.sin ↑(ξ * L) * Complex.I :=
      inv_eq_of_mul_eq_one_right hmul
    rw [hinv]
    rw [show ((2 * Real.cos (ξ * L) : ℝ) : ℂ) = 2 * Complex.cos ((ξ * L : ℝ) : ℂ) by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]]
    ring
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  push_cast
  have hadd : -(1 / (Complex.I * (-↑ξ))) + (1 - e (-ξ) L) / (↑L * (-↑ξ) ^ 2) +
      (-(1 / (Complex.I * ↑ξ)) + (1 - e ξ L) / (↑L * ↑ξ ^ 2)) =
      (2 - (e ξ L + e (-ξ) L)) / (↑L * ↑ξ ^ 2) := by
    field_simp [Complex.I_ne_zero, hL', hξ']
    ring
  rw [hadd, hcos]
  push_cast; ring

private theorem norm_triInt_le_L (L ξ : ℝ) (hL : 0 < L) :
    ‖triInt L ξ‖ ≤ L := by
  unfold triInt
  have h1 : ‖∫ u in (-L)..L, (((1 - |u| / L : ℝ) : ℂ) * e ξ u)‖ ≤
      ∫ u in (-L)..L, ‖(((1 - |u| / L : ℝ) : ℂ) * e ξ u)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have h2 : (∫ u in (-L)..L, ‖(((1 - |u| / L : ℝ) : ℂ) * e ξ u)‖) =
      ∫ u in (-L)..L, (1 - |u| / L) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hnn : 0 ≤ 1 - |u| / L := by
      have : |u| ≤ L := abs_le.mpr hu
      rw [sub_nonneg, div_le_one hL]; exact this
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn]
  have h3 : (∫ u in (-L)..L, (1 - |u| / L)) = L := by
    have hcont : Continuous (fun u : ℝ => 1 - |u| / L) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-L) 0) (hcont.intervalIntegrable 0 L)]
    have ha : (∫ u in (0 : ℝ)..L, (1 - |u| / L)) = L / 2 := by
      have hc : (∫ u in (0 : ℝ)..L, (1 - |u| / L)) = ∫ u in (0 : ℝ)..L, (1 - u / L) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le hL.le] at hu; rw [abs_of_nonneg hu.1]
      rw [hc]
      have hd : ∀ u : ℝ, HasDerivAt (fun t : ℝ => t - t ^ 2 / (2 * L)) (1 - u / L) u := fun u => by
        have h := (hasDerivAt_id u).fun_sub ((hasDerivAt_pow 2 u).div_const (2 * L))
        have hdeq : 1 - (2 : ℝ) * u ^ (2 - 1) / (2 * L) = 1 - u / L := by
          field_simp [hL.ne']; ring
        exact hdeq ▸ h
      have hct : Continuous (fun u : ℝ => 1 - u / L) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hct.intervalIntegrable 0 L)]
      field_simp [hL.ne']; ring
    have hb : (∫ u in (-L)..(0 : ℝ), (1 - |u| / L)) = L / 2 := by
      have hsub := intervalIntegral.integral_comp_neg (f := fun u : ℝ => 1 - |u| / L) (a := -L) (b := 0)
      simp only [neg_zero, neg_neg, abs_neg] at hsub
      rw [hsub, ha]
    linarith
  linarith

private theorem norm_triInt_le_inv_sq (L ξ : ℝ) (hL : 0 < L) (hξ : ξ ≠ 0) :
    ‖triInt L ξ‖ ≤ 4 / (L * ξ ^ 2) := by
  rw [triInt_eq L ξ hL hξ, Complex.norm_real, Real.norm_eq_abs]
  have hden : 0 < L * ξ ^ 2 := mul_pos hL (sq_pos_of_ne_zero hξ)
  have hcos : -1 ≤ Real.cos (ξ * L) ∧ Real.cos (ξ * L) ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [abs_of_nonneg (div_nonneg (by linarith) hden.le)]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

private noncomputable def triBound (L ξ : ℝ) : ℝ :=
  if ξ = 0 then L else min L (4 / (L * ξ ^ 2))

private theorem triBound_nonneg (L ξ : ℝ) (hL : 0 < L) : 0 ≤ triBound L ξ := by
  unfold triBound
  split_ifs with h
  · exact hL.le
  · exact le_min hL.le (by positivity)

private theorem triBound_neg (L ξ : ℝ) : triBound L (-ξ) = triBound L ξ := by
  unfold triBound
  simp [neg_eq_zero]

private theorem norm_triInt_le_triBound (L ξ : ℝ) (hL : 0 < L) :
    ‖triInt L ξ‖ ≤ triBound L ξ := by
  unfold triBound
  split_ifs with h
  · exact norm_triInt_le_L L ξ hL
  · exact le_min (norm_triInt_le_L L ξ hL) (norm_triInt_le_inv_sq L ξ hL h)

private theorem sum_inv_sq_tail (K M : ℕ) :
    ∑ k ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / ((K : ℝ) + 1) := by
  have htele : ∀ k ∈ Finset.Icc (K + 1) M,
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    intro k hk
    have hk1 : 1 ≤ k := by
      have := (Finset.mem_Icc.mp hk).1; omega
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have h1 : 2 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 2 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp [hk_pos.ne', hk1_pos.ne']; ring
    rw [h1, div_le_div_iff₀ (sq_pos_of_pos hk_pos) (mul_pos hk_pos hk1_pos)]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  have hsum1 : ∑ k ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (k : ℝ) ^ 2 ≤
      2 * ∑ k ∈ Finset.Icc (K + 1) M, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum htele
  have hsum2 : ∑ k ∈ Finset.Icc (K + 1) M, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) ≤
      1 / ((K : ℝ) + 1) := by
    by_cases hKM : K + 1 ≤ M
    · have hrec : ∀ m : ℕ, K + 1 ≤ m →
          ∑ k ∈ Finset.Icc (K + 1) m, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
            1 / ((K : ℝ) + 1) - 1 / ((m : ℝ) + 1) := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ih =>
          intro h
          by_cases hm : K + 1 = m + 1
          · rw [← hm, Finset.Icc_self, Finset.sum_singleton]; push_cast; ring
          · have hle : K + 1 ≤ m := by omega
            have hsplit : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hle]
            push_cast; ring
      rw [hrec M hKM]
      have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
      linarith
    · have hemp : Finset.Icc (K + 1) M = ∅ := Finset.Icc_eq_empty hKM
      rw [hemp, Finset.sum_empty]
      positivity
  have h2eq : 2 * (1 / ((K : ℝ) + 1)) = 2 / ((K : ℝ) + 1) := by ring
  linarith

private theorem row_sum_triBound {N : ℕ} (hN : 1 ≤ N) {L : ℝ} (hL : 0 < L)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    ∑ m ∈ Finset.Icc 1 N, triBound L (Real.log n - Real.log m) ≤ L + 18 * (N : ℝ) := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_lb : ∀ m ∈ Finset.Icc 1 N, m ≠ n →
      ((Nat.dist n m : ℕ) : ℝ) / (N : ℝ) ≤ |Real.log n - Real.log m| := by
    intro m hm hmn
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hdist : ((Nat.dist n m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
        rw [Nat.dist_eq_sub_of_le_right hlt.le, Nat.cast_sub hlt.le]
      rw [hdist, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm_pos (by exact_mod_cast hlt.le))),
        ← Real.log_div hn_pos.ne' hm_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hm_pos)
      rw [inv_div] at h1
      have h2 : ((n : ℝ) - m) / N ≤ 1 - (m : ℝ) / n := by
        rw [show 1 - (m : ℝ) / n = ((n : ℝ) - m) / n by field_simp [hn_pos.ne']]
        exact div_le_div_of_nonneg_left
          (by have hle : (m : ℝ) ≤ n := by exact_mod_cast hlt.le
              linarith)
          hn_pos (by exact_mod_cast hnN)
      linarith
    · have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hdist : ((Nat.dist n m : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := by
        rw [Nat.dist_eq_sub_of_le hgt.le, Nat.cast_sub hgt.le]
      rw [hdist, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn_pos (by exact_mod_cast hgt.le))),
        ← Real.log_div hm_pos.ne' hn_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm_pos hn_pos)
      rw [inv_div] at h1
      have h2 : ((m : ℝ) - n) / N ≤ 1 - (n : ℝ) / m := by
        rw [show 1 - (n : ℝ) / m = ((m : ℝ) - n) / m by field_simp [hm_pos.ne']]
        exact div_le_div_of_nonneg_left
          (by have hle : (n : ℝ) ≤ m := by exact_mod_cast hgt.le
              linarith)
          hm_pos (by exact_mod_cast hmN)
      linarith
  have hterm_le : ∀ m ∈ Finset.Icc 1 N, m ≠ n →
      triBound L (Real.log n - Real.log m) ≤
        min L (4 * (N : ℝ) ^ 2 / (L * ((Nat.dist n m : ℕ) : ℝ) ^ 2)) := by
    intro m hm hmn
    have hlb := hlog_lb m hm hmn
    have hd_pos : (0 : ℝ) < (Nat.dist n m : ℕ) := by
      have : 0 < Nat.dist n m := Nat.dist_pos_of_ne hmn.symm
      exact_mod_cast this
    have hxi_ne : Real.log n - Real.log m ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hlb
      have : (0 : ℝ) < (Nat.dist n m : ℝ) / N := div_pos hd_pos hN_pos
      linarith
    unfold triBound
    rw [if_neg hxi_ne]
    refine min_le_min le_rfl ?_
    have hsq : ((Nat.dist n m : ℝ) / N) ^ 2 ≤ (Real.log n - Real.log m) ^ 2 := by
      rw [← sq_abs (Real.log n - Real.log m)]
      exact pow_le_pow_left₀ (div_nonneg hd_pos.le hN_pos.le) hlb 2
    have hden1 : 0 < L * ((Nat.dist n m : ℝ) / N) ^ 2 :=
      mul_pos hL (sq_pos_of_pos (div_pos hd_pos hN_pos))
    have hdiv : 4 / (L * (Real.log n - Real.log m) ^ 2) ≤
        4 / (L * ((Nat.dist n m : ℝ) / N) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hden1 (mul_le_mul_of_nonneg_left hsq hL.le)
    have heq : 4 / (L * ((Nat.dist n m : ℝ) / N) ^ 2) =
        4 * (N : ℝ) ^ 2 / (L * ((Nat.dist n m : ℝ)) ^ 2) := by
      field_simp [hL.ne', hN_pos.ne', hd_pos.ne']
    linarith
  let K : ℕ := ⌊(N : ℝ) / L⌋₊
  let f : ℕ → ℝ := fun k => min L (4 * (N : ℝ) ^ 2 / (L * (k : ℝ) ^ 2))
  have hf_nn : ∀ k, 0 ≤ f k := fun k => le_min hL.le (by positivity)
  have hsplit_diag : ∑ m ∈ Finset.Icc 1 N, triBound L (Real.log n - Real.log m) =
      L + ∑ m ∈ (Finset.Icc 1 N).erase n, triBound L (Real.log n - Real.log m) := by
    rw [← Finset.add_sum_erase _ _ hn]
    simp [triBound]
  rw [hsplit_diag]
  have hoff : ∑ m ∈ (Finset.Icc 1 N).erase n, triBound L (Real.log n - Real.log m) ≤
      2 * ∑ k ∈ Finset.Icc 1 N, f k := by
    have hle1 : ∑ m ∈ (Finset.Icc 1 N).erase n, triBound L (Real.log n - Real.log m) ≤
        ∑ m ∈ (Finset.Icc 1 N).erase n, f (Nat.dist n m) :=
      Finset.sum_le_sum fun m hm =>
        hterm_le m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)
    let S_lt := ((Finset.Icc 1 N).erase n).filter (· < n)
    let S_gt := ((Finset.Icc 1 N).erase n).filter (n < ·)
    have hunion : (Finset.Icc 1 N).erase n = S_lt ∪ S_gt := by
      ext m
      simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro h; rcases lt_or_gt_of_ne h.1 with h1 | h1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h1⟩]
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun m h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
    have hsum_lt : ∑ m ∈ S_lt, f (Nat.dist n m) ≤ ∑ k ∈ Finset.Icc 1 N, f k := by
      have hinj : Set.InjOn (fun m => Nat.dist n m) (S_lt : Set ℕ) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        rw [Nat.dist_eq_sub_of_le_right ha'.le, Nat.dist_eq_sub_of_le_right hb'.le] at hab
        omega
      have hsub : S_lt.image (fun m => Nat.dist n m) ⊆ Finset.Icc 1 N := by
        intro k hk
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
        have hm1 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)).1
        have hlt := (Finset.mem_filter.mp hm).2
        rw [Finset.mem_Icc, Nat.dist_eq_sub_of_le_right hlt.le]
        omega
      rw [← Finset.sum_image (f := f) (g := fun m => Nat.dist n m) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hf_nn k
    have hsum_gt : ∑ m ∈ S_gt, f (Nat.dist n m) ≤ ∑ k ∈ Finset.Icc 1 N, f k := by
      have hinj : Set.InjOn (fun m => Nat.dist n m) (S_gt : Set ℕ) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        rw [Nat.dist_eq_sub_of_le ha'.le, Nat.dist_eq_sub_of_le hb'.le] at hab
        omega
      have hsub : S_gt.image (fun m => Nat.dist n m) ⊆ Finset.Icc 1 N := by
        intro k hk
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
        have hm2 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)).2
        have hgt := (Finset.mem_filter.mp hm).2
        rw [Finset.mem_Icc, Nat.dist_eq_sub_of_le hgt.le]
        omega
      rw [← Finset.sum_image (f := f) (g := fun m => Nat.dist n m) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hf_nn k
    have hsum_u : ∑ m ∈ (Finset.Icc 1 N).erase n, f (Nat.dist n m) =
        (∑ m ∈ S_lt, f (Nat.dist n m)) + ∑ m ∈ S_gt, f (Nat.dist n m) := by
      rw [hunion, Finset.sum_union hdisj]
    linarith
  have hsumf : ∑ k ∈ Finset.Icc 1 N, f k ≤ 9 * (N : ℝ) := by
    have hpart : Finset.Icc 1 N =
        (Finset.Icc 1 N).filter (· ≤ K) ∪ (Finset.Icc 1 N).filter (fun k => ¬ k ≤ K) :=
      (Finset.filter_union_filter_not_eq _ _).symm
    have hdisj : Disjoint ((Finset.Icc 1 N).filter (· ≤ K))
        ((Finset.Icc 1 N).filter (fun k => ¬ k ≤ K)) := Finset.disjoint_filter_filter_not _ _ _
    rw [hpart, Finset.sum_union hdisj]
    have hsmall : ∑ k ∈ (Finset.Icc 1 N).filter (· ≤ K), f k ≤ (N : ℝ) := by
      calc ∑ k ∈ (Finset.Icc 1 N).filter (· ≤ K), f k
          ≤ ∑ _k ∈ (Finset.Icc 1 N).filter (· ≤ K), L :=
            Finset.sum_le_sum fun k _ => min_le_left _ _
        _ = (((Finset.Icc 1 N).filter (· ≤ K)).card : ℝ) * L := by simp
        _ ≤ (K : ℝ) * L := by
            have hsub : (Finset.Icc 1 N).filter (· ≤ K) ⊆ Finset.Icc 1 K := by
              intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
            have hc : ((Finset.Icc 1 N).filter (· ≤ K)).card ≤ K := by
              calc ((Finset.Icc 1 N).filter (· ≤ K)).card ≤ (Finset.Icc 1 K).card :=
                    Finset.card_le_card hsub
                _ = K := by simp
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hL.le
        _ ≤ ((N : ℝ) / L) * L :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hN_pos.le hL.le)) hL.le
        _ = (N : ℝ) := div_mul_cancel₀ _ hL.ne'
    have hlarge : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ k ≤ K), f k ≤ 8 * (N : ℝ) := by
      have hsub : (Finset.Icc 1 N).filter (fun k => ¬ k ≤ K) ⊆ Finset.Icc (K + 1) N := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
      calc ∑ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ k ≤ K), f k
          ≤ ∑ k ∈ Finset.Icc (K + 1) N, f k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hf_nn k
        _ ≤ ∑ k ∈ Finset.Icc (K + 1) N, 4 * (N : ℝ) ^ 2 / (L * (k : ℝ) ^ 2) :=
            Finset.sum_le_sum fun k _ => min_le_right _ _
        _ = (4 * (N : ℝ) ^ 2 / L) * ∑ k ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
        _ ≤ (4 * (N : ℝ) ^ 2 / L) * (2 / ((K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail K N) (by positivity)
        _ ≤ (4 * (N : ℝ) ^ 2 / L) * (2 / ((N : ℝ) / L)) := by
            have hK1 : (N : ℝ) / L < (K : ℝ) + 1 := Nat.lt_floor_add_one _
            have hdiv : 2 / ((K : ℝ) + 1) ≤ 2 / ((N : ℝ) / L) :=
              div_le_div_of_nonneg_left (by norm_num) (div_pos hN_pos hL) hK1.le
            exact mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 8 * (N : ℝ) := by field_simp [hL.ne', hN_pos.ne']; ring
    linarith
  linarith

private theorem continuous_mvt {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℂ) (M L : ℝ) (hL : 0 < L) :
    (∫ t in (M - L / 2)..(M + L / 2),
      ‖∑ n ∈ Finset.Icc 1 N, c n * e (-Real.log n) t‖ ^ 2) ≤
      2 * (L + 18 * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
  let g : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, c n * e (-Real.log n) t
  have hg_cont : Continuous g := by
    dsimp [g]; refine continuous_finsetSum _ fun n _ => ?_; unfold e; fun_prop
  have hshift : (∫ t in (M - L / 2)..(M + L / 2), ‖g t‖ ^ 2) =
      ∫ u in (-L / 2)..(L / 2), ‖g (M + u)‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_add_left (f := fun t => ‖g t‖ ^ 2) M
      (a := -L / 2) (b := L / 2)
    have h1 : M + -L / 2 = M - L / 2 := by ring
    rw [h1] at h
    exact h.symm
  rw [hshift]
  have hweight1 : (∫ u in (-L / 2)..(L / 2), ‖g (M + u)‖ ^ 2) ≤
      2 * ∫ u in (-L / 2)..(L / 2), (1 - |u| / L) * ‖g (M + u)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hci1 : Continuous (fun u : ℝ => ‖g (M + u)‖ ^ 2) := by fun_prop
    have hci2 : Continuous (fun u : ℝ => 2 * ((1 - |u| / L) * ‖g (M + u)‖ ^ 2)) := by fun_prop
    refine intervalIntegral.integral_mono_on (by linarith)
      (hci1.intervalIntegrable _ _) (hci2.intervalIntegrable _ _) fun u hu => ?_
    have habs : |u| ≤ L / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    have h1 : (1 : ℝ) / 2 ≤ 1 - |u| / L := by
      have : |u| / L ≤ 1 / 2 := by rw [div_le_div_iff₀ hL (by norm_num)]; linarith
      linarith
    nlinarith [sq_nonneg ‖g (M + u)‖]
  have hweight2 : (∫ u in (-L / 2)..(L / 2), (1 - |u| / L) * ‖g (M + u)‖ ^ 2) ≤
      ∫ u in (-L)..L, (1 - |u| / L) * ‖g (M + u)‖ ^ 2 := by
    let hfun : ℝ → ℝ := fun u => (1 - |u| / L) * ‖g (M + u)‖ ^ 2
    have hfc : Continuous hfun := by
      dsimp [hfun]; exact (continuous_const.sub (continuous_abs.div_const L)).mul
        ((hg_cont.comp (continuous_const.add continuous_id)).norm.pow 2)
    have hnn : ∀ u ∈ Icc (-L) L, 0 ≤ hfun u := fun u hu => by
      have : |u| ≤ L := abs_le.mpr hu
      have : 0 ≤ 1 - |u| / L := by rw [sub_nonneg, div_le_one hL]; exact this
      dsimp [hfun]; positivity
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable (μ := volume) (-L) (-L / 2))
      (hfc.intervalIntegrable (μ := volume) (-L / 2) (L / 2))
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable (μ := volume) (-L) (L / 2))
      (hfc.intervalIntegrable (μ := volume) (L / 2) L)
    have hleft : 0 ≤ ∫ u in (-L)..(-L / 2), hfun u :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu => hnn u ⟨hu.1, by linarith [hu.2]⟩
    have hright : 0 ≤ ∫ u in (L / 2)..L, hfun u :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu => hnn u ⟨by linarith [hu.1], hu.2⟩
    dsimp [hfun] at hs1 hs2 hleft hright
    linarith
  have hexpand : (∫ u in (-L)..L, (1 - |u| / L) * ‖g (M + u)‖ ^ 2) ≤
      (L + 18 * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    have hI_nn : 0 ≤ ∫ u in (-L)..L, (1 - |u| / L) * ‖g (M + u)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu => by
        have : |u| ≤ L := abs_le.mpr hu
        have : 0 ≤ 1 - |u| / L := by rw [sub_nonneg, div_le_one hL]; exact this
        positivity
    have hC_eq : ((∫ u in (-L)..L, (1 - |u| / L) * ‖g (M + u)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          c m * star (c n) * e (Real.log n - Real.log m) M *
            triInt L (Real.log n - Real.log m) := by
      have hcast : ((∫ u in (-L)..L, (1 - |u| / L) * ‖g (M + u)‖ ^ 2 : ℝ) : ℂ) =
          ∫ u in (-L)..L, (((1 - |u| / L) * ‖g (M + u)‖ ^ 2 : ℝ) : ℂ) := by
        exact (Complex.ofRealCLM.intervalIntegral_comp_comm
          (((continuous_const.sub (continuous_abs.div_const L)).mul
            ((hg_cont.comp (continuous_const.add continuous_id)).norm.pow 2)).intervalIntegrable
            (-L) L)).symm
      rw [hcast]
      have hpt : ∀ u : ℝ, (((1 - |u| / L) * ‖g (M + u)‖ ^ 2 : ℝ) : ℂ) =
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (c m * star (c n) * e (Real.log n - Real.log m) M) *
              (((1 - |u| / L : ℝ) : ℂ) * e (Real.log n - Real.log m) u) := by
        intro u
        have hsq : ((‖g (M + u)‖ ^ 2 : ℝ) : ℂ) = g (M + u) * star (g (M + u)) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_mul, hsq]
        dsimp [g]
        rw [map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_mul, ← Complex.star_def, star_e, neg_neg, e_add, e_add]
        have hM : e (-Real.log m) M * e (Real.log n) M = e (Real.log n - Real.log m) M := by
          rw [e_mul_e]; congr 1; ring
        have hu' : e (-Real.log m) u * e (Real.log n) u = e (Real.log n - Real.log m) u := by
          rw [e_mul_e]; congr 1; ring
        rw [← hM, ← hu']; ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [intervalIntegral.integral_const_mul]; rfl
        · intro n _
          have hct : Continuous (fun u : ℝ => (c m * star (c n) * e (Real.log n - Real.log m) M) *
              (((1 - |u| / L : ℝ) : ℂ) * e (Real.log n - Real.log m) u)) := by
            unfold e; fun_prop
          exact hct.intervalIntegrable (-L) L
      · intro m _
        have hct : Continuous (fun u : ℝ => ∑ n ∈ Finset.Icc 1 N,
            (c m * star (c n) * e (Real.log n - Real.log m) M) *
              (((1 - |u| / L : ℝ) : ℂ) * e (Real.log n - Real.log m) u)) := by
          refine continuous_finsetSum _ fun n _ => ?_; unfold e; fun_prop
        exact hct.intervalIntegrable (-L) L
    have hnorm := congr_arg norm hC_eq
    rw [Complex.norm_real, Real.norm_of_nonneg hI_nn] at hnorm
    rw [hnorm]
    calc ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            c m * star (c n) * e (Real.log n - Real.log m) M *
              triInt L (Real.log n - Real.log m)‖
        ≤ ∑ m ∈ Finset.Icc 1 N, ‖∑ n ∈ Finset.Icc 1 N,
            c m * star (c n) * e (Real.log n - Real.log m) M *
              triInt L (Real.log n - Real.log m)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖c m * star (c n) * e (Real.log n - Real.log m) M *
              triInt L (Real.log n - Real.log m)‖ :=
          Finset.sum_le_sum fun m _ => norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ((‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2) * triBound L (Real.log n - Real.log m) := by
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_star, norm_e, mul_one]
          have h1 : ‖c m‖ * ‖c n‖ ≤ (‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖c m‖ - ‖c n‖)]
          have h2 := norm_triInt_le_triBound L (Real.log n - Real.log m) hL
          have h3 := triBound_nonneg L (Real.log n - Real.log m) hL
          calc ‖c m‖ * ‖c n‖ * ‖triInt L (Real.log n - Real.log m)‖
              ≤ ‖c m‖ * ‖c n‖ * triBound L (Real.log n - Real.log m) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ ((‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2) * triBound L (Real.log n - Real.log m) :=
                mul_le_mul_of_nonneg_right h1 h3
      _ = ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 *
            ∑ m ∈ Finset.Icc 1 N, triBound L (Real.log n - Real.log m) := by
          simp_rw [add_div, add_mul, Finset.sum_add_distrib]
          have h1 : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              ‖c m‖ ^ 2 / 2 * triBound L (Real.log n - Real.log m)) =
              ∑ n ∈ Finset.Icc 1 N, (‖c n‖ ^ 2 / 2) *
                ∑ m ∈ Finset.Icc 1 N, triBound L (Real.log n - Real.log m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← triBound_neg, neg_sub]
          have h2 : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              ‖c n‖ ^ 2 / 2 * triBound L (Real.log n - Real.log m)) =
              ∑ n ∈ Finset.Icc 1 N, (‖c n‖ ^ 2 / 2) *
                ∑ m ∈ Finset.Icc 1 N, triBound L (Real.log n - Real.log m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← Finset.mul_sum]
          rw [h1, h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 * (L + 18 * (N : ℝ)) :=
          Finset.sum_le_sum fun n hn =>
            mul_le_mul_of_nonneg_left (row_sum_triBound hN hL hn) (sq_nonneg _)
      _ = (L + 18 * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => mul_comm _ _
  linarith

private theorem sobolev_point {f f' : ℝ → ℂ} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hf'c : Continuous f') (x δ α : ℝ) (hδ : 0 < δ) (hα : 0 < α) :
    ‖f x‖ ^ 2 ≤
      (1 / (2 * δ) + α) * (∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2) +
      α⁻¹ * (∫ t in (x - δ)..(x + δ), ‖f' t‖ ^ 2) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt
  have hsq_deriv : ∀ u : ℝ, HasDerivAt (fun t : ℝ => ‖f t‖ ^ 2)
      (2 * ((f u).re * (f' u).re + (f u).im * (f' u).im)) u := by
    intro u
    have hre : HasDerivAt (fun t : ℝ => (f t).re) (f' u).re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hf u)
    have him : HasDerivAt (fun t : ℝ => (f t).im) (f' u).im u :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hf u)
    have hnorm : (fun t : ℝ => ‖f t‖ ^ 2) = fun t : ℝ => (f t).re * (f t).re + (f t).im * (f t).im := by
      ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hnorm]
    have hsum := (hre.mul hre).add (him.mul him)
    have hderiv_eq : (f' u).re * (f u).re + (f u).re * (f' u).re +
        ((f' u).im * (f u).im + (f u).im * (f' u).im) =
        2 * ((f u).re * (f' u).re + (f u).im * (f' u).im) := by ring
    exact hderiv_eq ▸ hsum
  let g : ℝ → ℝ := fun u => α * ‖f u‖ ^ 2 + α⁻¹ * ‖f' u‖ ^ 2
  have hgc : Continuous g := by
    dsimp [g]; exact (continuous_const.mul (hfc.norm.pow 2)).add
      (continuous_const.mul (hf'c.norm.pow 2))
  have hg_nn : ∀ u, 0 ≤ g u := fun u => by dsimp [g]; positivity
  have hpt : ∀ t ∈ Icc (x - δ) (x + δ),
      ‖f x‖ ^ 2 ≤ ‖f t‖ ^ 2 + ∫ u in (x - δ)..(x + δ), g u := by
    intro t ht
    have hderiv_c : Continuous (fun u => 2 * ((f u).re * (f' u).re + (f u).im * (f' u).im)) := by
      have h1 : Continuous (fun u => (f u).re) := Complex.continuous_re.comp hfc
      have h2 : Continuous (fun u => (f' u).re) := Complex.continuous_re.comp hf'c
      have h3 : Continuous (fun u => (f u).im) := Complex.continuous_im.comp hfc
      have h4 : Continuous (fun u => (f' u).im) := Complex.continuous_im.comp hf'c
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hsq_deriv u) (hderiv_c.intervalIntegrable t x)
    have hbd_deriv : ∀ u, |2 * ((f u).re * (f' u).re + (f u).im * (f' u).im)| ≤ g u := by
      intro u
      have hfsq : ‖f u‖ ^ 2 = (f u).re ^ 2 + (f u).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hf'sq : ‖f' u‖ ^ 2 = (f' u).re ^ 2 + (f' u).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      dsimp [g]
      rw [hfsq, hf'sq, abs_le]
      have hmul : α * α⁻¹ = 1 := mul_inv_cancel₀ hα.ne'
      have h1 : 0 ≤ (α * (f u).re - (f' u).re) ^ 2 + (α * (f u).im - (f' u).im) ^ 2 := by positivity
      have h2 : 0 ≤ (α * (f u).re + (f' u).re) ^ 2 + (α * (f u).im + (f' u).im) ^ 2 := by positivity
      constructor
      · have h2' : -(2 * α * ((f u).re * (f' u).re + (f u).im * (f' u).im)) ≤
            α ^ 2 * ((f u).re ^ 2 + (f u).im ^ 2) + ((f' u).re ^ 2 + (f' u).im ^ 2) := by linarith
        have := mul_le_mul_of_nonneg_left h2' (inv_pos.mpr hα).le
        have hL1 : α⁻¹ * -(2 * α * ((f u).re * (f' u).re + (f u).im * (f' u).im)) =
            -(2 * ((f u).re * (f' u).re + (f u).im * (f' u).im)) := by field_simp [hα.ne']
        have hR1 : α⁻¹ * (α ^ 2 * ((f u).re ^ 2 + (f u).im ^ 2) + ((f' u).re ^ 2 + (f' u).im ^ 2)) =
            α * ((f u).re ^ 2 + (f u).im ^ 2) + α⁻¹ * ((f' u).re ^ 2 + (f' u).im ^ 2) := by
          field_simp [hα.ne']
        linarith
      · have h1' : 2 * α * ((f u).re * (f' u).re + (f u).im * (f' u).im) ≤
            α ^ 2 * ((f u).re ^ 2 + (f u).im ^ 2) + ((f' u).re ^ 2 + (f' u).im ^ 2) := by linarith
        have := mul_le_mul_of_nonneg_left h1' (inv_pos.mpr hα).le
        have hL1 : α⁻¹ * (2 * α * ((f u).re * (f' u).re + (f u).im * (f' u).im)) =
            2 * ((f u).re * (f' u).re + (f u).im * (f' u).im) := by field_simp [hα.ne']
        have hR1 : α⁻¹ * (α ^ 2 * ((f u).re ^ 2 + (f u).im ^ 2) + ((f' u).re ^ 2 + (f' u).im ^ 2)) =
            α * ((f u).re ^ 2 + (f u).im ^ 2) + α⁻¹ * ((f' u).re ^ 2 + (f' u).im ^ 2) := by
          field_simp [hα.ne']
        linarith
    have hdiff : ‖f x‖ ^ 2 - ‖f t‖ ^ 2 ≤ ∫ u in (x - δ)..(x + δ), g u := by
      rw [← hftc]
      rcases le_total t x with htx | hxt
      · have hmono : (∫ u in t..x, 2 * ((f u).re * (f' u).re + (f u).im * (f' u).im)) ≤
            ∫ u in t..x, g u :=
          intervalIntegral.integral_mono_on htx (hderiv_c.intervalIntegrable t x)
            (hgc.intervalIntegrable t x) fun u _ => le_trans (le_abs_self _) (hbd_deriv u)
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hgc.intervalIntegrable (μ := volume) (x - δ) t)
          (hgc.intervalIntegrable (μ := volume) t x)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hgc.intervalIntegrable (μ := volume) (x - δ) x)
          (hgc.intervalIntegrable (μ := volume) x (x + δ))
        have ha : 0 ≤ ∫ u in (x - δ)..t, g u :=
          intervalIntegral.integral_nonneg ht.1 fun u _ => hg_nn u
        have hb : 0 ≤ ∫ u in x..(x + δ), g u :=
          intervalIntegral.integral_nonneg (by linarith) fun u _ => hg_nn u
        linarith
      · rw [intervalIntegral.integral_symm x t]
        have hneg : -(∫ u in x..t, 2 * ((f u).re * (f' u).re + (f u).im * (f' u).im)) =
            ∫ u in x..t, -(2 * ((f u).re * (f' u).re + (f u).im * (f' u).im)) := by
          rw [intervalIntegral.integral_neg]
        have hmono : (∫ u in x..t, -(2 * ((f u).re * (f' u).re + (f u).im * (f' u).im))) ≤
            ∫ u in x..t, g u :=
          intervalIntegral.integral_mono_on hxt (hderiv_c.neg.intervalIntegrable x t)
            (hgc.intervalIntegrable x t) fun u _ => le_trans (neg_le_abs _) (hbd_deriv u)
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hgc.intervalIntegrable (μ := volume) (x - δ) x)
          (hgc.intervalIntegrable (μ := volume) x t)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hgc.intervalIntegrable (μ := volume) (x - δ) t)
          (hgc.intervalIntegrable (μ := volume) t (x + δ))
        have ha : 0 ≤ ∫ u in (x - δ)..x, g u :=
          intervalIntegral.integral_nonneg (by linarith) fun u _ => hg_nn u
        have hb : 0 ≤ ∫ u in t..(x + δ), g u :=
          intervalIntegral.integral_nonneg ht.2 fun u _ => hg_nn u
        linarith
    linarith
  have hfsq_c : Continuous (fun t : ℝ => ‖f t‖ ^ 2) := hfc.norm.pow 2
  have hint_t : (∫ _t in (x - δ)..(x + δ), ‖f x‖ ^ 2) ≤
      ∫ t in (x - δ)..(x + δ), (‖f t‖ ^ 2 + ∫ u in (x - δ)..(x + δ), g u) :=
    intervalIntegral.integral_mono_on (by linarith : x - δ ≤ x + δ)
      (continuous_const.intervalIntegrable (x - δ) (x + δ))
      ((hfsq_c.add continuous_const).intervalIntegrable (x - δ) (x + δ)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hfsq_c.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at hint_t
  have hlen : (x + δ) - (x - δ) = 2 * δ := by ring
  rw [hlen] at hint_t
  have hdiv : ‖f x‖ ^ 2 ≤ (1 / (2 * δ)) * (∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2) +
      ∫ u in (x - δ)..(x + δ), g u := by
    have h2δ : 0 < 2 * δ := by linarith
    have := mul_le_mul_of_nonneg_left hint_t (inv_pos.mpr h2δ).le
    have hL1 : (2 * δ)⁻¹ * (2 * δ * ‖f x‖ ^ 2) = ‖f x‖ ^ 2 := by field_simp [h2δ.ne']
    have hR1 : (2 * δ)⁻¹ * ((∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2) +
        2 * δ * ∫ u in (x - δ)..(x + δ), g u) =
        (1 / (2 * δ)) * (∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2) +
        ∫ u in (x - δ)..(x + δ), g u := by field_simp [h2δ.ne']
    linarith
  have hg_split : (∫ u in (x - δ)..(x + δ), g u) =
      α * (∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2) +
      α⁻¹ * (∫ t in (x - δ)..(x + δ), ‖f' t‖ ^ 2) := by
    have hf'sq_c : Continuous (fun t : ℝ => ‖f' t‖ ^ 2) := hf'c.norm.pow 2
    have h1 : IntervalIntegrable (fun u : ℝ => α * ‖f u‖ ^ 2) volume (x - δ) (x + δ) :=
      (continuous_const.mul hfsq_c).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun u : ℝ => α⁻¹ * ‖f' u‖ ^ 2) volume (x - δ) (x + δ) :=
      (continuous_const.mul hf'sq_c).intervalIntegrable _ _
    dsimp [g]
    rw [intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

private theorem sum_disjoint_integrals {h : ℝ → ℝ} (hc : Continuous h) (hnn : ∀ t, 0 ≤ h t)
    {T₀ T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {P : Finset ℝ}
    (hP : ∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) :
    ∑ x ∈ P, (∫ t in (x - δ)..(x + δ), h t) ≤
      ∫ t in (T₀ - 1 / 2)..(T₀ + T + 1 / 2), h t := by
  have h1 : ∀ x ∈ P, (∫ t in (x - δ)..(x + δ), h t) = ∫ t in Ioc (x - δ) (x + δ), h t :=
    fun x _ => intervalIntegral.integral_of_le (by linarith)
  rw [Finset.sum_congr rfl h1]
  have hdisj : (P : Set ℝ).PairwiseDisjoint (fun x => Ioc (x - δ) (x + δ)) := by
    intro x hx y hy hxy
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have hsep' := hsep x hx y hy hxy
    rcases le_or_gt x y with hle | hgt
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsep'
      linarith [ht1.2, ht2.1]
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hsep'
      linarith [ht1.1, ht2.2]
  have hmeas : ∀ x ∈ P, MeasurableSet (Ioc (x - δ) (x + δ)) := fun _ _ => measurableSet_Ioc
  have hint_sub : ∀ x ∈ P, IntegrableOn h (Ioc (x - δ) (x + δ)) volume :=
    fun x _ => hc.integrableOn_Ioc
  rw [← MeasureTheory.integral_biUnion_finset P hmeas hdisj hint_sub]
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsub : (⋃ x ∈ P, Ioc (x - δ) (x + δ)) ⊆ Ioc (T₀ - 1 / 2) (T₀ + T + 1 / 2) := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨x, hx, ht1, ht2⟩ := ht
    exact ⟨by linarith [(hP x hx).1], by linarith [(hP x hx).2]⟩
  exact MeasureTheory.setIntegral_mono_set hc.integrableOn_Ioc
    (Filter.Eventually.of_forall hnn) hsub.eventuallyLE

end DensityMVT

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1_H4_R1.H2 := by
  refine ⟨144, by norm_num, ?_⟩
  intro N b T₀ T P hT hP hsep
  by_cases hN : N = 0
  · subst hN
    simp
  have hN1 : 1 ≤ N := by omega
  let α : ℝ := Real.log ((N : ℝ) + 2)
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hα_gt : (1 : ℝ) / 2 < α := by
    dsimp [α]
    have h2le : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    exact lt_of_lt_of_le hlog2_gt (Real.log_le_log (by norm_num) h2le)
  have hα_pos : 0 < α := by linarith
  let δ : ℝ := min (1 / 2) (1 / (2 * α))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hinv_2δ : 1 / (2 * δ) ≤ 2 * α := by
    dsimp [δ]
    rcases le_total (1 / 2 : ℝ) (1 / (2 * α)) with hle | hle
    · rw [min_eq_left hle]
      have : 1 / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
      rw [this]; linarith
    · rw [min_eq_right hle]
      have : 1 / (2 * (1 / (2 * α))) = α := by field_simp [hα_pos.ne']
      rw [this]; linarith
  let f : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, b n * DensityMVT.e (-Real.log n) t
  let c' : ℕ → ℂ := fun n => (-(Complex.I * (Real.log n : ℂ))) * b n
  let f' : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, c' n * DensityMVT.e (-Real.log n) t
  have hf_eq : ∀ x : ℝ, (∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * (x : ℂ)))) = f x := by
    intro x
    dsimp [f]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [DensityMVT.cpow_neg_I_eq_e (Finset.mem_Icc.mp hn).1]
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (f' u) u := by
    intro u
    have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 N)
      (A := fun n (t : ℝ) => b n * DensityMVT.e (-Real.log n) t)
      (A' := fun n => (-(Complex.I * (Real.log n : ℂ))) * b n * DensityMVT.e (-Real.log n) u)
      fun n _ => by
        have h := (DensityMVT.hasDerivAt_e (-Real.log n) u).const_mul (b n)
        have heq : b n * (Complex.I * ((-Real.log n : ℝ) : ℂ) * DensityMVT.e (-Real.log n) u) =
            -(Complex.I * (Real.log n : ℂ)) * b n * DensityMVT.e (-Real.log n) u := by
          rw [Complex.ofReal_neg]; ring
        exact heq ▸ h
    exact hsum
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf_deriv u).continuousAt
  have hf'c : Continuous f' := by
    dsimp [f']
    refine continuous_finsetSum _ fun n _ => ?_
    unfold DensityMVT.e; fun_prop
  simp_rw [hf_eq]
  have hsum_sob : ∑ x ∈ P, ‖f x‖ ^ 2 ≤
      (1 / (2 * δ) + α) * (∑ x ∈ P, ∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2) +
      α⁻¹ * (∑ x ∈ P, ∫ t in (x - δ)..(x + δ), ‖f' t‖ ^ 2) := by
    calc ∑ x ∈ P, ‖f x‖ ^ 2
        ≤ ∑ x ∈ P, ((1 / (2 * δ) + α) * (∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2) +
            α⁻¹ * (∫ t in (x - δ)..(x + δ), ‖f' t‖ ^ 2)) :=
          Finset.sum_le_sum fun x _ => DensityMVT.sobolev_point hf_deriv hf'c x δ α hδ_pos hα_pos
      _ = (1 / (2 * δ) + α) * (∑ x ∈ P, ∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2) +
          α⁻¹ * (∑ x ∈ P, ∫ t in (x - δ)..(x + δ), ‖f' t‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hI0_le := DensityMVT.sum_disjoint_integrals (hfc.norm.pow 2) (fun _ => sq_nonneg _)
    (by linarith : 0 ≤ T) hδ_pos hδ2 hP hsep
  have hI1_le := DensityMVT.sum_disjoint_integrals (hf'c.norm.pow 2) (fun _ => sq_nonneg _)
    (by linarith : 0 ≤ T) hδ_pos hδ2 hP hsep
  let M : ℝ := T₀ + T / 2
  let L : ℝ := T + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hML1 : M - L / 2 = T₀ - 1 / 2 := by dsimp [M, L]; ring
  have hML2 : M + L / 2 = T₀ + T + 1 / 2 := by dsimp [M, L]; ring
  have hM0 : (∫ t in (T₀ - 1 / 2)..(T₀ + T + 1 / 2), ‖f t‖ ^ 2) ≤
      2 * (L + 18 * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    rw [← hML1, ← hML2]
    exact DensityMVT.continuous_mvt hN1 b M L hL_pos
  have hM1 : (∫ t in (T₀ - 1 / 2)..(T₀ + T + 1 / 2), ‖f' t‖ ^ 2) ≤
      2 * (L + 18 * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖c' n‖ ^ 2 := by
    rw [← hML1, ← hML2]
    exact DensityMVT.continuous_mvt hN1 c' M L hL_pos
  have hc'_sum : ∑ n ∈ Finset.Icc 1 N, ‖c' n‖ ^ 2 ≤ α ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlog_le : Real.log (n : ℝ) ≤ α :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
        (by have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
            linarith)
    have hnorm : ‖c' n‖ = Real.log (n : ℝ) * ‖b n‖ := by
      dsimp [c']
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    rw [hnorm, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _)
  set S : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcomb1 : (1 / (2 * δ) + α) * (∑ x ∈ P, ∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2) ≤
      (3 * α) * (2 * (L + 18 * (N : ℝ)) * S) := by
    have h0 : 0 ≤ ∑ x ∈ P, ∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have h1 : ∑ x ∈ P, ∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2 ≤ 2 * (L + 18 * (N : ℝ)) * S :=
      le_trans hI0_le hM0
    have h2 : 1 / (2 * δ) + α ≤ 3 * α := by linarith
    have h3 : 0 ≤ 1 / (2 * δ) + α := by positivity
    calc (1 / (2 * δ) + α) * (∑ x ∈ P, ∫ t in (x - δ)..(x + δ), ‖f t‖ ^ 2)
        ≤ (1 / (2 * δ) + α) * (2 * (L + 18 * (N : ℝ)) * S) := mul_le_mul_of_nonneg_left h1 h3
      _ ≤ (3 * α) * (2 * (L + 18 * (N : ℝ)) * S) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  have hcomb2 : α⁻¹ * (∑ x ∈ P, ∫ t in (x - δ)..(x + δ), ‖f' t‖ ^ 2) ≤
      α * (2 * (L + 18 * (N : ℝ)) * S) := by
    have h1 : ∑ x ∈ P, ∫ t in (x - δ)..(x + δ), ‖f' t‖ ^ 2 ≤
        2 * (L + 18 * (N : ℝ)) * (α ^ 2 * S) :=
      le_trans hI1_le (le_trans hM1 (mul_le_mul_of_nonneg_left hc'_sum (by positivity)))
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hα_pos).le
    have heq : α⁻¹ * (2 * (L + 18 * (N : ℝ)) * (α ^ 2 * S)) =
        α * (2 * (L + 18 * (N : ℝ)) * S) := by field_simp [hα_pos.ne']
    linarith
  have hL_le : L + 18 * (N : ℝ) ≤ 18 * (T + (N : ℝ)) := by dsimp [L]; linarith
  have hfinal : (3 * α) * (2 * (L + 18 * (N : ℝ)) * S) + α * (2 * (L + 18 * (N : ℝ)) * S) ≤
      144 * (T + (N : ℝ)) * α * S := by
    have hfactor : (3 * α) * (2 * (L + 18 * (N : ℝ)) * S) + α * (2 * (L + 18 * (N : ℝ)) * S) =
        8 * α * S * (L + 18 * (N : ℝ)) := by ring
    rw [hfactor]
    have h8 : 8 * α * S * (L + 18 * (N : ℝ)) ≤ 8 * α * S * (18 * (T + (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hL_le (by positivity)
    linarith
  linarith

