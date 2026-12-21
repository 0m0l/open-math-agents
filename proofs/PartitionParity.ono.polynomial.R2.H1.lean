import OMAReductions.R_PartitionParity_ono_polynomial_R2

/-!
# Proof of `PartitionParity.ono.polynomial.R2.H1`

Affine normalization of a nonconstant integer-valued eventually positive rational polynomial
beyond an arbitrary cutoff, preserving degree.

Credit: `@bdolan02`; reduction `PartitionParity.ono.polynomial.R2` by `@1-13rm0d`
(`reductions/PartitionParity.ono.polynomial.R2.lean`).
-/

open Filter Polynomial

private lemma eventually_pos_of_leadingCoeff_pos (f : ℚ[X]) (hf : 0 < f.leadingCoeff) :
    ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℚ) := by
  by_cases hd : f.natDegree = 0
  · have hf0 : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc : 0 < f.coeff 0 := by simpa [Polynomial.leadingCoeff, hd] using hf
    exact Eventually.of_forall fun n => by rw [hf0, eval_C]; exact hc
  · set d := f.natDegree
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    set M : ℚ := ∑ j ∈ Finset.range d, |f.coeff j|
    obtain ⟨K, hK⟩ := exists_nat_gt (M / f.leadingCoeff)
    refine eventually_atTop.mpr ⟨max K 1, fun n hn => ?_⟩
    have hn1 : (1 : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast le_trans (le_max_right K 1) hn
    have hn0 : (0 : ℚ) < (n : ℚ) := lt_of_lt_of_le zero_lt_one hn1
    have hnK : M / f.leadingCoeff < (n : ℚ) :=
      lt_of_lt_of_le hK (by exact_mod_cast le_trans (le_max_left K 1) hn)
    have hMn : M < f.leadingCoeff * (n : ℚ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hf).mp hnK
    have heval : f.eval (n : ℚ) = ∑ j ∈ Finset.range (d + 1), f.coeff j * (n : ℚ) ^ j :=
      Polynomial.eval_eq_sum_range (n : ℚ)
    rw [heval, Finset.sum_range_succ]
    have hlow : -M * (n : ℚ) ^ (d - 1) ≤ ∑ j ∈ Finset.range d, f.coeff j * (n : ℚ) ^ j := by
      have hM_eq : -M * (n : ℚ) ^ (d - 1) =
          ∑ j ∈ Finset.range d, (-|f.coeff j|) * (n : ℚ) ^ (d - 1) := by
        simp [M, Finset.sum_mul, Finset.sum_neg_distrib]
      rw [hM_eq]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjle : j ≤ d - 1 := by
        have := Finset.mem_range.mp hj
        omega
      have hpow : (n : ℚ) ^ j ≤ (n : ℚ) ^ (d - 1) := pow_le_pow_right₀ hn1 hjle
      have h1 : (-|f.coeff j|) * (n : ℚ) ^ (d - 1) ≤ (-|f.coeff j|) * (n : ℚ) ^ j := by
        have hmul : |f.coeff j| * (n : ℚ) ^ j ≤ |f.coeff j| * (n : ℚ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        linarith
      have h2 : (-|f.coeff j|) * (n : ℚ) ^ j ≤ f.coeff j * (n : ℚ) ^ j :=
        mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hn0.le _)
      exact le_trans h1 h2
    have hpow_d : (n : ℚ) ^ d = (n : ℚ) * (n : ℚ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    have hcoeff_d : f.coeff d = f.leadingCoeff := rfl
    have hpow_pos : (0 : ℚ) < (n : ℚ) ^ (d - 1) := pow_pos hn0 _
    have hprod_pos : (0 : ℚ) < (f.leadingCoeff * (n : ℚ) - M) * (n : ℚ) ^ (d - 1) :=
      mul_pos (sub_pos.mpr hMn) hpow_pos
    rw [hcoeff_d, hpow_d]
    linarith

private lemma leadingCoeff_pos_of_eventually_pos (g : ℚ[X]) (hg : 0 < g.natDegree)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)) : 0 < g.leadingCoeff := by
  have hg0 : g ≠ 0 := by
    intro h
    simp [h] at hg
  have hne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exfalso
    have hneg : 0 < (-g).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      linarith
    obtain ⟨n, h1, h2⟩ := ((eventually_pos_of_leadingCoeff_pos (-g) hneg).and hpos).exists
    rw [Polynomial.eval_neg] at h1
    linarith
  · exact hgt

private noncomputable def shiftCoeffPoly (g : ℚ[X]) (k : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (g.natDegree + 1), C (g.coeff j * (Nat.choose j k : ℚ)) * X ^ (j - k)

private lemma coeff_X_add_C_pow (a : ℚ) (j k : ℕ) :
    ((X + C a : ℚ[X]) ^ j).coeff k = (Nat.choose j k : ℚ) * a ^ (j - k) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (X ^ i * (C a) ^ (j - i) * (Nat.choose j i : ℚ[X])).coeff k =
        if k = i then (Nat.choose j i : ℚ) * a ^ (j - i) else 0 := by
    intro i _
    have hrew : (X ^ i * (C a) ^ (j - i) * (Nat.choose j i : ℚ[X])) =
        C ((Nat.choose j i : ℚ) * a ^ (j - i)) * X ^ i := by
      rw [← C_pow, ← C_eq_natCast, map_mul]
      ring
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hkj : k ≤ j
  · have hmem : k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkj)
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik.symm]
    · intro hk
      exact absurd hmem hk
  · have hlt : j < k := Nat.lt_of_not_ge hkj
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp only [Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : k ≠ i := by omega
    simp [hne]

private lemma coeff_comp_X_add_C (g : ℚ[X]) (a : ℚ) (k : ℕ) :
    (g.comp (X + C a)).coeff k = (shiftCoeffPoly g k).eval a := by
  conv_lhs => rw [Polynomial.as_sum_range g]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  simp only [shiftCoeffPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_pow_comp, Polynomial.coeff_C_mul, coeff_X_add_C_pow]
  ring

private lemma leadingCoeff_shiftCoeffPoly_pos (g : ℚ[X]) (hlead : 0 < g.leadingCoeff)
    (k : ℕ) (hk : k ≤ g.natDegree) : 0 < (shiftCoeffPoly g k).leadingCoeff := by
  set d := g.natDegree
  have hcoeff_ge : ∀ m : ℕ, d - k ≤ m →
      (shiftCoeffPoly g k).coeff m =
        if m = d - k then g.leadingCoeff * (Nat.choose d k : ℚ) else 0 := by
    intro m hm
    unfold shiftCoeffPoly
    rw [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have hsum0 : ∑ j ∈ Finset.range d,
        (C (g.coeff j * (Nat.choose j k : ℚ)) * X ^ (j - k)).coeff m = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjd : j < d := Finset.mem_range.mp hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hjk : j < k
      · rw [Nat.choose_eq_zero_of_lt hjk]
        simp
      · have hne : m ≠ j - k := by omega
        simp [hne]
    rw [hsum0, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hcd : g.coeff d = g.leadingCoeff := rfl
    rw [hcd]
    split_ifs <;> ring
  have htop_pos : 0 < g.leadingCoeff * (Nat.choose d k : ℚ) :=
    mul_pos hlead (Nat.cast_pos.mpr (Nat.choose_pos hk))
  have hcoeff_top : (shiftCoeffPoly g k).coeff (d - k) ≠ 0 := by
    rw [hcoeff_ge (d - k) le_rfl]
    simp [htop_pos.ne']
  have hdeg_le : (shiftCoeffPoly g k).natDegree ≤ d - k := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hcoeff_ge m (le_of_lt hm)]
    simp [hm.ne']
  have hdeg : (shiftCoeffPoly g k).natDegree = d - k :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_top)
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_ge (d - k) le_rfl]
  simpa using htop_pos

theorem OMA.solution : OMA.R_PartitionParity_ono_polynomial_R2.H1 := by
  intro g hg hint hpos N
  set d := g.natDegree
  have hlead : 0 < g.leadingCoeff := leadingCoeff_pos_of_eventually_pos g hg hpos
  have hall : ∀ᶠ a : ℕ in atTop,
      N < a ∧ ∀ k ∈ Finset.range (d + 1), 0 < (shiftCoeffPoly g k).eval (a : ℚ) := by
    refine (eventually_gt_atTop N).and ?_
    rw [Filter.eventually_all_finset]
    intro k hk
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact eventually_pos_of_leadingCoeff_pos (shiftCoeffPoly g k)
      (leadingCoeff_shiftCoeffPoly_pos g hlead k hk_le)
  obtain ⟨a, haN, ha_pos⟩ := hall.exists
  set h : ℚ[X] := g.comp (X + C (a : ℚ))
  have hh_pos : ∀ k ∈ Finset.range (d + 1), 0 < h.coeff k := by
    intro k hk
    rw [show h = g.comp (X + C (a : ℚ)) from rfl, coeff_comp_X_add_C]
    exact ha_pos k hk
  have hh0_eval : h.coeff 0 = g.eval (a : ℚ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [h]
  obtain ⟨k0, hk0⟩ := hint a
  have hk0_pos : (0 : ℤ) < k0 := by
    have h0 : 0 < h.coeff 0 := hh_pos 0 (Finset.mem_range.mpr (Nat.succ_pos d))
    rw [hh0_eval, hk0] at h0
    exact_mod_cast h0
  set b : ℕ := k0.toNat
  have hb_pos : 0 < b := by omega
  have hb_cast : (b : ℚ) = h.coeff 0 := by
    rw [hh0_eval, hk0]
    have hbk : (b : ℤ) = k0 := Int.toNat_of_nonneg hk0_pos.le
    exact_mod_cast hbk
  set D : ℕ := ∏ j ∈ Finset.range d, (h.coeff (j + 1)).den
  have hD_pos : 0 < D := by
    refine Finset.prod_pos fun j _ => ?_
    exact (h.coeff (j + 1)).pos
  set s : ℕ := b * D
  have hs_pos : 0 < s := Nat.mul_pos hb_pos hD_pos
  let c : ℕ → ℕ := fun i =>
    (h.coeff (i + 1)).num.toNat * (D / (h.coeff (i + 1)).den) * s ^ i
  have hc_pos : ∀ i ∈ Finset.range d, 0 < c i := by
    intro i hi
    have hq_pos : 0 < h.coeff (i + 1) := by
      refine hh_pos (i + 1) (Finset.mem_range.mpr ?_)
      have := Finset.mem_range.mp hi
      omega
    have hnum_pos : (0 : ℤ) < (h.coeff (i + 1)).num := Rat.num_pos.mpr hq_pos
    have hnum_nat : 0 < (h.coeff (i + 1)).num.toNat := by omega
    have hdvd : (h.coeff (i + 1)).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (h.coeff (j + 1)).den) hi
    have hdiv_pos : 0 < D / (h.coeff (i + 1)).den :=
      Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (h.coeff (i + 1)).pos
    exact Nat.mul_pos (Nat.mul_pos hnum_nat hdiv_pos) (Nat.pow_pos hs_pos)
  have hbc : ∀ i ∈ Finset.range d,
      h.coeff (i + 1) * (s : ℚ) ^ (i + 1) = (b : ℚ) * (c i : ℚ) := by
    intro i hi
    set q : ℚ := h.coeff (i + 1)
    have hq_pos : 0 < q := by
      refine hh_pos (i + 1) (Finset.mem_range.mpr ?_)
      have := Finset.mem_range.mp hi
      omega
    have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
    have hnum_eq : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
      have : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
      exact_mod_cast this
    have hdvd : q.den ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (h.coeff (j + 1)).den) hi
    have hD_mul : (D / q.den) * q.den = D := Nat.div_mul_cancel hdvd
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hD_mul_q : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
      exact_mod_cast hD_mul
    have hs_q : (s : ℚ) = (b : ℚ) * (D : ℚ) := by exact_mod_cast rfl
    calc q * (s : ℚ) ^ (i + 1)
        = ((q.num : ℚ) / (q.den : ℚ)) * ((b : ℚ) * (D : ℚ) * (s : ℚ) ^ i) := by
            rw [Rat.num_div_den q, pow_succ', hs_q]
      _ = ((q.num : ℚ) / (q.den : ℚ)) * ((b : ℚ) * (((D / q.den : ℕ) : ℚ) * (q.den : ℚ)) * (s : ℚ) ^ i) := by
            rw [hD_mul_q]
      _ = (b : ℚ) * ((q.num : ℚ) * ((D / q.den : ℕ) : ℚ) * (s : ℚ) ^ i) := by
            field_simp [hden_ne]
      _ = (b : ℚ) * (c i : ℚ) := by
            simp only [c, q, Nat.cast_mul, Nat.cast_pow, hnum_eq]
  have hh_deg : h.natDegree < d + 1 := by
    have hle : h.natDegree ≤ g.natDegree * (X + C (a : ℚ)).natDegree :=
      Polynomial.natDegree_comp_le
    rw [Polynomial.natDegree_X_add_C, mul_one] at hle
    exact Nat.lt_succ_of_le hle
  refine ⟨a, s, b, c, haN, hs_pos, hb_pos, hc_pos, fun n => ?_⟩
  have hev : g.eval ((a + s * n : ℕ) : ℚ) = h.eval ((s * n : ℕ) : ℚ) := by
    simp only [h, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    rw [add_comm]
  rw [hev, Polynomial.eval_eq_sum_range' hh_deg, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, ← hb_cast]
  have hsum_eq :
      ∑ i ∈ Finset.range d, h.coeff (i + 1) * ((s * n : ℕ) : ℚ) ^ (i + 1) =
        ∑ i ∈ Finset.range d, (b : ℚ) * ((c i : ℚ) * (n : ℚ) ^ (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.cast_mul, mul_pow, ← mul_assoc, hbc i hi, mul_assoc]
  rw [hsum_eq, ← Finset.mul_sum]
  push_cast
  ring
