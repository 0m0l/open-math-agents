import OMAStatements.S_mo_487947

/-!
# Disproof for MathOverflow 487947

Refutes the proposed Fabry-type gap theorem for general Dirichlet series with only
`λ_n^(1/n) → ∞` and strictly increasing integer frequencies, using paired frequencies
`λ_{2k} = 4^(k^2 + 1)`, `λ_{2k+1} = 4^(k^2 + 1) + 1` with alternating coefficients
`a_{2k} = 1`, `a_{2k+1} = -1`. The series converges for `Re s > 0` and diverges for `Re s < 0`,
yet extends holomorphically to `{s : ℂ | -1/2 < s.re}` via pair cancellation.
-/

open Filter Topology

private noncomputable def cexBase (k : ℕ) : ℕ :=
  4 ^ (k ^ 2 + 1)

private noncomputable def cexLam (n : ℕ) : ℕ :=
  if n % 2 = 0 then cexBase (n / 2) else cexBase (n / 2) + 1

private noncomputable def cexA (n : ℕ) : ℂ :=
  if n % 2 = 0 then 1 else -1

private noncomputable def cexTerm (k : ℕ) (s : ℂ) : ℂ :=
  (cexBase k : ℂ) ^ (-s) - ((cexBase k + 1 : ℕ) : ℂ) ^ (-s)

private lemma cexBase_pos (k : ℕ) : 0 < cexBase k := by
  unfold cexBase
  positivity

private lemma cexBase_ge_four (k : ℕ) : 4 ≤ cexBase k := by
  unfold cexBase
  exact Nat.le_self_pow (Nat.succ_ne_zero _) 4

private lemma cexLam_pos (n : ℕ) : 0 < cexLam n := by
  unfold cexLam
  split_ifs
  · exact cexBase_pos (n / 2)
  · exact Nat.succ_pos _

private lemma cexLam_even (k : ℕ) : cexLam (2 * k) = cexBase k := by
  simp [cexLam]

private lemma cexLam_odd (k : ℕ) : cexLam (2 * k + 1) = cexBase k + 1 := by
  simp [cexLam, Nat.add_div]

private lemma cexA_even (k : ℕ) : cexA (2 * k) = 1 := by
  simp [cexA]

private lemma cexA_odd (k : ℕ) : cexA (2 * k + 1) = -1 := by
  simp [cexA]

private lemma cexLam_strictMono : StrictMono cexLam := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, cexLam_even, cexLam_odd]
    exact Nat.lt_succ_self _
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, show 2 * k + 1 = 2 * k + 1 by rfl]
    rw [cexLam_odd, cexLam_even]
    unfold cexBase
    have h1 : 4 ^ (k ^ 2 + 1) + 1 < 4 ^ (k ^ 2 + 1) + 4 ^ (k ^ 2 + 1) := by
      have h4 := cexBase_ge_four k
      unfold cexBase at h4
      omega
    have h2 : 4 ^ (k ^ 2 + 1) + 4 ^ (k ^ 2 + 1) ≤ 4 ^ (k ^ 2 + 2) := by
      rw [show k ^ 2 + 2 = k ^ 2 + 1 + 1 by ring, pow_succ]
      omega
    have h3 : 4 ^ (k ^ 2 + 2) ≤ 4 ^ ((k + 1) ^ 2 + 1) := by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc k ^ 2 + 2 ≤ k ^ 2 + 2 * k + 2 := by omega
        _ = (k + 1) ^ 2 + 1 := by ring
    omega

private lemma cexLam_growth :
    Tendsto (fun n : ℕ => ((cexLam n : ℝ)) ^ (1 / (n : ℝ))) atTop atTop := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / 8)) atTop atTop := by
    refine (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp ?_
    exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 8)
  refine tendsto_atTop_mono' atTop ?_ hpow
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_le : n ≤ 4 * (n / 2) := by omega
  have hle_lam : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 8) ≤ (cexLam n : ℝ) := by
    have hk_base : 2 ^ (2 * (n / 2) ^ 2) ≤ cexBase (n / 2) := by
      unfold cexBase
      calc 2 ^ (2 * (n / 2) ^ 2) = (2 ^ 2) ^ ((n / 2) ^ 2) := by rw [pow_mul]
        _ = 4 ^ ((n / 2) ^ 2) := by norm_num
        _ ≤ 4 ^ ((n / 2) ^ 2 + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    have hlam_ge : cexBase (n / 2) ≤ cexLam n := by
      unfold cexLam
      split_ifs <;> omega
    have h2pow : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 8) ≤ (2 : ℝ) ^ ((2 * (n / 2) ^ 2 : ℕ) : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hcast : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hn_le
      push_cast
      nlinarith
    rw [Real.rpow_natCast] at h2pow
    have hnat : ((2 : ℝ) ^ (2 * (n / 2) ^ 2)) ≤ (cexLam n : ℝ) := by
      exact_mod_cast hk_base.trans hlam_ge
    exact h2pow.trans hnat
  calc (2 : ℝ) ^ ((n : ℝ) / 8)
      = ((2 : ℝ) ^ ((n : ℝ) ^ 2 / 8)) ^ (1 / (n : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num),
          show (n : ℝ) ^ 2 / 8 * (1 / (n : ℝ)) = (n : ℝ) / 8 by field_simp]
    _ ≤ (cexLam n : ℝ) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hle_lam (by positivity)

private lemma cexTerm_norm_le (k : ℕ) {s : ℂ} (hs : -(1 / 2 : ℝ) < s.re) :
    ‖cexTerm k s‖ ≤ ‖s‖ * (1 / 2 : ℝ) ^ (k + 1) := by
  by_cases hs0 : s = 0
  · subst hs0
    simp [cexTerm]
  have hm_ge1 : (1 : ℝ) ≤ (cexBase k : ℝ) := by exact_mod_cast (cexBase_pos k)
  let g : ℝ → ℂ := fun t => (((cexBase k : ℝ) + t : ℝ) : ℂ) ^ (-s)
  let g' : ℝ → ℂ := fun t => (-s) * (((cexBase k : ℝ) + t : ℝ) : ℂ) ^ (-s - 1)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (g' t) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have ht_pos : (cexBase k : ℝ) + t ≠ 0 := by linarith [ht.1, hm_ge1]
    have h1 := hasDerivAt_ofReal_cpow_const ht_pos (neg_ne_zero.mpr hs0)
    have h2 : HasDerivAt (fun u : ℝ => (cexBase k : ℝ) + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add (cexBase k : ℝ)
    have hcomp : HasDerivAt g (g' t) t := by
      simpa [g, g', Function.comp_def, one_smul] using
        (HasDerivAt.scomp (x := t) (h := fun u : ℝ => (cexBase k : ℝ) + u) h1 h2)
    exact hcomp.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖g' t‖ ≤ ‖s‖ * (1 / 2 : ℝ) ^ (k + 1) := by
    intro t ht
    have ht_pos : 0 < (cexBase k : ℝ) + t := by linarith [ht.1, hm_ge1]
    have hnorm : ‖g' t‖ = ‖s‖ * ((cexBase k : ℝ) + t) ^ (-s.re - 1) := by
      simp only [g', norm_mul, norm_neg]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simp [sub_eq_add_neg]
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    have hle1 : ((cexBase k : ℝ) + t) ^ (-s.re - 1) ≤
        ((cexBase k : ℝ) + t) ^ (-(1 / 2 : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1, hm_ge1]) ?_
      linarith
    have hle2 : ((cexBase k : ℝ) + t) ^ (-(1 / 2 : ℝ)) ≤
        (cexBase k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.1]) (by norm_num)
    have hle3 : (cexBase k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      have hk_sq : k + 1 ≤ k ^ 2 + 1 := by nlinarith
      have h4_le : ((4 : ℝ) ^ (k + 1)) ≤ (cexBase k : ℝ) := by
        unfold cexBase
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk_sq
      have hpow_le : (cexBase k : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          ((4 : ℝ) ^ (k + 1)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h4_le (by norm_num)
      refine hpow_le.trans_eq ?_
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
      rw [← Real.rpow_mul (by norm_num)]
      rw [show (((2 * (k + 1) : ℕ) : ℝ) * -(1 / 2 : ℝ)) = -((k + 1 : ℕ) : ℝ) by
        push_cast; ring]
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, one_div]
    exact hle1.trans (hle2.trans hle3)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  have hg10 : ‖g 1 - g 0‖ = ‖cexTerm k s‖ := by
    rw [norm_sub_rev]
    simp only [g, cexTerm, add_zero, Complex.ofReal_natCast]
    congr 2
    push_cast
    rfl
  exact hg10 ▸ hmv

private lemma cexTerm_differentiable (k : ℕ) : Differentiable ℂ (cexTerm k) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (cexBase k : ℂ) ^ (-z)) s :=
    (hasDerivAt_neg s).differentiableAt.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (cexBase_pos k).ne'))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => ((cexBase k + 1 : ℕ) : ℂ) ^ (-z)) s :=
    (hasDerivAt_neg s).differentiableAt.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  exact h1.sub h2

private lemma cex_partialSum_even (s : ℂ) (K : ℕ) :
    OMA.S_mo_487947.partialSum cexA cexLam s (2 * K) =
      ∑ k ∈ Finset.range K, cexTerm k s := by
  induction K with
  | zero => simp [OMA.S_mo_487947.partialSum]
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring]
    unfold OMA.S_mo_487947.partialSum at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [cexA_even, cexA_odd, cexLam_even, cexLam_odd]
    simp [cexTerm, sub_eq_add_neg, add_assoc]

private lemma cex_summable_halfPlane {s : ℂ} (hs : -(1 / 2 : ℝ) < s.re) :
    Summable (fun k => cexTerm k s) := by
  have hgeom : Summable (fun k : ℕ => ‖s‖ * (1 / 2 : ℝ) ^ (k + 1)) := by
    have hg : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (hg.comp_injective Nat.succ_injective).mul_left ‖s‖
  exact Summable.of_norm_bounded hgeom fun k => cexTerm_norm_le k hs

private lemma cex_differentiableOn :
    DifferentiableOn ℂ (fun s : ℂ => ∑' k, cexTerm k s) {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  intro s hs
  let V : Set ℂ := {w : ℂ | -(1 / 2 : ℝ) < w.re} ∩ Metric.ball 0 (‖s‖ + 1)
  have hV_open : IsOpen V :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).inter Metric.isOpen_ball
  have hsV : s ∈ V :=
    ⟨hs, Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith [norm_nonneg s])⟩
  have hgeom : Summable (fun k : ℕ => (‖s‖ + 1) * (1 / 2 : ℝ) ^ (k + 1)) := by
    have hg : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (hg.comp_injective Nat.succ_injective).mul_left (‖s‖ + 1)
  have hdiffV : DifferentiableOn ℂ (fun w : ℂ => ∑' k, cexTerm k w) V := by
    refine Complex.differentiableOn_tsum_of_summable_norm hgeom
      (fun k => (cexTerm_differentiable k).differentiableOn) hV_open ?_
    intro k w hw
    have hnorm_w : ‖w‖ ≤ ‖s‖ + 1 := by
      simpa [dist_zero_right] using (Metric.mem_ball.mp hw.2).le
    exact (cexTerm_norm_le k hw.1).trans
      (mul_le_mul_of_nonneg_right hnorm_w (by positivity))
  exact (hdiffV.differentiableAt (hV_open.mem_nhds hsV)).differentiableWithinAt

private lemma cex_converges {s : ℂ} (hs : 0 < s.re) :
    Tendsto (OMA.S_mo_487947.partialSum cexA cexLam s) atTop
      (𝓝 (∑' k, cexTerm k s)) := by
  have hs' : -(1 / 2 : ℝ) < s.re := by linarith
  have hsum : HasSum (fun k => cexTerm k s) (∑' k, cexTerm k s) :=
    (cex_summable_halfPlane hs').hasSum
  have heven : Tendsto (fun K : ℕ => OMA.S_mo_487947.partialSum cexA cexLam s (2 * K))
      atTop (𝓝 (∑' k, cexTerm k s)) := by
    simp_rw [cex_partialSum_even]
    exact hsum.tendsto_sum_nat
  have hrem : Tendsto (fun K : ℕ => (cexBase K : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ K : ℕ, ‖(cexBase K : ℂ) ^ (-s)‖ ≤ ((2 : ℝ) ^ (-s.re)) ^ (K + 1) := by
      intro K
      rw [Complex.norm_natCast_cpow_of_pos (cexBase_pos K)]
      have h4_le : (2 : ℝ) ^ (K + 1) ≤ (cexBase K : ℝ) := by
        unfold cexBase
        have hk_le : K + 1 ≤ 2 * (K ^ 2 + 1) := by nlinarith
        have hnat : 2 ^ (K + 1) ≤ 4 ^ (K ^ 2 + 1) := by
          calc 2 ^ (K + 1) ≤ 2 ^ (2 * (K ^ 2 + 1)) := Nat.pow_le_pow_right (by norm_num) hk_le
            _ = 4 ^ (K ^ 2 + 1) := by rw [pow_mul]; norm_num
        exact_mod_cast hnat
      have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) h4_le
        (show (-s).re ≤ 0 by simp; linarith)
      refine hrpow.trans_eq ?_
      simp only [Complex.neg_re]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have hlt : (2 : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).comp
      (tendsto_add_atTop_nat 1)
  have hdiv2 : Tendsto (fun N : ℕ => N / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun N hN => by omega⟩
  have heven_half :
      Tendsto (fun N : ℕ => OMA.S_mo_487947.partialSum cexA cexLam s (2 * (N / 2)))
        atTop (𝓝 (∑' k, cexTerm k s)) :=
    heven.comp hdiv2
  have hrem_half : Tendsto (fun N : ℕ => (cexBase (N / 2) : ℂ) ^ (-s)) atTop (𝓝 0) :=
    hrem.comp hdiv2
  rw [Metric.tendsto_atTop] at heven_half hrem_half ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := heven_half (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := hrem_half (ε / 2) (by linarith)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have h1 := hN1 N (le_trans (le_max_left _ _) hN)
  have h2 := hN2 N (le_trans (le_max_right _ _) hN)
  rw [dist_eq_norm] at h1 h2 ⊢
  rw [sub_zero] at h2
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · rw [show 2 * (N / 2) = N by omega] at h1
    linarith
  · have hstep : OMA.S_mo_487947.partialSum cexA cexLam s N =
        OMA.S_mo_487947.partialSum cexA cexLam s (2 * (N / 2)) + (cexBase (N / 2) : ℂ) ^ (-s) := by
      unfold OMA.S_mo_487947.partialSum
      conv_lhs => rw [show N = 2 * (N / 2) + 1 by omega]
      rw [Finset.sum_range_succ, cexA_even, cexLam_even, one_mul]
    rw [hstep]
    calc ‖OMA.S_mo_487947.partialSum cexA cexLam s (2 * (N / 2)) +
            (cexBase (N / 2) : ℂ) ^ (-s) - ∑' k, cexTerm k s‖
        = ‖(OMA.S_mo_487947.partialSum cexA cexLam s (2 * (N / 2)) - ∑' k, cexTerm k s) +
            (cexBase (N / 2) : ℂ) ^ (-s)‖ := by ring_nf
      _ ≤ ‖OMA.S_mo_487947.partialSum cexA cexLam s (2 * (N / 2)) - ∑' k, cexTerm k s‖ +
            ‖(cexBase (N / 2) : ℂ) ^ (-s)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

private lemma cex_diverges {s : ℂ} (hs : s.re < 0) :
    ¬ ∃ l, Tendsto (OMA.S_mo_487947.partialSum cexA cexLam s) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have h2K : Tendsto (fun K : ℕ => OMA.S_mo_487947.partialSum cexA cexLam s (2 * K))
      atTop (𝓝 l) :=
    hl.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun K hK => by omega⟩)
  have h2K1 : Tendsto (fun K : ℕ => OMA.S_mo_487947.partialSum cexA cexLam s (2 * K + 1))
      atTop (𝓝 l) :=
    hl.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun K hK => by omega⟩)
  have hdiff : Tendsto (fun K : ℕ =>
      OMA.S_mo_487947.partialSum cexA cexLam s (2 * K + 1) -
      OMA.S_mo_487947.partialSum cexA cexLam s (2 * K)) atTop (𝓝 (l - l)) :=
    h2K1.sub h2K
  rw [sub_self] at hdiff
  have hterm : Tendsto (fun K : ℕ => (cexBase K : ℂ) ^ (-s)) atTop (𝓝 0) := by
    refine hdiff.congr fun K => ?_
    unfold OMA.S_mo_487947.partialSum
    rw [Finset.sum_range_succ, cexA_even, cexLam_even, one_mul, add_sub_cancel_left]
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at hterm
  obtain ⟨K, hK⟩ := hterm (1 / 2) (by norm_num)
  have hle := hK K le_rfl
  rw [dist_eq_norm, sub_zero, norm_norm, Complex.norm_natCast_cpow_of_pos (cexBase_pos K)] at hle
  have hge1 : (1 : ℝ) ≤ (cexBase K : ℝ) ^ ((-s).re) :=
    Real.one_le_rpow (by exact_mod_cast (cexBase_pos K)) (by simp; linarith)
  linarith

/-- Disproves the conjectured Fabry-type gap theorem for Dirichlet series by pairing
adjacent frequencies `4^(k^2+1)` and `4^(k^2+1)+1` with signs `+1` and `-1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487947.main) := by
  intro hmain
  have hno := hmain cexA cexLam 0 cexLam_pos cexLam_strictMono cexLam_growth
    (fun s hs => ⟨_, cex_converges hs⟩) (fun s hs => cex_diverges hs)
  apply hno
  refine ⟨{s : ℂ | -(1 / 2 : ℝ) < s.re}, fun s => ∑' k, cexTerm k s, ?_, ?_, ?_, ?_, ?_⟩
  · exact Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  · refine Convex.isConnected (convex_halfSpace_re_gt (-(1 / 2 : ℝ))) ⟨0, by norm_num⟩
  · refine ⟨fun s hs => by change -(1 / 2 : ℝ) < s.re; linarith [show (0 : ℝ) < s.re from hs], ?_⟩
    intro hsub
    have h0 : (0 : ℂ) ∈ {s : ℂ | (0 : ℝ) < s.re} := hsub (by change -(1 / 2 : ℝ) < (0 : ℂ).re; norm_num)
    simp at h0
  · exact cex_differentiableOn
  · exact fun s hs => cex_converges hs
