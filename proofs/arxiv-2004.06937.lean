import OMAStatements.S_arxiv_2004_06937

open Set Filter MeasureTheory Complex
open scoped ComplexConjugate Topology

namespace OMA.ArXiv200406937

open OMA.S_arxiv_2004_06937

private lemma one_sub_cos_pos {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    0 < 1 - Real.cos t := by
  have hleft : -(2 * Real.pi) < t := by linarith [Real.pi_pos, ht.1]
  have hne : Real.cos t ≠ 1 :=
    fun h => ht.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt hleft ht.2).mp h)
  exact sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one t) hne)

private theorem not_classicalComplete : ¬ ClassicalComplete := by
  let d : ℝ → ℝ := fun t => 1 - Real.cos t
  let p : Path := ⟨id, fun _ => 0, fun t => -Real.sin t / d t,
    fun t => (d t)⁻¹, fun _ => 0, fun _ => -1⟩
  have hdpos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < d t := by
    exact one_sub_cos_pos ⟨ht.1, ht.2.trans (by linarith [Real.pi_gt_three])⟩
  have hp : Integrates p (Ioo 0 1) := by
    intro t ht
    have hne : d t ≠ 0 := (hdpos t ht).ne'
    have hd : HasDerivAt d (Real.sin t) t := by
      simpa only [d, neg_neg] using (Real.hasDerivAt_cos t).const_sub 1
    refine ⟨?_, hasDerivAt_const t 0, ?_, ?_, ?_, hasDerivAt_const t (-1)⟩
    · have hx : 2 * coefficient t 0 * (d t)⁻¹ + (-1) = 1 := by
        rw [show coefficient t 0 = d t by simp [coefficient, d]; ring, mul_assoc,
          mul_inv_cancel₀ hne]
        norm_num
      change HasDerivAt id (2 * coefficient t 0 * (d t)⁻¹ + (-1)) t
      rw [hx]
      exact hasDerivAt_id t
    · have hz : (-Real.cos t * d t - -Real.sin t * Real.sin t) / d t ^ 2 = (d t)⁻¹ := by
        field_simp
        simp only [d]
        nlinarith [Real.sin_sq_add_cos_sq t]
      change HasDerivAt (fun s => -Real.sin s / d s) ((d t)⁻¹) t
      rw [← hz]
      exact (Real.hasDerivAt_sin t).fun_neg.fun_div hd hne
    · change HasDerivAt (fun s => (d s)⁻¹) (-Real.sin t * ((d t)⁻¹)^2) t
      rw [inv_pow, ← div_eq_mul_inv]
      exact hd.fun_inv hne
    · simpa [p] using (hasDerivAt_const t (0 : ℝ))
  intro h
  obtain ⟨q, hq, _, _, _, hξ, _, _⟩ := h 0 1 p zero_lt_one hp
  have heq : EqOn (fun t => d t * q.ξ t) (fun _ => 1) (Ioo 0 1) := by
    intro t ht
    change d t * q.ξ t = 1
    rw [← hξ ht]
    exact mul_inv_cancel₀ (hdpos t ht).ne'
  have hcont : Continuous q.ξ :=
    continuous_iff_continuousAt.mpr fun t => (hq t (mem_univ t)).2.2.2.1.continuousAt
  have heq' := heq.closure ((continuous_const.sub Real.continuous_cos).mul hcont)
    continuous_const
  have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  simpa [d] using heq' hzero

private noncomputable def edge (n : ℤ) : ℝ := (n : ℝ) * ((n : ℝ) + 1) / 2

private lemma edge_nonneg (n : ℤ) : 0 ≤ edge n := by
  by_cases hn : 0 ≤ n
  · have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn
    unfold edge
    positivity
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      (by norm_num)

private lemma edge_sum (n : ℤ) : edge (n - 1) + edge n = (n : ℝ) ^ 2 := by
  push_cast [edge]
  ring

private lemma abs_intCast (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma fourier_rewrite {ε y : ℝ} {u : ℤ → ℂ} {m n : ℤ}
    (h : FourierEquation ε y u m n) :
    ((((2 - Real.cos y) * (n : ℝ)^2 + (n : ℝ) * (m : ℝ) : ℝ) : ℂ) -
        (ε : ℂ) * I) * u n =
      (edge (n - 1) : ℂ) * u (n - 1) + (edge n : ℂ) * u (n + 1) := by
  have hl : (edge (n - 1) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
    push_cast [edge]
    ring
  rw [hl]
  push_cast [edge]
  unfold FourierEquation at h
  push_cast at h
  exact h

private lemma adjacent_bound {u : ℤ → ℂ} {n : ℤ} {ε d b M : ℝ}
    (h : ((d : ℂ) - (ε : ℂ) * I) * u n =
      (edge (n - 1) : ℂ) * u (n - 1) + (edge n : ℂ) * u (n + 1))
    (hd : b * (n : ℝ)^2 ≤ d) (hn : n ≠ 0)
    (hl : ‖u (n - 1)‖ ≤ M) (hr : ‖u (n + 1)‖ ≤ M) :
    b * ‖u n‖ ≤ M := by
  have hre : d ≤ ‖(d : ℂ) - (ε : ℂ) * I‖ := by
    simpa [sub_re, mul_re] using Complex.re_le_norm ((d : ℂ) - (ε : ℂ) * I)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hn')
  calc
    b * ‖u n‖ * (n : ℝ)^2 = (b * (n : ℝ)^2) * ‖u n‖ := by ring
    _ ≤ ‖((d : ℂ) - (ε : ℂ) * I) * u n‖ := by
      rw [Complex.norm_mul]
      exact mul_le_mul_of_nonneg_right (hd.trans hre) (norm_nonneg _)
    _ ≤ edge (n - 1) * ‖u (n - 1)‖ + edge n * ‖u (n + 1)‖ := by
      rw [h]
      simpa only [Complex.norm_mul, Complex.norm_of_nonneg (edge_nonneg _)] using
        norm_add_le ((edge (n - 1) : ℂ) * u (n - 1)) ((edge n : ℂ) * u (n + 1))
    _ ≤ edge (n - 1) * M + edge n * M :=
      add_le_add (mul_le_mul_of_nonneg_left hl (edge_nonneg _))
        (mul_le_mul_of_nonneg_left hr (edge_nonneg _))
    _ = M * (n : ℝ)^2 := by rw [← add_mul, edge_sum, mul_comm]

/-- Diagonal dominance improves a uniform bound by one factor for each step into a tail. -/
private lemma geometric_bound {u : ℤ → ℂ} {C r : ℝ} {N : ℕ}
    (hC : ∀ n, ‖u n‖ ≤ C)
    (hstep : ∀ n : ℤ, N ≤ n.natAbs → ∀ M : ℝ,
      ‖u (n - 1)‖ ≤ M → ‖u (n + 1)‖ ≤ M → ‖u n‖ ≤ M * r) :
    ∀ k : ℕ, ∀ n : ℤ, N + k ≤ n.natAbs → ‖u n‖ ≤ C * r^k := by
  intro k
  induction k with
  | zero => simpa using fun n (_ : N ≤ n.natAbs) => hC n
  | succ k ih =>
    intro n hn
    have hleft : n.natAbs ≤ (n - 1).natAbs + 1 := by
      simpa using Int.natAbs_add_le (n - 1) 1
    have hright : n.natAbs ≤ (n + 1).natAbs + 1 := by
      simpa using Int.natAbs_sub_le (n + 1) 1
    rw [pow_succ, ← mul_assoc]
    exact hstep n (by omega) _ (ih _ (by omega)) (ih _ (by omega))

private noncomputable def flux (u : ℤ → ℂ) (n : ℤ) : ℝ :=
  edge n * (u (n + 1) * conj (u n)).im

/-- The imaginary part of the recurrence gives the difference of adjacent fluxes. -/
private lemma flux_diff {u : ℤ → ℂ} {n : ℤ} {ε d : ℝ}
    (h : ((d : ℂ) - (ε : ℂ) * I) * u n =
      (edge (n - 1) : ℂ) * u (n - 1) + (edge n : ℂ) * u (n + 1)) :
    flux u n - flux u (n - 1) = -ε * ‖u n‖^2 := by
  have he := congrArg (fun z : ℂ => (z * conj (u n)).im) h
  simp only [flux, Complex.sq_norm, Complex.normSq_apply, mul_im, mul_re, conj_re, conj_im,
    sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, add_re, add_im] at he ⊢
  rw [show n - 1 + 1 = n by omega]
  linear_combination -he

private lemma abs_flux_le {u : ℤ → ℂ} (n : ℤ) :
    |flux u n| ≤ ((n : ℝ)^2 + 1) * (‖u (n + 1)‖ * ‖u n‖) := by
  have hw : edge n ≤ (n : ℝ)^2 + 1 := by
    unfold edge
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have him := Complex.abs_im_le_norm (u (n + 1) * conj (u n))
  rw [Complex.norm_mul, Complex.norm_conj] at him
  rw [flux, abs_mul, abs_of_nonneg (edge_nonneg n)]
  exact mul_le_mul hw him (abs_nonneg _) (by positivity)

private lemma flux_tendsto_zero {u : ℤ → ℂ} {N : ℕ} {C r : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hdecay : ∀ k : ℕ, ∀ n : ℤ, N + k ≤ n.natAbs → ‖u n‖ ≤ C * r^k)
    (s : ℕ → ℤ) (hs : ∀ k, (s k).natAbs = N + k) :
    Tendsto (fun k => flux u (s k)) atTop (𝓝 0) := by
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let D : ℝ := ((N + 1 : ℝ)^2 + 1) * C * C
  have hlim : Tendsto (fun k : ℕ => D * ((k : ℝ)^2 * r^k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := D)).mul (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr₀ hr₁)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (s k : ℝ)^2 = ((N : ℝ) + k)^2 := by
    rw [← sq_abs, abs_intCast, hs, Nat.cast_add]
  have hNk : (N : ℝ) + k ≤ (N + 1 : ℝ) * k := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hk')]
  have hweight : (s k : ℝ)^2 + 1 ≤ ((N + 1 : ℝ)^2 + 1) * (k : ℝ)^2 := by
    rw [hn]
    have hNk' := pow_le_pow_left₀ (by positivity : 0 ≤ (N : ℝ) + k) hNk 2
    have hkk := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hk' 2
    rw [one_pow] at hkk
    calc
      _ ≤ ((N + 1 : ℝ) * k)^2 + (k : ℝ)^2 := add_le_add hNk' hkk
      _ = _ := by ring
  have hproduct : ‖u (s k + 1)‖ * ‖u (s k)‖ ≤ C * (C * r^k) :=
    mul_le_mul (hC _) (hdecay k (s k) (hs k).ge) (norm_nonneg _) hC₀
  rw [Real.norm_eq_abs]
  calc
    |flux u (s k)| ≤ ((s k : ℝ)^2 + 1) * (‖u (s k + 1)‖ * ‖u (s k)‖) := abs_flux_le _
    _ ≤ (((N + 1 : ℝ)^2 + 1) * (k : ℝ)^2) * (C * (C * r^k)) :=
      mul_le_mul hweight hproduct (by positivity) (by positivity)
    _ = D * ((k : ℝ)^2 * r^k) := by dsimp [D]; ring

private lemma zero_of_flux {u : ℤ → ℂ} {ε : ℝ} {N : ℕ}
    (hε : ε ≠ 0) (hdiff : ∀ n, flux u n - flux u (n - 1) = -ε * ‖u n‖^2)
    (hplus : Tendsto (fun k : ℕ => flux u (↑(N + k) : ℤ)) atTop (𝓝 0))
    (hminus : Tendsto (fun k : ℕ => flux u (-(↑(N + k) : ℤ))) atTop (𝓝 0)) :
    ∀ n, u n = 0 := by
  let F : ℤ → ℝ := fun n => -ε * flux u n
  have hFdiff (n : ℤ) : F n - F (n - 1) = ε^2 * ‖u n‖^2 := by
    calc
      _ = -ε * (flux u n - flux u (n - 1)) := by dsimp [F]; ring
      _ = _ := by rw [hdiff]; ring
  have hmono : Monotone F := monotone_int_of_le_succ fun n => by
    have h := hFdiff (n + 1)
    rw [show n + 1 - 1 = n by omega] at h
    linarith only [h, mul_nonneg (sq_nonneg ε) (sq_nonneg ‖u (n + 1)‖)]
  have hF (n : ℤ) : F n = 0 := by
    have hpos : Tendsto (fun k : ℕ => F (↑(N + k) : ℤ)) atTop (𝓝 0) := by
      simpa only [F, mul_zero] using (tendsto_const_nhds (x := -ε)).mul hplus
    have hneg : Tendsto (fun k : ℕ => F (-(↑(N + k) : ℤ))) atTop (𝓝 0) := by
      simpa only [F, mul_zero] using (tendsto_const_nhds (x := -ε)).mul hminus
    apply le_antisymm (ge_of_tendsto hpos ?_) (le_of_tendsto hneg ?_)
    · filter_upwards [eventually_ge_atTop n.natAbs] with k hk
      exact hmono (by have := Int.le_natAbs (a := n); omega)
    · filter_upwards [eventually_ge_atTop n.natAbs] with k hk
      exact hmono (by have := Int.le_natAbs (a := -n); rw [Int.natAbs_neg] at this; omega)
  intro n
  have h := hFdiff n
  rw [hF n, hF (n - 1), sub_self] at h
  have hu := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hε)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu)

private lemma fourier_zero {ε y : ℝ} (hy : y ∈ Ioo 0 (2 * Real.pi))
    (u : ℤ → ℂ) (m : ℤ) (hε : ε ≠ 0)
    {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (h : ∀ n, FourierEquation ε y u m n) :
    ∀ n, u n = 0 := by
  let a : ℝ := 2 - Real.cos y
  let b : ℝ := (a + 1) / 2
  let r : ℝ := b⁻¹
  have ha : 1 < a := by
    dsimp [a]
    linarith only [one_sub_cos_pos hy]
  have hb : 1 < b := by dsimp [b]; linarith
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hδ : 0 < a - b := by dsimp [b]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (|(m : ℝ)| / (a - b))
  have hstep (n : ℤ) (hn : N ≤ n.natAbs) (M : ℝ)
      (hl : ‖u (n - 1)‖ ≤ M) (hr : ‖u (n + 1)‖ ≤ M) : ‖u n‖ ≤ M * r := by
    have hcast : (N : ℝ) ≤ |(n : ℝ)| := by
      rw [abs_intCast]
      exact_mod_cast hn
    have hn' : 0 < |(n : ℝ)| := (div_nonneg (abs_nonneg _) hδ.le).trans_lt
      (hN.trans_le hcast)
    have hn₀ : n ≠ 0 := by
      intro hz
      simp [hz] at hn'
    have hm := (div_le_iff₀ hδ).mp (hN.le.trans hcast)
    have hm' := mul_le_mul_of_nonneg_left hm (abs_nonneg (n : ℝ))
    rw [← abs_mul, ← mul_assoc, ← pow_two, sq_abs] at hm'
    have hd : b * (n : ℝ)^2 ≤ a * (n : ℝ)^2 + (n : ℝ) * (m : ℝ) := by
      linarith only [hm', neg_abs_le ((n : ℝ) * (m : ℝ))]
    have hbound := adjacent_bound (fourier_rewrite (h n)) hd hn₀ hl hr
    rw [show M * r = M / b by exact (div_eq_mul_inv M b).symm]
    exact (le_div_iff₀ hb₀).mpr (by simpa only [mul_comm] using hbound)
  have hdecay := geometric_bound hC hstep
  have hr₀ : 0 ≤ r := inv_nonneg.mpr hb₀.le
  have hr₁ : r < 1 := (inv_lt_one₀ hb₀).2 hb
  have hpos := flux_tendsto_zero hC hr₀ hr₁ hdecay (fun k => (↑(N + k) : ℤ))
    (fun k => Int.natAbs_natCast (N + k))
  have hneg := flux_tendsto_zero hC hr₀ hr₁ hdecay (fun k => -(↑(N + k) : ℤ))
    (by intro k; simp only [Int.natAbs_neg, Int.natAbs_natCast])
  exact zero_of_flux hε (fun n => flux_diff (fourier_rewrite (h n))) hpos hneg

private theorem quantumComplete : QuantumComplete := by
  intro ε u hε hu heq
  have hε₀ : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hperiod : ∀ᵐ y ∂transverseMeasure, y ∈ Ioo 0 (2 * Real.pi) :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hperiod, hu.2.1, heq] with y hy hs h
  funext m n
  let C := (∑' j : ℤ × ℤ, ‖u y j.1 j.2‖^2) + 1
  have hC (j : ℤ × ℤ) : ‖u y j.1 j.2‖ ≤ C := by
    have hj := hs.le_tsum j (fun _ _ => sq_nonneg _)
    dsimp [C]
    nlinarith only [hj, sq_nonneg (‖u y j.1 j.2‖ - 1)]
  exact fourier_zero hy (u y m) m hε₀ (fun j => hC (m, j)) (h m) n

end OMA.ArXiv200406937

open OMA.ArXiv200406937 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_06937.main) := by
  intro h
  exact not_classicalComplete (h.mp quantumComplete)
