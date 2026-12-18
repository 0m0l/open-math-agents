import OMAStatements.S_mo_353604

/-!
Proof of `OMA.S_mo_353604.main`: for the weighted Sturm-Liouville problem with `p(x)w(x) = A > 0`
and `q(x) = c w(x)` (`c > 0`), lifting the phase from the positive Dirichlet ground state
`D 0` yields a strictly increasing phase map `s : ℝ → ℝ` with `HasDerivWithinAt s (w x) [a, b] x`,
identifying the Dirichlet eigenvalues as `A ((k + 1) π / M)^2 - c` (`k : ℕ`) and the Neumann
eigenvalues as `{-c}` together with those same Dirichlet eigenvalues, so `N (i + 1) = D i`.
-/

namespace OMA.Proof_mo_353604

private lemma exists_slope_aux {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x < y) :
    ∃ ξ ∈ Set.Ioo x y, f' ξ = (f y - f x) / (y - x) := by
  have hcont : ContinuousOn f (Set.Icc x y) :=
    fun z hz => (hf z ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩).continuousWithinAt.mono
      (Set.Icc_subset_Icc hx.1 hy.2)
  have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt f (f' z) z := by
    intro z hz
    have hmem : Set.Icc a b ∈ nhds z :=
      Icc_mem_nhds (lt_of_le_of_lt hx.1 hz.1) (lt_of_lt_of_le hz.2 hy.2)
    exact (hf z ⟨le_trans hx.1 hz.1.le, le_trans hz.2.le hy.2⟩).hasDerivAt hmem
  exact exists_hasDerivAt_eq_slope f f' hxy hcont hderiv

private lemma eq_of_derivWithin_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : f x = f y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨_, _, h0⟩ := exists_slope_aux hf hx hy hxy
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right (sub_ne_zero.mpr hxy.ne'))).symm
  · rfl
  · obtain ⟨_, _, h0⟩ := exists_slope_aux hf hy hx hyx
    have hsub : f x - f y = 0 :=
      (div_eq_zero_iff.mp h0.symm).resolve_right (sub_ne_zero.mpr hyx.ne')
    linarith

private lemma mono_of_derivWithin_nonneg {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f' x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) : f x ≤ f y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · obtain ⟨ξ, hξ, hslope⟩ := exists_slope_aux hf hx hy hlt
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have hξmem : ξ ∈ Set.Icc a b := ⟨le_trans hx.1 hξ.1.le, le_trans hξ.2.le hy.2⟩
    have h0 : 0 ≤ (f y - f x) / (y - x) := hslope ▸ hnn ξ hξmem
    have : 0 ≤ f y - f x := (div_nonneg_iff.mp h0).elim (fun h => h.1) (fun h => by linarith)
    linarith

private lemma strictMono_of_derivWithin_pos {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hpos' : ∀ x ∈ Set.Icc a b, 0 < f' x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x < y) : f x < f y := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_slope_aux hf hx hy hxy
  have hpos : 0 < y - x := sub_pos.mpr hxy
  have hξmem : ξ ∈ Set.Icc a b := ⟨le_trans hx.1 hξ.1.le, le_trans hξ.2.le hy.2⟩
  have h0 : 0 < (f y - f x) / (y - x) := hslope ▸ hpos' ξ hξmem
  have : 0 < f y - f x := (div_pos_iff.mp h0).elim (fun h => h.1) (fun h => by linarith)
  linarith

private lemma strictMono_eq_of_range_eq {f g : ℕ → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) :
    ∀ n, f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hmem_g : f n ∈ Set.range g := hr ▸ ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hmem_g
    have hmem_f : g n ∈ Set.range f := hr.symm ▸ ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := hmem_f
    have hnm : n ≤ m := by
      by_contra hlt
      have hmn : m < n := Nat.lt_of_not_le hlt
      have heq := ih m hmn
      have : f m < f n := hf hmn
      linarith
    have hnk : n ≤ k := by
      by_contra hlt
      have hkn : k < n := Nat.lt_of_not_le hlt
      have heq := ih k hkn
      have : g k < g n := hg hkn
      linarith
    have hmn : m ≤ n := by
      by_contra hlt
      have hnm' : n < m := Nat.lt_of_not_le hlt
      have hg_lt : g n < g m := hg hnm'
      have hf_le : f n ≤ f k := hf.monotone hnk
      linarith
    have hEq : m = n := Nat.le_antisymm hmn hnm
    subst hEq
    exact hm.symm

private lemma lift_phase {a b ω₀ : ℝ} {w : ℝ → ℝ} {z : ℝ → ℂ}
    (hab : a < b) (hω₀ : 0 < ω₀)
    (hznorm : ∀ x ∈ Set.Icc a b, ‖z x‖ = 1)
    (hzderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt z (Complex.I * ((ω₀ * w x : ℝ) : ℂ) * z x) (Set.Icc a b) x)
    (hza : z a = 1) :
    ∃ s : ℝ → ℝ, s a = 0 ∧
      (∀ x ∈ Set.Icc a b, HasDerivWithinAt s (w x) (Set.Icc a b) x) ∧
      (∀ x ∈ Set.Icc a b, Complex.exp (Complex.I * ((ω₀ * s x : ℝ) : ℂ)) = z x) := by
  have hzcont : ContinuousOn z (Set.Icc a b) := fun x hx => (hzderiv x hx).continuousWithinAt
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hz_uc := (CompactSpace.uniformContinuous_of_continuous hzcont.domRestrict)
  rw [Metric.uniformContinuous_iff] at hz_uc
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hz_uc 1 zero_lt_one
  have hδ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, dist x y < δ → dist (z x) (z y) < 1 :=
    fun x hx y hy hxy => hδ_sub (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  obtain ⟨m', hm'⟩ := exists_nat_one_div_lt (div_pos hδ_pos hba_pos)
  let m : ℕ := m' + 1
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm_step : (b - a) / (m : ℝ) < δ := by
    have h1 : (1 : ℝ) / (m : ℝ) < δ / (b - a) := by simpa [m] using hm'
    rw [div_lt_div_iff₀ hm_pos hba_pos] at h1
    rw [div_lt_iff₀ hm_pos]
    linarith
  let t : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / (m : ℝ))
  have ht0 : t 0 = a := by simp [t]
  have htm : t m = b := by
    dsimp [t]
    field_simp [hm_pos.ne']
    ring
  have ht_mono : Monotone t := fun j k hjk => by
    dsimp [t]
    have hle : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
    have hstep : 0 ≤ (b - a) / (m : ℝ) := by positivity
    nlinarith
  have ht_succ_sub : ∀ j, t (j + 1) - t j = (b - a) / (m : ℝ) := fun j => by
    dsimp [t]
    push_cast
    ring
  have ht_mem : ∀ k ≤ m, t k ∈ Set.Icc a b := fun k hk =>
    ⟨ht0 ▸ ht_mono (Nat.zero_le k), htm ▸ ht_mono hk⟩
  have hclose : ∀ j < m, ∀ x ∈ Set.Icc (t j) (t (j + 1)),
      ‖z x / z (t j) - 1‖ < 1 := by
    intro j hj x hx
    have hxmem : x ∈ Set.Icc a b :=
      ⟨le_trans (ht_mem j hj.le).1 hx.1, le_trans hx.2 (ht_mem (j + 1) hj).2⟩
    have htjmem : t j ∈ Set.Icc a b := ht_mem j hj.le
    have hdist_x : dist x (t j) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have : x - t j ≤ t (j + 1) - t j := sub_le_sub_right hx.2 (t j)
      linarith [ht_succ_sub j]
    have hdist_z : ‖z x - z (t j)‖ < 1 := by
      simpa [dist_eq_norm] using hδ x hxmem (t j) htjmem hdist_x
    have hnorm_tj : ‖z (t j)‖ = 1 := hznorm (t j) htjmem
    have hne : z (t j) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm_tj
      norm_num at hnorm_tj
    rw [show z x / z (t j) - 1 = (z x - z (t j)) / z (t j) by field_simp [hne]]
    rw [norm_div, hnorm_tj, div_one]
    exact hdist_z
  have hslit : ∀ j < m, ∀ x ∈ Set.Icc (t j) (t (j + 1)),
      z x / z (t j) ∈ Complex.slitPlane := by
    intro j hj x hx
    have hlt := hclose j hj x hx
    have hre : |(z x / z (t j) - 1).re| ≤ ‖z x / z (t j) - 1‖ :=
      Complex.abs_re_le_norm _
    have hre_pos : 0 < (z x / z (t j)).re := by
      have : -(z x / z (t j) - 1).re ≤ |(z x / z (t j) - 1).re| := neg_le_abs _
      simp only [Complex.sub_re, Complex.one_re] at this hre ⊢
      linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  let g : ℕ → ℝ → ℝ := fun j x => ((-Complex.I * Complex.log (z x / z (t j))).re) / ω₀
  have hg_zero : ∀ j, g j (t j) = 0 := fun j => by
    simp [g]
  have hg_exp : ∀ j < m, ∀ x ∈ Set.Icc (t j) (t (j + 1)),
      Complex.exp (Complex.I * ((ω₀ * g j x : ℝ) : ℂ)) = z x / z (t j) := by
    intro j hj x hx
    have hxmem : x ∈ Set.Icc a b :=
      ⟨le_trans (ht_mem j hj.le).1 hx.1, le_trans hx.2 (ht_mem (j + 1) hj).2⟩
    have htjmem : t j ∈ Set.Icc a b := ht_mem j hj.le
    have hnorm_div : ‖z x / z (t j)‖ = 1 := by
      rw [norm_div, hznorm x hxmem, hznorm (t j) htjmem, div_one]
    have hne : z x / z (t j) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm_div
      norm_num at hnorm_div
    have hlog_re : (Complex.log (z x / z (t j))).re = 0 := by
      rw [Complex.log_re, hnorm_div, Real.log_one]
    have harg : Complex.I * ((ω₀ * g j x : ℝ) : ℂ) = Complex.log (z x / z (t j)) := by
      dsimp [g]
      have hmul : ω₀ * ((-Complex.I * Complex.log (z x / z (t j))).re / ω₀) =
          (-Complex.I * Complex.log (z x / z (t j))).re := by
        field_simp [hω₀.ne']
      rw [hmul]
      apply Complex.ext
      · simp
        exact hlog_re.symm
      · simp
    rw [harg, Complex.exp_log hne]
  have hg_deriv : ∀ j < m, ∀ x ∈ Set.Icc (t j) (t (j + 1)),
      HasDerivWithinAt (g j) (w x) (Set.Icc (t j) (t (j + 1))) x := by
    intro j hj x hx
    have hxmem : x ∈ Set.Icc a b :=
      ⟨le_trans (ht_mem j hj.le).1 hx.1, le_trans hx.2 (ht_mem (j + 1) hj).2⟩
    have htjmem : t j ∈ Set.Icc a b := ht_mem j hj.le
    have hnorm_div : ‖z x / z (t j)‖ = 1 := by
      rw [norm_div, hznorm x hxmem, hznorm (t j) htjmem, div_one]
    have hne : z x / z (t j) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm_div
      norm_num at hnorm_div
    have hzx_ne : z x ≠ 0 := by
      intro h0
      have := hznorm x hxmem
      rw [h0, norm_zero] at this
      norm_num at this
    have hztj_ne : z (t j) ≠ 0 := by
      intro h0
      have := hznorm (t j) htjmem
      rw [h0, norm_zero] at this
      norm_num at this
    have hz_sub : HasDerivWithinAt (fun y => z y / z (t j))
        (Complex.I * ((ω₀ * w x : ℝ) : ℂ) * (z x / z (t j)))
        (Set.Icc (t j) (t (j + 1))) x := by
      have h1 := (hzderiv x hxmem).mono (Set.Icc_subset_Icc (ht_mem j hj.le).1 (ht_mem (j + 1) hj).2)
      simpa [mul_div_assoc] using h1.div_const (z (t j))
    have hlog := (Complex.hasDerivAt_log (hslit j hj x hx)).comp_hasDerivWithinAt x hz_sub
    have hsimp : (z x / z (t j))⁻¹ * (Complex.I * ((ω₀ * w x : ℝ) : ℂ) * (z x / z (t j))) =
        Complex.I * ((ω₀ * w x : ℝ) : ℂ) := by
      field_simp [hzx_ne, hztj_ne]
    rw [hsimp] at hlog
    have hmulI := hlog.const_mul (-Complex.I)
    have hmulI_simp : -Complex.I * (Complex.I * ((ω₀ * w x : ℝ) : ℂ)) = ((ω₀ * w x : ℝ) : ℂ) := by
      calc
        -Complex.I * (Complex.I * ((ω₀ * w x : ℝ) : ℂ))
            = (-(Complex.I * Complex.I)) * ((ω₀ * w x : ℝ) : ℂ) := by ring
        _ = ((ω₀ * w x : ℝ) : ℂ) := by simp
    rw [hmulI_simp] at hmulI
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x hmulI
    have hre_simp : Complex.reCLM ((ω₀ * w x : ℝ) : ℂ) = ω₀ * w x := Complex.ofReal_re _
    rw [hre_simp] at hre
    have hdiv := hre.div_const ω₀
    have hdiv_simp : ω₀ * w x / ω₀ = w x := by field_simp [hω₀.ne']
    rw [hdiv_simp] at hdiv
    exact hdiv
  let φ : ℕ → ℝ → ℝ := fun j x => g j (max (t j) (min x (t (j + 1))))
  let s : ℝ → ℝ := fun x => ∑ j ∈ Finset.range m, φ j x
  have hφ_eq : ∀ j x, x ∈ Set.Icc (t j) (t (j + 1)) → φ j x = g j x := by
    intro j x hx
    dsimp [φ]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hφ_le : ∀ j x, x ≤ t j → φ j x = 0 := by
    intro j x hx
    dsimp [φ]
    have h1 : min x (t (j + 1)) ≤ t j := le_trans (min_le_left _ _) hx
    rw [max_eq_left h1, hg_zero]
  have hφ_ge : ∀ j x, t (j + 1) ≤ x → φ j x = g j (t (j + 1)) := by
    intro j x hx
    dsimp [φ]
    rw [min_eq_right hx, max_eq_right (ht_mono (Nat.le_succ j))]
  have hs_a : s a = 0 := by
    dsimp [s]
    apply Finset.sum_eq_zero
    intro j _
    apply hφ_le
    rw [← ht0]
    exact ht_mono (Nat.zero_le j)
  have hs_exp : ∀ k ≤ m, ∀ x ∈ Set.Icc a (t k),
      Complex.exp (Complex.I * ((ω₀ * s x : ℝ) : ℂ)) = z x := by
    intro k hk
    induction k with
    | zero =>
      intro x hx
      rw [ht0] at hx
      have hxa : x = a := le_antisymm hx.2 hx.1
      subst hxa
      simp [hs_a, hza]
    | succ k ih =>
      intro x hx
      rcases le_or_gt x (t k) with hxk | hkx
      · exact ih (Nat.le_of_succ_le hk) x ⟨hx.1, hxk⟩
      · have hxk_mem : x ∈ Set.Icc (t k) (t (k + 1)) := ⟨hkx.le, hx.2⟩
        have htk_mem : t k ∈ Set.Icc a (t k) := ⟨(ht_mem k (Nat.le_of_succ_le hk)).1, le_rfl⟩
        have ih_tk := ih (Nat.le_of_succ_le hk) (t k) htk_mem
        have hs_diff : s x = s (t k) + g k x := by
          have hsub_sum : (∑ j ∈ Finset.range m, φ j x) - ∑ j ∈ Finset.range m, φ j (t k) =
              ∑ j ∈ Finset.range m, (φ j x - φ j (t k)) :=
            (Finset.sum_sub_distrib (fun j => φ j x) (fun j => φ j (t k))).symm
          have hterm : ∀ j ∈ Finset.range m,
              φ j x - φ j (t k) = if j = k then g k x else 0 := by
            intro j hj
            split_ifs with hjk
            · subst hjk
              rw [hφ_eq j x hxk_mem, hφ_le j (t j) le_rfl, sub_zero]
            · rcases lt_or_gt_of_ne hjk with hlt | hgt
              · have hle1 : t (j + 1) ≤ t k := ht_mono hlt
                have hle2 : t (j + 1) ≤ x := le_trans hle1 hxk_mem.1
                rw [hφ_ge j x hle2, hφ_ge j (t k) hle1, sub_self]
              · have hle1 : t k ≤ t j := ht_mono hgt.le
                have hle2 : x ≤ t j := le_trans hxk_mem.2 (ht_mono hgt)
                rw [hφ_le j x hle2, hφ_le j (t k) hle1, sub_self]
          have hsum_eq : ∑ j ∈ Finset.range m, (φ j x - φ j (t k)) = g k x := by
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
            simp [Finset.mem_range.mpr hk]
          change (∑ j ∈ Finset.range m, φ j x) = (∑ j ∈ Finset.range m, φ j (t k)) + g k x
          linarith [hsub_sum, hsum_eq]
        rw [hs_diff, mul_add, Complex.ofReal_add, mul_add, Complex.exp_add, ih_tk,
          hg_exp k hk x hxk_mem]
        have htjmem : t k ∈ Set.Icc a b := ht_mem k (Nat.le_of_succ_le hk)
        have hnorm_tk : ‖z (t k)‖ = 1 := hznorm (t k) htjmem
        have hne : z (t k) ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hnorm_tk
          norm_num at hnorm_tk
        field_simp [hne]
  have hs_deriv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt s (w x) (Set.Icc a b) x := by
    intro x hx
    have hleft_gt : a < x → HasDerivWithinAt s (w x) (Set.Icc a x) x := by
      intro hax
      have hex : ∃ k < m, t k < x ∧ x ≤ t (k + 1) := by
        have hb_ex : ∃ j, x ≤ t j := ⟨m, htm ▸ hx.2⟩
        let j := Nat.find hb_ex
        have hj_le : x ≤ t j := Nat.find_spec hb_ex
        have hj_pos : 0 < j := by
          by_contra h0
          have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
          rw [hj0, ht0] at hj_le
          linarith
        refine ⟨j - 1, ?_, ?_, ?_⟩
        · have hjm : j ≤ m := Nat.find_min' hb_ex (htm ▸ hx.2)
          omega
        · have hlt := Nat.find_min hb_ex (by omega : j - 1 < j)
          exact lt_of_not_ge hlt
        · simpa [Nat.sub_add_cancel hj_pos] using hj_le
      obtain ⟨k, hk, hkx1, hkx2⟩ := hex
      have hderiv_j : ∀ j ∈ Finset.range m,
          HasDerivWithinAt (φ j) (if j = k then w x else 0) (Set.Icc a x) x := by
        intro j _
        split_ifs with hjk
        · subst hjk
          have hmem_k : x ∈ Set.Icc (t j) (t (j + 1)) := ⟨hkx1.le, hkx2⟩
          have hgd := hg_deriv j hk x hmem_k
          have hsub : Set.Icc (t j) x ⊆ Set.Icc (t j) (t (j + 1)) :=
            Set.Icc_subset_Icc_right hkx2
          have hgd' := hgd.mono hsub
          have hcongr : Set.EqOn (φ j) (g j) (Set.Icc (t j) x) :=
            fun y hy => hφ_eq j y ⟨hy.1, le_trans hy.2 hkx2⟩
          have hφd : HasDerivWithinAt (φ j) (w x) (Set.Icc (t j) x) x :=
            hgd'.congr hcongr (hcongr ⟨hkx1.le, le_rfl⟩)
          have hnhds : Set.Icc (t j) x ∈ nhdsWithin x (Set.Icc a x) := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            refine ⟨Set.Ioi (t j), isOpen_Ioi.mem_nhds hkx1, ?_⟩
            intro y hy
            exact ⟨hy.1.le, hy.2.2⟩
          exact hφd.mono_of_mem_nhdsWithin hnhds
        · rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hle : t (j + 1) < x := lt_of_le_of_lt (ht_mono hlt) hkx1
            have hnhds : Set.Ioi (t (j + 1)) ∈ nhds x := isOpen_Ioi.mem_nhds hle
            have hcongr : Set.EqOn (φ j) (fun _ => g j (t (j + 1))) (Set.Ioi (t (j + 1))) :=
              fun y hy => hφ_ge j y (le_of_lt hy)
            have hd := (hasDerivAt_const x (g j (t (j + 1)))).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnhds hcongr)
            exact hd.hasDerivWithinAt
          · have hle : x ≤ t j := le_trans hkx2 (ht_mono (Nat.succ_le_of_lt hgt))
            have hcongr : Set.EqOn (φ j) (fun _ => 0) (Set.Icc a x) :=
              fun y hy => hφ_le j y (le_trans hy.2 hle)
            exact (hasDerivWithinAt_const x (Set.Icc a x) 0).congr hcongr (hcongr ⟨hax.le, le_rfl⟩)
      have hsum := HasDerivWithinAt.sum hderiv_j
      have hs_eq : (∑ i ∈ Finset.range m, φ i) = s := by
        funext y
        simp [s]
      rw [hs_eq] at hsum
      simpa [Finset.mem_range.mpr hk] using hsum
    have hright_lt : x < b → HasDerivWithinAt s (w x) (Set.Icc x b) x := by
      intro hxb
      have hex : ∃ k < m, t k ≤ x ∧ x < t (k + 1) := by
        have hb_ex : ∃ j, x < t j := ⟨m, htm ▸ hxb⟩
        let j := Nat.find hb_ex
        have hj_lt : x < t j := Nat.find_spec hb_ex
        have hj_pos : 0 < j := by
          by_contra h0
          have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
          rw [hj0, ht0] at hj_lt
          linarith [hx.1]
        refine ⟨j - 1, ?_, ?_, ?_⟩
        · have hjm : j ≤ m := Nat.find_min' hb_ex (htm ▸ hxb)
          omega
        · have hle := Nat.find_min hb_ex (by omega : j - 1 < j)
          exact le_of_not_gt hle
        · simpa [Nat.sub_add_cancel hj_pos] using hj_lt
      obtain ⟨k, hk, hkx1, hkx2⟩ := hex
      have hderiv_j : ∀ j ∈ Finset.range m,
          HasDerivWithinAt (φ j) (if j = k then w x else 0) (Set.Icc x b) x := by
        intro j _
        split_ifs with hjk
        · subst hjk
          have hmem_k : x ∈ Set.Icc (t j) (t (j + 1)) := ⟨hkx1, hkx2.le⟩
          have hgd := hg_deriv j hk x hmem_k
          have hsub : Set.Icc x (t (j + 1)) ⊆ Set.Icc (t j) (t (j + 1)) :=
            Set.Icc_subset_Icc_left hkx1
          have hgd' := hgd.mono hsub
          have hcongr : Set.EqOn (φ j) (g j) (Set.Icc x (t (j + 1))) :=
            fun y hy => hφ_eq j y ⟨le_trans hkx1 hy.1, hy.2⟩
          have hφd : HasDerivWithinAt (φ j) (w x) (Set.Icc x (t (j + 1))) x :=
            hgd'.congr hcongr (hcongr ⟨le_rfl, hkx2.le⟩)
          have hnhds : Set.Icc x (t (j + 1)) ∈ nhdsWithin x (Set.Icc x b) := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            refine ⟨Set.Iio (t (j + 1)), isOpen_Iio.mem_nhds hkx2, ?_⟩
            intro y hy
            exact ⟨hy.2.1, hy.1.le⟩
          exact hφd.mono_of_mem_nhdsWithin hnhds
        · rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hle : t (j + 1) ≤ x := le_trans (ht_mono hlt) hkx1
            have hcongr : Set.EqOn (φ j) (fun _ => g j (t (j + 1))) (Set.Icc x b) :=
              fun y hy => hφ_ge j y (le_trans hle hy.1)
            exact (hasDerivWithinAt_const x (Set.Icc x b) (g j (t (j + 1)))).congr
              hcongr (hcongr ⟨le_rfl, hxb.le⟩)
          · have hle : x < t j := lt_of_lt_of_le hkx2 (ht_mono (Nat.succ_le_of_lt hgt))
            have hnhds : Set.Iio (t j) ∈ nhds x := isOpen_Iio.mem_nhds hle
            have hcongr : Set.EqOn (φ j) (fun _ => 0) (Set.Iio (t j)) :=
              fun y hy => hφ_le j y (le_of_lt hy)
            have hd := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnhds hcongr)
            exact hd.hasDerivWithinAt
      have hsum := HasDerivWithinAt.sum hderiv_j
      have hs_eq : (∑ i ∈ Finset.range m, φ i) = s := by
        funext y
        simp [s]
      rw [hs_eq] at hsum
      simpa [Finset.mem_range.mpr hk] using hsum
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact hright_lt hab
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact hleft_gt hab
      · have hunion : Set.Icc a x ∪ Set.Icc x b = Set.Icc a b := by
          ext y
          simp only [Set.mem_union, Set.mem_Icc]
          constructor
          · rintro (⟨hay, hyx⟩ | ⟨hxy, hyb⟩)
            · exact ⟨hay, le_trans hyx hx.2⟩
            · exact ⟨le_trans hx.1 hxy, hyb⟩
          · rintro ⟨hay, hyb⟩
            rcases le_total y x with hyx | hxy
            · exact Or.inl ⟨hay, hyx⟩
            · exact Or.inr ⟨hxy, hyb⟩
        rw [← hunion]
        exact (hleft_gt hax).union (hright_lt hxb)
  refine ⟨s, hs_a, hs_deriv, fun x hx => hs_exp m le_rfl x ⟨hx.1, htm.symm ▸ hx.2⟩⟩

end OMA.Proof_mo_353604

theorem OMA.solution : type_of% @OMA.S_mo_353604.main := by
  intro a b A c p q w hab hA hc hw D N hD hN hD0 hDeq hNeq
  let L₀ : ℝ := D 0
  have hL₀_pos : 0 < L₀ := hD0
  have hEigen₀ : OMA.S_mo_353604.Eigen p q w a b L₀ true := (hDeq L₀).mpr ⟨0, rfl⟩
  obtain ⟨y₀, v₀, ⟨x₀, hx₀, hy₀⟩, hode₀, hy₀_a, hy₀_b⟩ := hEigen₀
  have hwp : ∀ x ∈ Set.Icc a b, 0 < p x := by
    intro x hx
    have hwx := (hw x hx).1
    have hpxw := (hw x hx).2.1
    by_contra hle
    have : p x * w x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hwx.le
    linarith
  have hE_const : ∃ E₀ : ℝ, 0 < E₀ ∧
      ∀ x ∈ Set.Icc a b, v₀ x ^ 2 + A * (c + L₀) * y₀ x ^ 2 = E₀ := by
    let E : ℝ → ℝ := fun x => v₀ x ^ 2 + A * (c + L₀) * y₀ x ^ 2
    have hE_deriv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt E 0 (Set.Icc a b) x := by
      intro x hx
      have hy_d := (hode₀ x hx).1
      have hv_d := (hode₀ x hx).2
      have h1 := hv_d.pow 2
      have h2 := (hy_d.pow 2).const_mul (A * (c + L₀))
      have hsum := h1.add h2
      have hpxw := (hw x hx).2.1
      have hqx := (hw x hx).2.2
      have hpne : p x ≠ 0 := (hwp x hx).ne'
      have hzero : 2 * v₀ x ^ (2 - 1) * (-(q x + L₀ * w x) * y₀ x) +
          A * (c + L₀) * (2 * y₀ x ^ (2 - 1) * (v₀ x / p x)) = 0 := by
        rw [hqx]
        have hAp : A / p x = w x := by field_simp [hpne]; exact hpxw.symm
        calc
          2 * v₀ x ^ (2 - 1) * (-(c * w x + L₀ * w x) * y₀ x) +
              A * (c + L₀) * (2 * y₀ x ^ (2 - 1) * (v₀ x / p x))
              = -2 * (c + L₀) * w x * v₀ x * y₀ x +
                2 * (c + L₀) * (A / p x) * v₀ x * y₀ x := by norm_num; ring
          _ = 0 := by rw [hAp]; ring
      change HasDerivWithinAt E _ (Set.Icc a b) x at hsum
      exact hsum.congr_deriv hzero
    have hE_eq : ∀ x ∈ Set.Icc a b, E x = E x₀ :=
      fun x hx => OMA.Proof_mo_353604.eq_of_derivWithin_zero hE_deriv hx hx₀
    have hE₀_pos : 0 < E x₀ := by
      dsimp [E]
      have h1 : 0 ≤ v₀ x₀ ^ 2 := sq_nonneg _
      have h2 : 0 < A * (c + L₀) * y₀ x₀ ^ 2 := by
        apply mul_pos (mul_pos hA (by linarith))
        exact sq_pos_of_ne_zero hy₀
      linarith
    exact ⟨E x₀, hE₀_pos, hE_eq⟩
  obtain ⟨E₀, hE₀_pos, hE₀⟩ := hE_const
  let sgn : ℝ := if 0 ≤ v₀ a then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp [sgn]
    split_ifs <;> norm_num
  have hva_sq : v₀ a ^ 2 = E₀ := by
    have ha := hE₀ a ⟨le_rfl, hab.le⟩
    rw [hy₀_a] at ha
    ring_nf at ha
    exact ha
  have hsgn_va : sgn * v₀ a = Real.sqrt E₀ := by
    have hva_abs : |v₀ a| = Real.sqrt E₀ := by
      rw [← Real.sqrt_sq_eq_abs, hva_sq]
    dsimp [sgn]
    split_ifs with h
    · rw [one_mul, ← abs_of_nonneg h, hva_abs]
    · have hlt : v₀ a < 0 := not_le.mp h
      rw [neg_one_mul, ← abs_of_neg hlt, hva_abs]
  let ω₀ : ℝ := Real.sqrt ((c + L₀) / A)
  have hω₀_pos : 0 < ω₀ := Real.sqrt_pos.mpr (div_pos (by linarith) hA)
  have hω₀_sq : A * ω₀ ^ 2 = c + L₀ := by
    dsimp [ω₀]
    rw [Real.sq_sqrt (div_nonneg (by linarith) hA.le)]
    field_simp [hA.ne']
  have hAω₀_sq : (A * ω₀) ^ 2 = A * (c + L₀) := by
    calc
      (A * ω₀) ^ 2 = A * (A * ω₀ ^ 2) := by ring
      _ = A * (c + L₀) := by rw [hω₀_sq]
  have hsqrt_AcL : Real.sqrt (A * (c + L₀)) = A * ω₀ := by
    rw [← hAω₀_sq, Real.sqrt_sq (mul_nonneg hA.le hω₀_pos.le)]
  let z : ℝ → ℂ := fun x =>
    ((sgn * v₀ x : ℝ) : ℂ) / (Real.sqrt E₀ : ℂ) +
      Complex.I * (((sgn * (A * ω₀) * y₀ x : ℝ) : ℂ) / (Real.sqrt E₀ : ℂ))
  have hz_norm : ∀ x ∈ Set.Icc a b, ‖z x‖ = 1 := by
    intro x hx
    have hnormSq : Complex.normSq (z x) = 1 := by
      rw [Complex.normSq_apply]
      have hre : (z x).re = sgn * v₀ x / Real.sqrt E₀ := by simp [z]
      have him : (z x).im = sgn * (A * ω₀) * y₀ x / Real.sqrt E₀ := by simp [z]
      rw [hre, him]
      have hsqE : Real.sqrt E₀ ^ 2 = E₀ := Real.sq_sqrt hE₀_pos.le
      calc
        (sgn * v₀ x / Real.sqrt E₀) * (sgn * v₀ x / Real.sqrt E₀) +
            (sgn * (A * ω₀) * y₀ x / Real.sqrt E₀) * (sgn * (A * ω₀) * y₀ x / Real.sqrt E₀)
            = sgn ^ 2 * (v₀ x ^ 2 + (A * ω₀) ^ 2 * y₀ x ^ 2) / Real.sqrt E₀ ^ 2 := by ring
        _ = 1 * (v₀ x ^ 2 + A * (c + L₀) * y₀ x ^ 2) / E₀ := by
            rw [hsgn_sq, hAω₀_sq, hsqE]
        _ = 1 := by rw [hE₀ x hx, one_mul, div_self hE₀_pos.ne']
    have hnsq : ‖z x‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, hnormSq]
    nlinarith [norm_nonneg (z x)]
  have hz_a : z a = 1 := by
    dsimp [z]
    rw [hy₀_a, hsgn_va]
    have hsqrt_ne : (Real.sqrt E₀ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hE₀_pos).ne'
    simp [div_self hsqrt_ne]
  have hz_deriv : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt z (Complex.I * ((ω₀ * w x : ℝ) : ℂ) * z x) (Set.Icc a b) x := by
    intro x hx
    have hy_d := (hode₀ x hx).1
    have hv_d := (hode₀ x hx).2
    have hre_d : HasDerivWithinAt (fun t => sgn * v₀ t / Real.sqrt E₀)
        (sgn * (-(q x + L₀ * w x) * y₀ x) / Real.sqrt E₀) (Set.Icc a b) x :=
      (hv_d.const_mul sgn).div_const (Real.sqrt E₀)
    have him_d : HasDerivWithinAt (fun t => sgn * (A * ω₀) * y₀ t / Real.sqrt E₀)
        (sgn * (A * ω₀) * (v₀ x / p x) / Real.sqrt E₀) (Set.Icc a b) x :=
      (hy_d.const_mul (sgn * (A * ω₀))).div_const (Real.sqrt E₀)
    have hc1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x hre_d
    have hc2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x him_d).const_mul Complex.I
    have hsum := hc1.add hc2
    have hpxw := (hw x hx).2.1
    have hqx := (hw x hx).2.2
    have hpne : p x ≠ 0 := (hwp x hx).ne'
    have hEq_deriv : Complex.ofRealCLM (sgn * (-(q x + L₀ * w x) * y₀ x) / √E₀) +
        Complex.I * Complex.ofRealCLM (sgn * (A * ω₀) * (v₀ x / p x) / √E₀) =
        Complex.I * ((ω₀ * w x : ℝ) : ℂ) * z x := by
      have hAp : A / p x = w x := by field_simp [hpne]; exact hpxw.symm
      apply Complex.ext
      · simp [z, hqx]
        calc
          sgn * ((-(L₀ * w x) + -(c * w x)) * y₀ x) / Real.sqrt E₀
              = -((c + L₀) * sgn * w x * y₀ x / Real.sqrt E₀) := by ring
          _ = -((A * ω₀ ^ 2) * sgn * w x * y₀ x / Real.sqrt E₀) := by rw [hω₀_sq]
          _ = -(ω₀ * w x * (sgn * (A * ω₀) * y₀ x / Real.sqrt E₀)) := by ring
      · simp [z]
        calc
          sgn * (A * ω₀) * (v₀ x / p x) / Real.sqrt E₀
              = ω₀ * (A / p x) * sgn * v₀ x / Real.sqrt E₀ := by ring
          _ = ω₀ * w x * sgn * v₀ x / Real.sqrt E₀ := by rw [hAp]
          _ = ω₀ * w x * (sgn * v₀ x / Real.sqrt E₀) := by ring
    refine (hsum.congr (fun t _ => ?_) ?_).congr_deriv hEq_deriv
    · simp [z, Complex.ofReal_div]
    · simp [z, Complex.ofReal_div]
  obtain ⟨s, hsa, hs_deriv, hs_exp⟩ :=
    OMA.Proof_mo_353604.lift_phase hab hω₀_pos hz_norm hz_deriv hz_a
  let M : ℝ := s b
  have hM_pos : 0 < M := by
    have := OMA.Proof_mo_353604.strictMono_of_derivWithin_pos hs_deriv
      (fun x hx => (hw x hx).1) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    simpa [M, hsa] using this
  -- Characterize non-positive L ≤ -c
  have hno_dir_le : ∀ L ≤ -c, ¬ OMA.S_mo_353604.Eigen p q w a b L true := by
    intro L hL hEig
    obtain ⟨y, v, ⟨x₁, hx₁, hy₁⟩, hode, hya, hyb⟩ := hEig
    let φ : ℝ → ℝ := fun x => y x * v x
    have hφ_deriv : ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt φ (v x ^ 2 / p x + (-c - L) * w x * y x ^ 2) (Set.Icc a b) x := by
      intro x hx
      have hy_d := (hode x hx).1
      have hv_d := (hode x hx).2
      have hmul := hy_d.mul hv_d
      have hqx := (hw x hx).2.2
      have hEq : (v x / p x) * v x + y x * (-(q x + L * w x) * y x) =
          v x ^ 2 / p x + (-c - L) * w x * y x ^ 2 := by
        rw [hqx]
        ring
      change HasDerivWithinAt φ ((v x / p x) * v x + y x * (-(q x + L * w x) * y x))
        (Set.Icc a b) x at hmul
      exact hmul.congr_deriv hEq
    have hφ_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ v x ^ 2 / p x + (-c - L) * w x * y x ^ 2 := by
      intro x hx
      have h1 : 0 ≤ v x ^ 2 / p x := div_nonneg (sq_nonneg _) (hwp x hx).le
      have h2 : 0 ≤ (-c - L) * w x * y x ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (hw x hx).1.le) (sq_nonneg _)
      linarith
    have hφ_zero : ∀ x ∈ Set.Icc a b, φ x = 0 := by
      intro x hx
      have h1 : φ a ≤ φ x := OMA.Proof_mo_353604.mono_of_derivWithin_nonneg
        hφ_deriv hφ_nonneg ⟨le_rfl, hab.le⟩ hx hx.1
      have h2 : φ x ≤ φ b := OMA.Proof_mo_353604.mono_of_derivWithin_nonneg
        hφ_deriv hφ_nonneg hx ⟨hab.le, le_rfl⟩ hx.2
      have hφa : φ a = 0 := by simp [φ, hya]
      have hφb : φ b = 0 := by simp [φ, hyb]
      linarith
    have hv_zero : ∀ x ∈ Set.Icc a b, v x = 0 := by
      intro x hx
      have h0 : HasDerivWithinAt φ 0 (Set.Icc a b) x :=
        (hasDerivWithinAt_const x (Set.Icc a b) 0).congr hφ_zero (hφ_zero x hx)
      have hud : UniqueDiffWithinAt ℝ (Set.Icc a b) x := uniqueDiffOn_Icc hab x hx
      have hderiv_eq : v x ^ 2 / p x + (-c - L) * w x * y x ^ 2 = 0 := by
        have hu := hud.eq (hφ_deriv x hx).hasFDerivWithinAt h0.hasFDerivWithinAt
        simpa using congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) hu
      have h1 : 0 ≤ v x ^ 2 / p x := div_nonneg (sq_nonneg _) (hwp x hx).le
      have h2 : 0 ≤ (-c - L) * w x * y x ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (hw x hx).1.le) (sq_nonneg _)
      have hsq : v x ^ 2 / p x = 0 := by linarith
      have : v x ^ 2 = 0 := (div_eq_zero_iff.mp hsq).resolve_right (hwp x hx).ne'
      exact sq_eq_zero_iff.mp this
    have hy_deriv0 : ∀ x ∈ Set.Icc a b, HasDerivWithinAt y 0 (Set.Icc a b) x := by
      intro x hx
      have := (hode x hx).1
      rw [hv_zero x hx, zero_div] at this
      exact this
    have hy_eq : y x₁ = y a :=
      OMA.Proof_mo_353604.eq_of_derivWithin_zero hy_deriv0 hx₁ ⟨le_rfl, hab.le⟩
    rw [hya] at hy_eq
    exact hy₁ hy_eq
  have hno_neu_lt : ∀ L < -c, ¬ OMA.S_mo_353604.Eigen p q w a b L false := by
    intro L hL hEig
    obtain ⟨y, v, ⟨x₁, hx₁, hy₁⟩, hode, hva, hvb⟩ := hEig
    let φ : ℝ → ℝ := fun x => y x * v x
    have hφ_deriv : ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt φ (v x ^ 2 / p x + (-c - L) * w x * y x ^ 2) (Set.Icc a b) x := by
      intro x hx
      have hmul := (hode x hx).1.mul (hode x hx).2
      have hqx := (hw x hx).2.2
      have hEq : (v x / p x) * v x + y x * (-(q x + L * w x) * y x) =
          v x ^ 2 / p x + (-c - L) * w x * y x ^ 2 := by
        rw [hqx]; ring
      change HasDerivWithinAt φ ((v x / p x) * v x + y x * (-(q x + L * w x) * y x))
        (Set.Icc a b) x at hmul
      exact hmul.congr_deriv hEq
    have hφ_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ v x ^ 2 / p x + (-c - L) * w x * y x ^ 2 := by
      intro x hx
      exact add_nonneg (div_nonneg (sq_nonneg _) (hwp x hx).le)
        (mul_nonneg (mul_nonneg (by linarith) (hw x hx).1.le) (sq_nonneg _))
    have hφ_zero : ∀ x ∈ Set.Icc a b, φ x = 0 := by
      intro x hx
      have h1 := OMA.Proof_mo_353604.mono_of_derivWithin_nonneg
        hφ_deriv hφ_nonneg ⟨le_rfl, hab.le⟩ hx hx.1
      have h2 := OMA.Proof_mo_353604.mono_of_derivWithin_nonneg
        hφ_deriv hφ_nonneg hx ⟨hab.le, le_rfl⟩ hx.2
      have hφa : φ a = 0 := by simp [φ, hva]
      have hφb : φ b = 0 := by simp [φ, hvb]
      linarith
    have h0 : HasDerivWithinAt φ 0 (Set.Icc a b) x₁ :=
      (hasDerivWithinAt_const x₁ (Set.Icc a b) 0).congr hφ_zero (hφ_zero x₁ hx₁)
    have hud : UniqueDiffWithinAt ℝ (Set.Icc a b) x₁ := uniqueDiffOn_Icc hab x₁ hx₁
    have hderiv_eq : v x₁ ^ 2 / p x₁ + (-c - L) * w x₁ * y x₁ ^ 2 = 0 := by
      have hu := hud.eq (hφ_deriv x₁ hx₁).hasFDerivWithinAt h0.hasFDerivWithinAt
      simpa using congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) hu
    have h1 : 0 ≤ v x₁ ^ 2 / p x₁ := div_nonneg (sq_nonneg _) (hwp x₁ hx₁).le
    have h2 : 0 ≤ (-c - L) * w x₁ * y x₁ ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (hw x₁ hx₁).1.le) (sq_nonneg _)
    have hterm2 : (-c - L) * w x₁ * y x₁ ^ 2 = 0 := by linarith
    have hcL_pos : 0 < (-c - L) * w x₁ := mul_pos (by linarith) (hw x₁ hx₁).1
    have hysq : y x₁ ^ 2 = 0 := (mul_eq_zero.mp hterm2).resolve_left hcL_pos.ne'
    exact hy₁ (sq_eq_zero_iff.mp hysq)
  have hneu_neg_c : OMA.S_mo_353604.Eigen p q w a b (-c) false := by
    refine ⟨fun _ => 1, fun _ => 0, ⟨a, ⟨le_rfl, hab.le⟩, one_ne_zero⟩, ?_, rfl, rfl⟩
    intro x hx
    refine ⟨?_, ?_⟩
    · simpa using hasDerivWithinAt_const x (Set.Icc a b) (1 : ℝ)
    · have hqx := (hw x hx).2.2
      have h0 : -(q x + -c * w x) * (fun _ : ℝ => (1 : ℝ)) x = 0 := by dsimp; rw [hqx]; ring
      exact (hasDerivWithinAt_const x (Set.Icc a b) (0 : ℝ)).congr_deriv h0.symm
  -- Helper for L > -c: Wronskian invariance
  have hwronskian : ∀ (L : ℝ) (y v : ℝ → ℝ), -c < L →
      (∀ x ∈ Set.Icc a b, HasDerivWithinAt y (v x / p x) (Set.Icc a b) x ∧
        HasDerivWithinAt v (-(q x + L * w x) * y x) (Set.Icc a b) x) →
      let ω := Real.sqrt ((c + L) / A)
      ∀ x ∈ Set.Icc a b,
        v x = v a * Real.cos (ω * s x) - A * ω * y a * Real.sin (ω * s x) ∧
        A * ω * y x = v a * Real.sin (ω * s x) + A * ω * y a * Real.cos (ω * s x) := by
    intro L y v hL hode ω x hx
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos (by linarith) hA)
    have hω_sq : A * ω ^ 2 = c + L := by
      dsimp [ω]
      rw [Real.sq_sqrt (div_nonneg (by linarith) hA.le)]
      field_simp [hA.ne']
    let α : ℝ → ℝ := fun t => v t * Real.cos (ω * s t) + A * ω * y t * Real.sin (ω * s t)
    let β : ℝ → ℝ := fun t => v t * Real.sin (ω * s t) - A * ω * y t * Real.cos (ω * s t)
    have hα_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt α 0 (Set.Icc a b) t := by
      intro t ht
      have hy_d := (hode t ht).1
      have hv_d := (hode t ht).2
      have hcos_d := (Real.hasDerivAt_cos (ω * s t)).comp_hasDerivWithinAt t
        ((hs_deriv t ht).const_mul ω)
      have hsin_d := (Real.hasDerivAt_sin (ω * s t)).comp_hasDerivWithinAt t
        ((hs_deriv t ht).const_mul ω)
      have hterm1 := hv_d.mul hcos_d
      have hterm2 := (hy_d.const_mul (A * ω)).mul hsin_d
      have hsum := hterm1.add hterm2
      have hptw := (hw t ht).2.1
      have hqt := (hw t ht).2.2
      have hpne : p t ≠ 0 := (hwp t ht).ne'
      have hAp : A / p t = w t := by field_simp [hpne]; exact hptw.symm
      have hzero : -(q t + L * w t) * y t * Real.cos (ω * s t) +
          v t * (-Real.sin (ω * s t) * (ω * w t)) +
          (A * ω * (v t / p t) * Real.sin (ω * s t) +
            A * ω * y t * (Real.cos (ω * s t) * (ω * w t))) = 0 := by
        rw [hqt]
        calc
          -(c * w t + L * w t) * y t * Real.cos (ω * s t) +
              v t * (-Real.sin (ω * s t) * (ω * w t)) +
              (A * ω * (v t / p t) * Real.sin (ω * s t) +
                A * ω * y t * (Real.cos (ω * s t) * (ω * w t)))
              = (A * ω ^ 2 - (c + L)) * w t * y t * Real.cos (ω * s t) +
                ω * ((A / p t) - w t) * v t * Real.sin (ω * s t) := by ring
          _ = 0 := by rw [hω_sq, hAp]; ring
      change HasDerivWithinAt α _ (Set.Icc a b) t at hsum
      exact hsum.congr_deriv hzero
    have hβ_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt β 0 (Set.Icc a b) t := by
      intro t ht
      have hy_d := (hode t ht).1
      have hv_d := (hode t ht).2
      have hcos_d := (Real.hasDerivAt_cos (ω * s t)).comp_hasDerivWithinAt t
        ((hs_deriv t ht).const_mul ω)
      have hsin_d := (Real.hasDerivAt_sin (ω * s t)).comp_hasDerivWithinAt t
        ((hs_deriv t ht).const_mul ω)
      have hterm1 := hv_d.mul hsin_d
      have hterm2 := (hy_d.const_mul (A * ω)).mul hcos_d
      have hsub := hterm1.sub hterm2
      have hptw := (hw t ht).2.1
      have hqt := (hw t ht).2.2
      have hpne : p t ≠ 0 := (hwp t ht).ne'
      have hAp : A / p t = w t := by field_simp [hpne]; exact hptw.symm
      have hzero : -(q t + L * w t) * y t * Real.sin (ω * s t) +
          v t * (Real.cos (ω * s t) * (ω * w t)) -
          (A * ω * (v t / p t) * Real.cos (ω * s t) +
            A * ω * y t * (-Real.sin (ω * s t) * (ω * w t))) = 0 := by
        rw [hqt]
        calc
          -(c * w t + L * w t) * y t * Real.sin (ω * s t) +
              v t * (Real.cos (ω * s t) * (ω * w t)) -
              (A * ω * (v t / p t) * Real.cos (ω * s t) +
                A * ω * y t * (-Real.sin (ω * s t) * (ω * w t)))
              = (A * ω ^ 2 - (c + L)) * w t * y t * Real.sin (ω * s t) +
                ω * (w t - A / p t) * v t * Real.cos (ω * s t) := by ring
          _ = 0 := by rw [hω_sq, hAp]; ring
      change HasDerivWithinAt β _ (Set.Icc a b) t at hsub
      exact hsub.congr_deriv hzero
    have hα_eq : α x = v a := by
      have h := OMA.Proof_mo_353604.eq_of_derivWithin_zero hα_deriv hx ⟨le_rfl, hab.le⟩
      simpa [α, hsa] using h
    have hβ_eq : β x = -(A * ω * y a) := by
      have h := OMA.Proof_mo_353604.eq_of_derivWithin_zero hβ_deriv hx ⟨le_rfl, hab.le⟩
      simpa [β, hsa] using h
    have hsc := Real.sin_sq_add_cos_sq (ω * s x)
    constructor
    · calc
        v x = (v x * Real.cos (ω * s x) + A * ω * y x * Real.sin (ω * s x)) * Real.cos (ω * s x) +
              (v x * Real.sin (ω * s x) - A * ω * y x * Real.cos (ω * s x)) * Real.sin (ω * s x) := by
            have := congrArg (fun u => v x * u) hsc
            linarith
        _ = α x * Real.cos (ω * s x) + β x * Real.sin (ω * s x) := rfl
        _ = v a * Real.cos (ω * s x) - A * ω * y a * Real.sin (ω * s x) := by
            rw [hα_eq, hβ_eq]; ring
    · calc
        A * ω * y x =
            (v x * Real.cos (ω * s x) + A * ω * y x * Real.sin (ω * s x)) * Real.sin (ω * s x) -
              (v x * Real.sin (ω * s x) - A * ω * y x * Real.cos (ω * s x)) * Real.cos (ω * s x) := by
            have := congrArg (fun u => A * ω * y x * u) hsc
            linarith
        _ = α x * Real.sin (ω * s x) - β x * Real.cos (ω * s x) := rfl
        _ = v a * Real.sin (ω * s x) + A * ω * y a * Real.cos (ω * s x) := by
            rw [hα_eq, hβ_eq]; ring
  let lam : ℕ → ℝ := fun k => A * ((((k + 1 : ℕ) : ℝ) * Real.pi / M) ^ 2) - c
  have hlam_strict : StrictMono lam := fun j k hjk => by
    dsimp [lam]
    have hj_lt : (((j + 1 : ℕ) : ℝ) * Real.pi / M) < (((k + 1 : ℕ) : ℝ) * Real.pi / M) := by
      apply div_lt_div_of_pos_right _ hM_pos
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.succ_lt_succ hjk)) Real.pi_pos
    have hj_nn : 0 ≤ ((j + 1 : ℕ) : ℝ) * Real.pi / M := by positivity
    have hsq : (((j + 1 : ℕ) : ℝ) * Real.pi / M) ^ 2 < (((k + 1 : ℕ) : ℝ) * Real.pi / M) ^ 2 :=
      pow_lt_pow_left₀ hj_lt hj_nn (by norm_num)
    nlinarith
  have hdir_iff : ∀ L, OMA.S_mo_353604.Eigen p q w a b L true ↔ L ∈ Set.range lam := by
    intro L
    constructor
    · intro hEig
      have hLgt : -c < L := by
        by_contra hle
        exact hno_dir_le L (not_lt.mp hle) hEig
      obtain ⟨y, v, ⟨x₁, hx₁, hy₁⟩, hode, hya, hyb⟩ := hEig
      let ω := Real.sqrt ((c + L) / A)
      have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos (by linarith) hA)
      have hω_sq : A * ω ^ 2 = c + L := by
        dsimp [ω]
        rw [Real.sq_sqrt (div_nonneg (by linarith) hA.le)]
        field_simp [hA.ne']
      have hwa : v a ≠ 0 := by
        intro hva0
        have hsol := hwronskian L y v hLgt hode x₁ hx₁
        have hzero : A * ω * y x₁ = 0 := by
          rw [hsol.2, hva0, hya]
          ring
        have hAω_ne : A * ω ≠ 0 := (mul_pos hA hω_pos).ne'
        exact hy₁ ((mul_eq_zero.mp hzero).resolve_left hAω_ne)
      have hsolb := hwronskian L y v hLgt hode b ⟨hab.le, le_rfl⟩
      have hsin0 : Real.sin (ω * M) = 0 := by
        have h0 : 0 = v a * Real.sin (ω * M) := by
          simpa [M, hyb, hya] using hsolb.2
        exact (mul_eq_zero.mp h0.symm).resolve_left hwa
      rw [Real.sin_eq_zero_iff] at hsin0
      obtain ⟨m, hm⟩ := hsin0
      have hm_pos : 0 < m := by
        have h1 : 0 < ω * M := mul_pos hω_pos hM_pos
        rw [← hm] at h1
        have : (0 : ℝ) < (m : ℝ) := (mul_pos_iff.mp h1).elim (fun h => h.1)
          (fun h => absurd Real.pi_pos (not_lt.mpr h.2.le))
        exact Int.cast_pos.mp this
      lift (m - 1) to ℕ using (by omega) with k hk
      refine ⟨k, ?_⟩
      have hkm : ((k + 1 : ℕ) : ℝ) = (m : ℝ) := by
        have : (k : ℤ) + 1 = m := by omega
        exact_mod_cast this
      have hω_eq : ω = ((k + 1 : ℕ) : ℝ) * Real.pi / M := by
        rw [hkm]
        field_simp [hM_pos.ne']
        exact hm.symm
      dsimp [lam]
      rw [← hω_eq, hω_sq]
      ring
    · rintro ⟨k, rfl⟩
      let ω := ((k + 1 : ℕ) : ℝ) * Real.pi / M
      have hω_pos : 0 < ω := by positivity
      have hω_sq : A * ω ^ 2 = c + lam k := by
        dsimp [lam, ω]
        ring
      let y : ℝ → ℝ := fun x => Real.sin (ω * s x)
      let v : ℝ → ℝ := fun x => A * ω * Real.cos (ω * s x)
      refine ⟨y, v, ?_, ?_, ?_, ?_⟩
      · have hs_cont : ContinuousOn s (Set.Icc a b) :=
          fun x hx => (hs_deriv x hx).continuousWithinAt
        have hmid : M / (2 * ((k + 1 : ℕ) : ℝ)) ∈ Set.Icc (s a) (s b) := by
          rw [hsa]
          have hpos_d : 0 < 2 * ((k + 1 : ℕ) : ℝ) := by positivity
          constructor
          · positivity
          · change M / (2 * ((k + 1 : ℕ) : ℝ)) ≤ M
            exact div_le_self hM_pos.le (by norm_cast; omega)
        obtain ⟨xm, hxm, hxms⟩ := intermediate_value_Icc hab.le hs_cont hmid
        refine ⟨xm, hxm, ?_⟩
        dsimp [y]
        rw [hxms]
        have harg : ω * (M / (2 * ((k + 1 : ℕ) : ℝ))) = Real.pi / 2 := by
          dsimp [ω]
          have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp [hM_pos.ne', hne]
        rw [harg, Real.sin_pi_div_two]
        exact one_ne_zero
      · intro x hx
        have hs_d := hs_deriv x hx
        have hsin_d := (Real.hasDerivAt_sin (ω * s x)).comp_hasDerivWithinAt x (hs_d.const_mul ω)
        have hcos_d := ((Real.hasDerivAt_cos (ω * s x)).comp_hasDerivWithinAt x
          (hs_d.const_mul ω)).const_mul (A * ω)
        have hpxw := (hw x hx).2.1
        have hqx := (hw x hx).2.2
        have hpne : p x ≠ 0 := (hwp x hx).ne'
        have hAp : A / p x = w x := by field_simp [hpne]; exact hpxw.symm
        constructor
        · have hyEq : Real.cos (ω * s x) * (ω * w x) = v x / p x := by
            dsimp [v]
            calc
              Real.cos (ω * s x) * (ω * w x)
                  = Real.cos (ω * s x) * (ω * (A / p x)) := by rw [hAp]
              _ = A * ω * Real.cos (ω * s x) / p x := by ring
          change HasDerivWithinAt y _ (Set.Icc a b) x at hsin_d
          exact hsin_d.congr_deriv hyEq
        · have hvEq : A * ω * (-Real.sin (ω * s x) * (ω * w x)) =
              -(q x + lam k * w x) * y x := by
            dsimp [y]
            rw [hqx]
            calc
              A * ω * (-Real.sin (ω * s x) * (ω * w x))
                  = -(A * ω ^ 2) * w x * Real.sin (ω * s x) := by ring
              _ = -(c + lam k) * w x * Real.sin (ω * s x) := by rw [hω_sq]
              _ = -(c * w x + lam k * w x) * Real.sin (ω * s x) := by ring
          change HasDerivWithinAt v _ (Set.Icc a b) x at hcos_d
          exact hcos_d.congr_deriv hvEq
      · simp [y, hsa]
      · dsimp [y, ω]
        have harg : ((k + 1 : ℕ) : ℝ) * Real.pi / M * s b = ((k + 1 : ℕ) : ℝ) * Real.pi := by
          change ((k + 1 : ℕ) : ℝ) * Real.pi / M * M = _
          field_simp [hM_pos.ne']
        rw [harg]
        simpa using Real.sin_nat_mul_pi (k + 1)
  have hD_eq_lam : ∀ k, D k = lam k := by
    apply OMA.Proof_mo_353604.strictMono_eq_of_range_eq hD hlam_strict
    ext L
    rw [← hDeq L, hdir_iff L]
  have hneu_iff : ∀ L, OMA.S_mo_353604.Eigen p q w a b L false ↔
      L = -c ∨ L ∈ Set.range lam := by
    intro L
    constructor
    · intro hEig
      rcases lt_trichotomy L (-c) with hlt | rfl | hgt
      · exact absurd hEig (hno_neu_lt L hlt)
      · exact Or.inl rfl
      · right
        obtain ⟨y, v, ⟨x₁, hx₁, hy₁⟩, hode, hva, hvb⟩ := hEig
        let ω := Real.sqrt ((c + L) / A)
        have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos (by linarith) hA)
        have hω_sq : A * ω ^ 2 = c + L := by
          dsimp [ω]
          rw [Real.sq_sqrt (div_nonneg (by linarith) hA.le)]
          field_simp [hA.ne']
        have hya_ne : y a ≠ 0 := by
          intro hya0
          have hsol := hwronskian L y v hgt hode x₁ hx₁
          have hzero : A * ω * y x₁ = 0 := by
            rw [hsol.2, hva, hya0]
            ring
          have hAω_ne : A * ω ≠ 0 := (mul_pos hA hω_pos).ne'
          exact hy₁ ((mul_eq_zero.mp hzero).resolve_left hAω_ne)
        have hsolb := hwronskian L y v hgt hode b ⟨hab.le, le_rfl⟩
        have hsin0 : Real.sin (ω * M) = 0 := by
          have h0 : 0 = -(A * ω * y a) * Real.sin (ω * M) := by
            simpa [M, hvb, hva] using hsolb.1
          have hne : -(A * ω * y a) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_pos hA hω_pos).ne' hya_ne)
          exact (mul_eq_zero.mp h0.symm).resolve_left hne
        rw [Real.sin_eq_zero_iff] at hsin0
        obtain ⟨m, hm⟩ := hsin0
        have hm_pos : 0 < m := by
          have h1 : 0 < ω * M := mul_pos hω_pos hM_pos
          rw [← hm] at h1
          have : (0 : ℝ) < (m : ℝ) := (mul_pos_iff.mp h1).elim (fun h => h.1)
            (fun h => absurd Real.pi_pos (not_lt.mpr h.2.le))
          exact Int.cast_pos.mp this
        lift (m - 1) to ℕ using (by omega) with k hk
        refine ⟨k, ?_⟩
        have hkm : ((k + 1 : ℕ) : ℝ) = (m : ℝ) := by
          have : (k : ℤ) + 1 = m := by omega
          exact_mod_cast this
        have hω_eq : ω = ((k + 1 : ℕ) : ℝ) * Real.pi / M := by
          rw [hkm]
          field_simp [hM_pos.ne']
          exact hm.symm
        dsimp [lam]
        rw [← hω_eq, hω_sq]
        ring
    · rintro (rfl | ⟨k, rfl⟩)
      · exact hneu_neg_c
      · let ω := ((k + 1 : ℕ) : ℝ) * Real.pi / M
        have hω_pos : 0 < ω := by positivity
        have hω_sq : A * ω ^ 2 = c + lam k := by
          dsimp [lam, ω]
          ring
        let y : ℝ → ℝ := fun x => Real.cos (ω * s x)
        let v : ℝ → ℝ := fun x => -(A * ω) * Real.sin (ω * s x)
        refine ⟨y, v, ⟨a, ⟨le_rfl, hab.le⟩, by simp [y, hsa]⟩, ?_, ?_, ?_⟩
        · intro x hx
          have hs_d := hs_deriv x hx
          have hcos_d := (Real.hasDerivAt_cos (ω * s x)).comp_hasDerivWithinAt x (hs_d.const_mul ω)
          have hsin_d := ((Real.hasDerivAt_sin (ω * s x)).comp_hasDerivWithinAt x
            (hs_d.const_mul ω)).const_mul (-(A * ω))
          have hpxw := (hw x hx).2.1
          have hqx := (hw x hx).2.2
          have hpne : p x ≠ 0 := (hwp x hx).ne'
          have hAp : A / p x = w x := by field_simp [hpne]; exact hpxw.symm
          constructor
          · have hyEq : -Real.sin (ω * s x) * (ω * w x) = v x / p x := by
              dsimp [v]
              calc
                -Real.sin (ω * s x) * (ω * w x)
                    = -Real.sin (ω * s x) * (ω * (A / p x)) := by rw [hAp]
                _ = -(A * ω) * Real.sin (ω * s x) / p x := by ring
            change HasDerivWithinAt y _ (Set.Icc a b) x at hcos_d
            exact hcos_d.congr_deriv hyEq
          · have hvEq : -(A * ω) * (Real.cos (ω * s x) * (ω * w x)) =
                -(q x + lam k * w x) * y x := by
              dsimp [y]
              rw [hqx]
              calc
                -(A * ω) * (Real.cos (ω * s x) * (ω * w x))
                    = -(A * ω ^ 2) * w x * Real.cos (ω * s x) := by ring
                _ = -(c + lam k) * w x * Real.cos (ω * s x) := by rw [hω_sq]
                _ = -(c * w x + lam k * w x) * Real.cos (ω * s x) := by ring
            change HasDerivWithinAt v _ (Set.Icc a b) x at hsin_d
            exact hsin_d.congr_deriv hvEq
        · simp [v, hsa]
        · dsimp [v, ω]
          have harg : ((k + 1 : ℕ) : ℝ) * Real.pi / M * s b = ((k + 1 : ℕ) : ℝ) * Real.pi := by
            change ((k + 1 : ℕ) : ℝ) * Real.pi / M * M = _
            field_simp [hM_pos.ne']
          rw [harg, Real.sin_nat_mul_pi, mul_zero]
  let lamN : ℕ → ℝ := fun i => match i with
    | 0 => -c
    | i + 1 => D i
  have hlamN_strict : StrictMono lamN := by
    intro j k hjk
    match j, k with
    | 0, k + 1 =>
      have h0 : -c < D 0 := by linarith
      exact lt_of_lt_of_le h0 (hD.monotone (Nat.zero_le k))
    | j + 1, k + 1 =>
      exact hD (Nat.lt_of_succ_lt_succ hjk)
  have hN_eq_lamN : ∀ i, N i = lamN i := by
    apply OMA.Proof_mo_353604.strictMono_eq_of_range_eq hN hlamN_strict
    ext L
    rw [← hNeq L, hneu_iff L]
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨k + 1, hD_eq_lam k⟩
    · rintro ⟨i, rfl⟩
      match i with
      | 0 => exact Or.inl rfl
      | k + 1 => exact Or.inr ⟨k, (hD_eq_lam k).symm⟩
  intro i
  rw [hN_eq_lamN (i + 1)]
