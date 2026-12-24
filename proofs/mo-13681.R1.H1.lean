import OMAReductions.R_mo_13681_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_13681_R1_H1

open Filter Topology PeriodPair

/-- The Weierstrass equation (with `g₃ = 0`) rewritten for `f = ℘ - 1/z²`, `f' = ℘' + 2/z³`,
multiplied by `z⁴`. -/
def E (g₂ f f' z : ℂ) : ℂ :=
  -4*z*f' - 12*f + z^4*f'^2 - 12*z^2*f^2 - 4*z^4*f^3 + g₂*z^2 + g₂*z^4*f

lemma E_rot (g a b z : ℂ) : E g (-a) (-Complex.I*b) z = - E g a b (Complex.I*z) := by
  unfold E
  linear_combination (z^4*b^2*Complex.I^2 - 12*z^2*a^2 + 4*z^4*a^3*(1-Complex.I^2) + g*z^2
    - g*z^4*a*(1-Complex.I^2)) * Complex.I_sq

lemma key (d D' u w : ℂ → ℂ) (hd : AnalyticAt ℂ d 0) (hu : ContinuousAt u 0)
    (hw : ContinuousAt w 0) (hu0 : u 0 = -4) (hw0 : w 0 = 12)
    (hder : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt d (D' z) z)
    (heq : ∀ᶠ z in 𝓝 (0:ℂ), z * D' z * u z = d z * w z) : ∀ᶠ z in 𝓝 (0:ℂ), d z = 0 := by
  by_contra h
  obtain ⟨n, g, hg, hg0, hdg⟩ := hd.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  simp only [sub_zero, smul_eq_mul] at hdg
  have hdg' : ∀ᶠ z in 𝓝 (0:ℂ), d =ᶠ[𝓝 z] (fun z => z ^ n * g z) := hdg.eventually_nhds
  have hga : ∀ᶠ z in 𝓝 (0:ℂ), AnalyticAt ℂ g z := hg.eventually_analyticAt
  have hmain : ∀ᶠ z in 𝓝 (0:ℂ),
      z ^ n * (((n:ℂ) * g z + z * deriv g z) * u z - g z * w z) = 0 := by
    filter_upwards [hdg', hga, hder, heq] with z h1 h2 h3 h4
    have hh : HasDerivAt (fun z => z ^ n * g z)
        ((n:ℂ) * z^(n-1) * g z + z^n * deriv g z) z := by
      exact (hasDerivAt_pow n z).mul h2.differentiableAt.hasDerivAt
    have h5 : D' z = (n:ℂ) * z^(n-1) * g z + z^n * deriv g z :=
      h3.unique (hh.congr_of_eventuallyEq h1)
    have h6 : z * ((n:ℂ) * z^(n-1)) = (n:ℂ) * z^n := by
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
    have h7 : d z = z^n * g z := h1.eq_of_nhds
    rw [h5, h7] at h4
    linear_combination h4 - (g z * u z) * h6
  set F : ℂ → ℂ := fun z => ((n:ℂ) * g z + z * deriv g z) * u z - g z * w z with hF
  have hFc : ContinuousAt F 0 := by
    have : ContinuousAt (deriv g) 0 := hg.deriv.continuousAt
    exact (((continuousAt_const.mul hg.continuousAt).add (continuousAt_id.mul this)).mul hu).sub
      (hg.continuousAt.mul hw)
  have hF0 : ∀ᶠ z in 𝓝[≠] (0:ℂ), F z = 0 := by
    filter_upwards [nhdsWithin_le_nhds hmain, self_mem_nhdsWithin] with z hz hz0
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hz0)
  have hlim : F 0 = 0 :=
    tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hF0.mono fun z hz => hz.symm))
  have hF0' : F 0 = -((n:ℂ) * 4 + 12) * g 0 := by
    simp only [hF, hu0, hw0]; ring
  apply hg0
  have h1 : ((n:ℂ) * 4 + 12) * g 0 = 0 := by linear_combination -hlim + hF0'
  have hne : ((n:ℂ) * 4 + 12) ≠ 0 := by norm_cast
  exact (mul_eq_zero.mp h1).resolve_left hne

end OMA.P_mo_13681_R1_H1

open Filter Topology PeriodPair OMA.P_mo_13681_R1_H1 in
theorem OMA.solution : OMA.R_mo_13681_R1.H1 := by
  intro L hg3 l hl
  set φ := L.weierstrassPExcept 0 with hφdef
  set P := L.derivWeierstrassPExcept 0 with hPdef
  have hφ : ∀ z, φ z = L.weierstrassP z - 1 / z^2 := by
    intro z
    have := L.weierstrassPExcept_def ⟨0, zero_mem _⟩ z
    rw [hφdef, this]; simp; ring
  have hP : ∀ z, P z = L.derivWeierstrassP z + 2 / z^3 := by
    intro z
    have := L.derivWeierstrassPExcept_def ⟨0, zero_mem _⟩ z
    rw [hPdef, this]; simp
  set A : Set ℂ := (L.lattice : Set ℂ) \ {0} with hAdef
  have hAc : IsClosed A := L.isClosed_of_subset_lattice Set.diff_subset
  have hφa : ∀ z ∉ A, AnalyticAt ℂ φ z := fun z hz => L.analyticOnNhd_weierstrassPExcept 0 z hz
  have hPa : ∀ z ∉ A, AnalyticAt ℂ P z :=
    fun z hz => L.analyticOnNhd_derivWeierstrassPExcept 0 z hz
  have hφd : ∀ z ∉ A, HasDerivAt φ (P z) z := by
    intro z hz
    have := (hφa z hz).differentiableAt.hasDerivAt
    rwa [L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz] at this
  have hE : ∀ z ∉ A, E L.g₂ (φ z) (P z) z = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp [E, hφdef]
    · have hzL : z ∉ L.lattice := fun h => hz ⟨h, hz0⟩
      have hk := L.derivWeierstrassP_sq z hzL
      rw [hg3] at hk
      have : E L.g₂ (φ z) (P z) z = z^4 * (L.derivWeierstrassP z ^ 2
          - (4 * L.weierstrassP z ^ 3 - L.g₂ * L.weierstrassP z - 0)) := by
        rw [hφ, hP]; unfold E; field_simp; ring
      rw [this, hk]; ring
  set V : Set ℂ := (A ∪ (fun z => Complex.I * z) ⁻¹' A)ᶜ with hVdef
  have hVopen : IsOpen V :=
    (hAc.union (hAc.preimage (continuous_const.mul continuous_id))).isOpen_compl
  have hV0 : (0:ℂ) ∈ V := by simp [hVdef, hAdef]
  have hVmem : ∀ z ∈ V, z ∉ A ∧ Complex.I * z ∉ A := by
    intro z hz
    simp only [hVdef, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at hz
    exact hz
  have hΛ : (L.lattice : Set ℂ).Countable := countable_of_Lindelof_of_discrete (X := L.lattice)
  have hAcount : A.Countable := hΛ.mono Set.diff_subset
  have hcount : (A ∪ (fun z => Complex.I * z) ⁻¹' A).Countable :=
    hAcount.union (hAcount.preimage (mul_right_injective₀ Complex.I_ne_zero))
  have hVconn : IsPreconnected V :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hcount).isPreconnected
  set d : ℂ → ℂ := fun z => φ z + φ (Complex.I * z) with hddef
  set D' : ℂ → ℂ := fun z => P z + P (Complex.I * z) * Complex.I with hD'def
  have hdA : AnalyticOnNhd ℂ d V := by
    intro z hz
    obtain ⟨h1, h2⟩ := hVmem z hz
    have h3 : AnalyticAt ℂ (fun y => φ (Complex.I * y)) z :=
      (hφa _ h2).comp (f := fun y => Complex.I * y) (by fun_prop)
    exact (hφa z h1).add h3
  have hder : ∀ z ∈ V, HasDerivAt d (D' z) z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hVmem z hz
    have h3 : HasDerivAt (fun y => φ (Complex.I * y)) (P (Complex.I * z) * Complex.I) z := by
      have := (hφd _ h2).comp z ((hasDerivAt_id z).const_mul Complex.I)
      simpa [Function.comp_def] using this
    exact (hφd z h1).add h3
  set u : ℂ → ℂ := fun z => -4 + z^3 * (P z + -Complex.I * P (Complex.I * z)) with hudef
  set w : ℂ → ℂ := fun z => 12 + 12*z^2*(φ z + -φ (Complex.I * z))
    + 4*z^4*(φ z^2 + φ z * -φ (Complex.I * z) + (-φ (Complex.I * z))^2) - L.g₂*z^4 with hwdef
  have heq : ∀ z ∈ V, z * D' z * u z = d z * w z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hVmem z hz
    have e1 := hE z h1
    have e2 := hE _ h2
    have e3 := E_rot L.g₂ (φ (Complex.I * z)) (P (Complex.I * z)) z
    rw [e2, neg_zero] at e3
    unfold E at e1 e3
    simp only [hddef, hD'def, hudef, hwdef]
    linear_combination e1 - e3
  have h0A : (0:ℂ) ∉ A := by simp [hAdef]
  have hI0A : Complex.I * 0 ∉ A := by simp [hAdef]
  have hφc0 : ContinuousAt φ 0 := (hφa 0 h0A).continuousAt
  have hPc0 : ContinuousAt P 0 := (hPa 0 h0A).continuousAt
  have hφc1 : ContinuousAt (fun y => φ (Complex.I * y)) 0 :=
    ContinuousAt.comp (f := fun y => Complex.I * y) (hφa _ hI0A).continuousAt (by fun_prop)
  have hPc1 : ContinuousAt (fun y => P (Complex.I * y)) 0 :=
    ContinuousAt.comp (f := fun y => Complex.I * y) (hPa _ hI0A).continuousAt (by fun_prop)
  have hu : ContinuousAt u 0 :=
    continuousAt_const.add ((continuousAt_id.pow 3).mul (hPc0.add (continuousAt_const.mul hPc1)))
  have hw : ContinuousAt w 0 :=
    ((continuousAt_const.add ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
      (hφc0.add hφc1.neg))).add ((continuousAt_const.mul (continuousAt_id.pow 4)).mul
      (((hφc0.pow 2).add (hφc0.mul hφc1.neg)).add (hφc1.neg.pow 2)))).sub
      (continuousAt_const.mul (continuousAt_id.pow 4))
  have hVn : V ∈ 𝓝 (0:ℂ) := hVopen.mem_nhds hV0
  have hd0 : ∀ᶠ z in 𝓝 (0:ℂ), d z = 0 :=
    key d D' u w (hdA 0 hV0) hu hw (by simp [hudef]) (by simp [hwdef])
      (Filter.mem_of_superset hVn fun z hz => hder z hz)
      (Filter.mem_of_superset hVn fun z hz => heq z hz)
  have hdV : Set.EqOn d 0 V :=
    hdA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVconn hV0
      (hd0.mono fun z hz => by simpa using hz)
  -- conclude
  by_contra hIl
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact hIl (by simpa using zero_mem L.lattice)
  have hII : ∀ y : ℂ, Complex.I * (-Complex.I * y) = y := by
    intro y; linear_combination (-y) * Complex.I_sq
  have hz0 : -Complex.I * l ∉ A := by
    rintro ⟨h, -⟩
    apply hIl
    have := neg_mem h
    convert this using 1; ring
  set h : ℂ → ℂ := fun y => -φ (-Complex.I * y) + 1 / y^2 with hhdef
  have hha : AnalyticAt ℂ h l := by
    have h1 : AnalyticAt ℂ (fun y => φ (-Complex.I * y)) l :=
      (hφa _ hz0).comp (f := fun y => -Complex.I * y) (by fun_prop)
    have h2 : AnalyticAt ℂ (fun y : ℂ => 1 / y^2) l := by
      exact (analyticAt_const (v := (1:ℂ))).div (analyticAt_id.pow 2) (pow_ne_zero 2 hl0)
    exact h1.neg.add h2
  have hcont : ContinuousAt (fun y : ℂ => -Complex.I * y) l := by fun_prop
  have hev1 : ∀ᶠ y in 𝓝 l, -Complex.I * y ∉ A :=
    hcont.preimage_mem_nhds (hAc.isOpen_compl.mem_nhds hz0)
  have hev2 : ∀ᶠ y in 𝓝 l, y ∈ ((L.lattice : Set ℂ) \ {l})ᶜ :=
    L.compl_lattice_sdiff_singleton_mem_nhds l
  have hEq : L.weierstrassP =ᶠ[𝓝[≠] l] h := by
    filter_upwards [nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hev2, self_mem_nhdsWithin]
      with y hy1 hy2 hy3
    have hyL : y ∉ (L.lattice : Set ℂ) := fun hm => hy2 ⟨hm, hy3⟩
    have hyV : -Complex.I * y ∈ V := by
      simp only [hVdef, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or, hII]
      exact ⟨hy1, fun hm => hyL hm.1⟩
    have := hdV hyV
    simp only [hddef, hII, Pi.zero_apply] at this
    rw [hhdef]
    simp only
    rw [hφ y] at this
    linear_combination this
  have h1 := meromorphicOrderAt_congr hEq
  rw [L.order_weierstrassP l hl] at h1
  have h2 := hha.meromorphicOrderAt_nonneg
  rw [← h1] at h2
  exact absurd h2 (by decide)
