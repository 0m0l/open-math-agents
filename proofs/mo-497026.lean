import OMAStatements.S_mo_497026
open OMA.S_mo_497026 EisensteinSeries Complex Filter Topology MeasureTheory
open scoped MatrixGroups
namespace PeriodCalc

noncomputable def term (w z : ℂ) := 1 / (z - w)^2 - 1 / w^2

lemma integrate (L : PeriodPair) (p : ℝ → ℂ) (hp : Continuous p)
    (hn : ∀ t, p t ∉ L.lattice) :
    HasSum (fun w : L.lattice ↦ ∫ t in (0:ℝ)..1, term w (p t))
      (∫ t in (0:ℝ)..1, L.weierstrassP (p t)) := by
  have hc (w : L.lattice) : Continuous (fun t ↦ term w (p t)) := by
    unfold term
    have h (t) : p t - w ≠ 0 := sub_ne_zero.mpr (fun e ↦ hn t (e ▸ w.property))
    fun_prop (disch := simp [h])
  have hw : Continuous (fun t ↦ L.weierstrassP (p t)) :=
    L.differentiableOn_weierstrassP.continuousOn.comp_continuous hp hn
  have hu : TendstoLocallyUniformly
      (fun s : Finset L.lattice ↦ fun z ↦ ∑ w ∈ s, term w z)
      L.weierstrassP atTop := L.hasSumLocallyUniformly_weierstrassP
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hu _
      (isCompact_Icc.image hp : IsCompact (p '' Set.Icc (0:ℝ) 1)))
    (ε/2) (by positivity)] with s hs
  rw [← intervalIntegral.integral_finsetSum (f := fun (w : L.lattice) t ↦ term w (p t))
    (fun w _ ↦ (hc w).intervalIntegrable _ _), dist_comm, dist_eq_norm,
    ← intervalIntegral.integral_sub (hw.intervalIntegrable _ _)
      ((continuous_finsetSum s (fun w _ ↦ hc w)).intervalIntegrable _ _)]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε/2) ?_) (by simp; linarith)
  intro x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  simpa only [dist_eq_norm] using (hs (p x) ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩).le

lemma tail (a b : ℂ) (hb : b ≠ 0) :
    Tendsto (fun n : ℕ ↦ (a + b * n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv₀_cobounded.comp ((isometry_add_left a).antilipschitz.tendsto_cobounded.comp
    ((tendsto_mul_left_cobounded hb).comp tendsto_natCast_atTop_cobounded))

lemma telescope (a b s : ℂ) (hb : b ≠ 0)
    (h : HasSum (fun n : ℤ ↦ (a + b*n)⁻¹ - (a + b*(n+1))⁻¹) s) : s = 0 := by
  let f (n : ℤ) := (a + b*n)⁻¹
  let g (n : ℕ) := f (1 - n) - f n
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa [g, f, mul_add, sub_eq_add_neg, add_assoc] using
      (tail (a+b) (-b) (neg_ne_zero.mpr hb)).sub (tail a b hb)
  have he (n : ℕ) : (a + b*(n:ℤ))⁻¹ - (a + b*((n:ℤ)+1))⁻¹ +
      ((a + b*(-(n:ℤ)))⁻¹ - (a + b*((-(n:ℤ))+1))⁻¹) = g (n+1) - g n := by
    simp [g, f]
    ring
  have H := h.nat_add_neg.tendsto_sum_nat
  push_cast at he H
  simp_rw [he, Finset.sum_range_sub] at H
  have hh := tendsto_nhds_unique H (hg.sub_const (g 0))
  simp [g, f] at hh
  linear_combination hh

lemma single (a b w : ℂ) (h : ∀ t : ℝ, a + b*t - w ≠ 0) :
    (∫ t in (0:ℝ)..1, term w (a + b*t)) * b =
      (a-w)⁻¹ - (a+b-w)⁻¹ - b / w^2 := by
  rw [← intervalIntegral.integral_mul_const]
  let F (t : ℝ) := -(a + b*t - w)⁻¹ - (t:ℂ) * (b / w^2)
  have hd (t : ℝ) : HasDerivAt F (term w (a+b*t) * b) t := by
    have H := ((((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul b).const_add a).sub_const w)
    have D := (H.inv (h t)).neg.sub
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (b / w^2))
    convert D using 1 <;> first | rfl | skip
    all_goals simp [term]
    ring
  have hc : Continuous (fun t : ℝ ↦ term w (a + b*t) * b) := by
    unfold term
    fun_prop (disch := simp [h])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (hc.intervalIntegrable _ _)]
  simp [F]
  ring

noncomputable def pt (z : UpperHalfPlane) (b : ℂ) (i : ℤ × ℤ) :=
  -(b * (i.1 * (z:ℂ) + i.2))

lemma inj (z : UpperHalfPlane) (b : ℂ) (hb : b ≠ 0) :
    Function.Injective (pt z b) := by
  rintro ⟨m,n⟩ ⟨u,v⟩ h
  simp [pt, hb] at h
  have e := congrArg Complex.im h
  simp [z.im_pos.ne'] at e
  subst u
  simpa using h

lemma period (L : PeriodPair) (z : UpperHalfPlane) (a b : ℂ) (hb : b ≠ 0)
    (hr : ∀ w, w ∈ L.lattice ↔ ∃ i, pt z b i = w)
    (hn : ∀ t : ℝ, a + b*t ∉ L.lattice) :
    (∫ t in (0:ℝ)..1, L.weierstrassP (a + b*t) * b) = -(b⁻¹ * G2 z) := by
  let f : ℤ × ℤ → L.lattice := fun i ↦ ⟨pt z b i, (hr _).mpr ⟨i,rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h ↦ inj z b hb (congrArg Subtype.val h), ?_⟩
    intro w
    obtain ⟨i,hi⟩ := (hr _).mp w.property
    exact ⟨i, Subtype.ext hi⟩
  let E := Equiv.ofBijective f hf
  let P (i : ℤ × ℤ) := (∫ t in (0:ℝ)..1, term (pt z b i) (a+b*t)) * b
  rw [intervalIntegral.integral_mul_const]
  have H : HasSum P ((∫ t in (0:ℝ)..1, L.weierstrassP (a+b*t)) * b) :=
    (E.hasSum_iff.mpr (integrate L _ (by fun_prop) hn)).mul_right b
  have R (m : ℤ) : HasSum (fun n ↦ P (m,n)) (-(b⁻¹ * e2Summand m z)) := by
    obtain ⟨s,hs⟩ := H.summable.prod_factor m
    have hc : HasSum (fun n : ℤ ↦ b⁻¹ * eisSummand 2 ![m,n] z)
        (b⁻¹ * e2Summand m z) := (e2Summand_summable m z).hasSum.mul_left _
    have ht := telescope (a + b*(m*(z:ℂ))) b (s + b⁻¹ * e2Summand m z) hb (by
      apply (hs.add hc).congr_fun
      intro n
      unfold P
      rw [single a b _ (fun t ↦ sub_ne_zero.mpr (fun e ↦ hn t
        ((hr _).mpr ⟨(m,n),e.symm⟩)))]
      simp [pt, eisSummand, show (-2:ℤ) = -((2:ℕ):ℤ) by decide, zpow_neg,
        div_eq_mul_inv, mul_pow, mul_inv_rev]
      have hb' : b * b⁻¹ ^ 2 = b⁻¹ := by field_simp
      ring_nf
      rw [mul_assoc b _ (b⁻¹ ^ 2), mul_left_comm b _ (b⁻¹ ^ 2), hb']
      ring)
    rw [eq_neg_of_add_eq_zero_left ht] at hs
    exact hs
  have H' : HasSum (fun m ↦ -(b⁻¹ * e2Summand m z))
      ((∫ t in (0:ℝ)..1, L.weierstrassP (a+b*t)) * b)
      (SummationFilter.symmetricIcc ℤ) :=
    Tendsto.mono_left (H.prod_fiberwise R) SummationFilter.le_atTop
  apply H'.unique
  rw [G2_eq_tsum_cexp]
  exact ((hasSum_e2Summand_symmetricIcc z).mul_left b⁻¹).neg

lemma lattice (z : UpperHalfPlane) (w : ℂ) :
    w ∈ (tauPeriodPair z).lattice ↔ ∃ m n : ℤ, (m:ℂ) + n*(z:ℂ) = w := by
  simp [PeriodPair.lattice, Submodule.mem_span_pair, tauPeriodPair, zsmul_eq_mul]

lemma avoid (z : UpperHalfPlane) (x y : ℝ) (h : x = 1/2 ∨ y = 1/2) :
    (x:ℂ) + y*(z:ℂ) ∉ (tauPeriodPair z).lattice := by
  rw [lattice]
  rintro ⟨m,n,e⟩
  have hi := congrArg Complex.im e
  simp [z.im_pos.ne'] at hi
  have hr := congrArg Complex.re e
  simp [hi] at hr
  have ha (k : ℤ) (hk : (k:ℝ) = 1/2) : False := by
    have : 2*k = (1:ℤ) := by exact_mod_cast (show 2*(k:ℝ) = 1 by linarith)
    omega
  rcases h with h | h
  · exact ha m (hr.trans h)
  · exact ha n (hi.trans h)

lemma horiz (z : UpperHalfPlane) :
    (∫ t in (0:ℝ)..1, (tauPeriodPair z).weierstrassP ((z:ℂ)/2 + t)) = -G2 z := by
  have hr (w : ℂ) : w ∈ (tauPeriodPair z).lattice ↔ ∃ i, pt z 1 i = w := by
    rw [lattice]
    constructor
    · rintro ⟨m,n,rfl⟩
      exact ⟨(-n,-m), by simp [pt]⟩
    · rintro ⟨⟨m,n⟩,rfl⟩
      exact ⟨-n,-m, by simp [pt]⟩
  have hn (t : ℝ) : (z:ℂ)/2 + 1*t ∉ (tauPeriodPair z).lattice := by
    convert avoid z t (1/2) (.inr rfl) using 2
    push_cast
    ring
  simpa using period _ z _ 1 one_ne_zero hr hn

lemma vert (z : UpperHalfPlane) :
    (∫ t in (0:ℝ)..1, (tauPeriodPair z).weierstrassP (1/2 + t*(z:ℂ)) * (z:ℂ)) =
      -(z:ℂ) * G2 z + 2 * Real.pi * I := by
  have hz : (z:ℂ) ≠ 0 := z.ne_zero
  have he (m n : ℤ) : pt (ModularGroup.S • z) z (m,n) = m - n*(z:ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    change -((z:ℂ) * (m * (-(z:ℂ))⁻¹ + n)) = _
    field_simp
    ring
  have hr (w : ℂ) : w ∈ (tauPeriodPair z).lattice ↔
      ∃ i, pt (ModularGroup.S • z) z i = w := by
    rw [lattice]
    constructor
    · rintro ⟨m,n,rfl⟩
      exact ⟨(m,-n), by rw [he]; push_cast; ring⟩
    · rintro ⟨⟨m,n⟩,rfl⟩
      exact ⟨m,-n, by rw [he]; push_cast; ring⟩
  have hn (t : ℝ) : 1/2 + (z:ℂ)*t ∉ (tauPeriodPair z).lattice := by
    simpa [mul_comm] using avoid z (1/2) t (.inl rfl)
  simp_rw [show ∀ t : ℝ, (t:ℂ) * (z:ℂ) = (z:ℂ) * t from fun t ↦ mul_comm _ _]
  rw [period _ _ _ _ hz hr hn, G2_S_transform z]
  field_simp
  ring

end PeriodCalc

open PeriodCalc

theorem OMA.solution : type_of% @OMA.S_mo_497026.main := by
  intro z
  have he : (Real.pi : ℂ)^2 / 3 * E2 z = G2 z := by
    rw [E2, Pi.smul_apply, smul_eq_mul, riemannZeta_two]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    <;> ring
  refine ⟨(tauPeriodPair z).derivWeierstrassP_sq, by simp, by simp, horiz z, ?_, ?_,
    vert z, ?_, ?_⟩
  · rw [horiz, neg_mul, he]
  · rw [horiz, G2_eq_tsum_cexp, riemannZeta_two]
    ring
  · rw [vert, ← he]
    ring
  · rw [vert, horiz]
    ring
