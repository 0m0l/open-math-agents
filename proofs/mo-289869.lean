import OMAStatements.S_mo_289869
import Mathlib

/-!
Refutation for `p = 1`. Let `V` be the subspace of `L²(ℝ)` of integrable classes with integral
zero. Its orthogonal complement is trivial: a class `w ⊥ V` has the same inner product `G(m)`
with the indicators of all sets of measure `m`; splitting `[0, N m)` into `N` pieces gives
`N |G(m)| ≤ √(N m) ‖w‖`, so `G = 0`, so every set integral of `w` vanishes and `w = 0`.
Hence `V` is dense; a countable dense subset of `V`, orthonormalized by Gram-Schmidt, gives a
Hilbert basis (indexed by `ℕ`, as `L²(ℝ)` is infinite dimensional) inside `V`. Every basis
vector is in `L¹` with integral zero, the integral is continuous on `L¹`, so the indicator of
`[0, 1]` (integral one) is not the `L¹` limit of any partial sums.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_289869.Pf

noncomputable abbrev E := Lp ℝ 2 (volume : Measure ℝ)

noncomputable def V : Submodule ℝ E where
  carrier := {g | Integrable (g : ℝ → ℝ) ∧ ∫ x, (g : ℝ → ℝ) x = 0}
  add_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    have hae := Lp.coeFn_add g h
    refine ⟨(hg1.add hh1).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, Pi.add_def, integral_add hg1 hh1, hg2, hh2, add_zero]
  zero_mem' := by
    have hae : ((0 : E) : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := Lp.coeFn_zero ..
    refine ⟨(integrable_zero ℝ ℝ volume).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae]
    simp
  smul_mem' := by
    rintro c g ⟨hg1, hg2⟩
    have hae := Lp.coeFn_smul c g
    refine ⟨(hg1.smul c).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, Pi.smul_def]
    simp [integral_const_mul, hg2]

noncomputable def ind (s : Set ℝ) (hs : MeasurableSet s) (hμs : volume s ≠ ⊤) : E :=
  indicatorConstLp 2 hs hμs (1 : ℝ)

theorem ind_congr {s t : Set ℝ} (h : s = t) (hs : MeasurableSet s) (hμs : volume s ≠ ⊤)
    (ht : MeasurableSet t) (hμt : volume t ≠ ⊤) : ind s hs hμs = ind t ht hμt := by
  subst h; rfl

theorem ind_integrable (s : Set ℝ) (hs : MeasurableSet s) (hμs : volume s ≠ ⊤) :
    Integrable ((ind s hs hμs : E) : ℝ → ℝ) := by
  have hae := (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := (1 : ℝ)))
  refine Integrable.congr ?_ hae.symm
  exact (integrable_indicator_iff hs).2 (integrableOn_const hμs)

theorem ind_integral (s : Set ℝ) (hs : MeasurableSet s) (hμs : volume s ≠ ⊤) :
    ∫ x, ((ind s hs hμs : E) : ℝ → ℝ) x = volume.real s := by
  unfold ind
  rw [integral_indicatorConstLp]
  simp

theorem ind_sub_mem {s t : Set ℝ} (hs : MeasurableSet s) (hμs : volume s ≠ ⊤)
    (ht : MeasurableSet t) (hμt : volume t ≠ ⊤) (h : volume s = volume t) :
    ind s hs hμs - ind t ht hμt ∈ V := by
  have hae := Lp.coeFn_sub (ind s hs hμs) (ind t ht hμt)
  refine ⟨((ind_integrable s hs hμs).sub (ind_integrable t ht hμt)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, Pi.sub_def, integral_sub (ind_integrable s hs hμs)
    (ind_integrable t ht hμt), ind_integral, ind_integral, Measure.real, Measure.real, h, sub_self]

theorem inner_eq_of_measure_eq {w : E} (hw : w ∈ Vᗮ) {s t : Set ℝ} (hs : MeasurableSet s)
    (hμs : volume s ≠ ⊤) (ht : MeasurableSet t) (hμt : volume t ≠ ⊤)
    (h : volume s = volume t) :
    inner ℝ (ind s hs hμs) w = inner ℝ (ind t ht hμt) w := by
  have h1 := (Submodule.mem_orthogonal V w).1 hw _ (ind_sub_mem hs hμs ht hμt h)
  rw [inner_sub_left, sub_eq_zero] at h1
  exact h1

theorem vol_Ico (a m : ℝ) : volume (Set.Ico a (a + m)) ≠ ⊤ := by
  simp [Real.volume_Ico]

noncomputable def I (a m : ℝ) : E := ind (Set.Ico a (a + m)) measurableSet_Ico (vol_Ico a m)

theorem norm_I_sq (m : ℝ) (hm : 0 ≤ m) : ‖I 0 m‖ ^ 2 = m := by
  unfold I ind
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  have h1 : volume.real (Set.Ico (0 : ℝ) (0 + m)) = m := by
    simp [Measure.real, Real.volume_Ico, hm]
  rw [h1]
  simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hm]

theorem inner_I_mul {w : E} (hw : w ∈ Vᗮ) (m : ℝ) (hm : 0 ≤ m) (N : ℕ) :
    inner ℝ (I 0 (N * m)) w = N * inner ℝ (I 0 m) w := by
  induction N with
  | zero =>
    have : I 0 ((0 : ℕ) * m) = 0 := by
      unfold I ind
      have hset : Set.Ico (0 : ℝ) (0 + (0 : ℕ) * m) = ∅ := by simp
      have := ind_congr hset measurableSet_Ico (vol_Ico 0 _) MeasurableSet.empty (by simp)
      unfold ind at this
      rw [this, indicatorConstLp_empty]
    rw [this]
    simp
  | succ N ih =>
    have hNm : 0 ≤ (N : ℝ) * m := mul_nonneg (Nat.cast_nonneg N) hm
    have hset : Set.Ico (0 : ℝ) (0 + ((N + 1 : ℕ) : ℝ) * m) =
        Set.Ico (0 : ℝ) (0 + N * m) ∪ Set.Ico ((N : ℝ) * m) ((N : ℝ) * m + m) := by
      rw [zero_add, zero_add, Set.Ico_union_Ico_eq_Ico hNm (by linarith)]
      congr 1; push_cast; ring
    have hdisj : Disjoint (Set.Ico (0 : ℝ) (0 + N * m)) (Set.Ico ((N : ℝ) * m) ((N : ℝ) * m + m)) := by
      rw [zero_add]; exact Set.Ico_disjoint_Ico_same
    have hsplit : I 0 ((N + 1 : ℕ) * m) = I 0 (N * m) + I (N * m) m := by
      unfold I ind
      rw [← indicatorConstLp_disjoint_union _ _ _ _ hdisj]
      exact ind_congr hset _ _ _ _
    have heq : inner ℝ (I (N * m) m) w = inner ℝ (I 0 m) w := by
      unfold I
      apply inner_eq_of_measure_eq hw
      simp [Real.volume_Ico]
    rw [hsplit, inner_add_left, ih, heq]
    push_cast; ring

theorem inner_I_zero {w : E} (hw : w ∈ Vᗮ) (m : ℝ) (hm : 0 ≤ m) : inner ℝ (I 0 m) w = 0 := by
  set G := inner ℝ (I 0 m) w with hG
  have key : ∀ N : ℕ, (N : ℝ) * G ^ 2 ≤ m * ‖w‖ ^ 2 := by
    intro N
    have hNm : 0 ≤ (N : ℝ) * m := mul_nonneg (Nat.cast_nonneg N) hm
    have h1 := abs_real_inner_le_norm (I 0 (N * m)) w
    rw [inner_I_mul hw m hm N] at h1
    have h2 : ((N : ℝ) * G) ^ 2 ≤ (‖I 0 (N * m)‖ * ‖w‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, mul_pow, norm_I_sq _ hNm] at h2
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp; positivity
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      nlinarith [sq_nonneg G, sq_nonneg ‖w‖]
  by_contra hne
  have hpos : 0 < G ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (m * ‖w‖ ^ 2 / G ^ 2)
  have := key N
  rw [div_lt_iff₀ hpos] at hN
  linarith

theorem orth_eq_bot : Vᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hset : ∀ s : Set ℝ, MeasurableSet s → volume s < ⊤ → ∫ x in s, (w : ℝ → ℝ) x = 0 := by
    intro s hs hμs
    rw [← L2.inner_indicatorConstLp_one hs hμs.ne w]
    have hm : 0 ≤ volume.real s := measureReal_nonneg
    have := inner_eq_of_measure_eq hw hs hμs.ne measurableSet_Ico (vol_Ico 0 (volume.real s))
      (by simp [Real.volume_Ico, Measure.real, ENNReal.ofReal_toReal hμs.ne])
    change inner ℝ (ind s hs hμs.ne) w = 0
    rw [this]
    exact inner_I_zero hw _ hm
  have hae := Lp.ae_eq_zero_of_forall_setIntegral_eq_zero w (by norm_num) (by norm_num)
    (fun s hs hμs => integrableOn_Lp_of_measure_ne_top w (by norm_num) hμs.ne) hset
  exact (Lp.eq_zero_iff_ae_eq_zero).2 hae

theorem V_dense : Dense (V : Set E) := by
  have h : V.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, orth_eq_bot, Submodule.bot_orthogonal_eq_top]
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at h
  exact h

/-- Infinitely many pairwise orthogonal nonzero vectors. -/
theorem not_finiteDimensional : ¬ FiniteDimensional ℝ E := by
  intro hfin
  let e : ℕ → E := fun n => I (n : ℝ) 1
  have hz : ∀ n, e n ≠ 0 := by
    intro n h
    have h1 := congrArg (fun x : E => ‖x‖) h
    simp only [e, I, ind, norm_zero] at h1
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)] at h1
    simp [Measure.real, Real.volume_Ico] at h1
  have ho : Pairwise fun i j => inner ℝ (e i) (e j) = 0 := by
    intro i j hij
    simp only [e, I, ind]
    rw [L2.inner_indicatorConstLp_indicatorConstLp _ _ (vol_Ico _ _) (vol_Ico _ _)]
    have : Set.Ico (i : ℝ) (i + 1) ∩ Set.Ico (j : ℝ) (j + 1) = ∅ := by
      rcases lt_or_gt_of_ne hij with h | h
      · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        exact Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨_, h2⟩, h3, _⟩ => by linarith
      · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        exact Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨h1, _⟩, _, h4⟩ => by linarith
    rw [this]
    simp
  have hli := linearIndependent_of_ne_zero_of_inner_eq_zero hz ho
  haveI := hli.finite
  exact not_finite ℕ

theorem exists_basis : ∃ b : HilbertBasis ℕ ℝ E, ∀ n, b n ∈ V := by
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : SecondCountableTopology E := inferInstance
  haveI : TopologicalSpace.SeparableSpace (V : Set E) := inferInstance
  obtain ⟨t, htV, htc, htd⟩ := V_dense.exists_countable_dense_subset
  have htne : t.Nonempty := htd.nonempty
  obtain ⟨u, rfl⟩ := htc.exists_eq_range htne
  set gs := InnerProductSpace.gramSchmidtNormed ℝ u with hgs
  let ι := {i : ℕ | gs i ≠ 0}
  have hon : Orthonormal ℝ (fun i : ι => gs i) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal' u
  have hspan_gs : Submodule.span ℝ (Set.range gs) = Submodule.span ℝ (Set.range u) := by
    rw [hgs, InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
  have hspan_ι : Submodule.span ℝ (Set.range (fun i : ι => gs i)) =
      Submodule.span ℝ (Set.range gs) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : gs i = 0
      · rw [hi]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have htop : (Submodule.span ℝ (Set.range u)).topologicalClosure = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    exact htd.mono Submodule.subset_span
  have hmemV : ∀ i, gs i ∈ V := by
    intro i
    have h1 : gs i ∈ Submodule.span ℝ (Set.range u) := by
      rw [← hspan_gs]; exact Submodule.subset_span ⟨i, rfl⟩
    have h2 : Submodule.span ℝ (Set.range u) ≤ V := by
      rw [Submodule.span_le]; exact htV
    exact h2 h1
  have hinf : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    apply not_finiteDimensional
    haveI hS : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (fun i : ι => gs i))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hcl : (Submodule.span ℝ (Set.range (fun i : ι => gs i))).topologicalClosure =
        Submodule.span ℝ (Set.range (fun i : ι => gs i)) :=
      (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
    have htop' : Submodule.span ℝ (Set.range (fun i : ι => gs i)) = ⊤ := by
      rw [← hcl, hspan_ι, hspan_gs, htop]
    rw [htop'] at hS
    exact LinearEquiv.finiteDimensional Submodule.topEquiv
  let e : ℕ ≃ ι := (Nat.Subtype.orderIsoOfNat ι).toEquiv
  let v : ℕ → E := fun n => gs (e n)
  have hv : Orthonormal ℝ v := hon.comp e e.injective
  have hrange : Set.range v = Set.range (fun i : ι => gs i) :=
    e.surjective.range_comp (fun i : ι => gs i)
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    rw [hrange, hspan_ι, hspan_gs, htop]
  refine ⟨HilbertBasis.mk hv hsp, fun n => ?_⟩
  rw [HilbertBasis.coe_mk]
  exact hmemV _

end OMA.S_mo_289869.Pf

theorem OMA.solution : type_of% @OMA.S_mo_289869.main := by
  intro H
  obtain ⟨b, hb⟩ := OMA.S_mo_289869.Pf.exists_basis
  have hmem : ∀ n, MemLp (b n : ℝ → ℝ) 1 volume := fun n => memLp_one_iff_integrable.2 (hb n).1
  have hs : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  obtain ⟨c, hc, -⟩ := H 1 (by simp) b hmem (indicatorConstLp 1 measurableSet_Icc hs (1 : ℝ))
  have h0 : ∀ N, ∫ x, ((∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n) :
      Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) x = 0 := by
    intro N
    rw [← L1.integral_eq_integral]
    induction N with
    | zero => simp [L1.integral_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, L1.integral_add, ih, L1.integral_smul, L1.integral_eq_integral,
        integral_congr_ae (MemLp.coeFn_toLp _), (hb N).2]
      simp
  have hlim := (continuous_integral.tendsto _).comp hc
  have hzero : Tendsto (fun N => ∫ x, ((∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n) :
      Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) x) atTop (𝓝 0) := by
    simp only [h0]; exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hzero
  rw [integral_indicatorConstLp] at heq
  simp [Measure.real, Real.volume_Icc] at heq
