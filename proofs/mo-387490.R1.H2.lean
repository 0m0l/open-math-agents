import OMAReductions.R_mo_387490_R1

-- Credit: @vincentkoc
/-! A proof of the compact approximation step in @RiverMint78's reduction.
On each compact interval, finitely many upper supporting lines approximate the
log density uniformly. Shifting those lines down by successively smaller errors
makes the truncated densities increase on the expanding intervals. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace AffineDensityApproximation

private theorem supporting_line {D : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ D f)
    {x : ℝ} (hx : x ∈ interior D) :
    ∃ a : ℝ, ∀ y ∈ D, f y ≤ a * (y - x) + f x := by
  let F : ℝ → ℝ := -f
  have hF : ConvexOn ℝ D F := hf.neg
  let d := derivWithin F (Ioi x) x
  refine ⟨-d, fun y hy => ?_⟩
  rcases lt_trichotomy x y with h | rfl | h
  · have hs : d ≤ slope F x y := hF.rightDeriv_le_slope_of_mem_interior hx hy h
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr h)).1 hs
    change d * (y - x) ≤ -f y - -f x at hm
    linarith
  · simp
  · have hs : slope F y x ≤ d :=
      (hF.slope_le_leftDeriv_of_mem_interior hy hx h).trans (hF.leftDeriv_le_rightDeriv_of_mem_interior hx)
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr h)).1 hs
    change -f x - -f y ≤ d * (x - y) at hm
    linarith

/-- A finite set of upper supporting lines, shifted down, approximates the log
density from below with a uniform positive margin. -/
private theorem finite_approximation {D K : Set ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ D f) (hK : K ⊆ interior D) (hc : IsCompact K)
    (hn : K.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (m b : ι → ℝ),
      ∀ y ∈ K, f y - 2 * ε ≤ (⨅ i, m i*y+b i) ∧ (⨅ i, m i*y+b i) ≤ f y - ε := by
  classical
  choose a ha using fun x : K => supporting_line hf (hK x.2)
  let U (x : K) : Set ℝ := {y | a x * (y-x) + f x < f y + ε}
  have hnh (x : K) : U x ∈ 𝓝 (x : ℝ) := by
    have hf' := hf.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds (hK x.2))
    have hline : ContinuousAt (fun y : ℝ => a x * (y-x) + f x) (x : ℝ) := by fun_prop
    exact (hline.eventually_lt (hf'.add continuousAt_const) (by simpa using he))
  obtain ⟨t, hcover⟩ := hc.elim_nhds_subcover' (fun x hx => U ⟨x,hx⟩) (fun x hx => hnh ⟨x,hx⟩)
  have witness (y : ℝ) (hy : y ∈ K) : ∃ x ∈ t, y ∈ U x := by
    simpa only [mem_iUnion, exists_prop] using hcover hy
  obtain ⟨z,hz⟩ := hn
  obtain ⟨v,hv,-⟩ := witness z hz
  let : Nonempty (↥t) := ⟨⟨v,hv⟩⟩
  refine ⟨t, inferInstance, inferInstance, fun i => a i.val,
    fun i => f i.val - a i.val * i.val - 2 * ε, fun y hy => ⟨?_,?_⟩⟩
  · apply le_ciInf
    intro i
    have h := ha i.val y (interior_subset (hK hy))
    dsimp only
    linarith
  · obtain ⟨x,hx,hxy⟩ := witness y hy
    change a x * (y - x) + f x < f y + ε at hxy
    apply (ciInf_le (Set.finite_range _).bddBelow (⟨x,hx⟩ : ↥t)).trans
    dsimp only
    linarith

/-- Exhaust an open interval by closed intervals that each contain two fixed
interior points. This also applies to rays and the entire real line. -/
private theorem interval_exhaustion {U : Set ℝ} (hu : IsOpen U) (hc : Convex ℝ U)
    {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) (hab : a < b) :
    ∃ l u : ℕ → ℝ, (∀ n, l n < u n) ∧ (∀ n, Icc (l n) (u n) ⊆ U) ∧
      Monotone (fun n => Icc (l n) (u n)) ∧ ∀ x ∈ U, ∃ n, x ∈ Icc (l n) (u n) := by
  classical
  let : LocallyCompactSpace U := hu.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let S (n : ℕ) : Set ℝ := insert a (insert b (Subtype.val '' K n))
  have hS (n : ℕ) : IsCompact (S n) :=
    (((K.isCompact n).image continuous_subtype_val).insert b).insert a
  have has (n : ℕ) : a ∈ S n := mem_insert _ _
  have hbs (n : ℕ) : b ∈ S n := mem_insert_of_mem _ (mem_insert _ _)
  have hsub (n : ℕ) : S n ⊆ U := by
    rintro y (rfl|rfl|⟨x,-,rfl⟩)
    · exact ha
    · exact hb
    · exact x.2
  have hmono : Monotone S := fun _ _ h => insert_subset_insert
    (insert_subset_insert (image_mono (K.subset h)))
  choose l hl hmin using fun n => (hS n).exists_isMinOn ⟨a, has n⟩
    (continuousOn_id : ContinuousOn id (S n))
  choose u hu' hmax using fun n => (hS n).exists_isMaxOn ⟨a, has n⟩
    (continuousOn_id : ContinuousOn id (S n))
  refine ⟨l,u, fun n => lt_of_le_of_lt (hmin n (has n)) (lt_of_lt_of_le hab (hmax n (hbs n))),
    fun n => hc.ordConnected.out (hsub n (hl n)) (hsub n (hu' n)), ?_, ?_⟩
  · intro n m h
    exact Icc_subset_Icc (hmin m (hmono h (hl n))) (hmax m (hmono h (hu' n)))
  · intro x hx
    obtain ⟨n, hn⟩ := K.exists_mem (⟨x,hx⟩ : U)
    have hs : x ∈ S n := mem_insert_of_mem _ (mem_insert_of_mem _ ⟨⟨x,hx⟩,hn,rfl⟩)
    exact ⟨n,hmin n hs,hmax n hs⟩

open OMA.S_mo_387490

private theorem approximate_density (f : ℝ → ℝ) (hf : IsLogConcaveDensity f) :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ x, Monotone (fun n => g n x)) ∧ (∀ n x, g n x ≤ f x) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), (⨆ n, ENNReal.ofReal (g n x)) = ENNReal.ofReal (f x)) ∧
      ∀ n, ∃ (l u : ℝ) (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (m b : ι → ℝ),
        l < u ∧ ∀ x, g n x = if x ∈ Icc l u then Real.exp (⨅ i, m i*x+b i) else 0 := by
  classical
  obtain ⟨-,hpos,hlog,hmass⟩ := hf
  let D := {x : ℝ | 0 < f x}
  let U := interior D
  have hconc := LogConcaveTail.log_density_concave f hlog
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ U ∨ f x = 0 :=
    LogConcaveTail.ae_interior_or_zero hlog hpos
  have hn : U.Nonempty := by
    by_contra h
    have he : (fun x => ENNReal.ofReal (f x)) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hae] with x hx
      rw [hx.resolve_left (fun hu => h ⟨x,hu⟩), ENNReal.ofReal_zero]
    have := lintegral_congr_ae he
    simp [hmass] at this
  obtain ⟨a,ha⟩ := hn
  obtain ⟨v,w,hav,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds ha)
  obtain ⟨b,hab,hbw⟩ := exists_between hav.2
  obtain ⟨l,u,hlu,hU,hnest,hcov⟩ := interval_exhaustion isOpen_interior hconc.1.interior ha
    (hw ⟨hav.1.trans hab,hbw⟩) hab
  let K (n : ℕ) := Icc (l n) (u n)
  let δ (n : ℕ) : ℝ := (1/2 : ℝ)^n
  have hd (n : ℕ) : 0 < δ n := pow_pos (by norm_num) _
  have hsucc (n : ℕ) : 2 * δ (n+1) = δ n := by dsimp [δ]; rw [pow_succ]; ring
  choose ι fin ne m b₀ hbound using fun n =>
    finite_approximation hconc (hU n) isCompact_Icc (nonempty_Icc.2 (hlu n).le) (hd n)
  let p (n : ℕ) (x : ℝ) := ⨅ i : ι n, m n i*x + b₀ n i
  let g (n : ℕ) (x : ℝ) := if x ∈ K n then Real.exp (p n x) else 0
  have hgp (n : ℕ) (x : ℝ) : 0 ≤ g n x := by simp only [g]; split <;> positivity
  have hmono (x : ℝ) : Monotone (fun n => g n x) := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases hx : x ∈ K n
    · have hx' : x ∈ K (n+1) := hnest n.le_succ hx
      simp only [g, if_pos hx, if_pos hx', Real.exp_le_exp]
      exact (hbound n x hx).2.trans (by simpa only [hsucc] using (hbound (n+1) x hx').1)
    · simpa only [g, if_neg hx] using hgp (n+1) x
  have hle (n : ℕ) (x : ℝ) : g n x ≤ f x := by
    by_cases hx : x ∈ K n
    · have hx' : 0 < f x := show x ∈ D from interior_subset (hU n hx)
      rw [show g n x = Real.exp (p n x) from if_pos hx, ← Real.exp_log hx']
      exact Real.exp_le_exp.mpr ((hbound n x hx).2.trans (sub_le_self _ (hd n).le))
    · simpa only [g, if_neg hx] using hpos x
  refine ⟨g,hmono,hle,?_,fun n => ⟨l n,u n,ι n,fin n,ne n,m n,b₀ n,hlu n,fun _ => rfl⟩⟩
  filter_upwards [hae] with x hx
  rcases hx with hx | hz
  · obtain ⟨N,hN⟩ := hcov x hx
    have hx' : 0 < f x := show x ∈ D from interior_subset hx
    have hδ : Tendsto δ atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hloglim : Tendsto (fun n => Real.log (f x) - 2*δ n) atTop (𝓝 (Real.log (f x))) := by
      simpa using (tendsto_const_nhds (x := Real.log (f x))).sub (hδ.const_mul 2)
    have hlim : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => Real.exp (Real.log (f x)-2*δ n))
          (h := fun _ : ℕ => f x) (by simpa only [Function.comp_def, Real.exp_log hx'] using (Real.continuous_exp.tendsto _).comp hloglim) tendsto_const_nhds
      · filter_upwards [eventually_ge_atTop N] with n hn
        have hy : x ∈ K n := hnest hn hN
        simpa only [g,if_pos hy,Real.exp_le_exp] using (hbound n x hy).1
      · exact Filter.Eventually.of_forall (fun n => hle n x)
    exact tendsto_nhds_unique (tendsto_atTop_iSup (fun _ _ h => ENNReal.ofReal_le_ofReal (hmono x h)))
      (ENNReal.tendsto_ofReal hlim)
  · have hzero (n : ℕ) : g n x = 0 := le_antisymm ((hle n x).trans_eq hz) (hgp n x)
    simp [hzero,hz]

end AffineDensityApproximation

theorem OMA.solution : OMA.R_mo_387490_R1.H2 :=
  AffineDensityApproximation.approximate_density
