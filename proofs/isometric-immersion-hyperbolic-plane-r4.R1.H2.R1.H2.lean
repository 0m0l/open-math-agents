import OMAReductions.R_isometric_immersion_hyperbolic_plane_r4_R1_H2_R1

-- Step isometric-immersion-hyperbolic-plane-r4.R1.H2.R1.H2: hypothesis H2 of reduction isometric-immersion-hyperbolic-plane-r4.R1.H2.R1
-- Credit: @Stewasev

namespace OMA.H2Proof

open OMA.S_isometric_immersion_hyperbolic_plane_r4
open scoped ContDiff Topology
open Filter

private abbrev E := ℝ × ℝ
private abbrev V := (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)
private abbrev W (k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V

private lemma finiteDimensional_W : ∀ k : ℕ, FiniteDimensional ℝ (W k)
  | 0 => (continuousMultilinearCurryFin0 ℝ E V).symm.toLinearEquiv.finiteDimensional
  | k + 1 => by
    have : FiniteDimensional ℝ (W k) := finiteDimensional_W k
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).symm.toLinearEquiv.finiteDimensional

private lemma isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const continuous_snd

private def K (m : ℕ) : Set E :=
  Set.Icc (-(m + 1 : ℝ)) (m + 1) ×ˢ Set.Icc (1 / (m + 1 : ℝ)) (m + 1)

private lemma isCompact_K (m : ℕ) : IsCompact (K m) :=
  isCompact_Icc.prod isCompact_Icc

private lemma convex_K (m : ℕ) : Convex ℝ (K m) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

private lemma K_subset_U (m : ℕ) : K m ⊆ upperHalfPlane := by
  intro p hp
  have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
  exact lt_of_lt_of_le hpos hp.2.1

private lemma K_nonempty (m : ℕ) : (K m).Nonempty := by
  refine ⟨(0, 1), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith
  · linarith
  · rw [div_le_one (by positivity)]; linarith
  · linarith

private lemma exists_K_mem_nhds {p : E} (hp : p ∈ upperHalfPlane) : ∃ m : ℕ, K m ∈ 𝓝 p := by
  have hp2 : 0 < p.2 := hp
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max |p.1| p.2) (1 / p.2))
  refine ⟨m, Filter.mem_of_superset ?_ (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)⟩
  have h1 : |p.1| < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have h2 : p.2 < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have h3 : 1 / p.2 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have h1' : -(m + 1 : ℝ) < p.1 ∧ p.1 < m + 1 := by
    have := abs_lt.mp h1
    constructor <;> linarith
  have h3' : 1 / (m + 1 : ℝ) < p.2 := by
    rw [div_lt_iff₀ (by positivity)]
    have : 1 < p.2 * (m : ℝ) := by
      rwa [div_lt_iff₀ hp2, mul_comm] at h3
    nlinarith
  have hopen : IsOpen (Set.Ioo (-(m + 1 : ℝ)) (m + 1) ×ˢ Set.Ioo (1 / (m + 1 : ℝ)) (m + 1)) :=
    isOpen_Ioo.prod isOpen_Ioo
  exact hopen.mem_nhds ⟨h1', h3', by linarith⟩

/-- General diagonal extraction for properties stable under subsequences and index shifts. -/
private lemma diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (h_sub : ∀ j (s t : ℕ → ℕ), StrictMono t → P j s → P j (s ∘ t))
    (h_shift : ∀ j s, P j (fun n => s (n + j)) → P j s)
    (h_step : ∀ j (s : ℕ → ℕ), StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧ P j (s ∘ t)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j, P j s := by
  choose step hstep_mono hstep_P using h_step
  let seq : ℕ → { s : ℕ → ℕ // StrictMono s } :=
    Nat.rec (motive := fun _ => { s : ℕ → ℕ // StrictMono s }) ⟨id, strictMono_id⟩ fun j prev =>
      ⟨prev.1 ∘ step j prev.1 prev.2, prev.2.comp (hstep_mono j prev.1 prev.2)⟩
  have hseq_sub : ∀ j d, ∃ τ : ℕ → ℕ, (seq (j + d)).1 = (seq j).1 ∘ τ := by
    intro j d
    induction d with
    | zero => exact ⟨id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ⟩ := ih
      refine ⟨τ ∘ step (j + d) (seq (j + d)).1 (seq (j + d)).2, ?_⟩
      funext n
      exact congrFun hτ _
  let s : ℕ → ℕ := fun n => (seq (n + 1)).1 n
  have hs_mono : StrictMono s := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change (seq (n + 1)).1 n < (seq (n + 1)).1 (step (n + 1) (seq (n + 1)).1 (seq (n + 1)).2 (n + 1))
    apply (seq (n + 1)).2
    exact lt_of_lt_of_le (Nat.lt_succ_self n) ((hstep_mono (n + 1) (seq (n + 1)).1 (seq (n + 1)).2).id_le _)
  refine ⟨s, hs_mono, fun j => ?_⟩
  apply h_shift j
  have h_ex : ∀ n, ∃ k, s (n + j) = (seq (j + 1)).1 k := by
    intro n
    obtain ⟨τ, hτ⟩ := hseq_sub (j + 1) n
    refine ⟨τ (n + j), ?_⟩
    have hidx : j + 1 + n = n + j + 1 := by omega
    change (seq (n + j + 1)).1 (n + j) = _
    rw [← hidx, hτ]
    rfl
  choose t ht using h_ex
  have ht_mono : StrictMono t := by
    intro a b hab
    have hlt : (seq (j + 1)).1 (t a) < (seq (j + 1)).1 (t b) := by
      rw [← ht a, ← ht b]
      exact hs_mono (by omega)
    exact (seq (j + 1)).2.lt_iff_lt.mp hlt
  have hfun : (fun n => s (n + j)) = (seq (j + 1)).1 ∘ t := funext ht
  rw [hfun]
  exact h_sub j (seq (j + 1)).1 t ht_mono (hstep_P j (seq j).1 (seq j).2)

/-- Single-step Arzelà-Ascoli: uniform bounds on values and derivatives on a compact convex set
yield a uniformly Cauchy subsequence. -/
private lemma exists_uniformCauchy_subseq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set E} (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty)
    {g : ℕ → E → X} {C0 C1 : ℝ}
    (hdiff : ∀ n, ∀ p ∈ S, DifferentiableAt ℝ (g n) p)
    (hC0 : ∀ n, ∀ p ∈ S, ‖g n p‖ ≤ C0)
    (hC1 : ∀ n, ∀ p ∈ S, ‖fderiv ℝ (g n) p‖ ≤ C1) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ p ∈ S, ‖g (t a) p - g (t b) p‖ < ε := by
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨dSub, hd_dense⟩ := TopologicalSpace.exists_dense_seq S
  let d : ℕ → E := fun i => (dSub i).1
  have hd_mem : ∀ i, d i ∈ S := fun i => (dSub i).2
  have hd_approx : ∀ p ∈ S, ∀ δ > 0, ∃ i, ‖p - d i‖ < δ := by
    intro p hp δ hδ
    obtain ⟨i, hi⟩ := hd_dense.exists_dist_lt (⟨p, hp⟩ : S) hδ
    exact ⟨i, by simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hi⟩
  obtain ⟨t, ht_mono, ht_conv⟩ := diagonal_subseq
    (P := fun i s => ∃ y : X, Tendsto (fun n => g (s n) (d i)) atTop (𝓝 y))
    (fun i s u hu ⟨y, hy⟩ => ⟨y, hy.comp hu.tendsto_atTop⟩)
    (fun i s ⟨y, hy⟩ => ⟨y, (tendsto_add_atTop_iff_nat i).mp hy⟩)
    (fun i s _ => by
      have hcomp : IsCompact (Metric.closedBall (0 : X) C0) := isCompact_closedBall 0 C0
      have hmem : ∀ n, g (s n) (d i) ∈ Metric.closedBall (0 : X) C0 := fun n => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hC0 (s n) (d i) (hd_mem i)
      obtain ⟨y, _, u, hu, hy⟩ := hcomp.tendsto_subseq hmem
      exact ⟨u, hu, y, hy⟩)
  refine ⟨t, ht_mono, fun ε hε => ?_⟩
  let M : ℝ := max C1 0 + 1
  have hM_pos : 0 < M := by positivity
  have hC1_le : C1 ≤ M := by
    have : C1 ≤ max C1 0 := le_max_left _ _
    linarith
  let δ : ℝ := ε / (3 * M)
  have hδ_pos : 0 < δ := by positivity
  have hcover : S ⊆ ⋃ i : ℕ, Metric.ball (d i) δ := by
    intro p hp
    obtain ⟨i, hi⟩ := hd_approx p hp δ hδ_pos
    exact Set.mem_iUnion.mpr ⟨i, by simpa [Metric.mem_ball, dist_eq_norm] using hi⟩
  obtain ⟨F, hF⟩ := hS_comp.elim_finite_subcover (fun i => Metric.ball (d i) δ)
    (fun _ => Metric.isOpen_ball) hcover
  have hcauchy : ∀ i, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ‖g (t a) (d i) - g (t b) (d i)‖ < ε / 3 := by
    intro i
    obtain ⟨y, hy⟩ := ht_conv i
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) (by positivity)
    exact ⟨N, fun a ha b hb => by simpa [dist_eq_norm] using hN a ha b hb⟩
  choose N_of hN_of using hcauchy
  refine ⟨F.sup N_of, fun a ha b hb p hp => ?_⟩
  have hpF := hF hp
  simp only [Set.mem_iUnion] at hpF
  obtain ⟨i, hiF, hpi⟩ := hpF
  have hdist : ‖p - d i‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hpi
  have hlip : ∀ n, ‖g n p - g n (d i)‖ < ε / 3 := fun n => by
    have h1 : ‖g n p - g n (d i)‖ ≤ C1 * ‖p - d i‖ :=
      hS_conv.norm_image_sub_le_of_norm_fderiv_le (hdiff n) (hC1 n) (hd_mem i) hp
    have h2 : C1 * ‖p - d i‖ ≤ M * ‖p - d i‖ :=
      mul_le_mul_of_nonneg_right hC1_le (norm_nonneg _)
    have h3 : M * ‖p - d i‖ < M * δ := mul_lt_mul_of_pos_left hdist hM_pos
    have h4 : M * δ = ε / 3 := by
      dsimp [δ]
      field_simp [hM_pos.ne']
    linarith
  have hmid : ‖g (t a) (d i) - g (t b) (d i)‖ < ε / 3 :=
    hN_of i a (le_trans (Finset.le_sup hiF) ha) b (le_trans (Finset.le_sup hiF) hb)
  have htri : ‖g (t a) p - g (t b) p‖ ≤
      ‖g (t a) p - g (t a) (d i)‖ + ‖g (t a) (d i) - g (t b) (d i)‖ +
      ‖g (t b) (d i) - g (t b) p‖ := by
    calc ‖g (t a) p - g (t b) p‖
        = ‖(g (t a) p - g (t a) (d i)) + (g (t a) (d i) - g (t b) (d i)) +
           (g (t b) (d i) - g (t b) p)‖ := by abel_nf
      _ ≤ ‖(g (t a) p - g (t a) (d i)) + (g (t a) (d i) - g (t b) (d i))‖ +
          ‖g (t b) (d i) - g (t b) p‖ := norm_add_le _ _
      _ ≤ ‖g (t a) p - g (t a) (d i)‖ + ‖g (t a) (d i) - g (t b) (d i)‖ +
          ‖g (t b) (d i) - g (t b) p‖ := by gcongr; exact norm_add_le _ _
  have h1 := hlip (t a)
  have h2 : ‖g (t b) (d i) - g (t b) p‖ < ε / 3 := by rw [norm_sub_rev]; exact hlip (t b)
  linarith

private lemma extract_uniformCauchy_all
    (F : ℕ → E → V)
    (hF_diff : ∀ n k, DifferentiableOn ℝ (iteratedFDeriv ℝ k (F n)) upperHalfPlane)
    (hbounds : ∀ S : Set E, IsCompact S → S ⊆ upperHalfPlane →
      ∀ k : ℕ, ∃ C : ℝ, ∀ n, ∀ p ∈ S, ‖iteratedFDeriv ℝ k (F n) p‖ ≤ C) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ m k, ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ p ∈ K m,
        ‖iteratedFDeriv ℝ k (F (s a)) p - iteratedFDeriv ℝ k (F (s b)) p‖ < ε := by
  let Q (m k : ℕ) (s : ℕ → ℕ) : Prop :=
    ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ p ∈ K m,
      ‖iteratedFDeriv ℝ k (F (s a)) p - iteratedFDeriv ℝ k (F (s b)) p‖ < ε
  obtain ⟨s, hs_mono, hs_cauchy⟩ := diagonal_subseq
    (P := fun j s => Q (Nat.unpair j).1 (Nat.unpair j).2 s)
    (fun j s t ht hP ε hε => by
      obtain ⟨N, hN⟩ := hP ε hε
      exact ⟨N, fun a ha b hb p hp =>
        hN (t a) (le_trans ha (ht.id_le a)) (t b) (le_trans hb (ht.id_le b)) p hp⟩)
    (fun j s hP ε hε => by
      obtain ⟨N, hN⟩ := hP ε hε
      exact ⟨N + j, fun a ha b hb p hp => by
        have ha' : a - j ≥ N := by omega
        have hb' : b - j ≥ N := by omega
        have h := hN (a - j) ha' (b - j) hb' p hp
        dsimp only at h
        rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h⟩)
    (fun j s _ => by
      let m := (Nat.unpair j).1
      let k := (Nat.unpair j).2
      have : FiniteDimensional ℝ (W k) := finiteDimensional_W k
      obtain ⟨C0, hC0⟩ := hbounds (K m) (isCompact_K m) (K_subset_U m) k
      obtain ⟨C1, hC1⟩ := hbounds (K m) (isCompact_K m) (K_subset_U m) (k + 1)
      refine exists_uniformCauchy_subseq (isCompact_K m) (convex_K m) (K_nonempty m)
        (g := fun n => iteratedFDeriv ℝ k (F (s n))) (C0 := C0) (C1 := C1) ?_ ?_ ?_
      · intro n p hp
        exact (hF_diff (s n) k p (K_subset_U m hp)).differentiableAt
          (isOpen_upperHalfPlane.mem_nhds (K_subset_U m hp))
      · intro n p hp
        exact hC0 (s n) p hp
      · intro n p hp
        rw [norm_fderiv_iteratedFDeriv]
        exact hC1 (s n) p hp)
  refine ⟨s, hs_mono, fun m k => ?_⟩
  have h := hs_cauchy (Nat.pair m k)
  rw [Nat.unpair_pair] at h
  exact h

private lemma tendstoLocallyUniformlyOn_of_uniformCauchy
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u : ℕ → E → X)
    (hcauchy : ∀ m, ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ p ∈ K m, ‖u a p - u b p‖ < ε) :
    let g : E → X := fun p => limUnder atTop (fun n => u n p)
    (∀ p ∈ upperHalfPlane, Tendsto (fun n => u n p) atTop (𝓝 (g p))) ∧
      TendstoLocallyUniformlyOn u g atTop upperHalfPlane := by
  intro g
  have hpt : ∀ p ∈ upperHalfPlane, Tendsto (fun n => u n p) atTop (𝓝 (g p)) := by
    intro p hp
    obtain ⟨m, hm⟩ := exists_K_mem_nhds hp
    have hpK : p ∈ K m := mem_of_mem_nhds hm
    have hc : CauchySeq (fun n => u n p) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy m ε hε
      exact ⟨N, fun a ha b hb => by simpa [dist_eq_norm] using hN a ha b hb p hpK⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    have heq : g p = y := hy.limUnder_eq
    rwa [heq]
  have hunif : ∀ m, TendstoUniformlyOn u g atTop (K m) := by
    intro m
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy m (ε / 2) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun a ha p hp => ?_⟩
    have hle : ‖g p - u a p‖ ≤ ε / 2 := by
      have h_tend : Tendsto (fun b => ‖u b p - u a p‖) atTop (𝓝 ‖g p - u a p‖) :=
        ((hpt p (K_subset_U m hp)).sub tendsto_const_nhds).norm
      refine le_of_tendsto h_tend ?_
      rw [Filter.eventually_atTop]
      exact ⟨N, fun b hb => le_of_lt (hN b hb a ha p hp)⟩
    rw [dist_eq_norm]
    linarith
  refine ⟨hpt, ?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε p hp
  obtain ⟨m, hm⟩ := exists_K_mem_nhds hp
  refine ⟨K m, mem_nhdsWithin_of_mem_nhds hm, ?_⟩
  exact (Metric.tendstoUniformlyOn_iff.mp (hunif m)) ε hε

private lemma contDiffOn_comp_curryLeft {k : ℕ} {m : WithTop ℕ∞}
    {h : E → W (k + 1)} {S : Set E} (hh : ContDiffOn ℝ m h S) :
    ContDiffOn ℝ m
      (fun p => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V (h p)) S := by
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V
  have hbl : IsBoundedLinearMap ℝ (fun x : W (k + 1) => e x) :=
    ⟨⟨fun x y => e.map_add x y, fun c x => e.map_smul c x⟩,
      1, zero_lt_one, fun x => by simp [e.norm_map]⟩
  exact hbl.contDiff.comp_contDiffOn hh

private lemma contDiffOn_comp_curryFin0 {m : WithTop ℕ∞}
    {h : E → W 0} {S : Set E} (hh : ContDiffOn ℝ m h S) :
    ContDiffOn ℝ m (fun p => continuousMultilinearCurryFin0 ℝ E V (h p)) S :=
  (continuousMultilinearCurryFin0 ℝ E V).toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hh

private lemma fderiv_comp_clm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {h : E → X} {h' : E →L[ℝ] X} {p : E}
    (hh : HasFDerivAt h h' p) : fderiv ℝ (fun q => L (h q)) p = L.comp h' :=
  (L.hasFDerivAt.comp p hh).fderiv

private lemma contDiffOn_infty_of_hasFDeriv_shift
    (g : ∀ k, E → W k)
    (hg_hasFDeriv : ∀ k, ∀ p ∈ upperHalfPlane,
      HasFDerivAt (g k)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V (g (k + 1) p)) p) :
    ContDiffOn ℝ ∞ (g 0) upperHalfPlane := by
  have hg_diff : ∀ k, DifferentiableOn ℝ (g k) upperHalfPlane :=
    fun k p hp => (hg_hasFDeriv k p hp).differentiableAt.differentiableWithinAt
  have hg_fderiv : ∀ k, ∀ p ∈ upperHalfPlane,
      fderiv ℝ (g k) p =
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V (g (k + 1) p) :=
    fun k p hp => (hg_hasFDeriv k p hp).fderiv
  have hg_contDiff : ∀ m : ℕ, ∀ k : ℕ, ContDiffOn ℝ m (g k) upperHalfPlane := by
    intro m
    induction m with
    | zero =>
      intro k
      exact contDiffOn_zero.mpr (hg_diff k).continuousOn
    | succ m ih =>
      intro k
      push_cast
      rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_upperHalfPlane]
      refine ⟨hg_diff k, by simp, ?_⟩
      have hcomp := contDiffOn_comp_curryLeft (ih (k + 1))
      exact hcomp.congr fun p hp => hg_fderiv k p hp
  exact contDiffOn_infty.mpr fun m => hg_contDiff m 0

private lemma smooth_limit_of_uniformCauchy
    (F : ℕ → E → V) (s : ℕ → ℕ)
    (hF_diff : ∀ n k, DifferentiableOn ℝ (iteratedFDeriv ℝ k (F n)) upperHalfPlane)
    (hs_unif_cauchy : ∀ m k, ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ p ∈ K m,
      ‖iteratedFDeriv ℝ k (F (s a)) p - iteratedFDeriv ℝ k (F (s b)) p‖ < ε) :
    ∃ f : E → V, ContDiffOn ℝ ∞ f upperHalfPlane ∧
      ∀ p ∈ upperHalfPlane,
        Tendsto (fun n => F (s n) p) atTop (𝓝 (f p)) ∧
        Tendsto (fun n => fderiv ℝ (F (s n)) p) atTop (𝓝 (fderiv ℝ f p)) := by
  let g : ∀ k, E → W k := fun k p => limUnder atTop (fun n => iteratedFDeriv ℝ k (F (s n)) p)
  have hg_conv : ∀ k,
      (∀ p ∈ upperHalfPlane, Tendsto (fun n => iteratedFDeriv ℝ k (F (s n)) p) atTop (𝓝 (g k p))) ∧
      TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ k (F (s n))) (g k) atTop upperHalfPlane := by
    intro k
    have : FiniteDimensional ℝ (W k) := finiteDimensional_W k
    have : CompleteSpace (W k) := FiniteDimensional.complete ℝ (W k)
    exact tendstoLocallyUniformlyOn_of_uniformCauchy
      (fun n => iteratedFDeriv ℝ k (F (s n))) (fun m => hs_unif_cauchy m k)
  have hg_hasFDeriv : ∀ k, ∀ p ∈ upperHalfPlane,
      HasFDerivAt (g k)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V (g (k + 1) p)) p := by
    intro k p hp
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V
    have h_tlu : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (iteratedFDeriv ℝ k (F (s n))))
        (e ∘ g (k + 1)) atTop upperHalfPlane := by
      have heq : (fun n => fderiv ℝ (iteratedFDeriv ℝ k (F (s n)))) =
          (fun n => e ∘ iteratedFDeriv ℝ (k + 1) (F (s n))) := by
        funext n
        exact fderiv_iteratedFDeriv
      rw [heq]
      exact e.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hg_conv (k + 1)).2
    exact hasFDerivAt_of_tendsto_locally_uniformly_on' isOpen_upperHalfPlane h_tlu
      (fun n => hF_diff (s n) k) (hg_conv k).1 hp
  have hg0_smooth : ContDiffOn ℝ ∞ (g 0) upperHalfPlane :=
    contDiffOn_infty_of_hasFDeriv_shift g hg_hasFDeriv
  let e0 := (continuousMultilinearCurryFin0 ℝ E V).toLinearIsometry.toContinuousLinearMap
  let f : E → V := fun p => e0 (g 0 p)
  have hf_smooth : ContDiffOn ℝ ∞ f upperHalfPlane :=
    contDiffOn_comp_curryFin0 hg0_smooth
  refine ⟨f, hf_smooth, fun p hp => ⟨?_, ?_⟩⟩
  · have h0 := (e0.continuous.tendsto (g 0 p)).comp ((hg_conv 0).1 p hp)
    refine h0.congr fun n => ?_
    simp [e0, iteratedFDeriv_zero_eq_comp]
  · have h_fderiv_f : fderiv ℝ f p =
        e0.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => E) V (g 1 p)) :=
      fderiv_comp_clm e0 (hg_hasFDeriv 0 p hp)
    have h_fderiv_F : ∀ n, fderiv ℝ (F (s n)) p =
        e0.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => E) V
          (iteratedFDeriv ℝ 1 (F (s n)) p)) := by
      intro n
      have hFn_eq : F (s n) = fun q => e0 (iteratedFDeriv ℝ 0 (F (s n)) q) := by
        funext q
        simp [e0, iteratedFDeriv_zero_eq_comp]
      have hdiff0 : DifferentiableAt ℝ (iteratedFDeriv ℝ 0 (F (s n))) p :=
        (hF_diff (s n) 0 p hp).differentiableAt (isOpen_upperHalfPlane.mem_nhds hp)
      have h1 : fderiv ℝ (F (s n)) p = e0.comp (fderiv ℝ (iteratedFDeriv ℝ 0 (F (s n))) p) := by
        have h2 := fderiv_comp_clm e0 hdiff0.hasFDerivAt
        rwa [← hFn_eq] at h2
      exact h1
    rw [h_fderiv_f]
    simp_rw [h_fderiv_F]
    have hcont : Continuous (fun A : W 1 =>
        e0.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => E) V A)) :=
      (ContinuousLinearMap.compL ℝ E (W 0) V e0).continuous.comp
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => E) V).continuous
    exact (hcont.tendsto (g 1 p)).comp ((hg_conv 1).1 p hp)

end OMA.H2Proof

open OMA.S_isometric_immersion_hyperbolic_plane_r4 OMA.H2Proof in
open scoped ContDiff in
theorem OMA.solution : OMA.R_isometric_immersion_hyperbolic_plane_r4_R1_H2_R1.H2 := by
  intro F hsmooth hbounds
  have hF_diff : ∀ n k, DifferentiableOn ℝ (iteratedFDeriv ℝ k (F n)) upperHalfPlane := by
    intro n k
    have h1 : DifferentiableOn ℝ (iteratedFDerivWithin ℝ k (F n) upperHalfPlane) upperHalfPlane :=
      (hsmooth n).differentiableOn_iteratedFDerivWithin
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) isOpen_upperHalfPlane.uniqueDiffOn
    exact h1.congr fun p hp => (iteratedFDerivWithin_of_isOpen k isOpen_upperHalfPlane hp).symm
  obtain ⟨s, hs_mono, hs_cauchy⟩ := extract_uniformCauchy_all F hF_diff hbounds
  obtain ⟨f, hf_smooth, hf_lim⟩ := smooth_limit_of_uniformCauchy F s hF_diff hs_cauchy
  exact ⟨s, f, hs_mono, hf_smooth, hf_lim⟩
