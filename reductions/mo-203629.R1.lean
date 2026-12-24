import OMAStatements.S_mo_203629

/-!
# Finite-block maximal reduction for Neumann eigenfunction gradients

The weak eigenvalue equation diagonalizes the modal gradient energy. The
scalar partial sums converge by completeness of the orthonormal basis.
The gradient partial sums converge in L² by the energy bound for the weak
gradient, and testing the limit against compactly supported smooth
functions identifies it as that gradient. A uniform finite-block
estimate in measure then controls every tail oscillation. Together with
an almost-everywhere convergent subsequence, it gives convergence of all
the partial sums.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace OMA.R_mo_203629_R1

open OMA.S_mo_203629

private theorem real_toLp_inner {d : ℕ} {Ω : Set (Space d)}
    {u v : Space d → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω)) :
    ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ x in Ω, u x * v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

private theorem vector_toLp_inner {d : ℕ} {Ω : Set (Space d)}
    {u v : Space d → Space d}
    (hu : MemLp u 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω)) :
    ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ x in Ω, ⟪u x, v x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem gradMode_inner {d : ℕ} {Ω : Set (Space d)}
    (b : NeumannBasis Ω) (j k : ℕ) :
    ⟪((b.weakGradient j).2.1.toLp (b.gradient j)), ((b.weakGradient k).2.1.toLp (b.gradient k))⟫_ℝ = if j = k then b.eigenvalue j else 0 := by
  rw [vector_toLp_inner, b.equation j (b.value k) (b.gradient k) (b.weakGradient k),
    ← real_toLp_inner (b.weakGradient j).1 (b.weakGradient k).1]
  change b.eigenvalue j * ⟪((b.weakGradient j).1.toLp (b.value j)), ((b.weakGradient k).1.toLp (b.value k))⟫_ℝ = _
  rw [orthonormal_iff_ite.mp b.orthonormal j k]
  split <;> simp

private theorem gradMode_inner_target {d : ℕ} {Ω : Set (Space d)}
    (b : NeumannBasis Ω) {u : Space d → ℝ} {g : Space d → Space d}
    (hg : HasWeakGradient Ω u g) (j : ℕ) :
    ⟪((b.weakGradient j).2.1.toLp (b.gradient j)), hg.2.1.toLp g⟫_ℝ = b.eigenvalue j * ⟪((b.weakGradient j).1.toLp (b.value j)), hg.1.toLp u⟫_ℝ := by
  rw [vector_toLp_inner, real_toLp_inner, b.equation j u g hg]

private theorem gradMode_eigenvalue_nonneg {d : ℕ} {Ω : Set (Space d)}
    (b : NeumannBasis Ω) (j : ℕ) : 0 ≤ b.eigenvalue j := by
  have hp := real_inner_self_nonneg (x := ((b.weakGradient j).2.1.toLp (b.gradient j)))
  rw [gradMode_inner, if_pos rfl] at hp
  exact hp

private theorem gradMode_sum_inner_self {d : ℕ} {Ω : Set (Space d)}
    (b : NeumannBasis Ω) (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ j ∈ s, c j • ((b.weakGradient j).2.1.toLp (b.gradient j))‖ ^ 2 = ∑ j ∈ s, b.eigenvalue j * c j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, gradMode_inner]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' s j, if_pos hj]
  ring

private theorem modal_gradients_tendsto {d : ℕ} {Ω : Set (Space d)}
    (b : NeumannBasis Ω) {u : Space d → ℝ} {g : Space d → Space d}
    (h : HasWeakGradient Ω u g) :
    ∃ q : Lp (Space d) 2 (volume.restrict Ω),
      Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ⟪((b.weakGradient j).1.toLp (b.value j)), h.1.toLp u⟫_ℝ • ((b.weakGradient j).2.1.toLp (b.gradient j)))
        atTop (𝓝 q) := by
  let c j := ⟪((b.weakGradient j).1.toLp (b.value j)), h.1.toLp u⟫_ℝ
  let q n := ∑ j ∈ Finset.range n, c j • ((b.weakGradient j).2.1.toLp (b.gradient j))
  let e n := ∑ j ∈ Finset.range n, b.eigenvalue j * (c j) ^ 2
  let v := h.2.1.toLp g
  have he (n : ℕ) : ‖q n‖ ^ 2 = e n := gradMode_sum_inner_self b _ c
  have hq (n : ℕ) : ⟪q n, v⟫_ℝ = e n := by
    simp only [q, sum_inner, real_inner_smul_left, e]
    simp_rw [show ∀ j, ⟪((b.weakGradient j).2.1.toLp (b.gradient j)), v⟫_ℝ = b.eigenvalue j * c j from
      gradMode_inner_target b h]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have heBound (n : ℕ) : e n ≤ ‖v‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖q n - v‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, he, hq] at hnonneg
    linarith
  have heMono : Monotone e := by
    apply monotone_nat_of_le_succ
    intro n
    rw [show e (n + 1) = e n + b.eigenvalue n * c n ^ 2 from Finset.sum_range_succ _ n]
    exact le_add_of_nonneg_right (mul_nonneg (gradMode_eigenvalue_nonneg b n) (sq_nonneg _))
  have heLim := tendsto_atTop_ciSup heMono ⟨‖v‖ ^ 2, by rintro _ ⟨n, rfl⟩; exact heBound n⟩
  have hqDist (m n : ℕ) (hmn : m ≤ n) : dist (q n) (q m) ^ 2 = e n - e m := by
    rw [dist_eq_norm, ← Finset.sum_Ico_eq_sub _ hmn]
    exact (gradMode_sum_inner_self b _ c).trans (Finset.sum_Ico_eq_sub _ hmn)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr ?_)
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp heLim (ε ^ 2 / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have hdist := hqDist n₀ n hn
  have hn' := hn₀ n hn
  have hn₀' := hn₀ n₀ le_rfl
  rw [Real.dist_eq] at hn' hn₀'
  obtain ⟨hleft, hright⟩ := abs_lt.mp hn'
  obtain ⟨hleft₀, hright₀⟩ := abs_lt.mp hn₀'
  change dist (q n) (q n₀) < ε
  by_contra! heps
  nlinarith [mul_nonneg (sub_nonneg.mpr heps) (show 0 ≤ dist (q n) (q n₀) + ε by positivity)]

private theorem modal_values_tendsto {d : ℕ} {Ω : Set (Space d)}
    (b : NeumannBasis Ω) (u : Lp ℝ 2 (volume.restrict Ω)) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ⟪((b.weakGradient j).1.toLp (b.value j)), u⟫_ℝ • ((b.weakGradient j).1.toLp (b.value j)))
      atTop (𝓝 u) := by
  let B := HilbertBasis.mk b.orthonormal
    (show ⊤ ≤ (Submodule.span ℝ (Set.range (fun j => (b.weakGradient j).1.toLp (b.value j)))).topologicalClosure by
      rw [← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe, b.total.closure_eq]
      exact Set.subset_univ _)
  have hB : ⇑B = fun j => (b.weakGradient j).1.toLp (b.value j) := HilbertBasis.coe_mk _ _
  have h := (B.hasSum_repr u).tendsto_sum_nat
  simpa only [B.repr_apply_apply, hB] using h

private theorem inner_Lp_single {d : ℕ} {Ω : Set (Space d)}
    {u : Space d → Space d} {φ : Space d → ℝ} {i : Fin d}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hφ : MemLp (fun x => EuclideanSpace.single i (φ x)) 2 (volume.restrict Ω)) :
    ⟪hu.toLp u, hφ.toLp (fun x => EuclideanSpace.single i (φ x))⟫_ℝ =
      ∫ x in Ω, u x i * φ x := by
  rw [vector_toLp_inner]
  congr with x
  simp [EuclideanSpace.inner_single_right, mul_comm]

private theorem modal_gradient_limit {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    (b : NeumannBasis Ω) {u : Space d → ℝ} {g : Space d → Space d}
    (h : HasWeakGradient Ω u g) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ⟪((b.weakGradient j).1.toLp (b.value j)), h.1.toLp u⟫_ℝ • ((b.weakGradient j).2.1.toLp (b.gradient j)))
      atTop (𝓝 (h.2.1.toLp g)) := by
  obtain ⟨q, hq⟩ := modal_gradients_tendsto b h
  have hqeq : q = h.2.1.toLp g := by
    apply Lp.ext
    refine (ae_all_iff.mpr fun i => ?_).mono (fun x hx => PiLp.ext fun i => hx i)
    have hLoc : LocallyIntegrableOn (fun x => q x i - g x i) Ω volume := by
      apply locallyIntegrableOn_of_locallyIntegrable_restrict
      exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).comp_memLp q).sub
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).comp_memLp' h.2.1)).locallyIntegrable (by simp)
    have hzero := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    have htest (φ : Space d → ℝ) (hsm : ContDiff ℝ ∞ φ)
        (hcomp : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
        ∫ x, φ x • (q x i - g x i) = 0 := by
      let Dφ x := fderiv ℝ φ x (EuclideanSpace.single i 1)
      let Vφ x := EuclideanSpace.single i (φ x)
      have hDφ : MemLp Dφ 2 (volume.restrict Ω) :=
        ((hsm.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hcomp.fderiv_apply ℝ _)
      have hVφ : MemLp Vφ 2 (volume.restrict Ω) := by
        have hsmul : Vφ = fun x => φ x • EuclideanSpace.single i (1 : ℝ) := by
          funext x
          apply PiLp.ext
          intro j
          change (show Space d from PiLp.single 2 i (φ x)) j =
            (φ x • (show Space d from PiLp.single 2 i 1)) j
          by_cases hij : j = i <;> simp [PiLp.single_apply, hij]
        rw [hsmul]
        exact (hsm.continuous.smul continuous_const).memLp_of_hasCompactSupport hcomp.smul_right
      let A := hDφ.toLp Dφ
      let B := hVφ.toLp Vφ
      have hfg (j : ℕ) : ⟪((b.weakGradient j).1.toLp (b.value j)), A⟫_ℝ = -⟪((b.weakGradient j).2.1.toLp (b.gradient j)), B⟫_ℝ := by
        dsimp [A, B]
        rw [real_toLp_inner, inner_Lp_single]
        exact (b.weakGradient j).2.2 φ hsm hs hcomp i
      have hsum (n : ℕ) :
          ⟪∑ j ∈ Finset.range n, ⟪((b.weakGradient j).1.toLp (b.value j)), h.1.toLp u⟫_ℝ • ((b.weakGradient j).1.toLp (b.value j)), A⟫_ℝ =
          -⟪∑ j ∈ Finset.range n, ⟪((b.weakGradient j).1.toLp (b.value j)), h.1.toLp u⟫_ℝ • ((b.weakGradient j).2.1.toLp (b.gradient j)), B⟫_ℝ := by
        simp only [sum_inner, real_inner_smul_left, hfg, mul_neg, Finset.sum_neg_distrib]
      have hlimA := (modal_values_tendsto b (h.1.toLp u)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := A))
      have hlimB := (hq.inner (𝕜 := ℝ) (tendsto_const_nhds (x := B))).neg
      have hlimB' := hlimB.congr (fun n => (hsum n).symm)
      have hab : ⟪h.1.toLp u, A⟫_ℝ = -⟪q, B⟫_ℝ := tendsto_nhds_unique hlimA hlimB'
      have hgb : ⟪h.1.toLp u, A⟫_ℝ = -⟪h.2.1.toLp g, B⟫_ℝ := by
        dsimp [A, B]
        rw [real_toLp_inner, inner_Lp_single]
        exact h.2.2 φ hsm hs hcomp i
      have hinner : ⟪q, B⟫_ℝ = ⟪h.2.1.toLp g, B⟫_ℝ := by linarith
      have hqint : ⟪q, B⟫_ℝ = ∫ x in Ω, q x i * φ x := by
        simpa only [Lp.toLp_coeFn] using inner_Lp_single (Lp.memLp q) hVφ
      have hgint := inner_Lp_single h.2.1 hVφ
      change ⟪h.2.1.toLp g, B⟫_ℝ = _ at hgint
      rw [hqint, hgint] at hinner
      have hφmem : MemLp φ 2 (volume.restrict Ω) :=
        hsm.continuous.memLp_of_hasCompactSupport hcomp
      have hqmem := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).comp_memLp q
      have hgmem := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).comp_memLp' h.2.1
      have hqi : Integrable (fun x => q x i * φ x) (volume.restrict Ω) :=
        hqmem.integrable_mul hφmem
      have hgi : Integrable (fun x => g x i * φ x) (volume.restrict Ω) :=
        hgmem.integrable_mul hφmem
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hsx => hx (hs hsx)), zero_smul])]
      simp_rw [smul_eq_mul, mul_comm (φ _), sub_mul]
      rw [integral_sub hqi hgi, sub_eq_zero.mpr hinner]
    have heq := (ae_restrict_iff' hΩ.measurableSet).mpr (hzero htest)
    filter_upwards [heq, h.2.1.coeFn_toLp] with x hx hrep
    exact (sub_eq_zero.mp hx).trans (congrArg (fun v : Space d => v i) hrep).symm
  rwa [hqeq] at hq

/-- Norm convergence and uniform smallness of finite block oscillations give pointwise convergence. -/
private theorem aeTendsto_of_finiteBlock {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} (F : ℕ → Lp E 2 μ) (G : Lp E 2 μ)
    (hL2 : Tendsto F atTop (𝓝 G))
    (maximal : ∀ (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ η : ℝ, 0 < η ∧ ∀ M N, M ≤ N → dist (F N) (F M) < η →
        μ {x | ∃ j : ℕ, M ≤ j ∧ j ≤ N ∧ ε ≤ dist (F j x) (F M x)} ≤ δ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
  classical
  obtain ⟨seq, hseq, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  have hgood (q : ℚ) : ∀ᵐ x ∂μ, 0 < q →
      ∃ M, ∀ n, M ≤ n → dist (F n x) (F M x) < (q : ℝ) := by
    by_cases hq : 0 < q
    · let bad : Set X :=
        {x | ¬∃ M, ∀ n, M ≤ n → dist (F n x) (F M x) < (q : ℝ)}
      have hzero : μ bad = 0 := by
        refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_) bot_le
        have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
        obtain ⟨η, hη, hmax⟩ := maximal q hq' δ hδ
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hL2 (η / 2) (by positivity)
        let blocks (N : ℕ) : Set X := {x | ∃ j : ℕ, M ≤ j ∧ j ≤ N ∧
          (q : ℝ) ≤ dist (F j x) (F M x)}
        have hmono : Monotone blocks := by
          intro i j hij x hx
          obtain ⟨n, hnM, hni, hne⟩ := hx
          exact ⟨n, hnM, hni.trans hij, hne⟩
        have hsubset : bad ⊆ ⋃ N, blocks N := by
          intro x hx
          have hfail := (not_exists.mp hx) M
          push Not at hfail
          obtain ⟨n, hnM, hnq⟩ := hfail
          exact Set.mem_iUnion.mpr ⟨n, n, hnM, le_rfl, hnq⟩
        refine le_trans (measure_mono hsubset) ?_
        rw [hmono.measure_iUnion]
        apply iSup_le
        intro N
        by_cases hNM : M ≤ N
        · apply hmax M N hNM
          refine (dist_triangle (F N) G (F M)).trans_lt ?_
          rw [dist_comm G (F M)]
          linarith [hM N hNM, hM M le_rfl]
        · have hEmpty : blocks N = ∅ := by
            ext x
            constructor
            · intro hx
              obtain ⟨n, h1, h2, -⟩ := hx
              exact (hNM (h1.trans h2)).elim
            · simp
          simp [hEmpty]
      have hAE : ∀ᵐ x ∂μ, ∃ M, ∀ n, M ≤ n →
          dist (F n x) (F M x) < (q : ℝ) := by
        exact ae_iff.mpr hzero
      filter_upwards [hAE] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall fun _ hh => (hq hh).elim
  filter_upwards [ae_all_iff.mpr hgood, hsub] with x hx hqx
  rw [Metric.tendsto_atTop] at hqx ⊢
  intro ε hε
  obtain ⟨q, hq, hqε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 4 by positivity)
  have hq' : 0 < q := by exact_mod_cast hq
  obtain ⟨M, hM⟩ := hx q hq'
  obtain ⟨K, hK⟩ := hqx (ε / 2) (by positivity)
  let k := max M K
  have hkM : M ≤ seq k := (le_max_left M K).trans (hseq.id_le k)
  have hkK : K ≤ k := le_max_right M K
  refine ⟨M, fun n hn => ?_⟩
  have hfirst := hM n hn
  have hsecond := hM (seq k) hkM
  have hthird := hK k hkK
  have htriangle := dist_triangle (F n x) (F M x) (F (seq k) x)
  rw [dist_comm (F M x) (F (seq k) x)] at htriangle
  linarith [dist_triangle (F n x) (F (seq k) x) (G x)]

/-- Uniform finite-block energy control in dimension one. -/
def H1 : Prop :=
  ∀ (d : ℕ), d = 1 → ∀ (Ω : Set (Space d)),
    IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ (basis : NeumannBasis Ω) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ η : ℝ, 0 < η ∧ ∀ (c : ℕ → ℝ) (M N : ℕ), M ≤ N →
        let F k := ∑ j ∈ Finset.range k,
          c j • (basis.weakGradient j).2.1.toLp (basis.gradient j)
        (∑ j ∈ Finset.Ico M N, basis.eigenvalue j * c j ^ 2) < η →
          (volume.restrict Ω)
            {x | ∃ j : ℕ, M ≤ j ∧ j ≤ N ∧ ε ≤ dist (F j x) (F M x)} ≤ δ

/-- Uniform finite-block energy control in dimensions at least two. -/
def H2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (Ω : Set (Space d)),
    IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ (basis : NeumannBasis Ω) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ η : ℝ, 0 < η ∧ ∀ (c : ℕ → ℝ) (M N : ℕ), M ≤ N →
        let F k := ∑ j ∈ Finset.range k,
          c j • (basis.weakGradient j).2.1.toLp (basis.gradient j)
        (∑ j ∈ Finset.Ico M N, basis.eigenvalue j * c j ^ 2) < η →
          (volume.restrict Ω)
            {x | ∃ j : ℕ, M ≤ j ∧ j ≤ N ∧ ε ≤ dist (F j x) (F M x)} ≤ δ

theorem main : H1 → H2 → type_of% @OMA.S_mo_203629.main := by
  intro h1 h2 d hd Ω hopen hconnected hbounded basis u g h
  let c j := ∫ y in Ω, u y * basis.value j y
  let gradientTerm j := c j • (basis.weakGradient j).2.1.toLp (basis.gradient j)
  let F k := ∑ j ∈ Finset.range k, gradientTerm j
  have hnorm : Tendsto F atTop (𝓝 (h.2.1.toLp g)) := by
    have hc (j : ℕ) : ⟪((basis.weakGradient j).1.toLp (basis.value j)), h.1.toLp u⟫_ℝ = c j := by
      rw [real_toLp_inner]
      unfold c
      simp only [mul_comm]
    simpa only [hc] using modal_gradient_limit hopen basis h
  have hmax : ∀ (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ η : ℝ, 0 < η ∧ ∀ M N, M ≤ N → dist (F N) (F M) < η →
        (volume.restrict Ω)
          {x | ∃ j : ℕ, M ≤ j ∧ j ≤ N ∧ ε ≤ dist (F j x) (F M x)} ≤ δ := by
    intro ε hε δ hδ
    obtain ⟨η, hη, hη'⟩ := if hdim : d = 1 then
      h1 d hdim Ω hopen hconnected hbounded basis ε hε δ hδ
      else h2 d (by omega) Ω hopen hconnected hbounded basis ε hε δ hδ
    refine ⟨Real.sqrt η, Real.sqrt_pos.2 hη, fun M N hMN hdist => hη' c M N hMN ?_⟩
    have hEnergy : dist (F N) (F M) ^ 2 =
        ∑ j ∈ Finset.Ico M N, basis.eigenvalue j * c j ^ 2 := by
      rw [dist_eq_norm]
      change ‖(∑ j ∈ Finset.range N, gradientTerm j) - ∑ j ∈ Finset.range M, gradientTerm j‖ ^ 2 = _
      rw [← Finset.sum_Ico_eq_sub _ hMN]
      exact gradMode_sum_inner_self basis (Finset.Ico M N) c
    rw [← hEnergy, ← Real.sq_sqrt hη.le]
    exact (sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg η)).2 hdist
  have hpoint := aeTendsto_of_finiteBlock F (h.2.1.toLp g) hnorm hmax
  have hreprMode (j : ℕ) :
      ∀ᵐ x ∂volume.restrict Ω, gradientTerm j x = c j • basis.gradient j x := by
    filter_upwards [Lp.coeFn_smul (c j) ((basis.weakGradient j).2.1.toLp (basis.gradient j)),
      (basis.weakGradient j).2.1.coeFn_toLp] with x hx hy
    exact hx.trans (congrArg (c j • ·) hy)
  have hrepr : ∀ n, ∀ᵐ x ∂volume.restrict Ω,
      F n x = ∑ j ∈ Finset.range n, c j • basis.gradient j x := by
    intro n
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) gradientTerm, ae_all_iff.mpr hreprMode] with x hx hy
    exact hx.trans (Finset.sum_congr rfl (fun j _ => hy j))
  filter_upwards [hpoint, ae_all_iff.mpr hrepr, h.2.1.coeFn_toLp] with x hx hx' hx''
  rw [hx''] at hx
  exact hx.congr hx'

end OMA.R_mo_203629_R1
