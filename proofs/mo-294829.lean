import OMAStatements.S_mo_294829
/-
Source: https://mathoverflow.net/questions/294829 (Umberto Lupo)
Credit: @asieke

The argument was developed with Claude Opus 5.6 and generalized by Codex to
complex lower-order coefficients. Only the principal coefficients must be real.
Self-contained except for Mathlib; ideas used are standard: the parametrix trick for elliptic
directions (Hormander, ALPDO I, Ch. 8), Young's inequality for commutators of Fourier multipliers with
multiplication operators, and the energy flux identity for strictly hyperbolic operators
(Hormander, ALPDO III, Ch. 23).
-/
open OMA.S_mo_294829 MeasureTheory Set
open scoped ContDiff

namespace WF

/-- Transpose permitting complex lower-order coefficients. -/
noncomputable def transposeC {d : ℕ}
    (a : Fin d → Fin d → Euc d → ℝ) (b : Fin d → Euc d → ℂ) (c : Euc d → ℂ)
    (φ : Euc d → ℂ) (z : Euc d) : ℂ :=
  (∑ i : Fin d, ∑ j : Fin d, pderivC i (pderivC j (fun w => (a i j w : ℂ) * φ w)) z) -
  (∑ i : Fin d, pderivC i (fun w => (b i w : ℂ) * φ w) z) +
  (c z : ℂ) * φ z

def IsSmoothOpC (n : ℕ)
    (a : Fin (n + 1) → Fin (n + 1) → Euc (n + 1) → ℝ)
    (b : Fin (n + 1) → Euc (n + 1) → ℂ) (c : Euc (n + 1) → ℂ) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (a i j) ∧ ∀ z, a i j z = a j i z) ∧
  (∀ i, ContDiff ℝ ∞ (b i)) ∧
  ContDiff ℝ ∞ c

variable {d : ℕ}

/-- bounded family of test functions supported in `K` -/
structure BF {ι : Type*} (K : Set (Euc d)) (Φ : ι → Euc d → ℂ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (Φ i)
  supp : ∀ i, tsupport (Φ i) ⊆ K
  bdd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖iteratedFDeriv ℝ k (Φ i) x‖ ≤ C

/-- family smooth with derivatives bounded on `K` -/
structure BM {ι : Type*} (K : Set (Euc d)) (Φ : ι → Euc d → ℂ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (Φ i)
  bdd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (Φ i) x‖ ≤ C

theorem BF.test {ι : Type*} {K : Set (Euc d)} (hK : IsCompact K) {Φ : ι → Euc d → ℂ}
    (h : BF K Φ) (i : ι) : IsTestFun d (Φ i) :=
  ⟨h.smooth i, hK.of_isClosed_subset (isClosed_tsupport _) (h.supp i)⟩

theorem BM.of_smooth {ι : Type*} {K : Set (Euc d)} (hK : IsCompact K) {f : Euc d → ℂ}
    (hf : ContDiff ℝ ∞ f) : BM K (fun _ : ι => f) := by
  refine ⟨fun _ => hf, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun _ x hx => (hC x hx).trans (le_max_left _ _)⟩

theorem BF.mul {ι : Type*} {K : Set (Euc d)} {Φ Ψ : ι → Euc d → ℂ}
    (h : BF K Φ) (g : BM K Ψ) : BF K (fun i x => Φ i x * Ψ i x) := by
  have hs : ∀ i, tsupport (fun x => Φ i x * Ψ i x) ⊆ K := fun i =>
    (tsupport_mul_subset_left).trans (h.supp i)
  refine ⟨fun i => (h.smooth i).mul (g.smooth i), hs, fun k => ?_⟩
  choose A hA0 hA using h.bdd
  choose B hB0 hB using g.bdd
  refine ⟨∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * A j * B (k-j),
    Finset.sum_nonneg fun j _ => by have := hA0 j; have := hB0 (k-j); positivity, fun i x => ?_⟩
  by_cases hx : x ∈ K
  · refine (norm_iteratedFDeriv_mul_le (h.smooth i) (g.smooth i) x
      (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun j _ => ?_)
    have := hA j i x; have := hB (k-j) i x hx; have := hA0 j
    gcongr
  · have : iteratedFDeriv ℝ k (fun x => Φ i x * Ψ i x) x = 0 := by
      by_contra hne
      exact hx (hs i (support_iteratedFDeriv_subset k hne))
    rw [this, norm_zero]
    exact Finset.sum_nonneg fun j _ => by have := hA0 j; have := hB0 (k-j); positivity

theorem BF.add {ι : Type*} {K : Set (Euc d)} {Φ Ψ : ι → Euc d → ℂ}
    (h : BF K Φ) (g : BF K Ψ) : BF K (fun i x => Φ i x + Ψ i x) := by
  refine ⟨fun i => (h.smooth i).add (g.smooth i), fun i => ?_, fun k => ?_⟩
  · exact (tsupport_add (Φ i) (Ψ i)).trans (union_subset (h.supp i) (g.supp i))
  · obtain ⟨A, hA0, hA⟩ := h.bdd k
    obtain ⟨B, hB0, hB⟩ := g.bdd k
    refine ⟨A + B, by positivity, fun i x => ?_⟩
    have : iteratedFDeriv ℝ k (fun x => Φ i x + Ψ i x) x
        = iteratedFDeriv ℝ k (Φ i) x + iteratedFDeriv ℝ k (Ψ i) x :=
      iteratedFDeriv_add_apply ((h.smooth i).contDiffAt.of_le (by exact_mod_cast le_top))
        ((g.smooth i).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (hA i x) (hB i x))

theorem BF.pderiv {ι : Type*} {K : Set (Euc d)} {Φ : ι → Euc d → ℂ}
    (h : BF K Φ) (j : Fin d) : BF K (fun i => pderivC j (Φ i)) := by
  have hd : ∀ i, ContDiff ℝ ∞ (fderiv ℝ (Φ i)) := fun i =>
    (h.smooth i).fderiv_right (by simp)
  refine ⟨fun i => (hd i).clm_apply contDiff_const, fun i => ?_, fun k => ?_⟩
  · refine (closure_minimal ?_ (isClosed_tsupport _)).trans (h.supp i)
    intro x hx
    by_contra hx'
    apply hx
    have : fderiv ℝ (Φ i) x = 0 := by
      by_contra hne
      exact hx' (support_fderiv_subset ℝ hne)
    simp [pderivC, this]
  · obtain ⟨A, hA0, hA⟩ := h.bdd (k+1)
    refine ⟨A, hA0, fun i x => ?_⟩
    have := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (f := fderiv ℝ (Φ i))
      (c := (EuclideanSpace.single j (1:ℝ) : Euc d)) (x := x) (n := k) (hd i).contDiffAt
      (by exact_mod_cast le_top)
    refine this.trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    simpa using hA i x

/-- the exponential -/
noncomputable def ch (η y : Euc d) : ℂ := Complex.exp (- Complex.I * (inner ℝ y η : ℂ))

noncomputable def Fd (T : (Euc d → ℂ) → ℂ) (φ : Euc d → ℂ) (η : Euc d) : ℂ :=
  T (fun y => φ y * ch η y)

theorem ch_smooth (η : Euc d) : ContDiff ℝ ∞ (ch η) := by
  unfold ch
  refine Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))
  exact contDiff_id.inner ℝ contDiff_const

theorem ch_norm (η y : Euc d) : ‖ch η y‖ = 1 := by
  unfold ch
  rw [Complex.norm_exp]
  simp

theorem ch_fderiv (η y : Euc d) : HasFDerivAt (ch η)
    ((ch η y * (-Complex.I)) • (Complex.ofRealCLM.comp (innerSL ℝ η))) y := by
  have h1 : HasFDerivAt (fun y : Euc d => (inner ℝ y η : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ η)) y := by
    have := (Complex.ofRealCLM.comp (innerSL ℝ η)).hasFDerivAt (x := y)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp [real_inner_comm]
  have h2 := (h1.const_mul (-Complex.I)).cexp
  unfold ch
  rw [smul_smul] at h2
  exact h2

theorem ch_bound (η : Euc d) (k : ℕ) (x : Euc d) :
    ‖iteratedFDeriv ℝ k (ch η) x‖ ≤ ‖η‖ ^ k := by
  induction k with
  | zero => simp [ch_norm]
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    have hfd : fderiv ℝ (ch η) = (ContinuousLinearMap.smulRightL ℝ (Euc d) ℂ (innerSL ℝ η)) ∘
        (fun y => ch η y * (-Complex.I)) := by
      funext y
      rw [(ch_fderiv η y).fderiv]
      ext v
      simp
      ring
    rw [hfd, ContinuousLinearMap.iteratedFDeriv_comp_left _
      ((ch_smooth η).mul contDiff_const).contDiffAt (by exact_mod_cast le_top)]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    have h1 : ‖(ContinuousLinearMap.smulRightL ℝ (Euc d) ℂ (innerSL ℝ η))‖ ≤ ‖η‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      simp [ContinuousLinearMap.norm_smulRight_apply]
    have h2 : ‖iteratedFDeriv ℝ k (fun y => ch η y * (-Complex.I)) x‖ ≤ ‖η‖ ^ k := by
      have : (fun y => ch η y * (-Complex.I)) = (-Complex.I) • (ch η) := by
        funext y; simp [mul_comm]
      rw [this, iteratedFDeriv_const_smul_apply ((ch_smooth η).contDiffAt.of_le
        (by exact_mod_cast le_top)), norm_smul]
      simpa using ih
    rw [pow_succ']
    exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

/-- polynomial bound, uniform on bounded families -/
theorem BF.poly {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T) {K : Set (Euc d)} (hK : IsCompact K) :
    ∃ m : ℕ, ∀ {ι : Type} {Φ : ι → Euc d → ℂ}, BF K Φ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i η, ‖Fd T (Φ i) η‖ ≤ C * (1 + ‖η‖) ^ m := by
  obtain ⟨m, C, hC0, hC⟩ := hT.2.2 K hK
  refine ⟨m, fun {ι Φ} h => ?_⟩
  choose A hA0 hA using h.bdd
  refine ⟨C * ∑ k ∈ Finset.range (m+1), ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * A j,
    mul_nonneg hC0 (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => by
      have := hA0 j; positivity), fun i η => ?_⟩
  have hs : tsupport (fun y => Φ i y * ch η y) ⊆ K := (tsupport_mul_subset_left).trans (h.supp i)
  refine (hC _ ⟨(h.smooth i).mul (ch_smooth η), hK.of_isClosed_subset (isClosed_tsupport _) hs⟩
    hs).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  refine ciSup_le fun x => ?_
  refine (norm_iteratedFDeriv_mul_le (h.smooth i) (ch_smooth η) x
      (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have h1 := hA j i x
  have h2 := ch_bound η (k-j) x
  have h3 : ‖η‖ ^ (k-j) ≤ (1 + ‖η‖) ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg η]) _).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg η]) (by simp at hk; omega))
  have := hA0 j
  gcongr
  exact h2.trans h3


theorem pd_ch {f : Euc d → ℂ} (hf : ContDiff ℝ ∞ f) (η : Euc d) (i : Fin d) :
    pderivC i (fun y => f y * ch η y)
      = fun y => (pderivC i f y - Complex.I * (η i : ℂ) * f y) * ch η y := by
  funext y
  unfold pderivC
  have h1 := (hf.differentiable (by simp) y).hasFDerivAt
  have h2 := (h1.mul (ch_fderiv η y)).fderiv
  change fderiv ℝ (fun y => f y * ch η y) y = _ at h2
  rw [h2]
  simp [EuclideanSpace.inner_single_right]
  ring

theorem pderivC_smooth {f : Euc d → ℂ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (pderivC i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem pd2_ch {f : Euc d → ℂ} (hf : ContDiff ℝ ∞ f) (η : Euc d) (i j : Fin d) (y : Euc d) :
    pderivC i (pderivC j (fun y => f y * ch η y)) y
      = (pderivC i (pderivC j f) y - Complex.I * η i * pderivC j f y
          - Complex.I * η j * pderivC i f y - η i * η j * f y) * ch η y := by
  have h1 := pderivC_smooth hf j
  have h2 : ContDiff ℝ ∞ (fun y => Complex.I * (η j : ℂ) * f y) := contDiff_const.mul hf
  rw [pd_ch hf, pd_ch (h1.sub h2)]
  have : pderivC i (fun y => pderivC j f y - Complex.I * (η j : ℂ) * f y) y
      = pderivC i (pderivC j f) y - Complex.I * η j * pderivC i f y := by
    have e1 := (h1.differentiable (by simp) y).hasFDerivAt
    have e2 := ((hf.differentiable (by simp) y).hasFDerivAt).const_mul (Complex.I * (η j : ℂ))
    have := (e1.sub e2).fderiv
    unfold pderivC at this ⊢
    erw [this]
    simp
  simp only [this]
  linear_combination ((η i * η j * f y * ch η y : ℂ)) * Complex.I_sq

/-- lower order terms -/
noncomputable def L0 (a : Fin d → Fin d → Euc d → ℝ) (b : Fin d → Euc d → ℂ) (c : Euc d → ℂ)
    (φ : Euc d → ℂ) (y : Euc d) : ℂ :=
  (∑ i, ∑ j, pderivC i (pderivC j (fun w => (a i j w : ℂ) * φ w)) y)
    - (∑ i, pderivC i (fun w => (b i w : ℂ) * φ w) y) + (c y : ℂ) * φ y

noncomputable def L1 (a : Fin d → Fin d → Euc d → ℝ) (b : Fin d → Euc d → ℂ)
    (φ : Euc d → ℂ) (k : Fin d) (y : Euc d) : ℂ :=
  (∑ i, (-2 * Complex.I) * pderivC i (fun w => (a i k w : ℂ) * φ w) y)
    + Complex.I * ((b k y : ℂ) * φ y)

theorem ofReal_smooth {f : Euc d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => (f y : ℂ)) := Complex.ofRealCLM.contDiff.comp hf

theorem ft_ch {a : Fin d → Fin d → Euc d → ℝ} {b : Fin d → Euc d → ℂ} {c : Euc d → ℂ}
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hs : ∀ i j z, a i j z = a j i z)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) {φ : Euc d → ℂ} (hφ : ContDiff ℝ ∞ φ) (η y : Euc d) :
    transposeC a b c (fun y => φ y * ch η y) y
      = (L0 a b c φ y + (∑ k, (η k : ℂ) * L1 a b φ k y)
          - ∑ i, ∑ j, (η i : ℂ) * η j * ((a i j y : ℂ) * φ y)) * ch η y := by
  unfold transposeC L0 L1
  have e1 : ∀ i j, pderivC i (pderivC j (fun w => (a i j w : ℂ) * (φ w * ch η w))) y = _ :=
    fun i j => by
      have := pd2_ch ((ofReal_smooth (ha i j)).mul hφ) η i j y
      simp only [mul_assoc] at this ⊢
      exact this
  have e2 : ∀ i, pderivC i (fun w => (b i w : ℂ) * (φ w * ch η w)) y = _ := fun i => by
      have := congrFun (pd_ch ((hb i).mul hφ) η i) y
      simp only [mul_assoc] at this ⊢
      exact this
  have hsym : ∑ i, ∑ j, (η i : ℂ) * pderivC j (fun w => (a i j w : ℂ) * φ w) y
      = ∑ i, ∑ j, (η j : ℂ) * pderivC i (fun w => (a i j w : ℂ) * φ w) y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : a j i = a i j := funext fun z => hs j i z
    rw [this]
  have hsym2 : ∑ i, ∑ j, (η j : ℂ) * pderivC i (fun w => (a i j w : ℂ) * φ w) y
      = ∑ k, (η k : ℂ) * ∑ i, pderivC i (fun w => (a i k w : ℂ) * φ w) y := by
    rw [Finset.sum_comm]
    simp [Finset.mul_sum]
  simp only [e1, e2]
  simp only [← Finset.sum_mul, Finset.sum_sub_distrib]
  have f1 : ∑ i, ∑ j, Complex.I * (η i : ℂ) * pderivC j (fun w => (a i j w : ℂ) * φ w) y
      = Complex.I * ∑ i, ∑ j, (η i : ℂ) * pderivC j (fun w => (a i j w : ℂ) * φ w) y := by
    simp [Finset.mul_sum, mul_assoc]
  have f2 : ∑ i, ∑ j, Complex.I * (η j : ℂ) * pderivC i (fun w => (a i j w : ℂ) * φ w) y
      = Complex.I * ∑ i, ∑ j, (η j : ℂ) * pderivC i (fun w => (a i j w : ℂ) * φ w) y := by
    simp [Finset.mul_sum, mul_assoc]
  have f3 : ∑ i, Complex.I * (η i : ℂ) * ((b i y : ℂ) * φ y)
      = Complex.I * ∑ i, (η i : ℂ) * ((b i y : ℂ) * φ y) := by
    simp [Finset.mul_sum, mul_assoc]
  have f4 : ∑ k, (η k : ℂ) * (∑ i, (-2 * Complex.I) * pderivC i (fun w => (a i k w : ℂ) * φ w) y
      + Complex.I * ((b k y : ℂ) * φ y))
      = (-2 * Complex.I) * (∑ k, (η k : ℂ) * ∑ i, pderivC i (fun w => (a i k w : ℂ) * φ w) y)
        + Complex.I * ∑ i, (η i : ℂ) * ((b i y : ℂ) * φ y) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun k _ => by ring
  simp only [mul_assoc] at f1 f2 f3 f4 hsym hsym2 ⊢
  rw [f1, f2, f3, f4, hsym, hsym2]
  ring

theorem BF.sum {ι κ : Type*} {K : Set (Euc d)} (s : Finset κ) {Φ : κ → ι → Euc d → ℂ}
    (h : ∀ k, BF K (Φ k)) : BF K (fun i x => ∑ k ∈ s, Φ k i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => by simpa using contDiff_const, fun i => by simp [tsupport], fun k => ⟨0, le_rfl, fun i x => ?_⟩⟩
    simp only [Finset.sum_empty]
    rw [iteratedFDeriv_fun_zero]; simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem BM.const {ι : Type*} {K : Set (Euc d)} {z : ι → ℂ} {C : ℝ} (hz : ∀ i, ‖z i‖ ≤ C) :
    BM K (fun i _ => z i) := by
  refine ⟨fun i => contDiff_const, fun k => ⟨max C 0, le_max_right _ _, fun i x _ => ?_⟩⟩
  rcases k with _ | k
  · simpa using Or.inl (hz i)
  · rw [iteratedFDeriv_const_of_ne (by simp)]; simp

theorem BM.mul {ι : Type*} {K : Set (Euc d)} {Φ Ψ : ι → Euc d → ℂ}
    (h : BM K Φ) (g : BM K Ψ) : BM K (fun i x => Φ i x * Ψ i x) := by
  refine ⟨fun i => (h.smooth i).mul (g.smooth i), fun k => ?_⟩
  choose A hA0 hA using h.bdd
  choose B hB0 hB using g.bdd
  refine ⟨∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * A j * B (k-j),
    Finset.sum_nonneg fun j _ => by have := hA0 j; have := hB0 (k-j); positivity, fun i x hx => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (h.smooth i) (g.smooth i) x
      (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun j _ => ?_)
  have := hA j i x hx; have := hB (k-j) i x hx; have := hA0 j
  gcongr

theorem BM.sum {ι κ : Type*} {K : Set (Euc d)} (s : Finset κ) {Φ : κ → ι → Euc d → ℂ}
    (h : ∀ k, BM K (Φ k)) : BM K (fun i x => ∑ k ∈ s, Φ k i x) := by
  refine ⟨fun i => ContDiff.sum fun k _ => (h k).smooth i, fun n => ?_⟩
  choose A hA0 hA using fun k => (h k).bdd n
  refine ⟨∑ k ∈ s, A k, Finset.sum_nonneg fun k _ => hA0 k, fun i x hx => ?_⟩
  have : iteratedFDeriv ℝ n (fun x => ∑ k ∈ s, Φ k i x) x
      = ∑ k ∈ s, iteratedFDeriv ℝ n (Φ k i) x := by
    have := iteratedFDeriv_sum (𝕜 := ℝ) (i := n) (u := s) (f := fun k => Φ k i)
      (fun k _ => ((h k).smooth i).of_le (by exact_mod_cast le_top))
    rw [this, Finset.sum_apply]
  rw [this]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hA k i x hx)

theorem BM.inv {ι : Type*} {K : Set (Euc d)} {Ψ : ι → Euc d → ℂ}
    (g : BM K Ψ) (h0 : ∀ i x, Ψ i x ≠ 0) {c : ℝ} (hc : 0 < c) (hl : ∀ i, ∀ x ∈ K, c ≤ ‖Ψ i x‖) :
    BM K (fun i x => (Ψ i x)⁻¹) := by
  refine ⟨fun i => (g.smooth i).inv (h0 i), fun k => ?_⟩
  choose B hB0 hB using g.bdd
  let t : Set ℂ := {0}ᶜ
  have ht : IsOpen t := isOpen_compl_singleton
  have hinv : ContDiffOn ℝ ∞ (fun z : ℂ => z⁻¹) t := fun z hz =>
    (contDiffAt_inv ℝ hz).contDiffWithinAt
  let S : Set ℂ := Metric.closedBall 0 (B 0) ∩ {z | c ≤ ‖z‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hSt : S ⊆ t := fun z hz h => by
    have h2 : c ≤ ‖z‖ := hz.2
    rw [h, norm_zero] at h2; linarith
  have hex : ∀ j : ℕ, ∃ C, ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j (fun z : ℂ => z⁻¹) t z‖ ≤ C :=
    fun j => hS.exists_bound_of_continuousOn
      ((hinv.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) ht.uniqueDiffOn).mono hSt)
  choose C hC using hex
  set C' := ∑ j ∈ Finset.range (k+1), |C j|
  set D := 1 + ∑ j ∈ Finset.range (k+1), B j
  have hD : 1 ≤ D := by have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (k+1)) => hB0 j; linarith
  refine ⟨k.factorial * C' * D ^ k, by positivity, fun i x hx => ?_⟩
  have hxS : Ψ i x ∈ S := by
    refine ⟨?_, hl i x hx⟩
    simpa using hB 0 i x hx
  have := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := fun z : ℂ => z⁻¹) (f := Ψ i) (n := k)
    (s := univ) (t := t) (x := x) hinv (g.smooth i).contDiffOn
    (by exact_mod_cast le_top) ht.uniqueDiffOn uniqueDiffOn_univ (fun y _ => h0 i y) (mem_univ x)
    (C := C') (D := D) (fun j hj => (hC j _ hxS).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (by simp; omega))))
    (fun j h1 hj => by
      rw [iteratedFDerivWithin_univ]
      refine (hB j i x hx).trans (le_trans ?_ (le_self_pow₀ hD (by omega)))
      have := Finset.single_le_sum (f := B) (fun j _ => hB0 j) (show j ∈ Finset.range (k+1) by simp; omega)
      linarith)
  rw [iteratedFDerivWithin_univ] at this
  exact this

/-! ### linearity -/
theorem test_ch {φ : Euc d → ℂ} (h : IsTestFun d φ) (η : Euc d) :
    IsTestFun d (fun y => φ y * ch η y) := ⟨h.1.mul (ch_smooth η), h.2.mul_right⟩

theorem test_mul {φ g : Euc d → ℂ} (h : IsTestFun d φ) (hg : ContDiff ℝ ∞ g) :
    IsTestFun d (fun y => g y * φ y) := ⟨hg.mul h.1, h.2.mul_left⟩

theorem test_add {φ g : Euc d → ℂ} (h : IsTestFun d φ) (hg : IsTestFun d g) :
    IsTestFun d (fun y => φ y + g y) := ⟨h.1.add hg.1, h.2.add hg.2⟩

theorem test_zero : IsTestFun d (fun _ : Euc d => (0:ℂ)) :=
  ⟨contDiff_const, by simp [HasCompactSupport, tsupport]⟩

theorem test_sum {κ : Type*} (s : Finset κ) {Φ : κ → Euc d → ℂ} (h : ∀ k, IsTestFun d (Φ k)) :
    IsTestFun d (fun y => ∑ k ∈ s, Φ k y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using test_zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact test_add (h a) ih

theorem T_sum {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T) {κ : Type*} (s : Finset κ)
    {Φ : κ → Euc d → ℂ} (h : ∀ k, IsTestFun d (Φ k)) :
    T (fun y => ∑ k ∈ s, Φ k y) = ∑ k ∈ s, T (Φ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := hT.2.1 0 _ test_zero
    simpa using this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hT.1 _ _ (h a) (test_sum s h), ih]

theorem Fd_add {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T) {φ ψ : Euc d → ℂ}
    (h : IsTestFun d φ) (g : IsTestFun d ψ) (η : Euc d) :
    Fd T (fun y => φ y + ψ y) η = Fd T φ η + Fd T ψ η := by
  unfold Fd
  rw [← hT.1 _ _ (test_ch h η) (test_ch g η)]
  simp only [add_mul]

theorem Fd_smul {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T) {φ : Euc d → ℂ}
    (h : IsTestFun d φ) (z : ℂ) (η : Euc d) :
    Fd T (fun y => z * φ y) η = z * Fd T φ η := by
  unfold Fd
  rw [← hT.2.1 _ _ (test_ch h η)]
  simp only [mul_assoc]

theorem Fd_sum {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T) {κ : Type*} (s : Finset κ)
    {Φ : κ → Euc d → ℂ} (h : ∀ k, IsTestFun d (Φ k)) (η : Euc d) :
    Fd T (fun y => ∑ k ∈ s, Φ k y) η = ∑ k ∈ s, Fd T (Φ k) η := by
  unfold Fd
  rw [← T_sum hT s fun k => test_ch (h k) η]
  simp only [Finset.sum_mul]

theorem BF.of_test {ι : Type*} {φ : Euc d → ℂ} (h : IsTestFun d φ) {K : Set (Euc d)}
    (hK : tsupport φ ⊆ K) : BF K (fun _ : ι => φ) := ⟨fun _ => h.1, fun _ => hK, fun k => by
    obtain ⟨C, hC⟩ := (h.2.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
      (h.1.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top))
    exact ⟨max C 0, le_max_right _ _, fun _ x => (hC x).trans (le_max_left _ _)⟩⟩

theorem BF.congr {ι : Type*} {K : Set (Euc d)} {Φ Ψ : ι → Euc d → ℂ}
    (h : BF K Φ) (e : ∀ i x, Ψ i x = Φ i x) : BF K Ψ := by
  have : Ψ = Φ := funext fun i => funext fun x => e i x
  rw [this]; exact h

section PDE
variable {a : Fin d → Fin d → Euc d → ℝ} {b : Fin d → Euc d → ℂ} {c : Euc d → ℂ}

theorem BF.L0 (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hc : ContDiff ℝ ∞ c) {ι : Type*} {K : Set (Euc d)} (hK : IsCompact K) {Φ : ι → Euc d → ℂ}
    (h : BF K Φ) : BF K (fun i => L0 a b c (Φ i)) := by
  have h1 : ∀ i j, BF K (fun l w => (a i j w : ℂ) * Φ l w) := fun i j =>
    (h.mul (BM.of_smooth hK (ofReal_smooth (ha i j)))).congr fun _ _ => mul_comm _ _
  have h2 : ∀ i, BF K (fun l w => (b i w : ℂ) * Φ l w) := fun i =>
    (h.mul (BM.of_smooth hK (hb i))).congr fun _ _ => mul_comm _ _
  have h3 : BF K (fun l w => (c w : ℂ) * Φ l w) :=
    (h.mul (BM.of_smooth hK hc)).congr fun _ _ => mul_comm _ _
  have s1 := BF.sum Finset.univ fun i => BF.sum Finset.univ fun j => ((h1 i j).pderiv j).pderiv i
  have s2 := (BF.sum Finset.univ fun i => (h2 i).pderiv i).mul
    (BM.const (z := fun _ => (-1:ℂ)) (C := 1) (by simp))
  exact ((s1.add s2).add h3).congr fun l x => by simp only [WF.L0]; ring

theorem BF.L1 (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    {ι : Type*} {K : Set (Euc d)} (hK : IsCompact K) {Φ : ι → Euc d → ℂ}
    (h : BF K Φ) (k : Fin d) : BF K (fun i => L1 a b (Φ i) k) := by
  have h1 : ∀ i j, BF K (fun l w => (a i j w : ℂ) * Φ l w) := fun i j =>
    (h.mul (BM.of_smooth hK (ofReal_smooth (ha i j)))).congr fun _ _ => mul_comm _ _
  have h2 : ∀ i, BF K (fun l w => (b i w : ℂ) * Φ l w) := fun i =>
    (h.mul (BM.of_smooth hK (hb i))).congr fun _ _ => mul_comm _ _
  have s1 := (BF.sum Finset.univ fun i => (h1 i k).pderiv i).mul
    (BM.const (z := fun _ => (-2 * Complex.I:ℂ)) (C := ‖(-2 * Complex.I:ℂ)‖) (fun _ => le_rfl))
  have s2 := (h2 k).mul
    (BM.const (z := fun _ => (Complex.I:ℂ)) (C := 1) (by simp))
  exact (s1.add s2).congr fun l x => by
    simp only [WF.L1, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

theorem pde_id {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hs : ∀ i j z, a i j z = a j i z)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hc : ContDiff ℝ ∞ c) {K : Set (Euc d)} (hK : IsCompact K)
    (hP : ∀ ψ, IsTestFun d ψ → tsupport ψ ⊆ K → T (transposeC a b c ψ) = 0)
    {φ : Euc d → ℂ} (hφ : IsTestFun d φ) (hφK : tsupport φ ⊆ K) (η : Euc d) :
    ∑ i, ∑ j, (η i : ℂ) * η j * Fd T (fun y => (a i j y : ℂ) * φ y) η
      = Fd T (L0 a b c φ) η + ∑ k, (η k : ℂ) * Fd T (L1 a b φ k) η := by
  have t0 : IsTestFun d (L0 a b c φ) :=
    ((BF.of_test (ι := Unit) hφ hφK).L0 ha hb hc hK).test hK ()
  have t1 : ∀ k, IsTestFun d (L1 a b φ k) := fun k =>
    ((BF.of_test (ι := Unit) hφ hφK).L1 ha hb hK k).test hK ()
  have t2 : ∀ i j, IsTestFun d (fun y => (a i j y : ℂ) * φ y) := fun i j =>
    test_mul hφ (ofReal_smooth (ha i j))
  have key := hP _ (test_ch hφ η) ((tsupport_mul_subset_left).trans hφK)
  have e : transposeC a b c (fun y => φ y * ch η y) = fun y =>
      ((L0 a b c φ y + ∑ k, (η k : ℂ) * L1 a b φ k y)
          + (-1) * ∑ i, ∑ j, (η i : ℂ) * η j * ((a i j y : ℂ) * φ y)) * ch η y := by
    funext y; rw [ft_ch ha hs hb hφ.1]; ring
  rw [e] at key
  have m := fun (z : ℂ) {f : Euc d → ℂ} (h : IsTestFun d f) =>
    test_mul h (contDiff_const (c := z) (𝕜 := ℝ) (n := ∞))
  have q1 := test_sum Finset.univ fun k => m (η k : ℂ) (t1 k)
  have q2 := fun i => test_sum Finset.univ fun j => m ((η i : ℂ) * η j) (t2 i j)
  have q3 := test_sum Finset.univ q2
  change Fd T (fun y => (L0 a b c φ y + ∑ k, (η k : ℂ) * L1 a b φ k y)
          + (-1) * ∑ i, ∑ j, (η i : ℂ) * η j * ((a i j y : ℂ) * φ y)) η = 0 at key
  rw [Fd_add hT (test_add t0 q1) (m (-1) q3), Fd_add hT t0 q1, Fd_smul hT q3, Fd_sum hT _ q2,
    Fd_sum hT _ (fun k => m (η k : ℂ) (t1 k))] at key
  have r1 : ∀ i, Fd T (fun y => ∑ j, (η i : ℂ) * η j * ((a i j y : ℂ) * φ y)) η
      = ∑ j, (η i : ℂ) * η j * Fd T (fun y => (a i j y : ℂ) * φ y) η := fun i => by
    rw [Fd_sum hT _ (fun j => m ((η i : ℂ) * η j) (t2 i j))]
    exact Finset.sum_congr rfl fun j _ => Fd_smul hT (t2 i j) _ _
  have r2 : ∀ k, Fd T (fun y => (η k : ℂ) * L1 a b φ k y) η = (η k : ℂ) * Fd T (L1 a b φ k) η :=
    fun k => Fd_smul hT (t1 k) _ _
  simp only [r1, r2] at key
  linear_combination -key

/-- rapid decay in elliptic directions, uniformly on bounded families -/
theorem elliptic {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hs : ∀ i j z, a i j z = a j i z)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hc : ContDiff ℝ ∞ c) {K : Set (Euc d)} (hK : IsCompact K)
    (hP : ∀ ψ, IsTestFun d ψ → tsupport ψ ⊆ K → T (transposeC a b c ψ) = 0)
    {Ω : Set (Euc d)} (hΩ : ∀ θ ∈ Ω, ‖θ‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hl : ∀ θ ∈ Ω, ∀ y, ε ≤ |principalSym a y θ|) :
    ∃ m : ℕ, ∀ N : ℕ, ∀ {ι : Type} {Φ : ι → Euc d → ℂ}, BF K Φ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ θ ∈ Ω, ∀ r : ℝ, 1 ≤ r →
        ‖Fd T (Φ i) (r • θ)‖ * r ^ N ≤ C * r ^ m := by
  obtain ⟨m, hm⟩ := BF.poly hT hK
  refine ⟨m, fun N => ?_⟩
  induction N with
  | zero =>
    intro ι Φ h
    obtain ⟨C, hC0, hC⟩ := hm h
    refine ⟨C * 2 ^ m, by positivity, fun i θ hθ r hr => ?_⟩
    have := hC i (r • θ)
    rw [norm_smul, hΩ θ hθ, mul_one, Real.norm_of_nonneg (by linarith)] at this
    rw [pow_zero, mul_one, mul_assoc, ← mul_pow]
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  | succ N ih =>
    intro ι Φ h
    let p : ι × Ω → Euc d → ℂ := fun q y => ((principalSym a y q.2 : ℝ) : ℂ)
    have hθ1 : ∀ (q : ι × Ω) (i : Fin d), ‖((q.2 : Euc d) i : ℂ)‖ ≤ 1 := fun q i => by
      have := PiLp.norm_apply_le (q.2 : Euc d) i
      rw [hΩ _ q.2.2] at this
      simpa using this
    have hp : BM K p := by
      have := BM.sum (ι := ι × Ω) (K := K) Finset.univ fun i : Fin d =>
        BM.sum Finset.univ fun j : Fin d =>
          ((BM.of_smooth (ι := ι × Ω) hK (ofReal_smooth (ha i j))).mul
            (BM.const (z := fun q : ι × Ω => ((q.2 : Euc d) i : ℂ)) (C := 1) (fun q => hθ1 q i))).mul
            (BM.const (z := fun q : ι × Ω => ((q.2 : Euc d) j : ℂ)) (C := 1) (fun q => hθ1 q j))
      convert this using 3 with q y
      change ((principalSym a y q.2 : ℝ) : ℂ) = _
      simp [principalSym]
    have hpn : ∀ q y, ε ≤ ‖p q y‖ := fun q y => by simpa [p] using hl q.2 q.2.2 y
    have hp0 : ∀ q y, p q y ≠ 0 := fun q y h0 => by
      have := hpn q y; rw [h0, norm_zero] at this; linarith
    have hΦ' : BF K (fun q : ι × Ω => Φ q.1) := ⟨fun q => h.smooth _, fun q => h.supp _,
      fun k => (h.bdd k).imp fun C hC => ⟨hC.1, fun q x => hC.2 q.1 x⟩⟩
    have hΨ := hΦ'.mul (hp.inv hp0 hε fun q y _ => hpn q y)
    obtain ⟨C0, hC00, hC0⟩ := ih (hΨ.L0 ha hb hc hK)
    choose C1 hC10 hC1 using fun k => ih (hΨ.L1 ha hb hK k)
    refine ⟨C0 + ∑ k, C1 k, add_nonneg hC00 (Finset.sum_nonneg fun k _ => hC10 k),
      fun i θ hθ r hr => ?_⟩
    have hid := pde_id hT ha hs hb hc hK hP (hΨ.test hK (i, ⟨θ, hθ⟩)) (hΨ.supp (i, ⟨θ, hθ⟩)) (r • θ)
    have t2 : ∀ i' j, IsTestFun d (fun y => (a i' j y : ℂ) * (Φ i y * (p (i, ⟨θ, hθ⟩) y)⁻¹)) :=
      fun i' j => test_mul (hΨ.test hK (i, ⟨θ, hθ⟩)) (ofReal_smooth (ha i' j))
    have mz := fun (z : ℂ) {f : Euc d → ℂ} (h : IsTestFun d f) =>
      test_mul h (contDiff_const (c := z) (𝕜 := ℝ) (n := ∞))
    have hL : ∑ i', ∑ j, (((r • θ) i' : ℝ) : ℂ) * ((r • θ) j : ℝ) *
        Fd T (fun y => (a i' j y : ℂ) * (Φ i y * (p (i, ⟨θ, hθ⟩) y)⁻¹)) (r • θ)
        = (r:ℂ) ^ 2 * Fd T (Φ i) (r • θ) := by
      rw [← Fd_smul hT (h.test hK i)]
      have r1 : ∀ i', ∑ j, (((r • θ) i' : ℝ) : ℂ) * ((r • θ) j : ℝ) *
        Fd T (fun y => (a i' j y : ℂ) * (Φ i y * (p (i, ⟨θ, hθ⟩) y)⁻¹)) (r • θ)
        = Fd T (fun y => ∑ j, (((r • θ) i' : ℝ) : ℂ) * ((r • θ) j : ℝ) *
          ((a i' j y : ℂ) * (Φ i y * (p (i, ⟨θ, hθ⟩) y)⁻¹))) (r • θ) := fun i' => by
        rw [Fd_sum hT _ (fun j => mz _ (t2 i' j))]
        exact Finset.sum_congr rfl fun j _ => (Fd_smul hT (t2 i' j) _ _).symm
      simp only [r1]
      rw [← Fd_sum hT _ (fun i' => test_sum _ (fun j => mz _ (t2 i' j)))]
      congr 1
      funext y
      have h1 : (p (i, ⟨θ, hθ⟩) y) * (p (i, ⟨θ, hθ⟩) y)⁻¹ = 1 := mul_inv_cancel₀ (hp0 _ y)
      have h2 : ∑ i', ∑ j, (((r • θ) i' : ℝ) : ℂ) * ((r • θ) j : ℝ) *
        ((a i' j y : ℂ) * (Φ i y * (p (i, ⟨θ, hθ⟩) y)⁻¹))
          = (r:ℂ)^2 * (∑ i', ∑ j, (a i' j y : ℂ) * θ i' * θ j) * (Φ i y * (p (i, ⟨θ, hθ⟩) y)⁻¹) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        simp; ring
      have h3 : (∑ i', ∑ j, (a i' j y : ℂ) * θ i' * θ j) = p (i, ⟨θ, hθ⟩) y := by
        simp [p, principalSym]
      rw [h2, h3]
      linear_combination (r:ℂ)^2 * Φ i y * h1
    rw [hL] at hid
    have hr0 : (0:ℝ) < r := by linarith
    have hn : r ^ 2 * ‖Fd T (Φ i) (r • θ)‖ ≤ ‖Fd T (WF.L0 a b c fun y => Φ i y * (p (i, ⟨θ, hθ⟩) y)⁻¹) (r • θ)‖
        + ∑ k, r * ‖Fd T (WF.L1 a b (fun y => Φ i y * (p (i, ⟨θ, hθ⟩) y)⁻¹) k) (r • θ)‖ := by
      have : r ^ 2 * ‖Fd T (Φ i) (r • θ)‖ = ‖(r:ℂ)^2 * Fd T (Φ i) (r • θ)‖ := by
        simp
      rw [this, hid]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ => ?_)))
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := hθ1 (i, ⟨θ, hθ⟩) k
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le] at this ⊢
      nlinarith
    have a0 := hC0 (i, ⟨θ, hθ⟩) θ hθ r hr
    have a1 := fun k => hC1 k (i, ⟨θ, hθ⟩) θ hθ r hr
    have hrN : 0 < r ^ N := by positivity
    have fin : r * (‖Fd T (Φ i) (r • θ)‖ * r ^ (N+1)) ≤ r * ((C0 + ∑ k, C1 k) * r ^ m) := by
      calc r * (‖Fd T (Φ i) (r • θ)‖ * r ^ (N+1)) = (r ^ 2 * ‖Fd T (Φ i) (r • θ)‖) * r ^ N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hn hrN.le
        _ = ‖Fd T (WF.L0 a b c fun y => Φ i y * (p (i, ⟨θ, hθ⟩) y)⁻¹) (r • θ)‖ * r ^ N
          + ∑ k, r * (‖Fd T (WF.L1 a b (fun y => Φ i y * (p (i, ⟨θ, hθ⟩) y)⁻¹) k) (r • θ)‖ * r ^ N) := by
            rw [add_mul, Finset.sum_mul]; simp only [mul_assoc]
        _ ≤ C0 * r ^ m + ∑ k, r * (C1 k * r ^ m) :=
            add_le_add a0 (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (a1 k) hr0.le)
        _ ≤ r * (C0 * r ^ m) + ∑ k, r * (C1 k * r ^ m) := by
            have : 0 ≤ C0 * r ^ m := by positivity
            nlinarith
        _ = _ := by rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    exact le_of_mul_le_mul_left fin hr0
end PDE

/-! ### representation of `T` by a functional on jets, and the convolution identity -/

abbrev JetC (K : Set (Euc d)) (k : ℕ) : Type :=
  C(K, ContinuousMultilinearMap ℝ (fun _ : Fin k => Euc d) ℂ)

def JetSp (K : Set (Euc d)) (m : ℕ) : Type := (k : Fin (m+1)) → JetC K k

noncomputable instance (K : Set (Euc d)) (m : ℕ) [CompactSpace K] : NormedAddCommGroup (JetSp K m) :=
  inferInstanceAs (NormedAddCommGroup ((k : Fin (m+1)) → JetC K k))
noncomputable instance (K : Set (Euc d)) (m : ℕ) [CompactSpace K] : NormedSpace ℂ (JetSp K m) :=
  inferInstanceAs (NormedSpace ℂ ((k : Fin (m+1)) → JetC K k))
noncomputable instance (K : Set (Euc d)) (m : ℕ) [CompactSpace K] : CompleteSpace (JetSp K m) :=
  inferInstanceAs (CompleteSpace ((k : Fin (m+1)) → JetC K k))

noncomputable def jev (K : Set (Euc d)) (m : ℕ) [CompactSpace K] (k : Fin (m+1)) :
    JetSp K m →L[ℂ] JetC K k :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun k : Fin (m+1) => JetC K k) k)

theorem JetSp.norm_le {K : Set (Euc d)} {m : ℕ} [CompactSpace K] {b : JetSp K m} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ k x, ‖b k x‖ ≤ r) : ‖b‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg (ι := Fin (m+1)) (G := fun k => JetC K k) hr).2 fun k =>
    (ContinuousMap.norm_le _ hr).2 fun x => h k x

theorem JetSp.le_norm {K : Set (Euc d)} {m : ℕ} [CompactSpace K] (b : JetSp K m) (k : Fin (m+1))
    (x : K) : ‖b k x‖ ≤ ‖b‖ :=
  ((b k).norm_coe_le_norm x).trans (norm_le_pi_norm (ι := Fin (m+1)) (G := fun k => JetC K k) b k)

theorem JetSp.cont {K : Set (Euc d)} {m : ℕ} [CompactSpace K] {X : Type*} [TopologicalSpace X]
    {f : X → JetSp K m} (h : ∀ k, Continuous (fun x => f x k)) : Continuous f :=
  continuous_pi (A := fun k : Fin (m+1) => JetC K k) h

/-- jet of a smooth function on `K` (zero for nonsmooth functions) -/
noncomputable def jet (K : Set (Euc d)) (m : ℕ) (f : Euc d → ℂ) (hf : ContDiff ℝ ∞ f) :
    JetSp K m := fun k =>
  ⟨fun x => iteratedFDeriv ℝ k f x,
    (hf.continuous_iteratedFDeriv (m := (k:ℕ)) (by exact_mod_cast le_top)).comp continuous_subtype_val⟩

theorem exists_rep {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T) {K : Set (Euc d)} (hK : IsCompact K) :
    have := isCompact_iff_compactSpace.1 hK
    ∃ (m : ℕ) (Λ : JetSp K m →L[ℂ] ℂ), ∀ f (hf : ContDiff ℝ ∞ f), tsupport f ⊆ K →
      T f = Λ (jet K m f hf) := by
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨m, C, hC0, hC⟩ := hT.2.2 K hK
  have test : ∀ {f : Euc d → ℂ}, ContDiff ℝ ∞ f → tsupport f ⊆ K → IsTestFun d f :=
    fun hf hs => ⟨hf, hK.of_isClosed_subset (isClosed_tsupport _) hs⟩
  have bd : ∀ f (hf : ContDiff ℝ ∞ f), tsupport f ⊆ K →
      ‖T f‖ ≤ (C * (m+1)) * ‖jet K m f hf‖ := by
    intro f hf hs
    refine (hC f (test hf hs) hs).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have : ∀ k ∈ Finset.range (m+1), (⨆ x, ‖iteratedFDeriv ℝ k f x‖) ≤ ‖jet K m f hf‖ := by
      intro k hk
      refine ciSup_le fun x => ?_
      by_cases hx : x ∈ K
      · have h1 := (jet K m f hf ⟨k, by simpa using hk⟩).norm_coe_le_norm ⟨x, hx⟩
        exact h1.trans (norm_le_pi_norm (jet K m f hf) _)
      · have : iteratedFDeriv ℝ k f x = 0 := by
          by_contra hne
          exact hx (hs (support_iteratedFDeriv_subset k hne))
        rw [this, norm_zero]; exact norm_nonneg _
    refine (Finset.sum_le_sum this).trans ?_
    simp
  let V : Submodule ℂ (JetSp K m) :=
    { carrier := {b | ∃ f, ∃ hf : ContDiff ℝ ∞ f, tsupport f ⊆ K ∧ jet K m f hf = b}
      add_mem' := by
        rintro _ _ ⟨f, hf, hs, rfl⟩ ⟨g, hg, hs', rfl⟩
        refine ⟨fun x => f x + g x, hf.add hg, (tsupport_add f g).trans (union_subset hs hs'), ?_⟩
        funext k; ext1 x
        exact iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
          (hg.contDiffAt.of_le (by exact_mod_cast le_top))
      zero_mem' := by
        refine ⟨fun _ => 0, contDiff_const, by simp [tsupport], ?_⟩
        funext k; ext1 x
        change iteratedFDeriv ℝ k (fun _ => (0:ℂ)) (x : Euc d) = 0
        rw [iteratedFDeriv_fun_zero]; rfl
      smul_mem' := by
        rintro z _ ⟨f, hf, hs, rfl⟩
        refine ⟨fun x => z * f x, contDiff_const.mul hf, (tsupport_mul_subset_right).trans hs, ?_⟩
        funext k; ext1 x
        change iteratedFDeriv ℝ k (z • f) (x : Euc d) = z • iteratedFDeriv ℝ k f (x : Euc d)
        exact iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top)) }
  choose F hF hFs hFe using fun b : V => b.2
  have uniq : ∀ (b : V) f (hf : ContDiff ℝ ∞ f), tsupport f ⊆ K → jet K m f hf = b → T (F b) = T f := by
    intro b f hf hs he
    have hg : ContDiff ℝ ∞ (fun x => F b x + (-1) * f x) := (hF b).add (contDiff_const.mul hf)
    have hs1 : tsupport (fun x => (-1) * f x) ⊆ K := (tsupport_mul_subset_right).trans hs
    have hgs : tsupport (fun x => F b x + (-1) * f x) ⊆ K :=
      (tsupport_add (F b) _).trans (union_subset (hFs b) hs1)
    have h0 : jet K m _ hg = 0 := by
      funext k; ext1 x
      have e1 : iteratedFDeriv ℝ k (fun x => F b x + (-1) * f x) (x : Euc d)
          = iteratedFDeriv ℝ k (F b) (x : Euc d) + (-1 : ℂ) • iteratedFDeriv ℝ k f (x : Euc d) := by
        rw [← iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))]
        exact iteratedFDeriv_add_apply ((hF b).contDiffAt.of_le (by exact_mod_cast le_top))
          ((contDiff_const.mul hf).contDiffAt.of_le (by exact_mod_cast le_top))
      have e2 : iteratedFDeriv ℝ k (F b) (x : Euc d) = iteratedFDeriv ℝ k f (x : Euc d) := by
        have := (hFe b).trans he.symm
        exact congrArg (fun q : JetSp K m => q k x) this
      change iteratedFDeriv ℝ k (fun x => F b x + (-1) * f x) (x : Euc d) = 0
      rw [e1, e2]; simp
    have h1 := bd _ hg hgs
    have h1' : ‖jet K m _ hg‖ = 0 := by rw [h0]; exact (norm_zero : ‖(0 : JetSp K m)‖ = 0)
    rw [h1', mul_zero] at h1
    have h2 := norm_le_zero_iff.1 h1
    rw [hT.1 _ _ (test (hF b) (hFs b)) (test (contDiff_const.mul hf) hs1),
      hT.2.1 _ _ (test hf hs)] at h2
    linear_combination h2
  let ℓ : V →ₗ[ℂ] ℂ :=
    { toFun := fun b => T (F b)
      map_add' := fun b b' => by
        rw [← hT.1 _ _ (test (hF b) (hFs b)) (test (hF b') (hFs b'))]
        refine uniq _ _ ((hF b).add (hF b')) ((tsupport_add _ _).trans (union_subset (hFs b) (hFs b'))) ?_
        rw [Submodule.coe_add, ← hFe b, ← hFe b']
        funext k; ext1 x
        exact iteratedFDeriv_add_apply ((hF b).contDiffAt.of_le (by exact_mod_cast le_top))
          ((hF b').contDiffAt.of_le (by exact_mod_cast le_top))
      map_smul' := fun z b => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← hT.2.1 _ _ (test (hF b) (hFs b))]
        refine uniq _ _ (contDiff_const.mul (hF b)) ((tsupport_mul_subset_right).trans (hFs b)) ?_
        rw [Submodule.coe_smul, ← hFe b]
        funext k; ext1 x
        change iteratedFDeriv ℝ k (z • F b) (x : Euc d) = z • iteratedFDeriv ℝ k (F b) (x : Euc d)
        exact iteratedFDeriv_const_smul_apply ((hF b).contDiffAt.of_le (by exact_mod_cast le_top)) }
  let L : StrongDual ℂ V := ℓ.mkContinuous (C * (m+1)) fun b => by
    change ‖T (F b)‖ ≤ C * (m+1) * ‖(b : JetSp K m)‖
    have := bd _ (hF b) (hFs b)
    rw [hFe b] at this
    exact this
  obtain ⟨Λ, hΛ, -⟩ := exists_extension_norm_eq V L
  refine ⟨m, Λ, fun f hf hs => ?_⟩
  have := hΛ ⟨jet K m f hf, f, hf, hs, rfl⟩
  rw [this]
  exact (uniq _ f hf hs rfl).symm

theorem ch_joint : ContDiff ℝ ∞ (fun q : Euc d × Euc d => ch q.1 q.2) := by
  unfold ch
  refine Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))
  exact contDiff_snd.inner ℝ contDiff_fst

theorem jet_joint {Φ : Euc d × Euc d → ℂ} (h : ContDiff ℝ ∞ Φ) (k : ℕ) :
    Continuous (fun q : Euc d × Euc d => iteratedFDeriv ℝ k (fun y => Φ (q.1, y)) q.2) := by
  have e : ∀ q : Euc d × Euc d, iteratedFDeriv ℝ k (fun y => Φ (q.1, y)) q.2
      = (iteratedFDeriv ℝ k Φ q).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ (Euc d) (Euc d)) := by
    intro q
    have h1 : (fun y => Φ (q.1, y))
        = (fun z => Φ ((q.1, 0) + z)) ∘ (ContinuousLinearMap.inr ℝ (Euc d) (Euc d)) := by
      funext y; simp
    have h2 : ContDiff ℝ ∞ (fun z => Φ ((q.1, (0 : Euc d)) + z)) := h.comp (contDiff_const.add contDiff_id)
    rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ h2 _ (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_left]
    simp
  simp only [e]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℂ)
    (fun _ : Fin k => ContinuousLinearMap.inr ℝ (Euc d) (Euc d))).continuous.comp
      (h.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top))

theorem jet_cont {K : Set (Euc d)} (hK : IsCompact K) (m : ℕ) {φ : Euc d → ℂ}
    (hφ : ContDiff ℝ ∞ φ) [CompactSpace K] :
    Continuous (fun v : Euc d => jet K m (fun y => φ y * ch v y) (hφ.mul (ch_smooth v))) := by
  refine JetSp.cont fun k => ?_
  have hΦ : ContDiff ℝ ∞ (fun q : Euc d × Euc d => φ q.2 * ch q.1 q.2) :=
    (hφ.comp contDiff_snd).mul ch_joint
  have hj := jet_joint hΦ k
  have hinc : Continuous (fun q : Euc d × K => ((q.1, (q.2 : Euc d)) : Euc d × Euc d)) := by fun_prop
  have hG := hj.comp hinc
  let G : C(Euc d × K, ContinuousMultilinearMap ℝ (fun _ : Fin (k:ℕ) => Euc d) ℂ) := ⟨_, hG⟩
  have h := G.curry.continuous
  exact h

theorem Fd_cont {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T) {φ : Euc d → ℂ} (hφ : IsTestFun d φ) :
    Continuous (Fd T φ) := by
  haveI := isCompact_iff_compactSpace.1 hφ.2.isCompact
  obtain ⟨m, Λ, hΛ⟩ := exists_rep hT hφ.2.isCompact
  have : Fd T φ = fun v => Λ (jet (tsupport φ) m (fun y => φ y * ch v y) (hφ.1.mul (ch_smooth v))) := by
    funext v
    exact hΛ _ _ tsupport_mul_subset_left
  rw [this]
  exact Λ.continuous.comp (jet_cont hφ.2.isCompact m hφ.1)

theorem int_fd {F : Euc d × Euc d → ℂ} (hF : ContDiff ℝ ∞ F) {B : ℕ → Euc d → ℝ}
    (hB : ∀ k, Integrable (B k))
    (hb : ∀ k v x, ‖iteratedFDeriv ℝ k (fun y => F (v, y)) x‖ ≤ B k v) :
    Differentiable ℝ (fun y => ∫ v, F (v, y)) ∧ ∀ u : Euc d, ∃ F' : Euc d × Euc d → ℂ,
      ContDiff ℝ ∞ F' ∧ (∀ v, (fun y => F' (v, y)) = fun y => fderiv ℝ (fun y => F (v, y)) y u) ∧
      (∀ y, fderiv ℝ (fun y => ∫ v, F (v, y)) y u = ∫ v, F' (v, y)) ∧
      (∀ k v x, ‖iteratedFDeriv ℝ k (fun y => F' (v, y)) x‖ ≤ ‖u‖ * B (k+1) v) := by
  have hsl : ∀ v, ContDiff ℝ ∞ (fun y => F (v, y)) := fun v => hF.comp (contDiff_prodMk_right v)
  have hfd : ∀ v y, fderiv ℝ (fun y => F (v, y)) y
      = (fderiv ℝ F (v, y)).comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc d)) := fun v y =>
    (((hF.differentiable (by simp)) (v, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right v y)).fderiv
  have hFc : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hsf : ∀ v, ContDiff ℝ ∞ (fderiv ℝ (fun y => F (v, y))) := fun v =>
    (hsl v).fderiv_right (by simp)
  have hb1 : ∀ v y, ‖fderiv ℝ (fun y => F (v, y)) y‖ ≤ B 1 v := fun v y => by
    have := hb 1 v y
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  have hcfd : ∀ y, Continuous (fun v => fderiv ℝ (fun y => F (v, y)) y) := fun y => by
    simp only [hfd]
    exact (hFc.continuous.comp (by fun_prop)).clm_comp continuous_const
  have hd : ∀ y, HasFDerivAt (fun y => ∫ v, F (v, y))
      (∫ v, fderiv ℝ (fun y => F (v, y)) y) y := fun y =>
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (𝕜 := ℝ)
      (F := fun y v => F (v, y)) (F' := fun y v => fderiv ℝ (fun y => F (v, y)) y) (x₀ := y)
      (bound := B 1) (s := univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun x => (hF.continuous.comp (by fun_prop)).aestronglyMeasurable)
      ((hB 0).mono' (hF.continuous.comp (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by simpa using hb 0 v y))
      (hcfd y).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v x _ => hb1 v x) (hB 1)
      (Filter.Eventually.of_forall fun v x _ => ((hsl v).differentiable (by simp) x).hasFDerivAt)
  refine ⟨fun y => (hd y).differentiableAt, fun u => ?_⟩
  have hF'e : ∀ v, (fun y => fderiv ℝ F (v, y) (0, u)) = fun y => fderiv ℝ (fun y => F (v, y)) y u :=
    fun v => by funext y; rw [hfd]; simp
  refine ⟨fun q => fderiv ℝ F q (0, u), hFc.clm_apply contDiff_const, hF'e, fun y => ?_, fun k v x => ?_⟩
  · rw [(hd y).fderiv, ContinuousLinearMap.integral_apply
        ((hB 1).mono' (hcfd y).aestronglyMeasurable (Filter.Eventually.of_forall fun v => hb1 v y))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => (congrFun (hF'e v) y).symm)
  · rw [hF'e]
    refine (norm_iteratedFDeriv_clm_apply_const (hsf v).contDiffAt (by exact_mod_cast le_top)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hb (k+1) v x) (norm_nonneg _)

theorem int_smooth (N : ℕ) : ∀ {G : Euc d × Euc d → ℂ} (_ : ContDiff ℝ ∞ G) {B : ℕ → Euc d → ℝ}
    (_ : ∀ k, Integrable (B k))
    (_ : ∀ k v x, ‖iteratedFDeriv ℝ k (fun y => G (v, y)) x‖ ≤ B k v),
    ContDiff ℝ N (fun y => ∫ v, G (v, y)) := by
  induction N with
  | zero =>
    intro G hG B hB hb
    exact contDiff_zero.2 (int_fd hG hB hb).1.continuous
  | succ N ih =>
    intro G hG B hB hb
    obtain ⟨h1, h2⟩ := int_fd hG hB hb
    have := (contDiff_succ_iff_fderiv_apply (𝕜 := ℝ) (n := (N : ℕ∞ω)) (f := fun y => ∫ v, G (v, y))).2
      ⟨h1, fun h => absurd h (by simp), fun u => by
        obtain ⟨F', a1, a2, a3, a4⟩ := h2 u
        simp only [a3]
        exact ih a1 (fun k => (hB (k+1)).const_mul ‖u‖) a4⟩
    exact_mod_cast this

/-- derivatives under the integral sign, all orders -/
theorem iFD_int (k : ℕ) : ∀ {F : Euc d × Euc d → ℂ} (_ : ContDiff ℝ ∞ F) {B : ℕ → Euc d → ℝ}
    (_ : ∀ k, Integrable (B k))
    (_ : ∀ k v x, ‖iteratedFDeriv ℝ k (fun y => F (v, y)) x‖ ≤ B k v) (x : Euc d) (w : Fin k → Euc d),
    iteratedFDeriv ℝ k (fun y => ∫ v, F (v, y)) x w = ∫ v, iteratedFDeriv ℝ k (fun y => F (v, y)) x w := by
  induction k with
  | zero => intro F hF B hB hb x w; simp
  | succ k ih =>
    intro F hF B hB hb x w
    obtain ⟨F', a1, a2, a3, a4⟩ := (int_fd hF hB hb).2 (w (Fin.last k))
    have key := ih a1 (fun q => (hB (q+1)).const_mul ‖w (Fin.last k)‖) a4 x (Fin.init w)
    have step : ∀ {f : Euc d → ℂ}, ContDiff ℝ (k+1 : ℕ) f →
        iteratedFDeriv ℝ (k+1) f x w
          = iteratedFDeriv ℝ k (fun y => fderiv ℝ f y (w (Fin.last k))) x (Fin.init w) := by
      intro f hf
      have hf' : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_clm_apply_const_apply hf' le_rfl]
    rw [step (int_smooth (k+1) hF hB hb)]
    simp only [a3, key]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have hsl : ContDiff ℝ ∞ (fun y => F (v, y)) := hF.comp (contDiff_prodMk_right v)
    simp only
    rw [step (hsl.of_le (by exact_mod_cast le_top)), a2]

set_option maxHeartbeats 1000000 in
/-- convolution identity -/
theorem conv_id {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T) {φ : Euc d → ℂ} (hφ : IsTestFun d φ)
    {g : Euc d → ℂ} (hg : ContDiff ℝ ∞ g) {κ : Euc d → ℂ} (hκs : ContDiff ℝ ∞ κ)
    (hκ : ∀ k : ℕ, Integrable (fun v => (1 + ‖v‖) ^ k * ‖κ v‖))
    (hgκ : ∀ y, g y = ∫ v, κ v * ch (-v) y) (η : Euc d) :
    Integrable (fun v => κ v * Fd T φ (η - v)) ∧
    Fd T (fun y => g y * φ y) η = ∫ v, κ v * Fd T φ (η - v) := by
  have hκc := hκs.continuous
  obtain ⟨K, hK, hKc⟩ : ∃ K, tsupport φ ⊆ K ∧ IsCompact K := ⟨_, le_rfl, hφ.2.isCompact⟩
  haveI := isCompact_iff_compactSpace.1 hKc
  obtain ⟨m, Λ, hΛ⟩ := exists_rep hT hKc
  set j : Euc d → JetSp K m := fun v => jet K m (fun y => φ y * ch v y) (hφ.1.mul (ch_smooth v)) with hj
  have hjc : Continuous j := jet_cont hKc m hφ.1
  obtain ⟨-, -, hbd⟩ := BF.of_test (ι := Unit) hφ hK
  choose A hA0 hA using hbd
  -- derivative bounds
  let D : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * A i
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun i _ => by have := hA0 i; positivity
  have hD : ∀ k (w x : Euc d), ‖iteratedFDeriv ℝ k (fun y => φ y * ch w y) x‖ ≤ D k * (1 + ‖w‖) ^ k := by
    intro k w x
    refine (norm_iteratedFDeriv_mul_le hφ.1 (ch_smooth w) x (by exact_mod_cast le_top)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := hA i () x
    have h2 := ch_bound w (k-i) x
    have h3 : ‖w‖ ^ (k-i) ≤ (1 + ‖w‖) ^ k :=
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg w]) _).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg w]) (by omega))
    have := hA0 i
    gcongr
    exact h2.trans h3
  have hw : ∀ (k : ℕ) (v : Euc d), (1 + ‖η - v‖) ^ k ≤ (1 + ‖η‖) ^ k * (1 + ‖v‖) ^ k := by
    intro k v
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith [norm_sub_le η v, norm_nonneg η, norm_nonneg v]
  have hjn : ∀ v, ‖j (η - v)‖ ≤ (∑ k ∈ Finset.range (m+1), D k) * ((1 + ‖η‖) ^ m * (1 + ‖v‖) ^ m) := by
    intro v
    have hS : 0 ≤ ∑ k ∈ Finset.range (m+1), D k := Finset.sum_nonneg fun k _ => hD0 k
    refine JetSp.norm_le (by positivity) fun k x => ?_
    have hkm : (k:ℕ) ≤ m := Nat.lt_succ_iff.1 k.2
    refine (hD k (η - v) x).trans ?_
    refine mul_le_mul (Finset.single_le_sum (f := D) (fun k _ => hD0 k) (Finset.mem_range.2 k.2)) ?_ (by positivity) hS
    refine (pow_le_pow_right₀ (by linarith [norm_nonneg (η - v)]) hkm).trans (hw m v)
  have hint : Integrable (fun v => κ v • j (η - v)) := by
    refine ((hκ m).const_mul ((∑ k ∈ Finset.range (m+1), D k) * (1 + ‖η‖) ^ m)).mono'
      (hκc.smul (hjc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_smul]
    calc _ ≤ ‖κ v‖ * _ := mul_le_mul_of_nonneg_left (hjn v) (norm_nonneg _)
      _ = _ := by ring
  have hFd : ∀ w, Fd T φ w = Λ (j w) := fun w => hΛ _ _ (tsupport_mul_subset_left.trans hK)
  have e1 : ∀ v, κ v * Fd T φ (η - v) = Λ (κ v • j (η - v)) := fun v => by rw [hFd]; simp
  simp only [e1]
  refine ⟨Λ.integrable_comp hint, ?_⟩
  rw [Λ.integral_comp_comm hint]
  have hsm : ContDiff ℝ ∞ (fun y => g y * φ y * ch η y) := (hg.mul hφ.1).mul (ch_smooth η)
  have h2 : Fd T (fun y => g y * φ y) η = Λ (jet K m _ hsm) :=
    hΛ _ _ (((tsupport_mul_subset_left).trans tsupport_mul_subset_right).trans hK)
  rw [h2]
  congr 1
  funext k; ext1 x
  let ev : JetSp K m →L[ℂ] ContinuousMultilinearMap ℝ (fun _ : Fin (k:ℕ) => Euc d) ℂ :=
    (ContinuousMap.evalCLM ℂ x).comp (jev K m k)
  have h3 : (∫ v, κ v • j (η - v)) k x = ev (∫ v, κ v • j (η - v)) := rfl
  rw [h3, ← ev.integral_comp_comm hint]
  have h4 : (fun y => g y * φ y * ch η y) = fun y => ∫ v, κ v * (φ y * ch (η - v) y) := by
    funext y
    rw [hgκ, mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have : ch (η - v) y = ch (-v) y * ch η y := by
      unfold ch
      rw [← Complex.exp_add]
      congr 1
      simp [inner_sub_right, inner_neg_right]; ring
    simp only [this]; ring
  change iteratedFDeriv ℝ k (fun y => g y * φ y * ch η y) (x : Euc d) = _
  rw [h4]
  have e5 : ∀ (k : ℕ) (v x : Euc d), iteratedFDeriv ℝ k (fun y => κ v * (φ y * ch (η - v) y)) x
      = κ v • iteratedFDeriv ℝ k (fun y => φ y * ch (η - v) y) x := fun k v x => by
    change iteratedFDeriv ℝ k (κ v • fun y => φ y * ch (η - v) y) x = _
    exact iteratedFDeriv_const_smul_apply ((hφ.1.mul (ch_smooth _)).contDiffAt.of_le (by exact_mod_cast le_top))
  have hFs : ContDiff ℝ ∞ (fun q : Euc d × Euc d => κ q.1 * (φ q.2 * ch (η - q.1) q.2)) :=
    (hκs.comp contDiff_fst).mul ((hφ.1.comp contDiff_snd).mul
      (ch_joint.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)))
  have hbb : ∀ k v x, ‖iteratedFDeriv ℝ k (fun y => κ v * (φ y * ch (η - v) y)) x‖
      ≤ (D k * (1 + ‖η‖) ^ k) * ((1 + ‖v‖) ^ k * ‖κ v‖) := fun k v x => by
    rw [e5, norm_smul]
    calc _ ≤ ‖κ v‖ * (D k * ((1 + ‖η‖) ^ k * (1 + ‖v‖) ^ k)) :=
          mul_le_mul_of_nonneg_left ((hD k _ x).trans (mul_le_mul_of_nonneg_left (hw k v) (hD0 k)))
            (norm_nonneg _)
      _ = _ := by ring
  ext w
  have h5 := iFD_int k hFs (B := fun k v => (D k * (1 + ‖η‖) ^ k) * ((1 + ‖v‖) ^ k * ‖κ v‖))
    (fun k => (hκ k).const_mul _) hbb x w
  rw [h5, ContinuousMultilinearMap.integral_apply (ev.integrable_comp hint)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  exact congrArg (fun q => q w) (e5 k v x)

/-! ### energy flux estimate -/

noncomputable def pd {d : ℕ} (i : Fin d) (f : Euc d → ℝ) (z : Euc d) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

theorem div_box {n : ℕ} {V : Fin (n+1) → Euc (n+1) → ℝ} (hV : ∀ i, ContDiff ℝ 1 (V i))
    (hc : ∀ i, HasCompactSupport (V i)) :
    ∫ x : Euc n, V 0 (joinST 0 x) ≤ ∫ z, |∑ i, pd i (V i) z| := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ i, ∀ z, V i z ≠ 0 → ‖z‖ < R := by
    choose r hr using fun i => (hc i).isCompact.isBounded.subset_ball_lt 0 (0 : Euc (n+1))
    refine ⟨1 + ∑ i, r i, by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hr i).1.le
      linarith, fun i z hz => ?_⟩
    have h1 := (hr i).2 (subset_tsupport _ hz)
    have h2 := Finset.single_le_sum (f := r) (fun i _ => (hr i).1.le) (Finset.mem_univ i)
    simp at h1; linarith
  have hz : ∀ i (z : Euc (n+1)) j, R ≤ |z j| → V i z = 0 := fun i z j hj => by
    by_contra h
    have h1 := hR i z h
    have h2 := PiLp.norm_apply_le z j
    rw [Real.norm_eq_abs] at h2; linarith
  let e := (EuclideanSpace.equiv (Fin (n+1)) ℝ).symm
  have he : ∀ y j, (e y) j = y j := fun y j => rfl
  let a : Fin (n+1) → ℝ := fun _ => -R
  let b : Fin (n+1) → ℝ := Fin.cons 0 (fun _ => R)
  have hab : a ≤ b := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [a, b, hR0.le]
    · simp [a, b]; linarith
  have hpdc : ∀ i, Continuous (fun z => pd i (V i) z) := fun i =>
    ((hV i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (E := ℝ) a b hab
    (fun i y => V i (e y)) (fun i y => (fderiv ℝ (V i) (e y)).comp (e : (Fin (n+1) → ℝ) →L[ℝ] Euc (n+1)))
    ∅ countable_empty (fun i => ((hV i).continuous.comp e.continuous).continuousOn)
    (fun x _ i => (((hV i).differentiable (by simp) (e x)).hasFDerivAt).comp x e.hasFDerivAt)
    (by
      refine (Continuous.integrableOn_Icc ?_)
      refine continuous_finsetSum _ fun i _ => ?_
      exact (((hV i).continuous_fderiv (by simp)).comp e.continuous).clm_apply continuous_const)
  have hes : ∀ i : Fin (n+1), e (Pi.single i 1) = EuclideanSpace.single i 1 := fun i => rfl
  have hL : ∀ y, (∑ i, ((fderiv ℝ (V i) (e y)).comp (e : (Fin (n+1) → ℝ) →L[ℝ] Euc (n+1))) (Pi.single i 1))
      = ∑ i, pd i (V i) (e y) := fun y => rfl
  simp only [hL] at hdiv
  rw [Fin.sum_univ_succ] at hdiv
  have hzero : ∀ (i : Fin (n+1)) (s : ℝ) (y : Fin n → ℝ), R ≤ |s| → V i (e (i.insertNth s y)) = 0 :=
    fun i s y hs => hz i _ i (by rw [he]; simpa using hs)
  have hb0 : ∀ y : Fin n → ℝ, V 0 (e (Fin.insertNth 0 (a 0) y)) = 0 := fun y =>
    hzero 0 _ y (by simp [a, abs_of_pos hR0])
  have hs1 : ∀ (i : Fin n) (y : Fin n → ℝ), V i.succ (e (Fin.insertNth i.succ (a i.succ) y)) = 0 := fun i y =>
    hzero _ _ y (by simp [a, abs_of_pos hR0])
  have hs2 : ∀ (i : Fin n) (y : Fin n → ℝ), V i.succ (e (Fin.insertNth i.succ (b i.succ) y)) = 0 := fun i y =>
    hzero _ _ y (by simp [b, abs_of_pos hR0])
  simp only [hb0, hs1, hs2, integral_zero, sub_zero, Finset.sum_const_zero, add_zero] at hdiv
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  have hmp' := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1))).symm
  have hface : ∫ x : Euc n, V 0 (joinST 0 x)
      = ∫ x in Icc (a ∘ Fin.succAbove 0) (b ∘ Fin.succAbove 0), V 0 (e (Fin.insertNth 0 (b 0) x)) := by
    rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      congr 1
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [he, b, joinST]
      · simp [he, b, joinST]
    · intro x hx
      by_contra hne
      apply hx
      have key : ∀ j : Fin n, |x j| < R := fun j => by
        by_contra hj
        exact hne (hz 0 _ j.succ (by rw [he]; simpa using hj))
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have := abs_lt.1 (key j); simp [a]; linarith
      · have := abs_lt.1 (key j); simp [b]; linarith
  rw [hface, ← hdiv]
  have hcont : Continuous (fun z => ∑ i, pd i (V i) z) := continuous_finsetSum _ fun i _ => hpdc i
  have hcs : HasCompactSupport (fun z => |∑ i, pd i (V i) z|) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc (n+1)) R) ?_
    intro z hz'
    by_contra hzR
    apply hz'
    have : ∀ i, pd i (V i) z = 0 := fun i => by
      have h0 : fderiv ℝ (V i) z = 0 := by
        by_contra hne
        have h1 := support_fderiv_subset ℝ hne
        have h2 : tsupport (V i) ⊆ Metric.closedBall 0 R := closure_minimal (fun y hy => by
          have := hR i y hy; simp; linarith) Metric.isClosed_closedBall
        exact hzR (h2 h1)
      simp [pd, h0]
    simp [this]
  have hint : Integrable (fun z => |∑ i, pd i (V i) z|) :=
    hcont.abs.integrable_of_hasCompactSupport hcs
  have hint' : Integrable (fun y => |∑ i, pd i (V i) (e y)|) := by
    have := hmp'.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := fun z => |∑ i, pd i (V i) z|)
    exact this.2 hint
  calc _ ≤ ∫ y in Icc a b, |∑ i, pd i (V i) (e y)| :=
        (le_abs_self _).trans (abs_integral_le_integral_abs)
    _ ≤ ∫ y, |∑ i, pd i (V i) (e y)| :=
        setIntegral_le_integral hint' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    _ = _ := hmp'.integral_comp (MeasurableEquiv.measurableEmbedding _) (fun z => |∑ i, pd i (V i) z|)

/-- algebra of the flux divergence -/
theorem flux_alg {N : ℕ} (o : Fin N) (A : Fin N → Fin N → ℝ) (hA : ∀ i j, A i j = A j i)
    (h : Fin N → Fin N → ℝ) (hh : ∀ i j, h i j = h j i) (A' : Fin N → Fin N → Fin N → ℝ)
    (p t' : Fin N → ℝ) (t M : ℝ) (hM : 0 ≤ M) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (bA : ∀ i j, |A i j| ≤ M) (bA' : ∀ i j k, |A' i j k| ≤ M) (bt : ∀ i, |t' i| ≤ M) :
    |∑ i, (t' i * (2 * (∑ j, A i j * p j) * (∑ k, A o k * p k) - A o i * ∑ j, ∑ k, A j k * p j * p k)
      + t * (2 * (∑ j, (A' i i j * p j + A i j * h i j)) * (∑ k, A o k * p k)
        + 2 * (∑ j, A i j * p j) * (∑ k, (A' i o k * p k + A o k * h i k))
        - (A' i o i * (∑ j, ∑ k, A j k * p j * p k)
          + A o i * ∑ j, ∑ k, ((A' i j k * p j + A j k * h i j) * p k + A j k * p j * h i k))))|
    ≤ (∑ i, ∑ j, A i j * h i j) ^ 2 + (M ^ 2 + 6 * N * M ^ 2 + 3 * N * M ^ 3) * (∑ i, |p i|) ^ 2 := by
  set g := ∑ i, |p i| with hg
  have g0 : 0 ≤ g := Finset.sum_nonneg fun i _ => abs_nonneg _
  have lin : ∀ q : Fin N → ℝ, (∀ i, |q i| ≤ M) → |∑ j, q j * p j| ≤ M * g := fun q hq => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hg, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hq j) (abs_nonneg _)
  have quad : ∀ q : Fin N → Fin N → ℝ, (∀ i j, |q i j| ≤ M) → |∑ j, ∑ k, q j k * p j * p k| ≤ M * g ^ 2 :=
    fun q hq => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : M * g ^ 2 = ∑ j, |p j| * (M * g) := by rw [← Finset.sum_mul, ← hg]; ring
      rw [this]
      refine Finset.sum_le_sum fun j _ => ?_
      have e : ∑ k, q j k * p j * p k = p j * ∑ k, q j k * p k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, abs_mul]
      exact mul_le_mul_of_nonneg_left (lin _ (hq j)) (abs_nonneg _)
  set X := ∑ k, A o k * p k with hX
  set S := ∑ j, ∑ k, A j k * p j * p k with hS
  have bX : |X| ≤ M * g := lin _ (bA o)
  have bS : |S| ≤ M * g ^ 2 := quad _ bA
  -- principal cancellation
  have canc : ∑ i, (2 * (∑ j, A i j * p j) * (∑ k, A o k * h i k)
      - A o i * ∑ j, ∑ k, (A j k * h i j * p k + A j k * p j * h i k)) = 0 := by
    have e1 : ∑ i, (∑ j, A i j * p j) * (∑ k, A o k * h i k)
        = ∑ i, ∑ j, ∑ k, A o i * A j k * p j * h i k := by
      have : ∀ i, (∑ j, A i j * p j) * (∑ k, A o k * h i k)
          = ∑ k, ∑ j, A o k * A j i * p j * h k i := fun i => by
        rw [Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hA i j, hh i k]; ring
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    have e2 : ∑ i, A o i * ∑ j, ∑ k, A j k * h i j * p k
        = ∑ i, ∑ j, ∑ k, A o i * A j k * p j * h i k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hA k j]; ring
    have e3 : ∑ i, A o i * ∑ j, ∑ k, A j k * p j * h i k
        = ∑ i, ∑ j, ∑ k, A o i * A j k * p j * h i k := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have e4 : ∀ i, (2 * (∑ j, A i j * p j) * (∑ k, A o k * h i k)
        - A o i * ∑ j, ∑ k, (A j k * h i j * p k + A j k * p j * h i k))
        = 2 * ((∑ j, A i j * p j) * (∑ k, A o k * h i k))
          - A o i * (∑ j, ∑ k, A j k * h i j * p k) - A o i * (∑ j, ∑ k, A j k * p j * h i k) := fun i => by
      simp only [Finset.sum_add_distrib]; ring
    simp only [e4]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2, e3]; ring
  have split : ∀ i, (t' i * (2 * (∑ j, A i j * p j) * X - A o i * S)
      + t * (2 * (∑ j, (A' i i j * p j + A i j * h i j)) * X
        + 2 * (∑ j, A i j * p j) * (∑ k, (A' i o k * p k + A o k * h i k))
        - (A' i o i * S
          + A o i * ∑ j, ∑ k, ((A' i j k * p j + A j k * h i j) * p k + A j k * p j * h i k))))
      = (t' i * (2 * (∑ j, A i j * p j) * X - A o i * S)
        + t * (2 * (∑ j, A' i i j * p j) * X + 2 * (∑ j, A i j * p j) * (∑ k, A' i o k * p k)
          - A' i o i * S - A o i * ∑ j, ∑ k, A' i j k * p j * p k))
        + (t * (2 * X) * (∑ j, A i j * h i j)
        + t * (2 * (∑ j, A i j * p j) * (∑ k, A o k * h i k)
          - A o i * ∑ j, ∑ k, (A j k * h i j * p k + A j k * p j * h i k))) := fun i => by
    have : ∑ j, ∑ k, ((A' i j k * p j + A j k * h i j) * p k + A j k * p j * h i k)
        = ∑ j, ∑ k, A' i j k * p j * p k + ∑ j, ∑ k, (A j k * h i j * p k + A j k * p j * h i k) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  simp only [split]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib (g := fun i => t * (2 * (∑ j, A i j * p j) * (∑ k, A o k * h i k)
          - A o i * ∑ j, ∑ k, (A j k * h i j * p k + A j k * p j * h i k))), ← Finset.mul_sum, ← Finset.mul_sum, canc]
  set Lw := ∑ i, ∑ j, A i j * h i j with hLw
  have b1 : |t * (2 * X) * Lw + t * 0| ≤ Lw ^ 2 + M ^ 2 * g ^ 2 := by
    have h1 : |t * (2 * X) * Lw + t * 0| = t * (2 * |X| * |Lw|) := by
      rw [mul_zero, add_zero, abs_mul, abs_mul, abs_mul, abs_of_nonneg ht]; norm_num; ring
    rw [h1]
    have h2 : t * (2 * |X| * |Lw|) ≤ 2 * |X| * |Lw| := mul_le_of_le_one_left (by positivity) ht1
    have h3 : |X| ^ 2 ≤ (M * g) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) bX 2
    nlinarith [sq_nonneg (|X| - |Lw|), sq_abs Lw]
  have b2 : |∑ i, (t' i * (2 * (∑ j, A i j * p j) * X - A o i * S)
        + t * (2 * (∑ j, A' i i j * p j) * X + 2 * (∑ j, A i j * p j) * (∑ k, A' i o k * p k)
          - A' i o i * S - A o i * ∑ j, ∑ k, A' i j k * p j * p k))|
      ≤ N * ((6 * M ^ 2 + 3 * M ^ 3) * g ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin N)), _ ≤ (6 * M ^ 2 + 3 * M ^ 3) * g ^ 2 := fun i _ => by
      have mm : ∀ {x y a b : ℝ}, |x| ≤ a → |y| ≤ b → |x * y| ≤ a * b := fun {x y a b} hx hy => by
        rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
      have c1 := mm (lin _ (bA i)) bX
      have c2 := mm (bA o i) bS
      have c3 := mm (lin _ (bA' i i)) bX
      have c4 := mm (lin _ (bA i)) (lin _ (bA' i o))
      have c5 := mm (bA' i o i) bS
      have c6 := mm (bA o i) (quad _ (bA' i))
      have d1 : |2 * (∑ j, A i j * p j) * X - A o i * S| ≤ 3 * M ^ 2 * g ^ 2 := by
        rw [abs_le] at c1 c2 ⊢; constructor <;> nlinarith
      have d2 := mm (bt i) d1
      have d3 : |2 * (∑ j, A' i i j * p j) * X + 2 * (∑ j, A i j * p j) * (∑ k, A' i o k * p k)
          - A' i o i * S - A o i * ∑ j, ∑ k, A' i j k * p j * p k| ≤ 6 * M ^ 2 * g ^ 2 := by
        rw [abs_le] at c3 c4 c5 c6 ⊢; constructor <;> nlinarith
      have d4 := mm (show |t| ≤ 1 by rw [abs_of_nonneg ht]; exact ht1) d3
      refine (abs_add_le _ _).trans ((add_le_add d2 d4).trans (le_of_eq (by ring)))
    refine (Finset.sum_le_sum this).trans ?_
    simp
  refine (abs_add_le _ _).trans ((add_le_add b2 b1).trans (le_of_eq (by ring)))

theorem norm_joinST {n : ℕ} (t : ℝ) (x : Euc n) : ‖joinST t x‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [joinST]

theorem joinST_cont {n : ℕ} : Continuous (fun q : ℝ × Euc n => joinST q.1 q.2) := by
  unfold joinST
  refine (EuclideanSpace.equiv (Fin (n+1)) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using continuous_fst
  · simp only [Fin.cons_succ]
    exact ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_snd |> continuous_pi_iff.1) j

theorem pd_line {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d) (z : Euc d) :
    HasDerivAt (fun s : ℝ => f (z + s • EuclideanSpace.single i 1)) (pd i f z) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => z + s • (EuclideanSpace.single i (1:ℝ) : Euc d))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single i (1:ℝ) : Euc d)).const_add z
  have h2 : HasFDerivAt f (fderiv ℝ f z) (z + (0:ℝ) • (EuclideanSpace.single i (1:ℝ) : Euc d)) := by
    simpa using (hf.differentiable (by simp) z).hasFDerivAt
  exact h2.comp_hasDerivAt (0:ℝ) h1

theorem pd_eq {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 1 f) {i : Fin d} {z : Euc d} {v : ℝ}
    (h : HasDerivAt (fun s : ℝ => f (z + s • EuclideanSpace.single i 1)) v 0) : pd i f z = v :=
  (pd_line hf i z).unique h

theorem pd_smooth {d : ℕ} {f : Euc d → ℝ} {m k : ℕ∞ω} (hf : ContDiff ℝ k f) (hk : m + 1 ≤ k) (i : Fin d) :
    ContDiff ℝ m (pd i f) := (hf.fderiv_right hk).clm_apply contDiff_const

theorem pd_symm {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin d) (z : Euc d) :
    pd i (pd j f) z = pd j (pd i f) z := by
  have hd : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have e : ∀ i j, pd i (pd j f) z = fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    unfold pd
    rw [fderiv_clm_apply (hd z) (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem cutoff (d : ℕ) : ∃ (θ : ℕ → Euc d → ℝ) (M : ℝ), 0 ≤ M ∧ (∀ k, ContDiff ℝ ∞ (θ k)) ∧
    (∀ k, HasCompactSupport (θ k)) ∧ (∀ k z, 0 ≤ θ k z) ∧ (∀ k z, θ k z ≤ 1) ∧
    (∀ k i z, |pd i (θ k) z| ≤ M) ∧ ∀ z, ∀ᶠ k in Filter.atTop, θ k z = 1 := by
  let f : ContDiffBump (0 : Euc d) := ⟨1, 2, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ ∞ (f : Euc d → ℝ) := f.contDiff
  have hfc : HasCompactSupport (f : Euc d → ℝ) := f.hasCompactSupport
  obtain ⟨M, hM⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hk : ∀ k : ℕ, (0:ℝ) < ((k:ℝ)+1)⁻¹ := fun k => by positivity
  refine ⟨fun k z => f ((((k:ℝ)+1)⁻¹) • z), M, hM0, fun k => hf.comp (contDiff_const_smul _),
    fun k => hfc.comp_smul (hk k).ne', fun k z => f.nonneg, fun k z => f.le_one, fun k i z => ?_, fun z => ?_⟩
  · have h0 : HasFDerivAt (fun z : Euc d => (((k:ℝ)+1)⁻¹) • z)
        ((((k:ℝ)+1)⁻¹) • ContinuousLinearMap.id ℝ (Euc d)) z :=
      ((((k:ℝ)+1)⁻¹) • ContinuousLinearMap.id ℝ (Euc d)).hasFDerivAt
    have h1 : HasFDerivAt (fun z => f ((((k:ℝ)+1)⁻¹) • z))
        ((fderiv ℝ f ((((k:ℝ)+1)⁻¹) • z)).comp ((((k:ℝ)+1)⁻¹) • ContinuousLinearMap.id ℝ (Euc d))) z :=
      ((hf.differentiable (by simp) _).hasFDerivAt).comp z h0
    unfold pd
    rw [h1.fderiv]
    have h2 : ((k:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    have h3 : |fderiv ℝ f ((((k:ℝ)+1)⁻¹) • z) (EuclideanSpace.single i 1)| ≤ M := by
      have := (fderiv ℝ f ((((k:ℝ)+1)⁻¹) • z)).le_opNorm (EuclideanSpace.single i 1)
      simp only [EuclideanSpace.norm_single, norm_one, mul_one] at this
      exact this.trans (hM _)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul, abs_mul, abs_of_pos (hk k)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans h3
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
    filter_upwards [Filter.eventually_ge_atTop N] with k hkN
    apply f.one_of_mem_closedBall
    have : (N:ℝ) ≤ k := by exact_mod_cast hkN
    simp only [mem_closedBall_zero_iff, norm_smul, norm_inv]
    change ‖(k:ℝ)+1‖⁻¹ * ‖z‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith

theorem energy {n : ℕ} {A : Fin (n+1) → Fin (n+1) → Euc (n+1) → ℝ} (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hs : ∀ i j z, A i j z = A j i z) {M : ℝ} (hM : 0 ≤ M) (bA : ∀ i j z, |A i j z| ≤ M)
    (bA' : ∀ i j k z, |pd i (A j k) z| ≤ M) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z (v : Fin (n+1) → ℝ), c * ∑ i, v i ^ 2 ≤ 2 * (∑ j, A 0 j z * v j) ^ 2
      - A 0 0 z * ∑ i, ∑ j, A i j z * v i * v j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Euc (n+1) → ℝ, ContDiff ℝ 2 w →
      Integrable (fun z => ∑ i, pd i w z ^ 2) →
      Integrable (fun z => (∑ i, ∑ j, A i j z * pd i (pd j w) z) ^ 2) →
      ∫⁻ x : Euc n, ENNReal.ofReal (∑ i, pd i w (joinST 0 x) ^ 2) ≤
        ENNReal.ofReal (C * ((∫ z, ∑ i, pd i w z ^ 2) + ∫ z, (∑ i, ∑ j, A i j z * pd i (pd j w) z) ^ 2)) := by
  obtain ⟨θ, M1, hM1, θs, θc, θ0, θ1, θd, θt⟩ := cutoff (n+1)
  set M' := max M M1 with hM'
  have hM'0 : 0 ≤ M' := hM.trans (le_max_left _ _)
  set κ := M' ^ 2 + 6 * ((n+1 : ℕ) : ℝ) * M' ^ 2 + 3 * ((n+1 : ℕ) : ℝ) * M' ^ 3 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨(1 + κ * (n+1 : ℕ)) / c, by positivity, fun w hw i1 i2 => ?_⟩
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hp : ∀ j, ContDiff ℝ 1 (pd j w) := fun j => pd_smooth hw (by norm_num) j
  have hA1 : ∀ i j, ContDiff ℝ 1 (A i j) := fun i j => (hA i j).of_le (by exact_mod_cast le_top)
  set Lw : Euc (n+1) → ℝ := fun z => ∑ i, ∑ j, A i j z * pd i (pd j w) z with hLw
  let V : ℕ → Fin (n+1) → Euc (n+1) → ℝ := fun k i z => θ k z *
    (2 * (∑ j, A i j z * pd j w z) * (∑ l, A 0 l z * pd l w z)
      - A 0 i z * ∑ j, ∑ l, A j l z * pd j w z * pd l w z)
  have hθ1 : ∀ k, ContDiff ℝ 1 (θ k) := fun k => (θs k).of_le (by exact_mod_cast le_top)
  have hV : ∀ k i, ContDiff ℝ 1 (V k i) := fun k i => by
    refine (hθ1 k).mul (((contDiff_const.mul (ContDiff.sum fun j _ => (hA1 i j).mul (hp j))).mul
      (ContDiff.sum fun j _ => (hA1 0 j).mul (hp j))).sub ((hA1 0 i).mul
      (ContDiff.sum fun j _ => ContDiff.sum fun l _ => ((hA1 j l).mul (hp j)).mul (hp l))))
  have hVc : ∀ k i, HasCompactSupport (V k i) := fun k i => (θc k).mul_right
  have hdiv : ∀ k z, |∑ i, pd i (V k i) z| ≤ Lw z ^ 2 + (κ * (n+1 : ℕ)) * ∑ i, pd i w z ^ 2 := by
    intro k z
    have e : ∀ i, pd i (V k i) z = _ := fun i => pd_eq (hV k i) (by
      have a1 := fun j l => pd_line (hA1 j l) i z
      have a2 := fun j => pd_line (hp j) i z
      have a3 := pd_line (hθ1 k) i z
      have b1 := fun i' => HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (a1 i' j).mul (a2 j)
      have b2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun l _ => ((a1 j l).mul (a2 j)).mul (a2 l)
      exact a3.mul ((((b1 i).const_mul 2).mul (b1 0)).sub ((a1 0 i).mul b2)))
    have alg := flux_alg (0 : Fin (n+1)) (fun i j => A i j z) (fun i j => hs i j z)
      (fun i j => pd i (pd j w) z) (fun i j => pd_symm hw i j z) (fun i j l => pd i (A j l) z)
      (fun j => pd j w z) (fun i => pd i (θ k) z) (θ k z) M' hM'0 (θ0 k z) (θ1 k z)
      (fun i j => (bA i j z).trans (le_max_left _ _)) (fun i j l => (bA' i j l z).trans (le_max_left _ _))
      (fun i => (θd k i z).trans (le_max_right _ _))
    have cs : (∑ i, |pd i w z|) ^ 2 ≤ (n+1 : ℕ) * ∑ i, pd i w z ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (n+1)))) (f := fun i => |pd i w z|)
      simpa using this
    have e2 : |∑ i, pd i (V k i) z| ≤ Lw z ^ 2 + κ * (∑ i, |pd i w z|) ^ 2 := by
      refine le_trans (le_of_eq ?_) alg
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e i]
      simp only [zero_smul, add_zero, Pi.mul_apply]
    refine e2.trans (add_le_add le_rfl ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left cs hκ0
  have i3 : Integrable (fun z => Lw z ^ 2 + (κ * (n+1 : ℕ)) * ∑ i, pd i w z ^ 2) := i2.add (i1.const_mul _)
  set I1 := ∫ z, ∑ i, pd i w z ^ 2
  set I2 := ∫ z, Lw z ^ 2
  have I10 : 0 ≤ I1 := integral_nonneg fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
  have I20 : 0 ≤ I2 := integral_nonneg fun z => sq_nonneg _
  have hbound : ∀ k, ∫ x : Euc n, θ k (joinST 0 x) * ∑ i, pd i w (joinST 0 x) ^ 2
      ≤ (1 + κ * (n+1 : ℕ)) / c * (I1 + I2) := by
    intro k
    have h1 := div_box (hV k) (hVc k)
    have h2 : ∫ z, |∑ i, pd i (V k i) z| ≤ I2 + (κ * (n+1 : ℕ)) * I1 := by
      rw [← integral_const_mul, ← integral_add i2 (i1.const_mul _)]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) i3
        (Filter.Eventually.of_forall fun z => hdiv k z)
    have j1 : Continuous (fun x : Euc n => joinST 0 x) := joinST_cont.comp (continuous_const.prodMk continuous_id)
    have cs : HasCompactSupport (fun x : Euc n => θ k (joinST 0 x)) := by
      obtain ⟨r, hr⟩ := (θc k).isCompact.isBounded.subset_closedBall (0 : Euc (n+1))
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc n) r) ?_
      intro x hx
      have := hr (subset_tsupport _ hx)
      rw [mem_closedBall_zero_iff] at this ⊢
      have h3 := norm_joinST 0 x
      have : ‖x‖ = ‖joinST 0 x‖ := by
        rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg (joinST 0 x)), h3]; simp
      linarith
    have h3 : c * ∫ x : Euc n, θ k (joinST 0 x) * ∑ i, pd i w (joinST 0 x) ^ 2
        ≤ ∫ x : Euc n, V k 0 (joinST 0 x) := by
      rw [← integral_const_mul]
      refine integral_mono ?_ ?_ fun x => ?_
      · refine Continuous.integrable_of_hasCompactSupport ?_ (cs.mul_right.mul_left)
        exact continuous_const.mul (((θs k).continuous.comp j1).mul (continuous_finsetSum _ fun i _ =>
          ((hp i).continuous.comp j1).pow 2))
      · exact ((hV k 0).continuous.comp j1).integrable_of_hasCompactSupport cs.mul_right
      · have := hpos (joinST 0 x) (fun j => pd j w (joinST 0 x))
        have h4 := mul_le_mul_of_nonneg_left this (θ0 k (joinST 0 x))
        simp only [V]
        calc _ = θ k (joinST 0 x) * (c * ∑ i, pd i w (joinST 0 x) ^ 2) := by ring
          _ ≤ _ := h4
          _ = _ := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have h5 : I2 + (κ * (n+1 : ℕ)) * I1 ≤ (1 + κ * (n+1 : ℕ)) * (I1 + I2) := by
      have : 0 ≤ κ * (n+1 : ℕ) := by positivity
      nlinarith
    linarith
  have j1 : Continuous (fun x : Euc n => joinST 0 x) := joinST_cont.comp (continuous_const.prodMk continuous_id)
  have hgc : ∀ k, Continuous (fun x : Euc n => θ k (joinST 0 x) * ∑ i, pd i w (joinST 0 x) ^ 2) := fun k =>
    ((θs k).continuous.comp j1).mul (continuous_finsetSum _ fun i _ => ((hp i).continuous.comp j1).pow 2)
  have hlim : ∀ x : Euc n, Filter.liminf (fun k => ENNReal.ofReal (θ k (joinST 0 x) * ∑ i, pd i w (joinST 0 x) ^ 2))
      Filter.atTop = ENNReal.ofReal (∑ i, pd i w (joinST 0 x) ^ 2) := fun x => by
    refine Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [θt (joinST 0 x)] with k hk
    rw [hk, one_mul]
  simp only [← hlim]
  refine (lintegral_liminf_le fun k => (hgc k).measurable.ennreal_ofReal).trans ?_
  refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun k => ?_)
  have cs : HasCompactSupport (fun x : Euc n => θ k (joinST 0 x)) := by
    obtain ⟨r, hr⟩ := (θc k).isCompact.isBounded.subset_closedBall (0 : Euc (n+1))
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc n) r) ?_
    intro x hx
    have := hr (subset_tsupport _ hx)
    rw [mem_closedBall_zero_iff] at this ⊢
    have h3 := norm_joinST 0 x
    have : ‖x‖ = ‖joinST 0 x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg (joinST 0 x)), h3]; simp
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal ((hgc k).integrable_of_hasCompactSupport cs.mul_right)
    (Filter.Eventually.of_forall fun x => mul_nonneg (θ0 k _) (Finset.sum_nonneg fun i _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hbound k)

/-! ### rapidly decreasing continuous functions and the (inverse) Fourier integral `W` -/

structure Rap (G : Euc d → ℂ) : Prop where
  cont : Continuous G
  dec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v, (1 + ‖v‖) ^ k * ‖G v‖ ≤ C

theorem Rap.mul {G p : Euc d → ℂ} (h : Rap G) (hp : Continuous p) {C : ℝ} {l : ℕ} (hC : 0 ≤ C)
    (hb : ∀ v, ‖p v‖ ≤ C * (1 + ‖v‖) ^ l) : Rap (fun v => p v * G v) := by
  refine ⟨hp.mul h.cont, fun k => ?_⟩
  obtain ⟨D, hD0, hD⟩ := h.dec (k + l)
  refine ⟨C * D, by positivity, fun v => ?_⟩
  rw [norm_mul]
  calc (1 + ‖v‖) ^ k * (‖p v‖ * ‖G v‖) ≤ (1 + ‖v‖) ^ k * ((C * (1 + ‖v‖) ^ l) * ‖G v‖) := by
        gcongr; exact hb v
    _ = C * ((1 + ‖v‖) ^ (k + l) * ‖G v‖) := by ring
    _ ≤ C * D := mul_le_mul_of_nonneg_left (hD v) hC

theorem Rap.add {G H : Euc d → ℂ} (h : Rap G) (h' : Rap H) : Rap (fun v => G v + H v) := by
  refine ⟨h.cont.add h'.cont, fun k => ?_⟩
  obtain ⟨C, hC0, hC⟩ := h.dec k
  obtain ⟨D, hD0, hD⟩ := h'.dec k
  refine ⟨C + D, by positivity, fun v => ?_⟩
  have := norm_add_le (G v) (H v)
  have h1 : 0 ≤ (1 + ‖v‖) ^ k := by positivity
  nlinarith [hC v, hD v, mul_le_mul_of_nonneg_left this h1]

theorem rap_zero : Rap (fun _ : Euc d => (0:ℂ)) := ⟨continuous_const, fun k => ⟨0, le_rfl, by simp⟩⟩

theorem Rap.sum {κ : Type*} (s : Finset κ) {G : κ → Euc d → ℂ} (h : ∀ k, Rap (G k)) :
    Rap (fun v => ∑ k ∈ s, G k v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rap_zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

theorem int_pow (d : ℕ) : Integrable (fun v : Euc d => ((1 + ‖v‖) ^ (d+1))⁻¹) := by
  have := integrable_one_add_norm (E := Euc d) (μ := volume) (r := (d:ℝ)+1) (by simp)
  refine this.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only
  rw [Real.rpow_neg (by positivity)]
  congr 1
  exact_mod_cast Real.rpow_natCast (1 + ‖v‖) (d+1)

theorem Rap.integrable {G : Euc d → ℂ} (h : Rap G) : Integrable G := by
  obtain ⟨C, hC0, hC⟩ := h.dec (d+1)
  refine ((int_pow d).const_mul C).mono' h.cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hC v

theorem Rap.memLp {G : Euc d → ℂ} (h : Rap G) : MemLp G 2 := by
  obtain ⟨C, hC0, hC⟩ := h.dec 0
  refine (memLp_two_iff_integrable_sq_norm h.cont.aestronglyMeasurable).2 ?_
  refine (h.integrable.norm.const_mul C).mono' (h.cont.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  have := hC v
  simp only [pow_zero, one_mul] at this
  rw [Real.norm_of_nonneg (by positivity), pow_two]
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

noncomputable def W (G : Euc d → ℂ) (z : Euc d) : ℂ := ∫ v, G v * ch (-v) z

theorem ch_cont2 : Continuous (fun q : Euc d × Euc d => ch q.1 q.2) := ch_joint.continuous

open scoped FourierTransform in
theorem planch0 {G : Euc d → ℂ} (h1 : Integrable G) (h2 : MemLp G 2) :
    ∫⁻ x, ‖𝓕 G x‖ₑ ^ 2 = ∫⁻ x, ‖G x‖ₑ ^ 2 := by
  set g : Lp ℂ 2 (volume : Measure (Euc d)) := h2.toLp G with hg
  set H : Lp ℂ 2 (volume : Measure (Euc d)) := 𝓕 g with hH
  have hcF : Continuous (𝓕 G) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h1
  have hae : ∀ᵐ x, H x = 𝓕 G x := by
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp H).locallyIntegrable (by norm_num))
      hcF.locallyIntegrable fun f hf hfc => ?_
    let φ : SchwartzMap (Euc d) ℂ := HasCompactSupport.toSchwartzMap (f := fun x => (f x : ℂ))
      (hfc.comp_left (g := fun r : ℝ => (r:ℂ)) (by simp)) (Complex.ofRealCLM.contDiff.comp hf)
    have hφ : ∀ x, φ x = (f x : ℂ) := fun x => rfl
    have e1 := congrArg (fun T => T φ) (Lp.fourier_toTemperedDistribution_eq g)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e1
    have e2 : ∫ x, (𝓕 φ) x • g x = ∫ x, (𝓕 φ) x • G x :=
      integral_congr_ae (by filter_upwards [h2.coeFn_toLp] with x hx; rw [hg, hx])
    have e3 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure (Euc d)))
      (ν := (volume : Measure (Euc d))) (L := innerₗ (Euc d)) (f := φ) (g := G)
      Real.continuous_fourierChar continuous_inner φ.integrable h1
    have e4 : ∫ x, (𝓕 φ) x • G x = ∫ x, φ x • 𝓕 G x := by
      refine Eq.trans ?_ (e3.trans ?_)
      · rfl
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        congr 1
        simp only [VectorFourier.fourierIntegral, Real.fourier_eq, LinearMap.flip_apply, innerₗ_apply_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [real_inner_comm]
    calc ∫ x, f x • H x = ∫ x, φ x • H x := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp [hφ]
      _ = ∫ x, φ x • 𝓕 G x := by rw [← e4, ← e2]; exact e1.symm
      _ = _ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp [hφ]
  have n1 : ∀ f : Lp ℂ 2 (volume : Measure (Euc d)), ∫⁻ x, ‖f x‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := fun f => by
    rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  have n2 : ‖H‖ₑ = ‖g‖ₑ := by
    have := Lp.norm_fourier_eq g
    rw [← ofReal_norm, ← ofReal_norm, hH, this]
  calc ∫⁻ x, ‖𝓕 G x‖ₑ ^ 2 = ∫⁻ x, ‖H x‖ₑ ^ 2 := lintegral_congr_ae (by
        filter_upwards [hae] with x hx; rw [hx])
    _ = ∫⁻ x, ‖g x‖ₑ ^ 2 := by rw [n1, n1, n2]
    _ = _ := lintegral_congr_ae (by filter_upwards [h2.coeFn_toLp] with x hx; rw [hg, hx])

open scoped FourierTransform in
theorem W_eq (G : Euc d → ℂ) (z : Euc d) : W G z = 𝓕 G ((-(2 * Real.pi)⁻¹) • z) := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [ch, Real.fourierChar_apply, Circle.smul_def, smul_eq_mul]
  rw [mul_comm]
  congr 2
  simp only [inner_smul_right, inner_neg_right, real_inner_comm]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem planch (d : ℕ) : ∃ K : ENNReal, K ≠ 0 ∧ K ≠ ⊤ ∧ ∀ G : Euc d → ℂ, Rap G →
    ∫⁻ z, ‖W G z‖ₑ ^ 2 = K * ∫⁻ v, ‖G v‖ₑ ^ 2 := by
  have hr : (-(2 * Real.pi)⁻¹) ≠ 0 := by have := Real.pi_pos; simp [this.ne']
  refine ⟨ENNReal.ofReal |((-(2 * Real.pi)⁻¹) ^ Module.finrank ℝ (Euc d))⁻¹|, ?_, ENNReal.ofReal_ne_top,
    fun G hG => ?_⟩
  · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 (inv_ne_zero (pow_ne_zero _ hr))
  · simp only [W_eq]
    rw [← planch0 hG.integrable hG.memLp]
    have hcF : Continuous (FourierTransform.fourier G) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hG.integrable
    have := Measure.map_addHaar_smul (volume : Measure (Euc d)) hr
    rw [← lintegral_map (f := fun y => ‖FourierTransform.fourier G y‖ₑ ^ 2)
      (hcF.measurable.enorm.pow_const 2) (measurable_const_smul _), this, lintegral_smul_measure, smul_eq_mul]

theorem W_fderiv {G : Euc d → ℂ} (h : Rap G) :
    Differentiable ℝ (W G) ∧ ∀ z u, fderiv ℝ (W G) z u = W (fun v => Complex.I * (inner ℝ v u : ℝ) * G v) z := by
  have h1 : Integrable (fun v => ‖v‖ * ‖G v‖) := by
    have := (h.mul (p := fun v => ((‖v‖ : ℝ) : ℂ)) (Complex.continuous_ofReal.comp continuous_norm)
      (C := 1) (l := 1) (by norm_num) (fun v => by simp)).integrable.norm
    simpa using this
  let F' : Euc d → Euc d → (Euc d →L[ℝ] ℂ) := fun z v =>
    G v • ((ch (-v) z * (-Complex.I)) • (Complex.ofRealCLM.comp (innerSL ℝ (-v))))
  have hcv : ∀ z : Euc d, Continuous (fun v => ch (-v) z) := fun z =>
    ch_cont2.comp (continuous_neg.prodMk continuous_const)
  have hm : ∀ z, Continuous (F' z) := fun z => by
    refine h.cont.smul (((hcv z).mul continuous_const).smul ?_)
    exact continuous_const.clm_comp ((innerSL ℝ).continuous.comp continuous_neg)
  have hb : ∀ v z, ‖F' z v‖ ≤ ‖v‖ * ‖G v‖ := fun v z => by
    simp only [F', norm_smul, norm_mul, ch_norm, norm_neg, Complex.norm_I, one_mul]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    simp
  have hint : ∀ z, Integrable (F' z) := fun z =>
    h1.mono' (hm z).aestronglyMeasurable (Filter.Eventually.of_forall fun v => hb v z)
  have hd : ∀ z, HasFDerivAt (W G) (∫ v, F' z v) z := fun z =>
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (𝕜 := ℝ)
      (F := fun z v => G v * ch (-v) z) (F' := F') (x₀ := z) (bound := fun v => ‖v‖ * ‖G v‖)
      (s := univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun x => (h.cont.mul (hcv x)).aestronglyMeasurable)
      (h.integrable.norm.mono' (h.cont.mul (hcv z)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by simp [ch_norm]))
      (hm z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v x _ => hb v x) h1
      (Filter.Eventually.of_forall fun v x _ => (ch_fderiv (-v) x).const_mul (G v))
  refine ⟨fun z => (hd z).differentiableAt, fun z u => ?_⟩
  rw [(hd z).fderiv, ContinuousLinearMap.integral_apply (hint z)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp [F']
  ring

theorem inner_poly (u : Euc d) (v : Euc d) :
    ‖Complex.I * ((inner ℝ v u : ℝ) : ℂ)‖ ≤ ‖u‖ * (1 + ‖v‖) ^ 1 := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  have := norm_inner_le_norm (𝕜 := ℝ) v u
  nlinarith [norm_nonneg u, norm_nonneg v]

theorem Rap.der {G : Euc d → ℂ} (h : Rap G) (u : Euc d) :
    Rap (fun v => Complex.I * ((inner ℝ v u : ℝ) : ℂ) * G v) :=
  h.mul (by fun_prop) (norm_nonneg u) (inner_poly u)

theorem W_smooth (N : ℕ) : ∀ {G : Euc d → ℂ}, Rap G → ContDiff ℝ N (W G) := by
  induction N with
  | zero => intro G h; exact contDiff_zero.2 (W_fderiv h).1.continuous
  | succ N ih =>
    intro G h
    have := (contDiff_succ_iff_fderiv_apply (𝕜 := ℝ) (n := (N : ℕ∞ω)) (f := W G)).2
      ⟨(W_fderiv h).1, fun h => absurd h (by simp), fun u => by
        simp only [(W_fderiv h).2]; exact ih (h.der u)⟩
    exact_mod_cast this

theorem W_pd {G : Euc d → ℂ} (h : Rap G) (i : Fin d) :
    pderivC i (W G) = W (fun v => Complex.I * (v i : ℂ) * G v) := by
  funext z
  unfold pderivC
  rw [(W_fderiv h).2]
  simp [EuclideanSpace.inner_single_right]

/-- product formula -/
theorem W_mul {κ G : Euc d → ℂ} (hκ : Rap κ) (hG : Rap G) (z : Euc d) :
    W κ z * W G z = W (fun η => ∫ θ, κ (η - θ) * G θ) z := by
  have hi : Integrable (fun p : Euc d × Euc d => G p.2 * κ (p.1 - p.2)) (volume.prod volume) :=
    hG.integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hκ.integrable
  have hi2 : Integrable (fun p : Euc d × Euc d => κ (p.1 - p.2) * G p.2 * ch (-p.1) z) (volume.prod volume) := by
    refine hi.norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (((hκ.cont.comp (continuous_fst.sub continuous_snd)).mul (hG.cont.comp continuous_snd)).mul
        (ch_cont2.comp ((continuous_neg.comp continuous_fst).prodMk continuous_const))).aestronglyMeasurable
    · simp [ch_norm, mul_comm]
  unfold W
  have r : ∀ η, (∫ θ, κ (η - θ) * G θ) * ch (-η) z = ∫ θ, κ (η - θ) * G θ * ch (-η) z :=
    fun η => (integral_mul_const _ _).symm
  simp only [r]
  rw [integral_integral_swap hi2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only
  rw [← integral_sub_right_eq_self (fun η => κ η * ch (-η) z) θ, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  have : ch (-η) z = ch (-(η - θ)) z * ch (-θ) z := by
    unfold ch
    rw [← Complex.exp_add]
    congr 1
    simp [inner_sub_right, inner_neg_right]; ring
  simp only [this]; ring

theorem Rap.conv {κ G : Euc d → ℂ} (hκ : Rap κ) (hG : Rap G) : Rap (fun η => ∫ θ, κ (η - θ) * G θ) := by
  obtain ⟨C0, hC00, hC0⟩ := hκ.dec 0
  refine ⟨?_, fun k => ?_⟩
  · refine continuous_of_dominated (bound := fun θ => C0 * ‖G θ‖)
      (fun η => ((hκ.cont.comp (continuous_const.sub continuous_id)).mul hG.cont).aestronglyMeasurable)
      (fun η => Filter.Eventually.of_forall fun θ => ?_) (hG.integrable.norm.const_mul _)
      (Filter.Eventually.of_forall fun θ => (hκ.cont.comp (continuous_id.sub continuous_const)).mul continuous_const)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using hC0 (η - θ)) (norm_nonneg _)
  · obtain ⟨C, hC0', hC⟩ := hκ.dec k
    obtain ⟨D, hD0, hD⟩ := hG.dec (k + (d+1))
    refine ⟨∫ θ : Euc d, C * D * ((1 + ‖θ‖) ^ (d+1))⁻¹, by positivity, fun η => ?_⟩
    have : (1 + ‖η‖) ^ k * ‖∫ θ, κ (η - θ) * G θ‖ = ‖∫ θ, ((1 + ‖η‖) ^ k : ℂ) * (κ (η - θ) * G θ)‖ := by
      rw [integral_const_mul, norm_mul]
      congr 1
      have : ((1 + ‖η‖ : ℂ)) = ((1 + ‖η‖ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [this]
    refine norm_integral_le_of_norm_le ((int_pow d).const_mul (C * D)) (Filter.Eventually.of_forall fun θ => ?_)
    have e : ‖((1 + ‖η‖ : ℂ)) ^ k‖ = (1 + ‖η‖) ^ k := by
      have : ((1 + ‖η‖ : ℂ)) = ((1 + ‖η‖ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, e]
    have p1 : (1 + ‖η‖) ^ k ≤ (1 + ‖η - θ‖) ^ k * (1 + ‖θ‖) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have := norm_le_norm_sub_add η θ
      nlinarith [norm_nonneg θ, norm_nonneg (η - θ)]
    have h1 := hC (η - θ)
    have h2 := hD θ
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (1 + ‖η‖) ^ k * (‖κ (η - θ)‖ * ‖G θ‖) * (1 + ‖θ‖) ^ (d+1)
        ≤ ((1 + ‖η - θ‖) ^ k * (1 + ‖θ‖) ^ k) * (‖κ (η - θ)‖ * ‖G θ‖) * (1 + ‖θ‖) ^ (d+1) := by gcongr
      _ = ((1 + ‖η - θ‖) ^ k * ‖κ (η - θ)‖) * ((1 + ‖θ‖) ^ (k + (d+1)) * ‖G θ‖) := by ring
      _ ≤ C * D := mul_le_mul h1 h2 (by positivity) hC0'

/-! ### splitting off the time variable -/

theorem mp_join (n : ℕ) : MeasurePreserving (fun q : ℝ × Euc n => joinST q.1 q.2) := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1))).symm
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
  have := h2.comp (h1.comp h3)
  change MeasurePreserving _ (volume.prod volume) _
  convert this using 1
  funext q
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem join_emb (n : ℕ) : MeasurableEmbedding (fun q : ℝ × Euc n => joinST q.1 q.2) := by
  refine joinST_cont.measurableEmbedding fun q q' h => ?_
  have h0 : ∀ i, (joinST q.1 q.2) i = (joinST q'.1 q'.2) i := fun i => by simp only at h; rw [h]
  refine Prod.ext ?_ ?_
  · simpa [joinST] using h0 0
  · ext j
    simpa [joinST] using h0 j.succ

theorem int_join {n : ℕ} (f : Euc (n+1) → ℂ) (hf : Integrable f) :
    ∫ z, f z = ∫ ζ : Euc n, ∫ τ : ℝ, f (joinST τ ζ) := by
  rw [← (mp_join n).integral_comp (join_emb n), Measure.volume_eq_prod, integral_prod_symm]
  exact ((mp_join n).integrable_comp_emb (join_emb n)).2 hf

theorem lint_join {n : ℕ} (f : Euc (n+1) → ENNReal) (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ ζ : Euc n, ∫⁻ τ : ℝ, f (joinST τ ζ) := by
  rw [← (mp_join n).lintegral_comp hf, Measure.volume_eq_prod, lintegral_prod_symm']
  exact hf.comp joinST_cont.measurable

theorem join_ge {n : ℕ} (τ : ℝ) (ζ : Euc n) : |τ| ≤ ‖joinST τ ζ‖ ∧ ‖ζ‖ ≤ ‖joinST τ ζ‖ ∧
    ‖joinST τ ζ‖ ≤ |τ| + ‖ζ‖ := by
  have h := norm_joinST τ ζ
  have h0 := norm_nonneg (joinST τ ζ)
  refine ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖ζ‖]) h0, ?_, ?_⟩
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg τ]) h0
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [h]; nlinarith [abs_nonneg τ, norm_nonneg ζ, sq_abs τ, mul_nonneg (abs_nonneg τ) (norm_nonneg ζ)]

theorem Rap.slice {n : ℕ} {G : Euc (n+1) → ℂ} (h : Rap G) :
    Rap (fun ζ : Euc n => ∫ τ : ℝ, G (joinST τ ζ)) := by
  have i2 : Integrable (fun τ : ℝ => ((1 + |τ|) ^ 2)⁻¹) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only
    rw [Real.rpow_neg (by positivity)]
    congr 1
    exact_mod_cast Real.rpow_natCast (1 + ‖v‖) 2
  have key : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ (ζ : Euc n), (1 + ‖ζ‖) ^ k * ‖G (joinST τ ζ)‖ ≤ C * ((1 + |τ|) ^ 2)⁻¹ := by
    intro k
    obtain ⟨C, hC0, hC⟩ := h.dec (k + 2)
    refine ⟨C, hC0, fun τ ζ => ?_⟩
    obtain ⟨j1, j2, -⟩ := join_ge τ ζ
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = ((1 + ‖ζ‖) ^ k * (1 + |τ|) ^ 2) * ‖G (joinST τ ζ)‖ := by ring
      _ ≤ ((1 + ‖joinST τ ζ‖) ^ k * (1 + ‖joinST τ ζ‖) ^ 2) * ‖G (joinST τ ζ)‖ := by gcongr
      _ ≤ C := by rw [← pow_add]; exact hC _
  refine ⟨?_, fun k => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := key 0
    refine continuous_of_dominated (bound := fun τ => C * ((1 + |τ|) ^ 2)⁻¹)
      (fun ζ => (h.cont.comp (joinST_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (fun ζ => Filter.Eventually.of_forall fun τ => by simpa using hC τ ζ) (i2.const_mul _)
      (Filter.Eventually.of_forall fun τ => h.cont.comp (joinST_cont.comp (continuous_const.prodMk continuous_id)))
  · obtain ⟨C, hC0, hC⟩ := key k
    refine ⟨∫ τ : ℝ, C * ((1 + |τ|) ^ 2)⁻¹, by positivity, fun ζ => ?_⟩
    have hp : 0 < (1 + ‖ζ‖) ^ k := by positivity
    rw [← le_div_iff₀' hp, div_eq_mul_inv, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((i2.const_mul C).mul_const _) (Filter.Eventually.of_forall fun τ => ?_)
    rw [← div_eq_mul_inv, le_div_iff₀' hp]
    exact hC τ ζ

theorem W_slice {n : ℕ} {G : Euc (n+1) → ℂ} (h : Rap G) (x : Euc n) :
    W G (joinST 0 x) = W (fun ζ : Euc n => ∫ τ : ℝ, G (joinST τ ζ)) x := by
  unfold W
  rw [int_join]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    simp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only
    congr 1
    unfold ch
    congr 3
    simp [joinST, PiLp.inner_apply, Fin.sum_univ_succ]
  · refine h.integrable.norm.mono' (h.cont.mul (ch_cont2.comp
      (continuous_neg.prodMk continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by simp [ch_norm])

/-! ### Young's inequality, cones, symbols -/

noncomputable def J (v : Euc d) : ℝ := 1 + ‖v‖
theorem J_pos (v : Euc d) : 0 < J v := by unfold J; positivity
theorem J_one (v : Euc d) : 1 ≤ J v := by unfold J; linarith [norm_nonneg v]
theorem J_cont : Continuous (J : Euc d → ℝ) := by unfold J; fun_prop
theorem J_mul (η θ : Euc d) : J η ≤ J (η - θ) * J θ := by
  unfold J; nlinarith [norm_le_norm_sub_add η θ, norm_nonneg θ, norm_nonneg (η - θ)]
theorem J_sub_comm (η θ : Euc d) : J (η - θ) = J (θ - η) := by unfold J; rw [norm_sub_rev]

theorem peetre {s : ℝ} {S : ℕ} (hS : |s| ≤ S) (η θ : Euc d) :
    J η ^ s ≤ J (η - θ) ^ S * J θ ^ s := by
  have h1 : J (η - θ) ^ |s| ≤ J (η - θ) ^ S := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (J_one _) hS
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (J_pos θ).le _))
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, ← Real.mul_rpow (J_pos _).le (J_pos _).le]
    exact Real.rpow_le_rpow (J_pos _).le (J_mul η θ) h
  · rw [abs_of_nonpos h]
    have h2 : J θ ^ (-s) ≤ J (η - θ) ^ (-s) * J η ^ (-s) := by
      rw [← Real.mul_rpow (J_pos _).le (J_pos _).le, J_sub_comm]
      exact Real.rpow_le_rpow (J_pos _).le (J_mul θ η) (by linarith)
    have e1 : J η ^ s * J η ^ (-s) = 1 := by rw [← Real.rpow_add (J_pos _)]; simp
    have e2 : J θ ^ s * J θ ^ (-s) = 1 := by rw [← Real.rpow_add (J_pos _)]; simp
    have p1 := Real.rpow_pos_of_pos (J_pos η) s
    have p2 := Real.rpow_pos_of_pos (J_pos θ) s
    calc J η ^ s = J η ^ s * J θ ^ s * J θ ^ (-s) := by rw [mul_assoc, e2, mul_one]
      _ ≤ J η ^ s * J θ ^ s * (J (η - θ) ^ (-s) * J η ^ (-s)) := by gcongr
      _ = (J η ^ s * J η ^ (-s)) * (J (η - θ) ^ (-s) * J θ ^ s) := by ring
      _ = _ := by rw [e1, one_mul]

noncomputable def kk (v : Euc d) : ENNReal := ENNReal.ofReal ((J v ^ (d+1))⁻¹)

theorem kk_meas : Measurable (kk : Euc d → ENNReal) := by
  unfold kk
  exact ((J_cont.pow _).inv₀ fun v => (pow_pos (J_pos v) _).ne').measurable.ennreal_ofReal

theorem kk_int : ∫⁻ v : Euc d, kk v ≠ ⊤ := by
  have := (int_pow d).lintegral_lt_top
  exact this.ne

theorem young {g : Euc d → ENNReal} (hg : Measurable g) :
    ∫⁻ η, (∫⁻ θ, kk (η - θ) * g θ) ^ 2 ≤ (∫⁻ v : Euc d, kk v) ^ 2 * ∫⁻ θ, g θ ^ 2 := by
  have hk : ∀ η : Euc d, Measurable (fun θ => kk (η - θ)) := fun η => kk_meas.comp (by fun_prop)
  have hI : ∀ η : Euc d, ∫⁻ θ, kk (η - θ) = ∫⁻ v : Euc d, kk v := fun η =>
    lintegral_sub_left_eq_self (fun v => kk v) η
  have h1 : ∀ η, (∫⁻ θ, kk (η - θ) * g θ) ^ 2 ≤ (∫⁻ v : Euc d, kk v) * ∫⁻ θ, kk (η - θ) * g θ ^ 2 := by
    intro η
    have hr : ∀ x : ENNReal, x ^ (1/2 : ℝ) * x ^ (1/2 : ℝ) = x := fun x => by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    have hr2 : ∀ x : ENNReal, (x ^ (1/2 : ℝ)) ^ (2:ℝ) = x := fun x => by
      rw [← ENNReal.rpow_mul]; norm_num
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (Euc d))
      (Real.HolderConjugate.two_two)
      (f := fun θ => kk (η - θ) ^ (1/2 : ℝ)) (g := fun θ => kk (η - θ) ^ (1/2 : ℝ) * g θ)
      ((hk η).pow_const _).aemeasurable (((hk η).pow_const _).mul hg).aemeasurable
    have e : ∀ θ, ((fun θ => kk (η - θ) ^ (1/2 : ℝ)) * (fun θ => kk (η - θ) ^ (1/2 : ℝ) * g θ) : Euc d → ENNReal) θ
        = kk (η - θ) * g θ := fun θ => by
      simp only [Pi.mul_apply]; rw [← mul_assoc, hr]
    simp only [e, hr2, ENNReal.mul_rpow_of_nonneg _ _ (show (0:ℝ) ≤ 2 by norm_num), hI] at this
    calc _ ≤ ((∫⁻ v : Euc d, kk v) ^ (1/2:ℝ) * (∫⁻ θ, kk (η - θ) * g θ ^ (2:ℝ)) ^ (1/2:ℝ)) ^ 2 := by
          gcongr
      _ = _ := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast]
          simp only [Nat.cast_ofNat, hr2, ENNReal.rpow_ofNat]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ kk_int, pow_two, mul_assoc]
  gcongr
  rw [lintegral_lintegral_swap]
  · have : ∀ θ, ∫⁻ η, kk (η - θ) * g θ ^ 2 = (∫⁻ v : Euc d, kk v) * g θ ^ 2 := fun θ => by
      rw [lintegral_mul_const _ (f := fun η => kk (η - θ)) (kk_meas.comp (measurable_id.sub_const θ)), lintegral_sub_right_eq_self (fun v => kk v) θ]
    simp only [this]
    rw [lintegral_const_mul' _ _ kk_int]
  · exact ((kk_meas.comp (by fun_prop : Measurable fun p : Euc d × Euc d => p.1 - p.2)).mul
      ((hg.comp measurable_snd).pow_const 2)).aemeasurable

theorem schur {g : Euc d → ENNReal} (hg : Measurable g) {S : Set (Euc d)} (hS : MeasurableSet S) {C : ℝ}
    {H : Euc d → ENNReal} (h : ∀ η ∈ S, H η ≤ ∫⁻ θ, ENNReal.ofReal C * (kk (η - θ) * g θ)) :
    ∫⁻ η in S, H η ^ 2 ≤ ENNReal.ofReal C ^ 2 * ((∫⁻ v : Euc d, kk v) ^ 2 * ∫⁻ θ, g θ ^ 2) := by
  calc _ ≤ ∫⁻ η in S, (ENNReal.ofReal C) ^ 2 * (∫⁻ θ, kk (η - θ) * g θ) ^ 2 := by
        refine setLIntegral_mono' hS fun η hη => ?_
        rw [← mul_pow]
        have := h η hη
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at this
        gcongr
    _ ≤ ∫⁻ η, (ENNReal.ofReal C) ^ 2 * (∫⁻ θ, kk (η - θ) * g θ) ^ 2 := setLIntegral_le_lintegral _ _
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        gcongr
        exact young hg

def cone (e : Euc d) (ρ : ℝ) : Set (Euc d) := {v | ‖v - ‖v‖ • e‖ < ρ * ‖v‖}

theorem cone_open (e : Euc d) (ρ : ℝ) : IsOpen (cone e ρ) :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem cone_sep {e : Euc d} (he : ‖e‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) {v w : Euc d} (hv : v ∈ cone e (ρ/2))
    (hw : w ∉ cone e ρ) : ρ * ‖w‖ ≤ (4 + ρ) * ‖v - w‖ := by
  simp only [cone, mem_ofPred_eq, not_lt] at hv hw
  have h1 : w - ‖w‖ • e = (w - v) + (v - ‖v‖ • e) + (‖v‖ - ‖w‖) • e := by module
  have h2 : ‖w - ‖w‖ • e‖ ≤ ‖w - v‖ + ‖v - ‖v‖ • e‖ + |‖v‖ - ‖w‖| := by
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have h3 := abs_norm_sub_norm_le v w
  have h4 := norm_le_norm_sub_add v w
  rw [norm_sub_rev w v] at h2
  nlinarith

/-- transfer of microlocal `L²` information under convolution with a rapidly decreasing kernel -/
theorem transfer {F Φ κ : Euc d → ℂ} (hF : Continuous F) {m : ℕ} {CF : ℝ} (hCF : 0 ≤ CF)
    (hFb : ∀ θ, ‖F θ‖ ≤ CF * J θ ^ m) (hκ : Rap κ) {e : Euc d} (he : ‖e‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ}
    (hF2 : ∫⁻ θ in cone e ρ, (ENNReal.ofReal (J θ ^ s) * ‖F θ‖ₑ) ^ 2 ≠ ⊤)
    (hΦ : ∀ η, ‖Φ η‖ₑ ≤ ∫⁻ θ, ‖κ (η - θ)‖ₑ * ‖F θ‖ₑ) :
    ∫⁻ η in cone e (ρ/2), (ENNReal.ofReal (J η ^ s) * ‖Φ η‖ₑ) ^ 2 ≠ ⊤ := by
  obtain ⟨S, hS⟩ := exists_nat_ge |s|
  have mJ : Measurable (fun θ : Euc d => J θ ^ s) := J_cont.measurable.pow_const s
  have mo := (cone_open e ρ).measurableSet
  let g1 : Euc d → ENNReal := (cone e ρ).indicator fun θ => ENNReal.ofReal (J θ ^ s) * ‖F θ‖ₑ
  let g : Euc d → ENNReal := fun θ => g1 θ + kk θ
  have hg1 : Measurable g1 := (mJ.ennreal_ofReal.mul hF.measurable.enorm).indicator mo
  have hg : Measurable g := hg1.add kk_meas
  have kk1 : ∀ v : Euc d, kk v ≤ 1 := fun v => by
    unfold kk
    rw [ENNReal.ofReal_le_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (J_one v))
  have hg2 : ∫⁻ θ, g θ ^ 2 ≠ ⊤ := by
    have h1 : ∫⁻ θ, g1 θ ^ 2 ≠ ⊤ := by
      have : ∀ θ, g1 θ ^ 2 = (cone e ρ).indicator (fun θ => (ENNReal.ofReal (J θ ^ s) * ‖F θ‖ₑ) ^ 2) θ := fun θ => by
        by_cases h : θ ∈ cone e ρ <;> simp [g1, h]
      simp only [this]
      rwa [lintegral_indicator mo]
    have h2 : ∀ θ, g θ ^ 2 ≤ 2 * g1 θ ^ 2 + 2 * kk θ := fun θ => by
      have a1 : (g1 θ + kk θ) ^ 2 ≤ 2 * g1 θ ^ 2 + 2 * kk θ ^ 2 := by
        have := ENNReal.rpow_add_le_mul_rpow_add_rpow (g1 θ) (kk θ) (p := 2) (by norm_num)
        norm_num at this
        rwa [mul_add] at this
      have a2 : kk θ ^ 2 ≤ kk θ := by rw [pow_two]; exact mul_le_of_le_one_left' (kk1 θ)
      exact a1.trans (add_le_add le_rfl (mul_le_mul_right a2 2))
    refine ne_top_of_le_ne_top ?_ (lintegral_mono h2)
    rw [lintegral_add_left ((hg1.pow_const 2).const_mul 2), lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) h1, ENNReal.mul_ne_top (by norm_num) kk_int⟩
  -- pointwise bound
  set L := (4 + ρ) / ρ with hL
  have hL1 : 1 ≤ L := by rw [hL, le_div_iff₀ hρ]; linarith
  set Q := S + (d+1) + m + S + (d+1) with hQ
  obtain ⟨Cκ, hCκ0, hCκ⟩ := hκ.dec Q
  have key : ∀ η ∈ cone e (ρ/2), ∀ θ, ENNReal.ofReal (J η ^ s) * (‖κ (η - θ)‖ₑ * ‖F θ‖ₑ)
      ≤ ENNReal.ofReal (Cκ * (1 + CF * (2 * L) ^ (m + S + (d+1)))) * (kk (η - θ) * g θ) := by
    intro η hη θ
    have hp := peetre hS η θ
    have ja := J_one (η - θ)
    have jp := J_pos (η - θ)
    have hs0 := Real.rpow_nonneg (J_pos θ).le s
    have hκ1 : ‖κ (η - θ)‖ ≤ Cκ * (J (η - θ) ^ Q)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact hCκ _
    set X := CF * (2 * L) ^ (m + S + (d+1)) with hX
    have hX0 : 0 ≤ X := by positivity
    by_cases hθ : θ ∈ cone e ρ
    · have h1 : J η ^ s * ‖κ (η - θ)‖ ≤ Cκ * (1 + X) * (J (η - θ) ^ (d+1))⁻¹ * J θ ^ s := by
        calc _ ≤ (J (η - θ) ^ S * J θ ^ s) * (Cκ * (J (η - θ) ^ Q)⁻¹) := by gcongr
          _ = Cκ * J θ ^ s * (J (η - θ) ^ S * (J (η - θ) ^ Q)⁻¹) := by ring
          _ ≤ Cκ * J θ ^ s * (J (η - θ) ^ (d+1))⁻¹ := by
              gcongr
              rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
              exact pow_le_pow_right₀ ja (by omega)
          _ ≤ Cκ * (1 + X) * J θ ^ s * (J (η - θ) ^ (d+1))⁻¹ := by
              gcongr
              nlinarith
          _ = _ := by ring
      have h2 : ENNReal.ofReal (J θ ^ s) * ‖F θ‖ₑ ≤ g θ := by simp [g, g1, hθ]
      calc _ = ENNReal.ofReal (J η ^ s * ‖κ (η - θ)‖) * ‖F θ‖ₑ := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (J_pos _).le _), ofReal_norm, mul_assoc]
        _ ≤ ENNReal.ofReal (Cκ * (1 + X) * (J (η - θ) ^ (d+1))⁻¹ * J θ ^ s) * ‖F θ‖ₑ := by gcongr
        _ = ENNReal.ofReal (Cκ * (1 + X)) * (kk (η - θ) * (ENNReal.ofReal (J θ ^ s) * ‖F θ‖ₑ)) := by
            unfold kk
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
        _ ≤ _ := by gcongr
    · have hsep := cone_sep he hρ hη hθ
      have hJθ : J θ ≤ 2 * L * J (η - θ) := by
        have : ‖θ‖ ≤ L * ‖η - θ‖ := by
          rw [hL, div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]; exact hsep
        unfold J; nlinarith [norm_nonneg (η - θ)]
      have hsS : J θ ^ s ≤ J θ ^ S := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (J_one _) ((le_abs_self s).trans hS)
      have jθ := J_pos θ
      have h1 : J η ^ s * ‖κ (η - θ)‖ * ‖F θ‖ ≤ Cκ * (1 + X) * ((J (η - θ) ^ (d+1))⁻¹ * (J θ ^ (d+1))⁻¹) := by
        have h3 : J θ ^ S * J θ ^ m ≤ (2 * L * J (η - θ)) ^ (m + S + (d+1)) * (J θ ^ (d+1))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add, ← pow_add,
            show S + m + (d+1) = m + S + (d+1) by ring]
          exact pow_le_pow_left₀ jθ.le hJθ _
        calc _ ≤ (J (η - θ) ^ S * J θ ^ S) * (Cκ * (J (η - θ) ^ Q)⁻¹) * (CF * J θ ^ m) := by
              gcongr
              · exact hp.trans (by gcongr)
              · exact hFb θ
          _ = Cκ * CF * (J (η - θ) ^ S * (J (η - θ) ^ Q)⁻¹) * (J θ ^ S * J θ ^ m) := by ring
          _ ≤ Cκ * CF * (J (η - θ) ^ S * (J (η - θ) ^ Q)⁻¹)
              * ((2 * L * J (η - θ)) ^ (m + S + (d+1)) * (J θ ^ (d+1))⁻¹) := by gcongr
          _ = Cκ * X * (J (η - θ) ^ (d+1))⁻¹ * (J θ ^ (d+1))⁻¹ := by
              have q : J (η - θ) ^ Q = J (η - θ) ^ S * J (η - θ) ^ (m + S + (d+1)) * J (η - θ) ^ (d+1) := by
                rw [hQ]; ring
              rw [hX, q, mul_pow]; field_simp
          _ ≤ Cκ * (1 + X) * (J (η - θ) ^ (d+1))⁻¹ * (J θ ^ (d+1))⁻¹ := by gcongr; linarith
          _ = _ := by ring
      calc _ = ENNReal.ofReal (J η ^ s * ‖κ (η - θ)‖ * ‖F θ‖) := by
            rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (J_pos _).le _) (norm_nonneg _)),
              ENNReal.ofReal_mul (Real.rpow_nonneg (J_pos _).le _), ofReal_norm, ofReal_norm, mul_assoc]
        _ ≤ ENNReal.ofReal (Cκ * (1 + X) * ((J (η - θ) ^ (d+1))⁻¹ * (J θ ^ (d+1))⁻¹)) := by gcongr
        _ = ENNReal.ofReal (Cκ * (1 + X)) * (kk (η - θ) * kk θ) := by
            unfold kk
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Cκ * (1 + X)),
              ENNReal.ofReal_mul (by positivity : 0 ≤ (J (η - θ) ^ (d+1))⁻¹)]
        _ ≤ _ := by gcongr; exact le_add_self
  refine ne_top_of_le_ne_top ?_ (schur hg (cone_open e (ρ/2)).measurableSet (H := fun η => ENNReal.ofReal (J η ^ s) * ‖Φ η‖ₑ)
    (C := Cκ * (1 + CF * (2 * L) ^ (m + S + (d+1)))) fun η hη => ?_)
  · exact ENNReal.mul_ne_top (by finiteness) (ENNReal.mul_ne_top (ENNReal.pow_ne_top kk_int) hg2)
  · calc _ ≤ ENNReal.ofReal (J η ^ s) * ∫⁻ θ, ‖κ (η - θ)‖ₑ * ‖F θ‖ₑ := by gcongr; exact hΦ η
      _ = ∫⁻ θ, ENNReal.ofReal (J η ^ s) * (‖κ (η - θ)‖ₑ * ‖F θ‖ₑ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := lintegral_mono fun θ => key η hη θ

/-! ### the microlocalizing symbol and its commutator bound -/

noncomputable def sp {n : ℕ} (θ : Euc (n+1)) : Euc n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => θ i.succ)

theorem join_sp {n : ℕ} (θ : Euc (n+1)) : joinST (θ 0) (sp θ) = θ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [joinST]
  · simp [joinST, sp]

theorem sp_join {n : ℕ} (τ : ℝ) (ζ : Euc n) : sp (joinST τ ζ) = ζ := by
  ext i; simp [joinST, sp]

theorem sp_cont {n : ℕ} : Continuous (sp : Euc (n+1) → Euc n) := by
  unfold sp
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fun_prop

theorem sp_le {n : ℕ} (θ : Euc (n+1)) : ‖sp θ‖ ≤ ‖θ‖ := by
  have := (join_ge (θ 0) (sp θ)).2.1
  rwa [join_sp] at this

theorem le_sp {n : ℕ} (θ : Euc (n+1)) : ‖θ‖ ≤ |θ 0| + ‖sp θ‖ := by
  have := (join_ge (θ 0) (sp θ)).2.2
  rwa [join_sp] at this

theorem sp_sub {n : ℕ} (η θ : Euc (n+1)) : sp (η - θ) = sp η - sp θ := by
  ext i; simp [sp]

theorem pw (r : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 0 < y →
    a * y ≤ x → x ≤ b * y → x ^ r ≤ C * y ^ r := by
  have hb : 0 < b := ha.trans_le hab
  refine ⟨a ^ r + b ^ r, by positivity, fun x y hy h1 h2 => ?_⟩
  have hx : 0 < x := (mul_pos ha hy).trans_le h1
  have p1 : 0 ≤ a ^ r * y ^ r := by positivity
  have p2 : 0 ≤ b ^ r * y ^ r := by positivity
  rw [add_mul]
  rcases le_total 0 r with hr | hr
  · have := Real.rpow_le_rpow hx.le h2 hr
    rw [Real.mul_rpow hb.le hy.le] at this; linarith
  · have := Real.rpow_le_rpow_of_nonpos (mul_pos ha hy) h1 hr
    rw [Real.mul_rpow ha.le hy.le] at this; linarith

theorem pw_diff (r : ℝ) {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
    0 < y → a * y ≤ x → x ≤ b * y → |x ^ r - y ^ r| ≤ C * (|x - y| * y ^ (r-1)) := by
  obtain ⟨C, hC0, hC⟩ := pw (r-1) ha (ha1.trans hb1)
  refine ⟨|r| * C, by positivity, fun x y hy h1 h2 => ?_⟩
  have := (convex_Icc (a*y) (b*y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => x ^ r) (f' := fun x => r * x ^ (r-1)) (C := |r| * (C * y ^ (r-1)))
    (fun z hz => (Real.hasDerivAt_rpow_const (Or.inl ((mul_pos ha hy).trans_le hz.1).ne')).hasDerivWithinAt)
    (fun z hz => by
      have hz0 : 0 < z := (mul_pos ha hy).trans_le hz.1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hC z y hy hz.1 hz.2) (abs_nonneg _))
    (show y ∈ Icc (a*y) (b*y) from ⟨by nlinarith, by nlinarith⟩) (show x ∈ Icc (a*y) (b*y) from ⟨h1, h2⟩)
  simp only [Real.norm_eq_abs] at this
  calc _ ≤ _ := this
    _ = _ := by ring

def Sy {ι : Type*} (E : Set (Euc d)) (δ r : ℝ) (f : ι → Euc d → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ θ ∈ E, ∀ η, ‖η - θ‖ ≤ δ * J θ →
    |f i η| ≤ C * J θ ^ r ∧ |f i η - f i θ| ≤ C * (‖η - θ‖ * J θ ^ (r-1))

theorem Sy.mul {ι : Type*} {E : Set (Euc d)} {δ r t : ℝ} (hδ : 0 ≤ δ) {f g : ι → Euc d → ℝ}
    (hf : Sy E δ r f) (hg : Sy E δ t g) : Sy E δ (r+t) (fun i θ => f i θ * g i θ) := by
  obtain ⟨C, hC0, hC⟩ := hf
  obtain ⟨D, hD0, hD⟩ := hg
  refine ⟨2 * C * D, by positivity, fun i θ hθ η h => ?_⟩
  obtain ⟨a1, a2⟩ := hC i θ hθ η h
  obtain ⟨b1, b2⟩ := hD i θ hθ η h
  have hself : ‖θ - θ‖ ≤ δ * J θ := by simpa using mul_nonneg hδ (J_pos θ).le
  have b3 := (hD i θ hθ θ hself).1
  have jp := J_pos θ
  have e1 : J θ ^ (r + t) = J θ ^ r * J θ ^ t := Real.rpow_add jp _ _
  have e2 : J θ ^ (r + t - 1) = J θ ^ r * J θ ^ (t - 1) := by rw [← Real.rpow_add jp]; congr 1; ring
  have e3 : J θ ^ (r + t - 1) = J θ ^ (r - 1) * J θ ^ t := by rw [← Real.rpow_add jp]; congr 1; ring
  have p1 := Real.rpow_nonneg jp.le r
  have p2 := Real.rpow_nonneg jp.le t
  constructor
  · rw [abs_mul, e1]
    calc _ ≤ (C * J θ ^ r) * (D * J θ ^ t) := mul_le_mul a1 b1 (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        have : 0 ≤ C * D * (J θ ^ r * J θ ^ t) := by positivity
        nlinarith
  · have : f i η * g i η - f i θ * g i θ = f i η * (g i η - g i θ) + (f i η - f i θ) * g i θ := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ (C * J θ ^ r) * (D * (‖η - θ‖ * J θ ^ (t-1))) + (C * (‖η - θ‖ * J θ ^ (r-1))) * (D * J θ ^ t) :=
          add_le_add (mul_le_mul a1 b2 (abs_nonneg _) (by positivity))
            (mul_le_mul a2 b3 (abs_nonneg _) (by positivity))
      _ = C * D * (‖η - θ‖ * (J θ ^ r * J θ ^ (t-1))) + C * D * (‖η - θ‖ * (J θ ^ (r-1) * J θ ^ t)) := by ring
      _ = _ := by rw [← e2, ← e3]; ring

noncomputable def mm {n : ℕ} (e : Euc n) (ρ s : ℝ) (ζ : Euc n) : ℝ :=
  J ζ ^ (s-2) * max 0 (ρ/2 * ‖ζ‖ - ‖ζ - ‖ζ‖ • e‖)

noncomputable def Me {n : ℕ} (e : Euc n) (ρ s ε : ℝ) (θ : Euc (n+1)) : ℝ :=
  mm e ρ s (sp θ) * Real.exp (-(ε * (1 + ‖θ‖ ^ 2)))

theorem mm_nonneg {n : ℕ} (e : Euc n) (ρ s : ℝ) (ζ : Euc n) : 0 ≤ mm e ρ s ζ :=
  mul_nonneg (Real.rpow_nonneg (J_pos _).le _) (le_max_left _ _)

theorem mm_supp {n : ℕ} {e : Euc n} {ρ s : ℝ} {ζ : Euc n} (h : ζ ∉ cone e (ρ/2)) : mm e ρ s ζ = 0 := by
  have : max 0 (ρ/2 * ‖ζ‖ - ‖ζ - ‖ζ‖ • e‖) = 0 := by
    apply max_eq_left
    simp only [cone, mem_ofPred_eq, not_lt] at h; linarith
  rw [mm, this, mul_zero]

theorem mm_le {n : ℕ} {e : Euc n} {ρ s : ℝ} (hρ1 : ρ ≤ 1) (ζ : Euc n) : mm e ρ s ζ ≤ J ζ ^ (s-1) := by
  have h1 : max 0 (ρ/2 * ‖ζ‖ - ‖ζ - ‖ζ‖ • e‖) ≤ J ζ := by
    refine max_le (J_pos _).le ?_
    unfold J; nlinarith [norm_nonneg ζ, norm_nonneg (ζ - ‖ζ‖ • e)]
  have h2 : J ζ ^ (s-1) = J ζ ^ (s-2) * J ζ := by
    rw [← Real.rpow_add_one (J_pos ζ).ne']; congr 1; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (J_pos _).le _)

theorem mm_cont {n : ℕ} (e : Euc n) (ρ s : ℝ) : Continuous (mm e ρ s) := by
  unfold mm
  refine (J_cont.rpow_const fun x => Or.inl (J_pos x).ne').mul ?_
  fun_prop

theorem Me_cont {n : ℕ} (e : Euc n) (ρ s ε : ℝ) : Continuous (Me e ρ s ε) := by
  unfold Me
  exact ((mm_cont e ρ s).comp sp_cont).mul (by fun_prop)

theorem J_sp {n : ℕ} (θ : Euc (n+1)) : J (sp θ) ≤ J θ := by unfold J; linarith [sp_le θ]

theorem mm_pow {n : ℕ} {e : Euc n} {ρ s : ℝ} (hρ1 : ρ ≤ 1) {S : ℕ} (hS : |s| ≤ S) (ζ : Euc n) :
    mm e ρ s ζ ≤ J ζ ^ S := by
  refine (mm_le hρ1 ζ).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (J_one _) (by linarith [le_abs_self s])

theorem Me_crude {n : ℕ} {e : Euc n} {ρ s ε : ℝ} (hε : 0 ≤ ε) (hρ1 : ρ ≤ 1) {S : ℕ} (hS : |s| ≤ S)
    (η : Euc (n+1)) (i j : Fin (n+1)) : |η i * η j * Me e ρ s ε η| ≤ J η ^ (S+2) := by
  have h1 : ∀ i, |η i| ≤ J η := fun i => by
    have := PiLp.norm_apply_le η i
    rw [Real.norm_eq_abs] at this; unfold J; linarith
  have h2 : |Me e ρ s ε η| ≤ J η ^ S := by
    unfold Me
    rw [abs_mul, abs_of_nonneg (mm_nonneg _ _ _ _), abs_of_pos (Real.exp_pos _)]
    have a1 : Real.exp (-(ε * (1 + ‖η‖ ^ 2))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ ε * (1 + ‖η‖ ^ 2) := by positivity
      linarith)
    have a2 := (mm_pow (e := e) hρ1 hS (sp η)).trans (pow_le_pow_left₀ (J_pos _).le (J_sp η) S)
    calc _ ≤ J η ^ S * 1 := mul_le_mul a2 a1 (Real.exp_pos _).le (by have := J_pos η; positivity)
      _ = _ := mul_one _
  rw [abs_mul, abs_mul]
  calc _ ≤ J η * J η * J η ^ S := by
        have := J_pos η
        gcongr
        · exact h1 i
        · exact h1 j
    _ = _ := by ring

theorem comm_near {n : ℕ} {e : Euc n} (he : ‖e‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (s : ℝ) {C0 : ℝ}
    (hC0 : 0 ≤ C0) : ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ i j, ∀ θ η : Euc (n+1),
      |θ 0| ≤ C0 * ‖sp θ‖ → ‖η - θ‖ ≤ δ * J θ →
      |η i * η j * Me e ρ s ε η - θ i * θ j * Me e ρ s ε θ| ≤ C * (‖η - θ‖ * J θ ^ s) := by
  set c := (1 + C0)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set δ := c / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  let E : Set (Euc (n+1)) := {θ | |θ 0| ≤ C0 * ‖sp θ‖}
  have hE : ∀ θ ∈ E, c * J θ ≤ J (sp θ) := fun θ hθ => by
    have h1 := le_sp θ
    have h2 : |θ 0| ≤ C0 * ‖sp θ‖ := hθ
    rw [hc, inv_mul_le_iff₀ (by positivity)]
    unfold J; nlinarith [norm_nonneg (sp θ)]
  have hnear : ∀ θ ∈ E, ∀ η, ‖η - θ‖ ≤ δ * J θ → (3/4) * J (sp θ) ≤ J (sp η) ∧ J (sp η) ≤ (5/4) * J (sp θ) ∧
      |J (sp η) - J (sp θ)| ≤ ‖η - θ‖ := fun θ hθ η h => by
    have h1 : |J (sp η) - J (sp θ)| ≤ ‖η - θ‖ := by
      have := abs_norm_sub_norm_le (sp η) (sp θ)
      rw [← sp_sub] at this
      unfold J; rw [add_sub_add_left_eq_sub]
      exact this.trans (sp_le _)
    have h2 := hE θ hθ
    have h3 := abs_le.1 (h1.trans h)
    refine ⟨?_, ?_, h1⟩ <;> rw [hδ] at h3 <;> linarith [h3.1, h3.2]
  let ι := {ε : ℝ // 0 ≤ ε} × Fin (n+1) × Fin (n+1)
  have hJη : ∀ θ η : Euc (n+1), ‖η - θ‖ ≤ δ * J θ → ‖η‖ ≤ 2 * J θ := fun θ η h => by
    have := norm_le_norm_sub_add η θ
    have h2 := J_pos θ
    have : ‖θ‖ ≤ J θ := by unfold J; linarith
    have : δ * J θ ≤ 1 * J θ := by gcongr; rw [hδ]; linarith
    linarith
  have s1 : ∀ g : ι → Fin (n+1), Sy E δ 1 (fun (q : ι) θ => θ (g q)) := fun g => by
    refine ⟨2, by norm_num, fun q θ _ η h => ⟨?_, ?_⟩⟩
    · have := PiLp.norm_apply_le η (g q)
      rw [Real.norm_eq_abs] at this
      rw [Real.rpow_one]; exact this.trans (hJη θ η h)
    · have := PiLp.norm_apply_le (η - θ) (g q)
      rw [Real.norm_eq_abs, PiLp.sub_apply] at this
      simp only [sub_self, Real.rpow_zero, mul_one]
      linarith [norm_nonneg (η - θ)]
  have s2 : Sy E δ (s-2) (fun (_ : ι) θ => J (sp θ) ^ (s-2)) := by
    obtain ⟨A, hA0, hA⟩ := pw (s-2) (a := 3/4) (b := 5/4) (by norm_num) (by norm_num)
    obtain ⟨B, hB0, hB⟩ := pw_diff (s-2) (a := 3/4) (b := 5/4) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨A1, hA10, hA1⟩ := pw (s-2) (a := c) (b := 1) hc0 hc1
    obtain ⟨A2, hA20, hA2⟩ := pw (s-2-1) (a := c) (b := 1) hc0 hc1
    refine ⟨A * A1 + B * A2, by positivity, fun q θ hθ η h => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hnear θ hθ η h
    have k1 := hA1 _ _ (J_pos θ) (hE θ hθ) (by rw [one_mul]; exact J_sp θ)
    have k2 := hA2 _ _ (J_pos θ) (hE θ hθ) (by rw [one_mul]; exact J_sp θ)
    have q1 := Real.rpow_nonneg (J_pos θ).le (s-2)
    have q2 := Real.rpow_nonneg (J_pos θ).le (s-2-1)
    constructor
    · rw [abs_of_nonneg (Real.rpow_nonneg (J_pos _).le _)]
      calc _ ≤ A * (A1 * J θ ^ (s-2)) := (hA _ _ (J_pos _) h1 h2).trans (by gcongr)
        _ ≤ _ := by
          have : 0 ≤ B * A2 * J θ ^ (s-2) := by positivity
          linarith
    · calc _ ≤ B * (‖η - θ‖ * (A2 * J θ ^ (s-2-1))) := (hB _ _ (J_pos _) h1 h2).trans (by have := J_pos (sp θ); gcongr)
        _ ≤ _ := by
          have : 0 ≤ A * A1 * (‖η - θ‖ * J θ ^ (s-2-1)) := by positivity
          linarith
  have s3 : Sy E δ 1 (fun (_ : ι) θ => max 0 (ρ/2 * ‖sp θ‖ - ‖sp θ - ‖sp θ‖ • e‖)) := by
    refine ⟨3, by norm_num, fun q θ hθ η h => ⟨?_, ?_⟩⟩
    · rw [abs_of_nonneg (le_max_left _ _), Real.rpow_one]
      have := hJη θ η h
      have := sp_le η
      refine max_le (by linarith [J_pos θ]) ?_
      nlinarith [norm_nonneg (sp η), norm_nonneg (sp η - ‖sp η‖ • e), J_pos θ]
    · simp only [sub_self, Real.rpow_zero, mul_one]
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have a1 : ‖sp η - sp θ‖ ≤ ‖η - θ‖ := by rw [← sp_sub]; exact sp_le _
      have a2 := (abs_norm_sub_norm_le (sp η) (sp θ)).trans a1
      have a3 : |‖sp η - ‖sp η‖ • e‖ - ‖sp θ - ‖sp θ‖ • e‖| ≤ 2 * ‖η - θ‖ := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        have : sp η - ‖sp η‖ • e - (sp θ - ‖sp θ‖ • e) = (sp η - sp θ) - (‖sp η‖ - ‖sp θ‖) • e := by module
        rw [this]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, he, mul_one, Real.norm_eq_abs]; linarith
      rw [abs_le] at a2 a3 ⊢
      constructor <;> nlinarith [norm_nonneg (η - θ)]
  have s4 : Sy E δ 0 (fun (q : ι) θ => Real.exp (-(q.1.1 * (1 + ‖θ‖ ^ 2)))) := by
    refine ⟨100, by norm_num, fun q θ hθ η h => ⟨?_, ?_⟩⟩
    · rw [abs_of_pos (Real.exp_pos _), Real.rpow_zero, mul_one]
      have : Real.exp (-(q.1.1 * (1 + ‖η‖ ^ 2))) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ q.1.1 * (1 + ‖η‖ ^ 2) := mul_nonneg q.1.2 (by positivity)
        linarith)
      linarith
    · set ε := q.1.1
      have hε : 0 ≤ ε := q.1.2
      have jp := J_pos θ
      have b0 : J θ ^ 2 ≤ 2 * (1 + ‖θ‖ ^ 2) := by unfold J; nlinarith [sq_nonneg (1 - ‖θ‖)]
      have b1 : ‖θ‖ - ‖η‖ ≤ J θ / 4 := by
        have h1 := norm_sub_norm_le θ η
        rw [norm_sub_rev] at h1
        have : δ * J θ ≤ J θ / 4 := by rw [hδ]; nlinarith
        linarith
      -- general exponential difference
      have ex : ∀ a b m : ℝ, 0 < m → m ≤ a → m ≤ b → |Real.exp (-(ε * a)) - Real.exp (-(ε * b))| ≤ |a - b| / m := by
        have half : ∀ a b m : ℝ, 0 < m → m ≤ a → a ≤ b →
            |Real.exp (-(ε * a)) - Real.exp (-(ε * b))| ≤ |a - b| / m := by
          intro a b m hm hma hab
          have e1 : Real.exp (-(ε * b)) = Real.exp (-(ε * a)) * Real.exp (-(ε * (b - a))) := by
            rw [← Real.exp_add]; congr 1; ring
          have e2 : 1 - ε * (b - a) ≤ Real.exp (-(ε * (b - a))) := by
            have := Real.add_one_le_exp (-(ε * (b - a))); linarith
          have e3 : Real.exp (-(ε * (b - a))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
          have e4 : Real.exp (-(ε * a)) * (ε * a) ≤ 1 := by
            have h1 := Real.add_one_le_exp (ε * a)
            have h2 : Real.exp (-(ε * a)) * Real.exp (ε * a) = 1 := by rw [← Real.exp_add]; simp
            nlinarith [Real.exp_pos (-(ε * a))]
          have p := Real.exp_pos (-(ε * a))
          rw [e1, abs_of_nonneg (by nlinarith), abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ b - a),
            le_div_iff₀ hm]
          have h5 : Real.exp (-(ε * a)) - Real.exp (-(ε * a)) * Real.exp (-(ε * (b - a)))
              ≤ Real.exp (-(ε * a)) * (ε * (b - a)) := by nlinarith
          have h6 : Real.exp (-(ε * a)) * (ε * m) ≤ 1 := by
            refine le_trans ?_ e4; gcongr
          calc _ ≤ Real.exp (-(ε * a)) * (ε * (b - a)) * m := mul_le_mul_of_nonneg_right h5 hm.le
            _ = (Real.exp (-(ε * a)) * (ε * m)) * (b - a) := by ring
            _ ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right h6 (by linarith)
            _ = _ := one_mul _
        intro a b m hm h1 h2
        rcases le_total a b with h | h
        · exact half a b m hm h1 h
        · rw [abs_sub_comm, abs_sub_comm a b]; exact half b a m hm h2 h
      have hmη : J θ ^ 2 / 16 ≤ 1 + ‖η‖ ^ 2 := by
        have h1 : 3/4 * J θ ≤ 1 + ‖η‖ := by
          have : J θ = 1 + ‖θ‖ := rfl
          linarith
        have h2 : (3/4 * J θ) ^ 2 ≤ (1 + ‖η‖) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        nlinarith [sq_nonneg (1 - ‖η‖)]
      have hd := ex (1 + ‖η‖ ^ 2) (1 + ‖θ‖ ^ 2) (J θ ^ 2 / 16) (by positivity) hmη (by nlinarith)
      refine hd.trans ?_
      have h1 : |1 + ‖η‖ ^ 2 - (1 + ‖θ‖ ^ 2)| ≤ ‖η - θ‖ * (3 * J θ) := by
        have : 1 + ‖η‖ ^ 2 - (1 + ‖θ‖ ^ 2) = (‖η‖ - ‖θ‖) * (‖η‖ + ‖θ‖) := by ring
        rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖η‖ + ‖θ‖)]
        refine mul_le_mul (abs_norm_sub_norm_le _ _) ?_ (by positivity) (norm_nonneg _)
        have : ‖θ‖ ≤ J θ := by unfold J; linarith
        linarith [hJη θ η h]
      rw [div_le_iff₀ (by positivity), zero_sub, Real.rpow_neg_one]
      refine h1.trans ?_
      have : 100 * (‖η - θ‖ * (J θ)⁻¹) * (J θ ^ 2 / 16) = (100/16) * (‖η - θ‖ * J θ) := by field_simp
      rw [this]
      have := mul_nonneg (norm_nonneg (η - θ)) jp.le
      linarith
  obtain ⟨C, hC, h⟩ := (((s1 fun q => q.2.1).mul hδ0.le (s1 fun q => q.2.2)).mul hδ0.le
    ((s2.mul hδ0.le s3).mul hδ0.le s4))
  refine ⟨δ, C, hδ0, by rw [hδ]; linarith, hC, fun ε hε i j θ η hθ hη => ?_⟩
  have := (h (⟨ε, hε⟩, i, j) θ hθ η hη).2
  have e1 : (1 + 1 + (s - 2 + 1 + 0) - 1 : ℝ) = s := by ring
  rw [e1] at this
  exact this

/-! ### the uniform estimate -/

theorem gauss_rap {ε : ℝ} (hε : 0 < ε) :
    Rap (fun θ : Euc d => ((Real.exp (-(ε * (1 + ‖θ‖ ^ 2))) : ℝ) : ℂ)) := by
  refine ⟨by fun_prop, fun k => ⟨(2/ε) ^ k * k.factorial, by positivity, fun v => ?_⟩⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  set y := ε * (1 + ‖v‖ ^ 2) with hy
  have hy0 : 0 < y := by positivity
  have h1 := Real.pow_div_factorial_le_exp y hy0.le k
  have h2 : (1 + ‖v‖) ^ k ≤ (2/ε) ^ k * y ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [hy]; field_simp; nlinarith [sq_nonneg (1 - ‖v‖), norm_nonneg v]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ (by positivity)] at h1
  calc _ ≤ (2/ε) ^ k * y ^ k := h2
    _ ≤ (2/ε) ^ k * (Real.exp y * k.factorial) := by gcongr
    _ = _ := by ring

theorem G_rap {n : ℕ} {e : Euc n} {ρ s ε : ℝ} (hε : 0 < ε) (hρ1 : ρ ≤ 1) {F : Euc (n+1) → ℂ}
    (hF : Continuous F) {m : ℕ} {CF : ℝ} (hCF : 0 ≤ CF) (hFb : ∀ θ, ‖F θ‖ ≤ CF * J θ ^ m) :
    Rap (fun θ => ((Me e ρ s ε θ : ℝ) : ℂ) * F θ) := by
  obtain ⟨S, hS⟩ := exists_nat_ge |s|
  have h := (gauss_rap (d := n+1) hε).mul (p := fun θ => ((mm e ρ s (sp θ) : ℝ) : ℂ) * F θ)
    ((Complex.continuous_ofReal.comp ((mm_cont e ρ s).comp sp_cont)).mul hF) (C := CF) (l := S + m) hCF
    (fun θ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mm_nonneg _ _ _ _)]
      have h1 := (mm_pow (e := e) hρ1 hS (sp θ)).trans (pow_le_pow_left₀ (J_pos _).le (J_sp θ) S)
      have := J_pos θ
      calc _ ≤ J θ ^ S * (CF * J θ ^ m) := mul_le_mul h1 (hFb θ) (norm_nonneg _) (by positivity)
        _ = _ := by unfold J; ring)
  convert h using 2 with θ
  unfold Me; push_cast; ring

open scoped FourierTransform in
theorem fcoef {g : Euc d → ℂ} (hg : IsTestFun d g) :
    ∃ κ : Euc d → ℂ, Rap κ ∧ ContDiff ℝ ∞ κ ∧ ∀ y, g y = W κ y := by
  let f : SchwartzMap (Euc d) ℂ := hg.2.toSchwartzMap hg.1
  have hf : ∀ x, f x = g x := fun x => rfl
  set R : ℝ := 2 * Real.pi with hR
  have hR0 : 0 < R := by have := Real.pi_pos; positivity
  let c : ℂ := ((|(R ^ Module.finrank ℝ (Euc d))⁻¹| : ℝ) : ℂ)
  have hsm : ContDiff ℝ ∞ (fun v : Euc d => c * (𝓕 f) (R⁻¹ • v)) :=
    contDiff_const.mul (((𝓕 f).smooth ⊤).comp (contDiff_const_smul _))
  refine ⟨fun v => c * (𝓕 f) (R⁻¹ • v), ⟨hsm.continuous, fun k => ?_⟩, hsm, fun y => ?_⟩
  · obtain ⟨C, -, hC⟩ := (𝓕 f).decay k 0
    obtain ⟨D, -, hD⟩ := (𝓕 f).decay 0 0
    have hR1 : 1 ≤ R := by rw [hR]; linarith [Real.pi_gt_three]
    simp only [norm_iteratedFDeriv_zero] at hC hD
    have hC0 : 0 ≤ C := (by positivity : 0 ≤ ‖(0 : Euc d)‖ ^ k * ‖(𝓕 f) 0‖).trans (hC 0)
    have hD0 : 0 ≤ D := (by positivity : 0 ≤ ‖(0 : Euc d)‖ ^ 0 * ‖(𝓕 f) 0‖).trans (hD 0)
    refine ⟨‖c‖ * (R ^ k * (2 ^ k * (C + D))), by positivity, fun v => ?_⟩
    set x := R⁻¹ • v with hx
    have hxv : ‖v‖ = R * ‖x‖ := by
      rw [hx, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]; field_simp
    have h1 : (1 + ‖v‖) ^ k ≤ R ^ k * (2 ^ k * (1 + ‖x‖ ^ k)) := by
      calc (1 + ‖v‖) ^ k ≤ (R * (1 + ‖x‖)) ^ k := by
            refine pow_le_pow_left₀ (by positivity) ?_ _; rw [hxv]; nlinarith
        _ = R ^ k * (1 + ‖x‖) ^ k := mul_pow _ _ _
        _ ≤ _ := by
            gcongr
            rcases le_total ‖x‖ 1 with h | h
            · calc (1 + ‖x‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
                _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg x) k])
            · calc (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
                _ = 2 ^ k * ‖x‖ ^ k := mul_pow _ _ _
                _ ≤ _ := by gcongr; linarith
    have h2 := hC x
    have h3 := hD x
    rw [pow_zero, one_mul] at h3
    rw [norm_mul]
    calc _ ≤ (R ^ k * (2 ^ k * (1 + ‖x‖ ^ k))) * (‖c‖ * ‖(𝓕 f) x‖) := by gcongr
      _ = ‖c‖ * (R ^ k * (2 ^ k * (‖x‖ ^ k * ‖(𝓕 f) x‖ + ‖(𝓕 f) x‖))) := by ring
      _ ≤ _ := by gcongr
  · have h1 : g y = ∫ w, (𝓕 f) w * ch (-(R • w)) y := by
      have h2 : f y = (𝓕⁻ (𝓕 f)) y := by rw [FourierTransform.fourierInv_fourier_eq]
      rw [← hf, h2, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [ch, Real.fourierChar_apply, Circle.smul_def, smul_eq_mul]
      rw [mul_comm]
      congr 2
      simp only [inner_neg_right, inner_smul_right, real_inner_comm, hR]
      push_cast; ring
    rw [h1]
    have h3 := Measure.integral_comp_smul (volume : Measure (Euc d))
      (fun v => (𝓕 f) (R⁻¹ • v) * ch (-v) y) R
    have h4 : ∀ x : Euc d, R⁻¹ • R • x = x := fun x => by rw [smul_smul, inv_mul_cancel₀ hR0.ne', one_smul]
    simp only [h4] at h3
    rw [h3]
    unfold W
    rw [Complex.real_smul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [c]; ring

theorem sq_add_le (a b : ENNReal) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
  norm_num at this
  rwa [mul_add] at this

def E1 {n : ℕ} (e : Euc n) (ρ C0 : ℝ) : Set (Euc (n+1)) := {θ | sp θ ∈ cone e ρ ∧ |θ 0| < C0 * ‖sp θ‖}

theorem E1_open {n : ℕ} (e : Euc n) (ρ C0 : ℝ) : IsOpen (E1 e ρ C0) := by
  have h1 : Continuous (fun θ : Euc (n+1) => |θ 0|) := by fun_prop
  have h2 : Continuous (fun θ : Euc (n+1) => C0 * ‖sp θ‖) := continuous_const.mul (continuous_norm.comp sp_cont)
  exact ((cone_open e ρ).preimage sp_cont).inter (isOpen_lt h1 h2)

noncomputable def gg {n : ℕ} (e : Euc n) (ρ C0 s : ℝ) (F : Euc (n+1) → ℂ) (θ : Euc (n+1)) : ENNReal :=
  (E1 e ρ C0).indicator (fun θ => ENNReal.ofReal (J θ ^ s) * ‖F θ‖ₑ) θ + kk θ

theorem kk_le_one (v : Euc d) : kk v ≤ 1 := by
  unfold kk
  rw [ENNReal.ofReal_le_one]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (J_one v))

theorem gg_meas {n : ℕ} (e : Euc n) (ρ C0 s : ℝ) {F : Euc (n+1) → ℂ} (hF : Continuous F) :
    Measurable (gg e ρ C0 s F) :=
  (((J_cont.measurable.pow_const s).ennreal_ofReal.mul hF.measurable.enorm).indicator
    (E1_open e ρ C0).measurableSet).add kk_meas

theorem gg_sq {n : ℕ} (e : Euc n) (ρ C0 s : ℝ) {F : Euc (n+1) → ℂ} (hF : Continuous F)
    (h : ∫⁻ θ in E1 e ρ C0, (ENNReal.ofReal (J θ ^ s) * ‖F θ‖ₑ) ^ 2 ≠ ⊤) :
    ∫⁻ θ, gg e ρ C0 s F θ ^ 2 ≠ ⊤ := by
  have mo := (E1_open e ρ C0).measurableSet
  set g1 := (E1 e ρ C0).indicator (fun θ => ENNReal.ofReal (J θ ^ s) * ‖F θ‖ₑ) with hg1
  have hm : Measurable g1 := ((J_cont.measurable.pow_const s).ennreal_ofReal.mul hF.measurable.enorm).indicator mo
  have h1 : ∫⁻ θ, g1 θ ^ 2 ≠ ⊤ := by
    have : ∀ θ, g1 θ ^ 2 = (E1 e ρ C0).indicator (fun θ => (ENNReal.ofReal (J θ ^ s) * ‖F θ‖ₑ) ^ 2) θ := fun θ => by
      by_cases h : θ ∈ E1 e ρ C0 <;> simp [g1, h]
    simp only [this]
    rwa [lintegral_indicator mo]
  have h2 : ∀ θ, gg e ρ C0 s F θ ^ 2 ≤ 2 * g1 θ ^ 2 + 2 * kk θ := fun θ => by
    have a2 : kk θ ^ 2 ≤ kk θ := by rw [pow_two]; exact mul_le_of_le_one_left' (kk_le_one θ)
    exact (sq_add_le _ _).trans (add_le_add le_rfl (mul_le_mul_right a2 2))
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h2)
  rw [lintegral_add_left ((hm.pow_const 2).const_mul 2), lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num)]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) h1, ENNReal.mul_ne_top (by norm_num) kk_int⟩

theorem cone_mono {e : Euc d} {ρ : ℝ} {v : Euc d} (hv : v ∈ cone e (ρ/2)) (hρ : 0 < ρ) : v ∈ cone e ρ := by
  simp only [cone, mem_ofPred_eq] at hv ⊢
  nlinarith [norm_nonneg v]

/-- `|M_ε(η) η_k F(η)| ≤ C g(η)` -/
theorem Me_bound {n : ℕ} {e : Euc n} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (s : ℝ) {C0 : ℝ}
    (hC0 : 0 ≤ C0) {F : Euc (n+1) → ℂ}
    (hD : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, C0 * ‖sp θ‖ ≤ |θ 0| → J θ ^ N * ‖F θ‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ θ, ∀ x : ℝ, |x| ≤ J θ →
      ‖((Me e ρ s ε θ : ℝ) : ℂ) * (x * F θ)‖ₑ ≤ ENNReal.ofReal C * gg e ρ C0 s F θ := by
  obtain ⟨S, hS⟩ := exists_nat_ge |s|
  obtain ⟨D, hD0, hD⟩ := hD (S + 1 + (n+1+1))
  obtain ⟨B, hB0, hB⟩ := pw (s-1) (a := (1+C0)⁻¹) (b := 1) (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  refine ⟨B + D, by positivity, fun ε hε θ x hx => ?_⟩
  have hexp : Real.exp (-(ε * (1 + ‖θ‖ ^ 2))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ ε * (1 + ‖θ‖ ^ 2) := by positivity
      linarith)
  have hM0 : 0 ≤ Me e ρ s ε θ := mul_nonneg (mm_nonneg _ _ _ _) (Real.exp_pos _).le
  have hM1 : Me e ρ s ε θ ≤ mm e ρ s (sp θ) := mul_le_of_le_one_right (mm_nonneg _ _ _ _) hexp
  have jp := J_pos θ
  by_cases h0 : Me e ρ s ε θ = 0
  · rw [h0]; simp
  have hsup : sp θ ∈ cone e (ρ/2) := by
    by_contra h; exact h0 (by rw [Me, mm_supp h, zero_mul])
  have hsup1 := cone_mono hsup hρ
  have hn : ‖((Me e ρ s ε θ : ℝ) : ℂ) * (x * F θ)‖ = Me e ρ s ε θ * (|x| * ‖F θ‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hM0, Real.norm_eq_abs]
  rw [← ofReal_norm, hn]
  by_cases h1 : |θ 0| < C0 * ‖sp θ‖
  · have hE : θ ∈ E1 e ρ C0 := ⟨hsup1, h1⟩
    have hj : (1+C0)⁻¹ * J θ ≤ J (sp θ) := by
      rw [inv_mul_le_iff₀ (by positivity)]
      have := le_sp θ
      unfold J; nlinarith [norm_nonneg (sp θ)]
    have h2 := hB _ _ jp hj (by rw [one_mul]; exact J_sp θ)
    have h3 : Me e ρ s ε θ * (|x| * ‖F θ‖) ≤ (B + D) * (J θ ^ s * ‖F θ‖) := by
      calc _ ≤ (B * J θ ^ (s-1)) * (J θ * ‖F θ‖) := by
            have := (hM1.trans (mm_le hρ1 (sp θ))).trans h2
            gcongr
        _ = B * ((J θ ^ (s-1) * J θ) * ‖F θ‖) := by ring
        _ = B * (J θ ^ s * ‖F θ‖) := by rw [← Real.rpow_add_one jp.ne']; congr 3; ring
        _ ≤ _ := by gcongr; linarith
    refine (ENNReal.ofReal_le_ofReal h3).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm]
    gcongr
    simp [gg, hE]
  · have h2 := hD θ (not_lt.1 h1)
    have h3 : Me e ρ s ε θ * (|x| * ‖F θ‖) ≤ (B + D) * (J θ ^ (n+1+1))⁻¹ := by
      have a1 := (hM1.trans (mm_pow hρ1 hS (sp θ))).trans (pow_le_pow_left₀ (J_pos _).le (J_sp θ) S)
      have a2 : Me e ρ s ε θ * (|x| * ‖F θ‖) ≤ D * (J θ ^ (n+1+1))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        calc _ ≤ (J θ ^ S * (J θ * ‖F θ‖)) * J θ ^ (n+1+1) := by gcongr
          _ = J θ ^ (S + 1 + (n+1+1)) * ‖F θ‖ := by ring
          _ ≤ D := h2
      refine a2.trans ?_
      gcongr; linarith
    refine (ENNReal.ofReal_le_ofReal h3).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact le_add_self

/-- the commutator kernel is controlled by `kk (η-θ) * g θ` -/
theorem comm_bound {n : ℕ} {e : Euc n} (he : ‖e‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (s : ℝ) {C0 : ℝ}
    (hC0 : 0 ≤ C0) {F : Euc (n+1) → ℂ} {m : ℕ} {CF : ℝ} (hCF : 0 ≤ CF) (hFb : ∀ θ, ‖F θ‖ ≤ CF * J θ ^ m)
    (hD : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, C0 * ‖sp θ‖ ≤ |θ 0| → J θ ^ N * ‖F θ‖ ≤ C)
    {κ : Euc (n+1) → ℂ} (hκ : Rap κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ η θ, ∀ i j,
      ‖κ (η - θ) * (((η i * η j * Me e ρ s ε η - θ i * θ j * Me e ρ s ε θ : ℝ) : ℂ) * F θ)‖ₑ
        ≤ ENNReal.ofReal C * (kk (η - θ) * gg e ρ C0 s F θ) := by
  obtain ⟨S, hS⟩ := exists_nat_ge |s|
  obtain ⟨δ, C1, hδ, hδ1, hC10, hnear⟩ := comm_near he hρ hρ1 s hC0
  set P := S + 2 with hP
  set q := n + 1 + 1 with hq
  obtain ⟨D, hD0, hD⟩ := hD (P + q)
  -- crude bound
  have crude : ∀ ε : ℝ, 0 ≤ ε → ∀ η θ : Euc (n+1), ∀ i j,
      |η i * η j * Me e ρ s ε η - θ i * θ j * Me e ρ s ε θ| ≤ 2 * (J (η - θ) ^ P * J θ ^ P) := by
    intro ε hε η θ i j
    have a1 := Me_crude (e := e) hε hρ1 hS η i j
    have a2 := Me_crude (e := e) hε hρ1 hS θ i j
    have a3 : J η ^ P ≤ J (η - θ) ^ P * J θ ^ P := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (J_pos _).le (J_mul η θ) _
    have a4 : J θ ^ P ≤ J (η - θ) ^ P * J θ ^ P :=
      le_mul_of_one_le_left (pow_nonneg (J_pos _).le _) (one_le_pow₀ (J_one _))
    refine (abs_sub _ _).trans ?_
    linarith
  set L := (4 + ρ) / ρ * (1 + C0) + 1 with hL
  have hL0 : 0 ≤ (4 + ρ) / ρ * (1 + C0) := by positivity
  have hL1 : 1 ≤ L := by linarith
  set B := C1 + 2 * δ⁻¹ ^ (P + S) + 2 * D + 2 * CF * (2 * L) ^ (P + m + q) with hB
  have hB0 : 0 ≤ B := by positivity
  set Q := (P + S) + P + 1 + (P + m + q) + q with hQ
  obtain ⟨K, hK0, hK⟩ := hκ.dec Q
  refine ⟨K * B, by positivity, fun ε hε η θ i j => ?_⟩
  set X := η i * η j * Me e ρ s ε η - θ i * θ j * Me e ρ s ε θ with hX
  have ja := J_one (η - θ)
  have jp := J_pos (η - θ)
  have jt := J_pos θ
  have jt1 := J_one θ
  -- it suffices to bound `|X| ‖F θ‖` with polynomial loss
  have reduce : ∀ (Y : ℝ) (p : ℕ), 0 ≤ Y → p + q ≤ Q → |X| * ‖F θ‖ ≤ B * (J (η - θ) ^ p * Y) →
      ENNReal.ofReal Y ≤ gg e ρ C0 s F θ →
      ‖κ (η - θ) * ((X : ℂ) * F θ)‖ₑ ≤ ENNReal.ofReal (K * B) * (kk (η - θ) * gg e ρ C0 s F θ) := by
    intro Y p hY hp h1 h2
    have h3 : ‖κ (η - θ)‖ ≤ K * (J (η - θ) ^ Q)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact hK _
    have h4 : ‖κ (η - θ) * ((X : ℂ) * F θ)‖ ≤ K * B * ((J (η - θ) ^ q)⁻¹ * Y) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (K * (J (η - θ) ^ Q)⁻¹) * (B * (J (η - θ) ^ p * Y)) :=
            mul_le_mul h3 h1 (by positivity) (by positivity)
        _ = K * B * Y * (J (η - θ) ^ p * (J (η - θ) ^ Q)⁻¹) := by ring
        _ ≤ K * B * Y * (J (η - θ) ^ q)⁻¹ := by
            gcongr
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
            exact pow_le_pow_right₀ ja hp
        _ = _ := by ring
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal h4).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K * B), ENNReal.ofReal_mul (by positivity : 0 ≤ (J (η - θ) ^ q)⁻¹)]
    have hk : ENNReal.ofReal ((J (η - θ) ^ q)⁻¹) = kk (η - θ) := rfl
    rw [hk]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h2)
  have hkk : ENNReal.ofReal ((J θ ^ q)⁻¹) ≤ gg e ρ C0 s F θ := le_add_self
  by_cases hd : C0 * ‖sp θ‖ ≤ |θ 0|
  · refine reduce ((J θ ^ q)⁻¹) P (by positivity) (by omega) ?_ hkk
    have h1 := hD θ hd
    have h2 : J θ ^ P * ‖F θ‖ ≤ D * (J θ ^ q)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc _ = J θ ^ (P + q) * ‖F θ‖ := by ring
        _ ≤ D := h1
    calc _ ≤ 2 * (J (η - θ) ^ P * J θ ^ P) * ‖F θ‖ := by gcongr; exact crude ε hε η θ i j
      _ = 2 * J (η - θ) ^ P * (J θ ^ P * ‖F θ‖) := by ring
      _ ≤ 2 * J (η - θ) ^ P * (D * (J θ ^ q)⁻¹) := by gcongr
      _ = (2 * D) * (J (η - θ) ^ P * (J θ ^ q)⁻¹) := by ring
      _ ≤ _ := by
          gcongr
          rw [hB]
          have : 0 ≤ 2 * δ⁻¹ ^ (P + S) := by positivity
          have : 0 ≤ 2 * CF * (2 * L) ^ (P + m + q) := by positivity
          linarith
  rw [not_le] at hd
  by_cases hc : sp θ ∈ cone e ρ
  · have hE : θ ∈ E1 e ρ C0 := ⟨hc, hd⟩
    refine reduce (J θ ^ s * ‖F θ‖) ((P + S) + P + 1) (by positivity) (by omega) ?_ (by
      rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]; simp [gg, hE])
    have hXb : |X| ≤ B * (J (η - θ) ^ ((P + S) + P + 1) * J θ ^ s) := by
      by_cases hnr : ‖η - θ‖ ≤ δ * J θ
      · have h1 := hnear ε hε i j θ η hd.le hnr
        have h2 : ‖η - θ‖ ≤ J (η - θ) ^ ((P + S) + P + 1) :=
          (by unfold J; linarith : ‖η - θ‖ ≤ J (η - θ)).trans (le_self_pow₀ ja (by omega))
        refine h1.trans ?_
        have : C1 ≤ B := by
          rw [hB]
          have : 0 ≤ 2 * δ⁻¹ ^ (P + S) := by positivity
          have : 0 ≤ 2 * CF * (2 * L) ^ (P + m + q) := by positivity
          linarith
        gcongr
      · rw [not_le] at hnr
        have h1 : J θ ≤ δ⁻¹ * J (η - θ) := by
          rw [← div_eq_inv_mul, le_div_iff₀ hδ]; unfold J at hnr ⊢; linarith
        have h2 : J θ ^ P ≤ (δ⁻¹ * J (η - θ)) ^ (P + S) * J θ ^ s := by
          have e1 : J θ ^ P = J θ ^ ((P:ℝ) - s) * J θ ^ s := by
            rw [← Real.rpow_add jt, ← Real.rpow_natCast]; congr 1; ring
          rw [e1]
          have e2 : J θ ^ ((P:ℝ) - s) ≤ J θ ^ (P + S) := by
            rw [← Real.rpow_natCast]
            refine Real.rpow_le_rpow_of_exponent_le jt1 ?_
            push_cast; linarith [neg_abs_le s]
          gcongr
          exact e2.trans (pow_le_pow_left₀ jt.le h1 _)
        calc _ ≤ 2 * (J (η - θ) ^ P * J θ ^ P) := crude ε hε η θ i j
          _ ≤ 2 * (J (η - θ) ^ P * ((δ⁻¹ * J (η - θ)) ^ (P + S) * J θ ^ s)) := by gcongr
          _ = (2 * δ⁻¹ ^ (P + S)) * (J (η - θ) ^ ((P + S) + P) * J θ ^ s) := by rw [mul_pow]; ring
          _ ≤ _ := by
              have : 2 * δ⁻¹ ^ (P + S) ≤ B := by
                rw [hB]
                have : 0 ≤ 2 * CF * (2 * L) ^ (P + m + q) := by positivity
                linarith
              have h6 : J (η - θ) ^ ((P + S) + P) ≤ J (η - θ) ^ ((P + S) + P + 1) := pow_le_pow_right₀ ja (by omega)
              gcongr
    calc _ ≤ (B * (J (η - θ) ^ ((P + S) + P + 1) * J θ ^ s)) * ‖F θ‖ := by gcongr
      _ = _ := by ring
  · -- θ outside the region
    have hMθ : Me e ρ s ε θ = 0 := by
      rw [Me, mm_supp (fun h => hc (cone_mono h hρ)), zero_mul]
    by_cases hη : sp η ∈ cone e (ρ/2)
    · have hsep := cone_sep he hρ hη hc
      have h1 : ‖θ‖ ≤ (1 + C0) * ‖sp θ‖ := by have := le_sp θ; linarith
      have h2 : ‖sp θ‖ ≤ (4 + ρ) / ρ * ‖η - θ‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]
        refine hsep.trans ?_
        rw [← sp_sub]
        have := sp_le (η - θ)
        gcongr
      have h3 : J θ ≤ 2 * L * J (η - θ) := by
        have h4 : ‖θ‖ ≤ (4 + ρ) / ρ * (1 + C0) * ‖η - θ‖ := by
          calc _ ≤ (1 + C0) * ((4 + ρ) / ρ * ‖η - θ‖) := h1.trans (by gcongr)
            _ = _ := by ring
        unfold J; nlinarith [norm_nonneg (η - θ)]
      refine reduce ((J θ ^ q)⁻¹) (P + (P + m + q)) (by positivity) (by omega) ?_ hkk
      have h5 : J θ ^ P * J θ ^ m ≤ (2 * L * J (η - θ)) ^ (P + m + q) * (J θ ^ q)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add, ← pow_add]
        exact pow_le_pow_left₀ jt.le h3 _
      calc _ ≤ 2 * (J (η - θ) ^ P * J θ ^ P) * (CF * J θ ^ m) := by
            gcongr
            · exact crude ε hε η θ i j
            · exact hFb θ
        _ = 2 * CF * J (η - θ) ^ P * (J θ ^ P * J θ ^ m) := by ring
        _ ≤ 2 * CF * J (η - θ) ^ P * ((2 * L * J (η - θ)) ^ (P + m + q) * (J θ ^ q)⁻¹) := by gcongr
        _ = (2 * CF * (2 * L) ^ (P + m + q)) * (J (η - θ) ^ (P + (P + m + q)) * (J θ ^ q)⁻¹) := by
            rw [mul_pow (2 * L)]; ring
        _ ≤ _ := by
            have : 2 * CF * (2 * L) ^ (P + m + q) ≤ B := by
              rw [hB]
              have : 0 ≤ 2 * δ⁻¹ ^ (P + S) := by positivity
              linarith
            gcongr
    · have hMη : Me e ρ s ε η = 0 := by rw [Me, mm_supp hη, zero_mul]
      have : X = 0 := by rw [hX, hMθ, hMη]; ring
      rw [this]; simp

/-! ### core estimate -/

def L2 (g : Euc d → ENNReal) : Prop := Measurable g ∧ ∫⁻ x, g x ^ 2 ≠ ⊤

theorem L2.add {f g : Euc d → ENNReal} (hf : L2 f) (hg : L2 g) : L2 (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, ne_top_of_le_ne_top ?_ (lintegral_mono fun x => sq_add_le (f x) (g x))⟩
  rw [lintegral_add_left ((hf.1.pow_const 2).const_mul 2), lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num)]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hf.2, ENNReal.mul_ne_top (by norm_num) hg.2⟩

theorem L2.cmul {f : Euc d → ENNReal} (hf : L2 f) (C : ℝ) : L2 (fun x => ENNReal.ofReal C * f x) := by
  refine ⟨hf.1.const_mul _, ?_⟩
  simp only [mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact ENNReal.mul_ne_top (by finiteness) hf.2

theorem L2.sum {ι : Type*} (s : Finset ι) {f : ι → Euc d → ENNReal} (hf : ∀ i, L2 (f i)) :
    L2 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using measurable_const, by simp⟩
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih

theorem W_add {G H : Euc d → ℂ} (hG : Rap G) (hH : Rap H) (z : Euc d) :
    W (fun v => G v + H v) z = W G z + W H z := by
  have i : ∀ {G : Euc d → ℂ}, Rap G → Integrable (fun v => G v * ch (-v) z) := fun {G} h =>
    h.integrable.norm.mono' (h.cont.mul (ch_cont2.comp (continuous_neg.prodMk continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by simp [ch_norm])
  unfold W
  rw [← integral_add (i hG) (i hH)]
  simp only [add_mul]

theorem W_smul (c : ℂ) (G : Euc d → ℂ) (z : Euc d) : W (fun v => c * G v) z = c * W G z := by
  unfold W; rw [← integral_const_mul]; simp only [mul_assoc]

theorem W_sum {ι : Type*} (s : Finset ι) {G : ι → Euc d → ℂ} (h : ∀ i, Rap (G i)) (z : Euc d) :
    W (fun v => ∑ i ∈ s, G i v) z = ∑ i ∈ s, W (G i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W]
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [W_add (h a) (Rap.sum s h), ih]

theorem pd_comp (ℓ : ℂ →L[ℝ] ℝ) {f : Euc d → ℂ} (hf : Differentiable ℝ f) (i : Fin d) (z : Euc d) :
    pd i (fun z => ℓ (f z)) z = ℓ (pderivC i f z) := by
  unfold pd pderivC
  have := (ℓ.hasFDerivAt.comp z (hf z).hasFDerivAt).fderiv
  change fderiv ℝ (fun z => ℓ (f z)) z = _ at this
  rw [this]; rfl

/-- energy estimate for `W G`, one real component -/
theorem energy_l {n : ℕ} {A : Fin (n+1) → Fin (n+1) → Euc (n+1) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ w : Euc (n+1) → ℝ, ContDiff ℝ 2 w →
      Integrable (fun z => ∑ i, pd i w z ^ 2) →
      Integrable (fun z => (∑ i, ∑ j, A i j z * pd i (pd j w) z) ^ 2) →
      ∫⁻ x : Euc n, ENNReal.ofReal (∑ i, pd i w (joinST 0 x) ^ 2) ≤
        ENNReal.ofReal (C * ((∫ z, ∑ i, pd i w z ^ 2) + ∫ z, (∑ i, ∑ j, A i j z * pd i (pd j w) z) ^ 2)))
    (hAc : ∀ i j, Continuous (A i j))
    (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) {G Q : Euc (n+1) → ℂ} (hG : Rap G)
    (hQ : ∀ z, ∑ i, ∑ j, (A i j z : ℂ) * pderivC i (pderivC j (W G)) z = W Q z)
    {U V : ENNReal} (hU : ∀ i, ∫⁻ z, ‖pderivC i (W G) z‖ₑ ^ 2 ≤ U) (hV : ∫⁻ z, ‖W Q z‖ₑ ^ 2 ≤ V)
    (hUt : U ≠ ⊤) (hVt : V ≠ ⊤) (k : Fin (n+1)) :
    ∫⁻ x : Euc n, ENNReal.ofReal (ℓ (pderivC k (W G) (joinST 0 x)) ^ 2) ≤
      ENNReal.ofReal C * ((n+1 : ℕ) * U + V) := by
  have sm := W_smooth 3 hG
  have hd := sm.differentiable (by simp)
  have sm1 : ∀ j, ContDiff ℝ 2 (pderivC j (W G)) := fun j =>
    (sm.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  set w : Euc (n+1) → ℝ := fun z => ℓ (W G z) with hw
  have hwc : ContDiff ℝ 2 w := ℓ.contDiff.comp (sm.of_le (by norm_num))
  have e1 : ∀ i, pd i w = fun z => ℓ (pderivC i (W G) z) := fun i => funext fun z => pd_comp ℓ hd i z
  have e2 : ∀ i j z, pd i (pd j w) z = ℓ (pderivC i (pderivC j (W G)) z) := fun i j z => by
    rw [e1 j]; exact pd_comp ℓ ((sm1 j).differentiable (by simp)) i z
  have e3 : ∀ z, ∑ i, ∑ j, A i j z * pd i (pd j w) z = ℓ (W Q z) := fun z => by
    rw [← hQ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e2, ← Complex.real_smul, map_smul, smul_eq_mul]
  have sqb : ∀ z : ℂ, ENNReal.ofReal (ℓ z ^ 2) ≤ ‖z‖ₑ ^ 2 := fun z => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hℓ z) 2
  have c1 : ∀ i, Continuous (fun z => pd i w z) := fun i => by
    rw [e1 i]; exact ℓ.continuous.comp (sm1 i).continuous
  have L1 : ∫⁻ z, ENNReal.ofReal (∑ i, pd i w z ^ 2) ≤ (n+1 : ℕ) * U := by
    calc _ = ∫⁻ z, ∑ i, ENNReal.ofReal (pd i w z ^ 2) := by
          simp only [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      _ = ∑ i, ∫⁻ z, ENNReal.ofReal (pd i w z ^ 2) :=
          lintegral_finsetSum _ fun i _ => ((c1 i).pow 2).measurable.ennreal_ofReal
      _ ≤ ∑ i : Fin (n+1), U := by
          refine Finset.sum_le_sum fun i _ => (lintegral_mono fun z => ?_).trans (hU i)
          rw [e1 i]; exact sqb _
      _ = _ := by simp
  have c2 : Continuous (fun z => ∑ i, ∑ j, A i j z * pd i (pd j w) z) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hAc i j).mul ?_
    have : pd i (pd j w) = fun z => ℓ (pderivC i (pderivC j (W G)) z) := funext fun z => e2 i j z
    rw [this]
    exact ℓ.continuous.comp ((((sm1 j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous)
  have L2' : ∫⁻ z, ENNReal.ofReal ((∑ i, ∑ j, A i j z * pd i (pd j w) z) ^ 2) ≤ V := by
    refine (lintegral_mono fun z => ?_).trans hV
    rw [e3]; exact sqb _
  have i1 : Integrable (fun z => ∑ i, pd i w z ^ 2) := by
    refine (lintegral_ofReal_ne_top_iff_integrable (continuous_finsetSum _ fun i _ => (c1 i).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => Finset.sum_nonneg fun i _ => sq_nonneg _)).1 ?_
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hUt) L1
  have i2 : Integrable (fun z => (∑ i, ∑ j, A i j z * pd i (pd j w) z) ^ 2) := by
    refine (lintegral_ofReal_ne_top_iff_integrable (c2.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => sq_nonneg _)).1 ?_
    exact ne_top_of_le_ne_top hVt L2'
  have key := hE w hwc i1 i2
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (integral_nonneg fun z => Finset.sum_nonneg fun i _ => sq_nonneg _)
    (integral_nonneg fun z => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall fun z => Finset.sum_nonneg fun i _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal i2 (Filter.Eventually.of_forall fun z => sq_nonneg _)] at key
  refine (lintegral_mono fun x => ?_).trans (key.trans (by gcongr))
  refine ENNReal.ofReal_le_ofReal ?_
  have := Finset.single_le_sum (f := fun i => pd i w (joinST 0 x) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  simp only [e1] at this ⊢
  exact this

theorem core {n : ℕ} {A : Fin (n+1) → Fin (n+1) → Euc (n+1) → ℝ} (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hs : ∀ i j z, A i j z = A j i z) {α : Fin (n+1) → Fin (n+1) → ℝ}
    (hβ : ∀ i j, HasCompactSupport (fun z => A i j z - α i j)) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ z (v : Fin (n+1) → ℝ), c * ∑ i, v i ^ 2 ≤ 2 * (∑ j, A 0 j z * v j) ^ 2
      - A 0 0 z * ∑ i, ∑ j, A i j z * v i * v j)
    {b : Fin (n+1) → Euc (n+1) → ℂ} {cc : Euc (n+1) → ℂ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hcc : ContDiff ℝ ∞ cc)
    {T : (Euc (n+1) → ℂ) → ℂ} (hT : IsDist (n+1) T) {K : Set (Euc (n+1))} (hK : IsCompact K)
    (hP : ∀ ψ, IsTestFun (n+1) ψ → tsupport ψ ⊆ K → T (transposeC A b cc ψ) = 0)
    {φ : Euc (n+1) → ℂ} (hφ : IsTestFun (n+1) φ) (hφK : tsupport φ ⊆ K)
    {e : Euc n} (he : ‖e‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (s : ℝ) {C0 : ℝ} (hC0 : 0 ≤ C0)
    (G1 : ∀ ψ, IsTestFun (n+1) ψ → tsupport ψ ⊆ K → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ θ, C0 * ‖sp θ‖ ≤ |θ 0| → J θ ^ N * ‖Fd T ψ θ‖ ≤ C)
    (G2 : ∀ ψ, IsTestFun (n+1) ψ → tsupport ψ ⊆ K →
      ∫⁻ θ in E1 e ρ C0, (ENNReal.ofReal (J θ ^ s) * ‖Fd T ψ θ‖ₑ) ^ 2 ≠ ⊤) :
    ∃ B : ENNReal, B ≠ ⊤ ∧ ∀ ε : ℝ, 0 < ε → ∀ k, ∫⁻ ζ : Euc n, ‖∫ τ : ℝ,
      Complex.I * ((joinST τ ζ) k : ℂ) * (((Me e ρ s ε (joinST τ ζ) : ℝ) : ℂ) * Fd T φ (joinST τ ζ))‖ₑ ^ 2 ≤ B := by
  -- bounds on coefficients
  have hβs : ∀ i j, ContDiff ℝ ∞ (fun z => A i j z - α i j) := fun i j => (hA i j).sub contDiff_const
  obtain ⟨M, hM0, bA, bA'⟩ : ∃ M : ℝ, 0 ≤ M ∧ (∀ i j z, |A i j z| ≤ M) ∧ (∀ i j k z, |pd i (A j k) z| ≤ M) := by
    have h1 : ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ (∀ z, |A i j z| ≤ B) ∧ ∀ k z, |pd k (A i j) z| ≤ B := fun i j => by
      obtain ⟨B1, hB1⟩ := (hβ i j).exists_bound_of_continuous (hβs i j).continuous
      obtain ⟨B2, hB2⟩ := ((hβ i j).fderiv ℝ).exists_bound_of_continuous ((hβs i j).continuous_fderiv (by simp))
      have b1 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
      have b2 : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
      refine ⟨|α i j| + B1 + B2, by positivity, fun z => ?_, fun k z => ?_⟩
      · have := hB1 z
        rw [Real.norm_eq_abs] at this
        have h2 : A i j z = α i j + (A i j z - α i j) := by ring
        rw [h2]
        exact (abs_add_le _ _).trans (by linarith)
      · have h3 : fderiv ℝ (A i j) z = fderiv ℝ (fun z => A i j z - α i j) z := by rw [fderiv_sub_const]
        have h4 := (fderiv ℝ (fun z => A i j z - α i j) z).le_opNorm (EuclideanSpace.single k 1)
        unfold pd
        rw [h3]
        simp only [EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h4
        linarith [hB2 z, abs_nonneg (α i j)]
    choose B hB0 hB1 hB2 using h1
    have hle : ∀ i j, B i j ≤ ∑ i, ∑ j, B i j := fun i j =>
      (Finset.single_le_sum (f := fun j => B i j) (fun j _ => hB0 i j) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, B i j) (fun i _ => Finset.sum_nonneg fun j _ => hB0 i j) (Finset.mem_univ i))
    exact ⟨∑ i, ∑ j, B i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB0 i j,
      fun i j z => (hB1 i j z).trans (hle i j), fun i j k z => (hB2 j k i z).trans (hle j k)⟩
  obtain ⟨CE, hCE0, hCE⟩ := energy hA hs hM0 bA bA' hc hpos
  -- Fourier coefficients
  have hβt : ∀ i j, IsTestFun (n+1) (fun z => ((A i j z - α i j : ℝ) : ℂ)) := fun i j =>
    ⟨ofReal_smooth (hβs i j), (hβ i j).comp_left (g := fun r : ℝ => (r:ℂ)) (by simp)⟩
  choose κ hκ hκs hκW using fun i j => fcoef (hβt i j)
  set F := Fd T φ with hF
  have hFc : Continuous F := Fd_cont hT hφ
  obtain ⟨m, hm⟩ := BF.poly hT hK
  obtain ⟨CF, hCF, hFb'⟩ := hm (BF.of_test (ι := Unit) hφ hφK)
  have hFb : ∀ θ, ‖F θ‖ ≤ CF * J θ ^ m := fun θ => hFb' () θ
  -- lower order terms
  have t0 : IsTestFun (n+1) (L0 A b cc φ) := ((BF.of_test (ι := Unit) hφ hφK).L0 hA hb hcc hK).test hK ()
  have t0K : tsupport (L0 A b cc φ) ⊆ K := ((BF.of_test (ι := Unit) hφ hφK).L0 hA hb hcc hK).supp ()
  have t1 : ∀ k, IsTestFun (n+1) (L1 A b φ k) := fun k => ((BF.of_test (ι := Unit) hφ hφK).L1 hA hb hK k).test hK ()
  have t1K : ∀ k, tsupport (L1 A b φ k) ⊆ K := fun k => ((BF.of_test (ι := Unit) hφ hφK).L1 hA hb hK k).supp ()
  have lg : ∀ ψ, IsTestFun (n+1) ψ → tsupport ψ ⊆ K → L2 (gg e ρ C0 s (Fd T ψ)) := fun ψ h1 h2 =>
    ⟨gg_meas _ _ _ _ (Fd_cont hT h1), gg_sq _ _ _ _ (Fd_cont hT h1) (G2 ψ h1 h2)⟩
  obtain ⟨B0, hB00, hB0⟩ := Me_bound (e := e) hρ hρ1 s hC0 (G1 _ t0 t0K)
  choose B1 hB10 hB1 using fun k => Me_bound (e := e) hρ hρ1 s hC0 (G1 _ (t1 k) (t1K k))
  obtain ⟨B2, hB20, hB2⟩ := Me_bound (e := e) hρ hρ1 s hC0 (G1 _ hφ hφK)
  choose D hD0 hD using fun i j => comm_bound he hρ hρ1 s hC0 hCF hFb (G1 _ hφ hφK) (hκ i j)
  set g := gg e ρ C0 s F with hg
  have Lg : L2 g := lg φ hφ hφK
  let gP : Euc (n+1) → ENNReal := fun η => ENNReal.ofReal B0 * gg e ρ C0 s (Fd T (L0 A b cc φ)) η
    + ∑ k, ENNReal.ofReal (B1 k) * gg e ρ C0 s (Fd T (L1 A b φ k)) η
  have LP : L2 gP := ((lg _ t0 t0K).cmul B0).add (L2.sum _ fun k => (lg _ (t1 k) (t1K k)).cmul (B1 k))
  set Dt := ∑ i, ∑ j, D i j with hDt
  obtain ⟨Kp, hKp0, hKpt, hKp⟩ := planch (n+1)
  obtain ⟨Kn, hKn0, hKnt, hKn⟩ := planch n
  let I1 : ENNReal := ∫⁻ θ, (ENNReal.ofReal B2 * g θ) ^ 2
  have I1t : I1 ≠ ⊤ := (Lg.cmul B2).2
  let I2 : ENNReal := 2 * (∫⁻ θ, gP θ ^ 2) + 2 * (ENNReal.ofReal Dt ^ 2 * ((∫⁻ v : Euc (n+1), kk v) ^ 2 * ∫⁻ θ, g θ ^ 2))
  have I2t : I2 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) LP.2,
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by finiteness)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top kk_int) Lg.2))⟩
  let E0 : ENNReal := ENNReal.ofReal CE * ((n+1 : ℕ) * (Kp * I1) + Kp * I2)
  have E0t : E0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hKpt I1t), ENNReal.mul_ne_top hKpt I2t⟩)
  refine ⟨Kn⁻¹ * (2 * E0), ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hKn0) (ENNReal.mul_ne_top (by norm_num) E0t),
    fun ε hε k => ?_⟩
  set G : Euc (n+1) → ℂ := fun θ => ((Me e ρ s ε θ : ℝ) : ℂ) * F θ with hG
  have rG : Rap G := G_rap hε hρ1 hFc hCF hFb
  have coord : ∀ (i : Fin (n+1)) (v : Euc (n+1)), ‖Complex.I * ((v i : ℝ) : ℂ)‖ ≤ 1 * (1 + ‖v‖) ^ 1 := fun i v => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    have := PiLp.norm_apply_le v i
    linarith
  have rI : ∀ (i : Fin (n+1)) {H : Euc (n+1) → ℂ}, Rap H → Rap (fun v => Complex.I * (v i : ℂ) * H v) := fun i {H} h =>
    h.mul (p := fun v => Complex.I * (v i : ℂ)) (by fun_prop) zero_le_one (coord i)
  let H : Fin (n+1) → Fin (n+1) → Euc (n+1) → ℂ := fun i j v => Complex.I * (v i : ℂ) * (Complex.I * (v j : ℂ) * G v)
  have rH : ∀ i j, Rap (H i j) := fun i j => rI i (rI j rG)
  have dd : ∀ i j, pderivC i (pderivC j (W G)) = W (H i j) := fun i j => by
    rw [W_pd rG, W_pd (rI j rG)]
  have rcα : ∀ i j, Rap (fun v => (α i j : ℂ) * H i j v) := fun i j =>
    (rH i j).mul (p := fun _ => (α i j : ℂ)) continuous_const (norm_nonneg (α i j : ℂ)) (l := 0) (fun v => by simp)
  let Q : Euc (n+1) → ℂ := fun η => ∑ i, ∑ j, ((α i j : ℂ) * H i j η + ∫ θ, κ i j (η - θ) * H i j θ)
  have rQ' : ∀ i j, Rap (fun η => (α i j : ℂ) * H i j η + ∫ θ, κ i j (η - θ) * H i j θ) := fun i j =>
    (rcα i j).add ((hκ i j).conv (rH i j))
  have rQ : Rap Q := Rap.sum _ fun i => Rap.sum _ fun j => rQ' i j
  have hQ : ∀ z, ∑ i, ∑ j, (A i j z : ℂ) * pderivC i (pderivC j (W G)) z = W Q z := fun z => by
    rw [W_sum _ (fun i => Rap.sum _ fun j => rQ' i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [W_sum _ (fun j => rQ' i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [W_add (rcα i j) ((hκ i j).conv (rH i j)), W_smul, ← W_mul (hκ i j) (rH i j), ← hκW, dd]
    push_cast; ring
  -- the PDE on the Fourier side
  have pde : ∀ η, ∑ i, ∑ j, (η i : ℂ) * η j * ((α i j : ℂ) * F η + ∫ θ, κ i j (η - θ) * F θ)
      = Fd T (L0 A b cc φ) η + ∑ k, (η k : ℂ) * Fd T (L1 A b φ k) η := fun η => by
    rw [← pde_id hT hA hs hb hcc hK hP hφ hφK η]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 := (conv_id hT hφ (hβt i j).1 (hκs i j) (fun k => by
      have := (hκ i j).mul (p := fun v => ((((1 + ‖v‖) ^ k : ℝ)) : ℂ)) (by fun_prop) (C := 1) (l := k) zero_le_one
        (fun v => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul])
      refine this.integrable.norm.congr (Filter.Eventually.of_forall fun v => ?_)
      simp only [norm_mul]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]) (hκW i j) η).2
    have h2 : ∫ v, κ i j v * Fd T φ (η - v) = ∫ θ, κ i j (η - θ) * F θ := by
      rw [← integral_sub_left_eq_self _ _ η]
      simp only [sub_sub_cancel]; rfl
    rw [← h2, ← h1, ← Fd_smul hT hφ, ← Fd_add hT (test_mul hφ contDiff_const) (test_mul hφ (hβt i j).1)]
    congr 1
    funext y; push_cast; ring
  have intF : ∀ i j η, Integrable (fun θ => κ i j (η - θ) * F θ) := fun i j η => by
    obtain ⟨Ck, hCk0, hCk⟩ := (hκ i j).dec (m + (n+1+1))
    refine ((int_pow (n+1)).const_mul (Ck * CF * J η ^ (m + (n+1+1)))).mono'
      (((hκ i j).cont.comp (continuous_const.sub continuous_id)).mul hFc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => ?_)
    have h1 := hCk (η - θ)
    have h2 := hFb θ
    have h3 : J θ ≤ J (η - θ) * J η := by rw [J_sub_comm]; exact J_mul θ η
    have jt := J_pos θ
    have je := J_pos η
    have jd := J_pos (η - θ)
    rw [norm_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ ≤ ‖κ i j (η - θ)‖ * (CF * J θ ^ m) * J θ ^ (n+1+1) := by
          gcongr; exact le_rfl
      _ = CF * ‖κ i j (η - θ)‖ * J θ ^ (m + (n+1+1)) := by ring
      _ ≤ CF * ‖κ i j (η - θ)‖ * (J (η - θ) * J η) ^ (m + (n+1+1)) := by gcongr
      _ = CF * J η ^ (m + (n+1+1)) * (J (η - θ) ^ (m + (n+1+1)) * ‖κ i j (η - θ)‖) := by rw [mul_pow]; ring
      _ ≤ CF * J η ^ (m + (n+1+1)) * Ck := by gcongr; exact h1
      _ = _ := by ring
  let X : Fin (n+1) → Fin (n+1) → Euc (n+1) → Euc (n+1) → ℝ := fun i j η θ =>
    η i * η j * Me e ρ s ε η - θ i * θ j * Me e ρ s ε θ
  have Qf : ∀ η, Q η = -(((Me e ρ s ε η : ℝ) : ℂ) * (Fd T (L0 A b cc φ) η + ∑ k, (η k : ℂ) * Fd T (L1 A b φ k) η))
      + ∑ i, ∑ j, ∫ θ, κ i j (η - θ) * ((X i j η θ : ℂ) * F θ) := fun η => by
    rw [← pde η, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have intH : Integrable (fun θ => κ i j (η - θ) * H i j θ) := by
      obtain ⟨C, hC0, hC⟩ := (hκ i j).dec 0
      refine ((rH i j).integrable.norm.const_mul C).mono'
        (((hκ i j).cont.comp (continuous_const.sub continuous_id)).mul (rH i j).cont).aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using hC (η - θ)) (norm_nonneg _)
    have h1 : ∫ θ, κ i j (η - θ) * ((X i j η θ : ℂ) * F θ)
        = ((η i : ℂ) * η j * (Me e ρ s ε η : ℝ)) * (∫ θ, κ i j (η - θ) * F θ) + ∫ θ, κ i j (η - θ) * H i j θ := by
      rw [← integral_const_mul, ← integral_add ((intF i j η).const_mul _) intH]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      simp only [X, H, G]
      push_cast
      linear_combination (-(κ i j (η - θ) * (θ i : ℂ) * θ j * (Me e ρ s ε θ : ℝ) * F θ)) * Complex.I_sq
    rw [h1]
    simp only [H, G]
    linear_combination ((α i j : ℂ) * (η i : ℂ) * η j * (Me e ρ s ε η : ℝ) * F η) * Complex.I_sq
  have one_J : ∀ η : Euc (n+1), |(1:ℝ)| ≤ J η := fun η => by rw [abs_one]; exact J_one η
  have co_J : ∀ (η : Euc (n+1)) i, |η i| ≤ J η := fun η i => by
    have := PiLp.norm_apply_le η i
    rw [Real.norm_eq_abs] at this; unfold J; linarith
  have Qb : ∀ η, ‖Q η‖ₑ ≤ gP η + ∫⁻ θ, ENNReal.ofReal Dt * (kk (η - θ) * g θ) := fun η => by
    rw [Qf η]
    refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [enorm_neg, mul_add, Finset.mul_sum]
      refine (enorm_add_le _ _).trans (add_le_add ?_ ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)))
      · have := hB0 ε hε.le η 1 (one_J η)
        simpa using this
      · exact hB1 k ε hε.le η (η k) (co_J η k)
    · have h1 : ∀ i j, ‖∫ θ, κ i j (η - θ) * ((X i j η θ : ℂ) * F θ)‖ₑ
          ≤ ENNReal.ofReal (D i j) * ∫⁻ θ, kk (η - θ) * g θ := fun i j => by
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun θ => hD i j ε hε.le η θ i j
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hDt,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hD0 i j), Finset.sum_mul]
      refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hD0 i j), Finset.sum_mul]
      exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h1 i j)
  have hV : ∫⁻ z, ‖W Q z‖ₑ ^ 2 ≤ Kp * I2 := by
    rw [hKp Q rQ]
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ ∫⁻ η, (2 * gP η ^ 2 + 2 * (∫⁻ θ, ENNReal.ofReal Dt * (kk (η - θ) * g θ)) ^ 2) := by
          refine lintegral_mono fun η => ?_
          exact (pow_le_pow_left' (Qb η) 2).trans (sq_add_le _ _)
      _ = 2 * (∫⁻ η, gP η ^ 2) + 2 * ∫⁻ η, (∫⁻ θ, ENNReal.ofReal Dt * (kk (η - θ) * g θ)) ^ 2 := by
          rw [lintegral_add_left ((LP.1.pow_const 2).const_mul 2), lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ _ := by
          have := schur Lg.1 (S := univ) MeasurableSet.univ (C := Dt)
            (H := fun η => ∫⁻ θ, ENNReal.ofReal Dt * (kk (η - θ) * g θ)) (fun η _ => le_rfl)
          rw [Measure.restrict_univ] at this
          exact add_le_add le_rfl (mul_le_mul' le_rfl this)
  have hU : ∀ i, ∫⁻ z, ‖pderivC i (W G) z‖ₑ ^ 2 ≤ Kp * I1 := fun i => by
    rw [W_pd rG, hKp _ (rI i rG)]
    refine mul_le_mul' le_rfl (lintegral_mono fun θ => pow_le_pow_left' ?_ 2)
    have := hB2 ε hε.le θ (θ i) (co_J θ i)
    refine le_trans (le_of_eq ?_) this
    simp only [G, enorm_mul]
    have : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm]; simp
    rw [this]; ring
  have en := fun (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) =>
    energy_l hCE0 hCE (fun i j => (hA i j).continuous) ℓ hℓ rG hQ hU hV (ENNReal.mul_ne_top hKpt I1t)
      (ENNReal.mul_ne_top hKpt I2t) k
  have re := en Complex.reCLM Complex.abs_re_le_norm
  have im := en Complex.imCLM Complex.abs_im_le_norm
  have sm := W_smooth 3 rG
  have cont : Continuous (pderivC k (W G)) := by
    rw [W_pd rG]; exact (W_smooth 0 (rI k rG)).continuous
  have tot : ∫⁻ x : Euc n, ‖pderivC k (W G) (joinST 0 x)‖ₑ ^ 2 ≤ 2 * E0 := by
    have j1 : Continuous (fun x : Euc n => joinST 0 x) := joinST_cont.comp (continuous_const.prodMk continuous_id)
    have : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (Complex.reCLM z ^ 2) + ENNReal.ofReal (Complex.imCLM z ^ 2) := fun z => by
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        Complex.sq_norm, Complex.normSq_apply]
      congr 1; simp; ring
    simp only [this]
    rw [lintegral_add_left (f := fun x : Euc n => ENNReal.ofReal (Complex.reCLM (pderivC k (W G) (joinST 0 x)) ^ 2))
      ((Complex.reCLM.continuous.comp (cont.comp j1)).pow 2).measurable.ennreal_ofReal, two_mul]
    exact add_le_add re im
  have sl : ∀ x : Euc n, pderivC k (W G) (joinST 0 x)
      = W (fun ζ : Euc n => ∫ τ : ℝ, Complex.I * ((joinST τ ζ) k : ℂ) * G (joinST τ ζ)) x := fun x => by
    rw [W_pd rG]; exact W_slice (rI k rG) x
  simp only [sl] at tot
  rw [hKn _ (rI k rG).slice] at tot
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hKn0) (Or.inl hKnt), mul_comm]
  exact tot

/-! ### limits and weights -/

noncomputable def eps (k : ℕ) : ℝ := (4 * Real.pi ^ 2 * ((k:ℝ)+1))⁻¹

theorem eps_pos (k : ℕ) : 0 < eps k := by unfold eps; have := Real.pi_pos; positivity

theorem eps_lim : Filter.Tendsto eps Filter.atTop (nhds 0) := by
  unfold eps
  refine Filter.Tendsto.inv_tendsto_atTop ?_
  refine Filter.Tendsto.const_mul_atTop (by have := Real.pi_pos; positivity) ?_
  exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem gauss_swap {h : ℝ → ℂ} (hc : Continuous h) (hi : Integrable h) {ε : ℝ} (hε : 0 < ε) :
    ∫ τ : ℝ, (Real.exp (-(ε * τ ^ 2)) : ℂ) * ∫ t : ℝ, h t * Complex.exp (-Complex.I * (t * τ : ℝ))
      = ∫ t : ℝ, ((Real.pi / ε : ℂ) ^ (1/2 : ℂ) * Complex.exp (-(t:ℂ) ^ 2 / (4 * ε))) * h t := by
  have gi : Integrable (fun τ : ℝ => (Real.exp (-(ε * τ ^ 2)) : ℂ)) := by
    have := (integrable_exp_neg_mul_sq hε).ofReal (𝕜 := ℂ)
    refine this.congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [neg_mul]; rfl
  have h1 : Integrable (fun p : ℝ × ℝ => (Real.exp (-(ε * p.1 ^ 2)) : ℂ) * h p.2
      * Complex.exp (-Complex.I * (p.2 * p.1 : ℝ))) (volume.prod volume) := by
    refine (gi.mul_prod hi).norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    have : ‖Complex.exp (-Complex.I * ((p.2 * p.1 : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    exact le_of_eq (by rw [norm_mul, this, mul_one])
  calc _ = ∫ τ : ℝ, ∫ t : ℝ, (Real.exp (-(ε * τ ^ 2)) : ℂ) * h t * Complex.exp (-Complex.I * (t * τ : ℝ)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
        simp only
        rw [← integral_const_mul]; simp only [mul_assoc]
    _ = ∫ t : ℝ, ∫ τ : ℝ, (Real.exp (-(ε * τ ^ 2)) : ℂ) * h t * Complex.exp (-Complex.I * (t * τ : ℝ)) :=
        integral_integral_swap h1
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only
        have := fourierIntegral_gaussian (b := (ε:ℂ)) (by simpa using hε) (-(t:ℂ))
        have e : ∀ τ : ℝ, (Real.exp (-(ε * τ ^ 2)) : ℂ) * h t * Complex.exp (-Complex.I * (t * τ : ℝ))
            = (Complex.exp (Complex.I * (-(t:ℂ)) * τ) * Complex.exp (-ε * τ ^ 2)) * h t := fun τ => by
          push_cast
          rw [show Complex.exp (-Complex.I * (t * τ)) = Complex.exp (Complex.I * (-(t:ℂ)) * τ) by congr 1; ring,
            show Complex.exp (-(ε * (τ:ℂ) ^ 2)) = Complex.exp (-ε * (τ:ℂ) ^ 2) by congr 1; ring]
          ring
        simp only [e]
        rw [integral_mul_const, this]
        congr 3; ring

theorem gauss_lim {h : ℝ → ℂ} (hc : Continuous h) (hi : Integrable h) (r : ℝ) :
    Filter.Tendsto (fun k : ℕ => ∫ τ : ℝ, (Real.exp (-(eps k * (1 + (τ ^ 2 + r)))) : ℂ)
      * ∫ t : ℝ, h t * Complex.exp (-Complex.I * (t * τ : ℝ))) Filter.atTop (nhds (2 * Real.pi * h 0)) := by
  have hp := Real.pi_pos
  have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have base := (Real.tendsto_integral_gaussian_smul' hi (v := (0:ℝ)) hc.continuousAt).comp
    ((Filter.tendsto_atTop_add_const_right Filter.atTop (1:ℝ) tendsto_natCast_atTop_atTop))
  have g1 : Filter.Tendsto (fun k : ℕ => ((2 * Real.pi * Real.exp (-(eps k * (1 + r))) : ℝ) : ℂ))
      Filter.atTop (nhds ((2 * Real.pi : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have : Filter.Tendsto (fun k : ℕ => Real.exp (-(eps k * (1 + r)))) Filter.atTop (nhds 1) := by
      have h1 := ((eps_lim.mul_const (1 + r)).neg)
      have h2 := (Real.continuous_exp.tendsto _).comp h1
      simpa [Function.comp_def] using h2
    simpa using this.const_mul (2 * Real.pi)
  have := g1.mul base
  push_cast at this
  refine this.congr fun k => ?_
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have e1 : ∀ τ : ℝ, (Real.exp (-(eps k * (1 + (τ ^ 2 + r)))) : ℂ)
      = (Real.exp (-(eps k * (1 + r))) : ℂ) * (Real.exp (-(eps k * τ ^ 2)) : ℂ) := fun τ => by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  simp only [e1, mul_assoc]
  rw [integral_const_mul, gauss_swap hc hi (eps_pos k)]
  simp only [Function.comp]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, Module.finrank_self]
  have p1 : ((Real.pi / (eps k) : ℂ)) ^ (1/2 : ℂ) = 2 * Real.pi * ((Real.pi * ((k:ℝ)+1 : ℝ) : ℂ) ^ (((1:ℕ):ℂ)/2)) := by
    have a1 : (Real.pi / (eps k) : ℂ) = (((2 * Real.pi) ^ 2 * (Real.pi * ((k:ℝ)+1)) : ℝ) : ℂ) := by
      unfold eps; push_cast; field_simp; ring
    have a2 : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by push_cast; rfl
    have a3 : (((1:ℕ):ℂ)/2) = ((1/2 : ℝ) : ℂ) := by push_cast; rfl
    have a4 : (Real.pi * ((k:ℝ)+1 : ℝ) : ℂ) = ((Real.pi * ((k:ℝ)+1) : ℝ) : ℂ) := by push_cast; rfl
    rw [a1, a2, a3, a4, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    push_cast; ring
  have p2 : Complex.exp (-(t:ℂ) ^ 2 / (4 * (eps k : ℂ)))
      = Complex.exp (-(Real.pi:ℂ) ^ 2 * (((k:ℝ)+1 : ℝ) : ℂ) * (‖(0:ℝ) - t‖ : ℂ) ^ 2) := by
    congr 1
    have : ((‖(0:ℝ) - t‖ : ℝ) : ℂ) ^ 2 = (t:ℂ) ^ 2 := by
      rw [zero_sub, norm_neg, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]; push_cast; rfl
    rw [this]; unfold eps; push_cast; field_simp
  rw [p1, p2]
  push_cast
  ring

theorem fatou2 {G : ℕ → Euc d → ℂ} {g : Euc d → ℂ} (hG : ∀ k, Measurable (G k)) {B : ENNReal}
    (hB : ∀ k, ∫⁻ x, ‖G k x‖ₑ ^ 2 ≤ B) (hl : ∀ x, Filter.Tendsto (fun k => G k x) Filter.atTop (nhds (g x))) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ≤ B := by
  have e : ∀ x, ‖g x‖ₑ ^ 2 = Filter.liminf (fun k => ‖G k x‖ₑ ^ 2) Filter.atTop := fun x =>
    (((ENNReal.continuous_pow 2).tendsto _).comp ((hl x).enorm)).liminf_eq.symm
  simp only [e]
  refine (lintegral_liminf_le fun k => (hG k).enorm.pow_const 2).trans ?_
  exact Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hB)

theorem J_sq_cmp (v : Euc d) : 1 + ‖v‖ ^ 2 ≤ J v ^ 2 ∧ J v ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) := by
  unfold J; constructor <;> nlinarith [norm_nonneg v, sq_nonneg (1 - ‖v‖)]

theorem J_sq_rpow (v : Euc d) (s : ℝ) : (J v ^ 2) ^ s = (J v ^ s) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (J_pos v).le, ← Real.rpow_natCast, ← Real.rpow_mul (J_pos v).le]
  congr 1; ring

theorem en_sq {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : (ENNReal.ofReal a * ‖z‖ₑ) ^ 2 = ENNReal.ofReal (a ^ 2 * ‖z‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_pow (by positivity), mul_pow]

theorem wt_cont {f : Euc d → ℂ} (hf : Continuous f) (s : ℝ) :
    Continuous (fun η : Euc d => (1 + ‖η‖ ^ 2) ^ s * ‖f η‖ ^ 2) :=
  ((by fun_prop : Continuous fun η : Euc d => 1 + ‖η‖ ^ 2).rpow_const fun η => Or.inl (by positivity)).mul
    (hf.norm.pow 2)

theorem fromInt {f : Euc d → ℂ} (s : ℝ) {S : Set (Euc d)} (hS : MeasurableSet S)
    (h : IntegrableOn (fun η : Euc d => (1 + ‖η‖ ^ 2) ^ s * ‖f η‖ ^ 2) S) :
    ∫⁻ θ in S, (ENNReal.ofReal (J θ ^ s) * ‖f θ‖ₑ) ^ 2 ≠ ⊤ := by
  obtain ⟨C, hC0, hC⟩ := pw s (a := 1) (b := 2) one_pos (by norm_num)
  have h1 := (h.const_mul C).lintegral_lt_top
  refine ne_top_of_le_ne_top h1.ne (lintegral_mono fun θ => ?_)
  rw [en_sq (Real.rpow_nonneg (J_pos _).le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hC (J θ ^ 2) (1 + ‖θ‖ ^ 2) (by positivity) (by rw [one_mul]; exact (J_sq_cmp θ).1) (J_sq_cmp θ).2
  rw [J_sq_rpow] at this
  calc _ ≤ (C * (1 + ‖θ‖ ^ 2) ^ s) * ‖f θ‖ ^ 2 := by gcongr
    _ = _ := by ring

theorem toInt {f : Euc d → ℂ} (hf : Continuous f) (s : ℝ) {S : Set (Euc d)} (hS : MeasurableSet S)
    {h : Euc d → ℂ} (hh : ∫⁻ θ, ‖h θ‖ₑ ^ 2 ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ θ ∈ S, 1 ≤ ‖θ‖ → J θ ^ s * ‖f θ‖ ≤ c * ‖h θ‖) :
    IntegrableOn (fun η : Euc d => (1 + ‖η‖ ^ 2) ^ s * ‖f η‖ ^ 2) S := by
  obtain ⟨C, hC0, hC⟩ := pw s (a := 1/2) (b := 1) (by norm_num) (by norm_num)
  have hcont := wt_cont hf s
  have h1 : IntegrableOn (fun η : Euc d => (1 + ‖η‖ ^ 2) ^ s * ‖f η‖ ^ 2) (Metric.closedBall 0 1) :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hS2 : MeasurableSet (S ∩ {θ | 1 ≤ ‖θ‖}) := hS.inter (measurableSet_le measurable_const measurable_norm)
  have h2 : IntegrableOn (fun η : Euc d => (1 + ‖η‖ ^ 2) ^ s * ‖f η‖ ^ 2) (S ∩ {θ | 1 ≤ ‖θ‖}) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by positivity)).1 ?_
    have : ∫⁻ θ in S ∩ {θ | 1 ≤ ‖θ‖}, ENNReal.ofReal ((1 + ‖θ‖ ^ 2) ^ s * ‖f θ‖ ^ 2)
        ≤ ∫⁻ θ, ENNReal.ofReal (C * c ^ 2) * ‖h θ‖ₑ ^ 2 := by
      refine (setLIntegral_mono' hS2 fun θ hθ => ?_).trans (setLIntegral_le_lintegral _ _)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have a1 := hC (1 + ‖θ‖ ^ 2) (J θ ^ 2) (by have := J_pos θ; positivity) (by linarith [(J_sq_cmp θ).2])
        (by linarith [(J_sq_cmp θ).1])
      rw [J_sq_rpow] at a1
      have a2 := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (J_pos _).le _) (norm_nonneg _)) (hb θ hθ.1 hθ.2) 2
      calc _ ≤ (C * (J θ ^ s) ^ 2) * ‖f θ‖ ^ 2 := by gcongr
        _ = C * (J θ ^ s * ‖f θ‖) ^ 2 := by ring
        _ ≤ C * (c * ‖h θ‖) ^ 2 := by gcongr
        _ = _ := by ring
    refine ne_top_of_le_ne_top ?_ this
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh
  refine (h1.union h2).mono_set fun θ hθ => ?_
  rcases le_total ‖θ‖ 1 with h | h
  · left; simpa using h
  · right; exact ⟨hθ, h⟩

theorem mm_lower {n : ℕ} {e : Euc n} {ρ s : ℝ} (hρ : 0 < ρ) {ζ : Euc n} (hζ : ζ ∈ cone e (ρ/4)) (h1 : 1 ≤ ‖ζ‖) :
    J ζ ^ (s-1) ≤ 8 / ρ * mm e ρ s ζ := by
  simp only [cone, mem_ofPred_eq] at hζ
  have h2 : ρ/4 * ‖ζ‖ ≤ max 0 (ρ/2 * ‖ζ‖ - ‖ζ - ‖ζ‖ • e‖) := le_max_of_le_right (by linarith)
  have h3 : J ζ ≤ 8/ρ * max 0 (ρ/2 * ‖ζ‖ - ‖ζ - ‖ζ‖ • e‖) := by
    calc J ζ ≤ 2 * ‖ζ‖ := by unfold J; linarith
      _ = 8/ρ * (ρ/4 * ‖ζ‖) := by field_simp; ring
      _ ≤ _ := by gcongr
  have e1 : J ζ ^ (s-1) = J ζ ^ (s-2) * J ζ := by
    rw [← Real.rpow_add_one (J_pos ζ).ne']; congr 1; ring
  rw [e1, mm]
  calc _ ≤ J ζ ^ (s-2) * (8/ρ * max 0 (ρ/2 * ‖ζ‖ - ‖ζ - ‖ζ‖ • e‖)) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (J_pos _).le _)
    _ = _ := by ring

/-- passage to the limit: both Cauchy data are microlocally regular -/
theorem finish {n : ℕ} {e : Euc n} {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) {F : Euc (n+1) → ℂ} (hFc : Continuous F)
    {B : ENNReal} (hB : B ≠ ⊤)
    (hest : ∀ ε : ℝ, 0 < ε → ∀ k, ∫⁻ ζ : Euc n, ‖∫ τ : ℝ,
      Complex.I * ((joinST τ ζ) k : ℂ) * (((Me e ρ s ε (joinST τ ζ) : ℝ) : ℂ) * F (joinST τ ζ))‖ₑ ^ 2 ≤ B)
    {h h' : Euc n → ℝ → ℂ} (hc : ∀ ζ, Continuous (h ζ)) (hi : ∀ ζ, Integrable (h ζ))
    (hc' : ∀ ζ, Continuous (h' ζ)) (hi' : ∀ ζ, Integrable (h' ζ))
    (hF : ∀ τ ζ, F (joinST τ ζ) = ∫ t : ℝ, h ζ t * Complex.exp (-Complex.I * (t * τ : ℝ)))
    (hF' : ∀ τ ζ, Complex.I * τ * F (joinST τ ζ) = ∫ t : ℝ, h' ζ t * Complex.exp (-Complex.I * (t * τ : ℝ)))
    (h0c : Continuous fun ζ => h ζ 0) (h0c' : Continuous fun ζ => h' ζ 0) :
    IntegrableOn (fun η : Euc n => (1 + ‖η‖ ^ 2) ^ s * ‖h η 0‖ ^ 2) (cone e (ρ/4)) ∧
    IntegrableOn (fun η : Euc n => (1 + ‖η‖ ^ 2) ^ (s-1) * ‖h' η 0‖ ^ 2) (cone e (ρ/4)) := by
  have hp := Real.pi_pos
  have ms := (cone_open e (ρ/4)).measurableSet
  have mes : ∀ (k : Fin (n+1)) (ε : ℝ), Measurable (fun ζ : Euc n => ∫ τ : ℝ,
      Complex.I * ((joinST τ ζ) k : ℂ) * (((Me e ρ s ε (joinST τ ζ) : ℝ) : ℂ) * F (joinST τ ζ))) := fun k ε => by
    have c1 : Continuous (fun q : Euc n × ℝ => joinST q.2 q.1) := joinST_cont.comp (continuous_snd.prodMk continuous_fst)
    have c2 : Continuous (fun θ : Euc (n+1) => Complex.I * (θ k : ℂ) * (((Me e ρ s ε θ : ℝ) : ℂ) * F θ)) :=
      (by fun_prop : Continuous fun θ : Euc (n+1) => Complex.I * (θ k : ℂ)).mul
        ((Complex.continuous_ofReal.comp (Me_cont e ρ s ε)).mul hFc)
    exact ((c2.comp c1).stronglyMeasurable.integral_prod_right').measurable
  have eM : ∀ ε τ (ζ : Euc n), ((Me e ρ s ε (joinST τ ζ) : ℝ) : ℂ)
      = (mm e ρ s ζ : ℂ) * (Real.exp (-(ε * (1 + (τ ^ 2 + ‖ζ‖ ^ 2)))) : ℂ) := fun ε τ ζ => by
    rw [Me, sp_join, norm_joinST]; push_cast; rfl
  have l0 : ∀ ζ, Filter.Tendsto (fun k : ℕ => ∫ τ : ℝ,
      Complex.I * ((joinST τ ζ) 0 : ℂ) * (((Me e ρ s (eps k) (joinST τ ζ) : ℝ) : ℂ) * F (joinST τ ζ)))
      Filter.atTop (nhds ((mm e ρ s ζ : ℂ) * (2 * Real.pi * h' ζ 0))) := fun ζ => by
    refine ((gauss_lim (hc' ζ) (hi' ζ) (‖ζ‖ ^ 2)).const_mul (mm e ρ s ζ : ℂ)).congr fun k => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only
    rw [← hF', eM]
    have : (joinST τ ζ) 0 = τ := by simp [joinST]
    rw [this]; ring
  have lj : ∀ (j : Fin n) ζ, Filter.Tendsto (fun k : ℕ => ∫ τ : ℝ,
      Complex.I * ((joinST τ ζ) j.succ : ℂ) * (((Me e ρ s (eps k) (joinST τ ζ) : ℝ) : ℂ) * F (joinST τ ζ)))
      Filter.atTop (nhds ((Complex.I * (ζ j : ℂ) * (mm e ρ s ζ : ℂ)) * (2 * Real.pi * h ζ 0))) := fun j ζ => by
    refine ((gauss_lim (hc ζ) (hi ζ) (‖ζ‖ ^ 2)).const_mul (Complex.I * (ζ j : ℂ) * (mm e ρ s ζ : ℂ))).congr fun k => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only
    rw [← hF, eM]
    have : (joinST τ ζ) j.succ = ζ j := by simp [joinST]
    rw [this]; ring
  have b0 := fatou2 (fun k => mes 0 (eps k)) (fun k => hest (eps k) (eps_pos k) 0) l0
  have bj := fun j : Fin n => fatou2 (fun k => mes j.succ (eps k)) (fun k => hest (eps k) (eps_pos k) j.succ) (lj j)
  have npi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]; simp
  constructor
  · -- `u₀`
    let H : Euc n → ℂ := fun ζ => ((‖ζ‖ * mm e ρ s ζ : ℝ) : ℂ) * (2 * Real.pi * h ζ 0)
    have hH : ∫⁻ ζ, ‖H ζ‖ₑ ^ 2 ≠ ⊤ := by
      have : ∀ ζ, ‖H ζ‖ₑ ^ 2 = ∑ j, ‖(Complex.I * (ζ j : ℂ) * (mm e ρ s ζ : ℂ)) * (2 * Real.pi * h ζ 0)‖ₑ ^ 2 := fun ζ => by
        simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        congr 1
        simp only [H, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Finset.sum_mul]
      simp only [this]
      rw [lintegral_finsetSum]
      · exact (ENNReal.sum_ne_top.2 fun j _ => ne_top_of_le_ne_top hB (bj j))
      · intro j _
        refine (Continuous.measurable ?_).enorm.pow_const 2
        exact ((by fun_prop : Continuous fun ζ : Euc n => Complex.I * (ζ j : ℂ)).mul
          (Complex.continuous_ofReal.comp (mm_cont e ρ s))).mul (continuous_const.mul h0c)
    refine toInt h0c s ms hH (c := 8/ρ * 2) (by positivity) fun ζ hζ h1 => ?_
    have a1 := mm_lower (s := s) hρ hζ h1
    have m0 := mm_nonneg e ρ s ζ
    have a2 : J ζ ^ s ≤ (8/ρ * 2) * (‖ζ‖ * mm e ρ s ζ) := by
      have : J ζ ^ s = J ζ ^ (s-1) * J ζ := by rw [← Real.rpow_add_one (J_pos ζ).ne']; congr 1; ring
      rw [this]
      calc _ ≤ (8/ρ * mm e ρ s ζ) * (2 * ‖ζ‖) := by
            refine mul_le_mul a1 ?_ (J_pos _).le (by positivity)
            unfold J; linarith
        _ = _ := by ring
    have a3 : ‖H ζ‖ = (‖ζ‖ * mm e ρ s ζ) * (2 * Real.pi * ‖h ζ 0‖) := by
      simp only [H]
      rw [norm_mul, norm_mul (2 * (Real.pi:ℂ)), npi, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [a3]
    have a4 : ‖h ζ 0‖ ≤ 2 * Real.pi * ‖h ζ 0‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
    calc _ ≤ ((8/ρ * 2) * (‖ζ‖ * mm e ρ s ζ)) * (2 * Real.pi * ‖h ζ 0‖) := by gcongr
      _ = _ := by ring
  · refine toInt h0c' (s-1) ms (ne_top_of_le_ne_top hB b0) (c := 8/ρ) (by positivity) fun ζ hζ h1 => ?_
    have a1 := mm_lower (s := s) hρ hζ h1
    have m0 := mm_nonneg e ρ s ζ
    have a3 : ‖(mm e ρ s ζ : ℂ) * (2 * Real.pi * h' ζ 0)‖ = mm e ρ s ζ * (2 * Real.pi * ‖h' ζ 0‖) := by
      rw [norm_mul, norm_mul (2 * (Real.pi:ℂ)), npi, Complex.norm_real, Real.norm_of_nonneg m0]
    rw [a3]
    have a4 : ‖h' ζ 0‖ ≤ 2 * Real.pi * ‖h' ζ 0‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
    calc _ ≤ (8/ρ * mm e ρ s ζ) * (2 * Real.pi * ‖h' ζ 0‖) := by gcongr
      _ = _ := by ring

/-! ### geometry of the characteristic set -/

theorem psym_smul (a : Fin d → Fin d → Euc d → ℝ) (z η : Euc d) (c : ℝ) :
    principalSym a z (c • η) = c ^ 2 * principalSym a z η := by
  unfold principalSym
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp; ring

theorem psym_expand {n : ℕ} {a : Fin (n+1) → Fin (n+1) → Euc (n+1) → ℝ} (hs : ∀ i j z, a i j z = a j i z)
    (z : Euc (n+1)) (τ : ℝ) (ζ : Euc n) : principalSym a z (joinST τ ζ)
      = a 0 0 z * τ ^ 2 + 2 * (∑ j : Fin n, a 0 j.succ z * ζ j) * τ + principalSym a z (joinST 0 ζ) := by
  unfold principalSym
  simp only [Fin.sum_univ_succ]
  have e0 : ∀ t, (joinST t ζ) 0 = t := fun t => by simp [joinST]
  have ej : ∀ t (j : Fin n), (joinST t ζ) j.succ = ζ j := fun t j => by simp [joinST]
  simp only [e0, ej, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, a 0 j.succ z * τ * ζ j = (∑ j : Fin n, a 0 j.succ z * ζ j) * τ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j : Fin n, a j.succ 0 z * ζ j * τ = (∑ j : Fin n, a 0 j.succ z * ζ j) * τ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [hs j.succ 0]
  rw [h1, h2]; simp; ring

theorem form_pos {n : ℕ} {a : Fin (n+1) → Fin (n+1) → Euc (n+1) → ℝ} (hs : ∀ i j z, a i j z = a j i z)
    (hH : IsStrictlyHyperbolic n a) (z v : Euc (n+1)) (hv : v ≠ 0) :
    0 < 2 * (∑ j, a 0 j z * v j) ^ 2 - a 0 0 z * principalSym a z v := by
  have h00 := hH.1 z
  have hj := join_sp v
  set β := ∑ j : Fin n, a 0 j.succ z * (sp v) j with hβ
  have e1 : ∑ j, a 0 j z * v j = a 0 0 z * v 0 + β := by
    rw [Fin.sum_univ_succ, hβ]; rfl
  have e2 := psym_expand hs z (v 0) (sp v)
  rw [hj, ← hβ] at e2
  rw [e1, e2]
  have hsq : 0 < a 0 0 z ^ 2 := by positivity
  by_cases h0 : sp v = 0
  · have hb : β = 0 := by rw [hβ, h0]; simp
    have hc : principalSym a z (joinST 0 (sp v)) = 0 := by
      rw [h0]; unfold principalSym
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have : (joinST (0:ℝ) (0 : Euc n)) i = 0 := by refine Fin.cases ?_ (fun j => ?_) i <;> simp [joinST]
      rw [this]; ring
    have hv0 : v 0 ≠ 0 := fun h => hv (by
      rw [← hj, h, h0]; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [joinST])
    rw [hb, hc]
    have : 0 < v 0 ^ 2 := by positivity
    nlinarith [mul_pos hsq this]
  · obtain ⟨t1, t2, ht, hr⟩ := hH.2 z (sp v) h0
    have r1 := (hr t1).2 (Or.inl rfl)
    have r2 := (hr t2).2 (Or.inr rfl)
    rw [psym_expand hs, ← hβ] at r1 r2
    set γ := principalSym a z (joinST 0 (sp v))
    have h3 : a 0 0 z * (t1 + t2) + 2 * β = 0 := by
      have : (t1 - t2) * (a 0 0 z * (t1 + t2) + 2 * β) = 0 := by linear_combination r1 - r2
      exact (mul_eq_zero.1 this).resolve_left (by linarith [ht] |> fun h : t1 - t2 < 0 => h.ne)
    have hb : β = -(a 0 0 z * (t1 + t2)) / 2 := by linarith
    have hg : γ = a 0 0 z * (t1 * t2) := by rw [hb] at r1; linear_combination r1
    rw [hg, hb]
    have e : 2 * (a 0 0 z * v 0 + -(a 0 0 z * (t1 + t2)) / 2) ^ 2 - a 0 0 z * (a 0 0 z * v 0 ^ 2
        + 2 * (-(a 0 0 z * (t1 + t2)) / 2) * v 0 + a 0 0 z * (t1 * t2))
        = a 0 0 z ^ 2 * ((v 0 - (t1 + t2)/2) ^ 2 + ((t1 - t2)/2) ^ 2) := by ring
    rw [e]
    refine mul_pos hsq (add_pos_of_nonneg_of_pos (sq_nonneg _) ?_)
    have : (t1 - t2)/2 ≠ 0 := by intro h; linarith
    positivity

theorem psym_cont {a : Fin d → Fin d → Euc d → ℝ} (ha : ∀ i j, Continuous (a i j)) :
    Continuous (fun q : Euc d × Euc d => principalSym a q.1 q.2) := by
  unfold principalSym
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((ha i j).comp continuous_fst).mul (by fun_prop)).mul (by fun_prop)

theorem cone_smul {e v : Euc d} {r c : ℝ} (hc : 0 < c) : c • v ∈ cone e r ↔ v ∈ cone e r := by
  simp only [cone, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hc.le]
  have : c • v - (c * ‖v‖) • e = c • (v - ‖v‖ • e) := by module
  rw [this, norm_smul, Real.norm_of_nonneg hc.le]
  constructor
  · intro h; exact lt_of_mul_lt_mul_left (by linarith) hc.le
  · intro h; nlinarith

theorem sp_smul {n : ℕ} (c : ℝ) (v : Euc (n+1)) : sp (c • v) = c • sp v := by ext i; simp [sp]

theorem join_smul {n : ℕ} (c τ : ℝ) (ζ : Euc n) : c • joinST τ ζ = joinST (c * τ) (c • ζ) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [joinST]

theorem cone_ne {e v : Euc d} {r : ℝ} (h : v ∈ cone e r) (hr : 0 < r) : 0 < ‖v‖ := by
  simp only [cone, mem_ofPred_eq] at h
  have := norm_nonneg (v - ‖v‖ • e)
  by_contra h0
  have : ‖v‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
  rw [this] at h; simp at h; linarith [norm_nonneg v]

/-- a narrow closed-ball cone inside an open cone, away from the conormal -/
theorem sub_cone {n : ℕ} {τ : ℝ} {ξ : Euc n} (hξ : ξ ≠ 0) {Γ : Set (Euc (n+1))} (ho : IsOpen Γ)
    (hm : joinST τ ξ ∈ Γ) (hΓ : ∀ lam : ℝ, 0 < lam → ∀ η ∈ Γ, lam • η ∈ Γ) :
    ∃ e : Euc (n+1), ‖e‖ = 1 ∧ (∃ c : ℝ, 0 < c ∧ e = c • joinST τ ξ) ∧ ∃ r : ℝ, 0 < r ∧ cone e r ⊆ Γ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ v ∈ cone e r, |v 0| < C * ‖sp v‖ := by
  have hx : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hη : 0 < ‖joinST τ ξ‖ := hx.trans_le (join_ge τ ξ).2.1
  set c := ‖joinST τ ξ‖⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hη
  set e := c • joinST τ ξ with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, Real.norm_of_nonneg hc0.le, hc, inv_mul_cancel₀ hη.ne']
  obtain ⟨r0, hr0, hb⟩ := Metric.isOpen_iff.1 ho e (hΓ c hc0 _ hm)
  set σ := ‖sp e‖ with hσ
  have hσ0 : 0 < σ := by
    rw [hσ, he, sp_smul, sp_join, norm_smul, Real.norm_of_nonneg hc0.le]; positivity
  refine ⟨e, he1, ⟨c, hc0, rfl⟩, min r0 (σ/2), by positivity, fun v hv => ?_, 4/σ, by positivity, fun v hv => ?_⟩
  · have hv0 := cone_ne hv (by positivity)
    have h1 : ‖v‖⁻¹ • v ∈ Metric.ball e r0 := by
      rw [mem_ball_iff_norm]
      have h2 : ‖v‖⁻¹ • v - e = ‖v‖⁻¹ • (v - ‖v‖ • e) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hv0.ne', one_smul]
      rw [h2, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ hv0, mul_comm]
      simp only [cone, mem_ofPred_eq] at hv
      exact hv.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hv0.le)
    have := hΓ ‖v‖ hv0 _ (hb h1)
    rwa [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul] at this
  · have hv0 := cone_ne hv (by positivity)
    simp only [cone, mem_ofPred_eq] at hv
    have h1 : ‖sp v - ‖v‖ • sp e‖ ≤ σ/2 * ‖v‖ := by
      rw [← sp_smul, ← sp_sub]
      exact (sp_le _).trans (hv.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hv0.le))
    have h2 : ‖v‖ * σ ≤ ‖sp v‖ + ‖sp v - ‖v‖ • sp e‖ := by
      have := norm_sub_norm_le (‖v‖ • sp e) (sp v)
      rw [norm_smul, norm_norm, norm_sub_rev] at this; linarith
    have h3 : |v 0| ≤ ‖v‖ := by have := PiLp.norm_apply_le v 0; rwa [Real.norm_eq_abs] at this
    have h4 : σ/2 * ‖v‖ ≤ ‖sp v‖ := by linarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ hσ0]
    nlinarith

theorem geom {n : ℕ} {a : Fin (n+1) → Fin (n+1) → Euc (n+1) → ℝ} (ha : ∀ i j, Continuous (a i j))
    (hs : ∀ i j z, a i j z = a j i z) (hH : IsStrictlyHyperbolic n a) (p0 : Euc (n+1)) {ξ : Euc n} (hξ : ξ ≠ 0)
    {τ₁ τ₂ : ℝ} (hroots : ∀ τ : ℝ, principalSym a p0 (joinST τ ξ) = 0 → τ = τ₁ ∨ τ = τ₂)
    {e1 e2 : Euc (n+1)} (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (h1 : ∃ c : ℝ, 0 < c ∧ e1 = c • joinST τ₁ ξ)
    (h2 : ∃ c : ℝ, 0 < c ∧ e2 = c • joinST τ₂ ξ) {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, ‖z - p0‖ ≤ 1 → ∀ v : Euc (n+1), ‖v‖ = 1 → v ∉ cone e1 r1 → v ∉ cone e2 r2 →
      δ ≤ |principalSym a z v| + ‖sp v - ‖sp v‖ • (‖ξ‖⁻¹ • ξ)‖ + ‖z - p0‖ := by
  have hx : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  let X : Set (Euc (n+1) × Euc (n+1)) := Metric.closedBall p0 1 ×ˢ (Metric.sphere 0 1 ∩ ((cone e1 r1)ᶜ ∩ (cone e2 r2)ᶜ))
  have hX : IsCompact X := (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).inter_right
    ((cone_open e1 r1).isClosed_compl.inter (cone_open e2 r2).isClosed_compl))
  let f : Euc (n+1) × Euc (n+1) → ℝ := fun q =>
    |principalSym a q.1 q.2| + ‖sp q.2 - ‖sp q.2‖ • (‖ξ‖⁻¹ • ξ)‖ + ‖q.1 - p0‖
  have hsc : Continuous (fun q : Euc (n+1) × Euc (n+1) => sp q.2) := sp_cont.comp continuous_snd
  have hf : Continuous f := ((psym_cont ha).abs.add (hsc.sub (hsc.norm.smul continuous_const)).norm).add (by fun_prop)
  have hpos : ∀ q ∈ X, 0 < f q := by
    rintro ⟨z, v⟩ ⟨-, hv1, hv2, hv3⟩
    simp only [mem_sphere_zero_iff_norm] at hv1
    have n1 := abs_nonneg (principalSym a z v)
    have n2 := norm_nonneg (sp v - ‖sp v‖ • (‖ξ‖⁻¹ • ξ))
    have n3 := norm_nonneg (z - p0)
    by_contra hle
    have hle' : |principalSym a z v| + ‖sp v - ‖sp v‖ • (‖ξ‖⁻¹ • ξ)‖ + ‖z - p0‖ ≤ 0 := not_lt.1 hle
    have z1 : principalSym a z v = 0 := abs_eq_zero.1 (by linarith)
    have z2 : sp v = ‖sp v‖ • (‖ξ‖⁻¹ • ξ) := sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
    have z3 : z = p0 := sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
    subst z3
    have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv1; exact zero_ne_one hv1
    rcases (norm_nonneg (sp v)).eq_or_lt with hz | hz
    · have hsp : sp v = 0 := norm_eq_zero.1 hz.symm
      have := form_pos hs hH z v hv0
      rw [z1, Fin.sum_univ_succ] at this
      have e := psym_expand hs z (v 0) (sp v)
      rw [join_sp, z1, hsp] at e
      have c0 : principalSym a z (joinST 0 (0 : Euc n)) = 0 := by
        have : joinST (0:ℝ) (0 : Euc n) = (0:ℝ) • joinST (0:ℝ) (0 : Euc n) := by rw [join_smul]; simp
        rw [this, psym_smul]; ring
      rw [c0] at e
      simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, add_zero] at e
      have hv00 : v 0 = 0 := by
        have := (mul_eq_zero.1 e.symm).resolve_left (hH.1 z)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      apply hv0
      rw [← join_sp v, hv00, hsp]
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [joinST]
    · set k := ‖sp v‖ * ‖ξ‖⁻¹ with hk
      have hk0 : 0 < k := by positivity
      have hsp : sp v = k • ξ := by rw [hk, mul_smul]; exact z2
      have hv' : v = k • joinST (k⁻¹ * v 0) ξ := by
        rw [join_smul, ← hsp, ← mul_assoc, mul_inv_cancel₀ hk0.ne', one_mul, join_sp]
      have hr : principalSym a z (joinST (k⁻¹ * v 0) ξ) = 0 := by
        have h := z1
        rw [hv', psym_smul] at h
        exact (mul_eq_zero.1 h).resolve_left (by positivity)
      have fin : ∀ {τ : ℝ} {e' : Euc (n+1)} {r : ℝ}, 0 < r → ‖e'‖ = 1 → (∃ c : ℝ, 0 < c ∧ e' = c • joinST τ ξ) →
          k⁻¹ * v 0 = τ → v ∈ cone e' r := by
        rintro τ e' r hr he ⟨c, hc, hce⟩ hτ
        have h3 : v = (k * c⁻¹) • e' := by
          rw [hce, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one, ← hτ]; exact hv'
        rw [h3, cone_smul (by positivity)]
        simp only [cone, mem_ofPred_eq, he, one_smul, sub_self, norm_zero]; linarith
      rcases hroots _ hr with h | h
      · exact hv2 (fin hr1 he1 h1 h)
      · exact hv3 (fin hr2 he2 h2 h)
  obtain ⟨δ, hδ, hδ'⟩ := hX.exists_forall_le' hf.continuousOn hpos
  exact ⟨δ, hδ, fun z hz v hv c1 c2 => hδ' (z, v) ⟨by simpa [dist_eq_norm] using hz, by simpa using hv, c1, c2⟩⟩

theorem form_lower {n : ℕ} {a : Fin (n+1) → Fin (n+1) → Euc (n+1) → ℝ} (ha : ∀ i j, Continuous (a i j))
    (hs : ∀ i j z, a i j z = a j i z) (hH : IsStrictlyHyperbolic n a) (p0 : Euc (n+1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, ‖z - p0‖ ≤ 1 → ∀ v : Fin (n+1) → ℝ, c * ∑ i, v i ^ 2 ≤ 2 * (∑ j, a 0 j z * v j) ^ 2
      - a 0 0 z * ∑ i, ∑ j, a i j z * v i * v j := by
  let f : Euc (n+1) × Euc (n+1) → ℝ := fun q =>
    2 * (∑ j, a 0 j q.1 * q.2 j) ^ 2 - a 0 0 q.1 * principalSym a q.1 q.2
  have hf : Continuous f := by
    refine (continuous_const.mul ((continuous_finsetSum _ fun j _ => ((ha 0 j).comp continuous_fst).mul (by fun_prop)).pow 2)).sub
      (((ha 0 0).comp continuous_fst).mul (psym_cont ha))
  obtain ⟨c, hc, h⟩ := ((isCompact_closedBall p0 1).prod (isCompact_sphere (0 : Euc (n+1)) 1)).exists_forall_le'
    hf.continuousOn (a := 0) (fun q hq => form_pos hs hH q.1 q.2 (by
      intro h0; have := hq.2; rw [h0] at this; simp at this))
  refine ⟨c, hc, fun z hz v => ?_⟩
  set v' : Euc (n+1) := (WithLp.equiv 2 (Fin (n+1) → ℝ)).symm v with hv'
  have hvi : ∀ i, v' i = v i := fun i => rfl
  have hn : ∑ i, v i ^ 2 = ‖v'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [hvi]
  have hps : ∑ i, ∑ j, a i j z * v i * v j = principalSym a z v' := rfl
  rw [hn, hps]
  by_cases h0 : v' = 0
  · have : ∀ i, v i = 0 := fun i => by rw [← hvi, h0]; rfl
    rw [h0]; simp [this, principalSym]
  · have hp : 0 < ‖v'‖ := norm_pos_iff.2 h0
    have h1 := h (z, ‖v'‖⁻¹ • v') ⟨by simpa [dist_eq_norm] using hz, by
      simp [norm_smul, hp.ne']⟩
    simp only [f, psym_smul] at h1
    have e : ∑ j, a 0 j z * (‖v'‖⁻¹ • v') j = ‖v'‖⁻¹ * ∑ j, a 0 j z * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [hvi]; ring
    rw [e] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v'‖)
    refine h2.trans (le_of_eq ?_)
    field_simp

/-! ### assembly -/

/-- rapid decay, uniform on an elliptic cone and near zero frequency -/
theorem ell_dec {a : Fin d → Fin d → Euc d → ℝ} {b : Fin d → Euc d → ℂ} {c : Euc d → ℂ}
    {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hs : ∀ i j z, a i j z = a j i z)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hc : ContDiff ℝ ∞ c) {K : Set (Euc d)} (hK : IsCompact K)
    (hP : ∀ ψ, IsTestFun d ψ → tsupport ψ ⊆ K → T (transposeC a b c ψ) = 0)
    {Ω : Set (Euc d)} (hΩ : ∀ θ ∈ Ω, ‖θ‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hl : ∀ θ ∈ Ω, ∀ y, ε ≤ |principalSym a y θ|) {ψ : Euc d → ℂ} (hψ : IsTestFun d ψ) (hψK : tsupport ψ ⊆ K)
    (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, (1 ≤ ‖θ‖ → ‖θ‖⁻¹ • θ ∈ Ω) → J θ ^ N * ‖Fd T ψ θ‖ ≤ C := by
  obtain ⟨m, hm⟩ := elliptic hT ha hs hb hc hK hP hΩ hε hl
  obtain ⟨C1, hC10, hC1⟩ := hm (N + m) (BF.of_test (ι := Unit) hψ hψK)
  obtain ⟨m', hm'⟩ := BF.poly hT hK
  obtain ⟨C2, hC20, hC2⟩ := hm' (BF.of_test (ι := Unit) hψ hψK)
  refine ⟨2 ^ N * C1 + 2 ^ N * (C2 * 2 ^ m'), by positivity, fun θ hθ => ?_⟩
  have jp := J_pos θ
  rcases le_total 1 ‖θ‖ with h | h
  · have hp : 0 < ‖θ‖ := by linarith
    have h1 := hC1 () _ (hθ h) ‖θ‖ h
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul, pow_add, ← mul_assoc] at h1
    have h2 := le_of_mul_le_mul_right h1 (by positivity : 0 < ‖θ‖ ^ m)
    have h3 : J θ ^ N ≤ 2 ^ N * ‖θ‖ ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ jp.le (by unfold J; linarith) _
    calc _ ≤ (2 ^ N * ‖θ‖ ^ N) * ‖Fd T ψ θ‖ := by gcongr
      _ = 2 ^ N * (‖Fd T ψ θ‖ * ‖θ‖ ^ N) := by ring
      _ ≤ 2 ^ N * C1 := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h3 : J θ ≤ 2 := by unfold J; linarith
    have h4 : (1 + ‖θ‖) ^ m' ≤ 2 ^ m' := pow_le_pow_left₀ (by positivity) (by linarith) _
    calc _ ≤ 2 ^ N * (C2 * 2 ^ m') := by
          refine mul_le_mul (pow_le_pow_left₀ jp.le h3 _) ((hC2 () θ).trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- transfer of the hypothesis from one cutoff to all test functions supported where it is nonzero -/
theorem G2_piece {T : (Euc d → ℂ) → ℂ} (hT : IsDist d T) {φ₀ ψ : Euc d → ℂ} (h0 : IsTestFun d φ₀)
    (hψ : IsTestFun d ψ) (hne : ∀ y ∈ tsupport ψ, φ₀ y ≠ 0) {e : Euc d} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) {s : ℝ}
    {Γ : Set (Euc d)} (hΓ : cone e r ⊆ Γ)
    (hint : IntegrableOn (fun η : Euc d => (1 + ‖η‖ ^ 2) ^ s * ‖Fd T φ₀ η‖ ^ 2) Γ) :
    ∫⁻ η in cone e (r/2), (ENNReal.ofReal (J η ^ s) * ‖Fd T ψ η‖ₑ) ^ 2 ≠ ⊤ := by
  let g : Euc d → ℂ := fun y => ψ y * (φ₀ y)⁻¹
  have hg : IsTestFun d g := by
    refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, hψ.2.mul_right⟩
    by_cases hy : y ∈ tsupport ψ
    · exact hψ.1.contDiffAt.mul (h0.1.contDiffAt.inv (hne y hy))
    · have : g =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with x hx
        simp [g, image_eq_zero_of_notMem_tsupport hx]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hgψ : (fun y => g y * φ₀ y) = ψ := by
    funext y
    by_cases hy : y ∈ tsupport ψ
    · simp [g, mul_assoc, inv_mul_cancel₀ (hne y hy)]
    · simp [g, image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨κ, hκ, hκs, hκW⟩ := fcoef hg
  obtain ⟨m, hm⟩ := BF.poly hT h0.2.isCompact
  obtain ⟨CF, hCF, hFb⟩ := hm (BF.of_test (ι := Unit) h0 le_rfl)
  refine transfer (Fd_cont hT h0) hCF (fun θ => hFb () θ) hκ he hr
    (fromInt s (cone_open e r).measurableSet (hint.mono_set hΓ)) fun η => ?_
  have h1 := (conv_id hT h0 hg.1 hκs (fun k => by
      have := hκ.mul (p := fun v => ((((1 + ‖v‖) ^ k : ℝ)) : ℂ)) (by fun_prop) (C := 1) (l := k) zero_le_one
        (fun v => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul])
      refine this.integrable.norm.congr (Filter.Eventually.of_forall fun v => ?_)
      simp only [norm_mul]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]) hκW η).2
  rw [hgψ] at h1
  rw [h1]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  rw [← lintegral_sub_left_eq_self _ η]
  simp only [sub_sub_cancel, enorm_mul]

theorem sp_smooth {n : ℕ} : ContDiff ℝ ∞ (sp : Euc (n+1) → Euc n) := by
  rw [contDiff_euclidean]
  intro i
  change ContDiff ℝ ∞ (fun θ : Euc (n+1) => θ i.succ)
  fun_prop

theorem ch_join {n : ℕ} (τ t : ℝ) (ζ x : Euc n) :
    ch (joinST τ ζ) (joinST t x) = Complex.exp (-Complex.I * (t * τ : ℝ)) * ch ζ x := by
  unfold ch
  rw [← Complex.exp_add]
  congr 1
  simp only [joinST, PiLp.inner_apply, Fin.sum_univ_succ]
  simp; ring

theorem not_inWF {T : (Euc d → ℂ) → ℂ} {s : ℝ} {x₀ ξ₀ : Euc d} (h : ¬ InWFs d s T x₀ ξ₀) (h0 : ξ₀ ≠ 0) :
    ∃ (φ : Euc d → ℂ) (Γ : Set (Euc d)), IsTestFun d φ ∧ φ x₀ ≠ 0 ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧
      (∀ lam : ℝ, 0 < lam → ∀ η ∈ Γ, lam • η ∈ Γ) ∧
      IntegrableOn (fun η : Euc d => (1 + ‖η‖ ^ 2) ^ s * ‖Fd T φ η‖ ^ 2) Γ := by
  unfold InWFs at h
  rw [not_and, not_not] at h
  obtain ⟨φ, Γ, a1, a2, a3, a4, -, a6, a7⟩ := h h0
  exact ⟨φ, Γ, a1, a2, a3, a4, a6, a7⟩

theorem not_inWF' {T : (Euc d → ℂ) → ℂ} {s : ℝ} {x₀ ξ₀ : Euc d} {φ : Euc d → ℂ} (h1 : IsTestFun d φ)
    (h2 : φ x₀ ≠ 0) {r : ℝ} (hr : 0 < r) (h0 : ξ₀ ≠ 0)
    (h : IntegrableOn (fun η : Euc d => (1 + ‖η‖ ^ 2) ^ s * ‖Fd T φ η‖ ^ 2) (cone (‖ξ₀‖⁻¹ • ξ₀) r)) :
    ¬ InWFs d s T x₀ ξ₀ := by
  have hp : 0 < ‖ξ₀‖ := norm_pos_iff.2 h0
  rintro ⟨-, hn⟩
  refine hn ⟨φ, _, h1, h2, cone_open _ r, ?_, ?_, fun lam hl η hη => (cone_smul hl).2 hη, h⟩
  · simp only [cone, mem_ofPred_eq, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, sub_self, norm_zero]
    positivity
  · simp [cone]

end WF

open WF in
theorem WF.complexLowerOrder :
    ∀ (n : ℕ)
      (a : Fin (n + 1) → Fin (n + 1) → Euc (n + 1) → ℝ)
      (b : Fin (n + 1) → Euc (n + 1) → ℂ) (c : Euc (n + 1) → ℂ)
      (u₀ u₁ : (Euc n → ℂ) → ℂ)
      (u : (Euc (n + 1) → ℂ) → ℂ)
      (slice : ℝ → (Euc n → ℂ) → ℂ)
      (p ξ : Euc n) (s τ₁ τ₂ : ℝ),
      1 ≤ n →
      IsSmoothOpC n a b c →
      IsStrictlyHyperbolic n a →
      IsCompSuppDist n u₀ →
      IsCompSuppDist n u₁ →
      IsDist (n + 1) u →
      -- `P u = 0` in `𝒟'(ℝ × ℝⁿ)`
      (∀ ψ : Euc (n + 1) → ℂ, IsTestFun (n + 1) ψ → u (transposeC a b c ψ) = 0) →
      -- Cauchy restrictions `u|_Σ = u₀`, `(∂_t u)|_Σ = u₁`
      (∀ t : ℝ, IsDist n (slice t)) →
      (∀ φ : Euc n → ℂ, IsTestFun n φ → ContDiff ℝ 1 (fun t : ℝ => slice t φ)) →
      (∀ ψ : Euc (n + 1) → ℂ, IsTestFun (n + 1) ψ →
        u ψ = ∫ t : ℝ, slice t (fun x => ψ (joinST t x))) →
      (∀ φ : Euc n → ℂ, IsTestFun n φ → slice 0 φ = u₀ φ) →
      (∀ φ : Euc n → ℂ, IsTestFun n φ → deriv (fun t : ℝ => slice t φ) 0 = u₁ φ) →
      -- Characteristic covectors `η± = (τ±, ξ)` over `(p, ξ)`
      ξ ≠ 0 →
      (InWFs n s u₀ p ξ ∨ InWFs n (s - 1) u₁ p ξ) →
      τ₁ < τ₂ →
      (∀ τ : ℝ, principalSym a (joinST 0 p) (joinST τ ξ) = 0 ↔ τ = τ₁ ∨ τ = τ₂) →
      InWFs (n + 1) s u (joinST 0 p) (joinST τ₁ ξ) ∨
      InWFs (n + 1) s u (joinST 0 p) (joinST τ₂ ξ) := by
  intro n a b c u₀ u₁ u slice p ξ s τ₁ τ₂ hn hop hH hu0 hu1 hu hPu hsl hC1 hrep h0 h1 hξ hWF hτ hroots
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  obtain ⟨has, hbs, hcs⟩ := hop
  have ha : ∀ i j, ContDiff ℝ ∞ (a i j) := fun i j => (has i j).1
  have hs : ∀ i j z, a i j z = a j i z := fun i j => (has i j).2
  have hac : ∀ i j, Continuous (a i j) := fun i j => (ha i j).continuous
  set p0 := joinST 0 p with hp0
  have hx : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hne : ∀ τ, joinST τ ξ ≠ 0 := fun τ h => by
    have := (join_ge τ ξ).2.1; rw [h, norm_zero] at this; linarith
  obtain ⟨φ₁, Γ₁, f1, f1p, o1, m1, s1, i1⟩ := not_inWF hc1 (hne _)
  obtain ⟨φ₂, Γ₂, f2, f2p, o2, m2, s2, i2⟩ := not_inWF hc2 (hne _)
  obtain ⟨e1, he1, hce1, r1, hr1, hsub1, D1, hD1, hD1'⟩ := sub_cone hξ o1 m1 s1
  obtain ⟨e2, he2, hce2, r2, hr2, hsub2, D2, hD2, hD2'⟩ := sub_cone hξ o2 m2 s2
  obtain ⟨δ, hδ, hgeom⟩ := geom hac hs hH p0 hξ (fun τ => (hroots τ).1) he1 he2 hce1 hce2
    (half_pos hr1) (half_pos hr2)
  obtain ⟨cf, hcf, hform⟩ := form_lower hac hs hH p0
  set e : Euc n := ‖ξ‖⁻¹ • ξ with he
  have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']
  set ρ := min 1 (δ/3) with hρd
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  set C0 := D1 + D2 + 6/δ with hC0d
  have hC0 : 0 < C0 := by positivity
  set R := min 1 (δ/3) with hR
  have hR0 : 0 < R := lt_min one_pos (by positivity)
  -- modified coefficients
  let χb : ContDiffBump p0 := ⟨R/2, R, by positivity, by linarith⟩
  let Φ : Euc (n+1) → Euc (n+1) := fun z => p0 + χb z • (z - p0)
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_const.add (χb.contDiff.smul (contDiff_id.sub contDiff_const))
  have hΦR : ∀ z, ‖Φ z - p0‖ ≤ R := fun z => by
    simp only [Φ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χb.nonneg]
    by_cases hz : z ∈ Metric.ball p0 R
    · rw [mem_ball_iff_norm] at hz
      calc _ ≤ 1 * ‖z - p0‖ := by gcongr; exact χb.le_one
        _ ≤ R := by linarith
    · have : χb z = 0 := by
        by_contra h
        have := χb.support_eq ▸ (Function.mem_support.2 h)
        exact hz this
      rw [this, zero_mul]; exact hR0.le
  have hΦ1 : ∀ z, ‖Φ z - p0‖ ≤ 1 := fun z => (hΦR z).trans (min_le_left _ _)
  let A : Fin (n+1) → Fin (n+1) → Euc (n+1) → ℝ := fun i j z => a i j (Φ z)
  have hA : ∀ i j, ContDiff ℝ ∞ (A i j) := fun i j => (ha i j).comp hΦs
  have hAs : ∀ i j z, A i j z = A j i z := fun i j z => hs i j _
  have hAβ : ∀ i j, HasCompactSupport (fun z => A i j z - a i j p0) := fun i j => by
    refine HasCompactSupport.of_support_subset_isCompact χb.hasCompactSupport.isCompact ?_
    intro z hz
    refine subset_tsupport _ (Function.mem_support.2 fun h => hz ?_)
    simp [A, Φ, h]
  have hAeq : ∀ i j, ∀ z ∈ Metric.closedBall p0 (R/2), A i j z = a i j z := fun i j z hz => by
    have : χb z = 1 := χb.one_of_mem_closedBall hz
    simp [A, Φ, this]
  -- small compact set where the cutoffs do not vanish
  obtain ⟨r3, hr3, hr3'⟩ : ∃ r3 : ℝ, 0 < r3 ∧ ∀ z ∈ Metric.closedBall p0 r3, φ₁ z ≠ 0 ∧ φ₂ z ≠ 0 := by
    have h1 := (f1.1.continuous.continuousAt.eventually_ne f1p).and (f2.1.continuous.continuousAt.eventually_ne f2p)
    exact Metric.nhds_basis_closedBall.eventually_iff.1 h1
  set r := min r3 (R/2) with hrd
  have hr0 : 0 < r := lt_min hr3 (by positivity)
  set K := Metric.closedBall p0 r with hKd
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK1 : K ⊆ Metric.closedBall p0 r3 := Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hK2 : K ⊆ Metric.closedBall p0 (R/2) := Metric.closedBall_subset_closedBall (min_le_right _ _)
  have hP : ∀ ψ, IsTestFun (n+1) ψ → tsupport ψ ⊆ K → u (transposeC A b c ψ) = 0 := fun ψ hψ hψK => by
    have : transposeC A b c ψ = transposeC a b c ψ := by
      have h3 : ∀ i j, (fun w => (A i j w : ℂ) * ψ w) = fun w => (a i j w : ℂ) * ψ w := fun i j => by
        funext w
        by_cases hw : w ∈ tsupport ψ
        · rw [hAeq i j w (hK2 (hψK hw))]
        · rw [image_eq_zero_of_notMem_tsupport hw]; simp
      funext z; unfold transposeC; simp only [h3]
    rw [this]; exact hPu ψ hψ
  -- elliptic directions
  let Ω : Set (Euc (n+1)) := {v | ‖v‖ = 1 ∧ v ∉ cone e1 (r1/2) ∧ v ∉ cone e2 (r2/2) ∧
    (sp v ∈ cone e ρ ∨ C0 * ‖sp v‖ ≤ |v 0|)}
  have hell : ∀ v ∈ Ω, ∀ y, δ/3 ≤ |principalSym A y v| := by
    rintro v ⟨v1, v2, v3, v4⟩ y
    have h3 := hgeom (Φ y) (hΦ1 y) v v1 v2 v3
    have h4 : ‖Φ y - p0‖ ≤ δ/3 := (hΦR y).trans (min_le_right _ _)
    have h5 : ‖sp v - ‖sp v‖ • e‖ ≤ δ/3 := by
      have hsp1 : ‖sp v‖ ≤ 1 := v1 ▸ sp_le v
      rcases v4 with v4 | v4
      · simp only [cone, Set.mem_ofPred_eq] at v4
        calc _ ≤ ρ * ‖sp v‖ := v4.le
          _ ≤ ρ * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; exact min_le_right _ _
      · have h6 : |v 0| ≤ 1 := by
          have := PiLp.norm_apply_le v 0; rwa [Real.norm_eq_abs, v1] at this
        have h7 : 6/δ * ‖sp v‖ ≤ 1 := by
          have : 6/δ ≤ C0 := by rw [hC0d]; linarith
          exact (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans (v4.trans h6)
        have h8 : ‖sp v - ‖sp v‖ • e‖ ≤ 2 * ‖sp v‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, hen, norm_norm]; linarith
        rw [div_mul_eq_mul_div, div_le_one hδ] at h7
        linarith
    have h9 : principalSym A y v = principalSym a (Φ y) v := rfl
    rw [h9]; linarith
  have coneC : ∀ v, v ∈ cone e1 (r1/2) ∨ v ∈ cone e2 (r2/2) → |v 0| < C0 * ‖sp v‖ := by
    have q : 0 < 6/δ := by positivity
    rintro v (hv | hv)
    · refine (hD1' v (cone_mono hv hr1)).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [hC0d]; linarith
    · refine (hD2' v (cone_mono hv hr2)).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [hC0d]; linarith
  have toΩ : ∀ θ : Euc (n+1), θ ∉ cone e1 (r1/2) → θ ∉ cone e2 (r2/2) →
      (sp θ ∈ cone e ρ ∨ C0 * ‖sp θ‖ ≤ |θ 0|) → 1 ≤ ‖θ‖ → ‖θ‖⁻¹ • θ ∈ Ω := fun θ q1 q2 q3 q4 => by
    have hp : 0 < ‖θ‖ := by linarith
    have hp' : 0 < ‖θ‖⁻¹ := inv_pos.2 hp
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne'], fun h => q1 ((cone_smul hp').1 h),
      fun h => q2 ((cone_smul hp').1 h), ?_⟩
    rw [sp_smul, cone_smul hp']
    refine q3.imp_right fun h => ?_
    rw [norm_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_of_nonneg hp'.le, abs_of_pos hp']
    calc _ = ‖θ‖⁻¹ * (C0 * ‖sp θ‖) := by ring
      _ ≤ _ := by gcongr
  have dec := fun ψ (hψ : IsTestFun (n+1) ψ) (hψK : tsupport ψ ⊆ K) (N : ℕ) =>
    ell_dec hu hA hAs hbs hcs hK hP (Ω := Ω) (fun v hv => hv.1) (by positivity : 0 < δ/3) hell hψ hψK N
  have G1 : ∀ ψ, IsTestFun (n+1) ψ → tsupport ψ ⊆ K → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ θ, C0 * ‖sp θ‖ ≤ |θ 0| → J θ ^ N * ‖Fd u ψ θ‖ ≤ C := fun ψ hψ hψK N => by
    obtain ⟨C, hC, h⟩ := dec ψ hψ hψK N
    exact ⟨C, hC, fun θ hθ => h θ (toΩ θ (fun hh => absurd (coneC θ (Or.inl hh)) (not_lt.2 hθ))
      (fun hh => absurd (coneC θ (Or.inr hh)) (not_lt.2 hθ)) (Or.inr hθ))⟩
  have G2 : ∀ ψ, IsTestFun (n+1) ψ → tsupport ψ ⊆ K →
      ∫⁻ θ in E1 e ρ C0, (ENNReal.ofReal (J θ ^ s) * ‖Fd u ψ θ‖ₑ) ^ 2 ≠ ⊤ := fun ψ hψ hψK => by
    have g1 := G2_piece hu f1 hψ (fun y hy => (hr3' y (hK1 (hψK hy))).1) he1 hr1 hsub1 i1
    have g2 := G2_piece hu f2 hψ (fun y hy => (hr3' y (hK1 (hψK hy))).2) he2 hr2 hsub2 i2
    obtain ⟨S, hS⟩ := exists_nat_ge |s|
    obtain ⟨C, hC, h⟩ := dec ψ hψ hψK (S + (n+1+1))
    set f : Euc (n+1) → ENNReal := fun θ => (ENNReal.ofReal (J θ ^ s) * ‖Fd u ψ θ‖ₑ) ^ 2 with hf
    let E3 := E1 e ρ C0 \ (cone e1 (r1/2) ∪ cone e2 (r2/2))
    have mE3 : MeasurableSet E3 := (E1_open e ρ C0).measurableSet.diff
      ((cone_open _ _).measurableSet.union (cone_open _ _).measurableSet)
    have g3 : ∫⁻ θ in E3, f θ ≠ ⊤ := by
      have : ∫⁻ θ in E3, f θ ≤ ∫⁻ θ : Euc (n+1), ENNReal.ofReal C ^ 2 * kk θ := by
        refine (setLIntegral_mono' mE3 fun θ hθ => ?_).trans (setLIntegral_le_lintegral _ _)
        have h3 := h θ (toΩ θ (fun hh => hθ.2 (Or.inl hh)) (fun hh => hθ.2 (Or.inr hh)) (Or.inl hθ.1.1))
        have jp := J_pos θ
        have h4 : J θ ^ s * ‖Fd u ψ θ‖ ≤ C * (J θ ^ (n+1+1))⁻¹ := by
          have h5 : J θ ^ s ≤ J θ ^ S := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (J_one _) ((le_abs_self s).trans hS)
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          calc _ ≤ J θ ^ S * ‖Fd u ψ θ‖ * J θ ^ (n+1+1) := by gcongr
            _ = J θ ^ (S + (n+1+1)) * ‖Fd u ψ θ‖ := by ring
            _ ≤ C := h3
        have h6 : ENNReal.ofReal (J θ ^ s) * ‖Fd u ψ θ‖ₑ ≤ ENNReal.ofReal C * kk θ := by
          unfold kk
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
          exact ENNReal.ofReal_le_ofReal h4
        calc _ ≤ (ENNReal.ofReal C * kk θ) ^ 2 := pow_le_pow_left' h6 2
          _ = ENNReal.ofReal C ^ 2 * (kk θ * kk θ) := by ring
          _ ≤ _ := mul_le_mul' le_rfl (mul_le_of_le_one_left' (kk_le_one θ))
      refine ne_top_of_le_ne_top ?_ this
      rw [MeasureTheory.lintegral_const_mul' _ _ (by finiteness)]
      exact ENNReal.mul_ne_top (by finiteness) kk_int
    have cov : E1 e ρ C0 ⊆ (cone e1 (r1/2) ∪ cone e2 (r2/2)) ∪ E3 := fun θ hθ => by
      by_cases hh : θ ∈ cone e1 (r1/2) ∪ cone e2 (r2/2)
      · exact Or.inl hh
      · exact Or.inr ⟨hθ, hh⟩
    refine ne_top_of_le_ne_top ?_ ((MeasureTheory.lintegral_mono_set cov).trans
      ((MeasureTheory.lintegral_union_le _ _ _).trans (add_le_add (MeasureTheory.lintegral_union_le _ _ _) le_rfl)))
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨g1, g2⟩, g3⟩
  -- the product cutoff
  let ηt : ContDiffBump (0:ℝ) := ⟨r/4, r/2, by positivity, by linarith⟩
  let ηx : ContDiffBump p := ⟨r/4, r/2, by positivity, by linarith⟩
  let χ : Euc n → ℂ := fun x => ((ηx x : ℝ) : ℂ)
  let φ : Euc (n+1) → ℂ := fun θ => ((ηt (θ 0) : ℝ) : ℂ) * χ (sp θ)
  have hχ : IsTestFun n χ := ⟨ofReal_smooth ηx.contDiff, ηx.hasCompactSupport.comp_left (g := fun r : ℝ => (r:ℂ)) (by simp)⟩
  have hφs : ContDiff ℝ ∞ φ :=
    (Complex.ofRealCLM.contDiff.comp (ηt.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun θ : Euc (n+1) => θ 0))).mul
      (hχ.1.comp sp_smooth)
  have hφK : tsupport φ ⊆ K := by
    refine closure_minimal (fun θ hθ => ?_) Metric.isClosed_closedBall
    have q1 : ηt (θ 0) ≠ 0 := fun h => hθ (by simp [φ, h])
    have q2 : ηx (sp θ) ≠ 0 := fun h => hθ (by simp [φ, χ, h])
    have q3 : θ 0 ∈ Metric.ball (0:ℝ) (r/2) := ηt.support_eq ▸ (Function.mem_support.2 q1)
    have q4 : sp θ ∈ Metric.ball p (r/2) := ηx.support_eq ▸ (Function.mem_support.2 q2)
    rw [mem_ball_iff_norm] at q3 q4
    rw [mem_closedBall_iff_norm]
    have q5 := le_sp (θ - p0)
    have q6 : (θ - p0) 0 = θ 0 := by simp [hp0, joinST]
    rw [sp_sub, hp0, sp_join, ← hp0, q6] at q5
    rw [sub_zero, Real.norm_eq_abs] at q3
    linarith
  have hφ : IsTestFun (n+1) φ := ⟨hφs, hK.of_isClosed_subset (isClosed_tsupport _) hφK⟩
  obtain ⟨B, hB, hest⟩ := core hA hAs hAβ hcf (fun z v => hform (Φ z) (hΦ1 z) v) hbs hcs hu hK hP hφ hφK hen hρ hρ1 s
    hC0.le G1 G2
  -- identification of the partial Fourier transform
  have tc : ∀ ζ, IsTestFun n (fun x => χ x * ch ζ x) := fun ζ => test_ch hχ ζ
  let h : Euc n → ℝ → ℂ := fun ζ t => ((ηt t : ℝ) : ℂ) * slice t (fun x => χ x * ch ζ x)
  have hηs : ContDiff ℝ 1 (fun t : ℝ => ((ηt t : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp ηt.contDiff
  have hhs : ∀ ζ, ContDiff ℝ 1 (h ζ) := fun ζ => hηs.mul (hC1 _ (tc ζ))
  have hhc : ∀ ζ, HasCompactSupport (h ζ) := fun ζ =>
    (ηt.hasCompactSupport.comp_left (g := fun r : ℝ => (r:ℂ)) (by simp)).mul_right
  have hFh : ∀ τ ζ, Fd u φ (joinST τ ζ) = ∫ t : ℝ, h ζ t * Complex.exp (-Complex.I * (t * τ : ℝ)) := fun τ ζ => by
    unfold Fd
    rw [hrep _ (test_ch hφ _)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have q : (fun x => φ (joinST t x) * ch (joinST τ ζ) (joinST t x)) = fun x =>
        (((ηt t : ℝ) : ℂ) * Complex.exp (-Complex.I * (t * τ : ℝ))) * (χ x * ch ζ x) := by
      funext x
      have : (joinST t x) 0 = t := by simp [joinST]
      simp only [φ, this, sp_join, ch_join]; ring
    simp only [q]
    rw [(hsl t).2.1 _ _ (tc ζ)]
    simp only [h]; ring
  have hdc : ∀ ζ, Continuous (deriv (h ζ)) := fun ζ => (hhs ζ).continuous_deriv le_rfl
  have hdi : ∀ ζ, MeasureTheory.Integrable (deriv (h ζ)) := fun ζ =>
    (hdc ζ).integrable_of_hasCompactSupport (hhc ζ).deriv
  have hhi : ∀ ζ, MeasureTheory.Integrable (h ζ) := fun ζ => (hhs ζ).continuous.integrable_of_hasCompactSupport (hhc ζ)
  have hFh' : ∀ τ ζ, Complex.I * τ * Fd u φ (joinST τ ζ)
      = ∫ t : ℝ, deriv (h ζ) t * Complex.exp (-Complex.I * (t * τ : ℝ)) := fun τ ζ => by
    rw [hFh]
    have hv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (t * τ : ℝ)))
        (Complex.exp (-Complex.I * (t * τ : ℝ)) * (-Complex.I * τ)) t := fun t => by
      have q1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have q2 := ((q1.mul_const (τ:ℂ)).const_mul (-Complex.I)).cexp
      simpa using q2
    have ec : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (t * τ : ℝ))) := by fun_prop
    have := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (u := h ζ)
      (v := fun t : ℝ => Complex.exp (-Complex.I * (t * τ : ℝ))) (u' := deriv (h ζ))
      (v' := fun t : ℝ => Complex.exp (-Complex.I * (t * τ : ℝ)) * (-Complex.I * τ))
      (fun t _ => ((hhs ζ).differentiable (by simp) t).hasDerivAt) (fun t _ => hv t)
      (((hhs ζ).continuous.mul (ec.mul continuous_const)).integrable_of_hasCompactSupport (hhc ζ).mul_right)
      (((hdc ζ).mul ec).integrable_of_hasCompactSupport (hhc ζ).deriv.mul_right)
      (((hhs ζ).continuous.mul ec).integrable_of_hasCompactSupport (hhc ζ).mul_right)
    have q3 : ∫ t : ℝ, h ζ t * (Complex.exp (-Complex.I * (t * τ : ℝ)) * (-Complex.I * τ))
        = (-Complex.I * τ) * ∫ t : ℝ, h ζ t * Complex.exp (-Complex.I * (t * τ : ℝ)) := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only; ring)
    rw [q3] at this
    linear_combination -this
  have hη1 : ∀ᶠ t in nhds (0:ℝ), ηt t = 1 := ηt.eventuallyEq_one
  have hh0 : ∀ ζ, h ζ 0 = Fd u₀ χ ζ := fun ζ => by
    simp only [h, hη1.self_of_nhds]
    rw [h0 _ (tc ζ)]; simp [Fd]
  have hh1 : ∀ ζ, deriv (h ζ) 0 = Fd u₁ χ ζ := fun ζ => by
    have q : h ζ =ᶠ[nhds 0] fun t => slice t (fun x => χ x * ch ζ x) := by
      filter_upwards [hη1] with t ht
      simp [h, ht]
    rw [q.deriv_eq, h1 _ (tc ζ)]; rfl
  obtain ⟨z1, z2⟩ := finish (h := h) (h' := fun ζ => deriv (h ζ)) hρ s (Fd_cont hu hφ) hB hest (fun ζ => (hhs ζ).continuous) hhi hdc hdi hFh hFh'
    (by simp only [hh0]; exact Fd_cont hu0.1 hχ) (by simp only [hh1]; exact Fd_cont hu1.1 hχ)
  simp only [hh0] at z1
  simp only [hh1] at z2
  have hχp : χ p ≠ 0 := by
    have : ηx p = 1 := ηx.one_of_mem_closedBall (Metric.mem_closedBall_self ηx.rIn_pos.le)
    simp [χ, this]
  rcases hWF with hw | hw
  · exact not_inWF' hχ hχp (by positivity) hξ z1 hw
  · exact not_inWF' hχ hχp (by positivity) hξ z2 hw


theorem OMA.solution : type_of% @OMA.S_mo_294829.main := by
  intro n a b c u₀ u₁ u slice p ξ s τ₁ τ₂ hn hop
  exact WF.complexLowerOrder n a (fun i z => (b i z : ℂ)) (fun z => (c z : ℂ))
    u₀ u₁ u slice p ξ s τ₁ τ₂ hn
    ⟨hop.1, fun i => WF.ofReal_smooth (hop.2.1 i), WF.ofReal_smooth hop.2.2⟩
