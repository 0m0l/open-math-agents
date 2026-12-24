-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_490419
import Mathlib
open Filter Metric Set Topology OMA.S_mo_490419
open Int (fract)
open scoped NNReal
namespace Mo490419
noncomputable section
structure k_w where
  w : ℝ
  hw_pos : 0 < w
  hw_lt : w < 1 / 1000
  hw_le : w ≤ 1 / 10000000
  f : ℝ → ℝ
  hf_c1 : ContDiff ℝ 1 f
  hf_per : ∀ z, f (z + 1) = f z + 1
  hf_deriv_pos : ∀ z, 0 < deriv f z
  h : ℝ → ℝ
  hh_per : ∀ z, h (z + 1) = h z + 1
  hh_conj : ∀ z, h (f z) = h z + Real.sqrt 2
  dC : ℝ → ℝ
  hdC_c1 : ContDiff ℝ 1 dC
  hdC_per : ∀ z, dC (z + 1) = dC z
  hdC_nonneg : ∀ z, 0 ≤ dC z
  hdC_le_one : ∀ z, dC z ≤ 1
  hdC_inv : ∀ z, dC (f z) = 0 ↔ dC z = 0
  hdC_exists_zero : ∃ z, dC z = 0
  hdC_pos_gap : ∀ z, w / 2 < z → z < 1 - w / 2 → 0 < dC z
structure z_3 where
  w : ℝ
  hw_pos : 0 < w
  hw_le : w ≤ 1 / 10000000
  wSusp : ℝ → ℝ → ℝ
  hwSusp_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => wSusp p.1 p.2)
  hwSusp_per_θ : ∀ θ φ, wSusp (θ + 1) φ = wSusp θ φ
  hwSusp_per_φ : ∀ θ φ, wSusp θ (φ + 1) = wSusp θ φ
  dM : ℝ → ℝ → ℝ
  hdM_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => dM p.1 p.2)
  hdM_per_θ : ∀ θ φ, dM (θ + 1) φ = dM θ φ
  hdM_per_φ : ∀ θ φ, dM θ (φ + 1) = dM θ φ
  hdM_nonneg : ∀ θ φ, 0 ≤ dM θ φ
  hdM_le_one : ∀ θ φ, dM θ φ ≤ 1
  hdM_pos_square : ∀ {θ φ}, 3 * w / 4 ≤ fract θ →
    w / 2 < fract φ → fract φ < 1 - w / 2 → 0 < dM θ φ
  h_trapped_susp : ∃ φ0 : ℝ → ℝ,
    (∀ t, HasDerivAt φ0 (wSusp t (φ0 t)) t) ∧ (∀ t, dM t (φ0 t) = 0)
  h_no_per_susp : ∀ {θ φ : ℝ → ℝ} {T : ℝ}, 0 < T →
    (∀ t, HasDerivAt θ 1 t) →
    (∀ t, HasDerivAt φ (wSusp (θ t) (φ t)) t) →
    (∃ m : ℤ, θ T = θ 0 + m) → (∃ n : ℤ, φ T = φ 0 + n) → False
structure y_n where
  V : Space → Space
  hV_c1 : ContDiff ℝ 1 V
  hV_outside : ∀ u : Space, ¬ (|u 0| < 5 / 8 ∧ |u 1| < 5 / 8 ∧ |u 2| < 5 / 8) →
    V u = !₂[(0 : ℝ), 0, -1]
  hV_ne_zero : ∀ u : Space, V u ≠ 0
  hV_trapped : ∃ γ : ℝ → Space,
    (∀ t, HasDerivAt γ (V (γ t)) t) ∧
    (∀ t, |γ t 0| < 3 / 4 ∧ |γ t 1| < 3 / 4 ∧ |γ t 2| < 3 / 4)
  hV_no_periodic : ∀ (γ : ℝ → Space) (T : ℝ), 0 < T →
    (∀ t, HasDerivAt γ (V (γ t)) t) → γ T ≠ γ 0
  hV_mirror : ∀ (γ : ℝ → Space) (t₁ t₂ : ℝ), t₁ < t₂ →
    (∀ t ∈ Icc t₁ t₂, HasDerivAt γ (V (γ t)) t) →
    (∀ t ∈ Ioo t₁ t₂, |γ t 0| < 3 / 4 ∧ |γ t 1| < 3 / 4 ∧ |γ t 2| < 3 / 4) →
    γ t₁ 2 = 3 / 4 →
    ¬ (|γ t₂ 0| < 3 / 4 ∧ |γ t₂ 1| < 3 / 4 ∧ |γ t₂ 2| < 3 / 4) →
    γ t₂ 0 = γ t₁ 0 ∧ γ t₂ 1 = γ t₁ 1 ∧ γ t₂ 2 = -(3 / 4)
section Sec1ODE
lemma v_4 {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F]
    (f : E → F) (hf : Continuous f) (R : ℝ) (h0 : ∀ x, R ≤ ‖x‖ → f x = 0) :
    ∃ M : ℝ≥0, ∀ x, ‖f x‖ ≤ M := by
  have hc : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact (hC x (by simpa [mem_closedBall, dist_zero_right] using hx)).trans (le_max_left _ _)
  · rw [h0 x (le_of_not_ge hx), norm_zero]; exact le_max_right _ _
lemma w_s {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F]
    (f : E → F) (hf : Continuous f) (R : ℝ) (h0 : ∀ x, R ≤ ‖x‖ → f x = 0) :
    UniformContinuous f := by
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) ?_
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx
    simp only [mem_closedBall, dist_zero_right]
    by_contra h
    exact hx (h0 x (le_of_not_ge h))
  exact hcs.uniformContinuous_of_continuous hf
lemma u_j {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (R : ℝ) (h0 : ∀ x, R ≤ ‖x‖ → X x = 0)
    (x : E) (hx : R + 1 ≤ ‖x‖) : fderiv ℝ X x = 0 := by
  have hev : X =ᶠ[𝓝 x] fun _ => (0 : E) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show R < ‖x‖ by linarith)]
      with y hy
    exact h0 y hy.le
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_const (0 : E) x).fderiv
lemma v_h {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (X : E → E) (M K : ℝ≥0)
    (hM : ∀ x, ‖X x‖ ≤ M) (hK : LipschitzWith K X) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (X (γ t)) t := by
  have hloc : ∀ n : ℕ, ∃ γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        HasDerivWithinAt γ (X (γ t)) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) t := by
    intro n
    have hT : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let t₀ : Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := ⟨0, by linarith, by linarith⟩
    have hpl : IsPicardLindelof (fun _ => X) t₀ x₀ (M * ⟨(n : ℝ) + 1, hT.le⟩) 0 M K :=
      { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hM x
        mul_max_le := by
          simp only [t₀, sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_zero]
          exact le_refl _ }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose γn hγn0 hγnd using hloc
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), γn m t = γn n t := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have hsub : Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) ⊆ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hsub_oo : Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1) ⊆ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
      Ioo_subset_Ioo (by linarith) (by linarith)
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => X) (s := fun _ => univ) (K := K)
      (t₀ := 0) (fun _ _ => hK.lipschitzOnWith) ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], by positivity⟩
      (HasDerivWithinAt.continuousOn fun t ht => hγnd m t ht)
      (fun t ht => (hγnd m t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ => trivial)
      ((HasDerivWithinAt.continuousOn fun t ht => hγnd n t ht).mono hsub)
      (fun t ht => (hγnd n t (Ioo_subset_Icc_self (hsub_oo ht))).hasDerivAt
        (Icc_mem_nhds (hsub_oo ht).1 (hsub_oo ht).2))
      (fun _ _ => trivial) (by rw [hγn0, hγn0])
  let γ : ℝ → E := fun t => γn (Nat.ceil |t|) t
  have hγ_eq : ∀ n : ℕ, ∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), γ t = γn n t := by
    intro n t ht
    let m := Nat.ceil |t|
    have hm_mem : t ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
      have h1 : |t| ≤ (m : ℝ) := Nat.le_ceil |t|
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    rcases le_total m n with h | h
    · exact hagree m n h t hm_mem
    · exact (hagree n m h t (Ioo_subset_Icc_self ht)).symm
  refine ⟨γ, ?_, fun t => ?_⟩
  · have h0 : (0 : ℝ) ∈ Ioo (-(((0 : ℕ) : ℝ) + 1)) (((0 : ℕ) : ℝ) + 1) := by norm_num
    rw [hγ_eq 0 0 h0, hγn0]
  · let n := Nat.ceil |t|
    have ht : t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      have h1 : |t| ≤ (n : ℝ) := Nat.le_ceil |t|
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have hd : HasDerivAt (γn n) (X (γn n t)) t :=
      (hγnd n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hev : γ =ᶠ[𝓝 t] γn n := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hγ_eq n s hs
    rw [hγ_eq n t ht]
    exact hd.congr_of_eventuallyEq hev
lemma zb0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (K : ℝ≥0) (hK : LipschitzWith K X)
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (X (f t)) t)
    (hg : ∀ t, HasDerivAt g (X (g t)) t) (t : ℝ) :
    dist (f t) (g t) ≤ dist (f 0) (g 0) * Real.exp (K * |t|) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have := dist_le_of_trajectories_ODE (v := fun _ => X) (fun _ => hK)
      (continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt).continuousOn
      (fun s _ => (hf s).hasDerivWithinAt)
      (continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt).continuousOn
      (fun s _ => (hg s).hasDerivWithinAt)
      (le_refl (dist (f 0) (g 0))) t ⟨ht, le_refl t⟩
    simpa only [sub_zero] using this
  · rw [abs_of_neg ht]
    have hK' : LipschitzWith K (fun y => -X y) :=
      LipschitzWith.of_dist_le_mul fun u v => by
        rw [dist_neg_neg]; exact hK.dist_le_mul u v
    have hf' : ∀ s, HasDerivAt (fun u => f (-u)) (-X (f (-s))) s := fun s => by
      have h1 := (hf (-s)).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using h1
    have hg' : ∀ s, HasDerivAt (fun u => g (-u)) (-X (g (-s))) s := fun s => by
      have h1 := (hg (-s)).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using h1
    have h0 : dist (f (-0)) (g (-0)) ≤ dist (f 0) (g 0) := by simp
    have := dist_le_of_trajectories_ODE (v := fun _ y => -X y) (fun _ => hK')
      (continuous_iff_continuousAt.mpr fun s => (hf' s).continuousAt).continuousOn
      (fun s _ => (hf' s).hasDerivWithinAt)
      (continuous_iff_continuousAt.mpr fun s => (hg' s).continuousAt).continuousOn
      (fun s _ => (hg' s).hasDerivWithinAt)
      h0 (-t) ⟨by linarith, le_refl (-t)⟩
    simpa only [neg_neg, sub_zero] using this
lemma j_2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ℝ → F →L[ℝ] F) (hAc : Continuous A) (K : ℝ≥0) (hAK : ∀ t, ‖A t‖ ≤ K)
    (t₀ : ℝ) (y₀ : F) :
    let δ : ℝ := 1 / (2 * (K : ℝ) + 1)
    ∃ α : ℝ → F, α t₀ = y₀ ∧
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivWithinAt α (A t (α t)) (Icc (t₀ - δ) (t₀ + δ)) t := by
  intro δ
  have hδ : 0 < δ := by positivity
  let a : ℝ≥0 := ‖y₀‖₊ + 1
  let L : ℝ≥0 := K * (‖y₀‖₊ + a)
  let t0 : Icc (t₀ - δ) (t₀ + δ) := ⟨t₀, by linarith, by linarith⟩
  have hpl : IsPicardLindelof (fun t y => A t y) t0 y₀ a 0 L K :=
    { lipschitzOnWith := fun t _ => by
        refine LipschitzWith.lipschitzOnWith ?_
        refine LipschitzWith.of_dist_le_mul fun u v => ?_
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact (A t).le_opNorm (u - v) |>.trans (mul_le_mul_of_nonneg_right (hAK t) (norm_nonneg _))
      continuousOn := fun y _ => ((ContinuousLinearMap.apply ℝ F y).continuous.comp hAc).continuousOn
      norm_le := fun t _ y hy => by
        have hy' : ‖y‖ ≤ ‖y₀‖ + a := by
          have h1 : ‖y - y₀‖ ≤ a := by simpa [mem_closedBall, dist_eq_norm] using hy
          calc ‖y‖ = ‖(y - y₀) + y₀‖ := by abel_nf
            _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
            _ ≤ a + ‖y₀‖ := by linarith
            _ = ‖y₀‖ + a := by ring
        calc ‖A t y‖ ≤ ‖A t‖ * ‖y‖ := (A t).le_opNorm y
          _ ≤ K * (‖y₀‖ + a) := mul_le_mul (hAK t) hy' (norm_nonneg _) K.coe_nonneg
          _ = L := by simp [L]
      mul_max_le := by
        have hmax : max (t₀ + δ - t₀) (t₀ - (t₀ - δ)) = δ := by
          rw [add_sub_cancel_left, sub_sub_cancel, max_self]
        simp only [t0, hmax, NNReal.coe_zero, sub_zero, L, a, NNReal.coe_mul, NNReal.coe_add,
          NNReal.coe_one, coe_nnnorm]
        have hpos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
        rw [show δ = 1 / (2 * (K : ℝ) + 1) from rfl, mul_one_div, div_le_iff₀ hpos]
        have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
        have hy0 : (0 : ℝ) ≤ ‖y₀‖ := norm_nonneg y₀
        nlinarith }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
lemma j_p {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ℝ → F →L[ℝ] F) (hAc : Continuous A) (K : ℝ≥0) (hAK : ∀ t, ‖A t‖ ≤ K) (y₀ : F) :
    let δ : ℝ := 1 / (2 * (K : ℝ) + 1)
    ∀ n : ℕ, ∃ α : ℝ → F, α 0 = y₀ ∧
      ∀ t ∈ Icc (0 : ℝ) ((n + 1 : ℕ) * δ),
        HasDerivWithinAt α (A t (α t)) (Icc 0 ((n + 1 : ℕ) * δ)) t := by
  intro δ n
  have hδ : 0 < δ := by positivity
  induction n with
  | zero =>
    obtain ⟨α, hα0, hαd⟩ := j_2 A hAc K hAK 0 y₀
    refine ⟨α, hα0, fun t ht => ?_⟩
    have hsub : Icc (0 : ℝ) ((0 + 1 : ℕ) * δ) ⊆ Icc (0 - δ) (0 + δ) := by
      simp only [zero_add, Nat.cast_one, one_mul, zero_sub]
      exact Icc_subset_Icc_left (by linarith)
    exact (hαd t (hsub ht)).mono hsub
  | succ n ih =>
    obtain ⟨α, hα0, hαd⟩ := ih
    let T : ℝ := ((n + 1 : ℕ) : ℝ) * δ
    have hT : 0 < T := by positivity
    obtain ⟨β, hβ0, hβd⟩ := j_2 A hAc K hAK T (α T)
    let γ : ℝ → F := fun t => if t ≤ T then α t else β t
    have hn_eq : ((n + 2 : ℕ) : ℝ) * δ = T + δ := by simp [T]; ring
    have hγ_eq_α : EqOn γ α (Icc 0 T) := fun t ht => if_pos ht.2
    have hγ_eq_β : EqOn γ β (Icc T (T + δ)) := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · simp [γ, hβ0]
      · exact if_neg (not_le.mpr hlt)
    refine ⟨γ, by simp [γ, hT.le, hα0], fun t ht => ?_⟩
    rw [hn_eq] at ht ⊢
    rcases lt_trichotomy t T with hlt | rfl | hgt
    · have hd := hαd t ⟨ht.1, hlt.le⟩
      have hmem : Icc 0 T ∈ 𝓝[Icc 0 (T + δ)] t :=
        mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hlt, fun s hs => ⟨hs.2.1, le_of_lt hs.1⟩⟩
      have hev : γ =ᶠ[𝓝[Icc 0 (T + δ)] t] α := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
        exact if_pos (le_of_lt hs)
      have hγt : γ t = α t := if_pos hlt.le
      rw [hγt]
      exact (hd.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev hγt
    · have hγT : γ T = α T := if_pos (le_refl T)
      have hleft : HasDerivWithinAt γ (A T (γ T)) (Icc 0 T) T := by
        rw [hγT]
        exact (hαd T ⟨hT.le, le_refl T⟩).congr hγ_eq_α hγT
      have hright : HasDerivWithinAt γ (A T (γ T)) (Icc T (T + δ)) T := by
        have h1 := (hβd T ⟨by linarith, by linarith⟩).mono (Icc_subset_Icc_left (by linarith : T - δ ≤ T))
        rw [hβ0] at h1
        rw [hγT]
        exact h1.congr hγ_eq_β (by rw [hγT, hβ0])
      rw [← Icc_union_Icc_eq_Icc hT.le (by linarith : T ≤ T + δ)]
      exact hleft.union hright
    · have hd := (hβd t ⟨by linarith, ht.2⟩).mono (Icc_subset_Icc_left (by linarith : T - δ ≤ T))
      have hmem : Icc T (T + δ) ∈ 𝓝[Icc 0 (T + δ)] t :=
        mem_nhdsWithin.mpr ⟨Ioi T, isOpen_Ioi, hgt, fun s hs => ⟨le_of_lt hs.1, hs.2.2⟩⟩
      have hev : γ =ᶠ[𝓝[Icc 0 (T + δ)] t] β := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
        exact if_neg (not_le.mpr hs)
      have hγt : γ t = β t := if_neg (not_le.mpr hgt)
      rw [hγt]
      exact (hd.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev hγt
lemma k_m {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ℝ → F →L[ℝ] F) (hAc : Continuous A) (K : ℝ≥0) (hAK : ∀ t, ‖A t‖ ≤ K) (y₀ : F) :
    ∃ γ : ℝ → F, γ 0 = y₀ ∧ ∀ t, HasDerivAt γ (A t (γ t)) t := by
  let δ : ℝ := 1 / (2 * (K : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hlip : ∀ t, LipschitzWith K (fun y : F => A t y) := fun t =>
    LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (A t).le_opNorm (u - v) |>.trans (mul_le_mul_of_nonneg_right (hAK t) (norm_nonneg _))
  have hpos_sol := j_p A hAc K hAK y₀
  have hneg_sol : ∀ n : ℕ, ∃ α : ℝ → F, α 0 = y₀ ∧
      ∀ t ∈ Icc (-(((n + 1 : ℕ) : ℝ) * δ)) (0 : ℝ),
        HasDerivWithinAt α (A t (α t)) (Icc (-(((n + 1 : ℕ) : ℝ) * δ)) 0) t := by
    have hAc' : Continuous (fun t => -A (-t)) := (hAc.comp continuous_neg).neg
    have hAK' : ∀ t, ‖-A (-t)‖ ≤ K := fun t => by rw [norm_neg]; exact hAK (-t)
    intro n
    obtain ⟨β, hβ0, hβd⟩ := j_p (fun t => -A (-t)) hAc' K hAK' y₀ n
    refine ⟨fun t => β (-t), by simp [hβ0], fun t ht => ?_⟩
    have hmaps : MapsTo Neg.neg (Icc (-(((n + 1 : ℕ) : ℝ) * δ)) 0)
        (Icc 0 (((n + 1 : ℕ) : ℝ) * δ)) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 := (hβd (-t) (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps
    simpa [Function.comp_def] using h1
  have hfull : ∀ n : ℕ, ∃ γ : ℝ → F, γ 0 = y₀ ∧
      ∀ t ∈ Icc (-(((n + 1 : ℕ) : ℝ) * δ)) (((n + 1 : ℕ) : ℝ) * δ),
        HasDerivWithinAt γ (A t (γ t))
          (Icc (-(((n + 1 : ℕ) : ℝ) * δ)) (((n + 1 : ℕ) : ℝ) * δ)) t := by
    intro n
    obtain ⟨α, hα0, hαd⟩ := hpos_sol n
    obtain ⟨β, hβ0, hβd⟩ := hneg_sol n
    let γ : ℝ → F := fun t => if 0 ≤ t then α t else β t
    let T : ℝ := ((n + 1 : ℕ) : ℝ) * δ
    have hT : 0 < T := by positivity
    have hγ_eq_α : EqOn γ α (Icc 0 T) := fun t ht => if_pos ht.1
    have hγ_eq_β : EqOn γ β (Icc (-T) 0) := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp [γ, hα0, hβ0]
      · exact if_neg (not_le.mpr hlt)
    refine ⟨γ, by simp [γ, hα0], fun t ht => ?_⟩
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hd := hβd t ⟨ht.1, hlt.le⟩
      have hmem : Icc (-T) 0 ∈ 𝓝[Icc (-T) T] t :=
        mem_nhdsWithin.mpr ⟨Iio 0, isOpen_Iio, hlt, fun s hs => ⟨hs.2.1, le_of_lt hs.1⟩⟩
      have hev : γ =ᶠ[𝓝[Icc (-T) T] t] β := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
        exact if_neg (not_le.mpr hs)
      have hγt : γ t = β t := if_neg (not_le.mpr hlt)
      rw [hγt]
      exact (hd.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev hγt
    · have hγ0 : γ 0 = y₀ := by simp [γ, hα0]
      have hleft : HasDerivWithinAt γ (A 0 (γ 0)) (Icc (-T) 0) 0 := by
        have h1 := hβd 0 ⟨by linarith, le_refl _⟩
        rw [hβ0] at h1; rw [hγ0]
        exact h1.congr hγ_eq_β (by rw [hγ0, hβ0])
      have hright : HasDerivWithinAt γ (A 0 (γ 0)) (Icc 0 T) 0 := by
        have h1 := hαd 0 ⟨le_refl _, hT.le⟩
        rw [hα0] at h1; rw [hγ0]
        exact h1.congr hγ_eq_α (by rw [hγ0, hα0])
      rw [← Icc_union_Icc_eq_Icc (by linarith : -T ≤ 0) hT.le]
      exact hleft.union hright
    · have hd := hαd t ⟨hgt.le, ht.2⟩
      have hmem : Icc 0 T ∈ 𝓝[Icc (-T) T] t :=
        mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hgt, fun s hs => ⟨le_of_lt hs.1, hs.2.2⟩⟩
      have hev : γ =ᶠ[𝓝[Icc (-T) T] t] α := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
        exact if_pos (le_of_lt hs)
      have hγt : γ t = α t := if_pos hgt.le
      rw [hγt]
      exact (hd.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev hγt
  choose γn hγn0 hγnd using hfull
  have hagree : ∀ m n : ℕ, m ≤ n →
      ∀ t ∈ Icc (-(((m + 1 : ℕ) : ℝ) * δ)) (((m + 1 : ℕ) : ℝ) * δ), γn m t = γn n t := by
    intro m n hmn
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * δ := by positivity
    have hmn' : ((m + 1 : ℕ) : ℝ) * δ ≤ ((n + 1 : ℕ) : ℝ) * δ := by gcongr
    have hsub : Icc (-(((m + 1 : ℕ) : ℝ) * δ)) (((m + 1 : ℕ) : ℝ) * δ) ⊆
        Icc (-(((n + 1 : ℕ) : ℝ) * δ)) (((n + 1 : ℕ) : ℝ) * δ) :=
      Icc_subset_Icc (by linarith) hmn'
    have hsub_oo : Ioo (-(((m + 1 : ℕ) : ℝ) * δ)) (((m + 1 : ℕ) : ℝ) * δ) ⊆
        Ioo (-(((n + 1 : ℕ) : ℝ) * δ)) (((n + 1 : ℕ) : ℝ) * δ) :=
      Ioo_subset_Ioo (by linarith) hmn'
    refine ODE_solution_unique_of_mem_Icc (v := fun t y => A t y) (s := fun _ => univ) (K := K)
      (t₀ := 0) (fun t _ => (hlip t).lipschitzOnWith) ⟨by linarith, hm_pos⟩
      (HasDerivWithinAt.continuousOn fun t ht => hγnd m t ht)
      (fun t ht => (hγnd m t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ => trivial)
      ((HasDerivWithinAt.continuousOn fun t ht => hγnd n t ht).mono hsub)
      (fun t ht => (hγnd n t (Ioo_subset_Icc_self (hsub_oo ht))).hasDerivAt
        (Icc_mem_nhds (hsub_oo ht).1 (hsub_oo ht).2))
      (fun _ _ => trivial) (by rw [hγn0, hγn0])
  let γ : ℝ → F := fun t => γn (Nat.ceil (|t| / δ)) t
  have hγ_eq : ∀ n : ℕ, ∀ t ∈ Ioo (-(((n + 1 : ℕ) : ℝ) * δ)) (((n + 1 : ℕ) : ℝ) * δ),
      γ t = γn n t := by
    intro n t ht
    let m := Nat.ceil (|t| / δ)
    have h1 : |t| ≤ (m : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil (|t| / δ))
    have hm_mem : t ∈ Icc (-(((m + 1 : ℕ) : ℝ) * δ)) (((m + 1 : ℕ) : ℝ) * δ) := by
      push_cast
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    rcases le_total m n with h | h
    · exact hagree m n h t hm_mem
    · exact (hagree n m h t (Ioo_subset_Icc_self ht)).symm
  refine ⟨γ, ?_, fun t => ?_⟩
  · have h0 : (0 : ℝ) ∈ Ioo (-(((0 + 1 : ℕ) : ℝ) * δ)) (((0 + 1 : ℕ) : ℝ) * δ) := by
      simp [hδ]
    rw [hγ_eq 0 0 h0, hγn0]
  · let n := Nat.ceil (|t| / δ)
    have h1 : |t| ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil (|t| / δ))
    have ht : t ∈ Ioo (-(((n + 1 : ℕ) : ℝ) * δ)) (((n + 1 : ℕ) : ℝ) * δ) := by
      push_cast
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have hd : HasDerivAt (γn n) (A t (γn n t)) t :=
      (hγnd n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hev : γ =ᶠ[𝓝 t] γn n := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hγ_eq n s hs
    rw [hγ_eq n t ht]
    exact hd.congr_of_eventuallyEq hev
lemma m_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (hX : ContDiff ℝ 1 X) {a b : E} {ε : ℝ}
    (hbound : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ X z - fderiv ℝ X a‖ ≤ ε) :
    ‖X b - X a - fderiv ℝ X a (b - a)‖ ≤ ε * ‖b - a‖ := by
  let g : E → E := fun z => X z - fderiv ℝ X a z
  have hdiff : ∀ z ∈ segment ℝ a b, HasFDerivWithinAt g (fderiv ℝ X z - fderiv ℝ X a) (segment ℝ a b) z := by
    intro z _
    have h1 : HasFDerivAt X (fderiv ℝ X z) z := (hX.differentiable one_ne_zero z).hasFDerivAt
    have h2 : HasFDerivAt (fun w => fderiv ℝ X a w) (fderiv ℝ X a) z := (fderiv ℝ X a).hasFDerivAt
    exact (h1.sub h2).hasFDerivWithinAt
  have hres := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbound
    (convex_segment a b) (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  have heq : g b - g a = X b - X a - fderiv ℝ X a (b - a) := by
    simp only [g, map_sub]; abel
  rw [← heq]
  exact hres
lemma k_y {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e e' : ℝ → F} {K ε : ℝ} (hK : 0 < K)
    (he0 : e 0 = 0) (hed : ∀ t, HasDerivAt e (e' t) t)
    {T : ℝ}
    (hbound : ∀ t ∈ Icc (-T) T, ‖e' t‖ ≤ K * ‖e t‖ + ε) :
    ∀ t ∈ Icc (-T) T, ‖e t‖ ≤ ε * (Real.exp (K * |t|) - 1) / K := by
  intro t ht
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0]
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := t) (δ := 0) (K := K) (ε := ε)
      (continuous_iff_continuousAt.mpr fun s => (hed s).continuousAt).continuousOn
      (fun s _ => (hed s).hasDerivWithinAt)
      (by simp [he0])
      (fun s hs => hbound s ⟨by linarith [hs.1, ht.1, ht.2], hs.2.le.trans ht.2⟩)
      t ⟨h0, le_refl t⟩
    rw [sub_zero, gronwallBound, if_neg hK.ne'] at h
    have heq : 0 * Real.exp (K * t) + ε / K * (Real.exp (K * t) - 1) = ε * (Real.exp (K * t) - 1) / K := by ring
    linarith
  · rw [abs_of_neg h0]
    have hed' : ∀ s, HasDerivAt (fun u => e (-u)) (-e' (-s)) s := fun s => by
      have h1 := (hed (-s)).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using h1
    have he0' : ‖e (-0)‖ ≤ 0 := by simp [he0]
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := -t) (δ := 0) (K := K) (ε := ε)
      (continuous_iff_continuousAt.mpr fun s => (hed' s).continuousAt).continuousOn
      (fun s _ => (hed' s).hasDerivWithinAt)
      he0'
      (fun s hs => by
        rw [norm_neg]
        exact hbound (-s) ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.1, ht.2]⟩)
      (-t) ⟨by linarith, le_refl (-t)⟩
    rw [neg_neg, sub_zero, gronwallBound, if_neg hK.ne'] at h
    have heq : 0 * Real.exp (K * -t) + ε / K * (Real.exp (K * -t) - 1) = ε * (Real.exp (K * -t) - 1) / K := by ring
    linarith
theorem exists_c1_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [ProperSpace E]
    (X : E → E) (hX : ContDiff ℝ 1 X)
    (hSupp : ∃ R > 0, ∀ x, R ≤ ‖x‖ → X x = 0) :
    ∃ φ : ℝ → E → E,
      ContDiff ℝ 1 (fun z : ℝ × E => φ z.1 z.2) ∧
      (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
      (∀ t x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) := by
  obtain ⟨R, _, hR0⟩ := hSupp
  have hXc : Continuous X := hX.continuous
  have hDf_c : Continuous (fderiv ℝ X) := hX.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := v_4 X hXc R hR0
  obtain ⟨K0, hK0⟩ := v_4 (fderiv ℝ X) hDf_c (R + 1)
    (u_j X R hR0)
  let K : ℝ≥0 := K0 + 1
  have hK_pos : (0 : ℝ) < K := by positivity
  have hDf_le : ∀ x, ‖fderiv ℝ X x‖ ≤ K := fun x =>
    (hK0 x).trans (by exact_mod_cast le_add_of_nonneg_right zero_le_one)
  have hDf_uc : UniformContinuous (fderiv ℝ X) :=
    w_s (fderiv ℝ X) hDf_c (R + 1)
      (u_j X R hR0)
  have hXlip : LipschitzWith K X :=
    lipschitzWith_of_nnnorm_fderiv_le (hX.differentiable one_ne_zero) fun x => by
      exact_mod_cast hDf_le x
  have hflow_ex : ∀ x, ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (X (γ t)) t :=
    fun x => v_h X M K hM hXlip x
  choose γ hγ0 hγd using hflow_ex
  let φ : ℝ → E → E := fun t x => γ x t
  have hφ0 : ∀ x, φ 0 x = x := hγ0
  have hφd : ∀ t x, HasDerivAt (fun s => φ s x) (X (φ t x)) t := fun t x => hγd x t
  have hφ_group : ∀ s t x, φ (s + t) x = φ s (φ t x) := by
    intro s t x
    have h1 : ∀ u, HasDerivAt (fun v => φ (v + t) x) (X (φ (u + t) x)) u := fun u => by
      simpa [Function.comp_def] using (hφd (u + t) x).scomp u ((hasDerivAt_id u).add_const t)
    have heq := ODE_solution_unique_univ (v := fun _ => X) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ => hXlip.lipschitzOnWith)
      (fun u => ⟨h1 u, trivial⟩) (fun u => ⟨hφd u (φ t x), trivial⟩)
      (by simp [hφ0])
    exact congrFun heq s
  have hφ_dist : ∀ t x y, dist (φ t x) (φ t y) ≤ dist x y * Real.exp (K * |t|) := by
    intro t x y
    simpa [φ, hγ0] using zb0 X K hXlip (hγd x) (hγd y) t
  have hφ_cont : Continuous (fun z : ℝ × E => φ z.1 z.2) := by
    rw [Metric.continuous_iff]
    intro ⟨t₀, x₀⟩ ε hε
    let C : ℝ := Real.exp (K * (|t₀| + 1))
    have hC : 0 < C := Real.exp_pos _
    let δ₁ : ℝ := min 1 (ε / (2 * ((M : ℝ) + 1)))
    let δ₂ : ℝ := ε / (2 * C)
    refine ⟨min δ₁ δ₂, lt_min (lt_min one_pos (by positivity)) (by positivity), fun ⟨t, x⟩ htx => ?_⟩
    have ht : |t - t₀| < δ₁ := (le_max_left _ _).trans_lt (htx.trans_le (min_le_left _ _))
    have hx : dist x x₀ < δ₂ := (le_max_right _ _).trans_lt (htx.trans_le (min_le_right _ _))
    have ht1 : |t| ≤ |t₀| + 1 := by
      have : |t - t₀| ≤ 1 := ht.le.trans (min_le_left _ _)
      have htri := abs_sub_abs_le_abs_sub t t₀
      linarith
    have h1 : dist (φ t x) (φ t x₀) < ε / 2 := by
      calc dist (φ t x) (φ t x₀)
        _ ≤ dist x x₀ * Real.exp (K * |t|) := hφ_dist t x x₀
        _ ≤ dist x x₀ * C := by dsimp only [C]; gcongr
        _ < δ₂ * C := by gcongr
        _ = ε / 2 := by dsimp only [δ₂]; field_simp
    have h2 : dist (φ t x₀) (φ t₀ x₀) < ε / 2 := by
      have hmvt : ‖φ t x₀ - φ t₀ x₀‖ ≤ (M : ℝ) * ‖t - t₀‖ := by
        refine Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => φ s x₀) (s := univ)
          (fun s _ => (hφd s x₀).differentiableAt)
          (fun s _ => by rw [(hφd s x₀).deriv]; exact hM _)
          convex_univ trivial trivial
      rw [dist_eq_norm]
      calc ‖φ t x₀ - φ t₀ x₀‖
        _ ≤ (M : ℝ) * |t - t₀| := by simpa [Real.norm_eq_abs] using hmvt
        _ ≤ ((M : ℝ) + 1) * |t - t₀| := by gcongr; linarith
        _ < ((M : ℝ) + 1) * δ₁ := by gcongr
        _ ≤ ((M : ℝ) + 1) * (ε / (2 * ((M : ℝ) + 1))) := by gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp
    calc dist (φ t x) (φ t₀ x₀) ≤ dist (φ t x) (φ t x₀) + dist (φ t x₀) (φ t₀ x₀) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  let compL : (E →L[ℝ] E) →L[ℝ] ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) :=
    ContinuousLinearMap.compL ℝ E E E
  have hY_ex : ∀ x : E, ∃ Y : ℝ → (E →L[ℝ] E), Y 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t, HasDerivAt Y ((fderiv ℝ X (φ t x)).comp (Y t)) t := by
    intro x
    let A : ℝ → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := fun t => compL (fderiv ℝ X (φ t x))
    have hAc : Continuous A :=
      compL.continuous.comp (hDf_c.comp (hφ_cont.comp (continuous_id.prodMk continuous_const)))
    have hAK : ∀ t, ‖A t‖ ≤ K := fun t => by
      refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun U => ?_
      change ‖(fderiv ℝ X (φ t x)).comp U‖ ≤ K * ‖U‖
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hDf_le _) (norm_nonneg _))
    exact k_m A hAc K hAK (ContinuousLinearMap.id ℝ E)
  choose Y hY0 hYd using hY_ex
  have hY_bound : ∀ x t, ‖Y x t‖ ≤ (‖ContinuousLinearMap.id ℝ E‖ + 1) * Real.exp (K * |t|) := by
    intro x t
    have hlip : ∀ s, LipschitzWith K (fun U : E →L[ℝ] E => (fderiv ℝ X (φ s x)).comp U) := fun s =>
      LipschitzWith.of_dist_le_mul fun U V => by
        rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hDf_le _) (norm_nonneg _))
    have h0d : ∀ s, HasDerivAt (fun _ : ℝ => (0 : E →L[ℝ] E))
        ((fderiv ℝ X (φ s x)).comp (0 : E →L[ℝ] E)) s := fun s => by
      simpa using hasDerivAt_const s (0 : E →L[ℝ] E)
    have hbound_pos : ∀ s, 0 ≤ s → ‖Y x s‖ ≤ ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (K * s) := by
      intro s hs
      have h := dist_le_of_trajectories_ODE (v := fun u U => (fderiv ℝ X (φ u x)).comp U) hlip
        (continuous_iff_continuousAt.mpr fun u => (hYd x u).continuousAt).continuousOn
        (fun u _ => (hYd x u).hasDerivWithinAt)
        continuousOn_const
        (fun u _ => (h0d u).hasDerivWithinAt)
        (by rw [hY0 x, dist_zero_right]) s ⟨hs, le_refl s⟩
      simpa only [dist_zero_right, sub_zero] using h
    have hbound_neg : ∀ s, s < 0 → ‖Y x s‖ ≤ ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (K * (-s)) := by
      intro s hs
      have hlip' : ∀ u, LipschitzWith K (fun U : E →L[ℝ] E => -((fderiv ℝ X (φ (-u) x)).comp U)) := fun u =>
        LipschitzWith.of_dist_le_mul fun U V => by
          rw [dist_eq_norm, dist_eq_norm, neg_sub_neg, ← ContinuousLinearMap.comp_sub, norm_sub_rev U V]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hDf_le _) (norm_nonneg _))
      have hd1 : ∀ u, HasDerivAt (fun v => Y x (-v)) (-((fderiv ℝ X (φ (-u) x)).comp (Y x (-u)))) u :=
        fun u => by
          have h1 := (hYd x (-u)).scomp u (hasDerivAt_neg u)
          simpa [Function.comp_def] using h1
      have hd2 : ∀ u, HasDerivAt (fun _ : ℝ => (0 : E →L[ℝ] E))
          (-((fderiv ℝ X (φ (-u) x)).comp (0 : E →L[ℝ] E))) u := fun u => by
        simpa using hasDerivAt_const u (0 : E →L[ℝ] E)
      have h0 : dist (Y x (-0)) 0 ≤ ‖ContinuousLinearMap.id ℝ E‖ := by simp [hY0 x]
      have h := dist_le_of_trajectories_ODE
        (v := fun u U => -((fderiv ℝ X (φ (-u) x)).comp U)) hlip'
        (continuous_iff_continuousAt.mpr fun u => (hd1 u).continuousAt).continuousOn
        (fun u _ => (hd1 u).hasDerivWithinAt)
        continuousOn_const
        (fun u _ => (hd2 u).hasDerivWithinAt)
        h0 (-s) ⟨by linarith, le_refl (-s)⟩
      simpa only [neg_neg, dist_zero_right, sub_zero] using h
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact (hbound_pos t ht).trans (by gcongr; linarith)
    · rw [abs_of_neg ht]
      exact (hbound_neg t ht).trans (by gcongr; linarith)
  have hY_cont : Continuous (fun z : ℝ × E => Y z.2 z.1) := by
    rw [Metric.continuous_iff]
    intro ⟨t₀, x₀⟩ ε hε
    let T : ℝ := |t₀| + 1
    let B : ℝ := (‖ContinuousLinearMap.id ℝ E‖ + 1) * Real.exp (K * T)
    have hB : 0 < B := by positivity
    let Cg : ℝ := (Real.exp (K * T) - 1) / K + 1
    have hCg : 0 < Cg := by
      have : 0 ≤ (Real.exp (K * T) - 1) / K :=
        div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hK_pos.le
      linarith
    have hε1 : 0 < ε / (2 * B * Cg) := by positivity
    obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuous_iff.mp hDf_uc (ε / (2 * B * Cg)) hε1
    let δ₁ : ℝ := min 1 (ε / (2 * ((K : ℝ) * B + 1)))
    let δ₂ : ℝ := η / Real.exp (K * T)
    refine ⟨min δ₁ δ₂, lt_min (lt_min one_pos (by positivity)) (by positivity), fun ⟨t, x⟩ htx => ?_⟩
    have ht : |t - t₀| < δ₁ := (le_max_left _ _).trans_lt (htx.trans_le (min_le_left _ _))
    have hx : dist x x₀ < δ₂ := (le_max_right _ _).trans_lt (htx.trans_le (min_le_right _ _))
    have htT : t ∈ Icc (-T) T := by
      have : |t - t₀| ≤ 1 := ht.le.trans (min_le_left _ _)
      have htri := abs_sub_abs_le_abs_sub t t₀
      have hta : |t| ≤ T := by linarith
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have h1 : dist (Y x t) (Y x₀ t) < ε / 2 := by
      let U : ℝ → (E →L[ℝ] E) := fun s => Y x s - Y x₀ s
      have hU0 : U 0 = 0 := by simp [U, hY0]
      have hUd : ∀ s, HasDerivAt U
          ((fderiv ℝ X (φ s x)).comp (U s) +
            (fderiv ℝ X (φ s x) - fderiv ℝ X (φ s x₀)).comp (Y x₀ s)) s := fun s => by
        have h := (hYd x s).sub (hYd x₀ s)
        have hderiv_eq : (fderiv ℝ X (φ s x)).comp (U s) +
            (fderiv ℝ X (φ s x) - fderiv ℝ X (φ s x₀)).comp (Y x₀ s) =
            (fderiv ℝ X (φ s x)).comp (Y x s) - (fderiv ℝ X (φ s x₀)).comp (Y x₀ s) := by
          ext v
          simp only [U, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
          abel
        rw [hderiv_eq]
        exact h
      have hUbound : ∀ s ∈ Icc (-T) T,
          ‖(fderiv ℝ X (φ s x)).comp (U s) +
            (fderiv ℝ X (φ s x) - fderiv ℝ X (φ s x₀)).comp (Y x₀ s)‖ ≤
          K * ‖U s‖ + ε / (2 * Cg) := by
        intro s hs
        have hsa : |s| ≤ T := abs_le.mpr hs
        have hdist : dist (φ s x) (φ s x₀) < η := by
          calc dist (φ s x) (φ s x₀)
            _ ≤ dist x x₀ * Real.exp (K * |s|) := hφ_dist s x x₀
            _ ≤ dist x x₀ * Real.exp (K * T) := by gcongr
            _ < δ₂ * Real.exp (K * T) := by gcongr
            _ = η := by dsimp only [δ₂]; field_simp
        have hDf_diff : ‖fderiv ℝ X (φ s x) - fderiv ℝ X (φ s x₀)‖ ≤ ε / (2 * B * Cg) := by
          rw [← dist_eq_norm]; exact (hη_uc hdist).le
        have hYs : ‖Y x₀ s‖ ≤ B := (hY_bound x₀ s).trans (by dsimp only [B]; gcongr)
        calc ‖(fderiv ℝ X (φ s x)).comp (U s) +
              (fderiv ℝ X (φ s x) - fderiv ℝ X (φ s x₀)).comp (Y x₀ s)‖
          _ ≤ ‖(fderiv ℝ X (φ s x)).comp (U s)‖ +
              ‖(fderiv ℝ X (φ s x) - fderiv ℝ X (φ s x₀)).comp (Y x₀ s)‖ := norm_add_le _ _
          _ ≤ ‖fderiv ℝ X (φ s x)‖ * ‖U s‖ +
              ‖fderiv ℝ X (φ s x) - fderiv ℝ X (φ s x₀)‖ * ‖Y x₀ s‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ K * ‖U s‖ + (ε / (2 * B * Cg)) * B :=
            add_le_add (mul_le_mul_of_nonneg_right (hDf_le _) (norm_nonneg _))
              (mul_le_mul hDf_diff hYs (norm_nonneg _) (by positivity))
          _ = K * ‖U s‖ + ε / (2 * Cg) := by congr 1; field_simp
      have hg := k_y hK_pos hU0 hUd hUbound t htT
      rw [dist_eq_norm]
      have hta : |t| ≤ T := abs_le.mpr htT
      calc ‖U t‖ ≤ (ε / (2 * Cg)) * (Real.exp (K * |t|) - 1) / K := hg
        _ ≤ (ε / (2 * Cg)) * (Real.exp (K * T) - 1) / K := by gcongr
        _ = (ε / (2 * Cg)) * ((Real.exp (K * T) - 1) / K) := by ring
        _ < (ε / (2 * Cg)) * Cg := by gcongr; linarith
        _ = ε / 2 := by field_simp
    have h2 : dist (Y x₀ t) (Y x₀ t₀) < ε / 2 := by
      have hmvt : ‖Y x₀ t - Y x₀ t₀‖ ≤ ((K : ℝ) * B) * ‖t - t₀‖ := by
        refine Convex.norm_image_sub_le_of_norm_deriv_le (f := Y x₀) (s := Icc (-T) T)
          (fun s _ => (hYd x₀ s).differentiableAt)
          (fun s hs => ?_)
          (convex_Icc (-T) T) ⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩ htT
        rw [(hYd x₀ s).deriv]
        have hYs : ‖Y x₀ s‖ ≤ B := (hY_bound x₀ s).trans (by dsimp only [B]; gcongr; exact abs_le.mpr hs)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hDf_le _) hYs (norm_nonneg _) K.coe_nonneg)
      rw [dist_eq_norm]
      calc ‖Y x₀ t - Y x₀ t₀‖
        _ ≤ ((K : ℝ) * B) * |t - t₀| := by simpa [Real.norm_eq_abs] using hmvt
        _ ≤ ((K : ℝ) * B + 1) * |t - t₀| := by gcongr; linarith
        _ < ((K : ℝ) * B + 1) * δ₁ := by gcongr
        _ ≤ ((K : ℝ) * B + 1) * (ε / (2 * ((K : ℝ) * B + 1))) := by gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp
    calc dist (Y x t) (Y x₀ t₀) ≤ dist (Y x t) (Y x₀ t) + dist (Y x₀ t) (Y x₀ t₀) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hφ_fderiv_x : ∀ t x, HasFDerivAt (fun y => φ t y) (Y x t) x := by
    intro t x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let T : ℝ := |t| + 1
    let Cexp : ℝ := Real.exp (K * T)
    let Cg : ℝ := (Real.exp (K * T) - 1) / K + 1
    have hCexp : 0 < Cexp := Real.exp_pos _
    have hCg : 0 < Cg := by
      have : 0 ≤ (Real.exp (K * T) - 1) / K :=
        div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hK_pos.le
      linarith
    have hε' : 0 < c / (Cexp * Cg) := by positivity
    obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuous_iff.mp hDf_uc (c / (Cexp * Cg)) hε'
    filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < η / Cexp by positivity)] with h hh
    simp only [mem_ball, dist_zero_right] at hh
    let e : ℝ → E := fun s => φ s (x + h) - φ s x - Y x s h
    have he0 : e 0 = 0 := by simp [e, hφ0, hY0]
    have hed : ∀ s, HasDerivAt e
        (fderiv ℝ X (φ s x) (e s) +
          (X (φ s (x + h)) - X (φ s x) - fderiv ℝ X (φ s x) (φ s (x + h) - φ s x))) s := fun s => by
      have h1 := ((hφd s (x + h)).sub (hφd s x)).sub
        (((ContinuousLinearMap.apply ℝ E h).hasFDerivAt.comp_hasDerivAt s (hYd x s)))
      have hderiv_eq : fderiv ℝ X (φ s x) (e s) +
          (X (φ s (x + h)) - X (φ s x) - fderiv ℝ X (φ s x) (φ s (x + h) - φ s x)) =
          X (φ s (x + h)) - X (φ s x) - (ContinuousLinearMap.apply ℝ E h) ((fderiv ℝ X (φ s x)).comp (Y x s)) := by
        simp only [e, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply, map_sub]
        abel
      rw [hderiv_eq]
      exact h1
    have hbound : ∀ s ∈ Icc (-T) T,
        ‖fderiv ℝ X (φ s x) (e s) +
          (X (φ s (x + h)) - X (φ s x) - fderiv ℝ X (φ s x) (φ s (x + h) - φ s x))‖ ≤
        K * ‖e s‖ + (c / Cg) * ‖h‖ := by
      intro s hs
      have hsa : |s| ≤ T := abs_le.mpr hs
      have hdiff_le : ‖φ s (x + h) - φ s x‖ ≤ ‖h‖ * Cexp := by
        rw [← dist_eq_norm]
        calc dist (φ s (x + h)) (φ s x)
          _ ≤ dist (x + h) x * Real.exp (K * |s|) := hφ_dist s (x + h) x
          _ ≤ ‖h‖ * Cexp := by
            rw [dist_eq_norm, add_sub_cancel_left]
            dsimp only [Cexp]
            gcongr
      have hdiff_lt : ‖φ s (x + h) - φ s x‖ < η := by
        calc ‖φ s (x + h) - φ s x‖ ≤ ‖h‖ * Cexp := hdiff_le
          _ < (η / Cexp) * Cexp := by gcongr
          _ = η := by field_simp
      have htaylor := m_6 X hX (a := φ s x) (b := φ s (x + h)) (ε := c / (Cexp * Cg))
        (fun z hz => by
          rw [← dist_eq_norm]
          refine (hη_uc ?_).le
          rw [dist_eq_norm]
          obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
          have hsub : u • φ s x + v • φ s (x + h) - φ s x = v • (φ s (x + h) - φ s x) := by
            have : u = 1 - v := by linarith
            rw [this, sub_smul, one_smul, smul_sub]; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg hv]
          calc v * ‖φ s (x + h) - φ s x‖ ≤ 1 * ‖φ s (x + h) - φ s x‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ = ‖φ s (x + h) - φ s x‖ := one_mul _
            _ < η := hdiff_lt)
      calc ‖fderiv ℝ X (φ s x) (e s) +
            (X (φ s (x + h)) - X (φ s x) - fderiv ℝ X (φ s x) (φ s (x + h) - φ s x))‖
        _ ≤ ‖fderiv ℝ X (φ s x) (e s)‖ +
            ‖X (φ s (x + h)) - X (φ s x) - fderiv ℝ X (φ s x) (φ s (x + h) - φ s x)‖ :=
          norm_add_le _ _
        _ ≤ ‖fderiv ℝ X (φ s x)‖ * ‖e s‖ + (c / (Cexp * Cg)) * ‖φ s (x + h) - φ s x‖ :=
          add_le_add ((fderiv ℝ X (φ s x)).le_opNorm _) htaylor
        _ ≤ K * ‖e s‖ + (c / (Cexp * Cg)) * (‖h‖ * Cexp) :=
          add_le_add (mul_le_mul_of_nonneg_right (hDf_le _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
        _ = K * ‖e s‖ + (c / Cg) * ‖h‖ := by congr 1; field_simp
    have htT : t ∈ Icc (-T) T := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have hg := k_y hK_pos he0 hed hbound t htT
    change ‖e t‖ ≤ c * ‖h‖
    have hta : |t| ≤ T := abs_le.mpr htT
    calc ‖e t‖ ≤ ((c / Cg) * ‖h‖) * (Real.exp (K * |t|) - 1) / K := hg
      _ ≤ ((c / Cg) * ‖h‖) * (Real.exp (K * T) - 1) / K := by gcongr
      _ = (c / Cg) * ((Real.exp (K * T) - 1) / K) * ‖h‖ := by ring
      _ ≤ (c / Cg) * Cg * ‖h‖ := by gcongr; linarith
      _ = c * ‖h‖ := by field_simp
  let L : ℝ × E → (ℝ × E →L[ℝ] E) := fun z =>
    (ContinuousLinearMap.fst ℝ ℝ E).smulRight (X (φ z.1 z.2)) +
      (Y z.2 z.1).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hL_fderiv : ∀ z : ℝ × E, HasFDerivAt (fun w : ℝ × E => φ w.1 w.2) (L z) z := by
    intro ⟨t₀, x₀⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hXφ_cont : Continuous (fun z : ℝ × E => X (φ z.1 z.2)) := hXc.comp hφ_cont
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp (hXφ_cont.continuousAt (x := (t₀, x₀)))
      (c / 2) (half_pos hc)
    have hx_o := (Asymptotics.isLittleO_iff.mp
      ((hasFDerivAt_iff_isLittleO_nhds_zero).mp (hφ_fderiv_x t₀ x₀))) (half_pos hc)
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.eventually_nhds_iff.mp hx_o
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × E) (lt_min hδ₁ hδ₂)] with w hw
    rcases w with ⟨τ, h⟩
    simp only [mem_ball, dist_zero_right] at hw
    have hτ_le : |τ| ≤ ‖(τ, h)‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have hh_le : ‖h‖ ≤ ‖(τ, h)‖ := le_max_right ‖τ‖ ‖h‖
    have hpart1 : ‖φ (t₀ + τ) (x₀ + h) - φ t₀ (x₀ + h) - τ • X (φ t₀ x₀)‖ ≤ (c / 2) * |τ| := by
      let g : ℝ → E := fun s => φ s (x₀ + h) - s • X (φ t₀ x₀)
      have hgd : ∀ s, HasDerivAt g (X (φ s (x₀ + h)) - X (φ t₀ x₀)) s := fun s => by
        have hsm : HasDerivAt (fun u : ℝ => u • X (φ t₀ x₀)) (X (φ t₀ x₀)) s := by
          simpa using (hasDerivAt_id s).smul_const (X (φ t₀ x₀))
        exact (hφd s (x₀ + h)).fun_sub hsm
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := g)
        (s := segment ℝ t₀ (t₀ + τ)) (C := c / 2)
        (fun s _ => (hgd s).differentiableAt)
        (fun s hs => by
          rw [(hgd s).deriv, ← dist_eq_norm]
          refine (hδ₁_spec (x := (s, x₀ + h)) ?_).le
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · rw [Real.dist_eq]
            obtain ⟨u, v, hu, hv, huv, rfl⟩ := hs
            have h1 : u * t₀ + v * (t₀ + τ) - t₀ = v * τ := by
              have : u = 1 - v := by linarith
              rw [this]; ring
            change |u * t₀ + v * (t₀ + τ) - t₀| < δ₁
            rw [h1, abs_mul, abs_of_nonneg hv]
            calc v * |τ| ≤ 1 * |τ| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ = |τ| := one_mul _
              _ ≤ ‖(τ, h)‖ := hτ_le
              _ < min δ₁ δ₂ := hw
              _ ≤ δ₁ := min_le_left _ _
          · rw [dist_eq_norm, add_sub_cancel_left]
            exact hh_le.trans_lt (hw.trans_le (min_le_left _ _)))
        (convex_segment t₀ (t₀ + τ)) (left_mem_segment ℝ t₀ (t₀ + τ))
        (right_mem_segment ℝ t₀ (t₀ + τ))
      have hgeq : g (t₀ + τ) - g t₀ = φ (t₀ + τ) (x₀ + h) - φ t₀ (x₀ + h) - τ • X (φ t₀ x₀) := by
        simp only [g, add_smul]; abel
      rw [← hgeq]
      simpa [add_sub_cancel_left, Real.norm_eq_abs] using hmvt
    have hpart2 : ‖φ t₀ (x₀ + h) - φ t₀ x₀ - Y x₀ t₀ h‖ ≤ (c / 2) * ‖h‖ := by
      exact hδ₂_spec (y := h) (by
        rw [dist_zero_right]
        exact hh_le.trans_lt (hw.trans_le (min_le_right _ _)))
    have hsplit : φ (t₀ + τ) (x₀ + h) - φ t₀ x₀ - L (t₀, x₀) (τ, h) =
        (φ (t₀ + τ) (x₀ + h) - φ t₀ (x₀ + h) - τ • X (φ t₀ x₀)) +
        (φ t₀ (x₀ + h) - φ t₀ x₀ - Y x₀ t₀ h) := by
      simp only [L, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd']
      abel
    change ‖φ (t₀ + τ) (x₀ + h) - φ t₀ x₀ - L (t₀, x₀) (τ, h)‖ ≤ c * ‖(τ, h)‖
    rw [hsplit]
    calc ‖(φ (t₀ + τ) (x₀ + h) - φ t₀ (x₀ + h) - τ • X (φ t₀ x₀)) +
          (φ t₀ (x₀ + h) - φ t₀ x₀ - Y x₀ t₀ h)‖
      _ ≤ ‖φ (t₀ + τ) (x₀ + h) - φ t₀ (x₀ + h) - τ • X (φ t₀ x₀)‖ +
          ‖φ t₀ (x₀ + h) - φ t₀ x₀ - Y x₀ t₀ h‖ := norm_add_le _ _
      _ ≤ (c / 2) * |τ| + (c / 2) * ‖h‖ := add_le_add hpart1 hpart2
      _ ≤ (c / 2) * ‖(τ, h)‖ + (c / 2) * ‖(τ, h)‖ := by gcongr
      _ = c * ‖(τ, h)‖ := by ring
  have hL_cont : Continuous L := by
    refine Continuous.add ?_ ?_
    · exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) E (ContinuousLinearMap.fst ℝ ℝ E)).continuous).comp
        (hXc.comp hφ_cont)
    · exact ((ContinuousLinearMap.compL ℝ (ℝ × E) E E).flip
        (ContinuousLinearMap.snd ℝ ℝ E)).continuous.comp hY_cont
  have hContDiff : ContDiff ℝ 1 (fun z : ℝ × E => φ z.1 z.2) :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨L, hL_cont, hL_fderiv⟩
  exact ⟨φ, hContDiff, hφ0, hφ_group, hφd⟩
end Sec1ODE
section Sec2Denjoy
open MeasureTheory
def α : ℝ := Real.sqrt 2
def orbX (n : ℤ) : ℝ := fract ((n : ℝ) * α)
lemma y_y (n : ℤ) : 0 ≤ orbX n := Int.fract_nonneg _
lemma y_z (n : ℤ) : orbX n < 1 := Int.fract_lt_one _
lemma m_n : orbX 0 = 0 := by simp [orbX]
lemma q_1 : Function.Injective orbX := by
  intro m n h
  by_contra hne
  have h1 : ((m : ℝ) - (n : ℝ)) * α = (⌊(m : ℝ) * α⌋ : ℝ) - (⌊(n : ℝ) * α⌋ : ℝ) := by
    simp only [orbX, fract] at h
    linarith
  have hmn : (m : ℝ) - (n : ℝ) ≠ 0 := by
    intro h0
    exact hne (Int.cast_injective (sub_eq_zero.mp h0))
  have hrat : α = (((⌊(m : ℝ) * α⌋ - ⌊(n : ℝ) * α⌋ : ℤ) : ℚ) / ((m - n : ℤ) : ℚ) : ℝ) := by
    push_cast
    exact eq_div_of_mul_eq hmn (by linarith)
  have hirr : Irrational α := irrational_sqrt_two
  rw [Irrational] at hirr
  exact hirr ⟨((⌊(m : ℝ) * α⌋ - ⌊(n : ℝ) * α⌋ : ℤ) : ℚ) / ((m - n : ℤ) : ℚ), by simpa using hrat.symm⟩
lemma j_w {n : ℤ} (hn : n ≠ 0) : 0 < orbX n := by
  rcases eq_or_lt_of_le (y_y n) with h | h
  · exfalso; exact hn (q_1 (h.symm.trans m_n.symm))
  · exact h
lemma zau (n : ℤ) : orbX n ≠ 1 / 2 := by
  intro h
  simp only [orbX, fract] at h
  by_cases hn : n = 0
  · subst hn; norm_num at h
  · have h1 : (2 * (n : ℝ)) * α = (2 * (⌊(n : ℝ) * α⌋ : ℝ) + 1) := by linarith
    have h2n : (2 * (n : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hn)
    have hrat : α = (((2 * ⌊(n : ℝ) * α⌋ + 1 : ℤ) : ℚ) / ((2 * n : ℤ) : ℚ) : ℝ) := by
      push_cast
      exact eq_div_of_mul_eq h2n (by linarith)
    have hirr : Irrational α := irrational_sqrt_two
    rw [Irrational] at hirr
    exact hirr ⟨((2 * ⌊(n : ℝ) * α⌋ + 1 : ℤ) : ℚ) / ((2 * n : ℤ) : ℚ), by simpa using hrat.symm⟩
def len (n : ℤ) : ℝ := 1 / (20 * ((n : ℝ) ^ 2 + 20))
lemma z_j (n : ℤ) : 0 < len n := by
  unfold len; positivity
lemma zae (n : ℤ) : len n ≤ 1 / 400 := by
  unfold len
  have h : (400 : ℝ) ≤ 20 * ((n : ℝ) ^ 2 + 20) := by nlinarith [sq_nonneg (n : ℝ)]
  exact one_div_le_one_div_of_le (by norm_num) h
lemma zb1 (n : ℤ) : len (-n) = len n := by
  unfold len; simp
lemma zad (k : ℕ) : len k ≤ 1 / (10 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  unfold len
  have h : (10 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 20 * ((k : ℝ) ^ 2 + 20) := by
    nlinarith [sq_nonneg ((k : ℝ) - 2)]
  exact one_div_le_one_div_of_le (by positivity) h
lemma m_q : HasSum (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  simp_rw [hsum]
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h1
  simpa using tendsto_const_nhds.sub hinv
lemma k_3 : Summable (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
  m_q.summable
lemma zbj : ∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 1 :=
  m_q.tsum_eq
lemma y_w : Summable len := by
  have hnat : Summable (fun k : ℕ => len k) := by
    refine Summable.of_nonneg_of_le (fun k => (z_j k).le) (fun k => ?_)
      (k_3.mul_left (1 / 10 : ℝ))
    have h1 := zad k
    have h2 : (1 : ℝ) / (10 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        (1 / 10 : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
      have ha : (k : ℝ) + 1 ≠ 0 := by positivity
      have hb : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    linarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  have heq : (fun n : ℕ => len (-(n : ℤ))) = (fun n : ℕ => len n) := by
    ext n; exact zb1 n
  rwa [heq]
def totalLen : ℝ := ∑' n : ℤ, len n
lemma u_o : 0 < totalLen := by
  calc (0 : ℝ) < len 0 := z_j 0
    _ ≤ totalLen := y_w.le_tsum 0 (fun n _ => (z_j n).le)
lemma x_5 : totalLen ≤ 1 / 5 := by
  have hnat_sum : Summable (fun k : ℕ => len k) :=
    y_w.comp_injective Int.ofNat_injective
  have hnat_le : ∑' k : ℕ, len k ≤ 1 / 10 := by
    calc ∑' k : ℕ, len k
      _ ≤ ∑' k : ℕ, (1 / 10 : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
        refine Summable.tsum_le_tsum (fun k => ?_) hnat_sum (k_3.mul_left (1 / 10))
        have h1 := zad k
        have h2 : (1 : ℝ) / (10 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) =
            (1 / 10 : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
          have ha : (k : ℝ) + 1 ≠ 0 := by positivity
          have hb : (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp
        linarith
      _ = (1 / 10 : ℝ) * ∑' k : ℕ, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := tsum_mul_left
      _ = 1 / 10 := by rw [zbj, mul_one]
  have hneg_eq : (fun n : ℕ => len (-((n : ℤ) + 1))) = (fun n : ℕ => len ((n + 1 : ℕ) : ℤ)) := by
    ext n; rw [zb1]; push_cast; rfl
  have hneg_sum : Summable (fun n : ℕ => len (-((n : ℤ) + 1))) := by
    rw [hneg_eq]
    exact hnat_sum.comp_injective (fun a b h => by omega)
  have hsplit := tsum_of_nat_of_neg_add_one hnat_sum hneg_sum
  unfold totalLen
  rw [hsplit, hneg_eq]
  have htail : ∑' k : ℕ, len k = len 0 + ∑' k : ℕ, len ((k + 1 : ℕ) : ℤ) :=
    hnat_sum.tsum_eq_zero_add
  linarith [z_j 0]
lemma v_g (n : ℤ) :
    len (n + 1) / len n - 1 = -(2 * (n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + 20) := by
  unfold len
  push_cast
  have h1 : (20 : ℝ) * ((n : ℝ) ^ 2 + 20) ≠ 0 := by positivity
  have h2 : (20 : ℝ) * (((n : ℝ) + 1) ^ 2 + 20) ≠ 0 := by positivity
  have h3 : ((n : ℝ) + 1) ^ 2 + 20 ≠ 0 := by positivity
  field_simp
  ring
lemma x_f (n : ℤ) : |len (n + 1) / len n - 1| ≤ 1 / 3 := by
  rw [v_g, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 + 20)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : |2 * (n : ℝ) + 1| ≤ (((n : ℝ) + 1) ^ 2 + 20) / 3 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((n : ℝ) + 4), sq_nonneg ((n : ℝ) - 2)]
  linarith
lemma q_t (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → |len (n + 1) / len n - 1| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε + 2)
  refine ⟨N, fun n hn => ?_⟩
  rw [v_g, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 + 20)]
  have hna : (N : ℝ) ≤ |(n : ℝ)| := by
    have : (N : ℝ) ≤ (n.natAbs : ℝ) := Nat.cast_le.mpr hn
    simpa [Int.cast_abs] using this
  have h6 : 6 / ε < |(n : ℝ)| := by linarith
  have hna2 : 2 < |(n : ℝ)| := by linarith [show (0 : ℝ) < 6 / ε by positivity]
  have hnum : |2 * (n : ℝ) + 1| ≤ 3 * |(n : ℝ)| := by
    calc |2 * (n : ℝ) + 1| ≤ |2 * (n : ℝ)| + |1| := abs_add_le _ _
      _ = 2 * |(n : ℝ)| + 1 := by rw [abs_mul, abs_of_pos two_pos, abs_one]
      _ ≤ 3 * |(n : ℝ)| := by linarith
  have hden : (|(n : ℝ)| - 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 + 20 := by
    rcases le_or_gt 0 (n : ℝ) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_neg h]; nlinarith
  have hden2 : (1 / 2 : ℝ) * |(n : ℝ)| ^ 2 ≤ ((n : ℝ) + 1) ^ 2 + 20 := by
    have : (1 / 2 : ℝ) * |(n : ℝ)| ^ 2 ≤ (|(n : ℝ)| - 1) ^ 2 + 20 := by
      nlinarith [sq_nonneg (|(n : ℝ)| - 2)]
    rcases le_or_gt 0 (n : ℝ) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_neg h]; nlinarith
  have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 + 20 := by positivity
  rw [div_lt_iff₀ hden_pos]
  have h6' : 6 < |(n : ℝ)| * ε := (div_lt_iff₀ hε).mp h6
  have hna_pos : 0 < |(n : ℝ)| := by linarith
  nlinarith
def g0Minus (t : ℝ) : ℝ :=
  (1 - totalLen) * t + ∑' n : ℤ, if orbX n < t then len n else 0
def j_q (t : ℝ) : ℝ :=
  (1 - totalLen) * t + ∑' n : ℤ, if orbX n ≤ t then len n else 0
def z_g (t : ℝ) : ℝ := (⌊t⌋ : ℝ) + g0Minus (fract t)
def w_6 (t : ℝ) : ℝ := (⌊t⌋ : ℝ) + j_q (fract t)
lemma z_8 (P : ℤ → Prop) [DecidablePred P] :
    Summable (fun n : ℤ => if P n then len n else 0) :=
  Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact (z_j n).le; exact le_refl 0])
    (fun n => by split_ifs <;> [exact le_refl _; exact (z_j n).le]) y_w
lemma y_a (t : ℝ) (k : ℤ) : z_g (t + k) = z_g t + k := by
  simp only [z_g, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]; ring
lemma w_5 (t : ℝ) (k : ℤ) : w_6 (t + k) = w_6 t + k := by
  simp only [w_6, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]; ring
lemma u_i : z_g 0 = 0 := by
  simp only [z_g, Int.floor_zero, Int.cast_zero, zero_add, Int.fract_zero, g0Minus, mul_zero]
  have h : (fun n : ℤ => if orbX n < 0 then len n else 0) = fun _ => (0 : ℝ) := by
    ext n; simp [not_lt.mpr (y_y n)]
  rw [h, tsum_zero]
lemma q_3 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g0Minus t := by
  unfold g0Minus
  have h1 : 0 ≤ (1 - totalLen) * t := mul_nonneg (by linarith [x_5]) ht
  have h2 : 0 ≤ ∑' n : ℤ, if orbX n < t then len n else 0 :=
    tsum_nonneg fun n => by split_ifs <;> [exact (z_j n).le; exact le_refl 0]
  linarith
lemma q_g {t : ℝ} (ht : t < 1) : j_q t < 1 := by
  unfold j_q
  have h1 : (1 - totalLen) * t < 1 - totalLen := by
    have : 0 < 1 - totalLen := by linarith [x_5]
    nlinarith
  have h2 : ∑' n : ℤ, (if orbX n ≤ t then len n else 0) ≤ totalLen :=
    Summable.tsum_le_tsum (fun n => by split_ifs <;> [exact le_refl _; exact (z_j n).le])
      (z_8 (fun n => orbX n ≤ t)) y_w
  linarith
lemma x_z (t : ℝ) : z_g t ≤ w_6 t := by
  unfold z_g w_6 g0Minus j_q
  have hts : (∑' n : ℤ, if orbX n < fract t then len n else 0) ≤
      ∑' n : ℤ, if orbX n ≤ fract t then len n else 0 :=
    Summable.tsum_le_tsum (fun n => by
      split_ifs with h1 h2
      · exact le_refl _
      · exact absurd (le_of_lt h1) h2
      · exact (z_j n).le
      · exact le_refl _)
      (z_8 (fun n => orbX n < fract t))
      (z_8 (fun n => orbX n ≤ fract t))
  linarith
lemma y_6 {t₁ t₂ : ℝ} (hlt : t₁ < t₂) :
    w_6 t₁ + (1 - totalLen) * (t₂ - t₁) ≤ z_g t₂ := by
  have h1L : 0 < 1 - totalLen := by linarith [x_5]
  rcases eq_or_lt_of_le (Int.floor_mono hlt.le) with hfl | hfl
  · have hf_lt : fract t₁ < fract t₂ := by
      simp only [fract, hfl]; linarith
    have hts : ∑' n : ℤ, (if orbX n ≤ fract t₁ then len n else 0) ≤
        ∑' n : ℤ, (if orbX n < fract t₂ then len n else 0) :=
      Summable.tsum_le_tsum (fun n => by
        split_ifs with h1 h2
        · exact le_refl _
        · exact absurd (lt_of_le_of_lt h1 hf_lt) h2
        · exact (z_j n).le
        · exact le_refl _)
        (z_8 (fun n => orbX n ≤ fract t₁))
        (z_8 (fun n => orbX n < fract t₂))
    unfold w_6 z_g j_q g0Minus
    have hd : t₂ - t₁ = fract t₂ - fract t₁ := by
      simp only [fract, hfl]; ring
    rw [hfl, hd]
    linarith
  · have hfl' : (⌊t₁⌋ : ℝ) + 1 ≤ (⌊t₂⌋ : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hfl
    have hsum1 : ∑' n : ℤ, (if orbX n ≤ fract t₁ then len n else 0) ≤ totalLen :=
      Summable.tsum_le_tsum (fun n => by split_ifs <;> [exact le_refl _; exact (z_j n).le])
        (z_8 (fun n => orbX n ≤ fract t₁)) y_w
    have hsum2 : 0 ≤ ∑' n : ℤ, (if orbX n < fract t₂ then len n else 0) :=
      tsum_nonneg fun n => by split_ifs <;> [exact (z_j n).le; exact le_refl 0]
    have hdiff : t₂ - t₁ = ((⌊t₂⌋ : ℝ) - (⌊t₁⌋ : ℝ)) + (fract t₂ - fract t₁) := by
      simp only [fract]; ring
    have hL : 0 ≤ totalLen := u_o.le
    unfold w_6 z_g j_q g0Minus
    rw [hdiff]
    nlinarith
lemma x_3 (n : ℤ) :
    w_6 (orbX n) - z_g (orbX n) = len n := by
  have hfl : ⌊orbX n⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨y_y n, y_z n⟩
  have hfr : fract (orbX n) = orbX n := Int.fract_eq_self.mpr ⟨y_y n, y_z n⟩
  simp only [w_6, z_g, hfl, hfr, Int.cast_zero, zero_add, j_q, g0Minus]
  have hdiff : (fun m : ℤ => (if orbX m ≤ orbX n then len m else 0) -
      (if orbX m < orbX n then len m else 0)) =
      fun m : ℤ => if m = n then len m else 0 := by
    ext m
    by_cases hmn : m = n
    · subst hmn; simp
    · have hne : orbX m ≠ orbX n := fun h => hmn (q_1 h)
      have hiff : orbX m ≤ orbX n ↔ orbX m < orbX n := le_iff_lt_or_eq.trans (by simp [hne])
      simp [hmn, hiff]
  have hsub := Summable.tsum_sub (z_8 (fun m => orbX m ≤ orbX n))
    (z_8 (fun m => orbX m < orbX n))
  calc (1 - totalLen) * orbX n + ∑' m : ℤ, (if orbX m ≤ orbX n then len m else 0) -
        ((1 - totalLen) * orbX n + ∑' m : ℤ, (if orbX m < orbX n then len m else 0))
    _ = (∑' m : ℤ, if orbX m ≤ orbX n then len m else 0) -
        (∑' m : ℤ, if orbX m < orbX n then len m else 0) := by ring
    _ = ∑' m : ℤ, ((if orbX m ≤ orbX n then len m else 0) -
        (if orbX m < orbX n then len m else 0)) := hsub.symm
    _ = ∑' m : ℤ, (if m = n then len m else 0) := by rw [hdiff]
    _ = len n := tsum_ite_eq n len
def gapA (n : ℤ) : ℝ := z_g (orbX n)
def gapB (n : ℤ) : ℝ := w_6 (orbX n)
lemma x_l (n : ℤ) : 0 ≤ gapA n := by
  have hfl : ⌊orbX n⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨y_y n, y_z n⟩
  have hfr : fract (orbX n) = orbX n := Int.fract_eq_self.mpr ⟨y_y n, y_z n⟩
  simp only [gapA, z_g, hfl, hfr, Int.cast_zero, zero_add]
  exact q_3 (y_y n)
lemma x_0 (n : ℤ) : gapB n < 1 := by
  have hfl : ⌊orbX n⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨y_y n, y_z n⟩
  have hfr : fract (orbX n) = orbX n := Int.fract_eq_self.mpr ⟨y_y n, y_z n⟩
  simp only [gapB, w_6, hfl, hfr, Int.cast_zero, zero_add]
  exact q_g (y_z n)
lemma y_f (n : ℤ) : gapB n - gapA n = len n := x_3 n
lemma k_b : gapA 0 = 0 := by simp [gapA, m_n, u_i]
lemma zbl : gapB 0 = len 0 := by linarith [y_f 0, k_b]
lemma y_v {m n : ℤ} (hmn : m ≠ n) :
    Disjoint (Ioo (gapA m) (gapB m)) (Ioo (gapA n) (gapB n)) := by
  rw [Set.disjoint_left]
  intro y hm hn
  have hne : orbX m ≠ orbX n := fun h => hmn (q_1 h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := y_6 hlt
    have h1L : 0 < 1 - totalLen := by linarith [x_5]
    have : gapB m < gapA n := by unfold gapB gapA; nlinarith
    linarith [hm.2, hn.1]
  · have := y_6 hgt
    have h1L : 0 < 1 - totalLen := by linarith [x_5]
    have : gapB n < gapA m := by unfold gapB gapA; nlinarith
    linarith [hm.1, hn.2]
def m_g (y : ℝ) : ℝ := sSup {t : ℝ | z_g t ≤ y}
lemma j_l (y : ℝ) : {t : ℝ | z_g t ≤ y}.Nonempty := by
  refine ⟨((⌊y⌋ - 1 : ℤ) : ℝ), ?_⟩
  change z_g ((⌊y⌋ - 1 : ℤ) : ℝ) ≤ y
  have h := y_a 0 (⌊y⌋ - 1)
  rw [zero_add, u_i, zero_add] at h
  rw [h]; push_cast; linarith [Int.floor_le y]
lemma u_w (y : ℝ) : BddAbove {t : ℝ | z_g t ≤ y} := by
  refine ⟨((⌈y⌉ + 1 : ℤ) : ℝ), fun t ht => ?_⟩
  by_contra hgt
  push Not at hgt
  have h1 := y_6 hgt
  have h0 : z_g ((⌈y⌉ + 1 : ℤ) : ℝ) ≤ w_6 ((⌈y⌉ + 1 : ℤ) : ℝ) := x_z _
  have hval : z_g ((⌈y⌉ + 1 : ℤ) : ℝ) = ((⌈y⌉ + 1 : ℤ) : ℝ) := by
    have := y_a 0 (⌈y⌉ + 1)
    rw [zero_add, u_i, zero_add] at this
    exact this
  have h1L : 0 < 1 - totalLen := by linarith [x_5]
  have hceil : y ≤ (⌈y⌉ : ℝ) := Int.le_ceil y
  have : y < z_g t := by
    have hval' : z_g (((⌈y⌉ + 1 : ℤ) : ℝ)) = (⌈y⌉ : ℝ) + 1 := by simpa using hval
    have hgt' : (⌈y⌉ : ℝ) + 1 < t := by simpa using hgt
    have h1' : w_6 (((⌈y⌉ + 1 : ℤ) : ℝ)) + (1 - totalLen) * (t - ((⌈y⌉ : ℝ) + 1)) ≤ z_g t := by
      simpa using h1
    nlinarith
  linarith [show z_g t ≤ y from ht]
lemma x_h {t y : ℝ} (h1 : z_g t ≤ y) (h2 : y ≤ w_6 t) :
    m_g y = t := by
  apply le_antisymm
  · refine csSup_le (j_l y) fun s hs => ?_
    by_contra hgt
    push Not at hgt
    have := y_6 hgt
    have h1L : 0 < 1 - totalLen := by linarith [x_5]
    have : y < z_g s := by nlinarith
    linarith [show z_g s ≤ y from hs]
  · exact le_csSup (u_w y) h1
lemma k_x (y : ℝ) : z_g (m_g y) ≤ y ∧ y ≤ w_6 (m_g y) := by
  set t := m_g y
  constructor
  · by_contra hlt
    push Not at hlt
    have hleft : ∀ ε > 0, ∃ δ > 0, ∀ s, t - δ < s → s ≤ t → z_g t - ε < z_g s := by
      intro ε hε
      by_cases hfr : 0 < fract t
      · have hs := z_8 (fun n => orbX n < fract t)
        have hhas := hs.hasSum
        rw [HasSum] at hhas
        obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hhas (ε / 2) (half_pos hε))
        have hF' := hF F (le_refl F)
        rw [Real.dist_eq] at hF'
        let F' := F.filter (fun n => orbX n < fract t)
        have hδ1 : ∃ δ₁ > 0, δ₁ ≤ fract t ∧ ∀ n ∈ F', orbX n < fract t - δ₁ := by
          by_cases hne : F'.Nonempty
          · let m := F'.sup' hne orbX
            have hm : m < fract t := by
              rw [Finset.sup'_lt_iff]
              intro n hn; exact (Finset.mem_filter.mp hn).2
            refine ⟨min (fract t) ((fract t - m) / 2), lt_min hfr (by linarith),
              min_le_left _ _, fun n hn => ?_⟩
            have hle : orbX n ≤ m := Finset.le_sup' orbX hn
            linarith [min_le_right (fract t) ((fract t - m) / 2)]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact ⟨fract t, hfr, le_refl _, fun n hn => by simp [hne] at hn⟩
        obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_spec⟩ := hδ1
        refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (half_pos hε), fun s hs1 hs2 => ?_⟩
        have hfl_eq : ⌊s⌋ = ⌊t⌋ := by
          have h1 : (⌊t⌋ : ℝ) ≤ s := by
            have hfr_eq : fract t = t - (⌊t⌋ : ℝ) := rfl
            linarith [min_le_left δ₁ (ε / 2)]
          have h2 : s < (⌊t⌋ : ℝ) + 1 := by linarith [Int.lt_floor_add_one t]
          exact Int.floor_eq_iff.mpr ⟨h1, h2⟩
        have hfr_s : fract t - δ₁ < fract s := by
          have : t - s < δ₁ := by linarith [min_le_left δ₁ (ε / 2)]
          simp only [fract, hfl_eq]; linarith
        have hsum_F : ∑ n ∈ F, (if orbX n < fract t then len n else 0) ≤
            ∑' n : ℤ, (if orbX n < fract s then len n else 0) := by
          calc ∑ n ∈ F, (if orbX n < fract t then len n else 0)
            _ = ∑ n ∈ F', len n := by rw [Finset.sum_filter]
            _ = ∑ n ∈ F', (if orbX n < fract s then len n else 0) := by
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [if_pos ((hδ₁_spec n hn).trans hfr_s)]
            _ ≤ ∑' n : ℤ, (if orbX n < fract s then len n else 0) :=
              (z_8 (fun n => orbX n < fract s)).sum_le_tsum F'
                (fun n _ => by split_ifs <;> [exact (z_j n).le; exact le_refl 0])
        have hts_diff : (∑' n : ℤ, if orbX n < fract t then len n else 0) -
            (∑' n : ℤ, if orbX n < fract s then len n else 0) < ε / 2 := by
          have hle1 : (∑ n ∈ F, if orbX n < fract t then len n else 0) ≤
              ∑' n : ℤ, if orbX n < fract t then len n else 0 :=
            hs.sum_le_tsum F (fun n _ => by split_ifs <;> [exact (z_j n).le; exact le_refl 0])
          rw [abs_of_nonpos (sub_nonpos.mpr hle1)] at hF'
          linarith
        have hts_lin : (1 - totalLen) * (fract t - fract s) < ε / 2 := by
          have hts : t - s < ε / 2 := by linarith [min_le_right δ₁ (ε / 2)]
          have hts' : fract t - fract s = t - s := by simp only [fract, hfl_eq]; ring
          rw [hts']
          have hL : 0 < totalLen := u_o
          nlinarith
        unfold z_g g0Minus
        rw [hfl_eq]
        linarith
      · have hfr0 : fract t = 0 := le_antisymm (not_lt.mp hfr) (Int.fract_nonneg t)
        have ht_int : t = (⌊t⌋ : ℝ) := by
          have : fract t = t - (⌊t⌋ : ℝ) := rfl
          linarith
        have hval_t : z_g t = t := by
          have := y_a 0 ⌊t⌋
          rw [zero_add, u_i, zero_add] at this
          rw [ht_int, this]
        have hhas := y_w.hasSum
        rw [HasSum] at hhas
        obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hhas (ε / 2) (half_pos hε))
        have hF' := hF F (le_refl F)
        rw [Real.dist_eq] at hF'
        have hδ1 : ∃ δ₁ > 0, δ₁ ≤ 1 ∧ ∀ n ∈ F, orbX n < 1 - δ₁ := by
          by_cases hne : F.Nonempty
          · let m := F.sup' hne orbX
            have hm : m < 1 := by
              rw [Finset.sup'_lt_iff]
              intro n _; exact y_z n
            refine ⟨min 1 ((1 - m) / 2), lt_min one_pos (by linarith), min_le_left _ _, fun n hn => ?_⟩
            have hle : orbX n ≤ m := Finset.le_sup' orbX hn
            linarith [min_le_right (1 : ℝ) ((1 - m) / 2)]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact ⟨1, one_pos, le_refl _, fun n hn => by simp [hne] at hn⟩
        obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_spec⟩ := hδ1
        refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (half_pos hε), fun s hs1 hs2 => ?_⟩
        rcases eq_or_lt_of_le hs2 with rfl | hlt_s
        · linarith
        · have hfl_s : ⌊s⌋ = ⌊t⌋ - 1 := by
            have h1 : ((⌊t⌋ - 1 : ℤ) : ℝ) ≤ s := by
              push_cast; linarith [min_le_left δ₁ (ε / 2)]
            have h2 : s < ((⌊t⌋ - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
            exact Int.floor_eq_iff.mpr ⟨h1, h2⟩
          have hfr_s : 1 - δ₁ < fract s := by
            have hts : t - s < δ₁ := by linarith [min_le_left δ₁ (ε / 2)]
            simp only [fract, hfl_s, Int.cast_sub, Int.cast_one]; linarith
          have hsum_F : ∑ n ∈ F, len n ≤ ∑' n : ℤ, (if orbX n < fract s then len n else 0) := by
            calc ∑ n ∈ F, len n
              _ = ∑ n ∈ F, (if orbX n < fract s then len n else 0) := by
                refine Finset.sum_congr rfl fun n hn => ?_
                rw [if_pos ((hδ₁_spec n hn).trans hfr_s)]
              _ ≤ ∑' n : ℤ, (if orbX n < fract s then len n else 0) :=
                (z_8 (fun n => orbX n < fract s)).sum_le_tsum F
                  (fun n _ => by split_ifs <;> [exact (z_j n).le; exact le_refl 0])
          have hle1 : ∑ n ∈ F, len n ≤ ∑' n : ℤ, len n :=
            y_w.sum_le_tsum F (fun n _ => (z_j n).le)
          rw [abs_of_nonpos (sub_nonpos.mpr hle1)] at hF'
          have hts : t - s < ε / 2 := by linarith [min_le_right δ₁ (ε / 2)]
          have hfr_s' : 1 - fract s = t - s := by
            simp only [fract, hfl_s, Int.cast_sub, Int.cast_one]; linarith
          have hlin : (1 - totalLen) * (1 - fract s) < ε / 2 := by
            rw [hfr_s']
            have hL : 0 < totalLen := u_o
            nlinarith
          rw [hval_t]
          unfold z_g g0Minus
          unfold totalLen at hlin ⊢
          rw [hfl_s, Int.cast_sub, Int.cast_one]
          linarith
    obtain ⟨δ, hδ, hδ_spec⟩ := hleft (z_g t - y) (by linarith)
    have hupper : ∀ s ∈ {s : ℝ | z_g s ≤ y}, s ≤ t - δ := by
      intro s hs
      have hst : s ≤ t := le_csSup (u_w y) hs
      by_contra hgt
      push Not at hgt
      have := hδ_spec s hgt hst
      linarith [show z_g s ≤ y from hs]
    have ht_le : t ≤ t - δ := csSup_le (j_l y) hupper
    linarith
  · by_contra hlt
    push Not at hlt
    have hright : ∀ ε > 0, ∃ δ > 0, ∀ s, t < s → s < t + δ → z_g s < w_6 t + ε := by
      intro ε hε
      have hδ0 : 0 < 1 - fract t := by linarith [Int.fract_lt_one t]
      have hs := z_8 (fun n => fract t < orbX n)
      have hhas := hs.hasSum
      rw [HasSum] at hhas
      obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hhas (ε / 2) (half_pos hε))
      have hF' := hF F (le_refl F)
      rw [Real.dist_eq] at hF'
      let F' := F.filter (fun n => fract t < orbX n)
      have hδ1 : ∃ δ₁ > 0, δ₁ ≤ 1 - fract t ∧ ∀ n ∈ F', fract t + δ₁ ≤ orbX n := by
        by_cases hne : F'.Nonempty
        · let m := F'.inf' hne orbX
          have hm : fract t < m := by
            rw [Finset.lt_inf'_iff]
            intro n hn; exact (Finset.mem_filter.mp hn).2
          refine ⟨min (1 - fract t) ((m - fract t) / 2), lt_min hδ0 (by linarith),
            min_le_left _ _, fun n hn => ?_⟩
          have hle : m ≤ orbX n := Finset.inf'_le orbX hn
          linarith [min_le_right (1 - fract t) ((m - fract t) / 2)]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨1 - fract t, hδ0, le_refl _, fun n hn => by simp [hne] at hn⟩
      obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_spec⟩ := hδ1
      refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (half_pos hε), fun s hs1 hs2 => ?_⟩
      have hfl_eq : ⌊s⌋ = ⌊t⌋ := by
        have h1 : (⌊t⌋ : ℝ) ≤ s := (Int.floor_le t).trans hs1.le
        have h2 : s < (⌊t⌋ : ℝ) + 1 := by
          have : t + (1 - fract t) = (⌊t⌋ : ℝ) + 1 := by simp only [fract]; ring
          linarith [min_le_left δ₁ (ε / 2)]
        exact Int.floor_eq_iff.mpr ⟨h1, h2⟩
      have hfr_s : fract s < fract t + δ₁ := by
        have : s - t < δ₁ := by linarith [min_le_left δ₁ (ε / 2)]
        simp only [fract, hfl_eq]; linarith
      have hdiff_le : (∑' n : ℤ, if orbX n < fract s then len n else 0) -
          (∑' n : ℤ, if orbX n ≤ fract t then len n else 0) < ε / 2 := by
        have hsub := Summable.tsum_sub (z_8 (fun n => orbX n < fract s))
          (z_8 (fun n => orbX n ≤ fract t))
        rw [← hsub]
        have hle_tail : ∀ n : ℤ,
            (if orbX n < fract s then len n else 0) -
            (if orbX n ≤ fract t then len n else 0) ≤
            (if fract t < orbX n then len n else 0) -
            (if n ∈ F then (if fract t < orbX n then len n else 0) else 0) := by
          intro n
          by_cases hlt1 : fract t < orbX n
          · have hnotle : ¬ orbX n ≤ fract t := not_le.mpr hlt1
            by_cases hnF : n ∈ F
            · have hnF' : n ∈ F' := Finset.mem_filter.mpr ⟨hnF, hlt1⟩
              have hnotlt : ¬ orbX n < fract s := not_lt.mpr (hfr_s.le.trans (hδ₁_spec n hnF'))
              simp [hlt1, hnotle, hnF, hnotlt]
            · simp only [hlt1, hnotle, hnF, ↓reduceIte, sub_zero]
              split_ifs <;> [exact le_refl _; exact (z_j n).le]
          · have hle1 : orbX n ≤ fract t := not_lt.mp hlt1
            have hlt_s : orbX n < fract s := lt_of_le_of_lt hle1 (by
              simp only [fract, hfl_eq]; linarith)
            simp [hlt1, hle1, hlt_s]
        have hsF : Summable (fun n : ℤ => if n ∈ F then (if fract t < orbX n then len n else 0) else 0) :=
          summable_of_ne_finset_zero (s := F) (fun n hn => if_neg hn)
        have htsF : (∑' n : ℤ, if n ∈ F then (if fract t < orbX n then len n else 0) else 0) =
            ∑ n ∈ F, if fract t < orbX n then len n else 0 := by
          rw [tsum_eq_sum (s := F) (fun n hn => if_neg hn)]
          exact Finset.sum_congr rfl fun n hn => if_pos hn
        have hts_le : (∑' n : ℤ, ((if orbX n < fract s then len n else 0) -
            (if orbX n ≤ fract t then len n else 0))) ≤
            (∑' n : ℤ, if fract t < orbX n then len n else 0) -
            (∑ n ∈ F, if fract t < orbX n then len n else 0) := by
          rw [← htsF, ← Summable.tsum_sub hs hsF]
          exact Summable.tsum_le_tsum hle_tail
            ((z_8 (fun n => orbX n < fract s)).sub
              (z_8 (fun n => orbX n ≤ fract t))) (hs.sub hsF)
        have hle_F : ∑ n ∈ F, (if fract t < orbX n then len n else 0) ≤
            ∑' n : ℤ, if fract t < orbX n then len n else 0 :=
          hs.sum_le_tsum F (fun n _ => by split_ifs <;> [exact (z_j n).le; exact le_refl 0])
        rw [abs_of_nonpos (sub_nonpos.mpr hle_F)] at hF'
        linarith
      have hlin : (1 - totalLen) * (fract s - fract t) < ε / 2 := by
        have hst : s - t < ε / 2 := by linarith [min_le_right δ₁ (ε / 2)]
        have hst' : fract s - fract t = s - t := by simp only [fract, hfl_eq]; ring
        rw [hst']
        have hL : 0 < totalLen := u_o
        nlinarith
      unfold z_g w_6 g0Minus j_q
      rw [hfl_eq]
      linarith
    obtain ⟨δ, hδ, hδ_spec⟩ := hright (y - w_6 t) (by linarith)
    have hs_mem : t + δ / 2 ∈ {s : ℝ | z_g s ≤ y} := by
      have h1 := hδ_spec (t + δ / 2) (by linarith) (by linarith)
      change z_g (t + δ / 2) ≤ y
      linarith
    have hle : t + δ / 2 ≤ t := le_csSup (u_w y) hs_mem
    linarith
lemma zah (y : ℝ) (k : ℤ) : m_g (y + k) = m_g y + k := by
  have ⟨h1, h2⟩ := k_x y
  refine x_h ?_ ?_
  · rw [y_a]; linarith
  · rw [w_5]; linarith
def ψ0 (s : ℝ) : ℝ := if 0 < s ∧ s < 1 then 6 * s * (1 - s) else 0
lemma ψ0_nonneg (s : ℝ) : 0 ≤ ψ0 s := by
  unfold ψ0; split_ifs with h
  · nlinarith [h.1, h.2]
  · exact le_refl 0
lemma ψ0_le (s : ℝ) : ψ0 s ≤ 3 / 2 := by
  unfold ψ0; split_ifs with h
  · nlinarith [sq_nonneg (s - 1 / 2)]
  · norm_num
lemma ψ0_continuous : Continuous ψ0 := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with h0 | rfl | h0
  · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
    filter_upwards [Iio_mem_nhds h0] with x hx
    have hx' : x < 0 := hx
    simp [ψ0, not_lt.mpr hx'.le]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 6), lt_min (by norm_num) (by positivity), fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq]
    simp only [ψ0, lt_self_iff_false, false_and, ↓reduceIte, sub_zero]
    split_ifs with h
    · rw [abs_of_nonneg (by nlinarith [h.1, h.2])]
      have hx1 : x < ε / 6 := (le_abs_self x).trans_lt (hx.trans_le (min_le_right _ _))
      nlinarith [h.1, h.2]
    · simpa using hε
  · rcases lt_trichotomy s 1 with h1 | rfl | h1
    · refine ContinuousAt.congr (by fun_prop : ContinuousAt (fun x : ℝ => 6 * x * (1 - x)) s) ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with x hx
      simp [ψ0, hx.1, hx.2]
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (ε / 6), lt_min (by norm_num) (by positivity), fun x hx => ?_⟩
      rw [Real.dist_eq] at hx ⊢
      simp only [ψ0, lt_self_iff_false, and_false, ↓reduceIte, sub_zero]
      split_ifs with h
      · rw [abs_of_nonneg (by nlinarith [h.1, h.2])]
        have hx1 : 1 - x < ε / 6 := by
          have : |x - 1| < ε / 6 := hx.trans_le (min_le_right _ _)
          rw [abs_of_neg (by linarith [h.2])] at this; linarith
        nlinarith [h.1, h.2]
      · simpa using hε
    · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
      filter_upwards [Ioi_mem_nhds h1] with x hx
      have hx' : 1 < x := hx
      simp [ψ0, not_lt.mpr hx'.le]
lemma integral_ψ0 : ∫ s in (0 : ℝ)..1, ψ0 s = 1 := by
  have hcongr : Set.EqOn ψ0 (fun s => 6 * s * (1 - s)) (Ioo 0 1) := fun s hs => by
    simp [ψ0, hs.1, hs.2]
  have heq : ∫ s in (0 : ℝ)..1, ψ0 s = ∫ s in (0 : ℝ)..1, (6 * s - 6 * s ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    rw [← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [hcongr hs]; ring
  rw [heq]
  have hprim : ∀ s, HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3) (6 * s - 6 * s ^ 2) s := fun s => by
    have h1 := ((hasDerivAt_pow 2 s).const_mul 3).fun_sub ((hasDerivAt_pow 3 s).const_mul 2)
    have h2 : 3 * ((2 : ℕ) * s ^ (2 - 1)) - 2 * ((3 : ℕ) * s ^ (3 - 1)) = 6 * s - 6 * s ^ 2 := by
      norm_num; ring
    rwa [h2] at h1
  have hint : IntervalIntegrable (fun s : ℝ => 6 * s - 6 * s ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ => 6 * s - 6 * s ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hprim s) hint]
  norm_num
def y_l (n : ℤ) (y : ℝ) : ℝ :=
  (len (n + 1) / len n - 1) * ψ0 ((fract y - gapA n) / len n)
lemma z_7 {n : ℤ} {y : ℝ} (h : fract y ∉ Ioo (gapA n) (gapB n)) :
    y_l n y = 0 := by
  unfold y_l ψ0
  have hiff : ¬ (0 < (fract y - gapA n) / len n ∧ (fract y - gapA n) / len n < 1) := by
    intro ⟨h1, h2⟩
    have hl := z_j n
    have ha : gapA n < fract y := by linarith [(div_pos_iff_of_pos_right hl).mp h1]
    have hb : fract y < gapB n := by
      have := (div_lt_one hl).mp h2
      linarith [y_f n]
    exact h ⟨ha, hb⟩
  simp [hiff]
lemma z_r (n : ℤ) : Continuous (y_l n) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : fract y = 0
  · have hy_int : y = (⌊y⌋ : ℝ) := by
      have : fract y = y - (⌊y⌋ : ℝ) := rfl
      linarith
    have h0 : y_l n y = 0 := z_7 (by rw [hy]; intro h; linarith [x_l n, h.1])
    rw [Metric.continuousAt_iff]
    intro ε hε
    by_cases hn : n = 0
    · subst hn
      have hpos : 0 < 1 - gapB 0 := by linarith [x_0 0]
      let g0 : ℝ → ℝ := fun x => (len (0 + 1) / len 0 - 1) * ψ0 (x / len 0)
      have hg0_cont : Continuous g0 :=
        continuous_const.mul (ψ0_continuous.comp (continuous_id.div_const (len 0)))
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp (hg0_cont.continuousAt (x := (0 : ℝ))) ε hε
      refine ⟨min (min (1 / 2) (1 - gapB 0)) δ₁, lt_min (lt_min (by norm_num) hpos) hδ₁, fun z hz => ?_⟩
      rw [h0, Real.dist_eq, sub_zero]
      rw [Real.dist_eq] at hz
      rcases le_or_gt y z with hle | hlt
      · have hfr_z : fract z = z - y := by
          have hfl : ⌊z⌋ = ⌊y⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by
            linarith [(le_abs_self (z - y)).trans_lt (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]⟩
          change z - (⌊z⌋ : ℝ) = z - y; rw [hfl, ← hy_int]
        have hspec := hδ₁_spec (x := z - y) (by
          rw [Real.dist_eq, sub_zero]; exact hz.trans_le (min_le_right _ _))
        have hzero : g0 0 = 0 := by simp [g0, ψ0]
        rw [Real.dist_eq, hzero, sub_zero] at hspec
        simpa [y_l, g0, hfr_z, k_b] using hspec
      · have hfr_z : fract z = 1 + (z - y) := by
          have h1 : |z - y| < 1 / 2 := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          have hfl : ⌊z⌋ = ⌊y⌋ - 1 := Int.floor_eq_iff.mpr ⟨by
            push_cast; rw [abs_of_neg (by linarith)] at h1; linarith, by push_cast; linarith⟩
          change z - (⌊z⌋ : ℝ) = 1 + (z - y); rw [hfl, Int.cast_sub, Int.cast_one, ← hy_int]; ring
        have hgt : gapB 0 < fract z := by
          have h1 : |z - y| < 1 - gapB 0 := hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
          rw [abs_of_neg (by linarith)] at h1
          linarith
        have := z_7 (n := 0) (y := z) (fun h => by linarith [h.2])
        simpa [this] using hε
    · have ha_pos : 0 < gapA n := by
        have hlt : (0 : ℝ) < orbX n := j_w hn
        have := y_6 hlt
        have h1L : 0 < 1 - totalLen := by linarith [x_5]
        have hg0 : 0 < w_6 0 := by
          have := x_3 0
          rw [m_n, u_i] at this
          linarith [z_j 0]
        unfold gapA; nlinarith
      have hb_lt : 0 < 1 - gapB n := by linarith [x_0 n]
      refine ⟨min (min (1 / 2) (gapA n)) (1 - gapB n), lt_min (lt_min (by norm_num) ha_pos) hb_lt, fun z hz => ?_⟩
      rw [h0, Real.dist_eq, sub_zero]
      rw [Real.dist_eq] at hz
      have hnot : fract z ∉ Ioo (gapA n) (gapB n) := by
        rcases le_or_gt y z with hle | hlt
        · have h1 : z - y < 1 / 2 := (le_abs_self _).trans_lt (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
          have hfl : ⌊z⌋ = ⌊y⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
          have hfr_z : fract z = z - y := by change z - (⌊z⌋ : ℝ) = z - y; rw [hfl, ← hy_int]
          have h2 : z - y < gapA n := (le_abs_self _).trans_lt (hz.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
          intro h; linarith [h.1]
        · have h1 : y - z < 1 / 2 := by
            have := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
            rw [abs_of_neg (by linarith)] at this; linarith
          have hfl : ⌊z⌋ = ⌊y⌋ - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          have hfr_z : fract z = 1 + (z - y) := by
            change z - (⌊z⌋ : ℝ) = 1 + (z - y); rw [hfl, Int.cast_sub, Int.cast_one, ← hy_int]; ring
          have h2 : y - z < 1 - gapB n := by
            have := hz.trans_le (min_le_right _ _)
            rw [abs_of_neg (by linarith)] at this; linarith
          intro h; linarith [h.2]
      simpa [z_7 hnot] using hε
  · have hfr_pos : 0 < fract y := lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hy)
    have hfr_cont : ContinuousAt fract y := by
      refine ContinuousAt.congr (by fun_prop : ContinuousAt (fun z : ℝ => z - (⌊y⌋ : ℝ)) y) ?_
      have hmem : y ∈ Ioo (⌊y⌋ : ℝ) ((⌊y⌋ : ℝ) + 1) := by
        have : fract y = y - (⌊y⌋ : ℝ) := rfl
        exact ⟨by linarith, Int.lt_floor_add_one y⟩
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with z hz
      have hfl : ⌊z⌋ = ⌊y⌋ := Int.floor_eq_iff.mpr ⟨hz.1.le, hz.2⟩
      change z - (⌊y⌋ : ℝ) = z - (⌊z⌋ : ℝ); rw [hfl]
    exact (continuousAt_const.mul
      (ψ0_continuous.continuousAt.comp ((hfr_cont.sub continuousAt_const).div_const (len n))))
def denjoyU (y : ℝ) : ℝ := 1 + ∑' n : ℤ, y_l n y
lemma m_w (y : ℝ) : denjoyU (y + 1) = denjoyU y := by
  simp [denjoyU, y_l, Int.fract_add_one]
lemma w_t (y : ℝ) :
    (∀ n : ℤ, fract y ∈ Ioo (gapA n) (gapB n) → ∑' m : ℤ, y_l m y = y_l n y) ∧
    ((∀ n : ℤ, fract y ∉ Ioo (gapA n) (gapB n)) → ∑' m : ℤ, y_l m y = 0) := by
  constructor
  · intro n hn
    refine tsum_eq_single n fun m hmn => ?_
    exact z_7 (fun hm => Set.disjoint_left.mp (y_v hmn) hm hn)
  · intro h
    have h0 : (fun m : ℤ => y_l m y) = fun _ => (0 : ℝ) := by
      ext m; exact z_7 (h m)
    rw [h0, tsum_zero]
lemma j_3 (y : ℝ) : 1 / 2 ≤ denjoyU y := by
  unfold denjoyU
  by_cases h : ∃ n : ℤ, fract y ∈ Ioo (gapA n) (gapB n)
  · obtain ⟨n, hn⟩ := h
    rw [(w_t y).1 n hn]
    unfold y_l
    have h1 : |len (n + 1) / len n - 1| ≤ 1 / 3 := x_f n
    have h2 := ψ0_nonneg ((fract y - gapA n) / len n)
    have h3 := ψ0_le ((fract y - gapA n) / len n)
    have h4 : -(1 / 3 : ℝ) ≤ len (n + 1) / len n - 1 := (abs_le.mp h1).1
    nlinarith
  · push Not at h
    rw [(w_t y).2 h]
    norm_num
lemma x_e :
    TendstoUniformly (fun N : ℕ => fun y : ℝ => 1 + ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), y_l n y)
      denjoyU atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := q_t (ε / 2) (half_pos hε)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun M hM y => ?_⟩
  rw [Real.dist_eq]
  unfold denjoyU
  by_cases h : ∃ n : ℤ, fract y ∈ Ioo (gapA n) (gapB n)
  · obtain ⟨n, hn⟩ := h
    rw [(w_t y).1 n hn]
    have hsum_eq : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), y_l m y =
        if n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) then y_l n y else 0 := by
      by_cases hmem : n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)
      · rw [if_pos hmem, Finset.sum_eq_single n]
        · intro m _ hmn; exact z_7 (fun hm => Set.disjoint_left.mp (y_v hmn) hm hn)
        · intro hnot; exact absurd hmem hnot
      · rw [if_neg hmem]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmn : m ≠ n := fun heq => hmem (heq ▸ hm)
        exact z_7 (fun hmy => Set.disjoint_left.mp (y_v hmn) hmy hn)
    rw [hsum_eq]
    by_cases hmem : n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)
    · rw [if_pos hmem]; simpa using hε
    · rw [if_neg hmem]
      have hna : N ≤ n.natAbs := by
        simp only [Finset.mem_Icc] at hmem
        omega
      have hrat := hN n hna
      have hψ1 := ψ0_nonneg ((fract y - gapA n) / len n)
      have hψ2 := ψ0_le ((fract y - gapA n) / len n)
      have : |(1 + y_l n y) - (1 + 0)| = |y_l n y| := by ring_nf
      rw [this, y_l, abs_mul, abs_of_nonneg hψ1]
      nlinarith
  · push Not at h
    rw [(w_t y).2 h]
    have hsum0 : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), y_l m y = 0 :=
      Finset.sum_eq_zero fun m _ => z_7 (h m)
    rw [hsum0]; simpa using hε
lemma y_3 : Continuous denjoyU :=
  x_e.continuous
    (Filter.Eventually.of_forall fun _ =>
      continuous_const.add (continuous_finsetSum _ fun n _ => z_r n)).frequently
lemma x_8 {n : ℤ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hle : b ≤ gapA n) :
    ∫ y in (0 : ℝ)..b, y_l n y = 0 := by
  rw [intervalIntegral.integral_of_le hb0, ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hfr : fract y = y := Int.fract_eq_self.mpr ⟨hy.1.le, hy.2.trans_le hb1⟩
  exact z_7 (by rw [hfr]; intro h; linarith [h.1, hy.2])
lemma x_9 {n : ℤ} {b : ℝ} (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hle : gapB n ≤ b) :
    ∫ y in (0 : ℝ)..b, y_l n y = len (n + 1) - len n := by
  have ha0 : 0 ≤ gapA n := x_l n
  have hab : gapA n ≤ gapB n := by linarith [y_f n, z_j n]
  have hcont : Continuous (y_l n) := z_r n
  have hsplit1 : ∫ y in (0 : ℝ)..b, y_l n y =
      (∫ y in (0 : ℝ)..gapA n, y_l n y) + (∫ y in gapA n..b, y_l n y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (gapA n))
      (hcont.intervalIntegrable (μ := volume) (gapA n) b)).symm
  have hsplit2 : ∫ y in gapA n..b, y_l n y =
      (∫ y in gapA n..gapB n, y_l n y) + (∫ y in gapB n..b, y_l n y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (gapA n) (gapB n))
      (hcont.intervalIntegrable (μ := volume) (gapB n) b)).symm
  have hpart1 : ∫ y in (0 : ℝ)..gapA n, y_l n y = 0 :=
    x_8 ha0 (hab.trans (hle.trans hb1)) (le_refl _)
  have hpart3 : ∫ y in gapB n..b, y_l n y = 0 := by
    rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hfr : fract y = y := Int.fract_eq_self.mpr ⟨ha0.trans (hab.trans hy.1.le), hy.2.trans_le hb1⟩
    exact z_7 (by rw [hfr]; intro h; linarith [h.2, hy.1])
  have hpart2 : ∫ y in gapA n..gapB n, y_l n y = len (n + 1) - len n := by
    have hcongr : ∫ y in gapA n..gapB n, y_l n y =
        ∫ y in gapA n..gapB n, (len (n + 1) / len n - 1) * ψ0 ((y - gapA n) / len n) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      rw [← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have hfr : fract y = y := Int.fract_eq_self.mpr ⟨ha0.trans hy.1.le, hy.2.trans (x_0 n)⟩
      simp [y_l, hfr]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hsub : ∫ y in gapA n..gapB n, ψ0 ((y - gapA n) / len n) = len n := by
      have h1 := intervalIntegral.integral_comp_sub_right (fun z => ψ0 (z / len n)) (gapA n)
        (a := gapA n) (b := gapB n)
      simp only [sub_self, y_f] at h1
      rw [h1]
      have hlne : len n ≠ 0 := (z_j n).ne'
      simp_rw [div_eq_mul_inv]
      have h2 := intervalIntegral.integral_comp_mul_right ψ0 (inv_ne_zero hlne) (a := 0) (b := len n)
      simp only [zero_mul, mul_inv_cancel₀ hlne, integral_ψ0, smul_eq_mul, inv_inv, mul_one] at h2
      exact h2
    rw [hsub]
    have hlne : len n ≠ 0 := (z_j n).ne'
    field_simp
  rw [hsplit1, hsplit2, hpart1, hpart2, hpart3]; ring
lemma q_2 : ∫ y in (0 : ℝ)..1, denjoyU y = 1 := by
  have htend : Tendsto (fun N : ℕ => ∫ y in (0 : ℝ)..1,
      (1 + ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), y_l n y)) atTop (𝓝 (∫ y in (0 : ℝ)..1, denjoyU y)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (3 : ℝ)) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun _ =>
        (continuous_const.add (continuous_finsetSum _ fun n _ => z_r n)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun y _ => ?_
      by_cases h : ∃ n : ℤ, fract y ∈ Ioo (gapA n) (gapB n)
      · obtain ⟨n, hn⟩ := h
        have hsum : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), y_l m y =
            if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then y_l n y else 0 := by
          by_cases hmem : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
          · rw [if_pos hmem, Finset.sum_eq_single n]
            · intro m _ hmn; exact z_7 (fun hm => Set.disjoint_left.mp (y_v hmn) hm hn)
            · intro hnot; exact absurd hmem hnot
          · rw [if_neg hmem]
            refine Finset.sum_eq_zero fun m hm => ?_
            have hmn : m ≠ n := fun heq => hmem (heq ▸ hm)
            exact z_7 (fun hmy => Set.disjoint_left.mp (y_v hmn) hmy hn)
        rw [hsum, Real.norm_eq_abs]
        split_ifs
        · unfold y_l
          have h1 := x_f n
          have h2 := ψ0_nonneg ((fract y - gapA n) / len n)
          have h3 := ψ0_le ((fract y - gapA n) / len n)
          have h4 : |y_l n y| ≤ 1 / 2 := by
            unfold y_l; rw [abs_mul, abs_of_nonneg h2]; nlinarith
          have htri := abs_add_le (1 : ℝ) ((len (n + 1) / len n - 1) * ψ0 ((fract y - gapA n) / len n))
          rw [abs_one] at htri
          unfold y_l at h4; linarith
        · norm_num
      · push Not at h
        have hsum0 : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), y_l m y = 0 :=
          Finset.sum_eq_zero fun m _ => z_7 (h m)
        rw [hsum0]; norm_num
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun y _ => ?_
      exact x_e.tendsto_at y
  have heval : ∀ N : ℕ, ∫ y in (0 : ℝ)..1, (1 + ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), y_l n y) =
      1 + (len ((N : ℤ) + 1) - len (-(N : ℤ))) := by
    intro N
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_finsetSum _ fun n _ => z_r n).intervalIntegrable 0 1)]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [intervalIntegral.integral_finsetSum fun n _ => (z_r n).intervalIntegrable 0 1]
    have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∫ y in (0 : ℝ)..1, y_l n y = len (n + 1) - len n := fun n _ =>
      x_9 zero_le_one (le_refl 1) (x_0 n).le
    rw [Finset.sum_congr rfl hterm]
    have htele : ∀ M : ℕ, ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (len (n + 1) - len n) =
        len ((M : ℤ) + 1) - len (-(M : ℤ)) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        have h1 : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
            insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
            Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        push_cast
        have hneg_add : -((M : ℤ) + 1) + 1 = -(M : ℤ) := by ring
        rw [hneg_add]; ring
    rw [htele N]
  have htend_one : Tendsto (fun N : ℕ => 1 + (len ((N : ℤ) + 1) - len (-(N : ℤ)))) atTop (𝓝 1) := by
    have hzero : Tendsto (fun N : ℕ => len ((N : ℤ) + 1) - len (-(N : ℤ))) atTop (𝓝 0) := by
      have hle : ∀ N : ℕ, |len ((N : ℤ) + 1) - len (-(N : ℤ))| ≤ 2 / ((N : ℝ) + 1) := by
        intro N
        rw [zb1]
        have h1 := z_j ((N : ℤ) + 1)
        have h2 := z_j (N : ℤ)
        have hb1 : len ((N : ℤ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          unfold len; push_cast
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (N : ℝ)])
        have hb2 : len (N : ℤ) ≤ 1 / ((N : ℝ) + 1) := by
          unfold len; push_cast
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (N : ℝ)])
        rw [abs_le]
        constructor
        · linarith [show (2 : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) by ring]
        · linarith [show (2 : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) by ring]
      refine squeeze_zero_norm hle ?_
      have h1 := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h1
    simpa using tendsto_const_nhds.add hzero
  simp_rw [heval] at htend
  exact tendsto_nhds_unique htend htend_one
lemma q_9 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∫ y in (0 : ℝ)..g0Minus t, denjoyU y = z_g (t + α) - z_g α := by
  have hb0 : 0 ≤ g0Minus t := q_3 ht0
  have hb1 : g0Minus t ≤ 1 := by
    have hfl : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht0, ht1⟩
    have hfr : fract t = t := Int.fract_eq_self.mpr ⟨ht0, ht1⟩
    have hle := x_z t
    simp only [z_g, w_6, hfl, hfr, Int.cast_zero, zero_add] at hle
    exact hle.trans (q_g ht1).le
  have htend : Tendsto (fun N : ℕ => ∫ y in (0 : ℝ)..g0Minus t,
      (1 + ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), y_l n y)) atTop
      (𝓝 (∫ y in (0 : ℝ)..g0Minus t, denjoyU y)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (3 : ℝ)) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun _ =>
        (continuous_const.add (continuous_finsetSum _ fun n _ => z_r n)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun y _ => ?_
      by_cases h : ∃ n : ℤ, fract y ∈ Ioo (gapA n) (gapB n)
      · obtain ⟨n, hn⟩ := h
        have hsum : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), y_l m y =
            if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then y_l n y else 0 := by
          by_cases hmem : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
          · rw [if_pos hmem, Finset.sum_eq_single n]
            · intro m _ hmn; exact z_7 (fun hm => Set.disjoint_left.mp (y_v hmn) hm hn)
            · intro hnot; exact absurd hmem hnot
          · rw [if_neg hmem]
            refine Finset.sum_eq_zero fun m hm => ?_
            have hmn : m ≠ n := fun heq => hmem (heq ▸ hm)
            exact z_7 (fun hmy => Set.disjoint_left.mp (y_v hmn) hmy hn)
        rw [hsum, Real.norm_eq_abs]
        split_ifs
        · have h1 := x_f n
          have h2 := ψ0_nonneg ((fract y - gapA n) / len n)
          have h3 := ψ0_le ((fract y - gapA n) / len n)
          have h4 : |y_l n y| ≤ 1 / 2 := by
            unfold y_l; rw [abs_mul, abs_of_nonneg h2]; nlinarith
          have htri := abs_add_le (1 : ℝ) (y_l n y)
          rw [abs_one] at htri; linarith
        · norm_num
      · push Not at h
        have hsum0 : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), y_l m y = 0 :=
          Finset.sum_eq_zero fun m _ => z_7 (h m)
        rw [hsum0]; norm_num
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun y _ => x_e.tendsto_at y
  have heval : ∀ N : ℕ, ∫ y in (0 : ℝ)..g0Minus t,
      (1 + ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), y_l n y) =
      g0Minus t + ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (if orbX n < t then len (n + 1) - len n else 0) := by
    intro N
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_finsetSum _ fun n _ => z_r n).intervalIntegrable 0 (g0Minus t))]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [intervalIntegral.integral_finsetSum fun n _ => (z_r n).intervalIntegrable 0 (g0Minus t)]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hfl_t : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht0, ht1⟩
    have hfr_t : fract t = t := Int.fract_eq_self.mpr ⟨ht0, ht1⟩
    have hg_eq : z_g t = g0Minus t := by simp [z_g, hfl_t, hfr_t]
    by_cases hlt : orbX n < t
    · rw [if_pos hlt]
      have hgb : gapB n ≤ g0Minus t := by
        rw [← hg_eq]
        have := y_6 hlt
        have h1L : 0 < 1 - totalLen := by linarith [x_5]
        unfold gapB; nlinarith
      exact x_9 hb0 hb1 hgb
    · rw [if_neg hlt]
      have hga : g0Minus t ≤ gapA n := by
        rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | hgt
        · rw [← hg_eq]; unfold gapA; rw [heq]
        · rw [← hg_eq]
          have h1 := x_z t
          have h2 := y_6 hgt
          have h1L : 0 < 1 - totalLen := by linarith [x_5]
          unfold gapA; nlinarith
      exact x_8 hb0 hb1 hga
  have hsum1 : Summable (fun n : ℤ => if orbX n < t then len (n + 1) else 0) := by
    refine Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> [exact (z_j _).le; exact le_refl 0])
      (fun n => by split_ifs <;> [exact le_refl _; exact (z_j _).le])
      (y_w.comp_injective (fun a b h => by omega))
  have hsum2 : Summable (fun n : ℤ => if orbX n < t then len n else 0) :=
    z_8 (fun n => orbX n < t)
  have hsum_diff : Summable (fun n : ℤ => if orbX n < t then len (n + 1) - len n else 0) := by
    have heq : (fun n : ℤ => if orbX n < t then len (n + 1) - len n else 0) =
        fun n => (if orbX n < t then len (n + 1) else 0) - (if orbX n < t then len n else 0) := by
      ext n; split_ifs <;> ring
    rw [heq]; exact hsum1.sub hsum2
  have htend_rhs : Tendsto (fun N : ℕ => g0Minus t + ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (if orbX n < t then len (n + 1) - len n else 0)) atTop
      (𝓝 (g0Minus t + ∑' n : ℤ, if orbX n < t then len (n + 1) - len n else 0)) := by
    refine tendsto_const_nhds.add ?_
    have hhas : Tendsto (fun F : Finset ℤ => ∑ n ∈ F, (if orbX n < t then len (n + 1) - len n else 0))
        atTop (𝓝 (∑' n : ℤ, if orbX n < t then len (n + 1) - len n else 0)) := hsum_diff.hasSum
    refine hhas.comp ?_
    rw [tendsto_atTop_atTop]
    intro F
    by_cases hne : F.Nonempty
    · refine ⟨(F.image Int.natAbs).max' (hne.image _), fun M hM n hn => ?_⟩
      simp only [Finset.mem_Icc]
      have hle : n.natAbs ≤ M := (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hn)).trans hM
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun M _ n hn => by simp [hne] at hn⟩
  simp_rw [heval] at htend
  have hint_eq := tendsto_nhds_unique htend htend_rhs
  rw [hint_eq]
  have hts_sub : (∑' n : ℤ, if orbX n < t then len (n + 1) - len n else 0) =
      (∑' n : ℤ, if orbX n < t then len (n + 1) else 0) -
      (∑' n : ℤ, if orbX n < t then len n else 0) := by
    rw [← Summable.tsum_sub hsum1 hsum2]
    congr 1; ext n; split_ifs <;> ring
  rw [hts_sub]
  have hreindex : (∑' n : ℤ, if orbX n < t then len (n + 1) else 0) =
      ∑' m : ℤ, if orbX (m - 1) < t then len m else 0 := by
    let e : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
    rw [← e.tsum_eq (fun m : ℤ => if orbX (m - 1) < t then len m else 0)]
    congr 1; ext n; simp [e]
  rw [hreindex]
  have hfr_α0 : 0 ≤ fract α := Int.fract_nonneg α
  have hfr_α1 : fract α < 1 := Int.fract_lt_one α
  have hstep : ∀ m : ℤ, orbX (m - 1) =
      if fract α ≤ orbX m then orbX m - fract α else orbX m - fract α + 1 := by
    intro m
    have heq : orbX m - fract α = ((m : ℝ) - 1) * α - ((⌊(m : ℝ) * α⌋ : ℝ) - (⌊α⌋ : ℝ)) := by
      simp only [orbX, fract]; ring
    split_ifs with hle
    · have hfl : ⌊((m - 1 : ℤ) : ℝ) * α⌋ = ⌊(m : ℝ) * α⌋ - ⌊α⌋ := by
        apply Int.floor_eq_iff.mpr
        push_cast
        constructor
        · linarith [y_z m]
        · linarith [y_z m, hfr_α0]
      simp only [orbX, fract, hfl]; push_cast; linarith
    · have hfl : ⌊((m - 1 : ℤ) : ℝ) * α⌋ = ⌊(m : ℝ) * α⌋ - ⌊α⌋ - 1 := by
        apply Int.floor_eq_iff.mpr
        push_cast
        constructor
        · linarith [y_y m, hfr_α1]
        · linarith [not_le.mp hle]
      simp only [orbX, fract, hfl]; push_cast; linarith
  by_cases hwrap : t + fract α < 1
  · have hfl_sum : ⌊t + α⌋ = ⌊α⌋ := by
      apply Int.floor_eq_iff.mpr
      have hαeq : α = (⌊α⌋ : ℝ) + fract α := by simp only [fract]; ring
      constructor <;> linarith
    have hfr_sum : fract (t + α) = t + fract α := by
      simp only [fract, hfl_sum]; ring
    have hcond : ∀ m : ℤ,
        (if orbX (m - 1) < t then len m else 0) =
        (if orbX m < t + fract α then len m else 0) -
        (if orbX m < fract α then len m else 0) := by
      intro m
      rw [hstep m]
      by_cases h1 : fract α ≤ orbX m
      · rw [if_pos h1, if_neg (not_lt.mpr h1), sub_zero]
        have : orbX m - fract α < t ↔ orbX m < t + fract α := by constructor <;> intro h <;> linarith
        simp [this]
      · have hlt1 : orbX m < fract α := not_le.mp h1
        have hlt2 : orbX m < t + fract α := by linarith
        have hnot : ¬ orbX m - fract α + 1 < t := by linarith [y_y m]
        simp [h1, hlt1, hlt2, hnot]
    have hts : (∑' m : ℤ, if orbX (m - 1) < t then len m else 0) =
        (∑' m : ℤ, if orbX m < t + fract α then len m else 0) -
        (∑' m : ℤ, if orbX m < fract α then len m else 0) := by
      rw [← Summable.tsum_sub (z_8 (fun m => orbX m < t + fract α))
        (z_8 (fun m => orbX m < fract α))]
      congr 1; ext m; exact hcond m
    rw [hts]
    unfold z_g g0Minus
    rw [hfl_sum, hfr_sum]; ring
  · have hge1 : 1 ≤ t + fract α := not_lt.mp hwrap
    have hfl_sum : ⌊t + α⌋ = ⌊α⌋ + 1 := by
      apply Int.floor_eq_iff.mpr
      have hαeq : α = (⌊α⌋ : ℝ) + fract α := by simp only [fract]; ring
      push_cast; constructor <;> linarith
    have hfr_sum : fract (t + α) = t + fract α - 1 := by
      simp only [fract, hfl_sum, Int.cast_add, Int.cast_one]; ring
    have hcond : ∀ m : ℤ,
        (if orbX (m - 1) < t then len m else 0) =
        len m - (if orbX m < fract α then len m else 0) +
        (if orbX m < t + fract α - 1 then len m else 0) := by
      intro m
      rw [hstep m]
      by_cases h1 : fract α ≤ orbX m
      · have hlt1 : orbX m - fract α < t := by linarith [y_z m]
        have hnot2 : ¬ orbX m < t + fract α - 1 := by linarith
        simp [h1, hlt1, not_lt.mpr h1, hnot2]
      · have hlt1 : orbX m < fract α := not_le.mp h1
        rw [if_neg h1, if_pos hlt1, sub_self, zero_add]
        have : orbX m - fract α + 1 < t ↔ orbX m < t + fract α - 1 := by
          constructor <;> intro h <;> linarith
        simp [this]
    have hts : (∑' m : ℤ, if orbX (m - 1) < t then len m else 0) =
        totalLen - (∑' m : ℤ, if orbX m < fract α then len m else 0) +
        (∑' m : ℤ, if orbX m < t + fract α - 1 then len m else 0) := by
      unfold totalLen
      rw [← Summable.tsum_sub y_w (z_8 (fun m => orbX m < fract α)),
          ← Summable.tsum_add (y_w.sub (z_8 (fun m => orbX m < fract α)))
            (z_8 (fun m => orbX m < t + fract α - 1))]
      congr 1; ext m; exact hcond m
    rw [hts]
    unfold z_g g0Minus
    rw [hfl_sum, hfr_sum, Int.cast_add, Int.cast_one]; ring
def denjoyF (y : ℝ) : ℝ := z_g α + ∫ s in (0 : ℝ)..y, denjoyU s
lemma x_t (y : ℝ) : HasDerivAt denjoyF (denjoyU y) y := by
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (y_3.intervalIntegrable (μ := volume) 0 y)
    (y_3.stronglyMeasurableAtFilter volume (𝓝 y))
    y_3.continuousAt
  exact h1.const_add (z_g α)
lemma m_a : ContDiff ℝ 1 denjoyF := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun y => (x_t y).differentiableAt,
    by
      have heq : deriv denjoyF = denjoyU := by ext y; exact (x_t y).deriv
      rw [heq]; exact y_3⟩
lemma y_q : StrictMono denjoyF := by
  refine strictMono_of_deriv_pos fun y => ?_
  rw [(x_t y).deriv]
  linarith [j_3 y]
lemma j_4 (y : ℝ) : denjoyF (y + 1) = denjoyF y + 1 := by
  unfold denjoyF
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (y_3.intervalIntegrable (μ := volume) 0 y)
    (y_3.intervalIntegrable (μ := volume) y (y + 1))
  rw [← hsplit]
  have hper : ∫ s in y..(y + 1), denjoyU s = ∫ s in (0 : ℝ)..1, denjoyU s := by
    have hp : Function.Periodic denjoyU 1 := m_w
    simpa using hp.intervalIntegral_add_eq y 0
  rw [hper, q_2]; ring
lemma v_0 (y : ℝ) (k : ℤ) : denjoyF (y + k) = denjoyF y + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show y + ((k : ℝ) + 1) = (y + k) + 1 by ring, j_4, ih]; ring
  | pred k ih =>
    push_cast at ih ⊢
    have h := j_4 (y + (-(k : ℝ) - 1))
    rw [show y + (-(k : ℝ) - 1) + 1 = y + -(k : ℝ) by ring] at h
    linarith
lemma w_a (t : ℝ) : denjoyF (z_g t) = z_g (t + α) := by
  have h1 : z_g t = g0Minus (fract t) + (⌊t⌋ : ℤ) := by unfold z_g; ring
  rw [h1, v_0]
  unfold denjoyF
  rw [q_9 (Int.fract_nonneg t) (Int.fract_lt_one t)]
  have h2 : t + α = (fract t + α) + (⌊t⌋ : ℤ) := by simp only [fract]; ring
  rw [h2, y_a]; ring
lemma q_h (t : ℝ) : denjoyF (w_6 t) = w_6 (t + α) := by
  by_cases h : ∃ n : ℤ, fract t = orbX n
  · obtain ⟨n, hn⟩ := h
    have hgap : w_6 t - z_g t = len n := by
      have h1 : t = orbX n + (⌊t⌋ : ℤ) := by simp only [fract] at hn; linarith
      rw [h1, w_5, y_a]
      linarith [x_3 n]
    have hgap_next : w_6 (t + α) - z_g (t + α) = len (n + 1) := by
      have h1 : fract (t + α) = orbX (n + 1) := by
        have ht_eq : t = (⌊t⌋ : ℝ) + orbX n := by simp only [fract] at hn; linarith
        have hfl_eq : ⌊t + α⌋ = ⌊t⌋ + ⌊((n : ℝ) * α)⌋ - ⌊((n : ℝ) * α)⌋ + ⌊orbX n + α⌋ := by
          have : t + α = (⌊t⌋ : ℝ) + (orbX n + α) := by linarith
          rw [this, add_comm (⌊t⌋ : ℝ), Int.floor_add_intCast]; ring
        have hfr1 : fract (t + α) = fract (orbX n + α) := by
          have : t + α = (orbX n + α) + (⌊t⌋ : ℤ) := by linarith
          rw [this, Int.fract_add_intCast]
        rw [hfr1]
        have hfr2 : orbX n + α = ((n + 1 : ℤ) : ℝ) * α + (-⌊(n : ℝ) * α⌋ : ℤ) := by
          simp only [orbX, fract]; push_cast; ring
        rw [hfr2, Int.fract_add_intCast]; rfl
      have h2 : t + α = orbX (n + 1) + (⌊t + α⌋ : ℤ) := by simp only [fract] at h1; linarith
      rw [h2, w_5, y_a]
      linarith [x_3 (n + 1)]
    have hint : denjoyF (w_6 t) - denjoyF (z_g t) = len (n + 1) := by
      have ht1 : t = orbX n + (⌊t⌋ : ℤ) := by simp only [fract] at hn; linarith
      have h1 : z_g t = gapA n + (⌊t⌋ : ℤ) := by
        conv_lhs => rw [ht1]
        rw [y_a]; rfl
      have h2 : w_6 t = gapB n + (⌊t⌋ : ℤ) := by
        conv_lhs => rw [ht1]
        rw [w_5]; rfl
      rw [h1, h2, v_0, v_0]
      unfold denjoyF
      have hsub : (z_g α + ∫ s in (0 : ℝ)..gapB n, denjoyU s) -
          (z_g α + ∫ s in (0 : ℝ)..gapA n, denjoyU s) =
          ∫ s in gapA n..gapB n, denjoyU s := by
        have := intervalIntegral.integral_add_adjacent_intervals
          (y_3.intervalIntegrable (μ := volume) 0 (gapA n))
          (y_3.intervalIntegrable (μ := volume) (gapA n) (gapB n))
        linarith
      rw [show (z_g α + ∫ s in (0 : ℝ)..gapB n, denjoyU s) + (⌊t⌋ : ℤ) -
          ((z_g α + ∫ s in (0 : ℝ)..gapA n, denjoyU s) + (⌊t⌋ : ℤ)) =
          (z_g α + ∫ s in (0 : ℝ)..gapB n, denjoyU s) -
          (z_g α + ∫ s in (0 : ℝ)..gapA n, denjoyU s) by ring, hsub]
      have hab : gapA n ≤ gapB n := by linarith [y_f n, z_j n]
      have hcongr : ∫ s in gapA n..gapB n, denjoyU s = ∫ s in gapA n..gapB n, (1 + y_l n s) := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
        rw [← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        have hfr : fract s = s := Int.fract_eq_self.mpr ⟨(x_l n).trans hs.1.le, hs.2.trans (x_0 n)⟩
        unfold denjoyU
        rw [(w_t s).1 n (by rw [hfr]; exact hs)]
      rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
        ((z_r n).intervalIntegrable (gapA n) (gapB n))]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, y_f]
      have hu_int : ∫ s in gapA n..gapB n, y_l n s = len (n + 1) - len n := by
        have hfull := x_9 (x_l n |>.trans hab) (x_0 n).le (le_refl (gapB n))
        have hpre := x_8 (x_l n) (hab.trans (x_0 n).le) (le_refl (gapA n))
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((z_r n).intervalIntegrable (μ := volume) 0 (gapA n))
          ((z_r n).intervalIntegrable (μ := volume) (gapA n) (gapB n))
        linarith
      linarith
    linarith [w_a t]
  · push Not at h
    have heq1 : w_6 t = z_g t := by
      unfold w_6 z_g j_q g0Minus
      congr 1; congr 1; congr 1; ext n
      have hne : orbX n ≠ fract t := Ne.symm (h n)
      have : orbX n ≤ fract t ↔ orbX n < fract t := le_iff_lt_or_eq.trans (by simp [hne])
      simp [this]
    have hnot2 : ∀ m : ℤ, fract (t + α) ≠ orbX m := by
      intro m hm
      apply h (m - 1)
      have h1 : ((m - 1 : ℤ) : ℝ) * α = (t + α) - α + ((⌊(m : ℝ) * α⌋ - ⌊t + α⌋ : ℤ) : ℝ) := by
        simp only [orbX, fract] at hm; push_cast; linarith
      have h2 : fract (((m - 1 : ℤ) : ℝ) * α) = fract t := by
        rw [h1, add_sub_cancel_right, Int.fract_add_intCast]
      exact h2.symm
    have heq2 : w_6 (t + α) = z_g (t + α) := by
      unfold w_6 z_g j_q g0Minus
      congr 1; congr 1; congr 1; ext n
      have hne : orbX n ≠ fract (t + α) := Ne.symm (hnot2 n)
      have : orbX n ≤ fract (t + α) ↔ orbX n < fract (t + α) := le_iff_lt_or_eq.trans (by simp [hne])
      simp [this]
    rw [heq1, heq2, w_a]
lemma zag (y : ℝ) : m_g (denjoyF y) = m_g y + α := by
  have ⟨h1, h2⟩ := k_x y
  refine x_h ?_ ?_
  · rw [← w_a]; exact y_q.monotone h1
  · rw [← q_h]; exact y_q.monotone h2
def y_s (y : ℝ) : Prop := ∀ n : ℤ, fract y ∉ Ioo (gapA n) (gapB n)
lemma z_m (y : ℝ) :
    y_s y ↔ ¬ ∃ n : ℤ, fract y ∈ Ioo (gapA n) (gapB n) := by
  unfold y_s; push Not; rfl
lemma zbd (y : ℝ) (k : ℤ) : y_s (y + k) ↔ y_s y := by
  simp [y_s, Int.fract_add_intCast]
lemma k_n (y : ℝ) : y_s (denjoyF y) ↔ y_s y := by
  have hmem_iff : ∀ z : ℝ, (∃ n : ℤ, fract z ∈ Ioo (gapA n) (gapB n)) ↔
      ∃ n k : ℤ, z ∈ Ioo (z_g (orbX n + k)) (w_6 (orbX n + k)) := by
    intro z
    constructor
    · rintro ⟨n, h1, h2⟩
      refine ⟨n, ⌊z⌋, ?_, ?_⟩
      · rw [y_a]; change gapA n + (⌊z⌋ : ℝ) < z; simp only [fract] at h1; linarith
      · rw [w_5]; change z < gapB n + (⌊z⌋ : ℝ); simp only [fract] at h2; linarith
    · rintro ⟨n, k, h1, h2⟩
      rw [y_a] at h1; rw [w_5] at h2
      have hfl : ⌊z⌋ = k := Int.floor_eq_iff.mpr
        ⟨by change gapA n + (k : ℝ) < z at h1; linarith [x_l n],
         by change z < gapB n + (k : ℝ) at h2; linarith [x_0 n]⟩
      refine ⟨n, ?_, ?_⟩
      · simp only [fract, hfl]; change gapA n + (k : ℝ) < z at h1; linarith
      · simp only [fract, hfl]; change z < gapB n + (k : ℝ) at h2; linarith
  rw [z_m, z_m, hmem_iff, hmem_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨n, k, h1, h2⟩
    have hshift : ∃ k' : ℤ, orbX n + (k : ℝ) = (orbX (n - 1) + (k' : ℝ)) + α := by
      refine ⟨k + ⌊((n - 1 : ℤ) : ℝ) * α⌋ - ⌊(n : ℝ) * α⌋, ?_⟩
      simp only [orbX, fract]; push_cast; ring
    obtain ⟨k', hk'⟩ := hshift
    rw [hk', ← w_a] at h1
    rw [hk', ← q_h] at h2
    exact ⟨n - 1, k', y_q.lt_iff_lt.mp h1, y_q.lt_iff_lt.mp h2⟩
  · rintro ⟨n, k, h1, h2⟩
    have hshift : ∃ k' : ℤ, (orbX n + (k : ℝ)) + α = orbX (n + 1) + (k' : ℝ) := by
      refine ⟨k + ⌊((n + 1 : ℤ) : ℝ) * α⌋ - ⌊(n : ℝ) * α⌋, ?_⟩
      simp only [orbX, fract]; push_cast; ring
    obtain ⟨k', hk'⟩ := hshift
    refine ⟨n + 1, k', ?_, ?_⟩
    · rw [← hk', ← w_a]; exact y_q h1
    · rw [← hk', ← q_h]; exact y_q h2
lemma m_8 : ∃ y : ℝ, y_s y := by
  refine ⟨z_g (1 / 2), fun n hn => ?_⟩
  have hfl : ⌊z_g (1 / 2)⌋ = 0 := by
    apply Int.floor_eq_zero_iff.mpr
    have h1 : 0 ≤ z_g (1 / 2) := by
      have : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num
      have h2 : fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr (by norm_num)
      simp only [z_g, this, h2, Int.cast_zero, zero_add]
      exact q_3 (by norm_num)
    have h2 : z_g (1 / 2) < 1 := by
      have hle := x_z (1 / 2)
      have : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num
      have hf : fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr (by norm_num)
      simp only [w_6, this, hf, Int.cast_zero, zero_add] at hle
      exact hle.trans_lt (q_g (by norm_num))
    exact ⟨h1, h2⟩
  have hfr : fract (z_g (1 / 2)) = z_g (1 / 2) := by
    simp only [fract, hfl, Int.cast_zero, sub_zero]
  rw [hfr] at hn
  have h1 : m_g (z_g (1 / 2)) = 1 / 2 := x_h (le_refl _) (x_z _)
  have h2 : m_g (z_g (1 / 2)) = orbX n := x_h hn.1.le hn.2.le
  exact zau n (h2.symm.trans h1)
def k_r (n : ℤ) (y : ℝ) : ℝ :=
  if fract y ∈ Ioo (gapA n) (gapB n) then
    (len n) ^ 4 * (Real.sin (Real.pi * (fract y - gapA n) / len n)) ^ 2
  else 0
def v_p (n : ℤ) (y : ℝ) : ℝ :=
  if fract y ∈ Ioo (gapA n) (gapB n) then
    Real.pi * (len n) ^ 3 * Real.sin (2 * Real.pi * (fract y - gapA n) / len n)
  else 0
def dC0 (y : ℝ) : ℝ := ∑' n : ℤ, k_r n y
def dC0Deriv (y : ℝ) : ℝ := ∑' n : ℤ, v_p n y
lemma zb7 (y : ℝ) : dC0 (y + 1) = dC0 y := by
  simp [dC0, k_r, Int.fract_add_one]
lemma v_1 {n : ℤ} {y : ℝ} (hy : fract y ∈ Ioo (gapA n) (gapB n)) :
    dC0 y = (len n) ^ 4 * (Real.sin (Real.pi * (fract y - gapA n) / len n)) ^ 2 := by
  unfold dC0
  rw [tsum_eq_single n]
  · simp [k_r, hy]
  · intro m hmn
    have hnot : fract y ∉ Ioo (gapA m) (gapB m) :=
      fun hm => Set.disjoint_left.mp (y_v hmn) hm hy
    simp [k_r, hnot]
lemma y_9 {y : ℝ} (hy : y_s y) : dC0 y = 0 := by
  unfold dC0
  have h0 : (fun n : ℤ => k_r n y) = fun _ => (0 : ℝ) := by
    ext n; simp [k_r, hy n]
  rw [h0, tsum_zero]
lemma v_2 {n : ℤ} {y : ℝ} (hy : fract y ∈ Ioo (gapA n) (gapB n)) :
    dC0Deriv y = Real.pi * (len n) ^ 3 * Real.sin (2 * Real.pi * (fract y - gapA n) / len n) := by
  unfold dC0Deriv
  rw [tsum_eq_single n]
  · simp [v_p, hy]
  · intro m hmn
    have hnot : fract y ∉ Ioo (gapA m) (gapB m) :=
      fun hm => Set.disjoint_left.mp (y_v hmn) hm hy
    simp [v_p, hnot]
lemma y_r {y : ℝ} (hy : y_s y) : dC0Deriv y = 0 := by
  unfold dC0Deriv
  have h0 : (fun n : ℤ => v_p n y) = fun _ => (0 : ℝ) := by
    ext n; simp [v_p, hy n]
  rw [h0, tsum_zero]
lemma zbf (y : ℝ) : 0 ≤ dC0 y := by
  by_cases h : ∃ n : ℤ, fract y ∈ Ioo (gapA n) (gapB n)
  · obtain ⟨n, hn⟩ := h; rw [v_1 hn]; positivity
  · rw [y_9 ((z_m y).mpr h)]
lemma zbg (y : ℝ) : dC0 y ≤ 1 := by
  by_cases h : ∃ n : ℤ, fract y ∈ Ioo (gapA n) (gapB n)
  · obtain ⟨n, hn⟩ := h
    rw [v_1 hn]
    have h1 : len n ≤ 1 := (zae n).trans (by norm_num)
    have h2 : (len n) ^ 4 ≤ 1 := by
      have hsq : (len n) ^ 2 ≤ 1 := by nlinarith [z_j n]
      nlinarith [sq_nonneg (len n)]
    have h3 : (Real.sin (Real.pi * (fract y - gapA n) / len n)) ^ 2 ≤ 1 :=
      Real.sin_sq_le_one _
    nlinarith [sq_nonneg (Real.sin (Real.pi * (fract y - gapA n) / len n))]
  · rw [y_9 ((z_m y).mpr h)]; norm_num
lemma u_k (y : ℝ) : dC0 y = 0 ↔ y_s y := by
  constructor
  · intro h0 n hn
    rw [v_1 hn] at h0
    have hl4 : (len n) ^ 4 ≠ 0 := pow_ne_zero 4 (z_j n).ne'
    have hsin : Real.sin (Real.pi * (fract y - gapA n) / len n) = 0 := by
      have := mul_eq_zero.mp h0
      rcases this with h | h
      · exact absurd h hl4
      · exact sq_eq_zero_iff.mp h
    have harg1 : 0 < Real.pi * (fract y - gapA n) / len n := by
      have : 0 < fract y - gapA n := by linarith [hn.1]
      have := Real.pi_pos; have := z_j n; positivity
    have harg2 : Real.pi * (fract y - gapA n) / len n < Real.pi := by
      have hlt : fract y - gapA n < len n := by linarith [hn.2, y_f n]
      rw [div_lt_iff₀ (z_j n)]
      exact mul_lt_mul_of_pos_left hlt Real.pi_pos
    exact (Real.sin_pos_of_pos_of_lt_pi harg1 harg2).ne' hsin
  · exact y_9
lemma m_t {y z : ℝ} {n : ℤ} (hy : y_s y)
    (hz : fract z ∈ Ioo (gapA n) (gapB n)) :
    min (fract z - gapA n) (gapB n - fract z) ≤ |z - y| := by
  have hz1 : gapA n + (⌊z⌋ : ℝ) < z := by simp only [fract] at hz; linarith [hz.1]
  have hz2 : z < gapB n + (⌊z⌋ : ℝ) := by simp only [fract] at hz; linarith [hz.2]
  have hy_not : y ∉ Ioo (gapA n + (⌊z⌋ : ℝ)) (gapB n + (⌊z⌋ : ℝ)) := by
    rintro ⟨h1, h2⟩
    have hfl : ⌊y⌋ = ⌊z⌋ := Int.floor_eq_iff.mpr
      ⟨by linarith [x_l n], by linarith [x_0 n]⟩
    apply hy n
    exact ⟨by simp only [fract, hfl]; linarith, by simp only [fract, hfl]; linarith⟩
  have hdisj : y ≤ gapA n + (⌊z⌋ : ℝ) ∨ gapB n + (⌊z⌋ : ℝ) ≤ y := by
    by_contra h
    push Not at h
    exact hy_not h
  rcases hdisj with hle | hge
  · refine (min_le_left _ _).trans ?_
    have : fract z - gapA n = z - (gapA n + (⌊z⌋ : ℝ)) := by simp only [fract]; ring
    rw [this, abs_of_nonneg (by linarith)]
    linarith
  · refine (min_le_right _ _).trans ?_
    have : gapB n - fract z = (gapB n + (⌊z⌋ : ℝ)) - z := by simp only [fract]; ring
    rw [this, abs_of_neg (by linarith)]
    linarith
lemma zb6 {y z : ℝ} (hy : y_s y) :
    |dC0 z| ≤ Real.pi ^ 2 * |z - y| ^ 2 := by
  by_cases h : ∃ n : ℤ, fract z ∈ Ioo (gapA n) (gapB n)
  · obtain ⟨n, hn⟩ := h
    rw [v_1 hn, abs_of_nonneg (by positivity)]
    set t := (fract z - gapA n) / len n
    have ht0 : 0 < t := div_pos (by linarith [hn.1]) (z_j n)
    have ht1 : t < 1 := (div_lt_one (z_j n)).mpr (by linarith [hn.2, y_f n])
    have hsin_le : |Real.sin (Real.pi * t)| ≤ Real.pi * min t (1 - t) := by
      rcases le_or_gt t (1 - t) with hle | hgt
      · rw [min_eq_left hle]
        calc |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
          _ = Real.pi * t := abs_of_nonneg (by positivity)
      · rw [min_eq_right hgt.le]
        have hsym : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
          rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
        rw [hsym]
        calc |Real.sin (Real.pi * (1 - t))| ≤ |Real.pi * (1 - t)| := Real.abs_sin_le_abs
          _ = Real.pi * (1 - t) := abs_of_nonneg (mul_nonneg Real.pi_pos.le (by linarith))
    have hmin_eq : len n * min t (1 - t) = min (fract z - gapA n) (gapB n - fract z) := by
      rw [mul_min_of_nonneg _ _ (z_j n).le]
      have h1 : len n * t = fract z - gapA n := mul_div_cancel₀ _ (z_j n).ne'
      have h2 : len n * (1 - t) = gapB n - fract z := by
        have := y_f n; linarith [mul_sub (len n) 1 t, mul_one (len n)]
      rw [h1, h2]
    have hdist := m_t hy hn
    have hsq : (Real.sin (Real.pi * t)) ^ 2 ≤ (Real.pi * min t (1 - t)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    have hlen1 : (len n) ^ 2 ≤ 1 := by
      have := (zae n).trans (by norm_num : (1 / 400 : ℝ) ≤ 1)
      nlinarith [z_j n]
    have harg_eq : Real.pi * (fract z - gapA n) / len n = Real.pi * t := by
      simp [t, mul_div_assoc]
    rw [harg_eq]
    calc (len n) ^ 4 * (Real.sin (Real.pi * t)) ^ 2
      _ ≤ (len n) ^ 4 * (Real.pi * min t (1 - t)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (len n) ^ 2 * Real.pi ^ 2 * (len n * min t (1 - t)) ^ 2 := by ring
      _ = (len n) ^ 2 * Real.pi ^ 2 * (min (fract z - gapA n) (gapB n - fract z)) ^ 2 := by
        rw [hmin_eq]
      _ ≤ 1 * Real.pi ^ 2 * |z - y| ^ 2 := by
        have hmin0 : 0 ≤ min (fract z - gapA n) (gapB n - fract z) :=
          le_min (by linarith [hn.1]) (by linarith [hn.2])
        have hmsq : (min (fract z - gapA n) (gapB n - fract z)) ^ 2 ≤ |z - y| ^ 2 :=
          pow_le_pow_left₀ hmin0 hdist 2
        gcongr
      _ = Real.pi ^ 2 * |z - y| ^ 2 := by ring
  · rw [y_9 ((z_m z).mpr h), abs_zero]; positivity
lemma m_x {y z : ℝ} (hy : y_s y) :
    |dC0Deriv z| ≤ 2 * Real.pi ^ 2 * |z - y| := by
  by_cases h : ∃ n : ℤ, fract z ∈ Ioo (gapA n) (gapB n)
  · obtain ⟨n, hn⟩ := h
    rw [v_2 hn]
    set t := (fract z - gapA n) / len n
    have ht0 : 0 < t := div_pos (by linarith [hn.1]) (z_j n)
    have ht1 : t < 1 := (div_lt_one (z_j n)).mpr (by linarith [hn.2, y_f n])
    have hsin_le : |Real.sin (2 * Real.pi * t)| ≤ 2 * Real.pi * min t (1 - t) := by
      rcases le_or_gt t (1 - t) with hle | hgt
      · rw [min_eq_left hle]
        calc |Real.sin (2 * Real.pi * t)| ≤ |2 * Real.pi * t| := Real.abs_sin_le_abs
          _ = 2 * Real.pi * t := abs_of_nonneg (by positivity)
      · rw [min_eq_right hgt.le]
        have hsym : |Real.sin (2 * Real.pi * t)| = |Real.sin (2 * Real.pi * (1 - t))| := by
          have : 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t := by ring
          rw [this, Real.sin_two_pi_sub, abs_neg]
        rw [hsym]
        calc |Real.sin (2 * Real.pi * (1 - t))| ≤ |2 * Real.pi * (1 - t)| := Real.abs_sin_le_abs
          _ = 2 * Real.pi * (1 - t) := abs_of_nonneg (mul_nonneg (by positivity) (by linarith))
    have hmin_eq : len n * min t (1 - t) = min (fract z - gapA n) (gapB n - fract z) := by
      rw [mul_min_of_nonneg _ _ (z_j n).le]
      have h1 : len n * t = fract z - gapA n := mul_div_cancel₀ _ (z_j n).ne'
      have h2 : len n * (1 - t) = gapB n - fract z := by
        have := y_f n; linarith [mul_sub (len n) 1 t, mul_one (len n)]
      rw [h1, h2]
    have hdist := m_t hy hn
    have hlen2 : (len n) ^ 2 ≤ 1 := by
      have := (zae n).trans (by norm_num : (1 / 400 : ℝ) ≤ 1)
      nlinarith [z_j n]
    have harg_eq : 2 * Real.pi * (fract z - gapA n) / len n = 2 * Real.pi * t := by
      simp [t, mul_div_assoc]
    rw [harg_eq, abs_mul, abs_of_pos (mul_pos Real.pi_pos (pow_pos (z_j n) 3))]
    calc Real.pi * (len n) ^ 3 * |Real.sin (2 * Real.pi * t)|
      _ ≤ Real.pi * (len n) ^ 3 * (2 * Real.pi * min t (1 - t)) :=
        mul_le_mul_of_nonneg_left hsin_le (mul_pos Real.pi_pos (pow_pos (z_j n) 3)).le
      _ = (len n) ^ 2 * (2 * Real.pi ^ 2) * (len n * min t (1 - t)) := by ring
      _ = (len n) ^ 2 * (2 * Real.pi ^ 2) * min (fract z - gapA n) (gapB n - fract z) := by
        rw [hmin_eq]
      _ ≤ 1 * (2 * Real.pi ^ 2) * |z - y| := by
        have hmin0 : 0 ≤ min (fract z - gapA n) (gapB n - fract z) :=
          le_min (by linarith [hn.1]) (by linarith [hn.2])
        gcongr
      _ = 2 * Real.pi ^ 2 * |z - y| := by ring
  · rw [y_r ((z_m z).mpr h), abs_zero]; positivity
lemma j_s (y : ℝ) : HasDerivAt dC0 (dC0Deriv y) y := by
  by_cases h : ∃ n : ℤ, fract y ∈ Ioo (gapA n) (gapB n)
  · obtain ⟨n, hn⟩ := h
    let k := ⌊y⌋
    have hy_mem : y ∈ Ioo (gapA n + (k : ℝ)) (gapB n + (k : ℝ)) := by
      simp only [fract] at hn; exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
    let g : ℝ → ℝ := fun z =>
      (len n) ^ 4 * (Real.sin (Real.pi * (z - (k : ℝ) - gapA n) / len n)) ^ 2
    have hev : dC0 =ᶠ[𝓝 y] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hy_mem] with z hz
      have hfl : ⌊z⌋ = k := Int.floor_eq_iff.mpr
        ⟨by linarith [hz.1, x_l n], by linarith [hz.2, x_0 n]⟩
      have hfr : fract z = z - (k : ℝ) := by simp only [fract, hfl]
      have hz_gap : fract z ∈ Ioo (gapA n) (gapB n) := by
        rw [hfr]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [v_1 hz_gap, hfr]
    have hg_deriv : HasDerivAt g (dC0Deriv y) y := by
      have hl : HasDerivAt (fun z : ℝ => Real.pi * (z - (k : ℝ) - gapA n) / len n) (Real.pi / len n) y := by
        have h1 : HasDerivAt (fun z : ℝ => z - (k : ℝ) - gapA n) 1 y :=
          ((hasDerivAt_id y).sub_const _).sub_const _
        simpa using (h1.const_mul Real.pi).div_const (len n)
      have h2 := ((Real.hasDerivAt_sin _).comp y hl).pow 2 |>.const_mul ((len n) ^ 4)
      have hdeq : (len n) ^ 4 * ((2 : ℕ) * Real.sin (Real.pi * (y - (k : ℝ) - gapA n) / len n) ^ (2 - 1) *
          (Real.cos (Real.pi * (y - (k : ℝ) - gapA n) / len n) * (Real.pi / len n))) = dC0Deriv y := by
        rw [v_2 hn]
        have hfr_y : fract y = y - (k : ℝ) := rfl
        rw [hfr_y]
        have hsin2 : Real.sin (2 * Real.pi * (y - (k : ℝ) - gapA n) / len n) =
            2 * Real.sin (Real.pi * (y - (k : ℝ) - gapA n) / len n) *
            Real.cos (Real.pi * (y - (k : ℝ) - gapA n) / len n) := by
          rw [show 2 * Real.pi * (y - (k : ℝ) - gapA n) / len n =
            2 * (Real.pi * (y - (k : ℝ) - gapA n) / len n) by ring, Real.sin_two_mul]
        rw [hsin2]
        have hlne : len n ≠ 0 := (z_j n).ne'
        norm_num
        field_simp
      have h2' : HasDerivAt g (dC0Deriv y) y := by
        rw [← hdeq]
        simpa [g, Function.comp_def] using h2
      exact h2'
    exact hg_deriv.congr_of_eventuallyEq hev
  · have hy : y_s y := (z_m y).mpr h
    rw [y_r hy, hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds y (show 0 < c / (Real.pi ^ 2) by positivity)] with z hz
    rw [Metric.mem_ball, Real.dist_eq] at hz
    rw [y_9 hy, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    have hq := zb6 (z := z) hy
    have hlt : Real.pi ^ 2 * |z - y| ≤ c := by
      have := (lt_div_iff₀ (show 0 < Real.pi ^ 2 by positivity)).mp hz
      linarith
    nlinarith [abs_nonneg (z - y)]
lemma k_0 : Continuous dC0Deriv := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases h : ∃ n : ℤ, fract y ∈ Ioo (gapA n) (gapB n)
  · obtain ⟨n, hn⟩ := h
    let k := ⌊y⌋
    have hy_mem : y ∈ Ioo (gapA n + (k : ℝ)) (gapB n + (k : ℝ)) := by
      simp only [fract] at hn; exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
    let g : ℝ → ℝ := fun z =>
      Real.pi * (len n) ^ 3 * Real.sin (2 * Real.pi * (z - (k : ℝ) - gapA n) / len n)
    have hev : dC0Deriv =ᶠ[𝓝 y] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hy_mem] with z hz
      have hfl : ⌊z⌋ = k := Int.floor_eq_iff.mpr
        ⟨by linarith [hz.1, x_l n], by linarith [hz.2, x_0 n]⟩
      have hfr : fract z = z - (k : ℝ) := by simp only [fract, hfl]
      have hz_gap : fract z ∈ Ioo (gapA n) (gapB n) := by
        rw [hfr]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [v_2 hz_gap, hfr]
    exact ContinuousAt.congr (by fun_prop : ContinuousAt g y) hev.symm
  · have hy : y_s y := (z_m y).mpr h
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (2 * Real.pi ^ 2), by positivity, fun z hz => ?_⟩
    rw [y_r hy, Real.dist_eq, sub_zero]
    rw [Real.dist_eq] at hz
    have hl := m_x (z := z) hy
    have h2 : 2 * Real.pi ^ 2 * |z - y| < ε := (lt_div_iff₀' (by positivity)).mp hz
    linarith
lemma zay : ContDiff ℝ 1 dC0 := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun y => (j_s y).differentiableAt,
    by
      have heq : deriv dC0 = dC0Deriv := by ext y; exact (j_s y).deriv
      rw [heq]; exact k_0⟩
def u_6 : ℝ := 1 / 10000000
lemma v_l : 0 < u_6 := by unfold u_6; norm_num
lemma zbt : u_6 < 1 / 1000 := by unfold u_6; norm_num
def sigmaDeriv (y : ℝ) : ℝ :=
  u_6 / 2 + (1 - u_6 / 2) * (1 / len 0) * ψ0 (fract y / len 0)
lemma k_5 (y : ℝ) : sigmaDeriv (y + 1) = sigmaDeriv y := by
  simp [sigmaDeriv, Int.fract_add_one]
lemma w_v (y : ℝ) : u_6 / 2 ≤ sigmaDeriv y := by
  unfold sigmaDeriv
  have h1 : 0 ≤ (1 - u_6 / 2) * (1 / len 0) * ψ0 (fract y / len 0) :=
    mul_nonneg (mul_nonneg (by unfold u_6; norm_num) (one_div_pos.mpr (z_j 0)).le) (ψ0_nonneg _)
  linarith
lemma z_s : Continuous sigmaDeriv := by
  have hne : len (0 + 1) / len 0 - 1 ≠ 0 := by
    rw [v_g]; norm_num
  have heq : sigmaDeriv = fun y => u_6 / 2 +
      (1 - u_6 / 2) * (1 / len 0) / (len (0 + 1) / len 0 - 1) * y_l 0 y := by
    ext y
    simp only [sigmaDeriv, y_l, k_b, sub_zero]
    field_simp
  rw [heq]
  exact continuous_const.add (continuous_const.mul (z_r 0))
def sigma (y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, sigmaDeriv s
lemma x_2 (y : ℝ) : HasDerivAt sigma (sigmaDeriv y) y := by
  exact intervalIntegral.integral_hasDerivAt_right
    (z_s.intervalIntegrable 0 y)
    (z_s.stronglyMeasurableAtFilter volume (𝓝 y))
    z_s.continuousAt
lemma w_8 : ContDiff ℝ 1 sigma := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun y => (x_2 y).differentiableAt,
    by
      have heq : deriv sigma = sigmaDeriv := by ext y; exact (x_2 y).deriv
      rw [heq]; exact z_s⟩
lemma x_n : StrictMono sigma := by
  refine strictMono_of_deriv_pos fun y => ?_
  rw [(x_2 y).deriv]
  linarith [w_v y, v_l]
lemma k_i : sigma 0 = 0 := by simp [sigma]
lemma zab : sigma (len 0) = u_6 / 2 * len 0 + (1 - u_6 / 2) := by
  unfold sigma
  have h1 : ∫ s in (0 : ℝ)..len 0, sigmaDeriv s =
      ∫ s in (0 : ℝ)..len 0, (u_6 / 2 + (1 - u_6 / 2) * (1 / len 0) * ψ0 (s / len 0)) := by
    rw [intervalIntegral.integral_of_le (z_j 0).le, intervalIntegral.integral_of_le (z_j 0).le]
    rw [← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hfr : fract s = s := Int.fract_eq_self.mpr ⟨hs.1.le, hs.2.trans (by linarith [zae 0])⟩
    simp [sigmaDeriv, hfr]
  have hint2 : IntervalIntegrable (fun s : ℝ => (1 - u_6 / 2) * (1 / len 0) * ψ0 (s / len 0))
      volume 0 (len 0) :=
    (continuous_const.mul (ψ0_continuous.comp (continuous_id.div_const (len 0)))).intervalIntegrable 0 (len 0)
  rw [h1, intervalIntegral.integral_add intervalIntegrable_const hint2]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
  have hlne : len 0 ≠ 0 := (z_j 0).ne'
  simp_rw [div_eq_mul_inv]
  have hsub := intervalIntegral.integral_comp_mul_right ψ0 (inv_ne_zero hlne) (a := 0) (b := len 0)
  simp only [zero_mul, mul_inv_cancel₀ hlne, integral_ψ0, smul_eq_mul, inv_inv, mul_one] at hsub
  rw [hsub]
  field_simp
lemma zbk : sigma 1 = 1 := by
  have hl1 : len 0 ≤ 1 := (zae 0).trans (by norm_num)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (z_s.intervalIntegrable (μ := volume) 0 (len 0))
    (z_s.intervalIntegrable (μ := volume) (len 0) 1)
  unfold sigma
  rw [← hsplit]
  have h2 : ∫ s in len 0..1, sigmaDeriv s = u_6 / 2 * (1 - len 0) := by
    have hcongr : ∫ s in len 0..1, sigmaDeriv s = ∫ _ in len 0..1, (u_6 / 2) := by
      rw [intervalIntegral.integral_of_le hl1, intervalIntegral.integral_of_le hl1]
      rw [← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hfr : fract s = s := Int.fract_eq_self.mpr ⟨(z_j 0).le.trans hs.1.le, hs.2⟩
      have hge1 : ¬ (s / len 0 < 1) := not_lt.mpr ((one_le_div (z_j 0)).mpr hs.1.le)
      simp [sigmaDeriv, hfr, ψ0, hge1]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  change sigma (len 0) + ∫ s in len 0..1, sigmaDeriv s = 1
  rw [zab, h2]; ring
lemma k_4 (y : ℝ) : sigma (y + 1) = sigma y + 1 := by
  unfold sigma
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (z_s.intervalIntegrable (μ := volume) 0 y)
    (z_s.intervalIntegrable (μ := volume) y (y + 1))
  rw [← hsplit]
  have hper : ∫ s in y..(y + 1), sigmaDeriv s = ∫ s in (0 : ℝ)..1, sigmaDeriv s := by
    have hp : Function.Periodic sigmaDeriv 1 := k_5
    simpa using hp.intervalIntegral_add_eq y 0
  rw [hper]
  change (∫ s in (0 : ℝ)..y, sigmaDeriv s) + sigma 1 = _
  rw [zbk]
lemma u_7 (y : ℝ) (k : ℤ) : sigma (y + k) = sigma y + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show y + ((k : ℝ) + 1) = (y + k) + 1 by ring, k_4, ih]; ring
  | pred k ih =>
    push_cast at ih ⊢
    have h := k_4 (y + (-(k : ℝ) - 1))
    rw [show y + (-(k : ℝ) - 1) + 1 = y + -(k : ℝ) by ring] at h
    linarith
lemma m_1 : Function.Surjective sigma := by
  intro z
  have hle : sigma ((⌊z⌋ - 1 : ℤ) : ℝ) ≤ z := by
    have h := u_7 0 (⌊z⌋ - 1)
    rw [zero_add, k_i, zero_add] at h
    rw [h]; push_cast; linarith [Int.floor_le z]
  have hge : z ≤ sigma ((⌈z⌉ + 1 : ℤ) : ℝ) := by
    have h := u_7 0 (⌈z⌉ + 1)
    rw [zero_add, k_i, zero_add] at h
    rw [h]; push_cast; linarith [Int.le_ceil z]
  have hord : ((⌊z⌋ - 1 : ℤ) : ℝ) ≤ ((⌈z⌉ + 1 : ℤ) : ℝ) := by
    push_cast; linarith [Int.floor_le z, Int.le_ceil z]
  have ⟨y, _, hy⟩ := intermediate_value_Icc hord w_8.continuous.continuousOn ⟨hle, hge⟩
  exact ⟨y, hy⟩
def k_j : ℝ ≃ ℝ :=
  Equiv.ofBijective sigma ⟨x_n.injective, m_1⟩
def sigmaInv (z : ℝ) : ℝ := k_j.symm z
lemma x_7 (z : ℝ) : sigma (sigmaInv z) = z := k_j.apply_symm_apply z
lemma u_v (y : ℝ) : sigmaInv (sigma y) = y := k_j.symm_apply_apply y
lemma v_q (z : ℝ) (k : ℤ) : sigmaInv (z + k) = sigmaInv z + k := by
  apply x_n.injective
  rw [x_7, u_7, x_7]
lemma v_c : ContDiff ℝ 1 sigmaInv := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let y := sigmaInv z
  have hyz : sigma y = z := x_7 z
  have hpos : sigmaDeriv y ≠ 0 := by linarith [w_v y, v_l]
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (sigmaDeriv y) hpos)
  have hf' : HasFDerivAt sigma (L : ℝ →L[ℝ] ℝ) y := by
    have hd := (x_2 y).hasFDerivAt
    have heq : (L : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (sigmaDeriv y) := by
      ext; simp [L]
    rwa [heq]
  have hloc := (w_8.contDiffAt (x := y)).to_localInverse hf' one_ne_zero
  have hev : sigmaInv =ᶠ[𝓝 z] (w_8.contDiffAt (x := y)).localInverse hf' one_ne_zero := by
    let ph := (w_8.contDiffAt (x := y)).toOpenPartialHomeomorph sigma hf' one_ne_zero
    have hz_mem : z ∈ ph.target := by
      rw [← hyz]; exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target _ _ _
    filter_upwards [ph.open_target.mem_nhds hz_mem] with w hw
    apply x_n.injective
    rw [x_7]
    exact (ph.right_inv hw).symm
  rw [hyz] at hloc
  exact hloc.congr_of_eventuallyEq hev
def q_a (z : ℝ) : ℝ := sigma (denjoyF (sigmaInv z))
def m_r (z : ℝ) : ℝ := m_g (sigmaInv z)
def dC (z : ℝ) : ℝ := dC0 (sigmaInv z)
lemma m_u : ContDiff ℝ 1 q_a :=
  w_8.comp (m_a.comp v_c)
lemma za9 (z : ℝ) (k : ℤ) : q_a (z + k) = q_a z + k := by
  simp [q_a, v_q, v_0, u_7]
lemma za8 (z : ℝ) : q_a (z + 1) = q_a z + 1 := by
  simpa using za9 z 1
lemma m_7 (z : ℝ) : 0 < deriv q_a z := by
  have h1 := x_2 (denjoyF (sigmaInv z))
  have h2 := x_t (sigmaInv z)
  have h3_inv : HasDerivAt sigmaInv (1 / sigmaDeriv (sigmaInv z)) z := by
    have hsd : HasDerivAt sigma (sigmaDeriv (sigmaInv z)) (sigmaInv z) := x_2 _
    have hpos : sigmaDeriv (sigmaInv z) ≠ 0 := by linarith [w_v (sigmaInv z), v_l]
    have h4 := (v_c.differentiable one_ne_zero z).hasDerivAt
    have hcomp := hsd.comp z h4
    have hid : sigma ∘ sigmaInv = id := funext x_7
    rw [hid] at hcomp
    have heq := hcomp.unique (hasDerivAt_id z)
    have hval : deriv sigmaInv z = 1 / sigmaDeriv (sigmaInv z) := by
      field_simp; linarith
    rwa [hval] at h4
  have hcomp : HasDerivAt q_a
      (sigmaDeriv (denjoyF (sigmaInv z)) * (denjoyU (sigmaInv z) * (1 / sigmaDeriv (sigmaInv z)))) z :=
    h1.comp z (h2.comp z h3_inv)
  rw [hcomp.deriv]
  have ha : 0 < sigmaDeriv (denjoyF (sigmaInv z)) := by linarith [w_v (denjoyF (sigmaInv z)), v_l]
  have hb : 0 < denjoyU (sigmaInv z) := by linarith [j_3 (sigmaInv z)]
  have hc : 0 < sigmaDeriv (sigmaInv z) := by linarith [w_v (sigmaInv z), v_l]
  positivity
lemma za7 (z : ℝ) (k : ℤ) : m_r (z + k) = m_r z + k := by
  simp [m_r, v_q, zah]
lemma zal (z : ℝ) : m_r (q_a z) = m_r z + α := by
  simp [m_r, q_a, u_v, zag]
lemma zb5 : ContDiff ℝ 1 dC := zay.comp v_c
lemma zbe (z : ℝ) : dC (z + 1) = dC z := by
  have h := v_q z 1
  simp only [Int.cast_one] at h
  unfold dC; rw [h, zb7]
lemma zax (z : ℝ) : 0 ≤ dC z := zbf _
lemma zbp (z : ℝ) : dC z ≤ 1 := zbg _
lemma k_d (z : ℝ) : dC (q_a z) = 0 ↔ dC z = 0 := by
  simp [dC, q_a, u_v, u_k, k_n]
lemma zaa : ∃ z : ℝ, dC z = 0 := by
  obtain ⟨y, hy⟩ := m_8
  exact ⟨sigma y, by simp [dC, u_v, u_k, hy]⟩
lemma zan {z : ℝ} (h1 : u_6 / 2 < z) (h2 : z < 1 - u_6 / 2) : 0 < dC z := by
  have hne : dC z ≠ 0 := by
    rw [dC, ne_eq, u_k]
    intro hc
    have hlt1 : 0 < sigmaInv z := by
      have : sigma 0 < sigma (sigmaInv z) := by rw [k_i, x_7]; linarith [v_l]
      exact x_n.lt_iff_lt.mp this
    have hlt2 : sigmaInv z < len 0 := by
      have : sigma (sigmaInv z) < sigma (len 0) := by
        rw [x_7, zab]
        have : 0 < u_6 / 2 * len 0 := mul_pos (half_pos v_l) (z_j 0)
        linarith
      exact x_n.lt_iff_lt.mp this
    have hfr : fract (sigmaInv z) = sigmaInv z :=
      Int.fract_eq_self.mpr ⟨hlt1.le, hlt2.trans (by linarith [zae 0])⟩
    exact hc 0 ⟨by rw [hfr, k_b]; exact hlt1, by rw [hfr, zbl]; exact hlt2⟩
  exact lt_of_le_of_ne (zax z) (Ne.symm hne)
end Sec2Denjoy
def denjoyData : k_w where
  w := u_6
  hw_pos := v_l
  hw_lt := by unfold u_6; norm_num
  hw_le := by unfold u_6; norm_num
  f := q_a
  hf_c1 := m_u
  hf_per := za8
  hf_deriv_pos := m_7
  h := m_r
  hh_per := fun z => by simpa using za7 z 1
  hh_conj := zal
  dC := dC
  hdC_c1 := zb5
  hdC_per := zbe
  hdC_nonneg := zax
  hdC_le_one := zbp
  hdC_inv := k_d
  hdC_exists_zero := zaa
  hdC_pos_gap := fun _ h1 h2 => zan h1 h2
section Sec3Suspension
def ramp (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5
def rampDeriv (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then 30 * t ^ 2 * (1 - t) ^ 2 else 0
def rampDeriv2 (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then 60 * t * (1 - t) * (1 - 2 * t) else 0
lemma z_y {t : ℝ} (ht : t ≤ 0) : ramp t = 0 := by
  simp [ramp, ht]
lemma y_5 {t : ℝ} (ht : 1 ≤ t) : ramp t = 1 := by
  have h0 : ¬ t ≤ 0 := by linarith
  simp [ramp, h0, ht]
lemma w_f (t : ℝ) : 0 ≤ ramp t := by
  unfold ramp
  split_ifs with h1 h2
  · exact le_refl 0
  · norm_num
  · have ht0 : 0 < t := not_le.mp h1
    have ht1 : t < 1 := not_le.mp h2
    have hpoly : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 = t ^ 3 * (6 * (1 - t) ^ 2 + 3 * (1 - t) + 1) := by ring
    rw [hpoly]; positivity
lemma v_e (t : ℝ) : ramp t ≤ 1 := by
  unfold ramp
  split_ifs with h1 h2
  · norm_num
  · exact le_refl 1
  · have ht0 : 0 < t := not_le.mp h1
    have ht1 : t < 1 := not_le.mp h2
    have hpoly : 1 - (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) = (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by ring
    have hpos : 0 ≤ (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by positivity
    linarith
lemma u_0 {t : ℝ} (ht : t ≤ 0) : rampDeriv t = 0 := by
  simp [rampDeriv, not_lt.mpr ht]
lemma u_f {t : ℝ} (ht : 1 ≤ t) : rampDeriv t = 0 := by
  simp [rampDeriv, not_lt.mpr ht]
lemma q_x : Continuous rampDeriv2 := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with h0 | rfl | h0
  · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
    filter_upwards [Iio_mem_nhds h0] with x hx
    have hx' : x < 0 := hx
    simp [rampDeriv2, not_lt.mpr hx'.le]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 60), lt_min (by norm_num) (by positivity), fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq]; simp only [rampDeriv2, lt_self_iff_false, false_and, ↓reduceIte, sub_zero]
    split_ifs with h
    · have hx1 : x < ε / 60 := (le_abs_self x).trans_lt (hx.trans_le (min_le_right _ _))
      have h1 : |1 - x| ≤ 1 := by rw [abs_of_nonneg (by linarith [h.2])]; linarith [h.1]
      have h2 : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
      calc |60 * x * (1 - x) * (1 - 2 * x)|
        _ = 60 * x * |1 - x| * |1 - 2 * x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60), abs_of_pos h.1]
        _ ≤ 60 * x * 1 * 1 := by
            have h0x : 0 ≤ 60 * x := by linarith [h.1]
            have h1x : 0 ≤ 60 * x * |1 - x| := mul_nonneg h0x (abs_nonneg _)
            nlinarith
        _ < ε := by linarith
    · simpa using hε
  · rcases lt_trichotomy t 1 with h1 | rfl | h1
    · refine ContinuousAt.congr (by fun_prop : ContinuousAt (fun x : ℝ => 60 * x * (1 - x) * (1 - 2 * x)) t) ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with x hx
      simp [rampDeriv2, hx.1, hx.2]
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (ε / 60), lt_min (by norm_num) (by positivity), fun x hx => ?_⟩
      rw [Real.dist_eq] at hx ⊢
      simp only [rampDeriv2, lt_self_iff_false, and_false, ↓reduceIte, sub_zero]
      split_ifs with h
      · have hx1 : 1 - x < ε / 60 := by
          have : |x - 1| < ε / 60 := hx.trans_le (min_le_right _ _)
          rw [abs_of_neg (by linarith [h.2])] at this; linarith
        have h2 : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
        calc |60 * x * (1 - x) * (1 - 2 * x)|
          _ = 60 * x * (1 - x) * |1 - 2 * x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60),
                abs_of_pos h.1, abs_of_pos (by linarith [h.2])]
          _ ≤ 60 * 1 * (1 - x) * 1 := by
              have h0x : 0 ≤ 60 * x * (1 - x) := by nlinarith [h.1, h.2]
              nlinarith [h.1, h.2]
          _ < ε := by linarith
      · simpa using hε
    · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
      filter_upwards [Ioi_mem_nhds h1] with x hx
      have hx' : 1 < x := hx
      simp [rampDeriv2, not_lt.mpr hx'.le]
lemma u_1 (t : ℝ) : HasDerivAt rampDeriv (rampDeriv2 t) t := by
  rcases lt_trichotomy t 0 with h0 | rfl | h0
  · have h2 : rampDeriv2 t = 0 := by simp [rampDeriv2, not_lt.mpr h0.le]
    rw [h2]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h0] with x hx
    have hx' : x < 0 := hx
    simp [rampDeriv, not_lt.mpr hx'.le]
  · simp only [rampDeriv2, lt_self_iff_false, false_and, ↓reduceIte]
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < min (1 / 2) (c / 30) from lt_min (by norm_num) (by positivity))] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    simp only [rampDeriv, lt_self_iff_false, false_and, ↓reduceIte, sub_zero, smul_zero, Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg (by positivity)]
      have hx1 : x < c / 30 := (le_abs_self x).trans_lt (hx.trans_le (min_le_right _ _))
      have hsq : (1 - x) ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
      rw [abs_of_pos h.1]
      nlinarith [h.1, h.2]
    · simp; positivity
  · rcases lt_trichotomy t 1 with h1 | rfl | h1
    · have hp : HasDerivAt (fun x : ℝ => 30 * x ^ 2 * (1 - x) ^ 2) (60 * t * (1 - t) * (1 - 2 * t)) t := by
        have h1' : HasDerivAt (fun x : ℝ => 30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4)
            (60 * t - 180 * t ^ 2 + 120 * t ^ 3) t := by
          have ha := ((hasDerivAt_pow 2 t).const_mul 30).fun_sub ((hasDerivAt_pow 3 t).const_mul 60)
          have hb := ha.fun_add ((hasDerivAt_pow 4 t).const_mul 30)
          have heq : 30 * ((2 : ℕ) * t ^ (2 - 1)) - 60 * ((3 : ℕ) * t ^ (3 - 1)) +
              30 * ((4 : ℕ) * t ^ (4 - 1)) = 60 * t - 180 * t ^ 2 + 120 * t ^ 3 := by norm_num; ring
          rwa [heq] at hb
        have hfeq : (fun x : ℝ => 30 * x ^ 2 * (1 - x) ^ 2) = fun x => 30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4 := by
          ext x; ring
        have hdeq : 60 * t - 180 * t ^ 2 + 120 * t ^ 3 = 60 * t * (1 - t) * (1 - 2 * t) := by ring
        rw [hfeq, ← hdeq]; exact h1'
      simp only [rampDeriv2, h0, h1, and_self, ↓reduceIte]
      refine hp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with x hx
      simp [rampDeriv, hx.1, hx.2]
    · simp only [rampDeriv2, lt_self_iff_false, and_false, ↓reduceIte]
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (show 0 < min (1 / 2) (c / 30) from lt_min (by norm_num) (by positivity))] with x hx
      rw [Metric.mem_ball, Real.dist_eq] at hx
      simp only [rampDeriv, lt_self_iff_false, and_false, ↓reduceIte, sub_zero, smul_zero, Real.norm_eq_abs]
      split_ifs with h
      · rw [abs_of_nonneg (by positivity)]
        have hx1 : 1 - x < c / 30 := by
          have : |x - 1| < c / 30 := hx.trans_le (min_le_right _ _)
          rw [abs_of_neg (by linarith [h.2])] at this; linarith
        have hsq : x ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
        rw [abs_of_neg (by linarith [h.2])]
        nlinarith [h.1, h.2]
      · simp; positivity
    · have h2 : rampDeriv2 t = 0 := by simp [rampDeriv2, not_lt.mpr h1.le]
      rw [h2]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h1] with x hx
      have hx' : 1 < x := hx
      simp [rampDeriv, not_lt.mpr hx'.le]
lemma u_e (t : ℝ) : HasDerivAt ramp (rampDeriv t) t := by
  rcases lt_trichotomy t 0 with h0 | rfl | h0
  · rw [u_0 h0.le]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h0] with x hx
    have hx' : x < 0 := hx
    exact z_y hx'.le
  · simp only [rampDeriv, lt_self_iff_false, false_and, ↓reduceIte]
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < min (1 / 2) (c / 20) from lt_min (by norm_num) (by positivity))] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    rw [z_y (le_refl 0), sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hle : x ≤ 0
    · rw [z_y hle, abs_zero]; positivity
    · have hx0 : 0 < x := not_le.mp hle
      have hx1 : x < 1 / 2 := (le_abs_self x).trans_lt (hx.trans_le (min_le_left _ _))
      have hxc : x < c / 20 := (le_abs_self x).trans_lt (hx.trans_le (min_le_right _ _))
      have hval : ramp x = 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5 := by
        unfold ramp; rw [if_neg hle, if_neg (by linarith)]
      rw [hval, abs_of_nonneg (by rw [← hval]; exact w_f x), sub_zero, abs_of_pos hx0]
      have h2 : x ^ 2 ≤ x := by nlinarith
      have h3 : x ^ 3 ≤ x ^ 2 := by nlinarith
      have h4 : x ^ 4 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
      have h5 : x ^ 5 ≤ x ^ 3 := by nlinarith [pow_nonneg hx0.le 3]
      nlinarith [pow_nonneg hx0.le 4]
  · rcases lt_trichotomy t 1 with h1 | rfl | h1
    · have hp : HasDerivAt (fun x : ℝ => 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5) (30 * t ^ 2 * (1 - t) ^ 2) t := by
        have ha := ((hasDerivAt_pow 3 t).const_mul 10).fun_sub ((hasDerivAt_pow 4 t).const_mul 15)
        have hb := ha.fun_add ((hasDerivAt_pow 5 t).const_mul 6)
        have heq : 10 * ((3 : ℕ) * t ^ (3 - 1)) - 15 * ((4 : ℕ) * t ^ (4 - 1)) +
            6 * ((5 : ℕ) * t ^ (5 - 1)) = 30 * t ^ 2 * (1 - t) ^ 2 := by norm_num; ring
        rwa [heq] at hb
      simp only [rampDeriv, h0, h1, and_self, ↓reduceIte]
      refine hp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with x hx
      unfold ramp; rw [if_neg (not_le.mpr hx.1), if_neg (not_le.mpr hx.2)]
    · simp only [rampDeriv, lt_self_iff_false, and_false, ↓reduceIte]
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (show 0 < min (1 / 2) (c / 20) from lt_min (by norm_num) (by positivity))] with x hx
      rw [Metric.mem_ball, Real.dist_eq] at hx
      rw [y_5 (le_refl 1), smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hge : 1 ≤ x
      · rw [y_5 hge, sub_self, abs_zero]; positivity
      · have hx1 : x < 1 := not_le.mp hge
        have hx0 : 1 / 2 < x := by
          have : |x - 1| < 1 / 2 := hx.trans_le (min_le_left _ _)
          rw [abs_of_neg (by linarith)] at this; linarith
        have hxc : 1 - x < c / 20 := by
          have : |x - 1| < c / 20 := hx.trans_le (min_le_right _ _)
          rw [abs_of_neg (by linarith)] at this; linarith
        have hval : ramp x - 1 = -((1 - x) ^ 3 * (6 * x ^ 2 + 3 * x + 1)) := by
          unfold ramp; rw [if_neg (by linarith), if_neg hge]; ring
        rw [hval, abs_neg, abs_of_nonneg (by positivity), abs_of_neg (by linarith)]
        have h6 : 6 * x ^ 2 + 3 * x + 1 ≤ 10 := by nlinarith
        have hsq : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
        have hcube : (1 - x) ^ 3 ≤ (1 - x) ^ 2 := by nlinarith
        have h1 : (1 - x) ^ 3 * (6 * x ^ 2 + 3 * x + 1) ≤ (1 - x) ^ 2 * 10 := by nlinarith
        nlinarith [sq_nonneg (1 - x)]
    · rw [u_f h1.le]
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h1] with x hx
      have hx' : 1 < x := hx
      exact y_5 hx'.le
lemma u_q : ContDiff ℝ 1 rampDeriv := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (u_1 t).differentiableAt,
    by
      have heq : deriv rampDeriv = rampDeriv2 := by ext t; exact (u_1 t).deriv
      rw [heq]; exact q_x⟩
lemma x_i : ContDiff ℝ 2 ramp := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (u_e t).differentiableAt, by simp, ?_⟩
  have heq : deriv ramp = rampDeriv := by ext t; exact (u_e t).deriv
  rw [heq]; exact u_q
variable (D : k_w)
lemma v_w (z : ℝ) (k : ℤ) : D.f (z + k) = D.f z + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show z + ((k : ℝ) + 1) = (z + k) + 1 by ring, D.hf_per, ih]; ring
  | pred k ih =>
    push_cast at ih ⊢
    have h := D.hf_per (z + (-(k : ℝ) - 1))
    rw [show z + (-(k : ℝ) - 1) + 1 = z + -(k : ℝ) by ring] at h
    linarith
lemma m_9 (z : ℝ) (k : ℤ) : D.h (z + k) = D.h z + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show z + ((k : ℝ) + 1) = (z + k) + 1 by ring, D.hh_per, ih]; ring
  | pred k ih =>
    push_cast at ih ⊢
    have h := D.hh_per (z + (-(k : ℝ) - 1))
    rw [show z + (-(k : ℝ) - 1) + 1 = z + -(k : ℝ) by ring] at h
    linarith
lemma k_q (z : ℝ) (k : ℤ) : D.dC (z + k) = D.dC z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show z + ((k : ℝ) + 1) = (z + k) + 1 by ring, D.hdC_per, ih]
  | pred k ih =>
    push_cast at ih ⊢
    have h := D.hdC_per (z + (-(k : ℝ) - 1))
    rw [show z + (-(k : ℝ) - 1) + 1 = z + -(k : ℝ) by ring] at h
    linarith
lemma j_z : StrictMono D.f :=
  strictMono_of_deriv_pos D.hf_deriv_pos
lemma j_y : Function.Surjective D.f := by
  intro y
  have hle : D.f (D.f 0 - D.f 0 + ((⌊y - D.f 0⌋ - 1 : ℤ) : ℝ)) ≤ y := by
    rw [sub_self, zero_add]
    have h := v_w D 0 (⌊y - D.f 0⌋ - 1)
    rw [zero_add] at h; rw [h]; push_cast; linarith [Int.floor_le (y - D.f 0)]
  have hge : y ≤ D.f (((⌈y - D.f 0⌉ + 1 : ℤ) : ℝ)) := by
    have h := v_w D 0 (⌈y - D.f 0⌉ + 1)
    rw [zero_add] at h; rw [h]; push_cast; linarith [Int.le_ceil (y - D.f 0)]
  have hord : ((⌊y - D.f 0⌋ - 1 : ℤ) : ℝ) ≤ ((⌈y - D.f 0⌉ + 1 : ℤ) : ℝ) := by
    push_cast; linarith [Int.floor_le (y - D.f 0), Int.le_ceil (y - D.f 0)]
  rw [sub_self, zero_add] at hle
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hord D.hf_c1.continuous.continuousOn ⟨hle, hge⟩
  exact ⟨x, hx⟩
def z_h : ℝ ≃ ℝ :=
  Equiv.ofBijective D.f ⟨(j_z D).injective, j_y D⟩
def y_1 (θ : ℝ) : ℝ := ramp ((θ - D.w / 4) / (D.w / 2))
lemma q_k : ContDiff ℝ 2 (y_1 D) :=
  x_i.comp (((contDiff_id.sub contDiff_const).div_const (D.w / 2)))
lemma w_u {θ : ℝ} (h : θ ≤ D.w / 4) : y_1 D θ = 0 := by
  unfold y_1
  exact z_y (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [D.hw_pos]))
lemma q_c {θ : ℝ} (h : 3 * D.w / 4 ≤ θ) : y_1 D θ = 1 := by
  unfold y_1
  refine y_5 ?_
  rw [one_le_div (by linarith [D.hw_pos])]; linarith
lemma v_i (θ : ℝ) : 0 ≤ y_1 D θ := w_f _
lemma v_j (θ : ℝ) : y_1 D θ ≤ 1 := v_e _
def z_q (θ : ℝ) : ℝ :=
  rampDeriv ((θ - D.w / 4) / (D.w / 2)) / (D.w / 2)
lemma u_p (θ : ℝ) : HasDerivAt (y_1 D) (z_q D θ) θ := by
  have hlin : HasDerivAt (fun x : ℝ => (x - D.w / 4) / (D.w / 2)) (1 / (D.w / 2)) θ :=
    ((hasDerivAt_id θ).sub_const _).div_const _
  have hcomp := (u_e ((θ - D.w / 4) / (D.w / 2))).comp θ hlin
  have hdeq : rampDeriv ((θ - D.w / 4) / (D.w / 2)) * (1 / (D.w / 2)) = z_q D θ := by
    unfold z_q; ring
  rw [hdeq] at hcomp
  exact hcomp
lemma q_w : ContDiff ℝ 1 (z_q D) :=
  (u_q.comp ((contDiff_id.sub contDiff_const).div_const (D.w / 2))).div_const _
lemma k_1 {θ : ℝ} (h : θ ≤ D.w / 4) : z_q D θ = 0 := by
  unfold z_q
  rw [u_0 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [D.hw_pos])), zero_div]
lemma k_2 {θ : ℝ} (h : 3 * D.w / 4 ≤ θ) : z_q D θ = 0 := by
  unfold z_q
  rw [u_f ((one_le_div (by linarith [D.hw_pos])).mpr (by linarith)), zero_div]
def w_q (θ y : ℝ) : ℝ :=
  (1 - y_1 D θ) * y + y_1 D θ * D.f y
lemma j_j : ContDiff ℝ 1 (fun p : ℝ × ℝ => w_q D p.1 p.2) := by
  unfold w_q
  have hρ : ContDiff ℝ 1 (fun p : ℝ × ℝ => y_1 D p.1) :=
    ((q_k D).of_le (by norm_num)).comp contDiff_fst
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => D.f p.2) := D.hf_c1.comp contDiff_snd
  exact ((contDiff_const.sub hρ).mul contDiff_snd).add (hρ.mul hf)
lemma q_d (θ y : ℝ) (k : ℤ) : w_q D θ (y + k) = w_q D θ y + k := by
  unfold w_q
  rw [v_w]; ring
lemma q_6 (θ y : ℝ) :
    0 < (1 - y_1 D θ) + y_1 D θ * deriv D.f y := by
  have h0 := v_i D θ
  have h1 := v_j D θ
  have hf := D.hf_deriv_pos y
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; norm_num
  · nlinarith
lemma x_m (θ : ℝ) : StrictMono (w_q D θ) := by
  refine strictMono_of_deriv_pos fun y => ?_
  have hd : HasDerivAt (w_q D θ) ((1 - y_1 D θ) + y_1 D θ * deriv D.f y) y := by
    have h1 := (hasDerivAt_id y).const_mul (1 - y_1 D θ)
    have h2 := (D.hf_c1.differentiable one_ne_zero y).hasDerivAt.const_mul (y_1 D θ)
    have h3 := h1.fun_add h2
    have heq : (1 - y_1 D θ) * 1 + y_1 D θ * deriv D.f y =
        (1 - y_1 D θ) + y_1 D θ * deriv D.f y := by ring
    rwa [heq] at h3
  rw [hd.deriv]
  exact q_6 D θ y
lemma m_0 (θ : ℝ) : Function.Surjective (w_q D θ) := by
  intro φ
  let c := w_q D θ 0
  have hle : w_q D θ ((⌊φ - c⌋ - 1 : ℤ) : ℝ) ≤ φ := by
    have h := q_d D θ 0 (⌊φ - c⌋ - 1)
    rw [zero_add] at h; rw [h]; push_cast; linarith [Int.floor_le (φ - c)]
  have hge : φ ≤ w_q D θ ((⌈φ - c⌉ + 1 : ℤ) : ℝ) := by
    have h := q_d D θ 0 (⌈φ - c⌉ + 1)
    rw [zero_add] at h; rw [h]; push_cast; linarith [Int.le_ceil (φ - c)]
  have hord : ((⌊φ - c⌋ - 1 : ℤ) : ℝ) ≤ ((⌈φ - c⌉ + 1 : ℤ) : ℝ) := by
    push_cast; linarith [Int.floor_le (φ - c), Int.le_ceil (φ - c)]
  have hcont : Continuous (w_q D θ) :=
    (j_j D).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc hord hcont.continuousOn ⟨hle, hge⟩
  exact ⟨y, hy⟩
def k_h (θ : ℝ) : ℝ ≃ ℝ :=
  Equiv.ofBijective (w_q D θ) ⟨(x_m D θ).injective, m_0 D θ⟩
def y_c (θ φ : ℝ) : ℝ := (k_h D θ).symm φ
lemma x_6 (θ φ : ℝ) : w_q D θ (y_c D θ φ) = φ :=
  (k_h D θ).apply_symm_apply φ
lemma j_k (θ y : ℝ) : y_c D θ (w_q D θ y) = y :=
  (k_h D θ).symm_apply_apply y
lemma q_l (θ φ : ℝ) (k : ℤ) : y_c D θ (φ + k) = y_c D θ φ + k := by
  apply (x_m D θ).injective
  rw [x_6, q_d, x_6]
lemma za2 {θ : ℝ} (h : θ ≤ D.w / 4) (φ : ℝ) : y_c D θ φ = φ := by
  apply (x_m D θ).injective
  rw [x_6]; simp [w_q, w_u D h]
lemma za3 {θ : ℝ} (h : 3 * D.w / 4 ≤ θ) (φ : ℝ) :
    y_c D θ φ = (z_h D).symm φ := by
  apply (x_m D θ).injective
  rw [x_6]
  simp only [w_q, q_c D h, sub_self, zero_mul, one_mul, zero_add]
  exact ((z_h D).apply_symm_apply φ).symm
lemma w_1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => y_c D p.1 p.2) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, w_q D p.1 p.2)
  let Finv : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, y_c D p.1 p.2)
  have hF_c1 : ContDiff ℝ 1 F := contDiff_fst.prodMk (j_j D)
  have hF_bij : Function.Bijective F := by
    refine ⟨fun p q hpq => ?_, fun q => ⟨Finv q, ?_⟩⟩
    · change (p.1, w_q D p.1 p.2) = (q.1, w_q D q.1 q.2) at hpq
      have h1 : p.1 = q.1 := (Prod.mk.inj hpq).1
      have h2 : w_q D p.1 p.2 = w_q D q.1 q.2 := (Prod.mk.inj hpq).2
      rw [h1] at h2
      exact Prod.ext h1 ((x_m D q.1).injective h2)
    · exact Prod.ext rfl (x_6 D q.1 q.2)
  have hFinv_c1 : ContDiff ℝ 1 Finv := by
    rw [contDiff_iff_contDiffAt]
    intro q
    let p := Finv q
    have hpq : F p = q := Prod.ext rfl (x_6 D q.1 q.2)
    let a : ℝ := z_q D p.1 * (D.f p.2 - p.2)
    let b : ℝ := (1 - y_1 D p.1) + y_1 D p.1 * deriv D.f p.2
    have hb_pos : 0 < b := q_6 D p.1 p.2
    have hb_ne : b ≠ 0 := hb_pos.ne'
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun v => (v.1, a * v.1 + b * v.2)
        map_add' := fun u v => by
          ext
          · simp
          · simp; ring
        map_smul' := fun c v => by
          ext
          · simp
          · simp; ring
        invFun := fun w => (w.1, (w.2 - a * w.1) / b)
        left_inv := fun v => by ext; rfl; dsimp only; field_simp; ring
        right_inv := fun w => by ext; rfl; dsimp only; field_simp; ring
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hH_fd : HasFDerivAt (fun x : ℝ × ℝ => w_q D x.1 x.2)
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hρ : HasFDerivAt (fun x : ℝ × ℝ => y_1 D x.1)
          ((z_q D p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        have h1 := (u_p D p.1).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
        have heq : (ContinuousLinearMap.toSpanSingleton ℝ (z_q D p.1)).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ) = (z_q D p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
          ext <;> simp
        rwa [heq] at h1
      have hf : HasFDerivAt (fun x : ℝ × ℝ => D.f x.2)
          ((deriv D.f p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have h1 := (D.hf_c1.differentiable one_ne_zero p.2).hasDerivAt.hasFDerivAt.comp p
          (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
        have heq : (ContinuousLinearMap.toSpanSingleton ℝ (deriv D.f p.2)).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ) = (deriv D.f p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
          ext <;> simp
        rwa [heq] at h1
      have h1 := ((hasFDerivAt_const (1 : ℝ) p).fun_sub hρ).fun_mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
      have h2 := hρ.fun_mul hf
      have h3 := h1.fun_add h2
      have heq : ((1 - y_1 D p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          p.2 • (0 - z_q D p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) +
          (y_1 D p.1 • (deriv D.f p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          D.f p.2 • (z_q D p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) =
          a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        ext
        · simp [a, b]; ring
        · simp [a, b]
      rwa [heq] at h3
    have hF_fd : HasFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
      have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk hH_fd
      have heq : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
        ext <;> simp [L]
      rwa [heq] at hprod
    have hloc := (hF_c1.contDiffAt (x := p)).to_localInverse hF_fd one_ne_zero
    have hev : Finv =ᶠ[𝓝 q] (hF_c1.contDiffAt (x := p)).localInverse hF_fd one_ne_zero := by
      let ph := (hF_c1.contDiffAt (x := p)).toOpenPartialHomeomorph F hF_fd one_ne_zero
      have hq_mem : q ∈ ph.target := by
        rw [← hpq]; exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target _ _ _
      filter_upwards [ph.open_target.mem_nhds hq_mem] with w hw
      apply hF_bij.1
      have hFw : F (Finv w) = w := Prod.ext rfl (x_6 D w.1 w.2)
      rw [hFw]
      exact (ph.right_inv hw).symm
    rw [hpq] at hloc
    exact hloc.congr_of_eventuallyEq hev
  exact contDiff_snd.comp hFinv_c1
def q_v (θ φ : ℝ) : ℝ :=
  z_q D θ * (D.f (y_c D θ φ) - y_c D θ φ)
def wSusp (θ φ : ℝ) : ℝ := q_v D (fract θ) φ
lemma m_f : ContDiff ℝ 1 (fun p : ℝ × ℝ => q_v D p.1 p.2) := by
  unfold q_v
  exact ((q_w D).comp contDiff_fst).mul
    ((D.hf_c1.comp (w_1 D)).sub (w_1 D))
lemma q_5 {θ : ℝ} (h : θ ≤ D.w / 4) (φ : ℝ) : q_v D θ φ = 0 := by
  simp [q_v, k_1 D h]
lemma k_f {θ : ℝ} (h : 3 * D.w / 4 ≤ θ) (φ : ℝ) : q_v D θ φ = 0 := by
  simp [q_v, k_2 D h]
lemma wSusp_per_θ (θ φ : ℝ) : wSusp D (θ + 1) φ = wSusp D θ φ := by
  simp [wSusp, Int.fract_add_one]
lemma wSusp_per_φ (θ φ : ℝ) : wSusp D θ (φ + 1) = wSusp D θ φ := by
  unfold wSusp q_v
  have h1 := q_l D (fract θ) φ 1
  simp only [Int.cast_one] at h1
  rw [h1, D.hf_per]; ring
lemma w_7 : ContDiff ℝ 1 (fun p : ℝ × ℝ => wSusp D p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨θ, φ⟩
  by_cases hfr : fract θ = 0
  ·
    have hθ_int : θ = (⌊θ⌋ : ℝ) := by have : fract θ = θ - (⌊θ⌋ : ℝ) := rfl; linarith
    have hev : (fun p : ℝ × ℝ => wSusp D p.1 p.2) =ᶠ[𝓝 (θ, φ)] fun _ => (0 : ℝ) := by
      have hopen : IsOpen (Ioo (θ - D.w / 4) (θ + D.w / 4) ×ˢ (univ : Set ℝ)) :=
        isOpen_Ioo.prod isOpen_univ
      have hmem : (θ, φ) ∈ Ioo (θ - D.w / 4) (θ + D.w / 4) ×ˢ (univ : Set ℝ) :=
        ⟨⟨by linarith [D.hw_pos], by linarith [D.hw_pos]⟩, trivial⟩
      filter_upwards [hopen.mem_nhds hmem] with p hp
      rcases lt_or_ge p.1 θ with hlt | hge
      · have hfl : ⌊p.1⌋ = ⌊θ⌋ - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [hp.1.1, D.hw_lt], by push_cast; linarith⟩
        have hfr_p : fract p.1 ≥ 3 * D.w / 4 := by
          have : fract p.1 = p.1 - (⌊p.1⌋ : ℝ) := rfl
          rw [this, hfl]; push_cast; linarith [hp.1.1, D.hw_lt]
        exact k_f D hfr_p p.2
      · have hfl : ⌊p.1⌋ = ⌊θ⌋ := Int.floor_eq_iff.mpr
          ⟨by linarith, by linarith [hp.1.2, D.hw_lt]⟩
        have hfr_p : fract p.1 ≤ D.w / 4 := by
          have : fract p.1 = p.1 - (⌊p.1⌋ : ℝ) := rfl
          rw [this, hfl]; linarith [hp.1.2]
        exact q_5 D hfr_p p.2
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hfr_pos : 0 < fract θ := lt_of_le_of_ne (Int.fract_nonneg θ) (Ne.symm hfr)
    let k := ⌊θ⌋
    have hmem : (θ, φ) ∈ Ioo (k : ℝ) ((k : ℝ) + 1) ×ˢ (univ : Set ℝ) :=
      ⟨⟨by have : fract θ = θ - (k : ℝ) := rfl; linarith, Int.lt_floor_add_one θ⟩, trivial⟩
    have hev : (fun p : ℝ × ℝ => wSusp D p.1 p.2) =ᶠ[𝓝 (θ, φ)] fun p => q_v D (p.1 - k) p.2 := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hmem] with p hp
      have hfl : ⌊p.1⌋ = k := Int.floor_eq_iff.mpr ⟨hp.1.1.le, hp.1.2⟩
      unfold wSusp
      have hfr_p : fract p.1 = p.1 - (k : ℝ) := by change p.1 - (⌊p.1⌋ : ℝ) = p.1 - (k : ℝ); rw [hfl]
      rw [hfr_p]
    have hc : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => q_v D (p.1 - k) p.2) (θ, φ) :=
      ((m_f D).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).contDiffAt
    exact hc.congr_of_eventuallyEq hev
def dM0 (θ φ : ℝ) : ℝ :=
  (1 - y_1 D θ) * D.dC (y_c D θ φ) + y_1 D θ * D.dC (D.f (y_c D θ φ))
def dM (θ φ : ℝ) : ℝ := dM0 D (fract θ) φ
lemma zaw : ContDiff ℝ 1 (fun p : ℝ × ℝ => dM0 D p.1 p.2) := by
  unfold dM0
  have hρ : ContDiff ℝ 1 (fun p : ℝ × ℝ => y_1 D p.1) :=
    ((q_k D).of_le (by norm_num)).comp contDiff_fst
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => D.dC (y_c D p.1 p.2)) :=
    D.hdC_c1.comp (w_1 D)
  have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => D.dC (D.f (y_c D p.1 p.2))) :=
    D.hdC_c1.comp (D.hf_c1.comp (w_1 D))
  exact ((contDiff_const.sub hρ).mul h1).add (hρ.mul h2)
lemma zbo {θ : ℝ} (h : θ ≤ D.w / 4) (φ : ℝ) : dM0 D θ φ = D.dC φ := by
  simp [dM0, w_u D h, za2 D h]
lemma zav {θ : ℝ} (h : 3 * D.w / 4 ≤ θ) (φ : ℝ) : dM0 D θ φ = D.dC φ := by
  simp only [dM0, q_c D h, sub_self, zero_mul, one_mul, zero_add, za3 D h]
  congr 1
  exact (z_h D).apply_symm_apply φ
lemma dM_per_θ (θ φ : ℝ) : dM D (θ + 1) φ = dM D θ φ := by
  simp [dM, Int.fract_add_one]
lemma dM_per_φ (θ φ : ℝ) : dM D θ (φ + 1) = dM D θ φ := by
  unfold dM dM0
  have h1 := q_l D (fract θ) φ 1
  simp only [Int.cast_one] at h1
  rw [h1, D.hf_per, D.hdC_per, D.hdC_per]
lemma zb4 : ContDiff ℝ 1 (fun p : ℝ × ℝ => dM D p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨θ, φ⟩
  by_cases hfr : fract θ = 0
  · have hθ_int : θ = (⌊θ⌋ : ℝ) := by have : fract θ = θ - (⌊θ⌋ : ℝ) := rfl; linarith
    have hev : (fun p : ℝ × ℝ => dM D p.1 p.2) =ᶠ[𝓝 (θ, φ)] fun p => D.dC p.2 := by
      have hmem : (θ, φ) ∈ Ioo (θ - D.w / 4) (θ + D.w / 4) ×ˢ (univ : Set ℝ) :=
        ⟨⟨by linarith [D.hw_pos], by linarith [D.hw_pos]⟩, trivial⟩
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hmem] with p hp
      rcases lt_or_ge p.1 θ with hlt | hge
      · have hfl : ⌊p.1⌋ = ⌊θ⌋ - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [hp.1.1, D.hw_lt], by push_cast; linarith⟩
        have hfr_p : fract p.1 ≥ 3 * D.w / 4 := by
          have : fract p.1 = p.1 - (⌊p.1⌋ : ℝ) := rfl
          rw [this, hfl]; push_cast; linarith [hp.1.1, D.hw_lt]
        exact zav D hfr_p p.2
      · have hfl : ⌊p.1⌋ = ⌊θ⌋ := Int.floor_eq_iff.mpr
          ⟨by linarith, by linarith [hp.1.2, D.hw_lt]⟩
        have hfr_p : fract p.1 ≤ D.w / 4 := by
          have : fract p.1 = p.1 - (⌊p.1⌋ : ℝ) := rfl
          rw [this, hfl]; linarith [hp.1.2]
        exact zbo D hfr_p p.2
    exact (D.hdC_c1.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq hev
  · have hfr_pos : 0 < fract θ := lt_of_le_of_ne (Int.fract_nonneg θ) (Ne.symm hfr)
    let k := ⌊θ⌋
    have hmem : (θ, φ) ∈ Ioo (k : ℝ) ((k : ℝ) + 1) ×ˢ (univ : Set ℝ) :=
      ⟨⟨by have : fract θ = θ - (k : ℝ) := rfl; linarith, Int.lt_floor_add_one θ⟩, trivial⟩
    have hev : (fun p : ℝ × ℝ => dM D p.1 p.2) =ᶠ[𝓝 (θ, φ)] fun p => dM0 D (p.1 - k) p.2 := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hmem] with p hp
      have hfl : ⌊p.1⌋ = k := Int.floor_eq_iff.mpr ⟨hp.1.1.le, hp.1.2⟩
      unfold dM
      have hfr_p : fract p.1 = p.1 - (k : ℝ) := by change p.1 - (⌊p.1⌋ : ℝ) = p.1 - (k : ℝ); rw [hfl]
      rw [hfr_p]
    have hc : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => dM0 D (p.1 - k) p.2) (θ, φ) :=
      ((zaw D).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).contDiffAt
    exact hc.congr_of_eventuallyEq hev
lemma zbm (θ φ : ℝ) : 0 ≤ dM D θ φ := by
  unfold dM dM0
  have h1 := v_i D (fract θ)
  have h2 := v_j D (fract θ)
  have h3 := D.hdC_nonneg (y_c D (fract θ) φ)
  have h4 := D.hdC_nonneg (D.f (y_c D (fract θ) φ))
  nlinarith
lemma zbn (θ φ : ℝ) : dM D θ φ ≤ 1 := by
  unfold dM dM0
  have h1 := v_i D (fract θ)
  have h2 := v_j D (fract θ)
  have h3 := D.hdC_le_one (y_c D (fract θ) φ)
  have h4 := D.hdC_le_one (D.f (y_c D (fract θ) φ))
  nlinarith
lemma zb3 (θ φ : ℝ) : dM D θ φ = 0 ↔ D.dC (y_c D (fract θ) φ) = 0 := by
  unfold dM dM0
  have h0 := v_i D (fract θ)
  have h1 := v_j D (fract θ)
  have ha := D.hdC_nonneg (y_c D (fract θ) φ)
  have hb := D.hdC_nonneg (D.f (y_c D (fract θ) φ))
  constructor
  · intro hsum
    by_cases hρ : y_1 D (fract θ) < 1
    · have : (1 - y_1 D (fract θ)) * D.dC (y_c D (fract θ) φ) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    · have hρ1 : y_1 D (fract θ) = 1 := le_antisymm h1 (not_lt.mp hρ)
      rw [hρ1] at hsum
      exact (D.hdC_inv _).mp (by linarith)
  · intro hzero
    have hzero2 : D.dC (D.f (y_c D (fract θ) φ)) = 0 := (D.hdC_inv _).mpr hzero
    rw [hzero, hzero2]; ring
lemma m_b {θ φ : ℝ}
    (hθ1 : 3 * D.w / 4 ≤ fract θ)
    (hφ1 : D.w / 2 < fract φ) (hφ2 : fract φ < 1 - D.w / 2) :
    0 < dM D θ φ := by
  unfold dM
  rw [zav D hθ1]
  have hper : D.dC φ = D.dC (fract φ) := by
    have h := k_q D (fract φ) ⌊φ⌋
    have heq : fract φ + (⌊φ⌋ : ℝ) = φ := by simp only [fract]; ring
    conv_lhs => rw [← heq]
    exact h
  rw [hper]
  exact D.hdC_pos_gap _ hφ1 hφ2
def y_b (y0 t : ℝ) : ℝ :=
  w_q D (fract t) (((z_h D) ^ ⌊t⌋) y0)
lemma j_i (y0 : ℝ) : y_b D y0 0 = y0 := by
  rw [y_b, Int.fract_zero, Int.floor_zero, zpow_zero, Equiv.Perm.one_apply, w_q,
    w_u D (by linarith [D.hw_pos])]
  ring
lemma v_z (y0 t : ℝ) :
    HasDerivAt (y_b D y0) (wSusp D t (y_b D y0 t)) t := by
  by_cases hfr : fract t = 0
  · have ht_int : t = (⌊t⌋ : ℝ) := by have : fract t = t - (⌊t⌋ : ℝ) := rfl; linarith
    have hw0 : wSusp D t (y_b D y0 t) = 0 := by
      unfold wSusp; rw [hfr]; exact q_5 D (by linarith [D.hw_pos]) _
    rw [hw0]
    have hconst : y_b D y0 =ᶠ[𝓝 t] fun _ => ((z_h D) ^ ⌊t⌋) y0 := by
      filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (t - D.w / 4) (t + D.w / 4) from
        ⟨by linarith [D.hw_pos], by linarith [D.hw_pos]⟩)] with s hs
      rcases lt_or_ge s t with hlt | hge
      · have hfl : ⌊s⌋ = ⌊t⌋ - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [hs.1, D.hw_lt], by push_cast; linarith⟩
        have hfr_s : 3 * D.w / 4 ≤ fract s := by
          have : fract s = s - (⌊s⌋ : ℝ) := rfl
          rw [this, hfl]; push_cast; linarith [hs.1, D.hw_lt]
        unfold y_b w_q
        rw [hfl, q_c D hfr_s]
        simp only [sub_self, zero_mul, one_mul, zero_add]
        have hpow : ((z_h D) ^ (⌊t⌋ - 1)) y0 = (z_h D).symm (((z_h D) ^ ⌊t⌋) y0) := by
          have : (z_h D) ^ (⌊t⌋ - 1) = (z_h D)⁻¹ * (z_h D) ^ ⌊t⌋ := by
            rw [← zpow_neg_one, ← zpow_add]; congr 1; ring
          rw [this]; rfl
        rw [hpow]
        exact (z_h D).apply_symm_apply _
      · have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr
          ⟨by linarith, by linarith [hs.2, D.hw_lt]⟩
        have hfr_s : fract s ≤ D.w / 4 := by
          have : fract s = s - (⌊s⌋ : ℝ) := rfl
          rw [this, hfl]; linarith [hs.2]
        unfold y_b w_q
        rw [hfl, w_u D hfr_s]
        simp
    exact (hasDerivAt_const t _).congr_of_eventuallyEq hconst
  · have hfr_pos : 0 < fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm hfr)
    let k := ⌊t⌋
    let y := ((z_h D) ^ k) y0
    have hmem : t ∈ Ioo (k : ℝ) ((k : ℝ) + 1) :=
      ⟨by have : fract t = t - (k : ℝ) := rfl; linarith, Int.lt_floor_add_one t⟩
    have hev : y_b D y0 =ᶠ[𝓝 t] fun s => w_q D (s - k) y := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
      have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
      unfold y_b
      have hfr_s : fract s = s - (k : ℝ) := by change s - (⌊s⌋ : ℝ) = s - (k : ℝ); rw [hfl]
      rw [hfl, hfr_s]
    have hd : HasDerivAt (fun s : ℝ => w_q D (s - k) y) (wSusp D t (y_b D y0 t)) t := by
      have hρ : HasDerivAt (fun s : ℝ => y_1 D (s - k)) (z_q D (t - k)) t := by
        simpa [Function.comp_def] using (u_p D (t - k)).comp t ((hasDerivAt_id t).sub_const (k : ℝ))
      have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub hρ).mul_const y
      have h2 := hρ.mul_const (D.f y)
      have h3 := h1.fun_add h2
      have hdeq : (0 - z_q D (t - k)) * y + z_q D (t - k) * D.f y =
          wSusp D t (y_b D y0 t) := by
        have hfr_t : fract t = t - (k : ℝ) := rfl
        unfold wSusp q_v y_b
        rw [j_k, hfr_t]; ring
      rwa [hdeq] at h3
    exact hd.congr_of_eventuallyEq hev
lemma k_g {y0 : ℝ} (hy : D.dC y0 = 0) (t : ℝ) :
    dM D t (y_b D y0 t) = 0 := by
  rw [zb3]
  unfold y_b
  rw [j_k]
  have hpow : ∀ k : ℤ, D.dC (((z_h D) ^ k) y0) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using hy
    | succ k ih =>
      have h1 : ((z_h D) ^ ((k : ℤ) + 1)) y0 = D.f (((z_h D) ^ (k : ℤ)) y0) := by
        rw [add_comm, zpow_one_add]; rfl
      rw [h1, D.hdC_inv]; exact ih
    | pred k ih =>
      have h1 : D.f (((z_h D) ^ (-(k : ℤ) - 1)) y0) = ((z_h D) ^ (-(k : ℤ))) y0 := by
        have : ((z_h D) ^ (-(k : ℤ))) = (z_h D) * ((z_h D) ^ (-(k : ℤ) - 1)) := by
          rw [← zpow_one_add]; congr 1; ring
        rw [this]; rfl
      rw [← D.hdC_inv, h1]; exact ih
  exact hpow ⌊t⌋
lemma m_e : ∃ K : ℝ≥0, ∀ θ, LipschitzWith K (wSusp D θ) := by
  have hc : Continuous (fderiv ℝ (fun p : ℝ × ℝ => wSusp D p.1 p.2)) :=
    (w_7 D).continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun θ => ?_⟩
  refine lipschitzWith_of_nnnorm_deriv_le (fun φ => ?_) (fun φ => ?_)
  · exact ((w_7 D).differentiable one_ne_zero (θ, φ)).comp φ
      (differentiableAt_const θ |>.prodMk differentiableAt_id)
  · have hd : HasDerivAt (wSusp D θ)
        (fderiv ℝ (fun p : ℝ × ℝ => wSusp D p.1 p.2) (θ, φ) (0, 1)) φ := by
      have h1 := ((w_7 D).differentiable one_ne_zero (θ, φ)).hasFDerivAt.comp_hasDerivAt φ
        ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ))
      exact h1
    rw [hd.deriv]
    have hper : fderiv ℝ (fun p : ℝ × ℝ => wSusp D p.1 p.2) (θ, φ) =
        fderiv ℝ (fun p : ℝ × ℝ => wSusp D p.1 p.2) (fract θ, fract φ) := by
      let shift : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + (⌊θ⌋ : ℝ), p.2 + (⌊φ⌋ : ℝ))
      have hcomp : (fun p : ℝ × ℝ => wSusp D p.1 p.2) ∘ shift = fun p => wSusp D p.1 p.2 := by
        ext ⟨x, y⟩
        simp only [Function.comp_def, shift]
        have h1 : wSusp D (x + (⌊θ⌋ : ℤ)) (y + (⌊φ⌋ : ℤ)) = wSusp D x y := by
          have ha : ∀ a b (k : ℤ), wSusp D (a + k) b = wSusp D a b := fun a b k => by
            simp [wSusp, Int.fract_add_intCast]
          have hb : ∀ a b (k : ℤ), wSusp D a (b + k) = wSusp D a b := fun a b k => by
            induction k using Int.induction_on with
            | zero => simp
            | succ k ih =>
              push_cast at ih ⊢
              rw [show b + ((k : ℝ) + 1) = (b + k) + 1 by ring, wSusp_per_φ, ih]
            | pred k ih =>
              push_cast at ih ⊢
              have h := wSusp_per_φ D a (b + (-(k : ℝ) - 1))
              rw [show b + (-(k : ℝ) - 1) + 1 = b + -(k : ℝ) by ring] at h
              linarith
          rw [ha, hb]
        exact h1
      have hfd1 : HasFDerivAt shift (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (fract θ, fract φ) := by
        have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (fract θ, fract φ))).add_const (⌊θ⌋ : ℝ)).prodMk
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := (fract θ, fract φ))).add_const (⌊φ⌋ : ℝ))
        have heq : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
            ContinuousLinearMap.id ℝ (ℝ × ℝ) := by ext <;> simp
        rwa [heq] at h1
      have hsh : shift (fract θ, fract φ) = (θ, φ) := by
        ext <;> simp only [shift, fract] <;> ring
      have hfd2 := ((w_7 D).differentiable one_ne_zero (θ, φ)).hasFDerivAt
      rw [← hsh] at hfd2
      have hfd3 := hfd2.comp (fract θ, fract φ) hfd1
      rw [hcomp, ContinuousLinearMap.comp_id] at hfd3
      have hfd4 := hfd3.fderiv.symm
      rwa [hsh] at hfd4
    have hnorm : ‖fderiv ℝ (fun p : ℝ × ℝ => wSusp D p.1 p.2) (θ, φ) (0, 1)‖ ≤ max C 0 := by
      rw [hper]
      calc ‖fderiv ℝ (fun p : ℝ × ℝ => wSusp D p.1 p.2) (fract θ, fract φ) (0, 1)‖
        _ ≤ ‖fderiv ℝ (fun p : ℝ × ℝ => wSusp D p.1 p.2) (fract θ, fract φ)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * 1 := by
          have hmem : (fract θ, fract φ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
            ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
          have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [h01]
          exact mul_le_mul_of_nonneg_right (hC _ hmem) zero_le_one
        _ ≤ max C 0 := by rw [mul_one]; exact le_max_left _ _
    exact_mod_cast hnorm
lemma q_s {θ φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hθd : ∀ t, HasDerivAt θ 1 t)
    (hφd : ∀ t, HasDerivAt φ (wSusp D (θ t) (φ t)) t)
    (hperθ : ∃ m : ℤ, θ T = θ 0 + m) (hperφ : ∃ n : ℤ, φ T = φ 0 + n) : False := by
  have hθ_eq : ∀ t, θ t = θ 0 + t := fun t => by
    have hd : ∀ s, HasDerivAt (fun u => θ u - (θ 0 + u)) 0 s := fun s => by
      have h1 := (hθd s).fun_sub ((hasDerivAt_const s (θ 0)).fun_add (hasDerivAt_id s))
      simpa using h1
    have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simp at hc; linarith
  obtain ⟨m, hm⟩ := hperθ
  obtain ⟨n, hn⟩ := hperφ
  have hTm : T = (m : ℝ) := by linarith [hθ_eq T]
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  let ψ : ℝ → ℝ := fun s => φ (s - θ 0)
  have hψd : ∀ s, HasDerivAt ψ (wSusp D s (ψ s)) s := fun s => by
    have h1 := (hφd (s - θ 0)).comp s ((hasDerivAt_id s).sub_const (θ 0))
    have hθs : θ (s - θ 0) = s := by linarith [hθ_eq (s - θ 0)]
    simpa [ψ, Function.comp_def, hθs] using h1
  obtain ⟨K, hK⟩ := m_e D
  have heq : ψ = y_b D (ψ 0) := by
    refine ODE_solution_unique_univ (v := wSusp D) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun t => (hK t).lipschitzOnWith)
      (fun s => ⟨hψd s, trivial⟩) (fun s => ⟨v_z D (ψ 0) s, trivial⟩)
      (by simp [j_i])
  have hshift_eq : ∀ t, φ (t + T) = φ t + n := by
    have h1 : ∀ t, HasDerivAt (fun u => φ (u + T) - n) (wSusp D (θ t) (φ (t + T) - n)) t := fun t => by
      have hd := ((hφd (t + T)).comp t ((hasDerivAt_id t).add_const T)).sub_const (n : ℝ)
      have hθt : θ (t + T) = θ t + m := by linarith [hθ_eq (t + T), hθ_eq t]
      have hw : wSusp D (θ (t + T)) (φ (t + T)) = wSusp D (θ t) (φ (t + T) - n) := by
        rw [hθt]
        have ha : wSusp D (θ t + m) (φ (t + T)) = wSusp D (θ t) (φ (t + T)) := by
          simp [wSusp, Int.fract_add_intCast]
        have hb : wSusp D (θ t) (φ (t + T) - n) = wSusp D (θ t) (φ (t + T)) := by
          have : ∀ b (k : ℤ), wSusp D (θ t) (b + k) = wSusp D (θ t) b := fun b k => by
            induction k using Int.induction_on with
            | zero => simp
            | succ k ih =>
              push_cast at ih ⊢
              rw [show b + ((k : ℝ) + 1) = (b + k) + 1 by ring, wSusp_per_φ, ih]
            | pred k ih =>
              push_cast at ih ⊢
              have h := wSusp_per_φ D (θ t) (b + (-(k : ℝ) - 1))
              rw [show b + (-(k : ℝ) - 1) + 1 = b + -(k : ℝ) by ring] at h
              linarith
          have h2 := this (φ (t + T)) (-n)
          simpa [sub_eq_add_neg] using h2
        rw [ha, hb]
      simpa [Function.comp_def, hw] using hd
    have huniq := ODE_solution_unique_univ (v := fun t y => wSusp D (θ t) y) (s := fun _ => univ)
      (K := K) (t₀ := 0) (fun t => (hK (θ t)).lipschitzOnWith)
      (fun t => ⟨h1 t, trivial⟩) (fun t => ⟨hφd t, trivial⟩) (by simp [hn])
    intro t
    have hcongr : φ (t + T) - n = φ t := congrFun huniq t
    linarith
  have hψm : ψ m = ψ 0 + n := by
    have hsh := hshift_eq (-θ 0)
    rw [hTm] at hsh
    simp only [ψ]
    have h1 : (m : ℝ) - θ 0 = -θ 0 + m := by ring
    have h2 : (0 : ℝ) - θ 0 = -θ 0 := by ring
    rw [h1, h2]; exact hsh
  rw [heq] at hψm
  have hLHS : y_b D (ψ 0) m = ((z_h D) ^ m) (ψ 0) := by
    unfold y_b
    rw [Int.fract_intCast, Int.floor_intCast, w_q, w_u D (by linarith [D.hw_pos])]
    simp
  rw [hLHS, j_i] at hψm
  have hh_pow : ∀ k : ℕ, D.h (((z_h D) ^ (k : ℤ)) (ψ 0)) = D.h (ψ 0) + (k : ℝ) * Real.sqrt 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((z_h D) ^ ((k + 1 : ℕ) : ℤ)) (ψ 0) =
          D.f (((z_h D) ^ (k : ℤ)) (ψ 0)) := by
        push_cast; rw [add_comm, zpow_one_add]; rfl
      rw [h1, D.hh_conj, ih]; push_cast; ring
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm_pos.le
  have hk_pos : 0 < k := by omega
  have h1 := congrArg D.h hψm
  rw [hh_pow k, m_9] at h1
  have hrat : Real.sqrt 2 = ((n : ℚ) / (k : ℚ) : ℝ) := by
    push_cast
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hk_pos.ne') (by linarith)
  have hirr := irrational_sqrt_two
  rw [Irrational] at hirr
  exact hirr ⟨(n : ℚ) / (k : ℚ), by simpa using hrat.symm⟩
end Sec3Suspension
def suspensionData (D : k_w) : z_3 where
  w := D.w
  hw_pos := D.hw_pos
  hw_le := D.hw_le
  wSusp := wSusp D
  hwSusp_c1 := w_7 D
  hwSusp_per_θ := wSusp_per_θ D
  hwSusp_per_φ := wSusp_per_φ D
  dM := dM D
  hdM_c1 := zb4 D
  hdM_per_θ := dM_per_θ D
  hdM_per_φ := dM_per_φ D
  hdM_nonneg := zbm D
  hdM_le_one := zbn D
  hdM_pos_square := fun h1 h2 h3 => m_b D h1 h2 h3
  h_trapped_susp :=
    let ⟨y0, hy0⟩ := D.hdC_exists_zero
    ⟨y_b D y0, v_z D y0, k_g D hy0⟩
  h_no_per_susp := fun hT hθ hφ hm hn => q_s D hT hθ hφ hm hn
lemma j_m : ContDiff ℝ 1 ramp := x_i.of_le (by norm_num)
section Sec4AGeom
def epsPlug : ℝ := 1 / 500
lemma z_c : 0 < epsPlug := by unfold epsPlug; norm_num
def z_0 (t : ℝ) : ℝ := fract (t + 1 / 4) - 1 / 4
lemma z_d (t : ℝ) : z_0 (t + 1) = z_0 t := by
  unfold z_0
  rw [show t + 1 + 1 / 4 = (t + 1 / 4) + 1 by ring, Int.fract_add_one]
lemma y_p (t : ℝ) (k : ℤ) : z_0 (t + k) = z_0 t := by
  unfold z_0
  rw [show t + (k : ℝ) + 1 / 4 = (t + 1 / 4) + k by ring, Int.fract_add_intCast]
lemma z_v (t : ℝ) : -(1 / 4 : ℝ) ≤ z_0 t := by
  unfold z_0; linarith [Int.fract_nonneg (t + 1 / 4)]
lemma z_u (t : ℝ) : z_0 t < 3 / 4 := by
  unfold z_0; linarith [Int.fract_lt_one (t + 1 / 4)]
lemma z_2 {t : ℝ} (h1 : -(1 / 4 : ℝ) ≤ t) (h2 : t < 3 / 4) :
    z_0 t = t := by
  unfold z_0
  rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; ring
lemma z_1 (t : ℝ) : t = z_0 t + (⌊t + 1 / 4⌋ : ℝ) := by
  unfold z_0; change t = (t + 1 / 4 - (⌊t + 1 / 4⌋ : ℝ)) - 1 / 4 + (⌊t + 1 / 4⌋ : ℝ); ring
lemma z_5 {f : ℝ → ℝ} (hper : ∀ t, f (t + 1) = f t) (t : ℝ) (k : ℤ) :
    f (t + k) = f t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show t + ((k : ℝ) + 1) = (t + k) + 1 by ring, hper, ih]
  | pred k ih =>
    push_cast at ih ⊢
    have h := hper (t + (-(k : ℝ) - 1))
    rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring] at h
    rw [← h, ih]
lemma z_o
    (f f' pL pL' pR pR' : ℝ → ℝ)
    (hper : ∀ t, f (t + 1) = f t)
    (hper' : ∀ t, f' (t + 1) = f' t)
    (hL : ∀ u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), f u = pL u)
    (hR : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), f u = pR u)
    (hL' : ∀ u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), f' u = pL' u)
    (hR' : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), f' u = pR' u)
    (hdL : ∀ u, HasDerivAt pL (pL' u) u)
    (hdR : ∀ u, HasDerivAt pR (pR' u) u)
    (hm1 : pL' (1 / 4) = pR' (1 / 4))
    (hm2 : pL' (-(1 / 4)) = pR' (3 / 4)) :
    ∀ t, HasDerivAt f (f' t) t := by
  have hmain : ∀ u ∈ Ico (-(1 / 4 : ℝ)) (3 / 4), HasDerivAt f (f' u) u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hgt1
    ·
      have hleft : HasDerivWithinAt f (f' (-(1 / 4))) (Iic (-(1 / 4))) (-(1 / 4)) := by
        have h1 : HasDerivAt (fun s : ℝ => pR (s + 1)) (pR' (-(1 / 4 : ℝ) + 1)) (-(1 / 4 : ℝ)) := by
          simpa [Function.comp_def] using (hdR (-(1 / 4 : ℝ) + 1)).comp (-(1 / 4 : ℝ)) ((hasDerivAt_id (-(1 / 4 : ℝ))).add_const (1 : ℝ))
        have hd_eq : pR' (-(1 / 4) + 1) = f' (-(1 / 4)) := by
          rw [show (-(1 / 4 : ℝ)) + 1 = 3 / 4 by norm_num, ← hm2, hL' _ ⟨le_rfl, by norm_num⟩]
        rw [hd_eq] at h1
        refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (-(3 / 4 : ℝ)) < -(1 / 4) by norm_num)),
            self_mem_nhdsWithin] with s hs1 hs2
          have hs_mem : s + 1 ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [show -(3/4 : ℝ) < s from hs1], by linarith [show s ≤ -(1/4 : ℝ) from hs2]⟩
          rw [← hper s, hR _ hs_mem]
        · rw [← hper (-(1 / 4)), hR _ ⟨by norm_num, by norm_num⟩]
      have hright : HasDerivWithinAt f (f' (-(1 / 4))) (Ici (-(1 / 4))) (-(1 / 4)) := by
        have h1 := (hdL (-(1 / 4))).hasDerivWithinAt (s := Ici (-(1 / 4)))
        rw [← hL' _ ⟨le_rfl, by norm_num⟩] at h1
        refine h1.congr_of_eventuallyEq ?_ (hL _ ⟨le_rfl, by norm_num⟩)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (-(1 / 4 : ℝ)) < 1 / 4 by norm_num)),
          self_mem_nhdsWithin] with s hs1 hs2
        exact hL s ⟨hs2, (show s < 1 / 4 from hs1).le⟩
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · rcases lt_trichotomy u (1 / 4) with hlt | rfl | hgt
      · have h1 := hdL u
        rw [← hL' u ⟨hgt1.le, hlt.le⟩] at h1
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt1, hlt⟩] with s hs
        exact hL s ⟨hs.1.le, hs.2.le⟩
      ·
        have hleft : HasDerivWithinAt f (f' (1 / 4)) (Iic (1 / 4)) (1 / 4) := by
          have h1 := (hdL (1 / 4)).hasDerivWithinAt (s := Iic (1 / 4))
          rw [← hL' _ ⟨by norm_num, le_rfl⟩] at h1
          refine h1.congr_of_eventuallyEq ?_ (hL _ ⟨by norm_num, le_rfl⟩)
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (-(1 / 4 : ℝ)) < 1 / 4 by norm_num)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact hL s ⟨(show -(1/4 : ℝ) < s from hs1).le, hs2⟩
        have hright : HasDerivWithinAt f (f' (1 / 4)) (Ici (1 / 4)) (1 / 4) := by
          have h1 := (hdR (1 / 4)).hasDerivWithinAt (s := Ici (1 / 4))
          rw [← hm1, ← hL' _ ⟨by norm_num, le_rfl⟩] at h1
          refine h1.congr_of_eventuallyEq ?_ (hR _ ⟨le_rfl, by norm_num⟩)
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (1 / 4 : ℝ) < 3 / 4 by norm_num)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact hR s ⟨hs2, (show s < 3 / 4 from hs1).le⟩
        have hunion := hleft.union hright
        rw [Iic_union_Ici] at hunion
        exact hasDerivWithinAt_univ.mp hunion
      · have h1 := hdR u
        rw [← hR' u ⟨hgt.le, hu.2.le⟩] at h1
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hu.2⟩] with s hs
        exact hR s ⟨hs.1.le, hs.2.le⟩
  intro t
  let k : ℤ := ⌊t + 1 / 4⌋
  let u : ℝ := z_0 t
  have htu : t = u + (k : ℝ) := z_1 t
  have hu_mem : u ∈ Ico (-(1 / 4 : ℝ)) (3 / 4) := ⟨z_v t, z_u t⟩
  have hsub : t - (k : ℝ) = u := by linarith
  have hmain_t : HasDerivAt f (f' (t - (k : ℝ))) (t - (k : ℝ)) := by rw [hsub]; exact hmain u hu_mem
  have h1 := hmain_t.comp t ((hasDerivAt_id t).sub_const (k : ℝ))
  have hfn : (f ∘ fun x => id x - (k : ℝ)) = f := by
    ext s; simp only [Function.comp_def, id_eq]; have := z_5 hper s (-k); simpa [sub_eq_add_neg] using this
  have hft : f' t = f' u := by rw [htu]; exact z_5 hper' u k
  rw [hsub, ← hft, mul_one] at h1
  rwa [hfn] at h1
lemma x_o
    (f pL pR : ℝ → ℝ)
    (hper : ∀ t, f (t + 1) = f t)
    (hL : ∀ u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4), f u = pL u)
    (hR : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), f u = pR u)
    (hcL : Continuous pL) (hcR : Continuous pR)
    (_hm1 : pL (1 / 4) = pR (1 / 4))
    (_hm2 : pL (-(1 / 4)) = pR (3 / 4)) :
    Continuous f := by
  have hmain : ∀ u ∈ Ico (-(1 / 4 : ℝ)) (3 / 4), ContinuousAt f u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hgt1
    · have hleft : ContinuousWithinAt f (Iic (-(1 / 4))) (-(1 / 4)) := by
        have h1 : ContinuousAt (fun s => pR (s + 1)) (-(1 / 4)) :=
          (hcR.comp (continuous_id.add continuous_const)).continuousAt
        refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (-(3 / 4 : ℝ)) < -(1 / 4) by norm_num)),
            self_mem_nhdsWithin] with s hs1 hs2
          rw [← hper s, hR _ ⟨by linarith [show -(3/4 : ℝ) < s from hs1], by linarith [show s ≤ -(1/4 : ℝ) from hs2]⟩]
        · rw [← hper (-(1 / 4)), hR _ ⟨by norm_num, by norm_num⟩]
      have hright : ContinuousWithinAt f (Ici (-(1 / 4))) (-(1 / 4)) := by
        refine hcL.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hL _ ⟨le_rfl, by norm_num⟩)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (-(1 / 4 : ℝ)) < 1 / 4 by norm_num)),
          self_mem_nhdsWithin] with s hs1 hs2
        exact hL s ⟨hs2, (show s < 1 / 4 from hs1).le⟩
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hunion.continuousAt univ_mem
    · rcases lt_trichotomy u (1 / 4) with hlt | rfl | hgt
      · refine hcL.continuousAt.congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt1, hlt⟩] with s hs
        exact (hL s ⟨hs.1.le, hs.2.le⟩).symm
      · have hleft : ContinuousWithinAt f (Iic (1 / 4)) (1 / 4) := by
          refine hcL.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hL _ ⟨by norm_num, le_rfl⟩)
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (-(1 / 4 : ℝ)) < 1 / 4 by norm_num)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact hL s ⟨(show -(1/4 : ℝ) < s from hs1).le, hs2⟩
        have hright : ContinuousWithinAt f (Ici (1 / 4)) (1 / 4) := by
          refine hcR.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hR _ ⟨le_rfl, by norm_num⟩)
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (1 / 4 : ℝ) < 3 / 4 by norm_num)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact hR s ⟨hs2, (show s < 3 / 4 from hs1).le⟩
        have hunion := hleft.union hright
        rw [Iic_union_Ici] at hunion
        exact hunion.continuousAt univ_mem
      · refine hcR.continuousAt.congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hu.2⟩] with s hs
        exact (hR s ⟨hs.1.le, hs.2.le⟩).symm
  rw [continuous_iff_continuousAt]
  intro t
  let k : ℤ := ⌊t + 1 / 4⌋
  let u : ℝ := z_0 t
  have htu : t = u + (k : ℝ) := z_1 t
  have hu_mem : u ∈ Ico (-(1 / 4 : ℝ)) (3 / 4) := ⟨z_v t, z_u t⟩
  have hsub : t - (k : ℝ) = u := by linarith
  have hmain_t : ContinuousAt f (t - (k : ℝ)) := by rw [hsub]; exact hmain u hu_mem
  have h1 : ContinuousAt (f ∘ fun s : ℝ => s - (k : ℝ)) t :=
    ContinuousAt.comp (g := f) (f := fun s : ℝ => s - (k : ℝ)) hmain_t
      (continuousAt_id.sub continuousAt_const)
  have hfn : (f ∘ fun s : ℝ => s - (k : ℝ)) = f := by
    ext s; simp only [Function.comp_def]; have := z_5 hper s (-k); simpa [sub_eq_add_neg] using this
  rwa [hfn] at h1
lemma w_p {f f1 f2 f3 : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt f (f1 t) t)
    (h2 : ∀ t, HasDerivAt f1 (f2 t) t)
    (h3 : ∀ t, HasDerivAt f2 (f3 t) t)
    (hc3 : Continuous f3) :
    ContDiff ℝ 3 f ∧ ContDiff ℝ 2 f1 ∧ ContDiff ℝ 1 f2 := by
  have hc2 : ContDiff ℝ 1 f2 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (h3 t).differentiableAt, ?_⟩
    have : deriv f2 = f3 := funext fun t => (h3 t).deriv
    rwa [this]
  have hc1 : ContDiff ℝ 2 f1 := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (h2 t).differentiableAt, by simp, ?_⟩
    have : deriv f1 = f2 := funext fun t => (h2 t).deriv
    rwa [this]
  have hc0 : ContDiff ℝ 3 f := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (h1 t).differentiableAt, by simp, ?_⟩
    have : deriv f = f1 := funext fun t => (h1 t).deriv
    rwa [this]
  exact ⟨hc0, hc1, hc2⟩
def pCx (u : ℝ) : ℝ :=
  let s := 4 * (u - 1 / 2)
  (-27 * s + 35 * s ^ 3 - 21 * s ^ 5 + 5 * s ^ 7) / 32
def pCx1 (u : ℝ) : ℝ :=
  let s := 4 * (u - 1 / 2)
  1 - (35 / 8) * (1 - s ^ 2) ^ 3
def pCx2 (u : ℝ) : ℝ :=
  let s := 4 * (u - 1 / 2)
  105 * s * (1 - s ^ 2) ^ 2
def pCx3 (u : ℝ) : ℝ :=
  let s := 4 * (u - 1 / 2)
  420 * (1 - s ^ 2) * (1 - 5 * s ^ 2)
def pCy (u : ℝ) : ℝ :=
  let s := 4 * (u - 1 / 2)
  (1 / 2) * (1 - s ^ 2) ^ 4
def pCy1 (u : ℝ) : ℝ :=
  let s := 4 * (u - 1 / 2);
  (-16) * s * (1 - s ^ 2) ^ 3
def pCy2 (u : ℝ) : ℝ :=
  let s := 4 * (u - 1 / 2);
  (-64) * (1 - s ^ 2) ^ 2 * (1 - 7 * s ^ 2)
def pCy3 (u : ℝ) : ℝ :=
  let s := 4 * (u - 1 / 2)
  512 * s * (1 - s ^ 2) * (9 - 21 * s ^ 2)
lemma j_c (u : ℝ) : HasDerivAt (fun x : ℝ => 4 * (x - 1 / 2)) 4 u := by
  have h := ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).const_mul 4
  simpa using h
lemma za6 (u : ℝ) : HasDerivAt pCx (pCx1 u) u := by
  let s : ℝ := 4 * (u - 1 / 2)
  have h1 : HasDerivAt (fun t : ℝ => (-27 * t + 35 * t ^ 3 - 21 * t ^ 5 + 5 * t ^ 7) / 32)
      ((1 - (35 / 8) * (1 - s ^ 2) ^ 3) / 4) s := by
    have ha := (hasDerivAt_id s).const_mul (-27 : ℝ)
    have hb := (hasDerivAt_pow 3 s).const_mul (35 : ℝ)
    have hc := (hasDerivAt_pow 5 s).const_mul (21 : ℝ)
    have hd := (hasDerivAt_pow 7 s).const_mul (5 : ℝ)
    have hsum := (((ha.fun_add hb).fun_sub hc).fun_add hd).div_const 32
    have hdeq : (-27 * 1 + 35 * ((3 : ℕ) * s ^ (3 - 1)) - 21 * ((5 : ℕ) * s ^ (5 - 1)) +
        5 * ((7 : ℕ) * s ^ (7 - 1))) / 32 = (1 - (35 / 8) * (1 - s ^ 2) ^ 3) / 4 := by norm_num; ring
    rwa [hdeq] at hsum
  have hcomp := h1.comp u (j_c u)
  have hdeq : (1 - (35 / 8) * (1 - s ^ 2) ^ 3) / 4 * 4 = pCx1 u := by unfold pCx1; dsimp only [s]; ring
  rw [hdeq] at hcomp; exact hcomp
lemma m_m (u : ℝ) : HasDerivAt pCx1 (pCx2 u) u := by
  let s : ℝ := 4 * (u - 1 / 2)
  have h1 : HasDerivAt (fun t : ℝ => 1 - (35 / 8) * (1 - t ^ 2) ^ 3) ((105 / 4) * s * (1 - s ^ 2) ^ 2) s := by
    have hsub := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)
    have hpow := (hsub.pow 3).const_mul (35 / 8 : ℝ)
    have htot := (hasDerivAt_const s (1 : ℝ)).fun_sub hpow
    have hdeq : 0 - 35 / 8 * ((3 : ℕ) * (1 - s ^ 2) ^ (3 - 1) * (0 - (2 : ℕ) * s ^ (2 - 1))) =
        (105 / 4) * s * (1 - s ^ 2) ^ 2 := by norm_num; ring
    rwa [hdeq] at htot
  have hcomp := h1.comp u (j_c u)
  have hdeq : (105 / 4) * s * (1 - s ^ 2) ^ 2 * 4 = pCx2 u := by unfold pCx2; dsimp only [s]; ring
  rw [hdeq] at hcomp; exact hcomp
lemma m_l (u : ℝ) : HasDerivAt pCx2 (pCx3 u) u := by
  let s : ℝ := 4 * (u - 1 / 2)
  have h1 : HasDerivAt (fun t : ℝ => 105 * t * (1 - t ^ 2) ^ 2) (105 * (1 - s ^ 2) * (1 - 5 * s ^ 2)) s := by
    have ha := (hasDerivAt_id s).const_mul (105 : ℝ)
    have hb := ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).pow 2
    have htot := ha.fun_mul hb
    dsimp only [Pi.pow_apply, id_eq] at htot
    have hdeq : (105 * 1) * (1 - s ^ 2) ^ 2 + 105 * s * ((2 : ℕ) * (1 - s ^ 2) ^ (2 - 1) * (0 - (2 : ℕ) * s ^ (2 - 1))) =
        105 * (1 - s ^ 2) * (1 - 5 * s ^ 2) := by norm_num; ring
    rwa [hdeq] at htot
  have hcomp := h1.comp u (j_c u)
  have hdeq : 105 * (1 - s ^ 2) * (1 - 5 * s ^ 2) * 4 = pCx3 u := by unfold pCx3; dsimp only [s]; ring
  rw [hdeq] at hcomp; exact hcomp
lemma za5 (u : ℝ) : HasDerivAt pCy (pCy1 u) u := by
  let s : ℝ := 4 * (u - 1 / 2)
  have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (1 - t ^ 2) ^ 4) (-4 * s * (1 - s ^ 2) ^ 3) s := by
    have htot := (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).pow 4).const_mul (1 / 2 : ℝ)
    have hdeq : 1 / 2 * ((4 : ℕ) * (1 - s ^ 2) ^ (4 - 1) * (0 - (2 : ℕ) * s ^ (2 - 1))) =
        -4 * s * (1 - s ^ 2) ^ 3 := by norm_num; ring
    rwa [hdeq] at htot
  have hcomp := h1.comp u (j_c u)
  have hdeq : -4 * s * (1 - s ^ 2) ^ 3 * 4 = pCy1 u := by unfold pCy1; dsimp only [s]; ring
  rw [hdeq] at hcomp; exact hcomp
lemma m_k (u : ℝ) : HasDerivAt pCy1 (pCy2 u) u := by
  let s : ℝ := 4 * (u - 1 / 2)
  have h1 : HasDerivAt (fun t : ℝ => (-16) * t * (1 - t ^ 2) ^ 3) (-16 * (1 - s ^ 2) ^ 2 * (1 - 7 * s ^ 2)) s := by
    have ha := (hasDerivAt_id s).const_mul (-16 : ℝ)
    have hb := ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).pow 3
    have htot := ha.fun_mul hb
    dsimp only [Pi.pow_apply, id_eq] at htot
    have hdeq : (-16 * 1) * (1 - s ^ 2) ^ 3 + -16 * s * ((3 : ℕ) * (1 - s ^ 2) ^ (3 - 1) * (0 - (2 : ℕ) * s ^ (2 - 1))) =
        -16 * (1 - s ^ 2) ^ 2 * (1 - 7 * s ^ 2) := by norm_num; ring
    rwa [hdeq] at htot
  have hcomp := h1.comp u (j_c u)
  have hdeq : -16 * (1 - s ^ 2) ^ 2 * (1 - 7 * s ^ 2) * 4 = pCy2 u := by unfold pCy2; dsimp only [s]; ring
  rw [hdeq] at hcomp; exact hcomp
lemma m_j (u : ℝ) : HasDerivAt pCy2 (pCy3 u) u := by
  let s : ℝ := 4 * (u - 1 / 2)
  have h1 : HasDerivAt (fun t : ℝ => (-64) * (1 - t ^ 2) ^ 2 * (1 - 7 * t ^ 2))
      (128 * s * (1 - s ^ 2) * (9 - 21 * s ^ 2)) s := by
    have ha := (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).pow 2).const_mul (-64 : ℝ)
    have hb := (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).const_mul (7 : ℝ))
    have htot := ha.fun_mul hb
    dsimp only [Pi.pow_apply, id_eq] at htot
    have hdeq : (-64 * ((2 : ℕ) * (1 - s ^ 2) ^ (2 - 1) * (0 - (2 : ℕ) * s ^ (2 - 1)))) * (1 - 7 * s ^ 2) +
        -64 * (1 - s ^ 2) ^ 2 * (0 - 7 * ((2 : ℕ) * s ^ (2 - 1))) =
        128 * s * (1 - s ^ 2) * (9 - 21 * s ^ 2) := by norm_num; ring
    rwa [hdeq] at htot
  have hcomp := h1.comp u (j_c u)
  have hdeq : 128 * s * (1 - s ^ 2) * (9 - 21 * s ^ 2) * 4 = pCy3 u := by unfold pCy3; dsimp only [s]; ring
  rw [hdeq] at hcomp; exact hcomp
def cx1 (t : ℝ) : ℝ := let u := z_0 t; if u ≤ 1 / 4 then u else pCx u
def cx1' (t : ℝ) : ℝ := let u := z_0 t; if u ≤ 1 / 4 then 1 else pCx1 u
def cx1'' (t : ℝ) : ℝ := let u := z_0 t; if u ≤ 1 / 4 then 0 else pCx2 u
def cx1''' (t : ℝ) : ℝ := let u := z_0 t; if u ≤ 1 / 4 then 0 else pCx3 u
def cy1 (t : ℝ) : ℝ := let u := z_0 t; if u ≤ 1 / 4 then 0 else pCy u
def cy1' (t : ℝ) : ℝ := let u := z_0 t; if u ≤ 1 / 4 then 0 else pCy1 u
def cy1'' (t : ℝ) : ℝ := let u := z_0 t; if u ≤ 1 / 4 then 0 else pCy2 u
def cy1''' (t : ℝ) : ℝ := let u := z_0 t; if u ≤ 1 / 4 then 0 else pCy3 u
def Z1 (t : ℝ) : ℝ := (1 / 2) * cy1 t
def Z1' (t : ℝ) : ℝ := (1 / 2) * cy1' t
lemma j_5 (t : ℝ) : cx1 (t + 1) = cx1 t := by simp [cx1, z_d]
lemma cx1'_per (t : ℝ) : cx1' (t + 1) = cx1' t := by simp [cx1', z_d]
lemma cx1''_per (t : ℝ) : cx1'' (t + 1) = cx1'' t := by simp [cx1'', z_d]
lemma cx1'''_per (t : ℝ) : cx1''' (t + 1) = cx1''' t := by simp [cx1''', z_d]
lemma k_s (t : ℝ) : cy1 (t + 1) = cy1 t := by simp [cy1, z_d]
lemma cy1'_per (t : ℝ) : cy1' (t + 1) = cy1' t := by simp [cy1', z_d]
lemma cy1''_per (t : ℝ) : cy1'' (t + 1) = cy1'' t := by simp [cy1'', z_d]
lemma cy1'''_per (t : ℝ) : cy1''' (t + 1) = cy1''' t := by simp [cy1''', z_d]
lemma u_5 (t : ℝ) : Z1 (t + 1) = Z1 t := by simp [Z1, k_s]
lemma Z1'_per (t : ℝ) : Z1' (t + 1) = Z1' t := by simp [Z1', cy1'_per]
lemma zb8 {u : ℝ} (hu : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : cx1 u = u := by
  unfold cx1; rw [z_2 hu.1 (by linarith [hu.2]), if_pos hu.2]
lemma zbh {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) : cx1 u = pCx u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hq : z_0 (3 / 4) = -(1 / 4) := by
      have := z_d (-(1 / 4 : ℝ))
      rw [show (-(1 / 4 : ℝ)) + 1 = 3 / 4 by norm_num] at this
      rw [this, z_2 le_rfl (by norm_num)]
    unfold cx1 pCx; rw [hq, if_pos (by norm_num)]; norm_num
  · unfold cx1; rw [z_2 (by linarith [hu.1]) hlt]
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · rw [if_pos le_rfl]; unfold pCx; norm_num
    · rw [if_neg (not_le.mpr hgt)]
lemma cx1'_L {u : ℝ} (hu : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : cx1' u = 1 := by
  unfold cx1'; rw [z_2 hu.1 (by linarith [hu.2]), if_pos hu.2]
lemma cx1'_R {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) : cx1' u = pCx1 u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hq : z_0 (3 / 4) = -(1 / 4) := by
      have := z_d (-(1 / 4 : ℝ))
      rw [show (-(1 / 4 : ℝ)) + 1 = 3 / 4 by norm_num] at this
      rw [this, z_2 le_rfl (by norm_num)]
    unfold cx1' pCx1; rw [hq, if_pos (by norm_num)]; norm_num
  · unfold cx1'; rw [z_2 (by linarith [hu.1]) hlt]
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · rw [if_pos le_rfl]; unfold pCx1; norm_num
    · rw [if_neg (not_le.mpr hgt)]
lemma cx1''_L {u : ℝ} (hu : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : cx1'' u = 0 := by
  unfold cx1''; rw [z_2 hu.1 (by linarith [hu.2]), if_pos hu.2]
lemma cx1''_R {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) : cx1'' u = pCx2 u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hq : z_0 (3 / 4) = -(1 / 4) := by
      have := z_d (-(1 / 4 : ℝ))
      rw [show (-(1 / 4 : ℝ)) + 1 = 3 / 4 by norm_num] at this
      rw [this, z_2 le_rfl (by norm_num)]
    unfold cx1'' pCx2; rw [hq, if_pos (by norm_num)]; norm_num
  · unfold cx1''; rw [z_2 (by linarith [hu.1]) hlt]
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · rw [if_pos le_rfl]; unfold pCx2; norm_num
    · rw [if_neg (not_le.mpr hgt)]
lemma cx1'''_L {u : ℝ} (hu : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : cx1''' u = 0 := by
  unfold cx1'''; rw [z_2 hu.1 (by linarith [hu.2]), if_pos hu.2]
lemma cx1'''_R {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) : cx1''' u = pCx3 u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hq : z_0 (3 / 4) = -(1 / 4) := by
      have := z_d (-(1 / 4 : ℝ))
      rw [show (-(1 / 4 : ℝ)) + 1 = 3 / 4 by norm_num] at this
      rw [this, z_2 le_rfl (by norm_num)]
    unfold cx1''' pCx3; rw [hq, if_pos (by norm_num)]; norm_num
  · unfold cx1'''; rw [z_2 (by linarith [hu.1]) hlt]
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · rw [if_pos le_rfl]; unfold pCx3; norm_num
    · rw [if_neg (not_le.mpr hgt)]
lemma j_g {u : ℝ} (hu : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : cy1 u = 0 := by
  unfold cy1; rw [z_2 hu.1 (by linarith [hu.2]), if_pos hu.2]
lemma za0 {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) : cy1 u = pCy u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hq : z_0 (3 / 4) = -(1 / 4) := by
      have := z_d (-(1 / 4 : ℝ))
      rw [show (-(1 / 4 : ℝ)) + 1 = 3 / 4 by norm_num] at this
      rw [this, z_2 le_rfl (by norm_num)]
    unfold cy1 pCy; rw [hq, if_pos (by norm_num)]; norm_num
  · unfold cy1; rw [z_2 (by linarith [hu.1]) hlt]
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · rw [if_pos le_rfl]; unfold pCy; norm_num
    · rw [if_neg (not_le.mpr hgt)]
lemma cy1'_L {u : ℝ} (hu : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : cy1' u = 0 := by
  unfold cy1'; rw [z_2 hu.1 (by linarith [hu.2]), if_pos hu.2]
lemma cy1'_R {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) : cy1' u = pCy1 u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hq : z_0 (3 / 4) = -(1 / 4) := by
      have := z_d (-(1 / 4 : ℝ))
      rw [show (-(1 / 4 : ℝ)) + 1 = 3 / 4 by norm_num] at this
      rw [this, z_2 le_rfl (by norm_num)]
    unfold cy1' pCy1; rw [hq, if_pos (by norm_num)]; norm_num
  · unfold cy1'; rw [z_2 (by linarith [hu.1]) hlt]
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · rw [if_pos le_rfl]; unfold pCy1; norm_num
    · rw [if_neg (not_le.mpr hgt)]
lemma cy1''_L {u : ℝ} (hu : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : cy1'' u = 0 := by
  unfold cy1''; rw [z_2 hu.1 (by linarith [hu.2]), if_pos hu.2]
lemma cy1''_R {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) : cy1'' u = pCy2 u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hq : z_0 (3 / 4) = -(1 / 4) := by
      have := z_d (-(1 / 4 : ℝ))
      rw [show (-(1 / 4 : ℝ)) + 1 = 3 / 4 by norm_num] at this
      rw [this, z_2 le_rfl (by norm_num)]
    unfold cy1'' pCy2; rw [hq, if_pos (by norm_num)]; norm_num
  · unfold cy1''; rw [z_2 (by linarith [hu.1]) hlt]
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · rw [if_pos le_rfl]; unfold pCy2; norm_num
    · rw [if_neg (not_le.mpr hgt)]
lemma cy1'''_L {u : ℝ} (hu : u ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)) : cy1''' u = 0 := by
  unfold cy1'''; rw [z_2 hu.1 (by linarith [hu.2]), if_pos hu.2]
lemma cy1'''_R {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) : cy1''' u = pCy3 u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hq : z_0 (3 / 4) = -(1 / 4) := by
      have := z_d (-(1 / 4 : ℝ))
      rw [show (-(1 / 4 : ℝ)) + 1 = 3 / 4 by norm_num] at this
      rw [this, z_2 le_rfl (by norm_num)]
    unfold cy1''' pCy3; rw [hq, if_pos (by norm_num)]; norm_num
  · unfold cy1'''; rw [z_2 (by linarith [hu.1]) hlt]
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · rw [if_pos le_rfl]; unfold pCy3; norm_num
    · rw [if_neg (not_le.mpr hgt)]
lemma x_b (t : ℝ) : HasDerivAt cx1 (cx1' t) t :=
  z_o cx1 cx1' id (fun _ => 1) pCx pCx1
    j_5 cx1'_per (fun _ h => zb8 h) (fun _ h => zbh h)
    (fun _ h => cx1'_L h) (fun _ h => cx1'_R h)
    hasDerivAt_id za6 (by unfold pCx1; norm_num) (by unfold pCx1; norm_num) t
lemma cx1'_hasDerivAt (t : ℝ) : HasDerivAt cx1' (cx1'' t) t :=
  z_o cx1' cx1'' (fun _ => 1) (fun _ => 0) pCx1 pCx2
    cx1'_per cx1''_per (fun _ h => cx1'_L h) (fun _ h => cx1'_R h)
    (fun _ h => cx1''_L h) (fun _ h => cx1''_R h)
    (fun u => hasDerivAt_const u 1) m_m (by unfold pCx2; norm_num) (by unfold pCx2; norm_num) t
lemma cx1''_hasDerivAt (t : ℝ) : HasDerivAt cx1'' (cx1''' t) t :=
  z_o cx1'' cx1''' (fun _ => 0) (fun _ => 0) pCx2 pCx3
    cx1''_per cx1'''_per (fun _ h => cx1''_L h) (fun _ h => cx1''_R h)
    (fun _ h => cx1'''_L h) (fun _ h => cx1'''_R h)
    (fun u => hasDerivAt_const u 0) m_l (by unfold pCx3; norm_num) (by unfold pCx3; norm_num) t
lemma cx1'''_continuous : Continuous cx1''' :=
  x_o cx1''' (fun _ => 0) pCx3 cx1'''_per
    (fun _ h => cx1'''_L h) (fun _ h => cx1'''_R h) continuous_const
    (by unfold pCx3; fun_prop) (by unfold pCx3; norm_num) (by unfold pCx3; norm_num)
lemma x_r (t : ℝ) : HasDerivAt cy1 (cy1' t) t :=
  z_o cy1 cy1' (fun _ => 0) (fun _ => 0) pCy pCy1
    k_s cy1'_per (fun _ h => j_g h) (fun _ h => za0 h)
    (fun _ h => cy1'_L h) (fun _ h => cy1'_R h)
    (fun u => hasDerivAt_const u 0) za5 (by unfold pCy1; norm_num) (by unfold pCy1; norm_num) t
lemma cy1'_hasDerivAt (t : ℝ) : HasDerivAt cy1' (cy1'' t) t :=
  z_o cy1' cy1'' (fun _ => 0) (fun _ => 0) pCy1 pCy2
    cy1'_per cy1''_per (fun _ h => cy1'_L h) (fun _ h => cy1'_R h)
    (fun _ h => cy1''_L h) (fun _ h => cy1''_R h)
    (fun u => hasDerivAt_const u 0) m_k (by unfold pCy2; norm_num) (by unfold pCy2; norm_num) t
lemma cy1''_hasDerivAt (t : ℝ) : HasDerivAt cy1'' (cy1''' t) t :=
  z_o cy1'' cy1''' (fun _ => 0) (fun _ => 0) pCy2 pCy3
    cy1''_per cy1'''_per (fun _ h => cy1''_L h) (fun _ h => cy1''_R h)
    (fun _ h => cy1'''_L h) (fun _ h => cy1'''_R h)
    (fun u => hasDerivAt_const u 0) m_j (by unfold pCy3; norm_num) (by unfold pCy3; norm_num) t
lemma cy1'''_continuous : Continuous cy1''' :=
  x_o cy1''' (fun _ => 0) pCy3 cy1'''_per
    (fun _ h => cy1'''_L h) (fun _ h => cy1'''_R h) continuous_const
    (by unfold pCy3; fun_prop) (by unfold pCy3; norm_num) (by unfold pCy3; norm_num)
lemma u_u : ContDiff ℝ 3 cx1 ∧ ContDiff ℝ 2 cx1' ∧ ContDiff ℝ 1 cx1'' :=
  w_p x_b cx1'_hasDerivAt cx1''_hasDerivAt cx1'''_continuous
lemma w_o : ContDiff ℝ 3 cy1 ∧ ContDiff ℝ 2 cy1' ∧ ContDiff ℝ 1 cy1'' :=
  w_p x_r cy1'_hasDerivAt cy1''_hasDerivAt cy1'''_continuous
lemma zaq (t : ℝ) : HasDerivAt Z1 (Z1' t) t :=
  (x_r t).const_mul (1 / 2)
lemma zb9 : ContDiff ℝ 3 Z1 := contDiff_const.mul w_o.1
lemma Z1'_contDiff : ContDiff ℝ 2 Z1' := contDiff_const.mul w_o.2.1
lemma u_b (u : ℝ) :
    let s := 4 * (u - 1 / 2)
    let v := 1 - s ^ 2
    pCx u = -s * (8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3) / 32 := by
  unfold pCx; ring
lemma w_0 {s : ℝ} (hs : |s| ≤ 1) : |s| * (1 - s ^ 2) ≤ 1 / 2 := by
  have h0 : 0 ≤ |s| := abs_nonneg s
  have h1 : |s| * (1 - |s|) ≤ 1 / 4 := by nlinarith [sq_nonneg (|s| - 1 / 2)]
  have h2 : 1 - s ^ 2 = (1 - |s|) * (1 + |s|) := by rw [← sq_abs s]; ring
  rw [h2]
  have h3 : 1 + |s| ≤ 2 := by linarith
  have h4 : 0 ≤ |s| * (1 - |s|) := mul_nonneg h0 (by linarith)
  nlinarith
lemma zbi (t : ℝ) : |cx1 t| ≤ 9 / 16 := by
  unfold cx1; dsimp only
  set u := z_0 t
  have hu1 : -(1 / 4 : ℝ) ≤ u := z_v t
  have hu2 : u < 3 / 4 := z_u t
  split_ifs with h
  · rw [abs_le]; constructor <;> linarith
  · push Not at h
    let s := 4 * (u - 1 / 2)
    let v := 1 - s ^ 2
    have hs : |s| ≤ 1 := by rw [abs_le]; constructor <;> dsimp only [s] <;> linarith
    have hv0 : 0 ≤ v := by
      dsimp only [v]; have : s ^ 2 ≤ 1 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
      linarith
    have hv1 : v ≤ 1 := by dsimp only [v]; nlinarith [sq_nonneg s]
    have hfac : pCx u = -s * (8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3) / 32 := u_b u
    rw [hfac, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32), abs_mul, abs_neg]
    have hpos : 0 ≤ 8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3 := by positivity
    rw [abs_of_nonneg hpos]
    have hsv : |s| * v ≤ 1 / 2 := w_0 hs
    have hv2 : v ^ 2 ≤ 1 := by nlinarith
    have hsplit : |s| * (8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3) =
        8 * |s| + (|s| * v) * (8 + 6 * v + 5 * v ^ 2) := by ring
    rw [hsplit]
    have hbound : 8 + 6 * v + 5 * v ^ 2 ≤ 19 := by nlinarith
    nlinarith [mul_nonneg (abs_nonneg s) hv0]
lemma k_t (t : ℝ) : 0 ≤ cy1 t := by
  unfold cy1; dsimp only; split_ifs; exact le_rfl; unfold pCy; positivity
lemma m_y (t : ℝ) : cy1 t ≤ 1 / 2 := by
  unfold cy1; dsimp only
  set u := z_0 t
  have hu1 : -(1 / 4 : ℝ) ≤ u := z_v t
  have hu2 : u < 3 / 4 := z_u t
  split_ifs with h
  · norm_num
  · push Not at h
    unfold pCy; dsimp only
    set s := 4 * (u - 1 / 2)
    have hv0 : 0 ≤ 1 - s ^ 2 := by nlinarith [show -1 ≤ s by dsimp only [s]; linarith, show s ≤ 1 by dsimp only [s]; linarith]
    have hv1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have hpow : (1 - s ^ 2) ^ 4 ≤ 1 := by
      have h2 : (1 - s ^ 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (1 - s ^ 2)]
    linarith
lemma za1 (t : ℝ) : 0 ≤ Z1 t := mul_nonneg (by norm_num) (k_t t)
lemma zap (t : ℝ) : Z1 t ≤ 1 / 4 := by unfold Z1; linarith [m_y t]
lemma v_y'_le (t : ℝ) : |cx1' t| ≤ 4 := by
  unfold cx1'; dsimp only
  set u := z_0 t
  have hu1 : -(1 / 4 : ℝ) ≤ u := z_v t
  have hu2 : u < 3 / 4 := z_u t
  split_ifs with h
  · norm_num
  · push Not at h
    unfold pCx1; dsimp only
    set s := 4 * (u - 1 / 2)
    have hv0 : 0 ≤ 1 - s ^ 2 := by nlinarith [show -1 ≤ s by dsimp only [s]; linarith, show s ≤ 1 by dsimp only [s]; linarith]
    have hv1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have hpow0 : 0 ≤ (1 - s ^ 2) ^ 3 := pow_nonneg hv0 3
    have hpow1 : (1 - s ^ 2) ^ 3 ≤ 1 := by
      have h2 : (1 - s ^ 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    rw [abs_le]; constructor <;> linarith
lemma v_x'_le (t : ℝ) : |cy1' t| ≤ 8 := by
  unfold cy1'; dsimp only
  set u := z_0 t
  have hu1 : -(1 / 4 : ℝ) ≤ u := z_v t
  have hu2 : u < 3 / 4 := z_u t
  split_ifs with h
  · norm_num
  · push Not at h
    unfold pCy1; dsimp only
    set s := 4 * (u - 1 / 2)
    have hs : |s| ≤ 1 := by rw [abs_le]; constructor <;> dsimp only [s] <;> linarith
    have hv0 : 0 ≤ 1 - s ^ 2 := by
      have : s ^ 2 ≤ 1 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
      linarith
    have hv1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have hsv := w_0 hs
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 16),
      abs_of_nonneg (pow_nonneg hv0 3)]
    have hpow : (1 - s ^ 2) ^ 2 ≤ 1 := by nlinarith
    have heq : 16 * |s| * (1 - s ^ 2) ^ 3 = 16 * (|s| * (1 - s ^ 2)) * (1 - s ^ 2) ^ 2 := by ring
    rw [heq]
    nlinarith [mul_nonneg (abs_nonneg s) hv0, sq_nonneg (1 - s ^ 2)]
lemma v_y''_le (t : ℝ) : |cx1'' t| ≤ 55 := by
  unfold cx1''; dsimp only
  set u := z_0 t
  have hu1 : -(1 / 4 : ℝ) ≤ u := z_v t
  have hu2 : u < 3 / 4 := z_u t
  split_ifs with h
  · norm_num
  · push Not at h
    unfold pCx2; dsimp only
    set s := 4 * (u - 1 / 2)
    have hs : |s| ≤ 1 := by rw [abs_le]; constructor <;> dsimp only [s] <;> linarith
    have hv0 : 0 ≤ 1 - s ^ 2 := by
      have : s ^ 2 ≤ 1 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
      linarith
    have hv1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have hsv := w_0 hs
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105),
      show |(1 - s ^ 2) ^ 2| = (1 - s ^ 2) ^ 2 from abs_of_nonneg (sq_nonneg _)]
    have heq : 105 * |s| * (1 - s ^ 2) ^ 2 = 105 * (|s| * (1 - s ^ 2)) * (1 - s ^ 2) := by ring
    rw [heq]
    nlinarith [mul_nonneg (abs_nonneg s) hv0]
lemma v_x''_le (t : ℝ) : |cy1'' t| ≤ 128 := by
  unfold cy1''; dsimp only
  set u := z_0 t
  have hu1 : -(1 / 4 : ℝ) ≤ u := z_v t
  have hu2 : u < 3 / 4 := z_u t
  split_ifs with h
  · norm_num
  · push Not at h
    unfold pCy2; dsimp only
    set s := 4 * (u - 1 / 2)
    have hv0 : 0 ≤ 1 - s ^ 2 := by nlinarith [show -1 ≤ s by dsimp only [s]; linarith, show s ≤ 1 by dsimp only [s]; linarith]
    have hv1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have hq : |(1 - s ^ 2) * (1 - 7 * s ^ 2)| ≤ 2 := by
      have heq : (1 - s ^ 2) * (1 - 7 * s ^ 2) = (1 - s ^ 2) * (7 * (1 - s ^ 2) - 6) := by ring
      rw [heq, abs_le]
      set v := 1 - s ^ 2
      constructor
      · nlinarith [sq_nonneg (7 * v - 3)]
      · nlinarith [sq_nonneg v]
    have hsplit : -64 * (1 - s ^ 2) ^ 2 * (1 - 7 * s ^ 2) =
        -64 * (1 - s ^ 2) * ((1 - s ^ 2) * (1 - 7 * s ^ 2)) := by ring
    rw [hsplit, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_of_nonneg hv0]
    nlinarith [abs_nonneg ((1 - s ^ 2) * (1 - 7 * s ^ 2))]
lemma j_v (t : ℝ) : 1 / 4 ≤ cx1' t ^ 2 + cy1' t ^ 2 := by
  unfold cx1' cy1'; dsimp only
  set u := z_0 t
  have hu1 : -(1 / 4 : ℝ) ≤ u := z_v t
  have hu2 : u < 3 / 4 := z_u t
  split_ifs with h
  · norm_num
  · push Not at h
    unfold pCx1 pCy1; dsimp only
    set s := 4 * (u - 1 / 2)
    set v := 1 - s ^ 2
    have hv0 : 0 ≤ v := by dsimp only [v]; nlinarith [show -1 ≤ s by dsimp only [s]; linarith, show s ≤ 1 by dsimp only [s]; linarith]
    have hv1 : v ≤ 1 := by dsimp only [v]; nlinarith [sq_nonneg s]
    by_cases h1 : v ≤ 2 / 5
    · have hv3 : v ^ 3 ≤ (2 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hv0 h1 3
      have hcx : 1 / 2 ≤ 1 - 35 / 8 * v ^ 3 := by norm_num at hv3; linarith
      nlinarith [sq_nonneg (-16 * s * v ^ 3)]
    · by_cases h2 : 3 / 4 ≤ v
      · have hv3 : (3 / 4 : ℝ) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
        have hcx : 1 - 35 / 8 * v ^ 3 ≤ -(1 / 2) := by norm_num at hv3; linarith
        nlinarith [sq_nonneg (-16 * s * v ^ 3)]
      · push Not at h1 h2
        have hs2 : 1 / 4 ≤ s ^ 2 := by dsimp only [v] at h2; linarith
        have hv6 : (2 / 5 : ℝ) ^ 6 ≤ v ^ 6 := pow_le_pow_left₀ (by norm_num) h1.le 6
        have hcy2 : (-16 * s * v ^ 3) ^ 2 = 256 * s ^ 2 * v ^ 6 := by ring
        rw [hcy2]
        have hmul : 256 * (1 / 4 : ℝ) * (2 / 5 : ℝ) ^ 6 ≤ 256 * s ^ 2 * v ^ 6 := by
          have ha : 0 ≤ (2 / 5 : ℝ) ^ 6 := by positivity
          nlinarith [pow_nonneg hv0 6]
        have hnum : (1 / 4 : ℝ) ≤ 256 * (1 / 4 : ℝ) * (2 / 5 : ℝ) ^ 6 := by norm_num
        nlinarith [sq_nonneg (1 - 35 / 8 * v ^ 3)]
lemma cx1'_ge_half_on_bot {u : ℝ} (h1 : -(5 / 16 : ℝ) ≤ u) (h2 : u ≤ 5 / 16) :
    1 / 2 ≤ cx1' u := by
  by_cases hA : -(1 / 4 : ℝ) ≤ u ∧ u ≤ 1 / 4
  · rw [cx1'_L hA]; norm_num
  · by_cases hB : 1 / 4 ≤ u
    · rw [cx1'_R ⟨hB, by linarith⟩]
      unfold pCx1
      set s := 4 * (u - 1 / 2)
      have hs1 : -1 ≤ s := by dsimp only [s]; linarith
      have hs2 : s ≤ -(3 / 4) := by dsimp only [s]; linarith
      have hv0 : 0 ≤ 1 - s ^ 2 := by nlinarith
      have hv : 1 - s ^ 2 ≤ 7 / 16 := by nlinarith
      have hv3 : (1 - s ^ 2) ^ 3 ≤ (7 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ hv0 hv 3
      norm_num at hv3; linarith
    · have hu_lt : u < -(1 / 4) := by
        by_contra hge; exact hA ⟨not_lt.mp hge, le_of_not_ge hB⟩
      rw [← cx1'_per u, cx1'_R ⟨by linarith, by linarith⟩]
      unfold pCx1
      set s := 4 * (u + 1 - 1 / 2)
      have hs1 : 3 / 4 ≤ s := by dsimp only [s]; linarith
      have hs2 : s ≤ 1 := by dsimp only [s]; linarith
      have hv0 : 0 ≤ 1 - s ^ 2 := by nlinarith
      have hv : 1 - s ^ 2 ≤ 7 / 16 := by nlinarith
      have hv3 : (1 - s ^ 2) ^ 3 ≤ (7 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ hv0 hv 3
      norm_num at hv3; linarith
lemma cy1'_ge_on_right {u : ℝ} (h1 : 9 / 32 ≤ u) (h2 : u ≤ 15 / 32) :
    1 / 10 ≤ cy1' u := by
  rw [cy1'_R ⟨by linarith, by linarith⟩]
  unfold pCy1; dsimp only
  set s := 4 * (u - 1 / 2)
  have hs1 : -(7 / 8 : ℝ) ≤ s := by dsimp only [s]; linarith
  have hs2 : s ≤ -(1 / 8 : ℝ) := by dsimp only [s]; linarith
  by_cases hmid : s ≤ -(1 / 2 : ℝ)
  · have hv : 15 / 64 ≤ 1 - s ^ 2 := by nlinarith
    have hv3 : (15 / 64 : ℝ) ^ 3 ≤ (1 - s ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hv 3
    have hmul : 16 * (1 / 2 : ℝ) * (15 / 64 : ℝ) ^ 3 ≤ -16 * s * (1 - s ^ 2) ^ 3 := by
      have : 0 ≤ (1 - s ^ 2) ^ 3 := by linarith [show (0 : ℝ) ≤ (15 / 64) ^ 3 by norm_num]
      nlinarith
    norm_num at hmul; linarith
  · push Not at hmid
    have hv : 3 / 4 ≤ 1 - s ^ 2 := by nlinarith
    have hv3 : (3 / 4 : ℝ) ^ 3 ≤ (1 - s ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hv 3
    have hmul : 16 * (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ 3 ≤ -16 * s * (1 - s ^ 2) ^ 3 := by
      have : 0 ≤ (1 - s ^ 2) ^ 3 := by linarith [show (0 : ℝ) ≤ (3 / 4) ^ 3 by norm_num]
      nlinarith
    norm_num at hmul; linarith
lemma cx1'_le_on_top {u : ℝ} (h1 : 7 / 16 ≤ u) (h2 : u ≤ 9 / 16) :
    cx1' u ≤ -2 := by
  rw [cx1'_R ⟨by linarith, by linarith⟩]
  unfold pCx1
  set s := 4 * (u - 1 / 2)
  have hs1 : -(1 / 4 : ℝ) ≤ s := by dsimp only [s]; linarith
  have hs2 : s ≤ 1 / 4 := by dsimp only [s]; linarith
  have hv : 15 / 16 ≤ 1 - s ^ 2 := by nlinarith
  have hv3 : (15 / 16 : ℝ) ^ 3 ≤ (1 - s ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hv 3
  norm_num at hv3; linarith
lemma cy1'_le_on_left {u : ℝ} (h1 : 17 / 32 ≤ u) (h2 : u ≤ 23 / 32) :
    cy1' u ≤ -(1 / 10) := by
  rw [cy1'_R ⟨by linarith, by linarith⟩]
  unfold pCy1; dsimp only
  set s := 4 * (u - 1 / 2)
  have hs1 : 1 / 8 ≤ s := by dsimp only [s]; linarith
  have hs2 : s ≤ 7 / 8 := by dsimp only [s]; linarith
  by_cases hmid : 1 / 2 ≤ s
  · have hv : 15 / 64 ≤ 1 - s ^ 2 := by nlinarith
    have hv3 : (15 / 64 : ℝ) ^ 3 ≤ (1 - s ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hv 3
    have hmul : 16 * (1 / 2 : ℝ) * (15 / 64 : ℝ) ^ 3 ≤ 16 * s * (1 - s ^ 2) ^ 3 := by
      have : 0 ≤ (1 - s ^ 2) ^ 3 := by linarith [show (0 : ℝ) ≤ (15 / 64) ^ 3 by norm_num]
      nlinarith
    norm_num at hmul; linarith
  · push Not at hmid
    have hv : 3 / 4 ≤ 1 - s ^ 2 := by nlinarith
    have hv3 : (3 / 4 : ℝ) ^ 3 ≤ (1 - s ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hv 3
    have hmul : 16 * (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ 3 ≤ 16 * s * (1 - s ^ 2) ^ 3 := by
      have : 0 ≤ (1 - s ^ 2) ^ 3 := by linarith [show (0 : ℝ) ≤ (3 / 4) ^ 3 by norm_num]
      nlinarith
    norm_num at hmul; linarith
lemma m_z {u : ℝ} (h1 : -(1 / 4 : ℝ) ≤ u) (h2 : u < 9 / 32) :
    cy1 u ≤ 1 / 100 := by
  by_cases hA : u ≤ 1 / 4
  · rw [j_g ⟨h1, hA⟩]; norm_num
  · rw [za0 ⟨le_of_not_ge hA, by linarith⟩]; unfold pCy
    set s := 4 * (u - 1 / 2)
    have hv0 : 0 ≤ 1 - s ^ 2 := by nlinarith [show -1 ≤ s by dsimp only [s]; linarith, show s ≤ 1 by dsimp only [s]; linarith]
    have hv : 1 - s ^ 2 ≤ 15 / 64 := by nlinarith [show s ≤ -(7 / 8 : ℝ) by dsimp only [s]; linarith]
    have hv4 : (1 - s ^ 2) ^ 4 ≤ (15 / 64 : ℝ) ^ 4 := pow_le_pow_left₀ hv0 hv 4
    norm_num at hv4; linarith
lemma m_c {u : ℝ} (h1 : 23 / 32 < u) (h2 : u < 3 / 4) :
    cy1 u ≤ 1 / 100 := by
  rw [za0 ⟨by linarith, h2.le⟩]; unfold pCy
  set s := 4 * (u - 1 / 2)
  have hv0 : 0 ≤ 1 - s ^ 2 := by nlinarith [show -1 ≤ s by dsimp only [s]; linarith, show s ≤ 1 by dsimp only [s]; linarith]
  have hv : 1 - s ^ 2 ≤ 15 / 64 := by nlinarith [show (7 / 8 : ℝ) ≤ s by dsimp only [s]; linarith]
  have hv4 : (1 - s ^ 2) ^ 4 ≤ (15 / 64 : ℝ) ^ 4 := pow_le_pow_left₀ hv0 hv 4
  norm_num at hv4; linarith
lemma zaf {u : ℝ} (h1 : 5 / 16 ≤ u) (h2 : u ≤ 11 / 16) :
    1 / 60 ≤ cy1 u := by
  rw [za0 ⟨by linarith, by linarith⟩]; unfold pCy
  set s := 4 * (u - 1 / 2)
  have hv : 7 / 16 ≤ 1 - s ^ 2 := by nlinarith [show -(3 / 4 : ℝ) ≤ s by dsimp only [s]; linarith, show s ≤ 3 / 4 by dsimp only [s]; linarith]
  have hv4 : (7 / 16 : ℝ) ^ 4 ≤ (1 - s ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hv 4
  norm_num at hv4; linarith
lemma j_t {u : ℝ} (h1 : 15 / 32 ≤ u) (h2 : u ≤ 17 / 32) :
    9 / 20 ≤ cy1 u := by
  rw [za0 ⟨by linarith, by linarith⟩]; unfold pCy
  set s := 4 * (u - 1 / 2)
  have hv : 63 / 64 ≤ 1 - s ^ 2 := by nlinarith [show -(1 / 8 : ℝ) ≤ s by dsimp only [s]; linarith, show s ≤ 1 / 8 by dsimp only [s]; linarith]
  have hv4 : (63 / 64 : ℝ) ^ 4 ≤ (1 - s ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hv 4
  norm_num at hv4; linarith
lemma k_u {u : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 7 / 16) :
    cy1 u ≤ 2 / 5 := by
  rw [za0 ⟨h1, by linarith⟩]; unfold pCy
  set s := 4 * (u - 1 / 2)
  have hv0 : 0 ≤ 1 - s ^ 2 := by nlinarith [show -1 ≤ s by dsimp only [s]; linarith, show s ≤ 1 by dsimp only [s]; linarith]
  have hv : 1 - s ^ 2 ≤ 15 / 16 := by nlinarith [show s ≤ -(1 / 4 : ℝ) by dsimp only [s]; linarith]
  have hv4 : (1 - s ^ 2) ^ 4 ≤ (15 / 16 : ℝ) ^ 4 := pow_le_pow_left₀ hv0 hv 4
  norm_num at hv4; linarith
lemma m_d {u : ℝ} (h1 : 9 / 16 ≤ u) (h2 : u ≤ 3 / 4) :
    cy1 u ≤ 2 / 5 := by
  rw [za0 ⟨by linarith, h2⟩]; unfold pCy
  set s := 4 * (u - 1 / 2)
  have hv0 : 0 ≤ 1 - s ^ 2 := by nlinarith [show -1 ≤ s by dsimp only [s]; linarith, show s ≤ 1 by dsimp only [s]; linarith]
  have hv : 1 - s ^ 2 ≤ 15 / 16 := by nlinarith [show (1 / 4 : ℝ) ≤ s by dsimp only [s]; linarith]
  have hv4 : (1 - s ^ 2) ^ 4 ≤ (15 / 16 : ℝ) ^ 4 := pow_le_pow_left₀ hv0 hv 4
  norm_num at hv4; linarith
lemma u_l {u : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u < 1 / 2) :
    0 < cx1 u := by
  rw [zbh ⟨h1, by linarith⟩, u_b]
  set s := 4 * (u - 1 / 2)
  set v := 1 - s ^ 2
  have hs_neg : s < 0 := by dsimp only [s]; linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; nlinarith [show -1 ≤ s by dsimp only [s]; linarith]
  have h8 : 0 < 8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3 := by positivity
  have hnum : 0 < -s * (8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3) := mul_pos (by linarith) h8
  linarith
lemma u_m {u : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 7 / 16) :
    1 / 16 ≤ cx1 u := by
  rw [zbh ⟨h1, by linarith⟩, u_b]
  set s := 4 * (u - 1 / 2)
  set v := 1 - s ^ 2
  have hs : s ≤ -(1 / 4 : ℝ) := by dsimp only [s]; linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; nlinarith [show -1 ≤ s by dsimp only [s]; linarith]
  have h8 : 8 ≤ 8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3 := by nlinarith [pow_nonneg hv0 2, pow_nonneg hv0 3]
  have hnum : 2 ≤ -s * (8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3) := by nlinarith
  linarith
lemma v_3 {u : ℝ} (h1 : 9 / 16 ≤ u) (h2 : u ≤ 3 / 4) :
    cx1 u ≤ -(1 / 16) := by
  rw [zbh ⟨by linarith, h2⟩, u_b]
  set s := 4 * (u - 1 / 2)
  set v := 1 - s ^ 2
  have hs : 1 / 4 ≤ s := by dsimp only [s]; linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; nlinarith [show s ≤ 1 by dsimp only [s]; linarith]
  have h8 : 8 ≤ 8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3 := by nlinarith [pow_nonneg hv0 2, pow_nonneg hv0 3]
  have hnum : 2 ≤ s * (8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3) := by nlinarith
  linarith
lemma w_b {u : ℝ} (h1 : 1 / 2 ≤ u) (h2 : u ≤ 3 / 4) :
    cx1 u ≤ 0 := by
  rw [zbh ⟨by linarith, h2⟩, u_b]
  set s := 4 * (u - 1 / 2)
  set v := 1 - s ^ 2
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hv0 : 0 ≤ v := by dsimp only [v]; nlinarith [show s ≤ 1 by dsimp only [s]; linarith]
  have h8 : 0 ≤ 8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3 := by positivity
  have hnum : 0 ≤ s * (8 + 8 * v + 6 * v ^ 2 + 5 * v ^ 3) := mul_nonneg hs h8
  linarith
lemma x_x {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    {a b c : ℝ} (hab : a < b) (hge : ∀ t ∈ Ioo a b, c ≤ f' t) :
    c * (b - a) ≤ f b - f a := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hab
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  rw [(hd ξ).deriv] at hslope
  have h1 := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope
  nlinarith [hge ξ hξ]
lemma j_1 {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    {a b c : ℝ} (hab : a < b) (hle : ∀ t ∈ Ioo a b, f' t ≤ c) :
    f b - f a ≤ c * (b - a) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hab
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  rw [(hd ξ).deriv] at hslope
  have h1 := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope
  nlinarith [hle ξ hξ]
lemma u_4 {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Ico (-(1 / 4 : ℝ)) (3 / 4)) (hu₂ : u₂ ∈ Ico (-(1 / 4 : ℝ)) (3 / 4))
    (hlt : u₁ < u₂) (hd1 : 1 / 10000 ≤ u₂ - u₁) (hd2 : 1 / 10000 ≤ 1 - (u₂ - u₁)) :
    1 / 100000 ≤ |cx1 u₁ - cx1 u₂| + |cy1 u₁ - cy1 u₂| := by
  by_cases hBot : (u₁ ≤ 5 / 16 ∨ 11 / 16 ≤ u₁) ∧ (u₂ ≤ 5 / 16 ∨ 11 / 16 ≤ u₂)
  · rcases hBot.1 with h1 | h1 <;> rcases hBot.2 with h2 | h2
    · have hm := x_x x_b hlt fun t ht =>
        cx1'_ge_half_on_bot (by linarith [hu₁.1, ht.1]) (by linarith [ht.2])
      have : |cx1 u₁ - cx1 u₂| ≥ cx1 u₂ - cx1 u₁ := by rw [abs_sub_comm]; exact le_abs_self _
      linarith [abs_nonneg (cy1 u₁ - cy1 u₂)]
    ·
      have hlt' : u₂ - 1 < u₁ := by linarith [hu₁.1, hu₂.2]
      have hm := x_x x_b hlt' fun t ht =>
        cx1'_ge_half_on_bot (by linarith [ht.1]) (by linarith [ht.2])
      have hper : cx1 (u₂ - 1) = cx1 u₂ := by
        have := j_5 (u₂ - 1); rw [sub_add_cancel] at this; exact this.symm
      rw [hper] at hm
      have : |cx1 u₁ - cx1 u₂| ≥ cx1 u₁ - cx1 u₂ := le_abs_self _
      linarith [abs_nonneg (cy1 u₁ - cy1 u₂)]
    · linarith
    · have hm := x_x x_b (show u₁ - 1 < u₂ - 1 by linarith) fun t ht =>
        cx1'_ge_half_on_bot (by linarith [ht.1]) (by linarith [hu₂.2, ht.2])
      have hp1 : cx1 (u₁ - 1) = cx1 u₁ := by have := j_5 (u₁ - 1); rw [sub_add_cancel] at this; exact this.symm
      have hp2 : cx1 (u₂ - 1) = cx1 u₂ := by have := j_5 (u₂ - 1); rw [sub_add_cancel] at this; exact this.symm
      rw [hp1, hp2] at hm
      have : |cx1 u₁ - cx1 u₂| ≥ cx1 u₂ - cx1 u₁ := by rw [abs_sub_comm]; exact le_abs_self _
      linarith [abs_nonneg (cy1 u₁ - cy1 u₂)]
  · by_cases hR : 9 / 32 ≤ u₁ ∧ u₂ ≤ 15 / 32
    · have hm := x_x x_r hlt fun t ht =>
        cy1'_ge_on_right (by linarith [hR.1, ht.1]) (by linarith [hR.2, ht.2])
      have : |cy1 u₁ - cy1 u₂| ≥ cy1 u₂ - cy1 u₁ := by rw [abs_sub_comm]; exact le_abs_self _
      linarith [abs_nonneg (cx1 u₁ - cx1 u₂)]
    · by_cases hT : 7 / 16 ≤ u₁ ∧ u₂ ≤ 9 / 16
      · have hm := j_1 x_b hlt fun t ht =>
          cx1'_le_on_top (by linarith [hT.1, ht.1]) (by linarith [hT.2, ht.2])
        have : |cx1 u₁ - cx1 u₂| ≥ cx1 u₁ - cx1 u₂ := le_abs_self _
        linarith [abs_nonneg (cy1 u₁ - cy1 u₂)]
      · by_cases hL : 17 / 32 ≤ u₁ ∧ u₂ ≤ 23 / 32
        · have hm := j_1 x_r hlt fun t ht =>
            cy1'_le_on_left (by linarith [hL.1, ht.1]) (by linarith [hL.2, ht.2])
          have : |cy1 u₁ - cy1 u₂| ≥ cy1 u₁ - cy1 u₂ := le_abs_self _
          linarith [abs_nonneg (cx1 u₁ - cx1 u₂)]
        · by_cases hu1a : u₁ < 9 / 32
          · have hu2_mid : 5 / 16 < u₂ ∧ u₂ < 11 / 16 := by
              by_contra hc; exact hBot ⟨Or.inl (by linarith), by
                by_contra hc2; push Not at hc2; exact hc ⟨hc2.1, hc2.2⟩⟩
            have ha := m_z hu₁.1 hu1a
            have hb := zaf hu2_mid.1.le hu2_mid.2.le
            have : |cy1 u₁ - cy1 u₂| ≥ cy1 u₂ - cy1 u₁ := by rw [abs_sub_comm]; exact le_abs_self _
            linarith [abs_nonneg (cx1 u₁ - cx1 u₂)]
          · push Not at hu1a
            by_cases hu1b : u₁ < 7 / 16
            · have hu2_gt : 15 / 32 < u₂ := by by_contra hc; exact hR ⟨hu1a, not_lt.mp hc⟩
              by_cases hu2_cap : u₂ ≤ 17 / 32
              · have ha := k_u (by linarith) hu1b.le
                have hb := j_t hu2_gt.le hu2_cap
                have : |cy1 u₁ - cy1 u₂| ≥ cy1 u₂ - cy1 u₁ := by rw [abs_sub_comm]; exact le_abs_self _
                linarith [abs_nonneg (cx1 u₁ - cx1 u₂)]
              · push Not at hu2_cap
                have ha := u_m (by linarith) hu1b.le
                have hb := w_b (by linarith) hu₂.2.le
                have : |cx1 u₁ - cx1 u₂| ≥ cx1 u₁ - cx1 u₂ := le_abs_self _
                linarith [abs_nonneg (cy1 u₁ - cy1 u₂)]
            · push Not at hu1b
              by_cases hu1c : u₁ < 17 / 32
              · have hu2_gt : 9 / 16 < u₂ := by by_contra hc; exact hT ⟨hu1b, not_lt.mp hc⟩
                by_cases hu1_half : u₁ < 1 / 2
                · have ha := u_l (by linarith) hu1_half
                  have hb := v_3 hu2_gt.le hu₂.2.le
                  have : |cx1 u₁ - cx1 u₂| ≥ cx1 u₁ - cx1 u₂ := le_abs_self _
                  linarith [abs_nonneg (cy1 u₁ - cy1 u₂)]
                · push Not at hu1_half
                  have ha := j_t (by linarith) hu1c.le
                  have hb := m_d hu2_gt.le hu₂.2.le
                  have : |cy1 u₁ - cy1 u₂| ≥ cy1 u₁ - cy1 u₂ := le_abs_self _
                  linarith [abs_nonneg (cx1 u₁ - cx1 u₂)]
              · push Not at hu1c
                by_cases hu1d : u₁ < 11 / 16
                · have hu2_gt : 23 / 32 < u₂ := by by_contra hc; exact hL ⟨hu1c, not_lt.mp hc⟩
                  have ha := zaf (by linarith) hu1d.le
                  have hb := m_c hu2_gt hu₂.2
                  have : |cy1 u₁ - cy1 u₂| ≥ cy1 u₁ - cy1 u₂ := le_abs_self _
                  linarith [abs_nonneg (cx1 u₁ - cx1 u₂)]
                · push Not at hu1d
                  exact absurd ⟨Or.inr hu1d, Or.inr (by linarith)⟩ hBot
def pi1x (θ φ : ℝ) : ℝ := cx1 θ - φ * cy1' θ
def pi1y (θ φ : ℝ) : ℝ := cy1 θ + φ * cx1' θ
lemma x_v {w : ℝ} (hw_le : w ≤ 1 / 10000000)
    {θ₁ φ₁ θ₂ φ₂ : ℝ} (hφ₁ : |φ₁| < w) (hφ₂ : |φ₂| < w)
    (hx : pi1x θ₁ φ₁ = pi1x θ₂ φ₂) (hy : pi1y θ₁ φ₁ = pi1y θ₂ φ₂) :
    (∃ k : ℤ, θ₂ = θ₁ + k) ∧ φ₁ = φ₂ := by
  let k₁ : ℤ := ⌊θ₁ + 1 / 4⌋
  let k₂ : ℤ := ⌊θ₂ + 1 / 4⌋
  let u₁ : ℝ := z_0 θ₁
  let u₂ : ℝ := z_0 θ₂
  have hu₁ : u₁ ∈ Ico (-(1 / 4 : ℝ)) (3 / 4) := ⟨z_v θ₁, z_u θ₁⟩
  have hu₂ : u₂ ∈ Ico (-(1 / 4 : ℝ)) (3 / 4) := ⟨z_v θ₂, z_u θ₂⟩
  have hpi_per : ∀ (t φ : ℝ) (k : ℤ), pi1x (t + k) φ = pi1x t φ ∧ pi1y (t + k) φ = pi1y t φ := fun t φ k => by
    unfold pi1x pi1y; rw [z_5 j_5, z_5 cy1'_per, z_5 k_s, z_5 cx1'_per]; exact ⟨rfl, rfl⟩
  have hx' : pi1x u₁ φ₁ = pi1x u₂ φ₂ := by
    have h1 := (hpi_per u₁ φ₁ k₁).1; rw [← z_1 θ₁] at h1
    have h2 := (hpi_per u₂ φ₂ k₂).1; rw [← z_1 θ₂] at h2
    linarith
  have hy' : pi1y u₁ φ₁ = pi1y u₂ φ₂ := by
    have h1 := (hpi_per u₁ φ₁ k₁).2; rw [← z_1 θ₁] at h1
    have h2 := (hpi_per u₂ φ₂ k₂).2; rw [← z_1 θ₂] at h2
    linarith
  have hu_eq : u₁ = u₂ := by
    by_contra hne
    have hnear_far : ∀ (a b : ℝ) (hφa : |φ₁| < w) (hφb : |φ₂| < w),
        pi1x a φ₁ = pi1x b φ₂ → pi1y a φ₁ = pi1y b φ₂ →
        a ≠ b → |b - a| ≤ 1 / 10000 → False := fun a b hφa hφb hxa hya hab hsmall => by
      let g : ℝ → ℝ := fun t => cx1' a * cx1 t + cy1' a * cy1 t
      have hg_d : ∀ t, HasDerivAt g (cx1' a * cx1' t + cy1' a * cy1' t) t := fun t =>
        ((x_b t).const_mul (cx1' a)).fun_add ((x_r t).const_mul (cy1' a))
      have hdot : g b - g a + φ₂ * (cy1' a * cx1' b - cx1' a * cy1' b) = 0 := by
        unfold pi1x at hxa; unfold pi1y at hya
        dsimp only [g]
        have h1 : cx1 b - cx1 a = φ₂ * cy1' b - φ₁ * cy1' a := by linarith
        have h2 : cy1 b - cy1 a = -(φ₂ * cx1' b - φ₁ * cx1' a) := by linarith
        calc (cx1' a * cx1 b + cy1' a * cy1 b) - (cx1' a * cx1 a + cy1' a * cy1 a) +
              φ₂ * (cy1' a * cx1' b - cx1' a * cy1' b)
          _ = cx1' a * (cx1 b - cx1 a) + cy1' a * (cy1 b - cy1 a) +
              φ₂ * (cy1' a * cx1' b - cx1' a * cy1' b) := by ring
          _ = cx1' a * (φ₂ * cy1' b - φ₁ * cy1' a) + cy1' a * -(φ₂ * cx1' b - φ₁ * cx1' a) +
              φ₂ * (cy1' a * cx1' b - cx1' a * cy1' b) := by rw [h1, h2]
          _ = 0 := by ring
      have hlip_x : ∀ t, |cx1' t - cx1' a| ≤ 55 * |t - a| := fun t => by
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
          (f := cx1') (s := univ) (fun s _ => (cx1'_hasDerivAt s).differentiableAt)
          (fun s _ => by rw [(cx1'_hasDerivAt s).deriv, Real.norm_eq_abs]; exact v_y''_le s)
          convex_univ trivial trivial (x := a) (y := t)
      have hlip_y : ∀ t, |cy1' t - cy1' a| ≤ 128 * |t - a| := fun t => by
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
          (f := cy1') (s := univ) (fun s _ => (cy1'_hasDerivAt s).differentiableAt)
          (fun s _ => by rw [(cy1'_hasDerivAt s).deriv, Real.norm_eq_abs]; exact v_x''_le s)
          convex_univ trivial trivial (x := a) (y := t)
      have hg_ge : (1 / 10 : ℝ) * |b - a| ≤ |g b - g a| := by
        have hstep : ∀ (x y : ℝ), x < y → (∀ t ∈ Ioo x y, |t - a| ≤ 1 / 10000) →
            (1 / 10 : ℝ) * (y - x) ≤ g y - g x := fun x y hxy hta => by
          refine x_x hg_d hxy fun t ht => ?_
          have h1 := hlip_x t
          have h2 := hlip_y t
          have hta' := hta t ht
          have herr1 : |cx1' a * (cx1' t - cx1' a)| ≤ 4 * (55 * (1 / 10000)) := by
            rw [abs_mul]; exact mul_le_mul (v_y'_le a) (h1.trans (by nlinarith)) (abs_nonneg _) (by norm_num)
          have herr2 : |cy1' a * (cy1' t - cy1' a)| ≤ 8 * (128 * (1 / 10000)) := by
            rw [abs_mul]; exact mul_le_mul (v_x'_le a) (h2.trans (by nlinarith)) (abs_nonneg _) (by norm_num)
          have hsp := j_v a
          have hdiff : cx1' a * cx1' t + cy1' a * cy1' t =
              (cx1' a ^ 2 + cy1' a ^ 2) + cx1' a * (cx1' t - cx1' a) + cy1' a * (cy1' t - cy1' a) := by ring
          rw [hdiff]
          linarith [(abs_le.mp herr1).1, (abs_le.mp herr2).1]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [abs_of_pos (sub_pos.mpr hlt)]
          have h1 := hstep a b hlt fun t ht => by
            rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, (abs_le.mp hsmall).2]
          exact h1.trans (le_abs_self _)
        · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub, abs_sub_comm]
          have h1 := hstep b a hgt fun t ht => by
            rw [abs_of_neg (sub_neg.mpr ht.2), neg_sub]; linarith [ht.1, (abs_le.mp hsmall).1]
          exact h1.trans (le_abs_self _)
      have hphi_term : |φ₂ * (cy1' a * cx1' b - cx1' a * cy1' b)| ≤ (1 / 1000 : ℝ) * |b - a| := by
        have hrew : cy1' a * cx1' b - cx1' a * cy1' b =
            cy1' a * (cx1' b - cx1' a) - cx1' a * (cy1' b - cy1' a) := by ring
        rw [hrew, abs_mul]
        have hcross : |cy1' a * (cx1' b - cx1' a) - cx1' a * (cy1' b - cy1' a)| ≤ 1000 * |b - a| := by
          have h1 : |cy1' a * (cx1' b - cx1' a)| ≤ 8 * (55 * |b - a|) := by
            rw [abs_mul]; exact mul_le_mul (v_x'_le a) (hlip_x b) (abs_nonneg _) (by norm_num)
          have h2 : |cx1' a * (cy1' b - cy1' a)| ≤ 4 * (128 * |b - a|) := by
            rw [abs_mul]; exact mul_le_mul (v_y'_le a) (hlip_y b) (abs_nonneg _) (by norm_num)
          have htri := abs_sub (cy1' a * (cx1' b - cx1' a)) (cx1' a * (cy1' b - cy1' a))
          linarith [abs_nonneg (b - a)]
        have hφ2' : |φ₂| ≤ 1 / 1000000 := by linarith
        calc |φ₂| * |cy1' a * (cx1' b - cx1' a) - cx1' a * (cy1' b - cy1' a)|
          _ ≤ (1 / 1000000) * (1000 * |b - a|) :=
            mul_le_mul hφ2' hcross (abs_nonneg _) (by norm_num)
          _ = (1 / 1000) * |b - a| := by ring
      have heq_abs : |g b - g a| = |φ₂ * (cy1' a * cx1' b - cx1' a * cy1' b)| := by
        have : g b - g a = -(φ₂ * (cy1' a * cx1' b - cx1' a * cy1' b)) := by linarith
        rw [this, abs_neg]
      have hpos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
      linarith
    by_cases hclose1 : |u₂ - u₁| ≤ 1 / 10000
    · exact hnear_far u₁ u₂ hφ₁ hφ₂ hx' hy' hne hclose1
    · by_cases hclose2 : |u₂ - 1 - u₁| ≤ 1 / 10000
      · have hx2 : pi1x u₁ φ₁ = pi1x (u₂ - 1) φ₂ := by
          have := (hpi_per (u₂ - 1) φ₂ 1).1; simp only [Int.cast_one, sub_add_cancel] at this; linarith
        have hy2 : pi1y u₁ φ₁ = pi1y (u₂ - 1) φ₂ := by
          have := (hpi_per (u₂ - 1) φ₂ 1).2; simp only [Int.cast_one, sub_add_cancel] at this; linarith
        exact hnear_far u₁ (u₂ - 1) hφ₁ hφ₂ hx2 hy2 (by linarith [hu₁.1, hu₂.2]) hclose2
      · by_cases hclose3 : |u₂ + 1 - u₁| ≤ 1 / 10000
        · have hx2 : pi1x u₁ φ₁ = pi1x (u₂ + 1) φ₂ := by
            have := (hpi_per u₂ φ₂ 1).1; simp only [Int.cast_one] at this; linarith
          have hy2 : pi1y u₁ φ₁ = pi1y (u₂ + 1) φ₂ := by
            have := (hpi_per u₂ φ₂ 1).2; simp only [Int.cast_one] at this; linarith
          exact hnear_far u₁ (u₂ + 1) hφ₁ hφ₂ hx2 hy2 (by linarith [hu₁.2, hu₂.1]) hclose3
        ·
          push Not at hclose1 hclose2 hclose3
          have hsep : 1 / 100000 ≤ |cx1 u₁ - cx1 u₂| + |cy1 u₁ - cy1 u₂| := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · refine u_4 hu₁ hu₂ hlt ?_ ?_
              · rw [abs_of_pos (sub_pos.mpr hlt)] at hclose1; exact hclose1.le
              · have hneg : u₂ - 1 - u₁ < 0 := by linarith [hu₁.1, hu₂.2]
                rw [abs_of_neg hneg] at hclose2; linarith
            · rw [abs_sub_comm (cx1 u₁), abs_sub_comm (cy1 u₁)]
              refine u_4 hu₂ hu₁ hgt ?_ ?_
              · rw [abs_of_neg (sub_neg.mpr hgt)] at hclose1; linarith
              · have hpos : 0 < u₂ + 1 - u₁ := by linarith [hu₁.2, hu₂.1]
                rw [abs_of_pos hpos] at hclose3; linarith
          unfold pi1x at hx'; unfold pi1y at hy'
          have hdx : |cx1 u₁ - cx1 u₂| ≤ 16 * w := by
            have heq : cx1 u₁ - cx1 u₂ = φ₁ * cy1' u₁ - φ₂ * cy1' u₂ := by linarith
            rw [heq]
            have h1 : |φ₁ * cy1' u₁| ≤ 8 * w := by
              rw [abs_mul]; nlinarith [v_x'_le u₁, abs_nonneg φ₁]
            have h2 : |φ₂ * cy1' u₂| ≤ 8 * w := by
              rw [abs_mul]; nlinarith [v_x'_le u₂, abs_nonneg φ₂]
            linarith [abs_sub (φ₁ * cy1' u₁) (φ₂ * cy1' u₂)]
          have hdy : |cy1 u₁ - cy1 u₂| ≤ 8 * w := by
            have heq : cy1 u₁ - cy1 u₂ = φ₂ * cx1' u₂ - φ₁ * cx1' u₁ := by linarith
            rw [heq]
            have h1 : |φ₂ * cx1' u₂| ≤ 4 * w := by
              rw [abs_mul]; nlinarith [v_y'_le u₂, abs_nonneg φ₂]
            have h2 : |φ₁ * cx1' u₁| ≤ 4 * w := by
              rw [abs_mul]; nlinarith [v_y'_le u₁, abs_nonneg φ₁]
            linarith [abs_sub (φ₂ * cx1' u₂) (φ₁ * cx1' u₁)]
          linarith
  refine ⟨⟨k₂ - k₁, ?_⟩, ?_⟩
  · have h1 := z_1 θ₁
    have h2 := z_1 θ₂
    dsimp only [u₁, u₂] at hu_eq
    push_cast; linarith
  · rw [hu_eq] at hx' hy'
    unfold pi1x at hx'; unfold pi1y at hy'
    have h1 : (φ₁ - φ₂) * cy1' u₂ = 0 := by linarith
    have h2 : (φ₁ - φ₂) * cx1' u₂ = 0 := by linarith
    have h3 : (φ₁ - φ₂) ^ 2 * (cx1' u₂ ^ 2 + cy1' u₂ ^ 2) = 0 := by
      calc (φ₁ - φ₂) ^ 2 * (cx1' u₂ ^ 2 + cy1' u₂ ^ 2)
        _ = ((φ₁ - φ₂) * cx1' u₂) ^ 2 + ((φ₁ - φ₂) * cy1' u₂) ^ 2 := by ring
        _ = 0 ^ 2 + 0 ^ 2 := by rw [h2, h1]
        _ = 0 := by ring
    have hsp := j_v u₂
    have hsq : (φ₁ - φ₂) ^ 2 = 0 := by nlinarith
    have := sq_eq_zero_iff.mp hsq
    linarith
def phi1 (q : ℝ × ℝ × ℝ) : Space :=
  !₂[pi1x q.1 q.2.1, pi1y q.1 q.2.1, Z1 q.1 + q.2.2]
def u_n : Space ≃L[ℝ] Space :=
  { toFun := fun u => !₂[-u 1, u 0, -u 2]
    map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c u => by ext i; fin_cases i <;> simp
    invFun := fun u => !₂[u 1, -u 0, -u 2]
    left_inv := fun u => by ext i; fin_cases i <;> simp
    right_inv := fun u => by ext i; fin_cases i <;> simp
    continuous_toFun := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous).neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous).neg
    continuous_invFun := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous).neg
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous).neg }
lemma q_e (u : Space) : u_n u = !₂[-u 1, u 0, -u 2] := rfl
def swap90 (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (q.2.1, -q.1, -q.2.2)
def phi2 (q : ℝ × ℝ × ℝ) : Space := u_n (phi1 (swap90 q))
lemma z_t (θ φ s : ℝ) :
    phi2 (θ, φ, s) = !₂[-cy1 φ + θ * cx1' φ, cx1 φ + θ * cy1' φ, -Z1 φ + s] := by
  unfold phi2 swap90; rw [q_e]
  ext i; fin_cases i <;> simp [phi1, pi1x, pi1y] <;> ring
lemma phi1_per_θ (θ φ s : ℝ) (k : ℤ) : phi1 (θ + k, φ, s) = phi1 (θ, φ, s) := by
  ext i; fin_cases i <;>
    simp [phi1, pi1x, pi1y, z_5 j_5, z_5 k_s,
      z_5 cx1'_per, z_5 cy1'_per, z_5 u_5]
lemma phi2_per_φ (θ φ s : ℝ) (k : ℤ) : phi2 (θ, φ + k, s) = phi2 (θ, φ, s) := by
  unfold phi2 swap90; dsimp only; rw [phi1_per_θ]
lemma w_h {θ φ s : ℝ} (hθ : |θ| ≤ 1 / 4) :
    phi1 (θ, φ, s) = !₂[θ, φ, s] := by
  have hm : θ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := abs_le.mp hθ
  ext i; fin_cases i <;> simp [phi1, pi1x, pi1y, Z1, zb8 hm, j_g hm, cx1'_L hm, cy1'_L hm]
lemma w_g {θ φ s : ℝ} (hφ : |φ| ≤ 1 / 4) :
    phi2 (θ, φ, s) = !₂[θ, φ, s] := by
  have hm : φ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := abs_le.mp hφ
  rw [z_t]
  ext i; fin_cases i <;> simp [Z1, zb8 hm, j_g hm, cx1'_L hm, cy1'_L hm]
lemma v_f {w : ℝ} (hw_le : w ≤ 1 / 10000000) {θ φ s : ℝ}
    (hφ : |φ| < w) (hs : |s| < epsPlug) :
    |phi1 (θ, φ, s) 0| < 5 / 8 ∧ |phi1 (θ, φ, s) 1| < 5 / 8 ∧ |phi1 (θ, φ, s) 2| < 5 / 8 := by
  have h0 : |pi1x θ φ| < 5 / 8 := by
    unfold pi1x
    have ha := zbi θ
    have hb : |φ * cy1' θ| ≤ 8 * w := by rw [abs_mul]; nlinarith [v_x'_le θ, abs_nonneg φ]
    linarith [abs_sub (cx1 θ) (φ * cy1' θ)]
  have h1 : |pi1y θ φ| < 5 / 8 := by
    unfold pi1y
    have ha : |cy1 θ| ≤ 1 / 2 := by rw [abs_of_nonneg (k_t θ)]; exact m_y θ
    have hb : |φ * cx1' θ| ≤ 4 * w := by rw [abs_mul]; nlinarith [v_y'_le θ, abs_nonneg φ]
    linarith [abs_add_le (cy1 θ) (φ * cx1' θ)]
  have h2 : |Z1 θ + s| < 5 / 8 := by
    have ha : |Z1 θ| ≤ 1 / 4 := by rw [abs_of_nonneg (za1 θ)]; exact zap θ
    unfold epsPlug at hs
    linarith [abs_add_le (Z1 θ) s]
  simpa [phi1] using ⟨h0, h1, h2⟩
lemma u_h {w : ℝ} (hw_le : w ≤ 1 / 10000000) {θ φ s : ℝ}
    (hθ : |θ| < w) (hs : |s| < epsPlug) :
    |phi2 (θ, φ, s) 0| < 5 / 8 ∧ |phi2 (θ, φ, s) 1| < 5 / 8 ∧ |phi2 (θ, φ, s) 2| < 5 / 8 := by
  have h := v_f hw_le (θ := φ) (φ := -θ) (s := -s) (by simpa using hθ) (by simpa using hs)
  unfold phi2 swap90; rw [q_e]
  simpa using ⟨h.2.1, h.1, h.2.2⟩
lemma w_d {w : ℝ} (hw_le : w ≤ 1 / 10000000)
    {θ₁ φ₁ s₁ θ₂ φ₂ s₂ : ℝ} (hφ₁ : |φ₁| < w) (hφ₂ : |φ₂| < w)
    (heq : phi1 (θ₁, φ₁, s₁) = phi1 (θ₂, φ₂, s₂)) :
    (∃ k : ℤ, θ₂ = θ₁ + k) ∧ φ₁ = φ₂ ∧ s₁ = s₂ := by
  have hx : pi1x θ₁ φ₁ = pi1x θ₂ φ₂ := by
    have := congrArg (fun u : Space => u 0) heq; simpa [phi1] using this
  have hy : pi1y θ₁ φ₁ = pi1y θ₂ φ₂ := by
    have := congrArg (fun u : Space => u 1) heq; simpa [phi1] using this
  have hz : Z1 θ₁ + s₁ = Z1 θ₂ + s₂ := by
    have := congrArg (fun u : Space => u 2) heq; simpa [phi1] using this
  obtain ⟨⟨k, hk⟩, hφ⟩ := x_v hw_le hφ₁ hφ₂ hx hy
  have hZ : Z1 θ₂ = Z1 θ₁ := by rw [hk, z_5 u_5]
  exact ⟨⟨k, hk⟩, hφ, by linarith⟩
lemma v_s {w : ℝ} (hw_le : w ≤ 1 / 10000000)
    {θ₁ φ₁ s₁ θ₂ φ₂ s₂ : ℝ} (hθ₁ : |θ₁| < w) (hθ₂ : |θ₂| < w)
    (heq : phi2 (θ₁, φ₁, s₁) = phi2 (θ₂, φ₂, s₂)) :
    θ₁ = θ₂ ∧ (∃ k : ℤ, φ₂ = φ₁ + k) ∧ s₁ = s₂ := by
  have heq' : phi1 (φ₁, -θ₁, -s₁) = phi1 (φ₂, -θ₂, -s₂) := u_n.injective heq
  obtain ⟨⟨k, hk⟩, hθ, hs⟩ := w_d hw_le (by simpa using hθ₁) (by simpa using hθ₂) heq'
  exact ⟨by linarith, ⟨k, hk⟩, by linarith⟩
lemma m_2 {w u₁ u₂ φ₁ θ₂ : ℝ} (hw_le : w ≤ 1 / 10000000)
    (_hu₁1 : 1 / 4 < u₁) (_hu₁2 : u₁ < 3 / 4) (hu₂1 : 1 / 4 < u₂) (hu₂2 : u₂ < 3 / 4)
    (hφ₁ : |φ₁| < w) (hθ₂ : |θ₂| < w)
    (hy' : pi1y u₁ φ₁ = cx1 u₂ + θ₂ * cy1' u₂) :
    2 * epsPlug < Z1 u₁ + Z1 u₂ := by
  by_contra hle
  push Not at hle
  have hZ1_le : Z1 u₁ ≤ 2 * epsPlug := by linarith [za1 u₂]
  have hZ2_le : Z1 u₂ ≤ 2 * epsPlug := by linarith [za1 u₁]
  let s₂ := 4 * (u₂ - 1 / 2)
  have hs2_gt : 3 / 4 < |s₂| := by
    by_contra hs2_le
    push Not at hs2_le
    have hv : 7 / 16 ≤ 1 - s₂ ^ 2 := by
      have hsq : s₂ ^ 2 ≤ 9 / 16 := by rw [← sq_abs s₂]; nlinarith [abs_nonneg s₂]
      linarith
    have hZ_ge : (1 / 4 : ℝ) * (7 / 16 : ℝ) ^ 4 ≤ Z1 u₂ := by
      unfold Z1; rw [za0 ⟨hu₂1.le, hu₂2.le⟩]; unfold pCy; dsimp only
      have hv4 : (7 / 16 : ℝ) ^ 4 ≤ (1 - s₂ ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hv 4
      dsimp only [s₂] at hv4; linarith
    unfold epsPlug at hZ2_le; norm_num at hZ_ge; linarith
  have hcx2_ge : 3 / 16 ≤ |cx1 u₂| := by
    rw [zbh ⟨hu₂1.le, hu₂2.le⟩, u_b]
    set v₂ := 1 - s₂ ^ 2
    have hv0 : 0 ≤ v₂ := by dsimp only [v₂]; nlinarith [show -1 ≤ s₂ by dsimp only [s₂]; linarith, show s₂ ≤ 1 by dsimp only [s₂]; linarith]
    have h8 : 8 ≤ 8 + 8 * v₂ + 6 * v₂ ^ 2 + 5 * v₂ ^ 3 := by nlinarith [pow_nonneg hv0 2, pow_nonneg hv0 3]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32), abs_mul, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ 8 + 8 * v₂ + 6 * v₂ ^ 2 + 5 * v₂ ^ 3)]
    have hmul : (3 / 4 : ℝ) * 8 ≤ |s₂| * (8 + 8 * v₂ + 6 * v₂ ^ 2 + 5 * v₂ ^ 3) :=
      mul_le_mul hs2_gt.le h8 (by norm_num) (abs_nonneg _)
    dsimp only [s₂] at hmul; linarith
  have hcy1_le : cy1 u₁ ≤ 1 / 125 := by unfold Z1 epsPlug at hZ1_le; linarith
  unfold pi1y at hy'
  have ha : |cy1 u₁ + φ₁ * cx1' u₁| ≤ 1 / 125 + 4 * w := by
    have h1 : |cy1 u₁| ≤ 1 / 125 := by rw [abs_of_nonneg (k_t u₁)]; exact hcy1_le
    have h2 : |φ₁ * cx1' u₁| ≤ 4 * w := by rw [abs_mul]; nlinarith [v_y'_le u₁, abs_nonneg φ₁]
    linarith [abs_add_le (cy1 u₁) (φ₁ * cx1' u₁)]
  have hb : |cx1 u₂| - 8 * w ≤ |cx1 u₂ + θ₂ * cy1' u₂| := by
    have h2 : |θ₂ * cy1' u₂| ≤ 8 * w := by rw [abs_mul]; nlinarith [v_x'_le u₂, abs_nonneg θ₂]
    have htri := abs_sub (cx1 u₂ + θ₂ * cy1' u₂) (θ₂ * cy1' u₂)
    rw [add_sub_cancel_right] at htri; linarith
  rw [hy'] at ha
  linarith
lemma y_j {w : ℝ} (hw_le : w ≤ 1 / 10000000)
    {θ₁ φ₁ θ₂ φ₂ : ℝ} (hφ₁ : |φ₁| < w) (hθ₂ : |θ₂| < w)
    (hx : pi1x θ₁ φ₁ = -cy1 φ₂ + θ₂ * cx1' φ₂)
    (hy : pi1y θ₁ φ₁ = cx1 φ₂ + θ₂ * cy1' φ₂) :
    (|z_0 θ₁| < w ∧ |z_0 φ₂| < w ∧ z_0 θ₁ = θ₂ ∧ φ₁ = z_0 φ₂) ∨
    (2 * epsPlug < Z1 θ₁ + Z1 φ₂) := by
  let u₁ := z_0 θ₁
  let u₂ := z_0 φ₂
  have hu₁ : u₁ ∈ Ico (-(1 / 4 : ℝ)) (3 / 4) := ⟨z_v θ₁, z_u θ₁⟩
  have hu₂ : u₂ ∈ Ico (-(1 / 4 : ℝ)) (3 / 4) := ⟨z_v φ₂, z_u φ₂⟩
  have hEq_u1 : pi1x u₁ φ₁ = pi1x θ₁ φ₁ ∧ pi1y u₁ φ₁ = pi1y θ₁ φ₁ ∧ Z1 u₁ = Z1 θ₁ := by
    rw [z_1 θ₁]
    unfold pi1x pi1y
    rw [z_5 j_5, z_5 cy1'_per, z_5 k_s, z_5 cx1'_per, z_5 u_5]
    exact ⟨rfl, rfl, rfl⟩
  have hEq_u2 : -cy1 u₂ + θ₂ * cx1' u₂ = -cy1 φ₂ + θ₂ * cx1' φ₂ ∧
      cx1 u₂ + θ₂ * cy1' u₂ = cx1 φ₂ + θ₂ * cy1' φ₂ ∧ Z1 u₂ = Z1 φ₂ := by
    rw [z_1 φ₂]
    rw [z_5 j_5, z_5 cy1'_per, z_5 k_s, z_5 cx1'_per, z_5 u_5]
    exact ⟨rfl, rfl, rfl⟩
  have hx' : pi1x u₁ φ₁ = -cy1 u₂ + θ₂ * cx1' u₂ := by linarith
  have hy' : pi1y u₁ φ₁ = cx1 u₂ + θ₂ * cy1' u₂ := by linarith
  by_cases h1 : u₁ ≤ 1 / 4
  · by_cases h2 : u₂ ≤ 1 / 4
    ·
      left
      have hm1 : u₁ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := ⟨hu₁.1, h1⟩
      have hm2 : u₂ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := ⟨hu₂.1, h2⟩
      unfold pi1x at hx'; unfold pi1y at hy'
      rw [zb8 hm1, cy1'_L hm1, j_g hm2, cx1'_L hm2] at hx'
      rw [j_g hm1, cx1'_L hm1, zb8 hm2, cy1'_L hm2] at hy'
      have heq1 : u₁ = θ₂ := by linarith
      have heq2 : φ₁ = u₂ := by linarith
      dsimp only [u₁, u₂] at heq1 heq2
      exact ⟨by rwa [heq1], by rwa [← heq2], heq1, heq2⟩
    ·
      exfalso
      push Not at h2
      have hm1 : u₁ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := ⟨hu₁.1, h1⟩
      unfold pi1x at hx'; unfold pi1y at hy'
      rw [zb8 hm1, cy1'_L hm1] at hx'
      rw [j_g hm1, cx1'_L hm1] at hy'
      let s₂ := 4 * (u₂ - 1 / 2)
      by_cases hs2 : |s₂| ≤ 1 / 4
      · have hcy : 3 / 8 ≤ cy1 u₂ := by
          rw [za0 ⟨h2.le, hu₂.2.le⟩]; unfold pCy; dsimp only
          have hsq : s₂ ^ 2 ≤ 1 / 16 := by rw [← sq_abs s₂]; nlinarith [abs_nonneg s₂]
          have hv : 15 / 16 ≤ 1 - s₂ ^ 2 := by linarith
          have hv4 : (15 / 16 : ℝ) ^ 4 ≤ (1 - s₂ ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hv 4
          dsimp only [s₂] at hv4; norm_num at hv4; linarith
        have hθ2_term : |θ₂ * cx1' u₂| ≤ 4 * w := by rw [abs_mul]; nlinarith [v_y'_le u₂, abs_nonneg θ₂]
        linarith [(abs_le.mp hθ2_term).2, hu₁.1]
      · push Not at hs2
        have hcx : 1 / 16 ≤ |cx1 u₂| := by
          rw [za0 ⟨h2.le, hu₂.2.le⟩] at *
          rcases lt_or_gt_of_ne (show s₂ ≠ 0 by intro h0; rw [h0, abs_zero] at hs2; norm_num at hs2) with hneg | hpos
          · have : u₂ ≤ 7 / 16 := by rw [abs_of_neg hneg] at hs2; dsimp only [s₂] at hs2; linarith
            have := u_m h2.le this
            exact this.trans (le_abs_self _)
          · have : 9 / 16 ≤ u₂ := by rw [abs_of_pos hpos] at hs2; dsimp only [s₂] at hs2; linarith
            have := v_3 this hu₂.2.le
            have : |cx1 u₂| ≥ -cx1 u₂ := neg_le_abs _
            linarith
        have hθ2_term : |θ₂ * cy1' u₂| ≤ 8 * w := by rw [abs_mul]; nlinarith [v_x'_le u₂, abs_nonneg θ₂]
        have hφ1' : |φ₁| ≤ w := hφ₁.le
        have htri : |cx1 u₂| ≤ |cx1 u₂ + θ₂ * cy1' u₂| + |θ₂ * cy1' u₂| := by
          have := abs_sub (cx1 u₂ + θ₂ * cy1' u₂) (θ₂ * cy1' u₂); simpa using this
        have hval : cx1 u₂ + θ₂ * cy1' u₂ = φ₁ := by linarith
        rw [hval] at htri; linarith
  · push Not at h1
    by_cases h2 : u₂ ≤ 1 / 4
    ·
      exfalso
      have hm2 : u₂ ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := ⟨hu₂.1, h2⟩
      unfold pi1x at hx'; unfold pi1y at hy'
      rw [j_g hm2, cx1'_L hm2] at hx'
      rw [zb8 hm2, cy1'_L hm2] at hy'
      let s₁ := 4 * (u₁ - 1 / 2)
      by_cases hs1 : |s₁| ≤ 1 / 4
      · have hcy : 3 / 8 ≤ cy1 u₁ := by
          rw [za0 ⟨h1.le, hu₁.2.le⟩]; unfold pCy; dsimp only
          have hsq : s₁ ^ 2 ≤ 1 / 16 := by rw [← sq_abs s₁]; nlinarith [abs_nonneg s₁]
          have hv : 15 / 16 ≤ 1 - s₁ ^ 2 := by linarith
          have hv4 : (15 / 16 : ℝ) ^ 4 ≤ (1 - s₁ ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hv 4
          dsimp only [s₁] at hv4; norm_num at hv4; linarith
        have hφ1_term : |φ₁ * cx1' u₁| ≤ 4 * w := by rw [abs_mul]; nlinarith [v_y'_le u₁, abs_nonneg φ₁]
        linarith [(abs_le.mp hφ1_term).1]
      · push Not at hs1
        have hcx : 1 / 16 ≤ |cx1 u₁| := by
          rcases lt_or_gt_of_ne (show s₁ ≠ 0 by intro h0; rw [h0, abs_zero] at hs1; norm_num at hs1) with hneg | hpos
          · have : u₁ ≤ 7 / 16 := by rw [abs_of_neg hneg] at hs1; dsimp only [s₁] at hs1; linarith
            exact (u_m h1.le this).trans (le_abs_self _)
          · have : 9 / 16 ≤ u₁ := by rw [abs_of_pos hpos] at hs1; dsimp only [s₁] at hs1; linarith
            have := v_3 this hu₁.2.le
            linarith [neg_le_abs (cx1 u₁)]
        have hφ1_term : |φ₁ * cy1' u₁| ≤ 8 * w := by rw [abs_mul]; nlinarith [v_x'_le u₁, abs_nonneg φ₁]
        have htri : |cx1 u₁| ≤ |cx1 u₁ - φ₁ * cy1' u₁| + |φ₁ * cy1' u₁| := by
          have := abs_add_le (cx1 u₁ - φ₁ * cy1' u₁) (φ₁ * cy1' u₁); simpa using this
        have hval : cx1 u₁ - φ₁ * cy1' u₁ = θ₂ := by linarith
        rw [hval] at htri; linarith
    ·
      right
      push Not at h2
      rw [← hEq_u1.2.2, ← hEq_u2.2.2]
      exact m_2 hw_le h1 hu₁.2 h2 hu₂.2 hφ₁ hθ₂ hy'
lemma v_u {w : ℝ} (hw_le : w ≤ 1 / 10000000)
    {θ₁ φ₁ s₁ θ₂ φ₂ s₂ : ℝ} (hφ₁ : |φ₁| < w) (hs₁ : |s₁| < epsPlug)
    (hθ₂ : |θ₂| < w) (hs₂ : |s₂| < epsPlug)
    (heq : phi1 (θ₁, φ₁, s₁) = phi2 (θ₂, φ₂, s₂)) :
    |z_0 θ₁| < w ∧ |z_0 φ₂| < w ∧
    z_0 θ₁ = θ₂ ∧ φ₁ = z_0 φ₂ ∧ s₁ = s₂ := by
  have hx : pi1x θ₁ φ₁ = -cy1 φ₂ + θ₂ * cx1' φ₂ := by
    have := congrArg (fun u : Space => u 0) heq
    rw [z_t] at this; simpa [phi1] using this
  have hy : pi1y θ₁ φ₁ = cx1 φ₂ + θ₂ * cy1' φ₂ := by
    have := congrArg (fun u : Space => u 1) heq
    rw [z_t] at this; simpa [phi1] using this
  have hz : Z1 θ₁ + s₁ = -Z1 φ₂ + s₂ := by
    have := congrArg (fun u : Space => u 2) heq
    rw [z_t] at this; simpa [phi1] using this
  rcases y_j hw_le hφ₁ hθ₂ hx hy with hsmall | hsep
  · have hZ1 : Z1 θ₁ = 0 := by
      rw [z_1 θ₁, z_5 u_5]
      unfold Z1; rw [j_g (abs_le.mp (by linarith [hsmall.1]))]; norm_num
    have hZ2 : Z1 φ₂ = 0 := by
      rw [z_1 φ₂, z_5 u_5]
      unfold Z1; rw [j_g (abs_le.mp (by linarith [hsmall.2.1]))]; norm_num
    exact ⟨hsmall.1, hsmall.2.1, hsmall.2.2.1, hsmall.2.2.2, by linarith⟩
  · exfalso
    have hs_diff : s₂ - s₁ < 2 * epsPlug := by linarith [(abs_lt.mp hs₁).1, (abs_lt.mp hs₂).2]
    linarith
lemma w_y : ContDiff ℝ 2 phi1 := by
  have hpi : ∀ i : Fin 3, ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ => phi1 q i) := fun i => by
    fin_cases i
    · change ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ => cx1 q.1 - q.2.1 * cy1' q.1)
      exact ((u_u.1.of_le (by norm_num)).comp contDiff_fst).sub
        ((contDiff_fst.comp contDiff_snd).mul (w_o.2.1.comp contDiff_fst))
    · change ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ => cy1 q.1 + q.2.1 * cx1' q.1)
      exact ((w_o.1.of_le (by norm_num)).comp contDiff_fst).add
        ((contDiff_fst.comp contDiff_snd).mul (u_u.2.1.comp contDiff_fst))
    · change ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ => Z1 q.1 + q.2.2)
      exact ((zb9.of_le (by norm_num)).comp contDiff_fst).add (contDiff_snd.comp contDiff_snd)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hpi)
lemma k_8 : ContDiff ℝ 2 phi2 :=
  u_n.contDiff.comp (w_y.comp
    ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_fst.neg).prodMk (contDiff_snd.comp contDiff_snd).neg)))
def j_b (θ φ : ℝ) : ℝ :=
  (cx1' θ ^ 2 + cy1' θ ^ 2) - φ * (cx1' θ * cy1'' θ - cy1' θ * cx1'' θ)
lemma za4 {w : ℝ} (hw_le : w ≤ 1 / 10000000) {θ φ : ℝ} (hφ : |φ| < w) :
    1 / 5 ≤ j_b θ φ := by
  unfold j_b
  have hsp := j_v θ
  have hcurv : |cx1' θ * cy1'' θ - cy1' θ * cx1'' θ| ≤ 1000 := by
    have h1 : |cx1' θ * cy1'' θ| ≤ 4 * 128 := by
      rw [abs_mul]; exact mul_le_mul (v_y'_le θ) (v_x''_le θ) (abs_nonneg _) (by norm_num)
    have h2 : |cy1' θ * cx1'' θ| ≤ 8 * 55 := by
      rw [abs_mul]; exact mul_le_mul (v_x'_le θ) (v_y''_le θ) (abs_nonneg _) (by norm_num)
    linarith [abs_sub (cx1' θ * cy1'' θ) (cy1' θ * cx1'' θ)]
  have hprod : |φ * (cx1' θ * cy1'' θ - cy1' θ * cx1'' θ)| ≤ 1000 * w := by
    rw [abs_mul, mul_comm 1000 w]
    exact mul_le_mul hφ.le hcurv (abs_nonneg _) (by linarith [abs_nonneg φ])
  linarith [(abs_le.mp hprod).2]
def z_9 (q : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] Space :=
  let a := cx1' q.1 - q.2.1 * cy1'' q.1
  let b := -cy1' q.1
  let c := cy1' q.1 + q.2.1 * cx1'' q.1
  let d := cx1' q.1
  let e := Z1' q.1
  { toFun := fun v => !₂[a * v.1 + b * v.2.1, c * v.1 + d * v.2.1, e * v.1 + v.2.2]
    map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring
    cont := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (continuous_const.mul continuous_fst).add (continuous_const.mul (continuous_fst.comp continuous_snd))
      · exact (continuous_const.mul continuous_fst).add (continuous_const.mul (continuous_fst.comp continuous_snd))
      · exact (continuous_const.mul continuous_fst).add (continuous_snd.comp continuous_snd) }
lemma m_5 (q v : ℝ × ℝ × ℝ) :
    z_9 q v = !₂[(cx1' q.1 - q.2.1 * cy1'' q.1) * v.1 + (-cy1' q.1) * v.2.1,
      (cy1' q.1 + q.2.1 * cx1'' q.1) * v.1 + cx1' q.1 * v.2.1, Z1' q.1 * v.1 + v.2.2] := rfl
def u_s {w : ℝ} (hw_le : w ≤ 1 / 10000000)
    (q : ℝ × ℝ × ℝ) (hφ : |q.2.1| < w) : (ℝ × ℝ × ℝ) ≃L[ℝ] Space :=
  let a := cx1' q.1 - q.2.1 * cy1'' q.1
  let b := -cy1' q.1
  let c := cy1' q.1 + q.2.1 * cx1'' q.1
  let d := cx1' q.1
  let e := Z1' q.1
  let det := j_b q.1 q.2.1
  have hdet_eq : a * d - b * c = det := by dsimp only [a, b, c, d, det, j_b]; ring
  have hdet_ne : det ≠ 0 := by linarith [za4 hw_le (θ := q.1) hφ]
  { toFun := z_9 q
    map_add' := (z_9 q).map_add
    map_smul' := (z_9 q).map_smul
    invFun := fun u =>
      let v1 := (d * u 0 - b * u 1) / det
      let v2 := (-c * u 0 + a * u 1) / det
      (v1, v2, u 2 - e * v1)
    left_inv := fun v => by
      dsimp only
      rw [m_5]
      ext
      · change (d * (a * v.1 + b * v.2.1) - b * (c * v.1 + d * v.2.1)) / det = v.1
        rw [div_eq_iff hdet_ne, ← hdet_eq]; ring
      · change (-c * (a * v.1 + b * v.2.1) + a * (c * v.1 + d * v.2.1)) / det = v.2.1
        rw [div_eq_iff hdet_ne, ← hdet_eq]; ring
      · change (e * v.1 + v.2.2) - e * ((d * (a * v.1 + b * v.2.1) - b * (c * v.1 + d * v.2.1)) / det) = v.2.2
        have hv1 : (d * (a * v.1 + b * v.2.1) - b * (c * v.1 + d * v.2.1)) / det = v.1 := by
          rw [div_eq_iff hdet_ne, ← hdet_eq]; ring
        rw [hv1]; ring
    right_inv := fun u => by
      dsimp only [z_9, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      ext i; fin_cases i
      · change a * ((d * u 0 - b * u 1) / det) + b * ((-c * u 0 + a * u 1) / det) = u 0
        field_simp; rw [← hdet_eq]; ring
      · change c * ((d * u 0 - b * u 1) / det) + d * ((-c * u 0 + a * u 1) / det) = u 1
        field_simp; rw [← hdet_eq]; ring
      · change e * ((d * u 0 - b * u 1) / det) + (u 2 - e * ((d * u 0 - b * u 1) / det)) = u 2
        ring
    continuous_toFun := (z_9 q).continuous
    continuous_invFun := by
      have hc0 : Continuous (fun u : Space => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous
      have hc1 : Continuous (fun u : Space => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous
      have hc2 : Continuous (fun u : Space => u 2) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous
      have hv1 : Continuous (fun u : Space => (d * u 0 - b * u 1) / det) :=
        ((continuous_const.mul hc0).sub (continuous_const.mul hc1)).div_const det
      have hv2 : Continuous (fun u : Space => (-c * u 0 + a * u 1) / det) :=
        ((continuous_const.mul hc0).add (continuous_const.mul hc1)).div_const det
      exact hv1.prodMk (hv2.prodMk (hc2.sub (continuous_const.mul hv1))) }
lemma v_t (q : ℝ × ℝ × ℝ) : HasFDerivAt phi1 (z_9 q) q := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
    hasFDerivAt_fst
  have hsnd1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q.2)).comp q hasFDerivAt_snd
  have hsnd2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q.2)).comp q hasFDerivAt_snd
  have hcomp_d : ∀ (g g' : ℝ → ℝ), HasDerivAt g (g' q.1) q.1 →
      HasFDerivAt (fun p : ℝ × ℝ × ℝ => g p.1) (g' q.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q := fun g g' hd => by
    have h1 := hd.hasFDerivAt.comp q hfst
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ (g' q.1)).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) =
        g' q.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) := by ext <;> simp
    rwa [heq] at h1
  have h0 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => phi1 p 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (z_9 q)) q := by
    have hx := (hcomp_d cx1 cx1' (x_b q.1)).fun_sub
      (hsnd1.fun_mul (hcomp_d cy1' cy1'' (cy1'_hasDerivAt q.1)))
    have heq : cx1' q.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        (q.2.1 • (cy1'' q.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
         cy1' q.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) =
        (EuclideanSpace.proj (𝕜 := ℝ) 0).comp (z_9 q) := by
      ext <;> simp [z_9]
    rwa [heq] at hx
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => phi1 p 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (z_9 q)) q := by
    have hy := (hcomp_d cy1 cy1' (x_r q.1)).fun_add
      (hsnd1.fun_mul (hcomp_d cx1' cx1'' (cx1'_hasDerivAt q.1)))
    have heq : cy1' q.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (q.2.1 • (cx1'' q.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
         cx1' q.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) =
        (EuclideanSpace.proj (𝕜 := ℝ) 1).comp (z_9 q) := by
      ext <;> simp [z_9]
    rwa [heq] at hy
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => phi1 p 2)
      ((EuclideanSpace.proj (𝕜 := ℝ) 2).comp (z_9 q)) q := by
    have hz := (hcomp_d Z1 Z1' (zaq q.1)).fun_add hsnd2
    have heq : Z1' q.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) =
        (EuclideanSpace.proj (𝕜 := ℝ) 2).comp (z_9 q) := by
      ext <;> simp [z_9]
    rwa [heq] at hz
  have hpi : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (WithLp.ofLp (phi1 p)))
      (ContinuousLinearMap.pi fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).comp (z_9 q)) q :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i; exact h0; exact h1; exact h2
  have hcomp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp q hpi
  have heq : ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] Space).comp
      (ContinuousLinearMap.pi fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).comp (z_9 q)) =
      z_9 q := by
    apply ContinuousLinearMap.ext; intro v; ext i; fin_cases i <;> simp [z_9]
  rwa [heq] at hcomp
def dom1 (w : ℝ) : Set (ℝ × ℝ × ℝ) := {q | |q.2.1| < w ∧ |q.2.2| < epsPlug}
def dom2 (w : ℝ) : Set (ℝ × ℝ × ℝ) := {q | |q.1| < w ∧ |q.2.2| < epsPlug}
def x_p (w : ℝ) : Set Space := phi1 '' dom1 w
def x_s (w : ℝ) : Set Space := phi2 '' dom2 w
lemma zb2 (w : ℝ) : IsOpen (dom1 w) :=
  (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const)
lemma zbs (w : ℝ) : IsOpen (dom2 w) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const)
lemma q_0 {w : ℝ} (hw_le : w ≤ 1 / 10000000)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ dom1 w) :
    ∃ (V : Set Space) (g : Space → ℝ × ℝ × ℝ),
      IsOpen V ∧ phi1 q ∈ V ∧ V ⊆ x_p w ∧ ContDiffAt ℝ 2 g (phi1 q) ∧
      g (phi1 q) = q ∧ (∀ u ∈ V, g u ∈ dom1 w ∧ phi1 (g u) = u) := by
  let L := u_s hw_le q hq.1
  have hfd : HasFDerivAt phi1 (L : (ℝ × ℝ × ℝ) →L[ℝ] Space) q := v_t q
  let ph := (w_y.contDiffAt (x := q)).toOpenPartialHomeomorph phi1 hfd (by norm_num)
  have hq_src : q ∈ ph.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have hopen_s : IsOpen (ph.source ∩ dom1 w) := ph.open_source.inter (zb2 w)
  have hV_open : IsOpen (ph.target ∩ ph.symm ⁻¹' (ph.source ∩ dom1 w)) :=
    ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hopen_s
  let V := ph.target ∩ ph.symm ⁻¹' (ph.source ∩ dom1 w)
  have hq_tgt : phi1 q ∈ ph.target := ContDiffAt.image_mem_toOpenPartialHomeomorph_target _ _ _
  have hsymm_q : ph.symm (phi1 q) = q := by
    have := ph.left_inv hq_src
    simpa [ph] using this
  have hmem_V : phi1 q ∈ V := ⟨hq_tgt, by change ph.symm (phi1 q) ∈ ph.source ∩ dom1 w; rw [hsymm_q]; exact ⟨hq_src, hq⟩⟩
  refine ⟨V, ph.symm, hV_open, hmem_V, ?_, ?_, hsymm_q, ?_⟩
  · intro u hu
    refine ⟨ph.symm u, hu.2.2, ?_⟩
    exact ph.right_inv hu.1
  · exact (w_y.contDiffAt (x := q)).to_localInverse hfd (by norm_num)
  · intro u hu
    exact ⟨hu.2.2, ph.right_inv hu.1⟩
lemma zbr {w : ℝ} (hw_le : w ≤ 1 / 10000000) : IsOpen (x_p w) := by
  rw [isOpen_iff_mem_nhds]
  intro u ⟨q, hq, hEq⟩
  subst hEq
  obtain ⟨V, _, hV_open, hmem, hsub, _, _, _⟩ := q_0 hw_le hq
  exact Filter.mem_of_superset (hV_open.mem_nhds hmem) hsub
lemma j_o {w : ℝ} (hw_le : w ≤ 1 / 10000000)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ dom2 w) :
    ∃ (V : Set Space) (g : Space → ℝ × ℝ × ℝ),
      IsOpen V ∧ phi2 q ∈ V ∧ V ⊆ x_s w ∧ ContDiffAt ℝ 2 g (phi2 q) ∧
      g (phi2 q) = q ∧ (∀ u ∈ V, g u ∈ dom2 w ∧ phi2 (g u) = u) := by
  have hq' : swap90 q ∈ dom1 w := ⟨by simpa [swap90] using hq.1, by simpa [swap90] using hq.2⟩
  obtain ⟨V₁, g₁, hV₁_open, hmem₁, hsub₁, hg₁_c2, hg₁_q, hg₁_inv⟩ := q_0 hw_le hq'
  let swapInv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (-p.2.1, p.1, -p.2.2)
  have hsw_lr : ∀ p, swapInv (swap90 p) = p := fun ⟨a, b, c⟩ => by simp [swapInv, swap90]
  have hsw_rl : ∀ p, swap90 (swapInv p) = p := fun ⟨a, b, c⟩ => by simp [swapInv, swap90]
  let V := u_n.symm ⁻¹' V₁
  let g : Space → ℝ × ℝ × ℝ := fun u => swapInv (g₁ (u_n.symm u))
  have hV_open : IsOpen V := hV₁_open.preimage u_n.symm.continuous
  have hmem : phi2 q ∈ V := by
    change u_n.symm (u_n (phi1 (swap90 q))) ∈ V₁
    rwa [u_n.symm_apply_apply]
  have hsw_c2 : ContDiff ℝ 2 swapInv :=
    (contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd).neg)
  refine ⟨V, g, hV_open, hmem, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hdom, hinv⟩ := hg₁_inv (u_n.symm u) hu
    refine ⟨g u, ⟨by simpa [g, swapInv] using hdom.1, by simpa [g, swapInv] using hdom.2⟩, ?_⟩
    unfold phi2 g; rw [hsw_rl, hinv, u_n.apply_symm_apply]
  · have h1 : ContDiffAt ℝ 2 (fun u => g₁ (u_n.symm u)) (phi2 q) := by
      have hsymm : u_n.symm (phi2 q) = phi1 (swap90 q) := u_n.symm_apply_apply _
      rw [← hsymm] at hg₁_c2
      exact hg₁_c2.comp (phi2 q) (u_n.symm.contDiff.contDiffAt (x := phi2 q))
    exact hsw_c2.contDiffAt.comp (phi2 q) h1
  · simp [g, phi2, hg₁_q, hsw_lr]
  · intro u hu
    obtain ⟨hdom, hinv⟩ := hg₁_inv (u_n.symm u) hu
    refine ⟨⟨by simpa [g, swapInv] using hdom.1, by simpa [g, swapInv] using hdom.2⟩, ?_⟩
    unfold phi2 g; rw [hsw_rl, hinv, u_n.apply_symm_apply]
lemma zbq {w : ℝ} (hw_le : w ≤ 1 / 10000000) : IsOpen (x_s w) := by
  rw [isOpen_iff_mem_nhds]
  intro u ⟨q, hq, hEq⟩
  subst hEq
  obtain ⟨V, _, hV_open, hmem, hsub, _, _, _⟩ := j_o hw_le hq
  exact Filter.mem_of_superset (hV_open.mem_nhds hmem) hsub
def x_u : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  { toFun := swap90
    map_add' := fun u v => by ext <;> simp [swap90] <;> ring
    map_smul' := fun c v => by ext <;> simp [swap90]
    cont := (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.neg.prodMk (continuous_snd.comp continuous_snd).neg) }
def y_o (q : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] Space :=
  (u_n : Space →L[ℝ] Space).comp ((z_9 (swap90 q)).comp x_u)
lemma m_4 (q : ℝ × ℝ × ℝ) : HasFDerivAt phi2 (y_o q) q := by
  have hsw : HasFDerivAt swap90 x_u q := x_u.hasFDerivAt
  exact u_n.hasFDerivAt.comp q ((v_t (swap90 q)).comp q hsw)
end Sec4AGeom
section Sec4BPlug
open scoped Classical
lemma w_4 {q : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt q v t) : HasDerivAt (fun r => (q r).1) v.1 t :=
  hasDerivAt_iff_tendsto_slope_zero.mpr (by
    simpa [Function.comp_def, smul_eq_mul] using
      continuous_fst.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope_zero.mp h))
lemma w_3 {q : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt q v t) : HasDerivAt (fun r => (q r).2.1) v.2.1 t :=
  hasDerivAt_iff_tendsto_slope_zero.mpr (by
    simpa [Function.comp_def, smul_eq_mul] using
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp
        (hasDerivAt_iff_tendsto_slope_zero.mp h))
lemma z_z {q : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt q v t) : HasDerivAt (fun r => (q r).2.2) v.2.2 t :=
  hasDerivAt_iff_tendsto_slope_zero.mpr (by
    simpa [Function.comp_def, smul_eq_mul] using
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp
        (hasDerivAt_iff_tendsto_slope_zero.mp h))
lemma y_m {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → E} {K : ℝ≥0} (hK : LipschitzWith K X)
    {f g : ℝ → E} {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ r ∈ Ioo a b, HasDerivAt f (X (f r)) r)
    (hgc : ContinuousOn g (Icc a b)) (hgd : ∀ r ∈ Ioo a b, HasDerivAt g (X (g r)) r)
    (h0 : f a = g a) : ∀ t ∈ Icc a b, f t = g t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact h0
  · have hbound : ∀ n : ℕ,
        dist (f t) (g t) ≤ dist (f (a + (t - a) / ((n : ℝ) + 2))) (g (a + (t - a) / ((n : ℝ) + 2))) *
          Real.exp (K * (t - (a + (t - a) / ((n : ℝ) + 2)))) := fun n => by
      let c := a + (t - a) / ((n : ℝ) + 2)
      have hpos : 0 < (t - a) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
      have hlt : (t - a) / ((n : ℝ) + 2) < t - a := by
        rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      have hsub : Icc c t ⊆ Icc a b := Icc_subset_Icc (by dsimp only [c]; linarith) ht.2
      have hsub_oo : Ico c t ⊆ Ioo a b := fun r hr =>
        ⟨by dsimp only [c] at hr; linarith [hr.1], hr.2.trans_le ht.2⟩
      exact dist_le_of_trajectories_ODE (v := fun _ => X) (fun _ => hK)
        (hfc.mono hsub) (fun r hr => (hfd r (hsub_oo hr)).hasDerivWithinAt)
        (hgc.mono hsub) (fun r hr => (hgd r (hsub_oo hr)).hasDerivWithinAt)
        (le_refl _) t ⟨by dsimp only [c]; linarith, le_rfl⟩
    have hc_tend : Tendsto (fun n : ℕ => a + (t - a) / ((n : ℝ) + 2)) atTop (𝓝[Icc a b] a) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hd : Tendsto (fun n : ℕ => (t - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add hd
      · refine Eventually.of_forall fun n => ?_
        have hpos : 0 < (t - a) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        have hle : (t - a) / ((n : ℝ) + 2) ≤ t - a := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith
        exact ⟨by linarith, by linarith [ht.2]⟩
    have hf_tend := (hfc a ⟨le_rfl, ht.1.trans ht.2⟩).tendsto.comp hc_tend
    have hg_tend := (hgc a ⟨le_rfl, ht.1.trans ht.2⟩).tendsto.comp hc_tend
    have hrhs : Tendsto (fun n : ℕ =>
        dist (f (a + (t - a) / ((n : ℝ) + 2))) (g (a + (t - a) / ((n : ℝ) + 2))) *
          Real.exp (K * (t - (a + (t - a) / ((n : ℝ) + 2))))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ =>
          dist (f (a + (t - a) / ((n : ℝ) + 2))) (g (a + (t - a) / ((n : ℝ) + 2)))) atTop (𝓝 (dist (f a) (g a))) :=
        hf_tend.dist hg_tend
      have h2 : Tendsto (fun n : ℕ => Real.exp (K * (t - (a + (t - a) / ((n : ℝ) + 2))))) atTop
          (𝓝 (Real.exp (K * (t - a)))) := by
        refine Real.continuous_exp.continuousAt.tendsto.comp ?_
        exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_nhds_of_tendsto_nhdsWithin hc_tend))
      simpa [h0, dist_self] using h1.mul h2
    exact dist_le_zero.mp (ge_of_tendsto' hrhs hbound)
lemma j_f {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → E} {K : ℝ≥0} (hK : LipschitzWith K X)
    {f g : ℝ → E} {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ r ∈ Ioo a b, HasDerivAt f (X (f r)) r)
    (hgc : ContinuousOn g (Icc a b)) (hgd : ∀ r ∈ Ioo a b, HasDerivAt g (X (g r)) r)
    (hb : f b = g b) : ∀ t ∈ Icc a b, f t = g t := by
  have hK' : LipschitzWith K (fun y => -X y) :=
    LipschitzWith.of_dist_le_mul fun u v => by rw [dist_neg_neg]; exact hK.dist_le_mul u v
  have hmap : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hres := y_m hK' (a := -b) (b := -a)
    (f := fun r => f (-r)) (g := fun r => g (-r))
    (hfc.comp continuous_neg.continuousOn hmap)
    (fun r hr => by simpa [Function.comp_def] using (hfd (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).scomp r (hasDerivAt_neg r))
    (hgc.comp continuous_neg.continuousOn hmap)
    (fun r hr => by simpa [Function.comp_def] using (hgd (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).scomp r (hasDerivAt_neg r))
    (by simpa using hb)
  intro t ht
  simpa using hres (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
lemma z_n {c x : ℝ} (hc : c ≤ 1 / 4) (hx : c ≤ |z_0 x|) :
    c ≤ fract x ∧ fract x ≤ 1 - c := by
  rcases le_or_gt 0 (z_0 x) with hnn | hneg
  · rw [abs_of_nonneg hnn] at hx
    have hfr : fract x = z_0 x := by
      conv_lhs => rw [z_1 x]
      rw [Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨hnn, (z_u x).trans (by norm_num)⟩
    rw [hfr]; exact ⟨hx, by linarith [z_u x]⟩
  · rw [abs_of_neg hneg] at hx
    have hfr : fract x = z_0 x + 1 := by
      conv_lhs => rw [show x = (z_0 x + 1) + ((⌊x + 1 / 4⌋ - 1 : ℤ) : ℝ) by
        push_cast; linarith [z_1 x]]
      rw [Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith [z_v x], by linarith⟩
    rw [hfr]; exact ⟨by linarith [z_v x], by linarith⟩
lemma u_c (v : ℝ × ℝ × ℝ) : x_u v = swap90 v := rfl
lemma m_h {t : ℝ} (ht : 0 < t) : 0 < ramp t := by
  unfold ramp
  rw [if_neg (not_le.mpr ht)]
  split_ifs with h1
  · exact one_pos
  · push Not at h1
    have hfac : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 = t ^ 3 * (6 * (t - 1) ^ 2 + 3 * (1 - t) + 1) := by ring
    rw [hfac]
    exact mul_pos (pow_pos ht 3) (by nlinarith [sq_nonneg (t - 1)])
lemma m_3 {t : ℝ} : ramp t = 0 ↔ t ≤ 0 := by
  constructor
  · intro h0
    by_contra hlt
    linarith [m_h (not_le.mp hlt)]
  · exact z_y
def w_e (w u : ℝ) : ℝ :=
  ramp ((u - 7 * w / 8) / (w / 16)) * (1 - ramp ((u - (1 - 15 * w / 16)) / (w / 16)))
def w_j (w t : ℝ) : ℝ := w_e w (fract t)
lemma m_v (w t : ℝ) : w_j w (t + 1) = w_j w t := by
  simp [w_j, Int.fract_add_one]
lemma k_p {w : ℝ} : ContDiff ℝ 1 (w_e w) := by
  unfold w_e
  have h1 : ContDiff ℝ 1 (fun u : ℝ => ramp ((u - 7 * w / 8) / (w / 16))) :=
    (x_i.of_le (by norm_num)).comp ((contDiff_id.sub contDiff_const).div_const _)
  have h2 : ContDiff ℝ 1 (fun u : ℝ => 1 - ramp ((u - (1 - 15 * w / 16)) / (w / 16))) :=
    contDiff_const.sub ((x_i.of_le (by norm_num)).comp ((contDiff_id.sub contDiff_const).div_const _))
  exact h1.mul h2
lemma v_9 {w u : ℝ} (hw : 0 < w) (hu : u ≤ 7 * w / 8) :
    w_e w u = 0 := by
  unfold w_e
  rw [z_y (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
lemma v_a {w u : ℝ} (hw : 0 < w) (hu : 1 - 7 * w / 8 ≤ u) :
    w_e w u = 0 := by
  unfold w_e
  have h1 : 1 ≤ (u - (1 - 15 * w / 16)) / (w / 16) := by
    rw [one_le_div (by linarith)]; linarith
  rw [y_5 h1, sub_self, mul_zero]
lemma v_b {w u : ℝ} (hw : 0 < w)
    (h1 : 15 * w / 16 ≤ u) (h2 : u ≤ 1 - 15 * w / 16) :
    w_e w u = 1 := by
  unfold w_e
  have ha : 1 ≤ (u - 7 * w / 8) / (w / 16) := by rw [one_le_div (by linarith)]; linarith
  have hb : (u - (1 - 15 * w / 16)) / (w / 16) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [y_5 ha, z_y hb]; ring
lemma v_k (w t : ℝ) : 0 ≤ w_j w t := by
  unfold w_j w_e
  exact mul_nonneg (w_f _) (by linarith [v_e ((fract t - (1 - 15 * w / 16)) / (w / 16))])
lemma j_r (w t : ℝ) : w_j w t ≤ 1 := by
  unfold w_j w_e
  have h1 := w_f ((fract t - 7 * w / 8) / (w / 16))
  have h2 := v_e ((fract t - 7 * w / 8) / (w / 16))
  have h3 := w_f ((fract t - (1 - 15 * w / 16)) / (w / 16))
  have h4 := v_e ((fract t - (1 - 15 * w / 16)) / (w / 16))
  nlinarith
lemma q_r {w : ℝ} (hw : 0 < w) (hw_lt : w < 1 / 4) : ContDiff ℝ 1 (w_j w) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases hfr : fract t = 0
  · have ht_int : t = (⌊t⌋ : ℝ) := by have : fract t = t - (⌊t⌋ : ℝ) := rfl; linarith
    have hev : w_j w =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (t - 7 * w / 8) (t + 7 * w / 8) from
        ⟨by linarith, by linarith⟩)] with s hs
      rcases lt_or_ge s t with hlt | hge
      · have hfl : ⌊s⌋ = ⌊t⌋ - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
        have hfr_s : 1 - 7 * w / 8 ≤ fract s := by
          have : fract s = s - (⌊s⌋ : ℝ) := rfl
          rw [this, hfl]; push_cast; linarith [hs.1]
        exact v_a hw hfr_s
      · have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hs.2]⟩
        have hfr_s : fract s ≤ 7 * w / 8 := by
          have : fract s = s - (⌊s⌋ : ℝ) := rfl
          rw [this, hfl]; linarith [hs.2]
        exact v_9 hw hfr_s
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hfr_pos : 0 < fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm hfr)
    let k := ⌊t⌋
    have hmem : t ∈ Ioo (k : ℝ) ((k : ℝ) + 1) :=
      ⟨by have : fract t = t - (k : ℝ) := rfl; linarith, Int.lt_floor_add_one t⟩
    have hev : w_j w =ᶠ[𝓝 t] fun s => w_e w (s - k) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
      have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
      unfold w_j
      have hfr_s : fract s = s - (k : ℝ) := by change s - (⌊s⌋ : ℝ) = s - (k : ℝ); rw [hfl]
      rw [hfr_s]
    exact (k_p.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev
def y_4 (w θ φ : ℝ) : ℝ := 1 - w_j w θ * w_j w φ
lemma k_v {w : ℝ} (hw : 0 < w) (hw_lt : w < 1 / 4) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => y_4 w p.1 p.2) :=
  contDiff_const.sub (((q_r hw hw_lt).comp contDiff_fst).mul
    ((q_r hw hw_lt).comp contDiff_snd))
lemma betaPlug_per_θ (w θ φ : ℝ) : y_4 w (θ + 1) φ = y_4 w θ φ := by
  simp [y_4, m_v]
lemma betaPlug_per_φ (w θ φ : ℝ) : y_4 w θ (φ + 1) = y_4 w θ φ := by
  simp [y_4, m_v]
lemma j_8 (w θ φ : ℝ) : 0 ≤ y_4 w θ φ := by
  unfold y_4
  have h1 := v_k w θ; have h2 := j_r w θ
  have h3 := v_k w φ; have h4 := j_r w φ
  nlinarith
lemma j_9 (w θ φ : ℝ) : y_4 w θ φ ≤ 1 := by
  unfold y_4; linarith [mul_nonneg (v_k w θ) (v_k w φ)]
lemma q_i {w θ φ : ℝ} (hw : 0 < w)
    (hθ1 : 15 * w / 16 ≤ fract θ) (hθ2 : fract θ ≤ 1 - 15 * w / 16)
    (hφ1 : 15 * w / 16 ≤ fract φ) (hφ2 : fract φ ≤ 1 - 15 * w / 16) :
    y_4 w θ φ = 0 := by
  unfold y_4 w_j
  rw [v_b hw hθ1 hθ2, v_b hw hφ1 hφ2]; ring
def u_8 (s : ℝ) : ℝ :=
  ramp (s / (epsPlug / 4)) * (1 - ramp ((s - 5 * epsPlug / 8) / (epsPlug / 4)))
def x_q (s : ℝ) : ℝ := u_8 (-s) - u_8 s
lemma q_b : ContDiff ℝ 1 u_8 := by
  unfold u_8
  exact ((x_i.of_le (by norm_num)).comp (contDiff_id.div_const _)).mul
    (contDiff_const.sub ((x_i.of_le (by norm_num)).comp ((contDiff_id.sub contDiff_const).div_const _)))
lemma k_e : ContDiff ℝ 1 x_q :=
  (q_b.comp contDiff_neg).sub q_b
lemma q_j (s : ℝ) : x_q (-s) = -x_q s := by
  unfold x_q; rw [neg_neg]; ring
lemma w_k {s : ℝ} (hs : s ≤ 0) : u_8 s = 0 := by
  unfold u_8
  rw [z_y (div_nonpos_of_nonpos_of_nonneg hs (by linarith [z_c])), zero_mul]
lemma j_u {s : ℝ} (hs : 7 * epsPlug / 8 ≤ s) : u_8 s = 0 := by
  unfold u_8
  have h1 : 1 ≤ (s - 5 * epsPlug / 8) / (epsPlug / 4) := by
    rw [one_le_div (by linarith [z_c])]; linarith
  rw [y_5 h1, sub_self, mul_zero]
lemma w_c : x_q (epsPlug / 2) = -1 := by
  unfold x_q
  rw [w_k (by linarith [z_c])]
  unfold u_8
  have h1 : 1 ≤ (epsPlug / 2) / (epsPlug / 4) := by rw [one_le_div (by linarith [z_c])]; linarith [z_c]
  have h2 : (epsPlug / 2 - 5 * epsPlug / 8) / (epsPlug / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [z_c]) (by linarith [z_c])
  rw [y_5 h1, z_y h2]; ring
lemma v_5 : x_q (-(epsPlug / 2)) = 1 := by
  rw [q_j, w_c]; ring
lemma j_h {s : ℝ} (hs : 7 * epsPlug / 8 ≤ |s|) : x_q s = 0 := by
  unfold x_q
  rcases le_or_gt 0 s with hpos | hneg
  · rw [abs_of_nonneg hpos] at hs
    rw [w_k (by linarith), j_u hs]; ring
  · rw [abs_of_neg hneg] at hs
    rw [j_u hs, w_k hneg.le]; ring
def y_k (s : ℝ) : ℝ :=
  ramp (((s ^ 2 - (epsPlug / 2) ^ 2) / ((7 * epsPlug / 8) ^ 2 - (epsPlug / 2) ^ 2)) ^ 2)
lemma k_c : ContDiff ℝ 1 y_k := by
  unfold y_k
  exact (x_i.of_le (by norm_num)).comp
    ((((contDiff_id.pow 2).sub contDiff_const).div_const _).pow 2)
lemma zam (s : ℝ) : y_k (-s) = y_k s := by
  unfold y_k; simp only [neg_sq]
lemma q_p (s : ℝ) : 0 ≤ y_k s := w_f _
lemma q_q (s : ℝ) : y_k s ≤ 1 := v_e _
lemma q_u {s : ℝ} (hs : 7 * epsPlug / 8 ≤ |s|) : y_k s = 1 := by
  unfold y_k
  refine y_5 ?_
  have hden : (0 : ℝ) < (7 * epsPlug / 8) ^ 2 - (epsPlug / 2) ^ 2 := by unfold epsPlug; norm_num
  have hs2 : (7 * epsPlug / 8) ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs s]; exact pow_le_pow_left₀ (by linarith [z_c]) hs 2
  have hq : 1 ≤ (s ^ 2 - (epsPlug / 2) ^ 2) / ((7 * epsPlug / 8) ^ 2 - (epsPlug / 2) ^ 2) := by
    rw [one_le_div hden]; linarith
  nlinarith
lemma x_y (s : ℝ) :
    y_k s = 0 ↔ s = -(epsPlug / 2) ∨ s = epsPlug / 2 := by
  unfold y_k
  rw [m_3]
  have hden : ((7 * epsPlug / 8) ^ 2 - (epsPlug / 2) ^ 2) ≠ 0 := by unfold epsPlug; norm_num
  constructor
  · intro hle
    have hsq : ((s ^ 2 - (epsPlug / 2) ^ 2) / ((7 * epsPlug / 8) ^ 2 - (epsPlug / 2) ^ 2)) ^ 2 = 0 :=
      le_antisymm hle (sq_nonneg _)
    have hdiv : (s ^ 2 - (epsPlug / 2) ^ 2) / ((7 * epsPlug / 8) ^ 2 - (epsPlug / 2) ^ 2) = 0 :=
      sq_eq_zero_iff.mp hsq
    have hnum : s ^ 2 - (epsPlug / 2) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hden
    have hfac : (s + epsPlug / 2) * (s - epsPlug / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num
def z_f (S : z_3) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (y_4 S.w q.1 q.2.1 * x_q q.2.2,
   y_4 S.w q.1 q.2.1 * x_q q.2.2 * S.wSusp q.1 q.2.1,
   1 - y_4 S.w q.1 q.2.1 * (1 - S.dM q.1 q.2.1) * (1 - y_k q.2.2))
lemma u_y (S : z_3) : ContDiff ℝ 1 (z_f S) := by
  unfold z_f
  have hproj : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hβ : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => y_4 S.w q.1 q.2.1) :=
    (k_v S.hw_pos (by linarith [S.hw_le])).comp hproj
  have hα : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => x_q q.2.2) :=
    k_e.comp (contDiff_snd.comp contDiff_snd)
  have hγ : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => y_k q.2.2) :=
    k_c.comp (contDiff_snd.comp contDiff_snd)
  have hwS : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => S.wSusp q.1 q.2.1) := S.hwSusp_c1.comp hproj
  have hdM : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => S.dM q.1 q.2.1) := S.hdM_c1.comp hproj
  exact (hβ.mul hα).prodMk (((hβ.mul hα).mul hwS).prodMk
    (contDiff_const.sub ((hβ.mul (contDiff_const.sub hdM)).mul (contDiff_const.sub hγ))))
lemma plugW_per_θ (S : z_3) (θ φ s : ℝ) :
    z_f S (θ + 1, φ, s) = z_f S (θ, φ, s) := by
  simp [z_f, betaPlug_per_θ, S.hwSusp_per_θ, S.hdM_per_θ]
lemma plugW_per_φ (S : z_3) (θ φ s : ℝ) :
    z_f S (θ, φ + 1, s) = z_f S (θ, φ, s) := by
  simp [z_f, betaPlug_per_φ, S.hwSusp_per_φ, S.hdM_per_φ]
lemma y_u (S : z_3) (θ φ s : ℝ) (m n : ℤ) :
    z_f S (θ + m, φ + n, s) = z_f S (θ, φ, s) := by
  have hm : ∀ a b, z_f S (a + m, b, s) = z_f S (a, b, s) := fun a b => by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [show a + ((k : ℝ) + 1) = (a + k) + 1 by ring, plugW_per_θ, ih]
    | pred k ih =>
      push_cast at ih ⊢
      have h := plugW_per_θ S (a + (-(k : ℝ) - 1)) b s
      rw [show a + (-(k : ℝ) - 1) + 1 = a + -(k : ℝ) by ring] at h
      rw [← h, ih]
  have hn : ∀ a b, z_f S (a, b + n, s) = z_f S (a, b, s) := fun a b => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [show b + ((k : ℝ) + 1) = (b + k) + 1 by ring, plugW_per_φ, ih]
    | pred k ih =>
      push_cast at ih ⊢
      have h := plugW_per_φ S a (b + (-(k : ℝ) - 1)) s
      rw [show b + (-(k : ℝ) - 1) + 1 = b + -(k : ℝ) by ring] at h
      rw [← h, ih]
  rw [hm, hn]
lemma zas (S : z_3) (θ φ s : ℝ) :
    z_f S (θ, φ, -s) = (-(z_f S (θ, φ, s)).1, -(z_f S (θ, φ, s)).2.1, (z_f S (θ, φ, s)).2.2) := by
  ext
  · simp [z_f, q_j]
  · simp [z_f, q_j]
  · simp [z_f, zam]
lemma y_x (S : z_3) {θ φ s : ℝ} (hs : 7 * epsPlug / 8 ≤ |s|) :
    z_f S (θ, φ, s) = (0, 0, 1) := by
  simp [z_f, j_h hs, q_u hs]
lemma u_g (S : z_3) {θ φ s : ℝ}
    (hθ1 : 15 * S.w / 16 ≤ fract θ) (hθ2 : fract θ ≤ 1 - 15 * S.w / 16)
    (hφ1 : 15 * S.w / 16 ≤ fract φ) (hφ2 : fract φ ≤ 1 - 15 * S.w / 16) :
    z_f S (θ, φ, s) = (0, 0, 1) := by
  simp [z_f, q_i S.hw_pos hθ1 hθ2 hφ1 hφ2]
lemma w_w (S : z_3) (q : ℝ × ℝ × ℝ) :
    0 ≤ (z_f S q).2.2 := by
  unfold z_f; dsimp only
  have hβ0 := j_8 S.w q.1 q.2.1; have hβ1 := j_9 S.w q.1 q.2.1
  have hd0 := S.hdM_nonneg q.1 q.2.1; have hd1 := S.hdM_le_one q.1 q.2.1
  have hγ0 := q_p q.2.2; have hγ1 := q_q q.2.2
  have hp1 : y_4 S.w q.1 q.2.1 * (1 - S.dM q.1 q.2.1) ≤ 1 := by nlinarith
  have hp0 : 0 ≤ y_4 S.w q.1 q.2.1 * (1 - S.dM q.1 q.2.1) := mul_nonneg hβ0 (by linarith)
  nlinarith
lemma x_j (S : z_3) (q : ℝ × ℝ × ℝ) :
    (z_f S q).2.2 = 0 ↔
    y_4 S.w q.1 q.2.1 = 1 ∧ S.dM q.1 q.2.1 = 0 ∧ (q.2.2 = -(epsPlug / 2) ∨ q.2.2 = epsPlug / 2) := by
  unfold z_f; dsimp only
  have hβ0 := j_8 S.w q.1 q.2.1; have hβ1 := j_9 S.w q.1 q.2.1
  have hd0 := S.hdM_nonneg q.1 q.2.1; have hd1 := S.hdM_le_one q.1 q.2.1
  have hγ0 := q_p q.2.2; have hγ1 := q_q q.2.2
  constructor
  · intro h0
    have hprod : y_4 S.w q.1 q.2.1 * (1 - S.dM q.1 q.2.1) * (1 - y_k q.2.2) = 1 := by linarith
    have h1 : y_4 S.w q.1 q.2.1 = 1 := by
      have hp : (1 - S.dM q.1 q.2.1) * (1 - y_k q.2.2) ≤ 1 := by nlinarith
      have hnn : 0 ≤ (1 - S.dM q.1 q.2.1) * (1 - y_k q.2.2) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [h1, one_mul] at hprod
    have h2 : 1 - S.dM q.1 q.2.1 = 1 := by nlinarith
    have h3 : 1 - y_k q.2.2 = 1 := by nlinarith
    exact ⟨h1, by linarith, (x_y q.2.2).mp (by linarith)⟩
  · rintro ⟨h1, h2, h3⟩
    have hγ : y_k q.2.2 = 0 := (x_y q.2.2).mpr h3
    rw [h1, h2, hγ]; ring
lemma k_7 (S : z_3) (q : ℝ × ℝ × ℝ) : z_f S q ≠ 0 := by
  intro h0
  have h3 : (z_f S q).2.2 = 0 := by rw [h0]; rfl
  obtain ⟨hβ, _, hs⟩ := (x_j S q).mp h3
  have h1 : (z_f S q).1 = 0 := by rw [h0]; rfl
  unfold z_f at h1; dsimp only at h1
  rw [hβ, one_mul] at h1
  rcases hs with hs | hs
  · rw [hs, v_5] at h1; norm_num at h1
  · rw [hs, w_c] at h1; norm_num at h1
lemma x_k (S : z_3) {θ φ : ℝ} (hd : S.dM θ φ = 0) :
    (|z_0 φ| < S.w ∨ |z_0 θ| < S.w) ∧ y_4 S.w θ φ = 1 := by
  have hnot_sq : ¬ (7 * S.w / 8 < fract θ ∧ fract θ < 1 - 7 * S.w / 8 ∧
      7 * S.w / 8 < fract φ ∧ fract φ < 1 - 7 * S.w / 8) := fun h => by
    have hpos := S.hdM_pos_square (θ := θ) (φ := φ) (by linarith [h.1, S.hw_pos])
      (by linarith [h.2.2.1, S.hw_pos]) (by linarith [h.2.2.2, S.hw_pos])
    linarith
  have hfrac_to_modQ : ∀ x : ℝ, (fract x ≤ 7 * S.w / 8 ∨ 1 - 7 * S.w / 8 ≤ fract x) →
      |z_0 x| < S.w ∧ w_j S.w x = 0 := fun x hx => by
    rcases hx with hle | hge
    · refine ⟨?_, v_9 S.hw_pos hle⟩
      have hmq : z_0 x = fract x := by
        conv_lhs => rw [show x = fract x + (⌊x⌋ : ℝ) by change x = (x - (⌊x⌋ : ℝ)) + (⌊x⌋ : ℝ); ring]
        rw [y_p]
        exact z_2 (t := fract x) (by linarith [Int.fract_nonneg x]) (by linarith [S.hw_le])
      rw [hmq, abs_of_nonneg (Int.fract_nonneg x)]; linarith [S.hw_pos]
    · refine ⟨?_, v_a S.hw_pos hge⟩
      have hmq : z_0 x = fract x - 1 := by
        conv_lhs => rw [show x = (fract x - 1) + ((⌊x⌋ + 1 : ℤ) : ℝ) by
          push_cast; change x = (x - (⌊x⌋ : ℝ) - 1) + ((⌊x⌋ : ℝ) + 1); ring]
        rw [y_p]
        exact z_2 (t := fract x - 1) (by linarith [S.hw_le]) (by linarith [Int.fract_lt_one x])
      rw [hmq, abs_of_neg (by linarith [Int.fract_lt_one x])]; linarith [S.hw_pos]
  by_cases hθ : fract θ ≤ 7 * S.w / 8 ∨ 1 - 7 * S.w / 8 ≤ fract θ
  · obtain ⟨hmq, heta⟩ := hfrac_to_modQ θ hθ
    exact ⟨Or.inr hmq, by simp [y_4, heta]⟩
  · have hφ : fract φ ≤ 7 * S.w / 8 ∨ 1 - 7 * S.w / 8 ≤ fract φ := by
      by_contra hc; push Not at hθ hc
      exact hnot_sq ⟨hθ.1, hθ.2, hc.1, hc.2⟩
    obtain ⟨hmq, heta⟩ := hfrac_to_modQ φ hφ
    exact ⟨Or.inl hmq, by simp [y_4, heta]⟩
lemma y_e (S : z_3) :
    ∃ M K : ℝ≥0, (∀ q, ‖-z_f S q‖ ≤ M) ∧ LipschitzWith K (fun q => -z_f S q) := by
  have hc1 := (u_y S).neg
  have hcont := hc1.continuous
  have hDf := hc1.continuous_fderiv one_ne_zero
  let B : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-epsPlug) epsPlug)
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C0, hC0⟩ := hB.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨C1, hC1⟩ := hB.exists_bound_of_continuousOn hDf.continuousOn
  have hM_val : ∀ q, ‖-z_f S q‖ ≤ max (max C0 1) 0 := fun q => by
    by_cases hs : |q.2.2| ≤ epsPlug
    · have hper : -z_f S q = -z_f S (fract q.1, fract q.2.1, q.2.2) := by
        have h1 : q.1 = fract q.1 + (⌊q.1⌋ : ℝ) := by change q.1 = q.1 - (⌊q.1⌋ : ℝ) + (⌊q.1⌋ : ℝ); ring
        have h2 : q.2.1 = fract q.2.1 + (⌊q.2.1⌋ : ℝ) := by change q.2.1 = q.2.1 - (⌊q.2.1⌋ : ℝ) + (⌊q.2.1⌋ : ℝ); ring
        conv_lhs => rw [show q = (q.1, q.2.1, q.2.2) from rfl, h1, h2]
        rw [y_u]
      rw [hper]
      have hmem : (fract q.1, fract q.2.1, q.2.2) ∈ B :=
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
         ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.mp hs⟩
      exact (hC0 _ hmem).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hge : 7 * epsPlug / 8 ≤ |q.2.2| := by linarith [not_le.mp hs, z_c]
      rw [show q = (q.1, q.2.1, q.2.2) from rfl, y_x S hge]
      have hnorm : ‖-((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hnorm]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hK_val : ∀ q, ‖fderiv ℝ (fun p => -z_f S p) q‖ ≤ max C1 0 := fun q => by
    by_cases hs : |q.2.2| ≤ epsPlug
    · let shift : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun p => (p.1 + (⌊q.1⌋ : ℝ), p.2.1 + (⌊q.2.1⌋ : ℝ), p.2.2)
      let q0 : ℝ × ℝ × ℝ := (fract q.1, fract q.2.1, q.2.2)
      have hcomp : (fun p => -z_f S p) ∘ shift = fun p => -z_f S p := by
        ext ⟨a, b, c⟩ <;> simp [shift, y_u]
      have hfd_sh : HasFDerivAt shift (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) q0 := by
        have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := q0)).add_const (⌊q.1⌋ : ℝ)
        have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q0.2)).comp q0 hasFDerivAt_snd).add_const (⌊q.2.1⌋ : ℝ)
        have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := q0.2)).comp q0 hasFDerivAt_snd
        have hp := h1.prodMk (h2.prodMk h3)
        have heq : (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) =
            ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by ext <;> simp
        rwa [heq] at hp
      have hsh_q0 : shift q0 = q := by
        ext
        · simp only [shift, q0, fract]; ring
        · simp only [shift, q0, fract]; ring
        · rfl
      have hfd_q := (hc1.differentiable one_ne_zero q).hasFDerivAt
      rw [← hsh_q0] at hfd_q
      have hfd_comp := hfd_q.comp q0 hfd_sh
      rw [hcomp, ContinuousLinearMap.comp_id] at hfd_comp
      have hfdeq : fderiv ℝ (fun p => -z_f S p) q = fderiv ℝ (fun p => -z_f S p) q0 := by
        have := hfd_comp.fderiv.symm; rwa [hsh_q0] at this
      rw [hfdeq]
      have hmem : q0 ∈ B :=
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
         ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.mp hs⟩
      exact (hC1 _ hmem).trans (le_max_left _ _)
    · have hgt : 7 * epsPlug / 8 < |q.2.2| := by linarith [not_le.mp hs, z_c]
      have hev : (fun p => -z_f S p) =ᶠ[𝓝 q] fun _ => -((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
        have hopen : IsOpen {p : ℝ × ℝ × ℝ | 7 * epsPlug / 8 < |p.2.2|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.comp continuous_snd))
        filter_upwards [hopen.mem_nhds hgt] with p hp
        rw [show p = (p.1, p.2.1, p.2.2) from rfl, y_x S hp.le]
      rw [hev.fderiv_eq, (hasFDerivAt_const _ q).fderiv, norm_zero]
      exact le_max_right _ _
  refine ⟨⟨max (max C0 1) 0, le_max_right _ _⟩, ⟨max C1 0, le_max_right _ _⟩, hM_val, ?_⟩
  exact lipschitzWith_of_nnnorm_fderiv_le (hc1.differentiable one_ne_zero) fun q => by
    exact_mod_cast hK_val q
def j_0 (S : z_3) (u : Space) : Space :=
  if h1 : u ∈ x_p S.w then
    let q := Classical.choose h1
    z_9 q (z_f S q)
  else if h2 : u ∈ x_s S.w then
    let q := Classical.choose h2
    y_o q (z_f S q)
  else !₂[(0 : ℝ), 0, 1]
def v_r (S : z_3) (u : Space) : Space := -j_0 S u
lemma phi1JacMap_per_θ (θ φ s : ℝ) (k : ℤ) (v : ℝ × ℝ × ℝ) :
    z_9 (θ + k, φ, s) v = z_9 (θ, φ, s) v := by
  ext i; fin_cases i <;>
    simp [z_9, z_5 cx1'_per, z_5 cy1'_per,
      z_5 cx1''_per, z_5 cy1''_per, z_5 Z1'_per]
lemma phi2JacMap_per_φ (θ φ s : ℝ) (k : ℤ) (v : ℝ × ℝ × ℝ) :
    y_o (θ, φ + k, s) v = y_o (θ, φ, s) v := by
  unfold y_o swap90; dsimp only
  simp only [ContinuousLinearMap.comp_apply]
  rw [phi1JacMap_per_θ]
lemma w_9 {θ φ s : ℝ} (hθ : |θ| ≤ 1 / 4) (v : ℝ × ℝ × ℝ) :
    z_9 (θ, φ, s) v = !₂[v.1, v.2.1, v.2.2] := by
  have hm := abs_le.mp hθ
  ext i; fin_cases i <;>
    simp [z_9, Z1', cx1'_L hm, cy1'_L hm, cx1''_L hm, cy1''_L hm]
lemma u_z {θ φ s : ℝ} (hφ : |φ| ≤ 1 / 4) (v : ℝ × ℝ × ℝ) :
    y_o (θ, φ, s) v = !₂[v.1, v.2.1, v.2.2] := by
  unfold y_o
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, u_c, swap90]
  rw [w_9 hφ, q_e]
  ext i; fin_cases i <;> simp
lemma k_a (q : ℝ × ℝ × ℝ) : z_9 q (0, 0, 1) = !₂[(0 : ℝ), 0, 1] := by
  ext i; fin_cases i <;> simp [z_9]
lemma k_9 (q : ℝ × ℝ × ℝ) : y_o q (0, 0, 1) = !₂[(0 : ℝ), 0, 1] := by
  unfold y_o
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, u_c, swap90]
  rw [q_e]
  ext i; fin_cases i <;> simp [z_9]
lemma v_n (S : z_3) {q : ℝ × ℝ × ℝ} (hq : q ∈ dom1 S.w) :
    j_0 S (phi1 q) = z_9 q (z_f S q) := by
  have hmem : phi1 q ∈ x_p S.w := ⟨q, hq, rfl⟩
  unfold j_0; rw [dif_pos hmem]
  have hspec := Classical.choose_spec hmem
  set q' := Classical.choose hmem
  obtain ⟨⟨k, hk⟩, hφ, hs⟩ := w_d S.hw_le hspec.1.1 hq.1 hspec.2
  have hq_eq : q = (q'.1 + k, q'.2.1, q'.2.2) := Prod.ext hk (Prod.ext hφ.symm hs.symm)
  rw [hq_eq, phi1JacMap_per_θ, show (q'.1 + k, q'.2.1, q'.2.2) = (q'.1 + k, q'.2.1 + (0 : ℤ), q'.2.2) by simp,
    y_u]
lemma u_r (S : z_3) {q : ℝ × ℝ × ℝ} (hq : q ∈ dom2 S.w) :
    j_0 S (phi2 q) = y_o q (z_f S q) := by
  by_cases h1 : phi2 q ∈ x_p S.w
  · obtain ⟨q', hq', heq⟩ := h1
    rw [← heq, v_n S hq']
    obtain ⟨hθ1, hφ2, heq1, heq2, hs⟩ := v_u S.hw_le hq'.1 hq'.2 hq.1 hq.2 heq
    have hq'_eq : q' = (z_0 q'.1 + (⌊q'.1 + 1 / 4⌋ : ℝ), q'.2.1, q'.2.2) :=
      Prod.ext (z_1 q'.1) (Prod.ext rfl rfl)
    have hq_eq : q = (q.1, z_0 q.2.1 + (⌊q.2.1 + 1 / 4⌋ : ℝ), q.2.2) :=
      Prod.ext rfl (Prod.ext (z_1 q.2.1) rfl)
    have hsmall1 : |z_0 q'.1| ≤ 1 / 4 := by linarith [hθ1, S.hw_le]
    have hsmall2 : |z_0 q.2.1| ≤ 1 / 4 := by linarith [hφ2, S.hw_le]
    rw [hq'_eq, phi1JacMap_per_θ, w_9 hsmall1]
    rw [hq_eq, phi2JacMap_per_φ, u_z hsmall2]
    have hW1 : z_f S (z_0 q'.1 + (⌊q'.1 + 1 / 4⌋ : ℝ), q'.2.1, q'.2.2) =
        z_f S (z_0 q'.1, q'.2.1, q'.2.2) := by
      have := y_u S (z_0 q'.1) q'.2.1 q'.2.2 ⌊q'.1 + 1 / 4⌋ 0; simpa using this
    have hW2 : z_f S (q.1, z_0 q.2.1 + (⌊q.2.1 + 1 / 4⌋ : ℝ), q.2.2) =
        z_f S (q.1, z_0 q.2.1, q.2.2) := by
      have := y_u S q.1 (z_0 q.2.1) q.2.2 0 ⌊q.2.1 + 1 / 4⌋; simpa using this
    rw [hW1, hW2, heq1, heq2, hs]
  · have hmem : phi2 q ∈ x_s S.w := ⟨q, hq, rfl⟩
    unfold j_0; rw [dif_neg h1, dif_pos hmem]
    have hspec := Classical.choose_spec hmem
    set q' := Classical.choose hmem
    obtain ⟨hθ, ⟨k, hk⟩, hs⟩ := v_s S.hw_le hspec.1.1 hq.1 hspec.2
    have hq_eq : q = (q'.1, q'.2.1 + k, q'.2.2) := Prod.ext hθ.symm (Prod.ext hk hs.symm)
    rw [hq_eq, phi2JacMap_per_φ,
      show (q'.1, q'.2.1 + k, q'.2.2) = (q'.1 + (0 : ℤ), q'.2.1 + k, q'.2.2) by simp,
      y_u]
lemma w_2 (S : z_3) {u : Space}
    (h1 : u ∉ x_p S.w) (h2 : u ∉ x_s S.w) : j_0 S u = !₂[(0 : ℝ), 0, 1] := by
  unfold j_0; rw [dif_neg h1, dif_neg h2]
def zbb (w : ℝ) : Set Space :=
  phi1 '' (Icc (0 : ℝ) 1 ×ˢ (Icc (-(15 * w / 16)) (15 * w / 16) ×ˢ Icc (-(7 * epsPlug / 8)) (7 * epsPlug / 8)))
def zba (w : ℝ) : Set Space :=
  phi2 '' (Icc (-(15 * w / 16)) (15 * w / 16) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-(7 * epsPlug / 8)) (7 * epsPlug / 8)))
lemma m_p (w : ℝ) : IsCompact (zbb w ∪ zba w) :=
  ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image w_y.continuous).union
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image k_8.continuous)
lemma q_z (S : z_3) {u : Space}
    (hu : u ∉ zbb S.w ∪ zba S.w) : j_0 S u = !₂[(0 : ℝ), 0, 1] := by
  by_cases h1 : u ∈ x_p S.w
  · obtain ⟨q, hq, rfl⟩ := h1
    rw [v_n S hq]
    by_cases hs : 7 * epsPlug / 8 ≤ |q.2.2|
    · rw [show q = (q.1, q.2.1, q.2.2) from rfl, y_x S hs, k_a]
    · push Not at hs
      have hφ_gt : 15 * S.w / 16 < |q.2.1| := by
        by_contra hle; push Not at hle
        apply hu; left
        refine ⟨(fract q.1, q.2.1, q.2.2),
          ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.mp hle, abs_le.mp hs.le⟩, ?_⟩
        have hper := phi1_per_θ (fract q.1) q.2.1 q.2.2 ⌊q.1⌋
        have heq : fract q.1 + (⌊q.1⌋ : ℝ) = q.1 := by change q.1 - (⌊q.1⌋ : ℝ) + (⌊q.1⌋ : ℝ) = q.1; ring
        rw [heq] at hper; exact hper.symm
      have hθ_gt : 15 * S.w / 16 < |z_0 q.1| := by
        by_contra hle; push Not at hle
        apply hu; right
        have hsmall1 : |z_0 q.1| ≤ 1 / 4 := by linarith [S.hw_le]
        have hsmall2 : |q.2.1| ≤ 1 / 4 := by linarith [hq.1, S.hw_le]
        have hphi_eq : phi1 q = phi2 (z_0 q.1, fract q.2.1, q.2.2) := by
          have hp1 : phi1 q = phi1 (z_0 q.1, q.2.1, q.2.2) := by
            conv_lhs => rw [show q = (q.1, q.2.1, q.2.2) from rfl, z_1 q.1]
            exact phi1_per_θ _ _ _ _
          have hp2 : phi2 (z_0 q.1, fract q.2.1, q.2.2) = phi2 (z_0 q.1, q.2.1, q.2.2) := by
            have := phi2_per_φ (z_0 q.1) (fract q.2.1) q.2.2 ⌊q.2.1⌋
            have heq : fract q.2.1 + (⌊q.2.1⌋ : ℝ) = q.2.1 := by change q.2.1 - (⌊q.2.1⌋ : ℝ) + (⌊q.2.1⌋ : ℝ) = q.2.1; ring
            rw [heq] at this; exact this.symm
          rw [hp1, hp2, w_h hsmall1, w_g hsmall2]
        exact ⟨(z_0 q.1, fract q.2.1, q.2.2),
          ⟨abs_le.mp hle, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.mp hs.le⟩, hphi_eq.symm⟩
      have hφ_mq : z_0 q.2.1 = q.2.1 :=
        z_2 (by linarith [(abs_lt.mp hq.1).1, S.hw_le]) (by linarith [(abs_lt.mp hq.1).2, S.hw_le])
      have hθm := z_n (c := 15 * S.w / 16) (by linarith [S.hw_le]) hθ_gt.le
      have hφm := z_n (c := 15 * S.w / 16) (by linarith [S.hw_le]) (by rw [hφ_mq]; exact hφ_gt.le)
      rw [show q = (q.1, q.2.1, q.2.2) from rfl, u_g S hθm.1 hθm.2 hφm.1 hφm.2, k_a]
  · by_cases h2 : u ∈ x_s S.w
    · obtain ⟨q, hq, rfl⟩ := h2
      rw [u_r S hq]
      by_cases hs : 7 * epsPlug / 8 ≤ |q.2.2|
      · rw [show q = (q.1, q.2.1, q.2.2) from rfl, y_x S hs, k_9]
      · push Not at hs
        have hθ_gt : 15 * S.w / 16 < |q.1| := by
          by_contra hle; push Not at hle
          apply hu; right
          refine ⟨(q.1, fract q.2.1, q.2.2),
            ⟨abs_le.mp hle, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.mp hs.le⟩, ?_⟩
          have hper := phi2_per_φ q.1 (fract q.2.1) q.2.2 ⌊q.2.1⌋
          have heq : fract q.2.1 + (⌊q.2.1⌋ : ℝ) = q.2.1 := by change q.2.1 - (⌊q.2.1⌋ : ℝ) + (⌊q.2.1⌋ : ℝ) = q.2.1; ring
          rw [heq] at hper; exact hper.symm
        have hφ_gt : 15 * S.w / 16 < |z_0 q.2.1| := by
          by_contra hle; push Not at hle
          apply hu; left
          have hsmall1 : |q.1| ≤ 1 / 4 := by linarith [hq.1, S.hw_le]
          have hsmall2 : |z_0 q.2.1| ≤ 1 / 4 := by linarith [S.hw_le]
          have hphi_eq : phi2 q = phi1 (fract q.1, z_0 q.2.1, q.2.2) := by
            have hp2 : phi2 q = phi2 (q.1, z_0 q.2.1, q.2.2) := by
              conv_lhs => rw [show q = (q.1, q.2.1, q.2.2) from rfl, z_1 q.2.1]
              exact phi2_per_φ _ _ _ _
            have hp1 : phi1 (fract q.1, z_0 q.2.1, q.2.2) = phi1 (q.1, z_0 q.2.1, q.2.2) := by
              have := phi1_per_θ (fract q.1) (z_0 q.2.1) q.2.2 ⌊q.1⌋
              have heq : fract q.1 + (⌊q.1⌋ : ℝ) = q.1 := by change q.1 - (⌊q.1⌋ : ℝ) + (⌊q.1⌋ : ℝ) = q.1; ring
              rw [heq] at this; exact this.symm
            rw [hp2, hp1, w_g hsmall2, w_h hsmall1]
          exact ⟨(fract q.1, z_0 q.2.1, q.2.2),
            ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.mp hle, abs_le.mp hs.le⟩, hphi_eq.symm⟩
        have hθ_mq : z_0 q.1 = q.1 :=
          z_2 (by linarith [(abs_lt.mp hq.1).1, S.hw_le]) (by linarith [(abs_lt.mp hq.1).2, S.hw_le])
        have hθm := z_n (c := 15 * S.w / 16) (by linarith [S.hw_le]) (by rw [hθ_mq]; exact hθ_gt.le)
        have hφm := z_n (c := 15 * S.w / 16) (by linarith [S.hw_le]) hφ_gt.le
        rw [show q = (q.1, q.2.1, q.2.2) from rfl, u_g S hθm.1 hθm.2 hφm.1 hφm.2, k_9]
    · exact w_2 S h1 h2
lemma v_o {v : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (fun q => z_9 q (v q)) := by
  have hpi : ∀ i : Fin 3, ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => z_9 q (v q) i) := fun i => by
    have hv1 : ContDiff ℝ 1 (fun q => (v q).1) := contDiff_fst.comp hv
    have hv2 : ContDiff ℝ 1 (fun q => (v q).2.1) := (contDiff_fst.comp contDiff_snd).comp hv
    have hv3 : ContDiff ℝ 1 (fun q => (v q).2.2) := (contDiff_snd.comp contDiff_snd).comp hv
    have hcx1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => cx1' q.1) := (u_u.2.1.of_le (by norm_num)).comp contDiff_fst
    have hcy1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => cy1' q.1) := (w_o.2.1.of_le (by norm_num)).comp contDiff_fst
    have hcx2 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => cx1'' q.1) := u_u.2.2.comp contDiff_fst
    have hcy2 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => cy1'' q.1) := w_o.2.2.comp contDiff_fst
    have hZ1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => Z1' q.1) := (Z1'_contDiff.of_le (by norm_num)).comp contDiff_fst
    fin_cases i
    · change ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => (cx1' q.1 - q.2.1 * cy1'' q.1) * (v q).1 + (-cy1' q.1) * (v q).2.1)
      exact ((hcx1.sub ((contDiff_fst.comp contDiff_snd).mul hcy2)).mul hv1).add (hcy1.neg.mul hv2)
    · change ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => (cy1' q.1 + q.2.1 * cx1'' q.1) * (v q).1 + cx1' q.1 * (v q).2.1)
      exact ((hcy1.add ((contDiff_fst.comp contDiff_snd).mul hcx2)).mul hv1).add (hcx1.mul hv2)
    · change ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => Z1' q.1 * (v q).1 + (v q).2.2)
      exact (hZ1.mul hv1).add hv3
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr hpi)
lemma j_n (S : z_3) : ContDiff ℝ 1 (v_r S) := by
  refine ContDiff.neg ?_
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases h1 : u ∈ x_p S.w
  · obtain ⟨q, hq, rfl⟩ := h1
    obtain ⟨V, g, hV_open, hmem, _, hg_c2, _, hg_inv⟩ := q_0 S.hw_le hq
    have hc : ContDiffAt ℝ 1 (fun y => z_9 (g y) (z_f S (g y))) (phi1 q) :=
      (v_o (u_y S)).contDiffAt.comp (phi1 q) (hg_c2.of_le (by norm_num))
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [hV_open.mem_nhds hmem] with y hy
    obtain ⟨hdom, hinv⟩ := hg_inv y hy
    conv_lhs => rw [← hinv]
    rw [v_n S hdom]
  · by_cases h2 : u ∈ x_s S.w
    · obtain ⟨q, hq, rfl⟩ := h2
      obtain ⟨V, g, hV_open, hmem, _, hg_c2, _, hg_inv⟩ := j_o S.hw_le hq
      have hphi2_c1 : ContDiff ℝ 1 (fun p => y_o p (z_f S p)) := by
        have hsw : ContDiff ℝ 1 swap90 :=
          (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_fst.neg).prodMk (contDiff_snd.comp contDiff_snd).neg)
        have hinner : ContDiff ℝ 1 (fun p => z_9 (swap90 p) (x_u (z_f S p))) := by
          let swapInv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (-p.2.1, p.1, -p.2.2)
          have hswI : ContDiff ℝ 1 swapInv :=
            (contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd).neg)
          have hsw_inv : ∀ p, swapInv (swap90 p) = p := fun ⟨a, b, c⟩ => by simp [swapInv, swap90]
          have heq : (fun p => z_9 (swap90 p) (x_u (z_f S p))) =
              (fun r => z_9 r (x_u (z_f S (swapInv r)))) ∘ swap90 := by
            ext p; simp only [Function.comp_def, hsw_inv]
          rw [heq]
          exact (v_o (x_u.contDiff.comp ((u_y S).comp hswI))).comp hsw
        exact u_n.contDiff.comp hinner
      have hc : ContDiffAt ℝ 1 (fun y => y_o (g y) (z_f S (g y))) (phi2 q) :=
        hphi2_c1.contDiffAt.comp (phi2 q) (hg_c2.of_le (by norm_num))
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [hV_open.mem_nhds hmem] with y hy
      obtain ⟨hdom, hinv⟩ := hg_inv y hy
      conv_lhs => rw [← hinv]
      rw [u_r S hdom]
    · have hu_out : u ∉ zbb S.w ∪ zba S.w := by
        intro hc
        rcases hc with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · exact h1 ⟨q, ⟨by have := abs_le.mpr hq.2.1; linarith [S.hw_pos],
            by have := abs_le.mpr hq.2.2; linarith [z_c]⟩, rfl⟩
        · exact h2 ⟨q, ⟨by have := abs_le.mpr hq.1; linarith [S.hw_pos],
            by have := abs_le.mpr hq.2.2; linarith [z_c]⟩, rfl⟩
      have hopen : IsOpen (zbb S.w ∪ zba S.w)ᶜ := (m_p S.w).isClosed.isOpen_compl
      refine (contDiffAt_const (c := !₂[(0 : ℝ), 0, 1])).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hu_out] with y hy
      exact q_z S hy
lemma q_8 (S : z_3) {u : Space}
    (hu : ¬ (|u 0| < 5 / 8 ∧ |u 1| < 5 / 8 ∧ |u 2| < 5 / 8)) :
    v_r S u = !₂[(0 : ℝ), 0, -1] := by
  have h1 : u ∉ x_p S.w := fun ⟨q, hq, hEq⟩ => hu (hEq ▸ v_f S.hw_le hq.1 hq.2)
  have h2 : u ∉ x_s S.w := fun ⟨q, hq, hEq⟩ => hu (hEq ▸ u_h S.hw_le hq.1 hq.2)
  unfold v_r; rw [w_2 S h1 h2]
  ext i; fin_cases i <;> simp
lemma zaj (S : z_3) (u : Space) : v_r S u ≠ 0 := by
  unfold v_r; rw [neg_ne_zero]
  by_cases h1 : u ∈ x_p S.w
  · obtain ⟨q, hq, rfl⟩ := h1
    rw [v_n S hq]
    intro h0
    have hL : u_s S.hw_le q hq.1 (z_f S q) = 0 := h0
    exact k_7 S q ((u_s S.hw_le q hq.1).injective (by simpa using hL))
  · by_cases h2 : u ∈ x_s S.w
    · obtain ⟨q, hq, rfl⟩ := h2
      rw [u_r S hq]
      intro h0
      have h1' : z_9 (swap90 q) (x_u (z_f S q)) = 0 := u_n.injective (by simpa [y_o] using h0)
      have hq' : |(swap90 q).2.1| < S.w := by simpa [swap90] using hq.1
      have h2' : x_u (z_f S q) = 0 :=
        (u_s S.hw_le (swap90 q) hq').injective (by
          change z_9 (swap90 q) (x_u (z_f S q)) = z_9 (swap90 q) 0
          rw [map_zero]; exact h1')
      have h3' : z_f S q = 0 := by
        rw [u_c] at h2'
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h2'; simp [swap90] at this; exact this
        · have := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h2'; simp [swap90] at this; exact this
        · have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h2'; simp [swap90] at this; exact this
      exact k_7 S q h3'
    · rw [w_2 S h1 h2]
      intro h0
      have := congrArg (fun v : Space => v 2) h0
      simp at this
def phiN (w : ℝ) (q : ℝ × ℝ × ℝ) : Space :=
  if |z_0 q.2.1| < w then phi1 (q.1, z_0 q.2.1, q.2.2)
  else phi2 (z_0 q.1, q.2.1, q.2.2)
lemma y_8 {w : ℝ} {q : ℝ × ℝ × ℝ} (hφ : |z_0 q.2.1| < w) :
    phiN w q = phi1 (q.1, z_0 q.2.1, q.2.2) := by
  unfold phiN; rw [if_pos hφ]
lemma y_7 {w : ℝ} (hw_le : w ≤ 1 / 10000000) {q : ℝ × ℝ × ℝ}
    (hθ : |z_0 q.1| < w) :
    phiN w q = phi2 (z_0 q.1, q.2.1, q.2.2) := by
  unfold phiN
  split_ifs with hφ
  · have hsmall1 : |z_0 q.1| ≤ 1 / 4 := by linarith
    have hsmall2 : |z_0 q.2.1| ≤ 1 / 4 := by linarith
    have h1 : phi1 (q.1, z_0 q.2.1, q.2.2) = phi1 (z_0 q.1, z_0 q.2.1, q.2.2) := by
      conv_lhs => rw [z_1 q.1]
      exact phi1_per_θ _ _ _ _
    have h2 : phi2 (z_0 q.1, q.2.1, q.2.2) = phi2 (z_0 q.1, z_0 q.2.1, q.2.2) := by
      conv_lhs => rw [z_1 q.2.1]
      exact phi2_per_φ _ _ _ _
    rw [h1, h2, w_h hsmall1, w_g hsmall2]
  · rfl
lemma j_a {w : ℝ} (hw_le : w ≤ 1 / 10000000) {q : ℝ × ℝ × ℝ}
    (hN : |z_0 q.2.1| < w ∨ |z_0 q.1| < w) (hs : |q.2.2| < epsPlug) :
    phiN w q ∈ x_p w ∪ x_s w := by
  rcases hN with hφ | hθ
  · left; rw [y_8 hφ]; exact ⟨(q.1, z_0 q.2.1, q.2.2), ⟨hφ, hs⟩, rfl⟩
  · right; rw [y_7 hw_le hθ]; exact ⟨(z_0 q.1, q.2.1, q.2.2), ⟨hθ, hs⟩, rfl⟩
lemma w_l {w : ℝ} (hw_le : w ≤ 1 / 10000000) {q : ℝ × ℝ × ℝ}
    (hN : |z_0 q.2.1| < w ∨ |z_0 q.1| < w) (hs : |q.2.2| = epsPlug) :
    phiN w q ∉ x_p w ∪ x_s w := by
  rintro (⟨q', hq', heq⟩ | ⟨q', hq', heq⟩)
  · rcases hN with hφ | hθ
    · rw [y_8 hφ] at heq
      obtain ⟨_, _, hseq⟩ := w_d hw_le hq'.1 hφ heq
      have hlt := hq'.2; rw [hseq] at hlt; linarith
    · rw [y_7 hw_le hθ] at heq
      have hx : pi1x q'.1 q'.2.1 = -cy1 q.2.1 + z_0 q.1 * cx1' q.2.1 := by
        have := congrArg (fun u : Space => u 0) heq; rw [z_t] at this; simpa [phi1] using this
      have hy : pi1y q'.1 q'.2.1 = cx1 q.2.1 + z_0 q.1 * cy1' q.2.1 := by
        have := congrArg (fun u : Space => u 1) heq; rw [z_t] at this; simpa [phi1] using this
      have hz : Z1 q'.1 + q'.2.2 = -Z1 q.2.1 + q.2.2 := by
        have := congrArg (fun u : Space => u 2) heq; rw [z_t] at this; simpa [phi1] using this
      rcases y_j hw_le hq'.1 hθ hx hy with hsmall | hsep
      · have hZ1 : Z1 q'.1 = 0 := by
          rw [z_1 q'.1, z_5 u_5]; unfold Z1
          rw [j_g (abs_le.mp (by linarith [hsmall.1]))]; norm_num
        have hZ2 : Z1 q.2.1 = 0 := by
          rw [z_1 q.2.1, z_5 u_5]; unfold Z1
          rw [j_g (abs_le.mp (by linarith [hsmall.2.1]))]; norm_num
        have hseq : q'.2.2 = q.2.2 := by linarith
        have hlt := hq'.2; rw [hseq] at hlt; linarith
      · have hdiff : q.2.2 - q'.2.2 < 2 * epsPlug := by linarith [(abs_le.mp hs.le).2, (abs_lt.mp hq'.2).1]
        linarith
  · rcases hN with hφ | hθ
    · rw [y_8 hφ] at heq
      have hx : pi1x q.1 (z_0 q.2.1) = -cy1 q'.2.1 + q'.1 * cx1' q'.2.1 := by
        have := congrArg (fun u : Space => u 0) heq.symm; rw [z_t] at this; simpa [phi1] using this
      have hy : pi1y q.1 (z_0 q.2.1) = cx1 q'.2.1 + q'.1 * cy1' q'.2.1 := by
        have := congrArg (fun u : Space => u 1) heq.symm; rw [z_t] at this; simpa [phi1] using this
      have hz : Z1 q.1 + q.2.2 = -Z1 q'.2.1 + q'.2.2 := by
        have := congrArg (fun u : Space => u 2) heq.symm; rw [z_t] at this; simpa [phi1] using this
      rcases y_j hw_le hφ hq'.1 hx hy with hsmall | hsep
      · have hZ1 : Z1 q.1 = 0 := by
          rw [z_1 q.1, z_5 u_5]; unfold Z1
          rw [j_g (abs_le.mp (by linarith [hsmall.1]))]; norm_num
        have hZ2 : Z1 q'.2.1 = 0 := by
          rw [z_1 q'.2.1, z_5 u_5]; unfold Z1
          rw [j_g (abs_le.mp (by linarith [hsmall.2.1]))]; norm_num
        have hseq : q'.2.2 = q.2.2 := by linarith
        have hlt := hq'.2; rw [hseq] at hlt; linarith
      · have hdiff : q'.2.2 - q.2.2 < 2 * epsPlug := by linarith [(abs_lt.mp hq'.2).2, (abs_le.mp hs.le).1]
        linarith
    · rw [y_7 hw_le hθ] at heq
      obtain ⟨_, _, hseq⟩ := v_s hw_le hq'.1 hθ heq
      have hlt := hq'.2; rw [hseq] at hlt; linarith
lemma y_g (S : z_3) {q : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hqd : HasDerivAt q (-z_f S (q t)) t)
    (hN : |z_0 (q t).2.1| < S.w ∨ |z_0 (q t).1| < S.w)
    (hs : |(q t).2.2| < epsPlug) :
    HasDerivAt (fun r => phiN S.w (q r)) (v_r S (phiN S.w (q t))) t := by
  have hqc : ContinuousAt q t := hqd.continuousAt
  rcases hN with hφ | hθ
  · let k : ℤ := ⌊(q t).2.1 + 1 / 4⌋
    have hmq_lt : -(S.w) < (q t).2.1 - (k : ℝ) ∧ (q t).2.1 - (k : ℝ) < S.w := by
      have heq : (q t).2.1 - (k : ℝ) = z_0 (q t).2.1 := by
        linarith [z_1 (q t).2.1]
      rw [heq]; exact abs_lt.mp hφ
    have hev : (fun r => phiN S.w (q r)) =ᶠ[𝓝 t] fun r => phi1 ((q r).1, (q r).2.1 - (k : ℝ), (q r).2.2) := by
      have hopen : IsOpen {p : ℝ × ℝ × ℝ | -(S.w) < p.2.1 - (k : ℝ) ∧ p.2.1 - (k : ℝ) < S.w} :=
        (isOpen_lt continuous_const ((continuous_fst.comp continuous_snd).sub continuous_const)).inter
          (isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const) continuous_const)
      filter_upwards [hqc.preimage_mem_nhds (hopen.mem_nhds hmq_lt)] with r hr
      have hr' : -(S.w) < (q r).2.1 - (k : ℝ) ∧ (q r).2.1 - (k : ℝ) < S.w := hr
      have hmq_r : z_0 (q r).2.1 = (q r).2.1 - (k : ℝ) := by
        conv_lhs => rw [show (q r).2.1 = ((q r).2.1 - (k : ℝ)) + (k : ℝ) by ring]
        rw [y_p]
        exact z_2 (t := (q r).2.1 - (k : ℝ)) (by linarith [hr'.1, S.hw_le]) (by linarith [hr'.2, S.hw_le])
      rw [y_8 (by rw [hmq_r, abs_lt]; exact hr'), hmq_r]
    have hshift : HasDerivAt (fun r => ((q r).1, (q r).2.1 - (k : ℝ), (q r).2.2)) (-z_f S (q t)) t :=
      (w_4 hqd).prodMk (((w_3 hqd).sub_const _).prodMk (z_z hqd))
    have hcomp := (v_t ((q t).1, (q t).2.1 - (k : ℝ), (q t).2.2)).comp_hasDerivAt t hshift
    have hmq_t : (q t).2.1 - (k : ℝ) = z_0 (q t).2.1 := by linarith [z_1 (q t).2.1]
    have hval : z_9 ((q t).1, (q t).2.1 - (k : ℝ), (q t).2.2) (-z_f S (q t)) =
        v_r S (phiN S.w (q t)) := by
      rw [hmq_t, y_8 hφ, v_r,
        v_n S (q := ((q t).1, z_0 (q t).2.1, (q t).2.2)) ⟨hφ, hs⟩, map_neg]
      congr 2
      have hq_eq : q t = ((q t).1, z_0 (q t).2.1 + (k : ℝ), (q t).2.2) :=
        Prod.ext rfl (Prod.ext (z_1 (q t).2.1) rfl)
      conv_lhs => rw [hq_eq]
      have hper := y_u S (q t).1 (z_0 (q t).2.1) (q t).2.2 0 k
      simpa using hper
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq hev
  · let k : ℤ := ⌊(q t).1 + 1 / 4⌋
    have hmq_lt : -(S.w) < (q t).1 - (k : ℝ) ∧ (q t).1 - (k : ℝ) < S.w := by
      have heq : (q t).1 - (k : ℝ) = z_0 (q t).1 := by
        linarith [z_1 (q t).1]
      rw [heq]; exact abs_lt.mp hθ
    have hev : (fun r => phiN S.w (q r)) =ᶠ[𝓝 t] fun r => phi2 ((q r).1 - (k : ℝ), (q r).2.1, (q r).2.2) := by
      have hopen : IsOpen {p : ℝ × ℝ × ℝ | -(S.w) < p.1 - (k : ℝ) ∧ p.1 - (k : ℝ) < S.w} :=
        (isOpen_lt continuous_const (continuous_fst.sub continuous_const)).inter
          (isOpen_lt (continuous_fst.sub continuous_const) continuous_const)
      filter_upwards [hqc.preimage_mem_nhds (hopen.mem_nhds hmq_lt)] with r hr
      have hr' : -(S.w) < (q r).1 - (k : ℝ) ∧ (q r).1 - (k : ℝ) < S.w := hr
      have hmq_r : z_0 (q r).1 = (q r).1 - (k : ℝ) := by
        conv_lhs => rw [show (q r).1 = ((q r).1 - (k : ℝ)) + (k : ℝ) by ring]
        rw [y_p]
        exact z_2 (t := (q r).1 - (k : ℝ)) (by linarith [hr'.1, S.hw_le]) (by linarith [hr'.2, S.hw_le])
      rw [y_7 S.hw_le (by rw [hmq_r, abs_lt]; exact hr'), hmq_r]
    have hshift : HasDerivAt (fun r => ((q r).1 - (k : ℝ), (q r).2.1, (q r).2.2)) (-z_f S (q t)) t :=
      ((w_4 hqd).sub_const _).prodMk ((w_3 hqd).prodMk (z_z hqd))
    have hcomp := (m_4 ((q t).1 - (k : ℝ), (q t).2.1, (q t).2.2)).comp_hasDerivAt t hshift
    have hmq_t : (q t).1 - (k : ℝ) = z_0 (q t).1 := by linarith [z_1 (q t).1]
    have hval : y_o ((q t).1 - (k : ℝ), (q t).2.1, (q t).2.2) (-z_f S (q t)) =
        v_r S (phiN S.w (q t)) := by
      rw [hmq_t, y_7 S.hw_le hθ, v_r,
        u_r S (q := (z_0 (q t).1, (q t).2.1, (q t).2.2)) ⟨hθ, hs⟩, map_neg]
      congr 2
      have hq_eq : q t = (z_0 (q t).1 + (k : ℝ), (q t).2.1, (q t).2.2) :=
        Prod.ext (z_1 (q t).1) (Prod.ext rfl rfl)
      conv_lhs => rw [hq_eq]
      have hper := y_u S (z_0 (q t).1) (q t).2.1 (q t).2.2 k 0
      simpa using hper
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq hev
lemma q_m (S : z_3) {q : ℝ → ℝ × ℝ × ℝ} {t₀ : ℝ}
    (hqd : ∀ t, HasDerivAt q (-z_f S (q t)) t)
    (hN0 : |z_0 (q t₀).2.1| < S.w ∨ |z_0 (q t₀).1| < S.w) :
    ∀ t, |z_0 (q t).2.1| < S.w ∨ |z_0 (q t).1| < S.w := by
  obtain ⟨_, K, _, hK⟩ := y_e S
  intro t
  by_contra hnot
  push Not at hnot
  have hθm := z_n (c := 15 * S.w / 16) (x := (q t).1) (by linarith [S.hw_le]) (by linarith [hnot.2, S.hw_pos])
  have hφm := z_n (c := 15 * S.w / 16) (x := (q t).2.1) (by linarith [S.hw_le]) (by linarith [hnot.1, S.hw_pos])
  let qv : ℝ → ℝ × ℝ × ℝ := fun r => ((q t).1, (q t).2.1, (q t).2.2 - (r - t))
  have hqv_d : ∀ r, HasDerivAt qv (-z_f S (qv r)) r := fun r => by
    have hW : z_f S (qv r) = (0, 0, 1) := u_g S hθm.1 hθm.2 hφm.1 hφm.2
    rw [hW]
    have h1 := hasDerivAt_const r (q t).1
    have h2 := hasDerivAt_const r (q t).2.1
    have h3 : HasDerivAt (fun u => (q t).2.2 - (u - t)) (-1) r := by
      have := (hasDerivAt_const r (q t).2.2).fun_sub ((hasDerivAt_id r).sub_const t)
      simpa using this
    simpa using h1.prodMk (h2.prodMk h3)
  have heq := ODE_solution_unique_univ (v := fun _ => fun p => -z_f S p) (s := fun _ => univ)
    (K := K) (t₀ := t) (fun _ => hK.lipschitzOnWith)
    (fun r => ⟨hqd r, trivial⟩) (fun r => ⟨hqv_d r, trivial⟩) (by simp [qv])
  have ht0 := congrFun heq t₀
  rw [ht0] at hN0
  dsimp only [qv] at hN0
  rcases hN0 with h | h <;> linarith [hnot.1, hnot.2]
lemma w_x (S : z_3) : ∃ K : ℝ≥0, LipschitzWith K (v_r S) := by
  have hV := j_n S
  have hDf := hV.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn hDf.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, lipschitzWith_of_nnnorm_fderiv_le (hV.differentiable one_ne_zero) fun u => ?_⟩
  by_cases hu : ‖u‖ ≤ 2
  · exact_mod_cast (hC u (by simpa [mem_closedBall, dist_zero_right] using hu)).trans (le_max_left _ _)
  · have hev : v_r S =ᶠ[𝓝 u] fun _ => !₂[(0 : ℝ), 0, -1] := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show (3 / 2 : ℝ) < ‖u‖ by linarith)] with y hy
      refine q_8 S fun h58 => ?_
      have hsq : ‖y‖ ^ 2 ≤ 3 * (5 / 8) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have s0 : (y 0) ^ 2 ≤ (5 / 8) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h58.1.le 2
        have s1 : (y 1) ^ 2 ≤ (5 / 8) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h58.2.1.le 2
        have s2 : (y 2) ^ 2 ≤ (5 / 8) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h58.2.2.le 2
        linarith
      nlinarith [norm_nonneg y]
    rw [hev.fderiv_eq, (hasFDerivAt_const _ u).fderiv, nnnorm_zero]
    exact bot_le
lemma q_y (S : z_3) {q : ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ}
    (hlt : t₁ < t₂) (hqd : ∀ t, HasDerivAt q (-z_f S (q t)) t)
    (hs1 : (q t₁).2.2 = epsPlug) (hs2 : (q t₂).2.2 = -epsPlug) :
    (q t₂).1 = (q t₁).1 ∧ (q t₂).2.1 = (q t₁).2.1 := by
  obtain ⟨_, K, _, hK⟩ := y_e S
  have hsc : Continuous (fun t => (q t).2.2) :=
    (continuous_snd.comp continuous_snd).comp (continuous_iff_continuousAt.mpr fun t => (hqd t).continuousAt)
  have hanti : Antitone (fun t => (q t).2.2) := by
    refine antitone_of_deriv_nonpos (fun t => (z_z (hqd t)).differentiableAt) fun t => ?_
    rw [(z_z (hqd t)).deriv]
    change -(z_f S (q t)).2.2 ≤ 0
    linarith [w_w S (q t)]
  have hzero_mem : (0 : ℝ) ∈ Icc ((q t₂).2.2) ((q t₁).2.2) := ⟨by linarith [z_c], by linarith [z_c]⟩
  obtain ⟨tstar, _, htstar⟩ := intermediate_value_Icc' hlt.le hsc.continuousOn hzero_mem
  let qRef : ℝ → ℝ × ℝ × ℝ := fun t => ((q (2 * tstar - t)).1, (q (2 * tstar - t)).2.1, -(q (2 * tstar - t)).2.2)
  have hqRef_d : ∀ t, HasDerivAt qRef (-z_f S (qRef t)) t := fun t => by
    have hlin : HasDerivAt (fun r : ℝ => 2 * tstar - r) (-1) t := by
      simpa using (hasDerivAt_const t (2 * tstar)).fun_sub (hasDerivAt_id t)
    have hcomp : HasDerivAt (fun r => q (2 * tstar - r)) (z_f S (q (2 * tstar - t))) t := by
      simpa [Function.comp_def] using (hqd (2 * tstar - t)).scomp t hlin
    have htot := (w_4 hcomp).prodMk ((w_3 hcomp).prodMk (z_z hcomp).neg)
    have hmir := zas S (q (2 * tstar - t)).1 (q (2 * tstar - t)).2.1 (q (2 * tstar - t)).2.2
    have hdeq : ((z_f S (q (2 * tstar - t))).1, (z_f S (q (2 * tstar - t))).2.1, -(z_f S (q (2 * tstar - t))).2.2) =
        -z_f S (qRef t) := by
      dsimp only [qRef]; rw [hmir]; ext <;> simp
    rwa [hdeq] at htot
  have heq := ODE_solution_unique_univ (v := fun _ => fun p => -z_f S p) (s := fun _ => univ)
    (K := K) (t₀ := tstar) (fun _ => hK.lipschitzOnWith)
    (fun r => ⟨hqRef_d r, trivial⟩) (fun r => ⟨hqd r, trivial⟩) (by
      ext <;> simp [qRef, show 2 * tstar - tstar = tstar by ring, htstar])
  let t_exit : ℝ := 2 * tstar - t₁
  have hqt : q t_exit = ((q t₁).1, (q t₁).2.1, -epsPlug) := by
    have := (congrFun heq t_exit).symm
    simpa [qRef, t_exit, hs1] using this
  have hqts : (q t_exit).2.2 = -epsPlug := by rw [hqt]
  have ht2_eq : t₂ = t_exit := by
    by_contra hne
    have hderiv_neg : ∀ t, (q t).2.2 = -epsPlug → HasDerivAt (fun r => (q r).2.2) (-1) t := fun t hs => by
      have hd := z_z (hqd t)
      have hW : z_f S (q t) = (0, 0, 1) := by
        rw [show q t = ((q t).1, (q t).2.1, (q t).2.2) from rfl]
        exact y_x S (by rw [hs, abs_neg, abs_of_pos z_c]; linarith [z_c])
      have hW3 : (-z_f S (q t)).2.2 = -1 := by rw [hW]; rfl
      rwa [hW3] at hd
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have hconst : ∀ r ∈ Icc t₂ t_exit, (q r).2.2 = -epsPlug := fun r hr =>
        le_antisymm (by rw [← hs2]; exact hanti hr.1) (by rw [← hqts]; exact hanti hr.2)
      have hd1 := (hderiv_neg t₂ hs2).hasDerivWithinAt (s := Icc t₂ t_exit)
      have hd2 : HasDerivWithinAt (fun r => (q r).2.2) 0 (Icc t₂ t_exit) t₂ :=
        (hasDerivWithinAt_const t₂ _ (-epsPlug)).congr (fun r hr => hconst r hr) hs2
      have h1 := hd1.derivWithin (uniqueDiffOn_Icc hlt' t₂ ⟨le_rfl, hlt'.le⟩)
      have h2 := hd2.derivWithin (uniqueDiffOn_Icc hlt' t₂ ⟨le_rfl, hlt'.le⟩)
      linarith
    · have hconst : ∀ r ∈ Icc t_exit t₂, (q r).2.2 = -epsPlug := fun r hr =>
        le_antisymm (by rw [← hqts]; exact hanti hr.1) (by rw [← hs2]; exact hanti hr.2)
      have hd1 := (hderiv_neg t_exit hqts).hasDerivWithinAt (s := Icc t_exit t₂)
      have hd2 : HasDerivWithinAt (fun r => (q r).2.2) 0 (Icc t_exit t₂) t_exit :=
        (hasDerivWithinAt_const t_exit _ (-epsPlug)).congr (fun r hr => hconst r hr) hqts
      have h1 := hd1.derivWithin (uniqueDiffOn_Icc hgt' t_exit ⟨le_rfl, hgt'.le⟩)
      have h2 := hd2.derivWithin (uniqueDiffOn_Icc hgt' t_exit ⟨le_rfl, hgt'.le⟩)
      linarith
  rw [ht2_eq, hqt]; exact ⟨rfl, rfl⟩
lemma z_i (S : z_3) {γ : ℝ → Space} {a b x₀ y₀ z_a : ℝ}
    (_hab : a ≤ b)
    (hγd : ∀ t ∈ Icc a b, HasDerivAt γ (v_r S (γ t)) t)
    (hγa : γ a = !₂[x₀, y₀, z_a])
    (hout : ∀ z ∈ Ioc (z_a - (b - a)) z_a, !₂[x₀, y₀, z] ∉ x_p S.w ∪ x_s S.w) :
    ∀ t ∈ Icc a b, γ t = !₂[x₀, y₀, z_a - (t - a)] := by
  obtain ⟨K, hK⟩ := w_x S
  let ψ : ℝ → Space := fun t => !₂[x₀, y₀, z_a - (t - a)]
  have hψd : ∀ t ∈ Ioo a b, HasDerivAt ψ (v_r S (ψ t)) t := fun t ht => by
    have hz_mem : z_a - (t - a) ∈ Ioc (z_a - (b - a)) z_a := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hnot := hout _ hz_mem
    have hV : v_r S (ψ t) = !₂[(0 : ℝ), 0, -1] := by
      unfold v_r; rw [w_2 S (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h))]
      ext i; fin_cases i <;> simp
    rw [hV]
    have hpi : HasDerivAt (fun r => (WithLp.ofLp (ψ r))) ![0, 0, -1] t :=
      hasDerivAt_pi.mpr fun i => by
        fin_cases i
        · simpa [ψ] using hasDerivAt_const t x₀
        · simpa [ψ] using hasDerivAt_const t y₀
        · have h := (hasDerivAt_const t z_a).fun_sub ((hasDerivAt_id t).sub_const a)
          simpa [ψ] using h
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
  intro t ht
  exact y_m hK
    (fun r hr => (hγd r hr).continuousAt.continuousWithinAt)
    (fun r hr => hγd r (Ioo_subset_Icc_self hr))
    (by
      have hc : Continuous ψ := by
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const.sub (continuous_id.sub continuous_const)
      exact hc.continuousOn)
    hψd (by simp [ψ, hγa]) t ht
lemma u_2 (S : z_3) {q : ℝ → ℝ × ℝ × ℝ}
    (hqc_all : Continuous q)
    (hqN : ∀ t, |z_0 (q t).2.1| < S.w ∨ |z_0 (q t).1| < S.w) :
    Continuous (fun t => phiN S.w (q t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hqc : ContinuousAt q t := hqc_all.continuousAt
  rcases hqN t with hφ | hθ
  · let k : ℤ := ⌊(q t).2.1 + 1 / 4⌋
    have hmq_lt : -(S.w) < (q t).2.1 - (k : ℝ) ∧ (q t).2.1 - (k : ℝ) < S.w := by
      have heq : (q t).2.1 - (k : ℝ) = z_0 (q t).2.1 := by linarith [z_1 (q t).2.1]
      rw [heq]; exact abs_lt.mp hφ
    have hev : (fun r => phiN S.w (q r)) =ᶠ[𝓝 t] fun r => phi1 ((q r).1, (q r).2.1 - (k : ℝ), (q r).2.2) := by
      have hopen : IsOpen {p : ℝ × ℝ × ℝ | -(S.w) < p.2.1 - (k : ℝ) ∧ p.2.1 - (k : ℝ) < S.w} :=
        (isOpen_lt continuous_const ((continuous_fst.comp continuous_snd).sub continuous_const)).inter
          (isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const) continuous_const)
      filter_upwards [hqc.preimage_mem_nhds (hopen.mem_nhds hmq_lt)] with r hr
      have hr' : -(S.w) < (q r).2.1 - (k : ℝ) ∧ (q r).2.1 - (k : ℝ) < S.w := hr
      have hmq_r : z_0 (q r).2.1 = (q r).2.1 - (k : ℝ) := by
        conv_lhs => rw [show (q r).2.1 = ((q r).2.1 - (k : ℝ)) + (k : ℝ) by ring]
        rw [y_p]
        exact z_2 (t := (q r).2.1 - (k : ℝ)) (by linarith [hr'.1, S.hw_le]) (by linarith [hr'.2, S.hw_le])
      rw [y_8 (by rw [hmq_r, abs_lt]; exact hr'), hmq_r]
    have hc : ContinuousAt (fun r => phi1 ((q r).1, (q r).2.1 - (k : ℝ), (q r).2.2)) t :=
      w_y.continuous.continuousAt.comp
        ((continuousAt_fst.comp hqc).prodMk (((continuousAt_fst.comp (continuousAt_snd.comp hqc)).sub continuousAt_const).prodMk
          (continuousAt_snd.comp (continuousAt_snd.comp hqc))))
    exact hc.congr hev.symm
  · let k : ℤ := ⌊(q t).1 + 1 / 4⌋
    have hmq_lt : -(S.w) < (q t).1 - (k : ℝ) ∧ (q t).1 - (k : ℝ) < S.w := by
      have heq : (q t).1 - (k : ℝ) = z_0 (q t).1 := by linarith [z_1 (q t).1]
      rw [heq]; exact abs_lt.mp hθ
    have hev : (fun r => phiN S.w (q r)) =ᶠ[𝓝 t] fun r => phi2 ((q r).1 - (k : ℝ), (q r).2.1, (q r).2.2) := by
      have hopen : IsOpen {p : ℝ × ℝ × ℝ | -(S.w) < p.1 - (k : ℝ) ∧ p.1 - (k : ℝ) < S.w} :=
        (isOpen_lt continuous_const (continuous_fst.sub continuous_const)).inter
          (isOpen_lt (continuous_fst.sub continuous_const) continuous_const)
      filter_upwards [hqc.preimage_mem_nhds (hopen.mem_nhds hmq_lt)] with r hr
      have hr' : -(S.w) < (q r).1 - (k : ℝ) ∧ (q r).1 - (k : ℝ) < S.w := hr
      have hmq_r : z_0 (q r).1 = (q r).1 - (k : ℝ) := by
        conv_lhs => rw [show (q r).1 = ((q r).1 - (k : ℝ)) + (k : ℝ) by ring]
        rw [y_p]
        exact z_2 (t := (q r).1 - (k : ℝ)) (by linarith [hr'.1, S.hw_le]) (by linarith [hr'.2, S.hw_le])
      rw [y_7 S.hw_le (by rw [hmq_r, abs_lt]; exact hr'), hmq_r]
    have hc : ContinuousAt (fun r => phi2 ((q r).1 - (k : ℝ), (q r).2.1, (q r).2.2)) t :=
      k_8.continuous.continuousAt.comp
        (((continuousAt_fst.comp hqc).sub continuousAt_const).prodMk
          ((continuousAt_fst.comp (continuousAt_snd.comp hqc)).prodMk
            (continuousAt_snd.comp (continuousAt_snd.comp hqc))))
    exact hc.congr hev.symm
lemma u_t (S : z_3) {γ : ℝ → Space} {a b x₀ y₀ c θ₀ φ₀ : ℝ}
    (hab : a < b)
    (hγd : ∀ t ∈ Icc a b, HasDerivAt γ (v_r S (γ t)) t)
    (hγb_out : γ b ∉ x_p S.w ∪ x_s S.w)
    (hN0 : |z_0 φ₀| < S.w ∨ |z_0 θ₀| < S.w)
    (hPhi : ∀ s, phiN S.w (θ₀, φ₀, s) = !₂[x₀, y₀, c + s])
    (hγa : γ a = !₂[x₀, y₀, c + epsPlug]) :
    ∃ t_exit ∈ Ioc a b, γ t_exit = !₂[x₀, y₀, c - epsPlug] := by
  obtain ⟨M, K, hM, hK⟩ := y_e S
  obtain ⟨KV, hKV⟩ := w_x S
  obtain ⟨q0, hq0_0, hq0_d⟩ := v_h (fun p => -z_f S p) M K hM hK (θ₀, φ₀, epsPlug)
  let q : ℝ → ℝ × ℝ × ℝ := fun t => q0 (t - a)
  have hq_a : q a = (θ₀, φ₀, epsPlug) := by simp [q, hq0_0]
  have hqd : ∀ t, HasDerivAt q (-z_f S (q t)) t := fun t => by
    simpa [q, Function.comp_def] using (hq0_d (t - a)).scomp t ((hasDerivAt_id t).sub_const a)
  have hqN : ∀ t, |z_0 (q t).2.1| < S.w ∨ |z_0 (q t).1| < S.w :=
    q_m S hqd (by rw [hq_a]; exact hN0)
  have hsc : Continuous (fun t => (q t).2.2) :=
    (continuous_snd.comp continuous_snd).comp (continuous_iff_continuousAt.mpr fun t => (hqd t).continuousAt)
  have hanti : Antitone (fun t => (q t).2.2) := by
    refine antitone_of_deriv_nonpos (fun t => (z_z (hqd t)).differentiableAt) fun t => ?_
    rw [(z_z (hqd t)).deriv]
    change -(z_f S (q t)).2.2 ≤ 0
    linarith [w_w S (q t)]
  have hinit : ∀ t ∈ Icc a (a + epsPlug / 8), q t = (θ₀, φ₀, epsPlug - (t - a)) := by
    let q_lin : ℝ → ℝ × ℝ × ℝ := fun t => (θ₀, φ₀, epsPlug - (t - a))
    have hql_d : ∀ t ∈ Ioo a (a + epsPlug / 8), HasDerivAt q_lin (-z_f S (q_lin t)) t := fun t ht => by
      have hs_ge : 7 * epsPlug / 8 ≤ |(q_lin t).2.2| := by
        dsimp only [q_lin]; rw [abs_of_pos (by linarith [ht.2, z_c])]; linarith [ht.2]
      have hW : z_f S (q_lin t) = (0, 0, 1) := y_x S hs_ge
      rw [hW]
      have h1 := hasDerivAt_const t θ₀
      have h2 := hasDerivAt_const t φ₀
      have h3 : HasDerivAt (fun r => epsPlug - (r - a)) (-1) t := by
        simpa using (hasDerivAt_const t epsPlug).fun_sub ((hasDerivAt_id t).sub_const a)
      simpa using h1.prodMk (h2.prodMk h3)
    intro t ht
    exact y_m hK
      (fun r _ => (hqd r).continuousAt.continuousWithinAt) (fun r _ => hqd r)
      (by fun_prop : Continuous q_lin).continuousOn hql_d
      (by simp [q_lin, hq_a]) t ht
  have hs_lt_eps : ∀ t, a < t → (q t).2.2 < epsPlug := fun t ht => by
    by_cases hle : t ≤ a + epsPlug / 8
    · rw [hinit t ⟨ht.le, hle⟩]; linarith
    · have h1 := hanti (le_of_not_ge hle)
      dsimp only at h1
      rw [hinit (a + epsPlug / 8) ⟨by linarith [z_c], le_rfl⟩] at h1
      linarith [z_c]
  have hphiN_cont : Continuous (fun t => phiN S.w (q t)) :=
    u_2 S (continuous_iff_continuousAt.mpr fun t => (hqd t).continuousAt) hqN
  have hqb_le : (q b).2.2 ≤ -epsPlug := by
    by_contra hgt
    push Not at hgt
    have hall : ∀ t ∈ Ioo a b, |(q t).2.2| < epsPlug := fun t ht =>
      abs_lt.mpr ⟨lt_of_lt_of_le hgt (hanti ht.2.le), hs_lt_eps t ht.1⟩
    have heq_b : γ b = phiN S.w (q b) :=
      y_m hKV
        (fun r hr => (hγd r hr).continuousAt.continuousWithinAt)
        (fun r hr => hγd r (Ioo_subset_Icc_self hr))
        hphiN_cont.continuousOn
        (fun r hr => y_g S (hqd r) (hqN r) (hall r hr))
        (by rw [hq_a, hPhi, hγa]) b ⟨hab.le, le_rfl⟩
    have hqb_abs : |(q b).2.2| < epsPlug := abs_lt.mpr ⟨hgt, hs_lt_eps b hab⟩
    exact hγb_out (heq_b ▸ j_a S.hw_le (hqN b) hqb_abs)
  have hmem_neg : -epsPlug ∈ Icc (q b).2.2 (q a).2.2 := ⟨hqb_le, by rw [hq_a]; linarith [z_c]⟩
  obtain ⟨t_exit, ht_mem, ht_eq⟩ := intermediate_value_Icc' hab.le hsc.continuousOn hmem_neg
  dsimp only at ht_eq
  have ht_gt_a : a < t_exit := by
    rcases eq_or_lt_of_le ht_mem.1 with h0 | hgt
    · rw [← h0, hq_a] at ht_eq; linarith [z_c]
    · exact hgt
  have hall_Ioo : ∀ t ∈ Ioo a t_exit, |(q t).2.2| < epsPlug := fun t ht => by
    refine abs_lt.mpr ⟨?_, hs_lt_eps t ht.1⟩
    by_contra hle; push Not at hle
    have hconst : ∀ r ∈ Icc t t_exit, (q r).2.2 = -epsPlug := fun r hr =>
      le_antisymm ((hanti hr.1).trans hle) (by rw [← ht_eq]; exact hanti hr.2)
    have hd1 : HasDerivWithinAt (fun r => (q r).2.2) (-1) (Icc t t_exit) t_exit := by
      have hd := z_z (hqd t_exit)
      have hW : z_f S (q t_exit) = (0, 0, 1) := by
        rw [show q t_exit = ((q t_exit).1, (q t_exit).2.1, (q t_exit).2.2) from rfl]
        exact y_x S (by rw [ht_eq, abs_neg, abs_of_pos z_c]; linarith [z_c])
      have hW3 : (-z_f S (q t_exit)).2.2 = -1 := by rw [hW]; rfl
      rw [hW3] at hd; exact hd.hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun r => (q r).2.2) 0 (Icc t t_exit) t_exit :=
      (hasDerivWithinAt_const t_exit _ (-epsPlug)).congr (fun r hr => hconst r hr) ht_eq
    have h1 := hd1.derivWithin (uniqueDiffOn_Icc ht.2 t_exit ⟨ht.2.le, le_rfl⟩)
    have h2 := hd2.derivWithin (uniqueDiffOn_Icc ht.2 t_exit ⟨ht.2.le, le_rfl⟩)
    linarith
  have heq_exit : γ t_exit = phiN S.w (q t_exit) :=
    y_m hKV
      (fun r hr => (hγd r ⟨hr.1, hr.2.trans ht_mem.2⟩).continuousAt.continuousWithinAt)
      (fun r hr => hγd r ⟨hr.1.le, hr.2.le.trans ht_mem.2⟩)
      hphiN_cont.continuousOn
      (fun r hr => y_g S (hqd r) (hqN r) (hall_Ioo r hr))
      (by rw [hq_a, hPhi, hγa]) t_exit ⟨ht_gt_a.le, le_rfl⟩
  obtain ⟨hθ_eq, hφ_eq⟩ := q_y S ht_gt_a hqd (by rw [hq_a]) ht_eq
  rw [hq_a] at hθ_eq hφ_eq
  refine ⟨t_exit, ⟨ht_gt_a, ht_mem.2⟩, ?_⟩
  rw [heq_exit, show q t_exit = (θ₀, φ₀, -epsPlug) from Prod.ext hθ_eq (Prod.ext hφ_eq ht_eq), hPhi]
  ext i; fin_cases i <;> simp [sub_eq_add_neg]
lemma v_7 (S : z_3) {γ : ℝ → Space} {t₁ t₂ : ℝ}
    (hlt : t₁ < t₂)
    (hγd : ∀ t ∈ Icc t₁ t₂, HasDerivAt γ (v_r S (γ t)) t)
    (hout1 : γ t₁ ∉ x_p S.w ∪ x_s S.w)
    (hout2 : γ t₂ ∉ x_p S.w ∪ x_s S.w) :
    γ t₂ 0 = γ t₁ 0 ∧ γ t₂ 1 = γ t₁ 1 ∧ γ t₂ 2 < γ t₁ 2 := by
  let x₀ := γ t₁ 0
  let y₀ := γ t₁ 1
  have h_one_sheet : ∀ (a b z_a : ℝ), a ≤ b → Icc a b ⊆ Icc t₁ t₂ →
      γ a = !₂[x₀, y₀, z_a] → γ a ∉ x_p S.w ∪ x_s S.w → γ b ∉ x_p S.w ∪ x_s S.w →
      ((∀ z ≤ z_a, !₂[x₀, y₀, z] ∉ x_p S.w ∪ x_s S.w) ∨
       (∃ (c θ₀ φ₀ : ℝ), (|z_0 φ₀| < S.w ∨ |z_0 θ₀| < S.w) ∧
         (∀ s, phiN S.w (θ₀, φ₀, s) = !₂[x₀, y₀, c + s]) ∧
         (∀ z ≤ z_a, !₂[x₀, y₀, z] ∈ x_p S.w ∪ x_s S.w → c - epsPlug < z ∧ z < c + epsPlug))) →
      γ b 0 = x₀ ∧ γ b 1 = y₀ ∧ γ b 2 ≤ z_a ∧ (a < b → γ b 2 < z_a) := by
    intro a b z_a hab hsub hγa h_oa h_ob hcase
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · rw [hγa]; exact ⟨by simp, by simp, by simp, fun h => absurd h (lt_irrefl _)⟩
    · rcases hcase with hnone | ⟨c, θ₀, φ₀, hN0, hPhi, hbound⟩
      · have hstr := z_i S hab (fun r hr => hγd r (hsub hr)) hγa
          (fun z hz => hnone z hz.2) b ⟨hab, le_rfl⟩
        rw [hstr]; refine ⟨by simp, by simp, by simp; linarith, fun _ => by simp; linarith⟩
      · by_cases hbelow : z_a ≤ c - epsPlug
        · have hstr := z_i S hab (fun r hr => hγd r (hsub hr)) hγa
            (fun z hz hmem => by linarith [(hbound z hz.2 hmem).1, hz.2]) b ⟨hab, le_rfl⟩
          rw [hstr]; refine ⟨by simp, by simp, by simp; linarith, fun _ => by simp; linarith⟩
        · push Not at hbelow
          have habove : c + epsPlug ≤ z_a := by
            by_contra hlt_top; push Not at hlt_top
            have hs_lt : |z_a - c| < epsPlug := abs_lt.mpr ⟨by linarith, by linarith⟩
            have hmem := j_a S.hw_le hN0 (q := (θ₀, φ₀, z_a - c)) hs_lt
            rw [hPhi (z_a - c), show c + (z_a - c) = z_a by ring, ← hγa] at hmem
            exact h_oa hmem
          let t_hit := a + (z_a - (c + epsPlug))
          by_cases hshort : b ≤ t_hit
          · have hstr := z_i S hab (fun r hr => hγd r (hsub hr)) hγa
              (fun z hz hmem => by linarith [(hbound z hz.2 hmem).2, hz.1]) b ⟨hab, le_rfl⟩
            rw [hstr]; refine ⟨by simp, by simp, by simp; linarith, fun _ => by simp; linarith⟩
          · push Not at hshort
            have hhit_ge : a ≤ t_hit := by dsimp only [t_hit]; linarith
            have hγ_hit : γ t_hit = !₂[x₀, y₀, c + epsPlug] := by
              have hstr := z_i S hhit_ge
                (fun r hr => hγd r (hsub ⟨hr.1, hr.2.trans hshort.le⟩)) hγa
                (fun z hz hmem => by linarith [(hbound z hz.2 hmem).2, hz.1]) t_hit ⟨hhit_ge, le_rfl⟩
              rw [hstr]; ext i; fin_cases i <;> simp [t_hit]
            obtain ⟨t_exit, ht_ex_mem, hγ_ex⟩ := u_t S hshort
              (fun r hr => hγd r (hsub ⟨hhit_ge.trans hr.1, hr.2⟩)) h_ob hN0 hPhi hγ_hit
            have hstr2 := z_i S ht_ex_mem.2
              (fun r hr => hγd r (hsub ⟨(hhit_ge.trans ht_ex_mem.1.le).trans hr.1, hr.2⟩)) hγ_ex
              (fun z hz hmem => by linarith [(hbound z (by linarith [hz.2, z_c]) hmem).1, hz.2])
              b ⟨ht_ex_mem.2, le_rfl⟩
            rw [hstr2]
            refine ⟨by simp, by simp, by simp; linarith [z_c, ht_ex_mem.2],
              fun _ => by simp; linarith [z_c, ht_ex_mem.2]⟩
  have hγt1_eq : γ t₁ = !₂[x₀, y₀, γ t₁ 2] := by ext i; fin_cases i <;> rfl
  have hex1 := Classical.em (∃ θ₁ φ₁, |φ₁| < S.w ∧ pi1x θ₁ φ₁ = x₀ ∧ pi1y θ₁ φ₁ = y₀)
  have hex2 := Classical.em (∃ θ₂ φ₂, |θ₂| < S.w ∧ -cy1 φ₂ + θ₂ * cx1' φ₂ = x₀ ∧ cx1 φ₂ + θ₂ * cy1' φ₂ = y₀)
  rcases hex1 with ⟨θ₁, φ₁, hφ₁, hx1, hy1⟩ | hno1
  · rcases hex2 with ⟨θ₂, φ₂, hθ₂, hx2, hy2⟩ | hno2
    ·
      have hPhi1 : ∀ s, phiN S.w (θ₁, φ₁, s) = !₂[x₀, y₀, Z1 θ₁ + s] := fun s => by
        have hmq : z_0 φ₁ = φ₁ := z_2 (by linarith [(abs_lt.mp hφ₁).1, S.hw_le]) (by linarith [(abs_lt.mp hφ₁).2, S.hw_le])
        rw [y_8 (by rwa [hmq]), hmq]
        ext i; fin_cases i <;> simp [phi1, hx1, hy1]
      have hPhi2 : ∀ s, phiN S.w (θ₂, φ₂, s) = !₂[x₀, y₀, -Z1 φ₂ + s] := fun s => by
        have hmq : z_0 θ₂ = θ₂ := z_2 (by linarith [(abs_lt.mp hθ₂).1, S.hw_le]) (by linarith [(abs_lt.mp hθ₂).2, S.hw_le])
        rw [y_7 S.hw_le (by rwa [hmq]), hmq, z_t]
        ext i; fin_cases i <;> simp [hx2, hy2]
      have hN1 : |z_0 φ₁| < S.w ∨ |z_0 θ₁| < S.w := Or.inl (by
        rwa [z_2 (by linarith [(abs_lt.mp hφ₁).1, S.hw_le]) (by linarith [(abs_lt.mp hφ₁).2, S.hw_le])])
      have hN2 : |z_0 φ₂| < S.w ∨ |z_0 θ₂| < S.w := Or.inr (by
        rwa [z_2 (by linarith [(abs_lt.mp hθ₂).1, S.hw_le]) (by linarith [(abs_lt.mp hθ₂).2, S.hw_le])])
      have hz_in_U1 : ∀ z, !₂[x₀, y₀, z] ∈ x_p S.w → Z1 θ₁ - epsPlug < z ∧ z < Z1 θ₁ + epsPlug := fun z ⟨q, hq, hEq⟩ => by
        have hqx : pi1x q.1 q.2.1 = pi1x θ₁ φ₁ := by
          have := congrArg (fun u : Space => u 0) hEq; simpa [phi1, hx1] using this
        have hqy : pi1y q.1 q.2.1 = pi1y θ₁ φ₁ := by
          have := congrArg (fun u : Space => u 1) hEq; simpa [phi1, hy1] using this
        have hqz : Z1 q.1 + q.2.2 = z := by
          have := congrArg (fun u : Space => u 2) hEq; simpa [phi1] using this
        obtain ⟨⟨k, hk⟩, _⟩ := x_v S.hw_le hq.1 hφ₁ hqx hqy
        have hZ : Z1 θ₁ = Z1 q.1 := by rw [hk, z_5 u_5]
        rw [hZ, ← hqz]; exact ⟨by linarith [(abs_lt.mp hq.2).1], by linarith [(abs_lt.mp hq.2).2]⟩
      have hz_in_U2 : ∀ z, !₂[x₀, y₀, z] ∈ x_s S.w → -Z1 φ₂ - epsPlug < z ∧ z < -Z1 φ₂ + epsPlug := fun z ⟨q, hq, hEq⟩ => by
        have hqx : pi1x q.2.1 (-q.1) = pi1x φ₂ (-θ₂) := by
          have := congrArg (fun u : Space => u 1) hEq; rw [z_t] at this; unfold pi1x; simpa [hy2] using this
        have hqy : pi1y q.2.1 (-q.1) = pi1y φ₂ (-θ₂) := by
          have := congrArg (fun u : Space => u 0) hEq; rw [z_t] at this; unfold pi1y; simp at this; linarith
        have hqz : -Z1 q.2.1 + q.2.2 = z := by
          have := congrArg (fun u : Space => u 2) hEq; rw [z_t] at this; simpa using this
        obtain ⟨⟨k, hk⟩, _⟩ := x_v S.hw_le (by simpa using hq.1) (by simpa using hθ₂) hqx hqy
        have hZ : Z1 φ₂ = Z1 q.2.1 := by rw [hk, z_5 u_5]
        rw [hZ, ← hqz]; exact ⟨by linarith [(abs_lt.mp hq.2).1], by linarith [(abs_lt.mp hq.2).2]⟩
      rcases y_j S.hw_le hφ₁ hθ₂ (by linarith) (by linarith) with hsmall | hsep
      ·
        have hZ1 : Z1 θ₁ = 0 := by
          rw [z_1 θ₁, z_5 u_5]; unfold Z1
          rw [j_g (abs_le.mp (by linarith [hsmall.1, S.hw_le]))]; norm_num
        have hZ2 : Z1 φ₂ = 0 := by
          rw [z_1 φ₂, z_5 u_5]; unfold Z1
          rw [j_g (abs_le.mp (by linarith [hsmall.2.1, S.hw_le]))]; norm_num
        have hres := h_one_sheet t₁ t₂ (γ t₁ 2) hlt.le Subset.rfl hγt1_eq hout1 hout2
          (Or.inr ⟨0, θ₁, φ₁, hN1, fun s => by simpa [hZ1] using hPhi1 s, fun z _ hz => by
            rcases hz with hz | hz
            · simpa [hZ1] using hz_in_U1 z hz
            · simpa [hZ2] using hz_in_U2 z hz⟩)
        exact ⟨hres.1, hres.2.1, hres.2.2.2 hlt⟩
      ·
        by_cases hlow : γ t₁ 2 ≤ Z1 θ₁ - epsPlug
        ·
          have hres := h_one_sheet t₁ t₂ (γ t₁ 2) hlt.le Subset.rfl hγt1_eq hout1 hout2
            (Or.inr ⟨-Z1 φ₂, θ₂, φ₂, hN2, hPhi2, fun z hz hmem => by
              rcases hmem with h1 | h2
              · linarith [(hz_in_U1 z h1).1]
              · exact hz_in_U2 z h2⟩)
          exact ⟨hres.1, hres.2.1, hres.2.2.2 hlt⟩
        · push Not at hlow
          have htop : Z1 θ₁ + epsPlug ≤ γ t₁ 2 := by
            by_contra hlt_top; push Not at hlt_top
            have hmem := j_a S.hw_le hN1 (q := (θ₁, φ₁, γ t₁ 2 - Z1 θ₁)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
            rw [hPhi1, show Z1 θ₁ + (γ t₁ 2 - Z1 θ₁) = γ t₁ 2 by ring, ← hγt1_eq] at hmem
            exact hout1 hmem
          let t_hit := t₁ + (γ t₁ 2 - (Z1 θ₁ + epsPlug))
          by_cases hshort : t₂ ≤ t_hit
          · have hshort' : t₂ ≤ t₁ + (γ t₁ 2 - (Z1 θ₁ + epsPlug)) := hshort
            have hstr := z_i S hlt.le hγd hγt1_eq
              (fun z hz hmem => by
                rcases hmem with h1 | h2
                · linarith [(hz_in_U1 z h1).2, hz.1]
                · linarith [(hz_in_U2 z h2).2, hz.1, hsep, hshort', z_c]) t₂ ⟨hlt.le, le_rfl⟩
            rw [hstr]; exact ⟨by simp [x₀], by simp [y₀], by simp; linarith⟩
          · push Not at hshort
            have hhit_ge : t₁ ≤ t_hit := by dsimp only [t_hit]; linarith
            have hγ_hit : γ t_hit = !₂[x₀, y₀, Z1 θ₁ + epsPlug] := by
              have hhit_eq : t_hit = t₁ + (γ t₁ 2 - (Z1 θ₁ + epsPlug)) := rfl
              have hstr := z_i S hhit_ge
                (fun r hr => hγd r ⟨hr.1, hr.2.trans hshort.le⟩) hγt1_eq
                (fun z hz hmem => by
                  rcases hmem with h1 | h2
                  · linarith [(hz_in_U1 z h1).2, hz.1]
                  · linarith [(hz_in_U2 z h2).2, hz.1, hsep, hhit_eq, z_c]) t_hit ⟨hhit_ge, le_rfl⟩
              rw [hstr]; ext i; fin_cases i <;> simp [t_hit]
            obtain ⟨t_mid, ht_mid_mem, hγ_mid⟩ := u_t S hshort
              (fun r hr => hγd r ⟨hhit_ge.trans hr.1, hr.2⟩) hout2 hN1 hPhi1 hγ_hit
            have hmid_out : γ t_mid ∉ x_p S.w ∪ x_s S.w := by
              rw [hγ_mid]; rintro (h1 | h2)
              · linarith [(hz_in_U1 _ h1).1]
              · linarith [(hz_in_U2 _ h2).2]
            have hres := h_one_sheet t_mid t₂ (Z1 θ₁ - epsPlug) ht_mid_mem.2
              (Icc_subset_Icc_left (hhit_ge.trans ht_mid_mem.1.le)) hγ_mid hmid_out hout2
              (Or.inr ⟨-Z1 φ₂, θ₂, φ₂, hN2, hPhi2, fun z hz hmem => by
                rcases hmem with h1 | h2
                · linarith [(hz_in_U1 z h1).1]
                · exact hz_in_U2 z h2⟩)
            exact ⟨hres.1, hres.2.1, by linarith [hres.2.2.1, z_c]⟩
    ·
      have hPhi1 : ∀ s, phiN S.w (θ₁, φ₁, s) = !₂[x₀, y₀, Z1 θ₁ + s] := fun s => by
        have hmq : z_0 φ₁ = φ₁ := z_2 (by linarith [(abs_lt.mp hφ₁).1, S.hw_le]) (by linarith [(abs_lt.mp hφ₁).2, S.hw_le])
        rw [y_8 (by rwa [hmq]), hmq]
        ext i; fin_cases i <;> simp [phi1, hx1, hy1]
      have hN1 : |z_0 φ₁| < S.w ∨ |z_0 θ₁| < S.w := Or.inl (by
        rwa [z_2 (by linarith [(abs_lt.mp hφ₁).1, S.hw_le]) (by linarith [(abs_lt.mp hφ₁).2, S.hw_le])])
      have hres := h_one_sheet t₁ t₂ (γ t₁ 2) hlt.le Subset.rfl hγt1_eq hout1 hout2
        (Or.inr ⟨Z1 θ₁, θ₁, φ₁, hN1, hPhi1, fun z _ hmem => by
          rcases hmem with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩
          · have hqx : pi1x q.1 q.2.1 = pi1x θ₁ φ₁ := by
              have := congrArg (fun u : Space => u 0) hEq; simpa [phi1, hx1] using this
            have hqy : pi1y q.1 q.2.1 = pi1y θ₁ φ₁ := by
              have := congrArg (fun u : Space => u 1) hEq; simpa [phi1, hy1] using this
            have hqz : Z1 q.1 + q.2.2 = z := by
              have := congrArg (fun u : Space => u 2) hEq; simpa [phi1] using this
            obtain ⟨⟨k, hk⟩, _⟩ := x_v S.hw_le hq.1 hφ₁ hqx hqy
            have hZ : Z1 θ₁ = Z1 q.1 := by rw [hk, z_5 u_5]
            rw [hZ, ← hqz]; exact ⟨by linarith [(abs_lt.mp hq.2).1], by linarith [(abs_lt.mp hq.2).2]⟩
          · exfalso; apply hno2
            refine ⟨q.1, q.2.1, hq.1, ?_, ?_⟩
            · have := congrArg (fun u : Space => u 0) hEq; rw [z_t] at this; simpa using this
            · have := congrArg (fun u : Space => u 1) hEq; rw [z_t] at this; simpa using this⟩)
      exact ⟨hres.1, hres.2.1, hres.2.2.2 hlt⟩
  · rcases hex2 with ⟨θ₂, φ₂, hθ₂, hx2, hy2⟩ | hno2
    ·
      have hPhi2 : ∀ s, phiN S.w (θ₂, φ₂, s) = !₂[x₀, y₀, -Z1 φ₂ + s] := fun s => by
        have hmq : z_0 θ₂ = θ₂ := z_2 (by linarith [(abs_lt.mp hθ₂).1, S.hw_le]) (by linarith [(abs_lt.mp hθ₂).2, S.hw_le])
        rw [y_7 S.hw_le (by rwa [hmq]), hmq, z_t]
        ext i; fin_cases i <;> simp [hx2, hy2]
      have hN2 : |z_0 φ₂| < S.w ∨ |z_0 θ₂| < S.w := Or.inr (by
        rwa [z_2 (by linarith [(abs_lt.mp hθ₂).1, S.hw_le]) (by linarith [(abs_lt.mp hθ₂).2, S.hw_le])])
      have hres := h_one_sheet t₁ t₂ (γ t₁ 2) hlt.le Subset.rfl hγt1_eq hout1 hout2
        (Or.inr ⟨-Z1 φ₂, θ₂, φ₂, hN2, hPhi2, fun z _ hmem => by
          rcases hmem with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩
          · exfalso; apply hno1
            refine ⟨q.1, q.2.1, hq.1, ?_, ?_⟩
            · have := congrArg (fun u : Space => u 0) hEq; simpa [phi1] using this
            · have := congrArg (fun u : Space => u 1) hEq; simpa [phi1] using this
          · have hqx : pi1x q.2.1 (-q.1) = pi1x φ₂ (-θ₂) := by
              have := congrArg (fun u : Space => u 1) hEq; rw [z_t] at this; unfold pi1x; simpa [hy2] using this
            have hqy : pi1y q.2.1 (-q.1) = pi1y φ₂ (-θ₂) := by
              have := congrArg (fun u : Space => u 0) hEq; rw [z_t] at this; unfold pi1y; simp at this; linarith
            have hqz : -Z1 q.2.1 + q.2.2 = z := by
              have := congrArg (fun u : Space => u 2) hEq; rw [z_t] at this; simpa using this
            obtain ⟨⟨k, hk⟩, _⟩ := x_v S.hw_le (by simpa using hq.1) (by simpa using hθ₂) hqx hqy
            have hZ : Z1 φ₂ = Z1 q.2.1 := by rw [hk, z_5 u_5]
            rw [hZ, ← hqz]; exact ⟨by linarith [(abs_lt.mp hq.2).1], by linarith [(abs_lt.mp hq.2).2]⟩⟩)
      exact ⟨hres.1, hres.2.1, hres.2.2.2 hlt⟩
    ·
      have hres := h_one_sheet t₁ t₂ (γ t₁ 2) hlt.le Subset.rfl hγt1_eq hout1 hout2
        (Or.inl fun z _ hmem => by
          rcases hmem with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩
          · exact hno1 ⟨q.1, q.2.1, hq.1,
              by have := congrArg (fun u : Space => u 0) hEq; simpa [phi1] using this,
              by have := congrArg (fun u : Space => u 1) hEq; simpa [phi1] using this⟩
          · exact hno2 ⟨q.1, q.2.1, hq.1,
              by have := congrArg (fun u : Space => u 0) hEq; rw [z_t] at this; simpa using this,
              by have := congrArg (fun u : Space => u 1) hEq; rw [z_t] at this; simpa using this⟩)
      exact ⟨hres.1, hres.2.1, hres.2.2.2 hlt⟩
lemma zai (S : z_3) :
    ∃ γ : ℝ → Space,
      (∀ t, HasDerivAt γ (v_r S (γ t)) t) ∧
      (∀ t, |γ t 0| < 3 / 4 ∧ |γ t 1| < 3 / 4 ∧ |γ t 2| < 3 / 4) := by
  obtain ⟨φ0, hφ0d, hφ0_dM⟩ := S.h_trapped_susp
  let q : ℝ → ℝ × ℝ × ℝ := fun t => (t, φ0 t, epsPlug / 2)
  have hqd : ∀ t, HasDerivAt q (-z_f S (q t)) t := fun t => by
    have hβ := (x_k S (hφ0_dM t)).2
    have hW : -z_f S (q t) = (1, S.wSusp t (φ0 t), 0) := by
      unfold z_f; dsimp only [q]
      rw [hβ, hφ0_dM t, w_c, (x_y (epsPlug / 2)).mpr (Or.inr rfl)]
      ext <;> simp
    rw [hW]
    exact (hasDerivAt_id t).prodMk ((hφ0d t).prodMk (hasDerivAt_const t (epsPlug / 2)))
  refine ⟨fun t => phiN S.w (q t), fun t => ?_, fun t => ?_⟩
  · exact y_g S (hqd t) (x_k S (hφ0_dM t)).1
      (by dsimp only [q]; rw [abs_of_pos (half_pos z_c)]; linarith [z_c])
  · have hmem := j_a S.hw_le (x_k S (hφ0_dM t)).1
      (q := q t) (by dsimp only [q]; rw [abs_of_pos (half_pos z_c)]; linarith [z_c])
    rcases hmem with ⟨q', hq', hEq⟩ | ⟨q', hq', hEq⟩
    · have hb := v_f S.hw_le (θ := q'.1) hq'.1 hq'.2; rw [hEq] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2]⟩
    · have hb := u_h S.hw_le (φ := q'.2.1) hq'.1 hq'.2; rw [hEq] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2]⟩
lemma k_k (S : z_3) (γ : ℝ → Space) (T : ℝ) (hT : 0 < T)
    (hγd : ∀ t, HasDerivAt γ (v_r S (γ t)) t) : γ T ≠ γ 0 := by
  intro hper
  by_cases hout : ∃ t₀ : ℝ, γ t₀ ∉ x_p S.w ∪ x_s S.w
  ·
    obtain ⟨t₀, ht₀⟩ := hout
    obtain ⟨KV, hKV⟩ := w_x S
    have hγ_per_all : ∀ t, γ (t + T) = γ t := by
      have h1 : ∀ t, HasDerivAt (fun r => γ (r + T)) (v_r S (γ (t + T))) t := fun t => by
        simpa [Function.comp_def] using (hγd (t + T)).scomp t ((hasDerivAt_id t).add_const T)
      have heq := ODE_solution_unique_univ (v := fun _ => v_r S) (s := fun _ => univ)
        (K := KV) (t₀ := 0) (fun _ => hKV.lipschitzOnWith)
        (fun t => ⟨h1 t, trivial⟩) (fun t => ⟨hγd t, trivial⟩) (by simpa using hper)
      exact fun t => congrFun heq t
    have hprog := v_7 S (show t₀ < t₀ + T by linarith)
      (fun r _ => hγd r) ht₀ (by rwa [hγ_per_all t₀])
    rw [hγ_per_all t₀] at hprog
    linarith [hprog.2.2]
  ·
    push Not at hout
    obtain ⟨M, K, hM, hK⟩ := y_e S
    obtain ⟨KV, hKV⟩ := w_x S
    have hq0_ex : ∃ q₀ : ℝ × ℝ × ℝ,
        (|z_0 q₀.2.1| < S.w ∨ |z_0 q₀.1| < S.w) ∧
        |q₀.2.2| < epsPlug ∧ phiN S.w q₀ = γ 0 := by
      rcases hout 0 with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩
      · have hmq : z_0 q.2.1 = q.2.1 := z_2
          (by linarith [(abs_lt.mp hq.1).1, S.hw_le]) (by linarith [(abs_lt.mp hq.1).2, S.hw_le])
        exact ⟨q, Or.inl (by rw [hmq]; exact hq.1), hq.2, by rw [y_8 (by rw [hmq]; exact hq.1), hmq]; exact hEq⟩
      · have hmq : z_0 q.1 = q.1 := z_2
          (by linarith [(abs_lt.mp hq.1).1, S.hw_le]) (by linarith [(abs_lt.mp hq.1).2, S.hw_le])
        exact ⟨q, Or.inr (by rw [hmq]; exact hq.1), hq.2, by rw [y_7 S.hw_le (by rw [hmq]; exact hq.1), hmq]; exact hEq⟩
    obtain ⟨q₀, hN0, hs0, hphi0⟩ := hq0_ex
    obtain ⟨q, hq_0, hqd⟩ := v_h (fun p => -z_f S p) M K hM hK q₀
    have hqN : ∀ t, |z_0 (q t).2.1| < S.w ∨ |z_0 (q t).1| < S.w :=
      q_m S hqd (by rw [hq_0]; exact hN0)
    have hsc : Continuous (fun t => (q t).2.2) :=
      (continuous_snd.comp continuous_snd).comp (continuous_iff_continuousAt.mpr fun t => (hqd t).continuousAt)
    have hanti : Antitone (fun t => (q t).2.2) := by
      refine antitone_of_deriv_nonpos (fun t => (z_z (hqd t)).differentiableAt) fun t => ?_
      rw [(z_z (hqd t)).deriv]
      change -(z_f S (q t)).2.2 ≤ 0
      linarith [w_w S (q t)]
    have hphiN_cont : Continuous (fun t => phiN S.w (q t)) :=
      u_2 S (continuous_iff_continuousAt.mpr fun t => (hqd t).continuousAt) hqN
    have hs_all : ∀ t, |(q t).2.2| < epsPlug := by
      intro t
      by_contra hge
      push Not at hge
      rcases le_or_gt 0 t with hnn | hneg
      · let E := {r : ℝ | 0 ≤ r ∧ epsPlug ≤ |(q r).2.2|}
        have hE_ne : E.Nonempty := ⟨t, hnn, hge⟩
        have hE_bdd : BddBelow E := ⟨0, fun _ hr => hr.1⟩
        have hE_cl : IsClosed E := isClosed_Ici.inter (isClosed_le continuous_const (continuous_abs.comp hsc))
        let tstar := sInf E
        have hts_mem : tstar ∈ E := hE_cl.csInf_mem hE_ne hE_bdd
        have hts_pos : 0 < tstar := by
          rcases eq_or_lt_of_le hts_mem.1 with h0 | hpos
          · have hle := hts_mem.2; rw [← h0, hq_0] at hle; linarith [hs0]
          · exact hpos
        have hIoo_lt : ∀ r ∈ Ioo 0 tstar, |(q r).2.2| < epsPlug := fun r hr => by
          by_contra hc; linarith [csInf_le hE_bdd ⟨hr.1.le, not_lt.mp hc⟩, hr.2]
        have hts_eq : |(q tstar).2.2| = epsPlug := by
          apply le_antisymm _ hts_mem.2
          have hlim : Tendsto (fun k : ℕ => |(q (tstar - tstar / ((k : ℝ) + 2))).2.2|) atTop (𝓝 |(q tstar).2.2|) :=
            ((continuous_abs.comp hsc).tendsto tstar).comp (by
              have hd : Tendsto (fun k : ℕ => tstar / ((k : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.sub hd)
          refine le_of_tendsto' hlim fun k => (hIoo_lt _ ⟨?_, ?_⟩).le
          · have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have hle : tstar / ((k : ℝ) + 2) ≤ tstar / 2 := div_le_div_of_nonneg_left hts_pos.le (by norm_num) h2
            linarith
          · linarith [div_pos hts_pos (show (0 : ℝ) < (k : ℝ) + 2 by positivity)]
        have heq_ts : γ tstar = phiN S.w (q tstar) :=
          y_m hKV
            (fun r _ => (hγd r).continuousAt.continuousWithinAt) (fun r _ => hγd r)
            hphiN_cont.continuousOn
            (fun r hr => y_g S (hqd r) (hqN r) (hIoo_lt r hr))
            (by rw [hq_0, hphi0]) tstar ⟨hts_pos.le, le_rfl⟩
        exact w_l S.hw_le (hqN tstar) hts_eq (heq_ts ▸ hout tstar)
      · let E := {r : ℝ | r ≤ 0 ∧ epsPlug ≤ |(q r).2.2|}
        have hE_ne : E.Nonempty := ⟨t, hneg.le, hge⟩
        have hE_bdd : BddAbove E := ⟨0, fun _ hr => hr.1⟩
        have hE_cl : IsClosed E := isClosed_Iic.inter (isClosed_le continuous_const (continuous_abs.comp hsc))
        let tstar := sSup E
        have hts_mem : tstar ∈ E := hE_cl.csSup_mem hE_ne hE_bdd
        have hts_neg : tstar < 0 := by
          rcases eq_or_lt_of_le hts_mem.1 with h0 | hlt
          · have hle := hts_mem.2; rw [h0, hq_0] at hle; linarith [hs0]
          · exact hlt
        have hIoo_lt : ∀ r ∈ Ioo tstar 0, |(q r).2.2| < epsPlug := fun r hr => by
          by_contra hc; linarith [le_csSup hE_bdd ⟨hr.2.le, not_lt.mp hc⟩, hr.1]
        have hts_eq : |(q tstar).2.2| = epsPlug := by
          apply le_antisymm _ hts_mem.2
          have hlim : Tendsto (fun k : ℕ => |(q (tstar + (-tstar) / ((k : ℝ) + 2))).2.2|) atTop (𝓝 |(q tstar).2.2|) :=
            ((continuous_abs.comp hsc).tendsto tstar).comp (by
              have hd : Tendsto (fun k : ℕ => (-tstar) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.add hd)
          refine le_of_tendsto' hlim fun k => (hIoo_lt _ ⟨?_, ?_⟩).le
          · linarith [div_pos (show 0 < -tstar by linarith) (show (0 : ℝ) < (k : ℝ) + 2 by positivity)]
          · have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have hle : (-tstar) / ((k : ℝ) + 2) ≤ (-tstar) / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) h2
            linarith
        have heq_ts : γ tstar = phiN S.w (q tstar) :=
          j_f hKV
            (fun r _ => (hγd r).continuousAt.continuousWithinAt) (fun r _ => hγd r)
            hphiN_cont.continuousOn
            (fun r hr => y_g S (hqd r) (hqN r) (hIoo_lt r hr))
            (by rw [hq_0, hphi0]) tstar ⟨le_rfl, hts_neg.le⟩
        exact w_l S.hw_le (hqN tstar) hts_eq (heq_ts ▸ hout tstar)
    have hγ_eq : ∀ t, γ t = phiN S.w (q t) := fun t => congrFun
      (ODE_solution_unique_univ (v := fun _ => v_r S) (s := fun _ => univ) (K := KV) (t₀ := 0)
        (fun _ => hKV.lipschitzOnWith) (fun r => ⟨hγd r, trivial⟩)
        (fun r => ⟨y_g S (hqd r) (hqN r) (hs_all r), trivial⟩)
        (by rw [hq_0, hphi0])) t
    have hphi_per : phiN S.w (q T) = phiN S.w (q 0) := by rw [← hγ_eq T, ← hγ_eq 0, hper]
    have hmod_eq : (∃ m : ℤ, (q T).1 = (q 0).1 + m) ∧ (∃ n : ℤ, (q T).2.1 = (q 0).2.1 + n) ∧
        (q T).2.2 = (q 0).2.2 := by
      rcases hqN T with hφT | hθT <;> rcases hqN 0 with hφ0 | hθ0
      · rw [y_8 hφT, y_8 hφ0] at hphi_per
        obtain ⟨⟨m, hm⟩, hφeq, hseq⟩ := w_d S.hw_le hφT hφ0 hphi_per
        refine ⟨⟨-m, by push_cast; linarith⟩, ⟨⌊(q T).2.1 + 1 / 4⌋ - ⌊(q 0).2.1 + 1 / 4⌋, ?_⟩, hseq⟩
        push_cast; linarith [z_1 (q T).2.1, z_1 (q 0).2.1]
      · rw [y_8 hφT, y_7 S.hw_le hθ0] at hphi_per
        obtain ⟨_, _, heq1, heq2, hseq⟩ := v_u S.hw_le hφT (hs_all T) hθ0 (hs_all 0) hphi_per
        refine ⟨⟨⌊(q T).1 + 1 / 4⌋ - ⌊(q 0).1 + 1 / 4⌋, ?_⟩, ⟨⌊(q T).2.1 + 1 / 4⌋ - ⌊(q 0).2.1 + 1 / 4⌋, ?_⟩, hseq⟩
        · push_cast; linarith [z_1 (q T).1, z_1 (q 0).1]
        · push_cast; linarith [z_1 (q T).2.1, z_1 (q 0).2.1]
      · rw [y_7 S.hw_le hθT, y_8 hφ0] at hphi_per
        obtain ⟨_, _, heq1, heq2, hseq⟩ := v_u S.hw_le hφ0 (hs_all 0) hθT (hs_all T) hphi_per.symm
        refine ⟨⟨⌊(q T).1 + 1 / 4⌋ - ⌊(q 0).1 + 1 / 4⌋, ?_⟩, ⟨⌊(q T).2.1 + 1 / 4⌋ - ⌊(q 0).2.1 + 1 / 4⌋, ?_⟩, hseq.symm⟩
        · push_cast; linarith [z_1 (q T).1, z_1 (q 0).1]
        · push_cast; linarith [z_1 (q T).2.1, z_1 (q 0).2.1]
      · rw [y_7 S.hw_le hθT, y_7 S.hw_le hθ0] at hphi_per
        obtain ⟨hθeq, ⟨n, hn⟩, hseq⟩ := v_s S.hw_le hθT hθ0 hphi_per
        refine ⟨⟨⌊(q T).1 + 1 / 4⌋ - ⌊(q 0).1 + 1 / 4⌋, ?_⟩, ⟨-n, by push_cast; linarith⟩, hseq⟩
        push_cast; linarith [z_1 (q T).1, z_1 (q 0).1]
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, hsT⟩ := hmod_eq
    have hq_shift : ∀ t, q (t + T) = ((q t).1 + m, (q t).2.1 + n, (q t).2.2) := by
      let q' : ℝ → ℝ × ℝ × ℝ := fun t => ((q (t + T)).1 - m, (q (t + T)).2.1 - n, (q (t + T)).2.2)
      have hq'd : ∀ t, HasDerivAt q' (-z_f S (q' t)) t := fun t => by
        have hc : HasDerivAt (fun r => q (r + T)) (-z_f S (q (t + T))) t := by
          simpa [Function.comp_def] using (hqd (t + T)).scomp t ((hasDerivAt_id t).add_const T)
        have htot := ((w_4 hc).sub_const (m : ℝ)).prodMk
          (((w_3 hc).sub_const (n : ℝ)).prodMk (z_z hc))
        have hW : z_f S (q (t + T)) = z_f S (q' t) := by
          have := y_u S ((q (t + T)).1 - m) ((q (t + T)).2.1 - n) (q (t + T)).2.2 m n
          simpa [q'] using this
        have hdeq : ((-z_f S (q (t + T))).1, (-z_f S (q (t + T))).2.1, (-z_f S (q (t + T))).2.2) =
            -z_f S (q' t) := by rw [hW]
        rwa [hdeq] at htot
      have heq := ODE_solution_unique_univ (v := fun _ => fun p => -z_f S p) (s := fun _ => univ)
        (K := K) (t₀ := 0) (fun _ => hK.lipschitzOnWith)
        (fun t => ⟨hq'd t, trivial⟩) (fun t => ⟨hqd t, trivial⟩) (by
          ext <;> simp [q', hm, hn, hsT])
      intro t
      have ht := congrFun heq t
      ext
      · have := congrArg (fun p : ℝ × ℝ × ℝ => p.1) ht; dsimp only [q'] at this; linarith
      · have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) ht; dsimp only [q'] at this; linarith
      · have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ht; dsimp only [q'] at this; exact this
    have hs_const : ∀ t, (q t).2.2 = (q 0).2.2 := by
      have hper_int : ∀ (k : ℤ) (t : ℝ), (q (t + k * T)).2.2 = (q t).2.2 := fun k t => by
        induction k using Int.induction_on with
        | zero => simp
        | succ k ih =>
          push_cast at ih ⊢
          rw [show t + ((k : ℝ) + 1) * T = (t + k * T) + T by ring, hq_shift]; exact ih
        | pred k ih =>
          push_cast at ih ⊢
          have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hq_shift (t + (-(k : ℝ) - 1) * T))
          rw [show t + (-(k : ℝ) - 1) * T + T = t + -(k : ℝ) * T by ring] at h
          rw [← h]; exact ih
      intro t
      let k : ℤ := ⌊t / T⌋
      have h1 : (k : ℝ) * T ≤ t := by have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith
      have h2 : t ≤ ((k : ℝ) + 1) * T := by have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith
      have ha := hanti h1; have hb := hanti h2
      have hka : (q (k * T)).2.2 = (q 0).2.2 := by simpa using hper_int k 0
      have hkb : (q (((k : ℝ) + 1) * T)).2.2 = (q 0).2.2 := by
        have := hper_int (k + 1) 0; push_cast at this; simpa using this
      linarith
    have hW3_zero : ∀ t, (z_f S (q t)).2.2 = 0 := fun t => by
      have hd1 := z_z (hqd t)
      have hd2 : HasDerivAt (fun r => (q r).2.2) 0 t := by
        have : (fun r => (q r).2.2) = fun _ => (q 0).2.2 := funext hs_const
        rw [this]; exact hasDerivAt_const t _
      have h0 := hd1.unique hd2
      change -(z_f S (q t)).2.2 = 0 at h0
      linarith
    have hβ_one : ∀ t, y_4 S.w (q t).1 (q t).2.1 = 1 := fun t => ((x_j S (q t)).mp (hW3_zero t)).1
    have hs0_pm : (q 0).2.2 = -(epsPlug / 2) ∨ (q 0).2.2 = epsPlug / 2 :=
      ((x_j S (q 0)).mp (hW3_zero 0)).2.2
    rcases hs0_pm with hs_neg | hs_pos
    ·
      have hθd : ∀ t, HasDerivAt (fun r => (q (-r)).1) 1 t := fun t => by
        have hc : HasDerivAt (fun r => q (-r)) (z_f S (q (-t))) t := by
          simpa [Function.comp_def] using (hqd (-t)).scomp t (hasDerivAt_neg t)
        have h1 := w_4 hc
        have hv : (z_f S (q (-t))).1 = 1 := by
          unfold z_f; dsimp only; rw [hβ_one (-t), hs_const (-t), hs_neg, v_5, one_mul]
        rwa [hv] at h1
      have hφd : ∀ t, HasDerivAt (fun r => (q (-r)).2.1) (S.wSusp (q (-t)).1 (q (-t)).2.1) t := fun t => by
        have hc : HasDerivAt (fun r => q (-r)) (z_f S (q (-t))) t := by
          simpa [Function.comp_def] using (hqd (-t)).scomp t (hasDerivAt_neg t)
        have h1 := w_3 hc
        have hv : (z_f S (q (-t))).2.1 = S.wSusp (q (-t)).1 (q (-t)).2.1 := by
          unfold z_f; dsimp only; rw [hβ_one (-t), hs_const (-t), hs_neg, v_5, one_mul, one_mul]
        rwa [hv] at h1
      have hq_negT := hq_shift (-T)
      rw [neg_add_cancel] at hq_negT
      exact S.h_no_per_susp hT hθd hφd
        ⟨-m, by have := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hq_negT; simp only [neg_zero] at *; push_cast; linarith⟩
        ⟨-n, by have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hq_negT; simp only [neg_zero] at *; push_cast; linarith⟩
    ·
      have hθd : ∀ t, HasDerivAt (fun r => (q r).1) 1 t := fun t => by
        have h1 := w_4 (hqd t)
        have hv : (-z_f S (q t)).1 = 1 := by
          change -(z_f S (q t)).1 = 1
          unfold z_f; dsimp only; rw [hβ_one t, hs_const t, hs_pos, w_c]; ring
        rwa [hv] at h1
      have hφd : ∀ t, HasDerivAt (fun r => (q r).2.1) (S.wSusp (q t).1 (q t).2.1) t := fun t => by
        have h1 := w_3 (hqd t)
        have hv : (-z_f S (q t)).2.1 = S.wSusp (q t).1 (q t).2.1 := by
          change -(z_f S (q t)).2.1 = S.wSusp (q t).1 (q t).2.1
          unfold z_f; dsimp only; rw [hβ_one t, hs_const t, hs_pos, w_c]; ring
        rwa [hv] at h1
      exact S.h_no_per_susp hT hθd hφd ⟨m, hm⟩ ⟨n, hn⟩
lemma zat (S : z_3) (γ : ℝ → Space) (t₁ t₂ : ℝ) (hlt : t₁ < t₂)
    (hγd : ∀ t ∈ Icc t₁ t₂, HasDerivAt γ (v_r S (γ t)) t)
    (hIoo : ∀ t ∈ Ioo t₁ t₂, |γ t 0| < 3 / 4 ∧ |γ t 1| < 3 / 4 ∧ |γ t 2| < 3 / 4)
    (hz1 : γ t₁ 2 = 3 / 4)
    (hnot2 : ¬ (|γ t₂ 0| < 3 / 4 ∧ |γ t₂ 1| < 3 / 4 ∧ |γ t₂ 2| < 3 / 4)) :
    γ t₂ 0 = γ t₁ 0 ∧ γ t₂ 1 = γ t₁ 1 ∧ γ t₂ 2 = -(3 / 4) := by
  have hout1 : γ t₁ ∉ x_p S.w ∪ x_s S.w := by
    rintro (⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩)
    · have hz := (v_f S.hw_le (θ := q.1) hq.1 hq.2).2.2; rw [hEq, hz1, abs_of_pos (by norm_num)] at hz; linarith
    · have hz := (u_h S.hw_le (φ := q.2.1) hq.1 hq.2).2.2; rw [hEq, hz1, abs_of_pos (by norm_num)] at hz; linarith
  have hout2 : γ t₂ ∉ x_p S.w ∪ x_s S.w := by
    rintro (⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩)
    · have hb := v_f S.hw_le (θ := q.1) hq.1 hq.2; rw [hEq] at hb
      exact hnot2 ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2]⟩
    · have hb := u_h S.hw_le (φ := q.2.1) hq.1 hq.2; rw [hEq] at hb
      exact hnot2 ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2]⟩
  have hprog := v_7 S hlt hγd hout1 hout2
  have hcont : ContinuousOn γ (Icc t₁ t₂) := fun t ht => (hγd t ht).continuousAt.continuousWithinAt
  have hbd2 : |γ t₂ 0| ≤ 3 / 4 ∧ |γ t₂ 1| ≤ 3 / 4 ∧ |γ t₂ 2| ≤ 3 / 4 := by
    have hlim : ∀ i : Fin 3, Tendsto (fun k : ℕ => |γ (t₂ - (t₂ - t₁) / ((k : ℝ) + 2)) i|) atTop (𝓝 |γ t₂ i|) := fun i => by
      have hc : ContinuousWithinAt (fun r => |γ r i|) (Icc t₁ t₂) t₂ :=
        continuous_abs.continuousAt.comp_continuousWithinAt ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.continuousAt.comp_continuousWithinAt (hcont t₂ ⟨hlt.le, le_rfl⟩))
      refine hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · have hd : Tendsto (fun k : ℕ => (t₂ - t₁) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hd
      · refine Eventually.of_forall fun k => ?_
        have hpos : 0 < (t₂ - t₁) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
        have hle : (t₂ - t₁) / ((k : ℝ) + 2) ≤ t₂ - t₁ := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          nlinarith
        exact ⟨by linarith, by linarith⟩
    have hmem : ∀ k : ℕ, t₂ - (t₂ - t₁) / ((k : ℝ) + 2) ∈ Ioo t₁ t₂ := fun k => by
      have hpos : 0 < (t₂ - t₁) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
      have hlt' : (t₂ - t₁) / ((k : ℝ) + 2) < t₂ - t₁ := by
        rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      exact ⟨by linarith, by linarith⟩
    exact ⟨le_of_tendsto' (hlim 0) fun k => (hIoo _ (hmem k)).1.le,
      le_of_tendsto' (hlim 1) fun k => (hIoo _ (hmem k)).2.1.le,
      le_of_tendsto' (hlim 2) fun k => (hIoo _ (hmem k)).2.2.le⟩
  let η : ℝ := min (1 / 16) ((t₂ - t₁) / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hstr1 := z_i S (a := t₁) (b := t₁ + η) (x₀ := γ t₁ 0) (y₀ := γ t₁ 1) (z_a := 3 / 4)
    (by linarith) (fun r hr => hγd r ⟨hr.1, hr.2.trans (by linarith [min_le_right (1 / 16 : ℝ) ((t₂ - t₁) / 2)])⟩)
    (by ext i; fin_cases i <;> simp [hz1])
    (fun z hz hmem => by
      have hz_gt : 5 / 8 < z := by linarith [hz.1, min_le_left (1 / 16 : ℝ) ((t₂ - t₁) / 2)]
      rcases hmem with ⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩
      · have hz := (v_f S.hw_le (θ := q.1) hq.1 hq.2).2.2; rw [hEq] at hz
        simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hz
        rw [abs_of_pos (by linarith)] at hz; linarith
      · have hz := (u_h S.hw_le (φ := q.2.1) hq.1 hq.2).2.2; rw [hEq] at hz
        simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hz
        rw [abs_of_pos (by linarith)] at hz; linarith)
    (t₁ + η) ⟨by linarith, le_rfl⟩
  have ht1η_Ioo : t₁ + η ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith [min_le_right (1 / 16 : ℝ) ((t₂ - t₁) / 2)]⟩
  have h0_lt : |γ t₂ 0| < 3 / 4 := by
    rw [hprog.1]; have := (hIoo _ ht1η_Ioo).1; rw [hstr1] at this; simpa using this
  have h1_lt : |γ t₂ 1| < 3 / 4 := by
    rw [hprog.2.1]; have := (hIoo _ ht1η_Ioo).2.1; rw [hstr1] at this; simpa using this
  have h2_abs : |γ t₂ 2| = 3 / 4 := by
    apply le_antisymm hbd2.2.2
    by_contra hlt'; exact hnot2 ⟨h0_lt, h1_lt, not_le.mp hlt'⟩
  have h2_neg : γ t₂ 2 = -(3 / 4) := by
    rcases eq_or_eq_neg_of_abs_eq h2_abs with hpos | hneg
    · linarith [hprog.2.2, hz1]
    · exact hneg
  exact ⟨hprog.1, hprog.2.1, h2_neg⟩
def buildPlugData (S : z_3) : y_n where
  V := v_r S
  hV_c1 := j_n S
  hV_outside := fun _ hu => q_8 S hu
  hV_ne_zero := zaj S
  hV_trapped := zai S
  hV_no_periodic := k_k S
  hV_mirror := zat S
end Sec4BPlug
section Sec5Main
def dot3 (a b : Space) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
lemma x_w (x : Space) : ‖x‖ ^ 2 = dot3 x x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, dot3]
  ring
lemma q_n : ContDiff ℝ 1 (fun x : Space => ‖x‖ ^ 2) := by
  have heq : (fun x : Space => ‖x‖ ^ 2) = fun x => (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    ext x; rw [x_w]; unfold dot3; ring
  rw [heq]
  have hp : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : Space => (x i) ^ 2) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := 1)).pow 2
  exact ((hp 0).add (hp 1)).add (hp 2)
lemma w_z {γ : ℝ → Space} {v : Space} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * dot3 v (γ t)) t := by
  have heq : (fun s => ‖γ s‖ ^ 2) = fun s => (γ s 0) ^ 2 + (γ s 1) ^ 2 + (γ s 2) ^ 2 := by
    ext s; rw [x_w]; unfold dot3; ring
  rw [heq]
  have hc : ∀ i : Fin 3, HasDerivAt (fun s => (γ s i) ^ 2) (2 * v i * γ t i) t := fun i => by
    have h1 : HasDerivAt (fun s => γ s i) (v i) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ
    have h2 := h1.pow 2
    have hdeq : ((2 : ℕ) : ℝ) * (γ t i) ^ (2 - 1) * v i = 2 * v i * γ t i := by norm_num; ring
    rwa [hdeq] at h2
  have hsum := ((hc 0).fun_add (hc 1)).fun_add (hc 2)
  have hdeq : 2 * v 0 * γ t 0 + 2 * v 1 * γ t 1 + 2 * v 2 * γ t 2 = 2 * dot3 v (γ t) := by
    unfold dot3; ring
  rwa [hdeq] at hsum
def q_7 (n : ℕ) : ℝ := 3 / (2 : ℝ) ^ (n + 3)
def y_h (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ (n + 5)
def z_6 (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ (n + 6)
def y_d (n : ℕ) : ℝ := (z_6 n) ^ 3
def z_l (n : ℕ) : Space := !₂[(0 : ℝ), 0, q_7 n]
lemma zac (n : ℕ) : 0 < q_7 n := by unfold q_7; positivity
lemma u_9 (n : ℕ) : 0 < y_h n := by unfold y_h; positivity
lemma z_e (n : ℕ) : 0 < z_6 n := by unfold z_6; positivity
lemma u_a (n : ℕ) : 0 < y_d n := by unfold y_d; exact pow_pos (z_e n) 3
lemma v_m (n : ℕ) : y_h n = 2 * z_6 n := by
  unfold y_h z_6; rw [pow_succ]; ring
lemma zar (n : ℕ) : q_7 n = 12 * y_h n := by
  unfold q_7 y_h
  have h : (2 : ℝ) ^ (n + 5) = 4 * (2 : ℝ) ^ (n + 3) := by
    rw [show n + 5 = (n + 3) + 2 by omega, pow_add]; ring
  rw [h]; ring
lemma m_o (n : ℕ) : ‖z_l n‖ = q_7 n := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, z_l, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, abs_zero,
    sq, zero_mul, zero_add]
  rw [← sq, Real.sqrt_sq (abs_nonneg _), abs_of_pos (zac n)]
lemma z_k {n : ℕ} {x : Space} (hx : ‖x - z_l n‖ ≤ y_h n) :
    1 / (2 : ℝ) ^ (n + 2) < ‖x‖ ∧ ‖x‖ < 1 / (2 : ℝ) ^ (n + 1) ∧
    11 * y_h n ≤ ‖x‖ ∧ ‖x‖ ≤ 13 * y_h n ∧ 11 * y_h n ≤ x 2 := by
  have hp := m_o n
  have hr := zar n
  have hs := u_9 n
  have hpow1 : (1 : ℝ) / (2 : ℝ) ^ (n + 2) = 8 * y_h n := by
    unfold y_h; rw [show n + 5 = (n + 2) + 3 by omega, pow_add]; ring
  have hpow2 : (1 : ℝ) / (2 : ℝ) ^ (n + 1) = 16 * y_h n := by
    unfold y_h; rw [show n + 5 = (n + 1) + 4 by omega, pow_add]; ring
  have hlow : q_7 n - y_h n ≤ ‖x‖ := by
    have htri := norm_sub_norm_le (z_l n) x
    rw [hp, norm_sub_rev] at htri; linarith
  have hhi : ‖x‖ ≤ q_7 n + y_h n := by
    have htri := norm_add_le (x - z_l n) (z_l n)
    rw [sub_add_cancel, hp] at htri; linarith
  have hx2 : |x 2 - q_7 n| ≤ y_h n := by
    have hcomp := PiLp.norm_apply_le (x - z_l n) 2
    have hval : (x - z_l n) 2 = x 2 - q_7 n := by simp [z_l]
    rw [hval, Real.norm_eq_abs] at hcomp
    exact hcomp.trans hx
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith [(abs_le.mp hx2).1]⟩
lemma u_d {m n : ℕ} (hmn : m ≠ n) {x : Space}
    (hm : ‖x - z_l m‖ ≤ y_h m) (hn : ‖x - z_l n‖ ≤ y_h n) : False := by
  have hm' := z_k hm
  have hn' := z_k hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hpow : (1 : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / (2 : ℝ) ^ (m + 2) := by
      have : (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact one_div_le_one_div_of_le (by positivity) this
    linarith [hm'.1, hn'.2.1]
  · have hpow : (1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 / (2 : ℝ) ^ (n + 2) := by
      have : (2 : ℝ) ^ (n + 2) ≤ (2 : ℝ) ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact one_div_le_one_div_of_le (by positivity) this
    linarith [hn'.1, hm'.2.1]
lemma x_4 {x : Space} (_hx : x ≠ 0)
    {m n : ℕ} {y z : Space}
    (hy : y ∈ ball x (‖x‖ / 10)) (hz : z ∈ ball x (‖x‖ / 10))
    (hm : ‖y - z_l m‖ ≤ y_h m) (hn : ‖z - z_l n‖ ≤ y_h n) : m = n := by
  by_contra hmn
  have hnorm_y : ‖y‖ < (11 / 10) * ‖x‖ := by
    have h1 : ‖y - x‖ < ‖x‖ / 10 := by simpa [mem_ball, dist_eq_norm] using hy
    have h2 := norm_add_le (y - x) x
    rw [sub_add_cancel] at h2; linarith
  have hnorm_z : (9 / 10) * ‖x‖ < ‖z‖ := by
    have h1 : ‖z - x‖ < ‖x‖ / 10 := by simpa [mem_ball, dist_eq_norm] using hz
    have h2 := norm_sub_norm_le x z
    rw [norm_sub_rev] at h2; linarith
  have hnorm_z' : ‖z‖ < (11 / 10) * ‖x‖ := by
    have h1 : ‖z - x‖ < ‖x‖ / 10 := by simpa [mem_ball, dist_eq_norm] using hz
    have h2 := norm_add_le (z - x) x
    rw [sub_add_cancel] at h2; linarith
  have hnorm_y' : (9 / 10) * ‖x‖ < ‖y‖ := by
    have h1 : ‖y - x‖ < ‖x‖ / 10 := by simpa [mem_ball, dist_eq_norm] using hy
    have h2 := norm_sub_norm_le x y
    rw [norm_sub_rev] at h2; linarith
  have hm' := z_k hm
  have hn' := z_k hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hS : 2 * y_h n ≤ y_h m := by
      unfold y_h
      have hpow : 2 * (2 : ℝ) ^ (m + 5) ≤ (2 : ℝ) ^ (n + 5) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 5) := by positivity
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n + 5) := by positivity
      rw [mul_one_div, div_le_div_iff₀ hpos2 hpos]
      linarith
    have hratio : 9 * ‖y‖ < 11 * ‖z‖ := by linarith
    linarith [hm'.2.2.1, hn'.2.2.2.1, u_9 m]
  · have hS : 2 * y_h m ≤ y_h n := by
      unfold y_h
      have hpow : 2 * (2 : ℝ) ^ (n + 5) ≤ (2 : ℝ) ^ (m + 5) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 5) := by positivity
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (m + 5) := by positivity
      rw [mul_one_div, div_le_div_iff₀ hpos2 hpos]
      linarith
    have hratio : 9 * ‖z‖ < 11 * ‖y‖ := by linarith
    linarith [hn'.2.2.1, hm'.2.2.2.1, u_9 n]
def w_m (n : ℕ) (x : Space) : Prop :=
  |(z_6 n)⁻¹ * (x - z_l n) 0| < 3 / 4 ∧
  |(z_6 n)⁻¹ * (x - z_l n) 1| < 3 / 4 ∧
  |(z_6 n)⁻¹ * (x - z_l n) 2| < 3 / 4
lemma u_3 {n : ℕ} {x : Space}
    (h0 : |(z_6 n)⁻¹ * (x - z_l n) 0| ≤ 3 / 4)
    (h1 : |(z_6 n)⁻¹ * (x - z_l n) 1| ≤ 3 / 4)
    (h2 : |(z_6 n)⁻¹ * (x - z_l n) 2| ≤ 3 / 4) :
    ‖(z_6 n)⁻¹ • (x - z_l n)‖ ^ 2 ≤ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have s0 : ((z_6 n)⁻¹ * (x - z_l n) 0) ^ 2 ≤ (3 / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have s1 : ((z_6 n)⁻¹ * (x - z_l n) 1) ^ 2 ≤ (3 / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have s2 : ((z_6 n)⁻¹ * (x - z_l n) 2) ^ 2 ≤ (3 / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith
lemma y_i {n : ℕ} {x : Space}
    (h0 : |(z_6 n)⁻¹ * (x - z_l n) 0| ≤ 3 / 4)
    (h1 : |(z_6 n)⁻¹ * (x - z_l n) 1| ≤ 3 / 4)
    (h2 : |(z_6 n)⁻¹ * (x - z_l n) 2| ≤ 3 / 4) :
    ‖x - z_l n‖ < y_h n := by
  have hsq := u_3 h0 h1 h2
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (z_e n).le), mul_pow] at hsq
  have hlt : ‖x - z_l n‖ ^ 2 < (y_h n) ^ 2 := by
    rw [v_m n]
    have hh : 0 < (z_6 n) ^ 2 := sq_pos_of_pos (z_e n)
    have h1' : ‖x - z_l n‖ ^ 2 ≤ 2 * (z_6 n) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hh.le
      have hcancel : (z_6 n) ^ 2 * ((z_6 n)⁻¹ ^ 2 * ‖x - z_l n‖ ^ 2) = ‖x - z_l n‖ ^ 2 := by
        have hne : z_6 n ≠ 0 := (z_e n).ne'
        field_simp
      linarith
    nlinarith
  nlinarith [norm_nonneg (x - z_l n), u_9 n]
lemma z_x {n : ℕ} {x : Space} (hx : w_m n x) :
    ‖x - z_l n‖ < y_h n :=
  y_i hx.1.le hx.2.1.le hx.2.2.le
lemma zak (n : ℕ) : IsOpen {x : Space | w_m n x} := by
  have hc : ∀ i : Fin 3, Continuous (fun x : Space => |(z_6 n)⁻¹ * (x - z_l n) i|) := fun i =>
    continuous_abs.comp (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp (continuous_id.sub continuous_const)))
  exact ((isOpen_lt (hc 0) continuous_const).inter
    ((isOpen_lt (hc 1) continuous_const).inter (isOpen_lt (hc 2) continuous_const)))
def w_r (u : Space) : ℝ := 1 - ramp (‖u‖ ^ 2 - 2)
lemma q_4 : ContDiff ℝ 1 w_r :=
  contDiff_const.sub (j_m.comp (q_n.sub contDiff_const))
lemma j_6 (u : Space) : 0 ≤ w_r u := by
  unfold w_r; linarith [v_e (‖u‖ ^ 2 - 2)]
lemma j_7 (u : Space) : w_r u ≤ 1 := by
  unfold w_r; linarith [w_f (‖u‖ ^ 2 - 2)]
lemma zaz {u : Space} (hu : ‖u‖ ^ 2 ≤ 2) : w_r u = 1 := by
  unfold w_r; rw [z_y (by linarith)]; ring
lemma zao {u : Space} (hu : 3 ≤ ‖u‖ ^ 2) : w_r u = 0 := by
  unfold w_r; rw [y_5 (by linarith)]; ring
def zbc (r2 : ℝ) : ℝ := r2 ^ 2 * (1 - ramp (r2 - 1))
lemma m_i : ContDiff ℝ 1 zbc :=
  (contDiff_id.pow 2).mul (contDiff_const.sub (j_m.comp (contDiff_id.sub contDiff_const)))
def z_b (x : Space) : Space := -(zbc (‖x‖ ^ 2)) • x
lemma x_c : ContDiff ℝ 1 z_b :=
  ((m_i.comp q_n).neg).smul contDiff_id
lemma y_t {x : Space} (hx : ‖x‖ ≤ 1) :
    z_b x = -(‖x‖ ^ 4) • x := by
  unfold z_b zbc
  have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  rw [z_y (by linarith)]; ring_nf
lemma k_6 : z_b 0 = 0 := by simp [z_b]
lemma q_f {x : Space} (hx : 2 ≤ ‖x‖) : z_b x = 0 := by
  unfold z_b zbc
  have hsq : 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [y_5 (by linarith)]; simp
lemma u_x : HasFDerivAt z_b (0 : Space →L[ℝ] Space) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : Space) (show 0 < min 1 c from lt_min one_pos hc)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx1 : ‖x‖ ≤ 1 := (hx.trans_le (min_le_left _ _)).le
  have hxc : ‖x‖ ≤ c := (hx.trans_le (min_le_right _ _)).le
  rw [y_t hx1, k_6, sub_zero, zero_apply,
    sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have hpow : ‖x‖ ^ 4 ≤ ‖x‖ := by
    have h1 : ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    have h2 : ‖x‖ ^ 4 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    linarith
  nlinarith [norm_nonneg x]
lemma j_e : fderiv ℝ z_b 0 = 0 :=
  u_x.fderiv
def z_4 (n : ℕ) (x : Space) : Space :=
  (z_6 n)⁻¹ • (x - z_l n)
lemma v_d (n : ℕ) : ContDiff ℝ 1 (z_4 n) :=
  (contDiff_id.sub contDiff_const).const_smul (z_6 n)⁻¹
lemma j_d (n : ℕ) (x : Space) :
    HasFDerivAt (z_4 n) ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space) x := by
  have h1 : HasFDerivAt (fun y : Space => y - z_l n) (ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).sub_const (z_l n)
  exact h1.const_smul (z_6 n)⁻¹
def x_1 (P : y_n) (n : ℕ) (x : Space) : Space :=
  w_r (z_4 n x) • (y_d n • P.V (z_4 n x) - z_b x)
lemma k_l (P : y_n) (n : ℕ) : ContDiff ℝ 1 (x_1 P n) :=
  (q_4.comp (v_d n)).smul
    (((P.hV_c1.comp (v_d n)).const_smul (y_d n)).sub x_c)
lemma v_8 (P : y_n) {n : ℕ} {x : Space}
    (hx : (9 / 5) * z_6 n ≤ ‖x - z_l n‖) : x_1 P n x = 0 := by
  unfold x_1
  have hsq : 3 ≤ ‖z_4 n x‖ ^ 2 := by
    unfold z_4
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (z_e n).le), mul_pow]
    have hpos : 0 < z_6 n := z_e n
    have hne : z_6 n ≠ 0 := hpos.ne'
    have h1 : (9 / 5) ^ 2 ≤ ((z_6 n)⁻¹ * ‖x - z_l n‖) ^ 2 := by
      have hmul : (9 / 5) ≤ (z_6 n)⁻¹ * ‖x - z_l n‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hpos]; linarith
      nlinarith
    rw [mul_pow] at h1
    linarith
  rw [zao hsq, zero_smul]
lemma z_w (P : y_n) {n : ℕ} {x : Space}
    (hx : y_h n ≤ ‖x - z_l n‖) : x_1 P n x = 0 :=
  v_8 P (by rw [v_m] at hx; linarith [z_e n])
def z_p (P : y_n) (x : Space) : Space :=
  z_b x + ∑' n : ℕ, x_1 P n x
lemma k_z (P : y_n) : z_p P 0 = 0 := by
  unfold z_p
  rw [k_6, zero_add]
  have hzero : (fun n : ℕ => x_1 P n 0) = fun _ => 0 := funext fun n =>
    z_w P (by rw [zero_sub, norm_neg, m_o, zar]; linarith [u_9 n])
  rw [hzero, tsum_zero]
lemma y_2 (P : y_n) {x : Space}
    (h : ∀ n : ℕ, y_h n ≤ ‖x - z_l n‖) : z_p P x = z_b x := by
  unfold z_p
  have hzero : (fun n : ℕ => x_1 P n x) = fun _ => 0 := funext fun n =>
    z_w P (h n)
  rw [hzero, tsum_zero, add_zero]
lemma w_i (P : y_n) {n : ℕ} {x : Space}
    (hx : ‖x - z_l n‖ ≤ y_h n) :
    z_p P x = z_b x + x_1 P n x := by
  unfold z_p
  congr 1
  refine tsum_eq_single n fun m hm => z_w P ?_
  by_contra hlt
  exact u_d hm (le_of_not_ge hlt) hx
lemma y_0 (P : y_n) {n : ℕ} {x : Space}
    (h0 : |(z_6 n)⁻¹ * (x - z_l n) 0| ≤ 3 / 4)
    (h1 : |(z_6 n)⁻¹ * (x - z_l n) 1| ≤ 3 / 4)
    (h2 : |(z_6 n)⁻¹ * (x - z_l n) 2| ≤ 3 / 4) :
    z_p P x = y_d n • P.V (z_4 n x) := by
  rw [w_i P (y_i h0 h1 h2).le]
  unfold x_1
  have hb : w_r (z_4 n x) = 1 := zaz (u_3 h0 h1 h2)
  rw [hb, one_smul]
  abel
lemma x_g (P : y_n) {x : Space} (hx : 2 ≤ ‖x‖) :
    z_p P x = 0 := by
  rw [y_2 P, q_f hx]
  intro n
  by_contra hlt
  have hm := z_k (le_of_not_ge hlt)
  have h1 : (1 : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    exact le_self_pow₀ (by norm_num) (by omega)
  linarith [hm.2.1]
lemma x_d (P : y_n) {x : Space} (hx : x ≠ 0) :
    (∃ n : ℕ, z_p P =ᶠ[𝓝 x] fun y => z_b y + x_1 P n y) ∨
    z_p P =ᶠ[𝓝 x] z_b := by
  have hpos : 0 < ‖x‖ / 10 := by have := norm_pos_iff.mpr hx; positivity
  by_cases hex : ∃ n : ℕ, ∃ y ∈ ball x (‖x‖ / 10), ‖y - z_l n‖ ≤ y_h n
  · obtain ⟨n, y₀, hy₀, hyn⟩ := hex
    left
    refine ⟨n, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
    unfold z_p
    congr 1
    refine tsum_eq_single n fun m hm => z_w P ?_
    by_contra hlt
    exact hm (x_4 hx hy hy₀ (le_of_not_ge hlt) hyn)
  · right
    filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
    refine y_2 P fun n => ?_
    by_contra hlt
    exact hex ⟨n, y, hy, le_of_not_ge hlt⟩
lemma x_a (P : y_n) {x : Space}
    (hx : x ≠ 0) (hout : ∀ n : ℕ, y_h n < ‖x - z_l n‖) :
    z_p P =ᶠ[𝓝 x] z_b := by
  rcases x_d P hx with ⟨n, hev⟩ | hev
  · have hlt : (9 / 5) * z_6 n < ‖x - z_l n‖ := by
      have := hout n; rw [v_m] at this; linarith [z_e n]
    have hopen : IsOpen {y : Space | (9 / 5) * z_6 n < ‖y - z_l n‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    filter_upwards [hev, hopen.mem_nhds hlt] with y hy1 hy2
    rw [hy1, v_8 P (le_of_lt hy2), add_zero]
  · exact hev
lemma w_n (P : y_n) :
    HasFDerivAt (z_p P) (0 : Space →L[ℝ] Space) 0 := by
  have hcV : Continuous P.V := P.hV_c1.continuous
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn hcV.continuousOn
  let M0' : ℝ := max M0 0
  have hM0' : ∀ u : Space, ‖u‖ ≤ 2 → ‖P.V u‖ ≤ M0' := fun u hu =>
    (hM0 u (by simpa [mem_closedBall, dist_zero_right] using hu)).trans (le_max_left _ _)
  have hM0_nn : 0 ≤ M0' := le_max_right _ _
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let C : ℝ := M0' + 2
  have hC : 0 < C := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Space) (show 0 < min (1 / 2) (c / C) from lt_min (by norm_num) (by positivity))] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx_half : ‖x‖ < 1 / 2 := hx.trans_le (min_le_left _ _)
  have hx_c : ‖x‖ < c / C := hx.trans_le (min_le_right _ _)
  rw [k_z, sub_zero, zero_apply, sub_zero, sub_zero]
  have hrad : ‖z_b x‖ ≤ ‖x‖ ^ 2 := by
    rw [y_t (by linarith), norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    have h1 : ‖x‖ ^ 4 ≤ ‖x‖ := by
      have h2 : ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
      nlinarith [sq_nonneg ‖x‖]
    nlinarith [norm_nonneg x]
  have hX_le : ‖z_p P x‖ ≤ C * ‖x‖ ^ 2 := by
    by_cases hex : ∃ n : ℕ, ‖x - z_l n‖ ≤ y_h n
    · obtain ⟨n, hn⟩ := hex
      rw [w_i P hn]
      have hm := z_k hn
      have hH_le : z_6 n ≤ ‖x‖ := by rw [v_m] at hm; linarith [hm.2.2.1, z_e n]
      have hu_le : ‖z_4 n x‖ ≤ 2 := by
        unfold z_4
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (z_e n).le), inv_mul_eq_div,
          div_le_iff₀ (z_e n)]
        rw [v_m] at hn; linarith
      have hplug : ‖x_1 P n x‖ ≤ M0' * ‖x‖ ^ 2 + ‖x‖ ^ 2 := by
        unfold x_1
        rw [norm_smul, Real.norm_of_nonneg (j_6 _)]
        calc w_r (z_4 n x) * ‖y_d n • P.V (z_4 n x) - z_b x‖
          _ ≤ 1 * (‖y_d n • P.V (z_4 n x)‖ + ‖z_b x‖) :=
            mul_le_mul (j_7 _) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
          _ = y_d n * ‖P.V (z_4 n x)‖ + ‖z_b x‖ := by
            rw [one_mul, norm_smul, Real.norm_of_nonneg (u_a n).le]
          _ ≤ (z_6 n) ^ 3 * M0' + ‖x‖ ^ 2 := by
            have h1 := hM0' _ hu_le
            unfold y_d
            nlinarith [pow_nonneg (z_e n).le 3]
          _ ≤ ‖x‖ ^ 2 * M0' + ‖x‖ ^ 2 := by
            have hH1 : z_6 n ≤ 1 := by linarith
            have hH3 : (z_6 n) ^ 3 ≤ ‖x‖ ^ 2 := by
              have h2 : (z_6 n) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [z_e n]
              nlinarith [sq_nonneg (z_6 n)]
            nlinarith
          _ = M0' * ‖x‖ ^ 2 + ‖x‖ ^ 2 := by ring
      calc ‖z_b x + x_1 P n x‖
        _ ≤ ‖z_b x‖ + ‖x_1 P n x‖ := norm_add_le _ _
        _ ≤ ‖x‖ ^ 2 + (M0' * ‖x‖ ^ 2 + ‖x‖ ^ 2) := add_le_add hrad hplug
        _ = C * ‖x‖ ^ 2 := by dsimp only [C]; ring
    · push Not at hex
      rw [y_2 P (fun n => (hex n).le)]
      have : 1 ≤ C := by dsimp only [C]; linarith
      nlinarith [sq_nonneg ‖x‖]
  have hCx : C * ‖x‖ ≤ c := by
    have := mul_lt_mul_of_pos_left hx_c hC
    rw [mul_div_cancel₀ _ hC.ne'] at this
    exact this.le
  calc ‖z_p P x‖ ≤ C * ‖x‖ ^ 2 := hX_le
    _ = (C * ‖x‖) * ‖x‖ := by ring
    _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right hCx (norm_nonneg x)
lemma v_6 (P : y_n) :
    ContinuousAt (fderiv ℝ (z_p P)) 0 := by
  have hfd0 := w_n P
  have hcV : Continuous P.V := P.hV_c1.continuous
  have hcDV : Continuous (fderiv ℝ P.V) := P.hV_c1.continuous_fderiv one_ne_zero
  have hcDb : Continuous (fderiv ℝ w_r) := q_4.continuous_fderiv one_ne_zero
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn hcV.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn hcDV.continuousOn
  obtain ⟨B1, hB1⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn hcDb.continuousOn
  let M0' : ℝ := max M0 0
  let M1' : ℝ := max M1 0
  let B1' : ℝ := max B1 0
  have hM0' : ∀ u : Space, ‖u‖ ≤ 2 → ‖P.V u‖ ≤ M0' := fun u hu =>
    (hM0 u (by simpa [mem_closedBall, dist_zero_right] using hu)).trans (le_max_left _ _)
  have hM1' : ∀ u : Space, ‖u‖ ≤ 2 → ‖fderiv ℝ P.V u‖ ≤ M1' := fun u hu =>
    (hM1 u (by simpa [mem_closedBall, dist_zero_right] using hu)).trans (le_max_left _ _)
  have hB1' : ∀ u : Space, ‖u‖ ≤ 2 → ‖fderiv ℝ w_r u‖ ≤ B1' := fun u hu =>
    (hB1 u (by simpa [mem_closedBall, dist_zero_right] using hu)).trans (le_max_left _ _)
  have hM0_nn : 0 ≤ M0' := le_max_right _ _
  have hM1_nn : 0 ≤ M1' := le_max_right _ _
  have hB1_nn : 0 ≤ B1' := le_max_right _ _
  rw [ContinuousAt, hfd0.fderiv, Metric.tendsto_nhds]
  intro ε hε
  have hrad_cont : ContinuousAt (fderiv ℝ z_b) 0 :=
    (x_c.continuous_fderiv one_ne_zero).continuousAt
  rw [ContinuousAt, j_e, Metric.tendsto_nhds] at hrad_cont
  have hrad_ev := hrad_cont (ε / 4) (by positivity)
  let K : ℝ := M1' + B1' * M0' + 32 * B1' + 1
  have hK : 0 < K := by positivity
  filter_upwards [hrad_ev, Metric.ball_mem_nhds (0 : Space)
    (show 0 < min (1 / 2) (Real.sqrt (ε / (2 * K))) from lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)))] with y hy_rad hy_ball
  rw [Metric.mem_ball, dist_zero_right] at hy_ball
  rw [dist_zero_right] at hy_rad ⊢
  have hy_half : ‖y‖ < 1 / 2 := hy_ball.trans_le (min_le_left _ _)
  have hy_sq : ‖y‖ ^ 2 < ε / (2 * K) := by
    have h1 : ‖y‖ < Real.sqrt (ε / (2 * K)) := hy_ball.trans_le (min_le_right _ _)
    have h2 : ‖y‖ ^ 2 < (Real.sqrt (ε / (2 * K))) ^ 2 := by
      nlinarith [norm_nonneg y, Real.sqrt_nonneg (ε / (2 * K))]
    rwa [Real.sq_sqrt (by positivity)] at h2
  by_cases hy0 : y = 0
  · rw [hy0, hfd0.fderiv, norm_zero]; exact hε
  · by_cases hex : ∃ n : ℕ, ‖y - z_l n‖ ≤ y_h n
    · obtain ⟨n, hn⟩ := hex
      have hev' : z_p P =ᶠ[𝓝 y] fun z => z_b z + x_1 P n z := by
        have hpos : 0 < ‖y‖ / 10 := by have := norm_pos_iff.mpr hy0; positivity
        filter_upwards [Metric.ball_mem_nhds y hpos] with z hz
        unfold z_p
        congr 1
        refine tsum_eq_single n fun m hm => z_w P ?_
        by_contra hlt
        exact hm (x_4 hy0 hz (Metric.mem_ball_self hpos) (le_of_not_ge hlt) hn)
      rw [hev'.fderiv_eq]
      have hfd_rad := (x_c.differentiable one_ne_zero y).hasFDerivAt
      have hfd_scale := j_d n y
      have hfd_b := ((q_4.differentiable one_ne_zero (z_4 n y)).hasFDerivAt).comp y hfd_scale
      have hfd_V := ((P.hV_c1.differentiable one_ne_zero (z_4 n y)).hasFDerivAt).comp y hfd_scale
      have hfd_g := (hfd_V.const_smul (y_d n)).sub hfd_rad
      have hfd_plug := hfd_b.smul hfd_g
      have hfd_tot := hfd_rad.add hfd_plug
      have hfun : (fun z => z_b z + x_1 P n z) =
          z_b + w_r ∘ z_4 n • (y_d n • P.V ∘ z_4 n - z_b) := rfl
      rw [hfun, hfd_tot.fderiv]
      dsimp only [Function.comp_def, Pi.sub_apply, Pi.smul_apply]
      have hm := z_k hn
      have hu_le : ‖z_4 n y‖ ≤ 2 := by
        unfold z_4
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (z_e n).le), inv_mul_eq_div,
          div_le_iff₀ (z_e n)]
        rw [v_m] at hn; linarith
      have hH_le : z_6 n ≤ ‖y‖ := by rw [v_m] at hm; linarith [hm.2.2.1, z_e n]
      have hy_le_H : ‖y‖ ≤ 32 * z_6 n := by rw [v_m] at hm; linarith [hm.2.2.2.1, z_e n]
      have hnorm_scale : ‖(z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space‖ ≤ (z_6 n)⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (z_e n).le)]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (z_e n).le) ContinuousLinearMap.norm_id_le
      have hnorm_Db : ‖(fderiv ℝ w_r (z_4 n y)).comp ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)‖ ≤
          B1' * (z_6 n)⁻¹ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hB1' _ hu_le) hnorm_scale (norm_nonneg _) hB1_nn)
      have hnorm_DV : ‖(fderiv ℝ P.V (z_4 n y)).comp ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)‖ ≤
          M1' * (z_6 n)⁻¹ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hM1' _ hu_le) hnorm_scale (norm_nonneg _) hM1_nn)
      have hnorm_Dg : ‖y_d n • ((fderiv ℝ P.V (z_4 n y)).comp ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)) -
          fderiv ℝ z_b y‖ ≤ M1' * ‖y‖ ^ 2 + ‖fderiv ℝ z_b y‖ := by
        calc ‖y_d n • ((fderiv ℝ P.V (z_4 n y)).comp ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)) -
              fderiv ℝ z_b y‖
          _ ≤ ‖y_d n • ((fderiv ℝ P.V (z_4 n y)).comp ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space))‖ +
              ‖fderiv ℝ z_b y‖ := norm_sub_le _ _
          _ = y_d n * ‖(fderiv ℝ P.V (z_4 n y)).comp ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)‖ +
              ‖fderiv ℝ z_b y‖ := by rw [norm_smul, Real.norm_of_nonneg (u_a n).le]
          _ ≤ y_d n * (M1' * (z_6 n)⁻¹) + ‖fderiv ℝ z_b y‖ := by
            exact add_le_add_left (mul_le_mul_of_nonneg_left hnorm_DV (u_a n).le) _
          _ = M1' * (z_6 n) ^ 2 + ‖fderiv ℝ z_b y‖ := by
            unfold y_d
            have hne : z_6 n ≠ 0 := (z_e n).ne'
            field_simp
          _ ≤ M1' * ‖y‖ ^ 2 + ‖fderiv ℝ z_b y‖ := by
            have hsq : (z_6 n) ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [z_e n]
            nlinarith
      have hnorm_g : ‖y_d n • P.V (z_4 n y) - z_b y‖ ≤
          M0' * (z_6 n) ^ 3 + ‖y‖ ^ 5 := by
        calc ‖y_d n • P.V (z_4 n y) - z_b y‖
          _ ≤ ‖y_d n • P.V (z_4 n y)‖ + ‖z_b y‖ := norm_sub_le _ _
          _ = (z_6 n) ^ 3 * ‖P.V (z_4 n y)‖ + ‖y‖ ^ 5 := by
            rw [norm_smul, Real.norm_of_nonneg (u_a n).le,
              y_t (by linarith), norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_nonneg (by positivity)]
            unfold y_d; ring
          _ ≤ M0' * (z_6 n) ^ 3 + ‖y‖ ^ 5 := by
            have := hM0' _ hu_le
            nlinarith [pow_nonneg (z_e n).le 3]
      have hnorm_smulR : ‖((fderiv ℝ w_r (z_4 n y)).comp
          ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)).smulRight
          (y_d n • P.V (z_4 n y) - z_b y)‖ ≤
          B1' * M0' * ‖y‖ ^ 2 + 32 * B1' * ‖y‖ ^ 2 := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        calc ‖(fderiv ℝ w_r (z_4 n y)).comp ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)‖ *
              ‖y_d n • P.V (z_4 n y) - z_b y‖
          _ ≤ (B1' * (z_6 n)⁻¹) * (M0' * (z_6 n) ^ 3 + ‖y‖ ^ 5) :=
            mul_le_mul hnorm_Db hnorm_g (norm_nonneg _) (mul_nonneg hB1_nn (inv_nonneg.mpr (z_e n).le))
          _ = B1' * M0' * (z_6 n) ^ 2 + B1' * ((z_6 n)⁻¹ * ‖y‖) * ‖y‖ ^ 4 := by
            have hne : z_6 n ≠ 0 := (z_e n).ne'
            field_simp
          _ ≤ B1' * M0' * ‖y‖ ^ 2 + B1' * 32 * ‖y‖ ^ 2 := by
            have h1 : (z_6 n) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (z_e n).le hH_le 2
            have h2 : (z_6 n)⁻¹ * ‖y‖ ≤ 32 := by
              rw [inv_mul_eq_div, div_le_iff₀ (z_e n)]; linarith
            have h3 : ‖y‖ ^ 4 ≤ ‖y‖ ^ 2 := by
              have hsq1 : ‖y‖ ^ 2 ≤ 1 := by
                have : ‖y‖ ≤ 1 := by linarith
                exact (pow_le_pow_left₀ (norm_nonneg y) this 2).trans (by norm_num)
              calc ‖y‖ ^ 4 = ‖y‖ ^ 2 * ‖y‖ ^ 2 := by ring
                _ ≤ 1 * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
                _ = ‖y‖ ^ 2 := one_mul _
            have h4 : B1' * ((z_6 n)⁻¹ * ‖y‖) * ‖y‖ ^ 4 ≤ B1' * 32 * ‖y‖ ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2 hB1_nn) h3 (pow_nonneg (norm_nonneg y) 4)
                (mul_nonneg hB1_nn (by norm_num))
            have h5 : B1' * M0' * (z_6 n) ^ 2 ≤ B1' * M0' * ‖y‖ ^ 2 :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hB1_nn hM0_nn)
            exact add_le_add h5 h4
          _ = B1' * M0' * ‖y‖ ^ 2 + 32 * B1' * ‖y‖ ^ 2 := by ring
      have hnorm_tot : ‖fderiv ℝ z_b y +
          (w_r (z_4 n y) • (y_d n • ((fderiv ℝ P.V (z_4 n y)).comp
            ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)) - fderiv ℝ z_b y) +
          ((fderiv ℝ w_r (z_4 n y)).comp ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)).smulRight
            (y_d n • P.V (z_4 n y) - z_b y))‖ < ε := by
        have h1 := norm_add_le (fderiv ℝ z_b y)
          (w_r (z_4 n y) • (y_d n • ((fderiv ℝ P.V (z_4 n y)).comp
            ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)) - fderiv ℝ z_b y) +
          ((fderiv ℝ w_r (z_4 n y)).comp ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)).smulRight
            (y_d n • P.V (z_4 n y) - z_b y))
        have h2 := norm_add_le
          (w_r (z_4 n y) • (y_d n • ((fderiv ℝ P.V (z_4 n y)).comp
            ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)) - fderiv ℝ z_b y))
          (((fderiv ℝ w_r (z_4 n y)).comp ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)).smulRight
            (y_d n • P.V (z_4 n y) - z_b y))
        have h3 : ‖w_r (z_4 n y) • (y_d n • ((fderiv ℝ P.V (z_4 n y)).comp
            ((z_6 n)⁻¹ • ContinuousLinearMap.id ℝ Space)) - fderiv ℝ z_b y)‖ ≤
            M1' * ‖y‖ ^ 2 + ‖fderiv ℝ z_b y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (j_6 _)]
          calc w_r (z_4 n y) * _ ≤ 1 * (M1' * ‖y‖ ^ 2 + ‖fderiv ℝ z_b y‖) :=
            mul_le_mul (j_7 _) hnorm_Dg (norm_nonneg _) zero_le_one
            _ = M1' * ‖y‖ ^ 2 + ‖fderiv ℝ z_b y‖ := one_mul _
        have hK_lt : K * ‖y‖ ^ 2 < ε / 2 := by
          have hlt1 := mul_lt_mul_of_pos_left hy_sq hK
          have hEq : K * (ε / (2 * K)) = ε / 2 := by field_simp
          linarith
        have hsum_le : M1' * ‖y‖ ^ 2 + (B1' * M0' * ‖y‖ ^ 2 + 32 * B1' * ‖y‖ ^ 2) ≤ K * ‖y‖ ^ 2 := by
          have hcoeff : M1' + B1' * M0' + 32 * B1' ≤ K := by dsimp only [K]; linarith
          have hfac : M1' * ‖y‖ ^ 2 + (B1' * M0' * ‖y‖ ^ 2 + 32 * B1' * ‖y‖ ^ 2) =
              (M1' + B1' * M0' + 32 * B1') * ‖y‖ ^ 2 := by ring
          rw [hfac]
          exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        linarith
      exact hnorm_tot
    · push Not at hex
      have hev := x_a P hy0 hex
      rw [hev.fderiv_eq]; linarith
lemma q_o (P : y_n) : ContDiff ℝ 1 (z_p P) := by
  have hc_ne : ∀ x : Space, x ≠ 0 → ContDiffAt ℝ 1 (z_p P) x := by
    intro x hx
    rcases x_d P hx with ⟨n, hev⟩ | hev
    · exact (x_c.add (k_l P n)).contDiffAt.congr_of_eventuallyEq hev
    · exact x_c.contDiffAt.congr_of_eventuallyEq hev
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx]; exact (w_n P).differentiableAt
    · exact (hc_ne x hx).differentiableAt one_ne_zero
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · rw [hx]; exact v_6 P
    · exact (hc_ne x hx).continuousAt_fderiv one_ne_zero
lemma v_v (P : y_n) {x : Space}
    (hx0 : x ≠ 0) (hx_half : ‖x‖ ≤ 1 / 2) (hout : ∀ n : ℕ, ¬ w_m n x) :
    dot3 (z_p P x) x < 0 := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hrad_dot : dot3 (z_b x) x = -(‖x‖ ^ 6) := by
    rw [y_t (by linarith)]
    have hsq := x_w x
    unfold dot3 at hsq ⊢
    simp only [PiLp.smul_apply, smul_eq_mul]
    calc -(‖x‖ ^ 4) * x 0 * x 0 + -(‖x‖ ^ 4) * x 1 * x 1 + -(‖x‖ ^ 4) * x 2 * x 2
      _ = -(‖x‖ ^ 4) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) := by ring
      _ = -(‖x‖ ^ 4) * (‖x‖ ^ 2) := by rw [← hsq]
      _ = -(‖x‖ ^ 6) := by ring
  by_cases hex : ∃ n : ℕ, ‖x - z_l n‖ ≤ y_h n
  · obtain ⟨n, hn⟩ := hex
    rw [w_i P hn]
    have hm := z_k hn
    have hV : P.V (z_4 n x) = !₂[(0 : ℝ), 0, -1] := by
      refine P.hV_outside _ fun h58 => hout n ?_
      refine ⟨?_, ?_, ?_⟩
      · change |(z_6 n)⁻¹ * (x - z_l n) 0| < 3 / 4
        have : |z_4 n x 0| < 5 / 8 := h58.1
        simp only [z_4, PiLp.smul_apply, smul_eq_mul] at this; linarith
      · change |(z_6 n)⁻¹ * (x - z_l n) 1| < 3 / 4
        have : |z_4 n x 1| < 5 / 8 := h58.2.1
        simp only [z_4, PiLp.smul_apply, smul_eq_mul] at this; linarith
      · change |(z_6 n)⁻¹ * (x - z_l n) 2| < 3 / 4
        have : |z_4 n x 2| < 5 / 8 := h58.2.2
        simp only [z_4, PiLp.smul_apply, smul_eq_mul] at this; linarith
    have heq : z_b x + x_1 P n x =
        (1 - w_r (z_4 n x)) • z_b x +
        (w_r (z_4 n x) * y_d n) • !₂[(0 : ℝ), 0, -1] := by
      unfold x_1; rw [hV, smul_sub, mul_smul, sub_smul, one_smul]; abel
    rw [heq]
    have hdot_add : ∀ a b c : Space, dot3 (a + b) c = dot3 a c + dot3 b c := fun a b c => by
      unfold dot3; simp only [PiLp.add_apply]; ring
    have hdot_smul : ∀ (r : ℝ) (a c : Space), dot3 (r • a) c = r * dot3 a c := fun r a c => by
      unfold dot3; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdot_add, hdot_smul, hdot_smul, hrad_dot]
    have hdot_e : dot3 !₂[(0 : ℝ), 0, -1] x = -(x 2) := by
      unfold dot3; simp
    rw [hdot_e]
    have hb0 : 0 ≤ w_r (z_4 n x) := j_6 _
    have hb1 : w_r (z_4 n x) ≤ 1 := j_7 _
    have h1 : 0 < ‖x‖ ^ 6 := pow_pos hnorm_pos 6
    have h2 : 0 < y_d n * x 2 := mul_pos (u_a n) (by linarith [hm.2.2.2.2, u_9 n])
    rcases eq_or_lt_of_le hb0 with hb | hb
    · rw [← hb]; linarith
    · nlinarith
  · push Not at hex
    rw [y_2 P (fun n => (hex n).le), hrad_dot]
    linarith [pow_pos hnorm_pos 6]
lemma m_s (P : y_n) {x : Space} (hx0 : x ≠ 0) (hx_half : ‖x‖ ≤ 1 / 2) :
    z_p P x ≠ 0 := by
  by_cases hex : ∃ n : ℕ, w_m n x
  · obtain ⟨n, hn⟩ := hex
    rw [y_0 P hn.1.le hn.2.1.le hn.2.2.le]
    exact smul_ne_zero (u_a n).ne' (P.hV_ne_zero _)
  · push Not at hex
    intro h0
    have hlt := v_v P hx0 hx_half hex
    rw [h0] at hlt
    have : dot3 (0 : Space) x = 0 := by unfold dot3; simp
    linarith
lemma k_o (P : y_n) : ∃ K : ℝ≥0, LipschitzWith K (z_p P) := by
  have hX := q_o P
  have hDf_c : Continuous (fderiv ℝ (z_p P)) := hX.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space) 3).exists_bound_of_continuousOn hDf_c.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  refine lipschitzWith_of_nnnorm_fderiv_le (hX.differentiable one_ne_zero) fun x => ?_
  by_cases hx : ‖x‖ ≤ 3
  · exact_mod_cast (hC x (by simpa [mem_closedBall, dist_zero_right] using hx)).trans (le_max_left _ _)
  · have hev : z_p P =ᶠ[𝓝 x] fun _ => (0 : Space) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show (2 : ℝ) < ‖x‖ by linarith)] with y hy
      exact x_g P hy.le
    rw [hev.fderiv_eq, (hasFDerivAt_const (0 : Space) x).fderiv, nnnorm_zero]
    exact bot_le
lemma j_x (P : y_n) (φ : Flow)
    (hφ_c1 : ContDiff ℝ 1 (fun z : ℝ × Space => φ z.1 z.2))
    (hφ0 : ∀ x, φ 0 x = x)
    (hφ_grp : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hφd : ∀ t x, HasDerivAt (fun s => φ s x) (z_p P (φ t x)) t)
    (hstat0 : Stationary φ 0)
    (hpos_inv0 : ∀ x ∈ ball (0 : Space) (1 / 2), ∀ t : ℝ, 0 ≤ t → φ t x ∈ ball (0 : Space) (1 / 2))
    {x : Space} (hx : x ∈ ball (0 : Space) (1 / 2)) :
    ¬ OnNonstationaryPeriodicOrbit φ x := by
  rintro ⟨hnotstat, T, hT, hper⟩
  have hx0 : x ≠ 0 := fun h => hnotstat (h ▸ hstat0)
  have hφ_per : ∀ t, φ (t + T) x = φ t x := fun t => by rw [hφ_grp, hper]
  have hφ_per_int : ∀ (k : ℤ) (t : ℝ), φ (t + k * T) x = φ t x := fun k t => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [show t + ((k : ℝ) + 1) * T = (t + k * T) + T by ring, hφ_per, ih]
    | pred k ih =>
      push_cast at ih ⊢
      have h := hφ_per (t + (-(k : ℝ) - 1) * T)
      rw [show t + (-(k : ℝ) - 1) * T + T = t + -(k : ℝ) * T by ring] at h
      rw [← h, ih]
  have hφ_ne0 : ∀ t, φ t x ≠ 0 := fun t h => hx0 (by
    have := hφ_grp (-t) t x
    rw [neg_add_cancel, hφ0, h, hstat0] at this; exact this)
  have hφ_ball : ∀ t, φ t x ∈ ball (0 : Space) (1 / 2) := fun t => by
    let k : ℤ := ⌈-t / T⌉
    have hnn : 0 ≤ t + k * T := by
      have hk : -t / T ≤ (k : ℝ) := Int.le_ceil (-t / T)
      have := (div_le_iff₀ hT).mp hk
      linarith
    rw [← hφ_per_int k t]
    exact hpos_inv0 x hx (t + k * T) hnn
  have hφ_cont : Continuous (fun t => φ t x) :=
    hφ_c1.continuous.comp (continuous_id.prodMk continuous_const)
  let U : ℕ → Set ℝ := fun n => {t : ℝ | w_m n (φ t x)}
  have hU_open : ∀ n, IsOpen (U n) := fun n => (zak n).preimage hφ_cont
  have hU_disj : ∀ m n, m ≠ n → Disjoint (U m) (U n) := fun m n hmn =>
    Set.disjoint_left.mpr fun t hm hn =>
      u_d hmn (z_x hm).le (z_x hn).le
  let S : Set ℝ := {t ∈ Icc 0 T | ∀ n : ℕ, ¬ w_m n (φ t x)}
  by_cases hS : S.Nonempty
  ·
    have hS_closed : IsClosed S := by
      have hS_eq : S = Icc 0 T ∩ ⋂ n : ℕ, (U n)ᶜ := by ext t; simp [S, U]
      rw [hS_eq]
      exact isClosed_Icc.inter (isClosed_iInter fun n => (hU_open n).isClosed_compl)
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ ht => ht.1)
    have hnsq_cont : Continuous (fun t => ‖φ t x‖ ^ 2) :=
      (continuous_norm.comp hφ_cont).pow 2
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS_compact.exists_isMaxOn hS hnsq_cont.continuousOn
    have hmax_all : ∀ t : ℝ, (∀ n, ¬ w_m n (φ t x)) → ‖φ t x‖ ^ 2 ≤ ‖φ t₀ x‖ ^ 2 := fun t ht => by
      let k : ℤ := ⌊t / T⌋
      let t' : ℝ := t - k * T
      have ht'_eq : φ t' x = φ t x := by
        have := hφ_per_int (-k) t
        simpa [t', sub_eq_add_neg] using this
      have ht'_Icc : t' ∈ Icc 0 T := by
        have h1 : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
        have h2 : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
        have h1' := (le_div_iff₀ hT).mp h1
        have h2' := (div_lt_iff₀ hT).mp h2
        exact ⟨by dsimp only [t']; linarith, by dsimp only [t']; linarith⟩
      have ht'_S : t' ∈ S := ⟨ht'_Icc, fun n => by rw [ht'_eq]; exact ht n⟩
      rw [← ht'_eq]
      exact ht₀_max ht'_S
    have hdot_neg : dot3 (z_p P (φ t₀ x)) (φ t₀ x) < 0 :=
      v_v P (hφ_ne0 t₀)
        ((by simpa [mem_ball, dist_zero_right] using hφ_ball t₀ : ‖φ t₀ x‖ < 1 / 2).le) ht₀_mem.2
    have hderiv := w_z (hφd t₀ x)
    have hslope := hderiv.tendsto_slope_zero_left
    have hev := hslope.eventually (gt_mem_nhds (show 2 * dot3 (z_p P (φ t₀ x)) (φ t₀ x) < 0 by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := hev
    have hgt_left : ∀ t ∈ Ioo (t₀ - δ) t₀, ‖φ t₀ x‖ ^ 2 < ‖φ t x‖ ^ 2 := fun t ht => by
      have hh_neg : t - t₀ < 0 := by linarith [ht.2]
      have hh_dist : dist (t - t₀) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hh_neg]; linarith [ht.1]
      have hq : (‖φ (t₀ + (t - t₀)) x‖ ^ 2 - ‖φ t₀ x‖ ^ 2) / (t - t₀) < 0 := by
        simpa [smul_eq_mul, inv_mul_eq_div] using hδ_spec hh_dist hh_neg
      have hnum := (div_neg_iff.mp hq).resolve_right (fun hc => by linarith)
      have heq : t₀ + (t - t₀) = t := by ring
      rw [heq] at hnum; linarith [hnum.1]
    have hin_left : ∀ t ∈ Ioo (t₀ - δ) t₀, ∃ n : ℕ, t ∈ U n := fun t ht => by
      by_contra hall
      push Not at hall
      linarith [hgt_left t ht, hmax_all t hall]
    obtain ⟨n, hn_mid⟩ := hin_left (t₀ - δ / 2) ⟨by linarith, by linarith⟩
    have hIoo_sub : Ioo (t₀ - δ) t₀ ⊆ U n := by
      let V : Set ℝ := ⋃ m ≠ n, U m
      have hV_open : IsOpen V := isOpen_biUnion fun m _ => hU_open m
      have hcov : Ioo (t₀ - δ) t₀ ⊆ U n ∪ V := fun t ht => by
        obtain ⟨m, hm⟩ := hin_left t ht
        by_cases hmn : m = n
        · left; rwa [← hmn]
        · right; exact mem_biUnion hmn hm
      have hdisj : Disjoint (U n) V := by
        refine Set.disjoint_left.mpr fun t h1 h2 => ?_
        simp only [V, mem_iUnion] at h2
        obtain ⟨m, hmn, hm⟩ := h2
        exact (hU_disj m n hmn).le_bot ⟨hm, h1⟩
      have hconn := isPreconnected_Ioo (a := t₀ - δ) (b := t₀)
      exact hconn.subset_left_of_subset_union (hU_open n) hV_open hdisj hcov
        ⟨t₀ - δ / 2, ⟨by linarith, by linarith⟩, hn_mid⟩
    let E : Set ℝ := {t : ℝ | t < t₀ ∧ ¬ w_m n (φ t x)}
    have hE_ne : E.Nonempty := ⟨t₀ - T, by linarith, by
      have h1 : φ (t₀ - T) x = φ t₀ x := by
        have := hφ_per_int (-1) t₀
        simpa [sub_eq_add_neg] using this
      rw [h1]; exact ht₀_mem.2 n⟩
    have hE_bdd : BddAbove E := ⟨t₀, fun t ht => ht.1.le⟩
    let t₁ : ℝ := sSup E
    have ht₁_le : t₁ ≤ t₀ - δ := by
      refine csSup_le hE_ne fun t ht => ?_
      by_contra hgt
      exact ht.2 (hIoo_sub ⟨not_le.mp hgt, ht.1⟩)
    have ht₁_lt : t₁ < t₀ := by linarith
    have ht₁_not : ¬ w_m n (φ t₁ x) := by
      have hcl : IsClosed {t : ℝ | ¬ w_m n (φ t x)} := (hU_open n).isClosed_compl
      have hmem : t₁ ∈ closure E := csSup_mem_closure hE_ne hE_bdd
      exact (hcl.closure_subset_iff.mpr fun t ht => ht.2) hmem
    have hIoo_in : ∀ t ∈ Ioo t₁ t₀, w_m n (φ t x) := fun t ht => by
      by_contra hnot
      have : t ∈ E := ⟨ht.2, hnot⟩
      linarith [le_csSup hE_bdd this, ht.1]
    let u : ℝ → Space := fun t => z_4 n (φ t x)
    have hu_cont : Continuous u := (v_d n).continuous.comp hφ_cont
    have hu_Ioo : ∀ t ∈ Ioo t₁ t₀, |u t 0| < 3 / 4 ∧ |u t 1| < 3 / 4 ∧ |u t 2| < 3 / 4 := fun t ht => by
      have h := hIoo_in t ht
      simpa [u, z_4, w_m, PiLp.smul_apply, smul_eq_mul] using h
    have hu_Icc : ∀ t ∈ Icc t₁ t₀, |u t 0| ≤ 3 / 4 ∧ |u t 1| ≤ 3 / 4 ∧ |u t 2| ≤ 3 / 4 := fun t ht => by
      by_cases h1 : t = t₁
      · rw [h1]
        have hlim : ∀ i : Fin 3, Tendsto (fun k : ℕ => |u (t₁ + (t₀ - t₁) / ((k : ℝ) + 2)) i|) atTop (𝓝 |u t₁ i|) := fun i =>
          ((continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp hu_cont)).tendsto t₁).comp (by
            have hd : Tendsto (fun k : ℕ => (t₀ - t₁) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.add hd)
        have hmem : ∀ k : ℕ, t₁ + (t₀ - t₁) / ((k : ℝ) + 2) ∈ Ioo t₁ t₀ := fun k => by
          have hd : 0 < (t₀ - t₁) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
          have hd2 : (t₀ - t₁) / ((k : ℝ) + 2) < t₀ - t₁ := by
            rw [div_lt_iff₀ (by positivity)]
            have : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            nlinarith
          exact ⟨by linarith, by linarith⟩
        exact ⟨le_of_tendsto' (hlim 0) fun k => (hu_Ioo _ (hmem k)).1.le,
          le_of_tendsto' (hlim 1) fun k => (hu_Ioo _ (hmem k)).2.1.le,
          le_of_tendsto' (hlim 2) fun k => (hu_Ioo _ (hmem k)).2.2.le⟩
      · by_cases h2 : t = t₀
        · rw [h2]
          have hlim : ∀ i : Fin 3, Tendsto (fun k : ℕ => |u (t₀ - (t₀ - t₁) / ((k : ℝ) + 2)) i|) atTop (𝓝 |u t₀ i|) := fun i =>
            ((continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp hu_cont)).tendsto t₀).comp (by
              have hd : Tendsto (fun k : ℕ => (t₀ - t₁) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.sub hd)
          have hmem : ∀ k : ℕ, t₀ - (t₀ - t₁) / ((k : ℝ) + 2) ∈ Ioo t₁ t₀ := fun k => by
            have hd : 0 < (t₀ - t₁) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
            have hd2 : (t₀ - t₁) / ((k : ℝ) + 2) < t₀ - t₁ := by
              rw [div_lt_iff₀ (by positivity)]
              have : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              nlinarith
            exact ⟨by linarith, by linarith⟩
          exact ⟨le_of_tendsto' (hlim 0) fun k => (hu_Ioo _ (hmem k)).1.le,
            le_of_tendsto' (hlim 1) fun k => (hu_Ioo _ (hmem k)).2.1.le,
            le_of_tendsto' (hlim 2) fun k => (hu_Ioo _ (hmem k)).2.2.le⟩
        · have h := hu_Ioo t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩
          exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    let c : ℝ := (z_6 n) ^ 2
    have hc_pos : 0 < c := sq_pos_of_pos (z_e n)
    have hu_deriv : ∀ t ∈ Icc t₁ t₀, HasDerivAt u (c • P.V (u t)) t := fun t ht => by
      have hX : z_p P (φ t x) = y_d n • P.V (u t) := by
        have hc := hu_Icc t ht
        exact y_0 P
          (by simpa [u, z_4, PiLp.smul_apply, smul_eq_mul] using hc.1)
          (by simpa [u, z_4, PiLp.smul_apply, smul_eq_mul] using hc.2.1)
          (by simpa [u, z_4, PiLp.smul_apply, smul_eq_mul] using hc.2.2)
      have h1 : HasDerivAt u ((z_6 n)⁻¹ • z_p P (φ t x)) t :=
        ((hφd t x).sub_const (z_l n)).const_smul (z_6 n)⁻¹
      rw [hX, smul_smul] at h1
      have hcoeff : (z_6 n)⁻¹ * y_d n = c := by
        unfold y_d c; have hne : z_6 n ≠ 0 := (z_e n).ne'; field_simp
      rwa [hcoeff] at h1
    have hu_t1_z : u t₁ 2 = 3 / 4 := by
      have hbd := hu_Icc t₁ ⟨le_rfl, ht₁_lt.le⟩
      have hnot_open : ¬ (|u t₁ 0| < 3 / 4 ∧ |u t₁ 1| < 3 / 4 ∧ |u t₁ 2| < 3 / 4) := fun h =>
        ht₁_not (by simpa [u, z_4, w_m, PiLp.smul_apply, smul_eq_mul] using h)
      have hnot58 : ¬ (|u t₁ 0| < 5 / 8 ∧ |u t₁ 1| < 5 / 8 ∧ |u t₁ 2| < 5 / 8) := fun h =>
        hnot_open ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
      have hex_i : ∃ i : Fin 3, 5 / 8 < |u t₁ i| := by
        by_contra hall; push Not at hall
        exact hnot_open ⟨by linarith [hall 0], by linarith [hall 1], by linarith [hall 2]⟩
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hopen : IsOpen {t : ℝ | 5 / 8 < |u t i₀|} :=
        isOpen_lt continuous_const (continuous_abs.comp ((EuclideanSpace.proj i₀).continuous.comp hu_cont))
      obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := Metric.isOpen_iff.mp hopen t₁ hi₀
      let η : ℝ := min (η₀ / 2) ((t₀ - t₁) / 2)
      have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
      have hη_Icc : Icc t₁ (t₁ + η) ⊆ Icc t₁ t₀ :=
        Icc_subset_Icc_right (by linarith [min_le_right (η₀ / 2) ((t₀ - t₁) / 2)])
      have hV_const : ∀ t ∈ Icc t₁ (t₁ + η), P.V (u t) = !₂[(0 : ℝ), 0, -1] := fun t ht => by
        refine P.hV_outside (u t) fun h58 => ?_
        have hmem : t ∈ ball t₁ η₀ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.2, min_le_left (η₀ / 2) ((t₀ - t₁) / 2)]
        have hgt : 5 / 8 < |u t i₀| := hη₀_sub hmem
        fin_cases i₀
        · change 5 / 8 < |u t 0| at hgt; linarith [h58.1]
        · change 5 / 8 < |u t 1| at hgt; linarith [h58.2.1]
        · change 5 / 8 < |u t 2| at hgt; linarith [h58.2.2]
      have hcoord_deriv : ∀ j : Fin 3, ∀ t ∈ Icc t₁ (t₁ + η),
          HasDerivAt (fun s => u s j) (c * (!₂[(0 : ℝ), 0, -1] j)) t := fun j t ht => by
        have hd := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t (hu_deriv t (hη_Icc ht))
        rw [hV_const t ht] at hd
        have hval : (EuclideanSpace.proj (𝕜 := ℝ) j) (c • !₂[(0 : ℝ), 0, -1]) =
            c * (!₂[(0 : ℝ), 0, -1] j) := by simp
        rwa [hval] at hd
      have hmvt : ∀ j : Fin 3, u (t₁ + η) j - u t₁ j = η * (c * (!₂[(0 : ℝ), 0, -1] j)) := fun j => by
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun s => u s j) (show t₁ < t₁ + η by linarith)
          (fun t ht => (hcoord_deriv j t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hcoord_deriv j t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        have hdξ := (hcoord_deriv j ξ (Ioo_subset_Icc_self hξ)).deriv
        rw [hdξ, add_sub_cancel_left] at hslope
        have := (eq_div_iff hη_pos.ne').mp hslope
        linarith
      have h0_eq : u t₁ 0 = u (t₁ + η) 0 := by
        have := hmvt 0; simp at this; linarith
      have h1_eq : u t₁ 1 = u (t₁ + η) 1 := by
        have := hmvt 1; simp at this; linarith
      have h2_gt : u (t₁ + η) 2 < u t₁ 2 := by
        have := hmvt 2; simp at this; nlinarith
      have ht1η_Ioo : t₁ + η ∈ Ioo t₁ t₀ :=
        ⟨by linarith, by linarith [min_le_right (η₀ / 2) ((t₀ - t₁) / 2)]⟩
      have h0_lt : |u t₁ 0| < 3 / 4 := by rw [h0_eq]; exact (hu_Ioo _ ht1η_Ioo).1
      have h1_lt : |u t₁ 1| < 3 / 4 := by rw [h1_eq]; exact (hu_Ioo _ ht1η_Ioo).2.1
      have h2_abs : |u t₁ 2| = 3 / 4 := by
        apply le_antisymm hbd.2.2
        by_contra hlt; exact hnot_open ⟨h0_lt, h1_lt, not_le.mp hlt⟩
      have h2_gt_neg : -(3 / 4) < u t₁ 2 := by
        have h := (abs_lt.mp (hu_Ioo _ ht1η_Ioo).2.2).1
        linarith
      rcases eq_or_eq_neg_of_abs_eq h2_abs with hpos | hneg
      · exact hpos
      · linarith
    let γ : ℝ → Space := fun s => u (s / c)
    let s₁ : ℝ := t₁ * c
    let s₂ : ℝ := t₀ * c
    have hs_lt : s₁ < s₂ := mul_lt_mul_of_pos_right ht₁_lt hc_pos
    have hγ_deriv : ∀ s ∈ Icc s₁ s₂, HasDerivAt γ (P.V (γ s)) s := fun s hs => by
      have ht : s / c ∈ Icc t₁ t₀ :=
        ⟨(le_div_iff₀ hc_pos).mpr hs.1, (div_le_iff₀ hc_pos).mpr hs.2⟩
      have hlin : HasDerivAt (fun r : ℝ => r / c) (1 / c) s := by
        simpa using (hasDerivAt_id s).div_const c
      have hcomp := (hu_deriv (s / c) ht).scomp s hlin
      have hsmul : (1 / c) • (c • P.V (u (s / c))) = P.V (γ s) := by
        rw [smul_smul, one_div_mul_cancel hc_pos.ne', one_smul]
      rw [hsmul] at hcomp
      exact hcomp
    have hγ_Ioo : ∀ s ∈ Ioo s₁ s₂, |γ s 0| < 3 / 4 ∧ |γ s 1| < 3 / 4 ∧ |γ s 2| < 3 / 4 := fun s hs =>
      hu_Ioo (s / c) ⟨(lt_div_iff₀ hc_pos).mpr hs.1, (div_lt_iff₀ hc_pos).mpr hs.2⟩
    have hγ_s1 : γ s₁ = u t₁ := by simp [γ, s₁, mul_div_cancel_right₀ _ hc_pos.ne']
    have hγ_s2 : γ s₂ = u t₀ := by simp [γ, s₂, mul_div_cancel_right₀ _ hc_pos.ne']
    have hmirror := P.hV_mirror γ s₁ s₂ hs_lt hγ_deriv hγ_Ioo (by rw [hγ_s1]; exact hu_t1_z)
      (by rw [hγ_s2]; intro h; exact ht₀_mem.2 n (by simpa [u, z_4, w_m, PiLp.smul_apply, smul_eq_mul] using h))
    rw [hγ_s1, hγ_s2] at hmirror
    have hφ_rec : ∀ t (j : Fin 3), φ t x j = z_l n j + z_6 n * u t j := fun t j => by
      simp only [u, z_4, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hne : z_6 n ≠ 0 := (z_e n).ne'
      field_simp; ring
    have h0_eq : φ t₀ x 0 = φ t₁ x 0 := by rw [hφ_rec t₀ 0, hφ_rec t₁ 0, hmirror.1]
    have h1_eq : φ t₀ x 1 = φ t₁ x 1 := by rw [hφ_rec t₀ 1, hφ_rec t₁ 1, hmirror.2.1]
    have h2_t1 : φ t₁ x 2 = q_7 n + (3 / 4) * z_6 n := by
      rw [hφ_rec t₁ 2, hu_t1_z]; simp [z_l]; ring
    have h2_t0 : φ t₀ x 2 = q_7 n - (3 / 4) * z_6 n := by
      rw [hφ_rec t₀ 2, hmirror.2.2]; simp [z_l]; ring
    have hnorm_lt : ‖φ t₀ x‖ ^ 2 < ‖φ t₁ x‖ ^ 2 := by
      rw [x_w, x_w]
      unfold dot3
      rw [h0_eq, h1_eq, h2_t0, h2_t1]
      have h1 : 0 < q_7 n := zac n
      have h2 : 0 < z_6 n := z_e n
      nlinarith
    have ht₁_outside : ∀ m : ℕ, ¬ w_m m (φ t₁ x) := fun m hm => by
      by_cases hmn : m = n
      · rw [hmn] at hm; exact ht₁_not hm
      · have hbd := hu_Icc t₁ ⟨le_rfl, ht₁_lt.le⟩
        have hd1 := y_i
          (by simpa [u, z_4, PiLp.smul_apply, smul_eq_mul] using hbd.1)
          (by simpa [u, z_4, PiLp.smul_apply, smul_eq_mul] using hbd.2.1)
          (by simpa [u, z_4, PiLp.smul_apply, smul_eq_mul] using hbd.2.2)
        exact u_d hmn (z_x hm).le hd1.le
    linarith [hmax_all t₁ ht₁_outside]
  ·
    have hcov : ∀ t ∈ Icc 0 T, ∃ n : ℕ, t ∈ U n := fun t ht => by
      by_contra hall; push Not at hall
      exact hS ⟨t, ht, hall⟩
    obtain ⟨n, hn0⟩ := hcov 0 ⟨le_rfl, hT.le⟩
    have hIcc_sub : Icc 0 T ⊆ U n := by
      let V : Set ℝ := ⋃ m ≠ n, U m
      have hV_open : IsOpen V := isOpen_biUnion fun m _ => hU_open m
      have hcov' : Icc 0 T ⊆ U n ∪ V := fun t ht => by
        obtain ⟨m, hm⟩ := hcov t ht
        by_cases hmn : m = n
        · left; rwa [← hmn]
        · right; exact mem_biUnion hmn hm
      have hdisj : Disjoint (U n) V := by
        refine Set.disjoint_left.mpr fun t h1 h2 => ?_
        simp only [V, mem_iUnion] at h2
        obtain ⟨m, hmn, hm⟩ := h2
        exact (hU_disj m n hmn).le_bot ⟨hm, h1⟩
      have hconn := isPreconnected_Icc (a := (0 : ℝ)) (b := T)
      exact hconn.subset_left_of_subset_union (hU_open n) hV_open hdisj hcov'
        ⟨0, ⟨le_rfl, hT.le⟩, hn0⟩
    have hall_in : ∀ t : ℝ, w_m n (φ t x) := fun t => by
      let k : ℤ := ⌊t / T⌋
      let t' : ℝ := t - k * T
      have ht'_eq : φ t' x = φ t x := by
        have heq : t + ((-k : ℤ) : ℝ) * T = t' := by dsimp only [t']; push_cast; ring
        rw [← heq]
        exact hφ_per_int (-k) t
      have ht'_Icc : t' ∈ Icc 0 T := by
        have h1 := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
        have h2 := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
        exact ⟨by dsimp only [t']; linarith, by dsimp only [t']; linarith⟩
      have hmem : t' ∈ U n := hIcc_sub ht'_Icc
      change w_m n (φ t' x) at hmem
      rwa [ht'_eq] at hmem
    let c : ℝ := (z_6 n) ^ 2
    have hc_pos : 0 < c := sq_pos_of_pos (z_e n)
    let γ : ℝ → Space := fun s => z_4 n (φ (s / c) x)
    have hγ_deriv : ∀ s, HasDerivAt γ (P.V (γ s)) s := by
      intro s
      have hcube := hall_in (s / c)
      have hX : z_p P (φ (s / c) x) = y_d n • P.V (γ s) :=
        y_0 P hcube.1.le hcube.2.1.le hcube.2.2.le
      have h1 : HasDerivAt (fun t => (z_6 n)⁻¹ • (φ t x - z_l n))
          ((z_6 n)⁻¹ • z_p P (φ (s / c) x)) (s / c) :=
        ((hφd (s / c) x).sub_const (z_l n)).const_smul (z_6 n)⁻¹
      have hlin : HasDerivAt (fun r : ℝ => r / c) (1 / c) s := by
        have := (hasDerivAt_id s).div_const c
        exact this
      have hcomp := h1.scomp s hlin
      have hval : (1 / c) • ((z_6 n)⁻¹ • z_p P (φ (s / c) x)) = P.V (γ s) := by
        rw [hX, smul_smul, smul_smul]
        have hcoeff : 1 / c * (z_6 n)⁻¹ * y_d n = 1 := by
          unfold y_d c; have hne : z_6 n ≠ 0 := (z_e n).ne'; field_simp
        rw [hcoeff, one_smul]
      rw [hval] at hcomp
      exact hcomp
    have hγ_per : γ (T * c) = γ 0 := by
      simp only [γ, zero_div, mul_div_cancel_right₀ _ hc_pos.ne', hper, hφ0]
    exact P.hV_no_periodic γ (T * c) (mul_pos hT hc_pos) hγ_deriv hγ_per
theorem main_from_plug (P : y_n)
    (hflow : ∀ (X : Space → Space), ContDiff ℝ 1 X →
      (∃ R > 0, ∀ x, R ≤ ‖x‖ → X x = 0) →
      ∃ φ : ℝ → Space → Space,
        ContDiff ℝ 1 (fun z : ℝ × Space => φ z.1 z.2) ∧
        (∀ x, φ 0 x = x) ∧
        (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
        (∀ t x, HasDerivAt (fun s => φ s x) (X (φ t x)) t)) :
    ∃ (φ : Flow) (p : Space),
      IsC1Flow φ ∧ Stationary φ p ∧
      (∃ r > 0, ∀ x ∈ ball p r, Stationary φ x → x = p) ∧
      LyapunovStable φ p ∧ ¬ LocallyAttracting φ p ∧
      (∃ r > 0, ∀ x ∈ ball p r, ¬ OnNonstationaryPeriodicOrbit φ x) := by
  obtain ⟨φ, hφ_c1, hφ0, hφ_grp, hφd⟩ := hflow (z_p P) (q_o P)
    ⟨2, by norm_num, fun x hx => x_g P hx⟩
  obtain ⟨Klip, hKlip⟩ := k_o P
  have huniq : ∀ (γ : ℝ → Space) (x : Space), γ 0 = x →
      (∀ t, HasDerivAt γ (z_p P (γ t)) t) → ∀ t, γ t = φ t x := fun γ x h0 hd t => by
    have heq := ODE_solution_unique_univ (v := fun _ => z_p P) (s := fun _ => univ)
      (K := Klip) (t₀ := 0) (fun _ => hKlip.lipschitzOnWith)
      (fun s => ⟨hd s, trivial⟩) (fun s => ⟨hφd s x, trivial⟩) (by rw [h0, hφ0])
    exact congrFun heq t
  have hstat0 : Stationary φ 0 := fun t => by
    have h0 := huniq (fun _ => 0) 0 rfl (fun s => by rw [k_z]; exact hasDerivAt_const s 0) t
    exact h0.symm
  have hpos_inv : ∀ (N : ℕ) (x : Space), x ∈ ball (0 : Space) (1 / (2 : ℝ) ^ (N + 1)) →
      ∀ t : ℝ, 0 ≤ t → φ t x ∈ ball (0 : Space) (1 / (2 : ℝ) ^ (N + 1)) := by
    intro N x hx t ht
    set R : ℝ := 1 / (2 : ℝ) ^ (N + 1)
    have hR_pos : 0 < R := by positivity
    have hR_half : R ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact le_self_pow₀ (by norm_num) (by omega)
    by_contra hnot
    simp only [mem_ball, dist_zero_right, not_lt] at hnot
    let A : Set ℝ := {s : ℝ | 0 ≤ s ∧ R ≤ ‖φ s x‖}
    have hA_ne : A.Nonempty := ⟨t, ht, hnot⟩
    have hA_bdd : BddBelow A := ⟨0, fun s hs => hs.1⟩
    have hA_closed : IsClosed A :=
      isClosed_Ici.inter (isClosed_le continuous_const
        (continuous_norm.comp (hφ_c1.continuous.comp (continuous_id.prodMk continuous_const))))
    let tstar : ℝ := sInf A
    have htstar_mem : tstar ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
    have htstar_pos : 0 < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1 with h0 | hpos
      · exfalso
        have h1 : R ≤ ‖φ 0 x‖ := by rw [h0]; exact htstar_mem.2
        rw [hφ0] at h1
        have h2 : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hx
        linarith
      · exact hpos
    have hlt_before : ∀ s ∈ Ico 0 tstar, ‖φ s x‖ < R := fun s hs => by
      by_contra hge
      have hmem : s ∈ A := ⟨hs.1, not_lt.mp hge⟩
      linarith [csInf_le hA_bdd hmem, hs.2]
    have hnorm_eq : ‖φ tstar x‖ = R := by
      apply le_antisymm _ htstar_mem.2
      have hcont : Continuous (fun s => ‖φ s x‖) :=
        continuous_norm.comp (hφ_c1.continuous.comp (continuous_id.prodMk continuous_const))
      have hlim : Tendsto (fun n : ℕ => ‖φ (tstar - tstar / ((n : ℝ) + 2)) x‖) atTop (𝓝 ‖φ tstar x‖) := by
        refine (hcont.tendsto tstar).comp ?_
        have hdiv : Tendsto (fun n : ℕ => tstar / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hdiv
      refine le_of_tendsto' hlim fun n => (hlt_before _ ⟨?_, ?_⟩).le
      · have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hle : tstar / ((n : ℝ) + 2) ≤ tstar / 2 := div_le_div_of_nonneg_left htstar_pos.le (by norm_num) h2
        linarith
      · have : 0 < tstar / ((n : ℝ) + 2) := div_pos htstar_pos (by positivity)
        linarith
    have hout : ∀ n : ℕ, ¬ w_m n (φ tstar x) := fun n hn => by
      have hm := z_k (z_x hn).le
      rw [hnorm_eq] at hm
      by_cases hle : n + 1 ≤ N
      · have hpow : (2 : ℝ) ^ (n + 2) ≤ (2 : ℝ) ^ (N + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have : R ≤ 1 / (2 : ℝ) ^ (n + 2) := one_div_le_one_div_of_le (by positivity) hpow
        linarith [hm.1]
      · have hpow : (2 : ℝ) ^ (N + 1) ≤ (2 : ℝ) ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have : 1 / (2 : ℝ) ^ (n + 1) ≤ R := one_div_le_one_div_of_le (by positivity) hpow
        linarith [hm.2.1]
    have hdot_neg : dot3 (z_p P (φ tstar x)) (φ tstar x) < 0 :=
      v_v P (norm_pos_iff.mp (by rw [hnorm_eq]; exact hR_pos)) (by rw [hnorm_eq]; exact hR_half) hout
    have hderiv := w_z (hφd tstar x)
    have hslope := hderiv.tendsto_slope_zero_left
    have hneg : 2 * dot3 (z_p P (φ tstar x)) (φ tstar x) < 0 := by linarith
    have hev := (hslope.eventually (gt_mem_nhds hneg)).and
      (Ioo_mem_nhdsLT (show -tstar < 0 by linarith))
    obtain ⟨h, hh_slope, hh_neg⟩ := hev.exists
    have h1 : h < 0 := hh_neg.2
    have h2 : 0 < tstar + h := by linarith [hh_neg.1]
    have h3 : tstar + h < tstar := by linarith
    have hquot : (‖φ (tstar + h) x‖ ^ 2 - ‖φ tstar x‖ ^ 2) / h < 0 := by
      simpa [smul_eq_mul, inv_mul_eq_div] using hh_slope
    have hgt : ‖φ tstar x‖ ^ 2 < ‖φ (tstar + h) x‖ ^ 2 := by
      have := (div_neg_iff.mp hquot).resolve_right (fun hc => by linarith)
      linarith [this.1]
    rw [hnorm_eq] at hgt
    have hlt_s := hlt_before (tstar + h) ⟨h2.le, h3⟩
    nlinarith [norm_nonneg (φ (tstar + h) x)]
  refine ⟨φ, 0, ⟨hφ_c1, hφ0, hφ_grp⟩, hstat0, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨1 / 2, by norm_num, fun x hx hstat => ?_⟩
    by_contra hx0
    have hconst : (fun s => φ s x) = fun _ => x := funext hstat
    have hd1 : HasDerivAt (fun s => φ s x) (z_p P x) 0 := by
      have := hφd 0 x; rwa [hφ0] at this
    have hd2 : HasDerivAt (fun s => φ s x) 0 0 := by rw [hconst]; exact hasDerivAt_const 0 x
    have hX0 : z_p P x = 0 := hd1.unique hd2
    have hx_half : ‖x‖ ≤ 1 / 2 := (by simpa [mem_ball, dist_zero_right] using hx : ‖x‖ < 1 / 2).le
    exact m_s P hx0 hx_half hX0
  ·
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / (2 : ℝ) ^ (N + 1) < ε := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, ?_⟩
      have hpow : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
        have h1 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
        have h2 : (2 : ℝ) ^ N < (2 : ℝ) ^ (N + 1) := by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have hinv : 1 < ε * (N : ℝ) := by
        have := (div_lt_iff₀ hε).mp hN; linarith
      nlinarith
    refine ⟨1 / (2 : ℝ) ^ (N + 1), by positivity, fun x hx t ht => ?_⟩
    have hmem := hpos_inv N x hx t ht
    simp only [mem_ball, dist_zero_right] at hmem ⊢
    exact hmem.trans hN
  ·
    intro ⟨δ, hδ, hattr⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 / (2 : ℝ) ^ (n + 1) < δ := by
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      refine ⟨n, ?_⟩
      have hpow : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
        have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
        have h2 : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have hinv : 1 < δ * (n : ℝ) := by
        have := (div_lt_iff₀ hδ).mp hn; linarith
      nlinarith
    obtain ⟨γ, hγd, hγ_cube⟩ := P.hV_trapped
    let c : ℝ := (z_6 n) ^ 2
    have hc_pos : 0 < c := sq_pos_of_pos (z_e n)
    let η : ℝ → Space := fun t => z_l n + z_6 n • γ (c * t)
    have hη_cube : ∀ t, w_m n (η t) := fun t => by
      have hsc : z_4 n (η t) = γ (c * t) := by
        unfold z_4 η
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (z_e n).ne', one_smul]
      have h := hγ_cube (c * t)
      rw [← hsc] at h
      simpa [w_m, z_4, PiLp.smul_apply, smul_eq_mul] using h
    have hη_ode : ∀ t, HasDerivAt η (z_p P (η t)) t := fun t => by
      have h1 : HasDerivAt (fun s => γ (c * s)) (c • P.V (γ (c * t))) t := by
        have hlin : HasDerivAt (fun s : ℝ => c * s) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        simpa [Function.comp_def] using (hγd (c * t)).scomp t hlin
      have h2 : HasDerivAt η (z_6 n • (c • P.V (γ (c * t)))) t :=
        (h1.const_smul (z_6 n)).const_add (z_l n)
      have hsc : z_4 n (η t) = γ (c * t) := by
        unfold z_4 η
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (z_e n).ne', one_smul]
      have hX : z_p P (η t) = z_6 n • (c • P.V (γ (c * t))) := by
        rw [y_0 P (hη_cube t).1.le (hη_cube t).2.1.le (hη_cube t).2.2.le,
          hsc, smul_smul]
        congr 1; unfold y_d c; ring
      rwa [← hX] at h2
    have hη_eq : ∀ t, φ t (η 0) = η t := fun t => (huniq η (η 0) rfl hη_ode t).symm
    have hη0_mem : η 0 ∈ ball (0 : Space) δ := by
      have hm := z_k (z_x (hη_cube 0)).le
      simp only [mem_ball, dist_zero_right]
      exact hm.2.1.trans hn
    have htend := hattr (η 0) hη0_mem
    have hball_mem := htend.eventually (Metric.ball_mem_nhds (0 : Space) (show 0 < 1 / (2 : ℝ) ^ (n + 2) by positivity))
    obtain ⟨t, ht⟩ := hball_mem.exists
    rw [hη_eq t, dist_zero_right] at ht
    have hm := z_k (z_x (hη_cube t)).le
    linarith [hm.1]
  · exact ⟨1 / 2, by norm_num, fun x hx => j_x P φ hφ_c1 hφ0 hφ_grp hφd hstat0 (fun y hy t ht => by simpa using hpos_inv 0 y (by simpa using hy) t ht) hx⟩
end Sec5Main
end
end Mo490419
theorem OMA.solution : type_of% @OMA.S_mo_490419.main :=
  Mo490419.main_from_plug (Mo490419.buildPlugData (Mo490419.suspensionData Mo490419.denjoyData))
    (fun X hX hSupp => Mo490419.exists_c1_flow X hX hSupp)
