import OMAStatements.S_mo_490841

/-!
# Disproof of MO 490841: `HH₀(L₁(H))` is not isomorphic to `ℂ`

We refute `OMA.S_mo_490841.main` by showing that for `H = ℓ²(ℕ, ℂ)`, every
trace-class operator has summable approximation numbers (`approxNum T`), hence
every product `A * B` of trace-class operators — and therefore every commutator
in `commSubspace H` — lies in the Schatten-1/2 subspace
`{ T | Summable (fun n => √(approxNum T n)) }`. Two diagonal trace-class
operators supported on even and odd indices with singular values `(k + 1)^(-3/2)`
yield two linearly independent classes in `HH0 H`, ruling out `HH0 H ≃ₗ[ℂ] ℂ`.
-/

namespace OMA.Mo490841Proof

open OMA.S_mo_490841 Filter Topology

section ApproxNum

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-! ### Part 1: Approximation numbers -/

/-- The `n`-th approximation number (singular value) of a bounded operator `T`. -/
noncomputable def approxNum (T : H →L[ℂ] H) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ F : H →L[ℂ] H,
    FiniteDimensional ℂ (LinearMap.range F.toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range F.toLinearMap) ≤ n ∧
    ‖T - F‖ = r }

private lemma approxSet_nonempty (T : H →L[ℂ] H) (n : ℕ) :
    { r : ℝ | ∃ F : H →L[ℂ] H,
      FiniteDimensional ℂ (LinearMap.range F.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range F.toLinearMap) ≤ n ∧
      ‖T - F‖ = r }.Nonempty := by
  refine ⟨‖T‖, 0, ?_, ?_, by simp⟩
  · have : LinearMap.range (0 : H →L[ℂ] H).toLinearMap = ⊥ := LinearMap.range_zero
    rw [this]; infer_instance
  · have : LinearMap.range (0 : H →L[ℂ] H).toLinearMap = ⊥ := LinearMap.range_zero
    rw [this, finrank_bot]; exact Nat.zero_le n

private lemma approxSet_bddBelow (T : H →L[ℂ] H) (n : ℕ) :
    BddBelow { r : ℝ | ∃ F : H →L[ℂ] H,
      FiniteDimensional ℂ (LinearMap.range F.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range F.toLinearMap) ≤ n ∧
      ‖T - F‖ = r } :=
  ⟨0, by rintro r ⟨F, _, _, rfl⟩; exact norm_nonneg _⟩

lemma approxNum_nonneg (T : H →L[ℂ] H) (n : ℕ) : 0 ≤ approxNum T n :=
  Real.sInf_nonneg (by rintro r ⟨F, _, _, rfl⟩; exact norm_nonneg _)

lemma approxNum_le_of_finrank (T F : H →L[ℂ] H) (n : ℕ)
    (hfd : FiniteDimensional ℂ (LinearMap.range F.toLinearMap))
    (hrk : Module.finrank ℂ (LinearMap.range F.toLinearMap) ≤ n) :
    approxNum T n ≤ ‖T - F‖ :=
  csInf_le (approxSet_bddBelow T n) ⟨F, hfd, hrk, rfl⟩

lemma approxNum_zero (n : ℕ) : approxNum (0 : H →L[ℂ] H) n = 0 := by
  refine le_antisymm ?_ (approxNum_nonneg 0 n)
  have h0 : approxNum (0 : H →L[ℂ] H) n ≤ ‖(0 : H →L[ℂ] H) - 0‖ := by
    refine approxNum_le_of_finrank 0 0 n ?_ ?_
    · rw [show LinearMap.range (0 : H →L[ℂ] H).toLinearMap = ⊥ from LinearMap.range_zero]
      infer_instance
    · rw [show LinearMap.range (0 : H →L[ℂ] H).toLinearMap = ⊥ from LinearMap.range_zero,
        finrank_bot]
      exact Nat.zero_le n
  simpa using h0

lemma approxNum_antitone (T : H →L[ℂ] H) : Antitone (approxNum T) := by
  intro m n hmn
  refine csInf_le_csInf (approxSet_bddBelow T n) (approxSet_nonempty T m) ?_
  rintro r ⟨F, hfd, hrk, rfl⟩
  exact ⟨F, hfd, hrk.trans hmn, rfl⟩

private lemma finiteDimensional_of_le {A B : Submodule ℂ H}
    [FiniteDimensional ℂ B] (hle : A ≤ B) : FiniteDimensional ℂ A := by
  let f : A →ₗ[ℂ] B := Submodule.inclusion hle
  have hf : Function.Injective f := Submodule.inclusion_injective hle
  exact Module.Finite.of_injective f hf

private lemma finrank_range_add_le (F₁ F₂ : H →L[ℂ] H)
    (hfd₁ : FiniteDimensional ℂ (LinearMap.range F₁.toLinearMap))
    (hfd₂ : FiniteDimensional ℂ (LinearMap.range F₂.toLinearMap)) :
    FiniteDimensional ℂ (LinearMap.range (F₁ + F₂).toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range (F₁ + F₂).toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range F₁.toLinearMap) +
      Module.finrank ℂ (LinearMap.range F₂.toLinearMap) := by
  let U : Submodule ℂ H := LinearMap.range F₁.toLinearMap ⊔ LinearMap.range F₂.toLinearMap
  have hle : LinearMap.range (F₁ + F₂).toLinearMap ≤ U := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have : FiniteDimensional ℂ (LinearMap.range F₁.toLinearMap) := hfd₁
  have : FiniteDimensional ℂ (LinearMap.range F₂.toLinearMap) := hfd₂
  have : FiniteDimensional ℂ U := inferInstance
  have hfd : FiniteDimensional ℂ (LinearMap.range (F₁ + F₂).toLinearMap) :=
    finiteDimensional_of_le hle
  refine ⟨hfd, ?_⟩
  calc Module.finrank ℂ (LinearMap.range (F₁ + F₂).toLinearMap)
      ≤ Module.finrank ℂ U := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ (LinearMap.range F₁.toLinearMap) +
        Module.finrank ℂ (LinearMap.range F₂.toLinearMap) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range F₁.toLinearMap) (LinearMap.range F₂.toLinearMap)
        dsimp only [U]
        omega

private lemma finrank_range_mul_right_le (F B : H →L[ℂ] H)
    (hfd : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
    FiniteDimensional ℂ (LinearMap.range (F * B).toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range (F * B).toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range F.toLinearMap) := by
  have : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := hfd
  have hle : LinearMap.range (F * B).toLinearMap ≤ LinearMap.range F.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨B x, rfl⟩
  exact ⟨finiteDimensional_of_le hle, Submodule.finrank_mono hle⟩

private lemma finrank_range_mul_left_le (A F : H →L[ℂ] H)
    (hfd : FiniteDimensional ℂ (LinearMap.range F.toLinearMap)) :
    FiniteDimensional ℂ (LinearMap.range (A * F).toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range (A * F).toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range F.toLinearMap) := by
  have : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := hfd
  have heq : LinearMap.range (A * F).toLinearMap =
      Submodule.map A.toLinearMap (LinearMap.range F.toLinearMap) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨F x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
  rw [heq]
  exact ⟨inferInstance, Submodule.finrank_map_le _ _⟩

lemma approxNum_smul_le (c : ℂ) (T : H →L[ℂ] H) (n : ℕ) :
    approxNum (c • T) n ≤ ‖c‖ * approxNum T n := by
  by_cases hc : c = 0
  · subst hc; simp [approxNum_zero]
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [← div_le_iff₀' hcp]
  refine le_csInf (approxSet_nonempty T n) ?_
  rintro r ⟨F, hfd, hrk, rfl⟩
  rw [div_le_iff₀' hcp]
  have : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := hfd
  have hle : LinearMap.range (c • F).toLinearMap ≤ LinearMap.range F.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ c ⟨x, rfl⟩
  have hstep : approxNum (c • T) n ≤ ‖c • T - c • F‖ :=
    approxNum_le_of_finrank (c • T) (c • F) n (finiteDimensional_of_le hle)
      ((Submodule.finrank_mono hle).trans hrk)
  calc approxNum (c • T) n ≤ ‖c • T - c • F‖ := hstep
    _ = ‖c • (T - F)‖ := by rw [smul_sub]
    _ = ‖c‖ * ‖T - F‖ := norm_smul c (T - F)

lemma approxNum_add_le (T₁ T₂ : H →L[ℂ] H) (m k : ℕ) :
    approxNum (T₁ + T₂) (m + k) ≤ approxNum T₁ m + approxNum T₂ k := by
  suffices h : ∀ r₂, (∃ F₂ : H →L[ℂ] H,
      FiniteDimensional ℂ (LinearMap.range F₂.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range F₂.toLinearMap) ≤ k ∧
      ‖T₂ - F₂‖ = r₂) →
      approxNum (T₁ + T₂) (m + k) - r₂ ≤ approxNum T₁ m by
    have h2 : approxNum (T₁ + T₂) (m + k) - approxNum T₁ m ≤ approxNum T₂ k := by
      refine le_csInf (approxSet_nonempty T₂ k) ?_
      intro r₂ hr₂
      linarith [h r₂ hr₂]
    linarith
  rintro _ ⟨F₂, hfd₂, hrk₂, rfl⟩
  refine le_csInf (approxSet_nonempty T₁ m) ?_
  rintro _ ⟨F₁, hfd₁, hrk₁, rfl⟩
  obtain ⟨hfd, hrk⟩ := finrank_range_add_le F₁ F₂ hfd₁ hfd₂
  have hle : approxNum (T₁ + T₂) (m + k) ≤ ‖(T₁ + T₂) - (F₁ + F₂)‖ :=
    approxNum_le_of_finrank (T₁ + T₂) (F₁ + F₂) (m + k) hfd (hrk.trans (add_le_add hrk₁ hrk₂))
  have htri : ‖(T₁ + T₂) - (F₁ + F₂)‖ ≤ ‖T₁ - F₁‖ + ‖T₂ - F₂‖ := by
    rw [show (T₁ + T₂) - (F₁ + F₂) = (T₁ - F₁) + (T₂ - F₂) by abel]
    exact norm_add_le _ _
  linarith

lemma approxNum_mul_le (A B : H →L[ℂ] H) (m k : ℕ) :
    approxNum (A * B) (m + k) ≤ approxNum A m * approxNum B k := by
  have h1 : ∀ F₁ : H →L[ℂ] H,
      FiniteDimensional ℂ (LinearMap.range F₁.toLinearMap) →
      Module.finrank ℂ (LinearMap.range F₁.toLinearMap) ≤ m →
      approxNum (A * B) (m + k) ≤ ‖A - F₁‖ * approxNum B k := by
    intro F₁ hfd₁ hrk₁
    by_cases hAF : ‖A - F₁‖ = 0
    · have hEq : A = F₁ := sub_eq_zero.mp (norm_eq_zero.mp hAF)
      subst hEq
      obtain ⟨hfdG, hrkG⟩ := finrank_range_mul_right_le A B hfd₁
      have hle := approxNum_le_of_finrank (A * B) (A * B) (m + k) hfdG
        (hrkG.trans (hrk₁.trans (Nat.le_add_right m k)))
      simp only [sub_self, norm_zero, zero_mul] at hle ⊢
      exact hle
    · have hpos : 0 < ‖A - F₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAF)
      rw [← div_le_iff₀' hpos]
      refine le_csInf (approxSet_nonempty B k) ?_
      rintro _ ⟨F₂, hfd₂, hrk₂, rfl⟩
      rw [div_le_iff₀' hpos]
      let G : H →L[ℂ] H := F₁ * B + (A - F₁) * F₂
      obtain ⟨hfdG1, hrkG1⟩ := finrank_range_mul_right_le F₁ B hfd₁
      obtain ⟨hfdG2, hrkG2⟩ := finrank_range_mul_left_le (A - F₁) F₂ hfd₂
      obtain ⟨hfdG, hrkG⟩ := finrank_range_add_le (F₁ * B) ((A - F₁) * F₂) hfdG1 hfdG2
      have hsub : A * B - G = (A - F₁) * (B - F₂) := by
        dsimp [G]; noncomm_ring
      calc approxNum (A * B) (m + k)
          ≤ ‖A * B - G‖ := approxNum_le_of_finrank (A * B) G (m + k) hfdG
              (hrkG.trans (add_le_add (hrkG1.trans hrk₁) (hrkG2.trans hrk₂)))
        _ = ‖(A - F₁) * (B - F₂)‖ := by rw [hsub]
        _ ≤ ‖A - F₁‖ * ‖B - F₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
  by_cases hB : approxNum B k = 0
  · obtain ⟨r, F₁, hfd₁, hrk₁, rfl⟩ := approxSet_nonempty A m
    have h0 := h1 F₁ hfd₁ hrk₁
    rw [hB, mul_zero] at h0 ⊢
    exact h0
  · have hBpos : 0 < approxNum B k := lt_of_le_of_ne (approxNum_nonneg B k) (Ne.symm hB)
    rw [← div_le_iff₀ hBpos]
    refine le_csInf (approxSet_nonempty A m) ?_
    rintro _ ⟨F₁, hfd₁, hrk₁, rfl⟩
    rw [div_le_iff₀ hBpos]
    exact h1 F₁ hfd₁ hrk₁

/-- The Schatten-1/2 predicate: summability of square roots of approximation numbers. -/
def InSchattenHalf (T : H →L[ℂ] H) : Prop :=
  Summable (fun n => Real.sqrt (approxNum T n))

private lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hnn : 0 ≤ Real.sqrt x + Real.sqrt y := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have h1 : (Real.sqrt x + Real.sqrt y) ^ 2 = x + y + 2 * (Real.sqrt x * Real.sqrt y) := by
    ring_nf
    rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

private lemma sqrt_mul_le_half_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 := by
  have hnn : 0 ≤ (x + y) / 2 := by linarith
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_nonneg (x - y)]

private lemma inSchattenHalf_zero : InSchattenHalf (0 : H →L[ℂ] H) := by
  simp [InSchattenHalf, approxNum_zero]

private lemma inSchattenHalf_smul (c : ℂ) {T : H →L[ℂ] H} (hT : InSchattenHalf T) :
    InSchattenHalf (c • T) := by
  refine (hT.mul_left (Real.sqrt ‖c‖)).of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) fun n => ?_
  calc Real.sqrt (approxNum (c • T) n)
      ≤ Real.sqrt (‖c‖ * approxNum T n) := Real.sqrt_le_sqrt (approxNum_smul_le c T n)
    _ = Real.sqrt ‖c‖ * Real.sqrt (approxNum T n) := Real.sqrt_mul (norm_nonneg c) _

private lemma inSchattenHalf_add {T₁ T₂ : H →L[ℂ] H}
    (h₁ : InSchattenHalf T₁) (h₂ : InSchattenHalf T₂) :
    InSchattenHalf (T₁ + T₂) := by
  have heven : Summable (fun n => Real.sqrt (approxNum (T₁ + T₂) (2 * n))) := by
    refine (h₁.add h₂).of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) fun n => ?_
    have hadd : approxNum (T₁ + T₂) (2 * n) ≤ approxNum T₁ n + approxNum T₂ n := by
      simpa [two_mul] using approxNum_add_le T₁ T₂ n n
    exact (Real.sqrt_le_sqrt hadd).trans
      (sqrt_add_le_sqrt_add_sqrt (approxNum_nonneg T₁ n) (approxNum_nonneg T₂ n))
  have hodd : Summable (fun n => Real.sqrt (approxNum (T₁ + T₂) (2 * n + 1))) := by
    refine heven.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) fun n =>
      Real.sqrt_le_sqrt (approxNum_antitone (T₁ + T₂) (Nat.le_succ _))
  exact Summable.even_add_odd heven hodd

end ApproxNum

section GeneralHilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Part 2: Every trace-class operator has summable approximation numbers -/

private lemma traceClass_term_summable' {a : ℕ → ℂ} {u v : ℕ → H}
    (ha : Summable (fun n => ‖a n‖)) (hu : ∀ n, ‖u n‖ ≤ 1) (hv : ∀ n, ‖v n‖ ≤ 1)
    (x : H) :
    Summable (fun n => (a n * @inner ℂ H _ (u n) x) • v n) := by
  refine Summable.of_norm ((ha.mul_right ‖x‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
  calc ‖(a n * @inner ℂ H _ (u n) x) • v n‖
      = ‖a n‖ * ‖@inner ℂ H _ (u n) x‖ * ‖v n‖ := by rw [norm_smul, norm_mul]
    _ ≤ ‖a n‖ * (‖u n‖ * ‖x‖) * 1 := by
        have h1 : ‖@inner ℂ H _ (u n) x‖ ≤ ‖u n‖ * ‖x‖ := norm_inner_le_norm (u n) x
        calc ‖a n‖ * ‖@inner ℂ H _ (u n) x‖ * ‖v n‖
            ≤ ‖a n‖ * ‖@inner ℂ H _ (u n) x‖ * 1 :=
              mul_le_mul_of_nonneg_left (hv n) (by positivity)
          _ ≤ ‖a n‖ * (‖u n‖ * ‖x‖) * 1 := by
              rw [mul_one, mul_one]
              exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ ‖a n‖ * (1 * ‖x‖) * 1 := by
        rw [mul_one, mul_one]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg x)) (norm_nonneg _)
    _ = ‖a n‖ * ‖x‖ := by ring

/-- Every trace-class operator is sequentially compact on bounded sequences. -/
private lemma traceClass_exists_tendsto_subseq {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (x : ℕ → H) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (y : H), StrictMono φ ∧ Tendsto (fun k => T (x (φ k))) atTop (𝓝 y) := by
  rcases hT with ⟨a, u, v, ha, hu, hv, hrep⟩
  let B := Metric.closedBall (0 : ℂ) 1
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have : CompactSpace (ℕ → B) := Pi.compactSpace
  let seq : ℕ → (ℕ → B) := fun n m =>
    ⟨@inner ℂ H _ (u m) (x n), by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖@inner ℂ H _ (u m) (x n)‖ ≤ ‖u m‖ * ‖x n‖ := norm_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (hu m) (hx n) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1⟩
  obtain ⟨c, _, φ, hφ, hc⟩ := isCompact_univ.tendsto_subseq (x := seq) (fun _ => Set.mem_univ _)
  refine ⟨φ, ∑' m, (a m * (c m : ℂ)) • v m, hφ, ?_⟩
  have hfun : (fun k => T (x (φ k))) = fun k => ∑' m, (a m * (seq (φ k) m : ℂ)) • v m := by
    ext k; exact hrep (x (φ k))
  rw [hfun]
  refine tendsto_tsum_of_dominated_convergence ha (fun m => ?_) (Eventually.of_forall fun k m => ?_)
  · have hcm : Tendsto (fun k => (seq (φ k) m : ℂ)) atTop (𝓝 (c m : ℂ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp ((continuous_apply m).continuousAt.tendsto.comp hc)
    exact (tendsto_const_nhds.mul hcm).smul_const (v m)
  · have hsm : ‖(seq (φ k) m : ℂ)‖ ≤ 1 := by
      have hmem : (seq (φ k) m : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := (seq (φ k) m).2
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem
    calc ‖(a m * (seq (φ k) m : ℂ)) • v m‖
        = ‖a m‖ * ‖(seq (φ k) m : ℂ)‖ * ‖v m‖ := by rw [norm_smul, norm_mul]
      _ ≤ ‖a m‖ * 1 * 1 := by
          calc ‖a m‖ * ‖(seq (φ k) m : ℂ)‖ * ‖v m‖
              ≤ ‖a m‖ * ‖(seq (φ k) m : ℂ)‖ * 1 :=
                mul_le_mul_of_nonneg_left (hv m) (by positivity)
            _ ≤ ‖a m‖ * 1 * 1 := by
                rw [mul_one, mul_one]
                exact mul_le_mul_of_nonneg_left hsm (norm_nonneg _)
      _ = ‖a m‖ := by ring

/-- Rayleigh-quotient maximizer: on any closed `T† T`-invariant subspace `K`,
if `R = ‖T|_K‖ > 0` then there is a unit eigenvector `e ∈ K` with
`(T† T) e = R^2 • e` and `‖T e‖ = R`. -/
private lemma rayleigh_maximizer {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (K : Submodule ℂ H) (hK_closed : IsClosed (K : Set H))
    (hK_inv : ∀ x ∈ K, (T.adjoint ∘L T) x ∈ K)
    (hR : 0 < ‖T.comp K.subtypeL‖) :
    ∃ e ∈ K, ‖e‖ = 1 ∧ (T.adjoint ∘L T) e = ((‖T.comp K.subtypeL‖ ^ 2 : ℝ) : ℂ) • e ∧
      ‖T e‖ = ‖T.comp K.subtypeL‖ := by
  set S : H →L[ℂ] H := T.adjoint ∘L T
  set R : ℝ := ‖T.comp K.subtypeL‖
  have hT_le : ∀ x ∈ K, ‖T x‖ ≤ R * ‖x‖ := fun x hx =>
    (T.comp K.subtypeL).le_opNorm ⟨x, hx⟩
  have hS_le : ∀ x ∈ K, ‖S x‖ ≤ R ^ 2 * ‖x‖ := fun x hx => by
    by_cases hSx : ‖S x‖ = 0
    · rw [hSx]; positivity
    have hSx_pos : 0 < ‖S x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hSx)
    have hsq : ‖S x‖ ^ 2 ≤ R ^ 2 * ‖x‖ * ‖S x‖ := by
      have h1 : ‖S x‖ ^ 2 = RCLike.re (@inner ℂ H _ (S x) (S x)) :=
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (S x)
      have h2 : @inner ℂ H _ (S x) (S x) = @inner ℂ H _ (T (S x)) (T x) := by
        simpa [S] using (ContinuousLinearMap.adjoint_inner_right T (S x) (T x))
      have h3 : RCLike.re (@inner ℂ H _ (T (S x)) (T x)) ≤ ‖T (S x)‖ * ‖T x‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have h4 : ‖T (S x)‖ * ‖T x‖ ≤ (R * ‖S x‖) * (R * ‖x‖) :=
        mul_le_mul (hT_le (S x) (hK_inv x hx)) (hT_le x hx) (norm_nonneg _) (by positivity)
      rw [h1, h2]
      linarith [h3.trans h4, show (R * ‖S x‖) * (R * ‖x‖) = R ^ 2 * ‖x‖ * ‖S x‖ by ring]
    nlinarith
  have hex : ∀ n : ℕ, ∃ x ∈ K, ‖x‖ = 1 ∧ (1 - 1 / ((n : ℝ) + 2)) * R ≤ ‖T x‖ := by
    intro n
    have hlt : (1 - 1 / ((n : ℝ) + 2)) * R < R := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
    have hnn : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * R := by
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    by_contra hno
    push Not at hno
    have hbd : R ≤ (1 - 1 / ((n : ℝ) + 2)) * R := by
      refine ContinuousLinearMap.opNorm_le_bound (T.comp K.subtypeL) hnn fun w => ?_
      by_cases hw : (w : H) = 0
      · simp [hw]
      have hwn : 0 < ‖(w : H)‖ := norm_pos_iff.mpr hw
      let x : H := ((‖(w : H)‖ : ℂ)⁻¹) • (w : H)
      have hxK : x ∈ K := K.smul_mem _ w.2
      have hxn : ‖x‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hwn.le,
          inv_mul_cancel₀ hwn.ne']
      have hTx := (hno x hxK hxn).le
      have hscale : ‖T x‖ = ‖(w : H)‖⁻¹ * ‖T w‖ := by
        dsimp [x]
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hwn.le]
      rw [hscale] at hTx
      have := mul_le_mul_of_nonneg_left hTx hwn.le
      simpa [mul_inv_cancel_left₀ hwn.ne', mul_comm, mul_left_comm, mul_assoc] using this
    linarith
  choose x hxK hxn hxT using hex
  obtain ⟨φ, y, hφ, hy⟩ := traceClass_exists_tendsto_subseq hT x (fun n => (hxn n).le)
  have hS_lim : Tendsto (fun k => S (x (φ k))) atTop (𝓝 (T.adjoint y)) :=
    (T.adjoint.continuous.tendsto y).comp hy
  have hT_norm_lim : Tendsto (fun k => ‖T (x (φ k))‖) atTop (𝓝 R) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k => (1 - 1 / (((φ k : ℕ) : ℝ) + 2)) * R) (h := fun _ => R) ?_ tendsto_const_nhds
      (fun k => hxT (φ k)) (fun k => by simpa [hxn (φ k)] using hT_le (x (φ k)) (hxK (φ k)))
    have hinv : Tendsto (fun k => 1 / (((φ k : ℕ) : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      have hnat : Tendsto (fun k => ((φ k : ℕ) : ℝ) + 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds
      exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat
    have hsub : Tendsto (fun k => (1 - 1 / (((φ k : ℕ) : ℝ) + 2)) * R) atTop (𝓝 ((1 - 0) * R)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const R
    simpa only [sub_zero, one_mul] using hsub
  have hdiff_sq_lim :
      Tendsto (fun k => ‖S (x (φ k)) - ((R ^ 2 : ℝ) : ℂ) • x (φ k)‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun k => 2 * R ^ 4 - 2 * R ^ 2 * ‖T (x (φ k))‖ ^ 2) ?_
      (fun _ => sq_nonneg _) (fun k => ?_)
    · have hsq := hT_norm_lim.pow 2
      have hlim := (tendsto_const_nhds (x := 2 * R ^ 4)).sub
        ((tendsto_const_nhds (x := 2 * R ^ 2)).mul hsq)
      simpa [show (2 : ℝ) * R ^ 4 - 2 * R ^ 2 * R ^ 2 = 0 by ring] using hlim
    · have hexp : ‖S (x (φ k)) - ((R ^ 2 : ℝ) : ℂ) • x (φ k)‖ ^ 2 =
          ‖S (x (φ k))‖ ^ 2 -
            2 * RCLike.re (@inner ℂ H _ (S (x (φ k))) (((R ^ 2 : ℝ) : ℂ) • x (φ k))) +
          ‖((R ^ 2 : ℝ) : ℂ) • x (φ k)‖ ^ 2 :=
        norm_sub_sq (𝕜 := ℂ) (S (x (φ k))) (((R ^ 2 : ℝ) : ℂ) • x (φ k))
      have hre : RCLike.re (@inner ℂ H _ (S (x (φ k))) (((R ^ 2 : ℝ) : ℂ) • x (φ k))) =
          R ^ 2 * ‖T (x (φ k))‖ ^ 2 := by
        rw [inner_smul_right]
        have hinn : @inner ℂ H _ (S (x (φ k))) (x (φ k)) =
            @inner ℂ H _ (T (x (φ k))) (T (x (φ k))) :=
          ContinuousLinearMap.adjoint_inner_left T (x (φ k)) (T (x (φ k)))
        rw [hinn, inner_self_eq_norm_sq_to_K]
        change (((R ^ 2 : ℝ) : ℂ) * ((‖T (x (φ k))‖ : ℂ) ^ 2)).re = R ^ 2 * ‖T (x (φ k))‖ ^ 2
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hSbd : ‖S (x (φ k))‖ ^ 2 ≤ R ^ 4 := by
        have h1 : ‖S (x (φ k))‖ ≤ R ^ 2 := by
          simpa [hxn (φ k)] using hS_le (x (φ k)) (hxK (φ k))
        nlinarith [norm_nonneg (S (x (φ k)))]
      have hRbd : ‖((R ^ 2 : ℝ) : ℂ) • x (φ k)‖ ^ 2 = R ^ 4 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg R), hxn (φ k), mul_one]
        ring
      rw [hexp, hre, hRbd]
      linarith
  have hdiff_lim : Tendsto (fun k => S (x (φ k)) - ((R ^ 2 : ℝ) : ℂ) • x (φ k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt : Tendsto (fun k => Real.sqrt (‖S (x (φ k)) - ((R ^ 2 : ℝ) : ℂ) • x (φ k)‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hdiff_sq_lim
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hsmul_lim : Tendsto (fun k => ((R ^ 2 : ℝ) : ℂ) • x (φ k)) atTop (𝓝 (T.adjoint y)) := by
    have h := hS_lim.sub hdiff_lim
    simpa using h
  let e : H := (((R ^ 2 : ℝ) : ℂ)⁻¹) • T.adjoint y
  have hR2C : ((R ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hR 2).ne'
  have hx_lim : Tendsto (fun k => x (φ k)) atTop (𝓝 e) := by
    have h := hsmul_lim.const_smul (((R ^ 2 : ℝ) : ℂ)⁻¹)
    simpa only [e, smul_smul, inv_mul_cancel₀ hR2C, one_smul] using h
  have heK : e ∈ K := hK_closed.mem_of_tendsto hx_lim (Eventually.of_forall fun k => hxK (φ k))
  have hen : ‖e‖ = 1 := by
    have h1 : Tendsto (fun k => ‖x (φ k)‖) atTop (𝓝 (1 : ℝ)) := by
      simp_rw [hxn]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hx_lim.norm h1
  have hSe : S e = ((R ^ 2 : ℝ) : ℂ) • e := by
    have h1 : Tendsto (fun k => S (x (φ k))) atTop (𝓝 (S e)) :=
      (S.continuous.tendsto e).comp hx_lim
    have h2 : S e = T.adjoint y := tendsto_nhds_unique h1 hS_lim
    rw [h2]
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ hR2C, one_smul]
  have hTe : ‖T e‖ = R := by
    have h1 : Tendsto (fun k => ‖T (x (φ k))‖) atTop (𝓝 ‖T e‖) :=
      ((T.continuous.tendsto e).comp hx_lim).norm
    exact tendsto_nhds_unique h1 hT_norm_lim
  exact ⟨e, heK, hen, hSe, hTe⟩

/-- Finite inductive data for the first `k` singular vectors and singular values of `T`. -/
private structure SingularPrefix (T : H →L[ℂ] H) (k : ℕ) where
  e : Fin k → H
  s : Fin k → ℝ
  hs_nonneg : ∀ i, 0 ≤ s i
  he_orth : ∀ i j, i ≠ j → @inner ℂ H _ (e i) (e j) = 0
  he_norm : ∀ i, 0 < s i → ‖e i‖ = 1
  he_eig : ∀ i, (T.adjoint ∘L T) (e i) = ((s i ^ 2 : ℝ) : ℂ) • e i
  he_Tnorm : ∀ i, ‖T (e i)‖ = s i
  happrox : ∀ i : Fin k, approxNum T i.val ≤ s i

private lemma exists_singularPrefix {T : H →L[ℂ] H} (hT : IsTraceClass T) (k : ℕ) :
    Nonempty (SingularPrefix T k) := by
  induction k with
  | zero =>
    exact ⟨⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ k ih =>
    rcases ih with ⟨P⟩
    set S : H →L[ℂ] H := T.adjoint ∘L T
    let V : Submodule ℂ H := Submodule.span ℂ (Set.range P.e)
    let K : Submodule ℂ H := Vᗮ
    have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range P.e)
    have hV_closed : IsClosed (V : Set H) := Submodule.closed_of_finiteDimensional V
    have : CompleteSpace V := hV_closed.completeSpace_coe
    have hK_closed : IsClosed (K : Set H) := Submodule.isClosed_orthogonal V
    have hK_inv : ∀ x ∈ K, S x ∈ K := by
      intro x hx
      rw [Submodule.mem_orthogonal]
      intro y hy
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hy
      rintro _ ⟨i, rfl⟩
      have hsym : @inner ℂ H _ (P.e i) (S x) = @inner ℂ H _ (S (P.e i)) x := by
        dsimp [S]
        rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
      rw [hsym, P.he_eig i, inner_smul_left]
      have h0 : @inner ℂ H _ (P.e i) x = 0 :=
        (Submodule.mem_orthogonal V x).mp hx (P.e i) (Submodule.subset_span ⟨i, rfl⟩)
      rw [h0, mul_zero]
    set R : ℝ := ‖T.comp K.subtypeL‖
    have hR_nn : 0 ≤ R := norm_nonneg (T.comp K.subtypeL)
    have happrox_k : approxNum T k ≤ R := by
      let F : H →L[ℂ] H := T.comp V.starProjection
      have hF_le : LinearMap.range F.toLinearMap ≤ Submodule.map T.toLinearMap V := by
        rintro _ ⟨x, rfl⟩
        exact ⟨V.starProjection x, V.starProjection_apply_mem x, rfl⟩
      have hF_fd : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) :=
        finiteDimensional_of_le hF_le
      have hV_rk : Module.finrank ℂ V ≤ k := by
        let g : (Fin k → ℂ) →ₗ[ℂ] H :=
          { toFun := fun v => ∑ i : Fin k, v i • P.e i
            map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun a v => by simp [Finset.smul_sum, smul_smul] }
        have hle : V ≤ LinearMap.range g := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          refine ⟨fun j => if j = i then (1 : ℂ) else 0, ?_⟩
          change ∑ j : Fin k, (if j = i then (1 : ℂ) else 0) • P.e j = P.e i
          simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        have : FiniteDimensional ℂ (LinearMap.range g) := Module.Finite.range g
        calc Module.finrank ℂ V
            ≤ Module.finrank ℂ (LinearMap.range g) := Submodule.finrank_mono hle
          _ ≤ Module.finrank ℂ (Fin k → ℂ) := LinearMap.finrank_range_le g
          _ = k := by simp
      have hF_rk : Module.finrank ℂ (LinearMap.range F.toLinearMap) ≤ k :=
        (Submodule.finrank_mono hF_le).trans ((Submodule.finrank_map_le _ _).trans hV_rk)
      have hnorm : ‖T - F‖ ≤ R := by
        refine ContinuousLinearMap.opNorm_le_bound (T - F) hR_nn fun x => ?_
        have hqK : x - V.starProjection x ∈ K := Submodule.sub_starProjection_mem_orthogonal x
        have hsub : (T - F) x = T (x - V.starProjection x) := by
          simp [F, map_sub]
        have hqle : ‖x - V.starProjection x‖ ≤ ‖x‖ := by
          have horth : @inner ℂ H _ (V.starProjection x) (x - V.starProjection x) = 0 :=
            (Submodule.mem_orthogonal V _).mp hqK (V.starProjection x) (V.starProjection_apply_mem x)
          have hpyth : ‖x‖ ^ 2 = ‖V.starProjection x‖ ^ 2 + ‖x - V.starProjection x‖ ^ 2 := by
            have h := norm_add_sq (𝕜 := ℂ) (V.starProjection x) (x - V.starProjection x)
            rw [add_sub_cancel, horth, map_zero, mul_zero, add_zero] at h
            exact h
          nlinarith [norm_nonneg (V.starProjection x), norm_nonneg (x - V.starProjection x),
            norm_nonneg x]
        rw [hsub]
        calc ‖T (x - V.starProjection x)‖
            ≤ R * ‖x - V.starProjection x‖ := (T.comp K.subtypeL).le_opNorm ⟨_, hqK⟩
          _ ≤ R * ‖x‖ := mul_le_mul_of_nonneg_left hqle hR_nn
      exact (approxNum_le_of_finrank T F k hF_fd hF_rk).trans hnorm
    have hex_last : ∃ e_last : H, e_last ∈ K ∧ (0 < R → ‖e_last‖ = 1) ∧
        S e_last = ((R ^ 2 : ℝ) : ℂ) • e_last ∧ ‖T e_last‖ = R := by
      by_cases hR : 0 < R
      · obtain ⟨e_last, heK, hen, hSe, hTe⟩ := rayleigh_maximizer hT K hK_closed hK_inv hR
        exact ⟨e_last, heK, fun _ => hen, hSe, hTe⟩
      · have hR0 : R = 0 := le_antisymm (not_lt.mp hR) hR_nn
        exact ⟨0, K.zero_mem, fun h => (hR h).elim, by simp [hR0], by simp [hR0]⟩
    obtain ⟨e_last, heK, he_n, he_eig, he_Tn⟩ := hex_last
    refine ⟨⟨Fin.snoc P.e e_last, Fin.snoc P.s R, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hR_nn
      · simpa using P.hs_nonneg j
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hij; exact (hij rfl).elim
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [inner_eq_zero_symm]
          exact (Submodule.mem_orthogonal V e_last).mp heK (P.e j') (Submodule.subset_span ⟨j', rfl⟩)
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact (Submodule.mem_orthogonal V e_last).mp heK (P.e i') (Submodule.subset_span ⟨i', rfl⟩)
        · intro hij
          simp only [Fin.snoc_castSucc]
          exact P.he_orth i' j' (fun h => hij (congrArg Fin.castSucc h))
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi; simp only [Fin.snoc_last] at hi ⊢; exact he_n hi
      · intro hi; simp only [Fin.snoc_castSucc] at hi ⊢; exact P.he_norm j hi
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact he_eig
      · simp only [Fin.snoc_castSucc]; exact P.he_eig j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact he_Tn
      · simp only [Fin.snoc_castSucc]; exact P.he_Tnorm j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using happrox_k
      · simpa using P.happrox j

/-- Every trace-class operator has summable approximation numbers. -/
theorem summable_approxNum_of_isTraceClass {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    Summable (approxNum T) := by
  rcases hT with ⟨a, u, v, ha, hu, hv, hrep⟩
  have hT' : IsTraceClass T := ⟨a, u, v, ha, hu, hv, hrep⟩
  refine summable_of_sum_range_le (c := ∑' m, ‖a m‖) (fun k => approxNum_nonneg T k) fun N => ?_
  obtain ⟨P⟩ := exists_singularPrefix hT' N
  let I : Finset (Fin N) := Finset.univ.filter fun i => 0 < P.s i
  have hsum_le : ∑ k ∈ Finset.range N, approxNum T k ≤ ∑ i ∈ I, P.s i := by
    rw [← Fin.sum_univ_eq_sum_range (approxNum T) N]
    calc ∑ i : Fin N, approxNum T i.val
        ≤ ∑ i : Fin N, P.s i := Finset.sum_le_sum fun i _ => P.happrox i
      _ = ∑ i ∈ I, P.s i := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          exact le_antisymm hi (P.hs_nonneg i)
  refine hsum_le.trans ?_
  let e' : I → H := fun i => P.e i.1
  let w' : I → H := fun i => (((P.s i.1 : ℂ)⁻¹)) • T (P.e i.1)
  have he'_orth : Orthonormal ℂ e' := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < P.s i.1 := (Finset.mem_filter.mp i.2).2
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K, P.he_norm i.1 hpos]
      simp
    · rw [if_neg hij]
      exact P.he_orth i.1 j.1 (fun h => hij (Subtype.ext h))
  have hw'_orth : Orthonormal ℂ w' := by
    rw [orthonormal_iff_ite]
    intro i j
    have hsi : 0 < P.s i.1 := (Finset.mem_filter.mp i.2).2
    have hsj : 0 < P.s j.1 := (Finset.mem_filter.mp j.2).2
    dsimp [w']
    rw [inner_smul_left, inner_smul_right]
    have hconj : starRingEnd ℂ ((P.s i.1 : ℂ)⁻¹) = (P.s i.1 : ℂ)⁻¹ := by simp
    rw [hconj]
    have hTT : @inner ℂ H _ (T (P.e i.1)) (T (P.e j.1)) =
        ((P.s j.1 ^ 2 : ℝ) : ℂ) * @inner ℂ H _ (P.e i.1) (P.e j.1) := by
      have h1 : @inner ℂ H _ (T (P.e i.1)) (T (P.e j.1)) =
          @inner ℂ H _ (P.e i.1) ((T.adjoint ∘L T) (P.e j.1)) := by
        simpa using (ContinuousLinearMap.adjoint_inner_right T (P.e i.1) (T (P.e j.1))).symm
      rw [h1, P.he_eig j.1, inner_smul_right]
    rw [hTT]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K, P.he_norm i.1 hsi]
      have hne : (P.s i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsi.ne'
      change (P.s i.1 : ℂ)⁻¹ * ((P.s i.1 : ℂ)⁻¹ * (((P.s i.1 ^ 2 : ℝ) : ℂ) * (1 : ℂ) ^ 2)) = 1
      rw [Complex.ofReal_pow, one_pow, mul_one]
      field_simp [hne]
    · rw [if_neg hij, P.he_orth i.1 j.1 (fun h => hij (Subtype.ext h))]
      simp
  have hterm : ∀ i : I,
      P.s i.1 = ∑' m, (a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)).re := by
    intro i
    have hsi : 0 < P.s i.1 := (Finset.mem_filter.mp i.2).2
    have hne : (P.s i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsi.ne'
    have hval : (P.s i.1 : ℂ) = @inner ℂ H _ (w' i) (T (e' i)) := by
      dsimp [w', e']
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K, P.he_Tnorm i.1]
      simp only [map_inv₀, Complex.conj_ofReal]
      change (P.s i.1 : ℂ) = (P.s i.1 : ℂ)⁻¹ * (P.s i.1 : ℂ) ^ 2
      field_simp [hne]
    have hs_vec : Summable (fun m => (a m * @inner ℂ H _ (u m) (e' i)) • v m) :=
      traceClass_term_summable' ha hu hv (e' i)
    have hfun_eq : (fun m => (innerSL ℂ (w' i)) ((a m * @inner ℂ H _ (u m) (e' i)) • v m)) =
        fun m => a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m) := by
      ext m
      change @inner ℂ H _ (w' i) ((a m * @inner ℂ H _ (u m) (e' i)) • v m) = _
      rw [inner_smul_right, mul_assoc]
    have htsum_C : @inner ℂ H _ (w' i) (T (e' i)) =
        ∑' m, a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m) := by
      rw [hrep (e' i)]
      have hmap := (innerSL ℂ (w' i)).map_tsum hs_vec
      rw [hfun_eq] at hmap
      exact hmap
    have hs_C : Summable (fun m => a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)) := by
      rw [← hfun_eq]
      exact (innerSL ℂ (w' i)).summable hs_vec
    have hre := Complex.reCLM.map_tsum hs_C
    calc P.s i.1 = (P.s i.1 : ℂ).re := (Complex.ofReal_re _).symm
      _ = (@inner ℂ H _ (w' i) (T (e' i))).re := by rw [hval]
      _ = Complex.reCLM (∑' m, a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)) := by
          rw [htsum_C]; rfl
      _ = ∑' m, (a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)).re := hre
  have hsumm : ∀ i : I,
      Summable (fun m => (a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)).re) := by
    intro i
    have hs_vec := traceClass_term_summable' ha hu hv (e' i)
    have hfun_eq : (fun m => (innerSL ℂ (w' i)) ((a m * @inner ℂ H _ (u m) (e' i)) • v m)) =
        fun m => a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m) := by
      ext m
      change @inner ℂ H _ (w' i) ((a m * @inner ℂ H _ (u m) (e' i)) • v m) = _
      rw [inner_smul_right, mul_assoc]
    have hs_C : Summable (fun m => a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)) := by
      rw [← hfun_eq]
      exact (innerSL ℂ (w' i)).summable hs_vec
    exact Complex.reCLM.summable hs_C
  have hsum_eq : ∑ i ∈ I, P.s i =
      ∑' m, ∑ i : I, (a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)).re := by
    rw [← Finset.sum_coe_sort I (fun i => P.s i)]
    have h1 : ∑ i : I, P.s i.1 =
        ∑ i : I, ∑' m, (a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)).re :=
      Finset.sum_congr rfl fun i _ => hterm i
    rw [h1]
    exact (Summable.tsum_finsetSum fun i _ => hsumm i).symm
  rw [hsum_eq]
  have hterm_le : ∀ m : ℕ,
      ∑ i : I, (a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)).re ≤ ‖a m‖ := by
    intro m
    have hcs_sq : (∑ i : I, ‖@inner ℂ H _ (u m) (e' i)‖ * ‖@inner ℂ H _ (w' i) (v m)‖) ^ 2 ≤ 1 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : I => ‖@inner ℂ H _ (u m) (e' i)‖)
        (fun i : I => ‖@inner ℂ H _ (w' i) (v m)‖)
      have hb1 : ∑ i : I, ‖@inner ℂ H _ (u m) (e' i)‖ ^ 2 ≤ 1 := by
        have hsym : ∀ i : I, ‖@inner ℂ H _ (u m) (e' i)‖ ^ 2 = ‖@inner ℂ H _ (e' i) (u m)‖ ^ 2 :=
          fun i => by rw [norm_inner_symm]
        simp_rw [hsym]
        calc ∑ i : I, ‖@inner ℂ H _ (e' i) (u m)‖ ^ 2
            ≤ ‖u m‖ ^ 2 := he'_orth.sum_inner_products_le (u m)
          _ ≤ 1 ^ 2 := by nlinarith [hu m, norm_nonneg (u m)]
          _ = 1 := one_pow 2
      have hb2 : ∑ i : I, ‖@inner ℂ H _ (w' i) (v m)‖ ^ 2 ≤ 1 := by
        calc ∑ i : I, ‖@inner ℂ H _ (w' i) (v m)‖ ^ 2
            ≤ ‖v m‖ ^ 2 := hw'_orth.sum_inner_products_le (v m)
          _ ≤ 1 ^ 2 := by nlinarith [hv m, norm_nonneg (v m)]
          _ = 1 := one_pow 2
      have hnn1 : 0 ≤ ∑ i : I, ‖@inner ℂ H _ (u m) (e' i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ i : I, ‖@inner ℂ H _ (w' i) (v m)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hcs : ∑ i : I, ‖@inner ℂ H _ (u m) (e' i)‖ * ‖@inner ℂ H _ (w' i) (v m)‖ ≤ 1 := by
      have hnn : 0 ≤ ∑ i : I, ‖@inner ℂ H _ (u m) (e' i)‖ * ‖@inner ℂ H _ (w' i) (v m)‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    calc ∑ i : I, (a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)).re
        ≤ ∑ i : I, ‖a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)‖ :=
          Finset.sum_le_sum fun i _ => Complex.re_le_norm _
      _ = ‖a m‖ * ∑ i : I, ‖@inner ℂ H _ (u m) (e' i)‖ * ‖@inner ℂ H _ (w' i) (v m)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_mul, mul_assoc]
      _ ≤ ‖a m‖ * 1 := mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
      _ = ‖a m‖ := mul_one _
  have hsumm_lhs : Summable (fun m =>
      ∑ i : I, (a m * @inner ℂ H _ (u m) (e' i) * @inner ℂ H _ (w' i) (v m)).re) :=
    summable_sum fun i _ => hsumm i
  exact hsumm_lhs.tsum_le_tsum hterm_le ha

/-! ### Part 3: Schatten-1/2 subspace contains all commutators of trace-class operators -/

private lemma inSchattenHalf_mul_of_traceClass {A B : H →L[ℂ] H}
    (hA : IsTraceClass A) (hB : IsTraceClass B) :
    InSchattenHalf (A * B) := by
  have hsA : Summable (approxNum A) := summable_approxNum_of_isTraceClass hA
  have hsB : Summable (approxNum B) := summable_approxNum_of_isTraceClass hB
  have hhalf : Summable (fun n => (approxNum A n + approxNum B n) / 2) :=
    (hsA.add hsB).div_const 2
  have heven : Summable (fun n => Real.sqrt (approxNum (A * B) (2 * n))) := by
    refine hhalf.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) fun n => ?_
    have hmul : approxNum (A * B) (2 * n) ≤ approxNum A n * approxNum B n := by
      simpa [two_mul] using approxNum_mul_le A B n n
    exact (Real.sqrt_le_sqrt hmul).trans
      (sqrt_mul_le_half_add (approxNum_nonneg A n) (approxNum_nonneg B n))
  have hodd : Summable (fun n => Real.sqrt (approxNum (A * B) (2 * n + 1))) := by
    refine heven.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) fun n =>
      Real.sqrt_le_sqrt (approxNum_antitone (A * B) (Nat.le_succ _))
  exact Summable.even_add_odd heven hodd

/-- The Schatten-1/2 subspace of `TraceClass H`. -/
def schattenHalfSubmodule (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Submodule ℂ (TraceClass H) where
  carrier := { T : TraceClass H | InSchattenHalf T.1 }
  zero_mem' := inSchattenHalf_zero
  add_mem' := fun h₁ h₂ => inSchattenHalf_add h₁ h₂
  smul_mem' := fun c _ hT => inSchattenHalf_smul c hT

/-- Every algebraic commutator of trace-class operators lies in the Schatten-1/2 subspace. -/
theorem commSubspace_le_schattenHalf :
    commSubspace H ≤ schattenHalfSubmodule H := by
  rw [commSubspace, Submodule.span_le]
  rintro C ⟨A, B, rfl⟩
  have hAB : InSchattenHalf (A.1 * B.1) := inSchattenHalf_mul_of_traceClass A.2 B.2
  have hBA : InSchattenHalf (B.1 * A.1) := inSchattenHalf_mul_of_traceClass B.2 A.2
  have hneg : InSchattenHalf ((-1 : ℂ) • (B.1 * A.1)) := inSchattenHalf_smul (-1 : ℂ) hBA
  have hsub : (A * B - B * A : TraceClass H).1 = A.1 * B.1 + (-1 : ℂ) • (B.1 * A.1) := by
    change A.1 * B.1 - B.1 * A.1 = A.1 * B.1 + (-1 : ℂ) • (B.1 * A.1)
    simp [sub_eq_add_neg]
  change InSchattenHalf (A * B - B * A : TraceClass H).1
  rw [hsub]
  exact inSchattenHalf_add hAB hneg

end GeneralHilbert

/-! ### Part 4: Two linearly independent diagonal classes in `HH₀(L₁(ℓ²))` -/

section ConcreteL2

/-- The concrete separable infinite-dimensional complex Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev l2 : Type := lp (fun _ : ℕ => ℂ) 2

private lemma two_pos_ennreal : (0 : ENNReal) < 2 := by norm_num

private lemma memℓp_mul_bounded {w : ℕ → ℂ} {C : ℝ} (hw : ∀ n, ‖w n‖ ≤ C)
    (x : l2) : Memℓp (fun n => w n * x n) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hx : Summable (fun n => ‖x n‖ ^ (2 : ℝ)) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
  refine (hx.mul_left (C ^ (2 : ℝ))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) (hw n) (by norm_num)) (by positivity)

/-- Bounded diagonal operator `x ↦ (w n * x n)` on `ℓ²(ℕ, ℂ)`. -/
noncomputable def diagOp (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C) :
    l2 →L[ℂ] l2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => w n * x n, memℓp_mul_bounded hw x⟩
      map_add' := fun x y => by
        ext n
        change w n * (x n + y n) = w n * x n + w n * y n
        exact mul_add _ _ _
      map_smul' := fun c x => by
        ext n
        change w n * (c * x n) = c * (w n * x n)
        ring }
    C
    (fun x => by
      have hx2 : Summable (fun n => ‖x n‖ ^ (2 : ℝ)) :=
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
      have hwx2 : Summable (fun n => ‖w n * x n‖ ^ (2 : ℝ)) :=
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp
          (memℓp_mul_bounded hw x)
      have htsum : ∑' n, ‖w n * x n‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * ∑' n, ‖x n‖ ^ (2 : ℝ) := by
        rw [← tsum_mul_left]
        refine hwx2.tsum_le_tsum (fun n => ?_) (hx2.mul_left _)
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hw n) (by norm_num)) (by positivity)
      have hnorm_x : ‖x‖ = (∑' n, ‖x n‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
        simpa using lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
      have hnorm_wx : ‖(⟨fun n => w n * x n, memℓp_mul_bounded hw x⟩ : l2)‖ =
          (∑' n, ‖w n * x n‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
        simpa using lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          ⟨fun n => w n * x n, memℓp_mul_bounded hw x⟩
      change ‖(⟨fun n => w n * x n, memℓp_mul_bounded hw x⟩ : l2)‖ ≤ C * ‖x‖
      rw [hnorm_wx, hnorm_x]
      have hsum_nn : 0 ≤ ∑' n, ‖x n‖ ^ (2 : ℝ) := tsum_nonneg fun _ => by positivity
      calc (∑' n, ‖w n * x n‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹)
          ≤ (C ^ (2 : ℝ) * ∑' n, ‖x n‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) :=
            Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) htsum (by norm_num)
        _ = (C ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) * (∑' n, ‖x n‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) :=
            Real.mul_rpow (by positivity) hsum_nn
        _ = C * (∑' n, ‖x n‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
            rw [← Real.rpow_mul hC]; norm_num)

private lemma diagOp_apply (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (x : l2) (n : ℕ) :
    diagOp w C hC hw x n = w n * x n := rfl

private lemma diagOp_single (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (n : ℕ) :
    diagOp w C hC hw (lp.single 2 n (1 : ℂ)) = w n • lp.single 2 n (1 : ℂ) := by
  ext m
  rw [diagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [Pi.single_eq_of_ne hmn]

/-- Coordinate evaluation `x ↦ x j` as a continuous linear functional on `ℓ²(ℕ, ℂ)`. -/
private noncomputable def evalCLM (j : ℕ) : l2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      change ‖x j‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (show (2 : ENNReal) ≠ 0 by norm_num) x j)

/-- A diagonal operator with summable weights is trace-class. -/
private lemma isTraceClass_diagOp {w : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (hsum : Summable (fun n => ‖w n‖)) :
    IsTraceClass (diagOp w C hC hw) := by
  let u : ℕ → l2 := fun n => lp.single 2 n (1 : ℂ)
  have hu : ∀ n, ‖u n‖ ≤ 1 := fun n => by
    dsimp [u]; rw [lp.norm_single two_pos_ennreal]; simp
  refine ⟨w, u, u, hsum, hu, hu, fun x => ?_⟩
  have hts : Summable (fun n => (w n * @inner ℂ l2 _ (u n) x) • u n) :=
    traceClass_term_summable' hsum hu hu x
  ext j
  have hmap := (evalCLM j).map_tsum hts
  change w j * x j = evalCLM j (∑' n, (w n * @inner ℂ l2 _ (u n) x) • u n)
  rw [hmap]
  have hterm : (fun n => evalCLM j ((w n * @inner ℂ l2 _ (u n) x) • u n)) =
      fun n => if j = n then w n * x n else 0 := by
    ext n
    change (w n * @inner ℂ l2 _ (u n) x) * (u n) j = _
    dsimp only [u]
    rw [lp.inner_single_left]
    simp only [RCLike.inner_apply, map_one, mul_one]
    by_cases hjn : j = n
    · subst hjn; simp
    · simp [hjn]
  rw [hterm, tsum_ite_eq']

/-- General singular-value lower bound for a diagonal operator on a `(k + 1)`-element
index set. -/
private lemma approxNum_diagOp_ge {w : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (idx : ℕ → ℕ) (hidx : Function.Injective idx) (k : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hlower : ∀ j : Fin (k + 1), c ≤ ‖w (idx j.val)‖) :
    c ≤ approxNum (diagOp w C hC hw) k := by
  let T : l2 →L[ℂ] l2 := diagOp w C hC hw
  let e : Fin (k + 1) → l2 := fun j => lp.single 2 (idx j.val) (1 : ℂ)
  have he_orth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp [e]
    rw [lp.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : idx i.val ≠ idx j.val := fun h => hij (Fin.ext (hidx h))
      simp [Pi.single_eq_of_ne hne, hij]
  have hnorm_sum_sq : ∀ f : Fin (k + 1) → ℂ,
      ‖∑ j : Fin (k + 1), f j • e j‖ ^ 2 = ∑ j : Fin (k + 1), ‖f j‖ ^ 2 := by
    intro f
    have h1 := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (∑ j : Fin (k + 1), f j • e j)
    rw [h1, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he_orth]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : starRingEnd ℂ (f j) * f j = (‖f j‖ ^ 2 : ℝ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this]
    exact Complex.ofReal_re (‖f j‖ ^ 2)
  refine le_csInf (approxSet_nonempty T k) ?_
  rintro _ ⟨F, hfd, hrk, rfl⟩
  have : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := hfd
  let ι : (Fin (k + 1) → ℂ) →ₗ[ℂ] l2 :=
    { toFun := fun v => ∑ j : Fin (k + 1), v j • e j
      map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.smul_sum, smul_smul] }
  let L : (Fin (k + 1) → ℂ) →ₗ[ℂ] LinearMap.range F.toLinearMap :=
    { toFun := fun v => ⟨F (ι v), ⟨ι v, rfl⟩⟩
      map_add' := fun v₁ v₂ => by ext; simp [map_add]
      map_smul' := fun a v => by ext; simp [map_smul] }
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker L) := by
    have hrk_add := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℂ (Fin (k + 1) → ℂ) = k + 1 := by simp
    have hrng : Module.finrank ℂ (LinearMap.range L) ≤ k :=
      (Submodule.finrank_le _).trans hrk
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hF0 : F (ι v) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv_ker)
  have hι_sq : ‖ι v‖ ^ 2 = ∑ j : Fin (k + 1), ‖v j‖ ^ 2 := hnorm_sum_sq v
  have hv_norm_pos : 0 < ‖ι v‖ := by
    by_contra hle
    have h0 : ‖ι v‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hι_sq
    have hall : ∀ j : Fin (k + 1), v j = 0 := by
      intro j
      have hle_j : ‖v j‖ ^ 2 ≤ ∑ i : Fin (k + 1), ‖v i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin (k + 1) => ‖v i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hsq0 : ‖v j‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact hv_ne (funext hall)
  have hTι : T (ι v) = ∑ j : Fin (k + 1), (w (idx j.val) * v j) • e j := by
    dsimp [ι]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, diagOp_single, smul_smul, mul_comm]
  have hTι_sq : c ^ 2 * ‖ι v‖ ^ 2 ≤ ‖T (ι v)‖ ^ 2 := by
    rw [hTι, hnorm_sum_sq, hι_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hc (hlower j) 2) (sq_nonneg _)
  have hTι_le : c * ‖ι v‖ ≤ ‖T (ι v)‖ := by
    nlinarith [norm_nonneg (T (ι v)), mul_nonneg hc hv_norm_pos.le]
  have hsub : (T - F) (ι v) = T (ι v) := by simp [hF0]
  have hop : c * ‖ι v‖ ≤ ‖T - F‖ * ‖ι v‖ := by
    calc c * ‖ι v‖ ≤ ‖T (ι v)‖ := hTι_le
      _ = ‖(T - F) (ι v)‖ := by rw [hsub]
      _ ≤ ‖T - F‖ * ‖ι v‖ := (T - F).le_opNorm (ι v)
  exact le_of_mul_le_mul_right hop hv_norm_pos

/-- The reference sequence `d k = (k + 1)^(-3/2)`. -/
noncomputable def dSeq (k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹

private lemma dSeq_pos (k : ℕ) : 0 < dSeq k := by
  dsimp [dSeq]; positivity

private lemma dSeq_le_one (k : ℕ) : dSeq k ≤ 1 := by
  dsimp [dSeq]
  rw [inv_le_one₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  exact Real.one_le_rpow h1 (by norm_num)

private lemma dSeq_antitone : Antitone dSeq := by
  intro a b hab
  dsimp [dSeq]
  refine inv_anti₀ (by positivity) ?_
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    (by norm_num)

private lemma summable_dSeq : Summable dSeq := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  exact (summable_nat_add_iff 1).mpr h

private noncomputable def wEven (n : ℕ) : ℂ :=
  if n % 2 = 0 then (dSeq (n / 2) : ℂ) else 0

private noncomputable def wOdd (n : ℕ) : ℂ :=
  if n % 2 = 1 then (dSeq (n / 2) : ℂ) else 0

private lemma wEven_norm_le (n : ℕ) : ‖wEven n‖ ≤ 1 := by
  dsimp [wEven]; split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (dSeq_pos _).le]; exact dSeq_le_one _
  · simp

private lemma wOdd_norm_le (n : ℕ) : ‖wOdd n‖ ≤ 1 := by
  dsimp [wOdd]; split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (dSeq_pos _).le]; exact dSeq_le_one _
  · simp

private lemma summable_wEven : Summable (fun n => ‖wEven n‖) := by
  refine Summable.even_add_odd ?_ ?_
  · have : (fun k => ‖wEven (2 * k)‖) = dSeq := by
      ext k
      simp [wEven, Nat.mul_div_right _ (by norm_num : 0 < 2),
        Real.norm_of_nonneg (dSeq_pos k).le]
    rw [this]; exact summable_dSeq
  · have : (fun k => ‖wEven (2 * k + 1)‖) = fun _ => 0 := by
      ext k; simp [wEven]
    rw [this]; exact summable_zero

private lemma summable_wOdd : Summable (fun n => ‖wOdd n‖) := by
  refine Summable.even_add_odd ?_ ?_
  · have : (fun k => ‖wOdd (2 * k)‖) = fun _ => 0 := by
      ext k; simp [wOdd]
    rw [this]; exact summable_zero
  · have : (fun k => ‖wOdd (2 * k + 1)‖) = dSeq := by
      ext k
      have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [wOdd, h1, h2, Real.norm_of_nonneg (dSeq_pos k).le]
    rw [this]; exact summable_dSeq

/-- Trace-class diagonal operator supported on even coordinates. -/
noncomputable def E0 : TraceClass l2 :=
  ⟨diagOp wEven 1 zero_le_one wEven_norm_le, isTraceClass_diagOp zero_le_one wEven_norm_le summable_wEven⟩

/-- Trace-class diagonal operator supported on odd coordinates. -/
noncomputable def E1 : TraceClass l2 :=
  ⟨diagOp wOdd 1 zero_le_one wOdd_norm_le, isTraceClass_diagOp zero_le_one wOdd_norm_le summable_wOdd⟩

private lemma not_summable_sqrt_dSeq : ¬ Summable (fun k => Real.sqrt (dSeq k)) := by
  intro hs
  have heq : (fun k => Real.sqrt (dSeq k)) = fun k => (((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
    ext k
    dsimp [dSeq]
    rw [Real.sqrt_eq_rpow, Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  rw [heq] at hs
  have hshift : Summable (fun n : ℕ => ((n : ℝ) ^ ((3 : ℝ) / 4))⁻¹) :=
    (summable_nat_add_iff 1).mp hs
  have hgt : (1 : ℝ) < (3 : ℝ) / 4 := Real.summable_nat_rpow_inv.mp hshift
  norm_num at hgt

private lemma traceClass_coe_linear_comb (α β : ℂ) (X Y : TraceClass l2) :
    (α • X + β • Y : TraceClass l2).1 = α • X.1 + β • Y.1 := rfl

private lemma linear_comb_in_commSubspace_eq_zero (α β : ℂ)
    (hmem : α • E0 + β • E1 ∈ commSubspace l2) : α = 0 ∧ β = 0 := by
  have hhalf : InSchattenHalf (α • E0 + β • E1 : TraceClass l2).1 :=
    commSubspace_le_schattenHalf hmem
  rw [traceClass_coe_linear_comb] at hhalf
  let w : ℕ → ℂ := fun n => α * wEven n + β * wOdd n
  let C : ℝ := ‖α‖ + ‖β‖
  have hC : 0 ≤ C := add_nonneg (norm_nonneg α) (norm_nonneg β)
  have hw : ∀ n, ‖w n‖ ≤ C := fun n => by
    dsimp [w, C]
    calc ‖α * wEven n + β * wOdd n‖
        ≤ ‖α * wEven n‖ + ‖β * wOdd n‖ := norm_add_le _ _
      _ = ‖α‖ * ‖wEven n‖ + ‖β‖ * ‖wOdd n‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖α‖ * 1 + ‖β‖ * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (wEven_norm_le n) (norm_nonneg α))
            (mul_le_mul_of_nonneg_left (wOdd_norm_le n) (norm_nonneg β))
      _ = ‖α‖ + ‖β‖ := by ring
  have hEq : α • E0.1 + β • E1.1 = diagOp w C hC hw := by
    ext x n
    change α * E0.1 x n + β * E1.1 x n = w n * x n
    simp only [E0, E1, diagOp_apply, w]
    ring
  rw [hEq] at hhalf
  constructor
  · by_contra hα
    have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    have hlow : ∀ k : ℕ, ‖α‖ * dSeq k ≤ approxNum (diagOp w C hC hw) k := by
      intro k
      refine approxNum_diagOp_ge hC hw (fun j => 2 * j) (fun a b h => by dsimp only at h; omega) k
        (‖α‖ * dSeq k) (mul_nonneg hαpos.le (dSeq_pos k).le) fun j => ?_
      have h0 : (2 * j.val) % 2 = 0 := by omega
      have hdiv : (2 * j.val) / 2 = j.val := by omega
      have hwj : w (2 * j.val) = α * (dSeq j.val : ℂ) := by
        simp [w, wEven, wOdd, h0, hdiv]
      rw [hwj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dSeq_pos _).le]
      exact mul_le_mul_of_nonneg_left (dSeq_antitone (Nat.lt_succ_iff.mp j.2)) hαpos.le
    have hs : Summable (fun k => Real.sqrt ‖α‖ * Real.sqrt (dSeq k)) := by
      refine hhalf.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
      rw [← Real.sqrt_mul hαpos.le]
      exact Real.sqrt_le_sqrt (hlow k)
    have hs' : Summable (fun k => Real.sqrt (dSeq k)) := by
      have hpos : 0 < Real.sqrt ‖α‖ := Real.sqrt_pos.mpr hαpos
      simpa [inv_mul_cancel_left₀ hpos.ne'] using hs.mul_left (Real.sqrt ‖α‖)⁻¹
    exact not_summable_sqrt_dSeq hs'
  · by_contra hβ
    have hβpos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
    have hlow : ∀ k : ℕ, ‖β‖ * dSeq k ≤ approxNum (diagOp w C hC hw) k := by
      intro k
      refine approxNum_diagOp_ge hC hw (fun j => 2 * j + 1) (fun a b h => by dsimp only at h; omega) k
        (‖β‖ * dSeq k) (mul_nonneg hβpos.le (dSeq_pos k).le) fun j => ?_
      have h1 : (2 * j.val + 1) % 2 = 1 := by omega
      have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
      have hwj : w (2 * j.val + 1) = β * (dSeq j.val : ℂ) := by
        simp [w, wEven, wOdd, h1, hdiv]
      rw [hwj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dSeq_pos _).le]
      exact mul_le_mul_of_nonneg_left (dSeq_antitone (Nat.lt_succ_iff.mp j.2)) hβpos.le
    have hs : Summable (fun k => Real.sqrt ‖β‖ * Real.sqrt (dSeq k)) := by
      refine hhalf.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
      rw [← Real.sqrt_mul hβpos.le]
      exact Real.sqrt_le_sqrt (hlow k)
    have hs' : Summable (fun k => Real.sqrt (dSeq k)) := by
      have hpos : 0 < Real.sqrt ‖β‖ := Real.sqrt_pos.mpr hβpos
      simpa [inv_mul_cancel_left₀ hpos.ne'] using hs.mul_left (Real.sqrt ‖β‖)⁻¹
    exact not_summable_sqrt_dSeq hs'

end ConcreteL2

end OMA.Mo490841Proof

/-- Disproof of `OMA.S_mo_490841.main`: `HH₀(L₁(ℓ²))` has dimension at least 2 over `ℂ`,
so it is not isomorphic to `ℂ`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490841.main) := by
  intro hmain
  open OMA.S_mo_490841 OMA.Mo490841Proof in
  have hb : HilbertBasis ℕ ℂ l2 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ l2)
  obtain ⟨e⟩ := hmain l2 hb
  let q0 : HH0 l2 := Submodule.Quotient.mk E0
  let q1 : HH0 l2 := Submodule.Quotient.mk E1
  by_cases h0 : e q0 = 0
  · have hq0 : q0 = 0 := e.injective (by simpa using h0)
    have hmem : (1 : ℂ) • E0 + (0 : ℂ) • E1 ∈ commSubspace l2 := by
      simpa [q0, Submodule.Quotient.mk_eq_zero] using hq0
    exact one_ne_zero (linear_comb_in_commSubspace_eq_zero 1 0 hmem).1
  · let α : ℂ := e q1
    let β : ℂ := -(e q0)
    have hcomb : e (α • q0 + β • q1) = 0 := by
      rw [map_add, map_smul, map_smul]
      dsimp [α, β]
      ring
    have hq : α • q0 + β • q1 = 0 := e.injective (by simpa using hcomb)
    have hmem : α • E0 + β • E1 ∈ commSubspace l2 := by
      have : Submodule.Quotient.mk (p := commSubspace l2) (α • E0 + β • E1) = 0 := by
        simpa [q0, q1] using hq
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    have hβ0 : β = 0 := (linear_comb_in_commSubspace_eq_zero α β hmem).2
    exact h0 (neg_eq_zero.mp hβ0)
