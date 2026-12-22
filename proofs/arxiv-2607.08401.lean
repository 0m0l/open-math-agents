import OMAStatements.S_arxiv_2607_08401
open OMA.S_arxiv_2607_08401
open MeasureTheory Filter Set
open scoped ENNReal Topology

-- The top differentiability order makes every test function real analytic.
-- Compact support then forces it to vanish, so the weak derivative identities are vacuous.
lemma oma_analytic_test_zero {f : ℝ → ℝ} (h : ContDiff ℝ ⊤ f)
    (hc : HasCompactSupport f) : f = 0 := by
  obtain ⟨b, hb⟩ := hc.isCompact.bddAbove
  have hn : b + 1 ∉ tsupport f := fun hm => (not_le_of_gt (by linarith : b < b + 1)) (hb hm)
  have he : f =ᶠ[𝓝 (b + 1)] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  have ha : AnalyticOnNhd ℝ f univ := h.analyticOnNhd
  exact funext fun x => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ _) he (mem_univ x)

lemma oma_weak_of_memLp {k : ℕ} (g : Fin (k + 1) → ℝ → ℝ)
    (h : ∀ j, MemLp (g j) 2 volume) : WeakDerivatives k (g 0) g := by
  refine ⟨rfl, h, ?_⟩
  intro j ψ hψ hc
  rw [oma_analytic_test_zero hψ hc]
  simp

lemma oma_mul_deriv {w v : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hw : ContDiff ℝ ⊤ w) (hper : Function.Periodic w p)
    (hv : MemLp v 2 volume) :
    MemLp (fun x => -(v x * deriv w x)) 2 volume := by
  have ha : AnalyticOnNhd ℝ w univ := hw.analyticOnNhd
  have hd (x : ℝ) : HasDerivAt w (deriv w x) x :=
    (ha x (mem_univ x)).differentiableAt.hasDerivAt
  have hc : Continuous (deriv w) :=
    continuous_iff_continuousAt.2 (fun x => (ha x (mem_univ x)).deriv.continuousAt)
  have hper' : Function.Periodic (fun x => ‖deriv w x‖) p := by
    intro x
    have hh := (hd (x + p)).comp x ((hasDerivAt_id x).add_const p)
    have he : (w ∘ fun z => id z + p) = w := funext hper
    rw [he, mul_one] at hh
    change ‖deriv w (x + p)‖ = ‖deriv w x‖
    rw [hh.deriv]
  obtain ⟨B, hB⟩ := (hper'.compact_of_continuous hp.ne' hc.norm).bddAbove
  refine ((hv.norm.const_mul B).mono' (hv.aestronglyMeasurable.mul
    hc.aestronglyMeasurable) ?_).neg
  exact Eventually.of_forall fun x => by
    change ‖v x * deriv w x‖ ≤ B * ‖v x‖
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB (mem_range_self x)) (norm_nonneg _)

lemma oma_translate_sq (f : ℝ → ℝ) (y : ℝ) :
    (∫ x, f (x - y) ^ 2) = ∫ x, f x ^ 2 := by
  simpa only [sub_eq_add_neg, Function.comp_def] using
    (measurePreserving_add_right (volume : Measure ℝ) (-y)).integral_comp
      (MeasurableEquiv.addRight (-y)).measurableEmbedding (fun x => f x ^ 2)

def oma_first {k : ℕ} (f : ℝ → ℝ) (j : Fin (k + 1)) : ℝ → ℝ :=
  if j = 0 then f else 0

lemma oma_first_memLp {k : ℕ} {f : ℝ → ℝ} (h : MemLp f 2 volume) (j : Fin (k + 1)) :
    MemLp (oma_first f j) 2 volume := by
  by_cases hj : j = 0 <;> simp [oma_first, hj, h, MemLp.zero]

lemma oma_first_norm {k : ℕ} (f : ℝ → ℝ) :
    sobolevNorm (k := k) (oma_first f) = Real.sqrt (∫ x, f x ^ 2) := by
  classical
  unfold sobolevNorm
  congr 1
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp [oma_first]
  · intro j _ hj
    simp [oma_first, hj]
  · simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08401.main := by
  intro w c ℓ a hℓ hw hper _ _ k
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro v₀ g₀ h₀
  dsimp only
  intro _
  have hv : MemLp v₀ 2 volume := h₀.1 ▸ h₀.2.1 0
  let G : Fin 4 → ℝ → ℝ := fun j =>
    if j = 0 then v₀ else if j = 3 then fun x => -(v₀ x * deriv w x) else 0
  have hG₀ : G 0 = v₀ := by simp [G]
  have hG₁ : G 1 = 0 := by
    simp [G, show (1 : Fin 4) ≠ 3 by decide]
  have hG₃ : G 3 = fun x => -(v₀ x * deriv w x) := by
    simp [G, show (3 : Fin 4) ≠ 0 by decide]
  have hG : ∀ j, MemLp (G j) 2 volume := by
    intro j
    by_cases hj : j = 0
    · simpa [hj, hG₀] using hv
    by_cases hj' : j = 3
    · simpa [hj', hG₃] using oma_mul_deriv hℓ hw hper hv
    · simp [G, hj, hj']
  refine ⟨fun _ => G, fun _ => 0, ?_, ?_, contDiff_const.contDiffOn, ?_⟩
  · change G 0 =ᵐ[volume] v₀
    rw [hG₀]
  · refine ⟨fun _ _ => oma_weak_of_memLp G hG, ?_, ?_⟩
    · intro j t ht
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 0))
    · intro t ht
      dsimp only
      simp only [hG₀, hG₁, hG₃, Pi.zero_apply, mul_zero, sub_self, zero_div, zero_sub,
        sub_zero]
      change Tendsto (fun _ : ℝ => eLpNorm (0 : ℝ → ℝ) 2 volume) _ _
      simpa only [eLpNorm_zero] using (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[Set.Ici (0 : ℝ) \ {t}] t) (𝓝 0))
  · intro t ht
    dsimp only
    let v : ℝ → ℝ := fun x => v₀ (x - c * t)
    have hv' : MemLp v 2 volume :=
      hv.comp_measurePreserving (measurePreserving_sub_right volume (c * t))
    have hz : (fun x => w (x - c * t) + G 0 (x - c * t) - w (x - c * t + 0)) = v := by
      funext x
      simp [v, hG₀]
    rw [hz]
    refine ⟨oma_first v, oma_first 0, oma_first 0, ?_, ?_, ?_, MemLp.zero, ?_⟩
    · simpa [oma_first] using
        oma_weak_of_memLp (oma_first (k := 2) v) (oma_first_memLp hv')
    · simpa [oma_first, Pi.zero_def] using
        oma_weak_of_memLp (oma_first (k := k) (0 : ℝ → ℝ)) (oma_first_memLp MemLp.zero)
    · have hdt : derivWithin (fun _ : ℝ => (0 : ℝ)) (Ici 0) t = 0 := by
        simp
      simpa [oma_first, hdt, Pi.zero_def] using
        oma_weak_of_memLp (oma_first (k := k) (0 : ℝ → ℝ)) (oma_first_memLp MemLp.zero)
    · simp only [oma_first_norm, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), integral_zero,
        Real.sqrt_zero, add_zero, zero_div, one_mul]
      unfold sobolevNorm
      apply Real.sqrt_le_sqrt
      change (∫ x, v₀ (x - c * t) ^ 2) ≤ ∑ j : Fin 3, ∫ x, g₀ j.castSucc x ^ 2
      rw [oma_translate_sq]
      have hsum := Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, g₀ j.castSucc x ^ 2)
        (fun j _ => integral_nonneg (fun x => sq_nonneg _)) (Finset.mem_univ (0 : Fin 3))
      have he : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
      simpa only [he, h₀.1] using hsum
