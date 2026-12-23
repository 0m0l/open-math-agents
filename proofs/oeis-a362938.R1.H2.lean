import OMAReductions.R_oeis_a362938_R1
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order.OrderClosed

-- Step oeis-a362938.R1.H2: hypothesis H2 of reduction oeis-a362938.R1
-- Credit: @para1lel
-- Proves Feasible (2 * t) (t / 2) for every t >= 2 via the Sloane-Theobald
-- (arXiv:2309.14866 Remark 1.6) nested crescent-chain dissection into k = t / 2
-- x-monotone pieces that reassemble by rotations and translations into an
-- x-monotone lattice-tiling polygonal monotile.

namespace OeisA362938H2

open OMA.S_oeis_a362938

-- ============================================================================
-- Section 1: General x-monotone strip regions, isometries, and segment unions
-- ============================================================================

/-- Closed x-monotone region between lower graph `D` and upper graph `U` over `[a, b]`. -/
private def strip (a b : ℝ) (D U : ℝ → ℝ) : Set ℂ :=
  {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ D z.re ≤ z.im ∧ z.im ≤ U z.re}

/-- Open x-monotone region strictly between `D` and `U` over `(a, b)`. -/
private def stripOpen (a b : ℝ) (D U : ℝ → ℝ) : Set ℂ :=
  {z : ℂ | a < z.re ∧ z.re < b ∧ D z.re < z.im ∧ z.im < U z.re}

private lemma continuous_complex_mk {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => (⟨f a, g a⟩ : ℂ)) := by
  have heq : (fun a => (⟨f a, g a⟩ : ℂ)) = fun a => (f a : ℂ) + (g a : ℂ) * Complex.I := by
    funext a; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

private lemma isClosed_strip {a b : ℝ} {D U : ℝ → ℝ} (hD : Continuous D) (hU : Continuous U) :
    IsClosed (strip a b D U) := by
  have h1 : IsClosed {z : ℂ | a ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {z : ℂ | z.re ≤ b} := isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed {z : ℂ | D z.re ≤ z.im} :=
    isClosed_le (hD.comp Complex.continuous_re) Complex.continuous_im
  have h4 : IsClosed {z : ℂ | z.im ≤ U z.re} :=
    isClosed_le Complex.continuous_im (hU.comp Complex.continuous_re)
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isOpen_stripOpen {a b : ℝ} {D U : ℝ → ℝ} (hD : Continuous D) (hU : Continuous U) :
    IsOpen (stripOpen a b D U) := by
  have h1 : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < b} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | D z.re < z.im} :=
    isOpen_lt (hD.comp Complex.continuous_re) Complex.continuous_im
  have h4 : IsOpen {z : ℂ | z.im < U z.re} :=
    isOpen_lt Complex.continuous_im (hU.comp Complex.continuous_re)
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isCompact_strip {a b : ℝ} {D U : ℝ → ℝ} (hD : Continuous D) (hU : Continuous U) :
    IsCompact (strip a b D U) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_strip hD hU) ?_
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  obtain ⟨M1, hM1⟩ := (hcomp.image hD).isBounded.subset_closedBall 0
  obtain ⟨M2, hM2⟩ := (hcomp.image hU).isBounded.subset_closedBall 0
  let R : ℝ := max (|a|) (|b|) + max (max M1 M2) 0 + 1
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨R, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : |z.re| ≤ max (|a|) (|b|) := by
    rw [abs_le]
    constructor
    · have := le_max_left (|a|) (|b|)
      have := neg_abs_le a
      linarith [hz.1]
    · have := le_max_right (|a|) (|b|)
      have := le_abs_self b
      linarith [hz.2.1]
  have hDz : |D z.re| ≤ M1 := by
    have hm := hM1 (Set.mem_image_of_mem D ⟨hz.1, hz.2.1⟩)
    simpa [Metric.mem_closedBall, dist_zero_right] using hm
  have hUz : |U z.re| ≤ M2 := by
    have hm := hM2 (Set.mem_image_of_mem U ⟨hz.1, hz.2.1⟩)
    simpa [Metric.mem_closedBall, dist_zero_right] using hm
  have him : |z.im| ≤ max M1 M2 := by
    rw [abs_le]
    have hD1 := (abs_le.mp hDz).1
    have hU2 := (abs_le.mp hUz).2
    constructor
    · linarith [hz.2.2.1, le_max_left M1 M2]
    · linarith [hz.2.2.2, le_max_right M1 M2]
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have h0 : max M1 M2 ≤ max (max M1 M2) 0 := le_max_left _ _
  linarith

private lemma interior_strip {a b : ℝ} {D U : ℝ → ℝ} (hD : Continuous D) (hU : Continuous U) :
    interior (strip a b D U) = stripOpen a b D U := by
  apply Set.Subset.antisymm
  · intro z hz
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    obtain ⟨ε, hε, hball⟩ := hz
    have hmem : ∀ w : ℂ, ‖w‖ < ε → z + w ∈ strip a b D U := by
      intro w hw
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      simpa using hw
    have h1 := hmem (⟨-(ε / 2), 0⟩ : ℂ) (by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [neg_sq, zero_pow (by decide : 2 ≠ 0),
        add_zero, Real.sqrt_sq (half_pos hε).le]; linarith)
    have h2 := hmem (⟨ε / 2, 0⟩ : ℂ) (by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [zero_pow (by decide : 2 ≠ 0),
        add_zero, Real.sqrt_sq (half_pos hε).le]; linarith)
    have h3 := hmem (⟨0, -(ε / 2)⟩ : ℂ) (by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [neg_sq, zero_pow (by decide : 2 ≠ 0),
        zero_add, Real.sqrt_sq (half_pos hε).le]; linarith)
    have h4 := hmem (⟨0, ε / 2⟩ : ℂ) (by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [zero_pow (by decide : 2 ≠ 0),
        zero_add, Real.sqrt_sq (half_pos hε).le]; linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := h1.1; simp at this; linarith
    · have := h2.2.1; simp at this; linarith
    · have := h3.2.2.1; simp at this; linarith
    · have := h4.2.2.2; simp at this; linarith
  · refine interior_maximal ?_ (isOpen_stripOpen hD hU)
    intro z hz
    exact ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩

private lemma isConnected_stripOpen {a b : ℝ} {D U : ℝ → ℝ}
    (hab : a < b) (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) :
    IsConnected (stripOpen a b D U) := by
  let φ : ℝ × ℝ → ℂ := fun p => ⟨p.1, (1 - p.2) * D p.1 + p.2 * U p.1⟩
  have hφ_cont : Continuous φ :=
    continuous_complex_mk continuous_fst
      (((continuous_const.sub continuous_snd).mul (hD.comp continuous_fst)).add
        (continuous_snd.mul (hU.comp continuous_fst)))
  have him : φ '' (Set.Ioo a b ×ˢ Set.Ioo (0 : ℝ) 1) = stripOpen a b D U := by
    ext z
    constructor
    · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
      have hlt := hDU x hx
      refine ⟨hx.1, hx.2, ?_, ?_⟩
      · simp only [φ]; nlinarith [hs.1, hs.2]
      · simp only [φ]; nlinarith [hs.1, hs.2]
    · intro hz
      have hlt : 0 < U z.re - D z.re := by linarith [hz.2.2.1, hz.2.2.2]
      let s := (z.im - D z.re) / (U z.re - D z.re)
      refine ⟨(z.re, s), ⟨⟨hz.1, hz.2.1⟩, ?_, ?_⟩, ?_⟩
      · exact div_pos (by linarith [hz.2.2.1]) hlt
      · rw [div_lt_one hlt]; linarith [hz.2.2.2]
      · apply Complex.ext
        · rfl
        · simp only [φ, s]
          field_simp [hlt.ne']
          ring
  rw [← him]
  exact ((isConnected_Ioo hab).prod (isConnected_Ioo zero_lt_one)).image φ hφ_cont.continuousOn

private lemma closure_stripOpen {a b : ℝ} {D U : ℝ → ℝ}
    (hab : a < b) (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) (hL : D a = U a) (hR : D b = U b) :
    closure (stripOpen a b D U) = strip a b D U := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_strip hD hU)
    intro z hz
    exact ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hxa : z.re = a
    · have hym : z.im = (D a + U a) / 2 := by
        have h1 := hz.2.2.1; have h2 := hz.2.2.2; rw [hxa] at h1 h2; linarith
      have hcont : Continuous (fun x => (⟨x, (D x + U x) / 2⟩ : ℂ)) :=
        continuous_complex_mk continuous_id ((hD.add hU).div_const 2)
      rw [Metric.continuous_iff] at hcont
      obtain ⟨δ, hδ, hmap⟩ := hcont a ε hε
      let x := a + min (δ / 2) ((b - a) / 2)
      have hx_in : x ∈ Set.Ioo a b := by
        constructor
        · have : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (by linarith))
          linarith
        · have : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
          linarith
      refine ⟨⟨x, (D x + U x) / 2⟩, ?_, ?_⟩
      · have hlt := hDU x hx_in
        exact ⟨hx_in.1, hx_in.2, by linarith, by linarith⟩
      · have hzeq : z = ⟨a, (D a + U a) / 2⟩ := Complex.ext hxa hym
        rw [hzeq, dist_comm]
        apply hmap
        rw [Real.dist_eq]
        have h1 : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (by linarith))
        have h2 : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
        rw [show x - a = min (δ / 2) ((b - a) / 2) by ring, abs_of_pos h1]
        linarith
    · by_cases hxb : z.re = b
      · have hym : z.im = (D b + U b) / 2 := by
          have h1 := hz.2.2.1; have h2 := hz.2.2.2; rw [hxb] at h1 h2; linarith
        have hcont : Continuous (fun x => (⟨x, (D x + U x) / 2⟩ : ℂ)) :=
          continuous_complex_mk continuous_id ((hD.add hU).div_const 2)
        rw [Metric.continuous_iff] at hcont
        obtain ⟨δ, hδ, hmap⟩ := hcont b ε hε
        let x := b - min (δ / 2) ((b - a) / 2)
        have hx_in : x ∈ Set.Ioo a b := by
          constructor
          · have : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
            linarith
          · have : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (by linarith))
            linarith
        refine ⟨⟨x, (D x + U x) / 2⟩, ?_, ?_⟩
        · have hlt := hDU x hx_in
          exact ⟨hx_in.1, hx_in.2, by linarith, by linarith⟩
        · have hzeq : z = ⟨b, (D b + U b) / 2⟩ := Complex.ext hxb hym
          rw [hzeq, dist_comm]
          apply hmap
          rw [Real.dist_eq]
          have h1 : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (by linarith))
          have h2 : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
          rw [show x - b = -min (δ / 2) ((b - a) / 2) by ring, abs_neg, abs_of_pos h1]
          linarith
      · have hxin : z.re ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_ne hz.1 (Ne.symm hxa), lt_of_le_of_ne hz.2.1 hxb⟩
        have hlt := hDU z.re hxin
        let m := (D z.re + U z.re) / 2
        let δ := min (1 / 2) (ε / (2 * (|m - z.im| + 1)))
        have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
        have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let y := (1 - δ) * z.im + δ * m
        refine ⟨⟨z.re, y⟩, ?_, ?_⟩
        · refine ⟨hxin.1, hxin.2, ?_, ?_⟩
          · dsimp only [y, m]; nlinarith [hz.2.2.1, hδpos, hδlt1]
          · dsimp only [y, m]; nlinarith [hz.2.2.2, hδpos, hδlt1]
        · rw [Complex.dist_eq]
          have hsub : z - ⟨z.re, y⟩ = ⟨0, z.im - y⟩ := Complex.ext (by simp) (by simp)
          rw [hsub, Complex.norm_eq_sqrt_sq_add_sq]
          simp only [zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs]
          have hdiff : z.im - y = -(δ * (m - z.im)) := by dsimp only [y]; ring
          rw [hdiff, abs_neg, abs_mul, abs_of_pos hδpos]
          have hle : δ ≤ ε / (2 * (|m - z.im| + 1)) := min_le_right _ _
          have hpos : 0 < |m - z.im| + 1 := by positivity
          have h1 : δ * |m - z.im| ≤ ε / (2 * (|m - z.im| + 1)) * (|m - z.im| + 1) := by
            have := mul_le_mul_of_nonneg_right hle (abs_nonneg (m - z.im))
            have h2 : ε / (2 * (|m - z.im| + 1)) * |m - z.im| ≤
                ε / (2 * (|m - z.im| + 1)) * (|m - z.im| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by positivity))
            linarith
          have hsimp : ε / (2 * (|m - z.im| + 1)) * (|m - z.im| + 1) = ε / 2 := by
            field_simp [hpos.ne']
          linarith

private lemma frontier_strip {a b : ℝ} {D U : ℝ → ℝ}
    (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) (hL : D a = U a) (hR : D b = U b) :
    frontier (strip a b D U) =
      {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ (z.im = D z.re ∨ z.im = U z.re)} := by
  have hle : ∀ x ∈ Set.Icc a b, D x ≤ U x := by
    intro x hx
    by_cases hxa : x = a
    · rw [hxa, hL]
    · by_cases hxb : x = b
      · rw [hxb, hR]
      · exact (hDU x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩).le
  rw [frontier, (isClosed_strip hD hU).closure_eq, interior_strip hD hU]
  ext z
  simp only [Set.mem_sdiff, strip, stripOpen, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨ha, hb, hDz, hUz⟩, hnot⟩
    refine ⟨ha, hb, ?_⟩
    by_cases hxa : z.re = a
    · left; rw [hxa] at hDz hUz ⊢; linarith
    · by_cases hxb : z.re = b
      · left; rw [hxb] at hDz hUz ⊢; linarith
      · have hlt_a : a < z.re := lt_of_le_of_ne ha (Ne.symm hxa)
        have hlt_b : z.re < b := lt_of_le_of_ne hb hxb
        by_contra hne
        push Not at hne
        exact hnot ⟨hlt_a, hlt_b, lt_of_le_of_ne hDz (Ne.symm hne.1),
          lt_of_le_of_ne hUz hne.2⟩
  · rintro ⟨ha, hb, heq | heq⟩
    · exact ⟨⟨ha, hb, le_of_eq heq.symm, heq ▸ hle z.re ⟨ha, hb⟩⟩,
        fun h => ne_of_gt h.2.2.1 heq⟩
    · exact ⟨⟨ha, hb, heq ▸ hle z.re ⟨ha, hb⟩, le_of_eq heq⟩,
        fun h => ne_of_lt h.2.2.2 heq⟩

private lemma isPiece_strip {a b : ℝ} {D U : ℝ → ℝ}
    (hab : a < b) (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) (hL : D a = U a) (hR : D b = U b) :
    IsPiece (strip a b D U) := by
  refine ⟨isCompact_strip hD hU, ?_, ?_, 2, ?_, ?_, ?_⟩
  · rw [interior_strip hD hU]
    exact isConnected_stripOpen hab hD hU hDU
  · rw [interior_strip hD hU]
    exact closure_stripOpen hab hD hU hDU hL hR
  · exact fun i s =>
      let x := a + (s : ℝ) * (b - a)
      if i = 0 then ⟨x, D x⟩ else ⟨x, U x⟩
  · intro i
    have hx_cont : Continuous (fun s : Set.Icc (0 : ℝ) 1 => a + (s : ℝ) * (b - a)) :=
      continuous_const.add (continuous_subtype_val.mul continuous_const)
    fin_cases i
    · constructor
      · simpa using continuous_complex_mk hx_cont (hD.comp hx_cont)
      · intro s₁ s₂ h
        have hre : a + (s₁ : ℝ) * (b - a) = a + (s₂ : ℝ) * (b - a) := by
          simpa using congrArg Complex.re h
        apply Subtype.ext
        have hba : b - a ≠ 0 := by linarith
        nlinarith
    · constructor
      · simpa using continuous_complex_mk hx_cont (hU.comp hx_cont)
      · intro s₁ s₂ h
        have hre : a + (s₁ : ℝ) * (b - a) = a + (s₂ : ℝ) * (b - a) := by
          simpa using congrArg Complex.re h
        apply Subtype.ext
        have hba : b - a ≠ 0 := by linarith
        nlinarith
  · rw [frontier_strip hD hU hDU hL hR]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range, Fin.exists_fin_two]
    constructor
    · rintro ⟨ha, hb, heq | heq⟩
      · left
        have hba : 0 < b - a := by linarith
        refine ⟨⟨(z.re - a) / (b - a), div_nonneg (by linarith) hba.le,
          (div_le_one hba).mpr (by linarith)⟩, ?_⟩
        have hxe : a + (z.re - a) / (b - a) * (b - a) = z.re := by
          field_simp [hba.ne']; ring
        apply Complex.ext <;> simp [hxe, heq]
      · right
        have hba : 0 < b - a := by linarith
        refine ⟨⟨(z.re - a) / (b - a), div_nonneg (by linarith) hba.le,
          (div_le_one hba).mpr (by linarith)⟩, ?_⟩
        have hxe : a + (z.re - a) / (b - a) * (b - a) = z.re := by
          field_simp [hba.ne']; ring
        apply Complex.ext <;> simp [hxe, heq]
    · rintro (⟨⟨s, hs0, hs1⟩, rfl⟩ | ⟨⟨s, hs0, hs1⟩, rfl⟩)
      · refine ⟨by simp; nlinarith, by simp; nlinarith, Or.inl (by simp)⟩
      · refine ⟨by simp; nlinarith, by simp; nlinarith, Or.inr (by simp)⟩

private lemma simpleClosedCurve_strip {a b : ℝ} {D U : ℝ → ℝ}
    (hab : a < b) (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) (hL : D a = U a) (hR : D b = U b) :
    ∃ γ : Metric.sphere (0 : ℂ) 1 → ℂ,
      Continuous γ ∧ Function.Injective γ ∧ Set.range γ = frontier (strip a b D U) := by
  let x : Metric.sphere (0 : ℂ) 1 → ℝ := fun w => ((1 - w.1.re) * a + (1 + w.1.re) * b) / 2
  let γ : Metric.sphere (0 : ℂ) 1 → ℂ := fun w =>
    ⟨x w, if 0 ≤ w.1.im then U (x w) else D (x w)⟩
  have hnorm_sq : ∀ w : Metric.sphere (0 : ℂ) 1, w.1.re ^ 2 + w.1.im ^ 2 = 1 := by
    intro w
    have hw : ‖w.1‖ = 1 := by simp
    have hsq := Complex.sq_norm w.1
    rw [hw, one_pow, Complex.normSq_apply] at hsq
    nlinarith
  have hx_cont : Continuous x := by
    have hre : Continuous (fun w : Metric.sphere (0 : ℂ) 1 => w.1.re) :=
      Complex.continuous_re.comp continuous_subtype_val
    exact (((continuous_const.sub hre).mul continuous_const).add
      ((continuous_const.add hre).mul continuous_const)).div_const 2
  have him_cont : Continuous (fun w : Metric.sphere (0 : ℂ) 1 => w.1.im) :=
    Complex.continuous_im.comp continuous_subtype_val
  have hγ_cont : Continuous γ := by
    refine continuous_complex_mk hx_cont ?_
    refine continuous_if_le continuous_const him_cont (hU.comp hx_cont).continuousOn
      (hD.comp hx_cont).continuousOn ?_
    intro w hw
    have hsq := hnorm_sq w
    have him0 : w.1.im = 0 := hw.symm
    rw [him0] at hsq
    have hre1 : w.1.re = 1 ∨ w.1.re = -1 := by
      have : (w.1.re - 1) * (w.1.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hre1 with h | h
    · have hxb : x w = b := by dsimp only [x]; rw [h]; ring
      rw [hxb, hR]
    · have hxa : x w = a := by dsimp only [x]; rw [h]; ring
      rw [hxa, hL]
  have hγ_inj : Function.Injective γ := by
    intro w₁ w₂ heq
    have hre : x w₁ = x w₂ := congrArg Complex.re heq
    have hwre : w₁.1.re = w₂.1.re := by
      dsimp only [x] at hre
      nlinarith
    have hsq1 := hnorm_sq w₁
    have hsq2 := hnorm_sq w₂
    have him_sq : w₁.1.im ^ 2 = w₂.1.im ^ 2 := by rw [hwre] at hsq1; linarith
    have him_eq : w₁.1.im = w₂.1.im ∨ w₁.1.im = -w₂.1.im := by
      have : (w₁.1.im - w₂.1.im) * (w₁.1.im + w₂.1.im) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases him_eq with him | him
    · exact Subtype.ext (Complex.ext hwre him)
    · by_cases hz : w₁.1.im = 0
      · exact Subtype.ext (Complex.ext hwre (by linarith))
      · have hre_lt : w₁.1.re ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero hz]
        have hre_bounds : -1 < w₁.1.re ∧ w₁.1.re < 1 := by
          constructor <;> nlinarith
        have hxin : x w₁ ∈ Set.Ioo a b := by
          dsimp only [x]; constructor <;> nlinarith
        have hlt := hDU (x w₁) hxin
        have him_val : (if 0 ≤ w₁.1.im then U (x w₁) else D (x w₁)) =
            (if 0 ≤ w₂.1.im then U (x w₂) else D (x w₂)) := congrArg Complex.im heq
        rw [← hre] at him_val
        rcases lt_or_gt_of_ne hz with hneg | hpos
        · have hpos2 : 0 ≤ w₂.1.im := by linarith
          simp only [not_le.mpr hneg, hpos2, ↓reduceIte] at him_val
          linarith
        · have hneg2 : ¬ (0 ≤ w₂.1.im) := by linarith
          simp only [hpos.le, hneg2, ↓reduceIte] at him_val
          linarith
  refine ⟨γ, hγ_cont, hγ_inj, ?_⟩
  rw [frontier_strip hD hU hDU hL hR]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    have hsq := hnorm_sq w
    have hre_bounds : -1 ≤ w.1.re ∧ w.1.re ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg w.1.im]
    refine ⟨by dsimp only [γ, x]; nlinarith, by dsimp only [γ, x]; nlinarith, ?_⟩
    dsimp only [γ]
    split_ifs <;> [right; left] <;> rfl
  · rintro ⟨ha, hb, hbot | htop⟩
    · let u := (2 * z.re - a - b) / (b - a)
      have hba : 0 < b - a := by linarith
      have hu_bounds : -1 ≤ u ∧ u ≤ 1 := by
        dsimp only [u]
        constructor
        · rw [le_div_iff₀ hba]; linarith
        · rw [div_le_iff₀ hba]; linarith
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
      let s := Real.sqrt (1 - u ^ 2)
      have hs_sq : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u
      let w : Metric.sphere (0 : ℂ) 1 := ⟨⟨u, -s⟩, by
        rw [Metric.mem_sphere, dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq]
        have : u ^ 2 + s ^ 2 = 1 := by linarith [hs_sq]
        simp [this]⟩
      have hxw : x w = z.re := by
        dsimp only [x, w, u]; field_simp [hba.ne']; ring
      refine ⟨w, ?_⟩
      apply Complex.ext
      · exact hxw
      · dsimp only [γ]
        rw [hxw]
        by_cases hs0 : s = 0
        · have hu1 : u = 1 ∨ u = -1 := by
            have : (u - 1) * (u + 1) = 0 := by nlinarith
            rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
          have hz_end : z.re = b ∨ z.re = a := by
            rcases hu1 with hu1 | hu1
            · left; dsimp only [u] at hu1; rw [div_eq_iff hba.ne'] at hu1; linarith
            · right; dsimp only [u] at hu1; rw [div_eq_iff hba.ne'] at hu1; linarith
          simp only [w, hs0, neg_zero, le_refl, ↓reduceIte]
          rcases hz_end with h | h
          · rw [h, ← hR, ← h, hbot]
          · rw [h, ← hL, ← h, hbot]
        · have hspos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
          have hneg : ¬ (0 ≤ (-s)) := by linarith
          simp only [w, hneg, ↓reduceIte, hbot]
    · let u := (2 * z.re - a - b) / (b - a)
      have hba : 0 < b - a := by linarith
      have hu_bounds : -1 ≤ u ∧ u ≤ 1 := by
        dsimp only [u]
        constructor
        · rw [le_div_iff₀ hba]; linarith
        · rw [div_le_iff₀ hba]; linarith
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
      let s := Real.sqrt (1 - u ^ 2)
      have hs_sq : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u
      let w : Metric.sphere (0 : ℂ) 1 := ⟨⟨u, s⟩, by
        rw [Metric.mem_sphere, dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq]
        have : u ^ 2 + s ^ 2 = 1 := by nlinarith
        simp [this]⟩
      have hxw : x w = z.re := by
        dsimp only [x, w, u]; field_simp [hba.ne']; ring
      refine ⟨w, ?_⟩
      apply Complex.ext
      · exact hxw
      · dsimp only [γ]
        rw [hxw]
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        simp only [w, hs0, ↓reduceIte, htop]

private def IsSegUnion (S : Set ℂ) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → ℂ), S = ⋃ i, segment ℝ (a i) (b i)

private lemma isSegUnion_empty : IsSegUnion (∅ : Set ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, by simp⟩

private lemma isSegUnion_segment (p q : ℂ) : IsSegUnion (segment ℝ p q) :=
  ⟨1, fun _ => p, fun _ => q, (Set.iUnion_const _).symm⟩

private lemma isSegUnion_union {S₁ S₂ : Set ℂ} (h₁ : IsSegUnion S₁) (h₂ : IsSegUnion S₂) :
    IsSegUnion (S₁ ∪ S₂) := by
  rcases h₁ with ⟨m₁, a₁, b₁, rfl⟩
  rcases h₂ with ⟨m₂, a₂, b₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_⟩
  ext z
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd m₂ i, by simpa using hi⟩
    · exact ⟨Fin.natAdd m₁ j, by simpa using hj⟩
  · rintro ⟨k, hk⟩
    refine Fin.addCases (fun i hi => Or.inl ⟨i, by simpa using hi⟩)
      (fun j hj => Or.inr ⟨j, by simpa using hj⟩) k hk

private lemma isSegUnion_biUnion_range {n : ℕ} {S : ℕ → Set ℂ}
    (h : ∀ i < n, IsSegUnion (S i)) : IsSegUnion (⋃ i ∈ Finset.range n, S i) := by
  induction n with
  | zero => simpa using isSegUnion_empty
  | succ n ih =>
    have hsplit : (⋃ i ∈ Finset.range (n + 1), S i) =
        (⋃ i ∈ Finset.range n, S i) ∪ S n := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨i, hi, hz⟩
        by_cases hlt : i < n
        · exact Or.inl ⟨i, hlt, hz⟩
        · have : i = n := by omega
          exact Or.inr (this ▸ hz)
      · rintro (⟨i, hi, hz⟩ | hz)
        · exact ⟨i, by omega, hz⟩
        · exact ⟨n, by omega, hz⟩
    rw [hsplit]
    exact isSegUnion_union (ih fun i hi => h i (by omega)) (h n (by omega))

private lemma graph_affine_eq_segment {p q α β : ℝ} (hpq : p ≤ q) :
    {z : ℂ | p ≤ z.re ∧ z.re ≤ q ∧ z.im = α * z.re + β} =
      segment ℝ (⟨p, α * p + β⟩ : ℂ) (⟨q, α * q + β⟩ : ℂ) := by
  ext z
  rw [segment_eq_image]
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨hp, hq, him⟩
    by_cases heq : p = q
    · have hzre : z.re = q := by linarith
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      apply Complex.ext
      · simp [heq, hzre]
      · simp [heq, him, hzre]
    · have hlt : 0 < q - p := sub_pos.mpr (lt_of_le_of_ne hpq heq)
      refine ⟨(z.re - p) / (q - p), ⟨div_nonneg (by linarith) hlt.le,
        (div_le_one hlt).mpr (by linarith)⟩, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [hlt.ne']; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        rw [him]
        field_simp [hlt.ne']; ring
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    refine ⟨by nlinarith, by nlinarith, by ring⟩

private lemma isSegUnion_graph_affine {p q α β : ℝ} (hpq : p ≤ q) (f : ℝ → ℝ)
    (haff : ∀ x ∈ Set.Icc p q, f x = α * x + β) :
    IsSegUnion {z : ℂ | p ≤ z.re ∧ z.re ≤ q ∧ z.im = f z.re} := by
  have heq : {z : ℂ | p ≤ z.re ∧ z.re ≤ q ∧ z.im = f z.re} =
      {z : ℂ | p ≤ z.re ∧ z.re ≤ q ∧ z.im = α * z.re + β} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hp, hq, him⟩ <;> exact ⟨hp, hq, by rw [him, haff z.re ⟨hp, hq⟩]⟩
  rw [heq, graph_affine_eq_segment hpq]
  exact isSegUnion_segment _ _

private lemma isPolygon_strip {a b : ℝ} {D U : ℝ → ℝ}
    (hab : a < b) (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) (hL : D a = U a) (hR : D b = U b)
    (hsegD : IsSegUnion {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = D z.re})
    (hsegU : IsSegUnion {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = U z.re}) :
    IsPolygon (strip a b D U) := by
  refine ⟨isCompact_strip hD hU, ?_, ?_, simpleClosedCurve_strip hab hD hU hDU hL hR, ?_⟩
  · rw [interior_strip hD hU]
    exact isConnected_stripOpen hab hD hU hDU
  · rw [interior_strip hD hU]
    exact closure_stripOpen hab hD hU hDU hL hR
  · rw [frontier_strip hD hU hDU hL hR]
    have hsplit : {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ (z.im = D z.re ∨ z.im = U z.re)} =
        {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = D z.re} ∪
        {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = U z.re} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
    rw [hsplit]
    exact isSegUnion_union hsegD hsegU

private noncomputable def rotTransIso (u : ℂ) (hu : ‖u‖ = 1) (b : ℂ) : ℂ ≃ᵢ ℂ where
  toFun z := u * z + b
  invFun w := u⁻¹ * (w - b)
  left_inv z := by
    have hne : u ≠ 0 := by intro h; simp [h] at hu
    field_simp [hne]; ring
  right_inv w := by
    have hne : u ≠ 0 := by intro h; simp [h] at hu
    field_simp [hne]; ring
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    simp [Complex.dist_eq, ← mul_sub, hu]

private def transIso (b : ℂ) : ℂ ≃ᵢ ℂ where
  toFun z := z + b
  invFun w := w - b
  left_inv z := by ring
  right_inv w := by ring
  isometry_toFun := Isometry.of_dist_eq fun x y => by simp [Complex.dist_eq]

private lemma isPiece_of_isometryEquiv {S : Set ℂ} (hS : IsPiece S) (g : ℂ ≃ᵢ ℂ) :
    IsPiece (g '' S) := by
  rcases hS with ⟨hcomp, hconn, hclos, m, arc, harc, hfr⟩
  have hgh : (g : ℂ → ℂ) = g.toHomeomorph := rfl
  refine ⟨hcomp.image g.continuous, ?_, ?_, m, fun i s => g (arc i s), ?_, ?_⟩
  · rw [hgh, ← g.toHomeomorph.image_interior]
    exact hconn.image g.toHomeomorph g.toHomeomorph.continuous.continuousOn
  · rw [hgh, ← g.toHomeomorph.image_interior, ← g.toHomeomorph.image_closure, hclos]
  · intro i
    exact ⟨g.continuous.comp (harc i).1, g.injective.comp (harc i).2⟩
  · rw [hgh, ← g.toHomeomorph.image_frontier, hfr, Set.image_iUnion]
    congr 1
    ext i
    rw [← Set.range_comp]
    rfl

-- ============================================================================
-- Section 2: Regular 2t-gon envelope fP and half-space characterization
-- ============================================================================

private noncomputable def θ (t : ℕ) (r : ℝ) : ℝ := r * Real.pi / t

private noncomputable def v (t : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (↑(θ t m) * Complex.I)

private lemma norm_v (t : ℕ) (m : ℤ) : ‖v t m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (θ t m)

private lemma v_re (t : ℕ) (m : ℤ) : (v t m).re = Real.cos (θ t m) :=
  Complex.exp_ofReal_mul_I_re (θ t m)

private lemma v_im (t : ℕ) (m : ℤ) : (v t m).im = Real.sin (θ t m) :=
  Complex.exp_ofReal_mul_I_im (θ t m)

private lemma v_add (t : ℕ) (m n : ℤ) : v t (m + n) = v t m * v t n := by
  unfold v θ
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma v_pow_two_mul (t : ℕ) (ht : 0 < t) (m : ℤ) : (v t m) ^ (2 * t) = 1 := by
  unfold v θ
  rw [← Complex.exp_nat_mul]
  rw [Complex.exp_eq_one_iff]
  refine ⟨m, ?_⟩
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  push_cast
  field_simp [ht0]

private lemma θ_pos {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (hr : 0 < r) : 0 < θ t r :=
  div_pos (mul_pos hr Real.pi_pos) (by positivity)

private lemma θ_lt_pi {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (hr : r < t) : θ t r < Real.pi := by
  unfold θ
  have ht0 : (0 : ℝ) < t := by positivity
  rw [div_lt_iff₀ ht0]
  nlinarith [Real.pi_pos]

private lemma sin_θ_pos {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (hr0 : 0 < r) (hrt : r < t) :
    0 < Real.sin (θ t r) :=
  Real.sin_pos_of_pos_of_lt_pi (θ_pos ht hr0) (θ_lt_pi ht hrt)

private lemma sin_θ_nonneg {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    0 ≤ Real.sin (θ t r) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact div_nonneg (mul_nonneg hr0 Real.pi_pos.le) (by positivity)
  · unfold θ
    have ht0 : (0 : ℝ) < t := by positivity
    rw [div_le_iff₀ ht0]
    nlinarith [Real.pi_pos]

private noncomputable def c1 (t : ℕ) : ℝ := Real.cos (θ t 1)
private noncomputable def s1 (t : ℕ) : ℝ := Real.sin (θ t 1)
private noncomputable def W (t : ℕ) : ℝ := 2 * s1 t
private noncomputable def cStep (t : ℕ) : ℝ := 1 - c1 t
private noncomputable def κ (t : ℕ) : ℝ := Real.cos (θ t (1 / 2)) / Real.sin (θ t (1 / 2))

private lemma s1_pos {t : ℕ} (ht : 2 ≤ t) : 0 < s1 t :=
  sin_θ_pos ht (by norm_num) (by exact_mod_cast ht)

private lemma W_pos {t : ℕ} (ht : 2 ≤ t) : 0 < W t := by
  unfold W; linarith [s1_pos ht]

private lemma c1_lt_one {t : ℕ} (ht : 2 ≤ t) : c1 t < 1 := by
  have h1 := Real.sin_sq_add_cos_sq (θ t 1)
  have hs := s1_pos ht
  unfold s1 at hs
  unfold c1
  nlinarith

private lemma cStep_pos {t : ℕ} (ht : 2 ≤ t) : 0 < cStep t := by
  unfold cStep; linarith [c1_lt_one ht]

private lemma half_lt_t {t : ℕ} (ht : 2 ≤ t) : (1 / 2 : ℝ) < t := by
  have : (2 : ℝ) ≤ t := by exact_mod_cast ht
  linarith

private lemma κ_pos {t : ℕ} (ht : 2 ≤ t) : 0 < κ t := by
  unfold κ
  apply div_pos
  · apply Real.cos_pos_of_mem_Ioo
    have h1 := θ_pos ht (show (0 : ℝ) < 1 / 2 by norm_num)
    have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have h2 : θ t (1 / 2) < Real.pi / 2 := by
      unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_lt_div_iff₀ ht0 (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    exact ⟨by linarith, h2⟩
  · exact sin_θ_pos ht (by norm_num) (half_lt_t ht)

private lemma κ_mul_cStep {t : ℕ} (ht : 2 ≤ t) : κ t * cStep t = s1 t := by
  have hα : θ t 1 = 2 * θ t (1 / 2) := by unfold θ; ring
  have hs : Real.sin (θ t (1 / 2)) ≠ 0 :=
    (sin_θ_pos ht (by norm_num) (half_lt_t ht)).ne'
  have hsc := Real.sin_sq_add_cos_sq (θ t (1 / 2))
  unfold κ cStep c1 s1
  rw [hα, Real.cos_two_mul', Real.sin_two_mul]
  have h1 : 1 - (Real.cos (θ t (1 / 2)) ^ 2 - Real.sin (θ t (1 / 2)) ^ 2) =
      2 * Real.sin (θ t (1 / 2)) ^ 2 := by linarith
  rw [h1, div_mul_eq_mul_div]
  have h2 : Real.cos (θ t (1 / 2)) * (2 * Real.sin (θ t (1 / 2)) ^ 2) =
      (2 * Real.sin (θ t (1 / 2)) * Real.cos (θ t (1 / 2))) * Real.sin (θ t (1 / 2)) := by ring
  rw [h2, mul_div_cancel_right₀ _ hs]

/-- Affine line supporting the `m`-th upper edge of the regular `2t`-gon. -/
private noncomputable def ℓ (t : ℕ) (m : Fin t) (x : ℝ) : ℝ :=
  (Real.cos (θ t (1 / 2)) - x * Real.cos (θ t ((m : ℝ) + 1 / 2))) /
    Real.sin (θ t ((m : ℝ) + 1 / 2))

private lemma sin_ell_pos {t : ℕ} (ht : 2 ≤ t) (m : Fin t) :
    0 < Real.sin (θ t ((m : ℝ) + 1 / 2)) := by
  have hm : (m : ℝ) + 1 ≤ t := by exact_mod_cast m.isLt
  exact sin_θ_pos ht (by positivity) (by linarith)

private lemma ell_zero {t : ℕ} (ht : 2 ≤ t) (x : ℝ) :
    ℓ t ⟨0, by omega⟩ x = κ t * (1 - x) := by
  unfold ℓ κ
  simp only [Nat.cast_zero, zero_add]
  ring

private lemma ell_last {t : ℕ} (ht : 2 ≤ t) (x : ℝ) :
    ℓ t ⟨t - 1, by omega⟩ x = κ t * (1 + x) := by
  unfold ℓ κ
  have hcast : ((t - 1 : ℕ) : ℝ) + 1 / 2 = (t : ℝ) - 1 / 2 := by
    have : (1 : ℕ) ≤ t := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hang : θ t (((t - 1 : ℕ) : ℝ) + 1 / 2) = Real.pi - θ t (1 / 2) := by
    rw [hcast]
    unfold θ
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    field_simp [ht0]
  rw [hang, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

private lemma ell_eval_cos_sub_sin {t : ℕ} (ht : 2 ≤ t) (m : Fin t) (r : ℤ) :
    ℓ t m (Real.cos (θ t r)) - Real.sin (θ t r) =
      (Real.cos (θ t (1 / 2)) - Real.cos (θ t ((m : ℝ) + 1 / 2 - r))) /
        Real.sin (θ t ((m : ℝ) + 1 / 2)) := by
  have hs := (sin_ell_pos ht m).ne'
  have hsub : θ t ((m : ℝ) + 1 / 2 - r) = θ t ((m : ℝ) + 1 / 2) - θ t r := by
    unfold θ; ring
  unfold ℓ
  rw [hsub, Real.cos_sub, sub_div, sub_div, add_div, mul_div_cancel_left₀ _ hs]
  ring

private lemma ell_eval_cos_add_sin {t : ℕ} (ht : 2 ≤ t) (m : Fin t) (r : ℤ) :
    ℓ t m (Real.cos (θ t r)) + Real.sin (θ t r) =
      (Real.cos (θ t (1 / 2)) - Real.cos (θ t ((m : ℝ) + 1 / 2 + r))) /
        Real.sin (θ t ((m : ℝ) + 1 / 2)) := by
  have hs := (sin_ell_pos ht m).ne'
  have hadd : θ t ((m : ℝ) + 1 / 2 + r) = θ t ((m : ℝ) + 1 / 2) + θ t r := by
    unfold θ; ring
  unfold ℓ
  rw [hadd, Real.cos_add, sub_div, sub_div, sub_div, mul_div_cancel_left₀ _ hs]
  ring

private lemma cos_half_int_le {t : ℕ} (ht : 2 ≤ t) (r : ℤ) :
    Real.cos (θ t ((r : ℝ) + 1 / 2)) ≤ Real.cos (θ t (1 / 2)) := by
  have h2t : (0 : ℤ) < 2 * t := by omega
  let s : ℤ := r % (2 * t)
  let q : ℤ := r / (2 * t)
  have hs0 : 0 ≤ s := Int.emod_nonneg r h2t.ne'
  have hslt : s < 2 * t := Int.emod_lt_of_pos r h2t
  have hr_eq : r = 2 * t * q + s := (Int.mul_ediv_add_emod r (2 * t)).symm
  have hper : θ t ((r : ℝ) + 1 / 2) = θ t ((s : ℝ) + 1 / 2) + (q : ℝ) * (2 * Real.pi) := by
    have hrR : (r : ℝ) = 2 * (t : ℝ) * (q : ℝ) + (s : ℝ) := by exact_mod_cast hr_eq
    unfold θ
    rw [hrR]
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    field_simp [ht0]
    ring
  rw [hper, Real.cos_add_int_mul_two_pi]
  by_cases hst : s < t
  · apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact (θ_pos ht (by norm_num)).le
    · have : (s : ℝ) + 1 / 2 ≤ t := by
        have : s + 1 ≤ t := by omega
        have : (s : ℝ) + 1 ≤ t := by exact_mod_cast this
        linarith
      unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_le_iff₀ ht0]
      nlinarith [Real.pi_pos]
    · unfold θ
      have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs0
      have ht0 : (0 : ℝ) < t := by positivity
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le
  · let s' : ℤ := 2 * t - 1 - s
    have hs'0 : 0 ≤ s' := by omega
    have hs't : s' < t := by omega
    have hflip : θ t ((s : ℝ) + 1 / 2) = 2 * Real.pi - θ t ((s' : ℝ) + 1 / 2) := by
      have hs'R : (s' : ℝ) = 2 * (t : ℝ) - 1 - (s : ℝ) := by
        dsimp only [s']; push_cast; ring
      unfold θ
      rw [hs'R]
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      field_simp [ht0]
      ring
    rw [hflip, Real.cos_two_pi_sub]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact (θ_pos ht (by norm_num)).le
    · have : (s' : ℝ) + 1 / 2 ≤ t := by
        have : s' + 1 ≤ t := by omega
        have : (s' : ℝ) + 1 ≤ t := by exact_mod_cast this
        linarith
      unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_le_iff₀ ht0]
      nlinarith [Real.pi_pos]
    · unfold θ
      have hs'R : (0 : ℝ) ≤ s' := by exact_mod_cast hs'0
      have ht0 : (0 : ℝ) < t := by positivity
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le

private lemma ell_eval_ge_abs_sin {t : ℕ} (ht : 2 ≤ t) (m : Fin t) (r : ℤ) :
    |Real.sin (θ t r)| ≤ ℓ t m (Real.cos (θ t r)) := by
  rw [abs_le]
  have hs := sin_ell_pos ht m
  constructor
  · have h := ell_eval_cos_add_sin ht m r
    have hc : Real.cos (θ t (((m : ℤ) + r : ℤ) + 1 / 2)) ≤ Real.cos (θ t (1 / 2)) :=
      cos_half_int_le ht ((m : ℤ) + r)
    have hcast : ((m : ℤ) + r : ℤ) + (1 / 2 : ℝ) = (m : ℝ) + 1 / 2 + r := by push_cast; ring
    rw [hcast] at hc
    have hnn : 0 ≤ ℓ t m (Real.cos (θ t r)) + Real.sin (θ t r) := by
      rw [h]; exact div_nonneg (by linarith) hs.le
    linarith
  · have h := ell_eval_cos_sub_sin ht m r
    have hc : Real.cos (θ t (((m : ℤ) - r : ℤ) + 1 / 2)) ≤ Real.cos (θ t (1 / 2)) :=
      cos_half_int_le ht ((m : ℤ) - r)
    have hcast : ((m : ℤ) - r : ℤ) + (1 / 2 : ℝ) = (m : ℝ) + 1 / 2 - r := by push_cast; ring
    rw [hcast] at hc
    have hnn : 0 ≤ ℓ t m (Real.cos (θ t r)) - Real.sin (θ t r) := by
      rw [h]; exact div_nonneg (by linarith) hs.le
    linarith

private lemma ell_eval_left {t : ℕ} (ht : 2 ≤ t) (m : Fin t) :
    ℓ t m (Real.cos (θ t m)) = Real.sin (θ t m) := by
  have h := ell_eval_cos_sub_sin ht m m
  have hsimp : (m : ℝ) + 1 / 2 - ((m : ℤ) : ℝ) = 1 / 2 := by push_cast; ring
  have hcast : ((m : ℤ) : ℝ) = (m : ℝ) := by push_cast; rfl
  rw [hsimp, hcast, sub_self, zero_div] at h
  linarith

private lemma ell_eval_right {t : ℕ} (ht : 2 ≤ t) (m : Fin t) :
    ℓ t m (Real.cos (θ t ((m : ℕ) + 1))) = Real.sin (θ t ((m : ℕ) + 1)) := by
  have h := ell_eval_cos_sub_sin ht m ((m : ℕ) + 1)
  have hsimp : θ t ((m : ℝ) + 1 / 2 - (((m : ℕ) + 1 : ℤ) : ℝ)) = -θ t (1 / 2) := by
    unfold θ; push_cast; ring
  have hcast : ((((m : ℕ) + 1 : ℤ) : ℝ)) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hsimp, Real.cos_neg, sub_self, zero_div, hcast] at h
  linarith

/-- Upper boundary envelope of the regular `2t`-gon. -/
private noncomputable def fP (t : ℕ) (ht : 2 ≤ t) (x : ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun m : Fin t => ℓ t m x)

private lemma continuous_fP {t : ℕ} (ht : 2 ≤ t) : Continuous (fP t ht) := by
  have hcont_inf : ∀ (S : Finset (Fin t)) (hS : S.Nonempty),
      Continuous (fun x => S.inf' hS (fun m => ℓ t m x)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · have heq : (fun x => (insert a s).inf' (Finset.insert_nonempty a s) (fun m => ℓ t m x)) =
            fun x => min (ℓ t a x) (s.inf' hs (fun m => ℓ t m x)) := by
          ext x; exact Finset.inf'_insert hs _
        rw [heq]
        have ha_c : Continuous (fun x => ℓ t a x) := by unfold ℓ; fun_prop
        exact ha_c.min (ih hs)
      · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        have heq : (fun x => (insert a s).inf' (Finset.insert_nonempty a s) (fun m => ℓ t m x)) =
            fun x => ℓ t a x := by
          ext x; simp [hsempty]
        rw [heq]
        unfold ℓ; fun_prop
  exact hcont_inf Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)

private lemma fP_le_ell {t : ℕ} (ht : 2 ≤ t) (m : Fin t) (x : ℝ) :
    fP t ht x ≤ ℓ t m x :=
  Finset.inf'_le _ (Finset.mem_univ m)

private lemma le_fP_iff {t : ℕ} (ht : 2 ≤ t) {x y : ℝ} :
    y ≤ fP t ht x ↔ ∀ m : Fin t, y ≤ ℓ t m x := by
  unfold fP
  simp [Finset.le_inf'_iff]

private lemma fP_cos {t : ℕ} (ht : 2 ≤ t) (r : ℕ) (hr : r ≤ t) :
    fP t ht (Real.cos (θ t r)) = Real.sin (θ t r) := by
  apply le_antisymm
  · by_cases hlt : r < t
    · exact (fP_le_ell ht ⟨r, hlt⟩ _).trans (le_of_eq (ell_eval_left ht ⟨r, hlt⟩))
    · have heq : r = t := by omega
      rw [heq]
      have h1 := ell_eval_right ht ⟨t - 1, by omega⟩
      have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
        have : 1 ≤ t := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hcast] at h1
      exact (fP_le_ell ht ⟨t - 1, by omega⟩ _).trans (le_of_eq h1)
  · rw [le_fP_iff]
    intro m
    have h := ell_eval_ge_abs_sin ht m r
    have hnn : 0 ≤ Real.sin (θ t r) := sin_θ_nonneg ht (by positivity) (by exact_mod_cast hr)
    rw [show ((r : ℤ) : ℝ) = (r : ℝ) by push_cast; rfl, abs_of_nonneg hnn] at h
    exact h

private lemma fP_eq_ell_on {t : ℕ} (ht : 2 ≤ t) (m : Fin t) {x : ℝ}
    (h1 : Real.cos (θ t ((m : ℕ) + 1)) ≤ x) (h2 : x ≤ Real.cos (θ t m)) :
    fP t ht x = ℓ t m x := by
  apply le_antisymm (fP_le_ell ht m x)
  rw [le_fP_iff]
  intro m'
  let p := Real.cos (θ t ((m : ℕ) + 1))
  let q := Real.cos (θ t m)
  have hpq : p < q := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · exact (div_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) (by positivity))
    · unfold θ
      have hm : ((m : ℕ) : ℝ) + 1 ≤ t := by exact_mod_cast m.isLt
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_le_iff₀ ht0]; nlinarith [Real.pi_pos]
    · unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) ht0
  have hlin : ∀ (k : Fin t), ℓ t k x =
      ((q - x) / (q - p)) * ℓ t k p + ((x - p) / (q - p)) * ℓ t k q := by
    intro k
    unfold ℓ
    have hqp : q - p ≠ 0 := by linarith
    have hs := (sin_ell_pos ht k).ne'
    field_simp [hqp, hs]
    ring
  have hp_le : ℓ t m p ≤ ℓ t m' p := by
    rw [ell_eval_right ht m]
    have h := ell_eval_ge_abs_sin ht m' ((m : ℕ) + 1)
    have hnn : 0 ≤ Real.sin (θ t ((m : ℕ) + 1)) :=
      sin_θ_nonneg ht (by positivity) (by exact_mod_cast m.isLt)
    have hcast : ((((m : ℕ) + 1 : ℤ) : ℝ)) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, abs_of_nonneg hnn] at h
    exact h
  have hq_le : ℓ t m q ≤ ℓ t m' q := by
    rw [ell_eval_left ht m]
    have h := ell_eval_ge_abs_sin ht m' m
    have hnn : 0 ≤ Real.sin (θ t m) :=
      sin_θ_nonneg ht (by positivity) (by exact_mod_cast m.isLt.le)
    have hcast : ((m : ℤ) : ℝ) = (m : ℝ) := by push_cast; rfl
    rw [hcast, abs_of_nonneg hnn] at h
    exact h
  rw [hlin m, hlin m']
  have hα : 0 ≤ (q - x) / (q - p) := div_nonneg (by linarith) (by linarith)
  have hβ : 0 ≤ (x - p) / (q - p) := div_nonneg (by linarith) (by linarith)
  nlinarith

private lemma fP_nonneg_iff {t : ℕ} (ht : 2 ≤ t) {x : ℝ} :
    0 ≤ fP t ht x ↔ -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · intro h
    have h0 : 0 ≤ ℓ t ⟨0, by omega⟩ x := h.trans (fP_le_ell ht ⟨0, by omega⟩ x)
    have h1 : 0 ≤ ℓ t ⟨t - 1, by omega⟩ x := h.trans (fP_le_ell ht ⟨t - 1, by omega⟩ x)
    rw [ell_zero ht] at h0
    rw [ell_last ht] at h1
    have hκ := κ_pos ht
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    rw [le_fP_iff]
    intro m
    have hlin : ℓ t m x = ((1 - x) / 2) * ℓ t m (-1) + ((1 + x) / 2) * ℓ t m 1 := by
      unfold ℓ
      have hs := (sin_ell_pos ht m).ne'
      field_simp [hs]; ring
    have hm1 : 0 ≤ ℓ t m (-1) := by
      have h := ell_eval_ge_abs_sin ht m t
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      have hθt : θ t ((t : ℤ) : ℝ) = Real.pi := by
        unfold θ; push_cast; field_simp [ht0]
      rw [hθt, Real.cos_pi, Real.sin_pi, abs_zero] at h
      exact h
    have hp1 : 0 ≤ ℓ t m 1 := by
      have h := ell_eval_ge_abs_sin ht m 0
      have hθ0 : θ t ((0 : ℤ) : ℝ) = 0 := by unfold θ; simp
      rw [hθ0, Real.cos_zero, Real.sin_zero, abs_zero] at h
      exact h
    rw [hlin]
    nlinarith

private lemma fP_concave {t : ℕ} (ht : 2 ≤ t) {a b u w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * fP t ht u + b * fP t ht w ≤ fP t ht (a * u + b * w) := by
  rw [le_fP_iff]
  intro m
  have haff : ℓ t m (a * u + b * w) = a * ℓ t m u + b * ℓ t m w := by
    unfold ℓ
    have hnum : Real.cos (θ t (1 / 2)) - (a * u + b * w) * Real.cos (θ t ((m : ℝ) + 1 / 2)) =
        a * (Real.cos (θ t (1 / 2)) - u * Real.cos (θ t ((m : ℝ) + 1 / 2))) +
        b * (Real.cos (θ t (1 / 2)) - w * Real.cos (θ t ((m : ℝ) + 1 / 2))) := by
      linear_combination -Real.cos (θ t (1 / 2)) * hab
    rw [hnum]
    ring
  rw [haff]
  have hu := fP_le_ell ht m u
  have hw := fP_le_ell ht m w
  nlinarith

private lemma fP_diff_antitone {t : ℕ} (ht : 2 ≤ t) {u w Δ : ℝ}
    (huw : u ≤ w) (hΔ : 0 ≤ Δ) :
    fP t ht (w + Δ) - fP t ht w ≤ fP t ht (u + Δ) - fP t ht u := by
  by_cases h0 : w - u + Δ = 0
  · have h1 : w = u := by linarith
    rw [h1]
  · have hpos : 0 < w - u + Δ := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    let a := (w - u) / (w - u + Δ)
    let b := Δ / (w - u + Δ)
    have ha : 0 ≤ a := div_nonneg (by linarith) hpos.le
    have hb : 0 ≤ b := div_nonneg hΔ hpos.le
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hpos.ne']
    have h1 := fP_concave ht ha hb hab (u := u) (w := w + Δ)
    have h2 := fP_concave ht hb ha (by linarith) (u := u) (w := w + Δ)
    have he1 : a * u + b * (w + Δ) = u + Δ := by
      dsimp only [a, b]; field_simp [hpos.ne']; ring
    have he2 : b * u + a * (w + Δ) = w := by
      dsimp only [a, b]; field_simp [hpos.ne']; ring
    rw [he1] at h1
    rw [he2] at h2
    have hsum : (a + b) * fP t ht u + (a + b) * fP t ht (w + Δ) ≤
        fP t ht (u + Δ) + fP t ht w := by linarith
    rw [hab, one_mul, one_mul] at hsum
    linarith

private lemma ell_slope_abs_le {t : ℕ} (ht : 2 ≤ t) (m : Fin t) :
    |Real.cos (θ t ((m : ℝ) + 1 / 2))| / Real.sin (θ t ((m : ℝ) + 1 / 2)) ≤ κ t := by
  unfold κ
  have hs1 : 0 < Real.sin (θ t (1 / 2)) := sin_θ_pos ht (by norm_num) (half_lt_t ht)
  have hsm : 0 < Real.sin (θ t ((m : ℝ) + 1 / 2)) := sin_ell_pos ht m
  rw [div_le_div_iff₀ hsm hs1]
  rcases le_or_gt 0 (Real.cos (θ t ((m : ℝ) + 1 / 2))) with hnn | hneg
  · rw [abs_of_nonneg hnn]
    have hsub : Real.sin (θ t m) =
        Real.sin (θ t ((m : ℝ) + 1 / 2)) * Real.cos (θ t (1 / 2)) -
        Real.cos (θ t ((m : ℝ) + 1 / 2)) * Real.sin (θ t (1 / 2)) := by
      have : θ t m = θ t ((m : ℝ) + 1 / 2) - θ t (1 / 2) := by unfold θ; ring
      rw [this, Real.sin_sub]
    have hnn' : 0 ≤ Real.sin (θ t m) :=
      sin_θ_nonneg ht (by positivity) (by exact_mod_cast m.isLt.le)
    linarith
  · rw [abs_of_neg hneg]
    have hadd : Real.sin (θ t ((m : ℕ) + 1)) =
        Real.sin (θ t ((m : ℝ) + 1 / 2)) * Real.cos (θ t (1 / 2)) +
        Real.cos (θ t ((m : ℝ) + 1 / 2)) * Real.sin (θ t (1 / 2)) := by
      have : θ t ((m : ℕ) + 1) = θ t ((m : ℝ) + 1 / 2) + θ t (1 / 2) := by unfold θ; ring
      rw [this, Real.sin_add]
    have hnn' : 0 ≤ Real.sin (θ t ((m : ℕ) + 1)) :=
      sin_θ_nonneg ht (by positivity) (by exact_mod_cast m.isLt)
    linarith

private lemma fP_lipschitz {t : ℕ} (ht : 2 ≤ t) (u w : ℝ) :
    fP t ht u - fP t ht w ≤ κ t * |u - w| := by
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun m : Fin t => ℓ t m w)
  have hfPw : fP t ht w = ℓ t m w := hm
  have hfPu : fP t ht u ≤ ℓ t m u := fP_le_ell ht m u
  have hdiff : ℓ t m u - ℓ t m w =
      -(Real.cos (θ t ((m : ℝ) + 1 / 2)) / Real.sin (θ t ((m : ℝ) + 1 / 2))) * (u - w) := by
    unfold ℓ; ring
  have habs : ℓ t m u - ℓ t m w ≤
      (|Real.cos (θ t ((m : ℝ) + 1 / 2))| / Real.sin (θ t ((m : ℝ) + 1 / 2))) * |u - w| := by
    calc ℓ t m u - ℓ t m w
        ≤ |ℓ t m u - ℓ t m w| := le_abs_self _
      _ = |-(Real.cos (θ t ((m : ℝ) + 1 / 2)) / Real.sin (θ t ((m : ℝ) + 1 / 2)))| * |u - w| := by
          rw [hdiff, abs_mul]
      _ = (|Real.cos (θ t ((m : ℝ) + 1 / 2))| / Real.sin (θ t ((m : ℝ) + 1 / 2))) * |u - w| := by
          rw [abs_neg, abs_div, abs_of_pos (sin_ell_pos ht m)]
  have hsl := mul_le_mul_of_nonneg_right (ell_slope_abs_le ht m) (abs_nonneg (u - w))
  linarith

private lemma exists_interval_cos {t : ℕ} (ht : 2 ≤ t) {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    ∃ m : Fin t, Real.cos (θ t ((m : ℕ) + 1)) ≤ x ∧ x ≤ Real.cos (θ t m) := by
  have hex : ∃ n : ℕ, n < t ∧ Real.cos (θ t ((n : ℕ) + 1)) ≤ x := by
    refine ⟨t - 1, by omega, ?_⟩
    have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
      have : 1 ≤ t := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have hpi : θ t (((t - 1 : ℕ) : ℝ) + 1) = Real.pi := by
      rw [hcast]; unfold θ; field_simp [ht0]
    rw [hpi, Real.cos_pi]
    exact h1
  classical
  let m0 := Nat.find hex
  have hm0 : m0 < t ∧ Real.cos (θ t ((m0 : ℕ) + 1)) ≤ x := Nat.find_spec hex
  refine ⟨⟨m0, hm0.1⟩, hm0.2, ?_⟩
  by_cases hz : m0 = 0
  · simp [hz, θ, h2]
  · have hprev := Nat.find_min hex (show m0 - 1 < m0 by omega)
    push Not at hprev
    have hlt := hprev (by omega)
    have hcast : ((m0 - 1 : ℕ) : ℝ) + 1 = (m0 : ℝ) := by
      have : 1 ≤ m0 := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hcast] at hlt
    exact hlt.le

private lemma root_eq_v {t : ℕ} (ht : 2 ≤ t) {z : ℂ} (hz : z ^ (2 * t) = 1) :
    ∃ r : ℤ, z = v t r := by
  have hnorm1 : ‖z‖ = 1 := by
    have hpow : ‖z‖ ^ (2 * t) = 1 := by rw [← norm_pow, hz, norm_one]
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    have hne : 2 * t ≠ 0 := by omega
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : ‖z‖ ^ (2 * t) < 1 ^ (2 * t) := pow_lt_pow_left₀ hlt hnn hne
      simp at this; linarith
    · have : 1 ^ (2 * t) < ‖z‖ ^ (2 * t) := pow_lt_pow_left₀ hgt zero_le_one hne
      simp at this; linarith
  have hz_exp : z = Complex.exp (↑(Complex.arg z) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm1, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hexp1 : Complex.exp (↑((2 * t : ℕ) * Complex.arg z) * Complex.I) = 1 := by
    have h1 : Complex.exp (↑((2 * t : ℕ) * Complex.arg z) * Complex.I) =
        Complex.exp (↑(Complex.arg z) * Complex.I) ^ (2 * t) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1, ← hz_exp, hz]
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨r, hr⟩ := hexp1
  refine ⟨r, ?_⟩
  rw [hz_exp]
  unfold v θ
  congr 1
  have hre_eq : ((2 * t : ℕ) : ℝ) * Complex.arg z = (r : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hr
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using h
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have harg : Complex.arg z = (r : ℝ) * Real.pi / t := by
    push_cast at hre_eq
    field_simp [ht0]
    linarith
  rw [harg]

private lemma regularPolygon_eq {t : ℕ} (ht : 2 ≤ t) :
    regularPolygon (2 * t) = {z : ℂ | -fP t ht z.re ≤ z.im ∧ z.im ≤ fP t ht z.re} := by
  let S : Set ℂ := {z : ℂ | -fP t ht z.re ≤ z.im ∧ z.im ≤ fP t ht z.re}
  apply Set.Subset.antisymm
  · unfold regularPolygon
    refine convexHull_min ?_ ?_
    · intro z hz
      obtain ⟨r, rfl⟩ := root_eq_v ht hz
      simp only [Set.mem_ofPred_eq, v_re, v_im]
      have hall : ∀ m : Fin t, |Real.sin (θ t r)| ≤ ℓ t m (Real.cos (θ t r)) :=
        fun m => ell_eval_ge_abs_sin ht m r
      have hle : |Real.sin (θ t r)| ≤ fP t ht (Real.cos (θ t r)) := (le_fP_iff ht).mpr hall
      exact abs_le.mp hle
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero] at hx hy ⊢
      have hconc := fP_concave ht ha hb hab (u := x.re) (w := y.re)
      exact ⟨by nlinarith, by nlinarith⟩
  · intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    have hfnn : 0 ≤ fP t ht z.re := by linarith
    obtain ⟨h1, h2⟩ := (fP_nonneg_iff ht).mp hfnn
    obtain ⟨m, hm1, hm2⟩ := exists_interval_cos ht h1 h2
    have hfeq : fP t ht z.re = ℓ t m z.re := fP_eq_ell_on ht m hm1 hm2
    let p := Real.cos (θ t ((m : ℕ) + 1))
    let q := Real.cos (θ t m)
    have hpq : p < q := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi
      · exact div_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) (by positivity)
      · unfold θ
        have hm : ((m : ℕ) : ℝ) + 1 ≤ t := by exact_mod_cast m.isLt
        have ht0 : (0 : ℝ) < t := by positivity
        rw [div_le_iff₀ ht0]; nlinarith [Real.pi_pos]
      · unfold θ
        have ht0 : (0 : ℝ) < t := by positivity
        exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) ht0
    have hv_mem : ∀ r : ℤ, v t r ∈ regularPolygon (2 * t) := fun r =>
      subset_convexHull ℝ _ (v_pow_two_mul t (by omega) r)
    have hconv : Convex ℝ (regularPolygon (2 * t)) := convex_convexHull ℝ _
    let α := (q - z.re) / (q - p)
    let β := (z.re - p) / (q - p)
    have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [show q - p ≠ 0 by linarith]; ring
    have htop_eq : (⟨z.re, fP t ht z.re⟩ : ℂ) = α • v t ((m : ℕ) + 1) + β • v t m := by
      have hlin : ℓ t m z.re = α * ℓ t m p + β * ℓ t m q := by
        unfold ℓ
        have hqp : q - p ≠ 0 := by linarith
        have hs := (sin_ell_pos ht m).ne'
        dsimp only [α, β]
        field_simp [hqp, hs]; ring
      rw [hfeq, hlin, ell_eval_right ht m, ell_eval_left ht m]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, v_re]
        have hcast1 : ((((m : ℕ) + 1 : ℤ) : ℝ)) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
        have hcast2 : ((m : ℤ) : ℝ) = (m : ℝ) := by push_cast; rfl
        rw [hcast1, hcast2]
        dsimp only [α, β, p, q]
        field_simp [show Real.cos (θ t m) - Real.cos (θ t ((m : ℕ) + 1)) ≠ 0 by linarith]
        ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, v_im]
        have hcast1 : ((((m : ℕ) + 1 : ℤ) : ℝ)) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
        have hcast2 : ((m : ℤ) : ℝ) = (m : ℝ) := by push_cast; rfl
        rw [hcast1, hcast2]
    have hbot_eq : (⟨z.re, -fP t ht z.re⟩ : ℂ) = α • v t (-((m : ℕ) + 1 : ℤ)) + β • v t (-(m : ℤ)) := by
      have hlin : ℓ t m z.re = α * ℓ t m p + β * ℓ t m q := by
        unfold ℓ
        have hqp : q - p ≠ 0 := by linarith
        have hs := (sin_ell_pos ht m).ne'
        dsimp only [α, β]
        field_simp [hqp, hs]; ring
      rw [hfeq, hlin, ell_eval_right ht m, ell_eval_left ht m]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, v_re]
        have hcast1 : θ t ((-((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) = -θ t ((m : ℕ) + 1) := by
          unfold θ; push_cast; ring
        have hcast2 : θ t ((-(m : ℤ) : ℤ) : ℝ) = -θ t m := by
          unfold θ; push_cast; ring
        rw [hcast1, hcast2, Real.cos_neg, Real.cos_neg]
        dsimp only [α, β, p, q]
        field_simp [show Real.cos (θ t m) - Real.cos (θ t ((m : ℕ) + 1)) ≠ 0 by linarith]
        ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, v_im]
        have hcast1 : θ t ((-((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) = -θ t ((m : ℕ) + 1) := by
          unfold θ; push_cast; ring
        have hcast2 : θ t ((-(m : ℤ) : ℤ) : ℝ) = -θ t m := by
          unfold θ; push_cast; ring
        rw [hcast1, hcast2, Real.sin_neg, Real.sin_neg]
        ring
    have htop_mem : (⟨z.re, fP t ht z.re⟩ : ℂ) ∈ regularPolygon (2 * t) := by
      rw [htop_eq]; exact hconv (hv_mem _) (hv_mem _) hα hβ hαβ
    have hbot_mem : (⟨z.re, -fP t ht z.re⟩ : ℂ) ∈ regularPolygon (2 * t) := by
      rw [hbot_eq]; exact hconv (hv_mem _) (hv_mem _) hα hβ hαβ
    by_cases hf0 : fP t ht z.re = 0
    · have him0 : z.im = 0 := by linarith
      have hzeq : z = ⟨z.re, fP t ht z.re⟩ := Complex.ext rfl (by linarith)
      exact hzeq ▸ htop_mem
    · have hfpos : 0 < fP t ht z.re := lt_of_le_of_ne hfnn (Ne.symm hf0)
      let a := (fP t ht z.re - z.im) / (2 * fP t ht z.re)
      let b := (fP t ht z.re + z.im) / (2 * fP t ht z.re)
      have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hfpos.ne']; ring
      have hzeq : z = a • (⟨z.re, -fP t ht z.re⟩ : ℂ) + b • (⟨z.re, fP t ht z.re⟩ : ℂ) := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          dsimp only [a, b]; field_simp [hfpos.ne']; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          dsimp only [a, b]; field_simp [hfpos.ne']; ring
      rw [hzeq]
      exact hconv hbot_mem htop_mem ha hb hab

private lemma regularPolygon_mul_v {t : ℕ} (ht : 2 ≤ t) (r : ℤ) (z : ℂ) :
    v t r * z ∈ regularPolygon (2 * t) ↔ z ∈ regularPolygon (2 * t) := by
  have hmap : ∀ s : ℤ, (fun w => v t s * w) '' regularPolygon (2 * t) ⊆ regularPolygon (2 * t) := by
    intro s
    unfold regularPolygon
    let L : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun w => v t s * w
        map_add' := fun x y => mul_add _ _ _
        map_smul' := fun c x => by simp [Complex.real_smul]; ring }
    change L '' convexHull ℝ {w : ℂ | w ^ (2 * t) = 1} ⊆ convexHull ℝ {w : ℂ | w ^ (2 * t) = 1}
    rw [LinearMap.image_convexHull]
    apply convexHull_mono
    rintro _ ⟨w, hw, rfl⟩
    change (v t s * w) ^ (2 * t) = 1
    rw [mul_pow, v_pow_two_mul t (by omega) s, hw, one_mul]
  constructor
  · intro h
    have h1 := hmap (-r) ⟨v t r * z, h, rfl⟩
    have hcancel : v t (-r) * (v t r * z) = z := by
      rw [← mul_assoc, ← v_add, neg_add_cancel]
      simp [v, θ]
    simpa [hcancel] using h1
  · intro h
    exact hmap r ⟨z, h, rfl⟩

-- ============================================================================
-- Section 3: The k = t / 2 crescent pieces S_j, P_j and polygon partition
-- ============================================================================

private noncomputable def xj (t j : ℕ) : ℝ := Real.cos (θ t (2 * j + 1))
private noncomputable def yj (t j : ℕ) : ℝ := Real.sin (θ t (2 * j + 1))
private noncomputable def aj (t j : ℕ) : ℝ := -1 - xj t j

private noncomputable def Uj (t : ℕ) (ht : 2 ≤ t) (j : ℕ) (x : ℝ) : ℝ :=
  min (fP t ht (x + c1 t) + s1 t) (fP t ht (x + xj t j) + yj t j)

private noncomputable def Dj (t : ℕ) (ht : 2 ≤ t) (j : ℕ) (x : ℝ) : ℝ :=
  max (max (fP t ht (x + c1 t) - s1 t) (-fP t ht (x + c1 t) + s1 t))
    (-fP t ht (x + xj t j) + yj t j)

private noncomputable def Sj (t : ℕ) (ht : 2 ≤ t) (j : ℕ) : Set ℂ :=
  strip (aj t j) (cStep t) (Dj t ht j) (Uj t ht j)

private lemma continuous_Uj {t : ℕ} (ht : 2 ≤ t) (j : ℕ) : Continuous (Uj t ht j) := by
  unfold Uj
  have hf := continuous_fP ht
  exact ((hf.comp (continuous_id.add continuous_const)).add continuous_const).min
    ((hf.comp (continuous_id.add continuous_const)).add continuous_const)

private lemma continuous_Dj {t : ℕ} (ht : 2 ≤ t) (j : ℕ) : Continuous (Dj t ht j) := by
  unfold Dj
  have hf := continuous_fP ht
  exact (((hf.comp (continuous_id.add continuous_const)).sub continuous_const).max
    (((hf.comp (continuous_id.add continuous_const)).neg).add continuous_const)).max
    (((hf.comp (continuous_id.add continuous_const)).neg).add continuous_const)

private lemma yj_ge_s1 {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) : s1 t ≤ yj t j := by
  unfold s1 yj
  have h2j1 : 1 ≤ 2 * j + 1 ∧ 2 * j + 1 ≤ t - 1 := by omega
  by_cases hle : (2 * j + 1 : ℝ) ≤ (t : ℝ) / 2
  · apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have := θ_pos ht (show (0 : ℝ) < 1 by norm_num); linarith [Real.pi_pos]
    · unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_le_div_iff₀ ht0 (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    · unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      have : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le
  · push Not at hle
    have hflip : θ t (2 * j + 1) = Real.pi - θ t (t - (2 * j + 1)) := by
      unfold θ
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      field_simp [ht0]; ring
    rw [hflip, Real.sin_pi_sub]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have := θ_pos ht (show (0 : ℝ) < 1 by norm_num); linarith [Real.pi_pos]
    · unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_le_div_iff₀ ht0 (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    · unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      have h1 : (1 : ℝ) ≤ (t : ℝ) - (2 * (j : ℝ) + 1) := by
        have : 2 * j + 2 ≤ t := by omega
        have : 2 * (j : ℝ) + 2 ≤ t := by exact_mod_cast this
        linarith
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le

private lemma xj_bounds {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    -c1 t ≤ xj t j ∧ xj t j ≤ c1 t := by
  unfold xj c1
  have hle : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hup : 2 * (j : ℝ) + 1 ≤ (t : ℝ) - 1 := by
    have : 2 * j + 2 ≤ t := by omega
    have : 2 * (j : ℝ) + 2 ≤ t := by exact_mod_cast this
    linarith
  have ht0 : (0 : ℝ) < t := by positivity
  constructor
  · have hpi : -Real.cos (θ t 1) = Real.cos (θ t ((t : ℝ) - 1)) := by
      have : θ t ((t : ℝ) - 1) = Real.pi - θ t 1 := by
        unfold θ; field_simp [ht0.ne']
      rw [this, Real.cos_pi_sub]
    rw [hpi]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact (θ_pos ht (by positivity)).le
    · exact (θ_lt_pi ht (by linarith)).le
    · unfold θ; exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le
  · apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact (θ_pos ht (by norm_num)).le
    · exact (θ_lt_pi ht (by linarith)).le
    · unfold θ; exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le

private lemma fP_neg_xj {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    fP t ht (-xj t j) = yj t j := by
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hsub : θ t ((t - (2 * j + 1) : ℕ) : ℝ) = Real.pi - θ t (2 * j + 1) := by
    have hle : 2 * j + 1 ≤ t := by omega
    rw [Nat.cast_sub hle]
    unfold θ; push_cast; field_simp [ht0]
  have h1 := fP_cos ht (t - (2 * j + 1)) (by omega)
  rw [hsub, Real.cos_pi_sub, Real.sin_pi_sub] at h1
  exact h1

private lemma fP_xj {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    fP t ht (xj t j) = yj t j := by
  have h := fP_cos ht (2 * j + 1) (by omega)
  simpa [xj, yj] using h

private lemma fP_c1 {t : ℕ} (ht : 2 ≤ t) : fP t ht (c1 t) = s1 t := by
  simpa [c1, s1] using fP_cos ht 1 (by omega)

private lemma fP_neg_c1 {t : ℕ} (ht : 2 ≤ t) : fP t ht (-c1 t) = s1 t := by
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hsub : θ t ((t - 1 : ℕ) : ℝ) = Real.pi - θ t 1 := by
    have hle : 1 ≤ t := by omega
    rw [Nat.cast_sub hle]
    unfold θ; push_cast; field_simp [ht0]
  have h := fP_cos ht (t - 1) (by omega)
  rw [hsub, Real.cos_pi_sub, Real.sin_pi_sub] at h
  exact h

private lemma fP_on_right_edge {t : ℕ} (ht : 2 ≤ t) {u : ℝ} (h1 : c1 t ≤ u) (h2 : u ≤ 1) :
    fP t ht u = κ t * (1 - u) := by
  have hm := fP_eq_ell_on ht ⟨0, by omega⟩ (x := u)
  simp only [Nat.cast_zero, zero_add] at hm
  have hθ0 : Real.cos (θ t 0) = 1 := by simp [θ]
  rw [hθ0] at hm
  rw [hm h1 h2, ell_zero ht]

private lemma fP_on_left_edge {t : ℕ} (ht : 2 ≤ t) {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ -c1 t) :
    fP t ht u = κ t * (1 + u) := by
  have hm := fP_eq_ell_on ht ⟨t - 1, by omega⟩ (x := u)
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hcast1 : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
    have : 1 ≤ t := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hθt : Real.cos (θ t (((t - 1 : ℕ) : ℝ) + 1)) = -1 := by
    rw [hcast1]; unfold θ; rw [mul_div_cancel_left₀ _ ht0, Real.cos_pi]
  have hθtm1 : Real.cos (θ t ((t - 1 : ℕ) : ℝ)) = -c1 t := by
    have : θ t ((t - 1 : ℕ) : ℝ) = Real.pi - θ t 1 := by
      have : 1 ≤ t := by omega
      rw [Nat.cast_sub this]; unfold θ; push_cast; field_simp [ht0]
    rw [this, Real.cos_pi_sub]; rfl
  rw [hθt, hθtm1] at hm
  rw [hm h1 h2, ell_last ht]

private lemma Uj_Dj_on_left {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) {x : ℝ}
    (hx1 : aj t j ≤ x) (hx2 : x ≤ aj t j + cStep t) :
    Uj t ht j x = yj t j + κ t * (x - aj t j) ∧
    Dj t ht j x = yj t j - κ t * (x - aj t j) := by
  have hκc := κ_mul_cStep ht
  have hx0_eq : aj t j + cStep t = -c1 t - xj t j := by unfold aj cStep; ring
  have hfxj : fP t ht (x + xj t j) = κ t * (x - aj t j) := by
    have h1 : -1 ≤ x + xj t j := by unfold aj at hx1; linarith
    have h2 : x + xj t j ≤ -c1 t := by unfold aj cStep at hx2; linarith
    rw [fP_on_left_edge ht h1 h2]
    unfold aj; ring
  let x0 := aj t j + cStep t
  have hx0_val : fP t ht (x0 + c1 t) = yj t j := by
    have : x0 + c1 t = -xj t j := by dsimp only [x0]; unfold aj cStep; ring
    rw [this, fP_neg_xj ht hj]
  have hlip1 := fP_lipschitz ht (x0 + c1 t) (x + c1 t)
  have hlip2 := fP_lipschitz ht (x + c1 t) (x0 + c1 t)
  have habs1 : |(x0 + c1 t) - (x + c1 t)| = x0 - x := by
    rw [show (x0 + c1 t) - (x + c1 t) = x0 - x by ring, abs_of_nonneg (by linarith)]
  have habs2 : |(x + c1 t) - (x0 + c1 t)| = x0 - x := by
    rw [show (x + c1 t) - (x0 + c1 t) = -(x0 - x) by ring, abs_neg, abs_of_nonneg (by linarith)]
  rw [hx0_val, habs1] at hlip1
  rw [hx0_val, habs2] at hlip2
  have hdiff_eq : κ t * (x0 - x) = s1 t - κ t * (x - aj t j) := by
    dsimp only [x0]; linarith [hκc]
  have hy_ge := yj_ge_s1 ht hj
  constructor
  · unfold Uj
    rw [hfxj]
    rw [min_eq_right (by linarith)]
    ring
  · unfold Dj
    rw [hfxj]
    have h1 : fP t ht (x + c1 t) - s1 t ≤ - (κ t * (x - aj t j)) + yj t j := by linarith
    have h2 : -fP t ht (x + c1 t) + s1 t ≤ - (κ t * (x - aj t j)) + yj t j := by linarith
    rw [max_eq_right (max_le h1 h2)]
    ring

private lemma Uj_Dj_on_mid {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) {x : ℝ}
    (hx1 : aj t j + cStep t ≤ x) (hx2 : x ≤ 0) :
    Uj t ht j x = fP t ht (x + c1 t) + s1 t ∧
    Dj t ht j x = fP t ht (x + c1 t) - s1 t := by
  have hx0_eq : aj t j + cStep t = -c1 t - xj t j := by unfold aj cStep; ring
  have hxb := xj_bounds ht hj
  have hy_ge := yj_ge_s1 ht hj
  have hΔ : 0 ≤ c1 t - xj t j := by linarith [hxb.2]
  have hdiff : fP t ht (x + c1 t) - fP t ht (x + xj t j) ≤ yj t j - s1 t := by
    have h := fP_diff_antitone ht (u := -c1 t) (w := x + xj t j) (Δ := c1 t - xj t j)
      (by linarith) hΔ
    have h1 : x + xj t j + (c1 t - xj t j) = x + c1 t := by ring
    have h2 : -c1 t + (c1 t - xj t j) = -xj t j := by ring
    rw [h1, h2, fP_neg_xj ht hj, fP_neg_c1 ht] at h
    exact h
  have hmid_bounds :
      s1 t + yj t j ≤ fP t ht (x + c1 t) + fP t ht (x + xj t j) ∧
      s1 t ≤ fP t ht (x + c1 t) := by
    by_cases hdeg : aj t j + cStep t = 0
    · have hx0 : x = 0 := by linarith
      rw [hx0, zero_add, zero_add, fP_c1 ht, fP_xj ht hj]
      exact ⟨le_rfl, le_rfl⟩
    · let L0 : ℝ := c1 t + xj t j
      have hL0_eq : -(aj t j + cStep t) = L0 := by dsimp only [L0]; linarith
      have hL0 : 0 < L0 := by
        have : aj t j + cStep t ≤ 0 := by linarith
        have : 0 ≤ L0 := by linarith
        exact lt_of_le_of_ne this (by intro h; apply hdeg; linarith)
      let a := (-x) / L0
      let b := (x + L0) / L0
      have ha : 0 ≤ a := div_nonneg (by linarith) hL0.le
      have hb : 0 ≤ b := div_nonneg (by linarith) hL0.le
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hL0.ne']; ring
      have hc1 := fP_concave ht ha hb hab (u := -xj t j) (w := c1 t)
      have hc2 := fP_concave ht ha hb hab (u := -c1 t) (w := xj t j)
      have he1 : a * (-xj t j) + b * c1 t = x + c1 t := by
        dsimp only [a, b]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hL0.ne']
        dsimp only [L0]; ring
      have he2 : a * (-c1 t) + b * xj t j = x + xj t j := by
        dsimp only [a, b]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hL0.ne']
        dsimp only [L0]; ring
      rw [he1, fP_neg_xj ht hj, fP_c1 ht] at hc1
      rw [he2, fP_neg_c1 ht, fP_xj ht hj] at hc2
      constructor
      · have htot : (a + b) * (s1 t + yj t j) ≤ fP t ht (x + c1 t) + fP t ht (x + xj t j) := by
          linarith
        rw [hab, one_mul] at htot; exact htot
      · have hge : (a + b) * s1 t ≤ fP t ht (x + c1 t) := by nlinarith
        rw [hab, one_mul] at hge; exact hge
  have hsum_ge := hmid_bounds.1
  have hfP_ge_s1 := hmid_bounds.2
  constructor
  · unfold Uj; exact min_eq_left (by linarith)
  · unfold Dj
    have h1 : -fP t ht (x + c1 t) + s1 t ≤ fP t ht (x + c1 t) - s1 t := by linarith
    rw [max_eq_left h1, max_eq_left (by linarith)]

private lemma Uj_Dj_on_right {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) {x : ℝ}
    (hx1 : 0 ≤ x) (hx2 : x ≤ cStep t) :
    Uj t ht j x = W t - κ t * x ∧ Dj t ht j x = κ t * x := by
  have hκc := κ_mul_cStep ht
  have hfc1 : fP t ht (x + c1 t) = s1 t - κ t * x := by
    have h1 : c1 t ≤ x + c1 t := by linarith
    have h2 : x + c1 t ≤ 1 := by unfold cStep at hx2; linarith
    rw [fP_on_right_edge ht h1 h2]
    unfold cStep at hκc
    linarith
  have hlip := fP_lipschitz ht (xj t j) (x + xj t j)
  have habs : |xj t j - (x + xj t j)| = x := by
    rw [show xj t j - (x + xj t j) = -x by ring, abs_neg, abs_of_nonneg hx1]
  rw [fP_xj ht hj, habs] at hlip
  have hy_ge := yj_ge_s1 ht hj
  have hκ := κ_pos ht
  constructor
  · unfold Uj W
    rw [hfc1]
    rw [min_eq_left (by linarith)]
    ring
  · unfold Dj
    rw [hfc1]
    have h1 : s1 t - κ t * x - s1 t ≤ -(s1 t - κ t * x) + s1 t := by nlinarith
    rw [max_eq_right h1, max_eq_left (by linarith)]
    ring

private lemma aj_add_cStep_le_zero {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    aj t j + cStep t ≤ 0 := by
  unfold aj cStep
  linarith [(xj_bounds ht hj).1]

private lemma aj_lt_cStep {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    aj t j < cStep t := by
  have hc := cStep_pos ht
  have hle := aj_add_cStep_le_zero ht hj
  linarith

private lemma Dj_lt_Uj {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) {x : ℝ}
    (hx : x ∈ Set.Ioo (aj t j) (cStep t)) :
    Dj t ht j x < Uj t ht j x := by
  have hκ := κ_pos ht
  have hW := W_pos ht
  have hκc := κ_mul_cStep ht
  by_cases h1 : x ≤ aj t j + cStep t
  · obtain ⟨hU, hD⟩ := Uj_Dj_on_left ht hj hx.1.le h1
    rw [hU, hD]; nlinarith [hx.1]
  · by_cases h2 : x ≤ 0
    · obtain ⟨hU, hD⟩ := Uj_Dj_on_mid ht hj (le_of_not_ge h1) h2
      rw [hU, hD]; linarith [s1_pos ht]
    · obtain ⟨hU, hD⟩ := Uj_Dj_on_right ht hj (le_of_not_ge h2) hx.2.le
      rw [hU, hD]; unfold W; nlinarith [hx.2, hκc]

private lemma Dj_eq_Uj_left {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    Dj t ht j (aj t j) = Uj t ht j (aj t j) := by
  obtain ⟨hU, hD⟩ := Uj_Dj_on_left ht hj le_rfl (by linarith [cStep_pos ht])
  rw [hU, hD]; ring

private lemma Dj_eq_Uj_right {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    Dj t ht j (cStep t) = Uj t ht j (cStep t) := by
  obtain ⟨hU, hD⟩ := Uj_Dj_on_right ht hj (cStep_pos ht).le le_rfl
  rw [hU, hD]; unfold W; linarith [κ_mul_cStep ht]

private lemma isPiece_Sj {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    IsPiece (Sj t ht j) :=
  isPiece_strip (aj_lt_cStep ht hj) (continuous_Dj ht j) (continuous_Uj ht j)
    (fun _ hx => Dj_lt_Uj ht hj hx) (Dj_eq_Uj_left ht hj) (Dj_eq_Uj_right ht hj)

private lemma mem_Sj_iff {t : ℕ} (ht : 2 ≤ t) (j : ℕ) (z : ℂ) :
    z ∈ Sj t ht j ↔
      z + v t (-(2 * (j : ℤ) + 1)) ∈ regularPolygon (2 * t) ∧
      z + v t (-1) ∈ regularPolygon (2 * t) ∧
      fP t ht (z.re + c1 t) - s1 t ≤ z.im := by
  have hvj_re : (v t (-(2 * (j : ℤ) + 1))).re = xj t j := by
    rw [v_re]; unfold xj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
      -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.cos_neg]
  have hvj_im : (v t (-(2 * (j : ℤ) + 1))).im = -yj t j := by
    rw [v_im]; unfold yj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
      -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.sin_neg]
  have hv1_re : (v t (-1)).re = c1 t := by
    rw [v_re]; unfold c1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
      push_cast; ring, Real.cos_neg]
  have hv1_im : (v t (-1)).im = -s1 t := by
    rw [v_im]; unfold s1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
      push_cast; ring, Real.sin_neg]
  rw [regularPolygon_eq ht]
  simp only [Sj, strip, Dj, Uj, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
    hvj_re, hvj_im, hv1_re, hv1_im, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨_, _, ⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h1⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    have hf1 : 0 ≤ fP t ht (z.re + xj t j) := by linarith
    have hf2 : 0 ≤ fP t ht (z.re + c1 t) := by linarith
    have hb1 := (fP_nonneg_iff ht).mp hf1
    have hb2 := (fP_nonneg_iff ht).mp hf2
    refine ⟨by unfold aj; linarith, by unfold cStep; linarith,
      ⟨⟨h5, by linarith⟩, by linarith⟩, by linarith, by linarith⟩

private noncomputable def hjIso (t j : ℕ) : ℂ ≃ᵢ ℂ :=
  rotTransIso (v t (-(2 * (j : ℤ)))) (norm_v t _) (-(v t (-(2 * (j : ℤ))) * v t (-1)))

private lemma hjIso_apply (t j : ℕ) (z : ℂ) :
    hjIso t j z = v t (-(2 * (j : ℤ))) * (z - v t (-1)) := by
  simp only [hjIso, rotTransIso, IsometryEquiv.coe_mk, Equiv.coe_fn_mk]
  ring

private noncomputable def Qset (t : ℕ) (j : ℕ) : Set ℂ :=
  regularPolygon (2 * t) ∩
    {z : ℂ | z - (v t (-1) - v t (2 * (j : ℤ) - 1)) ∈ regularPolygon (2 * t)}

private noncomputable def Pj (t : ℕ) (ht : 2 ≤ t) (j : Fin (t / 2)) : Set ℂ :=
  (hjIso t j.val).symm '' Sj t ht j.val

private lemma mem_Pj_iff {t : ℕ} (ht : 2 ≤ t) (j : Fin (t / 2)) (z : ℂ) :
    z ∈ Pj t ht j ↔ z ∈ Qset t j.val ∧
      fP t ht ((hjIso t j.val z).re + c1 t) - s1 t ≤ (hjIso t j.val z).im := by
  have him : z ∈ (hjIso t j.val).symm '' Sj t ht j.val ↔ hjIso t j.val z ∈ Sj t ht j.val := by
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro h; exact ⟨hjIso t j.val z, h, by simp⟩
  rw [Pj, him, mem_Sj_iff ht j.val]
  have h1 : hjIso t j.val z + v t (-(2 * (j.val : ℤ) + 1)) = v t (-(2 * (j.val : ℤ))) * z := by
    rw [hjIso_apply, mul_sub]
    have hv : v t (-(2 * (j.val : ℤ))) * v t (-1) = v t (-(2 * (j.val : ℤ) + 1)) := by
      rw [← v_add]; congr 1; ring
    rw [hv]; ring
  have h2 : hjIso t j.val z + v t (-1) =
      v t (-(2 * (j.val : ℤ))) * (z - (v t (-1) - v t (2 * (j.val : ℤ) - 1))) := by
    rw [hjIso_apply, mul_sub, mul_sub, mul_sub]
    have hv : v t (-(2 * (j.val : ℤ))) * v t (2 * (j.val : ℤ) - 1) = v t (-1) := by
      rw [← v_add]; congr 1; ring
    rw [hv]; ring
  rw [h1, h2, regularPolygon_mul_v ht, regularPolygon_mul_v ht]
  exact and_assoc.symm

private lemma mem_Qset_succ_iff {t : ℕ} (ht : 2 ≤ t) (j : ℕ) (z : ℂ) :
    z ∈ Qset t (j + 1) ↔
      z ∈ regularPolygon (2 * t) ∧ hjIso t j z + v t 1 ∈ regularPolygon (2 * t) := by
  have h : hjIso t j z + v t 1 =
      v t (-(2 * (j : ℤ))) * (z - (v t (-1) - v t (2 * ((j + 1 : ℕ) : ℤ) - 1))) := by
    rw [hjIso_apply, mul_sub, mul_sub, mul_sub]
    have hv : v t (-(2 * (j : ℤ))) * v t (2 * ((j + 1 : ℕ) : ℤ) - 1) = v t 1 := by
      rw [← v_add]; congr 1; push_cast; ring
    rw [hv]; ring
  rw [Qset, Set.mem_inter_iff, Set.mem_ofPred_eq, h, regularPolygon_mul_v ht]

private lemma fP_strict_right_of_xj {t j : ℕ} (ht : 2 ≤ t) (hj : j + 1 < t / 2) {u : ℝ}
    (hu : 0 < u) : fP t ht (u + xj t j) < yj t j + κ t * u := by
  have h2j1 : 2 * j + 1 < t := by omega
  let m : Fin t := ⟨2 * j + 1, h2j1⟩
  have hle : fP t ht (u + xj t j) ≤ ℓ t m (u + xj t j) := fP_le_ell ht m _
  have hval : ℓ t m (xj t j) = yj t j := by
    simpa [m, xj, yj] using ell_eval_left ht m
  have hdiff : ℓ t m (u + xj t j) - ℓ t m (xj t j) =
      -(Real.cos (θ t ((m : ℝ) + 1 / 2)) / Real.sin (θ t ((m : ℝ) + 1 / 2))) * u := by
    unfold ℓ; ring
  have hslope_lt : -(Real.cos (θ t ((m : ℝ) + 1 / 2)) / Real.sin (θ t ((m : ℝ) + 1 / 2))) < κ t := by
    unfold κ
    have hs1 : 0 < Real.sin (θ t (1 / 2)) := sin_θ_pos ht (by norm_num) (half_lt_t ht)
    have hsm : 0 < Real.sin (θ t ((m : ℝ) + 1 / 2)) := sin_ell_pos ht m
    rw [← neg_div, div_lt_div_iff₀ hsm hs1]
    have hadd : Real.sin (θ t ((2 * j + 2 : ℕ) : ℝ)) =
        Real.sin (θ t ((m : ℝ) + 1 / 2)) * Real.cos (θ t (1 / 2)) +
        Real.cos (θ t ((m : ℝ) + 1 / 2)) * Real.sin (θ t (1 / 2)) := by
      have : θ t ((2 * j + 2 : ℕ) : ℝ) = θ t ((m : ℝ) + 1 / 2) + θ t (1 / 2) := by
        dsimp only [m]; unfold θ; push_cast; ring
      rw [this, Real.sin_add]
    have hpos : 0 < Real.sin (θ t ((2 * j + 2 : ℕ) : ℝ)) := by
      apply sin_θ_pos ht (by positivity)
      have : 2 * j + 2 < t := by omega
      exact_mod_cast this
    linarith
  nlinarith

private lemma Qset_antitone_step {t j : ℕ} (ht : 2 ≤ t) (hj : j + 1 < t / 2) :
    Qset t (j + 1) ⊆ Qset t j := by
  intro z hz
  rw [mem_Qset_succ_iff ht j] at hz
  refine ⟨hz.1, ?_⟩
  let w := hjIso t j z
  have hwP : w + v t (-(2 * (j : ℤ) + 1)) ∈ regularPolygon (2 * t) := by
    have h1 : w + v t (-(2 * (j : ℤ) + 1)) = v t (-(2 * (j : ℤ))) * z := by
      dsimp only [w]; rw [hjIso_apply, mul_sub]
      have hv : v t (-(2 * (j : ℤ))) * v t (-1) = v t (-(2 * (j : ℤ) + 1)) := by
        rw [← v_add]; congr 1; ring
      rw [hv]; ring
    rw [h1, regularPolygon_mul_v ht]
    exact hz.1
  have hw1 : w + v t 1 ∈ regularPolygon (2 * t) := hz.2
  have hvj_re : (v t (-(2 * (j : ℤ) + 1))).re = xj t j := by
    rw [v_re]; unfold xj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
      -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.cos_neg]
  have hvj_im : (v t (-(2 * (j : ℤ) + 1))).im = -yj t j := by
    rw [v_im]; unfold yj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
      -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.sin_neg]
  have hv1p_re : (v t 1).re = c1 t := by rw [v_re]; simp [c1]
  have hv1p_im : (v t 1).im = s1 t := by rw [v_im]; simp [s1]
  have hv1m_re : (v t (-1)).re = c1 t := by
    rw [v_re]; unfold c1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
      push_cast; ring, Real.cos_neg]
  have hv1m_im : (v t (-1)).im = -s1 t := by
    rw [v_im]; unfold s1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
      push_cast; ring, Real.sin_neg]
  rw [regularPolygon_eq ht] at hwP hw1
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hvj_re, hvj_im,
    hv1p_re, hv1p_im] at hwP hw1
  have hw_le0 : w.re ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hfp1_nn : 0 ≤ fP t ht (w.re + c1 t) := by linarith [hw1.1, hw1.2]
    have hwc1_le1 : w.re + c1 t ≤ 1 := ((fP_nonneg_iff ht).mp hfp1_nn).2
    have hfc1 : fP t ht (w.re + c1 t) = s1 t - κ t * w.re := by
      rw [fP_on_right_edge ht (by linarith) hwc1_le1]
      have hκc := κ_mul_cStep ht
      unfold cStep at hκc; linarith
    have hstrict := fP_strict_right_of_xj ht hj hpos
    linarith [hwP.1, hw1.2]
  have hxb := xj_bounds ht (show j < t / 2 by omega)
  have hΔ : 0 ≤ c1 t - xj t j := by linarith [hxb.2]
  have hdiff := fP_diff_antitone ht (u := w.re + xj t j) (w := xj t j) (Δ := c1 t - xj t j)
    (by linarith) hΔ
  have hsimp1 : xj t j + (c1 t - xj t j) = c1 t := by ring
  have hsimp2 : w.re + xj t j + (c1 t - xj t j) = w.re + c1 t := by ring
  rw [hsimp1, hsimp2, fP_c1 ht, fP_xj ht (by omega)] at hdiff
  have hw_m1 : w + v t (-1) ∈ regularPolygon (2 * t) := by
    rw [regularPolygon_eq ht]
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hv1m_re, hv1m_im]
    exact ⟨by linarith [hwP.1], by linarith [hw1.2, s1_pos ht]⟩
  have hback : w + v t (-1) =
      v t (-(2 * (j : ℤ))) * (z - (v t (-1) - v t (2 * (j : ℤ) - 1))) := by
    dsimp only [w]; rw [hjIso_apply, mul_sub, mul_sub, mul_sub]
    have hv : v t (-(2 * (j : ℤ))) * v t (2 * (j : ℤ) - 1) = v t (-1) := by
      rw [← v_add]; congr 1; ring
    rw [hv]; ring
  rw [hback, regularPolygon_mul_v ht] at hw_m1
  exact hw_m1

private lemma Qset_antitone {t : ℕ} (ht : 2 ≤ t) {i j : ℕ} (hij : i ≤ j) (hj : j < t / 2) :
    Qset t j ⊆ Qset t i := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | @step m hm ih =>
    exact (Qset_antitone_step ht (by omega)).trans (ih (by omega))

private lemma fP_last_piece_sum_le {t : ℕ} (ht : 2 ≤ t) (u : ℝ) :
    fP t ht (u + c1 t) + fP t ht (u + xj t (t / 2 - 1)) ≤ s1 t + yj t (t / 2 - 1) := by
  have hkpos : 1 ≤ t / 2 := by omega
  by_cases heven : t % 2 = 0
  · have hidx : 2 * (t / 2 - 1) + 1 = t - 1 := by omega
    have hidxR : 2 * ((t / 2 - 1 : ℕ) : ℝ) + 1 = ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hidx
    have hxj : xj t (t / 2 - 1) = -c1 t := by
      unfold xj c1
      rw [hidxR]
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      have hsub : θ t ((t - 1 : ℕ) : ℝ) = Real.pi - θ t 1 := by
        have : 1 ≤ t := by omega
        rw [Nat.cast_sub this]; unfold θ; push_cast; field_simp [ht0]
      rw [hsub, Real.cos_pi_sub]
    have hyj : yj t (t / 2 - 1) = s1 t := by
      unfold yj s1
      rw [hidxR]
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      have hsub : θ t ((t - 1 : ℕ) : ℝ) = Real.pi - θ t 1 := by
        have : 1 ≤ t := by omega
        rw [Nat.cast_sub this]; unfold θ; push_cast; field_simp [ht0]
      rw [hsub, Real.sin_pi_sub]
    rw [hxj, hyj]
    have h1 := (fP_le_ell ht ⟨0, by omega⟩ (u + c1 t)).trans (le_of_eq (ell_zero ht _))
    have h2 := (fP_le_ell ht ⟨t - 1, by omega⟩ (u + -c1 t)).trans (le_of_eq (ell_last ht _))
    have hκc := κ_mul_cStep ht
    unfold cStep at hκc
    linarith
  · have ht3 : 3 ≤ t := by omega
    have hidx : 2 * (t / 2 - 1) + 1 = t - 2 := by omega
    have hidxR : 2 * ((t / 2 - 1 : ℕ) : ℝ) + 1 = ((t - 2 : ℕ) : ℝ) := by exact_mod_cast hidx
    let m1 : Fin t := ⟨1, by omega⟩
    let m2 : Fin t := ⟨t - 2, by omega⟩
    have h1 := fP_le_ell ht m1 (u + c1 t)
    have h2 := fP_le_ell ht m2 (u + xj t (t / 2 - 1))
    have hval1 : ℓ t m1 (c1 t) = s1 t := by simpa [m1, c1, s1] using ell_eval_left ht m1
    have hval2 : ℓ t m2 (xj t (t / 2 - 1)) = yj t (t / 2 - 1) := by
      have := ell_eval_left ht m2
      simpa [m2, xj, yj, hidxR] using this
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have hang : θ t ((m2 : ℝ) + 1 / 2) = Real.pi - θ t ((m1 : ℝ) + 1 / 2) := by
      dsimp only [m1, m2]
      have hle : 2 ≤ t := by omega
      rw [Nat.cast_sub hle]
      unfold θ; push_cast; field_simp [ht0]; ring
    have hdiff1 : ℓ t m1 (u + c1 t) - ℓ t m1 (c1 t) =
        -(Real.cos (θ t ((m1 : ℝ) + 1 / 2)) / Real.sin (θ t ((m1 : ℝ) + 1 / 2))) * u := by
      unfold ℓ; ring
    have hdiff2 : ℓ t m2 (u + xj t (t / 2 - 1)) - ℓ t m2 (xj t (t / 2 - 1)) =
        (Real.cos (θ t ((m1 : ℝ) + 1 / 2)) / Real.sin (θ t ((m1 : ℝ) + 1 / 2))) * u := by
      unfold ℓ
      rw [hang, Real.cos_pi_sub, Real.sin_pi_sub]
      ring
    linarith

private lemma Pj_last_eq_Qset {t : ℕ} (ht : 2 ≤ t) :
    Pj t ht ⟨t / 2 - 1, by omega⟩ = Qset t (t / 2 - 1) := by
  ext z
  rw [mem_Pj_iff ht]
  constructor
  · exact fun h => h.1
  · intro hz
    refine ⟨hz, ?_⟩
    let j := t / 2 - 1
    let w := hjIso t j z
    have hwP : w + v t (-(2 * (j : ℤ) + 1)) ∈ regularPolygon (2 * t) := by
      have h1 : w + v t (-(2 * (j : ℤ) + 1)) = v t (-(2 * (j : ℤ))) * z := by
        dsimp only [w]; rw [hjIso_apply, mul_sub]
        have hv : v t (-(2 * (j : ℤ))) * v t (-1) = v t (-(2 * (j : ℤ) + 1)) := by
          rw [← v_add]; congr 1; ring
        rw [hv]; ring
      rw [h1, regularPolygon_mul_v ht]
      exact hz.1
    have hvj_re : (v t (-(2 * (j : ℤ) + 1))).re = xj t j := by
      rw [v_re]; unfold xj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
        -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.cos_neg]
    have hvj_im : (v t (-(2 * (j : ℤ) + 1))).im = -yj t j := by
      rw [v_im]; unfold yj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
        -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.sin_neg]
    rw [regularPolygon_eq ht] at hwP
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hvj_re, hvj_im] at hwP
    have hsum := fP_last_piece_sum_le ht w.re
    linarith [hwP.1]

private lemma partitions_Pj {t : ℕ} (ht : 2 ≤ t) :
    Partitions (Pj t ht) (regularPolygon (2 * t)) := by
  have hkpos : 0 < t / 2 := by omega
  constructor
  · apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun j z hz => ?_
      exact ((mem_Pj_iff ht j z).mp hz).1.1
    · intro z hz
      have hQ0 : z ∈ Qset t 0 := by
        refine ⟨hz, ?_⟩
        simpa [sub_self] using hz
      have hdesc : ∀ d n : ℕ, n + d = t / 2 - 1 → z ∈ Qset t n →
          ∃ j : Fin (t / 2), z ∈ Pj t ht j := by
        intro d
        induction d with
        | zero =>
          intro n hn hQn
          have hne : n = t / 2 - 1 := by omega
          refine ⟨⟨t / 2 - 1, by omega⟩, ?_⟩
          rw [Pj_last_eq_Qset ht]
          exact hne ▸ hQn
        | succ d ih =>
          intro n hn hQn
          by_cases hnext : z ∈ Qset t (n + 1)
          · exact ih (n + 1) (by omega) hnext
          · refine ⟨⟨n, by omega⟩, ?_⟩
            rw [mem_Pj_iff ht]
            refine ⟨hQn, ?_⟩
            rw [mem_Qset_succ_iff ht] at hnext
            have hnot1 : hjIso t n z + v t 1 ∉ regularPolygon (2 * t) := fun h => hnext ⟨hz, h⟩
            rw [regularPolygon_eq ht] at hnot1
            have hv1p_re : (v t 1).re = c1 t := by rw [v_re]; simp [c1]
            have hv1p_im : (v t 1).im = s1 t := by rw [v_im]; simp [s1]
            simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hv1p_re, hv1p_im,
              not_and_or, not_le] at hnot1
            rcases hnot1 with hlo | hhi
            · exfalso
              have hQ : hjIso t n z + v t (-1) ∈ regularPolygon (2 * t) := by
                have h2 : hjIso t n z + v t (-1) =
                    v t (-(2 * (n : ℤ))) * (z - (v t (-1) - v t (2 * (n : ℤ) - 1))) := by
                  rw [hjIso_apply, mul_sub, mul_sub, mul_sub]
                  have hv : v t (-(2 * (n : ℤ))) * v t (2 * (n : ℤ) - 1) = v t (-1) := by
                    rw [← v_add]; congr 1; ring
                  rw [hv]; ring
                rw [h2, regularPolygon_mul_v ht]
                exact hQn.2
              rw [regularPolygon_eq ht] at hQ
              have hv1m_re : (v t (-1)).re = c1 t := by
                rw [v_re]; unfold c1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
                  push_cast; ring, Real.cos_neg]
              have hv1m_im : (v t (-1)).im = -s1 t := by
                rw [v_im]; unfold s1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
                  push_cast; ring, Real.sin_neg]
              simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hv1m_re, hv1m_im] at hQ
              linarith [hQ.1, s1_pos ht]
            · linarith
      obtain ⟨j, hj⟩ := hdesc (t / 2 - 1) 0 (by omega) hQ0
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have haux : ∀ (a b : Fin (t / 2)), a.val < b.val →
        z ∈ interior (Pj t ht a) → z ∈ interior (Pj t ht b) → False := by
      intro a b hlt hza hzb
      have hzb_mem : z ∈ Qset t b.val := ((mem_Pj_iff ht b z).mp (interior_subset hzb)).1
      have hza_succ : z ∈ Qset t (a.val + 1) := Qset_antitone ht (by omega) b.isLt hzb_mem
      rw [mem_Qset_succ_iff ht] at hza_succ
      have hw1 : hjIso t a.val z + v t 1 ∈ regularPolygon (2 * t) := hza_succ.2
      rw [regularPolygon_eq ht] at hw1
      have hv1p_re : (v t 1).re = c1 t := by rw [v_re]; simp [c1]
      have hv1p_im : (v t 1).im = s1 t := by rw [v_im]; simp [s1]
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hv1p_re, hv1p_im] at hw1
      have hopen : hjIso t a.val z ∈ stripOpen (aj t a.val) (cStep t) (Dj t ht a.val) (Uj t ht a.val) := by
        rw [← interior_strip (continuous_Dj ht a.val) (continuous_Uj ht a.val)]
        change hjIso t a.val z ∈ interior (Sj t ht a.val)
        have hgh : (hjIso t a.val : ℂ → ℂ) = (hjIso t a.val).toHomeomorph := rfl
        have him_eq : hjIso t a.val '' Pj t ht a = Sj t ht a.val := by
          ext w
          simp only [Pj, Set.mem_image]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
          · intro hw; exact ⟨(hjIso t a.val).symm w, ⟨w, hw, rfl⟩, by simp⟩
        rw [← him_eq, hgh, ← (hjIso t a.val).toHomeomorph.image_interior]
        exact Set.mem_image_of_mem _ hza
      have hgt : fP t ht ((hjIso t a.val z).re + c1 t) - s1 t < (hjIso t a.val z).im := by
        have hD : fP t ht ((hjIso t a.val z).re + c1 t) - s1 t ≤ Dj t ht a.val (hjIso t a.val z).re := by
          unfold Dj
          exact (le_max_left _ _).trans (le_max_left _ _)
        linarith [hopen.2.2.1]
      linarith [hw1.2]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact haux i j hlt hzi hzj
    · exact haux j i hgt hzj hzi

-- ============================================================================
-- Section 4: Assembled monotile T, piece partition, and IsPolygon T
-- ============================================================================

private noncomputable def sh (t : ℕ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => sh t j + ⟨aj t j, yj t j - W t⟩

private noncomputable def Xgrid (t j : ℕ) : ℝ := (sh t j).re
private noncomputable def Ygrid (t j : ℕ) : ℝ := (sh t j).im

private lemma Xgrid_zero (t : ℕ) : Xgrid t 0 = 0 := rfl
private lemma Ygrid_zero (t : ℕ) : Ygrid t 0 = 0 := rfl

private lemma Xgrid_succ (t j : ℕ) : Xgrid t (j + 1) = Xgrid t j + aj t j := by
  simp [Xgrid, sh]

private lemma Ygrid_succ (t j : ℕ) : Ygrid t (j + 1) = Ygrid t j + yj t j - W t := by
  simp [Ygrid, sh]; ring

private lemma Xgrid_step_le {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    Xgrid t (j + 1) + cStep t ≤ Xgrid t j := by
  rw [Xgrid_succ]
  linarith [aj_add_cStep_le_zero ht hj]

private lemma Xgrid_antitone {t : ℕ} (ht : 2 ≤ t) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ t / 2) :
    Xgrid t j ≤ Xgrid t i := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hstep := Xgrid_step_le ht (by omega : m < t / 2)
    have hc := cStep_pos ht
    linarith [ih (by omega)]

private lemma Xgrid_strictAnti {t : ℕ} (ht : 2 ≤ t) {i j : ℕ} (hij : i < j) (hj : j ≤ t / 2) :
    Xgrid t j < Xgrid t i := by
  have h1 := Xgrid_step_le ht (by omega : i < t / 2)
  have h2 := Xgrid_antitone ht (show i + 1 ≤ j by omega) hj
  have hc := cStep_pos ht
  linarith

private noncomputable def Ush (t : ℕ) (ht : 2 ≤ t) (j : ℕ) (x : ℝ) : ℝ :=
  Uj t ht j (x - Xgrid t j) + Ygrid t j

private noncomputable def Dsh (t : ℕ) (ht : 2 ≤ t) (j : ℕ) (x : ℝ) : ℝ :=
  Dj t ht j (x - Xgrid t j) + Ygrid t j

private noncomputable def Tj (t : ℕ) (ht : 2 ≤ t) (j : ℕ) : Set ℂ :=
  strip (Xgrid t (j + 1)) (Xgrid t j + cStep t) (Dsh t ht j) (Ush t ht j)

private lemma continuous_Ush {t : ℕ} (ht : 2 ≤ t) (j : ℕ) : Continuous (Ush t ht j) :=
  ((continuous_Uj ht j).comp (continuous_id.sub continuous_const)).add continuous_const

private lemma continuous_Dsh {t : ℕ} (ht : 2 ≤ t) (j : ℕ) : Continuous (Dsh t ht j) :=
  ((continuous_Dj ht j).comp (continuous_id.sub continuous_const)).add continuous_const

private noncomputable def gIso (t : ℕ) (j : Fin (t / 2)) : ℂ ≃ᵢ ℂ :=
  (hjIso t j.val).trans (transIso (sh t j.val))

private lemma gIso_image_Pj {t : ℕ} (ht : 2 ≤ t) (j : Fin (t / 2)) :
    gIso t j '' Pj t ht j = Tj t ht j.val := by
  have h1 : gIso t j '' Pj t ht j = transIso (sh t j.val) '' Sj t ht j.val := by
    ext z
    simp only [gIso, Pj, IsometryEquiv.trans_apply, Set.mem_image]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(hjIso t j.val).symm u, ⟨u, hu, rfl⟩, by simp⟩
  rw [h1]
  ext z
  simp only [transIso, IsometryEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_image, Tj, Sj,
    strip, Dsh, Ush, Set.mem_ofPred_eq, Xgrid_succ]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Xgrid, Ygrid]
    have hsub : u.re + (sh t j.val).re - (sh t j.val).re = u.re := by ring
    rw [hsub]
    exact ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨z - sh t j.val, ?_, by ring⟩
    simp only [Complex.sub_re, Complex.sub_im]
    exact ⟨by unfold Xgrid at h1; linarith, by unfold Xgrid at h2; linarith,
      by unfold Xgrid Ygrid at h3; linarith, by unfold Xgrid Ygrid at h4; linarith⟩

private lemma Ush_Dsh_overlap {t j : ℕ} (ht : 2 ≤ t) (hj : j + 1 < t / 2) {x : ℝ}
    (hx1 : Xgrid t (j + 1) ≤ x) (hx2 : x ≤ Xgrid t (j + 1) + cStep t) :
    Ush t ht (j + 1) x = Dsh t ht j x ∧
    Ush t ht j x - Dsh t ht (j + 1) x = W t := by
  have hL := Uj_Dj_on_left ht (by omega : j < t / 2) (x := x - Xgrid t j)
    (by rw [Xgrid_succ] at hx1; linarith) (by rw [Xgrid_succ] at hx2; linarith)
  have hR := Uj_Dj_on_right ht hj (x := x - Xgrid t (j + 1)) (by linarith) (by linarith)
  unfold Ush Dsh
  rw [hL.1, hL.2, hR.1, hR.2, Ygrid_succ, Xgrid_succ]
  have hsub : x - Xgrid t j - aj t j = x - (Xgrid t j + aj t j) := by ring
  rw [hsub]
  constructor <;> ring

private noncomputable def Upart (t : ℕ) (ht : 2 ≤ t) : ℕ → ℝ → ℝ
  | 0, x => Ush t ht 0 x
  | m + 1, x => if x ≤ Xgrid t (m + 1) then Ush t ht (m + 1) x else Upart t ht m x

private noncomputable def Dpart (t : ℕ) (ht : 2 ≤ t) : ℕ → ℝ → ℝ
  | 0, x => Dsh t ht 0 x
  | m + 1, x => if x ≤ Xgrid t (m + 1) + cStep t then Dsh t ht (m + 1) x else Dpart t ht m x

private lemma Upart_eq_Ush_on_left {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx : x ≤ Xgrid t m) : Upart t ht m x = Ush t ht m x := by
  cases m with
  | zero => rfl
  | succ m => simp [Upart, hx]

private lemma Dpart_eq_Dsh_on_left {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx : x ≤ Xgrid t m + cStep t) : Dpart t ht m x = Dsh t ht m x := by
  cases m with
  | zero => rfl
  | succ m => simp [Dpart, hx]

private lemma Upart_eq_Ush_at_join {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m + 1 < t / 2) :
    Upart t ht m (Xgrid t (m + 1)) = Ush t ht (m + 1) (Xgrid t (m + 1)) := by
  have hle : Xgrid t (m + 1) ≤ Xgrid t m := Xgrid_antitone ht (Nat.le_succ m) (by omega)
  rw [Upart_eq_Ush_on_left ht m (by omega) hle]
  have hL := Uj_Dj_on_left ht (by omega : m < t / 2) (x := aj t m) le_rfl (by linarith [cStep_pos ht])
  have hR := Uj_Dj_on_right ht hm (x := 0) le_rfl (cStep_pos ht).le
  unfold Ush
  rw [Xgrid_succ, Ygrid_succ]
  have h1 : Xgrid t m + aj t m - Xgrid t m = aj t m := by ring
  have h2 : Xgrid t m + aj t m - (Xgrid t m + aj t m) = 0 := by ring
  rw [h1, h2, hL.1, hR.1]
  ring

private lemma Dpart_eq_Dsh_at_join {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m + 1 < t / 2) :
    Dpart t ht m (Xgrid t (m + 1) + cStep t) = Dsh t ht (m + 1) (Xgrid t (m + 1) + cStep t) := by
  have hle : Xgrid t (m + 1) + cStep t ≤ Xgrid t m + cStep t := by
    have := Xgrid_antitone ht (Nat.le_succ m) (by omega); linarith
  rw [Dpart_eq_Dsh_on_left ht m (by omega) hle]
  have hL := Uj_Dj_on_left ht (by omega : m < t / 2) (x := aj t m + cStep t)
    (by linarith [cStep_pos ht]) le_rfl
  have hR := Uj_Dj_on_right ht hm (x := cStep t) (cStep_pos ht).le le_rfl
  unfold Dsh
  rw [Xgrid_succ, Ygrid_succ]
  have h1 : Xgrid t m + aj t m + cStep t - Xgrid t m = aj t m + cStep t := by ring
  have h2 : Xgrid t m + aj t m + cStep t - (Xgrid t m + aj t m) = cStep t := by ring
  rw [h1, h2, hL.2, hR.2]
  have hκc := κ_mul_cStep ht
  unfold W
  linarith

private lemma continuous_Upart {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    Continuous (Upart t ht m) := by
  induction m with
  | zero => exact continuous_Ush ht 0
  | succ m ih =>
    change Continuous (fun x => if x ≤ Xgrid t (m + 1) then Ush t ht (m + 1) x else Upart t ht m x)
    refine continuous_if_le continuous_id continuous_const (continuous_Ush ht (m + 1)).continuousOn
      (ih (by omega)).continuousOn ?_
    intro x hx
    rw [hx]
    exact (Upart_eq_Ush_at_join ht m hm).symm

private lemma continuous_Dpart {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    Continuous (Dpart t ht m) := by
  induction m with
  | zero => exact continuous_Dsh ht 0
  | succ m ih =>
    change Continuous (fun x =>
      if x ≤ Xgrid t (m + 1) + cStep t then Dsh t ht (m + 1) x else Dpart t ht m x)
    refine continuous_if_le continuous_id continuous_const (continuous_Dsh ht (m + 1)).continuousOn
      (ih (by omega)).continuousOn ?_
    intro x hx
    rw [hx]
    exact (Dpart_eq_Dsh_at_join ht m hm).symm

private lemma strip_part_eq_union {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    strip (Xgrid t (m + 1)) (cStep t) (Dpart t ht m) (Upart t ht m) =
      ⋃ j ∈ Finset.range (m + 1), Tj t ht j := by
  induction m with
  | zero =>
    simp [Upart, Dpart, Tj, Xgrid_zero]
  | succ m ih =>
    have hprev := ih (by omega)
    have hsplit : (⋃ j ∈ Finset.range (m + 2), Tj t ht j) =
        (⋃ j ∈ Finset.range (m + 1), Tj t ht j) ∪ Tj t ht (m + 1) := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨j, hj, hz⟩
        by_cases hlt : j < m + 1
        · exact Or.inl ⟨j, hlt, hz⟩
        · exact Or.inr ((show j = m + 1 by omega) ▸ hz)
      · rintro (⟨j, hj, hz⟩ | hz)
        · exact ⟨j, by omega, hz⟩
        · exact ⟨m + 1, by omega, hz⟩
    rw [hsplit, ← hprev]
    have hXm_le : Xgrid t (m + 1) ≤ Xgrid t m := Xgrid_antitone ht (Nat.le_succ m) (by omega)
    have hXm1_le : Xgrid t (m + 2) + cStep t ≤ Xgrid t (m + 1) := Xgrid_step_le ht hm
    have hstep_m : Xgrid t (m + 1) + cStep t ≤ Xgrid t m := Xgrid_step_le ht (by omega)
    have hc := cStep_pos ht
    ext z
    simp only [strip, Tj, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hx1 : z.re < Xgrid t (m + 1)
    · have hU : Upart t ht (m + 1) z.re = Ush t ht (m + 1) z.re := by simp [Upart, hx1.le]
      have hD : Dpart t ht (m + 1) z.re = Dsh t ht (m + 1) z.re := by
        simp [Dpart, show z.re ≤ Xgrid t (m + 1) + cStep t by linarith]
      rw [hU, hD]
      constructor
      · rintro ⟨ha, _, hDz, hUz⟩
        exact Or.inr ⟨ha, by linarith, hDz, hUz⟩
      · rintro (⟨hbad, _⟩ | ⟨ha, hb, hDz, hUz⟩)
        · linarith
        · have hle0 : Xgrid t (m + 1) ≤ 0 := by
            rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) (by omega)
          exact ⟨ha, by linarith, hDz, hUz⟩
    · push Not at hx1
      by_cases hx2 : z.re ≤ Xgrid t (m + 1) + cStep t
      · have hU_eq : Upart t ht m z.re = Ush t ht m z.re :=
          Upart_eq_Ush_on_left ht m (by omega) (by linarith)
        have hD_eq : Dpart t ht m z.re = Dsh t ht m z.re :=
          Dpart_eq_Dsh_on_left ht m (by omega) (by linarith)
        have hov := Ush_Dsh_overlap ht hm hx1 hx2
        have hU : Upart t ht (m + 1) z.re = Ush t ht m z.re := by
          by_cases heq : z.re = Xgrid t (m + 1)
          · rw [heq]
            change (if Xgrid t (m + 1) ≤ Xgrid t (m + 1) then Ush t ht (m + 1) (Xgrid t (m + 1))
              else Upart t ht m (Xgrid t (m + 1))) = Ush t ht m (Xgrid t (m + 1))
            simp only [le_refl, ↓reduceIte]
            rw [← heq, ← hU_eq, heq, Upart_eq_Ush_at_join ht m hm]
          · have hgt : ¬ (z.re ≤ Xgrid t (m + 1)) := not_le.mpr (lt_of_le_of_ne hx1 (Ne.symm heq))
            simp only [Upart, hgt, ↓reduceIte, hU_eq]
        have hD : Dpart t ht (m + 1) z.re = Dsh t ht (m + 1) z.re := by simp [Dpart, hx2]
        rw [hU, hD, hU_eq, hD_eq]
        have hle0 : Xgrid t (m + 1) ≤ 0 := by
          rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) (by omega)
        constructor
        · rintro ⟨_, _, hDz, hUz⟩
          by_cases hmid : Dsh t ht m z.re ≤ z.im
          · exact Or.inl ⟨hx1, by linarith, hmid, hUz⟩
          · exact Or.inr ⟨by linarith, hx2, hDz, by linarith [hov.1]⟩
        · rintro (⟨_, hb, hDz, hUz⟩ | ⟨ha, _, hDz, hUz⟩)
          · have hDle : Dsh t ht (m + 1) z.re ≤ Dsh t ht m z.re := by
              have hle := Dj_lt_Uj ht hm (x := z.re - Xgrid t (m + 1))
              have hR := Uj_Dj_on_right ht hm (x := z.re - Xgrid t (m + 1)) (by linarith) (by linarith)
              have hκc := κ_mul_cStep ht
              have hDsh_le : Dsh t ht (m + 1) z.re ≤ Ush t ht (m + 1) z.re := by
                unfold Dsh Ush; rw [hR.1, hR.2]; unfold W; nlinarith [κ_pos ht]
              linarith [hov.1]
            exact ⟨by linarith, hb, by linarith, hUz⟩
          · have hUle : Ush t ht (m + 1) z.re ≤ Ush t ht m z.re := by
              have hL := Uj_Dj_on_left ht (by omega : m < t / 2) (x := z.re - Xgrid t m)
                (by rw [Xgrid_succ] at hx1; linarith) (by rw [Xgrid_succ] at hx2; linarith)
              have hDleU : Dsh t ht m z.re ≤ Ush t ht m z.re := by
                unfold Dsh Ush; rw [hL.1, hL.2]; rw [Xgrid_succ] at hx1; nlinarith [κ_pos ht]
              linarith [hov.1]
            exact ⟨ha, by linarith, hDz, by linarith⟩
      · push Not at hx2
        have hU : Upart t ht (m + 1) z.re = Upart t ht m z.re := by
          simp [Upart, show ¬ (z.re ≤ Xgrid t (m + 1)) by linarith]
        have hD : Dpart t ht (m + 1) z.re = Dpart t ht m z.re := by
          simp [Dpart, show ¬ (z.re ≤ Xgrid t (m + 1) + cStep t) by linarith]
        rw [hU, hD]
        constructor
        · rintro ⟨_, hb, hDz, hUz⟩
          exact Or.inl ⟨hx1, hb, hDz, hUz⟩
        · rintro (⟨_, hb, hDz, hUz⟩ | ⟨_, hbad, _⟩)
          · exact ⟨by linarith, hb, hDz, hUz⟩
          · linarith

private lemma Upart_Dpart_on_right {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx1 : 0 ≤ x) (hx2 : x ≤ cStep t) :
    Upart t ht m x = W t - κ t * x ∧ Dpart t ht m x = κ t * x := by
  induction m with
  | zero =>
    have hR := Uj_Dj_on_right ht (by omega : 0 < t / 2) hx1 hx2
    simp only [Upart, Dpart, Ush, Dsh, Xgrid_zero, Ygrid_zero, sub_zero, add_zero]
    exact hR
  | succ m ih =>
    have hstep := Xgrid_step_le ht (by omega : 0 < t / 2)
    have hXm1 : Xgrid t (m + 1) + cStep t ≤ 0 := by
      have h1 := Xgrid_antitone ht (show 1 ≤ m + 1 by omega) (by omega)
      rw [Xgrid_zero] at hstep
      linarith
    have hc := cStep_pos ht
    have hU : Upart t ht (m + 1) x = Upart t ht m x := by
      simp [Upart, show ¬ (x ≤ Xgrid t (m + 1)) by linarith]
    have hD : Dpart t ht (m + 1) x = Dpart t ht m x := by
      by_cases heq : x = Xgrid t (m + 1) + cStep t
      · rw [heq]
        change (if Xgrid t (m + 1) + cStep t ≤ Xgrid t (m + 1) + cStep t then
          Dsh t ht (m + 1) (Xgrid t (m + 1) + cStep t) else Dpart t ht m (Xgrid t (m + 1) + cStep t)) =
          Dpart t ht m (Xgrid t (m + 1) + cStep t)
        simp only [le_refl, ↓reduceIte]
        exact (Dpart_eq_Dsh_at_join ht m hm).symm
      · simp [Dpart, show ¬ (x ≤ Xgrid t (m + 1) + cStep t) by
          exact not_le.mpr (lt_of_le_of_ne (by linarith) (Ne.symm heq))]
    rw [hU, hD]
    exact ih (by omega)

private lemma Upart_Dpart_on_left {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx1 : Xgrid t (m + 1) ≤ x) (hx2 : x ≤ Xgrid t (m + 1) + cStep t) :
    Upart t ht m x = Ygrid t (m + 1) + W t + κ t * (x - Xgrid t (m + 1)) ∧
    Dpart t ht m x = Ygrid t (m + 1) + W t - κ t * (x - Xgrid t (m + 1)) := by
  have hstep := Xgrid_step_le ht hm
  have hU := Upart_eq_Ush_on_left ht m hm (x := x) (by linarith)
  have hD := Dpart_eq_Dsh_on_left ht m hm (x := x) (by linarith [cStep_pos ht])
  rw [hU, hD]
  have hL := Uj_Dj_on_left ht hm (x := x - Xgrid t m)
    (by rw [Xgrid_succ] at hx1; linarith) (by rw [Xgrid_succ] at hx2; linarith)
  unfold Ush Dsh
  rw [hL.1, hL.2, Xgrid_succ, Ygrid_succ]
  have hsub : x - Xgrid t m - aj t m = x - (Xgrid t m + aj t m) := by ring
  rw [hsub]
  constructor <;> ring

private lemma Upart_sub_Dpart_mid {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx1 : Xgrid t (m + 1) + cStep t ≤ x) (hx2 : x ≤ 0) :
    Upart t ht m x - Dpart t ht m x = W t := by
  induction m with
  | zero =>
    have hM := Uj_Dj_on_mid ht (by omega : 0 < t / 2) (x := x)
      (by rw [Xgrid_succ, Xgrid_zero, zero_add] at hx1; exact hx1) hx2
    simp only [Upart, Dpart, Ush, Dsh, Xgrid_zero, Ygrid_zero, sub_zero, add_zero]
    rw [hM.1, hM.2]; unfold W; ring
  | succ m ih =>
    by_cases h1 : x ≤ Xgrid t (m + 1)
    · have hU : Upart t ht (m + 1) x = Ush t ht (m + 1) x := by simp [Upart, h1]
      have hD : Dpart t ht (m + 1) x = Dsh t ht (m + 1) x := by
        simp [Dpart, show x ≤ Xgrid t (m + 1) + cStep t by linarith [cStep_pos ht]]
      rw [hU, hD]
      have hM := Uj_Dj_on_mid ht hm (x := x - Xgrid t (m + 1))
        (by rw [Xgrid_succ] at hx1; linarith) (by linarith)
      unfold Ush Dsh
      rw [hM.1, hM.2]; unfold W; ring
    · push Not at h1
      by_cases h2 : x ≤ Xgrid t (m + 1) + cStep t
      · have hU : Upart t ht (m + 1) x = Upart t ht m x := by
          simp [Upart, not_le.mpr h1]
        have hD : Dpart t ht (m + 1) x = Dsh t ht (m + 1) x := by simp [Dpart, h2]
        have hUm : Upart t ht m x = Ush t ht m x :=
          Upart_eq_Ush_on_left ht m (by omega) (by linarith [Xgrid_step_le ht (by omega : m < t / 2)])
        rw [hU, hD, hUm]
        exact (Ush_Dsh_overlap ht hm h1.le h2).2
      · push Not at h2
        have hU : Upart t ht (m + 1) x = Upart t ht m x := by
          simp [Upart, not_le.mpr h1]
        have hD : Dpart t ht (m + 1) x = Dpart t ht m x := by
          simp [Dpart, not_le.mpr h2]
        rw [hU, hD]
        exact ih (by omega) h2.le

private lemma Dpart_lt_Upart {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx : x ∈ Set.Ioo (Xgrid t (m + 1)) (cStep t)) :
    Dpart t ht m x < Upart t ht m x := by
  have hκ := κ_pos ht
  have hκc := κ_mul_cStep ht
  by_cases h1 : x ≤ Xgrid t (m + 1) + cStep t
  · obtain ⟨hU, hD⟩ := Upart_Dpart_on_left ht m hm hx.1.le h1
    rw [hU, hD]; nlinarith [hx.1]
  · by_cases h2 : x ≤ 0
    · have hW := Upart_sub_Dpart_mid ht m hm (le_of_not_ge h1) h2
      linarith [W_pos ht]
    · obtain ⟨hU, hD⟩ := Upart_Dpart_on_right ht m hm (le_of_not_ge h2) hx.2.le
      rw [hU, hD]; unfold W; nlinarith [hx.2, hκc]

private lemma Dpart_eq_Upart_left {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    Dpart t ht m (Xgrid t (m + 1)) = Upart t ht m (Xgrid t (m + 1)) := by
  obtain ⟨hU, hD⟩ := Upart_Dpart_on_left ht m hm le_rfl (by linarith [cStep_pos ht])
  rw [hU, hD]; ring

private lemma Dpart_eq_Upart_right {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    Dpart t ht m (cStep t) = Upart t ht m (cStep t) := by
  obtain ⟨hU, hD⟩ := Upart_Dpart_on_right ht m hm (cStep_pos ht).le le_rfl
  rw [hU, hD]; unfold W; linarith [κ_mul_cStep ht]

private lemma isSegUnion_fP_shift {t : ℕ} (ht : 2 ≤ t) (a b dx dy : ℝ)
    (ha : -1 ≤ a + dx) (hb : b + dx ≤ 1) (_hab : a ≤ b) :
    IsSegUnion {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = fP t ht (z.re + dx) + dy} := by
  let S : ℕ → Set ℂ := fun m =>
    if hm : m < t then
      let lo := max a (Real.cos (θ t ((m : ℕ) + 1)) - dx)
      let hi := min b (Real.cos (θ t m) - dx)
      if lo ≤ hi then
        {z : ℂ | lo ≤ z.re ∧ z.re ≤ hi ∧ z.im = fP t ht (z.re + dx) + dy}
      else ∅
    else ∅
  have heq : {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = fP t ht (z.re + dx) + dy} =
      ⋃ m ∈ Finset.range t, S m := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hza, hzb, him⟩
      obtain ⟨m, hm1, hm2⟩ := exists_interval_cos ht (x := z.re + dx) (by linarith) (by linarith)
      refine ⟨m.val, m.isLt, ?_⟩
      dsimp only [S]
      rw [dif_pos m.isLt]
      have hlo : max a (Real.cos (θ t ((m.val : ℕ) + 1)) - dx) ≤ z.re :=
        max_le hza (by linarith)
      have hhi : z.re ≤ min b (Real.cos (θ t m.val) - dx) :=
        le_min hzb (by linarith)
      rw [if_pos (hlo.trans hhi)]
      exact ⟨hlo, hhi, him⟩
    · rintro ⟨m, hm, hz⟩
      dsimp only [S] at hz
      rw [dif_pos hm] at hz
      split_ifs at hz with hle
      · exact ⟨(le_max_left _ _).trans hz.1, hz.2.1.trans (min_le_left _ _), hz.2.2⟩
      · exact False.elim hz
  rw [heq]
  refine isSegUnion_biUnion_range fun m hm => ?_
  dsimp only [S]
  rw [dif_pos hm]
  split_ifs with hle
  · let mf : Fin t := ⟨m, hm⟩
    let α := -(Real.cos (θ t ((mf : ℝ) + 1 / 2)) / Real.sin (θ t ((mf : ℝ) + 1 / 2)))
    let β := (Real.cos (θ t (1 / 2)) - dx * Real.cos (θ t ((mf : ℝ) + 1 / 2))) /
      Real.sin (θ t ((mf : ℝ) + 1 / 2)) + dy
    refine isSegUnion_graph_affine hle (fun x => fP t ht (x + dx) + dy) (α := α) (β := β) ?_
    intro x hx
    have h1 : Real.cos (θ t ((mf : ℕ) + 1)) ≤ x + dx := by
      have := (le_max_right a (Real.cos (θ t ((m : ℕ) + 1)) - dx)).trans hx.1
      linarith
    have h2 : x + dx ≤ Real.cos (θ t mf) := by
      have := hx.2.trans (min_le_right b (Real.cos (θ t m) - dx))
      linarith
    rw [fP_eq_ell_on ht mf h1 h2]
    dsimp only [α, β, ℓ]
    ring
  · exact isSegUnion_empty

private lemma isSegUnion_Ush_on {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    IsSegUnion {z : ℂ | Xgrid t (j + 1) ≤ z.re ∧ z.re ≤ Xgrid t j ∧
      z.im = Ush t ht j z.re} := by
  have hstep := Xgrid_step_le ht hj
  have hc := cStep_pos ht
  have hsplit : {z : ℂ | Xgrid t (j + 1) ≤ z.re ∧ z.re ≤ Xgrid t j ∧ z.im = Ush t ht j z.re} =
      {z : ℂ | Xgrid t (j + 1) ≤ z.re ∧ z.re ≤ Xgrid t (j + 1) + cStep t ∧ z.im = Ush t ht j z.re} ∪
      {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧ z.im = Ush t ht j z.re} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_total z.re (Xgrid t (j + 1) + cStep t) with h | h
      · exact Or.inl ⟨h1, h, h3⟩
      · exact Or.inr ⟨h, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by linarith, by linarith, h3⟩
  rw [hsplit]
  apply isSegUnion_union
  · refine isSegUnion_graph_affine (by linarith) (Ush t ht j)
      (α := κ t) (β := Ygrid t j + yj t j - κ t * Xgrid t (j + 1)) ?_
    intro x hx
    have hL := Uj_Dj_on_left ht hj (x := x - Xgrid t j)
      (by rw [Xgrid_succ] at hx; linarith [hx.1]) (by rw [Xgrid_succ] at hx; linarith [hx.2])
    unfold Ush; rw [hL.1, Xgrid_succ]; ring
  · have heq : {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧
        z.im = Ush t ht j z.re} =
        {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧
          z.im = fP t ht (z.re + (c1 t - Xgrid t j)) + (s1 t + Ygrid t j)} := by
      ext z; simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
      · have hM := Uj_Dj_on_mid ht hj (x := z.re - Xgrid t j)
          (by rw [Xgrid_succ] at h1; linarith) (by linarith)
        rw [h3]; unfold Ush; rw [hM.1]; ring_nf
      · have hM := Uj_Dj_on_mid ht hj (x := z.re - Xgrid t j)
          (by rw [Xgrid_succ] at h1; linarith) (by linarith)
        rw [h3]; unfold Ush; rw [hM.1]; ring_nf
    rw [heq]
    have hxb := xj_bounds ht hj
    refine isSegUnion_fP_shift ht _ _ (c1 t - Xgrid t j) (s1 t + Ygrid t j) ?_ ?_ hstep
    · rw [Xgrid_succ]; unfold aj cStep; linarith [hxb.2, c1_lt_one ht]
    · linarith [c1_lt_one ht]

private lemma isSegUnion_Dsh_on {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    IsSegUnion {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j + cStep t ∧
      z.im = Dsh t ht j z.re} := by
  have hstep := Xgrid_step_le ht hj
  have hc := cStep_pos ht
  have hsplit : {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j + cStep t ∧
      z.im = Dsh t ht j z.re} =
      {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧ z.im = Dsh t ht j z.re} ∪
      {z : ℂ | Xgrid t j ≤ z.re ∧ z.re ≤ Xgrid t j + cStep t ∧ z.im = Dsh t ht j z.re} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_total z.re (Xgrid t j) with h | h
      · exact Or.inl ⟨h1, h, h3⟩
      · exact Or.inr ⟨h, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by linarith, by linarith, h3⟩
  rw [hsplit]
  apply isSegUnion_union
  · have heq : {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧
        z.im = Dsh t ht j z.re} =
        {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧
          z.im = fP t ht (z.re + (c1 t - Xgrid t j)) + (Ygrid t j - s1 t)} := by
      ext z; simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
      · have hM := Uj_Dj_on_mid ht hj (x := z.re - Xgrid t j)
          (by rw [Xgrid_succ] at h1; linarith) (by linarith)
        rw [h3]; unfold Dsh; rw [hM.2]; ring_nf
      · have hM := Uj_Dj_on_mid ht hj (x := z.re - Xgrid t j)
          (by rw [Xgrid_succ] at h1; linarith) (by linarith)
        rw [h3]; unfold Dsh; rw [hM.2]; ring_nf
    rw [heq]
    have hxb := xj_bounds ht hj
    refine isSegUnion_fP_shift ht _ _ (c1 t - Xgrid t j) (Ygrid t j - s1 t) ?_ ?_ hstep
    · rw [Xgrid_succ]; unfold aj cStep; linarith [hxb.2, c1_lt_one ht]
    · linarith [c1_lt_one ht]
  · refine isSegUnion_graph_affine (by linarith) (Dsh t ht j)
      (α := κ t) (β := Ygrid t j - κ t * Xgrid t j) ?_
    intro x hx
    have hR := Uj_Dj_on_right ht hj (x := x - Xgrid t j) (by linarith [hx.1]) (by linarith [hx.2])
    unfold Dsh; rw [hR.2]; ring

private lemma isSegUnion_Upart {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    IsSegUnion {z : ℂ | Xgrid t (m + 1) ≤ z.re ∧ z.re ≤ cStep t ∧
      z.im = Upart t ht m z.re} := by
  induction m with
  | zero =>
    have hsplit : {z : ℂ | Xgrid t 1 ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Upart t ht 0 z.re} =
        {z : ℂ | Xgrid t 1 ≤ z.re ∧ z.re ≤ Xgrid t 0 ∧ z.im = Ush t ht 0 z.re} ∪
        {z : ℂ | 0 ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Upart t ht 0 z.re} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Xgrid_zero, Upart]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases le_total z.re 0 with h | h
        · exact Or.inl ⟨h1, h, h3⟩
        · exact Or.inr ⟨h, h2, h3⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, by linarith [cStep_pos ht], h3⟩
        · have := Xgrid_step_le ht (by omega : 0 < t / 2)
          rw [Xgrid_zero] at this
          exact ⟨by linarith [cStep_pos ht], h2, h3⟩
    rw [hsplit]
    apply isSegUnion_union (isSegUnion_Ush_on ht (by omega))
    refine isSegUnion_graph_affine (cStep_pos ht).le (Upart t ht 0) (α := -κ t) (β := W t) ?_
    intro x hx
    have := (Upart_Dpart_on_right ht 0 (by omega) hx.1 hx.2).1
    linarith
  | succ m ih =>
    have hle := Xgrid_antitone ht (Nat.le_succ (m + 1)) (by omega)
    have hle0 : Xgrid t (m + 1) ≤ 0 := by
      rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) (by omega)
    have hc := cStep_pos ht
    have hsplit : {z : ℂ | Xgrid t (m + 2) ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Upart t ht (m + 1) z.re} =
        {z : ℂ | Xgrid t (m + 2) ≤ z.re ∧ z.re ≤ Xgrid t (m + 1) ∧ z.im = Ush t ht (m + 1) z.re} ∪
        {z : ℂ | Xgrid t (m + 1) ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Upart t ht m z.re} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hle' : z.re ≤ Xgrid t (m + 1)
        · simp only [Upart, hle', ↓reduceIte] at h3
          exact Or.inl ⟨h1, hle', h3⟩
        · simp only [Upart, hle', ↓reduceIte] at h3
          exact Or.inr ⟨le_of_not_ge hle', h2, h3⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · refine ⟨h1, by linarith, ?_⟩
          simp only [Upart, h2, ↓reduceIte, h3]
        · refine ⟨by linarith, h2, ?_⟩
          by_cases heq : z.re = Xgrid t (m + 1)
          · rw [heq]; simp only [Upart, le_refl, ↓reduceIte]
            rw [← Upart_eq_Ush_at_join ht m hm, ← heq, h3]
          · have hgt : ¬ (z.re ≤ Xgrid t (m + 1)) := not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq))
            simp only [Upart, hgt, ↓reduceIte, h3]
    rw [hsplit]
    exact isSegUnion_union (isSegUnion_Ush_on ht hm) (ih (by omega))

private lemma isSegUnion_Dpart {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    IsSegUnion {z : ℂ | Xgrid t (m + 1) ≤ z.re ∧ z.re ≤ cStep t ∧
      z.im = Dpart t ht m z.re} := by
  have hc := cStep_pos ht
  have hstep := Xgrid_step_le ht hm
  have hle0 : Xgrid t (m + 1) + cStep t ≤ cStep t := by
    have : Xgrid t (m + 1) ≤ 0 := by
      rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) (by omega)
    linarith
  have hsplit_left : {z : ℂ | Xgrid t (m + 1) ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Dpart t ht m z.re} =
      {z : ℂ | Xgrid t (m + 1) ≤ z.re ∧ z.re ≤ Xgrid t (m + 1) + cStep t ∧ z.im = Dpart t ht m z.re} ∪
      {z : ℂ | Xgrid t (m + 1) + cStep t ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Dpart t ht m z.re} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_total z.re (Xgrid t (m + 1) + cStep t) with h | h
      · exact Or.inl ⟨h1, h, h3⟩
      · exact Or.inr ⟨h, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by linarith, by linarith, h3⟩
  rw [hsplit_left]
  apply isSegUnion_union
  · refine isSegUnion_graph_affine (by linarith) (Dpart t ht m)
      (α := -κ t) (β := Ygrid t (m + 1) + W t + κ t * Xgrid t (m + 1)) ?_
    intro x hx
    have := (Upart_Dpart_on_left ht m hm hx.1 hx.2).2
    linarith
  · clear hsplit_left hstep hle0
    induction m with
    | zero =>
      have heq : {z : ℂ | Xgrid t 1 + cStep t ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Dpart t ht 0 z.re} =
          {z : ℂ | Xgrid t 1 + cStep t ≤ z.re ∧ z.re ≤ Xgrid t 0 + cStep t ∧ z.im = Dsh t ht 0 z.re} := by
        simp [Xgrid_zero, Dpart]
      rw [heq]
      exact isSegUnion_Dsh_on ht (by omega)
    | succ m ih =>
      have hstep_m1 := Xgrid_step_le ht hm
      have hle_c : Xgrid t (m + 1) + cStep t ≤ cStep t := by
        have : Xgrid t (m + 1) ≤ 0 := by
          rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) (by omega)
        linarith
      have hsplit : {z : ℂ | Xgrid t (m + 2) + cStep t ≤ z.re ∧ z.re ≤ cStep t ∧
          z.im = Dpart t ht (m + 1) z.re} =
          {z : ℂ | Xgrid t (m + 2) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t (m + 1) + cStep t ∧
            z.im = Dsh t ht (m + 1) z.re} ∪
          {z : ℂ | Xgrid t (m + 1) + cStep t ≤ z.re ∧ z.re ≤ cStep t ∧
            z.im = Dpart t ht m z.re} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases hle' : z.re ≤ Xgrid t (m + 1) + cStep t
          · simp only [Dpart, hle', ↓reduceIte] at h3
            exact Or.inl ⟨h1, hle', h3⟩
          · simp only [Dpart, hle', ↓reduceIte] at h3
            exact Or.inr ⟨le_of_not_ge hle', h2, h3⟩
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · refine ⟨h1, by linarith, ?_⟩
            simp only [Dpart, h2, ↓reduceIte, h3]
          · refine ⟨by linarith, h2, ?_⟩
            by_cases heq : z.re = Xgrid t (m + 1) + cStep t
            · rw [heq]; simp only [Dpart, le_refl, ↓reduceIte]
              rw [← Dpart_eq_Dsh_at_join ht m hm, ← heq, h3]
            · have hgt : ¬ (z.re ≤ Xgrid t (m + 1) + cStep t) :=
                not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq))
              simp only [Dpart, hgt, ↓reduceIte, h3]
      rw [hsplit]
      exact isSegUnion_union (isSegUnion_Dsh_on ht hm) (ih (by omega))

private noncomputable def monotile (t : ℕ) (ht : 2 ≤ t) : Set ℂ :=
  strip (Xgrid t (t / 2)) (cStep t) (Dpart t ht (t / 2 - 1)) (Upart t ht (t / 2 - 1))

private lemma isPolygon_monotile {t : ℕ} (ht : 2 ≤ t) : IsPolygon (monotile t ht) := by
  have hk : t / 2 - 1 + 1 = t / 2 := by omega
  have hm : t / 2 - 1 < t / 2 := by omega
  have hlt : Xgrid t (t / 2) < cStep t := by
    have h1 : Xgrid t (t / 2) ≤ 0 := by
      rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) le_rfl
    linarith [cStep_pos ht]
  unfold monotile
  rw [← hk]
  exact isPolygon_strip (by rwa [hk]) (continuous_Dpart ht _ hm) (continuous_Upart ht _ hm)
    (fun _ hx => Dpart_lt_Upart ht _ hm hx) (Dpart_eq_Upart_left ht _ hm)
    (Dpart_eq_Upart_right ht _ hm) (isSegUnion_Dpart ht _ hm) (isSegUnion_Upart ht _ hm)

private lemma partitions_Tj {t : ℕ} (ht : 2 ≤ t) :
    Partitions (fun j : Fin (t / 2) => gIso t j '' Pj t ht j) (monotile t ht) := by
  have hk : t / 2 - 1 + 1 = t / 2 := by omega
  have hm : t / 2 - 1 < t / 2 := by omega
  constructor
  · have hu : (⋃ j : Fin (t / 2), gIso t j '' Pj t ht j) =
        ⋃ j ∈ Finset.range (t / 2), Tj t ht j := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_range, gIso_image_Pj ht]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.isLt, hj⟩, fun ⟨j, hjl, hj⟩ => ⟨⟨j, hjl⟩, hj⟩⟩
    rw [hu, ← hk]
    unfold monotile
    rw [← hk]
    exact (strip_part_eq_union ht (t / 2 - 1) hm).symm
  · intro i j hij
    dsimp only
    rw [gIso_image_Pj ht, gIso_image_Pj ht, Set.disjoint_left]
    intro z hzi hzj
    have haux : ∀ (a b : Fin (t / 2)), a.val < b.val →
        z ∈ interior (Tj t ht a.val) → z ∈ interior (Tj t ht b.val) → False := by
      intro a b hlt hza hzb
      rw [Tj, interior_strip (continuous_Dsh ht a.val) (continuous_Ush ht a.val)] at hza
      rw [Tj, interior_strip (continuous_Dsh ht b.val) (continuous_Ush ht b.val)] at hzb
      by_cases hadj : b.val = a.val + 1
      · rw [hadj] at hzb
        have hov := Ush_Dsh_overlap ht (by omega : a.val + 1 < t / 2) hza.1.le hzb.2.1.le
        linarith [hza.2.2.1, hzb.2.2.2, hov.1]
      · have hsep : Xgrid t b.val + cStep t ≤ Xgrid t (a.val + 1) := by
          have h1 := Xgrid_step_le ht (by omega : a.val + 1 < t / 2)
          have h2 := Xgrid_antitone ht (show a.val + 2 ≤ b.val by omega) (by omega)
          linarith
        linarith [hza.1, hzb.2.1]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact haux i j hlt hzi hzj
    · exact haux j i hgt hzj hzi

-- ============================================================================
-- Section 5: Lattice plane tiling and main theorem
-- ============================================================================

private lemma tilesPlane_monotile {t : ℕ} (ht : 2 ≤ t) : TilesPlane (monotile t ht) := by
  let k := t / 2
  have hk : k - 1 + 1 = k := by omega
  have hm : k - 1 < k := by omega
  let D := Dpart t ht (k - 1)
  let U := Upart t ht (k - 1)
  let L := -Xgrid t k
  have hL_ge_c : cStep t ≤ L := by
    have h1 := Xgrid_step_le ht (by omega : 0 < k)
    have h2 := Xgrid_antitone ht (show 1 ≤ k by omega) le_rfl
    rw [Xgrid_zero] at h1
    dsimp only [L]; linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (cStep_pos ht) hL_ge_c
  have hW_pos := W_pos ht
  let w₁ : ℂ := ⟨0, W t⟩
  let w₂ : ℂ := -sh t k
  have hw₂_re : w₂.re = L := by simp [w₂, L, Xgrid]
  have hw₂_im : w₂.im = -Ygrid t k := by simp [w₂, Ygrid]
  let tr (p : ℤ × ℤ) : ℂ ≃ᵢ ℂ := transIso (p.1 • w₂ + p.2 • w₁)
  let tile (p : ℤ × ℤ) : Set ℂ := tr p '' monotile t ht
  have hmem_tile : ∀ (p : ℤ × ℤ) (z : ℂ), z ∈ tile p ↔
      -L ≤ z.re - p.1 * L ∧ z.re - p.1 * L ≤ cStep t ∧
      D (z.re - p.1 * L) ≤ z.im - p.1 * w₂.im - p.2 * W t ∧
      z.im - p.1 * w₂.im - p.2 * W t ≤ U (z.re - p.1 * L) := by
    intro p z
    simp only [tile, tr, transIso, IsometryEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_image,
      monotile, strip, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hre : (u + (p.1 • w₂ + p.2 • w₁)).re - p.1 * L = u.re := by
        simp [w₁, hw₂_re]
      have him : (u + (p.1 • w₂ + p.2 • w₁)).im - p.1 * w₂.im - p.2 * W t = u.im := by
        simp [w₁]; ring
      rw [hre, him]
      exact ⟨by dsimp only [L]; linarith [hu.1], hu.2.1, hu.2.2.1, hu.2.2.2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨z - (p.1 • w₂ + p.2 • w₁), ?_, by ring⟩
      have hre : (z - (p.1 • w₂ + p.2 • w₁)).re = z.re - p.1 * L := by
        simp [w₁, hw₂_re]
      have him : (z - (p.1 • w₂ + p.2 • w₁)).im = z.im - p.1 * w₂.im - p.2 * W t := by
        simp [w₁]; ring
      rw [hre, him]
      exact ⟨by dsimp only [L] at h1; linarith, h2, h3, h4⟩
  have hmem_int : ∀ (p : ℤ × ℤ) (z : ℂ), z ∈ interior (tile p) ↔
      -L < z.re - p.1 * L ∧ z.re - p.1 * L < cStep t ∧
      D (z.re - p.1 * L) < z.im - p.1 * w₂.im - p.2 * W t ∧
      z.im - p.1 * w₂.im - p.2 * W t < U (z.re - p.1 * L) := by
    intro p z
    have htr_val : ∀ u : ℂ, (tr p).toHomeomorph u = u + (p.1 • w₂ + p.2 • w₁) := fun _ => rfl
    have hgh : (tr p : ℂ → ℂ) = (tr p).toHomeomorph := rfl
    change z ∈ interior (tr p '' monotile t ht) ↔ _
    rw [hgh, ← (tr p).toHomeomorph.image_interior]
    unfold monotile
    rw [interior_strip (continuous_Dpart ht _ hm) (continuous_Upart ht _ hm)]
    simp only [Set.mem_image, stripOpen, Set.mem_ofPred_eq, htr_val]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hre : (u + (p.1 • w₂ + p.2 • w₁)).re - p.1 * L = u.re := by
        simp [w₁, hw₂_re]
      have him : (u + (p.1 • w₂ + p.2 • w₁)).im - p.1 * w₂.im - p.2 * W t = u.im := by
        simp [w₁]; ring
      rw [hre, him]
      exact ⟨by dsimp only [L]; linarith [hu.1], hu.2.1, hu.2.2.1, hu.2.2.2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨z - (p.1 • w₂ + p.2 • w₁), ?_, by ring⟩
      have hre : (z - (p.1 • w₂ + p.2 • w₁)).re = z.re - p.1 * L := by
        simp [w₁, hw₂_re]
      have him : (z - (p.1 • w₂ + p.2 • w₁)).im = z.im - p.1 * w₂.im - p.2 * W t := by
        simp [w₁]; ring
      rw [hre, him]
      exact ⟨by dsimp only [L] at h1; linarith, h2, h3, h4⟩
  have hUD_right : ∀ {u : ℝ}, 0 ≤ u → u ≤ cStep t → U u = W t - κ t * u ∧ D u = κ t * u :=
    fun h1 h2 => Upart_Dpart_on_right ht (k - 1) hm h1 h2
  have hUD_left : ∀ {u : ℝ}, -L ≤ u → u ≤ -L + cStep t →
      U u = Ygrid t k + W t + κ t * (u + L) ∧ D u = Ygrid t k + W t - κ t * (u + L) := by
    intro u h1 h2
    have h := Upart_Dpart_on_left ht (k - 1) hm (x := u) (by rw [hk]; dsimp only [L] at h1; linarith)
      (by rw [hk]; dsimp only [L] at h2; linarith)
    rw [hk] at h
    have hsub : u - Xgrid t k = u + L := by dsimp only [L]; ring
    rw [hsub] at h
    exact h
  have hUD_mid : ∀ {u : ℝ}, -L + cStep t ≤ u → u ≤ 0 → U u - D u = W t := by
    intro u h1 h2
    have h := Upart_sub_Dpart_mid ht (k - 1) hm (x := u)
      (by rw [hk]; dsimp only [L] at h1; linarith) h2
    exact h
  have hUD_le_W : ∀ {u : ℝ}, -L ≤ u → u ≤ cStep t → U u - D u ≤ W t := by
    intro u h1 h2
    have hκ := κ_pos ht
    have hκc := κ_mul_cStep ht
    by_cases hA : u ≤ -L + cStep t
    · obtain ⟨hU, hD⟩ := hUD_left h1 hA
      rw [hU, hD]; unfold W; nlinarith
    · by_cases hB : u ≤ 0
      · exact (hUD_mid (le_of_not_ge hA) hB).le
      · obtain ⟨hU, hD⟩ := hUD_right (le_of_not_ge hB) h2
        rw [hU, hD]; nlinarith
  refine ⟨Set.range tile, ?_, ?_, ?_⟩
  · -- Covering Set.univ
    ext z
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    let m : ℤ := ⌊z.re / L⌋
    have hm_le : (m : ℝ) * L ≤ z.re := by
      have := Int.floor_le (z.re / L)
      exact (le_div_iff₀ hL_pos).mp this
    have hm_lt : z.re < ((m : ℝ) + 1) * L := by
      have := Int.lt_floor_add_one (z.re / L)
      exact (div_lt_iff₀ hL_pos).mp this
    let r : ℝ := z.re - m * L
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith
    have hrL : r < L := by dsimp only [r]; linarith
    by_cases hrc : r ≤ cStep t
    · -- Two-interval interlock on [0, cStep]
      let y' : ℝ := z.im - m * w₂.im
      let n : ℤ := ⌊(y' - κ t * r) / W t⌋
      have hn_le : (n : ℝ) * W t ≤ y' - κ t * r :=
        (le_div_iff₀ hW_pos).mp (Int.floor_le _)
      have hn_lt : y' - κ t * r < ((n : ℝ) + 1) * W t :=
        (div_lt_iff₀ hW_pos).mp (Int.lt_floor_add_one _)
      by_cases hsplit : y' ≤ (n : ℝ) * W t + W t - κ t * r
      · refine ⟨(m, n), (hmem_tile (m, n) z).mpr ?_⟩
        obtain ⟨hU, hD⟩ := hUD_right hr0 hrc
        have hr_eq : z.re - m * L = r := rfl
        rw [hr_eq, hU, hD]
        exact ⟨by linarith, hrc, by dsimp only [y'] at hn_le; linarith,
          by dsimp only [y'] at hsplit; linarith⟩
      · refine ⟨(m + 1, n), (hmem_tile (m + 1, n) z).mpr ?_⟩
        have hr_eq : z.re - ((m + 1 : ℤ) : ℝ) * L = r - L := by
          push_cast; dsimp only [r]; ring
        obtain ⟨hU, hD⟩ := hUD_left (u := r - L) (by linarith) (by linarith)
        rw [hr_eq, hU, hD]
        have hsub : r - L + L = r := by ring
        rw [hsub]
        have him_eq : z.im - ((m + 1 : ℤ) : ℝ) * w₂.im - n * W t =
            y' + Ygrid t k - n * W t := by
          push_cast; dsimp only [y']; rw [hw₂_im]; ring
        rw [him_eq]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · -- Single middle interval of exact height W
      push Not at hrc
      have hu_eq : z.re - ((m + 1 : ℤ) : ℝ) * L = r - L := by
        push_cast; dsimp only [r]; ring
      have hW_eq : U (r - L) - D (r - L) = W t := hUD_mid (by linarith) (by linarith)
      let y' : ℝ := z.im - ((m + 1 : ℤ) : ℝ) * w₂.im
      let n : ℤ := ⌊(y' - D (r - L)) / W t⌋
      have hn_le : (n : ℝ) * W t ≤ y' - D (r - L) :=
        (le_div_iff₀ hW_pos).mp (Int.floor_le _)
      have hn_lt : y' - D (r - L) < ((n : ℝ) + 1) * W t :=
        (div_lt_iff₀ hW_pos).mp (Int.lt_floor_add_one _)
      refine ⟨(m + 1, n), (hmem_tile (m + 1, n) z).mpr ?_⟩
      rw [hu_eq]
      exact ⟨by linarith, by linarith [cStep_pos ht, hrL], by dsimp only [y'] at hn_le; linarith,
        by dsimp only [y'] at hn_lt; linarith⟩
  · -- Every copy is an isometric image of monotile
    rintro U ⟨p, rfl⟩
    exact ⟨tr p, rfl⟩
  · -- Pairwise disjoint interiors
    rintro U₁ ⟨p₁, rfl⟩ U₂ ⟨p₂, rfl⟩ hne
    have hpne : p₁ ≠ p₂ := fun h => hne (congrArg tile h)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hadj_contra : ∀ (q₁ q₂ : ℤ × ℤ), q₁.1 = q₂.1 + 1 →
        z ∈ interior (tile q₁) → z ∈ interior (tile q₂) → False := by
      intro q₁ q₂ hmq hq₁ hq₂
      rw [hmem_int] at hq₁ hq₂
      rw [hmq] at hq₁
      let r : ℝ := z.re - q₂.1 * L
      have hr0 : 0 < r := by
        have h := hq₁.1; push_cast at h; dsimp only [r]; linarith
      have hrc : r < cStep t := hq₂.2.1
      have hr1_eq : z.re - ((q₂.1 + 1 : ℤ) : ℝ) * L = r - L := by
        push_cast; dsimp only [r]; ring
      obtain ⟨hU2, hD2⟩ := hUD_right hr0.le hrc.le
      obtain ⟨hU1, hD1⟩ := hUD_left (u := r - L) (by linarith) (by linarith)
      rw [hr1_eq, hU1, hD1] at hq₁
      have hsub : r - L + L = r := by ring
      rw [hsub] at hq₁
      change _ ∧ _ ∧ D r < _ ∧ _ < U r at hq₂
      rw [hU2, hD2] at hq₂
      let y' : ℝ := z.im - q₂.1 * w₂.im
      have him1 : z.im - ((q₂.1 + 1 : ℤ) : ℝ) * w₂.im - q₁.2 * W t =
          y' + Ygrid t k - q₁.2 * W t := by
        push_cast; dsimp only [y']; rw [hw₂_im]; ring
      rw [him1] at hq₁
      have h1lo : ((q₁.2 : ℝ) + 1) * W t - κ t * r < y' := by linarith [hq₁.2.2.1]
      have h1hi : y' < ((q₁.2 : ℝ) + 1) * W t + κ t * r := by linarith [hq₁.2.2.2]
      have h2lo : (q₂.2 : ℝ) * W t + κ t * r < y' := by dsimp only [y']; linarith [hq₂.2.2.1]
      have h2hi : y' < ((q₂.2 : ℝ) + 1) * W t - κ t * r := by dsimp only [y']; linarith [hq₂.2.2.2]
      rcases le_or_gt q₂.2 q₁.2 with hle | hgt
      · have hleR : (q₂.2 : ℝ) ≤ q₁.2 := by exact_mod_cast hle
        have hmul : ((q₂.2 : ℝ) + 1) * W t ≤ ((q₁.2 : ℝ) + 1) * W t :=
          mul_le_mul_of_nonneg_right (by linarith) hW_pos.le
        linarith
      · have hleR : ((q₁.2 : ℝ) + 1) ≤ q₂.2 := by
          have : q₁.2 + 1 ≤ q₂.2 := by omega
          exact_mod_cast this
        have hmul : ((q₁.2 : ℝ) + 1) * W t ≤ (q₂.2 : ℝ) * W t :=
          mul_le_mul_of_nonneg_right hleR hW_pos.le
        linarith
    have hz₁' := (hmem_int p₁ z).mp hz₁
    have hz₂' := (hmem_int p₂ z).mp hz₂
    have hdiff_lt : ((p₁.1 : ℝ) - p₂.1) * L < 2 * L := by
      have : (p₁.1 : ℝ) * L - L < z.re := by linarith [hz₁'.1]
      have : z.re < (p₂.1 : ℝ) * L + cStep t := by linarith [hz₂'.2.1]
      linarith
    have hdiff_gt : -(2 * L) < ((p₁.1 : ℝ) - p₂.1) * L := by
      have : (p₂.1 : ℝ) * L - L < z.re := by linarith [hz₂'.1]
      have : z.re < (p₁.1 : ℝ) * L + cStep t := by linarith [hz₁'.2.1]
      linarith
    have hm_bound : p₁.1 - p₂.1 = 0 ∨ p₁.1 - p₂.1 = 1 ∨ p₁.1 - p₂.1 = -1 := by
      have h1 : (p₁.1 : ℝ) - p₂.1 < 2 := by nlinarith
      have h2 : -2 < (p₁.1 : ℝ) - p₂.1 := by nlinarith
      have hi1 : p₁.1 - p₂.1 < 2 := by exact_mod_cast h1
      have hi2 : -2 < p₁.1 - p₂.1 := by exact_mod_cast h2
      omega
    rcases hm_bound with hm0 | hm1 | hmm1
    · have hm_eq : p₁.1 = p₂.1 := by omega
      have hn_ne : p₁.2 ≠ p₂.2 := fun hn => hpne (Prod.ext hm_eq hn)
      rw [hm_eq] at hz₁'
      have hW_le := hUD_le_W hz₁'.1.le hz₁'.2.1.le
      have hlt : |(p₁.2 : ℝ) - p₂.2| * W t < W t := by
        have h1 : ((p₁.2 : ℝ) - p₂.2) * W t < U (z.re - p₂.1 * L) - D (z.re - p₂.1 * L) := by
          linarith [hz₁'.2.2.1, hz₂'.2.2.2]
        have h2 : ((p₂.2 : ℝ) - p₁.2) * W t < U (z.re - p₂.1 * L) - D (z.re - p₂.1 * L) := by
          linarith [hz₂'.2.2.1, hz₁'.2.2.2]
        rcases le_or_gt 0 ((p₁.2 : ℝ) - p₂.2) with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
      have hge1 : (1 : ℝ) ≤ |(p₁.2 : ℝ) - p₂.2| := by
        have hneZ : p₁.2 - p₂.2 ≠ 0 := sub_ne_zero.mpr hn_ne
        have h1Z : (1 : ℤ) ≤ |p₁.2 - p₂.2| := Int.one_le_abs hneZ
        exact_mod_cast h1Z
      have hmul : 1 * W t ≤ |(p₁.2 : ℝ) - p₂.2| * W t :=
        mul_le_mul_of_nonneg_right hge1 hW_pos.le
      linarith
    · exact hadj_contra p₁ p₂ (by omega) hz₁ hz₂
    · exact hadj_contra p₂ p₁ (by omega) hz₂ hz₁

end OeisA362938H2

theorem OMA.solution : OMA.R_oeis_a362938_R1.H2 := by
  intro t ht
  refine ⟨OeisA362938H2.monotile t ht, OeisA362938H2.Pj t ht, OeisA362938H2.gIso t,
    OeisA362938H2.isPolygon_monotile ht, OeisA362938H2.tilesPlane_monotile ht, ?_,
    OeisA362938H2.partitions_Pj ht, OeisA362938H2.partitions_Tj ht⟩
  intro j
  exact OeisA362938H2.isPiece_of_isometryEquiv (OeisA362938H2.isPiece_Sj ht j.isLt) _
