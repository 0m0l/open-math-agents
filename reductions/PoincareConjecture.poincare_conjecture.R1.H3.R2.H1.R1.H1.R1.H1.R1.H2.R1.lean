import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Invariance of domain in dimension 3 from Brouwer's fixed point theorem

The target is `OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1.H2`,
Brouwer's invariance of domain theorem in `ℝ³`: a continuous injective map on an open subset of
`ℝ³` has open image.

This file proves it from two classical inputs:

* `H1` (**Brouwer's fixed point theorem** for the closed unit ball of `ℝ³`): every continuous
  self-map of the closed unit ball has a fixed point. This is the only genuinely topological input.
* `H2` (**uniform approximation by differentiable maps**): a continuous map `ℝ³ → ℝ³` can be
  approximated uniformly on any compact set by a differentiable map (a Stone-Weierstrass type
  statement).

`main` carries out the classical deduction of invariance of domain from Brouwer's theorem.
The core is the statement that for a continuous injective `f` on the closed unit ball `B`, the
point `f 0` is an interior point of `f '' B`. Assuming not:

1. `f` is a homeomorphism `B ≃ f '' B` (compact to Hausdorff), and by the Tietze extension theorem
   its inverse extends to a continuous `G : ℝ³ → ℝ³`.
2. A point `c` close to `f 0` but outside `f '' B` is chosen, and `f '' B` is pushed radially away
   from `c` onto `Σ₁ ∪ Σ₂`, where `Σ₁` is the part of `f '' B` at distance at least `ε` from `c` and
   `Σ₂` is the sphere of radius `ε` about `c`.
3. `G` is bounded away from zero on `Σ₁`. Replace `G` by a differentiable approximation `G₁`
   (`H2`) minus a small vector `a` that avoids `G₁ '' Σ₂`; such an `a` exists because a
   differentiable map sends the null set `Σ₂` to a null set. The result has no zero on
   `Σ₁ ∪ Σ₂`.
4. The map `x ↦ x - (G₁ (push (f x)) - a)` sends `B` into `B` (uniform continuity of `G` on a
   compact set), so by Brouwer (`H1`) it has a fixed point, which is a zero on `Σ₁ ∪ Σ₂`:
   a contradiction.

Rescaling then gives openness of `f '' U` for every open `U`.
-/

open Set Metric Topology MeasureTheory

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-- Radial push-out from `c` to the sphere of radius `ε`: it moves points by at most `ε`, fixes
points at distance at least `ε` from `c`, and sends the other points onto the sphere. -/
private theorem radial_push (c y : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (hε : 0 < ε)
    (hy : y ≠ c) :
    ‖(c + max (ε / ‖y - c‖) 1 • (y - c)) - y‖ ≤ ε ∧
      ((c + max (ε / ‖y - c‖) 1 • (y - c)) = y ∧ ε ≤ ‖y - c‖ ∨
        (c + max (ε / ‖y - c‖) 1 • (y - c)) ∈ sphere c ε) := by
  have hn : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  by_cases h : ε ≤ ‖y - c‖
  · have hm : max (ε / ‖y - c‖) 1 = 1 := max_eq_right ((div_le_one hn).2 h)
    have e : c + (y - c) = y := by abel
    rw [hm, one_smul, e, sub_self, norm_zero]
    exact ⟨hε.le, Or.inl ⟨rfl, h⟩⟩
  · have h : ‖y - c‖ < ε := not_le.1 h
    have h1 : 1 ≤ ε / ‖y - c‖ := (one_le_div hn).2 h.le
    have hm : max (ε / ‖y - c‖) 1 = ε / ‖y - c‖ := max_eq_left h1
    rw [hm]
    have e1 : c + (ε / ‖y - c‖) • (y - c) - y = (ε / ‖y - c‖ - 1) • (y - c) := by
      rw [sub_smul, one_smul]; abel
    have e2 : c + (ε / ‖y - c‖) • (y - c) - c = (ε / ‖y - c‖) • (y - c) := by abel
    refine ⟨?_, Or.inr ?_⟩
    · rw [e1, norm_smul, Real.norm_of_nonneg (by linarith), sub_mul,
        div_mul_cancel₀ _ hn.ne', one_mul]
      linarith
    · rw [mem_sphere, dist_eq_norm, e2, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn.ne']

/-- The core lemma: Brouwer and uniform differentiable approximation imply that a continuous
injective map on the closed unit ball of `ℝ³` sends the centre to an interior point of the
image. -/
private theorem center_mem_interior
    (hB : ∀ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn g (closedBall 0 1) → MapsTo g (closedBall 0 1) (closedBall 0 1) →
        ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, g x = x)
    (hA : ∀ (K : Set (EuclideanSpace ℝ (Fin 3)))
      (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsCompact K → Continuous G → ∀ η : ℝ, 0 < η →
        ∃ G' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
          Differentiable ℝ G' ∧ ∀ y ∈ K, ‖G' y - G y‖ < η)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hf : ContinuousOn f (closedBall 0 1)) (hinj : InjOn f (closedBall 0 1)) :
    f 0 ∈ interior (f '' closedBall 0 1) := by
  classical
  have hBc : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := isCompact_closedBall 0 1
  have hSc : IsCompact (f '' closedBall 0 1) := hBc.image_of_continuousOn hf
  -- Step 1: a continuous global extension `G` of the inverse of `f`.
  obtain ⟨G, hG⟩ : ∃ G : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)),
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, G (f x) = x := by
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isCompact_iff_compactSpace.1 hBc
    let e : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ (f '' closedBall 0 1) :=
      hinj.bijOn_image.equiv f
    have he : Continuous e := Continuous.subtype_mk hf.domRestrict _
    let h := he.homeoOfEquivCompactToT2
    let inv : C(f '' closedBall 0 1, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun y => ((h.symm y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)), continuous_subtype_val.comp h.symm.continuous⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hSc.isClosed inv
    refine ⟨g, fun x hx => ?_⟩
    have h1 : g (f x) = inv ⟨f x, mem_image_of_mem f hx⟩ := by
      rw [← hg]; rfl
    rw [h1]
    have h2 : h ⟨x, hx⟩ = ⟨f x, mem_image_of_mem f hx⟩ := Subtype.ext rfl
    show ((h.symm ⟨f x, mem_image_of_mem f hx⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) = x
    rw [← h2, h.symm_apply_apply]
  have h0B : (0 : EuclideanSpace ℝ (Fin 3)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_closedBall_self zero_le_one
  have hpS : f 0 ∈ f '' closedBall 0 1 := mem_image_of_mem f h0B
  by_contra hint
  -- Step 2: a compact neighbourhood `K` of the image and uniform continuity of `G` on it.
  obtain ⟨R0, hR0⟩ := hSc.isBounded.subset_closedBall (f 0)
  have hR0nn : 0 ≤ R0 := by
    have := hR0 hpS
    rwa [mem_closedBall, dist_self] at this
  have hKc : IsCompact (closedBall (f 0) (R0 + 2)) := isCompact_closedBall _ _
  have hSK : f '' closedBall 0 1 ⊆ closedBall (f 0) (R0 + 2) :=
    hR0.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨δ0, hδ0, hUC⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous G.continuous.continuousOn) (1 / 3) (by norm_num)
  obtain ⟨ε, hε, hεδ, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δ0 ∧ ε ≤ 1 :=
    ⟨min (δ0 / 2) 1, lt_min (by linarith) one_pos,
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  -- Step 3: `G` is bounded away from zero on the part of the image away from `f 0`.
  obtain ⟨δ, hδ, hδG⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ f '' closedBall 0 1, ε / 2 ≤ dist y (f 0) → δ ≤ ‖G y‖ := by
    have hTc : IsCompact (f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)}) :=
      hSc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
    have hTnz : ∀ y ∈ f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)}, 0 < ‖G y‖ := by
      rintro y ⟨⟨x, hx, rfl⟩, hy⟩
      rw [norm_pos_iff, hG x hx]
      rintro rfl
      have hy' : ε / 2 ≤ dist (f 0) (f 0) := hy
      rw [dist_self] at hy'
      linarith
    rcases (f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)}).eq_empty_or_nonempty with hT | hT
    · refine ⟨1, one_pos, fun y hy hyp => ?_⟩
      have hmem : y ∈ f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)} := ⟨hy, hyp⟩
      rw [hT] at hmem
      exact absurd hmem (by simp)
    · obtain ⟨y0, hy0, hmin⟩ :=
        hTc.exists_isMinOn hT (continuous_norm.comp G.continuous).continuousOn
      exact ⟨‖G y0‖, hTnz y0 hy0, fun y hy hyp => hmin ⟨hy, hyp⟩⟩
  -- Step 4: a point `c` close to `f 0` that is not in the image.
  obtain ⟨c, hc, hcS⟩ : ∃ c ∈ ball (f 0) (ε / 2), c ∉ f '' closedBall 0 1 := by
    by_contra hcon
    have hsub : ball (f 0) (ε / 2) ⊆ f '' closedBall 0 1 := fun z hz =>
      by_contra fun h => hcon ⟨z, hz, h⟩
    exact hint (mem_interior_iff_mem_nhds.2
      (Filter.mem_of_superset (ball_mem_nhds _ (half_pos hε)) hsub))
  have hcS' : ∀ y ∈ f '' closedBall 0 1, y ≠ c := fun y hy h => hcS (h ▸ hy)
  have hcd : dist c (f 0) < ε / 2 := hc
  -- Step 5: a differentiable approximation `G1` of `G` and a small shift `a`.
  obtain ⟨η, hη, hηδ, hη1⟩ : ∃ η : ℝ, 0 < η ∧ 3 * η ≤ δ ∧ 3 * η ≤ 1 :=
    ⟨min δ 1 / 3, div_pos (lt_min hδ one_pos) (by norm_num),
      by linarith [min_le_left δ 1], by linarith [min_le_right δ 1]⟩
  obtain ⟨G1, hG1d, hG1⟩ := hA _ G hKc G.continuous η hη
  obtain ⟨a, ha, haS⟩ : ∃ a ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) η, a ∉ G1 '' sphere c ε := by
    by_contra hcon
    have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) η ⊆ G1 '' sphere c ε := fun z hz =>
      by_contra fun h => hcon ⟨z, hz, h⟩
    have h0 : volume (G1 '' sphere c ε) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        hG1d.differentiableOn (Measure.addHaar_sphere volume c ε)
    have hpos := measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) hη
    have hle := measure_mono (μ := volume)
      hsub
    rw [h0] at hle
    exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)
  have hanorm : ‖a‖ < η := mem_ball_zero_iff.1 ha
  -- Step 6: the radial push-out and the Brouwer map.
  let Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y => c + max (ε / ‖y - c‖) 1 • (y - c)
  have hΦc : ContinuousOn Φ {y | y ≠ c} := by
    have hm : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) => max (ε / ‖y - c‖) 1)
        {y | y ≠ c} := by
      have hdv : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) => ε / ‖y - c‖) {y | y ≠ c} := by
        apply continuousOn_const.div
          (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
        intro y hy
        exact norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
      exact (continuous_id.max continuous_const).comp_continuousOn hdv
    have hs : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) => y - c) {y | y ≠ c} :=
      (continuous_id.sub continuous_const).continuousOn
    exact continuousOn_const.add (hm.smul hs)
  have hΦ : ∀ y ∈ f '' closedBall 0 1,
      ‖Φ y - y‖ ≤ ε ∧ (Φ y = y ∧ ε ≤ ‖y - c‖ ∨ Φ y ∈ sphere c ε) :=
    fun y hy => radial_push c y ε hε (hcS' y hy)
  have hΦK : ∀ y ∈ f '' closedBall 0 1, Φ y ∈ closedBall (f 0) (R0 + 2) := by
    intro y hy
    rcases (hΦ y hy).2 with ⟨h1, _⟩ | h1
    · rw [h1]; exact hSK hy
    · rw [mem_closedBall]
      have h2 : dist (Φ y) c = ε := h1
      calc dist (Φ y) (f 0) ≤ dist (Φ y) c + dist c (f 0) := dist_triangle _ _ _
        _ ≤ R0 + 2 := by linarith
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => x - (G1 (Φ (f x)) - a)
  have hgc : ContinuousOn g (closedBall 0 1) := by
    apply continuousOn_id.sub
    apply ContinuousOn.sub _ continuousOn_const
    exact hG1d.continuous.comp_continuousOn
      (hΦc.comp hf (fun x hx => hcS' (f x) (mem_image_of_mem f hx)))
  have hgB : MapsTo g (closedBall 0 1) (closedBall 0 1) := by
    intro x hx
    have hfx : f x ∈ f '' closedBall 0 1 := mem_image_of_mem f hx
    have hd : dist (f x) (Φ (f x)) < δ0 := by
      rw [dist_comm, dist_eq_norm]; exact lt_of_le_of_lt (hΦ _ hfx).1 hεδ
    have h1 := hUC (f x) (hSK hfx) (Φ (f x)) (hΦK _ hfx) hd
    rw [hG x hx, dist_eq_norm] at h1
    have h2 := hG1 (Φ (f x)) (hΦK _ hfx)
    have e : g x = (x - G (Φ (f x))) - (G1 (Φ (f x)) - G (Φ (f x))) + a := by
      simp only [g]; abel
    rw [mem_closedBall, dist_zero_right, e]
    have h3 := norm_add_le ((x - G (Φ (f x))) - (G1 (Φ (f x)) - G (Φ (f x)))) a
    have h4 := norm_sub_le (x - G (Φ (f x))) (G1 (Φ (f x)) - G (Φ (f x)))
    linarith
  -- Step 7: Brouwer's fixed point gives a forbidden zero.
  obtain ⟨x0, hx0, hfix⟩ := hB g hgc hgB
  have hw : G1 (Φ (f x0)) - a = 0 := sub_eq_self.1 hfix
  have hzero : G1 (Φ (f x0)) = a := sub_eq_zero.1 hw
  have hfx0 : f x0 ∈ f '' closedBall 0 1 := mem_image_of_mem f hx0
  rcases (hΦ _ hfx0).2 with ⟨h1, h2⟩ | h1
  · rw [h1] at hzero
    have hfar : ε / 2 ≤ dist (f x0) (f 0) := by
      have h3 := dist_triangle (f x0) (f 0) c
      rw [dist_eq_norm (f x0) c, dist_comm (f 0) c] at h3
      linarith
    have hlow := hδG (f x0) hfx0 hfar
    have h4 := hG1 (f x0) (hSK hfx0)
    rw [hzero] at h4
    have h5 := norm_sub_le a (a - G (f x0))
    rw [sub_sub_cancel] at h5
    linarith
  · exact haS ⟨_, h1, hzero⟩

/-- Invariance of domain in `ℝ³` from the two hypotheses, by rescaling the core lemma. -/
private theorem invariance_of_domain
    (hB : ∀ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn g (closedBall 0 1) → MapsTo g (closedBall 0 1) (closedBall 0 1) →
        ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, g x = x)
    (hA : ∀ (K : Set (EuclideanSpace ℝ (Fin 3)))
      (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsCompact K → Continuous G → ∀ η : ℝ, 0 < η →
        ∃ G' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
          Differentiable ℝ G' ∧ ∀ y ∈ K, ‖G' y - G y‖ < η)
    (U : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  have hρ : 0 < r / 2 := half_pos hr
  have hcl : closedBall x (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  let A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z => x + (r / 2) • z
  have hAm : MapsTo A (closedBall 0 1) (closedBall x (r / 2)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have e : x + (r / 2) • z - x = (r / 2) • z := by abel
    rw [mem_closedBall, dist_zero_right] at hz
    simp only [A]
    rw [e, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le hz
  have hAc : Continuous A := by fun_prop
  have hf' : ContinuousOn (f ∘ A) (closedBall 0 1) := (hf.mono hcl).comp hAc.continuousOn hAm
  have hinj' : InjOn (f ∘ A) (closedBall 0 1) := by
    intro z hz w hw h
    have h1 : A z = A w := hinj (hcl (hAm hz)) (hcl (hAm hw)) h
    have h2 : (r / 2) • z = (r / 2) • w := add_left_cancel h1
    exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) hρ.ne' h2
  have hk := center_mem_interior hB hA (f ∘ A) hf' hinj'
  have hA0 : (f ∘ A) 0 = f x := by simp [A]
  rw [hA0] at hk
  have hsub : (f ∘ A) '' closedBall 0 1 ⊆ f '' U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨A z, hcl (hAm hz), rfl⟩
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hk) hsub

/-- Brouwer's fixed point theorem for the closed unit ball of `ℝ³`: every continuous self-map of
the closed unit ball has a fixed point. -/
def H1 : Prop :=
  ∀ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    ContinuousOn g (closedBall 0 1) → MapsTo g (closedBall 0 1) (closedBall 0 1) →
      ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, g x = x

/-- Uniform approximation on compact sets: a continuous map `ℝ³ → ℝ³` is, on any compact set,
uniformly within any `η > 0` of a differentiable map. -/
def H2 : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 3)))
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    IsCompact K → Continuous G → ∀ η : ℝ, 0 < η →
      ∃ G' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        Differentiable ℝ G' ∧ ∀ y ∈ K, ‖G' y - G y‖ < η

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 U f hU hf hinj
  exact invariance_of_domain h1 h2 U f hU hf hinj

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H2_R1
