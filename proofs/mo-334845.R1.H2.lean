-- Credit: @longvvy
import OMAReductions.R_mo_334845_R1

/-!
# Proof of `mo-334845.R1.H2`

We prove the pointwise limit of the angular visibility average `F r t` as `r → 0⁺`:
for each fixed angle `θ ∈ (0, π / 2)` and fixed `t > 0`, `d > 0`, the probability that a tree
of radius `r` at distance `s = t / (d * r)` and angle `θ` is visible from the origin converges
to `(1 + t) * exp (-2 * t)`.

The proof uses three elementary ingredients:
1. **Poisson void probability**: for any bounded measurable `B` in the first quadrant,
   `(orchardLaw d).real {ω | ∀ i, IsTree ω i → center ω i ∉ B} = exp (-d * volume.real B)`.
2. **Exact polar shadow partition on the annulus `ρ ∈ [ε s, (1 - ε) s]`**: every tree in the
   annulus has strictly larger angular radius `arcsin (r / ρ) > arcsin (r / s) = α` than the
   target tree, so its shadow on `[θ - α, θ + α]` is either empty, the whole interval (`A_full`),
   a left prefix (`L_k`), or a right suffix (`R_k`). Partitioning `[θ - α, θ + α]` into `N` equal
   subintervals gives disjoint lower and upper boolean events whose exact probabilities follow
   from the void probability formula alone, and whose polar areas converge to `(1 - 2 ε) t` and
   `(1 - 2 ε) t / N`. Trees outside the annulus that can block the target lie in two rotated
   end-cap rectangles of total intensity `≤ 8 ε t + O(r^2)`.
3. **Dominated convergence in `θ ∈ (0, π / 2)`**: since visibility probabilities lie in `[0, 1]`,
   letting `r → 0⁺`, `N → ∞`, `ε → 0⁺` yields `F r t → t * (1 + t) * exp (-2 * t)`.
-/

namespace OMA.P_mo_334845_R1_H2

open OMA.S_mo_334845 MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators

/-! ### Section 1: Probability measures and measurability of visibility -/

private lemma volume_unitInterval_univ :
    (volume : Measure unitInterval) Set.univ = 1 := by
  change (Measure.comap (Subtype.val : unitInterval → ℝ) volume) Set.univ = 1
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
  show volume (Icc (0 : ℝ) 1) = 1
  simp [Real.volume_Icc]

private instance instIsProbUnitInterval : IsProbabilityMeasure (volume : Measure unitInterval) :=
  ⟨volume_unitInterval_univ⟩

private instance instIsProbUnitSquare :
    IsProbabilityMeasure (volume : Measure (unitInterval × unitInterval)) := by
  change IsProbabilityMeasure ((volume : Measure unitInterval).prod (volume : Measure unitInterval))
  infer_instance

private instance instIsProbCellLaw (d : ℝ≥0) : IsProbabilityMeasure (cellLaw d) := by
  unfold cellLaw
  infer_instance

private instance instIsProbOrchardLaw (d : ℝ≥0) : IsProbabilityMeasure (orchardLaw d) := by
  unfold orchardLaw
  infer_instance

private noncomputable def targetPt (s θ : ℝ) : Plane :=
  !₂[s * Real.cos θ, s * Real.sin θ]

private def VisEvent (r s θ : ℝ) : Set Orchard :=
  {ω | let x := targetPt s θ
    ∃ p : Plane, dist p x = r ∧
      (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q x) ∧
      ∀ i, IsTree ω i → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (S_mo_334845.center ω i)}

private lemma continuous_center (i : TreeIndex) :
    Continuous (fun ω : Orchard => S_mo_334845.center ω i) := by
  have h0 : Continuous (fun ω : Orchard =>
      (i.1 : ℝ) + (((ω (i.1, i.2.1)).2 i.2.2).1 : ℝ)) := by fun_prop
  have h1 : Continuous (fun ω : Orchard =>
      (i.2.1 : ℝ) + (((ω (i.1, i.2.1)).2 i.2.2).2 : ℝ)) := by fun_prop
  have heq : (fun ω : Orchard => S_mo_334845.center ω i) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
        (fun ω : Orchard => ![(i.1 : ℝ) + (((ω (i.1, i.2.1)).2 i.2.2).1 : ℝ),
          (i.2.1 : ℝ) + (((ω (i.1, i.2.1)).2 i.2.2).2 : ℝ)]) := by
    ext ω j
    fin_cases j <;> rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
  fin_cases j
  · simpa using h0
  · simpa using h1

private lemma continuous_targetPt (s : ℝ) : Continuous (fun θ : ℝ => targetPt s θ) := by
  have heq : (fun θ : ℝ => targetPt s θ) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
        (fun θ : ℝ => ![s * Real.cos θ, s * Real.sin θ]) := by
    ext θ j
    fin_cases j <;> rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
  fin_cases j
  · simpa using (by fun_prop : Continuous (fun θ : ℝ => s * Real.cos θ))
  · simpa using (by fun_prop : Continuous (fun θ : ℝ => s * Real.sin θ))

private lemma mem_segment_zero_iff {p q : Plane} :
    q ∈ segment ℝ (0 : Plane) p ↔ ∃ τ : unitInterval, q = (τ : ℝ) • p := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨⟨b, hb, by linarith⟩, ?_⟩
    simp
  · rintro ⟨τ, rfl⟩
    exact ⟨1 - (τ : ℝ), (τ : ℝ), sub_nonneg.mpr τ.2.2, τ.2.1, by ring, by simp⟩

private lemma isClosed_visGraph (r s : ℝ) (hr : 0 < r) :
    IsClosed {z : Orchard × ℝ | z.1 ∈ VisEvent r s z.2} := by
  let S := Metric.sphere (0 : Plane) 1
  let K : Set ((Orchard × ℝ) × S) :=
    {z | let p := targetPt s z.1.2 + r • z.2.1
      (∀ τ : unitInterval, r ≤ dist ((τ : ℝ) • p) (targetPt s z.1.2)) ∧
      ∀ i : TreeIndex, IsTree z.1.1 i →
        ∀ τ : unitInterval, r ≤ dist ((τ : ℝ) • p) (S_mo_334845.center z.1.1 i)}
  have hp_cont : Continuous (fun z : (Orchard × ℝ) × S => targetPt s z.1.2 + r • z.2.1) := by
    have h1 : Continuous (fun z : (Orchard × ℝ) × S => targetPt s z.1.2) :=
      (continuous_targetPt s).comp (continuous_snd.comp continuous_fst)
    have h2 : Continuous (fun z : (Orchard × ℝ) × S => r • z.2.1) := by fun_prop
    exact h1.add h2
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {z : (Orchard × ℝ) × S |
        ∀ τ : unitInterval, r ≤ dist ((τ : ℝ) • (targetPt s z.1.2 + r • z.2.1))
          (targetPt s z.1.2)} := by
      have : {z : (Orchard × ℝ) × S |
          ∀ τ : unitInterval, r ≤ dist ((τ : ℝ) • (targetPt s z.1.2 + r • z.2.1))
            (targetPt s z.1.2)} =
          ⋂ τ : unitInterval, {z | r ≤ dist ((τ : ℝ) • (targetPt s z.1.2 + r • z.2.1))
            (targetPt s z.1.2)} := by
        ext z; simp
      rw [this]
      refine isClosed_iInter fun τ => isClosed_le continuous_const ?_
      have hτp : Continuous (fun z : (Orchard × ℝ) × S => (τ : ℝ) • (targetPt s z.1.2 + r • z.2.1)) :=
        (continuous_const_smul (τ : ℝ)).comp hp_cont
      exact hτp.dist ((continuous_targetPt s).comp (continuous_snd.comp continuous_fst))
    have h2 : IsClosed {z : (Orchard × ℝ) × S |
        ∀ i : TreeIndex, IsTree z.1.1 i →
          ∀ τ : unitInterval, r ≤ dist ((τ : ℝ) • (targetPt s z.1.2 + r • z.2.1))
            (S_mo_334845.center z.1.1 i)} := by
      have : {z : (Orchard × ℝ) × S |
          ∀ i : TreeIndex, IsTree z.1.1 i →
            ∀ τ : unitInterval, r ≤ dist ((τ : ℝ) • (targetPt s z.1.2 + r • z.2.1))
              (S_mo_334845.center z.1.1 i)} =
          ⋂ i : TreeIndex,
            ({z : (Orchard × ℝ) × S | ¬ IsTree z.1.1 i} ∪
              ⋂ τ : unitInterval, {z | r ≤ dist ((τ : ℝ) • (targetPt s z.1.2 + r • z.2.1))
                (S_mo_334845.center z.1.1 i)}) := by
        ext z; simp [imp_iff_not_or]
      rw [this]
      refine isClosed_iInter fun i => IsClosed.union ?_ ?_
      · have hdisc : Continuous (fun z : (Orchard × ℝ) × S => (z.1.1 (i.1, i.2.1)).1) :=
          continuous_fst.comp ((continuous_apply (i.1, i.2.1)).comp (continuous_fst.comp continuous_fst))
        exact (isClosed_discrete {n : ℕ | ¬ i.2.2 < n}).preimage hdisc
      · refine isClosed_iInter fun τ => isClosed_le continuous_const ?_
        have hτp : Continuous (fun z : (Orchard × ℝ) × S => (τ : ℝ) • (targetPt s z.1.2 + r • z.2.1)) :=
          (continuous_const_smul (τ : ℝ)).comp hp_cont
        exact hτp.dist ((continuous_center i).comp (continuous_fst.comp continuous_fst))
    exact h1.inter h2
  have himg : {z : Orchard × ℝ | z.1 ∈ VisEvent r s z.2} = Prod.fst '' K := by
    ext ⟨ω, θ⟩
    constructor
    · rintro ⟨p, hpdist, hself, hall⟩
      let u : Plane := r⁻¹ • (p - targetPt s θ)
      have hu : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hr]
        rw [← dist_eq_norm, hpdist, inv_mul_cancel₀ hr.ne']
      refine ⟨((ω, θ), ⟨u, hu⟩), ?_, rfl⟩
      have hpu : targetPt s θ + r • u = p := by
        simp only [u, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      refine ⟨?_, ?_⟩
      · intro τ
        rw [hpu]
        exact hself _ (mem_segment_zero_iff.mpr ⟨τ, rfl⟩)
      · intro i hi τ
        rw [hpu]
        exact hall i hi _ (mem_segment_zero_iff.mpr ⟨τ, rfl⟩)
    · rintro ⟨⟨⟨ω', θ'⟩, ⟨u, hu⟩⟩, ⟨hself, hall⟩, hEq⟩
      cases hEq
      refine ⟨targetPt s θ + r • u, ?_, ?_, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        have hu1 : ‖u‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hu
        rw [hu1, mul_one]
      · intro q hq
        obtain ⟨τ, rfl⟩ := mem_segment_zero_iff.mp hq
        exact hself τ
      · intro i hi q hq
        obtain ⟨τ, rfl⟩ := mem_segment_zero_iff.mp hq
        exact hall i hi τ
  rw [himg]
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)
  exact isClosedMap_fst_of_compactSpace K hK_closed

private lemma measurable_visProb (d : ℝ≥0) (r s : ℝ) (hr : 0 < r) :
    Measurable (fun θ : ℝ => (orchardLaw d).real (VisEvent r s θ)) := by
  let S : Set (Orchard × ℝ) := {z | z.1 ∈ VisEvent r s z.2}
  have hS : MeasurableSet S := (isClosed_visGraph r s hr).measurableSet
  have hmeas_enn : Measurable (fun θ : ℝ => orchardLaw d (VisEvent r s θ)) := by
    have hEq : (fun θ : ℝ => orchardLaw d (VisEvent r s θ)) =
        (fun θ : ℝ => orchardLaw d ((fun ω => (ω, θ)) ⁻¹' S)) := rfl
    rw [hEq]
    exact _root_.measurable_measure_prodMk_right hS
  exact ENNReal.measurable_toReal.comp hmeas_enn

/-! ### Section 2: Exact Poisson void probability on bounded measurable sets -/

private def NoTree (B : Set Plane) : Set Orchard :=
  {ω : Orchard | ∀ i : TreeIndex, IsTree ω i → S_mo_334845.center ω i ∉ B}

private def cellLoc (c : ℕ × ℕ) (u : unitInterval × unitInterval) : Plane :=
  !₂[(c.1 : ℝ) + (u.1 : ℝ), (c.2 : ℝ) + (u.2 : ℝ)]

private def cellRect (c : ℕ × ℕ) : Set Plane :=
  {p : Plane | (c.1 : ℝ) ≤ p 0 ∧ p 0 < (c.1 : ℝ) + 1 ∧ (c.2 : ℝ) ≤ p 1 ∧ p 1 < (c.2 : ℝ) + 1}

private lemma measurable_cellLoc (c : ℕ × ℕ) : Measurable (cellLoc c) := by
  have hcont : Continuous (cellLoc c) := by
    have heq : cellLoc c = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
        (fun u : unitInterval × unitInterval =>
          ![(c.1 : ℝ) + (u.1 : ℝ), (c.2 : ℝ) + (u.2 : ℝ)]) := by
      ext u j
      fin_cases j <;> rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · simpa using (by fun_prop : Continuous (fun u : unitInterval × unitInterval => (c.1 : ℝ) + (u.1 : ℝ)))
    · simpa using (by fun_prop : Continuous (fun u : unitInterval × unitInterval => (c.2 : ℝ) + (u.2 : ℝ)))
  exact hcont.measurable

private lemma planeToProd_measurePreserving :
    MeasurePreserving (fun p : Plane => (p 0, p 1)) volume volume := by
  have h1 : MeasurePreserving (WithLp.ofLp : Plane → (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

private lemma prodToPlane_measurePreserving :
    MeasurePreserving (fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane)) volume volume := by
  have h1 : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have heq : (fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane)) =
      (WithLp.toLp 2) ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
    ext ⟨x, y⟩ j
    fin_cases j <;> rfl
  rw [heq]
  exact h1.comp h2

private lemma cellLoc_preimage_volume (c : ℕ × ℕ) {B : Set Plane} (hB : MeasurableSet B) :
    (volume : Measure (unitInterval × unitInterval)) ((cellLoc c) ⁻¹' B) =
      volume (B ∩ cellRect c) := by
  let f : ℝ × ℝ → Plane := fun q => !₂[q.1, q.2]
  let B' : Set (ℝ × ℝ) := f ⁻¹' B
  have hB'_meas : MeasurableSet B' := hB.preimage prodToPlane_measurePreserving.measurable
  let tr : ℝ × ℝ → ℝ × ℝ := fun q => ((c.1 : ℝ) + q.1, (c.2 : ℝ) + q.2)
  have htr_mp : MeasurePreserving tr volume volume :=
    (measurePreserving_add_left volume (c.1 : ℝ)).prod (measurePreserving_add_left volume (c.2 : ℝ))
  let T : Set (ℝ × ℝ) := tr ⁻¹' B'
  have hT_meas : MeasurableSet T := hB'_meas.preimage htr_mp.measurable
  let ι : unitInterval × unitInterval → ℝ × ℝ := fun u => ((u.1 : ℝ), (u.2 : ℝ))
  have hpre : (cellLoc c) ⁻¹' B = ι ⁻¹' T := by
    ext u
    simp [T, B', tr, f, ι, cellLoc]
  rw [hpre]
  have hS_meas : MeasurableSet (ι ⁻¹' T) := hT_meas.preimage (by fun_prop)
  -- Compute product measure on unitInterval × unitInterval via Fubini
  change ((volume : Measure unitInterval).prod (volume : Measure unitInterval)) (ι ⁻¹' T) = _
  rw [Measure.prod_apply hS_meas]
  have hinner : ∀ x : unitInterval,
      (volume : Measure unitInterval) (Prod.mk x ⁻¹' (ι ⁻¹' T)) =
        volume (Prod.mk (x : ℝ) ⁻¹' (T ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := by
    intro x
    have hmx : MeasurableSet (Prod.mk x ⁻¹' (ι ⁻¹' T)) :=
      hS_meas.preimage (measurable_const.prodMk measurable_id)
    change (Measure.comap (Subtype.val : unitInterval → ℝ) volume) (Prod.mk x ⁻¹' (ι ⁻¹' T)) = _
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      _ hmx]
    congr 1
    ext y
    constructor
    · rintro ⟨⟨y', hy'⟩, hmem, rfl⟩
      exact ⟨hmem, x.2, hy'⟩
    · rintro ⟨hmem, _, hy'⟩
      exact ⟨⟨y, hy'⟩, hmem, rfl⟩
  simp_rw [hinner]
  have hlint :
      ∫⁻ (x : unitInterval), volume (Prod.mk (x : ℝ) ⁻¹' (T ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) ∂volume =
        ∫⁻ x in Icc (0 : ℝ) 1, volume (Prod.mk x ⁻¹' (T ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) :=
    MeasureTheory.lintegral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Icc
      (fun a : ℝ => volume (Prod.mk a ⁻¹' (T ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))))
  rw [hlint]
  have hprod_eq :
      ∫⁻ x in Icc (0 : ℝ) 1, volume (Prod.mk x ⁻¹' (T ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) =
        volume (T ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (hT_meas.inter (measurableSet_Icc.prod measurableSet_Icc))]
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp [hx]
    · simp only [Set.indicator_of_notMem hx]
      have hemp : Prod.mk x ⁻¹' (T ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro y hy
        exact hx hy.2.1
      rw [hemp, measure_empty]
  rw [hprod_eq]
  have htr_img : tr ⁻¹' (B' ∩ (Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Icc (c.2 : ℝ) ((c.2 : ℝ) + 1))) =
      T ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, mem_Icc, tr, T]
    constructor <;> rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩ <;>
      exact ⟨h1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [← htr_img, htr_mp.measure_preimage
    (hB'_meas.inter (measurableSet_Icc.prod measurableSet_Icc)).nullMeasurableSet]
  -- Replace closed box with half-open box (difference has measure zero)
  have hdiff_zero :
      volume ((Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Icc (c.2 : ℝ) ((c.2 : ℝ) + 1)) \
        (Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1))) = 0 := by
    have hsub : (Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Icc (c.2 : ℝ) ((c.2 : ℝ) + 1)) \
        (Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1)) ⊆
        ({(c.1 : ℝ) + 1} ×ˢ Icc (c.2 : ℝ) ((c.2 : ℝ) + 1)) ∪
        (Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ {(c.2 : ℝ) + 1}) := by
      rintro ⟨x, y⟩ ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hnot⟩
      by_cases hx : x = (c.1 : ℝ) + 1
      · exact Or.inl ⟨hx, hy1, hy2⟩
      · right
        have hlt : x < (c.1 : ℝ) + 1 := lt_of_le_of_ne hx2 hx
        have hy : y = (c.2 : ℝ) + 1 := by
          by_contra hne
          exact hnot ⟨⟨hx1, hlt⟩, ⟨hy1, lt_of_le_of_ne hy2 hne⟩⟩
        exact ⟨⟨hx1, hx2⟩, hy⟩
    refine measure_mono_null hsub ?_
    refine measure_union_null ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hbox_eq :
      volume (B' ∩ (Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Icc (c.2 : ℝ) ((c.2 : ℝ) + 1))) =
      volume (B' ∩ (Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1))) := by
    apply le_antisymm
    · have hsub : B' ∩ (Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Icc (c.2 : ℝ) ((c.2 : ℝ) + 1)) ⊆
          (B' ∩ (Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1))) ∪
          ((Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Icc (c.2 : ℝ) ((c.2 : ℝ) + 1)) \
            (Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1))) := by
        rintro q ⟨hqB, hqI⟩
        by_cases h : q ∈ Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1)
        · exact Or.inl ⟨hqB, h⟩
        · exact Or.inr ⟨hqI, h⟩
      calc volume (B' ∩ (Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Icc (c.2 : ℝ) ((c.2 : ℝ) + 1)))
          ≤ volume ((B' ∩ (Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1))) ∪
              ((Icc (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Icc (c.2 : ℝ) ((c.2 : ℝ) + 1)) \
                (Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1)))) := measure_mono hsub
        _ ≤ volume (B' ∩ (Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1))) + 0 := by
            rw [← hdiff_zero]; exact measure_union_le _ _
        _ = _ := add_zero _
    · exact measure_mono (Set.inter_subset_inter_right _ (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self))
  rw [hbox_eq]
  have hrect_pre : f ⁻¹' (B ∩ cellRect c) =
      B' ∩ (Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1)) := by
    ext ⟨x, y⟩
    simp [B', f, cellRect, mem_Ico, and_assoc]
  rw [← hrect_pre]
  have hrect_meas : MeasurableSet (cellRect c) := by
    have : cellRect c = (fun p : Plane => p 0) ⁻¹' Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ∩
        (fun p : Plane => p 1) ⁻¹' Ico (c.2 : ℝ) ((c.2 : ℝ) + 1) := by
      ext p; simp [cellRect, mem_Ico, and_assoc]
    rw [this]
    exact (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  exact prodToPlane_measurePreserving.measure_preimage (hB.inter hrect_meas).nullMeasurableSet

private lemma cellLaw_void_prob (d : ℝ≥0) (c : ℕ × ℕ) {B : Set Plane} (hB : MeasurableSet B) :
    cellLaw d {z : Cell | ∀ k < z.1, cellLoc c (z.2 k) ∉ B} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * volume.real (B ∩ cellRect c))) := by
  let S : Set (unitInterval × unitInterval) := (cellLoc c) ⁻¹' B
  have hS : MeasurableSet S := hB.preimage (measurable_cellLoc c)
  let E : Set Cell := {z : Cell | ∀ k < z.1, z.2 k ∈ Sᶜ}
  change cellLaw d E = _
  have hE_meas : MeasurableSet E := by
    have : E = ⋂ k : ℕ, ({z : Cell | z.1 ≤ k} ∪ {z : Cell | z.2 k ∈ Sᶜ}) := by
      ext z; simp [E, imp_iff_not_or, not_lt]
    rw [this]
    refine MeasurableSet.iInter fun k => MeasurableSet.union ?_ ?_
    · exact (MeasurableSet.of_discrete (s := {n : ℕ | n ≤ k})).preimage measurable_fst
    · exact hS.compl.preimage ((measurable_pi_apply k).comp measurable_snd)
  unfold cellLaw
  rw [Measure.prod_apply hE_meas]
  have hsec : ∀ n : ℕ,
      (Measure.infinitePi fun _ : ℕ => (volume : Measure (unitInterval × unitInterval)))
        (Prod.mk n ⁻¹' E) = (volume Sᶜ) ^ n := by
    intro n
    have hpre : Prod.mk n ⁻¹' E = Set.pi (Finset.range n : Set ℕ) (fun _ => Sᶜ) := by
      ext f
      simp [E, Set.mem_pi]
    rw [hpre, Measure.infinitePi_pi _ (fun _ _ => hS.compl)]
    simp
  simp_rw [hsec]
  rw [lintegral_countable']
  have hp_le : volume S ≤ 1 := by
    calc volume S ≤ volume (Set.univ : Set (unitInterval × unitInterval)) := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hp_compl : volume Sᶜ = ENNReal.ofReal (1 - volume.real S) := by
    rw [measure_compl hS (ne_top_of_le_ne_top ENNReal.one_ne_top hp_le), measure_univ]
    have hreal : volume.real S ≤ 1 := by
      rw [Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hp_le
    rw [ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one,
      Measure.real, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp_le)]
  have hvol_eq : volume.real S = volume.real (B ∩ cellRect c) := by
    simp only [Measure.real, S, cellLoc_preimage_volume c hB]
  rw [hp_compl, hvol_eq]
  set p : ℝ := volume.real (B ∩ cellRect c)
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    rw [← hvol_eq, Measure.real, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hp_le
  let q : ℝ≥0 := ⟨(d : ℝ) * (1 - p), mul_nonneg d.coe_nonneg (sub_nonneg.mpr hp1)⟩
  have hq_val : (q : ℝ) = (d : ℝ) * (1 - p) := rfl
  have hterm : ∀ n : ℕ,
      (ENNReal.ofReal (1 - p)) ^ n * poissonMeasure d {n} =
        ENNReal.ofReal (Real.exp (-(d : ℝ) * p) * (Real.exp (-(q : ℝ)) * (q : ℝ) ^ n / (n.factorial : ℝ))) := by
    intro n
    rw [poissonMeasure_singleton,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [hq_val]
    have hexp : Real.exp (-(d : ℝ) * p) * Real.exp (-((d : ℝ) * (1 - p))) = Real.exp (-(d : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 - p) ^ n * (Real.exp (-(d : ℝ)) * (d : ℝ) ^ n / (n.factorial : ℝ))
        = Real.exp (-(d : ℝ)) * ((d : ℝ) * (1 - p)) ^ n / (n.factorial : ℝ) := by
            rw [mul_pow]; ring
      _ = Real.exp (-(d : ℝ) * p) * (Real.exp (-((d : ℝ) * (1 - p))) *
            ((d : ℝ) * (1 - p)) ^ n / (n.factorial : ℝ)) := by
            rw [← hexp]; ring
  simp_rw [hterm]
  have hsum_q : HasSum (fun n : ℕ => Real.exp (-(q : ℝ)) * (q : ℝ) ^ n / (n.factorial : ℝ)) 1 :=
    hasSum_one_poissonMeasure q
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum_q.summable.mul_left _),
    tsum_mul_left, hsum_q.tsum_eq, mul_one]

private lemma orchard_void_prob (d : ℝ≥0) {B : Set Plane} (hB : MeasurableSet B)
    (M : ℕ) (hsub : ∀ p ∈ B, 0 ≤ p 0 ∧ p 0 < (M : ℝ) ∧ 0 ≤ p 1 ∧ p 1 < (M : ℝ)) :
    (orchardLaw d).real (NoTree B) = Real.exp (-(d : ℝ) * volume.real B) := by
  let S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M
  let E_c (c : ℕ × ℕ) : Set Cell := {z : Cell | ∀ k < z.1, cellLoc c (z.2 k) ∉ B}
  have hEc_meas : ∀ c ∈ S, MeasurableSet (E_c c) := by
    intro c _
    have : E_c c = ⋂ k : ℕ, ({z : Cell | z.1 ≤ k} ∪ {z : Cell | cellLoc c (z.2 k) ∉ B}) := by
      ext z; simp [E_c, imp_iff_not_or, not_lt]
    rw [this]
    refine MeasurableSet.iInter fun k => MeasurableSet.union ?_ ?_
    · exact (MeasurableSet.of_discrete (s := {n : ℕ | n ≤ k})).preimage measurable_fst
    · exact hB.compl.preimage ((measurable_cellLoc c).comp ((measurable_pi_apply k).comp measurable_snd))
  have hNoTree_eq : NoTree B = Set.pi (S : Set (ℕ × ℕ)) E_c := by
    ext ω
    constructor
    · intro hω c _ k hk
      exact hω (c.1, c.2, k) hk
    · intro hω ⟨i, j, k⟩ hk hmem
      have hiM : i < M := by
        have hlt := (hsub _ hmem).2.1
        have hu : (0 : ℝ) ≤ ((ω (i, j)).2 k).1 := (((ω (i, j)).2 k).1).2.1
        have hcoord : S_mo_334845.center ω (i, j, k) 0 = (i : ℝ) + (((ω (i, j)).2 k).1 : ℝ) := rfl
        have : (i : ℝ) < (M : ℝ) := by linarith
        exact_mod_cast this
      have hjM : j < M := by
        have hlt := (hsub _ hmem).2.2.2
        have hu : (0 : ℝ) ≤ ((ω (i, j)).2 k).2 := (((ω (i, j)).2 k).2).2.1
        have hcoord : S_mo_334845.center ω (i, j, k) 1 = (j : ℝ) + (((ω (i, j)).2 k).2 : ℝ) := rfl
        have : (j : ℝ) < (M : ℝ) := by linarith
        exact_mod_cast this
      have hc : (i, j) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hiM, Finset.mem_range.mpr hjM⟩
      exact hω (i, j) hc k hk hmem
  have hmeas : orchardLaw d (NoTree B) =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * ∑ c ∈ S, volume.real (B ∩ cellRect c))) := by
    rw [hNoTree_eq, orchardLaw, Measure.infinitePi_pi _ hEc_meas]
    have hprod : ∏ c ∈ S, cellLaw d (E_c c) =
        ∏ c ∈ S, ENNReal.ofReal (Real.exp (-(d : ℝ) * volume.real (B ∩ cellRect c))) :=
      Finset.prod_congr rfl fun c _ => cellLaw_void_prob d c hB
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun c _ => (Real.exp_pos _).le),
      ← Real.exp_sum, Finset.mul_sum]
  have hrect_meas : ∀ c : ℕ × ℕ, MeasurableSet (cellRect c) := by
    intro c
    have : cellRect c = (fun p : Plane => p 0) ⁻¹' Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ∩
        (fun p : Plane => p 1) ⁻¹' Ico (c.2 : ℝ) ((c.2 : ℝ) + 1) := by
      ext p; simp [cellRect, mem_Ico, and_assoc]
    rw [this]
    exact (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  have hdisj : Set.PairwiseDisjoint (S : Set (ℕ × ℕ)) (fun c => B ∩ cellRect c) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp1 hp2
    apply hne
    have h1 : c₁.1 = c₂.1 := by
      have a1 := hp1.2.1; have a2 := hp1.2.2.1; have b1 := hp2.2.1; have b2 := hp2.2.2.1
      have hlt1 : c₁.1 < c₂.1 + 1 := by exact_mod_cast (show (c₁.1 : ℝ) < (c₂.1 : ℝ) + 1 by linarith)
      have hlt2 : c₂.1 < c₁.1 + 1 := by exact_mod_cast (show (c₂.1 : ℝ) < (c₁.1 : ℝ) + 1 by linarith)
      omega
    have h2 : c₁.2 = c₂.2 := by
      have a1 := hp1.2.2.2.1; have a2 := hp1.2.2.2.2; have b1 := hp2.2.2.2.1; have b2 := hp2.2.2.2.2
      have hlt1 : c₁.2 < c₂.2 + 1 := by exact_mod_cast (show (c₁.2 : ℝ) < (c₂.2 : ℝ) + 1 by linarith)
      have hlt2 : c₂.2 < c₁.2 + 1 := by exact_mod_cast (show (c₂.2 : ℝ) < (c₁.2 : ℝ) + 1 by linarith)
      omega
    exact Prod.ext h1 h2
  have hunion : (⋃ c ∈ S, B ∩ cellRect c) = B := by
    ext p
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, ⟨_, ⟨_, rfl⟩, hpB, _⟩⟩
      exact hpB
    · intro hp
      obtain ⟨h0, h0M, h1, h1M⟩ := hsub p hp
      let i := Nat.floor (p 0)
      let j := Nat.floor (p 1)
      have hiM : i < M := (Nat.floor_lt h0).mpr h0M
      have hjM : j < M := (Nat.floor_lt h1).mpr h1M
      have hc : (i, j) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hiM, Finset.mem_range.mpr hjM⟩
      refine Set.mem_biUnion hc ⟨hp, ?_⟩
      exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one (p 0), Nat.floor_le h1, Nat.lt_floor_add_one (p 1)⟩
  have hfin : ∀ c ∈ S, volume (B ∩ cellRect c) ≠ ⊤ := by
    intro c _
    have hle : volume (B ∩ cellRect c) ≤ 1 := by
      rw [← cellLoc_preimage_volume c hB]
      calc volume ((cellLoc c) ⁻¹' B) ≤ volume (Set.univ : Set (unitInterval × unitInterval)) :=
            measure_mono (subset_univ _)
        _ = 1 := measure_univ
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hsum : ∑ c ∈ S, volume.real (B ∩ cellRect c) = volume.real B := by
    rw [← measureReal_biUnion_finset hdisj (fun c _ => hB.inter (hrect_meas c)) hfin, hunion]
  rw [Measure.real, hmeas, hsum, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma measurableSet_noTree {B : Set Plane} (hB : MeasurableSet B) :
    MeasurableSet (NoTree B) := by
  have : NoTree B = ⋂ i : TreeIndex, ({ω : Orchard | ¬ IsTree ω i} ∪
      {ω : Orchard | S_mo_334845.center ω i ∉ B}) := by
    ext ω; simp [NoTree, imp_iff_not_or]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.union ?_ ?_
  · have hdisc : Measurable (fun ω : Orchard => (ω (i.1, i.2.1)).1) :=
      measurable_fst.comp (measurable_pi_apply (i.1, i.2.1))
    exact (MeasurableSet.of_discrete (s := {n : ℕ | ¬ i.2.2 < n})).preimage hdisc
  · exact hB.compl.preimage (continuous_center i).measurable

private lemma noTree_union (A B : Set Plane) :
    NoTree (A ∪ B) = NoTree A ∩ NoTree B := by
  ext ω
  simp [NoTree, Set.mem_union, not_or, forall_and]

private lemma orchard_diff_void_prob (d : ℝ≥0) {A B : Set Plane}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hdisj : Disjoint A B)
    (M : ℕ)
    (hsubA : ∀ p ∈ A, 0 ≤ p 0 ∧ p 0 < (M : ℝ) ∧ 0 ≤ p 1 ∧ p 1 < (M : ℝ))
    (hsubB : ∀ p ∈ B, 0 ≤ p 0 ∧ p 0 < (M : ℝ) ∧ 0 ≤ p 1 ∧ p 1 < (M : ℝ)) :
    (orchardLaw d).real (NoTree B \ NoTree A) =
      (1 - Real.exp (-(d : ℝ) * volume.real A)) * Real.exp (-(d : ℝ) * volume.real B) := by
  have hAB : MeasurableSet (A ∪ B) := hA.union hB
  have hsubAB : ∀ p ∈ A ∪ B, 0 ≤ p 0 ∧ p 0 < (M : ℝ) ∧ 0 ≤ p 1 ∧ p 1 < (M : ℝ) := by
    rintro p (hp | hp)
    · exact hsubA p hp
    · exact hsubB p hp
  have hdiff : NoTree B \ NoTree A = NoTree B \ NoTree (A ∪ B) := by
    rw [noTree_union]; ext ω; simp
  have hsub_nt : NoTree (A ∪ B) ⊆ NoTree B := by rw [noTree_union]; exact inter_subset_right
  have hunion_nt : (NoTree B \ NoTree (A ∪ B)) ∪ NoTree (A ∪ B) = NoTree B :=
    Set.sdiff_union_of_subset hsub_nt
  have hdisj_nt : Disjoint (NoTree B \ NoTree (A ∪ B)) (NoTree (A ∪ B)) := disjoint_sdiff_self_left
  have hreal_diff : (orchardLaw d).real (NoTree B \ NoTree (A ∪ B)) =
      (orchardLaw d).real (NoTree B) - (orchardLaw d).real (NoTree (A ∪ B)) := by
    have hadd := measureReal_union (μ := orchardLaw d) hdisj_nt (measurableSet_noTree hAB)
    rw [hunion_nt] at hadd
    linarith
  rw [hdiff, hreal_diff, orchard_void_prob d hB M hsubB, orchard_void_prob d hAB M hsubAB]
  have hfinA : volume A ≠ ⊤ := by
    have hle : A ⊆ (fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane)) '' (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M) := by
      intro p hp
      refine ⟨(p 0, p 1), ⟨⟨(hsubA p hp).1, (hsubA p hp).2.1⟩, ⟨(hsubA p hp).2.2.1, (hsubA p hp).2.2.2⟩⟩, ?_⟩
      ext j; fin_cases j <;> rfl
    have hbox : volume ((fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane)) '' (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M)) ≠ ⊤ := by
      have hpre : (fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane)) '' (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M) =
          (fun p : Plane => (p 0, p 1)) ⁻¹' (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M) := by
        ext p
        constructor
        · rintro ⟨⟨x, y⟩, hxy, rfl⟩; simpa using hxy
        · intro hp; exact ⟨(p 0, p 1), hp, by ext j; fin_cases j <;> rfl⟩
      rw [hpre, planeToProd_measurePreserving.measure_preimage
        (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hbox (measure_mono hle)
  have hfinB : volume B ≠ ⊤ := by
    have hle : B ⊆ (fun p : Plane => (p 0, p 1)) ⁻¹' (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M) := by
      intro p hp
      exact ⟨⟨(hsubB p hp).1, (hsubB p hp).2.1⟩, ⟨(hsubB p hp).2.2.1, (hsubB p hp).2.2.2⟩⟩
    have hbox : volume ((fun p : Plane => (p 0, p 1)) ⁻¹' (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M)) ≠ ⊤ := by
      rw [planeToProd_measurePreserving.measure_preimage
        (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hbox (measure_mono hle)
  rw [measureReal_union hdisj hB hfinA hfinB, mul_add, Real.exp_add]
  ring

/-! ### Section 3: Exact polar geometry, shadow partition, areas, and end-cap bounds -/

private structure SmallParams (r s θ ε : ℝ) : Prop where
  hr : 0 < r
  hs : 0 < s
  hθ0 : 0 < θ
  hθ1 : θ < Real.pi / 2
  hε0 : 0 < ε
  hε4 : ε < 1 / 4
  h_ratio : r ≤ ε * s / 8
  h_ang : 2 * Real.arcsin (r / (ε * s)) < min θ (Real.pi / 2 - θ)

private lemma SmallParams.r_lt_s {r s θ ε : ℝ} (h : SmallParams r s θ ε) : r < s := by
  have := h.h_ratio; have := h.hε4; have := h.hs; nlinarith

private lemma SmallParams.r_div_εs_lt_half {r s θ ε : ℝ} (h : SmallParams r s θ ε) :
    r / (ε * s) < 1 / 2 := by
  have hεs : 0 < ε * s := mul_pos h.hε0 h.hs
  rw [div_lt_iff₀ hεs]
  linarith [h.h_ratio]

private lemma SmallParams.r_div_s_lt_r_div_εs {r s θ ε : ℝ} (h : SmallParams r s θ ε) :
    r / s < r / (ε * s) := by
  have hεs : 0 < ε * s := mul_pos h.hε0 h.hs
  have hlt : ε * s < s := by nlinarith [h.hε4, h.hs]
  exact div_lt_div_of_pos_left h.hr hεs hlt

private lemma SmallParams.arcsin_pos {r s θ ε : ℝ} (h : SmallParams r s θ ε) :
    0 < Real.arcsin (r / s) := by
  rw [Real.arcsin_pos]
  exact div_pos h.hr h.hs

private lemma SmallParams.arcsin_lt {r s θ ε : ℝ} (h : SmallParams r s θ ε) :
    Real.arcsin (r / s) < Real.arcsin (r / (ε * s)) := by
  have h1 : -1 ≤ r / s := by linarith [div_pos h.hr h.hs]
  have h2 : r / (ε * s) ≤ 1 := by linarith [h.r_div_εs_lt_half]
  exact Real.arcsin_lt_arcsin h1 h.r_div_s_lt_r_div_εs h2

private lemma eventually_smallParams (d : ℝ≥0) (hd : 0 < d) (t θ ε : ℝ)
    (ht : 0 < t) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, SmallParams r (t / ((d : ℝ) * r)) θ ε := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : 0 < min θ (Real.pi / 2 - θ) := lt_min hθ0 (sub_pos.mpr hθ1)
  have h_tend0 : Tendsto (fun r : ℝ => r / (ε * (t / ((d : ℝ) * r)))) (𝓝[>] 0) (𝓝 0) := by
    have hEq : (fun r : ℝ => r / (ε * (t / ((d : ℝ) * r)))) =ᶠ[𝓝[>] 0]
        (fun r : ℝ => (d : ℝ) / (ε * t) * r ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      field_simp [hr.ne', hε0.ne', ht.ne', hd'.ne']
    rw [tendsto_congr' hEq]
    have hcont : Continuous (fun r : ℝ => (d : ℝ) / (ε * t) * r ^ 2) := by fun_prop
    have h0 : Tendsto (fun r : ℝ => (d : ℝ) / (ε * t) * r ^ 2) (𝓝[>] 0) (𝓝 ((d : ℝ) / (ε * t) * 0 ^ 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    simpa using h0
  have h_ang_tend : Tendsto (fun r : ℝ => 2 * Real.arcsin (r / (ε * (t / ((d : ℝ) * r)))))
      (𝓝[>] 0) (𝓝 0) := by
    have hcomp := (Real.continuous_arcsin.tendsto 0).comp h_tend0
    simpa [Real.arcsin_zero] using hcomp.const_mul 2
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r / (ε * (t / ((d : ℝ) * r))) < 1 / 8 :=
    h_tend0.eventually (Iio_mem_nhds (by norm_num))
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0,
      2 * Real.arcsin (r / (ε * (t / ((d : ℝ) * r)))) < min θ (Real.pi / 2 - θ) :=
    h_ang_tend.eventually (Iio_mem_nhds hm)
  filter_upwards [self_mem_nhdsWithin, h1, h2] with r (hr : 0 < r) hr1 hr2
  have hs : 0 < t / ((d : ℝ) * r) := div_pos ht (mul_pos hd' hr)
  have hεs : 0 < ε * (t / ((d : ℝ) * r)) := mul_pos hε0 hs
  refine ⟨hr, hs, hθ0, hθ1, hε0, hε4, ?_, hr2⟩
  have := (div_lt_iff₀ hεs).mp hr1
  linarith

/-! #### Elementary arcsin bounds -/

private lemma le_arcsin_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ Real.arcsin x := by
  have hsin : Real.sin x ≤ x := Real.sin_le hx0
  have hx' : x ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  calc x = Real.arcsin (Real.sin x) := (Real.arcsin_sin (by linarith) hx').symm
    _ ≤ Real.arcsin x := Real.arcsin_le_arcsin hsin

private lemma arcsin_le_div_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.arcsin x ≤ x / Real.sqrt (1 - x ^ 2) := by
  set y := Real.arcsin x
  have hy0 : 0 ≤ y := Real.arcsin_nonneg.mpr hx0
  have hy1 : y < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hx1
  have hsin : Real.sin y = x := Real.sin_arcsin (by linarith) hx1.le
  have hcos : Real.cos y = Real.sqrt (1 - x ^ 2) := Real.cos_arcsin x
  have hcos_pos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy1⟩
  rw [← hcos, le_div_iff₀ hcos_pos, ← hsin]
  -- Show y * cos y ≤ sin y on [0, π/2] via MVT on g(t) = sin t - t * cos t
  let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hg_mono : MonotoneOn g (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · exact ((Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos)).differentiableOn)
    · intro t ht
      have hderiv : HasDerivAt g (Real.cos t - (1 * Real.cos t + t * (-Real.sin t))) t :=
        (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
      rw [hderiv.deriv]
      have hsimp : Real.cos t - (1 * Real.cos t + t * (-Real.sin t)) = t * Real.sin t := by ring
      rw [hsimp]
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have ht1 : t ≤ Real.pi := by linarith [(interior_subset ht).2, Real.pi_pos]
      exact mul_nonneg ht0 (Real.sin_nonneg_of_mem_Icc ⟨ht0, ht1⟩)
  have h0 : g 0 ≤ g y := hg_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hy0, hy1.le⟩ hy0
  simp only [g, Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

/-! #### Front arc parameterization of the target circle -/

private noncomputable def frontRad (r s u : ℝ) : ℝ :=
  let α := Real.arcsin (r / s)
  s * Real.cos (u * α) - Real.sqrt (r ^ 2 - s ^ 2 * Real.sin (u * α) ^ 2)

private noncomputable def frontPt (r s θ u : ℝ) : Plane :=
  let α := Real.arcsin (r / s)
  let ρ := frontRad r s u
  !₂[ρ * Real.cos (θ + u * α), ρ * Real.sin (θ + u * α)]

private lemma plane_dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma plane_norm_sq (p : Plane) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  have := plane_dist_sq p 0
  simpa [dist_zero_right] using this

private lemma abs_sin_eq_sin_abs {x : ℝ} (hx : |x| ≤ Real.pi) :
    |Real.sin x| = Real.sin |x| := by
  rcases le_total 0 x with hnn | hnp
  · rw [abs_of_nonneg hnn]
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hnn, by linarith [(abs_le.mp hx).2]⟩)
  · rw [abs_of_nonpos hnp, Real.sin_neg]
    have hnn : 0 ≤ Real.sin (-x) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [(abs_le.mp hx).1]⟩
    rw [Real.sin_neg] at hnn
    exact abs_of_nonpos (by linarith)

private lemma dist_polar_sq (ρ₁ θ₁ ρ₂ θ₂ : ℝ) :
    (ρ₁ * Real.cos θ₁ - ρ₂ * Real.cos θ₂) ^ 2 + (ρ₁ * Real.sin θ₁ - ρ₂ * Real.sin θ₂) ^ 2 =
      (ρ₁ - ρ₂ * Real.cos (θ₁ - θ₂)) ^ 2 + (ρ₂ * Real.sin (θ₁ - θ₂)) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (ρ₁ ^ 2 - ρ₂ ^ 2 * (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2)) *
    Real.sin_sq_add_cos_sq θ₁

private lemma frontRad_bounds {r s θ ε u : ℝ} (h : SmallParams r s θ ε)
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    s - 2 * r ≤ frontRad r s u ∧ frontRad r s u ≤ s * Real.cos (u * Real.arcsin (r / s)) ∧
    s ^ 2 * Real.sin (u * Real.arcsin (r / s)) ^ 2 ≤ r ^ 2 := by
  set α := Real.arcsin (r / s)
  have hα0 : 0 < α := h.arcsin_pos
  have hα_lt : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith [h.r_div_s_lt_r_div_εs, h.r_div_εs_lt_half])
  have habs_uα : |u * α| ≤ α := by
    rw [abs_mul, abs_of_pos hα0]
    have : |u| ≤ 1 := abs_le.mpr hu
    nlinarith
  have hsin_le : |Real.sin (u * α)| ≤ r / s := by
    rw [abs_sin_eq_sin_abs (by linarith [Real.pi_pos])]
    calc Real.sin |u * α| ≤ Real.sin α :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg (u * α)]) hα_lt.le habs_uα
      _ = r / s := Real.sin_arcsin (by linarith [div_pos h.hr h.hs]) (by linarith [h.r_div_s_lt_r_div_εs, h.r_div_εs_lt_half])
  have hsq : s ^ 2 * Real.sin (u * α) ^ 2 ≤ r ^ 2 := by
    have h1 : Real.sin (u * α) ^ 2 ≤ (r / s) ^ 2 := by
      rw [← sq_abs (Real.sin (u * α))]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 h.hs.ne')] at this
    exact this
  have hsqrt_le : Real.sqrt (r ^ 2 - s ^ 2 * Real.sin (u * α) ^ 2) ≤ r := by
    calc Real.sqrt (r ^ 2 - s ^ 2 * Real.sin (u * α) ^ 2)
        ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (by linarith [mul_nonneg (sq_nonneg s) (sq_nonneg (Real.sin (u * α)))])
      _ = r := Real.sqrt_sq h.hr.le
  have hcos_ge : 1 - r / s ≤ Real.cos (u * α) := by
    have hcos_pos : 0 ≤ Real.cos (u * α) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(abs_le.mp habs_uα).1], by linarith [(abs_le.mp habs_uα).2]⟩
    have hcos_sq : (1 - r / s) ^ 2 ≤ Real.cos (u * α) ^ 2 := by
      have hsin_sq : Real.sin (u * α) ^ 2 ≤ (r / s) ^ 2 := by
        rw [← sq_abs (Real.sin (u * α))]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      have hrs : 0 ≤ r / s := div_nonneg h.hr.le h.hs.le
      have hrs1 : r / s ≤ 1 := by linarith [h.r_div_s_lt_r_div_εs, h.r_div_εs_lt_half]
      nlinarith [Real.sin_sq_add_cos_sq (u * α)]
    nlinarith
  refine ⟨?_, ?_, hsq⟩
  · unfold frontRad
    have : s * (1 - r / s) = s - r := by field_simp [h.hs.ne']
    have hscos : s - r ≤ s * Real.cos (u * α) := by
      rw [← this]
      exact mul_le_mul_of_nonneg_left hcos_ge h.hs.le
    linarith
  · unfold frontRad
    linarith [Real.sqrt_nonneg (r ^ 2 - s ^ 2 * Real.sin (u * α) ^ 2)]

private lemma frontPt_dist_target {r s θ ε u : ℝ} (h : SmallParams r s θ ε)
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    dist (frontPt r s θ u) (targetPt s θ) = r := by
  have hrad := frontRad_bounds h hu
  set α := Real.arcsin (r / s)
  set ρ := frontRad r s u
  have hsq : dist (frontPt r s θ u) (targetPt s θ) ^ 2 = r ^ 2 := by
    rw [plane_dist_sq]
    simp only [frontPt, targetPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have htrig :
        (ρ * Real.cos (θ + u * α) - s * Real.cos θ) ^ 2 +
          (ρ * Real.sin (θ + u * α) - s * Real.sin θ) ^ 2 =
        (ρ - s * Real.cos (u * α)) ^ 2 + s ^ 2 * Real.sin (u * α) ^ 2 := by
      have h1 := dist_polar_sq ρ (θ + u * α) s θ
      simp only [add_sub_cancel_left] at h1
      linarith [mul_pow s (Real.sin (u * α)) 2]
    rw [htrig]
    have hdiff : ρ - s * Real.cos (u * α) = -Real.sqrt (r ^ 2 - s ^ 2 * Real.sin (u * α) ^ 2) := by
      simp only [ρ, frontRad]; ring
    rw [hdiff, neg_sq, Real.sq_sqrt (sub_nonneg.mpr hrad.2.2)]
    ring
  nlinarith [dist_nonneg (x := frontPt r s θ u) (y := targetPt s θ), h.hr]

private lemma frontPt_segment_clear {r s θ ε u : ℝ} (h : SmallParams r s θ ε)
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∀ q ∈ segment ℝ (0 : Plane) (frontPt r s θ u), r ≤ dist q (targetPt s θ) := by
  intro q hq
  obtain ⟨τ, rfl⟩ := mem_segment_zero_iff.mp hq
  have hrad := frontRad_bounds h hu
  set α := Real.arcsin (r / s)
  set ρ := frontRad r s u
  have hρ_pos : 0 ≤ ρ := by
    have := h.h_ratio; have := h.hε4; have := h.hs; have := hrad.1
    nlinarith
  have hsq : r ^ 2 ≤ dist ((τ : ℝ) • frontPt r s θ u) (targetPt s θ) ^ 2 := by
    rw [plane_dist_sq]
    simp only [frontPt, targetPt, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have htrig :
        ((τ : ℝ) * (ρ * Real.cos (θ + u * α)) - s * Real.cos θ) ^ 2 +
          ((τ : ℝ) * (ρ * Real.sin (θ + u * α)) - s * Real.sin θ) ^ 2 =
        ((τ : ℝ) * ρ - s * Real.cos (u * α)) ^ 2 + s ^ 2 * Real.sin (u * α) ^ 2 := by
      have h1 := dist_polar_sq ((τ : ℝ) * ρ) (θ + u * α) s θ
      simp only [add_sub_cancel_left] at h1
      have hmul1 : (τ : ℝ) * (ρ * Real.cos (θ + u * α)) = (τ : ℝ) * ρ * Real.cos (θ + u * α) := by ring
      have hmul2 : (τ : ℝ) * (ρ * Real.sin (θ + u * α)) = (τ : ℝ) * ρ * Real.sin (θ + u * α) := by ring
      rw [hmul1, hmul2, h1, mul_pow]
    rw [htrig]
    have hbase : (ρ - s * Real.cos (u * α)) ^ 2 + s ^ 2 * Real.sin (u * α) ^ 2 = r ^ 2 := by
      have hdiff : ρ - s * Real.cos (u * α) = -Real.sqrt (r ^ 2 - s ^ 2 * Real.sin (u * α) ^ 2) := by
        simp only [ρ, frontRad]; ring
      rw [hdiff, neg_sq, Real.sq_sqrt (sub_nonneg.mpr hrad.2.2)]
      ring
    have hτ0 : (0 : ℝ) ≤ τ := τ.2.1
    have hτ1 : (τ : ℝ) ≤ 1 := τ.2.2
    have hdiff_nn : 0 ≤ (1 - (τ : ℝ)) * ρ := mul_nonneg (sub_nonneg.mpr hτ1) hρ_pos
    have hsum_nn : 0 ≤ 2 * s * Real.cos (u * α) - (1 + (τ : ℝ)) * ρ := by
      have hle : ρ ≤ s * Real.cos (u * α) := hrad.2.1
      nlinarith
    have hfact : ((τ : ℝ) * ρ - s * Real.cos (u * α)) ^ 2 - (ρ - s * Real.cos (u * α)) ^ 2 =
        (1 - (τ : ℝ)) * ρ * (2 * s * Real.cos (u * α) - (1 + (τ : ℝ)) * ρ) := by ring
    nlinarith [mul_nonneg hdiff_nn hsum_nn]
  nlinarith [dist_nonneg (x := (τ : ℝ) • frontPt r s θ u) (y := targetPt s θ), h.hr]

private lemma exists_frontPt_of_vis {r s θ ε : ℝ} (h : SmallParams r s θ ε)
    {p : Plane} (hp : dist p (targetPt s θ) = r)
    (hseg : ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (targetPt s θ)) :
    ∃ u ∈ Icc (-1 : ℝ) 1, p = frontPt r s θ u := by
  let a : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ
  let b : ℝ := -p 0 * Real.sin θ + p 1 * Real.cos θ
  have hcs := Real.sin_sq_add_cos_sq θ
  have hnorm_sq : ‖p‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [plane_norm_sq]; dsimp [a, b]; nlinarith
  have hdist_sq : (a - s) ^ 2 + b ^ 2 = r ^ 2 := by
    have h1 := plane_dist_sq p (targetPt s θ)
    rw [hp] at h1
    simp only [targetPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    dsimp [a, b]
    linear_combination -h1 + (p 0 ^ 2 + p 1 ^ 2 - s ^ 2) * hcs
  have ha_pos : 0 < a := by
    have hrs : r < s := h.r_lt_s
    nlinarith [sq_nonneg b, hdist_sq, hrs, h.hr]
  have hp_pos : 0 < ‖p‖ := by
    have : 0 < ‖p‖ ^ 2 := by nlinarith [sq_nonneg b]
    nlinarith [norm_nonneg p]
  -- Segment clearance implies ‖p‖^2 ≤ s * a
  have hproj : ‖p‖ ^ 2 ≤ s * a := by
    by_contra hgt
    push Not at hgt
    -- Choose τ = 1 - δ with small δ > 0 so τ^2 ‖p‖^2 - 2 τ s a + s^2 < r^2
    let δ : ℝ := min (1 / 2) ((‖p‖ ^ 2 - s * a) / (‖p‖ ^ 2))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (sq_pos_of_pos hp_pos))
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ2 : δ ≤ (‖p‖ ^ 2 - s * a) / (‖p‖ ^ 2) := min_le_right _ _
    let τ : unitInterval := ⟨1 - δ, by linarith, by linarith⟩
    have hge := hseg ((τ : ℝ) • p) (mem_segment_zero_iff.mpr ⟨τ, rfl⟩)
    have hsq : r ^ 2 ≤ dist ((τ : ℝ) • p) (targetPt s θ) ^ 2 :=
      pow_le_pow_left₀ h.hr.le hge 2
    have hexp : dist ((τ : ℝ) • p) (targetPt s θ) ^ 2 =
        (τ : ℝ) ^ 2 * ‖p‖ ^ 2 - 2 * (τ : ℝ) * s * a + s ^ 2 := by
      rw [plane_dist_sq]
      simp only [targetPt, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [plane_norm_sq]
      dsimp [a]
      linear_combination s ^ 2 * hcs
    have hdiff : ((1 - δ) ^ 2 * ‖p‖ ^ 2 - 2 * (1 - δ) * s * a + s ^ 2) - r ^ 2 =
        δ * (δ * ‖p‖ ^ 2 - 2 * (‖p‖ ^ 2 - s * a)) := by
      nlinarith [hdist_sq, hnorm_sq]
    have hneg : δ * ‖p‖ ^ 2 - 2 * (‖p‖ ^ 2 - s * a) < 0 := by
      have hmul : δ * ‖p‖ ^ 2 ≤ ‖p‖ ^ 2 - s * a := (le_div_iff₀ (sq_pos_of_pos hp_pos)).mp hδ2
      linarith
    have : (1 - δ) ^ 2 * ‖p‖ ^ 2 - 2 * (1 - δ) * s * a + s ^ 2 < r ^ 2 := by
      nlinarith [mul_neg_of_pos_of_neg hδ0 hneg]
    have hτval : (τ : ℝ) = 1 - δ := rfl
    rw [hexp, hτval] at hsq
    linarith
  -- Key algebraic identity: s^2 * b^2 - r^2 * ‖p‖^2 = -(s * a - ‖p‖^2)^2 ≤ 0
  have hb_bound : |b / ‖p‖| ≤ r / s := by
    have hident : s ^ 2 * b ^ 2 - r ^ 2 * ‖p‖ ^ 2 = -(s * a - ‖p‖ ^ 2) ^ 2 := by
      nlinarith [hdist_sq, hnorm_sq]
    have hle : (b / ‖p‖) ^ 2 ≤ (r / s) ^ 2 := by
      rw [div_pow, div_pow, div_le_div_iff₀ (sq_pos_of_pos hp_pos) (sq_pos_of_pos h.hs)]
      nlinarith [sq_nonneg (s * a - ‖p‖ ^ 2)]
    rw [← sq_abs (b / ‖p‖)] at hle
    nlinarith [abs_nonneg (b / ‖p‖), div_pos h.hr h.hs]
  set α := Real.arcsin (r / s)
  set φ := Real.arcsin (b / ‖p‖)
  have hα0 : 0 < α := h.arcsin_pos
  have hφ_le : |φ| ≤ α := by
    rw [abs_le]
    have h1 := abs_le.mp hb_bound
    have hrs1 : r / s ≤ 1 := by linarith [h.r_div_s_lt_r_div_εs, h.r_div_εs_lt_half]
    constructor
    · rw [← Real.arcsin_neg]
      exact Real.arcsin_le_arcsin h1.1
    · exact Real.arcsin_le_arcsin h1.2
  let u : ℝ := φ / α
  have hu : u ∈ Icc (-1 : ℝ) 1 := by
    have : |u| ≤ 1 := by
      rw [abs_div, abs_of_pos hα0, div_le_one hα0]
      exact hφ_le
    exact abs_le.mp this
  have huα : u * α = φ := div_mul_cancel₀ φ hα0.ne'
  have hsin_φ : Real.sin φ = b / ‖p‖ := by
    have hrs1 : r / s ≤ 1 := by linarith [h.r_div_s_lt_r_div_εs, h.r_div_εs_lt_half]
    have h1 := abs_le.mp hb_bound
    exact Real.sin_arcsin (by linarith) (by linarith)
  have hcos_φ : Real.cos φ = a / ‖p‖ := by
    have hcos_nn : 0 ≤ Real.cos φ := Real.cos_arcsin_nonneg _
    have hsq : Real.cos φ ^ 2 = (a / ‖p‖) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq φ
      rw [hsin_φ] at hsc
      rw [div_pow] at hsc ⊢
      field_simp [hp_pos.ne'] at hsc ⊢
      linarith [hnorm_sq]
    nlinarith [div_pos ha_pos hp_pos]
  have hnorm_eq : ‖p‖ = frontRad r s u := by
    unfold frontRad
    dsimp only
    change ‖p‖ = s * Real.cos (u * α) - Real.sqrt (r ^ 2 - s ^ 2 * Real.sin (u * α) ^ 2)
    rw [huα, hcos_φ, hsin_φ]
    have hrad_sq : (s * (a / ‖p‖) - ‖p‖) ^ 2 = r ^ 2 - s ^ 2 * (b / ‖p‖) ^ 2 := by
      field_simp [hp_pos.ne']
      nlinarith only [hdist_sq, hnorm_sq]
    have hdiff_nn : 0 ≤ s * (a / ‖p‖) - ‖p‖ := by
      rw [sub_nonneg, mul_div_assoc', le_div_iff₀ hp_pos]
      nlinarith only [hproj]
    have hsqrt : Real.sqrt (r ^ 2 - s ^ 2 * (b / ‖p‖) ^ 2) = s * (a / ‖p‖) - ‖p‖ := by
      rw [← hrad_sq, Real.sqrt_sq hdiff_nn]
    linarith only [hsqrt]
  have hpa : p 0 = a * Real.cos θ - b * Real.sin θ := by
    dsimp [a, b]; linear_combination -p 0 * hcs
  have hpb : p 1 = a * Real.sin θ + b * Real.cos θ := by
    dsimp [a, b]; linear_combination -p 1 * hcs
  have hfront : frontPt r s θ u = !₂[‖p‖ * Real.cos (θ + φ), ‖p‖ * Real.sin (θ + φ)] := by
    unfold frontPt
    dsimp only
    rw [← hnorm_eq, huα]
  refine ⟨u, hu, ?_⟩
  rw [hfront]
  ext j
  fin_cases j
  · change p 0 = ‖p‖ * Real.cos (θ + φ)
    rw [Real.cos_add, hcos_φ, hsin_φ, hpa]
    field_simp [hp_pos.ne']
  · change p 1 = ‖p‖ * Real.sin (θ + φ)
    rw [Real.sin_add, hcos_φ, hsin_φ, hpb]
    field_simp [hp_pos.ne']

/-! #### Exact blocking equivalence on the main annulus -/

private lemma annulus_blocks_iff {r s θ ε u ρ φ : ℝ} (h : SmallParams r s θ ε)
    (hu : u ∈ Icc (-1 : ℝ) 1)
    (hρ1 : ε * s ≤ ρ) (hρ2 : ρ ≤ (1 - ε) * s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi / 2) :
    (∃ q ∈ segment ℝ (0 : Plane) (frontPt r s θ u),
        dist q (!₂[ρ * Real.cos φ, ρ * Real.sin φ] : Plane) < r) ↔
      |φ - (θ + u * Real.arcsin (r / s))| < Real.arcsin (r / ρ) := by
  set α := Real.arcsin (r / s)
  set ψ := θ + u * α
  set ρ₀ := frontRad r s u
  have hrad := frontRad_bounds h hu
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos h.hε0 h.hs) hρ1
  have hρ₀_ge : ρ < ρ₀ := by
    have h1 : s - 2 * r ≤ ρ₀ := hrad.1
    have := h.h_ratio; have := h.hε0; have := h.hε4; have := h.hs
    nlinarith
  have hρ₀_pos : 0 < ρ₀ := lt_trans hρ_pos hρ₀_ge
  have hα_pos : 0 < α := h.arcsin_pos
  have hα_lt : α < min θ (Real.pi / 2 - θ) / 2 := by
    have h1 : α < Real.arcsin (r / (ε * s)) := h.arcsin_lt
    linarith [h.h_ang]
  have habs_uα : |u * α| ≤ α := by
    rw [abs_mul, abs_of_pos hα_pos]
    have : |u| ≤ 1 := abs_le.mpr hu
    nlinarith
  have hψ0 : 0 < ψ := by
    have h1 : -α ≤ u * α := (abs_le.mp habs_uα).1
    have h2 : min θ (Real.pi / 2 - θ) ≤ θ := min_le_left _ _
    change 0 < θ + u * α
    linarith
  have hψ1 : ψ < Real.pi / 2 := by
    have h1 : u * α ≤ α := (abs_le.mp habs_uα).2
    have h2 : min θ (Real.pi / 2 - θ) ≤ Real.pi / 2 - θ := min_le_right _ _
    change θ + u * α < Real.pi / 2
    linarith
  have hdiff_lt : |φ - ψ| < Real.pi / 2 := by
    rw [abs_lt]; constructor <;> linarith
  have hcos_pos : 0 < Real.cos (φ - ψ) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hdiff_lt)
  have hdist_formula : ∀ τ : ℝ,
      dist (τ • frontPt r s θ u) (!₂[ρ * Real.cos φ, ρ * Real.sin φ] : Plane) ^ 2 =
        (τ * ρ₀ - ρ * Real.cos (φ - ψ)) ^ 2 + (ρ * Real.sin (φ - ψ)) ^ 2 := by
    intro τ
    rw [plane_dist_sq]
    simp only [frontPt, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (τ * (ρ₀ * Real.cos ψ) - ρ * Real.cos φ) ^ 2 +
      (τ * (ρ₀ * Real.sin ψ) - ρ * Real.sin φ) ^ 2 = _
    have h1 := dist_polar_sq (τ * ρ₀) ψ ρ φ
    have hcos_sym : Real.cos (ψ - φ) = Real.cos (φ - ψ) := by
      rw [← Real.cos_neg (ψ - φ), neg_sub]
    have hsin_sq : (ρ * Real.sin (ψ - φ)) ^ 2 = (ρ * Real.sin (φ - ψ)) ^ 2 := by
      rw [← neg_sub φ ψ, Real.sin_neg]; ring
    have hm1 : τ * (ρ₀ * Real.cos ψ) = τ * ρ₀ * Real.cos ψ := by ring
    have hm2 : τ * (ρ₀ * Real.sin ψ) = τ * ρ₀ * Real.sin ψ := by ring
    rw [hm1, hm2, h1, hcos_sym, hsin_sq]
  have hrρ_lt : r / ρ < 1 := by
    have : r / ρ ≤ r / (ε * s) := div_le_div_of_nonneg_left h.hr.le (mul_pos h.hε0 h.hs) hρ1
    linarith [h.r_div_εs_lt_half]
  constructor
  · rintro ⟨q, hq, hlt⟩
    obtain ⟨τ, rfl⟩ := mem_segment_zero_iff.mp hq
    have hsq : dist ((τ : ℝ) • frontPt r s θ u) (!₂[ρ * Real.cos φ, ρ * Real.sin φ] : Plane) ^ 2 < r ^ 2 :=
      pow_lt_pow_left₀ hlt dist_nonneg (by norm_num)
    rw [hdist_formula] at hsq
    have hsin_lt : |Real.sin (φ - ψ)| < r / ρ := by
      have h1 : (ρ * Real.sin (φ - ψ)) ^ 2 < r ^ 2 := by nlinarith [sq_nonneg ((τ : ℝ) * ρ₀ - ρ * Real.cos (φ - ψ))]
      have h2 : |ρ * Real.sin (φ - ψ)| < r := by
        rw [← sq_abs] at h1
        nlinarith [abs_nonneg (ρ * Real.sin (φ - ψ)), h.hr]
      rw [abs_mul, abs_of_pos hρ_pos] at h2
      exact (lt_div_iff₀' hρ_pos).mpr h2
    rw [abs_sin_eq_sin_abs (by linarith [Real.pi_pos])] at hsin_lt
    calc |φ - ψ| = Real.arcsin (Real.sin |φ - ψ|) :=
          (Real.arcsin_sin (by linarith [abs_nonneg (φ - ψ)]) (le_of_lt hdiff_lt)).symm
      _ < Real.arcsin (r / ρ) :=
          Real.arcsin_lt_arcsin (by linarith [Real.sin_nonneg_of_mem_Icc ⟨abs_nonneg (φ - ψ), by linarith [hdiff_lt, Real.pi_pos]⟩])
            hsin_lt hrρ_lt.le
  · intro hlt
    let τval : ℝ := ρ * Real.cos (φ - ψ) / ρ₀
    have hτ0 : 0 ≤ τval := div_nonneg (mul_nonneg hρ_pos.le hcos_pos.le) hρ₀_pos.le
    have hτ1 : τval ≤ 1 := by
      rw [div_le_one hρ₀_pos]
      have : ρ * Real.cos (φ - ψ) ≤ ρ * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) hρ_pos.le
      linarith
    refine ⟨τval • frontPt r s θ u,
      mem_segment_zero_iff.mpr ⟨⟨τval, hτ0, hτ1⟩, rfl⟩, ?_⟩
    have hsin_lt : |Real.sin (φ - ψ)| < r / ρ := by
      rw [abs_sin_eq_sin_abs (by linarith [Real.pi_pos])]
      calc Real.sin |φ - ψ| < Real.sin (Real.arcsin (r / ρ)) :=
            Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg (φ - ψ)])
              (Real.arcsin_le_pi_div_two _) hlt
        _ = r / ρ := Real.sin_arcsin (by linarith [div_pos h.hr hρ_pos]) hrρ_lt.le
    have hsq : dist (τval • frontPt r s θ u)
        (!₂[ρ * Real.cos φ, ρ * Real.sin φ] : Plane) ^ 2 < r ^ 2 := by
      rw [hdist_formula]
      have hzero : τval * ρ₀ - ρ * Real.cos (φ - ψ) = 0 := by
        dsimp [τval]; rw [div_mul_cancel₀ _ hρ₀_pos.ne', sub_self]
      rw [hzero, zero_pow (by norm_num), zero_add]
      have hmul : |ρ * Real.sin (φ - ψ)| < r := by
        rw [abs_mul, abs_of_pos hρ_pos]
        exact (lt_div_iff₀' hρ_pos).mp hsin_lt
      rw [← sq_abs (ρ * Real.sin (φ - ψ))]
      exact pow_lt_pow_left₀ hmul (abs_nonneg _) (by norm_num)
    nlinarith [dist_nonneg (x := τval • frontPt r s θ u)
      (y := (!₂[ρ * Real.cos φ, ρ * Real.sin φ] : Plane)), h.hr]

/-! #### Polar regions and exact polar area formula -/

private noncomputable def polarRegion (S : Set (ℝ × ℝ)) : Set Plane :=
  (fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane)) '' (polarCoord.symm '' S)

private lemma polarCoord_symm_image_measurableSet {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hsub : S ⊆ polarCoord.target) :
    MeasurableSet (polarCoord.symm '' S) := by
  have himg : polarCoord.symm '' S =
      Subtype.val '' ((fun x : polarCoord.source => polarCoord x.1) ⁻¹' S) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨polarCoord.symm p, polarCoord.map_target (hsub hp)⟩, ?_, rfl⟩
      show polarCoord (polarCoord.symm p) ∈ S
      rwa [polarCoord.right_inv (hsub hp)]
    · rintro ⟨⟨q', hq'⟩, hmem, rfl⟩
      exact ⟨polarCoord q', hmem, polarCoord.left_inv hq'⟩
  rw [himg]
  have hmeas_sub : Measurable (fun x : polarCoord.source => polarCoord x.1) :=
    polarCoord.continuousOn.domRestrict.measurable
  exact (MeasurableEmbedding.subtype_coe polarCoord.open_source.measurableSet).measurableSet_image.mpr
    (hS.preimage hmeas_sub)

private lemma polarRegion_measurableSet {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hsub : S ⊆ polarCoord.target) :
    MeasurableSet (polarRegion S) := by
  have h1 := polarCoord_symm_image_measurableSet hS hsub
  have h2 : polarRegion S = (fun p : Plane => (p 0, p 1)) ⁻¹' (polarCoord.symm '' S) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; simpa using hq
    · intro hp; exact ⟨(p 0, p 1), hp, by ext j; fin_cases j <;> rfl⟩
  rw [h2]
  exact h1.preimage planeToProd_measurePreserving.measurable

private lemma volume_polarRegion {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hsub : S ⊆ polarCoord.target) :
    volume (polarRegion S) = ∫⁻ p in S, ENNReal.ofReal p.1 := by
  have h2 : polarRegion S = (fun p : Plane => (p 0, p 1)) ⁻¹' (polarCoord.symm '' S) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; simpa using hq
    · intro hp; exact ⟨(p 0, p 1), hp, by ext j; fin_cases j <;> rfl⟩
  have himg_meas : MeasurableSet (polarCoord.symm '' S) :=
    polarCoord_symm_image_measurableSet hS hsub
  rw [h2, planeToProd_measurePreserving.measure_preimage himg_meas.nullMeasurableSet,
    ← lintegral_indicator_one himg_meas, ← lintegral_comp_polarCoord_symm]
  have hcongr :
      ∫⁻ (p : ℝ × ℝ) in polarCoord.target,
        ENNReal.ofReal p.1 • (polarCoord.symm '' S).indicator 1 (polarCoord.symm p) =
      ∫⁻ (p : ℝ × ℝ) in polarCoord.target, S.indicator (fun p => ENNReal.ofReal p.1) p := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_
    intro p hp
    by_cases hpS : p ∈ S
    · have hmem : polarCoord.symm p ∈ polarCoord.symm '' S := ⟨p, hpS, rfl⟩
      dsimp only
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hpS, Pi.one_apply, smul_eq_mul, mul_one]
    · have hnot : polarCoord.symm p ∉ polarCoord.symm '' S := by
        rintro ⟨p', hp', hEq⟩
        have : p' = p := polarCoord.symm.injOn (hsub hp') hp hEq
        exact hpS (this ▸ hp')
      dsimp only
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hpS, smul_zero]
  rw [hcongr, setLIntegral_indicator hS, Set.inter_eq_left.mpr hsub]

private lemma volume_polarBand {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (_hfg : ∀ ρ ∈ Icc a b, f ρ ≤ g ρ)
    (hsub : ∀ ρ ∈ Icc a b, -Real.pi < f ρ ∧ g ρ < Real.pi)
    (hclosed : Bool) :
    let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧
      (if hclosed then f p.1 < p.2 ∧ p.2 ≤ g p.1
       else f p.1 ≤ p.2 ∧ p.2 < g p.1)}
    MeasurableSet (polarRegion S) ∧
    volume (polarRegion S) = ∫⁻ ρ in Icc a b, ENNReal.ofReal (ρ * (g ρ - f ρ)) := by
  intro S
  have hS_meas : MeasurableSet S := by
    cases hclosed
    · have : S = (Prod.fst ⁻¹' Icc a b) ∩ {p : ℝ × ℝ | f p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 < g p.1} := by
        ext p; simp [S, and_assoc]
      rw [this]
      exact ((measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_le (hf.comp measurable_fst) measurable_snd)).inter
        (measurableSet_lt measurable_snd (hg.comp measurable_fst))
    · have : S = (Prod.fst ⁻¹' Icc a b) ∩ {p : ℝ × ℝ | f p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 ≤ g p.1} := by
        ext p; simp [S, and_assoc]
      rw [this]
      exact ((measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_lt (hf.comp measurable_fst) measurable_snd)).inter
        (measurableSet_le measurable_snd (hg.comp measurable_fst))
  have hS_sub : S ⊆ polarCoord.target := by
    rintro ⟨ρ, φ⟩ ⟨hρ, hφ⟩
    rw [polarCoord_target]
    refine ⟨lt_of_lt_of_le ha hρ.1, ?_⟩
    have hb := hsub ρ hρ
    cases hclosed <;> simp only [Bool.false_eq_true, ↓reduceIte] at hφ <;> constructor <;> linarith
  refine ⟨polarRegion_measurableSet hS_meas hS_sub, ?_⟩
  rw [volume_polarRegion hS_meas hS_sub, ← lintegral_indicator hS_meas, Measure.volume_eq_prod]
  rw [lintegral_prod (f := S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1))
    ((ENNReal.measurable_ofReal.comp measurable_fst).indicator hS_meas).aemeasurable]
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun ρ => ?_
  by_cases hρ : ρ ∈ Icc a b
  · rw [Set.indicator_of_mem hρ]
    have hρ_nn : 0 ≤ ρ := le_trans ha.le hρ.1
    cases hclosed
    · have hsec : (fun φ : ℝ => S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (ρ, φ)) =
          (Ico (f ρ) (g ρ)).indicator (fun _ => ENNReal.ofReal ρ) := by
        ext φ
        by_cases hφ : φ ∈ Ico (f ρ) (g ρ)
        · have hm : (ρ, φ) ∈ S := ⟨hρ, hφ.1, hφ.2⟩
          simp [hφ, hm]
        · have hm : (ρ, φ) ∉ S := fun ⟨_, h1, h2⟩ => hφ ⟨h1, h2⟩
          simp [hφ, hm]
      rw [hsec, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico,
        ENNReal.ofReal_mul hρ_nn]
    · have hsec : (fun φ : ℝ => S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (ρ, φ)) =
          (Ioc (f ρ) (g ρ)).indicator (fun _ => ENNReal.ofReal ρ) := by
        ext φ
        by_cases hφ : φ ∈ Ioc (f ρ) (g ρ)
        · have hm : (ρ, φ) ∈ S := ⟨hρ, hφ.1, hφ.2⟩
          simp [hφ, hm]
        · have hm : (ρ, φ) ∉ S := fun ⟨_, h1, h2⟩ => hφ ⟨h1, h2⟩
          simp [hφ, hm]
      rw [hsec, lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc,
        ENNReal.ofReal_mul hρ_nn]
  · rw [Set.indicator_of_notMem hρ]
    have hzero : (fun φ : ℝ => S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (ρ, φ)) = fun _ => 0 := by
      ext φ
      have hm : (ρ, φ) ∉ S := fun ⟨h1, _⟩ => hρ h1
      simp [hm]
    rw [hzero, lintegral_zero]

private lemma volume_polarOpenBand {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (_hfg : ∀ ρ ∈ Icc a b, f ρ ≤ g ρ)
    (hsub : ∀ ρ ∈ Icc a b, -Real.pi < f ρ ∧ g ρ < Real.pi) :
    let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ f p.1 < p.2 ∧ p.2 < g p.1}
    MeasurableSet (polarRegion S) ∧
    volume (polarRegion S) = ∫⁻ ρ in Icc a b, ENNReal.ofReal (ρ * (g ρ - f ρ)) := by
  intro S
  have hS_meas : MeasurableSet S := by
    have : S = (Prod.fst ⁻¹' Icc a b) ∩ {p : ℝ × ℝ | f p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 < g p.1} := by
      ext p; simp [S, and_assoc]
    rw [this]
    exact ((measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_lt (hf.comp measurable_fst) measurable_snd)).inter
      (measurableSet_lt measurable_snd (hg.comp measurable_fst))
  have hS_sub : S ⊆ polarCoord.target := by
    rintro ⟨ρ, φ⟩ ⟨hρ, h1, h2⟩
    rw [polarCoord_target]
    refine ⟨lt_of_lt_of_le ha hρ.1, ?_⟩
    have hb := hsub ρ hρ
    constructor <;> linarith
  refine ⟨polarRegion_measurableSet hS_meas hS_sub, ?_⟩
  rw [volume_polarRegion hS_meas hS_sub, ← lintegral_indicator hS_meas, Measure.volume_eq_prod]
  rw [lintegral_prod (f := S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1))
    ((ENNReal.measurable_ofReal.comp measurable_fst).indicator hS_meas).aemeasurable]
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun ρ => ?_
  by_cases hρ : ρ ∈ Icc a b
  · rw [Set.indicator_of_mem hρ]
    have hρ_nn : 0 ≤ ρ := le_trans ha.le hρ.1
    have hsec : (fun φ : ℝ => S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (ρ, φ)) =
        (Ioo (f ρ) (g ρ)).indicator (fun _ => ENNReal.ofReal ρ) := by
      ext φ
      by_cases hφ : φ ∈ Ioo (f ρ) (g ρ)
      · have hm : (ρ, φ) ∈ S := ⟨hρ, hφ.1, hφ.2⟩
        simp [hφ, hm]
      · have hm : (ρ, φ) ∉ S := fun ⟨_, h1, h2⟩ => hφ ⟨h1, h2⟩
        simp [hφ, hm]
    rw [hsec, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo,
      ENNReal.ofReal_mul hρ_nn]
  · rw [Set.indicator_of_notMem hρ]
    have hzero : (fun φ : ℝ => S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (ρ, φ)) = fun _ => 0 := by
      ext φ
      have hm : (ρ, φ) ∉ S := fun ⟨h1, _⟩ => hρ h1
      simp [hm]
    rw [hzero, lintegral_zero]

/-! #### The `2N + 1` disjoint polar shadow regions -/

private noncomputable def gridPt (N : ℕ) (k : ℕ) : ℝ :=
  -1 + 2 * (k : ℝ) / (N : ℝ)

private noncomputable def fullRegion (r s θ ε : ℝ) : Set Plane :=
  let α := Real.arcsin (r / s)
  polarRegion {p : ℝ × ℝ | p.1 ∈ Icc (ε * s) ((1 - ε) * s) ∧
    θ + α - Real.arcsin (r / p.1) < p.2 ∧ p.2 < θ - α + Real.arcsin (r / p.1)}

private noncomputable def leftRegion (r s θ ε : ℝ) (N : ℕ) (k : ℕ) : Set Plane :=
  let α := Real.arcsin (r / s)
  polarRegion {p : ℝ × ℝ | p.1 ∈ Icc (ε * s) ((1 - ε) * s) ∧
    θ + gridPt N k * α - Real.arcsin (r / p.1) < p.2 ∧
    p.2 ≤ θ + gridPt N (k + 1) * α - Real.arcsin (r / p.1)}

private noncomputable def rightRegion (r s θ ε : ℝ) (N : ℕ) (k : ℕ) : Set Plane :=
  let α := Real.arcsin (r / s)
  polarRegion {p : ℝ × ℝ | p.1 ∈ Icc (ε * s) ((1 - ε) * s) ∧
    θ + gridPt N k * α + Real.arcsin (r / p.1) ≤ p.2 ∧
    p.2 < θ + gridPt N (k + 1) * α + Real.arcsin (r / p.1)}

private lemma gridPt_bounds {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ N) :
    gridPt N k ∈ Icc (-1 : ℝ) 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
  unfold gridPt
  constructor
  · have : 0 ≤ 2 * (k : ℝ) / (N : ℝ) := by positivity
    linarith
  · have : 2 * (k : ℝ) / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hN']; linarith
    linarith

private lemma gridPt_diff {N : ℕ} (hN : 0 < N) (k : ℕ) :
    gridPt N (k + 1) - gridPt N k = 2 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold gridPt
  push_cast
  field_simp [hN'.ne']
  ring

private lemma polarRegion_quadrant_bound {r s θ ε : ℝ} (h : SmallParams r s θ ε)
    {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, p.1 ∈ Icc (ε * s) ((1 - ε) * s) ∧ p.2 ∈ Ioo 0 (Real.pi / 2)) :
    ∀ c ∈ polarRegion S,
      0 ≤ c 0 ∧ c 0 < (Nat.ceil s + 1 : ℕ) ∧ 0 ≤ c 1 ∧ c 1 < (Nat.ceil s + 1 : ℕ) := by
  rintro c ⟨q, ⟨p, hpS, rfl⟩, rfl⟩
  obtain ⟨⟨hρ1, hρ2⟩, ⟨hφ0, hφ1⟩⟩ := hS p hpS
  have hρ_pos : 0 < p.1 := lt_of_lt_of_le (mul_pos h.hε0 h.hs) hρ1
  have hcos : 0 ≤ Real.cos p.2 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩).le
  have hsin : 0 ≤ Real.sin p.2 := (Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])).le
  have hρ_lt : p.1 < (Nat.ceil s + 1 : ℕ) := by
    push_cast
    have : s ≤ Nat.ceil s := Nat.le_ceil s
    nlinarith [h.hε0, h.hs]
  simp only [polarCoord_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨mul_nonneg hρ_pos.le hcos, ?_, mul_nonneg hρ_pos.le hsin, ?_⟩
  · calc p.1 * Real.cos p.2 ≤ p.1 * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) hρ_pos.le
      _ < _ := by linarith
  · calc p.1 * Real.sin p.2 ≤ p.1 * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) hρ_pos.le
      _ < _ := by linarith

private lemma leftRegion_meas_and_vol {r s θ ε : ℝ} (h : SmallParams r s θ ε)
    {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < N) :
    MeasurableSet (leftRegion r s θ ε N k) ∧
    volume.real (leftRegion r s θ ε N k) =
      (1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / s) * s ^ 2 ∧
    ∀ c ∈ leftRegion r s θ ε N k,
      0 ≤ c 0 ∧ c 0 < (Nat.ceil s + 1 : ℕ) ∧ 0 ≤ c 1 ∧ c 1 < (Nat.ceil s + 1 : ℕ) := by
  set α := Real.arcsin (r / s)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hεs : 0 < ε * s := mul_pos h.hε0 h.hs
  have hab : ε * s ≤ (1 - ε) * s := by nlinarith [h.hε4, h.hs]
  have hf : Measurable (fun ρ : ℝ => θ + gridPt N k * α - Real.arcsin (r / ρ)) := by fun_prop
  have hg : Measurable (fun ρ : ℝ => θ + gridPt N (k + 1) * α - Real.arcsin (r / ρ)) := by fun_prop
  have hfg : ∀ ρ ∈ Icc (ε * s) ((1 - ε) * s),
      θ + gridPt N k * α - Real.arcsin (r / ρ) ≤ θ + gridPt N (k + 1) * α - Real.arcsin (r / ρ) := by
    intro ρ _
    have hdiff := gridPt_diff hN k
    have : 0 ≤ (gridPt N (k + 1) - gridPt N k) * α := by
      rw [hdiff]; positivity [h.arcsin_pos]
    linarith
  have hsub_ang : ∀ ρ ∈ Icc (ε * s) ((1 - ε) * s),
      0 < θ + gridPt N k * α - Real.arcsin (r / ρ) ∧
      θ + gridPt N (k + 1) * α - Real.arcsin (r / ρ) < Real.pi / 2 := by
    intro ρ hρ
    have hρ_le : r / ρ ≤ r / (ε * s) := div_le_div_of_nonneg_left h.hr.le hεs hρ.1
    have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) := Real.arcsin_le_arcsin hρ_le
    have harc_pos : 0 < Real.arcsin (r / ρ) := Real.arcsin_pos.mpr (div_pos h.hr (lt_of_lt_of_le hεs hρ.1))
    have hg1 := gridPt_bounds hN (le_of_lt hk)
    have hg2 := gridPt_bounds hN (Nat.succ_le_of_lt hk)
    have hα_le : α ≤ Real.arcsin (r / (ε * s)) := h.arcsin_lt.le
    constructor
    · have : -α ≤ gridPt N k * α := by nlinarith [hg1.1, h.arcsin_pos]
      linarith [h.h_ang, min_le_left θ (Real.pi / 2 - θ)]
    · have : gridPt N (k + 1) * α ≤ α := by nlinarith [hg2.2, h.arcsin_pos]
      linarith [h.h_ang, min_le_right θ (Real.pi / 2 - θ)]
  have hband := volume_polarBand hεs hab hf hg hfg
    (fun ρ hρ => ⟨by linarith [(hsub_ang ρ hρ).1, Real.pi_pos],
      by linarith [(hsub_ang ρ hρ).2, Real.pi_pos]⟩) true
  simp only [↓reduceIte] at hband
  have hquad : ∀ c ∈ leftRegion r s θ ε N k,
      0 ≤ c 0 ∧ c 0 < (Nat.ceil s + 1 : ℕ) ∧ 0 ≤ c 1 ∧ c 1 < (Nat.ceil s + 1 : ℕ) := by
    apply polarRegion_quadrant_bound h
    rintro ⟨ρ, φ⟩ ⟨hρ, h1, h2⟩
    exact ⟨hρ, lt_trans (hsub_ang ρ hρ).1 h1, lt_of_le_of_lt h2 (hsub_ang ρ hρ).2⟩
  refine ⟨hband.1, ?_, hquad⟩
  unfold leftRegion
  rw [Measure.real, hband.2]
  have hsub_const : ∀ ρ : ℝ,
      ρ * ((θ + gridPt N (k + 1) * α - Real.arcsin (r / ρ)) -
        (θ + gridPt N k * α - Real.arcsin (r / ρ))) = (2 / (N : ℝ) * α) * ρ := by
    intro ρ
    have hdiff := gridPt_diff hN k
    calc ρ * ((θ + gridPt N (k + 1) * α - Real.arcsin (r / ρ)) -
            (θ + gridPt N k * α - Real.arcsin (r / ρ)))
        = ρ * ((gridPt N (k + 1) - gridPt N k) * α) := by ring
      _ = (2 / (N : ℝ) * α) * ρ := by rw [hdiff]; ring
  simp_rw [hsub_const]
  have hcoeff_nn : 0 ≤ 2 / (N : ℝ) * α := by positivity [h.arcsin_pos]
  have hlin :
      ∫⁻ ρ in Icc (ε * s) ((1 - ε) * s), ENNReal.ofReal ((2 / (N : ℝ) * α) * ρ) =
        ENNReal.ofReal (∫ ρ in (ε * s)..((1 - ε) * s), (2 / (N : ℝ) * α) * ρ) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact (continuous_const.mul continuous_id).integrableOn_Icc
    · exact (ae_restrict_mem measurableSet_Icc).mono fun ρ hρ =>
        mul_nonneg hcoeff_nn (le_trans hεs.le hρ.1)
  rw [hlin, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab fun ρ hρ =>
    mul_nonneg hcoeff_nn (le_trans hεs.le hρ.1))]
  rw [intervalIntegral.integral_const_mul, integral_id]
  field_simp [hN'.ne']
  ring

private lemma rightRegion_meas_and_vol {r s θ ε : ℝ} (h : SmallParams r s θ ε)
    {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < N) :
    MeasurableSet (rightRegion r s θ ε N k) ∧
    volume.real (rightRegion r s θ ε N k) =
      (1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / s) * s ^ 2 ∧
    ∀ c ∈ rightRegion r s θ ε N k,
      0 ≤ c 0 ∧ c 0 < (Nat.ceil s + 1 : ℕ) ∧ 0 ≤ c 1 ∧ c 1 < (Nat.ceil s + 1 : ℕ) := by
  set α := Real.arcsin (r / s)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hεs : 0 < ε * s := mul_pos h.hε0 h.hs
  have hab : ε * s ≤ (1 - ε) * s := by nlinarith [h.hε4, h.hs]
  have hf : Measurable (fun ρ : ℝ => θ + gridPt N k * α + Real.arcsin (r / ρ)) := by fun_prop
  have hg : Measurable (fun ρ : ℝ => θ + gridPt N (k + 1) * α + Real.arcsin (r / ρ)) := by fun_prop
  have hfg : ∀ ρ ∈ Icc (ε * s) ((1 - ε) * s),
      θ + gridPt N k * α + Real.arcsin (r / ρ) ≤ θ + gridPt N (k + 1) * α + Real.arcsin (r / ρ) := by
    intro ρ _
    have hdiff := gridPt_diff hN k
    have : 0 ≤ (gridPt N (k + 1) - gridPt N k) * α := by
      rw [hdiff]; positivity [h.arcsin_pos]
    linarith
  have hsub_ang : ∀ ρ ∈ Icc (ε * s) ((1 - ε) * s),
      0 < θ + gridPt N k * α + Real.arcsin (r / ρ) ∧
      θ + gridPt N (k + 1) * α + Real.arcsin (r / ρ) < Real.pi / 2 := by
    intro ρ hρ
    have hρ_le : r / ρ ≤ r / (ε * s) := div_le_div_of_nonneg_left h.hr.le hεs hρ.1
    have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) := Real.arcsin_le_arcsin hρ_le
    have harc_pos : 0 < Real.arcsin (r / ρ) := Real.arcsin_pos.mpr (div_pos h.hr (lt_of_lt_of_le hεs hρ.1))
    have hg1 := gridPt_bounds hN (le_of_lt hk)
    have hg2 := gridPt_bounds hN (Nat.succ_le_of_lt hk)
    have hα_le : α ≤ Real.arcsin (r / (ε * s)) := h.arcsin_lt.le
    constructor
    · have : -α ≤ gridPt N k * α := by nlinarith [hg1.1, h.arcsin_pos]
      linarith [h.h_ang, min_le_left θ (Real.pi / 2 - θ)]
    · have : gridPt N (k + 1) * α ≤ α := by nlinarith [hg2.2, h.arcsin_pos]
      linarith [h.h_ang, min_le_right θ (Real.pi / 2 - θ)]
  have hband := volume_polarBand hεs hab hf hg hfg
    (fun ρ hρ => ⟨by linarith [(hsub_ang ρ hρ).1, Real.pi_pos],
      by linarith [(hsub_ang ρ hρ).2, Real.pi_pos]⟩) false
  simp only [Bool.false_eq_true, ↓reduceIte] at hband
  have hquad : ∀ c ∈ rightRegion r s θ ε N k,
      0 ≤ c 0 ∧ c 0 < (Nat.ceil s + 1 : ℕ) ∧ 0 ≤ c 1 ∧ c 1 < (Nat.ceil s + 1 : ℕ) := by
    apply polarRegion_quadrant_bound h
    rintro ⟨ρ, φ⟩ ⟨hρ, h1, h2⟩
    exact ⟨hρ, lt_of_lt_of_le (hsub_ang ρ hρ).1 h1, lt_trans h2 (hsub_ang ρ hρ).2⟩
  refine ⟨hband.1, ?_, hquad⟩
  unfold rightRegion
  rw [Measure.real, hband.2]
  have hsub_const : ∀ ρ : ℝ,
      ρ * ((θ + gridPt N (k + 1) * α + Real.arcsin (r / ρ)) -
        (θ + gridPt N k * α + Real.arcsin (r / ρ))) = (2 / (N : ℝ) * α) * ρ := by
    intro ρ
    have hdiff := gridPt_diff hN k
    calc ρ * ((θ + gridPt N (k + 1) * α + Real.arcsin (r / ρ)) -
            (θ + gridPt N k * α + Real.arcsin (r / ρ)))
        = ρ * ((gridPt N (k + 1) - gridPt N k) * α) := by ring
      _ = (2 / (N : ℝ) * α) * ρ := by rw [hdiff]; ring
  simp_rw [hsub_const]
  have hcoeff_nn : 0 ≤ 2 / (N : ℝ) * α := by positivity [h.arcsin_pos]
  have hlin :
      ∫⁻ ρ in Icc (ε * s) ((1 - ε) * s), ENNReal.ofReal ((2 / (N : ℝ) * α) * ρ) =
        ENNReal.ofReal (∫ ρ in (ε * s)..((1 - ε) * s), (2 / (N : ℝ) * α) * ρ) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact (continuous_const.mul continuous_id).integrableOn_Icc
    · exact (ae_restrict_mem measurableSet_Icc).mono fun ρ hρ =>
        mul_nonneg hcoeff_nn (le_trans hεs.le hρ.1)
  rw [hlin, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab fun ρ hρ =>
    mul_nonneg hcoeff_nn (le_trans hεs.le hρ.1))]
  rw [intervalIntegral.integral_const_mul, integral_id]
  field_simp [hN'.ne']
  ring

private lemma fullRegion_meas_and_vol {r s θ ε : ℝ} (h : SmallParams r s θ ε) :
    MeasurableSet (fullRegion r s θ ε) ∧
    (2 * (1 - 2 * ε) * r * s - (1 - 2 * ε) * Real.arcsin (r / s) * s ^ 2 ≤
      volume.real (fullRegion r s θ ε)) ∧
    (volume.real (fullRegion r s θ ε) ≤
      2 * (1 - 2 * ε) * r * s / Real.sqrt (1 - (r / (ε * s)) ^ 2) -
        (1 - 2 * ε) * Real.arcsin (r / s) * s ^ 2) ∧
    ∀ c ∈ fullRegion r s θ ε,
      0 ≤ c 0 ∧ c 0 < (Nat.ceil s + 1 : ℕ) ∧ 0 ≤ c 1 ∧ c 1 < (Nat.ceil s + 1 : ℕ) := by
  set α := Real.arcsin (r / s)
  have hεs : 0 < ε * s := mul_pos h.hε0 h.hs
  have hab : ε * s ≤ (1 - ε) * s := by nlinarith [h.hε4, h.hs]
  have hf : Measurable (fun ρ : ℝ => θ + α - Real.arcsin (r / ρ)) := by fun_prop
  have hg : Measurable (fun ρ : ℝ => θ - α + Real.arcsin (r / ρ)) := by fun_prop
  have hfg : ∀ ρ ∈ Icc (ε * s) ((1 - ε) * s),
      θ + α - Real.arcsin (r / ρ) ≤ θ - α + Real.arcsin (r / ρ) := by
    intro ρ hρ
    have hρ_lt : ρ < s := by nlinarith [hρ.2, h.hε0, h.hs]
    have hdiv : r / s < r / ρ := div_lt_div_of_pos_left h.hr (lt_of_lt_of_le hεs hρ.1) hρ_lt
    have hrρ_le : r / ρ ≤ 1 := by
      have := div_le_div_of_nonneg_left h.hr.le hεs hρ.1
      linarith [h.r_div_εs_lt_half]
    have harc : α < Real.arcsin (r / ρ) :=
      Real.arcsin_lt_arcsin (by linarith [div_pos h.hr h.hs]) hdiv hrρ_le
    linarith
  have hsub_ang : ∀ ρ ∈ Icc (ε * s) ((1 - ε) * s),
      0 < θ + α - Real.arcsin (r / ρ) ∧ θ - α + Real.arcsin (r / ρ) < Real.pi / 2 := by
    intro ρ hρ
    have hρ_le : r / ρ ≤ r / (ε * s) := div_le_div_of_nonneg_left h.hr.le hεs hρ.1
    have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) := Real.arcsin_le_arcsin hρ_le
    have hα0 : 0 < α := h.arcsin_pos
    have hα_lt : α < Real.arcsin (r / (ε * s)) := h.arcsin_lt
    constructor
    · linarith [h.h_ang, min_le_left θ (Real.pi / 2 - θ)]
    · linarith [h.h_ang, min_le_right θ (Real.pi / 2 - θ)]
  have hband := volume_polarOpenBand hεs hab hf hg hfg
    (fun ρ hρ => ⟨by linarith [(hsub_ang ρ hρ).1, Real.pi_pos],
      by linarith [(hsub_ang ρ hρ).2, Real.pi_pos]⟩)
  have hquad : ∀ c ∈ fullRegion r s θ ε,
      0 ≤ c 0 ∧ c 0 < (Nat.ceil s + 1 : ℕ) ∧ 0 ≤ c 1 ∧ c 1 < (Nat.ceil s + 1 : ℕ) := by
    apply polarRegion_quadrant_bound h
    rintro ⟨ρ, φ⟩ ⟨hρ, h1, h2⟩
    exact ⟨hρ, lt_trans (hsub_ang ρ hρ).1 h1, lt_trans h2 (hsub_ang ρ hρ).2⟩
  -- Convert lintegral of fullRegion to an intervalIntegral in ℝ
  let g_full : ℝ → ℝ := fun ρ => ρ * ((θ - α + Real.arcsin (r / ρ)) - (θ + α - Real.arcsin (r / ρ)))
  have hg_cont : ContinuousOn g_full (Icc (ε * s) ((1 - ε) * s)) := by
    have hdiv : ContinuousOn (fun ρ : ℝ => r / ρ) (Icc (ε * s) ((1 - ε) * s)) :=
      continuousOn_const.div continuousOn_id (fun ρ hρ => (lt_of_lt_of_le hεs hρ.1).ne')
    have harc : ContinuousOn (fun ρ : ℝ => Real.arcsin (r / ρ)) (Icc (ε * s) ((1 - ε) * s)) :=
      Real.continuous_arcsin.comp_continuousOn hdiv
    exact continuousOn_id.mul (((continuousOn_const.add harc).sub (continuousOn_const.sub harc)))
  have hg_nn : ∀ ρ ∈ Icc (ε * s) ((1 - ε) * s), 0 ≤ g_full ρ := by
    intro ρ hρ
    exact mul_nonneg (le_trans hεs.le hρ.1) (sub_nonneg.mpr (hfg ρ hρ))
  have hvol_eq : volume.real (fullRegion r s θ ε) = ∫ ρ in (ε * s)..((1 - ε) * s), g_full ρ := by
    unfold fullRegion
    rw [Measure.real, hband.2]
    have hlin :
        ∫⁻ ρ in Icc (ε * s) ((1 - ε) * s), ENNReal.ofReal (g_full ρ) =
          ENNReal.ofReal (∫ ρ in (ε * s)..((1 - ε) * s), g_full ρ) := by
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc
          ((ae_restrict_mem measurableSet_Icc).mono hg_nn)]
    rw [hlin, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab hg_nn)]
  have hint_lin : ∀ c0 : ℝ,
      ∫ ρ in (ε * s)..((1 - ε) * s), (c0 - 2 * α * ρ) =
        c0 * (1 - 2 * ε) * s - (1 - 2 * ε) * α * s ^ 2 := by
    intro c0
    have hint1 : IntervalIntegrable (fun _ : ℝ => c0) volume (ε * s) ((1 - ε) * s) :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun ρ : ℝ => 2 * α * ρ) volume (ε * s) ((1 - ε) * s) :=
      (by fun_prop : Continuous (fun ρ : ℝ => 2 * α * ρ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  refine ⟨hband.1, ?_, ?_, hquad⟩
  · rw [hvol_eq]
    have hlow_eq : ∫ ρ in (ε * s)..((1 - ε) * s), (2 * r - 2 * α * ρ) =
        2 * (1 - 2 * ε) * r * s - (1 - 2 * ε) * α * s ^ 2 := by
      rw [hint_lin (2 * r)]; ring
    rw [← hlow_eq]
    refine intervalIntegral.integral_mono_on hab
      ((by fun_prop : Continuous (fun ρ : ℝ => 2 * r - 2 * α * ρ)).intervalIntegrable _ _)
      (hg_cont.intervalIntegrable_of_Icc hab) ?_
    intro ρ hρ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hεs hρ.1
    have hrρ_le : r / ρ ≤ 1 := by
      have := div_le_div_of_nonneg_left h.hr.le hεs hρ.1
      linarith [h.r_div_εs_lt_half]
    have harc : r / ρ ≤ Real.arcsin (r / ρ) :=
      le_arcsin_of_nonneg (div_nonneg h.hr.le hρ_pos.le) hrρ_le
    have hmul : r ≤ ρ * Real.arcsin (r / ρ) := by
      have := mul_le_mul_of_nonneg_left harc hρ_pos.le
      rwa [mul_div_cancel₀ _ hρ_pos.ne'] at this
    have hg_eq : g_full ρ = 2 * (ρ * Real.arcsin (r / ρ)) - 2 * α * ρ := by
      dsimp [g_full]; ring
    linarith
  · rw [hvol_eq]
    set C := Real.sqrt (1 - (r / (ε * s)) ^ 2)
    have hC_pos : 0 < C := by
      apply Real.sqrt_pos.mpr
      have h1 := h.r_div_εs_lt_half
      have h0 : 0 ≤ r / (ε * s) := div_nonneg h.hr.le hεs.le
      nlinarith
    have hhi_eq : ∫ ρ in (ε * s)..((1 - ε) * s), (2 * r / C - 2 * α * ρ) =
        2 * (1 - 2 * ε) * r * s / C - (1 - 2 * ε) * α * s ^ 2 := by
      rw [hint_lin (2 * r / C)]; field_simp [hC_pos.ne']
    rw [← hhi_eq]
    refine intervalIntegral.integral_mono_on hab
      (hg_cont.intervalIntegrable_of_Icc hab)
      ((by fun_prop : Continuous (fun ρ : ℝ => 2 * r / C - 2 * α * ρ)).intervalIntegrable _ _) ?_
    intro ρ hρ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hεs hρ.1
    have hrρ_le : r / ρ ≤ r / (ε * s) := div_le_div_of_nonneg_left h.hr.le hεs hρ.1
    have hrρ_lt : r / ρ < 1 := by linarith [h.r_div_εs_lt_half]
    have harc : Real.arcsin (r / ρ) ≤ (r / ρ) / Real.sqrt (1 - (r / ρ) ^ 2) :=
      arcsin_le_div_sqrt (div_nonneg h.hr.le hρ_pos.le) hrρ_lt
    have hsq_le : C ≤ Real.sqrt (1 - (r / ρ) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hpow : (r / ρ) ^ 2 ≤ (r / (ε * s)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg h.hr.le hρ_pos.le) hrρ_le 2
      linarith
    have harc_C : Real.arcsin (r / ρ) ≤ (r / ρ) / C :=
      harc.trans (div_le_div_of_nonneg_left (div_nonneg h.hr.le hρ_pos.le) hC_pos hsq_le)
    have hmul : ρ * Real.arcsin (r / ρ) ≤ r / C := by
      have := mul_le_mul_of_nonneg_left harc_C hρ_pos.le
      calc ρ * Real.arcsin (r / ρ) ≤ ρ * ((r / ρ) / C) := this
        _ = (ρ * (r / ρ)) / C := by ring
        _ = r / C := by rw [mul_div_cancel₀ _ hρ_pos.ne']
    have hg_eq : g_full ρ = 2 * (ρ * Real.arcsin (r / ρ)) - 2 * α * ρ := by
      dsimp [g_full]; ring
    have h2div : 2 * (r / C) = 2 * r / C := by ring
    linarith

/-! #### Polar disjointness and quadrant polar decomposition -/

private lemma polarRegion_disjoint {S₁ S₂ : Set (ℝ × ℝ)}
    (h1 : S₁ ⊆ polarCoord.target) (h2 : S₂ ⊆ polarCoord.target)
    (hdisj : Disjoint S₁ S₂) :
    Disjoint (polarRegion S₁) (polarRegion S₂) := by
  rw [Set.disjoint_left]
  rintro c ⟨q₁, ⟨p₁, hp₁, rfl⟩, rfl⟩ ⟨q₂, ⟨p₂, hp₂, rfl⟩, hEq⟩
  have hq : polarCoord.symm p₁ = polarCoord.symm p₂ := by
    have h0 := congrArg (fun v : Plane => v 0) hEq
    have h1' := congrArg (fun v : Plane => v 1) hEq
    exact Prod.ext h0.symm h1'.symm
  have hp : p₁ = p₂ := polarCoord.symm.injOn (h1 hp₁) (h2 hp₂) hq
  exact Set.disjoint_left.mp hdisj hp₁ (hp ▸ hp₂)

private lemma exists_polar_of_quadrant {c : Plane} (h0 : 0 ≤ c 0) (h1 : 0 ≤ c 1) (hne : 0 < ‖c‖) :
    ∃ φ ∈ Icc (0 : ℝ) (Real.pi / 2), c = !₂[‖c‖ * Real.cos φ, ‖c‖ * Real.sin φ] := by
  let φ := Real.arcsin (c 1 / ‖c‖)
  have hle1 : c 1 / ‖c‖ ≤ 1 := by
    rw [div_le_one hne]
    have hsq := plane_norm_sq c
    nlinarith [sq_nonneg (c 0)]
  have hnn : 0 ≤ c 1 / ‖c‖ := div_nonneg h1 hne.le
  have hφ0 : 0 ≤ φ := Real.arcsin_nonneg.mpr hnn
  have hφ1 : φ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin : Real.sin φ = c 1 / ‖c‖ := Real.sin_arcsin (by linarith) hle1
  have hcos : Real.cos φ = c 0 / ‖c‖ := by
    have hcos_nn : 0 ≤ Real.cos φ := Real.cos_arcsin_nonneg _
    have hsq : Real.cos φ ^ 2 = (c 0 / ‖c‖) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq φ
      rw [hsin, div_pow] at hsc
      rw [div_pow]
      field_simp [hne.ne'] at hsc ⊢
      linarith [plane_norm_sq c]
    nlinarith [div_nonneg h0 hne.le]
  refine ⟨φ, ⟨hφ0, hφ1⟩, ?_⟩
  ext j
  fin_cases j
  · simp only [hcos]
    exact (mul_div_cancel₀ _ hne.ne').symm
  · simp only [hsin]
    exact (mul_div_cancel₀ _ hne.ne').symm

private lemma polar_mem_polarRegion {S : Set (ℝ × ℝ)} {ρ φ : ℝ} (h : (ρ, φ) ∈ S) :
    (!₂[ρ * Real.cos φ, ρ * Real.sin φ] : Plane) ∈ polarRegion S :=
  ⟨polarCoord.symm (ρ, φ), ⟨(ρ, φ), h, rfl⟩, rfl⟩

/-! #### End-cap error region via rotated rectangles -/

private noncomputable def rotPlane (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun c := !₂[c 0 * Real.cos θ + c 1 * Real.sin θ, -c 0 * Real.sin θ + c 1 * Real.cos θ]
  invFun c := !₂[c 0 * Real.cos θ - c 1 * Real.sin θ, c 0 * Real.sin θ + c 1 * Real.cos θ]
  map_add' x y := by ext j; fin_cases j <;> simp <;> ring
  map_smul' a x := by ext j; fin_cases j <;> simp <;> ring
  left_inv c := by
    ext j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · linear_combination c 0 * Real.sin_sq_add_cos_sq θ
    · linear_combination c 1 * Real.sin_sq_add_cos_sq θ
  right_inv c := by
    ext j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · linear_combination c 0 * Real.sin_sq_add_cos_sq θ
    · linear_combination c 1 * Real.sin_sq_add_cos_sq θ
  norm_map' c := by
    have hsq : ‖(!₂[c 0 * Real.cos θ + c 1 * Real.sin θ,
        -c 0 * Real.sin θ + c 1 * Real.cos θ] : Plane)‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [plane_norm_sq, plane_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (c 0 ^ 2 + c 1 ^ 2) * Real.sin_sq_add_cos_sq θ
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def rotRect (θ a b w : ℝ) : Set Plane :=
  (rotPlane θ) ⁻¹' {q : Plane | a ≤ q 0 ∧ q 0 ≤ b ∧ -w ≤ q 1 ∧ q 1 ≤ w}

private lemma rotRect_meas_and_vol (θ a b w : ℝ) (hab : a ≤ b) (hw : 0 ≤ w) :
    MeasurableSet (rotRect θ a b w) ∧
    volume.real (rotRect θ a b w) = (b - a) * (2 * w) := by
  let B0 : Set Plane := (fun q : Plane => (q 0, q 1)) ⁻¹' (Icc a b ×ˢ Icc (-w) w)
  have hB0_eq : {q : Plane | a ≤ q 0 ∧ q 0 ≤ b ∧ -w ≤ q 1 ∧ q 1 ≤ w} = B0 := by
    ext q; simp only [B0, mem_preimage, mem_prod, mem_Icc, mem_ofPred_eq]; tauto
  have hB0_meas : MeasurableSet B0 :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage planeToProd_measurePreserving.measurable
  have hmp : MeasurePreserving (rotPlane θ) volume volume :=
    (rotPlane θ).measurePreserving
  refine ⟨?_, ?_⟩
  · unfold rotRect; rw [hB0_eq]
    exact hB0_meas.preimage hmp.measurable
  · unfold rotRect; rw [hB0_eq, Measure.real, hmp.measure_preimage hB0_meas.nullMeasurableSet,
      planeToProd_measurePreserving.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (by nlinarith)]
    ring

private def quadBox (M : ℕ) : Set Plane :=
  {c : Plane | 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ)}

private lemma quadBox_measurableSet (M : ℕ) : MeasurableSet (quadBox M) := by
  have : quadBox M = (fun p : Plane => (p 0, p 1)) ⁻¹' (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M) := by
    ext p; simp [quadBox, mem_Ico, and_assoc]
  rw [this]
  exact (measurableSet_Ico.prod measurableSet_Ico).preimage planeToProd_measurePreserving.measurable

private noncomputable def errRegion (r s θ ε : ℝ) : Set Plane :=
  (rotRect θ (-2 * r) (ε * s + 2 * r) (2 * r) ∪
    rotRect θ ((1 - ε) * s - 2 * r) (s + 2 * r) (2 * r)) ∩
    quadBox (Nat.ceil (s + 4 * r) + 1)

private lemma errRegion_props {r s θ ε : ℝ} (h : SmallParams r s θ ε) :
    MeasurableSet (errRegion r s θ ε) ∧
    volume.real (errRegion r s θ ε) ≤ 8 * ε * r * s + 32 * r ^ 2 ∧
    (∀ c ∈ errRegion r s θ ε,
      0 ≤ c 0 ∧ c 0 < (Nat.ceil (s + 4 * r) + 1 : ℕ) ∧
      0 ≤ c 1 ∧ c 1 < (Nat.ceil (s + 4 * r) + 1 : ℕ)) ∧
    (∀ c : Plane, 0 ≤ c 0 → 0 ≤ c 1 → (‖c‖ < ε * s ∨ (1 - ε) * s < ‖c‖) →
      (∃ u ∈ Icc (-1 : ℝ) 1, ∃ q ∈ segment ℝ (0 : Plane) (frontPt r s θ u), dist q c < r) →
      c ∈ errRegion r s θ ε) := by
  have hR1 := rotRect_meas_and_vol θ (-2 * r) (ε * s + 2 * r) (2 * r)
    (by nlinarith [h.hr, h.hε0, h.hs]) (by linarith [h.hr])
  have hR2 := rotRect_meas_and_vol θ ((1 - ε) * s - 2 * r) (s + 2 * r) (2 * r)
    (by nlinarith [h.hr, h.hε0, h.hs]) (by linarith [h.hr])
  refine ⟨(hR1.1.union hR2.1).inter (quadBox_measurableSet _), ?_, fun c hc => hc.2, ?_⟩
  · have hfin1 : volume (rotRect θ (-2 * r) (ε * s + 2 * r) (2 * r)) ≠ ⊤ := by
      have hmp := (rotPlane θ).measurePreserving
      let B0 : Set Plane := (fun q : Plane => (q 0, q 1)) ⁻¹' (Icc (-2 * r) (ε * s + 2 * r) ×ˢ Icc (-(2 * r)) (2 * r))
      have hEq : rotRect θ (-2 * r) (ε * s + 2 * r) (2 * r) = (rotPlane θ) ⁻¹' B0 := by
        ext c; simp only [rotRect, B0, mem_preimage, mem_prod, mem_Icc, mem_ofPred_eq]; tauto
      rw [hEq, hmp.measure_preimage ((measurableSet_Icc.prod measurableSet_Icc).preimage
        planeToProd_measurePreserving.measurable).nullMeasurableSet,
        planeToProd_measurePreserving.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hfin2 : volume (rotRect θ ((1 - ε) * s - 2 * r) (s + 2 * r) (2 * r)) ≠ ⊤ := by
      have hmp := (rotPlane θ).measurePreserving
      let B0 : Set Plane := (fun q : Plane => (q 0, q 1)) ⁻¹' (Icc ((1 - ε) * s - 2 * r) (s + 2 * r) ×ˢ Icc (-(2 * r)) (2 * r))
      have hEq : rotRect θ ((1 - ε) * s - 2 * r) (s + 2 * r) (2 * r) = (rotPlane θ) ⁻¹' B0 := by
        ext c; simp only [rotRect, B0, mem_preimage, mem_prod, mem_Icc, mem_ofPred_eq]; tauto
      rw [hEq, hmp.measure_preimage ((measurableSet_Icc.prod measurableSet_Icc).preimage
        planeToProd_measurePreserving.measurable).nullMeasurableSet,
        planeToProd_measurePreserving.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hfinU : volume (rotRect θ (-2 * r) (ε * s + 2 * r) (2 * r) ∪
        rotRect θ ((1 - ε) * s - 2 * r) (s + 2 * r) (2 * r)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) (measure_union_le _ _)
    calc volume.real (errRegion r s θ ε)
        ≤ volume.real (rotRect θ (-2 * r) (ε * s + 2 * r) (2 * r) ∪
            rotRect θ ((1 - ε) * s - 2 * r) (s + 2 * r) (2 * r)) :=
          measureReal_mono Set.inter_subset_left hfinU
      _ ≤ volume.real (rotRect θ (-2 * r) (ε * s + 2 * r) (2 * r)) +
            volume.real (rotRect θ ((1 - ε) * s - 2 * r) (s + 2 * r) (2 * r)) :=
          measureReal_union_le _ _
      _ = 8 * ε * r * s + 32 * r ^ 2 := by rw [hR1.2, hR2.2]; ring
  · rintro c hc0 hc1 hrad_out ⟨u, hu, q, hq, hdist⟩
    obtain ⟨τ, rfl⟩ := mem_segment_zero_iff.mp hq
    have hfb := frontRad_bounds h hu
    set α := Real.arcsin (r / s)
    set ρ₀ := frontRad r s u
    have hρ₀_nn : 0 ≤ ρ₀ := by
      have := h.h_ratio; have := h.hε4; have := h.hs; have := hfb.1; nlinarith
    have hrot_front : rotPlane θ (frontPt r s θ u) = !₂[ρ₀ * Real.cos (u * α), ρ₀ * Real.sin (u * α)] := by
      ext j
      fin_cases j
      · change ρ₀ * Real.cos (θ + u * α) * Real.cos θ + ρ₀ * Real.sin (θ + u * α) * Real.sin θ =
          ρ₀ * Real.cos (u * α)
        rw [Real.cos_add, Real.sin_add]
        linear_combination ρ₀ * Real.cos (u * α) * Real.sin_sq_add_cos_sq θ
      · change -(ρ₀ * Real.cos (θ + u * α)) * Real.sin θ + ρ₀ * Real.sin (θ + u * α) * Real.cos θ =
          ρ₀ * Real.sin (u * α)
        rw [Real.cos_add, Real.sin_add]
        linear_combination ρ₀ * Real.sin (u * α) * Real.sin_sq_add_cos_sq θ
    have hrot_q : rotPlane θ ((τ : ℝ) • frontPt r s θ u) =
        !₂[(τ : ℝ) * (ρ₀ * Real.cos (u * α)), (τ : ℝ) * (ρ₀ * Real.sin (u * α))] := by
      rw [map_smul, hrot_front]
      ext j; fin_cases j <;> simp
    have hdist_rot : dist (rotPlane θ ((τ : ℝ) • frontPt r s θ u)) (rotPlane θ c) < r := by
      rwa [(rotPlane θ).dist_map]
    have hcoord_diff :
        |(rotPlane θ c) 0 - (τ : ℝ) * (ρ₀ * Real.cos (u * α))| < r ∧
        |(rotPlane θ c) 1 - (τ : ℝ) * (ρ₀ * Real.sin (u * α))| < r := by
      have hsq := plane_dist_sq (rotPlane θ ((τ : ℝ) • frontPt r s θ u)) (rotPlane θ c)
      have hlt2 : dist (rotPlane θ ((τ : ℝ) • frontPt r s θ u)) (rotPlane θ c) ^ 2 < r ^ 2 :=
        pow_lt_pow_left₀ hdist_rot dist_nonneg (by norm_num)
      rw [hsq, hrot_q] at hlt2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hlt2
      constructor
      · have h1 : ((rotPlane θ c) 0 - (τ : ℝ) * (ρ₀ * Real.cos (u * α))) ^ 2 < r ^ 2 := by
          nlinarith [sq_nonneg ((τ : ℝ) * (ρ₀ * Real.sin (u * α)) - (rotPlane θ c) 1)]
        rw [← sq_abs] at h1
        nlinarith [abs_nonneg ((rotPlane θ c) 0 - (τ : ℝ) * (ρ₀ * Real.cos (u * α))), h.hr]
      · have h1 : ((rotPlane θ c) 1 - (τ : ℝ) * (ρ₀ * Real.sin (u * α))) ^ 2 < r ^ 2 := by
          nlinarith [sq_nonneg ((τ : ℝ) * (ρ₀ * Real.cos (u * α)) - (rotPlane θ c) 0)]
        rw [← sq_abs] at h1
        nlinarith [abs_nonneg ((rotPlane θ c) 1 - (τ : ℝ) * (ρ₀ * Real.sin (u * α))), h.hr]
    have hq0_bounds : 0 ≤ (τ : ℝ) * (ρ₀ * Real.cos (u * α)) ∧ (τ : ℝ) * (ρ₀ * Real.cos (u * α)) ≤ s := by
      have hα_pos : 0 < α := h.arcsin_pos
      have hα_lt : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith [h.r_div_s_lt_r_div_εs, h.r_div_εs_lt_half])
      have hcos_nn : 0 ≤ Real.cos (u * α) := by
        have habs_u : |u| ≤ 1 := abs_le.mpr hu
        have : |u * α| ≤ α := by
          rw [abs_mul, abs_of_pos hα_pos]
          nlinarith only [habs_u, hα_pos]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [(abs_le.mp this).1, hα_lt], by linarith only [(abs_le.mp this).2, hα_lt]⟩
      have hρle : ρ₀ ≤ s * Real.cos (u * α) := hfb.2.1
      have hρs : ρ₀ ≤ s := by
        have : s * Real.cos (u * α) ≤ s * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) h.hs.le
        linarith only [hρle, this]
      constructor
      · exact mul_nonneg τ.2.1 (mul_nonneg hρ₀_nn hcos_nn)
      · have h1 : ρ₀ * Real.cos (u * α) ≤ s := by
          calc ρ₀ * Real.cos (u * α) ≤ ρ₀ * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) hρ₀_nn
            _ ≤ s := by linarith only [hρs]
        nlinarith only [τ.2.1, τ.2.2, h1, mul_nonneg hρ₀_nn hcos_nn]
    have hq1_bound : |(τ : ℝ) * (ρ₀ * Real.sin (u * α))| ≤ r := by
      have hρle : ρ₀ ≤ s * Real.cos (u * α) := hfb.2.1
      have hρs : ρ₀ ≤ s := by
        have : s * Real.cos (u * α) ≤ s * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) h.hs.le
        linarith only [hρle, this]
      have hsin_sq : (ρ₀ * Real.sin (u * α)) ^ 2 ≤ r ^ 2 := by
        have h1 : ρ₀ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hρ₀_nn hρs 2
        calc (ρ₀ * Real.sin (u * α)) ^ 2 = ρ₀ ^ 2 * Real.sin (u * α) ^ 2 := mul_pow _ _ 2
          _ ≤ s ^ 2 * Real.sin (u * α) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ ≤ r ^ 2 := hfb.2.2
      have h1 : |ρ₀ * Real.sin (u * α)| ≤ r := by
        rw [← sq_abs] at hsin_sq
        nlinarith only [hsin_sq, abs_nonneg (ρ₀ * Real.sin (u * α)), h.hr]
      rw [abs_mul, abs_of_nonneg τ.2.1]
      nlinarith only [τ.2.1, τ.2.2, h1, abs_nonneg (ρ₀ * Real.sin (u * α))]
    have hc_rot0 : -r ≤ (rotPlane θ c) 0 ∧ (rotPlane θ c) 0 ≤ s + r := by
      have h1 := abs_lt.mp hcoord_diff.1
      constructor <;> linarith only [h1.1, h1.2, hq0_bounds.1, hq0_bounds.2]
    have hc_rot1 : |(rotPlane θ c) 1| ≤ 2 * r := by
      have h1 := abs_lt.mp hcoord_diff.2
      have h2 := abs_le.mp hq1_bound
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hnorm_c : ‖c‖ = ‖rotPlane θ c‖ := ((rotPlane θ).norm_map c).symm
    have hc_norm_le : ‖c‖ ≤ s + 3 * r := by
      rw [hnorm_c]
      have hsq := plane_norm_sq (rotPlane θ c)
      have h0abs : |(rotPlane θ c) 0| ≤ s + r := by
        rw [abs_le]; constructor <;> linarith only [hc_rot0.1, hc_rot0.2, h.hs, h.hr]
      have hsq0 : ((rotPlane θ c) 0) ^ 2 ≤ (s + r) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0abs 2
      have hsq1 : ((rotPlane θ c) 1) ^ 2 ≤ (2 * r) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc_rot1 2
      nlinarith only [hsq, hsq0, hsq1, norm_nonneg (rotPlane θ c), h.hs, h.hr]
    have hbox : c ∈ quadBox (Nat.ceil (s + 4 * r) + 1) := by
      refine ⟨hc0, ?_, hc1, ?_⟩
      · have hc0_le : c 0 ≤ ‖c‖ := by
          have := plane_norm_sq c; nlinarith only [this, sq_nonneg (c 1), norm_nonneg c]
        have hceil : s + 4 * r ≤ (Nat.ceil (s + 4 * r) : ℝ) := Nat.le_ceil _
        push_cast; linarith only [hc0_le, hc_norm_le, hceil, h.hr]
      · have hc1_le : c 1 ≤ ‖c‖ := by
          have := plane_norm_sq c; nlinarith only [this, sq_nonneg (c 0), norm_nonneg c]
        have hceil : s + 4 * r ≤ (Nat.ceil (s + 4 * r) : ℝ) := Nat.le_ceil _
        push_cast; linarith only [hc1_le, hc_norm_le, hceil, h.hr]
    refine ⟨?_, hbox⟩
    rcases hrad_out with hlt | hgt
    · left
      have h0le : (rotPlane θ c) 0 ≤ ‖c‖ := by
        rw [hnorm_c]
        have := plane_norm_sq (rotPlane θ c)
        nlinarith only [this, sq_nonneg ((rotPlane θ c) 1), norm_nonneg (rotPlane θ c)]
      exact ⟨by linarith only [hc_rot0.1, h.hr], by linarith only [h0le, hlt, h.hr],
        (abs_le.mp hc_rot1).1, (abs_le.mp hc_rot1).2⟩
    · right
      have h0ge : ‖c‖ - 2 * r ≤ (rotPlane θ c) 0 := by
        rw [hnorm_c]
        have hsq := plane_norm_sq (rotPlane θ c)
        have h1sq : ((rotPlane θ c) 1) ^ 2 ≤ (2 * r) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc_rot1 2
        have hnn : 0 ≤ ‖rotPlane θ c‖ - 2 * r := by
          rw [← hnorm_c]; nlinarith only [hgt, h.h_ratio, h.hε4, h.hs]
        have h0abs : ‖rotPlane θ c‖ - 2 * r ≤ |(rotPlane θ c) 0| := by
          by_contra hbad
          push Not at hbad
          have hlt2 : ((rotPlane θ c) 0) ^ 2 < (‖rotPlane θ c‖ - 2 * r) ^ 2 := by
            rw [← sq_abs]
            exact pow_lt_pow_left₀ hbad (abs_nonneg _) (by norm_num)
          nlinarith only [hsq, h1sq, hlt2, hnn, h.hr]
        rcases le_total 0 ((rotPlane θ c) 0) with hnn0 | hnp
        · rwa [abs_of_nonneg hnn0] at h0abs
        · have habs_le : |(rotPlane θ c) 0| ≤ r := by
            rw [abs_of_nonpos hnp]; linarith only [hc_rot0.1]
          have hle3 : ‖c‖ ≤ 3 * r := by rw [hnorm_c]; linarith only [h0abs, habs_le]
          nlinarith only [hle3, hgt, h.h_ratio, h.hε4, h.hs]
      exact ⟨by linarith only [h0ge, hgt], by linarith only [hc_rot0.2, h.hr],
        (abs_le.mp hc_rot1).1, (abs_le.mp hc_rot1).2⟩

/-! ### Section 4: Disjoint event bounds and pointwise limit at each angle `θ` -/

private lemma lower_bound_visProb {d : ℝ≥0} {r s θ ε : ℝ} (h : SmallParams r s θ ε)
    {N : ℕ} (hN : 0 < N) :
    (1 + (N : ℝ) * (1 - Real.exp (-(d : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / s) * s ^ 2)))) *
        Real.exp (-(d : ℝ) * (volume.real (fullRegion r s θ ε) +
          (1 - 2 * ε) * Real.arcsin (r / s) * s ^ 2)) -
      ((d : ℝ) * (8 * ε * r * s + 32 * r ^ 2)) ≤
      (orchardLaw d).real (VisEvent r s θ) := by
  classical
  let A := fullRegion r s θ ε
  let L : Fin N → Set Plane := fun k => leftRegion r s θ ε N k.1
  let R : Fin N → Set Plane := fun k => rightRegion r s θ ε N k.1
  let Err := errRegion r s θ ε
  let M : ℕ := Nat.ceil s + 1
  have hA := fullRegion_meas_and_vol h
  have hL : ∀ k : Fin N, MeasurableSet (L k) ∧
      volume.real (L k) = (1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / s) * s ^ 2 ∧
      ∀ c ∈ L k, 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ) :=
    fun k => leftRegion_meas_and_vol h hN k.2
  have hR : ∀ k : Fin N, MeasurableSet (R k) ∧
      volume.real (R k) = (1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / s) * s ^ 2 ∧
      ∀ c ∈ R k, 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ) :=
    fun k => rightRegion_meas_and_vol h hN k.2
  have hErr := errRegion_props h
  set α := Real.arcsin (r / s)
  set vbin : ℝ := (1 - 2 * ε) / (N : ℝ) * α * s ^ 2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- Underlying polar parameter sets are in polarCoord.target and pairwise disjoint
  let SA : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (ε * s) ((1 - ε) * s) ∧
    θ + α - Real.arcsin (r / p.1) < p.2 ∧ p.2 < θ - α + Real.arcsin (r / p.1)}
  let SL : Fin N → Set (ℝ × ℝ) := fun k => {p | p.1 ∈ Icc (ε * s) ((1 - ε) * s) ∧
    θ + gridPt N k.1 * α - Real.arcsin (r / p.1) < p.2 ∧
    p.2 ≤ θ + gridPt N (k.1 + 1) * α - Real.arcsin (r / p.1)}
  let SR : Fin N → Set (ℝ × ℝ) := fun k => {p | p.1 ∈ Icc (ε * s) ((1 - ε) * s) ∧
    θ + gridPt N k.1 * α + Real.arcsin (r / p.1) ≤ p.2 ∧
    p.2 < θ + gridPt N (k.1 + 1) * α + Real.arcsin (r / p.1)}
  have hεs : 0 < ε * s := mul_pos h.hε0 h.hs
  have hsubA : SA ⊆ polarCoord.target := by
    rintro ⟨ρ, φ⟩ ⟨hρ, h1, h2⟩
    rw [polarCoord_target]
    have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) :=
      Real.arcsin_le_arcsin (div_le_div_of_nonneg_left h.hr.le hεs hρ.1)
    have hα0 := h.arcsin_pos; have hαlt := h.arcsin_lt; have hang := h.h_ang
    refine ⟨lt_of_lt_of_le hεs hρ.1, ?_, ?_⟩
    · linarith [min_le_left θ (Real.pi / 2 - θ), Real.pi_pos]
    · linarith [min_le_right θ (Real.pi / 2 - θ), Real.pi_pos]
  have hsubL : ∀ k : Fin N, SL k ⊆ polarCoord.target := by
    intro k; rintro ⟨ρ, φ⟩ ⟨hρ, h1, h2⟩
    rw [polarCoord_target]
    have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) :=
      Real.arcsin_le_arcsin (div_le_div_of_nonneg_left h.hr.le hεs hρ.1)
    have harc0 : 0 < Real.arcsin (r / ρ) :=
      Real.arcsin_pos.mpr (div_pos h.hr (lt_of_lt_of_le hεs hρ.1))
    have hg1 := gridPt_bounds hN (le_of_lt k.2)
    have hg2 := gridPt_bounds hN (Nat.succ_le_of_lt k.2)
    have hα0 := h.arcsin_pos; have hαlt := h.arcsin_lt; have hang := h.h_ang
    refine ⟨lt_of_lt_of_le hεs hρ.1, ?_, ?_⟩
    · have : -α ≤ gridPt N k.1 * α := by nlinarith [hg1.1]
      linarith [min_le_left θ (Real.pi / 2 - θ), Real.pi_pos]
    · have : gridPt N (k.1 + 1) * α ≤ α := by nlinarith [hg2.2]
      linarith [min_le_right θ (Real.pi / 2 - θ), Real.pi_pos, harc0]
  have hsubR : ∀ k : Fin N, SR k ⊆ polarCoord.target := by
    intro k; rintro ⟨ρ, φ⟩ ⟨hρ, h1, h2⟩
    rw [polarCoord_target]
    have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) :=
      Real.arcsin_le_arcsin (div_le_div_of_nonneg_left h.hr.le hεs hρ.1)
    have hg1 := gridPt_bounds hN (le_of_lt k.2)
    have hg2 := gridPt_bounds hN (Nat.succ_le_of_lt k.2)
    have hα0 := h.arcsin_pos; have hαlt := h.arcsin_lt; have hang := h.h_ang
    refine ⟨lt_of_lt_of_le hεs hρ.1, ?_, ?_⟩
    · have : -α ≤ gridPt N k.1 * α := by nlinarith [hg1.1]
      have harc0 : 0 < Real.arcsin (r / ρ) := Real.arcsin_pos.mpr (div_pos h.hr (lt_of_lt_of_le hεs hρ.1))
      linarith [min_le_left θ (Real.pi / 2 - θ), Real.pi_pos]
    · have : gridPt N (k.1 + 1) * α ≤ α := by nlinarith [hg2.2]
      linarith [min_le_right θ (Real.pi / 2 - θ), Real.pi_pos]
  have hdisj_AL : ∀ k : Fin N, Disjoint A (L k) := fun k =>
    polarRegion_disjoint hsubA (hsubL k) (by
      rw [Set.disjoint_left]; rintro ⟨ρ, φ⟩ ⟨_, hA1, _⟩ ⟨_, _, hL2⟩
      have hg2 := gridPt_bounds hN (Nat.succ_le_of_lt k.2)
      have : gridPt N (k.1 + 1) * α ≤ α := by nlinarith [hg2.2, h.arcsin_pos]
      linarith)
  have hdisj_AR : ∀ k : Fin N, Disjoint A (R k) := fun k =>
    polarRegion_disjoint hsubA (hsubR k) (by
      rw [Set.disjoint_left]; rintro ⟨ρ, φ⟩ ⟨_, _, hA2⟩ ⟨_, hR1, _⟩
      have hg1 := gridPt_bounds hN (le_of_lt k.2)
      have : -α ≤ gridPt N k.1 * α := by nlinarith [hg1.1, h.arcsin_pos]
      linarith)
  have hdisj_LR : ∀ k₁ k₂ : Fin N, Disjoint (L k₁) (R k₂) := fun k₁ k₂ =>
    polarRegion_disjoint (hsubL k₁) (hsubR k₂) (by
      rw [Set.disjoint_left]; rintro ⟨ρ, φ⟩ ⟨hρ, _, hL2⟩ ⟨_, hR1, _⟩
      have hρ_lt : ρ < s := by nlinarith [hρ.2, h.hε0, h.hs]
      have harc : α < Real.arcsin (r / ρ) :=
        Real.arcsin_lt_arcsin (by linarith [div_pos h.hr h.hs])
          (div_lt_div_of_pos_left h.hr (lt_of_lt_of_le hεs hρ.1) hρ_lt)
          (by linarith [div_le_div_of_nonneg_left h.hr.le hεs hρ.1, h.r_div_εs_lt_half])
      have hg1 := gridPt_bounds hN (Nat.succ_le_of_lt k₁.2)
      have hg2 := gridPt_bounds hN (le_of_lt k₂.2)
      have h1 : gridPt N (k₁.1 + 1) * α ≤ α := by nlinarith [hg1.2, h.arcsin_pos]
      have h2 : -α ≤ gridPt N k₂.1 * α := by nlinarith [hg2.1, h.arcsin_pos]
      linarith)
  have hdisj_LL : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → Disjoint (L k₁) (L k₂) := fun k₁ k₂ hne =>
    polarRegion_disjoint (hsubL k₁) (hsubL k₂) (by
      rw [Set.disjoint_left]; rintro ⟨ρ, φ⟩ ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : gridPt N (k₁.1 + 1) ≤ gridPt N k₂.1 := by
          unfold gridPt
          have : ((k₁.1 + 1 : ℕ) : ℝ) ≤ (k₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have hdiv : 2 * ((k₁.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 * (k₂.1 : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hN'.le
          linarith
        have : gridPt N (k₁.1 + 1) * α ≤ gridPt N k₂.1 * α :=
          mul_le_mul_of_nonneg_right hle h.arcsin_pos.le
        linarith
      · have hle : gridPt N (k₂.1 + 1) ≤ gridPt N k₁.1 := by
          unfold gridPt
          have : ((k₂.1 + 1 : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          have hdiv : 2 * ((k₂.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 * (k₁.1 : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hN'.le
          linarith
        have : gridPt N (k₂.1 + 1) * α ≤ gridPt N k₁.1 * α :=
          mul_le_mul_of_nonneg_right hle h.arcsin_pos.le
        linarith)
  have hdisj_RR : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → Disjoint (R k₁) (R k₂) := fun k₁ k₂ hne =>
    polarRegion_disjoint (hsubR k₁) (hsubR k₂) (by
      rw [Set.disjoint_left]; rintro ⟨ρ, φ⟩ ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : gridPt N (k₁.1 + 1) ≤ gridPt N k₂.1 := by
          unfold gridPt
          have : ((k₁.1 + 1 : ℕ) : ℝ) ≤ (k₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have hdiv : 2 * ((k₁.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 * (k₂.1 : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hN'.le
          linarith
        have : gridPt N (k₁.1 + 1) * α ≤ gridPt N k₂.1 * α :=
          mul_le_mul_of_nonneg_right hle h.arcsin_pos.le
        linarith
      · have hle : gridPt N (k₂.1 + 1) ≤ gridPt N k₁.1 := by
          unfold gridPt
          have : ((k₂.1 + 1 : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          have hdiv : 2 * ((k₂.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 * (k₁.1 : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hN'.le
          linarith
        have : gridPt N (k₂.1 + 1) * α ≤ gridPt N k₁.1 * α :=
          mul_le_mul_of_nonneg_right hle h.arcsin_pos.le
        linarith)
  -- Helper: finite union of disjoint pieces in [0, M)^2 has additive volume.real
  have hfin_box : ∀ B : Set Plane,
      (∀ c ∈ B, 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ)) → volume B ≠ ⊤ := by
    intro B hBsub
    have hle : B ⊆ (fun p : Plane => (p 0, p 1)) ⁻¹' (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M) :=
      fun p hp => ⟨⟨(hBsub p hp).1, (hBsub p hp).2.1⟩, ⟨(hBsub p hp).2.2.1, (hBsub p hp).2.2.2⟩⟩
    have hbox : volume ((fun p : Plane => (p 0, p 1)) ⁻¹' (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M)) ≠ ⊤ := by
      rw [planeToProd_measurePreserving.measure_preimage
        (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hbox (measure_mono hle)
  -- Define the N + 1 disjoint events G j
  let FL (j : Fin (N + 1)) : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => j.1 ≤ k.1)
  let FR (j : Fin (N + 1)) : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k.1 < j.1)
  let Blow (j : Fin (N + 1)) : Set Plane :=
    A ∪ (⋃ k ∈ FL j, L k) ∪ (⋃ k ∈ FR j, R k)
  let G (j : Fin (N + 1)) : Set Orchard :=
    if h0 : j.1 = 0 then NoTree (Blow j)
    else NoTree (Blow j) \ NoTree (L ⟨j.1 - 1, by have := j.2; omega⟩)
  have hBlow_meas : ∀ j, MeasurableSet (Blow j) := fun j =>
    (hA.1.union (Finset.measurableSet_biUnion _ fun k _ => (hL k).1)).union
      (Finset.measurableSet_biUnion _ fun k _ => (hR k).1)
  have hBlow_sub : ∀ j c, c ∈ Blow j → 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ) := by
    intro j c hc
    rcases hc with (hcA | hcL) | hcR
    · exact hA.2.2.2 c hcA
    · simp only [Set.mem_iUnion] at hcL
      obtain ⟨k, _, hck⟩ := hcL
      exact (hL k).2.2 c hck
    · simp only [Set.mem_iUnion] at hcR
      obtain ⟨k, _, hck⟩ := hcR
      exact (hR k).2.2 c hck
  have hBlow_vol : ∀ j : Fin (N + 1), volume.real (Blow j) = volume.real A + (1 - 2 * ε) * α * s ^ 2 := by
    intro j
    have hUL_meas : MeasurableSet (⋃ k ∈ FL j, L k) :=
      Finset.measurableSet_biUnion _ fun k _ => (hL k).1
    have hUR_meas : MeasurableSet (⋃ k ∈ FR j, R k) :=
      Finset.measurableSet_biUnion _ fun k _ => (hR k).1
    have hUL_sub : ∀ c ∈ ⋃ k ∈ FL j, L k, 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ) := by
      intro c hc; simp only [Set.mem_iUnion] at hc; obtain ⟨k, _, hk⟩ := hc; exact (hL k).2.2 c hk
    have hUR_sub : ∀ c ∈ ⋃ k ∈ FR j, R k, 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ) := by
      intro c hc; simp only [Set.mem_iUnion] at hc; obtain ⟨k, _, hk⟩ := hc; exact (hR k).2.2 c hk
    have hdisj1 : Disjoint A (⋃ k ∈ FL j, L k) :=
      Set.disjoint_iUnion₂_right.mpr fun k _ => hdisj_AL k
    have hdisj2 : Disjoint (A ∪ ⋃ k ∈ FL j, L k) (⋃ k ∈ FR j, R k) := by
      rw [Set.disjoint_union_left]
      exact ⟨Set.disjoint_iUnion₂_right.mpr fun k _ => hdisj_AR k,
        Set.disjoint_iUnion₂_left.mpr fun k₁ _ => Set.disjoint_iUnion₂_right.mpr fun k₂ _ => hdisj_LR k₁ k₂⟩
    have hA_fin := hfin_box A hA.2.2.2
    have hUL_fin := hfin_box _ hUL_sub
    have hUR_fin := hfin_box _ hUR_sub
    have hAUL_fin := hfin_box (A ∪ ⋃ k ∈ FL j, L k) (by rintro c (hc | hc); exact hA.2.2.2 c hc; exact hUL_sub c hc)
    have hvolL : volume.real (⋃ k ∈ FL j, L k) = ((FL j).card : ℝ) * vbin := by
      rw [measureReal_biUnion_finset (fun k₁ _ k₂ _ hne => hdisj_LL k₁ k₂ hne)
        (fun k _ => (hL k).1) (fun k _ => hfin_box (L k) (hL k).2.2)]
      simp_rw [(hL _).2.1]
      rw [Finset.sum_const, nsmul_eq_mul]
    have hvolR : volume.real (⋃ k ∈ FR j, R k) = ((FR j).card : ℝ) * vbin := by
      rw [measureReal_biUnion_finset (fun k₁ _ k₂ _ hne => hdisj_RR k₁ k₂ hne)
        (fun k _ => (hR k).1) (fun k _ => hfin_box (R k) (hR k).2.2)]
      simp_rw [(hR _).2.1]
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_sum : (FL j).card + (FR j).card = N := by
      have hpart : FL j ∪ FR j = Finset.univ := by
        ext k
        simp only [FL, FR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_or_gt j.1 k.1
      have hdisj_f : Disjoint (FL j) (FR j) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [FL, FR, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
      rw [← Finset.card_union_of_disjoint hdisj_f, hpart, Finset.card_univ, Fintype.card_fin]
    have hcard_real : ((FL j).card : ℝ) + ((FR j).card : ℝ) = (N : ℝ) := by exact_mod_cast hcard_sum
    unfold Blow
    rw [measureReal_union hdisj2 hUR_meas hAUL_fin hUR_fin,
      measureReal_union hdisj1 hUL_meas hA_fin hUL_fin, hvolL, hvolR]
    have hNbin : (N : ℝ) * vbin = (1 - 2 * ε) * α * s ^ 2 := by
      dsimp [vbin]; field_simp [hN'.ne']
    linarith [show ((FL j).card : ℝ) * vbin + ((FR j).card : ℝ) * vbin = (N : ℝ) * vbin by
      rw [← add_mul, hcard_real]]
  -- Pairwise disjointness of G j
  have hG_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (N + 1))) G := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω hω1 hω2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hj2 : j₂.1 ≠ 0 := by omega
      simp only [G, hj2, ↓reduceDIte] at hω2
      let m : Fin N := ⟨j₂.1 - 1, by omega⟩
      have hm_in : m ∈ FL j₁ := by
        simp only [FL, Finset.mem_filter, Finset.mem_univ, true_and, m]; omega
      have hnt1 : ω ∈ NoTree (Blow j₁) := by
        by_cases hj1 : j₁.1 = 0
        · simp only [G, hj1, ↓reduceDIte] at hω1; exact hω1
        · simp only [G, hj1, ↓reduceDIte] at hω1; exact hω1.1
      have hnt_m : ω ∈ NoTree (L m) := fun i hi hc =>
        hnt1 i hi (Or.inl (Or.inr (Set.mem_biUnion hm_in hc)))
      exact hω2.2 hnt_m
    · have hj1 : j₁.1 ≠ 0 := by omega
      simp only [G, hj1, ↓reduceDIte] at hω1
      let m : Fin N := ⟨j₁.1 - 1, by omega⟩
      have hm_in : m ∈ FL j₂ := by
        simp only [FL, Finset.mem_filter, Finset.mem_univ, true_and, m]; omega
      have hnt2 : ω ∈ NoTree (Blow j₂) := by
        by_cases hj2 : j₂.1 = 0
        · simp only [G, hj2, ↓reduceDIte] at hω2; exact hω2
        · simp only [G, hj2, ↓reduceDIte] at hω2; exact hω2.1
      have hnt_m : ω ∈ NoTree (L m) := fun i hi hc =>
        hnt2 i hi (Or.inl (Or.inr (Set.mem_biUnion hm_in hc)))
      exact hω1.2 hnt_m
  -- Inclusion: (⋃ j, G j) ∩ NoTree Err ⊆ VisEvent r s θ
  have hG_sub_vis : (⋃ j : Fin (N + 1), G j) ∩ NoTree Err ⊆ VisEvent r s θ := by
    rintro ω ⟨hωG, hωErr⟩
    simp only [Set.mem_iUnion] at hωG
    obtain ⟨j, hωj⟩ := hωG
    have hntB : ω ∈ NoTree (Blow j) := by
      by_cases h0 : j.1 = 0
      · simp only [G, h0, ↓reduceDIte] at hωj; exact hωj
      · simp only [G, h0, ↓reduceDIte] at hωj; exact hωj.1
    have huj : gridPt N j.1 ∈ Icc (-1 : ℝ) 1 := gridPt_bounds hN (Nat.le_of_lt_succ j.2)
    refine ⟨frontPt r s θ (gridPt N j.1), frontPt_dist_target h huj,
      frontPt_segment_clear h huj, ?_⟩
    intro i hi q hq
    by_contra hlt
    push Not at hlt
    set c := S_mo_334845.center ω i
    have hc0 : 0 ≤ c 0 := by
      have : c 0 = (i.1 : ℝ) + (((ω (i.1, i.2.1)).2 i.2.2).1 : ℝ) := rfl
      linarith [Nat.cast_nonneg (α := ℝ) i.1, (((ω (i.1, i.2.1)).2 i.2.2).1).2.1]
    have hc1 : 0 ≤ c 1 := by
      have : c 1 = (i.2.1 : ℝ) + (((ω (i.1, i.2.1)).2 i.2.2).2 : ℝ) := rfl
      linarith [Nat.cast_nonneg (α := ℝ) i.2.1, (((ω (i.1, i.2.1)).2 i.2.2).2).2.1]
    by_cases hann : ε * s ≤ ‖c‖ ∧ ‖c‖ ≤ (1 - ε) * s
    · have hcnz : 0 < ‖c‖ := lt_of_lt_of_le hεs hann.1
      obtain ⟨φ, ⟨hφ0, hφ1⟩, hc_pol⟩ := exists_polar_of_quadrant hc0 hc1 hcnz
      have hblk : |φ - (θ + gridPt N j.1 * α)| < Real.arcsin (r / ‖c‖) := by
        rw [← annulus_blocks_iff h huj hann.1 hann.2 hφ0 hφ1]
        exact ⟨q, hq, hc_pol ▸ hlt⟩
      have habs := abs_lt.mp hblk
      have hρ_lt : ‖c‖ < s := by nlinarith [hann.2, h.hε0, h.hs]
      have harc_gt : α < Real.arcsin (r / ‖c‖) :=
        Real.arcsin_lt_arcsin (by linarith [div_pos h.hr h.hs])
          (div_lt_div_of_pos_left h.hr hcnz hρ_lt)
          (by linarith [div_le_div_of_nonneg_left h.hr.le hεs hann.1, h.r_div_εs_lt_half])
      -- Classify c into A, L k (k ≥ j), or R k (k < j)
      by_cases hLcase : φ + Real.arcsin (r / ‖c‖) ≤ θ + α
      · -- φ + arcsin(r/‖c‖) ∈ (θ + u_j * α, θ + α], so it lies in L k for some k ≥ j
        have hgt_j : gridPt N j.1 < (φ + Real.arcsin (r / ‖c‖) - θ) / α := by
          rw [lt_div_iff₀ h.arcsin_pos]; linarith only [habs.1]
        have hle_1 : (φ + Real.arcsin (r / ‖c‖) - θ) / α ≤ 1 := by
          rw [div_le_one h.arcsin_pos]; linarith only [hLcase]
        -- Pick the unique k < N with gridPt N k < x ≤ gridPt N (k + 1)
        set x := (φ + Real.arcsin (r / ‖c‖) - θ) / α
        have hexk : ∃ k : Fin N, j.1 ≤ k.1 ∧ gridPt N k.1 < x ∧ x ≤ gridPt N (k.1 + 1) := by
          have hjlt : j.1 < N := by
            by_contra hge
            have hjeq : j.1 = N := by omega
            have hgN : gridPt N j.1 = 1 := by unfold gridPt; rw [hjeq]; field_simp [hN'.ne']; ring
            linarith only [hgt_j, hle_1, hgN]
          have hx_ge : (j.1 : ℝ) < (x + 1) * (N : ℝ) / 2 := by
            unfold gridPt at hgt_j
            have hmul := mul_lt_mul_of_pos_right hgt_j hN'
            field_simp [hN'.ne'] at hmul ⊢; linarith only [hmul]
          have hx_le : (x + 1) * (N : ℝ) / 2 ≤ (N : ℝ) := by nlinarith only [hle_1, hN']
          let m := Nat.ceil ((x + 1) * (N : ℝ) / 2) - 1
          have hceil_pos : 1 ≤ Nat.ceil ((x + 1) * (N : ℝ) / 2) := by
            rw [Nat.one_le_iff_ne_zero]
            intro h0
            have hle0 : (x + 1) * (N : ℝ) / 2 ≤ 0 := Nat.ceil_eq_zero.mp h0
            linarith only [hx_ge, hle0, Nat.cast_nonneg (α := ℝ) j.1]
          have hceil_le : Nat.ceil ((x + 1) * (N : ℝ) / 2) ≤ N :=
            Nat.ceil_le.mpr hx_le
          have hm_lt : m < N := by omega
          have hm_ge : j.1 ≤ m := by
            have : (j.1 : ℝ) < (Nat.ceil ((x + 1) * (N : ℝ) / 2) : ℝ) :=
              lt_of_lt_of_le hx_ge (Nat.le_ceil _)
            have : j.1 < Nat.ceil ((x + 1) * (N : ℝ) / 2) := by exact_mod_cast this
            omega
          refine ⟨⟨m, hm_lt⟩, hm_ge, ?_, ?_⟩
          · unfold gridPt
            have hlt_ceil : (m : ℝ) < (x + 1) * (N : ℝ) / 2 := by
              have h1 : m < Nat.ceil ((x + 1) * (N : ℝ) / 2) := by omega
              exact (Nat.lt_ceil).mp h1
            have hdiv : 2 * (m : ℝ) / (N : ℝ) < x + 1 := by
              rw [div_lt_iff₀ hN']; linarith only [hlt_ceil]
            linarith only [hdiv]
          · unfold gridPt
            have hle_ceil : (x + 1) * (N : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) := by
              have : m + 1 = Nat.ceil ((x + 1) * (N : ℝ) / 2) := by omega
              rw [this]; exact Nat.le_ceil _
            have hdiv : x + 1 ≤ 2 * ((m + 1 : ℕ) : ℝ) / (N : ℝ) := by
              rw [le_div_iff₀ hN']; linarith only [hle_ceil]
            linarith only [hdiv]
        obtain ⟨k, hjk, hk1, hk2⟩ := hexk
        have hcL : c ∈ L k := by
          rw [hc_pol]
          refine polar_mem_polarRegion ⟨hann, ?_, ?_⟩
          · have hmul := (lt_div_iff₀ h.arcsin_pos).mp hk1; linarith only [hmul]
          · have hmul := (div_le_iff₀ h.arcsin_pos).mp hk2; linarith only [hmul]
        have hk_mem : k ∈ FL j := by simp only [FL, Finset.mem_filter, Finset.mem_univ, true_and]; exact hjk
        exact hntB i hi (Or.inl (Or.inr (Set.mem_biUnion hk_mem hcL)))
      · push Not at hLcase
        by_cases hRcase : θ - α ≤ φ - Real.arcsin (r / ‖c‖)
        · -- φ - arcsin(r/‖c‖) ∈ [θ - α, θ + u_j * α), so it lies in R k for some k < j
          set x := (φ - Real.arcsin (r / ‖c‖) - θ) / α
          have hge_m1 : -1 ≤ x := by rw [le_div_iff₀ h.arcsin_pos]; linarith only [hRcase]
          have hlt_j : x < gridPt N j.1 := by rw [div_lt_iff₀ h.arcsin_pos]; linarith only [habs.2]
          have hjpos : 0 < j.1 := by
            by_contra h0
            have hj0 : j.1 = 0 := by omega
            have hg0 : gridPt N j.1 = -1 := by unfold gridPt; rw [hj0]; simp
            linarith only [hge_m1, hlt_j, hg0]
          have hx_nn : 0 ≤ (x + 1) * (N : ℝ) / 2 := by nlinarith only [hge_m1, hN']
          have hx_lt_j : (x + 1) * (N : ℝ) / 2 < (j.1 : ℝ) := by
            unfold gridPt at hlt_j
            have hmul := mul_lt_mul_of_pos_right hlt_j hN'
            field_simp [hN'.ne'] at hmul ⊢; linarith only [hmul]
          let m := Nat.floor ((x + 1) * (N : ℝ) / 2)
          have hm_lt_j : m < j.1 := (Nat.floor_lt hx_nn).mpr hx_lt_j
          have hm_lt : m < N := by omega
          have hcR : c ∈ R ⟨m, hm_lt⟩ := by
            rw [hc_pol]
            refine polar_mem_polarRegion ⟨hann, ?_, ?_⟩
            · have hfl : (m : ℝ) ≤ (x + 1) * (N : ℝ) / 2 := Nat.floor_le hx_nn
              have hgx : gridPt N m ≤ x := by
                unfold gridPt
                have hdiv : 2 * (m : ℝ) / (N : ℝ) ≤ x + 1 := by
                  rw [div_le_iff₀ hN']; linarith only [hfl]
                linarith only [hdiv]
              have hmul := (le_div_iff₀ h.arcsin_pos).mp hgx
              linarith only [hmul]
            · have hfl : (x + 1) * (N : ℝ) / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
              have hgx : x < gridPt N (m + 1) := by
                unfold gridPt
                have hdiv : x + 1 < 2 * ((m + 1 : ℕ) : ℝ) / (N : ℝ) := by
                  rw [lt_div_iff₀ hN']; push_cast; linarith only [hfl]
                linarith only [hdiv]
              have hmul := (div_lt_iff₀ h.arcsin_pos).mp hgx
              linarith only [hmul]
          have hk_mem : (⟨m, hm_lt⟩ : Fin N) ∈ FR j := by
            simp only [FR, Finset.mem_filter, Finset.mem_univ, true_and]; exact hm_lt_j
          exact hntB i hi (Or.inr (Set.mem_biUnion hk_mem hcR))
        · push Not at hRcase
          have hcA : c ∈ A := by
            rw [hc_pol]
            exact polar_mem_polarRegion ⟨hann, by linarith only [hLcase], by linarith only [hRcase]⟩
          exact hntB i hi (Or.inl (Or.inl hcA))
    · have hout : ‖c‖ < ε * s ∨ (1 - ε) * s < ‖c‖ := by
        by_contra hnot; push Not at hnot; exact hann hnot
      exact hωErr i hi (hErr.2.2.2 c hc0 hc1 hout ⟨gridPt N j.1, huj, q, hq, hlt⟩)
  -- Compute sum of probabilities of G j
  have hG_meas : ∀ j : Fin (N + 1), MeasurableSet (G j) := by
    intro j
    by_cases h0 : j.1 = 0
    · simp only [G, h0, ↓reduceDIte]; exact measurableSet_noTree (hBlow_meas j)
    · simp only [G, h0, ↓reduceDIte]
      exact (measurableSet_noTree (hBlow_meas j)).diff (measurableSet_noTree (hL ⟨j.1 - 1, by omega⟩).1)
  have hG_prob_zero : (orchardLaw d).real (G ⟨0, Nat.succ_pos N⟩) =
      Real.exp (-(d : ℝ) * (volume.real A + (1 - 2 * ε) * α * s ^ 2)) := by
    simp only [G, ↓reduceDIte]
    rw [orchard_void_prob d (hBlow_meas _) M (hBlow_sub _), hBlow_vol]
  have hG_prob_succ : ∀ j : Fin (N + 1), j.1 ≠ 0 →
      (orchardLaw d).real (G j) =
        (1 - Real.exp (-(d : ℝ) * vbin)) *
          Real.exp (-(d : ℝ) * (volume.real A + (1 - 2 * ε) * α * s ^ 2)) := by
    intro j h0
    simp only [G, h0, ↓reduceDIte]
    let m : Fin N := ⟨j.1 - 1, by omega⟩
    have hdisj_m : Disjoint (L m) (Blow j) := by
      unfold Blow
      rw [Set.disjoint_union_right, Set.disjoint_union_right]
      refine ⟨⟨(hdisj_AL m).symm, Set.disjoint_iUnion₂_right.mpr fun k hk => ?_⟩,
        Set.disjoint_iUnion₂_right.mpr fun k _ => hdisj_LR m k⟩
      simp only [FL, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact hdisj_LL m k (by intro hEq; have := congrArg Fin.val hEq; dsimp [m] at this; omega)
    rw [orchard_diff_void_prob d (hL m).1 (hBlow_meas j) hdisj_m M (hL m).2.2 (hBlow_sub j),
      (hL m).2.1, hBlow_vol j]
  have hsum_G :
      (orchardLaw d).real (⋃ j ∈ (Finset.univ : Finset (Fin (N + 1))), G j) =
        (1 + (N : ℝ) * (1 - Real.exp (-(d : ℝ) * vbin))) *
          Real.exp (-(d : ℝ) * (volume.real A + (1 - 2 * ε) * α * s ^ 2)) := by
    rw [measureReal_biUnion_finset hG_disj (fun j _ => hG_meas j) (fun _ _ => measure_ne_top _ _)]
    have hsplit : ∑ j : Fin (N + 1), (orchardLaw d).real (G j) =
        (orchardLaw d).real (G ⟨0, Nat.succ_pos N⟩) +
          ∑ j ∈ Finset.univ.erase (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)), (orchardLaw d).real (G j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    rw [hsplit, hG_prob_zero]
    have hcongr : ∑ j ∈ Finset.univ.erase (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)), (orchardLaw d).real (G j) =
        ∑ _j ∈ Finset.univ.erase (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)),
          (1 - Real.exp (-(d : ℝ) * vbin)) *
            Real.exp (-(d : ℝ) * (volume.real A + (1 - 2 * ε) * α * s ^ 2)) := by
      refine Finset.sum_congr rfl fun j hj => hG_prob_succ j ?_
      intro h0
      exact (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  -- Bound the error event probability: 1 - P(NoTree Err) ≤ d * (8 ε r s + 32 r^2)
  have hErr_prob : (orchardLaw d).real (NoTree Err)ᶜ ≤ (d : ℝ) * (8 * ε * r * s + 32 * r ^ 2) := by
    have hvoid := orchard_void_prob d hErr.1 (Nat.ceil (s + 4 * r) + 1) hErr.2.2.1
    have hcompl : (orchardLaw d).real (NoTree Err)ᶜ = 1 - (orchardLaw d).real (NoTree Err) := by
      have hunion : (NoTree Err)ᶜ ∪ NoTree Err = Set.univ := Set.compl_union_self _
      have hadd := measureReal_union (μ := orchardLaw d) disjoint_compl_left (measurableSet_noTree hErr.1)
        (measure_ne_top _ _) (measure_ne_top _ _)
      rw [hunion, Measure.real, measure_univ, ENNReal.toReal_one] at hadd
      linarith only [hadd]
    rw [hcompl, hvoid]
    have hexp : 1 - (d : ℝ) * volume.real Err ≤ Real.exp (-(d : ℝ) * volume.real Err) := by
      have h1 := Real.add_one_le_exp (-(d : ℝ) * volume.real Err)
      linarith only [h1]
    have hmul : (d : ℝ) * volume.real Err ≤ (d : ℝ) * (8 * ε * r * s + 32 * r ^ 2) :=
      mul_le_mul_of_nonneg_left hErr.2.1 d.coe_nonneg
    linarith only [hexp, hmul]
  -- Combine via P(U) ≤ P(VisEvent) + P(Err^c)
  have hunion_eq : (⋃ j ∈ (Finset.univ : Finset (Fin (N + 1))), G j) = (⋃ j : Fin (N + 1), G j) := by
    ext ω; simp
  have hsub_union : (⋃ j : Fin (N + 1), G j) ⊆ VisEvent r s θ ∪ (NoTree Err)ᶜ := by
    intro ω hω
    by_cases he : ω ∈ NoTree Err
    · exact Or.inl (hG_sub_vis ⟨hω, he⟩)
    · exact Or.inr he
  have hle_sum : (orchardLaw d).real (⋃ j : Fin (N + 1), G j) ≤
      (orchardLaw d).real (VisEvent r s θ) + (orchardLaw d).real (NoTree Err)ᶜ :=
    (measureReal_mono hsub_union (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [← hunion_eq, hsum_G] at hle_sum
  linarith only [hle_sum, hErr_prob]

private lemma upper_bound_visProb {d : ℝ≥0} {r s θ ε : ℝ} (h : SmallParams r s θ ε)
    {N : ℕ} (hN : 0 < N) :
    (orchardLaw d).real (VisEvent r s θ) ≤
      (1 + ((N - 1 : ℕ) : ℝ) * (1 - Real.exp (-(d : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / s) * s ^ 2)))) *
        Real.exp (-(d : ℝ) * (volume.real (fullRegion r s θ ε) +
          ((N - 1 : ℕ) : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / s) * s ^ 2))) := by
  classical
  let A := fullRegion r s θ ε
  let L : Fin N → Set Plane := fun k => leftRegion r s θ ε N k.1
  let R : Fin N → Set Plane := fun k => rightRegion r s θ ε N k.1
  let M : ℕ := Nat.ceil s + 1
  have hA := fullRegion_meas_and_vol h
  have hL : ∀ k : Fin N, MeasurableSet (L k) ∧
      volume.real (L k) = (1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / s) * s ^ 2 ∧
      ∀ c ∈ L k, 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ) :=
    fun k => leftRegion_meas_and_vol h hN k.2
  have hR : ∀ k : Fin N, MeasurableSet (R k) ∧
      volume.real (R k) = (1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / s) * s ^ 2 ∧
      ∀ c ∈ R k, 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ) :=
    fun k => rightRegion_meas_and_vol h hN k.2
  set α := Real.arcsin (r / s)
  set vbin : ℝ := (1 - 2 * ε) / (N : ℝ) * α * s ^ 2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hεs : 0 < ε * s := mul_pos h.hε0 h.hs
  let SA : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (ε * s) ((1 - ε) * s) ∧
    θ + α - Real.arcsin (r / p.1) < p.2 ∧ p.2 < θ - α + Real.arcsin (r / p.1)}
  let SL : Fin N → Set (ℝ × ℝ) := fun k => {p | p.1 ∈ Icc (ε * s) ((1 - ε) * s) ∧
    θ + gridPt N k.1 * α - Real.arcsin (r / p.1) < p.2 ∧
    p.2 ≤ θ + gridPt N (k.1 + 1) * α - Real.arcsin (r / p.1)}
  let SR : Fin N → Set (ℝ × ℝ) := fun k => {p | p.1 ∈ Icc (ε * s) ((1 - ε) * s) ∧
    θ + gridPt N k.1 * α + Real.arcsin (r / p.1) ≤ p.2 ∧
    p.2 < θ + gridPt N (k.1 + 1) * α + Real.arcsin (r / p.1)}
  have hsubA : SA ⊆ polarCoord.target := by
    rintro ⟨ρ, φ⟩ ⟨hρ, h1, h2⟩; rw [polarCoord_target]
    have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) :=
      Real.arcsin_le_arcsin (div_le_div_of_nonneg_left h.hr.le hεs hρ.1)
    have hα0 := h.arcsin_pos; have hαlt := h.arcsin_lt; have hang := h.h_ang
    exact ⟨lt_of_lt_of_le hεs hρ.1, by linarith [min_le_left θ (Real.pi / 2 - θ), Real.pi_pos],
      by linarith [min_le_right θ (Real.pi / 2 - θ), Real.pi_pos]⟩
  have hsubL : ∀ k : Fin N, SL k ⊆ polarCoord.target := by
    intro k; rintro ⟨ρ, φ⟩ ⟨hρ, h1, h2⟩; rw [polarCoord_target]
    have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) :=
      Real.arcsin_le_arcsin (div_le_div_of_nonneg_left h.hr.le hεs hρ.1)
    have harc0 : 0 < Real.arcsin (r / ρ) :=
      Real.arcsin_pos.mpr (div_pos h.hr (lt_of_lt_of_le hεs hρ.1))
    have hg1 := gridPt_bounds hN (le_of_lt k.2); have hg2 := gridPt_bounds hN (Nat.succ_le_of_lt k.2)
    have hα0 := h.arcsin_pos; have hαlt := h.arcsin_lt; have hang := h.h_ang
    exact ⟨lt_of_lt_of_le hεs hρ.1,
      by have : -α ≤ gridPt N k.1 * α := by nlinarith only [hg1.1, hα0]
         linarith only [h1, harc_le, this, hα0, hαlt, hang, min_le_left θ (Real.pi / 2 - θ), Real.pi_pos],
      by have : gridPt N (k.1 + 1) * α ≤ α := by nlinarith only [hg2.2, hα0]
         linarith only [h2, harc0, this, hα0, hαlt, hang, min_le_right θ (Real.pi / 2 - θ), Real.pi_pos]⟩
  have hsubR : ∀ k : Fin N, SR k ⊆ polarCoord.target := by
    intro k; rintro ⟨ρ, φ⟩ ⟨hρ, h1, h2⟩; rw [polarCoord_target]
    have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) :=
      Real.arcsin_le_arcsin (div_le_div_of_nonneg_left h.hr.le hεs hρ.1)
    have hg1 := gridPt_bounds hN (le_of_lt k.2); have hg2 := gridPt_bounds hN (Nat.succ_le_of_lt k.2)
    have hα0 := h.arcsin_pos; have hαlt := h.arcsin_lt; have hang := h.h_ang
    have harc0 : 0 < Real.arcsin (r / ρ) := Real.arcsin_pos.mpr (div_pos h.hr (lt_of_lt_of_le hεs hρ.1))
    exact ⟨lt_of_lt_of_le hεs hρ.1,
      by have : -α ≤ gridPt N k.1 * α := by nlinarith [hg1.1]
         linarith [min_le_left θ (Real.pi / 2 - θ), Real.pi_pos],
      by have : gridPt N (k.1 + 1) * α ≤ α := by nlinarith [hg2.2]
         linarith [min_le_right θ (Real.pi / 2 - θ), Real.pi_pos]⟩
  have hdisj_AL : ∀ k : Fin N, Disjoint A (L k) := fun k =>
    polarRegion_disjoint hsubA (hsubL k) (by
      rw [Set.disjoint_left]; rintro ⟨ρ, φ⟩ ⟨_, hA1, _⟩ ⟨_, _, hL2⟩
      have : gridPt N (k.1 + 1) * α ≤ α := by nlinarith [(gridPt_bounds hN (Nat.succ_le_of_lt k.2)).2, h.arcsin_pos]
      linarith)
  have hdisj_AR : ∀ k : Fin N, Disjoint A (R k) := fun k =>
    polarRegion_disjoint hsubA (hsubR k) (by
      rw [Set.disjoint_left]; rintro ⟨ρ, φ⟩ ⟨_, _, hA2⟩ ⟨_, hR1, _⟩
      have : -α ≤ gridPt N k.1 * α := by nlinarith [(gridPt_bounds hN (le_of_lt k.2)).1, h.arcsin_pos]
      linarith)
  have hdisj_LR : ∀ k₁ k₂ : Fin N, Disjoint (L k₁) (R k₂) := fun k₁ k₂ =>
    polarRegion_disjoint (hsubL k₁) (hsubR k₂) (by
      rw [Set.disjoint_left]; rintro ⟨ρ, φ⟩ ⟨hρ, _, hL2⟩ ⟨_, hR1, _⟩
      have hρ_lt : ρ < s := by nlinarith [hρ.2, h.hε0, h.hs]
      have harc : α < Real.arcsin (r / ρ) :=
        Real.arcsin_lt_arcsin (by linarith [div_pos h.hr h.hs])
          (div_lt_div_of_pos_left h.hr (lt_of_lt_of_le hεs hρ.1) hρ_lt)
          (by linarith [div_le_div_of_nonneg_left h.hr.le hεs hρ.1, h.r_div_εs_lt_half])
      have h1 : gridPt N (k₁.1 + 1) * α ≤ α := by nlinarith [(gridPt_bounds hN (Nat.succ_le_of_lt k₁.2)).2, h.arcsin_pos]
      have h2 : -α ≤ gridPt N k₂.1 * α := by nlinarith [(gridPt_bounds hN (le_of_lt k₂.2)).1, h.arcsin_pos]
      linarith)
  have hdisj_LL : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → Disjoint (L k₁) (L k₂) := fun k₁ k₂ hne =>
    polarRegion_disjoint (hsubL k₁) (hsubL k₂) (by
      rw [Set.disjoint_left]; rintro ⟨ρ, φ⟩ ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : gridPt N (k₁.1 + 1) ≤ gridPt N k₂.1 := by
          unfold gridPt
          have : ((k₁.1 + 1 : ℕ) : ℝ) ≤ (k₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [div_le_div_of_nonneg_right (show 2 * ((k₁.1 + 1 : ℕ) : ℝ) ≤ 2 * (k₂.1 : ℝ) by linarith) hN'.le]
        linarith [mul_le_mul_of_nonneg_right hle h.arcsin_pos.le]
      · have hle : gridPt N (k₂.1 + 1) ≤ gridPt N k₁.1 := by
          unfold gridPt
          have : ((k₂.1 + 1 : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [div_le_div_of_nonneg_right (show 2 * ((k₂.1 + 1 : ℕ) : ℝ) ≤ 2 * (k₁.1 : ℝ) by linarith) hN'.le]
        linarith [mul_le_mul_of_nonneg_right hle h.arcsin_pos.le])
  have hdisj_RR : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → Disjoint (R k₁) (R k₂) := fun k₁ k₂ hne =>
    polarRegion_disjoint (hsubR k₁) (hsubR k₂) (by
      rw [Set.disjoint_left]; rintro ⟨ρ, φ⟩ ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : gridPt N (k₁.1 + 1) ≤ gridPt N k₂.1 := by
          unfold gridPt
          have : ((k₁.1 + 1 : ℕ) : ℝ) ≤ (k₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [div_le_div_of_nonneg_right (show 2 * ((k₁.1 + 1 : ℕ) : ℝ) ≤ 2 * (k₂.1 : ℝ) by linarith) hN'.le]
        linarith [mul_le_mul_of_nonneg_right hle h.arcsin_pos.le]
      · have hle : gridPt N (k₂.1 + 1) ≤ gridPt N k₁.1 := by
          unfold gridPt
          have : ((k₂.1 + 1 : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [div_le_div_of_nonneg_right (show 2 * ((k₂.1 + 1 : ℕ) : ℝ) ≤ 2 * (k₁.1 : ℝ) by linarith) hN'.le]
        linarith [mul_le_mul_of_nonneg_right hle h.arcsin_pos.le])
  have hfin_box : ∀ B : Set Plane,
      (∀ c ∈ B, 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ)) → volume B ≠ ⊤ := by
    intro B hBsub
    have hle : B ⊆ (fun p : Plane => (p 0, p 1)) ⁻¹' (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M) :=
      fun p hp => ⟨⟨(hBsub p hp).1, (hBsub p hp).2.1⟩, ⟨(hBsub p hp).2.2.1, (hBsub p hp).2.2.2⟩⟩
    have hbox : volume ((fun p : Plane => (p 0, p 1)) ⁻¹' (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M)) ≠ ⊤ := by
      rw [planeToProd_measurePreserving.measure_preimage
        (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hbox (measure_mono hle)
  -- Define the N disjoint events U j covering VisEvent
  let FL (j : Fin N) : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => j.1 < k.1)
  let FR (j : Fin N) : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k.1 < j.1)
  let Bhi (j : Fin N) : Set Plane :=
    A ∪ (⋃ k ∈ FL j, L k) ∪ (⋃ k ∈ FR j, R k)
  let U (j : Fin N) : Set Orchard :=
    if j.1 = 0 then NoTree (Bhi j) else NoTree (Bhi j) \ NoTree (L j)
  have hBhi_meas : ∀ j, MeasurableSet (Bhi j) := fun j =>
    (hA.1.union (Finset.measurableSet_biUnion _ fun k _ => (hL k).1)).union
      (Finset.measurableSet_biUnion _ fun k _ => (hR k).1)
  have hBhi_sub : ∀ j c, c ∈ Bhi j → 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ) := by
    intro j c hc
    rcases hc with (hcA | hcL) | hcR
    · exact hA.2.2.2 c hcA
    · simp only [Set.mem_iUnion] at hcL; obtain ⟨k, _, hck⟩ := hcL; exact (hL k).2.2 c hck
    · simp only [Set.mem_iUnion] at hcR; obtain ⟨k, _, hck⟩ := hcR; exact (hR k).2.2 c hck
  have hBhi_vol : ∀ j : Fin N, volume.real (Bhi j) = volume.real A + ((N - 1 : ℕ) : ℝ) * vbin := by
    intro j
    have hUL_meas : MeasurableSet (⋃ k ∈ FL j, L k) := Finset.measurableSet_biUnion _ fun k _ => (hL k).1
    have hUR_meas : MeasurableSet (⋃ k ∈ FR j, R k) := Finset.measurableSet_biUnion _ fun k _ => (hR k).1
    have hUL_sub : ∀ c ∈ ⋃ k ∈ FL j, L k, 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ) := by
      intro c hc; simp only [Set.mem_iUnion] at hc; obtain ⟨k, _, hk⟩ := hc; exact (hL k).2.2 c hk
    have hUR_sub : ∀ c ∈ ⋃ k ∈ FR j, R k, 0 ≤ c 0 ∧ c 0 < (M : ℝ) ∧ 0 ≤ c 1 ∧ c 1 < (M : ℝ) := by
      intro c hc; simp only [Set.mem_iUnion] at hc; obtain ⟨k, _, hk⟩ := hc; exact (hR k).2.2 c hk
    have hdisj1 : Disjoint A (⋃ k ∈ FL j, L k) := Set.disjoint_iUnion₂_right.mpr fun k _ => hdisj_AL k
    have hdisj2 : Disjoint (A ∪ ⋃ k ∈ FL j, L k) (⋃ k ∈ FR j, R k) := by
      rw [Set.disjoint_union_left]
      exact ⟨Set.disjoint_iUnion₂_right.mpr fun k _ => hdisj_AR k,
        Set.disjoint_iUnion₂_left.mpr fun k₁ _ => Set.disjoint_iUnion₂_right.mpr fun k₂ _ => hdisj_LR k₁ k₂⟩
    have hA_fin := hfin_box A hA.2.2.2
    have hUL_fin := hfin_box _ hUL_sub
    have hUR_fin := hfin_box _ hUR_sub
    have hAUL_fin := hfin_box (A ∪ ⋃ k ∈ FL j, L k) (by rintro c (hc | hc); exact hA.2.2.2 c hc; exact hUL_sub c hc)
    have hvolL : volume.real (⋃ k ∈ FL j, L k) = ((FL j).card : ℝ) * vbin := by
      rw [measureReal_biUnion_finset (fun k₁ _ k₂ _ hne => hdisj_LL k₁ k₂ hne)
        (fun k _ => (hL k).1) (fun k _ => hfin_box (L k) (hL k).2.2)]
      simp_rw [(hL _).2.1]; rw [Finset.sum_const, nsmul_eq_mul]
    have hvolR : volume.real (⋃ k ∈ FR j, R k) = ((FR j).card : ℝ) * vbin := by
      rw [measureReal_biUnion_finset (fun k₁ _ k₂ _ hne => hdisj_RR k₁ k₂ hne)
        (fun k _ => (hR k).1) (fun k _ => hfin_box (R k) (hR k).2.2)]
      simp_rw [(hR _).2.1]; rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_sum : (FL j).card + (FR j).card = N - 1 := by
      have hpart : FL j ∪ FR j = Finset.univ.erase j := by
        ext k
        simp only [FL, FR, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          true_and, and_true]
        constructor
        · rintro (h1 | h1) hEq; subst hEq; omega; subst hEq; omega
        · intro hne; have := Fin.val_ne_of_ne hne; omega
      have hdisj_f : Disjoint (FL j) (FR j) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [FL, FR, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
      rw [← Finset.card_union_of_disjoint hdisj_f, hpart, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hcard_real : ((FL j).card : ℝ) + ((FR j).card : ℝ) = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_sum
    unfold Bhi
    rw [measureReal_union hdisj2 hUR_meas hAUL_fin hUR_fin,
      measureReal_union hdisj1 hUL_meas hA_fin hUL_fin, hvolL, hvolR]
    linarith [show ((FL j).card : ℝ) * vbin + ((FR j).card : ℝ) * vbin = ((N - 1 : ℕ) : ℝ) * vbin by
      rw [← add_mul, hcard_real]]
  -- Inclusion: VisEvent r s θ ⊆ ⋃ j, U j
  have hvis_sub : VisEvent r s θ ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin N)), U j := by
    intro ω hω
    obtain ⟨p, hpdist, hself, hall⟩ := hω
    obtain ⟨u, hu, rfl⟩ := exists_frontPt_of_vis h hpdist hself
    -- First, ω ∈ NoTree A (since any tree in A blocks ALL u ∈ [-1, 1])
    have hntA : ω ∈ NoTree A := by
      intro i hi hcA
      obtain ⟨q, ⟨⟨ρ, φ⟩, ⟨hρ, h1, h2⟩, rfl⟩, hEq⟩ := hcA
      have hc_pol : S_mo_334845.center ω i = !₂[ρ * Real.cos φ, ρ * Real.sin φ] := hEq.symm
      have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) :=
        Real.arcsin_le_arcsin (div_le_div_of_nonneg_left h.hr.le hεs hρ.1)
      have hα0 := h.arcsin_pos; have hαlt := h.arcsin_lt; have hang := h.h_ang
      have hφ0 : 0 ≤ φ := by linarith only [h1, hα0, harc_le, hαlt, hang, min_le_left θ (Real.pi / 2 - θ)]
      have hφ1 : φ ≤ Real.pi / 2 := by linarith only [h2, hα0, harc_le, hαlt, hang, min_le_right θ (Real.pi / 2 - θ)]
      have hblk : |φ - (θ + u * α)| < Real.arcsin (r / ρ) := by
        rw [abs_lt]
        have hu1 : -α ≤ u * α := by nlinarith only [hu.1, hα0]
        have hu2 : u * α ≤ α := by nlinarith only [hu.2, hα0]
        constructor <;> linarith only [h1, h2, hu1, hu2]
      obtain ⟨q', hq', hlt⟩ := (annulus_blocks_iff h hu hρ.1 hρ.2 hφ0 hφ1).mpr hblk
      have hge := hall i hi q' hq'
      rw [hc_pol] at hge
      linarith only [hge, hlt]
    -- Helper: if ω ∉ NoTree (L k), then u > gridPt N k
    have hL_forces : ∀ k : Fin N, ω ∉ NoTree (L k) → gridPt N k.1 < u := by
      intro k hnot
      by_contra hle
      push Not at hle
      apply hnot
      intro i hi hcL
      obtain ⟨q, ⟨⟨ρ, φ⟩, ⟨hρ, h1, h2⟩, rfl⟩, hEq⟩ := hcL
      have hc_pol : S_mo_334845.center ω i = !₂[ρ * Real.cos φ, ρ * Real.sin φ] := hEq.symm
      have hρ_lt : ρ < s := by nlinarith only [hρ.2, h.hε0, h.hs]
      have harc_gt : α < Real.arcsin (r / ρ) :=
        Real.arcsin_lt_arcsin (by linarith [div_pos h.hr h.hs])
          (div_lt_div_of_pos_left h.hr (lt_of_lt_of_le hεs hρ.1) hρ_lt)
          (by linarith [div_le_div_of_nonneg_left h.hr.le hεs hρ.1, h.r_div_εs_lt_half])
      have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) :=
        Real.arcsin_le_arcsin (div_le_div_of_nonneg_left h.hr.le hεs hρ.1)
      have harc0 : 0 < Real.arcsin (r / ρ) :=
        Real.arcsin_pos.mpr (div_pos h.hr (lt_of_lt_of_le hεs hρ.1))
      have hg1 := gridPt_bounds hN (le_of_lt k.2)
      have hg2 := gridPt_bounds hN (Nat.succ_le_of_lt k.2)
      have hα0 := h.arcsin_pos; have hαlt := h.arcsin_lt; have hang := h.h_ang
      have hφ0 : 0 ≤ φ := by
        have hgk : -α ≤ gridPt N k.1 * α := by nlinarith only [hg1.1, hα0]
        linarith only [h1, hgk, harc_le, hα0, hαlt, hang, min_le_left θ (Real.pi / 2 - θ)]
      have hφ1 : φ ≤ Real.pi / 2 := by
        have hgk : gridPt N (k.1 + 1) * α ≤ α := by nlinarith only [hg2.2, hα0]
        linarith only [h2, hgk, harc0, hα0, hαlt, hang, min_le_right θ (Real.pi / 2 - θ)]
      have hblk : |φ - (θ + u * α)| < Real.arcsin (r / ρ) := by
        rw [abs_lt]
        have hu1 : -α ≤ u * α := by nlinarith only [hu.1, hα0]
        have hu_le : u * α ≤ gridPt N k.1 * α := mul_le_mul_of_nonneg_right hle hα0.le
        have hgk2 : gridPt N (k.1 + 1) * α ≤ α := by nlinarith only [hg2.2, hα0]
        constructor <;> linarith only [h1, h2, hu1, hu_le, hgk2, harc_gt]
      obtain ⟨q', hq', hlt⟩ := (annulus_blocks_iff h hu hρ.1 hρ.2 hφ0 hφ1).mpr hblk
      have hge := hall i hi q' hq'
      rw [hc_pol] at hge
      linarith only [hge, hlt]
    -- Helper: if u ≥ gridPt N (k + 1), then ω ∈ NoTree (R k)
    have hR_void : ∀ k : Fin N, gridPt N (k.1 + 1) ≤ u → ω ∈ NoTree (R k) := by
      intro k hle i hi hcR
      obtain ⟨q, ⟨⟨ρ, φ⟩, ⟨hρ, h1, h2⟩, rfl⟩, hEq⟩ := hcR
      have hc_pol : S_mo_334845.center ω i = !₂[ρ * Real.cos φ, ρ * Real.sin φ] := hEq.symm
      have hρ_lt : ρ < s := by nlinarith only [hρ.2, h.hε0, h.hs]
      have harc_gt : α < Real.arcsin (r / ρ) :=
        Real.arcsin_lt_arcsin (by linarith [div_pos h.hr h.hs])
          (div_lt_div_of_pos_left h.hr (lt_of_lt_of_le hεs hρ.1) hρ_lt)
          (by linarith [div_le_div_of_nonneg_left h.hr.le hεs hρ.1, h.r_div_εs_lt_half])
      have harc_le : Real.arcsin (r / ρ) ≤ Real.arcsin (r / (ε * s)) :=
        Real.arcsin_le_arcsin (div_le_div_of_nonneg_left h.hr.le hεs hρ.1)
      have hg1 := gridPt_bounds hN (le_of_lt k.2)
      have hg2 := gridPt_bounds hN (Nat.succ_le_of_lt k.2)
      have harc0 : 0 < Real.arcsin (r / ρ) := Real.arcsin_pos.mpr (div_pos h.hr (lt_of_lt_of_le hεs hρ.1))
      have hα0 := h.arcsin_pos; have hαlt := h.arcsin_lt; have hang := h.h_ang
      have hφ0 : 0 ≤ φ := by
        have hgk : -α ≤ gridPt N k.1 * α := by nlinarith only [hg1.1, hα0]
        linarith only [h1, hgk, harc0, hα0, hαlt, hang, min_le_left θ (Real.pi / 2 - θ)]
      have hφ1 : φ ≤ Real.pi / 2 := by
        have hgk : gridPt N (k.1 + 1) * α ≤ α := by nlinarith only [hg2.2, hα0]
        linarith only [h2, hgk, harc_le, hα0, hαlt, hang, min_le_right θ (Real.pi / 2 - θ)]
      have hblk : |φ - (θ + u * α)| < Real.arcsin (r / ρ) := by
        rw [abs_lt]
        have hu2 : u * α ≤ α := by nlinarith only [hu.2, hα0]
        have hu_ge : gridPt N (k.1 + 1) * α ≤ u * α := mul_le_mul_of_nonneg_right hle hα0.le
        have hgk1 : -α ≤ gridPt N k.1 * α := by nlinarith only [hg1.1, hα0]
        constructor <;> linarith only [h1, h2, hu2, hu_ge, hgk1, harc_gt]
      obtain ⟨q', hq', hlt⟩ := (annulus_blocks_iff h hu hρ.1 hρ.2 hφ0 hφ1).mpr hblk
      have hge := hall i hi q' hq'
      rw [hc_pol] at hge
      linarith only [hge, hlt]
    -- Pick largest j ∈ {1, ..., N - 1} with ω ∉ NoTree (L j), or j = 0 if none
    let S_occ : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => 0 < k.1 ∧ ω ∉ NoTree (L k))
    by_cases hne : S_occ.Nonempty
    · let j := S_occ.max' hne
      have hj_mem : j ∈ S_occ := Finset.max'_mem S_occ hne
      have hj_pos : 0 < j.1 := (Finset.mem_filter.mp hj_mem).2.1
      have hj_occ : ω ∉ NoTree (L j) := (Finset.mem_filter.mp hj_mem).2.2
      have huj : gridPt N j.1 < u := hL_forces j hj_occ
      refine Set.mem_biUnion (Finset.mem_univ j) ?_
      have hj0 : j.1 ≠ 0 := by omega
      simp only [U, hj0, ↓reduceIte]
      refine ⟨?_, hj_occ⟩
      intro i hi hcB
      rcases hcB with (hcA | hcL) | hcR
      · exact hntA i hi hcA
      · simp only [Set.mem_iUnion] at hcL
        obtain ⟨k, hkFL, hck⟩ := hcL
        have hjk : j.1 < k.1 := (Finset.mem_filter.mp hkFL).2
        have hnt_k : ω ∈ NoTree (L k) := by
          by_contra hnot
          have hk_mem : k ∈ S_occ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega, hnot⟩
          have hle := Finset.le_max' S_occ k hk_mem
          have : k.1 ≤ j.1 := hle
          omega
        exact hnt_k i hi hck
      · simp only [Set.mem_iUnion] at hcR
        obtain ⟨k, hkFR, hck⟩ := hcR
        have hkj : k.1 < j.1 := (Finset.mem_filter.mp hkFR).2
        have hle_u : gridPt N (k.1 + 1) ≤ u := by
          have hle_g : gridPt N (k.1 + 1) ≤ gridPt N j.1 := by
            unfold gridPt
            have : ((k.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkj
            linarith [div_le_div_of_nonneg_right (show 2 * ((k.1 + 1 : ℕ) : ℝ) ≤ 2 * (j.1 : ℝ) by linarith) hN'.le]
          linarith
        exact hR_void k hle_u i hi hck
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine Set.mem_biUnion (Finset.mem_univ ⟨0, hN⟩) ?_
      simp only [U, ↓reduceIte]
      intro i hi hcB
      rcases hcB with (hcA | hcL) | hcR
      · exact hntA i hi hcA
      · simp only [Set.mem_iUnion] at hcL
        obtain ⟨k, hkFL, hck⟩ := hcL
        have hkpos : 0 < k.1 := (Finset.mem_filter.mp hkFL).2
        have hnt_k : ω ∈ NoTree (L k) := by
          by_contra hnot
          have hk_mem : k ∈ S_occ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkpos, hnot⟩
          rw [hne] at hk_mem
          exact Finset.notMem_empty k hk_mem
        exact hnt_k i hi hck
      · simp only [Set.mem_iUnion] at hcR
        obtain ⟨k, hkFR, _⟩ := hcR
        have : k.1 < 0 := (Finset.mem_filter.mp hkFR).2
        omega
  -- Sum probabilities of U j via union bound (even simpler than disjointness!)
  have hU_prob_zero : (orchardLaw d).real (U ⟨0, hN⟩) =
      Real.exp (-(d : ℝ) * (volume.real A + ((N - 1 : ℕ) : ℝ) * vbin)) := by
    simp only [U, ↓reduceIte]
    rw [orchard_void_prob d (hBhi_meas _) M (hBhi_sub _), hBhi_vol]
  have hU_prob_succ : ∀ j : Fin N, j.1 ≠ 0 →
      (orchardLaw d).real (U j) =
        (1 - Real.exp (-(d : ℝ) * vbin)) *
          Real.exp (-(d : ℝ) * (volume.real A + ((N - 1 : ℕ) : ℝ) * vbin)) := by
    intro j h0
    simp only [U, h0, ↓reduceIte]
    have hdisj_j : Disjoint (L j) (Bhi j) := by
      unfold Bhi
      rw [Set.disjoint_union_right, Set.disjoint_union_right]
      refine ⟨⟨(hdisj_AL j).symm, Set.disjoint_iUnion₂_right.mpr fun k hk => ?_⟩,
        Set.disjoint_iUnion₂_right.mpr fun k _ => hdisj_LR j k⟩
      have hjk : j.1 < k.1 := (Finset.mem_filter.mp hk).2
      exact hdisj_LL j k (by intro hEq; subst hEq; omega)
    rw [orchard_diff_void_prob d (hL j).1 (hBhi_meas j) hdisj_j M (hL j).2.2 (hBhi_sub j),
      (hL j).2.1, hBhi_vol j]
  calc (orchardLaw d).real (VisEvent r s θ)
      ≤ (orchardLaw d).real (⋃ j ∈ (Finset.univ : Finset (Fin N)), U j) :=
          measureReal_mono hvis_sub (measure_ne_top _ _)
    _ ≤ ∑ j : Fin N, (orchardLaw d).real (U j) := measureReal_biUnion_finset_le _ _
    _ = (orchardLaw d).real (U ⟨0, hN⟩) +
          ∑ j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), (orchardLaw d).real (U j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    _ = (1 + ((N - 1 : ℕ) : ℝ) * (1 - Real.exp (-(d : ℝ) * vbin))) *
          Real.exp (-(d : ℝ) * (volume.real A + ((N - 1 : ℕ) : ℝ) * vbin)) := by
        rw [hU_prob_zero]
        have hcongr : ∑ j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), (orchardLaw d).real (U j) =
            ∑ _j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N),
              (1 - Real.exp (-(d : ℝ) * vbin)) *
                Real.exp (-(d : ℝ) * (volume.real A + ((N - 1 : ℕ) : ℝ) * vbin)) := by
          refine Finset.sum_congr rfl fun j hj => hU_prob_succ j ?_
          intro h0
          exact (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! #### Pointwise limit at fixed `θ ∈ (0, π / 2)` -/

private lemma tendsto_scaled_arcsin (d : ℝ≥0) (hd : 0 < d) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun r : ℝ => (d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)
      (𝓝[>] 0) (𝓝 t) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : Tendsto (fun r : ℝ => r / (t / ((d : ℝ) * r))) (𝓝[>] 0) (𝓝 0) := by
    have hEq : (fun r : ℝ => r / (t / ((d : ℝ) * r))) =ᶠ[𝓝[>] 0] (fun r : ℝ => (d : ℝ) / t * r ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      field_simp [hr.ne', ht.ne', hd'.ne']
    rw [tendsto_congr' hEq]
    have hcont : Continuous (fun r : ℝ => (d : ℝ) / t * r ^ 2) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r / (t / ((d : ℝ) * r)) < 1 / 2 :=
    hq.eventually (Iio_mem_nhds (by norm_num))
  have hlow : ∀ᶠ r : ℝ in 𝓝[>] 0,
      t ≤ (d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, h1] with r (hr : 0 < r) hr1
    set s := t / ((d : ℝ) * r)
    have hs : 0 < s := div_pos ht (mul_pos hd' hr)
    have harc := le_arcsin_of_nonneg (div_nonneg hr.le hs.le) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left harc hd'.le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg s)
    have hEq : (d : ℝ) * (r / s) * s ^ 2 = t := by
      dsimp [s]; field_simp [hr.ne', hd'.ne', ht.ne']
    linarith
  have hhi : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2 ≤
        t / Real.sqrt (1 - (r / (t / ((d : ℝ) * r))) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, h1] with r (hr : 0 < r) hr1
    set s := t / ((d : ℝ) * r)
    have hs : 0 < s := div_pos ht (mul_pos hd' hr)
    have harc := arcsin_le_div_sqrt (div_nonneg hr.le hs.le) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left harc hd'.le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg s)
    have hEq : (d : ℝ) * ((r / s) / Real.sqrt (1 - (r / s) ^ 2)) * s ^ 2 =
        t / Real.sqrt (1 - (r / s) ^ 2) := by
      dsimp [s]; field_simp [hr.ne', hd'.ne', ht.ne']
    linarith
  have hhi_tend : Tendsto (fun r : ℝ => t / Real.sqrt (1 - (r / (t / ((d : ℝ) * r))) ^ 2))
      (𝓝[>] 0) (𝓝 t) := by
    have hden : Tendsto (fun r : ℝ => Real.sqrt (1 - (r / (t / ((d : ℝ) * r))) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have hsub : Tendsto (fun r : ℝ => 1 - (r / (t / ((d : ℝ) * r))) ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have h0 : Tendsto (fun r : ℝ => 1 - (r / (t / ((d : ℝ) * r))) ^ 2) (𝓝[>] 0) (𝓝 (1 - 0 ^ 2)) :=
          tendsto_const_nhds.sub (hq.pow 2)
        have h1 : (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
        rwa [h1] at h0
      have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsub
      rwa [Real.sqrt_one] at hsqrt
    have hdiv := (tendsto_const_nhds (x := t)).div hden one_ne_zero
    rwa [div_one] at hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_tend hlow hhi

private lemma tendsto_fullRegion_intensity (d : ℝ≥0) (hd : 0 < d) (t θ ε : ℝ)
    (ht : 0 < t) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    Tendsto (fun r : ℝ => (d : ℝ) * volume.real (fullRegion r (t / ((d : ℝ) * r)) θ ε))
      (𝓝[>] 0) (𝓝 ((1 - 2 * ε) * t)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsmall := eventually_smallParams d hd t θ ε ht hθ0 hθ1 hε0 hε4
  have harc_tend := tendsto_scaled_arcsin d hd t ht
  have hq : Tendsto (fun r : ℝ => r / (ε * (t / ((d : ℝ) * r)))) (𝓝[>] 0) (𝓝 0) := by
    have hEq : (fun r : ℝ => r / (ε * (t / ((d : ℝ) * r)))) =ᶠ[𝓝[>] 0]
        (fun r : ℝ => (d : ℝ) / (ε * t) * r ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      field_simp [hr.ne', hε0.ne', ht.ne', hd'.ne']
    rw [tendsto_congr' hEq]
    have hcont : Continuous (fun r : ℝ => (d : ℝ) / (ε * t) * r ^ 2) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have hlow_ev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      2 * (1 - 2 * ε) * t - (1 - 2 * ε) * ((d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2) ≤
        (d : ℝ) * volume.real (fullRegion r (t / ((d : ℝ) * r)) θ ε) := by
    filter_upwards [hsmall] with r hr
    have hF := fullRegion_meas_and_vol hr
    have hmul := mul_le_mul_of_nonneg_left hF.2.1 d.coe_nonneg
    have hdrs : (d : ℝ) * r * (t / ((d : ℝ) * r)) = t :=
      mul_div_cancel₀ t (mul_pos hd' hr.hr).ne'
    calc 2 * (1 - 2 * ε) * t - (1 - 2 * ε) * ((d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)
        = 2 * (1 - 2 * ε) * ((d : ℝ) * r * (t / ((d : ℝ) * r))) -
            (1 - 2 * ε) * ((d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2) := by
          rw [hdrs]
      _ = (d : ℝ) * (2 * (1 - 2 * ε) * r * (t / ((d : ℝ) * r)) -
            (1 - 2 * ε) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2) := by ring
      _ ≤ _ := hmul
  have hhi_ev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (d : ℝ) * volume.real (fullRegion r (t / ((d : ℝ) * r)) θ ε) ≤
        2 * (1 - 2 * ε) * t / Real.sqrt (1 - (r / (ε * (t / ((d : ℝ) * r)))) ^ 2) -
          (1 - 2 * ε) * ((d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2) := by
    filter_upwards [hsmall] with r hr
    have hF := fullRegion_meas_and_vol hr
    have hmul := mul_le_mul_of_nonneg_left hF.2.2.1 d.coe_nonneg
    have hdrs : (d : ℝ) * r * (t / ((d : ℝ) * r)) = t :=
      mul_div_cancel₀ t (mul_pos hd' hr.hr).ne'
    calc (d : ℝ) * volume.real (fullRegion r (t / ((d : ℝ) * r)) θ ε)
        ≤ (d : ℝ) * (2 * (1 - 2 * ε) * r * (t / ((d : ℝ) * r)) /
              Real.sqrt (1 - (r / (ε * (t / ((d : ℝ) * r)))) ^ 2) -
            (1 - 2 * ε) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2) := hmul
      _ = 2 * (1 - 2 * ε) * ((d : ℝ) * r * (t / ((d : ℝ) * r))) /
              Real.sqrt (1 - (r / (ε * (t / ((d : ℝ) * r)))) ^ 2) -
            (1 - 2 * ε) * ((d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2) := by ring
      _ = 2 * (1 - 2 * ε) * t / Real.sqrt (1 - (r / (ε * (t / ((d : ℝ) * r)))) ^ 2) -
            (1 - 2 * ε) * ((d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2) := by
          rw [hdrs]
  have hlow_t : Tendsto (fun r : ℝ =>
      2 * (1 - 2 * ε) * t - (1 - 2 * ε) * ((d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2))
      (𝓝[>] 0) (𝓝 ((1 - 2 * ε) * t)) := by
    have h1 := (tendsto_const_nhds (x := 2 * (1 - 2 * ε) * t)).sub (harc_tend.const_mul (1 - 2 * ε))
    convert h1 using 1
    ring
  have hhi_t : Tendsto (fun r : ℝ =>
      2 * (1 - 2 * ε) * t / Real.sqrt (1 - (r / (ε * (t / ((d : ℝ) * r)))) ^ 2) -
        (1 - 2 * ε) * ((d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2))
      (𝓝[>] 0) (𝓝 ((1 - 2 * ε) * t)) := by
    have hden : Tendsto (fun r : ℝ => Real.sqrt (1 - (r / (ε * (t / ((d : ℝ) * r)))) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have hsub : Tendsto (fun r : ℝ => 1 - (r / (ε * (t / ((d : ℝ) * r)))) ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have h0 : Tendsto (fun r : ℝ => 1 - (r / (ε * (t / ((d : ℝ) * r)))) ^ 2) (𝓝[>] 0) (𝓝 (1 - 0 ^ 2)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub (hq.pow 2)
        have h1 : (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
        rwa [h1] at h0
      have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsub
      rwa [Real.sqrt_one] at hsqrt
    have h1 := ((tendsto_const_nhds (x := 2 * (1 - 2 * ε) * t)).div hden one_ne_zero).sub
      (harc_tend.const_mul (1 - 2 * ε))
    have h1' : Tendsto (fun r : ℝ =>
        2 * (1 - 2 * ε) * t / Real.sqrt (1 - (r / (ε * (t / ((d : ℝ) * r)))) ^ 2) -
          (1 - 2 * ε) * ((d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2))
        (𝓝[>] 0) (𝓝 (2 * (1 - 2 * ε) * t / 1 - (1 - 2 * ε) * t)) :=
      h1.congr fun _ => rfl
    rwa [show 2 * (1 - 2 * ε) * t / 1 - (1 - 2 * ε) * t = (1 - 2 * ε) * t by ring] at h1'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hhi_t hlow_ev hhi_ev

private lemma tendsto_N_one_sub_exp (τ : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - Real.exp (-τ / (N : ℝ)))) atTop (𝓝 τ) := by
  have hderiv : HasDerivAt (fun x : ℝ => Real.exp (-τ * x)) (-τ) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => -τ * x) (-τ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-τ)
    have h2 := h1.exp
    simpa using h2
  have hslope : Tendsto (fun x : ℝ => (Real.exp (-τ * x) - 1) / x) (𝓝[≠] 0) (𝓝 (-τ)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine hs.congr fun x => ?_
    simp [slope_def_field]
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  have hcomp := (hslope.comp hinv).neg
  have hEq : (fun N : ℕ => -((Real.exp (-τ * (N : ℝ)⁻¹) - 1) / (N : ℝ)⁻¹)) =
      (fun N : ℕ => (N : ℝ) * (1 - Real.exp (-τ / (N : ℝ)))) := by
    ext N
    rw [div_inv_eq_mul, show -τ / (N : ℝ) = -τ * (N : ℝ)⁻¹ from div_eq_mul_inv _ _]
    ring
  have hcomp' : Tendsto (fun N : ℕ => -((Real.exp (-τ * (N : ℝ)⁻¹) - 1) / (N : ℝ)⁻¹)) atTop (𝓝 (-(-τ))) :=
    hcomp
  rw [hEq, neg_neg] at hcomp'
  exact hcomp'

private lemma tendsto_visProb_pointwise (d : ℝ≥0) (hd : 0 < d) (t θ : ℝ)
    (ht : 0 < t) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    Tendsto (fun r : ℝ => (orchardLaw d).real (VisEvent r (t / ((d : ℝ) * r)) θ))
      (𝓝[>] 0) (𝓝 ((1 + t) * Real.exp (-2 * t))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let L_eps (ε : ℝ) : ℝ := (1 + (1 - 2 * ε) * t) * Real.exp (-2 * (1 - 2 * ε) * t) - 8 * ε * t
  let U_eps (ε : ℝ) : ℝ := (1 + (1 - 2 * ε) * t) * Real.exp (-2 * (1 - 2 * ε) * t)
  have hL_cont : Continuous L_eps := by unfold L_eps; fun_prop
  have hU_cont : Continuous U_eps := by unfold U_eps; fun_prop
  have hL0 : L_eps 0 = (1 + t) * Real.exp (-2 * t) := by simp [L_eps]
  have hU0 : U_eps 0 = (1 + t) * Real.exp (-2 * t) := by simp [U_eps]
  have hε_low : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 + t) * Real.exp (-2 * t) - δ / 2 < L_eps ε :=
    (tendsto_nhdsWithin_of_tendsto_nhds (hL_cont.tendsto 0)).eventually
      (Ioi_mem_nhds (show (1 + t) * Real.exp (-2 * t) - δ / 2 < L_eps 0 by rw [hL0]; linarith))
  have hε_hi : ∀ᶠ ε : ℝ in 𝓝[>] 0, U_eps ε < (1 + t) * Real.exp (-2 * t) + δ / 2 :=
    (tendsto_nhdsWithin_of_tendsto_nhds (hU_cont.tendsto 0)).eventually
      (Iio_mem_nhds (show U_eps 0 < (1 + t) * Real.exp (-2 * t) + δ / 2 by rw [hU0]; linarith))
  have hε_small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / 4 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (Iio_mem_nhds (by norm_num))
  have hε_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε0, hε4, hεL, hεU⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      (1 + t) * Real.exp (-2 * t) - δ / 2 < L_eps ε ∧
      U_eps ε < (1 + t) * Real.exp (-2 * t) + δ / 2 := by
    have hcomb := hε_pos.and (hε_small.and (hε_low.and hε_hi))
    obtain ⟨ε, h1, h2, h3, h4⟩ := hcomb.exists
    exact ⟨ε, h1, h2, h3, h4⟩
  set τ : ℝ := (1 - 2 * ε) * t
  let lowN (N : ℕ) : ℝ := (1 + (N : ℝ) * (1 - Real.exp (-τ / (N : ℝ)))) * Real.exp (-2 * τ) - 8 * ε * t
  let hiN (N : ℕ) : ℝ :=
    (1 + ((N - 1 : ℕ) : ℝ) * (1 - Real.exp (-τ / (N : ℝ)))) *
      Real.exp (-2 * τ + τ / (N : ℝ))
  have hlowN_tend : Tendsto lowN atTop (𝓝 (L_eps ε)) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_N_one_sub_exp τ)).mul_const
      (Real.exp (-2 * τ))).sub_const (8 * ε * t)
    convert h1 using 1
    simp only [L_eps, τ]; ring
  have hhiN_tend : Tendsto hiN atTop (𝓝 (U_eps ε)) := by
    have hsub1 : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ) * (1 - Real.exp (-τ / (N : ℝ)))) atTop (𝓝 τ) := by
      have hEq : (fun N : ℕ => ((N - 1 : ℕ) : ℝ) * (1 - Real.exp (-τ / (N : ℝ)))) =ᶠ[atTop]
          (fun N : ℕ => (N : ℝ) * (1 - Real.exp (-τ / (N : ℝ))) - (1 - Real.exp (-τ / (N : ℝ)))) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        rw [Nat.cast_sub hN, Nat.cast_one]; ring
      rw [tendsto_congr' hEq]
      have hterm0 : Tendsto (fun N : ℕ => 1 - Real.exp (-τ / (N : ℝ))) atTop (𝓝 0) := by
        have hdiv0 : Tendsto (fun N : ℕ => -τ / (N : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (-τ)
        have hexp1 : Tendsto (fun N : ℕ => Real.exp (-τ / (N : ℝ))) atTop (𝓝 1) := by
          have := (Real.continuous_exp.tendsto 0).comp hdiv0
          rwa [Real.exp_zero] at this
        have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp1
        rwa [sub_self] at hsub
      have hsub := (tendsto_N_one_sub_exp τ).sub hterm0
      rwa [sub_zero] at hsub
    have hexp_t : Tendsto (fun N : ℕ => Real.exp (-2 * τ + τ / (N : ℝ))) atTop (𝓝 (Real.exp (-2 * τ))) := by
      have hdiv0 : Tendsto (fun N : ℕ => τ / (N : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul τ
      have hadd : Tendsto (fun N : ℕ => -2 * τ + τ / (N : ℝ)) atTop (𝓝 (-2 * τ)) := by
        have := (tendsto_const_nhds (x := -2 * τ)).add hdiv0
        rwa [add_zero] at this
      exact (Real.continuous_exp.tendsto (-2 * τ)).comp hadd
    have hprod := ((tendsto_const_nhds (x := (1 : ℝ))).add hsub1).mul hexp_t
    convert hprod using 1
    simp only [U_eps, τ]; ring
  have hN_low_ev : ∀ᶠ N : ℕ in atTop, (1 + t) * Real.exp (-2 * t) - δ < lowN N :=
    hlowN_tend.eventually (Ioi_mem_nhds (by linarith))
  have hN_hi_ev : ∀ᶠ N : ℕ in atTop, hiN N < (1 + t) * Real.exp (-2 * t) + δ :=
    hhiN_tend.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN_pos, hN_low, hN_hi⟩ : ∃ N : ℕ, 0 < N ∧
      (1 + t) * Real.exp (-2 * t) - δ < lowN N ∧ hiN N < (1 + t) * Real.exp (-2 * t) + δ := by
    obtain ⟨N, h1, h2, h3⟩ := ((Filter.eventually_gt_atTop 0).and (hN_low_ev.and hN_hi_ev)).exists
    exact ⟨N, h1, h2, h3⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have harc_t := tendsto_scaled_arcsin d hd t ht
  have hfull_t := tendsto_fullRegion_intensity d hd t θ ε ht hθ0 hθ1 hε0 hε4
  let lowR (r : ℝ) : ℝ :=
    (1 + (N : ℝ) * (1 - Real.exp (-(d : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)))) *
      Real.exp (-(d : ℝ) * (volume.real (fullRegion r (t / ((d : ℝ) * r)) θ ε) +
        (1 - 2 * ε) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)) -
    ((d : ℝ) * (8 * ε * r * (t / ((d : ℝ) * r)) + 32 * r ^ 2))
  let hiR (r : ℝ) : ℝ :=
    (1 + ((N - 1 : ℕ) : ℝ) * (1 - Real.exp (-(d : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)))) *
      Real.exp (-(d : ℝ) * (volume.real (fullRegion r (t / ((d : ℝ) * r)) θ ε) +
        ((N - 1 : ℕ) : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)))
  have hbin_t : Tendsto (fun r : ℝ =>
      (d : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2))
      (𝓝[>] 0) (𝓝 (τ / (N : ℝ))) := by
    have hEq : (fun r : ℝ =>
        (d : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)) =
        (fun r : ℝ => ((1 - 2 * ε) / (N : ℝ)) * ((d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)) := by
      ext r; ring
    rw [hEq]
    convert harc_t.const_mul ((1 - 2 * ε) / (N : ℝ)) using 1
    dsimp [τ]; ring
  have hlowR_t : Tendsto lowR (𝓝[>] 0) (𝓝 (lowN N)) := by
    have hterm1 : Tendsto (fun r : ℝ =>
        1 + (N : ℝ) * (1 - Real.exp (-(d : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2))))
        (𝓝[>] 0) (𝓝 (1 + (N : ℝ) * (1 - Real.exp (-τ / (N : ℝ))))) := by
      have hneg : Tendsto (fun r : ℝ => -((d : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)))
          (𝓝[>] 0) (𝓝 (-τ / (N : ℝ))) := by
        simpa [neg_div] using hbin_t.neg
      have hexp := (Real.continuous_exp.tendsto _).comp hneg
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (N : ℝ))
      refine h1.congr fun r => ?_
      simp only [Function.comp_apply, neg_mul]
    have hterm2 : Tendsto (fun r : ℝ =>
        Real.exp (-(d : ℝ) * (volume.real (fullRegion r (t / ((d : ℝ) * r)) θ ε) +
          (1 - 2 * ε) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)))
        (𝓝[>] 0) (𝓝 (Real.exp (-2 * τ))) := by
      have hsum : Tendsto (fun r : ℝ =>
          -((d : ℝ) * volume.real (fullRegion r (t / ((d : ℝ) * r)) θ ε) +
            (1 - 2 * ε) * ((d : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)))
          (𝓝[>] 0) (𝓝 (-2 * τ)) := by
        have h1 := (hfull_t.add (harc_t.const_mul (1 - 2 * ε))).neg
        convert h1 using 1
        dsimp [τ]; ring
      refine ((Real.continuous_exp.tendsto _).comp hsum).congr fun r => ?_
      dsimp only [Function.comp_apply]
      congr 1; ring
    have herr_t : Tendsto (fun r : ℝ => (d : ℝ) * (8 * ε * r * (t / ((d : ℝ) * r)) + 32 * r ^ 2))
        (𝓝[>] 0) (𝓝 (8 * ε * t)) := by
      have hEq : (fun r : ℝ => (d : ℝ) * (8 * ε * r * (t / ((d : ℝ) * r)) + 32 * r ^ 2)) =ᶠ[𝓝[>] 0]
          (fun r : ℝ => 8 * ε * t + 32 * (d : ℝ) * r ^ 2) := by
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        have hdrs : (d : ℝ) * r * (t / ((d : ℝ) * r)) = t := mul_div_cancel₀ t (mul_pos hd' hr).ne'
        calc (d : ℝ) * (8 * ε * r * (t / ((d : ℝ) * r)) + 32 * r ^ 2)
            = 8 * ε * ((d : ℝ) * r * (t / ((d : ℝ) * r))) + 32 * (d : ℝ) * r ^ 2 := by ring
          _ = 8 * ε * t + 32 * (d : ℝ) * r ^ 2 := by rw [hdrs]
      rw [tendsto_congr' hEq]
      have hcont : Continuous (fun r : ℝ => 8 * ε * t + 32 * (d : ℝ) * r ^ 2) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    exact (hterm1.mul hterm2).sub herr_t
  have hhiR_t : Tendsto hiR (𝓝[>] 0) (𝓝 (hiN N)) := by
    have hterm1 : Tendsto (fun r : ℝ =>
        1 + ((N - 1 : ℕ) : ℝ) * (1 - Real.exp (-(d : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2))))
        (𝓝[>] 0) (𝓝 (1 + ((N - 1 : ℕ) : ℝ) * (1 - Real.exp (-τ / (N : ℝ))))) := by
      have hneg : Tendsto (fun r : ℝ => -((d : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2)))
          (𝓝[>] 0) (𝓝 (-τ / (N : ℝ))) := by
        simpa [neg_div] using hbin_t.neg
      have hexp := (Real.continuous_exp.tendsto _).comp hneg
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul ((N - 1 : ℕ) : ℝ))
      refine h1.congr fun r => ?_
      simp only [Function.comp_apply, neg_mul]
    have hterm2 : Tendsto (fun r : ℝ =>
        Real.exp (-(d : ℝ) * (volume.real (fullRegion r (t / ((d : ℝ) * r)) θ ε) +
          ((N - 1 : ℕ) : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2))))
        (𝓝[>] 0) (𝓝 (Real.exp (-2 * τ + τ / (N : ℝ)))) := by
      have hsum : Tendsto (fun r : ℝ =>
          -((d : ℝ) * volume.real (fullRegion r (t / ((d : ℝ) * r)) θ ε) +
            ((N - 1 : ℕ) : ℝ) * ((d : ℝ) * ((1 - 2 * ε) / (N : ℝ) * Real.arcsin (r / (t / ((d : ℝ) * r))) * (t / ((d : ℝ) * r)) ^ 2))))
          (𝓝[>] 0) (𝓝 (-2 * τ + τ / (N : ℝ))) := by
        have h1 := (hfull_t.add (hbin_t.const_mul ((N - 1 : ℕ) : ℝ))).neg
        convert h1 using 1
        rw [Nat.cast_sub hN_pos, Nat.cast_one]
        field_simp [hN'.ne']
        dsimp [τ]; ring
      refine ((Real.continuous_exp.tendsto _).comp hsum).congr fun r => ?_
      dsimp only [Function.comp_apply]
      congr 1; ring
    exact hterm1.mul hterm2
  have hsmall := eventually_smallParams d hd t θ ε ht hθ0 hθ1 hε0 hε4
  have hlow_ev := hlowR_t.eventually (Ioi_mem_nhds hN_low)
  have hhi_ev := hhiR_t.eventually (Iio_mem_nhds hN_hi)
  filter_upwards [hsmall, hlow_ev, hhi_ev] with r hr hlo hhi
  have hlb := lower_bound_visProb (d := d) hr hN_pos
  have hub := upper_bound_visProb (d := d) hr hN_pos
  dsimp only [lowR, hiR] at hlo hhi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlo, hhi, hlb, hub]

end OMA.P_mo_334845_R1_H2

/-! ### Section 5: Dominated convergence over `θ ∈ (0, π / 2)` -/

open OMA.S_mo_334845 OMA.P_mo_334845_R1_H2 MeasureTheory Filter Set Topology in
open scoped ENNReal NNReal in
theorem OMA.solution : OMA.R_mo_334845_R1.H2 := by
  intro d hd
  dsimp only
  intro t ht
  have hlim_int :
      Tendsto (fun r : ℝ => ∫ θ in Ioo 0 (Real.pi / 2),
          (orchardLaw d).real (VisEvent r (t / ((d : ℝ) * r)) θ))
        (𝓝[>] 0) (𝓝 (∫ _θ in Ioo 0 (Real.pi / 2), (1 + t) * Real.exp (-2 * t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact (measurable_visProb d r (t / ((d : ℝ) * r)) hr).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r _
      exact Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq
          (by rw [Measure.real, measure_univ, ENNReal.toReal_one])
    · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => ?_
      exact tendsto_visProb_pointwise d hd t θ ht hθ.1 hθ.2
  have hconst_int :
      (∫ _θ in Ioo 0 (Real.pi / 2), (1 + t) * Real.exp (-2 * t)) =
        (Real.pi / 2) * ((1 + t) * Real.exp (-2 * t)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  rw [hconst_int] at hlim_int
  have hmul := hlim_int.const_mul ((2 / Real.pi) * t)
  have hlim_eq :
      (2 / Real.pi) * t * ((Real.pi / 2) * ((1 + t) * Real.exp (-2 * t))) =
        t * (1 + t) * Real.exp (-2 * t) := by
    field_simp [Real.pi_ne_zero]
  rw [hlim_eq] at hmul
  exact hmul


