import OMAStatements.S_mo_252637

open Set
open scoped ENNReal

namespace OMA.S_mo_252637

noncomputable section

private theorem circleCover : IsCoveringMap ((↑) : ℝ → Circle) := AddCircle.isCoveringMap_coe 1

private theorem circleDistLe (x y : ℝ) : dist (x : Circle) (y : Circle) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub, Real.norm_eq_abs]
  by_cases h : |x - y| ≤ (1 : ℝ) / 2
  · apply le_of_eq
    apply (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).mpr
    simpa using h
  · have ht := AddCircle.norm_le_half_period 1 (x := ((x - y : ℝ) : Circle))
        (by norm_num : (1 : ℝ) ≠ 0)
    exact (by simpa using ht : ‖((x - y : ℝ) : Circle)‖ ≤ 1 / 2).trans (le_of_lt (lt_of_not_ge h))

private theorem circleDistEq {x y : ℝ} (h : dist x y ≤ 1 / 2) :
    dist (x : Circle) (y : Circle) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub, Real.norm_eq_abs]
  apply (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).mpr
  simpa [Real.dist_eq] using h

private theorem projDistLe (x y : Plane) : dist (projection x) (projection y) ≤ dist x y := by
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
  apply Real.sqrt_le_sqrt
  exact add_le_add (pow_le_pow_left₀ dist_nonneg (circleDistLe x.fst y.fst) 2)
    (pow_le_pow_left₀ dist_nonneg (circleDistLe x.snd y.snd) 2)

private theorem projDistEq {x y : Plane} (h : dist x y ≤ 1 / 2) :
    dist (projection x) (projection y) = dist x y := by
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
  change Real.sqrt (dist (x.fst : Circle) (y.fst : Circle) ^ 2 +
    dist (x.snd : Circle) (y.snd : Circle) ^ 2) = _
  rw [circleDistEq ((WithLp.dist_fst_le x y).trans h),
    circleDistEq ((WithLp.dist_snd_le x y).trans h)]

private theorem projLip : LipschitzWith 1 projection := by
  apply LipschitzWith.of_dist_le_mul
  simpa only [NNReal.coe_one, one_mul] using projDistLe

private theorem circleLiftNear (c : ℝ) (q : Circle) :
    ∃ x : ℝ, (x : Circle) = q ∧ dist x c = dist q (c : Circle) := by
  obtain ⟨r⟩ := q
  refine ⟨r - (round (r - c) : ℤ), ?_, ?_⟩
  · have hn : (((round (r - c) : ℤ) : ℝ) : Circle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round (r - c), by simp [zsmul_eq_mul]⟩
    change ((↑(r - (round (r - c) : ℤ)) : Circle)) = (r : Circle)
    rw [QuotientAddGroup.mk_sub, hn, sub_zero]
  · change dist (r - (round (r - c) : ℤ)) c = dist (r : Circle) (c : Circle)
    rw [Real.dist_eq, dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
    simp only [inv_one, one_mul, mul_one]
    congr 1
    ring

private theorem projectionLiftNear (c : Plane) (q : Torus) :
    ∃ x : Plane, projection x = q ∧ dist x c = dist q (projection c) := by
  obtain ⟨x₁, hx₁, hd₁⟩ := circleLiftNear c.fst q.fst
  obtain ⟨x₂, hx₂, hd₂⟩ := circleLiftNear c.snd q.snd
  refine ⟨WithLp.toLp 2 (x₁, x₂), (WithLp.equiv 2 (Circle × Circle)).injective
    (Prod.ext hx₁ hx₂), ?_⟩
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
  change Real.sqrt (dist x₁ c.fst ^ 2 + dist x₂ c.snd ^ 2) =
    Real.sqrt (dist q.fst (c.fst : Circle) ^ 2 + dist q.snd (c.snd : Circle) ^ 2)
  rw [hd₁, hd₂]

private theorem projectionBalls (c : Plane) :
    Nonempty (Metric.ball c (1 / 4) ≃ᵢ Metric.ball (projection c) (1 / 4)) := by
  let f : Metric.ball c (1 / 4) → Metric.ball (projection c) (1 / 4) :=
    fun x => ⟨projection x, lt_of_le_of_lt (projDistLe x c) x.property⟩
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (projection x) (projection y) = dist (x : Plane) (y : Plane)
    apply projDistEq
    have h := dist_triangle_right (x : Plane) (y : Plane) c
    have hx : dist (x : Plane) c < 1 / 4 := x.property
    have hy : dist (y : Plane) c < 1 / 4 := y.property
    linarith
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, hd⟩ := projectionLiftNear c y
    exact ⟨⟨x, lt_of_eq_of_lt hd y.property⟩, Subtype.ext hx⟩
  exact ⟨⟨Equiv.ofBijective f ⟨hf.injective, hs⟩, hf⟩⟩

private def linearLift (R : ℝ) : C(unitInterval, Plane) where
  toFun t := (-R + (2 * R) * (t : ℝ)) • direction
  continuous_toFun := by fun_prop

/-- A lift with the same endpoints as the straight segment in the plane. -/
private def SameWinding (R : ℝ) (c : C(unitInterval, Torus)) : Prop :=
  ∃ f : C(unitInterval, Plane), (∀ t, projection (f t) = c t) ∧
    f 0 = linearLift R 0 ∧ f 1 = linearLift R 1

private theorem exactLiftEndpoints (R : ℝ) (c : C(unitInterval, Torus))
    (h : (segment R).HomotopicRel c ({0, 1} : Set unitInterval)) :
    SameWinding R c := by
  let fstC : C(Torus, Circle) := ⟨WithLp.fst, WithLp.continuous_fst 2 _ _⟩
  let sndC : C(Torus, Circle) := ⟨WithLp.snd, WithLp.continuous_snd 2 _ _⟩
  let af : C(unitInterval, ℝ) := (⟨WithLp.fst, WithLp.continuous_fst 2 _ _⟩ : C(Plane, ℝ)).comp (linearLift R)
  let ag : C(unitInterval, ℝ) := (⟨WithLp.snd, WithLp.continuous_snd 2 _ _⟩ : C(Plane, ℝ)).comp (linearLift R)
  have hc0 : segment R 0 = c 0 := h.fst_eq_snd (.inl rfl)
  have hcF : (fstC.comp c) 0 = (af 0 : Circle) := by
    exact congrArg fstC hc0.symm
  have hcG : (sndC.comp c) 0 = (ag 0 : Circle) := by
    exact congrArg sndC hc0.symm
  let bf := circleCover.liftPath (fstC.comp c) (af 0) hcF
  let bg := circleCover.liftPath (sndC.comp c) (ag 0) hcG
  have hfa : af = circleCover.liftPath (fstC.comp (segment R)) (af 0) rfl :=
    (circleCover.eq_liftPath_iff' rfl).mpr ⟨rfl, rfl⟩
  have hga : ag = circleCover.liftPath (sndC.comp (segment R)) (ag 0) rfl :=
    (circleCover.eq_liftPath_iff' rfl).mpr ⟨rfl, rfl⟩
  have hfb : af 1 = bf 1 := by
    rw [hfa]
    exact circleCover.liftPath_apply_one_eq_of_homotopicRel (h.comp_continuousMap fstC) (af 0) rfl hcF
  have hgb : ag 1 = bg 1 := by
    rw [hga]
    exact circleCover.liftPath_apply_one_eq_of_homotopicRel (h.comp_continuousMap sndC) (ag 0) rfl hcG
  refine ⟨⟨fun t => WithLp.toLp 2 (bf t, bg t),
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp (bf.continuous.prodMk bg.continuous)⟩, ?_, ?_, ?_⟩
  · intro t
    apply (WithLp.equiv 2 (Circle × Circle)).injective
    exact Prod.ext (congrFun (circleCover.liftPath_lifts (fstC.comp c) (af 0) hcF) t)
      (congrFun (circleCover.liftPath_lifts (sndC.comp c) (ag 0) hcG) t)
  · apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    exact Prod.ext (circleCover.liftPath_zero ..) (circleCover.liftPath_zero ..)
  · apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    exact Prod.ext hfb.symm hgb.symm

set_option maxHeartbeats 1500000 in
private theorem lowerByLift (f : C(unitInterval, Plane)) :
    edist (f 0) (f 1) ≤ eVariationOn (projection ∘ f) univ := by
  have hu := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp hu (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := n + 1
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hsmall : 1 / (N : ℝ) < δ := by
    have hlt : 1 / δ < (N : ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
    apply (div_lt_iff₀ hN).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hlt
  let u (i : ℕ) : unitInterval :=
    ⟨(min i N : ℕ) / (N : ℝ), div_nonneg (by positivity) hN.le,
      (div_le_one hN).mpr (by exact_mod_cast min_le_right i N)⟩
  have hum : Monotone u := by
    intro i j hij
    change (↑(min i N) : ℝ) / ↑N ≤ ↑(min j N) / ↑N
    gcongr
  have hu0 : u 0 = 0 := by ext; simp [u]
  have hu1 : u N = 1 := by
    apply Subtype.ext
    simp [u, ne_of_gt hN]
  calc
    edist (f 0) (f 1) ≤ ∑ i ∈ Finset.range N, edist (f (u i)) (f (u (i + 1))) := by
      simpa only [Function.comp_apply, hu0, hu1] using edist_le_range_sum_edist (f ∘ u) N
    _ = ∑ i ∈ Finset.range N, edist (projection (f (u (i + 1)))) (projection (f (u i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hi'' : i + 1 ≤ N := Nat.succ_le_of_lt hi'
      have hdd : dist (u i) (u (i + 1)) < δ := by
        change |(↑(min i N) : ℝ) / ↑N - ↑(min (i + 1) N) / ↑N| < δ
        rw [min_eq_left hi'.le, min_eq_left hi'', ← sub_div]
        push_cast
        rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, abs_div, abs_neg, abs_one, abs_of_pos hN]
        exact hsmall
      rw [edist_comm (projection (f (u (i + 1)))) (projection (f (u i))),
        edist_dist, edist_dist, projDistEq ((hδ' hdd).le)]
    _ ≤ eVariationOn (projection ∘ f) univ :=
      eVariationOn.sum_le (f := projection ∘ f) hum (fun _ => mem_univ _)

private theorem upperByLine (R : ℝ) (hR : 0 ≤ R) :
    eVariationOn (segment R) univ ≤ edist (linearLift R 0) (linearLift R 1) := by
  have harg : LipschitzWith ⟨2 * R, by positivity⟩
      (fun t : unitInterval => (-R + (2 * R) * (t : ℝ))) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (-R + (2 * R) * (x : ℝ)) (-R + (2 * R) * (y : ℝ)) ≤ _
    rw [Real.dist_eq, show (-R + (2 * R) * (x : ℝ)) - (-R + (2 * R) * (y : ℝ)) =
      (2 * R) * ((x : ℝ) - (y : ℝ)) by ring, abs_mul, abs_of_nonneg (by positivity)]
    rfl
  have hscale : LipschitzWith ‖direction‖₊ (fun t : ℝ => t • direction) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm, dist_eq_norm]
    rfl
  have hvar : eVariationOn (id : unitInterval → unitInterval) univ = 1 := by
    change eVariationOn ((↑) : unitInterval → ℝ) univ = 1
    have hm : MonotoneOn ((↑) : unitInterval → ℝ) univ := fun _ _ _ _ h => h
    have hI : Icc (0 : unitInterval) 1 = univ := by
      ext x
      exact iff_of_true ⟨x.property.1, x.property.2⟩ (mem_univ _)
    have hv := hm.eVariationOn_eq (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval))
    rw [hI, univ_inter] at hv
    change eVariationOn ((↑) : unitInterval → ℝ) univ = ENNReal.ofReal ((1 : ℝ) - 0) at hv
    simpa using hv
  have h := (projLip.comp (hscale.comp harg)).lipschitzOnWith.comp_eVariationOn_le
    (g := id) (s := (univ : Set unitInterval)) (t := (univ : Set unitInterval)) (by simp)
  rw [hvar, mul_one] at h
  change eVariationOn (segment R) univ ≤ _ at h
  apply h.trans_eq
  have he : dist (linearLift R 0) (linearLift R 1) = ‖direction‖ * (2 * R) := by
    change dist ((-R + (2 * R) * 0) • direction) ((-R + (2 * R) * 1) • direction) = _
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    rw [show (-R + 2 * R * 0) - (-R + 2 * R * 1) = -(2 * R) by ring,
      abs_neg, abs_of_nonneg (by positivity), mul_comm]
  let C : NNReal := ⟨2 * R, by positivity⟩
  change ((1 * (‖direction‖₊ * C) : NNReal) : ℝ≥0∞) = edist (linearLift R 0) (linearLift R 1)
  rw [edist_dist, he, ENNReal.ofReal_mul (norm_nonneg _), one_mul, ENNReal.coe_mul]
  change (↑‖direction‖₊ : ℝ≥0∞) * (C : ℝ≥0∞) =
    ENNReal.ofReal (↑‖direction‖₊) * ENNReal.ofReal (C : ℝ)
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

end

end OMA.S_mo_252637

open OMA.S_mo_252637

theorem OMA.solution : type_of% @OMA.S_mo_252637.main := by
  have hline : Function.Injective line := by
    intro t s h
    have h₁ : (↑(t - s) : OMA.S_mo_252637.Circle) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      simpa [line, projection, direction] using congrArg WithLp.fst h
    have h₂ : (↑(t * Real.sqrt 2 - s * Real.sqrt 2) : OMA.S_mo_252637.Circle) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      simpa [line, projection, direction] using congrArg WithLp.snd h
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h₁
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h₂
    simp only [zsmul_eq_mul, mul_one] at hm hn
    by_contra hne
    have hm0 : (m : ℝ) ≠ 0 := by rw [hm]; exact sub_ne_zero.mpr hne
    apply irrational_sqrt_two.ne_rational n m
    apply (eq_div_iff hm0).mpr
    rw [hm, hn]
    ring
  refine ⟨inferInstance, ?_, hline, ?_, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨c, hc, _⟩ := projectionLiftNear (0 : Plane) q
    exact ⟨c, hc ▸ projectionBalls c⟩
  · intro s t h
    have hd : dist (s • direction) (t • direction) = |s - t| * ‖direction‖ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (projDistEq (hd.le.trans h)).trans hd
  · intro R hR
    apply ((segment R).continuous.isClosedEmbedding ?_).isEmbedding
    intro x y hxy
    have h : -R + (2 * R) * (x : ℝ) = -R + (2 * R) * (y : ℝ) := hline hxy
    have hmul : (2 * R) * (x : ℝ) = (2 * R) * (y : ℝ) := add_left_cancel h
    exact Subtype.ext (mul_left_cancel₀ (by positivity : (2 * R : ℝ) ≠ 0) hmul)
  · intro R hR c hHomotopy
    obtain ⟨f, hf, h0, h1⟩ := exactLiftEndpoints R c hHomotopy
    refine (upperByLine R hR.le).trans ?_
    rw [← h0, ← h1]
    exact (lowerByLift f).trans_eq (eVariationOn.eq_of_eqOn (fun t _ => hf t))
  · rintro ⟨X, _, ⟨e⟩⟩
    let x : X := (e (WithLp.toLp 2 (0, 0))).fst
    let a : WithLp 2 (X × ℝ) := WithLp.toLp 2 (x, 0)
    let b : WithLp 2 (X × ℝ) := WithLp.toLp 2 (x, 2)
    have hbig : (2 : ℝ) ≤ dist a b := by
      simpa [a, b, Real.dist_eq] using (WithLp.dist_snd_le a b)
    have hsmall : ∀ a b : Torus, dist a b < 2 := by
      intro a b
      have h₁ : dist a.fst b.fst ≤ 1 / 2 := by
        rw [dist_eq_norm]
        simpa using AddCircle.norm_le_half_period 1 (x := a.fst - b.fst) (by norm_num : (1 : ℝ) ≠ 0)
      have h₂ : dist a.snd b.snd ≤ 1 / 2 := by
        rw [dist_eq_norm]
        simpa using AddCircle.norm_le_half_period 1 (x := a.snd - b.snd) (by norm_num : (1 : ℝ) ≠ 0)
      rw [WithLp.prod_dist_eq_of_L2]
      apply (Real.sqrt_lt' (by norm_num : 0 < (2 : ℝ))).mpr
      have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
      have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
      nlinarith
    have h := hsmall (e.symm a) (e.symm b)
    rw [e.symm.dist_eq] at h
    exact (not_lt_of_ge hbig) h
