import OMAStatements.S_mo_215592

-- Adapted from the Apache-2.0 open batch PR #187111 by xor2k.

namespace OMA.Mo215592

open Set Metric
open scoped ENNReal

private abbrev V := Fin 3 → ℝ

/-- The two halves of the nonnegative octant cut by the plane through the diagonal. -/
private def cone (upper : Bool) : Set V :=
  {p | (∀ i, 0 ≤ p i) ∧
    if upper then 2 * p 2 ≤ p 0 + p 1 else p 0 + p 1 ≤ 2 * p 2}

private lemma mem_cone_true (p : V) :
    p ∈ cone true ↔ (∀ i, 0 ≤ p i) ∧ 2 * p 2 ≤ p 0 + p 1 := Iff.rfl

private lemma mem_cone_false (p : V) :
    p ∈ cone false ↔ (∀ i, 0 ≤ p i) ∧ p 0 + p 1 ≤ 2 * p 2 := Iff.rfl

private lemma nonneg_coord {b : Bool} (p : cone b) (i : Fin 3) : 0 ≤ p.1 i :=
  p.2.1 i

private def vertex (b : Bool) : cone b :=
  ⟨0, by cases b <;> simp [cone]⟩

private lemma cone_closed (b : Bool) : IsClosed (cone b) := by
  have h : IsClosed {p : V | ∀ i, 0 ≤ p i} := by
    rw [show {p : V | ∀ i, 0 ≤ p i} = ⋂ i : Fin 3, {p : V | 0 ≤ p i} by ext; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  cases b
  · exact h.inter (isClosed_le ((continuous_apply 0).add (continuous_apply 1))
      (continuous_const.mul (continuous_apply 2)))
  · exact h.inter (isClosed_le (continuous_const.mul (continuous_apply 2))
      ((continuous_apply 0).add (continuous_apply 1)))

private lemma cone_convex (b : Bool) : Convex ℝ (cone b) := by
  intro p hp q hq a c ha hc _
  have h : ∀ i, 0 ≤ (a • p + c • q) i := fun i =>
    add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hc (hq.1 i))
  cases b
  · refine ⟨h, ?_⟩
    have hp' := (mem_cone_false p).mp hp |>.2
    have hq' := (mem_cone_false q).mp hq |>.2
    change a * p 0 + c * q 0 + (a * p 1 + c * q 1) ≤ 2 * (a * p 2 + c * q 2)
    nlinarith [mul_le_mul_of_nonneg_left hp' ha, mul_le_mul_of_nonneg_left hq' hc]
  · refine ⟨h, ?_⟩
    have hp' := (mem_cone_true p).mp hp |>.2
    have hq' := (mem_cone_true q).mp hq |>.2
    change 2 * (a * p 2 + c * q 2) ≤ a * p 0 + c * q 0 + (a * p 1 + c * q 1)
    nlinarith [mul_le_mul_of_nonneg_left hp' ha, mul_le_mul_of_nonneg_left hq' hc]

private theorem convex_length {M : Type*} [MetricSpace M] (s : Set V)
    (hs : Convex ℝ s) (e : s ≃ᵢ M) : OMA.S_mo_215592.IsLengthSpace M := by
  intro x y ε hε
  let p := e.symm x
  let q := e.symm y
  let segment (t : unitInterval) : s :=
    ⟨AffineMap.lineMap p.1 q.1 (t : ℝ), hs.lineMap_mem p.2 q.2 t.2⟩
  have hseg : LipschitzWith (nndist p q) segment := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (AffineMap.lineMap p.1 q.1 (a : ℝ)) (AffineMap.lineMap p.1 q.1 (b : ℝ)) ≤ _
    exact (lipschitzWith_lineMap p.1 q.1).dist_le_mul (a : ℝ) (b : ℝ)
  have hγ : LipschitzWith (nndist x y) (e ∘ segment) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Function.comp_apply, Function.comp_apply, e.dist_eq]
    simpa only [p, q, e.symm.nndist_eq] using hseg.dist_le_mul a b
  refine ⟨e ∘ segment, hγ.continuous, ?_, ?_, ?_⟩
  · have hp : segment 0 = p := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
    simp [hp, p]
  · have hq : segment 1 = q := Subtype.ext (AffineMap.lineMap_apply_one _ _)
    simp [hq, q]
  have huv : eVariationOn (fun t : unitInterval => (t : ℝ)) univ ≤ 1 := by
    calc
      _ ≤ eVariationOn (id : ℝ → ℝ) (Icc 0 1) :=
        eVariationOn.comp_le_of_monotoneOn id (fun t : unitInterval => (t : ℝ))
          (fun _ _ _ _ h => h) (fun t _ => t.2)
      _ = 1 := by rw [eVariationOn_id_Icc]; norm_num
  calc
    _ ≤ (nndist x y : ℝ≥0∞) * eVariationOn (fun t : unitInterval => (t : ℝ)) univ := by
      exact hγ.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ id univ)
    _ ≤ (nndist x y : ℝ≥0∞) * 1 := by gcongr
    _ ≤ ENNReal.ofReal (dist x y + ε) := by
      rw [mul_one, ENNReal.coe_nnreal_eq, ← dist_nndist]
      exact ENNReal.ofReal_mono (le_add_of_nonneg_right hε.le)

private lemma mem_ball_iff {b : Bool} (p : cone b) {r : ℝ} (hr : 0 ≤ r) :
    p ∈ closedBall (vertex b) r ↔ ∀ i, p.1 i ≤ r := by
  change dist p.1 (0 : V) ≤ r ↔ _
  rw [dist_pi_le_iff hr]
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
  simp only [abs_of_nonneg (nonneg_coord p _)]

private def reflectBall (b : Bool) (r : ℝ) (hr : 0 ≤ r) :
    closedBall (vertex b) r → closedBall (vertex (!b)) r := by
  intro p
  have hp := (mem_ball_iff p.1 hr).mp p.2
  let q : V := fun i => r - p.1.1 i
  have hq : q ∈ cone (!b) := by
    have hnonneg : ∀ i, 0 ≤ q i := fun i => sub_nonneg.mpr (hp i)
    cases b
    · have h := ((mem_cone_false p.1.1).mp p.1.2).2
      exact (mem_cone_true q).mpr ⟨hnonneg, by dsimp [q]; linarith⟩
    · have h := ((mem_cone_true p.1.1).mp p.1.2).2
      exact (mem_cone_false q).mpr ⟨hnonneg, by dsimp [q]; linarith⟩
  exact ⟨⟨q, hq⟩, (mem_ball_iff ⟨q, hq⟩ hr).mpr fun i =>
    sub_le_self _ (nonneg_coord p.1 i)⟩

private theorem ball_equiv (r : ℝ) (hr : 0 ≤ r) :
    Nonempty (closedBall (vertex true) r ≃ᵢ closedBall (vertex false) r) := by
  refine ⟨IsometryEquiv.mk' (reflectBall true r hr) (reflectBall false r hr) ?_ ?_⟩
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    ext i
    change r - (r - p.1.1 i) = p.1.1 i
    ring
  · apply Isometry.of_dist_eq
    intro p q
    exact dist_sub_left (fun _ : Fin 3 => r) p.1.1 q.1.1

/-- Comparison of the distances to every sufficiently distant point. -/
private def precedes {M : Type*} [MetricSpace M] (p q : M) : Prop :=
  ∃ R : ℝ, ∀ w : M, R ≤ dist p w → dist q w ≤ dist p w

private lemma add_diagonal_mem {b : Bool} (p : cone b) {t : ℝ} (ht : 0 ≤ t) :
    (fun i => p.1 i + t) ∈ cone b := by
  have hnonneg : ∀ i, 0 ≤ p.1 i + t := fun i => add_nonneg (nonneg_coord p i) ht
  cases b
  · have h := ((mem_cone_false p.1).mp p.2).2
    exact (mem_cone_false _).mpr ⟨hnonneg, by linarith⟩
  · have h := ((mem_cone_true p.1).mp p.2).2
    exact (mem_cone_true _).mpr ⟨hnonneg, by linarith⟩

private lemma coord_dist_le (p q : V) (i : Fin 3) :
    |p i - q i| ≤ dist p q := by
  simpa only [Real.dist_eq] using (dist_pi_le_iff dist_nonneg).mp
    (le_refl (dist p q)) i

private lemma precedes_iff {b : Bool} (p q : cone b) :
    precedes p q ↔ ∀ i, p.1 i ≤ q.1 i := by
  constructor
  · rintro ⟨R, hR⟩ i
    let t := max R 0
    have ht : 0 ≤ t := le_max_right _ _
    let w : cone b := ⟨fun j => p.1 j + t, add_diagonal_mem p ht⟩
    have hdist : dist p w = t := by
      change dist p.1 w.1 = t
      apply le_antisymm
      · apply (dist_pi_le_iff ht).mpr
        intro j
        rw [Real.dist_eq]
        change |p.1 j - (p.1 j + t)| ≤ t
        rw [show p.1 j - (p.1 j + t) = -t by ring, abs_neg, abs_of_nonneg ht]
      · have h := coord_dist_le w.1 p.1 i
        rw [dist_comm w.1 p.1] at h
        change |p.1 i + t - p.1 i| ≤ dist p.1 w.1 at h
        rwa [add_sub_cancel_left, abs_of_nonneg ht] at h
    have h := hR w (hdist ▸ le_max_left R 0)
    rw [hdist] at h
    have hi := (le_abs_self (w.1 i - q.1 i)).trans (coord_dist_le w.1 q.1 i)
    rw [dist_comm w.1 q.1] at hi
    change p.1 i + t - q.1 i ≤ dist q w at hi
    linarith
  · intro hpq
    refine ⟨dist q.1 (0 : V), fun w hw => ?_⟩
    change dist q.1 0 ≤ dist p.1 w.1 at hw
    change dist q.1 w.1 ≤ dist p.1 w.1
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [Real.dist_eq, abs_sub_le_iff]
    have hq := (le_abs_self (q.1 i - (0 : V) i)).trans (coord_dist_le q.1 0 i)
    have hp := (le_abs_self (w.1 i - p.1 i)).trans (coord_dist_le w.1 p.1 i)
    rw [dist_comm w.1 p.1] at hp
    simp only [Pi.zero_apply, sub_zero] at hq
    exact ⟨by linarith [nonneg_coord w i], by linarith [hpq i]⟩

private lemma precedes_map {M N : Type*} [MetricSpace M] [MetricSpace N]
    (e : M ≃ᵢ N) {p q : M} (hpq : precedes p q) : precedes (e p) (e q) := by
  obtain ⟨R, hR⟩ := hpq
  refine ⟨R, ?_⟩
  intro w hw
  obtain ⟨v, rfl⟩ := e.surjective w
  simpa only [e.dist_eq] using hR v (by simpa only [e.dist_eq] using hw)

private def spike (i : Fin 3) (t : ℝ) : V :=
  fun j => if j = i then t else 0

private def axisX : cone true :=
  ⟨spike 0 1, (mem_cone_true _).mpr ⟨fun i => by
    by_cases h : i = 0 <;> simp [spike, h], by norm_num [spike, Fin.ext_iff]⟩⟩

private def axisY : cone true :=
  ⟨spike 1 1, (mem_cone_true _).mpr ⟨fun i => by
    by_cases h : i = 1 <;> simp [spike, h], by norm_num [spike, Fin.ext_iff]⟩⟩

private lemma axisX_ne : axisX ≠ vertex true := by
  intro h
  have h' := congrArg (fun p : cone true => p.1 0) h
  norm_num [axisX, vertex, spike] at h'

private lemma axisY_ne : axisY ≠ vertex true := by
  intro h
  have h' := congrArg (fun p : cone true => p.1 1) h
  norm_num [axisY, vertex, spike] at h'

private lemma common_lower_true (p : cone true) (hx : precedes p axisX)
    (hy : precedes p axisY) : p = vertex true := by
  have hx' := (precedes_iff _ _).mp hx
  have hy' := (precedes_iff _ _).mp hy
  apply Subtype.ext
  funext i
  change p.1 i = 0
  by_cases hi : i = 0
  · subst i
    have h := hy' 0
    norm_num [axisY, spike, Fin.ext_iff] at h
    exact le_antisymm h (nonneg_coord p 0)
  · have h := hx' i
    simp [axisX, spike, hi] at h
    exact le_antisymm h (nonneg_coord p i)

private lemma third_pos (p : cone false) (hp : p ≠ vertex false) : 0 < p.1 2 := by
  by_contra! h
  have hcone := ((mem_cone_false p.1).mp p.2).2
  have hx := nonneg_coord p 0
  have hy := nonneg_coord p 1
  have hz := nonneg_coord p 2
  apply hp
  apply Subtype.ext
  funext i
  change p.1 i = 0
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> linarith

private lemma common_lower_false (p q : cone false) (hp : p ≠ vertex false)
    (hq : q ≠ vertex false) :
    ∃ w : cone false, w ≠ vertex false ∧ precedes w p ∧ precedes w q := by
  let t := min (p.1 2) (q.1 2)
  have ht : 0 < t := lt_min (third_pos p hp) (third_pos q hq)
  have hn : ∀ i, 0 ≤ spike 2 t i := fun i => by
    by_cases h : i = 2 <;> simp [spike, h, ht.le]
  let w : cone false :=
    ⟨spike 2 t, (mem_cone_false _).mpr ⟨hn, by norm_num [spike, Fin.ext_iff]; linarith⟩⟩
  refine ⟨w, ?_, (precedes_iff _ _).mpr ?_, (precedes_iff _ _).mpr ?_⟩
  · intro h
    have h' := congrArg (fun a : cone false => a.1 2) h
    exact ht.ne' (by simpa [w, spike, vertex] using h')
  · intro i
    by_cases hi : i = 2
    · subst i
      simp [w, spike, t]
    · simpa only [w, spike, if_neg hi] using nonneg_coord p i
  · intro i
    by_cases hi : i = 2
    · subst i
      simp [w, spike, t]
    · simpa only [w, spike, if_neg hi] using nonneg_coord q i

private theorem not_isometric : ¬ Nonempty (cone true ≃ᵢ cone false) := by
  rintro ⟨e⟩
  have hv : e (vertex true) = vertex false := by
    have ht : precedes (vertex true) (e.symm (vertex false)) :=
      (precedes_iff _ _).mpr fun i => nonneg_coord _ i
    have he := (precedes_iff _ _).mp (precedes_map e ht)
    apply Subtype.ext
    funext i
    have hi := he i
    rw [e.apply_symm_apply] at hi
    exact le_antisymm hi (nonneg_coord _ i)
  have hx : e axisX ≠ vertex false := fun h => axisX_ne (e.injective (h.trans hv.symm))
  have hy : e axisY ≠ vertex false := fun h => axisY_ne (e.injective (h.trans hv.symm))
  obtain ⟨w, hw, hwp, hwq⟩ := common_lower_false _ _ hx hy
  have hxp := precedes_map e.symm hwp
  have hyq := precedes_map e.symm hwq
  rw [e.symm_apply_apply] at hxp hyq
  exact hw (by rw [← hv, ← common_lower_true (e.symm w) hxp hyq, e.apply_symm_apply])

private def liftIso (M : Type*) [MetricSpace M] : M ≃ᵢ ULift M :=
  ⟨Equiv.ulift.symm, Isometry.of_dist_eq fun _ _ => rfl⟩

private lemma proper_lift (M : Type*) [MetricSpace M] [ProperSpace M] :
    ProperSpace (ULift M) where
  isCompact_closedBall x r := by
    rw [← show liftIso M x.down = x from ULift.up_down x, ← (liftIso M).image_closedBall]
    exact (isCompact_closedBall x.down r).image (liftIso M).continuous

private def liftBall (b : Bool) (r : ℝ) :
    closedBall (vertex b) r ≃ᵢ closedBall (ULift.up (vertex b)) r :=
  IsometryEquiv.mk' (fun p => ⟨ULift.up p.1, p.2⟩)
    (fun p => ⟨p.1.down, p.2⟩) (fun p => Subtype.ext (ULift.up_down p.1))
    (Isometry.of_dist_eq fun _ _ => rfl)

end OMA.Mo215592

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215592.main) := by
  open OMA.Mo215592 in
  intro h
  let : ProperSpace (cone true) := ProperSpace.of_isClosed (cone_closed true)
  let : ProperSpace (cone false) := ProperSpace.of_isClosed (cone_closed false)
  let : ProperSpace (ULift (cone true)) := proper_lift (cone true)
  let : ProperSpace (ULift (cone false)) := proper_lift (cone false)
  have hb (r : ℝ) (hr : 0 < r) :
      Nonempty (Metric.closedBall (ULift.up (vertex true)) r ≃ᵢ
        Metric.closedBall (ULift.up (vertex false)) r) :=
    (ball_equiv r hr.le).map fun f => (liftBall true r).symm.trans (f.trans (liftBall false r))
  obtain ⟨e⟩ := h (ULift (cone true)) (ULift (cone false))
    (ULift.up (vertex true)) (ULift.up (vertex false))
    (convex_length _ (cone_convex true) (liftIso _))
    (convex_length _ (cone_convex false) (liftIso _)) hb
  exact not_isometric ⟨(liftIso _).trans (e.trans (liftIso _).symm)⟩
