import OMAStatements.S_mo_407006

namespace OMA.R_mo_407006_R1

open OMA.S_mo_407006 (Disk IsRMap)

-- Credit: @bigdegenenergy
/-- On the real unit interval `[-1,1]`, a small-fibre map has a consistent
orientation on all ordered pairs separated by more than the fibre bound. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ < 2 →
    ∀ f : Set.Icc (-1 : ℝ) 1 → ℝ, Continuous f →
      (∀ x y, f x = f y → dist x y ≤ δ) →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x y : Set.Icc (-1 : ℝ) 1,
        δ < (y : ℝ) - (x : ℝ) → c * f x < c * f y

/-- The remaining disk dimensions, where the interval order is unavailable. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ f : Disk n → EuclideanSpace ℝ (Fin n), IsRMap δ f →
      ∃ H : unitInterval × Disk n → EuclideanSpace ℝ (Fin n),
        Continuous H ∧ (∀ x, H (0, x) = f x) ∧
        (∀ t : unitInterval, IsRMap ε (fun x => H (t, x))) ∧
        Function.Injective (fun x => H (1, x))

/-- The sign cannot change along the segment from an ordered pair to the
pair of endpoints: the separation is an affine function on this segment. -/
theorem interval_orientation : H1 := by
  intro δ hδ hδ₂ f hf hsmall
  let l : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  let r : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  have ne_of_gap (x y : Set.Icc (-1 : ℝ) 1) (h : δ < (y : ℝ) - (x : ℝ)) :
      f x ≠ f y := by
    intro he
    have hd := hsmall x y he
    change dist (x : ℝ) (y : ℝ) ≤ δ at hd
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith)] at hd
    linarith
  have hlr : f l ≠ f r := ne_of_gap l r (by change δ < 1 - (-1); linarith)
  have oriented (c : ℝ) (hc : c ≠ 0) (hend : c * f l < c * f r)
      (x y : Set.Icc (-1 : ℝ) 1) (hxy : δ < (y : ℝ) - (x : ℝ)) :
      c * f x < c * f y := by
    let A (t : unitInterval) : Set.Icc (-1 : ℝ) 1 :=
      ⟨(1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (-1), by
        constructor
        · have h := mul_nonneg (unitInterval.one_minus_nonneg t) (show 0 ≤ (x : ℝ) + 1 by linarith [x.2.1])
          nlinarith
        · have h := mul_nonneg (unitInterval.one_minus_nonneg t) (show 0 ≤ 1 - (x : ℝ) by linarith [x.2.2])
          linarith [unitInterval.nonneg t]⟩
    let B (t : unitInterval) : Set.Icc (-1 : ℝ) 1 :=
      ⟨(1 - (t : ℝ)) * (y : ℝ) + (t : ℝ) * 1, by
        constructor
        · have h := mul_nonneg (unitInterval.one_minus_nonneg t) (show 0 ≤ (y : ℝ) + 1 by linarith [y.2.1])
          linarith [unitInterval.nonneg t]
        · have h := mul_nonneg (unitInterval.one_minus_nonneg t) (show 0 ≤ 1 - (y : ℝ) by linarith [y.2.2])
          linarith⟩
    have hA : Continuous A := by
      apply Continuous.subtype_mk
      change Continuous (fun t : unitInterval => (1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (-1))
      fun_prop
    have hB : Continuous B := by
      apply Continuous.subtype_mk
      change Continuous (fun t : unitInterval => (1 - (t : ℝ)) * (y : ℝ) + (t : ℝ) * 1)
      fun_prop
    let D (t : unitInterval) := c * f (B t) - c * f (A t)
    have hD : Continuous D :=
      (continuous_const.mul (hf.comp hB)).sub (continuous_const.mul (hf.comp hA))
    have h0 : D 0 = c * f y - c * f x := by
      have ha : A 0 = x := Subtype.ext (by simp [A])
      have hb : B 0 = y := Subtype.ext (by simp [B])
      simp [D, ha, hb]
    have h1 : D 1 = c * f r - c * f l := by
      have ha : A 1 = l := Subtype.ext (by simp [A, l])
      have hb : B 1 = r := Subtype.ext (by simp [B, r])
      simp [D, ha, hb]
    by_contra! hn
    have hmem : (0 : ℝ) ∈ Set.Icc (D 0) (D 1) := by
      constructor <;> linarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hD hmem
    have gap : δ < (B t : ℝ) - (A t : ℝ) := by
      change δ < ((1 - (t : ℝ)) * (y : ℝ) + (t : ℝ) * 1) -
        ((1 - (t : ℝ)) * (x : ℝ) + (t : ℝ) * (-1))
      rcases (unitInterval.nonneg t).eq_or_lt with hz | hp
      · rw [← hz]; simpa using hxy
      · have hpos := mul_pos hp (sub_pos.mpr hδ₂)
        have hnon := mul_nonneg (unitInterval.one_minus_nonneg t) (sub_nonneg.mpr hxy.le)
        linarith
    change c * f (B t) - c * f (A t) = 0 at ht
    exact ne_of_gap (A t) (B t) gap
      ((mul_left_cancel₀ hc) (by linarith))
  rcases hlr.lt_or_gt with hp | hn
  · exact ⟨1, one_ne_zero, oriented 1 one_ne_zero (by simpa using hp)⟩
  · exact ⟨-1, by norm_num, oriented (-1) (by norm_num) (by linarith)⟩

private theorem disk_one (h : H1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ f : Disk 1 → EuclideanSpace ℝ (Fin 1), IsRMap δ f →
        ∃ H : unitInterval × Disk 1 → EuclideanSpace ℝ (Fin 1),
          Continuous H ∧ (∀ x, H (0, x) = f x) ∧
          (∀ t : unitInterval, IsRMap ε (fun x => H (t, x))) ∧
          Function.Injective (fun x => H (1, x)) := by
  let δ := min 1 (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (by linarith)
  have hδ₂ : δ < 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro f hf
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv with
      norm_map' := by
        intro x
        change ‖x default‖ = ‖x‖
        rw [PiLp.norm_eq_of_L2, Fintype.sum_unique, Real.sqrt_sq_eq_abs, abs_norm] }
  let P (x : Disk 1) : Set.Icc (-1 : ℝ) 1 :=
    ⟨e x.val, by
      apply abs_le.mp
      rw [← Real.norm_eq_abs, e.norm_map]
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩
  let Q (x : Set.Icc (-1 : ℝ) 1) : Disk 1 :=
    ⟨e.symm x.val, by
      rw [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map, Real.norm_eq_abs]
      exact abs_le.mpr x.property⟩
  have hP : Continuous P := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hQ : Continuous Q := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hQP (x : Disk 1) : Q (P x) = x := Subtype.ext (e.symm_apply_apply x.val)
  have hdP (x y : Disk 1) : dist (P x) (P y) = dist x y := e.isometry.dist_eq _ _
  let g (x : Set.Icc (-1 : ℝ) 1) := e (f (Q x))
  have hg : Continuous g := e.continuous.comp (hf.1.comp hQ)
  have small (x y : Set.Icc (-1 : ℝ) 1) (he : g x = g y) : dist x y ≤ δ := by
    have he' : f (Q x) = f (Q y) := e.injective he
    have hd : dist (Q x) (Q y) = dist x y := e.symm.isometry.dist_eq _ _
    rw [← hd]
    exact (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
      (show Q x ∈ f ⁻¹' {f (Q x)} from rfl)
      (show Q y ∈ f ⁻¹' {f (Q x)} from he'.symm)).trans (hf.2 _)
  obtain ⟨c, hc, hor⟩ := h δ hδ.le hδ₂ g hg small
  let G (p : unitInterval × Disk 1) : ℝ :=
    (1 - (p.1 : ℝ)) * (c * g (P p.2)) + (p.1 : ℝ) * (P p.2 : ℝ)
  have hG : Continuous G := by
    have ht : Continuous (fun p : unitInterval × Disk 1 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun p : unitInterval × Disk 1 => (P p.2 : ℝ)) :=
      continuous_subtype_val.comp (hP.comp continuous_snd)
    exact (continuous_const.sub ht).mul (continuous_const.mul (hg.comp (hP.comp continuous_snd))) |>.add (ht.mul hx)
  let H (p : unitInterval × Disk 1) := e.symm (c⁻¹ * G p)
  have hH : Continuous H := e.symm.continuous.comp (continuous_const.mul hG)
  have eqG (t : unitInterval) (x y : Disk 1) (he : H (t, x) = H (t, y)) :
      G (t, x) = G (t, y) := mul_left_cancel₀ (inv_ne_zero hc) (e.symm.injective he)
  have ord (t : unitInterval) (x y : Disk 1)
      (hd : δ < (P y : ℝ) - (P x : ℝ)) : G (t, x) < G (t, y) := by
    have hg' := hor (P x) (P y) hd
    have hx : (P x : ℝ) < (P y : ℝ) := by linarith
    rcases (unitInterval.nonneg t).eq_or_lt with ht | ht
    · simpa [G, ← ht] using hg'
    · have hA := mul_le_mul_of_nonneg_left hg'.le (unitInterval.one_minus_nonneg t)
      have hB := mul_lt_mul_of_pos_left hx ht
      exact add_lt_add_of_le_of_lt hA hB
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro x
    simp [H, G, g, hQP, ← mul_assoc, hc]
  · intro t
    refine ⟨hH.comp (continuous_const.prodMk continuous_id), ?_⟩
    intro z
    refine Metric.diam_le_of_forall_dist_le hε.le ?_
    intro x hx y hy
    have he : H (t, x) = H (t, y) :=
      (show H (t, x) = z from hx).trans (show H (t, y) = z from hy).symm
    have he' := eqG t x y he
    apply le_trans _ hδε
    rw [← hdP, Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor
    · exact le_of_not_gt (fun hh => (ord t x y (by linarith)).ne he')
    · exact le_of_not_gt (fun hh => (ord t y x hh).ne he'.symm)
  · intro x y he
    have he' := eqG 1 x y he
    have hv : (P x : ℝ) = (P y : ℝ) := by simpa [G] using he'
    rw [← hQP x, ← hQP y]
    exact congrArg Q (Subtype.ext hv)

theorem main : H1 → H2 → type_of% @OMA.S_mo_407006.main := by
  intro h1 h2 n ε hε
  cases n with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro f hf
    have hs : Subsingleton (Disk 0) := by infer_instance
    refine ⟨fun p => f p.2, hf.1.comp continuous_snd, fun _ => rfl, ?_, ?_⟩
    · intro t
      refine ⟨hf.1, fun z => Metric.diam_le_of_forall_dist_le hε.le ?_⟩
      intro x hx y hy
      rw [hs.elim x y, dist_self]
      exact hε.le
    · intro x y _
      exact hs.elim x y
  | succ n =>
    cases n with
    | zero => exact disk_one h1 ε hε
    | succ n => exact h2 (n + 2) (by omega) ε hε

end OMA.R_mo_407006_R1
