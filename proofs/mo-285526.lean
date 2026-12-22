import OMAStatements.S_mo_285526
import Mathlib

/-! Keep the strip from fedja's comment on MO 285526, formalized in #79841.
Urysohn's lemma interpolates between its two edges on a finite sample. -/
open MvPolynomial Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285526.main) := by
  classical
  intro h
  have norm1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  specialize h 1 ∅ {C (1/100) - (X (some 0) - X none + C (1/2)) ^ 2,
    X none * (1 - X none)} ∅ (1/10)
  let M : Set (ℝ × EuclideanSpace ℝ (Fin 1)) :=
    {p | 0 ≤ 1/100 - (p.2 0 - p.1 + 1/2) ^ 2 ∧ 0 ≤ p.1 * (1 - p.1)}
  have sub : ∀ p ∈ M, p.1 ∈ Icc (0 : ℝ) 1 := by
    rintro p ⟨_, hp⟩
    constructor <;> nlinarith
  have compact : IsCompact M := by
    apply (isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).of_isClosed_subset
    · change IsClosed ({p : ℝ × EuclideanSpace ℝ (Fin 1) | 0 ≤ 1/100 - (p.2 0 - p.1 + 1/2) ^ 2} ∩
        {p | 0 ≤ p.1 * (1 - p.1)})
      exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop))
    · intro p hp
      refine ⟨sub p hp, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm1, abs_le]
      obtain ⟨hl, hu⟩ := sub p hp
      constructor <;> nlinarith [hp.1]
  simp [-Prod.forall, -Set.mem_Icc, -sub_nonneg, -one_div] at h
  refine (fun sectionExists => ?_) (h (fun p u v => sub p ⟨u, v⟩) compact ?_)
  · obtain ⟨x, hc, hm, hn⟩ := sectionExists
    -- Every global section crosses zero between the endpoints.
    have hx : ContinuousOn (fun t => x t 0) (Icc 0 1) := by fun_prop
    have h0 := (hm 0 (left_mem_Icc.mpr zero_le_one)).1
    have h1 := (hm 1 (right_mem_Icc.mpr zero_le_one)).1
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc zero_le_one hx
      (show (0 : ℝ) ∈ Icc (x 0 0) (x 1 0) from ⟨by nlinarith, by nlinarith⟩)
    have := hn t ht
    change x t 0 = 0 at hz
    rw [norm1, hz] at this
    norm_num at this
  · intro T _
    -- Use the lower edge before the midpoint and the upper edge from it on.
    obtain ⟨g, gl, gr, bounds⟩ := exists_continuous_zero_one_of_isClosed
      ((T.finite_toSet.inter_of_left (Iio (1/2))).isClosed)
      ((T.finite_toSet.inter_of_left (Ici (1/2))).isClosed)
      (disjoint_left.mpr fun _ h₁ h₂ => (mem_Iio.mp h₁.2).not_ge (mem_Ici.mp h₂.2))
    let y (t : ℝ) := t - 1/2 + (2 * g t - 1) / 10
    refine ⟨fun t => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => y t), ?_, ?_, ?_⟩
    · apply Continuous.continuousOn
      apply (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      unfold y
      fun_prop
    · rintro t ⟨ht, ht'⟩
      obtain ⟨hl, hu⟩ := bounds t
      change 0 ≤ 1/100 - (y t - t + 1/2)^2 ∧ 0 ≤ t * (1-t)
      unfold y
      constructor <;> nlinarith
    · intro t ht
      rw [norm1]
      change 1/10 ≤ |y t|
      unfold y
      rcases lt_or_ge t (1/2) with hl | hr
      · rw [show g t = 0 from gl ⟨ht, hl⟩]
        linarith [neg_le_abs (t - 1/2 + (2 * (0:ℝ) - 1) / 10)]
      · rw [show g t = 1 from gr ⟨ht, hr⟩]
        linarith [le_abs_self (t - 1/2 + (2 * (1:ℝ) - 1) / 10)]
