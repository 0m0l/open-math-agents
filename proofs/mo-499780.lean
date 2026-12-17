import OMAStatements.S_mo_499780
import Mathlib
-- Credit: @pankajarm

namespace OMA.X215w7C

open OMA.S_mo_499780

theorem toE_mk (n : ℕ) (p : Sphere n × {a : ℝ // 0 ≤ a}) :
    coneToEuclid n (Quotient.mk (coneSetoid n) p) = p.2.1 • p.1.1 := rfl

theorem dist_mk (n : ℕ) (p q : Sphere n × {a : ℝ // 0 ≤ a}) :
    coneDist n (Quotient.mk (coneSetoid n) p) (Quotient.mk (coneSetoid n) q) =
      coneDistRaw p q := rfl

theorem raw_eq (n : ℕ) (p q : Sphere n × {a : ℝ // 0 ≤ a}) :
    dist (p.2.1 • p.1.1) (q.2.1 • q.1.1) = coneDistRaw p q := by
  obtain ⟨⟨x, hx⟩, ⟨a, ha⟩⟩ := p
  obtain ⟨⟨y, hy⟩, ⟨b, hb⟩⟩ := q
  unfold coneDistRaw
  simp only
  have hi : |@inner ℝ _ _ x y| ≤ 1 := by
    have := abs_real_inner_le_norm x y
    rw [hx, hy, one_mul] at this
    exact this
  rw [Real.cos_arccos (abs_le.1 hi).1 (abs_le.1 hi).2]
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb, hx, hy]
  congr 1
  ring

theorem cone_ok : ∀ n : ℕ, 1 ≤ n →
      Function.Bijective (coneToEuclid n) ∧
      ∀ p q : MetricCone n,
        dist (coneToEuclid n p) (coneToEuclid n q) = coneDist n p q := by
  intro n hn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro P Q
    induction P using Quotient.ind
    induction Q using Quotient.ind
    rename_i p q
    rw [toE_mk, toE_mk]
    intro h
    obtain ⟨⟨x, hx⟩, ⟨a, ha⟩⟩ := p
    obtain ⟨⟨y, hy⟩, ⟨b, hb⟩⟩ := q
    simp only at h
    have hab : a = b := by
      have := congrArg norm h
      rw [norm_smul, norm_smul, hx, hy, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb, mul_one, mul_one] at this
      exact this
    subst hab
    apply Quotient.sound
    by_cases h0 : a = 0
    · exact Or.inr ⟨h0, h0⟩
    · have hxy : x = y := smul_right_injective _ h0 h
      subst hxy
      exact Or.inl rfl
  · intro v
    by_cases hv : v = 0
    · let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he : ‖e‖ = 1 := by simp [e]
      refine ⟨Quotient.mk (coneSetoid n) (⟨e, he⟩, ⟨0, le_refl _⟩), ?_⟩
      rw [toE_mk, hv]; simp
    · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv]
      refine ⟨Quotient.mk (coneSetoid n) (⟨‖v‖⁻¹ • v, hu⟩, ⟨‖v‖, norm_nonneg _⟩), ?_⟩
      rw [toE_mk]
      simp only
      rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
  · intro P Q
    induction P using Quotient.ind
    induction Q using Quotient.ind
    rename_i p q
    rw [toE_mk, toE_mk, dist_mk]
    exact raw_eq n p q

end OMA.X215w7C

theorem OMA.solution : type_of% @OMA.S_mo_499780.main := OMA.X215w7C.cone_ok
