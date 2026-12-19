import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step Erdos151.erdos_151.R2.H2.R1.H2.R1.H2.R1.H2: equality in the triangle inequality for `det`.

Write `t_p = ∏ j, A (p j) j ≥ 0` and `s_p = sign p ∈ {1, -1}`, so `det A = ∑ s_p t_p` and
`perm A = ∑ t_p`. If `det A ≥ 0` then `perm A - det A = ∑ (1 - s_p) t_p = 0` is a sum of nonnegative
terms, so `s_p = 1` whenever `t_p > 0`; if `det A < 0` then `perm A + det A = ∑ (1 + s_p) t_p = 0`
and `s_p = -1` whenever `t_p > 0`.
-/

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro K _ _ A hA hdet
  have ht : ∀ p : Equiv.Perm K, 0 ≤ ∏ j, A (p j) j :=
    fun p => Finset.prod_nonneg (fun j _ => hA _ _)
  have hdet' : A.det = ∑ p : Equiv.Perm K, ((Equiv.Perm.sign p : ℤˣ) : ℤ) * ∏ j, A (p j) j := by
    rw [Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul, Int.cast_id]
  have hperm : A.permanent = ∑ p : Equiv.Perm K, ∏ j, A (p j) j := rfl
  have hval : ∀ p : Equiv.Perm K, ((Equiv.Perm.sign p : ℤˣ) : ℤ) = 1 ∧ Equiv.Perm.sign p = 1 ∨
      ((Equiv.Perm.sign p : ℤˣ) : ℤ) = -1 ∧ Equiv.Perm.sign p = -1 := by
    intro p
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · exact Or.inl ⟨by rw [h]; rfl, h⟩
    · exact Or.inr ⟨by rw [h]; rfl, h⟩
  rcases le_or_gt 0 A.det with hpos | hneg
  · refine ⟨1, fun p hp => ?_⟩
    rw [abs_of_nonneg hpos, hdet', hperm] at hdet
    have hsum : ∑ q : Equiv.Perm K, (1 - ((Equiv.Perm.sign q : ℤˣ) : ℤ)) * ∏ j, A (q j) j = 0 := by
      have e : ∑ q : Equiv.Perm K, (1 - ((Equiv.Perm.sign q : ℤˣ) : ℤ)) * ∏ j, A (q j) j =
          ∑ q : Equiv.Perm K, ∏ j, A (q j) j -
            ∑ q : Equiv.Perm K, ((Equiv.Perm.sign q : ℤˣ) : ℤ) * ∏ j, A (q j) j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        ring
      rw [e, hdet]
      ring
    have hnn : ∀ q ∈ (Finset.univ : Finset (Equiv.Perm K)),
        0 ≤ (1 - ((Equiv.Perm.sign q : ℤˣ) : ℤ)) * ∏ j, A (q j) j := by
      intro q _
      rcases hval q with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [ht q]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum p (Finset.mem_univ p)
    rcases hval p with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · rw [h1] at h0
      nlinarith
  · refine ⟨-1, fun p hp => ?_⟩
    rw [abs_of_neg hneg, hdet', hperm] at hdet
    have hsum : ∑ q : Equiv.Perm K, (1 + ((Equiv.Perm.sign q : ℤˣ) : ℤ)) * ∏ j, A (q j) j = 0 := by
      have e : ∑ q : Equiv.Perm K, (1 + ((Equiv.Perm.sign q : ℤˣ) : ℤ)) * ∏ j, A (q j) j =
          ∑ q : Equiv.Perm K, ∏ j, A (q j) j +
            ∑ q : Equiv.Perm K, ((Equiv.Perm.sign q : ℤˣ) : ℤ) * ∏ j, A (q j) j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        ring
      rw [e, ← hdet]
      ring
    have hnn : ∀ q ∈ (Finset.univ : Finset (Equiv.Perm K)),
        0 ≤ (1 + ((Equiv.Perm.sign q : ℤˣ) : ℤ)) * ∏ j, A (q j) j := by
      intro q _
      rcases hval q with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [ht q]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum p (Finset.mem_univ p)
    rcases hval p with ⟨h1, _⟩ | ⟨_, h⟩
    · rw [h1] at h0
      nlinarith
    · exact h
