import OMAReductions.R_RamanujanTau_ramanujan_petersson_R2_H2_R1
import Mathlib

open PowerSeries PowerSeries.WithPiTopology

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R2_H2_R1.H1 := by
  have hmul : Multipliable fun n : ℕ+ ↦ ((1 - X ^ (n : ℕ)) ^ 24 : PowerSeries ℤ) :=
    multipliable_pnat_iff_multipliable_succ (f := fun n : ℕ ↦ ((1 - X ^ n) ^ 24 : PowerSeries ℤ))
      |>.mpr ((multipliable_one_sub_X_pow ℤ).pow 24)
  have key : ∀ s : Finset ℕ+,
      coeff 1 (∏ n ∈ s, ((1 - X ^ (n : ℕ)) ^ 24 : PowerSeries ℤ)) =
        if 1 ∈ s then -24 else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, coeff_one_mul, ih, coeff_one_pow]
      rcases eq_or_ne a 1 with rfl | h
      · simp [ha, coeff_one]
      · have h' : (a : ℕ) ≠ 1 := by simpa using h
        simp [coeff_one, coeff_X_pow, h.symm, h'.symm]
  have t2 : RamanujanTau.τ 2 = -24 := by
    obtain ⟨i, hi⟩ := by
      simpa using ((continuous_coeff ℤ 1).tendsto _).comp hmul.hasProd
    have h2 := hi (insert 1 i) (Finset.subset_insert _ _)
    rw [key] at h2
    simp only [Finset.mem_insert_self, if_pos] at h2
    simp [RamanujanTau.τ, RamanujanTau.Δ, show (2 : ℕ) = 1 + 1 from rfl, coeff_succ_X_mul, ← h2]
  intro p _ hp2
  subst hp2
  rw [t2]
  norm_num
