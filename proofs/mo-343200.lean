import OMAStatements.S_mo_343200
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_343200.main := by
  intro A _ _ d r c u integral h hr hpos hu hsum
  let P : ℚ[X] := ∑ j ∈ Finset.range (d + 1),
    C (integral (u * c ^ j) / (j.factorial : ℚ)) * X ^ j
  have hev : ∀ n : ℕ, P.eval (n : ℚ) =
      integral (∑ j ∈ Finset.range (d + 1), ((n : ℚ) ^ j / j.factorial) • (u * c ^ j)) := by
    intro n
    simp only [P, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_smul,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcoeff : P.coeff d = integral (u * c ^ d) / (d.factorial : ℚ) := by
    simp only [P, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hd; simp at hd
  have hP : P ≠ 0 := by
    intro h0
    have := hcoeff
    rw [h0, coeff_zero, hu] at this
    have hr' : (0 : ℚ) < r := by exact_mod_cast hr
    have : (r : ℚ) * integral (c ^ d) / (d.factorial : ℚ) = 0 := this.symm
    have hf : (0 : ℚ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    have : 0 < (r : ℚ) * integral (c ^ d) / (d.factorial : ℚ) := by positivity
    linarith
  have hfin : Set.Finite {n : ℕ | P.eval (n : ℚ) = 0} := by
    apply Set.Finite.of_finite_image (f := fun n : ℕ => (n : ℚ))
    · apply (P.roots.toFinset.finite_toSet).subset
      rintro x ⟨n, hn, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
      exact hn
    · intro a _ b _ hab; simp only at hab; exact_mod_cast hab
  obtain ⟨N0, hN0⟩ := hfin.bddAbove
  refine ⟨N0 + 1, fun n hn h0 => ?_⟩
  rw [hsum, ← hev] at h0
  have := hN0 h0
  omega
