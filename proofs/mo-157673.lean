import OMAStatements.S_mo_157673
import Mathlib

/-!
The statement is false: the box condition |x i| ≤ 2B makes the counted set lie in a fixed finite
set, independent of X, while c X^(n/deg F) is unbounded. Take n = 1, F = X 0, B = 1: the count is
at most the size N of {-2, ..., 2}^1, and for X = max X₀ ((N + 1)/c) the lower bound c X ≥ N + 1
fails.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) := by
  intro h
  obtain ⟨c, C, X₀, hc, _, hX⟩ := h 1 (MvPolynomial.X 0) 1 one_pos
    (by rw [MvPolynomial.totalDegree_X]; norm_num) one_pos
  have hPf : (Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-2 : ℤ) 2)).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  have hle : ∀ Y : ℝ, OMA.S_mo_157673.count (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) Y 1
      ≤ (Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-2 : ℤ) 2)).ncard := by
    intro Y
    unfold OMA.S_mo_157673.count
    apply Set.ncard_le_ncard _ hPf
    intro x hx
    rw [Set.mem_univ_pi]
    intro i
    have h4 := hx.2.2.2 i
    rw [abs_le] at h4
    have a1 : (-2 : ℝ) ≤ x i := by linarith [h4.1]
    have a2 : (x i : ℝ) ≤ 2 := by linarith [h4.2]
    exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
  set N := (Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-2 : ℤ) 2)).ncard
  have key := (hX (max X₀ ((N + 1) / c)) (le_max_left _ _)).1
  rw [MvPolynomial.totalDegree_X] at key
  simp only [Nat.cast_one, div_one, Real.rpow_one] at key
  have hXc : (N + 1 : ℝ) ≤ c * max X₀ ((N + 1) / c) := by
    rw [← div_le_iff₀' hc]
    exact le_max_right _ _
  have hN : (OMA.S_mo_157673.count (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ)
      (max X₀ ((N + 1) / c)) 1 : ℝ) ≤ N := by exact_mod_cast hle _
  linarith
