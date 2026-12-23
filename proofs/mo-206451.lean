import OMAStatements.S_mo_206451
import Mathlib

/-!
Take F = z - x y^(n-1) with z = X 0, x = X 1, y = X 2: a graph surface, smooth since dF/dz = 1,
of total degree n, and irreducible because finSuccEquiv sends it to X - C (x y^(n-1)).
The line L = {(0,0,s)} lies on F = 0, and for each a the line {(t a^(n-1), t, a)} lies on F = 0,
meets L at (0,0,a), differs from L, and the map a ↦ line is injective.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_206451.main := by
  intro n hn
  have hdeg : (X 1 * X 2 ^ (n - 1) : MvPolynomial (Fin 3) ℂ).totalDegree = n := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) (pow_ne_zero _ (X_ne_zero _)), totalDegree_X,
      totalDegree_X_pow]
    omega
  refine ⟨X 0 - X 1 * X 2 ^ (n - 1), Set.range (fun t : ℂ => (0 : Fin 3 → ℂ) + t • ![0, 0, 1]),
    fun a => Set.range (fun t : ℂ => ![0, 0, a] + t • ![a ^ (n - 1), 1, 0]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlt : (X 0 : MvPolynomial (Fin 3) ℂ).totalDegree <
        (-(X 1 * X 2 ^ (n - 1) : MvPolynomial (Fin 3) ℂ)).totalDegree := by
      rw [totalDegree_neg, hdeg, totalDegree_X]
      omega
    rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt hlt, totalDegree_neg, hdeg]
  · refine (MulEquiv.irreducible_iff (finSuccEquiv ℂ 2)).1 ?_
    have h0 : finSuccEquiv ℂ 2 (X 0) = Polynomial.X := finSuccEquiv_X_zero
    have h1 : finSuccEquiv ℂ 2 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
    have h2 : finSuccEquiv ℂ 2 (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
    have himg : finSuccEquiv ℂ 2 (X 0 - X 1 * X 2 ^ (n - 1)) =
        Polynomial.X - Polynomial.C (X 0 * X 1 ^ (n - 1)) := by
      rw [map_sub, map_mul, map_pow, h0, h1, h2, Polynomial.C_mul, Polynomial.C_pow]
    rw [himg]
    exact Polynomial.irreducible_X_sub_C _
  · intro p _
    exact ⟨0, by simp⟩
  · refine ⟨0, ![0, 0, 1], ?_, rfl⟩
    intro h
    have := congrFun h 2
    simp at this
  · rintro _ ⟨t, rfl⟩
    simp
  · intro a b h
    have ha : ![0, 0, a] ∈ Set.range (fun t : ℂ => ![0, 0, a] + t • ![a ^ (n - 1), 1, 0]) :=
      ⟨0, by simp⟩
    beta_reduce at h
    rw [h] at ha
    obtain ⟨t, ht⟩ := ha
    have e2 := congrFun ht 2
    simp at e2
    exact e2.symm
  · intro a
    refine ⟨⟨![0, 0, a], ![a ^ (n - 1), 1, 0], ?_, rfl⟩, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h 1
      simp at this
    · intro h
      have hm : ![a ^ (n - 1), 1, a] ∈
          Set.range (fun t : ℂ => ![0, 0, a] + t • ![a ^ (n - 1), 1, 0]) :=
        ⟨1, by ext i; fin_cases i <;> simp⟩
      beta_reduce at h
      rw [h] at hm
      obtain ⟨t, ht⟩ := hm
      have := congrFun ht 1
      simp at this
    · rintro _ ⟨t, rfl⟩
      simp
    · exact ⟨![0, 0, a], ⟨0, by simp⟩, ⟨a, by ext i; fin_cases i <;> simp⟩⟩
