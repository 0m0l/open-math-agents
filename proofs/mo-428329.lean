import OMAStatements.S_mo_428329
import Mathlib

-- Credit: @pankajarm

open Polynomial

namespace OMA.Mo428329Aux

/-- The explicit counterexample. -/
noncomputable def F : ℂ[X] := X ^ 10 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 2

theorem F_natDegree : F.natDegree = 10 := by
  unfold F; compute_degree!

/-- Taylor coefficients of `F` at `β`. -/
noncomputable def tc (β : ℂ) (k : ℕ) : ℂ :=
  β ^ (10 - k) * (Nat.choose 10 k : ℂ) + β ^ (8 - k) * (Nat.choose 8 k : ℂ) +
    β ^ (6 - k) * (Nat.choose 6 k : ℂ) + β ^ (4 - k) * (Nat.choose 4 k : ℂ) +
    β ^ (2 - k) * (Nat.choose 2 k : ℂ)

theorem coeff_shift (c β : ℂ) (k : ℕ) :
    (F.comp (C c * X + C β)).coeff k = tc β k * c ^ k := by
  have : F.comp (C c * X + C β) = (F.comp (X + C β)).comp (C c * X) := by
    rw [comp_assoc]; simp
  rw [this, comp_C_mul_X_coeff]
  congr 1
  simp [F, tc, coeff_X_add_C_pow]

theorem pair (β : ℂ) (k : ℕ) (hk : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) :
    tc β k ≠ 0 ∨ tc β (k + 1) ≠ 0 := by
  by_contra h
  simp only [not_or, not_not] at h
  obtain ⟨h1, h2⟩ := h
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp [tc, Nat.choose] at h1 h2
  · have : (1 : ℂ) = 0 := by
      linear_combination (-99*β^7/4 - 77*β^5/5 - 63*β^3/8 - 503*β/120) * h1 +
        (11*β^8/2 + 22*β^6/5 + 193*β^4/60 + 143*β^2/60 + 1) * h2
    exact one_ne_zero this
  · have : (1 : ℂ) = 0 := by
      linear_combination (-117075*β^5/1894 - 68075*β^3/3788 - 40135*β/7576) * h1 +
        (33450*β^6/947 + 14185*β^4/947 + 11725*β^2/1894 + 1) * h2
    exact one_ne_zero this
  · have : (1 : ℂ) = 0 := by
      linear_combination (-1785*β^3/52 - 343*β/52) * h1 + (1071*β^4/26 + 301*β^2/26 + 1) * h2
    exact one_ne_zero this
  · have : (1 : ℂ) = 0 := by
      linear_combination (-135*β/16) * h1 + (45*β^2/2 + 1) * h2
    exact one_ne_zero this

theorem card_ge (S : Finset ℕ) (h1 : 1 ∈ S ∨ 2 ∈ S) (h3 : 3 ∈ S ∨ 4 ∈ S)
    (h5 : 5 ∈ S ∨ 6 ∈ S) (h7 : 7 ∈ S ∨ 8 ∈ S) : 4 ≤ S.card := by
  rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> rcases h5 with h5 | h5 <;>
    rcases h7 with h7 | h7 <;>
    · refine le_trans (le_of_eq ?_) (Finset.card_le_card (s := {_, _, _, _})
        (Finset.insert_subset h1 (Finset.insert_subset h3 (Finset.insert_subset h5
          (Finset.singleton_subset_iff.mpr h7)))))
      rfl

end OMA.Mo428329Aux

open OMA.Mo428329Aux in
theorem OMA.solution : type_of% @OMA.S_mo_428329.main := by
  intro h
  obtain ⟨g, y, hmon, hdeg, hcard, heq⟩ := h F F_natDegree
  have hint : IsIntegral ℂ[X] y := by
    refine ⟨g.map (algebraMap ℂ ℂ[X]) - C F, ?_, ?_⟩
    · refine (hmon.map _).sub_of_left ?_
      refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_map, degree_eq_natDegree hmon.ne_zero, hdeg]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    · rw [← aeval_def, map_sub, aeval_map_algebraMap, aeval_C, heq, sub_self]
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [aeval_algebraMap_apply] at heq
  have hcomp : g.comp p = F := IsFractionRing.injective ℂ[X] (RatFunc ℂ) heq
  have hpdeg : p.natDegree = 1 := by
    have := congrArg natDegree hcomp
    rw [natDegree_comp, hdeg, F_natDegree] at this
    omega
  obtain ⟨a, b, hp⟩ := exists_eq_X_add_C_of_natDegree_le_one hpdeg.le
  have ha : a ≠ 0 := by
    rintro rfl; rw [hp] at hpdeg; simp at hpdeg
  have hinv : p.comp (C a⁻¹ * X + C (-b * a⁻¹)) = X := by
    rw [hp]
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, add_assoc,
      ← C_add]
    have : a * (-b * a⁻¹) + b = 0 := by field_simp; ring
    rw [this, C_0, add_zero]
  have hg : g = F.comp (C a⁻¹ * X + C (-b * a⁻¹)) := by
    rw [← hcomp, comp_assoc, hinv, comp_X]
  have hco : ∀ k, g.coeff k ≠ 0 ↔ tc (-b * a⁻¹) k ≠ 0 := by
    intro k
    rw [hg, coeff_shift]
    simp [ha]
  have key : ∀ k, (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) →
      k ∈ (Finset.Icc 1 9).filter (fun k => g.coeff k ≠ 0) ∨
        k + 1 ∈ (Finset.Icc 1 9).filter (fun k => g.coeff k ≠ 0) := by
    intro k hk
    have hk9 : 1 ≤ k ∧ k + 1 ≤ 9 := by omega
    simp only [Finset.mem_filter, Finset.mem_Icc, hco]
    rcases pair (-b * a⁻¹) k hk with h | h
    · exact Or.inl ⟨⟨hk9.1, by omega⟩, h⟩
    · exact Or.inr ⟨⟨by omega, hk9.2⟩, h⟩
  have := card_ge _ (key 1 (by omega)) (key 3 (by omega)) (key 5 (by omega)) (key 7 (by omega))
  omega
