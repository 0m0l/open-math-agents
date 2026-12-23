import OMAStatements.S_mo_256596
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open scoped InnerProductSpace
open OMA.S_mo_256596

theorem OMA.solution : type_of% @OMA.S_mo_256596.main := by
  constructor
  · intro g _ _ m n ρV ρW hV_lie hW_lie hV_skew hW_skew
    constructor
    · intro x y
      ext ⟨i, j⟩ ⟨i', j'⟩
      simp only [leibnizMatrix, hV_lie, hW_lie, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_prod_type]
      have hterm : ∀ (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ),
          (∑ k : Fin m, ∑ l : Fin n,
            ((if j = l then A₁ i k else 0) + (if i = k then B₁ j l else 0)) *
            ((if l = j' then A₂ k i' else 0) + (if k = i' then B₂ l j' else 0))) =
          (if j = j' then ∑ k : Fin m, A₁ i k * A₂ k i' else 0) +
          A₁ i i' * B₂ j j' + B₁ j j' * A₂ i i' +
          (if i = i' then ∑ l : Fin n, B₁ j l * B₂ l j' else 0) := by
        intro A₁ A₂ B₁ B₂
        have hexpand : ∀ k l,
            ((if j = l then A₁ i k else 0) + (if i = k then B₁ j l else 0)) *
            ((if l = j' then A₂ k i' else 0) + (if k = i' then B₂ l j' else 0)) =
            (if j = l then A₁ i k else 0) * (if l = j' then A₂ k i' else 0) +
            (if j = l then A₁ i k else 0) * (if k = i' then B₂ l j' else 0) +
            (if i = k then B₁ j l else 0) * (if l = j' then A₂ k i' else 0) +
            (if i = k then B₁ j l else 0) * (if k = i' then B₂ l j' else 0) := fun _ _ => by ring
        simp_rw [hexpand, Finset.sum_add_distrib]
        have s1 : (∑ k : Fin m, ∑ l : Fin n,
            (if j = l then A₁ i k else 0) * (if l = j' then A₂ k i' else 0)) =
            if j = j' then ∑ k : Fin m, A₁ i k * A₂ k i' else 0 := by
          by_cases hj : j = j'
          · subst hj
            rw [if_pos rfl]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj; simp [hlj.symm]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · rw [if_neg hj]
            refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
            by_cases h1 : j = l
            · subst h1; simp [hj]
            · simp [h1]
        have s2 : (∑ k : Fin m, ∑ l : Fin n,
            (if j = l then A₁ i k else 0) * (if k = i' then B₂ l j' else 0)) =
            A₁ i i' * B₂ j j' := by
          rw [Finset.sum_eq_single i']
          · rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj; simp [hlj.symm]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro k _ hki; refine Finset.sum_eq_zero fun l _ => by simp [hki]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have s3 : (∑ k : Fin m, ∑ l : Fin n,
            (if i = k then B₁ j l else 0) * (if l = j' then A₂ k i' else 0)) =
            B₁ j j' * A₂ i i' := by
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j']
            · simp
            · intro l _ hlj; simp [hlj]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro k _ hki; refine Finset.sum_eq_zero fun l _ => by simp [hki.symm]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have s4 : (∑ k : Fin m, ∑ l : Fin n,
            (if i = k then B₁ j l else 0) * (if k = i' then B₂ l j' else 0)) =
            if i = i' then ∑ l : Fin n, B₁ j l * B₂ l j' else 0 := by
          by_cases hi : i = i'
          · subst hi
            rw [if_pos rfl, Finset.sum_eq_single i]
            · refine Finset.sum_congr rfl fun l _ => by simp
            · intro k _ hki; refine Finset.sum_eq_zero fun l _ => by simp [hki]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · rw [if_neg hi]
            refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
            by_cases h1 : i = k
            · subst h1; simp [hi]
            · simp [h1]
        rw [s1, s2, s3, s4]
      rw [hterm (ρV x) (ρV y) (ρW x) (ρW y), hterm (ρV y) (ρV x) (ρW y) (ρW x)]
      split_ifs <;> ring
    · intro x f₁ f₂
      let M := leibnizMatrix (ρV x) (ρW x)
      have hM_skew : ∀ p q : Fin m × Fin n, star (M q p) = -M p q := by
        rintro ⟨i, j⟩ ⟨i', j'⟩
        dsimp only [M, leibnizMatrix]
        rw [star_add]
        have h1 : star (if j' = j then ρV x i' i else 0) = -(if j = j' then ρV x i i' else 0) := by
          by_cases hj : j = j'
          · subst hj; simp [hV_skew]
          · have hj' : j' ≠ j := fun h => hj h.symm
            simp [hj, hj']
        have h2 : star (if i' = i then ρW x j' j else 0) = -(if i = i' then ρW x j j' else 0) := by
          by_cases hi : i = i'
          · subst hi; simp [hW_skew]
          · have hi' : i' ≠ i := fun h => hi h.symm
            simp [hi, hi']
        rw [h1, h2]
        ring
      change ∑ p : Fin m × Fin n, star ((M.mulVec f₁) p) * f₂ p +
        ∑ p : Fin m × Fin n, star (f₁ p) * (M.mulVec f₂) p = 0
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun p q => star (M p q) * star (f₁ q) * f₂ p)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [hM_skew p q]
      ring
  · intro g _ _ V _ _ _ ρ hskew U hU
    refine ⟨?_, Submodule.inf_orthogonal_eq_bot U, U.isCompl_orthogonal.codisjoint.eq_top⟩
    intro x v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    have h1 := hskew x u v
    have h2 : ⟪ρ x u, v⟫_ℂ = 0 := hv (ρ x u) (hU x u hu)
    rw [h2, zero_add] at h1
    exact h1
