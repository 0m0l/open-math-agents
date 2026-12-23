import OMAStatements.S_mo_422457
import Mathlib

namespace OMA.S_mo_422457

private theorem p_disproof :
    ¬ (∀ (p : ℕ) [Fact p.Prime], Odd p →
    ∀ (F : ℤ_[p] → PowerSeries ℤ_[p]),
      (∑ α ∈ Polynomial.nthRootsFinset (p - 1) (1 : ℤ_[p]),
        (F α).subst (PowerSeries.binomialSeries ℤ_[p] α - 1)) ∈
          Ideal.span {(p : PowerSeries ℤ_[p])} →
      ∀ α ∈ Polynomial.nthRootsFinset (p - 1) (1 : ℤ_[p]), ∃ c : ℤ_[p],
        F α - (F (-α)).subst (PowerSeries.binomialSeries ℤ_[p] (-1 : ℤ_[p]) - 1) -
            PowerSeries.C c ∈
          Ideal.span {(p : PowerSeries ℤ_[p])}) := by
  classical
  intro H
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd : Odd 3 := ⟨1, rfl⟩
  let S : PowerSeries ℤ_[3] := PowerSeries.binomialSeries ℤ_[3] (-1 : ℤ_[3]) - 1
  let F : ℤ_[3] → PowerSeries ℤ_[3] := fun α => if α = 1 then S else -PowerSeries.X
  have h1ne : (1 : ℤ_[3]) ≠ (-1 : ℤ_[3]) := by
    intro h
    have h2 : (2 : ℤ_[3]) = 0 := by
      have : (1 : ℤ_[3]) + 1 = 0 := by
        calc (1 : ℤ_[3]) + 1 = -1 + 1 := by rw [← h]
          _ = 0 := neg_add_cancel 1
      simp only [one_add_one_eq_two] at this
      exact this
    exact (by norm_num : (2 : ℤ_[3]) ≠ 0) h2
  have hroots : Polynomial.nthRootsFinset (3 - 1) (1 : ℤ_[3]) = {1, -1} := by
    ext α
    simp only [Polynomial.mem_nthRootsFinset (by norm_num : 0 < 3 - 1),
      Finset.mem_insert, Finset.mem_singleton]
    have hsq : α ^ 2 = 1 ↔ α = 1 ∨ α = -1 := by
      rw [sq_eq_one_iff]
    exact hsq
  have hbin1 : PowerSeries.binomialSeries ℤ_[3] (1 : ℤ_[3]) - 1 = PowerSeries.X := by
    have h1 := PowerSeries.binomialSeries_nat (R := ℤ_[3]) (A := ℤ_[3]) 1
    simp only [Nat.cast_one, pow_one] at h1
    rw [h1]
    ring
  have hS0 : PowerSeries.constantCoeff S = 0 := by
    simp [S]
  have hHasS : PowerSeries.HasSubst S := PowerSeries.HasSubst.of_constantCoeff_zero' hS0
  have hsubstX : ∀ g : PowerSeries ℤ_[3], g.subst PowerSeries.X = g := by
    intro g
    ext n
    simp
  have hsubstNegX : (-PowerSeries.X : PowerSeries ℤ_[3]).subst S = -S := by
    rw [← PowerSeries.coe_substAlgHom (R := ℤ_[3]) hHasS, map_neg]
    have hX : PowerSeries.substAlgHom (R := ℤ_[3]) hHasS PowerSeries.X = S := by
      rw [PowerSeries.coe_substAlgHom (R := ℤ_[3]) hHasS]
      ext n
      rw [PowerSeries.coeff_subst' hHasS]
      rw [finsum_eq_single _ 1]
      · simp
      · intro d hd
        simp [PowerSeries.coeff_X, hd]
    rw [hX]
  have hsum : (∑ α ∈ Polynomial.nthRootsFinset (3 - 1) (1 : ℤ_[3]),
      (F α).subst (PowerSeries.binomialSeries ℤ_[3] α - 1)) ∈
      Ideal.span {(3 : PowerSeries ℤ_[3])} := by
    rw [hroots, Finset.sum_pair h1ne]
    simp only [F, ↓reduceIte, h1ne.symm, hbin1, hsubstX]
    change S + (-PowerSeries.X).subst S ∈ Ideal.span {(3 : PowerSeries ℤ_[3])}
    rw [hsubstNegX, add_neg_cancel]
    exact Ideal.zero_mem _
  have h1mem : (1 : ℤ_[3]) ∈ Polynomial.nthRootsFinset (3 - 1) (1 : ℤ_[3]) := by
    rw [hroots]; simp
  obtain ⟨c, hc⟩ := H 3 hodd F hsum 1 h1mem
  simp only [F, ↓reduceIte, h1ne.symm] at hc
  change S - (-PowerSeries.X).subst S - PowerSeries.C c ∈ Ideal.span {(3 : PowerSeries ℤ_[3])} at hc
  rw [hsubstNegX] at hc
  rw [Ideal.mem_span_singleton] at hc
  obtain ⟨g, hg⟩ := hc
  have hc1 := congrArg (PowerSeries.coeff 1) hg
  simp only [map_sub, map_neg, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte, sub_zero] at hc1
  have hS1 : PowerSeries.coeff 1 S = (-1 : ℤ_[3]) := by
    simp [S]
  rw [hS1] at hc1
  have h3mul : PowerSeries.coeff 1 ((3 : PowerSeries ℤ_[3]) * g) = (3 : ℤ_[3]) * PowerSeries.coeff 1 g := by
    rw [show (3 : PowerSeries ℤ_[3]) = PowerSeries.C (3 : ℤ_[3]) by rw [map_ofNat],
      PowerSeries.coeff_C_mul]
  rw [h3mul] at hc1
  have hmod := congrArg PadicInt.toZMod hc1
  simp only [map_sub, map_neg, map_one, map_mul, map_ofNat] at hmod
  have h3z : (3 : ZMod 3) = 0 := rfl
  have h1z : (-1 : ZMod 3) - - -1 = 1 := by
    have hsub : (-1 : ZMod 3) - - -1 - 1 = -(3 : ZMod 3) := by ring
    rw [h3z, neg_zero] at hsub
    exact sub_eq_zero.mp hsub
  rw [h3z, zero_mul, h1z] at hmod
  exact one_ne_zero hmod

end OMA.S_mo_422457

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422457.main) := OMA.S_mo_422457.p_disproof
