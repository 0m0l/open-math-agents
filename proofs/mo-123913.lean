import OMAStatements.S_mo_123913
import Mathlib

namespace OMA_H_S
open OMA.S_mo_123913

theorem chi_points (k : ℕ) : chi (.points k) = k := by simp [chi, cells]
theorem chi_sum (x y : Space) : chi (.sum x y) = chi x + chi y := by
  simp [chi, cells]; ring
theorem chi_prod (x y : Space) : chi (.prod x y) = chi x * chi y := by
  simp [chi, cells]; ring
theorem chi_scalar (a : ℤ) : chi (scalar a) = a := by
  cases a with
  | ofNat n => simp [scalar, chi, cells]
  | negSucc n => simp [scalar, chi, cells, Int.negSucc_eq]; ring
theorem chi_locus : ∀ (ds : List ℤ) (i : ℕ), chi (locus ds i) = elem ds i
  | [], i => by
    simp only [locus, elem, chi_points]; split <;> simp
  | _ :: _, 0 => by simp [locus, elem, chi_points]
  | d :: ds, i+1 => by
    simp only [locus, elem, chi_sum, chi_prod, chi_scalar, chi_locus ds]
theorem chi_unionN (f : ℕ → Space) (k : ℕ) : chi (unionN f k) = ∑ i ∈ Finset.range k, chi (f i) := by
  induction k with
  | zero => simp [unionN, chi_points]
  | succ k ih => simp [unionN, chi_sum, ih, Finset.sum_range_succ]
end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_123913.main := by
  intro ds P
  induction P with
  | const a =>
    intro n
    simp only [OMA.S_mo_123913.build, OMA.S_mo_123913.coeff]
    split <;> simp [OMA_H_S.chi_scalar, OMA_H_S.chi_points]
  | chern i =>
    intro n
    simp only [OMA.S_mo_123913.build, OMA.S_mo_123913.coeff]
    split <;> simp [OMA_H_S.chi_locus, OMA_H_S.chi_points]
  | plus x y hx hy =>
    intro n
    simp only [OMA.S_mo_123913.build, OMA.S_mo_123913.coeff, OMA_H_S.chi_sum, hx, hy]
  | times x y hx hy =>
    intro n
    simp only [OMA.S_mo_123913.build, OMA.S_mo_123913.coeff, OMA_H_S.chi_unionN, OMA_H_S.chi_prod, hx, hy]
