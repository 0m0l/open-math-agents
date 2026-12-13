import OMAStatements.S_arxiv_2312_08842
import Mathlib

-- Credit: @Oceanswave
-- Weight the two systems by their respective roots. Opposite ordered pairs
-- contribute one, and the omitted diagonal contributes zero.
open Finset
namespace GaudinSum

private lemma pair (x y : ℂ) (h : x ≠ y) : x/(x-y) + y/(y-x) = 1 := by
  field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm]
  ring

private lemma within {n : ℕ} (u : Fin n → ℂ) (hu : Function.Injective u) :
    2 * (∑ i, ∑ j, u i / (u i - u j)) = (n : ℂ) * (n - 1) := by
  let A := fun i j => u i / (u i - u j)
  change 2 * (∑ i, ∑ j, A i j) = _
  rw [two_mul]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ((1:ℂ) - if j = i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : i=j
      · simp [A,e]
      · simpa [A,Ne.symm e] using pair (u j) (u i) (hu.ne (Ne.symm e))
    _ = (n : ℂ) * (n - 1) := by
      classical
      simp [Finset.sum_sub_distrib]
      ring

theorem solve : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro a b m l s t hs ht hst hs0 hs1 ht0 se te
  dsimp only
  let S := fun i j => s i / (s i - s j)
  let T := fun i j => t i / (t i - t j)
  let U := fun i j => s i / (s i - t j)
  let V := fun j i => t j / (t j - s i)
  have srow (i : Fin a) : (1/2:ℂ) * (s i/(s i-1)) + m +
      (∑ j, U i j) - (∑ j, S i j) = 0 := by
    have h := congrArg (fun z : ℂ => s i * z) (se i)
    simp only [mul_sub, mul_add, Finset.mul_sum, mul_zero] at h
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at h
    simp [U,S, mul_div_assoc', hs0 i, mul_comm (s i) m] at h ⊢
    simp only [div_eq_mul_inv] at h ⊢
    linear_combination h
  have trow (j : Fin b) : l + (∑ i, V j i) - (∑ i, T j i) = 0 := by
    have h := congrArg (fun z : ℂ => t j * z) (te j)
    simp only [mul_sub, mul_add, Finset.mul_sum, mul_zero] at h
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at h
    simp [V,T, mul_div_assoc', ht0 j, mul_comm (t j) l] at h ⊢
    simp only [div_eq_mul_inv] at h ⊢
    linear_combination h
  have sx := Finset.sum_congr (s₁ := univ) rfl (fun i _ => srow i)
  have tx := Finset.sum_congr (s₁ := univ) rfl (fun j _ => trow j)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero] at sx tx
  have cross : (∑ i, ∑ j, U i j) + (∑ j, ∑ i, V j i) = (a:ℂ)*b := by
    rw [Finset.sum_comm (f := V), ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    simp [U,V,pair _ _ (hst _ _)]
  have ss := within s hs
  have tt := within t ht
  change 2 * (∑ i, ∑ j, S i j) = _ at ss
  change 2 * (∑ i, ∑ j, T i j) = _ at tt
  linear_combination 2*sx + 2*tx + ss + tt - 2*cross
end GaudinSum

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main := GaudinSum.solve
