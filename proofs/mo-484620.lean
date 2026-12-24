import OMAStatements.S_mo_484620
import Mathlib

open Polynomial OMA.S_mo_484620 WeierstrassCurve.Affine

private abbrev K := AlgebraicClosure (ZMod 3)

private lemma par : ∃ l : K, l^2 = 1+l := by
  let q : Polynomial K := X^2-X-1
  have hc : q.coeff 2 = 1 := by simp [q, coeff_X_pow, coeff_X, coeff_one]
  obtain ⟨l,hl⟩ := IsAlgClosed.exists_root q (by
    intro hz
    have ht := le_degree_of_ne_zero (show q.coeff 2 ≠ 0 by rw [hc]; exact one_ne_zero)
    rw [hz] at ht
    norm_num at ht)
  refine ⟨l, ?_⟩
  change q.eval l = 0 at hl
  simp [q] at hl
  linear_combination hl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484620.main) := by
  intro h
  obtain ⟨l,hr⟩ := par
  have h3 : (3:K) = 0 := CharP.cast_eq_zero _ 3
  have h2 : (2:K) ≠ 0 := by
    intro hz
    apply one_ne_zero (α := K)
    linear_combination h3 - hz
  have h0 : l ≠ 0 := by intro e; simp [e] at hr
  have h1 : l ≠ 1 := by intro e; simp [e] at hr
  have hnneg : l ≠ -l := by
    intro e
    apply mul_ne_zero h2 h0
    linear_combination e
  let W := (legendre l).toAffine
  have hn : W.Nonsingular (-1) l := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    constructor
    · rw [WeierstrassCurve.Affine.equation_iff]
      simp only [W,legendre]
      linear_combination hr + (1+l)*h3
    · right; simpa [W,legendre] using hnneg
  let P := Point.some (-1) l hn
  have ny : W.negY (-1) l = -l := by simp [W, legendre, WeierstrassCurve.Affine.negY]
  have hh : ¬ ((-1:K) = -1 ∧ l = W.negY (-1) l) := fun e => hnneg (e.2.trans ny)
  have hs : W.slope (-1) (-1) l l = l-1 := by
    simp only [WeierstrassCurve.Affine.slope, if_pos rfl,ny,if_neg hnneg]
    simp only [W, legendre, sub_neg_eq_add]
    apply (div_eq_iff (show l+l ≠ 0 by rw [← two_mul]; exact mul_ne_zero h2 h0)).2
    linear_combination -2*hr + (1+l)*h3
  have hx : W.addX (-1) (-1) (l-1) = -1 := by
    simp only [WeierstrassCurve.Affine.addX, W, legendre]
    linear_combination hr + 2*h3
  have hy : W.addY (-1) (-1) l (l-1) = -l := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx, ny]
    simp [WeierstrassCurve.Affine.negY,W,legendre]
  have hd : P+P = -P := by
    dsimp only [P]
    rw [Point.add_some hh, Point.neg_some]
    congr 1 <;> first | exact hs.trans hx | simpa only [hs] using hx | simpa only [hs,ny] using hy | simp only [hs,hx,hy,ny]
  have ht : 3 • P = 0 := by
    change (2+1 : ℕ) • P = 0
    rw [succ_nsmul,two_nsmul,hd,neg_add_cancel]
  have hp : P ≠ 0 := by tauto
  have ho : addOrderOf P = 3 := addOrderOf_eq_prime ht hp
  have hc := h 3 (by decide) l h0 h1 ⟨P,hp,ht⟩ 0 P (Or.inr (by simp [P,Point.xRep]))
  rw [ho] at hc
  norm_num at hc
