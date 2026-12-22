import OMAStatements.S_arxiv_2402_09813
import Mathlib

open Matrix OMA.S_arxiv_2402_09813
open scoped Matrix

private def v (k : Fin 2) (_ : Fin 1) : ℝ := if k = 0 then 0 else 1

private def h (k : Fin 2) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => if k = 0 then 1 else 0

private def p : Matrix (KineticIndex 2 1) (KineticIndex 2 1) ℝ := fun a b => if a.1 = 1 ∧ b.1 = 1 then 2 else 1

private lemma hs : (∑ k, h k) = 1 := by
  ext i j; fin_cases i; fin_cases j; norm_num [Fin.sum_univ_two,h,Matrix.one_apply]

private lemma posId : PositiveSymmetric (∑ k, h k) := by
  rw [hs]; refine ⟨Matrix.isSymm_one, ?_⟩
  intro x hx; simpa using (Matrix.dotProduct_self_star_pos_iff.mpr hx)

private lemma basisEx : HasMomentBasis (d := 1) (c := 0) v h := by
  refine ⟨!![1,1;0,1], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    norm_num
  · intro k; fin_cases k <;> rfl
  · intro i k; fin_cases i; fin_cases k <;> rfl
  · intro j hj; omega

private lemma pp : PositiveSymmetric p := by
  constructor
  · ext ⟨i,a⟩ ⟨j,b⟩; simp [p,Matrix.transpose_apply,and_comm]
  · intro x hx
    let u := x (0,0)
    let w := x (1,0)
    have hn : u ≠ 0 ∨ w ≠ 0 := by
      by_contra! he; apply hx; funext ⟨i,j⟩; fin_cases j; fin_cases i <;> first | exact he.1 | exact he.2
    simp [dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_two,p]
    change 0 < u * (u + w) + w * (u + 2 * w)
    by_cases hw : w = 0
    · rw [hw]
      nlinarith [sq_pos_of_ne_zero (hn.resolve_right (not_not_intro hw))]
    · nlinarith [sq_nonneg (u+w),sq_pos_of_ne_zero hw]

private lemma hyperEx : Hyperbolic (equivalentMatrix v h 2) := by
  refine ⟨p,pp,?_⟩
  intro i; ext ⟨a,t⟩ ⟨b,s⟩; fin_cases a <;> fin_cases b <;> fin_cases t <;> fin_cases s <;> norm_num [equivalentMatrix,splitCoefficient,relaxation,equilibriumProjection,hs,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.diagonal_apply,Matrix.one_apply,Matrix.transpose_apply,p,v,h,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2402_09813.main) := by
  intro H
  have z := ((H 1 1 0 (by decide) (by decide) v h basisEx (fun _ => by ext i j; rfl) posId 2 (by norm_num) (by norm_num)).mp hyperEx 1).2 (fun _ => 1) (by intro he; simpa using congrFun he 0)
  norm_num [h,Matrix.mulVec,dotProduct] at z
