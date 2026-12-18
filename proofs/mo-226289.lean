import OMAStatements.S_mo_226289
import Mathlib
open Polynomial MvPolynomial
open scoped Polynomial
open OMA.S_mo_226289
private lemma cf {n : ℕ} (x : Fin (n+1) → ℂ) (σ : Equiv.Perm (Fin (n+1))) (j : Fin n) :
    Polynomial.eval (x (σ 0)) (complementCoeffs x j) = ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard (j.val+1), ∏ i ∈ t, x (σ i.succ) := by
  classical
  unfold complementCoeffs
  change Polynomial.evalRingHom _ _ = _
  rw [← Polynomial.coeff_map, Polynomial.map_divByMonic _ (Polynomial.monic_X_add_C _)]
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  rw [← Equiv.prod_comp σ (fun i => Polynomial.X + Polynomial.C (x i)), Fin.prod_univ_succ, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_add_C _)]
  simp_rw [add_comm Polynomial.X]
  rw [Finset.prod_add, finset_sum_coeff]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← map_prod Polynomial.C, Finset.prod_const, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.card_sdiff]
  simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hj := j.isLt
  have ht' := Finset.card_le_card (Finset.mem_powerset.mp ht)
  simp only [Finset.card_univ, Fintype.card_fin] at ht'
  have heq : n - (j.val + 1) = n - t.card ↔ t.card = j.val + 1 := by omega
  by_cases e : t.card = j.val + 1
  · have ee : n - (j.val + 1) = n - t.card := by omega
    simp [e, ee]
  · have ee : n - (j.val + 1) ≠ n - t.card := by
      intro z
      apply e
      omega
    simp [e, ee]

private lemma substEval {n : ℕ} (q : MvPolynomial (Fin n) ℂ[X]) (x : Fin (n+1) → ℂ) (σ : Equiv.Perm (Fin (n+1))) :
  Polynomial.eval (x (σ 0)) (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) ((esymmAlgHom (Fin n) ℂ[X] n q).val)) = Polynomial.eval (x (σ 0)) (MvPolynomial.eval (complementCoeffs x) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [esymmAlgHom]
  | add p q hp hq => simpa only [map_add, Subalgebra.coe_add, Polynomial.eval_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simp only [map_mul, Subalgebra.coe_mul, Polynomial.eval_mul, MvPolynomial.eval_X, hp]
    apply congrArg (_ * ·)
    simp [esymmAlgHom, esymm, cf, Polynomial.eval_finsetSum, Polynomial.eval_prod]

theorem OMA.solution : type_of% @OMA.S_mo_226289.main := by
  classical
  intro n p hp
  obtain ⟨q,hq⟩ := (esymmAlgEquiv (Fin n) ℂ[X] (Fintype.card_fin n)).surjective ⟨p,hp⟩
  change esymmAlgHom (Fin n) ℂ[X] n q = _ at hq
  have he : (esymmAlgHom (Fin n) ℂ[X] n q).val = p := Subtype.ext_iff.mp hq
  refine ⟨q, fun x => ?_⟩
  have h := substEval q x
  simp only [he] at h
  constructor
  · intro H
    apply Finset.prod_dvd_of_coprime
    · intro a ha b hb hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      apply Polynomial.dvd_iff_isRoot.mpr
      simpa [Polynomial.IsRoot] using ((h (Equiv.swap 0 i)).symm.trans (H _))
  · intro hh σ
    rw [h σ]
    have hd := Finset.dvd_prod_of_mem (fun z : ℂ => Polynomial.X - Polynomial.C z) (Finset.mem_image_of_mem x (Finset.mem_univ (σ 0)))
    exact Polynomial.dvd_iff_isRoot.mp (hd.trans hh)
