import OMAStatements.S_mo_151988
import Mathlib

namespace OMA_H_S
open MvPolynomial

lemma pc {R σ : Type*} [CommRing R] (a b : σ) (x : MvPolynomial σ R) :
    pderiv a (pderiv b x) = pderiv b (pderiv a x) := by
  classical
  induction x using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have h : ∀ c d : σ, pderiv c (pderiv d (X i : MvPolynomial σ R)) = 0 := by
      intro c d
      rw [pderiv_X, Pi.single_apply]
      split <;> simp
    simp only [pderiv_mul, map_add, hp, h]
    ring

end OMA_H_S

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_151988.main := by
  intro R _ n pb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    exact Finset.sum_eq_zero (fun k _ => by ring)
  · intro f g h
    constructor <;>
    · simp only [pb, map_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
  · intro r f g
    constructor <;>
    · simp only [pb, Derivation.map_smul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_sub]
  · intro f g h
    simp only [pb, map_sum, map_sub, pderiv_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_involution (fun a _ => a.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _)
      (fun a _ => Prod.swap_swap a)
    · rintro ⟨k, l⟩ _
      simp only [Prod.swap_prod_mk]
      simp only [OMA_H_S.pc (Sum.inl l) (Sum.inl k), OMA_H_S.pc (Sum.inr l) (Sum.inr k),
        OMA_H_S.pc (Sum.inr l) (Sum.inl k), OMA_H_S.pc (Sum.inr k) (Sum.inl l)]
      ring
    · rintro ⟨k, l⟩ _ hne heq
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      apply hne
      simp only [OMA_H_S.pc (Sum.inr l) (Sum.inl l)]
      ring
  · intro f g h
    simp only [pb, pderiv_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  · intro i j
    classical
    refine ⟨?_, ?_, ?_⟩
    · simp only [pb, pderiv_X, Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        if_false, mul_zero, sub_zero]
      rw [Finset.sum_eq_single i]
      · by_cases h : i = j
        · simp [h]
        · simp [h, Ne.symm h]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · simp [pb, pderiv_X, Pi.single_apply]
    · simp [pb, pderiv_X, Pi.single_apply]
  · intro d₁ d₂ f g h1 h2 hf hg
    refine IsHomogeneous.sum _ _ _ (fun k _ => ?_)
    have e : d₁ + d₂ - 2 = (d₁ - 1) + (d₂ - 1) := by omega
    rw [e]
    exact (hf.pderiv.mul hg.pderiv).sub (hf.pderiv.mul hg.pderiv)
