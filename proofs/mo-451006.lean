import OMAStatements.S_mo_451006
import Mathlib

-- Problem: mo-451006
-- Upstream: https://mathoverflow.net/questions/451006
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_451006
open OMA.S_mo_451006 Finset Polynomial
variable {n : ℕ}

lemma base (x : Fin n → ℂ) (t : ℕ → ℂ) :
    factorialDet x t Fin.val = (Matrix.vandermonde x).det := by
  let p := fun j : Fin n => ∏ k ∈ range j.val, (X - C (t k))
  have hm : ∀ j, Monic (p j) := fun j =>
    monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hd : ∀ j, (p j).natDegree = j.val := by
    intro j
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
    simp
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x p hd hm]
  simp [factorialDet, p, eval_prod]

lemma char (s : Choice n) (t : ℕ → ℂ) :
    (weight s).character t = ∏ j, ∏ k ∈ s j, t k := by
  change LinearMap.trace ℂ ℂ ((∏ j, ∏ k ∈ s j, t k) • LinearMap.id) = _
  simp [map_smul, LinearMap.trace_id]

lemma rearrange (x : Fin n → ℂ) (e : Fin n → ℕ) :
    alternant x (ordered e) =
      ((Equiv.Perm.sign (Tuple.sort e) : ℤ) : ℂ) * alternant x e := by
  exact Matrix.det_permute' (Tuple.sort e) (Matrix.of fun i j => x i ^ e j)

lemma expand (x : Fin n → ℂ) (t : ℕ → ℂ) (d : Fin n → ℕ) :
    factorialDet x t d = ∑ s ∈ terms d, (-1 : ℂ) ^ (∑ j, (s j).card) *
      (∏ j, ∏ k ∈ s j, t k) * alternant x (remainingExp d s) := by
  unfold terms
  rw [sum_filter_of_ne]
  · unfold factorialDet alternant
    simp only [Matrix.det_apply', Matrix.of_apply, prod_sub, prod_const,
      prod_univ_sum, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro σ _
    simp only [prod_mul_distrib, prod_pow_eq_pow_sum, remainingExp]
    ring
  · intro s _ h i j he
    by_contra hij
    have hz : alternant x (remainingExp d s) = 0 := by
      apply Matrix.det_zero_of_column_eq hij
      intro k
      simp [he]
    exact h (by rw [hz, mul_zero])

end OMA.Aux_mo_451006

open OMA.S_mo_451006 OMA.Aux_mo_451006 Finset

theorem OMA.solution : type_of% @OMA.S_mo_451006.main := by
  intro n lam _ d
  constructor
  · intro s hs
    have hi := (mem_filter.mp hs).2
    exact (Tuple.monotone_sort _).strictMono_of_injective
      (hi.comp (Tuple.sort _).injective)
  intro x t
  have h : factorialDet x t d =
      ∑ s ∈ terms d, ((coefficient d s : ℤ) : ℂ) * (weight s).character t *
        alternant x (ordered (remainingExp d s)) := by
    rw [expand]
    apply sum_congr rfl
    intro s _
    rw [rearrange, char]
    unfold coefficient
    push_cast
    have hu (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    rw [show ∀ a b c z : ℂ, a * b * c * (b * z) = a * c * z * (b * b) from
      fun _ _ _ _ => by ring, hu, mul_one]
  refine ⟨base x t, h, fun hx => ?_⟩
  rw [base, h, sum_div]
  exact ⟨Matrix.det_vandermonde_ne_zero_iff.mpr hx, by simp only [weylChar, mul_div_assoc]⟩
