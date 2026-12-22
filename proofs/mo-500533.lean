import OMAStatements.S_mo_500533
import Mathlib
open OMA.S_mo_500533 MvPolynomial
private abbrev w (i : ℕ) := i+1
private lemma hh (k : ℕ) : IsWeightedHomogeneous w (h k) k := by
 induction k using Nat.strong_induction_on with
 | h k ih =>
  cases k with
  | zero => simpa [h] using isWeightedHomogeneous_one ℚ w
  | succ k =>
   rw [h]
   refine (IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_).C_mul _
   have ht := ((isWeightedHomogeneous_X ℚ w i.val).C_mul (i.val+1 : ℚ)).mul (ih (k-i.val) (by omega))
   rwa [show w i.val+(k-i.val) = k+1 by unfold w; omega] at ht
private lemma hsch {r : ℕ} (l : Fin r → ℕ) : IsWeightedHomogeneous w (schur l) (∑ i, l i) := by
 classical
 rw [schur, Matrix.det_apply']
 apply IsWeightedHomogeneous.sum
 intro σ _
 by_cases hv : ∀ i, (σ i).val ≤ l (σ i) + i.val
 · have eqn : (∑ i, (l (σ i) + i.val - (σ i).val)) = ∑ i, l i := by
    have he : (∑ i, (l (σ i) + i.val - (σ i).val + (σ i).val)) = ∑ i, (l (σ i) + i.val) := Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hv i))
    simp only [Finset.sum_add_distrib, Equiv.sum_comp] at he
    omega
   have prod := IsWeightedHomogeneous.prod Finset.univ (fun i => entry l (σ i) i) (fun i => l (σ i) + i.val - (σ i).val) (fun i _ => by simpa [entry,hv] using hh (l (σ i) + i.val - (σ i).val))
   rw [eqn] at prod
   simpa using prod.C_mul ((Equiv.Perm.sign σ : ℤ) : ℚ)
 · push Not at hv
   obtain ⟨i,hi⟩ := hv
   have hz : (∏ j, entry l (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [entry,not_le.mpr hi])
   simp [hz,IsWeightedHomogeneous]
theorem OMA.solution : type_of% @OMA.S_mo_500533.main := by
 intro r l _ n
 unfold L
 conv_rhs => rw [MvPolynomial.as_sum (schur l)]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro a ha
 rw [show Finsupp.weight (fun i : ℕ => i+1) a = ∑ i, l i from hsch l (mem_support_iff.mp ha), C_mul_monomial]
