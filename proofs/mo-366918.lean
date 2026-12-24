import OMAStatements.S_mo_366918
import Mathlib

namespace OMA.S_mo_366918.Proof

open MvPolynomial

lemma cutAndJoin_monomial {d : ℕ} (k : ℕ) (e : Exponents d) (c : ℚ) :
    cutAndJoin k (monomial e c : Poly d) =
      shiftedWeight k (fun j => e (Sum.inl j)) • (monomial e c : Poly d) := by
  show Finsupp.lsum ℚ _ (Finsupp.single e c) = _
  rw [Finsupp.lsum_single]
  rfl

lemma shiftedWeight_perm {d : ℕ} (k : ℕ) (e : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) :
    shiftedWeight k (e ∘ σ) = shiftedWeight k e := by
  unfold shiftedWeight
  congr 2
  exact Equiv.sum_comp σ (fun j => ((e j : ℚ) - d + 1 / 2) ^ k)

lemma cutAndJoin_pair {d : ℕ} (k : ℕ) (e : Fin d → ℕ) :
    cutAndJoin k (pairAlternant e) = shiftedWeight k e • pairAlternant e := by
  unfold pairAlternant
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [cutAndJoin_monomial]
  congr 1
  have : (fun j => pairExponent e σ τ (Sum.inl j)) = e ∘ σ := by
    funext j; simp [pairExponent]
  rw [this, shiftedWeight_perm]

lemma scalar_id {m : ℕ} (c : Fin m → ℚ) (a : Fin m → ℕ) (i : Fin m) :
    ((a i : ℚ) + 1) * ∏ j, c j ^ (Function.update a i (a i + 1) j) /
        ((Function.update a i (a i + 1) j).factorial : ℚ) =
      (∏ j, c j ^ a j / ((a j).factorial : ℚ)) * c i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, c j ^ (Function.update a i (a i + 1) j) /
        ((Function.update a i (a i + 1) j).factorial : ℚ) =
      ∏ j ∈ Finset.univ.erase i, c j ^ a j / ((a j).factorial : ℚ) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self, Nat.factorial_succ]
  have hf : ((a i).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp
  ring

lemma key (d : ℕ) {m : ℕ} (r a : Fin m → ℕ) (i : Fin m) :
    ((a i : ℚ) + 1) • seriesNumerator d r (Function.update a i (a i + 1)) =
      cutAndJoin (r i + 1) (seriesNumerator d r a) := by
  unfold seriesNumerator
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [cutAndJoin_pair, smul_smul]
  congr 1
  exact scalar_id (fun j => completedCycleValue (r j + 1) lam) a i

lemma divide_smul {d : ℕ} (c : ℚ) (P : Poly d) :
    divideStaircases (c • P) = c • divideStaircases P := by
  unfold divideStaircases
  rw [← IsScalarTower.algebraMap_smul (Poly d) c (_ / _ : FractionRing (Poly d))]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_div_assoc]

lemma pairExponent_eq {d : ℕ} {e : Fin d → ℕ} (he : Function.Injective e)
    (σ τ : Equiv.Perm (Fin d)) :
    pairExponent e σ τ = pairExponent e 1 1 ↔ σ = 1 ∧ τ = 1 := by
  constructor
  · intro h
    have h' := congrArg (fun f : Exponents d => (f : Variables d → ℕ)) h
    constructor
    · ext j
      have := congrFun h' (Sum.inl j)
      simp [pairExponent] at this
      simpa using congrArg Fin.val (he this)
    · ext j
      have := congrFun h' (Sum.inr j)
      simp [pairExponent] at this
      simpa using congrArg Fin.val (he this)
  · rintro ⟨rfl, rfl⟩; rfl

lemma staircase_ne_zero (d : ℕ) : staircaseDenominator d ≠ 0 := by
  have he : Function.Injective (fun j : Fin d => (Fin.rev j).val) := by
    intro a b h; exact Fin.rev_injective (Fin.ext h)
  intro h0
  have := congrArg (MvPolynomial.coeff (pairExponent (fun j : Fin d => (Fin.rev j).val) 1 1)) h0
  rw [staircaseDenominator, pairAlternant, MvPolynomial.coeff_zero] at this
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at this
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))] at this
  · rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))] at this
    · simp at this
    · intro τ _ hτ
      rw [if_neg]
      intro hp
      exact hτ ((pairExponent_eq he 1 τ).mp hp).2
    · simp
  · intro σ _ hσ
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [if_neg]
    intro hp
    exact hσ ((pairExponent_eq he σ τ).mp hp).1
  · simp

end OMA.S_mo_366918.Proof

open OMA.S_mo_366918 OMA.S_mo_366918.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_366918.main := by
  intro d
  refine ⟨staircase_ne_zero d, fun m r a i => ?_⟩
  rw [← divide_smul, key]
