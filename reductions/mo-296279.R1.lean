/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import OMAStatements.S_mo_296279

open MvPolynomial OMA.S_mo_296279


/-!
The smaller-dimension assumption excludes dimensions above three by the
Alpöge–Fable counterexample. Dimensions zero and one cannot contain a
counterexample. The two remaining obligations are the plane theorem and the
dimension-three case under the plane Jacobian conjecture.
-/

namespace OMA.R_mo_296279_R1

-- Determinant-one variant of Alpöge and Fable's map, as formalized in
-- FormalConjectures/Wikipedia/JacobianConjecture.lean (Apache-2.0).
private noncomputable abbrev coordinates (k : Type) [CommRing k] :
    Fin 3 → MvPolynomial (Fin 3) k :=
  let x : MvPolynomial (Fin 3) k := X 0
  let y : MvPolynomial (Fin 3) k := X 1
  let z : MvPolynomial (Fin 3) k := X 2
  ![(1 + 2 * x * y) ^ 3 * z + 4 * y ^ 2 * (1 + 2 * x * y) * (2 + 3 * (x * y)),
    y + 3 * x * (1 + 2 * x * y) ^ 2 * z + 12 * x * y ^ 2 * (2 + 3 * (x * y)),
    -x + 3 * x ^ 2 * y + x ^ 3 * z]

private theorem coordinates_jacobian (k : Type) [CommRing k] :
    (jacobianMatrix (aeval (coordinates k))).det = 1 := by
  rw [← Matrix.det_transpose]
  simp only [jacobianMatrix, Matrix.transpose_apply, aeval_X, coordinates,
    ← map_ofNat (C : k →+* MvPolynomial (Fin 3) k), Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_add, map_neg, Derivation.map_one_eq_zero, pderiv_mul,
    pderiv_pow, pderiv_C, pderiv_X_self, pderiv_X_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
  simp only [map_ofNat]
  ring

private theorem coordinates_collision (k : Type) [Field k] :
    (aeval (![1, 0, 1] : Fin 3 → k)).comp (aeval (coordinates k)) =
      (aeval (![0, 3, -71] : Fin 3 → k)).comp (aeval (coordinates k)) := by
  ext i
  fin_cases i <;> norm_num [coordinates, Matrix.cons_val_two]

private theorem not_jacobianConjecture_three (k : Type) [Field k] :
    ¬ JacobianConjecture k 3 := by
  intro h
  have hj : HasInvertibleJacobian (aeval (coordinates k)) := by
    refine ⟨1, one_ne_zero, ?_⟩
    rw [coordinates_jacobian, map_one]
  obtain ⟨p, hp⟩ := (h (aeval (coordinates k)) hj).surjective (X 0)
  have he := DFunLike.congr_fun (coordinates_collision k) p
  have h10 : (1 : k) = 0 := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hp] at he
    simpa only [aeval_X, Matrix.cons_val_zero] using he
  exact one_ne_zero h10


private theorem jacobianConjecture_zero (k : Type) [Field k] : JacobianConjecture k 0 := by
  intro f _
  have h : ⇑f = id := by
    funext p
    obtain ⟨c, rfl⟩ := (isEmptyAlgEquiv k (Fin 0)).symm.surjective p
    simp
  rw [h]
  exact Function.bijective_id

private theorem derivative_unique (k : Type) [Field k] (p : MvPolynomial (Fin 1) k) :
    Polynomial.derivative (uniqueAlgEquiv k (Fin 1) p) =
      uniqueAlgEquiv k (Fin 1) (pderiv default p) := by
  ext i
  rw [Polynomial.coeff_derivative, coeff_uniqueAlgEquiv, coeff_uniqueAlgEquiv, coeff_pderiv]
  rw [← Finsupp.single_add, Finsupp.single_eq_same]

private theorem jacobianConjecture_one (k : Type) [Field k] [CharZero k] :
    JacobianConjecture k 1 := by
  intro f ⟨c, hc, hd⟩
  let v : Fin 1 := default
  let e := uniqueAlgEquiv k (Fin 1)
  let p := f (X v)
  have hderiv : pderiv v p = C c := by
    rwa [jacobianMatrix, Matrix.det_fin_one, Matrix.of_apply] at hd
  have hderiv' : Polynomial.derivative (e p) = Polynomial.C c := by
    rw [derivative_unique, show pderiv default p = C c from hderiv]
    exact e.commutes c
  have hdegree : (e p).natDegree ≤ 1 := by
    have he := congrArg Polynomial.natDegree hderiv'
    rw [Polynomial.natDegree_derivative, Polynomial.natDegree_C] at he
    omega
  have hc₁ : (e p).coeff 1 = c := by
    simpa [Polynomial.coeff_derivative] using
      congrArg (fun q : Polynomial k => q.coeff 0) hderiv'
  let b := (e p).coeff 0
  have heX : e (X v) = Polynomial.X := by
    change (uniqueAlgEquiv k (Fin 1)) (monomial (Finsupp.single v 1) 1) = _
    rw [uniqueAlgEquiv_monomial, Finsupp.single_eq_same, Polynomial.monomial_one_one_eq_X]
  have hp : p = C c * X v + C b := by
    apply e.injective
    rw [map_add, map_mul, heX, show e (C c) = Polynomial.C c from e.commutes c,
      show e (C b) = Polynomial.C b from e.commutes b, ← hc₁]
    exact Polynomial.eq_X_add_C_of_natDegree_le_one hdegree
  let g : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 1) k :=
    aeval fun _ => C c⁻¹ * (X v - C b)
  have hfg : f.comp g = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = v := Subsingleton.elim _ _
    subst i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, g, aeval_X]
    rw [map_mul, map_sub, show f (C c⁻¹) = C c⁻¹ from f.commutes c⁻¹,
      show f (C b) = C b from f.commutes b, show f (X v) = _ from hp,
      add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  have hgf : g.comp f = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = v := Subsingleton.elim _ _
    subst i
    change g (f (X v)) = X v
    rw [show f (X v) = _ from hp, map_add, map_mul,
      show g (C c) = C c from g.commutes c, show g (C b) = C b from g.commutes b]
    change C c * (aeval (fun _ : Fin 1 => C c⁻¹ * (X v - C b)) (X v)) + C b = X v
    rw [aeval_X, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, sub_add_cancel]
  have hl : Function.LeftInverse g f := fun q => DFunLike.congr_fun hgf q
  have hr : Function.RightInverse g f := fun q => DFunLike.congr_fun hfg q
  exact ⟨hl.injective, hr.surjective⟩

private theorem dimension_le_three (k : Type) [Field k] (n : ℕ)
    (h : ∀ m < n, JacobianConjecture k m) : n ≤ 3 :=
  Nat.le_of_not_gt fun hn => not_jacobianConjecture_three k (h 3 hn)

private theorem dimension_two_or_three (k : Type) [Field k] [CharZero k] (n : ℕ)
    (h : ∀ m < n, JacobianConjecture k m)
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hj : HasInvertibleJacobian f) (hn : ¬ Function.Bijective f) :
    n = 2 ∨ n = 3 := by
  have h3 := dimension_le_three k n h
  have h0 : n ≠ 0 := by
    rintro rfl
    exact hn (jacobianConjecture_zero k f hj)
  have h1 : n ≠ 1 := by
    rintro rfl
    exact hn (jacobianConjecture_one k f hj)
  omega

private theorem constants_subset_iterated_ranges (k : Type) [Field k] (n : ℕ)
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) :
    Set.range (C : k → MvPolynomial (Fin n) k) ⊆ (⋂ i : ℕ, Set.range ((⇑f)^[i])) := by
  rintro _ ⟨c, rfl⟩
  refine Set.mem_iInter.mpr fun i => ⟨C c, ?_⟩
  exact Function.iterate_fixed (f.commutes c) i

private theorem pderiv_algHom {k : Type} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (p : MvPolynomial (Fin n) k) (i : Fin n) :
    pderiv i (f p) = ∑ j : Fin n, pderiv i (f (X j)) * f (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show f (C a) = C a from f.commutes a]
    simp
  | add p q hp hq =>
    simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, pderiv_mul, hp, map_add, mul_add, ← mul_assoc,
      ← Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    trans ∑ l : Fin n, if l = j then f p * pderiv i (f (X j)) else 0
    · simp
    · apply Finset.sum_congr rfl
      intro l _
      by_cases h : l = j
      · subst l
        simp [mul_comm]
      · simp [h, pderiv_X_of_ne (Ne.symm h)]

private theorem totalDegree_pderiv_lt {k : Type} [Field k] {n : ℕ}
    {p : MvPolynomial (Fin n) k} {i : Fin n} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨a, ha, ha'⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun d : Fin n →₀ ℕ => d.sum fun _ e => e)
  have hc : coeff (a + Finsupp.single i 1) p ≠ 0 := by
    have hs := mem_support_iff.mp ha
    rw [coeff_pderiv] at hs
    exact left_ne_zero_of_mul hs
  have ht := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at ht
  change ((pderiv i p).support.sup _) < _
  rw [ha']
  omega

private theorem eq_constant_of_pderiv_zero {k : Type} [Field k] [CharZero k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) (h : ∀ i, pderiv i p = 0) :
    p = C (coeff 0 p) := by
  classical
  ext a
  by_cases ha : a = 0
  · subst a
    simp
  · rw [coeff_C, if_neg (Ne.symm ha)]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hn
      exact ha (Finsupp.ext hn)
    let b := a - Finsupp.single i 1
    have hba : b + Finsupp.single i 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    have he := congrArg (coeff b) (h i)
    rw [coeff_pderiv, coeff_zero, hba] at he
    exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero (b i))

private theorem injective_of_invertible_jacobian {k : Type} [Field k] [CharZero k] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hj : HasInvertibleJacobian f) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun p => ?_
  obtain ⟨c, hc, hj⟩ := hj
  have hu : IsUnit (jacobianMatrix f) := (Matrix.isUnit_iff_isUnit_det _).2
    (hj.symm ▸ (isUnit_iff_ne_zero.2 hc).map (C : k →+* MvPolynomial (Fin n) k))
  induction p using WellFounded.induction (measure totalDegree).wf with
  | h p ih =>
    intro hp
    have hd : (jacobianMatrix f).mulVec (fun i => f (pderiv i p)) = 0 := by
      ext i
      simp [jacobianMatrix, Matrix.mulVec, dotProduct, ← pderiv_algHom f p i, hp]
    have hdz := Matrix.mulVec_injective_of_isUnit hu (hd.trans (Matrix.mulVec_zero _).symm)
    have hderiv (i : Fin n) : pderiv i p = 0 := by
      by_contra h
      exact h (ih _ (totalDegree_pderiv_lt h) (congrFun hdz i))
    have he := eq_constant_of_pderiv_zero p hderiv
    rw [he, show f (C (coeff 0 p)) = C (coeff 0 p) from f.commutes _] at hp
    exact he.trans hp


/-- The plane stable-image theorem of Shpilrain and Yu, Theorem 1.6. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k]
    (f : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k),
    HasInvertibleJacobian f → ¬ Function.Bijective f →
      (⋂ i : ℕ, Set.range ((⇑f)^[i])) ⊆
        Set.range (C : k → MvPolynomial (Fin 2) k)

/-- In dimension three, assuming the plane Jacobian conjecture over the base
field, every compatible backward orbit of a non-surjective Keller map starts
at a constant. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k],
    JacobianConjecture k 2 →
      ∀ (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k),
        HasInvertibleJacobian f → Function.Injective f → ¬ Function.Surjective f →
          ∀ a : ℕ → MvPolynomial (Fin 3) k,
            (∀ i, f (a (i + 1)) = a i) →
              a 0 ∈ Set.range (C : k → MvPolynomial (Fin 3) k)

theorem main : H1 → H2 → type_of% @OMA.S_mo_296279.main := by
  intro hplane hthree n k _ _ hlower f hj hn
  apply Set.Subset.antisymm ?_ (constants_subset_iterated_ranges k n f)
  rcases dimension_two_or_three k n hlower f hj hn with rfl | rfl
  · exact hplane k f hj hn
  · intro p hp
    have hfi := injective_of_invertible_jacobian f hj
    have hpre (i : ℕ) : ∃ q, (⇑f)^[i] q = p := Set.mem_iInter.mp hp i
    choose a ha using hpre
    have hcompat (i : ℕ) : f (a (i + 1)) = a i := by
      apply hfi.iterate i
      rw [← Function.iterate_succ_apply, ha, ha]
    have hz : a 0 = p := ha 0
    rw [← hz]
    exact hthree k (hlower 2 (by decide)) f hj hfi (fun hs => hn ⟨hfi, hs⟩) a hcompat

end OMA.R_mo_296279_R1
