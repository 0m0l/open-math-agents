import OMAStatements.S_mo_506477

open OMA.S_mo_506477
open scoped BigOperators Matrix

namespace OMA.P_mo_506477

lemma congruence {A ι κ : Type*} [CommRing A] [Fintype ι] (m : Ideal A)
    (x : ι → m) (y : κ → m) (P : Matrix κ ι A)
    (h : ∀ i, (y i : A) = ∑ j, P i j * (x j : A)) :
    hessianMatrix y = P * hessianMatrix x * P.transpose := by
  ext i j
  change (y i : A) * (y j : A) =
    ∑ l, (∑ k, P i k * ((x k : A) * (x l : A))) * P j l
  rw [h i, h j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma unit_comparison {A ι : Type*} [CommRing A] [IsLocalRing A] [Fintype ι] [DecidableEq ι]
    (x y : ι → IsLocalRing.maximalIdeal A)
    (hx : Ideal.span (Set.range fun i => (x i : A)) = IsLocalRing.maximalIdeal A)
    (hy : Ideal.span (Set.range fun i => (y i : A)) = IsLocalRing.maximalIdeal A)
    (hm : ∀ c : ι → A, (∑ j, c j * (x j : A)) = 0 →
      ∀ j, c j ∈ IsLocalRing.maximalIdeal A) :
    ∃ P : Matrix ι ι A, IsUnit P ∧ hessianMatrix y = P * hessianMatrix x * P.transpose := by
  classical
  have hp (i : ι) : ∃ c : ι → A, ∑ j, c j * (x j : A) = (y i : A) := by
    apply Ideal.mem_span_range_iff_exists_fun.mp
    rw [hx]
    exact (y i).property
  have hq (i : ι) : ∃ c : ι → A, ∑ j, c j * (y j : A) = (x i : A) := by
    apply Ideal.mem_span_range_iff_exists_fun.mp
    rw [hy]
    exact (x i).property
  choose P hp using hp
  choose Q hq using hq
  let P' : Matrix ι ι A := P
  let Q' : Matrix ι ι A := Q
  let vx : ι → A := fun i => x i
  let vy : ι → A := fun i => y i
  have hP : P' *ᵥ vx = vy := funext hp
  have hQ : Q' *ᵥ vy = vx := funext hq
  have hQP : (Q' * P' - 1) *ᵥ vx = 0 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hP, hQ, Matrix.one_mulVec, sub_self]
  have hrel (i j : ι) : (Q' * P' - 1) i j ∈ IsLocalRing.maximalIdeal A :=
    hm (fun l => (Q' * P' - 1) i l) (congrFun hQP i) j
  let f := Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)
  have hf : f.mapMatrix (Q' * P' - 1) = 0 := by
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hrel i j)
  have he : f.mapMatrix Q' * f.mapMatrix P' = 1 := by
    rw [map_sub, map_mul, map_one, sub_eq_zero] at hf
    exact hf
  have hd : f (Q'.det) * f (P'.det) = 1 := by
    rw [RingHom.map_det, RingHom.map_det, ← Matrix.det_mul, he, Matrix.det_one]
  have hu : IsUnit P' := by
    apply (Matrix.isUnit_iff_isUnit_det P').mpr
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hmem
    have hz : f P'.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hz, mul_zero] at hd
    exact zero_ne_one hd
  exact ⟨P', hu, congruence _ x y P' (fun i => (hp i).symm)⟩

end OMA.P_mo_506477

open OMA.P_mo_506477

theorem OMA.solution : type_of% @OMA.S_mo_506477.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ _
    exact IsNoetherian.noetherian (IsLocalRing.maximalIdeal A)
  · intro A _ m a b
    change (a : A) * (b : A) = (b : A) * (a : A) ∧ (a : A) * (b : A) ∈ m ^ 2
    exact ⟨mul_comm _ _, by rw [pow_two]; exact Ideal.mul_mem_mul a.property b.property⟩
  · intro A B _ _ _ _ e a b a' b' ha hb
    change (a' : B) * (b' : B) = e ((a : A) * (b : A))
    rw [ha, hb, map_mul]
  · intro A ι κ _ _ m x y P h
    exact congruence m x y P h
  · intro A ι _ _ _ _ x y hx hy hm
    exact unit_comparison x y hx hy hm
  · intro k A ι _ _ _ m x P
    funext i j
    change P.orbit ((x i : A) * (x j : A)) =
      MvPolynomial.pderiv i (MvPolynomial.pderiv j (P.orbit 1))
    rw [P.coordinate_action]
    rw [← P.coordinate_action j 1, mul_one]
  · intro k A ι _ _ _ m x ell F h i j d
    rw [MvPolynomial.coeff_divMonomial, MvPolynomial.coeff_divMonomial, h]
    unfold dualCoeff
    rw [MvPolynomial.monomial_single_add, MvPolynomial.monomial_single_add]
    simp only [pow_one, map_mul, MvPolynomial.aeval_X, one_mul]
    congr 1
    change (x j : A) * ((x i : A) * _) = ((x i : A) * (x j : A)) * _
    ring
