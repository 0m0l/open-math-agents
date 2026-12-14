import OMAStatements.S_mo_506477

open scoped BigOperators Matrix
open OMA.S_mo_506477

private theorem hessian_congruence {A ι κ : Type*} [CommRing A] [Fintype ι]
    {m : Ideal A} (x : ι → m) (y : κ → m) (P : Matrix κ ι A)
    (hy : ∀ i, (y i : A) = ∑ j, P i j * (x j : A)) :
    hessianMatrix y = P * hessianMatrix x * P.transpose := by
  ext i j
  change (y i : A) * (y j : A) = _
  rw [hy i, hy j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hessianMatrix, hessian,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem matrices_of_generators {A ι : Type*} [CommRing A] [Fintype ι]
    {m : Ideal A} (x y : ι → m)
    (hx : Ideal.span (Set.range fun i => (x i : A)) = m) :
    ∃ P : Matrix ι ι A, P *ᵥ (fun i => (x i : A)) = fun i => (y i : A) := by
  have lifts (i : ι) : ∃ c : ι → A, (∑ j, c j * (x j : A)) = (y i : A) := by
    have hi : (y i : A) ∈ Ideal.span (Set.range fun j => (x j : A)) := by
      rw [hx]
      exact (y i).property
    exact (Submodule.mem_span_range_iff_exists_fun A).mp hi
  choose P hP using lifts
  exact ⟨P, funext hP⟩

private theorem minimal_congruence {A ι : Type*} [CommRing A] [IsLocalRing A] [Fintype ι]
    [DecidableEq ι] (x y : ι → IsLocalRing.maximalIdeal A)
    (hx : Ideal.span (Set.range fun i => (x i : A)) = IsLocalRing.maximalIdeal A)
    (hy : Ideal.span (Set.range fun i => (y i : A)) = IsLocalRing.maximalIdeal A)
    (hmin : ∀ c : ι → A, (∑ j, c j * (x j : A)) = 0 →
      ∀ j, c j ∈ IsLocalRing.maximalIdeal A) :
    ∃ P : Matrix ι ι A, IsUnit P ∧ hessianMatrix y = P * hessianMatrix x * P.transpose := by
  obtain ⟨P, hP⟩ := matrices_of_generators x y hx
  obtain ⟨Q, hQ⟩ := matrices_of_generators y x hy
  let v : ι → A := fun j => x j
  have hQP : (Q * P) *ᵥ v = v := by
    rw [← Matrix.mulVec_mulVec]
    exact (congrArg (Matrix.mulVec Q) hP).trans hQ
  have rel (i j : ι) : (Q * P - 1) i j ∈ IsLocalRing.maximalIdeal A := by
    apply hmin (fun a => (Q * P - 1) i a) _ j
    have hi := congrFun hQP i
    have hone := congrFun (Matrix.one_mulVec v) i
    change ∑ a, (Q * P) i a * v a = v i at hi
    change ∑ a, (1 : Matrix ι ι A) i a * v a = v i at hone
    change (∑ a, ((Q * P) i a - (1 : Matrix ι ι A) i a) * v a) = 0
    simp only [sub_mul, Finset.sum_sub_distrib, hi, hone, sub_self]
  have hres : (IsLocalRing.residue A).mapMatrix (Q * P) = 1 := by
    ext i j
    change IsLocalRing.residue A ((Q * P) i j) = _
    have hij := (IsLocalRing.residue_eq_zero_iff _).mpr (rel i j)
    change IsLocalRing.residue A ((Q * P) i j - (1 : Matrix ι ι A) i j) = 0 at hij
    apply (sub_eq_zero.mp ?_).trans
      (show IsLocalRing.residue A ((1 : Matrix ι ι A) i j) = _ by
        by_cases h : i = j <;> simp [Matrix.one_apply, h])
    simpa only [map_sub] using hij
  have hdet : IsLocalRing.residue A (Q.det * P.det) = 1 := by
    rw [← Matrix.det_mul, RingHom.map_det, hres, Matrix.det_one]
  have huv : IsUnit (Q.det * P.det) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hdet ▸ one_ne_zero)
  refine ⟨P, (P.isUnit_iff_isUnit_det).mpr (isUnit_of_mul_isUnit_right huv), ?_⟩
  exact hessian_congruence x y P fun i => (congrFun hP i).symm

private theorem contraction_hessian {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    {m : Ideal A} (x : ι → m) (ell : A →ₗ[k] k) (F : MvPolynomial ι k)
    (hF : ∀ d, F.coeff d = dualCoeff x ell 1 d) (i j : ι) (d : ι →₀ ℕ) :
    (F.divMonomial (Finsupp.single j 1) |>.divMonomial (Finsupp.single i 1)).coeff d =
      dualCoeff x ell (hessianMatrix x i j) d := by
  simp only [MvPolynomial.coeff_divMonomial, hF, dualCoeff, one_mul,
    MvPolynomial.monomial_single_add, pow_one, map_mul, MvPolynomial.aeval_X]
  congr 1
  change (x j : A) * ((x i : A) * _) = ((x i : A) * (x j : A)) * _
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_506477.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ _
    exact (IsLocalRing.maximalIdeal A).fg_of_isNoetherianRing
  · intro A _ m a b
    change (a : A) * (b : A) = (b : A) * (a : A) ∧ (a : A) * (b : A) ∈ m ^ 2
    exact ⟨mul_comm _ _, pow_two m ▸ Ideal.mul_mem_mul a.property b.property⟩
  · intro A B _ _ _ _ e a b a' b' ha hb
    change (a' : B) * (b' : B) = e ((a : A) * (b : A))
    rw [ha, hb, map_mul]
  · intro A ι κ _ _ m x y P hy
    exact hessian_congruence x y P hy
  · intro A ι _ _ _ _ x y hx hy hmin
    exact minimal_congruence x y hx hy hmin
  · intro k A ι _ _ _ m x P
    funext i j
    change P.orbit ((x i : A) * (x j : A)) = _
    rw [P.coordinate_action, ← mul_one (x j : A), P.coordinate_action]
  · intro k A ι _ _ _ m x ell F hF i j d
    exact contraction_hessian x ell F hF i j d
