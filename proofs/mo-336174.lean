import OMAStatements.S_mo_336174
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases

open OMA.S_mo_336174

theorem OMA.solution : type_of% @OMA.S_mo_336174.main := by
  intro R _
  have neg_product {A : Type} [CommRing A] (x : A) : x * -x = 0 ↔ x ^ 2 = 0 := by
    rw [mul_neg, neg_eq_zero, pow_two]
  let X : Fin 2 → MvPolynomial (Fin 2) R := MvPolynomial.X
  let T : Polynomial R := Polynomial.X
  let I := Ideal.span ({X 0 + X 1, X 0 * X 1} : Set (MvPolynomial (Fin 2) R))
  let J := Ideal.span ({T ^ 2} : Set (Polynomial R))
  let q := Ideal.Quotient.mkₐ R I
  let p := Ideal.Quotient.mkₐ R J
  have hs : q (X 0) + q (X 1) = 0 := by
    rw [← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hm : q (X 0) * q (X 1) = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hn : q (X 1) = -q (X 0) := by
    simpa only [← add_assoc, neg_add_cancel, zero_add, add_zero] using
      congrArg (fun t => -q (X 0) + t) hs
  have hq : q (X 0) ^ 2 = 0 := by
    rw [hn] at hm
    exact (neg_product (q (X 0))).mp hm
  have hp : p T ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let v : Fin 2 → Polynomial R ⧸ J := fun i => if i = 0 then p T else -p T
  have v0 : v 0 = p T := rfl
  have v1 : v 1 = -p T := rfl
  let a : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R ⧸ J := MvPolynomial.aeval v
  let b : Polynomial R →ₐ[R] MvPolynomial (Fin 2) R ⧸ I := Polynomial.aeval (q (X 0))
  have haX (i : Fin 2) : a (X i) = v i := MvPolynomial.aeval_X v i
  have hbX : b T = q (X 0) := Polynomial.aeval_X _
  have ha : ∀ r ∈ I, a r = 0 := by
    have hle : I ≤ RingHom.ker a.toRingHom := by
      apply Ideal.span_le.mpr
      intro r hr
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      apply RingHom.mem_ker.mpr
      change a r = 0
      rcases hr with rfl | rfl
      · simp only [map_add, haX, v0, v1, add_neg_cancel]
      · rw [map_mul, haX, haX, v0, v1]
        exact (neg_product (p T)).mpr hp
    exact fun r hr => RingHom.mem_ker.mp (hle hr)
  have hb : ∀ r ∈ J, b r = 0 := by
    have hle : J ≤ RingHom.ker b.toRingHom := by
      apply Ideal.span_le.mpr
      intro r hr
      rw [Set.mem_singleton_iff] at hr
      apply RingHom.mem_ker.mpr
      subst r
      change b (T ^ 2) = 0
      rw [map_pow, hbX, hq]
    exact fun r hr => RingHom.mem_ker.mp (hle hr)
  let f := Ideal.Quotient.liftₐ I a ha
  let g := Ideal.Quotient.liftₐ J b hb
  have hf (i : Fin 2) : f (q (X i)) = v i :=
    (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I a ha) (X i)).trans (haX i)
  have hg : g (p T) = q (X 0) :=
    (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J b hb) T).trans hbX
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    change f (g (p T)) = p T
    rw [hg, hf, v0]
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change g (f (q (X i))) = q (X i)
    rw [hf]
    fin_cases i
    · exact hg
    · change g (-p T) = q (X 1)
      rw [map_neg, hg, hn]
