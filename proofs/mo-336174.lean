import OMAStatements.S_mo_336174
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

open scoped Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_336174.main := by
  intro R _
  set I : Ideal (MvPolynomial (Fin 2) R) :=
    Ideal.span ({MvPolynomial.X 0 + MvPolynomial.X 1,
      MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) R))
  set J : Ideal R[X] := Ideal.span ({Polynomial.X ^ 2} : Set R[X])
  let xbar : R[X] ⧸ J := Ideal.Quotient.mk J Polynomial.X
  let f : MvPolynomial (Fin 2) R →ₐ[R] R[X] ⧸ J :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then xbar else -xbar)
  have hf : ∀ p ∈ I, f p = 0 := by
    have hle : I ≤ RingHom.ker f.toRingHom := by
      rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · change f (MvPolynomial.X 0 + MvPolynomial.X 1) = 0
        simp [f]
      · change f (MvPolynomial.X 0 * MvPolynomial.X 1) = 0
        have hx2 : xbar ^ 2 = 0 := by
          change Ideal.Quotient.mk J (Polynomial.X ^ 2) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        simp only [f, map_mul, MvPolynomial.aeval_X, if_true, show (1 : Fin 2) ≠ 0 by decide,
          if_false]
        calc xbar * -xbar = -(xbar ^ 2) := by ring
          _ = 0 := by rw [hx2, neg_zero]
    exact fun p hp => hle hp
  let φ : (MvPolynomial (Fin 2) R ⧸ I) →ₐ[R] (R[X] ⧸ J) := Ideal.Quotient.liftₐ I f hf
  let y0 : MvPolynomial (Fin 2) R ⧸ I := Ideal.Quotient.mk I (MvPolynomial.X 0)
  let g : R[X] →ₐ[R] (MvPolynomial (Fin 2) R ⧸ I) := Polynomial.aeval y0
  have hg : ∀ q ∈ J, g q = 0 := by
    have hle : J ≤ RingHom.ker g.toRingHom := by
      rw [Ideal.span_le]
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      change g (Polynomial.X ^ 2) = 0
      simp only [g, map_pow, Polynomial.aeval_X]
      change Ideal.Quotient.mk I (MvPolynomial.X 0 ^ 2) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have h1 : MvPolynomial.X (R := R) (0 : Fin 2) + MvPolynomial.X 1 ∈ I :=
        Ideal.subset_span (Set.mem_insert _ _)
      have h2 : MvPolynomial.X (R := R) (0 : Fin 2) * MvPolynomial.X 1 ∈ I :=
        Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have heq : MvPolynomial.X (R := R) (0 : Fin 2) ^ 2 =
          MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1) -
          MvPolynomial.X 0 * MvPolynomial.X 1 := by ring
      rw [heq]
      exact I.sub_mem (I.mul_mem_left _ h1) h2
    exact fun q hq => hle hq
  let ψ : (R[X] ⧸ J) →ₐ[R] (MvPolynomial (Fin 2) R ⧸ I) := Ideal.Quotient.liftₐ J g hg
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext R
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
    change φ (ψ (Ideal.Quotient.mk J Polynomial.X)) = Ideal.Quotient.mk J Polynomial.X
    rw [show ψ (Ideal.Quotient.mk J Polynomial.X) = g Polynomial.X from rfl]
    simp only [g, Polynomial.aeval_X, y0]
    rw [show φ (Ideal.Quotient.mk I (MvPolynomial.X 0)) = f (MvPolynomial.X 0) from rfl]
    simp [f, xbar]
  · apply Ideal.Quotient.algHom_ext R
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      change ψ (φ (Ideal.Quotient.mk I (MvPolynomial.X 0))) = Ideal.Quotient.mk I (MvPolynomial.X 0)
      rw [show φ (Ideal.Quotient.mk I (MvPolynomial.X 0)) = f (MvPolynomial.X 0) from rfl]
      simp only [f, MvPolynomial.aeval_X, if_true, xbar]
      rw [show ψ (Ideal.Quotient.mk J Polynomial.X) = g Polynomial.X from rfl]
      simp [g, y0]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      change ψ (φ (Ideal.Quotient.mk I (MvPolynomial.X 1))) = Ideal.Quotient.mk I (MvPolynomial.X 1)
      have hsum : Ideal.Quotient.mk I (MvPolynomial.X 0) +
          Ideal.Quotient.mk I (MvPolynomial.X 1) = 0 := by
        rw [← map_add]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
      have hneg : Ideal.Quotient.mk I (MvPolynomial.X 1) =
          -Ideal.Quotient.mk I (MvPolynomial.X 0) :=
        eq_neg_of_add_eq_zero_right hsum
      rw [show φ (Ideal.Quotient.mk I (MvPolynomial.X 1)) = f (MvPolynomial.X 1) from rfl]
      simp only [f, MvPolynomial.aeval_X, show (1 : Fin 2) ≠ 0 by decide, if_false, xbar, map_neg]
      rw [show ψ (Ideal.Quotient.mk J Polynomial.X) = g Polynomial.X from rfl]
      simp [g, y0, hneg]
