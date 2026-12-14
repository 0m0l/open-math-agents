import OMAStatements.S_mo_466197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs f
  letI inst : Algebra (MvPolynomial (Fin d) k) A := f.toRingHom.toAlgebra
  constructor
  · rintro ⟨-, hfin⟩ x _
    exact IsIntegral.of_finite (MvPolynomial (Fin d) k) x
  · intro hint
    refine ⟨ha, ?_⟩
    haveI : IsScalarTower k (MvPolynomial (Fin d) k) A :=
      IsScalarTower.of_algebraMap_eq (fun c => by
        show algebraMap k A c = f (algebraMap k (MvPolynomial (Fin d) k) c)
        rw [AlgHom.commutes])
    have htop : Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin k (s : Set A) := by rw [hs]; trivial
      have hle : Algebra.adjoin k (s : Set A) ≤
          (Algebra.adjoin (MvPolynomial (Fin d) k) (s : Set A)).restrictScalars k :=
        Algebra.adjoin_le Algebra.subset_adjoin
      exact hle hx
    have hfg := fg_adjoin_of_finite s.finite_toSet hint
    rw [htop, Algebra.top_toSubmodule] at hfg
    exact ⟨hfg⟩
