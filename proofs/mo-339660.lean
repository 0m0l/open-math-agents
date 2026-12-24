import OMAStatements.S_mo_339660
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.SimpleRing.DivisionRing

theorem OMA.solution : type_of% @OMA.S_mo_339660.main := by
  intro A _ _ _
  obtain ⟨n, p, hp⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := A)).mp inferInstance
  haveI : Countable (MvPolynomial (Fin n) ℤ) :=
    (AddMonoidAlgebra.coeff_injective (R := ℤ) (M := Fin n →₀ ℕ)).countable
  haveI : Countable A := hp.countable
  have noReal (f : ℝ →+* A) : False :=
    not_countable (RingHom.injective f).countable
  exact ⟨⟨noReal⟩, ⟨fun f => noReal (f.comp Complex.ofRealHom)⟩⟩
