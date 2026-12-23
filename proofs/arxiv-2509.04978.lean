import OMAStatements.S_arxiv_2509_04978
import Mathlib

open scoped TensorProduct

namespace OMA.P_arxiv_2509_04978

theorem coeff_gae {G B : Type*} [Group G] [Fintype G] [CommRing B] (a : G → B) (g : G) :
    (OMA.S_arxiv_2509_04978.groupAlgebraElement a).coeff g = a g := by
  simp [OMA.S_arxiv_2509_04978.groupAlgebraElement, MonoidAlgebra.coeff_ofCoeff]

theorem ext' {G B : Type*} [Group G] [CommRing B] {x y : MonoidAlgebra B G}
    (h : ∀ g, x.coeff g = y.coeff g) : x = y :=
  MonoidAlgebra.coeff_injective (Finsupp.ext h)

theorem trace_pi {G B : Type*} [Fintype G] [DecidableEq G] [CommRing B] (f : G → B) :
    Algebra.trace B (G → B) f = ∑ g, f g := by
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun B G), Matrix.trace]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  simp

theorem trace_eq {G B : Type*} [Group G] [Fintype G] [CommRing B] {K : Type*} [Field K]
    [Algebra K B] [Module.Finite K B] [MulSemiringAction G B]
    (split : B ⊗[K] B ≃ₐ[B] (G → B)) (hs : ∀ (z : B) (g : G), split (1 ⊗ₜ[K] z) g = g • z)
    (y : B) : algebraMap K B (Algebra.trace K B y) = ∑ g : G, g • y := by
  classical
  have h1 : Algebra.trace B (B ⊗[K] B) (1 ⊗ₜ y) = algebraMap K B (Algebra.trace K B y) := by
    rw [Algebra.trace_apply, Algebra.trace_apply, ← Algebra.baseChange_lmul,
      LinearMap.trace_baseChange]
  rw [← h1, ← Algebra.trace_eq_of_algEquiv split, trace_pi]
  simp [hs]

end OMA.P_arxiv_2509_04978

open OMA.P_arxiv_2509_04978 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_04978.main := by
  intro G B _ _ _ K _ _ _ _ _ split hs x
  classical
  refine ⟨fun h => ?_, ?_⟩
  · apply ext'
    intro g
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply]
    simp only [OMA.S_arxiv_2509_04978.resolvent, coeff_gae, one_mul, mul_inv_rev, inv_inv,
      mul_smul]
  · apply ext'
    intro g
    rw [coeff_gae, trace_eq split hs, MonoidAlgebra.coeff_mul]
    simp only [OMA.S_arxiv_2509_04978.reverseIndices, OMA.S_arxiv_2509_04978.resolvent,
      coeff_gae]
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [coeff_gae]
    rw [← Equiv.sum_comp (Equiv.inv G)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [coeff_gae, Equiv.inv_apply, inv_inv]
    rw [Finset.sum_eq_single (a * g)]
    · simp [mul_smul, smul_mul']
    · intro b _ hb
      rw [if_neg]
      intro hab
      apply hb
      rw [← hab]
      group
    · simp
