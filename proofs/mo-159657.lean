import OMAStatements.S_mo_159657
import Mathlib.Algebra.Group.PUnit
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
The rank-one trivial lattice for the trivial group over the 2-adic integers
has height and defect both zero. Its invertible endomorphisms have traces
generating the unit ideal, while all other traces lie in the maximal ideal.
This refutes the unrestricted inequality in the source's final question.
The example has height zero and leaves the positive-height question open.
-/

open OMA.S_mo_159657

namespace KnorrCounterexample

private theorem rankOneKnorr {O G : Type} [CommRing O] [IsLocalRing O] [Group G]
    (ρ : G →* Mat O 1) : isKnorr ρ := by
  have hunit : traceIdeal ρ IsUnit = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    exact Ideal.subset_span ⟨1, by simp, isUnit_one, by simp⟩
  have hnon : traceIdeal ρ (fun A => ¬ IsUnit A) ≤ IsLocalRing.maximalIdeal O := by
    apply Ideal.span_le.mpr
    rintro _ ⟨A, _, hA, rfl⟩
    change ¬ IsUnit A.trace
    rw [Matrix.trace_fin_one, ← Matrix.det_fin_one A]
    exact fun h => hA (A.isUnit_iff_isUnit_det.mpr h)
  unfold isKnorr
  rw [hunit]
  exact lt_of_le_of_lt hnon (lt_top_iff_ne_top.mpr (IsLocalRing.maximalIdeal.isMaximal O).ne_top)

private theorem trivialBlock (O : Type) [CommRing O] [IsDomain O] :
    blockIdem (1 : MonoidAlgebra O Unit) := by
  refine ⟨one_ne_zero, ⟨one_mul 1, fun x => (one_mul x).trans (mul_one x).symm⟩, ?_⟩
  intro c hc _
  let e : MonoidAlgebra O Unit ≃+* O := MonoidAlgebra.uniqueRingEquiv Unit
  have hi : e c * e c = e c := by rw [← map_mul, hc.1]
  have hz : e c * (e c - 1) = 0 := by rw [mul_sub, hi, mul_one, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (e.injective (h.trans e.map_zero.symm))
  · exact Or.inr (e.injective ((sub_eq_zero.mp h).trans e.map_one.symm))

private theorem trivialDefect (O : Type) [CommRing O] [IsLocalRing O] :
    hasDefect (1 : MonoidAlgebra O Unit) 2 0 := by
  constructor
  · refine ⟨⊥, ?_, 1, ?_, ?_⟩
    · simp
    · rw [MonoidAlgebra.coeff_one_one]
      exact fun h => (IsLocalRing.maximalIdeal.isMaximal O).ne_top
        ((Ideal.eq_top_iff_one _).mpr h)
    · simp
  · intro P k hcard _
    have hcard' : Nat.card P = 1 := Nat.card_unique
    by_contra! hk
    have hpow : 1 < 2 ^ k := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega)
    omega

end KnorrCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159657.main) := by
  intro claim
  let ρ : Unit →* Mat (PadicInt 2) 1 := 1
  have hres : (2 : PadicInt 2) ∈ IsLocalRing.maximalIdeal (PadicInt 2) := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have h := claim (PadicInt 2) Unit 2 Nat.prime_two hres 1 ρ 1 0 0 0 (by decide)
    (KnorrCounterexample.rankOneKnorr ρ) (KnorrCounterexample.trivialBlock _)
    (by
      simp only [belongs, Fintype.sum_unique]
      change (1 : MonoidAlgebra (PadicInt 2) Unit).coeff (1 : Unit) •
        (1 : Mat (PadicInt 2) 1) = 1
      rw [MonoidAlgebra.coeff_one_one, one_smul])
    (KnorrCounterexample.trivialDefect _) (by simp [exactPower]) (by simp [exactPower])
  omega
