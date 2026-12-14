import OMAStatements.S_oeis_a330221

-- Credit: @nixhound
-- The small-split-prime bound is Lemma 2.1 of "Split Primes and the Exponent of
-- Imaginary Quadratic Class Groups", https://www.preprints.org/manuscript/202611.1131.
-- The forward implication was proposed in @perturbedmuffin's desk note #606520.

open scoped Matrix NumberField nonZeroDivisors
open Module

namespace OMA.R_oeis_a330221_R1

open OMA.S_oeis_a330221

private theorem trace_sq {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A ^ 2).trace = A.trace ^ 2 - 2 * A.det := by
  simp [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.det_fin_two]
  ring

private theorem discr_one_element {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (b : Basis (Fin 2) R S) (x : S) :
    Algebra.discr R (![1, x] : Fin 2 → S) =
      (Algebra.trace R S x) ^ 2 - 4 * Algebra.norm R x := by
  have hone : Algebra.trace R S 1 = 2 := by
    simpa [two_nsmul] using Algebra.trace_algebraMap_of_basis b (1 : R)
  have htrace : Algebra.trace R S (x * x) =
      (Algebra.trace R S x) ^ 2 - 2 * Algebra.norm R x := by
    simp only [Algebra.trace_eq_matrix_trace b, Algebra.norm_eq_matrix_det b, map_mul]
    simpa only [pow_two] using trace_sq (Algebra.leftMulMatrix b x)
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hone, htrace]
  ring

private theorem quadratic_relation {S : Type*} [CommRing S] (b : Basis (Fin 2) ℤ S) (x : S) :
    x ^ 2 - (Algebra.trace ℤ S x : S) * x + (Algebra.norm ℤ x : S) = 0 := by
  let _ : Module.Free ℤ S := Module.Free.of_basis b
  let _ : Module.Finite ℤ S := Module.Finite.of_basis b
  have h := Algebra.aeval_self_charpoly_lmul (R := ℤ) x
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℤ S x) b, ← Algebra.leftMulMatrix_apply b,
    Matrix.charpoly_fin_two, ← Algebra.trace_eq_matrix_trace b, ← Algebra.norm_eq_matrix_det b] at h
  simpa only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    eq_intCast (algebraMap ℤ S)] using h

/-- A nonzero ideal of norm `p` whose square is principal and not contained in `(p)`
forces the quadratic discriminant bound. -/
private theorem norm_square_discr_bound {K : Type} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hD : NumberField.discr K < 0)
    (p : ℕ) {P : Ideal (𝓞 K)} (hPnorm : P.absNorm = p)
    (hPnot : ¬ P ^ 2 ≤ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)))
    (hprincipal : (P ^ 2).IsPrincipal) : -NumberField.discr K ≤ 4 * (p : ℤ) ^ 2 := by
  classical
  obtain ⟨α, hα⟩ := hprincipal.principal
  change P ^ 2 = Ideal.span {α} at hα
  have hnorm : (Algebra.norm ℤ α).natAbs = p ^ 2 := by
    rw [← Ideal.absNorm_span_singleton, ← hα, map_pow, hPnorm]
  let b₀ := NumberField.RingOfIntegers.basis K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_basis b₀, NumberField.RingOfIntegers.rank, hdeg]
  let b : Basis (Fin 2) ℤ (𝓞 K) := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let d := (b.toMatrix (![1, α] : Fin 2 → 𝓞 K)).det
  let t := Algebra.trace ℤ (𝓞 K) α
  let m := Algebra.norm ℤ α
  have hdisc : t ^ 2 - 4 * m = d ^ 2 * NumberField.discr K := by
    have h := Algebra.discr_of_matrix_vecMul b (b.toMatrix (![1, α] : Fin 2 → 𝓞 K))
    rw [Basis.toMatrix_map_vecMul, NumberField.discr_eq_discr K b, discr_one_element b α] at h
    exact h
  have hmcast : (m.natAbs : ℤ) = (p : ℤ) ^ 2 := by exact_mod_cast hnorm
  have hdet : d ≠ 0 := by
    intro hd
    have ht : t ^ 2 = 4 * m := by simpa [hd, sub_eq_zero] using hdisc
    have hm : 0 ≤ m := by nlinarith only [ht, sq_nonneg t]
    have hmp : m = (p : ℤ) ^ 2 := (Int.natAbs_of_nonneg hm).symm.trans hmcast
    have htsq : t ^ 2 = (2 * (p : ℤ)) ^ 2 := by
      rw [ht, hmp]
      ring
    obtain ⟨r, hrtrace, hrnorm, hrspan⟩ : ∃ r : ℤ, t = 2 * r ∧ m = r ^ 2 ∧
        Ideal.span ({(r : 𝓞 K)} : Set (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp htsq with hp | hp
      · exact ⟨p, hp, hmp, by rw [Int.cast_natCast]⟩
      · refine ⟨-(p : ℤ), by linarith only [hp], by simpa only [neg_sq] using hmp, ?_⟩
        rw [Int.cast_neg, Int.cast_natCast, Ideal.span_singleton_neg]
    have hrel : α ^ 2 - (t : 𝓞 K) * α + (m : 𝓞 K) = 0 := quadratic_relation b α
    rw [hrtrace, hrnorm] at hrel
    push_cast at hrel
    have hsq : (α - (r : 𝓞 K)) ^ 2 = 0 := by linear_combination hrel
    have heq : α = (r : 𝓞 K) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact hPnot (le_of_eq (hα.trans (by rw [heq, hrspan])))
  have hdb : 0 ≤ d ^ 2 - 1 := by
    have := sq_pos_of_ne_zero hdet
    omega
  have hmul := mul_nonpos_of_nonpos_of_nonneg hD.le hdb
  have hnormle : m ≤ (p : ℤ) ^ 2 := by
    rw [← hmcast]
    exact Int.le_natAbs
  nlinarith only [hdisc, hmul, hnormle, sq_nonneg t]

/-- The residue criterion realizes a split prime by an ideal of norm `p`.
Its square is not contained in `(p)` because it is not contained in the other prime. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → NumberField.discr K < 0 →
    ∀ p : ℕ, p.Prime → Splits (NumberField.discr K) p →
      ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.absNorm = p ∧
        ¬ P ^ 2 ≤ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))

/-- The converse at the smaller splitting bound. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → NumberField.discr K < 0 →
    (∀ p : ℕ, p.Prime → 4 * (p : ℤ) ^ 2 < -NumberField.discr K →
      ¬ Splits (NumberField.discr K) p) →
      ∀ x : ClassGroup (𝓞 K), x ^ 2 = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330221.main := by
  intro split converse K _ _ hdeg hD
  refine ⟨?_, converse K hdeg hD⟩
  intro hexp p hp hb hsplit
  obtain ⟨P, _, hPnorm, hPnot⟩ := split K hdeg hD p hp hsplit
  have hPne : P ≠ 0 := by
    intro heq
    have hzero : 0 = p := by simpa [heq] using hPnorm
    exact hp.ne_zero hzero.symm
  have hPnz : P ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hPne
  have hcls : ClassGroup.mk0 ⟨P ^ 2, pow_mem hPnz 2⟩ = 1 := by
    rw [← SubmonoidClass.mk_pow P hPnz 2, map_pow]
    exact hexp (ClassGroup.mk0 ⟨P, hPnz⟩)
  have hPprincipal := (ClassGroup.mk0_eq_one_iff (pow_mem hPnz 2)).mp hcls
  exact (not_le_of_gt hb) (norm_square_discr_bound hdeg hD p hPnorm hPnot hPprincipal)

end OMA.R_oeis_a330221_R1
