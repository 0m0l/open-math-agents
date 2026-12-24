import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite places, cubic field case (`g` has no root in `K`, so `g` is irreducible and
`L = K[θ]/(g)` is a field).  The integral closure `O` of `ℚ[T]` in `L` is a Dedekind domain
with fraction field `L`.  The vector `ν` collects the `v`-adic valuations (`WithZero.log`) at
the finitely many primes `v` of `O` dividing `d`.  When `ν u = 0` and `dᵏ u` lies in `O`,
`u` has valuation at most one at every prime of `O`, so `u` lies in `O`.
-/

open Polynomial IsDedekindDomain

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

theorem val_ded {L O : Type*} [Field L] [CommRing O] [IsDedekindDomain O] [Algebra O L]
    [IsFractionRing O L] [Algebra ℚ[X] L] [Algebra ℚ[X] O] [IsScalarTower ℚ[X] O L]
    (hO : ∀ x : L, IsIntegral ℚ[X] x → x ∈ (algebraMap O L).range)
    (hO' : ∀ x : O, IsIntegral ℚ[X] (algebraMap O L x))
    (d : ℚ[X]) (hd : algebraMap ℚ[X] O d ≠ 0) :
    ∃ n : ℕ, ∃ ν : L → (Fin n → ℤ),
      (∀ a b a' b' : L, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : L, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] L d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u) := by
  classical
  set dO := algebraMap ℚ[X] O d with hdO
  have hdL : algebraMap ℚ[X] L d = algebraMap O L dO := IsScalarTower.algebraMap_apply _ _ _ d
  have hspan : Ideal.span {dO} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hd
  have hS := Ideal.finite_factors hspan
  let ι := {w // w ∈ hS.toFinset}
  let e := Fintype.equivFin ι
  let f : L → ι → ℤ := fun x p => WithZero.log (p.1.valuation L x)
  refine ⟨Fintype.card ι, fun x j => f x (e.symm j), ?_, ?_⟩
  · intro a b a' b' ha hb _ _
    funext j
    simp only [f, map_mul, Pi.add_apply]
    apply WithZero.log_mul
    · rw [Ne, Valuation.zero_iff]
      exact left_ne_zero_of_mul_eq_one ha
    · rw [Ne, Valuation.zero_iff]
      exact left_ne_zero_of_mul_eq_one hb
  · rintro u v huv ⟨k, hk1, -⟩ h0
    have hx0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
    obtain ⟨y, hy⟩ := hO _ hk1
    suffices hmem : u ∈ (algebraMap O L).range by
      obtain ⟨z, hz⟩ := hmem
      rw [← hz]; exact hO' z
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro w
    by_cases hw : w ∈ {w : HeightOneSpectrum O | w.asIdeal ∣ Ideal.span {dO}}
    · have h1 := congrFun h0 (e ⟨w, hS.mem_toFinset.2 hw⟩)
      simp only [Equiv.symm_apply_apply, Pi.zero_apply, f] at h1
      have hne : w.valuation L u ≠ 0 := by
        rw [Ne, Valuation.zero_iff]; exact hx0
      rw [← WithZero.exp_log hne, h1, WithZero.exp_zero]
    · have hdw : dO ∉ w.asIdeal := by
        intro hm; apply hw
        show w.asIdeal ∣ Ideal.span {dO}
        rw [Ideal.dvd_span_singleton]; exact hm
      have hv1 : w.valuation L (algebraMap O L dO) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
        exact hdw
      have hle : w.valuation L (algebraMap O L y) ≤ 1 := w.valuation_le_one (K := L) y
      rw [hy, map_mul, map_pow, hdL, hv1, one_pow, one_mul] at hle
      exact hle

theorem gen (A B : RatFunc ℚ)
    (h0 : (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]).roots = 0)
    (d : ℚ[X]) (hd : d ≠ 0) :
    let g : (RatFunc ℚ)[X] := X ^ 3 + C A * X + C B
    ∃ n : ℕ, ∃ ν : AdjoinRoot g → (Fin n → ℤ),
      (∀ a b a' b' : AdjoinRoot g, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : AdjoinRoot g, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u) := by
  intro g
  have hg : g = X ^ 3 + C A * X + C B := rfl
  have hdeg : g.natDegree = 3 := by rw [hg]; compute_degree!
  have hmon : g.Monic := by rw [hg]; monicity!
  have hirr : Irreducible g := by
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    exact h0
  haveI : Fact (Irreducible g) := ⟨hirr⟩
  letI : Field (AdjoinRoot g) := AdjoinRoot.instField
  haveI : FiniteDimensional (RatFunc ℚ) (AdjoinRoot g) :=
    (AdjoinRoot.powerBasis hmon.ne_zero).finite
  haveI : IsDedekindDomain (integralClosure ℚ[X] (AdjoinRoot g)) :=
    integralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) (AdjoinRoot g)
  haveI : IsFractionRing (integralClosure ℚ[X] (AdjoinRoot g)) (AdjoinRoot g) :=
    integralClosure.isFractionRing_of_finite_extension (RatFunc ℚ) (AdjoinRoot g)
  have hδ : algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ≠ 0 := by
    intro h
    apply hd
    have h' : algebraMap ℚ[X] (AdjoinRoot g) d = 0 := by
      have := congrArg (fun x : integralClosure ℚ[X] (AdjoinRoot g) => (x : AdjoinRoot g)) h
      simpa using this
    rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (AdjoinRoot g)] at h'
    have h'' : algebraMap ℚ[X] (RatFunc ℚ) d = 0 :=
      (map_eq_zero_iff (algebraMap (RatFunc ℚ) (AdjoinRoot g))
        (algebraMap (RatFunc ℚ) (AdjoinRoot g)).injective).mp h'
    exact (map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp h''
  exact val_ded (O := integralClosure ℚ[X] (AdjoinRoot g))
    (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun x => x.2) d hδ

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro P _ g h0 d hd
  exact OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.gen _ _ h0 d hd
