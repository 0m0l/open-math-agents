import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite places, full two-torsion case.  Here `g = (X - r1)(X - r2)(X - r3)` with distinct roots
(from the discriminant).  Evaluation at the three roots gives three jointly injective algebra
maps `L → ℚ(T)`, and `x` is integral over `ℚ[T]` when its three images are.  The vector `ν`
collects the `v`-adic valuations (`WithZero.log`) of the three images at the finitely many
primes `v` of `ℚ[T]` that divide `d`.  When `ν u = 0` and `dᵏ u` is integral, each image of
`u` has valuation at most one at every prime, so it lies in `ℚ[T]`.
-/

open Polynomial IsDedekindDomain

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3

theorem val_core {A : Type*} [CommRing A] [Algebra ℚ[X] A]
    (ψ : Fin 3 → (A →ₐ[ℚ[X]] RatFunc ℚ))
    (hint : ∀ x, (∀ i, IsIntegral ℚ[X] (ψ i x)) → IsIntegral ℚ[X] x) (d : ℚ[X]) (hd : d ≠ 0) :
    ∃ n : ℕ, ∃ ν : A → (Fin n → ℤ),
      (∀ a b a' b' : A, a * a' = 1 → b * b' = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * a) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * a')) →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * b) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * b')) →
        ν (a * b) = ν a + ν b) ∧
      (∀ u v : A, u * v = 1 →
        (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * u) ∧
          IsIntegral ℚ[X] (algebraMap ℚ[X] A d ^ k * v)) →
        ν u = 0 → IsIntegral ℚ[X] u) := by
  classical
  have hspan : Ideal.span {d} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hd
  have hS := Ideal.finite_factors hspan
  let ι := Fin 3 × {w // w ∈ hS.toFinset}
  let e := Fintype.equivFin ι
  let f : A → ι → ℤ := fun x p => WithZero.log (p.2.1.valuation (RatFunc ℚ) (ψ p.1 x))
  refine ⟨Fintype.card ι, fun x j => f x (e.symm j), ?_, ?_⟩
  · intro a b a' b' ha hb _ _
    funext j
    simp only [f, map_mul, Pi.add_apply]
    apply WithZero.log_mul
    · rw [Ne, Valuation.zero_iff]
      intro h0
      have := congrArg (ψ (e.symm j).1) ha
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    · rw [Ne, Valuation.zero_iff]
      intro h0
      have := congrArg (ψ (e.symm j).1) hb
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
  · rintro u v huv ⟨k, hk1, -⟩ h0
    apply hint
    intro i
    have hx0 : ψ i u ≠ 0 := by
      intro h0
      have := congrArg (ψ i) huv
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    have hdk : IsIntegral ℚ[X] (algebraMap ℚ[X] (RatFunc ℚ) d ^ k * ψ i u) := by
      have := hk1.map (ψ i)
      rwa [map_mul, map_pow, AlgHom.commutes] at this
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℚ[X]) (K := RatFunc ℚ)).1 hdk
    suffices hmem : ψ i u ∈ (algebraMap ℚ[X] (RatFunc ℚ)).range by
      obtain ⟨z, hz⟩ := hmem
      rw [← hz]; exact isIntegral_algebraMap
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro w
    by_cases hw : w ∈ {w : HeightOneSpectrum ℚ[X] | w.asIdeal ∣ Ideal.span {d}}
    · have h1 := congrFun h0 (e ⟨i, ⟨w, hS.mem_toFinset.2 hw⟩⟩)
      simp only [Equiv.symm_apply_apply, Pi.zero_apply, f] at h1
      have hne : w.valuation (RatFunc ℚ) (ψ i u) ≠ 0 := by
        rw [Ne, Valuation.zero_iff]; exact hx0
      rw [← WithZero.exp_log hne, h1, WithZero.exp_zero]
    · have hdw : d ∉ w.asIdeal := by
        intro hm; apply hw
        show w.asIdeal ∣ Ideal.span {d}
        rw [Ideal.dvd_span_singleton]; exact hm
      have hv1 : w.valuation (RatFunc ℚ) (algebraMap ℚ[X] (RatFunc ℚ) d) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
        exact hdw
      have hle : w.valuation (RatFunc ℚ) (algebraMap ℚ[X] (RatFunc ℚ) y) ≤ 1 :=
        w.valuation_le_one (K := RatFunc ℚ) y
      rw [hy, map_mul, map_pow, hv1, one_pow, one_mul] at hle
      exact hle

theorem evals (g : (RatFunc ℚ)[X]) (r₁ r₂ r₃ : RatFunc ℚ)
    (hg : g = (X - C r₁) * (X - C r₂) * (X - C r₃))
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    ∃ ψ : Fin 3 → (AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ),
      ∀ x, (∀ i, IsIntegral ℚ[X] (ψ i x)) → IsIntegral ℚ[X] x := by
  have hev : ∀ r, r = r₁ ∨ r = r₂ ∨ r = r₃ →
      g.eval₂ ((IsScalarTower.toAlgHom ℚ[X] (RatFunc ℚ) (RatFunc ℚ) :
        RatFunc ℚ →+* RatFunc ℚ)) r = 0 := by
    intro r hr
    rw [hg, eval₂_mul, eval₂_mul]
    rcases hr with rfl | rfl | rfl <;> simp
  let ψ₁ : AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ :=
    AdjoinRoot.liftAlgHom g _ r₁ (hev r₁ (Or.inl rfl))
  let ψ₂ : AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ :=
    AdjoinRoot.liftAlgHom g _ r₂ (hev r₂ (Or.inr (Or.inl rfl)))
  let ψ₃ : AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ :=
    AdjoinRoot.liftAlgHom g _ r₃ (hev r₃ (Or.inr (Or.inr rfl)))
  have hm₁ : ∀ p, ψ₁ (AdjoinRoot.mk g p) = p.eval r₁ := by
    intro p; simp only [ψ₁, AdjoinRoot.liftAlgHom_mk]; rfl
  have hm₂ : ∀ p, ψ₂ (AdjoinRoot.mk g p) = p.eval r₂ := by
    intro p; simp only [ψ₂, AdjoinRoot.liftAlgHom_mk]; rfl
  have hm₃ : ∀ p, ψ₃ (AdjoinRoot.mk g p) = p.eval r₃ := by
    intro p; simp only [ψ₃, AdjoinRoot.liftAlgHom_mk]; rfl
  have ho₁ : ∀ r, ψ₁ (AdjoinRoot.of g r) = r := by
    intro r; simp only [ψ₁, AdjoinRoot.liftAlgHom_of]; rfl
  have ho₂ : ∀ r, ψ₂ (AdjoinRoot.of g r) = r := by
    intro r; simp only [ψ₂, AdjoinRoot.liftAlgHom_of]; rfl
  have ho₃ : ∀ r, ψ₃ (AdjoinRoot.of g r) = r := by
    intro r; simp only [ψ₃, AdjoinRoot.liftAlgHom_of]; rfl
  have c12 : IsCoprime (X - C r₁) (X - C r₂) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h12).isUnit
  have c13 : IsCoprime (X - C r₁) (X - C r₃) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h13).isUnit
  have c23 : IsCoprime (X - C r₂) (X - C r₃) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h23).isUnit
  have hinjA : ∀ w : AdjoinRoot g, ψ₁ w = 0 → ψ₂ w = 0 → ψ₃ w = 0 → w = 0 := by
    intro w
    induction w using AdjoinRoot.induction_on with
    | ih p =>
      intro e1 e2 e3
      rw [hm₁] at e1
      rw [hm₂] at e2
      rw [hm₃] at e3
      have d1 : (X - C r₁) ∣ p := dvd_iff_isRoot.2 e1
      have d2 : (X - C r₂) ∣ p := dvd_iff_isRoot.2 e2
      have d3 : (X - C r₃) ∣ p := dvd_iff_isRoot.2 e3
      rw [AdjoinRoot.mk_eq_zero, hg]
      exact IsCoprime.mul_dvd (IsCoprime.mul_left c13 c23) (IsCoprime.mul_dvd c12 d1 d2) d3
  have hint : ∀ x : AdjoinRoot g, IsIntegral ℚ[X] (ψ₁ x) → IsIntegral ℚ[X] (ψ₂ x) →
      IsIntegral ℚ[X] (ψ₃ x) → IsIntegral ℚ[X] x := by
    intro x ⟨p₁, hp₁, q₁⟩ ⟨p₂, hp₂, q₂⟩ ⟨p₃, hp₃, q₃⟩
    rw [← aeval_def] at q₁ q₂ q₃
    refine ⟨p₁ * p₂ * p₃, (hp₁.mul hp₂).mul hp₃, ?_⟩
    rw [← aeval_def]
    apply hinjA
    · rw [← Polynomial.aeval_algHom_apply, map_mul, map_mul, q₁, zero_mul, zero_mul]
    · rw [← Polynomial.aeval_algHom_apply, map_mul, map_mul, q₂, mul_zero, zero_mul]
    · rw [← Polynomial.aeval_algHom_apply, map_mul, q₃, mul_zero]
  exact ⟨![ψ₁, ψ₂, ψ₃], fun x h => hint x (h 0) (h 1) (h 2)⟩

theorem three_roots (A B : RatFunc ℚ) (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hc : 2 ≤ Multiset.card (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]).roots) :
    ∃ r₁ r₂ r₃ : RatFunc ℚ, (X ^ 3 + C A * X + C B : (RatFunc ℚ)[X]) =
      (X - C r₁) * (X - C r₂) * (X - C r₃) ∧ r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ := by
  set g : (RatFunc ℚ)[X] := X ^ 3 + C A * X + C B with hg
  have hmon : g.Monic := by rw [hg]; monicity!
  have hdeg : g.natDegree = 3 := by rw [hg]; compute_degree!
  obtain ⟨q, hq, hcd, hqr⟩ := exists_prod_multiset_X_sub_C_mul g
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hmon.ne_zero hq.symm
  have hqd : q.natDegree = 0 := by
    by_contra hne
    have h1 : q.natDegree = 1 := by omega
    obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one
      (by rw [degree_eq_natDegree hq0, h1]; rfl : q.degree = 1)
    have : x ∈ q.roots := (mem_roots hq0).2 hx
    rw [hqr] at this
    exact Multiset.notMem_zero x this
  have hcard : Multiset.card g.roots = 3 := by omega
  have hprod : (g.roots.map fun a => X - C a).prod = g :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hcard, hdeg])
  obtain ⟨r₁, r₂, r₃, hr⟩ := Multiset.card_eq_three.1 hcard
  have hfac : g = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    rw [← hprod, hr]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton]
    ring
  have q0 := congrArg (eval 0) hfac
  have q1 := congrArg (eval 1) hfac
  have q2 := congrArg (eval (-1)) hfac
  simp only [hg, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_sub] at q0 q1 q2
  have hB : B = -(r₁ * r₂ * r₃) := by linear_combination q0
  have he1 : r₃ = -r₁ - r₂ := by linear_combination (q1 + q2) / 2 - q0
  have hA : A = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by linear_combination (q1 - q2) / 2
  have key : 4 * A ^ 3 + 27 * B ^ 2 = -((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
    rw [hA, hB, he1]; ring
  refine ⟨r₁, r₂, r₃, hfac, ?_, ?_, ?_⟩
  · intro h; apply hD; rw [key, h]; ring
  · intro h; apply hD; rw [key, h]; ring
  · intro h; apply hD; rw [key, h]; ring


end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3

open OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro P hP g hcard d hd
  have hΔ : (OMA.S_arxiv_2009_08622.genericCurve P).Δ =
      -16 * (4 * (OMA.S_arxiv_2009_08622.genericCurve P).a₄ ^ 3 +
        27 * (OMA.S_arxiv_2009_08622.genericCurve P).a₆ ^ 2) := by
    have e1 : (OMA.S_arxiv_2009_08622.genericCurve P).a₁ = 0 := rfl
    have e2 : (OMA.S_arxiv_2009_08622.genericCurve P).a₂ = 0 := rfl
    have e3 : (OMA.S_arxiv_2009_08622.genericCurve P).a₃ = 0 := rfl
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, e1, e2, e3]
    ring
  have hD : 4 * (OMA.S_arxiv_2009_08622.genericCurve P).a₄ ^ 3 +
      27 * (OMA.S_arxiv_2009_08622.genericCurve P).a₆ ^ 2 ≠ 0 := by
    intro h0; apply hP; rw [hΔ, h0, mul_zero]
  obtain ⟨r₁, r₂, r₃, hfac, h12, h13, h23⟩ := three_roots _ _ hD hcard
  obtain ⟨ψ, hψ⟩ := evals g r₁ r₂ r₃ hfac h12 h13 h23
  exact val_core ψ hψ d hd
