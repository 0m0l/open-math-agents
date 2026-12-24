import OMAStatements.S_mo_198233
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

open OMA.S_mo_198233

namespace OMA.P_mo_198233

lemma root_of_factor {A : Type} [CommRing A] [IsLocalRing A]
    (sep : ∀ x : A, (∀ n : ℕ, x ∈ IsLocalRing.maximalIdeal A ^ n) → x = 0)
    (g : Polynomial A) (r : A) (u : PowerSeries A)
    (hr : r ∈ IsLocalRing.maximalIdeal A)
    (h : Polynomial.coeToPowerSeries.ringHom g =
      Polynomial.coeToPowerSeries.ringHom (Polynomial.X - Polynomial.C r) * u) :
    g.eval r = 0 := by
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
    Polynomial.coe_X, Polynomial.coe_C, sub_mul] at h
  have hs (n : ℕ) : (∑ i ∈ Finset.range (n+1), g.coeff i * r ^ i) =
      -(PowerSeries.coeff n u * r ^ (n+1)) := by
    induction n with
    | zero =>
      have hh := congrArg (PowerSeries.coeff 0) h
      simp only [Polynomial.coeff_coe, map_sub, PowerSeries.coeff_zero_X_mul,
        PowerSeries.coeff_C_mul] at hh
      simp [hh]
      ring
    | succ n ih =>
      have hh := congrArg (PowerSeries.coeff (n+1)) h
      simp only [Polynomial.coeff_coe, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C_mul] at hh
      rw [Finset.sum_range_succ, ih, hh, pow_succ r (n+1)]
      ring
  apply sep
  intro k
  let n := max k g.natDegree
  rw [Polynomial.eval_eq_sum_range' (n := n+1) (by dsimp [n]; omega), hs n]
  apply (IsLocalRing.maximalIdeal A ^ k).neg_mem
  apply Ideal.mul_mem_left
  apply Ideal.pow_le_pow_right (show k ≤ n+1 by dsimp [n]; omega)
  exact Ideal.pow_mem_pow hr _

end OMA.P_mo_198233

open OMA.P_mo_198233

theorem OMA.solution : type_of% @OMA.S_mo_198233.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ f g hg
    exact ⟨f.exists_isWeierstrassDivision hg, PowerSeries.exists_isWeierstrassFactorization hg⟩
  · intro A _ _ sep fac
    constructor
    intro f hf a₀ h₀ h₁
    obtain ⟨r,u,hr,hu⟩ := fac (Polynomial.taylor a₀ f)
      (by rwa [Polynomial.taylor_coeff_zero])
      (by rwa [Polynomial.taylor_coeff_one])
    have he := root_of_factor sep _ r u hr hu
    rw [Polynomial.taylor_eval] at he
    refine ⟨r+a₀, he, ?_⟩
    simpa using hr
  · have hp : (Ideal.span ({(5 : ℤ)} : Set ℤ)).IsPrime :=
      Ideal.isPrime_span_singleton_of_prime (Int.prime_iff_natAbs_prime.mpr (by decide))
    refine ⟨hp, ?_⟩
    let I := Ideal.span ({(5 : ℤ)} : Set ℤ)
    letI : I.IsPrime := hp
    let A := Localization.AtPrime I
    change (Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 5 : Polynomial A).coeff 0 ∈
      IsLocalRing.maximalIdeal A ∧
      IsUnit ((Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 5 : Polynomial A).coeff 1) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp
      have h := (IsLocalization.AtPrime.to_map_mem_maximal_iff A I (5 : ℤ)).mpr
        (Ideal.mem_span_singleton_self (5 : ℤ))
      simpa using h
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp
      have h := (IsLocalization.AtPrime.isUnit_to_map_iff A I (4 : ℤ)).mpr
        (show (4 : ℤ) ∈ I.primeCompl by
          rw [Ideal.mem_primeCompl_iff]
          change ¬ (4 : ℤ) ∈ Ideal.span ({(5 : ℤ)} : Set ℤ)
          rw [Ideal.mem_span_singleton]
          decide)
      simpa using h
    · rintro ⟨r,u,hr,hu⟩
      have sep (x : A) (hx : ∀ n : ℕ, x ∈ IsLocalRing.maximalIdeal A ^ n) : x = 0 := by
        have hmem : x ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal A ^ n :=
          Ideal.mem_iInf.mpr hx
        rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top'] at hmem
        simpa using hmem
      have he := root_of_factor sep _ r u hr hu
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at he
      have hunit (y : I.primeCompl) : IsUnit (Int.castRingHom ℚ y) := by
        apply isUnit_iff_ne_zero.mpr
        intro hy
        have hz : (y : ℤ) = 0 := by
          change ((y : ℤ) : ℚ) = 0 at hy
          exact_mod_cast hy
        exact y.property (hz.symm ▸ I.zero_mem)
      let φ : A →+* ℚ := IsLocalization.lift hunit
      have hh := congrArg φ he
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at hh
      nlinarith [sq_nonneg (φ r + 2)]
