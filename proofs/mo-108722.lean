import OMAStatements.S_mo_108722
namespace OMA.P_mo_108722
open OMA.S_mo_108722 Polynomial KaehlerDifferential

theorem coeff_nat {B : Type} [CommRing B] (f : B[X]) (n : ℕ) :
    (toLaurent f).coeff (n : ℤ) = f.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n

theorem coeff_neg {B : Type} [CommRing B] (f : B[X]) (m : ℤ) (hm : m < 0) :
    (toLaurent f).coeff m = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k, rfl⟩
  have : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  simp only [Nat.castEmbedding_apply] at hm
  omega

theorem part1 (B : Type) [CommRing B] (f g : B[X]) :
    Compatible f g ↔ ∃! b : B, f = C b ∧ g = C b := by
  constructor
  · intro h
    have h' : LaurentPolynomial.invert (toLaurent f) = toLaurent g := by
      rw [show toLaurent f = _ from h]; exact LaurentPolynomial.involutive_invert _
    have hf : ∀ n : ℕ, 0 < n → f.coeff n = 0 := by
      intro n hn
      have := congrArg (fun q => q.coeff (n : ℤ)) h
      simp only [coeff_nat, LaurentPolynomial.invert_apply] at this
      rw [this, coeff_neg]; omega
    have hg : ∀ n : ℕ, 0 < n → g.coeff n = 0 := by
      intro n hn
      have := congrArg (fun q => q.coeff (n : ℤ)) h'
      simp only [coeff_nat, LaurentPolynomial.invert_apply] at this
      rw [← this, coeff_neg]; omega
    have h0 : f.coeff 0 = g.coeff 0 := by
      have := congrArg (fun q => q.coeff ((0 : ℕ) : ℤ)) h
      simp only [coeff_nat, LaurentPolynomial.invert_apply] at this
      rw [this]
      simpa using coeff_nat g 0
    have ef : f = C (f.coeff 0) := by
      ext n
      rcases n with _ | n
      · simp
      · rw [hf _ (Nat.succ_pos n), coeff_C]; simp
    have eg : g = C (f.coeff 0) := by
      ext n
      rcases n with _ | n
      · simp [h0]
      · rw [hg _ (Nat.succ_pos n), coeff_C]; simp
    refine ⟨f.coeff 0, ⟨ef, eg⟩, ?_⟩
    rintro b ⟨hb, -⟩
    rw [hb, coeff_C_zero]
  · rintro ⟨b, ⟨rfl, rfl⟩, -⟩
    simp [Compatible, toLaurent_C]

end OMA.P_mo_108722

/-- Compare Laurent coefficients to see compatible pairs are constants; for the stalk, two K-independent homs (1 and X times the coordinate) give a collision for any homogeneous map to K. -/
theorem OMA.solution : type_of% @OMA.S_mo_108722.main := by
  open Polynomial KaehlerDifferential OMA.S_mo_108722 in
  refine ⟨OMA.P_mo_108722.part1, fun K _ => ⟨?_, ?_⟩⟩
  · intro f g
    rw [and_assoc.symm, show (Compatible f g ∧ _) ↔ _ from Iff.rfl]
    constructor
    · rintro ⟨⟨hc, hf0⟩, hg0⟩
      obtain ⟨b, ⟨hf, hg⟩, -⟩ := (OMA.P_mo_108722.part1 _ f g).1 hc
      subst hf hg
      have hb : b.fst = 0 := by
        simpa using hf0
      refine ⟨b.snd, ⟨?_, ?_⟩, ?_⟩
      · congr 1; ext <;> simp [hb]
      · congr 1; ext <;> simp [hb]
      · rintro v ⟨hv, -⟩
        have := congrArg (fun q => (q.coeff 0).snd) hv
        simpa using this.symm
    · rintro ⟨v, ⟨rfl, rfl⟩, -⟩
      refine ⟨⟨(OMA.P_mo_108722.part1 _ _ _).2 ⟨_, ⟨rfl, rfl⟩, fun _ h => C_injective h.1.symm⟩, ?_⟩, ?_⟩ <;>
        simp
  · intro p R
    refine ⟨⟨polynomialEquiv K, by simp [polynomialEquiv_D]⟩, ?_⟩
    intro F hF hinj
    have : p.IsPrime := RingHom.ker_isPrime _
    have hinjR : Function.Injective (algebraMap K[X] R) :=
      IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors p)
    let φ : Ω[K[X]⁄K] →ₗ[K[X]] R :=
      (Algebra.linearMap K[X] R) ∘ₗ (polynomialEquiv K).toLinearMap
    have hφ : ∀ q : K[X], (q • φ) (D K K[X] X) = algebraMap K[X] R q := by
      intro q
      simp [φ, polynomialEquiv_D, Algebra.smul_def]
    have F0 : F 0 = 0 := by
      have := hF 0 0
      simpa using this
    have hne : ∀ q : K[X], q ≠ 0 → F (q • φ) ≠ 0 := by
      intro q hq h
      have h1 : q • φ = 0 := hinj (h.trans F0.symm)
      have h2 := hφ q
      rw [h1, LinearMap.zero_apply] at h2
      exact hq (hinjR (by rw [← h2, map_zero]))
    have hu := hne 1 one_ne_zero
    have hv := hne X X_ne_zero
    have e : C (F ((1 : K[X]) • φ))⁻¹ • ((1 : K[X]) • φ) = C (F (X • φ))⁻¹ • (X • φ) :=
      hinj (by rw [hF, hF, inv_mul_cancel₀ hu, inv_mul_cancel₀ hv])
    rw [smul_smul, smul_smul] at e
    have e2 := hinjR ((hφ _).symm.trans ((congrArg (fun ψ => ψ (D K K[X] X)) e).trans (hφ _)))
    have e3 := congrArg (fun q => q.coeff 1) e2
    simp only [mul_one, coeff_C_mul_X, coeff_C] at e3
    simp at e3
    exact hv e3.symm
