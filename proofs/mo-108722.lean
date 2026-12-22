import OMAStatements.S_mo_108722

/-!
Proof of `OMA.S_mo_108722.main`.

* `toLaurent f` has coefficients only in degrees `≥ 0`, `invert (toLaurent g)` only in degrees
  `≤ 0`; comparing coefficients, `f` and `g` are the same constant.
* For dual numbers the reductions vanish iff that constant is `inr v`.
* `Ω[K[X]⁄K] ≃ K[X]` with `dX ↦ 1` is Mathlib's `KaehlerDifferential.polynomialEquiv`.
* A map `F` with `F (a • d) = a F d` from the `K`-space `Hom(Ω, R)` to `K` cannot be injective:
  with `φ = (dX ↦ 1)` and `ψ = X • φ`, `F (F ψ • φ) = F (F φ • ψ)` although
  `F ψ • φ ≠ F φ • ψ` (evaluate at `dX`: `C β = C α * X` in `K[X] ⊆ R` forces `β = 0`).
-/

namespace OMA.P_mo_108722

open Polynomial LaurentPolynomial

theorem coeff_toLaurent_nat {B : Type} [CommRing B] (f : B[X]) (n : ℕ) :
    (toLaurent f).coeff (n : ℤ) = f.coeff n := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n

theorem coeff_toLaurent_neg {B : Type} [CommRing B] (f : B[X]) (m : ℤ) (hm : m < 0) :
    (toLaurent f).coeff m = 0 := by
  rw [coeff_toLaurent]
  apply Finsupp.mapDomain_notin_range
  rintro ⟨n, rfl⟩
  have h0 : (0 : ℤ) ≤ Nat.castEmbedding n := Int.natCast_nonneg n
  omega

theorem compat_iff {B : Type} [CommRing B] (f g : B[X]) :
    OMA.S_mo_108722.Compatible f g ↔ ∃! b : B, f = Polynomial.C b ∧ g = Polynomial.C b := by
  constructor
  · intro h
    unfold OMA.S_mo_108722.Compatible at h
    have h' : toLaurent g = invert (toLaurent f) := by
      rw [h, involutive_invert]
    have hf : ∀ n : ℕ, 0 < n → f.coeff n = 0 := by
      intro n hn
      rw [← coeff_toLaurent_nat, h, invert_apply]
      exact coeff_toLaurent_neg g _ (by omega)
    have hg : ∀ n : ℕ, 0 < n → g.coeff n = 0 := by
      intro n hn
      rw [← coeff_toLaurent_nat, h', invert_apply]
      exact coeff_toLaurent_neg f _ (by omega)
    have h0 : f.coeff 0 = g.coeff 0 := by
      have := congrArg (fun L : B[T;T⁻¹] => L.coeff 0) h
      simp only [invert_apply, neg_zero] at this
      have e1 := coeff_toLaurent_nat f 0
      have e2 := coeff_toLaurent_nat g 0
      simp only [Nat.cast_zero] at e1 e2
      rw [← e1, ← e2, this]
    have hfC : f = Polynomial.C (f.coeff 0) := by
      ext n
      cases n with
      | zero => simp
      | succ n => rw [coeff_C_succ]; exact hf _ (Nat.succ_pos n)
    have hgC : g = Polynomial.C (f.coeff 0) := by
      ext n
      cases n with
      | zero => rw [coeff_C_zero, h0]
      | succ n => rw [coeff_C_succ]; exact hg _ (Nat.succ_pos n)
    refine ⟨f.coeff 0, ⟨hfC, hgC⟩, fun b' hb' => ?_⟩
    have := congrArg (fun p : B[X] => p.coeff 0) hb'.1
    simpa using this.symm
  · rintro ⟨b, ⟨rfl, rfl⟩, -⟩
    unfold OMA.S_mo_108722.Compatible
    rw [toLaurent_C, invert_C]

end OMA.P_mo_108722

open Polynomial LaurentPolynomial KaehlerDifferential OMA.P_mo_108722 in
theorem OMA.solution : type_of% @OMA.S_mo_108722.main := by
  refine ⟨fun B _ f g => compat_iff f g, fun K _ => ⟨fun f g => ?_, ?_⟩⟩
  · constructor
    · rintro ⟨hc, hf, -⟩
      obtain ⟨b, ⟨rfl, rfl⟩, -⟩ := (compat_iff f g).mp hc
      rw [Polynomial.map_C, Polynomial.C_eq_zero] at hf
      have hb : b = TrivSqZeroExt.inr b.snd := by
        apply TrivSqZeroExt.ext
        · simpa using hf
        · simp
      refine ⟨b.snd, ⟨by rw [← hb], by rw [← hb]⟩, fun v hv => ?_⟩
      have := Polynomial.C_injective hv.1
      rw [this]
      simp
    · rintro ⟨v, ⟨rfl, rfl⟩, -⟩
      refine ⟨(compat_iff _ _).mpr ⟨_, ⟨rfl, rfl⟩, fun b hb => (Polynomial.C_injective hb.1).symm⟩,
        ?_, ?_⟩ <;>
      · rw [Polynomial.map_C]
        simp
  · intro p R
    refine ⟨⟨polynomialEquiv K, by rw [polynomialEquiv_D, derivative_X]⟩, ?_⟩
    intro F hF hinj
    have : p.IsPrime := RingHom.ker_isPrime _
    have hinjR : Function.Injective (algebraMap K[X] R) :=
      IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors p)
    let φ : Ω[K[X]⁄K] →ₗ[K[X]] R :=
      (Algebra.linearMap K[X] R).comp (polynomialEquiv K).toLinearMap
    have hφ : φ (D K K[X] X) = 1 := by
      simp [φ, polynomialEquiv_D]
    let ψ : Ω[K[X]⁄K] →ₗ[K[X]] R := (X : K[X]) • φ
    have hψ : ψ (D K K[X] X) = algebraMap K[X] R X := by
      simp [ψ, hφ, Algebra.smul_def]
    have F0 : F 0 = 0 := by
      have := hF 0 0
      rw [smul_zero, zero_mul] at this
      exact this
    have hne : ∀ d, F d = 0 → d = 0 := fun d hd => hinj (hd.trans F0.symm)
    have hR1 : (1 : R) ≠ 0 := by
      rw [← map_one (algebraMap K[X] R)]
      intro h
      exact one_ne_zero (hinjR (h.trans (map_zero _).symm))
    have hα : F φ ≠ 0 := by
      intro h
      have := congrArg (fun d : Ω[K[X]⁄K] →ₗ[K[X]] R => d (D K K[X] X)) (hne φ h)
      simp only [hφ, LinearMap.zero_apply] at this
      exact hR1 this
    have hβ : F ψ ≠ 0 := by
      intro h
      have := congrArg (fun d : Ω[K[X]⁄K] →ₗ[K[X]] R => d (D K K[X] X)) (hne ψ h)
      simp only [hψ, LinearMap.zero_apply] at this
      exact X_ne_zero (hinjR (this.trans (map_zero _).symm))
    have heq : Polynomial.C (F ψ) • φ = Polynomial.C (F φ) • ψ := by
      apply hinj
      rw [hF, hF, mul_comm]
    have := congrArg (fun d : Ω[K[X]⁄K] →ₗ[K[X]] R => d (D K K[X] X)) heq
    simp only [LinearMap.smul_apply, hφ, hψ, Algebra.smul_def, mul_one] at this
    rw [← map_mul] at this
    have h2 := congrArg (fun q : K[X] => q.coeff 0) (hinjR this)
    simp at h2
    exact hβ h2
