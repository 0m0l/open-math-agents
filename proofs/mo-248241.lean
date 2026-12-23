import OMAStatements.S_mo_248241
import Mathlib.Tactic

open OMA.S_mo_248241 Polynomial

namespace OMA_mo_248241

private lemma rfX_ne_zero (K : Type) [Field K] : rfX K ≠ 0 := by
  intro h
  have h0 : (Polynomial.X : K[X]) = 0 :=
    (IsFractionRing.injective K[X] (RatFunc K)) (by simpa [rfX] using h)
  exact Polynomial.X_ne_zero h0

private lemma rfC_eq_alg_C (K : Type) [Field K] (c : K) :
    rfC K c = algebraMap K[X] (RatFunc K) (Polynomial.C c) := by
  rw [rfC, IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
  rfl

private lemma eval₂_twisted_injective {K : Type} [Field K] (conj : K →+* K)
    (hconj : ∀ c : K, conj (conj c) = c) :
    Function.Injective (Polynomial.eval₂RingHom ((rfC K).comp conj) (-(rfX K)⁻¹)) := by
  have hconj_inj : Function.Injective conj :=
    Function.LeftInverse.injective hconj
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hfnz
  set d := f.natDegree
  have hX : rfX K ≠ 0 := rfX_ne_zero K
  have hmul : (rfX K) ^ d * Polynomial.eval₂ ((rfC K).comp conj) (-(rfX K)⁻¹) f = 0 := by
    have hf' : Polynomial.eval₂ ((rfC K).comp conj) (-(rfX K)⁻¹) f = 0 := hf
    rw [hf', mul_zero]
  let g : K[X] := ∑ i ∈ Finset.range (d + 1),
    Polynomial.C (conj (f.coeff i) * (-1 : K) ^ i) * Polynomial.X ^ (d - i)
  have hpoly : (rfX K) ^ d * Polynomial.eval₂ ((rfC K).comp conj) (-(rfX K)⁻¹) f =
      algebraMap K[X] (RatFunc K) g := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [RingHom.comp_apply, map_mul, map_pow, ← rfC_eq_alg_C]
    have hneg : (-(rfX K)⁻¹) ^ i = rfC K ((-1 : K) ^ i) * ((rfX K) ^ i)⁻¹ := by
      rw [neg_eq_neg_one_mul, mul_pow, inv_pow, map_pow, map_neg, map_one]
    rw [hneg]
    have hpow : (rfX K) ^ d * ((rfX K) ^ i)⁻¹ = (rfX K) ^ (d - i) := by
      have h1 : (rfX K) ^ d = (rfX K) ^ (d - i) * (rfX K) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hid]
      rw [h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hX), mul_one]
    calc (rfX K) ^ d * (rfC K (conj (f.coeff i)) * (rfC K ((-1 : K) ^ i) * ((rfX K) ^ i)⁻¹))
        = rfC K (conj (f.coeff i)) * rfC K ((-1 : K) ^ i) * ((rfX K) ^ d * ((rfX K) ^ i)⁻¹) := by ring
      _ = rfC K (conj (f.coeff i)) * rfC K ((-1 : K) ^ i) * (rfX K) ^ (d - i) := by rw [hpow]
      _ = rfC K (conj (f.coeff i)) * rfC K (-1 : K) ^ i * (algebraMap K[X] (RatFunc K) Polynomial.X) ^ (d - i) := by
          rw [map_pow]
  rw [hpoly] at hmul
  have hg0 : g = 0 := (IsFractionRing.injective K[X] (RatFunc K)) (by simpa using hmul)
  have hcoeff0 : g.coeff 0 = 0 := by rw [hg0, Polynomial.coeff_zero]
  have hgcoeff : g.coeff 0 = conj (f.coeff d) * (-1 : K) ^ d := by
    simp only [g, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro i hi hne
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpos : 0 ≠ d - i := by omega
      simp [hpos]
    · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  rw [hgcoeff] at hcoeff0
  have hfc : conj (f.coeff d) = 0 :=
    (mul_eq_zero.mp hcoeff0).resolve_right (pow_ne_zero d (by simp))
  have hfd : f.coeff d = 0 := hconj_inj (by rw [hfc, map_zero])
  exact Polynomial.leadingCoeff_ne_zero.mpr hfnz hfd

private lemma ratFunc_ringHom_ext {K : Type} [Field K]
    (τ₁ τ₂ : RatFunc K →+* RatFunc K)
    (hC : ∀ c : K, τ₁ (rfC K c) = τ₂ (rfC K c))
    (hX : τ₁ (rfX K) = τ₂ (rfX K)) :
    τ₁ = τ₂ := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
  ext1
  · ext c
    simp only [RingHom.comp_apply]
    simpa [rfC_eq_alg_C] using hC c
  · simp only [RingHom.comp_apply]
    exact hX

private lemma main_proof :
    ∀ (K : Type) [Field K] (conj : K →+* K) (I : K),
      (∀ c : K, conj (conj c) = c) →
      I * I = -1 →
      conj I = -I →
      (∀ a b : K, conj a = a → conj b = b → a * a + b * b ≠ -1) →
      (∃ σ : RatFunc K →+* RatFunc K,
        (∀ c : K, σ (rfC K c) = rfC K (conj c)) ∧
        σ (rfX K) = -(rfX K)⁻¹ ∧
        rfX K * σ (rfX K) = -1 ∧
        (∀ r : RatFunc K, σ (σ r) = r) ∧
        (∀ f g : Polynomial K, g ≠ 0 →
          σ (algebraMap (Polynomial K) (RatFunc K) f /
             algebraMap (Polynomial K) (RatFunc K) g) =
          Polynomial.eval₂ ((rfC K).comp conj) (-(rfX K)⁻¹) f /
          Polynomial.eval₂ ((rfC K).comp conj) (-(rfX K)⁻¹) g) ∧
        (∀ τ : RatFunc K →+* RatFunc K,
          (∀ c : K, τ (rfC K c) = rfC K (conj c)) →
          τ (rfX K) = -(rfX K)⁻¹ →
          τ = σ) ∧
        (∀ r : RatFunc K,
          ∃ r₁ r₂ : RatFunc K,
            σ r₁ = r₁ ∧ σ r₂ = r₂ ∧ r = r₁ + rfC K I * r₂ ∧
            ∀ s₁ s₂ : RatFunc K,
              σ s₁ = s₁ → σ s₂ = s₂ → r = s₁ + rfC K I * s₂ →
              s₁ = r₁ ∧ s₂ = r₂) ∧
        (let X : RatFunc K := (rfX K - (rfX K)⁻¹) / rfC K 2
         let Y : RatFunc K := rfC K I * (rfX K + (rfX K)⁻¹) / rfC K 2
         σ X = X ∧ σ Y = Y ∧
         X * X + Y * Y + 1 = 0 ∧
         X - rfC K I * Y = rfX K ∧
         X + rfC K I * Y = σ (rfX K))) ∧
      (∃ σ₀ : RatFunc K →+* RatFunc K,
        (∀ c : K, σ₀ (rfC K c) = rfC K (conj c)) ∧
        σ₀ (rfX K) = rfX K ∧
        (∀ r : RatFunc K, σ₀ (σ₀ r) = r) ∧
        rfX K * σ₀ (rfX K) ≠ -1) ∧
      (let M : (K × K) × (K × K) := ((0, -1), (1, 0))
       matMul2 M (matConj2 conj M) = ((-1, 0), (0, -1)) ∧
       ¬ ∃ (A : (K × K) × (K × K)) (lam : K),
         A.1.1 * A.2.2 - A.1.2 * A.2.1 ≠ 0 ∧
         lam ≠ 0 ∧
         matMul2 A M = matScale2 lam (matConj2 conj A)) := by
  intro K _ conj I hconj hI2 hconjI hsum
  have h2K : (2 : K) ≠ 0 := by
    intro h2
    have h1 : (1 : K) * 1 + 0 * 0 = -1 := by
      have hneg : (1 : K) = -1 :=
        eq_neg_of_add_eq_zero_left (by rw [← one_add_one_eq_two] at h2; exact h2)
      rw [mul_one, mul_zero, add_zero]
      exact hneg
    exact hsum 1 0 (map_one conj) (map_zero conj) h1
  have hIK : I ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hI2
    exact one_ne_zero (neg_eq_zero.mp hI2.symm)
  have h2RF : (rfC K 2 : RatFunc K) ≠ 0 := by
    intro h0
    exact h2K ((rfC K).injective (by simpa using h0))
  have hIRF : (rfC K I : RatFunc K) ≠ 0 := by
    intro h0
    exact hIK ((rfC K).injective (by simpa using h0))
  have hIRF2 : rfC K I * rfC K I = -1 := by
    rw [← map_mul, hI2, map_neg, map_one]
  have hXne : rfX K ≠ 0 := rfX_ne_zero K
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1-3: twisted involution σ
    let φ : K[X] →+* RatFunc K := Polynomial.eval₂RingHom ((rfC K).comp conj) (-(rfX K)⁻¹)
    let σ : RatFunc K →+* RatFunc K := IsFractionRing.lift (eval₂_twisted_injective conj hconj)
    have hσ_alg : ∀ f : K[X], σ (algebraMap K[X] (RatFunc K) f) = φ f :=
      fun f => IsFractionRing.lift_algebraMap (eval₂_twisted_injective conj hconj) f
    have hσC : ∀ c : K, σ (rfC K c) = rfC K (conj c) := by
      intro c
      rw [rfC_eq_alg_C, hσ_alg]
      simp [φ]
    have hσX : σ (rfX K) = -(rfX K)⁻¹ := by
      rw [rfX, hσ_alg]
      simp [φ]
    have hXσX : rfX K * σ (rfX K) = -1 := by
      rw [hσX, mul_neg, mul_inv_cancel₀ hXne]
    have hσ_inv : ∀ r : RatFunc K, σ (σ r) = r := by
      have hcomp : σ.comp σ = RingHom.id (RatFunc K) := by
        apply ratFunc_ringHom_ext
        · intro c
          rw [RingHom.comp_apply, RingHom.id_apply, hσC, hσC, hconj]
        · rw [RingHom.comp_apply, RingHom.id_apply, hσX, map_neg, map_inv₀, hσX,
            inv_neg, neg_neg, inv_inv]
      intro r
      exact RingHom.congr_fun hcomp r
    have hσ_div : ∀ f g : K[X], g ≠ 0 →
        σ (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g) =
        Polynomial.eval₂ ((rfC K).comp conj) (-(rfX K)⁻¹) f /
        Polynomial.eval₂ ((rfC K).comp conj) (-(rfX K)⁻¹) g := by
      intro f g _
      rw [map_div₀, hσ_alg, hσ_alg]
      rfl
    have hσ_uniq : ∀ τ : RatFunc K →+* RatFunc K,
        (∀ c : K, τ (rfC K c) = rfC K (conj c)) →
        τ (rfX K) = -(rfX K)⁻¹ →
        τ = σ := by
      intro τ hτC hτX
      apply ratFunc_ringHom_ext
      · intro c; rw [hτC, hσC]
      · rw [hτX, hσX]
    refine ⟨σ, hσC, hσX, hXσX, hσ_inv, hσ_div, hσ_uniq, ?_, ?_⟩
    · -- Galois descent decomposition
      intro r
      refine ⟨(r + σ r) / rfC K 2, (r - σ r) / (rfC K 2 * rfC K I), ?_, ?_, ?_, ?_⟩
      · rw [map_div₀, map_add, hσ_inv, hσC, map_ofNat, add_comm]
      · rw [map_div₀, map_sub, hσ_inv, map_mul, hσC, hσC, map_ofNat, hconjI, map_neg]
        field_simp
        ring
      · field_simp
        have h2eq : (rfC K 2 : RatFunc K) = 2 := map_ofNat (rfC K) 2
        rw [h2eq]; ring
      · intro s₁ s₂ hs₁ hs₂ hr
        have hσr : σ r = s₁ - rfC K I * s₂ := by
          rw [hr, map_add, map_mul, hs₁, hs₂, hσC, hconjI, map_neg, neg_mul, sub_eq_add_neg]
        have h2eq : (rfC K 2 : RatFunc K) = 2 := map_ofNat (rfC K) 2
        constructor
        · field_simp
          rw [hσr, hr, h2eq]; ring
        · field_simp
          rw [hσr, hr, h2eq]; ring
    · -- X and Y generators
      dsimp only
      have h2eq : (rfC K 2 : RatFunc K) = 2 := map_ofNat (rfC K) 2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [map_div₀, map_sub, map_inv₀, hσX, hσC, map_ofNat]
        field_simp; ring
      · rw [map_div₀, map_mul, map_add, map_inv₀, hσX, hσC, hσC, hconjI, map_neg, map_ofNat]
        field_simp; ring
      · field_simp
        rw [h2eq]
        linear_combination (rfX K ^ 4 + 2 * rfX K ^ 2 + 1) * hIRF2
      · field_simp
        rw [h2eq]
        linear_combination -(rfX K ^ 2 + 1) * hIRF2
      · rw [hσX]
        field_simp
        rw [h2eq]
        linear_combination (rfX K ^ 2 + 1) * hIRF2
  · -- Part 4: untwisted involution σ₀
    have hconj_inj : Function.Injective conj :=
      Function.LeftInverse.injective hconj
    let φ₀ : K[X] →+* RatFunc K :=
      (algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom conj)
    have hφ₀_inj : Function.Injective φ₀ :=
      (IsFractionRing.injective K[X] (RatFunc K)).comp (Polynomial.map_injective conj hconj_inj)
    let σ₀ : RatFunc K →+* RatFunc K := IsFractionRing.lift hφ₀_inj
    have hσ₀_alg : ∀ f : K[X], σ₀ (algebraMap K[X] (RatFunc K) f) = φ₀ f :=
      fun f => IsFractionRing.lift_algebraMap hφ₀_inj f
    have hσ₀C : ∀ c : K, σ₀ (rfC K c) = rfC K (conj c) := by
      intro c
      rw [rfC_eq_alg_C, hσ₀_alg]
      simp [φ₀, rfC_eq_alg_C]
    have hσ₀X : σ₀ (rfX K) = rfX K := by
      rw [rfX, hσ₀_alg]
      simp [φ₀]
    refine ⟨σ₀, hσ₀C, hσ₀X, ?_, ?_⟩
    · have hcomp : σ₀.comp σ₀ = RingHom.id (RatFunc K) := by
        apply ratFunc_ringHom_ext
        · intro c
          rw [RingHom.comp_apply, RingHom.id_apply, hσ₀C, hσ₀C, hconj]
        · rw [RingHom.comp_apply, RingHom.id_apply, hσ₀X, hσ₀X]
      intro r
      exact RingHom.congr_fun hcomp r
    · rw [hσ₀X]
      intro hsq
      have h0 : algebraMap K[X] (RatFunc K) (Polynomial.X ^ 2 + 1) = 0 := by
        simp only [map_add, map_pow, map_one]
        have : rfX K ^ 2 = -1 := by rw [sq]; exact hsq
        rw [this, neg_add_cancel]
      have hp0 : (Polynomial.X ^ 2 + 1 : K[X]) = 0 :=
        (IsFractionRing.injective K[X] (RatFunc K)) (by simpa using h0)
      have hc2 : ((Polynomial.X ^ 2 + 1 : K[X]).coeff 2) = 0 := by rw [hp0]; simp
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc2
  · -- Part 5: Möbius 1-cocycle non-triviality
    dsimp only
    constructor
    · simp [matMul2, matConj2]
    · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, lam, hdet, hlam, heq⟩
      simp only [matMul2, matScale2, matConj2, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩
      simp only [mul_zero, zero_add, add_zero, mul_neg, mul_one] at h11 h12 h21 h22
      -- h11 : b = lam * conj a, h12 : -a = lam * conj b
      -- h21 : d = lam * conj c, h22 : -c = lam * conj d
      have ha : (lam * conj lam) * a = -a := by
        have hcb : conj b = conj lam * a := by
          rw [h11, map_mul, hconj]
        rw [hcb] at h12
        linear_combination -h12
      have hc : (lam * conj lam) * c = -c := by
        have hcd : conj d = conj lam * c := by
          rw [h21, map_mul, hconj]
        rw [hcd] at h22
        linear_combination -h22
      have hlam_norm : lam * conj lam = -1 := by
        by_cases ha0 : a ≠ 0
        · apply mul_right_cancel₀ ha0
          simpa using ha
        · push Not at ha0
          have hc0 : c ≠ 0 := by
            intro hc0
            apply hdet
            simp [ha0, hc0]
          apply mul_right_cancel₀ hc0
          simpa using hc
      let u : K := (lam + conj lam) / 2
      let v : K := (lam - conj lam) / (2 * I)
      have hu : conj u = u := by
        simp only [u, map_div₀, map_add, hconj, map_ofNat, add_comm]
      have hv : conj v = v := by
        simp only [v, map_div₀, map_sub, hconj, map_mul, map_ofNat, hconjI]
        field_simp; ring
      have huv : u * u + v * v = -1 := by
        have hcalc : u * u + v * v = lam * conj lam := by
          dsimp only [u, v]
          field_simp
          linear_combination ((lam - conj lam) ^ 2) * hI2
        rw [hcalc, hlam_norm]
      exact hsum u v hu hv huv

end OMA_mo_248241

theorem OMA.solution : type_of% @OMA.S_mo_248241.main :=
  OMA_mo_248241.main_proof
