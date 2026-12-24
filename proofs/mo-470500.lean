import OMAStatements.S_mo_470500
import Mathlib

-- Problem: SL_2 -> A^2 is an effective epimorphism in affine schemes (but not surjective on points)
-- Source: https://mathoverflow.net/questions/470500
-- Credit: @yhay81

open OMA.S_mo_470500
open scoped TensorProduct

private lemma coeff_X_pow_mul_mv {k : Type*} [CommRing k] (i : Fin 2) (m : ℕ)
    (f : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.X i ^ m * f).coeff d =
      if m ≤ d i then f.coeff (d - Finsupp.single i m) else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
  by_cases h : Finsupp.single i m ≤ d
  · have hm : m ≤ d i := by simpa using h i
    rw [if_pos h, if_pos hm, one_mul]
  · have hm : ¬ m ≤ d i := by
      intro hle
      apply h
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hle
      · simp [Finsupp.single_eq_of_ne hj]
    rw [if_neg h, if_neg hm]

private lemma cross_mul_eq_factor {k : Type*} [CommRing k] (m n : ℕ)
    (f1 f2 : MvPolynomial (Fin 2) k)
    (h : MvPolynomial.X 1 ^ n * f1 = MvPolynomial.X 0 ^ m * f2) :
    ∃ g : MvPolynomial (Fin 2) k,
      f1 = MvPolynomial.X 0 ^ m * g ∧ f2 = MvPolynomial.X 1 ^ n * g := by
  have hdvd : ∀ d ∈ f1.support, m ≤ d 0 := by
    intro d hd
    by_contra hlt
    push Not at hlt
    let s1 : Fin 2 →₀ ℕ := Finsupp.single 1 n
    have hc := congrArg (MvPolynomial.coeff (d + s1)) h
    rw [coeff_X_pow_mul_mv 1 n f1, coeff_X_pow_mul_mv 0 m f2] at hc
    have h1 : n ≤ (d + s1) 1 := by simp [s1]
    have h0 : ¬ m ≤ (d + s1) 0 := by simp [s1]; omega
    rw [if_pos h1, if_neg h0, add_tsub_cancel_right] at hc
    exact (MvPolynomial.mem_support_iff.mp hd) hc
  let g : MvPolynomial (Fin 2) k :=
    ∑ d ∈ f1.support, MvPolynomial.monomial (d - Finsupp.single 0 m) (f1.coeff d)
  have hf1 : f1 = MvPolynomial.X 0 ^ m * g := by
    conv_lhs => rw [f1.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    let s0 : Fin 2 →₀ ℕ := Finsupp.single 0 m
    exact congrArg (fun s => MvPolynomial.monomial s (f1.coeff d)) (by
      ext j; fin_cases j
      · have e : (s0 + (d - s0)) 0 = m + (d 0 - m) := by simp [s0]
        change d 0 = (s0 + (d - s0)) 0
        rw [e]; exact (Nat.add_sub_of_le (hdvd d hd)).symm
      · have e : (s0 + (d - s0)) 1 = d 1 := by simp [s0]
        change d 1 = (s0 + (d - s0)) 1
        exact e.symm)
  have hcancel_pow : ∀ (i : Fin 2) (r : ℕ) (p q : MvPolynomial (Fin 2) k),
      MvPolynomial.X i ^ r * p = MvPolynomial.X i ^ r * q → p = q := by
    intro i r p q hpq
    ext d
    have hc := congrArg (MvPolynomial.coeff (d + Finsupp.single i r)) hpq
    rw [coeff_X_pow_mul_mv i r p, coeff_X_pow_mul_mv i r q] at hc
    have hle : r ≤ (d + Finsupp.single i r) i := by simp
    rw [if_pos hle, if_pos hle, add_tsub_cancel_right] at hc
    exact hc
  have hf2 : f2 = MvPolynomial.X 1 ^ n * g := by
    apply hcancel_pow 0 m
    rw [← h, hf1]; ring
  exact ⟨g, hf1, hf2⟩

private lemma X_mem_nonZeroDivisors_mv {k : Type*} [CommRing k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ nonZeroDivisors (MvPolynomial (Fin 2) k) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro f hf
  ext d
  let si : Fin 2 →₀ ℕ := Finsupp.single i 1
  have hc := congrArg (MvPolynomial.coeff (d + si)) hf
  rw [mul_comm, ← pow_one (MvPolynomial.X i), coeff_X_pow_mul_mv i 1 f] at hc
  have hle : 1 ≤ (d + si) i := by simp [si]
  rw [if_pos hle, add_tsub_cancel_right, MvPolynomial.coeff_zero] at hc
  exact hc

private lemma bil_eval {R S D : Type*} [CommRing R] [CommRing S] [CommRing D] [Algebra R S]
    (φ1 φ2 : S →+* D) (hφ : ∀ r : R, φ1 (algebraMap R S r) = φ2 (algebraMap R S r))
    (p : S) (hp : p ⊗ₜ[R] (1 : S) = (1 : S) ⊗ₜ[R] p) :
    φ1 p = φ2 p := by
  let _ : Algebra R D := (φ1.comp (algebraMap R S)).toAlgebra
  have hsmul : ∀ (r : R) (d : D), r • d = φ1 (algebraMap R S r) * d := fun _ _ => rfl
  let Bmap : S →ₗ[R] S →ₗ[R] D :=
    { toFun := fun u =>
        { toFun := fun v => φ1 u * φ2 v
          map_add' := fun v1 v2 => by rw [map_add, mul_add]
          map_smul' := fun r v => by
            dsimp only [RingHom.id_apply]
            rw [Algebra.smul_def, map_mul, ← hφ r, hsmul]
            ring }
      map_add' := fun u1 u2 => LinearMap.ext fun v => by
        change φ1 (u1 + u2) * φ2 v = φ1 u1 * φ2 v + φ1 u2 * φ2 v
        rw [map_add, add_mul]
      map_smul' := fun r u => LinearMap.ext fun v => by
        change φ1 (r • u) * φ2 v = r • (φ1 u * φ2 v)
        rw [Algebra.smul_def, map_mul, hsmul]
        ring }
  have := congrArg (TensorProduct.lift Bmap) hp
  simpa [Bmap] using this

private lemma loc_away_eq_zero {R : Type*} [CommRing R] (f q : R)
    (hq : algebraMap R (Localization.Away f) q = 0) : ∃ n : ℕ, f ^ n * q = 0 := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) (Localization.Away f) q).mp hq
  exact ⟨n, hn⟩

private lemma coprime_pow_mul_zero {R : Type*} [CommRing R] {a b q : R}
    (hcop : IsCoprime a b) {r s : ℕ} (hr : a ^ r * q = 0) (hs : b ^ s * q = 0) : q = 0 := by
  have h1 : IsCoprime (a ^ r) b := hcop.pow_left
  obtain ⟨u, v, huv⟩ := h1.pow_right
  calc q = (u * a ^ r + v * b ^ s) * q := by rw [huv, one_mul]
    _ = u * (a ^ r * q) + v * (b ^ s * q) := by ring
    _ = 0 := by rw [hr, hs, mul_zero, mul_zero, add_zero]

private lemma coprime_of_det {R : Type*} [CommRing R] {a b c d : R}
    (h : a * d - b * c = 1) : IsCoprime a b :=
  ⟨d, -c, by rw [mul_comm d a, mul_comm (-c) b, mul_neg, ← sub_eq_add_neg]; exact h⟩

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_470500.main := by
  intro k _ _ halg
  have hmap_eq : ∀ r : A2 k, algebraMap (A2 k) (SL2 k) r = firstRow k r := fun r =>
    congrArg (fun φ : A2 k →+* SL2 k => φ r) halg
  have htower : IsScalarTower k (A2 k) (SL2 k) := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [hmap_eq]
    exact ((firstRow k).commutes c).symm
  let x : A2 k := MvPolynomial.X 0
  let y : A2 k := MvPolynomial.X 1
  let a : SL2 k := Ideal.Quotient.mk _ (MvPolynomial.X 0)
  let b : SL2 k := Ideal.Quotient.mk _ (MvPolynomial.X 1)
  let c : SL2 k := Ideal.Quotient.mk _ (MvPolynomial.X 2)
  let d : SL2 k := Ideal.Quotient.mk _ (MvPolynomial.X 3)
  have hfx : firstRow k x = a := by simp [firstRow, x, a]
  have hfy : firstRow k y = b := by simp [firstRow, y, b]
  have hdet : a * d - b * c = 1 := by
    change Ideal.Quotient.mk _ (MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2) =
      Ideal.Quotient.mk _ 1
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  let Ax := Localization.Away x
  let Ay := Localization.Away y
  let Axy := Localization.Away (x * y)
  let Ba := Localization.Away a
  let Bb := Localization.Away b
  let Bab := Localization.Away (a * b)
  -- Retractions psiA : SL2 k →ₐ[A2 k] Ax and psiB : SL2 k →ₐ[A2 k] Ay
  let ux : Axˣ := (IsLocalization.Away.algebraMap_isUnit (S := Ax) x).unit
  let uy : Ayˣ := (IsLocalization.Away.algebraMap_isUnit (S := Ay) y).unit
  let vA : Fin 4 → Ax
    | 0 => algebraMap (A2 k) Ax x
    | 1 => algebraMap (A2 k) Ax y
    | 2 => 0
    | 3 => (ux⁻¹ : Axˣ).1
  have hvA : MvPolynomial.aeval vA
      (MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1 :
        MvPolynomial (Fin 4) k) = 0 := by
    simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, vA, mul_zero, sub_zero]
    have hux : algebraMap (A2 k) Ax x = (ux : Ax) := rfl
    rw [hux, Units.mul_inv, sub_self]
  let psiA : SL2 k →ₐ[k] Ax :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval vA) (by
      intro f hf
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨q, rfl⟩ := hf
      rw [map_mul, hvA, zero_mul])
  have hpsiA_mk : ∀ f : MvPolynomial (Fin 4) k, psiA (Ideal.Quotient.mk _ f) = MvPolynomial.aeval vA f :=
    fun _ => rfl
  have hpsiA_comp : psiA.comp (firstRow k) = IsScalarTower.toAlgHom k (A2 k) Ax := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    · change psiA (firstRow k (MvPolynomial.X 0)) = algebraMap (A2 k) Ax (MvPolynomial.X 0)
      have hf : firstRow k (MvPolynomial.X 0) = Ideal.Quotient.mk _ (MvPolynomial.X 0) := by
        simp [firstRow]
      rw [hf, hpsiA_mk, MvPolynomial.aeval_X]
    · change psiA (firstRow k (MvPolynomial.X 1)) = algebraMap (A2 k) Ax (MvPolynomial.X 1)
      have hf : firstRow k (MvPolynomial.X 1) = Ideal.Quotient.mk _ (MvPolynomial.X 1) := by
        simp [firstRow]
      rw [hf, hpsiA_mk, MvPolynomial.aeval_X]
  let psiAA : SL2 k →ₐ[A2 k] Ax :=
    { psiA.toRingHom with
      commutes' := fun r => by
        change psiA (algebraMap (A2 k) (SL2 k) r) = algebraMap (A2 k) Ax r
        rw [hmap_eq]
        exact congrArg (fun φ : A2 k →ₐ[k] Ax => φ r) hpsiA_comp }
  let vB : Fin 4 → Ay
    | 0 => algebraMap (A2 k) Ay x
    | 1 => algebraMap (A2 k) Ay y
    | 2 => -(uy⁻¹ : Ayˣ).1
    | 3 => 0
  have hvB : MvPolynomial.aeval vB
      (MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1 :
        MvPolynomial (Fin 4) k) = 0 := by
    simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, vB, mul_zero, zero_sub]
    have huy : algebraMap (A2 k) Ay y = (uy : Ay) := rfl
    rw [huy, mul_neg, neg_neg, Units.mul_inv, sub_self]
  let psiB : SL2 k →ₐ[k] Ay :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval vB) (by
      intro f hf
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨q, rfl⟩ := hf
      rw [map_mul, hvB, zero_mul])
  have hpsiB_mk : ∀ f : MvPolynomial (Fin 4) k, psiB (Ideal.Quotient.mk _ f) = MvPolynomial.aeval vB f :=
    fun _ => rfl
  have hpsiB_comp : psiB.comp (firstRow k) = IsScalarTower.toAlgHom k (A2 k) Ay := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    · change psiB (firstRow k (MvPolynomial.X 0)) = algebraMap (A2 k) Ay (MvPolynomial.X 0)
      have hf : firstRow k (MvPolynomial.X 0) = Ideal.Quotient.mk _ (MvPolynomial.X 0) := by
        simp [firstRow]
      rw [hf, hpsiB_mk, MvPolynomial.aeval_X]
    · change psiB (firstRow k (MvPolynomial.X 1)) = algebraMap (A2 k) Ay (MvPolynomial.X 1)
      have hf : firstRow k (MvPolynomial.X 1) = Ideal.Quotient.mk _ (MvPolynomial.X 1) := by
        simp [firstRow]
      rw [hf, hpsiB_mk, MvPolynomial.aeval_X]
  let psiBA : SL2 k →ₐ[A2 k] Ay :=
    { psiB.toRingHom with
      commutes' := fun r => by
        change psiB (algebraMap (A2 k) (SL2 k) r) = algebraMap (A2 k) Ay r
        rw [hmap_eq]
        exact congrArg (fun φ : A2 k →ₐ[k] Ay => φ r) hpsiB_comp }
  -- Injectivity of A2 k -> Ax and A2 k -> Ay and A2 k -> Axy
  have hx_nzd : x ∈ nonZeroDivisors (A2 k) := X_mem_nonZeroDivisors_mv 0
  have hy_nzd : y ∈ nonZeroDivisors (A2 k) := X_mem_nonZeroDivisors_mv 1
  have hxy_nzd : x * y ∈ nonZeroDivisors (A2 k) := Submonoid.mul_mem _ hx_nzd hy_nzd
  have hpow_x : Submonoid.powers x ≤ nonZeroDivisors (A2 k) := by
    rintro _ ⟨n, rfl⟩; exact Submonoid.pow_mem _ hx_nzd n
  have hpow_y : Submonoid.powers y ≤ nonZeroDivisors (A2 k) := by
    rintro _ ⟨n, rfl⟩; exact Submonoid.pow_mem _ hy_nzd n
  have hpow_xy : Submonoid.powers (x * y) ≤ nonZeroDivisors (A2 k) := by
    rintro _ ⟨n, rfl⟩; exact Submonoid.pow_mem _ hxy_nzd n
  have hinj_Ax : Function.Injective (algebraMap (A2 k) Ax) :=
    IsLocalization.injective Ax hpow_x
  have hinj_Ay : Function.Injective (algebraMap (A2 k) Ay) :=
    IsLocalization.injective Ay hpow_y
  -- 1. Injectivity of firstRow k
  have hinj : Function.Injective (firstRow k) := by
    intro r1 r2 h
    apply hinj_Ax
    have := congrArg psiA h
    change (psiA.comp (firstRow k)) r1 = (psiA.comp (firstRow k)) r2 at this
    rw [hpsiA_comp] at this
    exact this
  -- 2. Maps Ax -> Axy, Ay -> Axy, and Axy ↪ Bab (via retraction Bab → Axy)
  have hAx_unit_xy : IsUnit (algebraMap (A2 k) Axy x) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Axy) (x * y)
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hAy_unit_xy : IsUnit (algebraMap (A2 k) Axy y) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Axy) (x * y)
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  let jx : Ax →ₐ[A2 k] Axy := IsLocalization.Away.liftAlgHom (f := Algebra.ofId (A2 k) Axy) x hAx_unit_xy
  let jy : Ay →ₐ[A2 k] Axy := IsLocalization.Away.liftAlgHom (f := Algebra.ofId (A2 k) Axy) y hAy_unit_xy
  let fBab : A2 k →+* Bab := (algebraMap (SL2 k) Bab).comp (algebraMap (A2 k) (SL2 k))
  have hxy_unit_Bab : IsUnit (fBab (x * y)) := by
    change IsUnit (algebraMap (SL2 k) Bab (algebraMap (A2 k) (SL2 k) (x * y)))
    rw [hmap_eq, map_mul, hfx, hfy]
    exact IsLocalization.Away.algebraMap_isUnit (S := Bab) (a * b)
  let ι_xy : Axy →+* Bab := IsLocalization.Away.lift (g := fBab) (x * y) hxy_unit_Bab
  have hι_xy_map : ∀ r : A2 k, ι_xy (algebraMap (A2 k) Axy r) = fBab r :=
    fun r => IsLocalization.lift_eq (g := fBab) _ r
  have hab_unit_Axy : IsUnit ((jx.comp psiAA) (a * b)) := by
    rw [map_mul]
    have ha' : (jx.comp psiAA) a = algebraMap (A2 k) Axy x := by
      rw [← hfx, ← hmap_eq x]; exact (jx.comp psiAA).commutes x
    have hb' : (jx.comp psiAA) b = algebraMap (A2 k) Axy y := by
      rw [← hfy, ← hmap_eq y]; exact (jx.comp psiAA).commutes y
    rw [ha', hb', ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S := Axy) (x * y)
  let ρ_xy : Bab →+* Axy :=
    IsLocalization.Away.lift (g := (jx.comp psiAA).toRingHom) (a * b) hab_unit_Axy
  have hleft_inv : ∀ z : Axy, ρ_xy (ι_xy z) = z := by
    have hcomp_A2 : ∀ r : A2 k, ρ_xy (ι_xy (algebraMap (A2 k) Axy r)) = algebraMap (A2 k) Axy r := by
      intro r
      rw [hι_xy_map]
      change ρ_xy (algebraMap (SL2 k) Bab (algebraMap (A2 k) (SL2 k) r)) = algebraMap (A2 k) Axy r
      rw [show ρ_xy (algebraMap (SL2 k) Bab (algebraMap (A2 k) (SL2 k) r)) =
        (jx.comp psiAA) (algebraMap (A2 k) (SL2 k) r) from IsLocalization.lift_eq _ _]
      exact (jx.comp psiAA).commutes r
    intro z
    obtain ⟨⟨r, ⟨s, hs⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (x * y)) z
    have hs_eq : z * algebraMap (A2 k) Axy s = algebraMap (A2 k) Axy r := hz
    have hunit_s : IsUnit (algebraMap (A2 k) Axy s) := IsLocalization.map_units Axy ⟨s, hs⟩
    apply hunit_s.mul_right_cancel
    have h1 := congrArg (fun w => ρ_xy (ι_xy w)) hs_eq
    rw [map_mul, map_mul, hcomp_A2, hcomp_A2] at h1
    exact h1.trans hs_eq.symm
  have hinj_ι : Function.Injective ι_xy := Function.LeftInverse.injective hleft_inv
  -- Helper: bilinear map from two A2-compatible ring homs into any ring D
  have hbil_eval : ∀ (D : Type u_1) [CommRing D] (φ1 φ2 : SL2 k →+* D),
      (∀ r : A2 k, φ1 (algebraMap (A2 k) (SL2 k) r) = φ2 (algebraMap (A2 k) (SL2 k) r)) →
      ∀ p : SL2 k, p ⊗ₜ[A2 k] (1 : SL2 k) = (1 : SL2 k) ⊗ₜ[A2 k] p →
      φ1 p = φ2 p := fun _ _ φ1 φ2 hφ p hp => bil_eval φ1 φ2 hφ p hp
  -- Key lemma: every element of SL2 k equalizing includeLeft and includeRight is in range (firstRow k)
  have heq_range : ∀ p : SL2 k,
      p ⊗ₜ[A2 k] (1 : SL2 k) = (1 : SL2 k) ⊗ₜ[A2 k] p →
      ∃ g : A2 k, firstRow k g = p := by
    intro p hp
    have hpA : algebraMap (SL2 k) Bab p = ι_xy (jx (psiAA p)) :=
      hbil_eval Bab (algebraMap (SL2 k) Bab) (ι_xy.comp (jx.comp psiAA).toRingHom)
        (fun r => by
          change fBab r = ι_xy ((jx.comp psiAA) (algebraMap (A2 k) (SL2 k) r))
          rw [(jx.comp psiAA).commutes r, hι_xy_map r]) p hp
    have hpB : algebraMap (SL2 k) Bab p = ι_xy (jy (psiBA p)) :=
      hbil_eval Bab (algebraMap (SL2 k) Bab) (ι_xy.comp (jy.comp psiBA).toRingHom)
        (fun r => by
          change fBab r = ι_xy ((jy.comp psiBA) (algebraMap (A2 k) (SL2 k) r))
          rw [(jy.comp psiBA).commutes r, hι_xy_map r]) p hp
    have hAB : jx (psiAA p) = jy (psiBA p) := hinj_ι (hpA.symm.trans hpB)
    obtain ⟨⟨f1, ⟨_, m, rfl⟩⟩, hf1⟩ := IsLocalization.surj (Submonoid.powers x) (psiAA p)
    obtain ⟨⟨f2, ⟨_, n, rfl⟩⟩, hf2⟩ := IsLocalization.surj (Submonoid.powers y) (psiBA p)
    have hcross_loc : algebraMap (A2 k) Axy (y ^ n * f1) = algebraMap (A2 k) Axy (x ^ m * f2) := by
      have h1 := congrArg jx hf1
      have h2 := congrArg jy hf2
      simp only [map_mul, AlgHom.commutes] at h1 h2
      rw [hAB] at h1
      calc algebraMap (A2 k) Axy (y ^ n * f1)
          = algebraMap (A2 k) Axy (y ^ n) * (jy (psiBA p) * algebraMap (A2 k) Axy (x ^ m)) := by
              rw [map_mul, ← h1]
        _ = (jy (psiBA p) * algebraMap (A2 k) Axy (y ^ n)) * algebraMap (A2 k) Axy (x ^ m) := by ring
        _ = algebraMap (A2 k) Axy f2 * algebraMap (A2 k) Axy (x ^ m) := by rw [h2]
        _ = algebraMap (A2 k) Axy (x ^ m * f2) := by rw [map_mul]; ring
    have hcross : y ^ n * f1 = x ^ m * f2 :=
      IsLocalization.injective Axy hpow_xy hcross_loc
    obtain ⟨g, hg1, hg2⟩ := cross_mul_eq_factor m n f1 f2 hcross
    have hpsiA_g : psiAA p = algebraMap (A2 k) Ax g := by
      have hu : IsUnit (algebraMap (A2 k) Ax (x ^ m)) :=
        (by rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := Ax) x).pow m)
      apply hu.mul_right_cancel
      rw [hf1, hg1, map_mul, mul_comm]
    have hpsiB_g : psiBA p = algebraMap (A2 k) Ay g := by
      have hu : IsUnit (algebraMap (A2 k) Ay (y ^ n)) :=
        (by rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := Ay) y).pow n)
      apply hu.mul_right_cancel
      rw [hf2, hg2, map_mul, mul_comm]
    let fBa : A2 k →+* Ba := (algebraMap (SL2 k) Ba).comp (algebraMap (A2 k) (SL2 k))
    let fBb : A2 k →+* Bb := (algebraMap (SL2 k) Bb).comp (algebraMap (A2 k) (SL2 k))
    have hxa_unit : IsUnit (fBa x) := by
      change IsUnit (algebraMap (SL2 k) Ba (algebraMap (A2 k) (SL2 k) x))
      rw [hmap_eq, hfx]; exact IsLocalization.Away.algebraMap_isUnit (S := Ba) a
    have hyb_unit : IsUnit (fBb y) := by
      change IsUnit (algebraMap (SL2 k) Bb (algebraMap (A2 k) (SL2 k) y))
      rw [hmap_eq, hfy]; exact IsLocalization.Away.algebraMap_isUnit (S := Bb) b
    let ιA : Ax →+* Ba := IsLocalization.Away.lift (g := fBa) x hxa_unit
    let ιB : Ay →+* Bb := IsLocalization.Away.lift (g := fBb) y hyb_unit
    have hq_Ba : algebraMap (SL2 k) Ba (p - firstRow k g) = 0 := by
      have hp_eq := hbil_eval Ba (algebraMap (SL2 k) Ba) (ιA.comp psiAA.toRingHom)
        (fun r => by
          change fBa r = ιA (psiAA (algebraMap (A2 k) (SL2 k) r))
          rw [psiAA.commutes r]; exact (IsLocalization.lift_eq (g := fBa) _ r).symm) p hp
      change algebraMap (SL2 k) Ba p = ιA (psiAA p) at hp_eq
      rw [map_sub, hp_eq, hpsiA_g, show ιA (algebraMap (A2 k) Ax g) = fBa g from
        IsLocalization.lift_eq (g := fBa) _ g]
      change fBa g - algebraMap (SL2 k) Ba (firstRow k g) = 0
      change algebraMap (SL2 k) Ba (algebraMap (A2 k) (SL2 k) g) - algebraMap (SL2 k) Ba (firstRow k g) = 0
      rw [hmap_eq, sub_self]
    have hq_Bb : algebraMap (SL2 k) Bb (p - firstRow k g) = 0 := by
      have hp_eq := hbil_eval Bb (algebraMap (SL2 k) Bb) (ιB.comp psiBA.toRingHom)
        (fun r => by
          change fBb r = ιB (psiBA (algebraMap (A2 k) (SL2 k) r))
          rw [psiBA.commutes r]; exact (IsLocalization.lift_eq (g := fBb) _ r).symm) p hp
      change algebraMap (SL2 k) Bb p = ιB (psiBA p) at hp_eq
      rw [map_sub, hp_eq, hpsiB_g, show ιB (algebraMap (A2 k) Ay g) = fBb g from
        IsLocalization.lift_eq (g := fBb) _ g]
      change algebraMap (SL2 k) Bb (algebraMap (A2 k) (SL2 k) g) - algebraMap (SL2 k) Bb (firstRow k g) = 0
      rw [hmap_eq, sub_self]
    let q : SL2 k := p - firstRow k g
    obtain ⟨r, hr⟩ := loc_away_eq_zero a q hq_Ba
    obtain ⟨s, hs⟩ := loc_away_eq_zero b q hq_Bb
    have hcop : IsCoprime a b := coprime_of_det hdet
    have hq0 : q = 0 := coprime_pow_mul_zero hcop hr hs
    exact ⟨g, (sub_eq_zero.mp hq0).symm⟩
  -- 3. Assemble main conjunction
  refine ⟨hinj, ?_, ?_⟩
  · intro C _ _ h heq
    have hmem : ∀ c : C, ∃ r : A2 k, firstRow k r = h c := fun c => heq_range (h c) (heq c)
    choose gf hgf using hmem
    let g : C →ₐ[k] A2 k :=
      { toFun := gf
        map_one' := hinj (by rw [hgf 1, map_one, map_one])
        map_mul' := fun x y => hinj (by rw [hgf, map_mul, map_mul, hgf, hgf])
        map_zero' := hinj (by rw [hgf 0, map_zero, map_zero])
        map_add' := fun x y => hinj (by rw [hgf, map_add, map_add, hgf, hgf])
        commutes' := fun r => hinj (by rw [hgf, h.commutes, (firstRow k).commutes]) }
    refine ⟨g, AlgHom.ext hgf, ?_⟩
    intro g' hg'
    exact AlgHom.ext fun x => hinj (by
      have := congrArg (fun φ : C →ₐ[k] SL2 k => φ x) hg'
      exact this.trans (hgf x).symm)
  · intro _ hsurj
    obtain ⟨m, hm⟩ := Ideal.exists_maximal k
    let ev0 : A2 k →+* k := MvPolynomial.eval (fun _ => 0)
    let M : Ideal (A2 k) := m.comap ev0
    have hMprime : M.IsPrime := hm.isPrime.comap ev0
    obtain ⟨Q, hQ⟩ := hsurj ⟨M, hMprime⟩
    have hQeq : Q.asIdeal.comap (firstRow k).toRingHom = M := congrArg PrimeSpectrum.asIdeal hQ
    have hxM : x ∈ M := by
      change ev0 x ∈ m
      simp [ev0, x, m.zero_mem]
    have hyM : y ∈ M := by
      change ev0 y ∈ m
      simp [ev0, y, m.zero_mem]
    have haQ : a ∈ Q.asIdeal := by
      rw [← hfx]; rw [← hQeq] at hxM; exact hxM
    have hbQ : b ∈ Q.asIdeal := by
      rw [← hfy]; rw [← hQeq] at hyM; exact hyM
    have h1Q : (1 : SL2 k) ∈ Q.asIdeal := by
      rw [← hdet]
      exact Q.asIdeal.sub_mem (Q.asIdeal.mul_mem_right d haQ) (Q.asIdeal.mul_mem_right c hbQ)
    exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1Q isUnit_one)
