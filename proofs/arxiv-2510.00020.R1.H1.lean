import OMAReductions.R_arxiv_2510_00020_R1

-- Proof of step H1 of arxiv-2510.00020.R1: irreducibility in Z[X] of the monic
-- residual Cauchy polynomials Q_p for all primes 11 <= p <= 31
-- (p in {11, 13, 17, 19, 23, 29, 31}, degrees 6, 6, 12, 12, 18, 24, 24).
-- Uses the Two-Prime Dedekind Degree-Split Theorem ([3m, 3m] vs [2m, 2m, 2m])
-- together with kernel-verified linear-Frobenius Rabin irreducibility certificates.
-- Credit: @dynamicwebpaige

namespace OMA.P_arxiv_2510_00020_R1_H1

open Polynomial

/-! ### Part 1: Two-Prime Dedekind Irreducibility Criterion for degree 6m -/

private lemma natDegree_eq_zero_of_isUnit_poly {R : Type*} [CommRing R] [Nontrivial R]
    [NoZeroDivisors R] {f : Polynomial R} (hf : IsUnit f) : f.natDegree = 0 := by
  rcases Polynomial.isUnit_iff.mp hf with ⟨r, _, rfl⟩
  exact Polynomial.natDegree_C r

private lemma natDegree_dvd_mul_two_irred {K : Type*} [Field K] {A f₁ f₂ : Polynomial K}
    (hf₁ : Irreducible f₁) (hf₂ : Irreducible f₂) (hA : A ∣ f₁ * f₂) :
    A.natDegree = 0 ∨ A.natDegree = f₁.natDegree ∨
      A.natDegree = f₂.natDegree ∨ A.natDegree = f₁.natDegree + f₂.natDegree := by
  have hf₁p : Prime f₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf₁
  have hprod0 : f₁ * f₂ ≠ 0 := mul_ne_zero hf₁.ne_zero hf₂.ne_zero
  have hA0 : A ≠ 0 := fun h => hprod0 (zero_dvd_iff.mp (h ▸ hA))
  rcases hA with ⟨C, hAC⟩
  have hC0 : C ≠ 0 := fun h => hprod0 (by simp [hAC, h])
  have hdvd : f₁ ∣ A * C := ⟨f₂, hAC.symm⟩
  rcases hf₁p.dvd_or_dvd hdvd with ⟨B, rfl⟩ | ⟨D, rfl⟩
  · have hB0 : B ≠ 0 := right_ne_zero_of_mul hA0
    have hBC : f₂ = B * C := mul_left_cancel₀ hf₁.ne_zero (by rw [← mul_assoc]; exact hAC)
    rcases hf₂.isUnit_or_isUnit hBC with hBu | hCu
    · right; left
      rw [natDegree_mul hf₁.ne_zero hB0, natDegree_eq_zero_of_isUnit_poly hBu, add_zero]
    · right; right; right
      have hBdeg : B.natDegree = f₂.natDegree := by
        rw [hBC, natDegree_mul hB0 hC0, natDegree_eq_zero_of_isUnit_poly hCu, add_zero]
      rw [natDegree_mul hf₁.ne_zero hB0, hBdeg]
  · have hD0 : D ≠ 0 := right_ne_zero_of_mul hC0
    have hAD : f₂ = A * D := mul_left_cancel₀ hf₁.ne_zero (by
      calc f₁ * f₂ = A * (f₁ * D) := hAC
        _ = f₁ * (A * D) := by ring)
    rcases hf₂.isUnit_or_isUnit hAD with hAu | hDu
    · left
      exact natDegree_eq_zero_of_isUnit_poly hAu
    · right; right; left
      rw [hAD, natDegree_mul hA0 hD0, natDegree_eq_zero_of_isUnit_poly hDu, add_zero]

private lemma natDegree_dvd_mul_three_irred_eq {K : Type*} [Field K] {A g₁ g₂ g₃ : Polynomial K}
    {d : ℕ} (hg₁ : Irreducible g₁) (hg₂ : Irreducible g₂) (hg₃ : Irreducible g₃)
    (hd₁ : g₁.natDegree = d) (hd₂ : g₂.natDegree = d) (hd₃ : g₃.natDegree = d)
    (hA : A ∣ g₁ * g₂ * g₃) :
    A.natDegree = 0 ∨ A.natDegree = d ∨ A.natDegree = 2 * d ∨ A.natDegree = 3 * d := by
  have hg₁p : Prime g₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg₁
  have hprod0 : g₁ * g₂ * g₃ ≠ 0 := mul_ne_zero (mul_ne_zero hg₁.ne_zero hg₂.ne_zero) hg₃.ne_zero
  have hA0 : A ≠ 0 := fun h => hprod0 (zero_dvd_iff.mp (h ▸ hA))
  rcases hA with ⟨C, hAC⟩
  have hdvd : g₁ ∣ A * C := ⟨g₂ * g₃, by rw [← mul_assoc]; exact hAC.symm⟩
  rcases hg₁p.dvd_or_dvd hdvd with ⟨B, rfl⟩ | ⟨D, rfl⟩
  · have hB0 : B ≠ 0 := right_ne_zero_of_mul hA0
    have hB : B ∣ g₂ * g₃ := ⟨C, mul_left_cancel₀ hg₁.ne_zero (by
      calc g₁ * (g₂ * g₃) = g₁ * g₂ * g₃ := by ring
        _ = g₁ * B * C := hAC
        _ = g₁ * (B * C) := by ring)⟩
    have hdeg := natDegree_dvd_mul_two_irred hg₂ hg₃ hB
    rw [natDegree_mul hg₁.ne_zero hB0, hd₁]
    rw [hd₂, hd₃] at hdeg
    omega
  · have hA23 : A ∣ g₂ * g₃ := ⟨D, mul_left_cancel₀ hg₁.ne_zero (by
      calc g₁ * (g₂ * g₃) = g₁ * g₂ * g₃ := by ring
        _ = A * (g₁ * D) := hAC
        _ = g₁ * (A * D) := by ring)⟩
    have hdeg := natDegree_dvd_mul_two_irred hg₂ hg₃ hA23
    rw [hd₂, hd₃] at hdeg
    omega

/-- Two-Prime Dedekind Irreducibility Theorem for monic integer polynomials of degree `6 * m`. -/
theorem irreducible_of_two_primes_six {Q : Polynomial ℤ} {m ℓ₁ ℓ₂ : ℕ}
    [Fact ℓ₁.Prime] [Fact ℓ₂.Prime]
    (hm : 1 ≤ m) (hQmonic : Q.Monic) (hQdeg : Q.natDegree = 6 * m)
    {f₁ f₂ : Polynomial (ZMod ℓ₁)}
    (hf₁ : Irreducible f₁) (hf₂ : Irreducible f₂)
    (hdf₁ : f₁.natDegree = 3 * m) (hdf₂ : f₂.natDegree = 3 * m)
    (hfac₁ : Q.map (Int.castRingHom (ZMod ℓ₁)) = f₁ * f₂)
    {g₁ g₂ g₃ : Polynomial (ZMod ℓ₂)}
    (hg₁ : Irreducible g₁) (hg₂ : Irreducible g₂) (hg₃ : Irreducible g₃)
    (hdg₁ : g₁.natDegree = 2 * m) (hdg₂ : g₂.natDegree = 2 * m) (hdg₃ : g₃.natDegree = 2 * m)
    (hfac₂ : Q.map (Int.castRingHom (ZMod ℓ₂)) = g₁ * g₂ * g₃) :
    Irreducible Q := by
  refine ⟨?_, ?_⟩
  · intro hQu
    have h0 := natDegree_eq_zero_of_isUnit_poly hQu
    omega
  · intro A B hAB
    have hA0 : A ≠ 0 := fun h => hQmonic.ne_zero (by simp [hAB, h])
    have hB0 : B ≠ 0 := fun h => hQmonic.ne_zero (by simp [hAB, h])
    have hlead : A.leadingCoeff * B.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hAB, hQmonic.leadingCoeff]
    have hAu_lc : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlead⟩
    have hBu_lc : IsUnit B.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, by rw [mul_comm]; exact hlead⟩
    have hA_deg_map : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        (A.map (Int.castRingHom (ZMod ℓ))).natDegree = A.natDegree := by
      intro ℓ _
      refine le_antisymm natDegree_map_le ?_
      refine le_natDegree_of_ne_zero ?_
      rw [coeff_map]
      exact (hAu_lc.map (Int.castRingHom (ZMod ℓ))).ne_zero
    have hA1 : A.map (Int.castRingHom (ZMod ℓ₁)) ∣ f₁ * f₂ := by
      rw [← hfac₁, hAB, Polynomial.map_mul]
      exact dvd_mul_right _ _
    have hA2 : A.map (Int.castRingHom (ZMod ℓ₂)) ∣ g₁ * g₂ * g₃ := by
      rw [← hfac₂, hAB, Polynomial.map_mul]
      exact dvd_mul_right _ _
    have h1 := natDegree_dvd_mul_two_irred hf₁ hf₂ hA1
    rw [hA_deg_map ℓ₁, hdf₁, hdf₂] at h1
    have h2 := natDegree_dvd_mul_three_irred_eq hg₁ hg₂ hg₃ hdg₁ hdg₂ hdg₃ hA2
    rw [hA_deg_map ℓ₂] at h2
    have hAdeg_or : A.natDegree = 0 ∨ A.natDegree = 6 * m := by omega
    rcases hAdeg_or with hA0deg | hA6m
    · left
      have hAC : A = C A.leadingCoeff := by
        rw [leadingCoeff, hA0deg]
        exact eq_C_of_natDegree_eq_zero hA0deg
      rw [hAC]
      exact isUnit_C.mpr hAu_lc
    · right
      have hsum : A.natDegree + B.natDegree = 6 * m := by
        rw [← natDegree_mul hA0 hB0, ← hAB, hQdeg]
      have hB0deg : B.natDegree = 0 := by omega
      have hBC : B = C B.leadingCoeff := by
        rw [leadingCoeff, hB0deg]
        exact eq_C_of_natDegree_eq_zero hB0deg
      rw [hBC]
      exact isUnit_C.mpr hBu_lc

/-! ### Part 2: Rabin Irreducibility Criterion over `ZMod ℓ` -/

private lemma iterate_fix_gcd {α : Type*} {f : α → α} (hf : Function.Injective f) (x : α) :
    ∀ n : ℕ, ∀ a b : ℕ, a + b ≤ n → f^[a] x = x → f^[b] x = x → f^[Nat.gcd a b] x = x
  | 0, a, b, hle, ha, _ => by
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [ha0, hb0]
  | n + 1, a, b, hle, ha, hb => by
    by_cases ha0 : a = 0
    · subst ha0
      simpa using hb
    · by_cases hb0 : b = 0
      · subst hb0
        simpa using ha
      · by_cases hab : a ≤ b
        · have hdiff : f^[b - a] x = x := by
            apply hf.iterate a
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab, hb, ha]
          have hstep := iterate_fix_gcd hf x n a (b - a) (by omega) ha hdiff
          rwa [Nat.gcd_sub_self_right hab] at hstep
        · have hba : b ≤ a := by omega
          have hdiff : f^[a - b] x = x := by
            apply hf.iterate b
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hba, ha, hb]
          have hstep := iterate_fix_gcd hf x n (a - b) b (by omega) hdiff hb
          rwa [Nat.gcd_sub_self_left hba] at hstep

private lemma iterate_fix_mul {α : Type*} {f : α → α} {x : α} {g : ℕ}
    (hg : f^[g] x = x) : ∀ t : ℕ, f^[g * t] x = x
  | 0 => rfl
  | t + 1 => by
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, iterate_fix_mul hg t, hg]

private lemma iterate_pow_apply {K : Type*} [CommRing K] (ℓ : ℕ) (x : K) :
    ∀ k : ℕ, (fun y : K => y ^ ℓ)^[k] x = x ^ (ℓ ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_pow_apply ℓ x k, ← pow_mul, pow_succ]

/-- Rabin irreducibility criterion for monic polynomials over `ZMod ℓ`. -/
theorem irreducible_of_rabin {ℓ D : ℕ} [Fact ℓ.Prime] {h : Polynomial (ZMod ℓ)}
    (hD : 1 ≤ D) (hmonic : h.Monic) (hdeg : h.natDegree = D)
    (hdvd : h ∣ X ^ (ℓ ^ D) - X)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ D → IsCoprime h (X ^ (ℓ ^ (D / r)) - X)) :
    Irreducible h := by
  by_contra hnot
  have hnotu : ¬ IsUnit h := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit_poly hu
    omega
  have hfac : ∃ a b : Polynomial (ZMod ℓ), h = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra hno
    push Not at hno
    exact hnot ⟨hnotu, fun {a b} hab => by
      by_cases ha : IsUnit a
      · exact Or.inl ha
      · exact Or.inr (hno a b hab ha)⟩
  rcases hfac with ⟨a, b, hab, ha_notu, hb_notu⟩
  have ha0 : a ≠ 0 := fun h0 => hmonic.ne_zero (by simp [hab, h0])
  have hb0 : b ≠ 0 := fun h0 => hmonic.ne_zero (by simp [hab, h0])
  have ha_pos : 1 ≤ a.natDegree := by
    by_contra hlt
    have ha_deg0 : a.natDegree = 0 := by omega
    have haC : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero ha_deg0
    have ha_c0 : a.coeff 0 ≠ 0 := fun hc => ha0 (by rw [haC, hc, map_zero])
    exact ha_notu (by rw [haC]; exact isUnit_C.mpr (IsUnit.mk0 _ ha_c0))
  have hb_pos : 1 ≤ b.natDegree := by
    by_contra hlt
    have hb_deg0 : b.natDegree = 0 := by omega
    have hbC : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero hb_deg0
    have hb_c0 : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [hbC, hc, map_zero])
    exact hb_notu (by rw [hbC]; exact isUnit_C.mpr (IsUnit.mk0 _ hb_c0))
  have hsum_deg : a.natDegree + b.natDegree = D := by
    rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  rcases WfDvdMonoid.exists_irreducible_factor ha_notu ha0 with ⟨q, hq_irr, hq_dvd_a⟩
  have hq_dvd_h : q ∣ h := dvd_trans hq_dvd_a ⟨b, hab⟩
  have hq_deg_le : q.natDegree ≤ a.natDegree := natDegree_le_of_dvd hq_dvd_a ha0
  have hq_deg_pos : 1 ≤ q.natDegree := by
    by_contra hlt
    have hq_deg0 : q.natDegree = 0 := by omega
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq_deg0
    have hq_c0 : q.coeff 0 ≠ 0 := fun hc => hq_irr.ne_zero (by rw [hqC, hc, map_zero])
    exact hq_irr.not_isUnit (by rw [hqC]; exact isUnit_C.mpr (IsUnit.mk0 _ hq_c0))
  have hq_deg_lt : q.natDegree < D := by omega
  -- Work in the finite field K = AdjoinRoot q of cardinality ℓ ^ q.natDegree.
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let K := AdjoinRoot q
  let α : K := AdjoinRoot.root q
  let pb : PowerBasis (ZMod ℓ) K := AdjoinRoot.powerBasis hq_irr.ne_zero
  have : Module.Finite (ZMod ℓ) K := pb.finite
  have : Finite K := Module.finite_of_finite (ZMod ℓ)
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = ℓ ^ q.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod ℓ) (V := K), ZMod.card, pb.finrank,
      AdjoinRoot.powerBasis_dim]
  have hα_d : α ^ (ℓ ^ q.natDegree) = α := by
    rw [← hcard]
    exact FiniteField.pow_card α
  have hmk_h : AdjoinRoot.mk q h = 0 := by
    rcases hq_dvd_h with ⟨c, rfl⟩
    simp [AdjoinRoot.mk_self]
  have hα_D : α ^ (ℓ ^ D) = α := by
    have hmk_sub : AdjoinRoot.mk q (X ^ (ℓ ^ D) - X) = 0 := by
      rcases hdvd with ⟨c, hc⟩
      rw [hc, map_mul, hmk_h, zero_mul]
    simp only [map_sub, map_pow, AdjoinRoot.mk_X] at hmk_sub
    exact sub_eq_zero.mp hmk_sub
  have : CharP K ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) K).injective ℓ
  have hfr_inj : Function.Injective (fun y : K => y ^ ℓ) := by
    intro x y hxy
    dsimp only at hxy
    have hsub : (x - y) ^ ℓ = 0 := by
      rw [sub_pow_char, hxy, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have hfix_d : (fun y : K => y ^ ℓ)^[q.natDegree] α = α := by
    rw [iterate_pow_apply]
    exact hα_d
  have hfix_D : (fun y : K => y ^ ℓ)^[D] α = α := by
    rw [iterate_pow_apply]
    exact hα_D
  set g := Nat.gcd q.natDegree D
  have hfix_g : (fun y : K => y ^ ℓ)^[g] α = α :=
    iterate_fix_gcd hfr_inj α (q.natDegree + D) q.natDegree D le_rfl hfix_d hfix_D
  have hg_dvd_D : g ∣ D := Nat.gcd_dvd_right q.natDegree D
  have hg_le : g ≤ q.natDegree := Nat.gcd_le_left D (by omega)
  have hg_lt_D : g < D := by omega
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd_D (by omega)
  have hqD_ge2 : 2 ≤ D / g := by
    have hmul : g * (D / g) = D := Nat.mul_div_cancel' hg_dvd_D
    nlinarith
  set r := (D / g).minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd_quot : r ∣ D / g := Nat.minFac_dvd (D / g)
  have hr_dvd_D : r ∣ D := dvd_trans hr_dvd_quot (Nat.div_dvd_of_dvd hg_dvd_D)
  have hg_dvd_Dr : g ∣ D / r := by
    rcases hr_dvd_quot with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : r * (g * t) = D := by
      calc r * (g * t) = g * (r * t) := by ring
        _ = g * (D / g) := by rw [← ht]
        _ = D := Nat.mul_div_cancel' hg_dvd_D
    have hr0 : 0 < r := hr_prime.pos
    exact Nat.div_eq_of_eq_mul_right hr0 hmul.symm
  rcases hg_dvd_Dr with ⟨t, ht⟩
  have hα_Dr : α ^ (ℓ ^ (D / r)) = α := by
    rw [← iterate_pow_apply, ht]
    exact iterate_fix_mul hfix_g t
  rcases hcop r hr_prime hr_dvd_D with ⟨u, v, huv⟩
  have hmk1 := congrArg (AdjoinRoot.mk q) huv
  simp only [map_add, map_mul, map_sub, map_pow, map_one, AdjoinRoot.mk_X, hmk_h,
    mul_zero, zero_add] at hmk1
  change (AdjoinRoot.mk q v) * (α ^ (ℓ ^ (D / r)) - α) = 1 at hmk1
  rw [hα_Dr, sub_self, mul_zero] at hmk1
  exact zero_ne_one hmk1

/-! ### Part 3: Computable Polynomial Arithmetic over `ℕ` and `ZMod ℓ` -/

noncomputable def toPolyZ : List ℕ → Polynomial ℤ
  | [] => 0
  | a :: as => C (a : ℤ) + X * toPolyZ as

def polyAddN : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddN as bs

def polyScaleN (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => (c * a) :: polyScaleN c as

def polyMulN : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, q => polyAddN (polyScaleN a q) (0 :: polyMulN as q)

def polyPowN (p : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => polyMulN p (polyPowN p n)

private lemma toPolyZ_add : ∀ p q : List ℕ, toPolyZ (polyAddN p q) = toPolyZ p + toPolyZ q
  | [], q => by simp [polyAddN, toPolyZ]
  | a :: as, [] => by simp [polyAddN, toPolyZ]
  | a :: as, b :: bs => by
    simp only [polyAddN, toPolyZ, toPolyZ_add as bs, Nat.cast_add, map_add]
    ring

private lemma toPolyZ_scale (c : ℕ) :
    ∀ p : List ℕ, toPolyZ (polyScaleN c p) = C (c : ℤ) * toPolyZ p
  | [] => by simp [polyScaleN, toPolyZ]
  | a :: as => by
    simp only [polyScaleN, toPolyZ, toPolyZ_scale c as, Nat.cast_mul, map_mul]
    ring

private lemma toPolyZ_mul : ∀ p q : List ℕ, toPolyZ (polyMulN p q) = toPolyZ p * toPolyZ q
  | [], _ => by simp [polyMulN, toPolyZ]
  | a :: as, q => by
    simp only [polyMulN, toPolyZ_add, toPolyZ_scale, toPolyZ, toPolyZ_mul as q,
      Nat.cast_zero, map_zero, zero_add]
    ring

private lemma toPolyZ_pow (p : List ℕ) : ∀ n : ℕ, toPolyZ (polyPowN p n) = (toPolyZ p) ^ n
  | 0 => by simp [polyPowN, toPolyZ]
  | n + 1 => by simp only [polyPowN, toPolyZ_mul, toPolyZ_pow p n, pow_succ']

private lemma toPolyZ_monic_and_natDegree :
    ∀ (cs : List ℕ) (d : ℕ), cs.length = d + 1 → cs.getLast? = some 1 →
      (toPolyZ cs).Monic ∧ (toPolyZ cs).natDegree = d
  | [], _, hlen, _ => by simp at hlen
  | [a], d, hlen, hlast => by
    simp only [List.length_singleton, List.getLast?_singleton, Option.some.injEq] at hlen hlast
    have hd : d = 0 := by omega
    subst hd; subst hlast
    simp [toPolyZ, monic_one]
  | a :: b :: bs, d, hlen, hlast => by
    have hd : 1 ≤ d := by
      simp only [List.length_cons] at hlen
      omega
    have hlen' : (b :: bs).length = (d - 1) + 1 := by
      simp only [List.length_cons] at hlen ⊢
      omega
    have hlast' : (b :: bs).getLast? = some 1 := by
      simpa using hlast
    rcases toPolyZ_monic_and_natDegree (b :: bs) (d - 1) hlen' hlast' with ⟨hmon, hdeg⟩
    have hXP_mon : (X * toPolyZ (b :: bs)).Monic := monic_X.mul hmon
    have hXP_deg : (X * toPolyZ (b :: bs)).natDegree = d := by
      rw [natDegree_X_mul hmon.ne_zero, hdeg]
      omega
    have hC_lt : (C (a : ℤ)).degree < (X * toPolyZ (b :: bs)).degree := by
      rw [degree_eq_natDegree hXP_mon.ne_zero, hXP_deg]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hd)
    refine ⟨?_, ?_⟩
    · change (C (a : ℤ) + X * toPolyZ (b :: bs)).Monic
      exact hXP_mon.add_of_right hC_lt
    · change (C (a : ℤ) + X * toPolyZ (b :: bs)).natDegree = d
      rw [natDegree_add_eq_right_of_degree_lt hC_lt, hXP_deg]

def checkCauchyFactor (p m : ℕ) (qList : List ℕ) : Bool :=
  let rhs := polyAddN [1] (polyAddN (polyPowN [0, 1] p)
    (polyMulN [p] (polyMulN [0, 1] (polyMulN [1, 1] (polyMulN (polyPowN [1, 1, 1] m) qList)))))
  polyPowN [1, 1] p == rhs

private lemma eq_toPolyZ_of_checkCauchyFactor (p m : ℕ) (hp : 1 ≤ p) (qList : List ℕ)
    (hcheck : checkCauchyFactor p m qList = true)
    (Q : Polynomial ℤ)
    (hfac : ((X + 1) ^ p - X ^ p - 1 : Polynomial ℤ) =
      (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ m * Q) :
    Q = toPolyZ qList := by
  simp only [checkCauchyFactor, beq_iff_eq] at hcheck
  have hpoly := congrArg toPolyZ hcheck
  simp only [toPolyZ_add, toPolyZ_mul, toPolyZ_pow] at hpoly
  have h1 : toPolyZ [1] = 1 := by simp [toPolyZ]
  have hX : toPolyZ [0, 1] = X := by simp [toPolyZ]
  have hX1 : toPolyZ [1, 1] = X + 1 := by simp [toPolyZ]; ring
  have hPhi : toPolyZ [1, 1, 1] = X ^ 2 + X + 1 := by simp [toPolyZ]; ring
  have hpC : toPolyZ [p] = (p : Polynomial ℤ) := by simp [toPolyZ]
  rw [h1, hX, hX1, hPhi, hpC] at hpoly
  have hfac' : ((X + 1) ^ p - X ^ p - 1 : Polynomial ℤ) =
      (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ m * toPolyZ qList := by
    rw [hpoly]
    ring
  have hEq : (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ m * Q =
      (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ m * toPolyZ qList :=
    hfac.symm.trans hfac'
  have hpne : (p : Polynomial ℤ) ≠ 0 := by
    rw [← C_eq_natCast]
    exact C_ne_zero.mpr (by omega)
  have hX1ne : (X + 1 : Polynomial ℤ) ≠ 0 := (monic_X_add_C 1).ne_zero
  have hPhine : (X ^ 2 + X + 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp at this
  have hDne : (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hpne X_ne_zero) hX1ne) (pow_ne_zero m hPhine)
  exact mul_left_cancel₀ hDne hEq

/-! ### Part 4: Computable Modular Polynomial Arithmetic and Linear-Frobenius Soundness -/

noncomputable def toPoly (ℓ : ℕ) : List ℕ → Polynomial (ZMod ℓ)
  | [] => 0
  | a :: as => C (a : ZMod ℓ) + X * toPoly ℓ as

private lemma map_toPolyZ (ℓ : ℕ) :
    ∀ cs : List ℕ, (toPolyZ cs).map (Int.castRingHom (ZMod ℓ)) = toPoly ℓ cs
  | [] => by simp [toPolyZ, toPoly]
  | a :: as => by
    simp only [toPolyZ, toPoly, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, map_toPolyZ ℓ as,
      Int.coe_castRingHom, Int.cast_natCast]

private lemma toPoly_degree_lt (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ cs : List ℕ, (toPoly ℓ cs).degree < (cs.length : WithBot ℕ)
  | [] => by
    simp only [toPoly, List.length_nil, degree_zero]
    exact WithBot.bot_lt_coe 0
  | a :: as => by
    simp only [toPoly, List.length_cons]
    have hC : (C (a : ZMod ℓ)).degree < ((as.length + 1 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos as.length))
    have hX : (X * toPoly ℓ as).degree < ((as.length + 1 : ℕ) : WithBot ℕ) := by
      by_cases h0 : toPoly ℓ as = 0
      · rw [h0, mul_zero, degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_mul, degree_X]
        have ih := toPoly_degree_lt ℓ as
        rcases WithBot.ne_bot_iff_exists.mp (degree_ne_bot.mpr h0) with ⟨d, hd⟩
        rw [← hd] at ih ⊢
        have hdn : d < as.length := WithBot.coe_lt_coe.mp ih
        have h1 : (1 : WithBot ℕ) + WithBot.some d = WithBot.some (1 + d) := rfl
        rw [h1]
        exact WithBot.coe_lt_coe.mpr (show 1 + d < as.length + 1 by omega)
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hC hX)

private lemma monic_and_natDegree_X_pow_sub_toPoly (ℓ D : ℕ) [Fact ℓ.Prime]
    (hNeg : List ℕ) (hlen : hNeg.length = D) :
    (X ^ D - toPoly ℓ hNeg).Monic ∧ (X ^ D - toPoly ℓ hNeg).natDegree = D := by
  have hlt : (toPoly ℓ hNeg).degree < (X ^ D : Polynomial (ZMod ℓ)).degree := by
    rw [degree_X_pow, ← hlen]
    exact toPoly_degree_lt ℓ hNeg
  have hmon : (X ^ D - toPoly ℓ hNeg).Monic := (monic_X_pow D).sub_of_left hlt
  refine ⟨hmon, ?_⟩
  have hdeg : (X ^ D - toPoly ℓ hNeg).degree = (X ^ D : Polynomial (ZMod ℓ)).degree :=
    degree_sub_eq_left_of_degree_lt hlt
  rw [degree_eq_natDegree hmon.ne_zero, degree_X_pow] at hdeg
  exact WithBot.coe_injective hdeg

def polyTrim (ℓ : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as =>
    let ts := polyTrim ℓ as
    let r := a % ℓ
    if ts.isEmpty && (r == 0) then [] else r :: ts

private lemma toPoly_trim (ℓ : ℕ) : ∀ p : List ℕ, toPoly ℓ (polyTrim ℓ p) = toPoly ℓ p
  | [] => rfl
  | a :: as => by
    simp only [polyTrim]
    have ih := toPoly_trim ℓ as
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rcases h with ⟨hts, hr⟩
      rw [hts] at ih
      simp only [toPoly] at ih ⊢
      have ha0 : (a : ZMod ℓ) = 0 := by
        rw [← ZMod.natCast_mod, hr, Nat.cast_zero]
      rw [ha0, ← ih]
      simp
    · simp only [toPoly, ih, ZMod.natCast_mod]

def polyAdd (ℓ : ℕ) : List ℕ → List ℕ → List ℕ
  | [], q => q.map (· % ℓ)
  | p, [] => p.map (· % ℓ)
  | a :: as, b :: bs => ((a + b) % ℓ) :: polyAdd ℓ as bs

private lemma toPoly_map_mod (ℓ : ℕ) : ∀ p : List ℕ, toPoly ℓ (p.map (· % ℓ)) = toPoly ℓ p
  | [] => rfl
  | a :: as => by simp only [List.map_cons, toPoly, ZMod.natCast_mod, toPoly_map_mod ℓ as]

private lemma toPoly_add (ℓ : ℕ) : ∀ p q : List ℕ, toPoly ℓ (polyAdd ℓ p q) = toPoly ℓ p + toPoly ℓ q
  | [], q => by simp [polyAdd, toPoly, toPoly_map_mod]
  | a :: as, [] => by simp [polyAdd, toPoly, toPoly_map_mod, ZMod.natCast_mod]
  | a :: as, b :: bs => by
    simp only [polyAdd, toPoly, toPoly_add ℓ as bs, ZMod.natCast_mod, Nat.cast_add, map_add]
    ring

private lemma zmod_sub_nat (ℓ a b : ℕ) (hℓ : 0 < ℓ) :
    (((a % ℓ + ℓ - b % ℓ) % ℓ : ℕ) : ZMod ℓ) = (a : ZMod ℓ) - (b : ZMod ℓ) := by
  rw [ZMod.natCast_mod]
  have hle : b % ℓ ≤ a % ℓ + ℓ := by
    have := Nat.mod_lt b hℓ
    omega
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod, ZMod.natCast_mod]

private lemma zmod_neg_nat (ℓ b : ℕ) (hℓ : 0 < ℓ) :
    (((ℓ - b % ℓ) % ℓ : ℕ) : ZMod ℓ) = -(b : ZMod ℓ) := by
  rw [ZMod.natCast_mod]
  have hle : b % ℓ ≤ ℓ := le_of_lt (Nat.mod_lt b hℓ)
  rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

def polySub (ℓ : ℕ) : List ℕ → List ℕ → List ℕ
  | [], q => q.map (fun b => (ℓ - b % ℓ) % ℓ)
  | p, [] => p.map (· % ℓ)
  | a :: as, b :: bs => ((a % ℓ + ℓ - b % ℓ) % ℓ) :: polySub ℓ as bs

private lemma toPoly_map_neg (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∀ q : List ℕ, toPoly ℓ (q.map (fun b => (ℓ - b % ℓ) % ℓ)) = -toPoly ℓ q
  | [] => by simp [toPoly]
  | b :: bs => by
    simp only [List.map_cons, toPoly, zmod_neg_nat ℓ b hℓ, toPoly_map_neg ℓ hℓ bs, map_neg]
    ring

private lemma toPoly_sub (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∀ p q : List ℕ, toPoly ℓ (polySub ℓ p q) = toPoly ℓ p - toPoly ℓ q
  | [], q => by simp [polySub, toPoly, toPoly_map_neg ℓ hℓ]
  | a :: as, [] => by simp [polySub, toPoly, toPoly_map_mod, ZMod.natCast_mod]
  | a :: as, b :: bs => by
    simp only [polySub, toPoly, toPoly_sub ℓ hℓ as bs, zmod_sub_nat ℓ a b hℓ, map_sub]
    ring

def polyScale (ℓ c : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => ((c * a) % ℓ) :: polyScale ℓ c as

private lemma toPoly_scale (ℓ c : ℕ) :
    ∀ p : List ℕ, toPoly ℓ (polyScale ℓ c p) = C (c : ZMod ℓ) * toPoly ℓ p
  | [] => by simp [polyScale, toPoly]
  | a :: as => by
    simp only [polyScale, toPoly, toPoly_scale ℓ c as, ZMod.natCast_mod, Nat.cast_mul, map_mul]
    ring

def polyMul (ℓ : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, q => polyAdd ℓ (polyScale ℓ a q) (0 :: polyMul ℓ as q)

private lemma toPoly_mul (ℓ : ℕ) :
    ∀ p q : List ℕ, toPoly ℓ (polyMul ℓ p q) = toPoly ℓ p * toPoly ℓ q
  | [], _ => by simp [polyMul, toPoly]
  | a :: as, q => by
    simp only [polyMul, toPoly_add, toPoly_scale, toPoly, toPoly_mul ℓ as q,
      Nat.cast_zero, map_zero, zero_add]
    ring

def toMonicList (ℓ : ℕ) (hNeg : List ℕ) : List ℕ :=
  hNeg.map (fun c => (ℓ - c % ℓ) % ℓ) ++ [1]

private lemma toPoly_toMonicList (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∀ hNeg : List ℕ, toPoly ℓ (toMonicList ℓ hNeg) = X ^ hNeg.length - toPoly ℓ hNeg
  | [] => by simp [toMonicList, toPoly]
  | c :: cs => by
    simp only [toMonicList, List.map_cons, List.cons_append, toPoly, List.length_cons,
      zmod_neg_nat ℓ c hℓ, map_neg]
    have ih := toPoly_toMonicList ℓ hℓ cs
    simp only [toMonicList] at ih
    rw [ih, pow_succ']
    ring

def splitLast : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | [x] => ([], x)
  | x :: xs =>
    let res := splitLast xs
    (x :: res.1, res.2)

private lemma toPoly_splitLast (ℓ : ℕ) :
    ∀ r : List ℕ, r ≠ [] →
      toPoly ℓ r = toPoly ℓ (splitLast r).1 + C ((splitLast r).2 : ZMod ℓ) * X ^ (r.length - 1)
  | [], h => absurd rfl h
  | [x], _ => by simp [splitLast, toPoly]
  | x :: y :: ys, _ => by
    have ih := toPoly_splitLast ℓ (y :: ys) (List.cons_ne_nil y ys)
    simp only [splitLast, toPoly, List.length_cons] at ih ⊢
    rw [ih]
    have hpow : X * (C ((splitLast (y :: ys)).2 : ZMod ℓ) * X ^ ys.length) =
        C ((splitLast (y :: ys)).2 : ZMod ℓ) * X ^ (ys.length + 1) := by
      rw [pow_succ']
      ring
    calc C (x : ZMod ℓ) + X * (toPoly ℓ (splitLast (y :: ys)).1 +
            C ((splitLast (y :: ys)).2 : ZMod ℓ) * X ^ ys.length)
        = C (x : ZMod ℓ) + X * toPoly ℓ (splitLast (y :: ys)).1 +
            X * (C ((splitLast (y :: ys)).2 : ZMod ℓ) * X ^ ys.length) := by ring
      _ = C (x : ZMod ℓ) + X * toPoly ℓ (splitLast (y :: ys)).1 +
            C ((splitLast (y :: ys)).2 : ZMod ℓ) * X ^ (ys.length + 1) := by rw [hpow]

def mulXAddMod (ℓ D : ℕ) (hNeg : List ℕ) (a : ℕ) (r : List ℕ) : List ℕ :=
  if r.length == D then
    let res := splitLast r
    polyAdd ℓ ((a % ℓ) :: res.1) (polyScale ℓ res.2 hNeg)
  else
    (a % ℓ) :: r

private lemma mulXAddMod_dvd (ℓ D : ℕ) (hD : 1 ≤ D) (hNeg : List ℕ) (a : ℕ) (r : List ℕ) :
    (X ^ D - toPoly ℓ hNeg) ∣
      toPoly ℓ (mulXAddMod ℓ D hNeg a r) - (C (a : ZMod ℓ) + X * toPoly ℓ r) := by
  simp only [mulXAddMod]
  split_ifs with hlen
  · simp only [beq_iff_eq] at hlen
    have hrne : r ≠ [] := by
      intro h0
      rw [h0] at hlen
      simp at hlen
      omega
    have hsplit := toPoly_splitLast ℓ r hrne
    rw [hlen] at hsplit
    rw [toPoly_add, toPoly_scale]
    simp only [toPoly, ZMod.natCast_mod]
    rw [hsplit]
    have hpow : X * (C ((splitLast r).2 : ZMod ℓ) * X ^ (D - 1)) =
        C ((splitLast r).2 : ZMod ℓ) * X ^ D := by
      have hD1 : D - 1 + 1 = D := by omega
      calc X * (C ((splitLast r).2 : ZMod ℓ) * X ^ (D - 1))
          = C ((splitLast r).2 : ZMod ℓ) * (X ^ (D - 1) * X) := by ring
        _ = C ((splitLast r).2 : ZMod ℓ) * X ^ (D - 1 + 1) := by rw [pow_succ]
        _ = C ((splitLast r).2 : ZMod ℓ) * X ^ D := by rw [hD1]
    refine ⟨-C ((splitLast r).2 : ZMod ℓ), ?_⟩
    calc C (a : ZMod ℓ) + X * toPoly ℓ (splitLast r).1 +
          C ((splitLast r).2 : ZMod ℓ) * toPoly ℓ hNeg -
          (C (a : ZMod ℓ) + X * (toPoly ℓ (splitLast r).1 +
            C ((splitLast r).2 : ZMod ℓ) * X ^ (D - 1)))
        = C ((splitLast r).2 : ZMod ℓ) * toPoly ℓ hNeg -
            X * (C ((splitLast r).2 : ZMod ℓ) * X ^ (D - 1)) := by ring
      _ = C ((splitLast r).2 : ZMod ℓ) * toPoly ℓ hNeg -
            C ((splitLast r).2 : ZMod ℓ) * X ^ D := by rw [hpow]
      _ = (X ^ D - toPoly ℓ hNeg) * -C ((splitLast r).2 : ZMod ℓ) := by ring
  · simp only [toPoly, ZMod.natCast_mod, sub_self, dvd_zero]

def polyMod (ℓ D : ℕ) (hNeg : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => mulXAddMod ℓ D hNeg a (polyMod ℓ D hNeg as)

private lemma polyMod_dvd (ℓ D : ℕ) (hD : 1 ≤ D) (hNeg : List ℕ) :
    ∀ p : List ℕ, (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (polyMod ℓ D hNeg p) - toPoly ℓ p
  | [] => by simp [polyMod, toPoly]
  | a :: as => by
    simp only [polyMod, toPoly]
    have ih := polyMod_dvd ℓ D hD hNeg as
    have hstep := mulXAddMod_dvd ℓ D hD hNeg a (polyMod ℓ D hNeg as)
    have hdiff :
        toPoly ℓ (mulXAddMod ℓ D hNeg a (polyMod ℓ D hNeg as)) -
          (C (a : ZMod ℓ) + X * toPoly ℓ as) =
        (toPoly ℓ (mulXAddMod ℓ D hNeg a (polyMod ℓ D hNeg as)) -
          (C (a : ZMod ℓ) + X * toPoly ℓ (polyMod ℓ D hNeg as))) +
        X * (toPoly ℓ (polyMod ℓ D hNeg as) - toPoly ℓ as) := by ring
    rw [hdiff]
    exact dvd_add hstep (dvd_mul_of_dvd_right ih X)

def polyMulMod (ℓ D : ℕ) (hNeg p q : List ℕ) : List ℕ :=
  polyMod ℓ D hNeg (polyMul ℓ p q)

private lemma polyMulMod_dvd (ℓ D : ℕ) (hD : 1 ≤ D) (hNeg p q : List ℕ) :
    (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (polyMulMod ℓ D hNeg p q) - toPoly ℓ p * toPoly ℓ q := by
  rw [polyMulMod, ← toPoly_mul]
  exact polyMod_dvd ℓ D hD hNeg (polyMul ℓ p q)

def xPowModAux (ℓ D : ℕ) (hNeg : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | n + 1, acc => xPowModAux ℓ D hNeg n (mulXAddMod ℓ D hNeg 0 acc)

def xPowMod (ℓ D : ℕ) (hNeg : List ℕ) (n : ℕ) : List ℕ :=
  xPowModAux ℓ D hNeg n [1]

private lemma xPowModAux_dvd (ℓ D : ℕ) (hD : 1 ≤ D) (hNeg : List ℕ) :
    ∀ (n : ℕ) (acc : List ℕ),
      (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (xPowModAux ℓ D hNeg n acc) - X ^ n * toPoly ℓ acc
  | 0, acc => by simp [xPowModAux]
  | n + 1, acc => by
    simp only [xPowModAux]
    have ih := xPowModAux_dvd ℓ D hD hNeg n (mulXAddMod ℓ D hNeg 0 acc)
    have hstep := mulXAddMod_dvd ℓ D hD hNeg 0 acc
    simp only [Nat.cast_zero, map_zero, zero_add] at hstep
    have hcomb :
        toPoly ℓ (xPowModAux ℓ D hNeg n (mulXAddMod ℓ D hNeg 0 acc)) -
          X ^ (n + 1) * toPoly ℓ acc =
        (toPoly ℓ (xPowModAux ℓ D hNeg n (mulXAddMod ℓ D hNeg 0 acc)) -
          X ^ n * toPoly ℓ (mulXAddMod ℓ D hNeg 0 acc)) +
        X ^ n * (toPoly ℓ (mulXAddMod ℓ D hNeg 0 acc) - X * toPoly ℓ acc) := by
      rw [pow_succ]
      ring
    rw [hcomb]
    exact dvd_add ih (dvd_mul_of_dvd_right hstep (X ^ n))

private lemma xPowMod_dvd (ℓ D : ℕ) (hD : 1 ≤ D) (hNeg : List ℕ) (n : ℕ) :
    (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (xPowMod ℓ D hNeg n) - X ^ n := by
  have h := xPowModAux_dvd ℓ D hD hNeg n [1]
  have h1 : toPoly ℓ [1] = 1 := by simp [toPoly]
  rw [h1, mul_one] at h
  exact h

def checkXPowEll (ℓ D : ℕ) (hNeg xQ x2Q x4Q t : List ℕ) : Bool :=
  (polyTrim ℓ (xPowMod ℓ D hNeg (ℓ / 4)) == polyTrim ℓ xQ) &&
  (polyTrim ℓ (polyMulMod ℓ D hNeg xQ xQ) == polyTrim ℓ x2Q) &&
  (polyTrim ℓ (polyMulMod ℓ D hNeg x2Q x2Q) == polyTrim ℓ x4Q) &&
  (polyTrim ℓ (polyMulMod ℓ D hNeg x4Q (xPowMod ℓ D hNeg (ℓ % 4))) == polyTrim ℓ t)

private lemma checkXPowEll_dvd (ℓ D : ℕ) (hD : 1 ≤ D) (hNeg xQ x2Q x4Q t : List ℕ)
    (hchk : checkXPowEll ℓ D hNeg xQ x2Q x4Q t = true) :
    (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ t - X ^ ℓ := by
  simp only [checkXPowEll, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  set q := ℓ / 4
  set r := ℓ % 4
  have hxQ : (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ xQ - X ^ q := by
    have heq : toPoly ℓ xQ = toPoly ℓ (xPowMod ℓ D hNeg q) := by
      rw [← toPoly_trim ℓ xQ, ← h1, toPoly_trim ℓ]
    rw [heq]
    exact xPowMod_dvd ℓ D hD hNeg q
  have hx2Q : (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ x2Q - X ^ (2 * q) := by
    have heq : toPoly ℓ x2Q = toPoly ℓ (polyMulMod ℓ D hNeg xQ xQ) := by
      rw [← toPoly_trim ℓ x2Q, ← h2, toPoly_trim ℓ]
    rw [heq]
    have hm := polyMulMod_dvd ℓ D hD hNeg xQ xQ
    have hd : toPoly ℓ (polyMulMod ℓ D hNeg xQ xQ) - X ^ (2 * q) =
        (toPoly ℓ (polyMulMod ℓ D hNeg xQ xQ) - toPoly ℓ xQ * toPoly ℓ xQ) +
        (toPoly ℓ xQ - X ^ q) * (toPoly ℓ xQ + X ^ q) := by
      rw [two_mul, pow_add]; ring
    rw [hd]
    exact dvd_add hm (dvd_mul_of_dvd_left hxQ _)
  have hx4Q : (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ x4Q - X ^ (4 * q) := by
    have heq : toPoly ℓ x4Q = toPoly ℓ (polyMulMod ℓ D hNeg x2Q x2Q) := by
      rw [← toPoly_trim ℓ x4Q, ← h3, toPoly_trim ℓ]
    rw [heq]
    have hm := polyMulMod_dvd ℓ D hD hNeg x2Q x2Q
    have hd : toPoly ℓ (polyMulMod ℓ D hNeg x2Q x2Q) - X ^ (4 * q) =
        (toPoly ℓ (polyMulMod ℓ D hNeg x2Q x2Q) - toPoly ℓ x2Q * toPoly ℓ x2Q) +
        (toPoly ℓ x2Q - X ^ (2 * q)) * (toPoly ℓ x2Q + X ^ (2 * q)) := by
      have h4q : 4 * q = 2 * q + 2 * q := by omega
      rw [h4q, pow_add]; ring
    rw [hd]
    exact dvd_add hm (dvd_mul_of_dvd_left hx2Q _)
  have heqt : toPoly ℓ t = toPoly ℓ (polyMulMod ℓ D hNeg x4Q (xPowMod ℓ D hNeg r)) := by
    rw [← toPoly_trim ℓ t, ← h4, toPoly_trim ℓ]
  rw [heqt]
  have hb : (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (xPowMod ℓ D hNeg r) - X ^ r :=
    xPowMod_dvd ℓ D hD hNeg r
  have hmul := polyMulMod_dvd ℓ D hD hNeg x4Q (xPowMod ℓ D hNeg r)
  have hℓeq : ℓ = 4 * q + r := by omega
  have hd : toPoly ℓ (polyMulMod ℓ D hNeg x4Q (xPowMod ℓ D hNeg r)) - X ^ ℓ =
      (toPoly ℓ (polyMulMod ℓ D hNeg x4Q (xPowMod ℓ D hNeg r)) -
        toPoly ℓ x4Q * toPoly ℓ (xPowMod ℓ D hNeg r)) +
      (toPoly ℓ x4Q - X ^ (4 * q)) * toPoly ℓ (xPowMod ℓ D hNeg r) +
      X ^ (4 * q) * (toPoly ℓ (xPowMod ℓ D hNeg r) - X ^ r) := by
    rw [hℓeq, pow_add]; ring
  rw [hd]
  exact dvd_add (dvd_add hmul (dvd_mul_of_dvd_left hx4Q _)) (dvd_mul_of_dvd_right hb _)

def checkPows (ℓ D : ℕ) (hNeg t : List ℕ) : List ℕ → List (List ℕ) → Bool
  | _, [] => true
  | expected, p :: ps =>
    (polyTrim ℓ expected == polyTrim ℓ p) &&
    checkPows ℓ D hNeg t (polyMulMod ℓ D hNeg t p) ps

private lemma checkPows_sound (ℓ D : ℕ) (hD : 1 ≤ D) (hNeg t : List ℕ)
    (ht : (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ t - X ^ ℓ) :
    ∀ (ps : List (List ℕ)) (k : ℕ) (expected : List ℕ),
      (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ expected - (X ^ ℓ) ^ k →
      checkPows ℓ D hNeg t expected ps = true →
      ∀ i : ℕ, i < ps.length →
        (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (ps.getD i []) - (X ^ ℓ) ^ (k + i)
  | [], _, _, _, _, i, hi => by simp at hi
  | p :: ps, k, expected, hexp, hchk, i, hi => by
    simp only [checkPows, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨heq, hrest⟩
    have hp_eq : toPoly ℓ p = toPoly ℓ expected := by
      rw [← toPoly_trim ℓ p, ← heq, toPoly_trim ℓ expected]
    have hp_dvd : (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ p - (X ^ ℓ) ^ k := by
      rwa [hp_eq]
    cases i with
    | zero =>
      simpa [List.getD] using hp_dvd
    | succ j =>
      have hj : j < ps.length := by simpa using hi
      have hnext : (X ^ D - toPoly ℓ hNeg) ∣
          toPoly ℓ (polyMulMod ℓ D hNeg t p) - (X ^ ℓ) ^ (k + 1) := by
        have hmod := polyMulMod_dvd ℓ D hD hNeg t p
        have hdiff :
            toPoly ℓ (polyMulMod ℓ D hNeg t p) - (X ^ ℓ) ^ (k + 1) =
            (toPoly ℓ (polyMulMod ℓ D hNeg t p) - toPoly ℓ t * toPoly ℓ p) +
            (toPoly ℓ t - X ^ ℓ) * toPoly ℓ p +
            X ^ ℓ * (toPoly ℓ p - (X ^ ℓ) ^ k) := by
          rw [pow_succ']
          ring
        rw [hdiff]
        exact dvd_add (dvd_add hmod (dvd_mul_of_dvd_left ht _))
          (dvd_mul_of_dvd_right hp_dvd _)
      have hrec := checkPows_sound ℓ D hD hNeg t ht ps (k + 1)
        (polyMulMod ℓ D hNeg t p) hnext hrest j hj
      have hidx : k + 1 + j = k + (j + 1) := by omega
      rw [hidx] at hrec
      exact hrec

def linComb (ℓ : ℕ) : List ℕ → List (List ℕ) → List ℕ
  | [], _ => []
  | _, [] => []
  | c :: cs, p :: ps => polyAdd ℓ (polyScale ℓ c p) (linComb ℓ cs ps)

private lemma linComb_dvd (ℓ D : ℕ) [hℓ : Fact ℓ.Prime] (hNeg : List ℕ) :
    ∀ (r : List ℕ) (ps : List (List ℕ)) (k : ℕ),
      r.length ≤ ps.length →
      (∀ i : ℕ, i < ps.length →
        (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (ps.getD i []) - (X ^ ℓ) ^ (k + i)) →
      (X ^ D - toPoly ℓ hNeg) ∣
        toPoly ℓ (linComb ℓ r ps) - (X ^ ℓ) ^ k * (toPoly ℓ r) ^ ℓ
  | [], _, k, _, _ => by
    simp [linComb, toPoly, zero_pow hℓ.out.ne_zero]
  | _ :: _, [], _, hlen, _ => by
    simp at hlen
  | c :: cs, p :: ps, k, hlen, hps => by
    have hlen' : cs.length ≤ ps.length := by simpa using hlen
    have hp0 : (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ p - (X ^ ℓ) ^ k := by
      simpa [List.getD] using hps 0 (by simp)
    have hps' : ∀ i : ℕ, i < ps.length →
        (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (ps.getD i []) - (X ^ ℓ) ^ (k + 1 + i) := by
      intro i hi
      have h := hps (i + 1) (by simpa using hi)
      have hidx : k + (i + 1) = k + 1 + i := by omega
      rw [hidx] at h
      exact h
    have ih := linComb_dvd ℓ D hNeg cs ps (k + 1) hlen' hps'
    have hpow_step : (toPoly ℓ (c :: cs)) ^ ℓ = C (c : ZMod ℓ) + X ^ ℓ * (toPoly ℓ cs) ^ ℓ := by
      simp only [toPoly]
      rw [add_pow_char, ← C_pow, ZMod.pow_card, mul_pow]
    simp only [linComb, toPoly_add, toPoly_scale]
    rw [hpow_step]
    have hdiff :
        C (c : ZMod ℓ) * toPoly ℓ p + toPoly ℓ (linComb ℓ cs ps) -
          (X ^ ℓ) ^ k * (C (c : ZMod ℓ) + X ^ ℓ * (toPoly ℓ cs) ^ ℓ) =
        C (c : ZMod ℓ) * (toPoly ℓ p - (X ^ ℓ) ^ k) +
          (toPoly ℓ (linComb ℓ cs ps) - (X ^ ℓ) ^ (k + 1) * (toPoly ℓ cs) ^ ℓ) := by
      rw [pow_succ]
      ring
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_right hp0 _) ih

def checkFrobChain (ℓ : ℕ) (tPows : List (List ℕ)) : List ℕ → List (List ℕ) → Bool
  | _, [] => true
  | cur, next :: rest =>
    Nat.ble cur.length tPows.length &&
    (polyTrim ℓ (linComb ℓ cur tPows) == polyTrim ℓ next) &&
    checkFrobChain ℓ tPows next rest

private lemma checkFrobChain_sound (ℓ D : ℕ) [Fact ℓ.Prime] (hNeg : List ℕ)
    (tPows : List (List ℕ))
    (htPows : ∀ i : ℕ, i < tPows.length →
      (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (tPows.getD i []) - (X ^ ℓ) ^ i) :
    ∀ (rest : List (List ℕ)) (k : ℕ) (cur : List ℕ),
      (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ cur - X ^ (ℓ ^ k) →
      checkFrobChain ℓ tPows cur rest = true →
      ∀ j : ℕ, j ≤ rest.length →
        (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ ((cur :: rest).getD j []) - X ^ (ℓ ^ (k + j))
  | [], k, cur, hcur, _, j, hj => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simpa [List.getD] using hcur
  | next :: rest, k, cur, hcur, hchk, j, hj => by
    simp only [checkFrobChain, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hlen, heq⟩, hrest⟩
    cases j with
    | zero =>
      simpa [List.getD] using hcur
    | succ j' =>
      have hlc := linComb_dvd ℓ D hNeg cur tPows 0 hlen (by simpa using htPows)
      simp only [pow_zero, one_mul] at hlc
      have hnext_eq : toPoly ℓ next = toPoly ℓ (linComb ℓ cur tPows) := by
        rw [← toPoly_trim ℓ next, ← heq, toPoly_trim ℓ]
      have hpow_sub : (X ^ D - toPoly ℓ hNeg) ∣ (toPoly ℓ cur) ^ ℓ - (X ^ (ℓ ^ k)) ^ ℓ :=
        dvd_trans hcur (sub_dvd_pow_sub_pow _ _ ℓ)
      rw [← pow_mul, ← pow_succ] at hpow_sub
      have hnext_dvd : (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ next - X ^ (ℓ ^ (k + 1)) := by
        rw [hnext_eq]
        have hd : toPoly ℓ (linComb ℓ cur tPows) - X ^ (ℓ ^ (k + 1)) =
            (toPoly ℓ (linComb ℓ cur tPows) - (toPoly ℓ cur) ^ ℓ) +
            ((toPoly ℓ cur) ^ ℓ - X ^ (ℓ ^ (k + 1))) := by ring
        rw [hd]
        exact dvd_add hlc hpow_sub
      have hj' : j' ≤ rest.length := by simpa using hj
      have hrec := checkFrobChain_sound ℓ D hNeg tPows htPows rest (k + 1) next hnext_dvd hrest j' hj'
      have hidx : k + 1 + j' = k + (j' + 1) := by omega
      rw [hidx] at hrec
      exact hrec

def checkRabin (ℓ D : ℕ) (hNeg xQ x2Q x4Q : List ℕ) (tPows rsTail : List (List ℕ))
    (checks : List (ℕ × List ℕ)) : Bool :=
  let t := tPows.getD 1 []
  let rs := [0, 1] :: rsTail
  (hNeg.length == D) &&
  (rsTail.length == D) &&
  checkXPowEll ℓ D hNeg xQ x2Q x4Q t &&
  checkPows ℓ D hNeg t [1] tPows &&
  checkFrobChain ℓ tPows [0, 1] rsTail &&
  (polyTrim ℓ (rs.getD D []) == [0, 1]) &&
  checks.all fun p =>
    polyTrim ℓ (polyMod ℓ D hNeg (polyMul ℓ p.2 (polySub ℓ (rs.getD (D / p.1) []) [0, 1]))) == [1]

private lemma irreducible_of_checkRabin (ℓ D : ℕ) [hℓ : Fact ℓ.Prime]
    (hD : 1 ≤ D) (hNeg xQ x2Q x4Q : List ℕ) (tPows rsTail : List (List ℕ))
    (checks : List (ℕ × List ℕ))
    (hprimes : ∀ r : ℕ, r.Prime → r ∣ D → ∃ v, (r, v) ∈ checks)
    (hcheck : checkRabin ℓ D hNeg xQ x2Q x4Q tPows rsTail checks = true) :
    Irreducible (X ^ D - toPoly ℓ hNeg) ∧ (X ^ D - toPoly ℓ hNeg).natDegree = D := by
  simp only [checkRabin, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨hlen, hrslen⟩, htEq⟩, hpows⟩, hchain⟩, hfrobD⟩, hchecks⟩
  rcases monic_and_natDegree_X_pow_sub_toPoly ℓ D hNeg hlen with ⟨hmonic, hdeg⟩
  have ht : (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (tPows.getD 1 []) - X ^ ℓ :=
    checkXPowEll_dvd ℓ D hD hNeg xQ x2Q x4Q (tPows.getD 1 []) htEq
  have htPows : ∀ i : ℕ, i < tPows.length →
      (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (tPows.getD i []) - (X ^ ℓ) ^ i := by
    have h0 : (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ [1] - (X ^ ℓ) ^ 0 := by simp [toPoly]
    simpa using checkPows_sound ℓ D hD hNeg (tPows.getD 1 []) ht tPows 0 [1] h0 hpows
  have hrs : ∀ j : ℕ, j ≤ D →
      (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ (([0, 1] :: rsTail).getD j []) - X ^ (ℓ ^ j) := by
    intro j hj
    have h0 : (X ^ D - toPoly ℓ hNeg) ∣ toPoly ℓ [0, 1] - X ^ (ℓ ^ 0) := by simp [toPoly]
    simpa using checkFrobChain_sound ℓ D hNeg tPows htPows rsTail 0 [0, 1] h0 hchain j (hrslen ▸ hj)
  refine ⟨irreducible_of_rabin hD hmonic hdeg ?_ ?_, hdeg⟩
  · have hfd := hrs D le_rfl
    have hEq : toPoly ℓ (([0, 1] :: rsTail).getD D []) = X := by
      rw [← toPoly_trim ℓ, hfrobD]
      simp [toPoly]
    rw [hEq] at hfd
    exact dvd_neg.mp (by simpa [neg_sub] using hfd)
  · intro r hr hrD
    rcases hprimes r hr hrD with ⟨v, hv⟩
    have hv_eq := hchecks (r, v) hv
    have hmod := polyMod_dvd ℓ D hD hNeg
      (polyMul ℓ v (polySub ℓ (([0, 1] :: rsTail).getD (D / r) []) [0, 1]))
    have h1 : toPoly ℓ (polyMod ℓ D hNeg
        (polyMul ℓ v (polySub ℓ (([0, 1] :: rsTail).getD (D / r) []) [0, 1]))) = 1 := by
      rw [← toPoly_trim ℓ, hv_eq]
      simp [toPoly]
    rw [h1, toPoly_mul, toPoly_sub ℓ hℓ.out.pos] at hmod
    have hX : toPoly ℓ [0, 1] = X := by simp [toPoly]
    rw [hX] at hmod
    have hfr := hrs (D / r) (Nat.div_le_self D r)
    rcases hmod with ⟨u₁, hu₁⟩
    rcases hfr with ⟨u₂, hu₂⟩
    refine ⟨u₁ + toPoly ℓ v * u₂, toPoly ℓ v, ?_⟩
    calc (u₁ + toPoly ℓ v * u₂) * (X ^ D - toPoly ℓ hNeg) + toPoly ℓ v * (X ^ (ℓ ^ (D / r)) - X)
        = (X ^ D - toPoly ℓ hNeg) * u₁ + toPoly ℓ v * ((X ^ D - toPoly ℓ hNeg) * u₂) +
            toPoly ℓ v * (X ^ (ℓ ^ (D / r)) - X) := by ring
      _ = (1 - toPoly ℓ v * (toPoly ℓ (([0, 1] :: rsTail).getD (D / r) []) - X)) +
            toPoly ℓ v * (toPoly ℓ (([0, 1] :: rsTail).getD (D / r) []) - X ^ (ℓ ^ (D / r))) +
            toPoly ℓ v * (X ^ (ℓ ^ (D / r)) - X) := by rw [← hu₁, ← hu₂]
      _ = 1 := by ring

/-! ### Part 5: Prime-Divisor Helpers and Verified Certificates for 11 ≤ p ≤ 31 -/

private lemma prime_dvd_two_pow {r a : ℕ} (hr : r.Prime) (hdvd : r ∣ 2 ^ a) : r = 2 :=
  ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hdvd)).symm

private lemma prime_dvd_three_pow {r b : ℕ} (hr : r.Prime) (hdvd : r ∣ 3 ^ b) : r = 3 :=
  ((Nat.prime_three.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hdvd)).symm

private lemma prime_dvd_two_three_pow {r a b : ℕ} (hr : r.Prime) (hdvd : r ∣ 2 ^ a * 3 ^ b) :
    r = 2 ∨ r = 3 := by
  rcases hr.dvd_mul.mp hdvd with h2 | h3
  · exact Or.inl (prime_dvd_two_pow hr h2)
  · exact Or.inr (prime_dvd_three_pow hr h3)

private lemma factor2_of_list_eq (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (qList hNeg₁ hNeg₂ : List ℕ)
    (heq : polyTrim ℓ qList = polyTrim ℓ (polyMul ℓ (toMonicList ℓ hNeg₁) (toMonicList ℓ hNeg₂))) :
    (toPolyZ qList).map (Int.castRingHom (ZMod ℓ)) =
      (X ^ hNeg₁.length - toPoly ℓ hNeg₁) * (X ^ hNeg₂.length - toPoly ℓ hNeg₂) := by
  rw [map_toPolyZ, ← toPoly_trim ℓ qList, heq, toPoly_trim ℓ, toPoly_mul,
    toPoly_toMonicList ℓ hℓ.out.pos, toPoly_toMonicList ℓ hℓ.out.pos]

private lemma factor3_of_list_eq (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (qList hNeg₁ hNeg₂ hNeg₃ : List ℕ)
    (heq : polyTrim ℓ qList =
      polyTrim ℓ (polyMul ℓ (polyMul ℓ (toMonicList ℓ hNeg₁) (toMonicList ℓ hNeg₂))
        (toMonicList ℓ hNeg₃))) :
    (toPolyZ qList).map (Int.castRingHom (ZMod ℓ)) =
      (X ^ hNeg₁.length - toPoly ℓ hNeg₁) * (X ^ hNeg₂.length - toPoly ℓ hNeg₂) *
        (X ^ hNeg₃.length - toPoly ℓ hNeg₃) := by
  rw [map_toPolyZ, ← toPoly_trim ℓ qList, heq, toPoly_trim ℓ, toPoly_mul, toPoly_mul,
    toPoly_toMonicList ℓ hℓ.out.pos, toPoly_toMonicList ℓ hℓ.out.pos,
    toPoly_toMonicList ℓ hℓ.out.pos]

private lemma irred_Q11 : Irreducible (toPolyZ [1, 3, 7, 9, 7, 3, 1]) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases toPolyZ_monic_and_natDegree [1, 3, 7, 9, 7, 3, 1] 6 (by decide) (by decide) with ⟨hQmon, hQdeg⟩
  have hf1 := irreducible_of_checkRabin 2 3 (by decide)
    [1, 0, 1]
    [1] [1] [1]
    [[1], [0, 0, 1], [1, 1, 1]]
    [[0, 0, 1], [1, 1, 1], [0, 1]]
    [(3, [0, 1])]
    (fun r hr hd => ⟨[0, 1], by have : r = 3 := prime_dvd_three_pow (b := 1) hr hd; subst this; simp⟩)
    (by decide)
  have hf2 := irreducible_of_checkRabin 2 3 (by decide)
    [1, 1, 0]
    [1] [1] [1]
    [[1], [0, 0, 1], [0, 1, 1]]
    [[0, 0, 1], [0, 1, 1], [0, 1]]
    [(3, [1, 1])]
    (fun r hr hd => ⟨[1, 1], by have : r = 3 := prime_dvd_three_pow (b := 1) hr hd; subst this; simp⟩)
    (by decide)
  have hg1 := irreducible_of_checkRabin 3 2 (by decide)
    [2, 0]
    [1] [1] [1]
    [[1], [0, 2]]
    [[0, 2], [0, 1]]
    [(2, [0, 2])]
    (fun r hr hd => ⟨[0, 2], by have : r = 2 := prime_dvd_two_pow (a := 1) hr hd; subst this; simp⟩)
    (by decide)
  have hg2 := irreducible_of_checkRabin 3 2 (by decide)
    [1, 2]
    [1] [1] [1]
    [[1], [2, 2]]
    [[2, 2], [0, 1]]
    [(2, [1, 2])]
    (fun r hr hd => ⟨[1, 2], by have : r = 2 := prime_dvd_two_pow (a := 1) hr hd; subst this; simp⟩)
    (by decide)
  have hg3 := irreducible_of_checkRabin 3 2 (by decide)
    [1, 1]
    [1] [1] [1]
    [[1], [1, 2]]
    [[1, 2], [0, 1]]
    [(2, [2, 2])]
    (fun r hr hd => ⟨[2, 2], by have : r = 2 := prime_dvd_two_pow (a := 1) hr hd; subst this; simp⟩)
    (by decide)
  have hfac1 := factor2_of_list_eq 2 [1, 3, 7, 9, 7, 3, 1]
    [1, 0, 1] [1, 1, 0] (by decide)
  have hfac2 := factor3_of_list_eq 3 [1, 3, 7, 9, 7, 3, 1]
    [2, 0] [1, 2] [1, 1] (by decide)
  exact irreducible_of_two_primes_six (m := 1) (ℓ₁ := 2) (ℓ₂ := 3)
    (by decide) hQmon hQdeg hf1.1 hf2.1 hf1.2 hf2.2 hfac1 hg1.1 hg2.1 hg3.1
    hg1.2 hg2.2 hg3.2 hfac2

private lemma irred_Q13 : Irreducible (toPolyZ [1, 3, 8, 11, 8, 3, 1]) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rcases toPolyZ_monic_and_natDegree [1, 3, 8, 11, 8, 3, 1] 6 (by decide) (by decide) with ⟨hQmon, hQdeg⟩
  have hf1 := irreducible_of_checkRabin 3 3 (by decide)
    [1, 2, 2]
    [1] [1] [1]
    [[1], [1, 2, 2], [2, 1]]
    [[1, 2, 2], [1, 0, 1], [0, 1]]
    [(3, [0, 0, 2])]
    (fun r hr hd => ⟨[0, 0, 2], by have : r = 3 := prime_dvd_three_pow (b := 1) hr hd; subst this; simp⟩)
    (by decide)
  have hf2 := irreducible_of_checkRabin 3 3 (by decide)
    [1, 1, 1]
    [1] [1] [1]
    [[1], [1, 1, 1], [1, 0, 1]]
    [[1, 1, 1], [0, 1, 2], [0, 1]]
    [(3, [1, 2, 1])]
    (fun r hr hd => ⟨[1, 2, 1], by have : r = 3 := prime_dvd_three_pow (b := 1) hr hd; subst this; simp⟩)
    (by decide)
  have hg1 := irreducible_of_checkRabin 19 2 (by decide)
    [18, 13]
    [3, 5] [3, 13] [11, 14]
    [[1], [13, 18]]
    [[13, 18], [0, 1]]
    [(2, [1, 13])]
    (fun r hr hd => ⟨[1, 13], by have : r = 2 := prime_dvd_two_pow (a := 1) hr hd; subst this; simp⟩)
    (by decide)
  have hg2 := irreducible_of_checkRabin 19 2 (by decide)
    [5, 18]
    [11, 8] [4, 17] [17, 18]
    [[1], [18, 18]]
    [[18, 18], [0, 1]]
    [(2, [9, 18])]
    (fun r hr hd => ⟨[9, 18], by have : r = 2 := prime_dvd_two_pow (a := 1) hr hd; subst this; simp⟩)
    (by decide)
  have hg3 := irreducible_of_checkRabin 19 2 (by decide)
    [4, 4]
    [4, 1] [1, 12] [7, 11]
    [[1], [4, 18]]
    [[4, 18], [0, 1]]
    [(2, [12, 13])]
    (fun r hr hd => ⟨[12, 13], by have : r = 2 := prime_dvd_two_pow (a := 1) hr hd; subst this; simp⟩)
    (by decide)
  have hfac1 := factor2_of_list_eq 3 [1, 3, 8, 11, 8, 3, 1]
    [1, 2, 2] [1, 1, 1] (by decide)
  have hfac2 := factor3_of_list_eq 19 [1, 3, 8, 11, 8, 3, 1]
    [18, 13] [5, 18] [4, 4] (by decide)
  exact irreducible_of_two_primes_six (m := 1) (ℓ₁ := 3) (ℓ₂ := 19)
    (by decide) hQmon hQdeg hf1.1 hf2.1 hf1.2 hf2.2 hfac1 hg1.1 hg2.1 hg3.1
    hg1.2 hg2.2 hg3.2 hfac2

private lemma irred_Q17 : Irreducible (toPolyZ [1, 6, 26, 75, 156, 240, 277, 240, 156, 75, 26, 6, 1]) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rcases toPolyZ_monic_and_natDegree [1, 6, 26, 75, 156, 240, 277, 240, 156, 75, 26, 6, 1] 12 (by decide) (by decide) with ⟨hQmon, hQdeg⟩
  have hf1 := irreducible_of_checkRabin 11 6 (by decide)
    [10, 4, 1, 5, 10, 1]
    [0, 0, 1] [0, 0, 0, 0, 1] [0, 10, 3, 5, 6, 4]
    [[1], [0, 1, 3, 4, 9, 2], [10, 5, 8, 7, 3, 6], [0, 8, 6, 9, 2, 6], [5, 6, 1, 7, 1, 7], [1, 2, 10, 0, 9, 2]]
    [[0, 1, 3, 4, 9, 2], [0, 7, 3, 3, 9, 1], [10, 3, 5, 7, 8, 5], [6, 10, 6, 1, 10, 1], [7, 0, 5, 7, 8, 2], [0, 1]]
    [(2, [9, 7, 7, 10, 5, 5]), (3, [9, 5, 9, 2, 10])]
    (fun r hr hd => Or.elim (prime_dvd_two_three_pow (a := 1) (b := 1) hr hd) (fun h => by subst h; exact ⟨[9, 7, 7, 10, 5, 5], by simp⟩) (fun h => by subst h; exact ⟨[9, 5, 9, 2, 10], by simp⟩))
    (by decide)
  have hf2 := irreducible_of_checkRabin 11 6 (by decide)
    [10, 1, 10, 5, 1, 4]
    [0, 0, 1] [0, 0, 0, 0, 1] [5, 2, 8, 5, 3]
    [[1], [5, 3, 8, 10, 1, 2], [3, 10, 6, 2, 4, 1], [1, 6, 5, 3, 2, 8], [10, 2, 4, 6, 7, 2], [0, 2, 6, 8, 0, 2]]
    [[5, 3, 8, 10, 1, 2], [9, 1, 6, 10, 7, 1], [2, 7, 7, 3, 6, 5], [0, 10, 2, 4, 6, 1], [10, 0, 10, 6, 2, 2], [0, 1]]
    [(2, [1, 6, 10, 7, 9, 5]), (3, [1, 8, 3, 6, 1])]
    (fun r hr hd => Or.elim (prime_dvd_two_three_pow (a := 1) (b := 1) hr hd) (fun h => by subst h; exact ⟨[1, 6, 10, 7, 9, 5], by simp⟩) (fun h => by subst h; exact ⟨[1, 8, 3, 6, 1], by simp⟩))
    (by decide)
  have hg1 := irreducible_of_checkRabin 2 4 (by decide)
    [1, 0, 0, 1]
    [1] [1] [1]
    [[1], [0, 0, 1], [1, 0, 0, 1], [1, 1, 1, 1]]
    [[0, 0, 1], [1, 0, 0, 1], [0, 1, 1, 1], [0, 1]]
    [(2, [0, 1, 0, 1])]
    (fun r hr hd => ⟨[0, 1, 0, 1], by have : r = 2 := prime_dvd_two_pow (a := 2) hr hd; subst this; simp⟩)
    (by decide)
  have hg2 := irreducible_of_checkRabin 2 4 (by decide)
    [1, 1, 0, 0]
    [1] [1] [1]
    [[1], [0, 0, 1], [1, 1], [0, 0, 1, 1]]
    [[0, 0, 1], [1, 1], [1, 0, 1], [0, 1]]
    [(2, [1])]
    (fun r hr hd => ⟨[1], by have : r = 2 := prime_dvd_two_pow (a := 2) hr hd; subst this; simp⟩)
    (by decide)
  have hg3 := irreducible_of_checkRabin 2 4 (by decide)
    [1, 1, 1, 1]
    [1] [1] [1]
    [[1], [0, 0, 1], [1, 1, 1, 1], [0, 1]]
    [[0, 0, 1], [1, 1, 1, 1], [0, 0, 0, 1], [0, 1]]
    [(2, [0, 0, 1, 1])]
    (fun r hr hd => ⟨[0, 0, 1, 1], by have : r = 2 := prime_dvd_two_pow (a := 2) hr hd; subst this; simp⟩)
    (by decide)
  have hfac1 := factor2_of_list_eq 11 [1, 6, 26, 75, 156, 240, 277, 240, 156, 75, 26, 6, 1]
    [10, 4, 1, 5, 10, 1] [10, 1, 10, 5, 1, 4] (by decide)
  have hfac2 := factor3_of_list_eq 2 [1, 6, 26, 75, 156, 240, 277, 240, 156, 75, 26, 6, 1]
    [1, 0, 0, 1] [1, 1, 0, 0] [1, 1, 1, 1] (by decide)
  exact irreducible_of_two_primes_six (m := 2) (ℓ₁ := 11) (ℓ₂ := 2)
    (by decide) hQmon hQdeg hf1.1 hf2.1 hf1.2 hf2.2 hfac1 hg1.1 hg2.1 hg3.1
    hg1.2 hg2.2 hg3.2 hfac2

private lemma irred_Q19 : Irreducible (toPolyZ [1, 6, 28, 85, 184, 292, 341, 292, 184, 85, 28, 6, 1]) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rcases toPolyZ_monic_and_natDegree [1, 6, 28, 85, 184, 292, 341, 292, 184, 85, 28, 6, 1] 12 (by decide) (by decide) with ⟨hQmon, hQdeg⟩
  have hf1 := irreducible_of_checkRabin 13 6 (by decide)
    [12, 6, 5, 9, 12, 1]
    [0, 0, 0, 1] [12, 6, 5, 9, 12, 1] [11, 0, 8, 7, 4, 6]
    [[1], [7, 8, 4, 10, 1, 10], [12, 0, 8, 7, 9, 8], [0, 8, 10, 9, 10, 8], [10, 1, 0, 1, 11, 10], [8, 11, 10, 1, 0, 2]]
    [[7, 8, 4, 10, 1, 10], [6, 8, 4, 1, 12, 1], [4, 4, 6, 0, 4, 8], [0, 7, 1, 3, 11, 1], [10, 11, 11, 12, 11, 6], [0, 1]]
    [(2, [11, 2, 6, 10, 4, 10]), (3, [9, 5, 8, 3, 1, 4])]
    (fun r hr hd => Or.elim (prime_dvd_two_three_pow (a := 1) (b := 1) hr hd) (fun h => by subst h; exact ⟨[11, 2, 6, 10, 4, 10], by simp⟩) (fun h => by subst h; exact ⟨[9, 5, 8, 3, 1, 4], by simp⟩))
    (by decide)
  have hf2 := irreducible_of_checkRabin 13 6 (by decide)
    [12, 1, 12, 9, 5, 6]
    [0, 0, 0, 1] [12, 1, 12, 9, 5, 6] [0, 1, 7, 7, 9, 11]
    [[1], [2, 11, 3, 2, 10, 10], [9, 8, 7, 10, 1, 11], [10, 10, 7, 0, 10, 10], [10, 1, 11, 5, 5], [5, 11, 11, 3, 7, 2]]
    [[2, 11, 3, 2, 10, 10], [0, 12, 2, 2, 6, 1], [10, 3, 11, 12, 10, 8], [11, 1, 4, 8, 7, 1], [9, 11, 6, 2, 6, 6], [0, 1]]
    [(2, [1, 2, 9, 3, 7, 10]), (3, [7, 1, 9, 0, 6, 4])]
    (fun r hr hd => Or.elim (prime_dvd_two_three_pow (a := 1) (b := 1) hr hd) (fun h => by subst h; exact ⟨[1, 2, 9, 3, 7, 10], by simp⟩) (fun h => by subst h; exact ⟨[7, 1, 9, 0, 6, 4], by simp⟩))
    (by decide)
  have hg1 := irreducible_of_checkRabin 2 4 (by decide)
    [1, 0, 0, 1]
    [1] [1] [1]
    [[1], [0, 0, 1], [1, 0, 0, 1], [1, 1, 1, 1]]
    [[0, 0, 1], [1, 0, 0, 1], [0, 1, 1, 1], [0, 1]]
    [(2, [0, 1, 0, 1])]
    (fun r hr hd => ⟨[0, 1, 0, 1], by have : r = 2 := prime_dvd_two_pow (a := 2) hr hd; subst this; simp⟩)
    (by decide)
  have hg2 := irreducible_of_checkRabin 2 4 (by decide)
    [1, 1, 0, 0]
    [1] [1] [1]
    [[1], [0, 0, 1], [1, 1], [0, 0, 1, 1]]
    [[0, 0, 1], [1, 1], [1, 0, 1], [0, 1]]
    [(2, [1])]
    (fun r hr hd => ⟨[1], by have : r = 2 := prime_dvd_two_pow (a := 2) hr hd; subst this; simp⟩)
    (by decide)
  have hg3 := irreducible_of_checkRabin 2 4 (by decide)
    [1, 1, 1, 1]
    [1] [1] [1]
    [[1], [0, 0, 1], [1, 1, 1, 1], [0, 1]]
    [[0, 0, 1], [1, 1, 1, 1], [0, 0, 0, 1], [0, 1]]
    [(2, [0, 0, 1, 1])]
    (fun r hr hd => ⟨[0, 0, 1, 1], by have : r = 2 := prime_dvd_two_pow (a := 2) hr hd; subst this; simp⟩)
    (by decide)
  have hfac1 := factor2_of_list_eq 13 [1, 6, 28, 85, 184, 292, 341, 292, 184, 85, 28, 6, 1]
    [12, 6, 5, 9, 12, 1] [12, 1, 12, 9, 5, 6] (by decide)
  have hfac2 := factor3_of_list_eq 2 [1, 6, 28, 85, 184, 292, 341, 292, 184, 85, 28, 6, 1]
    [1, 0, 0, 1] [1, 1, 0, 0] [1, 1, 1, 1] (by decide)
  exact irreducible_of_two_primes_six (m := 2) (ℓ₁ := 13) (ℓ₂ := 2)
    (by decide) hQmon hQdeg hf1.1 hf2.1 hf1.2 hf2.2 hfac1 hg1.1 hg2.1 hg3.1
    hg1.2 hg2.2 hg3.2 hfac2

private lemma irred_Q23 : Irreducible (toPolyZ [1, 9, 57, 252, 836, 2156, 4423, 7324, 9880, 10911, 9880, 7324, 4423, 2156, 836, 252, 57, 9, 1]) := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases toPolyZ_monic_and_natDegree [1, 9, 57, 252, 836, 2156, 4423, 7324, 9880, 10911, 9880, 7324, 4423, 2156, 836, 252, 57, 9, 1] 18 (by decide) (by decide) with ⟨hQmon, hQdeg⟩
  have hf1 := irreducible_of_checkRabin 23 9 (by decide)
    [1, 18, 14, 1, 18, 1, 1, 2, 9]
    [0, 0, 0, 0, 0, 1] [9, 2, 6, 0, 2, 4, 10, 19, 14] [10, 13, 19, 13, 8, 4, 13, 13, 12]
    [[1], [22, 11, 14, 10, 8, 0, 4, 1, 19], [20, 10, 8, 21, 20, 13, 0, 5, 6], [12, 16, 19, 7, 15, 12, 13, 5, 9], [9, 4, 16, 9, 1, 1, 1, 17, 16], [0, 2, 19, 17, 11, 19, 9, 20, 9], [10, 3, 18, 1, 22, 6, 18, 21], [14, 17, 3, 0, 12, 15, 6, 20, 19], [19, 6, 0, 0, 7, 16, 19, 4, 7]]
    [[22, 11, 14, 10, 8, 0, 4, 1, 19], [1, 21, 15, 21, 0, 9, 0, 10, 19], [21, 7, 2, 20, 8, 14, 8, 13, 1], [3, 15, 13, 18, 0, 17, 19, 22, 5], [22, 20, 7, 6, 13, 13, 4, 12, 4], [17, 14, 1, 18, 1, 1, 2, 9, 22], [7, 13, 0, 16, 7, 12, 3, 19, 2], [8, 13, 17, 6, 9, 3, 6, 6, 20], [0, 1]]
    [(3, [21, 19, 19, 5, 17, 4, 14, 16, 10])]
    (fun r hr hd => ⟨[21, 19, 19, 5, 17, 4, 14, 16, 10], by have : r = 3 := prime_dvd_three_pow (b := 2) hr hd; subst this; simp⟩)
    (by decide)
  have hf2 := irreducible_of_checkRabin 23 9 (by decide)
    [1, 14, 21, 22, 22, 5, 22, 9, 5]
    [0, 0, 0, 0, 0, 1] [5, 2, 4, 16, 17, 1, 0, 21, 11] [10, 0, 15, 2, 4, 22, 21, 17, 5]
    [[1], [0, 19, 18, 19, 17, 14, 0, 10, 4], [4, 2, 8, 6, 5, 6, 18, 0, 21], [5, 5, 3, 1, 19, 4, 15, 18, 8], [13, 22, 5, 6, 17, 22, 1, 22, 3], [15, 12, 10, 7, 0, 15, 4, 22, 11], [5, 1, 22, 9, 3, 22, 21, 17, 11], [14, 14, 16, 8, 0, 9, 20, 2, 15], [0, 4, 21, 8, 18, 8, 9, 1, 8]]
    [[0, 19, 18, 19, 17, 14, 0, 10, 4], [2, 17, 0, 18, 8, 6, 21, 19, 4], [13, 21, 22, 22, 5, 22, 9, 5, 22], [8, 13, 18, 22, 13, 16, 18, 5, 18], [0, 19, 5, 16, 17, 17, 14, 3, 19], [21, 11, 14, 10, 14, 4, 20, 17, 1], [17, 8, 10, 3, 4, 5, 5, 3, 21], [13, 6, 5, 5, 14, 8, 5, 7, 3], [0, 1]]
    [(3, [9, 11, 10, 19, 21, 18, 2, 5, 13])]
    (fun r hr hd => ⟨[9, 11, 10, 19, 21, 18, 2, 5, 13], by have : r = 3 := prime_dvd_three_pow (b := 2) hr hd; subst this; simp⟩)
    (by decide)
  have hg1 := irreducible_of_checkRabin 3 6 (by decide)
    [2, 1, 0, 1, 0, 1]
    [1] [1] [1]
    [[1], [0, 0, 0, 1], [2, 1, 0, 1, 0, 1], [1, 1, 0, 2, 2], [2, 2, 2, 2, 0, 1], [0, 2]]
    [[0, 0, 0, 1], [1, 1, 0, 2, 2], [1, 0, 1, 0, 1, 2], [2, 1, 2, 0, 0, 2], [0, 0, 0, 0, 0, 2], [0, 1]]
    [(2, [0, 2, 2, 2, 1, 2]), (3, [1, 2, 0, 2, 1])]
    (fun r hr hd => Or.elim (prime_dvd_two_three_pow (a := 1) (b := 1) hr hd) (fun h => by subst h; exact ⟨[0, 2, 2, 2, 1, 2], by simp⟩) (fun h => by subst h; exact ⟨[1, 2, 0, 2, 1], by simp⟩))
    (by decide)
  have hg2 := irreducible_of_checkRabin 3 6 (by decide)
    [1, 0, 2, 2, 1, 2]
    [1] [1] [1]
    [[1], [0, 0, 0, 1], [1, 0, 2, 2, 1, 2], [2, 2, 0, 0, 1], [2, 1, 1, 2, 0, 2], [0, 1, 2, 1, 1]]
    [[0, 0, 0, 1], [2, 2, 0, 0, 1], [1, 1, 1, 1, 0, 2], [1, 1, 0, 2, 1, 2], [1, 1, 2, 2, 1, 2], [0, 1]]
    [(2, [0, 1, 0, 0, 0, 2]), (3, [2, 1, 0, 1, 2])]
    (fun r hr hd => Or.elim (prime_dvd_two_three_pow (a := 1) (b := 1) hr hd) (fun h => by subst h; exact ⟨[0, 1, 0, 0, 0, 2], by simp⟩) (fun h => by subst h; exact ⟨[2, 1, 0, 1, 2], by simp⟩))
    (by decide)
  have hg3 := irreducible_of_checkRabin 3 6 (by decide)
    [1, 1, 2, 1, 1, 0]
    [1] [1] [1]
    [[1], [0, 0, 0, 1], [1, 1, 2, 1, 1], [1, 2, 0, 1], [1, 1, 2, 2], [2, 2, 1, 0, 0, 2]]
    [[0, 0, 0, 1], [1, 2, 0, 1], [2, 2], [2, 0, 0, 2], [1, 1, 0, 2], [0, 1]]
    [(2, [1, 0, 1, 0, 2, 2]), (3, [2, 2, 0, 2])]
    (fun r hr hd => Or.elim (prime_dvd_two_three_pow (a := 1) (b := 1) hr hd) (fun h => by subst h; exact ⟨[1, 0, 1, 0, 2, 2], by simp⟩) (fun h => by subst h; exact ⟨[2, 2, 0, 2], by simp⟩))
    (by decide)
  have hfac1 := factor2_of_list_eq 23 [1, 9, 57, 252, 836, 2156, 4423, 7324, 9880, 10911, 9880, 7324, 4423, 2156, 836, 252, 57, 9, 1]
    [1, 18, 14, 1, 18, 1, 1, 2, 9] [1, 14, 21, 22, 22, 5, 22, 9, 5] (by decide)
  have hfac2 := factor3_of_list_eq 3 [1, 9, 57, 252, 836, 2156, 4423, 7324, 9880, 10911, 9880, 7324, 4423, 2156, 836, 252, 57, 9, 1]
    [2, 1, 0, 1, 0, 1] [1, 0, 2, 2, 1, 2] [1, 1, 2, 1, 1, 0] (by decide)
  exact irreducible_of_two_primes_six (m := 3) (ℓ₁ := 23) (ℓ₂ := 3)
    (by decide) hQmon hQdeg hf1.1 hf2.1 hf1.2 hf2.2 hfac1 hg1.1 hg2.1 hg3.1
    hg1.2 hg2.2 hg3.2 hfac2

private lemma irred_Q29 : Irreducible (toPolyZ [1, 12, 100, 594, 2695, 9702, 28432, 69042, 140695, 242784, 357010, 449232, 484867, 449232, 357010, 242784, 140695, 69042, 28432, 9702, 2695, 594, 100, 12, 1]) := by
  have : Fact (Nat.Prime 71) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rcases toPolyZ_monic_and_natDegree [1, 12, 100, 594, 2695, 9702, 28432, 69042, 140695, 242784, 357010, 449232, 484867, 449232, 357010, 242784, 140695, 69042, 28432, 9702, 2695, 594, 100, 12, 1] 24 (by decide) (by decide) with ⟨hQmon, hQdeg⟩
  have hf1 := irreducible_of_checkRabin 71 12 (by decide)
    [70, 55, 5, 57, 37, 41, 63, 25, 48, 14, 44, 4]
    [10, 27, 19, 42, 19, 4, 17, 25, 11, 30, 70, 36] [8, 11, 61, 40, 70, 19, 34, 24, 41, 25, 25, 31] [17, 19, 52, 33, 29, 13, 14, 17, 17, 66, 36, 37]
    [[1], [55, 57, 10, 50, 66, 40, 14, 48, 44, 55, 32, 33], [49, 69, 0, 14, 38, 31, 65, 13, 25, 41, 23, 18], [9, 69, 42, 55, 60, 53, 42, 11, 43, 59, 24, 23], [21, 17, 67, 16, 67, 6, 28, 23, 34, 12, 2, 63], [39, 61, 48, 53, 51, 2, 24, 16, 28, 51, 52, 46], [52, 36, 4, 43, 66, 7, 69, 18, 37, 37, 6, 10], [14, 17, 62, 13, 24, 10, 22, 35, 59, 21, 51, 29], [45, 3, 19, 57, 30, 59, 3, 40, 0, 9, 25], [49, 43, 64, 33, 59, 2, 5, 66, 70, 63, 40, 63], [34, 35, 14, 63, 12, 38, 52, 4, 33, 32, 39, 39], [19, 45, 10, 48, 23, 10, 38, 41, 56, 66, 57, 38]]
    [[55, 57, 10, 50, 66, 40, 14, 48, 44, 55, 32, 33], [27, 49, 67, 31, 17, 38, 59, 35, 58, 24, 14, 23], [50, 4, 1, 54, 63, 61, 55, 38, 0, 1, 57, 29], [0, 16, 50, 35, 70, 31, 48, 69, 25, 32, 66, 1], [45, 22, 44, 3, 8, 25, 66, 26, 59, 8, 30, 55], [70, 29, 29, 41, 46, 32, 47, 21, 60, 40, 63, 41], [13, 34, 48, 60, 59, 33, 7, 61, 47, 25, 21, 64], [15, 66, 14, 34, 30, 8, 46, 23, 57, 27, 67, 1], [65, 67, 53, 58, 24, 24, 16, 38, 41, 26, 55, 15], [37, 24, 5, 34, 25, 12, 58, 70, 15, 41, 15, 21], [53, 57, 34, 26, 18, 51, 10, 68, 20, 5, 6, 1], [0, 1]]
    [(2, [14, 37, 68, 49, 62, 21, 68, 68, 44, 11, 53, 51]), (3, [36, 16, 14, 59, 29, 20, 52, 16, 58, 4, 34, 29])]
    (fun r hr hd => Or.elim (prime_dvd_two_three_pow (a := 2) (b := 1) hr hd) (fun h => by subst h; exact ⟨[14, 37, 68, 49, 62, 21, 68, 68, 44, 11, 53, 51], by simp⟩) (fun h => by subst h; exact ⟨[36, 16, 14, 59, 29, 20, 52, 16, 58, 4, 34, 29], by simp⟩))
    (by decide)
  have hf2 := irreducible_of_checkRabin 71 12 (by decide)
    [70, 4, 44, 14, 48, 25, 63, 41, 37, 57, 5, 55]
    [63, 10, 24, 69, 34, 39, 49, 38, 20, 53, 63, 27] [64, 11, 34, 65, 17, 20, 36, 54, 45, 39, 15, 22] [12, 4, 49, 29, 29, 35, 9, 6, 4, 66, 59, 54]
    [[1], [61, 64, 6, 22, 39, 45, 24, 64, 54, 59, 47, 33], [33, 62, 48, 8, 59, 29, 15, 18, 27, 4, 15, 58], [51, 35, 56, 68, 37, 42, 26, 7, 49, 43, 43, 34], [3, 31, 31, 7, 11, 57, 16, 33, 52, 16, 66, 31], [33, 23, 31, 57, 7, 52, 33, 35, 60, 9, 19, 13], [17, 70, 27, 0, 9, 68, 0, 50, 19, 35, 52, 42], [46, 30, 55, 31, 7, 11, 22, 32, 13, 27, 16, 69], [25, 25, 38, 49, 43, 32, 70, 59, 55, 38, 61, 31], [32, 24, 1, 62, 61, 5, 43, 10, 53, 28, 39, 27], [37, 42, 44, 19, 17, 0, 13, 16, 50, 61, 4, 32], [26, 27, 61, 13, 13, 56, 5, 24, 58, 39, 38, 63]]
    [[61, 64, 6, 22, 39, 45, 24, 64, 54, 59, 47, 33], [28, 28, 29, 64, 9, 51, 28, 26, 57, 13, 26, 23], [31, 53, 0, 20, 35, 44, 19, 35, 28, 32, 49, 29], [66, 27, 57, 23, 46, 8, 30, 34, 14, 66, 16, 1], [28, 11, 34, 27, 32, 38, 70, 50, 70, 35, 7, 55], [30, 62, 48, 29, 6, 38, 37, 64, 41, 32, 33, 41], [10, 65, 35, 1, 33, 9, 21, 15, 66, 69, 44, 64], [0, 67, 31, 26, 68, 49, 30, 0, 34, 51, 15, 1], [44, 63, 49, 28, 33, 30, 3, 61, 51, 17, 39, 15], [46, 51, 2, 4, 68, 22, 68, 24, 20, 52, 3, 21], [66, 5, 64, 40, 57, 21, 25, 53, 62, 0, 5, 1], [0, 1]]
    [(2, [70, 35, 51, 55, 13, 16, 36, 3, 50, 14, 11, 51]), (3, [63, 68, 34, 12, 3, 0, 60, 3, 38, 52, 1, 29])]
    (fun r hr hd => Or.elim (prime_dvd_two_three_pow (a := 2) (b := 1) hr hd) (fun h => by subst h; exact ⟨[70, 35, 51, 55, 13, 16, 36, 3, 50, 14, 11, 51], by simp⟩) (fun h => by subst h; exact ⟨[63, 68, 34, 12, 3, 0, 60, 3, 38, 52, 1, 29], by simp⟩))
    (by decide)
  have hg1 := irreducible_of_checkRabin 7 8 (by decide)
    [6, 0, 2, 1, 6, 1, 5, 3]
    [0, 1] [0, 0, 1] [0, 0, 0, 0, 1]
    [[1], [0, 0, 0, 0, 0, 0, 0, 1], [4, 3, 5, 2, 3, 1, 5, 6], [0, 0, 1, 3, 3, 5, 3, 5], [1, 6, 3, 1, 6, 3, 3, 5], [6, 0, 0, 4, 5, 0, 5, 1], [2, 0, 1, 5, 5, 6, 3, 5], [3, 5, 5, 3, 3, 4, 0, 3]]
    [[0, 0, 0, 0, 0, 0, 0, 1], [3, 5, 5, 3, 3, 4, 0, 3], [3, 6, 3, 5, 1, 6, 0, 1], [6, 6], [6, 0, 0, 0, 0, 0, 0, 6], [3, 2, 2, 4, 4, 3, 0, 4], [3, 1, 4, 2, 6, 1, 0, 6], [0, 1]]
    [(2, [5, 4, 1, 6, 1, 6, 0, 3])]
    (fun r hr hd => ⟨[5, 4, 1, 6, 1, 6, 0, 3], by have : r = 2 := prime_dvd_two_pow (a := 3) hr hd; subst this; simp⟩)
    (by decide)
  have hg2 := irreducible_of_checkRabin 7 8 (by decide)
    [6, 6, 2, 4, 3, 4, 2, 6]
    [0, 1] [0, 0, 1] [0, 0, 0, 0, 1]
    [[1], [0, 0, 0, 0, 0, 0, 0, 1], [4, 6, 2, 3, 4, 5, 4, 2], [5, 0, 5, 1, 5, 1, 3, 3], [5, 3, 2, 2, 4, 6, 0, 6], [6, 5, 5, 4, 4, 6, 3, 2], [5, 5, 5, 4, 4, 4, 1, 2], [6, 2, 3, 2, 6, 4, 3, 6]]
    [[0, 0, 0, 0, 0, 0, 0, 1], [6, 2, 3, 2, 6, 4, 3, 6], [0, 6, 4, 0, 5, 1, 2, 2], [6, 2, 4, 3, 4, 2, 6, 6], [2, 4, 5, 4, 3, 2, 6, 4], [4, 3, 4, 2, 3, 1], [2, 3, 1, 3, 0, 4, 4, 2], [0, 1]]
    [(2, [5, 3, 6, 3, 3, 6, 5, 3])]
    (fun r hr hd => ⟨[5, 3, 6, 3, 3, 6, 5, 3], by have : r = 2 := prime_dvd_two_pow (a := 3) hr hd; subst this; simp⟩)
    (by decide)
  have hg3 := irreducible_of_checkRabin 7 8 (by decide)
    [6, 3, 5, 1, 6, 1, 2, 0]
    [0, 1] [0, 0, 1] [0, 0, 0, 0, 1]
    [[1], [0, 0, 0, 0, 0, 0, 0, 1], [4, 4, 6, 1, 4, 5, 4, 3], [2, 4, 6, 5, 6, 3, 6, 5], [3, 4, 5, 5, 3, 1, 1, 1], [0, 1, 0, 1, 6, 1, 4, 3], [1, 6, 1, 6, 4, 0, 6, 3], [2, 1, 4, 0, 4, 0, 4, 6]]
    [[0, 0, 0, 0, 0, 0, 0, 1], [2, 1, 4, 0, 4, 0, 4, 6], [4, 6, 2, 6, 5, 3, 5, 2], [6, 3, 2, 6, 0, 1, 1, 6], [4, 3, 3, 4, 1, 1, 1, 4], [1, 1, 1, 0, 2, 1], [4, 6, 2, 5, 2, 1, 3, 2], [0, 1]]
    [(2, [3, 2, 5, 0, 1, 4, 2, 3])]
    (fun r hr hd => ⟨[3, 2, 5, 0, 1, 4, 2, 3], by have : r = 2 := prime_dvd_two_pow (a := 3) hr hd; subst this; simp⟩)
    (by decide)
  have hfac1 := factor2_of_list_eq 71 [1, 12, 100, 594, 2695, 9702, 28432, 69042, 140695, 242784, 357010, 449232, 484867, 449232, 357010, 242784, 140695, 69042, 28432, 9702, 2695, 594, 100, 12, 1]
    [70, 55, 5, 57, 37, 41, 63, 25, 48, 14, 44, 4] [70, 4, 44, 14, 48, 25, 63, 41, 37, 57, 5, 55] (by decide)
  have hfac2 := factor3_of_list_eq 7 [1, 12, 100, 594, 2695, 9702, 28432, 69042, 140695, 242784, 357010, 449232, 484867, 449232, 357010, 242784, 140695, 69042, 28432, 9702, 2695, 594, 100, 12, 1]
    [6, 0, 2, 1, 6, 1, 5, 3] [6, 6, 2, 4, 3, 4, 2, 6] [6, 3, 5, 1, 6, 1, 2, 0] (by decide)
  exact irreducible_of_two_primes_six (m := 4) (ℓ₁ := 71) (ℓ₂ := 7)
    (by decide) hQmon hQdeg hf1.1 hf2.1 hf1.2 hf2.2 hfac1 hg1.1 hg2.1 hg3.1
    hg1.2 hg2.2 hg3.2 hfac2

private lemma irred_Q31 : Irreducible (toPolyZ [1, 12, 104, 638, 2984, 11052, 33235, 82572, 171584, 300788, 447464, 567072, 613525, 567072, 447464, 300788, 171584, 82572, 33235, 11052, 2984, 638, 104, 12, 1]) := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases toPolyZ_monic_and_natDegree [1, 12, 104, 638, 2984, 11052, 33235, 82572, 171584, 300788, 447464, 567072, 613525, 567072, 447464, 300788, 171584, 82572, 33235, 11052, 2984, 638, 104, 12, 1] 24 (by decide) (by decide) with ⟨hQmon, hQdeg⟩
  have hf1 := irreducible_of_checkRabin 23 12 (by decide)
    [22, 10, 18, 14, 13, 0, 22, 14, 1, 17, 3, 1]
    [0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [3, 11, 5, 2, 19, 8, 18, 10, 22, 15, 10, 22]
    [[1], [2, 17, 9, 12, 1, 16, 14, 5, 18, 2, 18, 7], [11, 2, 11, 4, 16, 7, 14, 12, 5, 19, 13, 12], [0, 11, 6, 3, 16, 21, 5, 8, 15, 3, 9, 17], [11, 17, 5, 14, 4, 11, 12, 12, 14, 9, 4, 18], [14, 16, 13, 22, 7, 9, 0, 3, 22, 10, 6, 19], [0, 19, 15, 7, 15, 18, 13, 11, 2, 14, 18, 11], [14, 7, 13, 4, 19, 9, 2, 21, 16, 1, 14, 11], [7, 8, 20, 8, 13, 14, 6, 13, 22, 4, 14, 14], [6, 21, 2, 9, 0, 6, 18, 7, 7, 2, 10, 4], [20, 22, 1, 14, 9, 8, 17, 10, 9, 9, 7, 18], [19, 2, 4, 6, 5, 2, 9, 17, 12, 20, 5, 5]]
    [[2, 17, 9, 12, 1, 16, 14, 5, 18, 2, 18, 7], [13, 22, 3, 20, 9, 12, 14, 5, 5, 0, 6, 17], [8, 3, 12, 12, 7, 0, 0, 19, 13, 11, 0, 12], [0, 13, 15, 17, 16, 7, 17, 15, 7, 22, 21, 1], [7, 1, 18, 21, 14, 2, 22, 4, 0, 6, 18, 16], [18, 13, 8, 16, 9, 19, 11, 3, 17, 2, 8, 20], [14, 22, 10, 13, 8, 0, 4, 5, 11, 2, 21, 16], [12, 5, 9, 10, 0, 1, 9, 22, 6, 20, 22, 1], [6, 13, 19, 13, 0, 0, 13, 13, 9, 7, 20, 19], [1, 11, 0, 0, 2, 20, 19, 7, 10, 12, 19, 9], [12, 17, 12, 4, 3, 15, 15, 17, 19, 8, 8, 20], [0, 1]]
    [(2, [11, 2, 15, 2, 20, 4, 16, 16, 15, 2, 19, 22]), (3, [2, 20, 15, 4, 5, 15, 6, 13, 18, 3, 12, 7])]
    (fun r hr hd => Or.elim (prime_dvd_two_three_pow (a := 2) (b := 1) hr hd) (fun h => by subst h; exact ⟨[11, 2, 15, 2, 20, 4, 16, 16, 15, 2, 19, 22], by simp⟩) (fun h => by subst h; exact ⟨[2, 20, 15, 4, 5, 15, 6, 13, 18, 3, 12, 7], by simp⟩))
    (by decide)
  have hf2 := irreducible_of_checkRabin 23 12 (by decide)
    [22, 1, 3, 17, 1, 14, 22, 0, 13, 14, 18, 10]
    [0, 0, 0, 0, 0, 1] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] [8, 20, 17, 17, 6, 15, 21, 11, 22, 9, 7, 21]
    [[1], [19, 17, 1, 12, 4, 3, 13, 14, 0, 0, 13, 7], [21, 8, 6, 22, 8, 14, 4, 21, 3, 3, 16, 20], [6, 4, 16, 7, 17, 11, 0, 5, 11, 11, 22, 5], [18, 9, 17, 9, 4, 15, 16, 2, 2, 14, 7, 21], [21, 22, 5, 0, 6, 11, 11, 15, 0, 3, 22, 20], [3, 8, 5, 8, 4, 20, 14, 11, 2, 11, 6, 9], [7, 10, 16, 1, 9, 17, 8, 13, 2, 9, 1, 12], [2, 2, 10, 8, 8, 8, 9, 20, 16, 13, 19, 16], [15, 7, 0, 20, 4, 4, 17, 3, 2, 22, 5, 8], [17, 6, 5, 21, 1, 10, 11, 7, 1, 6, 15, 12], [9, 15, 14, 21, 12, 20, 5, 6, 16, 14, 5, 12]]
    [[19, 17, 1, 12, 4, 3, 13, 14, 0, 0, 13, 7], [2, 0, 14, 10, 14, 0, 12, 2, 0, 1, 20, 17], [16, 17, 15, 19, 11, 0, 4, 16, 19, 4, 17, 12], [21, 20, 6, 22, 9, 1, 0, 10, 9, 5, 13, 1], [16, 20, 21, 2, 15, 1, 5, 5, 21, 16, 20, 16], [1, 12, 19, 1, 6, 8, 17, 13, 20, 10, 5, 20], [12, 8, 1, 1, 22, 0, 21, 12, 0, 5, 17, 16], [0, 22, 21, 8, 14, 18, 6, 17, 16, 16, 12, 1], [20, 4, 13, 15, 6, 10, 1, 15, 12, 1, 5, 19], [7, 21, 3, 9, 11, 7, 6, 14, 15, 18, 11, 9], [11, 19, 1, 16, 3, 21, 7, 20, 3, 16, 5, 20], [0, 1]]
    [(2, [21, 22, 14, 6, 9, 18, 15, 3, 18, 10, 16, 22]), (3, [4, 21, 2, 3, 10, 16, 18, 19, 3, 15, 19, 7])]
    (fun r hr hd => Or.elim (prime_dvd_two_three_pow (a := 2) (b := 1) hr hd) (fun h => by subst h; exact ⟨[21, 22, 14, 6, 9, 18, 15, 3, 18, 10, 16, 22], by simp⟩) (fun h => by subst h; exact ⟨[4, 21, 2, 3, 10, 16, 18, 19, 3, 15, 19, 7], by simp⟩))
    (by decide)
  have hg1 := irreducible_of_checkRabin 3 8 (by decide)
    [2, 0, 2, 1, 1, 1, 2, 0]
    [1] [1] [1]
    [[1], [0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 2, 0, 2, 1, 1, 1, 2], [1, 2, 2, 1, 0, 2, 0, 2], [0, 0, 1, 1, 0, 1, 0, 2], [1, 0, 2, 2, 0, 2, 1, 2], [0, 2, 1, 0, 2, 2, 2, 1]]
    [[0, 0, 0, 1], [0, 2, 0, 2, 1, 1, 1, 2], [2, 1, 1, 1, 0, 2, 1], [0, 2, 1, 1, 1, 2, 0, 2], [1, 2, 0, 1, 2, 0, 0, 1], [0, 2, 2, 0, 0, 1, 0, 1], [0, 2, 2, 0, 2, 0, 1], [0, 1]]
    [(2, [2, 1, 1, 2, 2, 0, 1])]
    (fun r hr hd => ⟨[2, 1, 1, 2, 2, 0, 1], by have : r = 2 := prime_dvd_two_pow (a := 3) hr hd; subst this; simp⟩)
    (by decide)
  have hg2 := irreducible_of_checkRabin 3 8 (by decide)
    [1, 2, 2, 0, 2, 2, 0, 2]
    [1] [1] [1]
    [[1], [0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [2, 2, 0, 2, 1, 0, 2, 1], [2, 2, 1, 0, 2, 0, 0, 1], [1, 1, 1, 2, 0, 1], [1, 2, 2, 1, 0, 0, 2, 2], [0, 0, 2, 2, 0, 2, 2, 1]]
    [[0, 0, 0, 1], [2, 2, 0, 2, 1, 0, 2, 1], [1, 1, 1, 1, 1, 2, 1, 2], [2, 2], [2, 0, 0, 2], [0, 1, 0, 1, 2, 0, 1, 2], [1, 2, 2, 2, 2, 1, 2, 1], [0, 1]]
    [(2, [0, 2, 1, 1, 0, 2, 2, 1])]
    (fun r hr hd => ⟨[0, 2, 1, 1, 0, 2, 2, 1], by have : r = 2 := prime_dvd_two_pow (a := 3) hr hd; subst this; simp⟩)
    (by decide)
  have hg3 := irreducible_of_checkRabin 3 8 (by decide)
    [1, 1, 0, 1, 1, 0, 1, 1]
    [1] [1] [1]
    [[1], [0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [1, 2, 1, 1, 2, 1, 1, 2], [0, 0, 2, 0, 2, 0, 0, 2], [1, 0, 1, 0, 0, 0, 0, 2], [1, 0, 1, 1, 0, 2], [2, 2, 0, 0, 2, 1, 0, 2]]
    [[0, 0, 0, 1], [1, 2, 1, 1, 2, 1, 1, 2], [2, 0, 1, 1, 1, 2, 2], [1, 2, 1, 0, 1, 2, 2, 2], [0, 1, 0, 1, 0, 0, 1, 1], [1, 1, 2, 0, 1, 1, 1, 1], [2, 2, 1, 2, 1, 0, 2], [0, 1]]
    [(2, [0, 0, 2, 1, 1, 0, 2])]
    (fun r hr hd => ⟨[0, 0, 2, 1, 1, 0, 2], by have : r = 2 := prime_dvd_two_pow (a := 3) hr hd; subst this; simp⟩)
    (by decide)
  have hfac1 := factor2_of_list_eq 23 [1, 12, 104, 638, 2984, 11052, 33235, 82572, 171584, 300788, 447464, 567072, 613525, 567072, 447464, 300788, 171584, 82572, 33235, 11052, 2984, 638, 104, 12, 1]
    [22, 10, 18, 14, 13, 0, 22, 14, 1, 17, 3, 1] [22, 1, 3, 17, 1, 14, 22, 0, 13, 14, 18, 10] (by decide)
  have hfac2 := factor3_of_list_eq 3 [1, 12, 104, 638, 2984, 11052, 33235, 82572, 171584, 300788, 447464, 567072, 613525, 567072, 447464, 300788, 171584, 82572, 33235, 11052, 2984, 638, 104, 12, 1]
    [2, 0, 2, 1, 1, 1, 2, 0] [1, 2, 2, 0, 2, 2, 0, 2] [1, 1, 0, 1, 1, 0, 1, 1] (by decide)
  exact irreducible_of_two_primes_six (m := 4) (ℓ₁ := 23) (ℓ₂ := 3)
    (by decide) hQmon hQdeg hf1.1 hf2.1 hf1.2 hf2.2 hfac1 hg1.1 hg2.1 hg3.1
    hg1.2 hg2.2 hg3.2 hfac2

/-- Main proof of `H1`: every residual Cauchy polynomial `Q_p` for prime `11 ≤ p ≤ 31` is
irreducible in `ℤ[X]`. -/
theorem proof_H1 : OMA.R_arxiv_2510_00020_R1.H1 := by
  intro p hp hp11 hp31 Q _ hfac
  interval_cases p
  · rw [eq_toPolyZ_of_checkCauchyFactor 11 1 (by decide)
      [1, 3, 7, 9, 7, 3, 1] (by decide) Q hfac]
    exact irred_Q11
  · exfalso; norm_num at hp
  · rw [eq_toPolyZ_of_checkCauchyFactor 13 2 (by decide)
      [1, 3, 8, 11, 8, 3, 1] (by decide) Q hfac]
    exact irred_Q13
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [eq_toPolyZ_of_checkCauchyFactor 17 1 (by decide)
      [1, 6, 26, 75, 156, 240, 277, 240, 156, 75, 26, 6, 1] (by decide) Q hfac]
    exact irred_Q17
  · exfalso; norm_num at hp
  · rw [eq_toPolyZ_of_checkCauchyFactor 19 2 (by decide)
      [1, 6, 28, 85, 184, 292, 341, 292, 184, 85, 28, 6, 1] (by decide) Q hfac]
    exact irred_Q19
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [eq_toPolyZ_of_checkCauchyFactor 23 1 (by decide)
      [1, 9, 57, 252, 836, 2156, 4423, 7324, 9880, 10911,
       9880, 7324, 4423, 2156, 836, 252, 57, 9, 1] (by decide) Q hfac]
    exact irred_Q23
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [eq_toPolyZ_of_checkCauchyFactor 29 1 (by decide)
      [1, 12, 100, 594, 2695, 9702, 28432, 69042, 140695, 242784, 357010, 449232,
       484867, 449232, 357010, 242784, 140695, 69042, 28432, 9702, 2695, 594, 100, 12, 1]
      (by decide) Q hfac]
    exact irred_Q29
  · exfalso; norm_num at hp
  · rw [eq_toPolyZ_of_checkCauchyFactor 31 2 (by decide)
      [1, 12, 104, 638, 2984, 11052, 33235, 82572, 171584, 300788, 447464, 567072,
       613525, 567072, 447464, 300788, 171584, 82572, 33235, 11052, 2984, 638, 104, 12, 1]
      (by decide) Q hfac]
    exact irred_Q31

end OMA.P_arxiv_2510_00020_R1_H1

theorem OMA.solution : OMA.R_arxiv_2510_00020_R1.H1 :=
  OMA.P_arxiv_2510_00020_R1_H1.proof_H1
