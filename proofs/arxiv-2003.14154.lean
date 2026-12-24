import OMAStatements.S_arxiv_2003_14154
import Mathlib

open Polynomial

private lemma minpoly_coeff_zero_ne_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (g : V ≃ₗ[K] V) :
    (minpoly K g.toLinearMap).coeff 0 ≠ 0 := by
  intro h0
  set p := minpoly K g.toLinearMap
  have hne : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral g.toLinearMap)
  have hdvd : X ∣ p := X_dvd_iff.mpr h0
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := fun h => hne (by rw [hq, h, mul_zero])
  have hq_aeval : aeval g.toLinearMap q = 0 := by
    have hmul : g.toLinearMap * aeval g.toLinearMap q = 0 := by
      have := minpoly.aeval K g.toLinearMap
      change aeval g.toLinearMap p = 0 at this
      rw [hq, map_mul, aeval_X] at this
      exact this
    ext v
    have hv := congr_arg (fun f : Module.End K V => f v) hmul
    simp only [Module.End.mul_apply, LinearMap.zero_apply] at hv
    exact g.injective (by simpa using hv)
  have hle : p.natDegree ≤ q.natDegree := by
    have hdeg := minpoly.min K g.toLinearMap (p := q * C (q.leadingCoeff)⁻¹)
    have hmon : (q * C (q.leadingCoeff)⁻¹).Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C,
        mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hq_ne)]
    have hev : aeval g.toLinearMap (q * C (q.leadingCoeff)⁻¹) = 0 := by
      rw [map_mul, hq_aeval, zero_mul]
    have hdeg_le := hdeg hmon hev
    rw [degree_mul, degree_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hq_ne)), add_zero] at hdeg_le
    exact natDegree_le_natDegree hdeg_le
  have hdeg_eq : p.natDegree = q.natDegree + 1 := by
    rw [hq, natDegree_X_mul hq_ne]
  omega

private lemma isSemisimple_zpow {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (g : V ≃ₗ[K] V) (hss : Module.End.IsSemisimple g.toLinearMap) (m : ℤ) :
    Module.End.IsSemisimple (g ^ m).toLinearMap := by
  cases m with
  | ofNat n =>
    have : (g ^ (Int.ofNat n)).toLinearMap = g.toLinearMap ^ n := by
      induction n with
      | zero => ext v; simp
      | succ n ih =>
        ext v
        have h1 : g ^ (Int.ofNat (n + 1)) = g ^ (Int.ofNat n) * g := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, zpow_add_one]
        rw [h1, pow_succ]
        change (g ^ (Int.ofNat n)).toLinearMap (g.toLinearMap v) =
          (g.toLinearMap ^ n) (g.toLinearMap v)
        rw [ih]
    rw [this]
    exact hss.pow n
  | negSucc n =>
    have hinv_mem : g.symm.toLinearMap ∈ Algebra.adjoin K {g.toLinearMap} := by
      set p := minpoly K g.toLinearMap
      have hc0 : p.coeff 0 ≠ 0 := minpoly_coeff_zero_ne_zero g
      have hdiv : X ∣ (p - C (p.coeff 0)) := X_dvd_iff.mpr (by simp)
      obtain ⟨q, hq⟩ := hdiv
      have hrel : g.toLinearMap * aeval g.toLinearMap q = -algebraMap K (Module.End K V) (p.coeff 0) := by
        have h0 := minpoly.aeval K g.toLinearMap
        change aeval g.toLinearMap p = 0 at h0
        have := congr_arg (aeval g.toLinearMap) hq
        rw [map_sub, h0, zero_sub, map_mul, aeval_X, aeval_C] at this
        exact this.symm
      have hsymm_eq : g.symm.toLinearMap = aeval g.toLinearMap (C (-(p.coeff 0)⁻¹) * q) := by
        rw [map_mul, aeval_C]
        ext v
        apply g.injective
        change g.toLinearMap (g.symm.toLinearMap v) =
          g.toLinearMap ((algebraMap K (Module.End K V) (-(p.coeff 0)⁻¹) * aeval g.toLinearMap q) v)
        have hcomm : g.toLinearMap * algebraMap K (Module.End K V) (-(p.coeff 0)⁻¹) =
            algebraMap K (Module.End K V) (-(p.coeff 0)⁻¹) * g.toLinearMap :=
          (Algebra.commutes _ _).symm
        have hmul : g.toLinearMap *
            (algebraMap K (Module.End K V) (-(p.coeff 0)⁻¹) * aeval g.toLinearMap q) = 1 := by
          rw [← mul_assoc, hcomm, mul_assoc, hrel, mul_neg, ← map_mul,
            neg_mul, inv_mul_cancel₀ hc0, map_neg, map_one, neg_neg]
        have := congr_arg (fun f : Module.End K V => f v) hmul
        simpa using this.symm
      rw [hsymm_eq, Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨_, rfl⟩
    have hinv_ss : Module.End.IsSemisimple g.symm.toLinearMap :=
      hss.of_mem_adjoin_singleton hinv_mem
    have : (g ^ (Int.negSucc n)).toLinearMap = g.symm.toLinearMap ^ (n + 1) := by
      rw [zpow_negSucc, ← inv_pow]
      have hinv : g⁻¹ = g.symm := rfl
      rw [hinv]
      generalize n + 1 = k
      induction k with
      | zero => ext v; simp
      | succ k ih =>
        ext v
        rw [pow_succ, pow_succ]
        change (g.symm ^ k).toLinearMap (g.symm.toLinearMap v) =
          (g.symm.toLinearMap ^ k) (g.symm.toLinearMap v)
        rw [ih]
    rw [this]
    exact hinv_ss.pow (n + 1)

private lemma isSemisimple_of_pow_isSemisimple {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (g : V ≃ₗ[K] V) {d : ℕ} (hd : 0 < d) (hss : Module.End.IsSemisimple (g ^ d).toLinearMap) :
    Module.End.IsSemisimple g.toLinearMap := by
  have hgd : ∀ k : ℕ, (g ^ k).toLinearMap = g.toLinearMap ^ k := by
    intro k
    induction k with
    | zero => ext v; simp
    | succ k ih =>
      ext v
      rw [pow_succ, pow_succ]
      change (g ^ k).toLinearMap (g.toLinearMap v) =
        (g.toLinearMap ^ k) (g.toLinearMap v)
      rw [ih]
  set p : K[X] := minpoly K (g ^ d).toLinearMap
  have hp_sq : Squarefree p := hss.minpoly_squarefree
  have hp_sep : p.Separable := PerfectField.separable_iff_squarefree.mpr hp_sq
  have hp0 : p.coeff 0 ≠ 0 := minpoly_coeff_zero_ne_zero (g ^ d)
  set P : K[X] := p.comp (X ^ d)
  have hP_aeval : aeval g.toLinearMap P = 0 := by
    rw [show P = p.comp (X ^ d) from rfl, aeval_comp, map_pow, aeval_X, ← hgd d]
    exact minpoly.aeval K (g ^ d).toLinearMap
  have hP_sep : P.Separable := by
    rw [Polynomial.Separable]
    have hderiv : derivative P =
        (derivative p).comp (X ^ d) * (C (d : K) * X ^ (d - 1)) := by
      rw [show P = p.comp (X ^ d) from rfl, derivative_comp, derivative_X_pow]
      ring
    rw [hderiv]
    have hc1 : IsCoprime P ((derivative p).comp (X ^ d)) := by
      obtain ⟨a, b, hab⟩ := hp_sep
      refine ⟨a.comp (X ^ d), b.comp (X ^ d), ?_⟩
      have := congr_arg (fun q : K[X] => q.comp (X ^ d)) hab
      simpa [P, add_comp, mul_comp, one_comp] using this
    have hc2 : IsCoprime P (C (d : K)) := by
      have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      refine ⟨0, C (d : K)⁻¹, ?_⟩
      rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hd_ne, map_one]
    have hc3 : IsCoprime P X := by
      have hP0 : P.coeff 0 = p.coeff 0 := by
        rw [show P = p.comp (X ^ d) from rfl, coeff_zero_eq_eval_zero, eval_comp,
          eval_pow, eval_X, zero_pow (Nat.ne_of_gt hd), ← coeff_zero_eq_eval_zero]
      obtain ⟨q, hq⟩ : X ∣ (P - C (P.coeff 0)) := X_dvd_iff.mpr (by simp)
      set c : K := P.coeff 0
      refine ⟨C c⁻¹, -(C c⁻¹ * q), ?_⟩
      have hP0_ne : c ≠ 0 := by rwa [show c = p.coeff 0 from hP0]
      have hPeq : P = C c + X * q := by linear_combination hq
      rw [hPeq, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hP0_ne, map_one]
      ring
    exact hc1.mul_right (hc2.mul_right (hc3.pow_right))
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hP_sep.squarefree hP_aeval

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14154.main := by
  intro K _ _ V _ _ _ W _ I _ σq hdecomp φ hIfin hss w
  obtain ⟨m, s, hsI, rfl⟩ := hdecomp w
  let N : Subgroup (V ≃ₗ[K] V) := I.map φ
  have hN_fin : Finite N := by
    have : (N : Set (V ≃ₗ[K] V)) = φ '' (I : Set W) := Subgroup.coe_map φ I
    exact Set.Finite.to_subtype (this ▸ hIfin)
  let : Fintype N := Fintype.ofFinite N
  have hN_norm : ∀ g : W, ∀ z ∈ N, φ g * z * (φ g)⁻¹ ∈ N := by
    rintro g _ ⟨t, htI, rfl⟩
    refine ⟨g * t * g⁻¹, Subgroup.Normal.conj_mem ‹I.Normal› t htI g, ?_⟩
    simp [map_mul, map_inv]
  let x : V ≃ₗ[K] V := φ (σq ^ m)
  let y : V ≃ₗ[K] V := φ s
  have hyN : y ∈ N := ⟨s, hsI, rfl⟩
  let conjPerm : Equiv.Perm N :=
    { toFun := fun z => ⟨x * z.1 * x⁻¹, hN_norm (σq ^ m) z.1 z.2⟩
      invFun := fun z => ⟨x⁻¹ * z.1 * x, by
        simpa [x, map_inv] using hN_norm (σq ^ m)⁻¹ z.1 z.2⟩
      left_inv := fun z => by ext; simp [mul_assoc]
      right_inv := fun z => by ext; simp [mul_assoc] }
  let r : ℕ := orderOf conjPerm
  have hr_pos : 0 < r := orderOf_pos conjPerm
  have hcomm_N : ∀ z ∈ N, x ^ r * z = z * x ^ r := by
    intro z hz
    have hpow : ∀ t : ℕ, (conjPerm ^ t) ⟨z, hz⟩ =
        ⟨x ^ t * z * (x ^ t)⁻¹, by
          induction t with
          | zero => simpa using hz
          | succ t ih =>
            have h1 : x ^ (t + 1) * z * (x ^ (t + 1))⁻¹ =
                x * (x ^ t * z * (x ^ t)⁻¹) * x⁻¹ := by
              rw [pow_succ', mul_inv_rev]; group
            rw [h1]
            exact hN_norm (σq ^ m) _ ih⟩ := by
      intro t
      induction t with
      | zero => ext; simp
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        ext; simp [conjPerm, pow_succ', mul_inv_rev, mul_assoc]
    have hid : (conjPerm ^ r) ⟨z, hz⟩ = ⟨z, hz⟩ := by
      rw [show r = orderOf conjPerm from rfl, pow_orderOf_eq_one]; rfl
    rw [hpow r] at hid
    have hval : x ^ r * z * (x ^ r)⁻¹ = z := congr_arg Subtype.val hid
    calc
      x ^ r * z = x ^ r * z * (x ^ r)⁻¹ * x ^ r := by group
      _ = z * x ^ r := by rw [hval]
  have hxy_pow : ∀ t : ℕ, ∃ z ∈ N, (x * y) ^ t = x ^ t * z := by
    intro t
    induction t with
    | zero => exact ⟨1, N.one_mem, by simp⟩
    | succ t ih =>
      obtain ⟨z, hz, ht⟩ := ih
      refine ⟨x⁻¹ * z * x * y, N.mul_mem (by simpa [x, map_inv] using hN_norm (σq ^ m)⁻¹ z hz) hyN, ?_⟩
      rw [pow_succ, ht, pow_succ]; group
  obtain ⟨z, hzN, hxyr⟩ := hxy_pow r
  let zsub : N := ⟨z, hzN⟩
  let q : ℕ := orderOf zsub
  have hq_pos : 0 < q := orderOf_pos zsub
  have hzq : z ^ q = 1 := by
    have := pow_orderOf_eq_one zsub
    exact congr_arg Subtype.val this
  let d : ℕ := r * q
  have hd_pos : 0 < d := Nat.mul_pos hr_pos hq_pos
  have hpow_eq : (φ (σq ^ m * s)) ^ d = φ (σq ^ (m * (d : ℤ))) := by
    rw [map_mul]
    change (x * y) ^ (r * q) = φ (σq ^ (m * ((r * q : ℕ) : ℤ)))
    rw [pow_mul, hxyr]
    have hcomm : Commute (x ^ r) z := hcomm_N z hzN
    rw [hcomm.mul_pow q, hzq, mul_one, ← pow_mul]
    change φ (σq ^ m) ^ (r * q) = φ (σq ^ (m * ((r * q : ℕ) : ℤ)))
    rw [← map_pow, ← zpow_natCast, ← zpow_mul]
  have hss_pow : Module.End.IsSemisimple ((φ (σq ^ m * s)) ^ d).toLinearMap := by
    rw [hpow_eq, map_zpow]
    exact isSemisimple_zpow (φ σq) hss (m * (d : ℤ))
  exact isSemisimple_of_pow_isSemisimple (φ (σq ^ m * s)) hd_pos hss_pow
