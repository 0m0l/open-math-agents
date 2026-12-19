import OMAStatements.S_mo_487738

namespace OMA.P487738

open MvPowerSeries OMA.S_mo_487738

abbrev R2 := MvPowerSeries (Fin 2) ℂ

noncomputable def cc : ℂ := 1 + Complex.I
noncomputable def cb : ℂ := 1 - Complex.I

noncomputable def F1 : R2 := C cc * X 0 ^ 3 - X 0 * X 1 ^ 2
noncomputable def F2 : R2 := C cc * X 1 ^ 3 - X 0 ^ 2 * X 1
noncomputable def fX : Fin 2 → R2 := ![F1, F2]

lemma range_fX : Set.range fX = {F1, F2} := by
  rw [fX, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union]

lemma mem_J {P : R2} : P ∈ Ideal.span (Set.range fX) ↔ ∃ a b, a * F1 + b * F2 = P := by
  rw [range_fX, Ideal.mem_span_pair]

abbrev A := LocalAlgebra fX

noncomputable abbrev π : R2 →+* A := Ideal.Quotient.mk _
noncomputable abbrev xA : A := π (X 0)
noncomputable abbrev yA : A := π (X 1)
noncomputable abbrev ι : ℂ →+* A := algebraMap ℂ A

lemma π_C (a : ℂ) : π (C a) = ι a := by
  rw [c_eq_algebraMap]; rfl

lemma cc_ne : cc ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp [cc] at this

lemma cc2_ne : cc ^ 2 - 1 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp [cc, pow_two] at this

lemma cancel {k : ℂ} (hk : k ≠ 0) {v : A} (h : ι k * v = 0) : v = 0 := by
  rw [← Algebra.smul_def] at h
  exact (smul_eq_zero.mp h).resolve_left hk

lemma hF1 : ι cc * xA ^ 3 = xA * yA ^ 2 := by
  have h : π F1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
  simp only [F1, map_sub, map_mul, map_pow, π_C] at h
  linear_combination h

lemma hF2 : ι cc * yA ^ 3 = xA ^ 2 * yA := by
  have h : π F2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, rfl⟩)
  simp only [F2, map_sub, map_mul, map_pow, π_C] at h
  linear_combination h

lemma r1 : xA ^ 3 * yA = 0 := by
  apply cancel cc2_ne
  rw [map_sub, map_pow, map_one]
  linear_combination (ι cc * yA) * hF1 + xA * hF2

lemma r2 : xA * yA ^ 3 = 0 := by
  apply cancel cc_ne
  linear_combination xA * hF2 + r1

lemma r3 : xA ^ 2 * yA ^ 2 = ι cc * xA ^ 4 := by
  linear_combination (-xA) * hF1

lemma r4 : yA ^ 4 = xA ^ 4 := by
  have : yA ^ 4 - xA ^ 4 = 0 := by
    apply cancel cc_ne
    linear_combination yA * hF2 - xA * hF1
  linear_combination this

lemma z50 : xA ^ 5 = 0 := by
  apply cancel cc_ne
  linear_combination xA ^ 2 * hF1 + yA * r1
lemma z41 : xA ^ 4 * yA = 0 := by linear_combination xA * r1
lemma z32 : xA ^ 3 * yA ^ 2 = 0 := by linear_combination yA * r1
lemma z23 : xA ^ 2 * yA ^ 3 = 0 := by linear_combination xA * r2
lemma z14 : xA * yA ^ 4 = 0 := by linear_combination yA * r2
lemma z05 : yA ^ 5 = 0 := by
  apply cancel cc_ne
  linear_combination yA ^ 2 * hF2 + xA * r2

lemma quartic (p q : A) :
    (p * xA + q * yA) ^ 4 = (p ^ 4 + 6 * ι cc * p ^ 2 * q ^ 2 + q ^ 4) * xA ^ 4 := by
  linear_combination (4 * p ^ 3 * q) * r1 + (4 * p * q ^ 3) * r2 + (6 * p ^ 2 * q ^ 2) * r3 +
    q ^ 4 * r4

lemma mono_zero (i j : ℕ) (h : 5 ≤ i + j) : xA ^ i * yA ^ j = 0 := by
  obtain ⟨i', j', hi, hj, hs⟩ : ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i' + j' = 5 :=
    ⟨min i 5, 5 - min i 5, by omega, by omega, by omega⟩
  have hz : xA ^ i' * yA ^ j' = 0 := by
    obtain rfl : j' = 5 - i' := by omega
    have : i' ≤ 5 := by omega
    interval_cases i' <;> simp [z50, z41, z32, z23, z14, z05]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, pow_add]
  linear_combination (xA ^ a * yA ^ b) * hz

end OMA.P487738

namespace OMA.P487738

open MvPowerSeries OMA.S_mo_487738

lemma smul_eq (k : ℂ) (v : A) : k • v = ι k * v := Algebra.smul_def k v

lemma killH (p q a b d : A) :
    (p * xA + q * yA + xA ^ 2 * a + xA * yA * b + yA ^ 2 * d) ^ 4 = (p * xA + q * yA) ^ 4 := by
  linear_combination (d*(yA*d + 2*q)*(yA^2*d^2 + 2*yA*d*q + 2*q^2)) * z05 + (4*(yA^3*b*d^3 + 3*yA^2*b*d^2*q + yA^2*d^3*p + 3*yA*b*d*q^2 + 3*yA*d^2*p*q + b*q^3 + 3*d*p*q^2)) * z14 + (2*(2*yA^3*a*d^3 + 3*yA^3*b^2*d^2 + 6*yA^2*a*d^2*q + 6*yA^2*b^2*d*q + 6*yA^2*b*d^2*p + 6*yA*a*d*q^2 + 3*yA*b^2*q^2 + 12*yA*b*d*p*q + 3*yA*d^2*p^2 + 2*a*q^3 + 6*b*p*q^2 + 6*d*p^2*q)) * z23 + (4*(3*yA^3*a*b*d^2 + yA^3*b^3*d + 6*yA^2*a*b*d*q + 3*yA^2*a*d^2*p + yA^2*b^3*q + 3*yA^2*b^2*d*p + 3*yA*a*b*q^2 + 6*yA*a*d*p*q + 3*yA*b^2*p*q + 3*yA*b*d*p^2 + 3*a*p*q^2 + 3*b*p^2*q + d*p^3)) * z32 + (6*yA^3*a^2*d^2 + 12*yA^3*a*b^2*d + yA^3*b^4 + 12*yA^2*a^2*d*q + 12*yA^2*a*b^2*q + 24*yA^2*a*b*d*p + 4*yA^2*b^3*p + 6*yA*a^2*q^2 + 24*yA*a*b*p*q + 12*yA*a*d*p^2 + 6*yA*b^2*p^2 + 12*a*p^2*q + 4*b*p^3) * z41 + (a*(xA^3*a^3 + 4*xA^2*yA*a^2*b + 4*xA^2*a^2*p + 4*xA*yA^2*a^2*d + 6*xA*yA^2*a*b^2 + 4*xA*yA*a^2*q + 12*xA*yA*a*b*p + 6*xA*a*p^2 + 12*yA^3*a*b*d + 4*yA^3*b^3 + 12*yA^2*a*b*q + 12*yA^2*a*d*p + 12*yA^2*b^2*p + 12*yA*a*p*q + 12*yA*b*p^2 + 4*p^3)) * z50

lemma hadamard (P : R2) : ∃ u v : R2, P = C (constantCoeff P) + X 0 * u + X 1 * v := by
  classical
  let Py : R2 := fun α => if α 0 = 0 then coeff α P else 0
  have hPy : ∀ α, coeff α Py = if α 0 = 0 then coeff α P else 0 := fun α => rfl
  have h1 : (X 0 : R2) ∣ P - Py := by
    rw [X_dvd_iff]; intro m hm
    rw [map_sub, hPy, if_pos hm, sub_self]
  have h2 : (X 1 : R2) ∣ Py - C (constantCoeff P) := by
    rw [X_dvd_iff]; intro m hm
    rw [map_sub, hPy, coeff_C]
    by_cases h0 : m 0 = 0
    · have : m = 0 := by ext k; fin_cases k <;> simp [h0, hm]
      subst this; simp [coeff_zero_eq_constantCoeff_apply]
    · have : m ≠ 0 := by intro h; apply h0; simp [h]
      simp [h0, this]
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  exact ⟨u, v, by linear_combination hu + hv⟩

lemma hadamard2 (P : R2) (h : constantCoeff P = 0) : ∃ α β : ℂ, ∃ u v w : R2,
    P = C α * X 0 + C β * X 1 + X 0 ^ 2 * u + X 0 * X 1 * v + X 1 ^ 2 * w := by
  obtain ⟨u, v, hP⟩ := hadamard P
  obtain ⟨u1, u2, hu⟩ := hadamard u
  obtain ⟨v1, v2, hv⟩ := hadamard v
  refine ⟨constantCoeff u, constantCoeff v, u1, u2 + v1, v2, ?_⟩
  rw [h, map_zero] at hP
  linear_combination hP + X 0 * hu + X 1 * hv

noncomputable def e (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

lemma e_le (a b i j : ℕ) : e a b ≤ e i j ↔ a ≤ i ∧ b ≤ j := by
  rw [Finsupp.le_def, Fin.forall_fin_two]; simp [e]

lemma e_sub (a b i j : ℕ) : e i j - e a b = e (i - a) (j - b) := by
  ext k; fin_cases k <;> simp [e]

lemma e_eq_zero (i j : ℕ) : e i j = 0 ↔ i = 0 ∧ j = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    simp [e] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; simp [e]

lemma XX_eq (a b : ℕ) : (X 0 ^ a * X 1 ^ b : R2) = monomial (e a b) 1 := by
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]; rfl

lemma coeff_XX_mul (a b i j : ℕ) (P : R2) :
    coeff (e i j) (X 0 ^ a * X 1 ^ b * P) =
      if a ≤ i ∧ b ≤ j then coeff (e (i - a) (j - b)) P else 0 := by
  rw [XX_eq, coeff_monomial_mul]
  by_cases h : a ≤ i ∧ b ≤ j
  · rw [if_pos ((e_le a b i j).mpr h), if_pos h, e_sub, one_mul]
  · rw [if_neg (mt (e_le a b i j).mp h), if_neg h]

lemma coeff_e_one (i j : ℕ) : coeff (e i j) (1 : R2) = if i = 0 ∧ j = 0 then 1 else 0 := by
  classical
  rw [coeff_one]
  by_cases h : i = 0 ∧ j = 0
  · rw [if_pos ((e_eq_zero i j).mpr h), if_pos h]
  · rw [if_neg (mt (e_eq_zero i j).mp h), if_neg h]

noncomputable def ψ (P : R2) : ℂ := coeff (e 4 0) P + cc * coeff (e 2 2) P + coeff (e 0 4) P

lemma ψ_add (P Q : R2) : ψ (P + Q) = ψ P + ψ Q := by
  simp only [ψ, map_add]; ring

lemma ψ_F1 (a : R2) : ψ (a * F1) = 0 := by
  have : a * F1 = C cc * (X 0 ^ 3 * X 1 ^ 0 * a) - X 0 ^ 1 * X 1 ^ 2 * a := by
    simp only [F1]; ring
  rw [this]
  simp only [ψ, map_sub, coeff_C_mul, coeff_XX_mul]
  norm_num

lemma ψ_F2 (a : R2) : ψ (a * F2) = 0 := by
  have : a * F2 = C cc * (X 0 ^ 0 * X 1 ^ 3 * a) - X 0 ^ 2 * X 1 ^ 1 * a := by
    simp only [F2]; ring
  rw [this]
  simp only [ψ, map_sub, coeff_C_mul, coeff_XX_mul]
  norm_num

lemma linIndep : LinearIndependent ℂ ![(1 : A), xA ^ 4] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hmem : C s * (X 0 ^ 0 * X 1 ^ 0 * 1) + C t * (X 0 ^ 4 * X 1 ^ 0 * 1)
      ∈ Ideal.span (Set.range fX) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    rw [smul_eq, smul_eq, mul_one] at hst
    simpa [π_C, map_add, map_mul, map_pow] using hst
  obtain ⟨a, b, hab⟩ := mem_J.mp hmem
  have h0 := congrArg constantCoeff hab
  have h1 := congrArg ψ hab
  simp [F1, F2] at h0
  rw [ψ_add, ψ_F1, ψ_F2] at h1
  simp only [ψ, map_add, coeff_C_mul, coeff_XX_mul, coeff_e_one] at h1
  norm_num at h1
  exact ⟨h0.symm, h1.symm⟩

lemma xA4_ne : xA ^ 4 ≠ 0 := by
  intro h
  have := LinearIndependent.pair_iff.mp linIndep 0 1 (by rw [h]; simp)
  simp at this

lemma fin_aux (W : Submodule ℂ A) (hW : ∀ i j : ℕ, i < 5 → j < 5 → xA ^ i * yA ^ j ∈ W) :
    ∀ s i j : ℕ, 5 ≤ i + j + s → ∀ P : R2, xA ^ i * yA ^ j * π P ∈ W := by
  intro s
  induction s with
  | zero =>
    intro i j h P
    rw [mono_zero i j (by omega), zero_mul]
    exact W.zero_mem
  | succ s ih =>
    intro i j h P
    obtain ⟨u, v, hP⟩ := hadamard P
    generalize constantCoeff P = P0 at hP
    subst hP
    have : xA ^ i * yA ^ j * π (C P0 + X 0 * u + X 1 * v) = P0 • (xA ^ i * yA ^ j) +
        xA ^ (i + 1) * yA ^ j * π u + xA ^ i * yA ^ (j + 1) * π v := by
      rw [smul_eq]; simp only [map_add, map_mul, π_C]; ring
    rw [this]
    refine W.add_mem (W.add_mem (W.smul_mem _ ?_) (ih _ _ (by omega) u)) (ih _ _ (by omega) v)
    by_cases hi : i < 5 ∧ j < 5
    · exact hW i j hi.1 hi.2
    · rw [mono_zero i j (by omega)]; exact W.zero_mem

lemma finite_A : Module.Finite ℂ A := by
  classical
  let S : Finset A := (Finset.univ : Finset (Fin 5 × Fin 5)).image
    fun p => xA ^ (p.1 : ℕ) * yA ^ (p.2 : ℕ)
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff]
  rintro z -
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  have := fin_aux (Submodule.span ℂ (S : Set A)) (fun i j hi hj => Submodule.subset_span (by
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩)) 5 0 0 (by norm_num) P
  simpa using this

lemma finrank_A : 2 ≤ Module.finrank ℂ A := by
  have := finite_A
  simpa using linIndep.fintype_card_le_finrank

lemma conv_poly (p : MvPolynomial (Fin 2) ℂ) : IsConvergent (p : R2) := by
  refine ⟨1, one_pos, summable_of_ne_finset_zero (s := p.support) ?_⟩
  intro α hα
  rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hα]; simp

lemma F1_eq : F1 = ((MvPolynomial.C cc * MvPolynomial.X 0 ^ 3 -
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) : R2) := by
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp [F1, map_sub, map_mul, map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

lemma F2_eq : F2 = ((MvPolynomial.C cc * MvPolynomial.X 1 ^ 3 -
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) : R2) := by
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp [F2, map_sub, map_mul, map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

lemma icis : IsSingularZeroDimICIS fX := by
  refine ⟨?_, ?_, finite_A, finrank_A⟩
  · intro i; fin_cases i
    · show IsConvergent F1; rw [F1_eq]; exact conv_poly _
    · show IsConvergent F2; rw [F2_eq]; exact conv_poly _
  · intro i; fin_cases i <;> simp [fX, F1, F2]

end OMA.P487738

namespace OMA.P487738

open MvPowerSeries OMA.S_mo_487738

lemma nontriv : Nontrivial A := nontrivial_of_ne _ _ xA4_ne

lemma decomp (τ : A →+* A) (hinv : ∀ a, τ (τ a) = a) (a : A) (ha : a ^ 5 = 0) :
    ∃ α β : ℂ, ∃ u v w : A,
      τ a = ι α * xA + ι β * yA + xA ^ 2 * u + xA * yA * v + yA ^ 2 * w := by
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (τ a)
  by_cases h0 : constantCoeff P = 0
  · obtain ⟨α, β, u, v, w, hPe⟩ := hadamard2 P h0
    refine ⟨α, β, π u, π v, π w, ?_⟩
    rw [← hP, hPe]
    simp only [map_add, map_mul, map_pow, π_C]
  · exfalso
    have hu : IsUnit P := isUnit_iff_constantCoeff.mpr (Ne.isUnit h0)
    have hu2 : IsUnit (τ (π P)) := (hu.map π).map τ
    have hPa : π P = τ a := hP
    rw [hPa, hinv] at hu2
    have h5 : IsUnit (a ^ 5) := hu2.pow 5
    rw [ha] at h5
    have := nontriv
    exact not_isUnit_zero h5

lemma cancel' {k : ℂ} (h : ι k * xA ^ 4 = 0) : k = 0 := by
  by_contra hk
  exact xA4_ne (cancel hk h)

lemma hcb : starRingEnd ℂ cc = cb := by
  simp [cc, cb, Complex.conj_I, sub_eq_add_neg]

lemma hval : (1 + 3 * cb ^ 2) ^ 3 * (cc - cc ^ 3) ^ 2 - (1 + 3 * cc ^ 2) ^ 3 * (cb - cb ^ 3) ^ 2
    = 4452 * Complex.I := by
  simp only [cc, cb]
  linear_combination (324*Complex.I^7 - 1764*Complex.I^5 + 3684*Complex.I^3 - 4452*Complex.I) * Complex.I_sq

lemma noConjAut (τ : A →+* A) (hinv : ∀ a, τ (τ a) = a)
    (hι : ∀ c, τ (ι c) = ι (starRingEnd ℂ c)) : False := by
  obtain ⟨α, β, u1, v1, w1, hx⟩ := decomp τ hinv xA z50
  obtain ⟨γ, δ, u2, v2, w2, hy⟩ := decomp τ hinv yA z05
  have hQ : ∀ s t : ℂ, (ι s * xA + ι t * yA) ^ 4 =
      ι (s ^ 4 + 6 * cc * s ^ 2 * t ^ 2 + t ^ 4) * xA ^ 4 := by
    intro s t
    rw [quartic]
    simp only [map_add, map_mul, map_pow, map_ofNat]
  have key : ∀ s t : ℂ, τ ((ι s * xA + ι t * yA) ^ 4) =
      ι ((starRingEnd ℂ s * α + starRingEnd ℂ t * γ) ^ 4 +
        6 * cc * (starRingEnd ℂ s * α + starRingEnd ℂ t * γ) ^ 2 *
          (starRingEnd ℂ s * β + starRingEnd ℂ t * δ) ^ 2 +
        (starRingEnd ℂ s * β + starRingEnd ℂ t * δ) ^ 4) * xA ^ 4 := by
    intro s t
    rw [map_pow, map_add, map_mul, map_mul, hι, hι, hx, hy]
    generalize starRingEnd ℂ s = s'
    generalize starRingEnd ℂ t = t'
    have h : ι s' * (ι α * xA + ι β * yA + xA ^ 2 * u1 + xA * yA * v1 + yA ^ 2 * w1) +
        ι t' * (ι γ * xA + ι δ * yA + xA ^ 2 * u2 + xA * yA * v2 + yA ^ 2 * w2) =
        ι (s' * α + t' * γ) * xA + ι (s' * β + t' * δ) * yA +
          xA ^ 2 * (ι s' * u1 + ι t' * u2) + xA * yA * (ι s' * v1 + ι t' * v2) +
          yA ^ 2 * (ι s' * w1 + ι t' * w2) := by
      simp only [map_add, map_mul]; ring
    rw [h, killH, hQ]
  have hS := key 1 0
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero] at hS
  generalize hc0 : α ^ 4 + 6 * cc * α ^ 2 * β ^ 2 + β ^ 4 = c0 at hS
  have hc0ne : c0 ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hS
    apply xA4_ne
    rw [← hinv (xA ^ 4), hS, map_zero]
  have hmain : ∀ s t : ℝ, ((s : ℂ) * α + (t : ℂ) * γ) ^ 4 +
      6 * cc * ((s : ℂ) * α + (t : ℂ) * γ) ^ 2 * ((s : ℂ) * β + (t : ℂ) * δ) ^ 2 +
      ((s : ℂ) * β + (t : ℂ) * δ) ^ 4 =
      ((s : ℂ) ^ 4 + 6 * cb * (s : ℂ) ^ 2 * (t : ℂ) ^ 2 + (t : ℂ) ^ 4) * c0 := by
    intro s t
    have h1 := key s t
    rw [Complex.conj_ofReal, Complex.conj_ofReal] at h1
    rw [hQ, map_mul, hι, hS] at h1
    have h2 : starRingEnd ℂ ((s : ℂ) ^ 4 + 6 * cc * (s : ℂ) ^ 2 * (t : ℂ) ^ 2 + (t : ℂ) ^ 4) =
        (s : ℂ) ^ 4 + 6 * cb * (s : ℂ) ^ 2 * (t : ℂ) ^ 2 + (t : ℂ) ^ 4 := by
      simp only [map_add, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, hcb]
    rw [h2] at h1
    apply sub_eq_zero.mp
    apply cancel'
    rw [map_sub, map_mul]
    linear_combination -h1
  have h10 := hmain 1 0
  have h01 := hmain 0 1
  have h11 := hmain 1 1
  have h1m := hmain 1 (-1)
  have h12 := hmain 1 2
  push_cast at h10 h01 h11 h1m h12
  have hI : (α * δ - β * γ) ^ 4 * (1 + 3 * cc ^ 2) = c0 ^ 2 * (1 + 3 * cb ^ 2) := by
    linear_combination (-(α^2*cc*δ^2 + α^2*γ^2 + 4*α*β*cc*δ*γ - 3*α*cc*δ^2*γ - α*γ^3 + β^2*cc*γ^2 + β^2*δ^2 - 3*β*cc*δ*γ^2 - β*δ^3 - 12*cc*δ^2*γ^2 + c0*cb - 2*δ^4 - 2*γ^4)/2) * h10 + (-(α^2*cc*δ^2 + α^2*γ^2 + 4*α*β*cc*δ*γ + 12*α*cc*δ^2*γ + 4*α*γ^3 + β^2*cc*γ^2 + β^2*δ^2 + 12*β*cc*δ*γ^2 + 4*β*δ^3 + c0*cb - 2*c0)/2) * h01 + ((α^2*cc*δ^2 + α^2*γ^2 + 4*α*β*cc*δ*γ - 12*α*cc*δ^2*γ - 4*α*γ^3 + β^2*cc*γ^2 + β^2*δ^2 - 12*β*cc*δ*γ^2 - 4*β*δ^3 + c0*cb)/4) * h11 + ((3*α^2*cc*δ^2 + 3*α^2*γ^2 + 12*α*β*cc*δ*γ + 12*α*cc*δ^2*γ + 4*α*γ^3 + 3*β^2*cc*γ^2 + 3*β^2*δ^2 + 12*β*cc*δ*γ^2 + 4*β*δ^3 + 3*c0*cb)/12) * h1m + ((3*α*cc*δ^2*γ + α*γ^3 + 3*β*cc*δ*γ^2 + β*δ^3)/6) * h12
  have hJ : (α * δ - β * γ) ^ 6 * (cc - cc ^ 3) = c0 ^ 3 * (cb - cb ^ 3) := by
    linear_combination ((4*α^4*cc^2*δ^4 + 8*α^4*cc*δ^2*γ^2 + 4*α^4*γ^4 + 32*α^3*β*cc^2*δ^3*γ + 32*α^3*β*cc*δ*γ^3 - 18*α^3*cc^2*δ^4*γ - 6*α^3*cc*δ^2*γ^3 + 3*α^3*δ^4*γ - 3*α^3*γ^5 + 72*α^2*β^2*cc^2*δ^2*γ^2 + 8*α^2*β^2*cc*δ^4 + 8*α^2*β^2*cc*γ^4 + 8*α^2*β^2*δ^2*γ^2 - 36*α^2*β*cc^2*δ^3*γ^2 + 3*α^2*β*cc*δ^5 - 33*α^2*β*cc*δ*γ^4 - 6*α^2*β*δ^3*γ^2 - 72*α^2*cc^2*δ^4*γ^2 + 4*α^2*cc*c0*cb*δ^2 + 24*α^2*cc*δ^6 + 24*α^2*cc*δ^2*γ^4 + 4*α^2*c0*cb*γ^2 + 24*α^2*δ^4*γ^2 + 32*α*β^3*cc^2*δ*γ^3 + 32*α*β^3*cc*δ^3*γ - 36*α*β^2*cc^2*δ^2*γ^3 - 33*α*β^2*cc*δ^4*γ + 3*α*β^2*cc*γ^5 - 6*α*β^2*δ^2*γ^3 + 144*α*β*cc^2*δ^3*γ^3 + 16*α*β*cc*c0*cb*δ*γ - 48*α*β*cc*δ^5*γ - 48*α*β*cc*δ*γ^5 - 48*α*β*δ^3*γ^3 - 9*α*cc*c0*δ^2*γ - 3*α*c0*γ^3 + 4*β^4*cc^2*γ^4 + 8*β^4*cc*δ^2*γ^2 + 4*β^4*δ^4 - 18*β^3*cc^2*δ*γ^4 - 6*β^3*cc*δ^3*γ^2 - 3*β^3*δ^5 + 3*β^3*δ*γ^4 - 72*β^2*cc^2*δ^2*γ^4 + 4*β^2*cc*c0*cb*γ^2 + 24*β^2*cc*δ^4*γ^2 + 24*β^2*cc*γ^6 + 4*β^2*c0*cb*δ^2 + 24*β^2*δ^2*γ^4 - 9*β*cc*c0*δ*γ^2 - 3*β*c0*δ^3 - 24*cc*c0*δ^2*γ^2 + 4*c0^2*cb^2 - 4*c0*δ^4 - 4*c0*γ^4)/24) * h10 + ((α^4*cc^2*δ^4 + 2*α^4*cc*δ^2*γ^2 + α^4*γ^4 + 8*α^3*β*cc^2*δ^3*γ + 8*α^3*β*cc*δ*γ^3 + 18*α^3*cc^2*δ^4*γ + 6*α^3*cc*δ^2*γ^3 - 3*α^3*δ^4*γ + 3*α^3*γ^5 + 18*α^2*β^2*cc^2*δ^2*γ^2 + 2*α^2*β^2*cc*δ^4 + 2*α^2*β^2*cc*γ^4 + 2*α^2*β^2*δ^2*γ^2 + 36*α^2*β*cc^2*δ^3*γ^2 - 3*α^2*β*cc*δ^5 + 33*α^2*β*cc*δ*γ^4 + 6*α^2*β*δ^3*γ^2 + α^2*cc*c0*cb*δ^2 + α^2*c0*cb*γ^2 + 8*α*β^3*cc^2*δ*γ^3 + 8*α*β^3*cc*δ^3*γ + 36*α*β^2*cc^2*δ^2*γ^3 + 33*α*β^2*cc*δ^4*γ - 3*α*β^2*cc*γ^5 + 6*α*β^2*δ^2*γ^3 + 4*α*β*cc*c0*cb*δ*γ + 9*α*cc*c0*δ^2*γ + 3*α*c0*γ^3 + β^4*cc^2*γ^4 + 2*β^4*cc*δ^2*γ^2 + β^4*δ^4 + 18*β^3*cc^2*δ*γ^4 + 6*β^3*cc*δ^3*γ^2 + 3*β^3*δ^5 - 3*β^3*δ*γ^4 + β^2*cc*c0*cb*γ^2 + β^2*c0*cb*δ^2 + 9*β*cc*c0*δ*γ^2 + 3*β*c0*δ^3 - 6*cc*c0*δ^2*γ^2 + c0^2*cb^2 + 6*c0^2*cb - c0*δ^4 - c0*γ^4)/6) * h01 + (-(2*α^4*cc^2*δ^4 + 4*α^4*cc*δ^2*γ^2 + 2*α^4*γ^4 + 16*α^3*β*cc^2*δ^3*γ + 16*α^3*β*cc*δ*γ^3 - 36*α^3*cc^2*δ^4*γ - 12*α^3*cc*δ^2*γ^3 + 6*α^3*δ^4*γ - 6*α^3*γ^5 + 36*α^2*β^2*cc^2*δ^2*γ^2 + 4*α^2*β^2*cc*δ^4 + 4*α^2*β^2*cc*γ^4 + 4*α^2*β^2*δ^2*γ^2 - 72*α^2*β*cc^2*δ^3*γ^2 + 6*α^2*β*cc*δ^5 - 66*α^2*β*cc*δ*γ^4 - 12*α^2*β*δ^3*γ^2 + 2*α^2*cc*c0*cb*δ^2 + 2*α^2*c0*cb*γ^2 + 16*α*β^3*cc^2*δ*γ^3 + 16*α*β^3*cc*δ^3*γ - 72*α*β^2*cc^2*δ^2*γ^3 - 66*α*β^2*cc*δ^4*γ + 6*α*β^2*cc*γ^5 - 12*α*β^2*δ^2*γ^3 + 8*α*β*cc*c0*cb*δ*γ - 9*α*cc*c0*δ^2*γ - 3*α*c0*γ^3 + 2*β^4*cc^2*γ^4 + 4*β^4*cc*δ^2*γ^2 + 2*β^4*δ^4 - 36*β^3*cc^2*δ*γ^4 - 12*β^3*cc*δ^3*γ^2 - 6*β^3*δ^5 + 6*β^3*δ*γ^4 + 2*β^2*cc*c0*cb*γ^2 + 2*β^2*c0*cb*δ^2 - 9*β*cc*c0*δ*γ^2 - 3*β*c0*δ^3 - 12*cc*c0*δ^2*γ^2 + 2*c0^2*cb^2 - 2*c0*δ^4 - 2*c0*γ^4)/24) * h11 + (-(2*α^4*cc^2*δ^4 + 4*α^4*cc*δ^2*γ^2 + 2*α^4*γ^4 + 16*α^3*β*cc^2*δ^3*γ + 16*α^3*β*cc*δ*γ^3 + 12*α^3*cc^2*δ^4*γ + 4*α^3*cc*δ^2*γ^3 - 2*α^3*δ^4*γ + 2*α^3*γ^5 + 36*α^2*β^2*cc^2*δ^2*γ^2 + 4*α^2*β^2*cc*δ^4 + 4*α^2*β^2*cc*γ^4 + 4*α^2*β^2*δ^2*γ^2 + 24*α^2*β*cc^2*δ^3*γ^2 - 2*α^2*β*cc*δ^5 + 22*α^2*β*cc*δ*γ^4 + 4*α^2*β*δ^3*γ^2 + 2*α^2*cc*c0*cb*δ^2 + 2*α^2*c0*cb*γ^2 + 16*α*β^3*cc^2*δ*γ^3 + 16*α*β^3*cc*δ^3*γ + 24*α*β^2*cc^2*δ^2*γ^3 + 22*α*β^2*cc*δ^4*γ - 2*α*β^2*cc*γ^5 + 4*α*β^2*δ^2*γ^3 + 8*α*β*cc*c0*cb*δ*γ - 3*α*cc*c0*δ^2*γ - α*c0*γ^3 + 2*β^4*cc^2*γ^4 + 4*β^4*cc*δ^2*γ^2 + 2*β^4*δ^4 + 12*β^3*cc^2*δ*γ^4 + 4*β^3*cc*δ^3*γ^2 + 2*β^3*δ^5 - 2*β^3*δ*γ^4 + 2*β^2*cc*c0*cb*γ^2 + 2*β^2*c0*cb*δ^2 - 3*β*cc*c0*δ*γ^2 - β*c0*δ^3 - 12*cc*c0*δ^2*γ^2 + 2*c0^2*cb^2 - 2*c0*δ^4 - 2*c0*γ^4)/24) * h1m + (-(6*α^3*cc^2*δ^4*γ + 2*α^3*cc*δ^2*γ^3 - α^3*δ^4*γ + α^3*γ^5 + 12*α^2*β*cc^2*δ^3*γ^2 - α^2*β*cc*δ^5 + 11*α^2*β*cc*δ*γ^4 + 2*α^2*β*δ^3*γ^2 + 12*α*β^2*cc^2*δ^2*γ^3 + 11*α*β^2*cc*δ^4*γ - α*β^2*cc*γ^5 + 2*α*β^2*δ^2*γ^3 + 3*α*cc*c0*δ^2*γ + α*c0*γ^3 + 6*β^3*cc^2*δ*γ^4 + 2*β^3*cc*δ^3*γ^2 + β^3*δ^5 - β^3*δ*γ^4 + 3*β*cc*c0*δ*γ^2 + β*c0*δ^3)/24) * h12
  have hfin : c0 ^ 6 * ((1 + 3 * cb ^ 2) ^ 3 * (cc - cc ^ 3) ^ 2 -
      (1 + 3 * cc ^ 2) ^ 3 * (cb - cb ^ 3) ^ 2) = 0 := by
    linear_combination (-((cc - cc ^ 3) ^ 2) * ((c0 ^ 2 * (1 + 3 * cb ^ 2)) ^ 2 +
      (c0 ^ 2 * (1 + 3 * cb ^ 2)) * ((α * δ - β * γ) ^ 4 * (1 + 3 * cc ^ 2)) +
      ((α * δ - β * γ) ^ 4 * (1 + 3 * cc ^ 2)) ^ 2)) * hI +
      ((1 + 3 * cc ^ 2) ^ 3 * (c0 ^ 3 * (cb - cb ^ 3) + (α * δ - β * γ) ^ 6 * (cc - cc ^ 3))) * hJ
  rw [hval] at hfin
  rcases mul_eq_zero.mp hfin with h | h
  · exact hc0ne (pow_eq_zero_iff (by norm_num) |>.mp h)
  · simp at h

end OMA.P487738

namespace OMA.P487738

open MvPowerSeries OMA.S_mo_487738

theorem disproof_core (m : ℕ) (g : Fin m → MvPowerSeries (Fin m) ℝ)
    (φ : A ≃ₐ[ℂ] LocalAlgebra fun i => complexify (g i)) : False := by
  let K : Ideal (MvPowerSeries (Fin m) ℂ) := Ideal.span (Set.range fun i => complexify (g i))
  let σ : MvPowerSeries (Fin m) ℂ →+* MvPowerSeries (Fin m) ℂ :=
    MvPowerSeries.map (starRingEnd ℂ)
  have hσg : ∀ i, σ (complexify (g i)) = complexify (g i) := by
    intro i; ext α; simp [σ, complexify, coeff_map, Complex.conj_ofReal]
  have hle : K ≤ K.comap σ := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    show σ (complexify (g i)) ∈ K
    rw [hσg]; exact Ideal.subset_span ⟨i, rfl⟩
  let σb : (MvPowerSeries (Fin m) ℂ ⧸ K) →+* (MvPowerSeries (Fin m) ℂ ⧸ K) :=
    Ideal.quotientMap K σ hle
  have hσσ : ∀ b, σb (σb b) = b := by
    intro b
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [σb, Ideal.quotientMap_mk]
    congr 1
    ext α; simp [σ]
  have hσι : ∀ c : ℂ, σb (algebraMap ℂ _ c) = algebraMap ℂ _ (starRingEnd ℂ c) := by
    intro c
    rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, ← c_eq_algebraMap]
    simp only [σb, Ideal.quotientMap_mk, σ, map_C]
  let τ : A →+* A :=
    { toFun := fun a => φ.symm (σb (φ a))
      map_one' := by simp
      map_mul' := by simp
      map_zero' := by simp
      map_add' := by simp }
  apply noConjAut τ
  · intro a
    show φ.symm (σb (φ (φ.symm (σb (φ a))))) = a
    rw [AlgEquiv.apply_symm_apply, hσσ, AlgEquiv.symm_apply_apply]
  · intro c
    show φ.symm (σb (φ (algebraMap ℂ A c))) = algebraMap ℂ A (starRingEnd ℂ c)
    rw [AlgEquiv.commutes, hσι, AlgEquiv.commutes]

end OMA.P487738

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487738.main) := by
  intro h
  obtain ⟨m, g, -, -, ⟨φ⟩, -⟩ := h 2 OMA.P487738.fX OMA.P487738.icis
  exact OMA.P487738.disproof_core m g φ
