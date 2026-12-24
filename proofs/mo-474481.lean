import OMAStatements.S_mo_474481

open OMA.S_mo_474481
open NumberField

namespace OMA.P_mo_474481

-- Integer and squarefree arithmetic helpers

lemma squarefree_ne_zero {d : ℤ} (hd : Squarefree d) : d ≠ 0 := by
  intro h
  subst h
  have h2 : IsUnit (2 : ℤ) := hd 2 (by simp)
  rw [Int.isUnit_iff] at h2
  omega

lemma not_rat_sq_of_squarefree {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) (r : ℚ) :
    r ^ 2 ≠ (d : ℚ) := by
  intro hr
  have h1 : (r.num : ℚ) ^ 2 = (d : ℚ) * (r.den : ℚ) ^ 2 := by
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [hq, div_pow] at hr
    exact (div_eq_iff (pow_ne_zero 2 hden)).mp hr
  have h2 : r.num ^ 2 = d * (r.den : ℤ) ^ 2 := by
    exact_mod_cast h1
  have hcop : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr r.reduced
  have hcop2 : IsCoprime (r.num ^ 2) ((r.den : ℤ) ^ 2) := (hcop.pow_left).pow_right
  have hdvd : ((r.den : ℤ) ^ 2) ∣ r.num ^ 2 := ⟨d, by linarith⟩
  have hunit : IsUnit ((r.den : ℤ) ^ 2) :=
    hcop2.symm.isUnit_of_dvd' (dvd_refl _) hdvd
  have hden1 : r.den = 1 := by
    rw [isUnit_pow_iff (by norm_num : 2 ≠ 0), Int.isUnit_iff] at hunit
    omega
  rw [hden1] at h2
  simp only [Nat.cast_one, one_pow, mul_one] at h2
  have hu : IsUnit r.num := hd r.num (by rw [← sq, h2])
  rw [Int.isUnit_iff] at hu
  rcases hu with h | h <;> rw [h] at h2 <;> norm_num at h2 <;> exact hd1 h2.symm

lemma squarefree_of_mul_left {a b : ℤ} (h : Squarefree (a * b)) : Squarefree a := by
  intro x hx
  exact h x (dvd_mul_of_dvd_left hx b)

lemma squarefree_of_mul_right {a b : ℤ} (h : Squarefree (a * b)) : Squarefree b := by
  intro x hx
  exact h x (dvd_mul_of_dvd_right hx a)

lemma isCoprime_of_dvd_left {c a b : ℤ} (h : IsCoprime a b) (hd : c ∣ a) : IsCoprime c b := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, rfl⟩ := hd
  exact ⟨u * k, v, by linear_combination huv⟩

lemma squarefree_mul_of_coprime {a b : ℤ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : IsCoprime a b) : Squarefree (a * b) := by
  intro x hx
  have hda : (Int.gcd x a : ℤ) ^ 2 ∣ a := by
    have h1 : (Int.gcd x a : ℤ) * (Int.gcd x a : ℤ) ∣ x * x :=
      mul_dvd_mul (Int.gcd_dvd_left x a) (Int.gcd_dvd_left x a)
    have h2 : (Int.gcd x a : ℤ) * (Int.gcd x a : ℤ) ∣ a * b := dvd_trans h1 hx
    have hcb : IsCoprime ((Int.gcd x a : ℤ) * (Int.gcd x a : ℤ)) b :=
      (isCoprime_of_dvd_left hcop (Int.gcd_dvd_right x a)).mul_left
        (isCoprime_of_dvd_left hcop (Int.gcd_dvd_right x a))
    simpa [sq] using hcb.dvd_of_dvd_mul_right h2
  have hdb : (Int.gcd x b : ℤ) ^ 2 ∣ b := by
    have h1 : (Int.gcd x b : ℤ) * (Int.gcd x b : ℤ) ∣ x * x :=
      mul_dvd_mul (Int.gcd_dvd_left x b) (Int.gcd_dvd_left x b)
    have h2 : (Int.gcd x b : ℤ) * (Int.gcd x b : ℤ) ∣ a * b := dvd_trans h1 hx
    have hca : IsCoprime ((Int.gcd x b : ℤ) * (Int.gcd x b : ℤ)) a :=
      (isCoprime_of_dvd_left hcop.symm (Int.gcd_dvd_right x b)).mul_left
        (isCoprime_of_dvd_left hcop.symm (Int.gcd_dvd_right x b))
    simpa [sq] using hca.dvd_of_dvd_mul_left h2
  have hua : IsUnit (Int.gcd x a : ℤ) := ha _ (by simpa [sq] using hda)
  have hub : IsUnit (Int.gcd x b : ℤ) := hb _ (by simpa [sq] using hdb)
  have hga : Int.gcd x a = 1 := by
    rw [Int.isUnit_iff] at hua
    omega
  have hgb : Int.gcd x b = 1 := by
    rw [Int.isUnit_iff] at hub
    omega
  have hca : IsCoprime x a := Int.isCoprime_iff_gcd_eq_one.mpr hga
  have hcb : IsCoprime x b := Int.isCoprime_iff_gcd_eq_one.mpr hgb
  have hcab : IsCoprime x (a * b) := hca.mul_right hcb
  exact hcab.isUnit_of_dvd' (dvd_refl x) (dvd_trans (dvd_mul_left x x) hx)

lemma k_properties {m n : ℤ} (hm : Squarefree m) (hn : Squarefree n) (hmn : m ≠ n) :
    let g : ℤ := (Int.gcd m n : ℤ)
    let k : ℤ := (m * n) / (g ^ 2)
    g ≠ 0 ∧ g ^ 2 * k = m * n ∧ Squarefree k ∧ k ≠ 1 := by
  intro g k
  have hm0 : m ≠ 0 := squarefree_ne_zero hm
  have hg_pos : 0 < Int.gcd m n := Int.gcd_pos_of_ne_zero_left n hm0
  have hg0 : g ≠ 0 := by positivity
  obtain ⟨m', hm'⟩ : g ∣ m := Int.gcd_dvd_left m n
  obtain ⟨n', hn'⟩ : g ∣ n := Int.gcd_dvd_right m n
  have hk_eq : k = m' * n' := by
    dsimp only [k]
    have hmul : m * n = g ^ 2 * (m' * n') := by rw [hm', hn']; ring
    rw [hmul, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hg0)]
  have hgk : g ^ 2 * k = m * n := by rw [hk_eq, hm', hn']; ring
  have hcop : IsCoprime m' n' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hgcd : Int.gcd m n = Int.gcd (g * m') (g * n') := by rw [← hm', ← hn']
    have hmul : Int.gcd (g * m') (g * n') = g.natAbs * Int.gcd m' n' := Int.gcd_mul_left g m' n'
    have hgn : g.natAbs = Int.gcd m n := Int.natAbs_natCast (Int.gcd m n)
    rw [hmul, hgn] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
  have hsm' : Squarefree m' := squarefree_of_mul_right (hm' ▸ hm)
  have hsn' : Squarefree n' := squarefree_of_mul_right (hn' ▸ hn)
  have hsk : Squarefree k := hk_eq ▸ squarefree_mul_of_coprime hsm' hsn' hcop
  have hk1 : k ≠ 1 := by
    intro h1
    rw [hk_eq] at h1
    have hum' : IsUnit m' := isUnit_iff_exists_inv.mpr ⟨n', h1⟩
    rw [Int.isUnit_iff] at hum'
    rcases hum' with rfl | rfl
    · have : n' = 1 := by linarith
      subst this; exact hmn (by rw [hm', hn'])
    · have : n' = -1 := by linarith
      subst this; exact hmn (by rw [hm', hn'])
  exact ⟨hg0, hgk, hsk, hk1⟩

lemma gamma_sq {K : Type} [Field K] [CharZero K] {m n : ℤ} {α β : K}
    (hm : Squarefree m) (hn : Squarefree n) (hmn : m ≠ n)
    (hα : α ^ 2 = (m : K)) (hβ : β ^ 2 = (n : K)) :
    let g : ℤ := (Int.gcd m n : ℤ)
    let k : ℤ := (m * n) / (g ^ 2)
    (α * β / (g : K)) ^ 2 = (k : K) := by
  intro g k
  obtain ⟨hg0, hgk, _, _⟩ := k_properties hm hn hmn
  have hgK : (g : K) ≠ 0 := Int.cast_ne_zero.mpr hg0
  rw [div_pow, mul_pow, hα, hβ, div_eq_iff (pow_ne_zero 2 hgK)]
  have hgk' : g ^ 2 * k = m * n := hgk
  have hgkK : (g : K) ^ 2 * (k : K) = (m : K) * (n : K) := by exact_mod_cast hgk'
  linear_combination -hgkK

-- Integrality and mkInt helpers

lemma mkInt_val {K : Type} [Field K] [NumberField K] {x : K} (hx : IsIntegral ℤ x) :
    ((mkInt x : 𝓞 K) : K) = x := by
  simp [mkInt, hx]
  rfl

lemma isIntegral_of_sq_eq_int {K : Type} [Field K] {s : K} {d : ℤ} (hs : s ^ 2 = (d : K)) :
    IsIntegral ℤ s := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C d, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C d (by norm_num)
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hs]
    simp

lemma isIntegral_one_add_div_two {K : Type} [Field K] [CharZero K] {s : K} {d : ℤ}
    (hs : s ^ 2 = (d : K)) (hd : d % 4 = 1) :
    IsIntegral ℤ ((1 + s) / 2) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C ((1 - d) / 4), ?_, ?_⟩
  · have hmon : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).Monic :=
      (Polynomial.monic_X_pow 2).sub_of_left (by simp [Polynomial.degree_X_pow, Polynomial.degree_X])
    exact hmon.add_of_left (by
      calc (Polynomial.C ((1 - d) / 4) : Polynomial ℤ).degree
          ≤ 0 := Polynomial.degree_C_le
        _ < 2 := by norm_num
        _ = (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).degree := by
            rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> simp)
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom]
    have h4 : (4 : ℤ) * ((1 - d) / 4) = 1 - d := by omega
    have h4K : (4 : K) * (((1 - d) / 4 : ℤ) : K) = 1 - (d : K) := by exact_mod_cast h4
    have h2 : (2 : K) ≠ 0 := by norm_num
    field_simp
    linear_combination hs + h4K

lemma isIntegral_one_sub_div_two {K : Type} [Field K] [CharZero K] {s : K} {d : ℤ}
    (hs : s ^ 2 = (d : K)) (hd : d % 4 = 1) :
    IsIntegral ℤ ((1 - s) / 2) := by
  have h := isIntegral_one_add_div_two (s := -s) (by simpa using hs) hd
  simpa [sub_eq_add_neg] using h

lemma mkInt_add_mkInt_sub {K : Type} [Field K] [NumberField K] {s : K} {d : ℤ}
    (hs : s ^ 2 = (d : K)) (hd : d % 4 = 1) :
    mkInt ((1 + s) / 2) + mkInt ((1 - s) / 2) = 1 := by
  apply Subtype.ext
  change ((mkInt ((1 + s) / 2) : 𝓞 K) : K) + ((mkInt ((1 - s) / 2) : 𝓞 K) : K) = 1
  rw [mkInt_val (isIntegral_one_add_div_two hs hd), mkInt_val (isIntegral_one_sub_div_two hs hd)]
  ring

lemma mkInt_mul_mkInt_sub {K : Type} [Field K] [NumberField K] {s : K} {d : ℤ}
    (hs : s ^ 2 = (d : K)) (hd : d % 4 = 1) :
    mkInt ((1 + s) / 2) * mkInt ((1 - s) / 2) = (((1 - d) / 4 : ℤ) : 𝓞 K) := by
  apply Subtype.ext
  change ((mkInt ((1 + s) / 2) : 𝓞 K) : K) * ((mkInt ((1 - s) / 2) : 𝓞 K) : K) =
    (((1 - d) / 4 : ℤ) : K)
  rw [mkInt_val (isIntegral_one_add_div_two hs hd), mkInt_val (isIntegral_one_sub_div_two hs hd)]
  have h4 : (4 : ℤ) * ((1 - d) / 4) = 1 - d := by omega
  have h4K : (4 : K) * (((1 - d) / 4 : ℤ) : K) = 1 - (d : K) := by exact_mod_cast h4
  field_simp
  linear_combination -hs - h4K

lemma mkInt_sq_sub_self {K : Type} [Field K] [NumberField K] {s : K} {d : ℤ}
    (hs : s ^ 2 = (d : K)) (hd : d % 4 = 1) :
    mkInt ((1 + s) / 2) ^ 2 - mkInt ((1 + s) / 2) + (((1 - d) / 4 : ℤ) : 𝓞 K) = 0 := by
  have hsum := mkInt_add_mkInt_sub hs hd
  have hmul := mkInt_mul_mkInt_sub hs hd
  have hsub : mkInt ((1 - s) / 2) = 1 - mkInt ((1 + s) / 2) := by
    linear_combination hsum
  rw [hsub] at hmul
  linear_combination -hmul

-- Trace and non-integrality helpers

lemma not_isIntegral_rat_of_not_int (q : ℚ) (hq : ∀ z : ℤ, (z : ℚ) ≠ q) : ¬ IsIntegral ℤ q := by
  intro hi
  rw [IsIntegrallyClosed.isIntegral_iff] at hi
  obtain ⟨z, hz⟩ := hi
  exact hq z (by simpa using hz)

lemma minpoly_of_sq_eq_int {K : Type} [Field K] [NumberField K] {s : K} {d : ℤ}
    (hs : s ^ 2 = (d : K)) (hnsq : ∀ r : ℚ, r ^ 2 ≠ (d : ℚ)) :
    minpoly ℚ s = Polynomial.X ^ 2 - Polynomial.C (d : ℚ) := by
  set P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (d : ℚ)
  have hPmon : P.Monic := Polynomial.monic_X_pow_sub_C (d : ℚ) (by norm_num)
  have hPdeg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  have hPa : Polynomial.aeval s P = 0 := by
    simp [P, hs]
  have hdvd : minpoly ℚ s ∣ P := minpoly.dvd ℚ s hPa
  have hint : IsIntegral ℚ s := (isIntegral_of_sq_eq_int hs).tower_top
  have hmmon : (minpoly ℚ s).Monic := minpoly.monic hint
  have hmpos : 0 < (minpoly ℚ s).natDegree := minpoly.natDegree_pos hint
  have hmle : (minpoly ℚ s).natDegree ≤ 2 := by
    rw [← hPdeg]
    exact Polynomial.natDegree_le_of_dvd hdvd hPmon.ne_zero
  have hmne1 : (minpoly ℚ s).natDegree ≠ 1 := by
    intro h1
    have hcoeff : (minpoly ℚ s).coeff 1 = 1 := by
      rw [← h1]; exact hmmon.leadingCoeff
    have hmeq : minpoly ℚ s = Polynomial.X + Polynomial.C ((minpoly ℚ s).coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp [hcoeff]
      | n + 2 =>
        have hgt : (minpoly ℚ s).natDegree < n + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X]
    have haev : Polynomial.aeval s (minpoly ℚ s) = 0 := minpoly.aeval ℚ s
    rw [hmeq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    set r : ℚ := -((minpoly ℚ s).coeff 0)
    have hsr : s = (r : K) := by
      have : s + (((minpoly ℚ s).coeff 0 : ℚ) : K) = 0 := by simpa using haev
      have hcast : (r : K) = -(((minpoly ℚ s).coeff 0 : ℚ) : K) := by simp [r]
      rw [hcast]
      linear_combination this
    have hr2 : (r ^ 2 : ℚ) = (d : ℚ) := by
      have hK : ((r ^ 2 : ℚ) : K) = ((d : ℚ) : K) := by
        push_cast
        rw [← hsr, hs]
      exact Rat.cast_injective hK
    exact hnsq r hr2
  have hm2 : (minpoly ℚ s).natDegree = 2 := by omega
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmmon hPmon hdvd (by omega)).symm

lemma trace_eq_zero_of_sq_eq_int {K : Type} [Field K] [NumberField K] {s : K} {d : ℤ}
    (hs : s ^ 2 = (d : K)) (hnsq : ∀ r : ℚ, r ^ 2 ≠ (d : ℚ)) :
    Algebra.trace ℚ K s = 0 := by
  rw [_root_.trace_eq_finrank_mul_minpoly_nextCoeff, minpoly_of_sq_eq_int hs hnsq]
  have hnext : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)).nextCoeff = 0 := by
    rw [Polynomial.nextCoeff, Polynomial.natDegree_X_pow_sub_C]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  rw [hnext, neg_zero, mul_zero]

lemma not_isIntegral_one_sub_div_four {K : Type} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 4) {s : K} {d : ℤ}
    (hs : s ^ 2 = (d : K)) (hd : Squarefree d) (hd1 : d ≠ 1) (hd8 : d % 8 = 1) :
    ¬ IsIntegral ℤ ((1 - s) / 4) := by
  intro hi
  have hi2 : IsIntegral ℤ (((1 - s) / 4) ^ 2) := hi.pow 2
  have htr_int : IsIntegral ℤ (Algebra.trace ℚ K (((1 - s) / 4) ^ 2)) :=
    Algebra.isIntegral_trace hi2
  have hexp : ((1 - s) / 4) ^ 2 = (((1 + d : ℤ) : ℚ) / 16) • (1 : K) - (1 / 8 : ℚ) • s := by
    simp only [Algebra.smul_def, mul_one, map_div₀, map_add, map_intCast, map_ofNat, map_one,
      Int.cast_add, Int.cast_one]
    field_simp
    linear_combination 128 * hs
  have htr_s : Algebra.trace ℚ K s = 0 :=
    trace_eq_zero_of_sq_eq_int hs (not_rat_sq_of_squarefree hd hd1)
  have htr_one : Algebra.trace ℚ K (1 : K) = 4 := by
    have h1 := Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
    simp only [map_one, hdeg, nsmul_eq_mul, mul_one] at h1
    exact_mod_cast h1
  have htr_eq : Algebra.trace ℚ K (((1 - s) / 4) ^ 2) = ((1 + d : ℤ) : ℚ) / 4 := by
    rw [hexp, map_sub, map_smul, map_smul, htr_one, htr_s]
    simp only [smul_eq_mul, mul_zero, sub_zero]
    ring
  rw [htr_eq] at htr_int
  refine not_isIntegral_rat_of_not_int (((1 + d : ℤ) : ℚ) / 4) ?_ htr_int
  intro z hz
  have hz4 : (4 : ℚ) * (z : ℚ) = ((1 + d : ℤ) : ℚ) := by linarith
  have hz4' : 4 * z = 1 + d := by exact_mod_cast hz4
  omega

lemma not_isIntegral_prod_div_eight {K : Type} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 4) {s₁ s₂ : K} {d₁ d₂ : ℤ}
    (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₂ : s₂ ^ 2 = (d₂ : K))
    (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (hd₁1 : d₁ ≠ 1) (hd₂1 : d₂ ≠ 1) (hneq : d₁ ≠ d₂) :
    ¬ IsIntegral ℤ (((1 - s₁) / 2) * ((1 - s₂) / 2) / 2) := by
  intro hi
  have htr_int : IsIntegral ℤ (Algebra.trace ℚ K (((1 - s₁) / 2) * ((1 - s₂) / 2) / 2)) :=
    Algebra.isIntegral_trace hi
  have hexp : ((1 - s₁) / 2) * ((1 - s₂) / 2) / 2 =
      (1 / 8 : ℚ) • (1 : K) - (1 / 8 : ℚ) • s₁ - (1 / 8 : ℚ) • s₂ +
      (1 / 8 : ℚ) • (s₁ * s₂) := by
    simp only [Algebra.smul_def, mul_one, map_div₀, map_one, map_ofNat]
    ring
  have htr₁ : Algebra.trace ℚ K s₁ = 0 :=
    trace_eq_zero_of_sq_eq_int hs₁ (not_rat_sq_of_squarefree hd₁ hd₁1)
  have htr₂ : Algebra.trace ℚ K s₂ = 0 :=
    trace_eq_zero_of_sq_eq_int hs₂ (not_rat_sq_of_squarefree hd₂ hd₂1)
  have htr₁₂ : Algebra.trace ℚ K (s₁ * s₂) = 0 := by
    obtain ⟨hg0, _, hsk, hk1⟩ := k_properties hd₁ hd₂ hneq
    set g : ℤ := (Int.gcd d₁ d₂ : ℤ)
    set k : ℤ := (d₁ * d₂) / (g ^ 2)
    have hγsq : (s₁ * s₂ / (g : K)) ^ 2 = (k : K) := gamma_sq hd₁ hd₂ hneq hs₁ hs₂
    have htrγ : Algebra.trace ℚ K (s₁ * s₂ / (g : K)) = 0 :=
      trace_eq_zero_of_sq_eq_int hγsq (not_rat_sq_of_squarefree hsk hk1)
    have hmul : s₁ * s₂ = (g : ℚ) • (s₁ * s₂ / (g : K)) := by
      rw [Algebra.smul_def]
      have hgK : (g : K) ≠ 0 := Int.cast_ne_zero.mpr hg0
      simp only [map_intCast]
      field_simp
    rw [hmul, map_smul, htrγ, smul_zero]
  have htr_one : Algebra.trace ℚ K (1 : K) = 4 := by
    have h1 := Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
    simp only [map_one, hdeg, nsmul_eq_mul, mul_one] at h1
    exact_mod_cast h1
  have htr_eq : Algebra.trace ℚ K (((1 - s₁) / 2) * ((1 - s₂) / 2) / 2) = 1 / 2 := by
    rw [hexp, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
      htr_one, htr₁, htr₂, htr₁₂]
    simp only [smul_eq_mul, mul_zero, sub_zero, add_zero]
    norm_num
  rw [htr_eq] at htr_int
  refine not_isIntegral_rat_of_not_int (1 / 2 : ℚ) ?_ htr_int
  intro z hz
  have hz2 : (2 : ℚ) * (z : ℚ) = 1 := by linarith
  have hz2' : 2 * z = 1 := by exact_mod_cast hz2
  omega

-- Ideal norm and maximality helpers

lemma absNorm_span_two {K : Type} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 4) :
    Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 16 := by
  have h2 : (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) := by norm_num
  rw [h2, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg]
  norm_num

lemma absNorm_ge_two_of_ne_top {K : Type} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hbot : P ≠ ⊥) (htop : P ≠ ⊤) :
    2 ≤ Ideal.absNorm P := by
  have h0 : Ideal.absNorm P ≠ 0 := by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]
  have h1 : Ideal.absNorm P ≠ 1 := by rwa [ne_eq, Ideal.absNorm_eq_one_iff]
  omega

lemma ne_of_sup_eq_top {R : Type*} [CommRing R] {P Q : Ideal R}
    (hPQ : P ⊔ Q = ⊤) (hP : P ≠ ⊤) : P ≠ Q := by
  intro h
  subst h
  rw [sup_idem] at hPQ
  exact hP hPQ

lemma isMaximal_of_absNorm_eq_two {K : Type} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : Ideal.absNorm P = 2) : P.IsMaximal := by
  classical
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hfin : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by omega)
  haveI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  have hcard : Fintype.card (𝓞 K ⧸ P) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hP
  have hne : (0 : 𝓞 K ⧸ P) ≠ (1 : 𝓞 K ⧸ P) := by
    intro h01
    have hsub : Subsingleton (𝓞 K ⧸ P) := subsingleton_of_zero_eq_one h01
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  refine ⟨⟨0, 1, hne⟩, mul_comm, ?_⟩
  intro a ha
  have hfinset : ({0, 1} : Finset (𝓞 K ⧸ P)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hcard])
  have ha_mem : a ∈ ({0, 1} : Finset (𝓞 K ⧸ P)) := by
    rw [hfinset]; exact Finset.mem_univ a
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
  rcases ha_mem with rfl | rfl
  · exact absurd rfl ha
  · exact ⟨1, mul_one 1⟩

lemma card_ge_four_and_isMaximal_of_quad {K : Type} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (h2 : (2 : 𝓞 K) ∈ P) (hP : P ≠ ⊤) {w : 𝓞 K}
    (hw : w ^ 2 - w + 1 ∈ P) :
    4 ≤ Ideal.absNorm P ∧ (Ideal.absNorm P = 4 → P.IsMaximal) := by
  classical
  have hbot : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at h2
    exact (by norm_num : (2 : 𝓞 K) ≠ 0) h2
  have hfin : Finite (𝓞 K ⧸ P) :=
    (Ideal.absNorm_ne_zero_iff P).mp ((Ideal.absNorm_eq_zero_iff.not).mpr hbot)
  haveI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite (𝓞 K ⧸ P)
  haveI : Nontrivial (𝓞 K ⧸ P) := by
    refine ⟨⟨0, 1, fun h => hP ((Ideal.eq_top_iff_one P).mpr ?_)⟩⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h.symm)
  set q := Ideal.Quotient.mk P
  set x : 𝓞 K ⧸ P := q w
  have h2q : (2 : 𝓞 K ⧸ P) = 0 := by
    change q 2 = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have hadd_self : ∀ a : 𝓞 K ⧸ P, a + a = 0 := by
    intro a
    calc a + a = (2 : 𝓞 K ⧸ P) * a := by ring
      _ = 0 := by rw [h2q, zero_mul]
  have hxrel : x ^ 2 + x + 1 = 0 := by
    have h0 : q (w ^ 2 - w + 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hw
    simp only [map_add, map_sub, map_pow, map_one] at h0
    have h2x : x + x = 0 := hadd_self x
    linear_combination h0 + h2x
  have h01 : (0 : 𝓞 K ⧸ P) ≠ 1 := zero_ne_one
  have hx0 : x ≠ 0 := by
    intro h; rw [h] at hxrel; simp at hxrel
  have hx1 : x ≠ 1 := by
    intro h
    rw [h] at hxrel
    have : (1 : 𝓞 K ⧸ P) = 0 := by linear_combination hxrel - hadd_self 1
    exact h01 this.symm
  have hx1_0 : x + 1 ≠ 0 := by
    intro h
    exact hx1 (by linear_combination h - hadd_self 1)
  have hx1_1 : x + 1 ≠ 1 := by
    intro h
    exact hx0 (by linear_combination h)
  have hx1_x : x + 1 ≠ x := by
    intro h
    exact h01 (by linear_combination -h)
  let S : Finset (𝓞 K ⧸ P) := {0, 1, x, x + 1}
  have hScard : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hx1_x.symm]
    · simp [hx1.symm, hx1_1.symm]
    · simp [h01, hx0.symm, hx1_0.symm]
  have hcard_ge : 4 ≤ Fintype.card (𝓞 K ⧸ P) := by
    rw [← hScard]
    exact Finset.card_le_univ S
  have hnorm_eq : Ideal.absNorm P = Fintype.card (𝓞 K ⧸ P) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  refine ⟨by omega, fun h4 => ?_⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hSuniv : S = Finset.univ := by
    apply Finset.eq_univ_of_card
    omega
  refine ⟨⟨0, 1, h01⟩, mul_comm, ?_⟩
  intro a ha
  have haS : a ∈ S := by rw [hSuniv]; exact Finset.mem_univ a
  dsimp only [S] at haS
  simp only [Finset.mem_insert, Finset.mem_singleton] at haS
  rcases haS with rfl | rfl | rfl | rfl
  · exact absurd rfl ha
  · exact ⟨1, mul_one 1⟩
  · refine ⟨x + 1, ?_⟩
    linear_combination hxrel - hadd_self 1
  · refine ⟨x, ?_⟩
    linear_combination hxrel - hadd_self 1

-- Ideal multiplication helpers

lemma span_two_mul_split {K : Type} [Field K] [NumberField K] {s : K} {d : ℤ}
    (hs : s ^ 2 = (d : K)) (hd8 : d % 8 = 1) :
    Ideal.span {(2 : 𝓞 K), mkInt ((1 + s) / 2)} *
      Ideal.span {(2 : 𝓞 K), mkInt ((1 - s) / 2)} =
    Ideal.span {(2 : 𝓞 K)} := by
  have hd4 : d % 4 = 1 := by omega
  set w₁ := mkInt ((1 + s) / 2)
  set w₂ := mkInt ((1 - s) / 2)
  have hsum : w₁ + w₂ = 1 := mkInt_add_mkInt_sub hs hd4
  have hmul : w₁ * w₂ = (((1 - d) / 4 : ℤ) : 𝓞 K) := mkInt_mul_mkInt_sub hs hd4
  have heven : (2 : ℤ) ∣ (1 - d) / 4 := ⟨(1 - d) / 8, by omega⟩
  have hmul2 : w₁ * w₂ ∈ Ideal.span {(2 : 𝓞 K)} := by
    rw [hmul]
    obtain ⟨t, ht⟩ := heven
    rw [ht, Int.cast_mul, Int.cast_ofNat]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
  apply le_antisymm
  · rw [Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton 2))
    · exact hmul2
  · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    have h21 : w₁ * (2 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), w₁} * Ideal.span {(2 : 𝓞 K), w₂} :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have h22 : (2 : 𝓞 K) * w₂ ∈ Ideal.span {(2 : 𝓞 K), w₁} * Ideal.span {(2 : 𝓞 K), w₂} :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hadd : w₁ * (2 : 𝓞 K) + (2 : 𝓞 K) * w₂ = 2 := by
      calc w₁ * (2 : 𝓞 K) + (2 : 𝓞 K) * w₂ = 2 * (w₁ + w₂) := by ring
        _ = 2 * 1 := by rw [hsum]
        _ = 2 := mul_one 2
    have hmem := Ideal.add_mem _ h21 h22
    rwa [hadd] at hmem

lemma span_three_mul_split {K : Type} [Field K] [NumberField K] {s : K} {d : ℤ}
    (hs : s ^ 2 = (d : K)) (hd8 : d % 8 = 1) (z : 𝓞 K) :
    Ideal.span {(2 : 𝓞 K), z, mkInt ((1 + s) / 2)} *
      Ideal.span {(2 : 𝓞 K), z, mkInt ((1 - s) / 2)} =
    Ideal.span {(2 : 𝓞 K), z} := by
  have hd4 : d % 4 = 1 := by omega
  set w₁ := mkInt ((1 + s) / 2)
  set w₂ := mkInt ((1 - s) / 2)
  have hsum : w₁ + w₂ = 1 := mkInt_add_mkInt_sub hs hd4
  have hmul : w₁ * w₂ = (((1 - d) / 4 : ℤ) : 𝓞 K) := mkInt_mul_mkInt_sub hs hd4
  have heven : (2 : ℤ) ∣ (1 - d) / 4 := ⟨(1 - d) / 8, by omega⟩
  have hmul2 : w₁ * w₂ ∈ Ideal.span {(2 : 𝓞 K), z} := by
    rw [hmul]
    obtain ⟨t, ht⟩ := heven
    rw [ht, Int.cast_mul, Int.cast_ofNat]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  apply le_antisymm
  · rw [Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact hmul2
  · refine Ideal.span_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · rw [hx]
      have h1 : (2 : 𝓞 K) * w₂ ∈ Ideal.span {(2 : 𝓞 K), z, w₁} * Ideal.span {(2 : 𝓞 K), z, w₂} :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have h2 : w₁ * (2 : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K), z, w₁} * Ideal.span {(2 : 𝓞 K), z, w₂} :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have hadd : w₁ * (2 : 𝓞 K) + (2 : 𝓞 K) * w₂ = 2 := by
        calc w₁ * (2 : 𝓞 K) + (2 : 𝓞 K) * w₂ = 2 * (w₁ + w₂) := by ring
          _ = 2 := by rw [hsum, mul_one]
      have hmem := Ideal.add_mem _ h2 h1
      rwa [hadd] at hmem
    · rw [hx]
      have h1 : z * w₂ ∈ Ideal.span {(2 : 𝓞 K), z, w₁} * Ideal.span {(2 : 𝓞 K), z, w₂} :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have h2 : w₁ * z ∈ Ideal.span {(2 : 𝓞 K), z, w₁} * Ideal.span {(2 : 𝓞 K), z, w₂} :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have hadd : w₁ * z + z * w₂ = z := by
        calc w₁ * z + z * w₂ = z * (w₁ + w₂) := by ring
          _ = z := by rw [hsum, mul_one]
      have hmem := Ideal.add_mem _ h2 h1
      rwa [hadd] at hmem

lemma span_two_pi_sq {K : Type} [Field K] [NumberField K] {s : K} {d : ℤ}
    (hs : s ^ 2 = (d : K)) (hd : Squarefree d) (hd4 : d % 4 ≠ 1) :
    let π : K := if (2 : ℤ) ∣ d then s else 1 + s
    (Ideal.span {(2 : 𝓞 K), mkInt π}) ^ 2 = Ideal.span {(2 : 𝓞 K)} := by
  intro π
  by_cases h2d : (2 : ℤ) ∣ d
  · have hπ : π = s := if_pos h2d
    rw [hπ]
    set p := mkInt s
    have hp_sq : p ^ 2 = (d : 𝓞 K) := by
      apply Subtype.ext
      change ((mkInt s : 𝓞 K) : K) ^ 2 = (d : K)
      rw [mkInt_val (isIntegral_of_sq_eq_int hs), hs]
    obtain ⟨a, ha⟩ := h2d
    have ha_odd : a % 2 ≠ 0 := by
      intro h0
      obtain ⟨b, hb⟩ : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero h0
      have h4 : (2 : ℤ) * 2 ∣ d := ⟨b, by rw [ha, hb]; ring⟩
      have hu : IsUnit (2 : ℤ) := hd 2 h4
      rw [Int.isUnit_iff] at hu
      omega
    apply le_antisymm
    · rw [sq, Ideal.span_mul_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton 2))
      · dsimp only; rw [← sq, hp_sq, ha, Int.cast_mul, Int.cast_ofNat]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
    · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      have h4mem : (4 : 𝓞 K) ∈ (Ideal.span {(2 : 𝓞 K), p}) ^ 2 := by
        rw [sq]
        have : (4 : 𝓞 K) = 2 * 2 := by norm_num
        rw [this]
        exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have hdmem : (d : 𝓞 K) ∈ (Ideal.span {(2 : 𝓞 K), p}) ^ 2 := by
        rw [sq, ← hp_sq, sq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have hbez : ∃ u v : ℤ, u * 4 + v * d = 2 := by
        refine ⟨-((a - 1) / 2), 1, ?_⟩
        omega
      obtain ⟨u, v, huv⟩ := hbez
      have huvO : (u : 𝓞 K) * 4 + (v : 𝓞 K) * (d : 𝓞 K) = 2 := by exact_mod_cast huv
      have hmem : (u : 𝓞 K) * 4 + (v : 𝓞 K) * (d : 𝓞 K) ∈ (Ideal.span {(2 : 𝓞 K), p}) ^ 2 :=
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ h4mem) (Ideal.mul_mem_left _ _ hdmem)
      rwa [huvO] at hmem
  · have hπ : π = 1 + s := if_neg h2d
    rw [hπ]
    set p := mkInt (1 + s)
    have hint : IsIntegral ℤ (1 + s) := isIntegral_one.add (isIntegral_of_sq_eq_int hs)
    have hp_sq : p ^ 2 = ((d - 1 : ℤ) : 𝓞 K) + 2 * p := by
      apply Subtype.ext
      change ((mkInt (1 + s) : 𝓞 K) : K) ^ 2 = ((d - 1 : ℤ) : K) + 2 * ((mkInt (1 + s) : 𝓞 K) : K)
      rw [mkInt_val hint]
      push_cast
      linear_combination hs
    have hd3 : d % 4 = 3 := by
      have : d % 2 ≠ 0 := fun h0 => h2d (Int.dvd_of_emod_eq_zero h0)
      omega
    apply le_antisymm
    · rw [sq, Ideal.span_mul_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton 2))
      · dsimp only; rw [← sq, hp_sq]
        have hdm1 : (2 : ℤ) ∣ d - 1 := ⟨(d - 1) / 2, by omega⟩
        obtain ⟨t, ht⟩ := hdm1
        refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2)))
        rw [ht, Int.cast_mul, Int.cast_ofNat]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
    · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      have h4mem : (4 : 𝓞 K) ∈ (Ideal.span {(2 : 𝓞 K), p}) ^ 2 := by
        rw [sq]
        have : (4 : 𝓞 K) = 2 * 2 := by norm_num
        rw [this]
        exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have h2pmem : (2 : 𝓞 K) * p ∈ (Ideal.span {(2 : 𝓞 K), p}) ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have hp2mem : p ^ 2 ∈ (Ideal.span {(2 : 𝓞 K), p}) ^ 2 := by
        rw [sq, sq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have hdm1mem : ((d - 1 : ℤ) : 𝓞 K) ∈ (Ideal.span {(2 : 𝓞 K), p}) ^ 2 := by
        have : ((d - 1 : ℤ) : 𝓞 K) = p ^ 2 - 2 * p := by linear_combination -hp_sq
        rw [this]
        exact Ideal.sub_mem _ hp2mem h2pmem
      have hbez : ∃ u v : ℤ, u * 4 + v * (d - 1) = 2 := by
        refine ⟨-((d - 3) / 4), 1, ?_⟩
        omega
      obtain ⟨u, v, huv⟩ := hbez
      have huvO : (u : 𝓞 K) * 4 + (v : 𝓞 K) * ((d - 1 : ℤ) : 𝓞 K) = 2 := by exact_mod_cast huv
      have hmem : (u : 𝓞 K) * 4 + (v : 𝓞 K) * ((d - 1 : ℤ) : 𝓞 K) ∈ (Ideal.span {(2 : 𝓞 K), p}) ^ 2 :=
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ h4mem) (Ideal.mul_mem_left _ _ hdm1mem)
      rwa [huvO] at hmem

-- The 5 main case lemmas

lemma prove_SplitFour {K : Type} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 4) {s₁ s₂ : K} {d₁ d₂ : ℤ}
    (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₂ : s₂ ^ 2 = (d₂ : K))
    (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (hd₁1 : d₁ ≠ 1) (hd₂1 : d₂ ≠ 1) (hneq : d₁ ≠ d₂)
    (hd₁8 : d₁ % 8 = 1) (hd₂8 : d₂ % 8 = 1) :
    SplitFour s₁ s₂ := by
  dsimp only [SplitFour]
  set P₁ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt ((1 + s₂) / 2)}
  set P₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt ((1 - s₂) / 2)}
  set P₃ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2), mkInt ((1 + s₂) / 2)}
  set P₄ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2), mkInt ((1 - s₂) / 2)}
  have h12 : P₁ * P₂ = Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2)} :=
    span_three_mul_split hs₂ hd₂8 (mkInt ((1 + s₁) / 2))
  have h34 : P₃ * P₄ = Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2)} :=
    span_three_mul_split hs₂ hd₂8 (mkInt ((1 - s₁) / 2))
  have hprod : Ideal.span {(2 : 𝓞 K)} = P₁ * P₂ * P₃ * P₄ := by
    rw [mul_assoc (P₁ * P₂), h12, h34, span_two_mul_split hs₁ hd₁8]
  have hne_top_aux : ∀ (t₁ t₂ : K), t₁ ^ 2 = (d₁ : K) → t₂ ^ 2 = (d₂ : K) →
      Ideal.span {(2 : 𝓞 K), mkInt ((1 + t₁) / 2), mkInt ((1 + t₂) / 2)} ≠ ⊤ := by
    intro t₁ t₂ ht₁ ht₂ htop
    set Q₁ := Ideal.span {(2 : 𝓞 K), mkInt ((1 + t₁) / 2), mkInt ((1 + t₂) / 2)}
    set Q₂ := Ideal.span {(2 : 𝓞 K), mkInt ((1 + t₁) / 2), mkInt ((1 - t₂) / 2)}
    set Q₃ := Ideal.span {(2 : 𝓞 K), mkInt ((1 - t₁) / 2), mkInt ((1 + t₂) / 2)}
    set Q₄ := Ideal.span {(2 : 𝓞 K), mkInt ((1 - t₁) / 2), mkInt ((1 - t₂) / 2)}
    have hqprod : Q₁ * Q₂ * (Q₃ * Q₄) = Ideal.span {(2 : 𝓞 K)} := by
      rw [span_three_mul_split ht₂ hd₂8, span_three_mul_split ht₂ hd₂8,
        span_two_mul_split ht₁ hd₁8]
    rw [htop, ← Ideal.one_eq_top, one_mul] at hqprod
    have hmem : mkInt ((1 - t₂) / 2) * mkInt ((1 - t₁) / 2) ∈ Ideal.span {(2 : 𝓞 K)} := by
      rw [← hqprod]
      have hq34 : Q₃ * Q₄ = Ideal.span {(2 : 𝓞 K), mkInt ((1 - t₁) / 2)} :=
        span_three_mul_split ht₂ hd₂8 _
      rw [hq34]
      dsimp only [Q₂]
      exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hval : ((c : 𝓞 K) : K) = ((1 - t₁) / 2) * ((1 - t₂) / 2) / 2 := by
      have hcK : ((mkInt ((1 - t₂) / 2) : 𝓞 K) : K) * ((mkInt ((1 - t₁) / 2) : 𝓞 K) : K) =
          2 * ((c : 𝓞 K) : K) := by
        have h := congr_arg (algebraMap (𝓞 K) K) hc
        simpa [map_mul, map_ofNat] using h
      rw [mkInt_val (isIntegral_one_sub_div_two ht₂ (by omega)),
        mkInt_val (isIntegral_one_sub_div_two ht₁ (by omega))] at hcK
      calc ((c : 𝓞 K) : K) = (2 * ((c : 𝓞 K) : K)) / 2 := by ring
        _ = ((1 - t₂) / 2 * ((1 - t₁) / 2)) / 2 := by rw [← hcK]
        _ = ((1 - t₁) / 2) * ((1 - t₂) / 2) / 2 := by ring
    have hint : IsIntegral ℤ (((1 - t₁) / 2) * ((1 - t₂) / 2) / 2) := by
      rw [← hval]
      exact c.2
    exact not_isIntegral_prod_div_eight hdeg ht₁ ht₂ hd₁ hd₂ hd₁1 hd₂1 hneq hint
  have hP₁top : P₁ ≠ ⊤ := hne_top_aux s₁ s₂ hs₁ hs₂
  have hP₂top : P₂ ≠ ⊤ := by
    have := hne_top_aux s₁ (-s₂) hs₁ (by simpa using hs₂)
    simpa [P₂, sub_eq_add_neg] using this
  have hP₃top : P₃ ≠ ⊤ := by
    have := hne_top_aux (-s₁) s₂ (by simpa using hs₁) hs₂
    simpa [P₃, sub_eq_add_neg] using this
  have hP₄top : P₄ ≠ ⊤ := by
    have := hne_top_aux (-s₁) (-s₂) (by simpa using hs₁) (by simpa using hs₂)
    simpa [P₄, sub_eq_add_neg] using this
  have h2bot : Ideal.span {(2 : 𝓞 K)} ≠ ⊥ := by
    intro h
    have : (2 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := h ▸ Ideal.subset_span (Set.mem_singleton 2)
    rw [Ideal.mem_bot] at this
    exact (by norm_num : (2 : 𝓞 K) ≠ 0) this
  have hP₁bot : P₁ ≠ ⊥ := fun h => h2bot (by rw [hprod, h]; simp)
  have hP₂bot : P₂ ≠ ⊥ := fun h => h2bot (by rw [hprod, h]; simp)
  have hP₃bot : P₃ ≠ ⊥ := fun h => h2bot (by rw [hprod, h]; simp)
  have hP₄bot : P₄ ≠ ⊥ := fun h => h2bot (by rw [hprod, h]; simp)
  have hn1 : 2 ≤ Ideal.absNorm P₁ := absNorm_ge_two_of_ne_top hP₁bot hP₁top
  have hn2 : 2 ≤ Ideal.absNorm P₂ := absNorm_ge_two_of_ne_top hP₂bot hP₂top
  have hn3 : 2 ≤ Ideal.absNorm P₃ := absNorm_ge_two_of_ne_top hP₃bot hP₃top
  have hn4 : 2 ≤ Ideal.absNorm P₄ := absNorm_ge_two_of_ne_top hP₄bot hP₄top
  have hnorm_prod : Ideal.absNorm P₁ * Ideal.absNorm P₂ * Ideal.absNorm P₃ * Ideal.absNorm P₄ = 16 := by
    have := congr_arg Ideal.absNorm hprod
    rw [absNorm_span_two hdeg, map_mul, map_mul, map_mul] at this
    exact this.symm
  have hnorm_prod2 : (Ideal.absNorm P₁ * Ideal.absNorm P₂) * (Ideal.absNorm P₃ * Ideal.absNorm P₄) = 16 := by
    linarith [show Ideal.absNorm P₁ * Ideal.absNorm P₂ * Ideal.absNorm P₃ * Ideal.absNorm P₄ =
      (Ideal.absNorm P₁ * Ideal.absNorm P₂) * (Ideal.absNorm P₃ * Ideal.absNorm P₄) by ring]
  have hn12 : 4 ≤ Ideal.absNorm P₁ * Ideal.absNorm P₂ := by nlinarith
  have hn34 : 4 ≤ Ideal.absNorm P₃ * Ideal.absNorm P₄ := by nlinarith
  have h12_eq : Ideal.absNorm P₁ * Ideal.absNorm P₂ = 4 := by nlinarith
  have h34_eq : Ideal.absNorm P₃ * Ideal.absNorm P₄ = 4 := by nlinarith
  have hN1 : Ideal.absNorm P₁ = 2 := by nlinarith
  have hN2 : Ideal.absNorm P₂ = 2 := by nlinarith
  have hN3 : Ideal.absNorm P₃ = 2 := by nlinarith
  have hN4 : Ideal.absNorm P₄ = 2 := by nlinarith
  have hsum1 : mkInt ((1 + s₁) / 2) + mkInt ((1 - s₁) / 2) = 1 :=
    mkInt_add_mkInt_sub hs₁ (by omega)
  have hsum2 : mkInt ((1 + s₂) / 2) + mkInt ((1 - s₂) / 2) = 1 :=
    mkInt_add_mkInt_sub hs₂ (by omega)
  have hsup12 : P₁ ⊔ P₂ = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum2]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
      (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  have hsup13 : P₁ ⊔ P₃ = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
      (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  have hsup14 : P₁ ⊔ P₄ = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
      (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  have hsup23 : P₂ ⊔ P₃ = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
      (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  have hsup24 : P₂ ⊔ P₄ = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
      (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  have hsup34 : P₃ ⊔ P₄ = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum2]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
      (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  exact ⟨isMaximal_of_absNorm_eq_two hN1, isMaximal_of_absNorm_eq_two hN2,
    isMaximal_of_absNorm_eq_two hN3, isMaximal_of_absNorm_eq_two hN4,
    ne_of_sup_eq_top hsup12 hP₁top, ne_of_sup_eq_top hsup13 hP₁top,
    ne_of_sup_eq_top hsup14 hP₁top, ne_of_sup_eq_top hsup23 hP₂top,
    ne_of_sup_eq_top hsup24 hP₂top, ne_of_sup_eq_top hsup34 hP₃top,
    hN1, hN2, hN3, hN4, hprod⟩

lemma prove_SplitTwo {K : Type} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 4) {s₁ s₂ : K} {d₁ d₂ : ℤ}
    (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₂ : s₂ ^ 2 = (d₂ : K))
    (hd₁ : Squarefree d₁) (hd₁1 : d₁ ≠ 1) (hd₁8 : d₁ % 8 = 1) (hd₂8 : d₂ % 8 = 5) :
    SplitTwo s₁ := by
  dsimp only [SplitTwo]
  set P₁ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2)}
  set P₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2)}
  have hprod : Ideal.span {(2 : 𝓞 K)} = P₁ * P₂ := (span_two_mul_split hs₁ hd₁8).symm
  have hne_top_aux : ∀ (t₁ : K), t₁ ^ 2 = (d₁ : K) →
      Ideal.span {(2 : 𝓞 K), mkInt ((1 + t₁) / 2)} ≠ ⊤ := by
    intro t₁ ht₁ htop
    have hmul : Ideal.span {(2 : 𝓞 K), mkInt ((1 + t₁) / 2)} *
        Ideal.span {(2 : 𝓞 K), mkInt ((1 - t₁) / 2)} = Ideal.span {(2 : 𝓞 K)} :=
      span_two_mul_split ht₁ hd₁8
    rw [htop, ← Ideal.one_eq_top, one_mul] at hmul
    have hmem : mkInt ((1 - t₁) / 2) ∈ Ideal.span {(2 : 𝓞 K)} := by
      rw [← hmul]
      exact Ideal.subset_span (by simp)
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hval : ((c : 𝓞 K) : K) = (1 - t₁) / 4 := by
      have hcK : ((mkInt ((1 - t₁) / 2) : 𝓞 K) : K) = 2 * ((c : 𝓞 K) : K) := by
        have h := congr_arg (algebraMap (𝓞 K) K) hc
        simpa [map_mul, map_ofNat] using h
      rw [mkInt_val (isIntegral_one_sub_div_two ht₁ (by omega))] at hcK
      have h4 : (1 - t₁) / 4 = ((1 - t₁) / 2) / 2 := by ring
      rw [h4, hcK]
      ring
    have hint : IsIntegral ℤ ((1 - t₁) / 4) := by rw [← hval]; exact c.2
    exact not_isIntegral_one_sub_div_four hdeg ht₁ hd₁ hd₁1 hd₁8 hint
  have hP₁top : P₁ ≠ ⊤ := hne_top_aux s₁ hs₁
  have hP₂top : P₂ ≠ ⊤ := by
    have := hne_top_aux (-s₁) (by simpa using hs₁)
    simpa [P₂, sub_eq_add_neg] using this
  have hquad_mem : ∀ P : Ideal (𝓞 K), (2 : 𝓞 K) ∈ P →
      mkInt ((1 + s₂) / 2) ^ 2 - mkInt ((1 + s₂) / 2) + 1 ∈ P := by
    intro P h2P
    have hrel := mkInt_sq_sub_self hs₂ (by omega)
    have hodd : (1 - d₂) / 4 = 2 * ((1 - d₂) / 8) + 1 := by omega
    have hcast : (((1 - d₂) / 4 : ℤ) : 𝓞 K) = 2 * (((1 - d₂) / 8 : ℤ) : 𝓞 K) + 1 := by
      exact_mod_cast hodd
    have heq : mkInt ((1 + s₂) / 2) ^ 2 - mkInt ((1 + s₂) / 2) + 1 =
        2 * (-(((1 - d₂) / 8 : ℤ) : 𝓞 K)) := by
      rw [hcast] at hrel
      linear_combination hrel
    rw [heq]
    exact Ideal.mul_mem_right _ _ h2P
  have hq1 := card_ge_four_and_isMaximal_of_quad (Ideal.subset_span (by simp) : (2 : 𝓞 K) ∈ P₁)
    hP₁top (hquad_mem P₁ (Ideal.subset_span (by simp)))
  have hq2 := card_ge_four_and_isMaximal_of_quad (Ideal.subset_span (by simp) : (2 : 𝓞 K) ∈ P₂)
    hP₂top (hquad_mem P₂ (Ideal.subset_span (by simp)))
  have hnorm_prod : Ideal.absNorm P₁ * Ideal.absNorm P₂ = 16 := by
    have := congr_arg Ideal.absNorm hprod
    rw [absNorm_span_two hdeg, map_mul] at this
    exact this.symm
  have hN1 : Ideal.absNorm P₁ = 4 := by nlinarith [hq1.1, hq2.1]
  have hN2 : Ideal.absNorm P₂ = 4 := by nlinarith [hq1.1, hq2.1]
  have hsup : P₁ ⊔ P₂ = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← mkInt_add_mkInt_sub hs₁ (by omega)]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
      (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  exact ⟨hq1.2 hN1, hq2.2 hN2, ne_of_sup_eq_top hsup hP₁top, hN1, hN2, hprod⟩

lemma prove_RamifyTwoSplit {K : Type} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 4) {s₁ s₂ : K} {d₁ d₂ : ℤ}
    (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₂ : s₂ ^ 2 = (d₂ : K))
    (hd₁ : Squarefree d₁) (hd₂ : Squarefree d₂)
    (hd₁1 : d₁ ≠ 1) (hd₁8 : d₁ % 8 = 1) (hd₂4 : d₂ % 4 ≠ 1) :
    RamifyTwoSplit s₁ d₂ s₂ := by
  dsimp only [RamifyTwoSplit]
  set π : K := if (2 : ℤ) ∣ d₂ then s₂ else 1 + s₂
  set P₁ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 + s₁) / 2), mkInt π}
  set P₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt ((1 - s₁) / 2), mkInt π}
  have hP₁eq : P₁ = Ideal.span {(2 : 𝓞 K), mkInt π, mkInt ((1 + s₁) / 2)} := by
    dsimp only [P₁]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hP₂eq : P₂ = Ideal.span {(2 : 𝓞 K), mkInt π, mkInt ((1 - s₁) / 2)} := by
    dsimp only [P₂]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h12 : P₁ * P₂ = Ideal.span {(2 : 𝓞 K), mkInt π} := by
    rw [hP₁eq, hP₂eq]
    exact span_three_mul_split hs₁ hd₁8 (mkInt π)
  have hprod : Ideal.span {(2 : 𝓞 K)} = P₁ ^ 2 * P₂ ^ 2 := by
    rw [← mul_pow, h12]
    exact (span_two_pi_sq hs₂ hd₂ hd₂4).symm
  have hne_top_aux : ∀ (t₁ : K), t₁ ^ 2 = (d₁ : K) →
      Ideal.span {(2 : 𝓞 K), mkInt ((1 + t₁) / 2), mkInt π} ≠ ⊤ := by
    intro t₁ ht₁ htop
    set Q₁ := Ideal.span {(2 : 𝓞 K), mkInt ((1 + t₁) / 2), mkInt π}
    set Q₂ := Ideal.span {(2 : 𝓞 K), mkInt ((1 - t₁) / 2), mkInt π}
    have hq12 : Q₁ * Q₂ = Ideal.span {(2 : 𝓞 K), mkInt π} := by
      have e1 : Q₁ = Ideal.span {(2 : 𝓞 K), mkInt π, mkInt ((1 + t₁) / 2)} := by
        dsimp only [Q₁]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have e2 : Q₂ = Ideal.span {(2 : 𝓞 K), mkInt π, mkInt ((1 - t₁) / 2)} := by
        dsimp only [Q₂]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [e1, e2]
      exact span_three_mul_split ht₁ hd₁8 (mkInt π)
    have hqprod : Q₁ ^ 2 * Q₂ ^ 2 = Ideal.span {(2 : 𝓞 K)} := by
      rw [← mul_pow, hq12]
      exact span_two_pi_sq hs₂ hd₂ hd₂4
    rw [htop, ← Ideal.one_eq_top, one_pow, one_mul] at hqprod
    have hsq_mem : mkInt ((1 - t₁) / 2) ^ 2 ∈ Ideal.span {(2 : 𝓞 K)} := by
      rw [← hqprod, sq, sq]
      dsimp only [Q₂]
      exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hrel := mkInt_sq_sub_self (s := -t₁) (by simpa using ht₁) (by omega)
    have hrel' : mkInt ((1 - t₁) / 2) ^ 2 - mkInt ((1 - t₁) / 2) + (((1 - d₁) / 4 : ℤ) : 𝓞 K) = 0 := by
      simpa [sub_eq_add_neg] using hrel
    have h2dvd : (((1 - d₁) / 4 : ℤ) : 𝓞 K) ∈ Ideal.span {(2 : 𝓞 K)} := by
      have hev : (1 - d₁) / 4 = 2 * ((1 - d₁) / 8) := by omega
      rw [hev, Int.cast_mul, Int.cast_ofNat]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
    have hmem : mkInt ((1 - t₁) / 2) ∈ Ideal.span {(2 : 𝓞 K)} := by
      have : mkInt ((1 - t₁) / 2) = mkInt ((1 - t₁) / 2) ^ 2 + (((1 - d₁) / 4 : ℤ) : 𝓞 K) := by
        linear_combination -hrel'
      rw [this]
      exact Ideal.add_mem _ hsq_mem h2dvd
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hval : ((c : 𝓞 K) : K) = (1 - t₁) / 4 := by
      have hcK : ((mkInt ((1 - t₁) / 2) : 𝓞 K) : K) = 2 * ((c : 𝓞 K) : K) := by
        have h := congr_arg (algebraMap (𝓞 K) K) hc
        simpa [map_mul, map_ofNat] using h
      rw [mkInt_val (isIntegral_one_sub_div_two ht₁ (by omega))] at hcK
      have h4 : (1 - t₁) / 4 = ((1 - t₁) / 2) / 2 := by ring
      rw [h4, hcK]
      ring
    have hint : IsIntegral ℤ ((1 - t₁) / 4) := by rw [← hval]; exact c.2
    exact not_isIntegral_one_sub_div_four hdeg ht₁ hd₁ hd₁1 hd₁8 hint
  have hP₁top : P₁ ≠ ⊤ := hne_top_aux s₁ hs₁
  have hP₂top : P₂ ≠ ⊤ := by
    have := hne_top_aux (-s₁) (by simpa using hs₁)
    simpa [P₂, sub_eq_add_neg] using this
  have h2bot : Ideal.span {(2 : 𝓞 K)} ≠ ⊥ := by
    intro h
    have : (2 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := h ▸ Ideal.subset_span (Set.mem_singleton 2)
    rw [Ideal.mem_bot] at this
    exact (by norm_num : (2 : 𝓞 K) ≠ 0) this
  have hP₁bot : P₁ ≠ ⊥ := fun h => h2bot (by rw [hprod, h]; simp)
  have hP₂bot : P₂ ≠ ⊥ := fun h => h2bot (by rw [hprod, h]; simp)
  have hn1 : 2 ≤ Ideal.absNorm P₁ := absNorm_ge_two_of_ne_top hP₁bot hP₁top
  have hn2 : 2 ≤ Ideal.absNorm P₂ := absNorm_ge_two_of_ne_top hP₂bot hP₂top
  have hnorm_prod : Ideal.absNorm P₁ ^ 2 * Ideal.absNorm P₂ ^ 2 = 16 := by
    have := congr_arg Ideal.absNorm hprod
    rw [absNorm_span_two hdeg, map_mul, map_pow, map_pow] at this
    exact this.symm
  have hnorm_sq : (Ideal.absNorm P₁ * Ideal.absNorm P₂) ^ 2 = 16 := by
    rw [mul_pow]; exact hnorm_prod
  have hprod4 : Ideal.absNorm P₁ * Ideal.absNorm P₂ = 4 := by nlinarith
  have hN1 : Ideal.absNorm P₁ = 2 := by nlinarith
  have hN2 : Ideal.absNorm P₂ = 2 := by nlinarith
  have hsup : P₁ ⊔ P₂ = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← mkInt_add_mkInt_sub hs₁ (by omega)]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
      (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  exact ⟨isMaximal_of_absNorm_eq_two hN1, isMaximal_of_absNorm_eq_two hN2,
    ne_of_sup_eq_top hsup hP₁top, hN1, hN2, hprod⟩

lemma prove_RamifyTwoInert {K : Type} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 4) {s₁ s₂ : K} {d₁ d₂ : ℤ}
    (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₂ : s₂ ^ 2 = (d₂ : K))
    (hd₂ : Squarefree d₂) (hd₁8 : d₁ % 8 = 5) (hd₂4 : d₂ % 4 ≠ 1) :
    RamifyTwoInert d₂ s₂ := by
  dsimp only [RamifyTwoInert]
  set π : K := if (2 : ℤ) ∣ d₂ then s₂ else 1 + s₂
  set P : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), mkInt π}
  have hprod : Ideal.span {(2 : 𝓞 K)} = P ^ 2 := (span_two_pi_sq hs₂ hd₂ hd₂4).symm
  have hnorm_sq : Ideal.absNorm P ^ 2 = 16 := by
    have := congr_arg Ideal.absNorm hprod
    rw [absNorm_span_two hdeg, map_pow] at this
    exact this.symm
  have hN : Ideal.absNorm P = 4 := by nlinarith
  have hPtop : P ≠ ⊤ := by
    intro h
    rw [h, Ideal.absNorm_top] at hN
    omega
  have hquad_mem : mkInt ((1 + s₁) / 2) ^ 2 - mkInt ((1 + s₁) / 2) + 1 ∈ P := by
    have hrel := mkInt_sq_sub_self hs₁ (by omega)
    have hodd : (1 - d₁) / 4 = 2 * ((1 - d₁) / 8) + 1 := by omega
    have hcast : (((1 - d₁) / 4 : ℤ) : 𝓞 K) = 2 * (((1 - d₁) / 8 : ℤ) : 𝓞 K) + 1 := by
      exact_mod_cast hodd
    have heq : mkInt ((1 + s₁) / 2) ^ 2 - mkInt ((1 + s₁) / 2) + 1 =
        2 * (-(((1 - d₁) / 8 : ℤ) : 𝓞 K)) := by
      rw [hcast] at hrel
      linear_combination hrel
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have hq := card_ge_four_and_isMaximal_of_quad (Ideal.subset_span (by simp) : (2 : 𝓞 K) ∈ P)
    hPtop hquad_mem
  exact ⟨hq.2 hN, hN, hprod⟩

lemma prove_TotallyRamify {K : Type} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 4) {s₁ s₃ : K} {d₁ d₃ : ℤ}
    (hs₁ : s₁ ^ 2 = (d₁ : K)) (hs₃ : s₃ ^ 2 = (d₃ : K))
    (h2d₁ : (2 : ℤ) ∣ d₁) (h2d₃ : (2 : ℤ) ∣ d₃)
    (hab : ((d₁ / 2) * (d₃ / 2)) % 4 = 3) :
    TotallyRamify s₁ s₃ := by
  dsimp only [TotallyRamify]
  set a : ℤ := d₁ / 2
  set b : ℤ := d₃ / 2
  have hd₁ : d₁ = 2 * a := by omega
  have hd₃ : d₃ = 2 * b := by omega
  have ha_odd : a % 2 = 1 := by
    have hmul2 : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
      rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
      rw [ha, hb] at hmul2 <;> omega
  have hb_odd : b % 2 = 1 := by
    have hmul2 : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
      rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
      rw [ha, hb] at hmul2 <;> omega
  have hapb : (a + b) % 4 = 0 := by
    have hmul4 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Int.mul_emod a b 4
    have h1 : a % 4 = 1 ∨ a % 4 = 3 := by omega
    have h2 : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> rw [ha, hb] at hmul4 <;> omega
  have hamb : (a - b) % 4 = 2 := by
    have hmul4 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Int.mul_emod a b 4
    have h1 : a % 4 = 1 ∨ a % 4 = 3 := by omega
    have h2 : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> rw [ha, hb] at hmul4 <;> omega
  set c2 : ℤ := 6 - (a + b)
  set c1 : ℤ := 4 - 2 * (a + b)
  set c0 : ℤ := 1 - (a + b) + ((a - b) / 2) ^ 2
  have hc0_mod4 : c0 % 4 = 2 := by
    set t : ℤ := (a - b) / 2
    have ht_odd : t % 2 = 1 := by omega
    have ht_sq : (t ^ 2) % 4 = 1 := by
      set q : ℤ := t / 2
      have htq : t = 2 * q + 1 := by omega
      have hsq : t ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [htq]; ring
      omega
    change (1 - (a + b) + t ^ 2) % 4 = 2
    omega
  set yK : K := (s₁ + s₃) / 2 - 1
  have hyK_poly : yK ^ 4 + 4 * yK ^ 3 + (c2 : K) * yK ^ 2 + (c1 : K) * yK + (c0 : K) = 0 := by
    have hx_eq : yK + 1 = (s₁ + s₃) / 2 := by ring
    have h2h : 2 * ((a - b) / 2) = a - b := by omega
    have h2hK : (2 : K) * (((a - b) / 2 : ℤ) : K) = (a : K) - (b : K) := by exact_mod_cast h2h
    have hd₁K : (d₁ : K) = 2 * (a : K) := by exact_mod_cast hd₁
    have hd₃K : (d₃ : K) = 2 * (b : K) := by exact_mod_cast hd₃
    have hstep1 : ((s₁ + s₃) / 2) ^ 2 - ((a + b : ℤ) : K) / 2 = s₁ * s₃ / 2 := by
      push_cast
      field_simp
      linear_combination hs₁ + hs₃ + hd₁K + hd₃K
    have hstep2 : (((s₁ + s₃) / 2) ^ 2 - ((a + b : ℤ) : K) / 2) ^ 2 = (a : K) * (b : K) := by
      rw [hstep1]
      have hsq : (s₁ * s₃ / 2) ^ 2 = s₁ ^ 2 * s₃ ^ 2 / 4 := by ring
      rw [hsq, hs₁, hs₃, hd₁K, hd₃K]
      ring
    have hc2K : (c2 : K) = 6 - ((a : K) + (b : K)) := by exact_mod_cast (rfl : c2 = 6 - (a + b))
    have hc1K : (c1 : K) = 4 - 2 * ((a : K) + (b : K)) := by exact_mod_cast (rfl : c1 = 4 - 2 * (a + b))
    have hc0K : (c0 : K) = 1 - ((a : K) + (b : K)) + (((a - b) / 2 : ℤ) : K) ^ 2 := by
      exact_mod_cast (rfl : c0 = 1 - (a + b) + ((a - b) / 2) ^ 2)
    rw [hc2K, hc1K, hc0K]
    have hsub : ((((a - b) / 2 : ℤ) : K) ^ 2) = ((a : K) - (b : K)) ^ 2 / 4 := by
      field_simp
      linear_combination (2 * (((a - b) / 2 : ℤ) : K) + ((a : K) - (b : K))) * h2hK
    rw [hsub]
    have hexp : yK ^ 4 + 4 * yK ^ 3 + (6 - ((a : K) + (b : K))) * yK ^ 2 +
        (4 - 2 * ((a : K) + (b : K))) * yK +
        (1 - ((a : K) + (b : K)) + ((a : K) - (b : K)) ^ 2 / 4) =
        (((s₁ + s₃) / 2) ^ 2 - ((a + b : ℤ) : K) / 2) ^ 2 - (a : K) * (b : K) := by
      rw [← hx_eq]
      push_cast
      ring
    rw [hexp, hstep2, sub_self]
  have hy_int : IsIntegral ℤ yK := by
    let Q : Polynomial ℤ :=
      Polynomial.X ^ 4 + Polynomial.C 4 * Polynomial.X ^ 3 +
      Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0
    refine ⟨Q, ?_, ?_⟩
    · have hlt : (Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
          Polynomial.C c1 * Polynomial.X + Polynomial.C c0 : Polynomial ℤ).degree <
          (Polynomial.X ^ 4 : Polynomial ℤ).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
          · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
            · calc (Polynomial.C 4 * Polynomial.X ^ 3 : Polynomial ℤ).degree
                  ≤ (Polynomial.C 4 : Polynomial ℤ).degree + (Polynomial.X ^ 3 : Polynomial ℤ).degree :=
                    Polynomial.degree_mul_le _ _
                _ ≤ 0 + 3 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; rfl)
                _ < 4 := by norm_num
            · calc (Polynomial.C c2 * Polynomial.X ^ 2 : Polynomial ℤ).degree
                  ≤ (Polynomial.C c2 : Polynomial ℤ).degree + (Polynomial.X ^ 2 : Polynomial ℤ).degree :=
                    Polynomial.degree_mul_le _ _
                _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; rfl)
                _ < 4 := by norm_num
          · calc (Polynomial.C c1 * Polynomial.X : Polynomial ℤ).degree
                ≤ (Polynomial.C c1 : Polynomial ℤ).degree + (Polynomial.X : Polynomial ℤ).degree :=
                  Polynomial.degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
              _ < 4 := by norm_num
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
      have hQ : Q = Polynomial.X ^ 4 + (Polynomial.C 4 * Polynomial.X ^ 3 +
          Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0) := by
        dsimp only [Q]; ring
      rw [hQ]
      exact (Polynomial.monic_X_pow 4).add_of_left hlt
    · simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom]
      simpa using hyK_poly
  set y : 𝓞 K := mkInt yK
  set P : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), y}
  have hy_poly : y ^ 4 + 4 * y ^ 3 + (c2 : 𝓞 K) * y ^ 2 + (c1 : 𝓞 K) * y + (c0 : 𝓞 K) = 0 := by
    apply Subtype.ext
    change ((mkInt yK : 𝓞 K) : K) ^ 4 + 4 * ((mkInt yK : 𝓞 K) : K) ^ 3 +
      (c2 : K) * ((mkInt yK : 𝓞 K) : K) ^ 2 + (c1 : K) * ((mkInt yK : 𝓞 K) : K) + (c0 : K) = 0
    rw [mkInt_val hy_int]
    exact hyK_poly
  have hc2_even : ∃ t2 : ℤ, c2 = 2 * t2 := ⟨c2 / 2, by omega⟩
  have hc1_4 : ∃ t1 : ℤ, c1 = 4 * t1 := ⟨c1 / 4, by omega⟩
  have hc0_even : ∃ t0 : ℤ, c0 = 2 * t0 := ⟨c0 / 2, by omega⟩
  obtain ⟨t2, ht2⟩ := hc2_even
  obtain ⟨t1, ht1⟩ := hc1_4
  obtain ⟨t0, ht0⟩ := hc0_even
  have hy4_mem : y ^ 4 ∈ Ideal.span {(2 : 𝓞 K)} := by
    have heq : y ^ 4 = 2 * (-(2 * y ^ 3 + (t2 : 𝓞 K) * y ^ 2 + 2 * (t1 : 𝓞 K) * y + (t0 : 𝓞 K))) := by
      have hc2O : (c2 : 𝓞 K) = 2 * (t2 : 𝓞 K) := by exact_mod_cast ht2
      have hc1O : (c1 : 𝓞 K) = 4 * (t1 : 𝓞 K) := by exact_mod_cast ht1
      have hc0O : (c0 : 𝓞 K) = 2 * (t0 : 𝓞 K) := by exact_mod_cast ht0
      rw [hc2O, hc1O, hc0O] at hy_poly
      linear_combination hy_poly
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
  have hP4_le : P ^ 4 ≤ Ideal.span {(2 : 𝓞 K)} := by
    have hP2 : P ^ 2 ≤ Ideal.span {(2 : 𝓞 K), y ^ 2} := by
      rw [sq, Ideal.span_mul_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · dsimp only; rw [← sq]; exact Ideal.subset_span (by simp)
    have h4eq : P ^ 4 = P ^ 2 * P ^ 2 := by ring
    rw [h4eq]
    calc P ^ 2 * P ^ 2 ≤ Ideal.span {(2 : 𝓞 K), y ^ 2} * Ideal.span {(2 : 𝓞 K), y ^ 2} :=
          Ideal.mul_mono hP2 hP2
      _ ≤ Ideal.span {(2 : 𝓞 K)} := by
          rw [Ideal.span_mul_span]
          refine Ideal.span_le.mpr ?_
          rintro _ ⟨u, hu, v, hv, rfl⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
          · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton 2))
          · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton 2))
          · dsimp only
            have : y ^ 2 * y ^ 2 = y ^ 4 := by ring
            rw [this]; exact hy4_mem
  have h2P : (2 : 𝓞 K) ∈ P := Ideal.subset_span (by simp)
  have hyP : y ∈ P := Ideal.subset_span (by simp)
  have h2P2 : (2 : 𝓞 K) ∈ P ^ 2 := by
    have h4P2 : (4 : 𝓞 K) ∈ P ^ 2 := by
      have : (4 : 𝓞 K) = 2 * 2 := by norm_num
      rw [this, sq]
      exact Ideal.mul_mem_mul h2P h2P
    have hy4P2 : y ^ 4 ∈ P ^ 2 := by
      have : y ^ 4 = y * (y * y ^ 2) := by ring
      rw [this, sq]
      exact Ideal.mul_mem_mul hyP (Ideal.mul_mem_right _ _ hyP)
    have h4y3P2 : (4 : 𝓞 K) * y ^ 3 ∈ P ^ 2 := Ideal.mul_mem_right _ _ h4P2
    have hc2y2P2 : (c2 : 𝓞 K) * y ^ 2 ∈ P ^ 2 := by
      rw [sq, sq]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hyP hyP)
    have hc1yP2 : (c1 : 𝓞 K) * y ∈ P ^ 2 := by
      have hc1O : (c1 : 𝓞 K) = 4 * (t1 : 𝓞 K) := by exact_mod_cast ht1
      rw [hc1O, mul_assoc]
      exact Ideal.mul_mem_right _ _ h4P2
    have hc0P2 : (c0 : 𝓞 K) ∈ P ^ 2 := by
      have heq : (c0 : 𝓞 K) = -(y ^ 4 + 4 * y ^ 3 + (c2 : 𝓞 K) * y ^ 2 + (c1 : 𝓞 K) * y) := by
        linear_combination hy_poly
      rw [heq]
      exact neg_mem (Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.add_mem _ hy4P2 h4y3P2) hc2y2P2) hc1yP2)
    have hbez : ∃ u v : ℤ, u * 4 + v * c0 = 2 := ⟨-((c0 - 2) / 4), 1, by omega⟩
    obtain ⟨u, v, huv⟩ := hbez
    have huvO : (u : 𝓞 K) * 4 + (v : 𝓞 K) * (c0 : 𝓞 K) = 2 := by exact_mod_cast huv
    rw [← huvO]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h4P2) (Ideal.mul_mem_left _ _ hc0P2)
  have h2P4 : (2 : 𝓞 K) ∈ P ^ 4 := by
    have h4eq : P ^ 4 = P ^ 2 * P ^ 2 := by ring
    have h4P4 : (4 : 𝓞 K) ∈ P ^ 4 := by
      have : (4 : 𝓞 K) = 2 * 2 := by norm_num
      rw [this, h4eq]
      exact Ideal.mul_mem_mul h2P2 h2P2
    have hy2P2 : y ^ 2 ∈ P ^ 2 := by rw [sq, sq]; exact Ideal.mul_mem_mul hyP hyP
    have hy4P4 : y ^ 4 ∈ P ^ 4 := by
      have : y ^ 4 = y ^ 2 * y ^ 2 := by ring
      rw [this, h4eq]
      exact Ideal.mul_mem_mul hy2P2 hy2P2
    have h4y3P4 : (4 : 𝓞 K) * y ^ 3 ∈ P ^ 4 := Ideal.mul_mem_right _ _ h4P4
    have hc2y2P4 : (c2 : 𝓞 K) * y ^ 2 ∈ P ^ 4 := by
      have hc2O : (c2 : 𝓞 K) = 2 * (t2 : 𝓞 K) := by exact_mod_cast ht2
      have : (c2 : 𝓞 K) * y ^ 2 = (t2 : 𝓞 K) * (2 * y ^ 2) := by rw [hc2O]; ring
      rw [this, h4eq]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h2P2 hy2P2)
    have hc1yP4 : (c1 : 𝓞 K) * y ∈ P ^ 4 := by
      have hc1O : (c1 : 𝓞 K) = 4 * (t1 : 𝓞 K) := by exact_mod_cast ht1
      rw [hc1O, mul_assoc]
      exact Ideal.mul_mem_right _ _ h4P4
    have hc0P4 : (c0 : 𝓞 K) ∈ P ^ 4 := by
      have heq : (c0 : 𝓞 K) = -(y ^ 4 + 4 * y ^ 3 + (c2 : 𝓞 K) * y ^ 2 + (c1 : 𝓞 K) * y) := by
        linear_combination hy_poly
      rw [heq]
      exact neg_mem (Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.add_mem _ hy4P4 h4y3P4) hc2y2P4) hc1yP4)
    have hbez : ∃ u v : ℤ, u * 4 + v * c0 = 2 := ⟨-((c0 - 2) / 4), 1, by omega⟩
    obtain ⟨u, v, huv⟩ := hbez
    have huvO : (u : 𝓞 K) * 4 + (v : 𝓞 K) * (c0 : 𝓞 K) = 2 := by exact_mod_cast huv
    rw [← huvO]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h4P4) (Ideal.mul_mem_left _ _ hc0P4)
  have hprod : Ideal.span {(2 : 𝓞 K)} = P ^ 4 :=
    le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2P4)) hP4_le
  have hnorm_pow : Ideal.absNorm P ^ 4 = 16 := by
    have := congr_arg Ideal.absNorm hprod
    rw [absNorm_span_two hdeg, map_pow] at this
    exact this.symm
  have hN : Ideal.absNorm P = 2 := by
    have hle : Ideal.absNorm P ≤ 2 := by
      by_contra hgt
      push_neg at hgt
      have h3 : 3 ≤ Ideal.absNorm P := hgt
      have : 3 ^ 4 ≤ Ideal.absNorm P ^ 4 := Nat.pow_le_pow_left h3 4
      omega
    have hge : 2 ≤ Ideal.absNorm P := by
      by_contra hlt
      push_neg at hlt
      have : Ideal.absNorm P ≤ 1 := by omega
      have : Ideal.absNorm P ^ 4 ≤ 1 ^ 4 := Nat.pow_le_pow_left this 4
      omega
    omega
  exact ⟨isMaximal_of_absNorm_eq_two hN, hN, hprod⟩

-- Mod 4 / mod 8 parity helpers for the case split in main

lemma odd_sq_mod_eight {g : ℤ} (hg : g % 2 = 1) : (g ^ 2) % 8 = 1 := by
  set q : ℤ := g / 2
  have hgq : g = 2 * q + 1 := by omega
  have hsq : g ^ 2 = 4 * q * (q + 1) + 1 := by rw [hgq]; ring
  have hev : (2 : ℤ) ∣ q * (q + 1) := by
    rcases Int.emod_two_eq_zero_or_one q with h | h
    · set r : ℤ := q / 2
      have hqr : q = 2 * r := by omega
      exact ⟨r * (q + 1), by rw [hqr]; ring⟩
    · set r : ℤ := (q + 1) / 2
      have hqr : q + 1 = 2 * r := by omega
      exact ⟨q * r, by rw [hqr]; ring⟩
  obtain ⟨t, ht⟩ := hev
  have : g ^ 2 = 8 * t + 1 := by linarith
  omega

lemma k_mod_eight_of_odd {m n : ℤ} (hm : Squarefree m) (hn : Squarefree n) (hmn : m ≠ n)
    (hmo : m % 2 = 1) (hno : n % 2 = 1) :
    let g : ℤ := (Int.gcd m n : ℤ)
    let k : ℤ := (m * n) / (g ^ 2)
    k % 8 = (m * n) % 8 := by
  intro g k
  obtain ⟨_, hgk, _, _⟩ := k_properties hm hn hmn
  have hgo : g % 2 = 1 := by
    have hdvd : g ∣ m := Int.gcd_dvd_left m n
    obtain ⟨c, hc⟩ := hdvd
    by_contra h
    set q : ℤ := g / 2
    have hgq : g = 2 * q := by omega
    have hm2 : m = 2 * (q * c) := by rw [hc, hgq]; ring
    omega
  have hg2 : (g ^ 2) % 8 = 1 := odd_sq_mod_eight hgo
  have h1 : (g ^ 2 * k) % 8 = ((g ^ 2) % 8 * (k % 8)) % 8 := Int.mul_emod (g ^ 2) k 8
  rw [hgk, hg2, one_mul, Int.emod_emod] at h1
  exact h1.symm

lemma half_prod_mod_four {d₁ d₂ d₃ : ℤ} (h1 : (2 : ℤ) ∣ d₁) (h3 : (2 : ℤ) ∣ d₃)
    (h1sf : Squarefree d₁) (h3sf : Squarefree d₃)
    (h2mod : d₂ % 4 = 3)
    (hrel : ∃ g : ℤ, g % 2 = 1 ∧ (d₁ / 2) * (d₃ / 2) = g ^ 2 * d₂ ∨
      g % 2 = 1 ∧ (d₁ / 2) ^ 2 * d₂ = g ^ 2 * ((d₁ / 2) * (d₃ / 2))) :
    ((d₁ / 2) * (d₃ / 2)) % 4 = 3 := by
  have ha_odd : (d₁ / 2) % 2 = 1 := by
    obtain ⟨a, ha⟩ := h1
    have ha' : d₁ / 2 = a := by omega
    rw [ha']
    by_contra h
    have : (2 : ℤ) * 2 ∣ d₁ := ⟨a / 2, by omega⟩
    have hu := h1sf 2 this
    rw [Int.isUnit_iff] at hu
    omega
  obtain ⟨g, h⟩ := hrel
  rcases h with ⟨hgo, heq⟩ | ⟨hgo, heq⟩
  · have hg2 : (g ^ 2) % 4 = 1 := by
      have := odd_sq_mod_eight hgo; omega
    have h1 := Int.mul_emod (g ^ 2) d₂ 4
    rw [← heq, hg2, h2mod] at h1
    omega
  · have hg2 : (g ^ 2) % 4 = 1 := by
      have := odd_sq_mod_eight hgo; omega
    have ha2 : ((d₁ / 2) ^ 2) % 4 = 1 := by
      have := odd_sq_mod_eight ha_odd; omega
    have hL := Int.mul_emod ((d₁ / 2) ^ 2) d₂ 4
    have hR := Int.mul_emod (g ^ 2) ((d₁ / 2) * (d₃ / 2)) 4
    rw [heq] at hL
    rw [ha2, h2mod] at hL
    rw [hg2, one_mul, Int.emod_emod] at hR
    omega

end OMA.P_mo_474481

theorem OMA.solution : type_of% @OMA.S_mo_474481.main := by
  intro m n hm hn hm1 hn1 hmn K _ _ hdeg α β hα hβ
  dsimp only
  set g : ℤ := (Int.gcd m n : ℤ)
  set k : ℤ := (m * n) / (g ^ 2)
  set γ : K := α * β / (g : K)
  obtain ⟨hg0, hgk, hsk, hk1⟩ := OMA.P_mo_474481.k_properties hm hn hmn
  change g ^ 2 * k = m * n at hgk
  have hγ : γ ^ 2 = (k : K) := OMA.P_mo_474481.gamma_sq hm hn hmn hα hβ
  by_cases h1 : m % 8 = 1 ∧ n % 8 = 1
  · rw [if_pos h1]
    exact OMA.P_mo_474481.prove_SplitFour hdeg hα hβ hm hn hm1 hn1 hmn h1.1 h1.2
  rw [if_neg h1]
  by_cases h2 : m % 8 = 1 ∧ n % 8 = 5
  · rw [if_pos h2]
    exact OMA.P_mo_474481.prove_SplitTwo hdeg hα hβ hm hm1 h2.1 h2.2
  rw [if_neg h2]
  by_cases h3 : n % 8 = 1 ∧ m % 8 = 5
  · rw [if_pos h3]
    exact OMA.P_mo_474481.prove_SplitTwo hdeg hβ hα hn hn1 h3.1 h3.2
  rw [if_neg h3]
  by_cases h4 : m % 8 = 5 ∧ n % 8 = 5
  · rw [if_pos h4]
    have hk8 : k % 8 = 1 := by
      have hkm : k % 8 = (m * n) % 8 :=
        OMA.P_mo_474481.k_mod_eight_of_odd hm hn hmn (by omega) (by omega)
      have hmn8 : (m * n) % 8 = ((m % 8) * (n % 8)) % 8 := Int.mul_emod m n 8
      rw [hkm, hmn8, h4.1, h4.2]
      norm_num
    exact OMA.P_mo_474481.prove_SplitTwo hdeg hγ hα hsk hk1 hk8 h4.1
  rw [if_neg h4]
  by_cases h5 : m % 8 = 1
  · rw [if_pos h5]
    have hn4 : n % 4 ≠ 1 := by omega
    exact OMA.P_mo_474481.prove_RamifyTwoSplit hdeg hα hβ hm hn hm1 h5 hn4
  rw [if_neg h5]
  by_cases h6 : n % 8 = 1
  · rw [if_pos h6]
    have hm4 : m % 4 ≠ 1 := by omega
    exact OMA.P_mo_474481.prove_RamifyTwoSplit hdeg hβ hα hn hm hn1 h6 hm4
  rw [if_neg h6]
  by_cases h7 : k % 8 = 1
  · rw [if_pos h7]
    have hm4 : m % 4 ≠ 1 := by
      intro hm4'
      have hm5 : m % 8 = 5 := by omega
      have hno : n % 2 = 1 := by
        by_contra hne
        have hn2 : (2 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero (by omega)
        have hg_odd : g % 2 = 1 := by
          obtain ⟨c, hc⟩ : g ∣ m := Int.gcd_dvd_left m n
          by_contra hge
          set q : ℤ := g / 2
          have hgq : g = 2 * q := by omega
          have : m = 2 * (q * c) := by rw [hc, hgq]; ring
          omega
        have h2k : (2 : ℤ) ∣ k := by
          obtain ⟨t, ht⟩ := hn2
          have h2g2k : (2 : ℤ) ∣ g ^ 2 * k := ⟨m * t, by rw [hgk, ht]; ring⟩
          have hcop0 : IsCoprime (2 : ℤ) g := ⟨-(g / 2), 1, by omega⟩
          have hcop : IsCoprime (2 : ℤ) (g ^ 2) := hcop0.pow_right
          exact hcop.dvd_of_dvd_mul_left h2g2k
        obtain ⟨u, hu⟩ := h2k
        omega
      have hkm : k % 8 = (m * n) % 8 :=
        OMA.P_mo_474481.k_mod_eight_of_odd hm hn hmn (by omega) hno
      have hmn8 : (m * n) % 8 = ((m % 8) * (n % 8)) % 8 := Int.mul_emod m n 8
      rw [hkm, hmn8, hm5] at h7
      have hn5 : n % 8 = 5 := by omega
      exact h4 ⟨hm5, hn5⟩
    exact OMA.P_mo_474481.prove_RamifyTwoSplit hdeg hγ hα hsk hm hk1 h7 hm4
  rw [if_neg h7]
  by_cases h8 : m % 8 = 5
  · rw [if_pos h8]
    have hn4 : n % 4 ≠ 1 := by omega
    exact OMA.P_mo_474481.prove_RamifyTwoInert hdeg hα hβ hn h8 hn4
  rw [if_neg h8]
  by_cases h9 : n % 8 = 5
  · rw [if_pos h9]
    have hm4 : m % 4 ≠ 1 := by omega
    exact OMA.P_mo_474481.prove_RamifyTwoInert hdeg hβ hα hm h9 hm4
  rw [if_neg h9]
  by_cases h10 : k % 8 = 5
  · rw [if_pos h10]
    have hm4 : m % 4 ≠ 1 := by omega
    exact OMA.P_mo_474481.prove_RamifyTwoInert hdeg hγ hα hm h10 hm4
  rw [if_neg h10]
  by_cases h11 : (2 : ℤ) ∣ m ∧ (2 : ℤ) ∣ n
  · rw [if_pos h11]
    have hg2 : (2 : ℤ) ∣ g := Int.ofNat_dvd.mpr (Int.dvd_gcd h11.1 h11.2)
    have hgo : (g / 2) % 2 = 1 := by
      by_contra h
      have h4g : (2 : ℤ) * 2 ∣ g := ⟨g / 4, by omega⟩
      have h4m : (2 : ℤ) * 2 ∣ m := dvd_trans h4g (Int.gcd_dvd_left m n)
      have hu := hm 2 h4m
      rw [Int.isUnit_iff] at hu; omega
    have hrel : (m / 2) * (n / 2) = (g / 2) ^ 2 * k := by
      have hm2 : m = 2 * (m / 2) := by obtain ⟨t, ht⟩ := h11.1; omega
      have hn2 : n = 2 * (n / 2) := by obtain ⟨t, ht⟩ := h11.2; omega
      have hg2' : g = 2 * (g / 2) := by obtain ⟨t, ht⟩ := hg2; omega
      have h4 : 4 * ((m / 2) * (n / 2)) = 4 * ((g / 2) ^ 2 * k) := by
        linear_combination -hgk - n * hm2 - 2 * (m / 2) * hn2 + (g + 2 * (g / 2)) * k * hg2'
      linarith
    have hk_odd : k % 2 = 1 := by
      have hm_odd : (m / 2) % 2 = 1 := by
        by_contra h
        have h4m : (2 : ℤ) * 2 ∣ m := ⟨(m / 2) / 2, by obtain ⟨t, ht⟩ := h11.1; omega⟩
        have hu := hm 2 h4m; rw [Int.isUnit_iff] at hu; omega
      have hn_odd : (n / 2) % 2 = 1 := by
        by_contra h
        have h4n : (2 : ℤ) * 2 ∣ n := ⟨(n / 2) / 2, by obtain ⟨t, ht⟩ := h11.2; omega⟩
        have hu := hn 2 h4n; rw [Int.isUnit_iff] at hu; omega
      have hL : ((m / 2) * (n / 2)) % 2 = 1 := by
        rw [Int.mul_emod, hm_odd, hn_odd]
        norm_num
      have hg2_odd : ((g / 2) ^ 2) % 2 = 1 := by
        have := OMA.P_mo_474481.odd_sq_mod_eight hgo
        omega
      rw [hrel, Int.mul_emod, hg2_odd, one_mul, Int.emod_emod] at hL
      exact hL
    have hk3 : k % 4 = 3 := by omega
    have hab : ((m / 2) * (n / 2)) % 4 = 3 :=
      OMA.P_mo_474481.half_prod_mod_four h11.1 h11.2 hm hn hk3 ⟨g / 2, Or.inl ⟨hgo, hrel⟩⟩
    exact OMA.P_mo_474481.prove_TotallyRamify hdeg hα hβ h11.1 h11.2 hab
  rw [if_neg h11]
  by_cases h12 : (2 : ℤ) ∣ m
  · rw [if_pos h12]
    have hno : n % 2 = 1 := by
      by_contra h
      exact h11 ⟨h12, Int.dvd_of_emod_eq_zero (by omega)⟩
    have hn3 : n % 4 = 3 := by omega
    have hgo : g % 2 = 1 := by
      obtain ⟨c, hc⟩ : g ∣ n := Int.gcd_dvd_right m n
      by_contra h
      set q : ℤ := g / 2
      have hgq : g = 2 * q := by omega
      have : n = 2 * (q * c) := by rw [hc, hgq]; ring
      omega
    have h2k : (2 : ℤ) ∣ k := by
      obtain ⟨a, ha⟩ := h12
      have h2g2k : (2 : ℤ) ∣ g ^ 2 * k := ⟨a * n, by rw [hgk, ha]; ring⟩
      have hcop0 : IsCoprime (2 : ℤ) g := ⟨-(g / 2), 1, by omega⟩
      have hcop : IsCoprime (2 : ℤ) (g ^ 2) := hcop0.pow_right
      exact hcop.dvd_of_dvd_mul_left h2g2k
    have hrel : (m / 2) ^ 2 * n = g ^ 2 * ((m / 2) * (k / 2)) := by
      have hm2 : m = 2 * (m / 2) := by obtain ⟨t, ht⟩ := h12; omega
      have hk2 : k = 2 * (k / 2) := by obtain ⟨t, ht⟩ := h2k; omega
      have hmul2 : 2 * ((m / 2) * n) = 2 * (g ^ 2 * (k / 2)) := by
        linear_combination -hgk - n * hm2 + g ^ 2 * hk2
      have hmul : (m / 2) * n = g ^ 2 * (k / 2) := by linarith
      linear_combination (m / 2) * hmul
    have hab : ((m / 2) * (k / 2)) % 4 = 3 :=
      OMA.P_mo_474481.half_prod_mod_four h12 h2k hm hsk hn3 ⟨g, Or.inr ⟨hgo, hrel⟩⟩
    exact OMA.P_mo_474481.prove_TotallyRamify hdeg hα hγ h12 h2k hab
  rw [if_neg h12]
  have hmo : m % 2 = 1 := by
    by_contra h
    exact h12 (Int.dvd_of_emod_eq_zero (by omega))
  have hm3 : m % 4 = 3 := by omega
  have h2n : (2 : ℤ) ∣ n := by
    by_contra hne
    have hno : n % 2 = 1 := by
      by_contra h
      exact hne (Int.dvd_of_emod_eq_zero (by omega))
    have hn3 : n % 4 = 3 := by omega
    have hkm : k % 8 = (m * n) % 8 :=
      OMA.P_mo_474481.k_mod_eight_of_odd hm hn hmn hmo hno
    have hmn4 : (m * n) % 4 = ((m % 4) * (n % 4)) % 4 := Int.mul_emod m n 4
    rw [hm3, hn3] at hmn4
    have hk4 : k % 4 = (m * n) % 4 := by omega
    omega
  have hgo : g % 2 = 1 := by
    obtain ⟨c, hc⟩ : g ∣ m := Int.gcd_dvd_left m n
    by_contra h
    set q : ℤ := g / 2
    have hgq : g = 2 * q := by omega
    have : m = 2 * (q * c) := by rw [hc, hgq]; ring
    omega
  have h2k : (2 : ℤ) ∣ k := by
    obtain ⟨a, ha⟩ := h2n
    have h2g2k : (2 : ℤ) ∣ g ^ 2 * k := ⟨m * a, by rw [hgk, ha]; ring⟩
    have hcop0 : IsCoprime (2 : ℤ) g := ⟨-(g / 2), 1, by omega⟩
    have hcop : IsCoprime (2 : ℤ) (g ^ 2) := hcop0.pow_right
    exact hcop.dvd_of_dvd_mul_left h2g2k
  have hrel : (n / 2) ^ 2 * m = g ^ 2 * ((n / 2) * (k / 2)) := by
    have hn2 : n = 2 * (n / 2) := by obtain ⟨t, ht⟩ := h2n; omega
    have hk2 : k = 2 * (k / 2) := by obtain ⟨t, ht⟩ := h2k; omega
    have hmul2 : 2 * ((n / 2) * m) = 2 * (g ^ 2 * (k / 2)) := by
      linear_combination -hgk - m * hn2 + g ^ 2 * hk2
    have hmul : (n / 2) * m = g ^ 2 * (k / 2) := by linarith
    linear_combination (n / 2) * hmul
  have hab : ((n / 2) * (k / 2)) % 4 = 3 :=
    OMA.P_mo_474481.half_prod_mod_four h2n h2k hn hsk hm3 ⟨g, Or.inr ⟨hgo, hrel⟩⟩
  exact OMA.P_mo_474481.prove_TotallyRamify hdeg hβ hγ h2n h2k hab
