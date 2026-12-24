/- Remove the two ternary families from Sun's mixed-degree Apéry conjecture. -/
import OMAReductions.R_oeis_a005259_R2

-- Credit: @mayfieldiv
-- The mixed-degree statement is H3 of @hafidh561's reduction of @niclorusso's formalization.

namespace OMA.R_oeis_a005259_R2_H3_R3

open Polynomial Finset OMA.S_oeis_a005259

namespace A005259

/-- At `X = 1`, this polynomial gives the `n`th Apéry number for ζ(3). -/
private noncomputable def aperyPolynomial (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1), monomial k
    (↑((n.choose k) ^ 2 * ((n + k).choose k) ^ 2) : ℤ)

theorem coeff_aperyPolynomial (n k : ℕ) :
    (aperyPolynomial n).coeff k =
      if k ≤ n then ↑((n.choose k) ^ 2 * ((n + k).choose k) ^ 2) else 0 := by
  simp [aperyPolynomial, finsetSum_coeff, coeff_monomial]

@[local simp] theorem coeff_aperyPolynomial_zero (n : ℕ) : (aperyPolynomial n).coeff 0 = 1 := by
  simp [coeff_aperyPolynomial]

theorem coeff_aperyPolynomial_self (n : ℕ) :
    (aperyPolynomial n).coeff n = ↑(((2 * n).choose n) ^ 2) := by
  simp [coeff_aperyPolynomial, two_mul]

@[local simp] theorem natDegree_aperyPolynomial (n : ℕ) : (aperyPolynomial n).natDegree = n := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      simp [coeff_aperyPolynomial, hk.not_ge]
  · apply le_natDegree_of_ne_zero
    have h : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
    simp [coeff_aperyPolynomial_self, h]

@[local simp] theorem content_aperyPolynomial (n : ℕ) : (aperyPolynomial n).content = 1 := by
  apply Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self normalize_content)
  simpa using content_dvd_coeff (p := aperyPolynomial n) 0

theorem natDegree_reverse_aperyPolynomial (n : ℕ) : (aperyPolynomial n).reverse.natDegree = n := by
  rw [reverse_natDegree, natDegree_aperyPolynomial,
    natTrailingDegree_eq_zero.mpr (.inr (by simp)), Nat.sub_zero]

theorem monic_reverse_aperyPolynomial (n : ℕ) : (aperyPolynomial n).reverse.Monic := by
  rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (by simp),
    coeff_aperyPolynomial_zero]

theorem map_aperyPolynomial_rat (n : ℕ) :
    (aperyPolynomial n).map (Int.castRingHom ℚ) = aperyPoly n := by
  simp only [aperyPolynomial, aperyPoly, Polynomial.map_sum, map_monomial,
    Int.coe_castRingHom, Int.cast_natCast, C_mul_X_pow_eq_monomial]
  simp only [Nat.cast_mul, Nat.cast_pow]

end A005259

open A005259 Finset Polynomial

namespace PolynomialLucasDigits

variable {q : ℕ} [Fact q.Prime]

private theorem coeff_reduce {f : ℤ[X]} {n i weight : ℕ}
    (hcoeff : f.coeff i = if i ≤ n then ↑(n.choose i ^ 2 * weight) else 0) :
    (f.map (Int.castRingHom (ZMod q))).coeff i =
      (n.choose i : ZMod q) ^ 2 * (weight : ZMod q) := by
  rw [coeff_map, hcoeff]
  by_cases hi : i ≤ n
  · simp [hi]
  · simp [hi, Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]

private theorem choose_step (n i : ℕ) :
    (n.choose i : ZMod q) =
      ((n % q).choose (i % q) : ZMod q) * ((n / q).choose (i / q) : ZMod q) := by
  simpa only [Nat.cast_mul] using
    (ZMod.natCast_eq_natCast_iff _ _ q).2
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := i) (p := q))

private theorem choose_add_step (b i : ℕ) :
    ((b + i).choose i : ZMod q) =
      ((b % q + i % q).choose (i % q) : ZMod q) *
        ((b / q + i / q).choose (i / q) : ZMod q) := by
  have hq := (Fact.out : q.Prime).pos
  have hb := Nat.mod_lt b hq
  have hi := Nat.mod_lt i hq
  have hlow := choose_step (q := q) (b % q + i % q) (i % q)
  rw [Nat.mod_mod, Nat.div_eq_of_lt hi, Nat.choose_zero_right, Nat.cast_one, mul_one] at hlow
  rw [choose_step (b + i) i, Nat.add_mod b i q, hlow]
  by_cases h : b % q + i % q < q
  · rw [Nat.add_div_eq_of_add_mod_lt h]
  · have hc : (b % q + i % q) % q < i % q := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [Nat.choose_eq_zero_of_lt hc, Nat.cast_zero, zero_mul]

private theorem coeff_mul_expand {R : Type*} [CommSemiring R] {q : ℕ} (hq : 0 < q)
    (f g : R[X]) (hf : ∀ j, q ≤ j → f.coeff j = 0) (i : ℕ) :
    (f * expand R q g).coeff i = f.coeff (i % q) * g.coeff (i / q) := by
  rw [coeff_mul, sum_eq_single_of_mem (i % q, q * (i / q))]
  · rw [coeff_expand_mul' hq]
  · exact mem_antidiagonal.mpr (Nat.mod_add_div _ _)
  · rintro ⟨j, k⟩ hjk hne
    obtain rfl : j + k = i := mem_antidiagonal.mp hjk
    by_cases hj : q ≤ j
    · simp [hf _ hj]
    · rw [coeff_expand hq]
      by_cases hk : q ∣ k
      · obtain ⟨d, rfl⟩ := hk
        exfalso
        apply hne
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_not_ge hj),
          Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (lt_of_not_ge hj), zero_add]
      · simp [hk]

private theorem binomial_step (f : ℕ → (ZMod q)[X]) (weight : ℕ → ℕ → ℕ)
    (hcoeff : ∀ n i, (f n).coeff i = (n.choose i : ZMod q) ^ 2 * (weight n i : ZMod q))
    (hweight : ∀ n i, (weight n i : ZMod q) =
      (weight (n % q) (i % q) : ZMod q) * (weight (n / q) (i / q) : ZMod q))
    (n : ℕ) :
    f n = f (n % q) * expand (ZMod q) q (f (n / q)) := by
  have hq := (Fact.out : q.Prime).pos
  ext i
  rw [coeff_mul_expand hq]
  · simp only [hcoeff]
    rw [choose_step n i, hweight n i, mul_pow, mul_mul_mul_comm]
  · intro j hj
    rw [hcoeff, Nat.choose_eq_zero_of_lt ((Nat.mod_lt n hq).trans_le hj)]
    simp

theorem map_aperyPolynomial_step (n : ℕ) :
    (aperyPolynomial n).map (Int.castRingHom (ZMod q)) =
      (aperyPolynomial (n % q)).map (Int.castRingHom (ZMod q)) *
        expand (ZMod q) q ((aperyPolynomial (n / q)).map (Int.castRingHom (ZMod q))) := by
  refine binomial_step (fun k => (aperyPolynomial k).map (Int.castRingHom (ZMod q)))
    (fun k i => (k + i).choose i ^ 2) ?_ ?_ n
  · exact fun k i => coeff_reduce (coeff_aperyPolynomial k i)
  · intro k i
    simp only [Nat.cast_pow, choose_add_step (q := q) k i, mul_pow]

end PolynomialLucasDigits

/- In degree twice a power of three, the reciprocal is monic. A proper split
would force its constant term divided by nine to reduce to −1 modulo three,
but this unit is a square. -/

namespace PolynomialTernaryGeneralReduction

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem map_aperyPolynomial_digit {d : ℕ} (hd : d < 3) :
    (aperyPolynomial d).map (Int.castRingHom (ZMod 3)) = if d = 1 then 1 + X else 1 := by
  have hfour : (4 : (ZMod 3)[X]) = 1 := by
    rw [← C_ofNat, show (4 : ZMod 3) = 1 by decide, C_1]
  have hthirtysix : (36 : (ZMod 3)[X]) = 0 := by
    rw [← C_ofNat, show (36 : ZMod 3) = 0 by decide, C_0]
  interval_cases d <;>
    norm_num [aperyPolynomial, sum_range_succ, Nat.choose, ← C_mul_X_pow_eq_monomial] <;>
    simp [hfour, hthirtysix]

private theorem padicValNat_choose_mul_three {a b : ℕ} (hb : b ≤ a) :
    padicValNat 3 ((3 * a).choose (3 * b)) = padicValNat 3 (a.choose b) := by
  have hval {n i : ℕ} (hi : i ≤ n) :
      padicValNat 3 (n.choose i) + padicValNat 3 i.factorial +
          padicValNat 3 (n - i).factorial = padicValNat 3 n.factorial := by
    rw [← padicValNat.mul (Nat.choose_ne_zero hi) (Nat.factorial_ne_zero _),
      ← padicValNat.mul (mul_ne_zero (Nat.choose_ne_zero hi) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _), Nat.choose_mul_factorial_mul_factorial hi]
  have h := hval (Nat.mul_le_mul_left 3 hb)
  rw [← Nat.mul_sub, padicValNat_factorial_mul, padicValNat_factorial_mul,
    padicValNat_factorial_mul] at h
  have hbase := hval hb
  omega

private theorem padicValNat_choose_four_two_mul_three_pow (k : ℕ) :
    padicValNat 3 ((4 * 3 ^ k).choose (2 * 3 ^ k)) = 1 := by
  induction k with
  | zero =>
    change padicValNat 3 6 = 1
    rw [show (6 : ℕ) = 3 * 2 by decide, padicValNat.mul (by decide) (by decide),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
  | succ k ih =>
    rw [show 4 * 3 ^ (k + 1) = 3 * (4 * 3 ^ k) by rw [pow_succ]; ac_rfl,
      show 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) by rw [pow_succ]; ac_rfl,
      padicValNat_choose_mul_three (by omega)]
    exact ih

private theorem reverse_aperyPolynomial_const_eq_sq (n : ℕ) :
    (aperyPolynomial n).reverse.coeff 0 = (((2 * n).choose n : ℕ) : ℤ) ^ 2 := by
  rw [coeff_zero_reverse, leadingCoeff, natDegree_aperyPolynomial, coeff_aperyPolynomial_self,
    Nat.cast_pow]

private theorem map_aperyPolynomial_two_mul_three_pow (k : ℕ) :
    (aperyPolynomial (2 * 3 ^ k)).map (Int.castRingHom (ZMod 3)) = 1 := by
  induction k with
  | zero => simpa using map_aperyPolynomial_digit (d := 2) (by decide)
  | succ k ih =>
    rw [show 2 * 3 ^ (k + 1) = (2 * 3 ^ k) * 3 by rw [pow_succ, Nat.mul_assoc],
      PolynomialLucasDigits.map_aperyPolynomial_step, Nat.mul_mod_left,
      Nat.mul_div_cancel _ (by decide), map_aperyPolynomial_digit (by decide), ih]
    simp

theorem nine_dvd_reverse_aperyPolynomial_two_mul_three_pow_coeff {k i : ℕ}
    (hi : i < 2 * 3 ^ k) :
    (9 : ℤ) ∣ (aperyPolynomial (2 * 3 ^ k)).reverse.coeff i := by
  let n := 2 * 3 ^ k
  have hj : n - i ≤ n := Nat.sub_le _ _
  have hjpos : n - i ≠ 0 := by omega
  have hz := congrArg (fun f : (ZMod 3)[X] => f.coeff (n - i))
    (map_aperyPolynomial_two_mul_three_pow k)
  change (Polynomial.map _ (aperyPolynomial n)).coeff (n - i) = _ at hz
  rw [coeff_one, if_neg hjpos, coeff_map, coeff_aperyPolynomial, if_pos hj, ← mul_pow] at hz
  change (((n.choose (n - i) * (n + (n - i)).choose (n - i)) ^ 2 : ℕ) : ZMod 3) = 0 at hz
  rw [Nat.cast_pow, pow_eq_zero_iff (by decide)] at hz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  rw [coeff_reverse, natDegree_aperyPolynomial, revAt_le hi.le, coeff_aperyPolynomial, if_pos hj,
    ← mul_pow]
  exact_mod_cast pow_dvd_pow_of_dvd hd 2

private theorem C_dvd_sub_X_pow {R : Type*} [CommRing R] {F : R[X]} (hF : F.Monic) {t : R}
    (hdiv : ∀ i < F.natDegree, t ∣ F.coeff i) : C t ∣ F - X ^ F.natDegree := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [coeff_sub, coeff_X_pow]
  rcases lt_trichotomy i F.natDegree with hi | rfl | hi
  · simpa only [if_neg hi.ne, sub_zero] using hdiv i hi
  · rw [if_pos rfl, hF.coeff_natDegree, sub_self]
    exact dvd_zero _
  · rw [if_neg hi.ne', coeff_eq_zero_of_natDegree_lt hi, sub_zero]
    exact dvd_zero _

private theorem monic_factors_of_map_eq_X_pow {R : Type*} [CommRing R] (ρ : R →+* ZMod 3)
    {A B : R[X]} (hA : A.Monic) (hB : B.Monic) {n : ℕ}
    (hprod : (A * B).map ρ = X ^ n) :
    A.map ρ = X ^ A.natDegree ∧ B.map ρ = X ^ B.natDegree := by
  have hmapA := hA.map ρ
  have hmapB := hB.map ρ
  rw [Polynomial.map_mul] at hprod
  have hdeg := congrArg natDegree hprod
  have htrail := congrArg natTrailingDegree hprod
  rw [natDegree_mul hmapA.ne_zero hmapB.ne_zero, natDegree_X_pow] at hdeg
  rw [natTrailingDegree_mul hmapA.ne_zero hmapB.ne_zero, natTrailingDegree_X_pow] at htrail
  have hla := natTrailingDegree_le_natDegree (A.map ρ)
  have hlb := natTrailingDegree_le_natDegree (B.map ρ)
  exact ⟨by rw [← hA.natDegree_map ρ]; exact hmapA.eq_X_pow_iff_natTrailingDegree_eq_natDegree.mpr (by omega),
    by rw [← hB.natDegree_map ρ]; exact hmapB.eq_X_pow_iff_natTrailingDegree_eq_natDegree.mpr (by omega)⟩

private theorem monic_factor_edge {R : Type*} [CommRing R] [IsDomain R] (ρ : R →+* ZMod 3)
    {t u : R} (ht : t ≠ 0) (hker : ∀ x, ρ x = 0 ↔ t ∣ x) (hu : ρ u ≠ 0)
    {F A B : R[X]} (hF : F.Monic) (hA : A.Monic) (hB : B.Monic) (hprod : F = A * B)
    (hdiv : ∀ i < F.natDegree, t ^ 2 ∣ F.coeff i) (hconst : F.coeff 0 = t ^ 2 * u)
    (ha : 0 < A.natDegree) (hb : 0 < B.natDegree) :
    A.natDegree = B.natDegree ∧ ρ u = -1 := by
  have htbar := (hker t).mpr (dvd_refl _)
  set a := A.natDegree
  set b := B.natDegree
  have hdeg : F.natDegree = a + b := by rw [hprod, natDegree_mul hA.ne_zero hB.ne_zero]
  obtain ⟨W, hW⟩ := C_dvd_sub_X_pow hF hdiv
  have hbar : F.map ρ = X ^ F.natDegree := by
    have h := congrArg (Polynomial.map ρ) hW
    simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_mul, map_C,
      map_pow, htbar, zero_pow (by decide : 2 ≠ 0), C_0, zero_mul, sub_eq_zero] using h
  obtain ⟨hbarA, hbarB⟩ := monic_factors_of_map_eq_X_pow ρ hA hB (hprod ▸ hbar)
  have hlift {P : R[X]} (hP : P.map ρ = X ^ P.natDegree) : C t ∣ P - X ^ P.natDegree := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← hker, ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_X, hP, sub_self, coeff_zero]
  obtain ⟨U, hU⟩ := hlift hbarA
  obtain ⟨V, hV⟩ := hlift hbarB
  have hAeq : A = X ^ a + C t * U := by simpa only [sub_eq_iff_eq_add, add_comm] using hU
  have hBeq : B = X ^ b + C t * V := by simpa only [sub_eq_iff_eq_add, add_comm] using hV
  have hconstU : A.coeff 0 = t * U.coeff 0 := by simp [hAeq, ha.ne]
  have hconstV : B.coeff 0 = t * V.coeff 0 := by simp [hBeq, hb.ne]
  have hunit : U.coeff 0 * V.coeff 0 = u := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    calc
      t ^ 2 * (U.coeff 0 * V.coeff 0) = (t * U.coeff 0) * (t * V.coeff 0) := by ring
      _ = t ^ 2 * u := by rw [← hconstU, ← hconstV, ← mul_coeff_zero, ← hprod, hconst]
  have hunitBar : (U.map ρ).coeff 0 * (V.map ρ).coeff 0 = ρ u := by
    simpa only [coeff_map, map_mul] using congrArg ρ hunit
  obtain ⟨hU₀, hV₀⟩ := mul_ne_zero_iff.mp (hunitBar.trans_ne hu)
  -- After division by t, the cross terms detect the shorter of the two weighted edges.
  have hcross : (X ^ a * V.map ρ + X ^ b * U.map ρ) = 0 := by
    have hscaled : C t * (X ^ a * V + X ^ b * U + C t * (U * V)) = C t * (C t * W) := by
      calc
        _ = A * B - X ^ (a + b) := by rw [hAeq, hBeq, pow_add]; ring
        _ = _ := by rw [← hprod, ← hdeg, hW, ← mul_assoc, ← C_mul, ← pow_two]
    have heq := mul_left_cancel₀ (by simpa using ht : C t ≠ 0) hscaled
    have h := congrArg (Polynomial.map ρ) heq
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      htbar, C_0, zero_mul, add_zero] using h
  have hAt := congrArg (fun P : (ZMod 3)[X] => P.coeff a) hcross
  have hBt := congrArg (fun P : (ZMod 3)[X] => P.coeff b) hcross
  have hab : a = b := by
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (hV₀ (by simpa [coeff_X_pow_mul', hab.not_ge] using hAt)).elim
    · exact hab
    · exact (hU₀ (by simpa [coeff_X_pow_mul', hab.not_ge] using hBt)).elim
  have hsum : (V.map ρ).coeff 0 + (U.map ρ).coeff 0 = 0 := by
    simpa [coeff_X_pow_mul', ← hab] using hAt
  have hVneg := eq_neg_of_add_eq_zero_left hsum
  have hsq : ((U.map ρ).coeff 0) ^ 2 = 1 := ZMod.pow_card_sub_one_eq_one hU₀
  rw [hVneg, mul_neg, ← pow_two, hsq] at hunitBar
  exact ⟨hab, hunitBar.symm⟩

private theorem monic_factors_of_fraction_field_factorization {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]
    {F : R[X]} (hF : F.Monic) {G H : K[X]} (hfact : F.map (algebraMap R K) = G * H) :
    ∃ A B : R[X], A.Monic ∧ B.Monic ∧ F = A * B ∧
      A.natDegree = G.natDegree ∧ B.natDegree = H.natDegree := by
  let ι := algebraMap R K
  change F.map ι = G * H at hfact
  have hinj := IsFractionRing.injective R K
  have hlead : G.leadingCoeff * H.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hfact, (hF.map ι).leadingCoeff]
  have hGl : G.leadingCoeff ≠ 0 := (mul_ne_zero_iff.mp (hlead.trans_ne one_ne_zero)).1
  have hHl : H.leadingCoeff ≠ 0 := (mul_ne_zero_iff.mp (hlead.trans_ne one_ne_zero)).2
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := K) hF
    (show G ∣ F.map ι from ⟨H, hfact⟩)
  obtain ⟨B, hB⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := K) hF
    (show H ∣ F.map ι from ⟨G, hfact.trans (mul_comm G H)⟩)
  have hmonic {P : R[X]} {Q : K[X]} (hQ : Q.leadingCoeff ≠ 0)
      (heq : P.map ι * C Q.leadingCoeff = Q) : P.Monic := by
    have h := congrArg leadingCoeff heq
    rw [leadingCoeff_mul, leadingCoeff_C] at h
    have hm : (P.map ι).Monic := mul_right_cancel₀ hQ (h.trans (one_mul _).symm)
    exact monic_of_injective hinj hm
  have hdegree {P : R[X]} {Q : K[X]} (hQ : Q.leadingCoeff ≠ 0)
      (heq : P.map ι * C Q.leadingCoeff = Q) : P.natDegree = Q.natDegree := by
    rw [← heq, mul_comm, natDegree_C_mul hQ, natDegree_map_eq_of_injective hinj]
  refine ⟨A, B, hmonic hGl hA, hmonic hHl hB, ?_, hdegree hGl hA, hdegree hHl hB⟩
  apply map_injective ι hinj
  rw [Polynomial.map_mul, hfact, ← hA, ← hB]
  calc
    _ = (A.map ι * B.map ι) * C (G.leadingCoeff * H.leadingCoeff) := by rw [C_mul]; ac_rfl
    _ = _ := by rw [hlead, C_1, mul_one]

private theorem reverse_aperyPolynomial_two_mul_three_pow_const_unit (k : ℕ) :
    ∃ u : ℤ, (aperyPolynomial (2 * 3 ^ k)).reverse.coeff 0 = 3 ^ 2 * u ∧ (u : ZMod 3) = 1 := by
  let n := 2 * 3 ^ k
  let c : ℤ := ((2 * n).choose n : ℕ)
  have hval : padicValInt 3 c = 1 := by
    dsimp [c, n]
    rw [padicValInt.of_nat, ← Nat.mul_assoc, padicValNat_choose_four_two_mul_three_pow]
  obtain ⟨v, hv⟩ : (3 : ℤ) ∣ c := by
    simpa only [pow_one, Nat.cast_ofNat] using
      (padicValInt_dvd_iff (p := 3) 1 c).mpr (Or.inr hval.ge)
  have hvunit : (v : ZMod 3) ≠ 0 := by
    intro hz
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp hz
    obtain ⟨w, hw⟩ := hdvd
    have hd : (3 : ℤ) ^ 2 ∣ c := ⟨w, by rw [hv, hw]; ring⟩
    rcases (padicValInt_dvd_iff (p := 3) 2 c).mp hd with hc | hc
    · simp [hc] at hval
    · omega
  refine ⟨v ^ 2, ?_, ?_⟩
  · change (aperyPolynomial n).reverse.coeff 0 = _
    rw [reverse_aperyPolynomial_const_eq_sq, show (↑((2 * n).choose n) : ℤ) = c from rfl,
      hv, mul_pow]
  · rw [Int.cast_pow]
    exact ZMod.pow_card_sub_one_eq_one hvunit

private theorem irreducible_map_of_ternary_edge {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]
    (ρ : R →+* ZMod 3) {t u : R} (ht : t ≠ 0) (hker : ∀ x, ρ x = 0 ↔ t ∣ x)
    (hu : ρ u = 1) {F : R[X]} (hF : F.Monic) (hpos : 0 < F.natDegree)
    (hdiv : ∀ i < F.natDegree, t ^ 2 ∣ F.coeff i) (hconst : F.coeff 0 = t ^ 2 * u) :
    Irreducible (F.map (algebraMap R K)) := by
  refine ⟨fun h => ?_, fun G H hfact => ?_⟩
  · have hz := natDegree_eq_zero_of_isUnit h
    rw [hF.natDegree_map] at hz
    omega
  · by_contra! hh
    have hmonic := hF.map (algebraMap R K)
    have ha := natDegree_pos_of_not_isUnit_of_dvd_monic hmonic hh.1 ⟨H, hfact⟩
    have hb := natDegree_pos_of_not_isUnit_of_dvd_monic hmonic hh.2 ⟨G, hfact.trans (mul_comm G H)⟩
    obtain ⟨A, B, hA, hB, hprod, hdegA, hdegB⟩ := monic_factors_of_fraction_field_factorization hF hfact
    obtain ⟨_, hresidue⟩ := monic_factor_edge ρ ht hker (hu.trans_ne one_ne_zero) hF hA hB
      hprod hdiv hconst (hdegA ▸ ha) (hdegB ▸ hb)
    exact (by decide : (1 : ZMod 3) ≠ -1) (hu.symm.trans hresidue)

theorem irreducible_reverse_aperyPolynomial_two_mul_three_pow (k : ℕ) :
    Irreducible ((aperyPolynomial (2 * 3 ^ k)).reverse.map (Int.castRingHom ℚ)) := by
  let F := (aperyPolynomial (2 * 3 ^ k)).reverse
  have hdeg : F.natDegree = 2 * 3 ^ k := natDegree_reverse_aperyPolynomial _
  obtain ⟨u, hu, hunit⟩ := reverse_aperyPolynomial_two_mul_three_pow_const_unit k
  exact irreducible_map_of_ternary_edge (Int.castRingHom (ZMod 3)) (by decide)
    (fun x => ZMod.intCast_zmod_eq_zero_iff_dvd x 3) hunit
    (monic_reverse_aperyPolynomial _) (by rw [hdeg]; positivity)
    (fun _ hi => nine_dvd_reverse_aperyPolynomial_two_mul_three_pow_coeff (hdeg ▸ hi)) hu

private theorem aperyPolynomial_reverse_factorization {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {G H : K[X]} (hfact : (aperyPolynomial n).map (Int.castRingHom K) = G * H) :
    (aperyPolynomial n).reverse.map (Int.castRingHom K) = G.reverse * H.reverse ∧
      G.reverse.natDegree = G.natDegree ∧ H.reverse.natDegree = H.natDegree := by
  have hrev : ((aperyPolynomial n).map (Int.castRingHom K)).reverse =
      (aperyPolynomial n).reverse.map (Int.castRingHom K) := by
    have hinj : Function.Injective (Int.castRingHom K) := Int.cast_injective
    simp only [reverse, natDegree_map_eq_of_injective hinj, reflect_map]
  have hconst : G.coeff 0 * H.coeff 0 = 1 := by
    rw [← mul_coeff_zero, ← hfact, coeff_map, coeff_aperyPolynomial_zero, map_one]
  obtain ⟨hG, hH⟩ := mul_ne_zero_iff.mp (hconst.trans_ne one_ne_zero)
  exact ⟨by rw [← hrev, hfact, reverse_mul_of_domain],
    by rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr hG), Nat.sub_zero],
    by rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr hH), Nat.sub_zero]⟩

private theorem irreducible_aperyPolynomial_of_reverse {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) (h : Irreducible ((aperyPolynomial n).reverse.map (Int.castRingHom K))) :
    Irreducible ((aperyPolynomial n).map (Int.castRingHom K)) := by
  let P := (aperyPolynomial n).map (Int.castRingHom K)
  have hconst : P.coeff 0 = 1 := by simp [P, coeff_aperyPolynomial_zero]
  refine ⟨fun hu => ?_, fun G H hfact => ?_⟩
  · have hz := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_aperyPolynomial] at hz
    omega
  · obtain ⟨hrev, hdegG, hdegH⟩ := aperyPolynomial_reverse_factorization hfact
    have hprod : G.coeff 0 * H.coeff 0 = 1 := by rw [← mul_coeff_zero, ← hfact]; exact hconst
    obtain ⟨hG, hH⟩ := mul_ne_zero_iff.mp (hprod.trans_ne one_ne_zero)
    apply (h.isUnit_or_isUnit hrev).imp
    · intro hu
      rw [eq_C_of_natDegree_eq_zero (hdegG.symm.trans (natDegree_eq_zero_of_isUnit hu))]
      exact isUnit_C.mpr hG.isUnit
    · intro hu
      rw [eq_C_of_natDegree_eq_zero (hdegH.symm.trans (natDegree_eq_zero_of_isUnit hu))]
      exact isUnit_C.mpr hH.isUnit

theorem irreducible_aperyPolynomial_two_mul_three_pow (k : ℕ) :
    Irreducible ((aperyPolynomial (2 * 3 ^ k)).map (Int.castRingHom ℚ)) :=
  irreducible_aperyPolynomial_of_reverse (by positivity) (irreducible_reverse_aperyPolynomial_two_mul_three_pow k)

end PolynomialTernaryGeneralReduction

namespace ShiftedEisenstein

/-- A primitive integer polynomial of positive degree is irreducible over ℚ if its reduction
is a nonzero scalar times a full-degree power of `X - C r` and its value at `r` is not
divisible by the square of the reduction prime. -/
theorem irreducible_map_of_shifted_power {F : ℤ[X]} {p n : ℕ} {r : ℤ} {l : ZMod p}
    (hp : p.Prime) (hn : 0 < n) (hdegree : F.natDegree = n) (hprimitive : F.IsPrimitive)
    (hl : l ≠ 0)
    (hmod : F.map (Int.castRingHom (ZMod p)) = C l * (X - C (r : ZMod p)) ^ n)
    (hsquare : ¬ (p : ℤ) ^ 2 ∣ F.eval r) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  let G := F.comp (X + C r)
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP : P.IsPrime := by
    apply (Ideal.span_singleton_prime (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)).2
    exact Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  have hGdegree : G.natDegree = n := by
    change (F.comp (X + C r)).natDegree = n
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hdegree]
  have hGprimitive : G.IsPrimitive := by
    intro a ha
    apply hprimitive a
    simpa using (dvd_comp_X_add_C_iff (C a) F r).mp ha
  have hGmod : G.map (Int.castRingHom (ZMod p)) = C l * X ^ n := by
    dsimp only [G]
    rw [Polynomial.map_comp, hmod]
    simp [mul_comp, pow_comp, sub_comp]
  have hmem (a : ℤ) : a ∈ P ↔ (a : ZMod p) = 0 :=
    Ideal.mem_span_singleton.trans (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm
  have hlead : G.leadingCoeff ∉ P := by
    rw [hmem, leadingCoeff, hGdegree]
    have hc : (G.coeff n : ZMod p) = l := by
      simpa [coeff_map, coeff_C_mul, coeff_X_pow] using
        congrArg (fun f : (ZMod p)[X] => f.coeff n) hGmod
    exact hc.symm ▸ hl
  have hcoeff (i : ℕ) (hi : (i : WithBot ℕ) < G.degree) : G.coeff i ∈ P := by
    have hin : i < n := by simpa only [hGdegree] using coe_lt_degree.mp hi
    rw [hmem]
    have hc := congrArg (fun f : (ZMod p)[X] => f.coeff i) hGmod
    simpa [coeff_map, coeff_C_mul, coeff_X_pow, hin.ne, hin.ne.symm] using hc
  have hconst : G.coeff 0 ∉ P ^ 2 := by
    simpa [P, Ideal.span_singleton_pow, Ideal.mem_span_singleton, G,
      coeff_zero_eq_eval_zero, eval_comp] using hsquare
  have hpos : 0 < G.degree := natDegree_pos_iff_degree_pos.mp (hGdegree.symm ▸ hn)
  have hG : Irreducible G :=
    irreducible_of_eisenstein_criterion hP hlead hcoeff hpos hconst hGprimitive
  have hF : Irreducible F :=
    (MulEquiv.irreducible_iff (algEquivAevalXAddC r).toRingEquiv.toMulEquiv).mp hG
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprimitive).mp hF

end ShiftedEisenstein

/- In degree four times a power of three the shift by −1 is Eisenstein.
Tripling the index preserves the value at −1 modulo nine. -/

namespace A005259

/-- Every base-three digit of `n` is zero or one. -/
private def HasBinaryTernaryDigits (n : ℕ) : Prop := ∀ j : ℕ, n / 3 ^ j % 3 ≤ 1

theorem HasBinaryTernaryDigits.div_three {n : ℕ} (h : HasBinaryTernaryDigits n) :
    HasBinaryTernaryDigits (n / 3) := by
  intro j
  simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (j + 1)

private theorem map_aperyPolynomial_mod_three_of_le_one {n : ℕ} (hn : n ≤ 1) :
    (aperyPolynomial n).map (Int.castRingHom (ZMod 3)) = (1 + X) ^ n := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · simp [aperyPolynomial]
  · have hfour : (4 : ZMod 3) = 1 := by decide
    simp [aperyPolynomial, Finset.sum_range_succ, hfour, monomial_one_one_eq_X]

theorem map_aperyPolynomial_mod_three {n : ℕ} (h : HasBinaryTernaryDigits n) :
    (aperyPolynomial n).map (Int.castRingHom (ZMod 3)) = (1 + X) ^ n := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact map_aperyPolynomial_mod_three_of_le_one (by decide)
    have hdigit : n % 3 ≤ 1 := by simpa using h 0
    have hfrobenius : expand (ZMod 3) 3 (1 + X) = (1 + X) ^ 3 := by
      rw [map_add, map_one, expand_X, add_pow_char _ _ 3, one_pow]
    rw [PolynomialLucasDigits.map_aperyPolynomial_step,
      map_aperyPolynomial_mod_three_of_le_one hdigit,
      ih (n / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) h.div_three,
      map_pow, hfrobenius, ← pow_mul, ← pow_add, Nat.mod_add_div]

theorem irreducible_aperyPolynomial_of_ternary {n : ℕ} (hn : 0 < n)
    (h : HasBinaryTernaryDigits n) (hvalue : ¬ (9 : ℤ) ∣ (aperyPolynomial n).eval (-1)) :
    Irreducible ((aperyPolynomial n).map (Int.castRingHom ℚ)) := by
  apply ShiftedEisenstein.irreducible_map_of_shifted_power (p := 3) (r := -1) (l := 1)
    (by decide) hn (natDegree_aperyPolynomial n)
    (isPrimitive_iff_content_eq_one.mpr (content_aperyPolynomial n)) (by decide)
  · simpa [add_comm] using map_aperyPolynomial_mod_three h
  · exact hvalue

theorem eval_aperyPolynomial_four_neg_one : (aperyPolynomial 4).eval (-1) = -6999 := by
  norm_num [aperyPolynomial, eval_finsetSum, Finset.sum_range_succ, Nat.choose]

theorem hasBinaryTernaryDigits_four : HasBinaryTernaryDigits 4 := by
  intro j
  rcases j with _ | _ | j
  · decide
  · decide
  · have hj : 3 ^ 2 ≤ 3 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (show 4 < 3 ^ (j + 2) from lt_of_lt_of_le (by decide) hj)]
    decide

private def block (m : ℕ) : ℕ := ∏ i ∈ range m, (3 * i + 1) * (3 * i + 2)

private theorem block_succ (m : ℕ) : block (m + 1) = block m * ((3 * m + 1) * (3 * m + 2)) :=
  prod_range_succ _ _

private theorem factorial_three_mul (m : ℕ) :
    (3 * m).factorial = 3 ^ m * m.factorial * block m := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega]
    rw [Nat.factorial_succ, Nat.factorial_succ (3 * m + 1), Nat.factorial_succ (3 * m), ih,
      pow_succ, Nat.factorial_succ m, block_succ]
    ring

private theorem nine_zero : (9 : ZMod 9) = 0 := by decide

private theorem pair_mod_nine (x : ZMod 9) : (3 * x + 1) * (3 * x + 2) = 2 := by
  calc
    _ = 2 + 9 * (x ^ 2 + x) := by ring
    _ = _ := by rw [nine_zero, zero_mul, add_zero]

private theorem cast_block (m : ℕ) : (block m : ZMod 9) = 2 ^ m := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    rw [block_succ]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, ih, pair_mod_nine,
      pow_succ]

private theorem choose_three_zero {m k : ℕ} (hk : k ≤ m) :
    ((3 * m).choose (3 * k) : ZMod 9) = m.choose k := by
  have hkm : k + (m - k) = m := Nat.add_sub_of_le hk
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left 3 hk)
  rw [← Nat.mul_sub, factorial_three_mul, factorial_three_mul, factorial_three_mul] at h
  have he : (3 * m).choose (3 * k) * (block k * block (m - k)) = m.choose k * block m := by
    apply Nat.eq_of_mul_eq_mul_left (n := 3 ^ m * k.factorial * (m - k).factorial) (by positivity)
    calc
      _ = (3 * m).choose (3 * k) * (3 ^ k * k.factorial * block k) *
          (3 ^ (m - k) * (m - k).factorial * block (m - k)) := by
        conv_lhs => rw [← hkm, pow_add, hkm]
        ring
      _ = 3 ^ m * m.factorial * block m := h
      _ = _ := by rw [← Nat.choose_mul_factorial_mul_factorial hk]; ring
  have hc := congrArg (fun x : ℕ => (x : ZMod 9)) he
  simp only [Nat.cast_mul, cast_block, ← pow_add, hkm] at hc
  exact (((ZMod.isUnit_iff_coprime 2 9).2 (by decide)).pow m).mul_right_cancel hc

private def signedTerm (n k : ℕ) : ZMod 9 :=
  (-1) ^ k * ((n.choose k : ZMod 9) * ((n + k).choose k : ZMod 9)) ^ 2

private noncomputable def evalNine (n : ℕ) : ZMod 9 := ((aperyPolynomial n).eval (-1) : ℤ)

private theorem signedTerm_zero_of_low_digit {m k a b : ℕ} (ha : a < 3) (hb : b < 3)
    (hab : a < b) : signedTerm (3 * m + a) (3 * k + b) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 3 * m + a) (k := 3 * k + b) (p := 3)
  rw [show (3 * m + a) % 3 = a by omega, show (3 * k + b) % 3 = b by omega,
    Nat.choose_eq_zero_of_lt hab, zero_mul] at h
  obtain ⟨c, hc⟩ := Nat.modEq_zero_iff_dvd.mp h
  simp only [signedTerm, hc, Nat.cast_mul, Nat.cast_ofNat, mul_pow,
    show (3 : ZMod 9) ^ 2 = 0 by decide, zero_mul, mul_zero]

private theorem signedTerm_three_zero_zero {m k : ℕ} (hk : k ≤ m) :
    signedTerm (3 * m) (3 * k) = signedTerm m k := by
  rw [signedTerm, show 3 * m + 3 * k = 3 * (m + k) by omega, choose_three_zero hk,
    choose_three_zero (Nat.le_add_left _ _), pow_mul, show (-1 : ZMod 9) ^ 3 = -1 by decide]
  rfl

private theorem sum_range_three_mul {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    ∑ i ∈ range (3 * m), f i = ∑ k ∈ range m, (f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 2 + 1 by omega, sum_range_succ (n := 3 * m + 2),
      sum_range_succ (n := 3 * m + 1), sum_range_succ (n := 3 * m), ih, sum_range_succ (n := m)]
    simp only [add_assoc]

private theorem evalNine_sum (n : ℕ) : evalNine n = ∑ k ∈ range (n + 1), signedTerm n k := by
  simp only [evalNine, aperyPolynomial, eval_finsetSum, eval_monomial, Int.cast_sum,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_pow, signedTerm]
  apply sum_congr rfl
  intro k _
  ring

private theorem evalNine_blocks (m : ℕ) {a : ℕ} (ha : a ≤ 2) :
    evalNine (3 * m + a) = ∑ k ∈ range (m + 1),
      (signedTerm (3 * m + a) (3 * k) + signedTerm (3 * m + a) (3 * k + 1) +
        signedTerm (3 * m + a) (3 * k + 2)) := by
  rw [evalNine_sum, ← sum_range_three_mul]
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  rw [mem_range, not_lt] at hi
  simp [signedTerm, Nat.choose_eq_zero_of_lt (show 3 * m + a < i by omega)]

private theorem evalNine_three_mul (m : ℕ) : evalNine (3 * m) = evalNine m := by
  have h := evalNine_blocks m (a := 0) (by decide)
  simp only [Nat.add_zero] at h
  rw [h, evalNine_sum]
  apply sum_congr rfl
  intro k hk
  have h₁ := signedTerm_zero_of_low_digit (m := m) (k := k) (a := 0) (b := 1)
    (by decide) (by decide) (by decide)
  have h₂ := signedTerm_zero_of_low_digit (m := m) (k := k) (a := 0) (b := 2)
    (by decide) (by decide) (by decide)
  simp only [Nat.add_zero] at h₁ h₂
  rw [h₁, h₂, add_zero, add_zero, signedTerm_three_zero_zero (Nat.le_of_lt_succ (mem_range.mp hk))]

private theorem hasBinaryTernaryDigits_mul_three {n : ℕ} (h : HasBinaryTernaryDigits n) :
    HasBinaryTernaryDigits (3 * n) := by
  intro j
  cases j with
  | zero => simp
  | succ j => simpa [pow_succ', ← Nat.div_div_eq_div_mul] using h j

theorem irreducible_aperyPolynomial_four_mul_three_pow (j : ℕ) :
    Irreducible ((aperyPolynomial (4 * 3 ^ j)).map (Int.castRingHom ℚ)) := by
  have hdigits : HasBinaryTernaryDigits (4 * 3 ^ j) := by
    induction j with
    | zero => simpa using hasBinaryTernaryDigits_four
    | succ j ih =>
      simpa only [pow_succ', Nat.mul_left_comm 4 3] using hasBinaryTernaryDigits_mul_three ih
  have hpos : 0 < 4 * (3 : ℕ) ^ j := by positivity
  apply irreducible_aperyPolynomial_of_ternary hpos hdigits
  have he : evalNine (4 * 3 ^ j) = 3 := by
    clear hdigits hpos
    induction j with
    | zero =>
      rw [pow_zero, mul_one, evalNine, eval_aperyPolynomial_four_neg_one]
      decide
    | succ j ih => rw [pow_succ', Nat.mul_left_comm 4 3, evalNine_three_mul, ih]
  intro h
  exact (by decide : (3 : ZMod 9) ≠ 0) (he.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr h))

end A005259

theorem twice_three_pow (k : ℕ) : Irreducible (aperyPoly (2 * 3 ^ k)) := by
  rw [← map_aperyPolynomial_rat]
  exact PolynomialTernaryGeneralReduction.irreducible_aperyPolynomial_two_mul_three_pow k

theorem four_times_three_pow (k : ℕ) : Irreducible (aperyPoly (4 * 3 ^ k)) := by
  rw [← map_aperyPolynomial_rat]
  exact irreducible_aperyPolynomial_four_mul_three_pow k

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ 3 ∣ n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    Irreducible (aperyPoly n)

def H2 : Prop :=
  ∀ m k : ℕ, 5 ≤ m → ¬ 3 ∣ m → Irreducible (aperyPoly (m * 3 ^ (k + 1)))

theorem main : H1 → H2 → OMA.R_oeis_a005259_R2.H3 := by
  intro h₁ h₂ n hn hmixed
  by_cases hd : 3 ∣ n
  · obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 3 (by decide)
    rw [mul_comm] at he
    cases e with
    | zero => simp [he, hm] at hd
    | succ k =>
      rw [he]
      by_cases h : 5 ≤ m
      · exact h₂ m k h hm
      have hne : m ≠ 1 := by
        intro h1
        exact hmixed 3 k Nat.prime_three (by simpa [h1] using he)
      rcases (show m = 2 ∨ m = 4 by omega) with rfl | rfl
      · exact twice_three_pow _
      · exact four_times_three_pow _
  · exact h₁ n hn hd hmixed

end OMA.R_oeis_a005259_R2_H3_R3
