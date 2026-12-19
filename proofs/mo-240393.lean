import OMAStatements.S_mo_240393

open scoped BigOperators DirectSum

namespace MO240393Proof

open OMA.S_mo_240393

noncomputable section

/-! ## Part 1: Generic quantum binomials over `LaurentPolynomial ℤ` -/

abbrev LP := LaurentPolynomial ℤ

private def T (n : ℤ) : LP := LaurentPolynomial.T n

private lemma T_zero_eq : T 0 = 1 := LaurentPolynomial.T_zero

private lemma T_mul (a b : ℤ) : T a * T b = T (a + b) := (LaurentPolynomial.T_add a b).symm

private def qIntNat : ℕ → LP
  | 0 => 0
  | n + 1 => T (n : ℤ) + T (-1) * qIntNat n

private def qInt (m : ℤ) : LP :=
  if 0 ≤ m then qIntNat m.toNat else -qIntNat (-m).toNat

private lemma qInt_ofNat (n : ℕ) : qInt (n : ℤ) = qIntNat n := by
  simp [qInt]

private lemma qInt_neg (m : ℤ) : qInt (-m) = -qInt m := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have h1 : 0 ≤ -m := by omega
    have h2 : ¬ (0 ≤ m) := by omega
    simp only [qInt, h1, h2, ↓reduceIte, neg_neg]
  · simp [qInt, qIntNat]
  · have h1 : ¬ (0 ≤ -m) := by omega
    have h2 : 0 ≤ m := by omega
    simp only [qInt, h1, h2, ↓reduceIte, neg_neg]

private lemma qIntNat_mul (n : ℕ) : (T 1 - T (-1)) * qIntNat n = T (n : ℤ) - T (-(n : ℤ)) := by
  induction n with
  | zero => simp [qIntNat]
  | succ n ih =>
    simp only [qIntNat, mul_add]
    have h1 : (T 1 - T (-1)) * (T (-1) * qIntNat n) = T (-1) * ((T 1 - T (-1)) * qIntNat n) := by
      ring
    rw [h1, ih]
    simp only [sub_mul, mul_sub, T_mul]
    have e1 : (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : (-1 : ℤ) + (n : ℤ) = (n : ℤ) - 1 := by ring
    have e3 : (-1 : ℤ) + (-(n : ℤ)) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e3]
    ring

private lemma qInt_mul (m : ℤ) : (T 1 - T (-1)) * qInt m = T m - T (-m) := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    rw [qInt_ofNat, qIntNat_mul]
  · have hneg : 0 ≤ -m := by omega
    have h := qIntNat_mul (-m).toNat
    have hcast : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg hneg
    rw [hcast, neg_neg] at h
    simp only [qInt, hm, ↓reduceIte, mul_neg, h, neg_sub]

private lemma T1_sub_Tm1_ne_zero : T 1 - T (-1) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : LP ↦ p.coeff 1) h
  simp [T] at hc

private lemma qInt_ne_zero {m : ℤ} (hm : m ≠ 0) : qInt m ≠ 0 := by
  intro h
  have h1 := qInt_mul m
  rw [h, mul_zero] at h1
  have h2 : T m = T (-m) := sub_eq_zero.mp h1.symm
  have hc := congrArg (fun p : LP ↦ p.coeff m) h2
  simp [T] at hc
  omega

private lemma qInt_eq_of_mul {x y : LP} (h : (T 1 - T (-1)) * x = (T 1 - T (-1)) * y) : x = y :=
  mul_left_cancel₀ T1_sub_Tm1_ne_zero h

private lemma qInt_eq_of_mul_sq {x y : LP}
    (h : (T 1 - T (-1)) * ((T 1 - T (-1)) * x) = (T 1 - T (-1)) * ((T 1 - T (-1)) * y)) :
    x = y :=
  qInt_eq_of_mul (qInt_eq_of_mul h)

private def qFact (r : ℕ) : LP :=
  ∏ j ∈ Finset.range r, qInt ((j : ℤ) + 1)

private lemma qFact_succ (r : ℕ) : qFact (r + 1) = qFact r * qInt ((r : ℤ) + 1) := by
  simp [qFact, Finset.prod_range_succ]

private lemma qFact_ne_zero (r : ℕ) : qFact r ≠ 0 := by
  unfold qFact
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact qInt_ne_zero (by omega)

private def qBinomNatLP : ℕ → ℕ → LP
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 =>
    T (-(r + 1 : ℤ)) * qBinomNatLP n (r + 1) +
      T ((n : ℤ) - (r : ℤ)) * qBinomNatLP n r

private def qBinomLP (m : ℤ) (r : ℕ) : LP :=
  if 0 ≤ m then
    qBinomNatLP m.toNat r
  else
    (-1 : LP) ^ r * qBinomNatLP ((-m).toNat + r - 1) r

private lemma qBinomNatLP_zero (n : ℕ) : qBinomNatLP n 0 = 1 := by
  cases n <;> rfl

private lemma qBinomLP_zero (m : ℤ) : qBinomLP m 0 = 1 := by
  unfold qBinomLP
  split_ifs <;> simp [qBinomNatLP_zero]

private lemma qPascal_scalar (n r : ℕ) :
    T (-(r + 1 : ℤ)) * qInt ((n : ℤ) - (r : ℤ)) +
      T ((n : ℤ) - (r : ℤ)) * qInt ((r : ℤ) + 1) = qInt ((n : ℤ) + 1) := by
  apply qInt_eq_of_mul
  have h1 : (T 1 - T (-1)) * (T (-(r + 1 : ℤ)) * qInt ((n : ℤ) - (r : ℤ)) +
      T ((n : ℤ) - (r : ℤ)) * qInt ((r : ℤ) + 1)) =
      T (-(r + 1 : ℤ)) * ((T 1 - T (-1)) * qInt ((n : ℤ) - (r : ℤ))) +
      T ((n : ℤ) - (r : ℤ)) * ((T 1 - T (-1)) * qInt ((r : ℤ) + 1)) := by ring
  rw [h1, qInt_mul, qInt_mul, qInt_mul]
  simp only [mul_sub, T_mul]
  have e1 : -(r + 1 : ℤ) + ((n : ℤ) - (r : ℤ)) = (n : ℤ) - (r : ℤ) + -((r : ℤ) + 1) := by ring
  have e2 : -(r + 1 : ℤ) + -((n : ℤ) - (r : ℤ)) = -((n : ℤ) + 1) := by ring
  have e3 : (n : ℤ) - (r : ℤ) + ((r : ℤ) + 1) = (n : ℤ) + 1 := by ring
  rw [e1, e2, e3]
  ring

private lemma qFact_mul_qBinomNatLP (n r : ℕ) :
    qFact r * qBinomNatLP n r = ∏ j ∈ Finset.range r, qInt ((n : ℤ) - (j : ℤ)) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [qFact, qBinomNatLP]
    | succ r =>
      simp only [qBinomNatLP, mul_zero]
      symm
      apply Finset.prod_eq_zero (i := 0) (by simp)
      simp [qInt, qIntNat]
  | succ n ih =>
    cases r with
    | zero => simp [qFact, qBinomNatLP]
    | succ r =>
      simp only [qBinomNatLP, mul_add]
      have hA : qFact (r + 1) * (T (-(r + 1 : ℤ)) * qBinomNatLP n (r + 1)) =
          T (-(r + 1 : ℤ)) * (qFact (r + 1) * qBinomNatLP n (r + 1)) := by ring
      have hB : qFact (r + 1) * (T ((n : ℤ) - (r : ℤ)) * qBinomNatLP n r) =
          T ((n : ℤ) - (r : ℤ)) * qInt ((r : ℤ) + 1) * (qFact r * qBinomNatLP n r) := by
        rw [qFact_succ]; ring
      rw [hA, hB, ih (r + 1), ih r, Finset.prod_range_succ]
      have hfactor :
          T (-(r + 1 : ℤ)) * ((∏ x ∈ Finset.range r, qInt ((n : ℤ) - (x : ℤ))) *
            qInt ((n : ℤ) - (r : ℤ))) +
          T ((n : ℤ) - (r : ℤ)) * qInt ((r : ℤ) + 1) *
            (∏ x ∈ Finset.range r, qInt ((n : ℤ) - (x : ℤ))) =
          (T (-(r + 1 : ℤ)) * qInt ((n : ℤ) - (r : ℤ)) +
            T ((n : ℤ) - (r : ℤ)) * qInt ((r : ℤ) + 1)) *
            (∏ x ∈ Finset.range r, qInt ((n : ℤ) - (x : ℤ))) := by ring
      rw [hfactor, qPascal_scalar, Finset.prod_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub,
        mul_comm]

private lemma qFact_mul_qBinomLP (m : ℤ) (r : ℕ) :
    qFact r * qBinomLP m r = ∏ j ∈ Finset.range r, qInt (m - (j : ℤ)) := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    simpa [qBinomLP] using qFact_mul_qBinomNatLP m r
  · simp only [qBinomLP, hm, ↓reduceIte]
    have hmul : qFact r * ((-1 : LP) ^ r * qBinomNatLP ((-m).toNat + r - 1) r) =
        (-1 : LP) ^ r * (qFact r * qBinomNatLP ((-m).toNat + r - 1) r) := by ring
    rw [hmul, qFact_mul_qBinomNatLP]
    cases r with
    | zero => simp
    | succ r =>
      have hcast : ((((-m).toNat + (r + 1) - 1 : ℕ) : ℤ)) = -m + (r : ℤ) := by omega
      rw [hcast]
      have hprod : ∏ j ∈ Finset.range (r + 1), qInt (m - (j : ℤ)) =
          ∏ j ∈ Finset.range (r + 1), (-1 : LP) * qInt (-m + (j : ℤ)) := by
        apply Finset.prod_congr rfl
        intro j _
        have : m - (j : ℤ) = -(-m + (j : ℤ)) := by ring
        rw [this, qInt_neg]
        ring
      rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      rw [← Finset.prod_range_reflect (fun j ↦ qInt (-m + (j : ℤ))) (r + 1)]
      apply Finset.prod_congr rfl
      intro j hj
      have hj' : j < r + 1 := Finset.mem_range.mp hj
      congr 1
      omega

private lemma qBinomLP_symm (r s : ℕ) :
    qBinomLP ((r + s : ℕ) : ℤ) r = qBinomLP ((r + s : ℕ) : ℤ) s := by
  apply mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero r) (qFact_ne_zero s))
  have h1 : qFact r * qFact s * qBinomLP ((r + s : ℕ) : ℤ) r =
      qFact s * (qFact r * qBinomLP ((r + s : ℕ) : ℤ) r) := by ring
  have h2 : qFact r * qFact s * qBinomLP ((r + s : ℕ) : ℤ) s =
      qFact r * (qFact s * qBinomLP ((r + s : ℕ) : ℤ) s) := by ring
  rw [h1, h2, qFact_mul_qBinomLP, qFact_mul_qBinomLP]
  have hf (a b : ℕ) :
      qFact b * ∏ j ∈ Finset.range a, qInt (((a + b : ℕ) : ℤ) - (j : ℤ)) = qFact (a + b) := by
    rw [show qFact (a + b) = ∏ j ∈ Finset.range (b + a), qInt ((j : ℤ) + 1) by
      rw [add_comm]; rfl]
    rw [Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect (fun j ↦ qInt (((b + j : ℕ) : ℤ) + 1)) a]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j < a := Finset.mem_range.mp hj
    congr 1
    omega
  rw [hf r s]
  have hf2 := hf s r
  rw [add_comm s r] at hf2
  exact hf2.symm

private lemma qBinomLP_mul_diag (a b c : ℕ) :
    qBinomLP ((a + b : ℕ) : ℤ) b * qBinomLP ((a + b + c : ℕ) : ℤ) c =
      qBinomLP ((b + c : ℕ) : ℤ) c * qBinomLP ((a + b + c : ℕ) : ℤ) (b + c) := by
  apply mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero b) (qFact_ne_zero c))
  have hL : qFact b * qFact c * (qBinomLP ((a + b : ℕ) : ℤ) b * qBinomLP ((a + b + c : ℕ) : ℤ) c) =
      (qFact c * qBinomLP ((a + b + c : ℕ) : ℤ) c) * (qFact b * qBinomLP ((a + b : ℕ) : ℤ) b) := by
    ring
  rw [hL, qFact_mul_qBinomLP, qFact_mul_qBinomLP]
  have hcomb :
      (∏ j ∈ Finset.range c, qInt (((a + b + c : ℕ) : ℤ) - (j : ℤ))) *
        (∏ j ∈ Finset.range b, qInt (((a + b : ℕ) : ℤ) - (j : ℤ))) =
      ∏ j ∈ Finset.range (c + b), qInt (((a + b + c : ℕ) : ℤ) - (j : ℤ)) := by
    rw [Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    push_cast
    ring
  rw [hcomb, add_comm c b]
  have hfact : qFact b * qFact c * qBinomLP ((b + c : ℕ) : ℤ) c = qFact (b + c) := by
    have h1 : qFact b * qFact c * qBinomLP ((b + c : ℕ) : ℤ) c =
        qFact b * (qFact c * qBinomLP ((b + c : ℕ) : ℤ) c) := by ring
    rw [h1, qFact_mul_qBinomLP]
    unfold qFact
    rw [Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect (fun j ↦ qInt (((b + j : ℕ) : ℤ) + 1)) c]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j < c := Finset.mem_range.mp hj
    congr 1
    omega
  calc
    ∏ j ∈ Finset.range (b + c), qInt (((a + b + c : ℕ) : ℤ) - (j : ℤ))
        = qFact (b + c) * qBinomLP ((a + b + c : ℕ) : ℤ) (b + c) := (qFact_mul_qBinomLP _ _).symm
    _ = (qFact b * qFact c * qBinomLP ((b + c : ℕ) : ℤ) c) *
          qBinomLP ((a + b + c : ℕ) : ℤ) (b + c) := by rw [hfact]
    _ = qFact b * qFact c * (qBinomLP ((b + c : ℕ) : ℤ) c *
          qBinomLP ((a + b + c : ℕ) : ℤ) (b + c)) := by ring

private lemma qBinomLP_one (m : ℤ) : qBinomLP m 1 = qInt m := by
  have h := qFact_mul_qBinomLP m 1
  have hf : qFact 1 = 1 := by simp [qFact, qInt, qIntNat, T_zero_eq]
  rw [hf, one_mul] at h
  simpa using h

/-! ## Part 2: Generic Weyl module over `LP` and Lusztig relations -/

private def weylELP (N r : ℕ) : (Fin (N + 1) → LP) →ₗ[LP] (Fin (N + 1) → LP) where
  toFun v i :=
    if h : i.1 + r ≤ N then
      qBinomLP (((N - i.1 : ℕ) : ℤ)) r * v ⟨i.1 + r, by omega⟩
    else 0
  map_add' u v := by
    funext i; by_cases h : i.1 + r ≤ N <;> simp [h, mul_add]
  map_smul' c v := by
    funext i; by_cases h : i.1 + r ≤ N <;> simp [h, mul_left_comm]

private def weylFLP (N s : ℕ) : (Fin (N + 1) → LP) →ₗ[LP] (Fin (N + 1) → LP) where
  toFun v i :=
    if h : s ≤ i.1 then
      qBinomLP (i.1 : ℤ) s * v ⟨i.1 - s, by omega⟩
    else 0
  map_add' u v := by
    funext i; by_cases h : s ≤ i.1 <;> simp [h, mul_add]
  map_smul' c v := by
    funext i; by_cases h : s ≤ i.1 <;> simp [h, mul_left_comm]

private lemma weylELP_zero (N : ℕ) : weylELP N 0 = LinearMap.id := by
  apply LinearMap.ext; intro v; funext i
  have hi : i.1 ≤ N := by omega
  simp [weylELP, hi, qBinomLP_zero]

private lemma weylFLP_zero (N : ℕ) : weylFLP N 0 = LinearMap.id := by
  apply LinearMap.ext; intro v; funext i
  simp [weylFLP, qBinomLP_zero]

private lemma weylELP_mul (N r s : ℕ) :
    (weylELP N r).comp (weylELP N s) = qBinomLP ((r + s : ℕ) : ℤ) r • weylELP N (r + s) := by
  apply LinearMap.ext; intro v; funext i
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, weylELP,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h1 : i.1 + r ≤ N
  · by_cases h2 : i.1 + r + s ≤ N
    · have h3 : i.1 + (r + s) ≤ N := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      have hidx : (⟨i.1 + r + s, by omega⟩ : Fin (N + 1)) = ⟨i.1 + (r + s), by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hidx, ← mul_assoc, ← mul_assoc]
      congr 1
      have hsub : N - (i.1 + r) = (N - (i.1 + r + s)) + s := by omega
      have hsub2 : N - i.1 = (N - (i.1 + r + s)) + s + r := by omega
      rw [hsub, hsub2, mul_comm (qBinomLP _ r), qBinomLP_mul_diag, add_comm s r]
    · have h3 : ¬ (i.1 + (r + s) ≤ N) := by omega
      simp [h1, h2, h3]
  · have h3 : ¬ (i.1 + (r + s) ≤ N) := by omega
    simp [h1, h3]

private lemma weylFLP_mul (N r s : ℕ) :
    (weylFLP N r).comp (weylFLP N s) = qBinomLP ((r + s : ℕ) : ℤ) r • weylFLP N (r + s) := by
  apply LinearMap.ext; intro v; funext i
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, weylFLP,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h1 : r ≤ i.1
  · by_cases h2 : s ≤ i.1 - r
    · have h3 : r + s ≤ i.1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      have hidx : (⟨i.1 - r - s, by omega⟩ : Fin (N + 1)) = ⟨i.1 - (r + s), by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hidx, ← mul_assoc, ← mul_assoc]
      congr 1
      set a := i.1 - (r + s)
      have hi1 : i.1 - r = a + s := by omega
      have hi2 : i.1 = a + s + r := by omega
      rw [hi1, hi2, mul_comm (qBinomLP _ r), qBinomLP_mul_diag, add_comm s r]
    · have h3 : ¬ (r + s ≤ i.1) := by omega
      simp [h1, h2, h3]
  · have h3 : ¬ (r + s ≤ i.1) := by omega
    simp [h1, h3]

private lemma weylELP_single (N r : ℕ) (k : Fin (N + 1)) :
    weylELP N r (Pi.single k (1 : LP)) =
      if h : r ≤ k.1 then
        qBinomLP (((N - k.1 + r : ℕ) : ℤ)) r • Pi.single ⟨k.1 - r, by omega⟩ (1 : LP)
      else 0 := by
  funext i
  simp only [weylELP, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hr : r ≤ k.1
  · simp only [hr, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.1 + r = k.1
    · have h1 : i.1 + r ≤ N := by omega
      have h2 : (⟨i.1 + r, by omega⟩ : Fin (N + 1)) = k := Fin.ext hi
      have h3 : i = ⟨k.1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
      have h4 : N - i.1 = N - k.1 + r := by omega
      rw [dif_pos h1, h2, h4, Pi.single_eq_same, mul_one, h3, Pi.single_eq_same, mul_one]
    · have h3 : i ≠ ⟨k.1 - r, by omega⟩ := by
        intro heq; apply hi; have h := congrArg Fin.val heq; dsimp at h; omega
      rw [Pi.single_eq_of_ne h3, mul_zero]
      split_ifs with h1
      · have h2 : (⟨i.1 + r, by omega⟩ : Fin (N + 1)) ≠ k := by
          intro heq; apply hi; exact congrArg Fin.val heq
        simp [Pi.single_eq_of_ne h2]
      · rfl
  · simp only [hr, ↓reduceDIte, Pi.zero_apply]
    split_ifs with h1
    · have h2 : (⟨i.1 + r, by omega⟩ : Fin (N + 1)) ≠ k := by
        intro heq; apply hr; have h := congrArg Fin.val heq; dsimp at h; omega
      simp [Pi.single_eq_of_ne h2]
    · rfl

private lemma weylFLP_single (N s : ℕ) (k : Fin (N + 1)) :
    weylFLP N s (Pi.single k (1 : LP)) =
      if h : k.1 + s ≤ N then
        qBinomLP (((k.1 + s : ℕ) : ℤ)) s • Pi.single ⟨k.1 + s, by omega⟩ (1 : LP)
      else 0 := by
  funext i
  simp only [weylFLP, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hs : k.1 + s ≤ N
  · simp only [hs, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.1 = k.1 + s
    · have h1 : s ≤ i.1 := by omega
      have h2 : (⟨i.1 - s, by omega⟩ : Fin (N + 1)) = k := Fin.ext (by dsimp; omega)
      have h3 : i = ⟨k.1 + s, by omega⟩ := Fin.ext hi
      rw [dif_pos h1, h2, hi, Pi.single_eq_same, mul_one, h3, Pi.single_eq_same, mul_one]
    · have h3 : i ≠ ⟨k.1 + s, by omega⟩ := by
        intro heq; apply hi; exact congrArg Fin.val heq
      rw [Pi.single_eq_of_ne h3, mul_zero]
      split_ifs with h1
      · have h2 : (⟨i.1 - s, by omega⟩ : Fin (N + 1)) ≠ k := by
          intro heq; apply hi; have h := congrArg Fin.val heq; dsimp at h; omega
        simp [Pi.single_eq_of_ne h2]
      · rfl
  · simp only [hs, ↓reduceDIte, Pi.zero_apply]
    split_ifs with h1
    · have h2 : (⟨i.1 - s, by omega⟩ : Fin (N + 1)) ≠ k := by
        intro heq; apply hs; have h := congrArg Fin.val heq; dsimp at h; omega
      simp [Pi.single_eq_of_ne h2]
    · rfl

private lemma weylEF_one_one (N : ℕ) (k : Fin (N + 1)) :
    weylELP N 1 (weylFLP N 1 (Pi.single k (1 : LP))) =
      weylFLP N 1 (weylELP N 1 (Pi.single k (1 : LP))) +
        qInt ((N : ℤ) - 2 * (k.1 : ℤ)) • Pi.single k (1 : LP) := by
  rw [weylFLP_single, weylELP_single]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst hik
    have hL : weylELP N 1
        (if h : i.1 + 1 ≤ N then
          qBinomLP ((i.1 + 1 : ℕ) : ℤ) 1 • Pi.single (⟨i.1 + 1, by omega⟩ : Fin (N + 1)) (1 : LP)
         else 0) i = qInt ((N - i.1 : ℕ) : ℤ) * qInt ((i.1 + 1 : ℕ) : ℤ) := by
      split_ifs with h
      · rw [map_smul, weylELP_single]
        have hle : 1 ≤ (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).1 := by dsimp; omega
        simp only [hle, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, qBinomLP_one]
        have hsub : N - (i.1 + 1) + 1 = N - i.1 := by omega
        simp [hsub, mul_comm]
      · have h0 : N - i.1 = 0 := by omega
        simp [h0, qInt, qIntNat]
    have hR : weylFLP N 1
        (if h : 1 ≤ i.1 then
          qBinomLP ((N - i.1 + 1 : ℕ) : ℤ) 1 • Pi.single (⟨i.1 - 1, by omega⟩ : Fin (N + 1)) (1 : LP)
         else 0) i = qInt (i.1 : ℤ) * qInt ((N - i.1 + 1 : ℕ) : ℤ) := by
      split_ifs with h
      · rw [map_smul, weylFLP_single]
        have hle : (⟨i.1 - 1, by omega⟩ : Fin (N + 1)).1 + 1 ≤ N := by dsimp; omega
        simp only [hle, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, qBinomLP_one]
        have hadd : i.1 - 1 + 1 = i.1 := by omega
        simp [hadd, mul_comm]
      · have h0 : i.1 = 0 := by omega
        simp [h0, qInt, qIntNat]
    rw [hL, hR, Pi.single_eq_same, mul_one]
    apply qInt_eq_of_mul_sq
    have eL : (T 1 - T (-1)) * ((T 1 - T (-1)) *
        (qInt ((N - i.1 : ℕ) : ℤ) * qInt ((i.1 + 1 : ℕ) : ℤ))) =
        ((T 1 - T (-1)) * qInt ((N - i.1 : ℕ) : ℤ)) *
        ((T 1 - T (-1)) * qInt ((i.1 + 1 : ℕ) : ℤ)) := by ring
    have eR : (T 1 - T (-1)) * ((T 1 - T (-1)) *
        (qInt (i.1 : ℤ) * qInt ((N - i.1 + 1 : ℕ) : ℤ) + qInt ((N : ℤ) - 2 * (i.1 : ℤ)))) =
        ((T 1 - T (-1)) * qInt (i.1 : ℤ)) * ((T 1 - T (-1)) * qInt ((N - i.1 + 1 : ℕ) : ℤ)) +
        (T 1 - T (-1)) * ((T 1 - T (-1)) * qInt ((N : ℤ) - 2 * (i.1 : ℤ))) := by ring
    rw [eL, eR, qInt_mul, qInt_mul, qInt_mul, qInt_mul, qInt_mul]
    have hNi : ((N - i.1 : ℕ) : ℤ) = (N : ℤ) - (i.1 : ℤ) := by omega
    have hNi1 : ((N - i.1 + 1 : ℕ) : ℤ) = (N : ℤ) - (i.1 : ℤ) + 1 := by omega
    have hi1 : ((i.1 + 1 : ℕ) : ℤ) = (i.1 : ℤ) + 1 := by omega
    rw [hNi, hNi1, hi1]
    simp only [sub_mul, mul_sub, T_mul]
    have a1 : (N : ℤ) - (i.1 : ℤ) + ((i.1 : ℤ) + 1) = (N : ℤ) + 1 := by ring
    have a2 : (N : ℤ) - (i.1 : ℤ) + -((i.1 : ℤ) + 1) = (N : ℤ) - 2 * (i.1 : ℤ) - 1 := by ring
    have a3 : -((N : ℤ) - (i.1 : ℤ)) + ((i.1 : ℤ) + 1) = 2 * (i.1 : ℤ) - (N : ℤ) + 1 := by ring
    have a4 : -((N : ℤ) - (i.1 : ℤ)) + -((i.1 : ℤ) + 1) = -((N : ℤ) + 1) := by ring
    have b1 : (i.1 : ℤ) + ((N : ℤ) - (i.1 : ℤ) + 1) = (N : ℤ) + 1 := by ring
    have b2 : (i.1 : ℤ) + -((N : ℤ) - (i.1 : ℤ) + 1) = 2 * (i.1 : ℤ) - (N : ℤ) - 1 := by ring
    have b3 : -(i.1 : ℤ) + ((N : ℤ) - (i.1 : ℤ) + 1) = (N : ℤ) - 2 * (i.1 : ℤ) + 1 := by ring
    have b4 : -(i.1 : ℤ) + -((N : ℤ) - (i.1 : ℤ) + 1) = -((N : ℤ) + 1) := by ring
    have c1 : (1 : ℤ) + ((N : ℤ) - 2 * (i.1 : ℤ)) = (N : ℤ) - 2 * (i.1 : ℤ) + 1 := by ring
    have c2 : (1 : ℤ) + -((N : ℤ) - 2 * (i.1 : ℤ)) = 2 * (i.1 : ℤ) - (N : ℤ) + 1 := by ring
    have c3 : (-1 : ℤ) + ((N : ℤ) - 2 * (i.1 : ℤ)) = (N : ℤ) - 2 * (i.1 : ℤ) - 1 := by ring
    have c4 : (-1 : ℤ) + -((N : ℤ) - 2 * (i.1 : ℤ)) = 2 * (i.1 : ℤ) - (N : ℤ) - 1 := by ring
    rw [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4]
    ring
  · have hL : weylELP N 1
        (if h : k.1 + 1 ≤ N then
          qBinomLP ((k.1 + 1 : ℕ) : ℤ) 1 • Pi.single (⟨k.1 + 1, by omega⟩ : Fin (N + 1)) (1 : LP)
         else 0) i = 0 := by
      split_ifs with h
      · rw [map_smul, weylELP_single]
        have hle : 1 ≤ (⟨k.1 + 1, by omega⟩ : Fin (N + 1)).1 := by dsimp; omega
        simp only [hle, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        have heq : (⟨k.1 + 1 - 1, by omega⟩ : Fin (N + 1)) = k := Fin.ext (by dsimp)
        rw [heq, Pi.single_eq_of_ne hik, mul_zero, mul_zero]
      · simp
    have hR : weylFLP N 1
        (if h : 1 ≤ k.1 then
          qBinomLP ((N - k.1 + 1 : ℕ) : ℤ) 1 • Pi.single (⟨k.1 - 1, by omega⟩ : Fin (N + 1)) (1 : LP)
         else 0) i = 0 := by
      split_ifs with h
      · rw [map_smul, weylFLP_single]
        have hle : (⟨k.1 - 1, by omega⟩ : Fin (N + 1)).1 + 1 ≤ N := by dsimp; omega
        simp only [hle, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
        have heq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (N + 1)) = k := Fin.ext (by dsimp; omega)
        rw [heq, Pi.single_eq_of_ne hik, mul_zero, mul_zero]
      · simp
    rw [hL, hR, Pi.single_eq_of_ne hik]
    simp

private lemma weylEF_r_one (N r : ℕ) (k : Fin (N + 1)) :
    weylELP N (r + 1) (weylFLP N 1 (Pi.single k (1 : LP))) =
      weylFLP N 1 (weylELP N (r + 1) (Pi.single k (1 : LP))) +
        qInt ((N : ℤ) - 2 * (k.1 : ℤ) + (r : ℤ)) • weylELP N r (Pi.single k (1 : LP)) := by
  induction r with
  | zero =>
    simpa [weylELP_zero] using weylEF_one_one N k
  | succ r ih =>
    have hmulE (m : ℕ) (v : Fin (N + 1) → LP) :
        weylELP N 1 (weylELP N m v) = qInt ((m + 1 : ℕ) : ℤ) • weylELP N (m + 1) v := by
      have h := congrArg (fun f ↦ f v) (weylELP_mul N 1 m)
      simpa [LinearMap.comp_apply, add_comm 1 m, qBinomLP_one] using h
    have hE_comm_F :
        qInt ((r + 2 : ℕ) : ℤ) • weylELP N (r + 2) (weylFLP N 1 (Pi.single k (1 : LP))) =
          qInt ((r + 2 : ℕ) : ℤ) •
            (weylFLP N 1 (weylELP N (r + 2) (Pi.single k (1 : LP))) +
              qInt ((N : ℤ) - 2 * (k.1 : ℤ) + ((r + 1 : ℕ) : ℤ)) •
                weylELP N (r + 1) (Pi.single k (1 : LP))) := by
      rw [← hmulE (r + 1), ih, map_add, map_smul, hmulE r]
      have hmid :
          weylELP N 1 (weylFLP N 1 (weylELP N (r + 1) (Pi.single k (1 : LP)))) =
            weylFLP N 1 (weylELP N 1 (weylELP N (r + 1) (Pi.single k (1 : LP)))) +
              qInt ((N : ℤ) - 2 * (k.1 : ℤ) + 2 * ((r + 1 : ℕ) : ℤ)) •
                weylELP N (r + 1) (Pi.single k (1 : LP)) := by
        rw [weylELP_single]
        split_ifs with hr
        · simp only [map_smul, smul_add, weylEF_one_one]
          congr 1
          rw [smul_comm]
          congr 2
          dsimp; omega
        · simp
      rw [hmid, hmulE (r + 1), map_smul, smul_smul, add_assoc, ← add_smul, smul_add, smul_smul]
      congr 1
      congr 1
      set m : ℤ := (N : ℤ) - 2 * (k.1 : ℤ)
      apply qInt_eq_of_mul_sq
      have eL : (T 1 - T (-1)) * ((T 1 - T (-1)) *
          (qInt (m + 2 * ((r + 1 : ℕ) : ℤ)) + qInt (m + (r : ℤ)) * qInt ((r + 1 : ℕ) : ℤ))) =
          (T 1 - T (-1)) * ((T 1 - T (-1)) * qInt (m + 2 * ((r + 1 : ℕ) : ℤ))) +
          ((T 1 - T (-1)) * qInt (m + (r : ℤ))) * ((T 1 - T (-1)) * qInt ((r + 1 : ℕ) : ℤ)) := by
        ring
      have eR : (T 1 - T (-1)) * ((T 1 - T (-1)) *
          (qInt ((r + 2 : ℕ) : ℤ) * qInt (m + ((r + 1 : ℕ) : ℤ)))) =
          ((T 1 - T (-1)) * qInt ((r + 2 : ℕ) : ℤ)) *
          ((T 1 - T (-1)) * qInt (m + ((r + 1 : ℕ) : ℤ))) := by ring
      rw [eL, eR, qInt_mul, qInt_mul, qInt_mul, qInt_mul, qInt_mul]
      simp only [sub_mul, mul_sub, T_mul]
      have p1 : (1 : ℤ) + (m + 2 * ((r + 1 : ℕ) : ℤ)) = ((r + 2 : ℕ) : ℤ) + (m + ((r + 1 : ℕ) : ℤ)) := by
        push_cast; ring
      have p2 : (1 : ℤ) + -(m + 2 * ((r + 1 : ℕ) : ℤ)) = -(m + (r : ℤ)) + -((r + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have p3 : (-1 : ℤ) + (m + 2 * ((r + 1 : ℕ) : ℤ)) = (m + (r : ℤ)) + ((r + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have p4 : (-1 : ℤ) + -(m + 2 * ((r + 1 : ℕ) : ℤ)) = -((r + 2 : ℕ) : ℤ) + -(m + ((r + 1 : ℕ) : ℤ)) := by
        push_cast; ring
      have p5 : (m + (r : ℤ)) + -((r + 1 : ℕ) : ℤ) = -((r + 2 : ℕ) : ℤ) + (m + ((r + 1 : ℕ) : ℤ)) := by
        push_cast; ring
      have p6 : -(m + (r : ℤ)) + ((r + 1 : ℕ) : ℤ) = ((r + 2 : ℕ) : ℤ) + -(m + ((r + 1 : ℕ) : ℤ)) := by
        push_cast; ring
      rw [p1, p2, p3, p4, p5, p6]
      ring
    funext i
    have hi := congrFun hE_comm_F i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ (qInt_ne_zero (by omega)) hi

private lemma qBinom_step_scalar (X : ℤ) (s t : ℕ) (hst : t ≤ s + 1) :
    qInt ((s + 1 - t : ℕ) : ℤ) * qBinomLP (X + 1) t +
      (if 1 ≤ t then qInt (X - (s : ℤ)) * qBinomLP X (t - 1) else 0) =
    qInt ((s + 1 : ℕ) : ℤ) * qBinomLP X t := by
  cases t with
  | zero =>
    simp [qBinomLP_zero]
  | succ t =>
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    apply mul_left_cancel₀ (qFact_ne_zero (t + 1))
    have hL1 : qFact (t + 1) * (qInt ((s + 1 - (t + 1) : ℕ) : ℤ) * qBinomLP (X + 1) (t + 1)) =
        qInt ((s + 1 - (t + 1) : ℕ) : ℤ) * (qFact (t + 1) * qBinomLP (X + 1) (t + 1)) := by ring
    have hL2 : qFact (t + 1) * (qInt (X - (s : ℤ)) * qBinomLP X t) =
        qInt (X - (s : ℤ)) * qInt ((t : ℤ) + 1) * (qFact t * qBinomLP X t) := by
      rw [qFact_succ]; ring
    have hR : qFact (t + 1) * (qInt ((s + 1 : ℕ) : ℤ) * qBinomLP X (t + 1)) =
        qInt ((s + 1 : ℕ) : ℤ) * (qFact (t + 1) * qBinomLP X (t + 1)) := by ring
    rw [mul_add, hL1, hL2, hR, qFact_mul_qBinomLP, qFact_mul_qBinomLP, qFact_mul_qBinomLP]
    rw [Finset.prod_range_succ' (fun j ↦ qInt (X + 1 - (j : ℤ))) t]
    rw [Finset.prod_range_succ (fun j ↦ qInt (X - (j : ℤ))) t]
    have hprod_eq :
        ∏ k ∈ Finset.range t, qInt (X + 1 - ((k + 1 : ℕ) : ℤ)) =
        ∏ k ∈ Finset.range t, qInt (X - (k : ℤ)) := by
      apply Finset.prod_congr rfl
      intro k _; congr 1; push_cast; ring
    rw [hprod_eq]
    have hfactor :
        qInt ((s + 1 - (t + 1) : ℕ) : ℤ) *
          ((∏ k ∈ Finset.range t, qInt (X - (k : ℤ))) * qInt (X + 1 - (0 : ℕ))) +
        qInt (X - (s : ℤ)) * qInt ((t : ℤ) + 1) * (∏ k ∈ Finset.range t, qInt (X - (k : ℤ))) =
        (qInt ((s + 1 - (t + 1) : ℕ) : ℤ) * qInt (X + 1) +
          qInt (X - (s : ℤ)) * qInt ((t : ℤ) + 1)) *
          (∏ k ∈ Finset.range t, qInt (X - (k : ℤ))) := by
      simp only [Nat.cast_zero, sub_zero]; ring
    have hfactorR :
        qInt ((s + 1 : ℕ) : ℤ) *
          ((∏ k ∈ Finset.range t, qInt (X - (k : ℤ))) * qInt (X - (t : ℤ))) =
        (qInt ((s + 1 : ℕ) : ℤ) * qInt (X - (t : ℤ))) *
          (∏ k ∈ Finset.range t, qInt (X - (k : ℤ))) := by ring
    rw [hfactor, hfactorR]
    congr 1
    apply qInt_eq_of_mul_sq
    have hsub : ((s + 1 - (t + 1) : ℕ) : ℤ) = (s : ℤ) - (t : ℤ) := by omega
    rw [hsub]
    have eL : (T 1 - T (-1)) * ((T 1 - T (-1)) *
        (qInt ((s : ℤ) - (t : ℤ)) * qInt (X + 1) + qInt (X - (s : ℤ)) * qInt ((t : ℤ) + 1))) =
        ((T 1 - T (-1)) * qInt ((s : ℤ) - (t : ℤ))) * ((T 1 - T (-1)) * qInt (X + 1)) +
        ((T 1 - T (-1)) * qInt (X - (s : ℤ))) * ((T 1 - T (-1)) * qInt ((t : ℤ) + 1)) := by ring
    have eR : (T 1 - T (-1)) * ((T 1 - T (-1)) *
        (qInt ((s + 1 : ℕ) : ℤ) * qInt (X - (t : ℤ)))) =
        ((T 1 - T (-1)) * qInt ((s + 1 : ℕ) : ℤ)) *
        ((T 1 - T (-1)) * qInt (X - (t : ℤ))) := by ring
    rw [eL, eR, qInt_mul, qInt_mul, qInt_mul, qInt_mul, qInt_mul, qInt_mul]
    simp only [sub_mul, mul_sub, T_mul]
    have a1 : (s : ℤ) - (t : ℤ) + (X + 1) = ((s + 1 : ℕ) : ℤ) + (X - (t : ℤ)) := by push_cast; ring
    have a2 : (s : ℤ) - (t : ℤ) + -(X + 1) = -(X - (s : ℤ)) + -((t : ℤ) + 1) := by ring
    have a3 : -((s : ℤ) - (t : ℤ)) + (X + 1) = (X - (s : ℤ)) + ((t : ℤ) + 1) := by ring
    have a4 : -((s : ℤ) - (t : ℤ)) + -(X + 1) = -((s + 1 : ℕ) : ℤ) + -(X - (t : ℤ)) := by push_cast; ring
    have a5 : (X - (s : ℤ)) + -((t : ℤ) + 1) = -((s + 1 : ℕ) : ℤ) + (X - (t : ℤ)) := by push_cast; ring
    have a6 : -(X - (s : ℤ)) + ((t : ℤ) + 1) = ((s + 1 : ℕ) : ℤ) + -(X - (t : ℤ)) := by push_cast; ring
    rw [a1, a2, a3, a4, a5, a6]
    ring

private lemma weylEF_comm_LP (N r s : ℕ) (k : Fin (N + 1)) :
    weylELP N r (weylFLP N s (Pi.single k (1 : LP))) =
      ∑ t ∈ Finset.range (min r s + 1),
        qBinomLP ((N : ℤ) - 2 * (k.1 : ℤ) + (r : ℤ) - (s : ℤ)) t •
          weylFLP N (s - t) (weylELP N (r - t) (Pi.single k (1 : LP))) := by
  induction s generalizing r with
  | zero =>
    simp [weylFLP_zero, qBinomLP_zero]
  | succ s ih =>
    cases r with
    | zero =>
      simp [weylELP_zero, qBinomLP_zero]
    | succ r =>
      have hmulF (m : ℕ) (v : Fin (N + 1) → LP) :
          weylFLP N 1 (weylFLP N m v) = qInt ((m + 1 : ℕ) : ℤ) • weylFLP N (m + 1) v := by
        have h := congrArg (fun f ↦ f v) (weylFLP_mul N 1 m)
        simpa [LinearMap.comp_apply, add_comm 1 m, qBinomLP_one] using h
      have hscaled :
          qInt ((s + 1 : ℕ) : ℤ) • weylELP N (r + 1) (weylFLP N (s + 1) (Pi.single k (1 : LP))) =
            qInt ((s + 1 : ℕ) : ℤ) •
              ∑ t ∈ Finset.range (min (r + 1) (s + 1) + 1),
                qBinomLP ((N : ℤ) - 2 * (k.1 : ℤ) + ((r + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) t •
                  weylFLP N (s + 1 - t) (weylELP N (r + 1 - t) (Pi.single k (1 : LP))) := by
        rw [← map_smul, ← hmulF s]
        have hstep :
            weylELP N (r + 1) (weylFLP N 1 (weylFLP N s (Pi.single k (1 : LP)))) =
              weylFLP N 1 (weylELP N (r + 1) (weylFLP N s (Pi.single k (1 : LP)))) +
                qInt ((N : ℤ) - 2 * (k.1 : ℤ) - 2 * (s : ℤ) + (r : ℤ)) •
                  weylELP N r (weylFLP N s (Pi.single k (1 : LP))) := by
          rw [weylFLP_single]
          split_ifs with hs
          · simp only [map_smul, smul_add, weylEF_r_one]
            congr 1
            rw [smul_comm]
            congr 2
            dsimp; ring
          · simp
        rw [hstep, ih (r + 1), ih r, map_sum, Finset.smul_sum, Finset.smul_sum]
        have hT1 :
            ∑ t ∈ Finset.range (min (r + 1) s + 1),
              weylFLP N 1
                (qBinomLP ((N : ℤ) - 2 * (k.1 : ℤ) + ((r + 1 : ℕ) : ℤ) - (s : ℤ)) t •
                  weylFLP N (s - t) (weylELP N (r + 1 - t) (Pi.single k (1 : LP)))) =
            ∑ t ∈ Finset.range (min (r + 1) (s + 1) + 1),
              (qInt ((s + 1 - t : ℕ) : ℤ) *
                qBinomLP ((N : ℤ) - 2 * (k.1 : ℤ) + ((r + 1 : ℕ) : ℤ) - (s : ℤ)) t) •
                weylFLP N (s + 1 - t) (weylELP N (r + 1 - t) (Pi.single k (1 : LP))) := by
          have hsub : min (r + 1) s + 1 ≤ min (r + 1) (s + 1) + 1 := by omega
          rw [← Finset.sum_subset (Finset.range_mono hsub)]
          · apply Finset.sum_congr rfl
            intro t ht
            have ht' : t ≤ s := by
              have := Finset.mem_range.mp ht; omega
            rw [map_smul, hmulF (s - t), smul_smul, mul_comm]
            have h1 : s - t + 1 = s + 1 - t := by omega
            rw [h1]
          · intro t ht1 ht2
            have ht_eq : t = s + 1 := by
              have h1 := Finset.mem_range.mp ht1
              have h2 : ¬ (t < min (r + 1) s + 1) := by simpa using ht2
              omega
            subst ht_eq
            simp [qInt, qIntNat]
        have hT2 :
            ∑ u ∈ Finset.range (min r s + 1),
              qInt ((N : ℤ) - 2 * (k.1 : ℤ) - 2 * (s : ℤ) + (r : ℤ)) •
                (qBinomLP ((N : ℤ) - 2 * (k.1 : ℤ) + (r : ℤ) - (s : ℤ)) u •
                  weylFLP N (s - u) (weylELP N (r - u) (Pi.single k (1 : LP)))) =
            ∑ t ∈ Finset.range (min (r + 1) (s + 1) + 1),
              (if 1 ≤ t then
                qInt ((N : ℤ) - 2 * (k.1 : ℤ) - 2 * (s : ℤ) + (r : ℤ)) *
                  qBinomLP ((N : ℤ) - 2 * (k.1 : ℤ) + (r : ℤ) - (s : ℤ)) (t - 1)
               else 0) •
                weylFLP N (s + 1 - t) (weylELP N (r + 1 - t) (Pi.single k (1 : LP))) := by
          have hmin : min (r + 1) (s + 1) = min r s + 1 := by omega
          conv_rhs => rw [hmin, Finset.sum_range_succ']
          have h0 : ¬ (1 ≤ 0) := by omega
          rw [if_neg h0, zero_smul, add_zero]
          apply Finset.sum_congr rfl
          intro u _
          simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, smul_smul]
          have hs' : s + 1 - (u + 1) = s - u := by omega
          have hr' : r + 1 - (u + 1) = r - u := by omega
          rw [hs', hr']
        rw [hT1, hT2, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t ht
        rw [← add_smul, smul_smul]
        congr 1
        have hst : t ≤ s + 1 := by
          have := Finset.mem_range.mp ht; omega
        set X : ℤ := (N : ℤ) - 2 * (k.1 : ℤ) + ((r + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)
        have hX1 : (N : ℤ) - 2 * (k.1 : ℤ) + ((r + 1 : ℕ) : ℤ) - (s : ℤ) = X + 1 := by
          dsimp [X]; ring
        have hX2 : (N : ℤ) - 2 * (k.1 : ℤ) + (r : ℤ) - (s : ℤ) = X := by
          dsimp [X]; ring
        have hX3 : (N : ℤ) - 2 * (k.1 : ℤ) - 2 * (s : ℤ) + (r : ℤ) = X - (s : ℤ) := by
          dsimp [X]; ring
        rw [hX1, hX2, hX3]
        exact qBinom_step_scalar X s t hst
      funext i
      have hi := congrFun hscaled i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ (qInt_ne_zero (by omega)) hi

/-! ## Part 3: Specialization `LP →+* ℂ`, Weyl & Dual Weyl Modules, Direct Sum, Submodule, Quotient -/

private def evalL (q : ℂ) (hq : q ≠ 0) : LP →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom ℂ)
    { toFun := fun n ↦ q ^ (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul]
        exact zpow_add₀ hq _ _ }
    (fun _ _ ↦ Commute.all _ _)

private lemma evalL_T (q : ℂ) (hq : q ≠ 0) (n : ℤ) : evalL q hq (T n) = q ^ n := by
  unfold evalL T LaurentPolynomial.T
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  simp

private lemma qBinomNat_zero (q : ℂ) (n : ℕ) : qBinomNat q n 0 = 1 := by
  cases n <;> rfl

private lemma qBinom_zero (q : ℂ) (m : ℤ) : qBinom q m 0 = 1 := by
  unfold qBinom
  split_ifs <;> simp [qBinomNat_zero]

private lemma evalL_qBinomNatLP (q : ℂ) (hq : q ≠ 0) (n r : ℕ) :
    evalL q hq (qBinomNatLP n r) = qBinomNat q n r := by
  induction n generalizing r with
  | zero =>
    cases r <;> simp [qBinomNatLP, qBinomNat]
  | succ n ih =>
    cases r with
    | zero => simp [qBinomNatLP, qBinomNat]
    | succ r =>
      simp only [qBinomNatLP, qBinomNat, map_add, map_mul, evalL_T, ih]

private lemma evalL_qBinomLP (q : ℂ) (hq : q ≠ 0) (m : ℤ) (r : ℕ) :
    evalL q hq (qBinomLP m r) = qBinom q m r := by
  unfold qBinomLP qBinom
  split_ifs
  · exact evalL_qBinomNatLP q hq m.toNat r
  · simp [evalL_qBinomNatLP]

private def weylWeightSpace (N : ℕ) (m : ℤ) : Submodule ℂ (Fin (N + 1) → ℂ) where
  carrier := {v | ∀ i : Fin (N + 1), (N : ℤ) - 2 * (i.1 : ℤ) ≠ m → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]

private lemma weylWeightSpace_isInternal (N : ℕ) :
    DirectSum.IsInternal (weylWeightSpace N) := by
  constructor
  · intro f g hfg
    have hzero : DirectSum.coeAddMonoidHom (weylWeightSpace N) (f - g) = 0 := by
      rw [map_sub, hfg, sub_self]
    suffices h : f - g = 0 from sub_eq_zero.mp h
    ext m i
    change ((f - g) m : Fin (N + 1) → ℂ) i = 0
    by_cases hm : (N : ℤ) - 2 * (i.1 : ℤ) = m
    · have hsum : (DirectSum.coeAddMonoidHom (weylWeightSpace N) (f - g)) i = 0 := by
        rw [hzero]; rfl
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, Finset.sum_apply] at hsum
      have hsingle :
          ∑ x ∈ (f - g).support, ((f - g) x : Fin (N + 1) → ℂ) i =
            ((f - g) m : Fin (N + 1) → ℂ) i := by
        by_cases hmem : m ∈ (f - g).support
        · rw [Finset.sum_eq_single m]
          · intro x _ hxm
            exact ((f - g) x).2 i (by omega)
          · intro hm'; exact absurd hmem hm'
        · rw [Finset.sum_eq_zero]
          · have h0 : (f - g) m = 0 := by
              rw [DFinsupp.notMem_support_iff] at hmem; exact hmem
            simp [h0]
          · intro x hx
            have hxm : x ≠ m := by
              intro heq; subst heq; exact hmem hx
            exact ((f - g) x).2 i (by omega)
      rw [← hsingle, hsum]
    · exact ((f - g) m).2 i hm
  · intro v
    refine ⟨∑ k : Fin (N + 1),
      DirectSum.of (fun m ↦ (weylWeightSpace N m : Type)) ((N : ℤ) - 2 * (k.1 : ℤ))
        ⟨v k • Pi.single k (1 : ℂ), fun i hi ↦ ?_⟩, ?_⟩
    · have hik : i ≠ k := by intro heq; subst heq; exact hi rfl
      simp [Pi.single_eq_of_ne hik]
    · simp only [map_sum, DirectSum.coeAddMonoidHom_of]
      ext i
      simp [Finset.sum_apply, Pi.single_apply]

private def weylE (q : ℂ) (N r : ℕ) : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) where
  toFun v i :=
    if h : i.1 + r ≤ N then
      qBinom q (((N - i.1 : ℕ) : ℤ)) r * v ⟨i.1 + r, by omega⟩
    else 0
  map_add' u v := by funext i; by_cases h : i.1 + r ≤ N <;> simp [h, mul_add]
  map_smul' c v := by funext i; by_cases h : i.1 + r ≤ N <;> simp [h, mul_left_comm]

private def weylF (q : ℂ) (N s : ℕ) : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) where
  toFun v i :=
    if h : s ≤ i.1 then
      qBinom q (i.1 : ℤ) s * v ⟨i.1 - s, by omega⟩
    else 0
  map_add' u v := by funext i; by_cases h : s ≤ i.1 <;> simp [h, mul_add]
  map_smul' c v := by funext i; by_cases h : s ≤ i.1 <;> simp [h, mul_left_comm]

private lemma map_evalL_weylE (q : ℂ) (hq : q ≠ 0) (N r : ℕ) (v : Fin (N + 1) → LP) (i : Fin (N + 1)) :
    evalL q hq (weylELP N r v i) = weylE q N r (fun j ↦ evalL q hq (v j)) i := by
  simp only [weylELP, weylE, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rw [map_mul, evalL_qBinomLP]
  · simp

private lemma map_evalL_weylF (q : ℂ) (hq : q ≠ 0) (N s : ℕ) (v : Fin (N + 1) → LP) (i : Fin (N + 1)) :
    evalL q hq (weylFLP N s v i) = weylF q N s (fun j ↦ evalL q hq (v j)) i := by
  simp only [weylFLP, weylF, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rw [map_mul, evalL_qBinomLP]
  · simp

private lemma evalL_single (q : ℂ) (hq : q ≠ 0) (N : ℕ) (k : Fin (N + 1)) :
    (fun j ↦ evalL q hq ((Pi.single k (1 : LP) : Fin (N + 1) → LP) j)) =
      (Pi.single k (1 : ℂ) : Fin (N + 1) → ℂ) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private lemma weylModule_E_F_comm_single (q : ℂ) (hq : q ≠ 0) (N r s : ℕ) (k : Fin (N + 1)) :
    weylE q N r (weylF q N s (Pi.single k (1 : ℂ))) =
      ∑ t ∈ Finset.range (min r s + 1),
        qBinom q ((N : ℤ) - 2 * (k.1 : ℤ) + (r : ℤ) - (s : ℤ)) t •
          weylF q N (s - t) (weylE q N (r - t) (Pi.single k (1 : ℂ))) := by
  funext i
  have h := congrArg (fun p ↦ evalL q hq p) (congrFun (weylEF_comm_LP N r s k) i)
  rw [map_evalL_weylE] at h
  have hL : (fun j ↦ evalL q hq (weylFLP N s (Pi.single k (1 : LP)) j)) =
      weylF q N s (Pi.single k (1 : ℂ)) := by
    funext j
    rw [map_evalL_weylF, evalL_single]
  rw [hL] at h
  rw [h, Finset.sum_apply, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, evalL_qBinomLP]
  congr 1
  rw [map_evalL_weylF]
  have hE : (fun j ↦ evalL q hq (weylELP N (r - t) (Pi.single k (1 : LP)) j)) =
      weylE q N (r - t) (Pi.single k (1 : ℂ)) := by
    funext j
    rw [map_evalL_weylE, evalL_single]
  rw [hE]

private def weylModule (q : ℂ) (hq : q ≠ 0) (N : ℕ) : LusztigSl2Module q (Fin (N + 1) → ℂ) where
  weightSpace := weylWeightSpace N
  weightDecomp := weylWeightSpace_isInternal N
  E := weylE q N
  F := weylF q N
  E_zero := by
    apply LinearMap.ext; intro v; funext i
    have hi : i.1 ≤ N := by omega
    simp [weylE, hi, qBinom_zero]
  F_zero := by
    apply LinearMap.ext; intro v; funext i
    simp [weylF, qBinom_zero]
  E_weight r m v hv i hi := by
    simp only [weylE, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · have hne : (N : ℤ) - 2 * ((i.1 + r : ℕ) : ℤ) ≠ m := by omega
      rw [hv ⟨i.1 + r, by omega⟩ hne, mul_zero]
    · rfl
  F_weight r m v hv i hi := by
    simp only [weylF, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · have hne : (N : ℤ) - 2 * ((i.1 - r : ℕ) : ℤ) ≠ m := by omega
      rw [hv ⟨i.1 - r, by omega⟩ hne, mul_zero]
    · rfl
  E_mul r s := by
    apply LinearMap.ext; intro v
    have hv : v = ∑ k : Fin (N + 1), v k • Pi.single k (1 : ℂ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, LinearMap.comp_apply, map_sum, map_sum, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [map_smul]
    rw [smul_comm (qBinom q ((r + s : ℕ) : ℤ) r) (v k)]
    congr 1
    funext i
    have h := congrArg (fun p ↦ evalL q hq p)
      (congrFun (congrArg (fun f ↦ f (Pi.single k (1 : LP))) (weylELP_mul N r s)) i)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [map_evalL_weylE, map_mul, evalL_qBinomLP, map_evalL_weylE] at h
    have h1 : (fun j ↦ evalL q hq (weylELP N s (Pi.single k (1 : LP)) j)) =
        weylE q N s (Pi.single k (1 : ℂ)) := by
      funext j; rw [map_evalL_weylE, evalL_single]
    rw [h1, evalL_single] at h
    simpa [Pi.smul_apply, smul_eq_mul] using h
  F_mul r s := by
    apply LinearMap.ext; intro v
    have hv : v = ∑ k : Fin (N + 1), v k • Pi.single k (1 : ℂ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, LinearMap.comp_apply, map_sum, map_sum, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [map_smul]
    rw [smul_comm (qBinom q ((r + s : ℕ) : ℤ) r) (v k)]
    congr 1
    funext i
    have h := congrArg (fun p ↦ evalL q hq p)
      (congrFun (congrArg (fun f ↦ f (Pi.single k (1 : LP))) (weylFLP_mul N r s)) i)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [map_evalL_weylF, map_mul, evalL_qBinomLP, map_evalL_weylF] at h
    have h1 : (fun j ↦ evalL q hq (weylFLP N s (Pi.single k (1 : LP)) j)) =
        weylF q N s (Pi.single k (1 : ℂ)) := by
      funext j; rw [map_evalL_weylF, evalL_single]
    rw [h1, evalL_single] at h
    simpa [Pi.smul_apply, smul_eq_mul] using h
  E_F_comm r s m v hv := by
    have hvsum : v = ∑ k : Fin (N + 1), v k • Pi.single k (1 : ℂ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hvsum]
    conv_rhs => rw [hvsum]
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hmk : (N : ℤ) - 2 * (k.1 : ℤ) = m
    · subst hmk
      rw [weylModule_E_F_comm_single q hq N r s k, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [smul_comm]
    · have hvk : v k = 0 := hv k hmk
      simp [hvk]

/-- Contragredient dual Weyl module `∇(N)` on `Fin (N + 1) → ℂ`, where
`E^(r) = (weylF r)^T` and `F^(s) = (weylE s)^T`. -/
private def dualE (q : ℂ) (N r : ℕ) : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) where
  toFun v i :=
    if h : i.1 + r ≤ N then
      qBinom q ((i.1 + r : ℕ) : ℤ) r * v ⟨i.1 + r, by omega⟩
    else 0
  map_add' u v := by funext i; by_cases h : i.1 + r ≤ N <;> simp [h, mul_add]
  map_smul' c v := by funext i; by_cases h : i.1 + r ≤ N <;> simp [h, mul_left_comm]

private def dualF (q : ℂ) (N s : ℕ) : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) where
  toFun v i :=
    if h : s ≤ i.1 then
      qBinom q (((N - (i.1 - s) : ℕ) : ℤ)) s * v ⟨i.1 - s, by omega⟩
    else 0
  map_add' u v := by funext i; by_cases h : s ≤ i.1 <;> simp [h, mul_add]
  map_smul' c v := by funext i; by_cases h : s ≤ i.1 <;> simp [h, mul_left_comm]

private lemma dot_dualE (q : ℂ) (N r : ℕ) (u v : Fin (N + 1) → ℂ) :
    ∑ i : Fin (N + 1), u i * dualE q N r v i =
      ∑ j : Fin (N + 1), weylF q N r u j * v j := by
  have h1 : ∀ k : Fin (N + 1),
      dualE q N r v k = ∑ j : Fin (N + 1), weylF q N r (Pi.single k (1 : ℂ)) j * v j := by
    intro k
    simp only [dualE, weylF, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hk : k.1 + r ≤ N
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨k.1 + r, by omega⟩ : Fin (N + 1))]
      · have hr : r ≤ (⟨k.1 + r, by omega⟩ : Fin (N + 1)).1 := by dsimp; omega
        simp [hr]
      · intro j _ hne
        split_ifs with hr
        · have hne2 : (⟨j.1 - r, by omega⟩ : Fin (N + 1)) ≠ k := by
            intro h; apply hne; apply Fin.ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
          simp [Pi.single_eq_of_ne hne2]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hk, ↓reduceDIte]
      symm
      apply Finset.sum_eq_zero
      intro j _
      split_ifs with hr
      · have hne2 : (⟨j.1 - r, by omega⟩ : Fin (N + 1)) ≠ k := by
          intro h; apply hk; have := congrArg Fin.val h; dsimp at this; omega
        simp [Pi.single_eq_of_ne hne2]
      · simp
  have hu : u = ∑ k : Fin (N + 1), u k • Pi.single k (1 : ℂ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [h1 k, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma dot_dualF (q : ℂ) (N s : ℕ) (u v : Fin (N + 1) → ℂ) :
    ∑ i : Fin (N + 1), u i * dualF q N s v i =
      ∑ j : Fin (N + 1), weylE q N s u j * v j := by
  have h1 : ∀ k : Fin (N + 1),
      dualF q N s v k = ∑ j : Fin (N + 1), weylE q N s (Pi.single k (1 : ℂ)) j * v j := by
    intro k
    simp only [dualF, weylE, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hk : s ≤ k.1
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨k.1 - s, by omega⟩ : Fin (N + 1))]
      · have hs : (⟨k.1 - s, by omega⟩ : Fin (N + 1)).1 + s ≤ N := by dsimp; omega
        have heq : (⟨k.1 - s + s, by omega⟩ : Fin (N + 1)) = k := Fin.ext (by dsimp; omega)
        simp [hs, heq]
      · intro j _ hne
        split_ifs with hs
        · have hne2 : (⟨j.1 + s, by omega⟩ : Fin (N + 1)) ≠ k := by
            intro h; apply hne; apply Fin.ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
          simp [Pi.single_eq_of_ne hne2]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hk, ↓reduceDIte]
      symm
      apply Finset.sum_eq_zero
      intro j _
      split_ifs with hs
      · have hne2 : (⟨j.1 + s, by omega⟩ : Fin (N + 1)) ≠ k := by
          intro h; apply hk; have := congrArg Fin.val h; dsimp at this; omega
        simp [Pi.single_eq_of_ne hne2]
      · simp
  have hu : u = ∑ k : Fin (N + 1), u k • Pi.single k (1 : ℂ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [h1 k, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma eq_of_dot_eq {N : ℕ} {v w : Fin (N + 1) → ℂ}
    (h : ∀ u : Fin (N + 1) → ℂ, ∑ i, u i * v i = ∑ i, u i * w i) : v = w := by
  funext k
  have hk := h (Pi.single k (1 : ℂ))
  simpa [Pi.single_apply] using hk

private def dualWeylModule (q : ℂ) (hq : q ≠ 0) (N : ℕ) : LusztigSl2Module q (Fin (N + 1) → ℂ) where
  weightSpace := weylWeightSpace N
  weightDecomp := weylWeightSpace_isInternal N
  E := dualE q N
  F := dualF q N
  E_zero := by
    apply LinearMap.ext; intro v
    apply eq_of_dot_eq; intro u
    rw [dot_dualE, show weylF q N 0 = (weylModule q hq N).F 0 from rfl, (weylModule q hq N).F_zero]
    rfl
  F_zero := by
    apply LinearMap.ext; intro v
    apply eq_of_dot_eq; intro u
    rw [dot_dualF, show weylE q N 0 = (weylModule q hq N).E 0 from rfl, (weylModule q hq N).E_zero]
    rfl
  E_weight r m v hv i hi := by
    simp only [dualE, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · have hne : (N : ℤ) - 2 * ((i.1 + r : ℕ) : ℤ) ≠ m := by omega
      rw [hv ⟨i.1 + r, by omega⟩ hne, mul_zero]
    · rfl
  F_weight r m v hv i hi := by
    simp only [dualF, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · have hne : (N : ℤ) - 2 * ((i.1 - r : ℕ) : ℤ) ≠ m := by omega
      rw [hv ⟨i.1 - r, by omega⟩ hne, mul_zero]
    · rfl
  E_mul r s := by
    apply LinearMap.ext; intro v
    apply eq_of_dot_eq; intro u
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [dot_dualE, dot_dualE]
    have hmul := congrArg (fun f ↦ f u) ((weylModule q hq N).F_mul s r)
    dsimp only [weylModule] at hmul
    have hsymm : qBinom q ((s + r : ℕ) : ℤ) s = qBinom q ((r + s : ℕ) : ℤ) r := by
      rw [← evalL_qBinomLP q hq, ← evalL_qBinomLP q hq, add_comm s r, qBinomLP_symm r s]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hmul
    rw [hmul, hsymm, add_comm s r]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, ← dot_dualE]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  F_mul r s := by
    apply LinearMap.ext; intro v
    apply eq_of_dot_eq; intro u
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [dot_dualF, dot_dualF]
    have hmul := congrArg (fun f ↦ f u) ((weylModule q hq N).E_mul s r)
    dsimp only [weylModule] at hmul
    have hsymm : qBinom q ((s + r : ℕ) : ℤ) s = qBinom q ((r + s : ℕ) : ℤ) r := by
      rw [← evalL_qBinomLP q hq, ← evalL_qBinomLP q hq, add_comm s r, qBinomLP_symm r s]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hmul
    rw [hmul, hsymm, add_comm s r]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, ← dot_dualF]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  E_F_comm r s m v hv := by
    funext k
    have hdot :
        ∑ i, (Pi.single k (1 : ℂ) : Fin (N + 1) → ℂ) i * dualE q N r (dualF q N s v) i =
        ∑ i, (Pi.single k (1 : ℂ) : Fin (N + 1) → ℂ) i *
          (∑ t ∈ Finset.range (min r s + 1),
            qBinom q (m + (r : ℤ) - (s : ℤ)) t • dualF q N (s - t) (dualE q N (r - t) v)) i := by
      rw [dot_dualE, dot_dualF]
      have hcomm := weylModule_E_F_comm_single q hq N s r k
      rw [hcomm]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [min_comm s r]
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      have ht' : t ≤ min r s := by
        have := Finset.mem_range.mp ht; omega
      have htr : t ≤ r := le_trans ht' (min_le_left r s)
      have hts : t ≤ s := le_trans ht' (min_le_right r s)
      have hstep :
          ∑ i, (Pi.single k (1 : ℂ) : Fin (N + 1) → ℂ) i *
              (qBinom q (m + (r : ℤ) - (s : ℤ)) t * dualF q N (s - t) (dualE q N (r - t) v) i) =
          qBinom q (m + (r : ℤ) - (s : ℤ)) t *
              ∑ j, weylF q N (r - t) (weylE q N (s - t) (Pi.single k (1 : ℂ))) j * v j := by
        rw [← dot_dualE, ← dot_dualF, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hstep, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hmj : (N : ℤ) - 2 * (j.1 : ℤ) = m
      · by_cases hwt : (N : ℤ) - 2 * (k.1 : ℤ) = m + 2 * (r : ℤ) - 2 * (s : ℤ)
        · have heq : (N : ℤ) - 2 * (k.1 : ℤ) + (s : ℤ) - (r : ℤ) = m + (r : ℤ) - (s : ℤ) := by
            omega
          rw [heq]; ring
        · have hmem : weylF q N (r - t) (weylE q N (s - t) (Pi.single k (1 : ℂ))) ∈
              weylWeightSpace N (((N : ℤ) - 2 * (k.1 : ℤ)) + 2 * ((s - t : ℕ) : ℤ) - 2 * ((r - t : ℕ) : ℤ)) := by
            have hk_mem : Pi.single k (1 : ℂ) ∈ weylWeightSpace N ((N : ℤ) - 2 * (k.1 : ℤ)) := by
              intro i hi
              have hik : i ≠ k := by intro h; subst h; exact hi rfl
              simp [Pi.single_eq_of_ne hik]
            exact (weylModule q hq N).F_weight (r - t) _ _
              ((weylModule q hq N).E_weight (s - t) _ _ hk_mem)
          have hzero : weylF q N (r - t) (weylE q N (s - t) (Pi.single k (1 : ℂ))) j = 0 := by
            apply hmem j
            omega
          simp [hzero]
      · have hvj : v j = 0 := hv j hmj
        simp [hvj]
    simpa [Pi.single_apply] using hdot

/-! ## Part 4: Direct Sum, Submodule, and Quotient of `LusztigSl2Module` -/

private def prodModule {q : ℂ} {M₁ M₂ : Type}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    (ρ₁ : LusztigSl2Module q M₁) (ρ₂ : LusztigSl2Module q M₂) :
    LusztigSl2Module q (M₁ × M₂) where
  weightSpace m := (ρ₁.weightSpace m).prod (ρ₂.weightSpace m)
  weightDecomp := by
    let p₁ : (⨁ m : ℤ, (ρ₁.weightSpace m).prod (ρ₂.weightSpace m)) →+
        (⨁ m : ℤ, ρ₁.weightSpace m) :=
      DirectSum.map (fun m ↦
        { toFun := fun x ↦ ⟨x.1.1, x.2.1⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl })
    let p₂ : (⨁ m : ℤ, (ρ₁.weightSpace m).prod (ρ₂.weightSpace m)) →+
        (⨁ m : ℤ, ρ₂.weightSpace m) :=
      DirectSum.map (fun m ↦
        { toFun := fun x ↦ ⟨x.1.2, x.2.2⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl })
    have hp₁ : ∀ f, DirectSum.coeAddMonoidHom ρ₁.weightSpace (p₁ f) =
        (DirectSum.coeAddMonoidHom (fun m ↦ (ρ₁.weightSpace m).prod (ρ₂.weightSpace m)) f).1 := by
      intro f
      change ((DirectSum.coeAddMonoidHom ρ₁.weightSpace).comp p₁) f =
        ((AddMonoidHom.fst M₁ M₂).comp
          (DirectSum.coeAddMonoidHom (fun m ↦ (ρ₁.weightSpace m).prod (ρ₂.weightSpace m)))) f
      congr 1
      apply DirectSum.addHom_ext
      intro m x
      simp [p₁]
    have hp₂ : ∀ f, DirectSum.coeAddMonoidHom ρ₂.weightSpace (p₂ f) =
        (DirectSum.coeAddMonoidHom (fun m ↦ (ρ₁.weightSpace m).prod (ρ₂.weightSpace m)) f).2 := by
      intro f
      change ((DirectSum.coeAddMonoidHom ρ₂.weightSpace).comp p₂) f =
        ((AddMonoidHom.snd M₁ M₂).comp
          (DirectSum.coeAddMonoidHom (fun m ↦ (ρ₁.weightSpace m).prod (ρ₂.weightSpace m)))) f
      congr 1
      apply DirectSum.addHom_ext
      intro m x
      simp [p₂]
    constructor
    · intro f g hfg
      have eq1 : p₁ f = p₁ g := ρ₁.weightDecomp.1 (by rw [hp₁, hp₁, hfg])
      have eq2 : p₂ f = p₂ g := ρ₂.weightDecomp.1 (by rw [hp₂, hp₂, hfg])
      ext m
      · exact congrArg Subtype.val (congrArg (fun h ↦ h m) eq1)
      · exact congrArg Subtype.val (congrArg (fun h ↦ h m) eq2)
    · intro ⟨v₁, v₂⟩
      rcases ρ₁.weightDecomp.2 v₁ with ⟨f₁, hf₁⟩
      rcases ρ₂.weightDecomp.2 v₂ with ⟨f₂, hf₂⟩
      let i₁ : (⨁ m : ℤ, ρ₁.weightSpace m) →+
          (⨁ m : ℤ, (ρ₁.weightSpace m).prod (ρ₂.weightSpace m)) :=
        DirectSum.map (fun m ↦
          { toFun := fun x ↦ ⟨(x.1, 0), x.2, (ρ₂.weightSpace m).zero_mem⟩
            map_zero' := rfl
            map_add' := fun _ _ ↦ by ext <;> simp })
      let i₂ : (⨁ m : ℤ, ρ₂.weightSpace m) →+
          (⨁ m : ℤ, (ρ₁.weightSpace m).prod (ρ₂.weightSpace m)) :=
        DirectSum.map (fun m ↦
          { toFun := fun y ↦ ⟨(0, y.1), (ρ₁.weightSpace m).zero_mem, y.2⟩
            map_zero' := rfl
            map_add' := fun _ _ ↦ by ext <;> simp })
      have hi₁ : ∀ f, DirectSum.coeAddMonoidHom (fun m ↦ (ρ₁.weightSpace m).prod (ρ₂.weightSpace m)) (i₁ f) =
          (DirectSum.coeAddMonoidHom ρ₁.weightSpace f, 0) := by
        intro f
        change ((DirectSum.coeAddMonoidHom (fun m ↦ (ρ₁.weightSpace m).prod (ρ₂.weightSpace m))).comp i₁) f =
          ((AddMonoidHom.inl M₁ M₂).comp (DirectSum.coeAddMonoidHom ρ₁.weightSpace)) f
        congr 1
        apply DirectSum.addHom_ext
        intro m x
        simp [i₁]
      have hi₂ : ∀ f, DirectSum.coeAddMonoidHom (fun m ↦ (ρ₁.weightSpace m).prod (ρ₂.weightSpace m)) (i₂ f) =
          (0, DirectSum.coeAddMonoidHom ρ₂.weightSpace f) := by
        intro f
        change ((DirectSum.coeAddMonoidHom (fun m ↦ (ρ₁.weightSpace m).prod (ρ₂.weightSpace m))).comp i₂) f =
          ((AddMonoidHom.inr M₁ M₂).comp (DirectSum.coeAddMonoidHom ρ₂.weightSpace)) f
        congr 1
        apply DirectSum.addHom_ext
        intro m x
        simp [i₂]
      refine ⟨i₁ f₁ + i₂ f₂, ?_⟩
      rw [map_add, hi₁, hi₂, hf₁, hf₂]
      ext <;> simp
  E r := (ρ₁.E r).prodMap (ρ₂.E r)
  F r := (ρ₁.F r).prodMap (ρ₂.F r)
  E_zero := by apply LinearMap.ext; rintro ⟨x, y⟩; ext <;> simp [ρ₁.E_zero, ρ₂.E_zero]
  F_zero := by apply LinearMap.ext; rintro ⟨x, y⟩; ext <;> simp [ρ₁.F_zero, ρ₂.F_zero]
  E_weight r m v hv := ⟨ρ₁.E_weight r m v.1 hv.1, ρ₂.E_weight r m v.2 hv.2⟩
  F_weight r m v hv := ⟨ρ₁.F_weight r m v.1 hv.1, ρ₂.F_weight r m v.2 hv.2⟩
  E_mul r s := by
    apply LinearMap.ext; rintro ⟨x, y⟩; ext
    · simpa using congrArg (fun f ↦ f x) (ρ₁.E_mul r s)
    · simpa using congrArg (fun f ↦ f y) (ρ₂.E_mul r s)
  F_mul r s := by
    apply LinearMap.ext; rintro ⟨x, y⟩; ext
    · simpa using congrArg (fun f ↦ f x) (ρ₁.F_mul r s)
    · simpa using congrArg (fun f ↦ f y) (ρ₂.F_mul r s)
  E_F_comm r s m v hv := by
    ext
    · simpa [Prod.fst_sum] using ρ₁.E_F_comm r s m v.1 hv.1
    · simpa [Prod.snd_sum] using ρ₂.E_F_comm r s m v.2 hv.2

private def subModule {q : ℂ} {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : LusztigSl2Module q M) (S : Submodule ℂ M) (hS : ρ.IsSubmodule S) :
    LusztigSl2Module q S where
  weightSpace m := (ρ.weightSpace m).comap S.subtype
  weightDecomp := by
    classical
    let inc : (⨁ m : ℤ, (ρ.weightSpace m).comap S.subtype) →+ (⨁ m : ℤ, ρ.weightSpace m) :=
      DirectSum.map (fun m ↦
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl })
    have hinc : ∀ f, DirectSum.coeAddMonoidHom ρ.weightSpace (inc f) =
        (DirectSum.coeAddMonoidHom (fun m ↦ (ρ.weightSpace m).comap S.subtype) f : M) := by
      intro f
      change ((DirectSum.coeAddMonoidHom ρ.weightSpace).comp inc) f =
        (S.subtype.toAddMonoidHom.comp
          (DirectSum.coeAddMonoidHom (fun m ↦ (ρ.weightSpace m).comap S.subtype))) f
      congr 1
      apply DirectSum.addHom_ext
      intro m x
      simp [inc]
    constructor
    · intro f g hfg
      have heq : inc f = inc g := ρ.weightDecomp.1 (by rw [hinc, hinc, hfg])
      ext m
      have hm := congrArg (fun h ↦ (h m : M)) heq
      simpa [inc] using hm
    · intro ⟨v, hv⟩
      rcases ρ.weightDecomp.2 v with ⟨f, hf⟩
      have hfm : ∀ m : ℤ, (f m : M) ∈ S := hS.2.2 f (hf.symm ▸ hv)
      refine ⟨∑ m ∈ f.support,
        DirectSum.of (fun m ↦ (((ρ.weightSpace m).comap S.subtype : Submodule ℂ S) : Type)) m
          ⟨⟨(f m : M), hfm m⟩, (f m).2⟩, ?_⟩
      apply Subtype.ext
      rw [map_sum, AddSubmonoidClass.coe_finsetSum]
      simp only [DirectSum.coeAddMonoidHom_of]
      rw [← hf, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
  E r := (ρ.E r).restrict (fun _ hv ↦ hS.1 r _ hv)
  F r := (ρ.F r).restrict (fun _ hv ↦ hS.2.1 r _ hv)
  E_zero := by ext x; simpa using congrArg (fun f ↦ f x.1) ρ.E_zero
  F_zero := by ext x; simpa using congrArg (fun f ↦ f x.1) ρ.F_zero
  E_weight r m v hv := ρ.E_weight r m v.1 hv
  F_weight r m v hv := ρ.F_weight r m v.1 hv
  E_mul r s := by ext x; simpa using congrArg (fun f ↦ f x.1) (ρ.E_mul r s)
  F_mul r s := by ext x; simpa using congrArg (fun f ↦ f x.1) (ρ.F_mul r s)
  E_F_comm r s m v hv := by
    apply Subtype.ext
    simpa [AddSubmonoidClass.coe_finsetSum] using ρ.E_F_comm r s m v.1 hv

private def quotModule {q : ℂ} {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : LusztigSl2Module q M) (K : Submodule ℂ M) (hK : ρ.IsSubmodule K) :
    LusztigSl2Module q (M ⧸ K) where
  weightSpace m := (ρ.weightSpace m).map K.mkQ
  weightDecomp := by
    classical
    constructor
    · intro f g hfg
      have hzero : DirectSum.coeAddMonoidHom (fun m ↦ (ρ.weightSpace m).map K.mkQ) (f - g) = 0 := by
        rw [map_sub, hfg, sub_self]
      suffices h : f - g = 0 from sub_eq_zero.mp h
      set d := f - g
      have hpick : ∀ m : ℤ, ∃ w : ρ.weightSpace m, K.mkQ (w : M) = (d m : M ⧸ K) := by
        intro m
        rcases (d m).2 with ⟨w, hw, hmk⟩
        exact ⟨⟨w, hw⟩, hmk⟩
      let w : ∀ m : ℤ, ρ.weightSpace m := fun m ↦ Classical.choose (hpick m)
      have hw : ∀ m : ℤ, K.mkQ (w m : M) = (d m : M ⧸ K) := fun m ↦ Classical.choose_spec (hpick m)
      let u : ⨁ m : ℤ, ρ.weightSpace m :=
        ∑ m ∈ d.support, DirectSum.of (fun m ↦ (ρ.weightSpace m : Type)) m (w m)
      have huK : DirectSum.coeAddMonoidHom ρ.weightSpace u ∈ K := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change K.mkQ (DirectSum.coeAddMonoidHom ρ.weightSpace u) = 0
        rw [map_sum, map_sum]
        simp only [DirectSum.coeAddMonoidHom_of, hw]
        rw [← hzero, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
      have humK : ∀ m : ℤ, (u m : M) ∈ K := hK.2.2 u huK
      ext m
      by_cases hm : m ∈ d.support
      · have hum : u m = w m := by
          dsimp only [u]
          rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single m]
          · simp
          · intro x _ hxm
            exact DFinsupp.single_eq_of_ne hxm.symm
          · intro hm'; exact absurd hm hm'
        have hwmK : (w m : M) ∈ K := by rw [← hum]; exact humK m
        have hmk0 : K.mkQ (w m : M) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hwmK
        rw [← hw m, hmk0]
        rfl
      · have hd0 : d m = 0 := by
          rw [DFinsupp.notMem_support_iff] at hm; exact hm
        simp [hd0]
    · intro qv
      rcases Submodule.Quotient.mk_surjective K qv with ⟨v, rfl⟩
      rcases ρ.weightDecomp.2 v with ⟨f, hf⟩
      refine ⟨∑ m ∈ f.support,
        DirectSum.of (fun m ↦ (((ρ.weightSpace m).map K.mkQ : Submodule ℂ (M ⧸ K)) : Type)) m
          ⟨K.mkQ (f m : M), ⟨(f m : M), (f m).2, rfl⟩⟩, ?_⟩
      rw [map_sum]
      simp only [DirectSum.coeAddMonoidHom_of]
      rw [← map_sum, ← DFinsupp.sum, ← DirectSum.coeAddMonoidHom_eq_dfinsuppSum, hf]
      rfl
  E r := K.mapQ K (ρ.E r) (fun _ hv ↦ hK.1 r _ hv)
  F r := K.mapQ K (ρ.F r) (fun _ hv ↦ hK.2.1 r _ hv)
  E_zero := by
    apply Submodule.linearMap_qext
    ext v; simpa using congrArg (fun f ↦ K.mkQ (f v)) ρ.E_zero
  F_zero := by
    apply Submodule.linearMap_qext
    ext v; simpa using congrArg (fun f ↦ K.mkQ (f v)) ρ.F_zero
  E_weight r m qv hqv := by
    rcases hqv with ⟨v, hv, rfl⟩
    exact ⟨ρ.E r v, ρ.E_weight r m v hv, rfl⟩
  F_weight r m qv hqv := by
    rcases hqv with ⟨v, hv, rfl⟩
    exact ⟨ρ.F r v, ρ.F_weight r m v hv, rfl⟩
  E_mul r s := by
    apply Submodule.linearMap_qext
    ext v
    have h := congrArg (fun f ↦ K.mkQ (f v)) (ρ.E_mul r s)
    simpa using h
  F_mul r s := by
    apply Submodule.linearMap_qext
    ext v
    have h := congrArg (fun f ↦ K.mkQ (f v)) (ρ.F_mul r s)
    simpa using h
  E_F_comm r s m qv hqv := by
    rcases hqv with ⟨v, hv, rfl⟩
    have h := congrArg K.mkQ (ρ.E_F_comm r s m v hv)
    simpa [map_sum] using h

/-! ## Part 5: Primitive 3rd root of unity `ζ` and `q`-Lucas formula at `ℓ = 3` -/

private def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))

private lemma ζ_prim : IsPrimitiveRoot ζ 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

private lemma ζ_pow_three : ζ ^ 3 = 1 := ζ_prim.pow_eq_one

private lemma ζ_ne_zero : ζ ≠ 0 := ζ_prim.ne_zero (by norm_num)

private lemma ζ_ne_one : ζ ≠ 1 := ζ_prim.ne_one (by norm_num)

private lemma ζ_sq_add_ζ_add_one : ζ ^ 2 + ζ + 1 = 0 := by
  have h : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
    calc (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
      _ = 0 := by rw [ζ_pow_three, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ζ_ne_one)

private lemma ζ_zpow_three_mul (k : ℤ) : ζ ^ (3 * k) = 1 := by
  rw [zpow_mul, show ζ ^ (3 : ℤ) = 1 by exact_mod_cast ζ_pow_three, one_zpow]

private lemma ζ_zpow_add_three_mul (a k : ℤ) : ζ ^ (3 * k + a) = ζ ^ a := by
  rw [zpow_add₀ ζ_ne_zero, ζ_zpow_three_mul, one_mul]

private lemma ζ_zpow_neg_one : ζ ^ (-1 : ℤ) = ζ ^ 2 := by
  have h : ζ ^ (-1 : ℤ) = ζ ^ (3 * (1 : ℤ) + (-1 : ℤ)) := (ζ_zpow_add_three_mul (-1) 1).symm
  rw [h]; norm_num

private lemma ζ_zpow_neg_two : ζ ^ (-2 : ℤ) = ζ := by
  have h : ζ ^ (-2 : ℤ) = ζ ^ (3 * (1 : ℤ) + (-2 : ℤ)) := (ζ_zpow_add_three_mul (-2) 1).symm
  rw [h]; norm_num

private def smallQBinom : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 1, 1 => 1
  | 2, 1 => -1
  | 2, 2 => 1
  | _, _ => 0

private lemma qBinomNat_eq_zero_of_lt (q : ℂ) {n r : ℕ} (h : n < r) : qBinomNat q n r = 0 := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r => rfl
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [qBinomNat]
      rw [ih (by omega), ih (by omega)]
      ring

private lemma qBinomNat_zeta3_aux (a : ℕ) :
    ∀ c d : ℕ, d < 3 →
      qBinomNat ζ (3 * a) (3 * c + d) = ((Nat.choose a c : ℤ) * smallQBinom 0 d : ℂ) ∧
      qBinomNat ζ (3 * a + 1) (3 * c + d) = ((Nat.choose a c : ℤ) * smallQBinom 1 d : ℂ) ∧
      qBinomNat ζ (3 * a + 2) (3 * c + d) = ((Nat.choose a c : ℤ) * smallQBinom 2 d : ℂ) := by
  have hstep1 : ∀ a : ℕ,
      (∀ c d : ℕ, d < 3 →
        qBinomNat ζ (3 * a) (3 * c + d) = ((Nat.choose a c : ℤ) * smallQBinom 0 d : ℂ)) →
      ∀ c d : ℕ, d < 3 →
        qBinomNat ζ (3 * a + 1) (3 * c + d) = ((Nat.choose a c : ℤ) * smallQBinom 1 d : ℂ) := by
    intro a h0 c d hd
    interval_cases d
    · rw [add_zero]
      cases c with
      | zero => simp [qBinomNat, smallQBinom]
      | succ c =>
        have hrec : qBinomNat ζ (3 * a + 1) (3 * (c + 1)) =
            ζ ^ (-(3 * ((c : ℤ) + 1))) * qBinomNat ζ (3 * a) (3 * (c + 1)) +
            ζ ^ (((3 * a : ℕ) : ℤ) - ((3 * c + 2 : ℕ) : ℤ)) * qBinomNat ζ (3 * a) (3 * c + 2) := by
          have : 3 * (c + 1) = (3 * c + 2) + 1 := by omega
          conv_lhs => rw [this]
          simp only [qBinomNat]
          congr 2
        rw [hrec]
        have ha := h0 (c + 1) 0 (by omega)
        have hb := h0 c 2 (by omega)
        simp only [add_zero] at ha
        rw [ha, hb]
        have hz : ζ ^ (-(3 * ((c : ℤ) + 1))) = 1 := by
          have : -(3 * ((c : ℤ) + 1)) = 3 * (-(c : ℤ) - 1) := by ring
          rw [this, ζ_zpow_three_mul]
        simp only [smallQBinom, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero,
          hz, one_mul]
    · have hrec : qBinomNat ζ (3 * a + 1) (3 * c + 1) =
          ζ ^ (-((3 * c : ℕ) + 1 : ℤ)) * qBinomNat ζ (3 * a) (3 * c + 1) +
          ζ ^ (((3 * a : ℕ) : ℤ) - ((3 * c : ℕ) : ℤ)) * qBinomNat ζ (3 * a) (3 * c) := rfl
      rw [hrec]
      have ha := h0 c 1 (by omega)
      have hb := h0 c 0 (by omega)
      simp only [add_zero] at hb
      rw [ha, hb]
      have hz : ζ ^ (((3 * a : ℕ) : ℤ) - ((3 * c : ℕ) : ℤ)) = 1 := by
        have : ((3 * a : ℕ) : ℤ) - ((3 * c : ℕ) : ℤ) = 3 * ((a : ℤ) - (c : ℤ)) := by push_cast; ring
        rw [this, ζ_zpow_three_mul]
      rw [hz]
      simp [smallQBinom]
    · have hrec : qBinomNat ζ (3 * a + 1) (3 * c + 2) =
          ζ ^ (-((3 * c + 1 : ℕ) + 1 : ℤ)) * qBinomNat ζ (3 * a) (3 * c + 2) +
          ζ ^ (((3 * a : ℕ) : ℤ) - ((3 * c + 1 : ℕ) : ℤ)) * qBinomNat ζ (3 * a) (3 * c + 1) := rfl
      rw [hrec, h0 c 2 (by omega), h0 c 1 (by omega)]
      simp [smallQBinom]
  have hstep2 : ∀ a : ℕ,
      (∀ c d : ℕ, d < 3 →
        qBinomNat ζ (3 * a + 1) (3 * c + d) = ((Nat.choose a c : ℤ) * smallQBinom 1 d : ℂ)) →
      ∀ c d : ℕ, d < 3 →
        qBinomNat ζ (3 * a + 2) (3 * c + d) = ((Nat.choose a c : ℤ) * smallQBinom 2 d : ℂ) := by
    intro a h1 c d hd
    interval_cases d
    · rw [add_zero]
      cases c with
      | zero => simp [qBinomNat, smallQBinom]
      | succ c =>
        have hrec : qBinomNat ζ (3 * a + 2) (3 * (c + 1)) =
            ζ ^ (-(3 * ((c : ℤ) + 1))) * qBinomNat ζ (3 * a + 1) (3 * (c + 1)) +
            ζ ^ (((3 * a + 1 : ℕ) : ℤ) - ((3 * c + 2 : ℕ) : ℤ)) * qBinomNat ζ (3 * a + 1) (3 * c + 2) := by
          have : 3 * (c + 1) = (3 * c + 2) + 1 := by omega
          conv_lhs => rw [this]
          simp only [qBinomNat]
          congr 2
        rw [hrec]
        have ha := h1 (c + 1) 0 (by omega)
        have hb := h1 c 2 (by omega)
        simp only [add_zero] at ha
        rw [ha, hb]
        have hz : ζ ^ (-(3 * ((c : ℤ) + 1))) = 1 := by
          have : -(3 * ((c : ℤ) + 1)) = 3 * (-(c : ℤ) - 1) := by ring
          rw [this, ζ_zpow_three_mul]
        simp only [smallQBinom, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero,
          hz, one_mul]
    · have hrec : qBinomNat ζ (3 * a + 2) (3 * c + 1) =
          ζ ^ (-((3 * c : ℕ) + 1 : ℤ)) * qBinomNat ζ (3 * a + 1) (3 * c + 1) +
          ζ ^ (((3 * a + 1 : ℕ) : ℤ) - ((3 * c : ℕ) : ℤ)) * qBinomNat ζ (3 * a + 1) (3 * c) := rfl
      rw [hrec]
      have ha := h1 c 1 (by omega)
      have hb := h1 c 0 (by omega)
      simp only [add_zero] at hb
      rw [ha, hb]
      have hz1 : ζ ^ (-((3 * c : ℕ) + 1 : ℤ)) = ζ ^ 2 := by
        have : -((3 * c : ℕ) + 1 : ℤ) = 3 * (-(c : ℤ)) + (-1) := by push_cast; ring
        rw [this, ζ_zpow_add_three_mul, ζ_zpow_neg_one]
      have hz2 : ζ ^ (((3 * a + 1 : ℕ) : ℤ) - ((3 * c : ℕ) : ℤ)) = ζ := by
        have : ((3 * a + 1 : ℕ) : ℤ) - ((3 * c : ℕ) : ℤ) = 3 * ((a : ℤ) - (c : ℤ)) + 1 := by
          push_cast; ring
        rw [this, ζ_zpow_add_three_mul, zpow_one]
      rw [hz1, hz2]
      simp only [smallQBinom, Int.cast_one, Int.cast_neg, mul_one, mul_neg]
      have hsum : ζ ^ 2 + ζ = -1 := by
        have := ζ_sq_add_ζ_add_one; linear_combination this
      calc ζ ^ 2 * (Nat.choose a c : ℂ) + ζ * (Nat.choose a c : ℂ)
          = (ζ ^ 2 + ζ) * (Nat.choose a c : ℂ) := by ring
        _ = -(Nat.choose a c : ℂ) := by rw [hsum]; ring
    · have hrec : qBinomNat ζ (3 * a + 2) (3 * c + 2) =
          ζ ^ (-((3 * c + 1 : ℕ) + 1 : ℤ)) * qBinomNat ζ (3 * a + 1) (3 * c + 2) +
          ζ ^ (((3 * a + 1 : ℕ) : ℤ) - ((3 * c + 1 : ℕ) : ℤ)) * qBinomNat ζ (3 * a + 1) (3 * c + 1) := rfl
      rw [hrec, h1 c 2 (by omega), h1 c 1 (by omega)]
      have hz : ζ ^ (((3 * a + 1 : ℕ) : ℤ) - ((3 * c + 1 : ℕ) : ℤ)) = 1 := by
        have : ((3 * a + 1 : ℕ) : ℤ) - ((3 * c + 1 : ℕ) : ℤ) = 3 * ((a : ℤ) - (c : ℤ)) := by
          push_cast; ring
        rw [this, ζ_zpow_three_mul]
      rw [hz]
      simp [smallQBinom]
  induction a with
  | zero =>
    have h0 : ∀ c d : ℕ, d < 3 →
        qBinomNat ζ (3 * 0) (3 * c + d) = ((Nat.choose 0 c : ℤ) * smallQBinom 0 d : ℂ) := by
      intro c d hd
      cases c with
      | zero =>
        interval_cases d <;> simp [qBinomNat, smallQBinom]
      | succ c =>
        rw [qBinomNat_eq_zero_of_lt ζ (by omega)]
        simp [Nat.choose_zero_succ]
    intro c d hd
    have h1 := hstep1 0 h0
    have h2 := hstep2 0 h1
    exact ⟨h0 c d hd, h1 c d hd, h2 c d hd⟩
  | succ a ih =>
    have h0 : ∀ c d : ℕ, d < 3 →
        qBinomNat ζ (3 * (a + 1)) (3 * c + d) = ((Nat.choose (a + 1) c : ℤ) * smallQBinom 0 d : ℂ) := by
      intro c d hd
      have h2 := fun c' d' hd' ↦ (ih c' d' hd').2.2
      interval_cases d
      · rw [add_zero]
        cases c with
        | zero => simp [qBinomNat, smallQBinom]
        | succ c =>
          have hrec : qBinomNat ζ (3 * (a + 1)) (3 * (c + 1)) =
              ζ ^ (-(3 * ((c : ℤ) + 1))) * qBinomNat ζ (3 * a + 2) (3 * (c + 1)) +
              ζ ^ (((3 * a + 2 : ℕ) : ℤ) - ((3 * c + 2 : ℕ) : ℤ)) * qBinomNat ζ (3 * a + 2) (3 * c + 2) := by
            have hn : 3 * (a + 1) = (3 * a + 2) + 1 := by omega
            have hr : 3 * (c + 1) = (3 * c + 2) + 1 := by omega
            conv_lhs => rw [hn, hr]
            simp only [qBinomNat]
            congr 2
          rw [hrec]
          have ha := h2 (c + 1) 0 (by omega)
          have hb := h2 c 2 (by omega)
          simp only [add_zero] at ha
          rw [ha, hb]
          have hz1 : ζ ^ (-(3 * ((c : ℤ) + 1))) = 1 := by
            have : -(3 * ((c : ℤ) + 1)) = 3 * (-(c : ℤ) - 1) := by ring
            rw [this, ζ_zpow_three_mul]
          have hz2 : ζ ^ (((3 * a + 2 : ℕ) : ℤ) - ((3 * c + 2 : ℕ) : ℤ)) = 1 := by
            have : ((3 * a + 2 : ℕ) : ℤ) - ((3 * c + 2 : ℕ) : ℤ) = 3 * ((a : ℤ) - (c : ℤ)) := by
              push_cast; ring
            rw [this, ζ_zpow_three_mul]
          simp only [smallQBinom, Int.cast_one, mul_one, hz1, hz2, one_mul, Nat.choose_succ_succ]
          push_cast; ring
      · have hrec : qBinomNat ζ (3 * (a + 1)) (3 * c + 1) =
            ζ ^ (-((3 * c : ℕ) + 1 : ℤ)) * qBinomNat ζ (3 * a + 2) (3 * c + 1) +
            ζ ^ (((3 * a + 2 : ℕ) : ℤ) - ((3 * c : ℕ) : ℤ)) * qBinomNat ζ (3 * a + 2) (3 * c) := by
          have hn : 3 * (a + 1) = (3 * a + 2) + 1 := by omega
          conv_lhs => rw [hn]
          rfl
        rw [hrec]
        have ha := h2 c 1 (by omega)
        have hb := h2 c 0 (by omega)
        simp only [add_zero] at hb
        rw [ha, hb]
        have hz1 : ζ ^ (-((3 * c : ℕ) + 1 : ℤ)) = ζ ^ 2 := by
          have : -((3 * c : ℕ) + 1 : ℤ) = 3 * (-(c : ℤ)) + (-1) := by push_cast; ring
          rw [this, ζ_zpow_add_three_mul, ζ_zpow_neg_one]
        have hz2 : ζ ^ (((3 * a + 2 : ℕ) : ℤ) - ((3 * c : ℕ) : ℤ)) = ζ ^ 2 := by
          have : ((3 * a + 2 : ℕ) : ℤ) - ((3 * c : ℕ) : ℤ) = 3 * ((a : ℤ) - (c : ℤ)) + 2 := by
            push_cast; ring
          rw [this, ζ_zpow_add_three_mul]; norm_num
        rw [hz1, hz2]
        simp [smallQBinom]
      · have hrec : qBinomNat ζ (3 * (a + 1)) (3 * c + 2) =
            ζ ^ (-((3 * c + 1 : ℕ) + 1 : ℤ)) * qBinomNat ζ (3 * a + 2) (3 * c + 2) +
            ζ ^ (((3 * a + 2 : ℕ) : ℤ) - ((3 * c + 1 : ℕ) : ℤ)) * qBinomNat ζ (3 * a + 2) (3 * c + 1) := by
          have hn : 3 * (a + 1) = (3 * a + 2) + 1 := by omega
          conv_lhs => rw [hn]
          rfl
        rw [hrec, h2 c 2 (by omega), h2 c 1 (by omega)]
        have hz1 : ζ ^ (-((3 * c + 1 : ℕ) + 1 : ℤ)) = ζ := by
          have : -((3 * c + 1 : ℕ) + 1 : ℤ) = 3 * (-(c : ℤ)) + (-2) := by push_cast; ring
          rw [this, ζ_zpow_add_three_mul, ζ_zpow_neg_two]
        have hz2 : ζ ^ (((3 * a + 2 : ℕ) : ℤ) - ((3 * c + 1 : ℕ) : ℤ)) = ζ := by
          have : ((3 * a + 2 : ℕ) : ℤ) - ((3 * c + 1 : ℕ) : ℤ) = 3 * ((a : ℤ) - (c : ℤ)) + 1 := by
            push_cast; ring
          rw [this, ζ_zpow_add_three_mul, zpow_one]
        rw [hz1, hz2]
        simp [smallQBinom]
    intro c d hd
    have h1 := hstep1 (a + 1) h0
    have h2 := hstep2 (a + 1) h1
    exact ⟨h0 c d hd, h1 c d hd, h2 c d hd⟩

private lemma qBinom_ofNat_zeta3 (n r : ℕ) :
    qBinom ζ (n : ℤ) r = (((Nat.choose (n / 3) (r / 3) : ℤ) * smallQBinom (n % 3) (r % 3)) : ℂ) := by
  have hn : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hr : r = 3 * (r / 3) + r % 3 := (Nat.div_add_mod r 3).symm
  have hmodn : n % 3 < 3 := Nat.mod_lt n (by omega)
  have hmodr : r % 3 < 3 := Nat.mod_lt r (by omega)
  simp only [qBinom, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  conv_lhs => rw [hn, hr]
  have haux := qBinomNat_zeta3_aux (n / 3) (r / 3) (r % 3) hmodr
  interval_cases hm : n % 3
  · simpa [hm] using haux.1
  · simpa [hm] using haux.2.1
  · simpa [hm] using haux.2.2

/-! ## Part 6: The 21-dimensional counterexample `M = S ⧸ K` at `ℓ = 3` -/

abbrev DSpace := (Fin 5 → ℂ) × (Fin 7 → ℂ) × (Fin 11 → ℂ) × (Fin 13 → ℂ)

private def ρD : LusztigSl2Module ζ DSpace :=
  prodModule (weylModule ζ ζ_ne_zero 4)
    (prodModule (dualWeylModule ζ ζ_ne_zero 6)
      (prodModule (weylModule ζ ζ_ne_zero 10) (dualWeylModule ζ ζ_ne_zero 12)))

/-- Helper for weight-gradedness of coordinate equations in `DSpace`. -/
private lemma directSum_coord_eq {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : LusztigSl2Module ζ M) (φ : M →ₗ[ℂ] ℂ) (w : ℤ)
    (hφ : ∀ m : ℤ, m ≠ w → ∀ v ∈ ρ.weightSpace m, φ v = 0)
    (f : ⨁ m : ℤ, ρ.weightSpace m) (m : ℤ) :
    φ (f m : M) = if m = w then φ (DirectSum.coeAddMonoidHom ρ.weightSpace f) else 0 := by
  classical
  by_cases hmw : m = w
  · subst hmw
    rw [if_pos rfl, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, map_sum]
    by_cases hmem : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · intro x _ hxm; exact hφ x hxm (f x : M) (f x).2
      · intro hm'; exact absurd hmem hm'
    · rw [Finset.sum_eq_zero]
      · have h0 : f m = 0 := by rw [DFinsupp.notMem_support_iff] at hmem; exact hmem
        simp [h0]
      · intro x hx
        have hxm : x ≠ m := by intro heq; subst heq; exact hmem hx
        exact hφ x hxm (f x : M) (f x).2
  · rw [if_neg hmw]
    exact hφ m hmw (f m : M) (f m).2

private lemma weylE_eq_zero_of_gt {q : ℂ} {N r : ℕ} (h : N < r) (v : Fin (N + 1) → ℂ) :
    weylE q N r v = 0 := by
  funext i; simp [weylE, show ¬ (i.1 + r ≤ N) by omega]

private lemma weylF_eq_zero_of_gt {q : ℂ} {N r : ℕ} (h : N < r) (v : Fin (N + 1) → ℂ) :
    weylF q N r v = 0 := by
  funext i; simp [weylF, show ¬ (r ≤ i.1) by omega]

private lemma dualE_eq_zero_of_gt {q : ℂ} {N r : ℕ} (h : N < r) (v : Fin (N + 1) → ℂ) :
    dualE q N r v = 0 := by
  funext i; simp [dualE, show ¬ (i.1 + r ≤ N) by omega]

private lemma dualF_eq_zero_of_gt {q : ℂ} {N r : ℕ} (h : N < r) (v : Fin (N + 1) → ℂ) :
    dualF q N r v = 0 := by
  funext i; simp [dualF, show ¬ (r ≤ i.1) by omega]

private lemma ρD_E_eq_zero_of_gt {r : ℕ} (hr : 12 < r) (x : DSpace) : ρD.E r x = 0 := by
  ext i
  · exact congrFun (weylE_eq_zero_of_gt (by omega) x.1) i
  · exact congrFun (dualE_eq_zero_of_gt (by omega) x.2.1) i
  · exact congrFun (weylE_eq_zero_of_gt (by omega) x.2.2.1) i
  · exact congrFun (dualE_eq_zero_of_gt (by omega) x.2.2.2) i

private lemma ρD_F_eq_zero_of_gt {r : ℕ} (hr : 12 < r) (x : DSpace) : ρD.F r x = 0 := by
  ext i
  · exact congrFun (weylF_eq_zero_of_gt (by omega) x.1) i
  · exact congrFun (dualF_eq_zero_of_gt (by omega) x.2.1) i
  · exact congrFun (weylF_eq_zero_of_gt (by omega) x.2.2.1) i
  · exact congrFun (dualF_eq_zero_of_gt (by omega) x.2.2.2) i

/-- Fast algebraic closure of `S₁` (first 4 gluing equations between `Δ(4)` and `∇(6)`). -/
private def S1Prop (x4 : Fin 5 → ℂ) (y6 : Fin 7 → ℂ) : Prop :=
  y6 1 = x4 0 ∧ y6 2 = -x4 1 ∧ y6 4 = x4 3 ∧ y6 5 = -x4 4

private def s1Coeff (k : ℕ) : ℂ :=
  match k with
  | 0 => 1 | 1 => -1 | 3 => 1 | 4 => -1
  | _ => 0

private lemma S1Prop_iff (x4 : Fin 5 → ℂ) (y6 : Fin 7 → ℂ) :
    S1Prop x4 y6 ↔
      ∀ k : Fin 5, k.1 ≠ 2 → y6 ⟨k.1 + 1, by omega⟩ = s1Coeff k.1 * x4 k := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ k hk2
    fin_cases k
    · simpa [s1Coeff] using h1
    · simpa [s1Coeff] using h2
    · exact absurd rfl hk2
    · simpa [s1Coeff] using h3
    · simpa [s1Coeff] using h4
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [s1Coeff] using h 0 (by decide)
    · simpa [s1Coeff] using h 1 (by decide)
    · simpa [s1Coeff] using h 3 (by decide)
    · simpa [s1Coeff] using h 4 (by decide)

private lemma S1_E_coeff_id (k r : ℕ) (hk : k ≤ 4) (hk2 : k ≠ 2) (hr : k + r ≤ 4) :
    qBinom ζ ((k + 1 + r : ℕ) : ℤ) r * s1Coeff (k + r) =
      s1Coeff k * qBinom ζ ((4 - k : ℕ) : ℤ) r := by
  have hr' : r ≤ 4 := by omega
  rw [qBinom_ofNat_zeta3, qBinom_ofNat_zeta3]
  interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom, s1Coeff]

private lemma S1_E_zero_on_L0 (k r : ℕ) (hk : k ≤ 4) (hk2 : k ≠ 2) (hr : k + r ≤ 6)
    (hbad : k + r = 2 ∨ k + r = 5) :
    qBinom ζ ((k + 1 + r : ℕ) : ℤ) r = 0 ∧
      (k + r ≤ 4 → qBinom ζ ((4 - k : ℕ) : ℤ) r = 0) := by
  have hr' : r ≤ 6 := by omega
  rw [qBinom_ofNat_zeta3, qBinom_ofNat_zeta3]
  constructor
  · interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom]
  · intro hle
    interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom]

private lemma S1_closed_E (r : ℕ) (x4 : Fin 5 → ℂ) (y6 : Fin 7 → ℂ) (h : S1Prop x4 y6) :
    S1Prop (weylE ζ 4 r x4) (dualE ζ 6 r y6) := by
  rw [S1Prop_iff] at h ⊢
  intro k hk2
  simp only [weylE, dualE, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hkr5 : k.1 + 1 + r ≤ 6
  · rw [dif_pos hkr5]
    by_cases hbad : k.1 + r = 2 ∨ k.1 + r = 5
    · have hz := S1_E_zero_on_L0 k.1 r (by omega) hk2 (by omega) hbad
      rw [hz.1, zero_mul]
      split_ifs with hle
      · rw [hz.2 hle]; ring
      · ring
    · have hle : k.1 + r ≤ 4 := by omega
      rw [dif_pos hle]
      have hidx : (⟨k.1 + 1 + r, by omega⟩ : Fin 7) = ⟨(⟨k.1 + r, by omega⟩ : Fin 5).1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, h ⟨k.1 + r, by omega⟩ (by dsimp; omega)]
      have hcid := S1_E_coeff_id k.1 r (by omega) hk2 hle
      calc qBinom ζ ((k.1 + 1 + r : ℕ) : ℤ) r * (s1Coeff (k.1 + r) * x4 ⟨k.1 + r, by omega⟩)
          = (qBinom ζ ((k.1 + 1 + r : ℕ) : ℤ) r * s1Coeff (k.1 + r)) * x4 ⟨k.1 + r, by omega⟩ := by ring
        _ = (s1Coeff k.1 * qBinom ζ ((4 - k.1 : ℕ) : ℤ) r) * x4 ⟨k.1 + r, by omega⟩ := by rw [hcid]
        _ = s1Coeff k.1 * (qBinom ζ ((4 - k.1 : ℕ) : ℤ) r * x4 ⟨k.1 + r, by omega⟩) := by ring
  · have hle : ¬ (k.1 + r ≤ 4) := by omega
    rw [dif_neg hkr5, dif_neg hle, mul_zero]

private lemma S1_F_coeff_id (k r : ℕ) (hk : k ≤ 4) (hk2 : k ≠ 2) (hr : r ≤ k) :
    qBinom ζ ((6 - (k + 1 - r) : ℕ) : ℤ) r * s1Coeff (k - r) =
      s1Coeff k * qBinom ζ (k : ℤ) r := by
  have hr' : r ≤ 4 := by omega
  rw [qBinom_ofNat_zeta3, qBinom_ofNat_zeta3]
  interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom, s1Coeff]

private lemma S1_F_zero_on_L0 (k r : ℕ) (hk : k ≤ 4) (hk2 : k ≠ 2) (hr : r ≤ k + 1)
    (hbad : k + 1 - r = 0 ∨ k + 1 - r = 3) :
    qBinom ζ ((6 - (k + 1 - r) : ℕ) : ℤ) r = 0 ∧
      (r ≤ k → qBinom ζ (k : ℤ) r = 0) := by
  have hr' : r ≤ 5 := by omega
  rw [qBinom_ofNat_zeta3, qBinom_ofNat_zeta3]
  constructor
  · interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom]
  · intro hle
    interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom]

private lemma S1_closed_F (r : ℕ) (x4 : Fin 5 → ℂ) (y6 : Fin 7 → ℂ) (h : S1Prop x4 y6) :
    S1Prop (weylF ζ 4 r x4) (dualF ζ 6 r y6) := by
  rw [S1Prop_iff] at h ⊢
  intro k hk2
  simp only [weylF, dualF, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hrk1 : r ≤ k.1 + 1
  · rw [dif_pos hrk1]
    by_cases hbad : k.1 + 1 - r = 0 ∨ k.1 + 1 - r = 3
    · have hz := S1_F_zero_on_L0 k.1 r (by omega) hk2 hrk1 hbad
      rw [hz.1, zero_mul]
      split_ifs with hle
      · rw [hz.2 hle]; ring
      · ring
    · have hle : r ≤ k.1 := by omega
      rw [dif_pos hle]
      have hidx : (⟨k.1 + 1 - r, by omega⟩ : Fin 7) = ⟨(⟨k.1 - r, by omega⟩ : Fin 5).1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, h ⟨k.1 - r, by omega⟩ (by dsimp; omega)]
      have hcid := S1_F_coeff_id k.1 r (by omega) hk2 hle
      calc qBinom ζ ((6 - (k.1 + 1 - r) : ℕ) : ℤ) r * (s1Coeff (k.1 - r) * x4 ⟨k.1 - r, by omega⟩)
          = (qBinom ζ ((6 - (k.1 + 1 - r) : ℕ) : ℤ) r * s1Coeff (k.1 - r)) * x4 ⟨k.1 - r, by omega⟩ := by ring
        _ = (s1Coeff k.1 * qBinom ζ (k.1 : ℤ) r) * x4 ⟨k.1 - r, by omega⟩ := by rw [hcid]
        _ = s1Coeff k.1 * (qBinom ζ (k.1 : ℤ) r * x4 ⟨k.1 - r, by omega⟩) := by ring
  · have hle : ¬ (r ≤ k.1) := by omega
    rw [dif_neg hrk1, dif_neg hle, mul_zero]

/-- Fast algebraic closure of `S₂` (last 8 gluing equations between `Δ(10)` and `∇(12)`). -/
private def S2Prop (x10 : Fin 11 → ℂ) (y12 : Fin 13 → ℂ) : Prop :=
  y12 1 = x10 0 ∧ y12 2 = -x10 1 ∧ y12 4 = 3 * x10 3 ∧ y12 5 = -3 * x10 4 ∧
  y12 7 = 3 * x10 6 ∧ y12 8 = -3 * x10 7 ∧ y12 10 = x10 9 ∧ y12 11 = -x10 10

private def s2Coeff (k : ℕ) : ℂ :=
  match k with
  | 0 => 1 | 1 => -1 | 3 => 3 | 4 => -3 | 6 => 3 | 7 => -3 | 9 => 1 | 10 => -1
  | _ => 0

private lemma S2Prop_iff (x10 : Fin 11 → ℂ) (y12 : Fin 13 → ℂ) :
    S2Prop x10 y12 ↔
      ∀ k : Fin 11, k.1 ≠ 2 → k.1 ≠ 5 → k.1 ≠ 8 →
        y12 ⟨k.1 + 1, by omega⟩ = s2Coeff k.1 * x10 k := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ k hk2 hk5 hk8
    fin_cases k
    · simpa [s2Coeff] using h1
    · simpa [s2Coeff] using h2
    · exact absurd rfl hk2
    · simpa [s2Coeff] using h3
    · simpa [s2Coeff] using h4
    · exact absurd rfl hk5
    · simpa [s2Coeff] using h5
    · simpa [s2Coeff] using h6
    · exact absurd rfl hk8
    · simpa [s2Coeff] using h7
    · simpa [s2Coeff] using h8
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [s2Coeff] using h 0 (by decide) (by decide) (by decide)
    · simpa [s2Coeff] using h 1 (by decide) (by decide) (by decide)
    · simpa [s2Coeff] using h 3 (by decide) (by decide) (by decide)
    · simpa [s2Coeff] using h 4 (by decide) (by decide) (by decide)
    · simpa [s2Coeff] using h 6 (by decide) (by decide) (by decide)
    · simpa [s2Coeff] using h 7 (by decide) (by decide) (by decide)
    · simpa [s2Coeff] using h 9 (by decide) (by decide) (by decide)
    · simpa [s2Coeff] using h 10 (by decide) (by decide) (by decide)

private lemma S2_E_coeff_id (k r : ℕ) (hk : k ≤ 10) (hk2 : k ≠ 2) (hk5 : k ≠ 5) (hk8 : k ≠ 8)
    (hr : k + r ≤ 10) :
    qBinom ζ ((k + 1 + r : ℕ) : ℤ) r * s2Coeff (k + r) =
      s2Coeff k * qBinom ζ ((10 - k : ℕ) : ℤ) r := by
  have hr' : r ≤ 10 := by omega
  rw [qBinom_ofNat_zeta3, qBinom_ofNat_zeta3]
  interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom, s2Coeff]

private lemma S2_E_zero_on_L6 (k r : ℕ) (hk : k ≤ 10) (hk2 : k ≠ 2) (hk5 : k ≠ 5) (hk8 : k ≠ 8)
    (hr : k + r ≤ 12) (hbad : k + r = 2 ∨ k + r = 5 ∨ k + r = 8 ∨ k + r = 11) :
    qBinom ζ ((k + 1 + r : ℕ) : ℤ) r = 0 ∧
      (k + r ≤ 10 → qBinom ζ ((10 - k : ℕ) : ℤ) r = 0) := by
  have hr' : r ≤ 12 := by omega
  rw [qBinom_ofNat_zeta3, qBinom_ofNat_zeta3]
  constructor
  · interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom]
  · intro hle
    interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom]

private lemma S2_closed_E (r : ℕ) (x10 : Fin 11 → ℂ) (y12 : Fin 13 → ℂ) (h : S2Prop x10 y12) :
    S2Prop (weylE ζ 10 r x10) (dualE ζ 12 r y12) := by
  rw [S2Prop_iff] at h ⊢
  intro k hk2 hk5 hk8
  simp only [weylE, dualE, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hkr11 : k.1 + 1 + r ≤ 12
  · rw [dif_pos hkr11]
    by_cases hbad : k.1 + r = 2 ∨ k.1 + r = 5 ∨ k.1 + r = 8 ∨ k.1 + r = 11
    · have hz := S2_E_zero_on_L6 k.1 r (by omega) hk2 hk5 hk8 (by omega) hbad
      rw [hz.1, zero_mul]
      split_ifs with hle
      · rw [hz.2 hle]; ring
      · ring
    · have hle : k.1 + r ≤ 10 := by omega
      rw [dif_pos hle]
      have hidx : (⟨k.1 + 1 + r, by omega⟩ : Fin 13) = ⟨(⟨k.1 + r, by omega⟩ : Fin 11).1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, h ⟨k.1 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      have hcid := S2_E_coeff_id k.1 r (by omega) hk2 hk5 hk8 hle
      calc qBinom ζ ((k.1 + 1 + r : ℕ) : ℤ) r * (s2Coeff (k.1 + r) * x10 ⟨k.1 + r, by omega⟩)
          = (qBinom ζ ((k.1 + 1 + r : ℕ) : ℤ) r * s2Coeff (k.1 + r)) * x10 ⟨k.1 + r, by omega⟩ := by ring
        _ = (s2Coeff k.1 * qBinom ζ ((10 - k.1 : ℕ) : ℤ) r) * x10 ⟨k.1 + r, by omega⟩ := by rw [hcid]
        _ = s2Coeff k.1 * (qBinom ζ ((10 - k.1 : ℕ) : ℤ) r * x10 ⟨k.1 + r, by omega⟩) := by ring
  · have hle : ¬ (k.1 + r ≤ 10) := by omega
    rw [dif_neg hkr11, dif_neg hle, mul_zero]

private lemma S2_F_coeff_id (k r : ℕ) (hk : k ≤ 10) (hk2 : k ≠ 2) (hk5 : k ≠ 5) (hk8 : k ≠ 8)
    (hr : r ≤ k) :
    qBinom ζ ((12 - (k + 1 - r) : ℕ) : ℤ) r * s2Coeff (k - r) =
      s2Coeff k * qBinom ζ (k : ℤ) r := by
  have hr' : r ≤ 10 := by omega
  rw [qBinom_ofNat_zeta3, qBinom_ofNat_zeta3]
  interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom, s2Coeff]

private lemma S2_F_zero_on_L6 (k r : ℕ) (hk : k ≤ 10) (hk2 : k ≠ 2) (hk5 : k ≠ 5) (hk8 : k ≠ 8)
    (hr : r ≤ k + 1) (hbad : k + 1 - r = 0 ∨ k + 1 - r = 3 ∨ k + 1 - r = 6 ∨ k + 1 - r = 9) :
    qBinom ζ ((12 - (k + 1 - r) : ℕ) : ℤ) r = 0 ∧
      (r ≤ k → qBinom ζ (k : ℤ) r = 0) := by
  have hr' : r ≤ 11 := by omega
  rw [qBinom_ofNat_zeta3, qBinom_ofNat_zeta3]
  constructor
  · interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom]
  · intro hle
    interval_cases k <;> interval_cases r <;> (try omega) <;> norm_num [smallQBinom]

private lemma S2_closed_F (r : ℕ) (x10 : Fin 11 → ℂ) (y12 : Fin 13 → ℂ) (h : S2Prop x10 y12) :
    S2Prop (weylF ζ 10 r x10) (dualF ζ 12 r y12) := by
  rw [S2Prop_iff] at h ⊢
  intro k hk2 hk5 hk8
  simp only [weylF, dualF, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hrk1 : r ≤ k.1 + 1
  · rw [dif_pos hrk1]
    by_cases hbad : k.1 + 1 - r = 0 ∨ k.1 + 1 - r = 3 ∨ k.1 + 1 - r = 6 ∨ k.1 + 1 - r = 9
    · have hz := S2_F_zero_on_L6 k.1 r (by omega) hk2 hk5 hk8 hrk1 hbad
      rw [hz.1, zero_mul]
      split_ifs with hle
      · rw [hz.2 hle]; ring
      · ring
    · have hle : r ≤ k.1 := by omega
      rw [dif_pos hle]
      have hidx : (⟨k.1 + 1 - r, by omega⟩ : Fin 13) = ⟨(⟨k.1 - r, by omega⟩ : Fin 11).1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, h ⟨k.1 - r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      have hcid := S2_F_coeff_id k.1 r (by omega) hk2 hk5 hk8 hle
      calc qBinom ζ ((12 - (k.1 + 1 - r) : ℕ) : ℤ) r * (s2Coeff (k.1 - r) * x10 ⟨k.1 - r, by omega⟩)
          = (qBinom ζ ((12 - (k.1 + 1 - r) : ℕ) : ℤ) r * s2Coeff (k.1 - r)) * x10 ⟨k.1 - r, by omega⟩ := by ring
        _ = (s2Coeff k.1 * qBinom ζ (k.1 : ℤ) r) * x10 ⟨k.1 - r, by omega⟩ := by rw [hcid]
        _ = s2Coeff k.1 * (qBinom ζ (k.1 : ℤ) r * x10 ⟨k.1 - r, by omega⟩) := by ring
  · have hle : ¬ (r ≤ k.1) := by omega
    rw [dif_neg hrk1, dif_neg hle, mul_zero]

/-- The 24-dimensional submodule `S ≤ DSpace` gluing `Δ(4)` with `∇(6)` along `L(4)`,
and `Δ(10)` with `∇(12)` along `L(10)`. -/
private def SSub : Submodule ℂ DSpace where
  carrier := {x | S1Prop x.1 x.2.1 ∧ S2Prop x.2.2.1 x.2.2.2}
  add_mem' ha hb := by
    rcases ha with ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8, a9, a10, a11, a12⟩⟩
    rcases hb with ⟨⟨b1, b2, b3, b4⟩, ⟨b5, b6, b7, b8, b9, b10, b11, b12⟩⟩
    exact ⟨⟨by simp [a1, b1], by simp [a2, b2]; ring, by simp [a3, b3], by simp [a4, b4]; ring⟩,
      ⟨by simp [a5, b5], by simp [a6, b6]; ring, by simp [a7, b7]; ring, by simp [a8, b8]; ring,
       by simp [a9, b9]; ring, by simp [a10, b10]; ring, by simp [a11, b11], by simp [a12, b12]; ring⟩⟩
  zero_mem' := by simp [S1Prop, S2Prop]
  smul_mem' c x hx := by
    rcases hx with ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8, h9, h10, h11, h12⟩⟩
    exact ⟨⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4]⟩,
      ⟨by simp [h5], by simp [h6], by simp [h7]; ring, by simp [h8]; ring,
       by simp [h9]; ring, by simp [h10]; ring, by simp [h11], by simp [h12]⟩⟩

private lemma SSub_isSubmodule : ρD.IsSubmodule SSub := by
  refine ⟨?_, ?_, ?_⟩
  · intro r x hx
    exact ⟨S1_closed_E r x.1 x.2.1 hx.1, S2_closed_E r x.2.2.1 x.2.2.2 hx.2⟩
  · intro r x hx
    exact ⟨S1_closed_F r x.1 x.2.1 hx.1, S2_closed_F r x.2.2.1 x.2.2.2 hx.2⟩
  · intro f hf m
    have heq_of_wt (φ : DSpace →ₗ[ℂ] ℂ) (w : ℤ)
        (hφ : ∀ k : ℤ, k ≠ w → ∀ v ∈ ρD.weightSpace k, φ v = 0)
        (hzero : φ (DirectSum.coeAddMonoidHom ρD.weightSpace f) = 0) :
        φ (f m : DSpace) = 0 := by
      rw [directSum_coord_eq ρD φ w hφ f m, hzero]
      split_ifs <;> rfl
    rcases hf with ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8, h9, h10, h11, h12⟩⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.1 1 - v.1 0
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } 4
        (fun k hk v hv ↦ by simp [hv.1 0 (by simp; omega), hv.2.1 1 (by simp; omega)])
        (sub_eq_zero.mpr h1))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.1 2 - (-v.1 1)
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } 2
        (fun k hk v hv ↦ by simp [hv.1 1 (by simp; omega), hv.2.1 2 (by simp; omega)])
        (sub_eq_zero.mpr h2))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.1 4 - v.1 3
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } (-2)
        (fun k hk v hv ↦ by simp [hv.1 3 (by simp; omega), hv.2.1 4 (by simp; omega)])
        (sub_eq_zero.mpr h3))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.1 5 - (-v.1 4)
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } (-4)
        (fun k hk v hv ↦ by simp [hv.1 4 (by simp; omega), hv.2.1 5 (by simp; omega)])
        (sub_eq_zero.mpr h4))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.2.2 1 - v.2.2.1 0
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } 10
        (fun k hk v hv ↦ by simp [hv.2.2.1 0 (by simp; omega), hv.2.2.2 1 (by simp; omega)])
        (sub_eq_zero.mpr h5))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.2.2 2 - (-v.2.2.1 1)
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } 8
        (fun k hk v hv ↦ by simp [hv.2.2.1 1 (by simp; omega), hv.2.2.2 2 (by simp; omega)])
        (sub_eq_zero.mpr h6))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.2.2 4 - 3 * v.2.2.1 3
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } 4
        (fun k hk v hv ↦ by simp [hv.2.2.1 3 (by simp; omega), hv.2.2.2 4 (by simp; omega)])
        (sub_eq_zero.mpr h7))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.2.2 5 - (-3 * v.2.2.1 4)
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } 2
        (fun k hk v hv ↦ by simp [hv.2.2.1 4 (by simp; omega), hv.2.2.2 5 (by simp; omega)])
        (sub_eq_zero.mpr h8))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.2.2 7 - 3 * v.2.2.1 6
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } (-2)
        (fun k hk v hv ↦ by simp [hv.2.2.1 6 (by simp; omega), hv.2.2.2 7 (by simp; omega)])
        (sub_eq_zero.mpr h9))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.2.2 8 - (-3 * v.2.2.1 7)
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } (-4)
        (fun k hk v hv ↦ by simp [hv.2.2.1 7 (by simp; omega), hv.2.2.2 8 (by simp; omega)])
        (sub_eq_zero.mpr h10))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.2.2 10 - v.2.2.1 9
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } (-8)
        (fun k hk v hv ↦ by simp [hv.2.2.1 9 (by simp; omega), hv.2.2.2 10 (by simp; omega)])
        (sub_eq_zero.mpr h11))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.2.2 11 - (-v.2.2.1 10)
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } (-10)
        (fun k hk v hv ↦ by simp [hv.2.2.1 10 (by simp; omega), hv.2.2.2 11 (by simp; omega)])
        (sub_eq_zero.mpr h12))

/-- Fast closure of the 3-dim diagonal `L(6)` condition on `(y6, x10)`:
`y6` supported on `{0, 3, 6}`, `x10` supported on `{2, 5, 8}`,
with `x10 2 = -y6 0`, `2 * x10 5 = -y6 3`, `x10 8 = -y6 6`. -/
private def KDProp (y6 : Fin 7 → ℂ) (x10 : Fin 11 → ℂ) : Prop :=
  (∀ i : Fin 7, i.1 ≠ 0 → i.1 ≠ 3 → i.1 ≠ 6 → y6 i = 0) ∧
  (∀ i : Fin 11, i.1 ≠ 2 → i.1 ≠ 5 → i.1 ≠ 8 → x10 i = 0) ∧
  x10 2 = -y6 0 ∧ 2 * x10 5 = -y6 3 ∧ x10 8 = -y6 6

private lemma KDProp_closed_E (r : ℕ) (y6 : Fin 7 → ℂ) (x10 : Fin 11 → ℂ) (h : KDProp y6 x10) :
    KDProp (dualE ζ 6 r y6) (weylE ζ 10 r x10) := by
  rcases h with ⟨hy, hx, h2, h5, h8⟩
  by_cases hr : 10 < r
  · rw [dualE_eq_zero_of_gt (by omega), weylE_eq_zero_of_gt hr]; simp [KDProp]
  have hrb : r ≤ 10 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi0 hi3 hi6
    simp only [dualE, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hle
    · by_cases hmod : (i.1 + r) % 3 = 0
      · have hz : qBinom ζ ((i.1 + r : ℕ) : ℤ) r = 0 := by
          rw [qBinom_ofNat_zeta3, hmod]
          have hr3 : r % 3 ≠ 0 := by omega
          rcases (show r % 3 = 1 ∨ r % 3 = 2 by omega) with hr1 | hr2
          · simp [hr1, smallQBinom]
          · simp [hr2, smallQBinom]
        rw [hz, zero_mul]
      · rw [hy ⟨i.1 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), mul_zero]
    · rfl
  · intro i hi2 hi5 hi8
    simp only [weylE, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hle
    · by_cases hmod : i.1 + r = 2 ∨ i.1 + r = 5 ∨ i.1 + r = 8
      · have hz : qBinom ζ ((10 - i.1 : ℕ) : ℤ) r = 0 := by
          rw [qBinom_ofNat_zeta3]
          have h1 : (10 - i.1) % 3 < r % 3 := by omega
          have ha : (10 - i.1) % 3 < 3 := Nat.mod_lt _ (by omega)
          have hb : r % 3 < 3 := Nat.mod_lt _ (by omega)
          interval_cases ((10 - i.1) % 3) <;> interval_cases (r % 3) <;> simp [smallQBinom]
        rw [hz, zero_mul]
      · rw [hx ⟨i.1 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), mul_zero]
    · rfl
  · -- x10 2 = -y6 0 after E r
    simp only [weylE, dualE, LinearMap.coe_mk, AddHom.coe_mk]
    interval_cases r
    · simp only [Fin.val_zero, add_zero, Nat.reduceLeDiff, ↓reduceDIte,
        qBinom_ofNat_zeta3]; norm_num [smallQBinom]; exact h2
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide)]
      have hq1 : qBinom ζ ((10 - (2 : Fin 11).1 : ℕ) : ℤ) 3 = 2 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      have hq2 : qBinom ζ (((0 : Fin 7).1 + 3 : ℕ) : ℤ) 3 = 1 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      rw [hq1, hq2]; change 2 * x10 5 = -(1 * y6 3); linear_combination h5
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide)]
      have hq1 : qBinom ζ ((10 - (2 : Fin 11).1 : ℕ) : ℤ) 6 = 1 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      have hq2 : qBinom ζ (((0 : Fin 7).1 + 6 : ℕ) : ℤ) 6 = 1 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      rw [hq1, hq2]; change 1 * x10 8 = -(1 * y6 6); linear_combination h8
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
  · -- 2 * x10 5 = -y6 3 after E r
    simp only [weylE, dualE, LinearMap.coe_mk, AddHom.coe_mk]
    interval_cases r
    · rw [dif_pos (by decide), dif_pos (by decide)]
      simp only [add_zero, qBinom_ofNat_zeta3]; norm_num [smallQBinom]; exact h5
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide)]
      have hq1 : qBinom ζ ((10 - (5 : Fin 11).1 : ℕ) : ℤ) 3 = 1 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      have hq2 : qBinom ζ (((3 : Fin 7).1 + 3 : ℕ) : ℤ) 3 = 2 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      rw [hq1, hq2]; change 2 * (1 * x10 8) = -(2 * y6 6); linear_combination 2 * h8
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
  · -- x10 8 = -y6 6 after E r
    simp only [weylE, dualE, LinearMap.coe_mk, AddHom.coe_mk]
    interval_cases r
    · rw [dif_pos (by decide), dif_pos (by decide)]
      simp only [add_zero, qBinom_ofNat_zeta3]; norm_num [smallQBinom]; exact h8
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring

private lemma KDProp_closed_F (r : ℕ) (y6 : Fin 7 → ℂ) (x10 : Fin 11 → ℂ) (h : KDProp y6 x10) :
    KDProp (dualF ζ 6 r y6) (weylF ζ 10 r x10) := by
  rcases h with ⟨hy, hx, h2, h5, h8⟩
  by_cases hr : 10 < r
  · rw [dualF_eq_zero_of_gt (by omega), weylF_eq_zero_of_gt hr]; simp [KDProp]
  have hrb : r ≤ 10 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi0 hi3 hi6
    simp only [dualF, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hle
    · by_cases hmod : (i.1 - r) % 3 = 0
      · have hz : qBinom ζ ((6 - (i.1 - r) : ℕ) : ℤ) r = 0 := by
          rw [qBinom_ofNat_zeta3]
          have h0 : (6 - (i.1 - r)) % 3 = 0 := by omega
          have hr3 : r % 3 ≠ 0 := by omega
          rw [h0]
          rcases (show r % 3 = 1 ∨ r % 3 = 2 by omega) with hr1 | hr2
          · simp [hr1, smallQBinom]
          · simp [hr2, smallQBinom]
        rw [hz, zero_mul]
      · rw [hy ⟨i.1 - r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), mul_zero]
    · rfl
  · intro i hi2 hi5 hi8
    simp only [weylF, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hle
    · by_cases hmod : i.1 - r = 2 ∨ i.1 - r = 5 ∨ i.1 - r = 8
      · have hz : qBinom ζ (i.1 : ℤ) r = 0 := by
          rw [qBinom_ofNat_zeta3]
          have h1 : i.1 % 3 < r % 3 := by omega
          have ha : i.1 % 3 < 3 := Nat.mod_lt _ (by omega)
          have hb : r % 3 < 3 := Nat.mod_lt _ (by omega)
          interval_cases (i.1 % 3) <;> interval_cases (r % 3) <;> simp [smallQBinom]
        rw [hz, zero_mul]
      · rw [hx ⟨i.1 - r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), mul_zero]
    · rfl
  · -- x10 2 = -y6 0 after F r
    simp only [weylF, dualF, LinearMap.coe_mk, AddHom.coe_mk]
    interval_cases r
    · simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte, Nat.sub_zero,
        qBinom_ofNat_zeta3]; norm_num [smallQBinom]; exact h2
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
  · -- 2 * x10 5 = -y6 3 after F r
    simp only [weylF, dualF, LinearMap.coe_mk, AddHom.coe_mk]
    interval_cases r
    · simp only [Nat.zero_le, ↓reduceDIte, Nat.sub_zero,
        qBinom_ofNat_zeta3]; norm_num [smallQBinom]; exact h5
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide)]
      have hq1 : qBinom ζ ((5 : Fin 11).1 : ℤ) 3 = 1 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      have hq2 : qBinom ζ ((6 - ((3 : Fin 7).1 - 3) : ℕ) : ℤ) 3 = 2 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      rw [hq1, hq2]; change 2 * (1 * x10 2) = -(2 * y6 0); linear_combination 2 * h2
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
  · -- x10 8 = -y6 6 after F r
    simp only [weylF, dualF, LinearMap.coe_mk, AddHom.coe_mk]
    interval_cases r
    · simp only [Nat.zero_le, ↓reduceDIte, Nat.sub_zero,
        qBinom_ofNat_zeta3]; norm_num [smallQBinom]; exact h8
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide)]
      have hq1 : qBinom ζ ((8 : Fin 11).1 : ℤ) 3 = 2 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      have hq2 : qBinom ζ ((6 - ((6 : Fin 7).1 - 3) : ℕ) : ℤ) 3 = 1 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      rw [hq1, hq2]; change 2 * x10 5 = -(1 * y6 3); linear_combination h5
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide),
        hx _ (by decide) (by decide) (by decide), hy _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_pos (by decide)]
      have hq1 : qBinom ζ ((8 : Fin 11).1 : ℤ) 6 = 1 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      have hq2 : qBinom ζ ((6 - ((6 : Fin 7).1 - 6) : ℕ) : ℤ) 6 = 1 := by
        rw [qBinom_ofNat_zeta3]; norm_num [smallQBinom]
      rw [hq1, hq2]; change 1 * x10 2 = -(1 * y6 0); linear_combination h2
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_pos (by decide), dif_neg (by decide),
        hx _ (by decide) (by decide) (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring
    · rw [dif_neg (by decide), dif_neg (by decide)]; ring

/-- The 3-dimensional diagonal `L(6)` submodule `K_D ≤ SSub ≤ DSpace`. -/
private def KDSub : Submodule ℂ DSpace where
  carrier := {x | x.1 = 0 ∧ x.2.2.2 = 0 ∧ KDProp x.2.1 x.2.2.1}
  add_mem' ha hb := by
    rcases ha with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rcases hb with ⟨b1, b2, b3, b4, b5, b6, b7⟩
    refine ⟨by simp [a1, b1], by simp [a2, b2],
      fun i h0 h3 h6 ↦ by simp [a3 i h0 h3 h6, b3 i h0 h3 h6],
      fun i h2 h5 h8 ↦ by simp [a4 i h2 h5 h8, b4 i h2 h5 h8],
      by simp [a5, b5]; ring, by simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]; linear_combination a6 + b6,
      by simp [a7, b7]; ring⟩
  zero_mem' := by simp [KDProp]
  smul_mem' c x hx := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨by simp [h1], by simp [h2],
      fun i h0 h3' h6' ↦ by simp [h3 i h0 h3' h6'],
      fun i h2' h5' h8' ↦ by simp [h4 i h2' h5' h8'],
      by simp [h5], by simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; linear_combination c * h6,
      by simp [h7]⟩

private lemma KDSub_isSubmodule : ρD.IsSubmodule KDSub := by
  refine ⟨?_, ?_, ?_⟩
  · intro r x hx
    rcases hx with ⟨h1, h2, hkd⟩
    exact ⟨by simp [ρD, prodModule, weylModule, h1],
      by simp [ρD, prodModule, dualWeylModule, h2],
      KDProp_closed_E r x.2.1 x.2.2.1 hkd⟩
  · intro r x hx
    rcases hx with ⟨h1, h2, hkd⟩
    exact ⟨by simp [ρD, prodModule, weylModule, h1],
      by simp [ρD, prodModule, dualWeylModule, h2],
      KDProp_closed_F r x.2.1 x.2.2.1 hkd⟩
  · intro f hf m
    have heq_of_wt (φ : DSpace →ₗ[ℂ] ℂ) (w : ℤ)
        (hφ : ∀ k : ℤ, k ≠ w → ∀ v ∈ ρD.weightSpace k, φ v = 0)
        (hzero : φ (DirectSum.coeAddMonoidHom ρD.weightSpace f) = 0) :
        φ (f m : DSpace) = 0 := by
      rw [directSum_coord_eq ρD φ w hφ f m, hzero]
      split_ifs <;> rfl
    rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i
      exact heq_of_wt
        { toFun := fun v ↦ v.1 i
          map_add' := fun u v ↦ rfl
          map_smul' := fun c v ↦ rfl } (4 - 2 * (i.1 : ℤ))
        (fun k hk v hv ↦ hv.1 i (by omega))
        (by simpa using congrFun h1 i)
    · funext i
      exact heq_of_wt
        { toFun := fun v ↦ v.2.2.2 i
          map_add' := fun u v ↦ rfl
          map_smul' := fun c v ↦ rfl } (12 - 2 * (i.1 : ℤ))
        (fun k hk v hv ↦ hv.2.2.2 i (by omega))
        (by simpa using congrFun h2 i)
    · intro i hi0 hi3 hi6
      exact heq_of_wt
        { toFun := fun v ↦ v.2.1 i
          map_add' := fun u v ↦ rfl
          map_smul' := fun c v ↦ rfl } (6 - 2 * (i.1 : ℤ))
        (fun k hk v hv ↦ hv.2.1 i (by omega))
        (h3 i hi0 hi3 hi6)
    · intro i hi2 hi5 hi8
      exact heq_of_wt
        { toFun := fun v ↦ v.2.2.1 i
          map_add' := fun u v ↦ rfl
          map_smul' := fun c v ↦ rfl } (10 - 2 * (i.1 : ℤ))
        (fun k hk v hv ↦ hv.2.2.1 i (by omega))
        (h4 i hi2 hi5 hi8)
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.2.1 2 - (-v.2.1 0)
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } 6
        (fun k hk v hv ↦ by simp [hv.2.1 0 (by simp; omega), hv.2.2.1 2 (by simp; omega)])
        (sub_eq_zero.mpr h5))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ 2 * v.2.2.1 5 - (-v.2.1 3)
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } 0
        (fun k hk v hv ↦ by simp [hv.2.1 3 (by simp; omega), hv.2.2.1 5 (by simp; omega)])
        (sub_eq_zero.mpr h6))
    · exact sub_eq_zero.mp (heq_of_wt
        { toFun := fun v ↦ v.2.2.1 8 - (-v.2.1 6)
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring } (-6)
        (fun k hk v hv ↦ by simp [hv.2.1 6 (by simp; omega), hv.2.2.1 8 (by simp; omega)])
        (sub_eq_zero.mpr h7))

private def ρS : LusztigSl2Module ζ SSub := subModule ρD SSub SSub_isSubmodule

private def KSub : Submodule ℂ SSub := KDSub.comap SSub.subtype

private lemma KSub_isSubmodule : ρS.IsSubmodule KSub := by
  refine ⟨fun r v hv ↦ KDSub_isSubmodule.1 r v.1 hv, fun r v hv ↦ KDSub_isSubmodule.2.1 r v.1 hv, ?_⟩
  intro f hf m
  let inc : (⨁ m : ℤ, ρS.weightSpace m) →+ (⨁ m : ℤ, ρD.weightSpace m) :=
    DirectSum.map (fun m ↦
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl })
  have hinc : DirectSum.coeAddMonoidHom ρD.weightSpace (inc f) =
      (DirectSum.coeAddMonoidHom ρS.weightSpace f : DSpace) := by
    change ((DirectSum.coeAddMonoidHom ρD.weightSpace).comp inc) f =
      (SSub.subtype.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom ρS.weightSpace)) f
    congr 1
    apply DirectSum.addHom_ext
    intro k x
    simp [inc]
  have hmem : DirectSum.coeAddMonoidHom ρD.weightSpace (inc f) ∈ KDSub := by
    rw [hinc]; exact hf
  have hm := KDSub_isSubmodule.2.2 (inc f) hmem m
  exact hm

abbrev M21 := SSub ⧸ KSub

private def ρM : LusztigSl2Module ζ M21 := quotModule ρS KSub KSub_isSubmodule

/-! ## Part 7: Explicit basis, weight-0 dimension `≥ 3`, indecomposability, and disproof -/

private def mkS (x4 : Fin 5 → ℂ) (y6 : Fin 7 → ℂ) (x10 : Fin 11 → ℂ) (y12 : Fin 13 → ℂ)
    (h1 : S1Prop x4 y6) (h2 : S2Prop x10 y12) : SSub :=
  ⟨(x4, y6, x10, y12), ⟨h1, h2⟩⟩

private def mkM (x4 : Fin 5 → ℂ) (y6 : Fin 7 → ℂ) (x10 : Fin 11 → ℂ) (y12 : Fin 13 → ℂ)
    (h1 : S1Prop x4 y6) (h2 : S2Prop x10 y12) : M21 :=
  KSub.mkQ (mkS x4 y6 x10 y12 h1 h2)

-- The 21 basis representatives in SSub and their images in M21
private def r0 : SSub := mkS (Pi.single 2 1) 0 0 0 (by simp [S1Prop]) (by simp [S2Prop])
private def r1 : SSub := mkS 0 (Pi.single 0 1) 0 0 (by simp [S1Prop]) (by simp [S2Prop])
private def r2 : SSub := mkS 0 (Pi.single 3 1) 0 0 (by simp [S1Prop]) (by simp [S2Prop])
private def r3 : SSub := mkS 0 (Pi.single 6 1) 0 0 (by simp [S1Prop]) (by simp [S2Prop])
private def r4 : SSub := mkS 0 0 0 (Pi.single 0 1) (by simp [S1Prop]) (by simp [S2Prop])
private def r5 : SSub := mkS 0 0 0 (Pi.single 3 1) (by simp [S1Prop]) (by simp [S2Prop])
private def r6 : SSub := mkS 0 0 0 (Pi.single 6 1) (by simp [S1Prop]) (by simp [S2Prop])
private def r7 : SSub := mkS 0 0 0 (Pi.single 9 1) (by simp [S1Prop]) (by simp [S2Prop])
private def r8 : SSub := mkS 0 0 0 (Pi.single 12 1) (by simp [S1Prop]) (by simp [S2Prop])
private def r9 : SSub := mkS (Pi.single 0 1) (Pi.single 1 1) 0 0 (by simp [S1Prop]) (by simp [S2Prop])
private def r10 : SSub := mkS (Pi.single 1 1) (Pi.single 2 (-1)) 0 0 (by simp [S1Prop]) (by simp [S2Prop])
private def r11 : SSub := mkS (Pi.single 3 1) (Pi.single 4 1) 0 0 (by simp [S1Prop]) (by simp [S2Prop])
private def r12 : SSub := mkS (Pi.single 4 1) (Pi.single 5 (-1)) 0 0 (by simp [S1Prop]) (by simp [S2Prop])
private def r13 : SSub := mkS 0 0 (Pi.single 0 1) (Pi.single 1 1) (by simp [S1Prop]) (by simp [S2Prop])
private def r14 : SSub := mkS 0 0 (Pi.single 1 1) (Pi.single 2 (-1)) (by simp [S1Prop]) (by simp [S2Prop])
private def r15 : SSub := mkS 0 0 (Pi.single 3 1) (Pi.single 4 3) (by simp [S1Prop]) (by simp [S2Prop])
private def r16 : SSub := mkS 0 0 (Pi.single 4 1) (Pi.single 5 (-3)) (by simp [S1Prop]) (by simp [S2Prop])
private def r17 : SSub := mkS 0 0 (Pi.single 6 1) (Pi.single 7 3) (by simp [S1Prop]) (by simp [S2Prop])
private def r18 : SSub := mkS 0 0 (Pi.single 7 1) (Pi.single 8 (-3)) (by simp [S1Prop]) (by simp [S2Prop])
private def r19 : SSub := mkS 0 0 (Pi.single 9 1) (Pi.single 10 1) (by simp [S1Prop]) (by simp [S2Prop])
private def r20 : SSub := mkS 0 0 (Pi.single 10 1) (Pi.single 11 (-1)) (by simp [S1Prop]) (by simp [S2Prop])

private def b0 : M21 := KSub.mkQ r0
private def b1 : M21 := KSub.mkQ r1
private def b2 : M21 := KSub.mkQ r2
private def b3 : M21 := KSub.mkQ r3
private def b4 : M21 := KSub.mkQ r4
private def b5 : M21 := KSub.mkQ r5
private def b6 : M21 := KSub.mkQ r6
private def b7 : M21 := KSub.mkQ r7
private def b8 : M21 := KSub.mkQ r8
private def b9 : M21 := KSub.mkQ r9
private def b10 : M21 := KSub.mkQ r10
private def b11 : M21 := KSub.mkQ r11
private def b12 : M21 := KSub.mkQ r12
private def b13 : M21 := KSub.mkQ r13
private def b14 : M21 := KSub.mkQ r14
private def b15 : M21 := KSub.mkQ r15
private def b16 : M21 := KSub.mkQ r16
private def b17 : M21 := KSub.mkQ r17
private def b18 : M21 := KSub.mkQ r18
private def b19 : M21 := KSub.mkQ r19
private def b20 : M21 := KSub.mkQ r20

private lemma mkQ_eq_iff {u v : SSub} : KSub.mkQ u = KSub.mkQ v ↔ (u.1 - v.1) ∈ KDSub := by
  rw [← sub_eq_zero, ← map_sub]
  exact Submodule.Quotient.mk_eq_zero KSub

private lemma b0_mem_wt0 : b0 ∈ ρM.weightSpace 0 := by
  refine ⟨r0, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i hi; dsimp [r0, mkS]; apply Pi.single_eq_of_ne; intro heq; subst heq; simp at hi
  · intro i _; rfl
  · intro i _; rfl
  · intro i _; rfl

private lemma b2_mem_wt0 : b2 ∈ ρM.weightSpace 0 := by
  refine ⟨r2, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i _; rfl
  · intro i hi; dsimp [r2, mkS]; apply Pi.single_eq_of_ne; intro heq; subst heq; simp at hi
  · intro i _; rfl
  · intro i _; rfl

private lemma b6_mem_wt0 : b6 ∈ ρM.weightSpace 0 := by
  refine ⟨r6, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i _; rfl
  · intro i _; rfl
  · intro i _; rfl
  · intro i hi; dsimp [r6, mkS]; apply Pi.single_eq_of_ne; intro heq; subst heq; simp at hi

private lemma b4_mem_wt12 : b4 ∈ ρM.weightSpace 12 := by
  refine ⟨r4, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i _; rfl
  · intro i _; rfl
  · intro i _; rfl
  · intro i hi; dsimp [r4, mkS]; apply Pi.single_eq_of_ne; intro heq; subst heq; simp at hi

private lemma b13_mem_wt10 : b13 ∈ ρM.weightSpace 10 := by
  refine ⟨r13, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i _; rfl
  · intro i _; rfl
  · intro i hi; dsimp [r13, mkS]; apply Pi.single_eq_of_ne; intro heq; subst heq; simp at hi
  · intro i hi; dsimp [r13, mkS]; apply Pi.single_eq_of_ne; intro heq; subst heq; simp at hi

private lemma b9_mem_wt4 : b9 ∈ ρM.weightSpace 4 := by
  refine ⟨r9, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i hi; dsimp [r9, mkS]; apply Pi.single_eq_of_ne; intro heq; subst heq; simp at hi
  · intro i hi; dsimp [r9, mkS]; apply Pi.single_eq_of_ne; intro heq; subst heq; simp at hi
  · intro i _; rfl
  · intro i _; rfl

private lemma b4_ne_zero : b4 ≠ 0 := by
  intro h
  have hkd : r4.1 ∈ KDSub := (Submodule.Quotient.mk_eq_zero KSub).mp h
  have h0 := congrFun hkd.2.1 0
  simp [r4, mkS] at h0

private lemma b13_ne_zero : b13 ≠ 0 := by
  intro h
  have hkd : r13.1 ∈ KDSub := (Submodule.Quotient.mk_eq_zero KSub).mp h
  have h0 := congrFun hkd.2.1 1
  simp [r13, mkS] at h0

private lemma b1_ne_zero : b1 ≠ 0 := by
  intro h
  have hkd : r1.1 ∈ KDSub := (Submodule.Quotient.mk_eq_zero KSub).mp h
  have h0 := hkd.2.2.2.2.1
  simp [r1, mkS] at h0

/-- Weight space `M_0` has dimension at least `3`, witnessed by `b0, b2, b6`. -/
private lemma weightSpace_zero_finrank_ge_three : 3 ≤ Module.finrank ℂ (ρM.weightSpace 0) := by
  let v : Fin 3 → ρM.weightSpace 0 := ![⟨b0, b0_mem_wt0⟩, ⟨b2, b2_mem_wt0⟩, ⟨b6, b6_mem_wt0⟩]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • b0 + c 1 • b2 + c 2 • b6 = 0 := by
      have hval := congrArg Subtype.val hc
      simpa [v, Fin.sum_univ_three, add_assoc] using hval
    have hrep : (c 0 • r0 + c 1 • r2 + c 2 • r6).1 ∈ KDSub := by
      have hq : KSub.mkQ (c 0 • r0 + c 1 • r2 + c 2 • r6) = 0 := by
        simpa [b0, b2, b6, map_add, map_smul] using hsum
      exact (Submodule.Quotient.mk_eq_zero KSub).mp hq
    have hc0 : c 0 = 0 := by
      have h := congrFun hrep.1 2
      simp [r0, r2, r6, mkS] at h
      exact h
    have hc2 : c 2 = 0 := by
      have h := congrFun hrep.2.1 6
      simp [r0, r2, r6, mkS] at h
      exact h
    have hc1 : c 1 = 0 := by
      have h := hrep.2.2.2.2.2.1
      simp [r0, r2, r6, mkS] at h
      exact h
    intro i
    fin_cases i <;> assumption
  simpa using hli.fintype_card_le_finrank

private abbrev basisSet : Set M21 :=
  {b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12,
   b13, b14, b15, b16, b17, b18, b19, b20}

private def decompA (u : DSpace) : SSub :=
  u.1 2 • r0 + u.1 0 • r9 + u.1 1 • r10 + u.1 3 • r11 + u.1 4 • r12

private def decompB (u : DSpace) : SSub :=
  (u.2.1 0 + u.2.2.1 2) • r1 + (u.2.1 3 + 2 * u.2.2.1 5) • r2 + (u.2.1 6 + u.2.2.1 8) • r3

private def decompC (u : DSpace) : SSub :=
  u.2.2.2 0 • r4 + u.2.2.2 3 • r5 + u.2.2.2 6 • r6 + u.2.2.2 9 • r7 + u.2.2.2 12 • r8

private def decompE (u : DSpace) : SSub :=
  u.2.2.1 0 • r13 + u.2.2.1 1 • r14 + u.2.2.1 3 • r15 + u.2.2.1 4 • r16 +
  u.2.2.1 6 • r17 + u.2.2.1 7 • r18 + u.2.2.1 9 • r19 + u.2.2.1 10 • r20

private lemma decompA_mem_span (u : DSpace) : KSub.mkQ (decompA u) ∈ Submodule.span ℂ basisSet := by
  simp only [decompA, map_add, map_smul]
  repeat' apply Submodule.add_mem
  all_goals apply Submodule.smul_mem
  all_goals apply Submodule.subset_span
  all_goals simp [basisSet, b0, b9, b10, b11, b12]

private lemma decompB_mem_span (u : DSpace) : KSub.mkQ (decompB u) ∈ Submodule.span ℂ basisSet := by
  simp only [decompB, map_add, map_smul]
  repeat' apply Submodule.add_mem
  all_goals apply Submodule.smul_mem
  all_goals apply Submodule.subset_span
  all_goals simp [basisSet, b1, b2, b3]

private lemma decompC_mem_span (u : DSpace) : KSub.mkQ (decompC u) ∈ Submodule.span ℂ basisSet := by
  simp only [decompC, map_add, map_smul]
  repeat' apply Submodule.add_mem
  all_goals apply Submodule.smul_mem
  all_goals apply Submodule.subset_span
  all_goals simp [basisSet, b4, b5, b6, b7, b8]

private lemma decompE_mem_span (u : DSpace) : KSub.mkQ (decompE u) ∈ Submodule.span ℂ basisSet := by
  simp only [decompE, map_add, map_smul]
  repeat' apply Submodule.add_mem
  all_goals apply Submodule.smul_mem
  all_goals apply Submodule.subset_span
  all_goals simp [basisSet, b13, b14, b15, b16, b17, b18, b19, b20]

private lemma decompA_coords (u : DSpace) :
    (decompA u).1.1 = u.1 ∧
    (decompA u).1.2.1 0 = 0 ∧ (decompA u).1.2.1 1 = u.1 0 ∧ (decompA u).1.2.1 2 = -u.1 1 ∧
    (decompA u).1.2.1 3 = 0 ∧ (decompA u).1.2.1 4 = u.1 3 ∧ (decompA u).1.2.1 5 = -u.1 4 ∧
    (decompA u).1.2.1 6 = 0 ∧
    (decompA u).1.2.2.1 = 0 ∧ (decompA u).1.2.2.2 = 0 := by
  refine ⟨by funext i; fin_cases i <;> simp [decompA, r0, r9, r10, r11, r12, mkS],
    by simp [decompA, r0, r9, r10, r11, r12, mkS],
    by simp [decompA, r0, r9, r10, r11, r12, mkS],
    by simp [decompA, r0, r9, r10, r11, r12, mkS],
    by simp [decompA, r0, r9, r10, r11, r12, mkS],
    by simp [decompA, r0, r9, r10, r11, r12, mkS],
    by simp [decompA, r0, r9, r10, r11, r12, mkS],
    by simp [decompA, r0, r9, r10, r11, r12, mkS],
    by simp [decompA, r0, r9, r10, r11, r12, mkS],
    by simp [decompA, r0, r9, r10, r11, r12, mkS]⟩

private lemma decompB_coords (u : DSpace) :
    (decompB u).1.1 = 0 ∧
    (decompB u).1.2.1 0 = u.2.1 0 + u.2.2.1 2 ∧ (decompB u).1.2.1 1 = 0 ∧
    (decompB u).1.2.1 2 = 0 ∧ (decompB u).1.2.1 3 = u.2.1 3 + 2 * u.2.2.1 5 ∧
    (decompB u).1.2.1 4 = 0 ∧ (decompB u).1.2.1 5 = 0 ∧
    (decompB u).1.2.1 6 = u.2.1 6 + u.2.2.1 8 ∧
    (decompB u).1.2.2.1 = 0 ∧ (decompB u).1.2.2.2 = 0 := by
  refine ⟨by simp [decompB, r1, r2, r3, mkS],
    by simp [decompB, r1, r2, r3, mkS], by simp [decompB, r1, r2, r3, mkS],
    by simp [decompB, r1, r2, r3, mkS], by simp [decompB, r1, r2, r3, mkS],
    by simp [decompB, r1, r2, r3, mkS], by simp [decompB, r1, r2, r3, mkS],
    by simp [decompB, r1, r2, r3, mkS], by simp [decompB, r1, r2, r3, mkS],
    by simp [decompB, r1, r2, r3, mkS]⟩

private lemma decompC_coords (u : DSpace) :
    (decompC u).1.1 = 0 ∧ (decompC u).1.2.1 = 0 ∧ (decompC u).1.2.2.1 = 0 ∧
    (decompC u).1.2.2.2 0 = u.2.2.2 0 ∧ (decompC u).1.2.2.2 3 = u.2.2.2 3 ∧
    (decompC u).1.2.2.2 6 = u.2.2.2 6 ∧ (decompC u).1.2.2.2 9 = u.2.2.2 9 ∧
    (decompC u).1.2.2.2 12 = u.2.2.2 12 ∧
    (∀ i : Fin 13, i ≠ 0 → i ≠ 3 → i ≠ 6 → i ≠ 9 → i ≠ 12 → (decompC u).1.2.2.2 i = 0) := by
  refine ⟨by simp [decompC, r4, r5, r6, r7, r8, mkS],
    by simp [decompC, r4, r5, r6, r7, r8, mkS], by simp [decompC, r4, r5, r6, r7, r8, mkS],
    by simp [decompC, r4, r5, r6, r7, r8, mkS], by simp [decompC, r4, r5, r6, r7, r8, mkS],
    by simp [decompC, r4, r5, r6, r7, r8, mkS], by simp [decompC, r4, r5, r6, r7, r8, mkS],
    by simp [decompC, r4, r5, r6, r7, r8, mkS],
    fun i h0 h3 h6 h9 h12 ↦ by
      simp [decompC, r4, r5, r6, r7, r8, mkS, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h3,
        Pi.single_eq_of_ne h6, Pi.single_eq_of_ne h9, Pi.single_eq_of_ne h12]⟩

private lemma decompE_coords_1 (u : DSpace) :
    (decompE u).1.1 = 0 ∧ (decompE u).1.2.1 = 0 ∧
    (decompE u).1.2.2.1 2 = 0 ∧ (decompE u).1.2.2.1 5 = 0 ∧ (decompE u).1.2.2.1 8 = 0 ∧
    (∀ i : Fin 11, i.1 ≠ 2 → i.1 ≠ 5 → i.1 ≠ 8 → (decompE u).1.2.2.1 i = u.2.2.1 i) := by
  refine ⟨by simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS],
    by simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS],
    by simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS],
    by simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS],
    by simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS],
    fun i h2 h5 h8 ↦ by
      fin_cases i
      · simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]
      · simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]
      · exact absurd rfl h2
      · simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]
      · simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]
      · exact absurd rfl h5
      · simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]
      · simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]
      · exact absurd rfl h8
      · simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]
      · simp [decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]⟩

private lemma decompE_coords_2 (s : SSub) :
    (decompC s.1).1.2.2.2 + (decompE s.1).1.2.2.2 = s.1.2.2.2 := by
  have ⟨_, _, _, hC0, hC3, hC6, hC9, hC12, hCz⟩ := decompC_coords s.1
  rcases s.2.2 with ⟨h5, h6, h7, h8, h9, h10, h11, h12⟩
  funext i; fin_cases i
  · simp [hC0, decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]
  · simp [hCz 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS, h5]
  · simp [hCz 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS, h6]
  · simp [hC3, decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]
  · simp [hCz 4 (by decide) (by decide) (by decide) (by decide) (by decide),
      decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS, h7]; ring
  · simp [hCz 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS, h8]; ring
  · simp [hC6, decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]
  · simp [hCz 7 (by decide) (by decide) (by decide) (by decide) (by decide),
      decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS, h9]; ring
  · simp [hCz 8 (by decide) (by decide) (by decide) (by decide) (by decide),
      decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS, h10]; ring
  · simp [hC9, decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]
  · simp [hCz 10 (by decide) (by decide) (by decide) (by decide) (by decide),
      decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS, h11]
  · simp [hCz 11 (by decide) (by decide) (by decide) (by decide) (by decide),
      decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS, h12]
  · simp [hC12, decompE, r13, r14, r15, r16, r17, r18, r19, r20, mkS]

/-- Every element of `M21` is a linear combination of `b0, ..., b20`. -/
private lemma mem_span_basis (x : M21) : x ∈ Submodule.span ℂ basisSet := by
  rcases Submodule.Quotient.mk_surjective KSub x with ⟨s, rfl⟩
  have ⟨hA1, hA20, hA21, hA22, hA23, hA24, hA25, hA26, hA3, hA4⟩ := decompA_coords s.1
  have ⟨hB1, hB20, hB21, hB22, hB23, hB24, hB25, hB26, hB3, hB4⟩ := decompB_coords s.1
  have ⟨hC1, hC2, hC3, _⟩ := decompC_coords s.1
  have ⟨hE1, hE2, hE32, hE35, hE38, hE3rest⟩ := decompE_coords_1 s.1
  have hCE4 := decompE_coords_2 s
  rcases s.2.1 with ⟨h1, h2, h3, h4⟩
  have heq : KSub.mkQ s = KSub.mkQ (decompA s.1 + decompB s.1 + decompC s.1 + decompE s.1) := by
    rw [mkQ_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Prod.fst_sub, Submodule.coe_add, Prod.fst_add, hA1, hB1, hC1, hE1, add_zero]
      exact sub_self s.1.1
    · simp only [Prod.snd_sub, Submodule.coe_add, Prod.snd_add, hA4, hB4, zero_add]
      rw [hCE4]; exact sub_self s.1.2.2.2
    · intro i hi0 hi3 hi6
      simp only [Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add, Prod.fst_add,
        hC2, hE2, add_zero, Pi.sub_apply, Pi.add_apply]
      fin_cases i
      · exact absurd rfl hi0
      · change s.1.2.1 1 - ((decompA s.1).1.2.1 1 + (decompB s.1).1.2.1 1) = 0
        rw [hA21, hB21, h1]; ring
      · change s.1.2.1 2 - ((decompA s.1).1.2.1 2 + (decompB s.1).1.2.1 2) = 0
        rw [hA22, hB22, h2]; ring
      · exact absurd rfl hi3
      · change s.1.2.1 4 - ((decompA s.1).1.2.1 4 + (decompB s.1).1.2.1 4) = 0
        rw [hA24, hB24, h3]; ring
      · change s.1.2.1 5 - ((decompA s.1).1.2.1 5 + (decompB s.1).1.2.1 5) = 0
        rw [hA25, hB25, h4]; ring
      · exact absurd rfl hi6
    · intro i hi2 hi5 hi8
      simp only [Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add, Prod.fst_add,
        hA3, hB3, hC3, zero_add, Pi.sub_apply]
      rw [hE3rest i hi2 hi5 hi8, sub_self]
    · simp only [Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add, Prod.fst_add,
        hC2, hE2, hA3, hB3, hC3, add_zero, zero_add, Pi.sub_apply, Pi.add_apply,
        hA20, hB20, hE32]; ring
    · simp only [Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add, Prod.fst_add,
        hC2, hE2, hA3, hB3, hC3, add_zero, zero_add, Pi.sub_apply, Pi.add_apply,
        hA23, hB23, hE35]; ring
    · simp only [Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add, Prod.fst_add,
        hC2, hE2, hA3, hB3, hC3, add_zero, zero_add, Pi.sub_apply, Pi.add_apply,
        hA26, hB26, hE38]; ring
  change KSub.mkQ s ∈ Submodule.span ℂ basisSet
  rw [heq, map_add, map_add, map_add]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (decompA_mem_span s.1) (decompB_mem_span s.1))
      (decompC_mem_span s.1))
    (decompE_mem_span s.1)

-- Weight-space characterization for weights 12, 10, and 4
private lemma mem_wt12_eq {x : M21} (hx : x ∈ ρM.weightSpace 12) :
    ∃ c : ℂ, x = c • b4 := by
  rcases hx with ⟨s, ⟨hs4, hs6, hs10, hs12⟩, rfl⟩
  simp only [Submodule.coe_subtype] at hs4 hs6 hs10 hs12
  refine ⟨s.1.2.2.2 0, ?_⟩
  rw [show s.1.2.2.2 0 • b4 = KSub.mkQ (s.1.2.2.2 0 • r4) by simp [b4], mkQ_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; simp only [Prod.fst_sub, SetLike.val_smul, Prod.smul_fst, r4, mkS, smul_zero,
      sub_zero]; exact hs4 i (by omega)
  · funext i
    simp only [Prod.snd_sub, SetLike.val_smul, Prod.smul_snd, r4, mkS, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [Pi.single_eq_of_ne hi, mul_zero, sub_zero]
      exact hs12 i (by intro heq; apply hi; apply Fin.ext; simp only [Fin.val_zero]; omega)
  · intro i _ _ _; simp only [Prod.snd_sub, Prod.fst_sub, SetLike.val_smul, Prod.smul_snd,
      Prod.smul_fst, r4, mkS, smul_zero, sub_zero]; exact hs6 i (by omega)
  · intro i _ _ _; simp only [Prod.snd_sub, Prod.fst_sub, SetLike.val_smul, Prod.smul_snd,
      Prod.smul_fst, r4, mkS, smul_zero, sub_zero]; exact hs10 i (by omega)
  · simp only [Prod.snd_sub, Prod.fst_sub, SetLike.val_smul, Prod.smul_snd, Prod.smul_fst,
      r4, mkS, smul_zero, sub_zero]; rw [hs6 0 (by simp), hs10 2 (by simp)]; ring
  · simp only [Prod.snd_sub, Prod.fst_sub, SetLike.val_smul, Prod.smul_snd, Prod.smul_fst,
      r4, mkS, smul_zero, sub_zero]; rw [hs6 3 (by simp), hs10 5 (by simp)]; ring
  · simp only [Prod.snd_sub, Prod.fst_sub, SetLike.val_smul, Prod.smul_snd, Prod.smul_fst,
      r4, mkS, smul_zero, sub_zero]; rw [hs6 6 (by simp), hs10 8 (by simp)]; ring

private lemma mem_wt10_eq {x : M21} (hx : x ∈ ρM.weightSpace 10) :
    ∃ c : ℂ, x = c • b13 := by
  rcases hx with ⟨s, ⟨hs4, hs6, hs10, hs12⟩, rfl⟩
  simp only [Submodule.coe_subtype] at hs4 hs6 hs10 hs12
  refine ⟨s.1.2.2.1 0, ?_⟩
  rw [show s.1.2.2.1 0 • b13 = KSub.mkQ (s.1.2.2.1 0 • r13) by simp [b13], mkQ_eq_iff]
  have h5 := s.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; simp only [Prod.fst_sub, SetLike.val_smul, Prod.smul_fst, r13, mkS, smul_zero,
      sub_zero]; exact hs4 i (by omega)
  · funext i
    simp only [Prod.snd_sub, SetLike.val_smul, Prod.smul_snd, r13, mkS, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 1
    · subst hi; simp [h5]
    · rw [Pi.single_eq_of_ne hi, mul_zero, sub_zero]
      exact hs12 i (by intro heq; apply hi; apply Fin.ext; simp only [Fin.val_one]; omega)
  · intro i _ _ _; simp only [Prod.snd_sub, Prod.fst_sub, SetLike.val_smul, Prod.smul_snd,
      Prod.smul_fst, r13, mkS, smul_zero, sub_zero]; exact hs6 i (by omega)
  · intro i _ _ _
    simp only [Prod.snd_sub, Prod.fst_sub, SetLike.val_smul, Prod.smul_snd, Prod.smul_fst,
      r13, mkS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [Pi.single_eq_of_ne hi, mul_zero, sub_zero]
      exact hs10 i (by intro heq; apply hi; apply Fin.ext; simp only [Fin.val_zero]; omega)
  · simp only [Prod.snd_sub, Prod.fst_sub, SetLike.val_smul, Prod.smul_snd, Prod.smul_fst,
      r13, mkS, smul_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hs6 0 (by simp), hs10 2 (by simp), Pi.single_eq_of_ne (by decide)]; simp
  · simp only [Prod.snd_sub, Prod.fst_sub, SetLike.val_smul, Prod.smul_snd, Prod.smul_fst,
      r13, mkS, smul_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hs6 3 (by simp), hs10 5 (by simp), Pi.single_eq_of_ne (by decide)]; simp
  · simp only [Prod.snd_sub, Prod.fst_sub, SetLike.val_smul, Prod.smul_snd, Prod.smul_fst,
      r13, mkS, smul_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hs6 6 (by simp), hs10 8 (by simp), Pi.single_eq_of_ne (by decide)]; simp

private lemma mem_wt4_eq {x : M21} (hx : x ∈ ρM.weightSpace 4) :
    ∃ α β : ℂ, x = α • b9 + β • b15 := by
  rcases hx with ⟨s, ⟨hs4, hs6, hs10, hs12⟩, rfl⟩
  simp only [Submodule.coe_subtype] at hs4 hs6 hs10 hs12
  refine ⟨s.1.1 0, s.1.2.2.1 3, ?_⟩
  rw [show s.1.1 0 • b9 + s.1.2.2.1 3 • b15 = KSub.mkQ (s.1.1 0 • r9 + s.1.2.2.1 3 • r15) by
    simp [b9, b15], mkQ_eq_iff]
  have h1 := s.2.1.1
  have h7 := s.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    simp only [Prod.fst_sub, Submodule.coe_add, Prod.fst_add, SetLike.val_smul, Prod.smul_fst,
      r9, r15, mkS, smul_zero, add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [Pi.single_eq_of_ne hi, mul_zero, sub_zero]
      exact hs4 i (by intro heq; apply hi; apply Fin.ext; simp only [Fin.val_zero]; omega)
  · funext i
    simp only [Prod.snd_sub, Submodule.coe_add, Prod.snd_add, SetLike.val_smul, Prod.smul_snd,
      r9, r15, mkS, smul_zero, zero_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 4
    · subst hi; simp [h7]; ring
    · rw [Pi.single_eq_of_ne hi, mul_zero, sub_zero]
      exact hs12 i (by intro heq; apply hi; apply Fin.ext; change i.1 = 4; omega)
  · intro i _ _ _
    simp only [Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add, Prod.fst_add,
      SetLike.val_smul, Prod.smul_snd, Prod.smul_fst, r9, r15, mkS, smul_zero, add_zero,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 1
    · subst hi; simp [h1]
    · rw [Pi.single_eq_of_ne hi, mul_zero, sub_zero]
      exact hs6 i (by intro heq; apply hi; apply Fin.ext; simp only [Fin.val_one]; omega)
  · intro i _ _ _
    simp only [Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add, Prod.fst_add,
      SetLike.val_smul, Prod.smul_snd, Prod.smul_fst, r9, r15, mkS, smul_zero, zero_add,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 3
    · subst hi; simp
    · rw [Pi.single_eq_of_ne hi, mul_zero, sub_zero]
      exact hs10 i (by intro heq; apply hi; apply Fin.ext; change i.1 = 3; omega)
  · simp only [Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add, Prod.fst_add,
      SetLike.val_smul, Prod.smul_snd, Prod.smul_fst, r9, r15, mkS, smul_zero, add_zero, zero_add,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hs6 0 (by simp), hs10 2 (by simp), Pi.single_eq_of_ne (by decide),
      Pi.single_eq_of_ne (by decide)]; ring
  · simp only [Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add, Prod.fst_add,
      SetLike.val_smul, Prod.smul_snd, Prod.smul_fst, r9, r15, mkS, smul_zero, add_zero, zero_add,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hs6 3 (by simp), hs10 5 (by simp), Pi.single_eq_of_ne (by decide),
      Pi.single_eq_of_ne (by decide)]; ring
  · simp only [Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add, Prod.fst_add,
      SetLike.val_smul, Prod.smul_snd, Prod.smul_fst, r9, r15, mkS, smul_zero, add_zero, zero_add,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hs6 6 (by simp), hs10 8 (by simp), Pi.single_eq_of_ne (by decide),
      Pi.single_eq_of_ne (by decide)]; ring

-- Fast single-basis action lemmas for `weylE`, `weylF`, `dualE`, `dualF`
private lemma weylE_single_apply (q : ℂ) (N r : ℕ) (k : Fin (N + 1)) (c : ℂ) :
    weylE q N r (Pi.single k c) =
      if h : r ≤ k.1 then
        Pi.single ⟨k.1 - r, by omega⟩ (qBinom q ((N - k.1 + r : ℕ) : ℤ) r * c)
      else 0 := by
  funext i
  simp only [weylE, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hr : r ≤ k.1
  · rw [dif_pos hr]
    by_cases hi : i.1 + r = k.1
    · have h1 : i.1 + r ≤ N := by omega
      have h2 : (⟨i.1 + r, by omega⟩ : Fin (N + 1)) = k := Fin.ext hi
      have h3 : i = ⟨k.1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
      have h4 : N - i.1 = N - k.1 + r := by omega
      rw [dif_pos h1, h2, h4, Pi.single_eq_same, h3, Pi.single_eq_same]
    · have h3 : i ≠ ⟨k.1 - r, by omega⟩ := by
        intro heq; apply hi; have h := congrArg Fin.val heq; dsimp at h; omega
      rw [Pi.single_eq_of_ne h3]
      split_ifs with h1
      · have h2 : (⟨i.1 + r, by omega⟩ : Fin (N + 1)) ≠ k := by
          intro heq; apply hi; exact congrArg Fin.val heq
        rw [Pi.single_eq_of_ne h2, mul_zero]
      · rfl
  · rw [dif_neg hr]
    split_ifs with h1
    · have h2 : (⟨i.1 + r, by omega⟩ : Fin (N + 1)) ≠ k := by
        intro heq; apply hr; have h := congrArg Fin.val heq; dsimp at h; omega
      rw [Pi.single_eq_of_ne h2, mul_zero]; rfl
    · rfl

private lemma weylF_single_apply (q : ℂ) (N s : ℕ) (k : Fin (N + 1)) (c : ℂ) :
    weylF q N s (Pi.single k c) =
      if h : k.1 + s ≤ N then
        Pi.single ⟨k.1 + s, by omega⟩ (qBinom q ((k.1 + s : ℕ) : ℤ) s * c)
      else 0 := by
  funext i
  simp only [weylF, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hs : k.1 + s ≤ N
  · rw [dif_pos hs]
    by_cases hi : i.1 = k.1 + s
    · have h1 : s ≤ i.1 := by omega
      have h2 : (⟨i.1 - s, by omega⟩ : Fin (N + 1)) = k := Fin.ext (by dsimp; omega)
      have h3 : i = ⟨k.1 + s, by omega⟩ := Fin.ext hi
      rw [dif_pos h1, h2, hi, Pi.single_eq_same, h3, Pi.single_eq_same]
    · have h3 : i ≠ ⟨k.1 + s, by omega⟩ := by
        intro heq; apply hi; exact congrArg Fin.val heq
      rw [Pi.single_eq_of_ne h3]
      split_ifs with h1
      · have h2 : (⟨i.1 - s, by omega⟩ : Fin (N + 1)) ≠ k := by
          intro heq; apply hi; have h := congrArg Fin.val heq; dsimp at h; omega
        rw [Pi.single_eq_of_ne h2, mul_zero]
      · rfl
  · rw [dif_neg hs]
    split_ifs with h1
    · have h2 : (⟨i.1 - s, by omega⟩ : Fin (N + 1)) ≠ k := by
        intro heq; apply hs; have h := congrArg Fin.val heq; dsimp at h; omega
      rw [Pi.single_eq_of_ne h2, mul_zero]; rfl
    · rfl

private lemma dualE_single_apply (q : ℂ) (N r : ℕ) (k : Fin (N + 1)) (c : ℂ) :
    dualE q N r (Pi.single k c) =
      if h : r ≤ k.1 then
        Pi.single ⟨k.1 - r, by omega⟩ (qBinom q (k.1 : ℤ) r * c)
      else 0 := by
  funext i
  simp only [dualE, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hr : r ≤ k.1
  · rw [dif_pos hr]
    by_cases hi : i.1 + r = k.1
    · have h1 : i.1 + r ≤ N := by omega
      have h2 : (⟨i.1 + r, by omega⟩ : Fin (N + 1)) = k := Fin.ext hi
      have h3 : i = ⟨k.1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [dif_pos h1, h2, hi, Pi.single_eq_same, h3, Pi.single_eq_same]
    · have h3 : i ≠ ⟨k.1 - r, by omega⟩ := by
        intro heq; apply hi; have h := congrArg Fin.val heq; dsimp at h; omega
      rw [Pi.single_eq_of_ne h3]
      split_ifs with h1
      · have h2 : (⟨i.1 + r, by omega⟩ : Fin (N + 1)) ≠ k := by
          intro heq; apply hi; exact congrArg Fin.val heq
        rw [Pi.single_eq_of_ne h2, mul_zero]
      · rfl
  · rw [dif_neg hr]
    split_ifs with h1
    · have h2 : (⟨i.1 + r, by omega⟩ : Fin (N + 1)) ≠ k := by
        intro heq; apply hr; have h := congrArg Fin.val heq; dsimp at h; omega
      rw [Pi.single_eq_of_ne h2, mul_zero]; rfl
    · rfl

private lemma dualF_single_apply (q : ℂ) (N s : ℕ) (k : Fin (N + 1)) (c : ℂ) :
    dualF q N s (Pi.single k c) =
      if h : k.1 + s ≤ N then
        Pi.single ⟨k.1 + s, by omega⟩ (qBinom q ((N - k.1 : ℕ) : ℤ) s * c)
      else 0 := by
  funext i
  simp only [dualF, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hs : k.1 + s ≤ N
  · rw [dif_pos hs]
    by_cases hi : i.1 = k.1 + s
    · have h1 : s ≤ i.1 := by omega
      have h2 : (⟨i.1 - s, by omega⟩ : Fin (N + 1)) = k := Fin.ext (by dsimp; omega)
      have h3 : i = ⟨k.1 + s, by omega⟩ := Fin.ext hi
      have h4 : i.1 - s = k.1 := by omega
      rw [dif_pos h1, h2, h4, Pi.single_eq_same, h3, Pi.single_eq_same]
    · have h3 : i ≠ ⟨k.1 + s, by omega⟩ := by
        intro heq; apply hi; exact congrArg Fin.val heq
      rw [Pi.single_eq_of_ne h3]
      split_ifs with h1
      · have h2 : (⟨i.1 - s, by omega⟩ : Fin (N + 1)) ≠ k := by
          intro heq; apply hi; have h := congrArg Fin.val heq; dsimp at h; omega
        rw [Pi.single_eq_of_ne h2, mul_zero]
      · rfl
  · rw [dif_neg hs]
    split_ifs with h1
    · have h2 : (⟨i.1 - s, by omega⟩ : Fin (N + 1)) ≠ k := by
        intro heq; apply hs; have h := congrArg Fin.val heq; dsimp at h; omega
      rw [Pi.single_eq_of_ne h2, mul_zero]; rfl
    · rfl

private lemma ρS_E_val (r : ℕ) (s : SSub) :
    (ρS.E r s).1 = (weylE ζ 4 r s.1.1, dualE ζ 6 r s.1.2.1,
      weylE ζ 10 r s.1.2.2.1, dualE ζ 12 r s.1.2.2.2) := rfl

private lemma ρS_F_val (r : ℕ) (s : SSub) :
    (ρS.F r s).1 = (weylF ζ 4 r s.1.1, dualF ζ 6 r s.1.2.1,
      weylF ζ 10 r s.1.2.2.1, dualF ζ 12 r s.1.2.2.2) := rfl

private lemma mkQ_F_of_eq {r : ℕ} {u v : SSub} (h : (ρS.F r u).1 = v.1) :
    ρM.F r (KSub.mkQ u) = KSub.mkQ v :=
  congrArg KSub.mkQ (Subtype.ext h)

private lemma mkQ_E_of_eq {r : ℕ} {u v : SSub} (h : (ρS.E r u).1 = v.1) :
    ρM.E r (KSub.mkQ u) = KSub.mkQ v :=
  congrArg KSub.mkQ (Subtype.ext h)

private lemma single_smul_one {n : ℕ} (k : Fin n) (c : ℂ) :
    c • (Pi.single k (1 : ℂ) : Fin n → ℂ) = Pi.single k c := by
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

-- Explicit operator actions on generators `b4, b13, b1, b9, b15`
private lemma act_F_on_b4 :
    ρM.F 3 b4 = (4 : ℂ) • b5 ∧
    ρM.F 6 b4 = (6 : ℂ) • b6 ∧
    ρM.F 9 b4 = (4 : ℂ) • b7 ∧
    ρM.F 12 b4 = b8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (4 : ℂ) • b5 = KSub.mkQ ((4 : ℂ) • r5) by simp [b5]]
    apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r4, r5, mkS, SetLike.val_smul, Prod.smul_mk, smul_zero, map_zero,
      dualF_single_apply, qBinom_ofNat_zeta3, single_smul_one]
    rw [dif_pos (by decide)]; norm_num [smallQBinom]; rfl
  · rw [show (6 : ℂ) • b6 = KSub.mkQ ((6 : ℂ) • r6) by simp [b6]]
    apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r4, r6, mkS, SetLike.val_smul, Prod.smul_mk, smul_zero, map_zero,
      dualF_single_apply, qBinom_ofNat_zeta3, single_smul_one]
    rw [dif_pos (by decide)]; norm_num [smallQBinom]; rfl
  · rw [show (4 : ℂ) • b7 = KSub.mkQ ((4 : ℂ) • r7) by simp [b7]]
    apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r4, r7, mkS, SetLike.val_smul, Prod.smul_mk, smul_zero, map_zero,
      dualF_single_apply, qBinom_ofNat_zeta3, single_smul_one]
    rw [dif_pos (by decide)]; norm_num [smallQBinom]; rfl
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r4, r8, mkS, map_zero, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide)]; norm_num [smallQBinom]; rfl

private lemma act_E_key :
    ρM.E 1 b13 = b4 ∧
    ρM.E 3 b9 = 0 ∧
    ρM.E 3 b15 = (3 : ℂ) • b13 ∧
    ρM.E 1 b9 = b1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mkQ_E_of_eq; rw [ρS_E_val]
    simp only [r13, r4, mkS, map_zero, weylE_single_apply, dualE_single_apply, qBinom_ofNat_zeta3]
    rw [dif_neg (by decide), dif_pos (by decide)]; norm_num [smallQBinom]
  · rw [show (0 : M21) = KSub.mkQ 0 from rfl]
    apply mkQ_E_of_eq; rw [ρS_E_val]
    simp only [r9, mkS, map_zero, weylE_single_apply, dualE_single_apply]
    rw [dif_neg (by decide), dif_neg (by decide)]; rfl
  · rw [show (3 : ℂ) • b13 = KSub.mkQ ((3 : ℂ) • r13) by simp [b13]]
    apply mkQ_E_of_eq; rw [ρS_E_val]
    simp only [r15, r13, mkS, SetLike.val_smul, Prod.smul_mk, smul_zero, map_zero,
      weylE_single_apply, dualE_single_apply, qBinom_ofNat_zeta3, single_smul_one]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]
  · apply mkQ_E_of_eq; rw [ρS_E_val]
    simp only [r9, r1, mkS, map_zero, weylE_single_apply, dualE_single_apply, qBinom_ofNat_zeta3]
    rw [dif_neg (by decide), dif_pos (by decide)]; norm_num [smallQBinom]

private lemma act_F_on_b1 :
    ρM.F 3 b1 = (2 : ℂ) • b2 ∧ ρM.F 6 b1 = b3 := by
  refine ⟨?_, ?_⟩
  · rw [show (2 : ℂ) • b2 = KSub.mkQ ((2 : ℂ) • r2) by simp [b2]]
    apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r1, r2, mkS, SetLike.val_smul, Prod.smul_mk, smul_zero, map_zero,
      dualF_single_apply, qBinom_ofNat_zeta3, single_smul_one]
    rw [dif_pos (by decide)]; norm_num [smallQBinom]; rfl
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r1, r3, mkS, map_zero, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide)]; norm_num [smallQBinom]; rfl

private lemma act_F_on_b9 :
    ρM.F 1 b9 = b10 ∧
    ρM.F 2 b9 = b0 + b2 ∧
    ρM.F 3 b9 = b11 ∧
    ρM.F 4 b9 = b12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r9, r10, mkS, map_zero, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; rfl
  · rw [show b0 + b2 = KSub.mkQ (r0 + r2) by simp [b0, b2]]
    apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r9, r0, r2, mkS, map_zero, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; exact ⟨rfl, rfl⟩
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r9, r11, mkS, map_zero, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; exact ⟨rfl, rfl⟩
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r9, r12, mkS, map_zero, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; exact ⟨rfl, rfl⟩

private lemma act_F_on_b13_a :
    ρM.F 1 b13 = b14 ∧
    ρM.F 2 b13 = b1 + b5 ∧
    ρM.F 3 b13 = b15 ∧
    ρM.F 4 b13 = b16 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r13, r14, mkS, map_zero, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; rfl
  · change KSub.mkQ (ρS.F 2 r13) = KSub.mkQ (r1 + r5)
    rw [mkQ_eq_iff, ρS_F_val]
    have hval : (weylF ζ 10 2 r13.1.2.2.1, dualF ζ 12 2 r13.1.2.2.2) =
        (Pi.single 2 (1 : ℂ), Pi.single 3 (1 : ℂ)) := by
      simp only [r13, mkS, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
      rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; exact ⟨rfl, rfl⟩
    have h1 : weylF ζ 10 2 r13.1.2.2.1 = Pi.single 2 (1 : ℂ) := congrArg Prod.fst hval
    have h2 : dualF ζ 12 2 r13.1.2.2.2 = Pi.single 3 (1 : ℂ) := congrArg Prod.snd hval
    have h01 : weylF ζ 4 2 r13.1.1 = 0 := by simp [r13, mkS]
    have h02 : dualF ζ 6 2 r13.1.2.1 = 0 := by simp [r13, mkS]
    rw [h01, h02, h1, h2]
    refine ⟨by simp [r1, r5, mkS], by simp [r1, r5, mkS],
      fun i hi0 _ _ ↦ by
        simp only [r1, r5, mkS, Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add,
          Prod.fst_add, add_zero, zero_sub, Pi.neg_apply, neg_eq_zero]
        apply Pi.single_eq_of_ne; intro heq; subst heq; simp at hi0,
      fun i hi2 _ _ ↦ by
        simp only [r1, r5, mkS, Prod.snd_sub, Prod.fst_sub, Submodule.coe_add, Prod.snd_add,
          Prod.fst_add, zero_add, sub_zero]
        apply Pi.single_eq_of_ne; intro heq; subst heq; simp at hi2,
      by simp [r1, r5, mkS], by simp [r1, r5, mkS], by simp [r1, r5, mkS]⟩
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r13, r15, mkS, map_zero, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; exact ⟨rfl, rfl⟩
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r13, r16, mkS, map_zero, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; exact ⟨rfl, rfl⟩

private lemma act_F_on_b13_b :
    ρM.F 6 b13 = b17 ∧
    ρM.F 7 b13 = b18 ∧
    ρM.F 9 b13 = b19 ∧
    ρM.F 10 b13 = b20 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r13, r17, mkS, map_zero, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; exact ⟨rfl, rfl⟩
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r13, r18, mkS, map_zero, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; exact ⟨rfl, rfl⟩
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r13, r19, mkS, map_zero, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; exact ⟨rfl, rfl⟩
  · apply mkQ_F_of_eq; rw [ρS_F_val]
    simp only [r13, r20, mkS, map_zero, weylF_single_apply, dualF_single_apply, qBinom_ofNat_zeta3]
    rw [dif_pos (by decide), dif_pos (by decide)]; norm_num [smallQBinom]; exact ⟨rfl, rfl⟩

/-- Every `U_ζ(sl(2))`-endomorphism of `M21` is a scalar multiple of the identity (`M21` is a brick). -/
private lemma end_is_scalar (p : M21 →ₗ[ℂ] M21)
    (hpE : ∀ r x, p (ρM.E r x) = ρM.E r (p x))
    (hpF : ∀ r x, p (ρM.F r x) = ρM.F r (p x))
    (hpW : ∀ m x, x ∈ ρM.weightSpace m → p x ∈ ρM.weightSpace m) :
    ∃ c : ℂ, ∀ x : M21, p x = c • x := by
  obtain ⟨c, hc4⟩ := mem_wt12_eq (hpW 12 b4 b4_mem_wt12)
  have ⟨hF3_4, hF6_4, hF9_4, hF12_4⟩ := act_F_on_b4
  have ⟨hE1_13, hE3_9, hE3_15, hE1_9⟩ := act_E_key
  have ⟨hF3_1, hF6_1⟩ := act_F_on_b1
  have ⟨hF1_9, hF2_9, hF3_9, hF4_9⟩ := act_F_on_b9
  have ⟨hF1_13, hF2_13, hF3_13, hF4_13⟩ := act_F_on_b13_a
  have ⟨hF6_13, hF7_13, hF9_13, hF10_13⟩ := act_F_on_b13_b
  have hc5 : p b5 = c • b5 := by
    have h := hpF 3 b4
    rw [hF3_4, hc4, map_smul, map_smul, hF3_4, smul_comm] at h
    exact smul_right_injective M21 (show (4 : ℂ) ≠ 0 by norm_num) h
  have hc6 : p b6 = c • b6 := by
    have h := hpF 6 b4
    rw [hF6_4, hc4, map_smul, map_smul, hF6_4, smul_comm] at h
    exact smul_right_injective M21 (show (6 : ℂ) ≠ 0 by norm_num) h
  have hc7 : p b7 = c • b7 := by
    have h := hpF 9 b4
    rw [hF9_4, hc4, map_smul, map_smul, hF9_4, smul_comm] at h
    exact smul_right_injective M21 (show (4 : ℂ) ≠ 0 by norm_num) h
  have hc8 : p b8 = c • b8 := by
    have h := hpF 12 b4
    rw [hF12_4, hc4, map_smul, hF12_4] at h
    exact h
  obtain ⟨c10, hc13'⟩ := mem_wt10_eq (hpW 10 b13 b13_mem_wt10)
  have hc10 : c10 = c := by
    have h := hpE 1 b13
    rw [hE1_13, hc4, hc13', map_smul, hE1_13] at h
    exact (smul_left_injective ℂ b4_ne_zero h).symm
  have hc13 : p b13 = c • b13 := by rwa [hc10] at hc13'
  have hc14 : p b14 = c • b14 := by
    have h := hpF 1 b13; rwa [hF1_13, hc13, map_smul, hF1_13] at h
  have hc1 : p b1 = c • b1 := by
    have h := hpF 2 b13
    rw [hF2_13, hc13, map_smul, hF2_13, map_add, smul_add, hc5] at h
    exact add_right_cancel h
  have hc15 : p b15 = c • b15 := by
    have h := hpF 3 b13; rwa [hF3_13, hc13, map_smul, hF3_13] at h
  have hc16 : p b16 = c • b16 := by
    have h := hpF 4 b13; rwa [hF4_13, hc13, map_smul, hF4_13] at h
  have hc17 : p b17 = c • b17 := by
    have h := hpF 6 b13; rwa [hF6_13, hc13, map_smul, hF6_13] at h
  have hc18 : p b18 = c • b18 := by
    have h := hpF 7 b13; rwa [hF7_13, hc13, map_smul, hF7_13] at h
  have hc19 : p b19 = c • b19 := by
    have h := hpF 9 b13; rwa [hF9_13, hc13, map_smul, hF9_13] at h
  have hc20 : p b20 = c • b20 := by
    have h := hpF 10 b13; rwa [hF10_13, hc13, map_smul, hF10_13] at h
  have hc2 : p b2 = c • b2 := by
    have h := hpF 3 b1
    rw [hF3_1, hc1, map_smul, map_smul, hF3_1, smul_comm] at h
    exact smul_right_injective M21 (show (2 : ℂ) ≠ 0 by norm_num) h
  have hc3 : p b3 = c • b3 := by
    have h := hpF 6 b1; rwa [hF6_1, hc1, map_smul, hF6_1] at h
  obtain ⟨α, β, hc9'⟩ := mem_wt4_eq (hpW 4 b9 b9_mem_wt4)
  have hβ : β = 0 := by
    have h := hpE 3 b9
    rw [hE3_9, map_zero, hc9', map_add, map_smul, map_smul, hE3_9, hE3_15, smul_zero, zero_add,
      smul_smul] at h
    have hmul : β * 3 = 0 := smul_left_injective ℂ b13_ne_zero (by simpa using h.symm)
    exact (mul_eq_zero.mp hmul).resolve_right (by norm_num)
  have hc9'' : p b9 = α • b9 := by rw [hc9', hβ, zero_smul, add_zero]
  have hα : α = c := by
    have h := hpE 1 b9
    rw [hE1_9, hc1, hc9'', map_smul, hE1_9] at h
    exact (smul_left_injective ℂ b1_ne_zero h).symm
  have hc9 : p b9 = c • b9 := by rwa [hα] at hc9''
  have hc10' : p b10 = c • b10 := by
    have h := hpF 1 b9; rwa [hF1_9, hc9, map_smul, hF1_9] at h
  have hc0 : p b0 = c • b0 := by
    have h := hpF 2 b9
    rw [hF2_9, hc9, map_smul, hF2_9, map_add, smul_add, hc2] at h
    exact add_right_cancel h
  have hc11 : p b11 = c • b11 := by
    have h := hpF 3 b9; rwa [hF3_9, hc9, map_smul, hF3_9] at h
  have hc12 : p b12 = c • b12 := by
    have h := hpF 4 b9; rwa [hF4_9, hc9, map_smul, hF4_9] at h
  refine ⟨c, fun x ↦ ?_⟩
  let eqSub : Submodule ℂ M21 := LinearMap.eqLocus p (c • LinearMap.id)
  have hmem : x ∈ eqSub := by
    have hle : Submodule.span ℂ basisSet ≤ eqSub := by
      rw [Submodule.span_le]
      intro y hy
      simp only [basisSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact hle (mem_span_basis x)
  exact hmem

/-- `M21` is indecomposable as a `U_ζ(sl(2))`-module. -/
private lemma ρM_isIndecomposable : ρM.IsIndecomposable := by
  refine ⟨⟨⟨b4, 0, b4_ne_zero⟩⟩, ?_⟩
  intro U V hU hV hUV
  let p : M21 →ₗ[ℂ] M21 := U.subtype.comp (U.projectionOnto V hUV)
  have hp_mem : ∀ x, p x ∈ U := fun x ↦ (U.projectionOnto V hUV x).2
  have hp_sub_mem : ∀ x, x - p x ∈ V := by
    intro x
    have hx : x ∈ U ⊔ V := by rw [hUV.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    have hpu : p (u + v) = u := by
      change (U.projectionOnto V hUV ((⟨u, hu⟩ : U) + (⟨v, hv⟩ : V)) : M21) = u
      rw [map_add, Submodule.projectionOnto_apply_left hUV ⟨u, hu⟩,
        Submodule.projectionOnto_apply_right hUV ⟨v, hv⟩, add_zero]
    rw [hpu]; simpa using hv
  have hp_uniq : ∀ (x u v : M21), u ∈ U → v ∈ V → x = u + v → p x = u := by
    intro x u v hu hv hxeq
    rw [hxeq]
    change (U.projectionOnto V hUV ((⟨u, hu⟩ : U) + (⟨v, hv⟩ : V)) : M21) = u
    rw [map_add, Submodule.projectionOnto_apply_left hUV ⟨u, hu⟩,
      Submodule.projectionOnto_apply_right hUV ⟨v, hv⟩, add_zero]
  have hpE : ∀ r x, p (ρM.E r x) = ρM.E r (p x) := by
    intro r x
    apply hp_uniq (ρM.E r x) (ρM.E r (p x)) (ρM.E r (x - p x))
      (hU.1 r _ (hp_mem x)) (hV.1 r _ (hp_sub_mem x))
    rw [← map_add, add_sub_cancel]
  have hpF : ∀ r x, p (ρM.F r x) = ρM.F r (p x) := by
    intro r x
    apply hp_uniq (ρM.F r x) (ρM.F r (p x)) (ρM.F r (x - p x))
      (hU.2.1 r _ (hp_mem x)) (hV.2.1 r _ (hp_sub_mem x))
    rw [← map_add, add_sub_cancel]
  have hpW : ∀ m x, x ∈ ρM.weightSpace m → p x ∈ ρM.weightSpace m := by
    intro m x hx
    rcases ρM.weightDecomp.2 (p x) with ⟨fu, hfu⟩
    rcases ρM.weightDecomp.2 (x - p x) with ⟨fv, hfv⟩
    have hsum : DirectSum.coeAddMonoidHom ρM.weightSpace (fu + fv) =
        DirectSum.coeAddMonoidHom ρM.weightSpace
          (DirectSum.of (fun k ↦ (ρM.weightSpace k : Type)) m ⟨x, hx⟩) := by
      rw [map_add, hfu, hfv, DirectSum.coeAddMonoidHom_of, add_sub_cancel]
    have heq := ρM.weightDecomp.1 hsum
    have hfu_eq : fu = DirectSum.of (fun k ↦ (ρM.weightSpace k : Type)) m (fu m) := by
      ext k
      by_cases hkm : k = m
      · subst hkm; simp
      · have hzeroR : (DirectSum.of (fun k ↦ (ρM.weightSpace k : Type)) m (fu m)) k = 0 :=
          DFinsupp.single_eq_of_ne hkm
        rw [hzeroR]
        have hk := congrArg (fun f ↦ (f k : M21)) heq
        have hzeroX : (DirectSum.of (fun k ↦ (ρM.weightSpace k : Type)) m ⟨x, hx⟩) k = 0 :=
          DFinsupp.single_eq_of_ne hkm
        simp only [hzeroX, ZeroMemClass.coe_zero] at hk
        have hfuU : (fu k : M21) ∈ U := hU.2.2 fu (hfu.symm ▸ hp_mem x) k
        have hfvV : (fv k : M21) ∈ V := hV.2.2 fv (hfv.symm ▸ hp_sub_mem x) k
        have hfuV : (fu k : M21) ∈ V := by
          have : (fu k : M21) = -(fv k : M21) := eq_neg_of_add_eq_zero_left hk
          rw [this]; exact V.neg_mem hfvV
        have hbot : (fu k : M21) ∈ U ⊓ V := ⟨hfuU, hfuV⟩
        rw [hUV.inf_eq_bot] at hbot
        exact hbot
    rw [← hfu, hfu_eq, DirectSum.coeAddMonoidHom_of]
    exact (fu m).2
  obtain ⟨c, hc⟩ := end_is_scalar p hpE hpF hpW
  have hidem : p (p b4) = p b4 := hp_uniq (p b4) (p b4) 0 (hp_mem b4) V.zero_mem (add_zero _).symm
  rw [hc, hc, smul_smul] at hidem
  have hc2 : c * c = c := smul_left_injective ℂ b4_ne_zero hidem
  have h01 : c = 0 ∨ c = 1 := by
    have hfac : c * (c - 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with rfl | rfl
  · left
    rw [eq_bot_iff]
    intro u hu
    have hpu : p u = u := hp_uniq u u 0 hu V.zero_mem (add_zero _).symm
    rw [hc, zero_smul] at hpu
    exact hpu.symm
  · right
    rw [eq_bot_iff]
    intro v hv
    have hpv : p v = 0 := hp_uniq v 0 v U.zero_mem hv (zero_add _).symm
    rw [hc, one_smul] at hpv
    exact hpv

end

end MO240393Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240393.main) := by
  intro h
  have hle := h 3 (by norm_num) ⟨1, by norm_num⟩ MO240393Proof.ζ MO240393Proof.ζ_prim
    MO240393Proof.M21 MO240393Proof.ρM MO240393Proof.ρM_isIndecomposable 0
  have hge := MO240393Proof.weightSpace_zero_finrank_ge_three
  omega
