import OMAStatements.S_mo_435691

open OMA.S_mo_435691 LaurentPolynomial

namespace OMA.P_mo_435691

/-! ### 1. Basic properties of `q`, `ZLaurent`, `qInt`, `qFact`, and `evalK` -/

/-- Canonical injective embedding `ℤ[X] →+* ℚ(q)` sending `X ↦ q`. -/
noncomputable def toRF : Polynomial ℤ →+* RatFunc ℚ :=
  (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

lemma toRF_injective : Function.Injective toRF := by
  unfold toRF
  exact (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)

lemma toRF_X : toRF Polynomial.X = q := by
  simp [toRF, q, RatFunc.algebraMap_X]

lemma toRF_two : toRF (2 : Polynomial ℤ) = (2 : RatFunc ℚ) := by
  unfold toRF
  simp only [map_ofNat]

lemma q_ne_zero : q ≠ 0 := RatFunc.X_ne_zero

lemma q_zpow_ne_zero (m : ℤ) : q ^ m ≠ 0 := zpow_ne_zero m q_ne_zero

lemma q_zpow_sub_ne_zero {m : ℤ} (hm : m ≠ 0) : q ^ m - q ^ (-m) ≠ 0 := by
  intro h0
  have h1 : q ^ (2 * m) = 1 := by
    have heq : q ^ m = q ^ (-m) := sub_eq_zero.mp h0
    calc q ^ (2 * m) = q ^ m * q ^ m := by rw [two_mul, zpow_add₀ q_ne_zero]
      _ = q ^ m * q ^ (-m) := by rw [heq]
      _ = 1 := by rw [← zpow_add₀ q_ne_zero, add_neg_cancel, zpow_zero]
  have hpos : ∀ k : ℕ, 0 < k → q ^ (k : ℤ) ≠ 1 := fun k hk hq => by
    have hX : toRF (Polynomial.X ^ k) = toRF 1 := by
      rw [map_pow, map_one, toRF_X, ← zpow_natCast]; exact hq
    have hdeg := congrArg Polynomial.natDegree (toRF_injective hX)
    simp at hdeg
    omega
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · have hinv : q ^ (- (2 * m)) = 1 := by rw [zpow_neg, h1, inv_one]
    have hk : 0 < (- (2 * m)).toNat := by omega
    have hcast : (((- (2 * m)).toNat : ℕ) : ℤ) = -(2 * m) := Int.toNat_of_nonneg (by omega)
    exact hpos _ hk (hcast.symm ▸ hinv)
  · have hk : 0 < (2 * m).toNat := by omega
    have hcast : (((2 * m).toNat : ℕ) : ℤ) = 2 * m := Int.toNat_of_nonneg (by omega)
    exact hpos _ hk (hcast.symm ▸ h1)

lemma q_sub_inv_ne_zero : q - q⁻¹ ≠ 0 := by
  have := q_zpow_sub_ne_zero (m := 1) one_ne_zero
  simpa using this

lemma qInt_ne_zero {m : ℤ} (hm : m ≠ 0) : qInt m ≠ 0 :=
  div_ne_zero (q_zpow_sub_ne_zero hm) q_sub_inv_ne_zero

lemma qFact_ne_zero (n : ℕ) : qFact n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => qInt_ne_zero (by omega)

lemma q_mem_ZLaurent : q ∈ ZLaurent := Subring.subset_closure (Set.mem_insert _ _)

lemma q_inv_mem_ZLaurent : q⁻¹ ∈ ZLaurent :=
  Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

lemma q_zpow_mem_ZLaurent (m : ℤ) : q ^ m ∈ ZLaurent := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact Subring.pow_mem ZLaurent q_mem_ZLaurent n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact Subring.pow_mem ZLaurent q_inv_mem_ZLaurent (n + 1)

lemma toRF_mem_ZLaurent (P : Polynomial ℤ) : toRF P ∈ ZLaurent := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact ZLaurent.add_mem hp₁ hp₂
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, toRF_X]
    refine ZLaurent.mul_mem ?_ (Subring.pow_mem ZLaurent q_mem_ZLaurent n)
    have hC : toRF (Polynomial.C a) = (a : RatFunc ℚ) := by simp [toRF]
    rw [hC]
    exact intCast_mem ZLaurent a

lemma mem_ZLaurent_iff (x : RatFunc ℚ) :
    x ∈ ZLaurent ↔ ∃ (P : Polynomial ℤ) (k : ℕ), x = toRF P * q ^ (-(k : ℤ)) := by
  constructor
  · intro hx
    let S : Subring (RatFunc ℚ) :=
      { carrier := {y | ∃ (P : Polynomial ℤ) (k : ℕ), y = toRF P * q ^ (-(k : ℤ))}
        mul_mem' := by
          rintro _ _ ⟨P₁, k₁, rfl⟩ ⟨P₂, k₂, rfl⟩
          refine ⟨P₁ * P₂, k₁ + k₂, ?_⟩
          rw [map_mul, Nat.cast_add, neg_add, zpow_add₀ q_ne_zero]; ring
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨P₁, k₁, rfl⟩ ⟨P₂, k₂, rfl⟩
          refine ⟨P₁ * Polynomial.X ^ k₂ + P₂ * Polynomial.X ^ k₁, k₁ + k₂, ?_⟩
          rw [map_add, map_mul, map_mul, map_pow, map_pow, toRF_X,
            Nat.cast_add, neg_add, zpow_add₀ q_ne_zero]
          have h1 : q ^ k₂ * q ^ (-(k₂ : ℤ)) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ q_ne_zero, add_neg_cancel, zpow_zero]
          have h2 : q ^ k₁ * q ^ (-(k₁ : ℤ)) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ q_ne_zero, add_neg_cancel, zpow_zero]
          calc toRF P₁ * q ^ (-(k₁ : ℤ)) + toRF P₂ * q ^ (-(k₂ : ℤ))
              = toRF P₁ * q ^ (-(k₁ : ℤ)) * (q ^ k₂ * q ^ (-(k₂ : ℤ))) +
                toRF P₂ * q ^ (-(k₂ : ℤ)) * (q ^ k₁ * q ^ (-(k₁ : ℤ))) := by
                rw [h1, h2, mul_one, mul_one]
            _ = (toRF P₁ * q ^ k₂ + toRF P₂ * q ^ k₁) * (q ^ (-(k₁ : ℤ)) * q ^ (-(k₂ : ℤ))) := by
                ring
        zero_mem' := ⟨0, 0, by simp⟩
        neg_mem' := by rintro _ ⟨P, k, rfl⟩; exact ⟨-P, k, by simp⟩ }
    have hle : ZLaurent ≤ S := Subring.closure_le.mpr (by
      rintro y (rfl | rfl)
      · exact ⟨Polynomial.X, 0, by simp [toRF_X]⟩
      · exact ⟨1, 1, by simp⟩)
    exact hle hx
  · rintro ⟨P, k, rfl⟩
    exact ZLaurent.mul_mem (toRF_mem_ZLaurent P) (q_zpow_mem_ZLaurent _)

lemma coeff_sub_eq (f g : LaurentPolynomial (RatFunc ℚ)) (j : ℤ) :
    (f - g).coeff j = f.coeff j - g.coeff j := rfl

lemma C_mul_eq_smul_RF (c : RatFunc ℚ) (f : LaurentPolynomial (RatFunc ℚ)) :
    C c * f = c • f := by
  rw [C_eq_algebraMap, ← Algebra.smul_def]

lemma coeff_C_mul_eq (c : RatFunc ℚ) (f : LaurentPolynomial (RatFunc ℚ)) (j : ℤ) :
    (C c * f).coeff j = c * f.coeff j := by
  rw [C_mul_eq_smul_RF]; rfl

lemma coeff_T_mul_eq (n : ℤ) (f : LaurentPolynomial (RatFunc ℚ)) (j : ℤ) :
    (T n * f).coeff j = f.coeff (j - n) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, ih₁, ih₂]
  | C_mul_T m c =>
    rw [mul_left_comm, ← T_add, coeff_C_mul_eq, coeff_C_mul_eq]
    simp only [T_apply]
    split_ifs <;> first | rfl | omega

lemma coeff_finset_sum {ι : Type} (s : Finset ι) (g : ι → LaurentPolynomial (RatFunc ℚ)) (j : ℤ) :
    (∑ i ∈ s, g i).coeff j = ∑ i ∈ s, (g i).coeff j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Finset.sum_cons]

lemma evalK_eq_sum (f : LaurentPolynomial (RatFunc ℚ)) (u : RatFunc ℚ) :
    evalK f u = ∑ j ∈ f.coeff.support, f.coeff j * u ^ j := rfl

lemma evalK_zero (u : RatFunc ℚ) : evalK 0 u = 0 := by simp [evalK]

lemma evalK_C (c u : RatFunc ℚ) : evalK (C c) u = c := by
  by_cases hc : c = 0
  · subst hc; simp [evalK]
  · have h1 : (C c : LaurentPolynomial (RatFunc ℚ)) = C c * T 0 := by simp
    rw [evalK_eq_sum, h1, support_coeff_C_mul_T_of_ne_zero hc, Finset.sum_singleton,
      coeff_C_mul_eq, T_apply]
    simp

lemma evalK_T (j : ℤ) (u : RatFunc ℚ) : evalK (T j) u = u ^ j := by
  have h1 : (T j : LaurentPolynomial (RatFunc ℚ)) = C 1 * T j := by simp
  rw [evalK_eq_sum, h1, support_coeff_C_mul_T_of_ne_zero one_ne_zero]
  simp

lemma evalK_add (f g : LaurentPolynomial (RatFunc ℚ)) (u : RatFunc ℚ) :
    evalK (f + g) u = evalK f u + evalK g u := by
  unfold evalK
  have hc : (f + g).coeff = f.coeff + g.coeff := rfl
  rw [hc]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma evalK_sub (f g : LaurentPolynomial (RatFunc ℚ)) (u : RatFunc ℚ) :
    evalK (f - g) u = evalK f u - evalK g u := by
  have h := evalK_add (f - g) g u
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma evalK_C_mul (c : RatFunc ℚ) (f : LaurentPolynomial (RatFunc ℚ)) (u : RatFunc ℚ) :
    evalK (C c * f) u = c * evalK f u := by
  rw [evalK_eq_sum, evalK_eq_sum, Finset.mul_sum]
  have hsub : (C c * f).coeff.support ⊆ f.coeff.support := fun j hj => by
    rw [Finsupp.mem_support_iff] at hj ⊢
    intro h0; apply hj
    rw [coeff_C_mul_eq, h0, mul_zero]
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul_eq, mul_assoc]
  · intro j _ hj; rw [Finsupp.notMem_support_iff.mp hj, zero_mul]

lemma evalK_mul {u : RatFunc ℚ} (hu : u ≠ 0) (f g : LaurentPolynomial (RatFunc ℚ)) :
    evalK (f * g) u = evalK f u * evalK g u := by
  induction f using LaurentPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [add_mul, evalK_add, evalK_add, ih₁, ih₂, add_mul]
  | C_mul_T j c =>
    rw [mul_assoc, evalK_C_mul, evalK_C_mul, mul_assoc]
    congr 1
    rw [evalK_T, evalK_eq_sum, evalK_eq_sum, Finset.mul_sum]
    have hsupp : (T j * g).coeff.support = g.coeff.support.map (addLeftEmbedding j) := by
      ext m
      simp only [Finsupp.mem_support_iff, Finset.mem_map, addLeftEmbedding_apply]
      constructor
      · intro hm
        refine ⟨m - j, ?_, add_sub_cancel j m⟩
        rwa [← coeff_T_mul_eq]
      · rintro ⟨a, ha, rfl⟩
        rw [coeff_T_mul_eq, add_sub_cancel_left]
        exact ha
    rw [hsupp, Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [addLeftEmbedding_apply, coeff_T_mul_eq, add_sub_cancel_left,
      zpow_add₀ hu]
    ring

lemma evalK_one (u : RatFunc ℚ) : evalK 1 u = 1 := by
  simpa using evalK_C 1 u

lemma evalK_prod {u : RatFunc ℚ} (hu : u ≠ 0) {ι : Type} (s : Finset ι)
    (f : ι → LaurentPolynomial (RatFunc ℚ)) :
    evalK (∏ i ∈ s, f i) u = ∏ i ∈ s, evalK (f i) u := by
  induction s using Finset.cons_induction with
  | empty => simp [evalK_one]
  | cons x s hx ih => rw [Finset.prod_cons, evalK_mul hu, ih, Finset.prod_cons]

/-! ### 2. `B ≤ algA₀ ≤ algA ≤ intValued` via symmetric `q`-Pascal identity -/

/-- Symmetric quantum binomial coefficient `[k choose n]_q`. -/
noncomputable def qBinom (k : ℤ) (n : ℕ) : RatFunc ℚ :=
  (∏ i ∈ Finset.range n, qInt (k - (i : ℤ))) / qFact n

lemma qInt_neg (m : ℤ) : qInt (-m) = -qInt m := by
  unfold qInt; rw [neg_neg, ← neg_sub (q ^ m), neg_div]

lemma qInt_pascal (m : ℤ) (n : ℕ) :
    qInt (m + 1) = q ^ (n : ℤ) * qInt (m + 1 - (n : ℤ)) + q ^ (-(m + 1 - (n : ℤ))) * qInt (n : ℤ) := by
  unfold qInt
  have h1 : q ^ (n : ℤ) * q ^ (m + 1 - (n : ℤ)) = q ^ (m + 1) := by
    rw [← zpow_add₀ q_ne_zero]; congr 1; omega
  have h2 : q ^ (-(m + 1 - (n : ℤ))) * q ^ (-(n : ℤ)) = q ^ (-(m + 1)) := by
    rw [← zpow_add₀ q_ne_zero]; congr 1; omega
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  linear_combination -h1 + h2

lemma qBinom_pascal (m : ℤ) (n : ℕ) :
    qBinom (m + 1) (n + 1) =
      q ^ ((n + 1 : ℕ) : ℤ) * qBinom m (n + 1) + q ^ (-(m - (n : ℤ))) * qBinom m n := by
  unfold qBinom
  have hf : qFact (n + 1) = qFact n * qInt ((n : ℤ) + 1) := by
    unfold qFact; rw [Finset.prod_range_succ]
  have hprod1 : (∏ i ∈ Finset.range (n + 1), qInt (m + 1 - (i : ℤ))) =
      qInt (m + 1) * ∏ i ∈ Finset.range n, qInt (m - (i : ℤ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; omega
  have hprod2 : (∏ i ∈ Finset.range (n + 1), qInt (m - (i : ℤ))) =
      (∏ i ∈ Finset.range n, qInt (m - (i : ℤ))) * qInt (m - (n : ℤ)) :=
    Finset.prod_range_succ _ _
  rw [hprod1, hprod2, hf]
  have hp := qInt_pascal m (n + 1)
  have hcast : m + 1 - ((n + 1 : ℕ) : ℤ) = m - (n : ℤ) := by omega
  rw [hcast] at hp
  have hfn := qFact_ne_zero n
  have hqn := qInt_ne_zero (m := (n : ℤ) + 1) (by omega)
  have hcast2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
  rw [hcast2] at hp ⊢
  rw [hp]
  field_simp

lemma qBinom_nat_mem_ZLaurent (m n : ℕ) : qBinom (m : ℤ) n ∈ ZLaurent := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [qBinom, qFact, ZLaurent.one_mem]
    | succ n =>
      have h0 : (∏ i ∈ Finset.range (n + 1), qInt ((0 : ℤ) - (i : ℤ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n)) (by simp [qInt])
      rw [Nat.cast_zero, qBinom, h0, zero_div]
      exact ZLaurent.zero_mem
  | succ m ih =>
    cases n with
    | zero => simp [qBinom, qFact, ZLaurent.one_mem]
    | succ n =>
      rw [Nat.cast_succ, qBinom_pascal]
      exact ZLaurent.add_mem
        (ZLaurent.mul_mem (q_zpow_mem_ZLaurent _) (ih (n + 1)))
        (ZLaurent.mul_mem (q_zpow_mem_ZLaurent _) (ih n))

lemma qBinom_mem_ZLaurent (k : ℤ) (n : ℕ) : qBinom k n ∈ ZLaurent := by
  cases k with
  | ofNat m => exact qBinom_nat_mem_ZLaurent m n
  | negSucc m =>
    have hneg : qBinom (Int.negSucc m) n = (-1) ^ n * qBinom ((m + n : ℕ) : ℤ) n := by
      unfold qBinom
      rw [← mul_div_assoc]
      congr 1
      rw [← Finset.prod_range_reflect (fun i => qInt (((m + n : ℕ) : ℤ) - (i : ℤ))) n]
      calc ∏ i ∈ Finset.range n, qInt (Int.negSucc m - (i : ℤ))
          = ∏ i ∈ Finset.range n, (-1) * qInt (((m + n : ℕ) : ℤ) - ((n - 1 - i : ℕ) : ℤ)) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hlt : i < n := Finset.mem_range.mp hi
            rw [neg_one_mul, ← qInt_neg]
            congr 1; omega
        _ = (-1) ^ n * ∏ i ∈ Finset.range n, qInt (((m + n : ℕ) : ℤ) - ((n - 1 - i : ℕ) : ℤ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hneg]
    exact ZLaurent.mul_mem (Subring.pow_mem ZLaurent (ZLaurent.neg_mem ZLaurent.one_mem) n)
      (qBinom_nat_mem_ZLaurent (m + n) n)

lemma evalK_KShift (a m : ℤ) (ε : Bool) :
    evalK (KShift a) ((if ε then (-1 : RatFunc ℚ) else 1) * q ^ m) =
      (if ε then (-1 : RatFunc ℚ) else 1) * qInt (m + a) := by
  let u : RatFunc ℚ := (if ε then (-1 : RatFunc ℚ) else 1) * q ^ m
  have hu_inv : u ^ (-1 : ℤ) = (if ε then (-1 : RatFunc ℚ) else 1) * q ^ (-m) := by
    cases ε <;> simp [u, zpow_neg]
  have h1 : evalK (KShift a) u =
      (q - q⁻¹)⁻¹ * (q ^ a * u - q ^ (-a) * u ^ (-1 : ℤ)) := by
    unfold KShift K KInv
    rw [evalK_C_mul, evalK_sub, evalK_C_mul, evalK_C_mul, evalK_T, evalK_T, zpow_one]
  rw [h1, hu_inv]
  unfold qInt
  have hp : q ^ a * q ^ m = q ^ (m + a) := by rw [← zpow_add₀ q_ne_zero, add_comm]
  have hm : q ^ (-a) * q ^ (-m) = q ^ (-(m + a)) := by
    rw [← zpow_add₀ q_ne_zero]; congr 1; omega
  cases ε
  · simp only [u, Bool.false_eq_true, ↓reduceIte, one_mul, div_eq_inv_mul]
    rw [hp, hm]
  · simp only [u, ↓reduceIte, neg_one_mul, div_eq_inv_mul]
    linear_combination (q - q⁻¹)⁻¹ * (-hp + hm)

lemma evalK_KBinom (a m : ℤ) (ε : Bool) (n : ℕ) :
    evalK (KBinom a n) ((if ε then (-1 : RatFunc ℚ) else 1) * q ^ m) =
      (if ε then (-1 : RatFunc ℚ) else 1) ^ n * qBinom (m + a) n := by
  let u : RatFunc ℚ := (if ε then (-1 : RatFunc ℚ) else 1) * q ^ m
  have hu : u ≠ 0 := mul_ne_zero (by cases ε <;> norm_num) (q_zpow_ne_zero m)
  unfold KBinom qBinom
  rw [evalK_C_mul, evalK_prod hu]
  have hprod : (∏ i ∈ Finset.range n, evalK (KShift (a - (i : ℤ))) u) =
      (if ε then (-1 : RatFunc ℚ) else 1) ^ n * ∏ i ∈ Finset.range n, qInt (m + a - (i : ℤ)) := by
    calc ∏ i ∈ Finset.range n, evalK (KShift (a - (i : ℤ))) u
        = ∏ i ∈ Finset.range n,
            ((if ε then (-1 : RatFunc ℚ) else 1) * qInt (m + a - (i : ℤ))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [evalK_KShift]; congr 2; omega
      _ = (if ε then (-1 : RatFunc ℚ) else 1) ^ n *
            ∏ i ∈ Finset.range n, qInt (m + a - (i : ℤ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod, div_eq_inv_mul]; ring

lemma algA_subset_intValued : (algA : Set (LaurentPolynomial (RatFunc ℚ))) ⊆ intValued := by
  let Rsub : Subalgebra ZLaurent (LaurentPolynomial (RatFunc ℚ)) :=
    { carrier := intValued
      mul_mem' := fun {f g} hf hg m ε => by
        have hu : (if ε then (-1 : RatFunc ℚ) else 1) * q ^ m ≠ 0 :=
          mul_ne_zero (by cases ε <;> norm_num) (q_zpow_ne_zero m)
        rw [evalK_mul hu]
        exact ZLaurent.mul_mem (hf m ε) (hg m ε)
      one_mem' := fun m ε => by rw [evalK_one]; exact ZLaurent.one_mem
      add_mem' := fun {f g} hf hg m ε => by
        rw [evalK_add]; exact ZLaurent.add_mem (hf m ε) (hg m ε)
      zero_mem' := fun m ε => by rw [evalK_zero]; exact ZLaurent.zero_mem
      algebraMap_mem' := fun c m ε => by
        change evalK (C (c : RatFunc ℚ)) _ ∈ ZLaurent
        rw [evalK_C]; exact c.2 }
  have hle : algA ≤ Rsub := Algebra.adjoin_le (by
    rintro f ((rfl | rfl) | ⟨⟨a, n⟩, rfl⟩)
    · intro m ε; unfold K; rw [evalK_T, zpow_one]
      exact ZLaurent.mul_mem (by cases ε; exact ZLaurent.one_mem; exact ZLaurent.neg_mem ZLaurent.one_mem)
        (q_zpow_mem_ZLaurent m)
    · intro m ε; unfold KInv; rw [evalK_T]
      have h1 : ((if ε then (-1 : RatFunc ℚ) else 1) * q ^ m) ^ (-1 : ℤ) =
          (if ε then (-1 : RatFunc ℚ) else 1) * q ^ (-m) := by
        cases ε <;> simp [zpow_neg]
      rw [h1]
      exact ZLaurent.mul_mem (by cases ε; exact ZLaurent.one_mem; exact ZLaurent.neg_mem ZLaurent.one_mem)
        (q_zpow_mem_ZLaurent (-m))
    · intro m ε; rw [evalK_KBinom]
      exact ZLaurent.mul_mem
        (Subring.pow_mem ZLaurent (by cases ε; exact ZLaurent.one_mem; exact ZLaurent.neg_mem ZLaurent.one_mem) n)
        (qBinom_mem_ZLaurent (m + a) n))
  exact fun f hf => hle hf

lemma span_subset_algA₀ :
    Submodule.span ZLaurent (Set.range basisElem) ≤ algA₀.toSubmodule := by
  rw [Submodule.span_le]
  rintro _ ⟨⟨δ, n⟩, rfl⟩
  unfold basisElem
  refine algA₀.mul_mem ?_ (Algebra.subset_adjoin (Or.inr ⟨n, rfl⟩))
  cases δ
  · exact algA₀.one_mem
  · exact Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _))

lemma algA₀_le_algA : algA₀ ≤ algA :=
  Algebra.adjoin_mono (by
    rintro f (h | ⟨n, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(0, n), rfl⟩)

/-! ### 3. Even/odd split of `intValued` -/

/-- Even part of a Laurent polynomial: keeps only terms with `j % 2 = 0`. -/
noncomputable def evenPart (f : LaurentPolynomial (RatFunc ℚ)) :
    LaurentPolynomial (RatFunc ℚ) :=
  ∑ j ∈ f.coeff.support.filter (fun j => j % 2 = 0), C (f.coeff j) * T j

lemma evalK_evenPart (f : LaurentPolynomial (RatFunc ℚ)) (u : RatFunc ℚ) :
    2 * evalK (evenPart f) u = evalK f u + evalK f (-u) := by
  have hev : ∀ (s : Finset ℤ) (g : ℤ → LaurentPolynomial (RatFunc ℚ)),
      evalK (∑ j ∈ s, g j) u = ∑ j ∈ s, evalK (g j) u := by
    intro s g; induction s using Finset.cons_induction with
    | empty => simp [evalK_zero]
    | cons x s hx ih => rw [Finset.sum_cons, evalK_add, ih, Finset.sum_cons]
  rw [evenPart, hev, evalK_eq_sum, evalK_eq_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalK_C_mul, evalK_T]
  have hsq : (-u) ^ (2 : ℤ) = u ^ (2 : ℤ) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, neg_sq]
  split_ifs with hj
  · obtain ⟨t, rfl⟩ : ∃ t : ℤ, j = 2 * t := ⟨j / 2, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hj)).symm⟩
    have hneg : (-u) ^ (2 * t) = u ^ (2 * t) := by
      rw [zpow_mul, hsq, ← zpow_mul]
    rw [hneg]; ring
  · have hodd : j % 2 = 1 := by omega
    obtain ⟨t, rfl⟩ : ∃ t : ℤ, j = 2 * t + 1 := ⟨j / 2, by omega⟩
    have hneg : (-u) ^ (2 * t + 1) = -(u ^ (2 * t + 1)) := by
      by_cases hu : u = 0
      · subst hu; simp [zero_zpow _ (show (2 * t + 1 : ℤ) ≠ 0 by omega)]
      · rw [zpow_add₀ (neg_ne_zero.mpr hu), zpow_mul, hsq, ← zpow_mul, zpow_one,
          zpow_add₀ hu, zpow_one]; ring
    rw [hneg]; ring

lemma exists_toRF_frac (x : RatFunc ℚ) :
    ∃ (P D : Polynomial ℤ), D ≠ 0 ∧ x = toRF P / toRF D := by
  obtain ⟨p, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) x
  have hclear : ∀ r : Polynomial ℚ, ∃ (n : ℕ) (P : Polynomial ℤ),
      0 < n ∧ Polynomial.C (n : ℚ) * r = P.map (Int.castRingHom ℚ) := fun r => by
    let N : ℕ := ∏ i ∈ r.support, (r.coeff i).den
    have hN : 0 < N := Finset.prod_pos fun i _ => (r.coeff i).pos
    let P : Polynomial ℤ := ∑ i ∈ r.support,
      Polynomial.monomial i ((r.coeff i).num * ((N / (r.coeff i).den : ℕ) : ℤ))
    refine ⟨N, P, hN, ?_⟩
    ext i
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom]
    by_cases hi : i ∈ r.support
    · have hdvd : (r.coeff i).den ∣ N := Finset.dvd_prod_of_mem _ hi
      have hP : P.coeff i = (r.coeff i).num * ((N / (r.coeff i).den : ℕ) : ℤ) := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact (h hi).elim
      rw [hP]
      have hden_ne : ((r.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r.coeff i).pos.ne'
      have hN_eq : (N : ℚ) = ((N / (r.coeff i).den : ℕ) : ℚ) * ((r.coeff i).den : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      rw [hN_eq, mul_assoc, mul_comm ((r.coeff i).den : ℚ), Rat.mul_den_eq_num,
        Int.cast_mul, Int.cast_natCast]
      ring
    · have h0 : r.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      have hP : P.coeff i = 0 := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [hji]
      simp [h0, hP]
  obtain ⟨np, P, hnp, hP⟩ := hclear p
  obtain ⟨nd, D, hnd, hD⟩ := hclear d
  have hDne : D ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hD
    have hnd0 : (Polynomial.C (nd : ℚ) : Polynomial ℚ) ≠ 0 := by
      simp [Nat.cast_ne_zero.mpr hnd.ne']
    exact nonZeroDivisors.ne_zero hd ((mul_eq_zero.mp hD).resolve_left hnd0)
  have hnp_ne : (Polynomial.C (np : ℚ) : Polynomial ℚ) ≠ 0 := by
    simp [Nat.cast_ne_zero.mpr hnp.ne']
  have hnd_ne : (Polynomial.C (nd : ℚ) : Polynomial ℚ) ≠ 0 := by
    simp [Nat.cast_ne_zero.mpr hnd.ne']
  refine ⟨Polynomial.C (nd : ℤ) * P, Polynomial.C (np : ℤ) * D,
    mul_ne_zero (by simp [hnp.ne']) hDne, ?_⟩
  have hEq : (Polynomial.C (nd : ℤ) * P).map (Int.castRingHom ℚ) * d =
      (Polynomial.C (np : ℤ) * D).map (Int.castRingHom ℚ) * p := by
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast]
    rw [← hP, ← hD]; ring
  have hRF := congrArg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) hEq
  simp only [map_mul] at hRF
  have hd_rf : algebraMap (Polynomial ℚ) (RatFunc ℚ) d ≠ 0 :=
    fun h0 => nonZeroDivisors.ne_zero hd ((injective_iff_map_eq_zero _).mp
      (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)) d h0)
  have hD_rf : toRF (Polynomial.C (np : ℤ) * D) ≠ 0 :=
    fun h0 => (mul_ne_zero (by simp [hnp.ne']) hDne)
      ((injective_iff_map_eq_zero _).mp toRF_injective _ h0)
  rw [div_eq_div_iff hd_rf hD_rf, mul_comm (algebraMap (Polynomial ℚ) (RatFunc ℚ) p)]
  exact hRF.symm

lemma factor_two_poly (D : Polynomial ℤ) (hD : D ≠ 0) :
    ∃ (r : ℕ) (D₀ : Polynomial ℤ), D = (2 : Polynomial ℤ) ^ r * D₀ ∧
      ∃ d : ℕ, ¬ (2 : ℤ) ∣ D₀.coeff d := by
  have hstrong : ∀ (m : ℕ) (D : Polynomial ℤ), D ≠ 0 → D.leadingCoeff.natAbs = m →
      ∃ (r : ℕ) (D₀ : Polynomial ℤ), D = (2 : Polynomial ℤ) ^ r * D₀ ∧
        ∃ d : ℕ, ¬ (2 : ℤ) ∣ D₀.coeff d := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro D hD hm
      by_cases hall : ∀ d : ℕ, (2 : ℤ) ∣ D.coeff d
      · let D' : Polynomial ℤ := ∑ d ∈ D.support, Polynomial.monomial d (D.coeff d / 2)
        have hD_eq : D = 2 * D' := by
          ext d
          have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
          rw [h2, Polynomial.coeff_C_mul]
          simp only [D', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          by_cases hd : d ∈ D.support
          · rw [Finset.sum_eq_single d]
            · simp [Int.mul_ediv_cancel' (hall d)]
            · intro j _ hj; simp [hj]
            · intro h; exact (h hd).elim
          · rw [Polynomial.notMem_support_iff.mp hd]
            symm; rw [mul_eq_zero]; right
            refine Finset.sum_eq_zero fun j hj => ?_
            have hji : j ≠ d := fun h => hd (h ▸ hj)
            simp [hji]
        have hD'ne : D' ≠ 0 := fun h0 => hD (by rw [hD_eq, h0, mul_zero])
        have hlc : D.leadingCoeff = 2 * D'.leadingCoeff := by
          have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
          rw [hD_eq, h2, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        have hlt : D'.leadingCoeff.natAbs < m := by
          have hne0 : D'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD'ne
          have hpos : 0 < D'.leadingCoeff.natAbs := Int.natAbs_pos.mpr hne0
          rw [← hm, hlc, Int.natAbs_mul]; norm_num; omega
        obtain ⟨r, D₀, hD'eq, hd₀⟩ := ih D'.leadingCoeff.natAbs hlt D' hD'ne rfl
        refine ⟨r + 1, D₀, ?_, hd₀⟩
        rw [hD_eq, hD'eq, pow_succ']; ring
      · push Not at hall
        exact ⟨0, D, by simp, hall⟩
  exact hstrong D.leadingCoeff.natAbs D hD rfl

lemma evenPart_mem_intValued {f : LaurentPolynomial (RatFunc ℚ)} (hf : f ∈ intValued) :
    evenPart f ∈ intValued := by
  -- Step 1: Common denominator `D` for all coefficients of `f`.
  have hfrac : ∀ j : ℤ, ∃ (P D : Polynomial ℤ), D ≠ 0 ∧ f.coeff j = toRF P / toRF D :=
    fun j => exists_toRF_frac (f.coeff j)
  choose P₁ D₁ hD1_ne hD1_eq using hfrac
  let D : Polynomial ℤ := ∏ j ∈ f.coeff.support, D₁ j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hD1_ne j
  let P (j : ℤ) : Polynomial ℤ :=
    if j ∈ f.coeff.support then P₁ j * ∏ i ∈ f.coeff.support.erase j, D₁ i else 0
  have hP_eq : ∀ j : ℤ, f.coeff j = toRF (P j) / toRF D := fun j => by
    by_cases hj : j ∈ f.coeff.support
    · have hD_split : D = D₁ j * ∏ i ∈ f.coeff.support.erase j, D₁ i :=
        (Finset.mul_prod_erase f.coeff.support D₁ hj).symm
      have hprod_ne : toRF (∏ i ∈ f.coeff.support.erase j, D₁ i) ≠ 0 :=
        fun h0 => (Finset.prod_ne_zero_iff.mpr fun i _ => hD1_ne i)
          ((injective_iff_map_eq_zero _).mp toRF_injective _ h0)
      rw [hD1_eq j]
      simp only [P, if_pos hj, hD_split, map_mul]
      rw [mul_div_mul_right _ _ hprod_ne]
    · simp only [P, if_neg hj, map_zero, zero_div]
      exact Finsupp.notMem_support_iff.mp hj
  -- Step 2: Factor `D = 2^r * D₀` with `2 ∤ D₀`, and show `2^r ∣ P j` for all `j` via large `M`.
  obtain ⟨r, D₀, hD_fac, d₀, hd₀⟩ := factor_two_poly D hD_ne
  let M : ℕ := (f.coeff.support.sup fun j => (P j).natDegree) + 1
  have hvalM : evalK f (q ^ (M : ℤ)) ∈ ZLaurent := by
    simpa using hf (M : ℤ) false
  obtain ⟨Q, k₀, hQ⟩ := (mem_ZLaurent_iff _).mp hvalM
  let L : ℕ := k₀ + (f.coeff.support.sup fun j => j.natAbs) * M
  have hL_ge : ∀ j ∈ f.coeff.support, 0 ≤ j * (M : ℤ) + (L : ℤ) := fun j hj => by
    have h1 : j.natAbs ≤ f.coeff.support.sup fun i => i.natAbs := Finset.le_sup hj
    have h2 : -(j.natAbs : ℤ) ≤ j := by rw [Int.natCast_natAbs]; exact neg_abs_le j
    have h3 : (j.natAbs : ℤ) * (M : ℤ) ≤ ((f.coeff.support.sup fun i => i.natAbs) * M : ℕ) := by
      exact_mod_cast Nat.mul_le_mul_right M h1
    have h4 : ((f.coeff.support.sup fun i => i.natAbs) * M : ℕ) ≤ (L : ℤ) := by omega
    nlinarith
  have hD_rf : toRF D ≠ 0 := fun h0 => hD_ne ((injective_iff_map_eq_zero _).mp toRF_injective _ h0)
  have hpoly_eq : (2 : Polynomial ℤ) ^ r * D₀ * Q * Polynomial.X ^ (L - k₀) =
      ∑ j ∈ f.coeff.support, P j * Polynomial.X ^ (j * (M : ℤ) + (L : ℤ)).toNat := by
    apply toRF_injective
    rw [← hD_fac, map_mul, map_mul, map_pow, toRF_X, map_sum]
    have hLHS : toRF D * toRF Q * q ^ (L - k₀) = toRF D * evalK f (q ^ (M : ℤ)) * q ^ (L : ℤ) := by
      rw [hQ]
      have hpow : q ^ (-(k₀ : ℤ)) * q ^ (L : ℤ) = q ^ (L - k₀) := by
        rw [← zpow_add₀ q_ne_zero, ← zpow_natCast]; congr 1; omega
      calc toRF D * toRF Q * q ^ (L - k₀)
          = toRF D * toRF Q * (q ^ (-(k₀ : ℤ)) * q ^ (L : ℤ)) := by rw [hpow]
        _ = toRF D * (toRF Q * q ^ (-(k₀ : ℤ))) * q ^ (L : ℤ) := by ring
    rw [hLHS, evalK_eq_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_mul, map_pow, toRF_X, hP_eq j, ← mul_assoc (toRF D), mul_div_cancel₀ _ hD_rf,
      ← zpow_natCast, Int.toNat_of_nonneg (hL_ge j hj), zpow_add₀ q_ne_zero,
      ← zpow_mul, mul_comm (M : ℤ) j]
    ring
  have hdiv_P : ∀ j ∈ f.coeff.support, ∀ d : ℕ, (2 : ℤ) ^ r ∣ (P j).coeff d := by
    intro j hj d
    by_cases hd : (P j).natDegree < d
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd]; exact dvd_zero _
    · push Not at hd
      have hdM : d < M := Nat.lt_succ_of_le (hd.trans (Finset.le_sup (f := fun i => (P i).natDegree) hj))
      let idx : ℕ := (j * (M : ℤ) + (L : ℤ)).toNat + d
      have hcoeff := congrArg (fun R : Polynomial ℤ => R.coeff idx) hpoly_eq
      have hRHS : (∑ i ∈ f.coeff.support, P i * Polynomial.X ^ (i * (M : ℤ) + (L : ℤ)).toNat).coeff idx =
          (P j).coeff d := by
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
        · rw [mul_comm, Polynomial.coeff_X_pow_mul']
          simp only [idx, Nat.le_add_right, ↓reduceIte, add_tsub_cancel_left]
        · intro i hi hij
          rw [mul_comm, Polynomial.coeff_X_pow_mul']
          split_ifs with hle
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hiM : (P i).natDegree < M :=
              Nat.lt_succ_of_le (Finset.le_sup (f := fun t => (P t).natDegree) hi)
            have h1 := Int.toNat_of_nonneg (hL_ge j hj)
            have h2 := Int.toNat_of_nonneg (hL_ge i hi)
            have hdiff : (i * (M : ℤ) + (L : ℤ)).toNat + M ≤ idx := by
              have hne : i ≠ j := hij
              have : i < j ∨ j < i := lt_or_gt_of_ne hne
              rcases this with hlt | hgt
              · have : i * (M : ℤ) + (M : ℤ) ≤ j * (M : ℤ) := by nlinarith
                omega
              · have : j * (M : ℤ) + (M : ℤ) ≤ i * (M : ℤ) := by nlinarith
                omega
            omega
          · rfl
        · intro h; exact (h hj).elim
      rw [hRHS] at hcoeff
      rw [← hcoeff]
      have hpow2 : (2 : Polynomial ℤ) ^ r = Polynomial.C ((2 : ℤ) ^ r) := by simp
      rw [mul_assoc, mul_assoc, hpow2, Polynomial.coeff_C_mul]
      exact dvd_mul_right _ _
  -- Build reduced numerators `P₀ j` with `P j = 2^r * P₀ j`, so `f.coeff j = toRF (P₀ j) / toRF D₀`.
  let P₀ (j : ℤ) : Polynomial ℤ :=
    ∑ d ∈ (P j).support, Polynomial.monomial d ((P j).coeff d / (2 : ℤ) ^ r)
  have hP0_eq : ∀ j ∈ f.coeff.support, f.coeff j = toRF (P₀ j) / toRF D₀ := fun j hj => by
    have hPfac : P j = (2 : Polynomial ℤ) ^ r * P₀ j := by
      ext d
      have hpow2 : (2 : Polynomial ℤ) ^ r = Polynomial.C ((2 : ℤ) ^ r) := by simp
      rw [hpow2, Polynomial.coeff_C_mul]
      simp only [P₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hd : d ∈ (P j).support
      · rw [Finset.sum_eq_single d]
        · simp [Int.mul_ediv_cancel' (hdiv_P j hj d)]
        · intro i _ hi; simp [hi]
        · intro h; exact (h hd).elim
      · rw [Polynomial.notMem_support_iff.mp hd]; symm; rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun i hi => ?_
        have hid : i ≠ d := fun h => hd (h ▸ hi)
        simp [hid]
    rw [hP_eq j, hPfac, hD_fac, map_mul, map_mul]
    have h2ne : toRF ((2 : Polynomial ℤ) ^ r) ≠ 0 := by
      rw [map_pow, toRF_two]; exact pow_ne_zero r (by norm_num)
    exact mul_div_mul_left _ _ h2ne
  -- Step 3: For every `m, ε`, `2 * evalK (evenPart f) u ∈ ZLaurent` and `toRF D₀ * evalK (evenPart f) u ∈ ZLaurent`.
  intro m ε
  let u : RatFunc ℚ := (if ε then (-1 : RatFunc ℚ) else 1) * q ^ m
  have h2val : 2 * evalK (evenPart f) u ∈ ZLaurent := by
    rw [evalK_evenPart]
    have h1 := hf m ε
    have h2 : evalK f (-u) ∈ ZLaurent := by
      have hneg : -u = (if !ε then (-1 : RatFunc ℚ) else 1) * q ^ m := by
        cases ε <;> simp [u]
      rw [hneg]; exact hf m (!ε)
    exact ZLaurent.add_mem h1 h2
  have hD0val : toRF D₀ * evalK (evenPart f) u ∈ ZLaurent := by
    have hev : evalK (evenPart f) u =
        ∑ j ∈ f.coeff.support.filter (fun j => j % 2 = 0), f.coeff j * u ^ j := by
      unfold evenPart
      have hsum : ∀ (s : Finset ℤ) (g : ℤ → LaurentPolynomial (RatFunc ℚ)),
          evalK (∑ j ∈ s, g j) u = ∑ j ∈ s, evalK (g j) u := by
        intro s g; induction s using Finset.cons_induction with
        | empty => simp [evalK_zero]
        | cons x s hx ih => rw [Finset.sum_cons, evalK_add, ih, Finset.sum_cons]
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [evalK_C_mul, evalK_T]
    rw [hev, Finset.mul_sum]
    refine ZLaurent.sum_mem fun j hj => ?_
    have hj_supp : j ∈ f.coeff.support := (Finset.mem_filter.mp hj).1
    have hD0_ne : toRF D₀ ≠ 0 := fun h0 => by
      have : D₀ = 0 := (injective_iff_map_eq_zero _).mp toRF_injective _ h0
      exact hD_ne (by rw [hD_fac, this, mul_zero])
    rw [hP0_eq j hj_supp, ← mul_assoc, mul_div_cancel₀ _ hD0_ne]
    refine ZLaurent.mul_mem (toRF_mem_ZLaurent _) ?_
    have hu_mem : u ^ j ∈ ZLaurent := by
      have : u ^ j = ((if ε then (-1 : RatFunc ℚ) else 1) ^ j) * q ^ (m * j) := by
        rw [mul_zpow, ← zpow_mul]
      rw [this]
      refine ZLaurent.mul_mem ?_ (q_zpow_mem_ZLaurent _)
      cases ε
      · simp [ZLaurent.one_mem]
      · simp only [↓reduceIte]
        have hsq1 : ((-1 : RatFunc ℚ) ^ (2 : ℤ)) = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, neg_one_sq]
        rcases Int.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rw [← two_mul, zpow_mul, hsq1, one_zpow]; exact ZLaurent.one_mem
        · rw [zpow_add₀ (by norm_num), zpow_mul, hsq1, one_zpow, one_mul, zpow_one]
          exact ZLaurent.neg_mem ZLaurent.one_mem
    exact hu_mem
  obtain ⟨Q₁, k₁, hQ1⟩ := (mem_ZLaurent_iff _).mp h2val
  obtain ⟨Q₂, k₂, hQ2⟩ := (mem_ZLaurent_iff _).mp hD0val
  -- Equate `2 * toRF D₀ * evalK (evenPart f) u` in `Polynomial ℤ` and reduce mod 2.
  have hpoly2 : D₀ * Q₁ * Polynomial.X ^ k₂ = 2 * Q₂ * Polynomial.X ^ k₁ := by
    apply toRF_injective
    have h1 : toRF (D₀ * Q₁ * Polynomial.X ^ k₂) =
        toRF D₀ * (2 * evalK (evenPart f) u) * q ^ (k₁ + k₂ : ℤ) := by
      rw [map_mul, map_mul, map_pow, toRF_X, hQ1]
      have hp : q ^ (-(k₁ : ℤ)) * q ^ (k₁ + k₂ : ℤ) = q ^ k₂ := by
        rw [← zpow_add₀ q_ne_zero, ← zpow_natCast]; congr 1; omega
      calc toRF D₀ * toRF Q₁ * q ^ k₂
          = toRF D₀ * toRF Q₁ * (q ^ (-(k₁ : ℤ)) * q ^ (k₁ + k₂ : ℤ)) := by rw [hp]
        _ = toRF D₀ * (toRF Q₁ * q ^ (-(k₁ : ℤ))) * q ^ (k₁ + k₂ : ℤ) := by ring
    have h2 : toRF (2 * Q₂ * Polynomial.X ^ k₁) =
        2 * (toRF D₀ * evalK (evenPart f) u) * q ^ (k₁ + k₂ : ℤ) := by
      rw [map_mul, map_mul, map_pow, toRF_X, hQ2]
      have hp : q ^ (-(k₂ : ℤ)) * q ^ (k₁ + k₂ : ℤ) = q ^ k₁ := by
        rw [← zpow_add₀ q_ne_zero, ← zpow_natCast]; congr 1; omega
      rw [toRF_two]
      calc (2 : RatFunc ℚ) * toRF Q₂ * q ^ k₁
          = 2 * toRF Q₂ * (q ^ (-(k₂ : ℤ)) * q ^ (k₁ + k₂ : ℤ)) := by rw [hp]
        _ = 2 * (toRF Q₂ * q ^ (-(k₂ : ℤ))) * q ^ (k₁ + k₂ : ℤ) := by ring
    rw [h1, h2]; ring
  have hmap2 := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) hpoly2
  have h2mod : Polynomial.map (Int.castRingHom (ZMod 2)) (2 : Polynomial ℤ) = 0 := by
    rw [show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.map_C,
      show (Int.castRingHom (ZMod 2)) 2 = 0 by decide, Polynomial.C_0]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, h2mod, zero_mul] at hmap2
  have hD0_mod2 : Polynomial.map (Int.castRingHom (ZMod 2)) D₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun R : Polynomial (ZMod 2) => R.coeff d₀) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
    exact hd₀ hc
  have hX_mod2 : (Polynomial.X : Polynomial (ZMod 2)) ^ k₂ ≠ 0 :=
    pow_ne_zero k₂ Polynomial.X_ne_zero
  have hQ1_mod2 : Polynomial.map (Int.castRingHom (ZMod 2)) Q₁ = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hmap2).resolve_right hX_mod2)).resolve_left hD0_mod2
  have h2_div_Q1 : ∀ d : ℕ, (2 : ℤ) ∣ Q₁.coeff d := fun d => by
    have hc := congrArg (fun R : Polynomial (ZMod 2) => R.coeff d) hQ1_mod2
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] using hc
  let Q₁' : Polynomial ℤ := ∑ d ∈ Q₁.support, Polynomial.monomial d (Q₁.coeff d / 2)
  have hQ1_eq : Q₁ = 2 * Q₁' := by
    ext d
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [h2, Polynomial.coeff_C_mul]
    simp only [Q₁', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hd : d ∈ Q₁.support
    · rw [Finset.sum_eq_single d]
      · simp [Int.mul_ediv_cancel' (h2_div_Q1 d)]
      · intro i _ hi; simp [hi]
      · intro h; exact (h hd).elim
    · rw [Polynomial.notMem_support_iff.mp hd]; symm; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun i hi => ?_
      have hid : i ≠ d := fun h => hd (h ▸ hi)
      simp [hid]
  rw [mem_ZLaurent_iff]
  refine ⟨Q₁', k₁, ?_⟩
  apply mul_left_cancel₀ (show (2 : RatFunc ℚ) ≠ 0 by norm_num)
  rw [hQ1, hQ1_eq, map_mul, toRF_two]; ring

/-! ### 4. Support triangularity, linear independence, and `intValued ⊆ span basisElem` -/

lemma coeff_KShift_mul (a : ℤ) (f : LaurentPolynomial (RatFunc ℚ)) (j : ℤ) :
    (f * KShift a).coeff j =
      (q - q⁻¹)⁻¹ * (q ^ a * f.coeff (j - 1) - q ^ (-a) * f.coeff (j + 1)) := by
  unfold KShift K KInv
  rw [mul_comm f, mul_assoc, coeff_C_mul_eq, sub_mul, coeff_sub_eq]
  rw [mul_assoc, mul_assoc, coeff_C_mul_eq, coeff_C_mul_eq, coeff_T_mul_eq, coeff_T_mul_eq,
    sub_neg_eq_add]

lemma KBinom_support_props (n : ℕ) :
    (∀ j : ℤ, (n : ℤ) < |j| → (KBinom 0 n).coeff j = 0) ∧
    (∀ j : ℤ, j % 2 ≠ (n : ℤ) % 2 → (KBinom 0 n).coeff j = 0) ∧
    (KBinom 0 n).coeff (n : ℤ) ≠ 0 ∧
    (KBinom 0 n).coeff (-(n : ℤ)) ≠ 0 := by
  induction n with
  | zero =>
    have h0 : KBinom 0 0 = C 1 * T 0 := by simp [KBinom, qFact]
    rw [h0]
    refine ⟨fun j hj => ?_, fun j hj => ?_, by simp, by simp⟩
    · have hj0 : j ≠ 0 := fun h => by subst h; simp at hj
      rw [coeff_C_mul_eq, T_apply, if_neg hj0.symm, mul_zero]
    · have hj0 : j ≠ 0 := fun h => by subst h; simp at hj
      rw [coeff_C_mul_eq, T_apply, if_neg hj0.symm, mul_zero]
  | succ n ih =>
    obtain ⟨hgt, hpar, htop, hbot⟩ := ih
    have hstep : KBinom 0 (n + 1) =
        C (qInt ((n : ℤ) + 1))⁻¹ * (KBinom 0 n * KShift (-(n : ℤ))) := by
      unfold KBinom qFact
      rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_inv, map_mul]
      simp only [zero_sub]
      ring
    have hinv_ne : (qInt ((n : ℤ) + 1))⁻¹ ≠ 0 := inv_ne_zero (qInt_ne_zero (by omega))
    have hcoeff : ∀ j : ℤ, (KBinom 0 (n + 1)).coeff j =
        (qInt ((n : ℤ) + 1))⁻¹ * ((q - q⁻¹)⁻¹ *
          (q ^ (-(n : ℤ)) * (KBinom 0 n).coeff (j - 1) -
           q ^ (n : ℤ) * (KBinom 0 n).coeff (j + 1))) := fun j => by
      rw [hstep, coeff_C_mul_eq, coeff_KShift_mul, neg_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [hcoeff, hgt (j - 1) (by rw [lt_abs] at hj ⊢; omega),
        hgt (j + 1) (by rw [lt_abs] at hj ⊢; omega)]; simp
    · intro j hj
      rw [hcoeff, hpar (j - 1) (by omega), hpar (j + 1) (by omega)]; simp
    · rw [hcoeff, hgt ((n + 1 : ℕ) + 1) (by rw [lt_abs]; left; omega), mul_zero, sub_zero]
      have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      rw [hsub]
      exact mul_ne_zero hinv_ne (mul_ne_zero (inv_ne_zero q_sub_inv_ne_zero)
        (mul_ne_zero (q_zpow_ne_zero _) htop))
    · rw [hcoeff, hgt (-((n + 1 : ℕ) : ℤ) - 1) (by rw [lt_abs]; right; omega), mul_zero, zero_sub]
      have hadd : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
      rw [hadd]
      exact mul_ne_zero hinv_ne (mul_ne_zero (inv_ne_zero q_sub_inv_ne_zero)
        (neg_ne_zero.mpr (mul_ne_zero (q_zpow_ne_zero _) hbot)))

/-- Parity-grouped basis elements: `uPar false n` are even, `uPar true n` are odd. -/
noncomputable def uPar (odd : Bool) (n : ℕ) : LaurentPolynomial (RatFunc ℚ) :=
  basisElem (odd != decide (n % 2 = 1), n)

/-- Pivot exponent for `uPar odd n`. -/
def parPos (odd : Bool) (n : ℕ) : ℤ :=
  if odd != decide (n % 2 = 1) then ((n + 1 : ℕ) : ℤ) else -((n : ℕ) : ℤ)

/-- Rank ordering on exponents of a fixed parity. -/
def parRank (j : ℤ) : ℕ :=
  if 0 < j then j.toNat - 1 else (-j).toNat

lemma parRank_parPos (odd : Bool) (n : ℕ) : parRank (parPos odd n) = n := by
  unfold parRank parPos
  split_ifs <;> omega

lemma uPar_props (odd : Bool) (n : ℕ) :
    (∀ j : ℤ, j % 2 ≠ (if odd then 1 else 0) → (uPar odd n).coeff j = 0) ∧
    (∀ j : ℤ, (uPar odd n).coeff j ≠ 0 → parRank j ≤ n) ∧
    (uPar odd n).coeff (parPos odd n) ≠ 0 := by
  obtain ⟨hgt, hpar, htop, hbot⟩ := KBinom_support_props n
  unfold uPar basisElem parPos
  by_cases hδ : (odd != decide (n % 2 = 1)) = true
  · rw [if_pos hδ, if_pos hδ]
    have hKmul : ∀ j : ℤ, (K * KBinom 0 n).coeff j = (KBinom 0 n).coeff (j - 1) := fun j =>
      coeff_T_mul_eq 1 (KBinom 0 n) j
    have hpar_rel : (n : ℤ) % 2 ≠ (if odd then 1 else 0) := by
      cases odd <;> simp at hδ ⊢ <;> omega
    refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
    · rw [hKmul]; exact hpar (j - 1) (by cases odd <;> simp at hδ hj ⊢ <;> omega)
    · rw [hKmul] at hj
      have hle : |j - 1| ≤ (n : ℤ) := by by_contra h; push Not at h; exact hj (hgt _ h)
      have hp : (j - 1) % 2 = (n : ℤ) % 2 := by by_contra h; exact hj (hpar _ h)
      rw [abs_le] at hle
      unfold parRank; split_ifs <;> omega
    · rw [hKmul]; convert htop using 2; omega
  · rw [if_neg hδ, if_neg hδ, one_mul]
    refine ⟨fun j hj => ?_, fun j hj => ?_, hbot⟩
    · exact hpar j (by cases odd <;> simp at hδ hj ⊢ <;> omega)
    · have hle : |j| ≤ (n : ℤ) := by by_contra h; push Not at h; exact hj (hgt _ h)
      have hp : j % 2 = (n : ℤ) % 2 := by by_contra h; exact hj (hpar _ h)
      rw [abs_le] at hle
      unfold parRank; split_ifs <;> omega

lemma uPar_linearIndependent_RF (odd : Bool) :
    LinearIndependent (RatFunc ℚ) (uPar odd) := by
  rw [linearIndependent_iff']
  have hcard : ∀ (k : ℕ) (s : Finset ℕ) (c : ℕ → RatFunc ℚ),
      s.card = k → ∑ i ∈ s, c i • uPar odd i = 0 → ∀ i ∈ s, c i = 0 := by
    intro k
    induction k with
    | zero =>
      intro s c h0 _ i hi
      rw [Finset.card_eq_zero.mp h0] at hi
      exact (Finset.notMem_empty i hi).elim
    | succ k ih =>
      intro s c hcard hsum
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      let N := s.max' hne
      have hN : N ∈ s := Finset.max'_mem s hne
      have hle : ∀ i ∈ s, i ≤ N := fun i hi => Finset.le_max' s i hi
      have hcoeff := congrArg (fun g : LaurentPolynomial (RatFunc ℚ) => g.coeff (parPos odd N)) hsum
      have hzero : (∑ i ∈ s, c i • uPar odd i).coeff (parPos odd N) =
          c N * (uPar odd N).coeff (parPos odd N) := by
        rw [show (∑ i ∈ s, c i • uPar odd i) = ∑ i ∈ s, C (c i) * uPar odd i from
          Finset.sum_congr rfl fun i _ => by rw [C_mul_eq_smul_RF]]
        rw [coeff_finset_sum, Finset.sum_eq_single N]
        · rw [coeff_C_mul_eq]
        · intro i hi hiN
          rw [coeff_C_mul_eq]
          have hlt : i < N := lt_of_le_of_ne (hle i hi) hiN
          have h0 : (uPar odd i).coeff (parPos odd N) = 0 := by
            by_contra hne0
            have := (uPar_props odd i).2.1 (parPos odd N) hne0
            rw [parRank_parPos] at this; omega
          rw [h0, mul_zero]
        · intro h; exact (h hN).elim
      rw [hzero, AddMonoidAlgebra.coeff_zero] at hcoeff
      have hcN : c N = 0 := (mul_eq_zero.mp hcoeff).resolve_right (uPar_props odd N).2.2
      have hsum' : ∑ j ∈ s.erase N, c j • uPar odd j = 0 := by
        have := Finset.add_sum_erase s (fun j => c j • uPar odd j) hN
        rw [hcN, zero_smul, zero_add] at this
        exact this.trans hsum
      have hcard' : (s.erase N).card = k := by
        rw [Finset.card_erase_of_mem hN, hcard]; omega
      have hrest := ih (s.erase N) c hcard' hsum'
      intro i hi
      by_cases hiN : i = N
      · exact hiN ▸ hcN
      · exact hrest i (Finset.mem_erase.mpr ⟨hiN, hi⟩)
  exact fun s c hsum => hcard s.card s c rfl hsum

lemma basisElem_linearIndependent : LinearIndependent ZLaurent basisElem := by
  rw [linearIndependent_iff']
  intro s c hsum
  have hsum_RF : ∑ p ∈ s, (c p : RatFunc ℚ) • basisElem p = 0 := hsum
  -- Split `s` into even and odd basis elements.
  have hsplit : ∀ f : LaurentPolynomial (RatFunc ℚ),
      (∀ j, j % 2 ≠ 0 → f.coeff j = 0) → ∀ g : LaurentPolynomial (RatFunc ℚ),
      (∀ j, j % 2 ≠ 1 → g.coeff j = 0) → f + g = 0 → f = 0 ∧ g = 0 := fun f hf g hg hfg => by
    constructor
    · ext j
      have hc := congrArg (fun h : LaurentPolynomial (RatFunc ℚ) => h.coeff j) hfg
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero,
        Finsupp.add_apply, Finsupp.zero_apply] at hc ⊢
      by_cases hj : j % 2 = 0
      · rw [hg j (by omega), add_zero] at hc; exact hc
      · exact hf j hj
    · ext j
      have hc := congrArg (fun h : LaurentPolynomial (RatFunc ℚ) => h.coeff j) hfg
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero,
        Finsupp.add_apply, Finsupp.zero_apply] at hc ⊢
      by_cases hj : j % 2 = 1
      · rw [hf j (by omega), zero_add] at hc; exact hc
      · exact hg j hj
  let eOf (odd : Bool) (n : ℕ) : Bool × ℕ := (odd != decide (n % 2 = 1), n)
  let sEven : Finset ℕ := (s.filter fun p => p.1 = decide (p.2 % 2 = 1)).image Prod.snd
  let sOdd : Finset ℕ := (s.filter fun p => p.1 = decide (p.2 % 2 = 0)).image Prod.snd
  let fEven : LaurentPolynomial (RatFunc ℚ) := ∑ n ∈ sEven, (c (eOf false n) : RatFunc ℚ) • uPar false n
  let fOdd : LaurentPolynomial (RatFunc ℚ) := ∑ n ∈ sOdd, (c (eOf true n) : RatFunc ℚ) • uPar true n
  have hsum_eq : fEven + fOdd = 0 := by
    have hdisj : Disjoint (s.filter fun p => p.1 = decide (p.2 % 2 = 1))
        (s.filter fun p => p.1 = decide (p.2 % 2 = 0)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      cases hp : p.1 <;> simp [hp] at h1 h2 <;> omega
    have hunion : s.filter (fun p => p.1 = decide (p.2 % 2 = 1)) ∪
        s.filter (fun p => p.1 = decide (p.2 % 2 = 0)) = s := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hm : p.2 % 2 = 1
        · cases hp : p.1 <;> simp [h, hm]
        · cases hp : p.1 <;> simp [h, show p.2 % 2 = 0 by omega]
    have h1 : fEven = ∑ p ∈ s.filter (fun p => p.1 = decide (p.2 % 2 = 1)),
        (c p : RatFunc ℚ) • basisElem p := by
      dsimp only [fEven, sEven]
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hδ := (Finset.mem_filter.mp hp).2
        have hp_eq : eOf false p.2 = p := by
          cases p with | mk δ n => simp [eOf]; exact hδ.symm
        change (c (eOf false p.2) : RatFunc ℚ) • basisElem (eOf false p.2) = _
        rw [hp_eq]
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (by rw [h1, h2, heq]) heq
    have h2 : fOdd = ∑ p ∈ s.filter (fun p => p.1 = decide (p.2 % 2 = 0)),
        (c p : RatFunc ℚ) • basisElem p := by
      dsimp only [fOdd, sOdd]
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hδ := (Finset.mem_filter.mp hp).2
        have hp_eq : eOf true p.2 = p := by
          cases p with | mk δ n =>
            simp only [eOf, Prod.mk.injEq, and_true]
            simp only at hδ; rw [hδ]; cases hn : decide (n % 2 = 1) <;> simp at hn ⊢ <;> omega
        change (c (eOf true p.2) : RatFunc ℚ) • basisElem (eOf true p.2) = _
        rw [hp_eq]
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (by rw [h1, h2, heq]) heq
    rw [h1, h2, ← Finset.sum_union hdisj, hunion]
    exact hsum_RF
  have hfE : ∀ j, j % 2 ≠ 0 → fEven.coeff j = 0 := fun j hj => by
    dsimp only [fEven]
    rw [show (∑ n ∈ sEven, (c (eOf false n) : RatFunc ℚ) • uPar false n) =
      ∑ n ∈ sEven, C (c (eOf false n) : RatFunc ℚ) * uPar false n from
      Finset.sum_congr rfl fun n _ => by rw [C_mul_eq_smul_RF]]
    rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [coeff_C_mul_eq, (uPar_props false n).1 j (by simpa using hj), mul_zero]
  have hfO : ∀ j, j % 2 ≠ 1 → fOdd.coeff j = 0 := fun j hj => by
    dsimp only [fOdd]
    rw [show (∑ n ∈ sOdd, (c (eOf true n) : RatFunc ℚ) • uPar true n) =
      ∑ n ∈ sOdd, C (c (eOf true n) : RatFunc ℚ) * uPar true n from
      Finset.sum_congr rfl fun n _ => by rw [C_mul_eq_smul_RF]]
    rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [coeff_C_mul_eq, (uPar_props true n).1 j (by simpa using hj), mul_zero]
  obtain ⟨hE0, hO0⟩ := hsplit fEven hfE fOdd hfO hsum_eq
  have hce := (linearIndependent_iff'.mp (uPar_linearIndependent_RF false)) sEven _ hE0
  have hco := (linearIndependent_iff'.mp (uPar_linearIndependent_RF true)) sOdd _ hO0
  intro p hp
  cases p with | mk δ n =>
  by_cases hδ : δ = decide (n % 2 = 1)
  · have hn : n ∈ sEven := Finset.mem_image.mpr ⟨(δ, n), Finset.mem_filter.mpr ⟨hp, hδ⟩, rfl⟩
    have hc0 := hce n hn
    have hp_eq : eOf false n = (δ, n) := by simp [eOf, hδ]
    rw [hp_eq] at hc0
    exact Subtype.ext hc0
  · have hδ' : δ = decide (n % 2 = 0) := by cases δ <;> simp at hδ ⊢ <;> omega
    have hn : n ∈ sOdd := Finset.mem_image.mpr ⟨(δ, n), Finset.mem_filter.mpr ⟨hp, hδ'⟩, rfl⟩
    have hc0 := hco n hn
    have hp_eq : eOf true n = (δ, n) := by
      simp only [eOf, Prod.mk.injEq, and_true]; rw [hδ']
      cases hn1 : decide (n % 2 = 1) <;> simp at hn1 ⊢ <;> omega
    rw [hp_eq] at hc0
    exact Subtype.ext hc0

lemma parity_mem_span_RF (odd : Bool) (f : LaurentPolynomial (RatFunc ℚ))
    (hf : ∀ j : ℤ, j % 2 ≠ (if odd then 1 else 0) → f.coeff j = 0) :
    ∃ (N : ℕ) (c : ℕ → RatFunc ℚ), f = ∑ n ∈ Finset.range N, C (c n) * uPar odd n := by
  have hstrong : ∀ (M : ℕ) (f : LaurentPolynomial (RatFunc ℚ)),
      (∀ j : ℤ, j % 2 ≠ (if odd then 1 else 0) → f.coeff j = 0) →
      (∀ j ∈ f.coeff.support, parRank j < M) →
      ∃ c : ℕ → RatFunc ℚ, f = ∑ n ∈ Finset.range M, C (c n) * uPar odd n := by
    intro M
    induction M with
    | zero =>
      intro f _ hsupp
      refine ⟨fun _ => 0, ?_⟩
      ext j
      simp only [Finset.range_zero, Finset.sum_empty, AddMonoidAlgebra.coeff_zero]
      by_contra hne
      have := hsupp j (Finsupp.mem_support_iff.mpr hne)
      omega
    | succ M ih =>
      intro f hf hsupp
      let a : RatFunc ℚ := f.coeff (parPos odd M) / (uPar odd M).coeff (parPos odd M)
      let f' : LaurentPolynomial (RatFunc ℚ) := f - C a * uPar odd M
      have hf' : ∀ j : ℤ, j % 2 ≠ (if odd then 1 else 0) → f'.coeff j = 0 := fun j hj => by
        simp only [f', coeff_sub_eq, coeff_C_mul_eq,
          hf j hj, (uPar_props odd M).1 j hj, mul_zero, sub_self]
      have hsupp' : ∀ j ∈ f'.coeff.support, parRank j < M := fun j hj => by
        have hne : f'.coeff j ≠ 0 := Finsupp.mem_support_iff.mp hj
        have hle : parRank j ≤ M := by
          by_cases hfj : f.coeff j ≠ 0
          · exact Nat.lt_succ_iff.mp (hsupp j (Finsupp.mem_support_iff.mpr hfj))
          · push Not at hfj
            have hu : (uPar odd M).coeff j ≠ 0 := by
              intro h0; apply hne
              simp [f', coeff_C_mul_eq, hfj, h0]
            exact (uPar_props odd M).2.1 j hu
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hj_par : j % 2 = (if odd then 1 else 0) := by
          by_contra hp; exact hne (hf' j hp)
        have hj_eq : j = parPos odd M := by
          unfold parRank at heq; unfold parPos
          by_cases hδ : (odd != decide (M % 2 = 1)) = true
          · rw [if_pos hδ]
            split_ifs at heq with hjpos
            · omega
            · exfalso; cases odd <;> simp at hδ hj_par ⊢ <;> omega
          · rw [if_neg hδ]
            split_ifs at heq with hjpos
            · exfalso; cases odd <;> simp at hδ hj_par ⊢ <;> omega
            · omega
        apply hne
        rw [hj_eq]
        simp only [f', coeff_sub_eq, coeff_C_mul_eq, a]
        rw [div_mul_cancel₀ _ (uPar_props odd M).2.2, sub_self]
      obtain ⟨c, hc⟩ := ih f' hf' hsupp'
      refine ⟨fun n => if n = M then a else c n, ?_⟩
      rw [Finset.sum_range_succ]
      dsimp only
      rw [if_pos rfl]
      have hsum : ∑ n ∈ Finset.range M, C (if n = M then a else c n) * uPar odd n = f' := by
        rw [hc]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [if_neg (Finset.mem_range.mp hn).ne]
      rw [hsum]; simp [f']
  let M := (f.coeff.support.sup parRank) + 1
  obtain ⟨c, hc⟩ := hstrong M f hf (fun j hj => Nat.lt_succ_of_le (Finset.le_sup hj))
  exact ⟨M, c, hc⟩

lemma parity_intValued_mem_span (odd : Bool) {f : LaurentPolynomial (RatFunc ℚ)}
    (hf : f ∈ intValued) (hpar : ∀ j : ℤ, j % 2 ≠ (if odd then 1 else 0) → f.coeff j = 0) :
    f ∈ Submodule.span ZLaurent (Set.range basisElem) := by
  obtain ⟨N, c, hfc⟩ := parity_mem_span_RF odd f hpar
  have hc_mem : ∀ m : ℕ, m < N → c m ∈ ZLaurent := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmN
      have hval : evalK f (q ^ (m : ℤ)) ∈ ZLaurent := by simpa using hf (m : ℤ) false
      have heval : evalK f (q ^ (m : ℤ)) =
          ∑ n ∈ Finset.range N, c n * evalK (uPar odd n) (q ^ (m : ℤ)) := by
        rw [hfc]
        have hsum : ∀ (s : Finset ℕ) (g : ℕ → LaurentPolynomial (RatFunc ℚ)),
            evalK (∑ n ∈ s, g n) (q ^ (m : ℤ)) = ∑ n ∈ s, evalK (g n) (q ^ (m : ℤ)) := by
          intro s g; induction s using Finset.cons_induction with
          | empty => simp [evalK_zero]
          | cons x s hx ihs => rw [Finset.sum_cons, evalK_add, ihs, Finset.sum_cons]
        rw [hsum]
        refine Finset.sum_congr rfl fun n _ => evalK_C_mul _ _ _
      have hu_eval : ∀ n : ℕ, evalK (uPar odd n) (q ^ (m : ℤ)) =
          (if odd != decide (n % 2 = 1) then q ^ (m : ℤ) else 1) * qBinom (m : ℤ) n := fun n => by
        unfold uPar basisElem
        rw [evalK_mul (q_zpow_ne_zero m)]
        have h1 : evalK (if odd != decide (n % 2 = 1) then K else 1) (q ^ (m : ℤ)) =
            if odd != decide (n % 2 = 1) then q ^ (m : ℤ) else 1 := by
          split_ifs <;> simp [K, evalK_T, evalK_one]
        have h2 : evalK (KBinom 0 n) (q ^ (m : ℤ)) = qBinom (m : ℤ) n := by
          simpa using evalK_KBinom 0 (m : ℤ) false n
        rw [h1, h2]
      have hgt0 : ∀ n : ℕ, m < n → qBinom (m : ℤ) n = 0 := fun n hmn => by
        unfold qBinom
        have h0 : (∏ i ∈ Finset.range n, qInt ((m : ℤ) - (i : ℤ))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr hmn) (by simp [qInt])
        simp [h0]
      have hdiag1 : qBinom (m : ℤ) m = 1 := by
        unfold qBinom
        have hprod : (∏ i ∈ Finset.range m, qInt ((m : ℤ) - (i : ℤ))) = qFact m := by
          unfold qFact
          rw [← Finset.prod_range_reflect (fun i => qInt ((i : ℤ) + 1)) m]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hlt : i < m := Finset.mem_range.mp hi
          congr 1; omega
        rw [hprod, div_self (qFact_ne_zero m)]
      have hsplit : ∑ n ∈ Finset.range N, c n * evalK (uPar odd n) (q ^ (m : ℤ)) =
          (∑ n ∈ Finset.range m, c n * evalK (uPar odd n) (q ^ (m : ℤ))) +
          c m * (if odd != decide (m % 2 = 1) then q ^ (m : ℤ) else 1) := by
        have hsub : Finset.range (m + 1) ⊆ Finset.range N := Finset.range_mono hmN
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_range_succ, hu_eval m, hdiag1, mul_one]
        · intro n _ hn
          have hmn : m < n := by rw [Finset.mem_range] at hn; omega
          rw [hu_eval n, hgt0 n hmn, mul_zero, mul_zero]
      rw [heval, hsplit] at hval
      have hprev : (∑ n ∈ Finset.range m, c n * evalK (uPar odd n) (q ^ (m : ℤ))) ∈ ZLaurent := by
        refine ZLaurent.sum_mem fun n hn => ?_
        have hnm : n < m := Finset.mem_range.mp hn
        refine ZLaurent.mul_mem (ih n hnm (hnm.trans hmN)) ?_
        rw [hu_eval n]
        refine ZLaurent.mul_mem ?_ (qBinom_nat_mem_ZLaurent m n)
        split_ifs
        · exact q_zpow_mem_ZLaurent m
        · exact ZLaurent.one_mem
      have hterm : c m * (if odd != decide (m % 2 = 1) then q ^ (m : ℤ) else 1) ∈ ZLaurent := by
        have := ZLaurent.sub_mem hval hprev
        simpa using this
      by_cases hδ : (odd != decide (m % 2 = 1)) = true
      · rw [if_pos hδ] at hterm
        have hmul := ZLaurent.mul_mem hterm (q_zpow_mem_ZLaurent (-m))
        have hcancel : c m * q ^ (m : ℤ) * q ^ (-(m : ℤ)) = c m := by
          rw [mul_assoc, ← zpow_add₀ q_ne_zero, add_neg_cancel, zpow_zero, mul_one]
        rwa [hcancel] at hmul
      · rwa [if_neg hδ, mul_one] at hterm
  rw [hfc]
  refine Submodule.sum_mem _ fun n hn => ?_
  have hcZ : c n ∈ ZLaurent := hc_mem n (Finset.mem_range.mp hn)
  have hsmul : C (c n) * uPar odd n = (⟨c n, hcZ⟩ : ZLaurent) • uPar odd n := by
    rw [C_mul_eq_smul_RF]; rfl
  rw [hsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(odd != decide (n % 2 = 1), n), rfl⟩)

lemma intValued_subset_span {f : LaurentPolynomial (RatFunc ℚ)} (hf : f ∈ intValued) :
    f ∈ Submodule.span ZLaurent (Set.range basisElem) := by
  have hev_mem : evenPart f ∈ intValued := evenPart_mem_intValued hf
  have hodd_mem : f - evenPart f ∈ intValued := fun m ε => by
    rw [evalK_sub]; exact ZLaurent.sub_mem (hf m ε) (hev_mem m ε)
  have hev_par : ∀ j : ℤ, j % 2 ≠ 0 → (evenPart f).coeff j = 0 := fun j hj => by
    unfold evenPart
    rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi0 : i % 2 = 0 := (Finset.mem_filter.mp hi).2
    have hij : i ≠ j := fun h => hj (h ▸ hi0)
    rw [coeff_C_mul_eq, T_apply]
    simp [hij]
  have hodd_par : ∀ j : ℤ, j % 2 ≠ 1 → (f - evenPart f).coeff j = 0 := fun j hj => by
    have hj0 : j % 2 = 0 := by omega
    rw [coeff_sub_eq]
    unfold evenPart
    rw [coeff_finset_sum]
    by_cases hjs : j ∈ f.coeff.support
    · rw [Finset.sum_eq_single j]
      · rw [coeff_C_mul_eq, T_apply]; simp
      · intro i _ hij; rw [coeff_C_mul_eq, T_apply]; simp [hij]
      · intro h; exact (h (Finset.mem_filter.mpr ⟨hjs, hj0⟩)).elim
    · rw [Finsupp.notMem_support_iff.mp hjs, Finset.sum_eq_zero]
      · simp
      · intro i hi
        have hij : i ≠ j := fun h => hjs (h ▸ (Finset.mem_filter.mp hi).1)
        rw [coeff_C_mul_eq, T_apply]; simp [hij]
  have h1 := parity_intValued_mem_span false hev_mem (by simpa using hev_par)
  have h2 := parity_intValued_mem_span true hodd_mem (by simpa using hodd_par)
  have heq : f = evenPart f + (f - evenPart f) := by abel
  rw [heq]
  exact Submodule.add_mem _ h1 h2

end OMA.P_mo_435691

theorem OMA.solution : type_of% @OMA.S_mo_435691.main := by
  refine ⟨OMA.P_mo_435691.basisElem_linearIndependent, ?_, ?_, ?_⟩
  · intro f
    exact ⟨fun h => OMA.P_mo_435691.span_subset_algA₀ h,
      fun h => OMA.P_mo_435691.intValued_subset_span
        (OMA.P_mo_435691.algA_subset_intValued (OMA.P_mo_435691.algA₀_le_algA h))⟩
  · intro f
    exact ⟨fun h => OMA.P_mo_435691.algA₀_le_algA h,
      fun h => OMA.P_mo_435691.span_subset_algA₀
        (OMA.P_mo_435691.intValued_subset_span (OMA.P_mo_435691.algA_subset_intValued h))⟩
  · intro f
    exact ⟨fun h => OMA.P_mo_435691.algA_subset_intValued h,
      fun h => OMA.P_mo_435691.algA₀_le_algA
        (OMA.P_mo_435691.span_subset_algA₀ (OMA.P_mo_435691.intValued_subset_span h))⟩
