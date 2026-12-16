import OMAStatements.S_mo_350404
import Mathlib

namespace MO350404Proof

abbrev q0 (k : Type*) [Field k] := MvPowerSeries (Fin 2) k

abbrev q1 (k : Type*) [Field k] := FractionRing (q0 k)

noncomputable def q2 {k : Type*} [Field k] : q0 k := MvPowerSeries.X 0

noncomputable def q3 {k : Type*} [Field k] : q0 k := MvPowerSeries.X 1

noncomputable def q4 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
lemma q5 (a b : ℕ) : q4 a b 0 = a := by
  simp [q4]

@[simp]
lemma q6 (a b : ℕ) : q4 a b 1 = b := by
  simp [q4]

lemma q7 (d : Fin 2 →₀ ℕ) : d = q4 (d 0) (d 1) := by
  ext i
  fin_cases i <;> simp [q4]

lemma q8 (a b : ℕ) : Finsupp.degree (q4 a b) = a + b := by
  simp [q4, map_add, Finsupp.degree_single]

lemma q9 (a₁ b₁ a₂ b₂ : ℕ) :
    q4 a₁ b₁ ≤ q4 a₂ b₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  simp [Finsupp.le_def, Fin.forall_fin_two]

lemma q10 (a₁ b₁ a₂ b₂ : ℕ) :
    q4 a₁ b₁ - q4 a₂ b₂ = q4 (a₁ - a₂) (b₁ - b₂) := by
  ext i
  fin_cases i <;> simp [q4]

lemma q11 {k : Type*} [Field k] (a : ℕ) :
    (q2 (k := k)) ^ a = MvPowerSeries.monomial (Finsupp.single 0 a) 1 := by
  induction a with
  | zero =>
    simp [MvPowerSeries.monomial_zero_eq_C]
  | succ n ih =>
    rw [pow_succ, ih, q2, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
      ← Finsupp.single_add]

lemma q12 {k : Type*} [Field k] (b : ℕ) :
    (q3 (k := k)) ^ b = MvPowerSeries.monomial (Finsupp.single 1 b) 1 := by
  induction b with
  | zero =>
    simp [MvPowerSeries.monomial_zero_eq_C]
  | succ n ih =>
    rw [pow_succ, ih, q3, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
      ← Finsupp.single_add]

lemma q13 {k : Type*} [Field k] (a b : ℕ) :
    (q2 (k := k)) ^ a * (q3 (k := k)) ^ b = MvPowerSeries.monomial (q4 a b) 1 := by
  rw [q11, q12, MvPowerSeries.monomial_mul_monomial, one_mul]
  rfl

lemma q14 {k : Type*} [Field k] (a : ℕ) :
    ((q2 (k := k)) ^ a).order = a := by
  rw [q11, MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single]

lemma q15 {k : Type*} [Field k] (b : ℕ) :
    ((q3 (k := k)) ^ b).order = b := by
  rw [q12, MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single]

lemma q16 {k : Type*} [Field k] (a : ℕ) : (q2 (k := k)) ^ a ≠ 0 := by
  intro h
  have hord := q14 (k := k) a
  rw [h, MvPowerSeries.order_zero] at hord
  exact ENat.top_ne_natCast a hord

lemma q17 {k : Type*} [Field k] (b : ℕ) : (q3 (k := k)) ^ b ≠ 0 := by
  intro h
  have hord := q15 (k := k) b
  rw [h, MvPowerSeries.order_zero] at hord
  exact ENat.top_ne_natCast b hord

lemma q18 {k : Type*} [Field k] (G : q0 k) (a b c d : ℕ) :
    MvPowerSeries.coeff (q4 c d) (G * ((q2 (k := k)) ^ a * (q3 (k := k)) ^ b)) =
      if a ≤ c ∧ b ≤ d then MvPowerSeries.coeff (q4 (c - a) (d - b)) G else 0 := by
  classical
  simp [q13, MvPowerSeries.coeff_mul_monomial, q9, q10]

lemma q19 {k : Type*} [Field k] (F : q0 k) (b c d : ℕ) (h : d < b) :
    MvPowerSeries.coeff (q4 c d) ((q3 (k := k)) ^ b * F) = 0 := by
  classical
  rw [q12, MvPowerSeries.coeff_monomial_mul, if_neg]
  intro hle
  have h1 := hle 1
  simp [q4] at h1
  omega

lemma q20 {k : Type*} [Field k] (G : nonZeroDivisors (q0 k)) :
    OMA.S_mo_350404.fracVal (Localization.mk 0 G) = ⊤ := by
  classical
  change (if (0 : q0 k) = 0 then (⊤ : WithTop ℤ)
    else ((((0 : q0 k).order.toNat : ℤ) - (G.1.order.toNat : ℤ)) : ℤ)) = ⊤
  simp

lemma q21 {k : Type*} [Field k] {F : q0 k} (hF : F ≠ 0)
    (G : nonZeroDivisors (q0 k)) :
    OMA.S_mo_350404.fracVal (Localization.mk F G) =
      ((((F.order.toNat : ℤ) - (G.1.order.toNat : ℤ)) : ℤ) : WithTop ℤ) := by
  classical
  change (if F = 0 then (⊤ : WithTop ℤ)
    else (((F.order.toNat : ℤ) - (G.1.order.toNat : ℤ)) : ℤ)) = _
  simp [hF]

lemma q22 {k : Type*} [Field k] (F G : q0 k) (hG : G ≠ 0) :
    algebraMap (q0 k) (q1 k) F / algebraMap (q0 k) (q1 k) G =
      Localization.mk F ⟨G, mem_nonZeroDivisors_of_ne_zero hG⟩ := by
  rw [div_eq_mul_inv]
  symm
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  have hG' : algebraMap (q0 k) (q1 k) G ≠ 0 := by
    intro h0
    exact hG (IsFractionRing.injective (q0 k) (q1 k) (by simpa using h0))
  apply mul_left_cancel₀ hG'
  rw [mul_inv_cancel₀ hG', ← IsLocalization.mk'_eq_mul_mk'_one]
  exact IsLocalization.mk'_self _ _

lemma q23 {k : Type*} [Field k] {F G : q0 k} (hF : F ≠ 0) (hG : G ≠ 0) :
    OMA.S_mo_350404.fracVal (algebraMap (q0 k) (q1 k) F / algebraMap (q0 k) (q1 k) G) =
      ((((F.order.toNat : ℤ) - (G.order.toNat : ℤ)) : ℤ) : WithTop ℤ) := by
  rw [q22 F G hG, q21 hF]

lemma q24 {k : Type*} [Field k] :
    OMA.S_mo_350404.fracVal (0 : q1 k) = ⊤ := by
  have h0 : (0 : q1 k) = Localization.mk 0 1 := by
    rw [Localization.mk_zero]
  rw [h0, q20]

lemma q25 {k : Type*} [Field k] (x : q1 k) :
    OMA.S_mo_350404.fracVal (-x) = OMA.S_mo_350404.fracVal x := by
  refine Localization.induction_on x ?_
  rintro ⟨F, G⟩
  rw [Localization.neg_mk]
  by_cases hF : F = 0
  · subst hF
    rw [neg_zero, q20]
  · have hneg : -F ≠ 0 := neg_ne_zero.mpr hF
    rw [q21 hneg, q21 hF, MvPowerSeries.order_neg]

lemma q26 {k : Type*} [Field k] {A B : q0 k} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).order.toNat = A.order.toNat + B.order.toNat := by
  have h1 : (A.order.toNat : ℕ∞) = A.order := MvPowerSeries.ne_zero_iff_order_finite.mp hA
  have h2 : (B.order.toNat : ℕ∞) = B.order := MvPowerSeries.ne_zero_iff_order_finite.mp hB
  have h3 : ((A * B).order.toNat : ℕ∞) = (A * B).order :=
    MvPowerSeries.ne_zero_iff_order_finite.mp (mul_ne_zero hA hB)
  have hmul : (A * B).order = A.order + B.order := MvPowerSeries.order_mul A B
  rw [← h1, ← h2, ← h3, ← Nat.cast_add, Nat.cast_inj] at hmul
  exact hmul

lemma q27 {k : Type*} [Field k] (x y : q1 k) :
    min (OMA.S_mo_350404.fracVal x) (OMA.S_mo_350404.fracVal y) ≤
      OMA.S_mo_350404.fracVal (x + y) := by
  refine Localization.induction_on₂ x y ?_
  rintro ⟨F₁, G₁⟩ ⟨F₂, G₂⟩
  dsimp only
  rw [Localization.add_mk]
  have hG₁ : G₁.1 ≠ 0 := nonZeroDivisors.ne_zero G₁.2
  have hG₂ : G₂.1 ≠ 0 := nonZeroDivisors.ne_zero G₂.2
  by_cases hsum : G₁.1 * F₂ + G₂.1 * F₁ = 0
  · rw [hsum, q20]
    exact le_top
  · rw [q21 hsum]
    by_cases hF₁ : F₁ = 0
    · by_cases hF₂ : F₂ = 0
      · exfalso; exact hsum (by simp [hF₁, hF₂])
      · rw [hF₁, q20, q21 hF₂, min_eq_right le_top,
          WithTop.coe_le_coe]
        have h1 : G₁.1 * F₂ + G₂.1 * 0 = G₁.1 * F₂ := by simp
        rw [h1, Submonoid.coe_mul, q26 hG₁ hF₂, q26 hG₁ hG₂]
        omega
    · by_cases hF₂ : F₂ = 0
      · rw [hF₂, q20, q21 hF₁, min_eq_left le_top,
          WithTop.coe_le_coe]
        have h1 : G₁.1 * 0 + G₂.1 * F₁ = G₂.1 * F₁ := by simp
        rw [h1, Submonoid.coe_mul, q26 hG₂ hF₁, q26 hG₁ hG₂]
        omega
      · rw [q21 hF₁, q21 hF₂,
          ← WithTop.coe_min, WithTop.coe_le_coe]
        have hmin : min (G₁.1 * F₂).order (G₂.1 * F₁).order ≤ (G₁.1 * F₂ + G₂.1 * F₁).order :=
          MvPowerSeries.min_order_le_add
        have ha : ((G₁.1 * F₂).order.toNat : ℕ∞) = (G₁.1 * F₂).order :=
          MvPowerSeries.ne_zero_iff_order_finite.mp (mul_ne_zero hG₁ hF₂)
        have hb : ((G₂.1 * F₁).order.toNat : ℕ∞) = (G₂.1 * F₁).order :=
          MvPowerSeries.ne_zero_iff_order_finite.mp (mul_ne_zero hG₂ hF₁)
        have hc : ((G₁.1 * F₂ + G₂.1 * F₁).order.toNat : ℕ∞) = (G₁.1 * F₂ + G₂.1 * F₁).order :=
          MvPowerSeries.ne_zero_iff_order_finite.mp hsum
        have hmin_nat :
            min (G₁.1 * F₂).order.toNat (G₂.1 * F₁).order.toNat ≤
              (G₁.1 * F₂ + G₂.1 * F₁).order.toNat := by
          rw [← ha, ← hb, ← hc] at hmin
          rcases le_total (G₁.1 * F₂).order.toNat (G₂.1 * F₁).order.toNat with h | h
          · rw [min_eq_left h]
            rw [min_eq_left (Nat.cast_le.mpr h), Nat.cast_le] at hmin
            exact hmin
          · rw [min_eq_right h]
            rw [min_eq_right (Nat.cast_le.mpr h), Nat.cast_le] at hmin
            exact hmin
        rw [q26 hG₁ hF₂, q26 hG₂ hF₁] at hmin_nat
        rw [Submonoid.coe_mul, q26 hG₁ hG₂]
        omega

lemma q28 {k : Type*} [Field k] {ι : Type*} (s : Finset ι) (f : ι → q1 k) (M : ℤ)
    (h : ∀ i ∈ s, (M : WithTop ℤ) ≤ OMA.S_mo_350404.fracVal (f i)) :
    (M : WithTop ℤ) ≤ OMA.S_mo_350404.fracVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [q24]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans ?_ (q27 (f a) (∑ i ∈ s, f i))
    exact le_min (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

noncomputable def q29 {k : Type*} [Field k] (j : ℕ) : q1 k :=
  algebraMap (q0 k) (q1 k) ((q2 (k := k)) ^ ((j + 1) ^ 2 + (j + 1))) /
    algebraMap (q0 k) (q1 k) ((q3 (k := k)) ^ (j + 1))

noncomputable def q30 {k : Type*} [Field k] (N : ℕ) : q1 k :=
  ∑ j ∈ Finset.range N, q29 (k := k) j

lemma q31 {k : Type*} [Field k] (j : ℕ) :
    OMA.S_mo_350404.fracVal (q29 (k := k) j) = ((((j + 1) ^ 2 : ℕ) : ℤ) : WithTop ℤ) := by
  rw [q29, q23 (q16 _) (q17 (j + 1))]
  rw [q14, q15]
  simp only [ENat.toNat_natCast, WithTop.coe_eq_coe]
  omega

lemma q32 {k : Type*} [Field k] :
    OMA.S_mo_350404.IsValCauchy (q30 (k := k)) := by
  intro M
  refine ⟨M.toNat, fun m n hm hn => ?_⟩
  have hle_diff : ∀ a b : ℕ, M.toNat ≤ a → a ≤ b →
      (M : WithTop ℤ) ≤ OMA.S_mo_350404.fracVal (q30 (k := k) b - q30 (k := k) a) := by
    intro a b ha hab
    have hdiff : q30 (k := k) b - q30 (k := k) a = ∑ j ∈ Finset.Ico a b, q29 (k := k) j := by
      rw [q30, q30, ← Finset.sum_range_add_sum_Ico (q29 (k := k)) hab, add_sub_cancel_left]
    rw [hdiff]
    apply q28
    intro j hj
    rw [q31, WithTop.coe_le_coe]
    have haj : a ≤ j := (Finset.mem_Ico.mp hj).1
    have hsq : M.toNat ≤ (j + 1) ^ 2 := by nlinarith
    omega
  rcases le_total n m with hnm | hmn
  · exact hle_diff n m hn hnm
  · rw [← q25, neg_sub]
    exact hle_diff m n hm hmn

lemma q33 {k : Type*} [Field k] (L : q1 k) :
    ¬ OMA.S_mo_350404.ValTendsto (q30 (k := k)) L := by
  refine Localization.induction_on L ?_
  rintro ⟨F, G⟩ hLim
  have hG : G.1 ≠ 0 := nonZeroDivisors.ne_zero G.2
  have hL_eq : Localization.mk F G = algebraMap (q0 k) (q1 k) F / algebraMap (q0 k) (q1 k) G.1 :=
    (q22 F G.1 hG).symm
  have hex_r : ∃ r : ℕ, ∃ a : ℕ, MvPowerSeries.coeff (q4 a r) G.1 ≠ 0 := by
    obtain ⟨d, hd⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero G.1).mp hG
    exact ⟨d 1, d 0, by simpa [← q7 d] using hd⟩
  classical
  let r : ℕ := Nat.find hex_r
  have hr_spec : ∃ a : ℕ, MvPowerSeries.coeff (q4 a r) G.1 ≠ 0 := Nat.find_spec hex_r
  have hr_min : ∀ j < r, ∀ a : ℕ, MvPowerSeries.coeff (q4 a j) G.1 = 0 := by
    intro j hj a
    by_contra hne
    exact Nat.find_min hex_r hj ⟨a, hne⟩
  obtain ⟨dr, hdr⟩ := hr_spec
  let m : ℕ := dr + 1
  let A : ℕ := dr + (m + r) ^ 2 + (m + r)
  obtain ⟨N₀, hN₀⟩ := hLim ((A : ℤ) + 1)
  let N : ℕ := max N₀ (m + r)
  have hN_ge_N0 : N₀ ≤ N := le_max_left _ _
  have hN_ge_mr : m + r ≤ N := le_max_right _ _
  have hVal : (((A : ℤ) + 1 : ℤ) : WithTop ℤ) ≤
      OMA.S_mo_350404.fracVal (q30 (k := k) N - Localization.mk F G) :=
    hN₀ N hN_ge_N0
  let P : q0 k :=
    G.1 * (∑ j ∈ Finset.range N,
      (q2 (k := k)) ^ ((j + 1) ^ 2 + (j + 1)) * (q3 (k := k)) ^ (N - (j + 1))) -
      (q3 (k := k)) ^ N * F
  have hGY_ne : G.1 * (q3 (k := k)) ^ N ≠ 0 := mul_ne_zero hG (q17 N)
  have halg_G : algebraMap (q0 k) (q1 k) G.1 ≠ 0 := by
    intro h0
    exact hG (IsFractionRing.injective (q0 k) (q1 k) (by simp [h0]))
  have halg_Y : ∀ b : ℕ, algebraMap (q0 k) (q1 k) ((q3 (k := k)) ^ b) ≠ 0 := by
    intro b h0
    exact q17 b (IsFractionRing.injective (q0 k) (q1 k) (by simp [h0]))
  have hdiff_eq :
      q30 (k := k) N - Localization.mk F G =
        algebraMap (q0 k) (q1 k) P / algebraMap (q0 k) (q1 k) (G.1 * (q3 (k := k)) ^ N) := by
    have hGY_alg : algebraMap (q0 k) (q1 k) (G.1 * (q3 (k := k)) ^ N) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero halg_G (halg_Y N)
    rw [eq_div_iff hGY_alg, hL_eq, sub_mul, q30, Finset.sum_mul]
    have h1 :
        (∑ j ∈ Finset.range N, q29 (k := k) j) *
            algebraMap (q0 k) (q1 k) (G.1 * (q3 (k := k)) ^ N) =
          algebraMap (q0 k) (q1 k) (G.1 * ∑ j ∈ Finset.range N,
            (q2 (k := k)) ^ ((j + 1) ^ 2 + (j + 1)) * (q3 (k := k)) ^ (N - (j + 1))) := by
      rw [Finset.sum_mul, map_mul, map_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
      have hYsplit : (q3 (k := k)) ^ N = (q3 (k := k)) ^ (j + 1) * (q3 (k := k)) ^ (N - (j + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hjN]
      rw [q29, hYsplit, map_mul, map_mul]
      have hy : algebraMap (q0 k) (q1 k) ((q3 (k := k)) ^ (j + 1)) ≠ 0 := halg_Y (j + 1)
      field_simp [hy]
    have h2 :
        (algebraMap (q0 k) (q1 k) F / algebraMap (q0 k) (q1 k) G.1) *
            algebraMap (q0 k) (q1 k) (G.1 * (q3 (k := k)) ^ N) =
          algebraMap (q0 k) (q1 k) ((q3 (k := k)) ^ N * F) := by
      rw [map_mul, map_mul]
      field_simp [halg_G]
    rw [← Finset.sum_mul, h1, h2, ← map_sub]
  have hcoeff_P : MvPowerSeries.coeff (q4 A (N - m)) P = MvPowerSeries.coeff (q4 dr r) G.1 := by
    rw [show P = (∑ j ∈ Finset.range N,
          G.1 * ((q2 (k := k)) ^ ((j + 1) ^ 2 + (j + 1)) * (q3 (k := k)) ^ (N - (j + 1)))) -
          (q3 (k := k)) ^ N * F by simp [P, Finset.mul_sum]]
    rw [map_sub, map_sum]
    have hYF : MvPowerSeries.coeff (q4 A (N - m)) ((q3 (k := k)) ^ N * F) = 0 := by
      apply q19
      omega
    rw [hYF, sub_zero]
    have hmem : m + r - 1 ∈ Finset.range N := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (m + r - 1)]
    · rw [q18]
      have hidx : m + r - 1 + 1 = m + r := by omega
      rw [hidx, if_pos (by omega)]
      congr 1
      have hA_sub : A - ((m + r) ^ 2 + (m + r)) = dr := by omega
      have hN_sub : (N - m) - (N - (m + r)) = r := by omega
      rw [hA_sub, hN_sub]
    · intro j hj hne
      rw [q18]
      split_ifs with hcond
      · have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
        rcases lt_or_gt_of_ne (show j + 1 ≠ m + r by omega) with hlt | hgt
        · apply hr_min ((N - m) - (N - (j + 1)))
          omega
        · exfalso
          have hge : m + r + 1 ≤ j + 1 := hgt
          have hsq : (m + r + 1) ^ 2 + (m + r + 1) ≤ (j + 1) ^ 2 + (j + 1) := by nlinarith
          have hbig : A < (m + r + 1) ^ 2 + (m + r + 1) := by
            dsimp only [A, m]
            nlinarith
          omega
      · rfl
    · intro hnot
      exact absurd hmem hnot
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hcoeff_P
    exact hdr hcoeff_P.symm
  have hP_ord_le : P.order.toNat ≤ A + (N - m) := by
    have hle : P.order ≤ Finsupp.degree (q4 A (N - m)) := by
      apply MvPowerSeries.order_le
      rw [hcoeff_P]
      exact hdr
    have hfin : (P.order.toNat : ℕ∞) = P.order := MvPowerSeries.ne_zero_iff_order_finite.mp hP_ne
    rw [← hfin, q8, Nat.cast_le] at hle
    exact hle
  rw [hdiff_eq, q23 hP_ne hGY_ne, WithTop.coe_le_coe] at hVal
  rw [q26 hG (q17 N), q15, ENat.toNat_natCast] at hVal
  omega

lemma q34 (k : Type) [Field k] :
    ¬ (∀ s : ℕ → FractionRing (MvPowerSeries (Fin 2) k),
        OMA.S_mo_350404.IsValCauchy s → ∃ L, OMA.S_mo_350404.ValTendsto s L) := by
  intro h
  obtain ⟨L, hL⟩ := h (q30 (k := k)) (q32 (k := k))
  exact q33 L hL

end MO350404Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350404.main) := by
  intro h
  exact MO350404Proof.q34 ℚ (h ℚ)
