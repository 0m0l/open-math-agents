import OMAStatements.S_arxiv_2003_05205

open Polynomial PowerSeries
open scoped RatFunc

namespace TAdicProof

section BasicHelpers

variable {k : Type*} [Field k]

noncomputable def tDeg (F : Polynomial (Polynomial k)) : ℕ :=
  F.support.sup fun i => (F.coeff i).natDegree

lemma tDeg_le_iff {F : Polynomial (Polynomial k)} {n : ℕ} :
    tDeg F ≤ n ↔ ∀ i, (F.coeff i).natDegree ≤ n := by
  unfold tDeg
  rw [Finset.sup_le_iff]
  constructor
  · intro h i
    by_cases hi : i ∈ F.support
    · exact h i hi
    · rw [Polynomial.notMem_support_iff.mp hi, natDegree_zero]
      exact Nat.zero_le _
  · intro h i _
    exact h i

lemma coeff_natDegree_le_tDeg (F : Polynomial (Polynomial k)) (i : ℕ) :
    (F.coeff i).natDegree ≤ tDeg F :=
  tDeg_le_iff.mp le_rfl i

@[simp]
lemma tDeg_zero : tDeg (0 : Polynomial (Polynomial k)) = 0 := by
  simp [tDeg]

lemma tDeg_C (p : Polynomial k) : tDeg (Polynomial.C p) ≤ p.natDegree := by
  rw [tDeg_le_iff]
  intro i
  rw [Polynomial.coeff_C]
  split_ifs
  · exact le_rfl
  · simp

lemma tDeg_X : tDeg (Polynomial.X : Polynomial (Polynomial k)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [tDeg_le_iff]
  intro i
  rw [Polynomial.coeff_X]
  split_ifs <;> simp

lemma tDeg_add_le (F G : Polynomial (Polynomial k)) :
    tDeg (F + G) ≤ max (tDeg F) (tDeg G) := by
  rw [tDeg_le_iff]
  intro i
  rw [Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans
    (max_le_max (coeff_natDegree_le_tDeg F i) (coeff_natDegree_le_tDeg G i))

lemma tDeg_sub_le (F G : Polynomial (Polynomial k)) :
    tDeg (F - G) ≤ max (tDeg F) (tDeg G) := by
  rw [tDeg_le_iff]
  intro i
  rw [Polynomial.coeff_sub]
  exact (natDegree_sub_le _ _).trans
    (max_le_max (coeff_natDegree_le_tDeg F i) (coeff_natDegree_le_tDeg G i))

lemma tDeg_mul_le (F G : Polynomial (Polynomial k)) :
    tDeg (F * G) ≤ tDeg F + tDeg G := by
  rw [tDeg_le_iff]
  intro i
  rw [Polynomial.coeff_mul]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro p _
  exact natDegree_mul_le.trans
    (Nat.add_le_add (coeff_natDegree_le_tDeg F p.1) (coeff_natDegree_le_tDeg G p.2))

lemma tDeg_pow_le (F : Polynomial (Polynomial k)) : ∀ m : ℕ, tDeg (F ^ m) ≤ m * tDeg F
  | 0 => by
    simp only [pow_zero, zero_mul]
    exact (tDeg_C 1).trans (by simp)
  | m + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (tDeg_mul_le _ _).trans (Nat.add_le_add (tDeg_pow_le F m) le_rfl)

lemma tDeg_mul {F G : Polynomial (Polynomial k)} (hF : F ≠ 0) (hG : G ≠ 0) :
    tDeg (F * G) = tDeg F + tDeg G := by
  apply le_antisymm (tDeg_mul_le F G)
  have hFsupp : F.support.Nonempty := Polynomial.support_nonempty.mpr hF
  have hGsupp : G.support.Nonempty := Polynomial.support_nonempty.mpr hG
  obtain ⟨i1, hi1, hi1eq⟩ :=
    Finset.exists_mem_eq_sup F.support hFsupp (fun i => (F.coeff i).natDegree)
  obtain ⟨j1, hj1, hj1eq⟩ :=
    Finset.exists_mem_eq_sup G.support hGsupp (fun j => (G.coeff j).natDegree)
  let SF := F.support.filter (fun i => (F.coeff i).natDegree = tDeg F)
  let SG := G.support.filter (fun j => (G.coeff j).natDegree = tDeg G)
  have hSF : SF.Nonempty := ⟨i1, Finset.mem_filter.mpr ⟨hi1, hi1eq.symm⟩⟩
  have hSG : SG.Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨hj1, hj1eq.symm⟩⟩
  let i0 := SF.max' hSF
  let j0 := SG.max' hSG
  have hi0_mem : i0 ∈ SF := Finset.max'_mem SF hSF
  have hj0_mem : j0 ∈ SG := Finset.max'_mem SG hSG
  have hi0_supp : i0 ∈ F.support := (Finset.mem_filter.mp hi0_mem).1
  have hi0_deg : (F.coeff i0).natDegree = tDeg F := (Finset.mem_filter.mp hi0_mem).2
  have hj0_supp : j0 ∈ G.support := (Finset.mem_filter.mp hj0_mem).1
  have hj0_deg : (G.coeff j0).natDegree = tDeg G := (Finset.mem_filter.mp hj0_mem).2
  have hi0_gt : ∀ i, i0 < i → (F.coeff i).natDegree < tDeg F ∨ F.coeff i = 0 := by
    intro i hi
    by_cases hci : F.coeff i = 0
    · exact Or.inr hci
    · left
      refine lt_of_le_of_ne (coeff_natDegree_le_tDeg F i) ?_
      intro heq
      have hmem : i ∈ SF := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hci, heq⟩
      have := Finset.le_max' SF i hmem
      omega
  have hj0_gt : ∀ j, j0 < j → (G.coeff j).natDegree < tDeg G ∨ G.coeff j = 0 := by
    intro j hj
    by_cases hcj : G.coeff j = 0
    · exact Or.inr hcj
    · left
      refine lt_of_le_of_ne (coeff_natDegree_le_tDeg G j) ?_
      intro heq
      have hmem : j ∈ SG := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hcj, heq⟩
      have := Finset.le_max' SG j hmem
      omega
  have hmain_deg : (F.coeff i0 * G.coeff j0).natDegree = tDeg F + tDeg G := by
    rw [natDegree_mul (Polynomial.mem_support_iff.mp hi0_supp)
      (Polynomial.mem_support_iff.mp hj0_supp), hi0_deg, hj0_deg]
  have hsplit : (F * G).coeff (i0 + j0) =
      F.coeff i0 * G.coeff j0 +
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0),
        F.coeff p.1 * G.coeff p.2 := by
    rw [Polynomial.coeff_mul]
    have hmem : (i0, j0) ∈ Finset.HasAntidiagonal.antidiagonal (i0 + j0) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmem]
  have hrest_zero_or_lt :
      (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0),
        F.coeff p.1 * G.coeff p.2) = 0 ∨
      (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0),
        F.coeff p.1 * G.coeff p.2).natDegree < tDeg F + tDeg G := by
    by_cases hzero :
        (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0),
          F.coeff p.1 * G.coeff p.2) = 0
    · exact Or.inl hzero
    · right
      refine (natDegree_sum_le _ _).trans_lt ?_
      have hterm_lt : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0),
          F.coeff p.1 * G.coeff p.2 = 0 ∨
          (F.coeff p.1 * G.coeff p.2).natDegree < tDeg F + tDeg G := by
        intro p hp
        have hne_p : p ≠ (i0, j0) := (Finset.mem_erase.mp hp).1
        have hsum_p : p.1 + p.2 = i0 + j0 :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
        have hor : i0 < p.1 ∨ j0 < p.2 := by
          rcases lt_trichotomy i0 p.1 with h1 | h1 | h1
          · exact Or.inl h1
          · exfalso
            have : p.2 = j0 := by omega
            exact hne_p (Prod.ext h1.symm this)
          · right; omega
        rcases hor with h1 | h2
        · rcases hi0_gt p.1 h1 with hlt | h0
          · right
            exact natDegree_mul_le.trans_lt
              (Nat.add_lt_add_of_lt_of_le hlt (coeff_natDegree_le_tDeg G p.2))
          · left; simp [h0]
        · rcases hj0_gt p.2 h2 with hlt | h0
          · right
            exact natDegree_mul_le.trans_lt
              (Nat.add_lt_add_of_le_of_lt (coeff_natDegree_le_tDeg F p.1) hlt)
          · left; simp [h0]
      have hpos_deg : 0 < tDeg F + tDeg G := by
        by_contra h0
        have h0' : tDeg F + tDeg G = 0 := Nat.eq_zero_of_not_pos h0
        have hall0 : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0),
            F.coeff p.1 * G.coeff p.2 = 0 := by
          intro p hp
          rcases hterm_lt p hp with hz | hlt
          · exact hz
          · omega
        exact hzero (Finset.sum_eq_zero hall0)
      rw [Finset.fold_max_lt]
      refine ⟨hpos_deg, fun p hp => ?_⟩
      dsimp only [Function.comp_apply]
      rcases hterm_lt p hp with hz | hlt
      · rw [hz, natDegree_zero]; exact hpos_deg
      · exact hlt
  have hcoeff_deg : ((F * G).coeff (i0 + j0)).natDegree = tDeg F + tDeg G := by
    rw [hsplit]
    rcases hrest_zero_or_lt with hz | hlt
    · rw [hz, add_zero, hmain_deg]
    · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hmain_deg]; exact hlt), hmain_deg]
  rw [← hcoeff_deg]
  exact coeff_natDegree_le_tDeg (F * G) (i0 + j0)

lemma resultant_natDegree_le (F G : Polynomial (Polynomial k)) (m n : ℕ) :
    (F.resultant G m n).natDegree ≤ n * tDeg F + m * tDeg G := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply']
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  dsimp only [Function.comp_apply]
  have hsmul : ∀ (s : ℤˣ) (p : Polynomial k),
      (((s : ℤ) : Polynomial k) * p).natDegree ≤ p.natDegree := by
    intro s p
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  refine (hsmul _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  rw [Fin.sum_univ_add]
  have h1 : (∑ j : Fin m,
      (Polynomial.sylvester F G m n (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree) ≤
      m * tDeg G := by
    calc _ ≤ ∑ _j : Fin m, tDeg G := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
          split_ifs
          · exact coeff_natDegree_le_tDeg G _
          · simp
      _ = m * tDeg G := by simp
  have h2 : (∑ j : Fin n,
      (Polynomial.sylvester F G m n (σ (Fin.natAdd m j)) (Fin.natAdd m j)).natDegree) ≤
      n * tDeg F := by
    calc _ ≤ ∑ _j : Fin n, tDeg F := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
          split_ifs
          · exact coeff_natDegree_le_tDeg F _
          · simp
      _ = n * tDeg F := by simp
  omega

end BasicHelpers

section ValuationAndResultant

variable {k : Type*} [Field k]

lemma algebraMap_poly_laurent_injective :
    Function.Injective (algebraMap (Polynomial k) (LaurentSeries k)) := by
  rw [IsScalarTower.algebraMap_eq (Polynomial k) (RatFunc k) (LaurentSeries k)]
  exact (algebraMap (RatFunc k) (LaurentSeries k)).injective.comp
    (IsFractionRing.injective (Polynomial k) (RatFunc k))

noncomputable def mVal (x : LaurentSeries k) : ℤ :=
  min 0 x.order

lemma mVal_nonpos (x : LaurentSeries k) : mVal x ≤ 0 := min_le_left _ _

lemma mVal_le_order (x : LaurentSeries k) : mVal x ≤ x.order := min_le_right _ _

lemma orderTop_eq_coe_order {x : LaurentSeries k} (hx : x ≠ 0) :
    x.orderTop = (x.order : WithTop ℤ) := by
  rw [HahnSeries.orderTop_of_ne_zero hx]
  simp [HahnSeries.order, hx]

lemma coeff_order_ne_zero' {x : LaurentSeries k} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 := by
  have h := HahnSeries.leadingCoeff_ne_zero.mpr hx
  unfold HahnSeries.leadingCoeff at h
  rw [orderTop_eq_coe_order hx] at h
  exact h

lemma le_orderTop_iff {x : LaurentSeries k} {m : ℤ} :
    (m : WithTop ℤ) ≤ x.orderTop ↔ ∀ n < m, x.coeff n = 0 := by
  constructor
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hn).trans_le h)
  · intro h
    by_cases hx : x = 0
    · simp [hx]
    · rw [orderTop_eq_coe_order hx, WithTop.coe_le_coe]
      by_contra hlt
      push Not at hlt
      exact coeff_order_ne_zero' hx (h x.order hlt)

lemma orderTop_ofPowerSeries_nonneg (f : PowerSeries k) :
    ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ k f).orderTop := by
  rw [le_orderTop_iff]
  intro n hn
  have hnot : n ∉ Set.range ((↑) : ℕ → ℤ) := by
    rintro ⟨m, rfl⟩
    omega
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  exact hnot

lemma ofPowerSeries_mk_eq {z : LaurentSeries k} (hz : ((0 : ℤ) : WithTop ℤ) ≤ z.orderTop) :
    HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk fun n : ℕ => z.coeff n) = z := by
  ext n
  cases n with
  | ofNat m =>
    change (HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk fun n : ℕ => z.coeff n)).coeff (m : ℤ) =
      z.coeff (m : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  | negSucc m =>
    have hlt : (Int.negSucc m : ℤ) < 0 := Int.negSucc_lt_zero m
    rw [le_orderTop_iff.mp hz _ hlt]
    have hnot : (Int.negSucc m : ℤ) ∉ Set.range ((↑) : ℕ → ℤ) := by
      rintro ⟨a, ha⟩
      omega
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    exact hnot

lemma algebraMap_poly_laurent_eq (p : Polynomial k) :
    algebraMap (Polynomial k) (LaurentSeries k) p =
      HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (LaurentSeries k)]
  exact (RatFunc.coe_coe p).symm

lemma orderTop_algebraMap_poly_nonneg (p : Polynomial k) :
    ((0 : ℤ) : WithTop ℤ) ≤ (algebraMap (Polynomial k) (LaurentSeries k) p).orderTop := by
  rw [algebraMap_poly_laurent_eq]
  exact orderTop_ofPowerSeries_nonneg _

lemma orderTop_algebraMap_poly_le_natDegree {p : Polynomial k} (hp : p ≠ 0) :
    (algebraMap (Polynomial k) (LaurentSeries k) p).orderTop ≤
      ((p.natDegree : ℤ) : WithTop ℤ) := by
  refine HahnSeries.orderTop_le_of_coeff_ne_zero ?_
  rw [algebraMap_poly_laurent_eq, HahnSeries.ofPowerSeries_apply_coeff, Polynomial.coeff_coe]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp

lemma orderTop_single_mul_nonneg (x : LaurentSeries k) :
    ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (-mVal x) (1 : k) * x).orderTop := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, orderTop_eq_coe_order hx]
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    have := mVal_le_order x
    omega

noncomputable def scaleLin (x : LaurentSeries k) : Polynomial (PowerSeries k) :=
  let km : ℕ := (-mVal x).toNat
  let y : PowerSeries k :=
    PowerSeries.mk fun n : ℕ => (HahnSeries.single (-mVal x) (1 : k) * x).coeff n
  Polynomial.C (PowerSeries.X ^ km) * Polynomial.X - Polynomial.C y

lemma scaleLin_map_eq (x : LaurentSeries k) :
    (scaleLin x).map (HahnSeries.ofPowerSeries ℤ k) =
      Polynomial.C (HahnSeries.single (-mVal x) (1 : k)) * (Polynomial.X - Polynomial.C x) := by
  unfold scaleLin
  dsimp only
  have hkm : (((-mVal x).toNat : ℕ) : ℤ) = -mVal x := by
    have := mVal_nonpos x
    omega
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C,
    HahnSeries.ofPowerSeries_X_pow, hkm, ofPowerSeries_mk_eq (orderTop_single_mul_nonneg x),
    mul_sub, ← Polynomial.C_mul]

lemma scaleLin_red_ne_zero (x : LaurentSeries k) :
    (scaleLin x).map (PowerSeries.constantCoeff (R := k)) ≠ 0 := by
  unfold scaleLin
  dsimp only
  by_cases h0 : mVal x = 0
  · have hkm : (-mVal x).toNat = 0 := by simp [h0]
    rw [hkm, pow_zero, map_one, one_mul]
    intro heq
    have h1 := congr_arg (fun p => p.coeff 1) heq
    simp [Polynomial.coeff_X] at h1
  · have hxne : x ≠ 0 := by
      intro hx
      apply h0
      simp [mVal, hx]
    have hneg : x.order < 0 := by
      unfold mVal at h0
      rcases le_or_gt 0 x.order with hge | hlt
      · exfalso; exact h0 (min_eq_left hge)
      · exact hlt
    have hm : mVal x = x.order := min_eq_right (le_of_lt hneg)
    intro heq
    have hc0 := congr_arg (fun p => p.coeff 0) heq
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, mul_zero, Polynomial.coeff_C_zero, Polynomial.coeff_zero,
      zero_sub, map_neg, neg_eq_zero, PowerSeries.constantCoeff_mk, Nat.cast_zero] at hc0
    have hmul0 : (HahnSeries.single (-mVal x) (1 : k) * x).coeff (0 : ℤ) = x.coeff x.order := by
      rw [HahnSeries.coeff_single_mul, zero_sub, neg_neg, hm, one_mul]
    rw [hmul0] at hc0
    exact coeff_order_ne_zero' hxne hc0

lemma lc_orderTop_bound (F : Polynomial (Polynomial k)) (_hF : F ≠ 0)
    (hsplit : (F.map (algebraMap (Polynomial k) (LaurentSeries k))).Splits) :
    ((0 : ℤ) : WithTop ℤ) ≤
      (algebraMap (Polynomial k) (LaurentSeries k) F.leadingCoeff).orderTop +
        (((F.map (algebraMap (Polynomial k) (LaurentSeries k))).roots.map mVal).sum : WithTop ℤ) := by
  let φ := algebraMap (Polynomial k) (LaurentSeries k)
  let FL := F.map φ
  have hφinj : Function.Injective φ := algebraMap_poly_laurent_injective
  have hFL_lc : FL.leadingCoeff = φ F.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective hφinj F
  have hFL_prod : FL =
      Polynomial.C FL.leadingCoeff * (FL.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    hsplit.eq_prod_roots
  let Q : Polynomial (PowerSeries k) := (FL.roots.map scaleLin).prod
  have hQ_red_ne : Q.map (PowerSeries.constantCoeff (R := k)) ≠ 0 := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    intro h0
    rw [Multiset.prod_eq_zero_iff] at h0
    rcases Multiset.mem_map.mp h0 with ⟨r, _, hr0⟩
    exact scaleLin_red_ne_zero r hr0
  obtain ⟨j, hj⟩ : ∃ j, (Q.map (PowerSeries.constantCoeff (R := k))).coeff j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQ_red_ne
    ext j
    exact hall j
  rw [Polynomial.coeff_map] at hj
  have hQj_ord : (HahnSeries.ofPowerSeries ℤ k (Q.coeff j)).orderTop = ((0 : ℤ) : WithTop ℤ) := by
    apply le_antisymm
    · refine HahnSeries.orderTop_le_of_coeff_ne_zero ?_
      change (HahnSeries.ofPowerSeries ℤ k (Q.coeff j)).coeff (0 : ℕ) ≠ 0
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
      exact hj
    · exact orderTop_ofPowerSeries_nonneg _
  have hQ_map : Q.map (HahnSeries.ofPowerSeries ℤ k) =
      Polynomial.C (HahnSeries.single (-(FL.roots.map mVal).sum) (1 : k)) *
        (FL.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    dsimp only [Q]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    clear hQ_red_ne hj hQj_ord
    induction FL.roots using Multiset.induction_on with
    | empty =>
      simp [HahnSeries.single_zero_one]
    | cons r s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Function.comp_apply] at ih ⊢
      rw [scaleLin_map_eq, ih]
      have hsingle : HahnSeries.single (-mVal r) (1 : k) *
          HahnSeries.single (-(s.map mVal).sum) (1 : k) =
          HahnSeries.single (-(mVal r + (s.map mVal).sum)) (1 : k) := by
        rw [HahnSeries.single_mul_single, one_mul]
        congr 1; ring
      calc Polynomial.C (HahnSeries.single (-mVal r) (1 : k)) * (Polynomial.X - Polynomial.C r) *
            (Polynomial.C (HahnSeries.single (-(s.map mVal).sum) (1 : k)) *
              (s.map fun a => Polynomial.X - Polynomial.C a).prod)
          = (Polynomial.C (HahnSeries.single (-mVal r) (1 : k)) *
              Polynomial.C (HahnSeries.single (-(s.map mVal).sum) (1 : k))) *
            ((Polynomial.X - Polynomial.C r) *
              (s.map fun a => Polynomial.X - Polynomial.C a).prod) := by ring
        _ = Polynomial.C (HahnSeries.single (-(mVal r + (s.map mVal).sum)) (1 : k)) *
            ((Polynomial.X - Polynomial.C r) *
              (s.map fun a => Polynomial.X - Polynomial.C a).prod) := by
          rw [← Polynomial.C_mul, hsingle]
  have hFL_eq : FL =
      Polynomial.C (FL.leadingCoeff * HahnSeries.single ((FL.roots.map mVal).sum) (1 : k)) *
        Q.map (HahnSeries.ofPowerSeries ℤ k) := by
    rw [hQ_map, ← mul_assoc, ← Polynomial.C_mul, mul_assoc, HahnSeries.single_mul_single,
      add_neg_cancel, one_mul, HahnSeries.single_zero_one, mul_one]
    exact hFL_prod
  have hcoeff := congr_arg (fun p => p.coeff j) hFL_eq
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map] at hcoeff
  have hnonneg : ((0 : ℤ) : WithTop ℤ) ≤ (FL.coeff j).orderTop := by
    rw [Polynomial.coeff_map]
    exact orderTop_algebraMap_poly_nonneg (F.coeff j)
  rw [hcoeff, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul,
    HahnSeries.orderTop_single one_ne_zero, hQj_ord, WithTop.coe_zero, add_zero, hFL_lc] at hnonneg
  exact hnonneg

lemma resultant_bound
    (F G : Polynomial (Polynomial k)) (b s : ℕ)
    (hF : F ≠ 0)
    (hGdeg : G.natDegree ≤ b)
    (hsplit : (F.map (algebraMap (Polynomial k) (LaurentSeries k))).Splits)
    (hval : ∀ x ∈ (F.map (algebraMap (Polynomial k) (LaurentSeries k))).roots,
      (((s : ℤ) + (b : ℤ) * mVal x : ℤ) : WithTop ℤ) ≤
        ((G.map (algebraMap (Polynomial k) (LaurentSeries k))).eval x).orderTop)
    (hne : F.resultant G F.natDegree b ≠ 0) :
    s * F.natDegree ≤ b * tDeg F + F.natDegree * tDeg G := by
  let φ := algebraMap (Polynomial k) (LaurentSeries k)
  let FL := F.map φ
  let Gp := G.map φ
  have hφinj : Function.Injective φ := algebraMap_poly_laurent_injective
  have hFL_deg : FL.natDegree = F.natDegree := Polynomial.natDegree_map_eq_of_injective hφinj F
  have hGp_deg : Gp.natDegree ≤ b := Polynomial.natDegree_map_le.trans hGdeg
  have hFL_lc : FL.leadingCoeff = φ F.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective hφinj F
  have hcard : FL.roots.card = F.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, hFL_deg]
  have hres_eq : φ (F.resultant G F.natDegree b) =
      FL.leadingCoeff ^ b * (FL.roots.map fun x => Gp.eval x).prod := by
    rw [← Polynomial.resultant_map_map, ← hFL_deg]
    exact Polynomial.resultant_eq_prod_eval FL Gp b hGp_deg hsplit
  have hupper : (φ (F.resultant G F.natDegree b)).orderTop ≤
      (((b * tDeg F + F.natDegree * tDeg G : ℕ) : ℤ) : WithTop ℤ) := by
    refine (orderTop_algebraMap_poly_le_natDegree hne).trans ?_
    exact_mod_cast resultant_natDegree_le F G F.natDegree b
  have hprod_ord : ∀ ms : Multiset (LaurentSeries k),
      ms.prod.orderTop = (ms.map HahnSeries.orderTop).sum := by
    intro ms
    induction ms using Multiset.induction_on with
    | empty => simp [HahnSeries.orderTop_one]
    | cons a t ih =>
      simp [HahnSeries.orderTop_mul, ih]
  have hpow_ord : ∀ (z : LaurentSeries k) (n : ℕ),
      (z ^ n).orderTop = n • z.orderTop := by
    intro z n
    induction n with
    | zero => simp [HahnSeries.orderTop_one]
    | succ n ih =>
      rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]
  have hsum_le : (((s : ℤ) * FL.roots.card + (b : ℤ) * (FL.roots.map mVal).sum : ℤ) : WithTop ℤ) ≤
      ((FL.roots.map fun x => Gp.eval x).map HahnSeries.orderTop).sum := by
    rw [Multiset.map_map]
    have h1 : ∀ (ms : Multiset (LaurentSeries k)),
        (∀ x ∈ ms, (((s : ℤ) + (b : ℤ) * mVal x : ℤ) : WithTop ℤ) ≤ (Gp.eval x).orderTop) →
        (((s : ℤ) * ms.card + (b : ℤ) * (ms.map mVal).sum : ℤ) : WithTop ℤ) ≤
          (ms.map (HahnSeries.orderTop ∘ fun x => Gp.eval x)).sum := by
      intro ms
      induction ms using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        intro hall
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Function.comp_apply]
        have ha := hall a (Multiset.mem_cons_self a t)
        have ht := ih (fun x hx => hall x (Multiset.mem_cons_of_mem hx))
        have hlin : (((s : ℤ) * (t.card + 1 : ℕ) + (b : ℤ) * (mVal a + (t.map mVal).sum) : ℤ) : WithTop ℤ) =
            (((s : ℤ) + (b : ℤ) * mVal a : ℤ) : WithTop ℤ) +
            (((s : ℤ) * t.card + (b : ℤ) * (t.map mVal).sum : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add]
          congr 1; push_cast; ring
        rw [hlin]
        exact add_le_add ha ht
    exact h1 FL.roots hval
  have hlc_bound := lc_orderTop_bound F hF hsplit
  have hlower : (((s * F.natDegree : ℕ) : ℤ) : WithTop ℤ) ≤
      (φ (F.resultant G F.natDegree b)).orderTop := by
    rw [hres_eq, HahnSeries.orderTop_mul, hpow_ord, hprod_ord, hFL_lc]
    have h2 : ((0 : ℤ) : WithTop ℤ) ≤
        b • (φ F.leadingCoeff).orderTop + (((b : ℤ) * (FL.roots.map mVal).sum : ℤ) : WithTop ℤ) := by
      have hmul_nonneg : b • ((0 : ℤ) : WithTop ℤ) ≤
          b • ((φ F.leadingCoeff).orderTop + ((FL.roots.map mVal).sum : WithTop ℤ)) :=
        nsmul_le_nsmul_right hlc_bound b
      rw [WithTop.coe_zero, nsmul_zero] at hmul_nonneg
      have hdist : b • ((φ F.leadingCoeff).orderTop + ((FL.roots.map mVal).sum : WithTop ℤ)) =
          b • (φ F.leadingCoeff).orderTop +
            (((b : ℤ) * (FL.roots.map mVal).sum : ℤ) : WithTop ℤ) := by
        rw [nsmul_add]
        congr 1
      rw [hdist] at hmul_nonneg
      exact hmul_nonneg
    calc (((s * F.natDegree : ℕ) : ℤ) : WithTop ℤ)
        = (((s * F.natDegree : ℕ) : ℤ) : WithTop ℤ) + ((0 : ℤ) : WithTop ℤ) := by
          rw [WithTop.coe_zero, add_zero]
      _ ≤ (((s * F.natDegree : ℕ) : ℤ) : WithTop ℤ) +
          (b • (φ F.leadingCoeff).orderTop +
            (((b : ℤ) * (FL.roots.map mVal).sum : ℤ) : WithTop ℤ)) := by
        gcongr
      _ = b • (φ F.leadingCoeff).orderTop +
          (((s : ℤ) * FL.roots.card + (b : ℤ) * (FL.roots.map mVal).sum : ℤ) : WithTop ℤ) := by
        rw [hcard, ← add_assoc, add_comm (((s * F.natDegree : ℕ) : ℤ) : WithTop ℤ), add_assoc,
          ← WithTop.coe_add]
        congr 2
      _ ≤ b • (φ F.leadingCoeff).orderTop +
          ((FL.roots.map fun x => Gp.eval x).map HahnSeries.orderTop).sum := by
        gcongr
  have hle := hlower.trans hupper
  exact_mod_cast hle

end ValuationAndResultant

section GeneralLowerBound

variable {k : Type*} [Field k] [Finite k]

lemma pow_card_eq (a : k) : a ^ Nat.card k = a := by
  have := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card a

lemma two_le_card : 2 ≤ Nat.card k := by
  have := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

lemma orderTop_D_ge (x : LaurentSeries k) :
    (((1 : ℤ) + (Nat.card k + 1 : ℤ) * mVal x : ℤ) : WithTop ℤ) ≤
      (x ^ Nat.card k - x).orderTop := by
  set q := Nat.card k
  have hq2 : 2 ≤ q := two_le_card
  by_cases hx : x = 0
  · simp [hx, show q ≠ 0 by omega]
  · rcases le_or_gt 0 x.order with hge | hlt
    · have hm : mVal x = 0 := min_eq_left hge
      rw [hm, mul_zero, add_zero, le_orderTop_iff]
      intro n hn
      have hx0 : ((0 : ℤ) : WithTop ℤ) ≤ x.orderTop := by
        rw [orderTop_eq_coe_order hx]
        exact_mod_cast hge
      have hpow0 : ∀ m : ℕ, ((0 : ℤ) : WithTop ℤ) ≤ (x ^ m).orderTop := by
        intro m
        induction m with
        | zero => simp [HahnSeries.orderTop_one]
        | succ m ih =>
          rw [pow_succ, HahnSeries.orderTop_mul]
          exact add_nonneg ih hx0
      rcases lt_or_eq_of_le (Int.le_of_lt_add_one (by omega : n < 0 + 1)) with hneg | rfl
      · rw [HahnSeries.coeff_sub, le_orderTop_iff.mp (hpow0 q) n hneg,
          le_orderTop_iff.mp hx0 n hneg, sub_self]
      · rw [HahnSeries.coeff_sub]
        have hcoeff_pow : ∀ m : ℕ, (x ^ m).coeff (0 : ℤ) = (x.coeff 0) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, pow_succ, ← ih]
            have hprod : x ^ m * x =
                HahnSeries.ofPowerSeries ℤ k
                  ((PowerSeries.mk fun n : ℕ => (x ^ m).coeff n) *
                   (PowerSeries.mk fun n : ℕ => x.coeff n)) := by
              rw [map_mul, ofPowerSeries_mk_eq (hpow0 m), ofPowerSeries_mk_eq hx0]
            rw [hprod]
            change (HahnSeries.ofPowerSeries ℤ k _).coeff (0 : ℕ) = _
            rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
              map_mul, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk]
            rfl
        rw [hcoeff_pow q, pow_card_eq, sub_self]
    · have hm : mVal x = x.order := min_eq_right (le_of_lt hlt)
      have hpow_ord : (x ^ q).orderTop = (((q : ℤ) * x.order : ℤ) : WithTop ℤ) := by
        have h1 : ∀ m : ℕ, (x ^ m).orderTop = (((m : ℤ) * x.order : ℤ) : WithTop ℤ) := by
          intro m
          induction m with
          | zero => simp [HahnSeries.orderTop_one]
          | succ m ih =>
            rw [pow_succ, HahnSeries.orderTop_mul, ih, orderTop_eq_coe_order hx, ← WithTop.coe_add]
            congr 1; push_cast; ring
        exact h1 q
      have hlt_ord : (x ^ q).orderTop < (-x).orderTop := by
        rw [hpow_ord, HahnSeries.orderTop_neg, orderTop_eq_coe_order hx, WithTop.coe_lt_coe]
        nlinarith
      rw [sub_eq_add_neg, HahnSeries.orderTop_add_eq_left hlt_ord, hpow_ord, hm, WithTop.coe_le_coe]
      nlinarith

lemma eq_C_of_pow_card_eq {x : LaurentSeries k} (hx : x ^ Nat.card k = x) :
    ∃ c : k, x = HahnSeries.C c := by
  classical
  have := Fintype.ofFinite k
  set q := Nat.card k
  have hq2 : 2 ≤ q := two_le_card
  let P : Polynomial (LaurentSeries k) := Polynomial.X ^ q - Polynomial.X
  have hP_deg : P.natDegree = q := by
    unfold P
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow q
    · simp; omega
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hP_deg
    omega
  let S : Finset (LaurentSeries k) := Finset.univ.image (HahnSeries.C : k → LaurentSeries k)
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
    dsimp only [q]
    rw [pow_card_eq, sub_self]
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective _ HahnSeries.C_injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  have hR_card : P.roots.toFinset.card ≤ q := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = q := hP_deg
  have hSeq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hx_mem : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp [P, hx]
  rw [← hSeq] at hx_mem
  rcases Finset.mem_image.mp hx_mem with ⟨c, _, rfl⟩
  exact ⟨c, rfl⟩

lemma deg_le_mul_tDeg_of_no_const_root
    (F : Polynomial (Polynomial k)) (hF : F ≠ 0)
    (hsplit : (F.map (algebraMap (Polynomial k) (LaurentSeries k))).Splits)
    (hno : ∀ c : k, (F.map (algebraMap (Polynomial k) (LaurentSeries k))).eval (HahnSeries.C c) ≠ 0) :
    F.natDegree ≤ (Nat.card k + 1) * tDeg F := by
  set q := Nat.card k
  have hq2 : 2 ≤ q := two_le_card
  let D : Polynomial (Polynomial k) := Polynomial.X ^ q - Polynomial.X
  have hD_deg : D.natDegree ≤ q + 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    simp [natDegree_X]
  have hD_tDeg : tDeg D = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (tDeg_sub_le _ _).trans (max_le ?_ ?_)
    · exact (tDeg_pow_le _ _).trans (by rw [tDeg_X, mul_zero])
    · rw [tDeg_X]
  let φ := algebraMap (Polynomial k) (LaurentSeries k)
  have hφinj : Function.Injective φ := algebraMap_poly_laurent_injective
  have hD_map : D.map φ = Polynomial.X ^ q - Polynomial.X := by
    simp [D]
  have hres_ne : F.resultant D F.natDegree (q + 1) ≠ 0 := by
    intro hres0
    have h0 : φ (F.resultant D F.natDegree (q + 1)) = 0 := by rw [hres0, map_zero]
    rw [← Polynomial.resultant_map_map,
      ← Polynomial.natDegree_map_eq_of_injective hφinj F,
      Polynomial.resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_map_le.trans hD_deg) hsplit] at h0
    have hlc_ne : (F.map φ).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_map_of_injective hφinj]
      exact (map_ne_zero_iff φ hφinj).mpr (Polynomial.leadingCoeff_ne_zero.mpr hF)
    have hprod0 : ((F.map φ).roots.map fun x => (D.map φ).eval x).prod = 0 := by
      rcases mul_eq_zero.mp h0 with hlc | hp
      · exact absurd hlc (pow_ne_zero _ hlc_ne)
      · exact hp
    rw [Multiset.prod_eq_zero_iff] at hprod0
    rcases Multiset.mem_map.mp hprod0 with ⟨x, hxroot, hDx0⟩
    rw [hD_map, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at hDx0
    obtain ⟨c, rfl⟩ := eq_C_of_pow_card_eq hDx0
    have hFmap_ne : F.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφinj).mpr hF
    have hroot := (Polynomial.mem_roots hFmap_ne).mp hxroot
    exact hno c hroot
  have hbound := resultant_bound F D (q + 1) 1 hF hD_deg hsplit (fun x _ => by
    rw [hD_map, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    simpa [q] using orderTop_D_ge x) hres_ne
  rw [one_mul, hD_tDeg, mul_zero, add_zero] at hbound
  exact hbound

end GeneralLowerBound

section BinaryObstruction

variable {k : Type*} [Field k] [Finite k]

lemma eq_zero_or_one_of_card_two (hk : Nat.card k = 2) (a : k) : a = 0 ∨ a = 1 := by
  classical
  have := Fintype.ofFinite k
  have hcard : Fintype.card k = 2 := by rw [← Nat.card_eq_fintype_card]; exact hk
  have hpair : ({0, 1} : Finset k) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair zero_ne_one, hcard]
  have ha : a ∈ ({0, 1} : Finset k) := by rw [hpair]; exact Finset.mem_univ a
  simpa using ha

lemma add_self_of_card_two (hk : Nat.card k = 2) (a : k) : a + a = 0 := by
  have h11 : (1 : k) + 1 = 0 := by
    rcases eq_zero_or_one_of_card_two hk (1 + 1) with h0 | h1
    · exact h0
    · exfalso
      have : (1 : k) = 0 := by
        have := congr_arg (fun z => z - 1) h1
        simp at this
      exact one_ne_zero this
  rcases eq_zero_or_one_of_card_two hk a with rfl | rfl
  · simp
  · exact h11

lemma binary_homog_orderTop (hk : Nat.card k = 2) (X0 W0 : LaurentSeries k)
    (hX0 : ((0 : ℤ) : WithTop ℤ) ≤ X0.orderTop) (hW0 : ((0 : ℤ) : WithTop ℤ) ≤ W0.orderTop)
    (hunit : X0.coeff 0 ≠ 0 ∨ W0.coeff 0 ≠ 0) :
    ((8 : ℤ) : WithTop ℤ) ≤
      ((X0 * W0 * (X0 + W0)) ^ 3 *
       (X0 * W0 * (X0 + W0) + HahnSeries.single 1 1 * (X0 ^ 3 + X0 ^ 2 * W0 + W0 ^ 3)) *
       (X0 * W0 * (X0 + W0) + HahnSeries.single 1 1 * (X0 ^ 3 + X0 ^ 2 * W0 + W0 ^ 3) +
        HahnSeries.single 1 1 * (X0 * W0 * (X0 + W0)))).orderTop := by
  set T : LaurentSeries k := HahnSeries.single 1 1
  set dh := X0 * W0 * (X0 + W0)
  set nh := X0 ^ 3 + X0 ^ 2 * W0 + W0 ^ 3
  set h0 := dh + T * nh
  set h1 := h0 + T * dh
  have h11 : (1 : k) + 1 = 0 := add_self_of_card_two hk 1
  have hmul_nonneg : ∀ a b : LaurentSeries k, ((0 : ℤ) : WithTop ℤ) ≤ a.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ b.orderTop → ((0 : ℤ) : WithTop ℤ) ≤ (a * b).orderTop :=
    fun a b ha hb => by rw [HahnSeries.orderTop_mul]; exact add_nonneg ha hb
  have hadd_nonneg : ∀ a b : LaurentSeries k, ((0 : ℤ) : WithTop ℤ) ≤ a.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ b.orderTop → ((0 : ℤ) : WithTop ℤ) ≤ (a + b).orderTop :=
    fun a b ha hb => (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add
  have hcoeff0_mul : ∀ a b : LaurentSeries k, ((0 : ℤ) : WithTop ℤ) ≤ a.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ b.orderTop → (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
    intro a b ha hb
    have hprod : a * b = HahnSeries.ofPowerSeries ℤ k
        ((PowerSeries.mk fun n : ℕ => a.coeff n) * (PowerSeries.mk fun n : ℕ => b.coeff n)) := by
      rw [map_mul, ofPowerSeries_mk_eq ha, ofPowerSeries_mk_eq hb]
    rw [hprod]
    change (HahnSeries.ofPowerSeries ℤ k _).coeff (0 : ℕ) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk]
    rfl
  have hpow_nonneg : ∀ (a : LaurentSeries k) (m : ℕ), ((0 : ℤ) : WithTop ℤ) ≤ a.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ (a ^ m).orderTop := by
    intro a m ha
    induction m with
    | zero => simp [HahnSeries.orderTop_one]
    | succ m ih => rw [pow_succ]; exact hmul_nonneg _ _ ih ha
  have hcoeff0_pow : ∀ (a : LaurentSeries k) (m : ℕ), ((0 : ℤ) : WithTop ℤ) ≤ a.orderTop →
      (a ^ m).coeff 0 = (a.coeff 0) ^ m := by
    intro a m ha
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, hcoeff0_mul _ _ (hpow_nonneg a m ha) ha, ih]
  have hdh0 : ((0 : ℤ) : WithTop ℤ) ≤ dh.orderTop :=
    hmul_nonneg _ _ (hmul_nonneg _ _ hX0 hW0) (hadd_nonneg _ _ hX0 hW0)
  have hnh0 : ((0 : ℤ) : WithTop ℤ) ≤ nh.orderTop :=
    hadd_nonneg _ _
      (hadd_nonneg _ _ (hpow_nonneg X0 3 hX0) (hmul_nonneg _ _ (hpow_nonneg X0 2 hX0) hW0))
      (hpow_nonneg W0 3 hW0)
  have hdh_c0 : dh.coeff 0 = 0 := by
    dsimp only [dh]
    rw [hcoeff0_mul _ _ (hmul_nonneg _ _ hX0 hW0) (hadd_nonneg _ _ hX0 hW0),
      hcoeff0_mul _ _ hX0 hW0, HahnSeries.coeff_add]
    rcases eq_zero_or_one_of_card_two hk (X0.coeff 0) with hx | hx <;>
    rcases eq_zero_or_one_of_card_two hk (W0.coeff 0) with hw | hw <;>
    simp [hx, hw, h11]
  have hnh_c0 : nh.coeff 0 = 1 := by
    dsimp only [nh]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add,
      hcoeff0_pow X0 3 hX0, hcoeff0_mul _ _ (hpow_nonneg X0 2 hX0) hW0,
      hcoeff0_pow X0 2 hX0, hcoeff0_pow W0 3 hW0]
    rcases eq_zero_or_one_of_card_two hk (X0.coeff 0) with hx | hx <;>
    rcases eq_zero_or_one_of_card_two hk (W0.coeff 0) with hw | hw
    · exfalso; rcases hunit with h | h <;> exact h (by assumption)
    · simp [hx, hw]
    · simp [hx, hw]
    · simp [hx, hw, h11]
  have hdh1 : ((1 : ℤ) : WithTop ℤ) ≤ dh.orderTop := by
    rw [le_orderTop_iff]
    intro n hn
    rcases lt_or_eq_of_le (Int.le_of_lt_add_one (by omega : n < 0 + 1)) with hneg | rfl
    · exact le_orderTop_iff.mp hdh0 n hneg
    · exact hdh_c0
  have hTnh1 : ((1 : ℤ) : WithTop ℤ) ≤ (T * nh).orderTop := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero]
    exact le_add_of_nonneg_right hnh0
  have hTdh2 : ((2 : ℤ) : WithTop ℤ) ≤ (T * dh).orderTop := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero]
    calc ((2 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) := by norm_num
      _ ≤ ((1 : ℤ) : WithTop ℤ) + dh.orderTop := by gcongr
  have hh0_1 : ((1 : ℤ) : WithTop ℤ) ≤ h0.orderTop :=
    (le_min hdh1 hTnh1).trans HahnSeries.min_orderTop_le_orderTop_add
  have hh1_1 : ((1 : ℤ) : WithTop ℤ) ≤ h1.orderTop :=
    (le_min hh0_1 ((show ((1 : ℤ) : WithTop ℤ) ≤ ((2 : ℤ) : WithTop ℤ) by norm_num).trans hTdh2)).trans
      HahnSeries.min_orderTop_le_orderTop_add
  have hprod_eq : (dh ^ 3 * h0 * h1).orderTop =
      dh.orderTop + dh.orderTop + dh.orderTop + h0.orderTop + h1.orderTop := by
    simp only [pow_succ, pow_zero, one_mul, HahnSeries.orderTop_mul, add_assoc]
  rw [hprod_eq]
  by_cases hdh2 : ((2 : ℤ) : WithTop ℤ) ≤ dh.orderTop
  · calc ((8 : ℤ) : WithTop ℤ) =
          ((2 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) +
          ((1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) := by norm_num
      _ ≤ dh.orderTop + dh.orderTop + dh.orderTop + h0.orderTop + h1.orderTop := by
        gcongr
  · have hdh_c1_ne : dh.coeff 1 ≠ 0 := by
      intro hc1
      apply hdh2
      rw [le_orderTop_iff]
      intro n hn
      rcases lt_or_eq_of_le (Int.le_of_lt_add_one (by omega : n < 1 + 1)) with hlt1 | rfl
      · exact le_orderTop_iff.mp hdh1 n hlt1
      · exact hc1
    have hdh_c1 : dh.coeff 1 = 1 := by
      rcases eq_zero_or_one_of_card_two hk (dh.coeff 1) with h0' | h1'
      · exact absurd h0' hdh_c1_ne
      · exact h1'
    have hh0_c1 : h0.coeff 1 = 0 := by
      dsimp only [h0, T]
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul, sub_self, one_mul, hdh_c1, hnh_c0, h11]
    have hh0_2 : ((2 : ℤ) : WithTop ℤ) ≤ h0.orderTop := by
      rw [le_orderTop_iff]
      intro n hn
      rcases lt_or_eq_of_le (Int.le_of_lt_add_one (by omega : n < 1 + 1)) with hlt1 | rfl
      · exact le_orderTop_iff.mp hh0_1 n hlt1
      · exact hh0_c1
    have hh1_2 : ((2 : ℤ) : WithTop ℤ) ≤ h1.orderTop :=
      (le_min hh0_2 hTdh2).trans HahnSeries.min_orderTop_le_orderTop_add
    rcases eq_zero_or_one_of_card_two hk (h0.coeff 2) with hc2 | hc2
    · have hh0_3 : ((3 : ℤ) : WithTop ℤ) ≤ h0.orderTop := by
        rw [le_orderTop_iff]
        intro n hn
        rcases lt_or_eq_of_le (Int.le_of_lt_add_one (by omega : n < 2 + 1)) with hlt2 | rfl
        · exact le_orderTop_iff.mp hh0_2 n hlt2
        · exact hc2
      calc ((8 : ℤ) : WithTop ℤ) =
            ((1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) +
            ((3 : ℤ) : WithTop ℤ) + ((2 : ℤ) : WithTop ℤ) := by norm_num
        _ ≤ dh.orderTop + dh.orderTop + dh.orderTop + h0.orderTop + h1.orderTop := by
          gcongr
    · have hh1_c2 : h1.coeff 2 = 0 := by
        dsimp only [h1, T]
        rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul, show (2 : ℤ) - 1 = 1 by norm_num,
          one_mul, hc2, hdh_c1, h11]
      have hh1_3 : ((3 : ℤ) : WithTop ℤ) ≤ h1.orderTop := by
        rw [le_orderTop_iff]
        intro n hn
        rcases lt_or_eq_of_le (Int.le_of_lt_add_one (by omega : n < 2 + 1)) with hlt2 | rfl
        · exact le_orderTop_iff.mp hh1_2 n hlt2
        · exact hh1_c2
      calc ((8 : ℤ) : WithTop ℤ) =
            ((1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) +
            ((2 : ℤ) : WithTop ℤ) + ((3 : ℤ) : WithTop ℤ) := by norm_num
        _ ≤ dh.orderTop + dh.orderTop + dh.orderTop + h0.orderTop + h1.orderTop := by
          gcongr

lemma finite_of_card_two (hk : Nat.card k = 2) :
    {a : AlgebraicClosure (RatFunc k) |
      ((minpoly (RatFunc k) a).map
        (algebraMap (RatFunc k) (LaurentSeries k))).Splits ∧
      ∃ f : Polynomial (Polynomial k),
        f.IsPrimitive ∧ f.leadingCoeff.Monic ∧
        f.map (algebraMap (Polynomial k) (RatFunc k)) =
          Polynomial.C (algebraMap (Polynomial k) (RatFunc k) f.leadingCoeff) *
            minpoly (RatFunc k) a ∧
        0 < f.natDegree ∧
        (Nat.card k + 1) * tDeg f = f.natDegree
    }.Finite := by
  classical
  let D : Polynomial (Polynomial k) := Polynomial.X ^ 2 + Polynomial.X
  let N : Polynomial (Polynomial k) := Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1
  let H0 : Polynomial (Polynomial k) := D + Polynomial.C Polynomial.X * N
  let H1 : Polynomial (Polynomial k) := H0 + Polynomial.C Polynomial.X * D
  let G : Polynomial (Polynomial k) := D ^ 3 * H0 * H1
  have hD_deg : D.natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;> simp
  have hN_deg : N.natDegree ≤ 3 := by
    refine (natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_) <;> simp
  have hH0_deg : H0.natDegree ≤ 3 := by
    refine (natDegree_add_le _ _).trans (max_le (hD_deg.trans (by norm_num)) ?_)
    exact natDegree_mul_le.trans (by simp [hN_deg])
  have hH1_deg : H1.natDegree ≤ 3 := by
    refine (natDegree_add_le _ _).trans (max_le hH0_deg ?_)
    exact natDegree_mul_le.trans (by simp; omega)
  have hG_deg : G.natDegree ≤ 15 := by
    calc G.natDegree ≤ (D ^ 3 * H0).natDegree + H1.natDegree := natDegree_mul_le
      _ ≤ (D ^ 3).natDegree + H0.natDegree + H1.natDegree :=
        Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 3 * D.natDegree + H0.natDegree + H1.natDegree := by
        have := natDegree_pow_le (p := D) (n := 3)
        omega
      _ ≤ 15 := by omega
  have hD_tDeg : tDeg D = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (tDeg_add_le _ _).trans
      (max_le ((tDeg_pow_le _ _).trans (by simp [tDeg_X])) (by simp [tDeg_X]))
  have hN_tDeg : tDeg N = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (tDeg_add_le _ _).trans (max_le ((tDeg_add_le _ _).trans (max_le
      ((tDeg_pow_le _ _).trans (by simp [tDeg_X]))
      ((tDeg_pow_le _ _).trans (by simp [tDeg_X])))) ((tDeg_C 1).trans (by simp)))
  have hCX_tDeg : tDeg (Polynomial.C (Polynomial.X : Polynomial k)) ≤ 1 :=
    (tDeg_C Polynomial.X).trans (by simp)
  have hH0_tDeg : tDeg H0 ≤ 1 := by
    refine (tDeg_add_le _ _).trans (max_le (by rw [hD_tDeg]; omega) ?_)
    exact (tDeg_mul_le _ _).trans (by rw [hN_tDeg]; omega)
  have hH1_tDeg : tDeg H1 ≤ 1 := by
    refine (tDeg_add_le _ _).trans (max_le hH0_tDeg ?_)
    exact (tDeg_mul_le _ _).trans (by rw [hD_tDeg]; omega)
  have hG_tDeg : tDeg G ≤ 2 := by
    calc tDeg G ≤ tDeg (D ^ 3 * H0) + tDeg H1 := tDeg_mul_le _ _
      _ ≤ tDeg (D ^ 3) + tDeg H0 + tDeg H1 := Nat.add_le_add_right (tDeg_mul_le _ _) _
      _ ≤ 3 * tDeg D + tDeg H0 + tDeg H1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (tDeg_pow_le D 3) _) _
      _ ≤ 2 := by rw [hD_tDeg]; omega
  have hG_ne : G ≠ 0 := by
    have hD_ne : D ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p => p.coeff 2) h0
      simp [D, Polynomial.coeff_X] at hc
    have hH0_ne : H0 ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p => p.coeff 3) h0
      simp [H0, D, N, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one] at hc
    have hH1_ne : H1 ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p => p.coeff 3) h0
      simp [H1, H0, D, N, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one] at hc
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hD_ne) hH0_ne) hH1_ne
  let ψ := algebraMap (Polynomial k) (RatFunc k)
  let ι := algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))
  let Gbar : Polynomial (AlgebraicClosure (RatFunc k)) := (G.map ψ).map ι
  have hGbar_ne : Gbar ≠ 0 := by
    have hψinj : Function.Injective ψ := IsFractionRing.injective (Polynomial k) (RatFunc k)
    exact (Polynomial.map_ne_zero_iff ι.injective).mpr
      ((Polynomial.map_ne_zero_iff hψinj).mpr hG_ne)
  refine Set.Finite.subset (Gbar.roots.toFinset.finite_toSet) ?_
  intro a ha
  rcases ha with ⟨hmin_split, f, _, _, hf_map, hf_pos, hf_eq⟩
  have hf_ne : f ≠ 0 := by
    intro h0; simp [h0] at hf_pos
  have hf_split : (f.map (algebraMap (Polynomial k) (LaurentSeries k))).Splits := by
    have h1 : f.map (algebraMap (Polynomial k) (LaurentSeries k)) =
        (f.map ψ).map (algebraMap (RatFunc k) (LaurentSeries k)) := by
      rw [Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq (Polynomial k) (RatFunc k) (LaurentSeries k)]
    rw [h1, hf_map, Polynomial.map_mul, Polynomial.map_C]
    exact (Polynomial.Splits.C _).mul hmin_split
  have hGval : ∀ x : LaurentSeries k,
      (((8 : ℤ) + (15 : ℤ) * mVal x : ℤ) : WithTop ℤ) ≤
        ((G.map (algebraMap (Polynomial k) (LaurentSeries k))).eval x).orderTop := by
    intro x
    let u : LaurentSeries k := HahnSeries.single (-mVal x) 1
    let X0 : LaurentSeries k := u * x
    let W0 : LaurentSeries k := u
    have hu_ord : u.orderTop = ((-mVal x : ℤ) : WithTop ℤ) := HahnSeries.orderTop_single one_ne_zero
    have hW0 : ((0 : ℤ) : WithTop ℤ) ≤ W0.orderTop := by
      rw [hu_ord]; exact_mod_cast (show 0 ≤ -mVal x by have := mVal_nonpos x; omega)
    have hX0 : ((0 : ℤ) : WithTop ℤ) ≤ X0.orderTop := orderTop_single_mul_nonneg x
    have hunit : X0.coeff 0 ≠ 0 ∨ W0.coeff 0 ≠ 0 := by
      by_cases h0 : mVal x = 0
      · right
        simp [W0, u, h0]
      · left
        have hxne : x ≠ 0 := fun h => h0 (by simp [mVal, h])
        have hm : mVal x = x.order := by
          unfold mVal at h0 ⊢
          rcases le_or_gt 0 x.order with hge | hlt
          · exact absurd (min_eq_left hge) h0
          · exact min_eq_right (le_of_lt hlt)
        simp only [X0, u, HahnSeries.coeff_single_mul, zero_sub, neg_neg, one_mul, hm]
        exact coeff_order_ne_zero' hxne
    have hhom := binary_homog_orderTop hk X0 W0 hX0 hW0 hunit
    have hT : algebraMap (Polynomial k) (LaurentSeries k) Polynomial.X =
        HahnSeries.single 1 1 := by
      rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (LaurentSeries k),
        RatFunc.algebraMap_X]
      exact RatFunc.coe_X
    have halg : u ^ 15 * (G.map (algebraMap (Polynomial k) (LaurentSeries k))).eval x =
        (X0 * W0 * (X0 + W0)) ^ 3 *
        (X0 * W0 * (X0 + W0) + HahnSeries.single 1 1 * (X0 ^ 3 + X0 ^ 2 * W0 + W0 ^ 3)) *
        (X0 * W0 * (X0 + W0) + HahnSeries.single 1 1 * (X0 ^ 3 + X0 ^ 2 * W0 + W0 ^ 3) +
          HahnSeries.single 1 1 * (X0 * W0 * (X0 + W0))) := by
      simp only [G, H1, H0, D, N, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C, hT, X0, W0]
      ring
    rw [← halg, HahnSeries.orderTop_mul] at hhom
    have hu15 : (u ^ 15).orderTop = ((-(15 * mVal x) : ℤ) : WithTop ℤ) := by
      have h1 : ∀ m : ℕ, (u ^ m).orderTop = (((m : ℤ) * (-mVal x) : ℤ) : WithTop ℤ) := by
        intro m
        induction m with
        | zero => simp [HahnSeries.orderTop_one]
        | succ m ih =>
          rw [pow_succ, HahnSeries.orderTop_mul, ih, hu_ord, ← WithTop.coe_add]
          congr 1; push_cast; ring
      simpa [mul_neg] using h1 15
    rw [hu15] at hhom
    have hadd : (((15 * mVal x : ℤ) : WithTop ℤ)) + ((8 : ℤ) : WithTop ℤ) ≤
        (((15 * mVal x : ℤ) : WithTop ℤ)) +
          (((-(15 * mVal x) : ℤ) : WithTop ℤ) +
            ((G.map (algebraMap (Polynomial k) (LaurentSeries k))).eval x).orderTop) := by
      gcongr
    have hcancel : (((15 * mVal x : ℤ) : WithTop ℤ)) +
        (((-(15 * mVal x) : ℤ) : WithTop ℤ) +
          ((G.map (algebraMap (Polynomial k) (LaurentSeries k))).eval x).orderTop) =
        ((G.map (algebraMap (Polynomial k) (LaurentSeries k))).eval x).orderTop := by
      rw [← add_assoc, ← WithTop.coe_add]
      have : (15 * mVal x : ℤ) + -(15 * mVal x) = 0 := by ring
      rw [this, WithTop.coe_zero, zero_add]
    rw [hcancel] at hadd
    have h8 : (((8 : ℤ) + (15 : ℤ) * mVal x : ℤ) : WithTop ℤ) =
        (((15 * mVal x : ℤ) : WithTop ℤ)) + ((8 : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add]
      congr 1; ring
    rwa [h8]
  have hres0 : f.resultant G f.natDegree 15 = 0 := by
    by_contra hne
    have hb := resultant_bound f G 15 8 hf_ne hG_deg hf_split (fun x _ => hGval x) hne
    rw [hk] at hf_eq
    have : 8 * f.natDegree ≤ 7 * f.natDegree := by nlinarith
    omega
  let φ := algebraMap (Polynomial k) (LaurentSeries k)
  have hφinj : Function.Injective φ := algebraMap_poly_laurent_injective
  have h0 : φ (f.resultant G f.natDegree 15) = 0 := by rw [hres0, map_zero]
  rw [← Polynomial.resultant_map_map,
    ← Polynomial.natDegree_map_eq_of_injective hφinj f,
    Polynomial.resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_map_le.trans hG_deg) hf_split] at h0
  have hlc_ne : (f.map φ).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_injective hφinj]
    exact (map_ne_zero_iff φ hφinj).mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
  have hprod0 : ((f.map φ).roots.map fun x => (G.map φ).eval x).prod = 0 := by
    rcases mul_eq_zero.mp h0 with hlc | hp
    · exact absurd hlc (pow_ne_zero _ hlc_ne)
    · exact hp
  rw [Multiset.prod_eq_zero_iff] at hprod0
  rcases Multiset.mem_map.mp hprod0 with ⟨x, hxroot, hGx0⟩
  have hfx0 : (f.map φ).eval x = 0 :=
    (Polynomial.mem_roots ((Polynomial.map_ne_zero_iff hφinj).mpr hf_ne)).mp hxroot
  have hminx0 :
      ((minpoly (RatFunc k) a).map (algebraMap (RatFunc k) (LaurentSeries k))).eval x = 0 := by
    have h1 : f.map φ = (f.map ψ).map (algebraMap (RatFunc k) (LaurentSeries k)) := by
      rw [Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq (Polynomial k) (RatFunc k) (LaurentSeries k)]
    rw [h1, hf_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hfx0
    rcases mul_eq_zero.mp hfx0 with hlc0 | hmx0
    · exfalso
      have hflc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
      rw [← IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (LaurentSeries k)] at hlc0
      exact (map_ne_zero_iff φ hφinj).mpr hflc hlc0
    · exact hmx0
  have hint : IsIntegral (RatFunc k) a := Algebra.IsIntegral.isIntegral a
  have hirr : Irreducible (minpoly (RatFunc k) a) := minpoly.irreducible hint
  have hdvd : minpoly (RatFunc k) a ∣ G.map ψ := by
    by_contra hndvd
    have hcop : IsCoprime (minpoly (RatFunc k) a) (G.map ψ) :=
      hirr.coprime_iff_not_dvd.mpr hndvd
    rcases hcop with ⟨u, v, huv⟩
    have hmap := congr_arg (fun p => (p.map (algebraMap (RatFunc k) (LaurentSeries k))).eval x) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hmap
    have hGx0' : ((G.map ψ).map (algebraMap (RatFunc k) (LaurentSeries k))).eval x = 0 := by
      rw [Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq (Polynomial k) (RatFunc k) (LaurentSeries k)]
      exact hGx0
    rw [hminx0, hGx0', mul_zero, mul_zero, add_zero] at hmap
    exact zero_ne_one hmap
  rcases hdvd with ⟨q, hq⟩
  have ha_root : Gbar.eval a = 0 := by
    change ((G.map ψ).map ι).eval a = 0
    rw [hq, Polynomial.map_mul, Polynomial.eval_mul]
    have hm0 : ((minpoly (RatFunc k) a).map ι).eval a = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    rw [hm0, zero_mul]
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hGbar_ne]
  exact ha_root

end BinaryObstruction

section PowerSeriesFrobeniusAndFixedPoint

variable {k : Type*} [Field k] [Finite k]

lemma exists_char_pow_card :
    ∃ (p m : ℕ), p.Prime ∧ CharP k p ∧ Nat.card k = p ^ m := by
  have := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  have hprime : p.Prime := CharP.char_is_prime k p
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨n, hn⟩ := FiniteField.card k p
  exact ⟨p, n, hprime, hp, by rw [Nat.card_eq_fintype_card, hn.2]⟩

lemma powerSeries_add_pow_card (f g : PowerSeries k) :
    (f + g) ^ Nat.card k = f ^ Nat.card k + g ^ Nat.card k := by
  obtain ⟨p, m, hprime, hp, hcard⟩ := exists_char_pow_card (k := k)
  have : Fact p.Prime := ⟨hprime⟩
  have : CharP k p := hp
  have : CharP (PowerSeries k) p :=
    charP_of_injective_ringHom (PowerSeries.C (R := k)).injective p
  rw [hcard]
  exact add_pow_char_pow f g p m

lemma poly_add_pow_card (f g : Polynomial k) :
    (f + g) ^ Nat.card k = f ^ Nat.card k + g ^ Nat.card k := by
  obtain ⟨p, m, hprime, hp, hcard⟩ := exists_char_pow_card (k := k)
  have : Fact p.Prime := ⟨hprime⟩
  have : CharP k p := hp
  have : CharP (Polynomial k) p :=
    charP_of_injective_ringHom (Polynomial.C (R := k)).injective p
  rw [hcard]
  exact add_pow_char_pow f g p m

lemma coeff_pow_card (f : PowerSeries k) (r : ℕ) :
    PowerSeries.coeff r (f ^ Nat.card k) =
      if Nat.card k ∣ r then PowerSeries.coeff (r / Nat.card k) f else 0 := by
  set q := Nat.card k
  have hq2 : 2 ≤ q := two_le_card
  let P : Polynomial k := ∑ i ∈ Finset.range (r + 1), Polynomial.monomial i (PowerSeries.coeff i f)
  let g : PowerSeries k := PowerSeries.mk fun n => PowerSeries.coeff (n + (r + 1)) f
  have hdecomp : f = (P : PowerSeries k) + PowerSeries.X ^ (r + 1) * g := by
    ext n
    rw [map_add, Polynomial.coeff_coe]
    have hPcoeff : P.coeff n = if n < r + 1 then PowerSeries.coeff n f else 0 := by
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_range]
    rw [hPcoeff]
    by_cases hn : n < r + 1
    · rw [if_pos hn]
      have hX0 : PowerSeries.coeff n (PowerSeries.X ^ (r + 1) * g) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        exact if_neg (by omega)
      rw [hX0, add_zero]
    · rw [if_neg hn, zero_add, PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
      simp only [g, PowerSeries.coeff_mk]
      rw [Nat.sub_add_cancel (by omega)]
  have hpow : f ^ q = ((P ^ q : Polynomial k) : PowerSeries k) +
      PowerSeries.X ^ ((r + 1) * q) * g ^ q := by
    conv_lhs => rw [hdecomp]
    dsimp only [q]
    rw [powerSeries_add_pow_card, mul_pow, ← pow_mul]
    simp [Polynomial.coe_pow]
  rw [hpow, map_add]
  have htail : PowerSeries.coeff r (PowerSeries.X ^ ((r + 1) * q) * g ^ q) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul', if_neg]
    nlinarith
  rw [htail, add_zero, Polynomial.coeff_coe]
  have hPpow : P ^ q = ∑ i ∈ Finset.range (r + 1), Polynomial.monomial (i * q) (PowerSeries.coeff i f) := by
    dsimp only [P]
    have hsum_pow : ∀ (s : Finset ℕ) (h : ℕ → Polynomial k),
        (∑ i ∈ s, h i) ^ q = ∑ i ∈ s, (h i) ^ q := by
      intro s h
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp [zero_pow (by omega : q ≠ 0)]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, poly_add_pow_card, ih, Finset.sum_insert ha]
    rw [hsum_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.monomial_pow, pow_card_eq]
  rw [hPpow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with hdvd
  · rcases hdvd with ⟨m, hm⟩
    have hm_eq : r / q = m := by
      rw [hm, Nat.mul_div_cancel_left m (by omega : 0 < q)]
    have hm_lt : m < r + 1 := by nlinarith
    rw [hm_eq]
    rw [Finset.sum_eq_single m]
    · rw [if_pos (by linarith)]
    · intro b _ hbm
      rw [if_neg]
      intro hbq
      have : b = m := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by linarith)
      exact hbm this
    · intro hnot
      exact absurd (Finset.mem_range.mpr hm_lt) hnot
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    intro hbq
    exact hdvd ⟨b, by linarith⟩

def AgreeUpTo (r : ℕ) (f g : PowerSeries k) : Prop :=
  ∀ j ≤ r, PowerSeries.coeff j f = PowerSeries.coeff j g

omit [Finite k] in
lemma AgreeUpTo.refl (r : ℕ) (f : PowerSeries k) : AgreeUpTo r f f := fun _ _ => rfl

omit [Finite k] in
lemma AgreeUpTo.add {r : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries k}
    (h1 : AgreeUpTo r f₁ f₂) (h2 : AgreeUpTo r g₁ g₂) :
    AgreeUpTo r (f₁ + g₁) (f₂ + g₂) := fun j hj => by
  simp [h1 j hj, h2 j hj]

omit [Finite k] in
lemma AgreeUpTo.sub {r : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries k}
    (h1 : AgreeUpTo r f₁ f₂) (h2 : AgreeUpTo r g₁ g₂) :
    AgreeUpTo r (f₁ - g₁) (f₂ - g₂) := fun j hj => by
  simp [h1 j hj, h2 j hj]

omit [Finite k] in
lemma AgreeUpTo.mul {r : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries k}
    (h1 : AgreeUpTo r f₁ f₂) (h2 : AgreeUpTo r g₁ g₂) :
    AgreeUpTo r (f₁ * g₁) (f₂ * g₂) := fun j hj => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

omit [Finite k] in
lemma AgreeUpTo.pow {r : ℕ} {f₁ f₂ : PowerSeries k} (h : AgreeUpTo r f₁ f₂) :
    ∀ m : ℕ, AgreeUpTo r (f₁ ^ m) (f₂ ^ m)
  | 0 => by simp [AgreeUpTo.refl]
  | m + 1 => by rw [pow_succ, pow_succ]; exact (h.pow m).mul h

lemma AgreeUpTo.pow_card_succ {r : ℕ} {f₁ f₂ : PowerSeries k} (h : AgreeUpTo r f₁ f₂) :
    PowerSeries.coeff (r + 1) (f₁ ^ Nat.card k) = PowerSeries.coeff (r + 1) (f₂ ^ Nat.card k) := by
  rw [coeff_pow_card, coeff_pow_card]
  split_ifs with hdvd
  · have hq2 : 2 ≤ Nat.card k := two_le_card
    have hle : (r + 1) / Nat.card k ≤ r :=
      Nat.lt_succ_iff.mp (Nat.div_lt_self (Nat.succ_pos r) (by omega))
    exact h _ hle
  · rfl

omit [Finite k] in
lemma AgreeUpTo.X_pow_mul_succ {r m : ℕ} (hm : 1 ≤ m) {f₁ f₂ : PowerSeries k}
    (h : AgreeUpTo r f₁ f₂) :
    PowerSeries.coeff (r + 1) (PowerSeries.X ^ m * f₁) =
      PowerSeries.coeff (r + 1) (PowerSeries.X ^ m * f₂) := by
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · exact h (r + 1 - m) (by omega)
  · rfl

omit [Finite k] in
lemma exists_fixedPoint {ι : Type*}
    (Φ : (ι → PowerSeries k) → (ι → PowerSeries k)) (c : ι → k)
    (h0 : ∀ u, (∀ i, PowerSeries.coeff 0 (u i) = c i) →
      ∀ i, PowerSeries.coeff 0 (Φ u i) = c i)
    (hstep : ∀ (u v : ι → PowerSeries k) (r : ℕ),
      (∀ i, AgreeUpTo r (u i) (v i)) →
      ∀ i, PowerSeries.coeff (r + 1) (Φ u i) = PowerSeries.coeff (r + 1) (Φ v i)) :
    ∃ U : ι → PowerSeries k, (∀ i, PowerSeries.coeff 0 (U i) = c i) ∧ Φ U = U := by
  let u : ℕ → ι → PowerSeries k := fun m => Φ^[m] (fun i => PowerSeries.C (c i))
  have hu_succ : ∀ m, u (m + 1) = Φ (u m) := fun m => Function.iterate_succ_apply' Φ m _
  have hu0 : ∀ m i, PowerSeries.coeff 0 (u m i) = c i := by
    intro m
    induction m with
    | zero => intro i; simp [u]
    | succ m ih =>
      intro i
      rw [hu_succ m]
      exact h0 (u m) ih i
  have hstab : ∀ m i j, j ≤ m →
      PowerSeries.coeff j (u (m + 1) i) = PowerSeries.coeff j (u m i) := by
    intro m
    induction m with
    | zero =>
      intro i j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      rw [hu0 1 i, hu0 0 i]
    | succ m ih =>
      intro i j hj
      cases j with
      | zero => rw [hu0 (m + 2) i, hu0 (m + 1) i]
      | succ r =>
        conv_lhs => rw [hu_succ (m + 1)]
        conv_rhs => rw [hu_succ m]
        exact hstep (u (m + 1)) (u m) r (fun i' j' hj' => ih i' j' (by omega)) i
  have hconst : ∀ r d i, PowerSeries.coeff r (u (r + d) i) = PowerSeries.coeff r (u r i) := by
    intro r d
    induction d with
    | zero => intro i; simp
    | succ d ih =>
      intro i
      rw [← Nat.add_assoc, hstab (r + d) i r (by omega), ih i]
  let U : ι → PowerSeries k := fun i => PowerSeries.mk fun r => PowerSeries.coeff r (u r i)
  refine ⟨U, fun i => by simp [U, hu0 0 i], ?_⟩
  funext i
  ext r
  cases r with
  | zero =>
    have hU0 : ∀ i', PowerSeries.coeff 0 (U i') = c i' := fun i' => by simp [U, hu0 0 i']
    rw [h0 U hU0 i, hU0 i]
  | succ r =>
    have hagr : ∀ i', AgreeUpTo r (U i') (u r i') := by
      intro i' j hj
      simp only [U, PowerSeries.coeff_mk]
      have h1 := hconst j (r - j) i'
      rw [Nat.add_sub_of_le hj] at h1
      exact h1.symm
    rw [hstep U (u r) r hagr i, ← hu_succ r]
    simp [U]

end PowerSeriesFrobeniusAndFixedPoint

section SplittingTower

variable {k : Type*} [Field k] [Finite k]

noncomputable def polyD (k : Type*) [Field k] [Finite k] : Polynomial (Polynomial k) :=
  Polynomial.X ^ Nat.card k - Polynomial.X

noncomputable def polyN (k : Type*) [Field k] [Finite k] : Polynomial (Polynomial k) :=
  Polynomial.X * polyD k + 1

noncomputable def towerP (k : Type*) [Field k] [Finite k] : ℕ → Polynomial (Polynomial k)
  | 0 => polyD k
  | j + 1 =>
    let e := Nat.card k - 1
    (towerP k j) ^ e -
      (Polynomial.C Polynomial.X * polyD k) ^ (e ^ (j + 1) - e) *
        (Polynomial.C Polynomial.X * polyN k) ^ e

lemma polyD_natDegree : (polyD k).natDegree = Nat.card k := by
  have hq2 : 2 ≤ Nat.card k := two_le_card
  unfold polyD
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow (Nat.card k)
  · simp; omega

lemma polyD_ne_zero : polyD k ≠ 0 := by
  intro h
  have := polyD_natDegree (k := k)
  have hq2 : 2 ≤ Nat.card k := two_le_card
  rw [h, Polynomial.natDegree_zero] at this
  omega

lemma polyN_natDegree : (polyN k).natDegree = Nat.card k + 1 := by
  have hq2 : 2 ≤ Nat.card k := two_le_card
  unfold polyN
  have hXD : (Polynomial.X * polyD k).natDegree = Nat.card k + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero polyD_ne_zero, Polynomial.natDegree_X,
      polyD_natDegree]
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact hXD
  · rw [Polynomial.natDegree_one, hXD]; omega

lemma polyN_ne_zero : polyN k ≠ 0 := by
  intro h
  have := polyN_natDegree (k := k)
  rw [h, Polynomial.natDegree_zero] at this
  omega

lemma polyD_tDeg : tDeg (polyD k) = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold polyD
  refine (tDeg_sub_le _ _).trans (max_le ((tDeg_pow_le _ _).trans (by simp [tDeg_X])) (by simp [tDeg_X]))

lemma polyN_tDeg : tDeg (polyN k) = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold polyN
  refine (tDeg_add_le _ _).trans (max_le ((tDeg_mul_le _ _).trans (by rw [tDeg_X, polyD_tDeg]))
    ((tDeg_C 1).trans (by simp)))

lemma towerP_tDeg_le (hq : 2 < Nat.card k) :
    ∀ j : ℕ, tDeg (towerP k j) ≤ (Nat.card k - 1) ^ j := by
  set q := Nat.card k
  set e := q - 1
  have he2 : 2 ≤ e := by omega
  have hCX : tDeg (Polynomial.C (Polynomial.X : Polynomial k)) ≤ 1 :=
    (tDeg_C Polynomial.X).trans (by simp)
  have hTD : tDeg (Polynomial.C (Polynomial.X : Polynomial k) * polyD k) ≤ 1 :=
    (tDeg_mul_le _ _).trans (by rw [polyD_tDeg]; omega)
  have hTN : tDeg (Polynomial.C (Polynomial.X : Polynomial k) * polyN k) ≤ 1 :=
    (tDeg_mul_le _ _).trans (by rw [polyN_tDeg]; omega)
  intro j
  induction j with
  | zero =>
    simp only [towerP, pow_zero, polyD_tDeg]
    exact Nat.zero_le 1
  | succ j ih =>
    change tDeg ((towerP k j) ^ e -
      (Polynomial.C Polynomial.X * polyD k) ^ (e ^ (j + 1) - e) *
        (Polynomial.C Polynomial.X * polyN k) ^ e) ≤ e ^ (j + 1)
    refine (tDeg_sub_le _ _).trans (max_le ?_ ?_)
    · refine (tDeg_pow_le _ _).trans ?_
      rw [pow_succ']
      exact Nat.mul_le_mul_left e ih
    · refine (tDeg_mul_le _ _).trans ?_
      have h1 : tDeg ((Polynomial.C Polynomial.X * polyD k) ^ (e ^ (j + 1) - e)) ≤
          e ^ (j + 1) - e :=
        (tDeg_pow_le _ _).trans (by nlinarith)
      have h2 : tDeg ((Polynomial.C Polynomial.X * polyN k) ^ e) ≤ e :=
        (tDeg_pow_le _ _).trans (by nlinarith)
      have he_le : e ≤ e ^ (j + 1) := by
        calc e = e ^ 1 := (pow_one e).symm
          _ ≤ e ^ (j + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.zero_le j))
      omega

lemma towerP_natDegree (hq : 2 < Nat.card k) :
    ∀ j : ℕ, 1 ≤ j → (towerP k j).natDegree = (Nat.card k + 1) * (Nat.card k - 1) ^ j := by
  set q := Nat.card k
  set e := q - 1
  have he2 : 2 ≤ e := by omega
  have hCX_ne : (Polynomial.C (Polynomial.X : Polynomial k) : Polynomial (Polynomial k)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
  have hTD_ne : Polynomial.C (Polynomial.X : Polynomial k) * polyD k ≠ 0 :=
    mul_ne_zero hCX_ne polyD_ne_zero
  have hTN_ne : Polynomial.C (Polynomial.X : Polynomial k) * polyN k ≠ 0 :=
    mul_ne_zero hCX_ne polyN_ne_zero
  have hTD_deg : (Polynomial.C (Polynomial.X : Polynomial k) * polyD k).natDegree = q := by
    rw [Polynomial.natDegree_mul hCX_ne polyD_ne_zero, Polynomial.natDegree_C, zero_add,
      polyD_natDegree]
  have hTN_deg : (Polynomial.C (Polynomial.X : Polynomial k) * polyN k).natDegree = q + 1 := by
    rw [Polynomial.natDegree_mul hCX_ne polyN_ne_zero, Polynomial.natDegree_C, zero_add,
      polyN_natDegree]
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      change (polyD k ^ e -
        (Polynomial.C Polynomial.X * polyD k) ^ (e ^ 1 - e) *
          (Polynomial.C Polynomial.X * polyN k) ^ e).natDegree = (q + 1) * e ^ 1
      rw [pow_one, Nat.sub_self, pow_zero, one_mul]
      have h1 : (polyD k ^ e).natDegree = e * q := by
        rw [Polynomial.natDegree_pow, polyD_natDegree]
      have h2 : ((Polynomial.C Polynomial.X * polyN k) ^ e).natDegree = e * (q + 1) := by
        rw [Polynomial.natDegree_pow, hTN_deg]
      rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt]
      · rw [h2]; ring
      · rw [h1, h2]; nlinarith
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hih := ih hm1
      change ((towerP k (m + 1)) ^ e -
        (Polynomial.C Polynomial.X * polyD k) ^ (e ^ (m + 2) - e) *
          (Polynomial.C Polynomial.X * polyN k) ^ e).natDegree = (q + 1) * e ^ (m + 2)
      have h1 : ((towerP k (m + 1)) ^ e).natDegree = (q + 1) * e ^ (m + 2) := by
        rw [Polynomial.natDegree_pow, hih, pow_succ]
        ring
      have h2 : ((Polynomial.C Polynomial.X * polyD k) ^ (e ^ (m + 2) - e) *
          (Polynomial.C Polynomial.X * polyN k) ^ e).natDegree = q * e ^ (m + 2) + e := by
        rw [Polynomial.natDegree_mul (pow_ne_zero _ hTD_ne) (pow_ne_zero _ hTN_ne),
          Polynomial.natDegree_pow, Polynomial.natDegree_pow, hTD_deg, hTN_deg]
        have he_le : e ≤ e ^ (m + 2) := by
          calc e = e ^ 1 := (pow_one e).symm
            _ ≤ e ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        zify [he_le]
        ring
      have he_lt : e < e ^ (m + 2) := by
        calc e = e ^ 1 := (pow_one e).symm
          _ < e ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact h1
      · rw [h1, h2]; nlinarith

lemma towerP_ne_zero (hq : 2 < Nat.card k) {j : ℕ} (hj : 1 ≤ j) : towerP k j ≠ 0 := by
  intro h0
  have hdeg := towerP_natDegree hq j hj
  rw [h0, Polynomial.natDegree_zero] at hdeg
  have hpos : 0 < (Nat.card k + 1) * (Nat.card k - 1) ^ j :=
    Nat.mul_pos (by omega) (pow_pos (by omega) j)
  omega

lemma towerP_eval_const_ne_zero (hq : 2 < Nat.card k) (a : k) :
    ∀ j : ℕ, 1 ≤ j →
      (towerP k j).eval (Polynomial.C a) ≠ 0 := by
  set q := Nat.card k
  set e := q - 1
  have he2 : 2 ≤ e := by omega
  have hDa : (polyD k).eval (Polynomial.C a) = 0 := by
    simp [polyD, ← Polynomial.C_pow, pow_card_eq]
  have hNa : (polyN k).eval (Polynomial.C a) = 1 := by
    simp [polyN, hDa]
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      change (polyD k ^ e -
        (Polynomial.C Polynomial.X * polyD k) ^ (e ^ 1 - e) *
          (Polynomial.C Polynomial.X * polyN k) ^ e).eval (Polynomial.C a) ≠ 0
      rw [pow_one, Nat.sub_self, pow_zero, one_mul]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        hDa, hNa, zero_pow (by omega : e ≠ 0), mul_one, zero_sub, neg_ne_zero]
      exact pow_ne_zero e (Polynomial.X_ne_zero (R := k))
    | succ m =>
      have hih := ih (Nat.succ_le_succ (Nat.zero_le m))
      have he_lt : e < e ^ (m + 2) := by
        calc e = e ^ 1 := (pow_one e).symm
          _ < e ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hsub_ne : e ^ (m + 2) - e ≠ 0 := by omega
      change ((towerP k (m + 1)) ^ e -
        (Polynomial.C Polynomial.X * polyD k) ^ (e ^ (m + 2) - e) *
          (Polynomial.C Polynomial.X * polyN k) ^ e).eval (Polynomial.C a) ≠ 0
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        hDa, mul_zero, zero_pow hsub_ne, zero_mul, sub_zero]
      exact pow_ne_zero e hih

abbrev Word (k : Type*) [Zero k] (n : ℕ) := Fin n → {c : k // c ≠ 0}

lemma exists_unit_system (hq : 2 < Nat.card k) {n : ℕ} (hn : 1 ≤ n) (w : Word k n) :
    ∃ U : Fin n → PowerSeries k,
      (∀ i, PowerSeries.coeff 0 (U i) = (w i).1) ∧
      ∀ i : Fin n,
        U i ^ (Nat.card k - 1) =
          1 + (PowerSeries.X * U ⟨0, by omega⟩) ^ (Nat.card k - 2) *
            (if h : i.1 + 1 < n then U ⟨i.1 + 1, h⟩ else 0) := by
  set q := Nat.card k
  set e := q - 1
  have hq3 : 3 ≤ q := hq
  let nextU : (Fin n → PowerSeries k) → Fin n → PowerSeries k :=
    fun u i => if h : i.1 + 1 < n then u ⟨i.1 + 1, h⟩ else 0
  let Φ : (Fin n → PowerSeries k) → (Fin n → PowerSeries k) :=
    fun u i => u i ^ q - PowerSeries.X ^ (q - 2) * (u ⟨0, by omega⟩ ^ (q - 2) * (u i * nextU u i))
  have h0 : ∀ u, (∀ i, PowerSeries.coeff 0 (u i) = (w i).1) →
      ∀ i, PowerSeries.coeff 0 (Φ u i) = (w i).1 := by
    intro u hu i
    dsimp only [Φ]
    rw [map_sub, coeff_pow_card, if_pos (dvd_zero _), Nat.zero_div, hu i,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]
  have hstep : ∀ (u v : Fin n → PowerSeries k) (r : ℕ),
      (∀ i, AgreeUpTo r (u i) (v i)) →
      ∀ i, PowerSeries.coeff (r + 1) (Φ u i) = PowerSeries.coeff (r + 1) (Φ v i) := by
    intro u v r huv i
    dsimp only [Φ]
    rw [map_sub, map_sub, (huv i).pow_card_succ]
    congr 1
    refine AgreeUpTo.X_pow_mul_succ (by omega : 1 ≤ q - 2) ?_
    refine ((huv ⟨0, by omega⟩).pow (q - 2)).mul ((huv i).mul ?_)
    dsimp only [nextU]
    split_ifs with h
    · exact huv ⟨i.1 + 1, h⟩
    · exact AgreeUpTo.refl r 0
  obtain ⟨U, hU0, hUfix⟩ := exists_fixedPoint Φ (fun i => (w i).1) h0 hstep
  refine ⟨U, hU0, fun i => ?_⟩
  have hUi : U i = U i ^ q -
      PowerSeries.X ^ (q - 2) * (U ⟨0, by omega⟩ ^ (q - 2) * (U i * nextU U i)) := by
    have := congr_fun hUfix i
    exact this.symm
  have hUi_ne : U i ≠ 0 := by
    intro hzero
    have := hU0 i
    rw [hzero, map_zero] at this
    exact (w i).2 this.symm
  have hpow : U i ^ q = U i * U i ^ e := by
    rw [← pow_succ']
    congr 1; omega
  have hmul : U i * U i ^ e =
      U i * (1 + (PowerSeries.X * U ⟨0, by omega⟩) ^ (q - 2) * nextU U i) := by
    rw [← hpow, mul_add, mul_one, mul_pow]
    have hq_eq : U i ^ q =
        U i + PowerSeries.X ^ (q - 2) * (U ⟨0, by omega⟩ ^ (q - 2) * (U i * nextU U i)) := by
      have := congr_arg (fun t => t + PowerSeries.X ^ (q - 2) *
        (U ⟨0, by omega⟩ ^ (q - 2) * (U i * nextU U i))) hUi
      simpa using this.symm
    rw [hq_eq]
    ring
  exact mul_left_cancel₀ hUi_ne hmul

lemma exists_finite_branch (u0 : PowerSeries k) (a : k) :
    ∃ x : PowerSeries k,
      PowerSeries.coeff 0 x = a ∧
      x ^ Nat.card k - x = (PowerSeries.X * u0) * (x * (x ^ Nat.card k - x) + 1) := by
  set q := Nat.card k
  let Φ : (Unit → PowerSeries k) → (Unit → PowerSeries k) :=
    fun f _ => f () ^ q - PowerSeries.X * (u0 * (f () * (f () ^ q - f ()) + 1))
  have h0 : ∀ f, (∀ i, PowerSeries.coeff 0 (f i) = a) →
      ∀ i, PowerSeries.coeff 0 (Φ f i) = a := by
    intro f hf _
    dsimp only [Φ]
    rw [map_sub, coeff_pow_card, if_pos (dvd_zero _), Nat.zero_div, hf (),
      PowerSeries.coeff_zero_X_mul, sub_zero]
  have hstep : ∀ (f g : Unit → PowerSeries k) (r : ℕ),
      (∀ i, AgreeUpTo r (f i) (g i)) →
      ∀ i, PowerSeries.coeff (r + 1) (Φ f i) = PowerSeries.coeff (r + 1) (Φ g i) := by
    intro f g r hfg _
    dsimp only [Φ]
    rw [map_sub, map_sub, (hfg ()).pow_card_succ]
    congr 1
    have hX : PowerSeries.X = (PowerSeries.X : PowerSeries k) ^ 1 := (pow_one _).symm
    rw [hX]
    refine AgreeUpTo.X_pow_mul_succ le_rfl ?_
    exact (AgreeUpTo.refl r u0).mul
      (((hfg ()).mul (((hfg ()).pow q).sub (hfg ()))).add (AgreeUpTo.refl r 1))
  obtain ⟨F, hF0, hFfix⟩ := exists_fixedPoint Φ (fun _ => a) h0 hstep
  refine ⟨F (), hF0 (), ?_⟩
  have hEq : F () = F () ^ q - PowerSeries.X * (u0 * (F () * (F () ^ q - F ()) + 1)) :=
    (congr_fun hFfix ()).symm
  have hsub : F () ^ q - F () = PowerSeries.X * (u0 * (F () * (F () ^ q - F ()) + 1)) := by
    have := congr_arg (fun t => F () ^ q - t) hEq
    simpa using this
  exact hsub.trans (mul_assoc _ _ _).symm

lemma exists_inf_branch (hq : 2 < Nat.card k) (u0 : PowerSeries k)
    (hu0 : PowerSeries.coeff 0 u0 ≠ 0) :
    ∃ x : LaurentSeries k,
      x.orderTop < ((0 : ℤ) : WithTop ℤ) ∧
      x ^ Nat.card k - x =
        HahnSeries.ofPowerSeries ℤ k (PowerSeries.X * u0) * (x * (x ^ Nat.card k - x) + 1) := by
  set q := Nat.card k
  have hq3 : 3 ≤ q := hq
  let Φ : (Unit → PowerSeries k) → (Unit → PowerSeries k) :=
    fun f _ => f () ^ q + PowerSeries.X * (u0 * (1 - f () ^ (q - 1) + f () ^ (q + 1)))
  have h0 : ∀ f, (∀ i, PowerSeries.coeff 0 (f i) = 0) →
      ∀ i, PowerSeries.coeff 0 (Φ f i) = 0 := by
    intro f hf _
    dsimp only [Φ]
    rw [map_add, coeff_pow_card, if_pos (dvd_zero _), Nat.zero_div, hf (),
      PowerSeries.coeff_zero_X_mul, add_zero]
  have hstep : ∀ (f g : Unit → PowerSeries k) (r : ℕ),
      (∀ i, AgreeUpTo r (f i) (g i)) →
      ∀ i, PowerSeries.coeff (r + 1) (Φ f i) = PowerSeries.coeff (r + 1) (Φ g i) := by
    intro f g r hfg _
    dsimp only [Φ]
    rw [map_add, map_add, (hfg ()).pow_card_succ]
    congr 1
    have hX : PowerSeries.X = (PowerSeries.X : PowerSeries k) ^ 1 := (pow_one _).symm
    rw [hX]
    refine AgreeUpTo.X_pow_mul_succ le_rfl ?_
    exact (AgreeUpTo.refl r u0).mul
      (((AgreeUpTo.refl r 1).sub ((hfg ()).pow (q - 1))).add ((hfg ()).pow (q + 1)))
  obtain ⟨F, hF0, hFfix⟩ := exists_fixedPoint Φ (fun _ => 0) h0 hstep
  set y : PowerSeries k := F ()
  have hy0 : PowerSeries.coeff 0 y = 0 := hF0 ()
  have hyEq : y = y ^ q + PowerSeries.X * (u0 * (1 - y ^ (q - 1) + y ^ (q + 1))) :=
    (congr_fun hFfix ()).symm
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 u0 := by
    conv_lhs => rw [hyEq]
    rw [map_add, coeff_pow_card, if_neg (by
      intro hdvd
      have := Nat.le_of_dvd Nat.one_pos hdvd
      omega), zero_add, PowerSeries.coeff_succ_X_mul]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add, map_sub, map_one,
      map_pow, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, hy0,
      zero_pow (by omega : q - 1 ≠ 0), zero_pow (by omega : q + 1 ≠ 0)]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  set yL : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k y
  have hyL_ne : yL ≠ 0 := by
    intro h0
    have hc1 := congr_arg (fun z : LaurentSeries k => z.coeff (1 : ℕ)) h0
    rw [HahnSeries.ofPowerSeries_apply_coeff, hy1, HahnSeries.coeff_zero] at hc1
    exact hu0 hc1
  have hyL_ord : yL.orderTop = ((1 : ℤ) : WithTop ℤ) := by
    apply le_antisymm
    · refine HahnSeries.orderTop_le_of_coeff_ne_zero ?_
      change (HahnSeries.ofPowerSeries ℤ k y).coeff (1 : ℕ) ≠ 0
      rw [HahnSeries.ofPowerSeries_apply_coeff, hy1]
      exact hu0
    · rw [le_orderTop_iff]
      intro n hn
      rcases lt_or_eq_of_le (Int.le_of_lt_add_one (by omega : n < 0 + 1)) with hneg | rfl
      · exact le_orderTop_iff.mp (orderTop_ofPowerSeries_nonneg y) n hneg
      · change (HahnSeries.ofPowerSeries ℤ k y).coeff (0 : ℕ) = 0
        rw [HahnSeries.ofPowerSeries_apply_coeff]
        exact hy0
  refine ⟨yL⁻¹, ?_, ?_⟩
  · have hmul : yL * yL⁻¹ = 1 := mul_inv_cancel₀ hyL_ne
    have hord := congr_arg HahnSeries.orderTop hmul
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_one, hyL_ord] at hord
    have hx_ne : yL⁻¹ ≠ 0 := inv_ne_zero hyL_ne
    have hx_top : (yL⁻¹).orderTop ≠ ⊤ := by
      rw [HahnSeries.orderTop_of_ne_zero hx_ne]; exact WithTop.coe_ne_top
    cases h : (yL⁻¹).orderTop with
    | top => exact absurd h hx_top
    | coe m =>
      rw [h, ← WithTop.coe_add] at hord
      have hm : (1 : ℤ) + m = 0 := WithTop.coe_injective (by simpa using hord)
      rw [WithTop.coe_lt_coe]; omega
  · set x := yL⁻¹
    set zL := HahnSeries.ofPowerSeries ℤ k (PowerSeries.X * u0)
    have hxy : yL * x = 1 := mul_inv_cancel₀ hyL_ne
    have hyL_eq : yL = yL ^ q + zL * (1 - yL ^ (q - 1) + yL ^ (q + 1)) := by
      have hmap := congr_arg (HahnSeries.ofPowerSeries ℤ k) hyEq
      simpa [yL, zL, mul_assoc] using hmap
    have hmul := congr_arg (fun t => t * x ^ (q + 1)) hyL_eq
    have h1 : yL * x ^ (q + 1) = x ^ q := by
      rw [pow_succ', ← mul_assoc, hxy, one_mul]
    have h2 : yL ^ q * x ^ (q + 1) = x := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, hxy, one_pow, one_mul]
    have h3 : yL ^ (q - 1) * x ^ (q + 1) = x ^ 2 := by
      have hqsplit : q + 1 = (q - 1) + 2 := by omega
      rw [hqsplit, pow_add, ← mul_assoc, ← mul_pow, hxy, one_pow, one_mul]
    have h4 : yL ^ (q + 1) * x ^ (q + 1) = 1 := by
      rw [← mul_pow, hxy, one_pow]
    have hrhs : (yL ^ q + zL * (1 - yL ^ (q - 1) + yL ^ (q + 1))) * x ^ (q + 1) =
        x + zL * (x * (x ^ q - x) + 1) := by
      calc (yL ^ q + zL * (1 - yL ^ (q - 1) + yL ^ (q + 1))) * x ^ (q + 1)
          = yL ^ q * x ^ (q + 1) +
            zL * (x ^ (q + 1) - yL ^ (q - 1) * x ^ (q + 1) + yL ^ (q + 1) * x ^ (q + 1)) := by ring
        _ = x + zL * (x ^ (q + 1) - x ^ 2 + 1) := by rw [h2, h3, h4]
        _ = x + zL * (x * (x ^ q - x) + 1) := by
          congr 2
          rw [pow_succ', sq]
          ring
    rw [h1, hrhs] at hmul
    exact sub_eq_of_eq_add' hmul

lemma towerP_splits_and_separable (hq : 2 < Nat.card k) {n : ℕ} (hn : 1 ≤ n) :
    ((towerP k n).map (algebraMap (Polynomial k) (LaurentSeries k))).Splits ∧
    ((towerP k n).map (algebraMap (Polynomial k) (RatFunc k))).Separable := by
  classical
  have := Fintype.ofFinite k
  set q := Nat.card k
  set e := q - 1
  have hq3 : 3 ≤ q := hq
  let φ := algebraMap (Polynomial k) (LaurentSeries k)
  let ψ := algebraMap (Polynomial k) (RatFunc k)
  have hφinj : Function.Injective φ := algebraMap_poly_laurent_injective
  let U : Word k n → Fin n → PowerSeries k :=
    fun w => Classical.choose (exists_unit_system hq hn w)
  have hU0 : ∀ w i, PowerSeries.coeff 0 (U w i) = (w i).1 :=
    fun w => (Classical.choose_spec (exists_unit_system hq hn w)).1
  have hUeq : ∀ w (i : Fin n),
      U w i ^ e =
        1 + (PowerSeries.X * U w ⟨0, by omega⟩) ^ (q - 2) *
          (if h : i.1 + 1 < n then U w ⟨i.1 + 1, h⟩ else 0) :=
    fun w => (Classical.choose_spec (exists_unit_system hq hn w)).2
  let zps : Word k n → PowerSeries k := fun w => PowerSeries.X * U w ⟨0, by omega⟩
  let zL : Word k n → LaurentSeries k := fun w => HahnSeries.ofPowerSeries ℤ k (zps w)
  have hzps_ne : ∀ w, zps w ≠ 0 := by
    intro w h0
    have hc := congr_arg (PowerSeries.coeff 1) h0
    rw [PowerSeries.coeff_succ_X_mul, hU0 w ⟨0, by omega⟩, map_zero] at hc
    exact (w ⟨0, by omega⟩).2 hc
  have hzL_ne : ∀ w, zL w ≠ 0 :=
    fun w h0 => hzps_ne w (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k) (by simpa [zL] using h0))
  have hzL_inj : Function.Injective zL := by
    intro w₁ w₂ heq
    have hzps_eq : zps w₁ = zps w₂ := HahnSeries.ofPowerSeries_injective heq
    have hU0_eq : U w₁ ⟨0, by omega⟩ = U w₂ ⟨0, by omega⟩ :=
      mul_left_cancel₀ PowerSeries.X_ne_zero hzps_eq
    have hU_all : ∀ m (hm : m < n), U w₁ ⟨m, hm⟩ = U w₂ ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _; exact hU0_eq
      | succ m ih =>
        intro hm
        have hm' : m < n := by omega
        have hprev := ih hm'
        have h1 := hUeq w₁ ⟨m, hm'⟩
        have h2 := hUeq w₂ ⟨m, hm'⟩
        simp only [hm, ↓reduceDIte] at h1 h2
        have heq' : 1 + zps w₁ ^ (q - 2) * U w₁ ⟨m + 1, hm⟩ =
            1 + zps w₁ ^ (q - 2) * U w₂ ⟨m + 1, hm⟩ := by
          dsimp only [zps]
          rw [← h1, hprev, h2, hU0_eq]
        exact mul_left_cancel₀ (pow_ne_zero (q - 2) (hzps_ne w₁)) (add_left_cancel heq')
    funext i
    apply Subtype.ext
    rw [← hU0 w₁ i, ← hU0 w₂ i, hU_all i.1 i.2]
  let rootFn : Word k n × Option k → LaurentSeries k := fun p =>
    match p.2 with
    | some a => HahnSeries.ofPowerSeries ℤ k (Classical.choose (exists_finite_branch (U p.1 ⟨0, by omega⟩) a))
    | none => Classical.choose (exists_inf_branch hq (U p.1 ⟨0, by omega⟩) (by rw [hU0]; exact (p.1 _).2))
  have hroot_eq : ∀ p : Word k n × Option k,
      let x := rootFn p
      x ^ q - x = zL p.1 * (x * (x ^ q - x) + 1) := by
    rintro ⟨w, opt⟩
    cases opt with
    | some a =>
      dsimp only [rootFn, zL, zps]
      have hspec := (Classical.choose_spec (exists_finite_branch (U w ⟨0, by omega⟩) a)).2
      have hmap := congr_arg (HahnSeries.ofPowerSeries ℤ k) hspec
      simpa only [map_sub, map_pow, map_mul, map_add, map_one] using hmap
    | none =>
      dsimp only [rootFn, zL, zps]
      exact (Classical.choose_spec (exists_inf_branch hq (U w ⟨0, by omega⟩)
        (by rw [hU0]; exact (w _).2))).2
  have hN_ne : ∀ p : Word k n × Option k,
      let x := rootFn p
      x * (x ^ q - x) + 1 ≠ 0 := by
    intro p
    dsimp only
    intro h0
    have heq := hroot_eq p
    dsimp only at heq
    rw [h0, mul_zero] at heq
    rw [heq, mul_zero, zero_add] at h0
    exact one_ne_zero h0
  have hroot_inj : Function.Injective rootFn := by
    rintro ⟨w₁, o₁⟩ ⟨w₂, o₂⟩ heq
    have hz_eq : zL w₁ = zL w₂ := by
      have h1 := hroot_eq (w₁, o₁)
      have h2 := hroot_eq (w₂, o₂)
      dsimp only at h1 h2
      rw [heq] at h1
      exact mul_right_cancel₀ (hN_ne (w₂, o₂)) (h1.symm.trans h2)
    have hw : w₁ = w₂ := hzL_inj hz_eq
    subst hw
    cases o₁ with
    | some a₁ =>
      cases o₂ with
      | some a₂ =>
        congr 1
        dsimp only [rootFn] at heq
        have hc := congr_arg (fun z : LaurentSeries k => z.coeff (0 : ℕ)) heq
        rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
          (Classical.choose_spec (exists_finite_branch (U w₁ ⟨0, by omega⟩) a₁)).1,
          (Classical.choose_spec (exists_finite_branch (U w₁ ⟨0, by omega⟩) a₂)).1] at hc
        rw [hc]
      | none =>
        exfalso
        have hge := orderTop_ofPowerSeries_nonneg
          (Classical.choose (exists_finite_branch (U w₁ ⟨0, by omega⟩) a₁))
        have hlt := (Classical.choose_spec (exists_inf_branch hq (U w₁ ⟨0, by omega⟩)
          (by rw [hU0]; exact (w₁ _).2))).1
        dsimp only [rootFn] at heq
        rw [heq] at hge
        exact not_lt_of_ge hge hlt
    | none =>
      cases o₂ with
      | some a₂ =>
        exfalso
        have hge := orderTop_ofPowerSeries_nonneg
          (Classical.choose (exists_finite_branch (U w₁ ⟨0, by omega⟩) a₂))
        have hlt := (Classical.choose_spec (exists_inf_branch hq (U w₁ ⟨0, by omega⟩)
          (by rw [hU0]; exact (w₁ _).2))).1
        dsimp only [rootFn] at heq
        rw [← heq] at hge
        exact not_lt_of_ge hge hlt
      | none => rfl
  have hT_eq : φ Polynomial.X = HahnSeries.single 1 1 := by
    dsimp only [φ]
    rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (LaurentSeries k),
      RatFunc.algebraMap_X]
    exact RatFunc.coe_X
  have hroot_zero : ∀ p : Word k n × Option k, ((towerP k n).map φ).eval (rootFn p) = 0 := by
    intro p
    set w := p.1
    set x := rootFn p
    let UL : ℕ → LaurentSeries k :=
      fun j => if h : j < n then HahnSeries.ofPowerSeries ℤ k (U w ⟨j, h⟩) else 0
    have hzL_eq : zL w = HahnSeries.single 1 (1 : k) * UL 0 := by
      dsimp only [zL, zps, UL]
      rw [dif_pos (by omega : 0 < n), map_mul, HahnSeries.ofPowerSeries_X]
    have hrec : ∀ j ≤ n,
        ((towerP k j).map φ).eval x * zL w =
          (HahnSeries.single 1 (1 : k) * (x ^ q - x)) ^ (e ^ j) * UL j := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [towerP, polyD, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, pow_zero, pow_one, hzL_eq]
        ring
      | succ j ih =>
        intro hj
        have hjlt : j < n := by omega
        have hih := ih (by omega)
        have heval : ((towerP k (j + 1)).map φ).eval x =
            (((towerP k j).map φ).eval x) ^ e -
              (HahnSeries.single 1 (1 : k) * (x ^ q - x)) ^ (e ^ (j + 1) - e) *
                (HahnSeries.single 1 (1 : k) * (x * (x ^ q - x) + 1)) ^ e := by
          change ((towerP k j ^ e -
            (Polynomial.C Polynomial.X * polyD k) ^ (e ^ (j + 1) - e) *
              (Polynomial.C Polynomial.X * polyN k) ^ e).map φ).eval x = _
          simp only [polyN, polyD, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
            Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, hT_eq]
          rfl
        have hU_step : UL j ^ e - 1 = zL w ^ (q - 2) * UL (j + 1) := by
          have hs := congr_arg (HahnSeries.ofPowerSeries ℤ k) (hUeq w ⟨j, hjlt⟩)
          dsimp only [UL, zL, zps]
          rw [dif_pos hjlt]
          by_cases hj1 : j + 1 < n
          · simp only [hj1, ↓reduceDIte, map_pow, map_add, map_one, map_mul] at hs ⊢
            exact sub_eq_of_eq_add' hs
          · simp only [hj1, ↓reduceDIte, map_pow, map_one, map_mul, mul_zero, add_zero] at hs ⊢
            rw [hs, sub_self]
        have he_le : e ≤ e ^ (j + 1) := by
          calc e = e ^ 1 := (pow_one e).symm
            _ ≤ e ^ (j + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.zero_le j))
        have hmul_ze : ((towerP k (j + 1)).map φ).eval x * zL w ^ e =
            (HahnSeries.single 1 (1 : k) * (x ^ q - x)) ^ (e ^ (j + 1)) * (UL j ^ e - 1) := by
          rw [heval, sub_mul, ← mul_pow, hih, mul_pow, ← pow_mul]
          have hpow_e : e ^ j * e = e ^ (j + 1) := by rw [pow_succ]
          rw [hpow_e]
          have hterm2 : (HahnSeries.single 1 (1 : k) * (x ^ q - x)) ^ (e ^ (j + 1) - e) *
              (HahnSeries.single 1 (1 : k) * (x * (x ^ q - x) + 1)) ^ e * zL w ^ e =
              (HahnSeries.single 1 (1 : k) * (x ^ q - x)) ^ (e ^ (j + 1)) := by
            rw [mul_assoc, ← mul_pow]
            have hinner : HahnSeries.single 1 (1 : k) * (x * (x ^ q - x) + 1) * zL w =
                HahnSeries.single 1 (1 : k) * (x ^ q - x) := by
              have hreq := hroot_eq p
              dsimp only at hreq
              calc HahnSeries.single 1 (1 : k) * (x * (x ^ q - x) + 1) * zL w
                  = HahnSeries.single 1 (1 : k) * (zL w * (x * (x ^ q - x) + 1)) := by ring
                _ = HahnSeries.single 1 (1 : k) * (x ^ q - x) := by rw [← hreq]
            rw [hinner, ← pow_add, Nat.sub_add_cancel he_le]
          rw [hterm2]
          ring
        rw [hU_step] at hmul_ze
        have hze_split : zL w ^ e = zL w * zL w ^ (q - 2) := by
          rw [← pow_succ']
          congr 1; omega
        rw [hze_split, ← mul_assoc] at hmul_ze
        have hmul_ze' : ((towerP k (j + 1)).map φ).eval x * zL w * zL w ^ (q - 2) =
            (HahnSeries.single 1 (1 : k) * (x ^ q - x)) ^ (e ^ (j + 1)) * UL (j + 1) *
              zL w ^ (q - 2) := by
          rw [hmul_ze]; ring
        exact mul_right_cancel₀ (pow_ne_zero (q - 2) (hzL_ne w)) hmul_ze'
    have hfinal := hrec n le_rfl
    have hULn : UL n = 0 := by simp [UL]
    rw [hULn, mul_zero] at hfinal
    exact mul_eq_zero.mp hfinal |>.resolve_right (hzL_ne w)
  let PnL := (towerP k n).map φ
  have hPn_ne : towerP k n ≠ 0 := towerP_ne_zero hq hn
  have hPnL_ne : PnL ≠ 0 := (Polynomial.map_ne_zero_iff hφinj).mpr hPn_ne
  have hPnL_deg : PnL.natDegree = (q + 1) * e ^ n := by
    dsimp only [PnL]
    rw [Polynomial.natDegree_map_eq_of_injective hφinj, towerP_natDegree hq n hn]
  let S : Finset (LaurentSeries k) := Finset.univ.image rootFn
  have hS_sub : S ⊆ PnL.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPnL_ne, Polynomial.IsRoot.def]
    exact hroot_zero p
  have hS_card : S.card = (q + 1) * e ^ n := by
    rw [Finset.card_image_of_injective _ hroot_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_pi, Fintype.card_option]
    have hsub_card : Fintype.card {c : k // c ≠ 0} = e := by
      have h1 := Fintype.card_subtype_compl (fun c : k => c = 0)
      have h2 : Fintype.card {c : k // c = 0} = 1 := Fintype.card_unique
      rw [h1, h2, ← Nat.card_eq_fintype_card]
    simp only [hsub_card, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_fin]
    dsimp only [q]
    ring
  have hle1 : S.card ≤ PnL.roots.toFinset.card := Finset.card_le_card hS_sub
  have hle2 : PnL.roots.toFinset.card ≤ PnL.roots.card := Multiset.toFinset_card_le _
  have hle3 : PnL.roots.card ≤ PnL.natDegree := Polynomial.card_roots' PnL
  have hcard_roots : PnL.roots.card = PnL.natDegree := by omega
  have hsplit : PnL.Splits := Polynomial.splits_iff_card_roots.mpr hcard_roots
  have hnodup : PnL.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    omega
  have hPnL_sep : PnL.Separable := by
    rw [hsplit.eq_prod_roots]
    have hprod_eq : (PnL.roots.map fun r => Polynomial.X - Polynomial.C r).prod =
        ∏ r ∈ PnL.roots.toFinset, (Polynomial.X - Polynomial.C r) := by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    rw [hprod_eq]
    have hsep_prod : (∏ r ∈ PnL.roots.toFinset, (Polynomial.X - Polynomial.C r)).Separable :=
      Polynomial.separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h => h)
    have hlc_ne : PnL.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPnL_ne
    exact hsep_prod.of_dvd ⟨Polynomial.C PnL.leadingCoeff⁻¹, by
      rw [mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul]⟩
  have hPnK_sep : ((towerP k n).map ψ).Separable := by
    rw [← Polynomial.separable_map (algebraMap (RatFunc k) (LaurentSeries k))]
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq (Polynomial k) (RatFunc k) (LaurentSeries k)]
  exact ⟨hsplit, hPnK_sep⟩

lemma exists_primitive_minpoly (a : AlgebraicClosure (RatFunc k)) :
    ∃ f : Polynomial (Polynomial k),
      f.IsPrimitive ∧ f.leadingCoeff.Monic ∧
      f.map (algebraMap (Polynomial k) (RatFunc k)) =
        Polynomial.C (algebraMap (Polynomial k) (RatFunc k) f.leadingCoeff) *
          minpoly (RatFunc k) a ∧
      0 < f.natDegree := by
  let ψ := algebraMap (Polynomial k) (RatFunc k)
  have hψinj : Function.Injective ψ := IsFractionRing.injective (Polynomial k) (RatFunc k)
  let M := minpoly (RatFunc k) a
  have hint : IsIntegral (RatFunc k) a := Algebra.IsIntegral.isIntegral a
  have hM_monic : M.Monic := minpoly.monic hint
  have hM_pos : 0 < M.natDegree := minpoly.natDegree_pos hint
  have hM_ne : M ≠ 0 := hM_monic.ne_zero
  -- Clear denominators of M
  have hsurj : ∀ i : ℕ, ∃ (num den : Polynomial k), den ≠ 0 ∧ ψ den * M.coeff i = ψ num := by
    intro i
    obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial k)) (M.coeff i)
    refine ⟨num, den.1, mem_nonZeroDivisors_iff_ne_zero.mp den.2, ?_⟩
    simpa [mul_comm] using hden
  let denFun : ℕ → Polynomial k := fun i => Classical.choose (Classical.choose_spec (hsurj i))
  have hden_ne : ∀ i, denFun i ≠ 0 :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hsurj i))).1
  let d0 : Polynomial k := ∏ i ∈ M.support, denFun i
  have hd0_ne : d0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i
  have hclear : ∀ i, ∃ c : Polynomial k, ψ c = ψ d0 * M.coeff i := by
    intro i
    by_cases hi : i ∈ M.support
    · obtain ⟨num, hspec⟩ := hsurj i
      let den := denFun i
      have hmul : ψ den * M.coeff i = ψ (Classical.choose (hsurj i)) :=
        (Classical.choose_spec (Classical.choose_spec (hsurj i))).2
      let rest : Polynomial k := ∏ j ∈ M.support.erase i, denFun j
      have hd0_eq : d0 = rest * den := by
        dsimp only [d0, rest, den]
        rw [mul_comm, Finset.mul_prod_erase _ _ hi]
      refine ⟨rest * Classical.choose (hsurj i), ?_⟩
      rw [map_mul, hd0_eq, map_mul, mul_assoc, hmul]
    · refine ⟨0, ?_⟩
      rw [Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero]
  let G0 : Polynomial (Polynomial k) :=
    ∑ i ∈ M.support, Polynomial.monomial i (Classical.choose (hclear i))
  have hG0_map : G0.map ψ = Polynomial.C (ψ d0) * M := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp only [G0]
    rw [Polynomial.finsetSum_coeff, map_sum]
    simp only [Polynomial.coeff_monomial]
    by_cases hi : i ∈ M.support
    · rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
        exact Classical.choose_spec (hclear i)
      · intro b _ hbi; rw [if_neg hbi, map_zero]
      · intro hnot; exact absurd hi hnot
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
      · intro b hb
        rw [if_neg (fun h : b = i => hi (h ▸ hb)), map_zero]
  have hG0_ne : G0 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hG0_map
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr ((map_ne_zero_iff ψ hψinj).mpr hd0_ne)) hM_ne hG0_map.symm
  classical
  let _ : NormalizedGCDMonoid (Polynomial k) := Nonempty.some inferInstance
  let F0 : Polynomial (Polynomial k) := G0.primPart
  have hF0_prim : F0.IsPrimitive := Polynomial.isPrimitive_primPart G0
  have hG0_eq : G0 = Polynomial.C G0.content * F0 := Polynomial.eq_C_content_mul_primPart G0
  have hcont_ne : G0.content ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at hG0_eq; exact hG0_ne hG0_eq
  have hF0_ne : F0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hG0_eq; exact hG0_ne hG0_eq
  have hF0_lc_ne : F0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF0_ne
  let u : k := F0.leadingCoeff.leadingCoeff
  have hu_ne : u ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF0_lc_ne
  let cU : Polynomial k := Polynomial.C u⁻¹
  let f : Polynomial (Polynomial k) := Polynomial.C cU * F0
  have hf_prim : f.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hF0_prim
    apply hF0_prim r
    rcases hr with ⟨q, hq⟩
    dsimp only [f] at hq
    refine ⟨Polynomial.C (Polynomial.C u) * q, ?_⟩
    have hcu : Polynomial.C u * cU = 1 := by
      dsimp only [cU]; rw [← map_mul, mul_inv_cancel₀ hu_ne, map_one]
    calc F0 = Polynomial.C (Polynomial.C u) * (Polynomial.C cU * F0) := by
          rw [← mul_assoc, ← Polynomial.C_mul, hcu, map_one, one_mul]
      _ = Polynomial.C (Polynomial.C u) * (Polynomial.C r * q) := by rw [hq]
      _ = Polynomial.C r * (Polynomial.C (Polynomial.C u) * q) := by ring
  have hf_lc : f.leadingCoeff = cU * F0.leadingCoeff := by
    dsimp only [f]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have hf_monic : f.leadingCoeff.Monic := by
    rw [hf_lc]
    dsimp only [Polynomial.Monic, cU]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hu_ne]
  have hf_map_const : ∃ c : RatFunc k, f.map ψ = Polynomial.C c * M := by
    refine ⟨ψ cU * (ψ G0.content)⁻¹ * ψ d0, ?_⟩
    have hcont_K : ψ G0.content ≠ 0 := (map_ne_zero_iff ψ hψinj).mpr hcont_ne
    have hF0_map : F0.map ψ = Polynomial.C ((ψ G0.content)⁻¹ * ψ d0) * M := by
      have h1 := congr_arg (Polynomial.map ψ) hG0_eq
      rw [hG0_map, Polynomial.map_mul, Polynomial.map_C] at h1
      have h2 := congr_arg (fun p => Polynomial.C (ψ G0.content)⁻¹ * p) h1
      simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcont_K, map_one, one_mul] at h2
      exact h2.symm
    dsimp only [f]
    rw [Polynomial.map_mul, Polynomial.map_C, hF0_map, ← mul_assoc, ← Polynomial.C_mul]
    congr 2; ring
  rcases hf_map_const with ⟨c, hfc⟩
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hf_monic
    exact one_ne_zero hf_monic.symm
  have hc_eq : c = ψ f.leadingCoeff := by
    have hlc := congr_arg Polynomial.leadingCoeff hfc
    rw [Polynomial.leadingCoeff_map_of_injective hψinj] at hlc
    conv_rhs at hlc =>
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hM_monic.leadingCoeff, mul_one]
    exact hlc.symm
  rw [hc_eq] at hfc
  have hf_pos : 0 < f.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hψinj f, hfc,
      Polynomial.natDegree_C_mul ((map_ne_zero_iff ψ hψinj).mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne))]
    exact hM_pos
  exact ⟨f, hf_prim, hf_monic, hfc, hf_pos⟩

lemma infinite_of_two_lt_card (hq : 2 < Nat.card k) :
    {a : AlgebraicClosure (RatFunc k) |
      ((minpoly (RatFunc k) a).map
        (algebraMap (RatFunc k) (LaurentSeries k))).Splits ∧
      ∃ f : Polynomial (Polynomial k),
        f.IsPrimitive ∧ f.leadingCoeff.Monic ∧
        f.map (algebraMap (Polynomial k) (RatFunc k)) =
          Polynomial.C (algebraMap (Polynomial k) (RatFunc k) f.leadingCoeff) *
            minpoly (RatFunc k) a ∧
        0 < f.natDegree ∧
        (Nat.card k + 1) * tDeg f = f.natDegree
    }.Infinite := by
  classical
  set q := Nat.card k
  set e := q - 1
  have he2 : 2 ≤ e := by omega
  let ψ := algebraMap (Polynomial k) (RatFunc k)
  let φ := algebraMap (Polynomial k) (LaurentSeries k)
  let ι := algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))
  have hψinj : Function.Injective ψ := IsFractionRing.injective (Polynomial k) (RatFunc k)
  have hφinj : Function.Injective φ := algebraMap_poly_laurent_injective
  intro hfin
  set N := hfin.toFinset.card + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨hPnL_split, hPnK_sep⟩ := towerP_splits_and_separable hq hN1
  let Pn := towerP k N
  let PnK := Pn.map ψ
  let PnBar := PnK.map ι
  have hPn_ne : Pn ≠ 0 := towerP_ne_zero hq hN1
  have hPnK_ne : PnK ≠ 0 := (Polynomial.map_ne_zero_iff hψinj).mpr hPn_ne
  have hPnBar_ne : PnBar ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr hPnK_ne
  have hPnBar_split : PnBar.Splits := IsAlgClosed.splits PnBar
  have hPnBar_sep : PnBar.Separable := (Polynomial.separable_map ι).mpr hPnK_sep
  have hPnBar_card : PnBar.roots.toFinset.card = (q + 1) * e ^ N := by
    rw [Multiset.toFinset_card_eq_card_iff_nodup.mpr (Polynomial.nodup_roots hPnBar_sep),
      ← hPnBar_split.natDegree_eq_card_roots]
    dsimp only [PnBar, PnK, Pn]
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective,
      Polynomial.natDegree_map_eq_of_injective hψinj, towerP_natDegree hq N hN1]
  have hsub : PnBar.roots.toFinset ⊆ hfin.toFinset := by
    intro a ha
    rw [Set.Finite.mem_toFinset]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPnBar_ne, Polynomial.IsRoot.def] at ha
    have haeval : Polynomial.aeval a PnK = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact ha
    have hmin_dvd : minpoly (RatFunc k) a ∣ PnK := minpoly.dvd (RatFunc k) a haeval
    have hmin_split : ((minpoly (RatFunc k) a).map (algebraMap (RatFunc k) (LaurentSeries k))).Splits := by
      have hdvdL : (minpoly (RatFunc k) a).map (algebraMap (RatFunc k) (LaurentSeries k)) ∣
          Pn.map φ := by
        have h1 : Pn.map φ = PnK.map (algebraMap (RatFunc k) (LaurentSeries k)) := by
          dsimp only [PnK]
          rw [Polynomial.map_map,
            ← IsScalarTower.algebraMap_eq (Polynomial k) (RatFunc k) (LaurentSeries k)]
        rw [h1]
        exact Polynomial.map_dvd _ hmin_dvd
      exact hPnL_split.of_dvd ((Polynomial.map_ne_zero_iff hφinj).mpr hPn_ne) hdvdL
    obtain ⟨f, hf_prim, hf_monic, hf_map, hf_pos⟩ := exists_primitive_minpoly a
    refine ⟨hmin_split, f, hf_prim, hf_monic, hf_map, hf_pos, ?_⟩
    have hfK_dvd : f.map ψ ∣ PnK := by
      rw [hf_map]
      rcases hmin_dvd with ⟨r, hr⟩
      have hflc_ne : ψ f.leadingCoeff ≠ 0 := by
        have : f.leadingCoeff ≠ 0 := hf_monic.ne_zero
        exact (map_ne_zero_iff ψ hψinj).mpr this
      refine ⟨Polynomial.C (ψ f.leadingCoeff)⁻¹ * r, ?_⟩
      calc PnK = minpoly (RatFunc k) a * r := hr
        _ = Polynomial.C (ψ f.leadingCoeff) * minpoly (RatFunc k) a *
            (Polynomial.C (ψ f.leadingCoeff)⁻¹ * r) := by
          rw [mul_comm (Polynomial.C (ψ f.leadingCoeff)), mul_assoc, ← mul_assoc (Polynomial.C (ψ f.leadingCoeff)),
            ← Polynomial.C_mul, mul_inv_cancel₀ hflc_ne, map_one, one_mul]
    have hf_dvd : f ∣ Pn :=
      (hf_prim.dvd_iff_fraction_map_dvd_fraction_map (RatFunc k)).mpr hfK_dvd
    rcases hf_dvd with ⟨h, hPeq⟩
    have hf_ne : f ≠ 0 := by intro h0; simp [h0] at hf_pos
    have hh_ne : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hPeq; exact hPn_ne hPeq
    have hno_Pn : ∀ c : k, (Pn.map φ).eval (HahnSeries.C c) ≠ 0 := by
      intro c
      have h1 : (Pn.map φ).eval (HahnSeries.C c) = φ (Pn.eval (Polynomial.C c)) := by
        have hC : φ (Polynomial.C c) = HahnSeries.C c := by
          rw [algebraMap_poly_laurent_eq, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
        rw [← hC, Polynomial.eval_map]
        exact (Polynomial.hom_eval₂ Pn (RingHom.id _) φ (Polynomial.C c)).symm
      rw [h1]
      exact (map_ne_zero_iff φ hφinj).mpr (towerP_eval_const_ne_zero hq c N hN1)
    have hPmap : Pn.map φ = f.map φ * h.map φ := by rw [hPeq, Polynomial.map_mul]
    have hf_split : (f.map φ).Splits :=
      hPnL_split.of_dvd ((Polynomial.map_ne_zero_iff hφinj).mpr hPn_ne) ⟨h.map φ, hPmap⟩
    have hh_split : (h.map φ).Splits :=
      hPnL_split.of_dvd ((Polynomial.map_ne_zero_iff hφinj).mpr hPn_ne) ⟨f.map φ, by rw [hPmap, mul_comm]⟩
    have hf_no : ∀ c : k, (f.map φ).eval (HahnSeries.C c) ≠ 0 := by
      intro c h0
      apply hno_Pn c
      rw [hPmap, Polynomial.eval_mul, h0, zero_mul]
    have hh_no : ∀ c : k, (h.map φ).eval (HahnSeries.C c) ≠ 0 := by
      intro c h0
      apply hno_Pn c
      rw [hPmap, Polynomial.eval_mul, h0, mul_zero]
    have hf_le : f.natDegree ≤ (q + 1) * tDeg f :=
      deg_le_mul_tDeg_of_no_const_root f hf_ne hf_split hf_no
    have hh_le : h.natDegree ≤ (q + 1) * tDeg h :=
      deg_le_mul_tDeg_of_no_const_root h hh_ne hh_split hh_no
    have hdeg_sum : (q + 1) * e ^ N = f.natDegree + h.natDegree := by
      rw [← towerP_natDegree hq N hN1, ← Polynomial.natDegree_mul hf_ne hh_ne, ← hPeq]
    have htDeg_sum : tDeg f + tDeg h ≤ e ^ N := by
      rw [← tDeg_mul hf_ne hh_ne, ← hPeq]
      exact towerP_tDeg_le hq N
    nlinarith
  have hcard_le : (q + 1) * e ^ N ≤ hfin.toFinset.card := by
    rw [← hPnBar_card]
    exact Finset.card_le_card hsub
  have hpow_ge : N ≤ e ^ N := by
    calc N ≤ 2 ^ N := le_of_lt (Nat.lt_two_pow_self (n := N))
      _ ≤ e ^ N := Nat.pow_le_pow_left he2 N
  have hbig : N ≤ (q + 1) * e ^ N := by nlinarith
  omega

end SplittingTower

theorem main_proof :
    ∀ (k : Type*) [Field k] [Finite k],
      {a : AlgebraicClosure (RatFunc k) |
        ((minpoly (RatFunc k) a).map
          (algebraMap (RatFunc k) (LaurentSeries k))).Splits ∧
        ∃ f : Polynomial (Polynomial k),
          f.IsPrimitive ∧ f.leadingCoeff.Monic ∧
          f.map (algebraMap (Polynomial k) (RatFunc k)) =
            Polynomial.C (algebraMap (Polynomial k) (RatFunc k) f.leadingCoeff) *
              minpoly (RatFunc k) a ∧
          0 < f.natDegree ∧
          (Nat.card k + 1) * (f.support.sup fun i => (f.coeff i).natDegree) = f.natDegree
      }.Infinite ↔ 2 < Nat.card k := by
  intro k _ _
  constructor
  · intro hinf
    by_contra hle
    have hq2 : 2 ≤ Nat.card k := two_le_card
    have hk2 : Nat.card k = 2 := by omega
    exact hinf (finite_of_card_two hk2)
  · intro hgt
    exact infinite_of_two_lt_card hgt

end TAdicProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_05205.main :=
  TAdicProof.main_proof
