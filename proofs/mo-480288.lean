import OMAStatements.S_mo_480288

namespace OMA.MO480288

open Finset
open scoped BigOperators

theorem rpow_finset_product {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ f i)
    (σ : ℝ) : (∏ i ∈ s, f i) ^ σ = ∏ i ∈ s, f i ^ σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      have hi : 0 ≤ f i := h i (mem_insert_self _ _)
      have hs : ∀ j ∈ s, 0 ≤ f j := fun j hj => h j (mem_insert_of_mem hj)
      rw [prod_insert his, prod_insert his, Real.mul_rpow hi (prod_nonneg hs), ih hs]

theorem factorization_product_of_support_subset {P : Finset ℕ} {n : ℕ}
    (hn : n ≠ 0) (hP : n.primeFactors ⊆ P) : ∏ p ∈ P, p ^ n.factorization p = n := by
  have he : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := Nat.prod_factorization_pow_eq_self hn
  calc
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      symm
      apply prod_subset hP
      intro p _ hp
      have hd : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
      simp [hd]
    _ = n := he

theorem weight_eq_factorization_product {P : Finset ℕ} {n : ℕ}
    (hn : n ≠ 0) (hP : n.primeFactors ⊆ P) (σ : ℝ) :
    (n : ℝ) ^ σ = ∏ p : P, ((p.val : ℝ) ^ σ) ^ n.factorization p.val := by
  have he : (∏ p ∈ P, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast factorization_product_of_support_subset hn hP
  rw [← he, rpow_finset_product P _ (by intro p hp; positivity),
    Finset.prod_coe_sort P (fun p : ℕ => ((p : ℝ) ^ σ) ^ n.factorization p)]
  apply prod_congr rfl
  intro p hp
  calc
    _ = (p : ℝ) ^ ((n.factorization p : ℝ) * σ) := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ = (p : ℝ) ^ (σ * (n.factorization p : ℝ)) := by rw [mul_comm]
    _ = _ := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]

private theorem finite_geometric_bound {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) (N : ℕ) :
    ∑ j : Fin (N + 1), r ^ j.val ≤ (1 - r)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range, ← tsum_geometric_of_lt_one h₀ h₁]
  exact (summable_geometric_of_lt_one h₀ h₁).sum_le_tsum _ (fun n _ => pow_nonneg h₀ n)

/-- Rankin's finite bound for a set whose prime factors lie in a fixed finite set. -/
theorem rankin_card_bound (Q P : Finset ℕ) (N : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hQ : ∀ n ∈ Q, 0 < n ∧ n ≤ N ∧ n.primeFactors ⊆ P) :
    (Q.card : ℝ) ≤ (N : ℝ) ^ σ * ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  classical
  let E := P → Fin (N + 1)
  let f (n : Q) (p : P) : Fin (N + 1) := ⟨n.val.factorization p.val, by
    have hp := hprime p.val p.property
    have hn := (hQ n.val n.property).2.1
    have hb : n.val ≤ p.val ^ N := hn.trans ((Nat.le_of_lt N.lt_two_pow_self).trans (Nat.pow_le_pow_left hp.two_le N))
    exact Nat.lt_succ_of_le (Nat.factorization_le_of_le_pow hb)⟩
  let W (e : E) := ∏ p : P, ((p.val : ℝ) ^ (-σ)) ^ (e p).val
  have hf : Function.Injective f := by
    intro x y hxy
    have hx := hQ x.val x.property
    have hy := hQ y.val y.property
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq hx.1.ne' hy.1.ne'
    intro p
    by_cases hp : p ∈ P
    · exact congrArg Fin.val (congrFun hxy ⟨p, hp⟩)
    · have hz₁ : x.val.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
        simpa only [Nat.support_factorization] using fun h => hp (hx.2.2 h))
      have hz₂ : y.val.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
        simpa only [Nat.support_factorization] using fun h => hp (hy.2.2 h))
      rw [hz₁, hz₂]
  have hmap (n : Q) : W (f n) = (n.val : ℝ) ^ (-σ) :=
    (weight_eq_factorization_product (hQ n.val n.property).1.ne' (hQ n.val n.property).2.2 _).symm
  have hsum : (∑ n ∈ Q, (n : ℝ) ^ (-σ)) ≤ ∑ e : E, W e := by
    calc
      _ = ∑ n : Q, (n.val : ℝ) ^ (-σ) := (sum_coe_sort Q _).symm
      _ = ∑ n : Q, W (f n) := sum_congr rfl (fun n _ => (hmap n).symm)
      _ = ∑ e ∈ univ.image f, W e := (sum_image (fun _ _ _ _ h => hf h)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => by dsimp [W]; positivity)
  have hproducts : (∑ e : E, W e) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    change (∑ e : P → Fin (N + 1), ∏ p : P, ((p.val : ℝ) ^ (-σ)) ^ (e p).val) ≤ _
    rw [← Fintype.prod_sum (fun (p : P) (e : Fin (N + 1)) => ((p.val : ℝ) ^ (-σ)) ^ e.val),
      ← Finset.prod_coe_sort P (fun p : ℕ => (1 - (p : ℝ) ^ (-σ))⁻¹)]
    apply prod_le_prod
    · intro p hp
      positivity
    · intro p hp
      have hp₁ : (1 : ℝ) < p.val := by exact_mod_cast (hprime p.val p.property).one_lt
      exact finite_geometric_bound (Real.rpow_nonneg (by positivity) _) (Real.rpow_lt_one_of_one_lt_of_neg hp₁ (by linarith)) N
  calc
    (Q.card : ℝ) = ∑ n ∈ Q, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ Q, (N : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by
      apply sum_le_sum
      intro n hn
      have h := hQ n hn
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast h.1) _), one_mul]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h.2.1) hσ.le
    _ = (N : ℝ) ^ σ * (∑ n ∈ Q, (n : ℝ) ^ (-σ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.trans hproducts) (by positivity)

end OMA.MO480288

namespace OMA.MO480288

open Finset

noncomputable def primesThrough (y : ℝ) : Finset ℕ :=
  (range (⌊y⌋₊ + 1)).filter Nat.Prime

theorem mem_primesThrough {y : ℝ} (hy : 0 ≤ y) {p : ℕ} :
    p ∈ primesThrough y ↔ p.Prime ∧ (p : ℝ) ≤ y := by
  rw [primesThrough, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hy, and_comm]

private theorem prime_weight_sum {y σ : ℝ} (hy : 1 ≤ y) (hσ : 0 < σ) (hσ₁ : σ < 1) :
    (∑ p ∈ primesThrough y, (p : ℝ) ^ (-σ)) ≤
      (2 : ℝ) ^ (1 - σ) / (1 - σ) * y ^ (1 - σ) := by
  let M := ⌊y⌋₊
  have hy₀ : 0 ≤ y := by linarith
  have hM : (M : ℝ) ≤ y := Nat.floor_le hy₀
  have hsub : primesThrough y ⊆ (range M).image (fun i : ℕ => i + 2) := by
    intro p hp
    have hp' := (mem_primesThrough hy₀).mp hp
    have hp₂ := hp'.1.two_le
    have hpM : p ≤ M := Nat.le_floor hp'.2
    exact mem_image.mpr ⟨p - 2, mem_range.mpr (by omega), by omega⟩
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Icc 1 (1 + (M : ℝ))) := by
    intro u hu v hv huv
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) huv (by linarith)
  have he : 0 < 1 - σ := by linarith
  calc
    _ ≤ ∑ p ∈ (range M).image (fun i : ℕ => i + 2), (p : ℝ) ^ (-σ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ = ∑ i ∈ range M, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-σ) := by
      rw [sum_image (fun i _ j _ hij => Nat.add_right_cancel hij)]
      apply sum_congr rfl
      intro i _
      push_cast
      congr 1
      ring
    _ ≤ ∫ x in (1 : ℝ)..1 + (M : ℝ), x ^ (-σ) := hanti.sum_le_integral
    _ = ((1 + (M : ℝ)) ^ (1 - σ) - 1) / (1 - σ) := by
      rw [integral_rpow (Or.inl (show -1 < -σ by linarith))]
      simp [sub_eq_add_neg, add_comm]
    _ ≤ ((2 * y) ^ (1 - σ)) / (1 - σ) := by
      apply div_le_div_of_nonneg_right _ he.le
      have hm : 1 + (M : ℝ) ≤ 2 * y := by linarith
      have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + (M : ℝ)) hm he.le
      linarith
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hy₀, div_mul_eq_mul_div]

theorem smooth_euler_bound {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      (∏ p ∈ primesThrough y, (1 - (p : ℝ) ^ (-σ))⁻¹) ≤
        Real.exp (C * y ^ (1 - σ)) := by
  let q : ℝ := (2 : ℝ) ^ (-σ)
  let K := (1 - q)⁻¹
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK : 0 < K := inv_pos.mpr (sub_pos.mpr hq)
  refine ⟨K * ((2 : ℝ) ^ (1 - σ) / (1 - σ)), by positivity, ?_⟩
  intro y hy
  have hy₀ : 0 ≤ y := by linarith
  have hterm (p : ℕ) (hp : p ∈ primesThrough y) :
      0 ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ ∧
      (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (K * (p : ℝ) ^ (-σ)) := by
    let z := (p : ℝ) ^ (-σ)
    have hp₂ : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast ((mem_primesThrough hy₀).mp hp).1.two_le
    have hz : z ≤ q := Real.rpow_le_rpow_of_nonpos (by norm_num) hp₂ (by linarith)
    have hz₀ : 0 ≤ z := by dsimp [z]; positivity
    have hz₁ : 0 < 1 - z := by linarith
    have hinv : (1 - z)⁻¹ ≤ K := inv_le_inv₀ hz₁ (by linarith [show q < 1 from hq]) |>.2 (by linarith)
    refine ⟨(inv_pos.mpr hz₁).le, ?_⟩
    calc
      (1 - z)⁻¹ = 1 + z * (1 - z)⁻¹ := by field_simp; ring
      _ ≤ 1 + z * K := add_le_add_right (mul_le_mul_of_nonneg_left hinv hz₀) 1
      _ ≤ Real.exp (K * z) := by simpa only [mul_comm z K, add_comm 1 (K * z)] using Real.add_one_le_exp (K * z)
  calc
    _ ≤ ∏ p ∈ primesThrough y, Real.exp (K * (p : ℝ) ^ (-σ)) :=
      prod_le_prod (fun p hp => (hterm p hp).1) (fun p hp => (hterm p hp).2)
    _ = Real.exp (K * ∑ p ∈ primesThrough y, (p : ℝ) ^ (-σ)) := by
      rw [mul_sum, Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (prime_weight_sum hy hσ hσ₁) hK.le

end OMA.MO480288

namespace OMA.MO480288

open Finset
open OMA.S_mo_480288 (IsSmooth coveredProportion)

noncomputable def smoothCenters (x : ℕ) (y : ℝ) : Finset ℕ :=
  open Classical in (Icc 1 (3 * x)).filter (IsSmooth y)

private theorem mem_interval_of_near {m n : ℕ} {w : ℝ}
    (h : |(m : ℝ) - n| ≤ w) : n ∈ Icc (m - ⌊w⌋₊) (m + ⌊w⌋₊) := by
  have ha := abs_le.mp h
  rw [mem_Icc]
  rcases le_total m n with hmn | hnm
  · have he : (n - m : ℕ) ≤ ⌊w⌋₊ := Nat.le_floor (by
      rw [Nat.cast_sub hmn]
      linarith [ha.1])
    omega
  · have he : (m - n : ℕ) ≤ ⌊w⌋₊ := Nat.le_floor (by
      rw [Nat.cast_sub hnm]
      linarith [ha.2])
    omega

theorem coverage_le {x : ℕ} (hx : 1 ≤ x) (y : ℝ) :
    coveredProportion x y ≤
      ((smoothCenters x y).card : ℝ) * ((3 : ℝ) * (x : ℝ) ^ (99 / 100 : ℝ)) / x := by
  classical
  let w := (x : ℝ) ^ (99 / 100 : ℝ)
  let A : Finset ℕ := (Ioc x (2 * x)).filter fun (n : ℕ) => ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - n| ≤ w
  let B (m : ℕ) := Icc (m - ⌊w⌋₊) (m + ⌊w⌋₊)
  have hx₁ : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := by linarith
  have hw₁ : 1 ≤ w := by
    dsimp [w]
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hx₁
      (by norm_num : (0 : ℝ) ≤ 99 / 100)
  have hwx : w ≤ (x : ℝ) := by
    dsimp [w]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
      (by norm_num : (99 / 100 : ℝ) ≤ 1)
  have hsub : A ⊆ (smoothCenters x y).biUnion B := by
    intro n hn
    obtain ⟨hn, m, hsm, hnear⟩ := mem_filter.mp hn
    have hn₂ : (n : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (show n ≤ 2 * x from (mem_Ioc.mp hn).2)
    have hm₃ : (m : ℝ) ≤ 3 * (x : ℝ) := by linarith [(abs_le.mp hnear).2]
    have hm : m ∈ smoothCenters x y := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hsm.1, by exact_mod_cast hm₃⟩, hsm⟩
    exact mem_biUnion.mpr ⟨m, hm, mem_interval_of_near hnear⟩
  have hcard : A.card ≤ (smoothCenters x y).card * (2 * ⌊w⌋₊ + 1) := by
    refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ ?_)
    intro m _
    dsimp [B]
    rw [Nat.card_Icc]
    omega
  have hwfloor := Nat.floor_le (show 0 ≤ w by linarith)
  have hA : coveredProportion x y = (A.card : ℝ) / x := by
    let I : Finset ℝ := (Ioc x (2 * x) : Finset ℕ)
    let g : ℕ ↪ ℝ := ⟨fun n => (n : ℝ), Nat.cast_injective⟩
    have hI (r : ℝ) : r ∈ I ↔ ∃ n ∈ (Ioc x (2 * x) : Finset ℕ), (n : ℝ) = r := by
      change r ∈ (Ioc x (2 * x)).sup (fun n : ℕ => ({(n : ℝ)} : Finset ℝ)) ↔ _
      simp only [mem_sup, mem_singleton]
      exact exists_congr (fun n => and_congr_right (fun _ => eq_comm))
    have hmap : I.filter (fun r => ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - r| ≤ w) = A.map g := by
      ext r
      rw [mem_filter, hI, mem_map]
      constructor
      · rintro ⟨⟨n, hn, rfl⟩, ht⟩
        exact ⟨n, mem_filter.mpr ⟨hn, ht⟩, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        obtain ⟨hn, ht⟩ := mem_filter.mp hn
        exact ⟨⟨n, hn, rfl⟩, ht⟩
    unfold coveredProportion
    change (((I.filter fun r => ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - r| ≤ w).card : ℝ) / x) = _
    rw [hmap, card_map]
  rw [hA]
  apply div_le_div_of_nonneg_right _ hx₀.le
  calc
    (A.card : ℝ) ≤ (smoothCenters x y).card * (2 * (⌊w⌋₊ : ℕ) + 1) := by
      exact_mod_cast hcard
    _ ≤ (smoothCenters x y).card * (3 * w) := by
      gcongr
      linarith

theorem coverage_nonneg (x : ℕ) (y : ℝ) : 0 ≤ coveredProportion x y := by
  unfold coveredProportion
  positivity

end OMA.MO480288

namespace OMA.MO480288

open Finset Filter
open OMA.S_mo_480288 (coveredProportion)

private theorem logNat_atTop : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem smooth_count_eventually {a σ ρ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (hb : a * (1 - σ) < 1) (hσρ : σ < ρ) :
    ∀ᶠ x : ℕ in atTop,
      ((smoothCenters x (Real.log x ^ a)).card : ℝ) ≤ (3 : ℝ) ^ σ * (x : ℝ) ^ ρ := by
  classical
  obtain ⟨C, _, hEuler⟩ := smooth_euler_bound hσ hσ₁
  let b := a * (1 - σ)
  have hδ : 0 < ρ - σ := sub_pos.mpr hσρ
  have hb₀ : 0 < 1 - b := sub_pos.mpr hb
  have hlim : Tendsto (fun x : ℕ => C * (Real.log x) ^ (-(1 - b))) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop hb₀).comp logNat_atTop).const_mul C
  filter_upwards [logNat_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    hlim.eventually (eventually_lt_nhds hδ)] with x hl hsmall
  have hl₀ : 0 < Real.log (x : ℝ) := by linarith
  have hx₀ : 0 < (x : ℝ) := by
    by_contra! hnx
    have hx : x = 0 := by exact_mod_cast le_antisymm hnx (Nat.cast_nonneg x)
    simp [hx] at hl₀
  let y := Real.log (x : ℝ) ^ a
  have hy : 1 ≤ y := by
    dsimp [y]
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hl.le ha.le
  have hy₀ : 0 ≤ y := by linarith
  have hsmall' : C * (Real.log (x : ℝ)) ^ b < (ρ - σ) * Real.log (x : ℝ) := by
    change C * (Real.log (x : ℝ)) ^ (-(1 - b)) < ρ - σ at hsmall
    rw [show -(1 - b) = b - 1 by ring, Real.rpow_sub hl₀, Real.rpow_one, ← mul_div_assoc] at hsmall
    exact (div_lt_iff₀ hl₀).mp hsmall
  have hfactor : (∏ p ∈ primesThrough y, (1 - (p : ℝ) ^ (-σ))⁻¹) ≤ (x : ℝ) ^ (ρ - σ) := by
    refine (hEuler y hy).trans ?_
    rw [show y ^ (1 - σ) = Real.log (x : ℝ) ^ b from
      (Real.rpow_mul hl₀.le a (1 - σ)).symm, Real.rpow_def_of_pos hx₀]
    apply Real.exp_le_exp.mpr
    simpa only [mul_comm (Real.log (x : ℝ)) (ρ - σ)] using hsmall'.le
  have hcount := rankin_card_bound (smoothCenters x y) (primesThrough y) (3 * x) hσ
    (fun p hp => ((mem_primesThrough hy₀).mp hp).1) (by
      intro n hn
      change n ∈ (Icc 1 (3 * x)).filter _ at hn
      obtain ⟨hnr, hns⟩ := mem_filter.mp hn
      refine ⟨hns.1, (mem_Icc.mp hnr).2, ?_⟩
      intro p hp
      obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      exact (mem_primesThrough hy₀).mpr ⟨hpp, hns.2 p hpp hpd⟩)
  change ((smoothCenters x y).card : ℝ) ≤ _
  calc
    _ ≤ ((3 * x : ℕ) : ℝ) ^ σ * ∏ p ∈ primesThrough y, (1 - (p : ℝ) ^ (-σ))⁻¹ := hcount
    _ ≤ ((3 * x : ℕ) : ℝ) ^ σ * (x : ℝ) ^ (ρ - σ) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = _ := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hx₀.le, mul_assoc, ← Real.rpow_add hx₀]
      congr 2
      ring

private theorem coverage_tendsto (a : ℝ) (ha : 1 < a) (ha' : a < 100 / 99) :
    Tendsto (fun x : ℕ => coveredProportion x (Real.log x ^ a)) atTop (nhds 0) := by
  let σ : ℝ := (1 - 1 / a + 1 / 100) / 2
  let ρ : ℝ := (σ + 1 / 100) / 2
  have ha₀ : 0 < a := by linarith
  have hInv₁ : 1 / a < 1 := (div_lt_iff₀ ha₀).mpr (by linarith)
  have hInv₂ : (99 / 100 : ℝ) < 1 / a := (lt_div_iff₀ ha₀).mpr (by linarith)
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hσ' : σ < 1 / 100 := by dsimp [σ]; linarith
  have hb : a * (1 - σ) < 1 := by
    have h : 1 - σ < 1 / a := by dsimp [σ]; linarith
    simpa only [mul_comm (1 - σ) a] using (lt_div_iff₀ ha₀).mp h
  have hσρ : σ < ρ := by dsimp [ρ]; linarith
  have hρ : ρ < 1 / 100 := by dsimp [ρ]; linarith
  let D : ℝ := 3 * (3 : ℝ) ^ σ
  have hlim : Tendsto (fun x : ℕ => D * (x : ℝ) ^ (-(1 / 100 - ρ))) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hρ)).comp tendsto_natCast_atTop_atTop).const_mul D
  refine squeeze_zero' (Eventually.of_forall fun x => coverage_nonneg x _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    smooth_count_eventually ha₀ hσ (by linarith) hb hσρ] with x hx hcount
  have hx₀ : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  let y := Real.log (x : ℝ) ^ a
  change coveredProportion x y ≤ _
  calc
    _ ≤ ((smoothCenters x y).card : ℝ) * (3 * (x : ℝ) ^ (99 / 100 : ℝ)) / x := coverage_le hx y
    _ ≤ ((3 : ℝ) ^ σ * (x : ℝ) ^ ρ) * (3 * (x : ℝ) ^ (99 / 100 : ℝ)) / x :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (by positivity)) hx₀.le
    _ = D * (((x : ℝ) ^ ρ * (x : ℝ) ^ (99 / 100 : ℝ)) / x) := by
      dsimp [D]
      ring
    _ = _ := by
      rw [← Real.rpow_add hx₀, ← Real.rpow_sub_one hx₀.ne']
      congr 2
      ring

private theorem choice_bounds {ε a : ℝ} (hε : 0 < ε) (hea : 1 + ε < a) :
    ∀ᶠ x : ℕ in atTop,
      Real.log x ^ (1 + ε) < Real.log x ^ a ∧
      Real.log x ^ a < Real.exp (Real.log x ^ (2 / 3 : ℝ)) := by
  have ha : 0 < a := by linarith
  have hc : 0 < (1 : ℝ) / (2 * a) := by positivity
  have hbound := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).def hc
  filter_upwards [logNat_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    logNat_atTop.eventually hbound] with x hl hb
  have hl₀ : 0 < Real.log (x : ℝ) := by linarith
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hl hea, ?_⟩
  rw [Real.rpow_def_of_pos hl₀]
  apply Real.exp_lt_exp.mpr
  change ‖Real.log (Real.log (x : ℝ))‖ ≤ (1 / (2 * a)) * ‖Real.log (x : ℝ) ^ (2 / 3 : ℝ)‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos hl),
    abs_of_pos (Real.rpow_pos_of_pos hl₀ _)] at hb
  rw [div_mul_eq_mul_div] at hb
  have hh := (le_div_iff₀ (show 0 < 2 * a by positivity)).mp (by simpa only [one_mul] using hb)
  nlinarith [Real.rpow_pos_of_pos hl₀ (2 / 3 : ℝ)]

end OMA.MO480288

open Filter
open OMA.S_mo_480288 (coveredProportion)
open OMA.MO480288 in
theorem OMA.solution : type_of% @OMA.S_mo_480288.main := by
  refine ⟨coverage_tendsto, ?_⟩
  intro ε hε hε'
  let a : ℝ := (1 + ε + 100 / 99) / 2
  have hea : 1 + ε < a := by dsimp [a]; linarith
  have ha : 1 < a := by linarith
  have ha' : a < 100 / 99 := by dsimp [a]; linarith
  exact ⟨fun x => Real.log x ^ a, choice_bounds hε hea, coverage_tendsto a ha ha'⟩

