import OMAStatements.S_mo_55535
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_55535 MeasureTheory Filter Topology Finset

namespace OMA.X55535

/-- Lower bound for `f` from a uniform gap of the residues away from the rounding boundary. -/
theorem f_lower (n : ℕ) (hn : 2 ≤ n) (a b g : ℝ)
    (hg0 : 0 ≤ g) (hg : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ z : ℤ, g ≤ |(k : ℝ) * a + b - 1 / 2 - z|) :
    4 * g / n ≤ f n a b := by
  have hne : (pairs n).Nonempty := ⟨(1, 2), by simp [pairs]; omega⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- residue bounds
  have he : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      g - 1 / 2 ≤ (k : ℝ) * a + b - round ((k : ℝ) * a + b) ∧
      (k : ℝ) * a + b - round ((k : ℝ) * a + b) ≤ 1 / 2 - g := by
    intro k hk1 hkn
    have h1 := hg k hk1 hkn (round ((k : ℝ) * a + b) - 1)
    have h2 := hg k hk1 hkn (round ((k : ℝ) * a + b))
    have r1 := round_le_add_half ((k : ℝ) * a + b)
    have r2 := sub_half_lt_round ((k : ℝ) * a + b)
    push_cast at h1
    constructor
    · rcases le_abs'.1 h1 with h | h <;> linarith
    · rcases le_abs'.1 h2 with h | h <;> linarith
  have key : ∀ p ∈ pairs n, a + 2 * g / n ≤ OMA.S_mo_55535.upper a b p ∧ OMA.S_mo_55535.lower a b p ≤ a - 2 * g / n := by
    rintro ⟨i, j⟩ hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hi1, hin⟩, hj1, hjn⟩, hij⟩ := hp
    obtain ⟨ei1, ei2⟩ := he i hi1 hin
    obtain ⟨ej1, ej2⟩ := he j hj1 hjn
    have hd : (0 : ℝ) < (j : ℝ) - i := by
      have : (i : ℝ) < j := by exact_mod_cast hij
      linarith
    have hdn : (j : ℝ) - i ≤ n := by
      have : (j : ℝ) ≤ n := by exact_mod_cast hjn
      have : (0 : ℝ) ≤ i := by positivity
      linarith
    have hgn : 2 * g / n ≤ 2 * g / ((j : ℝ) - i) :=
      div_le_div_of_nonneg_left (by linarith) hd hdn
    simp only [OMA.S_mo_55535.upper, OMA.S_mo_55535.lower]
    push_cast
    constructor
    · rw [le_div_iff₀ hd]
      have : 2 * g / ((j : ℝ) - i) * ((j : ℝ) - i) = 2 * g := div_mul_cancel₀ _ hd.ne'
      nlinarith
    · rw [div_le_iff₀ hd]
      have : 2 * g / ((j : ℝ) - i) * ((j : ℝ) - i) = 2 * g := div_mul_cancel₀ _ hd.ne'
      nlinarith
  unfold f
  rw [dif_pos hne]
  have hinf : a + 2 * g / n ≤ (pairs n).inf' hne (OMA.S_mo_55535.upper a b) :=
    Finset.le_inf' _ _ (fun p hp => (key p hp).1)
  have hsup : (pairs n).sup' hne (OMA.S_mo_55535.lower a b) ≤ a - 2 * g / n :=
    Finset.sup'_le _ _ (fun p hp => (key p hp).2)
  have : 4 * g / n = 2 * g / n + 2 * g / n := by ring
  linarith

/-- Clustering: residues of `k a + c` stay away from the integers. -/
theorem cluster (a c : ℝ) (q : ℕ) (hq : 1 ≤ q) (P : ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hP : |(q : ℝ) * a - P| < 1 / (8 * m * q))
    (hc : 1 / 4 < |(q : ℝ) * c - round ((q : ℝ) * c)|) :
    ∀ k : ℕ, k ≤ q * m → ∀ z : ℤ, 1 / (8 * q) ≤ |(k : ℝ) * a + c - z| := by
  intro k hk z
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hkr : (k : ℝ) ≤ q * m := by exact_mod_cast hk
  have h1 : 1 / 4 < |(q : ℝ) * c - ((q * z - k * P : ℤ) : ℝ)| :=
    lt_of_lt_of_le hc (round_le _ _)
  have h2 : |(k : ℝ) * ((q : ℝ) * a - P)| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k)]
    have : (k : ℝ) * (1 / (8 * m * q)) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    have := mul_le_mul_of_nonneg_left hP.le (by positivity : (0 : ℝ) ≤ k)
    linarith
  have hid : (q : ℝ) * ((k : ℝ) * a + c - z) =
      ((q : ℝ) * c - ((q * z - k * P : ℤ) : ℝ)) + (k : ℝ) * ((q : ℝ) * a - P) := by
    push_cast; ring
  have h3 : 1 / 8 ≤ |(q : ℝ) * ((k : ℝ) * a + c - z)| := by
    rw [hid]
    have h4 := abs_sub_abs_le_abs_sub ((q : ℝ) * c - ((q * z - k * P : ℤ) : ℝ))
      (-((k : ℝ) * ((q : ℝ) * a - P)))
    rw [abs_neg, sub_neg_eq_add] at h4
    linarith
  rw [abs_mul, abs_of_pos hqpos] at h3
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem totient_div_sum (X : ℕ) :
    ∑ q ∈ Ioc 0 X, Nat.totient q * (X / q) = ∑ n ∈ Ioc 0 X, n := by
  have h1 : ∑ n ∈ Ioc 0 X, n = ∑ n ∈ Ioc 0 X, ∑ d ∈ n.divisors, Nat.totient d :=
    sum_congr rfl (fun n _ => (Nat.sum_totient n).symm)
  rw [h1]
  rw [Finset.sum_comm' (t' := Ioc 0 X) (s' := fun n => {d ∈ Ioc 0 X | n ∣ d})]
  · refine sum_congr rfl (fun q hq => ?_)
    rw [sum_const, Nat.Ioc_filter_dvd_card_eq_div, smul_eq_mul, mul_comm]
  · intro n d
    simp only [mem_Ioc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨h0, hX⟩, hd, hn⟩
      have := Nat.le_of_dvd h0 hd
      have : 0 < d := Nat.pos_of_dvd_of_pos hd h0
      exact ⟨⟨⟨by omega, by omega⟩, hd⟩, this, by omega⟩
    · rintro ⟨⟨⟨h0, hX⟩, hd⟩, hd0, hdX⟩
      exact ⟨⟨h0, hX⟩, hd, by omega⟩

theorem sum_id_Ioc (X : ℕ) : (∑ n ∈ Ioc 0 X, n) * 2 = X * (X + 1) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), add_mul, ih]
    ring

theorem totient_ratio_sum (X : ℕ) (hX : 0 < X) :
    ((X : ℝ) + 1) / 2 ≤ ∑ q ∈ Ioc 0 X, (Nat.totient q : ℝ) / q := by
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : ((∑ q ∈ Ioc 0 X, Nat.totient q * (X / q) : ℕ) : ℝ) * 2 = (X : ℝ) * (X + 1) := by
    rw [totient_div_sum]; exact_mod_cast sum_id_Ioc X
  push_cast at h1
  have h2 : ∑ q ∈ Ioc 0 X, (Nat.totient q : ℝ) * ((X / q : ℕ) : ℝ) ≤
      (X : ℝ) * ∑ q ∈ Ioc 0 X, (Nat.totient q : ℝ) / q := by
    rw [mul_sum]
    refine sum_le_sum (fun q hq => ?_)
    have := Nat.cast_div_le (α := ℝ) (m := X) (n := q)
    rw [mul_div_assoc', mul_comm (X : ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith

theorem frac_eq_of_coprime {p q p' q' : ℕ} (hq : q.Coprime p) (hq' : q'.Coprime p')
    (h : p * q' = p' * q) : q = q' ∧ p = p' := by
  have h1 : q ∣ q' := by
    have : q ∣ p * q' := by rw [h]; exact Dvd.intro_left _ rfl
    exact hq.dvd_of_dvd_mul_left this
  have h2 : q' ∣ q := by
    have : q' ∣ p' * q := by rw [← h]; exact Dvd.intro_left _ rfl
    exact hq'.dvd_of_dvd_mul_left this
  have hqq := Nat.dvd_antisymm h1 h2
  subst hqq
  refine ⟨rfl, ?_⟩
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; simp at hq hq'; omega
  · exact Nat.eq_of_mul_eq_mul_right h0 h

theorem union_measure (k : ℕ) (hk : 2 ≤ k) (N : ℕ) (hN : 2 ≤ N) :
    ENNReal.ofReal (1 / (2 * k)) ≤ volume (⋃ q ∈ Ioc (N - 1) (4 * N),
      approxAddOrderOf UnitAddCircle q (1 / ((k : ℝ) * (q : ℝ) ^ 2))) := by
  set X := 4 * N with hXdef
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hXr : (8 : ℝ) ≤ X := by simp only [hXdef]; push_cast; linarith
  set r : ℕ → ℝ := fun q => 1 / ((k : ℝ) * q * X) with hr
  set S := (Ioc (N - 1) X).sigma (fun q => (range q).filter (fun p => q.Coprime p)) with hS
  set I : (Σ _ : ℕ, ℕ) → Set ℝ := fun x =>
    Set.Ioo ((x.2 : ℝ) / x.1 - r x.1) ((x.2 : ℝ) / x.1 + r x.1) with hI
  set U := ⋃ q ∈ Ioc (N - 1) X,
      approxAddOrderOf UnitAddCircle q (1 / ((k : ℝ) * (q : ℝ) ^ 2)) with hU
  have hUo : IsOpen U := by
    refine isOpen_biUnion (fun q _ => ?_)
    exact Metric.isOpen_thickening
  have hmemS : ∀ x ∈ S, N ≤ x.1 ∧ x.1 ≤ X ∧ x.2 < x.1 ∧ x.1.Coprime x.2 := by
    rintro ⟨q, p⟩ hx
    simp only [hS, mem_sigma, mem_Ioc, mem_filter, mem_range] at hx
    show N ≤ q ∧ q ≤ X ∧ p < q ∧ q.Coprime p
    exact ⟨by omega, hx.1.2, hx.2.1, hx.2.2⟩
  -- the intervals lie in the preimage
  have hsub : (⋃ x ∈ S, I x) ⊆ (QuotientAddGroup.mk ⁻¹' U) ∩ Set.Ioc 0 (0 + 1) := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨⟨q, p⟩, hx, ht⟩ := ht
    obtain ⟨hNq, hqX, hpq, hcop⟩ := hmemS _ hx
    dsimp only at hNq hqX hpq hcop
    simp only [hI, Set.mem_Ioo] at ht
    have hq0 : 0 < q := by omega
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hqX' : (q : ℝ) ≤ X := by exact_mod_cast hqX
    have hp1 : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · subst h; simp at hcop; omega
      · exact h
    have hp1r : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hpq' : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
    have hrq : r q < 1 / q := by
      simp only [hr]
      rw [div_lt_div_iff₀ (by positivity) hqr]
      have h16 : (1 : ℝ) < k * X := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left h16 hqr]
    have hrq2 : r q ≤ 1 / ((k : ℝ) * (q : ℝ) ^ 2) := by
      simp only [hr]
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) ≤ k * q := by positivity
      nlinarith
    have hpq1 : (p : ℝ) / q + 1 / q ≤ 1 := by
      rw [← add_div, div_le_one hqr]; exact hpq'
    have hpq0 : 1 / q ≤ (p : ℝ) / q := div_le_div_of_nonneg_right hp1r hqr.le
    refine ⟨?_, ?_, ?_⟩
    · simp only [hU, Set.mem_preimage, Set.mem_iUnion]
      refine ⟨q, ?_, ?_⟩
      · simp only [mem_Ioc]; omega
      · rw [UnitAddCircle.mem_approxAddOrderOf_iff hq0]
        refine ⟨p, hpq, ?_, ?_⟩
        · exact Nat.Coprime.symm hcop
        · rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq]
          have h1 := round_le (t - (p : ℝ) / q) 0
          have h2 : |t - (p : ℝ) / q| < r q := by rw [abs_lt]; constructor <;> linarith
          push_cast at h1
          simp only [sub_zero] at h1
          linarith
    · linarith
    · linarith
  -- disjointness
  have hdisj : Set.PairwiseDisjoint (S : Set (Σ _ : ℕ, ℕ)) I := by
    rintro ⟨q, p⟩ hx ⟨q', p'⟩ hy hne
    obtain ⟨hNq, hqX, hpq, hcop⟩ := hmemS _ hx
    dsimp only at hNq hqX hpq hcop
    obtain ⟨hNq', hqX', hpq', hcop'⟩ := hmemS _ hy
    dsimp only at hNq' hqX' hpq' hcop'
    rw [Function.onFun, Set.disjoint_left]
    intro t ht ht'
    apply hne
    simp only [hI, Set.mem_Ioo] at ht ht'
    have hqr : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hqr' : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
    have hqXr : (q : ℝ) ≤ X := by exact_mod_cast hqX
    have hqXr' : (q' : ℝ) ≤ X := by exact_mod_cast hqX'
    have hk0 : (0 : ℝ) < k := by linarith
    have hsum : r q + r q' ≤ 1 / ((q : ℝ) * q') := by
      have e1 : r q ≤ 1 / (2 * ((q : ℝ) * q')) := by
        simp only [hr]
        apply one_div_le_one_div_of_le (by positivity)
        have : (2 : ℝ) * q * q' ≤ k * q * q' := by
          have := mul_le_mul_of_nonneg_right hkr (by positivity : (0 : ℝ) ≤ q * q')
          nlinarith
        have : (k : ℝ) * q * q' ≤ k * q * X :=
          mul_le_mul_of_nonneg_left hqXr' (by positivity)
        nlinarith
      have e2 : r q' ≤ 1 / (2 * ((q : ℝ) * q')) := by
        simp only [hr]
        apply one_div_le_one_div_of_le (by positivity)
        have : (2 : ℝ) * q' * q ≤ k * q' * q := by
          have := mul_le_mul_of_nonneg_right hkr (by positivity : (0 : ℝ) ≤ q' * q)
          nlinarith
        have : (k : ℝ) * q' * q ≤ k * q' * X :=
          mul_le_mul_of_nonneg_left hqXr (by positivity)
        nlinarith
      have : 1 / (2 * ((q : ℝ) * q')) + 1 / (2 * ((q : ℝ) * q')) = 1 / ((q : ℝ) * q') := by
        field_simp; ring
      linarith
    have hclose : |(p : ℝ) / q - p' / q'| < 1 / ((q : ℝ) * q') := by
      rw [abs_lt]; constructor <;> linarith
    have hid : (p : ℝ) / q - p' / q' = (((p * q' : ℕ) : ℝ) - ((p' * q : ℕ) : ℝ)) / (q * q') := by
      push_cast; field_simp
    rw [hid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * q'),
      div_lt_div_iff_of_pos_right (by positivity)] at hclose
    have heq : p * q' = p' * q := by
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · have : ((p * q' : ℕ) : ℝ) + 1 ≤ ((p' * q : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_lt] at hclose; linarith
      · have : ((p' * q : ℕ) : ℝ) + 1 ≤ ((p * q' : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_lt] at hclose; linarith
    obtain ⟨rfl, rfl⟩ := frac_eq_of_coprime hcop hcop' heq
    rfl
  -- measure computation
  have hmeas : volume (⋃ x ∈ S, I x) = ∑ x ∈ S, ENNReal.ofReal (2 * r x.1) := by
    rw [measure_biUnion_finset hdisj (fun x _ => measurableSet_Ioo)]
    refine sum_congr rfl (fun x _ => ?_)
    simp only [hI, Real.volume_Ioo]
    congr 1; ring
  have hsumS : ∑ x ∈ S, ENNReal.ofReal (2 * r x.1) =
      ENNReal.ofReal (∑ q ∈ Ioc (N - 1) X, (Nat.totient q : ℝ) * (2 * r q)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by simp only [hr]; positivity)]
    rw [hS, sum_sigma]
    refine sum_congr rfl (fun q _ => ?_)
    dsimp only
    rw [sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (q.totient : ℝ)), ENNReal.ofReal_natCast]
  have hbound : 1 / (2 * (k : ℝ)) ≤ ∑ q ∈ Ioc (N - 1) X, (Nat.totient q : ℝ) * (2 * r q) := by
    have hsplit := Finset.sum_Ioc_consecutive (fun q => (Nat.totient q : ℝ) / q)
      (Nat.zero_le (N - 1)) (by omega : N - 1 ≤ X)
    have hall := totient_ratio_sum X (by omega)
    have hsmall : ∑ q ∈ Ioc 0 (N - 1), (Nat.totient q : ℝ) / q ≤ ((N : ℝ) - 1) := by
      have : ∑ q ∈ Ioc 0 (N - 1), (Nat.totient q : ℝ) / q ≤ ∑ q ∈ Ioc 0 (N - 1), (1 : ℝ) := by
        refine sum_le_sum (fun q hq => ?_)
        simp only [mem_Ioc] at hq
        rw [div_le_one (by exact_mod_cast hq.1)]
        exact_mod_cast Nat.totient_le q
      simp only [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one] at this
      have hN1 : ((N - 1 - 0 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.sub_zero, Nat.cast_sub (by omega)]; simp
      linarith
    have heq : ∑ q ∈ Ioc (N - 1) X, (Nat.totient q : ℝ) * (2 * r q) =
        (2 / ((k : ℝ) * X)) * ∑ q ∈ Ioc (N - 1) X, (Nat.totient q : ℝ) / q := by
      rw [mul_sum]
      refine sum_congr rfl (fun q hq => ?_)
      simp only [hr]
      have : (q : ℝ) ≠ 0 := by
        simp only [mem_Ioc] at hq; exact_mod_cast (by omega : q ≠ 0)
      have : (k : ℝ) ≠ 0 := by positivity
      have : (X : ℝ) ≠ 0 := by positivity
      field_simp
    rw [heq]
    have hXN : (X : ℝ) = 4 * N := by simp only [hXdef]; push_cast; ring
    have hlow : (N : ℝ) ≤ ∑ q ∈ Ioc (N - 1) X, (Nat.totient q : ℝ) / q := by
      rw [hXN] at hall; linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    calc 1 / (2 * (k : ℝ)) = (2 / ((k : ℝ) * X)) * N := by rw [hXN]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  have hproj := AddCircle.add_projection_respects_measure (T := (1 : ℝ)) 0 hUo.measurableSet
  calc ENNReal.ofReal (1 / (2 * k)) ≤ volume (⋃ x ∈ S, I x) := by
        rw [hmeas, hsumS]; exact ENNReal.ofReal_le_ofReal hbound
    _ ≤ volume ((QuotientAddGroup.mk ⁻¹' U) ∩ Set.Ioc 0 (0 + 1)) := measure_mono hsub
    _ = volume U := hproj.symm

theorem limsup_measure_ge {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (s : ℕ → Set α) (hs : ∀ n, MeasurableSet (s n)) (c : ENNReal)
    (h : ∀ N, c ≤ μ (⋃ n ≥ N, s n)) : c ≤ μ (⋂ N, ⋃ n ≥ N, s n) := by
  have hanti : Antitone (fun N => ⋃ n ≥ N, s n) := by
    intro N1 N2 h12 x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨n, hn, hx⟩ := hx
    exact ⟨n, le_trans h12 hn, hx⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun N => (MeasurableSet.biUnion (Set.to_countable _) (fun n _ => hs n)).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  exact ge_of_tendsto' ht h

theorem delta_tendsto (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => 1 / ((k : ℝ) * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  apply Tendsto.div_atTop tendsto_const_nhds
  exact Tendsto.const_mul_atTop hk0
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)

theorem W_ae (k : ℕ) (hk : 2 ≤ k) : ∀ᵐ x : UnitAddCircle,
    x ∈ addWellApproximable UnitAddCircle (fun n : ℕ => 1 / ((k : ℝ) * (n : ℝ) ^ 2)) := by
  rcases AddCircle.addWellApproximable_ae_empty_or_univ (T := (1 : ℝ)) _ (delta_tendsto k hk) with h | h
  · exfalso
    set s : ℕ → Set UnitAddCircle := fun n =>
      approxAddOrderOf UnitAddCircle (n + 2) (1 / ((k : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2)) with hs
    have hsm : ∀ n, MeasurableSet (s n) := fun n => Metric.isOpen_thickening.measurableSet
    have hlow : ∀ N, ENNReal.ofReal (1 / (2 * k)) ≤ volume (⋃ n ≥ N, s n) := by
      intro N
      refine (union_measure k hk (N + 2) (by omega)).trans (measure_mono ?_)
      intro x hx
      simp only [Set.mem_iUnion, mem_Ioc] at hx ⊢
      obtain ⟨q, ⟨hq1, _⟩, hx⟩ := hx
      refine ⟨q - 2, by omega, ?_⟩
      simp only [hs]
      have : q - 2 + 2 = q := by omega
      rw [this]; exact hx
    have hge := limsup_measure_ge volume s hsm _ hlow
    have hsub : (⋂ N, ⋃ n ≥ N, s n) ⊆
        addWellApproximable UnitAddCircle (fun n : ℕ => 1 / ((k : ℝ) * (n : ℝ) ^ 2)) := by
      intro x hx
      rw [UnitAddCircle.mem_addWellApproximable_iff]
      apply Set.infinite_of_forall_exists_gt
      intro N
      simp only [Set.mem_iInter, Set.mem_iUnion] at hx
      obtain ⟨n, hn, hxn⟩ := hx N
      refine ⟨n + 2, ?_, by omega⟩
      simp only [hs] at hxn
      exact (UnitAddCircle.mem_approxAddOrderOf_iff (by omega)).1 hxn
    have h0 : volume (addWellApproximable UnitAddCircle
        (fun n : ℕ => 1 / ((k : ℝ) * (n : ℝ) ^ 2))) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]; exact h
    have := (hge.trans (measure_mono hsub)).trans h0.le
    have hpos : (0 : ℝ) < 1 / (2 * k) := by
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      positivity
    simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  · exact h

theorem good_approx (a : ℝ)
    (ha : ∀ k : ℕ, (a : UnitAddCircle) ∈
      addWellApproximable UnitAddCircle (fun n : ℕ => 1 / (((k + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2)))
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ q : ℕ, 2 ≤ q ∧ ∃ P : ℤ, |(q : ℝ) * a - P| < 1 / (8 * m * q) := by
  have h := ha (8 * m - 2)
  have hk : 8 * m - 2 + 2 = 8 * m := by omega
  rw [hk, UnitAddCircle.mem_addWellApproximable_iff] at h
  obtain ⟨q, hq, hq2⟩ := h.exists_gt 1
  obtain ⟨p, hpq, _, hnorm⟩ := hq
  refine ⟨q, by omega, p + q * round (a - (p : ℝ) / q), ?_⟩
  rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq] at hnorm
  have hqr : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hid : (q : ℝ) * a - ((p + q * round (a - (p : ℝ) / q) : ℤ) : ℝ) =
      q * (a - p / q - round (a - (p : ℝ) / q)) := by
    push_cast; field_simp; ring
  rw [hid, abs_mul, abs_of_pos hqr]
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  push_cast at hnorm
  calc (q : ℝ) * |a - p / q - round (a - (p : ℝ) / q)| < q * (1 / (8 * m * q ^ 2)) :=
        mul_lt_mul_of_pos_left hnorm hqr
    _ = 1 / (8 * m * q) := by field_simp


theorem not_bigO (a b : ℝ) (q : ℕ → ℕ) (hq2 : ∀ m, 2 ≤ q m) (P : ℕ → ℤ)
    (hP : ∀ m, |(q m : ℝ) * a - P m| < 1 / (8 * ((m + 1 : ℕ) : ℝ) * q m))
    (hb : ∀ N, ∃ m ≥ N, 1 / 4 < |(q m : ℝ) * (b - 1 / 2) - round ((q m : ℝ) * (b - 1 / 2))|) :
    ¬ (fun n : ℕ => f n a b) =O[atTop] (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  rw [eventually_atTop] at hC
  obtain ⟨N0, hN0⟩ := hC
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C)
  obtain ⟨m, hmN, hbm⟩ := hb (N0 + M)
  have hq := hq2 m
  have hcl := cluster a (b - 1 / 2) (q m) (by omega) (P m) (m + 1) (by omega) (hP m) hbm
  set n := q m * (m + 1) with hn
  have hn2 : 2 ≤ n := by nlinarith
  have hfl := f_lower n hn2 a b (1 / (8 * q m)) (by positivity) (fun k hk1 hkn z => by
    have := hcl k hkn z
    have e : (k : ℝ) * a + (b - 1 / 2) - z = (k : ℝ) * a + b - 1 / 2 - z := by ring
    rw [e] at this; exact this)
  have hnN : N0 ≤ n := by nlinarith
  have hle := hN0 n hnN
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hle
  have hQ : (2 : ℝ) ≤ q m := by exact_mod_cast hq
  have hnr : (n : ℝ) = (q m : ℝ) * ((m : ℝ) + 1) := by simp only [hn]; push_cast; ring
  have hnpos : (0 : ℝ) < n := by rw [hnr]; positivity
  have hmM : (M : ℝ) ≤ m := by exact_mod_cast (by omega : M ≤ m)
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ) ^ 2)] at hle
  have hf1 := (le_abs_self (f n a b)).trans hle
  have h2 := hfl.trans hf1
  -- 4 * (1/(8Q)) / n ≤ C * (1/n^2)
  have h3 : 4 * (1 / (8 * (q m : ℝ))) / n * (n : ℝ) ^ 2 ≤ C * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have e1 : 4 * (1 / (8 * (q m : ℝ))) / n * (n : ℝ) ^ 2 = ((m : ℝ) + 1) / 2 := by
    rw [hnr]; field_simp; ring
  have e2 : C * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = C := by field_simp
  rw [e1, e2] at h3
  linarith

theorem disproof_aux : ¬ (∀ᵐ ab : ℝ × ℝ ∂MeasureTheory.volume,
    (fun n : ℕ => f n ab.1 ab.2) =O[Filter.atTop] (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)) := by
  intro h
  rw [Measure.volume_eq_prod] at h
  have h1 := Measure.ae_ae_of_ae_prod h
  have hW : ∀ᵐ x : UnitAddCircle, ∀ k : ℕ, x ∈ addWellApproximable UnitAddCircle
      (fun n : ℕ => 1 / (((k + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2)) :=
    ae_all_iff.2 (fun k => W_ae (k + 2) (by omega))
  have hW' := (AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0).quasiMeasurePreserving.ae hW
  have h1' := ae_restrict_of_ae (s := Set.Ioc (0 : ℝ) (0 + 1)) h1
  have : (ae (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1)))).NeBot := by
    rw [ae_neBot]
    intro h0
    rw [Measure.restrict_eq_zero] at h0
    simp at h0
  obtain ⟨a, ha, hab⟩ := (hW'.and h1').exists
  have hga : ∀ m : ℕ, ∃ q : ℕ, 2 ≤ q ∧ ∃ P : ℤ,
      |(q : ℝ) * a - P| < 1 / (8 * ((m + 1 : ℕ) : ℝ) * q) :=
    fun m => good_approx a ha (m + 1) (by omega)
  choose q hq2 P hP using hga
  set x : ℕ → UnitAddCircle := fun m => -((q m) • (((1 / 2 : ℝ)) : UnitAddCircle)) with hx
  set B : ℕ → Set UnitAddCircle := fun m =>
    (fun y : UnitAddCircle => q m • y + x m) ⁻¹' (Metric.closedBall 0 (1 / 4))ᶜ with hB
  have hmp : ∀ m, MeasurePreserving (fun y : UnitAddCircle => q m • y + x m) volume volume :=
    fun m => (AddCircle.ergodic_nsmul_add (T := (1 : ℝ)) (x m) (by have := hq2 m; omega)).toMeasurePreserving
  have hBm : ∀ m, MeasurableSet (B m) := fun m =>
    (hmp m).measurable measurableSet_closedBall.compl
  have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hBvol : ∀ m, volume (B m) = ENNReal.ofReal (1 / 2) := by
    intro m
    rw [hB]
    rw [(hmp m).measure_preimage measurableSet_closedBall.compl.nullMeasurableSet]
    have hadd := measure_add_measure_compl (μ := (volume : Measure UnitAddCircle))
      (s := Metric.closedBall (0 : UnitAddCircle) (1 / 4)) measurableSet_closedBall
    rw [AddCircle.volume_closedBall, AddCircle.measure_univ] at hadd
    have hmin : min (1 : ℝ) (2 * (1 / 4)) = 1 / 2 := by norm_num
    rw [hmin, ENNReal.ofReal_one, ← hhalf] at hadd
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 hadd
  set L := ⋂ N, ⋃ m ≥ N, B m with hL
  have hLmeas : MeasurableSet L :=
    MeasurableSet.iInter (fun N => MeasurableSet.biUnion (Set.to_countable _) (fun m _ => hBm m))
  have hLvol : ENNReal.ofReal (1 / 2) ≤ volume L := by
    apply limsup_measure_ge volume B hBm
    intro N
    rw [← hBvol N]
    apply measure_mono
    intro y hy
    simp only [Set.mem_iUnion]
    exact ⟨N, le_rfl, hy⟩
  have hproj := AddCircle.add_projection_respects_measure (T := (1 : ℝ)) 0 hLmeas
  have hnull : volume {b : ℝ | ¬ (fun n : ℕ => f n a b) =O[atTop]
      (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hab] with b hb
    simpa using hb
  have hsub : (QuotientAddGroup.mk ⁻¹' L) ∩ Set.Ioc (0 : ℝ) (0 + 1) ⊆
      {b : ℝ | ¬ (fun n : ℕ => f n a b) =O[atTop] (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)} := by
    rintro b ⟨hbL, _⟩
    simp only [Set.mem_ofPred_eq]
    apply not_bigO a b q hq2 P hP
    intro N
    simp only [Set.mem_preimage, hL, Set.mem_iInter, Set.mem_iUnion] at hbL
    obtain ⟨m, hmN, hbm⟩ := hbL N
    refine ⟨m, hmN, ?_⟩
    simp only [hB, hx, Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, not_le] at hbm
    have e : (q m • (b : UnitAddCircle) + -(q m • (((1 / 2 : ℝ)) : UnitAddCircle))) =
        (((q m : ℝ) * (b - 1 / 2) : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_neg, ← AddCircle.coe_add]
      congr 1
      rw [nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [e, UnitAddCircle.norm_eq] at hbm
    exact hbm
  have := (hLvol.trans (le_of_eq hproj)).trans ((measure_mono hsub).trans (le_of_eq hnull))
  simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  linarith

end OMA.X55535

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55535.main) := OMA.X55535.disproof_aux
