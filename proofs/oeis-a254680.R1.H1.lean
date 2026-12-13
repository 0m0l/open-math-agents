import OMAReductions.R_oeis_a254680_R1

open OMA.S_oeis_a254680

private def isTri (rem : ℕ) : Bool :=
  let x := Nat.sqrt (2 * rem)
  x * (x + 1) / 2 == rem

private def findX (rem : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => if (x + 1) * (x + 2) / 2 ≤ rem then x + 1 else findX rem x

private def rLoopZ (m y2 bz : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    let z := bz - (fuel + 1)
    let s := y2 + z * (3 * z + 1) / 2
    if s ≤ m then
      let rem := m - s
      let x' := findX rem x
      let acc' := if x' * (x' + 1) / 2 == rem then acc + 1 else acc
      rLoopZ m y2 bz fuel x' acc'
    else
      acc

private def rLoopY (m bz x0 : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | y + 1, acc =>
    let y2 := (2 * y) ^ 2
    if y2 ≤ m then
      rLoopY m bz x0 y (rLoopZ m y2 bz bz x0 acc)
    else
      rLoopY m bz x0 y acc

private def rFast (m : ℕ) : ℕ :=
  rLoopY m (min 103 (m + 1)) (min 178 (m + 1)) (min 63 (m + 1)) 0

private lemma tri_even (x : ℕ) : 2 ∣ x * (x + 1) := by
  rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma pent_mono {z1 z2 : ℕ} (h : z1 ≤ z2) :
    z1 * (3 * z1 + 1) / 2 ≤ z2 * (3 * z2 + 1) / 2 :=
  Nat.div_le_div_right (by nlinarith)

private lemma tri_mono {a b : ℕ} (h : a ≤ b) :
    a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (by nlinarith)

private lemma findX_le (rem : ℕ) : ∀ x, findX rem x * (findX rem x + 1) / 2 ≤ rem
  | 0 => by simp [findX]
  | x + 1 => by
    simp only [findX]
    split_ifs with h
    · exact h
    · exact findX_le rem x

private lemma findX_lt (rem : ℕ) : ∀ x, rem < (x + 1) * (x + 2) / 2 →
    rem < (findX rem x + 1) * (findX rem x + 2) / 2
  | 0, h => by simpa [findX] using h
  | x + 1, h => by
    simp only [findX]
    split_ifs with hle
    · exact h
    · exact findX_lt rem x (by omega)

private lemma tri_eq_iff (x rem : ℕ) :
    x * (x + 1) / 2 = rem ↔ x = Nat.sqrt (2 * rem) ∧ isTri rem = true := by
  have hev : x * (x + 1) = 2 * (x * (x + 1) / 2) := (Nat.mul_div_cancel' (tri_even x)).symm
  constructor
  · intro h
    have hmul : x * (x + 1) = 2 * rem := by omega
    have hsq : Nat.sqrt (2 * rem) = x :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by nlinarith)))
        (Nat.le_sqrt.mpr (by nlinarith))
    refine ⟨hsq.symm, ?_⟩
    simp [isTri, hsq, h]
  · rintro ⟨rfl, ht⟩
    simpa [isTri] using ht

private lemma findX_isTri (rem x : ℕ) (hx : rem < (x + 1) * (x + 2) / 2) :
    (findX rem x * (findX rem x + 1) / 2 == rem) = isTri rem := by
  have hle := findX_le rem x
  have hlt := findX_lt rem x hx
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    exact ((tri_eq_iff (findX rem x) rem).mp h).2
  · intro ht
    set k := Nat.sqrt (2 * rem)
    have hk : k * (k + 1) / 2 = rem := by simpa [isTri, k] using ht
    by_contra hne
    have h1 : findX rem x * (findX rem x + 1) / 2 < k * (k + 1) / 2 := by omega
    have h2 : findX rem x < k := by
      by_contra hge
      have := tri_mono (Nat.le_of_not_lt hge)
      omega
    have h3 : (findX rem x + 1) * (findX rem x + 2) / 2 ≤ k * (k + 1) / 2 :=
      tri_mono h2
    omega

private lemma rLoopZ_eq (m y2 bz : ℕ) : ∀ fuel x acc, fuel ≤ bz →
    (∀ z, bz - fuel ≤ z → y2 + z * (3 * z + 1) / 2 ≤ m → m - (y2 + z * (3 * z + 1) / 2) < (x + 1) * (x + 2) / 2) →
    rLoopZ m y2 bz fuel x acc = acc + ∑ z ∈ Finset.Ico (bz - fuel) bz,
      if y2 + z * (3 * z + 1) / 2 ≤ m ∧ isTri (m - (y2 + z * (3 * z + 1) / 2)) = true then 1 else 0
  | 0, x, acc, _, _ => by simp [rLoopZ]
  | fuel + 1, x, acc, hfb, hx => by
    have hlt_bz : bz - (fuel + 1) < bz := by omega
    have hnext : bz - (fuel + 1) + 1 = bz - fuel := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt_bz, hnext]
    simp only [rLoopZ]
    set z0 := bz - (fuel + 1)
    set s0 := y2 + z0 * (3 * z0 + 1) / 2
    by_cases hs0 : s0 ≤ m
    · rw [if_pos hs0]
      have hx0 : m - s0 < (x + 1) * (x + 2) / 2 := hx z0 (le_refl z0) hs0
      have htri : (findX (m - s0) x * (findX (m - s0) x + 1) / 2 == m - s0) = isTri (m - s0) :=
        findX_isTri (m - s0) x hx0
      have hx_next : ∀ z, bz - fuel ≤ z → y2 + z * (3 * z + 1) / 2 ≤ m →
          m - (y2 + z * (3 * z + 1) / 2) < (findX (m - s0) x + 1) * (findX (m - s0) x + 2) / 2 := by
        intro z hz _
        have hpm : z0 * (3 * z0 + 1) / 2 ≤ z * (3 * z + 1) / 2 := pent_mono (by omega)
        have hle_rem : m - (y2 + z * (3 * z + 1) / 2) ≤ m - s0 := by omega
        exact lt_of_le_of_lt hle_rem (findX_lt (m - s0) x hx0)
      rw [rLoopZ_eq m y2 bz fuel (findX (m - s0) x) _ (by omega) hx_next, htri]
      change (if isTri (m - s0) = true then acc + 1 else acc) + _ =
        acc + ((if s0 ≤ m ∧ isTri (m - s0) = true then 1 else 0) + _)
      by_cases ht : isTri (m - s0) = true
      · rw [if_pos ht, if_pos ⟨hs0, ht⟩]; omega
      · rw [if_neg ht, if_neg (fun h => ht h.2)]; omega
    · rw [if_neg hs0]
      have hsum0 : (∑ z ∈ Finset.Ico (bz - fuel) bz,
          if y2 + z * (3 * z + 1) / 2 ≤ m ∧ isTri (m - (y2 + z * (3 * z + 1) / 2)) = true then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [Finset.mem_Ico] at hz
        have hpm : z0 * (3 * z0 + 1) / 2 ≤ z * (3 * z + 1) / 2 := pent_mono (by omega)
        rw [if_neg]; omega
      rw [hsum0, if_neg (by tauto)]; omega

private lemma rLoopY_eq (m bz x0 : ℕ) (hx0 : m < (x0 + 1) * (x0 + 2) / 2) : ∀ n acc,
    rLoopY m bz x0 n acc = acc + ∑ y ∈ Finset.range n, ∑ z ∈ Finset.range bz,
      if (2 * y) ^ 2 + z * (3 * z + 1) / 2 ≤ m ∧ isTri (m - ((2 * y) ^ 2 + z * (3 * z + 1) / 2)) = true
      then 1 else 0
  | 0, acc => by simp [rLoopY]
  | n + 1, acc => by
    simp only [rLoopY, Finset.sum_range_succ]
    split_ifs with hy
    · rw [rLoopY_eq m bz x0 hx0]
      have hZ := rLoopZ_eq m ((2 * n) ^ 2) bz bz x0 acc (le_refl bz) (fun z _ _ => by omega)
      simp only [Nat.sub_self, Nat.Ico_zero_eq_range] at hZ
      rw [hZ]; omega
    · rw [rLoopY_eq m bz x0 hx0]
      have hsum0 : (∑ z ∈ Finset.range bz,
          if (2 * n) ^ 2 + z * (3 * z + 1) / 2 ≤ m ∧
             isTri (m - ((2 * n) ^ 2 + z * (3 * z + 1) / 2)) = true then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [if_neg]; omega
      rw [hsum0]; omega

private lemma r_eq_rFast (m : ℕ) (hm : m ≤ 15676) : r m = rFast m := by
  unfold r rFast
  set bz := min 103 (m + 1)
  set x0 := min 178 (m + 1)
  set by_ := min 63 (m + 1)
  have hx0 : m < (x0 + 1) * (x0 + 2) / 2 := by
    have : x0 = 178 ∨ x0 = m + 1 := min_choice 178 (m + 1)
    rcases this with h | h <;> rw [h]
    · omega
    · have h1 : 2 * m < (m + 1 + 1) * (m + 1 + 2) := by nlinarith
      have h2 : (m + 1 + 1) * (m + 1 + 2) = 2 * ((m + 1 + 1) * (m + 1 + 2) / 2) :=
        (Nat.mul_div_cancel' (tri_even (m + 1 + 1))).symm
      omega
  rw [rLoopY_eq m bz x0 hx0, zero_add]
  have hcard :
      ((Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        (fun p => p.1 * (p.1 + 1) / 2 + (2 * p.2.1) ^ 2 + p.2.2 * (3 * p.2.2 + 1) / 2 = m)).card =
      ∑ y ∈ Finset.range (m + 1), ∑ z ∈ Finset.range (m + 1), ∑ x ∈ Finset.range (m + 1),
        if x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 = m then 1 else 0 := by
    rw [Finset.card_filter]
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
  rw [hcard]
  have hinner : ∀ y z,
      (∑ x ∈ Finset.range (m + 1),
        if x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 = m then 1 else 0) =
      if (2 * y) ^ 2 + z * (3 * z + 1) / 2 ≤ m ∧
         isTri (m - ((2 * y) ^ 2 + z * (3 * z + 1) / 2)) = true then 1 else 0 := by
    intro y z
    set s := (2 * y) ^ 2 + z * (3 * z + 1) / 2
    by_cases hs : s ≤ m
    · by_cases ht : isTri (m - s) = true
      · rw [if_pos ⟨hs, ht⟩]
        set x1 := Nat.sqrt (2 * (m - s))
        have hx1_tri : x1 * (x1 + 1) / 2 = m - s := by simpa [isTri, x1] using ht
        have hx1_le : x1 < m + 1 := by
          have : x1 ≤ x1 * (x1 + 1) / 2 := by
            rcases x1 with _ | k
            · omega
            · have h1 : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by nlinarith
              have h2 : (k + 1) * (k + 1 + 1) = 2 * ((k + 1) * (k + 1 + 1) / 2) :=
                (Nat.mul_div_cancel' (tri_even (k + 1))).symm
              omega
          omega
        rw [Finset.sum_eq_single x1]
        · rw [if_pos (by omega)]
        · intro x _ hne
          rw [if_neg]
          intro hEq
          have h1 : x * (x + 1) / 2 = m - s := by omega
          exact hne ((tri_eq_iff x (m - s)).mp h1).1
        · intro hmem
          exact absurd (Finset.mem_range.mpr hx1_le) hmem
      · rw [if_neg (by tauto)]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [if_neg]
        intro hEq
        have h1 : x * (x + 1) / 2 = m - s := by omega
        exact ht ((tri_eq_iff x (m - s)).mp h1).2
    · rw [if_neg (by tauto)]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg]; omega
  simp_rw [hinner]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.min_le_right 63 (m + 1)))]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_subset (Finset.range_mono (Nat.min_le_right 103 (m + 1)))]
    intro z _ hz
    simp only [Finset.mem_range, not_lt] at hz
    rw [if_neg]
    rintro ⟨hs, _⟩
    have hz103 : 103 ≤ z := by
      have : bz = 103 ∨ bz = m + 1 := min_choice 103 (m + 1)
      rcases this with h | h
      · omega
      · exfalso
        have : z < m + 1 := Finset.mem_range.mp (by assumption)
        omega
    have : 103 * (3 * 103 + 1) / 2 ≤ z * (3 * z + 1) / 2 := pent_mono hz103
    omega
  · intro y _ hy
    simp only [Finset.mem_range, not_lt] at hy
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg]
    rintro ⟨hs, _⟩
    have hy63 : 63 ≤ y := by
      have : by_ = 63 ∨ by_ = m + 1 := min_choice 63 (m + 1)
      rcases this with h | h
      · omega
      · exfalso
        have : y < m + 1 := Finset.mem_range.mp (by assumption)
        omega
    have : (2 * 63) ^ 2 ≤ (2 * y) ^ 2 := by nlinarith
    omega

private def witnesses : Array ℕ :=
  #[1, 3, 7, 17, 21, 51, 66, 72, 157, 147,
    121, 136, 246, 297, 332, 367, 402, 506, 547, 577,
    677, 796, 892, 731, 926, 1216, 1116, 976, 1181, 1402,
    1556, 1416, 1507, 1496, 2287, 1622, 1977, 2112, 1942, 2131,
    2017, 2882, 2767, 2501, 3162, 3671, 3097, 3187, 3047, 3762,
    3867, 2952, 4356, 4111, 4826, 5112, 5211, 4811, 4686, 5461,
    4917, 5596, 5406, 5372, 6256, 5346, 6267, 5882, 5176, 7166,
    7572, 8657, 7607, 8146, 8137, 9207, 6802, 8976, 8881, 9431,
    8916, 8661, 9046, 9257, 9376, 10307, 10652, 10432, 10806, 11686,
    10377, 10986, 13116, 12427, 13492, 14212, 12941, 13162, 15122, 15676]

private def checkRange (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun i =>
    let idx := lo + i
    let m := witnesses[idx]!
    0 < m && m ≤ 15676 && rFast m == idx + 1

private lemma check_0_20 : checkRange 0 20 = true := by decide +kernel
private lemma check_20_40 : checkRange 20 40 = true := by decide +kernel
private lemma check_40_55 : checkRange 40 55 = true := by decide +kernel
private lemma check_55_65 : checkRange 55 65 = true := by decide +kernel
private lemma check_65_75 : checkRange 65 75 = true := by decide +kernel
private lemma check_75_80 : checkRange 75 80 = true := by decide +kernel
private lemma check_80_85 : checkRange 80 85 = true := by decide +kernel
private lemma check_85_90 : checkRange 85 90 = true := by decide +kernel
private lemma check_90_95 : checkRange 90 95 = true := by decide +kernel
private lemma check_95_100 : checkRange 95 100 = true := by decide +kernel

private lemma check_all (k : ℕ) (hk : k < 100) :
    0 < witnesses[k]! ∧ witnesses[k]! ≤ 15676 ∧ rFast witnesses[k]! = k + 1 := by
  have haux : ∀ lo hi, checkRange lo hi = true → lo ≤ k → k < hi →
      0 < witnesses[k]! ∧ witnesses[k]! ≤ 15676 ∧ rFast witnesses[k]! = k + 1 := by
    intro lo hi hc hlo hhi
    unfold checkRange at hc
    rw [List.all_eq_true] at hc
    have hmem : k - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
    have h := hc (k - lo) hmem
    have hidx : lo + (k - lo) = k := by omega
    simp only [hidx, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  by_cases h1 : k < 20
  · exact haux 0 20 check_0_20 (by omega) h1
  · by_cases h2 : k < 40
    · exact haux 20 40 check_20_40 (by omega) h2
    · by_cases h3 : k < 55
      · exact haux 40 55 check_40_55 (by omega) h3
      · by_cases h4 : k < 65
        · exact haux 55 65 check_55_65 (by omega) h4
        · by_cases h5 : k < 75
          · exact haux 65 75 check_65_75 (by omega) h5
          · by_cases h6 : k < 80
            · exact haux 75 80 check_75_80 (by omega) h6
            · by_cases h7 : k < 85
              · exact haux 80 85 check_80_85 (by omega) h7
              · by_cases h8 : k < 90
                · exact haux 85 90 check_85_90 (by omega) h8
                · by_cases h9 : k < 95
                  · exact haux 90 95 check_90_95 (by omega) h9
                  · exact haux 95 100 check_95_100 (by omega) hk

theorem OMA.solution : OMA.R_oeis_a254680_R1.H1 := by
  intro n hn hpos
  have hk : n - 1 < 100 := by omega
  obtain ⟨hm, hle, hr⟩ := check_all (n - 1) hk
  refine ⟨witnesses[n - 1]!, hm, ?_⟩
  rw [r_eq_rFast _ hle, hr]
  omega
