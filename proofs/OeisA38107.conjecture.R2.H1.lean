import OMAReductions.R_OeisA38107_conjecture_R2

set_option maxHeartbeats 12000000 in
section
set_option maxRecDepth 35000 in
section

/-! A telescoping tail bound and kernel certificates for Sun’s reciprocal-sum crossings. -/

namespace OMA.A38107Tail
open OeisA38107
open scoped BigOperators

private theorem square_le_power {m : ℕ} (hm : 8 ≤ m) : m^2 ≤ 2^(m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (m+1)^2 ≤ 2*m^2 := by
      nlinarith [show 3 ≤ m by omega]
    calc
      _ ≤ 2*m^2 := hstep
      _ ≤ 2*2^(m-1) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [← pow_succ', show m-1+1 = m+1-1 by omega]

private theorem reciprocal_bound {m : ℕ} (hm : 8 ≤ m) :
    (1 : ℝ) / a m ≤ (2*Real.log m) / ((m : ℝ)*(m-1)*Real.log 2) := by
  let n := m^2-1
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : 3 ≤ m^2 := (by decide : 3 ≤ 8^2).trans (Nat.pow_le_pow_left hm _)
  have hn : 1 < n := by dsimp [n]; omega
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hn_eq : (n : ℝ) = (m : ℝ)^2-1 := by
    dsimp [n]
    rw [Nat.cast_sub (by omega : 1 ≤ m^2)]
    norm_num
  have hlog : Real.log ((m : ℝ)^2) ≤ ((m : ℝ)-1)*Real.log 2 := by
    have hs : ((m : ℝ)^2) ≤ (2 : ℝ)^(m-1) := by exact_mod_cast square_le_power hm
    calc
      _ ≤ Real.log ((2 : ℝ)^(m-1)) := Real.log_le_log (by positivity) hs
      _ = _ := by rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
  have hlogn : Real.log n ≤ 2*Real.log m := by
    calc
      _ ≤ Real.log ((m : ℝ)^2) := by
        apply Real.log_le_log (by linarith : 0 < (n : ℝ))
        rw [hn_eq]
        linarith
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlogpos : 0 < Real.log n := Real.log_pos hnR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : Nat.primeCounting n = a m := by
    rw [show n = m^2-1 by rfl, Nat.primeCounting_sub_one]
    exact (Nat.primesBelow_card_eq_primeCounting' _).symm
  have hcheb := (div_le_iff₀ hlogpos).mp (Chebyshev.pi_ge n)
  rw [hpi] at hcheb
  have hlogsucc : Real.log ((n : ℝ)+1) = Real.log ((m : ℝ)^2) := by
    congr 1
    rw [hn_eq]
    ring
  rw [hlogsucc, hn_eq] at hcheb
  have hprod : (m : ℝ)*(m-1)*Real.log 2 ≤ (a m : ℝ) * (2*Real.log m) := by
    calc
      _ ≤ ((m : ℝ)^2-1)*Real.log 2-Real.log ((m : ℝ)^2) := by
        linarith only [hlog]
      _ ≤ (a m : ℝ)*Real.log n := by simpa only [hn_eq] using hcheb
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg _)
  have hden : 0 < (m : ℝ)*(m-1)*Real.log 2 :=
    mul_pos (mul_pos (by linarith) (by linarith)) hlog2
  have ha : 0 < (a m : ℝ) := by
    have hs : 0 < (a m : ℝ)*(2*Real.log m) := hden.trans_le hprod
    exact pos_of_mul_pos_left hs (by positivity)
  exact (div_le_div_iff₀ ha hden).mpr (by simpa only [one_mul, mul_comm] using hprod)

private noncomputable def majorant (m : ℕ) : ℝ :=
  (2 / Real.log 2) * ((Real.log m + 1) / ((m : ℝ) - 1))

private theorem reciprocal_le_difference {m : ℕ} (hm : 8 ≤ m) :
    1 / (a m : ℝ) ≤ majorant m - majorant (m+1) := by
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m : ℝ) := by positivity
  have hδ : 0 < (m : ℝ)-1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm : Real.log ((m : ℝ)+1) - Real.log m ≤ 1/(m : ℝ) := by
    rw [← Real.log_div (by positivity) hmp.ne']
    have hh := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ)+1)/m by positivity)
    rw [show ((m : ℝ)+1)/m-1 = 1/m by field_simp; ring] at hh
    exact hh
  have hterm : ((m : ℝ)-1)*(Real.log ((m : ℝ)+1)-Real.log m) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hlogm hδ.le).trans ?_
    rw [mul_one_div]
    exact (div_le_one hmp).mpr (by linarith)
  refine (reciprocal_bound hm).trans ?_
  unfold majorant
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  nlinarith only [hterm]

private theorem telescope (M K : ℕ) (hle : M ≤ K) :
    (∑ i ∈ Finset.Icc M K, (majorant i - majorant (i+1))) =
      majorant M - majorant (K+1) := by
  induction K, hle using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [← Finset.Ico_succ_right_eq_Icc] at ih ⊢
    change (∑ i ∈ Finset.Ico M (K+1), _) = _ at ih
    change (∑ i ∈ Finset.Ico M (K+1+1), _) = _
    rw [Finset.sum_Ico_succ_top (by omega : M ≤ K+1), ih]
    ring

private theorem tail_le {M K : ℕ} (hm : 8 ≤ M) :
    (∑ i ∈ Finset.Icc M K, (1 : ℝ)/a i) ≤ majorant M := by
  have majorant_nonneg (x : ℕ) (hx : 8 ≤ x) : 0 ≤ majorant x := by
    unfold majorant
    have hxR : (8 : ℝ) ≤ x := by exact_mod_cast hx
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hden : 0 ≤ (x : ℝ)-1 := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  by_cases hMK : M ≤ K
  · calc
      _ ≤ ∑ i ∈ Finset.Icc M K, (majorant i - majorant (i+1)) :=
        Finset.sum_le_sum fun i hi ↦ reciprocal_le_difference (hm.trans (Finset.mem_Icc.mp hi).1)
      _ = majorant M - majorant (K+1) := telescope M K hMK
      _ ≤ _ := sub_le_self _ (majorant_nonneg _ (by omega))
  · rw [Finset.Icc_eq_empty hMK, Finset.sum_empty]
    exact majorant_nonneg _ hm

/-- Uniform bound for the part of any reciprocal block beginning at 256. -/
theorem tail_256 (K : ℕ) : (∑ i ∈ Finset.Icc 256 K, (1 : ℝ)/a i) ≤ 20/255 := by
  refine (tail_le (by decide : 8 ≤ 256)).trans ?_
  unfold majorant
  norm_num only [Nat.cast_ofNat]
  rw [show Real.log (256 : ℝ) = 8*Real.log 2 by
    rw [show (256 : ℝ) = 2^8 by norm_num, Real.log_pow]; norm_num]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  field_simp
  linarith

/-- Uniform bound at the cutoff in the merged reduction. -/
theorem tail_262144 (K : ℕ) :
    (∑ i ∈ Finset.Icc 262144 K, (1 : ℝ)/a i) < 1/3000 := by
  refine (tail_le (by decide : 8 ≤ 262144)).trans_lt ?_
  unfold majorant
  norm_num only [Nat.cast_ofNat]
  rw [show Real.log (262144 : ℝ) = 18*Real.log 2 by
    rw [show (262144 : ℝ) = 2^18 by norm_num, Real.log_pow]; norm_num]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  field_simp
  linarith

end OMA.A38107Tail


namespace OMA.A38107Counts
open OeisA38107
open scoped BigOperators

private def wheel : ℕ := 3350850684932979117652665123754814942022584063591740702576779884286208799035732771005626138126763314259280802118502282445926550135522251856727692533193070412811083330325659322041700029792166250734253390513754466045711240338462701034020262992581378423147276636643647155396305352541105541439434840109915068285430675068591638581980604162940383356586739198268782104924614076605793562865241982176207428620969776803149467431386807972438247689158656000000000000000000000000000000000000000000000000000000000000000

private theorem wheel_valid : wheel = Nat.factorial 255 := by decide +kernel

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 255 then decide (Nat.Prime n) else n.gcd wheel == 1

private theorem testPrime_correct {n : ℕ} (hn : n < 65536) :
    testPrime n = true ↔ n.Prime := by
  by_cases hsmall : n ≤ 255
  · simp [testPrime, hsmall]
  · simp only [testPrime, if_neg hsmall, beq_iff_eq, wheel_valid]
    constructor
    · intro h
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm hms hdiv ↦ ?_⟩
      have hroot : Nat.sqrt n < 256 := Nat.sqrt_lt'.mpr hn
      have hmfact : m ∣ Nat.factorial 255 := Nat.dvd_factorial (by omega) (by omega)
      have hg := Nat.dvd_gcd hdiv hmfact
      rw [h, Nat.dvd_one] at hg
      omega
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun hd ↦ hsmall (hp.dvd_factorial.mp hd))

private def blockCount (i : ℕ) : ℕ :=
  ((List.range (2*i+1)).filter (fun t ↦ testPrime (i^2+t))).length

private theorem square_succ (i : ℕ) : (i+1)^2 = i^2+(2*i+1) := by ring

private theorem blockCount_correct {i : ℕ} (hi : i < 255) :
    blockCount i = ((Finset.Ico (i^2) ((i+1)^2)).filter Nat.Prime).card := by
  have hd : ((List.range (2*i+1)).filter (fun t ↦ testPrime (i^2+t))).Nodup :=
    (List.nodup_range).filter _
  unfold blockCount
  rw [← List.toFinset_card_of_nodup hd, List.toFinset_filter, List.toFinset_range]
  apply Finset.card_bij (fun t _ ↦ i^2+t)
  · intro t ht
    obtain ⟨ht, htest⟩ := Finset.mem_filter.mp ht
    have hlt := Finset.mem_range.mp ht
    have hupper : (i+1)^2 ≤ 65536 := by
      exact (Nat.pow_le_pow_left (by omega : i+1 ≤ 256) 2).trans (by decide)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩,
      testPrime_correct (by rw [square_succ] at hupper; omega) |>.mp htest⟩
    rw [square_succ]
    omega
  · intro t _ u _ h
    omega
  · intro t ht
    obtain ⟨ht,hp⟩ := Finset.mem_filter.mp ht
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ht
    have hupper : (i+1)^2 ≤ 65536 :=
      (Nat.pow_le_pow_left (by omega : i+1 ≤ 256) 2).trans (by decide)
    rw [square_succ] at hu
    have hrestore : i^2+(t-i^2) = t := by omega
    refine ⟨t-i^2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hrestore⟩
    rw [hrestore]
    exact (testPrime_correct (by rw [square_succ] at hupper; omega)).mpr hp

private theorem count_succ (i : ℕ) (hi : i < 255) : a (i+1) = a i + blockCount i := by
  classical
  rw [blockCount_correct hi]
  have hmono : i^2 ≤ (i+1)^2 := Nat.pow_le_pow_left (by omega) _
  have he :
      Nat.primesBelow ((i+1)^2) =
        Nat.primesBelow (i^2) ∪ ((Finset.Ico (i^2) ((i+1)^2)).filter Nat.Prime) := by
    ext p
    simp only [Nat.mem_primesBelow, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hp,hpprime⟩
      by_cases h : p < i^2
      · exact Or.inl ⟨h,hpprime⟩
      · exact Or.inr ⟨⟨by omega,hp⟩,hpprime⟩
    · rintro (⟨hp,hpprime⟩ | ⟨⟨_,hp⟩,hpprime⟩)
      · exact ⟨hp.trans_le hmono,hpprime⟩
      · exact ⟨hp,hpprime⟩
  have hd : Disjoint (Nat.primesBelow (i^2)) ((Finset.Ico (i^2) ((i+1)^2)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (not_le_of_gt (Nat.mem_primesBelow.mp hp).1)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
  unfold a
  rw [he, Finset.card_union_of_disjoint hd]

/-- Cumulative prime counts at the squares used by the finite inequalities. -/
def counts : Array ℕ := #[
  0, 0, 2, 4, 6, 9, 11, 15, 18, 22, 25, 30,
  34, 39, 44, 48, 54, 61, 66, 72, 78, 85, 92, 99,
  105, 114, 122, 129, 137, 146, 154, 162, 172, 181, 191, 200,
  210, 219, 228, 240, 251, 263, 274, 283, 295, 306, 319, 329,
  342, 357, 367, 378, 393, 409, 421, 434, 445, 457, 474, 487,
  503, 519, 532, 549, 564, 578, 594, 609, 624, 641, 654, 675,
  690, 705, 722, 739, 757, 779, 793, 811, 834, 847, 867, 886,
  906, 923, 939, 960, 982, 1000, 1018, 1038, 1058, 1077, 1100, 1121,
  1142, 1163, 1185, 1208, 1229, 1252, 1274, 1294, 1315, 1336, 1357, 1381,
  1400, 1423, 1447, 1471, 1498, 1523, 1547, 1572, 1594, 1617, 1646, 1667,
  1686, 1715, 1743, 1766, 1796, 1821, 1848, 1877, 1900, 1924, 1948, 1976,
  2004, 2032, 2057, 2088, 2118, 2141, 2163, 2190, 2223, 2248, 2281, 2310,
  2334, 2366, 2392, 2426, 2456, 2489, 2515, 2547, 2580, 2607, 2637, 2672,
  2702, 2729, 2757, 2788, 2818, 2851, 2883, 2915, 2951, 2980, 3010, 3043,
  3076, 3107, 3145, 3178, 3211, 3241, 3274, 3302, 3338, 3377, 3407, 3436,
  3476, 3512, 3551, 3585, 3625, 3656, 3695, 3731, 3765, 3795, 3834, 3868,
  3908, 3945, 3986, 4018, 4052, 4089, 4127, 4164, 4203, 4236, 4271, 4313,
  4352, 4396, 4436, 4480, 4515, 4551, 4589, 4627, 4669, 4707, 4743, 4781,
  4821, 4857, 4899, 4942, 4978, 5022, 5065, 5106, 5152, 5191, 5229, 5274,
  5318, 5356, 5397, 5442, 5483, 5522, 5570, 5611, 5652, 5698, 5743, 5792,
  5835, 5882, 5926, 5968, 6018, 6059, 6101, 6147, 6186, 6232, 6275, 6320,
  6365, 6414, 6454, 6495]

private theorem counts_check_0 : ∀ i : Fin 8,
    counts[0+i.val]! + blockCount (0+i.val) = counts[0+i.val+1]! := by
  decide +kernel

private theorem counts_check_8 : ∀ i : Fin 8,
    counts[8+i.val]! + blockCount (8+i.val) = counts[8+i.val+1]! := by
  decide +kernel

private theorem counts_check_16 : ∀ i : Fin 8,
    counts[16+i.val]! + blockCount (16+i.val) = counts[16+i.val+1]! := by
  decide +kernel

private theorem counts_check_24 : ∀ i : Fin 8,
    counts[24+i.val]! + blockCount (24+i.val) = counts[24+i.val+1]! := by
  decide +kernel

private theorem counts_check_32 : ∀ i : Fin 8,
    counts[32+i.val]! + blockCount (32+i.val) = counts[32+i.val+1]! := by
  decide +kernel

private theorem counts_check_40 : ∀ i : Fin 8,
    counts[40+i.val]! + blockCount (40+i.val) = counts[40+i.val+1]! := by
  decide +kernel

private theorem counts_check_48 : ∀ i : Fin 8,
    counts[48+i.val]! + blockCount (48+i.val) = counts[48+i.val+1]! := by
  decide +kernel

private theorem counts_check_56 : ∀ i : Fin 8,
    counts[56+i.val]! + blockCount (56+i.val) = counts[56+i.val+1]! := by
  decide +kernel

private theorem counts_check_64 : ∀ i : Fin 8,
    counts[64+i.val]! + blockCount (64+i.val) = counts[64+i.val+1]! := by
  decide +kernel

private theorem counts_check_72 : ∀ i : Fin 8,
    counts[72+i.val]! + blockCount (72+i.val) = counts[72+i.val+1]! := by
  decide +kernel

private theorem counts_check_80 : ∀ i : Fin 8,
    counts[80+i.val]! + blockCount (80+i.val) = counts[80+i.val+1]! := by
  decide +kernel

private theorem counts_check_88 : ∀ i : Fin 8,
    counts[88+i.val]! + blockCount (88+i.val) = counts[88+i.val+1]! := by
  decide +kernel

private theorem counts_check_96 : ∀ i : Fin 8,
    counts[96+i.val]! + blockCount (96+i.val) = counts[96+i.val+1]! := by
  decide +kernel

private theorem counts_check_104 : ∀ i : Fin 8,
    counts[104+i.val]! + blockCount (104+i.val) = counts[104+i.val+1]! := by
  decide +kernel

private theorem counts_check_112 : ∀ i : Fin 8,
    counts[112+i.val]! + blockCount (112+i.val) = counts[112+i.val+1]! := by
  decide +kernel

private theorem counts_check_120 : ∀ i : Fin 8,
    counts[120+i.val]! + blockCount (120+i.val) = counts[120+i.val+1]! := by
  decide +kernel

private theorem counts_check_128 : ∀ i : Fin 8,
    counts[128+i.val]! + blockCount (128+i.val) = counts[128+i.val+1]! := by
  decide +kernel

private theorem counts_check_136 : ∀ i : Fin 8,
    counts[136+i.val]! + blockCount (136+i.val) = counts[136+i.val+1]! := by
  decide +kernel

private theorem counts_check_144 : ∀ i : Fin 8,
    counts[144+i.val]! + blockCount (144+i.val) = counts[144+i.val+1]! := by
  decide +kernel

private theorem counts_check_152 : ∀ i : Fin 8,
    counts[152+i.val]! + blockCount (152+i.val) = counts[152+i.val+1]! := by
  decide +kernel

private theorem counts_check_160 : ∀ i : Fin 8,
    counts[160+i.val]! + blockCount (160+i.val) = counts[160+i.val+1]! := by
  decide +kernel

private theorem counts_check_168 : ∀ i : Fin 8,
    counts[168+i.val]! + blockCount (168+i.val) = counts[168+i.val+1]! := by
  decide +kernel

private theorem counts_check_176 : ∀ i : Fin 8,
    counts[176+i.val]! + blockCount (176+i.val) = counts[176+i.val+1]! := by
  decide +kernel

private theorem counts_check_184 : ∀ i : Fin 8,
    counts[184+i.val]! + blockCount (184+i.val) = counts[184+i.val+1]! := by
  decide +kernel

private theorem counts_check_192 : ∀ i : Fin 8,
    counts[192+i.val]! + blockCount (192+i.val) = counts[192+i.val+1]! := by
  decide +kernel

private theorem counts_check_200 : ∀ i : Fin 8,
    counts[200+i.val]! + blockCount (200+i.val) = counts[200+i.val+1]! := by
  decide +kernel

private theorem counts_check_208 : ∀ i : Fin 8,
    counts[208+i.val]! + blockCount (208+i.val) = counts[208+i.val+1]! := by
  decide +kernel

private theorem counts_check_216 : ∀ i : Fin 8,
    counts[216+i.val]! + blockCount (216+i.val) = counts[216+i.val+1]! := by
  decide +kernel

private theorem counts_check_224 : ∀ i : Fin 8,
    counts[224+i.val]! + blockCount (224+i.val) = counts[224+i.val+1]! := by
  decide +kernel

private theorem counts_check_232 : ∀ i : Fin 8,
    counts[232+i.val]! + blockCount (232+i.val) = counts[232+i.val+1]! := by
  decide +kernel

private theorem counts_check_240 : ∀ i : Fin 8,
    counts[240+i.val]! + blockCount (240+i.val) = counts[240+i.val+1]! := by
  decide +kernel

private theorem counts_check_248 : ∀ i : Fin 7,
    counts[248+i.val]! + blockCount (248+i.val) = counts[248+i.val+1]! := by
  decide +kernel

private theorem counts_check (i : ℕ) (hi : i < 255) :
    counts[i]! + blockCount i = counts[i+1]! := by
  by_cases h0 : i < 8
  · simpa only [Nat.zero_add, Fin.val_mk] using counts_check_0 ⟨i,h0⟩
  by_cases h8 : i < 16
  · have h := counts_check_8 ⟨i-8, by omega⟩
    simpa only [show 8+(i-8)=i by omega] using h
  by_cases h16 : i < 24
  · have h := counts_check_16 ⟨i-16, by omega⟩
    simpa only [show 16+(i-16)=i by omega] using h
  by_cases h24 : i < 32
  · have h := counts_check_24 ⟨i-24, by omega⟩
    simpa only [show 24+(i-24)=i by omega] using h
  by_cases h32 : i < 40
  · have h := counts_check_32 ⟨i-32, by omega⟩
    simpa only [show 32+(i-32)=i by omega] using h
  by_cases h40 : i < 48
  · have h := counts_check_40 ⟨i-40, by omega⟩
    simpa only [show 40+(i-40)=i by omega] using h
  by_cases h48 : i < 56
  · have h := counts_check_48 ⟨i-48, by omega⟩
    simpa only [show 48+(i-48)=i by omega] using h
  by_cases h56 : i < 64
  · have h := counts_check_56 ⟨i-56, by omega⟩
    simpa only [show 56+(i-56)=i by omega] using h
  by_cases h64 : i < 72
  · have h := counts_check_64 ⟨i-64, by omega⟩
    simpa only [show 64+(i-64)=i by omega] using h
  by_cases h72 : i < 80
  · have h := counts_check_72 ⟨i-72, by omega⟩
    simpa only [show 72+(i-72)=i by omega] using h
  by_cases h80 : i < 88
  · have h := counts_check_80 ⟨i-80, by omega⟩
    simpa only [show 80+(i-80)=i by omega] using h
  by_cases h88 : i < 96
  · have h := counts_check_88 ⟨i-88, by omega⟩
    simpa only [show 88+(i-88)=i by omega] using h
  by_cases h96 : i < 104
  · have h := counts_check_96 ⟨i-96, by omega⟩
    simpa only [show 96+(i-96)=i by omega] using h
  by_cases h104 : i < 112
  · have h := counts_check_104 ⟨i-104, by omega⟩
    simpa only [show 104+(i-104)=i by omega] using h
  by_cases h112 : i < 120
  · have h := counts_check_112 ⟨i-112, by omega⟩
    simpa only [show 112+(i-112)=i by omega] using h
  by_cases h120 : i < 128
  · have h := counts_check_120 ⟨i-120, by omega⟩
    simpa only [show 120+(i-120)=i by omega] using h
  by_cases h128 : i < 136
  · have h := counts_check_128 ⟨i-128, by omega⟩
    simpa only [show 128+(i-128)=i by omega] using h
  by_cases h136 : i < 144
  · have h := counts_check_136 ⟨i-136, by omega⟩
    simpa only [show 136+(i-136)=i by omega] using h
  by_cases h144 : i < 152
  · have h := counts_check_144 ⟨i-144, by omega⟩
    simpa only [show 144+(i-144)=i by omega] using h
  by_cases h152 : i < 160
  · have h := counts_check_152 ⟨i-152, by omega⟩
    simpa only [show 152+(i-152)=i by omega] using h
  by_cases h160 : i < 168
  · have h := counts_check_160 ⟨i-160, by omega⟩
    simpa only [show 160+(i-160)=i by omega] using h
  by_cases h168 : i < 176
  · have h := counts_check_168 ⟨i-168, by omega⟩
    simpa only [show 168+(i-168)=i by omega] using h
  by_cases h176 : i < 184
  · have h := counts_check_176 ⟨i-176, by omega⟩
    simpa only [show 176+(i-176)=i by omega] using h
  by_cases h184 : i < 192
  · have h := counts_check_184 ⟨i-184, by omega⟩
    simpa only [show 184+(i-184)=i by omega] using h
  by_cases h192 : i < 200
  · have h := counts_check_192 ⟨i-192, by omega⟩
    simpa only [show 192+(i-192)=i by omega] using h
  by_cases h200 : i < 208
  · have h := counts_check_200 ⟨i-200, by omega⟩
    simpa only [show 200+(i-200)=i by omega] using h
  by_cases h208 : i < 216
  · have h := counts_check_208 ⟨i-208, by omega⟩
    simpa only [show 208+(i-208)=i by omega] using h
  by_cases h216 : i < 224
  · have h := counts_check_216 ⟨i-216, by omega⟩
    simpa only [show 216+(i-216)=i by omega] using h
  by_cases h224 : i < 232
  · have h := counts_check_224 ⟨i-224, by omega⟩
    simpa only [show 224+(i-224)=i by omega] using h
  by_cases h232 : i < 240
  · have h := counts_check_232 ⟨i-232, by omega⟩
    simpa only [show 232+(i-232)=i by omega] using h
  by_cases h240 : i < 248
  · have h := counts_check_240 ⟨i-240, by omega⟩
    simpa only [show 240+(i-240)=i by omega] using h
  have h := counts_check_248 ⟨i-248, by omega⟩
  simpa only [show 248+(i-248)=i by omega] using h

/-- The array values agree with the pinned definition. -/
theorem count_at {i : ℕ} (hi : i ≤ 255) : a i = counts[i]! := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [count_succ i (by omega), ih (by omega)]
    exact counts_check i (by omega)

end OMA.A38107Counts



namespace OMA.A38107Tail

open OeisA38107
open scoped BigOperators

private def certifiedSum (j k : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc j k, (1 : ℚ) / (OMA.A38107Counts.counts[i]! : ℚ)

private theorem certifiedSum_correct {j k : ℕ} (hk : k ≤ 255) :
    (∑ i ∈ Finset.Icc j k, (1 : ℝ) / a i) = (certifiedSum j k : ℝ) := by
  unfold certifiedSum
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [OMA.A38107Counts.count_at ((Finset.mem_Icc.mp hi).2.trans hk)]

private theorem prefix_255 :
    (∑ i ∈ Finset.Icc 5 255, (1 : ℝ)/a i) < 92/100 := by
  rw [certifiedSum_correct (by decide : 255 ≤ 255)]
  calc
    _ < ((92/100 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr (show certifiedSum 5 255 < 92/100 from by decide +kernel)
    _ = _ := by norm_num

private theorem total_tail_5 (K : ℕ) : (∑ i ∈ Finset.Icc 5 K, (1 : ℝ)/a i) < 1 := by
  have hsub : Finset.Icc 5 K ⊆ Finset.Icc 5 255 ∪ Finset.Icc 256 K := by
    intro i hi
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
    by_cases h : i ≤ 255
    · exact Finset.mem_union.mpr (.inl (Finset.mem_Icc.mpr ⟨hl,h⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_Icc.mpr ⟨by omega,hr⟩))
  have hd : Disjoint (Finset.Icc 5 255) (Finset.Icc 256 K) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have h₁ := (Finset.mem_Icc.mp hi).2
    have h₂ := (Finset.mem_Icc.mp hj).1
    omega
  calc
    _ ≤ ∑ i ∈ Finset.Icc 5 255 ∪ Finset.Icc 256 K, (1 : ℝ)/a i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ by positivity)
    _ = _ := Finset.sum_union hd
    _ < 92/100 + 20/255 := add_lt_add_of_lt_of_le prefix_255 (tail_256 K)
    _ < 1 := by norm_num

private theorem crossing_3_before : (∑ i ∈ Finset.Icc 3 17, (1 : ℝ)/a i) ≤ 1 := by
  rw [certifiedSum_correct (by decide : 17 ≤ 255)]
  exact_mod_cast (show certifiedSum 3 17 ≤ 1 from by decide +kernel)

private theorem crossing_3_after : 1 + 1/3000 ≤ (∑ i ∈ Finset.Icc 3 18, (1 : ℝ)/a i) := by
  rw [certifiedSum_correct (by decide : 18 ≤ 255)]
  calc
    _ = ((1 + 1/3000 : ℚ) : ℝ) := by norm_num
    _ ≤ _ := Rat.cast_le.mpr
      (show 1 + 1/3000 ≤ certifiedSum 3 18 from by decide +kernel)

private theorem crossing_4_before : (∑ i ∈ Finset.Icc 4 73, (1 : ℝ)/a i) ≤ 1 := by
  rw [certifiedSum_correct (by decide : 73 ≤ 255)]
  exact_mod_cast (show certifiedSum 4 73 ≤ 1 from by decide +kernel)

private theorem crossing_4_after : 1 + 1/3000 ≤ (∑ i ∈ Finset.Icc 4 74, (1 : ℝ)/a i) := by
  rw [certifiedSum_correct (by decide : 74 ≤ 255)]
  calc
    _ = ((1 + 1/3000 : ℚ) : ℝ) := by norm_num
    _ ≤ _ := Rat.cast_le.mpr
      (show 1 + 1/3000 ≤ certifiedSum 4 74 from by decide +kernel)

end OMA.A38107Tail

theorem OMA.solution : OMA.R_OeisA38107_conjecture_R2.H1 :=
  ⟨fun K ↦ ⟨OMA.A38107Tail.total_tail_5 K, OMA.A38107Tail.tail_262144 K⟩,
    OMA.A38107Tail.crossing_3_before, OMA.A38107Tail.crossing_3_after,
    OMA.A38107Tail.crossing_4_before, OMA.A38107Tail.crossing_4_after⟩

end
end
