import OMAReductions.R_Green97_green_97_variants_simkin_R3

-- Step Green97.green_97.variants.simkin.R3.H3: hypothesis H3 of reduction Green97.green_97.variants.simkin.R3
-- Credit: @para1lel
-- Explicit D4-symmetric rational primal certificate on a 32x32 grid with certified Taylor bounds on Real.log.

namespace SimkinH3Proof

private def halfTable : List (List ℕ) :=
  [
    [154, 175, 196, 218, 242, 266, 290, 314, 337, 358, 377, 394, 407, 418, 425, 429],
    [175, 191, 210, 231, 253, 275, 297, 317, 337, 354, 369, 382, 393, 401, 406, 409],
    [196, 210, 223, 244, 264, 284, 302, 320, 335, 349, 361, 371, 379, 384, 388, 390],
    [218, 231, 244, 255, 274, 291, 306, 320, 333, 343, 352, 359, 364, 368, 370, 372],
    [242, 253, 264, 274, 281, 296, 309, 319, 329, 336, 342, 346, 350, 352, 353, 354],
    [266, 275, 284, 291, 296, 300, 309, 317, 323, 328, 331, 334, 335, 337, 337, 337],
    [290, 297, 302, 306, 309, 309, 307, 313, 317, 319, 321, 322, 322, 322, 322, 322],
    [314, 317, 320, 320, 319, 317, 313, 308, 309, 310, 310, 310, 309, 308, 308, 308],
    [337, 337, 335, 333, 329, 323, 317, 309, 300, 301, 299, 298, 297, 296, 295, 294],
    [358, 354, 349, 343, 336, 328, 319, 310, 301, 290, 289, 287, 286, 284, 283, 283],
    [377, 369, 361, 352, 342, 331, 321, 310, 299, 289, 280, 277, 275, 273, 272, 272],
    [394, 382, 371, 359, 346, 334, 322, 310, 298, 287, 277, 266, 265, 264, 263, 262],
    [407, 393, 379, 364, 350, 335, 322, 309, 297, 286, 275, 265, 256, 255, 254, 253],
    [418, 401, 384, 368, 352, 337, 322, 308, 296, 284, 273, 264, 255, 246, 246, 246],
    [425, 406, 388, 370, 353, 337, 322, 308, 295, 283, 272, 263, 254, 246, 240, 238],
    [429, 409, 390, 372, 354, 337, 322, 308, 294, 283, 272, 262, 253, 246, 238, 231]
  ]

private def upTable : List (List ℤ) :=
  [
    [-7076, -5798, -4664, -3601, -2556, -1611, -747, 48, 755, 1360, 1877, 2318, 2643, 2909, 3075, 3169],
    [-5798, -4923, -3974, -3021, -2112, -1278, -508, 143, 755, 1247, 1662, 2009, 2293, 2494, 2618, 2692],
    [-4664, -3974, -3374, -2474, -1686, -956, -341, 238, 696, 1105, 1443, 1716, 1930, 2061, 2165, 2216],
    [-3601, -3021, -2474, -2033, -1314, -712, -210, 238, 636, 932, 1191, 1388, 1526, 1635, 1689, 1743],
    [-2556, -2112, -1686, -1314, -1062, -542, -112, 206, 515, 726, 903, 1019, 1134, 1191, 1219, 1247],
    [-1611, -1278, -956, -712, -542, -408, -112, 143, 331, 485, 576, 666, 696, 755, 755, 755],
    [-747, -508, -341, -210, -112, -112, -177, 16, 143, 206, 269, 300, 300, 300, 300, 300],
    [48, 143, 238, 238, 206, 143, 16, -145, -112, -80, -80, -80, -112, -145, -145, -145],
    [755, 755, 696, 636, 515, 331, 143, -112, -408, -374, -441, -475, -508, -542, -576, -610],
    [1360, 1247, 1105, 932, 726, 485, 206, -80, -374, -747, -781, -851, -886, -956, -991, -991],
    [1877, 1662, 1443, 1191, 903, 576, 269, -80, -441, -781, -1098, -1205, -1278, -1351, -1388, -1388],
    [2318, 2009, 1716, 1388, 1019, 666, 300, -80, -475, -851, -1205, -1611, -1648, -1686, -1724, -1762],
    [2643, 2293, 1930, 1526, 1134, 696, 300, -112, -508, -886, -1278, -1648, -1994, -2033, -2072, -2112],
    [2909, 2494, 2061, 1635, 1191, 755, 300, -145, -542, -956, -1351, -1686, -2033, -2392, -2392, -2392],
    [3075, 2618, 2165, 1689, 1219, 755, 300, -145, -576, -991, -1388, -1724, -2072, -2392, -2639, -2723],
    [3169, 2692, 2216, 1743, 1247, 755, 300, -145, -610, -991, -1388, -1762, -2112, -2392, -2723, -3021]
  ]

private def diagLoadTable : List ℕ :=
  [
    154, 350, 583, 856, 1169, 1526, 1913, 2338, 2775, 3234, 3690, 4146, 4585, 5012, 5410, 5776,
    6118, 6428, 6704, 6954, 7172, 7370, 7536, 7686, 7808, 7918, 8008, 8082, 8142, 8196, 8233, 8256,
    8233, 8196, 8142, 8082, 8008, 7918, 7808, 7686, 7536, 7370, 7172, 6954, 6704, 6428, 6118, 5776,
    5410, 5012, 4585, 4146, 3690, 3234, 2775, 2338, 1913, 1526, 1169, 856, 583, 350, 154, 0
  ]

private def dTable : List ℕ :=
  [
    9846, 9650, 9417, 9144, 8831, 8474, 8087, 7662, 7225, 6766, 6310, 5854, 5415, 4988, 4590, 4224,
    3882, 3572, 3296, 3046, 2828, 2630, 2464, 2314, 2192, 2082, 1992, 1918, 1858, 1804, 1767, 1744,
    1767, 1804, 1858, 1918, 1992, 2082, 2192, 2314, 2464, 2630, 2828, 3046, 3296, 3572, 3882, 4224,
    4590, 4988, 5415, 5854, 6310, 6766, 7225, 7662, 8087, 8474, 8831, 9144, 9417, 9650, 9846, 10000
  ]

private def udTable : List ℤ :=
  [
    -155, -356, -600, -894, -1243, -1655, -2123, -2663, -3250, -3906, -4604, -5354, -6134, -6955, -7787, -8618,
    -9462, -10294, -11098, -11887, -12630, -13355, -14007, -14635, -15177, -15692, -16134, -16512, -16830, -17125, -17332, -17463,
    -17332, -17125, -16830, -16512, -16134, -15692, -15177, -14635, -14007, -13355, -12630, -11887, -11098, -10294, -9462, -8618,
    -7787, -6955, -6134, -5354, -4604, -3906, -3250, -2663, -2123, -1655, -1243, -894, -600, -356, -155, 0
  ]

private def halfCell (a b : Fin 16) : ℕ :=
  (halfTable.getD a.val []).getD b.val 0

private def upCell (a b : Fin 16) : ℤ :=
  (upTable.getD a.val []).getD b.val 0

private def fold16 (i : Fin 32) : Fin 16 :=
  if h : i.val < 16 then ⟨i.val, h⟩ else ⟨31 - i.val, by omega⟩

private def pInt (i j : Fin 32) : ℕ :=
  halfCell (fold16 i) (fold16 j)

private def upInt (i j : Fin 32) : ℤ :=
  upCell (fold16 i) (fold16 j)

private def diagLoadVal (k : Fin 64) : ℕ :=
  diagLoadTable.getD k.val 0

private def dVal (k : Fin 64) : ℕ :=
  dTable.getD k.val 0

private def udVal (k : Fin 64) : ℤ :=
  udTable.getD k.val 0

private lemma fold16_rev (i : Fin 32) : fold16 (Fin.rev i) = fold16 i := by
  unfold fold16
  split_ifs with h1 h2 h2
  · exfalso; simp only [Fin.val_rev] at h1; omega
  · ext; simp only [Fin.val_rev]; omega
  · ext; simp only [Fin.val_rev]; omega
  · exfalso; simp only [Fin.val_rev] at h1; omega

private lemma sum_fold16 {α : Type*} [AddCommMonoid α] (g : Fin 16 → α) :
    (∑ i : Fin 32, g (fold16 i)) = (∑ a : Fin 16, g a) + ∑ a : Fin 16, g a := by
  have h1 : (∑ i : Fin 32, g (fold16 i)) = ∑ i : Fin (16 + 16), g (fold16 i) := rfl
  rw [h1, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun a _ => ?_
    have ha : fold16 (Fin.castAdd 16 a) = a := by
      unfold fold16
      rw [dif_pos (by simp [a.isLt])]
      ext
      simp
    rw [ha]
  · rw [← Equiv.sum_comp (Fin.revPerm (n := 16))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : fold16 (Fin.natAdd 16 (Fin.revPerm a)) = a := by
      unfold fold16
      rw [dif_neg (by simp only [Fin.val_natAdd, Fin.revPerm_apply, Fin.val_rev]; omega)]
      ext
      simp only [Fin.val_natAdd, Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [ha]

private def diagSumSingle (k : ℕ) : ℕ :=
  ∑ i : Fin 32, if h : i.val ≤ k ∧ k - i.val < 32 then pInt i ⟨k - i.val, h.2⟩ else 0

private lemma diagSum_eq_single (k : ℕ) :
    (∑ i : Fin 32, ∑ j : Fin 32, if i.val + j.val = k then pInt i j else 0) = diagSumSingle k := by
  unfold diagSumSingle
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val ≤ k ∧ k - i.val < 32
  · rw [dif_pos h]
    let j0 : Fin 32 := ⟨k - i.val, h.2⟩
    have hcond : ∀ j : Fin 32, (i.val + j.val = k) ↔ (j = j0) := by
      intro j
      constructor
      · intro hj; ext; dsimp [j0]; omega
      · intro hj; subst hj; dsimp [j0]; omega
    simp_rw [hcond]
    simp [j0]
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro hj
    exact h ⟨by omega, by omega⟩

private def polyLoNum (M s : ℕ) : ℕ :=
  24 * M ^ 4 + 24 * M ^ 3 * s + 12 * M ^ 2 * s ^ 2 + 4 * M * s ^ 3 + s ^ 4

private def polyHiNum (M s : ℕ) : ℕ :=
  600 * M ^ 5 + 600 * M ^ 4 * s + 300 * M ^ 3 * s ^ 2 + 100 * M ^ 2 * s ^ 3 +
    25 * M * s ^ 4 + 6 * s ^ 5

private def logCert (K B num den : ℕ) (c : ℤ) : Bool :=
  let M := K * B
  match c with
  | Int.ofNat s =>
      decide (num * (24 * M ^ 4) ^ K ≤ den * (polyLoNum M s) ^ K)
  | Int.negSucc s' =>
      let s := s' + 1
      decide (s ≤ M ∧ num * (polyHiNum M s) ^ K ≤ den * (600 * M ^ 5) ^ K)

private lemma exp_ge_poly4 {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 5
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_le_poly5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 100 := by
  have habs : |t| ≤ 1 := by rwa [abs_of_nonneg ht0]
  have h := Real.exp_bound habs (n := 5) (by decide)
  rw [abs_of_nonneg ht0] at h
  have hsub := (abs_le.mp h).2
  simp [Finset.sum_range_succ, Nat.factorial] at hsub
  linarith

private lemma log_le_of_cert (K B num den : ℕ) (c : ℤ)
    (hK : 0 < K) (hB : 0 < B) (hnum : 0 < num) (hden : 0 < den)
    (hcert : logCert K B num den c = true) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (c : ℝ) / (B : ℝ) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hnumR : (0 : ℝ) < num := by exact_mod_cast hnum
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hpos : (0 : ℝ) < (num : ℝ) / (den : ℝ) := div_pos hnumR hdenR
  rw [Real.log_le_iff_le_exp hpos]
  let M : ℕ := K * B
  have hM : 0 < M := Nat.mul_pos hK hB
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  cases c with
  | ofNat s =>
    have hle : num * (24 * M ^ 4) ^ K ≤ den * (polyLoNum M s) ^ K := by
      simpa [logCert, M] using hcert
    have hleR : (num : ℝ) * ((24 * (M : ℝ) ^ 4) ^ K) ≤
        (den : ℝ) * ((polyLoNum M s : ℝ) ^ K) := by
      exact_mod_cast hle
    let t : ℝ := (s : ℝ) / (M : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have hpoly : (polyLoNum M s : ℝ) / (24 * (M : ℝ) ^ 4) =
        1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 := by
      have hMne : (M : ℝ) ≠ 0 := hMR.ne'
      dsimp [polyLoNum, t]
      push_cast
      field_simp [hMne]
      ring
    have hexp1 : (polyLoNum M s : ℝ) / (24 * (M : ℝ) ^ 4) ≤ Real.exp t := by
      rw [hpoly]; exact exp_ge_poly4 ht0
    have hpow : ((polyLoNum M s : ℝ) / (24 * (M : ℝ) ^ 4)) ^ K ≤ Real.exp ((s : ℝ) / (B : ℝ)) := by
      calc
        ((polyLoNum M s : ℝ) / (24 * (M : ℝ) ^ 4)) ^ K
            ≤ (Real.exp t) ^ K := pow_le_pow_left₀ (by positivity) hexp1 K
        _ = Real.exp ((K : ℝ) * t) := by rw [← Real.exp_nat_mul]
        _ = Real.exp ((s : ℝ) / (B : ℝ)) := by
            congr 1
            dsimp [t, M]
            push_cast
            field_simp [hKR.ne', hBR.ne']
    have hrat : (num : ℝ) / (den : ℝ) ≤ ((polyLoNum M s : ℝ) / (24 * (M : ℝ) ^ 4)) ^ K := by
      rw [div_pow]
      have hd1 : (0 : ℝ) < (24 * (M : ℝ) ^ 4) ^ K := by positivity
      rw [div_le_div_iff₀ hdenR hd1]
      simpa [mul_comm] using hleR
    exact hrat.trans hpow
  | negSucc s' =>
    let s : ℕ := s' + 1
    have hboth : s ≤ M ∧ num * (polyHiNum M s) ^ K ≤ den * (600 * M ^ 5) ^ K := by
      simpa [logCert, M, s] using hcert
    have hsM : s ≤ M := hboth.1
    have hleR : (num : ℝ) * ((polyHiNum M s : ℝ) ^ K) ≤
        (den : ℝ) * ((600 * (M : ℝ) ^ 5) ^ K) := by
      exact_mod_cast hboth.2
    let t : ℝ := (s : ℝ) / (M : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]
      exact (div_le_one hMR).mpr (by exact_mod_cast hsM)
    have hpoly : (polyHiNum M s : ℝ) / (600 * (M : ℝ) ^ 5) =
        1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 100 := by
      have hMne : (M : ℝ) ≠ 0 := hMR.ne'
      dsimp [polyHiNum, t]
      push_cast
      field_simp [hMne]
      ring
    have hexp1 : Real.exp t ≤ (polyHiNum M s : ℝ) / (600 * (M : ℝ) ^ 5) := by
      rw [hpoly]; exact exp_le_poly5 ht0 ht1
    have hpow : Real.exp ((s : ℝ) / (B : ℝ)) ≤ ((polyHiNum M s : ℝ) / (600 * (M : ℝ) ^ 5)) ^ K := by
      calc
        Real.exp ((s : ℝ) / (B : ℝ))
            = Real.exp ((K : ℝ) * t) := by
                congr 1
                dsimp [t, M]
                push_cast
                field_simp [hKR.ne', hBR.ne']
        _ = (Real.exp t) ^ K := by rw [Real.exp_nat_mul]
        _ ≤ ((polyHiNum M s : ℝ) / (600 * (M : ℝ) ^ 5)) ^ K :=
            pow_le_pow_left₀ (Real.exp_pos t).le hexp1 K
    have hprod : ((num : ℝ) / (den : ℝ)) * ((polyHiNum M s : ℝ) / (600 * (M : ℝ) ^ 5)) ^ K ≤ 1 := by
      rw [div_pow, div_mul_div_comm]
      have hd1 : (0 : ℝ) < (den : ℝ) * (600 * (M : ℝ) ^ 5) ^ K := by positivity
      rw [div_le_one hd1]
      exact hleR
    have hprod2 : ((num : ℝ) / (den : ℝ)) * Real.exp ((s : ℝ) / (B : ℝ)) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left hpow hpos.le).trans hprod
    have hcast : ((Int.negSucc s' : ℤ) : ℝ) / (B : ℝ) = -((s : ℝ) / (B : ℝ)) := by
      rw [Int.cast_negSucc]
      dsimp [s]
      push_cast
      ring
    rw [hcast, Real.exp_neg]
    have h3 : (num : ℝ) / (den : ℝ) ≤ (Real.exp ((s : ℝ) / (B : ℝ)))⁻¹ * 1 :=
      (le_inv_mul_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hprod2)
    simpa only [mul_one] using h3

private lemma halfCell_pos : ∀ a b : Fin 16, 0 < halfCell a b := by decide

private lemma halfCell_symm : ∀ a b : Fin 16, halfCell a b = halfCell b a := by decide

private lemma halfCell_row_sum : ∀ a : Fin 16, (∑ b : Fin 16, halfCell a b) = 5000 := by decide

private lemma diagSum_matches : ∀ k : Fin 64, diagSumSingle k.val = diagLoadVal k := by decide

private lemma dVal_add_diagLoad : ∀ k : Fin 64, dVal k + diagLoadVal k = 10000 := by decide

private lemma dVal_pos : ∀ k : Fin 64, 0 < dVal k := by decide

private lemma p_log_certs :
    ∀ a b : Fin 16, logCert 2 10000 (32 * halfCell a b) 10000 (upCell a b) = true := by decide

private lemma d_log_certs :
    ∀ k : Fin 64, logCert 4 10000 (dVal k) 10000 (udVal k) = true := by decide

private lemma final_int_bound :
    10000 * (3 * (32 * 10000 * 10000 : ℤ) +
      4 * (∑ a : Fin 16, ∑ b : Fin 16, (halfCell a b : ℤ) * upCell a b) +
      2 * (∑ k : Fin 64, (dVal k : ℤ) * udVal k)) <
    19449 * (32 * 10000 * 10000 : ℤ) := by decide

end SimkinH3Proof

theorem OMA.solution : OMA.R_Green97_green_97_variants_simkin_R3.H3 := by
  open SimkinH3Proof in
  let p : Fin 32 → Fin 32 → ℝ := fun i j => (pInt i j : ℝ) / 10000
  let d : ℕ → ℝ := fun k => 1 - ∑ i : Fin 32, ∑ j : Fin 32, if i.val + j.val = k then p i j else 0
  let c : ℝ := 3 + ((∑ i : Fin 32, ∑ j : Fin 32, p i j * Real.log (32 * p i j)) +
    2 * ∑ k ∈ Finset.range (2 * 32), d k * Real.log (d k)) / 32
  have hp_pos : ∀ i j : Fin 32, 0 < p i j := by
    intro i j
    dsimp [p, pInt]
    have h0 : 0 < halfCell (fold16 i) (fold16 j) := halfCell_pos _ _
    positivity
  have hp_rev : ∀ i j : Fin 32, p i (Fin.rev j) = p i j := by
    intro i j
    dsimp [p, pInt]
    rw [fold16_rev]
  have hp_symm : ∀ i j : Fin 32, p i j = p j i := by
    intro i j
    dsimp [p, pInt]
    rw [halfCell_symm]
  have hp_row : ∀ i : Fin 32, ∑ j : Fin 32, p i j = 1 := by
    intro i
    dsimp [p, pInt]
    rw [sum_fold16 (fun b => (halfCell (fold16 i) b : ℝ) / 10000)]
    have hsum : (∑ b : Fin 16, (halfCell (fold16 i) b : ℝ) / 10000) = (5000 : ℝ) / 10000 := by
      rw [← Finset.sum_div]
      congr 1
      exact_mod_cast halfCell_row_sum (fold16 i)
    rw [hsum]
    norm_num
  have hp_col : ∀ j : Fin 32, ∑ i : Fin 32, p i j = 1 := by
    intro j
    calc
      ∑ i : Fin 32, p i j = ∑ i : Fin 32, p j i := Finset.sum_congr rfl fun i _ => hp_symm i j
      _ = 1 := hp_row j
  have hd_eq : ∀ k : Fin 64, d k.val = (dVal k : ℝ) / 10000 := by
    intro k
    dsimp [d, p]
    have hsum : (∑ i : Fin 32, ∑ j : Fin 32,
        if i.val + j.val = k.val then (pInt i j : ℝ) / 10000 else 0) =
        ((∑ i : Fin 32, ∑ j : Fin 32, if i.val + j.val = k.val then pInt i j else 0 : ℕ) : ℝ) / 10000 := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hsum, diagSum_eq_single, diagSum_matches]
    have hadd : (dVal k : ℝ) + (diagLoadVal k : ℝ) = 10000 := by
      exact_mod_cast dVal_add_diagLoad k
    linarith
  have hd_pos : ∀ k : ℕ, 0 < d k := by
    intro k
    by_cases hk : k < 64
    · rw [hd_eq ⟨k, hk⟩]
      have h0 : 0 < dVal ⟨k, hk⟩ := dVal_pos ⟨k, hk⟩
      positivity
    · have hzero : (∑ i : Fin 32, ∑ j : Fin 32, if i.val + j.val = k then p i j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        omega
      dsimp [d]
      rw [hzero]
      norm_num
  refine ⟨c, ⟨32, by decide, p, hp_pos, hp_row, hp_col, hp_rev, hd_pos, rfl⟩, ?_⟩
  have hP_bound :
      (∑ i : Fin 32, ∑ j : Fin 32, p i j * Real.log (32 * p i j)) ≤
        4 * ((∑ a : Fin 16, ∑ b : Fin 16, (halfCell a b : ℤ) * upCell a b : ℤ) : ℝ) / (10000 * 10000) := by
    have hterm : ∀ i j : Fin 32, p i j * Real.log (32 * p i j) ≤ p i j * ((upInt i j : ℝ) / 10000) := by
      intro i j
      refine mul_le_mul_of_nonneg_left ?_ (hp_pos i j).le
      have harg : (32 : ℝ) * p i j = ((32 * halfCell (fold16 i) (fold16 j) : ℕ) : ℝ) / (10000 : ℕ) := by
        dsimp [p, pInt]
        push_cast
        ring
      rw [harg]
      exact log_le_of_cert 2 10000 (32 * halfCell (fold16 i) (fold16 j)) 10000 (upCell (fold16 i) (fold16 j))
        (by decide) (by decide) (Nat.mul_pos (by decide) (halfCell_pos _ _)) (by decide)
        (p_log_certs (fold16 i) (fold16 j))
    calc
      (∑ i : Fin 32, ∑ j : Fin 32, p i j * Real.log (32 * p i j))
          ≤ ∑ i : Fin 32, ∑ j : Fin 32, p i j * ((upInt i j : ℝ) / 10000) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = 4 * ((∑ a : Fin 16, ∑ b : Fin 16, (halfCell a b : ℤ) * upCell a b : ℤ) : ℝ) / (10000 * 10000) := by
            have hinner : ∀ i : Fin 32,
                (∑ j : Fin 32, p i j * ((upInt i j : ℝ) / 10000)) =
                  2 * (∑ b : Fin 16, (halfCell (fold16 i) b : ℝ) * (upCell (fold16 i) b : ℝ) / (10000 * 10000)) := by
              intro i
              dsimp [p, pInt, upInt]
              rw [sum_fold16 (fun b => ((halfCell (fold16 i) b : ℝ) / 10000) * ((upCell (fold16 i) b : ℝ) / 10000))]
              rw [← two_mul]
              congr 1
              refine Finset.sum_congr rfl fun b _ => by ring
            simp_rw [hinner]
            rw [sum_fold16 (fun a => 2 * (∑ b : Fin 16, (halfCell a b : ℝ) * (upCell a b : ℝ) / (10000 * 10000)))]
            push_cast
            rw [← two_mul, ← Finset.mul_sum, ← mul_assoc,
              show (2 : ℝ) * 2 = 4 by norm_num, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun b _ => by ring
  have hD_bound :
      (∑ k ∈ Finset.range (2 * 32), d k * Real.log (d k)) ≤
        ((∑ k : Fin 64, (dVal k : ℤ) * udVal k : ℤ) : ℝ) / (10000 * 10000) := by
    rw [show (2 * 32 : ℕ) = 64 by decide, ← Fin.sum_univ_eq_sum_range]
    have hterm : ∀ k : Fin 64, d k.val * Real.log (d k.val) ≤ ((dVal k : ℝ) / 10000) * ((udVal k : ℝ) / 10000) := by
      intro k
      rw [hd_eq k]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact log_le_of_cert 4 10000 (dVal k) 10000 (udVal k)
        (by decide) (by decide) (dVal_pos k) (by decide) (d_log_certs k)
    calc
      (∑ k : Fin 64, d k.val * Real.log (d k.val))
          ≤ ∑ k : Fin 64, ((dVal k : ℝ) / 10000) * ((udVal k : ℝ) / 10000) :=
            Finset.sum_le_sum fun k _ => hterm k
      _ = ((∑ k : Fin 64, (dVal k : ℤ) * udVal k : ℤ) : ℝ) / (10000 * 10000) := by
            push_cast
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => by ring
  have hfinalR :
      (10000 : ℝ) * (3 * (32 * 10000 * 10000 : ℝ) +
        4 * ((∑ a : Fin 16, ∑ b : Fin 16, (halfCell a b : ℤ) * upCell a b : ℤ) : ℝ) +
        2 * ((∑ k : Fin 64, (dVal k : ℤ) * udVal k : ℤ) : ℝ)) <
      19449 * (32 * 10000 * 10000 : ℝ) := by
    exact_mod_cast final_int_bound
  dsimp [c]
  linarith
