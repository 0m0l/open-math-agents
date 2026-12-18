import OMAReductions.R_oeis_a337020_R2

-- Credit: @qwe75983

-- Packing coordinates adapted from Eckard Specht, https://www.packomania.com/csq/.

-- Each integer grid is checked for box size and pairwise separation in the kernel.

-- Co-authored by Gemini 4 Neon & Codex (GPT-6.2 Astra) for oeis-a337020.R2.H1
namespace Packing863

def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

def natDistSq (p q : Nat × Nat) : Nat :=
  let dx := absDiff p.1 q.1
  let dy := absDiff p.2 q.2
  dx * dx + dy * dy

def checkBoundsList (B : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | p :: ps => Nat.ble p.1 B && Nat.ble p.2 B && checkBoundsList B ps

def checkPairWith (d2 : Nat) (p : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | q :: qs => Nat.ble d2 (natDistSq p q) && checkPairWith d2 p qs

def checkPairsList (d2 : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | p :: ps => checkPairWith d2 p ps && checkPairsList d2 ps

def checkGrid (k m B : Nat) (pts : Array (Nat × Nat)) : Bool :=
  Nat.beq pts.size k &&
  checkBoundsList B pts.toList &&
  checkPairsList ((2 * m) * (2 * m)) pts.toList

def checkCase (n k m B : Nat) (pts : Array (Nat × Nat)) : Bool :=
  Nat.ble 1 m &&
  Nat.ble (1000000 * (B + 2 * m) ^ 2) (3141592 * n * m ^ 2) &&
  checkGrid k m B pts

private theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  split <;> split <;> omega

private theorem natDistSq_comm (p q : Nat × Nat) : natDistSq p q = natDistSq q p := by
  unfold natDistSq
  rw [absDiff_comm p.1 q.1, absDiff_comm p.2 q.2]

private theorem absDiff_sq_int (a b : Nat) :
    ((absDiff a b : Nat) : Int) * ((absDiff a b : Nat) : Int) = ((a : Int) - (b : Int)) ^ 2 := by
  unfold absDiff
  split
  · rename_i h
    rw [Int.ofNat_sub h, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have hneg : (b : Int) - (a : Int) = -((a : Int) - (b : Int)) := by omega
    rw [hneg, Int.neg_mul_neg]
  · rename_i h
    have h' : b ≤ a := by omega
    rw [Int.ofNat_sub h', Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem natDistSq_int (p q : Nat × Nat) :
    (natDistSq p q : Int) = ((p.1 : Int) - (q.1 : Int)) ^ 2 + ((p.2 : Int) - (q.2 : Int)) ^ 2 := by
  unfold natDistSq
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, absDiff_sq_int, absDiff_sq_int]

private theorem two_mul_sq_int (m : Nat) :
    (((2 * m) * (2 * m) : Nat) : Int) = (2 * (m : Int)) ^ 2 := by
  rw [Int.natCast_mul, Int.natCast_mul, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rfl

private theorem checkBoundsList_get (B : Nat) :
    ∀ (l : List (Nat × Nat)), checkBoundsList B l = true →
      ∀ (i : Nat) (hi : i < l.length), l[i].1 ≤ B ∧ l[i].2 ≤ B
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | p :: ps, h, i, hi => by
    simp only [checkBoundsList, Bool.and_eq_true] at h
    cases i with
    | zero =>
      exact ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2⟩
    | succ i' =>
      exact checkBoundsList_get B ps h.2 i' (Nat.lt_of_succ_lt_succ hi)

private theorem checkPairWith_get (d2 : Nat) (p : Nat × Nat) :
    ∀ (l : List (Nat × Nat)), checkPairWith d2 p l = true →
      ∀ (j : Nat) (hj : j < l.length), d2 ≤ natDistSq p l[j]
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | q :: qs, h, j, hj => by
    simp only [checkPairWith, Bool.and_eq_true] at h
    cases j with
    | zero =>
      exact Nat.le_of_ble_eq_true h.1
    | succ j' =>
      exact checkPairWith_get d2 p qs h.2 j' (Nat.lt_of_succ_lt_succ hj)

private theorem checkPairsList_get (d2 : Nat) :
    ∀ (l : List (Nat × Nat)), checkPairsList d2 l = true →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i < j →
        d2 ≤ natDistSq l[i] l[j]
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | p :: ps, h, i, j, hi, hj, hij => by
    simp only [checkPairsList, Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd hij (Nat.lt_irrefl 0)
      | succ j' =>
        exact checkPairWith_get d2 p ps h.1 j' (Nat.lt_of_succ_lt_succ hj)
    | succ i' =>
      cases j with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j' =>
        exact checkPairsList_get d2 ps h.2 i' j'
          (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hij)

theorem grid_witness (k m B : Nat) (pts : Array (Nat × Nat)) (h : checkGrid k m B pts = true) :
    ∃ g : Fin k → Fin (B + 1) × Fin (B + 1),
      ∀ i j, i ≠ j → (2 * (m : Int)) ^ 2 ≤
        (((g i).1.val : Int) - (g j).1.val) ^ 2 + (((g i).2.val : Int) - (g j).2.val) ^ 2 := by
  simp only [checkGrid, Bool.and_eq_true] at h
  have hsize : pts.toList.length = k := by
    rw [Array.length_toList]
    exact Nat.eq_of_beq_eq_true h.1.1
  have hbounds := checkBoundsList_get B pts.toList h.1.2
  have hpairs := checkPairsList_get ((2 * m) * (2 * m)) pts.toList h.2
  refine ⟨fun i =>
    let hi : i.val < pts.toList.length := hsize ▸ i.isLt
    let p := pts.toList[i.val]'hi
    let hb := hbounds i.val hi
    (⟨p.1, Nat.lt_succ_of_le hb.1⟩, ⟨p.2, Nat.lt_succ_of_le hb.2⟩), ?_⟩
  intro i j hij
  have hi : i.val < pts.toList.length := hsize ▸ i.isLt
  have hj : j.val < pts.toList.length := hsize ▸ j.isLt
  have hne : i.val ≠ j.val := fun hval => hij (Fin.ext hval)
  have hnat : (2 * m) * (2 * m) ≤ natDistSq (pts.toList[i.val]'hi) (pts.toList[j.val]'hj) := by
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt => exact hpairs i.val j.val hi hj hlt
    | inr hgt =>
      rw [natDistSq_comm]
      exact hpairs j.val i.val hj hi hgt
  have hint : (((2 * m) * (2 * m) : Nat) : Int) ≤
      (natDistSq (pts.toList[i.val]'hi) (pts.toList[j.val]'hj) : Int) :=
    Int.ofNat_le.mpr hnat
  rw [two_mul_sq_int, natDistSq_int] at hint
  exact hint

theorem h1_witness (n k m B : Nat) (pts : Array (Nat × Nat)) (h : checkCase n k m B pts = true) :
    ∃ m' B' : Nat, 0 < m' ∧ 1000000 * (B' + 2 * m') ^ 2 ≤ 3141592 * n * m' ^ 2 ∧
      ∃ g : Fin k → Fin (B' + 1) × Fin (B' + 1),
        ∀ i j, i ≠ j → (2 * (m' : Int)) ^ 2 ≤
          (((g i).1.val : Int) - (g j).1.val) ^ 2 + (((g i).2.val : Int) - (g j).2.val) ^ 2 := by
  simp only [checkCase, Bool.and_eq_true] at h
  exact ⟨m, B, Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2,
    grid_witness k m B pts h.2⟩

end Packing863



namespace Packing863

-- The inclusion of a packing certificate into a square of larger area only
-- changes the right-hand side of its scalar size inequality.
def Fits (n k : ℕ) : Prop :=
  ∃ m B : ℕ, 0 < m ∧ 1000000*(B+2*m)^2 ≤ 3141592*n*m^2 ∧
    ∃ g : Fin k → Fin (B+1) × Fin (B+1),
      ∀ i j, i ≠ j → (2*(m:ℤ))^2 ≤
        (((g i).1.val:ℤ)-(g j).1.val)^2 + (((g i).2.val:ℤ)-(g j).2.val)^2

theorem enlarge {n n' k : ℕ} (hn : n ≤ n') (h : Fits n k) : Fits n' k := by
  obtain ⟨m, B, hm, hsize, rest⟩ := h
  exact ⟨m, B, hm, hsize.trans (by gcongr), rest⟩

theorem assemble
    (pack31 : Fits 40 31)
    (pack33 : Fits 42 33)
    (pack34 : Fits 44 34)
    (pack35 : Fits 45 35)
    (pack36 : Fits 46 36)
    (pack38 : Fits 48 38)
    (pack39 : Fits 49 39)
    (pack40 : Fits 51 40)
    (pack41 : Fits 52 41)
    (pack42 : Fits 53 42)
    (pack43 : Fits 55 43)
    (pack44 : Fits 56 44)
    (pack46 : Fits 58 46)
    (pack47 : Fits 60 47)
    (pack48 : Fits 61 48)
    (pack49 : Fits 62 49)
    (pack50 : Fits 63 50)
    (pack52 : Fits 64 52)
    (pack53 : Fits 66 53)
    (pack54 : Fits 68 54)
    (pack55 : Fits 69 55)
    (pack56 : Fits 70 56)
    : OMA.R_oeis_a337020_R2.H1 := by
  intro n hn hm
  interval_cases n
  · exact pack31
  · exact enlarge (by decide : 40 ≤ 41) pack31
  · exact pack33
  · exact enlarge (by decide : 42 ≤ 43) pack33
  · exact pack34
  · exact pack35
  · exact pack36
  · exact enlarge (by decide : 46 ≤ 47) pack36
  · exact pack38
  · exact pack39
  · exact enlarge (by decide : 49 ≤ 50) pack39
  · exact pack40
  · exact pack41
  · exact pack42
  · exact enlarge (by decide : 53 ≤ 54) pack42
  · exact pack43
  · exact pack44
  · exact enlarge (by decide : 56 ≤ 57) pack44
  · exact pack46
  · exact enlarge (by decide : 58 ≤ 59) pack46
  · exact pack47
  · exact pack48
  · exact pack49
  · exact pack50
  · exact pack52
  · exact enlarge (by decide : 64 ≤ 65) pack52
  · exact pack53
  · exact enlarge (by decide : 66 ≤ 67) pack53
  · exact pack54
  · exact pack55
  · exact pack56

end Packing863


namespace Packing863

private def grid31 : Array (ℕ × ℕ) := #[
  (9209, 0), (9209, 2003), (9209, 4007), (9209, 7460), (8232, 9209), (8193, 5733),
  (7206, 7488), (7206, 0), (7206, 2003), (7177, 4007), (6190, 5762), (6179, 9209),
  (5202, 2032), (5202, 0), (5174, 4035), (5163, 7482), (4147, 9209), (3720, 5489),
  (3476, 1016), (3447, 3019), (3160, 7466), (2063, 9154), (1749, 0), (1743, 6049),
  (1727, 4046), (1721, 2003), (55, 9154), (55, 7146), (0, 977), (0, 3030),
  (0, 5062)]

private theorem cert31 : Fits 40 31 :=
  h1_witness 40 31 1000 9209 grid31 (by decide +kernel)

private def grid33 : Array (ℕ × ℕ) := #[
  (9486, 0), (9486, 2005), (9486, 4009), (9486, 6014), (9486, 9486), (8484, 7750),
  (7481, 0), (7481, 2005), (7481, 4009), (7481, 6014), (7481, 9486), (6479, 7750),
  (5477, 0), (5477, 2005), (5477, 4009), (5476, 6014), (5476, 9486), (4474, 7750),
  (3472, 4010), (3472, 2005), (3472, 0), (3471, 9486), (3470, 6015), (1992, 7494),
  (1736, 3007), (1736, 1002), (1706, 5062), (1467, 9486), (0, 0), (0, 2005),
  (0, 4010), (0, 6115), (0, 8119)]

private theorem cert33 : Fits 42 33 :=
  h1_witness 42 33 1000 9486 grid33 (by decide +kernel)

private def grid34 : Array (ℕ × ℕ) := #[
  (9757, 0), (9757, 3875), (9757, 7751), (9757, 9757), (9238, 1938), (9238, 5813),
  (7819, 519), (7819, 4395), (7819, 7232), (7819, 9238), (7300, 2457), (6401, 5813),
  (5882, 0), (5882, 3875), (5882, 7751), (5882, 9757), (5362, 1938), (4395, 5813),
  (3875, 0), (3875, 3875), (3875, 7751), (3875, 9757), (3356, 1938), (2457, 5294),
  (1938, 519), (1938, 3356), (1938, 7232), (1938, 9238), (519, 1938), (519, 5813),
  (0, 0), (0, 3875), (0, 7751), (0, 9757)]

private theorem cert34 : Fits 44 34 :=
  h1_witness 44 34 1000 9757 grid34 (by decide +kernel)

private def grid35 : Array (ℕ × ℕ) := #[
  (9889, 0), (9889, 2005), (9889, 4010), (9889, 6015), (9889, 9889), (9370, 7952),
  (7884, 0), (7884, 2005), (7884, 4010), (7884, 6015), (7884, 9889), (7365, 7952),
  (5879, 0), (5879, 2005), (5879, 4010), (5879, 6015), (5879, 9889), (5360, 7952),
  (3874, 0), (3874, 2005), (3874, 4010), (3874, 6015), (3874, 9889), (3355, 7952),
  (1937, 519), (1937, 2524), (1937, 4529), (1937, 6534), (1937, 9370), (519, 7952),
  (0, 0), (0, 2005), (0, 4010), (0, 6015), (0, 9889)]

private theorem cert35 : Fits 45 35 :=
  h1_witness 45 35 1000 9889 grid35 (by decide +kernel)

private def grid36 : Array (ℕ × ℕ) := #[
  (1002, 0), (1002, 200), (1002, 401), (1002, 601), (1002, 802), (1002, 1002),
  (802, 0), (802, 200), (802, 401), (802, 601), (802, 802), (802, 1002),
  (601, 0), (601, 200), (601, 401), (601, 601), (601, 802), (601, 1002),
  (401, 0), (401, 200), (401, 401), (401, 601), (401, 802), (401, 1002),
  (200, 0), (200, 200), (200, 401), (200, 601), (200, 802), (200, 1002),
  (0, 0), (0, 200), (0, 401), (0, 601), (0, 802), (0, 1002)]

private theorem cert36 : Fits 46 36 :=
  h1_witness 46 36 100 1002 grid36 (by decide +kernel)

private def grid38 : Array (ℕ × ℕ) := #[
  (10279, 0), (10279, 3477), (10279, 6802), (10279, 10279), (9275, 1739), (9275, 8540),
  (9152, 5140), (8270, 0), (8270, 10279), (8148, 3401), (8148, 6878), (7144, 1662),
  (7144, 5140), (7144, 8617), (6139, 3401), (6139, 6878), (6017, 0), (6017, 10279),
  (5135, 5140), (5009, 8538), (5009, 1741), (4009, 0), (4009, 10279), (4002, 6797),
  (4002, 3482), (3001, 8538), (3001, 1741), (2868, 5140), (2001, 0), (2001, 10279),
  (1868, 3398), (1868, 6881), (296, 2149), (296, 8130), (0, 163), (0, 4136),
  (0, 6143), (0, 10116)]

private theorem cert38 : Fits 48 38 :=
  h1_witness 48 38 1000 10279 grid38 (by decide +kernel)

private def grid39 : Array (ℕ × ℕ) := #[
  (1040, 0), (1040, 347), (1040, 693), (1040, 1040), (936, 173), (936, 520),
  (936, 867), (832, 0), (832, 347), (832, 693), (832, 1040), (728, 173),
  (728, 520), (728, 867), (624, 0), (624, 347), (624, 693), (624, 1040),
  (520, 173), (520, 520), (520, 867), (416, 0), (416, 347), (416, 693),
  (416, 1040), (312, 173), (312, 520), (312, 867), (208, 0), (208, 347),
  (208, 693), (208, 1040), (104, 173), (104, 520), (104, 867), (0, 0),
  (0, 347), (0, 693), (0, 1040)]

private theorem cert39 : Fits 49 39 :=
  h1_witness 49 39 100 1040 grid39 (by decide +kernel)

private def grid40 : Array (ℕ × ℕ) := #[
  (10657, 0), (10657, 3473), (10657, 7029), (10657, 10657), (9802, 8843), (9729, 5251),
  (9654, 1737), (8652, 0), (8652, 7029), (8652, 10657), (8652, 3473), (7796, 8843),
  (7724, 5251), (7649, 1737), (6646, 0), (6646, 3473), (6646, 7029), (6646, 10657),
  (5791, 8843), (5719, 5251), (5644, 1737), (4641, 7029), (4641, 10657), (4641, 0),
  (4641, 3473), (3786, 8843), (3713, 5251), (3448, 1861), (2636, 28), (2635, 10657),
  (2430, 6874), (1780, 8843), (1737, 2906), (1737, 4912), (630, 0), (213, 10444),
  (0, 1904), (0, 3909), (0, 5914), (0, 7920)]

private theorem cert40 : Fits 51 40 :=
  h1_witness 51 40 1000 10657 grid40 (by decide +kernel)

private def grid41 : Array (ℕ × ℕ) := #[
  (10781, 0), (10781, 3475), (10781, 5481), (10781, 8957), (9946, 10781), (9778, 1738),
  (9778, 7219), (8775, 0), (8775, 3475), (8775, 5481), (8775, 8957), (7940, 10781),
  (7771, 1738), (7771, 7219), (6768, 0), (6768, 3475), (6768, 5481), (6768, 8957),
  (5934, 10781), (5765, 1738), (5765, 7219), (4762, 0), (4762, 3475), (4762, 5481),
  (4762, 8957), (3927, 10781), (3759, 7219), (3759, 1738), (2756, 0), (2756, 3475),
  (2756, 5481), (2756, 8957), (1921, 10781), (1752, 1738), (1752, 7219), (1003, 4452),
  (216, 216), (0, 2714), (0, 6189), (0, 8196), (0, 10202)]

private theorem cert41 : Fits 52 41 :=
  h1_witness 52 41 1000 10781 grid41 (by decide +kernel)

private def grid42 : Array (ℕ × ℕ) := #[
  (10903, 0), (10903, 3634), (10903, 7269), (10903, 10903), (10046, 1817), (10046, 5452),
  (10046, 9086), (8894, 0), (8894, 3634), (8894, 7269), (8894, 10903), (8037, 1817),
  (8037, 5452), (8037, 9086), (6885, 0), (6885, 3634), (6885, 7269), (6885, 10903),
  (6028, 1817), (6028, 5452), (6028, 9086), (4875, 0), (4875, 3634), (4875, 7269),
  (4875, 10903), (4018, 1817), (4018, 5452), (4018, 9086), (2866, 3634), (2866, 7269),
  (2866, 0), (2866, 10903), (2009, 1817), (2009, 5452), (2009, 9086), (857, 0),
  (857, 3634), (857, 7269), (857, 10903), (0, 1817), (0, 5452), (0, 9086)]

private theorem cert42 : Fits 53 42 :=
  h1_witness 53 42 1000 10903 grid42 (by decide +kernel)

private def grid43 : Array (ℕ × ℕ) := #[
  (11144, 0), (11144, 2009), (11144, 4017), (11144, 7503), (11144, 11144), (10297, 9324),
  (10147, 5760), (9144, 10968), (9136, 7495), (9136, 0), (9136, 2008), (9136, 4016),
  (8132, 5755), (8132, 9233), (7143, 11144), (7128, 7494), (7128, 2009), (7128, 4017),
  (7128, 0), (6130, 9400), (6123, 5755), (5389, 1004), (5286, 3216), (5135, 11144),
  (5127, 7661), (4122, 9400), (4122, 5921), (3664, 2032), (3650, 0), (3450, 4029),
  (3127, 11144), (3119, 7661), (2035, 5644), (2017, 9471), (1828, 2846), (1825, 838),
  (1111, 7679), (906, 11144), (190, 4007), (0, 0), (0, 2008), (0, 6006),
  (0, 9352)]

private theorem cert43 : Fits 55 43 :=
  h1_witness 55 43 1000 11144 grid43 (by decide +kernel)

private def grid44 : Array (ℕ × ℕ) := #[
  (1126, 0), (1126, 201), (1126, 402), (1126, 603), (1126, 952), (1025, 1126),
  (1025, 778), (925, 0), (925, 201), (925, 402), (925, 952), (925, 603),
  (824, 778), (824, 1126), (724, 0), (724, 201), (724, 402), (724, 603),
  (724, 952), (623, 778), (623, 1126), (523, 201), (523, 402), (523, 0),
  (522, 952), (522, 604), (422, 1126), (377, 752), (348, 101), (348, 302),
  (345, 509), (321, 952), (208, 1126), (178, 811), (174, 0), (174, 402),
  (174, 201), (170, 610), (5, 921), (0, 1126), (0, 101), (0, 302),
  (0, 503), (0, 717)]

private theorem cert44 : Fits 56 44 :=
  h1_witness 56 44 100 1126 grid44 (by decide +kernel)

private def grid46 : Array (ℕ × ℕ) := #[
  (11498, 0), (11498, 2006), (11498, 4012), (11498, 6018), (11498, 8024), (11498, 11498),
  (10495, 9761), (9492, 0), (9492, 2006), (9492, 4012), (9492, 6018), (9492, 8024),
  (9492, 11498), (8489, 9761), (7486, 2006), (7486, 4012), (7486, 6018), (7486, 0),
  (7486, 8024), (7486, 11498), (6483, 9761), (5480, 0), (5480, 2006), (5480, 4012),
  (5480, 6018), (5480, 8024), (5480, 11498), (4477, 9761), (3474, 6018), (3474, 4012),
  (3474, 2006), (3474, 0), (3473, 11498), (3472, 8024), (2012, 9486), (1737, 5015),
  (1737, 3009), (1737, 1003), (1707, 7071), (1468, 11498), (0, 0), (0, 2006),
  (0, 4012), (0, 6018), (0, 8125), (0, 10130)]

private theorem cert46 : Fits 58 46 :=
  h1_witness 58 46 1000 11498 grid46 (by decide +kernel)

private def grid47 : Array (ℕ × ℕ) := #[
  (1172, 0), (1172, 201), (1172, 401), (1172, 602), (1172, 803), (1172, 1169),
  (1089, 986), (998, 100), (998, 301), (998, 502), (972, 823), (971, 1172),
  (873, 997), (866, 653), (824, 0), (824, 201), (798, 459), (771, 1172),
  (766, 827), (666, 1001), (665, 653), (656, 310), (624, 0), (565, 827),
  (561, 1172), (556, 484), (514, 168), (461, 998), (456, 659), (414, 342),
  (405, 0), (360, 1172), (351, 830), (314, 517), (305, 174), (251, 1004),
  (210, 688), (205, 348), (205, 0), (142, 1172), (109, 862), (104, 174),
  (100, 519), (0, 0), (0, 345), (0, 693), (0, 1030)]

private theorem cert47 : Fits 60 47 :=
  h1_witness 60 47 100 1172 grid47 (by decide +kernel)

private def grid48 : Array (ℕ × ℕ) := #[
  (11843, 0), (11843, 3475), (11843, 6950), (11843, 9893), (11226, 11841), (10840, 1737),
  (10840, 5212), (10479, 8421), (9887, 10338), (9837, 0), (9837, 3475), (9476, 6684),
  (8834, 1737), (8560, 11843), (8473, 4946), (8473, 8421), (7830, 0), (7470, 3209),
  (7470, 6684), (7470, 10159), (6467, 1471), (6467, 4946), (6467, 8421), (6380, 11843),
  (5463, 3209), (5463, 6684), (5376, 10106), (5103, 0), (4460, 4946), (4373, 8368),
  (4373, 11843), (4100, 1737), (3370, 6631), (3370, 10106), (3096, 0), (3096, 3475),
  (2367, 8368), (2367, 11843), (2093, 1737), (2006, 5159), (1364, 10106), (1090, 0),
  (1003, 3422), (1003, 6897), (4, 11611), (0, 1684), (0, 5159), (0, 8634)]

private theorem cert48 : Fits 61 48 :=
  h1_witness 61 48 1000 11843 grid48 (by decide +kernel)

private def grid49 : Array (ℕ × ℕ) := #[
  (11956, 0), (11956, 3466), (11956, 6933), (11956, 9637), (11956, 11639), (10955, 1733),
  (10955, 5199), (10481, 8285), (9980, 11956), (9955, 0), (9955, 3466), (9480, 6552),
  (9480, 10018), (8954, 1733), (8480, 4819), (8480, 8285), (7979, 11956), (7953, 0),
  (7479, 3086), (7479, 6552), (7479, 10018), (6478, 1352), (6478, 4819), (6478, 8285),
  (5978, 11956), (5478, 3086), (5478, 6552), (5478, 10018), (5003, 0), (4477, 4819),
  (4477, 8285), (4003, 1733), (3976, 11956), (3476, 6552), (3476, 10018), (3002, 0),
  (3002, 3466), (2476, 8285), (2001, 1733), (2001, 5199), (1975, 11956), (1475, 10018),
  (1001, 0), (1001, 3466), (1001, 6933), (12, 11498), (0, 1733), (0, 5199),
  (0, 8666)]

private theorem cert49 : Fits 62 49 :=
  h1_witness 62 49 1000 11956 grid49 (by decide +kernel)

private def grid50 : Array (ℕ × ℕ) := #[
  (12068, 0), (12068, 3499), (12068, 7221), (12068, 9230), (12068, 12068), (11309, 5360),
  (11079, 1750), (10645, 10649), (10077, 6948), (10058, 0), (10056, 3479), (9639, 8909),
  (9221, 12068), (9051, 5220), (9051, 1739), (8216, 10328), (8068, 6972), (8046, 3479),
  (8044, 0), (7211, 12068), (7042, 5220), (7039, 8699), (7039, 1740), (6034, 0),
  (6034, 6959), (6034, 10439), (6034, 3481), (5029, 1740), (5029, 8699), (5026, 5220),
  (4857, 12068), (4024, 0), (4022, 3479), (4000, 6972), (3852, 10328), (3017, 1739),
  (3017, 5220), (2847, 12068), (2429, 8909), (2012, 3479), (2010, 0), (1991, 6948),
  (1423, 10649), (989, 1750), (759, 5360), (0, 0), (0, 3499), (0, 7221),
  (0, 9230), (0, 12068)]

private theorem cert50 : Fits 63 50 :=
  h1_witness 63 50 1000 12068 grid50 (by decide +kernel)

private def grid52 : Array (ℕ × ℕ) := #[
  (1217, 0), (1217, 348), (1217, 695), (1217, 1043), (1116, 174), (1116, 522),
  (1116, 869), (1116, 1217), (1014, 0), (1014, 348), (1014, 695), (1014, 1043),
  (913, 174), (913, 522), (913, 869), (913, 1217), (811, 0), (811, 348),
  (811, 695), (811, 1043), (710, 174), (710, 522), (710, 869), (710, 1217),
  (608, 0), (608, 348), (608, 695), (608, 1043), (507, 174), (507, 522),
  (507, 869), (507, 1217), (406, 0), (406, 348), (406, 695), (406, 1043),
  (304, 174), (304, 522), (304, 869), (304, 1217), (203, 0), (203, 348),
  (203, 695), (203, 1043), (101, 174), (101, 522), (101, 869), (101, 1217),
  (0, 0), (0, 348), (0, 695), (0, 1043)]

private theorem cert52 : Fits 64 52 :=
  h1_witness 64 52 100 1217 grid52 (by decide +kernel)

private def grid53 : Array (ℕ × ℕ) := #[
  (1239, 0), (1239, 339), (1239, 688), (1239, 1037), (1239, 1239), (1138, 514),
  (1138, 863), (1130, 170), (1037, 688), (1037, 1037), (1037, 1239), (1030, 344),
  (1022, 0), (937, 863), (929, 519), (921, 175), (836, 1037), (836, 1239),
  (828, 693), (820, 0), (820, 349), (727, 868), (719, 175), (719, 524),
  (634, 1239), (619, 1038), (619, 0), (619, 349), (618, 699), (518, 175),
  (518, 524), (510, 869), (433, 1239), (417, 0), (417, 349), (410, 694),
  (403, 1040), (316, 175), (309, 519), (303, 865), (231, 1239), (216, 0),
  (208, 345), (202, 1040), (202, 690), (108, 170), (102, 865), (100, 516),
  (30, 1238), (0, 0), (0, 341), (0, 691), (0, 1039)]

private theorem cert53 : Fits 66 53 :=
  h1_witness 66 53 100 1239 grid53 (by decide +kernel)

private def grid54 : Array (ℕ × ℕ) := #[
  (12616, 0), (12616, 3511), (12616, 5519), (12616, 9139), (12616, 12616), (11747, 7329),
  (11642, 1756), (11612, 10877), (10608, 0), (10608, 3511), (10608, 5519), (10608, 9139),
  (10608, 12616), (9739, 7329), (9634, 1756), (9604, 10877), (8601, 0), (8601, 3511),
  (8601, 5519), (8601, 9139), (8601, 12616), (7731, 7329), (7627, 1756), (7597, 10877),
  (6593, 0), (6593, 3511), (6593, 5519), (6593, 9139), (6593, 12616), (5724, 7329),
  (5619, 1756), (5589, 10877), (4585, 0), (4585, 3511), (4585, 5519), (4585, 12616),
  (4569, 9148), (3716, 7331), (3611, 1756), (3415, 10791), (2583, 5673), (2577, 0),
  (2577, 12616), (2498, 3633), (1739, 7679), (1739, 9687), (1604, 1756), (766, 4820),
  (570, 12616), (126, 126), (0, 2964), (0, 6675), (0, 8683), (0, 10691)]

private theorem cert54 : Fits 68 54 :=
  h1_witness 68 54 1000 12616 grid54 (by decide +kernel)

private def grid55 : Array (ℕ × ℕ) := #[
  (12723, 0), (12723, 3515), (12723, 5520), (12723, 9035), (12723, 12723), (11937, 10879),
  (11759, 1758), (11759, 7277), (10718, 0), (10718, 3515), (10718, 5520), (10718, 9035),
  (10718, 12723), (9933, 10879), (9754, 1758), (9754, 7277), (8714, 0), (8714, 3515),
  (8714, 5520), (8714, 9035), (8714, 12723), (7928, 10879), (7750, 7277), (7750, 1758),
  (6709, 0), (6709, 3515), (6709, 5520), (6709, 9035), (6709, 12723), (5923, 10879),
  (5745, 1758), (5745, 7277), (4705, 0), (4705, 5520), (4705, 9035), (4705, 3515),
  (4705, 12723), (3919, 10879), (3741, 1758), (3741, 7277), (2700, 0), (2700, 3515),
  (2700, 5520), (2700, 9035), (2700, 12723), (1914, 10879), (1736, 1758), (1736, 7277),
  (964, 4517), (127, 127), (127, 12596), (0, 2760), (0, 6275), (0, 8279),
  (0, 10284)]

private theorem cert55 : Fits 69 55 :=
  h1_witness 69 55 1000 12723 grid55 (by decide +kernel)

private def grid56 : Array (ℕ × ℕ) := #[
  (12829, 0), (12829, 3665), (12829, 7331), (12829, 10996), (12020, 1833), (12020, 5498),
  (12020, 9164), (12020, 12829), (10826, 0), (10826, 3665), (10826, 7331), (10826, 10996),
  (10017, 12829), (10017, 1833), (10017, 5498), (10017, 9164), (8822, 0), (8822, 3665),
  (8822, 7331), (8822, 10996), (8013, 1833), (8013, 5498), (8013, 9164), (8013, 12829),
  (6819, 3665), (6819, 7331), (6819, 10996), (6819, 0), (6010, 12829), (6010, 1833),
  (6010, 5498), (6010, 9164), (4816, 0), (4816, 3665), (4816, 7331), (4816, 10996),
  (4007, 1833), (4007, 5498), (4007, 9164), (4007, 12829), (2812, 3665), (2812, 7331),
  (2812, 10996), (2812, 0), (2003, 1833), (2003, 5498), (2003, 9164), (2003, 12829),
  (809, 0), (809, 3665), (809, 7331), (809, 10996), (0, 1833), (0, 5498),
  (0, 9164), (0, 12829)]

private theorem cert56 : Fits 70 56 :=
  h1_witness 70 56 1000 12829 grid56 (by decide +kernel)

end Packing863

open Packing863

theorem OMA.solution : OMA.R_oeis_a337020_R2.H1 :=
  assemble cert31 cert33 cert34 cert35 cert36 cert38 cert39 cert40 cert41 cert42 cert43 cert44 cert46 cert47 cert48 cert49 cert50 cert52 cert53 cert54 cert55 cert56
