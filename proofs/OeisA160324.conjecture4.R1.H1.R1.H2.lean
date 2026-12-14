import OMAReductions.R_OeisA160324_conjecture4_R1_H1_R1

/-! Similitude covering proof for OeisA160324.conjecture4.R1.H1.R1.H2. -/

-- Step OeisA160324.conjecture4.R1.H1.R1.H2: hypothesis H2 of reduction OeisA160324.conjecture4.R1.H1.R1
-- Credit: @aren209

private abbrev V3 := ℤ × ℤ × ℤ

private structure Mat where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  b0 : ℤ
  b1 : ℤ
  b2 : ℤ
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  deriving Inhabited, DecidableEq

private structure Rule where
  oi : ℕ
  m1 : ℕ
  g1 : Bool
  m2 : ℕ
  g2 : Bool
  c2 : ℤ
  d2 : ℤ
  m3 : ℕ
  c3a : ℤ
  d3a : ℤ
  e3a : ℤ
  c3b : ℤ
  d3b : ℤ
  e3b : ℤ
  deriving Inhabited, DecidableEq

private def matsList : List Mat :=
  [⟨-10,-8,-4,192,-6,-24,32,-8,38⟩, ⟨-14,-8,2,168,-15,-33,56,-1,37⟩,
   ⟨-10,-8,4,192,-6,24,-32,8,38⟩, ⟨14,-7,-7,192,9,21,-16,-13,35⟩,
   ⟨14,-7,-7,120,-9,57,-88,-13,17⟩, ⟨14,-7,-7,72,24,-54,104,2,20⟩,
   ⟨-10,-6,10,48,-30,-48,112,0,14⟩, ⟨10,-6,10,192,15,3,-32,15,31⟩,
   ⟨-14,-5,-11,168,-24,6,-56,-14,28⟩, ⟨34,-5,-1,72,24,-54,56,14,28⟩,
   ⟨30,-3,-9,144,15,45,0,-21,21⟩, ⟨14,-3,-13,168,24,6,56,-18,20⟩,
   ⟨-14,-3,13,0,-39,-27,112,-3,13⟩, ⟨-30,-3,9,72,-39,-9,72,3,33⟩,
   ⟨30,-3,9,144,15,-45,0,21,21⟩, ⟨-14,-3,13,168,15,33,-56,21,7⟩,
   ⟨-10,-2,-14,144,-30,0,-80,-16,14⟩, ⟨-14,0,-14,192,6,-24,16,-24,-2⟩,
   ⟨42,0,0,0,6,72,0,-24,6⟩, ⟨42,0,0,0,-21,63,0,-21,-21⟩,
   ⟨-42,0,0,0,-21,-63,0,-21,21⟩, ⟨-14,0,-14,120,33,-15,88,-15,-11⟩,
   ⟨14,0,-14,0,42,0,112,0,14⟩, ⟨-42,0,0,0,42,0,0,0,-42⟩,
   ⟨-42,0,0,0,-21,63,0,21,21⟩, ⟨30,3,-9,72,24,54,72,-18,12⟩,
   ⟨30,3,9,72,-39,9,72,3,-33⟩, ⟨-30,3,9,144,15,45,0,21,-21⟩,
   ⟨-34,5,-1,72,24,54,56,14,-28⟩, ⟨30,6,0,144,-30,0,0,0,-42⟩,
   ⟨14,7,7,0,-21,63,112,-7,-7⟩, ⟨-14,7,-7,-168,0,42,56,14,28⟩,
   ⟨-14,8,-2,0,6,72,112,8,-2⟩]

private def rulesList : List Rule :=
  [⟨1,23,true,23,true,1,0,23,1,0,0,1,0,0⟩,
   ⟨3,29,true,29,true,1,0,29,1,0,0,1,0,0⟩,
   ⟨0,18,true,32,true,1,0,32,1,0,0,3,1,0⟩,
   ⟨2,0,false,18,true,1,1,18,1,1,0,1,0,0⟩,
   ⟨0,22,true,22,true,1,0,22,1,0,0,1,0,0⟩,
   ⟨2,6,false,18,true,5,1,18,5,1,0,1,0,0⟩,
   ⟨2,18,false,19,true,1,0,19,1,0,0,24,7,0⟩,
   ⟨0,14,false,24,true,5,7,24,5,7,0,1,0,0⟩,
   ⟨2,10,false,20,true,5,7,20,5,7,0,1,0,0⟩,
   ⟨0,9,false,25,true,1,0,31,3,3,4,1,0,0⟩,
   ⟨0,3,true,5,true,35,54,5,35,54,0,1,0,0⟩,
   ⟨2,2,true,30,true,1,0,30,1,0,0,38,7,0⟩,
   ⟨0,28,true,2,true,7,3,2,7,3,0,7,4,0⟩,
   ⟨2,4,true,13,true,17,9,13,17,9,0,13,3,0⟩,
   ⟨0,7,true,21,true,31,15,21,31,15,0,1,1,0⟩,
   ⟨2,8,true,26,true,1,0,26,1,0,0,28,33,0⟩,
   ⟨2,16,true,17,true,7,12,17,7,12,0,7,1,0⟩,
   ⟨0,11,true,15,true,1,0,15,1,0,0,1,1,0⟩,
   ⟨2,1,false,18,true,5,2,18,5,2,0,1,0,0⟩,
   ⟨0,11,true,27,true,1,0,27,1,0,0,20,21,0⟩,
   ⟨2,12,false,18,true,13,2,18,13,2,0,1,0,0⟩]

private def ruleTable : List ℕ :=
  [2, 0, 3, 1, 4, 0, 5, 1, 10, 0, 6, 1, 2, 0, 3, 1, 4, 0, 5, 1, 7, 0, 11, 1,
   2, 0, 3, 1, 4, 0, 5, 1, 12, 0, 8, 1, 2, 0, 3, 1, 4, 0, 5, 1, 12, 0, 13, 1,
   2, 0, 3, 1, 4, 0, 5, 1, 7, 0, 11, 1, 2, 0, 3, 1, 4, 0, 5, 1, 10, 0, 6, 1,
   2, 0, 3, 1, 4, 0, 5, 1, 12, 0, 13, 1, 2, 0, 3, 1, 4, 0, 5, 1, 12, 0, 8, 1,
   14, 0, 6, 1, 7, 0, 15, 1, 2, 0, 3, 1, 7, 0, 11, 1, 10, 0, 6, 1, 2, 0, 3, 1,
   17, 0, 8, 1, 9, 0, 13, 1, 2, 0, 3, 1, 19, 0, 16, 1, 9, 0, 8, 1, 2, 0, 3, 1,
   7, 0, 11, 1, 10, 0, 6, 1, 2, 0, 3, 1, 14, 0, 6, 1, 7, 0, 15, 1, 2, 0, 3, 1,
   19, 0, 16, 1, 9, 0, 8, 1, 2, 0, 3, 1, 17, 0, 8, 1, 9, 0, 13, 1, 2, 0, 3, 1,
   4, 0, 5, 1, 2, 0, 3, 1, 14, 0, 6, 1, 4, 0, 5, 1, 2, 0, 3, 1, 7, 0, 20, 1,
   4, 0, 5, 1, 2, 0, 3, 1, 9, 0, 8, 1, 4, 0, 5, 1, 2, 0, 3, 1, 9, 0, 18, 1,
   4, 0, 5, 1, 2, 0, 3, 1, 7, 0, 20, 1, 4, 0, 5, 1, 2, 0, 3, 1, 14, 0, 6, 1,
   4, 0, 5, 1, 2, 0, 3, 1, 9, 0, 18, 1, 4, 0, 5, 1, 2, 0, 3, 1, 9, 0, 8, 1]

private def matNormOk (m : Mat) : Bool :=
  (24 * m.a0 ^ 2 + m.b0 ^ 2 + 3 * m.c0 ^ 2 == 1764 * 24) &&
  (24 * m.a1 ^ 2 + m.b1 ^ 2 + 3 * m.c1 ^ 2 == 1764) &&
  (24 * m.a2 ^ 2 + m.b2 ^ 2 + 3 * m.c2 ^ 2 == 1764 * 3) &&
  (24 * m.a0 * m.a1 + m.b0 * m.b1 + 3 * m.c0 * m.c1 == 0) &&
  (24 * m.a0 * m.a2 + m.b0 * m.b2 + 3 * m.c0 * m.c2 == 0) &&
  (24 * m.a1 * m.a2 + m.b1 * m.b2 + 3 * m.c1 * m.c2 == 0)

private def matCongOk (m : Mat) (idx : ℕ) : Bool :=
  let rx : ℤ := (idx / 24 : ℕ)
  let ry : ℤ := ((idx % 24) / 6 : ℕ)
  let rz : ℤ := (idx % 6 : ℕ)
  let B : ℤ := 6 * ry - 1
  let C : ℤ := 4 * rz - 1
  (m.a0 % 2 == 0) && (m.b0 % 12 == 0) && (m.b1 % 3 == 0) &&
  (m.b2 % 3 == 0) && (m.c0 % 8 == 0) &&
  ((m.a0 * rx + m.a1 * B + m.a2 * C) % 6 == 0) &&
  ((m.b0 * rx + m.b1 * B + m.b2 * C) % 36 == 30) &&
  ((m.c0 * rx + m.c1 * B + m.c2 * C) % 24 == 18)

private def sbOf (oi : ℕ) : ℤ := if oi < 2 then 1 else -1
private def scOf (oi : ℕ) : ℤ := if oi % 2 == 0 then 1 else -1

private def octOk (oi : ℕ) (u : V3) : Bool :=
  decide (0 ≤ u.1) && decide (0 ≤ sbOf oi * u.2.1) && decide (0 ≤ scOf oi * u.2.2)

private def comb (c : ℤ) (u : V3) (d : ℤ) (v : V3) (e : ℤ) (w : V3) : V3 :=
  (c * u.1 + d * v.1 + e * w.1,
   c * u.2.1 + d * v.2.1 + e * w.2.1,
   c * u.2.2 + d * v.2.2 + e * w.2.2)

private def dot (x B C : ℤ) (u : V3) : ℤ := u.1 * x + u.2.1 * B + u.2.2 * C
private def rowB (m : Mat) : V3 := (m.b0, m.b1, m.b2)
private def rowC (m : Mat) : V3 := (m.c0, m.c1, m.c2)
private def rowPair (m : Mat) (g : Bool) : V3 × V3 :=
  if g then (rowB m, rowC m) else (rowC m, rowB m)

private def ruleSignOk (r : Rule) : Bool :=
  let p1 := rowPair matsList[r.m1]! r.g1
  let p2 := rowPair matsList[r.m2]! r.g2
  let m3 := matsList[r.m3]!
  (r.oi < 4) &&
  (r.m1 < matsList.length) && (r.m2 < matsList.length) && (r.m3 < matsList.length) &&
  decide (0 < r.c2) && decide (0 ≤ r.d2) &&
  decide (0 < r.c3a) && decide (0 ≤ r.d3a) && decide (0 ≤ r.e3a) &&
  decide (0 < r.c3b) && decide (0 ≤ r.d3b) && decide (0 ≤ r.e3b) &&
  octOk r.oi p1.1 &&
  octOk r.oi (comb r.c2 p2.1 r.d2 p1.2 0 p1.2) &&
  octOk r.oi (comb r.c3a (rowB m3) r.d3a p1.2 r.e3a p2.2) &&
  octOk r.oi (comb r.c3b (rowC m3) r.d3b p1.2 r.e3b p2.2)

private def tableEntryOk (p rid : ℕ) : Bool :=
  match rulesList[rid]? with
  | none => false
  | some r =>
    (r.oi == p % 4) &&
    matCongOk matsList[r.m1]! (p / 4) &&
    matCongOk matsList[r.m2]! (p / 4) &&
    matCongOk matsList[r.m3]! (p / 4)

private def checkTable : ℕ → List ℕ → Bool
  | _, [] => true
  | p, rid :: rest => tableEntryOk p rid && checkTable (p + 1) rest

private lemma list_getD_eq {α : Type*} [Inhabited α] (xs : List α) (k : ℕ) (hk : k < xs.length) :
    xs[k]! = xs[k] := by
  simp [hk]

private lemma all_mats_norm : matsList.all matNormOk = true := by decide
private lemma all_rules_sign : rulesList.all ruleSignOk = true := by decide
set_option maxRecDepth 20000 in
private lemma table_len : ruleTable.length = 288 := by decide
set_option maxRecDepth 20000 in
private lemma table_all_ok : checkTable 0 ruleTable = true := by decide

private lemma checkTable_getElem (L : List ℕ) (p i : ℕ) (hi : i < L.length)
    (h : checkTable p L = true) : tableEntryOk (p + i) L[i] = true := by
  induction L generalizing p i with
  | nil => simp at hi
  | cons hd tl ih =>
    simp only [checkTable, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ j =>
      rw [show p + (j + 1) = (p + 1) + j by omega]
      exact ih (p + 1) j (Nat.lt_of_succ_lt_succ hi) h.2

private lemma mat_similitude (m : Mat) (hm : matNormOk m = true) (x B C : ℤ) :
    24 * (m.a0 * x + m.a1 * B + m.a2 * C) ^ 2 +
      (m.b0 * x + m.b1 * B + m.b2 * C) ^ 2 +
      3 * (m.c0 * x + m.c1 * B + m.c2 * C) ^ 2 =
      1764 * (24 * x ^ 2 + B ^ 2 + 3 * C ^ 2) := by
  simp only [matNormOk, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := hm
  calc 24 * (m.a0 * x + m.a1 * B + m.a2 * C) ^ 2 +
        (m.b0 * x + m.b1 * B + m.b2 * C) ^ 2 +
        3 * (m.c0 * x + m.c1 * B + m.c2 * C) ^ 2
      = (24 * m.a0 ^ 2 + m.b0 ^ 2 + 3 * m.c0 ^ 2) * x ^ 2 +
        (24 * m.a1 ^ 2 + m.b1 ^ 2 + 3 * m.c1 ^ 2) * B ^ 2 +
        (24 * m.a2 ^ 2 + m.b2 ^ 2 + 3 * m.c2 ^ 2) * C ^ 2 +
        2 * (24 * m.a0 * m.a1 + m.b0 * m.b1 + 3 * m.c0 * m.c1) * x * B +
        2 * (24 * m.a0 * m.a2 + m.b0 * m.b2 + 3 * m.c0 * m.c2) * x * C +
        2 * (24 * m.a1 * m.a2 + m.b1 * m.b2 + 3 * m.c1 * m.c2) * B * C := by ring
    _ = 1764 * (24 * x ^ 2 + B ^ 2 + 3 * C ^ 2) := by
        rw [e1, e2, e3, e4, e5, e6]; ring

private lemma octOk_dot (oi : ℕ) (x B C : ℤ) (u : V3)
    (hu : octOk oi u = true) (hx : 0 ≤ x)
    (hB : 0 ≤ sbOf oi * B) (hC : 0 ≤ scOf oi * C) :
    0 ≤ dot x B C u := by
  simp only [octOk, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨⟨h0, h1⟩, h2⟩ := hu
  have hs1 : sbOf oi * sbOf oi = 1 := by dsimp [sbOf]; split_ifs <;> norm_num
  have hs2 : scOf oi * scOf oi = 1 := by dsimp [scOf]; split_ifs <;> norm_num
  have heq : dot x B C u =
      u.1 * x + (sbOf oi * u.2.1) * (sbOf oi * B) + (scOf oi * u.2.2) * (scOf oi * C) := by
    dsimp [dot]
    calc u.1 * x + u.2.1 * B + u.2.2 * C
        = u.1 * x + (sbOf oi * sbOf oi) * u.2.1 * B + (scOf oi * scOf oi) * u.2.2 * C := by
            rw [hs1, hs2]; ring
      _ = u.1 * x + (sbOf oi * u.2.1) * (sbOf oi * B) + (scOf oi * u.2.2) * (scOf oi * C) := by ring
  rw [heq]
  nlinarith [mul_nonneg h0 hx, mul_nonneg h1 hB, mul_nonneg h2 hC]

private lemma dot_comb_nonneg (oi : ℕ) (x B C : ℤ) (hx : 0 ≤ x)
    (hB : 0 ≤ sbOf oi * B) (hC : 0 ≤ scOf oi * C)
    {c d e : ℤ} {u v w : V3}
    (hok : octOk oi (comb c u d v e w) = true)
    (hc : 0 < c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hv : dot x B C v ≤ 0) (hw : dot x B C w ≤ 0) :
    0 ≤ dot x B C u := by
  have h1 := octOk_dot oi x B C _ hok hx hB hC
  have h2 : dot x B C (comb c u d v e w) =
      c * dot x B C u + d * dot x B C v + e * dot x B C w := by
    simp [dot, comb]; ring
  rw [h2] at h1
  nlinarith

private lemma matCongOk_spec (m : Mat) (idx : ℕ) (hm : matCongOk m idx = true)
    (x y z : ℤ) (hx : x % 3 = ((idx / 24 : ℕ) : ℤ))
    (hy : y % 4 = (((idx % 24) / 6 : ℕ) : ℤ))
    (hz : z % 6 = ((idx % 6 : ℕ) : ℤ)) :
    (m.a0 * x + m.a1 * (6 * y - 1) + m.a2 * (4 * z - 1)) % 6 = 0 ∧
    (m.b0 * x + m.b1 * (6 * y - 1) + m.b2 * (4 * z - 1)) % 36 = 30 ∧
    (m.c0 * x + m.c1 * (6 * y - 1) + m.c2 * (4 * z - 1)) % 24 = 18 := by
  simp only [matCongOk, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨ha0, hb0⟩, hb1⟩, hb2⟩, hc0⟩, h0⟩, h1⟩, h2⟩ := hm
  obtain ⟨qa0, hqa0⟩ := Int.dvd_of_emod_eq_zero ha0
  obtain ⟨qb0, hqb0⟩ := Int.dvd_of_emod_eq_zero hb0
  obtain ⟨qb1, hqb1⟩ := Int.dvd_of_emod_eq_zero hb1
  obtain ⟨qb2, hqb2⟩ := Int.dvd_of_emod_eq_zero hb2
  obtain ⟨qc0, hqc0⟩ := Int.dvd_of_emod_eq_zero hc0
  set rx : ℤ := ((idx / 24 : ℕ) : ℤ)
  set ry : ℤ := (((idx % 24) / 6 : ℕ) : ℤ)
  set rz : ℤ := ((idx % 6 : ℕ) : ℤ)
  have hdx : x = (x / 3) * 3 + rx := by rw [← hx, Int.ediv_mul_add_emod]
  have hdy : y = (y / 4) * 4 + ry := by rw [← hy, Int.ediv_mul_add_emod]
  have hdz : z = (z / 6) * 6 + rz := by rw [← hz, Int.ediv_mul_add_emod]
  refine ⟨?_, ?_, ?_⟩
  · have he0 : m.a0 * x + m.a1 * (6 * y - 1) + m.a2 * (4 * z - 1) =
        (m.a0 * rx + m.a1 * (6 * ry - 1) + m.a2 * (4 * rz - 1)) +
        6 * (qa0 * (x / 3) + 4 * m.a1 * (y / 4) + 4 * m.a2 * (z / 6)) := by
      rw [hqa0]; conv_lhs => rw [hdx, hdy, hdz]
      ring
    rw [he0, Int.add_mul_emod_self_left, h0]
  · have he1 : m.b0 * x + m.b1 * (6 * y - 1) + m.b2 * (4 * z - 1) =
        (m.b0 * rx + m.b1 * (6 * ry - 1) + m.b2 * (4 * rz - 1)) +
        36 * (qb0 * (x / 3) + 2 * qb1 * (y / 4) + 2 * qb2 * (z / 6)) := by
      rw [hqb0, hqb1, hqb2]; conv_lhs => rw [hdx, hdy, hdz]
      ring
    rw [he1, Int.add_mul_emod_self_left, h1]
  · have he2 : m.c0 * x + m.c1 * (6 * y - 1) + m.c2 * (4 * z - 1) =
        (m.c0 * rx + m.c1 * (6 * ry - 1) + m.c2 * (4 * rz - 1)) +
        24 * (qc0 * (x / 3) + m.c1 * (y / 4) + m.c2 * (z / 6)) := by
      rw [hqc0]; conv_lhs => rw [hdx, hdy, hdz]
      ring
    rw [he2, Int.add_mul_emod_self_left, h2]

private lemma apply_mat_nonneg (m : Mat) (idx : ℕ) (x y z : ℤ)
    (hnorm : matNormOk m = true) (hcong : matCongOk m idx = true)
    (hx : x % 3 = ((idx / 24 : ℕ) : ℤ))
    (hy : y % 4 = (((idx % 24) / 6 : ℕ) : ℤ))
    (hz : z % 6 = ((idx % 6 : ℕ) : ℤ))
    (hb_nonneg : 0 ≤ dot x (6 * y - 1) (4 * z - 1) (rowB m))
    (hc_nonneg : 0 ≤ dot x (6 * y - 1) (4 * z - 1) (rowC m)) :
    ∃ X Y Z : ℕ, 24 * (X : ℤ) ^ 2 + (6 * (Y : ℤ) - 1) ^ 2 + 3 * (4 * (Z : ℤ) - 1) ^ 2 =
      49 * (24 * x ^ 2 + (6 * y - 1) ^ 2 + 3 * (4 * z - 1) ^ 2) := by
  obtain ⟨hm0, hm1, hm2⟩ := matCongOk_spec m idx hcong x y z hx hy hz
  dsimp [dot, rowB, rowC] at hb_nonneg hc_nonneg
  set v0 := m.a0 * x + m.a1 * (6 * y - 1) + m.a2 * (4 * z - 1)
  set v1 := m.b0 * x + m.b1 * (6 * y - 1) + m.b2 * (4 * z - 1)
  set v2 := m.c0 * x + m.c1 * (6 * y - 1) + m.c2 * (4 * z - 1)
  set Xint : ℤ := v0 / 6
  set Yint : ℤ := v1 / 36 + 1
  set Zint : ℤ := v2 / 24 + 1
  have hv0 : v0 = 6 * Xint := by dsimp [Xint]; omega
  have hv1 : v1 = 6 * (6 * Yint - 1) := by dsimp [Yint]; omega
  have hv2 : v2 = 6 * (4 * Zint - 1) := by dsimp [Zint]; omega
  have hY0 : 0 ≤ Yint := by dsimp [Yint]; omega
  have hZ0 : 0 ≤ Zint := by dsimp [Zint]; omega
  refine ⟨Xint.natAbs, Yint.toNat, Zint.toNat, ?_⟩
  have hsim := mat_similitude m hnorm x (6 * y - 1) (4 * z - 1)
  change 24 * v0 ^ 2 + v1 ^ 2 + 3 * v2 ^ 2 = 1764 * (24 * x ^ 2 + (6 * y - 1) ^ 2 + 3 * (4 * z - 1) ^ 2) at hsim
  rw [hv0, hv1, hv2] at hsim
  rw [Int.natAbs_sq Xint, Int.toNat_of_nonneg hY0, Int.toNat_of_nonneg hZ0]
  linarith

private lemma solve_nonneg (x y z : ℤ) (hx0 : 0 ≤ x) :
    ∃ X Y Z : ℕ, 24 * (X : ℤ) ^ 2 + (6 * (Y : ℤ) - 1) ^ 2 + 3 * (4 * (Z : ℤ) - 1) ^ 2 =
      49 * (24 * x ^ 2 + (6 * y - 1) ^ 2 + 3 * (4 * z - 1) ^ 2) := by
  set B : ℤ := 6 * y - 1
  set C : ℤ := 4 * z - 1
  set rx : ℕ := (x % 3).toNat
  set ry : ℕ := (y % 4).toNat
  set rz : ℕ := (z % 6).toNat
  have hrx : (rx : ℤ) = x % 3 := Int.toNat_of_nonneg (Int.emod_nonneg x (by norm_num))
  have hry : (ry : ℤ) = y % 4 := Int.toNat_of_nonneg (Int.emod_nonneg y (by norm_num))
  have hrz : (rz : ℤ) = z % 6 := Int.toNat_of_nonneg (Int.emod_nonneg z (by norm_num))
  have hrx3 : rx < 3 := by omega
  have hry4 : ry < 4 := by omega
  have hrz6 : rz < 6 := by omega
  set idx : ℕ := rx * 24 + ry * 6 + rz
  have hidx72 : idx < 72 := by omega
  have hidx_rx : idx / 24 = rx := by omega
  have hidx_ry : (idx % 24) / 6 = ry := by omega
  have hidx_rz : idx % 6 = rz := by omega
  set oi : ℕ := (if 0 ≤ B then 0 else 2) + (if 0 ≤ C then 0 else 1)
  have hoi4 : oi < 4 := by by_cases h1 : 0 ≤ B <;> by_cases h2 : 0 ≤ C <;> simp [oi, h1, h2]
  have hB_oct : 0 ≤ sbOf oi * B := by
    by_cases h1 : 0 ≤ B <;> by_cases h2 : 0 ≤ C <;> simp [sbOf, oi, h1, h2] <;> omega
  have hC_oct : 0 ≤ scOf oi * C := by
    by_cases h1 : 0 ≤ B <;> by_cases h2 : 0 ≤ C <;> simp [scOf, oi, h1, h2] <;> omega
  set p : ℕ := idx * 4 + oi
  have hp288 : p < 288 := by omega
  have hp_div : p / 4 = idx := by omega
  have hp_mod : p % 4 = oi := by omega
  have hp_len : p < ruleTable.length := by rw [table_len]; exact hp288
  have htab := checkTable_getElem ruleTable 0 p hp_len table_all_ok
  rw [Nat.zero_add] at htab
  dsimp only [tableEntryOk] at htab
  match hget : rulesList[ruleTable[p]'hp_len]? with
  | none => simp [hget] at htab
  | some r =>
    simp only [hget, Bool.and_eq_true, beq_iff_eq] at htab
    obtain ⟨⟨⟨hoi_eq, hcong1⟩, hcong2⟩, hcong3⟩ := htab
    have hr_mem : r ∈ rulesList := by
      have ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hget
      rw [← hval]; exact List.getElem_mem hlt
    have hsign := List.all_eq_true.mp all_rules_sign r hr_mem
    simp only [ruleSignOk, Bool.and_eq_true, decide_eq_true_eq] at hsign
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hm1_lt⟩, hm2_lt⟩, hm3_lt⟩, hc2⟩, hd2⟩, hc3a⟩, hd3a⟩, he3a⟩, hc3b⟩, hd3b⟩, he3b⟩, hG1ok⟩, hG2ok⟩, h3aok⟩, h3bok⟩ := hsign
    rw [hp_mod] at hoi_eq
    rw [hp_div] at hcong1 hcong2 hcong3
    rw [hoi_eq] at hG1ok hG2ok h3aok h3bok
    rw [list_getD_eq matsList r.m1 hm1_lt] at hcong1 hG1ok hG2ok h3aok h3bok
    rw [list_getD_eq matsList r.m2 hm2_lt] at hcong2 hG2ok h3aok h3bok
    rw [list_getD_eq matsList r.m3 hm3_lt] at hcong3 h3aok h3bok
    set m1 := matsList[r.m1]
    set m2 := matsList[r.m2]
    set m3 := matsList[r.m3]
    have hm1_norm : matNormOk m1 = true := List.all_eq_true.mp all_mats_norm m1 (List.getElem_mem _)
    have hm2_norm : matNormOk m2 = true := List.all_eq_true.mp all_mats_norm m2 (List.getElem_mem _)
    have hm3_norm : matNormOk m3 = true := List.all_eq_true.mp all_mats_norm m3 (List.getElem_mem _)
    have hrx' : x % 3 = ((idx / 24 : ℕ) : ℤ) := by rw [hidx_rx, hrx]
    have hry' : y % 4 = (((idx % 24) / 6 : ℕ) : ℤ) := by rw [hidx_ry, hry]
    have hrz' : z % 6 = ((idx % 6 : ℕ) : ℤ) := by rw [hidx_rz, hrz]
    let p1 := rowPair m1 r.g1
    let p2 := rowPair m2 r.g2
    have hG1 : 0 ≤ dot x B C p1.1 := octOk_dot oi x B C p1.1 hG1ok hx0 hB_oct hC_oct
    by_cases hL1 : 0 ≤ dot x B C p1.2
    · have hb1 : 0 ≤ dot x B C (rowB m1) := by cases hg : r.g1 <;> simp [p1, rowPair, hg] at hG1 hL1 <;> assumption
      have hc1 : 0 ≤ dot x B C (rowC m1) := by cases hg : r.g1 <;> simp [p1, rowPair, hg] at hG1 hL1 <;> assumption
      exact apply_mat_nonneg m1 idx x y z hm1_norm hcong1 hrx' hry' hrz' hb1 hc1
    · have hL1_le : dot x B C p1.2 ≤ 0 := le_of_not_ge hL1
      have hG2 : 0 ≤ dot x B C p2.1 :=
        dot_comb_nonneg oi x B C hx0 hB_oct hC_oct hG2ok hc2 hd2 (le_refl 0) hL1_le hL1_le
      by_cases hL2 : 0 ≤ dot x B C p2.2
      · have hb2 : 0 ≤ dot x B C (rowB m2) := by cases hg : r.g2 <;> simp [p2, rowPair, hg] at hG2 hL2 <;> assumption
        have hc2' : 0 ≤ dot x B C (rowC m2) := by cases hg : r.g2 <;> simp [p2, rowPair, hg] at hG2 hL2 <;> assumption
        exact apply_mat_nonneg m2 idx x y z hm2_norm hcong2 hrx' hry' hrz' hb2 hc2'
      · have hL2_le : dot x B C p2.2 ≤ 0 := le_of_not_ge hL2
        have hb3 : 0 ≤ dot x B C (rowB m3) :=
          dot_comb_nonneg oi x B C hx0 hB_oct hC_oct h3aok hc3a hd3a he3a hL1_le hL2_le
        have hc3 : 0 ≤ dot x B C (rowC m3) :=
          dot_comb_nonneg oi x B C hx0 hB_oct hC_oct h3bok hc3b hd3b he3b hL1_le hL2_le
        exact apply_mat_nonneg m3 idx x y z hm3_norm hcong3 hrx' hry' hrz' hb3 hc3

theorem OMA.solution : OMA.R_OeisA160324_conjecture4_R1_H1_R1.H2 := by
  intro x y z
  rcases le_total 0 x with hx | hx
  · exact solve_nonneg x y z hx
  · obtain ⟨X, Y, Z, h⟩ := solve_nonneg (-x) y z (by omega)
    refine ⟨X, Y, Z, ?_⟩
    simpa [neg_sq] using h
