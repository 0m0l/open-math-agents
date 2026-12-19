import OMAReductions.R_oeis_a279142_R1_H2_R1

open OMA.S_oeis_a279142

private def stepRule137 (c e w n s : Bool) : Bool :=
  if c then decide ((e.toNat + w.toNat + n.toNat + s.toNat) % 2 = 1)
  else !(e || w || n || s)

private lemma stepRule137_eq (c e w n s : Bool) :
    (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      stepRule137 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

private lemma cell137_step (t : ℕ) (i j : ℤ) :
    cell 137 (t + 1) i j =
      stepRule137 (cell 137 t i j) (cell 137 t (i + 1) j) (cell 137 t (i - 1) j)
        (cell 137 t i (j + 1)) (cell 137 t i (j - 1)) :=
  stepRule137_eq _ _ _ _ _

private lemma cell137_neg_fst (t : ℕ) (i j : ℤ) :
    cell 137 t (-i) j = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -i + 1 = -(i - 1) by omega, show -i - 1 = -(i + 1) by omega,
      ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

private lemma cell137_neg_snd (t : ℕ) (i j : ℤ) :
    cell 137 t i (-j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -j + 1 = -(j - 1) by omega, show -j - 1 = -(j + 1) by omega,
      ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

private lemma cell137_comm (t : ℕ) (i j : ℤ) :
    cell 137 t j i = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

private lemma cell137_abs (t : ℕ) (i j : ℤ) :
    cell 137 t i j = cell 137 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]; rw [cell137_neg_snd]
  · conv_lhs => rw [hi, hj]; rw [cell137_neg_fst]
  · conv_lhs => rw [hi, hj]; rw [cell137_neg_fst, cell137_neg_snd]

private lemma cell137_ext (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 137 t i j = decide (t % 2 = 1) := by
  induction t generalizing i j with
  | zero =>
    have h0 : ¬(i = 0 ∧ j = 0) := by omega
    simp [cell, h0]
  | succ t ih =>
    rw [cell137_step, ih i j (by omega), ih (i + 1) j (by omega),
      ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have ht1 : (t + 1) % 2 = 1 := by omega
      simp [stepRule137, ht, ht1]
    · have ht1 : (t + 1) % 2 = 0 := by omega
      simp [stepRule137, ht, ht1]

private def octMask : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 2, 0 => 5
  | 3, 1 => 2
  | 4, 0 => 21
  | 5, 1 => 10
  | 5, 2 => 12
  | 6, 0 => 85
  | 6, 1 => 8
  | 6, 2 => 16
  | 7, 1 => 34
  | 7, 2 => 4
  | 7, 3 => 8
  | 8, 0 => 349
  | 8, 1 => 8
  | 8, 2 => 16
  | 9, 0 => 20
  | 9, 1 => 170
  | 9, 2 => 196
  | 9, 3 => 104
  | 9, 4 => 48
  | 10, 0 => 1345
  | 10, 1 => 128
  | 10, 2 => 272
  | 11, 0 => 28
  | 11, 1 => 558
  | 11, 2 => 68
  | 11, 3 => 232
  | 11, 4 => 240
  | 11, 5 => 96
  | 12, 0 => 5589
  | 12, 1 => 128
  | 12, 2 => 336
  | 12, 4 => 256
  | 13, 0 => 320
  | 13, 1 => 2730
  | 13, 2 => 3076
  | 13, 3 => 1704
  | 13, 4 => 112
  | 13, 5 => 224
  | 13, 6 => 192
  | 14, 0 => 21525
  | 14, 1 => 2048
  | 14, 2 => 4432
  | 14, 3 => 544
  | 14, 4 => 1280
  | 14, 6 => 256
  | 15, 0 => 448
  | 15, 1 => 8874
  | 15, 2 => 1028
  | 15, 3 => 2184
  | 15, 4 => 80
  | 15, 5 => 736
  | 15, 6 => 64
  | 15, 7 => 128
  | 16, 0 => 89429
  | 16, 1 => 2176
  | 16, 2 => 4432
  | 16, 3 => 544
  | 16, 4 => 1344
  | 16, 5 => 128
  | 16, 6 => 256
  | 17, 0 => 5120
  | 17, 1 => 43562
  | 17, 2 => 50180
  | 17, 3 => 26760
  | 17, 4 => 12304
  | 17, 5 => 6688
  | 17, 6 => 3136
  | 17, 7 => 1664
  | 17, 8 => 768
  | _, _ => 0

private def modelCell (t x y : ℕ) : Bool :=
  if t < x + y then decide (t % 2 = 1)
  else (octMask t (min x y)).testBit (max x y)

private lemma modelCell_comm (t x y : ℕ) : modelCell t y x = modelCell t x y := by
  simp only [modelCell, Nat.add_comm y x, min_comm y x, max_comm y x]

private def predStep (t x y : ℕ) : Bool :=
  stepRule137
    (modelCell t x y)
    (modelCell t (x + 1) y)
    (modelCell t (if x = 0 then 1 else x - 1) y)
    (modelCell t x (y + 1))
    (modelCell t x (if y = 0 then 1 else y - 1))

set_option maxHeartbeats 4000000 in
private lemma modelCell_step_valid :
    ∀ t : Fin 17, ∀ x : Fin 18, ∀ y : Fin 10,
      x.1 + y.1 ≤ t.1 + 1 → y.1 ≤ x.1 →
      predStep t.1 x.1 y.1 = modelCell (t.1 + 1) x.1 y.1 := by
  decide

private lemma natAbs_pred_nat (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k <;> simp

private lemma cell137_eq_model (t : ℕ) (ht : t ≤ 17) (i j : ℤ) :
    cell 137 t i j = modelCell t i.natAbs j.natAbs := by
  induction t generalizing i j with
  | zero =>
    rw [cell137_abs]
    set u := i.natAbs
    set v := j.natAbs
    by_cases h0 : 0 < u + v
    · rw [cell137_ext 0 (u : ℤ) (v : ℤ) (by simpa using h0)]
      simp [modelCell, h0]
    · have hu : u = 0 := by omega
      have hv : v = 0 := by omega
      rw [hu, hv]
      decide
  | succ t ih =>
    rw [cell137_abs]
    set u := i.natAbs
    set v := j.natAbs
    by_cases hout : t + 1 < u + v
    · rw [cell137_ext (t + 1) (u : ℤ) (v : ℤ) (by simpa using hout)]
      simp [modelCell, hout]
    · suffices hmain : ∀ x y : ℕ, x + y ≤ t + 1 → y ≤ x →
          cell 137 (t + 1) (x : ℤ) (y : ℤ) = modelCell (t + 1) x y by
        rcases le_total v u with hvu | huv
        · exact hmain u v (by omega) hvu
        · rw [← cell137_comm, ← modelCell_comm]
          exact hmain v u (by omega) huv
      intro x y hxy hyx
      rw [cell137_step, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
      have hx1 : ((x : ℤ) + 1).natAbs = x + 1 := by omega
      have hy1 : ((y : ℤ) + 1).natAbs = y + 1 := by omega
      simp only [Int.natAbs_natCast, hx1, hy1, natAbs_pred_nat]
      exact modelCell_step_valid ⟨t, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ hxy hyx

theorem OMA.solution : OMA.R_oeis_a279142_R1_H2_R1.H1 := by
  intro t x ht ht13 hx
  have ht12 : t = 12 := by omega
  subst t
  interval_cases x <;>
  · rw [show (12 : ℕ) + 6 = 17 + 1 by norm_num, cell137_step 17]
    repeat rw [cell137_eq_model 17 (by norm_num)]
    rw [cell137_eq_model 12 (by norm_num)]
    decide
