import OMAReductions.R_oeis_a074636_R2

-- Credit: @longvvy

namespace OMA.P_oeis_a074636_R2_H1

private lemma fdiv_pos_bounds {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    b * Int.fdiv a b ≤ a ∧ a < b * (Int.fdiv a b + 1) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, a = ((m + 1 : ℕ) : ℤ) := ⟨(a - 1).toNat, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = ((n + 1 : ℕ) : ℤ) := ⟨(b - 1).toNat, by omega⟩
  rw [hm, hn]
  have hf : Int.fdiv ((m + 1 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) = (((m + 1) / (n + 1) : ℕ) : ℤ) := rfl
  rw [hf]
  have h1 : (n + 1) * ((m + 1) / (n + 1)) ≤ m + 1 := Nat.mul_div_le (m + 1) (n + 1)
  have h2 : m + 1 < (n + 1) * ((m + 1) / (n + 1) + 1) :=
    Nat.lt_mul_div_succ (m + 1) (Nat.succ_pos n)
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma fdiv_neg_bounds {a u : ℤ} (ha : 0 < a) (hu : 0 < u) :
    u * (-Int.fdiv a (-u) - 1) < a ∧ a ≤ u * (-Int.fdiv a (-u)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, a = ((m + 1 : ℕ) : ℤ) := ⟨(a - 1).toNat, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, u = ((n + 1 : ℕ) : ℤ) := ⟨(u - 1).toNat, by omega⟩
  rw [hm, hn]
  have hneg : -((n + 1 : ℕ) : ℤ) = Int.negSucc n := rfl
  rw [hneg]
  have hf : Int.fdiv ((m + 1 : ℕ) : ℤ) (Int.negSucc n) = Int.negSucc (m / (n + 1)) := rfl
  rw [hf]
  have hq : -(Int.negSucc (m / (n + 1))) = ((m / (n + 1) + 1 : ℕ) : ℤ) := rfl
  rw [hq]
  have h1 : (n + 1) * (m / (n + 1)) ≤ m := Nat.mul_div_le m (n + 1)
  have h2 : m < (n + 1) * (m / (n + 1) + 1) := Nat.lt_mul_div_succ m (Nat.succ_pos n)
  push_cast
  constructor <;> nlinarith

private lemma same_pos_escape {m x y z : ℤ} (hm : 576 ≤ m)
    (hx : 0 < x) (hy : 0 < y)
    (hxy : y = x - Int.fdiv m x)
    (hyz : z = y - Int.fdiv (m + 1) y)
    (hx_bd : 2 * x ^ 2 ≤ 3 * m) :
    3 * (m + 2) < 2 * z ^ 2 := by
  have ⟨_, hxu⟩ := fdiv_pos_bounds (by omega : 0 < m) hx
  have hxm : m + 1 ≤ x * (x - y + 1) := by nlinarith
  have hx_ge : 24 ≤ x := by nlinarith
  have h3y : 3 * y ≤ x + 2 := by
    have hmul : x * (3 * y - x - 3) ≤ -3 := by nlinarith
    have hneg : 3 * y - x - 3 < 0 := by nlinarith
    omega
  have h5y2 : 5 * y ^ 2 ≤ m := by nlinarith
  have ⟨_, hyu⟩ := fdiv_pos_bounds (by omega : 0 < m + 1) hy
  have hyz_bd : m + 2 - y ^ 2 - y ≤ y * (-z) := by nlinarith
  have h5y_le : 5 * y ≤ m / 2 := by
    have h1 : (10 * y) ^ 2 ≤ m ^ 2 := by nlinarith
    have h2 : 10 * y ≤ m := by nlinarith
    omega
  have hmul_z : 7 * m ≤ 10 * y * (-z) := by nlinarith
  have hsq : 49 * m ^ 2 ≤ 100 * y ^ 2 * z ^ 2 := by nlinarith
  have hstep : 100 * y ^ 2 * z ^ 2 ≤ 20 * m * z ^ 2 := by
    nlinarith [sq_nonneg z]
  nlinarith

private lemma same_neg_escape {m x y z : ℤ} (hm : 576 ≤ m)
    (hx : x < 0) (hy : y < 0)
    (hxy : y = x - Int.fdiv m x)
    (hyz : z = y - Int.fdiv (m + 1) y)
    (hx_bd : 2 * x ^ 2 ≤ 3 * m) :
    3 * (m + 2) < 2 * z ^ 2 := by
  set u := -x
  set v := -y
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  have hx_eq : x = -u := by omega
  have hy_eq : y = -v := by omega
  rw [hx_eq] at hxy
  rw [hy_eq] at hyz
  have ⟨_, hxu⟩ := fdiv_neg_bounds (by omega : 0 < m) hu
  have hum : m ≤ u * (u - v) := by
    have hq : -Int.fdiv m (-u) = u - v := by omega
    rw [hq] at hxu
    exact hxu
  have h3v : 3 * v ≤ u := by
    have : 3 * u * v ≤ u ^ 2 := by nlinarith
    nlinarith
  have h6v2 : 6 * v ^ 2 ≤ m := by nlinarith
  have ⟨_, hyu⟩ := fdiv_neg_bounds (by omega : 0 < m + 1) hv
  have hvz : m + 1 - v ^ 2 ≤ v * z := by
    have hq : -Int.fdiv (m + 1) (-v) = z + v := by omega
    rw [hq] at hyu
    nlinarith
  have hmul_z : 5 * m ≤ 6 * v * z := by nlinarith
  have hsq : 25 * m ^ 2 ≤ 36 * v ^ 2 * z ^ 2 := by nlinarith
  have hstep : 36 * v ^ 2 * z ^ 2 ≤ 6 * m * z ^ 2 := by
    nlinarith [sq_nonneg z]
  nlinarith

private lemma flip_pos_neg {m x y z : ℤ} (hm : 0 < m)
    (hx : 0 < x) (hy : y < 0)
    (hxy : y = x - Int.fdiv m x)
    (hyz : z = y - Int.fdiv (m + 1) y) :
    2 * |x + y| ≤ |y + z| ∧ (x + y = 0 → 1 ≤ |y + z|) := by
  have hv : 0 < -y := by omega
  have ⟨hxl, hxu⟩ := fdiv_pos_bounds hm hx
  have ⟨hyl, hyu⟩ := fdiv_neg_bounds (by omega : 0 < m + 1) hv
  have hneg : -(-y) = y := neg_neg y
  rw [hneg] at hyl hyu
  have hqx : Int.fdiv m x = x - y := by omega
  have hqy : -Int.fdiv (m + 1) y = z - y := by omega
  rw [hqx] at hxl hxu
  rw [hqy] at hyl hyu
  by_cases hge : -y ≤ x
  · have hmul : (-y) * (y + z) ≥ (x + y) * (x - 2 * y) + 1 := by nlinarith
    have h3 : (-y) * (y + z) ≥ 3 * (-y) * (x + y) + 1 := by nlinarith
    have hyz_ge : 3 * (x + y) + 1 ≤ y + z := by nlinarith
    have habs1 : |x + y| = x + y := abs_of_nonneg (by omega)
    have habs2 : |y + z| = y + z := abs_of_nonneg (by omega)
    rw [habs1, habs2]
    constructor <;> omega
  · have hmul : (-y) * (y + z) ≤ (x + y) * (x - 2 * y) + x - y - 1 := by nlinarith
    have hbd : (-y) * (y + z) ≤ (2 * (x + y) + 1) * (-y) - 1 := by nlinarith
    have hyz_le : y + z ≤ 2 * (x + y) := by nlinarith
    have habs1 : |x + y| = -(x + y) := abs_of_neg (by omega)
    have habs2 : |y + z| = -(y + z) := abs_of_neg (by omega)
    rw [habs1, habs2]
    constructor <;> omega

private lemma flip_neg_pos {m x y z : ℤ} (hm : 0 < m)
    (hx : x < 0) (hy : 0 < y)
    (hxy : y = x - Int.fdiv m x)
    (hyz : z = y - Int.fdiv (m + 1) y) :
    2 * |x + y| ≤ |y + z| := by
  have hu : 0 < -x := by omega
  have ⟨hxl, hxu⟩ := fdiv_neg_bounds hm hu
  have ⟨hyl, hyu⟩ := fdiv_pos_bounds (by omega : 0 < m + 1) hy
  have hneg : -(-x) = x := neg_neg x
  rw [hneg] at hxl hxu
  have hqx : -Int.fdiv m x = y - x := by omega
  have hqy : Int.fdiv (m + 1) y = y - z := by omega
  rw [hqx] at hxl hxu
  rw [hqy] at hyl hyu
  by_cases h0 : x + y = 0
  · rw [h0]
    simp
  · by_cases hpos : 0 < x + y
    · have hmul : (x + y) * (2 * y - x) - 1 ≤ y * (y + z) := by nlinarith
      have hbd : (2 * (x + y) - 1) * y + 1 ≤ y * (y + z) := by nlinarith
      have hyz_ge : 2 * (x + y) ≤ y + z := by nlinarith
      have habs1 : |x + y| = x + y := abs_of_nonneg (by omega)
      have habs2 : |y + z| = y + z := abs_of_nonneg (by omega)
      rw [habs1, habs2]
      omega
    · have hneg1 : x + y + 1 ≤ 0 := by omega
      have hmul : y * (y + z) ≤ 2 * y ^ 2 + y - x ^ 2 + x * y - x - 3 := by nlinarith
      have hbd : y * (y + z) ≤ (2 * (x + y) + 1) * y - 1 := by nlinarith
      have hyz_le : y + z ≤ 2 * (x + y) := by nlinarith
      have habs1 : |x + y| = -(x + y) := abs_of_neg (by omega)
      have habs2 : |y + z| = -(y + z) := abs_of_neg (by omega)
      rw [habs1, habs2]
      omega

end OMA.P_oeis_a074636_R2_H1

theorem OMA.solution : OMA.R_oeis_a074636_R2.H1 := by
  open OMA.P_oeis_a074636_R2_H1 in
  intro k hk x hrec hne
  set L := Nat.log 4 k
  by_contra hno
  push Not at hno
  have hopp : ∀ i ≤ L + 5, (0 < x i ∧ x (i + 1) < 0) ∨ (x i < 0 ∧ 0 < x (i + 1)) := by
    intro i hi
    have hxi : x i ≠ 0 := hne i (by omega)
    have hxi1 : x (i + 1) ≠ 0 := hne (i + 1) (by omega)
    have hmi : 576 ≤ (k : ℤ) + i := by omega
    have hr1 : x (i + 1) = x i - Int.fdiv ((k : ℤ) + i) (x i) := hrec i
    have hr2 : x (i + 2) = x (i + 1) - Int.fdiv ((k : ℤ) + i + 1) (x (i + 1)) := by
      have := hrec (i + 1)
      push_cast at this ⊢
      rwa [add_assoc] at this
    have hbd_i : 2 * x i ^ 2 ≤ 3 * ((k : ℤ) + i) := hno i (by omega)
    have hbd_i2 : 2 * x (i + 2) ^ 2 ≤ 3 * ((k : ℤ) + i + 2) := by
      have := hno (i + 2) (by omega)
      push_cast at this ⊢
      linarith
    rcases lt_or_gt_of_ne hxi with hneg | hpos
    · rcases lt_or_gt_of_ne hxi1 with hneg1 | hpos1
      · exfalso
        have hlt := same_neg_escape hmi hneg hneg1 hr1 hr2 hbd_i
        linarith
      · exact Or.inr ⟨hneg, hpos1⟩
    · rcases lt_or_gt_of_ne hxi1 with hneg1 | hpos1
      · exact Or.inl ⟨hpos, hneg1⟩
      · exfalso
        have hlt := same_pos_escape hmi hpos hpos1 hr1 hr2 hbd_i
        linarith
  have hdouble : ∀ i ≤ L + 5, 2 * |x i + x (i + 1)| ≤ |x (i + 1) + x (i + 2)| := by
    intro i hi
    have hr1 : x (i + 1) = x i - Int.fdiv ((k : ℤ) + i) (x i) := hrec i
    have hr2 : x (i + 2) = x (i + 1) - Int.fdiv ((k : ℤ) + i + 1) (x (i + 1)) := by
      have := hrec (i + 1)
      push_cast at this ⊢
      rwa [add_assoc] at this
    rcases hopp i hi with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact (flip_pos_neg (by omega) hp hn hr1 hr2).1
    · exact flip_neg_pos (by omega) hn hp hr1 hr2
  have hbase : 1 ≤ |x 2 + x 3| := by
    have hd0 : 2 * |x 0 + x 1| ≤ |x 1 + x 2| := by simpa using hdouble 0 (by omega)
    have hd1 : 2 * |x 1 + x 2| ≤ |x 2 + x 3| := by simpa using hdouble 1 (by omega)
    by_cases h01 : x 0 + x 1 = 0
    · rcases hopp 0 (by omega) with ⟨hp0, hn1⟩ | ⟨hn0, hp1⟩
      · have hr0 : x 1 = x 0 - Int.fdiv (k : ℤ) (x 0) := by simpa using hrec 0
        have hr1 : x 2 = x 1 - Int.fdiv ((k : ℤ) + 1) (x 1) := by simpa using hrec 1
        have h12 : 1 ≤ |x 1 + x 2| := (flip_pos_neg (by omega) hp0 hn1 hr0 hr1).2 h01
        omega
      · by_cases h12 : x 1 + x 2 = 0
        · have hn2 : x 2 < 0 := by omega
          have hr1 : x 2 = x 1 - Int.fdiv ((k : ℤ) + 1) (x 1) := by simpa using hrec 1
          have hr2 : x 3 = x 2 - Int.fdiv ((k : ℤ) + 1 + 1) (x 2) := by
            have := hrec 2
            simpa [add_assoc, show (1 : ℤ) + 1 = 2 by norm_num] using this
          exact (flip_pos_neg (by omega) hp1 hn2 hr1 hr2).2 h12
        · have h12_pos : 1 ≤ |x 1 + x 2| := by
            have : 0 < |x 1 + x 2| := abs_pos.mpr h12
            omega
          omega
    · have h01_pos : 1 ≤ |x 0 + x 1| := by
        have : 0 < |x 0 + x 1| := abs_pos.mpr h01
        omega
      omega
  have hpow : ∀ t ≤ L + 3, (2 : ℤ) ^ t ≤ |x (2 + t) + x (3 + t)| := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using hbase
    | succ t ih =>
      intro ht
      have hih := ih (by omega)
      have hd := hdouble (2 + t) (by omega)
      have hidx1 : 2 + (t + 1) = 2 + t + 1 := by omega
      have hidx2 : 3 + (t + 1) = 2 + t + 2 := by omega
      have hidx3 : 3 + t = 2 + t + 1 := by omega
      rw [hidx1, hidx2]
      rw [hidx3] at hih
      rw [pow_succ']
      omega
  have hfinal : (2 : ℤ) ^ (L + 3) ≤ |x (L + 5) + x (L + 6)| := by
    have h := hpow (L + 3) (le_refl _)
    have h1 : 2 + (L + 3) = L + 5 := by omega
    have h2 : 3 + (L + 3) = L + 6 := by omega
    rwa [h1, h2] at h
  have hsq_lo : ((2 : ℤ) ^ (L + 3)) ^ 2 ≤ (x (L + 5) + x (L + 6)) ^ 2 := by
    have h1 : ((2 : ℤ) ^ (L + 3)) ^ 2 ≤ |x (L + 5) + x (L + 6)| ^ 2 := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) (L + 3)]
    rwa [sq_abs] at h1
  have hlog : k < 4 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) k
  have hpow_eq : ((2 : ℤ) ^ (L + 3)) ^ 2 = 16 * (4 : ℤ) ^ (L + 1) := by
    calc
      ((2 : ℤ) ^ (L + 3)) ^ 2 = (2 : ℤ) ^ (2 * (L + 3)) := by rw [← pow_mul]; ring_nf
      _ = ((2 : ℤ) ^ 2) ^ (L + 3) := by rw [pow_mul]
      _ = (4 : ℤ) ^ (L + 3) := by norm_num
      _ = 16 * (4 : ℤ) ^ (L + 1) := by ring
  have hL_le : L ≤ k := Nat.log_le_self 4 k
  have hbd5 : 2 * x (L + 5) ^ 2 ≤ 3 * ((k : ℤ) + (L + 5)) := by
    have := hno (L + 5) (by omega)
    push_cast at this ⊢
    linarith
  have hbd6 : 2 * x (L + 6) ^ 2 ≤ 3 * ((k : ℤ) + (L + 6)) := by
    have := hno (L + 6) (by omega)
    push_cast at this ⊢
    linarith
  have hsq_hi : (x (L + 5) + x (L + 6)) ^ 2 ≤ 2 * x (L + 5) ^ 2 + 2 * x (L + 6) ^ 2 := by
    nlinarith [sq_nonneg (x (L + 5) - x (L + 6))]
  have hlogZ : (k : ℤ) < (4 : ℤ) ^ (L + 1) := by exact_mod_cast hlog
  nlinarith
