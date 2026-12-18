import OMAReductions.R_oeis_a247034_R1

/-! Step oeis-a247034.R1.H1: every `n ≤ 100` is a value of `count`.

A table gives for each `n` some `x` (the largest is `10440`, for `n = 46`) and `σ(x)`.
Since `abundancy x < abundancy y ↔ σ(x) * y < σ(y) * x`, `count x` is computed by a loop over
`y < x`, where `σ(y)` is computed by trial division: strip the factor `2`, then try odd `d` while
`d * d ≤ c`, stripping full prime powers and multiplying by `1 + d + ⋯ + d^e`; the cofactor left
at the end is `1` or prime. This computation is proved equal to `ArithmeticFunction.sigma 1` for
every `y ≥ 1` (multiplicativity, with fuel bounds), and the kernel checks each row. -/

namespace OMA.P_oeis_a247034_R1_H1

open OMA.S_oeis_a247034

/-! ### Divisor sums by trial division -/

/-- Strip the factor `d` from `c`, updating `pw = d^k` and `s = 1 + d + ⋯ + d^k`. -/
noncomputable def strip (d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ × ℕ) (fun c _ s => (c, s))
    (fun _ ih c pw s => cond (Nat.beq (c % d) 0) (ih (c / d) (pw * d) (s + pw * d)) (c, s))

theorem strip_spec (d : ℕ) (hd : 2 ≤ d) : ∀ (f c k pw s : ℕ), 1 ≤ c → c ≤ f → pw = d ^ k →
    s = ∑ j ∈ Finset.range (k + 1), d ^ j →
    ∃ e, c = d ^ e * (strip d f c pw s).1 ∧
      (strip d f c pw s).2 = ∑ j ∈ Finset.range (k + e + 1), d ^ j ∧
      ¬ d ∣ (strip d f c pw s).1 ∧ 1 ≤ (strip d f c pw s).1 := by
  intro f
  induction f with
  | zero => intro c k pw s h1 h2; omega
  | succ f ih =>
    intro c k pw s h1 h2 hpw hs
    show ∃ e, c = d ^ e * (cond (Nat.beq (c % d) 0) (strip d f (c / d) (pw * d) (s + pw * d))
        (c, s)).1 ∧ (cond (Nat.beq (c % d) 0) (strip d f (c / d) (pw * d) (s + pw * d))
        (c, s)).2 = ∑ j ∈ Finset.range (k + e + 1), d ^ j ∧
        ¬ d ∣ (cond (Nat.beq (c % d) 0) (strip d f (c / d) (pw * d) (s + pw * d)) (c, s)).1 ∧
        1 ≤ (cond (Nat.beq (c % d) 0) (strip d f (c / d) (pw * d) (s + pw * d)) (c, s)).1
    cases hb : Nat.beq (c % d) 0
    · simp only [cond_false]
      refine ⟨0, by simp, by simp [hs], ?_, h1⟩
      intro h
      have := Nat.mod_eq_zero_of_dvd (show d ∣ c from h)
      rw [this] at hb
      simp at hb
    · simp only [cond_true]
      have hdc : d ∣ c := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
      have hcd : d ≤ c := Nat.le_of_dvd (by omega) hdc
      have h1' : 1 ≤ c / d := (Nat.one_le_div_iff (by omega)).mpr hcd
      have h2' : c / d ≤ f := by
        have : c / d < c := Nat.div_lt_self (by omega) (by omega)
        omega
      obtain ⟨e, he1, he2, he3, he4⟩ := ih (c / d) (k + 1) (pw * d) (s + pw * d) h1' h2'
        (by rw [hpw, pow_succ]) (by rw [hs, hpw, Finset.sum_range_succ _ (k + 1), pow_succ])
      refine ⟨e + 1, ?_, ?_, he3, he4⟩
      · rw [pow_succ, mul_comm (d ^ e) d, mul_assoc, ← he1, Nat.mul_div_cancel' hdc]
      · rw [he2, show k + 1 + e + 1 = k + (e + 1) + 1 by omega]

/-- A number `c < d * d` with no divisor in `[2, d)` is `1` or prime. -/
theorem stop_ok {c d : ℕ} (h1 : 1 ≤ c) (hq : ∀ q, 2 ≤ q → q < d → ¬ q ∣ c) (hc : c < d * d) :
    cond (Nat.beq c 1) 1 (c + 1) = ArithmeticFunction.sigma 1 c := by
  cases hb : Nat.beq c 1
  · have hc1 : c ≠ 1 := Nat.ne_of_beq_eq_false hb
    have hp : c.Prime := by
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < c) hnp
      have hm2 : 2 ≤ c.minFac := (Nat.minFac_prime hc1).two_le
      have hmd : d ≤ c.minFac := by
        by_contra hlt
        exact hq _ hm2 (by omega) (Nat.minFac_dvd c)
      have : d * d ≤ c.minFac ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hmd hmd
      omega
    simp only [cond_false]
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  · have hc1 : c = 1 := Nat.eq_of_beq_eq_true hb
    subst hc1
    simp

/-- One stripping step: continue with the cofactor and the multiplied accumulator. -/
noncomputable def stepS (ih : ℕ → ℕ → ℕ → ℕ) (d : ℕ) (r : ℕ × ℕ) (acc : ℕ) : ℕ :=
  ih r.1 (d + 2) (acc * r.2)

/-- Trial division by odd `d`, `d + 2`, … while `d * d ≤ c`; `lp f c d acc = acc * σ(c)`. -/
noncomputable def lp : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun c _ acc => acc * cond (Nat.beq c 1) 1 (c + 1))
    (fun _ ih c d acc => cond (Nat.blt c (d * d)) (acc * cond (Nat.beq c 1) 1 (c + 1))
      (cond (Nat.beq (c % d) 0) (stepS ih d (strip d c c 1 1) acc) (ih c (d + 2) acc)))

theorem lp_spec : ∀ (f c d acc : ℕ), 1 ≤ c → 3 ≤ d → d % 2 = 1 →
    (∀ q, 2 ≤ q → q < d → ¬ q ∣ c) → c < f + d →
    lp f c d acc = acc * ArithmeticFunction.sigma 1 c := by
  intro f
  induction f with
  | zero =>
    intro c d acc h1 hd hd2 hq hc
    show acc * cond (Nat.beq c 1) 1 (c + 1) = _
    rw [stop_ok h1 hq (lt_of_lt_of_le (by omega) (Nat.le_mul_self d))]
  | succ f ih =>
    intro c d acc h1 hd hd2 hq hc
    show cond (Nat.blt c (d * d)) (acc * cond (Nat.beq c 1) 1 (c + 1))
      (cond (Nat.beq (c % d) 0) (stepS (lp f) d (strip d c c 1 1) acc) (lp f c (d + 2) acc)) = _
    have h2 : ¬ 2 ∣ c := hq 2 le_rfl (by omega)
    have h2d : 2 ∣ d + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    cases hlt : Nat.blt c (d * d)
    · simp only [cond_false]
      cases hm : Nat.beq (c % d) 0
      · simp only [cond_false]
        have hnd : ¬ d ∣ c := by
          intro h
          rw [Nat.mod_eq_zero_of_dvd h] at hm
          simp at hm
        have hq' : ∀ q, 2 ≤ q → q < d + 2 → ¬ q ∣ c := by
          intro q hq2 hqd hqc
          rcases (by omega : q < d ∨ q = d ∨ q = d + 1) with h | h | h
          · exact hq q hq2 h hqc
          · subst h; exact hnd hqc
          · subst h; exact h2 (h2d.trans hqc)
        exact ih c (d + 2) acc h1 (by omega) (by omega) hq' (by omega)
      · simp only [cond_true]
        have hdc : d ∣ c := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hm)
        have hdp : d.Prime := by
          rw [Nat.prime_def_lt']
          exact ⟨by omega, fun m hm2 hmd hmdv => hq m hm2 hmd (hmdv.trans hdc)⟩
        obtain ⟨e, he1, he2, he3, he4⟩ := strip_spec d (by omega) c c 0 1 1 h1 le_rfl
          (by simp) (by simp)
        show lp f (strip d c c 1 1).1 (d + 2) (acc * (strip d c c 1 1).2) = _
        have hle : (strip d c c 1 1).1 ≤ c :=
          (Nat.le_mul_of_pos_left (strip d c c 1 1).1 (pow_pos (by omega : 0 < d) e)).trans_eq
            he1.symm
        have hq' : ∀ q, 2 ≤ q → q < d + 2 → ¬ q ∣ (strip d c c 1 1).1 := by
          intro q hq2 hqd hqc
          have hqc' : q ∣ c := by
            rw [he1]; exact Dvd.dvd.mul_left hqc _
          rcases (by omega : q < d ∨ q = d ∨ q = d + 1) with h | h | h
          · exact hq q hq2 h hqc'
          · subst h; exact he3 hqc
          · subst h; exact h2 (h2d.trans hqc')
        rw [ih _ (d + 2) _ he4 (by omega) (by omega) hq' (by omega)]
        have hcop : Nat.Coprime (d ^ e) (strip d c c 1 1).1 :=
          Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hdp).2 he3)
        conv_rhs => rw [he1]
        rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
          ArithmeticFunction.sigma_one_apply_prime_pow hdp, he2, zero_add, mul_assoc]
    · simp only [cond_true]
      rw [stop_ok h1 hq (by simpa using hlt)]

/-- `σ(y)` from the pair produced by stripping the factor `2`. -/
noncomputable def sigF (y : ℕ) (r : ℕ × ℕ) : ℕ := lp y r.1 3 r.2

/-- `σ(y)` by trial division. -/
noncomputable def sigT (y : ℕ) : ℕ := sigF y (strip 2 y y 1 1)

theorem sigT_eq (y : ℕ) (hy : 1 ≤ y) : sigT y = ArithmeticFunction.sigma 1 y := by
  obtain ⟨e, he1, he2, he3, he4⟩ := strip_spec 2 le_rfl y y 0 1 1 hy le_rfl (by simp) (by simp)
  show lp y (strip 2 y y 1 1).1 3 (strip 2 y y 1 1).2 = _
  have hle : (strip 2 y y 1 1).1 ≤ y :=
    (Nat.le_mul_of_pos_left (strip 2 y y 1 1).1 (pow_pos (by omega : 0 < 2) e)).trans_eq
      he1.symm
  have hq : ∀ q, 2 ≤ q → q < 3 → ¬ q ∣ (strip 2 y y 1 1).1 := by
    intro q hq2 hq3 hqd
    have : q = 2 := by omega
    subst this
    exact he3 hqd
  rw [lp_spec y _ 3 _ he4 le_rfl (by norm_num) hq (by omega)]
  have hcop : Nat.Coprime (2 ^ e) (strip 2 y y 1 1).1 :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 he3)
  conv_rhs => rw [he1]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, he2, zero_add]

/-! ### The count loop -/

/-- `cnt x sx f y acc = acc + #{z ∈ [y, y + f) | sx * z < σ(z) * x}`. -/
noncomputable def cnt (x sx : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun _ ih y acc => cond (Nat.blt (sx * y) (sigT y * x)) (ih (y + 1) (acc + 1))
      (ih (y + 1) acc))

theorem cnt_spec (x sx : ℕ) : ∀ (f y acc : ℕ), cnt x sx f y acc =
    acc + ∑ z ∈ Finset.Ico y (y + f), if sx * z < sigT z * x then 1 else 0 := by
  intro f
  induction f with
  | zero => intro y acc; show acc = _; simp
  | succ f ih =>
    intro y acc
    show cond (Nat.blt (sx * y) (sigT y * x)) (cnt x sx f (y + 1) (acc + 1))
      (cnt x sx f (y + 1) acc) = _
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : y < y + (f + 1)),
      show y + (f + 1) = y + 1 + f by omega]
    cases hb : Nat.blt (sx * y) (sigT y * x)
    · have : ¬ sx * y < sigT y * x := by
        intro h
        have h' : Nat.blt (sx * y) (sigT y * x) = true := by simpa using h
        rw [h'] at hb
        cases hb
      simp only [cond_false, ih, if_neg this]
      omega
    · have : sx * y < sigT y * x := by simpa using hb
      simp only [cond_true, ih, if_pos this]
      omega

/-! ### Rows -/

/-- Row `n` of the table: `x`, `σ(x)` is the stored pair, and `count x = n`. -/
noncomputable def rowOK (XL : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  Nat.ble 1 (XL.getD n (1, 1)).1 && Nat.beq (sigT (XL.getD n (1, 1)).1) (XL.getD n (1, 1)).2 &&
    Nat.beq (cnt (XL.getD n (1, 1)).1 (XL.getD n (1, 1)).2 ((XL.getD n (1, 1)).1 - 1) 1 0) n

theorem count_eq (x : ℕ) (hx : 1 ≤ x) :
    count x = cnt x (ArithmeticFunction.sigma 1 x) (x - 1) 1 0 := by
  rw [cnt_spec, zero_add, show 1 + (x - 1) = x by omega, count, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.mem_Ico] at hy
  have hy0 : (0 : ℚ) < y := by exact_mod_cast (by omega : 0 < y)
  have hx0 : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
  have hiff : abundancy x < abundancy y ↔
      ArithmeticFunction.sigma 1 x * y < sigT y * x := by
    unfold abundancy
    rw [div_lt_div_iff₀ hx0 hy0, sigT_eq y hy.1]
    constructor <;> intro h <;> exact_mod_cast h
  by_cases hc : abundancy x < abundancy y
  · rw [if_pos hc, if_pos (hiff.1 hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h))]

theorem row_sound (XL : List (ℕ × ℕ)) (n : ℕ) (h : rowOK XL n = true) :
    ∃ x : ℕ, 1 ≤ x ∧ count x = n := by
  simp only [rowOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hx : 1 ≤ (XL.getD n (1, 1)).1 := by simpa using h1
  have hs := Nat.eq_of_beq_eq_true h2
  refine ⟨_, hx, ?_⟩
  rw [count_eq _ hx, ← sigT_eq _ hx, hs]
  exact Nat.eq_of_beq_eq_true h3


/-- `(x, σ x)` for `n = 0, …, 100`. -/
def XL : List (ℕ × ℕ) := [(1, 1), (3, 4), (10, 18), (5, 6), (9, 13), (7, 8), (15, 24), (32, 63), (132, 336), (11, 12), (21, 32), (13, 14), (44, 84), (70, 144), (52, 98), (17, 18), (25, 31), (19, 20), (38, 60), (33, 48), (198, 468), (23, 24), (35, 48), (46, 72), (39, 56), (76, 140), (234, 546), (29, 30), (220, 504), (31, 32), (224, 504), (62, 96), (51, 72), (136, 270), (260, 588), (37, 38), (57, 80), (55, 72), (74, 114), (41, 42), (1170, 3276), (43, 44), (196, 399), (82, 126), (69, 96), (47, 48), (10440, 35100), (154, 288), (222, 456), (94, 144), (520, 1260), (53, 54), (744, 1920), (148, 266), (77, 96), (190, 360), (87, 120), (59, 60), (182, 336), (61, 62), (93, 128), (352, 756), (350, 744), (165, 288), (118, 180), (67, 68), (91, 112), (95, 120), (1944, 5460), (71, 72), (188, 336), (73, 74), (1392, 3720), (111, 152), (616, 1440), (800, 1953), (250, 468), (79, 80), (142, 216), (212, 378), (146, 222), (83, 84), (296, 570), (558, 1248), (1040, 2604), (129, 176), (368, 744), (89, 90), (119, 144), (125, 156), (4896, 14742), (980, 2394), (244, 434), (121, 133), (171, 260), (97, 98), (728, 1680), (310, 576), (804, 1904), (101, 102), (178, 270)]


theorem r0 : rowOK XL 0 = true := by decide +kernel
theorem r1 : rowOK XL 1 = true := by decide +kernel
theorem r2 : rowOK XL 2 = true := by decide +kernel
theorem r3 : rowOK XL 3 = true := by decide +kernel
theorem r4 : rowOK XL 4 = true := by decide +kernel
theorem r5 : rowOK XL 5 = true := by decide +kernel
theorem r6 : rowOK XL 6 = true := by decide +kernel
theorem r7 : rowOK XL 7 = true := by decide +kernel
theorem r8 : rowOK XL 8 = true := by decide +kernel
theorem r9 : rowOK XL 9 = true := by decide +kernel
theorem r10 : rowOK XL 10 = true := by decide +kernel
theorem r11 : rowOK XL 11 = true := by decide +kernel
theorem r12 : rowOK XL 12 = true := by decide +kernel
theorem r13 : rowOK XL 13 = true := by decide +kernel
theorem r14 : rowOK XL 14 = true := by decide +kernel
theorem r15 : rowOK XL 15 = true := by decide +kernel
theorem r16 : rowOK XL 16 = true := by decide +kernel
theorem r17 : rowOK XL 17 = true := by decide +kernel
theorem r18 : rowOK XL 18 = true := by decide +kernel
theorem r19 : rowOK XL 19 = true := by decide +kernel
theorem r20 : rowOK XL 20 = true := by decide +kernel
theorem r21 : rowOK XL 21 = true := by decide +kernel
theorem r22 : rowOK XL 22 = true := by decide +kernel
theorem r23 : rowOK XL 23 = true := by decide +kernel
theorem r24 : rowOK XL 24 = true := by decide +kernel
theorem r25 : rowOK XL 25 = true := by decide +kernel
theorem r26 : rowOK XL 26 = true := by decide +kernel
theorem r27 : rowOK XL 27 = true := by decide +kernel
theorem r28 : rowOK XL 28 = true := by decide +kernel
theorem r29 : rowOK XL 29 = true := by decide +kernel
theorem r30 : rowOK XL 30 = true := by decide +kernel
theorem r31 : rowOK XL 31 = true := by decide +kernel
theorem r32 : rowOK XL 32 = true := by decide +kernel
theorem r33 : rowOK XL 33 = true := by decide +kernel
theorem r34 : rowOK XL 34 = true := by decide +kernel
theorem r35 : rowOK XL 35 = true := by decide +kernel
theorem r36 : rowOK XL 36 = true := by decide +kernel
theorem r37 : rowOK XL 37 = true := by decide +kernel
theorem r38 : rowOK XL 38 = true := by decide +kernel
theorem r39 : rowOK XL 39 = true := by decide +kernel
theorem r40 : rowOK XL 40 = true := by decide +kernel
theorem r41 : rowOK XL 41 = true := by decide +kernel
theorem r42 : rowOK XL 42 = true := by decide +kernel
theorem r43 : rowOK XL 43 = true := by decide +kernel
theorem r44 : rowOK XL 44 = true := by decide +kernel
theorem r45 : rowOK XL 45 = true := by decide +kernel
theorem r46 : rowOK XL 46 = true := by decide +kernel
theorem r47 : rowOK XL 47 = true := by decide +kernel
theorem r48 : rowOK XL 48 = true := by decide +kernel
theorem r49 : rowOK XL 49 = true := by decide +kernel
theorem r50 : rowOK XL 50 = true := by decide +kernel
theorem r51 : rowOK XL 51 = true := by decide +kernel
theorem r52 : rowOK XL 52 = true := by decide +kernel
theorem r53 : rowOK XL 53 = true := by decide +kernel
theorem r54 : rowOK XL 54 = true := by decide +kernel
theorem r55 : rowOK XL 55 = true := by decide +kernel
theorem r56 : rowOK XL 56 = true := by decide +kernel
theorem r57 : rowOK XL 57 = true := by decide +kernel
theorem r58 : rowOK XL 58 = true := by decide +kernel
theorem r59 : rowOK XL 59 = true := by decide +kernel
theorem r60 : rowOK XL 60 = true := by decide +kernel
theorem r61 : rowOK XL 61 = true := by decide +kernel
theorem r62 : rowOK XL 62 = true := by decide +kernel
theorem r63 : rowOK XL 63 = true := by decide +kernel
theorem r64 : rowOK XL 64 = true := by decide +kernel
theorem r65 : rowOK XL 65 = true := by decide +kernel
theorem r66 : rowOK XL 66 = true := by decide +kernel
theorem r67 : rowOK XL 67 = true := by decide +kernel
theorem r68 : rowOK XL 68 = true := by decide +kernel
theorem r69 : rowOK XL 69 = true := by decide +kernel
theorem r70 : rowOK XL 70 = true := by decide +kernel
theorem r71 : rowOK XL 71 = true := by decide +kernel
theorem r72 : rowOK XL 72 = true := by decide +kernel
theorem r73 : rowOK XL 73 = true := by decide +kernel
theorem r74 : rowOK XL 74 = true := by decide +kernel
theorem r75 : rowOK XL 75 = true := by decide +kernel
theorem r76 : rowOK XL 76 = true := by decide +kernel
theorem r77 : rowOK XL 77 = true := by decide +kernel
theorem r78 : rowOK XL 78 = true := by decide +kernel
theorem r79 : rowOK XL 79 = true := by decide +kernel
theorem r80 : rowOK XL 80 = true := by decide +kernel
theorem r81 : rowOK XL 81 = true := by decide +kernel
theorem r82 : rowOK XL 82 = true := by decide +kernel
theorem r83 : rowOK XL 83 = true := by decide +kernel
theorem r84 : rowOK XL 84 = true := by decide +kernel
theorem r85 : rowOK XL 85 = true := by decide +kernel
theorem r86 : rowOK XL 86 = true := by decide +kernel
theorem r87 : rowOK XL 87 = true := by decide +kernel
theorem r88 : rowOK XL 88 = true := by decide +kernel
theorem r89 : rowOK XL 89 = true := by decide +kernel
theorem r90 : rowOK XL 90 = true := by decide +kernel
theorem r91 : rowOK XL 91 = true := by decide +kernel
theorem r92 : rowOK XL 92 = true := by decide +kernel
theorem r93 : rowOK XL 93 = true := by decide +kernel
theorem r94 : rowOK XL 94 = true := by decide +kernel
theorem r95 : rowOK XL 95 = true := by decide +kernel
theorem r96 : rowOK XL 96 = true := by decide +kernel
theorem r97 : rowOK XL 97 = true := by decide +kernel
theorem r98 : rowOK XL 98 = true := by decide +kernel
theorem r99 : rowOK XL 99 = true := by decide +kernel
theorem r100 : rowOK XL 100 = true := by decide +kernel

theorem h1_holds : OMA.R_oeis_a247034_R1.H1 := by
  intro n hn
  interval_cases n
  · exact row_sound XL 0 r0
  · exact row_sound XL 1 r1
  · exact row_sound XL 2 r2
  · exact row_sound XL 3 r3
  · exact row_sound XL 4 r4
  · exact row_sound XL 5 r5
  · exact row_sound XL 6 r6
  · exact row_sound XL 7 r7
  · exact row_sound XL 8 r8
  · exact row_sound XL 9 r9
  · exact row_sound XL 10 r10
  · exact row_sound XL 11 r11
  · exact row_sound XL 12 r12
  · exact row_sound XL 13 r13
  · exact row_sound XL 14 r14
  · exact row_sound XL 15 r15
  · exact row_sound XL 16 r16
  · exact row_sound XL 17 r17
  · exact row_sound XL 18 r18
  · exact row_sound XL 19 r19
  · exact row_sound XL 20 r20
  · exact row_sound XL 21 r21
  · exact row_sound XL 22 r22
  · exact row_sound XL 23 r23
  · exact row_sound XL 24 r24
  · exact row_sound XL 25 r25
  · exact row_sound XL 26 r26
  · exact row_sound XL 27 r27
  · exact row_sound XL 28 r28
  · exact row_sound XL 29 r29
  · exact row_sound XL 30 r30
  · exact row_sound XL 31 r31
  · exact row_sound XL 32 r32
  · exact row_sound XL 33 r33
  · exact row_sound XL 34 r34
  · exact row_sound XL 35 r35
  · exact row_sound XL 36 r36
  · exact row_sound XL 37 r37
  · exact row_sound XL 38 r38
  · exact row_sound XL 39 r39
  · exact row_sound XL 40 r40
  · exact row_sound XL 41 r41
  · exact row_sound XL 42 r42
  · exact row_sound XL 43 r43
  · exact row_sound XL 44 r44
  · exact row_sound XL 45 r45
  · exact row_sound XL 46 r46
  · exact row_sound XL 47 r47
  · exact row_sound XL 48 r48
  · exact row_sound XL 49 r49
  · exact row_sound XL 50 r50
  · exact row_sound XL 51 r51
  · exact row_sound XL 52 r52
  · exact row_sound XL 53 r53
  · exact row_sound XL 54 r54
  · exact row_sound XL 55 r55
  · exact row_sound XL 56 r56
  · exact row_sound XL 57 r57
  · exact row_sound XL 58 r58
  · exact row_sound XL 59 r59
  · exact row_sound XL 60 r60
  · exact row_sound XL 61 r61
  · exact row_sound XL 62 r62
  · exact row_sound XL 63 r63
  · exact row_sound XL 64 r64
  · exact row_sound XL 65 r65
  · exact row_sound XL 66 r66
  · exact row_sound XL 67 r67
  · exact row_sound XL 68 r68
  · exact row_sound XL 69 r69
  · exact row_sound XL 70 r70
  · exact row_sound XL 71 r71
  · exact row_sound XL 72 r72
  · exact row_sound XL 73 r73
  · exact row_sound XL 74 r74
  · exact row_sound XL 75 r75
  · exact row_sound XL 76 r76
  · exact row_sound XL 77 r77
  · exact row_sound XL 78 r78
  · exact row_sound XL 79 r79
  · exact row_sound XL 80 r80
  · exact row_sound XL 81 r81
  · exact row_sound XL 82 r82
  · exact row_sound XL 83 r83
  · exact row_sound XL 84 r84
  · exact row_sound XL 85 r85
  · exact row_sound XL 86 r86
  · exact row_sound XL 87 r87
  · exact row_sound XL 88 r88
  · exact row_sound XL 89 r89
  · exact row_sound XL 90 r90
  · exact row_sound XL 91 r91
  · exact row_sound XL 92 r92
  · exact row_sound XL 93 r93
  · exact row_sound XL 94 r94
  · exact row_sound XL 95 r95
  · exact row_sound XL 96 r96
  · exact row_sound XL 97 r97
  · exact row_sound XL 98 r98
  · exact row_sound XL 99 r99
  · exact row_sound XL 100 r100

end OMA.P_oeis_a247034_R1_H1

theorem OMA.solution : OMA.R_oeis_a247034_R1.H1 := OMA.P_oeis_a247034_R1_H1.h1_holds
