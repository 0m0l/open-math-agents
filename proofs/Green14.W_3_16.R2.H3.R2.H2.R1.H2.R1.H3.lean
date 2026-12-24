import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1

-- Credit: @GusEllerm

namespace Green14W316R1H2_H3

private def low238 : ℕ := (1 <<< 238) - 1

private def repLane (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let h := (m + 1) / 2
    let half := repLane w h
    let dbl := half ||| (half <<< (512 * h))
    if (m + 1) % 2 = 0 then dbl else dbl ||| (w <<< (512 * m))

private def InLanes (m X : ℕ) : Prop :=
  ∀ j r, r < 512 → X.testBit (512 * j + r) = true → j < m ∧ r < 238

private def ValidLane (c : ℕ → Bool) (R B j : ℕ) : Prop :=
  (∀ x < 238, R.testBit (512 * j + x) = true → c x = true) ∧
  (∀ x < 238, B.testBit (512 * j + x) = true → c x = false)

private lemma testBit_low238 (r : ℕ) : low238.testBit r = decide (r < 238) := by
  rw [low238, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_repLane (w : ℕ) (hw : ∀ r, w.testBit r = true → r < 238) :
    ∀ m j r, r < 512 → (repLane w m).testBit (512 * j + r) = (decide (j < m) && w.testBit r) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro j r hr
    cases m with
    | zero => simp [repLane]
    | succ m =>
      rw [repLane]
      set h := (m + 1) / 2
      have hlt : h < m + 1 := by omega
      have hdbl : ∀ j' r', r' < 512 →
          (repLane w h ||| (repLane w h <<< (512 * h))).testBit (512 * j' + r') =
            (decide (j' < 2 * h) && w.testBit r') := by
        intro j' r' hr'
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih h hlt j' r' hr']
        by_cases hj1 : j' < h
        · have hnot : ¬ (512 * h ≤ 512 * j' + r') := by omega
          simp [hj1, hnot, show j' < 2 * h by omega]
        · have hge : 512 * h ≤ 512 * j' + r' := by omega
          have hsub : 512 * j' + r' - 512 * h = 512 * (j' - h) + r' := by omega
          rw [decide_eq_true hge, Bool.true_and, hsub, ih h hlt (j' - h) r' hr']
          have h1 : decide (j' < h) = false := decide_eq_false hj1
          have h2 : decide (j' - h < h) = decide (j' < 2 * h) := by
            by_cases hlt2 : j' < 2 * h <;> simp [hlt2, show j' - h < h ↔ j' < 2 * h by omega]
          simp [h1, h2]
      split_ifs with hev
      · rw [hdbl j r hr]
        have h2h : 2 * h = m + 1 := by omega
        rw [h2h]
      · rw [Nat.testBit_or, hdbl j r hr, Nat.testBit_shiftLeft]
        have h2h : 2 * h = m := by omega
        rw [h2h]
        by_cases hjm : j < m
        · have hnot : ¬ (512 * m ≤ 512 * j + r) := by omega
          simp [hjm, hnot, show j < m + 1 by omega]
        · by_cases hjeq : j = m
          · subst hjeq
            have hge : 512 * j ≤ 512 * j + r := by omega
            have hsub : 512 * j + r - 512 * j = r := by omega
            simp [hge, hsub]
          · have hge : 512 * m ≤ 512 * j + r := by omega
            have hgt : 238 ≤ 512 * j + r - 512 * m := by omega
            have hw0 : w.testBit (512 * j + r - 512 * m) = false := by
              cases hwb : w.testBit (512 * j + r - 512 * m)
              · rfl
              · exfalso; have := hw _ hwb; omega
            have hnot1 : ¬ (j < m) := by omega
            have hnot2 : ¬ (j < m + 1) := by omega
            simp [hnot1, hnot2, hge, hw0]

private lemma inLanes_and_mask (m X : ℕ) : InLanes m (X &&& repLane low238 m) := by
  intro j r hr hbit
  rw [Nat.testBit_and, testBit_repLane low238 (fun k hk => by rw [testBit_low238] at hk; exact of_decide_eq_true hk) m j r hr,
    testBit_low238] at hbit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
  exact hbit.2

private lemma inLanes_or {m X Y : ℕ} (hX : InLanes m X) (hY : InLanes m Y) : InLanes m (X ||| Y) := by
  intro j r hr hbit
  rw [Nat.testBit_or, Bool.or_eq_true] at hbit
  exact hbit.elim (hX j r hr) (hY j r hr)

private lemma testBit_shr_lane {m X j x s : ℕ} (hX : InLanes m X)
    (hx : x < 238) (hs : s ≤ 238)
    (hbit : (X >>> s).testBit (512 * j + x) = true) :
    x + s < 238 ∧ X.testBit (512 * j + (x + s)) = true := by
  rw [Nat.testBit_shiftRight] at hbit
  have heq : s + (512 * j + x) = 512 * j + (x + s) := by omega
  rw [heq] at hbit
  exact ⟨(hX j (x + s) (by omega) hbit).2, hbit⟩

private lemma testBit_shl_lane {m X j x s : ℕ} (hX : InLanes m X)
    (hx : x < 238) (hs : s ≤ 238)
    (hbit : (X <<< s).testBit (512 * j + x) = true) :
    s ≤ x ∧ X.testBit (512 * j + (x - s)) = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hbit
  by_cases hsx : s ≤ x
  · have heq : 512 * j + x - s = 512 * j + (x - s) := by omega
    rw [heq] at hbit
    exact ⟨hsx, hbit.2⟩
  · exfalso
    have hjpos : 1 ≤ j := by omega
    have heq : 512 * j + x - s = 512 * (j - 1) + (512 + x - s) := by omega
    rw [heq] at hbit
    have := (hX (j - 1) (512 + x - s) (by omega) hbit.2).2
    omega

private def prop3Step (M R B d : ℕ) : ℕ :=
  let r1 := R >>> d
  let r2 := R >>> (2 * d)
  let b0 := (R &&& r1) <<< (2 * d)
  let b1 := (R &&& r2) <<< d
  let b2 := r1 &&& r2
  B ||| ((b0 ||| b1 ||| b2) &&& M)

private lemma prop3Step_sound {c : ℕ → Bool} {m R B d j : ℕ}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hd1 : 0 < d) (hd2 : d ≤ 118)
    (hRin : InLanes m R) (hBin : InLanes m B) (hv : ValidLane c R B j) :
    InLanes m (prop3Step (repLane low238 m) R B d) ∧
    ValidLane c R (prop3Step (repLane low238 m) R B d) j := by
  refine ⟨inLanes_or hBin (inLanes_and_mask m _), hv.1, ?_⟩
  intro x hx hbit
  simp only [prop3Step, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hbit
  rcases hbit with hB | ⟨((hb0 | hb1) | hb2), _⟩
  · exact hv.2 x hx hB
  · obtain ⟨hle, h1⟩ := testBit_shl_lane (fun j' r' hr' h => hRin j' r' hr' (Nat.testBit_and _ _ _ ▸ h |> Bool.and_eq_true_iff.mp |>.1)) hx (by omega) hb0
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    obtain ⟨_, h2⟩ := testBit_shr_lane hRin (by omega) (by omega) h1.2
    cases hcx : c x
    · rfl
    · exfalso
      apply hr (x - 2 * d) d hd1 (by omega)
      intro t
      fin_cases t
      · simpa using hv.1 (x - 2 * d) (by omega) h1.1
      · simpa [show x - 2 * d + 1 * d = x - 2 * d + d by omega] using hv.1 (x - 2 * d + d) (by omega) h2
      · simpa [show x - 2 * d + 2 * d = x by omega] using hcx
  · obtain ⟨hle, h1⟩ := testBit_shl_lane (fun j' r' hr' h => hRin j' r' hr' (Nat.testBit_and _ _ _ ▸ h |> Bool.and_eq_true_iff.mp |>.1)) hx (by omega) hb1
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    obtain ⟨h2lt, h2⟩ := testBit_shr_lane hRin (by omega) (by omega) h1.2
    cases hcx : c x
    · rfl
    · exfalso
      apply hr (x - d) d hd1 (by omega)
      intro t
      fin_cases t
      · simpa using hv.1 (x - d) (by omega) h1.1
      · simpa [show x - d + d = x by omega] using hcx
      · simpa using hv.1 (x - d + 2 * d) h2lt h2
  · obtain ⟨h1lt, h1⟩ := testBit_shr_lane hRin hx (by omega) hb2.1
    obtain ⟨h2lt, h2⟩ := testBit_shr_lane hRin hx (by omega) hb2.2
    cases hcx : c x
    · rfl
    · exfalso
      apply hr x d hd1 h2lt
      intro t
      fin_cases t
      · simpa using hcx
      · simpa [show x + 1 * d = x + d by omega] using hv.1 (x + d) h1lt h1
      · simpa using hv.1 (x + 2 * d) h2lt h2

private def prop3All (M R B : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ
    | 0, acc => acc
    | d + 1, acc => go d (prop3Step M R acc (d + 1))
  go 118 B

private lemma prop3All_sound {c : ℕ → Bool} {m R B j : ℕ}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hRin : InLanes m R) (hBin : InLanes m B) (hv : ValidLane c R B j) :
    InLanes m (prop3All (repLane low238 m) R B) ∧
    ValidLane c R (prop3All (repLane low238 m) R B) j := by
  have hgo : ∀ d acc, d ≤ 118 → InLanes m acc → ValidLane c R acc j →
      InLanes m (prop3All.go (repLane low238 m) R d acc) ∧
      ValidLane c R (prop3All.go (repLane low238 m) R d acc) j := by
    intro d
    induction d with
    | zero => intro acc _ hin hv'; exact ⟨hin, hv'⟩
    | succ d ih =>
      intro acc hd hin hv'
      obtain ⟨hin1, hv1⟩ := prop3Step_sound hr (by omega) hd hRin hin hv'
      exact ih _ (by omega) hin1 hv1
  exact hgo 118 B (le_refl _) hBin hv

private def prop16Step (M R B d : ℕ) : ℕ :=
  let a2 := B &&& (B >>> d)
  let h2 := (B &&& (M >>> d)) ||| (M &&& (B >>> d))
  let a4 := a2 &&& (a2 >>> (2 * d))
  let h4 := (a2 &&& (h2 >>> (2 * d))) ||| (h2 &&& (a2 >>> (2 * d)))
  let a8 := a4 &&& (a4 >>> (4 * d))
  let h8 := (a4 &&& (h4 >>> (4 * d))) ||| (h4 &&& (a4 >>> (4 * d)))
  let a16 := a8 &&& (a8 >>> (8 * d))
  let h16 := (a8 &&& (h8 >>> (8 * d))) ||| (h8 &&& (a8 >>> (8 * d)))
  let s2 := h16 ||| (h16 <<< d)
  let s4 := s2 ||| (s2 <<< (2 * d))
  let s8 := s4 ||| (s4 <<< (4 * d))
  let s16 := s8 ||| (s8 <<< (8 * d))
  R ||| ((a16 ||| (s16 &&& (M ^^^ B))) &&& M)

private lemma ap_all_and_hole {m B d : ℕ} (_hd : d ≤ 15) (_hBin : InLanes m B) :
    ∀ (L : ℕ) (a h : ℕ), 1 ≤ L → L ≤ 8 → L * d ≤ 120 →
      InLanes m a → InLanes m h →
      (∀ j x, x < 238 → a.testBit (512 * j + x) = true →
        x + (L - 1) * d < 238 ∧ ∀ t < L, B.testBit (512 * j + (x + t * d)) = true) →
      (∀ j x, x < 238 → h.testBit (512 * j + x) = true →
        x + (L - 1) * d < 238 ∧ ∃ u < L, ∀ t < L, t ≠ u → B.testBit (512 * j + (x + t * d)) = true) →
      let a' := a &&& (a >>> (L * d))
      let h' := (a &&& (h >>> (L * d))) ||| (h &&& (a >>> (L * d)))
      InLanes m a' ∧ InLanes m h' ∧
      (∀ j x, x < 238 → a'.testBit (512 * j + x) = true →
        x + (2 * L - 1) * d < 238 ∧ ∀ t < 2 * L, B.testBit (512 * j + (x + t * d)) = true) ∧
      (∀ j x, x < 238 → h'.testBit (512 * j + x) = true →
        x + (2 * L - 1) * d < 238 ∧ ∃ u < 2 * L, ∀ t < 2 * L, t ≠ u → B.testBit (512 * j + (x + t * d)) = true) := by
  intro L a h hL1 hL hLd haIn hhIn haSpec hhSpec
  have h2L : (2 * L - 1) * d = L * d + (L - 1) * d := by rw [← Nat.add_mul]; congr 1; omega
  have ha'In : InLanes m (a &&& (a >>> (L * d))) := fun j r hr hb =>
    haIn j r hr ((Bool.and_eq_true_iff.mp (Nat.testBit_and _ _ _ ▸ hb)).1)
  have hh'In : InLanes m ((a &&& (h >>> (L * d))) ||| (h &&& (a >>> (L * d)))) :=
    inLanes_or
      (fun j r hr hb => haIn j r hr ((Bool.and_eq_true_iff.mp (Nat.testBit_and _ _ _ ▸ hb)).1))
      (fun j r hr hb => hhIn j r hr ((Bool.and_eq_true_iff.mp (Nat.testBit_and _ _ _ ▸ hb)).1))
  refine ⟨ha'In, hh'In, ?_, ?_⟩
  · intro j x hx hb
    rw [Nat.testBit_and, Bool.and_eq_true] at hb
    obtain ⟨hlt1, h1⟩ := haSpec j x hx hb.1
    obtain ⟨hx2, hb2⟩ := testBit_shr_lane haIn hx (by omega) hb.2
    obtain ⟨hlt2, h2⟩ := haSpec j (x + L * d) hx2 hb2
    refine ⟨by omega, fun t ht => ?_⟩
    by_cases htL : t < L
    · exact h1 t htL
    · have heq : x + t * d = x + L * d + (t - L) * d := by
        have : t = L + (t - L) := by omega
        calc x + t * d = x + (L + (t - L)) * d := by rw [← this]
          _ = x + L * d + (t - L) * d := by ring
      rw [heq]; exact h2 (t - L) (by omega)
  · intro j x hx hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h1 | h2
    · rw [Nat.testBit_and, Bool.and_eq_true] at h1
      obtain ⟨hlt1, ha1⟩ := haSpec j x hx h1.1
      obtain ⟨hx2, hh2⟩ := testBit_shr_lane hhIn hx (by omega) h1.2
      obtain ⟨hlt2, u, hu, hhu⟩ := hhSpec j (x + L * d) hx2 hh2
      refine ⟨by omega, L + u, by omega, fun t ht htu => ?_⟩
      by_cases htL : t < L
      · exact ha1 t htL
      · have heq : x + t * d = x + L * d + (t - L) * d := by
          have : t = L + (t - L) := by omega
          calc x + t * d = x + (L + (t - L)) * d := by rw [← this]
            _ = x + L * d + (t - L) * d := by ring
        rw [heq]; exact hhu (t - L) (by omega) (by omega)
    · rw [Nat.testBit_and, Bool.and_eq_true] at h2
      obtain ⟨hlt1, u, hu, hhu⟩ := hhSpec j x hx h2.1
      obtain ⟨hx2, ha2⟩ := testBit_shr_lane haIn hx (by omega) h2.2
      obtain ⟨hlt2, ha2s⟩ := haSpec j (x + L * d) hx2 ha2
      refine ⟨by omega, u, by omega, fun t ht htu => ?_⟩
      by_cases htL : t < L
      · exact hhu t htL htu
      · have heq : x + t * d = x + L * d + (t - L) * d := by
          have : t = L + (t - L) := by omega
          calc x + t * d = x + (L + (t - L)) * d := by rw [← this]
            _ = x + L * d + (t - L) * d := by ring
        rw [heq]; exact ha2s (t - L) (by omega)

private lemma spread_step {m X : ℕ} (s : ℕ) (hXin : InLanes m X) (hs : s ≤ 120)
    (hbound : ∀ j x, x < 238 → X.testBit (512 * j + x) = true → x + s < 238) :
    InLanes m (X ||| (X <<< s)) ∧
    ∀ j y, y < 238 → (X ||| (X <<< s)).testBit (512 * j + y) = true →
      ∃ b < 2, b * s ≤ y ∧ X.testBit (512 * j + (y - b * s)) = true := by
  constructor
  · refine inLanes_or hXin ?_
    intro j r hr hb
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
    by_cases hrs : s ≤ r
    · have heq : 512 * j + r - s = 512 * j + (r - s) := by omega
      rw [heq] at hb
      obtain ⟨hjm, hrl⟩ := hXin j (r - s) (by omega) hb.2
      have hbd := hbound j (r - s) hrl hb.2
      exact ⟨hjm, by omega⟩
    · exfalso
      have hj1 : 1 ≤ j := by omega
      have heq : 512 * j + r - s = 512 * (j - 1) + (512 + r - s) := by omega
      rw [heq] at hb
      have := (hXin (j - 1) (512 + r - s) (by omega) hb.2).2
      omega
  · intro j y hy hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h0 | h1
    · exact ⟨0, by omega, by omega, by simpa using h0⟩
    · obtain ⟨hsy, hx⟩ := testBit_shl_lane hXin hy (by omega) h1
      exact ⟨1, by omega, by omega, by simpa using hx⟩

private lemma prop16Step_sound {c : ℕ → Bool} {m R B d j : ℕ}
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hd1 : 0 < d) (hd2 : d ≤ 15)
    (hRin : InLanes m R) (hBin : InLanes m B) (hv : ValidLane c R B j) :
    InLanes m (prop16Step (repLane low238 m) R B d) ∧
    ValidLane c (prop16Step (repLane low238 m) R B d) B j := by
  set M := repLane low238 m
  have hMin : InLanes m M := by
    intro j' r' hr' hbit
    rw [testBit_repLane low238 (fun k hk => by rw [testBit_low238] at hk; exact of_decide_eq_true hk) m j' r' hr',
      testBit_low238, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbit
    exact hbit
  have h1a : ∀ j' x, x < 238 → B.testBit (512 * j' + x) = true →
      x + (1 - 1) * d < 238 ∧ ∀ t < 1, B.testBit (512 * j' + (x + t * d)) = true := by
    intro j' x hx h
    refine ⟨by omega, fun t ht => ?_⟩
    have h0 : t = 0 := by omega
    simpa [h0] using h
  have h1h : ∀ j' x, x < 238 → M.testBit (512 * j' + x) = true →
      x + (1 - 1) * d < 238 ∧ ∃ u < 1, ∀ t < 1, t ≠ u → B.testBit (512 * j' + (x + t * d)) = true :=
    fun j' x hx _ => ⟨by omega, 0, by omega, fun t ht htu => by omega⟩
  obtain ⟨ha2In, hh2In, ha2S, hh2S⟩ := ap_all_and_hole hd2 hBin 1 B M (by omega) (by omega) (by omega) hBin hMin h1a h1h
  obtain ⟨ha4In, hh4In, ha4S, hh4S⟩ := ap_all_and_hole hd2 hBin 2 _ _ (by omega) (by omega) (by omega) ha2In hh2In ha2S hh2S
  obtain ⟨ha8In, hh8In, ha8S, hh8S⟩ := ap_all_and_hole hd2 hBin 4 _ _ (by omega) (by omega) (by omega) ha4In hh4In ha4S hh4S
  obtain ⟨ha16In, hh16In, ha16S, hh16S⟩ := ap_all_and_hole hd2 hBin 8 _ _ (by omega) (by omega) (by omega) ha8In hh8In ha8S hh8S
  simp only [show 1 * d = d by omega, show 2 * 8 = 16 by omega] at ha2In hh2In ha4In hh4In ha8In hh8In ha16In hh16In ha16S hh16S
  set a2 := B &&& (B >>> d)
  set h2 := (B &&& (M >>> d)) ||| (M &&& (B >>> d))
  set a4 := a2 &&& (a2 >>> (2 * d))
  set h4 := (a2 &&& (h2 >>> (2 * d))) ||| (h2 &&& (a2 >>> (2 * d)))
  set a8 := a4 &&& (a4 >>> (4 * d))
  set h8 := (a4 &&& (h4 >>> (4 * d))) ||| (h4 &&& (a4 >>> (4 * d)))
  set a16 := a8 &&& (a8 >>> (8 * d))
  set h16 := (a8 &&& (h8 >>> (8 * d))) ||| (h8 &&& (a8 >>> (8 * d)))
  obtain ⟨hs2In, hs2S⟩ := spread_step d hh16In (by omega) (fun j' x hx h => by have := (hh16S j' x hx h).1; omega)
  set s2 := h16 ||| (h16 <<< d)
  have hs2B : ∀ j' y, y < 238 → s2.testBit (512 * j' + y) = true →
      ∃ t < 2, t * d ≤ y ∧ h16.testBit (512 * j' + (y - t * d)) = true ∧ y + 14 * d < 238 := by
    intro j' y hy h
    obtain ⟨b0, hb0, hle, hh⟩ := hs2S j' y hy h
    have hlt := (hh16S j' (y - b0 * d) (by omega) hh).1
    have hb0d : b0 * d ≤ d := by nlinarith
    exact ⟨b0, hb0, hle, hh, by omega⟩
  obtain ⟨hs4In, hs4S⟩ := spread_step (2 * d) hs2In (by omega) (fun j' x hx h => by obtain ⟨_, _, _, _, hlt⟩ := hs2B j' x hx h; omega)
  set s4 := s2 ||| (s2 <<< (2 * d))
  have hs4B : ∀ j' y, y < 238 → s4.testBit (512 * j' + y) = true →
      ∃ t < 4, t * d ≤ y ∧ h16.testBit (512 * j' + (y - t * d)) = true ∧ y + 12 * d < 238 := by
    intro j' y hy h
    obtain ⟨b1, hb1, hle1, hs2h⟩ := hs4S j' y hy h
    obtain ⟨b0, hb0, hle0, hh, _⟩ := hs2B j' (y - b1 * (2 * d)) (by omega) hs2h
    have hlt := (hh16S j' (y - b1 * (2 * d) - b0 * d) (by omega) hh).1
    have htd : (b0 + 2 * b1) * d = b1 * (2 * d) + b0 * d := by ring
    have hb1d : b1 * (2 * d) ≤ 2 * d := by nlinarith
    have hb0d : b0 * d ≤ d := by nlinarith
    refine ⟨b0 + 2 * b1, by omega, by omega, ?_, by omega⟩
    have heq : y - (b0 + 2 * b1) * d = y - b1 * (2 * d) - b0 * d := by omega
    rw [heq]; exact hh
  obtain ⟨hs8In, hs8S⟩ := spread_step (4 * d) hs4In (by omega) (fun j' x hx h => by obtain ⟨_, _, _, _, hlt⟩ := hs4B j' x hx h; omega)
  set s8 := s4 ||| (s4 <<< (4 * d))
  have hs8B : ∀ j' y, y < 238 → s8.testBit (512 * j' + y) = true →
      ∃ t < 8, t * d ≤ y ∧ h16.testBit (512 * j' + (y - t * d)) = true ∧ y + 8 * d < 238 := by
    intro j' y hy h
    obtain ⟨b2, hb2, hle2, hs4h⟩ := hs8S j' y hy h
    obtain ⟨t0, ht0, hle0, hh, _⟩ := hs4B j' (y - b2 * (4 * d)) (by omega) hs4h
    have hlt := (hh16S j' (y - b2 * (4 * d) - t0 * d) (by omega) hh).1
    have htd : (t0 + 4 * b2) * d = b2 * (4 * d) + t0 * d := by ring
    have hb2d : b2 * (4 * d) ≤ 4 * d := by nlinarith
    have ht0d : t0 * d ≤ 3 * d := by nlinarith
    refine ⟨t0 + 4 * b2, by omega, by omega, ?_, by omega⟩
    have heq : y - (t0 + 4 * b2) * d = y - b2 * (4 * d) - t0 * d := by omega
    rw [heq]; exact hh
  obtain ⟨hs16In, hs16S⟩ := spread_step (8 * d) hs8In (by omega) (fun j' x hx h => by obtain ⟨_, _, _, _, hlt⟩ := hs8B j' x hx h; omega)
  set s16 := s8 ||| (s8 <<< (8 * d))
  refine ⟨inLanes_or hRin (inLanes_and_mask m _), ?_, hv.2⟩
  intro x hx hbit
  change (R ||| ((a16 ||| (s16 &&& (M ^^^ B))) &&& M)).testBit (512 * j + x) = true at hbit
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Bool.or_eq_true, Bool.and_eq_true] at hbit
  rcases hbit with hR | ⟨ha | ⟨hs16h, hxb⟩, hMx⟩
  · exact hv.1 x hx hR
  · exfalso
    obtain ⟨hlt, hall⟩ := ha16S j x hx ha
    exact hb x d hd1 hlt (fun t => hv.2 (x + t.val * d) (by have := t.isLt; nlinarith) (hall t.val t.isLt))
  · obtain ⟨b3, hb3, hle3, hs8h⟩ := hs16S j x hx hs16h
    obtain ⟨t0, ht0, hle0, hh, _⟩ := hs8B j (x - b3 * (8 * d)) (by omega) hs8h
    set k := t0 + 8 * b3
    have hklt : k < 16 := by omega
    have hkd : k * d = b3 * (8 * d) + t0 * d := by dsimp [k]; ring
    have hkle : k * d ≤ x := by omega
    have hxe : x - k * d = x - b3 * (8 * d) - t0 * d := by omega
    rw [← hxe] at hh
    obtain ⟨hlt, u, hu, hhu⟩ := hh16S j (x - k * d) (by omega) hh
    have hBfalse : B.testBit (512 * j + x) = false := by
      rw [hMx] at hxb
      cases hBb : B.testBit (512 * j + x)
      · rfl
      · simp [hBb] at hxb
    have hku : k = u := by
      by_contra hne
      have hbt := hhu k hklt hne
      have heq : x - k * d + k * d = x := by omega
      rw [heq] at hbt
      rw [hBfalse] at hbt; cases hbt
    subst hku
    cases hcx : c x
    · exfalso
      apply hb (x - k * d) d hd1 hlt
      intro t
      by_cases htk : t.val = k
      · have heq : x - k * d + t.val * d = x := by rw [htk]; omega
        rw [heq]; exact hcx
      · exact hv.2 (x - k * d + t.val * d) (by have := t.isLt; nlinarith) (hhu t.val t.isLt htk)
    · rfl

private def prop16All (M R B : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ
    | 0, acc => acc
    | d + 1, acc => go d (prop16Step M acc B (d + 1))
  go 15 R

private lemma prop16All_sound {c : ℕ → Bool} {m R B j : ℕ}
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hRin : InLanes m R) (hBin : InLanes m B) (hv : ValidLane c R B j) :
    InLanes m (prop16All (repLane low238 m) R B) ∧
    ValidLane c (prop16All (repLane low238 m) R B) B j := by
  have hgo : ∀ d acc, d ≤ 15 → InLanes m acc → ValidLane c acc B j →
      InLanes m (prop16All.go (repLane low238 m) B d acc) ∧
      ValidLane c (prop16All.go (repLane low238 m) B d acc) B j := by
    intro d
    induction d with
    | zero => intro acc _ hin hv'; exact ⟨hin, hv'⟩
    | succ d ih =>
      intro acc hd hin hv'
      obtain ⟨hin1, hv1⟩ := prop16Step_sound hb (by omega) hd hin hBin hv'
      exact ih _ (by omega) hin1 hv1
  exact hgo 15 R (le_refl _) hRin hv

private def foldLane (X : ℕ) : ℕ :=
  let X := X ||| (X >>> 128)
  let X := X ||| (X >>> 64)
  let X := X ||| (X >>> 32)
  let X := X ||| (X >>> 16)
  let X := X ||| (X >>> 8)
  let X := X ||| (X >>> 4)
  let X := X ||| (X >>> 2)
  X ||| (X >>> 1)

private lemma fold_step {X k s : ℕ} (h : (X ||| (X >>> s)).testBit k = true) :
    ∃ b < 2, X.testBit (k + b * s) = true := by
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
  rcases h with h0 | h1
  · exact ⟨0, by omega, by simpa using h0⟩
  · exact ⟨1, by omega, by simpa [Nat.add_comm] using h1⟩

private lemma foldLane_sound {m X j : ℕ} (hXin : InLanes m X)
    (h : (foldLane X).testBit (512 * j) = true) :
    ∃ x < 238, X.testBit (512 * j + x) = true := by
  unfold foldLane at h
  obtain ⟨b0, hb0, h⟩ := fold_step h
  obtain ⟨b1, hb1, h⟩ := fold_step h
  obtain ⟨b2, hb2, h⟩ := fold_step h
  obtain ⟨b3, hb3, h⟩ := fold_step h
  obtain ⟨b4, hb4, h⟩ := fold_step h
  obtain ⟨b5, hb5, h⟩ := fold_step h
  obtain ⟨b6, hb6, h⟩ := fold_step h
  obtain ⟨b7, hb7, h⟩ := fold_step h
  set off := b0 * 1 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 + b6 * 64 + b7 * 128
  have hoff : off < 256 := by omega
  have heq : 512 * j + b0 * 1 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 + b6 * 64 + b7 * 128 =
      512 * j + off := by omega
  rw [heq] at h
  exact ⟨off, (hXin j off (by omega) h).2, h⟩

private def allDead (m R B : ℕ) : Bool :=
  let Z := repLane 1 m
  (foldLane (R &&& B) &&& Z) == Z

private lemma allDead_sound {c : ℕ → Bool} {m R B j : ℕ}
    (hRin : InLanes m R) (_hBin : InLanes m B) (hj : j < m)
    (hv : ValidLane c R B j) (hd : allDead m R B = true) : False := by
  simp only [allDead, beq_iff_eq] at hd
  have hZ : (repLane 1 m).testBit (512 * j + 0) = true := by
    rw [testBit_repLane 1 (fun r hr => by
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hr; omega) m j 0 (by omega)]
    simp [hj]
  have hbit : (foldLane (R &&& B) &&& repLane 1 m).testBit (512 * j + 0) = true := by
    rw [hd]; exact hZ
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.add_zero] at hbit
  have hRB : InLanes m (R &&& B) := fun j' r' hr' h =>
    hRin j' r' hr' ((Bool.and_eq_true_iff.mp (Nat.testBit_and _ _ _ ▸ h)).1)
  obtain ⟨x, hx, hxb⟩ := foldLane_sound hRB hbit.1
  rw [Nat.testBit_and, Bool.and_eq_true] at hxb
  have ht := hv.1 x hx hxb.1
  have hf := hv.2 x hx hxb.2
  rw [ht] at hf; cases hf

private def collectLeaves : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) × ℕ
  | 0, R, B, code, acc => ((R, B) :: acc, code)
  | fuel + 1, R, B, code, acc =>
    let v := code &&& 255
    let rest := code >>> 8
    if v < 238 then
      let (acc1, rest1) := collectLeaves fuel (R ||| (1 <<< v)) B rest acc
      collectLeaves fuel R (B ||| (1 <<< v)) rest1 acc1
    else
      ((R, B) :: acc, rest)

private lemma collectLeaves_subset : ∀ fuel R B code acc p,
    p ∈ acc → p ∈ (collectLeaves fuel R B code acc).1
  | 0, _, _, _, _, _, hp => List.mem_cons_of_mem _ hp
  | fuel + 1, R, B, code, acc, p, hp => by
    unfold collectLeaves
    dsimp only
    split_ifs
    · exact collectLeaves_subset fuel _ _ _ _ p (collectLeaves_subset fuel _ _ _ _ p hp)
    · exact List.mem_cons_of_mem _ hp

private lemma inLanes1_or_bit {X v : ℕ} (hX : InLanes 1 X) (hv : v < 238) :
    InLanes 1 (X ||| (1 <<< v)) := by
  refine inLanes_or hX ?_
  intro j r hr hb
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero] at hb
  omega

private lemma validLane0_or_bit_R {c : ℕ → Bool} {R B v : ℕ}
    (hv : ValidLane c R B 0) (hcv : c v = true) :
    ValidLane c (R ||| (1 <<< v)) B 0 := by
  refine ⟨?_, hv.2⟩
  intro x hx hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hR | h1
  · exact hv.1 x hx hR
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
    have hxv : x = v := by omega
    subst hxv; exact hcv

private lemma validLane0_or_bit_B {c : ℕ → Bool} {R B v : ℕ}
    (hv : ValidLane c R B 0) (hcv : c v = false) :
    ValidLane c R (B ||| (1 <<< v)) 0 := by
  refine ⟨hv.1, ?_⟩
  intro x hx hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hB | h1
  · exact hv.2 x hx hB
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
    have hxv : x = v := by omega
    subst hxv; exact hcv

private lemma collectLeaves_sound {c : ℕ → Bool} :
    ∀ fuel R B code acc,
      InLanes 1 R → InLanes 1 B →
      (∀ p ∈ acc, InLanes 1 p.1 ∧ InLanes 1 p.2) →
      (∀ p ∈ (collectLeaves fuel R B code acc).1, InLanes 1 p.1 ∧ InLanes 1 p.2) ∧
      (ValidLane c R B 0 → ∃ p ∈ (collectLeaves fuel R B code acc).1, ValidLane c p.1 p.2 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro R B code acc hR hB hacc
    refine ⟨fun p hp => ?_, fun hv => ⟨(R, B), by simp [collectLeaves], hv⟩⟩
    simp only [collectLeaves, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hR, hB⟩
    · exact hacc p hp
  | succ fuel ih =>
    intro R B code acc hR hB hacc
    unfold collectLeaves
    dsimp only
    split_ifs with hvlt
    · obtain ⟨hacc1, hval1⟩ := ih (R ||| (1 <<< (code &&& 255))) B (code >>> 8) acc
        (inLanes1_or_bit hR hvlt) hB hacc
      obtain ⟨hacc2, hval2⟩ := ih R (B ||| (1 <<< (code &&& 255)))
        (collectLeaves fuel (R ||| (1 <<< (code &&& 255))) B (code >>> 8) acc).2
        (collectLeaves fuel (R ||| (1 <<< (code &&& 255))) B (code >>> 8) acc).1
        hR (inLanes1_or_bit hB hvlt) hacc1
      refine ⟨hacc2, fun hv => ?_⟩
      cases hcv : c (code &&& 255)
      · exact hval2 (validLane0_or_bit_B hv hcv)
      · obtain ⟨p, hp, hvp⟩ := hval1 (validLane0_or_bit_R hv hcv)
        exact ⟨p, collectLeaves_subset fuel _ _ _ _ p hp, hvp⟩
    · refine ⟨fun p hp => ?_, fun hv => ⟨(R, B), by simp, hv⟩⟩
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hR, hB⟩
      · exact hacc p hp

private def concatPack (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 ||| (b.2.1 <<< (512 * a.1)), a.2.2 ||| (b.2.2 <<< (512 * a.1)))

private lemma concatPack_sound {c : ℕ → Bool} {a b : ℕ × ℕ × ℕ}
    (haR : InLanes a.1 a.2.1) (haB : InLanes a.1 a.2.2)
    (hbR : InLanes b.1 b.2.1) (hbB : InLanes b.1 b.2.2) :
    InLanes (concatPack a b).1 (concatPack a b).2.1 ∧
    InLanes (concatPack a b).1 (concatPack a b).2.2 ∧
    ((∃ j < a.1, ValidLane c a.2.1 a.2.2 j) ∨ (∃ j < b.1, ValidLane c b.2.1 b.2.2 j) →
      ∃ j < (concatPack a b).1, ValidLane c (concatPack a b).2.1 (concatPack a b).2.2 j) := by
  have inC : ∀ X Y, InLanes a.1 X → InLanes b.1 Y →
      InLanes (a.1 + b.1) (X ||| (Y <<< (512 * a.1))) := by
    intro X Y hX hY j r hr hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h1 | h2
    · obtain ⟨hj, hr'⟩ := hX j r hr h1
      exact ⟨by omega, hr'⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
      have heq : 512 * j + r - 512 * a.1 = 512 * (j - a.1) + r := by omega
      rw [heq] at h2
      obtain ⟨hj, hr'⟩ := hY (j - a.1) r hr h2.2
      exact ⟨by omega, hr'⟩
  refine ⟨inC _ _ haR hbR, inC _ _ haB hbB, ?_⟩
  rintro (⟨j, hj, hv⟩ | ⟨j, hj, hv⟩)
  · refine ⟨j, by simp [concatPack]; omega, ?_, ?_⟩
    · intro x hx hb
      simp only [concatPack, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hle, _⟩
      · exact hv.1 x hx h1
      · omega
    · intro x hx hb
      simp only [concatPack, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hle, _⟩
      · exact hv.2 x hx h1
      · omega
  · refine ⟨a.1 + j, by simp [concatPack]; omega, ?_, ?_⟩
    · intro x hx hb
      simp only [concatPack, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨_, h2⟩
      · have := (haR (a.1 + j) x (by omega) h1).1; omega
      · have heq : 512 * (a.1 + j) + x - 512 * a.1 = 512 * j + x := by omega
        rw [heq] at h2; exact hv.1 x hx h2
    · intro x hx hb
      simp only [concatPack, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨_, h2⟩
      · have := (haB (a.1 + j) x (by omega) h1).1; omega
      · have heq : 512 * (a.1 + j) + x - 512 * a.1 = 512 * j + x := by omega
        rw [heq] at h2; exact hv.2 x hx h2

private def mergeStep : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => []
  | [x] => [x]
  | a :: b :: rest => concatPack a b :: mergeStep rest

private lemma mergeStep_sound {c : ℕ → Bool} (xs : List (ℕ × ℕ × ℕ))
    (hin : ∀ p ∈ xs, InLanes p.1 p.2.1 ∧ InLanes p.1 p.2.2) :
    (∀ p ∈ mergeStep xs, InLanes p.1 p.2.1 ∧ InLanes p.1 p.2.2) ∧
    ((∃ p ∈ xs, ∃ j < p.1, ValidLane c p.2.1 p.2.2 j) →
      ∃ p ∈ mergeStep xs, ∃ j < p.1, ValidLane c p.2.1 p.2.2 j) := by
  match xs with
  | [] => simp [mergeStep]
  | [x] => exact ⟨hin, id⟩
  | a :: b :: rest =>
    have ha := hin a (by simp)
    have hb := hin b (by simp)
    have hrest : ∀ p ∈ rest, InLanes p.1 p.2.1 ∧ InLanes p.1 p.2.2 := fun p hp => hin p (by simp [hp])
    obtain ⟨h1, h2, h3⟩ := concatPack_sound (c := c) ha.1 ha.2 hb.1 hb.2
    obtain ⟨hr1, hr2⟩ := mergeStep_sound (c := c) rest hrest
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [mergeStep, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨h1, h2⟩
      · exact hr1 p hp
    · rintro ⟨p, hp, j, hj, hv⟩
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · obtain ⟨j', hj', hv'⟩ := h3 (Or.inl ⟨j, hj, hv⟩)
        exact ⟨concatPack p b, by simp [mergeStep], j', hj', hv'⟩
      · obtain ⟨j', hj', hv'⟩ := h3 (Or.inr ⟨j, hj, hv⟩)
        exact ⟨concatPack a p, by simp [mergeStep], j', hj', hv'⟩
      · obtain ⟨q, hq, j', hj', hv'⟩ := hr2 ⟨p, hp, j, hj, hv⟩
        exact ⟨q, by simp [mergeStep, hq], j', hj', hv'⟩

private def foldPack : List (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | x :: xs => concatPack x (foldPack xs)

private lemma foldPack_sound {c : ℕ → Bool} (xs : List (ℕ × ℕ × ℕ))
    (hin : ∀ p ∈ xs, InLanes p.1 p.2.1 ∧ InLanes p.1 p.2.2) :
    InLanes (foldPack xs).1 (foldPack xs).2.1 ∧
    InLanes (foldPack xs).1 (foldPack xs).2.2 ∧
    ((∃ p ∈ xs, ∃ j < p.1, ValidLane c p.2.1 p.2.2 j) →
      ∃ j < (foldPack xs).1, ValidLane c (foldPack xs).2.1 (foldPack xs).2.2 j) := by
  induction xs with
  | nil =>
    refine ⟨fun _ _ _ h => by simp [foldPack] at h, fun _ _ _ h => by simp [foldPack] at h, ?_⟩
    rintro ⟨_, h, _⟩; simp at h
  | cons x xs ih =>
    have hx := hin x (by simp)
    obtain ⟨h1, h2, h3⟩ := ih (fun p hp => hin p (by simp [hp]))
    obtain ⟨c1, c2, c3⟩ := concatPack_sound (c := c) hx.1 hx.2 h1 h2
    refine ⟨c1, c2, ?_⟩
    rintro ⟨p, hp, j, hj, hv⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact c3 (Or.inl ⟨j, hj, hv⟩)
    · exact c3 (Or.inr (h3 ⟨p, hp, j, hj, hv⟩))

private def mergeAll : ℕ → List (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ
  | _, [] => (0, 0, 0)
  | _, [x] => x
  | 0, xs => foldPack xs
  | fuel + 1, xs => mergeAll fuel (mergeStep xs)

private lemma mergeAll_sound {c : ℕ → Bool} :
    ∀ fuel (xs : List (ℕ × ℕ × ℕ)),
      (∀ p ∈ xs, InLanes p.1 p.2.1 ∧ InLanes p.1 p.2.2) →
      InLanes (mergeAll fuel xs).1 (mergeAll fuel xs).2.1 ∧
      InLanes (mergeAll fuel xs).1 (mergeAll fuel xs).2.2 ∧
      ((∃ p ∈ xs, ∃ j < p.1, ValidLane c p.2.1 p.2.2 j) →
        ∃ j < (mergeAll fuel xs).1, ValidLane c (mergeAll fuel xs).2.1 (mergeAll fuel xs).2.2 j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hin
    cases xs with
    | nil =>
      refine ⟨fun _ _ _ h => by simp [mergeAll] at h, fun _ _ _ h => by simp [mergeAll] at h, ?_⟩
      rintro ⟨_, h, _⟩; simp at h
    | cons x xs =>
      cases xs with
      | nil =>
        have hx := hin x (by simp)
        refine ⟨hx.1, hx.2, ?_⟩
        rintro ⟨p, hp, j, hj, hv⟩
        simp at hp; subst hp; exact ⟨j, hj, hv⟩
      | cons y ys => exact foldPack_sound (x :: y :: ys) hin
  | succ fuel ih =>
    intro xs hin
    cases xs with
    | nil =>
      refine ⟨fun _ _ _ h => by simp [mergeAll] at h, fun _ _ _ h => by simp [mergeAll] at h, ?_⟩
      rintro ⟨_, h, _⟩; simp at h
    | cons x xs =>
      cases xs with
      | nil =>
        have hx := hin x (by simp)
        refine ⟨hx.1, hx.2, ?_⟩
        rintro ⟨p, hp, j, hj, hv⟩
        simp at hp; subst hp; exact ⟨j, hj, hv⟩
      | cons y ys =>
        obtain ⟨hs1, hs2⟩ := mergeStep_sound (c := c) (x :: y :: ys) hin
        obtain ⟨m1, m2, m3⟩ := ih (mergeStep (x :: y :: ys)) hs1
        exact ⟨m1, m2, fun h => m3 (hs2 h)⟩

private def propUntilDead (M Z : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, R, B => (foldLane (R &&& B) &&& Z) == Z
  | n + 1, R, B =>
    if (foldLane (R &&& B) &&& Z) == Z then true
    else
      let B' := prop3All M R B
      let R' := prop16All M R B'
      propUntilDead M Z n R' B'

private lemma propUntilDead_sound {c : ℕ → Bool} {m j : ℕ}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hj : j < m) :
    ∀ n R B, InLanes m R → InLanes m B → ValidLane c R B j →
      propUntilDead (repLane low238 m) (repLane 1 m) n R B = true → False := by
  intro n
  induction n with
  | zero =>
    intro R B hR hB hv hd
    exact allDead_sound hR hB hj hv hd
  | succ n ih =>
    intro R B hR hB hv hd
    unfold propUntilDead at hd
    split_ifs at hd with h0
    · exact allDead_sound hR hB hj hv h0
    · obtain ⟨hB', hv1⟩ := prop3All_sound hr hR hB hv
      obtain ⟨hR', hv2⟩ := prop16All_sound hb hR hB' hv1
      exact ih _ _ hR' hB' hv2 hd

private def checkChunks (rounds : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | 0, _ => false
  | k + 1, xs =>
    let chunk := xs.take 4096
    let packed := mergeAll 13 (chunk.map fun p => (1, p.1, p.2))
    let m := packed.1
    propUntilDead (repLane low238 m) (repLane 1 m) rounds packed.2.1 packed.2.2 &&
      checkChunks rounds k (xs.drop 4096)

private lemma checkChunks_sound {c : ℕ → Bool}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (rounds : ℕ) :
    ∀ k (xs : List (ℕ × ℕ)),
      (∀ p ∈ xs, InLanes 1 p.1 ∧ InLanes 1 p.2) →
      (∃ p ∈ xs, ValidLane c p.1 p.2 0) →
      checkChunks rounds k xs = true → False := by
  intro k
  induction k with
  | zero =>
    intro xs _ ⟨p, hp, _⟩ hchk
    cases xs with
    | nil => simp at hp
    | cons _ _ => simp [checkChunks] at hchk
  | succ k ih =>
    intro xs hin ⟨p, hp, hvp⟩ hchk
    cases xs with
    | nil => simp at hp
    | cons x rest =>
      unfold checkChunks at hchk
      rw [Bool.and_eq_true] at hchk
      have hsplit : p ∈ (x :: rest).take 4096 ∨ p ∈ (x :: rest).drop 4096 := by
        rw [← List.mem_append, List.take_append_drop]
        exact hp
      rcases hsplit with h1 | h2
      · have hmapIn : ∀ q ∈ (((x :: rest).take 4096).map fun p => (1, p.1, p.2)),
            InLanes q.1 q.2.1 ∧ InLanes q.1 q.2.2 := by
          intro q hq
          rcases List.mem_map.mp hq with ⟨p', hp', rfl⟩
          exact hin p' (List.mem_of_mem_take hp')
        obtain ⟨hpR, hpB, hpVal⟩ := mergeAll_sound (c := c) 13 _ hmapIn
        obtain ⟨j, hj, hvj⟩ := hpVal ⟨(1, p.1, p.2), List.mem_map.mpr ⟨p, h1, rfl⟩, 0, by omega, hvp⟩
        exact propUntilDead_sound hr hb hj rounds _ _ hpR hpB hvj hchk.1
      · exact ih _ (fun q hq => hin q (List.mem_of_mem_drop hq)) ⟨p, h2, hvp⟩ hchk.2

private def checkCert (R0 B0 fuel rounds code : ℕ) : Bool :=
  checkChunks rounds (fuel / 4096 + 1) (collectLeaves fuel R0 B0 code []).1

private lemma checkCert_sound {c : ℕ → Bool} {R0 B0 fuel rounds code : ℕ}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hR0 : InLanes 1 R0) (hB0 : InLanes 1 B0) (hv0 : ValidLane c R0 B0 0)
    (hchk : checkCert R0 B0 fuel rounds code = true) : False := by
  unfold checkCert at hchk
  obtain ⟨hlIn, hlVal⟩ := collectLeaves_sound (c := c) fuel R0 B0 code [] hR0 hB0 (by simp)
  exact checkChunks_sound hr hb rounds _ _ hlIn (hlVal hv0) hchk

private lemma inLanes1_of_lt {X : ℕ} (h : X < 2 ^ 238) : InLanes 1 X := by
  intro j r hr hbit
  have hlt : 512 * j + r < 238 := by
    by_contra hge
    have h2 : 2 ^ 238 ≤ 2 ^ (512 * j + r) := Nat.pow_le_pow_right (by omega) (by omega)
    have h0 : X.testBit (512 * j + r) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h h2)
    rw [h0] at hbit; cases hbit
  omega

private lemma closeMask {c : ℕ → Bool} {R0 B0 fuel rounds code : ℕ}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hR : ∀ x < 238, R0.testBit x = true → c x = true)
    (hB : ∀ x < 238, B0.testBit x = true → c x = false)
    (hRlt : R0 < 2 ^ 238) (hBlt : B0 < 2 ^ 238)
    (hchk : checkCert R0 B0 fuel rounds code = true) : False := by
  have hv : ValidLane c R0 B0 0 := ⟨fun x hx h => hR x hx (by simpa using h), fun x hx h => hB x hx (by simpa using h)⟩
  exact checkCert_sound hr hb (inLanes1_of_lt hRlt) (inLanes1_of_lt hBlt) hv hchk
private def code0 : ℕ := 0xffffffffffaeff9c51ff91ff4e954fff59ff43ff46ffffffff3949ff41ff3eff3a95ffffff9aa1ff544fffff495cff1cff45ff83ffbcffffff974147ffccffc4ffffffffffff9795a7ffa6ffaeff41ffb15c9dffff4f57ff50ffbcffbfffccffadff46ff5451ff99ff31ff3dffffff5c4959ffffffffff9d4f51ff3a90ff9fff27ff59ff46ff4affbcffb8ffffff979856ffb2ffbfff31ff47ffafff3dffabffa88fff6cffffff54ff98ff4cffa8ffb85791ffa5ffffffff54ffa095578dffa368ff53ff48ffffffffffb1b49d4dffffffae51ff4bff56ff53ffff43abffb3ffadff4eff83ffbfffaaffb9ff9cffffa745ff24ff15ffffa7ff9d8fff99ffb7ffb2ff6cffafffb1ff92ff595cffa369ffffffff57ff8f4797ff91ff54ff4fff51ff50ff695dffffff499d75ffff56ff97ff91ffffffffff454cff545795ff47ff48ff56ffa9ff99ff59ffa8ffffffff9743ff57ff9195ff9aff69ff4bff37ff9dffa8ffff47ff9d9fffd9ff99ffaf8fffff405dffbcffb198ffa3ffff97ff9fff59ff56ff5dff5792ff8dffff9a6cff34ffffff9fff95ff8d54ff68ffb6ffbdffb3ffaeffb0ff3aff4cffccffbcffb4ff37ffb1ff5dff44ff45ffa3ff69ffa9a0ffffffffff545795ff4798ff92ffffff43579dff99ffff579aff4bff1fff69ffb1ffa7ff37ff3bffa3ff839c66ffffff914fffffff5c4fff4aff9cff54ff3dff4dffffff97a651ff45ffffff9c4aff54ff4f9190ffafff66ffa3ff5962ffff9dff9cff3cff8fffff4f42ff07ff47ffbcffb8ff4eff3fff19ff83ff8dff27ff91ffffffffffa43cff319d4fffa7ff46ff83ff98ff9175ff5dffffffa7ff9d94ff3cffa44dffffffffb0aea7ffff43ff57ff27ffb1ff4f95ffbcff59ffa8ffafff98ff47ff3fff5dffffffff4f4affa7ff2bff56ffa09dffb5ff3fff5d90ffffffff41ff4fb79591ffffffa2ff4395ff56ff5d8f84ffffffffffff4f9c954aff36ffb750ffa8ff40ff4eff92ffa4ffff958fff594cffa5ff1effadffacffffff4f90ff98ff3fff3effffff3f4fff43ff4750ff4cffabff22ffffffffff95433f46ff4fffffffff953fff27ff91ffa3ff47ff75ff5946ff10ffc3ff16ff1bff5dff31ffff944fff56ff3cff36ffb9ff5150ffb884ff9affffffa0ff8fff4f84ff3effacff98ff9dffff8dff9dffa0ff95ff3241ffc1ff4cff91ff1e5754ffffff40ff4251ff4dffa3ffffffa48fff43ff9dffafffa3ffffa2ff98ff91ffa3ff9dffadff20ff2eff43ff24ffaaffa6ffacffcdff8441ff3cffbbff27ffffff98a2ffb8ff4e4dffffff3f435946ff9cffffffffff902fff359d3eff46ff91ff41ff3fffafffffff9835ff9dffa2ff8aff41ff908fff31ffa3ffffff8a9dff95ffff9d8fffb8ff3fffffa391ffff9d90504fffffffffffb8a594ffa48fff42ff91ffa3ffffffffffb8a2ffa594ffa495ffb1ffa350ff43ffbaff24ffffffff599591ff8aff429cffaaffa6ffc7ffadff32ff4effacff8dff22b2ffff40ff42ff4d305cffffffa490ff983dffffffffffff90ff8ab1444fa8ff3affa6ff9eff56ff4cff54ffffffff585490a0ffffff4150ff3cff54ff21ff3aff49ffa6ffceffb0ffb2ff44ff4cff97a4ffffff3c95ff56ff4cff44ff3effffffa054ff3cff97ff44ff2eff42ffb1ffbdff56ffb241ffff97ff58ff4451ffbba7ffffff90ff8f4fffb2ffa0ffbfffb8acff5dffffffffffffff97ff9144a84fb7ff4922ff43ffffff95b5a0ffc0ffd4ffd8ff3effffff43a450ff19ff17ff2dffa6ffb2ff26ff16ffacff56ffffff8a4fffb3ff95ffa4ff21ff914ca2ffffff9d4bff49ffa2ff5dff43ff42ff3fff41ffff90ff9d97ffffffaaffa6ffc1ff25bbff9dff9095ff47ff27ffff9dff3f1fffff42ff54ff90ff43ff2dff5dff21ffa6ff63ff99ff47ff4191ffffafff9dff51ff41ff3fff3aff2dff21ff14ffb0ff5dffaaff49ff54ff19ffabffa78affa098ffffff4b9dff98ff97ffbfffc9ff30ffacff1eff63ffc0ff51ff5dffff9dff9891ffb2ff26ffb8ff9eff4cffffffff5690ff91ff9aff50ff49ff519d8affa5ffffa7ff99ff91ff978d4dff2cffffffffff514930ff588fff57ffff5142ff27ff4bffacff4cff41ffc6ff9dffff4f8aff4dffadffffffffff46a2ffb84f8fff42ffb0ffa7ffa6ff25ff83ff41ff9dff8dff97ffff4f2eff21ffa3a4ffffffffff9d519795ff46ff44ffb1ffff9d4fff8dffb4ffb0ff4dff3cff2cffc6ff56ffffffff41ff4b959dff4fff56ffadff27ff4dff31ff91ffb9ffabff5758ffffffff91ff9d4f44ac905cffffffffac3a9dffffffffa4b7ff54ff42ff51ffb39dffabffa7b1ffff3db5ffb6ff49ff3fff1cffbfffaaffffffffff9e4363ff5956ff57ff51ff3effb2ffffff51ff549dff98ff3fffb8ffa4ff9effa5ff4bff574f8fff5dffffffffff4a54b1ffb443ff5cff3effffffffffbed0a4b590ffffc4a2ffcdffffffb1ffa43fffb8ff4bff9dffffff42bba2ffb4ff5dff3effceb2ffb0ffa595ffa3ffffffff4150ff5c9dff43ffb2ff2fffa6ff4dffffff984fff49ff9dff21ff99ff2dff4dffff42b2ff47ff43ffacff4157ffffff50a3ffaf5dff59ffffffaaffab9854918468ffffffff9551ff4eff9c5cff56ff75ffff6847ff2bffa2ff53ffffffff40515cff9c97ffffff465cb7ffffff5cb792ff9affffff90ffffffffff36ff5c58ff469dffa490ff8a95ff9eff98a7ffff68b7ffd1ffcfff2bff3dffbfffb2ff83ff4fffffffff9d405c97ffff4fa3ffff5892ffafff9a49ff5dff59ffffffffffa498ff598aff92ffb05cffffff4cff3fb2ff9868ff9742ffffff959dffa2ffffffff9d51ff4b95ffb1ff56ff3fffffffff4bff9da2ff97ffa6ffabffaeffb1ff8aff90ffff903fffbdffa5ffa49568ff4effafffffffff42ff4c4641ff9563ffffffffff33314bbb595cff9aff5d8f69ffffffffff41ff3fff4aff9d84ff9ca090ff8fff3cffffffff41a4b697ffa5ff99ff9eff3dffffffffff4b845741ff3dff3f4fffa3ffffffffffff4f574bff5dff9190ffff9dffa0ff4d50ffa5ff27ffafffa3ff43ff30ff3d8444ffff8fff91ff95ffa04cff40ffffffffffffac9dff91ff2e44ff41ff8fffb8ff97104fff50ffffff3fa44cff28ffff3e30ff43ffffff9dff4b4fff97405cffffffffff5c959dff8fff4fffffff364157ff28ff18ff3aff3dffff5c5190ff26ffa3ffa5ff20ffb6ff4cff3c58ffffffff99ff97905c59625bffff4fffffffffffa3514fff595c6cff9cff38ff98ff3bff34ff3dffb9ff47ffafff57ff54ff5dffffffff50aeffb557ffa9ffa3ff6cffffffb1ff9539ffffa7ff95ff57ffa0ffb1ffb0aeffffffff50c2ffaea79cffffffff57aea0ff4f54ffff54989dff5dffff39ffaeff54ff95ffb0ffffff514f57ff53ffffff4f509cff5dff989b63ffffff514fff59ff639fffff9dff9cff9fffffff4098ffffffa239ffabff30ff5bff5dff53ff4fff47ff4cffbaffff409850ffd8ffacffb8ffffff98abff9dffbaffacffadff9fff5d5484ff83ffffffff2c509cff98ffff9cff9fff9dffacffa3ffa2ff9894ffa6ffffffffab982cff5dff4f4e5cffff63ff59ff50ffffff5949ff50ffadff99ff48ffb0ffbdffa1ff37ff53ffdcff3fffacff4dff40ff42ff9d98ffc2ffa2ff9a66ffffffff9f9563ff43ff3fffffff9d404fffbaff99ffadff49ff4dff4cff3affff9cff4f57ffa1ffbfff97ff54ff41ffacffa3ffffffffffff4f5995ff83ff9bffcca2ffadff97ff3f50ff405cffffff3d9c48ff586cffffffffff5cb095ffafff83ffbfff1cff44ff4dff48ff5dff4cffacffff4f9fffa6ff59ffffff4fffb09d6cff9bff9eff97ff589c6291ffffffffff3d6c4fff5d40ffb8ff57ffffffffffffa3ff9d6cffb0404fff57aeffa1ff58ff66ffb8ffc7ffff54ff48ff6cabffc4ffffb1a0ffa5ffffffff46ab913fffffff9daeffa09795ff98ffffff5966ffffffffffff634f40b0846cffffffff4f5154ff56ffc2ff97ff95ffa3ffaeffb09dffffa3ff54abffad9fffff57ff58ff66ffabff4cffffffff9d9cffac666c9a92ffffffffffff4f63ff5bff54ff5d9effb884ffff41ff4fffac5cff3e40ffff4fa2ff3affc4ff57ff20ff44ff66ff49ffffff42ff6284ff91ff9dff92ff66ff5d48ffffffa29dff48ffabff91ff5cff66ffd8ffc1ff3eff49ffafffbaffbcff3d50ffff4f9aff97ff58ffffffff43ff4f635cffff63ff95ff54ff4fff6cffd4ffbeff91ffbfff41ff5dffb8ffffffff9d4fae5cff92ffffffffa94f5c9fffff549aff97ffc840ff3aff57ffffffff4cff5bff4f63ff97ff5795ffff5bff4f5dff37ff83ff45ff47ff41ff56ff4bff3d50ff44ffffffffb6ffae95ff595cff9aff5d58ff4994ffffff5859ff5bff94ff9aff9fff4cff5cff45ffffa6ff9dffffffffffab43ff4f54ff5d84ff5ca9ffc7ff51ffffff549d9fff9a63ff49ffffffff5495abff47ffb1ffbdff9fff9a66988fffffffffa79597ff63ffffffffff57ff8f5b63ff9795ff4194ff38ffbcffa6ffb9ff91ff56ff5dff628d52ffffffff504f54ff4bffffffff4aff4354b5ffff9c91ff8fffa6ff3aff4bffff3a5bffcdffb0ffa8ff4effa957ffffffffff3b432e57ffa4ffffff9141ff5d50ff4bff1eff2bff3affffff9cff415758ff5975ffffff57ff4fff519dff5dff33ff3fff8facffffff4bff54ff514fffb8ff45ff3fff97ffacffffffffffac4f519dff83ffabffaaff58ffb5ff25ff97ff18ff5dff45ffffff972eff41ffffffffff839bff99a9ff9dac4fffff4451ffffffffa938ac45ff18ffffffacff9ca9ff97b8ffffff91ff453858ff1c57ffff2eff40ff43ff3fff455090ff5bff595cff9effffffffffffffff5cab9c5795b8ffacff8fff9e38ffffffffffb5b1a49dffabff43ff9bff9fffffff3fabff9f91ff4dff5bff99ff4cff75ffadffa350ffaaffff50a8ffa0ffffffffb7ff9bff9da057ff4fffffa891ffb0ffadff30ffff4f8fff92ff99ff9fffff4fffa9ff99ff9dacffc9ffffffff9bff8f4fff95a9ff9dffb5ff5dff35ffe8ffa4ff30ff4dff9fff1cff51ff33ff3dffffffff3fff9fa0b5ff51ffabff91ff3d3bff4affdaff4e54ffffff4f9dff1cffb85cffffff51ffb5a0ff3dff43ff3fff41ff5b5090ffffffff90ff9e388f5984ffffffffff9c50ffa09557ffffffff52549fff914dffabff43ffb6ffa8ffffffffff509e5295ff34ffb5ff99ff91ffacffaaffb8ffa8ff59ffa084ffffffff429fffa9ff57ff9b84ff9cffa3ff51ffffffffffffff4b40a42e84ffa2ff91ff94ff9c95ffccff45ffacffb6ff53ffffff404bff9cff9148ff4dffffff338fffa3ff97ff91464fff43ffffff50ff4033ff48ff29ffffff9cffa448ff404fffff4297ff62ff5259ffffff404fff9dff9cff50ff27ff24ff1bff4dff44ff52ff42ff30ffa3ff43ff59ffadff51ff97ffaaff48ffff4fffa492545cff586cff56ff47ff9aff98ffffffa3ff9cb8ff58ffa0ffffff9847ff57ffa4ff95ff3dffff9f97ffc9ff4cff5cff49ff3f41ff75ffbdff4bffffffbbffa0ff9d9fff47ff97ff9833ffffff989fff58ff43ff47ff34ffa448ffffffffff3fb19f95ff56ff48ffffffa49897ffbdffacff9959ffffffff753bff479f45ff5dffffffffbb9fff9cffa984ff98ffc1ffb3ffa3ff3dffffffffff509c5795ff9fff75ffb6ffc4ffadff99ff4cff3dff30ff48ff58ffa3ffb7ff97ff47ffffffff3857ff47589854ffa8ffffffff3d503fff45ff47ff49ff43ffbd5991ffffffffa65cff84ffa4ffbeffb2abff9fffffff9840ff2bff18ff3bff38ffaeff36ff9aff22ff46ff3affff9858ff52ffb7ff49ff3effffffffa9a49584ff5659ff31ff9dffffffffffffff9d33955084a4ff9aff59ff9fff22ff97ffffff973098ffffffff31aaff9541ff9758ff9bffffff5898ffac48548fff83ffffff3450ff48ffffffa9ff9fff3fff5754ff4cff5998ff83ff5dff568aff376655ffffffffffff8a5bb1ff9cffaaffa3ff979882ff8dffffffffb6ff8a5b5cff5aff34ff8dff4dff49ffffffff975c5ba3ff44ff96ff4aff93ffffffff8fff8dff935bb1ff99ff33ff9bffe1ffa9ff45ff1eff97ff4dff49ffa398ffffffff985dff758dff8aa094ff4eff40ffffffff34ff8fff5541ff47ff3fff4cffb5ffa9ff3194ffa0ff3bff9dff33ff4dff3dffffff5c55ff5b8aff39ff49ffaa60ffffff5d4eff48ffacff40ffb2ff4484ffffffff60ab84ff83ff82ff4dffffffff96ffab8491ff8aff98ff94ffafff833fff4aff58ffffffff9160ffa3ff49ff3084ff8aff82ff5847ff97ffffffffff9894ffa0ff4ea3ff1fff3fffb5ffbb84ff82ff62ff8fff8aff9cffffffff9c91ff973fffa3ff83ff8aff275cff4a33ffffffff97ff913f5cff5848ffffffff9c915cffff5094ff3bff42ff24ff4bff99ff17ff4effa0ff4cff58ff60ffb153ffff5c87ffffffff524155ffa3ff87ff58ffffff40ff4849ff3f82ff4aff46ffaaffa0ff39ff4dff53ff62ff9751ffffff5484ffffffffffff984d549dffaeff1bffa4ff96ff8f55ff52ff87ff3cff53ff80ff50ff2aff29ff3e94ffffff94ff518797ffffffff509c91ff94ff98ff9dffff94a2ff41ff83ffb1ffb8ff97ffffff509487ff4cffffffffff3fff418f38ff9c54ff5aff48ff98ff29ffaaffa3ff96ffffff985484ff3eff9755ffff994bff3cffffffffff9c988aff84ff489dffb5ff87ffa3ff96ffff98ff9697515cffffffffffff485a97ff9698ffa6ffb2ff50ffb1ff8f87ffff9882ff29ff75ffffff489c91ff4effff9480ff4d58ffffff8fff8a9469ff4affa0ffffffffffa0549184ff50ff52ff58ff97ff87ffa2624f9fffffffffffff9b5453ff5b5c9cffa2ff5dff37ff9eff3bffffffffffff41504f5c54ff5d94ff40ffffffff4bff51ff4858ffffff513cffffffff5ba750ff9854ff58ff3eff4c94ff62ff44ffab5c8fff69ffb4ff4affa0ffffff4fff5dff40a9ff9dff5bffffff5d4e98ffc6ffaeffd0ff62ffffff9fff4f25ff9dffff45ff54ffffff9dffa29f60ff34ff3aff3dffffffff4e964f5a53ffffffff448fff42ff54ff40ff484fff3bffb5ffcfff555dffff9dff60ff98ffffffff4042ff49ffce4fff8fff604eff5affff8f2dff17ffa8ffab5b91ffffffffa5a7ff98ffb65bff9cffffff415ba0ff3bffffff418f5dffa1ffffb0a3ff4cff5aff38ff91ff55ffffff5aff4b559fffff9153ff9bff99ffffffff425a55ff52ff49ffa3ffa2ff9cffa5ff4bff69ffffffffff54ff4b8f5c98ff445bffceffa0ffffffb58f5dff534fff2dffffffff49ff5b5144ff54ffa0ff38ff4cff9fff52ff53ff4fff42ff55ffffffb5a8ff605dff9bff3cff344affffffff549138ff49459484ffffff4951ff5bff4fff5affb2ff40ff4eff69ff34ff48ff43ff37ff45ff5dffa4ffab80ffffffa1ffab98ffffffff98ffa4545bffabff9fffa9ff2cffc2ff40ffa1ff69ff51ffa29dff9bffb2ffd0ffb5ffffffa29b91ffaeffa8ffffffffffff4b5bffa217ff43ff9bff4c505cffffffff5c5bff5d54a7ff38ff55ffffff54ff55ff5150ffb0ff98ff459fff6994ff4eff2dff3bffffffff4b469460ff9eff808affffffffffffb15ba754ff8fffffff43ff5ba7ffb1ff99ffa1ffa5ff30ff11ff525cff2affd4ff38ffa8ff3eff5dffff5ba2ff5394ffffffffffff9e43abffa4ff94ffa71dffffa7ffa451ffd9ff389798ff80ffff5d45ff62ff968dffffffff5db2ffa24fff97ffabffff4398ff8aff62ffcfff45ff3dff51ffb1ffa7ff9687ff9395ffffff48ff49ff58ff5dff44ff34ff25ff54ffb5ff3eff5a3bffffffaa4dffa3ff49ff51ff3e5bffffff4251ff5495ffbfffffffffb5ff93ff5b5dffc1ffb6ffa7ffa3ffb8ffa2a483ffb2ff9fffa9ff9dff9cff80ffffffffff4fffa9ac4396ff3bffb2ff5087ffffffff4ba4ff98ffa65bff9dffffffffa44bb2ff44ffa6ffacff984fffff4f4affffff98954cff27ffabffa5ffb5ff25ffffff3cff44ff3fff42ff98ff30ffac5cff4aff3954ffffffff43ff4fa44448ff38ffffff43ff5bff4fff1fff26ff33ff25ffa1ffc3ffd0ffb0ffffffa7ffb19dff9bff40ffcaffb9ffa5ffb0ffabffa2ff3f98ffadffb3ffcd5c8aff47ffff9f4dffc6ff3aff45ff9effa8ffa0ffa9ff3bffffffffff484798ff51ff5cff26ffbf8fffffffffa2a4ff988f95ff33ff83ff9effffffff515cff549897ff2bff1cffc1ff2dffb5ffabffff955bffb4ffa1ffa0ff4d5dff34ff50ffffffff9f513e58ffff95ff978dffa382ffff75ff84ffa2ff5cffffffff9eff9cffa2ff98af4f8fffffff8fff4fffa9a696ffa0ff8dff95ffabffffff9dff9854ff3eff9cffa2ff2dff93ffffff5a49ff50ff42ff5dff96ff98ffff988dff34ffabff97ff824dffffffffff9c49ff4122ff96ff93ff9d54ff17ff2dffa65c5bff4cff9f9168ffffffff9fffaf3b49ffffff95ff3eff524951ff83ff99ff93ffff9fff5453ff38ff1cff3fffffffffff523cb8a5ff1effff3854ff32ff33ff0cffff9842ff87ff9fff2aff8affff523fffff9884ff4bff49ffa6ff29ff4c4fffffffffff419f52ff2affafff34ff4dff589dff45ffff5896ffc1ff8affbbff3eff0cff17ffa6ff99ffa4ffffffff34ff4dff989fa3ff5254ff1cffb5ffffffffffffacff354d9d3854ff80ff58ff4bff45ff11ff3fffafffa9ff53ff1bff3aff2aff3e4fffff4f9555ffffff51ff4b43ff37ff95ffff4d4fffc0ffbcff99ff52ff47ffa6ffffff41344aff2dffffffff2d4bff4dff4350ff44ffa6ff95ffb2ff34ff49ffafff6980ffffff4a9dff9684ffffffffff53429575ff52ffffffafff939cff41ff95ffb2ff52ff83ff3f43ffff58ff98bcff18545bffffffffffffff3eb0ffa4ff5433ff27ff34ff98ff36ff10ffa8ffaeffbb9fffff47bfffc1ff44ffb5ffa6ffb355ff3dffafffa7ffff9d5bffa1ffa9ffa5a3ffffffffffffb1ff3647a34d55ffb5ffffffffb59fffaf53ff5aff50ff4bff55ff5149ffb3ff5bffbcffb4ffa6ffbf80ffffff9fff7549ffffffffbbffb5499fff5b9dff8affd0ffcdff99ffb4ffa695ffffa38760ffffffffff98a454a3ffbbff2dffb2ffff9358ff13ff80ffa9ffffa387ff3effb8ff95ff605dffff5bff5aff4fff24ff55ff54ffaaff48ff69ff60ffffffffff9d5453ff555affffff40ff42435dff37ff47ff50ffffffff9d533960ffff5dff53a4ffffacffa3ffa5ffaeff54ffffffffffffff5b343160ff5a80a4ff4cff51ff548dff9c4d98ffffffff5458ff80ff2dff40ff96ffa09dff50ffffff4c42ff58ff30ff40ff54ffffffac58abffffffffff4fb8aeffacff54949dffff94a6ff44ff965aff37ffffffa9ff553b5dff3952ffffff9dffada4ff98ff94ffa5ffffffb6ff605dffffffa5b2ffb4ffffffffb65b4dff55ffacff4cff53ffa5ff9dff43ff51a480ff68ffffffb4a4ffa7ffaeffac98c7ff33ff9cffffffffffaca45bff4380ff9cff39ffa3ff96ff51d1ffffffff55a3ffaa60ff52ff54ff9cff689f9397ff6286ffff51ff4bff4fff3effacff8dff8fff93ffffff4f4b98ffaeffabffaaffb1ff2aff2dff30ff47ffadff97ff91ffa0ffffffffff93439cff9594ff4fff22ff40ff83ff41ffffff8fff9895ffb1ff96ff4fff9c52ffa054ff4effffffff5b8f54ff45ff3bff53ff4fff50ff4dff93ff91ff55ff9dffffffffffb054b1ffb8ffa5ffff988aff2dff9bffa1ff9effa7ff95ffae9dffb2ff96ff8fffff8fff988dffffff548fffa387ffff5593ff91ffbf94ffffffffffff4f4d9d94ffabff9686ff91ffaeff8fff87a8ffffffffb1ffa3984da45aff39ffffffffff54ff8f43abff4f52ff75ff4dffffffffa3ff93ff5496ffae83ff8aff8dffa8ff98ffff47ff43ff4da4ff2dff87945dffa2ffffffff27ffa74b93ffafff4fff3fff97ff98ffffffffb15593ffa5ff49ff9fff30ff3cff3eff29ffadff3fffb5ffa9ffa7ff5bff40ff975affa6ffa0ff39ff95ffb2ffabffffabff935dffa8ffbcff69ffffffffffff9bff9f9d4fff935aff40ff454dff5dff4eff958affffabff5d87ff9180ffffff3e95ff8dff96ff4eff2aff8fffffffffff3e4fff419d8aff96ff93ffa6ffadff8dff97ff4d5aff4affa2ffffffff54a4ff8693ffffffab438fffb1ffa1ff9bffa9ff95ff34ff37ff98ffffffb8ffa28f8affffaf91ffffff9697ff8a4dffffab8dff805dff3fffffffa2ff4bff5495ff9cff5dff46ff58ff80ff4affffff54a483ffffffa793ff4fff96ffa0ff33ff9cffffff985a97ffbfffff9d91ff99ffbcffa6ffa2ffff5d8dff46ff4aff514dffa95bff87689a6affffffff54ac82ffffffffacff4eff4758abffa4ff54ff4cff5187ff43ffc0ffa6ff9cffc1ffa2ffffff87a4ff498affa0ff96ff91ffffffffffff504b58ffa01eff34ff9790ff4effaaffb8ffa2ff4aff40ffa4ff4cff9fff8aff4fff91ff54ffffffffff38583cff8a4fffaaffa8ffa4ffb2ffa3ff56ffa6ff915a9dffffffffff9b8aa9ffa6a4ffb9ffbbffa0ff47ff97ffabffbcffafff9cff96ff87ff91ff5a48ffffffff56425bff47ffa9ff54ffabffb2ff34ff44ffaeffffffffa4ff3effc2ff549dff51b1ff2dff22ff11ffd2ffbfff2bffffa4ff9dffc7ff3fff2dff47ff43ffabff4dffb0ffb282ffbcff19ffa0ffffffffff4f4c9da8ff3aff80ffa091ffadffffffff9a954cffff49ff9aff9b98ffc2ffc6ff54ffffa2a0ffb9ff47ffadff9cffffff9e4c91ffd3ff80ff38598affa7ffffffffffff95a4bb9dffa9ffa7ff51ff39ffcdff9affbfffabff42ffa0ff48ffffffffff54a095a73fff49ff9bff3482ffffff4b3c80ff9cffa6ff4e90ff97ffffffffffffa88aff98ff4b4cff9c9aff42ff44ffc795ffffffa2ff3cff42ff9cffa64c9dffbdffadffb9ffc0ffaeff19ff4dff99ff1dffc2ffaaffbcffacff48ff9086ffa1ffffffa4ff988a5aff96ffffffa697ff99ffffffffb1c1ffab9bff4eff9cff969dffccffc2ff95ff36ffffff98ffa8c4ff9cffb6ffc0ff1aff5affffffffff4f975aacff9c90ffbcffffff5aff9cac96ff45ffa086ffffffadae91ffafff4a58ffffff9bff9798ffa7ffa9ffbdff54ffffffff32ff3a9c4cacff38ff5affffffffffff984cffb8c4a7ffa8ff9cff9795ffccff5aff4dff45ffafffa958ffb6ff42ff968757ff83ffffffffff9c57ff4bff9a58ff4c9dffffacc0ffccffbcff2aff45ffa2ff48ff42ffff5b46ffffff589c50ffa3ffffff5aac96ff33ff40ffb2ffff9dff50ff56ff90ffb1ff40ffa6ff96ff42ff4883ff9fff91ffffffffffffffbb5795bfffafa4ffa09aff40ffaaff56ff91ff90ff42ff488a93ffffff47ff4f91ffffffffffa948ff95a4ffb990ffa2ff54ffffffffffffa7959d50ff42ff1e90ffffff549d98ff37ff33ffb3ff26ff1cff4dffafff3fffb8ffa6ffa25bff45ffa5ffa1ff40ffb2ffa3ff9eff4a82ff83ff9cff49ff86ff87ff96ff34ff5a84ffffffae50ffa0ffffffffb3ff5239ff514fff47ffb1ff9f83ffb4ffc1ffa1ffa5ffffff57ff43b88affa3ffa9ffff50ff57ffa1ff95ffc1ff31ff33ffa4ff41ff9bff51ff3fffa9ff9198ffbfffffff43ff4457a7ffcdff3dffffffffffffac8a4fffc7ffb7ffa1ffa7ff41349dffffff9bff9dff39ff4782ffffff9d8a46ffa4ff9eff53ff4dffa157ffc9ff51ffffffff4f9b54ff9cff95ffa4ffffffffffa99b56ff9cff9affabffbbff5b57a7ffc2ff40ffa0ff41ff9fffff4dff4fffffff5643ff4f34ff37ff31ff42ff40ffa0ff51ff419dff2cff5350ff44ffadff5affffffa09486ff3dff96ff8390ffa6ffa2ffffffff87a4ffab9affffffffffa24c9c34ff4fffa4ff3bff3fff9effa1ffa8ff2aff27ff5bff22ff4effaeffffffffa2ff4fff4e564c8affd3ff35ff54ff96ff90ffffffffffffffb2b55043a7ffb3ffafffb9ffb1ff47ff5187ffaeff44ff4aff54ff98ffffb34fff45ff4dffd3ffbdffc7ffffff43a79bff11ff27ff5bffc2ff53ffa1ff9094ffffffff9cff90949bacffffffffaf98ff954ca0ffa657ffaaffa9ff2effffffffc19ca2ff98ff94ffa5ff42ffffffff4f9550ff96ff98ff54ffffffffa294ffb2ff4cff42b5ffb3ffbbffb1ff22ffffa796ffd3ff4eff3bff45ff9eff98ff47ffbdffb9ffc7ffafff5457ffad87ffb752ff40ff9180ffffffffffff4d4c302fff51ff39ff4f9dffffffff4fffa09c91ffa7ff86ffffffaeffa038ff80ffa2ffab95ffff9c92ffbeff53ff46ff34ffffffff91ff9539ff989cffabff86ff3cff2effbdff3bffcfffff4345ffc7ffc2ffb4ff51ff92ff384cff8257ff96ffffffff4cc2ffae9cffa2ffffffffff9c57abffa9ff9f95ffa3ff47ffad82ffffffffff46a84a57ff5bffa2a0ffffff52a7ff9dff96ff91ffa3ffafff36ff4dffffff2d95ffbcffafffa7ff9d57ffffffff9dffb1a1b353ffffff9d529fffffffff3e4f82ff57ffffff9e95ffa3ff9d3aff03ffffbca2ff44ff98ff45ffffffffff3f354fff471e52ff9fff53aeff51ffff53ff3fff37ff45ff51ff4dff47ffa1ffcdff4330ffffffffff3aff4a43ff52a7ff4f95ff91ff473994ffa4ffffffa7a0ff96ff9cff98ffffa7ffb2ffa0ffffffff9ca152ff4a9dffb5ffc7ffffaea3ff47ffa894ffffffffffffafb1a153ffa79483ffba86ffffffffffae9dffa4ffa0ff53ff3095ff91ff9f829050ff33ffaaffffffff46ff445795ff4fff41ff53ff33ff32ff3dff83ff80ff96ffffffffff572d91ff924cff4fff35ffa9ff3dff83ff9fffb0ff4dff27ffffff432c50ffbfffa7ff41ff969cff45ff4affffffffffa05b5082ff86ffa6ff43ffafffb8ff52ffa3ff80ffa7ff92ff3b304effffffffffa34dff4fa1ff83ffacffadff95ff5bff53ff98ffc5ffbaffaaff4391ffff30ffffff47ff824fff5bff4dff43ff9eff4aff9694ff46ffc1ff53ffc7ff32ffaaff4effffff98b1909dffffff4e82a4ffc9ffffffff9c4cff4a91ff9dff44ff43ffaeff82ff46ffff914fff3cff98ffffff94ff9dff39ffa14fff4aff25ffb8ff98ff80ff4735ffa9ffbdffffffff4ca14f4dff5357ffff92ff9426ff51ffffffffa04e95ff4fffffff403eff57ff43ff2eff39ff9dffb5ff51ff47ffb9ffc794ffadffffa3ff9cff4fffa9ff9fff9091ffffff4194ff464aff96ff1eff805054ffffffffffff9fb23fff9dff3cffacff25ff31ff29ff53ff33ffbeffc7ff3dff4affffffa1ffa34fffa79634ffffff3f4f52ffb9ffabffffff41984cff44ffaaff92ffa4545affffffff52a7ffa250ff44ff4affffff2d50a9ff19ffc7ffb8ff47ffbdffffffffa739ff965254ff33ff41ff45ff40ff92ffa8ff2aff4dffb1ff27ff3dffffa3ff96ffa7ff9fff335aff30878463ff55ffffff4b9dff93ffffffffff2f51ff54ff96ffffa7a0ff3fff93ff33ff3aff37ff3effbfffbcffa6ffa8ff98ffb294ffa4ff2dff68ff40ff4e84ffffffffff529d44ffa0ff93ff9684ffffffffff989cff96348454ff9affaeffa8ff58ff94ff9791ffffffffff4fff4d4b94c7ffffff51a743ffb7ff22ffadffa4ffa6ff40ffffffffffffff9950a78094ff9cff4fff40ff954b98ff25ff83ffff4b68ffbbffaaffbfffafffbcff46ff3fffffff9dff51ff50ff433aff52ff25ffa4ff3fff4293ff33ffffffffff51a795ff93ff96ff689d84ffab86ffff9dff548a5bff9fff4cff49ff87ff48ffffff58ff4dff97ff93ff9a98ffffffffffff54984f9dff934d8affbfffaaff91ff83ffffffff97aeff8a4fffa3ff45ff44ff4bffa7ff3dff5bffa6ff9bffb2ff17ffa4ff42ff91ffbfff3fff9394ff2dff1fff87ffffff9dff97ffffff45ff4b4fff95ff30ff939486ff91ffbfffadffabff4cff9fff3fffffffff4f97ff94ff505887ff42ff55ffb452ffffffff994f38ff27ff2dffa6ffb1ffa5ff4cff44ffafffffffffff4053ff559fff51a4ff96ffb7ffa1ff5b93ffabffff9dffffff294fffff9f3fffd9ffc9ffa9ff3aff5596ffadffc2ff4491ffbfff87ffffffffff4fff3f41ffa1ff35ffb9ffacffc7ffbfffafffa754ff86ff3bffa8ff44ff93ffa638ffc2ff2cff87ff51ff5bff98ff49ff53ff3e94845a6affffffff50ff9780ff4194ffffffb84cffa2ff4bffa5ff54ff32ff40ff92ff58ffffffffffa649ff92b9a5ffb7ff31ffa3ff36ff9effbbffa2ff46ffaaff21ffffffffff5aa6ff54ff58a54cabff56ff37ff51ff50ffa8ff9bff3d9787ffff80ffabffa690ff8affc1ff91ffffff5b8aff97ff83ff9fff54ff49ff50ff91ff94ff4bffa7ffffffffb2ff47a5ffae6aff4aff4bff5bffa1ffb1ffffffffff4c559847ff37ff518affb4ff54ff9bffa6ff9080ffffffffffaeffa5ffb1ff4a80ff418694ff91a3ffffffffff988aff8334ff5047ff41ffb7ffa7ff63ff46569dffff3bffffffff5b8affaa9dff94ff9fffa7ff54ff0fff4bffffff97a4a3ffcdff3dff91ffffff3e5a5041ffffff949d56ff6a93ffffffff393ab2ff83ff33ff4dff28ff2bff34ff1effbdffa9ff41ff5affa5ffffff4d9fffa759ff90ff55ffffffa541ff4cffffffffa5b93436ff28ff0effa0ffc2ffaeffa2ffff3a4aff54ff9050ff25ffffffffafa0ff3b51ffb7ff55ffffffa0ff551fffb747ffff93ff905bffffff935bc1ffabffffffff2d3aff41ff5594ffffffffffa7ae946aff9232ffbaff4aff4eff50ffa2ff63ffbbffa6ffc1ffaba3ffffffaf93aaffffffffffb15bff55ff32ff54ff4ad7ffffb0ffa5c1ff909480ffffffa25bff55ff40ffffffffff6ad251ff5bffc794ffffa090ff25ffc8ffa4a7ffd3ffaaffffffff4bff4194ff9351ff559fff92ffabff3b959dffffffff30ff80474dffffffffffb2ffaa5580ff4147ffffffa04e5bff3aff93ffff993bff4affa6ffaeffffffae472dffa1ff90ff5a9dff3dffc9ffbfffffffff39ffaeb2ff5affa294ff46509184ffffffffffff4c4dff58a53bff3fff6aff5187ffffffff47ab5890ffbbff56ff50ffa0ff55ffff86ffa393ff44ffffffffa04c8aff83ffacff90ff44ffffa084ff3cff38ffffff84ff90ff8ab74dff2bffabffa5ffffff2cff40ff4aff26ff3bff58ff4dff9351ff5aff56ff50ff27ff834bffffffff40343755ffffffffacff55ff6a40ff3aff4c8a479dffffffffff4a399dff84ff5aff3fff8aff56ff934dff55ffff6a509148ffffffb8ff918aff93ff97ffffffffffff98ffaaff393aff4a4691ffffffa44893ffb5ffc2ff49ff5affa284ff97ffffffff984c95ffaaff80ff9086ff9ba6ffb4ff54ff92ff56ff87ffffff344cffff4bff8affa1ff49ffaeff4a3affc2ff92ffffae97ffc0ffffffffa234ff4cff86b2ff4a80ffffffffa78622ff49ff8aff98ff29ff25ff1eff1bffa8ff28ffafff19ffffffffa4ffa93fff1e4c54ffff4b2bff51ff9787ffff8aff90ff9dff1dffa8ff29ff51ffc0ff4aff54ff92ff9756ff9394ffffffff9bffaeff4bac3affa7ff94ff9dffffff98a6ff94ffffff95944aff36ff2eff46ff47ff1a86ff54ffb2ff92ffffffff99ff54a7ffa8948758ffffffffa84cff9439ffaeff4bffaaff55ff98ffb4ffffff464affa2ff2c84ff50ffb5ffffff84a2ff4a48ffafffacff9bffffffff463bff3e9dffaaff55ff1dff59ff2bff35ff38ff4aff49ff448aa05760ffffffff48ff86ff97ffaaff9fff4bffb44d9dffc0ffafff59ff54ff2dffb2ffabffa7ffa3ff95ffffffffff4b50ff4852b7ffcfff42ffffffffff39484bff4eff515296ffff48ffb099ff26ff4dffffff5bb737ff23ffffb7a7ffb9ffff4f2fffadffa4ffacffafffffffff486affa0ff9fff2dff43ff42ff50ffc751ff55ff5bffffff4ba037ff4effa193ff5affffffff9fff4fffac385292ffabffffffb89dffabff9fffffff3fadff48ff4fff95ffb6ff93ffa1ff54a0ffffa0ff4fffffffff3fff394fa0ffb050ffd2ff30ff25ffff4f4eff55ff59ff93ff41ff48ffffffff9d4f38ff30ff4854ffadffbf52ffaaffffffffa19d4fff3fffadffbfffaaff31ffafffa2ff37ffff9cff4dffa055ffffa05bffaeffffffaeff5ba260ff3aff2dffa86a91ffffff4e50ff48ff54ff34ffb8ffa8ff5bffaaffffffff4f9dffa4b0ffa892ff59ffa7ffa08284ffffff869d58ffa6ffffffffffff4f8250ff604d9dff8affaaffabffb8ff54ff83ff96ffffabffffffffffa7ffb6a42eff3fa0ffa8ffaeff24ff3cff3bffb0ffadffdcff3affb7ff4eff4bff0450ff45ff1eff25ff33ffb9ff1cff2fffb8ff26ff2dff48ff5984ff4290ff8762ffffff58ffa057ffffffffa34741ff60ffffffffff49ff409fff5752b2ffc4ff30ff98ff44ff60ffbb84ff4dff3392ff48ffa6ffffffaaa6ffa0ff9cff86ff52ff50ff48ffa3ffc7ffafff5893ffffff9c5780ff56ffffffffffff9cac939fffc7ffa7ffa684ff6883ff9bffffffffffffff9847a0b1ff21ff5455ff57ff95ff5660ff808affffffffffaa559f47ff43ffc7ffb3ff95ff53ffffffff4c47532dff80ff5aff4dffffff52ff95a0ff3affff479cffb0ff26ffc2ff5affa8ff92ffffffb29cffa8ffa0ff98ffa6ffc2ff5aff46ff604c57ff3dffffff954cff80ffb2ff46ff4042ff68ffffffff43adc2ffaeffff3fffadffffffffff3fb2ff474052ffba80ff93a0ffb6ff5aff9850ffffffffff506352ff53ff559cffaaffa6ff60ff6883ff48ff9effffffffffff684754ff57ffacffa1ff53ff9c9da08affff9c5891ff87ffffff629cffa0ffc7ffb4ffffff4ca0b2ff42ffa3ffd2ffffffffff4daaff5798a4ff44ffff47ff3fff2fff49ff57ff44ff4dffff4756ffb8ff3052ff54ffffa24cffffffffff2dab3aff2857ff4268ff62ff5affffffffffffaa4dab3bffa6ff50ff4cffffae57ff21ff41ff9b98ffffffffa6aaac9cff99ff34ffcaff62ffb25887ffffffff9c58ac93ffffffffffffffff4c4d873bacabff9dff5758ffffff9dffa260a0ff9eff9fff99ff93ff42ff53ff56ffb292ffa8ff91ffff9c8397ffff95ff9dffacffffff5754ff4cff9fff3affcdffacff41ff37ff4bff31ffa7ffd987ffa9ff29ff9bffbcff56ff93ffffffff4c3b4dffffffacff4c3b57ff21ff38ff1fff46ff25ff2fff31ff34ffcaff27ffffffff97ff984cff58ffb8ffa857ffff5a49ff9eff1dff4affa2ffffff4b589dff14ffcaffa3ffa0ff41ff34ffa4ff33ff4695ff37ffff9d9368ff91ffffffff9bff872dff49ffffffffffc2109cffa4ff984cff3722ff93ffff442bffb0ffb8ffffff4b9534ff1dff2a57ffffa45aff3dffff49ff9cffa459ffa08affa6ff63ff839affffffff4cffa2a9ffa4ff44ffff3ca8ffc2ffb7ffc3ff3fff3bff4dffb3ff3effb8ff22ff3857ffffffffff435457ff3fff47ff9fa959ff2cffb2ffffffff984c57ff42ffa3ff95ff3dff46ff50ff2cff34ff44ff5491ffa0ff41ffffff43ff5550ffa8ff4dff53ff59ff42ff57ff3affb8ffa6ffaaffffffffffc657ab95ffa6ffa8ffc7ffbdffafffaaffa3ffb8ff5498ffffff549dff99ff95ffb0ff40ff44ff59ffff445792ffa084ffa7ff8382666d

private lemma ok0 : checkCert 0x68024000000000000000000000000000 0x940d8000000000000000000000000000 12569 10 code0 = true := by
  decide +kernel

private def code1 : ℕ := 0xffffffffffff42ff51c2305ba4ff4fffa8ff9dffffffff4055bdffa9a0ffacffffff9da9ff5196ffa6ffa5ff97ff52ffffff9d42ffa9ffa4ffa0ff96ff83ffff56b8ffc2ff8fff93ffa6ff52ffaca2ff92ffffff49ff3e5affa958ff99ffffff9a3cffacff99ff55ff4aff44ff62ffffffffff62aca797ffa0ff9dff56ff5a95ff53ffffffffffffbcb0ff403cffb4ff569affa0ff44a9ffcfffb9ff96ff94ff69ffa4ffa6ffb3ffa783ffffffffffffffa44a43a85dff49ff59ff53ffff499affbaff34978dff93ffffffffffff55ffb0b7b5ffacff91a495ffbaffb3ffffa4ff9193ffffffffffa04f62ffa491ff559bffffff55ffbaa7ffa9ffb9ffff51a4ff34ffa2ffb3ff939dffffffff56a89dffffff4f99ffa2acff32ff10ff34ffb4ffa0ffdaff58ff2fff96ffb7ffb0ff53ff51ffbdffffffffff439d8a5540ffffff97ac62ff36ff45ff6981ffa6ffffffff53ff4f91ff559bff9383ffffff57ff53ff5946ffff43ff5948ffff5745ff81ff968d5cff9effc490ff86ffffffffffffaa4644a856ffa0ff94ffffff9497ff9dff9effacff8fff91ffffffff2fffaa90ffa944ffffffff8dffaa90a8ffafffbd94ff58ff92ffffffaf44ff59a4ff1affb3ff864649ff5affffffffff35ff4938a844ff34ffa4ff83ff86ff3755ff2cff3bff4cffffff914affacff46ff5dff55ff4793ffffffffff90ffb38d94ffa0ff91ff9d49ffff4c37ff8fff5dffffffff27ff9037ff3c44ffa4ff1eff99ff24ff4cff46ff42ff5d4aff175bffff93ffa4ff91ffacff5affffffa4973dffff3469ff9effff939dff86ffffffffffff9bac91ff9d933455ffffffa8ffacff3aff8a4649ffffffffac91ffb58aff86ffa9ff3dff49ff97ff81ff58ff8d44ffffff918aff44ff4affffffff914455ff5dff59ffafff36ffb4ff8dff95ffa393ff86ffff4969ffff5546a0ffff594c48ff53ffffffffff49a7ffa25b97ff8aff83ff93ffb3ff9bffffff4969ffaaffa2ff44ffa8ff93ff8aff5bacff9dffffffff995b44ff58ff9dffacff38ff34ffffff5b443aff24ff1aff22b4ffffffffff90ff38334655ff8dff27ff36ff2dff2fff5aff3cff58ff39ff3bff59ff57ff37ffffffff3146ff93ff595547ffffff535bff974cffffff97ff9d90ff9bff83ff8649ff8f94ff4aff2c3e60ffffffa793ff9bffffba9dffffffff57a8ff8fff5affb9ffb0ffba9eff40ff3eff48ffb4ff5cff69ff90ff94ff96ffffff6949ff919bffffb4ff489da9ffc4ffffffffffff4340ffa7ff4651ff57b59dff91ffacff4fffa9ffb3ffffffff5146ff43ac9eff5dff45ff3cffffa9ff91b0ffaaffbfffff4f69ff96ff9bffffffaa5193ff4895ffffffffac9effa7ff2aff40ffc4ff9dffa9ffffffff9b4fff473eb0ff36ffa838ffffffa9b03cffceffffffff3effa94f9bffffb193ff33ff95ffffb091ff14ff45ff47ff9dffff9dc4ffa7ffffff514a40ffff3b5a4c9affffff46ff49ff4a5bffffffff5aff9757ff5b4cff33ff53ff36ff3eff58ff2aff46ff96ff40ffceff39ff3cff99ff90ffaa9aff60ff48ffffff579affa8ff99ff52ff3dff4cff5aff48ffbdffc0ff5cff96ff93ff59958dffffffff9551a3ff97ffa5ffa2ff4fffb3ffe2ff35ffb8ff5bffbcff49ff48ffff5547ff29ffa0ffffffff4252ff48a3ffafffa9ff3eff97ff5aff5bff4aff12ff53ffffff935530ffd434ffffff97b2ff3aff9affff9aa8ff1cff49ff47ff90ffffffff5293a3ff99ff48bcffb8ff8d3cff60ffffffa3ff9a43ff4fff49ffffff2d4297ff60ff37ffb7ff35ff95ff3effffffff4f95ff51ff3c43ff99ff9aff45ff49ffff9a57ffd6ff47ff5aff39a8ffdaffffffffff3e9a2d57ff33ff45ff43ff3cff24ff32ff47ff34ff99ff52ff4826ffffffffa79397ffa3ff59304c8678ffffffa19dffffffff6c46a3ff5bff3dff97ff3b86ffa8ffa0ff8dff83ffff53ffa0ffa1ff46ff9dff51ff3bff45ff558aff8fffff41ff3fff90ff93ff86ff3affffff40ff4fa9ffffff9dff954f46ff1cff41ff36ffff4538ff4cff49ffafff93ff8affffffff4f9d516856ffffffffaf50ff56ff41ff4968ffa0ffffffb25086ff4c5bff31ffff8f5dff3bffffff839eff9dffa1ffafffffff55ff9d83ff95ffafaaff38ff5dffffff9dafff95b2ff41ffa0ff53ffb8ff4cff8654ffffff4f54ff3aff60ff4cffffa186ff50ffffffa99bff98ff9fff90ffa6ff4cff9d42ffa3ffffffffff3f684254ff53ff60ff86ff90aaffffffffffff8f42685bffa8ff46ff9050ff53ff4cffffa19dffa3ffafffaaff2cff3bff60a2ffff3d6c3effffffffffff38a242ff36ffb89dffffa16cffb0ffbfff9cff4cffa6ffc24fff90ff45ff5dffb2ff31ff53ff3fff93ff603984ffffffffffb8a1ffa2ff954fffff51ff8fff49ff9d54ff3dff93ffffffffffffffae3d54af519dff93ff2bffa6ff24ff1effb4ff2dff50ff8f6884ff97ff9affffff55ff3f50ff9cff5486ff58ff5e52ffffffffa1ff9dff90ff955b51ffffffffffff38ff43b52bffa0ff405e51ff4c55ff27ff53ff39ff31ff46ffffffff55a9423fff41ff98ff9cffffffffa1ff9542ffa9ffa0ff9d5b68ff28ff5dff45ffffffffff9c3f9550ff9dff3cff45ff9bff98ffa44fffffffff55aaff4590ffa3ffb2ff9dffffffffffff95b24251ff9d5bff5dff45ff5268ffffff9cff523fffa2ff9dff904f84ff99ffff468dff58ff975cffffffff40ff4681ffffa25eff58ffa695ff83ff94ff98ffc2ffa4ff9aff9cffffffffff354aff3bffafffa28aff81ff525eff9cffff4858ff13ff2cff40ffffff3b8184ff94ff98ff36ff80ff9affffffffba5e8aff83ffc3ff84ff9cff12ff28ffafffa2ffffffffa7ff9c9aff58ff90ff5eff44ff4656ff5c81439dffffffff5e439dff9aff52ff90ff9bffff39ff2f46ff98ff2bffb9ffa4ff86ff45ff47ffbdff48ff8f49ff3fffffff9cff4056ff62ff5eff86ffffffff3b37ff4390ff5848ffffffff58ff98ff4a9c81ff86ff5e52ffffff40ff3fa85cff9b97ffffffffff8a955e43ff48ff9dffb9ff17ffbdff41ff99ff3effffffa381ff9d5cff47ff83ffffffffff43a890ff819dffffa3ff5e95ffcbff3bffb3ff86ffa4ffa0ffa5ff9bff97ff99ff3effffa848ff36ff44ffffa252ffffffffb3359dff9bff34ffb9ff40ff1fffb2ffa3ff43ffa6ff94ff99ff97ff83ff44ff41ff525c46ff9cff58ffffffff9d90ffa4ffffffffff9da9a08aff99ff33ffb0ffa3ffffffa49da8ffaaff24ff3eff81ff97ffffffff3d97bbff43ff39ffc4ff9bff9dff8aff83905effffffffa49dff97ffffffffb79d9095ff998158ffff95ff9cff815248ffffffff3848ff909dff9cff86ff3384ffffff90ff8a5eff81ff9b45ffffffff9d8190ff51ff3bffc5ff34ffb1ff45ff39ff1fffa3ff43ff83ff384262ff98ffffffffffff56ff31ff97afffb5b0ffaaff98ff9539ffb181ffb3ff9bffff81a4ff94ffff9749ff3dff43ff83ff3b3fffffffaf9dff52ffa3ff49ff41ffbdffb1ffa9ffa5ff99ff9bff3eff45ff95ff629a4fff66ff60ffffffffa89743ff48ff5cff3eff84ffff9d4fff9eff94ff99ff80ff41ff34ff56ffff9b45ffff9bbdff8dff52ffffff9d43afffff3086ffffff989dffbdff8aff9cffa2ff80ff40ff4cff5eff8dff3eff99ff90ffff9dffbbff45ffbdffb1ff95519affffffff43ffb5ffa9ff3d9781ffaf3fff60ffffffffff8a9060ff51ffffff484aff90ff3e43ff99ffa2ff80ff979dff86ffa5ff41ff8dffbdff3fff459353ffffffffa0ff9a5e52ff86ff4aff58ffffffa8ff95a3ffb7ff80ff25ff39ff8affafff9aff9cff90ffffffffa25eff9ab19bffb94fffffffffff35ff43ff4f625eff80ff4290ffa8ffb2ff8dff58ff52ff93ffafff9affff4f9cff5c97ff60ff8f5dffffffff43ff99ff36ffaaa2ff6681ffa4ff53ffc3ffc9ff51ffbdffc0ff40ffa0ff98ff94ff9eff52ff45ff84ff8affb1ff83ffffffffc8ff8fff9dff2aff514aff40ff5cff25ff4442ff26ff66ffff9d48ffc9ff98ffb0ff30ffa0ff60ff99ffffff48ff9dffa74affffff334843ff41ffb0ff5cff60ff98ff99ffd2ff26ffffffffff95ff9d8a4351ff31ff994081ff47ffffffffffff9d439594ff48ff9effba8a5effffffffa7aaffb2ffa497ffb3ffc0ffffffa7ffb29799ff41ffb9ffa0ff84ffffffa4ffa9ff9743ffaa8fff2bff9cffbaff9eff49ffff8f45ff60ff47ff83ff313fa8ff9bffffff60ffb38affffffff5238ffa442ff9dff31ffbdff5dff60ff48ff53ff2aff26ff8aff8fff5e95ff15ff99ffffff66ffa2ffc0ff43ffa6a486ff3fff9cffffff3eff48b390ff9793ffffffff9cff4fff5eff405651ff4aff33ffffffff8f384a45ff30ffffff9dff41ff452a90ffffffff45ff408fff498a3fff86ffa4ffa3ffffffff364cffffff4cff3fb1ffa8ff4556ffaa81ffff3686ff99ff9eff9cff47ffffffffa98fff40ff9ea0ffa84a66ffff5eff9c3effffffff343f45529a55ffffffff429749ff9dff51ff58ff9aff62ffffffffffffa4af93ff958a53ffffffff904956ff30ff5542ffffff9553515effa3ffffa7ff8fff3fffa4ff80ff9dff90ffffffffff95b5a7ff9dff40ff97ffa9ff2cffa490ff4cffffffff97ff9d90ffa4a7ff35ff2fff4c80ffff9dffc038ffbcffaf42ffb4ffffffa4ff9d90ff3836ffa3ff584affa5ffffffa9909cffffffffff5da997ff93ff959086ffffffffffa6a8a24affffffffa5ff90a997ffb2ff94ff98ff42ff4f49ff40ff30ff93ff99ff9affffffffffff9749a260ff3253ff4cff4fffb2ff9aff4aff425eff62ff58ffffffff4295ff9a4aff4f9dff8f3effffffffb542a2ffa3ff2fff3cff36ffb4ffffffffb5a8439dff3dffff9d4fffe0ffacff94ff53ffffffffff49ff21424aff4f9d90ffafff9cff51ff8684ffffffffffffffff9d4090421dffacffa7ffcfff2dffd9ff29ff3cff12ff09ff38ff44ff98518aff33ff3eff56ffa9ff46ffffff51423fff41ff84ffff514fff58ff9c5c5b8effadffabffffffffa2ffb25effadffacffaeffafff9affc4ff4cff56ff9d53ff68ffffffffff405effaf53ff4e34ff50ff465bff2bffffffff9045ac55ffff53ffff9f55ff62ff17ff9dff3bffa8ffc5ff9bffe3ffd1ffc7ffcdff8dffafff4cff68ff4eff3d48ffffffffa9ffac50ff5642ffffffff504353ffffff439555ff9bffff53ff55ffa093ffc7ff2fff6245ffafff4cffffff404cff55ffffffff4393ff55ff42baff38ff94ffbfff8dff35ff39ff56ff4cff2f45ff62ff485eff4effffffff43a24cff8fff90ffabff9cff38ff39ff9dff56ff48ff4568ffffffff45ff4838ff46ff4350ff44ff40ff3fff9bff4cff56ff68ff3cffffff34ffa2ff3839ffff94ff90ffa036ff55ff28ff68ffffffffa435ff4cff38ff9facffaaffafff9b48ff3c5effc4ffffffff5e9b35ff409dff5bff4e4f5cff49ffffffffffada2a0ff8fffa4ff40ffa855ffffa8ff55ff45ff50ffa4ff40ff48ff35ffcfffbd95ff19ff2fffc6ff4666ffff6cff9dff46ffa6ffffffffaeff36c650ff6cffaaff9cffa6ff40ffd5ffbdff48a1ff49ffc0ff55ff9bffffffff559cff48ff49ffbdffbfff42ffabffc0aaff9bffa1ff5dff9454ff2dffffffa2ffab9dff5cff56ffc1ffc7ffaaffa9ff9bffd9ff9fffbdff6cff41ff39ff3fffc5ffffff6c48ff45ffffffff50a2a856ff3cff3eff40ffc0ff98ff8aff36ffb6ff53ffff485cffa9ffa3ff43ff54ffffa2bdff3f4fff8fffffffff3f45ff54ffa0ffdbff20ffaaff48ff40ff36ffe143ff22ffc9ff4fffb7ff9bff53ff6cff9fff31ff34ff9d55ffffffff349842ffffffffa2a343ff9dff53ff3fffa9ff3dffff9dabff2b4aff5cff4f5bffffffffffff4aa2a342ffb5ffa143ff39ffb7ffc1ffbaff54ff505d95ffadffffffff49564aff5cff54ffffff466cff9fffa0ff48ff39ff10ffa6ffadff98ff3bffc5ff3dffffffa1ff9f46abff95ff2eff9bff5caaffffffffab43ff4945ff60ff3dff3ba2ffffffffa143ff39ff3fff9bff956cffff429dff36ffb0ff98ff11ffff9dffaa54ffa0ff1cff32ff48ff31ff62ffffa25cffb64fffffffffad4affaa93ff83ffb5ffb7ff95ffabff49ffa9ff4fffffffffa049aaff94ff9d54ff34ffffaba255ffffffffbbffaba1ffa049ff50ffa2ff3fff62ffc0ff94ff95ff34ff4fffa6ff93ffffffabffa295ff4f9d5bffffffff3a3e93ff39ffa25d90ffffff46ff8f4eff90ff50ffffff9fff46ffafff9d42ff50ff2aff9bffc2ffb8ffa9ff1cff49ff41ffc5ff52ff5cff90ff54ffc0ff484fff2dff36ffabffffffafffa943ff93ff95ff9dff31ff4fffffffff9341505dff9cffb8ff2fffffffff8fffaa36ff9dffb2c1ff18ff34ffab54ff5c5b6884ff58ff99ffffffffa848ffbfffbabbffffffd8a8ffbfff93ff8dff53a4ffffa460ffb6ffcdffa6ff97ffa3ff56ff83ff3eff99ffffffffa440ffb9ff9eff56bbffc5ff3fffa6ffd9ffb0ffff629cff3eff9bff39ff84ff93ffffffffffb74f39ffa4a8ffb09dff98ff8dffff5399ff9790ff66ff52ffffffffff3f3ca4ff9eff368aff52ffffffa25566ff30ff58ff3effffffff40ff5643a990ffe3ff98ff97ff9dff999affffffffff4f9da8ff5bffa9b7ffb6ffbfffacffffffa2ffa8b5a4ffd9ffcdff38ff60ff9aff66ffb2ffffffa2a3ffffff4fb0ffa8ffa39dffd6ff3bff52ffe0ff5dffd9ff36ffcbff3fffb6ffa9ffbfffff9dffa28fffffb09b84ff58ffa6ff97ff98958e9164ff4bff4dffffffffffffffaf3194425b68ff45ff49ff81ff98ffffffffffffa9a2ffa49542ff96ff9dffff9d51ff25ff1bff27ff29ffa0ff3affafff3f5bffffff5a50ff51ff36ff3f4fff69ff46ffffffff51a7ff37ff53ffd0ffa9ffb0ff9f95ff83ff8dff9bffa4ff36ff68ffa0ff4cff39ff4f5effffffa895ff4f45ffffffffffff42ff436451685bff55ff4593ffffff95a4ff9d60ffb8ff3dff3bff49ffffa2ffffffffffc6ff60ff44a4ff5693ff965bffffffff5b424fff9cffc5ff4cff3bff9fff39ff60ff519dff4168ff3fffc0ffacff55ff454dffffffffffff94bf45a2ff9d9fff9bff3cff5dff31ff36ff34ffcfff40ffbdff1bffafff2dffffff55ff4fa25effadff5aff96ff8fffffffffffffffffbfa4a148ffafa25e4f68ffabffffff9d955bff60ffffff4868ff53ff5bff5593ff4eff3dff49ff3f91ff80ffffffffff64505b68ffffffffff80af93ff9dff315bffffffffff9f3c9d5a4fff39ff43ffbaffffff9693ff4f5dff53ff36ffffffacff9f9d4cff83ff3fff46ff4eff55ff454dff41ff62ffa9ff91ff959affff4fffab818aff54ffffffff68ff50b45aff42ff4cff54ffa3ffffff805bffa399ff40ffbaff9affffffffff4c5a80978dffff4cff549cff45ffffffff94505affabff55ff5dffffffff95b2ff9454aeffa6ff4cffffab9cff69ff9252ff8affffb7ffafffabff3affb9ff9248ff96ffffffffffff5bff549a64ff60ff9cafffb3ff9fff3aff5250ffffa15dff92ffaaff62ff5affa6ffffff54ff4dff9a31ffb3ffffffff8aff50ff9464ff805bff45ff4affa6ff42ff62ff4dff5aff60afff99ff4cff9fa4ffffff54945eff95ff96ffffffffff455d54ff5a94ff80ff9cff60ff52ff9fffa6ff95ff62ff64ffffff9850ff96b2ff17ff3effffffff50ff5154945ea3ffb9ff3bff39ff48ffff60ff9cff3bff5aff5bffffffff5060ff5a80ff3bff5dff42ffa6ffaeffff5b62ff46ffacff54ffffffff3f554464ff94ffa5ffff5dff54ff6443a4ffffffffb480ff5d60ffc6ffaaff64ff52b2ffff945effa1ffffffa594969793ff81ffb586ffffffa2ff4f36ff68ff5bffc3ffaaffffff5c5551ffbbff2dffcfff3fff98ffa5ffffffffffb09fff5bbdffa5afffa193ffffff556049ff9cffffffff3643ffffffffa1a2ff93ffaeffafff9cff4d52ff4fffb1ff20ff49ff8aff36ffff46ff4356ffa5ff275bff9bff83ffffffffff954251ff4bff4dff3a5bff4f5cff4768ffffff5c4f9fffffff3affa14b60ffa0ff92ff53ff69ff4cff55ff3bffffffff433bff9551ff5bff42ff55ff56ff4dff9fff92ff60ffffae5cffa5ff4cff34549dffffffffff51ffa34f5c68ff55ff34ffc0ffaeffb8ffa0ff2dff3fff49ffffffffff56b3ffa9a19d5bff69ffff51ff5b86ff3bff41ffa596ffff5bff51ffaaff41ffbdff9fff34ff52ff83ff3fffffffff56a949ff95ff9dff43ff42ffc1ff31ff44ff93ffa8ffbdff3dffffffff939cff3fc6ffbd54ffff4bff3f52ff98ffffffffffb35bffb59d9551ff3bff47ffffffb5515dff27ff9fff8368ff39ff92ff4cff698fffffffff5b933fff4fff5dffc6ffffffbea8ff9cff92ff49ff34ff9d48ffffffafc5ffbbff93ff9dff4fff5dc0ffc9ff4cffffffffa455abffc6ffffff4755ff5c48ff96ffffff4042ff925dff56ff62ff4cffffffffa4a8ff4842ffffff48629dff3cffd8ffdaff40ff96ff54ff29ff9bffc0ff49ff56ff5c4f9fff2dffffa4ffffff4645ff4fff64ff53ffffffff54415b2fff3bc5ff9bffa0ff60ff62ffa1ffabffffffffabff2d5b3dff3bffa8ff48ff55ff4f9dffffff48ff56ff5dff5c4fff533995ffffffffffa64642ff8f4eff96ff54ffffffa341ff9cff4affafff35ffa9ff18ffa6ff64ff3affa4ff33ff5dff37ff49ff56ff935bffffffffae39a1ff46ff95ff96ff5bffa4ff9dffff4aff3b48ff32ffc7ff3cff3aff54ff5c4f6891ff8184ffffffffffff913b4884ff5c4fff51ff80ff60ff58ff53ff97ff8dff5aff55ffffffffff4034844a5bffffffff5c55ff4a84ff5aff6093ffffffffffa8b1425bff51ff52ffb8ff40ff39ff36ffa0ff48ff69ffff4262ff3bffffffffa284ff645bff91ff4860ffb6ffffffffffb0a25bffb8ffa4ffb4ffba84ff8affa8ff53ffff48ff3e5affff4839ff35ffa0ffa6ff43ff55ff564fff92ff58ff5c9dffffffff9dff4aff425bffff5c45ff39ff3bffffffff5bff4f44b8ff2cffa46284ff69ffa8ff5aff8dff5896ff99ffffffffa0ffa844ff40ff515bff3effb6ffff6448ff3bff32ff39ff4cffffff445bff5d62ffd3ffa5ff93ff69ff608fffffffffffff39aa9dff954fff2fff3bffb9ffacff4c48ff30ff22ff2aff8fff3fff41ffc0ff96ff45ff4dffffffffff364bc626ff30ff3affa8ffd3ffb9ffafff48ff92ff51ff56ff2cffffffffffffb04862ffa883ffa49dffffa395ff41ff1bffaaffcb4fffffffff48ffa3ff529d4d55ff3fff8fffffffff44ffa44855ff4fff92ffa0ff9dffffff4fa4a3ffc4ff22ff84ffc2ff8aff8fffffa462ff34ff52ff69ff459c5cffffffffff363c43ff4fff92ffacff524dff6258ff49ffffffffffff11a0ff9dff4448554affffff489cffa8ff8fff52ffa0ff4aff40ff56ff84ff8a3fff3bff45ff58ffffff9c4aff58ff2cffffff489dffa4ff9cffbfffa34fffccff38ff83ff99ffa7ff42ff456264ffffffffffffafff973fff95a24255ff8aff9dff5880ff47ffffffff38ff42ff97ffb933ff47ffff9cff4cff44ffffffa0a3bdffe5ff25ff11ff38ff42ff24ff84ff8336ff8aff4b4dffffffffff4aff3bff49484b9dff97ff8fff95ffcfffbd69ffffffff42ff4b2eff364d5cff2fff6460ffff48ff52ff99ffffffffa3ffacaf3cffa2ff4cff60ffbaff44ffffff52ffa355bd4dff2affb5ffc4ffb1ff40ffffff40ff49ff4db4ffa2ffb8ffb1ff3e69ffb3ff8affffff9d3e95ff2fff515aff8d81ffffffffffff974d9cff80ffa3605bff4fff64ff52ff51ff55ffa0ff84ff83ffffffa760ffa3ff93ff55ffffffffffa648c78097ff4bff47ffb1ffb5ffb3ffa9ff62ffffffffffff8d49ff934d3644ffa8ff3bffa9ff62ff5d9cff83ffffa894ffffffff8d536039ffff4d4fff45ff43ffffffffff5593ff9744ff624864ffffffff5bff55ff45ff62ff17ff3dff4ca39384a4ff95ff99ffffffff4fff55ffa09c64ffffff4cffa3ff47ff4bff42ffa4ff84ff49ffa84d60ff3aff2fff69ffffffffa3ff4499ff4c4dff69ffa4ff955affb1ff83ff8dff438186ffffffff365643ff4fffffffffffff455581ff4f64ff5b56ff628aff86ffffffffff973bff52ff41ff99ff17ff23ffcbffbfffb3ffa7ff00ff95ff2fffb6ff8aff9bffa94cff40ffffffff404fafff553eff93805aff4aff969affffffffff36935544ff4cffffffff9da8ffa08aff96ffa4ffffff5aff3c96ffa958ff99ff47ff86ffffff47ff4986ff9dffc4ff35ffa3ff83ff95ff58ff8dff4c6094ff40ff4aff62ff9a5e8e6affffffffffffb049a7ffa4ffffa4c4ff31ffcdff4bffbeff9bff99ffabffa6ffa1ff9a80ffffffff441042ff56ffb3ff36ff51ff4f5bffa0ffbaffff56ff4f8aff81ff48ffaa68ffffffffff4fb03eff485862ff4effa3ff83ff53ff6cff55ffffff94ff9c99ffabffff9c9fff48ffb9ffb6ff9bff9effffffff546455ff97ff43ff49ff3aff4affa5ff69ff5bff4e8fff4dffa1ff56ff81ffffff5e54ffffffa04fff48ffffffffff5444ff9fa04f5eff32ff55ff42ffaeff94ff53ff586cff3bff5692ff80ffffffffffff44ff38ff9d5eff5b4f91ff59ff8fff69ffffff8d5948ffabff4dffb8ffb4ffb068ff9cff4eff9affffffffffff4442ff9a4fff485eff59ff3f91ffa0ffff3f8fff4eff4bff51ffa3ff41ff9cff46ff4d6cffffff4d49ff5b80ffff97ff5bff64ff5e86a252ffffff99b2ffff54a0ffa5ff2eff43ffffffffff569049a797ff8fffffff3c27ff3eff2affacff423affff5441ff52ff51ff91ffffff41ff9991ffff35ff90ff29ff49ff51ff99ff919dffb8ff52ffcbffa5ff86ff974fffffff2f5459ffffffffff49909727ff3affb3ffffffff374dff4927ffa1ffffff54ae4fffb7ffbeffb5ff1aff51ff3bffa4ffff49c4ff99ffa69dff83ffffff4fae91ff4cff81ffbfffa9ffa8ffb1ff8fff4558ffffffa9ff97a8ffb1ffffffff972e90ff92ffffffffff9d8190ff27ff455547ffafff28ff52ff2fff42ff86ff8dff91ff3bff3e54ff24ff51ffffff549046ff59ff8affffffac91ff8fff8affb168ff4cffffffff48a454ff91ff9affa8ff4affa0ff68ffff9a8affb7ff4cffa9ff81ff5bffb3ff90ffffffffffffacaeffa9ffb8ffa868a191ff83ffb1ff99ff86ff9dff97ff52ffffffffa1ff494aff526c9aff19ffffff9126ff9446ffaaffffff49425bffa5ff81ff36a24fff53ffffff4cff948aff48ff91ff99ff22ff34ffffffff424fff43a1ffa7ffa9ffff3649ffc7ff23ffc0ff17ff83ff8fffbaff99ff9aff3090ff52ff8dff97ffff90ff42ff49ff43ff22ff525bff47ff45ffffff35ff94ff43ff3cff44ffaaff2eff36ff3020ff16ff48ff23ffa5ff21ff53ff8dff92ffb1ff47ffb2ff46ff9eff34ff4554565eff4eff9cffffffffa4ff9aff915e4fffffffffff81a14858ff4fff6cff5490ff34ff8affffffffff50ff41b35b90a7ff4effbdffa9ff45ff59ffbf62ffffffff8fffb3ff4fff975b685d57ffffffffffa990ff97ff40ff533fff5dffffffa1b6ffaaff9bff50ffff41ffff97ff49ff50ff3fff2fffa7ff41ff3bff3dffc8ffdabaff40ffb4ff2490ff38ffffff5d97ffb9ffc6ffacff90ff9fff12ff51ff9d8fffb1ff9e54ff3964ffffffffff354fff43ffb4ff1cffa7ff45ff9fff33ffadff32ff4cff3bff81ff2cff86ff3fff49a8ff305468ff92ff80ff56ff69ffffffff9d47ff5dff2490ffffffff9c913bff49ff45ff40ff43ff81ffc4ff2454ff20ff3aff4effa3ffafff8fffffffffff3b47ff4991ff8f546affff8f69ff4cff5658ff4bffffffa497ff8fffa3ff6859ffffffffff3bffa897a4ff81ff49ffff68ff5dff3b90ff80ff5058ff86ff42ffa2ff4cff8aff9dffffffffffa4ffa197ff9d90ff8a685bff554dffffffff97ff4755ff59ffbaff41ff43ff51ff9dff5dff408fffffff5997ff9d92ffa3ff5bffffffffff18414e64ff48ff94ffa1ff69ff5bff5dff86a2ffff81ff919cff8052ffffffff49a9cfffffff8fff58abff86ff99a8ff42ff59ffffa4ff4ca2ffb0ffa6ff81ffa0ff3aff4dffffffa1ff9d4fffbdff99ff23ff2fffa6ff8fffa4ffffffa1ffaa97ff91ff9dffa9ffc4ff10ffa4ffa658ff81ffa2ff5990ffffffff514f9d8aff485798ffffffffffffa99743ff913fff4affffffffff97513fff4aff4f8156ffff4353ffbbff1cff9eff2fff94ff2dff3bff5dff5ea8ffffffffffff974ca4ff83ff86ffacffaaffa3ffa55eff6affa6ff9eff8148ffffffffffffffa89d90b0ff08ff2fffbdffacff9eff4aff86ffa35e48ff44ff8fff81ffa7ff4551ff38ff99ffffff4f8152ff3f62ff36ffffff4aff4f42ff3fffffffffff4297ff9d90c7ffbd43ff26ff41ff62ffafffa5ffa3ffb2ff4cffffffff49ff43903c86ffb1ff9eff18ff38ff8fff515bffffffffffffff4a439dffa45bff8dff99ffb6ff53ff51ff45ff2fff5dff9bff3bff34ff396490ff4880ffa0ff46ff57ff59ffffa6ff9cffffff97ff9c5164ff3aff56ff4cffbcff4affbfffc2ffb5ff52ffa7ff47ff45ff83ffaaff92ff8dff9bff91ff55ff43ff4bff57ffb8ffb3ff38ff46ffbaff36ff5bff5dffa0ff80ff94ff5effffffffffffb0ff97493ca838ffbaff34ff48ffa4ffffff94ffa449ff4dffffff48a459ff53ff5bff51ff4fffffffffffffa84aff4d43a7ff53c7ff81ff4fff989dff4bff80ffc0ffffffa75e99ff45ffbdff3bffbfff8369ffffffffffff3bff5748ff4d9db5a4ff9cffa7ffff5143ffbfffd9ff46ff4bffa0ff4aff38ffffffa4ff9c979bffb3ffffffa4974fffbdff83ff8dff99ffff48ff4dff4bff4f40ff45ffffffffb59c48ff3cff3effcbffd891ffff4aff57ff4f5b62ffffff3b4fff45ff91ff2dff5bff496490588effff43ff9dffffffa9ff9f9dff3fffffa981ffccff4affb8ff2bff8eff90ff434fff2dff4eff8fff47ff53ffffffffffff4351ff539dbaa8ffffffff51ff90a19d94ffa5ff41ff4cff9cff9eff52ff34ffffabff9bffa1ff9dff9fff6aff34ffffff4350ff49ff9d4fff4cffbcff5291ff4eff8f54ffffffffffffff549fffa1ffacff4448ff3fffb4ff9d4f92ffa3ffa7ffa5ff0eff18ffbaff41ff3cffaeff4dffc081ffff9dffa36affb9ffb3ffabff6cffa0ff4cff64ffa9ff43ffffff43518fff2dffb0ff50ffffffffff4a489dff6cffa49f91ffffffff9dff434f2e90ff8a62ffffff4548ff8e57ffffffffffffffff4448ffa842a1ffb0ff92ff98ffd4ffa3ff62bba4ff64ffcdff9cffb8ffc6ff5091ffc0ff2dffffff396290ffb5ffff5443ffc5ff56ff51ff4dff52ffffffff9f42ff43548fff8eff69ffb4ff575dffffffffff9f8f91ff57ffa062ff4dff81ff6959ffffffffffff8fa8a44854ffffffffff4a48ff9b8fff98ff43ffae81ff94ff91ffffffff34ff48b5ff91ff9dff98ffffb2ff5194ff819fffffffa89dff42ff41ff1bffaeff36ffbdff81ffffffa9ff9d4298ffc1ffff4f9bffa7ff49ff349054ffa6ff56ffffff98ff9ba9ff54ffdfffd3ff8aff56ff47ff41ffc7ff6affb2ff9cff9eff8eff4fff913fff5364ffa0ff4dff57ff5955ffff4aff56ff98ffb2ff64ff6aff33ffc7ff8aff3effc1ff90ff94ffa0ff62ffa5ffffffb154a4ff4cff8eff5dff92ffffffffab41ff492bff43ffff4346ff13ff3dffff574fffcbffc0ffffff46ab90ffffff444fff43a4ffffa659ff3fffff57ff4f62ff4eff4cff8eff8fff92ff9cff6a91ff4dffffffffffff64a1ff56a2ffb4ff52ff54ffc4ff57b3ffff57b0ff29ff2fffffffffbaaaffb3c48fff3cffa8ff51ff91ffabff98ffa468ffffff4affb364ff46ff4fff51ff62ff69ffffffffa84a648effa4ff92ff2fffa0ffab90ff9cff4c9d5b84ffffff68ff46ff5441ff9cff86ffb1ffffa280ff4cff99ff8effffffff48ff9c54ff9aff926cffffffff4dffa76ca0ffa2ff9cff9aff8fff84ff92ff8e49ff2cffffffff9c9a6cff54ff4eff8eff8491ffb159ff69ffffffff37ff3fff97ff919868ff80ff8eff2cff40ff43ff53ff9256ffffffff9aff92ff913dff8459ff57ff43ff8662ffffffffff49a459ff9dff43ff4bff47ff5348ff9bff99ff56ffffffabb4ff56ffb181ffff9d9affbdff45ffffff4954ffb1ff568fff50ff4cff3affffffff9c54ff9a5991ff57ffffffff4953ff5969ffffffffffb4ffa3a5ffa749814dffffa4afff2aff24ff4bff57ff45ffbdff9bff99ff918effffffffff9c5448a4ff9affff54ff9a92ffccffc2ff3eff40ff9bffa1ffbdffb3ffaeff45ff9fff83ff91ff4cff50ff46ff37ffa9ff4bffb1ff8fff576cff44ffff57ff8fff91ff56ff69ff49ff34ff54ff83ffa468ffffffffffffb69759a4ffbd8dffa9ff99ff37ffabffaeff9fff9d8058ff8affffff3fa9ffff92ff91ff25ff42ff24ffb4ff8f59ff43ff9dff46ffff9157ff3aff8effffff4954ff4cff9cffff9cff5491ff57ffffff81ffa4a88e58ffb3ffa2ffffffffff9a9d4754ff59ff33ffacffffffffffff3845a825ff9a5991ffff9184ffb3ff4cffa7ff46ffb6ff3affffffffff36a0ff9aff3fff84ffa4ff31ffa859aaffa2ff91ff97ff32ff9dff46ff38ff508fff35ff41ffffffa8ffaa9aff91ff9cff92576cffff9786ffffffa88e8055ffffffff9dad9cff4cff49ffc3ff3fff97ffb8ff56ffb6ffffff3248ff36ff3fff9dff9998ffff5084ff9bff8dff8aff8eff86ffffff3f98ff97ffffff98ff56aa9affff9852ffff3e31ffd1ffb7ffceff35ffbfff9fffffa8ffa4b5ff9bffff38ff3fff4cff31ffff9bff3848ffceff3aff4eff56ffb7ffb3ffc6ff10ff24ffaaff348affffff3f9884ffb0ffffff99ff973f8effa3ffffaaffa4ffffffa49f9dff32ff30ffc3ffb7ffc7ff48ffa3ff97ffb6ffffffff3fff9749a8ff4eff5898ff9bffffff47ff43a9ff97ffffa86cff30ff52ff35ff34ffff41a4ff83ff10ff2e8fffffffaa918454ff80ff8655646682

private lemma ok1 : checkCert 0x2802c000000000000000000000000000 0xd40d0000000000000000000000000000 10749 11 code1 = true := by
  decide +kernel

end Green14W316R1H2_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1.H3 := by
  intro c w hwmem hw h115 h122 _h110 hne havoid
  have hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true := by
    intro a d hd hlt h
    exact havoid true ⟨a, by omega⟩ ⟨d, by omega⟩ hd (by simpa using hlt) (fun t ht => h ⟨t, by simp at ht; omega⟩)
  have hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false := by
    intro a d hd hlt h
    exact havoid false ⟨a, by omega⟩ ⟨d, by omega⟩ hd (by simpa using hlt) (fun t ht => h ⟨t, by simp at ht; omega⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwmem
  rcases hwmem with rfl | rfl
  · refine Green14W316R1H2_H3.closeMask hr hb ?_ ?_ (by decide +kernel) (by decide +kernel) Green14W316R1H2_H3.ok0
    · intro x hx hbit
      have hmem : x ∈ ([110, 113, 123, 125, 126] : List ℕ) := by
        have h : ∀ k < 238, (0x68024000000000000000000000000000 : ℕ).testBit k = true → k ∈ ([110, 113, 123, 125, 126] : List ℕ) := by decide +kernel
        exact h x hx hbit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact (hw 0 (by decide)).trans (by decide)
      · exact (hw 3 (by decide)).trans (by decide)
      · have h1 : c 114 = false := (hw 4 (by decide)).trans (by decide)
        have h2 : c 114 ≠ c 123 := hne 4 (by decide)
        rw [h1] at h2
        cases hc : c 123 with
        | true => rfl
        | false => exact False.elim (h2 hc.symm)
      · have h1 : c 112 = false := (hw 2 (by decide)).trans (by decide)
        have h2 : c 112 ≠ c 125 := hne 2 (by decide)
        rw [h1] at h2
        cases hc : c 125 with
        | true => rfl
        | false => exact False.elim (h2 hc.symm)
      · have h1 : c 111 = false := (hw 1 (by decide)).trans (by decide)
        have h2 : c 111 ≠ c 126 := hne 1 (by decide)
        rw [h1] at h2
        cases hc : c 126 with
        | true => rfl
        | false => exact False.elim (h2 hc.symm)
    · intro x hx hbit
      have hmem : x ∈ ([111, 112, 114, 115, 122, 124, 127] : List ℕ) := by
        have h : ∀ k < 238, (0x940d8000000000000000000000000000 : ℕ).testBit k = true → k ∈ ([111, 112, 114, 115, 122, 124, 127] : List ℕ) := by decide +kernel
        exact h x hx hbit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hw 1 (by decide)).trans (by decide)
      · exact (hw 2 (by decide)).trans (by decide)
      · exact (hw 4 (by decide)).trans (by decide)
      · exact h115
      · exact h122
      · have h1 : c 113 = true := (hw 3 (by decide)).trans (by decide)
        have h2 : c 113 ≠ c 124 := hne 3 (by decide)
        rw [h1] at h2
        cases hc : c 124 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
      · have h1 : c 110 = true := (hw 0 (by decide)).trans (by decide)
        have h2 : c 110 ≠ c 127 := hne 0 (by decide)
        rw [h1] at h2
        cases hc : c 127 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
  · refine Green14W316R1H2_H3.closeMask hr hb ?_ ?_ (by decide +kernel) (by decide +kernel) Green14W316R1H2_H3.ok1
    · intro x hx hbit
      have hmem : x ∈ ([110, 111, 113, 123, 125] : List ℕ) := by
        have h : ∀ k < 238, (0x2802c000000000000000000000000000 : ℕ).testBit k = true → k ∈ ([110, 111, 113, 123, 125] : List ℕ) := by decide +kernel
        exact h x hx hbit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact (hw 0 (by decide)).trans (by decide)
      · exact (hw 1 (by decide)).trans (by decide)
      · exact (hw 3 (by decide)).trans (by decide)
      · have h1 : c 114 = false := (hw 4 (by decide)).trans (by decide)
        have h2 : c 114 ≠ c 123 := hne 4 (by decide)
        rw [h1] at h2
        cases hc : c 123 with
        | true => rfl
        | false => exact False.elim (h2 hc.symm)
      · have h1 : c 112 = false := (hw 2 (by decide)).trans (by decide)
        have h2 : c 112 ≠ c 125 := hne 2 (by decide)
        rw [h1] at h2
        cases hc : c 125 with
        | true => rfl
        | false => exact False.elim (h2 hc.symm)
    · intro x hx hbit
      have hmem : x ∈ ([112, 114, 115, 122, 124, 126, 127] : List ℕ) := by
        have h : ∀ k < 238, (0xd40d0000000000000000000000000000 : ℕ).testBit k = true → k ∈ ([112, 114, 115, 122, 124, 126, 127] : List ℕ) := by decide +kernel
        exact h x hx hbit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hw 2 (by decide)).trans (by decide)
      · exact (hw 4 (by decide)).trans (by decide)
      · exact h115
      · exact h122
      · have h1 : c 113 = true := (hw 3 (by decide)).trans (by decide)
        have h2 : c 113 ≠ c 124 := hne 3 (by decide)
        rw [h1] at h2
        cases hc : c 124 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
      · have h1 : c 111 = true := (hw 1 (by decide)).trans (by decide)
        have h2 : c 111 ≠ c 126 := hne 1 (by decide)
        rw [h1] at h2
        cases hc : c 126 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
      · have h1 : c 110 = true := (hw 0 (by decide)).trans (by decide)
        have h2 : c 110 ≠ c 127 := hne 0 (by decide)
        rw [h1] at h2
        cases hc : c 127 with
        | false => rfl
        | true => exact False.elim (h2 hc.symm)
