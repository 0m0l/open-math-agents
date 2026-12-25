import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H2_R1

-- Credit: @GusEllerm

namespace G14Leaf_H2_H4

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

private def nextByte (st : ℕ × ℕ × List ℕ) : ℕ × (ℕ × ℕ × List ℕ) :=
  match st with
  | (_, 0, []) => (255, (0, 0, []))
  | (_, 0, w :: ws) => (w &&& 255, (w >>> 8, 255, ws))
  | (cur, rem + 1, ws) => (cur &&& 255, (cur >>> 8, rem, ws))

private def collectLeaves : ℕ → ℕ → ℕ → (ℕ × ℕ × List ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) × (ℕ × ℕ × List ℕ)
  | 0, R, B, st, acc => ((R, B) :: acc, st)
  | fuel + 1, R, B, st, acc =>
    let nb := nextByte st
    let v := nb.1
    let rest := nb.2
    if v < 238 then
      let res1 := collectLeaves fuel (R ||| (1 <<< v)) B rest acc
      collectLeaves fuel R (B ||| (1 <<< v)) res1.2 res1.1
    else
      ((R, B) :: acc, rest)

private lemma collectLeaves_subset : ∀ fuel R B st acc p,
    p ∈ acc → p ∈ (collectLeaves fuel R B st acc).1
  | 0, _, _, _, _, _, hp => List.mem_cons_of_mem _ hp
  | fuel + 1, R, B, st, acc, p, hp => by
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
    ∀ fuel R B st acc,
      InLanes 1 R → InLanes 1 B →
      (∀ p ∈ acc, InLanes 1 p.1 ∧ InLanes 1 p.2) →
      (∀ p ∈ (collectLeaves fuel R B st acc).1, InLanes 1 p.1 ∧ InLanes 1 p.2) ∧
      (ValidLane c R B 0 → ∃ p ∈ (collectLeaves fuel R B st acc).1, ValidLane c p.1 p.2 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro R B st acc hR hB hacc
    refine ⟨fun p hp => ?_, fun hv => ⟨(R, B), by simp [collectLeaves], hv⟩⟩
    simp only [collectLeaves, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hR, hB⟩
    · exact hacc p hp
  | succ fuel ih =>
    intro R B st acc hR hB hacc
    unfold collectLeaves
    dsimp only
    split_ifs with hvlt
    · obtain ⟨hacc1, hval1⟩ := ih (R ||| (1 <<< (nextByte st).1)) B (nextByte st).2 acc
        (inLanes1_or_bit hR hvlt) hB hacc
      obtain ⟨hacc2, hval2⟩ := ih R (B ||| (1 <<< (nextByte st).1))
        (collectLeaves fuel (R ||| (1 <<< (nextByte st).1)) B (nextByte st).2 acc).2
        (collectLeaves fuel (R ||| (1 <<< (nextByte st).1)) B (nextByte st).2 acc).1
        hR (inLanes1_or_bit hB hvlt) hacc1
      refine ⟨hacc2, fun hv => ?_⟩
      cases hcv : c (nextByte st).1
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
    let chunk := xs.take 1024
    let packed := mergeAll 11 (chunk.map fun p => (1, p.1, p.2))
    let m := packed.1
    propUntilDead (repLane low238 m) (repLane 1 m) rounds packed.2.1 packed.2.2 &&
      checkChunks rounds k (xs.drop 1024)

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
      have hsplit : p ∈ (x :: rest).take 1024 ∨ p ∈ (x :: rest).drop 1024 := by
        rw [← List.mem_append, List.take_append_drop]
        exact hp
      rcases hsplit with h1 | h2
      · have hmapIn : ∀ q ∈ (((x :: rest).take 1024).map fun p => (1, p.1, p.2)),
            InLanes q.1 q.2.1 ∧ InLanes q.1 q.2.2 := by
          intro q hq
          rcases List.mem_map.mp hq with ⟨p', hp', rfl⟩
          exact hin p' (List.mem_of_mem_take hp')
        obtain ⟨hpR, hpB, hpVal⟩ := mergeAll_sound (c := c) 11 _ hmapIn
        obtain ⟨j, hj, hvj⟩ := hpVal ⟨(1, p.1, p.2), List.mem_map.mpr ⟨p, h1, rfl⟩, 0, by omega, hvp⟩
        exact propUntilDead_sound hr hb hj rounds _ _ hpR hpB hvj hchk.1
      · exact ih _ (fun q hq => hin q (List.mem_of_mem_drop hq)) ⟨p, h2, hvp⟩ hchk.2

private def checkCert (R0 B0 fuel rounds : ℕ) (code : List ℕ) : Bool :=
  checkChunks rounds (fuel / 1024 + 1) (collectLeaves 128 R0 B0 (0, 0, code) []).1

private lemma checkCert_sound {c : ℕ → Bool} {R0 B0 fuel rounds : ℕ} {code : List ℕ}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hR0 : InLanes 1 R0) (hB0 : InLanes 1 B0) (hv0 : ValidLane c R0 B0 0)
    (hchk : checkCert R0 B0 fuel rounds code = true) : False := by
  unfold checkCert at hchk
  obtain ⟨hlIn, hlVal⟩ := collectLeaves_sound (c := c) 128 R0 B0 (0, 0, code) [] hR0 hB0 (by simp)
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

private lemma closeMask {c : ℕ → Bool} {R0 B0 fuel rounds : ℕ} {code : List ℕ}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hR : ∀ x < 238, R0.testBit x = true → c x = true)
    (hB : ∀ x < 238, B0.testBit x = true → c x = false)
    (hRlt : R0 < 2 ^ 238) (hBlt : B0 < 2 ^ 238)
    (hchk : checkCert R0 B0 fuel rounds code = true) : False := by
  have hv : ValidLane c R0 B0 0 := ⟨fun x hx h => hR x hx (by simpa using h), fun x hx h => hB x hx (by simpa using h)⟩
  exact checkCert_sound hr hb (inLanes1_of_lt hRlt) (inLanes1_of_lt hBlt) hv hchk

private lemma splitCell {c : ℕ → Bool} {R0 B0 : ℕ} (v : ℕ) (hv : v < 238)
    (hR : ∀ x < 238, R0.testBit x = true → c x = true)
    (hB : ∀ x < 238, B0.testBit x = true → c x = false)
    (ht : (∀ x < 238, (R0 ||| (1 <<< v)).testBit x = true → c x = true) →
          (∀ x < 238, B0.testBit x = true → c x = false) → False)
    (hf : (∀ x < 238, R0.testBit x = true → c x = true) →
          (∀ x < 238, (B0 ||| (1 <<< v)).testBit x = true → c x = false) → False) : False := by
  cases hcv : c v with
  | true =>
    refine ht (fun x hx hb => ?_) hB
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h1 | h2
    · exact hR x hx h1
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h2
      have : x = v := by omega
      subst this; exact hcv
  | false =>
    refine hf hR (fun x hx hb => ?_)
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h1 | h2
    · exact hB x hx h1
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h2
      have : x = v := by omega
      subst this; exact hcv
private def code0 : List ℕ := [0x93ff4dffffff53ff549effa5ff51ffffff339e55ffceff97ffff554eff4dffffff3fff95ffabffa39effb1ff26ffa1ffb7ffffff5147a5ff93ff4dffa950ffffffff513aff9e5038ffffa5aac8ff5cff9dffffffff4eb997ffa3ffc7ff3cffa9ff9eff4dffffffffff5e39533cffaaff519dffc1ff49ffa5ffff9dff49ff51ff40ff4e4fffffffa2ff9d5eff5dff3cff54ffa965b0ffffffa9ffa29dffa5ffd0ffceffd6ff8fffabff47ffa1ffffffffa2a1ffa5afff49ff4dff8fff9dff93ff3cff35ffb09effff9dacffaa90ffffffffffff5dafffab9730ffbca2ffffff5eb0a3ffa9ff8fff4dffffffff4f63ff4e3c9dffffff5548acffffabaab8928485, 0xff5bff15ff36ff20ff66ff34ffa0ff9d8f9effffffb09effa8ff5bff51ffb5ffffffffb0529dffff5dff55a7ff31ffa5ff5bff4dffaaffa1ffff45ff5cff40ff48ff9dff46a8ff34ff4aff50ffffc4ff48ff52ffb0ff509e90ffb1ffa3ffbcffb2ffffffffffff3832ff473b5465ff5dff51ff52ffa0ffffff38495bff4fffffffffb9a7b8a3ff39ff63ffffffff4152ff3eff482e5effff485cff50ff4e91ffffff45ff48ffa3ff2bffc5ff52ff5dff34ff2cffff5146ffa75effff9fff5eff5250ff4dff38ffffffffffa8aaabff973dff9fffffff9f534dffffaa45ffa9ffff5055ffb7ff38ff37ffa39d95a2ffff39ff55ff5eff91ff3eff4effa9ffa3ff, 0xff4dff4affc2ff9da8ffff9fff40ffb9ffa0ff5cff35ffb6ffcaffdaffffffb09fc6ffb8ffecff20ff4dff8fffa5aa90ff87ffbcffffffffff489db9ffabff51ff5063ffbeff49ffa7ffffffc8ff49ff5bff42b9ffd4ff50a9ffa5ffffffffff55ff50bb3942ff4dff9dff3cffff5552ffbaff20ffd9ffa5b0ffffff4e5dff5eff51ff5bffffff5053ffffaa5b55ff2e95ffaeff82ff38ffffffffb0ffabff5241ff4dff4855ff5dff39ffb5ff4fff47ffffff48424aff3cffa3ff38ffffff50b063ff5bff2eff9093ffff51ff55ff5bffabffc1ffa1ff4fff93ff18ffa7ff3fffff5541ff2eff38ff65ff4997ffffffff53a9ff63ff4248ff50ff38ff97ff5d, 0xa4ffff93ff90ff51ff46ff2effa3a2ffd6ffaaff54ff49ffff48ffa3ffa2ffa5ff93ffffb1a0ffd8ff45ffceff9aff79ffc3ffb7ff51ffffffbbb090ffa1ff46ffa9ffffffb8543cff58ff29ffafffffff5ca3ff63ffb3ff55ffafff3bffffffb0ff49a3a2ffb1ff95ffa0aaff509d4dff6592ffffffff8fff9551ff4aff47ff55ff5bff53ffb8ff5ed8ffacffa5ffffffffff554aa791ff95baff9dffffff55ff5195b0ffffffabb9ffadff93ff8fffb0aeffffff55b9ff3bff95ffb0ff8faaffffffffffff9345b0399dffa7ff97ff4fff91ff4dff65ff49ff51ffa1ff5dff5bffabff8fffbeffa5ff2effe4ff42ffd0ffffffffffffffab9fbe3eb05effb9, 0x20ff50ff44ffa4ff4755ffbcffffffffffac3155ff459063ff8fffb1ff4effff5558ffff5e3cff74ffffffffffa1ff4f4490ffa5ff97ff515effff4750ff40ffffffffb3a497ff99ff90ffa3ffadffffff53ff4fb0ff503eff5bffb1ff2893ff58ffffffff484750ff44ff10ff5bff74ff4fff31ff18ffb4ff12ffa4ffff4758ff24ffaaffa2acffff58ffa08fffffffffb051a3ff90ffc6ffb7ffa5ff83ff58ffb4ffa9ff45ffff518fffa1ffff95ff44aaff29ffc2ff509d5cff49ffffffff55ff63acffa093ffa3ffb8ffdbffceffb4ff9aff4eff3effa9ffa1ffa5ffffff63ff7993ffff9355ff5bffcfff2dffff48ceff35ffa9ffa1ff51ffb8ffb4ffa5, 0xd0ff16ff24ff37ff49ff99ff4fff9aff589dff3f90ff2effffffffff6350acff58ffb0939effaaffa4ffffffff3e30ff44b0ff48ff34ff24ff4eff38ffff3091ff2cffb7ffaaffa1ff65ff4aff51ff2effff50ffaaffb0ff44ff2e90ffb4ff99ff54a252ff5bffffff5548ff40ff4effff4eff9db0ff20ff58ff39ffffff4853ff41ffa8ff49ffff4958ffa5ff99ff14ff5b90ffb2ffffffffff48903b53ff54ff51ff55ff49ffffff5b3891a2ff4466ffffffa2ff9eb0ff3fff99ff48ff38ff54ffffffffffb055acff549e9dffbaffffacffa8ffb042ff58ffffffffb0ff53559dff93ffc0ff49ff41ffa9ff63ff8390ffb8ffaaffa44d82ffff5eff53ffff, 0xffff3e66a2ff90a7ff9effbeff47ff32ffb0ff39ff53ff83ff9fff4d49ffaeff2455ffffff90ff535565ffffffad4fffa2ff63ff66ff9eff31ff4dffceff55ff34ffc3ffa5ffa8ff9fff79ffffffffffffadba53ff3bff9958b0ff74ff63ffffff52ff50b09eff46ff3effffffbab0a8ffc4ffa290ffffffff50ff52a2ff5853ff3bff54ffff5355ff34ff83ffa795ffaaff65ffffffffff90ad53ff63a98f9d9affffffff9e4255ff54ffc8ffffff9e5550ffcaffd8ff9aff24ff38ffff555eff8fff58ff4eff74ffffffffff41b050ff38ff48ff4eff5893ffffff9fb0ff9aff58ff99ff8fffffff5163ff55ff9fff93ffabff8fffdbff97ff48ff4affe4ff, 0x5dff5893ff5cffffff63b1ffa9ffa7ff518fffa5ffa1ffffffff58ff52b0acff48ff3effffffff47ff935c74ff38ff9effa5ffffffffff275c2bff3bccffa9a7ff4effffabb4ffaeff18ff9f50ff31ffffff23ff5d5cffffb163ffb2ff9effa0ff33ff91ff4eff518f3aff5bff49ffffff9052ff48ff5cffffb2ffa7ff9350ffff5b66ffffffa29049ffbcff8fffffffffb151abff93ff5dff49ffffff5dff515c8fffa5ffb938ffffffffa8a7ff66ff90ff3bc4ffa2ffff51b0ff20ffacff39ffb9ff4d2479ffffff7448ffffffffff91a252ff26ff47ffd8ffdaff51ff9774ff58ff4dff48ff9fffff5893ff63ff90ff9e50ff54ff4effa8ff66ff06ffffff, 0xff4dffffffffc444b0ff4dffb6ff4f9dff65a8ffffffff55abff3a49ff42ff22ffff66ff48ff58ff559dffff518fffd6ff5dff65ff50ff5effffff339dff91ff66ffabffffffffafa253ff37a1ffa5ff1dff49ff99ffff3bff55a7ff8fff4aff58ff79ff4f52ff47ffffffffff39445eff50ff55ff42b9ff8fff47939effffffffffffa84453b9ff2aff74ff5bff51ffa75eff40ff8fffffffff4a55ffb049ff58ff44ff63ff25ff31ffa9ff5cff26ffdaff8fff4266ffffff39b0acff9eff65ffff44ff58ffffffff4455ffafff63ffaba2ff49ff99ff4affeaffb6ffd0ff58ff42ffffa7ff425cff3cb9ff3fff9fff83ff3eff47ff8f52ff4daaffffffff52, 0xff9eff9b5bff9fffffffffa73f8d5dffffa7ff9e57ffa079ffffffffa45c63ff52ff3eff5eff58ff54ffff4aff4effa75bff53ff9effffff4eff5d82ff87ff47ff5eff3dff5cff58ff5479ffa0ff95a3ff83ffff3dff57ff9bff63ffb1ff9effa0ff84ff9cff33ff4aff29ff549d938fffffb9ffb0ff66ff49ff65ff5cffbbff5bffc2ffa0ffffffff3b52ff5c5dff66ff48ff40ff3fff65a7ffbeffffffffff9548ba53ff4dff52ff40ffc4d0ffa1ffff51ff3bff5dff5eff5cff0eff2aff65ffffff5552ff93ff5effabffb8ff6674ffffff4122ff52ff2aff36ff66b044ffff53ffffffff9548ff44ffb05c5eff14ff1aff2cff4affffffb5b049ffc2ff5d, 0xff50ff35ffb1ff20ff92ff1effceffb8ff57ff515c84ffffffa7ffa6ffc7ff45ffa4ffa598ffff989eff43ff36ffccffa3ff32ff9affffffffffff5798cbd13bff90ff9affb3ffbdff9e9bff41ffffff50ff4effa6ff9bff9e84ff666382ffffff99ff53ff4effa6ff87ff6398ff9aff97ff30ff82ff90ffffffa64958ffc6ffffffffffb2ffa64e95ffa5ff97ff90ff99ff50ff4198ffff4ea7ffc1ff5eff215cff5dffffffa6ff5441ff49ffb2ff4effffff9cffa0b295ff9bff21ffbcff82ff92848d5bffffffff8dff5c3f41ff5dffbbffffa8b9ffa4ff57ffadff9bffff4199ff29ffffff3bff43a6ff9aff5cff41ffffffff424eff58ff53ff3b45ff95, 0xffff849eff513fff57ffffff91974eff5effff97ff8eff5753ff66ffffff663fff53799bffffff53a3ff97ffffff975398ff4eff3dff5eff87ff99ffa0ff9affffff41ff834366ff9bffb4ff828d54ffffffa798ffa9ff90ff9bffffa9ff438eff5effb8ffa8ff95ff50ff63ffffff9551ff45ffa75cffffff4143ff50ff53ffffffffffffc49effa7a6ff3e98ff4028ffa0ff95ff3bff92ff04ff08ff10ff30ffbeffff3b53ffff9135ff50ffff3116ffb3ff5dff51ff43ffffffff3da943ff51ffa6ff3bff2457ffff31ff43364eff0dff1fffffffff913b4eff53ff51ff57ff509bff5effffffffa9ff3f4150ff31ff91ffff4e51ff8e63ffff97ff4effa7, 0xffffff5323ffa7ff91ff46ff9cff57ff2aff38ff9bff653effffffffff5883ff4647ff5da9ff31ff40ffffff474653ff79ff3bff2aff3fff87ff65ff5149ffffff53ff95ffb198ff63ffbbff838d9affffffff8eff6651ff5749ff3dff65ffc1ff99ff79ffffffffff9243849effff4132ffceff0affb4ffc1ff9affa7ff79ff17ff8eff99ffffffff2d5749ff3dffa5ff9983ffff9eff9a87ffffff539dff58ff43ff82ff42ff38ff95ffa7ffffff95435dff50ff87ff79ff6640a9ffffff91ff9dffffffa8ff98ff994282ffb8ff97ff92ffffff82988157ffffff41ff99985dff40ffffff97ff9141ff3dffceff5384ff45ffffffff4197843fff874effff, 0x4758ff5eff43ff3eff95ff97ff5dff578eff7946ffffffff83ff44a9ff48ff5cff79ff3b47ff97ff9bff9dffff47ff5cff3fff98ff5dff84ff5effffff83574951ffa3ff4affffff5798ff8eff9cff81ffb8ff16ff31ffceff87ff43ffffffff9d8e515cffa3ffff8e5dff4a58ffffff43ff4491ff9d6338a8ff92ff8dffffffa7ff4e57ff66ff53ff97ff8eff9dff40ffff5363ffffffffff743dffa681ff9743ff79ffffffff9143835dff9cff29ff37ff3bff9dffffffff9d83ff535cff4e57ffffff9fa765ffffffa85cff53ff52ffa0ff90ff5063cdffff579bff9eff46ffffffff8353ff875cffffa7ff9b57ff2aff38ffffffff9143a7ff8e5dff6533, 0xffffffb3ffc7ff82ff90ff4affff53b9ffa9ff97ff46ff65afffffa39affff4a95ff58ffffffffa7498effa4ff98ff32ffa0ffd7ff47ff63ff90ffffff31a7b9ff16ff74ff3affcbff534dffffffff55ff50b2ff58afff97ff4dffa4ffa1ff90ff535cffc5ff83998d5dffffffffffff435750ff51ff53ffc884ff66ffff6658ff20ff95ffb1ff3effaa9cffa9ff9dffff74ff9fff97ff9d90ffbcffffffff9b9c58ffc6ffd0ff63ff1c8eff79ffffff47ff5366ff43ff4effffffb8ff43ff9751ffa3ff475cff42ff33ffa7ff49ffffffffff5331a9ff5143ff37ff79ff49ff475dff3effff84ff5363ff65ffffff9dff669cffffceff9cffa684ff87ffffff, 0xff43ff83ffb3ff9754ffffff49bba1ffa5ffc5ffb184ff58ff36ffffffff91ffa9ff4255ff97ff9affa1ffb13fff38ff795cffffff3fff42ff5eff50ff44ff6391ffb3ffb5ff9fffff3f97ffa5ffff4aa1ff92ff5893ffffffa7415bffffffa0a5ffb3ff74ff82ffffffff4d5b9cff9affa2ff37ff9550ffaaffffff9aa2ff4dff5bff83ff40ff3aff43ff79ff91ff32ff44ffc6ff9fff3649ff97ff92ffffffff4374ff97ff58ffc6ff4293ffff47ff63ffc6ff97ff95ff4aff36ff53ff5cff34ffb48effb8a4ffffff5091ff53ffa1ffb4ff95ffa9ff47ff29ffff5249ff28ff83ff79ff365effffffffffff91af46ff9aa252ffa4ff9fffc6ff92ffa165a3, 0xff25ff2affa4a8ffffff934157ff2f55ffffffffb19339ff51ff5cffffff5441ff51ff9aff3f55ff4d43ff65ffffff84ff9f9049ff99ffffffffff50ff519a995cffffff9cffa05184ff2fff2eff27ffb6ff3bff90ffffa09eff35ffaaff82ff58ff8effa8ffabff43ffff4457ff95ff4aff54ff49ffffffa057ff5cff4effa7ff63ff74ff51ffaeffafffffff4984ff57ffa7adff82ffb1ffffff57ff908e9eff99b7ff6591ffffffffff4d4fff408eb0ffffff9f925cffb5ffff5c95ff4aff36ffa0ff52ff4eff99ffffffff505c84ff9991ff65a383ffffff503fffc2ff98ffb7ffa1ff54ff65ffb1ff49ff97ff29ff9aff83ffffffff4391ff97ffc13fff, 0xffc3ffc2ffffffff4690a2a7ffaeffffb797ffb1ffa1adffffff43ff5e32ff50ffff5eff5095ff82ffa1ffaeff9ca391ffffffff95ff4dbd43ff82ff3cffffff5539ff41ff5bff42ffa3ff3bffff4647ffc3ff91ff2eff545eff97ffffffff3f39ffa3b0ff3bff9eff54ffa6ff90ff4dff5bff46ff42ff5c50ffffffff555cffadff46ff9e90ff47ff9157ff4aff4e9384ffffffffffb939ffa863ff3693ff90ffff9051ffc2ffcdffffffff905e8eff5ca1ffffffff5ea1ffb993ffffff589392ffaeff35ffc5ffc7ffabffffffff4aff824152ffc7ff35ffff82ff8e39ff74ffc5ffb6ff29ff47ff58ff9affa4ff51ffaeff929effffff935cff95ff54ff9e, 0xffffffff93ab52ff5effa1ffc7ffa9ff9fff99ffacffd4ff22ff14ff65ffc2ff5bffb9ad90ffffffff4338a8ff5eff42ff46ffc8ffa9ffc7ff29ffa5ff5bff20ffa3ffffff43ffb0a840ff34ff5cffffffff51549fffa1ffffff54ff50ff42ff38b99eff29ffa5ffffff43b9a3ff5c92ffa0ffffff46ffa9ff5339ffa2ff98ff2fff34ff55ffff3b5bff29ff52ff5c90ffff43ff46ff50ff5bff57ff29ff34ff3cff38ffffa241ff2aff4aff5cff4dff40ff3fffffffb0ff55a8b2ffc0ffffffa943ff50ffc1ff5ea395ff47ff63ffffffc2ff90a7ff9fff97ff95ff5effffffa7a2ff5bb7ffb1ff9cff5cffffffff974395a9ffa1ff63ffffffffa23b98ff9c, 0x5bff54ffa8ff4affd8ff34ff3cff42ffa1ffa5ffa3ff40ffffff42ff5857ffa1ff52ffffff5263ffa9ff5598ff28ffff49ffa140ff3299ffb6ffffff55ffa8ff549eff4dff43ff18ff20ffc8ffff5558ffceff34ffacff63ff4093ffc0ffff54ffa8ff44ff40ffffffffffffffbc54aba2ad3bff44ff9e93ffbfffc2ffd3ffaaff42ffb8ff9fff58ffffffff44ff9e50a2ffff9e63ff3cff49ff43ff8effa9ff2eff9fff54ffa3ff4eff58ff24ffc2ff6552ffffff9cff50ffa49effa8ffff3bb7ffceffbfff4fff3aff65ff39ff2affc2ffa9ff445791ffff4aff42ff57ff5effaaffa1ff4dffffffff5bb798ffaaff4dffa9ff9aff3fffc2ff6599ffceffc0, 0xffa9ff5491ffffffff4d9aff95ff97ff54ffbcffb0ffa18e8d81a3ffffff9166ffacff92ff9dffffffffff5557ff669c91ff90ffabff50ff9d35ff52ffffffff9d8e49ffffff9d4f9bffa5ff52ff43ff991fffff51ff3fff50ff9fa3ffff9affffffffff8e4f9dff979bff98ff43ffc2ffabff44ff79ff90ffff93ff79473bffa3ffa1ffffffffffffab43ffa6ff4dff4aff3fa38eff7947ff4e49ffffffac93ff985087ffffffffff57ff49a6a9ff5553ff38ff3bff5bff9bffffff97ffa449ffabff52ff57ff36ff4a9cffa3ffffffffafffa88effa3ff50ffa1ff5bff9b9cff4891ff9affb6ff9fffffffff52579cffa1ffb0ff2dff9893829e58ffffa2ff, 0x4dff3f47ff458eff48ff4effffffff9da1ff839cffa991ff9fffffff438e92ffffffffff4da1a4ffa6ffcbff91ff83ffa7ff9a8e8d49ff95ff9bffffff83ff87ff8d4dff91ffffffff9787ff8d9aff91ff985cffff45ff87ff9aff49ff83ff8dff4d52ffb650ffffffff43b098ffff3fff4dffb7ff44ffa7ff3cff45ffacff54ffa1ff46ffffff434466ffb5ffffffaf99ff9affffffff4f51ff45ff4831ff529dff30ffabffffffb2b0ff98ff9d43ffffff523d975cffffffff54b0ff97ff9843ff49a9ff4a8effadffffffffffff5443ff4d40b053ff3fff97ff44ff2bffa7ff3795ff9fff22ffaeff9cff4eff9bffffffffff45ff51a88e5cff9bff9cff49, 0xa9ffa5ff9affa4ff18ff2dff99ff2632ff57ff48ffffff31ff9d3dff4dffd62effcaff455cffffffa98effff9bffabffa9ffb5ff22ff40ff2effafffbbff1dffd8ff44ff83ffffff4351ff3fffabff488effb8ff455cff3bffff9bff554affc2ff549181ffffffffa493ff9d3bff5cffadffa1ff99ffcbffffffffb0435381ffa9ffffffff51ab98ff93ffa4ff9d97ff44ff47ff49ffffffb0ff45ff3fff43ff51ff39ff46ff4a40ffff4948ffa4ffff4947ffffff81ff3fff51b5ffcbff475c8effb8ffffffffff4743498eff4dff93ff5cffffb09dff9b9087a8ffffffffff458e5c87ffffffffffff4443ff4db087ffffffff51ff9a4383ff98ff99ffa7ff, 0xff53ff57ffa999ff9dffc0ffffffa1b093ff5b8effb4ffffffff4dff4049ff57ff22ff4affcaff3bff9b98ffffbdffa7ffffff45bdffa73affaaff4fff3fb0ffff57ff4844ffb6ff1890ffff8eff39ff43ffffff44ff2c3a55ffff8e4fffaaffc2ff46ff4eff51ffffffff9cac9aff82ff8effb7ff90ffa4ffaaffc2ffff3d54ffa7ffce91ffffffffff9954ff9b9d93ff90ffffff4f5791ffff57b7ffbe3bffa1ffffffff3fff519cffa1ff488effff9d57ff4fff9fff4e4983ffffff433fff51ff46ff66ff45ff31ffb5ffffffff449753ff83ffa1a9ffbaffb9ffd6ffffffff354aff4443ff31ff66ffff4a4dff5755ffffffffff4fb597ffa1ffff519dff, 0xba93ff5bff9a90ffffffffffa1ff555397ff9dffa7ffafffff4d3b8effffffff9c9bacff9aff3bff9dff98ffa7ff49ff549181ff95ffffffff55a99affffffffff5cffacff3cffaab0ff489d9a92ffffffffaba99a90ff4affffffff559ab9ff40ff53ff3bff4dff54ff92ff31ffa6ff82ffbeff9bff9093ff95ffa183ffffff97ff5bffa98eff93ff9dffff97a4ff83ffff5c95ffc5ff9bffd0ff79ffffff5079ffafff9d98ffadffb887ffffffffa7ff4e98ff4a4dff53ff39ff97ff52ff44ff48ff55ff9fff83ffffffff5b4dff9098508dffffffb7ffa498ff9affa9ffff48ff494affffffa9ff9b5744ff40ffa1ff2dff5bffb6ffffffab47ff44ff4aff, 0xffabff51ff46ffe1ff97ffa4ff9fffa3ff5cffffffa7ab9aff3c81ffffff669cff52ff48ffa7ff24ff74ff42ff5c8391ffa1ffffff48ff8351ff9eff97ff74ff3cffc8ffa3ff40ff93ff9892ff95ffffffff9842ffa1ff9aff49ff83ff5055ffffffff4dff4998ff9a66ffffff98ff973d5cff3fff92ff825bffff9a47ffff98538dffffffffff4a4dffa45ba6ff50ff52ffbbff51ff49ff79ff54ff9dffffffff5bff50ff81b0a2ffa7ff93ffff48ff93ff5ca4ffffb09d9a874e99ffffffff51ab98ff93ff9bffc2ff49ff5bff4affd8ff74ffbcff48ffff47ff98ff49ff5bff3bffffff5bff57ab9b8eff2dffa1ffa4ff9affffffffa953ff9b4dff3fffff, 0x4dffa7ff315bffc5ff3b9082ffffffffffa338ff5ea2ff47ff4dffa6ffb3ffa9ffffff4d405b8eff3aff79ffb8ff5087ffffff4dff9853ff8eff65ffa9ff3dff38ff42ff47ff3fffffa7a3ffc5ffff485eff44ff2bffffffb08ea1ff91ffc7ffffff66a7ffffffff4a3c664dff92ff82ff90ff50ff5eff3f5bff298dffffffffffba90a9ffa8ff9157ff33ff3bff65ff4fff53ff5eff3fffbeffb7ff2bff32ffa3ff40ffcbff87ff8dffa18349ffffff9cb0ff52ffa0ffffffa798ff9aff9effa2ffa9ff9fffb8ffa4ff44ffffffff5b42ff57ffa998ff2cff9bffc2ffa4ff30ff4466ffff3aff41ffab52ffe2ff40ff48ffff5b74ffffffff989cffa79bff49, 0x54ff4897ff4a4fff95ffffffff939dffaf31ffffff65ff81ff82ff15ffc539ff93ff83ffb13fffff8e4dffff4aff486655ffff93ffabff9dff87ff97ff46ff3fff54ff95ffffff54508dff9279ffffff515cff3bffffff4a9b66ff79ff4dff925bffffffffff53a14497ff9dff98ffff33a7ff1dff31ff29ff4dffffff4d40a3ffffff9d403bffffff51ffa354ff57ffa9ff5591ffffffa9bcffc8ffbeffe2ff65ffc7ff9cffffffa7a347ff2cff74ffffff9effa7ffb3a8d6ffe1ffb2ff39ff3cff52ffb7ffffffff4d53a998ffd4ffc2ff3bff9dffffffffffff48a3baff74a8ff9aa2ffa9ffabffb7ffbdff25ff3991ffff57ff53ff33ffb7ff31ff5effff, 0x9cae9391ff79ffb8ffff42ff98ffff4dffa750ffbcffa8ff49ff4fffff3154ff83ffa9ffe1ffffb09dff2fffb8ffa4ff18ff47ff52ffff50ff9d63ff44ff39ff74ff4887ffffffff42ff53ff5055ff54ff43ffa384ff52ff98ff5bff31ff4dff9dff48ffc5ff9bff63ffa2ff79ffffffff9c54ff5b57ff9dff42ff3fffe2ffa4ff9fff74ffff9c52ff83ffa1ffffff3f74ff574891ffc2824e9eff38ffffff52ffad87ff81ffb8ffa0ff98ff50ff90ff4affa8ffaaffffffa8ff9aff4087ff90ffffa4ff8e8dff9297ff47ffff82ff5eff8eff65ffffffff82a293ff8eff81ffa8ff9fffb3ff909dffffffffffff9b4d98ff48ffa6828eff92a3ff5cffff81ff, 0xff3bff4dff54ff65ff51ff49ffffff544fff4dff4affa1ff43ff55ff499dff57ffffff5084ff92ff9dff95ff57ff54ff9bff8ea9ffffffff4347ff9dff95ff8e54a383ffffffff52a2ffa89dffa3ff5eff28ff57ff4affc8ff97ff5bff54ffff52ff5498ffb4ff9bffff48ff55ffffffff9ca155ff4f50ff3cff98ffc5ff4aff28ffa3ff5bff57ff43ff54ff9b93ff79ffb882ffffffffffff42ff97ab5441ff39ffffffffab41ff5b42ff3ca1ff4aff9b84ff9affffffffff9cabff97ff39ffb9ffb4ff9bff93ff41ffa1ff3550ff26ffc1ff31ff3cff4fffa684ffa4ff9dffa2ffffffffffff55ff4950beabffa2ff63ff3fff5184b0ffa092ffffffffff50, 0xc8ff47ff4effffff5154ff9fff4dff3fff9c83ffa0ff74ff65ffffffffff48a449ff65438dff7992ffffffff3379ff3d50ffffff9882ff435eff9fff5cff74ff66ffadffa2ff97ff4d93ffffffff3f31ff3aff49ff4dff9355ff47ff26ff36ff2eff4fff63ffffffff9d9348ff30ffa0ff8eff97ff3f52ff9cffb0ffffff4fff489d3cffa3ffffffff45933cff435effff494affffff47ff36ff525550ffff49ff505bffffffa88eff92ff47ff5eff4354ffffffff4dffa44aff4432ff48ff52ffffffa3ffb054ff93ff7947ffffff9dff79a2ff9bffa9ff5139ffffffffa193ff9a52ff4dff3bff48ff506387ffffffffff93a15550ff3cff35ff66ff2dffbb, 0xff65ff9bff499cffffffffff985cff97b0ffa443ffffff66b09dff36ff65ff4affb3ffbaff52ff46ff2bffa1ff9cff82ffa6ff49ff5e81ffff48ff5ea28effffffffffffb0a8ffabffba5c43ffc0ffb5ff4681ffffffffb4ff43b0ffc081a2ffffff5c3d97ff2bffa6ffffffff51ff43a8a25eff4aff3cff52ffafffa9ffa1ff9bff5b95ffa0ff9fffffffffffff4ea09aff50ff45ff3243ff82ffa6ff3aff52ff2bff1bff46ff9fffc6ff44ffbbffbd81ff5bffa1ffffff40ffa0ffbdff2eff9c544dffc5ff65ffff43ff83ff4dff40ff48ff97ffa4ff74ffa6ff3affc6ff44ff5e49ffff5e79ff638dffffffff433a51ffa9ffa1ff4dff4fffff54ff4d49ff, 0xffffffb098ff84ffa2ffb5ffc5ff52ffcbffc2ff44ffff49ff43ff5eff9dff74ffa6ffff4966ffff43ff4948ffbaff52ff44ffffff51ff4f9d63ff5cffff494dffff313fffffffffffb04fa19dff9b84ffffa1]

private lemma ok0 : checkCert 0x3004c010000000000000000000000000 0xcc0b0000000000000000000000000000 8275 9 code0 = true := by
  decide +kernel

private def code1 : List ℕ := [0x9bffff5899ffd494ff36ff51ffff918eff45ff28ff81ff53ffb0ff83ff48ffffffffa18e37ff91ff49ff46ff34ffffff4391ff4947ff51ff55ff1aff9affff9d53ffff389890ff59ffacff8a57ffffffff9dff8fff50ff9785ff91a2ff99ff8dff9aff44ffff2bbcffbaff2affb8ffa1ffffffa291ff9aff63ffa3ff50ffbaffb0ff9dff9bff81ff4fff97ff26ffa1ff8eff5398ff24ff3effffffff91ff8f2a38ff4cff30ff55ff34ff5dff4fff45ff2dffa1ffa3ffdcffa4ff9dffceff44ffffffff513b38ff4cff9dff44ffa4ffa7ff57ff989fff9bff99ffff5bffa08dff24ffffffff4fff8f38ff9fff9998ffff8db0ffffff49388564ff5994ff56525e, 0xff9effbdff19ffa9ff34ffa5ffa1ff9fff9bff5854ffffff4f90ff99ffafff39ff47ff49ff91ffa5ffa2ff9dff83ff4cffffffff4244ff47ff9955ff4c48ff2dff24ffffff559dff9effa2ff2aff2bff24ff4cff63ffffffffff944fff83a7903effa385ff8fff97ff43ffffffffff99a8ff943e4fff47ff91ff83ff9bff44ffa2ff8538ff8dffffff97ff5340ff38ff42ffffffa749ff4fff4cff383eff1eff185bffffff85ff6949ff45ffffffffff4455b5ff97ff40ff49ff98b0ff4c48ff5dffc2588eff9affffff99ff9138ffffffffff9dff97b3ffff9aa9ff09ffbdff9fff98a2ffffffffff41ffa74f5bffb5ff3bff9fa291ffc7ff42ff55ff5854ff, 0x8fff3affacff06ffc3ffc8ff3fffffff3fa0a4ffccffffa0abff91ffffffff3e3dff3fff4bffa784ffffffaeffa29dffa494ffb0ff31ff43ff4dff20ffafffff3bffa28effb9ff4cff98ffffff948fa0ffadffccffffffff859eff9884abffff8fffa7a5ff9affff8f99ffb6ffffffffff3bb1a43fffa78dff91ffff94ff984268ff4fff86ffffffff8fffa7ff98a0ff91ffabff4d84ff42ff9dff43ff3cff4bff9cff4fff855052ffffffa08dff90ff3dffb2ffabff8aff24ffc4ff85805b63ffffff91ffffffffa14f8affa2ff49ff51ff9fffc4ff8138ff97ffffffc4ff97518fffb8ffb0ff9064ff58ffa4ffffffa1b5ff8fffa469ffffffffaa978fffba, 0xff85503effffffffa46899ffffffff42ff64a7ff9cff4f4aff56ffffff354fffa0ff995090ffffffffff9d8abbffafffb5ffa0ff99ffa25098ff19ff4effffffff50a79dff98ffa0ff4fffb1ffbdff26ff9eff9cffb2ffafff4eff4c84ffffff9d9085ffa3ff86ffffffff334fff46ffa2ff3dffa09dff9894ffffffa0ffb2508d4dffffffffafffa79dffa3ff91ff9b84ff3cffff4affa2ff33ff99ff3aff3eff2bff3fff0effb7ff3cff18ffac4cff41ff8dffffffff334cff3e3bff30ff51ff12ff3fff41ffacff90ffa7ffffff3eff41ff30ff514c8fffb7ff1864ff86ff4fffffff9dff9b90ff3042ff98ff268effadffffffffa2943bffffff3bff38a0, 0xff4aff9085ffffffff999cff40ff98ff904dffffffff39ff4a9fffa590ffffffffa4af9d8eff86ffffffffffffad9f9db04c94ff4e853bffffff40ff9d9050ff3fffffff9085ff3f4fff8d53ffa7ff3864ffffff9dff402dff3bffff90ff8fff4aff41ffffffffa2a0a78dff3bff3cff29ffa3ffffffa08d9cffacffff3c91ff3f50ff5dffffffffff4aff509eff9d8fff9035ff31ff41ff3bff51ff9868ff3dffff4e64ffffffff3d9c4eff8aff90ff4bff2bff59ffb0ffff9dff91ff9cff8a4cffbaff8dff94ffffffffff51a28f3846ff41ff4fffffffff919ba8ffc4ffb0ff8dff9cff4fff41ffffff4391ff8f98ffffffffffbaa7a89dff4fff9bffac90, 0x86ff54805b69ffffffa791ffffffff434d949dff4bffaaffabffffff50a0ffb78fffccffb8ff9bff98ff4fffffffffff9f94ffa485ff489dff5053ff51ff4effff915dff59ffffffa2a0ff91ff98ff3fff4dff42ffa5ff99ff4fffffff9da2ffb4ffa5ffa0ff9fff99ff4294ff83ffccffb6ff8dffffffffff39a2943dff45ff8dffb6ff50ff42ff48ffc6ff21ff9eff3affa0ff98ff9fff4dff84ff3f5968ff86ffffff9f85ff8d80ffffffffffff8450ffa491ff94ff8aff19ff9affa9ff434fff8f3fff31ff4effffff8eafff9fff39ff3cffcdff12ffa3ff33ff52ff43ff30ff2dff86ff94ffb5ff4eff83ff3bff84ffab4dffffffffa8ff94ff3eff8a4c, 0xff40ffc7ffbf8fffffffff9effa03bff85ffa3abffffa29dff56ffc7ff49ffffffffa0a29d94ff5dffbfffa1ff27ff4f84ff9cffffffff98995786ff59ff53ffffffffff41ff3da28f52ff9cff22ff27ff59ff3bff3eff9aff97ff998d54ffffffffff4b46ff85ff4f84ffffac3cff3dff8dffb6ffb4ff1effadff10ff56ffa04aff94ff9890ffffffff3b8eff90ff9cffabffa7ff4bff54ff464affffffa4ff988fff9cff4b52ff3cff53ff49ffffffffffff8e4997ff4aa7ff9cff53ff9890ff3bffafffa3ffbdff4cff54ff5243ff56ffffffffaf3c438dffadff8558ff4effff99ff90ffabff9cff56ff42ff4effc0ffff5694ffb2ffb8ff41ffa2ff98ff, 0xffffff3fff3052ffff9dff57ff46ffffff3b9dffa68effb4ffafffbfff27ff4fff40ffffffa4ff8f9d8aff5dff3fffffff494fa1ffb8ff8d84ffac4affff8e3cffffffffffa2ff8e8f3bff52ff3f4aff4bff40ff25ff41ff49ffffffffaaff9d3ba2ff8e3eff46ffff9743ff42ffffffff43a4ff94ffa8ff8fff998effb3ff35ff40ff41ff42ff3fff3eff9a8affffff42528dffadff3cff85ffffff3c94ff8fff41ffabffa4ff30ffa1ff85ff8dff4bff3fffff4042ff3effff8f57844cffffffff3fa04cff9dffabff5dff07ff99ff28ffacff46ff53ff59ff4fff9cffffff99ff9794ff8fff4c5756ffffffffffff98ffa23d52ff49ff3b68ff41ff85ff51, 0xff56ffffff444953ffa1ff5997ffff44ff8e8390ff54ffffffffffffffff909d3868ff4c664bff57ff3bff44ff51ff4aff83ff8effffffffffb4ff529d9f68a3ff3d49ff99ffffff4998ffa397ffb1ff5dff948fffffff49ffffffffffb0ff43ff374bff499dff834490ff52ffaeffafff3cff97ffa3ffb1ff5366ffffffff8349ff4aa78eff9e85ffffff3953ff4bff43ff80ffbbff8fffffffffff4c499cff4d43a7ff5dff83ff3b8d58ff33ff8affffff423dff3fffa7ff3aff2effc2ffa0ffacffa5ffa2ff8eff4fffffffa2ff8e9dff28ffa1ff8dffffffa19dff99ff8dffa2ff8f94ffff9da0ff3d38ffff97ffa4ff8d41ff86ffabffffff8eff98843e, 0x4dff99ff3dff9cff86ff53ff8eff54ffffff4cff8effa223ff97ff8fff3effa5ff9cff9fff2dff47ff99ff45ff8dff54ff5359ff43ffffffff8d4354ff8f5dff4eff83ffffffb7ff49ff9cb4ffff4f51ff45ff57ffa6ff24ff40ffc6ffbdff3bffffffa3bd68ff94ff5dffff53ffa399ff83ffffff4aff4dff9aff40ff48ffffffffff38ad44ff34ffb366ff57ff4a49ffffffff38ff4044ff68ff9a43ff56ff1fffbbffff494fff99ff25ff4aff59a7ff29ff3dffffffffff3bff9c49ff9aadffbcffb6ffa9ffb3ff98ffa166ffa7ff57ffffff44ff9cadffa8ffbc43ff4aab9dffffffff66ff4449ff4843ff9fff9cff31ff9aff35ff4fff8eff4aff5dff98, 0xa1ff58ff4749ffffffffab43ffa1984291ffff9cff3eff9fff41ff43ff9997ffff98ff50ffa1ff9f86ffb0ff85ffffffff973fff8542ff9dffff334dff2fffc6ff51ff45ffffabff3eff4d49ff20ff43ff53ffffffff9ba7ffa642ffffffffa71dff47ff2742ff9fff85ff37ff9ba8ffff4326ff34ff53ff02ff18ff9aff9cffffffffa7ff363fa98aff86ff4550ffffff43ff45ff8550ff47ffa4ff4d5890ffffffffffa89dff99ff424dff47ff91a3ff43ff3fffd3ffffff41a897ffc0ff2bff9cff83ff9bffff4534ff18ff51ffffff42ff539d858e556466ffffffbcff84ff98ffffffffffff44ff38ab2ba9ff974957ff40ff418fff81ff3cffa1ffacff, 0xc5ffc2ffb7ff32ffd0ff2cff83ff1cff44ff10ffaaff8effbdffa4ff48ff31ffa9ff45ff4790ffb1ff79ffffff9dff53ff4dff8effa7ff44ff45ff49b085ffffffff38499aff858fffffa18dffffb2ff9cff84ffffff9743ff49ff50ff848fff4eff19ff3bffa9ff9dff8554ffacff34ff42ff8aff91ffffffffa1a9ff47a7ffff4731ff10ff51ff29ff32ff35ff3dff23ff41ff49ff99ffff3dff489dff1affc5ffb1ff43ffffff3d48ff50ff4eff9c4dffffff9a362aff79ffffff9c58ff41ffffffffff9cff3ea243ff45ff48ff99ff9f54ff36ff47ffffffa6ff4ca7ff83ff99ffa1ff253fff41ff5850ffffff43509dffffffff4c3fff54ffa9abffa3ff, 0x9dffa7ff2bffa6ff43ff91ffaaff97ffc0ffffffffc0a9ff9dffb0a7ffabffaa9a9cffffffff3849ff91ff47ff909cff24ff9bff45ff43ffabff3bff81ff9fffaaffb6ff8fff3cffff49ff91ff909affffffffff1c9cff3c8ea1ffb6ff9fffa8ff9a4dff40ffffffff4938ff489fffff3843ffaaff30ff9bff97ff35ff99ff68ff3cffffff579bff4391ff40ff4dff535498ffff4dff46ff49ffabffffff495397ff59ff45ff47ffc0ff24ffd0ffc2ff2bff3bff3dff43ffffffff43ffb337ff34a4b6ffffffff39ff5397a4ffa78dffffff53ff364485ff3cffb18058ffffffffff9caf4dffa19dff99ff29ff83ff9bff97ffffffffa7ff9d49ff4350ff4dff, 0x34ff915055ac56ff39ffc690ff30ff44ffffffff459146ff9cff4d57ff4eff4c79ffffffffffff513b9fff4354ff9aa0ff99ffffffffffa39944a8ff24ff49ff34ffa4ffa5ff97ff59ff3cff9bffcc8effffa085ffffffffaba49991ffb6ffffff9bff24a4ff99ff97ffb0ffc68dffffff9a57ff56ffffffffb440ff37ff49b0ffffa138ff48ff4dffff43ff49a7ff83ff47ff45ff31ffbdffd4ffffffffb4ff299dff97b08eff1cffd0ffffffff4dff499dc4a6ffff49aaffffa891ffffa1ccff3444ff1aff59ffffffffff59ffb7ffa13797ff5546ff4dffc3ffffabffc1ffa191ff1effadffa7ffffff37caa8ffd0ff1dff49ff34a490ffffffffa9a1a4ff, 0x8a46ff98ffffff35ff3390ff36ffa0ffe1ff81ff27ff9dffbaffc7ff104dff52ff865057ffffffff4384abffff503fff9dff21ffa3ff83ff40ff48ff995455ffffffffff9b3f9aff84ffaaff99ff47ff83ff4bffb0ffac8affa2ff9cff97ffffffffff2d3854ff9149ff45ff51ff99ff86ff9cff8effff9bff91ffabffa8ff9fffa2ff9cff99ff9affff3e54ff1dff51ff83ff975557ff3dff53ff8d4cffffffffffa7bdffa2a4ff4dff9aff3aff38ff98ffffffa48fffa3ff4b54ffcfffff8fa8ff3fffffffa2ff513bff3fff26ff3a5259ffffff91a4ff9fffa8ff54ff56ff9955ffa1ff85ffffffff4d4950ffa8ffffff3bff915046ff31ff23ffffffffff, 0xff9bacff9a9046ffffffff99903f56ff41ff47ff49ff81ffb2ff4e34ff43ffffffa848ff56ff5097ffffffff34ff4d509083ffffffff40a7ff2eff49ff3fff4dff439085ff52ffa3ffffffa8a4ffa3ffffff90ff3f50ff3456ffb2ff36ffbaff97ff41ff4e91ff86ffffff4d90ff33ff9dff3dff53ff2bff43ffa3ffa8ff52ff2aff97ff86ff919cff30ffff43ff91ffa1ff33ff2bff42ff3dff9cff3eff23ff34ffff5046ff3aff52ffbbffa3ffffa185ffb2ff31ff53ff4bffb4ff51ffffffffffffffff2b35ab22ff9ba850ff3456ff1cff3a9084ffffffff48a8688effffffffffffa7bc9c34ff24ffffffff9bffa18491ff1cff20ffa8ff3eff45ff9aff, 0x9bff854e4dffffff91afff41ffbaff36ffb0ffb8ffabff90ff94ff51ff98ffffff368fffafff98ffb8ff41ffff4e913bffffff4a40ff3fff9cffa2ff30ff51ff41ff55ff53ff20ff68ff908e435bff39ffffff913fffffff5bff9b91ff4dffa3ff9fffff5b8dffb0ffb3ff2bffff9b90ff2d50ffc5ffb4ff51ffffff4191ff5bff8eff528f5d8464ffffff91acffa4ff54ff21ff51ff3fff97ffffff5449ff97ff91ff3affa1ff86ff8e57ffffac56ff85ff44ffffffffa1ff599d8eff8fff9fffabff98ffffff43abff5991ff40ff9bff3dff8584ffffffffffff46ff39a4b6975980ffffffff46a4ff9050ff56ff2eff4bff81ff49ffabffa1ff40ffffffff, 0x3fff9cffc8ffb8ff20ffbdffffffff43ff9c3e50ff9dffc7ffaaff2affc5ff23ffc4ff9fff94ff4aff2eff42ff18ff40ff4cff52ff68ffff34ff9848ff85ffffff49ff3fb2ff9d4fff2d91ffffffa3ff9d3dff498fff8154ff8dffffffff9b4aff9d90ff30ff98ff94ffffffa791ff98ff8eff4aff2bffff914fffc7ff85ffffff8f3894ff303fff40ff53ffffffff983f8fffaeff9cff9dff42ffabffc2ffb3ff8dffb8ffc7ff40ff3bff53ffffff1c3fff8fff9d94ff3054ffffff50ff919cff9bff98ff3bff9dff8fff4cff40ff36ffc7ff424effffffffa79dff94b4ff90ff9bffabff98ff50ffff90ff94ff9bffa151ff4fff26ff12ffb8ffffff508dff, 0x33ffacff55ff26ff8dffffffa79042ffffffa1ffa89dffff3ca4ff07ff55ffbaffc7ff86ffc8ff20ff85ff8dff9cff30ff90ffa7ff26ff58ff12ffff9dff9049ffb0ff984dffffffff4cff8f3fff42a8ff94ff32ff3dff53ff12ff26ff98ff40ff303e5b8effffff9049ff42ffffffffffff48a74991a1ff4dff9dff9fffff4d94ff51ffabff50a3ffff90ff8eff45ff5053ffffff8e4243ffffffffffffffc1a1ff4345a791ab3fffff90ff9dffa1ffb1ffbdff45ff36ffabffd3ffa3ffffffb0428eff94ff51ff2fff2bffbbff539bffffff9fffa94dff3fffb5ffffffff48a3a18eff41ff5181ffffff38ff43ff4dff53ffa19dffffffa89da2ff30ffffa8, 0xb1a1ffc0ffffffffffa199ffa898ffa4ff94ff9effa2a3ff43ffb5ffff9083ff9bffd4ff9cff52ffffffffffbd9b9eff81ff99ff43a93f4dffffffffffa49d48ff4dff9e83ff45ffb1ffb2ff52ff94ff53ffa2ffa385ffff4dffffffffa4ff81a1ff49a648ff8dffb0ffff4d2dff94ff1cffb2ff3dff43ffffffff43819d51ff97ff3bffffffffffa19cff98815138ff8fff36ffffffa4a1ff9d8558ffffffff4243ffa1ff98ff58ffa8a4ffffffffa29bffa3ff8dffa9a44dff99ff40ff3eff8f5dffffffffffffff3297683b4cff90ff40ff8fff8aff3f51ff35ff31ff91ff5dffffffff97ff8f3fff3b1dff40ff24ffb1ffa5ffa3ff9d4affffff91ff974a, 0xff3aff26ffff3fff5099ffff9e9fffc7ff10ff42ffff439dff83ff85ffffffff9cff9998a4ff9dff684fff39ffffff9cff9dff9a9958ff2dffffffffff433bff42ff50abffff3b99ff10ff9effa398ff4fff4aff44ffc1ff31ff30ff9fff585dffffff9dff99ff3bff9b91ff9fff9cff8694ff81ffffffffff99989e3dff94ffbbff85ff48ffffff983858ffa6ffffffffab41ff50ff9fff99985dff44ff2b8fffffff505d8d52ffffffffa44397ffa9ffd9ffb2ff40ff98ff94ff47ffb1ff99ff53ffffffff42ffb7a448ff49ffa8ffa2ffa7ff81ffa3ff52ffff4299ff9cffb2ffffff52ff429bff81ff98ff94ff24ff9eff4745ffffffffb283a7ff533fff, 0x9fffc5ff12ff2effa2ffffff9b4fff4255ff9aff3effa9ffffff4255ffa7ff5bff51ffab99ff2090ffbcff81ffaaff9eff4eff83ffffff4fff42ff9990ff94ffe1ff1effffffac99ff90ff4f5bff9eff83ff49ff53ff81ff9aff39ff4eff9cff518affffffffa4ff9d509bff3bffff425bff1effaaff9cff39ff3cff45ffb5ff51ff53ffff9958ffff4249ffc0ff43ffffff4fff33ff3bff43ff5b42ffffffffa19b55ff40ff49ff43ff20ff3dffffffa1375bff39ff514eff9aff12ffc4ff2eff53ffffff4fffa19bff49ffacffa7ffab48ff458affffa986ff38ffa2ff94ff5498ffa34dff8dffffffff4aff9c9bffa3a4ff43ff3effb9ffffff433f50ffd5, 0x3dff1dffd2ff98ff97ff5bffbcffb7ffa8a4ff06ff2cffffff57ff37ff5bff49ff97ff43ff3db0ffa094ffffffffff4649ffa3a8ffa0ff9e51ffbdff98ff3aff4aff34ff25ff40ffa9ffb7ff52ff55ffffa1ffa4ff98b1ff3181ffff4dff5bff5d8dffffffffff4fff3bffa85b574cffa3ff34ffb8ff90ff3cff98ff52ffff57ff5294ff31998e58ffffffa4ff9d9bffffff81ffa1ff9ba7ff33ff3dff86ff4fffb1ff53ffffa7ff9743ff373fff1affa3ffff4fff50ff2dff9eff43ff49ff3bffffffa43bff498fffb1ffceffa5ff9fff53ff8654ff39ffffff8f54ff5358ffffff5351ffa2ffffffffff42a7a8ff58ff48ff34a4ff3aff94ff44ff9cffabff, 0xff34ffb4ffa1ff44ff36ffffa7b0ff45ff47ff55ff1affaaffba90ff81ff99ff4cff54ffffffff999aa791ffafff9effffffffffab9154ffb4ffa49fff90c0ffccffa6ffffffff99a7a4ffffffff9d43a490ff51ff4bffafffccffbaffb0ff81b6ffffff5b9db1ffffffffa1943aff5498ffff51ff98ffbdffa7ff3aff40ff39ff94ffffff9fa4ff9491ffa1ffffff945185ff43ffffff3b9881ff44ffc1ffccffb0ff80ff4552ff3cffffffffffff37a1ff4b9d44ff46ff47ff3bff39ff3cff3dff79ff43ff5dff51ff45ff13ffffff9bff9d3cffa498ff85ff49904dff8dffffffff57a1ff9dff85b0ffa0ffa8ffff9dffa1ffffffffff3bb59b4dff85b0ff, 0xffbfff94ffa1ffa791ff52ff13ff55ff1dffb3ffa0ffa5ffffffff4c3bff49ff9dff91ff52ffcfa28fffb5ffffffffffffa738914fa2ff2eff42ff2d84ff9b54575bff83ff44ffffff90ff8e4dffffffff9741ff4affff9143ff25ffb4ffbaffa6ffafff2bff8aff4257ff40ff3cff3aff2cff8dff46ffffffffff4f4a57ff4dff8aff51ff2fffa69bff1bff41ffb1ff43ffa5ffa3ff94ffc7ff9eff3fffffffff904d468dffb4ffffff56468f84ffffffffa1ff9b57ff4084ff3c8e5bff83ffffffffff44a4ffb1349bffa3ff94ff2fff43ffffa4ff4aff84ff44ffffffffff943eff34ff45a291ff845457ffffffffff9bff57a134a48e555dffffff4aff38, 0x52ff55ff43ff41ffffffffffab8f3bff4f4aff4bff43ff4dff41ff55ffa5ffb8ffbaffc7ffb3b2ff30ffffff9ea5ff90ffa4ffa8ffa2ffacff528e84ffffff9d49ff42ff97ff8fffff42ff4152ff10ffa4ff9bff4bff3aff55ff4d94ff86ffffffff9a3babff97ff9dff94ffa5ff9bffb1ffbfffa6ffffffffffa5943b97ff9bffa0ff18ff9eff9d8eff55ffacff86ffffffa8abff9791ffffffff91ff94353e4fffffffff35ff94ff9d3effa0ff9bff258effffffffa8ffa6a2ff8eff3e3b8fffabffff97ffabff4f91ff5599ff80ffffffffa7ffa4ffa88e4aff4fff2bffc3ffffffa48e35ffb0ff80ff4bff9aff49ff558a4cffffffffffff38ff4c3ba297, 0xffc3ff9742ff8e91ffffffff423d3fff2dff41ff91ff4bffffffa0ffa7ff503fff30ffbbffff3eff464bff10ff25ff9effd8ff37ffa1ff3dff91a2ff86ff80ff8e8dff5552ffffff4aff909dffa2ff94ff8effafffa7ffffffff38943b26ff86ff98ffa1ffffffff1ca29050ffa3ffffffffffff994f8aff851eff2dffacffabff9b9dffff4a90ffa6ffc4ffbdffa3ffb2ff50ff86ff8dff46ff9842ff30ffffff9d90ff94ff8dff42ff1effff848effb8ff9affa0ff864bff554dffffff9e42ffffffb2ff9ea2ff424aff9aff1eff13ffbcff26ffa8ffb0ff55ff4dff2eff8eff52ffffffff3b9bff9dff914aff4bffffff4991ff9bff51ff8a4fff56ffff42, 0xb9ffc8ff86ffb6ffc0ffacffffffb3a2ff9dffa4ff3bffafff4affffa497ffb6ffc2ff86ff41ffacffb1ff85ff9143ff4fff3c4cff8dff268effffffff42afc4ffffff3d94ffa4ff37ff31ff3bff4cff3fffa5ff97ffb9ffa0ffffa4ffa09bffa6ff9dffffffffffa3ffa294ff9ec1ff3dff9d2bff54ffa484ffffa0ff98ff42ff4cffa7ff9dffab998fffa1ffacffffffffff519dff42a4ffbdffa7ffa5ffbaffa3ff94ff1d8f85ff80ffccff41ff86ffffffb8ffa2ff4bff3f84ff99ffa4ffffff94a2a0ffff30ccff86ffa7ff41ff98ffa1ffac8effb6ffffff303bff97ff4cff85ff46ffbdff59ff4fffffff9994ff98ffa6ffc6ff86ffb6ff30ff9eff43, 0x51ff24ff48ff38ff4cffb4ff84ff312bff4dff42ff54ffffffffafa4ff21ff3a42ff54ff9a23a352ffffffffff4b9d90ff8db0ffff3fbaff20ffffff982842ff3cffacff91ffffffffff2bc4ffa12842ff9bff90ff30ff4bffa2ff3fff8dff3a4affffff51ff9038ff5046ff41ffffff388fff98ff2eff8d54ffff42ff4694ffffffffabff9dffa2548fff90ff3fff4bffa3ff31ff49ff42ff4aff9eff38ffafffff46ff9dffafff3894ff40ff36ff56ff55ff41ffffffff56909dffff36ffa794ff3affb8ffd1ff23ff55ff50ff8affa385ffb6ffffa7ff429143ffffffffa2ff439dff9eff3fff9b84ff3cffffffffffb1ffa89d8a94ff97ff91ff32ffdcff, 0x94ff42ff86ff81ff494dff54ffa3ff97ffff548fff38ff2bffafff8dff91ff4cffffffffff49ff342eaca6ffceff3aff3cffbaffb0ff38ffffffffffb33eff46ff91a8a2ff4dff3affffffff813a48ff4bff4955ff8a4c8effffff91ff9bff2bff9dff4b48ff56ff37ff22ffffffff9050373fffb2ff94ff5484ff39ff57ffffff9dff919affafff86ff8dff98ff8eff42ff3aff45ff79ffff79ff9d4dff84ff54ffffffffbd8fa2ff8eff4dffff8f45ffff9939ffadff42ff80ffacff84b3ff3fffffff91ff9fa4ff94ff99ff54ff3fffa0ffffffa4a28eff97ffb0ff4dff81ffffffff91ff979effbdff9affafa48dffffff9455ff9184ff809bffffffff3d, 0xffffff9dffffffffffac5090ff9dff46ff3affc4ffa6ff3e3455ff51ff45ffc7ffa5ff2dffa8ff]

private lemma ok1 : checkCert 0x42006c000000000000000000000000000 0xdc090000000000000000000000000000 7719 10 code1 = true := by
  decide +kernel

end G14Leaf_H2_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H2_R1.H4 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact G14Leaf_H2_H4.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H2_H4.ok0
  · exact G14Leaf_H2_H4.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H2_H4.ok1
