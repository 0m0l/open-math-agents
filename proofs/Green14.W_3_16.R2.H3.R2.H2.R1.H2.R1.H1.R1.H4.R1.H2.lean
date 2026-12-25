import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1

-- Credit: @GusEllerm

namespace G14Leaf_H1_H4_H2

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

private def code0 : List ℕ := [0xffff9d3bff58ff549affc1ffb6ff80ffbeffb0ffccff8aff3aff4eff50ffa9ffffffffa8ac8fff9dffabffd7ffbcff79ffa0ffa3ff5044ff48ffffff989dff965cff8429ff9bffffffffff4ba99d40ffa0ffffffff5896ff98ff8fff50b49aff48ff42ff54ff84ffa3ff9234ffffff989dff8fff9affff3dff4250ff45ff27ffff92ff9e38ff80ff1fff22ff58ff4effa9ffffff98ff92ff51ffab9d5cff66ffff9684b8afff9cff95ffffff29abff37ff38ff51ffffffff9a3e29ff2aff1fff51ff3896ff43ff08ff4bff9bffffff4b58ff40ff46ff2aff45ff84ff48ff5434ff33ffffffff402cff84ff3448ff5442ffffff9b9aff8aff42ff9d502b894f5d, 0xffff3dff48b54e25ffacff38d59cffffff46a4ffa9a2ffffffffffb8b1ff95b5ffbeffacff4748ff5aff54ffa3ff51ffffffc2ffd0a1ff959bff1c92ffffa3ff40ff9b96ffffffffff4244ff3aff5abeffb4ff4eff3837ff1cffffa8ffb495ff6aff2bffaeff54ffa9ff51ff9eff96ff9b909d84ffffffffff3e1e3b5cff12ff9effb8ff45ff46ffff6a48ff43ff66ff80ff4eff8affa5ff9bff4dff08ff3aff24ff54ffffffff9d9a3aff5cff40ff8aff96ffb2ffb8ff46ffffffff8aa59a54ff87ffbeff66ff80ff4834ffffffffff9a79983450ff84ffffff3858ffa8ffbcffabffcaff24ffa9ffb4ffffff96ff929d5cff3aff8aff50ff84ffffff9d98ff, 0xff4095ff4bffffffff43ffa2a996ff57ffcaffacff9bffa5ff51ff3bffffffffafffa4ff3796b5ffff969aff66ffbaffc4ff8aff47ffabffffa440ff58ffacffffffffa49ba157ffffff9baaff433b9787ff46ffa6ff7980ffffffffff69ac9eff9b8fff90ffffffff69a495ff9bff2cff47ff50a3ffffffffb1ff9bffa2ff9effa58fa4ffc0ffb3ffb8ffa9ffc7ff6aafff3effffff6ab5ff9bffffffffafb546ff3bff3dff9bffa9b1ffe7ffff40ff4eff44ff50b4ff54ffe4ffff46a5ffffff37a8ffa6ffffff4669b1ff6aff54ffd4ff3aff4e47ffffffa6ff4eff47ff4048ffb4ff25ff46ff38ffa9ff69ffa1ffff3895ffd7ff54ff66ff579effffffff, 0x34ffff5cff44c797ffff44ff48ff57ff42ff5082ff45ffb0ffffffff57909bffb8ffaeffcaff92ffbeff51ff9ea037ffabffff97ff8fff3eff9dff9bffffabff9dff8f5affa2ff25ff43ff95ff57ffffffb1ff9bffaf50ff8fffa8ff57ff32ff82ff9544ffb2ff2cffffffff9b3ea1ff9dff8fffffa998ff95ff43ff0fff9eff5754ffffffff8f50ff54afff9dff97ff95ff219cff519affffffff9b97ff8fffccffc0ff87ffa5ffa1ff92ff335cff34ff3dff47ff95ff24ff9affb0ff66ffffffff9dff9aff35983450ff3aff43ff38ff4eff48ff42408affffa2ffffff4440ffbaff57ff37ffffffa1579a97ffb0ffc0ff69ffaeffffffff48ff443757ff42, 0xb2ffb7ffdcffaeff40ff5aff9b9affffff4042ffb4ff57ff5cff51ff38ff3e97ff46ff50ff399587ffffffa4ff9d97ff51ff57ff42ffff42beff3dff15ff4bffbcffffff4834ff5cff3eff46ff42ff54ff3bffffffff4298ffa4979bff4ba3ffffff44ff299dff9bacffffffffff3e34b4ff54589a90ffffffff9eff8f97b8ffaeffffff9b9dffa8ffaaff6990ffffffffa8a1ff9effc7ffaaff8f57a9ff45ff33ff51ff66ff5affffffff57ae9bffafffb8ff35ff19ffa5ffb2ffa9ffb3a0ffb0ffffff4e44ff5cff3eff42ff48ffa2ff3affb2ffb8ff51ffffffffa238b5ffaf9cffffff38ff4457ff9dffaeff3eff51ff26ff50ff3dff42ffd0ffafffb8ff, 0xff58ffcdffff9b50ff5cff51ff37ff38ffffff3843ff42ffb8ff48ffa45797ffffff98ffaeffa4acffbbffa1ff43ffc1ff34ff50ffff98c7ff51ffffffff3b9c8fff50ff9bff4dffa4ff54ff97ffaeffcfff66ff98ff92ff5aff519a79ffffffffffff54ac9743ff4eff9b42ffc7ffbcffbaff13ff1cffbeffb5ff9cff9affb4ffa3ffff42ff9b50ff6aff38ffb3ff5cff8fa5ffffffffff40433496ffa2ffacff9cffb3ffffffff9caaffbcffb6979bffafffa5ff50ffbbffffffff4eff439aa4ffd8ffc7ff38ff1bffb3ffbbffaaffbcff54ff25ffdaffb9ff57ffffff325482ff46ff50ffc4ff42ffcaff5cffa5ff9b8fa9ffffffff579cffa4ffa8ff69ff, 0x5cff33ff3da2ff98ffffff9dffa4ff50ffa5ff47ff3affabc3ffcaffd8ff95ffceff32ff3effb4ffffff339e5cff4440ff58ffffffffffb8ac1effbaffc2afffc7ffb3ffbdffffff9bffa8ffb1a49dffffffc7a495ff4537ff54ffffffff44b497ffa9ff45ff4bff9dffa2ff32ffa1ff95ffacff549affffffffaca8ffa4b1ffa5ffffffffa5a343ffb1ff3bff9aff58ffc497ffc0ffffffa3ff9ab1ffacffa59bffffffff43a3a4ff5795ffff9bffa5ff97ffabff5c9d92ffffffffc2ffb5b4ffca8fff92ff98ffcfff57ffb3ff51ffa3ff47ff50ff9bffbcffffffff53afff9bff57ff5cffc192ffa282ffb6ffffffacffa442ff46ffb4ff3effffffb6a496, 0xffffffffbc9babff47ff48ffa1ffa4ff69ff51ffad90ffa7ff93ffffff54ff4eabff9eff47ffadffaaffa7ffceffff4e98ff93ff35ffa1ffff9aff4eb2ff40ffff4051ff66ff698affffff56ffbaa8ffa4ff98ffa7ffafffacff79ff388fa9ffffffff9891ffa3ff40ff9cff3eabff37ffdbffffff4eff4253ff41ff54ff28ffbfff2bffa0ffa3ff56ff11ffd9ff44ffff9235ff58ff38ff80ffa157ffffffff4eff545331ff80ffa1ff2bff69ff33ffcbff41ffa0ff5cffa3ffff6990ffc1ff9eff75ff6aff9bffa7ff51ffa6a4ffffa1ff4eff5cff44ff46ff58ff57ff54ffffffb89cff54ffb591ffff9c9affa8ff388f959743ffffffffff42449bff9eff, 0xff4effab9887ffa6ffc3ff66ff58ff56ff46ff51ff48ffb7ff4dffa3ffa2ff47ffacff79ffffffffff9a8298ff803bffff42ff47ff98ff82ffa8ff58ff3857ff56ff4891ffb1ffffffaeb193ff69ffa5ffffffffb480aa96ffffffffffbbaaad98ffb5ff80ffc5a4ffffa7ffff54ff4effab98ff38ff56ffd3ffc5ff47ff51ffa6ff79ffacff96ffa490ffffff8aa5ffa8ff90ffb1ffff549aff79ffacffa48fc7ff9cffa1ffff98ffabffffffffa44e35ff47ffadffb6ff91ff40ff38ffc7ff2cff3eff46ff58ff54ffffffffff4ea49aff91a2ffa3ff40ff3eff51ff2cff5cff46ff42ff54ff1dffaca1ffabffffff579aff96ffa1ffb69b87ff75ffb1ffcb, 0xffaaffb2ffa8ffacffa496ff3effa5ffff58ff8fffffffaca2abffb5ffffffa298aaffcfffa5ffaeff2affbcff44ff3a91ffffffffffab542bffa434ffa2ff4e9affffffffaa9bacffffb434ff44ffff54a4ffffffffa2a48fff4eff549affc4ffbcffffffa3ffa7ffacad9cffcfffbbff46ff5cff51a9ffffffffba98abff96ffff9ca9ffff54ffc59aff93ff9effa6ffffffffff549a963ea7ff44ff90ffffffac56ff54ff91ff9aff4effc38f89ffa0ffffa78079ffffffaa8affffffffa4acffb6ffb5ff80ff9b87ff90ffffa08affc5adff35ffa2ffc3ff41ffffffa8ff8a92ff80ff9aff93b1ffffffff5442ff80aa91ffffffaeff4154ff5cffa8ffff, 0xffc2ffa8ff9bffff54a0ff4effffff54ffa9aaffa1ff93ff35ff98ffff5445ffff232bff11ff27ffffaba0ff381fff3bff19ff58ffffff56ff8aff44ff58ff34ff84ff82ff54a1ffaaff41ff66ffa0ff93ff0dffd1ff98ffffffff9258adffa3ffa9ff98ff82ff84ffffff543534ff423bff53ffffff9ea3ffabff80ff98ffa1ffbd274757ffffff84ff5446ffff4eff9cff54ffb5ff3436ffa6ff66ff44ff38ff9affffffff84ffacaaa2ff98ff9eff9aff54ff9bff9cffffffffffa24656ff5445ff3bffc7ffd9ff751fff66ffffa2a1ff37ffb5afffffffff5838ff1147ff45ff13578f91ffffffff54aeadffa1ff45ff13ffa2ff51ff58ffffff3bff58ad, 0xff46ffffffff46984d97875379ffffffffffffffb5d79523ffbfff1f57ffc7ffadffa2ff33ff51ff2fffafff3bff4782ffffff9ba1ff51ff47ffffffffb434a19affbcff2fffc7ffa587ff93ffffab89ffffffffff4eff543d98ff3effaa87ff28ff2dff5cff38ffff56ff54ff80ff4effacffffffff8798a2ff54ff9bffa1afff3e42ff90ff4dffffffff5498ff923b47ffffffffff4eff543d98ffaa8741ffa0ff33ffffff9a87ffffffff87aaff4742ffff4ea2ffa5ff41ffceffd6ffa8ff9affacff9eff89ff98a9ff33ff90ff4dff37ffffffff569aff929cff44ff5cff54ffa658ffff47a096ffffffff84a9ff53ff45ff3834ff9cffacff44ff27ff80, 0xff40ffa8ffa4ff50ffccffffff5cffb8a9ff3489ffff4446ffb2ffaaffa2ff56ff588fffa1ff9cffffffa492ff8dffff5896ff13ffffff8f409affb6ff3dffffffffffff9bac4089ffa496a987ffffffffffff3e9dc7378dffbeffacff9a804bffa7ffffffff4da3ff97ffa92bff19ff1fff37ff1bff91ff54ff3dff36ffffffa3a9a7ffbbff2fff44ff46ffffffff38589692ff39ffffa9ff9a8fffffffa796ff92ff98ffacff97ff9aa4ffffff9aff3450ff27ff2cff44ffffffff56a234ff44ff54ffff5492ffa5ff4bff37ff3e46ff51ff48ff5affffff9234ff44ff50ff8f588dffffffa43bff428047ffffffffff4e98ffaf91ffa7ff9bff92ffa4ffb2, 0xff9eb9ffadc798ffbcffafff48ffa3ff96ff3effa0ff44ff4eff54ffffa49affc5ffabff58ffffffffffac4da498ff9affafffab87ffffff96ffab4d91ff1bffffa493ffffad92ffffa480ff9cffa997ffffffffff4e3798c7ffa3ff9a90ffff4eff54ff32ff2eff37ff50ffaaff96ff92ff13ff9affffffffaf379cff96ff90ff98ff46ffff44ff42ff4eff4654ffb4ff97ffff9a40ff34ff3aff92ffffff925458ffaaff9effa8ffffff4eff4240ff3aff58ff9c503d8fffffff4034ff42ff3affffffff9a9db3ff42ff50ffffff3ba4ff9dffa2ffadffa8ffa3ff07ffa0ff2fafff45ffffff98afff9aff9689ffffff463490ffb2ffacff9237ffaaff2dff, 0xff4eff8724ff46a4ffffffffff9ba4ff44ff41ff96ffb1ff549dffc58dffff50ff448affacff87c73bff69ffffffffa4b59dffadff80ffb8ff1fffb6ffa2ff48ff91ff41ff1bffacff87ffffff8a9d53ff27ff36ff2b31ff9cffffffffff508f9aff91ff40ff51ff87ff80ffffffa8448a3ba9ffa1ffffffffff50448a40ff90ff91ff8795973dffff4eff96ff98ffa4ff5cff46ffffff9a4450ffff3eff4680ffc5ffabffa9ffb2ff34ffaaff9cff92ff54ff58ffffabff92ffa4ff8dffffff925896ffb6ffffffffff424dff4eff3dab98ffff5896ff25ffffff4d5892ffb5ff4491ffffffff44ff4e3dff516a9affffff58ff40ff9a89a987ffffffffffae, 0xffffffffadc4ff589dafff364effffff8944ff9c50ffffff845075ff92ff1effffff89ff9b54ffffffff9845af4eff38ffa0ff75ff402fffffff46ff9b54ffffffffab54ff5089ff82ff8aff9cff4effa2afffffffb89c368fffffffff9a50ff54ff4e8987ffffffff9dad54ff87ffffff50ff3bff925436ffacff2fff24ff58ff34ffffffc79d41ff8dff4447ff95ffff50ffffffffffffffa29b84469d37ff45ff4effa6ff19ff75ff96afff90ffffffff4e509d41ff66ffcdffff5087ffa0ff31ff475391ffffff918dff8affffffffff8a9dff8f5044ffacff4eff87ff25ffffff4428ff4154ff42ff48ffffffffff9b549db5ffacff87ff91ff7546ffff, 0x82ffffff448dff9246ff36ff90ffff4bff50ff46ff4eff82ff92ff4458ffffffff8dff98afffa2ff844effaaff92ff38ffa6ff902fff9cffffffffff25ff6a46ffb284a4ffff9bff4b90ff9affb3ffffa88aff9cffffa858ffffffa844ffffffff444effaf6aff46a4ff1cff92ffffffff92afa454ff388dffa9ffff8dff90ffff844eff36ff38ff92ff8affa8ff9cff58d38f3bff95ffffffffa19b84ff8aff50ff4effff2cff2590ffa2ff96ffffffa7ff989b2fffc5ffcdffa6ff9cff3153ffffffffff6940a4ffb8c7ff9aff15ffacff37ff58ff11ff38ffcdffa1ffa2ffffffffa450ff4eff583bff9affcdffa7ff2bff548dffabffbbffadff4147ffff, 0xffffaa9787ff8496ff8d4dff45ff2cffbcffffff469bff9e50ffffffffffa1afff849dff93ff8046ff8aff87ffa0ff33ff41ff97ff96ffffffffafa1846aff9c53ff8fffff3eff50ff36ff46ff4eff6aff8fff56ff58ffffff8739ff9341ff5347ffffffff48adff979cff2cffffffff9c9a50ff4eff5cff9558ffcaff56573791ffabff89ff4bffffff4eff1fff278fff8dff9cffffac58ff48ffffff408f50ff2bff36ffd3ffa4ff35ff56ff46ffff34ff50ffff3eff34ff50ff8d27ff1cff92ff8aff5aff30ffa7ff9cff3537ff41ff51ff42ffffffb3ff8dffa4ff515affffff5a8d50ff38ff69ffd7ff14ffb5ff4eff42ff84ff92ffaaff8affff3e44ff, 0x8d40ff46ff48ff44ff93ff80ff87ffa2ffacffb6ff5cff51ff47a4ffffff479aff9dffac8fffffffff4050ff90a4ffff985cffff982cff3affacffffff98ad87ff38ff44ffffffffff3450ff9d408affffae87ffa2ffa6ff9653ffffff98ff4e58ff48ff5057ffffffffff48408da4ff8aff44ff9aff32ff5aff51ff2cffac47ffffffb89dffb1ffa48fc7ffa1ff9cffffffffa19d90ff8aff50ff87ff41ffffff9c48ff58ff50ff42ff4457ffd7ff3e95ffffff4dff5387ffffffff584dff538796ff95ff9bff90ff8aff5cff75ffbbff38ff45ff36ff9dff8fffffffffff8f9c97ff8d48ffffff3aff3845ff4eff23ff2cff8f58ff1aff1fff5057ffffffff, 0x41ff93ff96ffac35975cffffffff98ff9c97ff96ffabff1fff51ff3987ffffff3866ff4fff3aff41ffc4ffffff44ff413654ff2affff8f39ff5cff51ffffffff5453ff9c97ffb0ffa8ff9bff4fffff9a51ffd7ffbdff17ffa7ff3aff8fff3987ffff918095ffafff4bff93ff83ffffff9587ffa0ff93ff91ff4cff92ffff9082ffff36ff93ff91bcff34ffff3aff91ff828fffff8f3bff2dff54ffaaffffff4c8fff544aff98ffffff95ff932aff4a50ff53ff5cff514558ffffffffa0aaff97ffa1ff37ff25ff1aff49ff9bff9cff51ff4790ff8f75ff484357ffff9aff5cffacffffff44ffb59bffb8ffadffc2ff80ff90ffac9dffff8dff9096ffffffff98, 0xff98ffa091adffffff4cff5031ff4147ffffffa487ff41ff28ffa1ffacff80ff56ff34ff3aff44ff9bffffff50ff4a9aff4cff54ff24ffa3ff3aff9effa1ff44ff38ffa0ffa6ff9bff8095ffffff87ff2321b597ffffff98ff9587ffffff95a98fffff429bff39ff83ff2dff41ffffffffff9c8a45ff35bfff23ff8fffffffff9bff8f1095ffffff2d8aadff98ff93ff83ffffff428aff82ff3bff8f45a9ff53ffffff41ff908aff56ff98ff9eff443491ffffff98ff42ffa1ffa3ff1d51ff27ff9cff54ff91ff8fffffffff4effaaff91958aff9c2dff93ff44ffacffff2e41ffabff23ff96ffffff4eff9195ff56ff87ffff9c2dff38ff4fffafffa6ff98ff, 0xff9effabff978fffff84ff9b95ff80ffffffffffb135ff419a95ffffff9cff98ffab974dff4bff13ff39ffaf87ffffff373aff3fff3cff54ff44ff4bff458a664fffffffffff879aff918affb6ff9ca9ffafff3bffa3ffa0ffffffffa09180ff9cff56ff8fffffffffff32ffa956ff3aff8029ffab91ffa32bffffffa98f4fff3b45ffffff4c91ff562dff41ff9bffffff3841ffc3ff8fff87ff9bffffff9ca2ffa1ff45ff98ffaeffaaffffffffc6b09cff8fffa8ff84a9ffbdff41ff80ff9effa6ff9b91ffffffff45ff41ab92ff98ffb4ffa8ffa2ff9aff9bff80a3ff93ffa095ffffffffff3aff804534ffffffff9e5045ffab2bff93ffa3ff11ff9bff22, 0xff429590ff13ffffff494b83ff1fff99ff25ffabff41ffffa1ff4b92ff4dff50ff51845affffffff9cff3cff44ff499d8fff90ffffffa844ff4bffaaff41ff83ffaeff6affffffffaa90ff95b5ff41ff4cff4497ffff9ba9ffabffff4449ff54ffb08affbdff96ffff8affaeff6aff51ff2fffa9ff9cff9bff41ffffffa1ffcab595ff8387ff45ffffffffff8a26ff353c45ff41ffffffffffff8f454bff39ff25ac38ffffff8fff39ff8a45ff354cff4132ff3fffaaff54ffffffffffab9e8f38ff54ff99ff3fff97ff41ff87ff9056ffff92ff90ff384d825cffffff9bff974dffffab9dffa0ff1aff45ff9effffffff9da2ff9cc1ff35ffd7ff3bffccff98, 0x973cffb7ff39ff4bff98ffffff3995ff458fffc4ffc7ffaaff41ff51ff54ff49ffffffffffffff3a45a1ff8f384b90ffff9c9dff21ff25ff19ff50ffb1ffc9ff0fffabffaaff97ffffa941ffb6ffb0ff54ff39ff3bff9bff5183ff96ff80ffffffa945ff31ff4cff3bff1cff51ff25ff4aff4effa3ff4dff54ff3987ffff1aff3b92ffffffff34ff904b9affa0ffff90ff97ff8fff3b92ff4aff51ff2cff58ff50ff9bffffff424dff95ff9affffa94bff4887ff4effff9a80ff9effb7ffffffffb49effaeb5ff98ffff98ff9bff95ffcaffa1ffabff8f9aff92ffaaffff51ff389dffd4ff50ff3affff3a34ff21ff428affffffffff489e37ff494bff42ffff, 0xff98ff9095ff5634ff9cffffffff429841ff2cff8dff83ffaaffce6aff4eff195cffff9bffafffffff9247ffaaff45ffa1ff9cff95ffff958fff4dbfffd1ffffffff9a80ff953c1aff37ffff41ff95ff4e5c5891ff3fffffffffff2dff4144ff589582ffffffffab952fff35ffa1ffff95bfffafff84ff5aff2cff48ff9cff9b91ffa0ff96ff4bff75ff47ffffffff4591ff9b56ff9cff58ff48ff41ff47ff84ff9d83ffffffffffae9b2baaffa1ffffffffb09ca1ffaaff5a3affa8ff19ff98ff47ff83ffffffc79541ffbcff2cff488affffff3fff3656ff9dff2effb1ff35ff98ff8affffff98ffa89195ff1dffa6ffff9d48ff9bff96ff588fa949ffffff, 0xffffff6a8aff90c741ffff84ff8a9b95ffffff9bff41ff90ff45ff98ff51ff1effa1ff5695ff3affffffffb242ff669d84ff4bff9cff4eff48ffbcff75ffb1ffffffff9daa92ffb1ffa183ff47ff80ffffff41ffc59eff2cffa7ff80ff92ff95ffc4ff58ff9bff48ff3cff42ffabff96ff9dffffffffff9da74bff9bbdff3affa4ff2cff5affff4556ff25ff48ff4dff5cffffffff96d7a795ffaba1ffffff9258ff34478da3ffffff8aa1ffa3ff80ff9aff8fff42ff9bffacffffffff956aff344284ff98ffa0ffffff95ffaaff47ffa1ff8fff84bbffa6ff41ff25ff9bff19ffffff9254ff4cff8aff9cff9aff95ffaaa0ff98ff8266ffffffffffff9b428a, 0xffac2dff19ff34ff42ff9bffa66637ff484cffab91ffffffff47ff9c3a8fff9bff41ff80ff48ff96ff98ff90ffffffff3a92aaff56ff48ff90ff96ff84ff80ffffffffff278d80b4ff9effb1ff5647c7ff35ffa1ff51ffffffffa1568fff90ff5cff2cff8dffffff47b141ffa6ff51ffff4b48ffffff5c9858ffffff5aa7ff41ffa1ff6affc5ff9680bdffffff42ff2b2cff80ff56ffdfff3aff38ffa0ff48ffff9eff51b5ff96ffd9ffffffffff988aab2dc7ffffffffff38a12bd7ff2effb0ff96ffb4ff10ff48ff3aff98ff31ffa6ffa0ff58ff8037ff1fffffff51ffa78aff84ff9effb2ff58ffff39ffbdff56ff828fff53ff25ffb0ff48ff96ffa0cdff, 0xffffff83ad45ff2dd5ffc7ff9bff923bffa8ff96ff4dff34ff66ff39ffffffad45ff8dffaeffa3ff9093ffffff414dff4e5cffff9d1a3758ff8aff9eff56ffffffff82a33affffffff3b988dffacff4dffa1ff45ffa987ff75ffffffa1ff9cff2cff476aff9a80ffffffff54ff9ca94595ffffff45ff42ff3a9cff98ffffffa9ffa88a95ff34ffa0ff8dffff9cffacffa987ff5066ff32ffffff42ff35ff38ff36ff4effa6ff2e9cff825cffffffff9dff453b9cff39ffff9affa3ff9c93ff82ffa8ff75ff4dff95ffffffa12dff4eff44ff92ff38ffff45ff42ff4eacff34ff9dff9bffa6ffc2ff75ffff322cffb7ff935cff9eff56ffffffa045ffff87ff9c, 0xff2cff504144ff8fff3c58ff8affffffffff3b8dff4d87ffa3ff75ff9d98ff50ff35ffff9bff872cffa6ff44ff80ffa1ffffff98ff87ff4eff8f42ff38ff3aff4affa0ff80ff2cff3fff44ff9bff5095ff484cff56ffffffa0ff98acffffffa1ff83ff90ff4145ff95ff2bff97ff98ff3bff8dffa3ff0cff92ff22ff82ff75ff36ff34ff5cff54ffffff2e3bff5c4dffa6ff9bff9dff8fff38ffffff979cff54ff23ff384eff1affffff3845ff2dffffffff9238ff3aadff25ff979cffff38ff3a4dffa8ffc7ffa2ff82ff75ff8dff54ff3447ffffff2a80ff54ff95ff41ff36ff45ffff95ff4134ff9bff5aff14ff3a4affffff9c95ff45ffffff808dff45ff, 0xff43ffa6ff90ff44ffacffc5ffa2ff93ff56ff9cff83ffa1a4ff33ffff754fff9eff99ffcdff58ffffff4342ffa9ff54ff4fff9cff8d9697ffb3ff89ffffffff6a90ff8a95ff89ff3bff83ff8dffffffffa6ffb898ffa4c7ff95ffa1ffb5ffacff90ff9fff9cff56ff83ff3e97ffb3ffffff3cff39ff2f9bff95ffc5ffa4ff83ffffffffffffc7409897ff83ffa2ff92ff9b8a3bff99ff96ff414f9dffffffffffff9d3e49ff97ff4098ff9eff923bffffff90ff98ff9549ff9d89ffacffaaffc1ffffa9ff2effb6ff4287ff53795c51ffffffff8d9348ff3cffacff2cffffff90ff87ff959cff34ffff41ff344aff2aff14ff96ff82ff92ff5cff38ffa1ffff, 0xff49ff43ffffff54ff92afffb7ff9fffb4ff5aff8798ff08ff56ffa7ffffffff2aff3e1e4fff5affc3b389ffffff5a4fff43ff4bff37ff92ff9a90ff93ffffffff49ff473bff45ffc0ff44b4ff6aff98ff56ff25ff1cffa2ff92ffd2ff37ff93ffb3ff958d96ffffff8d79ff97ff83ff41ff87ffffffff4d97ff39ff9587ffffffa3ff9a87ff37ff33ff08ff29ffa7899cffffff372a2cffff871effc0ff4bffffffff96432aff2e44ffff3b4cff56ff46ff36ffff9dff3982ffff375a5058ffffffffff429043a3ffb9ff35ff9effa2ff3effafff8aff8dff3bff41ff87ffffffff90a3954fff2aff99ffffffff4137ff408aff93ffacff82ffff95ff87ff8d, 0x4fff53ff4bff50ff3eff4aff1fff9054ff4effadff47ff9384ffffff283effffff9790ff893dffb4ff0aff9fffaaff3cff39ff4dffa2ff47ff79ff80ffffff4780ff79ffa38dff93ffffff3795ff56ff9cff80ff89ff4bffffffff9889ac79ffaa2dffffffffff984fff4bff9ca0ff9289ff82ffffa7ff478dff80ff39ff53ffffff9bff893eff56ffaaff54ff2effb8ff4eff36ff5affa1ff3bff47ffa2ffffff389cffaaff9b83ff80ffffff803b8d9dff43ffffff9a9cff92ff9fffb8ffbcff82ffa1ff47ffa2b249ff87ffffff9b97ffa3ff45ff80ffa1ffffffff4fa1ffa79cff9bffac9aff4effff4598ffb3ffff9c95ff39ffffffffff9c9ace4fff79, 0x6affb3ffbcff45ff69ffadff26ffffffff3f793d42ffff4f3cffb6ff8089ffffffffff3c4f96ff40ff984287ff4eacff95ff30ff93ff8dffffff3bff89ff9640ff49ff3fff3effffff4fff259dff47ffb3ff17ff50ff33ff2f8affffff95ff8979ff3b93ffacb4ff4dffff3bff3cff3fff45ff95ffb2ff89ff50ff53ffffff3f9ba0ff4bffffff95ff3fff4a49ff50ff4bff3b3dff17ff22ff4dff41ff87ff3eff97ffffffffff3fa63eff87ff9bff9096ff4bff83ff3dff28ff47ff49ffffffa3ff47ff3e2542ff564f54ffffffff9eff428dff9249ff4fff80ff93ff87ff30a4ffffffffa192b2ffa8ff90ffff4fff92ff904bffaaff1cff3cff9fffffff92, 0x97ff90ffc2ffa1ffbeffbfffc0ff58ff33ffa6ffb2ff39ffb0ffafffffffff95ab98ff90ff3c91ffacffb3ff3bffffffff954243ffff95ff91ff1fff3cff33ff4149ff17ffb3ff3b54ffffabff9f45ff99ffffffffff399d4992ff8a4f82ff4bffffffff4fa197ffffab91ffff4f9dff40ff4bff75ff9283ff96ffffff43ff4eb5ff96ff40ffacffa5ffff2eff4154ffb1ff8aff99ff58ffffffff4c98ffa1ff4eff56ff41ffaaff54ff96ff584391ffb3ff6aff5affffffff5a96ff3b974fffa7ff4b87ffffffffff439842ffa4ff5a4dff45795c53ff8dffffffffffff4f3e49ff97b28aff90ffffffffff3e3dffa0a8ffb2ff9bffb1ff0cff10ff2effbeff, 0x9d93ff75ffffff454990ffffffff9598ffb0c4ffbcff9affffff9d3990ffb8ffa0ffffffffa09d66ff9892ff6aff4affffffff9f914945ffb2ffffffffff9d95494654ffff41ff56ff904bffff465082ffffffffff54ff9caf9dff49ffb99180ff79ff96ffffff3dff919affa8ffa2ff9cff3cff2dff69ff39ffffffff549a974fffb9ffff9879ffb3ff9fffffffffff9a986697ff91ff3aff45ffff4339ff0fff46ff79ff5a50ff25ffffffffff4d9891ff9754ff69ff50ff43ff5696ffa7ff4b8758ffffffffff41989549ff4cff4effaaff93ffff9cff43ff95ffcaff31ff4fffab97ffb0ff45ffffaeffa8ff9cff4cffaaff41ff97ff4e91ffffffff9892, 0x3dffffffffff3bacff25ff964fffa4ff2fffadffff98ffa4953dff48ff4eff27ff30ff6affff34a5ff47ffd1ffff9531ff9fff69ffffffff983425ff37ffacff3c4d97ffbfffa7ff45ffffffff9b3d96ff92ff42ff4dff4f79ffffffffac3d25ff4d9187ffffffffffb1b249d5ffa1ff9effffff3dffa1b7ff54ff4b90ff4affadffa6ffa5ff50ff47ff93ffffffff3aaaff956aff92ffbbff1aff80ffbcffa8ffffffa8ffa1ff9642ff90ff95ffa6ff473dff66ffbfff5091ff3f845aff46ffffff56ff9dff509affb9ff54ffc4ff5aff97ffffffff3bff66acff54ff9fff4fff9c9dffffffbd9dff4591ffb7ff33ffff9f97ffffff5a4947ff2692ffffff5a, 0xffbbffb2ff9aff98ff4fffb1ffbcffb4ff48ffa4ff9cff4bff8049ff9effffffffb29dffa0a4ff47ff90ff6aff3affe0ffcaffa6ff45ffa1ffffffff47495491ffffadb4ff50ffffa493ffffff4191ff97ffffffffffab4195ff839dff4eff4dff4bffb9ff3fff33ff47ffffff9dffaf4fff95ff41ff6a97ff45ffffff98ff334fa0ffb0ff93b4ff2eff20ffffff9d95ffa0ff41ff3dff47ff83ff1fff3fffb2ff97ffffff9bff419affffff34ffcd9dff9a49ff48ffff9731ff33ff4dff454fff93548affffffff9dff9aff493c4fff91ffa0ff48ff56ff4bff2aff14ff2effff9740ffc0ff1cff4eff3aff99ff93ff6aff2dffa480ff96ff79ffacffffff99, 0xff9bff91ff90ffffa98fff31ffb9ff4dff9effffffffff9b34ff474f8affa3ff80ff33b4ffa6ff1eff48ff41ff95ff56ff42ffff90a4ff96ff92ffacffffffffa956ff4fff42ff48ffa58fffff3bffa991ff41ff80ffffffa94295ff45ffbcff83ff3fff9084495affffffffa19697ffabff3bff90ffffffff4cff96ff3b874391ff9effb2ff99ff9bffffabff4289ff39ffb3ff15ff5aff8aff9dffffffff8aaf9cff41ff95ffffffa995a7ffff9d8fff9fff56ffffffffa5568fff903fff9649ffffff92ff8fff35ff9dff9b494b5cffffffffff9aff9234ff95a497ff2cff9cff93ff91ff98ffff91ff93ff4f9dff30ffffffff34ff47ff9f92ffa191ff95, 0x3d9aff4a50ff8fff3b4fffffffffff9a98ff8f373d9dffffffff3dffa94fff9dff3bffbf8f82ffffffff9a8fff924983ffff96804b58ff8affffffffffffb1a8ffa99a8fff42ff25ffb9ff90ffabffffff98ff3d9aff3cff38ff33ff90ffffffff988f3dffb5ff89ff9bffa1ff2bffbfffaaffffff509747ff0aff0fff29ffff4d33ff958aff80b4ff1eff92ff96ffffff3bff42ff3c89ffffff3a3b87ff4dffff98a3ffbfff33ff47ffc3ffff4d97ff45ffa0ff90acffffffffffff9aa9952fffbbffb1ffbdff3bff4dffa3ff4587a4ffff95ffffffffa1ff3d40ffac9eff3bff42ffa9ff318fff4dffc4ffa3ffff9b92ff90844fffff3c91ff35ff2dff83ff, 0x43ff378791ffa0ffff9182ffb9ff41ff90ff9fffffff4e3dff9f9dffbbff99ffa5ffff9697ff1eff39ffff83ff91ff2fffa9ff90ff96ff9dff9fff8049ff56ff8fffffffff3cff8f3dff45ffbfffa59aff96ffacff3bffffffff4dff459a50a3ffd5ffffffff2939ff3d3eff50ff1cffacff98ff92ff8fff1effab9dffffff45ff964eff43ff9bff3bffa3ffffffab3c4dff0cff22ffffff969c95ffffff4c9bff9697ff3887ff49ffffff39ff954cff33ffa5ffff4556ff0aff99ffbfffb8ff2aff38ff3aff4affffffffff39ab95ae90ffb2ffffff45ffa98f87ffb0ffff9dff499282ffffff9aff3b9dff87ff96ffa2ffbcffaaffa1ff49804fffffffffff, 0xffffffff34ff9c8950ff8fffa9ffffff458fff95ffa9ff87ff4d82ffffffffff8fff9b4095ff98ff4239ff41ff47ff92ff4b9dff75ffffffff4b4f9dff92ff42ff82ffa93dff38ffffffff3dff4dff424fff3787ffa8ff8fffcaff9effacff4897ff35ff30ff2dffffffff2bff3fa9ff47ff4f8fffa3ffffff4f9284ff9cff50ffbbff9eff98ff3d49ff80ffffff363dff34ff97ff45ffa991ff83ffff96ff89ffffffffffffa39627ff3b]
private lemma ok0 : checkCert 0x48034100000000000000000000000000 0xb40ca0080a0000000000000000000000 10411 11 code0 = true := by
  decide +kernel

private def code1 : List ℕ := [0xffd0ffb2ff3fffffff5168ffa039ff34ff25ffa5a9ffffffff5cffa9ffa3ffceff5aff1dff6aff1cff982d51ffa5ffd9ffa7ff44ffffff414cff5154ff565bffffffa6ff4cff54b5ff5affffffffc5b6ffa5ff545aff92ffa6ff9affb2ffa4ff4cffff52ff54513effffffa549ff52ff9aff2fff1fff5bff5159ffff549879ffffa4ffa0ff36ff59ff4cffb3ffff9392ff2bff41ffffa079ffffff37a0ffa64dff6aff98555fffffffffff435ab4ffb6ffb3ffff50ffa637ff17ff90ffd9ff98ffabffb7ffffffa259a5ffff505bff19ffb5a7ff35ffffffffa7a6ff9a5a87ff33ffffff4e59ffff5aff4cff51ff595bff38ff9bff29ff48ff49ff92686d958d, 0x514b5affa2ffc0ff29ffceffabff32ff15ff1eff27ffd2ffa5ff93ff42ff43ffa7ff99ff35ff54ffff97ffa7ff47ffa259ff90ff92ffb2ffa1ff52ff556dffffffffa3684dff51ffa8ffb2ff54ff92ffa7ff5aff55ff59ff3affa5639bffffff41ffa343ffffff99ffa9a7ff51ffffa8ffa6ffa9ff4187ff935bffa5ff4cffffff99ffa9a7ff51ffff51ffa9ff4187ffa5ff2768ff29ffc1ffff423fffffff4dffa7ffa0ffa6ff9837ff3f79ffffffff51a05b55ffcfffffffffff4e2a40ff92ff51ff3dff58ff5b3f59ffffffffffb458ff90a1ffc0ffa6ffa4ffa25dff35ff3effffffc0a1ff3effa6ffa251ff3bffffffb8b7ffffff6affa25da7ffabffd2, 0xffa5a3ffffffffffa34da143ff54ffffa3ffa9ff45ff37ffbbff5fa7ff1effb3ffff4db5ff44ffafff97ffd2ff51ff6787ff556374ffffffff99a3ffb2ff49ffa4ffc2ff6aff97ff40ff2bff9affb5ff4cffd4ff484dffffffffa447a3ff87ffc751ff93ff74ffffffffffa3c585ff4d49ffb3ffa1ff27ff92ff54ff98ffffff492767ff93ffa7ffafff395fffff98ff5f55ffffff4c51ffa7ffb2ff9affb5ff35ffceff92ff90ff5a79ffff49ffffa7ffb5ff38ffe0ff27ffa5ff98ffffffffc0ffa89aa4ffb6ff4cffa2ffffffa6ff9a49ff404eff28ff98ff586879ffff5acdff90ffa1ff43ff55ffffff684dffa767ff39ff92ff99ff5c59ffffffffff9d, 0x5dff99a7ffb2ff9affffff92ffb2ffbaa3ff9aff49ff45ff87a1ffcdff55ffffffff493aff9a4cffffffff54a049ff9affb55dff3fff3cff93ff0fff55ff51ff9259ffffffffffffff3ac6a4ff98ffb4ffb5a9ffb2ff8749a7ff39ff4dff22ff41ffc5ffadffa0ff54ffafff9aff93ffd4ff37ff92ffffa1ff4dff51ffffffffc2a1a7ffc5ffa4ff4d49ffa5ff9affa2ff93a3ffb3ffffa5ff93ffa0ff92ff5dff54ff58ffb591ffff4d555fff50ffffffffff374eff4945ff9267ff5affff5affaf91ffb3ffffa79dffffff59a7ff4d97ffff5a5fffffffffff43c3a141ff47ff2dffabffa8ffa9ff49ffff4da7ff1effb5ff3bffffff5a495fffa2ff97ffb3, 0x52c2ffffff595aff67ff4cffc6ff50ff5cff3aff56ff63ff44ff5fffffff5fff59ffa2d0b5ffbaff99ff55ff47ff49ffabffffffafff63ff5dff43ff67ff5bffffff673ab8ffff5fb5ffb7d0ffc4ffffffff514d5fff5dff5bb3ff99ffdcff49ff6dffffff5d79ff99a7ffaba3ffffffc64cff50ff5dff48ff55ff30ff22ffd6ff59ffb8a0a4ffffff67ffafa1ffffffa3a15fff1cff3dffb7ffcdffffc2abffc3ff55ff39ffc8ff5bffc1ff99ffd4ffb9ffff63ff679dffffadffffa7ffb8ff5fffbfff43ff4dffbdffadffffffc05fffa7a3a1ffd4ff5bffc7a0ffa5ffc4b292ffb4ffffffff92a351ff99ff97ffffffffff4d494eff56ff54ff58ff92ff31, 0x67ada9a8ffafffbacaffffa9b8ff90ff50ff34ff3fffff915fff55ffcfff5bff4dff9d5affa7ffa4ffd2ffff5f52ff93ff5456ffffffffffab6dff68ffad5dff5fff4dffccffb3ff50ff3cff54ff63a1ffffffff5fff63adff4cff41ffb5ffaf44ffff44c6ffff5fff63bdffffadc7ffffffffa35fafff59ff79ffccffd1ffbdffffffffc659a7b5ffffff595dabbaff6dffffffffadbb59ff5fffffffb7ffbbad98ff49ff43ff55ff6dffd8ff90ff79ffc9ff4bff1cff9dffc8b8ffa5ffe0a0ffc4ffffffff4b5fafff5dffffff58a1ffbfffb9ffffff5fff52ff4858abff43ff50ffc5ff42ffa3ff4db8ffccffa7ffa0ffffff4cadff5044ff63a2ffffff5f, 0xff93ff2fff41ffafffffffffff3049ff40a6ffa24effccff50ff58ffa859ff5f68ffffffff9dffbbff6ab94effffffb7ff67ad4dffe2ff5bff5fff93ffccffffff4dadff5fff52ffbaffb6c6ffffff50ad68ffa2a0ffffffff9d5aff4effa6ff40ff90ff42ff52c6ffa2ffbfffa4ffffc6a8a7ffffffff63b8ff5fffab5affffffff4dff435dcaa8ffdfff1eff3fff29ffd2ffffb8a2ffd6ffc9ff3bff99ffffffffffff5dbb5b4dadffa1a6ffc4ffff4da7ff6dffffabff63ffa7ff6dff679dffffffff9d68ffa75daf87ff55ffffffffa758ff4effb8ff4da2ffffff4b4c5fff50ff52ff9dff54ff42ffffffff4b4c5f6aff3effffa79979ffffffffffffff, 0x5bffc0ffbaffa6ffff50ff4effa6a4ffafffacff94ffffffffffff5bffa64e3498ff30ff484dff50ffb3ffa9ff3bffa4ffffa6ffa4ffa895ffb2ffff9147ff51ff54ff58ffacffff49ff4f5fff56ff945affffff37ff4f4dffc5ffb3ff3dff43ff3bff44ff56ff5fff6bff5b53ffffffff6bff5fff2dff38ff40ff63ff43ffacffa3ff47ff2949a9ffffffbaffa9ff95ff3649ff47ff94ffc5ff589dffafff53ffff955ba75dff4b7487ffffffff493aff40bbff43ff54ff52ff50ff5bff42ff34ff6aff25ff37ff9dffffffffa649ff5b474dff93ffffff3a34ff49ffa9ffa65fffa4ffffffff4e9147ff67ffffffff4d4effb6caffa2ffbaffa6ffa8a1ff6d, 0x4dff97ff9bffff9bacff45ff94ffffffff4d32ff4e5affb6ff45ffbaff40ffffff3b495cff97ff44ffaaffffff5fff9bff53ff95ff5b58ff32ffff4c5cff63ff50ffff502a39ffffffff4f9b53ff4cffa4ff22ffffffffaa9d9b5aff48ff44ff3842ffffffa9aaff50ff63ff4eff429cb5ffffff4c5bff49ff43ff6bff2aff44ffbaff40ffffffff9d4d5affa2ff95ffffffa35a5fff48ff40ffacff58ffadff1eff53ffff955bffb3b7ffffff5a9dffa9ff50ff44ffafffacff4eff5342ff3fffffff50aa9ca7ffffffffffa1ff49425cff9bff5affa7ff6bff5bffc5ff53ff9dff50ff91c09969ff56ffffffa258ff40ffc5ff4fffb2ffffa94effd2ff67ff, 0xffff4dad4269ff9dff97ffa9ffffffffa949a7ff5a54ff2dffd2ff9cff39ff51636dffffff2aaaffffff4d27ff4fffcaffa6ffabffa1ff35ffa7ff9fffa9ffaa5affdcff1effd2ff98ff9cffffffffffff52ff4c35b5ffb7ffad69ff54ffc3ff4bffffa3ff4bff3d51c5ffffff545aff68ff9affa2ff4bff98ff51ff52ff53ffc5ffffff5a49ff524f4dffffffff4db558ff54ff44ff51ffa9ff56ff49ff5239ffffff4da3ff54ffdfa75fff37ffcdffffff4fff58ff47ff3bffc0ff50ffa4ffab68ff43ffa6ff49ff94ffd2ff9cff98ff35ff546d799bffffffff4e53a1ff5fff5aff94ff9cff50ff58ff54ff43ff99ffffa1ffa9ff5bff4eff53ff47ff4fff, 0xb2ffaa5aff44ff67ffffffa7a8ff4eff3bff43ff5aff94ffffa8c2ff30ff68ffd4ffa6ffffffff67acca98ff9fff95ffffffa7c2a4ffffffb7ffa3ffb340ff49aa5c42ffffffff684dffa95fff67ff84ff95ff6bff42ffd4ff98ffa4ff50ff97ff539c69ffffffff984d99ffffffff51ff4bff39b4ffccffa8ffc0ff98ff9cffab3b68ff94ffff51ffadffa247ff1eff95ff48ff49ff52ffffffffa4b5ffa73bff43ffcaffa9ffadffacffaaffff4dff4f68ffcdff56ff37ffa6ffff97ff42ffffffffffacad3b3effb3ff49ffaaff98ff2fff50ffa6ffabff4fff27ff9769ffc4ff56ffc1b7ffffffa9974bffffffffab9d49ff99ff4b675aff54ff6bffffff, 0xb4b5ffa8ff68ff40ff9affa3ffa6ffaaffa4ff98ffd1ffffff47a3a7ffff5284ffffffff51ff3fa8ffa7ff5fff49ffffb5ceff13ffe0ff67ffa6ffa1ffff51b3ffa9ffaa5aff6aff44ffff4cff5aff43ff9d53ffcaffadff84ffb4ff6bffffffff3f4931ff5a52ffffffffa4ffa840ff52c2ff4cffcaff2bffa9ffd2ff99ff68ffaa5cffffffff9949ff4d2bff4cff3aff48ff53ff9458c030ffffffff44ff5c52ff50ff95ff4853ff4eff67ffff5358ff2aff3dff5fffffff4fff5853ff2aff5fff5c68ffffffa19dff97ff5f8439ffffffffff974f4c25ff49ff52ffa7ffffffffffa368c2ff98a8ffa6ff94ffffa6a4ff50ffffffffff9d40ffa329ffadc0, 0xb5ffb940ff2eff3affca63ff58ff4effffff566768ffa8ff98ff3fff2bff48ff4bff6b39ffffffffb9ffb5ff584bff54ffb26799ffffffff44c053ff4dffb7ff3bffacffa9ff4fff43ffa3ff84ff52ffffffffc1ac44ff94ff36ff4c54ffffffff4b8452ff5cff56ff54ffb2ffacffcfff53ff685fffc9ff5affff5f67ff58ff9951ffffffffffaa5453ff5affa8ffffffb6a9ffb7ff54ffb5ffb24cffa6ffffffff5342b5ff5affaaffbdffa9ffd1a4ffff4c3663ff99ff95ff58ffffffffb9ff6b844bffc3ff5aff4dff27ff635fffab49ffffffff3bff688543ff4dff67ff53ffffffffff9543dfff535aff4dff5fff44ff3684ff6bffffa3a7ffffffff5c, 0x2769ff54ffffffffa44945ff535dffffff424cff9951ff36ffffa9435cffff5cff85ff5dff84ff4dff39ff545f6bffffffffa4ff5affa7ff9a505dff3eff4dff68ffffff9aa435ff54ffcaffffffffff3f3bff4e5a51ffffffff405084ff4eff35ffff68ff40ff3543ffa8ff30ff32ffd3ffbbffabff58ffa6ffb35dffffffffa75aff42ff9aff52ffa8ff58ff32415ba9ffffffffffff2a4e50843bff43ff98ffffff4e505bff99ff4dff3cffa6ffaaff48ffffff4e68ff5dff3b58a2ffffffffff42ff494effb9a9ffa4ff35ff3aff43ff54846b6d95ff94ffffffffff27ff4ba35fc9ff9fff42ff2dff4fff53ff6bffffffff53422d63ffffaa54ffffffff, 0xffffffffff32ffa7c54cff52ff51a9ff6aff53ffffa7a6ff0cff17ff84ff5affb9ff98ff91695bffffffa2a64fffff5dffffffffff4c5affaaa830ff4fffff4f5dff16ff56ffff4958ffffff5dff4cb5ff5aff98525cff33ff3dff48ff3aff84ffb2ffffff5cff52ff4c2fff45ff53ff98ff5aff25ffa66aff9fffff5254855fffffffa44eff54ffabffa8ff4dff43ffa6ff52ffffffffa252b953ff56ffffffffff36bb2f49ff52ffa4ffa7ffffffffff2bff43d0ff9cffa239ff6aff4effa44984ffabffc5ffb3a9ff35ff98ffffff4eff6affa745ff53ffc5ff85ff51ffa99dffffffffff3fa9ffa249ff39ff3bffa4ffc2ffaaff50ff2bffd9ffccffc5ff, 0xabff56ff44ffa8ffa43bffbbffb3a95dffffff50ff51ff44ffa4ffaaff5cd2ffa6ff99ff5aff4effffff4ea925ffa8ff17ffffffffff4240ff6aa950ff3eff9fff5cff4e43ffffffa24cff43ffa9ffa6ff4eff5149ff3dff4fff54ffffffffa64439ff435dff56ffffffffffffb8c8bf69c5ff54ff50ffffb4ffaaa7ff9cffceff39ff58ff56ffb9ff3cffffffffbf514391ffcb41ffffffffff4e40ff4469ff91b5ffffffffada26843ff5aff84ff56ffb9ff9fff99ff25ffa7ff49ffa653ffffffff43ff9aa2914d5bffffff3658ff4cff3effd9ff3dffc3ff56ffff5d5aff3fffffffa86affa2ffaaffff4d68ff34ff98ff53ff56ff5aff5c91ffc5ff54ff, 0x17ffc0ff5cffb8ff37ff49ffffff68a143ff31ff58ff5affff4fff404dffff5cffa2a4ffffa2a6ff98ffbbffffffffff84a2b549ffffff4effaaffa65aff84ffb56aff4dff56ff35ffffffa2ff50ffa1ffa6ffb5ffa7ffab40ff56ff35ff98ff5cffb7ffc553ffbbffffff9aff52ff58a2ff6affc7ff5aff36ff4effabffa64f9dffffffffaa84ffb59dff4dff36ffffc1ffadff22ff4effabff3aff52ff9aff9cff3643ffffffffffad3d9dffa1ffb841ff56ff3aff4effbfff52ff50ffabffb3ff695391ffffffa749ffaaff5aff52ff2cff68ff91ffb8ffff36ffbf35ffadffc7ffabff45ffffffb545ff50ffadff5affb8ffb9ff35ff91ffd9ff52ff2bff, 0xaaffc3ffceff3dff37ff56ff58ffadff53ffafffa8ff3bffb9ff799dffffff9dffafffa3baa1ffb3a7ffffa2ff6aff67ffffff524eff5b69ff6dffffffaa49ffacff696bff3a99ffffff434dff53ffffffffb3a2ffa9ffc7b5ff52ffffffffffffaa3f42b551c5ffc2ff33ffabffadff27ffa1ffbbff43ffa7ffd9ff98ff4dffffffff3bb5499dffffffffffff52c0b64cffc5b5ffaaff9fff3fffbbff2bff98ff43915cffb2ff84ff4fffffffffffb8b791a8ff9dffa6ffffff9db7ff98ff84ff416aff99ffccffa7ff45ff9affff40ff49ff43ff9aff9dffa7ff2fffa6ffb3ff91ffa1ff27a9ff58ff4fffffffff49a451ff4c4e5affffffb3ffb2a2ff68ff, 0xff514dffffff85a143ffc15dffbbffff4d5bff58ff67ff56ffffffffb8a1ff51a35fffffff9db9ff5f79ffa4c3ffffffffff42519f85ff4dff5dffffff51b7ff5dffbfff9cff6aff63ff85ffabffb8ffffff4cb6ffb89dffbaffffff63859fffa4ffffffffb842ff63ffb7aaffcaff9fffbaff4eff39ffffaaffbfffa3a2ff9cffd64dadff4bffffffff635affa3ffbaff5043ff4cff5cffd6ff4bffa4ff4fff67ff40ff1effe2ff56ffff4effa258ff9cffff6aa8a1ffffffff58ff4fff4c85ff393bff2d5f68ffffffffd39dffafff56856bffffffa25dff4dff9cff54ffa8ffafffffffffffffccad4eac5dffa2ffa379ff4bff6bff5cffffff49baffdaff, 0xff5aff6baca3ff42ffffb5aaffffffffa352ffa5acffaaff20ff36ff51ff30ffa1ff97ffc2ff90ffa9ff94ff42ff6affff4dffa3ffaaff945affa6ffa4ff4c69ffffffffce695affaaff53ff55ff569dffffffffc0a9ffacaaffd0ffafffa3ff4eff52ff6affa2ffa6ffa4ff9499ffffffffff3a4fffa98569ffffff51ffb5ff5485ff68ffa7ffabff3dff6aff90ff93ff39ff555fff9dff5aff42ff9cff53ff4e959b84ff9aff74ffffff56ff5fff4dadff9fff4bff6dff54ff49ffb9ff4effffff56ff4dff5fffabffa891a1ff58ffa6ffffffffffa291ff5451ff49ffa853ff45ffbdff47ffa3ff9cffffffffa8ffa6a1b9ffb3ffffffa8ffa6ff53a1ffad, 0xffc569ffffffffa15dff4f53ff47ffadffb79dff55ff3fff67ffffffffb8a1ffad69ffb9ff59ffffffff9e9d53ffa1ffa4ff85ff4dff6bff595dff51ffffffff47ffa3b9acff59ff50ffb8ffa154ffda97ff9cff9fffffffffff5dff54ff503b53ffcaff59ffa1ff68ff5fff51aaff52ffd0ffacffffff5fff54a3ffaaff5044ff4c9163ffffffff5dffc4ff95ffa3ffba9e52ffffffffa3afc450ffa7ffdcff91ffccffffffffffff915fa3ffbfff43ff5b52acffc244ff67ffaaffdaa292ffa6ffffffffffff549e5992ffceacffa1ffa6ffdaffd2ff50ffb6ffa4ff6affa9ffffffffff385956ff6aacffa1ffb6ffa6ffa4ffa9ffc26bffa2ffffffff495f, 0xff6bff6affffff6aaa90ff9dffbfffb6ffa2a7ff39a995ffffff59ff5dffa5ffb2ff34ff4fff44ffb385ff52ff5fffaaffffffff496b85a3ffffffff5aff52a3ff495fff5dff4fff59ff97a1ffc3ff53ff9cff5bffffffff59acbaff9cff56ff68ffffff4dff59ff5b69c5ffffff54ff565f36ff53ff4c91ffffff4b5993ff9effffffffb2a1ffad5dff679dff9fffffffff4485a4ffb2ffaaff9cff9eff9fff95ffffffff9faa4491ffff959dffff955affffff9dff4fffabffaf69ff97ffffffa5ff975d6bff9fc555ffa7ffff51ffffff54ff5d40ff49ff5fff4fffafff3dff53ff6dff45ff39ff37ff4cffff5fffaf51ff90ffcfffc3ff52ff9ea1ff25ff, 0xaa44ff4e91ff9effa4ff6bffffff59adff5affb2a0ff99ffffff4f5d9d55ff2effffffffffa3a143ffb35dff53ffffffffaaffb3a3ffa45d4fff36ff99ff4cffa5ffabff41ffffffff43a35da7ffcfff9fffffffffff5aaa48ff4cffa4ff44ff52ffad85ff4fffffffa4ffa35193ffff93ff49a0ff25ffffaa55ffabff39ff9cffa5ffffffffa5444cffaaff5a91ffa75fffffffffff404dff514eb3ffaaff44ffa4ffb25bffffffffffa0ffa1ffa354ffa737ff5f5d6b6affffffffffff9eb5b24fffddff51ffa1ffa45dffffffffb35d525fffaaffabff3fff9fffffffff5b4eabffadffaaff4491ffa7a2ffffffffa4ff55c0ffa5ffa2ff9c69ffffb2ffc2, 0xd6ffabffe4ffb6ffffffffffffff5250a153afffbfff5f5dff54ffc8ffd2ff3dff29ff9fffabffa9ffd4ff69ff67ff55ff59ff3bff26ff3fff49ffffffffffaf50ff444e5dff54ffabff63ffcfff69ff2effbfff55ff5f6bffc6ff5694ffffffffffb4ffa7525dff4eff59ffe2ff4fffabff67ff5bffa3a2ffc6ffbfff3aff54ff5697ff4cffacff9cffffffffffffa3b7a1b2ffafffd1ffadffacffbaff556dffffff54ffb7b267ff4cffbfffffffffaf52945fff9fff5b93ffffffff52ffaa59a999ffa4ff68ffffff53ff9137ff4fffffffff42b25dffa4ffa7ffad68ffff4956ffabffff4f59ffffffa3b26bff9fffff535bff36ff4cffa5ffffffffffa5, 0xffd2ffa4ffaaff90ff37ff92ff58ff45ffbbffffffffb652ff925ca2ffffffa4ff4dff3d6aff5cffffffa8ff4cff5a6aff4dff5c51ffff48ff9269ff3bff58ff6bb7ff56ffa0ff55ffffff4dff485aff45ff53ffb3ff36ff38ff44ff3dffffa3ff5352ff26ffa2ff3bffc0ff59ffa0ff6bff92ff4fff58ff56ffffffff564538ff52ff51ffffff3249ff52ff4f44ff3bffff456bff5a5cffffff6bb3555dffffff5aff6aff5cffb3ffa3ff6bff58b4ffff6aa4ff44ff92ff48ffa0ffffa0ffa95593ffffffff3e5251ffffff52ffa9a055ff33ffd0ff2eff53ffff53ff5a9bff58545f95ffffffffff4fff5d6352ff59ffaabaff55ff9fffff63b4ffff5d4eff, 0xa640ffa3ff4dff92ff58ffff405cff35ff56ff54ffc2ff25ff41ff52ff55bfffa9ffffffff5a40ff93ff4f9bffffffffb25a40ff58ff55ff91ffa3ff52ff49ff3bffa0ffffffffa3255cff43ffffffb55c53ff33ff48ff32ff2bffd9ff55ff49ffabffd0ffc7ff91ffa042ffff434fffaaffffff52593969ff4dff56ffa2ff54ffffffffff325449ff595c6bff6d3fffffaaffb5ff42ffa4ff24ff40ffffff4e5198ff52ffff5390ffffb5b7ffa6ff9dffb4ff55ffffffffff6a48c6ffb2ffb742ff4eff79ff9b5affffff5ab7ff52ffa258ffffffffff4e4db75a6dffa1ff93ff549fffffffff51ff5ac2c5ffffffffff513b52ffa1ff324cff41ff2eff445c, 0xff98ff93ccacffc2929bffffffffa4ff6dff92ffa03b5dffffffff5a51ff9dffa0ffb53b69ff33ff9bff39ffb9ffffffff6dffa44ea0ff55ff3bff3dffc4ff69ff44ff56ffffffffff4eb54c49ff55ffa15cff3aff98ff93ff9bff6a6bff79ffffffffa2b4ffb8ffaaffa8ff52b5ffffffb5b7a0ffd5ff90ff9eff98ffa6ff55ff27ffffffff9b53425aff36ff44ffa3ff51ffffff9d53ffb7ff5aff43ff93ff515dff45ffa1ff99ff79ff4dff41ff56ffffffffff93b4ffa45aff51ff69ff349b68ff35ffff53ffa45cff54ffffff32ff4554ff38ff93ffb7ff4cffffff52ff494e59ffa8ff4dff6dff3aff3cff79ff3dff48ff42ff556b4fffffffffa8b2ff, 0xa3ffaaffffffffffa3af58ffc3ff6dffc1c4ffd0ffb7ffffff5fa3ffaaff27ffcbffbfffff58ffca68ffd4ff1affffffa3ff5f52ff56ffff67ffb9ff56ff68ff5fff4758ff18d0ffabff6bffffffc56bffb9ffa3ffbf9effffff5fffd454ff48ff5aff5cff2bff99ff51ffffb7c5ff52ffffc5a3ffcfff9effff56abffffc0bfff93ffb9b2ffffffff549e59ffaaffafffc1ff5affabffff6b99ff9dffd2ff47ff4bffa3ffffa369ff39ff42ffffff44ff58c0ffcaffabff3dff40ff9eff9368ffb9b3ffff67ff43ffb7ffc5ffa3ffb9ff35ffcfff59ff5fff6bffd4ffd8ffabffffffff6847ffb3a344ffa2ffff5affa3ff48ff56ff5fff59ffabffe0ff6bd0, 0xffffa3ff3b5fff69ff5cff63ff499eff4cff6dff18ff50ff30ff98ffa1ffc252ffffff5fb8ffffffffff69b35fff794cffff4744ffe0ffffffffb347b8382effff5dcaff4fff48ffffff3b59ff5fff47ff9852ff3c58a292ffffff6aff6bff52ffb2ff58c0ffabff4dffffff49ff5fffa6ff59c5c3ff9fffffffffffffa43e49ff4fff58ff3c5fff69ff43ff52ff50ffa5ff42ff5579ff56ff54ff37ff40ffcdff63ffafff9d5aff36ff67ff6dffffbfffb9ffa4ff5affafffb299ffffffffff4f515facffa6ffc2ffa5ff2bff1fff43ffa9ff2eff37ff50ff34ffadff39ff3dffceffa4ffa2ff55ff6affffffffff4e4cff5059b56bff42ff40ff67ff6d93ff, 0xff4dffffbaffaa97ff37ffcf53ff98a1ff3fffffffff4952ff5aff54ff475dffff45a3ffff5cff52ff54ff4cff98ff9eff51ffb3ff554dffffb925ff3fffe3ff69ff3bffcf5fffffff39ff4950ff4dff5fffffb2ffa5ffff50a0ff5cffacffa4ffd0ffffffb8a1ffac9e5dff55ff4c59ffffff4745ffa5ff59ff27ff6dff69ff9dff51ff39ffcaff67ff9eadffffffffffc05fffa0a3b2ffffabffa09eff3dff53ffa5ffa4ff98ffffffa5ffc0b2ff53ff97ff26ff9e69ffffff439eff4dff5fff3bff55ff3dff45ff49ff3f596b63ffffff5db8ff44ffffff44acffb8ff50ffa15cff26ff3cffccff79ffaaff98ffdaffa0ffcaff22ffffffb35fff79ff5dff, 0xff67ffb5ffa5ff59b26bffffff4fffacff5459ff49ff3fffbfff47ffadffffffff49549ea1ffffffff544fb2a3ffffff529eabffffffff439e59ffa15dffc7ff93ffdaffffffff4fb5a1ffb3ff93ffabffa368ffffffa347ffabff5dffb7ffd1ff58ff44ff68ffb9ff51ffb5ffbfff99ff98ffa4ff5969ff91c5ffffffffacff495fff69ffff5fc0ffddffb5ffc2ff50ff93ff40ff52ff4dff5da3ffffff525f44ffd6ff59ff97ffdaff98cc5cff6dffffb9ff91ff47ffbfffa4ffffffb8b2ffa4ffaaff90ff3dff54ff19ffcfff91ffffb2ffabffbbffdbff4fffb7ff3affa5ffffb997ffcfff5247ffffa3b3ff1effafffffffffffa4405dff4fafff47ffa0, 0xaf9dff9169ffffffffa34fff59ff3bffac5dffffffff58ff56adac67ff93ff3aff4bffffff4c9169ff52ffffffaaff49ffb2a1ffffffff344d91ff49a5ff4fffff54a3ffc1ff1cff69ffb9ff4bff3bffffa393ffc8ffdfff525fffffffff52a14dff69ff49ffffff3bffa549ffa15dff9dff93ff676bffffff5269ffff4959ffc1ff51ff91ff58ff44ff4dffffff6bff91ff4dff52ff49a5ff93ff51ffa45f55ffb5ffffffffff68595affc6ff3aff44a4ff90ffacffb240b7ff41ffffffffb247ff67b8ffa4ffffffffa1474dff51ff56ffbb5fff50ff3bffadffffff56ffa45dabff93ffffffff4068ffa45d59ffffff435969ffffffff69a3ff49ffcfffac, 0xff42ff43ffadffff5da2ff53ff55a0ffffffff5659af99ffffacffa6ffff9fffa9ff59ffffffff5f5db3ffa9a6ffceff345affd3ff42ff6bffccffa2ffffff594eff5affa9ff54ff26ff30ff42ff53ff9effa6ffa2a0ffffff594ea4ff79ffffffffff4e5d6abaffb7ffa4ffacffa9ffa0ffccffffa642ff7968ff5093ffffff63ffa1ff5fafffa6ffacff91ffffffffffb7a8a3ffafffa95fff67ff3bff42ffadff53ff59ff56ffff5faaff54ff58ff55ff91ffffffffff3a5fbbff4dffa8a1ffaaffffffa9ff585fffa19fff67ff43ca5aff69ff39ffffff9e54ff4eff52ff56ffffac67ff9fffc5ff58ffff6bff5969ff91ffc7ff79ff6d999098ffffffff, 0xb8ffa8ffb4ff4fff97ff67ff59ff50ff54ff94ffffff5d9db2ff2affffffff6759ff5fffafb293ff49ffabffaca0ffffffff525cff676bff91ff4dff53ffa1ffaaffacffc5ff97ff9fff79ff4fffb2ffa5ffa299ffffffffff53ffb65d6aa8ffacff59ff50ff4eff56ffc5ffffacff5f93ff3fff67ff4fff4cffa0ff9dff36ffb268ffffffffffa1494d5dffadff41ff3dff43ff6dff55ff29ffa9ffc5ffafffffff4db33bffffa9ffb8b9ffd4ffff5f56ff4cffffffffffa8bb5dcaffffffff3e4759ff53ff40ff63ff5faaff4cff39ff32ffd2ffffffa15dff5f6affd668ff52ffffffff53af5dc3ffa2ffffffffac4db7ffa9ffffffffff635fba4da3ffce, 0xb8ffbfffadff90ffaaafffffffb96babff3bffffff63ff5fffbfa19fffffff59a9acffa3ffffff48b9ffadff9fff51ffa3ff79ffbf93ffff6bffc2ffbfffa1ffb3ffb2ff90ffadffa4ffffff54569fff48ffa8ffb8ffaaffacffffffffba975dff54ffafff56ff94ffb891ffffffffb46ba2ffadffff6bacff7993ffffff52a1ff4fffffa1ffcdff97ffc6ff4f6dffb8ffa8ff90ffffffffb3a1ff51ff975d6affadffaaff3fffffffffffa14027ff2dff4dff455dff4fff90ffaa63ff49ffffff4bff54ff52a1ff51ff495fc353ffffffffff524eff5f6bff79ffa3b4ff54ffa9ffcaffa4ffa8ff6dff69ff67ff634cffffffffff5fa95d52ffa3ffdaff4cff, 0xffffffff4e6ba2ffaaffbaffff6ba4ff51ff50ffff48adffb2ff79ffb4ff6dff52ffffffb6a1ff91ff]
private lemma ok1 : checkCert 0x40000058014000000000000000000000000000 0x8800a40e8000008000000000000000000000 9001 11 code1 = true := by
  decide +kernel

end G14Leaf_H1_H4_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact G14Leaf_H1_H4_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H4_H2.ok0
  · exact G14Leaf_H1_H4_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H4_H2.ok1
