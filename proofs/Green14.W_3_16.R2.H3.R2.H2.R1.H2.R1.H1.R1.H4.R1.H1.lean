import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1

-- Credit: @GusEllerm

namespace G14Leaf_H1_H4_H1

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

private def code0 : List ℕ := [0x2cff51ff48ffffffffffbaa14e44ff5aacffffff95ff68ffa04e9cffffa09497ff9affaeff4b2d9dffffffffa9a191ffffffa0ff9c32ff4b4fff19ffb3ff31ff93ff8dff82ffffff42ff9eff43ff9291ff8dffb9ff55ff45ffffff91ff9da0ffa1ff9bff43ff46ff9244ff95ff97ff2fff31ffffffffffa03929ff31ff434659ffffffffff2142ff4743345354ff1eff3affffffff47ff4246ffa0ff9bff48ff11ff16ff9cff97ff20ff22ff17ffcdffb3ff3bff1aff4bff59ff2aff2dff31ff3aff9a53ff38ffffff3544ff4bff42ff54ff43ffff2847ff20ff8dff2dff19ff98ff31ff1468ff5b4effffffffacffa853ff9244ffb4ff18ff22ff4566578a5d, 0x9bff97ff4fff90ffffffa83e95ff2eff2fffc5ff12ff3aff9a44ff92ffffff5aff53ff41ff51ff4497ffa0ff4eff91acffffffff9853ff684eff669cffaeffffff98ff55ff514fff4bff38943bffffa8ff90ff9cffffffffffffff46ac92b9b1ff9597ff91ff8dffa1ff23ff93ff2fffffffffacb992ff82ffa1ff9190ffffffffa1ff94aeffaa4f9bff3154ff38ff3affffffffff9b53a1ffaeffc5ff9094ffd4ffc7ff37ffb8ffaaffa8ffffffa197ff4fff3effa9ffc7acffceff685affffff9c95ff91ff93ffb8ff9bffa2ffff9cff54ff4068ff31ff35ff39ffb2ff20ff384e42ffff9effffffff47ff90ff444ea0ff68ffff535affc2ff42ffa8ff92ff, 0xab42ffffffffff8047ffa1a0ffb5ff384effff9840ff12ffffa03effb6ffa9ff8dffc6ff2fffff3eff415affa2ff9affff9bffa168ffffffffffff98ffb34fff90463e33ffff4f35ffb6ffc5ff20ff79ffadffa1ff8dff93ffa9ffb8ff91ff0fff28ff23ff1fff5aff36ff68ff2fff48ffffffff48539741ff9aff39ffff53ff3effa9ff48ff39ff40ffb3ffff68ff9e8dffb2ffd2ffffffffada09092ff4effbdff9affa14754ffffffff47ff90ffa1a0ffaa4eff9aff6844ffffff4754ffa1ff9bff95ff3aff40ffb5ff92ff4494ffffffb8ffa04eff41ff48ffa99cffff53ff5aff4fff4eff47ffffa0ff5a3eff39ff2affa2ff9aff68ffffffffb3a047ff, 0x9868ff94ffffffffffffff949b97404fb1ff27ffafff41ff45ff48ff875affaeffffffff47ff4eff4f9cff53ff5aff3effa8ffacffffa1aeff5197ff82ffb0ff8dffffffffffffb19bbcaeffa1ff8dff5b54ffff97ff93ffa5ff45ff4bff4353ff2dffffffb14f38ffff979cff39ffffa5ff9541ffffff979247ff3bffffff252ca8ffa294ffffffffff9bb1974fffffff3e43ff97ffacff94ffff53ff47ffa9ff97ff68ff829cffffffff439147a1ffffffff3eb1ff39ff444f9b54ff38ffffffffff90ff9c97ffac4fffff46ff9747ff23ffafffb8ffd1ffcaffa253ffffff47ff4497ff43ff54ff8dff4068ff1c4effffff97ff9bff38ff3e4fff87ff3b5a, 0x92ffffff4f50ff47a5ff3eff40ff5affffb3ff5096ffbdffffff43ffaa54ff50ff3aff4eff52ffffffb3ffa996a6ffff52a8ffbdffacffaeffc7ffff3da2ff44ffbaffb9ff46ffffff4243ff52ffa292ff5affa591ffffffff43ff465491a3ffffff57ff4e50ffffffff50b5b2a2ffff50a5ffffffad42ffa592ff25ffa3ff30ff40ffafffcdff44ff3effacffa8ffa6ffb982ffffffffff4ec5ff43b2ffbbff57ffcbff4495ffa3a48784ffffffff3eff444e9bffc5ff55ff95ff43ff9cff48ff29ff39ff2eff38ff23ff41ffa9ff91ff47ff8dff45ff87ffffac92ffffffffffff9744ff9a80ff33ff1fff8dff9e3dff404eff4fff34ff1eff28ff82ff92ff, 0xffffff3442ff3a47ff59ff38ff93ff4543ff50ff53ff37ffff52ffaaff424657ffffffffffa2a645ffff2dff4546ff13ffa8ffafff3757b9ffa5ff5aff40ffffffffffffffa2ff804eff5447a943ff52ff40b7ffafffb9ff37ffcd96ff33ffffffffffad47ff5782ffaaffa246ff52ffaf9da1ffffffffff52ff46a1ff9dbbffafff5b57ff34ffa2ff30ff1fff33ff3effa5ffcdff3bff96ff5aff3d92ffffffff46a1ff5b9dff96ff43ff3bffffffffff4eff52a9ff46a143ff37ff96ff1aff48ffa2ffc7ff9dff55ff39ff15ffffffa9445bffadff3b57ffa59591ffffffffff4295b2a9ffb5ffd3ffb3ffafff2affacff37ff3aff4fffc7ff44ffb9ffa6ff, 0xffff95ffa15257ffffffffffa050ff4e955bffffffffffc696b234ff46ffa0a1ff19ffacff3bffadffffffa4adff5bff2fff38ffb1ffc2ff3bff55afff2bffa9ff54ff52ffffff46aeff4bffc2ff2bff1fffc7ff17ffacff2fffa9ff39ffc4ffa3ff19ff90ff68ff54ff3bffafff5557ffa59dffffb3ff50ffb1ffa7ffa5ffbfff3dff57ffffff5aff50ffb4a7ffbfffa0ff54ff35ff59ff13ff51ff90ff9dffa5a1ff33ffcfff449493ffb9ff47ffffffffffffaead9caaffa8ffa942ffffffbbaa50ffceffffff9647a5ffdaff66ff16ffbeffacff33ffffffafffbbaa9dffff40ffbc32ff59ff3eff44ffbaffa0ff46ff94ffffff3dafffad52ffff47ffff, 0xffa4ff41ff56ffadff9bffacff44ff3bff57ffffffffad4757ff9658ff40ff469787ff5380ffffff545bffffffffa1b45affa0ff82ffaa37ff3dffb6ffbeffaeffbfffc5ffa4ffa9ffffffffa03e4fffaaffa9ff54ffbfffa3ffff82ffaaff5bffbf57ff30ff5155ffffffae44ff53ff4fff3eff41ff37ffffffff515b41ff37a7ff3dffa892ffa2ff59ff50ffb3ffa5ffffffffff4037ff412dff5450ff42ffa5ffffa143ffb5ff51ff22ff38ff90ff1fffa2ffffff509dffa5ffa34fffff9d3bff39ff13ff35ff59ff55ffffffff2dff55a9ff50ff5444ff42ff90ff595794ffffffa9ffa354ffa4ffafffffffffb2ffaa4ba4ff90ff55ff3bffaeffaf37ff, 0xa8ffbbff4642ffffffff42ff43a73eff45ffb8ffffff944257ff0fff91ff4b52ffffffffa44bff95ff4fff43ff2cffa5ff4768ffff963effffa498ffbcffacff52ff45ffffff47ff58ff508dff98ffc4ffa6ff96ff44ffffffff1e4342ff50ff4fff58ffceffb6ff98ffacffb9ff40ff4bff66ff323effc7ff52ffff54ff58ff57ff43ff3eff98ffffff44a252ff35ff41ff50ffffff40ffa247ff43ffb5ff34a9ff13ffceff4fffff42ffa7ff40ffb5a5ff3b4594ffbaffaaffadffffff9c54ff50ff3bff57ffffffaa54ffffffbbaaffac9cff15ffc3ff3effcfffb6ff32ff95ff44ff1effc7ffb9ff40ffa568ff8dffbaff5291ff46ffffffffff479c424f, 0x95ffffffb2ff42ffa34346ffacff31ff97ff44ffffffffff97a547464fffffffff97ab46ff95ff35ff31ff4f5754ffff425aa4ffffff4758ffacffc4ffffff9c52ff54ff2291ffcbffb5ffff54a7ff8dffa2ff56ffa4ffffff54ac97ff5aff4fff9bff95969287ffffffffb1a49dffa6ff41ffc5ffb5ffbcff97ff94ff21ff5bffffff47543eff1fff3bffff47ff46ffb8ffffff46ffa797a4ff2eff28ffabff51ff59ff43ff50ffc2ffccffaeff2cff45ffff5044ffa6ffffffff575844ff34ff50ff5bff51ff66ff30ff3294a2ffc4ff91ffffff3eff57ff47ff43ff45ff9154ffa2ffffffff47ff503eff56a7ffffff235445ff0cff3bff30ff97ff9594ff, 0xffa4ff50ff46a7ffffff3ba4ff50ffabff96ffa75a95ffffff4fff2e52ff5aff46ff47ffacffffb5ffadff9cffffffffa794ffa54395ffff94bdffd9ff41ff47ffb8ffffffacff47a597ffafffa3ffffffff2547ff4fff46ff32ff9bff4154ff5aff3bff44ffffffff9747ac56ff30ffffff3b4fff43ffad52ab42ffffffffffffacab38ff3a4758ffffffabac46ff35ffff9852ff34ffffffff439aff44ff46ff98abff1effff3956ff0fff9cffffac32ff2fff31ff35ff5254ff4fffffffff46aa549557ffffffffa5ff9747ff4bffaa56ff82ffa3ffe0ff98ff3bffff444fffa8ff9cff9affe2ff34ff51ff95ffffff43ffadffa5ffabffa3ff4247ff51ff, 0xffffffff4797b4ff39ff9a68ffffff3bff9a3e94ffbdff9bff46ff54ff5affffffff3da294a7ffffa24bff8250ff2fffffffff51ff4eff4f5a97ff94ff54ffffffafffa5bcffa79affff46aaffa2ff82a4ffffffa8ff25ff3b45ff46ffa3ffffffff58ff5447ff5091ff4e68ffa6ff29ffff4eff3a97ff82ff4f57ffffffffffad4758a7ff91ffb3ffb8ffa6ffa4ff4fff5a9698ffffffffff4fff43ff5494ceffc3c0ffbbffa6ffff5498ff58ff41ff46ffadff2fff82ffffff9aff4fa4ff9cff91ff4eff2dffd8ffb3ff3eff98ffffffaaff9aff4fff514396ff58ff50ffffff38ff43a9ffbfff58ffb4ff56ff985768ffffffff9651ff4eff34ff4443ff48, 0xffffff2eff2cff453450ff41ffa6ff1cffceff22ff30ff51ff25ff28ff33ffa1ff2f3dff545aa0ffffffff48ff5057bcff47ff96ffffffa3ffb89effa2ff46ff44ff90ffc2ff42ff96ffe7ff54ffa6ffffffaf3dffb59a68ffffff57ff939aa0ffffffffb54eff5140ffabffafff42ff48ff9bffa3ff95ffffffffb917a7ff2fff425bff79ffbfffa55a97a48dffffffffffbca9ffab42ff5094ff8dffffffffaaff9a97ffa257ff9cff79ffadffffffa8ffab5839ffbdffa5ff82ff40ff46ff3eff4368ffffffffffffff42549643ff343ea9ffa4ffb9ffa5ff29ffa2ff57ff37ffadff8da7ffffffa794ff8dff96ffadff545affffff3eaeffbcff4fff5aff, 0x92ff33ff51ff44ffae9dff45ffffffb882a6ffbfff95ffff57ff92ffafff47a346ff1eff9affffffffff47ffa754ff33459effa1ffffffffffffa35447ff4524ff3134ff1eff4bff9dffb8ffa8ffc2ff29ff51ff59ff3bff3392ff9bffb7ffff9affafff92ff94ffc2ff29ffa6ff59ffff9d48ff95ffffffffa334b7a7ffbfff545ab2ffffffffffa1b1b737ffffb1afffabffb8ff33ff41ffffb647ffa5ffffa19dff45ffffffffff50a1b1ffb682ff45b2ff98ffffa1ff47ffb8ffff4454ff59ff51ffffff4ec0ff2a50ff29ff669affa7ff94ffffafff9396ffffffffa747ffafff41ffabff21ff31ffb0ff3dff33ffb5ff51ff68ff9eff59ff965492ffff, 0xff50589aff57b3ffff42a7ffc3ffffff47ff4b57ff37ff2cff3eff50ffffff3490ffa246ffff3440ffffa052ff33ff51ff42ff3dffffa043ff93ff26a1ffffffa157ff9dff46ffffffa73790ff93ff32ff41ff5bff51ff1eff3dff42ff34ffffffffa1ff475834ff29ff37ff79ffcdff51ff52ff3d9a92ffffff37ffa750ff68ff90ff82ffbfff46ffbbff92ff93ff2fff43ffffffff509bffa1ff943757ff519544ffffffffffb1475494ff3aff44ff57ff48ff4eff50ffbaffa2ffff5affa2ffc1ff92ff40ff489dffff9282ffffffaf92ffc2ff47ffbaffb8ffa2ffb7ff9bffffff92af82ff33ff4e3dffffffff82ff424bff3bff57ffa2ffffffafa1ff54, 0x1ffbfffafffa5ffbcff59ff2cff36ffa250ffffff3a5047ff2fffd8ff33ff96ff34ff57ff90ff429794ff48ffffffff413e50ffffff3dff95ff9742ff98ff402fffb1ff33ff32ffb3ff56ff13ff34ff27ff4effffff4290ff9eff40ff94ff5bff30ffb3ffb0ff58ff97ff9aff98ffffff909dff94ff9aff98ffa0ff58ff9692ff3d47ffd3ff9bffffff47ff91ffa0ff9492ff9aff1dff48ff4effe0ffd3ffb4ff9eff98ff52ff82ffaeff4643ffffffffffa0399e90ff45ff98ffff4543ffd4ffb4ffb3ff95ff1eff48ff50ff5bffffffff92344768ff1cffff9258ff4eff52ff975754ffffff9aff6857ff9dff51ff42ff3dffffffffb49a37ff9750ffffff, 0xffff47ff82ffa246ff32ff4068ffb256ffffffffa1ffa745ff90a0ff9dff41ff5bff1dff30ff40ffd2ff29ff33ff18ffffffffffff96a737ff9b3d4e97ffbfff3affa5ffa3ffffffafffa796ff40ff9effb2ff45ff932fff095affffffae9dff98ffa1ffb3ffcdff93ffbfffb5ff43ffabff96ffa0ffffffff4037ffa2ff3442ff90ffc2ffa0ff1fffbcff98ffabff27ffffff40ffa237ff3effa1ff95ffc250ff59ff29a7ffffff42a2ffaeff3bffc7ff9effc2ff90ff9affa0ffffffa745ff38ffa050ff3e47ffffffffa1b2ffa2ff9affae45ffff98a0ff29ffd7ff0cff19ff5bff42ffff5892ff13ff59ff90ffc2ff9557ffffffffffff3b51405aff52ff, 0x54ffaeff4692ffffffa2ffa1ff9cff43ff3dffacb737ff9bffff46ff3dafffffff9ebb2fff52ffff9effffffffff54bc43ff4734ff3aff9cffaeff3b53ff35ff39ff19ff1fff55ffffffffafffac9c54ff4492ffffff444637ffff47ff9ea9ffff44ff54ff25ff9affc0ff92ff9bff9effaeffa868ffffff92425b5791ffffffa1ff90ff9aff98ffa2ff95ffffff98b8ff90a7ffbcffffff95ffa737b5ff204effff4541ff57ffffffff90ff9a3a4b68ffffff98ff90a046ff40ffffffffffff45ff4758ff9ea09aff462affffffff9798ff9aff57ff47683aff1cff40ffb250ffffffffffff9a47a13affa2ffa5ffd2ffbcffff9aff3a50ff1dff9bff95ff82, 0xff56ff3d44ffffffffff4f44ff57ffbc42aeff9affc2ff9854ffffff57ff985434ff59ffadffffff42549cffa5ffffff3e42ff3bff52ffcfff9dffffffff9eff9b5443ff44ff4fff55ffa0ff5257ffadff30ff3795ff41ffffffff9d444eff56ffffffaa57ffffffffffb7a4aaa04effb6ff9cff5655ff30ff98ffffffaeffa09d41ff59ffffffffff2fff92ff29ff55ff534f4244ffffffff9d4fa0ff57ff46ff35ff3dffcfffcdffa3ffa9ff98ff594eff30ffffffff4657ff9d5356ffff9aff9d68ffa8ffffacad9b90ffa2ff45ff50ff47ffffffff68acff5443ff50ff9dffffff53ff9dffacffb9b79eff55ff3bff45ffc7ffffffff549dff506898ffff, 0xffa2ffffffb4ff473affff3a42ffa6ff82ff1dff96ff26ff51ff3cff3fff44ff58ffa0ffffff9effa0b7ff3fff28ff42ff92ff90ff98ffa4ff96ff54958dffa9ff9cffffffffffa4bb95ff9effb2ff4f9dffd2ffa9ffff9590ffcdff19ffb8ffa2ff43ff9cffffffffa295ff9cbfff93ffa991ffbcffa6ff4784ffffffffff9c9e3aff97ffa8ffa0ff1dff474aff4cffc2ff54ffffffffffff9eb1ff903595ff9237ff4bff984f8affffff344aff56ff97ff58ff96ff54ff3cff42ff51ff44ffffff37ff44b4ff9cffff913cff51ffafffffff9e35ff474cffffff3197ff95ff9154ffff3a4b8affff44ff4a8480575bffffffff4f3bff57ff52ff51ff55ff42, 0x90ffb2ff9affffff47ff98ff9aff3eff80ffc28dff82ffaaff9fff84ffffff839f93ffa9ffff5aff4c8aff9cffff47ff3e902d9dff59ffffffffff92ff9e54ffa4348dffa9ffaaffa2ff3cffb2ffa6ff32ff3eff9aff8096ffffff4c92ffffffff473431ff8aff41ffff47ffacff4cff842dffff93a6ff4dff9cff909dffbcff43ffffffff47928d7942ffffffffff9a989db4ffa4ff93ffffff479effa0ff9a79ffffffffa02a47a3ff42ff3cff44ffffffffff56ff9c27ffa0ff419aff9dffc7ffa2ffcc93ffa3ff8283ffffffb22784ff4dff4f504bffffffff954454ff4cffacffa8ff51ff4bffbcffb3ff9eff47ff50ff4affffffa3ff95bfff9e91ffc2, 0x51ff3affffffa0ffa4aaff91ff9dffffa492ffa6ffff4290ffffffff513795ff41ffafff27ffa3ffa6ff92ff4dff4fff90ffffff9f95ff9291ffbcff3f84ff98ffffa7ff54ff9dff42ff83ff9eff40ffa4ffffffffb193ff3797ffff9e3fffc6ffb3ffccffc4ffff9e3affbeffa8ff83ff3dffffff51ff9eff3aff3797ff3f40ff4250ffffff95ffa4ff9eff54ff33ff3d34ff3fff3cffa8ff424aff928dffffffffffffff3c98414f34ff3eff90ff51ff429dff91ff3affccff4dffbc8a5affffff8d9affd2ffa2ff92ffc6ffaaffb2ff44ff4fff3aff9fff99ff33ff84ff80ffffffffa09254ff8affff8a80ffff2317ff2bff3eff4dffffff4154ff47ff3e, 0xb08aff79ffff97ff93bcffffffffff47a99cff9d91ff97ff83ff99ff8dffa48042ffffff4fff42ffa984ffffff9e928dffb2ff93ff9896ff59ffffff9e4aff26ff84ff42ff44ffffffffff41a08d9eff98ff4482ff4fffb250ffffffff82ff8a3eff534cff4aff1affacff90ff84ffffffff9dff3944aaffb3ff9fff79ff80ffb9ffffff973d53ffcdffadff84ff43ff3fffffff952f1aff2aff2dff37ffffffff449d8a3eff30ff40ffff8aff3e4a42ff4dff59ffffffff8d92ffb2ff9a26ff58ff2d96ffffffffff9a3c93ff5441ff4cff82ff39ffafffffffaf9a79ff42ffff2ea3ff44ffffffffff9c372a41ff42ff40ff3fff8dffa383ff4dff43ff8450, 0xacff49479279ffffffff37a1ffabb1ff2fff4bffb5ff3cff54ff9cffffffffff9a264d98ffa197ff45ffacff924fffff98ffacffa2ff35ffb3ff9aff9bff49ffa987ffffffff359dff91c6ff92ff53ffa8ff44ff46ff8dff97ff82ff98954c8a5766ffffff8d9aff92ffc6ffaaffb2ff80ff84ffffffff98ff4a9741ff39ff56ff9aff95ff84ff2eff36ff31ff8dffffff84ff8aff8d41ffa547ffffff8a413effa7ff2fff27ff91ffffffff8a47cfffb5ff84909dffffff93a6ff92ffff41ff3dffadff3fff97ff8dff4fffabffffffaa953effb344ff56ff1aff43ff47ffffff95ff9dff9384b2ff34ff4affffff95ff9cffaa90ffb8ffb2ff43ffa5ff83ff, 0xffff473cff36ff39ff28ff4bff45ff44ffffff9153ff95ff8dff82ffb4ff9bffa9ffacff87ff44ff4546ff35ffffff44ff457949ff4dffffffff97924755ff4f54ffffa0ffffff9cffa13aff45ffa0ff22ff55ff3c38ff93ffc7ff08ff87ffb3ffc4ff54ff94ff97ff46ffff91ff49ffa047ffa8ff59ff2cffff2aff46ff9753ff4f4affffffff9dffa13cff3affa949ff4fff385affffffffc6b998ff91ff3aff9dffa1ffb3ffff979bff49ff4bffd4ffbeff45ffb2ff82ffa0ff9aff92ffffffffacff97a047ffff97a1ff18ffd6ffccff43ff3cff39ff3bff21ff54ff23ff9aff93ff4bff8dff49ffffffb9ff46ffa097ff9398ff3affb5ffffffff9d54ff, 0xffae94ffb7ffb4ff59ff47ffffffffb2a9ff9c95ff92ffffffffb2ffa450ff449582ff4dff47ffadffa687ffffffc2a9ffaaff34ff4cff21ffa3ffa8ffffa194ffdcff53ff4dff37ff55ffb8ffbdff44ffbaff19ffd2ffd5ffc7ff99ff9dffa6ff46ffffffffffa14d38ffba4aff54ff34ff32ffaaa0ff5affffffff43a9ff4ac6ff80ffa8ffa0ff9dff46ffa3ffc7ffff4494ff4295ffffffffaaffae4495ffa8ff9cffffaeffa8c4ff45ffbaff4dff55ffc2ffbdff949291ffffffffffaea1a39effaaff91ff46ffa4ffa0ffffffff35bfa095ffbcffa6ff929384ffffffff98ff9153ff923cff87ffff5334ff93ff9bffa0ffff5344ff28ff4fffa9ff95ff, 0xff42ff49a1ff31ffb8ff39ff37ffc4ff53ffd5ffff44aaff45ff3fff55ff9dff47ff98ffffff47ff44ac3bff5926ff1affffff9944ffabffa4ff53ff3bffa0ff28ff9aff3cff13ff55ff3fffb8ff47ffb5a892ffffffff9998ff95ff9bffaaa9ff34ffc0ffff4c92ff9aff37ffc7ff1aff9dffcaffa2ff1cffd0ff46ffffffaca9ff34ff4644ffa6ffffffffff9c4caba9a8ffff4354ff5591ffffffffff54ff4cffa792b2ff44a4ffbbff3cffc6ff1cff91ffa6ff9affff44a8ff9dff52ff45ff3affa08d82ffff4fffffffffabb2ff4f8295ff49ff19ff22ffa7ff1aff55ff4bffc4ff9effb9ff4dffa8ffbcffffff4aff9542ffb9ffff44a0ff49ffc4ff9e, 0xffffff495a58ffffb243ff52ff4794ffffffffa3ff3847ff44ff37ff4958ff29ff5aff52ff98ff42ff56ff4fffffff4c44ffffffff94ff9739ff36ff52ff4354ff46ffff97ffa3ff42ff46acff34ff5647ff5aff9bff28ff4fffffffffacff384758ff94ff39ff3b98ffb5ffffff97ff9139aaffffffaabfff9449abff99ff35ffffffa4ffa3b2ff97ff4fffffffff47ac4446ff9bff1aff5632ffffffffffbba49aff9444ff56ff97959287ff55ff53ffffa4ff54ffb2ff9cff4cff49ffffffff99ff95bf35ffff4446ff04ff55ffa7ff3bff52ff4cffffffff4fff42ff95a4bfff46a1ffff3859ff47ff98ffa0ff9cffffffa495ffffffacff434cff44ff2d, 0xffb93449ff9b92ff99ff3aff5aff47ff45ff50ff52ffffff35ff3aff34a44cff38ffffffffffbfafab9aff91ff9eff32ffb9ff9dbbffffffffff3a479eff984c9756ffff49ff4cff44ff68ffffffffa497ffa059ff4c9bffb3ff4295ffff4fff4cffacff47ff99ffffffa943ff4cff9991ffffffff5a4cff47aeffd1ff46ffbcffa2ff1dff80ffffff9946ff6891ff35ff5698ffffffffa4a299ff54ff52ffaa79ff44ff49ffa7ffffffffb1a4ffc08dffa9ffabffffffffff54b2ff4443ff5868ff5aff4cff4995ff79ff4dff47ff91ffffffff3ab468ff5affacffa7ffa4ffbc989affffff4aff50ff5aff4dff49ff80ff37ff25ffb44fff98ff79ff2effa7, 0xa6ff56ff2dffbbff50ffc0ff47ffa7ffa4ffffffff3ea743ff40ff1bff58ff46ff3dff33ffff56ff54ff33ff43ff3e47ff38ff3bff3affffffff3e9447ff4bff9a3c8dffffffffa59f94ffa7ff38844959ffffff4a94ffa4ffb2ff5affceff97ffffffffffaeffa0a3ffb1ffa75447ffafff49ffffa0ff46ff49ff5259ff1dff37ffffffffff94a7ffa05492ff49ff45ff50ff9aff97ffff9737ff9998ffb7ff5aff4affffff344cff46ff3affffa049ff99ff92ffd0ff52ff2cff32ff98ff94ffff5028ff27ff1dff59ff389e79ffff4aff59ff50ffffffff5294ff98ff9e45ff9dff97ffa2ffa447ffb5ffc2ffb9ffffff50b2ff9742ff9bff3880ffffffff, 0x9bab9a97ffa2ff523cff3950ff444dff2fffa7ff54ff48ffffffffff3e92349bff4dff98ffa2ff30ff1effa9ffffffff393eff989495ff46ff48ffb4ff80ff9cff38ffa7ff4c49ffffffff3750944bff9187ffa0ff2d58ff8dffffffff46a2ff95ff9bb1ff2dff39ff9aff3dffa9ff55ff43ffffff3f40ff4d94ff1cffffff47948dffa6ff79ffa0ffaeff99ff9cffffff4fff999484ffffffff824692ff8dff47ff97ff94a4ffffff953fffffffff5affb29440ff3dff58ff46ff4bff438dffb4ff4affffffffffa080ff3d3f91ff9484ff4f50ffffffffffff2b4aff46ff3e8a4f3cff2fff54ff48ff4bff43ff80ffffffffff3e4fb18aff4395ff31ff58ff, 0xff4dff40ff04ff33ff37ff43ffcaffffffa9a4ff99ff9cff4c82ffc7ff4bff79ffa3ffffffb1ff9a5aff50ff39ff4dff43ff47ffa2ff37ffb494ffacffff4c98ffffff94ff9cff41ff50a9ff47ff3742ffffffffff40509b94ff9849ff924fff2d8756ff46ffff53ff30ffffffff4faa9dffffffa3ab47ff2fff38ffbfff973bff45ff54ff3dffbcffffffff92aaff94ff9cffffffff9f4b9c50ffc9ffbfff46ff45ffa5ffac53ffccff2fffa793ff48ff80ffa9ffffff94ff9aff92ff5653ff4d91ffa6ffff28ff39ff47ff41ff1bffff9bff41ff3950ffffffffb1ffaeffa698ff9cff52ffc5ff80ffa297ff94ffffffba989affb3ffbdffffffffffffb4ff, 0xff53afff5aff39ffbfff2fff9791ffb4ffffff4297ffc1ffbbffb1ff14ff25ff5affd7ffcaffdaffcdff27ff48ff52ff9fff41ffffffff9aa4aa55ff45ffc7ffa9ff35ffffffff48aa55ff52ff17ff68ff92ff27ff359dff40ff91ff5093ffffbcffa1ffffff414fff4dff35ff52ff55ff47ffffa1ff4fff47ff9fff39ff9bff52ff45ff2cff21ff35ff4d25ffc4ffbd42ff54ffffffff9b4fff9f35ff4749ffff479dff98ffffffff34ffbf53a4ffa8ff49ff9530ffffffffff3a539c34ff4dff3d91ff50ffb4ffa982ffffff9d9cff50ff9480ffff2bff43ff49ff92ff30ff4bffffff4792ff9742ff5aff99ffffff9bff973dff41ffb1ff39ff3aff80ff47, 0xffa3ffa6ffff3335ff9fffa5ff1bffffab4dff3fff54ffffff3eb1ff4d49ffffffffff379b4d97ff1eff34ff4aff29ff9aff3fff1b50ff0c94ffbbffffffffff49ff4dabffa59bff9594ff9a8affffffa3ff95abff50ff54ffa5ff4984ffffffffffffffff3f3c4dab33ff4cffaeb1ffa6ff29ff49ff50ff993b98ffffffffabff50ffa91aff2fffb2ffa49479ffffffffffab3c4dff40ff35ff4cff41ff8aff49ff3fff84b1ff2fffb9924fffffff3bff4dff50ffa794ff9affa9ff8a4b87ffffffafa3ff97ffaaffff47ff97ffadff9fffa5ffa8ffdaff4bff9cff44ff3542ffff47ff9cffb8ffa4ffacffaa9dffffffffffab949dffa9ff50ff4dff3d47ff, 0x93ffffff4dabff9dff83ff48ff54ff22ff9bff30ff9affacff93ff2fffa9ff97ffa391ff79ff98ffffffff53ff4dff4fff9bffb9ff94b197ffbfffff9895ff68ffb7ffbdff1bff4affaaffb4ff83ffffff414fffc8ff38ffffb4ffac98ff9aff68ffffff4fb4ff9434ff79ffffffff4897552d9dff2fff45ffffffffffff9a33b1ff98cdffc0ff9dff4bff3e4fffffff9dff944fff3fff98ff2dff4c95ffacff48ff7949ff918affffffff3d9849ff35ffff9aff94ff9850ff3eff48ff14ffffffffffff9affad4cab98ff9497ff2bffa4ffff4cff97ffadff3eff68ff28ff38ff503dffff978affaaff48ff84ff493bffffa4ff95ffffffffff40ab3eff4a3d, 0xb1ff3892ff5a49ffb6ffff5a90ff2551ffffff519dffa0ffffffffff4eff5aabb1a090ffb6ffa6ffff5497ff4affa2ff26ffb3ffa1ff87ff504f8358ffffa7ff9fff4fffffffffffb1424fa1ffffffff414f9dffabff3eff49ff50ff3dffa1ff2dff2fffa7ff539594ffc4ffbbffb9ffb7ffa6ffffffa3ffaaa4ff3bffb1ffffff4fff4d42ffa494ffffffaa41ff4f9dff38ffffffb1b2ff4fffffffffffaf3dff4dff414fb1ffffffff4a424fffa9ffb4ffa7a394ffb7ff38ff4cffbbff2fffa48483ff48ffffffffff835241b1ffff3455ff1cff2bff22ffa6ff68ff30ff35ff99ffa9ff9fff9bffa1ff4aff40ffffa448ff2fff38ff4cffffa095ffffa5a3, 0x9affa2b4ffffff9d9a54ffa6ffff9a4cff46ff38ffc3ff29ff44ffc0ffffffffff5447a0ffa3c492ffa1ffffff44b480ff95ffffff91a2ffa3ff1effb4ffa8ff96ff97ffccff4bff5aff4affa7ffffffb4ff9244ff49ff9895ffffff4797ff9affa1ffa3ff923aff9dffffffff9ba1ff47a08057ff56ffffffffff96ff4e973ca2ff92ff54ffff4b9affb3ff95598dffffffff9a4751ff54ffffb457ffccffd9ff39ff4bff1eff37ff34ffff4495ff5690ff53ffffffff904b49ff9dff47ff97ff93ff50ff4cff91ffffff92ff414954ffffff49ff939d56ff25ff80ffffffff4bff929c2cff87ffccff3dff5aff30ff54ffa1ff33ff56ff80ffffffffff9f47, 0xffbbaf3d53ff59ff5791ff3f845aff44ffffacff99ffffffffff4db4ff9c98ffacffa7ff9b9679ffffff3bff3d4ba9ff4affa5ff80ffffffff9c519bff98ffabffbbffb1ffaeff1eff4affa5ff92ffffffae98ffacff965aff25ff44ff34ff54ffffffffaaab9cff54ff9affa9ff51ff5aff99ff96ff925797ffff3eff50ff97ffffffff44b49aff9cff4aff1aff96ff9857ff46ff33ff5a95ffffffffffac5affa2ff9aff4598ff923bff54ffffffff45ff2dff39ff3bffacabbfffd5ff97ffffffaeab9aff23ffcfff14ffffffacff9aab98ff50ffffab96ff95ff37ffe0ffffff9847a2ffc7ffffff9caba8ff5aff99ffa357ffa5ff46ffa991ffffffff9d, 0xff93ffffff4b49ff3d8dff51a4ff91ffffffffffffffa934a4ffbc9aff92ff984fffff9730ff2eff4aff45ffc687ffffff414fff4290ffff2f91ffb4ff31ff9dffffffffff9d4fffaa90428affa6ff9effffff503f8dff59ffff41ff9aff92ffffffffff4dff9a9b3dff3c4fff3fff41ff95ff9dff51ff428aff50ff4aff31ff96ffa6ffffffffff95a73fa0ffb1ffa3ff9d8dff7949ff9354ffffffff9b4bff98ff4096ffabffaeffff92ff97ff40ff9142ffa4ffffffff4d9b96ff3d54ffa5ffbfacffffffffb1b2ff4baaff4fffa1ffff4154ff1affacffd0ffffa190ff4aff3eff50ffb3ffb4ffa8ff4effa6ff22ffb7ffa5ffffff9f5193ff4dffffffff, 0xffffffff1f964eff5447ff9fff40ff4691ff9eff4fff50ff9384ffffffffffffff3d4fab98ffaa8aff9fffaeffa7ffa1ff83ff8dffb297ff9aff93ffffffff9b98ff34abffb2ff1fff51ffffffffffffb134abff383bffa1ffb24f97ffffffb19724ffadff45ff4bff14ff40ffffffff3e513cff3aff249dffffffffb19bff9effb8ff984fa0ffc6ff93ffffffffffab9a95ff3bffa3ff9dff573c8dff9fff56ffffffbbff9dff909affff3497ffadffb0ff40ffff9d8dffa7ff56ff50ff9383b4ffa6ff92ffffffff95ff96a9ff3bff42ff92ffffff9897ff92ffb1ffa5ffa34dffff4257ffaeffbf87ffa0ffffff3aaa90ffa6ffb3ffa1ff59ffb4ff9eff9d, 0xa1ff959cff91ffffffffffa92dff9b4897ff98ff95ff22ff4fffffff919cffffff9143ff9795ff92ffaeff93ffc0ff4bffffff97ff3c354fff8da1ffffff97ff4f3cff4bff47ffb2ff9112ffffa2ff97ff3affb2ff95ffc6ff43ff10ff4bffaeff4fff9a804cffffffff9ca9ff97ffa0a1ffffff9a97ff47ff48ff9580ffffffff399b32ff4bffa1ff954fffaaff2a4effffffff97803cffffffff9a3c9bff93ff48ff91ff4b435457ffa5ff9fffffffffffa9c0ffa29ca0ffff9cff4e4fff3dffff54b2ffaeffc7ff80ff3affa5ffffffa24eff549affffffff3c4f4eff3fff48ff4cff9f95ffffff57ff48a08dff47ff40498affffffff485795ff3bff9fff, 0x54ffffffb1ffb2ffc7ffb5ffa0c392ffa6ffcdffafff989bff9fffffff5490ffaeff36ff46ffc7ffa5ff33ff38ff3eff40ffd3ff2aff2cff9fffa6ff51ff3cffb0ff9895ff47ffadffa2ff50ffffffff95ff43a95791ffb4ffffa2ff51ff9aff9bff9eff2fff92ffa4ffffffff4c93a04bff1fffa6ffff93ff9254ffffffff3aa4ff499eff90ffa1ff50ffff3fff4954ff93ff2aff3cffbcff9648ffffffff49479aff91ff9756ffffa0ff54ff92ff9aff9795ffffffff38ff4c48a0ff56ff3aff97ff51ff91ff3bff39578dffffffa4ffa297ff91ffa080ff9cffffffc3ff4fff2397ff1bffafffff4f39ff27ff3fff40ff91ffff974dffffffaaff97ff3aff, 0xffffffffffffa14c4f9257ffffffffa948a4ff3cff]
private lemma ok0 : checkCert 0x48036000000000000000000000000000 0xb40c8009000000000000000000000000 10773 10 code0 = true := by
  decide +kernel

private def code1 : List ℕ := [0x4bff67ffffffffffa0ff462748ff3a91ff41ffff49ff4163ff4bffa7ff4aff39ff45ff31ffbbff50ff99ff95ffff87ff41ff58ff4eff49ff475bff3bff56ffffff39ffbdff63b1ffffffff4542ff5694ff9aff487467ffffff41c2ffb7ffa0ff49ffffffff9a4a351dffffffffff38ff44ff39ff931d56ff4cbcff74ff31ff58ff45ff48ffffffff564299ffa04e67ffffff91925cff3affffffff45a3ff3949ff5cff4cff95ff745fff3bff47ffffffa9ff9dff42ff3dff9bff74ff46ff1cff3aff67ff4effb8ffb3ffad87ff92ffa06351ffabffff4aff5fffffffa2ffb35fff6affb6ff93ff92ff5affbb95ff5cff3bff9bff91ff9dff50ff47ff63558d83, 0xff4cffffff934cff475cffffffffff3aad3750ffbcffb3ffff504dff28ff5cff23ff9eff1cffff3cff2c49ffd7ff2aff44ffc5ffffffff4452ad3dffbdffffffa0ff9c4e41ffff37ff53aa63ff58ff43ffffffffffffa89535ff58ff3d39ff49ff4568ffffff45ff95a25cff90ff3fffa3ff52ff5aff4aff9eff4dff94ff4e5bff48ffffff3758ff35ff6aff34ffbdff13ff66ff3fffffffffae92b3ffabff4aff51ff29ff93ffbcff47ffa9ff45ffffffffff26a942aaff665bffff4a5aff3bff4eff9dff50ffffffffffff9d4244ff2654ff66aaff4eff94ffa8ffbdff49ff5a6341ffffff90ffa0ff9bff44ff26ff9eff9c54ff9348ff43ff5c5591ffa7ff, 0x9effa0ffa4ff92ffa2ff2aff56ff38ff5094ff96ff5aff9379ffffff41494eff99ff5c5995ffffffb1ff96ff41ff4842ff5aff4cff97ffb8ff1aff12ff56ff3bffffffa4ff49b1ff5659ffa9ffb4ff1cffb0ff58ff66ff52ffffffffabff8d1b52ff5aff4cffa4ff34ff48ff1cff44ff58ff37ff5cffa395ffacff4affaaffffff9cff4a5999ffffb29dff43ff4fff53ff5b748bffffff4ca9ff35ff49ff9cff37ff48ff41ffffffffff9741354aff45ff52ff4eff4dff4cff445bffa4ffd7ff3bff74ffbbff51ff9dff4fff5cff50ffff54ff49ffa9ff90ff92ffff92ff445cff4dff3bff50ff4fff99ffcfff4eff976bffff95ff3dff49ff37ff45ff68ff5a, 0xa99cb1ff5cff9d35b3ff4fff97ff29ff49ffff49ffa2ff58ff5bff41ffabff97ff11ff35ff54ffffff5638ff42ff44ff46ff2c5cff48ffffffff9cffa9b59eff35ffa3ffd0ff4fff43ff97ffabffc1ffb1ffff37b2ff2dffffffa9ff91353aff5b6aaaffffffff9139b1ff2dff53ff3aff3dff2bff4fff4e505dffffffff389cff8dffa2ffa0ffffffff9e46ff2cff38ff5639ff6aaaff48ffa4ff5aff4c5f79ffffffffff4aab94ff45ffadffa7ff92ffa0ffaaff4dffff52a2ff35ffb2ff485fffffffffff9452a0ffb25f8dff96ffb0ffa4ff5affffffffff3c668dff5a5f49ff53ff97ff43ffffff3cff484968ff50ffff544cff29ff4fffffffa7ff5fff, 0xff92ff3fffaaffffff48ff47ff4dff595d96ff4affbdff5bb3ff49ffffffffad63ffa0ff48ffbaff29ff4aff96ff93ff5cff4cff68ff5fffffffb7ae4dff35ffff4549ffc3ffb359ff5bb991ff4fff67ffffffffffac4effa2adffb3ff5c5999ffffffaaffb3ff66ffa2ffacffcfff49ffc991ffffaca9ff2aff82ffb4ffc3ffd2ff93ff92ff4fff97ff67ff509d9effffffffa2ff6687ff37ff5fffa335ff58ff3bff46ff38ff4eff54ffa0ffffffff3d5fa9ffffffffa9b2ff5848ffffa244ffffffffffc04194ff58a246ffffffa252a0ff5cff92ff9eff5bffffffffffff8d31413852ff4eff5bffffffffff52ce9ca9ffa391ff92ff9effb4ffffffff5b, 0xd7ffaaff5cff25ffacff52ffa4ffffffffffaa58ada2ffa0ff5aff90ffb9ffacff96ff48ff52a3ff49ffffff96ffaa27ff38ff5da7ff9c47ffffffffff549446a7ff9cffadff52ff4cffa25979ffffffffffad47ffb3ffb452ff4cff92ff49ffa0ff4affb9ff4dffffffff964756aa5fffffff6a90ffa2ff97ff92ff455cffffffffb94794ffadffab66ff93ffffff3fff45ff4752ff49ff4aff2bffadffacff56ff48ffffa94cff53ff43ffafff41ff5c59ffffff5dffad2dff4d5bff4eff50ffffff4dff5dffaaffb5ff50ff59aeffb7ff66ff63ffff59a2ff68ffffff5cacffaaff5fff52ff6affa0ff63ffa296ff93ffffffff59aeffa35dff4dffffb7ad, 0xff90ff4effff4eff4da3ffceff34ff54ff1effbcff44ffa2ff5563ff9d91ff4bff879b84ffffffffa0b9ff4b4dffffff49ffb947ff52ffcfff3bff4cffab5fffff4163ffafff2cff67ffff46ff5dff67ff41ffffffff5dffb1a0ff96ffa2a749ffffff5dff94ffadff495fffa252ff3cff43ff5659ffffffffffff46aeb3a3ffa25fffffffa05fffadff4dff68ff5aff4cffc5ff5cff48ffa259ff42ff56ff5bffffffff9446ff58ffcaff96ff5c5fffffffffff4858ffa3ffafa2ff8dffb05fff59ffff54a0ffaeffb1ff56ff4dadff42ff50ff49ff5b5d91ff97ffffffffff4947a7ff91ffb1ff535dff639dff4fffff5cffffffffff39ff5da291ff5aff96, 0xa3ff41ff47ff9493ffffffffa9ff44ffb3ff6695ff47ff4d5dff4cffa7ff48ff56ff3dff68ff4fffa3ff49ffaaff51ff67ff639dffffff6bff5992ff3aff4aff41ff56ffaaff95ff5bffa7ff90ffff67ff55a9ff52ff53ff66999effffffffffff4d38ff4856ff54ff4eff5aacffbfff4cffa6ff94ffff9c49ff46ffa267ffffffff54ffaaa05fffa995ff42ffaeff50ff47ff43ff2eff52ffafff97ffa3ff63ff9dffffffffff2ca89c52ff68ff44ff4cff93ff56ff5aff48ffffffffff56293d2bff35ffffff473cff4849ffa2ff68ff4c59ffffff51ff4835ffbcff4755ffffffa84cff46ff52ff5fffcfffc9ffafff97ffbeffb6ffffff49ff43ff513aaa, 0x53ffcfffa8ff92ff45ff56ffa3ffffffff4ea9ff9456ff4dff3149ffffffffffff384eb52d6dff97596bffffffa052ff4affaaff5aff48ff68ff54ff56ff82ff92ff96ffabffffffffa85259ff51a2ff4cffffffaa4aff54ff92ff66ff82ff44ffffa25255ffa4ffffff495da3ff93ffa75f95ffa6ffffff5952ff4aff5bffadffa4ff31ffb4ff4fffa0ff48ff4dff53ffffffffffa244a9ff18ffb46dff37ff4dffa3ffff4449ff9cffa8ffa4ff53ffffffff52a9ff3d2d59ff56ff82ffaaffffffff3852555fff4cffff445bff41ffffa9ffb3ff59ff5666ff6895ffa6ffacffffffffffff5f51ff59b5b0a0ffadff68ff66ff67ffaeffa7ffafffa6ffacff, 0x9cffa4ff49ff41ff97ffffff2d44ff4dff5dff56ff54ff4aff49ff43ffff3c59ff4694ffffa8ffa4ffaa55ff9366ff51ffffffff43ff5ba9ff1aff4dff36ff4fff9d50ff49ff66ffffb54aff53ffffffff35ff42a2ff5aff4fff93ffa36dffffff3aa443ff2fff56ffb9ff44ff41ff23ff4aff494eff9268ffffffffffb6ffb0a0ffa9ffa3ffa891b3ffffff52415bff45ff43ff49ffff42ff43ff90ff48ffa8ff3aff46aaffffffff22ff2c424aff4e51ff97ff4fff99ffa4ffffffffaa34ff4dff415b55ffffffa8ff5542ff935affabff4c6affffffb555ff97ffa4ff93ffffffffffffa24439ff3dff3b4effffff443954ff2fffb4ffb7ffb3ff946da9ff, 0xff539b87ffff5dffa3ffffffffffffff3aad593b63ff5fff48ff82ff56abffafff4dff51ff5dff55ffacffffffffffffb99c5f9452ff68ff36ff1aff31ffb8ff4ca2ff49ff12ff5aff97ffffffff5f475dff6da391ff4bffb2ffa7ff93ffffffffff515391ff5dff68adff93ffb2ff94ff55ff67ffa79dffffffff6bff5954ff5aff55ffadffa26799ff5bffffff5542ff46ff4eff96ff26ff97ff5bff54ffffff5bff91ffa9a2ff9dff38ffb6ffc9ff97ffffffb339a8ff2eff3aff26ffcfffa4ffa3ff21ff9344ffff4ea7ff4fffb4ffc1ff43ffffffb34e53ffffffffff5296484eff43ffa2ff94ff5459ffffffffb9384e49ffffffff4a3affa8ffb2ff5b, 0xff4aabff3dff97ff51ff4cffffff314eff4aff39ff2eff82ff28ff37ff43ff4fff48ffffff943dff8dffa6ff44ff82ff9cffac99ffff39ff984c67ff35ffffff9442ffffffff503d994bff52ff3cff4cffabff4e5affff94ff39ffffff354bff4f99ff52ff4c66ffff5aff4c63ffff44ff96ff11ffffffffffa29867ff68993dffffffff99689648ff82ff9affbfffd14dffffffb5ff5aaaffb3ffff49ffa44cffb4ff97ffff42ff66ff9cffaa6895ffc1ffffffff4ca9ff8d66ff31ffff3951ffbdff82ff46ff52ff43ffa7ff49ffff4463ff42ff48ff9447ffffffff96ff6339ff31ff51ff3dff49ffa74cff94ffff9699ffc2ff46ff48ff2bffc1ff956b6d, 0xffa2ffbfff58ff48ff52ffc5ff50ff98ff8dff2dff4eff68ffff685bff66ffff4e6dffabffa8ff43ff3bff4dffb3a7ffffffffff6aa8ffabffa2ffaaff393d91ffffffff4ea291ff3997ff15ffd1ff23ff1dffc5ffffff97ffabffaa9143ff50ff6bffa7535d95ffffffffff4c4267ff98ffa7ff9dff5f4dff95ffffffffff9c58ff9dff4245ffa649ffffff54ff4d9d67ff1aff2dffbcff50ff66ff4effacff43ff47ffafffa3ff97ff415dffb3ff4fff5bff4aff53ff9974ffffffff9d49ffb1ffbe98ff4bff54ff58ffc2ffd9ffb2ff82ffceffc5ff47ff50ffa3ff99ff48ffffffffff3d424cff47ff4d6351ff52ffc1ffa7ffff635fffabffb3ff95ffff, 0x9866ffabff54ffffffffa9ff49394cff94ffffffff94a699ff495aff97ff91ffb4ffabffa4ffaaffffff9cff96ffa2ffb2bbff5aff98ff9dffaaffa4ffa8ff97ffbfff4effffffff5117ff4ea2ffa4ffa8ffaa4dffabffa768ffc26dff53ffffff5cff2cff45ff68ff4cff5a915fff6bffffffffffffff23ffa629bb6ba949ffffffff48a2ff9c5f91ffcbff8dff4dffc5ff35ff50ff4fff5bffffffff4ea99cff8dffffffa9ff4e41ff35ffbbff2effb6ffa4ff37ff48ff43ffdcff45ff44ffa8ff98ffbfffffffff5ba99a8dffff435cffff424f96ffffffa9ff4e3dff43ff5bff98ff4fff5c6affff485f68ffffffffff5ca6a9ff9449ff9aff3affb2ff44, 0xffffffffff12ff4effa73746ff4bff4579ffffadff4691ff0cff35ff47ff39ff20ff68ffff9743ff106aff3aff50ff52ffffffffff9c964cff46ad63ff4aff56ff58ff5aff66ff49ff9953ffffffffffa2adaeff9cff96ff5dffffffffff5145ff53ff4cff5aadffabff4dc7ffdfffd33dff1bff5cffffffffffa2aeb9b1ffab4991ffffffae91ff9affffff4c6aff4d53ff28ff66ff1bff1cffacff41ff49ff4bff5dff39ffa6ff1d795fffffffffb1a7ff9763ffffffffffff47aeb994ff979d5dffbfffb3ffa2ffcaff39ffbcffff9499ffbeff5f6bff4fffffff42a2ffa9ffa8ff98ffaaffd2ff43ffbfff9cffffffff68ff5a91356affb2ffa6ffa7ffff, 0x973a47ff52ffffff4cff91ff49ff4dff59ff38ff93ffe4ff74ff54ffad9a66ffffffff9d49275cffffff49ffa8595f56ffa2ffa6ffffffff3aff5868ff35ff47ffff9166ff54ff496dffff51ff494dff74ff5cffffff56ff2749ff3b5fa3ffffff5a9affa0ffffff48a2ff9768ffceff46ff55ffc1ff37ff90ff92ff58ffffffffffa07455b5ffa7ff5aff68ffb1ff3dff2cff595f95ffffff4992ff4cff5aff66ffa7ff5fffffff92494dff67ff3fff68639b8dffff79ff45ff41ff11ff68ffa3ff63ff5affff4aff3aff4eff5aff4cffffffffff9c9663ffa291ffffff96918dffc9ffff91ff8d97ff47ff9dffffa279ff543dffff9da7ffbfff5d4dff1cff, 0x79ff43ff5c59ffff5574ffffa2ff98ff68ff59ff4cff51ff5affffffa0ff9aff984cff54ff3fff28ff44ffa2ffd1ff1cff58ffd2ff5cff6aff90ffa6ff39ffffffffff2ea05459ffa292ffc5ffff9affa05a79ffffffff3746ffb4ff49ff48ff3aff35ff54ff414dff5dff51a3ff93ffffffffff45ff46abffb339ff79ffa6b5ffa0ff49ff98555f95ffffffffffa468ff9359ff35ff54ff44ff5167ff1dff49ff29ff55ff6aff4dffffffff3bff59a0ffab915fffffffffff97ab3967ff51ffffffaeff9a4cff99ffffab92ffff4868ff3fff96ffffffff3f689a49ffff48ffa891ff1dff4bffad59ffffffff3affa8689affb2ff99ff92ff37ff9d4dffffff, 0xff4297ffd7ffbbffa34dffffffff41b3ca66ff27ff54ffffffff66a097ffb3ffb5ffbbff93ff1effb7ffd7ff44ff5055ffffffff443937ffff96ff45ff6aff4dff54ff3741ff4effffffffff9a4eff5298ff5041ff3997ff5cff46ffffa949ff43ffffff97ff50a055ffffffb9b1ff49925dffffff4d98ff2cff4479ffffffffffffa298bbff9366ff5bff3f2dffff4aff4cff4937ff90ff54ff43ffffb355ff4eff48ff3dffffff37ff48ff68ff3dff43ff44ffb4ff97b1ffa95dffffffff984cff5ac7ff35ff43ff97ffa7ffa0ff5dff373bffa3ff516dffffffffff4eff3a39ff49ff66ff4aff52ff3bff51ff3fff46ff48ff932d6dff45ff92ffff9aff45, 0x4766ffa4ffb3ffadff96ff50ff4eff4cff5c7959ffff9affa9ffafff93ffabff59ffffffa0adff45ff47ff4dffb3ff685dff4cffffffa84cff5aff9256ffbfffffffffff6aff5c45ff685dffa6abff4cff5aff3dffffffffffae6affa25dff56ff90c7a7ff63ff35ff39ff3fff3cff37ffffa84dffc5ff5149ffa4ffff46ff58ff45ff2aff52ff1cffa8ff4aff4c55ffffff52ffbeff4aff5494ff5cff96ffafffffffffff3fafaeff4bffaba8ffa4ffffab9affff3da7ffb8ff34ffdeff4aff96ff544cffffff664cff4aff54a0ffffffff3faea7ffadff9affa4ffa092ff90795f98ffffffffff4c392d2cff23ffffc0ffa3ff93ff97ff6affd741ff4effff, 0xff63ffffffff5ca856ff79ffffffffff5bff91a04e6affa2ff58ff9affa4ff79ff925dff74ff54ffffffffff5bffa631bbb9ff56ff97ff5567ffffffffa06aff549763ffff49ffffffff505bff495dff79a0ff58ffa8ffb3ffffff425dff7996ffbfffb7ffffffff79b9ff495dffff9256ff3fff3bffa8ff3cffb7ff99ff3dffa4ff4bff41beff5aff63a74dffafffffffffb83a5affa8ffffff46ff4cb997ff96ffffff66a891ff26ff90ff94ff54ff92ff3fff9affff54adff52ffffff6691ff49ff5aff5441ff4dff2eff45ffffff9256ff5cff50ffff4bff9aff91ff49ff5068ffa6ffbeffffff9a244effb3ff54ff525dffffffffa73cff4aff3aff38ff, 0xffddff3cff38ff82ffafff3fffa0ffbdff41ffff3bff4d35ff2dff68ff45ffff4549ff63ffabff51ff74a3ffffffbfffadffb1ff4cff3aff49ffb8c0ffdaff96ffffff4152afff51ffb2ffffff44adffaf79ff90ff37ff2dff4bcaffffffffffffff47412791a3ffafff74ff49ff63ff45ff59ff68ffabaeffa0ffff46ff24ff38ff52ff595dffffffb158ff5248ffffffb3ff3b794bffa4a2ff5affffffffff5459ff52ffb994ff96ffafffff59a0ff5aff5c79ff74ff63ff45ffabff90ff82ff4ba7ffffb3ff48ff41935f92ffa6ffcdff6affffffa945ffffffb954ff49ff56ff5d66ff3fffadffb7ff42ff22ff97ffffffffb949ffa95d68ff74ff5cff5a, 0xff4bff55ffa067ffff48ff4c5fff46ff50ff5affffff5aaeff4263ff9dffb8ffff49ffffffb1ff56ff415bffffff5b4163ffb2ff23ff74ff54ff48ffbfff55ffffffb9ff74a0ffa367ffff41ff49ff74ff3dff4bff99ffff48ff4b67a74dff43ff93ffafff6dffabff79ffffff4999ff96ffa2ffa0ff9affffff49ff46a4ffa0ff54ff4cff9affa26dffffffff3a49ffb3ffadff9a5d91ffff50ff5479ff3cff52ff41ffff546359ffffffff59ffbfffadffbcff94ff14ff44ff35c0ffdaff1791ff74ffffff9a41ffb1afff37ff2dffffff37ff44adffaf79ff51ffffff465dff79a4ffaeff4bff58ff56ffffffff3bbeff9679ffbcffffff4dff9137b1ff2f, 0xff4cff48594dff34ffabffa3ffffffff4368ff3456ff50ff46ffaaffa3ffbcffceff44ffa2ff4aff52ff4cff546dff97ff4effffff92aeff9effacff37ff9dff66ffb6ffffff5fff5046ff92aaff90ffff534eff9aff6863ffff9255ff58ff5c9bff5bffffffff55a9ff9b5fff53ff6aff9dff5bffb1ff6dffb8ff4effc3ff4cffffffff425dff66ffb7ff48ffc068ff46ff52ff55ffff58ffb1ffb5ff484cff4effff48ff5dff44ff4eff59ff6d53a2ffffffffffffb0ffa2385f55ff6a23ff3affa9ffa3ff5cffffffff6aff5c535d98ffb1ff4eff50ffff925bff29ff9bffff536dabffffffffa9ff53ff9baab5909591ffffffffff4d9a56ff5dff45ff42, 0xff49ff48ff58ff5c9bff4167ff5bff559992ff66ffa2ffffffffff476d5dff6353ffff4c68ffaaffff9dffa86aff28ffa3ff58ff49ff45ffffffa3ffa8ff4cffabbcff58ff3a5fffff6699ff55ffff5dff55ffffffff48ffaf5dffaaff54ff93ffb1ff4cff56ff9c5fffff686dff4eff4dff97ff63ffa3ffbcffffffaa97ff5f53b9ffffff39ff5d47ffb5ff5fff37ff4dff15ff55b3ff3dffffffff545dae9dff999effc0ffffffffffffff36ff38ab589c55ff51ff68ff4cff56ffbcffff47a3ffafff5cffffff55b3ff479e5fffff636dff2dffc5ffffffff9c3db3ff47ff5c59ff97ff9992ff43ffffffffff9c4c3aff48c0ffbfff98ff47ffc7ffffff4a, 0xffffffffffffffc0ffabaa56ff4e99ff63ff53ff529bff93ff596dff5cff5bff5fff97ff5dffffffffb7555fff6aff26ff9bff51ff6dff5bff58ff4eff5cffa7ff59ffffffff44ff415d97ff6d53ff9995ffff53ffabffffffffff4155b1ff496b5dff58ffa7ffff5fffffffff42ff2950ff44b1ff49ffffb3ffaa5fff4dff51ffff445bff4f55ff41ffa3ffffff49ff9eb0ffa4ff44ff90ff58ff5bff4dff51ff595c95ffbcff67ffffffffffffff593d6d56ffa3ffab]
private lemma ok1 : checkCert 0x58014000008000000000000000000000 0x8000a40e8000000000000000000000000000 6327 9 code1 = true := by
  decide +kernel

private def code2 : List ℕ := [0x4bff8affffff92ff324dff35ff8a54ff48ffa7ff8dff51ffa9ffa8ff95ff4affffff8aff47ff989a494cffffff9b49ff97ff48ff4bff58ff38ff3aff565a87ffffffffffaa93ff92a144ff5aff4affc2ffb2ff23ff3fff43ffffffa14aff5d94ffbcff54ffa2ff55ff4dff47ffffffffaa463aff4aff94ff4cffffff465da2ff54ffffffaeffa2bb92ff99ff1fffc4ff5aff55ff3fff3bff4d91ff49ffffff5dffaeff46a2ff90ffff93ff4692ffff94c2ffffffa291ff94ff464aff1aff9eff5affb2ffffa0ff94ff49ffb0ff3bffb7ffb4ff5aff48ff90ffa4ffa2ff51ff93ff9e5995ffffff47a2ff94ffb2ffa7ff49ff51ffc4ffb4ff4bffa6ffa4878457, 0x49ff344cff38ff47ffffffff37a1b9ff1fffaeff94ff54ff4bff8dffffff3f4c98ffb5ffb2ffff9859ff1aff2affff4c5affff8dff49ff90ffa1ff44ff9bff4a48ff47a0ffff97ffa1ff465dffffffff9d4b44ffffffffff47aaff9d3946ff4454ffc7ff66ff28ff3fff1bff51ff49ff3cff94ffffff4654ff4495ffff3a5affffffa1974cff4d928affffff9894ffffffffff9a5447ff4443ff9bff94ff95ffa3ff4bff4dff37ff25ff3bffffffffff3ba3ff9aab47ff3aff4bff37ff9558ffff54ff4797ff51ffffff9747ff56ff98ff34ff38ff51ff4dff36ffc2ff37ff49ff4b4692ffa6ffb6ffff4aff46ff98ff51ff4dffb699ff48ffa9ffff98ff92ff, 0xff97ff5bff3cffff4a79ffb4ff46ffff93ff95ff46ffb1ff48ffffffff924934ff2bffa4ff51ffaeff99ff48ff46ff9156ffffffaf94ff9a4aa1ffff9effa4ff94ffc4ff9bffb2ff3bff35ff48b3ffff94ffa49837ffffb3ffa1ff9eff59ff92ffffa89bffd0ffc4ff54ffa4ffb9ff9dffafff91ff4bffffa1ff9aff97ff493affff92ffb698ff47ffffa4ff3a484cffffff493aff4affff953fffabff9dffa0ff1affa3ffffffffff4893979e3bff90ff92ff98ff34ff58ff38ff565affffff9bff9549ff9eff98ff4bff55ff3bff3affffffff933cff3bff4dffa1aeffbcff2cff43ff3fff9dff44ffb5ff4affffffa191ff9895ff9bffffffacff432c48ff, 0xff9bff9894ff92ff95a7ffc7ff4effffff3dffb2ff47ff58ff5411b1ffffb2ffa943ff48ffffffff985a3fff4aff3dff3bff47ff84ffffffff9894ff3eff56ff5aff3fffff9fb9abffff9b3dff4092ffffffff989a5aff2bff3dff798aff4eff484dff468749ffffffff4a5446ff44ffa1ffff43ff44ff4bff58ffffffa047ff59ff9146ffffff474629ff98ffd4ffb8ffffffff9d39ff4446ff9aff9eff35ff36ff38ffd4ffccff94ffff4649ff9b56ff51ffffffff9dff94ffae4bff51ff47a1ff493affffffff3a5847ff491bff3cffffff9ea095ff3f92ffb7ffcdff97ffc4ffb4ff48ffffff9eff9148ffff9a56ffbbff23ff51ff1affa6ffaeffb8ff99, 0xff54ff9aff948aff79ff98ffffff519dff9aff94ff9f95ffa6ffffff4b56ff3eff5aff4cff48ff3aff46ff8affb8ff54ff95ffffffc3ff562cff3b37ffff3d4affffffff8a953e3fffffffff9dffa3925647ffffffffffff3ea0484b2fff92ff38ff56ff9aff19ff58ff46ff3cff3aff3dffb1ff3bffffffff2cff3c5aff3eff46ff5479ffff3d3aff19ffffa048ff4e3fffff30ff9a4759ff34ff418dffffffffff3d3a59ff5594ff9dffff4bff5aff92ff41ff4dffa5ff47ff30ff39ff27ff3fff54ffa2ff4aff3affffffff405affa2ff4affa9ff3aa39483ffa684ffffffff4c3effa4ffaaff989affa3ff2bff54ff94ff92ffc3ff47ffff9584ffffffbc, 0x3eff95ff35ff9bff38ff36ff9aff99ff5aff11ff91ff90ff4cff25ff98ff5855ffff484dff33ffabff2bffffff3e44ff4cff4dff41ff94ff79ff3cff3aff2cff4affffffff92c53e51ffffff4dffb4ff55aa83ffa6ffa4ffffffffffae8a98518dff9997ffffffffab92ff91ffaeff4883ff8aff8dffff923aff1fffffff8da0ff845dff4affa9ffffffff94ff44ffadff51ff4e8a5dff48ff4c97ff9affffff51ff988dff84b7473b9dffffffffffff54a03046ff4c47ffffff2aff3747ffaaff27ff43ff5a56ffffffa09d2cff3effff9dff4d41ff39ff3fff3affffff4bff5a48ff41ff47ff56ff39ff3affffa19aff54ff9290ff4affffffff44a048ff41, 0x41ff56ff5dffb7ffa193ffffff47ff9effb4a3ffb890ffb6ff79ff98ffffffff47ff3eb4ffe0ff93a3ff98ffff21ff92ff3eff90ff9a5dff48ff39ffa28dffffffffa0af98ff2cff44ff38ff9aff90ff9bffa18affffff9048ff47ff56ff3eff46ffa0ff99ff9bffffa2ff84aaff9aff1dff33ff98ff8affffffffffaab2ffa092ff94839fff79ffffffffff4ca3ffa4ffa0a1ff9bff79ff988db7ffffffffb43ea7ff9fffaaffa0ff98ff94ff8affb7ffff9f79ff07ff58ff335bffffffffff9f569283ff8a55ff5d2d4bffffff3eff584bffffa0ff3effffffff98ff83a0ff48af58ff9effa2ffaaff9aff11ff4aff90ffff9440ff9551ff91ff35ffff4eff, 0xff84ffffff46ff9f83ff48ff8aff44ff3055ffff8a4eff27ff39ff98ffa7ff5bffffffff46ff3e4497ff4eff84ffb7ffa7ff515dffffffffac55ff46ffa49256ffa6ff58ffffff46ff8aff48ff58ff22ffa151ff4c8dffffffffffffffffaaab33c7a39255ff5bffa7ffffb2ffa456ffddffb3ffa1ff3aff4eff48ff9affffffffa246a3ff5dffa1ff3aff4cff48ff56ff9aff9e91ffffa0ffb8ffa497ffa9ff98ff90ffffffa054ff44ff9aff40ffb8ff4cff2cff4dff3aff488affffffffff905d9254ff28ffb7ff4effffff545d8aff31ff2dff38ff48ffa2ffa1ff9a8d3447ff9bffffffffff56ffa547ff3effaaffa0ffa28392ff5dffffffffa0aa3eff, 0x993bff4a8dffffff974cffffffff402cff4b3d51ff2bff4affaaff46ff95ff27ff66ff47ff5dffffffffffff4394b292ff97ffa3ffaa54ff4eff5affff5ab7ffb4ff44ffffffff24ff30ff4647925dff2aff3affa934ff4887ffffffffb7ffa183aaffb2ff59ffff9399ffb8ffffff9faaffa395ffa5ff30ffa7ffaeff54ff4a84a4ffffffffff8495373effffffff97b14c41ff94ff2bff28ffa9ffc5ff79ff9fffa3ff3cff27ff2fffffff8aff3eff9841ff794dff3affffffffa095ff8affaaff92ff83ffa3ff5d3effffffffa08dff4c3effaaff83ff4affffffffffa0984cff518aff8d97ff3941ff91ffffff4c97ff84ff8355ff272dffffff92ff468a, 0xff9f54a3ff9747ffa9ffa7ff48ffffffff56ffb1475490ff5affff90ff542cff40ff3affffff41ff93a0ff97ff47ff4dff54ff92ff29aaffffffffffffb193a02cff47ff9251ffffff92ff934155ff313bffffffa0ff5bb1ffaab3ffff5aa1ff4affffffa347ff4bffa7ffffffff46a347a0ffb6ff9bff31ffb3ff2effc7ff79ff44ff97ffffffff984eff4cff95ffcfff549aff26ff1aff40ffffff9e4792ffc6ffb6ff90ff94ff3a5bff48ffc4ff99ffa2ff5affffffff97ff514cff4eff379aff47ffb9ff46ffa2ffc4ff29ff1aff25ff3fff40ff48ff3affff93ff485aff83ffceff90ffaeff92ff94ff41ffff9aff511dffffffff9240ff3a2c28ffb3ff, 0xffffffa3ff9bffffff5ab8ffffffb15a9affd698ffc0ffff98b387ffaaffb4ff4aff48ffff9490ffffffa394ff9a83ff9effa0ffaeffffffffffffb8a3ff9a669287ff4847ff40ff79ff4eff39ff3fff99ff84ffffff9e4cff4eff48ff9bffff9895ffffffff95394c8dffff4d3fff29ff99ff28ff1bff92ff47ffaaffffff959184ff9459ffffff489143ff44ffffffffffffff9aa0984cff94ffadff44ff92ffaaff95b197ff83ffff3091ff9bff99ff4355ffffff47ff44ff4e97ff8dffb4ffd9ffbfff9eff41ffb7ff2cff29ff59ff48ff875dffffffffff55]
private lemma ok2 : checkCert 0x48036001000000000000000000000000 0xb40c8008000000000000000000000000 2779 10 code2 = true := by
  decide +kernel

end G14Leaf_H1_H4_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact G14Leaf_H1_H4_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H4_H1.ok0
  · exact G14Leaf_H1_H4_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H4_H1.ok1
  · exact G14Leaf_H1_H4_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H4_H1.ok2
