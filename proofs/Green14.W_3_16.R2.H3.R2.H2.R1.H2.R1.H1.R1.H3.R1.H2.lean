import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H3_R1

-- Credit: @GusEllerm

namespace G14Leaf_H1_H3_H2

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

private def code0 : List ℕ := [0xa4ffc0ffb2ffffff44ff35ff9d54ff68ffffffc1ffb0b25aff3aff97ffa2ff4cff45ff98ffa49affffa7ff9dffa3ffa5ffa2ff45ffb6ffa494ffffff498374ff8b87ffffffffffffa03abaffb318ffa2ffe4ffabb9ffe7ffdaff9aff9dffffffff2641ff40ff425a54ffa4ffffffff8b4d49ffa3ffffffff49ffa34dff37b1ffb9ffabffbbff2fff3bff47a7ff2bff9aff52ffadffb5ff9dff91ff59ffffffffffffa04637b1ff38ff5941ff51ff3bafff5b92ffffff92ff9dff34ffa2ffa9a7ff59ffafff9affb3ffadff9774ffff49b4ffffffffff4dff5b4ea0ff689affb3ffabff45ffa7ff92ffffffffc3ff37c049b1ffaeff2fff59ff3889ff555d8d63, 0xffb9ff51ff91ff9dffffffffa0ff545183ffa7ffb4ff3fff49ff27ff55ff8937ffffffff91ff5b4db9ff9d97ffffffff92ff2aff3bff475a89ffa1ff27ffa7ff37ff46ff82ff5cffffffffff929b26ff4eff2dffa749ff52ff44ff8bff85ff2bffa14dffffff37ffa59245ff5bff94ffffffaeff434d91ffff2951ffff9b97ffafffffffffff5437ff6dafa1ffffffffb2a1bfff46ff5ca7ffd2ff45ffb6ffabff4effa5ffffffffffffa7ae5a49b2ffabff2aff5bffa9ff46ff5cff45ff51ff42ff9d89ff6aff9741ffffff26ff44ff3c92ff94ffa1ff5a2cffffffff3b4d42ff9affb4ffa53aa3ffffccff4eff9dff54ff5aff89ffc6ff52ff44ff3affb4ff, 0xffff54ffa59e9dff3fffffff42ff5429ff3bff68ff9cffff593aff3cffffff415a4effffffff9f55ff4f9dffa9b3ff47ff9eab98ffffff5b4fff41ff5dff2aff40ffffa7ffa0ff68ffb0ffb9ffffffa3b2ffb9ff5bff52ffa0ffab9cff40ffffffff3ab94d9fbfff9dffffffa7a0ffabff54ff39ffc7ffb5ff31ff3eff74ff2fff43ff4fff3fff59ff38ff9fff69ff40ff5246ff45ff4cffff4fff3fffa7ffffff4fff4129ff5d1cff59ff475cffffffffb99cff4f69ff5dff54ff9dffffa3a0ffab9effffff54ff4192ff6aff84ff52ff5aff3aff9cffffff92ff44ff9e475dffb5ffa1ff5bff59918bffb489ffffff8b49ff6dffff49ff55ff89ff4dff6d3f, 0x85ffffffff9ea5ff54ff4eff41a3ffff49ffa93affc1ff42ffffff434dff419cff45ff44ffffffffff9a4eff3aff9e3bff4437ff5aff85ff415d47ffffff3a4dffa5ffabff9c3fff1eff5bffffffffb892ff9eff9cffc1ff2fff9affaa33ffff4d3aff43ff3fff859fffffffae43ffaaffa9ffa5ff9cffff9c9dffc4ff52ffa3ff9fffb9ff38ff2dff5cffb8ff8487ff5991ffffff9eff5da5ffffffff9ea0ffc3ff92ff4cffbca5ffff47adff3aff37ff5da3ffbdffaeff55ffffffff54a3a585ffffffff921cffb6a3ff3aff9bff9effa091ffffff45ff556bff3aff41ff3effb3a9ffffff68ff5a3aff69ffa0ffffffff9fad5affa0ff6bff55ff9c4eff4c, 0x4dff5badffb3ff38ff37ff45c7ffffffffb1ffa749ff549cffc7ff5bffbcff9eff69ff5aff5cffffb0ffb8ffad9fff84b9ffffb0ff3bff45ff5dff5cff9fff5bff9eaba3ffffff51ff9e9fff4fff40ff2affabff2bff44ff6bff41ff5dff27ff3755ffffffffffffa3ffc7a0b054ffc0ff4cffb2a5ffd0ff3cffb8ffaeffc5ffccff84ffaaffffffa5ff47ffb2bfa1ffff68ff4db7ff5985ffffff4447ff6bff3bff83ffffa3ff9cffaaff9affa5ffab9fffffb0ff74a7ffffff9cb9a0ff2fffffffffffb9b2559cff84ff69ffa7ffffb05cff4038ff3cff54ffff47ffabffa0ffb7ffa5ffb0859dffffffff2f5d51ff83ff1dff43ffff9effab55ff11ff33ff, 0xffd2ff4effa4ff6affb5ffb7ffa3ffffff53aaffa369ffb0ffa9ffa59dffffff47adffb9919eff87ffffffff444953ffffae4dffa9ff29ffa5ffff975cffb4ffa3ff87ffffffc043ff53ff9ca7ff3fff31ff5bffffff40a5ff45ff43ff4dff91ff3fff46ff4eff5a59ff54ff47ffad748bffffff5dff9fa5ffa7ff59ffb5ff3fffc7ff41ff4fffabffffffc4ffbcaeff9fffcfffb1ffb7ff6bff45ff52ffa7ffffffffb0ff9fad43ffb1ffa7a0ff38ff5cff9effaaffffffb79ea5ffffa5b3ffffffff9cadffa5ff40ff84ffbeff4cff51ff37ff46ff4543ff5dffffffff5d46a7ff4fb1ffcfffd0ff5cffbcc0ffffffffb0c0a5ffb1ff6bff3bff51ffff51ff, 0x4dff4cff46ff27ffc5ff52ff5cffdaff20ff69a1ffffff5dff4dffbaa1b3ffa5ff5bff9498ff438791ffffffff39afff49ff47ff97ffa2ff4585ff5cff4cffa3ff43ffa5ffff97ffa04dff9cff41ffff5391ff9fffffffffb153ff4dbfff46ffff495cff38ffa369ffffff91ff47ff97ffa1ffbfffaf5dadff5bff3fffffff9497ff3fffff4085ff52ff49ff45ffa2ffbcff5cff5d59ffffffffff49a14dff59ff2fff53ffb5ff31ffff499dffafffb9ff97ff5b69a7ffffffff45a7ff3f59ffaaff97ffff97ff9cffa54dff6aff9fff53ffff394fffffffff92aeffa5ff4dff544fff59ffa385ffffffffa54d4fff47ff975dffffffffff5d5297a1ffff49a7, 0xffff975154a3ffffffffff3f4d593aff949cffff46ff52ff4e559b84ff74ffffff4749ff84ff3fff6aff46ff97ff9effa5ff4dffffff9dafff97ffffffaaff97ffa2ff9eff3f6db1ff5cff49ff2fff4d41ffffadff45ff55ff9dffa9ff54ffffff519dff55ffafff38ffa9ff54ffb1ff4dff3f94ffc5ffa5ff5bffff9aff824effffffa16dff97ffaaff9dffafff4eff52ff493aff9e9c83ffffff4553ffffffffadff319dff45ff4effb153ff74ff94ff4dffffff5244ff9dff9cff84ff94ffa2ff4cff3a6dffffffff9cc5a9ffadffa1ff4dff5cffb16983ff1dffb6ff85ff5dffff4cff69ffffffff5139ff9d3753ff27ffcaffc1ff1fffff5dff51ff9dff, 0xffcaff2aff38ff5cff54ffa9ff43ffb1ffa5ffa2ffafffffffffff979c98b9ff3f59ffff9c4effffffff5dff555397ff4dff54ff37ffdbff2fffa9ffa3ffafffb3ffffffa2539dff9aff3fffa59eff9fffffffffff6d9c51ffabff9fff49ff59ff4d3affa3ff54ff55ffbcff4e9bffffffffa1aeffa5ffffff4dff4954ffaba3ff40ff52ff4cffd092ff98ffff599eff5cff55ffd8ff94ffa2ffffffa253ff47ff97ffff973bffa3ff49ffff974dffffa1ffa298ffff53ffa29eff55ffb15dff9f85ffffffffff51479cc7ffafffbcffffb74dff2fff85ff43ffa3ff97ff9fffffffafaaffa3ff4dffabff9cff43ff9fff4cff5aff97a1ffffffa29759ffffff, 0xffffff5aa4ff9aff9cff9bff54ff9dffb6ffffffff52ff3aff9bff513eff4c4d98ff46ff3bff6bff426dff82ffffffffa2ffa369ff3bff4dffff51ff4d9dff4398ffa4ffffffaeff5aa48485ffffff4dff9da1ffdaff9cff6dff6b5dffff53ff5d74ffffffffff9cff49a7ff9bff40ff52ff3bffa4836dffcfff2fffb3ff43ffff5247ffbbff5cffa2ff6bff74ffff83ff43ff6d45ffffff98ff9b53ff4dff45ff39ff4fffb4ff84ffffff42ff5a546dff38ff9c9dffff9bff47ff6bff45a5ffffffff986bff389d5dffffffa253ffffffff4d5a6dff53ff9fff369bff2bffffffae5aa4859487ffffffffffff9dff9c51ff6dad3a53ff55ffbcffa3ff5bff2f, 0xff37af45ffb7ff4dff59a1ff2fff3fffa9ffffff9e92ffc0ff46ffa9ff5cff55ffb49b39ffffffffffafc029ff4d92ffb4ffa1ffa0ff9effffffffc03f92ff4f45ff44ff6aff47ff98a5ff6dffffff402eff49ff3fff47ff12ff6a546bffffffff40ff4253ffb2a1ff6bff4dffffa1ff4da0ffb0ffff97ff49ff3bff4d59ffffffffffff9752b49dff59ffafb9ff51ff18ffb2ffa9ffffffffff9db4af53ffb6ffa0ff4fff4dff47ff36ffa9a1ff49ffffffa1b2abffffff40ff2e52a5ffffffff9d531aff59549effffb9ffa1ffabffa5ff59ff4da4ffffffff5aff4daeffb0ff9e54985d85ff9a94ff74ffffffffa9a4adff4dffffffa4ff989b9dff6bffcd, 0xff42ff4dffa5ff45ffffff37aeffa547ffb0ffabffffff3b3749ff2f6bffffff4dffa4ffab97ff45ff49595d85ffffff51ff539cffb1ff5aff54ff9effffffffff929d9c2eff4fff29ff47ff5affa3ff4eff51ff39ffa9ffffff4f9dff5a54ff2affffffffa797415bff46ff38ffffff9dff52ff698355ff43ffff4dff6bffa3ff9c9b84ffffff9bffa19759ffffffff4eff52ffb4c2ffbcffb6a1ffa95dff6affbeff98ffa5ffffffffc04dff49ff9fffb6ffb4ff45ff53a1ff83ffffffff374983ff53ff6dff69ffa4ff5cff38ff55b1ffffffffff46ff40ff4369ff4daeff5997ff3fffb5ff45ff49ff4fff37ff2eff47ffa1ff5cffffffff536ab9ffffff, 0x40ae51ff6dffffa1ff69ff396bffa0ff49ffffffffffff9ea53fff3929ff3b6bff2fffafff43ffd9ff46ff5159ff36ffffff49ff433b5aff4dffff3bff4da33affffffff9e3949ffff2d6dff6bffa0ffa2ffffb9ffab47ffffff52ff2969ff3942ffff1e45ff46ffffffff44a04dff46ff35ff9eff33ff31ffffa5ff39ff4649ffaf54ff2affffff9eff37ff8439ff6955ffffffa04dff53ffffb183ff45ff845affff9b38ffffff4939ffa5ffc0ff54ff4d5c4fffffff3a29ff44ff6dff51ffa2ff9eff0bffb2ff5cffffffff2fff394fff37a1ff52ff31ffffff52aeffa29753ffffffc3ff97ff98a5ff84ffa2ff234dffb0ff55ff3bffffffffffa440979e, 0xb2ff9affa4ffc0ffaba5ffff9cff4cff42ffb0ffa7ff51ffc5ffa2ff9effff4f9bff47ff2fffff9eff41ff9ca0ff28ffa5ff38ff6bffffffff9e4fff9fb1abff9a9d83ffffffffff519cff4253ffab9dffb1ff28ff54ffbcffffff494fff53ff2cff3affbf9bffb8ffa382ff5cffffffffffb19dff54ff5153ffcc84ffabffa55dff59ffffffffffa127ff544749ff2bff45ff46ff51ff9eff3fff52ffffffc0a5ff9bffffff4749ffaf9dff98ffa2ff97ffa4ff84ff46ffa1ff4dffffffff47ff375449ffa1ff69ff59ff5326ffffffffff4969ae9bffa1ff9dffffff40ff3cb0a5ff4dff6dffa3ffa0ffff83ff12ff9d54ffa49e6bff44ffffffffff3effa1, 0xff9599ff4554ff79ff43ff59ffff6aab9effa9ffffffff9d9e99ff51ff2affffaa42ff9bffbeff36ff1aff52ff5dff92ff9598ff4e89ffffffffff372e49ff46ff98a2ffff986affa1ff1fff16ff36ff0cffccff54ff3effb6ffffffff4945ff5dff382aff3e52ff89ffff9daaffbaff4c87ffffffffff40ff3792ff51181cffffff989526ff9fff38ff83ff3fffffff9e95ff92ffc02affaeffa7ffa4ffffffffff8749ffa79545ff534eff4fff3e825c6bffffffffff529e4f9dffb5ff55ffa3ffffffffaebcffadafff9dffa36dff3fffbeff5bffb2ff9cffffffffa4aaaeffffff3a9cff6bff549fffc3ff27ffbeffff9c9bffa2ffc0ffffffb1ffb3a0ff, 0x2cff34ff74b2ffe4ffa1ff08ffffff5542b8ff97ffff5da2ff46ff36ff2affff54ffb0ffabffbcff3fff47ff69ff4bffb2ff529eff4cffff49ff42c0ffc4ff98ffa492ffffffffffa1ff4929922aff3fff95ff9bff99ffbeff12ff34ff37ff4bff6affffffffffff47a245ff95a7ff3fffabff6aff34ff9b2affffffffa24b2e53b4ff4fffb2ffff523effb6ff98ff26ff36ffffffffab43ff492effb2ff37ff46ff9eff47ffffffff49ff2e53ffa59e6aff935494ffff46ff424e85ffffffffffffff513ea3ff9db0ffb8ff37ff55ff5dffbe1cff49b2ffffff49a32effc4ffcaff16ff46ff36ff2aff52ffa1ffffffffffaf9d925dff51ff4bffaaff6affff, 0xffffb2b085ff4effa9ffb4a2ffc4ff53ffffa9ffa297ff38ffffffff344effa96dff97ff31ffa79cff15ffffff49a294ff548487ffffffff9840ff4685ff9dffbaff9cff9aff3dff36ff4effa1ff49ffabffffffffff9e4045ff3b8592ff4bffffffffffff493ba34792ff9cff98ff55ff9affa9ff9db7ff52ffffffff84ff45ff3dff37ffabffc085ffb4ff9aff4e40ffff48ffa0ff9dffab55ff51ff46afffff9d87895dff9fff83ff6affffffffffff4945a369ff97ff9d92ffffffa9ff97a2ffa4ff95ffffffff5d52ff6ab4ff95ffff45ff9554ffa9ff79ff49ff699eff1affc0ff3effffa3ffffffff42401cffbcff49ff52ff53ff37ff47ff20ff28ff, 0xff42ff3bffff9ea2ff59ff55ffffffafa2ff5597ff5192ff44ffa0ff9cffffffff59b082ff6dffa4ffb7ffffff8537ff97ff4792ff51ffff4eff94a1ffa993ffffa4ffa1ff94ffa0ffb4ffa2ffc9ff31ffb9ff33ffffffa4b5ff3d55ffadffffff49a1a3ffffffff3ab294ff9cffa0ffaaffa2ffa4ffb5a7ffa9ff69ff51ffffffffb9a2ff92ffa931ffa5ffb4ff94979584ffffff5498ffffffffffc2b4ff46ff3ba285ff9dffffff2bff3794ff44ff2dffb2a7ffc5ff1fff4effff4e6dffb395ff51ffffffff4e3dff41ff31ff54ff9aff5140ff39ff4753ffffffffff52a23195ffa1ff9aff98ffbc97ffffffc6ffb2a9ff44ffceffb6ff46ff51ff4effff, 0xff48ff9dff54ff47ffff9effffffff93a740ff47b0ffc9ff69ffffff42405592ffffff3aff5240ff39ff4eff37ff2fffe3ff44ff46ff47ffff4654ff2cffc294ffffffb4ff48a2ffffff6940a7ffd8ff15ff98ffa0ff939553ffa9ffffff52ffb4ffa7ff48ff599eff98ff42ffccffc0ff54ffffffffb09e40ff46ff52ff55ff3792ff49ffffffffffa9ff2fff37402aff3bff49ffb2ff56ff39ff4ec0ff93ff9effffffffa19dffabff292ab4ff55ff98ffff2e54ffffff40ffb4a247ff2894ffffffab37ff69954585ffffffff47ffb5ffa1a7ffbfffafff37ffa2ff46ff54ffc285ffffb0ff94ffff40b2ff31ffbdffccff53ff38ff4dffceffbeffaaff48, 0xffffffff45a2403995ffffff95ff9e9bff45ff4eff5589ffa1ff9cffffffff3e95ff4aff8985ff45ff46ff2dff3dff5584ff4dffffffffffffa495ff9737b1ff49ffbcffa555ff47ff6dffbfffafffffffbfa5ffa7ff47ff97ff9dffa1ffffc0a2ffa3ffabff42ffff97b1ff95ffffffff402b9446ffffffff97ffaf94ff47a13dff48ffffffffa7a54749ffff47ff4955ffffffc7ff529effa4ff98ff97ff54ffa2ffffffafffa3ffa7ff97b1ffffff94ffa246ffffa29eff4bff97ff48ff39a192ffffffffa1b7ffa2ffa0ceff18ffffffa2a1ff31a7ff9895ffffffffffffff3ba7a241ff39b997ffb5ff4bff479337ffffffffb0ffa2b49eff42ffa4ffc0, 0x39ff8b4effffffff35265aff98ff4eff9eff9cffa0ff2e54ffff988dff82ff93ff4bffffff9cff9e0cff3dff4effd1ffc7ff43ff98ffff87ff98ffa08dffbdff37ff9fffffffffa2978dff87ffb1ff1bffbfff69ff43ffffff9ca989ffb3ff93ffff98ffa3ff919f95ffffffffffffb1879591b9ffb2ffb3ff93ff9e53ffa451ffffffffff989c4e89ffa4ff42ff5cff35ff44ffaaff2fff82ffffff899c51ffbaffffff425a41ff47ff83ff4bff40ff4f4dffffffff4a3effa4ff9995ff3fffffffffff95975437ff3e41ff47ff53ff69555bff486affff45ffabffcaffa0ffa2ffb2ff29ff9bff99ff98ff3bff28ffb7ffc0ffff9effa7ff3b92ffa9ffa4ff, 0xff79ffadff51ff95ff40ffa4ff97ff4effa5ffb49affffff85ffabffaecc98ffffffffff9dae539bff41ffa3ffa2ffb3ff4bff4dffa4ffa1ff8bffffff83ff5a49ff52ff2eff46b4ff51ffb6ffffffa3ff91ff9545ff99ff1e9eff4cffaaffff9598ff3effcc5cffffff457955ff9cffffffa5b2ff98ffffffffff399aa9ffffa9ff39ff4295ff1dffff42a7ffffffffa9a7943dffa3ff47ffadffffffa799ff539cff5cffffadff959887ffffffffffa9ff974194ff4fff14ff43ff2aff9effc7ffa3ff40ffa7ff44958bffffffff8b3c9eff0fffb4ff95ffffff8b9e44ff1aff2b8969ffff9aff9cffffff4395ff83ff2717ff2fffc0ffa4ff9effa0ff37ff, 0xffffffff5b42ff40a7ff9b3fff55ffffff79a7ff9b47ffffffff4745ff41ff3fffc5ffb5a3ff85ff9583ffffffff4999ff9b74ffa4ffffffff4345ff9552ff46a2ff10ff51ffd2ff28ffffa72eff58ffc8ffd6ffb68794ff89ff0cc0ffffffffff49ff974133ff85ff9fff15ff835aff4eff5bff79ff38ff9bffffff389552ff20ff46ff36ffffffffffffa241978bff95ff9fff89ff3fff47ffbaff9bff832a9eff4cff3effa4b45c69ffffff9dff49aeff85ff52ff91ffffffffa7ff3aff3cae4983ffc8ffb4ffff49ff4295ffff9ba4ffa0ff2eff4dffa1ffa5ff8bffffffa7ff9dffa987ff95ff97ffa3ffa4ffa1ff8bb6ffffffffa99b94ffff3b91ff43, 0xff5b4eff92ffffffffffffa5ff9b95ff3b333f3eff46ffff4f48ff0cff15ff0eff4dff4cff4aff4e558959ffffff9dff36b0ffaeff41ff5dffffffff9f5bff49b0b2ffffff5bffb2ff9fb1ffa2bcff91ffffffff5b2e42ff34ff3effff5dffa3ff99ffaeffb1ffbcb2ff46ffc4ff9fccffffffff5b9787ff92ff55ff4bffffffff955ba389ffa5ffaeffffffff955b89ff4eff46abffa9ffff929dff16ff43ff40ff52ff5898ffffffff27ff4746ff55ff40ff52ff3f2aff4e9effa4ff94ffffffffff3349273bff5bff00ff83ffffffff424effa5ff43ff58ff52ffc8ff4bffafff5dff2eff40ff59ffb9ffffffff403b5dff43ffa5ff4bff49ff2785ffb1a7, 0xcbff68ff4dff45ff35ff4bffbeffa0ffb4ffb2ffffffffffaa9cff9e9795ff91ffc0ffb2a9ff74ffffff5bff3dff97ffb1ff4fff2dff85ff3fffff43ff2bff3fff4fff41ff1bff91ffb2ff459539ffff4f5dff4d94ff99ffbfff5affa4ffa7ffffffffa59e4fffa7ff5dffffffa4ffb49e97ffdaffffffffb2aaff95ff4d9e99ffbeffccff91ffc0ff5affffffff3b5dff3c4fff31ff5bff43ff35ff3dffc7ff4dff45ffa7ff3fff5aff4b9440ffffff39ff3b3aff41ff3dff5dff53ff4bff5b4e8bff9affffb2ff9eff2eff84ff52ff4aff0eff4dff3effc6ffa7ff98ffffff85ff919eff9affa5ffa7ff989bffb8ffadff9cffffff9aff9cff48ff413fff4b, 0x9bff46ffffffff97cd9eff98ffffffffff9bff294fff5339abffa7ff1fff55ffa4ffa0ff35ffa9ff46ff4eff3fff74ff98ff4595ff51ff998594ffffffff4dffb19e97ff4fff99ff55ff46ff48ff9bff5aff51ffbfffa4ff3bff3effcfffaaffffffffb8ff95ffaa97b9ffbeffb3ffa0ffafffffaaa5ffccff27ff3dff45ffadffffffaa6dffafffbfff84ff98ff4bff3fffb2ff1dff529bffa4ffffff95ff4fff3c39ffb7ff5aff4394ffff975585ffa792ffffffffffff92955543ffafff3bff393fffa2ffbcff1dff68ffb1ff5dff40ff4eff94ffb7ffffffffa295ff928497ff1bff4dffa1ff98ff9e91ffffffff4695ffa192ffffff95b5ff97ffaf9eff, 0xffffff5db289ff97ffa5ffb49affffffffffff9a3b87ff4fae3c9840ffffffffffff9bb23c87ff41ff95ff2927ffffffff535b95ffa15dffffffffffffa7ff5bb2ff4727ff48ffbaffbcffa4b787ff99ff9fffa5ffb49affffff405dff41ff47ff2affa4ffba98ff514e5affffff3affb240ffa0ff52ffa2ffffff53ff97a2ff28ffa4ffb8ff4eff55ffb0ffa0ffa9ffbbff43ff3fffcd9eff1cffffffa79798ff58ff51ff99ffffff40ff33ff43ffb2ff1bffb5ff4dff35ff20ff55ff0aff10ff16ffbeff1fff28ff3fffff33ff3a27ff26ff3bffa0ff41ffa7ff5dffc0ff45ff5aff5195ffffff4fff9795a1ffffa799ff3dffff52ffc5ff5affa9ffa1ff99, 0x92ffffff2e42ff1affa998ff4affb4ffffff9dffa99bff98ff5dffff97ff3f85ff45ff08ffb7ff4aff92ff91ffffffffa5a39b84ffff3c53ffffa3a1ffffffbea3b4ffffa9ffa3ff45ff858394ffff1cff2eff3a5147ffb1ffffffffff9fd2ff9b3bff83ffc6ffffffff8bff433ba7ffa5ffff5ba9ffe0ffffff9fffa74283ffafff3dff47ffffffffabff3c42879bffa1b2ffffff9fffa1b251ffffffff9fff8bff83c8b2b4ff97ffa4ffffffffff85ff9d9bffa787ffa33bffa9ff5bff0fffccff51ff41ff1effa5ff97ff79ff5dffb4ff8bffa4ae94ffaaffbaff89ffffffffff9d9b8794ffff3b95ff1dffceff4affb3ff79ff41ff4fffadff99ff0cff5d, 0xbcffffffff91842847ff58ff4cff8bff4e895bffff97ff29ff33ffb3ff79ff9fff1eff51ff5bff42ff2fffffff4d423fffff439affffffffa3ffa44387ff99ff97ff2cffabff9fffb4ff8583ffffffffa343ff844fff97ffafffa9ff51a1ffffffffffff438794aeff98ff84ff95ff9f42ff33ffffff83ff9587ffa5ff3349ff99ffa1ff3eff79ff48ffff87ffa3ff97ff3fff99ff49ff91ff9dff79ff48ffa54dffffffffff3b87426dff9aff84ff52ff49ff4cffb4ffa54fff1c9bffffffff9a27ff3bff89ff5dffa1ff9bff9dff42ff1aff1c91ffa4ffffffffb0a389ff9bffabff9fff84ffffffff9742ff3f331aff3cff41ff49ff45ffffff9142ff5d3b, 0xff973cb7a952ff36ff4aff42ffffffc2a253ffbeff9affff4099ff4bffa4ffff8429ff9f94ffa5ff9effffffff95ff3c9e36ff9cff2eff42ff3eff99ffbfff5192ffff95ffaaffffffaaff95ff9c39ff47ff42ff84ff94a9ffcfffadffffffff84959451ffa0ff92ffff9abfffb391ffffff42b1ffa74eff5583ffff3fff5dffffffb3a2ff99ff42ffaaffa4ffffb4ff41ff87ff35ffff53ff35ffa92dff4439ffd7ffffffff52ff4240c52fffff42ff35ff40ff2affbfff2fff27ff58ff3eff4a43ff17ffffffffb453ff9c87ff794effa395ff9fffffffffff5d414095a7ff4bff3d8bffffffffffab4aff4268ff3eff84ff3dffc7ff5540ff5dffa7ff2bff, 0xff9affffffff4742ff9233ff9aff58ffb3ffcdffb789ff49ff4eff5255ffffffff17ff53ffabff92ffa497ffffff9e404fff2bffff94ffa941ffffb1bf95ffffffa995a7ffbcffffa947ffafff3effaaffffffff4244ff979591ffffff9198ffffffffff3eaba9ff9741ff49ff4affcdffc3ffb5ff04ffadff58ff9fff98ff51ff99ff2bffffff42b1ff43ff41bfff4fff3fff17ff4effffff9aff9739ff43ff91ff51ffffb54eff35ff04ff41ff995395ffa3ffffffff4394ffa9ff4e95a7ffffffa79847ff3d87ffffffa4ff9cff9aa9ffffff4cff3ea997ff44ff29ff53ffb4ffffffff9aff4439ff429540ffa3ffffff84a947ff4aff17ffa7ffffffffff, 0xffffff3449ff3dff4892a7ffff9e91ff2bffffffffff9effa240ffa34fff92ffa7ff4effa0ff49ffffa2ff42ffa745ff983bffffffffa74240ff97ff9eff3aff46ff87ff12ffb4ff48ff4e53ffff40b79585ffffffa7ff9452ff4eff29ffb0ffa9ff35ffaaff3bff2aff91ffffffffffa249b5ffbfffaaffabff14ff58ffa487ff33ffffffff9e39ff5240ff4e53ffb3ffa1ffa3ff4dffffff3b40ffa2ff52ff42ff534f95ff3dffffffff49ff4d95ff52ff534fff4bffa7928bffff91ffffffffff9d9aff9e68ff8440b0ff48ff58ffb1ffa0ffa7ff8bffffff3bff453dff8b4e895dffffffff42ff40ff978495ffadff91ffff4247ff28ffa9ffa5ffb4ff36, 0xffffff9c924983ff4dff4bffffff4fff4b9a89ff79ff2effffff92ff4b2aff98ff9cff3cffadffffff9aff9187ff92a2ff8bffa1ff41ff53ff1effff4ba939ffffff98ff49ff4bff8b3dffffff419a51ff854effffffff4fff5352a1ff47ff3dffffffffc2a294ff47ffa792ff9cffa0ff68ff31ffadffffffff3bff4fff42ff2fff3840ff2bffffb497ffbbff12ffe7ff9cff4dff35ffa9ffa5ffb99495ffffff9d47ff97ff9591ffff4eff47ff4fff4dff2bffadff31ff3dff41ffffff91a2ffaaff9aff9568ff3affffffffff409d4fffa9ff91ff45ff493bff9784ff52ffffffffff479d2d4fff915387ffffffafff4f94ffffffffa29eff42ff52ff9894, 0x34ffb4ff44ffafff1eff3cff9aff43ff59ff4ba2ffffffff2a93ff1eff4bff369effffffffff51ff95a46dff898444ff2cffabff56ff26ffffffff879541ff4dffb2ffa9ff2dff97ff2fff35ff53ff98ffa25dffffffa4ff92b24240ffff1a5affff98ffffff51ff89ff59ff959affb9ff49ff16ff2eff4dff97ff3cffa7ff5dffabff5affffffffff93413cb0ffa292ffffffa2ff4bff5a3c9858ff42ffa4ffffff58ff5d9affffff3cff5d4192ff27ff36ff97ffc2ffa2ffff5a4dff4cff59ff8226ffff4240ffffff513cff2effbcffa0448dffffffff8dff985a58ffb2ff9eff9cff84ff4aff44ff3fffffffff928d414bff42ff43ff83475b68ff5cffff, 0xff42ff4d4e4bff95ffffffff2642ff1eff34ff1cffa2ff9eff97ff44ff9840ffffffffffffff29339eff9a3a1aff1cff9840ff464eff12ff4853ffffffffffffaf8992ff95293affffffff293aff1e9242ff0cff1cff87ff98ff34ffffffffff93b23942a24fffffffff8246ff4fff85ffbeff42ffaa18ff5aff49ffa2ff58ffffa29cff40ff34ffa4ffffff798bff3aff49ff6dff85ffa9ff98ffffff82ad91ffffb09affab9effffffff3aff34c0ff18ff84ff48ff29ff97ff538592475dffffff87ff3f9aff9eff84ff9fffb2ffffffffff8795ff83b29c42ff8bffffff899a4bff98ffffff495dff83ff41ffffffffff934fff87ff12b25d42ffaaff1cff, 0x9a93ffffff92ff9a933bff4cffb7ffff92ff9aff49ff404bff2e8d7959ffffffffa09236ff48ff33ff42ff9affffff8d364eff13ff84ff82ffb2ffff7939ff51ff40ffffffffab9eff1cff9840ff46ff27ff48ffa2ffffff9385ff8dff8b4effffff4e403959ff44ffff9dff9eff9aff1eff42ff98ffffff9aff49b1ff59ff3dff98ffa9ff41ff9d8dff9cffffffff9ab7ff8bff4237ff3dff29ff2f4effff9aff4039ffffa3ff9affc0ffb4ff48ffabffa7ff42ff84ff9cffb2ff468789ffffffffa949ff9a2fff37ff4dff16ff87ff8bff97ff17ff3dffff2fff29ff51ff1cff27ff3dff4240ffa3ff9cff9dffffffffff9a408979ff37ff8bff9eff49ff3d, 0x873ab0ff4effbeffa9ff91ffffff874e9840ffffff4b58ff4eff3f8d5aff82ff9effffffff979b92ff4effa7ff4fff5aff98ffb9ffffffffffb2a93fffa295ff92ffb0ff3effaaff1eff2fff43ff39ff4f84ff4cff9aff4bffffff3f51ff56ffa2ff95ff9182ffffffffa95693ff1eff2eff1fff39ffffff51ff9795ff483fff1dff4cff82ffffffff973aff48564bffa18dffffffffff3392ff4b403aff9effb2ff3cff3eff48ff6dffb8ff2eff29ff98ff97ffb9ff91ffff9e8bff46ff45ff26ff58ffabff9cffffff9aff85ff8b3fffffffffff939aff983f89ff8b40ff51ff48ff17ff58ff46ff6d4effffffffff9b4eff89a59aff92ff51ffffff923aff, 0xffa0ffa33b92ffa1958dffff4effffffffa251b4ff42ffb7ff3dffffffff42b2a294ff38ffffff344e9cffffffff42a4b2ffaaffa2a7ffffa75bffc184ffabffa5ff98ff58ff8dff4fffffffffff2734ff2a4eff853bff4fffa55affbbffffffa29447ff4bff4587ffffffff9b9c92ff4eff47ff56ff46ff2eff79ff3eff3bff41ff85ffccff3dffffffff9a9b97ff95ffa2ff85ff924dffb6ffffffff39839b4fff4affff3a53ffabffffff494fff42ff3aff85ff98ffff424dff31ff4affa7ff48ffffffaea9ff9887ff79ffffffff3f95ff87ff4bff539aff1aff45ffb6ffbeff91ffff93a0ffa5ff98ffb9ffabff9dff79ff494effffffffff8392ff53ff, 0xff38ff45ff56ff3bffffffffff4034a5ffb4ff97ff42a7ffb3ff3dff58ffa2ff4bff5194ffb7ffffa2ffc0ff5391ff46ff48ff394785ff9affff3dff55ff40ff2aff98ffbcffb8ffaaffabff9aff2fff34ff36ff2eff56ffaeff4bffffffffff4e9e5391afffc5ffc1ff49ffa9ffa4ff29ff39ff59ff92ffffffff84a2ff42ff5395ff59ff554fffffffffffffa29d539eff92914782ffffffffa2a7ffffffff4142ff38ff3bff79a792ff91ff45ffa9ff8247ff5affffffff404bff2aff4eff545a59ff55ff39ffb4ff48ff5bffffff41ff3b97ffffffffffffb2b0b5a03bff97ffabffa2ffffffffa2ff49b43bff98a7ffd237ffc5ffc1ffa3ffbbff39ffff, 0xff37ffa1ffaaff46ff49ffffff37ff3ab2ffa24eff48a7ffa5ff51ff39ffffffffff445b52ff9da2ff5aff92ff42ffa7ffa497ffffffffffff2ab437a1ffa3ffa5ff2994ff93ffd9ff5bff97ffa2ff554f95ffffffffb9ffa9a7ff933bff4bffffffffffffa237ff97b1ffb9ff4fff2fffa9ff91ff493b95ffffff5affab2aff4fff4b59ff54ff45ffff27ff2fff34ff1effff54ff42ffa197ffffffff37ff2f9442ff27a2ff4fff59ff4653ff3640ff48ffffff9e3aff34ff53ff40ffffff95372aff54ff58ff36ff45ffc2ffffff9795a2ff26ff44ff46ff28ff424effffffffffa497ff29953bffb3ffafff41ff45ff3739ffffff9effb0a7ff53ffe1ff18, 0xffffffff53ff9d52a1ffffffff40ff4bff4ea1ff52b293ffa9ffb6ffa3ffa4ff28ffbaff12ff45ff54ff48ff46ff5bff55ff47ffffffffffb1539d94ffbcffadff59ffa4ff55ffffa7ff5593ff9cffb3ffbe92ffaaffffffffa2afff97ffa1ff9d53ff5991ff49ffffffa1a4ff94ff9cff38ff9eff2affaaff46ff3affa2ffb4ffffa249ff2effffffffffff3d272d40ff423bff53]
private lemma ok0 : checkCert 0x58014000000100000000000000000000 0x408000a40e8000008000000000000000000000 10389 10 code0 = true := by
  decide +kernel

private def code1 : List ℕ := [0xb4ffc3ffffa19dff9849ffff56ff44ff50ff97ffadff955b9affffa4ff56ffa8ffbbffa7ff50ff44ffffa74eff36ff2eff27ff39ffccffabff98ffffff4e4b6aff38ffb8ff5fff58ffffff5f57ffffffffffa62f4bff47b9bbff63ff3bffffff6acea7ffffa7ff98ff42ffa4ff9a7949ffa5ffffff9a56ff58ff44ff505bffffffffb4a779ffa9ffa49796ffffffb4ffa949ff58ffa8ffbcffff4897ff33ff30ffb3ffadff87ffbbffffb15bffbfff938268ffffffffff63b5ff5bff7994a4ffffffffffb148af79ff50ff63ff59ff43ff499aff89ffb9ff90ffb8ffbbffffffffffff5a55ff4963b1a4ffa7ff909dffccffffffff52af63ffb1a1ff96928d5d, 0x17ff79ffa4ffffffffff963b52ff55ff43ff1dffffffa6a8ffb240ff2232ffff24ff3bb6ff934b5c6affffffb841ff29ffa6ff3dffa4ff28ff56ffd3ff34ff5cff47ff58ff4bffffffff9a3d49ff58ff34ff54ff52ff94ff33ff4b79ffc5ff35ff93ff375f5affffffffffc7afa840ff49ffb9ff5bffffffffba9dffafff424effa8ff97ff46ff59ffa9ffa4ff57ff5bff58a6ffffffffafff49ff95a95affff4e6aff1cff27ff2aff5fbeff87ffffffff37ff4bff483bff473dffe2ff50ffffffa19dffadb4ffbfffbeffff37abffffff35ff9dffa4ff4b4e6affff4e57ffffa858ff63ffbbffffffffbc48b1ff4bffb4ffbb97ff5fff95ffffff44ff4ba9ff, 0xffffff45ab40ff4856ff5bff10ff1dffa6ffff55ffa4ff87ffa8959aff20ffffffafff93a6ff3affa7ffa8ffffffffa7a9ff9d49ffff4952ff74ffd4ff9aff87ffaf30ff26ffff43589866ffffffffff94ff9ab13b55ffa7ff63ffffffffff4b34ff54c7ff52ff40ffad98ffffa796ffc2ffffffffff3b48c2b19affc6ff2cffff9594a9ffffffff9aa9ffa5ff95b1ff98ffcbff2fffb9ffffff4b5bff43a7ffff4063ffffa9cfff26ffc597ffffffff4eff9aa6ffa43bffa5ffa8ffb1ffa99dffffffffff313b4255ff41ffffff9dffa63bff95ffc5ffd0ffc6ffbcff2cffb1ffbbffa1ffa5ff37ff4249ffb3ff22ff2affffffb24940ffccff08ff26ff1cff, 0xff9db2ff98ffafff43ffa5ff5bff34ffad66ffffff56ff32c75fff8945a7ffffff35ff3b43ff4eff41ff47ff54ffd3ffc5ffff4eff529dff1dff26ffd4ff89ff29ff34ffbeffb5ff45ffb9ff50ffffb9ffa7ffffff43a796ff2effb5ffa1ffd3ffff419affffa794ffffffffa6ffa887ff41ffd33bff479d49ffffffffffff96a950ff43a741ff49ff1fff07ff11ffc5ff0fffa8ffafff45ff89ff9affcaff52ffb55bffffff4940ff34ff42ff45ffafff9d55ffffffff9db2ffa7ffa841ffa4ff95ffffffa449ff9759ffd0ffff4056ffd8ffffffa456ff59ff41ffaf3affffffff563449b6ffff4152ffffff47b258ffff3affabffc2ff48ff97ff2cffd4ff, 0xffffff6879ffffffffff505ba59effa1ff4effcfff3bff5fffb38bff93ffffffb7ffb4ac9db2ffa8ffffa7ffbeffb2ffb49affb6ffffff4e8bff686aff6b36ffffff6aff55ff4591ff3dff49ff59ff63ffff305bffa8ff58ff29ffb4ff9eff43ffc7ffa7ffffff526aff4eff508bff93ff4b419c89ffffa4ff9aff34ffadffa5ff55ffffffffa69d49ff5963ffb8ff54ff96ffffffffffff95559aff9639ff57a9ffa5ff595fffffffff96ff4254ff56ffb2ff5bff48ff4eff52ffffffff94c7ff963b9779ff95ff90ffffff66ffb99741ffffffff4ea698ffa4ff5749ffffff52989dff50ff4bffbbff89ffa1ffff5bff52ffa1ff59ff50ff43ff49ffffff79, 0xa6a9ab49ff4fff4bff475fff56ffffffff5691a8ffb9ff5fffaac3ffffffc9a5ffa89dffffffffffaba6a929ffc3ff43ff91ff34ffadff3aff9dffffff4eff9d4fbaff36ff79ff5bff50ffb8ff9effffffffffab4ea6ff9eff493bff5cff466affffffacffa840ff58ff56ff50ff4e9a68ff6bffffffffaabeffafa5ffffacffaa9dffb8ff79ff93ffcc9298ffffff5092ffffff3552ff508bff79ffff8b6affa8ff5bff4bff58ff56ffffffff3b9dff434eff63ff92ff47ff55ffffffff4eacffd79d84ff52ff5fffffffff56ff4b49b2ff52ffff526aff35ff58ffcdff08ff92ff5bffff6aa5ff508bff6bc5ff48ff4fffa7ffffffffbe9155ff63ff50ff68, 0xff48ff3da9ffffff74a891ff93ff4fffffa89dffffa9ff87ffc3ffa8ff3aff93ff4b32ff58ffff63ff6affa9ff4b5fffffff48ffaaa8ff5f56ff50ffff90ffffff4eff4440ffaaffffffa9ba87ffbe6aff58ff59ff4bff45ffff9366ff50ff74ffa8ffff87ff9d63a7ffffffffffff6a934fafff4bffb148ffc3ffa7ff56ff43ff15ff50ff58ff49ff5bffe2ff9dffadff91ffbeffffff4bff59ff45ff43ff5bffad40a8ffb4ffff4e6368ff6bffffffffffff56b7af55aaff9dff9eff93ffa7ff5bff91ff68ff63929affffff41ff3dffaba9ffffffffbca6ffacffa8ffaaa9b9ffffff404eafff4bff4fffffabbbff93ff59ffffffa64266ff58ffffffffff, 0xafffffffffafbdffb2acffa5ff91ffc7ffffab8bffa1ff4fff66ffa8ffb436ffffffffa5ffab525cff40ff9dff68ffacffa8ff84ff29ff4eff6bffff92ff9dff47ff79ffab55ffffc7a6c5ff5bffffffc3ffb8ff91a5ffa8ffacffa6ffffffff5584ffb6b4ff90ffa89dffffff478ba7ffffffc3b4ffacabffb1ff6b63ffffffffffffacaaff4eff503dffa16bff6684ffffffaaffa5ffb7b8ff66ffacff848bffffff52c6abff5cffffffff4bffb248b8ff40ffacffab68a9ffffffffff34ff4ea5ffaa5bff52ffc3ffff3440ffcfffe4ffb2ffff4effc3ab8bff93ffb9ff49ffacffffffffa949ff5ba5ffab68ff91ff6bff556a9eff87ffffff74ff47ff40, 0x47ffffff3a47a9ff4fff5f9affffff47a99dff5cffffffa442ff49ffa8ffa6ff40ff47ff43ffa9945affffffff429cff9a4eff29ff4fff46ff38ffa7ff1eff40ff34ff9dff98ffffaa5cff50ff3a4587ff93ff5579ffffff47ff49ffa7ffa1ff37ff3dff4fffafffa8ff6b9dff79ffb6ffbeffbcff8bffaaffffff49ff58ffb25fff4fffa5ff5aff50ff42ff52ff43ff35ff40ffdaffc5ffffff59ffb1acff91ffcdff90ffb863ff84ffffff5949ff37b7ff74ff48ff3dff6bffff90ff6bff58ffb2ffaa9dff9392ff66ff5bffffff9da7ff8bff68ff92ffb1ff93ffabffbcff90ff6bffffacff32ffabff4eff6bffff3bff92ff4fffddff79ffab55ffff4666, 0xffa1ff9aff98ff5752ffffff42ff40ffbaff30ff3437ff91ff9dff9affffac4bff94ffb2ffb6ffd3ff47ffbdff48ffa1ffbcffffffa79644ffb7ff39ff434effff445fffffffffa846ff52ff40ff43985c6aff5bff5053ffa9ffffacff9affb3ff4fff9dffffffffafb29cffff3dff3bff299aff50ff58ff464eff1eff98ffffffff38afff4eff9dffa79affffab98ff46ffffa79cff25ff34ff43ffffff9dffac98ffc836ffaa6aff15ff20ffff4bff43ffa4ff5bff4effffff4856ff4e9aff66ffbeff5fff3aff46ff58ffbbff9da9ffffffbaffaaa8ffa4ff9d5c68ffffffa7ff47ff5fa6ffd0ff56ff50ffffffa9ffa647a4ff91ffffff40ff436affa7ff, 0x58ff5496ffffffa4ad92ffffffb2a1ffa4b1ffffffabb4ffaaffafff4bffa9ff6affffffffff4b9652a9ffb4ffabff29ff4eff40ffcfff92ffaa9eff42ff9790ffffffff4958ff525fffff364eff45ffd0ff54ff48ff50ff4bffa4ffafffffffffffabffa74eb5ffb168ffffa152ff20ff94ffd0ffb2ffe0ff91ff34ff546affaaffffff4ba147ffffa7ffaa979cffffffffffadff443b4eff4636ffafff57ff66ff52ffffabff945cff56ffb4ffa4ffb7ffffff4e3b31ff5bff50ff27ff9dffffff4694ff4fffffff9aa6ff9dff46ffa1ff9cff14ff0cffff9cffa143ff34ff98ffff9aff98bcffffffff98ffaf46a6ff43ff9aff40ffacff22a7ffffffaf9c, 0xff74ffb6ff6ba987ffffffa9b2ffbaffaaffc7ffa1ffffa5ffa9b1ffffff6aa1ffb1ffffff63a4ff6affa534ff58ffdaffa7ff08ff29ff97ff46ff42ffffffa1ff916aaaff2a9cff5cffffffff4749ff52ff33ffb5a5ffa1ff97ff37ffacff6aff919effffffffff5c4fb1ff41a5ffaaffd1ff29ffadffc5ffa1ffb892ffffffffff9e40ff4941b4908b9dffffffbeffb2a1ffffffffa4d9af9eff5bffacffa9ffff9e97ff42ffc2ffb8ffadffaaff91ffffacffffff6a48ff4bff3aff94ffa7ff44ffff3a56ffc4ff4fffabff57ff50a4ffcdffdaff49ffb2ff52ffffffff4e6ad9ffb8ff52ffffffffff4e4b52ffacb8ff68a9ff5bffaaff509effff6a91ff, 0xffffff41b2943b4eff47ffffffffffd3b9416affa4ffb7ff44ff56ffffff4e4194ff50ff48ffba84ff9aff5cffffff945c5aff36ffffffa5ff4e944549ffd5ffadffffffffff3d53ff4e6aff52ff58ff499cffffffaaff9ab5a8ffc8ffbdff1effc9ffbaffa5ffffadffb798ffff6a84ff5cffffffffb6b5a894ffb891ffffffff689aff39ff49ff41ff17ff914effd0ffadff58ff66ff20ff29ff56ff95ff42ffaaffff9c6affffaa84ff44ff82ff46ffffffb4ff49ff4f9aff84ff82ff37ffb6ffb8ffadffaca4ffc0ffffffffff4e84a4b7a6ff5aff25ffa8ff5ca1ffffff494effc7ffd3ffbaffa6ffffc8ffceffa7ff499aff58ff52ffffffffb4a73d94, 0xffb949ffa147ff2fffff4eff49ff3bffffffaf3bff53b1ffe0ffb3ff95ffdaff57ffff57b9ff2fff386aff20ffd0ffffffa5ff49ffb848ffafffd0ffaaffadffb1ff95a9ff9168ff92ffffffff3b49ff41ff97acffb5ff44ffb9ff9cffc7ffafff91ffffffff3bff9044ff47ff9cff4eff343dffff47ff41ff3449ff5affb2ff94ff2554ffffff3244ff4eff14ff5aff45ff49ff91ffb5ff23ffc7ff2555ffff9766ffffffffaa4047ff44ffafff554fffff3bff9e52ffa8ff50ffffff4fb7ff94ffffffff544140ff46ff4eff52ff4fa1ff82ffffffff46ff44ba97b9ffffbaff41ffa1ffb1ff4e91536384ffffffffaa68ff53ff94ffa8ffa6b5ff47ffffff, 0xff5398ffffa450ff22ffb2ffc0ff4bffadffa1ffb4ff9aff56ff37ff58ff5cffffa193ffceff9568ff41ffffffffb1b55cff50ff48ff54ff52ff9aff29ff98ff97ff91ff47ffadffa1ffffff44acffa190ff58ffaa92ffffffb149ffacffc7ff95a9ffffb2ffffff55a93bff3affffa9a7ffff48b9ff34ff30ffdaffd4ff95ffffff4e3bffffff40a447ffa8ff55ff33ff4bffbbffb1ff30ff2cff9549ff38ffffff419cffa852ffffacffa644ffffb1b5ff91ffffffff384152ffb594ffff49ffffffffffff41ffb2ac38529effa8ffa455ffa7ffb3ffd1ffa1ff91ffffffffc8b1b294ffffff5255a9ffaa66ff50ffffffff3db2ff5a13ffadff97ff9effff, 0xff94a5ffb1ffffff9eff5063ff94ff4eff34ffffff47ff4eb66aff66ffff56aaff529c8bffffffffff44a894ffadffafffbfffb8ffcfff82b6ffacffaaff92ffffffb7c2ffafffb6ffffff52ff6a4eff3aff92acff66ffd4ff50ff55ffffffffff486aff43ffb7adff55c6aaff94ffffff6aff55aaffb6ff52a89cffffffb641ffffffd09cffb6ff5aff40ffa8ff94ffbcffbaff92ffffaf5fff50d9ffaaffffffbfff92ffaa9cff97ffb6ffbab1ff82a58491ff4bffffffa153ffa8ffc7ff31ff37ff4fff9affffffff559e5391ffd4ff97ffc0ffd2ff49ffffffbaff9355ffa1ff4590ffa4ffa5ff50ff98ffb1ffffffffff97b1ff49ff53ff57ffa66aa8ff, 0xffffa93645ff4effa1ff41ffd3ffc0ffb6ff6aa5ffffff9aff94ff5739ff5cff63ff4effffffffff6a5747ff50ff4e98ffffff574eff47ff63ff36ffb89cffa9ffffffff57a8ffacc3ff349a68ff52ff41ffff47ff9aff41ff95ff94ff9cffff4eff5cff9443ff5fff0aff96ffb5ffffffffffff46ff4e37adff346aff949cffa8ff48ff44ff45ff5cff31ff43ff475753ffffa1ffa8ffffffffaf9868ff66ffffff98349affffa894ff52ff1effff9895ff5443ff5fffffffffff359a4368ffc2ffb9ff31ff95ff5fff20bb5a87ffffffffff3aff5256a9ff63b8ff94ffffacffb8ff40ff56ff94a1ff66ffffffff43ffaa96acffb6ff9eff66ff6aff95ff5f, 0xffffffa959ffffffff59a4a9ffa5ffa7ff4f5fff42ff53ffbfff33ff29ff5bffffff43a5ff5fff526aff37ffcc96ffffffff4956ff52b2ff46ffd2ff54ff38ff50ffa7ff42ffffff57c34effb8ffaaffffffff41a74effaaff3aff9effa5ffe5ffe0ff94ffc6ffb2ff966a9c8bffffffcc9affacffb1ffa9ffc6ffd2ff4effb5ffbcffffffffff68a9acffaaadffc3ffb1ff63ffffff53ffaab7ffbeffa998ffc9ffffffffffaa9868ffa947ff55ff63ff52ffc697ffb6ffb8ffa1ffffffffff47ff48ff97a956ff49ff5368ff55ff41ff32ffc3ff52ff639effffffff35b1576aa8ffffffffffafffa9b1bc9effb8ffa8ff48ffffffa856acff52ff55ffbaff, 0xffb5ffa982ff38ff46ff59ff52ffffffa4b4ff529eff50ffc4ff42ff689784ffffffb4ffa6ffa4ff4eff29ffa8ffb8b5ffffffff4ea46bff94ff5784ffbfff66ffffffffff9aff5241a143ff5f5affffff40ff8441ff44ffa4ff37ffa6ffa7ffb4ff58ffc7ff45ff4eff505bffc3ff98ff68ff4fff5387ffffffffffff3937b4ffa55fa1ff4fff43ff36ff42ff3bffbfff19ff29ffc7ffc4ff6aff5bff57ffb5ffa9ffd9ff97ffffffa9a5ff50ff59ff4fff3bff41ff53ff66ff56ff5fff46ffffffc3b294ff57ffff6aaba4ffffffa56aff66ff41ff5f82ffffffffa5a9b2aaffffffffbbb4abffaaff6affa9ffffffff526ab6ff94ff5fff49ffb7a5ffda9e, 0x8d5aff44ffffff8b4fff53ff34ff3dff49ff9bff57ffffffff9a574c8dff9fff5a4bff556aff9dffffffffa9ffb2ff4effabb59eff98ffffffffaa4b9dff9e92ff6affffffff9892ffa9ffb5ff44555fffb6ff3dffa66b79ffffffff9aff93a955ff5bffffffff5fffa549a9ff37ffb4ffb5ff93ff9aff5b68ffb6ff90ffffffb5a6ff97ff59ffa153ff41ffffffff4eff50ff5bb1a4ff94ffa7ffa5ff41ff59ffffffffffffff5639c7c2ff49ff57ffbfff5bff6aff5affd3ff96ff9355a4ffc4ff68ff59ff52ffc9ff94ffffffff4396ff9e41ffa4ff45ff56ff68ff49ffff5b2fff27ff50ff38ffc7ff93ff59ffff496ba5ff90ffa7a9ffa1ffffffa56aff, 0x48bcffa9ffb152ff49ffabff579aff9690ffffffff57ffa44ab1ff4b94ffffffff94ff57a4b7ffc0ff4aff66ffffff54ba98ff52ffb8a7ffffffff5aa7ffafff4ba4928dffffff4b5bff46ffadff3dffa1ffb9ffb3ffafffceffc1ff1dffa7ff57ffc0ff66ffa4ffabffffff489695ffddffb1ff59ffffff5aa4ffa9ff44ff46ff52ff91ffff54ff4bbdffc3ffb9ff9cff57ffffffffff4a579cff56ffa7ff54ffa1ff5affa4ab9594ffffffffffff9f4b92ffb2ffaab539ff5aff41ffff9e95ffc3ff89ffbdffa7ff575c8b5fffffffffab9cff9e95ffadff87ff98ffbdffa7ffa6ff9aff5cff49ff8dffffff9a4cb7ffacffffffff353dff41ff2a30ff95ff, 0xffffff544fb19bff5cffb3ff9fffb8ff3fffadff68ff47ffa9ffffa941ffd5ff3d35ff9effffffff3fa99eff9affc8ffe4ffc7ff5cff59ff4fff58ff44ffc0ff9cff48ffffffffb99cff9fb792ff1fff2affa655ff95ffffffa8ff5455ff4bff57ffffffffffff4b3dd13bffbdc5ff29ff37ff54bcff3affffffffbc41a9ff59ff48ff4aff3aff9bffa6ff49ff4cffffffffffbcffa449ff4a1d30ff54ffb4b1ff37ffc5ffff4ab3ff2bff575aff95ffffffff48b1ff4a49ff4cff4bff2aff44ff47ff2568ff39ffffff574c96ff46ffb8ffb6ffffffb19affffffffa94b4cff4affffa958ff34ff36ff37ff3fff3dffb868ffb6ff96ff2898ff5cffffffffff, 0x928dffaaffffffff959cff964eff5affaaffadffa4ffffa447ffb1ff92ff5c8bffff3fff49ff4aff45ff2affaaff47ff1cff44ff4fff59ff58ff42ff32ffffff9fffa9ffff44ffa8ffa98dff29ffa632ff4affc1ffffa6ff2dff43ff47ff29ff4affff4434ff24ff3eff99ff39ff59ff4945ff9e4bff91ffffffffff934ba6ff9aff89ffb1ff928dff87ffbcffaaffafffb2ff1dffabff4aff91ff4fff50ff8bffad5aff9cff535b68ffff30ff96ff54ff57ff4bff98ffffa794ffc3ff37ffafff53ff90ff92ffffffffff9a543dff9cff66ff41ff39ffffa9ff9cffbb87ff5bff9847ffffff53399bffabffb1ff15ffff575cffafadffffff5739b5ff9fffff, 0x45b5ff9aff5a55ffffff56b2ffffffa9ffab4cff3eff5aff45ffa8ffffffb5a4ffc5ff9395ff37ffcfffb19affbbffadff89ffa7ffceffb9ffffffffafa7baff9a988dffffff48ffc0a4ffa8ffb1ff89ffb4ff3effffab3bffdaffff45a7ffaaff1dffffff5aa4ff93ffb1ffa794ff91ffc6ffa1ffff459cffffa89effb9ffacffffffffffffff9ec8b4ffb295ffa494ffafffadff9cabff478bff9859ffffffffffff3fafff4b409aa9ff9cffb7ff4fff43ff91ff5cff9effb8ff92ff9bffffff93ff4929ff50ff95ffabff3dffffffff47491dff4cff10ff2aff50ffffa8ffa4ff4cff494bff959affffff4eff4b9affb9ff96ffbe98ffb8ff58ff46ffff4c, 0x91ffa4ff979cffffffa743ff94ffafffffa697ffe2ffb4ff89ff1bff57ffcaff90ffc0ff46ff5bffff5b92ff82ffff55ff92ff5f9affa18d63ffffffffa5ffab9eff4aff9affa1ff844cffffffffa54cff9affffffff32409effa6ff9bff39ff3eff38ff35ff2affaaff92ffff9e9a55ff1bff2fff3fff1c63ff4bffffffffffa94bffab559e5cffa1b5ffffffa6ff9aff9eff9b33ff4bff1fffabff48ff4eafffffff4c5cff4e4fff3dff95ff82ff57ff53ffa7ffff4e97ff29ffffffff55af9e99ff946b59ffffffa4ff9e94ff9aff9cff44ffffffffff41aba99eff9fffa6ff99ff9aff9c45ff43ffd9ff98ffff98ff9cadffff9eff9c95ffffffff4aff9c, 0xff92ff9bff66ff56558d5fffffff993eff405cff4effffffff47ff49ff455aff9e91ffa5ffff40ff4950ff90ff35ffffffffa79aff9e5bffabffa1ffffff5fadff9e8bff4eff3bffffffffaa92a5ffa8ff45ffffff5faa5aff57ffb9ff66ffc3ff53ffffa5ff9e8bffffa596ff94ffff498491ffc941ffa4ffffffff9eb552ff4cff54ff3bff47ffb3ff50ffccffc7ffc1ffa7ffa8ff4effa1ff9bffdaffcfff98ffadffa6ff9aff41ffffffffb950ffa1ff9eff54b8ffacffffacffadffdaff3fffabff4eff33ffff4e55ff25ff9bffc7ffc1ff94ffa5ffbeff46ffaf52ffffffffb8ad9298ffa8ffffffff47ff503a46ff54ff55ff30ffa8ff9eaaffff329a, 0xff4cff9cff4f9bffffffffaf4845ff30ff41ff9bff98ffffffff92983b54ff4f5589ffa4ffffffa59effa4ff5bffffffff415bff54ff574affff495aff24ff3bff3effd4ffa7ff4fffb2ff3fffff5235ff56ffffffffab529c38ffff4aa4ff5894ffadff90ff82ff93ffa6ff9aff4cffffffffff94549cff9eff38ff48ffa484ffa9ffff9e4cff4fff26ffa8ff96ff58ff9a55ff98ff6895ffffffffb8481fffd3ff27ff3fff4bffffffffa79566ff96ff30ff4bff41ff11ff82ffa5ff89ff9a2bffffffff3f5ab11dffff4c47ffffff4a45ffffffff9841a7ffbcff5654ffa4ff3fffff4c4bff3dff685bffc3ff92ffff4cff66ff56afff9bffffffa5b5ff9a, 0xff30ff84ffffff56bcffacff91ffc8ffaaff95ffffff9e4aa4ff18ffccff93ff68ff3eff58ff98ff9aa9ff53ff9cffffff49ff5595ff39ff9cff47ffbaffa4ff4bb7ff4fffffffffb2ff9eff41ff54ff8b5295ff98ffa6ff9cff32ffafffa4ff9a94ffffffffa5a795ff98ffff999affc2ffbaffa4ff56ff68ff47ff4bff828d66ffffffffff4657399cffbcffa5ffb1ffd0ff4affb6ffbaff5affff57ff5596ff45ff41ffffffa89cff96ffa194ffffff949effa1ffa5ffb1ff47ffad8bff9aff98ffffffffad9bff45ff47ff55a882ffff5affffffffffb8a58b9effffbd9affb7ffa7ffb4ffb1ff98ff68ff4ca9ff33ff84ff93ff4fff9cffff54ff49ff2b, 0xff5b928dffffffff3829ff9eff92ff9dffbaffaaff50ff9affa8ff1dffff545fff90ff5ab54f63ffffffffa59e92ff45ffccff9bff44ff6aff4fff9fffa9ffffffffa9499eff98ff92ff35ff0fffc1ff27ff30ff9dff4fff9f4bffff54ff9eff99ff9095ffa4ffff4c82ff96ffffffff4a39ff9cffff39ff8454ff2aff96ff3dff19b5ffffff984cff9a89ff92ffacff565fff4effffffff984913ff9fffbeff84ff90ffaaffadff9affffffffa844ff504cff84ff3bffaaffffff4238ff20ff74ff50ffaaff529cffff52ff9e92ffff4cff45ffa89ab5ffffffffff453b9cff9eff44ff9aff4fffa8b59d63ff97ff536b55ffffffffa83256ff9cffffff4045, 0x96ff98ffffffffffa492b1488dff66ffffffffffa64cff93ff3937ff84ffa4ff66ff9cff3db595575fff9dffffffb1abffacffaaffa8ff43ff29ff83ffa5ff9effffffffacffa5d3ff5bffbeffb7ffb1ffcfffb2ff35ffff42a6ffc6ffdaff49ffa8ffaaff9ab5ff98ffffff74ff503b9dff4389ffa4ffffffffff9eb192a5ffa8ffff9d5aff4eff66ffc3ff84ff94ffffffff6aff92ad39ff57ff9dff4eff989cff96ffffff92ff50ff4cff4e9cffffa59effccffc7ff66ff44ff9affa8ff5affffffffaa9a5aff84ffb9ff45a9ffcdff35ffff929d8941ffffffff4094ffb9ffaf5aff5bff44ff46ff82ff90ff9dff9affffffff46afa4ffb2ff9affabffbe, 0x949fff9cff9e84ffffffa6b583ff74ffffff93ff3f45ff82a9ffa5ff98ff4195ffacffffffff459c89ff30ff94ffd2ffbeffbaffacff9fff9bffffff529484ff82ff9891ffffffffff9a3995ffb1b5ff98ff41ff488dffffaaff9eff9aff9fff94ffffff949b9cff58ff96ff98ff26ff45ffffffffb59cff92b2ffaaff4aff52ffff9e41ff22ff3dff3fff34ff9affffffff9aff3bb792ffcfff9b98ffc3ffa9ff4889ffffffff449aff9f39ffff9f91ffbdffb2ff21ffc1ffffffb49e4cff4fff96ff9cffffffa594ff96ffaaff82ff9084ffff4cc3ff74ff9895ffffffffa592ffb5ffa9b1ffff9a958d54ffffff549aff9eff9cffff9cff8441ff14ff5cff, 0x4956ffff9447ffd58dffffffff99ff1fff8dff94334aff91ff11ff83ffffff95ff99ff9e4a57ff18ff3fffff42ff3052ff39ff24ffa8ff26ffffffff9eff89ff9599ff96ff8d4144ffff8947ff2affffff4a57ff4250ff2dff3effffffffa43eff98ff33ff54ffc8ffff8444ff96ffff3e5095ffff3eff9e89ff3dff91ffacffafffabff3fffbc4effffffffffff99a6ffa43e31ff44ff919553ffffffffffff3449b154ffa5ff30ff4341ff535aff4b6affffffffffff419537ff4954ff4b995cff92ffffffffffff484aa69eff9affc1ffb2ff26ff1aff9bff22ff52ff24ffcdff32ff31b5ff41ff98ff4fffffff38ff469cff4fff4c84ff1cffffffffffab, 0xb6ff29ffffff56455fff48ff84ff3d6bffffffffffc845ffa8a99aff9fffa5ffa4ff9eff9cffffff56ffa5ff9eff4a94ffffffff394041ff4aff56a4ffceff9cff53ffffffb49eff9cffa8ffa497ff9384ffffff53b2ff9a82ffffffaa9aff84ffffb59cffbaff82ff9e91ff98ffffffa9ff9affaaff57ffbeffa6a4ffffb59effd8ff74ffbdffb3ffadffb9ff5aff52ff54ff93ff9cffff9cffa4bbff98ffff56ff98ff9eff9cff5791ff4b99ffbcffffffffff4aff4cffaaa99eff99ff9aff9c41ffffffffa935b5ff99ff84ffa8ff985689ffff94ff99ffffffffb141ffa698ff97ff9aff82ffa595ff37ffafff89ffffffff4c98a9ffa5ffa4ff94ff45ff, 0xff68ff90ffffa6ffa5ff989c9dffffffff87a99aff9dffc3ffb8ff68ff90ffa7ffd7ff928d63ff48ffffffffff529cff9fff9e638bffffffff564c32ff6affabffffffab5a98ffc0ffb4ffacffc7ff58ffbeff5cff87ff68a9ffff52ff66ff56ff98ff4891ffd7ffffffffaaa5a9ff91ff4cff37ff68ff84ff4fff8bffffffff8b39a94bff92ff9c3dffbbffffffffff3238ff90564bff92ff9aff3aff4fff66ffffa5ff4f63ff4aff48ff9c45ffffffffffff4cffb1b75aff45ff4bbcffff5698ff39ff5cffabffb9ff2bffb8ff68ffa7a98d5fffffffffb8ff4cff45b59eff63ff92ffaaff9aff87ff9fff9cff98ffffffffabff9e4c5cff9dff3eff56a9ff, 0xffffffffff4e4f99ff3eb5ffa9ff41ff91ffffffffffff8d41a9549aff98ffa5ff4f5aff5cff9fffff9aff6aff4bff5cff8dff9c68ffffffff414affa69eff9affff9a8dffceffb4ffb2ff42ff32ff68ffa7ff99ff33ff91ff8bff4fff45ff9c66ffffff87a9ff9bffff4fffaaff9fffffffff5432ff92ff46ff528bff919cffa8ffffb7ffaaff91ff9cff5bffc59eff3affff6898ffff9ea6ff9bffffffff8b9e41ff87a9a5ffc1ff3bffffffff509a87ffffffb8a5ff33ff29ff50ff44ff874fff68ffff989c45ffffffff5a9a87ffff44ffb6aa]
private lemma ok1 : checkCert 0x800058014000000000000000000000000000 0xa40e8000000000000000000000000000 8917 10 code1 = true := by
  decide +kernel

end G14Leaf_H1_H3_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact G14Leaf_H1_H3_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H3_H2.ok0
  · exact G14Leaf_H1_H3_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H3_H2.ok1
