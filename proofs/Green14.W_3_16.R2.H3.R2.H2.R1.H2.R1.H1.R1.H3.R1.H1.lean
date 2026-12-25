import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H3_R1

-- Credit: @GusEllerm

namespace G14Leaf_H1_H3_H1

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

private def code0 : List ℕ := [0x9ba04dffffff4f9b51ffff5cb5ff23ffffff3b9269ff3dff6dffffff9eff9230ff42ff98ff54ff4cff41ff44ff94ff20ff4dff51ff9c53ffffff9eff41895dffffffffff9254a047ff5cffc3ff3dffc5ff44ff3eff4cffff52ff4cff9289ffff4769ffb5ffffffffffabff9bff4752928582ffffff5c92ff44ff89ff3eff51ff824fff6dff53b7ff0fffffffff925cff4cff1f899fffff83a7ffffffffb9aeffa7ffbbffb6ff4dffffff5437ff539bff1fff9cffc0ffa9ffa4ffb2ff74ffa294ffa1ff83ff4c876bffffffffff9bab89ffb96bff33ffffff92ff8941ff5dff9b67ff4dffffffffffff3e4ca0ffabffb0ff83ff44896bff67ff379fff8d554963, 0xff9aff84ff90ff8bff9effffffff87985affabffa7ffb2ff9aff9effaaffd3ffffffff908bffb24eff54ff6aff84ff32ff9aff4147ff44ff6889ff2cffff42ff87ffffa6ff87ffa7ffb9ffb1ff4eff38ff334dff85ff3dffffffff544dff5c30ff84ff37ff32ff44ff6dff6847a1ffffff8937ff8bff684fff82ff45ff665d34ffffff8dff929bff87ff94ffffff948783ffc5ff85ffffff46ff45924fff9fffffffffffffb79e524f92ff87ff74ff9cffb2ff66ff9fffffffffff4f9c6d83ff85ff8794ffff878b53ffa6ffffff9247ffb7ff91ff8bff41ff875da2ffffff4f89ff42ff4cff4eff94ffffffffffa58992ffa0ff74ff42ff444754ff20ffffff, 0x84ff9a874dff68ffffffffff94b49b4dff83ff74ff35ff68ff8b4fffffffffff8998a6ffaeff44ffb6ffb4ffb0ffa4ff94ff9effb2a3ffffffffff334e5aff829887ffffff4298aaffff98ff94ff90ff5a4f5cff9cffffffff8d4c98ff2bff47ffffffff94ff82b687ffffffff378da7ff84ff8bffa047ff4633ffc5ffffff5a98ff8bff834fff1effffffa7ff4c9aff42ffb2ff46ff82ff4dff32ff6aff91ff9effff9047ffffff89474fff3d41ffffff9eff9889ff85ff4fff47ffff9e8b5c54ffffffaeff4dffb287ff90ff41ffa7ffff9e8bffbbffc5ff82ff9aff4cffaaffff87ff9b91ff9fff9cff83ffff5aff906dffa653ffffffffffb94d8d98ff9c, 0x54ffa9ff74ffa38dffc1ffa8ff9fffffffc69887ff84a7ffffffff52ff3aff134dff3823ff9fffc5ff36ff2cff2bff1fff37ff4fffffff4d8741ffa3ffabffffffff54ff5cff8d41ff92a1ffaaffb5ff87a7ffffffff4eff36384dff4fffffff52ff4cff303254ff2eff2cff51ff5c4789ffffffff85b9c5ff54ff91ff89ff5cff38ffb1ffa1ffa6ff6affa9ff87ff8d83ff3bffffffff3bffa65c98ff41ffabffffff9eff3b5caaff9cff3affa7ffffffffa65aff9eff54ffb1ff90ff68ff4f41ffb7a1ffffffa18bff87ff8553ffffffff54aab0ff5cff8dff91831eb8ffffffff89ff8387ff6741ff85ff9fffaaff35ffffffffff893bffa798ff83ffa1ff, 0xff9141ffff83ff899cffffffff94ff9b85ff694fffffffa19187ff8bffff87ff9bff6dff9ca753ffffffff94ff874154ff4fff52ff445dffffffffff94ff983effaa87ff68ffb4ff9effa0ffab9bff38ffffffabaa5dffa6ffffffffff44a19aff94ffaa8783ff8bff90ff9cffffffa15affffa3ff87ff83ff8954ffb2ff38ff2aff3e41ffffff5a834fffffffffb7a1ff42ff9c4fffa7ffff91ffa187ffffff51ffa187ff9cffc6ff9eff4198ffffa7c5ffffff9ba7aaffa653c31eff9fff47ffffff4dbaff8dff92ffaaffb9ffabffcdffa6ffb7ffffffffffff3dff3a5a4dc39887ff6dff84ffffffffff416990a1ff74ff53ffaaffabffa5ffffffb998ff, 0x8dff5db292ffffff4faeffa6ffacff5affa8ffc3ff37ff4eff52ff8dffa7ffffff675aff6aff52ffa7ffa6a0ffb5ffffffc5b791ffff559b908942ffffffff449aff9487ff9cffff5cff54ff6dffaaffa6ff3eff91ff38ff4e41ff3dffff875dffff834fff69ff85ffb7ffffffa741ff5cff5aff25ff98ff3dff3eff3cffa6ff23ffaaff31ff38ff8dff3aff5d4dffffffffffaa83ffcf85ff6dffb74fffffffa191ff8587ffff6dff9cff87a7ffa653ffffffff87ff94ff89ffb23b5cff44ffffffae9aff9483ffc5ff6aff3aff68ffffff5cff68ff8389ff6d4fffff89ff54ff90ffff834fff2cff68ffc7ff94ff44ff38ff69ff3effffaaff945cff3dff82, 0xff87ff6aff52ffffff9241a7ffa6ff82ff555d8dffffffff4167ff97a1ffffff534db9ff3effddffc2ff19ff4cffb5ffa3ffffffffa34dff5a67ff9769ffa5ffdfffb7ff91ffc7ff9fffb0ff8dffffffffffaeaa694dff5dff53ffb0ffb7ff47ff97ffada7ffffffffa3ff69a1ff3a4dff53ff4fff47ff9cff91ffad74ffa9ff4e8bffffffff9f55ff54aeffffffffffbbff30da5d3affa8ffffffff41c65affa0a6ffc4ffa3ffffffff5a3aaeffacffa0ff30ffa8ffa3aa98ff36ffa7ff44ffb2ffffffffff5d52ff4cff4f5a3aff54ff55ffffffffffc2ac52a3ff74ffa0ffaaff3aff4cff4f44ffffffabffa5c5ff41ff74ff9fff4cff9cff54ffa0ff35ff, 0xff9bffa3ff5cff5aff69ff5d47ff31ff4dffffffffff51ff5d37ff555392ffa2b7ffa5ffffffffffffff5453ae9cffaa51ff5a83ffffffff3dff53ff3751ff47ffff6aa1ff1fff33ffc9ff66ff54ffacffafffbbae98ffbdff44ff9487ff9f91ffffff52aeffffffff44ff4d525dff6bff31ffff44ffaca0ff45ff32ffb8ffffffaeff445d5cffa392ff94ffa9ffb5ff4eff6dffffffb9ff54929bff9cff74ff5affa7ff41ff9190ffffa1ff97ffffffa4ffa151ff4dffb2ffa7ff6dff47ff97ff9bffa8ffa6ffa2ffff9b8287ffff4dffafffa7ffa6b8ffabffb3ff90ff92ffffff4dff5147ffa1ffafff45ffa7ff67a3ff55ffffffc2ffa246ff2fff4dff47, 0xffffffffffa1d05d92ff9b94ffa7ff9cff41ffff4dffffff674fff6bff26ff30ff47ff53ffc5ffaaffabff44ffff53ff4641ffa4ff2cff32ff3aff68ffffff4cff4fb15a92ff6affa8ffa7ff66ff4effc1ff5c83ffa6ffa9ff74ffffffffffffff51ff69ff54524dadff9bd2aeffaaffd3ffc5ffa1ff32ff82ff6affffffaa51ff41ff4dff69ff4068ffffb9a2ffb5ffffffffff52ae5dadffb59cff44ffc2ff83ff6dffffffffff5a6940ffa3ff52aeffb5ffa7ff5dff6dffa2ff839487ffffffad92ffffff9cff51ff94ffabff5522ff4effa2ffa1ff38ff74ff2aff40ff5cff2783ffff69ff519bffa3ffffffff41ff5153ff4eff1fff6aff4583ff40ff98, 0x89ffff4d5a985dffffff4dff4191ff97ff87ff9aff94ff8dff5dffa1ffffffffae87ff8d4cff4fff67ff46ffb8ffaaff9e98ffffff4d5aff9ab06d54ffffff5dff6b85ffffff829bff6bffadff3dff6aff44ff9e90ffaaff74ff4cff9affffff9fff3eff41ff90abffff4fb5ff66ff84ff35ffb2ff83ff4489ffffff3eff4cff41ff45ff44ff9f3791ffffff97418d5534ffffff6bff52adffff4dffff54ff53ff4d4fff35ff30ff45ffb0ff2effa5ffa2ff52ffff47ffaba3ff5cffffffff454cff5269ff4dffa1ff546b85ffb5ffffffadb1ffffffff54ff5244ff4da1ffb9ffa0ff82ff55ff31ffffa16bff6885ff19ffa3ffa5ff5a5dffff47ff4fff546d, 0xffb2ff9a89ffffff94ff9153ff8966ff41ffffffff874553ff4fffff4f4dff1affa9ff2eff745aff6b5dffffff82ff53ff3eff32ff5a40ffff82ff5346ff36ff2affffffffffffffb8539e5d91ff8946ff69ff6bff5a4effffff9bff98ff9182ff9eff89ffff415aff44ff3e4cffffff5a90ff94ff8bff2aff4effb5ff74ff83ffffffff405a98ff9089ff6bff36ff3eff414f5cffff36ff32ffa3ffffff4f5aff6a89ff83ff41ffa0ff9affff9aff9eff4091ffb2ff94ffffffffff9a984c87ff97ffa7ff678dffffffff97a1ffa9ffa7ffc58bff90ff94ff9affffffaa91ff5aff4fff9a89ff8dffffff87ff91ff9aff32ff8253ffff8dff91a0ffa9ffa3ff, 0xff25ff9aff74ffabff45ff27ff69ffff4cff4489ffa9ffffffff4caeff92899f6bff9b553bffffffa626ff4effffff85ff4183ff894fff23ffaaff68ff8bff90ffb7ff30ffffffffff3d3affc69887ffa7ff97ffffff33876dff1aff45ff8bff84ffffffff9aff9427b44f4dffffffff37ff4fff9b4eff5aff3bffb4ff39ff6a87ff90ffff4f84ffa7ffffa7ff5a8bff2effff9cff9effa1ff5aff94ff4eff31ff9fffb7ffb3ffa7ff9aff9bffff9cff5a90ffa4ff69ff98ff6b6dff3dffffffff455a408553ffffff9aff53ff40a1ffb3ff19ffa5ff6dff38ff3bffffffff875398ffa1ff11ff40ff7491ffc5ff67ff37ffa9ffff84ff8bff91ff37ff40ff44, 0x85ffffff46ff7491ff9bff94ffb3ff9fff8553ffffffff855392ff94ff8dff47ff745da2ffffffff5aaaff98b1ff39ff51ff90ffffffffff525198ffa2ffc6ff44ff94ffa8ff3aff46ff4eff32ffff4db1ff27ffafff21ff5a8785ffabffa7ffa9ffffffffff51ae8798ff4dff84ff9eff47ffa75dff74ffffff5451ffa7ff418d97ffffffffa787ff925dffffffffa0544d85ffa3ff74ffff4eff4589ffff4569ff9f6bffffffff4c67ff3089ff4dff53ff97ffffffff91aaff54ff4eff7483ff89ff90ffb1ff97ff98ff8241ff85ff8dffffffff97ff41ff91404eff46ff44ff89ff67ff8dff515dff69ffffffff54ff4c9297ffffff54ff44ff4c9785ff4d, 0xb7ffb5ff41ffffffff9851ff5dff9eff9053ff84ff92ff45ff69ff9baf91ffffffffff6aff4cff5251ff5cffa398ff54ff26ffff9caaffacffc0ffc2ffffaa84ff25ff46ff82ffd1ffafff6dffff5483ff44ffb59187ffffffffffff3a4c375191ffb4ffa0ffb5ffaaff6aff41ff9cffb2ff9eff8dffa7ff67ffffffff74ff5437ff3dff85ff9f5183ff27ff6dffff4cff98ff3eff9fff85ff3aff52ff39ff27ff25ff6dff5aff45ff87ffa7ffffffffffc3ffaf9151ff6d3e83ffffff948774ff1aff3553ffffffffffae98ffb2ff4487ff3a51ff25ff35ffa7ff67ff6dff5a9b1effffffff4c51ff4d91ffff9bffaeff678dffb2ffa6ff52ffabff35ffb3ff, 0xffff3cff41ff3affffff853cff4cff3aff894fff9aff9fff914dffffffffffaa9241ff9183ff8d6dffffffff41894effff40ff894fff94ff2bff52ffff414dff1eff74ff205d5affff53ff40ff44ffaaff5aff45ffffffff3e4eff52ff4c839cff3dff30ffadffffff44535dffffff5192ff38ff9fff44ff89ff98ff90ff4dff45ffffff90ff89ff4fff3dff45ff82ff98ff4da0ff534eff366bffa9ff8d55ffffff3d69ffafffa7ff9fff67ff45ffff895cffff4766ffacffff8939ffa9ffb7ff9cff54ffffffffb63754ff4effa05dffffff3d5dffaaff9cff54ff6dffffffff515dffffffff51985dff69ff6dff9e53ff1d37ffff6d4dffa0ffc5ffb1ff9b, 0xffc5ff3953ffa9525dff8dffffffffffffff4effad918351ff98ff9bffa1ff8987ffff446bff2aff2bffa7ff3537ffffffffffffff87914653adffa1ffa7ff44ff89375dffffffff82ff52308745ffb2ff32ffa5ff4dffff46ffffff4dff53ff82ffaa5dff45ff5192ff35ff4effffff4d40ff92ff8968ffffff53ff4dff52984cff8dff83ff9f85ff41ffffffffff5d4d9289ff85ff8dff45ff87ffaa67ffff92ff89ff45ff51ff52ff33ff4eff15ff1cffa2ff90ff37ffb6ffabff94ff53ffffff9247ff53ff87ff895d4f5cffffff53ff47ff41ff8bffa1ff97ff98ffa7ffaaffff47aeffa0ff91ffa9ff5cff33ff20ff4569ff35ff66ffa5ff83ff94ff8d, 0xff4f524dff1fff9fff83ffffff47ff875245ffa4ff35ff3dff51ff4e85ffaaffffffffffff9ca1529484ff82ff90ff91ff9fffb7ff3eff98ff9bff6bffaa6dffffffffff53ff8ba297a1ffa7ffb2ffa5ff6bff82ff9aff91ffffffffffbaad68ff32ffb087ff94ffa0ffabff38ff40ff90ffa798ffffff413aff91ff9affff4737ff19ff84ff33ffb2ff35ff4fff40ff6b89ffffff89a7ff5374ffffffffa15391ffffffffffa130538798ff67ffa3ffa8ff84ffff33ff4789ff6dff2aff35ffff47ff894fff2effa9ff9466ff92ffffffffff92a14d97ff87ff8bff37ffa7ff3dffffffffffb94497ff87a1ff98ffa7ff4eff32ff82ff0aff3aff4dff6dff35, 0x87ff49ffffffffff56ffb0b7a5b3ffbdff37ffffffaeffb7ff51ffab3bffb0ffa5afff49ffffffff5cabb04592ff4eff95ffff45ff67ffafff37ffffff90ff30ff373b52ffadffff6affabaaff22ff9cffff5492ffe2ffa8ffb2ff2cff95a0895dff4a6bffffffff37ff98ffa1ff8791ff9eff9b52ffff44ff4c4fffa7ffffffff97ff8752a18bffa4ffffffff37a187ff8b68ff94ff74ff41ffffffff689887ff8bffa7ffc5ff90ff41ffacffb0ff94ff6aff44ffc0ffff989bff4d4effffffffffffffffb6839cff98ad4eff1eff6a87ff47ff9f91ff9eff9bff90ff92ff41ff6b51ff35ff66ffffffff4c97ff47ff3352ffffffffb9ffd5ff87ff66ff3997, 0xff4dffd3ffc9ffd1ffc5ffa1ffffffa145ff3bafff9552ffff45ffaaff49ffa55692ffffffffff5297ff6d95ffafff98a0ffff53ffb1aeffa3ff9affaaffa4ff56ffb5ffffff56ff5cffa149ff48ff53ff90ff4bff35ff46ffffffaeff465cff3bff42ff48ff5697ff26ff3affff3b47ffd1ff45ff41ffffffffff523bff45855cafff6dff4d92ffa882ffffff4ea2ff98ff9aff52ffabffa9ff51ffffff2f49ffffffa1ff494effaaff85ffabffa6ff6affc1ffc5a7ffff9ca9ffb9ff51ffffffffffff204037a1ffc73dff69ffa75395ffffffffa2b7ffa1ff5495ff98ffbdff6a9787ffffff4240ff9aff41ffafff1eff23ff19ff3aff46ff4bffa3ff37ff, 0xff494bffb5ffaeff41ffc7ffff4f51ffa9ffacffb0ffa8ffabff44ff4e8979ffffffffa998ffa1ff9440ff37ffa2ffb0ffacffff5293ff38ff19ff4dff31ff69ffa3ffa4ff49ffffb9ffb7ff98ffafffabffa9ffffffffc8b4ffa8a1ffab94ff67ffc7ffa4ffff3b97ffff52ffb295ffc5a7ffaaffffffa731ff34ff40ffff4542ffb2ffaaffffff69a795ff56ffacff9353ffffffffffa749ff934eff559effffffff9e52ff5494b2ff26ffa6ff2eff46ff2aff97ff95ffff97a2ff42ff98ffaaa0ffffff45ffacafffa5ff47ff3bffa7ff67ffb7ffb1ffa3ff49ffffffabffa5a7ffa0ffffff45a1afff53ff97ff6754ffffff475548ff3dff3affffffa297, 0xb7ff51ff69ff37ff42ffb0ffc6ffa8ffa6ff26ff67ffffffaaffafff87b0ff679998ffffa89bffc2ffc4ffb4ffff4f95ffacffc0ff3effffffffa9ab45ff49ff4bff27ffffaf99ff74ff1fffd3ffa1ffffff42a851ff95ff85ff4eff69ff6790ffff52ffb2ff9fffc6ff9eff99ffabffff49ffaaffafff35ff67b0ffffffffff5441ff45b89e90ffffb7acff989289ffff45ffafffffffff5340ff424bff3bff21ff2dffffffff904f4b49ffadff95ffffffff4f53afff4745ffb1ffffff494bff42ff30ff906992ff6affffffffffff414bb3ff4f92ff90ffa9ff97ffabafff94ffc5ff4999ffffffffffac405392ff95ffa8ff9eff98ff97ff47ffa5a7ffff, 0x9e92ff95ff9bffb45554ffffff99ff46ff67ff374bff4fffa2ffffff47ff425253ffb8ff56ff4cff95ffffffffb294a749ffb7ff9bff974e85ffb5ffffffffffb29fff4f829251ffaeffffffffab49ffb1b2ff9effaeff90ff26ff44ff4effacffb4ffa5ffa2ffffffff3bab47ffafff53ffa2ff97ffff52ffa2ff494bffffffafabffa545ffffaf90ffffff524bffa8ffabffb4ff9bff36ff4cff42ffa5ff25ffa4ffaaff95ffff42ff41ffa597ffafffa3a7ffffffff4592ffa7abc3ffa9ffffa7ff979985ffffffc0ff98ffa842ff30ff97ffaeff99ffffffff455249ff37ff4e94ff24ffbaff3effacff368769ffffffafb8ffb0ffabffffffabff49a9ff, 0x408bff37ff2cff5cff90ff89ff49ffffb5a0ff55ff54ffc7ff74ff98ff9aff9236ffffffffffffffa6402182ff35ff2953ff38a1ffaaff55ff98ff87ffff8739ff58ffc1ff49ff516d4f955dffffffffffffa7a1ff99e2ff3132ff29ffa9ff47ffffffa7a1ff47c1ff56ffff90b6ffffafff3153ffffffffffff3b97ff42ac29ff31ff3effb3ffa9ff83ff349955ffb7ff9bff87ff1fffffffb2ff90a7ff4fff99ff53ff8749ffffffff40ff3b6aff92ff474bff42ffffff47ff424053ffd3ff2bffaaff87ff95ff52ff4fffffffffff4fa532ff4692ff6aff87ffa6ffa9ff52ff1aff47ff4249ff97ffb1ffffffffab9e90ff94ffffffffb7acff49b2ff94ff, 0x66ff45ff5498ffffff4ea1ff41ff66ff52c587ffffffff3752ff3dffc5ff0f41ffb5ffffff9040ff4e6dffadffa4ff9aa753ffffff3887ffffff8bff5a3bff4dff66ff1eff38ff58ffff42ff3852ff2aff9aff9269ff93ff54ff3dffff84ff6851ff49ffffff52ffc5a1ff58ff66ff98ff5aff74ff87ffffa1ff2d35ff54ff4eff89ffffff879aff46ff4251ffc9ffabffffffffff1ed040ffa368ff45ff495cff93ffff8bff4d3b2bffa0ff55ffffffa651ffffffffff6940534eff66ff4dff85ff5aff92ff5cff6affff8549ffa6ffffff51879aff94ffa3a1ffc7ffffffff8266a2ff5cff6affb2aaffffff94ffb78798ffffffff5c5a8774a4ffffffff4d, 0x84ff4dff33ffffffff94ffaa4987ff8bffb3b5ffada7ffffff6d84ff8bffffff41ffa98bff5aaaffa7ff37ffffff5187ffa7ffa098ffff52ff8774ff9297ffffffff40ff4e6dff91a1ff82ffd2ffadff23ff9affc7ff55ffabffb5ff51ffff8290ffffabff9098ff52ffff698bffffffff3dff424152ff82ffb5ff8bffffa8ffa2a4ff26ff92ffffff5ca2ffa0ff9cff56ff5aff66ff3daaffadffffffa88598ffffff41a1ffb9ff51c5ff54ffa6ffffffffb8ffb452ffa0a16d97ffffffff3da44effa6ffb0ffffff40a2aaffffb4ffa15cff51ff54ffffffff3440ffa1ff52ff353dff976affb7ff94ffffff5241ff9affa4ffaaff46ffff9aa6ff56ffc6ff, 0xffb8ff9c68ffffff54b0ff52ffb3ffa5ffafffaba0ffa3ffffffaf5aff6aff9eff49ff2dff4bff38ff46ff52ff17ff44ffffff55afff4784ffffffffacb947ff9ea0ff3790ffffffffa3b0ff9c58ff90ffb7ffa5ff69ffff3bff4d5affffff2affb038ff90ff5a5cffffffa5ffab5c68ff5292ffffffaab0ff5cff68ff29ffa0ffffff5aff6aff69b4908b4f89ffffff58ff8bff6dabff3dff51ffff3dff5aff8bffffffff51b4a9ffffffffab8b58a2ffb8ff3dff54ffffffff5a9a546aff5cff35aaffffffff4945b574ffffffb8abffa8ffa69887ff90ff93ff33ffffffff6a899cffb7ff98ff92ffa8ff90ff8bffffff98aaffb2ff9aff6dffa6ff92abff, 0xffa6ff9eff9affffbaff74ffa9a7ff36ff9cffffffaeffaca9a090ffb2ffa5ffffffaea6ffa9ff20ff2bff66ff51ffa1ff56ff58ff38ffa8ffffffffa6b7ffb03bffa99affb2ff54ff22ff48ffffffaf3b90ff36ff74ffff5aff74ffafffa9a7ffffffff553bff49ffa7baff6aa08dffffffffa3aeffb7ffb0c9ffffa38dffff8d9affe0ffffb0aaff41ffb2ff9cffff85ff51ffacff38ff27ffafff3dff5cff90b3ffa1ffa0ffa5ff4992ffffffffa0ffa5b0ff5c47ffa1ffffffa36affffac5affc4ff30ffffa9a0ff2cff54ff58ff44ff9cff42ff37ff92908b67ffffff549eff46ff5cffff3affaf5aff51ffffffaf5affffab4eff66ffd4ffb3ffc6ff58, 0x36ffffff54ff459eff3bff5affb9ffb3ffc1ff29ff44ff4da0ffffffffff49b938ffc8ff9a4eff9eff5cff5aff4dffada7ffff41ffa3ffffffff9cb0ff9e4eff4d91ffa9ffa1ffc5ffb8ff448bffb2ffffffffffff58a65a98ff91ffc2ff87aeffa1ffb7ffa8ff9cff9effffffff9e55aaff5aa0ffffaaffa084ffb2ffa7ffff9e8b66ff92ffffffffff37ff5a92b3ffff9eff90ff5ac7ff9affb2ffa8ff9cff4855ffffffb0a0ffa74eff2effffff4eff403b4dff2c6947ffffffff4b5aa9ff6aff55ff49ff54ff5cff4dff27ff87ff4eff47ff3bffffffa951ffaca0ff38ff9cffffffffffa940563affa8ffffffff6ab3aeffa8ffa984ff48ff58ff4dff4e, 0xff5a516aaaff4dffffffa04e74ff2dffa6ff492fffffff8da3ff1eff40ff52ff74ff66ff49ff9affc9ffff92aaff84ff9effada7ffffffffff4e6a68ff46baffb6ff49ffd8ff42ff52ffaaffffffba685aff54ffffffffff4e68b7ffae98ffaa9affffff5898a6ff48ffffffff9a4e689cffb2ffb4ffa8ffa9ffa7ff8487ffff40ff85ffffffff98ffaeafffacff84ff9affa0b3ff45ffe5ffa8ffd1ffb4ffaa37ff41ff23ff9cffa6ff2dff49ffffa1ffb0ff8da7ffffffffbaff9a98ff3bffa8ffac68ffa9ff49ffa7ff84ff9c87ffffb78bff904bffffff9eff3aff51ff1caeff9affff984eff2cff38ff32ffa6ff46ff48ff44ff9cffffffc6ff4e9084ff, 0xff74ff87ff4effffffffff456a85aeff8298ffffa8a642ffffffff4e87b7ff92ff90ffa7ffb0ff6aff0fff94ffff87d1ff35ff56ff42ff39ffc5ff2fff1fff47ffffffffffa0684effa79e8bffffffff9887ff8bffb5ff90ff93ffb1ffc1ffbbff9497ffb7ffffff44ff3aff46ff33ff3dff5cba52ff9a4fffffffff4eff94b197ffa7ff826d2d53a1ffffff9aff98ffa08dffb4ffa8ffacff54ffffffff55ff5cff74ae49ff4eff44ffabff46ffc0ff48ffb8ffb2ff42ff9cffffff55abff8592ff54ff52ffb4ffff9c8bffa8ff84b7ff90ffffffffa052ff5a6aff58ff40ffb7ffffffffffb8ab4effb7afffa3ffa8ff90ff69ffc6ff3898ffb4ff9cffffff, 0x9887ff58ff9aff6d6741ff91ffffffffffba4e68ffaeff38ffa7ffa687ff90ffff5aff498dffffffff4e45ff4fff51879aff9cffadff6dffff91ffa082ffffffaaff2dffacffa38bffffa394ff3affabffa8ff66ffa6ffb7ff79ffb8ff49ff98ffffffff8b6aa390ff69ff9aff6dff919effffffffa2aa8bff84ffffffb9a3ffb8ffa0ffacff97ffaaffffff58aaa2ff26ff84ff9485ffbdff54ff69ff6dffffffffb9ae8dff69ffa0ffb790ff79ff9aff919247ffffffb2ffa2b1ff8bffb5ffaaff22ff3dffb0ff6aff9aff91ff82ffffb0ffb1ffb84eff66ffff90a6ffff9c98ff79ffffffb7ffa74e87ffffff4f4e74ffffb4ffb085ffff94ff8bff90ff85, 0xff92bbffb0ff74ff67ffa3ffb3ffffff66ff52ff92a2ff5cff6a8bff9cffffff689887ff9a4fffffff6aff978bff85ff98ff8dff40ffffff928bff85aaff33ff9cff79ffa0ff82ffff8287ff5affffffff908bff8567ff97ff31ff8742ff9aff58ffffffffa78b97ff85ff23ff2fffb7ff872d4bffffff2949ff94ff98ff92ffffff6dffa38dffb4ff842fffaaffffffff4e408bff92ff52ff34ff90ff42ff98ff85ff6d97ff9cffffff6d90ff52ff48ff56ffb4ff5cff4eff58ff3dff9eff27afff9affff31ff68ff4587ffffffffb056ff49b4ffa0ff5affb1ff4effffffff8baa4dff56ffffff90a9ffb0ffa2acff6affa8ffb4ff2785ff66ffa6ff9cffff, 0xff8549ff48ffffff45ff588579ffc3ff6992ffff4e9affffff8dff8b49ffb3ffffffa08d79ff31ff41ffffff85ffb092aaffa6ffa8ff9cff52ff9aff87ffffffffffc7a0baffb78dff94ffaeffa8ffaaffffffaad787ff9eff9cff9aff90ffff9a69ffadffc198ffffffff3bff8d94ff31ff92ff90ff8549744dff1effffffff92ff9437ffb9ffadff45ff4769ffffffffffaa9741ffb5ff87ffad6931ff54ffc5ffff8b3dffb7ffffffffa4ff52aeffab94ff8779ff9aff6d53a7ffffffff68a292ff8dff98ff94ff90ffa0ffb9ffb3ffffff8bacff2fffb3ffa0ffb542ffffffff69928b49ff58ff51ff9affffffff849417ff2fff90ff69ffffff425282ff, 0xffc3ffa0ffcf47ff51ffffff51ff47b392ff45ffa8ffff8baaff58ffab91ffc1ff29ff9cffc9ffc5ffa4ff93ffb5ffffffffaa92c5ff69ff6a97ffffffc2aaff97afffffff418b67ff79ff87ffffffffff456aff4dff82c7ffb3b6ffffffff6a53c7aeff26ff9affaaffffffffffffff405153c7b7ae97ff54ff9eff38ff55ff6dffc5ff92ffb1ffa0ff67ff9098ffffffae9874adffa9ff8dff49ffffffffff4eff49ff5affb9ffb3ffb7ffb8ff54ba8dff90ffa3ffa9ff94ffff4eff94ffa5ff876a98ffb6ffb2ffaaffadff9cff84ff8bffffffff8b6a90ff94ffb2ff37ffb7ffacff6dffaa9effffff585cffa3ffb9ff94ff8dff6dff54ffffff8dffb990, 0xae98ffc2ffbaffb2ffb5ff99ff45ff4bffc1ff41ff9aff49ffa7ff1eff48ffa2ffffff9a5aff4cff98ff6895ffffff41ff68ff93ff924fff51ff53ff55ffff94ff9267ffff39ff4749ffa5ff5483ffa1ffffffa3ffb69bffa7ffabffa1ffff9a49ffb3ff27ffffff51ff6647ff4155ff54ff79ff488dffffff9b4790586dffffffff94ffa2ff47ff6ac7ffd0ff23ff54ffac85ff82ff91ffb5ffb8ffffffffae47918bffaaffffb09affffffffffffffff4fa2acc5af79ff3dff51ffabff4785ff91ff6dffffffffff91ba8bb7ff85ff94ff41ff6db1ffffaf9092ffffff94ff69ff349effa474ffffffff4fffafff51ae85ffb798ffffffffffffffb8ba8bb7, 0xff9affff9fff6891ff99ffa7ffffb1ffadff9b92ff98ffffffffff979b4d98ff84ffc5ff22ffadffceff4effff9aff9851ff45ff4cff99ff91ffa987ffffffffff51b1379bff98ff87ffa0ff94ff92ffa7ffa18dff90ffffffffffabb18d49ffffff9b49ffffffff9b92ff9affa051ff41ffa9ffff51ff49ff2dff4ec5ff2b3effadff22ff24ff55ffb8ffa6ffffffffa05193ff92b3ffffff55ff9bffa0ffc6ffb3ff5492aa83ff90ffffffffa3ffb1498da1ff9967ffffffff4e9895ffffffaeffab49ff4f94ff52ff45ff97ff42ff67ffffffa194ffa4ffa9ffabffffb2ff5592ffafff97ffbaff67ffa684ffb4ffa5ff90695affa2ffffffffffbdffad9b, 0x47adffabffffb9ff9eff92ff4790ff9fffffffff92a7ff3953ff9fffb7955cff48ff4affffffa29466ffa0ffffffffae479bffa7ff99ff1fffabff45ffb9ff4fffb4ff95ffa8ffadffff9590ff66ff9fffa95affffffffffffaead915cff9bff66ff94ff99ffa798ff5affa9ffb7ffb2ffa6ffa287ffb5ff9cff9a79ffffffff534194ffa9ff55ffffff9eff9bff945391ffa8ffb0ffb7ff79ff39ff4dff49ff3bff97ffa7ff99ff98ffffffb29bffb0ffff9894ff52ff48ff1cff44ffa9ff67ff99ff9187ffffffffffa14798ffb5ffc3ff82ffa74cff94ff68ff99ff41ff458dffffffffb795b2ffa0ffffffff4f95ffb1b2ffa494ffa5ffb6ffbaffaaff9b, 0xffffff98ff9b4953ff47ff29ff41ff4dff91ff97ff6794ffb4ffa2ffffffff9f539782ff8b87ff55ffffffa492ff87ff4eff94ff90ff8bff33ffa2ff58ffaaffffff8bb54dffadff27ff29ff42ffffff9487ffb5ff92ffa2ff44ff4eff33ff41ffb4ff9051ffffffabffb59f55ff9effffffffa4929fffabffb8ffb4ff41ffff4190ffd0ffa8ff9effff9297ff4eff87ff94ffffff978bff91ff90ff87a1ffffffffb7ffa7ff4549ff5287ff91ff9eff9fff39ff909853955c69ffffff4f92ffff94ffffffff58acff47a2ffa7ff9453ff1fffa9ff39ffc9ff29ffa3ffb4ffa8ffb7ff97ffffff53ff4792ffa7ffa5ff3eff4cff68ffa9ff979bffb1ffffffb7, 0xff51ff44ff46ffadffa9ffa2ff94ff91ff82553bffff4eff4fff33ff85ff92ff94ff98ff91ff1eff51ffff9853ffffff929f55ff90ffffffff945339ff4ea1ff99ff4bffffffaaff94ff53879bffff41ff4ba74958ff9effffff424dff3bff67ffffff51ff42ff67ff5affa78947ffa2ffffffffa74785ffffff4d92ff4767ffabffffffb0aea1ffffffffff49a1a790ffa5ff99ffab8bffa2ffffffff49ffa5ffabff4792c5ff99ff51ffd3ff2fff37ffffffc9ffabffa1ff51ff47ffb092c0ff97ffffffa398a8ffb4aaffa9ffffffffff924dff97a18bff82ffafb141ff9fff94ff9bffffffffff4c5aff5291ff97ffaa37ff9bffffaa67ffff4d49ffa7ff, 0xffff5a4dff68b4ff51ff2f9bff99ff82ff92ffffff94ffaeff85ff98ff9239ff33ff45ff5affffff953755ff48ffffffff3e955582ff51ff90ff8b53ffffff9f92ffffff4cff92894fff2effc2ff5aff2cff45ff94ff8bffff8ba7ff33ffabff9067ffa9ffff92ff2eff9aff91ff74ffffffffb5ff4aff4dff4b899aff91ff929bff99ffa3ff37ffa7ff90ffa9ff51ff5affffffffff51ffb03e9cff39ff4fff4bff9bff9089ffffff879a95ff85ffa2ff74ffffffff87b79a98ff46ffbaff48ff824effffa2ff85ff92ff91ff2994ffffffffff3e9a99ff4c4fffb7ff9bffb2ff45ff37ff90ff92ff36ff95ffff9a5aff15ffc3ffffff90ff92ac85ff30ff27, 0xffffffffffb7a44940ff9830ff66959affa9ffffffffffff4f66b2409584ff67ffffff49ffa74dff4aff41ffaeffffffbdffa4ffaeb6ff9affb098ffffaba9ffffffff4f9affa3ff529bff49ff41ff5347ff84ffafff99ff679487ffffffffff9b4f40ff479aff6aff92ffff4790ffa5ffffffff4d47ffa398ffaaff95ff90ff52ffa0ff6affb2ff92ffff9555ff99ffa7ff6830ffffff9840ff9bff90ff2dffffff3b4aff4c47ff20ffffff40ff4fff42ff9fff37ff4cff8729ff4a51ffffff3b34ff485567ffffffffb0ff4fa3ff959aff98ffa5ff45ff48ff55ffa04e89ffffffffffa44295ff906affa9ff4eff928bffff89ff98ff87ff74ffaaff55ffff, 0xff6aff9bffffffafffa589ffadffb4ff9fff9effff978bff45ffff99a7ffb6ff83ffa1aaffa0ff66ff93ffffffffb092ff904dff51ff5ab1ffffffffff5168984dffa187ac85ffffffffffffffaa98c3ffa0a8ffb2ffffffa4949fff68ff4effa7ffff53ff41ab95ffaeffa9ff1fff67ff4785ffa1ffffffa33bffff47ff94ffb2ff55ff52ff9542ffbaff14ff2affffff4767a5ffc6ffffffffffaa4751ff55ff53ffab9bffb8ffa7ff4cff52ffff5595ff99ffb1ffff51ff4794ffffffab954185ff9f92ffffffff9bff473bff5392ff9591ffa6ffff4fff92ff95ff8490ff9affffffffa1ff95516aff47ffa6ffa3ffc5ff4dffd2ffff529bffacff4effff, 0xff98ff92ff493bff48b1ffa0ff3eff45558dffffffffffff394d47ff8dff83ff41ff9456b9ff4bff51ffa0ffb4ffa2ff9bffffffffff51a29258ff5aff55ff5cff9fffa0ffb4ffa8ffabff99aaffffffffff56ff92b3ffaa83ff514db1ffffff519b87ffffffff983a4dffaaff42ffb2ff94ffffffaa92ff98ff45ff83ffa1ff94ff87ffb1ffffffff9b92ff42aaff94ffa1ff4aff47ffc6ff1fff35ff87515affa2ff90ffffff4fc7ff42ff45ff87ffffa8ff45ff94ffb25aff2effa2ffffffffa1874dff47ff1cff2cff4fff554bff685cffa640ffffff98ff5a3affffffffff54b05892ff42ff5affb7ffa9ffa2ff51ff8bffff90b4ffaeffa5ff84b8ffb2, 0xffffffffffff6aff5ab7ae3bffbd87ff9bffc3ffa5ffa9ffff56ff5a90ff44ffb2ff48ffffffff3effa3ae5aff4affc3ff90ffc0ffa5ff27ff44ff68ff99ffb49affff5a92ffffff98ff9b9affa1ffa7ffffb1ff9a94ff47ff97ffc2ffa5ffb8ff42ff8bffff98ff9aff27ffffffff48899aff393bff92ffff48a2ffa5ff97ff8bffa158ff34ffffff94ffb242ffffff4b9492ff08ff58ff4cffb4ff97ffb6ff87ffa25c4dffffff83ffa158ff9845ffffffffa95698ffa3ff94ffffa3a1ff4eff93ffb8ff90ffffae9bffb5ffff5aff9aff9b58ff97ffa2ffb1ff9251ffafffa0ffffffff89ff40ff493bffa9ff4656ff58ffa6ffa2ffbdffb5ff9aff9bffff, 0xffa6ffffffff99a65498ffff9aa8ffffff41ff985a6affff56a9ffb4aaffffff9affaaffb099ffffffff3b4bff54aaff46ff4aff4cff4eff48ffa558ffb6ff27ff84ffb4ffa0ffa9ff6aff909cffffa89b55ffffffff744099ffb7ff47ff8bff9bffffff4bff4e4aff92ff9aff9bff48ffff74ff482dffa158ff34ffffffff4fb7ffaa92ff98ffa1ff68ff9bff90ffb4ff30ff4cff2eff875cffa0ff6a4dffffffffffaeff56a9ffa8ff9bffb0aaff87ff6a98ff84ffffb7ff9f92ff4effff4ea3ffb4ff90ffffffff4b92ff68ff4cff0aff48ff444fff99ff23ff3eff4dffa9ff2effadff90ffb4ffc3ffff92ff48ff47ff4fff68ffb69fff3758ff09ff9e51, 0xffffff40ff9998ff8bff9bffffffaab0ffffffff9b47aaff87ffa3ff33ff32ff6affa6ff4eff68ffffffb087a1ff9998ff48ffb4ff9fffa0ff84ff8bffff98ff4792ffffffa8ffae9b905affff5affa1ffffffb2ff4b2dff5492ff6affb4ff8bffffffa15aff9b90ffffffff9854ffa132ff6affaaff4e9effffff56ae875cffff9eff98ff92ff46ffb2ffffff54ff4892ff98ff90ff46ff30ffb4ff4effa9ff84b8ff3eff6affa0ff9affffffff405a9affc7ff42ff66ff54ff48ff38ffff4130ff37ff4affbaffc6ff84ffffaf9effb6ffa0]
private lemma ok0 : checkCert 0x2000000058014000000000000000000000000000 0x408000a40e8000008100000000000000000000 11731 9 code0 = true := by
  decide +kernel

private def code1 : List ℕ := [0xabff6aff4143ff1dff51ff99ff9dffffff93ff4b3aff94ffbcff47ff2bff9e5bff4dffffffff9137ff413aff38ff54ffbcffa6ff2b49ffff9eff94ffcaffa6ff4bff4dff444684ff79ffff79ffffffffb3a4ff35ff4b6affcaff9aff9dff58ff95ffff9dff91a1ff4637ffabffc5ffff5b5aff478dffffff9497ff95ffa7ff9bffbcffa1ff3cff54ffff9dff2b49ff9eff468a57ffff97ff9dff3eff54ff95ff94ff8dff9effa6ff93ff18ffa4ffffffff4bff41a9ff3d5bff49ff58ff69ff97ff8a5aff39ffffffb5ff975bff79ff9d99ffffffffffff6aa69d5b41ff5fff95ffa4ff9bffbfff2dff40ff4effcaffb6ffb8ff39ff69ff4bff48ffaa848f4a60, 0xff53ff79a43bffffffff9e75ff4d91ff41ffa7ff9bffa6ff94ff8dffb1ffffffa09bff9fffa1ff53ff5479ffa3ffffffffa089ff9bff8dff955aff4eff58ffff9554ff9fffff3c4dff44ffffff4dff9591ff8a53ff83ffffffffff953991ffa984ffa369abffffffff94ffb7ff8a95a7ffa1ff56ff39ff54ff35ff3bffc5ffffff8dff8927ff31ff3bff39ff8aff3847ff79ffffff69959f9dffffff5a8dff9bff54ff53ffaaffffff5ba383ff4eff56a449ffffffffa4ad43ff49ff4dff35ffabff46ffff37ff91ff4dff3539ff5aff58ffa9ff5bffffff4dff995b4bffff5654ff93ffffffffffb5c6a0aaffffffffffa7b7aaa0ff2bff47ffa6ff75ff94ff, 0x5fff5853ffffffffffb589a0ff3fff98ffacffc5ffd0ffceff3dff408aff84ffffa032ffb6ff36ff1eff2cffb4ff58ff94ffd6ff8dffffffffceff985d9bffaaff929affa6ffffffffa032ff33ff9bff915dff2eff9aff1eff2cff2fff95ffb4ffa6ff53ffffff9a8affa6ffb434ffb6ff849dff83ffffffffffff8a9d5546acff4eff22ffd6ff44ff26ffc6ffa1ffb6ffc8ffa6ff8dffc3ff5fffffac9bff9fffd0ffc4ff2eff95ffb4ff84ff4bff94ff798f3e54ffffff3d51ff53ff58ff8dffa3ff79ffff8aff475bffffff3eff5379ff97ff43ff47ffffffff6a84ff3840ff3aff54ff58ffb6ffceffc8ff20ff3cff469dff83ff44ffffff47ff973dff43, 0xff9fff4bff33ff51ff5fa3ff5dff8aff3dffffffff3432be5bff1cff1effffffff4741ffbbffa0beffa4ffa7ff4bff56ffacff9bff58ff9fff899dff8fffffffffaa8fbcff569affffffffff4734bdff8dff405dff95ffa4ff83ff1cff4bff56ffffff40ff33ac26ff512292ffffffffff3b3d5dff95ffa3ff43ff55ff9fff8fffbaff4bff51ff5bff2cffffffffff41ab4eaabcffaeffffffff9ba3ff9536ffa6946affffffff9fff47be44ff9e9284ffffffffff4147ff4eff84349dffbcff26ff08ff11ffa6ff22ff1effaaff15ff99ff4bff3fffffff47ff5b9da4ff9fff23ff44ffffff9134ff3c57ffffff958a49ffff9d56ffffffffff49ab914d83ff, 0xa1ff47ff5dff928dffffffffffd69e47ff9f93ff95ff9bffffff9b5dff49a184a4ffff4bffffff56ff939dff94ff3fff43ff95ffaaff83ff48ffb5ff4bffff4b79ff97ffffffffac9dff975c8affc455ff8dff39ffffffff3744ff41ff5697ffffffff8aff9bffa49dff975592ffb3ffffffacffa49bffb484ff94ff795dffff41ffffffffff9e84a95dff55ff92ff2dff1dff94ff9aff3dff9fffffacff79aaff834bff18ffffff3dff794b49ffabff8aff97ff95ffffff5aff443eff99ff84ff9eff97ff8aff83ff3affa44e5b8fffffffffffff55324457ff34ff5fff569affffffff7946ff5557ff5bff8fff4e6affff4e3bffa1ff51ffffffffff324157, 0xff8aff44ff22ff5cffbbffa1ffffff923436ff3cff3affffffffffb7b9ffa3ff5a89ffa1acffb4ff3cff53ff34ffffffff935a9effceff4484ffffffffff3aff44beaeffac84ff8aff8d92ffffff3d5a9447ffffffffff4b5b4734ff49ff51ffb3ffffff5bff56ff5db48dff94ffff4195ff48ff9aff53ff8affff98ff5dff539ba7ff99ffffff5b84ff8aff53ff5aff36ff9affd4ffbaff98ff99ffff9a92ff949fffffffffffbab192ffb8acffc4ff9bff8dffabff4effa7ff5bff34ffff5ab4ff36ffb5ff99ffd4ff9fff48ff56ff94ffa1ff95ffa6979dffffffffadffac43ff34ffbbaaff94ffb3ff49ffffffffa34b5aff97ff27ff39ff29ff94ffc2ff, 0x9effae95ff9ba3ff75ffffffffa3ffa49e5aff6aff38ff4bffa8ff96ff39ff75ff44a0ff92ffffffff34ff9bff9544ffabffffabff4254ffb8ffb4ff38ff47ffc6a3ffa6ffc0ff6aff8f8284ffffffffff955aff54ff45ff42ff9cff9aa9ffa1ffff54ff49ff5a9bff92ff9fabffffffffff9a41a95a8fff758a4f5fffffff794dff84ff3dffffff46ffa99fff97ff41ffb755ff3aff47ffff3969ff8dff2bffffffffff3d4153ff4d97ff8dff48ff4eff895dffffffffff912755ff53ff4d47ffffff91849fffb5ff8dffffffff89bd91ff8dff8ab7ffff94a7ffffff53ff84ff94ff79ff4b9fffa7ff41ffff9147ffa3b9ff9249ff93ff37ffffff9eff9284, 0x55ff8dffff8d98ffb5ffffba89ff9f49abffffffa055ff48ff13ff1fff98ff56ff49ffffffffa14957ff56ff98ff548dff53ffff9fff95ffa0ff6a84969145ffffffaea6ffb8ff5bffb5ff55ff92ffffff99aaff9cffb4ff45ff55ff75ffffff99ffb5aa96ff5dff9bffae9affa3ffffffff9255ff5dff5aff41ffbdff49abff4bffd7ffffff79ff47ab96ff9affcdff75ff95a0ffffff54a3ffffff99a3ff9aff41ff1bff6aff9fffd5ff4affc7ffc5ffff3e95ff75ffff5c373bff38ff56ffff5642ff4bffffffffffae45a3ffab9549ff47ffff548fff39ffffffffff3d3e5442ff495b82ff53ff94ffffffff9e95ff995bff51ff4bff5dff96ffa1ffffff, 0xff5affffffff5cff58aeffb4ffa7ffa0c0ffff5aff583eff3cffc7ffff58bcffffff5642abff488dffacffb9ff98ff9cff9fffffffbab98949a3ffffa1ffa3ffffff545dff9cff58ffa3ff84ffffff3aff384aff24ff4237ff44ff56ffffff84ffaeff9ca3ff8a49ffffa3ff5dffaaff9cff54ff56ffb5ff479eff55ffffffffffaa46a1ffa0ff82ff8ac095ff99ffff99ff8d9857ff33ff9fff3dffffff9857ff84ff4aff8affffffaaffada3ffc7ff42ff84ff34ffb589ffa0ff48ff56ffffffff8998baff36ff42ff993dff9aff8dff39ffa1ffffffffffffae579584a3ff8aff94ff3eff3affa0ff48ffc4ffcbffb9ff58ffbcffacff3fffa6ff9aff9cff, 0xff98ff9cff75ff56ffffff95ff9451ff93ff8f3dff27ff47ffffa3ff94ff5aff3dff22ff5334ffffff8a5affa7ff99a9425b54ffffffff5457ff49ffa0ff84ff96ffa4ffa8ff9495ff9aff9effffff99ff9457ff75ff9a8fffbfffffffff568f9aff9589ffffffff8fc695ff89ff96ff9eff93ffffff56ffaa8fff9e9aff42ff98ff94ffffffff6aaaff9cff9aff56ff95ffab89ff8fffffff56ff48a7ff95ff8aff9cffaeffc0ff9affa0ffbcffa4ffa882ffffa19449ff99a9ff8dffffffffffff542595ff37ff5cff56ff422382ff3eff96ff93ff94ff47ff9affffff415489ffff5cffa4ffa7ffa1ffffffff825646ffa0ff3484ff3cffbfff3eff96ff48, 0xff99ff92ffffff919896ff16ff9a89ffffffff9aff9982ff79b5ffa98fff93ff94ffffffffff4689a0ffaaff9cff9fff95ff42ff8f3eff928affffffff94ff4a3b25ff42ffbbffa6ff48ff57ff34ffffffffaaa4ff44ff51ff3ea0ffbbff57ffff9542ffc4ff96ff94a3ffffff32ff42ff9689ffbbff57ffffa3ffaa9bff3fff99ff75ff93918455ffffffa955ff8dffb5ff4bffffff3ea3ffaaff9aff92ff1fff12ffcdff98ff79ff39ff75ff9cff9fffffffffffa48d9279ff9cff41ff8447ff1dff95ffffffffffa79a3d8fffffaaff3d95ffb9ffadff1bff55ff47ff75ffcaff27ff9fffa9ff91ffd4ff3e4a34ff53ff51ffffff33ff91ff9495ff79ff8a, 0x57ff8fff3bff3c8dffd0ffffff919eff42ff4bffa9ff93ffffff9442ff8fffa9ff9aff933cff1eff3b3dff38ffffffff8d49ff8fff9434ff38ff2cff91ff5758ff485affffffffae9495ff38ff48ffa0ffad8affffff9584ff47ff58ff96ffffff5792ff9bff98ff3eff89ffaaff96ffff475aff9fffbbff31ffffa08affa1ff4bff42ff53ff35ff8fffacff9a79ffffffffffc7ae89ff42ff99ffbbffa1ff98ff8dff39ff11ff1fff3491ff9affffff8dff989196ff9eff75ff93ffa7ffa43dff51ffffffffffff46a43b9bff95ffa9ffa3b1ff75ffbbff9fff48ff51ffffffa3ff4499ff3eff9fff9542ff91ffff9257ffc6ff47ffffffffffae4aff423b3e, 0xffffffa3ffa449a7ff35ff9882ff5aff99ff91ffff9cbfffff9f89ff39ffffb596ff5dff8affffffff4b56498fff41455c69ffff8dffa4ff42ffccff53ffadff3dff95ffa1ff14ff3cffffffffff3cff918d27ff9cff42ff8f37ff31ff99ffffff488f55ff3fff53ffffffff919e99ff8f79ff9aff93ffa957ffffff48ff5195ff3d69ffffffff34ff8dff938f5b4bffffffffffff46844991ff79ff5b95ffff498dff75ff55ff48ff8fff3dffffffbe3dff4694ffffffff558fff89bb9affff55a956ffffff4969ffffffff38a19cff8fff47ff8dff4457ff5bff79ff94ffffffff9c5b8f4bff9358ffffffff34ff498495ffffffffff349549ff4230ff4bff, 0xaa95ff3fff47ff91ff9fffbcff8a49ffff84ffa4ff44ff94ffffff349dff9aff44ffa6ff944bff3fff3cff97ffffffff82b4a78affffffb4ff999dff959c8f4aff92ffffffff4a9d84ff4eff58ff29ff1dffbcff92ff5aff5dffffffff9dff4e9c25ffffabb4ff27ff40ff75ff1aff5affbcffa3ffffffff3aa4ff945684ff97ffffffff9d985affaa8a34ff51ffffffffff9d5a8f8aff84ff4bff9cffa349ffae4f5bffffffffff3cff3f954982ff8affffffffffff3c82495395ffa3ff4bff379dff2bff39ff89ff91ff3bff35ff55ffff8aff569fff5dffffffff98ffa65dffa4ff39ffaa3497ffffff4b55ff49ff5aff94ff978fffff4d96ffffff9cff95, 0xa4ff8f45ffffffa1ff9e9dffa3ff4dff48ffa8ff8fff19ffbcffa6ffa9ff3dffaaff47ff1fffffffabff479d89ff97ff8affffffff979da0ffb5ff5affacff9cffffff95a0a4ff1aff45ffff9a8fff964effffffff829da0ff92ffbcffacff9cffa9ff97ffff9d8fff94ffb5ff45ff96ff5a584f5dffffffff845d56ff53ff3fffaeff82ff6aff31ff3aff8affffffaeff8aff945aff82ff91ff3649ff3cffff4951ff99ff9fff39ffff4944ff43ff4bffffffffffffffa7983eff44ff53b434ffa45dffff533aff1aff51ff9eff39ff49ff3c4effff9cff3cffffffff47ff44a7ff9f89ff84ffffffaaff6a83a4ffcaff9a34ff91ff3fffbcff9effffff82ff, 0xffabff3aff9eff93ffc4ff9dffffff8d4b3eff49ffffffff4fa6ff958284ffff9dff4f94ffffff554eff9d9c8f4affffffff493b47ff3aff1effa7ff45ff38ff1cffacff41ff27ffff479dff58ffff55ff9d8fff31ff9fff95ff97ff4fffffffff41b1ffffa1ff9fff4fff97ffb5ff5595ff92ff149dff83ff45ffbfffaaffffffffff3d4fff3aff34b4ff929dff9affa7ff3fff35ffaaffbcffffaa55ff89ff14ffbfff458fff918aff48ff96ff84ffffffffffff9da4558447ffa7ff3dffffffffff5527ff972dff3b47ff53ff345affffff84916aff39ff36ff4bffffffffff9897ff443453ff3bffa44effffffa49743ffffffff4eff553bff3491ffa7ff, 0xff2aff32ff5aff3c41ffffff3f3c5cff5dff14ff4e57ffffffffff9dff95419454ff40ff37ff3eff8aff82ff4bff4e424f5bffffff94a3ff99ffa0ffa4ff49ff2dff40ff3dffffffff3daa99ffa0ff58ffb9ff30ff3741ff53ffffffff2c3c57ff494fff3effffffffffa9ff545784ffb4aaff42ff94ff8dff4eff3eff3dff55ff51ff93ff9cff35ffffff82ffb3ff4e3eff57ff91ff539dff34ffffffff544e82a495ffffffffff953c3757ff9dff499effffffff41a7a3bcffffffffffff8dff3fff4741a054ff9cff29ff3eff95ff9aff5149ffffff9c47ff9f9dff35ff14ff4fff3789ffff4bffa7ff41ff2cffd7ffcdffc8ffc0ff89ffb9ffff9730ff58, 0xff49ff91ffc8ffff37ff84ff3aff99ff53ff42ff494dff9affffffabaa3c4effffff4b99ff34ff4dff49ff53ff42ff2cff9eff91ff8f5cff3fffffffffb19d8fffaaffa3ff8dff32ffff8f3fff91ff57ffffa7a0ffc6ff9cffffff9da3ffaaff8d4bffff8aff3f51ff97ffffff40ff3684ff5affacff25ff3fff3cff32ff4eff39ff3dffadff42ffff4231ff9c47ff9fffffffffa3414b5cffffff4e42ffffffff479d9eff98ffd3ff51ffacffa0ff3fff9f8aff14ff93ff2cff96ffffb3ff41ff9f84ff835354ffffff5aff849dffffffff3c5a41ff39ff29ff3fff75ffff3e4eff5cff51ffffff75a3ff8fff9d4b49ff5dff97ff37ffffffff9484ff3aff4d, 0x40ffffff9b51ffabff2bff36ff3fff4bffff9dff895affccff41ff83ffffffffff9d5d9b2cff3eff41ff5aff8353ff37ffff83a4ffffffffff8a519dff4d9bff95ffc5ff3fff45ff4bff41ffa4ff8349ff99ffffff832cff82ff35ff98ffffffff3c58ff9782ff94ffa9ff9bff3fff1cff55ffbeff39ff79ff9eff35ff9c99ff9dffffffff979bffa1ff9d8a5affaa57ffffff9d40ff41ff97ff3fffc3ffbeff3cff57ff49ffa6ff99ffffac83ff25ff95ffa4ffaaff82ff58ff39ff9cff948fffff99964f5cffffff95ff9dff5184ff9eff4bffffff539e34ffff418affc8ff3cffffffffff98b49d34ff53ffa4ffc3ffa3ff51ff42ff0eff1affa9ff9eff96, 0x9effadffa3ffa191ffffffffaeff5dff9c91ff95a1ffffffff38ff3cb5ffa9ffcaffad919eff4dff4bffa8ff988affaaffffffff98ff4691ffa35dff41ff5882ffff2c83ffff9eff95ff99ffa4ffff3e83ff39ffadff93ffaaff969fff89ffffff4655ff49ff2aff38ff36ff3eff5aff4dff51ff43ff943fffffffffff4396ff828dff99ff93ffb9a3ff83ff89ff3effabff4dff3fff53ff41a745ffffff3bff96ff9d51ffffffffffa6ff8aff37ffac8fff9f5aff45794bffabff46ff91ffffffffff5d9737a74dffffa749ff99ffffffff41ff9b97ff9dff548aff26ff5aff51ff45ffb3ff93ff23ff4bffaaff9eff91ff9fff99ffa4ff37ff9653ff83ff3f, 0xff2cffffff8f37ff97ff3e4fffffffff9795ff203bffff89ff8aff97ff2a47ffb5ff99ff14ff9bffa7ff3fff49ffffffff47ff4f84ff97ffb49d3e51ff83ffffffffff974195ff48ff8354ffd4ffc0ff3affccffacffffff41982cffa8ff37ff99ff1cff96ffa4ffffff9d20ffa4ffa6ffa1ffacff2c8453405affff41ff42ff3fffa4ff8fff36ff83ff96ff91ff95ff57ffffffffff943b8fff3f34ff51ffffffff5791ff39ff4195ff9cff3bff83ff795349ff8dff5dff3cffffffffffffae9e91ff49ff98ffacffa18a53ff83ff8dff3fff4bffa3ff55ffaaff89ff35ff8f46ffffffff51ffac9bff419743ffffffa1ff96ff49ff79a3ffb9ff98ffffabff, 0xff8457ff3effffffac9dff4d42ff3dff14ff47ff893c4fff20ff30ffffffff913dff4f2cff28ff32ffa4ffa3ffff3fff53ff2c49ff99ffa1ffff9fff3dff49ff4fff31ff32ff8dff51ffffff4fffa383ff96ffff498dff79ff2eff8f94ff98ffff4fff3fff2fff97ff9fff55ff8fffffa148ffb5ffd0ff08ff4dff28ffa7ff9bff838affff3f2042ff9affffffff97a435ff98ffff413bffa9ffbdff21ff15ffb7ff8fff9dff10ff95ff29ff12ff3dff45ffffff48975dff1fffffff793f4bffa1ffa7ffffffff418a9dff3fff79ff975334ffffffffff9eff959d414fff3dff493c54ffffffffa44eacff79ff91ff97ff47ffffffff98ff9791ff414754ff3a, 0x4bff34ffff96ff97a7ff1aff93ffb5ff9bff9dffffffff2cff9d9cff34ff943b3eff2dff8f58ffffffffffaea1ff8d79ff95ff48ffaaffacffffff539384ffb8ff9657ffffff419551ff9aff5dff89ffff53ff4b9fffffffff958a57ff3fabff3eff98ffa4ffffff57ff38ff3e84ff58ffa4ffffffff8a3e9fff5734ff3755ffffffff8a3453ff3fff58ffaeff4bff3c49ffff93ff893dffff53a7ffffffffa3ff354157ff3eff5dff9dff8fffff8facffb8ffceffbaff98ff9aff4eff96ff89ffffff474effbcff94ffa684ffffffff9b3bff42ff4bff8fff49ff5384ff83ff97ff8a48ff51ffff41ff9458ffffffffffffff9d35384dff8fff51ff45ff958a, 0xff9aff79ffff84ffa7ffa445ff55ffffffff559dffa4ff4884ff9c4fff57ffffffffffff55ba3ba089ff57ffffff4e9dffa9ffa3ffa1ff93ffaaff5784ff82ffa4ffffffff9dac558fff36ff98ff97ffa7ffff3bffff47ff57ff2cff3bff94ff8fff1eff48ffbc84ff98ff8aff9aff8dffffffffff9eff9891575545ff9741ffb5ff9bffffff944fff89ff8dff79ff9dff91ff974dffffffffae8a57ff3dff47ffa4ff42ffffffffffacff98463b9bffd7ff42ffa443ffffff328a4fffffff3dff4691ff93ffa0ff2379ff96ffffffa14fff91ff57ffb9ff41ff43845354ffffff47ff9557ffffffffff95ff9857453aaeff3dff38ffacffffffff54478996ff, 0xffffffa7a4ff3bffaaff2dffcaff96ff89ff41ffc4ff8fff91ffacffffffff8f4bffa4ff419dff9184]
private lemma ok1 : checkCert 0x1000048034000000000000000000000000000 0xb40ca108020000000000000000000000 6185 11 code1 = true := by
  decide +kernel

private def code2 : List ℕ := [0x20ffa4ff4439ffbfffddffa7ffffb3ff526aff74ff85ffffff3e49ff4cffa5ffa4ff44ff6aff5bff4dff525cffffff3552ff58ffb8ffd9ff1bff37ff91ffbbffff584dff34ff5cffb4ffa4ff2dff45ff4fff49ffffffff562aff3a39ffa7ffff48ff4f6aff22ff85ffa3ff4daaffffffffffb2a052ff68ff56ffa48dff91ff4fffff48ff52ff49ff32ff68a2ff85595dff3cffffffffa0a559ff74ff3eff35ffa9ffcfffa4ffffff525993ff87ffffff91a5ff53ffa0ff5bff3cff52ff3bff936affffa5ff855cff4fffc05affffffffff4c5bff52b2ff5aff92ffa759ff4dff37ff3dff44ff5dff58ffa3ffd2ff9cffaaff34ffff415cff84ff85ff4f545f95, 0xffb5ff5b59ff79ffffff50ffaa5cff5affffffb8ffa0ff9cbfffa75bffa4ff3affbbffff52ff9cff3959ff9e3fffa5a969ff54ffffffff4250ff4487ffa4ff2fff37ff4fffffffffa44435ff504eff32ff36ffffffffa453ff4dffa7ff4eff30b7ff41ffa5ff4f5aff38ffffff4db3ffaaffa2ff52ff50ff9eff44ffa55cffffa78dffffffa25c85ffc3ffadff93ff68ff54ffff43ff4dff48ff91ffb3ffffffffffff91539d54ff5aaaffff53b3ff2aff37ffd9ffbbff5cff4487ffa5ffa0ff93ffffb4ffa3ffa0ffa2ffb2ffd9ffadff9cffa4a7ffffaa4f5dffffffa753ff4f796affff4dffffff59ff4952ffaaffff52ff58a2ff53ffceff34ff92ff3aff, 0xff44ff40ff59ffffffffb34e3bff53ff2effc4ff42ff35ff37ff92ffaaff44ffa0ffffffb8b3d3ffa5ffa4ff43ffabffffffffb4509eff4eff44ffa0ffffffff50c741ff53b3ff99ffff4ea4ffff9eaa5bffcfffffb7ff5dffbfffabff92ffa4ffc4ff2eff4c59ffceffffabff4eff59ff3fff4fff5bff53ff4dff41ff9dff99ffa3ffb2ff52ffa558a2ffffff3fa3ff9eff29ffaaffffffffc4b610ffaaa2ffffffb2a3ff4eff9effb7ffaaffffa2ffaa87ffb9ff59b8ffa5ffff5aff5ba4ff445cffffffffff3bff422eff52875cff5aff27ffffffffff4e49a7b5ff43ffab5dffcbff99ffa0ff9effb3ffa3ffffffffff43ff41a2ff9cffa4bfffa7875bff, 0x3aaa63ff99ff4effb2ff5aff4fffa7ffa4ffffffffb4aa50ffb3ff5cffa3ff4cffbaffd9ff5fffffffffaaff5a3a59ff5fff94ff5bff99ff53ff5cffc2ffd6a4ff58ffffffff5059ff9daaff5fff48ff4fff9cff91ffbf9269ffffffffffa75a5fff42ff63ffd2ffabffa5ffafff99ffa9ffb3ff93ff92a4ff44ffdaff43ff54ff58ffcaffb28d74ffffffffabaa43ffb4ffa4ffb2ff58ff49ffff404fffff4059ffffff4e35a9ff36ff8dffffffffff4e403fff4f5affa2ff25ff43ff2eff9179ffffff4050ffc7ff44ff43ff49ffff40ffb4ffa0ffa45aff3cff9cff9eff99ff24ff32ff4cff53ff4fff5cff595bffff5bffb6ffceffa4ffffb3ff50ff5bb8, 0xffb28dff9eff5b59ff9c67ffffffacff9dff48aaffcdffa0ffffffff9eb9a79cffd3ff30ff90ffccffb8ffbfffffffa2ffa5ff53ff9db3ff6385ff91ffa3ff7969ffffff91ffb9a3ffadff4cff59ff9cffffff4faaa5ff4bffffb2b3ffc1ffc9ff30ff67ff3dff5bff3bffafff48ff56ff9fff93ffa7ff79ffffff54adffffffff52ff4cada0ffa5ffa4ff5c4dff1fff41ffffffb3a3cfffffffffff5b59afffbaffa41fffb3ffd5ffc8ff56ffabff49ffb5ffb2a7ffffff525dffa3938dff58ffffafffabffadffa3ffff59a7ff93ff39ffa0ff85ff4fffffffff5b69a3ffbfb3ff53ffffffff91ff445dff85ffa5ff69ff4858aaffdaa25f92ffffffff9eff, 0xff56ff90ffffffa267adffdaffc8ff45ff2dff97ffff4fb9ffa0ff91ff49ff52ff549959ffffffffff8d4830a4ffa0ff9effa7ffb2ffa2ffffffffffff9eff91ac4047ffb3ffcaff3dff56ffb2b7ffccffa0ffa3ffffff9eada7ff26ffa2ff22ff4bffff47ff598dff9dff50ffffffa3adffac58ff18ffffff47ffa434ffa249ff4f5dffffffff4d475aff58ffacff4cffa2ff50ff44ff9effb2ff3fff4bffffff308d59ffff595cff4f5bff9cffffa5ffffffff40915dff85ffbfffb8ff8dffff47a3adff37ff9fff49ff9cffffff5d8da7ff4f63ffffffffff48aaff41ff5dad4dffffffad4d8dff4fffd7ffffffffaca5ffa0b7ffa2ffffffffadb8a4ffa0, 0xffffaa5f79a7ffffffff529c3fff5fff97ffaaff68ff67ff5cff40ffa2ffb7ffffff525fff975dffffffff5bc5ffbbafffb7ff67ffffffff45502aa7ff4cffffff4fb8b9ffd0ffc6ff5fa5ffffff4cff5dbfffb8ffffff4056ff5caaff4dff97ff93ffbaffd9ffffffa5b8ffaaffada2ff68ffffffff63ffb4aaff5d4050ffff5dff5652ffffffffffff4856ff525dff4ba95f49ff4385ffffff3fff5fff47ff54ffb7a9ffff4763ff33ffc3ff5bffffa99cffffff9c63ff5facff29ff43ff68ff93ff5cffffff69a9ff63ff54ff5caaffff5694ffffffffff525d5fbfa291ffffff4bff9456ffffffffadb4ffaca268ff93ff45ff5079ffffffff67c9b8ffbf, 0xffffffffa34985ff45ff4dffadffa5ff5dff91ffffffa9ff52ff49ffa2ff4d4bff9cff39ff91ffa5ffad79ffff695bff3dffff49ffbbff93ff4dffffad91ff5bff9cff39ffffffff5dff4d4ba3ff9fffbbff52ff3fffacffa2ff91ff9cff39ffa5ffad7947ffabffffff5d56ff6aff5bff3cffcfff4dff22ff79ff3aff54aaffffffff4dff5291ffc55dffffffff3d6a4cff5cffabffa9ff5269ff93ff5bb35fffffffff9c50ff5fffaab5ff5bffa9ff90ff43ffacffc9ffabffa3ff1fff2dffb9ff3bff97ff53ffffffff5250ffa95dffaaffacffb2ffb39dffbfffadffff4effcdffa5ff50ff5bffff5b69ff24ffacffafffb9ffa9ffff5daaff32ff41ff56, 0xffff5bffffffaf91ffab5dff9cff93ff47ff56ffffffffffb8baffbfb7ffc7ffa35dff67ffa5ffa4ffb4ffafff3fff9fff97ffabff43ff93ff56ffc5ffa2ffc9ffffffa3ff40ff5647ffaaff50ff5b79ff99adff2affa9ff49]
private lemma ok2 : checkCert 0x40080058014000000000000000000000000000 0x8000a40e8000008000000000000000000000 2137 8 code2 = true := by
  decide +kernel

end G14Leaf_H1_H3_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact G14Leaf_H1_H3_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H3_H1.ok0
  · exact G14Leaf_H1_H3_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H3_H1.ok1
  · exact G14Leaf_H1_H3_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H3_H1.ok2
