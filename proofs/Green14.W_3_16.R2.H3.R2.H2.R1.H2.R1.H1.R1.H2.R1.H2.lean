import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @GusEllerm

namespace G14Leaf_H1_H2_H2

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

private def code0 : List ℕ := [0x9546ffffffffffbc9abd54ff5affffffff57ff43a88affc4ffff43a2ffafff89ff83ff47ffa6ffff5230ff34ffffffb54294ff8445ff66ffff49ff94a5ffffffffb59aff8affa1acffa6ff98ffa2ffff98a5ff83ffafff9bff9fff69ff4aaaffabffffffffffffccd345b5ff2bff5affb6ffc6ff41ff94a8ffb3ffdfff5bffffffb6ffa2ffb8ffaaa1ff5bff5784ff82ffffff54b8ffb79895ffffffacff5aff84baff36ffffffa6ff4e3d5bff3eff9bff95ff98ff41ffffff54ff5284ffb5ffe3ff82ff95ffa5ffbcff47ffff5441ffabff9bff38ff9eff5bff8aff36ffa8ff9843ffff41ff43ff68ff44ff52ff46ff9bff9effa8ff25ff4589ff505da98f91, 0xff689cff94ff4affd5ffc3ffcaff41ff2aff40ff9eff82ff44ffc5ff3eff98ffa695ffffff9ca6ffa8ff52ffbcffd1ffc1ffbeffdbffb7ffbaffbdff3eff42ff94ff96ff3affb5ffacff60ffaaff87ff41ffff475bff44ffc3b3ff83ffc7ffffff98ff9effc5ff87b3afffffffaf9cff5d9bff92c43dffffffafffa5ffd698ffffaaffaf9eff83ffb5ff84ffff4ea1ffb9ffa6ff4affffffffff4c47a5ffab98ffa8ff9bff60ff4aff3fffc5ff41ff94ff84b3ff49ffffffffffff5c45ff4789bdffb5ffc5879fff57ffffabffb3ffa8ffff4cb5ffceff3bff4aff60ff5fff38ff4eff52ff9fffa1ff75ff57ff44ffdfff94ffffffffff52abb7a284ffc2ff41, 0x9054ffa5ff44ff5fff9a8da096ffffffffff54ffabb8bc4cffaaff49ffa6ffa2ffffffff9cff75aa54ff50ffa2ffc7ff45ff5dffd0ff5fff6684ff44ff60ffffffaba294ffbaffff8298ffafffffffffffab43ff4982ffaaff42ff3a98ff9bff9f68ffffffff849cabffffff52ff4a59a8ff47ff34ff3aff60ff92ffff2baaffffa89effbaffbcffacffa2ff5aff5dffffffff9eff9a4ab5a1ffc7ff9bffff4eff84ff9bffa2ffff4e68ffd0ffa6ff41ffff4a5aff92ff9e2affffff59ffa695ffffffabb8ffb5a1ffbdffaaff9bff9eff41ffc7ff5b40ffffffff5d9bacffb3ffd9ffa6ff9effa8ff41ff87ffc5ff9582ff83ffffffffffffb6ffa8ffaab559, 0xff5dff68a2ff27ffacffffffffff50ff529c4587ffabff3fff9fffff54ff4947ff5dff2b89ff94ff5bffffff54ff5d5aff6890ff59ff6dffffffff8954ff5247ff43ff49ffb5ff5bffc5ff59ff57ffafffabffffffff43b73dff2dff59ff49ffcbffafffff4eff525dff45ffb3ff75ffaba1ffd2ffff57ff54ff5dff75ff45ff52a3ffffffff5d954eff44a2ff69ffacff3fff9fffffffffffffb8b94eff94ffc4c2529c84a9ffffffffff5da98450ffffffffff49a1b7ff50ff80ff5484ffffff544989ff385affffffffc454ff5d89ffa1ff98ffa3ffffffff5dffa344ff3e54caff3dffa8ff94ff9e52ffff9f92ffffff5d4ea2ff9cff9affffffff57abff, 0xff30ff46ff924cff5dffa2ffffa9ff75ff4c52ffff98ffa1bbffaaff3cffadff34ff49ff90ffff46ff52395fffffff54ff4cff5339ffbbffa2ff33ff5bffb3ff43ff9c3fff4d423dabffffffffffffa64e5d84ff9caaff98ff9eff8dff90ff54ffffffff5d404eff89ff5bffff8d9effff9f3aff5fff57ff42ff945affff95ff53ff84a2ffffffa6ff2584ff8dffffff54ff95ffa1a6ffa8ff9cffacffa2ff53ff8d87ffff543fff37ff75ffffffffff52b384ff5aff26ffa8ffacff44a6ffffff954eff44a2ffffff4e549cff94ff3affffaf9ec43dffffffffa65a54ffffff43a15cff38ff2dff3affd2ff9affffffff454350ff54ff529cff9fff3cffbaff, 0xff3457ff9f84ffbcff94ffadff92ff89ffffff759f30ff2cffb5ffa5ff90ff98ff8dff5da0ffffffff844195ff49ff9fffa3ff47ff5dff90ff98ff89a95bffffffffff80ff95525fff4739ffffff46ff19ff25474dffbdff27ffa9ff41ffff92ffaaff25ff4175ff33ffffffff92545dff80ffa0ff90ff8aff4aff5aff4dff25ff83ffaaff84ffc3ff45ff29ff15ff6dff60ffffa2ff46ff60ff5aff4aff47ffffffff4780ff1575ffb5ffa9ffcbff23ff69ff2b4cffff5441ff45ffadff90ff36ff495fffffffffffff98a9cf5dffb5ff8dff462faf3bffffff5d9bffbbffffff4ea1ff9bff82ff83ff98a9ff92ff46ffffa1b8ff39ffffffffa998ff9cff53, 0xa99c8450ff9ab7ffffff75ff45a1ff5cffffff5cffa0ffa92dff75ff25ff46ff599bff41ffffff4cffa0ff8050ffaaff9aff90ff59ff98ffa9ffcfff19ff92ff8a3bffffffa175ff9cff98ff80ff3bffa9ffffff80ff392cff3a6dffff8025ff59ff1947ffffffa0ff98ff9bffcf80ff92ff418d57ffffffff9cff80ff952dff8d9b3fffff542fffffffff9bff59a980ff98ffa1ffffff4e455dffd7ffaaffbdffb5ff8dffffff98aa46ffacff2bff92ffffff3e52ff4ebbffa3af43ffff50ff54ff5cff9fffafff5dff89ffffff8457ff9fff4cffffff8a9fff9aff9c80ff2cff8dffffff5d8d98ffffff9c4c89ffffffff50958affaaff98ff8d5c34ffffff, 0x9bffa3ff9857ff50ff68ff33ff9f9546ffffffffff84ff53809fffa0ff3bffb7ff464dff1fffafff5dffffffffffff4642543947ffafbbff8dff60ffa9ffff54ffa2ff9cffffff8a80a0ffa6ff44ffc2ff9aff13ffa1ffbbffffff45ff9bff989cff95a9ff92ffffff3bff39ff38a0ff3aff9cffff45ff98ff95a9ff9bffaf52ff90ffaaffffffff4cff8439ff5095ffa1ff47ff45ffacff98ffbcff54ffa0ff8d46576dff2fffffff545dffaaff4cffffffa034ff98ff59ff5dff8aff9a80ff60ffffffffffff49ae8aa054ff50ff5289ffffff424692ffffffa0ff543bff92ffaeffa9ff66ffa2ff4aff4cff52ffff5d59ff60ffffff2c1949ff41ffffffff, 0xff9c8925a5ff60ffb7ff59ffffffb09ccdffbdffffffa598ff75ff9fff57ff94a3ff90ffa2ffff5fff9c41ffa1ffffff2aff44ff5f2bff19ff27ff3fff3bffb7ff2dff50ffcbff9bff7595a9ffffff4154ffffffffaeffaa25ffa3caffa9ffffff9a80ffa3ff90ffa9ff4147c7ffacff3eff2bff9cffffffffa689a5ffb5ff92ff8dffa1ff9bffaa5fffffff4d3aff57ff41ff98ff33ffa9ffa5ff5fffa3b7ffffffffffa6ffae9bffbac4ffbb80ffa3ff92ff28ffacffb0ff69ffaaffa2ff909fa0ffffff9bff4d53ff57ff54ff98ffa6ffa8ff90ff59ff5cffb5ffa5ff3fff5fff45ffffffff8d5447ff5fff57a3ffffff59ff415fffffffffae84ff94a2ff, 0xffbbffa8988dffb5ff83ffff9aa9ffc1ff8a87ffff47ffa3ffa6ffaaffffffcaffaeffbaffaa84ff54ff2bff9effffad8dffe0ff34ffffae98ff8aa0ff87ff9aff42ffffffa8a0ffffff52ff8a549effc0ff32ff53ff24ffbaffc9ffaaff9aff2aff10ff44ff94ff75ff42bb80c757ff3dffffffffaaffa657ff5fff9bff4e95ff47ffff89ffb5ff75ff959fff8dff83ffffff4e9cff98ff8d90ffffffff68ff3aa3ff80ff9fff4cffa2ff9a47ffffff98ff9a8057ff1dff5fff45ff2cff9cffffffff595fff5795ffa3ff90ffcdff8dffd5ff33ff832bff4effff95ff89ff33ff53ff83ff4dff8dffa35cffafbbffffffffff988047ffff9857ffc375ffffff, 0xff75ff45ffaf41ff8dffffff46ff54ffa3ffac98ffc2ff53ff8aff3aff9cffb5ffff9c83ff5fffcdff49ffffffff8ab345ffa3ffafff37ff2dff8da1ffffffffffff498abca1ffadffaaffb6ffa6ff9445ff6da987ffffffa6ff5bb3ffb8ffffffffff45833b4cff49ff5bff9eff8dff98ffdfa0ffc2ffffffff4caeffa8ff5b9ebb80b9ffffffff84759bff4dff47ff45ff5aff4effbdff3cff92ffb8ffafff42ff82ff6dff9aff9effffff83a0ffa9ffb3ffaf41ffa6ff2bff98ff5cffffff4741ffffff9254ff4cff50ffc2ff75ffceff11ff1affa6ff42ffa2ff5cffbcff4eff44ffc1ffa8ffafffffffa0509b8dff6dffb7ffff9284a3ffffffffff46a6, 0x17ff6dff43a1ff0bff419546ffffffffffffffffadaed7aa3aa3a1ffb5ff5bffdfffffff43a9ff3bff46ffb595ff2affffffa95b41ff9affa2ff25ffffb792ffbcff9effffffbbaeffadff9cffa9ff25ffd5ffb5ff4583ffffadff41ff92ff9bffa8ffdf8da0ffffffb7a1ffa9ff75ff6dffddffd2ffbdff50ffdfffcfff5bffafff4eff42ff82ffb3ffc4ff98ff9effffa9ff92ff9bffff5cffa9ff84ff49ffb8ff52ffaeffa0a1ffffffff456dff49a9ffadff25ff9247ffffff3f5490ffa6ff98ff5bffffff9ea9ff9bff5b82ffffff5cffa9ff45ad839cffffffffa9849ca3ffffffff9ca05bffa3ff4dff34ff54ff5fff19ff25ffcfffb3ff98ff37ff49, 0xff9cff95ffc4ff59ff94ff54ffaaff2aff90ffaeffa3ff82ff5bff8dff4eff44ff435cbbffffff845bff43ff49ffff9cffa3ffffa3ff4549ff14ff27ffff84ff3aff8743a1ffffffffff5045b59cffb0ff949effffff9cffa149ffaf9bffff5bff4583ffffffff43aa95ffffffff593aff42ff8affaf45ff43a1ff27ffff495bff2d2bffffff4c3aff9bffa1ff43ffd5ff49ffbdff83ff41ff8719a9ffffffffffafae84a1ff41ffffffff92a184ff45a3ff52ff5cff54ffb5ff4cffffffffffffaeffb3a88a45ff4da1ff6dff8dff54ffa3ff82ffa6ff84ff9487ffffff94aeffa2ffa9ffa6ffa8ff43ffffffff90ae84ff94ffa2ff87ffa8ff4effa6ff59ff, 0xffc5ffffff47ff3fff2d4975ffffff5d476dff59a9ffffffffa1ffd0aaff87ff44ff4cff948aff84ff9bffa3ff9846ffffffff54ae89ff98ff83ffffff8a34ff4affadff9effa9ffa2ff5bff83b7ffb5ff45ff59ff2bff1eff3fffffffff4e5bffb580ff9cffaaffa2ff2bff6d9fff8da0b950ff22ffffffff4395a2ff9effaaff5bff8aff8dffffffffbd9ead47ff5fff5affbaff83ffffffff5b80ffa39effaaff84ffb0ff94b3ffffffff8db3ffa39eff83ff9b90ffffff9affaaa1ffa3ff90ffa8ffa2ffff8aff9cffb0ffaaff54ffd3ff94ffbdff82ff2affff94a2ffffff5b95ffa1ff90ff8dffacffffffff45a19232ff43ff2aff942bffbc9eff44ff, 0x45a9ff9cff5cff9483ffbaff5dffa2ffa1ffff38ff43afff59ff5bff3fff8dff9e2bffffffffa294ffbcffaaff4c87ff9bffb7ffb8ff89ff3fff9eff47ff54ffffff3eaeff4953ff6dff68ff82ffffae84ff4eff5946ffffff8941ff4cff6dff83ffffff54a3ff83ffc4ff9eff8ab7ffff41ff6d3fff59ff2ba0ffffffafa2ffffff9c89ff9bff87ffffff9caa80ff3a9fffc3ff83ffbaffffffaa53b3ff8dffadffff47bdffffffbc9eff94ffb5ffffff4c8aff3aff829cff5dff83ff68ff84ff98ffc3ffffff539fff4cff5ba2ffffaf8dffadffffff5dff4dff87ff45b3ffff4583ff8dff492bbbffffff47ff5bff9fff4934ff83ff9bff10ffa1ffafff19, 0xa133ffa8ff68ffaeff92ff52ff59ff2dff80ff2bff83c5ffbdffffffffff539c3e9fff33ff5bffffff549cff53ff98ff46ff4147ff2b75ffffffffbbffa333ff3aff5affa147ffb5ffffbbffa03fff1bff10ff41ff13ff5bff2bff53ff9b4dffffffffbbafaeff90ff9b8dffff43ff75ff89ff68ffffff94ffa2ff9ab0ff9cff95ff4cff68ffb8ff80ffffff9c53ffbcffb3ff45ff68ff5aff5cff949eff84ffffffffaa9cffa2ff4c95ff5bff83ff6dff5dff89ff8dffbaff40ff5aff68ffffffffffb0a237b7ff68ff3f9ec4ffffffff5a4989ff43ff54ffffffffaa9c84ff4cff4547ff4effffff9cff83af3fff9ba934ffffffff5cb333ff3bffa9ffffff, 0xff9affbbffffff4746ff5c5792ffb3ffc1ffb6ffa98287ffffffff9cff54ffb19fffff5fff9cff54ffab90ffff549bff52ff47ffaeffa5ffffff9047ffb28dff80ffffffff3e9fa5ff9bff5f98ffff4eff4cffaa9549ffadff5dffb3ffffffff49ff4fb2ff9eff52ffaaff37ff9f95ffffffffa5ff47ff9fff4c3aff52b4ff5498ff9c50ffffffa5ff8754ffb4ff41ffaeffc5ff4cffffff474ca8ffff4dffb5ffc5ffa59cff80ffffffff9bffb2b4ff54aeffa5ff43ff5bff4eff51ff3bffffffffa047b2ff43ff5b8dff9fff9c50ff60ff90ff989aff5cff4289a3ffff87ffbbff83ff46ffaaff42ff8aff33ff53ffd0ff36ff13ffafff59ffff9cffa1ffff, 0xff419affb6ffb4ff1e57ff96ffa5d75f8dffffffffff54ff69c0b5a9ff4fffbaff27ff4dff52ffa8ffcaffb8ffffffffffb55149b2ff5792ff30ff4affb0ffb4ffa2ffbbffa5ffffffffffceffbc9bffa1ffa4ccb28dffffffa4bb98ffffffff5aa447ffcdffc0ffc9ff57ff51ffffff9affbca4b5ff3eff41ffafff1cffc1ffff4fff47ff52ffc9ff50ff57ffb5ff1fffafff516dffffffa496ffb6ffceffaeffffff51a7ffbcff5affaeffc0ffa4ffb3ffc9ff9affb1ffd9ff11ff27ff699bffa2a9ffffffb3ff92bbff468dffffffff5a9bff9850a594ffadffffb2ffffffffffff4243ff499cff9fffaa54ff5fb2ffffffff544946ff5cff51ff694fff8d, 0x92a5ffffff5bff5a94ff33ffffffffff66a7a0ff5a49ff6dff43ff4cff51ff54ffffff46ffa0ffad54ff60ff3eff21ff2dff3aff30ffa2ffcdffffff54a051ff2eff5dff5aff38ff3cff4c92ffffffffffa4a7a09480ff4541ffffff96ffa15dff92ff52ff4cff80ffffffa7ff5aa030ff33ff66ffffff60a749ffc137ffffffffff924d49ff31ff6dbfffb1ffc5ffb2ffa8ffadffb0ff96ffff96b3ffffffb39480ffc1ffb6ffb8a547ffffffffff46ffa1ae37ff4cffff3545ff32ff2dff1affb6ff3c57ffffffff4cb2665aff5cffffb1a5ffff5c42ff51ff30ff90ffffffbcffa1a0ffb2a4ffabff96ffffff46ffa0ff38ffa6ffafff82ffc5ffc7ffbcff, 0xff96ffffff42bc5dffb3ff11ffffffff945042ff5dff96ffa0ff305b37ffffffff54a096ffbcffffa0a4ff4dffb5ffc5ffbb2fa7ffffffff49ffd7a0ff66ff9b2cff5cff42ff82ffb4ffa4ffffff46ffa0ffa4ff9bffb4ffb2a1ffc5ff82ff24ff34ff90ff4eff31ffb3ff5aff4cffffffff5aff9235755bff68ffffff4cffa4ff66ff5aa0ffc4ffb2ff46493affff4c4dff96ffff4954ffbcffffffffb437bbffffff9b50ff5aff4cff5bffff9b54ff32ff4effa8ff52ffa7ff96ff66a0ffc580ffffff42b2ffa0ffffff2ca0ff9254ffffffff9e6650ff35ff9243ffffffff95ffa7503746ffffff2cff92ff5affa7ff80ff46bc49ff4eff454157ffffff96, 0x4fff95ffff95d0ffd9ffc2ff6da4ffd7ffb3ffffffff75ff51a9ffb5aaffb3ff9857ffad9bffffff54ab9fffa890ff5082ffffffffffaeffb450ca95ffa1ffb6ffa6ffa0ffa7ffd2ff96ff9cffafffb1ffc7ffb9ff9fffa280ff47ffffffffffb0ffa449ff5da0ff22ff34ffb6ff969bffa2ff45ffff9b80ff11ff94ff41ff5bffffffffffffa1a054ff4e5dff80ff5cff4643ff41ff42ffc4ffffffa19ac5ffff92a2ffff4275ffffff92b25b2fffb3ffff54ff4dff49ffffff4154ff4affc2ff46ff66ff5dff4dffffb2aeffffb490ffc53effb8ff60ff9effa4ffffffff44ff41ff5ba04968ffb3ff30ffff42ffb2ff60ff5affffff94bcffa0ff60a4ffd7, 0xffff549bff5affc727ffffffffffc9d4ff9bb7ffbfff5faaa4ffb1ffb9ff3effff5796ffffa49fffa8ffabffffffff3aff1ecaffb9ffc74aff5affafff92ffffffffffffffffdf4fb04aff66aeff54ffb3ff9e50ffa1caffd2ff3eff5fff92ffffffffff5a4157ffbf50ffa1abff3095ffa2ff9f94ffb2ffffffffffacffbcccb2aeff32ffa0ff9affffffff5754ffb0ffa441ff69ffbbff9fff37ffa7ff5fff9bff52ff4cffa5ffa0ffffff52ff5c49ff4cffceff54ff42ffa03e95ffffffffa4ffa0ff41ffb5aaffb3ff45ff98ff3e4eff5fffffff574aff98ff3eff5f3aff2cffffffff844eff5cb7ffaeff54c6ffff4fff5fffffffff434e75ff4dff5dff, 0xadffffffb1af3bffffffaeff4fff9cb1ffa1ff385083ff60ff41ff96ffffffff3ea1ff505affb2ffaeffaaffa4ffffffa44e82ff4cff4aff9affa2ffffff3eaa92ffff5280ffa6ffa5ffb3ff9895ffffff505bff54ff92ff33ff25ff5affff5a3fff51ff3bffffffff52ff9bff4c49ff32ff98ff5054ff8affa2ff3bff96ff3780ff45ffffffffffa7a4ff4347ffafff384eff46ff41ff44ff5affffffff5a41a7ff47ff4650ff8aff92ff2fff52ffffffffa4b1af3b5dffffffffb250ff96ffbbff5affa4a7ff2fffb5ff9bff37ff30ffaeff33ff25ffa2ff1fff35ffe0ff3bffc1ff9895ffffffff4aaeff6680ff2cff54ff47ff96ff92ff90578da06dffff, 0x9affff4060ff83ff8affa2ff3aff37ff5a22ffffffffffff9ea75b5aff4550ffff5a57ff22ff25ff2fffffa447ff8334b2ffffffafa1ff41ff9aff9eff3bff43ffffff54ff51ff92ff45ff9eff47a7ffa1a4ff38ff90ffd7ffffffcdff41a7ff43ff2dff1fff4aff3fff45ff5affafabffffffff54ff9eb3ffa1ff43ff90ffa4ffceff37ff38a7ffb5963d8d94ffffff4f92ff3effa9ffadff5dff98ffffffffff51a157ff534fff2cffadff98ffa2ff5d8affffffff57ffadabff51ffc7ffa99880ff50ffffffff465490ffffffff944aff53ff47ff4fff29ffbbff35ff1bffc7ffa4ffffff9f9480ff4654ff2dff37ffb2ffffff94ff4d345aff3849ffb3ff, 0xffffffffff92afabff4a4fff80ff87ffd9ffa2ffa4ffa6ff22ffffff39ff9c50ff42ff66ff5aff87b2ff60ffffafa9ffffa4b3ff4d9fff3bffcdffffffff49ff38ff424f5aff3aff52ff92ff1eff4aff60ffaf9bb1ff8affffff9cb2ff4fff4dffff5a90ff30ff9affa2ff8aff2fff60ffa4ffa9a183ffffffffffffa5b149ff5b50ff4aff2fffc1ff90ff22ff3aff575aff3effff5096ff42ffceff43ffc0ff27ff44ff60ff47ff8affffff87ff5d50ff95a2ff80ffffffffffa6ff433eff51ff4142ffa2ff38ffffffff3750ff3e80c7ff13ff66ff60a7ff3bffffa12fff35ffff5aff4557ffffffffffffffa11e43ff3f3eff415442ff3bffff4357ff2dff, 0xa9ff43ffb1ff4f50ff60ffffff52ff4affa284ff5aff4957ffff5aa4ff3095ffffffffff60bca5ff47b2ffa4ff57ff3dffffa795ff40ff3b92ffffffff4da55aff45ff92ffa7ffc1ff57ff3dff959887ffffffffffff5357ab8aa190ffffffffffffc01e54ff52b242ff49ffffffff5049ff57ff3bff2fff3dff4db5ffff49ff4dbfff5dff985affffff543eff50ff40ffb9ffa5ffbfff13ff60ff5aff98a7ff19ffffffffffa8c33eb2ff5792ffffff4f57ff39ff43ff51ff92ff4dffffff4d5aa1ffafffff2d9cffffa15dffa5ff54ff988affffffff574fff4d5aff54909bffffffffae9a50ffb2ffa2ff9fffc7ff5bffa4ff9bff90ffffffff50ff5137a4, 0xff4fffffb2ff4fa587ff9effffffff82acb1ffa5ffa8ff98ffaf9bffffff9cb29fffadffffffff9e4fffb24983ffa192ffff54ffa9ffa7ffdaff4596ffffffff54ff5aff57ff8a4fffadff60ff5d9bff41ff9690ffff54ffabffffffffbfa8ffa2b5ff92ff47ff41ffabffaeb2ff4aff83ff44ffa5ff90ff98ffffffffb45a95ffa1ffbcff92ffff9ea8ff83ff4cff98ff90bb8d9affffffb5abffa9ffb2ffa7ffa2ffffffffbf529cffb3beff54ffffff5aff53ab8affffff5a509fffa6ff98ffa4ff92ffa5ffffffff4350ff40ff3da7ffffffa74a49ff3bffc7ff96ffe0ffceff30ffa4ff37ff57ffffffffffff4f80ae3e54ff5affffffffff40a738b2ff, 0xff3e54ff4c9592ffffffffff494c95a4ffb4ff35ff30ff8affa8ff5dffafff3effff54ffaf92ff45ff478dffffffff3e954effffffffad4e9bacffdfff35ff47ff41ffff54a9ffcdff1eff2bff38ff34ff84ff45ff92ff8d90ffff54ff4cff57ff37ff60ffffff4cff54ffb4aeb2ff22ffd5ffffa85aff30ff4eff2affffffa2ffb4ffb7ffa9b5ff2bff4fffb2a4ff98ffffffffaea14cff4dff45ff53ff47ffffffffffff809bcf49a1ffa9ffa5ff95ffffff3e54ff38ff60aeff24b2ff98ffffffffff9b98ff3e4f5affb5ffb3ff3fff41ff3bff9fffffa1ff54acff28ff5bff60ff47ff9cabff5d8affffffaaffa7ff3eff47ffafff98ffacffbcff3bff9c, 0xff36ffffa9bcffbaff2bff83ff9fffc7ff4effffa78dffb9ffabffffff5da9ff9fff4cffbcff54ff9aff52ff41ff439850ffffffff9a47ff43ff41ff505dffa5ffffffffa54fbab5ffa6ffa8ff35ff37ffacff9cffffa59fffb2ff92ff98ff5296a0ff42895bffffffa99bffffffff4e54a4ff49ff4fffb3ffff50ffa44cffb1ff9fffa5ffa2ff1eff2cff33ff3dff22ff37ffa6ff41ffffffff4ea4ffa250ff435dff52ff30ffffffffff3b4cff549c538aff5bff9eff3eff9895ff4dff47ffa8ff45ffacff83ffffffffffff499fb2ff308754ff5dffabff53ff3bff57ffffffff989cffaaff4f53ffffff49b2ffacff3eff9854ff38ff9eff579bffffff41, 0xa7ff95ff98ffacffb7ffd7ff33ff39ff4fff83ff9cff96ffff4fb5ffaaff9f9affffff415dff42ff30ff3eff4cff23ff35ff25ff39ff1fff3fffffffb1ff9eff4a68ffb3ff3effb2ffa7ff92a5ffb9ffff9a8dff57ffffff9e3db5ff2dff90ff9fff95828fffffffffff9cb3a54fffa7ff8fffff95ff5dffff96ffc7a5ff2fff51ff60ffb5ff75ffb4ff8fa9ffe1ff8dff9fffffa5ffa7ff37ff2bff47ff31ffc7ffff9549ff2fff17ff32ffc1ffa6ff9fff4dff22ffcfff54ffacffaaff90ff92ff8dffa9bbff98ffff9fffabff92ffa5ffffff4ea5ff23ffaaff5498ffff90a7ff60ff4aff9aff8dff95ffff98ff9541ff27ffffffaaa7ff9affdaff4fffb3, 0x2fffa0ff50ffff52ffa0ff50ff9effa6ff41ffcdff68ff4dff54ffff5027ff22ff44ff26a7ffc1ff82ffffff3dabff92ff9e475dffffffff3a57ffafaeffa4ffa6ff4aff52ffb2ff83ffbcff44ffffffae57ffffffb99effbcff98ffb3ff34ffb5ffa4ffa0a7ff27ff59ff3dff41ffffff3d52ff50ff59ff5affb1ffc2af94ffcd80ffffffffb3ff34ffa0bb37ffffff50ffa594ffffff50b2a0ffadff30ff90ffc5ff98ffb5a7ff25ffd3ffa4ff41958dffffff9e5dff4fff83ffff52a2ff57ff2bffe1ff39ffabffd7ffc1ff2dff69ff42ffa4ffbeff60ff92ff9fff9cffffffa9b495ff98ffa5ffffffff3e50ff525dff958dffffffb2b1ffa9ffa2ff4cff, 0xffb5ffffffffffffb54350ff4484ff8ad757ffebffffa069ffffff9e904fff40ff98ffbfffffb2a5ff9fffa494ffffffffffff693fa75094ff54ff4cff9cff35ffb3ffffffff82c150ff35ff4957ff5dffffff57ffb2ffadffab34ff4fb5ffffb498ffa8ff59ffff4f92ffb1ffaaff3dffa0ffa4ff969affff4ea6ff41ffffff57ffa7ffb4ff94ffc3ffffffae94a5ff5cffc4ff22ff9eff2fff42ff4f8affff57a0ff4effadff98ffaaffa4ffffffaaffa4a090ffa6ff96a9ffffffffffff3fff4775b9ff8a4994ffadffa5ff42ffa4ffffa5ffb592ffffaaffb5ffa490ff51ffff924dffc583ffffffff54ffa4a0ff82a7ffff98abffff4a3dff35ffffff9a, 0x4cffae8aff9c95ffb1ffb9ffa4ffff3dff45ffffffff549a5dffbdff40ff42ff49ffcaffff455cff38ffff9557ff4aff69688fff52ffffff95ff9eff5dff478fffa2ff45ff57ff38ffaeff9cffb0ff51ff9f84ff75ffffff849fff9bff95ffa6ff9cff3affa4ffa89082ffffffffff8ab5949bff9fffb9ffff57ff7590ffa2ff98ffff905dffbbff45ff69ff5fffffffa49095ff41ffb7ff47ffa5ff96ffffffff455d50ff41ff83ff5fff49ffffffffff2549a529ff4aff3447ffff9b51ff4c89a04fa9ff4dffadff8dffffffff5c929cffa5ff9fff9effb4ffa4ff59ff3dff84ff49ffffff54ffb5ff44ffa4ff5990ff3eff50a0ff98ff96ff80ffffffb2db, 0x4cff90ffffff4c9bff87ff51ff52ff25ff54ffd5ffb1ffbbffb7ff9effbcffaaffc7ffbdff75ffafff9857aeffffff49ff509bff4affffff429bff95ff5087ff47ffff9b83ff9cff14ff21ffffffffff57b3ff5087ffa595ff8345ff9effa1ffffffff41455c90ff96ff8fffffffffa44aff9b87ff95ff90ff41ff83ff8fff25ff3fffffffffff4aa4ff8f3dffa5ff9587ff90b1ff96ffffffff8a3f9bff41ff45ff8fff42ffa4ff9effa1ff19ffafff21ff96ff9857ffff95755affffffff3f3d54ff5aff66ff47ff50ff41ffa2ffff8745ffffff9cff9bff5157ff5a95ffffff9bff8faf5dffffa175ff698494ffffffff5d509aff57ffffffff495cff54ff, 0xff5496ff505dff75ffa5ffff8740ffb2ffffffff549687ff9bffa5ffabacff80ffffffffff3c5195ff50ff9687ffafff9fffa5ff83ff909cff69ffffff958aff83ff9fffb1ffffff8ab0ff80ffaaff54ff98ff3fccff9effb2ffceffffff98ff96ff49ff57caff3cff80ac5affa4ffffffffa4ffac2fb7ffc7ff4aff57ff9cffa2ffbbffb0ff50ffffffb08a83ffff57b3ff9fff89ffffffffb39557ff54ff4551ffffffff3d5a40ff5d9bff90ffffffa45a5fff75ffff8a69ffffaca5ffffffff384550ff54ff5fff574cb5ffffff4557ff8fffaaffa8ff4aff52ff4cff98ff80ff75ffa5ffb2ffa4bcffffffff5189b2ff8aff44ffacffffacabffaaff98ff, 0xb09cffffffffa72bff5c8fff38ffd3ff90ff4effbaffc7ff43ff47ff5fff57ff8341ffffffb584ff9fffa2ffffff4557ff549affc6ff51ffb0ff9cffff84ffa4ffcaffffffffff4e8457aaff50b0ffff513b95ff478782ffffffffaeffacb9ffc090ff98ffff9ba4ffafff3dffffffff8a9bff8954ffb5ffa5ffb0ff4eff51ff5fff52ff57ff4cff45ff84ffa19cffa8ff96ffffffffffa689ab98ffffffa554ff9c96ff3effff5484ff59ff3dffa1ffffac83ffb1ff4affffff9fca94ffa2ffaaffa480ffff96ff47ff5f41ffffffff575aff82ffa4ffaaffbe90ffffa7ff9689ffa2ffa5ff4cff9895a0ffffffff548a95ff8fff90ff98ff89ff51ff96ffff, 0x57ffa7ffc9ffff3d9bffb9ffbbff9fbdff47ffffff439ba5ffffff54ffa58f41ff90ff59ff75ffffffffffff3d529b84ff8a75ff87ffa59cffa1ffffff52ff50b2ffabff54ff41ff90ff84ff5aff57ffffa5ffa7ff8459ff9effa4ffffffff8443ffd3878fffff5fffa7ff90ff8fa195ffff5f98ffffffa7ffaf9bffffffffff9b3d5aff50bcff51ff25ff5fff47ffa5ff45ff43ff52ffceff3e87ffffffff54b5bcff38ff42ff51ff47ffceffa1ff4583ff988094ffffffff3c3d59ff51ff5fffffffa490ffa2ff9eff9aff8aff98ffffff3effab98ff84ff57caffffffb2ffab5cb095ff47ffff6883ffffff5fffa7ff2bff5795ff83ffaeffbcff98ff84ff, 0x9fffffffff5aa745ff57ff9bff3dffa5ffffff5752ff4eff60ffa8ffd3ffbbff54ff50ff5affff45ffa6ffa7a495ff9fffffff9ca7ff5aff549687ffffffffa8ffbc804cffacff51ffb4ff9cff54ff4183ffffff54ff87b2ff45ffa5ff41ff9cff5fff51ffffffb5d3ff51ff5f95ff44ff2affffffd5ff5195ff75ff45ffa596ff60ff9889ffffffff83aaffb13dff45ffffffffffffc754b5ffa73dff4587a4ffafffdaffa8ff98ffffffaaffb15a41ff3fffa2ffabff68ffc5ffffffffff8aa887b5ffa7ff2bffb2ffcdffaaff68958fffffff57ff89aaff4190ffffff84ff8f43ff3dffc7ffffb445ffc6ffa8ffc3ffa2ff9fffa7ffff3dbbffffffa4b1ff, 0x75ffffff525dffb1ff54ffbdff57ffff5a75ff96ffa2ff44ff45ff69ff41ff988fff5f9affffffffffffff5f9ebd543dff68ff2aff46ff38ff4aff50ff5cffffff5cff9eff49ffac68ff92a5ffc6ff2fff528fff53ffbbffaeff9cffffa59fffb3ffff988affb0ff37ffcfff51ff57ffb9ff7582ffffffffacff9ca1ff948aff3dffa4ff92ff51a0ffffffffffff5a578aff92ff9cc0ff9635ff8fffa4ffc2ffbaff46ffa2ff9fffaaff83ffffff8f94ff92ff3effcdffff8f9affb9ff50ff57ff9fb1ff5cff98ffffffa494ffffffff689a8fff94b1ffc7ffb3ff965d9bffffffff9cffb4ff5fff9b57ffb295ff27ff5affd3ff3bffb5ff50ff3fff47ffacff, 0xffffffb1ff759fffa4ffffffb1a587ff5fffbfff5dff43ff96ff57ffffffffffff3d405ab1ff57a48fffffffffffffff4454c0b596ff92ff57ff21ffddff3cff4aff50ff4cffff8a45ff5aff98a1ffffff9850ffa4a5ffffffaba5ff94ff9283ffbfff]
private lemma ok0 : checkCert 0x48034008000000000000000000000000 0x20800000b40c8000000000000000000000000000 10083 9 code0 = true := by
  decide +kernel

private def code1 : List ℕ := [0x4ca0ff96ff2cffffff979d80ffa6c3ffffffffabb450ff49ff5aff4affaaffffffff3934ff4a56ff50ff4cff809dffffffff3f508da0ff96ffa6ff5cd7ff5d2dffffffffffc0b4b3a3ffa0ff50ff2dffb1ff92ffabff42ff49ffffffff50ff9897ffb0b4ffaaff2effff50ffaa9dffd78aff39ffff8aff9780ffffff50a3ffa0ffd7ffb3ff8aff9dffff3cffa4ffa090ffb2ffff9792ffa6ffaa82ffffffffff50b793ff909d8441ffffff4a9effa9ff49ff41ffadff1aff9dff5cff4cffffff90bfff9eff5cff4182ff2cff96ffffffff43bfa3ffa2ffa8ffffffffaa9cc6ff44a9ff9d84ffffffa3ff9ed2ff43ffa6ff2c80ffffffffa890a35affa0919557, 0x51ffffff44505dffff9cff84ff44ff50ff5dff93ffadffffffff9eff90359dffb2ff43ff84ff93ffa0ff92ffa3ffffff43845dffff4251ffadffc7b7ffffffff97508aff4aff846affff4496ff2cffffffb18affa080ffa6c3ffffffffff429d90ff4335ff31ff32ff44ff39ffffffff8f9a4a8dffbdffb2ff23ffa3ff96ff2cffa0ff56ff4cffff8a80ff50ffffff4a9084cd37ff17ffffffff4cb7ff9d97ffc7ffbfffffff4cff49ff9dff3c26ff80ff51ff2cff32ffbdff93ffa0ffff9dffa04aff2effa6ffaaffffff3c4aff845abbff96ffa9ffffffffff4c2650ffaa8aadffff49ff56ff4affaaff5aff51ffffff4a9d84ffffff4c9850ffb0ff93ffff, 0xcffb3ff9eff99ff84ffa6ffffff97ff8a9890ffc5ffffffffff8aff9e4a3cff44ffaaffa9ff4cff39ffa635ff42ff25ffe4ff498f9dffabffff8aff92ff35ff37ff11ffa0ff24ff27ffd7ffb3ffb5ff44ff844dffffffffff398f5042ff3aff58ff845dff96ff804fffffffb149ff51ff58ffc9ff99ffc7ffa6ffa0ff31ff5dff2cff98ffb3ff50ffffffff3c4affa09eff1aff34ff96ff84ffa3ff44ff42ff5cffff4affa2ffa8ffaaffa6ff96ff80ffffa884ffb0ffa0ff92ffa39dffffff8fff90ff6aff9c4aff4cff43ff5031ffffff4fff9dff82ff8450ff92ffc7ffa0ff90ffa6ff8dff5cffff80ff43ffa64c39ffffffffff3c9d354aff2cff50ff43, 0xffbcff1aff5cffff9e56ff99ffbfffa8ffb235ff26ff19ffffffff568d47ff44ff3affadff25ff3739ffffffadff34ff3a91ff445dffffff9156ff44ffa4ff994d27b3ffffffffb2ff91ffa81c9cff3aff26ffff5056ffcaffc5ffb6ffffffff994b90b5ffb8ff42ffb1ffc7ff8fffff9cffa0ff8f9dffffffff989dff919cffb4ffaeff4bffb0ff93ffffffff989dff97aaff9cff9eff91ffb041ffcaffffffffff4254ff344150ffffa844ff6aff3a5d8aff96ffffffffff568f9dff5d1cffb6ffab84a9ffffffffff4a994bff56ff3990ff92ffb1ffc3ff37ffffffffaa8f978aff51ffd7ffafff5cff05ff84ffffffffa9ff988a97ff17ff9aff2cff50ff, 0xff2eff5affbfffb1ff17ff5cff56ff4affffffff9e90ff8aff839dffffffff4b5aff56ff54ff51ff449dffc18dffff9858ffffff8aff509eff93ffa0ff83ff44ff8091ff4a41ffffff419a3fffffff93a6ff39ff5cff98ff99ffa3ff9cff8fffff9c90ff96ff26ff84ffffffffff9d37354ab5ffffff9941adff3fff50ffffff5458ff3aff9effffffffffff3a47b49d9effa2ffa3ffa6ff9680ff8fff98ff3f8dffffff41ff8aff9c91ff84ff8d4dffffffff34ff549e36ffff8a42ff25ffbfff12ffa8ffb2ffb5ff9aff3aff22ff14ff1cff32ff2cffacff9cff84ff80ff8f5d31ffffffffff3a47808dffffffffffa69d4aff42ff5a80ffff903affff8d25, 0xff39ff84ff435d31c7ff51ffffffaa9dff4dff98ff9effa0ffadff8dffffffff939d1cffa0ffffffa08dffaeff58ff4da3ff4241ffffffff9d919affa2ff9effa0ff4dff96ffffff5441ff3cff3aff428d80ff43ffffffff9e9150ff4bff43ff8f5dffffffffffff4a3c2d939dff4dff96ffff54ff4aff44ffa0ff37ff428dffff44ff4bff47ff49ff4a3aff5cff90ffffffff8292b2ff49ff8d56ff43ffff43ff445d27ff51ffffffffffa0ff3450ff2cff54ff35ffcbff5641ff2bff2fff44ff808dffffffaad784ffb2ff43ffff8dff93ff9dff92ff56ffb2ff5cff51ff3683ffff448f1dbdffffff5d39ff4dff50ff4cff51ff9cffff99ff9d25ff1aff26, 0xffa7ff4dffb4ffb9ffaaff84ffff479dffb280ffffff58ff54a3ff9dff42ff1aff32ff8fff435dffffffffff4a9d80ff3a8dff39ff2cff54ffabffafff92ff5affbfff5cff98ff56ffb2ffc3ffffff47ff448aff4dff92ff8d97ff84ffff80ff39ff3a99ffffff479d93ffffffff4d97ff9dff8a3affb0ff50ff93ffc2ff1dff5cff3fff49ff54ffcaff96ffffff994dff8dff49ffffffffffffa7a09e54ff3cff2cff93ffadff3aff5cff92ffa4ff978dffff8d4dff42ff9841ffb2ffbfff43a3ffffffffffffaa4793e1ffd5ff41ff96ff999dffffffff4aff42ff3a9dffa3ff97478dffacff43ff26ffbfff84ffb5ff4d80ffffffff93ff9e8dff4250ff54, 0xff9aff27ffff9affa0ff47ffa2ff36a4ff18ff1cffffffff9d8a4154ffffa442ff51ffff422c8dffff41ffa4ff37ff2aff4fff3effe0ff27ff14ff53ff4bff47ff51ff4dff2c82ffffff8fff42ffb2ff82ff969d84ffff849117ffffffffffb43d8fff91ff2bffbfffa7ff47ff41ff2784ffffff8f4bff41ff47ff9cff4dff42ff82ff91ff1c8aff792d505dffff9dffffff93ffadff58ff5c2dffffff97ff999e4dff54ff2cffb4ff35ffff4da3ff3fffc9ffffff9ebcff9dffa48dff4341ff4cff1affbfff8fffb5ffffff909dff8aff9cffd2ffffffff3c4a90b5ffff9cadff58ff83ff8d3affffffffa3a4ffad93ff9eff43ffbeff9affb5ffbfff99ff2c, 0x3437ff47ff27ff89ff8fff84ffff8244ff9cff4fffff44ff54ff84ff9cffa942ffffff44ff36ffa0ff41ffb2ff39ff47ffa9ffc2b4ff42ff9dffff95ff98ff8fff9a54ffffffa942ff9eff3a9cffffffff9ea48fff97ffa0ff98ff9d82ff58ff51ff79ffa3ff4dffffffffa4a0ff9aff9d37ff97ff8fffff9e47ff82ffbcffb9ffafff42ff518dffffffff549aff95ff9ca7ffffaf4fffff9a8fff5189ffffffffffb5a48fff3affa89dffa2ff42ffc3ff9cffceffa7ff27ff89ffa384b1ff2eff96ff3effffffff4bff978f98ffb0ff4fff27ff12ff9dffb2ff47ffffffff519897ff8fffff3647ff2754ffa8ffffffa9ff9597ff8f9cff4dffffffff95a0be, 0x4fff79ffff331fff89ffadff47ff394244ffa2ffffffff9d92ff9effa484ffffffff9147ff97278dffb2ffff9dff4d89ffffffffff279dffa4ff97344d26ffacff9cff82ffffffff8491bdffa9ff802dffffffff9dffa934ff47ff82ff2d4bff54ff408fffffffaf91ff89ffa942ffffb2ffa7ff97ff989556ffffffff98ff433eff4451ff4fff4dffffff9a448dff79ffa3ffb8ff97ffa2ff56ff92ffffffffffff9a4b96afffa7ffffffff4bff419d988dffb1ffbfffa2ff97ff93ff47ffffffa28d80ff95b4ff92ffffff8d475434ffbcffaaff2dff82ffffffffff36344bff54ffacffa944ffff3d56ff2eff5aff30ff91ff18ffff4f47ff2d8f58ffffff, 0xb2ffbcff79ff2affffff424da4ffaeff92ff95ff28ff14ff1cff47ff53ff80ff51ff2cffffff4bff42ff4fff2989acff91ffffff42ff4b8fff34ff96ff26ff2dff25ff80ff9eff92ff41ff93ff95ffff4753ffffff2d3eff4251ff4dffffff9d4d91ffbc84ffff42ffffff433effffffffffffff90a6ff979d2f4195ff11ff25ffb9ff4342ffff421fff29ffff9753ffcdff0951ff39ff32ffb3ff27ffffff278aff84ff92ff8dff4247ffff8a8fff31ffffffff8a92ff8f42ff3dff9cff9affa3ff39ff96ffa4ff9eff80ff84ff90ff89ff1eff35ff954f54ffff8fff4fff3eff8aff53ff47ff3dff41ffffffffff41909597ff8fffafffffff8aff9297ff8f, 0xff3fffff82ff3eff98ff8affff8aff909fff40ffcdffffff36ff1d3eff2b3fffb1ffff4aff3e4fff39ff54ff79ff8995ffff92ff4f83ffffffffa395ff79ff33ffafff4ba7ff3f8d49ffffffff9a89ff42ff9d9cff4cffafff1cff49ff40ff1aff5aff44ff96ffffff3d3784ff59ffffffff54a7a0ff978dff82ffffffffff4c97ff9cb2ff82ff8dff44ff54ff9695ffa3ff4bff98ffa4ffb9ff9fffffffff37953fff9f89ff8433ffffff9dff95ff2e8aff8dffff2b3fff39ff4dffbdff84ffffffff4cff8d97b1ff433741ffffff4dffb1a0ff8dff95ff59ff43ff2dff58795051ffffffffff8fffa6ff903e9dff96ff9e4bffffffffff4f9d89ff973e4dff, 0xffffffff41ff3e5cff4aff3ca7ff80ff79ff4cffffffa2ff9dff90ff98ffa4ff96a7ff80ff8dff93ffffa779ff892fffffffffb282a7ff69ff8aff8dffb3ff3d3fffffffaaff9098ffa8ffb2ffffb2a4ff40ff5affc8ffcaffa6ff9cff80ff8d9795ffffff9380ff53ff8aff25ff69ff95ffffffa68037ff4dff99ff54ffafffb1ffffffaa9dff92ff90ff8aff9597ffffff9dffa46982ffffff9dff9589799fffffffff263995ff3dff25ffa2ff79ff80ff3fff37ffff3fff8aff2fff3dff97ff903effffffffffff901e3d2fff3eff89ff3f2cff4c44ff2affff3e4aff404f42ffffffffffa7902fff9f3effbcff5cff8affb2ff92ffb1ff9aff43ffb8ff4a, 0x8affffff4aff42ff49899c909d4bffffffffa09541ffffffaaff4cff41ffa9ff21ffc8ff2f8affffaa93ff99ffa0ffb9ff58ff92ffc597ff1fffb0ff4bffff4cff98ffaa37ff39ff4dffffffff954cff843eff5cff9cff98ffff924bffacffa4ffa6ffb2ff99ff53ff58ff90ff4d9fff79ff8dffffff432affb9ff98ff92ffff43ff44ff3e54ff80ff1affffffffff54a63eff2241ff4d5aff5cffffffffffa3a74195ff1d8dff53ff59ffffffa6ff415484ff40ff97ffffff8d80ff95ffa0ff9aff79ff36ffacffa4ff9cff5c2d96ffffffffff9daf8aff90ff9697ffb9ff69ff40ff43ff44ff1fff79ffff443fffb5ff4bff84ffa3ffff79bdff53ff92ff82, 0xffffffff9e2747ff93ffaaff9aff99ffacff96ff84ff9f80ffffff2747ff8f79ffffff58ff1c34412dc7ff9cff89ffffff5a98ff9fff99ff34ffa5ffa0ff9aff4aff9eff1dff4dffa7ffffffffa44aff54ff5a34ff4cff5cff96ff42ff82ff89ff49ffff5498ff13ff1d8dffadffaaffffffa0ff849eff9f93ffffffff3d42b3ffff3eff4aff1fff24ffa2ff44ff424fff93ff82ff2dff79ff8d8fa6ffffffff84ff49343affc2ffbeff82ffa8ff58ff42ffffffffbb9fff49ff58ff4fff5c89ff92ffb7ffadff6aff47ff93ffffb49eff69a3ffa0ffffff34ffb39eff98ff9aff29ff3eff44ff42ff5cff92ffacffffa4ffa6ff4f8fffadff99ff93ffa979ff, 0xff43ff98ffffff4fffb5c5ffbbff3dffa7ff43ff1dff2dffffff39ff58598dffa68f82ffffffb09fffaaffb6ffd7ffa0ff3dff96ff31ff8affffff8a9f80ff4dffc3ff79ff8dff41ffffffff5c421dff56ff3eff96ff41ff47ff27ff29ffffff1d4117ff34ffffff8fff8a4fff3eff3aff07ffa2ffb7ff96ff80ff8dffff2137ff6aff39ffff4a47ff27ffffffaa92ff98ff96ff8aff8d42ffffffffff6a3aff3eaaff568fffff54ff348dff40ffc2ffb0ff41ff47ff96503dffffffff4227ff37ffff2750ffa5ff4aff39ff13ff41ff6affa08d4dff49ffffff3eff4a8fff93ffffff9eff5c92ff9fffb0ff4dff1dff96ffffffff5c58278dff9356ffa0ff8a, 0x4dff58ff1fffc1ffad89ffffffffffffff31a34d34c7ffb347ffffff31b38fff3aff39ffd1ff50ff37ff3fff59ff9a8d79ffffff8d80ff4fffa3ff33ffb2ff92ffaaffbbff98ffffffffffffff4d9a47ffa79ea3ff598dffff93ff9c8aff4fffffffff9a3f34ff44ff36ff39ff43ffb2ff4dff8aff3aff3dff9f8950ffacffffffff47ff9eff8054ff44ff508dffffffff9eff8035ff3dffa7ff9f54ff44ff5089ffa8ff6affacff9c96ffffffff98a6ff9089ff43ff3dffa7ff2dffffffffff3e90a3a7ff89ff398dffaa49a0ff84ffffffffffffff5cb2aa9992ff4fff4c42ffffffafa38dffb3ff9eff59ff3eff47ff58ff4affa2ff84ff8affffffa38d50, 0xffffffff4269ff90ff95a4ff96ffc6ffaba9ffa3ff27ffffffb154ffa5ffa3ff95ffaa9effffa5b4ff80ffffff50ffaf41ffff5347ff92ff6aff8fff9fffa693ffffffa9ff9596ffa8ffa6ff83ff89ffafff8fffff4d92ff5091ff3f845affffffffa6ff9fffb434ffa7ff9c96ffff49a4ff4aff9eff4dffffa750ff47ffbcffc7ff93ffffa52dff1fffffffff4989ffa7ff80b2ff938aff59ffff4d90ff98ffffa4ff49ff8affa9ffffffacffa7ff9cff99ff3489ffffaca9ff92ff2aff473dff59ffa2ff93ff1fff2d8fffffff89ff9ea3ff96ff8fff98ffa48dffffffa3ffa9ffffff42ffa696ffb9ffb5ffc3ff4aff3aff31ff92ffb3ff50ff43a5ffff27, 0xff8a3fff1fff1641ffffffa0afff413dff24ffffffa5ff418aff8d1734ffffff9aff3dff41344aff2effff4142ffffffffffb4959a8aff8dff8fff973eff47ff965054ffffffffa0aa93ffffffa54f92ffaeff9fff47ffa6ffbcffa3ffffff41ff3034ff42ff3a90ffffffffa0aa9324ffa8ffffffffa050ff4a37ff3fffffa047ff99ff42ff96ffafff92ffc5ff98ff8fff97ffff97ffa7ff98ff8f95ff568dffffff47ff548dff4280a4ffffffffff90ff98ff3cff91aeff9aff9fffb2ff96ff9d49ffffff56498fffb3ffc9ffffffffff3f413e4f54ffffa9ff92ff90ff99ff9842ffadffffa5ffadff424dff9389acffffffffff9f2daaff4792ffa6ff90, 0xb1ffbc89ffffffffff41a99dff9f42ff358aff1fffffff8aa9ff4283ffff9d8fffffffffa69d2fff3fff97ff32ffccff9fff8f4aff23ffffff9dff90ff98ff8fff8dff92ff28ffa6ff9642ff3eff16ff1cff58ff9aff9effabffa0ff29ff3d47ffffffff9a8aff91ff8fa5ff8dff42ffffffffff3f41a089ffffa083ffb5ff79ff8dff8fff47b1ff96ffffffa341ffa7ff8dff3fff9fff91ff47ff8affffff3fffa74195ffbfffc0ffb5ffff91aaffff8d83ff8f90ffffffffff953fff8d98ff35ff83ff9041ff4affaaff91ff8fffffff304147ff9fffaeffffff982642a649ffffffffff793c49ff95ff23ff21ff29ff53ff33ffffffffff9a9eff2689ff83, 0xaa4fff4197ffb28affff35ff53ffffa0ff53ff95ff9dff9741ff58ffa3ffffffff9e9d414aff6aff12ff9fff8f93ffffff959eff9affffffff973fa5ff4dff498dffbfff2bffff41ff4a93ff2fffffff498dff93ff4a90ff17ffffff4979ff3a8fffff494fff53ff47ffb2ffaaffffff93ff8fff90ff8d9a83ffffffffff3eff909dff9e37ffa5ff3dff49ff314fff33ff20ffa7ff2dffadff93ffff4a95ff8dffabff4dffc5ff41ffff3aff22ffb1c6ffb08affffffffffff37b7ffa7ff978a2d9d80ffffffff9593ff4d8dff89ff90963cb4ff92ffffffff3cff2134ffffffffa63ea0ff80ff98ff90ff9a3fff12ffbbffaeff1effa3ffffffa99d42ffd2ff, 0xa89dff9798ff9c8aff89ffc8ff44ffa4ff9295ffafffffffff982b95ff3fff97ffb1ff23ff37ffa39fffffffff97a8ff9895ff41ff91ff2cffacff99ffa4ff1dff44ff8353ffff8256ff965cffff3dffa9ffffffff8aa99cff96ff9897ff53ff41ff4fffa4ffff8a9d504269ff4dffff98ff9eff97ff8aff4fff83ffffa58fffffff8d9eff8fffa979ffff4f9aff25ffffff939ab2ffffffff9f9affabff918a80ffffff50ff8dff9d9eff98ffa9ff9fff4fff83ff8fffff8fff3eff4aff4dff89ffa5ff17ff37ff3fff40ff41ff96ff1f30ffffffff4fa58927ffb2ff53ffff8fffabffffffff50a795ffaaff8fff4f9dffbfffffff98ff8dabff9da0ffffff, 0xff8fa4ffacffabff9697ff84ffffffffa5ff97ff1effa44cff4aff2dffc0ff2bff28ff1dff59ffacffb9ff99ff30ff47ff498fffb5ff3dffad823fffffff9d84ff83ffa2ff99ff9fff9cff98ffffffa5ff95ff9d82ff25ff21ff9cffa9ff97ff838fffffffff9c2d49ff9fff97ff3dff9d91ff96ffff9c80ff89ffffffffffff848f213c4fff53ffff8a34ff43ff40ffffff82a8ff34a4ff10ff2effca4affffffff84ffa4258f44ffffffff9c3e97ff92ffffffffa795978fff40ff99ff21ffabffa4ffa3ff98ff49ffff9791ff80ffff8f9dffbdffbbffffffff9d4fff49ff1fff3fff43ff358aff91a9ff894cffffffff8fff8a97ff9d9cff33ffffffffff, 0x254f8fffff9f80ff44ff41ffb5ff83ff89ffffff98ff899dff8fff47ff9134ff43ffffff8fa5ff9dff95ff1fff31ffca494cffff40ff3eff8affb2ff3cff2eff32ff34ff83ffadff37ffff3e44ffff9d41ff2aff36ff89ff43ff965cffffffff849d8fff4fff59ff41ff47ffafff3dffff8f83ffb9ff58ff35ffa0ffffff9c9eff8491ff96ffff4189ff44ff435039ffffffffffff9e9a35ff3dff98ff965089ff90ff2dffa9ff49ff80ffffffffffa795ff9fff4f9a50ff25ff3dff44ff4a8affffa7ffa98fff5cffffffffff4ca7ffaaffa58fff2bffbaff83ff30ff41ffc2ff9eff53ffaeffafff9fffc1ffadffa0ffa98aff90ff5cff43ff3dffb5ff92ff, 0x913dffffffff823eff4149ff43ffffffff3e95ff4fff80ff9c8aff89ffffff313eff478fffa3ff36ff83ff35ffff47ff3eff2549ff434cff2affffff274944ff84ffffffffff9180472dff4fff3dff9eff89ff25ffffff9aff9dff494fff34ff908fffff8f35ff3e4affffffff8258495cffffff4f95ff9dff41ffff9d97ff40ffccff36ffadffc7ff44ff9fff43ff91ff3affb0ffff41ff9c83ffc4ffabffb9ffa3ffffffff9c9d8f84ffffff8f9aff3e8950ffffffffff34ff1e22ff49ff2dff9140ff36ff58ff9cff9056ff3effffffff34589d41ffadff59ffff91ff9dff8fffa547ffa6ffff4944ff8aff43ffff47ffffffffa2ffa4bb95ff9dffffff3e, 0x3492ff56ff97ff3eff42ff80ff8affffffa77941ff4a478dffffffff56ff25c29dffb5ffffffff9a8dff8fffc6ffacffb3ff99ffa956ffa0ff9dff97ff3eff4aff42ff44ffff8aff8dff44ff42ffb3ff3eff99ff4affaaff17ff43ff39ff84ff59ff9780ffffffff399dffa6ff9989ff97ff92ffff979effa4ff58ff35ff8f4fafff33ff95ffffffffffaaff98a99d42ff50ff34ff56ff35ffa0ff36ff30ffb7ffadff95ffffff92ffab42ff9697ff43ff47ffffffffff98ff2c344fffc29dffadff8dffa7ff4721ffffff50953341ffffadff41ffff8dff9dff41afffa0ffb5ff33ffff96ff5997ff95ffffffff9e59ffa949ff22ffacff42ff44ff50ff438f, 0x90ffaaff4aff33ff92ff84ff823fff43ffffffffffa44482ff8042ff9dff509741ffffff5097ffa0ffc0ffc7ff44ff96ff56ff98ffd3ffb7ff4fffbbff92ff59ffa4ffa3ff9dff84ffff9dffa090ff82ffffffff9041ff4397ff49ff2523ffaaffa6c3ffb5ffffffffaaff8fa6ff5949ffff84ff5843ffb3ffc3ffadffa9ffff8f97ff53ff419195ffff97ff31ffafff39ffffff82ff9750ff96ff9aff56ffb1ffabff27ff34ff4cffff9535ff8aff83ff92ffffff95978fff39ffafffff9ab3ff6a3fffffff6aff3cff44ff3fa7ff8fffffff98a7ff8f95ff80ff35ffffffffa6afff412fff8fbdff9149ffffffffffa7a03fff5cff2f4959ffffffff5839ff, 0x42ff9183ffaaffffff4f49ff9182ff59ffffff969184ffffffff4396ff99ff9eff4affffff439691ffb4ff17ffb189ff84ff82ff97b6ffff918fffffffff4f8f97ffa0ff89ff9aff918aa5ffffffffa091ff939fffb7ff82ff23ff97ffffff479cff4f8fffffffff92ff8a34ff42ff49ff26ff23ff8441b1ffffffffff8a4297ff8941ffff9eff9f91ff93ff84ff8f909d35ffffffff9aff4c4fff4aff92ffffb29fffe9ffffa0a789ffa4ff97ffffff97ff4fabffb08affffffffb1ffa71dff44978fffffa384ffffffa33effb1ff9dffffffff353422ffa6ff90ff2939ff58ffff44a7ff30ff36ff93ffadff4aff33ffffff35ffa0ff1db2ff8aff50ffb1ff, 0xff3eff26ff44ffadff8939ff2bff4affffffffffff34ff4f32398fa649ff36ff90ffffffffffff3489ff8a4f3eff47ff21ff2cff36ff84ff823cff20ff4affff9731ff4941ffffffffff98a6ff90ff8f4942ffffffffa442ff8fa5ff91ff36ff2fff83ff9cff80ffaaffafff22ff29ff44ffad39ffff393eff17ffffffff50ff4f2197411d9dffffff92ff4f99ffb1ff50ffb4ff1fff9cff79ffa9ffff49ff4f90ffbdff43ff59ff84ffff9f23ff4aff8aff8fffc3ffff34ffa0ff97ff21ffa9ff1eff7991ffffffffffffa63f26ff49ff98ffbcff44324fff50ff4aff43ff23ffff43ff49ff4a2fff91ff42ffff9fff4f27ff17ffffff93ff92a0ff49ff30ff, 0xffffff3eff98ff49ff42ffa3ffaeffb0ffc5ffc4ff9eff5cff56ff08ff1aff23ff9289ffffa497ff4aff1fff47ff59ff93ffffff97428affffffb2a4ff98ff8aff9c8fffff8f84ffffffff8affa3ff97ff8f4fff79ff53a5ffffffff534284ff8aff14ffaeff98ffa0ff58ff82ff13]
private lemma ok1 : checkCert 0x48034100080000000000000000000000 0xb40ca008000000000000000000000000 7535 9 code1 = true := by
  decide +kernel

private def code2 : List ℕ := [0xffa7ff9492ff39ff51ff4dff47ff995b8dffffffff95aeff54ff4b49ffffffa5ff9bff9556ffc6ffa0ffb9ff9fff4bff10ffb2ff3bffffffffff493bff43ff569546ff2bff3dffa0ff9bff5aff53ff33ff4bff4dff47ff9055ff17ff9994ff4cffa6ff5dff93ffffff9fa1ffbbffa9ff9bffffffa147ffffae9fff1effff955fffa6abff99ff39ff93ff5dffffffffffffffff43bfc6a1a9a03affbcffabff4dff94ffff5da2ff5aff4cffffffffffffa1b73aa0aaffa295ff99ffffffaea1ffa29257ffffffffff57435dff95ff9fff55ffa5a2ff5aff3affffaa92ffb38f91ffffffff4affa2ff913dff2295ffff95a0ffbcff2bff93ff99ffa6ffa45b8460, 0x8aa0ffafffffff3f5affaeffffffb1a4ffa8ffb5ff1affadff4effb0ffa2b2ffa6ffa5ffffffffb14aff5449ff57ffff4e4cffa2a09affffffffffffff9bd19a794cff58ff46ff5aff483bffa7ffffff4d3bb5ff99ff56ff39ff27ffffff564047ff5cffa5ffffffffff4ca4109bffc6ff51ffa2ff2affafff46ff90ff3affffff794cffaf8fff3fff47ff56ff4843ffffffffffaf794c9a5797ffa1ff92ffff5affffffff9294abff5aff93ff4cffddff58ffffff9254ff575dff4e9aff18ff26ff46ff99ffc6ff5cff4891ffffff4cffa4a0ffb2ff58ff3effffffb59affc2ffa2ff8aff3f95ff19ffb0ff5cffffffff499a4cff97ff4bffb9ffa58fffff5f, 0x92ff55ff43ff9fff9195ff4bff4749ff93ffffffff97ac3dffafff9aff49ffa5ff95ffffffffffb1ff499aafff9fbcffa7ff91ffffffff91ffa5a92cffa848ffd4ff39ff1fffff9fff9895ff4a4cff9bffffffffac974cff2bffa7ff93ffafff49ffffff4bac9aff5fff98ffa5ff95ff915affff55ff91928fffffffffac9048ff54ff4affa9ffffffff913548ff9affff97ff91ff9895ff4bffaf4cff4dffffff95ff4affa0ff98ff4d4cff94ffacff9046ffffffff484d91ff8fff954957ffffff94ff3fffa549ff4bff3eff9bff4dff5cff22ff36ff93ffff3c57ff54ff3bff8affa2ff98ff4cffffffffff3d4cff945a49ffcaff54ff32ff3bffa2ff98ff, 0xa5ff955ba7ff39ffff5c92ff9fff45ffffacff39ff92918f8affffff9f95ffafffa9ffffffff4f5dff66a9ff92ff9aff90ff58ff97ff5cff5bffff914cff4eff9fff99ff4bffffff845d45ff8affff97ffa9ff47a5ffffffff33ff47ff8a4cff99ff84ff3fb155ffffffa5ff955ba78fff4dff438269ffffffff9b53ff5affa0ff9eff92ffafff4cffadff9fffffff53acff9eff4cffad55ffffb7ff9e9aff3997ffffff5d4dff39ff9291ffffffffffc34ca8ffaeff98ff9497ffc5ffbeffbdff9aff5fff3fff9295ffffff5fff4dff3fff4391ffff5f9affff5f94ff54ff5cff5bff53ff98ff2fffa7ffffffabff5affa794ffff9a4cffaaff54ff2aff53ff, 0xff9babff95ff96ffff9bff954fff51ffb8ffaaff2fffff9647ffa1ffff96b7ff1cff4bffb9ffb2ff4cff5fffa7a0ffffff5691ff4aff36ff92ffaeff4bff43ffa7ff48ff46ffa090ffa484ffffffffb14cff95ff94ff33ffc6ff4dff75ffb6ffa2ff2a4fff9fff38ff51ff5cff9cffffffffa94f9a5bffaaff9eff46ffa7ffa0ffffffffaeff404c95ffa1ffa7ff5dff94ffc6ffbaff3affadffb8ffbcffaaffa0ff9cffff40ff4cff9cffaaff355bff2bffb697ff4bff98ff2effffffffff984f9740b9ff45ffff94ff9c91ffffffffffffff4c989a5ab1ff954fffffa19cffa2ff2aff36ffb9ffaaffcfff3aff5dffc3ff90ff20ffbaffc4ff4bff46ffffff, 0xada9ffb8ffffff92ffa5bfff30ff46ffffbbff9cff503dffff57a0ffffff4543ffffff95a0ff54ff9cffc2ff3cff99ffa857ff93ffcbffb3ffcfff40ff46ffaaff3dffffff43ff49a147ffffffff5056b68fa9ffffff9245ffa1ff53ff47ffbdffffff9b3f50ff22ff39ffff95ff46ff47ffa9ff558fffff50abff93ffa59f918466ff4eff5cffffffffffa28f5bff3bffffffffa88f94ffaaffa2ff9291ffa1ff51ffa7ff96ffffffff9b3d66ff4bff75ffbbff5dff47ffffffff5b36b1ff2fff3dff45ff4bff5d8fffaeff9cffff8fff95a7ffffffff5b8fffb52fff95ffa5ff9cff45ff5dff9bff55ffc7ff3bffffff3aff5b50ff3b43ffc5ff2591a9ffff, 0xff2aff3a49ffc2ff9eff2cffffff5aa6ff92ffb5ffaf40ffa2a4ffffffa654ffa8ffa4ff93ff98ff94ff4affadffa2ffa5ffffffff30ffc0bcffb254a0ff409affffffff9aa0ff943eff5aff2dffbcff8fffa7ff5dff56ff48ffc4ff47ffffff9aff5a3bff50ff46a4ff57ffffa499ffb997ffffffff5f94ff50ff5756ff97ffa0ff5d918dffffffff4f50ff25ff4395ff56ff8fff46ffffffff8f40ff46a4ff5082ffbaff49ffff99a0ffffffff554fffffff3fff404aff3aff4bff36ff54ff57ff50ffffffff4fff9540ff54ff559e5affff4f99ff26ff2cff32ff9356ff9cffd2ff5dffa0ffffffff5055ff9bffa7ffb2c73d94ffa4ff38ffffa8ff4782ff, 0xff54ff3d91ff55ffffff5097ff79ff55ff93ff91ffc0ff9affffff3d3c5fff24ff38ff3aff57ff10ff485aff4fffffffff3d2aff9897ff82ffc0ffb2ff4fff5553ffffffff49b4ff9ca9ffffa994ff9bffff5497ffb5ff53ff9fa7ffffff5791ffff94ff5797ff08ffa5ff2aff3892958affffffff4fa997ff95ff45ff4dffffff4097ff91ffffffffff97ff532e9f54ff3cffbeb9ff4bffc0ffb2ff4f50ff47ffffffffff47ffac5aff43a9ffa091ffff9195ffbcff31ff4bffc0ffb249ffffff5a975780ffffffffffb25f3cff5449ffffff54a057ffa8ffd3ff35ff58ff40ff50ff8fffa2ffffffb5ff92a0ffffffffa04aff92ffb254ff50ff48ff46ff57, 0xa5ff38ffa2ffc0ffb8ff9ea0ffffffff4f8fff97ff983cff4bff94ff9bffff4f57ffadff93ff38ffff4055ffffff4f97ff8fff45ff93ff40ffb8ff91ff53ffff91ff5dffffa9ff554f9450ffffffff57b1ff539bff93ff97ff8f4affffffa78fff539cffa0ffff97ffff97ff9cffa7ffa98fff30ff94ffadffb0ffffa9ffa098ff82ff53ffb8ff9eff9bff40549aff92ffffff9c55ff79ffffffff4698a0ffb5ff35ff1fff39ff3cff2cffa1ffb2ff40ff5aff4bffffff4d97ff404f50ffa7ffffffffa99cff3c3eff33ff79ff31ff4dffff9cb2ffacff4bffa7ff4f49ffffffffa94945ff55ff5aff91ffcaff25ffa2ff4affc4ff9cff4fff928f9fffffff46, 0x3ca745ff97ff55ff99ffffffac404fff47ff5dffffffffa495a0ff8fffff8f58ff53ffb0ff52ffa8ffc5ffbbff46ff3dffff9cffa44fffa7ffcaff47ff38ff2dff3cff57ffffffffa7ff3b40ffbcffa8ff9aff56ff53a4ff3cffff5457ff38ff3dff529792ffffffffa943ff3c8fff57ffffffff99a950ffb9ffaeff97ff9f9cffcaffff9854ff3dffc791ffffffffff5457ff9eacff9491ffffffff4f9eff5097ff8fffbcff9bffb5ff55ffd5ffbeff20ffb0ff57ff49ffffff49ff57ac91ffff50ffa1ff9bffafff91ff57ff49945affa2ff82ff9cffff3fff43ff8fff57ff45ffff8fff9449ffb8a7ffffff57ff9bff4954ffb5ffacff9cffff57ffac91ff, 0xffa1ff8fffffffffffae9a3d9579ffacffaaff4fff48ffffafa0ff47ffffc5918affffffffff4c2f3d30ff48ff3cffffa6ffa0a7ff2aff1effff48a4ffff4c918dffbbffffffa0a584ffffffff94a7ff798dffcfffbbff8fff454bff5549ffffffffffffae84955246ff4cff35ff47ffffffffff38a08495ff45ff8dff46ff2eff47ff82ff8affffffff8a4c95ff45ff46ff94ff3ca949ff51ffffffff47ff3bffa09a8dff95ffffffff5aff4c9affa02b49ffa2ff98ff51ff9cffa6ff1fffc7ffff8f52ff90ffffffffffff94a48d2eff2554ff4bffafffa6ff1dff49ff52ff9046ffffffff3b4c95a9ffacffffffff3ba4465dffbb79ff9957ffffffffffa2, 0x798aff84ff52ffff48ff4c8dff47ffffffffaf45ff5dff52ff463d91ff39ffff45ff46ffafff79ff8dff5affa9a4ffffffffffff25ff48b555ffafb1ff3982ff5aff3cff9cff93ffffff955494ffa5ffa7ff2dff8dffff5affa7ff95ff5dff46ff55ff92ffffff4cff543dff3bff5dff48ff90ff2bff478dffd3ff4bffbb79ffffff9aff8d47ff84ff82ff58ff52ff39ff4affffffa52d4bff3dff4f5bffffffffffffa2849546ff5839ff5bff4cff48ff3bff47ffbdff79ff55ffa5ff8affa9ff5a918fffffffff799aff95ffa4ffff91ff4b5bff758dffffffffffa0915455ff48ff5bff26ff4fff4bffa484ffffa42dffa996ffffffff98ff4c95ffa5ff9f, 0xffffff95ff4fffacff]
private lemma ok2 : checkCert 0x48034000020000000000000000000000 0xb40ca108000000000000000000000000 3081 10 code2 = true := by
  decide +kernel

end G14Leaf_H1_H2_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact G14Leaf_H1_H2_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H2_H2.ok0
  · exact G14Leaf_H1_H2_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H2_H2.ok1
  · exact G14Leaf_H1_H2_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H2_H2.ok2
