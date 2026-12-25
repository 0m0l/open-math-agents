import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @GusEllerm

namespace G14Leaf_H1_H1_H2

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

private def code0 : List ℕ := [0xffa7ff8369ff8dffa2ff5bff5d6a94ffffffffff4d679299ffffff51ff875dff5bff69ff4cff3e95ff63ff47ffa7ffafffff95ffaf9bffff9b26ff55ffacffa9ffffffff496b95ff994effb1ff56ffa682c0ffffffffff4b49a7ffb1ff99ff67ffa1ff6ab2ffffffff67dcb9ffafa2ffff79ff41c2ff97ff46ff3eff63ffffffff495dff4174ffb3ff5bffc1ff6affff5b95ffabffceff79ffa18dffc3ffa3ffffffffb549ff5185ff8dffc6ffa5ffb1ffa9ff79ff1eff99ff67ff56ff4bffb3ff3e87ffff95ffbeff94ffdeff99ffa1ffa9ff6aff1effffffa785ceffff97c6ffe6ff55ffbcff5bffe4ffff79aeffc8ffffffff685da28dffd698ffb8a85c42, 0x3fffafff51ff47ff1eff95ff79ffffff79105bff04ff34ffac2effff67ff5d2244ff56ff0cff46ffffffffffa156ff4d85ff8dffc4ffb592ffffb9a2ffa9ffa6ffd2ffafffffff568583ff5bff87ff55ffff879bffffff9574ffa6ff47ff8bff4dffc6ff0cff83ff22ffff47ffaeffa5c2ff0aff1eff10ff44ff5bffceffb3ffa1ffffffab95ff79ffa1ffffff492c46ffb0ff02ff2aff44ffff9585ffc2ffd2ffd4ff31ff47ff99ffff9583ff1eff51ff2292ffffffffff51877422ff79ff92ff10ff46a269ffffffffff8da374ff834dff51ffff74ffa2ff51ff6987ff3effd2ff5dffc1ffabff5aff53ff9bffffff4d5aff5dffa1ffb1ff83ffa28563ffff, 0xffffb2ffb7ffb995ff9bffa7ffc285ff47ffffffc2ff41ffaeb1ffa383ffffffffffb599aeffa6ffc2d28769ffffffffff49a7ffb15d74ff27ffa3ff87ffa6ff98ffff8bffa3ff8769ffabff9bff53ffffffffb1a15dff9bff8385639430ffffffff8d51ff4dffffffffabff53a15dff79ff95ffff5dff416bffff952a85ffffffff4d4985bcffff3702ff23ff4bff2dff43ffffff375dff83ff8dff8bff5bff630effffff496bffffff49675dffaeff79ff9512ffff2e24ff32ff1affffff678574ffff1a69ffffffffff4c85ff8dabb8d6ffffffff43b85dff6bff99ff95ff5b22ff55d0ffffffffa74985ffaaff83ff47ff55ffacffffff5d49ff4cff33ff, 0xff955dffceff63ffffff8b9fff8dff67ff83ffffffa56bd4ffaaffceff53ff99b1ffffffffb7376bff67ffa1ff1cff51ff5bff83ff40ff8d93ffffffff938ddcff79ff69ffa7ffffffffa1af8dc2ff68ffff8dc4ffc7ffc5ffffa1ceff20ffb7ffd0ffffff8dafd4ffc3aeffffffa3ff79ff8d99e4ffb8b292ffa6ffffffa1ffa5ff40ff3eff49ffb1ffa385ffff6799ffff9995ff9fff9bffa9ffff5dff51ff3e93ff5bffa7ffffffffffa1c3ffbc97a287ffffff5d2eff928dffff79ff8daeffa6ffffffffffff49be99ffa795824e98ffffffff4d8dffa1ff92ff5aff8b5dff33ffabff55ff87ff9bffff34ff3fff95ff97ff29ff2bff31ff40ff4effd2ff, 0xffa6ffc8ff74ffffffa24e98ffffffffff51979b87ff5dffffff43ff85ff495dff55ff5b95ffff538bffffffffffffffb7aaa2ff63ff53ffabff68ffb1a15dffadff83ffffff99ffa1ff6345ff49ff5d6b85ffffff5dffb1ffa2c1ff32ff74ffabff558dffffff53ff5b2eff6b79ffffffffff975daaa2ffabff8dffa5ff45ff9395ffffff99ffad8269ffffffffffff996b3bff4dffb9b885ff8dffadffa5ff2cff83ff95e4ffa7ffffff5dffa3ff63a1ff53ff69ff99ff97ff2bffc7ff9fff93ff3bffe4ffa7ff83ff3effffffff5585beff2e79ffffa1ffc295ffff67ff5bff55ff63ff69aaff47ffffffffc585beffaeffe4d444ffffff836bff67ffff6b, 0xa75dff5bffa9ff10ffc6c2ffffffff53ff41b23eff4effc0ff47ffa6d2ffffff4d8598ffffffff74ffc05da7ff53a2ffffff3eff5a8d6aff20ffffffb1ff5d85ff3044ffffffff85532646ffffffffffb24d8dffa9ffa15affa26694ffff6d9cffacffffffa14dff53ff9c8bffffa1ff85ff8dffffff4ca3ffffffffff4d5dff3affaea1ffad85ffa7ffffffff413fff47ffa14dff558dffffffff4d41b18330ff4fffacffffffffffffafc5ff9429a1ffad85ffa7ff83c05affa2ff6bff469263ffffffffa1ff5b95beffaeff5dffff956bffa7ff1aff2eff47ff2cffacffffffffff2dbe69ff634cffffff85ff79ac55ffffff9fff6343b2ff2cff46ff6b92, 0xff6dff99ff3effbcc0ffacffffff47ff40b284ffffffff945d8dff82ff9cff84ffff4068ff97ff8b56ffff55ff4dff68ff444cffa292ffffffffffb797c3ffa795ff99ffa3ff79ffffffffa7a949ffffa9ffae5aff3eff24ff4effa6ffffa86affd4ffc6ff568dffffffbeffa69593ffafffa0ffffffaf5dff4c92ffffffff974e95ff92ff55ffa882ffac985bffffffff3e53ff5affa285ffa1ffffffffff4ea2ff5a5dffb1ffafffa6ffd2ff55ffff499bffd4ffa0ffc698ff83ffa38dffc2ffb2ff44ff6dffc0ffffffb15bff53ff55ffbbff85ffffb14fff36ffffff4da75dff51ffffffff978dff85ff40ffffff85474fff45ff675affffb155ffffff4e, 0xff4c8dffac985affffff51ffa297ffa9ffa0ffffa094ff44ffacff82ffffffffb167ffd2ffc0ffa2ff49ff5194ffa0ff6aff55ffff56938dff53ffaaffffffffff53ff4e94bcff3effaaff82ff9cffad8769ffffffffffff304e82b7ffb0ffa9ff8dff94b2ffffffffffffff4cff40a28bbfffcbffbbff4e69ff5dff4dff39ffffa951ffffffff5aff4c32ff40ff4e699987ffffa997ffff4e6aff93ff79ff9fff49ffffff87ff4cff4eff82ff8dff68ff6affa7b23effffa7a6ff55c5ffffffa95affa8ff44ff56ff39ff55aa95ffffff47ff83b2ffb3ff8bff40ff2effd2ffff83bcff97ff4dff68ffd0ffb8ffaaffbbffffffff53ff839469ff40ff55ff67, 0xff9fff4bffffffffa5ff45ffae47ffb185ff8da167ff4cffffffffff8351ff49ff4dffb3ffc3ff3430ff67ff4f94ff97ffacffff97ff95ff8355ffff94b0ffa1ffff4dff3bff67ff4f8bff4c6992ffffffffb3ff556dff5dff69ffa1ff1292ffc0ff66ff26ffff69ff5597ffa0ff4cffa9ff6affa8ff9bff87ffffffffffffc04051aaffc285ffffffb785ffa3ff9fff4fff6dffa9ff87ffffff555340ffa7b2ff9795ffffffffffff403b69b7ffa76affa98b84ffffffffffff3b94ffaaff928569ffff8767ffa9ffffffae5da1ffffbe95ffa730ff6affffffffff698797aaff94a8ffffffffffffb3ffa785ffaf92ff95ffa65d30ff6affffbea8ff3eff4a, 0x9b87ff95ff8bff4dff3bff22ffa3ffffffffa5434740ffd0ff4fffa1ffa969ff2effbfff3eff93ff8dff56ffffffffa1ffb18540ffa3ff69ffffffa9ffb19b87ff49ffffa1ff87ffa38dff45ffa5ff5dff8b67ffc6c2ffffff7469ffb2ff53ff40ff47ffc2ffa6ffaeffffffff49ff53c0ff4025ff43ffaeff4aff4785ff97ffffffffb7c0358bff4bff93ff8dffffffff49ff473083ff4fff8bff3467ffffff74c05dffe4d2ffffffff6983c0ffb26affff8dffa7ff97ff4fffb0ffffff85ff8dffc6ffa0ff53ff95ffb25dffff8bb0ff32ff28ffff5d26ff1268ff55ffff49ffffffffffff45b99994ff9385ffa5ff49ffb7ffff56ff488dffb083ffacff31, 0x4874ffffffffffff67a5ff4fff5185a147ffa7ff53ff69ff41ff49ff9cff26ffb1ff95ffffacff46a2ffffff97ffa185ffffffffff37a36b95b0ffb5ff6dffafff41ff98ffb1ff9cffff95ff97ff67ff6d55ffffffff41a137ffa7ff67ff47ff988dffffffffffa185ffb1ffbcff35ff51c06dff3bff4dff53ff95ff97ff8b9456925dff3eff4cffffff6983ffa7ff4dff53ff6dff26ff3bff47ff9bff79ffffffffb38387ff5dff95ff74ffffffff7453ffa7ff4d69ff6dffb3ff93ff55ff67c4ffff83a1ff3effff83ffaebc30ffc8ffffff67a1ff47ff9bffc3ffb3ffc4ff66ffa9ffffffff9540ffc4ffb1ff662c30ff4dff3effc6a8ffffffffffffa743, 0xa097ff6985ffa7ff9cffffffff97ffa1b5ffa9ff6d24ffa687ff496bff4fffffffaa44ffffff404dff53a2ff36ff41ff18ffc6ffa7ffa3ffa6ffa0ffa9ff8d48ff2cffffff43ff4fff53a2ff94ff97ffc6ffc2ffa8ffb0ff45ff9cff55ff84ffa9ff93ffa766ffffffa9c2ffaaff3aff44ffc6ff41ff18ff32ff66ffffffffffa840a987c0ffb8ffc1ff6dffa3ff93ffa7ffffff8b37b2ffffa194ff8d56ffffff3082ff12ffa0ff40ffffffff4dff5330a266ffc8ff3affff30aaffc6ffa8ffffff95aa56ffe298ffacffffffffff4947ff4da7ffa1ff534effffa166ff28ffb1ffa3ff98ffaaffffffff97954e9cff51ff4fffffffa78da0ffacff2effa8ff, 0xffb15f4dffb25aff4f94ff82ff9eff56ffffffff4a5fff3f5aff40ff9effa2ff48ffffa282ffaaff99ff5bff56ff9c59ff84ff5366ff37ff4effffff4cff9274ffa1ffaaff2affffb2ff94ff3aff40ff84ffa9ffaaff4e5aff3effffffa55c5fff9cffffffff4affa24cff5a40ffffff405a94ff9cffff5339ffff74ff3e5cff4e5bff4669ffffffff44ff335cff48ff5aff294dff3dffb4ffc6ffa9ffb2ff9effff4d4effc7ffffff32ff3d5fff33ff4359ffff46ff48a7ff5bff565d958b49ffffffffffffff74a7678d94ff93ff48ffbcb2ffaaff68ff82ff8bff98ff84ff79ffffffb597ff8bffa3ffffffff976d53ff40a1ff55ff49ffa7ffffffff84ff, 0xffb2ff82ff9fff53ff79ffffff4b5fff633eff12ff4fff695cffffff328dff45ff4bffaeff3fffa7ffb2ffffffffff5fa579ff8dff9fffb1ff26ff2effabffbb305aff39ff68ffc6ff3e4cffffff5dff4bff32ff43ff82ffa7ff47ff2aff3e5c44ffff59ff4446ff36ffffffb2ffa15affd0ffbcffa2ff44ff9fff39ff4fff53ff694892ffffffffffabff792e925cff4eff4affa2ffb8ff68ff82ff489eff56ffffffff3a694cff569cffffffff48ff9cff3a59ff5ab2ffbaffaaff82ffa9ffa2ff85ff8dff7999ffb4ff84ffffff3fa5ff5bffffffffffffa53d3094ffa03eff31ff5bff4affa3ffb0ff56ff4cff27ff5cff855fff99ffb4ff84ffffffffff, 0xff98ffa9ffabffffff5dffa7ff7945ff99a2ffffff3f5aff4aff9aff98ffa2beffffffffffb2c795ff74ff85ffd7ffb5ff4aa7a5ffa18dffc3ffffff5dff409affaeffffffff3affd7b2ff69ff40ff63ff4a85ffa3ff99ffb5ff79ff6dffa9ff675aff46ffa2ffffff2ea2ff3effc6ff1eff56ff44ff465c87a894ffffffffabffa95fffa7ffa5ff4aff5bffa15affffff87b1b2ffa0ff2aff46ffaeffffffffffa75f79ff4dff5da5ffa3ff9fffa1ff34ffb8ffa0ffbaffffffffffb9ffaeb1ff5d3aff79ff47ffa3ffa194c0ffceffc6ffaaffbeffb0ffffff67a1ffa7ff47ff53ff79ff9f40ffffffffffffa75d2e3059ff4dff39ff45ffc6ff2aff3fff1c, 0xffa3ffdeffc0ff9affa1ffff83a0ff99ff4aff95ffff5dff6bff47ffa7ffffffffb25da7ff99a2ffff414aff5585ff9fffffffb1ff1874ff98ff28ffbcffff32ff4a45ff36ff1affffb199ffffffff41ff4ba75dff99ff5ca2874eff46ffffffffffbe95ffa3d2ffb2ff5dff79ff99ff40ff67ffa7ffffffffff4d6dffa3d298ffbcffb2ff95ff74875aff39ff10ff36ff45ffffa7ff87a2ff53ffff5b44ff9eff466630ffffffffffc579ff4fff95ff40ff55b2ff2eff59ff6dff63ff5d5aff56ffffffc49bffa5ff563aff6bffff694affabffc0ff36ff46ff44ffffffffffa5ff4bff6bb23e5c6aff98ffffff2eff44ff465ca2ffffff99ffa7b2ff4aff6a, 0xffffff4051875a67ff2affffffffff2b3485ffa3ff41ff6dff3fff53ff1eff2cff59ff555a63ffff5f6b3effff29ff1fff47ff8dff51ff1bff4dffa3ff4bff31ff1effffffa78dff876dff43ffffff8543ffc3ffff8da9ff37ffbbff74ffa363ff99ffffffb2ff478769ff1dffffffff2547ff322cff28ff4dffffa3ff8563ff1fff37ff2aff1bff43ff3bff40ff6dffff3269ff99ff313fffffffffff85873d63343affffff63ff51ff2a2effd6ffceff9bff53ff87ff47ff55ff6bffa644ffff5fff98ffffffffbc3e5f8dff47ff55ff9fffc5ffffffa95fffb585ffc1ff83ff74ffffbcffbea5ff99ffff2bff47ff74c0ffa14aff36ffffffffa7ffb1745d, 0xceffaeff46ffa2ffffff7927ff40ff69ff5dffa2ff1effceff6bff56ff465c87ffffff3aff9aff405aff8dffa2ff4a66ffffffa2ff56ff9b2aff3aff46ff66ff9544ffffffffff8d5d59ff53ff1eff51ff4b92ffff5d32ff9bff79ffaeff26ff69ffa6ffffff4769ff63ffffa78dffc1ff34ff2fff4bff99ff9aff5bff67ff87ffffffff475dff4129ff3fff1eff95ff0eff53ff83ffa1ff9aff792e5affffffffffff8db2ff9aa5ffabffae7959ff87ff28ff34ff1eff3bff5bff53ff5cffa9ffa3ff83ffffffff29ff79855aff92ffff8d59ff1fffcfff834bff45ffffffffffffb12985ff4787ff95ff35ffa1ff9aff92ffa0ff085a51ff39ffceff55ffff, 0xff8dff413e82ffffffff6385ffbea3b8ff55ffffffffffffffa779a5324c85ffffb182ff39ff51ff53ff9fff83ff47ffaaff6bff95ffaeffff83ff8dff95ffbbff79ffff8dff51ff4785ff593eb2305c92ffffffff5c6b95ffffffb5ffa5ff99d2ffaeffffffff5fa5ffaebfff3bffffffffffabff4da54063ff5fff4b5cffe4ff99ff69ff55ff51ffff47ff2946ffffffffab5d4156ffce92ffffffff3a9b5aff46ff4eff5dffc8ffa56affffffa7ff532eff46ff4ea2ffff4bffbea085ff67ff9aff4affffffffa3ff6792ff5640ff3eff46ffff95ff9aff3e4effffff994e4aff6affa08dffffff3fff3aff40ffc3ff5dff95ffbe5affffffff67a55a4aff, 0x55ff3affffffffff3fa53affa3ff4fff84ff4c8563ffffffffffb15999ff9584b0ffffffffffffc4b2c3deb7ff83ffceff55ffabff3fffc6ffaeff99ffffff594bff95ff99ff3effaea7ffd2ff47ffff5d98ffb0ffd08d5affffff8559ff5146ff6bffffffff599984ffffffff44955fff67ff6dff9f55ffa1ffffffc6ff44c0ffffb2a7ffb0ff68ff3a8dff98ffff85ff8dff444756ffff83a2ffffff3eff3fff95ff5dffff4b2fff39ff2cff45ff51ff99ff69ff37ff4cffffff69abffa7ffb1a3ffc1ff33ff47ff5bff67ffffffa75dffa38dff9fffaeffc3ffffffa3ff5db1ffa5ffabffa7ff63ffffffff634cff4ba332ff9fffaeffffffff95a36bff2c, 0x39ffff5fff6856ff3fffffffff66ff4eb51fff2cff6d599bff41ff5bff5dffffffff48ff5bffa9b25fff3fffabffa8ff8795ffff8799ffffff63ff675aff5fff51ff5da1ffa6b1ffffffff4e68ff4c59ff87ffa9ffa1ffc1ff47ff2cff6affffff515fff5b83ffff83ff5999ff74a29affffffffb15fff95a9ffffffb1ffabb9ff79ffb6ffc1ffa1ffff66a0ff35ffdeffbfffceff5cffd2ffa5ffff5dbeffff673affaebaff9bffffffff5d4ea7a2ffffffffc1ffa9bcb1ff4bff95ffab9affffffb1a9ff9bff87ff79ffaeffa7ff99ff85a8ffc6988dffacffffffffffabffa74859ff51ffb1ff63ff5b8dff83ffb0ff47ffffffffffb1ff3f9569ff5dff9f, 0x32ffa8ff83ff74ff35ff9bff3fff51ff6dff55ff53ff68ff9effa6ffff4da0ff79ff4aff98ff9fff3eff993985ffffffffff66b2ffa2b148ff87ff5cffffffffff4eceb1b2ffa6ffa7ffffffa7cea2ffc8ffc4ffc2ff2cff46ff87ff5cffd2ffc0ffd0ffc595ffa8ffffff5995ff87ffa1ff85ff35ff3aff41ffa399ff56ffff59ff66ffa6ffbdffa3ff51ffa1ffc1ff3fff28ff47ff43ffcfffa0ffabffffb54effdbff63ffffffffa167ff5f5687ffff56b0ffceffa8ffffff5bff51ffb5ff35ff59ffa85fff87ff99ff3fffa0ffff5d4eff2c95ffbaffffff39ff5b51ff4eff6aff6dff6383ffffffffff66ff67b7ff4d5affffff5563ffbdffc0ff515fff, 0x3aff43ffd0ff63ff74ffabff959affc6a8988d3bffffff354effa2ff82ffaaff5cffffff51ff4c5aff4eff48ffb9ff2fff45ffa7ffa2ff39ff9cff74ffffff515a5fff3fffc4ff6bff44ff82ffffffffa18456ff5aff4eff69ff5fff2dff5b5dff5ca9ffffffffffb240aaff985aff39ff6bffffff4e84ff5aff985d6dffffffffff6b4ec05cff68ff4fff53ffa0ff59ff6dffffff3b5fff695aff74ffffff5aa7ffa098ff79ffa6ff56ff9effffff375aff4eff4fff87ff2eff51ff44ff5fff5cffff87ffa7a2ff45ff55ff6bffffffffffb9b74eff5affb6ffa1ffaaff5584c0ffabffffa7a6ffffffb24ea05dffffffffffa9b756ff3bff4f84ff4cff2eff, 0xff44ff43ffffff59ff5da0ffa3ff95ff99ff4d5aff834892ffffffffffffffb7973aff7959c7baffa2ffceff99ff3eff92ff56ffff79afff9bff95ffff79b6ff5fff9affffffff47ff4e40ff4cff67ff3aff4b59ffffff5163ff799bffffbc9affff55ff5d95ffffff9a51ff5cffffff59ff404bff4dffffff51ff59ba4eff34ff87ff39ffffffd0405cffbcff36ff665dff55ffffff55ff5d6d95b7ffffffffa66dff9aff955aff923effffffffff79bc554aff5cff5aff67ff5d5f30ffffffff664ca2ffbeffff5f46ffc8ff28ffb7ff95ff4dffffb1ff554affc9ff3eff5aff3aff56ff99ff6dffbaffffadff87ffd7ffffffceafb1ff3fff5dff36ff47ff, 0x555cffff5d6aff3f95ffff56ff4dffff4d63ff9affafff31ff99ffffff45a9ff9955ff93ff95ff4bff518394ffffffff445fff9539ff41ff59ffffff553340ff1cffb8ff2fff37ff1effffffff935f34ff444bff28ff99ffffff955dff5f51ff83ffffff93ff595fff514cff2eff74ffa2ff3eff63ffffff5f94ff55ff83ff4cff63ff4dff59ff1cffb2ff99ff18ff51ff82ff955cffffff5f95ff9aff94ff99ff3effa35aff36ffffff4bff5f41ffa3ff95ff3eff43ff47ffff5f51ffffa7ffa34dff99ffffffff4d405dff79ff4bffa3ff51ffb2ff93ff99ff82ff955cffff51ff4dff5aff446830ffffff5fff679affb1ff82ffb9ffa7ffa0ff99ff95ffa2, 0xff598bff5fff55ff6dffffff4e59a0ff3aff4aff3fff37ff99ffa395ffffff675c83ff56ffffff4dff515aff5fffff5155ffc7ff47ffffffff48b167ff55ff40ff47ff3fffa2ff63ff5159ff97ffffffffa2ff3fff476859ffffff59ffb1ff514c5fff97ff6a79ffffffb2ff55ff59ffa8ffa3ff5a5fffffff515f37ff43ffff5d87ffd0ff9795ff99ffffffff554cff51ff56b1ff97ff4bff4dff45ffb3ffff4ca2ff37ff4aff9974ffffffffff99676656ff63839affc6ffffffff63ff59ff5da7ffa240ff2eff5aff37ffa3ff51ff55ff9affff56ff555fff46ff4affffffff404dffa0ff37ff55ff445dff45ff46ff4aff51ffffff4656ff4aff5a5fffff, 0xffffff9cff674ea2ff56ffa9ff5c59ffadff66ffa0ff7999ffffffaaff5a53ff33ff25ff66ff94ff2bff79ff9cff4fffffffffff6aff5c4cff5a25ff37ff4aff4fffaa69ff56ff3dff45ff855fff93ffffff5fa9ff69ffffffff4dff4f5c40ff44ff46ff48ff66ff56ffa9ff97aaff93ffa75dffffffb294ffa2ffffffff5a4f40ff4cff4eff2bff45ffc769ffa0ffff94ff39ff2e5f5995ffffff4f5aff99ffabff9effaeffbaffffff955c92ffaaff9fffb4ff9cffffffffffac9959b2ffaaff4aff9267ff93ffffffff5693ff9fffb1ffacffa3ffb4ff4885ffffff46ff5c4fff4cff9eff3dff48955f748bffffffff676d59ff5cff97ff3aff55ffa3ffff, 0xff455dffffffff514effa9ffb2ffaaffa284ff45ff2eff316bffffff40ff4351ff5dff6bff56ff2eff25ff4dff97ff4f5cffffff5db5ff4f5f9587ffffffffffff415d92abffaeff9359ff47ff2dffa2ff37ff4bffffffa2ff94595fff43ff6affa3ffffffafff5f5db1ff87ff9fffa9ffffffffff9cffa2ff925d48ffa9ffadffab68ffffff4fffa2ffadffaeff4bffb5ffa9ffb1ffc35dffb9ffb6ffab5cff94ff3fff45ffffffffaca9ffb559ff4dffad66ff39ff87ff41ff4cffffffff56ff4b9246ff4fff4cff9cff485fff9fff3eff4a79ffffffff4f5aff5cff79ffa3ff4dff35ffaaff39ff1cff3eff48ff9f92ff66ff4aff4eff6aff9cffa969ffff, 0x455aff5cffa2ff6bff5fff5dffffffffff4353ff4e699bff9fff51ff4dffb1ffffffffa769ff5d5aff63ffb1ff5fb2ff39ff6bffffff43ff5fffa85a4aff46ffffffffff69a7405ca2ffffffffffff4dae9b5affa730ffa898ff41ff4485ffffffff4fb55fff6dff5d79ffffffffff679b6dff695aff56ff6b99ffffffffff39535163ff6bff6dff41ff5aff5dffff6dff5aff5cff5dffc5adffc3ff9affffffff519b5aff5da9ffff6d99ffffff9b4dff5d7997ffffff99ff5aff94ff4affa6ff3fff40ff84ff97ff41ff98ffa7ff43ffa9ff4e6dff85ffff98ff85ff4351ff46ff44ffa2ff45ff53ffffff48ffabffb75aff66ff4fff4dff53ffa7ffff5a69, 0x45ffbcff79ff63ff4eff6bff9ec2ff46ff44ffffffffff46ab5db9ff99ff69ffff465cffc9ff37ff1aff43ff44ff47ff79ffc5ffb1ffc4ff27ff3fff45ff51ffb3ff3effffa7ffabafff41ffc2ff63ff5fffa092ffffffffb99592ff45ff53ffff2a46ffabffa9ffb2ff32ffffffffffffaf43a75dff69ff67ff6310ff454effaeff99a2ffffffffff5f95305a4affffff3a5aff46ff4effc0ff43ff4aff55ff9effbc6affffffa3ff9569ff55ff4dffffae6aff45ff4bff93ffffff6bff45ffb5ff53ff41ff6aff69ffb1ff4dff5185ffffff926bffb7ff53ff5aff6aff3e95ffffff994593ffae5cffffffff855c6b6383ff6694ffffffffff9b51ff4b6dff, 0xbeffffffa34e95ff2cff3eff99ffa9ff55ffffffffa95595ff56ff4766ff4cff4aff6affffffff39ff444e85ff6d6bffffffff4751ff55ffbeff41ff59855fffffffff9551859b84ff9affffffff4051ff55ff4fff955affff956bff31ff74ff47ff4bff9cff99ffb9ff6a8393ffffffff51ff4fff40b1ff5d69ff5fff67ff4bff93ffffffaeffa85dff5f56ff79ff6bff36ff63ffffffffafb130ff934effffffffffb53ea8ff995aff36ff4eff935cffbcffffff955aff5dffaeffb1ffffff4f3e5fff9fff39ff43ffc6ff4bff47ff63ff6bff9effbcffffffffabffb1b5ff995a5cff79ff36d2ff2affffffff9540ff4fff5d5affffff5d5a56ff39ff4bff, 0xffffffa7b7ffb0ff84ff4bff95ffb1ffffffb9a2ffffffff4669ff6bac99ff53ff9fff3effffff37ff516995ffb05cffffffa28563ff9cff488392ff66ffffffffafffac5cff5fa2ff6dff9bff3aff68ffb0ffffff515fffa7ffa2ff9bff4bff55ffae6affff6a4affffffb15cff47ff51ff30ff4bff5aff4cff48ffa2ffffffffb1af5c6bff1aff3affc7ff99ff79ffa0ffffffb759ff5fffa0ff4cffadff5368ff25ff6dffffafff5cb092ffa9ffffffffffa0ffac4eb9baffa6ffa2ffaeffffff6bffa2ff5fffbaffbe5cff5aff6dffffffbe5a5dff95ffa6ffffffbeffa25dff6bff4a4effffa03aff9b3098ffffffffff59ad9effb15dff9cff4fffa3ff, 0xb5ffa3ff595affa9ff45ffffff594eff56a7ff74ffffffa8b798ffffff594ea0ffa65dffffafffffffff4d5a63ffabff5cffffffffae5aff3fff39ff48ff5dff4b59ff41ffa7ff5197ff79ffffffb7ff40ff442eff46ffaaa285ffb0ffc0ffffffff4556ff46ff445dff4cff5fff84ff5aff3aff79ff48ff51ffb1ffb2ffa095ffffff555aff51ffa3ff79ff69ff95ffa7ff6bffa2ffffffb2ffb54bff69ffa3ffffff44beffc0acffbfff9eff4dffb0ff51ff685cff4899ff9aff9cff9fffffffffa369ffb195ffa0ffbaff98ffb2ff31ff59ffff5d9cffb3ffffff515c9fff3dff67ff47ffaeffff5dff51ff95ff5997ff4bffffffff46ff3e695c99ff4882, 0xffa0ffffffffffffb1678bff68ff9556ff1aff3aff435d48ffff5fff4dff3eff67ffffff5f35ff314cffff67ff4555ffff8340ff1aff56ffffff41ff5f5dff45ff4dff5548ff74ff2c5a92ffffb6ff3affc6ffbaffffba4eff9affffff4d5aff5dffb6ff3aff6dffa7ff95ffb8ffbeff47ffa2ffbaffffffffff5b635a4dff6dff55ff79ff954cffffff41ff4dff5f5aff79ff3aff4cff554aff46ffffffff4a4d5bff5dff5aff3aff9aff954e30988dffffffff5cff55ff59b7ff8469ffffff51ff985c5fff25ff3dffa6ff97ff4dffffa76aff79ff4fff9effffffffb75969ff45ff48ff6aff51ff2eff6d39ff56ffff59ffffffb759ff56ffaaff6a84ffff, 0x63ff68ff5bffb3ff475d9affc6ffffffff673e4bff5dff95ff55ff56ff40ff93ffffff3ec66aff3fff2affd0ffa3ff9aff46ffa2ffffffffa24d5dff564eff79ffffffff5d4bff4d5affa2ff47ff5bff2eff1aff20ffa3ffd2ff55ff95ff5fff44ffff63ff5dff5fff3effa1ff47ffa3ff95ff5bff2a5cff79ff66ffffffffbe5566ff67ff74ff3affa6ffbc4aff4630ffb0ffffa7ff8bff9aff99ff3eff4aff66ffb1ffaeff3aff46ffffa36affa0ff79ff56c094ffffff67ff564dff6dff3eff1cff74ff3dffa2ff3aff79ff55ffffffff432eff40ff5530ff2affb8ffafffb2ff46ff24ffffffffff46ff47416da1ffb7ff95ff4dff36ff67ff8bff5f565d, 0x5fff4dff5aff5dff43ffaaff20ffd0ffb8ff85ff2aff97ff95ff4b5cffffff445ca2ff1cffb0ff3aff2bffbaff3dff32ff4869ff9c92ffffffffffb6b9ffa04bff4fffb4ff9cff485fff95ff99ffafff93ff3dff40ffa7ff6aff45ff53ffffffffb25ba5ff5fff4fffffffafffad40ffb5ff94ff43ff5b53ffffad4dffff48a05d9e798bffffffb5ff559bff95ff6dffffa0ff4dff5fff555dff3aff4affa3ff99ff56ffffff48ff4aff4555ff4bff5affffff8337ff476dff31ff40ff99ffffffff564da3ff66ffcfffa2ff93ffffffff5fff5a4cc5ff4d95ff97ffb35bffffff97954eff74ffff4dff5bff5563ffffffffa15aff4b41ff4dffff455fff79ff, 0x2eff46ff245cff3affffa156ffa0ff48ffb7ffffffff53465cff3dff4869ff35ff9cff5bffadffffb5ffa9ff4effb1ff97ff4fffffffff48d0ff94ff4ecfff87ff56ff43ff97ffffff4ed0ffbeff6aff31ff94ff92ff97ffc040ffffff40ff4453ff5fff94ff46ff5a2effa0ffffff4d5fa3a1ffc7ffffff5fff535cff48ff4fffa2ff9cff66ff56ffff5fa9ffa0ff3aaaffa795ffff959e5dffffffff5a5fb6ffbbffc7ff36ff2affa2ff3fff56ffbfff97ff93ffa7ff45ffa3ff40ff48ffa0ffffffffff5ba547ff4d5dff5affb0ffa2ffffffffa346ff4bff5a5cff2bff47ff22ff32ff95ffbbff3dff3aff3fff56ff4cff485fff45ffffffffffa74553ff, 0xffa96dff5f56ffafffceff5d9aff67ffffff53ffa7ff995ca2ff6bffaec0ff469487ffffffffff874d4ba1ffa7ff5affffffffffa29225ff4d5cffffffff4aff374f94ff6a5aff825fffff4b56ffffa963ff1cff99ffffff6a4cffffffb24eff4cffa2ff40ff94ff30ffa0ff4fffaa5bff1aff85ffff53ff4dffa5ff40ffff4eff4affa1ff6a94ff485affffb2ff94ff30ff5aff4eff5bff3effaa5cffffffff5a4eb2ff3aff4cff46ff48ffa3ff40ffaeff4affaa74ffbaffbcffffffffff41ff953e4cff4dffa2ffa5ff5bffff4432ff1affff2446ff9fff2aff2c5cffffffff4db24cff4fff53ff3e5aff9cff489269ffffffffffff4dff53a1ffa7ff5f30, 0xa2ff74ff3aff98ffa685ffffff39ff5aff4a5bffffff3e5b4eff12ff2eff3aff2fff9bffcfff9cffffffff9a5a4fff4c66ffffffa9ff5aff4e5bff4d56ff46ff82ff6bffff4eff565d6d95ffffffffff99ff67c6ffb65aff22ff1aff47ff79ffceb2ffa2ff4effffff3e63ff5fff4aff67ff5dff53ff4bffffff4a9540ffffffff694dff955aff5bff5d4effffff53ff5f4a66ff20ff47ff44ffffff95ff5dff534ea2ff83ffffffff5f4bff4d9bff74ff83aeffff47ff4eff5aff3eff5bff40ff2a5c30ffffff95ff4ab5ffa9ff4bffa3ff4fff5cff45ffd6ffc6ff99ffff99beffafffa5ff40ffffffffff4d69ff5f79ffa9ff83ff99ffffffa96d955affff, 0xffa1ff9abcff3aff46ff4affd3ff6bff24ffffffffbaad4d4eff32ffdeffc3ff40ff79ffffffffff4e5d53afa2ffc6ffffae9cffffffff8553ff4d69ff67ff6bffd4ffff63ff5aa5ffd6ffa9ff9cff66ff56ffff5a6dffffff5a6d799bffffffff5ad0aeff9c74ff99ffffffffff4c396dff43ff4db7ffffff6dff4dbbffb65affd4ffff63ffb5ffad53ff46ffffa956ff4fff6bff82ff5c83ffffffffff404e3effaaff98ffa6ff5fff5c69ffffffffff535b4eff66ff44b7ff33ff3eff6bffffa2ffaa5cff56ff3aff9bff5affffaac6ffadffa697ffffffffff4e9aff9c3effaaff5fffb9ff5d5bffa1ff6ba9ffffffff40ff4dff4eb75dff5fffff5dff5f, 0xb1ff9eff4eff6d858393ff63ffffff46ff5a69ff6dff56ff4bffff5aff5693ff2eff74ff47ffaeff63ff66ff6affa1ffffff634fff4dff30ff41ff43ff6dffff6d67ffff6355ffa9ff4bffffff4d6d3affbeffffffffa1535dff6340ffffffffff5395a2ff93ffa5ff47ffa9ff4fffa0ffb7ff405dff55ff99ffffff4dff6ac0ffb2ff30ff745a4effffff955dff6a44ffffffc06a46ff20ffff92ff6aff37ff5aff3eff41ff43ff55ff5fff63ff40ff1effff46ff4d2effffffff4d5dff63ff6bff5f2eff20ffceff74ffa6ffb6ffb2ffffff4b5a3effff434e30ff9e5cffffffffbe92ff6d5dff5aff4eff40ffc056ffffff95ff5f5a4a8594ffffff5aff4c, 0x535dff8340ffd6ff45ffb0ff565cff3a5a92ff66ffffffffb24fff55ffa9ffa7ffc0ff68ff53ff56ff4aff9295ffffff4bff4f41ff55ff53ffa0ffffffffa1b2534eff46ff3affafff67ff39ff6b6dffa6ff47ff9bffffffff3e30ffc0ffb4ffa3ff416bff4effffffffff45ff47b939ffa96bff79ff95ffffffffffa75c79ff986affa2ff95ffb1ff4fff31ffa0ff6dffbe53ff415dffadff4affffffffff986a535dff9bff55ff675affffffff5dff5a5cffa9a3ff3dff6aff37ffb1ff555f85ff9affffffffffff40ffb1ffa9415aff4bff4e3effb7ff56ffff4b39ff45ffffffb1b2ff56a1ff9effa26dff6aff99ff6bff5cff5fffff41ff5fff5aff67ff, 0xa7ff56ff46ffd3ff45ff4fff2cffbeffa9ffff53ff5cffaaa2ffabffffb4ff5f9effffa074ffa6ff985dffffffff39ff4d855dff5bff56ffffff5dae79ff9effffffff4695ff795d55ff9cff41ff6dff3fffffff6b95ff4bb0ff99ff45ffff5da2ff12ff28ff3effffffffffa5b285a7ffa2ffffffff5fff374cffbeff40ffff40ff95ff53ff4bff6bff3fff5fff4c2eff2885ffffffff27854bff453eff2a30ffffffb24dff4c18ffffffa3ff40ff4bff67ff5fff3fff4cff3e30ff46ffc6ffb8ff82c0ff5bffffffff6b69a5ffa3ff56ff95ff46ff40ff99ff3e83ffb05cffffffffff4583ff8569ff6755ff68ffa1ff5fffffff4cffb2ffa585ffbeffffff, 0xffff5cff5affffff33ff4f5affffffff374d5a5fffff4d6dffb5b7ffff6939ff2eff79ff9eff56ffffffb44dff4eff6bff53ff6dffb0ff]
private lemma ok0 : checkCert 0x100000000058014000000000000000000000000000 0x20408000a40e8000008100000000000000000000 11063 10 code0 = true := by
  decide +kernel

private def code1 : List ℕ := [0xffffff848fff51ff47ff42ffaeffabffa3ff4dff83ff4954ff5cff38ff66ff4effa041ffffffffff41c75b68ff8fff38ff47ff5cff52ff5dffa0a5ffff4769ffff4c50b8ffffff84ffaaff33ffa0b3ff2fff36ffa3ff9fff38ffb5ffffb5a5ff95ff4dffdfffabff49ff42ffdbffb7ff0bff4cffffffa0ff4c95ffa3ffaa9bffc5ff8fffffffffa04eff5a3eff50ff38ff40ff44ff42ff39ff4669ffffffffaaaba0ff84ff46ffb7ff8f41ffff5bff84ff41ffa5ff4dff50ff6947ff8334ffff9cff95ff90ff8fff69ff50ffffffffaeff4741b4ff9bff4cff4dffc6ffb0ffa0ff9fffb9ff83ffa5ff42ff8f5affffffff41904251ffff8f52ff46ff394a894f, 0x4954aaff50a0ffffffff4c9257ff34ffb5ffffaaff8fb4ffff4451ff47ff69ff26ffffff4cff54ff5a8fff57ff92ffff5b98ff6dff33ff53ff51ff5cff34ffa0ff94ff5dc7ffa1ffffff68ff5aff54ffb5ffa98fff57ff51ff53ffa0ff37ffaeffab90ffffaeffaaffabff3dff5aff54ff9affd4ffddff6dffb5ffffb5ff3d95ff2aff92ff57ffff5c51ffff504cff839b218affffffff425451ffabffa5ffb5ffffae9bffff5c4cffb3ffffb284ff69ff52ffffffaa8aff3aff4cff54ff84c7ffffff9c9acfffffff5b90ffaaff9affa5ffa9ffb58fffffff925cff54ffd2ff95ff9aff3aff8affa8ff90ffabff1bff84ff66ff4effb7ffbaff4cff4dff8fff, 0xff4affa2ff52ff5be2ff50ff57ff66ffffffff41b1ffb8ffa2bdc1ffff5b95ffa8ffffffffffac9effa95ab769ff9f84ffb6ff9c8fffffffffc2ffa2b3ffcfff9bffafb1ff38ff57ff9fffceffffffffb846aaffa2ff9bff1affe0ff3aff4cff35ff3eff49ff38ff5aff94ff9e92ffa6ff4eff5cffffffffffb8a5ff9c5cff5a19ffff44b6ffa8ff34ff4aff3effc3ff50ff42ffa9ff9aff84ff3dffffffc1ff3d84ff94ff3eff9cff92ff9a41ff498f83ffffffbeff49aaffafff5bff95ffabffa9ffaeffff519bffffffc0afff34ff95ff9fffc694ff83ffffffffb8b58fff92ffaeacffffffff5caaff95ff51ffa29bff83ffacffb5ffb8a8ffffffffff34, 0xff3affa2845bff824effffffffff4084bdff3b4e5affa8ff9cffffffff421e3eff84525d8f3dffffffff345d5aff4eff57ff54ffffc2ff5794ff36ffffffa1ff51c392ffa6ffa2ffaaffff52ff5dff50ff9cff96ffaaffff54ff51ff38ff5aff5041ff66ffffff5157ffa49bff69ffffffa19eff92ff9bffb3ffc2ffb2ffbeff50ffa9b795ff4cff9fffffffff4eba9bff42ffb9ff35ffb6ff57ffa4ffffff9bff4ec398ff19ffc5ff69ff49ff9fffffffff9baaffc5ff98c3ff3aff5292ffb0ffa2ffa8ff9eff5082ffa5ff47ffffff42ff3da2ff92ffc3ff47ff34ff4aff41ff9bff4effa8ff33ffffffaaff9bff5da9ffffffffff9e324754ff5aff3eff38, 0xa7ff54348dff46ffadffa2ff82ff84ff535dffffff5494ff929cff52ff69ffffff34ff9c54ff4cff4eff84ff38ffc7ff44ff4dff4aff60ff52ff5affa0ffa1ff8ab747ffffffffff84a4c03bff5bff21ffffff9e5447ffdaffb3ff2effa9ffb7ffedffb6ff69ff38ffa8ffffffff5a8a4effff5aff84ff21ff3bffa454ff9bffa1ff91ffb5ff92ff9aff42ffa8aaff39ff1fffffaaffa7ffa8ffa1ffb5ff46ffa6ff39ff21ff4cff3bffa9ffb1ff38ff1f95ffa2ffffff2d2bff1fff5b52ffffff91ffaf3bff47ffffff4752ff49ff4aff4e5bff38ffa2ffc39cffff41ff44ff42ff46ff13ff1fff91ffffffffa4aaffa284ff8aff41ff3bff3effff8434ffff, 0xffffa4ff445d9bff602fafff4dffffffffff4effaa51375dff27ffffffaaff82ffa0ffb2ff52ff4effa92fffbeffb3ff36ffa6ffffffb2ffb3ffaac3ff4eff98ffffffff51415b90ff38ffff5dffa0a1ffa637ffff44ff4eff4aff53ff49ff52ff94ff38ffa6ff90bbffdfff9affffff4122ff8aff38ff27ffa1ff4effffffff41b35b90ffff3e82ffa9ffa6ffabffc5cdffb5ffffff8a4cff5dffaa9bffa495ff4dff9effffffff46ff22ff9bff51ffb292aaff52ffa1ff38ffa6ff4e83ffffff344eff44ff9bffa1ffff4452ff468da7ffffff4191ff92ffffffff4eff548d41b1ffadff11ff4cff15ff38ff90ff21ff1fff39ff96ff2dff3bffffffffff37, 0x30ffa2ffb2ffa4ff9effffffffff5d46ffb8bb91ffb4ffa0ff5aff9eff96ffb2a1ff36ffffffff954e9cffa8ffffffffa4844e90ff66ffb5ff9affa0ffffff9c9892ff38ffa2ffb282ffffff98ffa8ffb4ff41ff5bceff1aff46ffb2ff92ff38ff4effa2ffa1ffff4cff4e9cffc7ff66ffbaffa0ffac8aff69ffffff5aff4eff8491ff92ffffff42aaff8dff51ff4aff60ff4eff9eff9affd1b1ffb4ff96ff94ffff44ff34ff5bffffa284ffff4266ff2cffffffffa1a48dff845aff39ff51ffffff42ffa2ffad9bff9eff98ffb8ff9affa1525dffffffffaaff94b1ff38ff4e839cffffffaaff4e91ff94ff98ff92ff8dffa4ffb8ffffffffffa18d4e5d38ff, 0x2aff578aff90ff98ff0fffafff89ffffbdff0f8fffa549ff1fff9fffffffff415d89ff68ff83ffb0ffa4ff94ff84ff6947a934ffffff54ffab8dffffffacff4189aaffb4ff84ff96ff90ffa5ffffffff504dff8d345dff2bffb5ff33ffffff415aff50ff95ff82ff49ff57ff52ffa8ff4cffacff44ffb2ffa5ff9cffff44ff54ff5192ffa4ff94ff8affff9283ff9effffa8ff92ff8aaaff98ffffffffff505441b8ff90ff44ff3e8da7ff91ffff91ffaaff92ffb1ff94ff90ffa4ff98ffff50ffaeff91959fffffff8290ff91ff8ab7ffffffffffb141988dff92ff57ffb3ffaaafa05bffffffff9cc4ffa895ffffffc4ad92ff1effb8ffbbffa6ffa0ff5bff, 0xffffffffffff415468b498ff5cff95ff4cffb7ff2eff44ff9fffd5ffb5ffff9894ff83ffa2ff9c8affffffffb8aa8aff9cff39ff84ffffffffaaff988a4dff49ff3930ff8dff35ffff47ffa5ffaaff8aff959effffff5aff39ff959eff9cff3eff44ff42ff8d2cffffffffaaa74d33ffffffff4da7ff6847ff5aff54ff39ffb7ffaf5dbbffffffff4da45dffa3ffb0ff83ffaaff68ff95ffffff5ca789ff69ff8affff89ff8f9cffb7ffffff50ff9e8fff94ffb3ffceff22ff4cff1fffa3ff36ff9cff47ff4effa284b2ffffffffffff54848fa6ff8affabff28ff1e2fffb1ff0fffafff22ff90ffe0ffc7ffadff2aff68ff44ff96ffffff5484ff5a57ffffff, 0xff8f4a57ff1aff98ffffff8a4aadffb0ff96ffffffffff415d89adffa2ff60ff44ff4cff75ff6dffb1ffabff84ff6947ffffff57ff8f4a35ff11ff52ffffffff57a795ff9fff8351ffffffff8aa7ff8f41ff49ff1fffcdff84ff11ff6dff75ff69ffabff94ff27ff90ff57ffffffff8941ff57ff8fffa6a795ffff515dff522ba9ffffff4eaaff96ff90ffa2ffa6ffbaffff959eff22ff4dffc7ffffffff9eaa4aff60ff5cff2aff42ff37ffffb4ff90ff9fff37ff9e5aff1fff5089ffa4ffffff4effa3a7ff8fff1fff2cffd5ffbdffb8ff96ff37ff2affafffffffab41ff37ffaf5aff22ff5cffc1ff57ff42ffff68a28dffffff9fffa79cff9eff94ffa283, 0x92ff66ff54ff5aff2fff52ffffffffd1b6ff47b2ffbba3a7ffffffa14cff5a578d6dffffffffff9c8aff8d2d50ff2cff9fffffffa752ff4cff5c2fffcfff1fff69ff91ff5aff75ff54ff3eff49ffffffff3aff4251ff3537ff4dff39ff49ffc757ffffff4a3aff3eff5dafffff9fffafffa7ff4dffffffffff54aab192ff9affb0ff89ffa6ffffff3c418fff8dff961effa2ff47ffffffffa789ff83ff8d51ff4dff4752ffffffa789ffff9f92ffa2ff68ffddffa6ffafadffff8fffffffff42a789ff8dff84ffffff95ffc5ff8affaaa72dffffa7ff498fd2ffffffffa742ff57b3ffaaffffa7ff848fffa5ff3effadffc3a62bb2ffffff8f4cff54ffc7ffff, 0xff44ffb8ff4aff52ff4cff34ffa4ff9cffa8ff4effa9ffadffbeffaaffaba7ffd3ffffff49a1b7ffb3ffb1c3ffffffffaba3ff5d46ffffff469fff57ff39ff5d95ffa6ff41ffafffa0ffffffff5da246ffa0ffb0ff92ffc2ffaaffafa19184ffffffa060ff5aff9bff22ffffff214654ffffff8453ff54ffaf91ffb4ffa9ff9affffffff5094ff92d2ff4eff919cff38ffa6ffffffb39cffffffff474653ff54ff9fff3aff52ff5a92ffb5ffc1ffb6ffa1ff9bb183ffffffff98a051ff40ff8affc6ff83ff96ffb3ffa1ff5aff34ffffffff66a05a49ffabff52ffbbffff50ff54ff92ff60ff51ffb9ffb3ffa4ff83ff5247ff2bffffffae3eff4effb8ffc2ff, 0x98bbff82ffffffffff8d27a7ff9fff92ff3e5cff47ffffffff92ff68ff9f25ff35ffb7ffa7ffc147ff1dff1fff3bff9bff9554ffff9fffa752ff3affffff41a75746ffffffb4ff51ffc3ff89ff8dff41ff75ffb9a7ff69ffafff91ff1fffab2ba349ffffffabffa3ffaaa7ffc7ffafff98ffadff37ff9fff47ffffffffaaacff9846ff9c91ffb4ff4effa9ff34ffffffff98ffa795ff9cff5dffa3ffa9ffa04e90ffffffa054ff9fffafffa1ff57ff4cffffa19cff94ffb7ffffffff49aaffa1ff3757ff33ffff46ffab9fffd1ff1fffb2ffb5ff5dff4195ff51ff98ffffffaeff98ffa9aaff90ffb2ffa0ff4cff949b8aff96ffffffa1ff51ffffff5451ff5d, 0xff51a7ffb589ffa4ffffffffff924cff542bb2ffa7ffb5ffa1ff47ff98ff52ff578f9cffffffffb1ffaeffa84cff46ffff82a4ffffffffb48a4cff1dffb5ffb0ffa4ffa6ff2eff90ff96ff89a7ff75ff36ffaaff4137ffffffaeffcdffa7a1ffaaff98ffffa1ffaa8affb0ffffffa09091ffb1ffff519bffa6ff4157ffffffffffff3b69b5ffabff5146c5ff36ff54ff50ff5affb2ffa49fffffffffb2ffa1ffaa84ffc3d3ffffffffa6ffa84691b5ff41ff75ffb1ffa7ff578f95ffffffa78dff47ff9fff84ffb5ffffffff9e8447abff9cff69ff95ffffffffffc55affa7a48db2ffa1ffffff89ff8d37ffff8dff84ff68ff2c47ffb1ffa2ffa5ffa4ff9fff, 0x4da1313aff9557ff5d2bffabffffffffff3b98ff83ff578dafffffffff5a2eff8daf8fff05ff9aff90ffabffb0ff33ff47ffb7ffff84ff8affa1ff47ff4effffff8996ff8aff98ff9aff68ff4234ff37ff51ffffff578fff91ff44ff84ff8946ff92ffffffffff608457ff9f91ff92ffaca0ffff69ff92ffa0ff9bff9aff98a4ffffffffff57a7ffaf92ff91ffffffa95aff92ff84ff578f83ffbdff5cff98ff96ff0fffffffff42aeff57a7ff9affafabffffff92a74741aaff52ffffffffb1b0ffa7ff3894ff68ff2bff5cffb6ffaaff4effffff5ca1ffb0ff3b91ffffffff83aeff9f5cff53ff5492ffa6ff96ff90ff98ffffffff375cff4a9fff34ffa0ff, 0xffffff53ff5d47ff33ffb5ff4dff9fffffb5ff9f95ff2effffff37ff475dff95ff4dbbff83ffffffff82ff57379cffa5ff8aff9fff5cff83ff44ff9eff8dff68ff9a4cffffffff3b539cff843affffff9facff41ff8fffb3ff9effbbff98ff5cff54ffffffffff84ffafaeffb3ff8aff4153ffffffff84415347ff36ff90ffffff4190ffa2ff8d4effffa152375dff4cffffff54ffaeff8447ffa1ff8dff94ff92ff9fffff4769ff52ffafa3ffffffa15dff4cff57ff52ff3bff33ff41ff9f9546ffffffff54ff84baff57ff52ff4cff4147ffffffb8a1ffb0ff8ab7ffffffaa47ff92ff959fffffffd5ae83ff8da0ffffffffffffff46]
private lemma ok1 : checkCert 0x2000000048034008000000000000000000000000 0x800000b40c8000000000000000000000000000 4087 9 code1 = true := by
  decide +kernel

private def code2 : List ℕ := [0x48329743ff5affffffffff8fff3c45ff38ffd5ff2fff36ff9aff03ffb9ffa2ffacffffff48ff3656bdff98a9ff80ffff80ff488dff47ffff484dff96ff27ff9b2bff3affffffffff36ae80ff9c4cff54ff45ffffa2a9ffa6ff98ff25ff5affacff95a0495791ffffffa2ffa6ff9affa0ffff9affa4ff4cff4eff5dffff5d5cffb697ff54ffff9affa4ff5cff4cff54ff928fffffffff3ba4ffa640ff9affa5ff91ffffff66a0ff54ff29ff9aff9149ffb3ffffffa4ffa640ff49ff9a8f47ffffffffffff8f9a354097ffffffff9bff9a4dffa74954ffc0ff92ffffffff2eff9abca0ff46a4ff243fffff49ffa0ffff50ff499aff1fff3cff5cff96ff584b8d79, 0xff5cffac96ffffff4654ff9cff43ff96ff4cff8450ffffff9cafff84ff36ff97ffffff9882ff8a54ffffffffabff97541fff36ff8aff585dffffffa256ff45ffa5ffff545dff58ffaa47ff9fff1effdbff99ffffffffff3d4548ff43a9ffcdff46ff39ff58ff97ffffa8ffacff9cff845dffff43ff54ff96ff39ffabff3aff9aff9fff9cd9ff2dffb33b8fffffffff47ffc4ff1fffaead2dff95ff39ffffffffa0ffaeffa8808affa2ff9a8dffff958fff98ffacff82ffffadffa1ff8fff45ff5cff93ffd3ffc7ff47ffabffffffffff1948ff84ff54475dffffffffffabbfa1ff9eff8f8aff8445a9ff96ff80ffffff50ff4cff93ffa2ff548aa0ffffffffac, 0xff2d5cff93ff48408affffffa99bffaaff4dffadffb9ffffffffab9a9bffafffb2ff35ffb957ffffcd2dffa5ff93ff9f80ff96ffffffffa2a480ffb1ff4dff48ffffff80ffa4403fffffa4478dffac97ffffff8aff9b4dff92ff5dff40ffa8ffb0ffaaffffff5cff545d43ffb9ffb3ff3cff69ff5aff90ffacff84ff9fff98ffff8aff8dffffff4c98ffa1ff80ff9aff8affaaff9cabffacff82ff43ffffffff48ff8045cfff53ffbbff43afff25ff90ff9bffffff46ffab2fff4dffbbffa0ff58ff90ff27ff3eff35ffa59f49ff39ff93ff95ffffffffff43a9ff49ff5684ff8dff9247ffa0ffdbff20ff53ff99ff98ff97ff58ffffa99cffa8ff95ff9effaf, 0xffffffffff5da84357ffffffa9ff95ffa5ffa7a4ff58ff2cffbcff5cff4cff54ffffff9affa7a8ffa5b5ff38ff2bffb98fffadff9fffffffffffff579ba443ff54ff58ffb9b590ffffffaf4fff4cffb9ff1fffffffff9bffb23248ffffff32ff9c48ff3c43ff1fff53ffa7ffaaff66ffaeff95ff54ff3a57ff4dff5affffffffffff2a509cff5457ffbaff36ff3bffff954cffc5ff4dff35ff5dffafff51432eff69ff9fffffffb5afff9bff50ffa5ffffff505195ff2aff4dff9fff2effc5ff2dffa7ff54ff5dffffffffffbcafb1ffa78f9cff939affffffff433350ff3bff47ff51ffffff8f4eff50ff514cff2dff5dff2cffffffff3b984fff4dff4cff51, 0x9f4fffffff69b09cff47ff51ffbaff5dffffffff47b1a5ff5dff3dffffffa58fff5dff95ff578affc5ff51ffffffff48ff9b5dac90ffffffffffff4656454bff2dff9bffff3f3dff58ff478fff4fffffffffff48548fb1a5ffc5ffffffff57a1ff9effb1ffa6ffaeffa5ffb0ff4fc6954982ffffffff5a9b4980ff96ffffffffffffaac357ff3fff3dff4f498aff5dff99ff95ffa4ff96ff80a0ffffffffa2bdffaa4fff48ff92ff5dffacff9cffa4ffffffffff3c9c4eff50ff4c4fffffffffffff48a45d4f3dffffffa1ffa4ffa9ff50ff494fa5ff2bffb9ff2eff3fff57ff45ffb582ffa78fff9fffffffa58f99ffffff754980ffc5ff96afffadff93ff8d, 0xffffffffff3d9bff4c3cffa5ff4bff]
private lemma ok2 : checkCert 0x48034100020000000000000000000000 0xb40ca008080000000000000000000000 1295 10 code2 = true := by
  decide +kernel

end G14Leaf_H1_H1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact G14Leaf_H1_H1_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H1_H2.ok0
  · exact G14Leaf_H1_H1_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H1_H2.ok1
  · exact G14Leaf_H1_H1_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H1_H2.ok2
