import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @GusEllerm

namespace G14Leaf_H1_H2_H1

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

private def code0 : List ℕ := [0xffff9982ff4bff46ff48ffb8ff42ffffffffff923b34ffb1ff449affbbff5aff42ff48ffffffffff3bb135ff3d9a4cffc4ff4aff57ffffffffffb5922e94ffa946ffadffffb59679ffffffff5dff4594ffb1ff48ff44ff424fffffff4fff45b54cffb3ff4bff60ff4affa7ff57ffadff96a387ffffff3fa7ff9aff3bffb1ff51ff4aff47ff8fff42ffffffff9e94ff9241ff4cff47ff39ffffff93ff95ffa3ff3f4cff1dff42ffff9551ff09ff14ff39ff27ffff3947ff5cb2ffffffffb1ff955a94ff823dff44ffffff3dff4aff4cff4734a05bff5dff57ffffffffffa092c0ffa7bcff8fffa6ff9bff95ffc5ffb3ffff9298ffbdff5146ffa1ff458da45f54, 0xff93ff3bffffffa7ffa0ff99ff3bff4bff9589ffffffff8f5b35ff31ff4584ffffffffb58f8455ffa3ffffffa1b5ff9587a6ffffff4fa5ff84ff58ff55ff93ff92ffadff87ff959b969fffffff955bffafffffffffffa342aab2ff44ffffff42444fffd2ff30ffd6ffcfff98ffffff4f51ff955bffc0ffc2ff2effa7ff0cffc4ff47ffafff9effffffffff9a95bbabff9fff15ffbeffb8ffd6ff33ff13ff9bffffb199ffbcffd3ffffffffffd295ff41ff9aff5dab9ea9ff98ff47ffffffb19affa9ff994fffa7ffffff5595ffb5ff425b8fffa082ffa5ff26ff96ffffa3ff5b80ff79ff94ffff45ff5affffff3dff51ff4599ff4cff3bff44ffbc9affc4ffb9, 0xff2eff39ff9cff95ffffff4f94ff22ff9aff34ff4aff47ff4bffb4ff58ffa9ff89ffa55bff75ffffffffffbbb59aacff94ff75ffff589cff9bffffffa6ffaaff9c48ff35ff9555ffffff3995ff555bffffff473556ffba91ffffff98ff9affb555ff92ffaaff1bffa6ff94ff31ff39ff5affa7ff99ff95798fffffffffa047ff84a5ff95ffff9551ff33ffff8f4bffb4ff9eff53ffa3ffffffff809a45ff35ff79ffa3ffc5ff95ff42ffff9a94ff53ff9eff444fffffffff45473cff3effafff36ff44ff9aff4b58ffffff8435ff4f52ffff84ff89ff4255ffffffffffa5a04fff55ff99c7ff8fff84ffb5ffb3ff9cff48ff53ff9effa1ff92ff95ff87ffa317, 0x9bff99ff4cffffff91a080ff28ff6055ffff9eff44a3ff4bff8dffffffff3f554cff92ff8dff5dff39ff4bff44ff5379ff56579affb9ffffffff958055ffa9ff46ff4fff79ffffff527987ffadff34ff56ff89ff4cffffff879ca3ffffffff5bff9c1cff4f92ff8a82ff45ffffffffff98ff8a793eff443fff48ffa3ff75ff4aff29ff47ffffffffff84ff8a4f9bff95b1ffffff8affaeffa0ff9b98ff92ff52ff9589ffffa347ffb3ff91ffff84ff89753bffffffffffff82b595ff34ff91ffafff1dffad5bff4642ff7939ff87ffffffffffff4289a333ff48ff4f5545abffffffffff33b1ff4f55b5ff8affaaff98ff99ff2bff1bff31ff89ff4bff93ffa7, 0xffffff983e58ffff5244ff3cffffff585545ff3fff75ffffb18aff933bffffffa9ff444fff5bff55ff9eff8aff5826acff95ffffff5bffa9ff36b5ff91ffafff9bffa1ff92ff9eff93ffa794ffffffa1bcff99ffb1ff8affa7ff92ff939c8fff51ffffffff8faf4fff55ffa3ffffffa695ff89ff4bffb4ff94ffa5ff8dff93ffffff894f9bffabffa3ffa1ff8f5aff1affd4ffffffff95ff8d51a6ffacffffffffffff3bffb5ff563daa4faf89ffa5ffabff5599ffff4f53ff9cffffffffacffa6aaff8f5ba7ffff89a096ffffffffff324c4587ff9cff5dff95ff9bff80ffa0ff4affffff92ff95ffa082ff8fff98ff19ff58ff2bffadffafff35ffb1ff93ff, 0xffffaa84ff9cff98ff5a91ff75ff938fffffffc0ff96ffaa1fffff96a1ff3bff3fff98ffffff8444ff45ffffff9c91ff8aff92ff84ff9bffff411fabff93ff80ffffff9e84ff4cbf55ff56ff8dffff4cff8aff91ff8fffa67957ffffffff9bff9875ff793dff25ff28ff92ff3fff39ff4aff45ff47ff2bff58ffaaffa3ffffff87ff95b1ffa6ff39ff47ff75ff80ff99ff8a4fffffffacffa3ff8ab1ffa655ffffff87a6ffa7ffb1ffaaffabffffffffb1ff93aaffa75892ffb4ffffffffb1ff4f32ffa94cff44ff3effaaff39ff3cff2effa7ff79ffb2ffff4487ffa6ff2bff75ffff9eff44b4ff58ff93ffffffa999ffa6ff92ffabffffff4f4c9eff1bff5a, 0x87ff1dff8d9bffffffff82b555b1ffffffaeff8dff79ff8affbbffa9ff8794ffffffff4c9c9b91ffff84a3ff89ff46ffb8ff82ffffffffff3e798d94ff91ff82a6ffff9492ffffffff4641ffbb91ffa3aaffffa9ff91ffa6ff87ff9cff45ffa3ff99ff8dffaaffb1ff8298ffa1ffffffffff8d52ffb1a5ff9cffa1ff9b94ffa6ff89ffaaffffff51ff55ffa69c82ffffb0a3ff45ff87b2ff9342ffa0ffffff4598ff56ff4fffb7ffa0ffffffa3ffa09184ffffffffffffa751b2ff98ff58a6ffa079ff34ff92ff45ffb38dff53ffa1ffffffb5a687ffffa3ffaa9bff9396ffffb1ff5bffa6ffa7ff94ff8dffa1ffa9ff8aff9cffffa6ff9479ff87ffa5ff96ff, 0xff80ffa49bff41ff30ff31ff46ff58ff47ff9f49ffadffff2193ffa69dffffffa187ff9affa7ffffffffff9598879affb5ff9bffbaffff9a82ffc4ff80ffceffbcffc3ffafffb9ff99ffffffff43ff5aacff9a87ff82a43bff93ffffffa4ff95ff983bff82ff2e9dff47ff50ffffffff9cff9a87ff8aaaffa1ffa0ff98ff945797ffffff41aaffa1ff98ff45ffa6ff9bff95ffffffffae95ff5625ff46ff98ff3cff4cffff4cff494dff80ff4757ff3effffff959b50ff93ffffff4956ff9cff959dffc4ffb9ffffffff58ff4934ffa0a6ffbbff97ff46ff9bff509f915366ffffffff98aeffb591ff79ff9eff94ffff3e8dffff9cffaaff4fff55ffff4c79ff, 0xffffff4155ff79ff91ff87ff8dff3c99ffffffff9d4f41ff47ffffff9147ff41ffab43ff21ff3fff35ffff4155ffa9ffffffff984341a0ffb3ff95ffb4ff82ff1c22ffa6ff8aff52ff4affffffffffa0798a2eff4aff44ff58ff52ff22ff41ffffffff923455ff52ff4447ff4dff4fffffffa9ff9194ff445645ffffff4d87ff9cffa4ff52ffbcff9eff11ff10ff82ffa9ffa0ffafff9bff4bff55ff95ff4fffffff9543ff39ff8dff4dff47ff45ff91ff8256ffffff9d8fff2cff3cff8aff554a4c9a57ffffff92a1ffa5ff99ff50ff84ff9fffffff499245ffff988aff46ffb9ff75ffffffffff95ff9a8a5aff56ff844fffffff8aff95ff4cff32ff4bff48, 0xffa6ff99ff22ff552effff35ffa0ff4552ffffffff9eff9c92ff8256ff8affa6ffa0ff984cffffffff95874fff55ff49ffffffffffa325934784ff4dffffffffffa1afa38dffffb983ff1aff4cff93ffff4f97ff9cff99ff35ff9dff55ff84ff95ffffffffff454741a3ff9dffb5ff95a092ffffff4683ff84ff1aaaff50ff9bffff9eff99ffaaff84ff44ff45ffff45ff9ba0ff4bff93ff944affffffff493fff46ff43ff3bff4736ff34ff50ffffffffff8435ff344356ff32ff551cffacffff8d2eff41ffffff364fffa0ff46ff47ffa9ff3fff9744ff9882a4ffffffffff47a0418dff87ffbbff97ff95ff55ff82ffffff8749ff79ff97ff4144ff4fff56, 0xffe0ffc8ff99ff46ff93ff79ffff8f91ff21ff98ff80ff483effffffffff9cffa047ff2792ff98ff97ff943b4dffacffffff4f9dff8fff47ffa9ff93ffffffaa9241ff13ffadffa5ffc8ff30ff91ffffff8f3eff3bff41ff3d89ff27ffa0ff97ffffff929dff49ff8f829affffff82ff3b4fff97ff91ff43ff49ff8f9558ff50ffffff988aff8dffffffff44ffa0ffa14692ff4aff22ff99ff79ff97ff9860ffffffff91449224ffffa050ff4fff82ffff22ff41ff82ff92ff45ffffffff929bff82254fffa7ffffff3fff4492ff4aff41ff39ff32ffb1ff4549ff93ffb4ff9756ffffffff918affffa092ffdaff2443ffb7ff1aff32ff9dff58ffb1ff97ff17, 0x2effffff3e9fff8979ffffffa6a448ffffff9eff9484958fffffff34ff8f33ff2effffffff9598ff2e4cff343fffbbffaeff48ff40ffffffff3f9f32ff26ff30ff4047ff45ff10ff4b49ffffffffff9a3eff43a333ff3fff49ff8fffcfffb5ffa9ff0cff91ff97ff1cff2eff26ffffff84a3ff9fffa0ff97ffa9ff91ff89ff8f32ffffffffa0a492ff3e22ff9bff4cff12ff8affffffffff309f8a98ffffff9aff89aba0ff20ffc3ff21ff1cffd0ffa3ffa5ffc0ffb0ffa6ff43ffb2ff94ffaeff99ffa479ffffb2ff9eff94ff98ffa0ffa4ffff8a43ffb4ffaeffbeffa6ff9affffff363f49ffb09560ff82ffffffffa3a0ff8392ff82ffffffa089ff8fff82, 0x913389ff9affffff9d92ff8983ffafffa9ff97ff8affffffffffa08affbaffaaabffbd98ff95ff93ff99ff94ff9affb2ffa47955ff75ffffffff919549533bffffff984cff99ff95ff84ffa4ff94ffb4ff83ff9bffa5ff92ff47ff87ff568f9f60ffffffff949bff414fffffffff2bff3f4fff338aff41ff97ff2effbcffa6ff99ffa3ffffffff474fff959484ffffff33a389ffffffff89ff989bffa6ff2b4fffff8a80ff52ff41ffffff334fff97959d3bff48ffffff41ff3492ff80ff4fffffff4047ff3fff92ff2e84ff1cff98a4ff79ff91ffffffff899aff9dff9bff2bff75ff973eff4cff34ffffffff9e40a4ff94ff84ffacff8a41ff10ff52ff91ff, 0x5392ffc487ffffff5d47ff57ffa3ff33ffc1ffa1ff56ffffffaa55ff4bff57ffffffff55ffafff323b3dffa5ff5b5dffa1ff11ff9bffff49568fffffffff558faaff9b95ffffff56ff95ffb1bbffb292ffffff4eff4aff57aaffb3ff5bff26ffa1ff34a0ffbcff8784a4ffffffffff83ff849d47ff4d55ff79ff8affffff3eff3f5595ffff91ff8a53ff56ff87ffffffff8495ff9244ffffff365547ffafffb2ff39ff9bff3fff4bff4dffffff3fff9aff958aff9879ff5cffff9256ffff9587ffa1ffff8aff91ff9bff56ff875349ffff4cff89ffa4ffffffa395ff9d49ff9eff5cff2fff47ff83ff99ff92ffff92ff95ffaaff6aff9bffffffffff92a39dff, 0x5b98ff44ff3fff4cff99ffffff9d9e848f95ffb9ffff4bff51ffffffffff35ff4a5b41ff8fff579eff984cff1aff27ff4eff47ffffffffff3f49ff47a0ff8fff34ff999a30ffff3b5dffffffffaf5dff49a0ffffb1ff499dff3fff98ff8fff26ff32ffd2ff9effb9ffa5ffffa3ff4cff5dff955b92ffffff4755ffffffffa08da3ff6affaaffffff47ffaa92ff8f55ff27ff4dffffffff44a092ff9effa9ff94ff8fff4357ffff4351ffff47ffaa5341ff12ffa1ff9bff22ffffa3ff53ff4956ff2e83ffffffffff3b9a9753ffff95ff53ff30ff51ff49ff4e4cff46ffffffffb78dff53ffa597ffa7ffaa98ffadff26ffffffffabff975d43ff49ff51ff95ff, 0xffffbc92ff9dff49ff9eff5698ffffff56ff5dff8792ff47ff91ff9bff4bff93ff5594ffffbcb4ff4a8fffffff98a6ff9bffb0ff9eff40ff3fff4cff84ffff4cff8455ff11ff75ff36ff99ff79ff89ffffffff4143ff9297ff89ffaeffa9ff555dff8dffa3ffffffffffff948a98abff84ffa1a7ff87ffff8751ff46ff9bff5549ff35ffff91ff94ff98ff49ff4aff92ff46ff4cffff9b8dffb4ffffffffa191ff9843ff49ffa9ffa7ff99ff4c87ffffffffa194ff464aff41ff9eff32ff55ffc5ff56ffffa3ffa1ff9effb292ffc28457ffffaaff9eff94ff6affb2ff4effa0ff93ffb1ff3effffffff4e53ff3e98ff91ff9b8affa6ffa1ffb4ff899dffffff, 0xff5bffff988dffb549abff22ff93ffff5bff55ffffff4487ffff4941ffb5ffff4456ff3fff25ffc0ffacff4bffff4132ff4dff55ffaaff3b92ffb4ff2eff79ff8affffff4934ffbdff31ff3bff4aff3cff58ff4bff41ff32ff7553ffb3ffffff87acffa3ff8dffa0ff5bff93ff9eff83ffa9ff10ff4aff924c57ffffffffb0a392ff91ff56ffffffff5692b0ff98ffa5ffb2ffa1ff9effb4ff4cffb88dffa9ff79ffffffffb1a1ff9eacff98ff9b8affa69dffffffffff8a555dff923bff4cff79ff99ff3489ffffffff3e554cff92ff99ff83ff47ff27ffb5ff22ffffff794b57ffb2ff9bff87ffffffffff403e3b925dffff57ff9956ffffffa9ffa74cff5d, 0x9dff89ff79ffadff97ff95ff9bff75ff4bff4dff93ffffffff27ff17ff9845ff95ff8f3bff3fff4fff36ff44ff50ffffff8f9eff9499ff9655ffff89ff4fff955bffffffff919549ff2eff3fff46ffffafff9b4fff17ff40ff1effadff31ff93ffffff9b9483ffb8ffaaff99ff96ffffff94ff974f87ff4b539fffffffffff5749ffa3ffafff5a94ff82ff9dff97ff998dffff558fffaaff9cff4fff5bff53a45cffff4cff87ff4eff56ff8affffff92ff8aff87ff4443ff40ff14ff41ff32ff6affaaff29ffffff3dff3292ff8affa0ff9effad53ff2bff28ff75ff99ff83ffffff3effb88affa3ff9955ffff9bff87ff92ff83ff55ff36ff4eff75ffa3ffa9, 0x47ff559dffa3ff95ff5bffa7ffffffff429bff41a9ffafff5bffffffff9bff4fff55acffb5ffe4ff14ffafffb3ff46ffbbff39ff3344ffb2ffff555bffa7ff26ff95ff40ffffd3ff4641ff1e9d8fff4dff9684ffffff2f42ff3bff45ff43ff448da45dffffffffff87ff91a657ff43abffa5ffff3355ff50ffff91c7ff93ff40ff51ffffff43ff4957ff51a7ffffff875799ff5bffffa730ffb7ff44ff97ff96ff9dff8fffff97ff87ffffffff419dff9740ff3c4fffa1ffa3ffa7ff20ff99ff50ffb8ff8d5affffff9e9cffff42ff49ff43ff46ff9bffb5ffff9791ff30ff408affb8ffffffff3943ff41abff9187ff44ff93ff99ff9653ffffffff964f87ff, 0xff84ffa0ff2fffaaff9fffff41ff9d91ff96ff99ffa4ff9353955bffffff91ff3bff9dff2bffa3ff43ffff945bff40ff51ffff3dffa58784ff97ffffffff529442ff48ff40ffb0ff84ff22ffa0ffa3ffff5b26ffb4ff58ff27ff33ff345affffff985545ffffffff9d98ffa18aff91ffffffff40439787ff45ff93ffffaeff435753ff4fffffff8496ff97ffa0ffb3ff8aff45ff55ff4fffff9636ff8f44ffffff44ff8da0ff5aff32ffff87b5ffff4fff5aff8d9dff36ffaaff89ffffff414effafff87ff40ffa7ff53ff97ff36ff1fffa3ff8dff9496ffffffff87a796ff9d34ffbcffffffff8753ff4dff47ff8d34ffacff4eff3657ffff478f9affffffff, 0x50ff44ff53ffff50ff974fffffffffff944aff4f84ff5aff44ff53ff97ffa3a525ff99ffffffabffa0ff4f89ff83ff99ffa3ff50ff4eff40ff44ffa4ff51ff82ff97ff9375ffff4a55ffad9fffffffaaff91ff9f84ffffffff82a4ff94848fff89ff51ff8dffa7ffffffffffaa8f9dffa0ff43ff2fff57ffc1ff40ffa3ff2284ff82ff91ffffffff9cff94848f30ffadff8d41ffffff84ffa096ff9aff94ffa4ff4fff35ff82ffffffffff559da4848fffff8f8dffb4ffad44ffff4fff8f50ff97ff8affff4fff8fff94ff8affadffc7ff91ff97ff8dffffffff9d2fff974251ffa0ffffffffb18f41ff3dff49ff4f50ff9f5affffffffff3150a5ff4197ff4f, 0xadff51ff939fffffff8aff4142ff2fff34ff20ff49ffa6ffff9791ff58ff1dffadffbbff96ffff9484ff93ffa0ff9fff48ff9bff9995ffff84a453ffff8dff96ffffffff4f50ff41ff3dff55ff3089ffffffaf41ff9c8fff75ff97ffabff91ff8d99ff34ff94ffffffa7ffa589ff9dff8dff4bffa3ffffa3ff404fffaeff91ff97ffadff51ffffffffff8dabff3d3441ff40ff4f50ffffffff49ff2641ac47ff55ff2effa0ff525affffffff9d4f8aff91ff9c53ff57ffffffffffff4ba9c19dffffff9d999effccffabffbbffa7ff97ffffaa9aff93ffffff4a939cff43ff2e8fffa3ffa0ff53ffff4f94ffb4ff51ffadff98ff96ffff9dffa38da4ffff51ff, 0xffffad87ff89ffbaff79ff41ff84ffa447ff93ff9bffffffffff8a3b87ff3f4950ffffffffff9f3f89794dffffffff98ff89a0d3ff8fffff8f94ff91ffbfff14ff96ffffff9dff8fff988aff99ff96ff94ff1fff91ff4bff2eacff93ffaaffb0ffaeff51ffffffff91aaff983fffffffff3383ff9842ff4cff4847ff14ffffffffff98424d4cff83ff49ff2bff2eff20ff52ff30ff34ff9bff8f3b9fffffffffffb19d418fffa3ff79ff9bffa0ff98ff96ff94ff4da4ffffff424fff8fff359555ffffffff4d4f97ff9bffffff51b0ff98ffa7ff9b87ffffff9dd3ffaa83ffa0ff93ffffffffff45af8aff87ff3fff974fff91ffffff9d8431ff4bff20ffbaff, 0xffffff2cff4466ff39ffffffff453ca8ff99ffddffc9ffbeff96ff9bff56ff4cff66ff33ff0cff5bff9fffb4ff4aff5dff444bffffffff4b58bcff4cff56ffa6ff9bdaff34ffffffffffa9ff5dbccea8ff9fff79ff55ffffffff3b4caf92ff39ff5bff7598ffff92ff999c898fffffffffffff9e5634a4ff49ff9bff3eff28ff4492ff58ff5dff47ff38ff39ff5bff4aff52ffffff4cff4566ff39ff5dff52ff95ff5bff4b8fff5182ffffffffffa93b5affa0abffffffff3cb1bdff5affff5a75ff33ff9fffabffb8ff26ff49ff5bff2aff5dff958fff51ff398a5f9a4fffffffffffa395ff98424fffffffffff42a62c4f3bffa7ff33ff20ff4bffff2040ff, 0xff9effaaff9cffff55ff52ff5a89ffa2ff37ffffffffac4e44ff89ff9cff9496ffbcffff40ff948fffa4ff575d6affffffffae95a9ff98ffa3ffffff58ff413eff5affbaff44ff1bffffff2c5645ff0cffa6ff2bffff66ff51ff5aff4595ffff4a39ff5349ff99ffffffff955aff45a9ff44ff4cffa1ff47ff79ff98ffffffff44b13b92ff53ff39ffffff664cb4a4ffffffffa4a1b5ffcaffb3ffaaff3eff95ffb7ff53ff9bff1bffffa1ff5639ff47ff9cffac96ffffffff389551ff66ff45ff4bff9bffffffff4bff3cacaaff34ff44ff5dff47ff9cffa0ffa5ff95ffffaa9bffb796ff4aff4cff9889ffffffff4c9566ff39ff45ff5dffff3b4bff9cff98, 0x9dff24aeff8fff4bff2fff40ff51ffa54cffffffabff98ff9dff9bff50ffa9ff89ff95ff41ff10ffa1ff69ff408aff51ffa5b4ffffffffffb4ffa995ff9bb2ffabff1fff47ff83ffa18affc5ffa3ff99ffffff97aea5ff96ffffff508aff9689ff9dff8f3cffffffffff9ba9ff8aaeffa5ff53ff3bff55ff4dff96ff4bff8f3fff5894ffff50a4ffffff5aff4941ff44ff4affff3eff5a50ff17ff4dff47ff98ffffff3eff5aff4d50ff32ff39ff36ff37ffa2ff9effabff97ff98ffacffa0ff9cff75ff4bff22ff51ff4e8affa4ff57ffffffff3d99ff94ff444bff89ff9cff8aff958f5bffffff4b44ff94ffffffffff9bacae9787ffbfffa6ff4dffb8ffa3, 0xff49abff4dffa0ff98ffffffff979875ff45ffa1ff95ffb5ff35ff4bff5d8fffff94ffac9d5aff43ffffffff344b5affa0ffffffffff4a9c35ff9ea1ffc2ffacffcfff4dff97ff98ffffb7ff3455ffff4495ffff9cff9e9d4cff1a578affffffa5ffa9ff4c5affff4cff9b95ff39ff36ff52ff4aff3cff9fffa3ffffffff9cb2b199ffc8ff45ff98ffffffb1b5ffbcff98ff2cff3aff3eff92ff87ff99ff44ff5dff34ffff799cff3c8fffffffff50ffaab5ff9869ff5dff9c9dff498966ffffffffffa1c0ff3b8aff97ff9640ff8fff99ff26ff3fff57ffff8fff8a38ffffffabff3fff4eff3b57ff47ff41ff69ff9dffffffffff453857ffab8aff95ff89ff, 0xff9cffffff34a699558f83ff79ffffffffffff53509c95ffacff94ff98ffbdff34ff4dffa3ffa1ffa5abffffa9ff3349ff99ffff50ffa5c0ff47ffffffffff3c4dff953b97ff94ff49ffffff3b3ca3ff27ffff97ff95a9ffbb5affffff95ff50b4ff49ff5affffff3dff3f5aa9ff83ff2cff9256ffff4c8fff4bff79ff35ffffffffac4c8fffffffffff3f945aff4ca9ff2595ffd7ff98ff92ff1aff3bffa3ff79ffffffa14c4d57ffffffff36ffa43dff473bffff9b50ffffff5a298fffa2ff575d87ffffffff9eff9b53b4ff94ff9cff98ff87ff95ff4dff45ff8fff9dffffffffffbcb1af9bff97ff83ff95ff9eff4cffacffffff50ffb594ff3cff4cffac, 0x80ff8744ffffff9d894dff1f58ffffffff9d443eff94ff9cff4bff5affff44ff5a89ffc5ffaaffc8ff58ff98ffabff96ff9eff0cffa4ffffff899b87ffffff94408fffff8f4550ffffff3eff3d50525dffffffffffff97bcb1ff57ff9d4c55ff45ff95ff5dffff49ff57ff95ffaaff58ff97ff2cff3eff47ffffffffafb15dff558fffffff8fff9c3cff521affbdff75ff98ff3dffffffffff55574cff9cff1effb8ff3cffc7ffa4b1ffacffff4752ff49ff53ffff9795ff3fff9fff40ff753bff9d92ffffa5ffaaff9dffffffaa9dff5aff9bffa43bff45ffc1ff35ff52ffcaffff9bffaa57ffccffffffa69dff45ffabffffff34b5ff4cff57ff94ff92ff9d, 0xffff9282ff52ff98ffacffabffa4ff94ffffffffff50993d4bff9cff8aff958fffffffffb450ff9d89ff87ffffffff4749ff50ff9594ff4cff4dff3effbbff98ff3cffffff9dff4c5089ffaaff75ff55ff97aeff96ffa0ffffff9bff4a50ff96a5ffffff95ff9bff50aeff34ff1fff45ff22ff4eff9effa0ff75ffb5ff4cff4dff55ffacffffffa194ffac9dffff9b98ff97ffffffffb1ffa9ff95ffac3cff34ff4cff9fff9d988f8a5aff43ffffffb587ff89ff8fffffffff96ff8a343eff53ff87ff475affaeffffffacff9c8fff96ff33ffa3ffbbffa8ffa5ff95ff1affb2ffb5ffaeff1eff2bff5bff36ff9dffffffffffb1368f92ffa0ff45ffabff96ff, 0xffffff9cff42ffa5b15bff5dffaeff22ff6684ff8aff2bff41ff38ffa6ff92ff9bffa4ff87ffffff38aeff98ff5bff0cff17ff58ffc2ff34ff14ff5dff31ff9eff80ffa6ffbfff56ff35ff9bffcfffa4ffffff5ab58fff55ff75ff99a9ffa1ffffffff4549ff8fa9ff8aff53ff84ff92ff5582ff48ffffffffffffb494ffae3eab84ffa4ffc5ffbeffa2ffaaff1affa8ff0cffb3ff9bffa6ff98ff80a3ff89ff96ffffff8996ffa4ff94ffa9a0ffffff5affa041ffa9ff5bff48ff2bff92ff4cffffaeff5affa98aff53ff99ffb5ffa1ff55ff35ffa4ff8f795f95ffffffae50ffffffff9cff47ff444eff50a0ff99ffff994cff51ff9effbc89ffa2ff97ff92, 0xffffff9dff942aff5584ff4542ff3aff22ff43ff485d40ffffff5387ff8fff84ff3fffffffffa897945aff48ff89ffffffffff509e94ff9c84ff82ff98ff42ffb8ffa2ffb2ff32ff92ff97ff5356ffa0ffffff2aff4187ff9bff82ff92ff5dff993dff7952ffffffffff5056ff57849bff8fff41ff8aff3dffa6ffffff8f5aff9bffaaff98ffa1ff9dff3bff48ff8aff3dff58ffa6ffa0ff3ea9ff45ff89ff7949ffffff43ffaa82ff5dffabffc7ffa5ff97ffa0ff3eff5affa8ff9effffff9bff9dff5056ff42ffbeffa5ffc3ff49ff5dff55ff3eff92ffc594ff1affa1ff58ff98ffffff5dffa033ff58ff56ff92ff98ffccff49ff4289ffa2ffa6a366ffff, 0xff8a509445ffa0ffff9492ff9eff32ff8f36ffffffff5a9787ffff5084ff43ff82ffa0ffa3ff92a45d69ffffff3eff8aff8fff5855ff87ff69ffa1ffffff4c5aff57ffa4ffa1ffb2ff55ff56ff8f97ffff8fa6ff89ffffffb4ff849bffb1ffa1ff3eff58ffa6ffffffb4abff9b89ffa4ffffffb1848fff3dffaeff539dffff89a0ffffffffffa1ff55ff9e9dff94848fffff9dff9889ff87ffff8797ff92ffffb5ff98ff9eff8affffff9b50ff55ff8fff8a94ffb8ffd4ff45ffaeffa1ff92ff3effa5ff17ffa6ff87ffff98ff8aff41ff8fff55ff8097ffff89795aff46ffffff82ff5aff9b50ff92ff3effff5aa6ffb8ff98ff45ffffffff87a4503dff26ff, 0xffffffffa3ff4c51429dffaeffccffa6ffb489ffb8ffa4ffffffa19d8fffffff5042ff5187ffff94ff9897ffffffff979d41ffa1ff8fff2fff50ff3eff498affffffff82523effffffff4950b1ff9dff3994ff2fff58ff4cff1aff97ff98ff4eff80ffff50ffaaff98ff9cffaeffffff5a5094ff1effa5ffffffae9dff4c82ffbfffffff944097ff928affa6ffffffabffa0ff9fff92ffb5ff98ffaeff9e9dffbfff5089ffffffff94ff9d9eff25ffffffff3fb1a5a984ff98ff96ff4effa6ff998f5bff43ffffffffffa338ff5284ff829dffa6ffb1ffff84ff37ff5bff52ff40ffffffff40ff52ff4294ff5b84ff45ff5a50ff962bff8aff4effa0ffffffff, 0x89ffff948fffb8ff50ff97ffa5ff53ffffffff97aeffa5ff98ffccff45ff4994ff4cff40ff8fff84ff9687ffffff3cff40ff41a8ff50ff38ff2cffc7ff3effff97ff4098ff45ffa5ff53ffb0ffffff45b5ff49ff4194ff488a5affffffffffa3ff9d3b2b3eff44ff8fffffa3ff42ff4536ff96ffa0ff53ffffff848fa4ffffffff87b537575dff4affffff36ff578aff84ffa9ffffff42ff5aff99ffa4a5ff5794ff96ffa6ffa3ffa0ffff96ff5089ff9dffffffffb13cff2affc75aff99ffa0ffa3ffa6ff89ffffff4289ff8aff40ff99ffc3ff29ffaaff39ffa4ff82ffb7ff97ff3e51415bffffffffff4250c3ff3fff55ff9dff4aff41ffa194ffb7ffa0ff, 0xffb58fff795866ffffffff55abff96ff5aff52ff5bff4aff75ffa5ff49ffffffff6655b58fffff96a3ff47ffae84ffff45ffa4ff4aff96ffa9ff8fff5affb2ff9bffab87ffffff559b8affffffffa5ff92ff9c49ff55ffffffac9896ff4a89ff9bffb5ffa4a0ffffffffff42989992ff8fff5bffafff9b82ffffffffa492ffa5ff5aff96ff36ff3eff4c87ff8affffffff9689ff8fd5ff99ffa5ffb555ffab795fffffffffffabff978affaaffa1ffc7ff9eff9bffa6ff8fff79b5ff99ff82ffff8749ffb7ff9d57ffffff899dff49ff94ff98ff3eff97ffa1ffaaff82ffff4c87ff43ffc3ff9951ff96ffa4ffa5ffa3ff53ffffffffaeff55ffa341ff99ffa0, 0xa0ffffffffffa494ff9d8fff994aff8aff48ffb8ff97ff923455ffffffffffff52424d9787ff8aff50ff75ff49ffa6ffa0ff84ff9dffb453ffffff98a9ffffff3442ff9d92ffc8ffafffb5ff3fffd5ff28ffaeff1aff9cffbcff9eff9bffffffff4734ff4224ffb3ff45ff99ff5094ff4bffffffbf9269ff3aff39ffa1ff49ff80ff79ffffffffff929d4cff84ff9c55ffa389ffffffffffa3a4bf82ff9e97ffffb487ffffffff42ff97ff9d3792ffacff82ff52ff49ff875356ffffffff9c55ffb5ff9dff37ff523bff49ffffffff5aff929d3bffbfffcaff3aff52ff49ff9bff9989ffd5ffccffa6ffa9ffacff94ffffff97ff50ff494d87ffff94ff9dff92, 0xffff698fff97ff21ff34ffb0ff2fff31ff96ffffffa99689ffffffff343e69ffb8ff56ff47ff4affff4bff698fff50ffb5ff97ffffff4cffaeff6a98ff8f8aff53ffff98ff6994ffff44929dffffffffc696ffaeff4cff44ff99ff9c89ffffff49b1ff899275ffffffa5974dff795bffffffff4d97ff9dff555aff51ffffffb1b59bffbeff45ffffff519d89ffc5ffa6ffb8ffa3ff99ff82ff96ffffffff9894ff50ff964587ffa4ff75ffffffff3e5a558f5cff35ffffff9d89ff34ff99ff9bff80ff42ff94ffff9d8fffa6ffa4ffff9787ffffffff84ff33ff35ff3bff8aff9eff4c8fffffff924742ffbbff1bffabff97ff3f40ff4dff26ffffffa34248ff, 0x57ff95ffafff8affa79cff93ffffffff56495affa7ff79ff4bff8dff5bffafff55948fffffff4cff49ff5bffffffffb1ff47c0ff93bcffa1a0ffa8ff568dffa9ff80ffffffffff45ff9456ff57ff66ff51ff3bff82ffb0ffa3ff47ffa5a94987ff75ff53ff55a45f9affb94affacffffffff984d4cff94ff3cff45ffff9dffa584ff52ffbeff75ffbaffc5ffa6ffaaff79ffa3ff99ff96ffffff9d4cff99ff96ff40ff79ff3c89ffffffff53944587ff4bffff9750ffa4ffffffff3e94378fffffffa5afff4dff4cff50ffffff92519dff80ff9eff45ffffff50ff9d4cffb4ff3cff4aff9eff9bff3f89ffff9d8fff52ffa4ffffffff96974dffa9ffbd8769ff, 0xffff8d47ff9bffaaff91ff9cff53ffff3d79ff2dffccffadff1dff9fff44ff99ff75ff55ff82ff52ffa23bffffffff5aaaff8a95ffffff45ff9eff93ff25ff75ffff9b8dffa2ff212cff82ffffffffff8a9c45ffa0bcff94ff5aff9bff3aff4ca1ffffaaabffff9c4791ff4bffffffffa1ffb7aeff66ff1aff478da3ffffffffbca0ff958dffa9ff8779ffff95ff9cff8a5557ff89ffffffff95ff56a966ffffffff3b58ffaaffb544ffbbff9eff3cff4bff66ffa7ff8affff55ff56a9ffbaffa6ff9fff9bff6affffffff39913dff4cff8aff4bffc5ff8d87bcffffffff56ffb1ff55a9ff9bffafff8dff58bcffc8b4ffffffb3ff99ffb545ff4bff79ff66ff, 0x53ff9d8affa3ffffffff4c9dff8fb4ffbcffa0ff9c895566ffffffff958f4cffa0ffa9ff93ffd0ff27ff4bff58ff94ffa7ffff3c87ffffff87ff8f49ff4b69ff40ff3dff89ffffffffa439ff93ffa0ff30ff94ff4bffa1ff3e8dff8751ffff3d4effa5ffffff49ff578753ffffffff80ff9594ff9c9dffabffffffff5791ffa3ffaa83ff95ffffffaaa48fffa5ff9cffffffaa8fff9d8999ffffffffff5141ffa59d89ff94ffff9dff9cff958fffa8ff4dffaba7ffffff8da4ff44a0ffffff404e535bff456affffffff3e4c95ff94ff41ff53ffa7ffffffffff9b945aaeffa0ff9c8affff9182ffa3ffffffb4ffa195ff4cffa0ff9bffceff9eff478dff55ff, 0x354cffffff9143ff4945ff9effaaff47ffadff4bffa3ff52ff9dff99ffffffff9145ffaeffa74383a9ff4dffffffffff318da4ff95ffaeff9c4cffa7ff41ff1dff99ff4d97ffffffffbcc0ffa4a1ff50ff97ff79ff47ffffff4cffa1798affaeffb3ffaaff91ff9ca0ffffffffffff945aff913d87ff95ff5249ffa0ff89ff4bffffff493d60ff83ff10ffa3ff43ff9769ffffffff3b9c9dff97ffa4ffff9750ffb4ff9fff3effffffff99a49787ff5aff49ffffffff504397ff94ff9cffb0ff14ffbcff5a8aff4bffa053ffffffa4ff8fff43ff47ffd4ffc8ff3856ff57ffffff354cff5affb0ffff4ca0ff3eff9fff40ff9bffff9594ff83ffc8ffbbff3dff, 0xffa5ff0aff93ff4cffc8ff9eff18ff8fb4ff56ffffff568dff87ffa9ff75ff41ffff56ff57ff75ff8dff97ffffffaf8d5bff9fff4b8fffadffa5bcffff95ff47ffa1ffa3ff79ffa9ff5bff9effffa8ffb1ff8dff47ff83ff58ff93ff91ff79ff9f9dffbcffffffa1ff8aff872bff5857ffffff57ff5b5aff87ff91ff43ff49ff39ff3e8f94ffffffffff79ff3db5ff95a9ff9787ff75ffadff39ff9dff5bff53ffa5ffffaa93ffa0ffffffffd6c0ff93bcff9effffafff9397ffb0ff40ff14ffa8ff4eff56ffb3ff8fffa2ff87ffa5ff9dff948da460ffffff378dff9dff8affaaff87ffafffffffffae9cff94bfff93ff9e91ff4bff99ffffffffff918aff95, 0xffccff5bffa9ff5aff9eff8a91ff99ffffff4491ff55ff52ff58ff8aff5bffb4ffa682ff938f5fffffff474eff51ffffffff89a734ff2cff4cff51ff99ff82ff9effa9ff949dff35ff44ff3fffabff97ffffffbc4cffffffffb399ffa730ffbfff959cffbaff44ffb4ff948fffffff9dff95a7ff99a4ffffffff9449ff5387ff47ffffffffffae95948a9dff9fff56ff3fffffffff47ff5094ff95aeff34ff3cffb7ffa5ffb4abff97ffffb4ff2fff94ff2aff3eff348fffffffff3da9ff9787ff55ff5bff80ffa0ffa5a45aff39ffffffa095ffa1ffc0ff69ff53ffbeff2bff58ff9bffff8f87ffadff83ff89ff18ffa3ffe0ff93ffc2ffffff448dff87ff1a, 0xff8fff899e60ff456affff79ff5bff56ff6affffffffff42bbaeffb5ffa691ff79ffffff5aa5ff84ff53ff91ff87ff3dff99ff9bffd0ff52ff5594ffffff5a94ff9c8a3eff9effffffffae9cff8491ff79ff9eff8aaaffffffff91bbffa349ffb1a1ffff4cff8aff94ffffa0ff84ffabffaaa3ff80ff53ffffffffff6a45ffaaff491fff37ff8a2cffff84ffa6abffcaff75ffff44ff87ff82ff8affa6a191ffffffa6ff8a94ffa1ff4cffb4ffa0ffaaff9c79ffb1ffff8aff845557ff93ffffffffa6a3a1ff5bff79a4ffffff60ff66ffbeff45ff5aff42ff3dff58ff9cffa9ffffb5ff5687ff6aff75ff39ffa594ff8affff94ffffffa1a2ff9cff38ffab84, 0xa0ff46ff9effffffff3d9460ff5aff558aff995366ffffffffffa594848fff2cffa4ffd5ff9dffa9ff41ff80ff3cffb4ff43ff50ffff9d89ff3aff58ff40ff9effa0ffffffffaa84ff53ffab9fff97ffa7ff93ff8dff99ffff8da4ffffffff55ffa49dff9184ff9c8f4effffffff4189ff9fff55ff2dff50ff82ffb7ff93ff979dff8d51ffffffffa9ff94ff373c84ffffffffff94373c848fffc7ffb4ff51ffff42ffa4ff8f8dff9357ffffffff49ff5bae94ffffffff499153ff5b9fff44ff4effffaa37ff69ff3dff43ffa7ffff5793ffa5ffff51ff57a4ffffff94578fffb8ffffffa057ffa5ff518dffff9487ffbeff40ff89ffffffff574ca4ffabffa1, 0xffff9c4cff46ff9eff8affb7ff41ff94ff2aff42ffffffffa19484ff4cffffffffa1ffa99cffa3ff44ffa6ffa0bfff9effa8ffff94ff9cff9e8fff9bffffff8f9c2affa291ffff9eff8aff449743ff99ffffffff4691ff5245ff4cffa4ffa9ffa3ffaaff5affa079ffffffffffabff9eca34ff5284ffff4cff3a8affa6ff8dffffffffffa99c84ff5a9187ffff849bff41ffff84ffaaa0ff60ffffff91ff38ff848f4649ffffffff254cff3f5aff5669ff89ffffffff9443ffffffaeff4250ff4cffabff8fffaa57ff30ff9f84ffffffff97ff943b5aff458aff3effa6ff8955ff3dffffffffff9c43ab97ff4cffa4ff49ffffffffaa3aff529184ff93ff55ff, 0xa6ffa4ffffffff94ff4984c78f34ff51ff99ffffff41ffa2ffaa9dff3fff49ffa4a0ff82ffffffff3a50ff4eff8fff36ff41ff948aff91ffabffa4975bffffffff97ff49945aff8fff8258ff46ffffff57a0ff94ffa2ffe2ffc5ff99ffabff3eff33ff56ff40ff51ffff49ff91ff3bff8fff513dffa5ffffff8fff9357ff51ff3dff3e46ffff3fff5bff57ffffff94ffa55b8fff27ffb0ffff8fff513eff93ff2cffa1ffffa2a0ff9b8dffffff51ff9194ffa5ff9787ffffffff9faa9e89ffffffffff57a99dff2effd4ff46ff974cffffffffff57aeffb39dffa15aff53ffffff4614ff383effa5ff6994ffff469effc8ffffff53ff5794b0ff4effaa8a60ff, 0xff5dffa4ff98ff80ff96ff84ff56ffffffffffae5084ff4cffa4ffb4ffaaff92ffc3ff55ff3b66ffffae5cff96ff93ffa0ff29ff51ff9857ffa543a3ffffffff5091ff98ffaeffb2ffa957ffffffff3a38ffa7ae5aff2eff40ff48ffffffffff9a8aff42ff96ffa0ff93ff5c5aff98578dff3effaaff89ffff899fff44ff35ffa5ffffffffffa9ff9a50988affffffff3a4641ffa0ff4cff49ff56ffa48dffffff3eff503fff57ffff408fff99ff98ffa0ffa3ffaeffa455ff3566ff4e79ffffffffff41948a49ff37ffa4ff91ff4cff87ffa9ff8fff3fffff53ff5597ffffffffffa53f848fff9dffffffff5094ffaaffa3ff89a7ff91ffffab9fff35ffbfff, 0x5aff75ff41ff98ffc4ffffff98abaeffa0a65f91ff8dffffff96ffa1ffaeff82ff2957ff9fffabffff37ff91ffffff38ff5cff5a6aff56ff4cff84ffa4ff46ffff82ff84ff3aff46ffff8456ff98ffa9ff80ff8942ff96ffa0ffff56ff5c30ff48ffffffff948dff84c5a55fff2bffffffff8d2dff91ff8444ffff4cff34ff46ffa6ff11ff42ff80ff98ff89ff48ff565fff3e66ffffffff588292ff91ffa669ffffffff51aeff665fff69ff383bff33ff5049ff40ff4eff93ffff89ff91ff5aff37ff80ff93ff84ffffff89abff51ff42ff93ff96ffa4ff80ffb3ff98ff825fffffff4484ff92ff5fff51ff94ff93ff80ffb3ff9857ff4e55ffffffff89695c, 0xffb31fffffa8ffabff5dff1fff84c7ffa0ff35ffd2ff15ffa1ff37ffffffffffa8375cb5ff84ff5aff9a9657ff3effffff55abff36ff539fff406affffff5594ff98ff3bff57ff37ff8aff9aff9eff3eff34ff92ff3aff6affb0ff3cff5aff4cff80ffbfff96ffffffffa9bba1ffb3ffffff9fffa949ff5596ffa5ff89ff98ff3dffffffb5a98fffffffff55985cff4cffb3ff3dff75ff3eff66ff48ff41ff92ff5aab38ffffff5c58ff55ffffaaffa2ff9aff41ff4cff98abff82ffff58ff9849ffffffb5a8ff84ff9fffbdffbbffa2ffa5ffa98fffffffff49ff821fb5ff92ff84ffa0ff9857c7ffff57ff1fffffffab9c82ffaaff80ffffab89ffff94ff4c, 0xffffff9a5fffb3b2ff96ffabff3789ffffffff52ff8a5057ff3eff98ff82ffffff969aff8a5fffa4ff40ff69ffffffffffff56d29ea4ff94b5ffbeffa6ffffb59affa8ffa2ff96ff98ffdbff4eff58ff8aff5aff93ffbfff3d8fa955ffffffffffab9cbbffcfff94ff9287ff82ff96ffffff333fff5055ff29ff22ff98ff8fffffffa649ff27ff3bff8aff50ff15ff425affffff5cff58ff849653ffffff424eff55ff52ff56ff50ff535dffffff55ff5350ffffffff50a99cff94ff5aff56ff80ffffffffff94a1a9ff4643ff44ffd2ffb3ffc784ff98ffa0ff9e57ff30ffffa8ff94ff84ff9cff588fffff55ff56ff539f66ff3dffffffb5ffab5dff53ffff, 0xffa5ff89ff8fffffff8fff3f695aff36ffff3bff58ff5666ffffffffaa87ff2c5cff44ff8fff2357ff3dffffffff9c42ff9aff30ffc1ffabffff9aaeffb6ff3bffcaffd9ffd0ffa8ff5affffff3d4294ff3eff2787ff9effc9ffa5ff66ff98ff80ffffffff32984cff94ff38ff46ff44ffffffff9894385cff9effa5ff80ff9cffaaffb8ff2cff3bff488affff56ff58ff4c89ffa05fffffffff57ff43a4ffffff57bbff3e92ffa2ffb382ffff57ff4c8affa8ff5affff9cff9a6affcfff9fff4eff69ffbfff80ffff50ff8affbeffff66ffa88fffb6ff42ff51ff58ff5cff5aff69ff92ff9aff99ffb3ffa4ff8094ff96ffffffff575084ff9fa0ffff66a6ff, 0xffffffffa4ff946987ff2cff96ffbf]
private lemma ok0 : checkCert 0x48034000000000000000000000000000 0x10000b40ca108020000000000000000000000 13583 11 code0 = true := by
  decide +kernel

private def code1 : List ℕ := [0xff6dffacffa5ffb4ffa398ffa9ffffffffbb5ab294ffa1ffffbfffacff3bff539affffff543dff53ffacffb9ff57ffa8ffe1ff4cffffffac43a1ff9affc8ffafff5aff6dffa5ffffaa95ff69ff4f9224ffffffffffb7ffb2ffbaadff9affa14cff4fbcff95ffffffffadb7985affacff9fff94ffffffffff54ad5a98ffacff95ffa1aeffa9a6a4ffffffffff5dc3a1ff4fb8ffa4ff21ff2dff3dffdaff8dff9fffffffffa44d5dffb7ff9bff575affbaffb4ff39ffffffa15253ffffffff535dff39a1ff91ff42ffdcff6dff8dffd2ffc4ff57ff94a2ffa6ff40ffffffffff5a57aaa9acffffff5dff4d43ff5aff6dff44ff54ffb2ff57ff4fff52ff9f929687, 0x6d9ba9c757ffffffffb6b543ffadff80ff3aff4aff23ff50ff94ff9cff9aff95ffbbff83ff60ff5affffffff543951ff4d6dffffffb5b6a9ffffffffffff53ff549240ff6db7ff9fff50ff4eff57ff5affbaffa1ffb4ffff4caeff80adffffffadba8dff4fff94ff9affa5ffffffb5a5ff94ffa1b6ff44ffa9ffffffffa14cb5ff5dff3dff2eff6dff92ffa5ffffff4dff57b5ffa553ffffa560ff9fa2ffffffff39ff54ff4292adffffff57ff60b5a2ff2aff25ffa3ff5aff6dff9fff94ffaeffa5acffffff43b6ffadffccffa3ff69ff3dffc8ffc3ff4fffb4ff4ebb31ffc5ffffff43ff3bff53ff9bff82ffc2b5ffa3ffffffffff3dffb9ffbbaeadaaffba, 0x4350b2ff60ffffffffa8a14cff94ff50ffaaff60ffb4ffffffaeff92acffff95a8ffafff4eff42ffadffaaff82ff9cffffadbbffc4ffffffaab5b6ff8dffcaffff9b94ffc124ffbcff8affffffadacffaaff46ff4fff9bffb6ffa8ffa2ff4dffff9cffae6dff82ff94ffc1ffffffa29b8d31ffff80ffa1ff5aa6ffffffaa9553ffffffff9cad98ff92ffb1ffa6ff5affafff5cffc5ff35ffcdff83ffaaffa1ff4fffffffffb2a26dffb5ff9cff83ffdaff94ffa6ff53ffffff98a6adff41ffc1ffffffa6988daeffff5affadff6da9b9ffffff54ffa298ffacffcdffa8ffa6ffffff5492ff5aff53ff4dff4cffacaeffffffff54988d9aff4fffffffff94ffac, 0xffff4eff8a98ff94ff8dff2effd5ff80ffbfff51ff46ffa2ff4cff5c4dffffff5a98b1ff69ffa9ffffffffffffffff545da146ff51d7ff3b92ff9facffbcff32ffffffa5ffb5ff8aaca8ff34ff4effff4ca2ff8dffdaffa6ff82ffffffffadaeffb5ffaaff533bff82ffb9ffbcffffffa99ba3ff9fff4fff6dffa59cffffffffffb1a93e9bff9fffc4ffa6ff9cffa8ffd4ffc8ff37ff53ff41ff80ffb6ffffbb95ffafffa2ff8d94ffffff9594ffa8ffff9bff53ff5dff52ff38b4ff4cffffff9bff539446ffffffff95ffad5339ffbbffffffa8945aff4637ffbfff3bffa9ffffffffff4d9b945affbbffaaffb6ffa2ff9cff4c6dff4effffffff95689cff94, 0xffffff5aff4c50ff98ab95578affa3ffa4ff96ff94ffffff59a0ffa2ff9eff35ffb4ff47ff37ff3cff40ffff5496ff66ffa5ffbfffffff4c57ff5dff54ff30ff42ff966dff43ffffffb8ffb4a7ff57ff68ffb5ff3dff3bffffff9effa6b49bffffff5bffb4a0ffa3ffabffa2ff4cff8affa6ffa8ffbbffc5ffa7ff42ffa5b295ffffffffaf4c5affb2ffa5ffffff424c6dff44ffc2ffffff43a5ffbaff51ffa8ffb4a7ff40ffffff51ff5a96ff3affb2ffb9ffbcffa5ff30ffb6ff6dff43ff4cc5ffffffffad3aba98ffffff4cffb250ff4eff68a2a48d80ffffff9847ffffffffffff5398ff5d37adffa1aeffa5ffb5ff35ffff4c6d39ff44ff4eff94ff8dff, 0x6dffffa057ff60ff919bffa5ffffffffffb5a49eff94ffa8ff9affbbffa250ffc5ffa5ffff41abffd795a38dffffffff4ca857ffffffffffaab59cffa8ffac3bffa7ffcaff9bffa5ffa2ffffffffa7aaffb6ffb254ffa8ffffff539830ff38ff41ff9bff2aff44ff9cffff47ff9ba9ffffff4cff5443ff9aff98ff91ff40ffacffb9ff53ffff536dff3fff9fff4a3babffffff54ff9a98ff40ffff405affaaffa2ffbcff2affff4053ffffffb5ff5a35ff53ff4cffffaaffb4ffa840ffa5b2ffffffad37ff91ffa9b950ffffffff9effa8adffb9ffabffaabbffb6ffacffa7ff98ffffffff4c98adff6dffb5ff2aff44ff4dffafffb29affa2ff9cff35ffa1ff, 0xffa2ffffff94a7ff59ff41ff43a5ff82ffffffffffc3a751ff4350ff42ff82ffd0ff75ff3fffadff60ff4effff5a57ffffae4cffb8ff5bffa2ffffff50c3ff4c59ff5cffbbffffa8a5ffc1ffa6ffffa7ffa5c5b2ffffffa6b4ffb2ffa0ffbfffadffc1ff59ffff43b5ff57ff9affffffffb243ffa7b5ff6dff9affc2ffc1ffa2ffa69bffff82ff2ea5a4ffffffabffa7cdffd9ffc1ffffb1ffa7ff59ff5dff4c3dff1fff75ff21ffffa5ff41ff52ff4c43ff3bffbfffb58f95ffffffaeffadffbfa0ffa7ffff6dd7ff5cffb5ffc2ff96ffffa7a4ffffffaead91ffffffb6ffa6c3c5ffa2ffffffffffff50a4a082ff4aff90ff9aff42ffa2ff52ff3aff9643ff, 0x9dff25ff9aff4337ff59ffff9691ffffffff52b6ffa0b9ffffffffff41b450ff5c3effd8ff2cff42c6ffa8ffdbffffffffffc1bab99d90ffff4ea4ff91ffa2ff9affffff41ff475bff46ff31ff4dff52ff3bff3dff43b898ff44ffffffff9dafff373bff42ffb2ffb4ff17ff31ffbfffff4e96ff5affffffff543b4359ffb9ff50ffff9851ffffffff9aabff963e4dffff43a4ff15ff919bffffffff35ff3d475aff68ff05ff2effc3ff0fff1fffb5ff3bff59ff9bffffff9eff3e5446ffa2ffa8ffffffbcff3e4150ffbfff66ff5cff52ff438f5dffffffffb6ff9eaeff8ac4ffb8ffa6ffff5a90ffc2ffa8ffadffb1ffdeff9affb5ff5dffffff5da89bff66, 0xff9effb850ffffff9ab5ffb9ff41ffffa9a5ff828fcaffffffffff9e54ffb49daaff9cffa9ffc9ffacffffa9ffaaffa1ff9b57ffcaff4dffffffa95790ffc5ffb1ffff54ff4c92ffffffffffff8a405a9d41ffb58fff51214f83ff96ffffffff6dff5bff9aa0ffbc50ffd7ff4dffa6ff3dffcaffabffc5ffffff50ff3b5affa2ffdaffafffc5ff32ffb4ff5cff90ffdbff34ffc9ff43ff9affffff46ff663757ffc1ffa798ff2effa5ff42ffffff545bff9a8fffffff5b47ff46ffffffffffa0b15b50ffffffa7c59dff26ffabff51ffff5a4dffbf41ff43ffff509affa2ffb5ff1fff52ffa8ff5cffffffffb1ffa794ffadff5cffa8ff9650ffa4ffff94ffa4, 0xffffa592a4ff90ff9aff758fffffff5b57ff4d91ffffff5bff57ffaeff9bff9fffa1ff9aff40ff6db4ff9dffffffffa751ff5360ff68ff4eacff50ffffadff4dff4eff46ff4aff51ff53ff40ffb8ff50ffbbffa5ff9aa43aaaff52ffffffbc5bffa0ff38ff4effd7ff3bff5cff57ffacffc3ffa7ff82ffd0ff9bff9affffffffffbca75bffa9a490ff9eff52ffffffffffaaffac57b72dffc991ffb1ffffffffa5ffa468ff90ff9a5bff91ff528f9cffffffbcffa157ffffffffb526ff57198fffff44d7ff6dff18ffaaffffc150ffa9ff51ff53ffffffa8ffa592ffa1ffaaff34ffffff4dff92aaffa1ffb9ff4aff5cff44ff4cffa6ff11ffc557ffcdffafff, 0xa9ff9fffffff415417ff9cff5bffffffb49bffb5ff4cff95ffffffffff94c2ff4c9b9dff7540ff9cff4dffff95ff4d9affff4143ff2bffafffffff9d9effa95b50ff92ffacffffff9d54ffa9ff4cff9aff41ff75ff95ffacff69ff19ffffffffffaa349dff9ab4ffacff3effcaffa9ff3f5affffffcdff9c9d5b8fffffff959bff4157ff51214f8affffff4657ffcaff54ffffff545b90ff3cff30ff60ff4aff4eff44ff5cffb4ffa6ffa5ff40ffa9ff9eff2effd7ff3bffffffa5ff3da98fffff9d50ffffacffffff54ffac8affa2ffafffb4ffa89dffbfffcaff9affffff5b42ff8aa5ff34ffc1ffa6ff4effb1ffa9ffffffffff57b9ff40acadffb190ffff, 0xffb4ff57ffbcffb882ffffadacffb6ff41ffafffa5ff9bff2effbfff68ff9effceffa9ff94ff9affb9a7ffffbcff4dffb2ffffffff59913dff37ffb2ff9dffacff6dffbcffff6d98ffffff57b29bffff57ff509a4c53ffa09cffffff6d94ffd4ff4eff47ff54ffacffc6ffbcffb8ffffffff4d9854ff4cffacffbcffa9ff68ff5bff75ffff41ff9247ffa2abff44ffffff9598ffa1ffb2ffb8ff9bff9effa8ffff95ff9bffb937ffa0ffff9eff955bffffffffc2b4959a50ffff44ff5cff4cffb5ffacff92ffb8ffffb8ff9affac5affb9ff5b8fffffffffffb5ff6db919bfff41ffffff5a9a95ffc7ffffb5ff6dff959bff3757ffffff98b8ff9bff90ffff68, 0x38ffffff69ff5ab49affff50c3ff39ff3bff46ffd9ffb5ffffff5cff4c43ffb8ffb6ffb5918fffffff50ffaa5bffb5ffffff9aff9daeff40ffb5ff8fffb64cffff3d53ff66ffa2ffffffffffffbfaeffa73eff59ff435b50ff60ff46ffa1ff54ff53ff6d94ffadff57ff4eff82ffb8b295ffffffffff4359abff57ff50ff3795ff4dffb9ffa5ff75ff6dff9dff8fff9affffa9ffabff98ff5bff3eff42ff9affb2ff9bff8fbcffffffffab4eff4c43ffb5ff4aff4dffbbff57ff50ff31ff51ff9dff37ffffffff4d91ff8fb8b9ff35ffffffffaa3795b2ff9fff98ffffffffffa54d98abff35ff57ff9dffb25bffffffa8ffabffaf8f9aff4168ffffffffb5c2, 0x68ff19ffffffac4e5cff38ff1eff3affffffafa946ff39ffbfff9effffff9b9092ffb6ff91ffffffac4e5aff66ffc3ffa2ffa8ffffff9dffa9ffa85bff4650ffb98f5dff4cffffff5743ffa7ff41ffbbffc5ffa9ff9fffffffb5b6ffa2ffa7ffffc4b8a8ffa5ff9affffffff4c41ffa75bff9affb7ffbbffd7ffa5ffff4cff576dff9f98ffffffff6d9bb6ffa7ffffa5bbff2eff9fffa294ffffffff50ff685db4ff60ffbbffb8ffffffbbffaa3753ff2eff54ffffffa1ffadffa737ffaaffa8b5ffb6ffffffff54ff4caeffa8ffc53effa1ff57ffaaff986dffffffa74eff4cff44ff2effaa5b9dffccffffffff50ff54ff4cd0ffe2ff6968ffffff54b8a7ff, 0xffaaffb8ffffff47ffa7aeff90ffa9ffa8ff91ff1fff6dffffff924d9bffafffa2ff29ff44ff53ff3dffffff9eff9ba9ffb5ff91ffa2ffacffb9ffafff1fff53ffff4e6d3babffffffff9b3b54ffffffa7404eff68ffa8ff42ffb5ffffffff3e513bff44ff5affffffff98ba904effa2ff21ff2e37ffa5ff66ffffff53ff54b8ffa1ff3effa9ffaeff92ff66ff5a6dff4dffff34ff4eff54ff42ff445b9dffffffffffffffff20b4b9949dffffffffb4469d9bff35ff19ff12ffb6ffa2ff75ff47ffe8ff9eff82ffbcffb2ffb8ff91aeff9a37ffff41ff3aff37ffc5ff82ffbcff2eff4eff44ff9affb25bffbf50ffffffffa9ac4eff98ff9affffffffa55b54, 0xff9895ff3aff9effa25bff9affb5ffa8ffa4a7ffc6ff52ffffffffaab1ffa5ffb254ff4fff9effa8ffff4f52ffc6ff26ff3a92ffffffffffa798955bffd3ff3dff92ff9affa2ffb9ffbcff52ff91ffb54c8fffffffffffffa934b4ff5c9d40ffadff6dffa0ff91ffffa9acffff9d5bff4aff90ffa8ffff3742ff44ffffffffff3b54b8ffffa090ff35ffd0ff30ff3effbfffa74692ffb2ffffffac9d8fffffffffffff9e4d6dff43abadffa2ffacffa7ff75ffb2ff8fd7ffa5ffff8fff5aff50ff9eff342effffffff4e5b98ff9bffa1ff66ffacff40ff51ff42ff9fffaeffa0ffffffff57ac60ff4aff90ffb4ff68ff8f44ff503affffffa194ff92ff3bffa2, 0xaaffd7ff41ff4fffcaff57ff9cff9a53ff35ffffffffaab5a4ffabffadff41ffb4ff9cffb9ff9da0ffa94effa890ff50ffffffff535dff4d9cffffffbbaaff9cff50ffa2ffffffffa5ff4d41ff5dff9568ffff4d53ffdfff33ffafffbaff9affb9ff39ff7598ffff54ff9cffff9c98ff66ffccffc3ff9affa9ffc1ff26ffafff50ff4eff2aff5cffb9ffa89bffffff5cb8ffa8ffbc92abffc5ffffffaaffae9cffffffa8ffab92ff5341ffafffe1ff52ff59ffd5ffa9ffff92ff41ff5b955791ffffff54ff5bff9aff505dffffff50ff549e95ffd4ff57ff9dff3affffffb8ffa295ff9dffa5a4ff2effb5ffff3aff30ff95ffa690ffffffff573c4fa8ffffff, 0xffffffff549faaffb8ff57ffbcffffffaa9dffa7ffffffb5c3ff69ffafffb9ffa7abffb8ffffffff9daab29fffffff53ffbc42a5a4ffcdffffffffff594cff549fb2ff52ff30ff9effbcffff4ca5ff9bff38ff4fa0ffffff3c53ff4cff5bff57ff75ff24ff51ffffff4cab52ffcdff59a8ffffffffffffa4424daaff1effbaffb6ff32ffb8ffa6ff38ffb4ff9cff3eff535cffffff4143ff5354ffc4ffff54ff43ff9bff51ffa9ff69ffc3ff38ffcdff37ff46ff4aff53bcff59ff57ff26ffff53c6ff4fffffff573c3affffff47ff5ca4ff54ffbaff41ff46ff59ff57ffffff5d40ffb5ff]
private lemma ok1 : checkCert 0x80000048034008000000000000000000000000 0xb40c8000000000000000000000000000 4581 10 code1 = true := by
  decide +kernel

end G14Leaf_H1_H2_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact G14Leaf_H1_H2_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H2_H1.ok0
  · exact G14Leaf_H1_H2_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H2_H1.ok1
