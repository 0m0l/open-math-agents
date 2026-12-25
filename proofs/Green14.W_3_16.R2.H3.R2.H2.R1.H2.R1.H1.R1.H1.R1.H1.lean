import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @GusEllerm

namespace G14Leaf_H1_H1_H1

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

private def code0 : List ℕ := [0x54ffa0ffb398ffaf53ff63ff67ffffffff43ff419192ffffffff6dff8d9741ff49ff8bff87a7ffa3ff4fff39ffa947ffffffffff98a932ff56ff95ff68ff2c49ff69ffafff4aff8dff1dff52ff44ffffffff309845ff8b37ffffff90a0ff9cff79a7ffff5cff6aff9cff68ffbeff52ffb2ff44ffa7ff8487ffffffffff84ff8b95bfffb3ff3dff45ff56ffa8ff4425ff1a4fffffffffff6a49ff6925bfff5dffffffff6a4fff52ff56ff4e98ffff4e99ffc2ff4cff54ff27ffb5ff90afffffff4e9cff92ff90ff99a7ffffffa3ff9149ff699f2fffffffffffffff2e415abf92ff90ff9cff30ffa8ffff92c2ff91ff87ffa7ff4e32ffff9856ff4447895b42ab, 0xa6ff97c52fffffffff6a82ff3e69ff5dffff54aaffff6abfff2fff49ff68ff98ffffffffb292ff948b5cff2bffffff9c8bffa679ff99a7ffffffffffffb0ff9c39ffa78269ff5d8bff91ff9fff90ff55ffa6ffffff44ff1a69ff5cff90ffa7ff99ff9cff2cffff56b2ff5affa6ffc6ff79aaffffffffffb082b2ffaa9cffa6ff90ff5aff54ffa8ff793effffffffffffffc0a782955cffa2ffcfff55ffff956dffb1ff5affffffff455595ff998469ffff9cff8bff5aff68ff565dff90ff5492ffffffffffffff6a9743879569ff39ff41ff45ff5cff4cff4fffc7ff49ff55ffbcff4effc5ff94ffa6ff79ffff45a7ffacff9fff99ffff91ff5d92ffff5d90ff, 0xff2fff39ffa1ff3aff5cff56ff48ff2cff2effffff47ff6392ff9cff4eff8da7ff13ff95ffffffffff54ae9cff52ff4991ff8dff9587ffffff56ff4992ffa9ff8bff90ff55ffa8ffa6ffb9ff44ff4eff85ffffffff344792ffbcff38ff4effa8ffa6ff95ff90ff55ff444fff52ff8dffffff68ffa39887c5ffffff8bff4fffa092ff6affb0ffa9ff4effa8ffa6ff91ffffffffffa3a6ff55ff4ebc6affa8ff52ff92ffaaff4f98af895dffffffffff376a6944ff32ff5cff45ff2bff49ff4cff26ff91ff30ffff845aff56ffa6ffffff97b18dff98ffffffff97843f55ffff981bff90ff54ffff525dff79ffffffff9852ff4cffa9ff972339ffffffff5d2dff, 0x4fa1ff97ff3bffffffffffa28743ff41ff47ffbbffaf91ffffa897ffcfffb1ffa0ffa6ff94ffa7ff9053ffa3ffff876b98ffffffff45ff4ea287ff97ff92ff6dff5affff56ff74b1ffff924fff54ffffa698ffff6da7ffffffff404369ff68ff6aff29ff44ffb3ff39ff5cffb1ff54ffffffa2ff85a1ffb3ff98ffa6ffb5ff55ff97ff39c5ffffffffff8569434fffa7ff976d53ff49ffffffa3ff97ffa292ffff69a7ffa1ffb9ffc3ffa5ffa8ffa9ff45ffffffa153ff9cff97ff6dffa787ff986bffffffffaa5aff8b1aff23ff2cff74ffa1ff90ff92ffbfffffffaa37ff69ff53a7ffa3ffffff52ffa76a2fff494195ffffff45ff54ff34ff5532ff66ff5a, 0xffc5ff2dff38ffacff90ff9cffada747ffff6d97ffffff68ff29854fff30ffa2ff69ff55ff52ff3bffffaeff54ff68ff39ff40ff5cff52ff56ffb3ffffff476d41ff43ff82ffffffffae4fff68ff82ff40a1ffa7ffff4147ff54ff568bffb7ff55ffadffffffffffbb8bff6dffb737a1ffffffad4347ff55ffb0ff3bff41ffb3ffb1ffa091ff74ffffff4741ffadff91975392ffffffff45ff40ff55ffa5ffb0ff46ffa3ff49ffffffa7ffa397ffa5ffaeff40ffffff5ca7a1ff1754ff38ff3affffffff38ff4137ff2f20ff3b52ffffffff47ff39ffa5b3a15692ff4e856bff79ffa6ff87ffffffffff569247ff87ff6aff82ff69ff4effa2ffa7ff52ff79ff, 0xffa14f535aff2aff3892ffffffff4454ff52ffaea0ffacffc2ffa9ff41ffffae9cff38ffbbff2affffc24effffaaa6ffffffffaa399bffbbffa7ff2aff40ffc9ff6bff41ffb1ff9f92ff66ffffffff413effb3ffa1b1ffa794ffffffff41ff3f55ff5239ffb1ff409183ffc4ffffff49ff9053ff54ffb2ffa9ffa8ff38ff3bff4effa6ffaaff66ffa2ff41ffff41ff47ff5391ffa3826dffffffffffff928947ffa7ff4449ff3d54ff45ff52ff2fff3bff67ffa2ff97ff5cff98ff9bff85ff558d63ffffffff4f5394ff8dffff2fff67ff85ffffffff8529ff4463ff56ff45ff40ff3aff94ff9cffb7ff1dff48ff8bffff4368ff38ffffffff44ff566dff6885, 0x4c9f6bff41ffa5ffffff44924fffb25589ffffffffff43474fff4cffffffffffff68acc5ff49ffa1ff45bfff464fff91ff4c53ff23ffb0ffa2ffff496bff38ffffffff5345ff39afff3fff49ffb0ff47ff52ff3bff835cffffff39ff47ff6b9bffa0ff44ffa3ff4c54ffffffffffac9b3eff444f5592ffffffffff49ff294f53ff54ff47a1ff3fff5cffb0ff69ffa2ffad8bffffffffffffaab9ff4469ff91ff68ffc553ff3bff479297ffa8ffa6ffffff52ffbc4fff3aff44ff6bffffff4fff47ff6b4454ffb3ff4eff38ffff91ff9f55ff5cff9790ffffffb1ffa183ff9bff479485ffffffffffff374947ff53ff3dffa354ff44ff30ff67ff46ff3bffffff, 0xff68ff36ff9fff43ff54ff45ffff8ba3ff87675cffffffffff9f83ffb8ffaaffaeff97ff5530ff24ffccffb0ff36ff98ff3b92ffff9887ff79ffa8ff89ff44ffffffffffffa9449b89aeff85ffaaff97ff95ffffffff99ff4149ff5585ff9792ffc4ffa6ffff9998ff46ffa3ff3fff8754ffffffffffa69045ff4985ff98ff79ff894e6bffffa7ff83ffffff4553ffffffff41ff53399cffb155ff5cff4391ffc5ffff9ca1ff4fffa3ffffffff4fff4192ff9cffa5ff3da18bffa6ffffffffffffbeff4745c5ffad92a3ff41ffffffffa5ff8b41924fff46ffa7ffa8ffaaffb5ff83ff4effffff4fc590ff9bff9cffffff32ffa641ff4754ffb3ffffffff52ff, 0xaa9b47ff83ff8bff89ff41ff94ff55aeffffff4f47ffb1ff89a3ff4cff9592ffff49ff45ff95ffa6ffffffffffa3a84f3f89ffacffa7ff67ffa99869ff46ffa2ff4effffffffffc0952fffffff9fffa22c3fffc2ffbbffc7ff9bffa8ff74ffb9ff2affb7ffaeffa5ffa7ffa6ff4083ffffffff799bff45ffa1ffffb0ff9f95ff97ffb7ffb3ffae94ffccff24ffc2ffacffa6ff3effaaffffffaa95ff97ff46ff52ffadff43ff82ff99ffa1ffaeff45ff9fffacff9192ffffffff9591ffa6ff41ff79ff45ffc5ffaf87ff929853ffffffa7ff4185ff97ffa3ffa5ff4547ff36ff89ffffffff9192ff949fff98ffa9ff33ffb7ff97ff7955ffff47ff49ff69ff4e, 0x3e95ff9b94ff9c55ff4cff82ff90ff54ffffffff49b299ff47ff8bff84ffffffffffa1944fff4a6dff55ffffffff4f9b553bffacff4cffadff48ff6affa5ffa7ffffffffa16d83ffa741ff9fff97ff8bffffffffffff94a183ff414585475aff44ff82ff9c67ff2fff98ff89ffffffffb05589ff91ff97ff9bffffff87ffb29bff41ffb0ff47ff45ffa5ff55ffa1ff79ffffffffffffffff91254395a1b053ff47ff85ffe9ff79ffc640ffa3ffffffffff4347879bffa3aeffffffa347a694ffacffc2ff68ffffffffffc5854fffaaff47ffa7ffb7ffb5ff679bffa5ffa1ff9fff45ff41ff8bffffffa7ffa14194ff91ff89ffffff4fff3bb1ff8955ffffffff, 0x84ff9cff9e6dff9aff92ff90ff91ff25ff5c59ffffff568dffffffffff565492ff8d9bffa5ffaaffbfffa0ffb9ffb8ffaeff9aff98ffa959ffffc58bffffff9c4eff8da1ff69ffffff8ba1ffa7ff5541ffa3ffffffaeff5cffa5ff55698367ffffff56ff4092ff4effffffffffb2ff959bff8992ff6a4fffff3f59ff9fffffff904f79ff9effff9eff524eff4cff2affa9ffffffae90ffa7ff95ff9f69ff33ffa8ff55ff675cff3aff4aff9a6b9949ffffffffffff33ffa1b28594ffa853ff45ff3bff49ff40ffacff97ffaaff87ffffffffffa18353ff3bff41ff49ff95ffa3ff30ffc8ff4094ffffffff3aff4f43ffa79b92ffbb5affa9ff8dffffffff3fff, 0xff3bff53ffa985ff3dff8bffffff3bff413fff37ff2fff4fff8baeff84ffffff4c95ffa1ff5366ff4effffff92ff95ffa783ff4fffa1ff9ba5ffffff79a7ffa5ff4fff9cff8bffaaffa1ffaeff66ff5358ff9eff98ff82ffffffff3f5a25ff3755ffffff74ffaa95ff79ffa3ffa9ffaeffff92ffa7a5ffb9ffacffccffa8ffb5ffa1ff98ff55ff91ff8bff9f5cffffff2f4fffb1ffa7ffffffffffff98a35495ff456aff5cff4eff8dff5589ff39ff3dffcbffb5ffffff9584ff8b53ff91ffa95bffffffffffff56a75394ff4e5aff58ff39ff84ffa5ff54ff9effa9ff98ff29ffbbff55ff82ff8d6dffffff4f8bff89ff55ff8dff68ffffffffff56a79466ff, 0xff5bff9eff68ff3fff4aa9ffb1ff9cff87ffffff5f6affae79ffa8ffaaffffffffd4a5c7ffcca3ff37ff5898ffffffff5f6ba99bffb2ffffffff5fff685bff5dff7998ffb4ffa8ffc0ff66ff6bffffffb2ff9eff4cff5a5fff87b5ffff9bff6aff90a79589ffffff5d6dffffffffff6d5d2aff5aff67ff4aa7ffb759ffc1ff34ff6affffff46ff6679ffc1ffa95fff9affffffffffb9a998ffa7ff4c5fff87ffbbffb4ffb5ffffffb5c89affc2ff55ff9095ff44ff82ffffff6394ff9583ff85ffa3ffffffffffff6679bcffa85fffffffff5fbcffae5b87ffb1ff58ffb798ffa389ffffffffffffb9a759ff6d9879ff82ff63ff87ff67ffa09b8da6ffffff41, 0x5fff41ffffffff6d879bffa7ff41ff55ff9c83ff5bff5dffa2ff9affa3ffffffb2ff5a66ff6bff39ff5dffa3ffa2ff82ffb8ff6aff68ff9fffaaffffffffffc84cff5aa9ff5bff4169ff5dff6dffff6aff9aaa8795ffffffffff5aff5da76d95ff9bffff546bff2fffb7ff47ff67ffa3ff5398ffbaffffffffff84a39effa785ffffffffff5f5ac0ff9c69ff6dff5dff59ff6bffffff5fb582ffff6da795ffffa798ff5bff67ff9affae90ffffffffff5a5da9a0ffb7ffb5ff54ffaaffffb5a3ff4fffc4ffb6ffbeffd2ffffff5fb5ffa79cff79ffaeff58ffffffff6b5563ff5bff5f9fffffffffff5f45c54fffffff4effc65aff6bffccff66ffc8ff3eff45, 0x923e95ff79ff87ff33ff9bff5dff44ff94ffa2ffffffff385fff8339ff4552ff46ffffffff8345ff393eff33ff46ff2effff37ff45ff30ff44ff3e3b2a5cffff30ff9cff3eff90ff82ff98ffff833dffbaffff9ca1ff43ffff98ff5a4cff5b4effffffff3bff669fff37ff5aff4a95ff79ff9cff5dff94ff36ff985569ffffff90ff9283ffb9ff85ff9fff87ffffff68ff5d4eff55b1ffffffa185c5ffaeffffffffff859294ffacff4e5dff68ff9aff45ff4aff5aff83ffffff9598ff3f69ff9fffff8553a7ffffff879bff47ff83ff4aff90ff8dff55ff5d396d58ffffffffffae5979ffff596bffc8ff2cff37ffa9ff8485ffff5a87ff45ffbbffb1ff63ff, 0xff8dff92ffffffff36a1928bffa8ff4fff68ff79a2ff9439ffffffffff92ff38a28dff87ff89ff292aff82ff4447ffffffff303892ff9aff82ff95ffb5ff74ff4755ffffffff949b2bffffff98a5ff30ff3bff45ff9589ffb8ffffffa1905dff9fffb1ff9a5a5fffffff41a1ff95ff83ff25ff87ff43ffffff5affa9ffa5839bff33ffb8ff45ff5bff68ff82ffffff68ff8bffa2ffaaff37ff4fffcbffb9ff2cffa5ff9fffa8ff43ff4cff98ff9095ff92ffffff90ffa28bff98ff92ff87a1ffffff5bff4cff989553ffffffa595ffa194ffffff4cff53a285ffffff9285ff5f9bffffffffff9aa945ff53ff685fff9fff94ff858339ffa7ffffffffff3990ff, 0xff9582ff40ffa7ffa1ff44ff8bff79ff89ff63ff3aff6dff854c663effffffffff5a98ff945bff52ffa2ff82ff5366ff9aff92ff48ff85ff4eff5cff55ffffffffff8da745ff3095ff47ffff9889ff55ff41ff5affffffff469247ff89ff95ff5cff1eff41ff9cff39ff4fff4effffff9a985a685dff74ff90ff83ffffff68ffa19aff92ff46ff1bffc7ff44ff41ff82ffbcff3dff98ffaeff37ff89ff52ffffa2ff98ffa1ffb191ff8bffff92a7ff79ffffffff308d41ff45ff8794ffaaffffffffffffa998ff87ff8ba230ff1e38ff2dff94ff41ff1aff82ff465cffffffffff8b92ff98b8ff52ff37a1ff9aff68ff46ff26ff3bff44ff30ffa5ff9cffff9c, 0xff83a392ffaea0ff4affb6ffffff958dff91ff94ffa7ff87ffac9affffffff87ae94ff89ff4eff52ffffffff47ff5bff5fffaaa3ff8789ff8dff95ff9430ffa0ff6998a55affffffffff5bffb0ff87ff74b295ffff6dff879bff3fffff5b84ff47ff91ff2affff79ff87aeffd094ffffff303aff8dff94ff40ffaeff87ff4fffa898ffc2ffffff79ff55ff418dff4fffd0ff74ffa79affa3ffff47ff59ffff30caff2affa3ff74ff36ff2bff3cff5bff40ffc2ffff6dff8dffa8ff59ffd09aff84ffbc4aff82ffffffff98ff4191ff87ff89ff8baaffc2ff32ff9446ffff5344ffffff9bff558dff32ff82ff8bff4fff87ff85ffc6ff44ffbcff5348ffffff98, 0x795bff74ff2eff2c34ff47ffff8bff83ff89ffd0ff85ffffff8d9aff4790ff84ffa0ff6d4affff4755b7ffffff3aff98ff941fff87ff79ffa0ff9aff68ff20ffff5f29ff12ff8bff92ff6dffffff90ff6aff79ff2d34ff28ff8dff2bff40ff67ff87ff2a3dffffff8dff89925bffffffff8da191ff9affbbffa7ff8bff9fffb2ffa0ff98ff94ffffff9b94ff98ff6d87ffa9ff74ffffff4783ff5fa330ffffffffffffaa90ff473d5fff63ff5b89ff87ff83ffffff92ff83ff4fff946385ffffff633d6dff6727aeffff9bffaaffb0ff95ffc6ff8dff5cff30ffffb0a3ffb5ffffffffff5f8d95ff9bff85ff84ff92b2ffa3ffffff879bae94ffffffffffb089, 0xffffffff949b4f39ff45ffa5ff9f85ff8bff2bffa3ff74ffffff8592ff9b69ffffa598ffa7ff67ff5bff91ff59ff8dff4cffffff8d98415c63ffff5348ffffff909bff89ff91ff8dff98ffffffff959cff94b2ff6bff67ffff47ffb7ff63ff679affb959ff34ff4aff74ff69ff39ffffff6995ff98ffa7ff4cff87ff795bffffffffff306b52ff6794ffc2ff2aff82ff985c4effffffa3b6ffff91ff9bffa3aaffceff5bff67ff74ffffffd0ff9bffb2aaff94ffa392ffffffa3b2ffaaa0ffff4087ffa8ffff95ff6dff879aff68ffffd0ff98ff9affffff9affb2ffaaff9230ff48ff40ff67ff4f3dffffff9a955bffffff6dff98ff89ff83ff8d3dffffff9a, 0xff8dff55ffa79592ff87ffa8ffffffffff66ff638491ffa0aaffffb0ff8bb2ffacffa3ffffffa14e6affffff54ff5556ff63ff4cff6892ff90ffffff4e8bff92d09c89c0ffffffffff394aff5391ffa3ffa995ff92ff3dff8bff68ff45ffffffff9095ff916aff4cff8bff44ff925bff2aff85ff67ff55ffffff39ff3bff456bffffffaea3ffa9ff79ff9590ffffaaa8ff4cff98ff87ff41ff685cff6dffffffff6bffa192ff5985ff9cffffffffffa589ffa1929cff85ffb18bffffff3c83ff5994ffa7ff9aff98ffffff9b6b6dffffff9889a3ff91ff8dff55ffffffff59a5ff559cff41ff3cff6b4cff29ff40ff5bff36ffff89ff5968ff74ff2affaaffff, 0x69ffffffa1ff4f85ff9163ffffa1ffa567ff8dffffffa2ff6b95ff5655ff275cffffffff90a345ffff94ff4c95ffc8ff82ffb0ff74ffff9539ffa0ff9cffa5ff92ffaaffffffa19553ff47ff55ff8d5f83ffffffae5fff63ffddffff5fffffffffffbcff83476385ffff5fb5ffbdffaeff4490a0ff3fffa7ffffffffa3ff5dbfffa7baff5fffae8dffc5ffffffff835fff6bff63ff8d909bff68ffa5ffb0ffb2ff95ffffff41ffa54fffffffff4c5cff91aeff56ffa35fffc1ffffffb2bea7ff3dffffffff59ff6385b2ff91ffbdffc5b7ff48ff8dffffffffbf5a63ff55ffffff478dff43ff44ff3954ff6ba0ffb0ffffffff5ca36bff5aff5fff46ff48ff4c, 0x79ffffff59ff479aff90ff92ff39ff95ff638dffffffff6b6756876d9bffff95ffffffff90403aff94ffffffa395ffa1ffa7ffff6dff95ffa73fff40ffff952fff25ffa9ffffff749487ffffffa9854730ff84ffffff92ffa73fff47a569ff54ff4fffffffffffa7ff9cffaaffb190ffa96da1ffffb7ff9b85ff74ffb8ffa2ff3fff4cff25ffb5ff55ffa5ffffffffbfffa54f85ffb5ff6bffb1ffa792ff68ffffff9cb79163ffffffffff43a15aff9bff3b6dff45ffb5ff44ff4aff87ff5567ffffffffa190ff68ff92ff236d56ff8dffff92ffff4cffa3ffffffffc2a29587ff68ffb1ff41ffbfffaeffc5ff44ffa1ff90ff4effffa347ffffff9592a5ffa7, 0x94ff84ffa5ffb9ff4eff8dff37ffb8ffb5ff68ff69ff90ffaaffff3fa3ff55ffff3f9aff9cffffb2ff5582ffa9ff87ff39ffffffa24eff926b6d95ffffffffff6b944fff59ff3fff63ffacffcdffaaffa9ffa2ffb785ffb5ffa7ff5fffffffaa5a67ffffff4f5379ff9affff85ff798dffffff59ff8dff5579ffa9ffffffff925aff4785ff55ff95ff33ff3dff1dffa1ffbd69ff54ff822bff37ffa0ffffffffffb2636b85ffffb1ff82ff8591ff74ffffffa285ff82ffa995ffb4ff67ff9aff79ffffffffffb1599a67ff79ff638dffffa9ff8dff9a874cffffff4fffaaffa0ffffff52946bffb5ffa2ffffff699495ff48ff4eff82ffa985ffff6b90ff4aff, 0xff59a294ffb28bff79ffa3ff90ff5aff845fffa9ffff69ff66ff52ff48ffff4868ff82ff9aff54ff90ffa8ff4eff43ff84ffffff39ff905f44ffffffff8bff79b2ffc7ff5bff9affa959ff69ffffffff6859ff74ffaaff828bff5aff84ff55ff56ff9a5fc52bffffffff8769ff68ff5343ff79ff4fffffb1ff3dff56ff795fff29ffffffff875dff92ff5cb0ff90ffa2ff48aaff3fff54ff55ffffb2ff85ff94ff79ff9cff4eff91ffa9ff84ffff55ff8dff945fffffffa9689aff90ff5c59ffffffffffb294ff9c698bff8dff85ff4fffffb2ff3066ff54ff4e7441ffffff5fff5c69ffffff925c6bff54ff8dff5bffff6bff5f59ffffa2744cffffff4fffa2, 0xffffffffff68ff4fa0ffaaffbcff52ffe1ffc2ffaeffc5ffa5bfffffffffa263ff5947b7ffc3ff45a1ffffffffffb26dff59a1ffc6ffb1ff94ffa25da7ff74ff25ffc7ff2fff48ff3fffffff5da269ff5585ffff30ff63ffffffffff74b1415dffffffffffb18d485dff5aff84595fff3dff40ffa5ff44ff2dffc7ff54ff39ff43ff3fff69ffffffff8563ff5dff5aff29ff5647ffffff8dffbb595fff54a191ffffffffffff3054476dffb7ff3b5dff59ff45ffff944fffc7ff82ff3fff4cffffa3ffa2ffa163ffffff5ca369ff48ff556b92ff79ff87ffffffffffff4f94406659ffff4f5dffd3ff90ff84ff39ff4effa3ffff4eff82ff5d6bff69ffffffff, 0xa1ffbbff4cff3fb1ffa9ffffff66ff63ff4730ff45ff4cff5cffa9ff3fffff9267ffb4ffb7ff55ff91ffffffff47a06dff63ff679bff9543598dffffffff59ff5fba8dff85ffa7ff69ffc5ffffff4185ff8bff67ff63ff5aff69ff2bff91ffa3ffd094ffffa59cffaeff4cffffffffff4f5f5dff45ff2fff9cffb9ffa5ffaaff39ffffc553ff48a1ffffffffffff9454a0ff8b5dff48ff68ffd0ffaeffb0ffb2ff56ff9a59ffffffffffff905647ff1b6dff8bff525dffa3ff68ff4cff45ff48ff2fffffffb9ff56ffbcbfffb1ffb2ffb8ffb7ff6859ff25a1ff39ff82ffffa3ffffffff3059ffa352ff56ffb5ffb9ffc1ff685dff28ffb7ffcbff5b5f8dff84, 0xffffffa26dffa0ffffffffa079985fffa8ffb6ffff9291ffb5ff48ff45ff4eff55ff82ff85ffa9ff39ff43ff9affffff47ff556dffbdff91ff639bffa3ffffffffa34767ff5fff6383ffffffff9affa95fff6d9895ffffffffffffff9492ff47a0ffb2a76dff915dffa3ffa9ff83ff87ffffffffff54a05dff9bffa36d67ff39ff4aff45ffffffffae90a9ffb15fff95a1ffffffff5647ff45ff3cff48ff7933ff27ff5bff95ff3fffffffff3dff3ba0ff5a6dff79ff3fff5fffff7941ff33ffff9268ffb4ff74ff45ff4cff48ff5cff9bffffff6847ff3f85ff5ba7ff63ffffffff3367a7ff9bffd2ffc7ffb4ff5cff3bffffffa0ffa798ffa21bffcfff9aff, 0x3790ff5a5463ff69ff53ffb2ff25ff48ff74ffb8ffa2ff38ff4aff5fff6aff56ff5ca1ffb7ffffff47ff9463ff69ffa3ff4eff6bffffff906b5cff23ffb8ff4aff38ff48ffa2ff55ff56ffb7ff9b85ff4cff68ffa5ffffffff63b985ffc1ffffff5ca5ff5a69ff84ffb8ff94ff9cff5fff9fffb192ffffffffff92a369ff6dff85ffa2ffb9ffa9b7ffffffff5c6ba3a5ff9bff9affbfff9fff25ff9c95ffffff43ff47ffa9ff9cff63ff25ffa1ffb1699183ffffff5f45ff9bff84ff5aff53ffff6d83ffffffff5fff66a2ff9aff9cff5bff9869ffffff9a5a6dffa595ffbaffffffff954c53ff5fffc7ff9fffa9ff4eff84ff3bffbaffb1ffffbb83ffb59187, 0xffd0ff41ffa0a1ffffffffaea7ffa0ffa259ffffffff54ffa06bffb8b2ff44ffa5ffaeff39ff34ff9eff84ffff5da2ffd3ffffff56be94a1ff3bff48ff55ffb7ffffffffffffbfa1aeffa5b2ffb0ffb5ffb7ffc9ff36acff94ff84ffaaffa0ff4cff48ffb99bffffffffff5cff5a47a7ff4f4169ffff6bffa0ffb0ff45ffa2ffb7ffb5ffbdffa5ff37ffb9a392ffffffc59effffff4463ff9eff94ff74ff6affffff4759a7ffd3ff4aa1ffd2ffffa79fffb5ff55ffb790ffffff9fa1ff9b91ffffffff4fff749466ff5cffb7ff9bffa2ffffffff9effa23fff4f6659ffffffff39ff4e4cff3fff4f5c6bff369585ffffffff6bb094ff9bffffffffffff6b44ff, 0x55a0ffa79cffffffff47a9c3ffb9ffff79adff36ffacff6bffffff4f6aff4eff32ffa0ff37ff79ffb7ff59ffffffffa9a0a398ff55ffb2ffff56ff59ff4fff47ffb9ff3dffb7ff5592ffffffff4f40ffa3aaff929524ffffa0a6ffa79e895dffff90ffffffff43596dff69ff5fffff5fff6bff6da3ffb8ff68ff4cffa9ffffff90a3ffa9ff6d82ff98ff9a95ffa0ffbaff5dffffffff90ff59a15fff9fffaaff47ffffffff3f955cff5f82ff54ff3dff63ff41ffb9ff9bffb1ffffffff92b15f5d91ff74ff79ffffff45a7ff84ffbfffffffffa7b9ff5953ffff6d5affddffa5ffc9ff36ffff4484ffa0ff749bffbbffff569fffb1ffffffff59566dff6bff5d, 0xffafffa9ffffffffba91adffbcff4fa3ff8dffffff4ea3ffa9a6ffffffa6ffbaff6aa3ff4f68ff46ffffafffa9ae98ffffffff4758ff95ff4091ff4fff52ff63ff8dff0dff8592ff44ffb2ff8bffa7ffffffffffa9acb9ff8dff79ffbeffa3ff44ff34ffb4baffff4eff6aa6ffadffffff48ffa35aaaffffffff8d46ff52a3ff8bff4fff5592ffffffb9ff5fff4154ff52ff4e91ff68ff66ffaeffffff54ff4effa347ffafffa9ffa6ff46ff8dff52ff4f98a0ffffffa3ff9156ff6aff54ff52ffff4effaaffb2ff41ff59ff52ff138bffcbffffff4e6a68ff74ffffffffffffffff47ac385855ff595fff68ff63ff54ff5291ff4fff8b92ffa8ffa6ffff52ff, 0xffffffff3db7ff954353ff54ff47ff5f91ff67ffafffffffff4739ff4391ff2fff67ff23ffb3ffffffffad4591ff9aff47ffc5ff3affa8ff79ff68ff2fff525fffffffff977952ffff596dff25ffb7ff6aff92ff67a7ffffffffff6aff594e97ffa95a958dffa3ffffff68ff45ff53ff43ff97ff2f91ffff9195ff67ff4fff47ff6bffa9ffa08298ffffffffffaea7ffa0ffffffa2acffae92ffa3ffa8ff48ff82ff4fffaaffcb97ffbfffa6ffa9ffb3ff90ffffffff599753ffbfff82ffb4ff37ff54ff6aff459585ff9cff9aff5fffadffffffffff79ff69c5a785ffaaffa2ffc3ff82ffa9ffa0ffffff5997adffffff4059ffb5ffa995ffaf8bff989effff, 0x5fff47ff43ffa3ffffffaaff59a2ff56ffa395ff29ff40ff67ff97ffafffa7ffc5ffffacff94ffff46ff52ffa7ff95ffb3ff8bffafff6bff69ffb8ff24ff48ffffff4748ff52ffafff55ff43ffb158a2ff3affffffff54ffa75997ffb1a0ffb2ffbfffc9ffff69ff6bffb1ffb9ff4fff47a385ff9affffffffafffacff5fff479c91ffa3ff6bffffffb1ff9a55ffb7ffc595ff5cffffff956b9782ffffffff52b959ff44ff47ff5aff43ffadffffff52ff4874ff47ffffffffffff38488b5f5259ff2cffeba2ffffad9aff40ffffb1a3ff6dff68ff56ffffffb1ff59a295ffffffa2ff52ff6d59ff95a78d92ff79ffffff6dff9779ff95ffc7ff68ffacff9aff, 0x5266ff90ff4cff91ff2bffbeff43ffacff4fff40ff8bff4effffb268ff5c79ffffffff4f25ff52ff404eff54ffa9ffffa95fff566bffffffffff335f9cff6b55ff47ff43ff8dffa7638959ffffffffff526b87a2ffc5ffff43ffb1ff4fff6dffff5459ff4eff1dff33ffb7ffcfff3953ff2bffa3ff8dffffffff94ff8da697ffb7ff5fff91ff87ffff97ff87ff2fff919a5affff59ff97ff6dff90ff74ff6bff45ffaaff9cff9aa7ffffffff52beff40ffb0ffb8ff46ff43ff91ffffff404faaffc2ff48a2ffffffff2239ffa741ff53ffff4859ff54ff29ffb0ff45ff4fff43ff97ffffff58ff6ab7ffb2aa9cffadff5affff4fa38bffffff9cffa2ffaeff56, 0x95ffff4cff3dff43ffa7638dffffffffffffffb148548d5fff69a0ffffaea2ffc9ff43ff56ff9cffffffffffb9947966ff39ff5cffadff90ff5fffffff5cffa99069ff92ff54ffffffffacb9c599ff47ffb79effffffff4fb59effa7ff9cffb9ffff4692ffff9c4cff58ffc7ffa9ffffff3fc5ff43ffa779ff84ff5aff91ffff94ffa2ffb2ff9effaaff5affb9ffadff4cff8d5f958bffffffffffff39af554fff4e25ffff4eff39ffaeff66ff8bff5cffb7ffa7ff4c40ff45ff98ffff4eff55ff4c91ffff91adff15ffffffffa0ff9c91adff55ff4f47ff2effffffffff45adff95913dff39ff4fffffffffff4191542bffafff56ff4f555fff8dffffff9cff, 0xff4eff30ff27ff33ff2eff52ffa2ff63ff39ff97ff799bffffffff4effa294ff90ff9eff9269ffb9ff56ff97ff5affffffff5a404fff56ff54ff46ff45ffffff844fff979eff58ff48ffaaffff45a2ffb866ffa9ff2795ffffffff979baaff56ff959185ff9aff98ffffff4666ffffff4766ff4eff54ffa756ff5cff3eff45ffffff45ff54ff52ff33ff3eff5f66ff4e79ffffff68ff669affffff984cff5affaeff66ff47ff52ffa7ff9956ff46ffa6ffa2ffffff9aff4354ff48ff2aff90ff3fff4e79ff5c9bff85ffffb1ff55ffffffffffb2b19affa756ffa0ffb867ff2effd0ffc6ffa2ff6dff5cff6892ffffffff6d94a7ffff4cff555fff4eff92ff5c, 0xa9ffa7ff97ff85ff45ff43ff3eff47ff8dffa363ff6b6dffffffffffb9ff94ff4067ff6dff979299ff4effa2ff66ffffffffffffffffbcb192acffa6b5ff94ff3e67ffa9ff4effcfffa7999bff52ffffffffff52406d6695ff4cff63ff5fffffffffffad5f419cff4cff38ffc8ffcbffe4ffb6ffbcffa8ff90ff20ffb3ffa0ffaaff99ff6dffa2ff4eff2fffffffffffffb0929cffaa54ff5affa25f95ffba91ffffffa2ff926bffb8ff79ffb6ffaaffadff90ffa7ffffffff4cffaeff54a7ffafff4f92ffa6ffa0ff3eff52ff48ff4eff6699ffa9ffff54ffacff69ff68ffcdffb0ffff56ff5494ffb6ff5cffc4ffb7ff55ffa6ffadffb5ffa0ffb9ffc2ffa9, 0xffb0ff26ffff30aaff24ffacff1bffb2ff4fff44ff955554ffffffff53ff585f8bff3dff85ff90ff45ff4effffffff40ff3eff9839ffae535cffffff395c55ffa0ff9a69ffffffffffff5fff909f55ff4fff9589ffa754ff696b79ffffffffff9aff95ff58664fffa94cffff5899ffacffcfffadff90ff41ff52ff45ffffffffffffff9a98569bff95668d55ffa7ffffff569453ffa0ffffff398d68ff21ff92ffffff95ff85ff929bff53ff55ff90ff99ffa3ffa769ff23ff84ff91ffffff693eff2cff58ff52ff45ff4eff98ffffffffff9bb18d6655ffff9b67ffa3ff87ffffff9bff3eff9294ff84ffa3ff9aff90ff98ff834f5affffff9c91ff39ff52ff, 0x9bff91ffa8ff44ff2aff6aff47ff87ffffffff6a94ff43ff8bff9eff92ff8253ff5fff47ff6b39ff98ffffff9285ff95ff5fff67ff8bffb5ff5ab7ffffffff98874cff58ff36ff40ff38ff46ff47ff6baeff335cffffff98ff953eff40ff4aff39ffacff9aff92ff90ff4eff30ff9cffffff859b67ff46ff44ff47ffa9ff91ffffffff923f395cffff8963ffadffffffb5ff5c9fff44ffb7ff4fff476b5569ffffff52ff4fff3d8bff3eff4cffffff984c8dffacffa3ffa6ff30ffa0ffffffffff9a4c988dff95ff94ff4fff46ff3fff5255ff68ffffff3dff8b95ffff3e8dffffffffa0ff4c4aff9aff52ff909841ffffffbaff9aa0ff4cff58ffbeffc6ff5c, 0xb5ff9fff63ff9cff47ff5f6755ff87ff8bffffffffffffa374954f94ff9affaeff90ff98ff4cff6affff90adff3dffff8567ffffff954345ff92ff91ff48ff4eff47ffffffff944085ff91ff37ffaeff92ff74ff2cff33ff8bff2fff3fff2bff41ff99ffa3ff98ff89ffb5ff4cff3d30ffffffff9bff959239ff9cff3dff15ff2bff90ff5aff9aff82ff98ffffffff2e3985ff37ff43ff3eff7453ff23ffad58ffa9ffffff9aff984cff58ffffffff4c489cff9153ff38ff33ff29ff9effb7ff9bff39ff47ffffffff94a3ff37ff9a95ffafffaeff394fffffff9845675fffffffffff4c85ffae89a3ff53ffaaff39ff9c63ff6bffffffff5f4ca3ff40ff43ff, 0x32ff30ff9affd1ffb7ff36ff9f4cff39ff29ff1aff44ff84ffaaff3dffffff95ff9cffaaff98b1ff82ff3dff1cff9eff9fffd9ff8933ff47ffffffff92b5894fffffffffff3730988dff9bff3fff9fffaaffb5ff9cff82ff84ffffffff4c3fb595ffacff4f66ff53ffffffffff4cb19241ff9bffffffff989c4c89ff66ff94ff44ff74ff83ffbfffff4cff92ff898dffb7ff52ff9fffcdffc563ff43ff85ff99ffffffff9eff993052ff92ff32ff98ffffff47895fff46ff9cff1aff4cff29ffffffffa052ff9289ffacff25ff46ff45ff83ff37ff98ff94ff29ff4163ff4fff82ffffff9f894eff9aff566bffff40ff6bff92ff97ff9bffffffb19b8dffcfff, 0xff3cffc4ffffff59a194ffb0ff9ba75fffffffffa5ff545aff27ffa7ff36ff39ff42ff51ff4b56ffffffffffff37cd41a7a1ff9aff95ff3bffa3ffbcffffff54ffaea1ffa0ffa5ff30ff51ff5947ffffff38a758ff13ff55ff395dff45ff3cff52ff3eff3f6dffffa7ffa1ff6dffffffa589ffa1ff1effb8ff3bffffffffa7a154ffaeff82ffb1ff5fffa5ff5bff5c41ffffffffa7ffa55aa0ffb03aa3ff55ffffff5aa5ffa3ff41ff37ffffff74ff4354a7ff85ffff205fff5bff51ff2cffff5f52ff38ffffff85ffa5a15cffc4ff555dff8363928db249ffffff89ff39ff5a63ffaaff54ff48ff58ff56ffa7ff95ff66ff53ffffffff923eff91ff41ff26ff, 0xff41ff5dffffff58ffb05fffa7ff4effceffb4ffffffffff5538ff4c665fff54ff6dff5dff2cffb0a0ff3f95ffc2ff5682ffffff83ff5ca3ff56ff47ff54ff9bffa7ff74ff4dffa1ff5dffffffffffa5ffa048ff4332ff55b1ffb0ffc6ffaeff3aff12ff1dff47ff5bffd0ff45ffb8ff82ffffffa0a7ffa55dff38ff3eff5c59ffffffffaea1ffa559ff5dffa3ffc3ff4b8bffffffff83a3ffa1b1ff45ffffffb1ffb7ff36a1ffa3ff45ff39ff34ff5cff3bffff30a0ff79ff55ff51ffb0ff47ffb95dff3cffffff67a5ffa3ffa1ff5c5aff4bffffffffffb13bff45c7a3ffa1ffbdff95ff5989ffffffffffb7ff5930ff455aff4ba0ff82ffc9ffaeffa5ff28, 0x52ffd4ff27ff34ff2cff395fff6dffff5a3fffffa887ffa5ffa1ffffffa2ff5dff51ffb15fff6dff5bff3fffa5ffb4ffc0a0ffff669995ffffffff4dff415b99ffa0ffa2ff55ff58ff5cff5fff56ffffff5aa5ffa0ffceffa2ff5dff83ffa9ffd9ffa6ffffb1ff66ffceffa2ff5cff6aff4eff5da7ff54ff99ffff59ff513fffffff665bff5f87ff37ffffffffff59ffa7ff668ba5ffa0ffa2ff5d5f7495ffffff5aff56ff455fff67ff99ff41ffa9ffffff676d83ff6aff3effc1ffceff8bffffff5fff6da7ffb7ffa9ffd9ff83ff6aff9affb1ff99ff29ffcbffbb95ff47a194ffb8ffffffffff6659ff54ffbca0ff87ffc4ffa8ffb0ff55ff58ff5c9bff5b, 0x55ff6dff59ffffffff56ff875a89a9ffcbff79ffa2ffffffb7ffc5ffb13bffbdff4dffffffbc56ff5aff3eff4eff3fff47ff74ffc1ffe0ffa5ffa2ff5167ff31ffffffffff745aa3d0ff4cff83ffc5ffc163ffffffffa5675655ffffff67ffa8ffa0b1ffa26dffffffffffffff51b1ff3935bcffceff563bff36ffb0ff1dff5a5f79ffffffffff4cffb4a5ffa2ffa0795fff67ffffffa85a56ff63599bffffffffffffb1635aff4cff45a3ffa2ffff67bbff1aff52ff58ffc8ffa5ff59ffffffc0a3a9ffff676dffffff67ff5fa383bcffffffffff45c0ffbdffb1ffce5fffb0a3ff6dff83ffb7a0ffffffff56876799a1ffffff66ff5dffff3bff59ffb15aff, 0xcbffc2ffc8ffa0ff5aff58ffb0ffa9ff40ff84ff67ffb1ffcea1ff87ffffff59a5ff5dff56ff9cffceff36ff3fffa2ffffffff5fff3fa5ffa9ffa774ffffa7a1ff5dff8769ff29ff54ffffffa99cffa5ff3fff9effa2ff56ff58ffffffc8ff9ea5ffa2ffa92bffffa1ff3e36669594ffffffffffffff459cff54b0ffa9ffa267599eff94ff85ff79ffff94ffa0ffc7ffa3ffa5ffaaff9effa2ff5cffffffffa3c54fff875bffc9ff54ff56ffffff664f59ff3995ffffffffffa55659ff42ffffa55cff2cff9fff2dffaa67ff40ffe4ffaeff37ff35ff85ff95ff45ff48ff58ff52ff5aff6689998bffffffffff3254ffa8ffb75affb589ffffffbfff836799ff, 0x89a3ff79ffa7ff82ff68ff35ff4bffffffffa33f52ff549effc2ff3cffaaff40ffffff3f5c95ff56ff58ffa1ffffffff42ff69c55cffffffb1a1daff3bff3aff56ff3eff18ff3cff79ffffffff5f795cccffffb9ffa3b7ff58ffc0ffbeaeff48ffffffff58a5ffa15dffffffa1ffa5ff3f32ff27ff5dffa0ffffffa3a5ffb954ffff5968ffffffff5f52a169ff82ffaa63ff48ff4bff959cffffffffbbff4b3fa5ffff5ac9ff3eff3cffaeff9cff53ffb5ffffa5ffa1ffa769ff48ff82ff58ff40ffb7ffaa9f92ffffffffffc4a5ffc579a7ffff56b9ffb0ffc3ffff9ca9ff67ff84ff54ffffffa7ffc5ff67ff5da5ff9f92ffceffffff79a5ffa2ff52ffe2ff, 0x40ffa5ff54ff6aff6b99ffffffff5fa7ff41ffffffb95aff5b99ffa5ff4fff37ff3e74ff6dffffffffa2a7ff845dff69ff99ff4e6b95ffffffff95a95aff52ff43ffa7ffbbff4eff67ff4dffff41ff586dff4fff40ff4bff47ff6bff56838794ffffb7ffffffff3f59ff5d68ff5b4eff37ff53ff5fffffff58ff4effb6ffb082ffffffff52ff5c695f35ff3fff5bff79ffc7ffb7ffc3ffffff48ff6632ff52ff4e59a2ffc8ffff56aaffffffff3f59ff5b4eff66ffc0ffc8ffaaff74ff53a0ffffffffa94e9cffffffa1ff59b4a2ffc8ffa0ff74ffff5dff5fff69ff66ff39ff37ffa3ffa9ff3fffb7ffff5caaff40ff74319effff9e54ff5affffffffbcffb0, 0xff20ffb0ffa8ffccffbdff3eff6aff55ff42ff5aff51ff36ff63ffbeffa0ffc6ff4fffa9ffb7ffffffff4e35ff40ff54ff5aff3bffff5a37ff42ff30ff36b7ffffffffffffb9a1b785ff5ac5ff5bff365fff20ff41ffa9ff3fffffffff5dff546dff5b40ff6aff69ff6bff37ffa0ff5fa795ffffff5fff6b959fff67ffffffff67a759ff5bffa1ff69ff35ff55ff9fffbcff4eff6b99ffffffffffa1b7955affffff9ca163ff20ff38ff4bffff525fffaeff4fff67ff6b8384ff58ffff63ff5fff5affffffff3e5affa7ff2cbcffb0ffd7ffc1ff20ff38ff52ff58ff1eff6b6dffffff5a5fffb1ffa7ff4d79ffff6d69ff3fff53ffffff4dff6766ff69ff53ff, 0xff4b6bff59ff5da74effff35ff3c66ffbdff55ff63ff4fffb7ffffffb7b9a0a2ff54ff92ffffffff5aa779ff6dffffff4bff565f6bff4dffa8ff39ffbdff83ff63ff4fffa0aeffffffffff5945a79eff9bff5affb1ffffffffff54475dff56a7ff9b6dff2fffffffff54ff5c6bff56ffb1ff5dffae9241ffc6a5ffffffff74a769ff56ffa1ff6affffffbbff37a7ff4f6bffbdffffff6ba7ff4fffc7ff56ffa2ffbb59ff5599ffffffb19eff9bffffff34a1ff5f56ff4effc9ffa0ffb0ffbbffaeffbdffa9ff4bffa5ff6aff99ff55ff69ffffff5aa1ffbcff9979ffffff51ff565f95ffc69f85ff67ffffffffff3d5d52ff66ff4ea7ffff4eff52ff5fa1ffa6, 0xff4fff48ff3cffdaff35ff95ff26ff3aff37ff9e69ff36ff39ff559985ffffffffff1aff676d5aaaff59ff6bff5dff9eff36ff3eff38ff82ff85ffffffffffa7ffa3b054ff5a89ff6dff85ffffff5fff5d85a147ffb1ff48ffff67ff85ff99ff5aff5fff95ff82ff83ff9f55ffffffff5f52ff47ff4cff85ffa1ffaeffa7b9ff82ffaaff68ff5aff9fff83638492ffffff6999ffffff52ff42ffb9ffb4a7ff83ff51ffccff3cff63ffa9ffffffb4ffb1a7ffbf5affc9ff47ffffffffcab6ff565cff74ff53ff66ff6dffceffb0ff6bffffc5ff56ff69ff6bff59ff6dff95a7ffa1ff399bffffff9bff95ff52ff20b6a0ff36ffffffffa752ff4295ffccffffff, 0x41ff3e67ff3cff4fff40ff3aff56ff59ffffff453254ff63ffffff54596dffff5fffa35d82ffff3cffd8ff6dffffff5cffaaff79c7c0ffddffd3ff83ffff55ff6b43ffffff6d6bff79a7ffffffffb9c763ffb7ffcaff83ffa7a0ffffb0ffb1ffa79effbbffffa7ffb7a1ffff5fffa1ffffff42ff695aff5fff36ff3effc0acffb5ff3aff9effa5ff54ff40ffffffff4da3ff6b9bff9effb1ff5fff83ffa5ff3dff3eff38ff59ff4363ffc8ff30ff89ff39ff5dffbbffffffffaca59b55ffff43ff63ff5fff59b7ffffff63a1b8aeff95ffffffffff5632ff40ff4254ff30ff95ff59ff38ff4cff3eff83ff9effa56bff6dff51ffffffffff42a7b85cffaeffa5, 0xffff5fff5dffffff4dff43ff38ffaeffc5ff4c52ffffff454cffac5affbaff3eff54ff9fffffffff6bff47ff54ffbc9eff6732a5ffffa5aaffa763ffffffa5ff5a6340ff4bff99ffffff544fff67ff5bff4dffa1ffff4268ff79ffff455fff43ff47ffc2ff5dffa7ff63ffffff6732ffac9effffa59fffb7ffff4fffaeff5db85cffffffff54639cffc0ff5db0ff58ffffffff5affa55fff545cff5bff5d95ff48a3ffffffffffb54ca3ff9f9cffffffffbea3c3ff3fff6ba5ffffffffff9c6763ff5dff4ba5ff95ff5f55ff79ffa7ffffffff6bffa3a5ff4154ff38ffb5ff59ffa7ff68b0a089ffffffffffa799ff95ffb0ffacff9f5ca3ffffff955c55ffff, 0xff63ff47ffffff6bffaab5ffff45ff9fa3ffffb15bff41ffffffffa3ff4367ff4d5aff58ffa7ff41ff6bff56ff9e6dffffff5cc5ff9eff58ff5bffffa5ffac55ff3aff3dff53ff36ff68ff35ff2bff9f99ffb8ffbbffffffff9ba5a3ff6dffbfffceff48ffb5ff9fffb195ffff5fff67ffffffff5967a5ff5fff5dff3bffffaa99ff45ffc7ffbfffaeffffff9c67ff5f9fff43ff5855ff3affcfffff5affa5ffbeff5263ff68ff40ffffff9f67ff5fff47ff5dff63b0ffff99a7ff9effffffffffff5655ffaa5aff68ff9cffb067ffcaff5ca5ff9effffffffff599c67bbffff5ca7ff9eff35ff3dff3aff5899ffffff6bffa7a5ff63ffaeffbfff9ca1acffb8, 0xff3dffa1ffb4ff68ffff5f9bff83ff2cffffffff593866ff4eff5cffffffb75cff5dffc0ff5fff66b0ff99ff9fffffff5d5fff59ffa9ffa7ffa1ffcdffbbffd5ffb4ff3dff55ff51ff53ff99ff9fff2084a2ff79ffc2ff74ff56ffffffffffffa15f8452ff4eff5cff4cff53a2ff99ffffa9ff4fbfffffb9b1ffa6ff6aff83ffffff56ffa166ff549f9e85ffffffffa7aa9affa6ffa2ffff9cffc0ff9bffa8ff5affaaffa6ff99ffff5aff69b1ffa5ffb8ff43ffa1ffffff415d84ffb9ffcaffb6ffa7ffffffff274c5fff84ff66ff5bff74a2a9ffffffffff3e6aaa9affa2bbffffffffa9ffa2845dff58ff5aff3e6dffffffff41ffb0845dff52ff66858795, 0x41ffaeffffffff489eff9bff9c6755ff35ff5c59ffffffffffff409e4eff5659ff4fffa1ff87ff83ff3bff51ff9fffa3676bff52ffff4f85ffffff455fff5bff51ff39ffb1ffecff29ff74ffffa3ff685dffffb16bffbdffa7ffff59ff5599ffd5ff38ffc7ffbbffd2ff6aff4eff54ffa5ffff59ff999effc4ff9fffffffff6a5b99ff68a6ffffff5d4effa984ff42ffffffff51ff4555ffceff595fff4fff4eff6aff2cffff5b35ff41ff37ffaaffffffffb9bf4f99ff74ffff4c6bff5dff84ff9f9cffffffa35fff6affffa754ffbdff3fffa5ff9eff52ff68ff4eff74ffffff9c4c6bffff4e5dffff9b59a0ffff5dffffff5f9fff6b55ffff6b39ff53ffe0, 0x51ff4bff5aff69ff5379ffffffffccff985aff4766ffffff4d5a63ff13ffffffff4d98ff2cd269ff4bff36ffffff985a58ffc1ff95ff6b6d9bffffffffff2fa952ff53ff4eff9bffffa995ff58ffc9ffb7ff9cffb169ff3effff998dff4fff4bff47ffffffffa7ffae3e5aff47ff6bff56ff586d839487ffffffffffaaff4e9aa5ffc7ff9fffb9ffa7ff3bff56ff40ffa8ff9bffa65aff9cff9eff4dffffffffa59a6affffffffff3c4fff9c6a3e4effb8ff9fffaeff74ff9eff54ffff4e56ffffff3e9aff40ff5668ff4cff665bff38ff58ffffff5432ff5b5cffffffffffaa9aff9e5667ff6aff35ff5cff3eff4155ffffff67ff40ffa7b0ffffff4c9e9bff, 0xffff52ff6da56bff26ffffa2ff9f53ffceff37ffff8599ff42ffffff5bff45ff5fffff5b5aff56ff3affd9ffd0ff42ffa5ff8dff29ff37ff3eff8b74ffffffffff5b99b1a6ffa5ffa8ffffffa2666dffceff5dff9198ffb4ff84ffffffffa8ffa299ffa9ff9cb5ff2bffc9ff98ffb7ffb1ff9fffa5ff33ff6d6b95ffffffff69a6ffbb47ff53ff6bffbfff99ff8dff5fff9fffa5ff63ffc1ffffff5ca2ff6a5bffa8ffff79ff5bb1ffd5ffc8ffc4ffffffff5d6bff6947b7ffffff58a2ff5a6dffffa2a3a7ffffff4b5fff99ff66ff5aff63ff36ffb5ffff5aff63ff6ba5ffffffff846bb5ff29ff47ff69ff5aa9ff9cff9fffff4d67ffa7ffa3ffc1ffb1ffff, 0x99ff6bffffffff41ff5f5a675dffa1ffffffff5fb85aff54ff5dffae85ffffa179ffff5a6dff9cff82ffaaff58ff69ff53ffffff5aff5b4effcaffa5ffa2ffaaffc7ff66ff5fff58ff9cffb6ffc1ff5dff8dffa8ffffffff4e995a6d95ffffffffff546abba5ff9bff79ff3aff9cffaaffb7ff51ff52ff6bff58ffa8ffc1acffffffffae45ff4d5fff63ff39ff95ffb8ff53ffffffffae51ff3eff66ff5a5fb1ff89ff9991ffd1ff9fffffffffffbaff5dcdbc89ff85ffc9ff51ff79ff9bffa5ff74ffa6ff11ff1cffaaffff4dff5b99ff82ffa2ffbdff69ff6dffa1a3ffffffb84ea798ffffffffffffffff5634855a74aea5ff91ffa3ffb0ffa8ffc3ffa2ff, 0xffd2ffffff4b928bffbaffb5ff8256ff3cffb4ff9bffffffffff3a5aff39ff55b1ffa292ff9bff56ff5dffa9488d67ffffffffff4e5dff66b5ff44ff99ffffffff85ff4ea15dffa5ffaaff53ff5b84ffc095ffff99ff958dff4fff67ff63ff47ffa7ffffffaeff95a6ff849bff4bff79ffa3ffacff74ffff67ff5bff6affffffffaa5b99ffffffffff4effaa3b5dff5b84ffa8ff9bffa6a9ff37ffb6ff4cffce95ff53ff47ff63ff79ffffffffa9475dff5bffb5ffa1ff74ff56ffffff56845fff58ffffa84cff79ffffff5da9aeff53ff99ff8391ffffff4e958b9cff5affffffffc789ff9b5affaeffc1ff51ffb1ffffff5bffaeffc1ffb0ffa8ff51ffb889, 0xff47ffaeff92ffa0ff41a55d89ffffffff569b546dffa2ff45ff69ffa798ffffffffffffb0925999ffff4169ff66ff5fffbdffaeffc2ff6bffa2ff5dff9fff9e8494ffffffff4bff54bcff74ffa0ff47a5ffffff4fff47634dffc1ffff5f69ffffffffa5415ca1ff48ff45ffffffff92a35cff5bff5a94ff82ff84ffffffffff544d5c9eff5aff45ff3bff9cff9499ffffffff54b0ffbb9e598bffffffffa8ffa0ffa95affa2ffffff4ea2ffd2ffa8ffb7ff38ff3aff546dff74ff5cffffffffffa0ffa7b1a6c7ffcdba98ff36ffffffffff6db1ff59cca0ffaeffa2ff3892ff82ffffffffffcda9ffa7ffae98ff83caffa8ffc2ffff59ffb092ff3aff18ff89, 0x74ff5dff9fffffffff5474a5ff35ffa7ff4dff5dff63ff4cffffffa535ff479effffa59fff4889ffffffffffff4155beffb0a5ff9cff6889ff9ba092ff6bffa9ffffffff5affa69bff9fffffff4effa85aff6ba9ff5fff63ff3eff92ffa0ff41ffffbbffa3ffffff4b5fff5aff35ff55ff33ffffffffa94c35ff25ffbaff41cbffd7bfff1dffffffff5a5fff54a3ff9cff55ffaaff6bff07ffbbff5cff9eff5647ffffff4c9cffffc341ffcaffd0ff2fffd1ffaeff4eff56ff995ba5ffffa0ffa9ff4cff54ff25ff9bff56ffacff5bbdffffff56ff5c47ffa0ff5fff55ff41ffffff4e565b4dffffff6392ffa8ffbaffa0ffaeffffffb6ff4b68ffc3ffbcff74, 0xc1ff59ffb5ff39ff68ff40ffff9495ff4dff33ff4aff53ff45ffbaffa0ff47ffff4742ffff529cff36ff99ffffffffffb45fa5ff9fff99ff5bffa3ffae9466ff82ffff8954ff48ff4effffffffffb0a5ffa15aff58ffb4ffaeff9fff9effffffb1955bff46ff9994ffffff5aff5b954effaa69ffffffff5a4dffa5ff5fa1ffffffffb1bfa1ffa5ffd785ff5bffb7ffffffffc5ffaa929fff9eff9cff36ffb1ff5fff66ff39ffbbffcbffaeff41ffff5ca589ff82638b4fffffffff3bff9f55aaff9eff9cff56ff40ff11ff5cff74ffffffb1a3ff9cffaaff5fffa7ff4bff4fff82ff4dffffff9b5a6dff56ffffffffff9b9e549959ff51ffffffff695c99a1ff, 0x5fffacffaa5dbaffc0ffbfffccff38ff44ffb4ff9eff45ff83ff3eff9ca0ffff63ff5fb5ff56ff58ff40ffa8ff4bff5cff98ff6bffb7ffffffa0bdffc59fff39ffaeffffff634d9b90ffffffffff6affa05ba6ffb0ffb1ffaaff5abbff9bffffffffffa56a5ba0a3ff74ff85ffff365dffc2ffd0ff6bffffa6ffaaff6bb5ffb795ffffffff51ffb1ff63ff9c5fff47ff68a3ffb5ffffffff63c7ffb5ffb0ffb7d9a5ffbdffaeffffffffb863ff5fffaaffb1a3ff799fff4892ffff5affffff45ff9fa3ff0fff416affb1ff4dffff9e66ff51ffffff52ff98a3ffacffb5ff32ff6aff9e6bff37ff48ff929989ffffffffa1924bffffffa18594ffbfff44ff3aff, 0x2bae5aff4b5fff6dff63ff69ff4affa5ff99ffffffff4eff4b3eff99ff56ff53526bffffff5f4bff5aff4dff42ff63ff36ff58ff5cffa5ffffa554ff74ff15ffa092ff39ffffffffa6ffa866ff5c94ff9effffff5359ff5ca2ff92ff5f959b85ffbbffff94ff9bffa3ffa5ffd7ff45ff54ff95ffff95ffa0ff63ffa56bff3bff33ff39ffffff33ff2c53ff39ffffffff9b5a9268ff41ff4bff46ff3bff6b6dffffffac9099ff6aff5b83ffffffffff546aa0ffc5ff68bbff5aff41ff6bffffffffc7a054ff9cffa8a3ffcfffff51ff4bff5aff63ff6b9bffffffffbeff6aa3b0ffbaff4affa8ffaaffcaffe4ff3cffc4ff9cff9eff58ff6bffae9fffffffffff, 0x798dffffffffa56389ff68ff66ffffffaa8991ff82ffa1ff5affffff92a5ff9159ffff664affa9ff53ffffff52a3ff5aff4aff4eff94ff56ff42ff36ffff9054ff74ff3985ffffa7ffa18d8b47ffffffffffa05d9095ff9bffffff925d6dffb6ff53ff47ff39ff66ff63ffa2ffffffffffffb15f5aff6bffaeff6390a1ffd2ffc2ff82ffaaffffffffaaa1ffb15fff5992ffceffb4ff3bff68ffacffa2ffffffffff4e5ab1a0ff92ffb0ffc4ffaaff6895ffffffff924d63ffffffffff3aff4692ff2b29ff47ff365dff15ffc5ff4b5fffff4868ff45ff99ffff63ff996bffb6ff66ffb0ffffff58ff5db0ff5cff6bff5fffa2ff3395a3ff53ffffffffffff3c, 0xffffff565155ff74ffc3ff35ffff555bffffffff5684a3ffc7ffc3ffbfffb7ffffa05aff5bffbdff585d91ffffffffa33b5dffff3b5aff4cff3cffffffa55dffb8ffaeff98ff41ff91ff9fffffa39cff2aff39ff38ff3eff2cff3aff4cffb7ff5263ff589289ffffffffa95cff4eff58ffff4eff405affc1ff91ff36ff3aff51ff39ff54ffbaffb798ffffffffff6d85ffbba7ff91aeffb092ff55ffffffffffff55905aa0a989ff82ffffffffa9a7ff58ff90ffbaffb0ffa8ffa59856ff31ff3eff83ff9bffffffffffa2a7aeffb698ffff5f92ffb4ffb7ffb0ff90ff91ffffffffffaea05a5fffa6ff66ff52ff56ff31ff5cff85ffa5ff4eff42ff549bffc1, 0xa2baff51ff54ff4eff74ffffa2a0ffbdff90ffffffffa3baa184ff5aff55ff415dff7991ffffffffa0a9ff5a5fff5bff21ff58ff39ffa7ffa3ff4eff63ffffffffffbaff6aa354a0ff37ffb7ff2fffff3aff415affff6a55ff40ff5cff58ff795dffffffffffff54a95dff63a3ffa7a0ffc5ff6aff5cffb7ff7485ffffff4163ffffffff26ff525463ff5fff5bff58ffa84cff3aff56ff3cffacff4eff51ff5dffffffff31c3a3ffbbff55ff9bff9fffa9ffffffa6ffa8a34cff3effffff63ff5dc3415affffff5da9ff79ffaaffa3ffbaff9bffffff6ab0ffbaffaaff3aff5aff4cffae9fa098ffffffffa34dff3aff5a63ff66ffbdff41ff56ff79ff4aff51, 0xffb4ff84ffff92ff69ff54ffa09eff58ffffffffc05dacffa8ffaaffffc0ff5fffa7ffb7a0ff58ff3effa6ffb4ffaeffffaeff9effa7b6ffffff6aa753ffffaa39ff79a1ff55ff949085ffffff69a7ff9bffffffffa563ff5f85ff68ff5cff53ffb0ff69ff52ff4cff58ff9effc1ffb8ffae92ff51ffb4ff9cff66ffa282ffff92ff849fff5bffffffffa3ffa7ff94a0ff9b85ffffffffffa737ff9fff946bff41546dff4cff58ff68ff5bffa5ffffff5aff5fff6385ffff416dff2fff58ff53ff51ff5b9283ffffffffffffffbaa8ff4263ffaa5aff53ff59853aff9cff56ff5bffffffffff9b82665655ff41ff2fff39ff51ffffffffa1aeffa285ff59ffff, 0xa066ff5cff74ff58ffd0ffa1ff82ffbdff1eff4bff56ffffff59a0ffa7ff56b5ffb4ffa5ffffaea6ff39ffc1ffffffa879ffa695ff83ff639bffffffa5ff56a1ff4bffc5ff29ff4affb5ff1effb4ffc0ff3cffa9ff91ff48ff66ffff66ff9295ff39ff82ff638b8d5fffffffa5a3ff6bffffff415aff31ff58ff9eff84ff3effffffffff6dffa9a75dffb7a2ffa8ffa5a1ffff63ff4eff5cff42ff5affff5a56ff58ff39ff549bffffff53ffa579ffbfffa0ffa3ffffffffae5dff69a534ffc9ffffff79a1ceff39ffcdffaaffffff4da555ffcfffb8ffffff5cffae2cffb8ffaaffacff58a292ffffffff92ff5a5d5fff6dffa0ff63ff69ffbbffff5d6bff44, 0xffff945cff36638bffffa9ff95ff39ffa5ffb1ffffa0ffa5ff79ff90ff48ffa6ffffa0ff91a1ffc1ff83ffbdff95ffffffffff68ff5a98ff955dcfff56ff4cff83a9ffffffffa8ffa6ff9598a989b7ff63ffffaeffa0ffb1ff58ffb8ffa6ff34ff4aff68ff2dffbdff45ff36ff4cff56ffffffffa258b8ff56ffb7ffcdffbdff90ff3affc6ff4cffa6a9ff3eff3cff4dff5bffffffa05dffaeffb8ffa6ff3c79ffffffffffc7ff4c3a59ff98ff5ba0ff94ff41ff3effff79aeff5692ffb4ffb6ff63ffffffff48a938ffbeff34ff44ff3eff3cff36ff3aff4aff6aff5cff45ff63ffb1ff37a1ffffbcff9289ff82a7ffffffff5aa0aeff48ffc0ffa7ff85ffff, 0xffffffa8a09cffc0ff45ff3bffc7ffbdffb1ff9fffb7ffa6ff5c5195ffa5ffffffffff52ff4bff514cffaaa9aeff32ff95ff5dff9bffff4cff52a0ffacff39ff3cff37986b89ffffff95ff4838ffa5ff9fff56ff5bffffffff9e4bff6652ffffffa5955aff0aff29ffffff5aff4b4192ff9fff36ffff4bff52ff85ff59ff56ff66ff4aff4dffffffb0a5ffb4ff565a2bffff52ff4a3994ff4cffffffff9269ffffffaaffa99e85ff2eff89ffa5ffb0ffffffaeff5230ffb4ff9094ff39ff684bffb1ff1bff1aff82ffff89ff9545ff4dff91ffffff3e94ff905a5cffffff52ff4c92ff9fff53ff90ff29ffffffa552ff91ff899cff4dff94ff2bffffffa55a41, 0x63ff5c305affffff5c454bffff6a48ff3690ffffff63a5ff39ffb7ff91ffa7ff9fff4cffaeff9cff48ff4b92ff583effffffa35aff55ff58ffffffff5aa9ffa3585dffff9256ffb1ffffffff633e36ffa6ffcdff31ffff4c5aff11ffff63ff5dff5a30ffffff52633cff2affff6aff5545ffffa9ff9bffa5a0ffffffa05d951fffffffff45ffc15ca94bffffffffa3ff9f5c4bff36ff3aff4aff6affbdff95ff3c79ff39ffff4cffaeff5aff5cff9bffacff79ffffffac3e55ff46ff56ff92ffff55a0ffbcffffb8ffa9ffa35dffa6ff4b51ffffffff56454aff92ff01ff0cff41ff3cff6aff5a5b98ffffffffffa35dff85a052ff45ffffae56ffa6ff5cffff, 0xffffffff4439a25cffc7ff4595ff63ffffff48ff562bff375551ffffffffbbffb1ff6330ff455a85ff589183ffffffffff5d52a090ff4affe2ffd7ffc1ff84ff9fff9bffa5ffaeffa6ffffffffffff46bcff4890ff5dffaea06aff66ff56ffffff6691ff569eff58ff4bff5cffc1ffff6aff55ff5dff66ff79ff5bff48ff58ff4dffb5ffa7ff639cffa5ffffffffff8451ff3c4aff48ff5830ff56ff37ff45ff5dff5cffff90ff5c5a95ffd0ffff5aff3bff6392aaffffffff515255ff45ff95ffa0ffaaffff3866ffa7ffa5ff85ffffa55affcaff5bffffff6a51a6ffc8ff5cff44ffbcff4bffffffffffffa695c56a51ff52ffb6ff2bff41ffffffff956aff, 0xa2ff6affa9ffffa29bff5bff9095ff29ff53ffbaffacffa8ff98ffffffff3eff9f9525ff4855ffa3ffff5cff90ffa345ffffa2ff9bff3effa1ff59ff45ffa3ff3aff9866ffffffff4c45ff4d3a63ffbcff58ff41ffffffff9251b1ff2fffa9ff59ff56ff84ffa3ff4d5d9182ffffff45ff5aa9ffffffb1ff4bff9b9485ff68ff4cff5bff9cff84ffa5ffffffffa54585ff9bff63ff9f92ffffffff84b794ff92ff9fff90ffffffa258ffa939ffffa99cffffffff4a9485ff925aff56ffa595ffffffa6ff94ff9cff82ffaaffa2ffb795ff63ff9251ffffffa99555ffffffff37ff38ff90ffa9ff9bffffffff84a152ff56ffa3ff9b2bff5bffbfff74ff4cff5a, 0xaeff92b5ffffffa2ff4da39b91ffffffffb15aff48ffc0a8ff38ff36ff84ffa2ff45ffffffffc2a8ffa225ff2fffbbffffffa8a248ff56ffbdffb1ffd0ff45ff36ffff7955ff41ff3affaa66ffff92ffffff68ff304dff2fff2aff1fffb1ffa6ff58ff45ff36ffffaa92ffbeff48ff59ffffffaa92a2ffffaaff3634ff6bffff92a0a1ff1dff3bffffffff6aa8ffa2a3ff1fff59ff58ff94ff92ffa6ff5aff56ffc0b5ffff92555d9585ffffffa9ffa3ff6aff9cff98ffd0ff9bffb1ff5395ffffffffffff6a845dff66b5ffb7ffa0ffb1ff5595ffa7ff9b85ff68ffaeff29ffc1ffffffff5dff6390ff9bffa185ffffff41aaffb19592ffff9fffffffff4c9e, 0xff6aa845ff63ff4bffb7ccff34ffffff365db1ffa0ff3aff41ffffffc2bfffa2a9ffb0ffb4a1ffffff66ffaea7ff59ffd5ffcfff4dffa5ffffffff3e4b52ff4aff696bff84ffffff53ff5a4bff2d56ffbd9b94ffffff5dff5aff6aff56ff45a9ffc9ffff5a59ff37ff36ff58ffb1ffaeff92ffffff5d52ff5a63ff79ff48ffffffff456aff69ff79ff5698ff63ffb5ff84ffff4bff379eff3effc0ff4dffffff92ff9e4bff3074ff36ff48ffa0a3ff4aff5590ffffffb19effa0ffa3ff52ff4aff3eff4cffff5356ffbcffcdff58ffc0ff41ff48ff92ff84ffa2ffffffffa8ffa25dffdbffc9bbffc5ffffffffaea2ff365d4dff41ff25a1ffffff5da2ffc0ff, 0xffacff44ff48ff3effaaff68ff5a92ffff52ffacffa2ffaeff90ff4aff56ffff48bcff28ff1bffff4a66ff68ff34ff1effa0ff4dffa1ff59ff63ff5affa39bff4191ff4bffffffffffffa14da895ffa5a3ffa0ff90ff4bffaeffbcffacff3bff5dffaaff6bff39ff6369ffa6ffa7ffffff5230ff3bff4bffcfff68ff4dffc7ff3cffbbff36ff45ff5aff56ff48ff84ffa1ff59ffa0ffffff794bffa5ff56ff5aff4d9bffff56aeff3affffffffb13046ff44ff3affaeff36ff4c63ffffa2ffa0ff9b55ffffffffbb5d92ff5affa0ff45ffb5ffffff665536ffa8ff58ff3aff56ffc0ffffff3cbf41ff84ffffff5a4bff5dff45ff63ffa5ffd0ff56ffffffff5d, 0x66ffffffff83ff845a94ff906dff29ff54ff2bff89ff8dffffffffffff945aff5483a16dff89ffa363ffffffffff34ff38ff36ff79988dffff8d89ffb7ff4bff9cff84ff41ffc9ff693bff63ff6d5dffffffffffa6ffac99ffa19085ffffffff946da15dff33ffcdffc7ff9cff53ff82ff79ff9bffff9463ff4aff4c6ba7ffffffffa7ff8b5a69ff66ff9bff98ff90ff6aff91ff5cff79ff89ffffffff94836dff89ff91ff55ffa363ff569f37ffffffffff66a8ffa0b555ffffffff6a90a1ff6ba3ff68ff4cffffffffa055aaffa1ff90ffc0ffd0ff4cff4dff52ffa8ffb7ffa3ffa2ff5affffffffaa90a15dffffa2ff5559ffff51ffa3ffa1ff9fff36ff3c, 0xff4e89ffffff90ff4e898bffffaa53ff92ff5cffa2ffffff519583ff82ffffb5ff8bff92ff5cff99ffa2ff98ff95ffbbff7969ff9bffffff69ff845aff666dffff996b2f9fffffffffff5ca16bff4dff3bff6985ffffffffa1ffa3ffa05d6b95ff66ffffff5c6b9bffffff839555ff9cff53ff51ffffffff6b94ff5da1ffffff5aa0ff85ff83ff9bffa195ff3aff4cff68ffac6dffff9bff9579ffffffffffff98ff921eff2f515da3ff79ffffff515d95ff4aff66ffbdff4d89ffffffa0ff66ff5d6dff798dffffffff5dff5563ff95ff4dff8d3bff5391ffffb1ff638bffffff92ff94ff42ffb7ffaeff4b85ffffffff9e5cff948b4dff36ff84ff2dff9cff, 0xff4eff5cff53ff83ff6aff695bffffaaff92ff94ffffff3aa9ffa0ff41ffa8ff92ffb5ff948dff36ff44ffff92a3ff52ff3bffff8d4dffc1ff9cff69ff79ff5b5dffffff5d5bff8dff99ff4bff3effa5ff2dff32ff85ff4eff8bff79ff92ff9b89ffffffffaaa6ff6affa3ffa989ff84ff91ff8bff2dff90ffbcffa7ffffffff4ba38983ffff9153ff4effffff3bff5bffa395ff48ff5affb7ffaeffa1ffa5ffb1ff3affffffff9cb5a18bff66ff2bffbbff7969ffffff9cff9283ff91ff89ffa5ffa2ff5563ffffffff2dffa7c753ff39ff4b6dffffffff52ff4cff5cffc7ff6da955ff54ff53ffb5ff56ffa1ff69ff79ff99ff956bffffffffa6ff4d6affa9, 0x5aff41ffa16dffffff6d4dff68ffb8ffffffff51ff69ac9ba3ff82ffc3ff30ffbeff3fff25ff3eff24ff38ff55ff83ffbbff89ff94ffffffffff4c5c696bffadff3affb3ffbbffaaff5dff83ff89ff94ffa1ffffff5da0ffa167ffffa1ff83afa585ffffffffffffa374a7ff674dff47ffb0ff85ff6dff55ff51ffbdffafa0ffffffffffb1ffa74c6d41ffff524dffb3ff40ff85ff94ff47ffffffa7b1a5ffbda1ffff4d83ffffffff674db1ff519b8d6392ffff8bff8dff53ffffffff568d4bff4dff53ff94ff796dff90ff83ff6affffaeff92ff5cff8bff9eff94ff98ffffffffffa55c928b79ff9bff9c69ffa3ffffffffbb988dff82ff84ff90ff54ffa9, 0x2cff3aff69ffffff5bff3b47ff8dff55ff95ff53ff4d30ffffff4d8dff55ffaf48ff38ffff4dff55ff8d52ffff41ff79ffa1ffa568a0ffffff89ff9554ff6bffdaff17ff18ff13ff1dff4bff4dff3bff10ff31ff45ffd0ffcfffb3ff3aff30ff48ff2cff69ff79ffafffa1ff38ff8bff52ffff54ff8bff67ffafff5694ff689c5dffffffa7ff3dffb5a1ffffb9ff54ffa5ff4dff4cff32ff69ffaaff68ffff9cffa5ffb7ffaaffa7ffb8a1ff55ffffffff41a354ffffffffffff4fff4c415aff54c7a3ff35a5ff38ff52ffa7a0ffffffff5b3fa5ffbdffadff3aff6bff559f89ff82ffffffffffa5bbffb5a089ffaf83ff9bffffff83ffa59bff30ff3aff94ff, 0xa7ff1effb1ff29ffa1ffff85b8ff33ffff5118ff2cff27ffa5ffffffa585ff51ff3fff53541cffffff85a1ff99ff9fffffffffb7aea3ff52b8ff40ff9b306bffff4fffffffff67acff8b43ff52ffa7ff68ffb8ffffff476d8dff48ffaaff95ffbdff4fff40ffb7ff84ffffffff67ff8da5ff84ffbfffafd9ff95ff4fff52ffbdffb7ff8bff69ffce94a1ffffffbcff47ff45ff4fff4889ff6bffbdff1cff79ff6dffffffbcffbe67ffa7ffffff45ff8bff8daeafff2dff40ff4fffbdffb9ffb7ff84a1ffffff6bb0ffa5ff8dff4f95ffaaa3ff55ffffffff93ffa54754ff4dff4fff55ff89ff12ffbdffc6ffc0ffaaff95ff3bff53ff74ffffa5ff556bffff53, 0x4189ffffffff434da5ff9fffa18bffffff9fffa5ffa794ff89ff47ff67ff79ffa3ffacff39ff68ff4c5bff8269ff38ffffff5189ffffffff3f4dffa543ff5bffffffa5ff5ba3ff94ffffff434d8bffd8ff9bff55ffff5585ffadffd0ff4c95ff47ffffffffffc53effac5bff74ff4c99ff94ffd6ff47ffffff374ca1ff4d41ffff99ff4bffacffa3ff43ffa5ffffa55bffd9ff55ffff55ffa747ff4dffffa79fff51ffad7969ff40ff8dff54ffffffffffffa5ff41a34cffaaff47ff4d69ff85ff5aff5530ff94ffffffff8955ff43ffa14bff9456675cffffffff4351ff69ff3fff18ff54a3ffacffa5ff67ffffac55ff38ffb1ff93ffffffff9fbca3ff9bff, 0xceffffffff4f66ff4bff476dff51ff7956ff38879b94ffffffff83ff893e55ff4bff40ff43ffff3dff3e51ffb8ff30ffa7ffa1ff45ffff30ff94ffa141ffffffffa05589ffa1ff85ff45ffd0ff4147ffffc5ff83ff8dff3748ff4cffff41ff47ffff41ff5689ffb7ff39ff43ffff41515bff8bff4dffffffffffffff9953ff51ff4dffa06d859bff47ff30ff895aff4cff4868ff74ff1cff52ffffffffa347a5ff9fffb1ff94ff99ffff9555ffffff4fffaeff519bffa5ffffffff7943ffa5ff4fff3f9bff94ff3747ff45ff95ffb8ffffffb152ffac55ff4c85ffa1ffffff55ff67a5ffa1ff47ffa384ffffffffffffb03e994f55ffb7ffa1ff95ff68ff4cff, 0xffffffa8a25dff5aff56ffa5ffa6ffa0ff9fff342cffffffa252ff56ff4f38ffffff69a7ff3fff9f5cb3ffffff4f5aff52ffffff4f4dff53ffbfff415dffff375cff83ff79ffffff6dce69ffffb9ff4ea2ffa9a1ffffffff53665aff55ff3fff4fff20ff38ff4eff54ff5c3effffffa2ff8bffa75cff87ff83ff41ffa9ff4fff55ffffffa2ffa7ffc5ff41855dff3eff8d7495ffffffa156ffffff4fff5356ffffa7ff4fff4769ff3cff38ff20ffafff74ffa1ff3eff37ff54ff93ffffff5a5667ff4b85ffffa163ffa5ff9cffffffa8ffa785ffa9ff4dffffff34ffb04d6dffa5ff54ff37ff4bffff4bff5167ffffffffb14dff476dff69ff83ff51ff5363ff, 0xa0ffffff54ff6d53ff4d4f95ffffa074ffaf5dff639cffffffff535dffa2ff41ff52ffbf85ffff9fff99ffffffa8ffa95bffb3ff4fff9fffa287ff38ffffffffff69ff99b05ba99cffffff9f5a56ff5cffb1ffffffffffff456947a9ff41ff99ffbbffbf5bff53ff5cff85ff67ff93ffccffc7ff3affb3ff74ffff6dff6756ffafffa0a7ffc2ffffffff4e566dff63ffa2ff9cff84ff4bff6aff69a183ff54ff8bff79ffffffff5da5ffa9ff99ffbbffff43ff5dff4ea2ff3887ffffffff5b344eff40ffa5ff9fff3fff5aff56ffa6ff8dff55ff85ffffffff8dff69c723ffa666ffffffffffffa51e545dff5523ff85ff56ffffffff40ff3023526620ff4fff, 0xffb0ff68a2ffa8ff6dff56ff4d87ffadffa6ff54ff9fffffffff3eb0ff4f6aff66ff32ff68ff4cff4dff56ffffb0ff41ff67ff4dff5655ffffffff9587ff4fff4dff673eff564eff9f89ffafffffff87ff5395ff56ff68aaffffff565547ffffffffff35a952ff5639ffffff896755ffa6ffa5ffafffff35ff3eb0ff28ffa3ff9fff4fffffff87ff5395ff674effffff5599aaff47835bff6bffffff8b56ff4eff55ff5bff1cff3dff54ff52ffffffff5ba384ff8bffc3ffbfffb7ff68ff4fffa1ff48ff52c5ffa6ffadffffffffa25bb5ffa9ffb3ffaaff56ff68ffff54ff686dff29ffff43a1ff6bffffa1ff8bff52ff6affadffa8ff5bffaaffa637ff55ff, 0xffa7ffc5ff41ff5bff8d5cffa995ff47ffa8ffff6b9bffff5cff51ffa063ffffffffffa35bff5dffa7ff45ff4fffaeceffffffff4e415db3ffffff4755ff676b89ffffb06dffff5da1ffc0ff53ffb7ffffffffff41545bff4c6aff38ff85ff4eff6dffffff556dff415dffffaa66ffff3bff4effa76b95ffffff5bff2cff306affb0ff34ffff4fff954eff32ff3aff3bffa1ff48ff6dff85ff38ff6b99ffffffff384eff52ffffffa1ffb94eb0ffa5ffc1ff40ff41ffffffffffff4069528bff51b0ff2c5bff9fff20ff4cff5595a2ffa9ffbc84ff79ffc2ff56ff74ffffffff4193ff996dff8bffffffffffffffc54eb0bfff30698bffa9ff68ff56ffffff43, 0xffffffff4b935cff4fffaaff69ff53ff48ff66ff87ffffffffa3ff5b6aff66ffa2ff55ff83ff85ffaaff9fff4ea0ffffff69ff5dff23ff41b3ffa1ff3eb0ff6bff40ff38ffffff5385ff8bffbf]
private lemma ok0 : checkCert 0x58014000000000000000000000000000 0x1020408000a40e8000008100000000000000000000 23373 11 code0 = true := by
  decide +kernel

end G14Leaf_H1_H1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst hs
  exact G14Leaf_H1_H1_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H1_H1_H1.ok0
