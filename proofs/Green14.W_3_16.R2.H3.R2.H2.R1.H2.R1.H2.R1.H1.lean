import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H2_R1

-- Credit: @GusEllerm

namespace G14Leaf_H2_H1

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
private def code0 : List ℕ := [0x97ffb9ff82ff46ff3effb63cffffff9250ff44ffffff4656ff69a9ffffffffa19fa7ff2fff9255ff3cffa5ff414849ffffff95ffb0a2ffa6ffd3ffa0ffc8ff50ff5dff34ffa7ff46ff49ffffffb4ffb0ff639eff95ff973c5bffffff4755ff63ffafff30ff65ff3bff41ffffffffad63ff94ff30ff49b03cffffffff41ffa1adff49ff29ff34ff555644ffffff44ff3c5650ffffffffff9fbeff30ff3cff4744ff50ff63ff94b0ffa082ff5cffffffffff9dff5dff45b08244ff5cff3eff2affc4ff50a252ffffffff56ff444855ff65ff63ff45ff5dff49ff51ff30ffffffffffb5a7ffadff51ff95ffb9ce2ea2ffbfff5bff3aff52ff3cff50ffa091908485, 0xff4148ff44ffa9ff5dffffffffa2413eff9eff39ff19ff3353ffff444fffffffa8ff4b4469ffffffa2ff483e51ffffff31ff41ff3944ff97ffa5ff11ff1bff46ff3bff3dff93ffffff3ea769ffb9ffbbffffff394fffb9ffa9ffa2ff415dff95ffabff3affffffa947ff63ff3eff69ff5cffa250ffffff9e48ff5cff95ff11ff5d51ff30b5ff55ffffffffff45a95330ffa5ffb5ff4fffa7ffa1ffffffff1dff3e2742ffccff5dff12ff2effffff923ea5ffb5ff431cff47ffff39ff30ff5d46ff3dffffff944b69ffffff3bff4369ff4bff35ff51ffffff43a7ff8fff3d47ff29ffabffa5ff41ffffff435155ff4550ffffffff443953ffa5ff43ff51ff50ff, 0x513542ff65ff5dff3bff53ff3eff56ffae54ffffffffadffa649ff5bff34ff562cffff35b2ff63ff3cffc4ffb8ffa7ff95ff3eff52ffd4ffa24cff917894ffffffffa2ff494443ffbdffa9ff63ff55ffff549eff65ffff5497ff3affff533cff94ffafff39ffffffff4543ff6925ffff63a1ff53ff0affff9e51ffb7ffceff97ffffffa3ff4647ff55ffceffb7ff8fffb3ff3649ffc1ff93ff95ffffff3043ff18ff4fff5c5bffff979150ffffffa2a3ff97b8ff2effff69ff49ff46ff51ffa5ff91ffffffabff2547ffa1ff51ff39ff91ff97ff49ff55ffff55b4c8ffc1ff1cff5cffffffffcf4497ff3cffff3651ff8fffa9ffb4ffa4ff3bff47b84892ffff, 0x56ffffffffffffad3a43c2abff95ffa3ff56ff39ff9fffffffffaba7a2ff78ffe0ffd4ffc8ffa4ff42ff5cff3a97ff93a091ffffff39ff5b51ffb4ffb0ff25ff9fff93ff63ffff51ffa153ffa9ffff515dffafffa7ff36ffa2ff3aff91ffffff4449ffa9ff3eff54ff5cff95ffa7ff14ff69ffffffb2ff9eb036ff3bff65ff9dff8fffa1ffffff53ff4cb0ff5cff4463ff87ffa2ffffff97ff63c2ffb2ffa6ff8fff4bff87ff9dff55ffa1ff95ffa2ffffffff53ff5ba297ff49ff54ff32ff24ff1fffd0ff93ffc7ff45ff5dff55ffafff25ffb0ff63cea8ff9130ffffffff569eff97ff49ff2ed4ffc0ffa1ff34ffd0ffc8ffb8ff46ff3effffffffff5b9eff, 0x56ff48ff4455ff3b9eff3effceffb7ffffff5dff53ffa3b0ff2effa9ffbeffabffb4ffa8ffffff52415bffc1ffff41ff2effa0ff69ff23ffff5bff5da8ff9dffff53ffa3ffb044ff9f97ff45ffffff44a3ff53ff2effa8ff9fffffffb05352ffffffa3ff5444ff52ff505dffffb055ffff505b9effffff39b5ff31ff9fffa0ffffffb253a3ffff505dff87ff9dff5251a295ffffffffff9fa84855ff50ff63ff51ffffffffff44a8425597ffd0ff95ff5cffff4fff51ffb2ffffff4f48ff51ff45ffc2ff5dff54ffff5bb9ff3ea8ffadffcbffffb2d4ffffff51a8bcffffffff51ff5da497ff82ffd4ffbcffb9ff9fb8ffffa3d0ff55ffccff50a2ff93ff3aff, 0x5d34ffffff9dc3ff3363ffc4ffffff4348ffc6ff87ffc4ffa6ffa8a99e8fff55ffb0ffffffff5378ff559effffffa0ff97ff7852ffff5db5ff46ffb6ff27ff20ff6bff35ffc7ff28ff5cffb0ffffffff78a4ffa0ffb052ffb5ff35ff55ffceffc4ff5cb1ff3e39ffabffa5ff5bffffffff4f5bff2eff559effff9eff5543ff27ffffff52a082ff3cffffff5bff559e97ffc4ffceffc0ff44ffff50ff55ffb2ff52a4ff9fff3effaeff47ff5dff4841ffffffffffff479e483affab78ff5dff5c6993ffffffffa0ff54ff505551ffffb5ffff50ff51ffa3ff4cff56ffff435dff9dff9fff93ffc2ff45ff34ff5378ffb2ff44ff52ff5bffffff5250ff35ff53ff, 0xff47ffffff4143ffa3ff53ff4bffa9ff47ff63ff39ffc2ff45ff69ff91ff5544ffffa094a2ff8fffffffffff41a2ffa34fffa0ff97ffa6ff19ff56ff63ffc22eff50ff3affb0ff58ff45ffff415bff69ff5593ffffffff4fa5a2ffabff63ff74ff99ffaaff51ffa1ff509d925cffffffff49489eff3cff32ffccffb8ffc4ff4cff56ffbeffa8ff54ffb5ff52ffffffffb49e78ffa8a2ffffffffa844a25cffff52ff9fffb5ff47ff78ffa5ff5bffabffa6ff51ffa3ffff5c97ffffffff5063c2ffff51ff56ffa79fffa3ff5bffff56ff5c97a0ffffffffff5451ff4997ff3bff9fff3aff4748ffff9d50ffd1ffa8ffffffffa839b54cff45ff3cffff50ff5bff, 0x3affff5591ff9dff52ffffffffb295a2ffffff52b093ffa1ff8fffff309dffff91ff523aff47ffa7ffdaa0ffffffffffaaa7444bff2affcfff3dff99ff91ff5bff63ff42ff35ff93ffffffffffffb54b2ece44ff95ff52a2ff69ff51ff3aff9dffffff4556ff9dffa29690ffffffffffff93454f90ff4344ffb0ff9fff2fff27ff8fff95ff2bff42ff30ff97ffffff99ff96ffb093ffa25bffff4c69ff32ff1cff74ff51ff9dff52ffffff4fff51b23a38ffffffffff362e44ff3d4bff45ff43ff515894ffffffffa0b1a3ff91ffffffff48a6ffb135ffa3ffa599ffffff455b90ffff48ffffff9053ff54ff38ff4830ffa1ff55ff39ff4fff91ff97ff74ff50, 0xffffffffa744ff484fff6bff63ff69ff55ffb7ff3dffff425bff43ff51ff45ff9da6ff3affffffffffa8a9a1ffa0ffa690ffa3ffffffa8ff44aaff52ffb5ff31ff91ff4f97ffffff3dffa34b58ffffffff3d4b58ff52ffa3ff91b1ffffff5652a5ffffffa695ffffffffa8ffc1b29551ff29ff91ffff44ffa8ff91ff5197ff83ffff95ff44ffa690ffa5a2ff8fffffffff4fff565ba5ff52ffa3ff31ff63ff39ff91ffffff44a497ffffff91455893ffffff5195ff83ff43ff56ff44ffffb3ffb4a3ffa6ffb8ffa89d96ffffffffffa495a24bffff955bffc7ffb2ffafff55ffffb242ff8fff9fff2aff45ffff2ea7ff63ffffffffff634ca6ff995bb0ff96ff, 0x3eff34ff56ff202effffffff4556aaffcfff63ff96ff9effa252ff39ffffffff56afa191ffff91a8ffffffb09effaaffdcff39ff47ffd0ff35ff5dff91ff56ff34ff93ffc0ffff5ba63c90ffffffffa74bb5ff36ffbeff91ffa1ffb4ff4cff44ff53ff95ff9258946bffffffffb7ffa844ffb6ff58a1ffa5ff99ffffff43ff4f91ff69ff4bffffff694bb5ff27ff19ffa0ff5ba7ff51ff74ffff43ff97ff32ffffff4855ff5095ffe2ffa5ff47ffbbff51ffffffffff93b53e5bb0ffffffffff9345ff3dffaa91ffb5ff41ff4bffb0ffc04f44ffff4f52ff9dffffffffff44be2eff744bff51ff5bff45ffffff744b52ff50ffff44bcffd0ffff2e9dffa053a2, 0x91ffb1ffffffffb2ffa3b0ffa845ff39ff91ffff505dff9dff48ffffffffffb330a2ff28b0ffffffffb3a24ca8ff42ffffb548ff34ffa39eff2eff58ffffffff444fff52ff53ff50ff97a2ff58ff9d90ffffff55ff639eff31ffa2ff69ff38ffa7ff48a09382ffffffffa2a754ff45ff35ffadff63ffa1ff5dff92ff3cff82ff56ffffffffffff9dae385299ff63ff27ffa9ffa1ffc5ffbbffb1ffb5ff92ff43ff82ffd4b0ffffb2c0ff4bff95ff91ffffffffffa75bffb597ff82ff45ff4bffd0ff91a2ffb0ff56a8ffa6ff9effffffff9da297ffafff52ffff97ffa782ffc8ff2affaeffb0ff93ffa4ffc7ff9eff56ffff3d63ff91ff3aa0ffffffff49ff4f, 0x32ff69ffffffffff99484990ffa5ff47ffb0ffffffff50a2a5a3ffc1ffff905bff32ff53bcffa1ffffffff554948ff343aff97ff91ffffffff4955ff50ffb1ff4fff90ffd448ff96ff9dff93ff5bffa3ffb0ffffffff474950ffabff2eff53ff5bffa3ffff4854ffc2ffaeff9dff32a29effffffff9347ff49ff3b485892ffffffffffa844ffa1a2beffffffffa7ffaa443152ffb4ffd9ffa5ffffff5549ff50ffa2a0ff83ff34ffc0ff63ff25ffbcffd0ff5bff3cff58ffffffffa2ff5244ff58ff5055ff639dffffffffabffa855ffb6ff48ff39ffafff4fffa7a1ffffffffa7394fff55ff50a2ffc2ffd0ffc0ff3bff5bff4cffb2ff3cffaeffa3ff9eff63, 0xff69ff4fffffffff4442a9ff9effa047ffffff5548ffa9ffa7ffa1ffa5ff47ff50a2ff5d49ffffff50ff495dffffffff36ffa9ff4348ffb6ff2aff32ff34ff4fffc5ff9656ffffffffffaa44a127ff35ff43ff33ff964255ff3bffff50ff55ff4fff3dff43ffa8ffabff99ffa0ff9363ffffffff3dff49ff35484fff5dff55a291ffffffff3d4fff4544ff5dffffffffff43449dff3bff3c9effaaff91ffa0ffb6ff34ff9356ff3affffffffa9313a4bffff452affffff5033ff34ff96ff0bffb4ff99ff2fff3aff3eff4b55ff69ff41ffffff4344ffb6ff96ff50ffb0ffa2ffa0ff34ff38ff49ff53ff4b4752ffff555b90ffffff9949ff5bffa3ffa5ffffa5, 0xff3effc4ffbcffceffa2ffa6ffa4ff9255ff954893ffffff3995ffffffff44ff5d63ff5550ffabff93ff2eff30ff39ffb4ff87ff28ffffff3052a2ff35ffffffffffff5493b5ff434ca2a89effb7ffffffab91ff87ff3dff69ff99ff9dffa3ff9358ffffffffbb4291ffffff54ff5da8ffabffb4ff50ff55ffa0a2ffaeffa6ffd9ffc8ff9dff3cff4bffa3ff52ffb797ffffffa0a2a5ffffffffffafff4fa2a1ff99ff4144ff97ff5dff34ff39ff38ffa5ffabff21ff29ff69ffb4ff0cff19ffffff484758ffffff43ffb6ffc7ffa0ff99a7ffffff4244ff48ff39ffa1ff2fffa6ffd9ffbaff83ffbdff99ff00ff53ff33ff50ff4555ff3dffa5ff41ff3bff38, 0x44ff38a29eff2aff95ffa4ffb2ff56ff54ff99ff74ffffc0ff4cff63ff55ff38ff3aff96ff54a0ff87ffffffff4cff9939a2ff55ff1aff56ffb1ffffffff39559ea0ff79ff47ff00ff3dff8fffa7ff91ff3cffffff634396ff38ff69ff3a50ff5affffffffffbca5ffa0963aff97ffa278ffff53ff5dff94ff56ffffffffa2454447ff9fff79ff95ff20ff5aff8fff3aff5bff2aff3cff55ffffffffffffa7b944bca2cdffabffffffffff44a2ff94c1ffa7b03eff789052ff28ffffff9e39ff44ffaeff83ffa0ffb3ff9dffffcdff20ff3bff52ff12ff28ff3e78ffc7ffa4ffffff44ff562eff52ff91ffa3ffa4ffa5ff9e63ff41ff58ffffff909eff52ff3a, 0xffff4c4978949dffffffff4469ff414fff39ffd4ffabff95ffa6ff21ff0cffa4ff12ff2cffc2ff42ff30ff5aff53ffffff47ff786954ffffffffffff905d44ff35a2ff96ffffff3947ffcbff44adffbfffa4ff42ffb1ffae4fffffffa4aeff96ffb2ffad94ff30ffabffffffffff9658ff905d56ff4255ffffffa4adff9e6391ffb0ffffffff78ff944591ff41ff5aff50ffff95ff5055ffffff4156ff555dff27ff0fffffffff3c5affb23bff9553ff635bffffff78ffabff63ff47ffba91ffc4ffa6ffbfff95ffa7ff3aff58ffb0ff92ffffffffff3a3d47ff78ff58ff504fff5bff3569ff53a3ffff38ffaeffa2ff44ffb1ff79ffa3ff47ff3affabffffff, 0x51ff742affd090ffffffffffabbcff97ffb0ff9f44ff509082ffceffaeffffffff74a7ff97a0ff90ffffff38ffa0ff90a75dff55ff24ff95ffff78ff9553ff63ffa4ff9eff4494ffffffffff559eb4ff5195ffffffffb938ff56b6ffb4ffffffffabbc44ff49ffffff633c53ffd6ff3bff33ff30ff50ffa5ffb4ff4bffffffff4455abb0ff69ff519eff16ff97ffffffadff559effb9ff53ff44a290ffff638fffceffaeffaaffffffffffffffa739bab044ff50ffdbff63ffafffd0ffff38a0ff51ff34ff8fffb4ff4890ffaaff99ff9e82ffa4ffffa5ff97ff9eff74ff82ff51ffffffffaf9ebcffb4ffb090ffffffff5399ff96ffa24cff34ff3aff54a0ff, 0xff43ff44ffb0ffffffb044ff45a3ff8eff79ffffffffff3b94ff9830ff91ffa243ff50ff965aff56ff42ffffa3ff44ffa1ff91639352ffffff43ffa252ff55ff97ff49ff39ffffff49ff55ff5346ff52ff43ffffffffffad43445269ff8fffffffff4943ff52945bff8390ff2aff91ffffffad9098ff2cffa0ffffffff493990ffa2ff69ff98ff92ffa3ffd0ffa5ff3cffb4ffb2ff8fff52ffffffffb241345bff9350ffffff43ff9830ffa0ff46ff32ff28ff5054ff78848d5dffffffa097ffb2ff51ffbcffffa39eff55ff47ff34ff24ff20ffa5ff44ffff74ff9effc1ffffff45ff2fff4f83ff3ba7ff5bffff48ff534bff47ff51ffffff9eff4838ffb0ff, 0xb7ffffffff5843476bff56ff8fff52ffffffffa091ff9eff95ffa28478a383ffffff54ffa0ff9853ff56ff63ff55ffffa344ffff5438ff69ff47ffffffff39475a58ffffffffa953ff555bffffffff9854ff6997ffa949ff45ffd1ffc1ffff53ffa9ff49ff47ff69a3ff65ffb9ff63ff918effffffffff63439638ffff8250ffceffa4ffb0ffffffff38ada1ffb6ffb0ff5b90ffffffffff95a244ff41ff99b0ff78ff53ffa1ffffa174ff79ffb9ff91ff82ffffffa5b0ff9990ff96ffb6ffffff633ca4ff59ff838eff8fffffffffff3b43ff8f90ff5aff99ff49ff4230ffffff435aff74ff9994ffffff3b54b2ff3affffffa190ff4363ff2998ffffff98ad, 0xff939095ff53ff4fffb9ffffffff9ea2ff96ff74ff5a54ff3cffabff58ffffffffffb899ff9e54a2bdffb2ff90ffa4ff63ffffffffffffff574347ff5590a2adffff9ea7ffc2ffaeffff9e96ff3cffb1ffa4ff8effffffffa2ff9e90ffa052ff41ff47ffa4ff8e63ff8493ffffff9e90ff74ff49ffffa0ff9031ff95ffffffff939e444fff27ff35ff46ff78ffff9084ff51ff58a191ffffffa2ff90a1ff93ffffffff90a1ff935255ffffff58ff9093ffa2ffb7ffacff54ffa491ff65ff78ffffffff6b9146ff54ffff9192ffbfffb2ffa6ffa5ff29ffb5ffc5ffa7ffffffffffb6ffc090a2ffa49193adafff69ffffffff5438ff8443ffa0ffa1ff99ff96ff, 0xffae46ffffffff4363ff41ff2eff57ff9130ffffffffa182ff37ff3555ffffacff3043ff00ff10ff3bff2fff92ff26ff2dff3cff32ff33ff2eff25ffa5ff45ff47ffffacff524fffffff94a891ff8f9093ffffffffa2ffb9ff4390ff28ff6b97ff93ff35ff20ff4769ffffffff399355ff49ffa3ff82ff3cffa9ff53ffb2ff2fff52ff95ff37ff63ff8f5044ffffff9eff9197ff95ff8effffff92ff449147ff82ff42ffffffff9e474f32ff6bff52ff30ffffff47ff44ff30ff522eff55ffffff55ff50ff98b992ff41a2ff8fffffffffff9e56433cff42ff47ff32515484ff96ff38ffffffff5250ff4441ff47ffff9049ff5aff1bffabff74ff57ffc9ffff, 0xffadff8fff52ff91ff49ffb8ff8294ffffff43ff93ff8fff635bff4f9e90ffff53ff52ff2cffa3ffff5363ff35ff41ff3230ffffff9eff3343ff45ffacff95ff8effb0ffa6ff9fff4fff49ff47ffffffa694ff53ffa446ff65ff59ff6978ffffffffff4155ff9163ff6993ff49ffffffff90638fff92ff18ff91ffb2ff495bffffffffa1ff9190ff8f39ffa2ffa5ffa3ff3affb0ff49ff95ffd0ff6bffffa082ff3b46ff5150ff57ffa8ffffff4555ff53ff52ff4fffffffff52a29063ffff63a3ffaeffb1ff92ffa5ff35ffffffff5691ff37ff92ff9590ff49ff6bff53ffa4ffa3ff8fffffff97ffa690ff43ffadff35ff82ffa2ffbaffffffff97a62456a8, 0xa8a4ffc0ff63ff1aff34ffffffff91ff55ff524254ff3cff63ff39ff58ffa3988effb4ffffffffffac939fc6ff94ff8eff99ffffffffffa2ffa831a16bffadffacffffffffff52ff4fa291ff69adffffff55abffaca8ff45ffcaffa5ffafff7993ffffac46ffffff94a2ff4657ffffac99ffffffff3155a8ff94ff468e44ffb6ffff9fff98ff93ffa1ff49ff99ff9458ff1affff52ff995090ffa0ffffff9947ff8eff5bff90ff46ffffffff3c52ff945bff7993ffb48fffffffff4fffa1ff919493ffff41ff495bff08ff29ffa4ffbaffb6ff6bff95ff43ffff47ff5263ffff49ff5bff4351ffff9469ffffff46ff8fa9ff63ff91ff5bffffff5ba6ff97ffa5, 0xff5998ff8eff83ff55ff8dff8fffffffffffad3d59a3ff83ff3745ff35ff53ffffff929957ff3293ffffff37ffa345ff48ffffffffff4cff8d438ea3ff44ff9dffa8ff904bff79ff99ffff95ff4351ffadff6bffff4857ffffffff38ff4b9623ff44ff6bffa7ff4583695c58ffffffffff6350939eff30ffceff99ff57ffa4ffbaff42ff28ffb7ffaaffabffffff9493ff9effb5ff41ff3bff39ff55ffff55ff43a8ffb6ff97ffa4ffa1ffa998ffff44ff54ff47ff28ff36ffff4450ff65ff32ff46ff6bff24a2ff51ffffffffffffffa252ffa83130a1ffff4354ffc2ff1cffacff4fff49ffa9ff47ff9144ff46ff99ff3cffffffffffa1b0939e58ffffffb0, 0xffff49ffa8b090ffa4ff4844ffffff49ff4746ff9353ffffffffff91474835ff2eff6bffffffff9b479938ff30ff12ff5aff36ff51ff53ffffffff5399ff9dffa58effc0ffb1ff9fffaeff4846ff6981ff78ffffffff9938ff43ffffff92ff8e4455ff19ff16ffb1ff1fff12ff1cffb4ffa5ff46ff2eff30ff3dff53ff3bff9dff7854ff90ffffffffff3d47ff559e9193ffc0ff698357ffffffff9196ff8eff87ff94ff3743ff47ffffffff8798ff96a3ffabffadffaaff8fff94ff37ff59ffb0ff95ff9bffa5ff9045ff30ffffff9b9157ffbeff6bffffffff99ffa3ff1c818eff90ff91ffff918dffffffffff87a3ff834f4538ffb3ffabff6bff79a1ffff, 0xffa4ff92ff5955ffa3ff8dff8f9348ffffffffff9787ff908eff98ff56ff94ffff9446ffc1ffaea9ffb3ff13ffb4ff4fff29ff35ffa5ffabff2aff3bffa3ffffff4cff8747ff44ff3b54ff1affff9048ff43ff9fff38ff92ff91ff83ffffff87ff48a83dff50ff24ff2bffafff93ffffffff9487ff4449ff4bffffffff87b59d8eff95ff93ffa3ff92ff8369ffffffffffffff9893ff9056ff47a14882ffabffb2ff53ff99ff92ff46ff94ff8eff96ffffff449eff9654ffb1ff30ff50556bffffff379dff91ffffffff3dff433891ff55ff48ff26ff4cff6bff07ff1dff29ffffffff43ff6b2a384947ff1eff97ff1cff20ffff93ffa8ff46ffbaffb0ff49ff, 0x5b53ffffff2dff473cff35ff55ff2fffa5ff87ff37ff96ff78ff3bff45ff51ff16ff2aff4cff30ffffffffff9787ff81a353ff47ff8dff4b46ff36ff90ffffffffffb0a351ff91ffa9ff46ff394738ff69ffff53ff39ff91ff83ff8dff1cffffff47ff569155ffabffff3b69ff90ff3793ffffffffa3a44cffa8ff55ff49ffacff92ffffff9b4f69ff10ffffffa337ffa7ff25ff39ff9947ff43ff54ffffffffff37553aa6ff92ff8dff5444ffffff4bff9b47ff39ff99ffa9ffffff872eff9254ff49ff2bff1cff95ff43ff8dff59ffffffa79bff8d6998ffbeffffffffff45834fff87ff78adffffff8eff9eff98a1ff54ffffff90ffac9e83ff46ff78ffae, 0xffc4ff98ffffffff42ff4351ff5995ffc8ffa1ffb1ff45ffb2ff93a3ffaeff21ff4fff87ff8fffffff4142ff4c565cffffffffa690425584ffffffff9952ff90ffabff3effa393ff1bff2fffffffff90b094ff9e32ffb8ff49ff51ffff9343ffb4ffaeffc2ffffffffa093ff36ff9994ff514cffb9ff08ffa2ffff4254ffc8ff50ff5582ffffffffffff783c41bd52ff45ff90ff50ff5affff5a49ffd3ff55ff32ffffffff41ff902eff27ff3dff3542ff455cffffff94b0b2ff46ff23ffffffffff958ea93cff54ffffff8e78a3ff27ff46ff4cffa0ff56ffb9ffffff3e9445ff82ff42ffffff948eff98ff8fff3bff2effadff5049ff5543ffffffa48fb18d, 0x93ff41ff90ff8fffff4156ff0eff74ffb843ffaaffa1ffaeffadff18ff95ff50ffffff9894ffffffff455698ff8e78ffb9ff2cffff9b50ff26ffa9ffa2ff4c52ff28ffffffffff41ff599742ff4593ffb1ff43ff50ff79ffff94ff9551ff115cffffffffffffa69045943cff42ffff45ff415cffb5ffff41ff424cff46ff506bffffffffff95ffa3945143ff6bff3effffffff93a145ff3dff9bffa9ff46ff1bff59ff2fffffffff9ea1ff59ffa69424ff4cff49ff3bffb9ffabffb1ffb8ff16ffacff51ff43ffffff9eacffb7ff98ff28ff4fff94ff33ff18ff9bff59ff49ffa1783cffff9e50ffffffff56ff9eff4220ff1eff263c54ffffff9742ff36ff95, 0x99ff4fffffffffa39e8eff876bff9dff30ffff87ff30ff2f32ff794954ffffffff74a330ff78ff90ff3cff59ff4bff51ff79ffffff4430ff4749ff55ff92ffffffffff454fff95a8ff3aff25ff94ff30ffb9ff83ff3cff44ff1ca3ffff9449ff5584ffffffffff4c822554ff63ff3c93ffaaffffffffffff944997a3ff9584ff93ff41ff92ff50ff81ff87ff99ffff493c6bffffffffffffff5697ff95845178ff30ff50ff4fffff4265ffff816bff36ff9dff32ff44ffa9ffff4525ff93a343ffffffffff74a849ff4144ffa0ff24ff20ff78ff4cff59ff3bff95ff16ff45ff81ff9bff51ff23ff435746ffffff9b98ff90ffffffff9effa949ff5197ffa2ff, 0xffbeff93ffb1ff10ff24ffacffff8428ff3bff74ff83ffa0ffff9957ffb4ffff3050ff4cffff8225ff3cff41ff9eff47ff78ffffffff4298a3ff25ff74ff92ff24ff50ff2effffff41975cff4cffa0ff9effffffa28eff92ffa0ff50ff3effb4ff5cff24ff94ff996b4fff8dffffff3c45ffffff4430ff8d81ff9fff4fff82ffa0ff50ff47ff42ffffff3cff3120ff56ff3eff8351ff6bffffffff5cffa03da3ff9eff51ff98ffacff472effffffffffff8e3c3178ff50ff2dff42a3ff2e1cff19ff25ffff444143ffffffff97985cff25ff8dff82ff4cffa0ffff9957ff26ffb0ff95ffbeff50ff92ff3c79ffffff263cff2eff8effff9757ff33ff31ffa1ff, 0xffffffff529effa34fff39ffa0ff92ff8db1ff56ff1fffffff5294a1ff57ff30ff21ff8fffffff98ff9eff8252ff3eff5cff8dff92ff27ff5aff90ffffff9b828fff95ff4f79ffffffffff4142ff9082ff274455ffff9eff9dffacffa343ffffffff4c3cff2eff47ff41ff363dff1cff56ff8dff8fffa8ffa1ff25ff55ffffffffffffb99eaf9052ffff25acff10ffff9079ff96ff92ffa4ffaeff8dffffffa882a3ff8fffffffff7887ff2eb1ff41ffa1ff79ff8dff36ff10ff35ff83ff1fff0bff32ff3e3cffa0ffff74ff435c45ff97ffffffff973044ff98ff4fff47ff78ff90ff8fff1eff555aff593193ff50ffffff82ff979dffffff2eff4b9730ffb6, 0x4cff3b3eff50ff568dffaaffad5b8f49ffffffffffff3c443039ff78ff32ff09ffbfff92ff55ff7449ffacff98ffff8779ffa0ff8dff83ff5cff47ff9bffff3cff6ba3ff35ffffffffff9dffa952ff6b90ff9587ff82ff83ff41ffffffffff829d9052ff4994ffaeff81ff96ff8dffacffff82a3ff92ffffff87ff789eff9bff4fffff52ff4994ff95ff8d3cffa0ffffff3090ffa35c45ffffffffff555290ff4cff3c9eff8dffa363ffff5599ffffff90ff9444ff32ff92ff1aff2eff24ff28ff4bff47ffbcffc2ff95ff79ff78ffa85affffffbb8eff94ff3cff3e51ffffffffffff9852ad9eff32ffa3ff45ff1eff823dffbdffb5ff8dff95ffa2ff2bff5a, 0x4354ffa4ff45ff55ffffff4355ffa129ff56ff78ff59ff3b528d94ffb6ffffffff944351ffff43ffab57ff90ff3bff48ffffffffffff99a9904757ff59ff51ffa4ffa0ff48ffff8e78ffff51ff8494ff9246ff5aff50ff52ff8dffffffffff972e9848ff8eff2affff3757ff01ff13ffadffaaff28ff42ffff9e83ff33ff99ff96ff46ff3cff52ffffffff3c7843ff57ffa8ff4cff26ff46ff44ff28ff50ffa7ff99ff5aff13ff3bff79ff33ff6547ff30ffff98ff48ff978dff3254ffffff383eff56ff90ff9eff3bffffffff5642ff50ff4cff36ff3cff3bff4584ff38ff5aff51ff9078ffa6ff59ffffffffff983e94ff9e8732ff92ff96ff99ffffff90ff, 0x3cff54ffffffff41549fff99ff3bff36ffaaff91ffa8ffa298ffffffb04ca0ffaeffb4ff56ffffffff5ba1ffa8ffa391ff9dffffffffff575bffa8ffb3a78eff32ff3b99ff56ffffa1ffa89fffa0ffb038ffffff52a1ffffffff9d435269ff12ff32ff99ffaaff3eff46ffffffffa19db0ffaaff2eff91ff9f3cff06ff59ff55ffc0ff1aff569082ffffff385bff54ffff5455ff3aff9fff45ff42ff2bff1dff29ff65ff56ff78ffffffffff32b090ff38ff84ff3bff4c5bff553effffffffffff56904b84a139ffaaffffff3b3eff5affa6ffaaffb2ff65ff17ffa4ff47ff29ff36ffa2ff99ff9fff91ff55ff56ffa1ff3998ff74ffffff9069ff38ff8effff, 0x3c3854ffa8ff90ff43ff2bffff9856ff3aff1bffa4ff46ff3eff47ff396bffffffffff9dff3944ff41ff909738ff98ffa7ff54ffbfff7852ffffffbc56ff46ff30ff32ffffff5269ff5bff54ffffffb2ffa6a5ff9fffaeff5b78ff6bff46ffffff3b52ff5430ff593cffb4ffffff5bffa1ffad2cffffff873b30ff0cffa3ffa2ff59ff47ffb2ff3cff3eff184cffffffffb3bdb0ffa6ff42ff2eff3cffa3ff52ff8744ff91ffffffff2eff694bff57ffad97ff9eff9fff87ff46ffffa656ff42ffffffb09effa6ff42ffffffff4bb03e5bffb8ff59ff9fff463cff47ff919084ffffffffa8ff314484ff99ff91ff0cff2aff65ffc0ff3bff52ff3effb8ff46ff, 0x8e98a3ffb3ffff9887ff56ffaaff9fffa0ff92ffff55ff488dff51ff78ffffffff578290ff87ff96ff92ff98ffff8eff82a3ff35ff51ff33ff79ffffffff3ca96b32ffb3ff30ffa0ff3bff9dff97ff48ff78ffffffff3382ff8ea7ffbbffb3ff90ff988d69ff39ffffffff82a2ff9e8eff55ff54ffb0ffffff9eff9055ffabff47ff9157ffbeffffffa28e6bff74ff78a8ffffffff65ff55a2ffa3ff788eff98ff29ff32ffb0ffff81abffa6ff56ffff8e6bffa0ffbeffffffab5590ff9fff92ff8dff83a1ffffff4c8dff55ff57ff6b5bffffffffffa9a74c5bff54ff47ffffffffffa4b8ffb2ff42ff4cff385ba73eff44ff65ff51ffc2ffffffffffffae98, 0xb052ff06ff47ff9bffc0ff99ff5aff96ff87ff8d6990ffffffffffff69a7aaffa29052ff54ff32ffaeff46ff4cff36ffb2ffa3ffa8ff45ffffffffa8b7ff4157ff54ff32ff3cff47ff45ffffff4fa8a38effffff4fff579034ffffffff524363ff4fffb5ff47ff99ff41ff69ffffffff415cff5254ff4297ff9587ffffff52ff9363ff69ff54ff458dff9238ffffffff4784ff8e46ff35ff48ff45ffbeff43ff2eff41ffa7ffff435cff12ff96ff94ffffff435663ff74ff32ff4bff65ff5affffffff43a88eff47ff65ff96ff9eff24ffa7ff31ffc4ff4bffa3ff9dff94ff87ff79ff3254ff8dff50ffffffffffff905739ff993d9dff79938fffacffffffff, 0xffffffffffa257ff54ff55ffa397ff8284ffd8ffa5ffc4ff5aff63ffaaff74ffffff434bff4587ffffffff4655ff5cffa5ff93ff45ff3eff43ffa336ff52ffffff8455ff5263ff3cffff3754ffff52ff8e5aff99b0ffffffffffff42a8ffa6ff9e4fff52b5ffd9ffa2ff45ffc7a1ff91ffffffffbea1b0ffaaffffffffff526b9bff9dff93ff8ea145ff34ffc7ff1c82ffffffff395584ffbe4bffffff63558dff43ff5aff57ff87ffffffff4b3e4fff57ff3dffff5755ffadff43ffffa2ff579146ff96ffffffffff57ffc74b2e97ff9dffadffc4ff3dffffffff4fadffaa]

private lemma ok0 : checkCert 0x3004c000400000000000000000000000 0xcc0b0010000000000000000000000000 9951 10 code0 = true := by
  decide +kernel

private def code1 : List ℕ := [0x3c45ff26ff30ffff9446ffa3ff06ffa0ffff9ea2ffa4ff1bff1dff2fff4fffffa0ff42ff91ff9aff4fff9effb5ff24ff21ff9cffff4045ff8dff46ffa4ffffff469ca2ff23ffc5ffffff914031ff94ffb082ffffff3b452eff4effffffffffadff98ff8dafff36913b43ff92ff78ff35ff51ff41ffffffffffffa24196ffa193ff98a5ffffff9996ff1fff43ff9eff94ffb3ff42ff9390ff2dff51ffffff99ff8d50ffa4ffa382ffa8ffffff42ff3b9385ff784dffffffffa98f31ffacff90ff55ff3fff4fff46ffa1ff51ff91ff41ffffff91ff82a3ff9eff41ffffff41a68fff92ff28ff515084ffffffffffff9852ffa3ff998dff823cff74ff464d8e5d5b, 0x3bffff74ff5c3dffb3ff3cff9effffffffff933fff99ffabff3dff4bffa498ffffff9cffab6680ff463cffa8ffa0ffffffa6a75cff9259ffffffff983e2fff43ff40518fffffffffff323d98ff52ff3bff1eff04ff0dffabff28ff9259ffffffff9eff43ff8d98344dff2bffffff2bad51ffffff4dff8d99ff82ff85ff91ff3bffabff8fff92ff5140ff3fffffffff8259934cffffff8fff948dff43ff91ff85ff92ff04ffc1ff1effabff4c5cff4f42ffffffffff438793ff92ff854dffffff9385ffb5ff28ff82ffffff435191ffd6ff1bffa7ff87ff98ffffff82598fff8d84ffffffff434d85ff8dffa7ff8f5c504effffff3142ff55ff23ffffff8dff93, 0xff2aff0effb5ff2effb0ff42ff3bffffff933c59ff38ff3d3f52ffffffffffa6ff98ff9c8fff9bff85ff873c4bffffff3c964dff16ffafff3bffffff9eff4559ff43ff40ff90ff55ffffff8da44dff4bff9c52ff2cff28ffa2ff3e66ff5180ffffffffff5140ff9891ff923eff59ff80ffffffff948d5cffffffffff9e59ff4d93ffa7ff943c80ffceffa2ff84ffff9c98ff46ff55ffffffffff9994ffa398ff9e4dff66ff5cffb574ffffff94ff4398ffffff94ff808dff82ff91ff51ff84ff43ffffff99984dff9bffff9435ff0e3cffa2ff1dff45ffa8ffa0ffffff82ff93ff84594cff463ba4ffffff66a9ff35ff91ff82ff74ff93ff9cff4cffff74ff43, 0xff66ff5cb18fffffff4d56ff5cff5093ffff505aff43ffffffff8f56ff3bff3eff92ff9e91ffff96a1ffb0ffffffffff9391ff995052ffff4c66ffb7ff92ff45ffaaffc5ff32ff43ff3e55ff4bff25ffff4fffb03d3f85ffafffff3cffffffffacffa999ffaf90ff87ff43ff41ff21ff85ffffffffffff8d9c304350ff3b5affa6ff94ff2e4dff20ff45ffffffff999350ff96ffa3ff9bffacff15ff20ff43ff4156ffabff8fffffff8fff4d5a4cff2bff3fffff90ff40ffffffffffa09993ff82ff8da44dffcfff1dffb3ffffffff82ff933c4dff43ff8fff4250ffffffff938fffa4ffb6ff50ffabff8dffb33cff4c59ffffff9950ff3effffff2d3cff3e45, 0xff993fff5dff65ffff93ff41ff44ffffffff999890ffb5ff934dff65ff2fff17ff53ff5dff9fff358dffffa2ff9385ff5180ff745055ffffffa752ff50ffb6ffabffa0ff32ffbcff9cffb2ff91ff2eff9eff42ff66ffffff4b905cff8effa8ffffffffffff93a0ff9182ff9eff4bff1d66ff3e4cffffff3e3c50ff92ff32ff94ffffffff3e904bff50ff565cff9641ffff5cff50ff4635ff78ff40ff74ff43ffffffffffffff823eabff56983c52ffffffffff385641ff3b84ff8d4cffff3340ff35ff96ff92ff78ff32ff7445ff5affff523dffffffff9940a6ff94ffffffff4da3ff905084ff82ff25ff3bff42ffffffff5c964dff45ff4bff3cff4666ffff, 0x6bffb782ff96ffb2ff29525dffffffffff3948ff9facff3793ffffff92c6ffa1ff9fffb0ff84ffffffffb09d52ff91ff849eff34ffffb4ff9d9aff3fff93ffff93b6ffa2ffffffff464239ff33ff37ff3fff3aff5dff8427ffffff9aff9993ff843590ffa4ff1affffffffffff4035ff52cb93ff9f39ffffffab92ff90ff9e91ffbfff4d43ff4cffffffffac9eff9aff3eff4cff3fff53ffa6ffffff9fff9d42ff5690ff65ff27ff33ffa239ffffffffff9dacff9eb3ffa6ffabffb29399ff4effa4ffffffff99a4abff93ffa2ff9f9182ffffff44ff919fff5dffb2ffa4ff9eff9dff925185ffffff9699ffb7ff35ffffffffacad9cff42ffa6ffa7ffa9ff96, 0x9e9166ffffff44435a85ffffffffffff66aaa748ffffff9e48ff44ff56ff3fffcfff94ff96ff21ff3dff2bffd0ffd9ff9aff27ff5a85ff59ff4fff4bff4390ff51ff3aff9cff74ff4cffffffff42ff9052ff3fa18dff35ff82ffb58065ffffffff9d9a90ff93ffafff91ffffff3aff52ff8293ff84ff4eff34ff39ff65ffa4ff27ff91ff43ff92ffffa1ff924dff10ff4c9effc0ff96ff51ff2affffffffff82a283ff9e91ff93ff53ff2fff44ff45ff37ffb7ff98ff27ff90ffffffffa1ffa493ff91ff9cff9246ff3aff2affffffff83399151ff29ff9eff37ff2f84ffffff3f90ff358dffffffab5199ff96ffb2ffff9effffff99ff9e91ffa9ff9cff46ff, 0xffffffff489aff9d90ff8eff8dffafffffff5682ff84ff3fff5aff7494ffb6ffb5ffffff8e48ff84ff30ff44ff52ffa19e53ffffffff44ffab99ff9dffafff43ff9190ffffffadac96ff21ffffffff9da644ff92ff9eff17ff2aff21ff4bff6bff19ffbaff12ff1cff1bff2bff78ffffffffaa904094ffff4491ffd9ff8284ff46ffffffff9dff31ff399053ffffffffffff51ab9e909dff91ffff376bff34ff9fff53ffa244ffa4ffffff31ff44ffa2ff51ff4390ff3a4852ffffffffa89182ff444cff27ffffffaaff9d99ffa1ffff9eafff1bff9fff43ffc5ffffffa6ff569a53ff84ffffffa13952ff2bffffff56ffa13fff84ffafff99ffa2ffa0ff9fff, 0xffff39824dffa7ff31ff8dff59ff80ffa4ffb2ffffff3f40ff4d43ffff2951ff3effffffffffa129ff9dff519085ff80ff93ff8eff53ff4dff3fff8d4452ffffff9353ff4dff80ff3effffff854451ffa7ff8d4cffffff998eff90ff46ffa0ff98ff3fff13ff0dff23ff96ffff96ffffff53ff40d3ff96ff37ffac90ffffffaaffa1ff9e3f91ffbd85ff59ffa7ff8dffffffffffa185ff3aff4bff27ff43ff30ff3fff394dff4540ffffb5ff5248ff51ff3e8066ffffff668dff82ff4dff80ff53ff83ff4cff59ff41ff3effffffffffff99404d988d74ff92ffffff923eff52444e42ffffffffffa690a1ff5284ffa2ff5aff35ff9eff9dff4cff3dff74ffa8, 0xffff56ffac82ff44ffff5643ffabff28ff66ffffff4456ffa6ffabff99ff96ffa2ff82ff43ff4bff45ff33ff2fff9f90ffffffffffa140a05694ff3e85ff8e9d34ff51ffffff9385ffa8ff83ff1cff32ff8dffff8531ffa1ff29ff92ffc4ffffff90856bff28ffadff33ff37ffafff45ff91ff5dffabffff3fff4d43ffffffffa1ff96408dff9d74ff11ff59ff41ff4bff2bff51ff9eff2affffffffffff3590408523ffbdffc8ff59ff43ff37ff3fff41ff31ff27ff28ff51ff74ffb5ffa7ff98ff91ff8dff8048ffffffffff3148ff918590ff51ff74ff53ffa7ff3fff92ff94ff80ff8d44ffffffffffff3990ff939dff3f53ff98ff94ff96ffa119ff29ff, 0xff414e4fffffffffff29ffabac85ffffffa89890ff8356ffffffffffff99acff93853f5666ff1affa2ff2aff3dff3eff4bff8eff74ffffff8552ffff85ff56ff3943ffff8d27ff41ff9fffa2ff18ff36ff4bff83ff92ffa6ffffff5290ff805aff32ffb5ff7444ff33ffffffff9e93ff94a6ff4cff59ff9cff98ffff4d74ff5dff28ffffff4d985aff20ff78ffacff8effffff4dff594c52ffffffff93ff998dff91ff9eff8e48ff46ff4cff3e66ffffffffffffa656854393ff90ff4bff6bffabff8eff5dff66ffff4452ff59ff45ffff804cff7896ffffffffffffaeff35ff9948ff4093a0ff98ffffffa0ff988294ffb6ff37ff28ff44ffb8ff434eff90ff, 0xff12903aff52ffb2ffa350ff35ff98ff8eff845cffffffffff92963affa65cff93ffffff854d3cff23ff28ff94ffa4ffff9174ff31ffa3ffffff47ff4d9643ff35ff98ff8e5a5dffffffff99ff535093ff65ffa4ffa1ffffffff529e93ff4dff99ffa5ff43ff94ffa2a3ffffffff3c9cff42ff444dff3fff74ff37ff3eff48ff6bff38ff53ffffffff56a799ff4165ff31ff3dff3a90ff51ffffff53ff5db3ffffffffffff423c52ff5093a4ff9699ffb8ffc3ffd9ff45ffaaff65ffb6ffadff9fffffffff944d2ea1ffff2dff396bffff4451ffa68580ffffffff94ff43855cff80ff84ff52ff82ff87ff5aff56ff40ffffffff3f4398ff5dff5242ff53ff48, 0xffff9ea1ff935039ffffff9e504153ffffff43ff3c85ff84ff90ffffffff904084ff9865ff1dffffff9184ff42ff96ffffff831fff93ff9c90ff0dffff43ff9640ff9fff78ffff96a4ff3744ff82ffffff9690ff82ff98ffa4ffa0ff78ff8453ffffffffff9939ff9285ff9eff25acffa3ffa7ffa4ff2dff74ff96ffa1ffffffff9e9182ffffff8539ff91ffa193ff1cffb2ffa4ff96ffffff3f99ff393cffff29a7ff3852ff0dffff99ff9198ff27ff35ff28ffffffff3cffa193ff9039ffff3aff90ff8291ff53ff358450ff32ffa8ffffffffff9143ff9f85ffffffffffa5ff9fffa2a6ff43408590ff94ffffa8ff9293ffa796ff74ffffffffafff93ff85, 0xa2ff96ff90ffa8ff2eff5cff94ff47ff43ffffff9048ff3c3dff4bff1effadffffffffff90399d4dff47ff48ffffff489250ff4bffb63affff9091ff4cff40ffffff9690ff43ff31ff913fff2b5a85ff19ff98ffffff33ff3c52ff35ff46ff65ff6bff48ff5aff4cff5cffffffff9fff52a2ff9d90ff28ffbeff5affacff98ffa3ffff98b1ffbdffafff25ff35ff4cffffffffffff853c5290ff87a1ff9aff83ffa3ff46ff28ffa8ffa0ff25ff8eff74ff4c65ffff9048ff78ffffff3f9099ff8231ffff9050ffffffff3aff405cff5690ff98ff36ff74ff9eff52ffffffffff9a934c9dffa1ff3f2dff78ffafffffffff3e3c52ff3fff28ff4c42ff84ff48ff, 0xffff46ff40ff4365ffffffff5299ffa150ff2dff32ff43ffa3ff45ff31ff3cff91ffffffff994029ff31ff4cff9465ffffffffb1a165843fff51ffffff90ff9dff87ff91c1ffff94ff91ff9d84ffa3ff9fff1bff92ff9344ffffffffa69a50ff34ff4bff40ff25ffb3ffb0ff9dff92ffa3ffaaffadff6bff2dffffffffa6a2a1ffc1ffb3ff99ff92ffbfff87ffffff3d399dff84ffaaffafff9fff48ffffffffac3aa1ff9dff99ff915090ffffffff36ff47a493ff92ff90ff39ffffa4afff4bff87ffb3ffb0ffff35ff2650ffffffa3964dff2bff48ff9f43ffff47ff3aff35ffffffffa190ff94ffbf23ffb3ffa3ff92ff839dff4c515cffffffacff9293ff, 0x5053ff5cff5a999385ff41ffffffffa8ff968fff42ffa0ff4effa2ff9345ff43ffffffffffffa1a24496ff9aff4285ff4e51ff50ff41ff8dff94ffff96ffa8ff4e74ffffffffaaff8fa896ff9aff9cffffffffff969345859effafffe6ff94ffb5ffff3147ff34ff9bffa1ff74ff39ff41ffffffa8ff9e85ff43ff94ff7444ff8dff99ffffff9aff74ff43454e56ffffffffff3e934882ffffff38a8ff5184ffab59ffffff3dff48ff433f5a914cffffffffffffa13fff9d9bff876584ff93ff41ff91ffffffff4dff3dff879d2dff34ff41ffd7ffa55cff74ffa4ff42ffffffffffffa09d404d39ff31ffff9d78ff47ffb0ffffffff3c34ff40ff1c4dff4350, 0x51ffa9a5ff99ff3cffffffb09d53ff37ff65ff39ff9eff5687ffffff4d82ff43ff56ff80ffa1ffff849eff5affa59f94ff83ffabffffffffffffffffa8b19666a93fff3dff5265ff45ff47ff87ff42ffa5ff4effb8ff34ffff96ff43ff3d5cff3bff5affffffb1ff843fffffffff9f66ff84ff3dc753ff1dff33ff34ffb7ffb9ff45ffffff44ff4743ff965cffb8ff5a39ffabffffffffff3e9d53ff9640ffffff9f9d9affabff2fffffff404452ffb8ffa3ffcbff9eff4351ff808fffffffffff435c458fffb0ffa4ff3bffffff663d53ffff435aff37ffffffff823db9ff56ff45ff43ff5cff5a39ffffffff523fffa2ffa4ff6bff2bff94ff56ff40ffa3ff, 0xff9effffff403ea8ffa0ff6b31ffffff6b424dffb8ffffffa4a8ff9346ff32ffffffa89aff46ffffffff3e3b59ff66ff3cff42ff5c93ff74ffffffff9cff513b52ff3eff5c94ffff935aff6b4effff96ff94ff93ff53ff52ff4dff34ff1eff46ff37ff5a44ff78ffffaaffa4ff8fff65ff52ff66ff45ffb9ff9effffff2d5280ff46ff82ff84ff3effff5cff454effff3f42ff6bffff56ff44ff4dff82ff84ff5c9dffff4451ff1fff50ffadffff40ff5239ff3343ffa1ffffffffffaaffa2445c51ffff44ff4066ff47ff45ffffff66a3ff529eff5affffb1ffa8ffa1ff99ff51ffa5ffff425cff80ff5affa6ffa4ffa2ffffa2ffa5b5ffffffffffffa2449d, 0xffffff969d3c83ff26ff4440ff5c3dffffff26ffa282ff9eff90ff2eff5cff48ff50ff3cffc3ffad2b39ffffffffffafffad9dffa29effacff44ff8339a1ffffffffff9e302e80ffffffff94a1ff9fff9dff46ff235690ff08ff4effaeffa4ffffffff6b90ff3087ff83ffa3ff8fff3fff93ff3bff1eff4eff9fff993cffffffff3f3b3cff8f78ff4bffa0ffffffffffafa19dff6b90ff93ff9fffa3ffa0ffceffffff9dff93ff9fff995682ff4eff4bffa240ffffff39ff8f6548ffffffff8faaff4056ff4bffb05c3153ffffff4dff90ff34ff3cff80ffffff834748ff3bff142effffff4dff94ff484324ff505a85ffff3eff99ff9effffffff935240ff66, 0xff5dff3fffb6ffd0ffc8ffaaffabff8fffff47ff4dffa2ffafffabff9d2effffa14bff50ffffffffad96acff93ff50ff8fff9dff44ffff9f4dff84ffa2ff3eff30ff3dffa4ff4bffa3ffffffa231ff44a5ffff44b343ff4effffffff4d833aff44ff40ff38ff94ffffffffffa290c3ff0d44ff39ffb6ffa0ffb29dffffffffb2449d8fff47ffffffffad3affb2ff4496ffffff4494ff90ffad9dffbeffbaff8f42ff4bff4e515cffffff9382ff6bff56ff16ffa3ffbaff2cffa2ff66ff2eff3cffffff50ffa25dff3b2bff48ffff65ff99ff9dff94ff45ff2dff8fff3eff3fff30ff24ff87ff96ff93ffb1ff2eff5cffffffff909dff933cff99ff3fffa2ffff, 0xff26ffff9444ff83ff48ff46ffafffffff9e8250ffb0ffff933bffffff9699ff434dff393fffffffff938229ff3bff38ff51ffa2ffffff9f94ffabff91ff93ff96ff8f43ffffffff43934245ff4effffff5196ff434dffffffffff42a48093ff91ff90ffffff3bff436babffffffab9665ffc3ff9fff8fff39ffffa484ff513cffffffff94ff43964d78ffff9effa5ff91ff96ff90ffb9ff40ffffa493ffff91ff93ff9643ff9fffa3ffffffaa91abff45ffff4337ff8f44ffff93ff91ffffa0ffa38fffc5ffc3ffb9ff34ffa4ffa5ffa2ff9fff99ff4dffffffffffa0423993ff91ffa1ff21ff8fff10ff843aff65ff44ff38505dff3dffffffff9644ff9145, 0xffafff45ffff5184ffc0ffa9ff98ff59ffb6ffa3ffffffafa7ff998dff9fffffff4046ffa482ffffff51ff8da037ffff51ffa3abffadffffffff3bffabad9aff93ffb2ffa7ff44ff84ffa4ffa0ff78ff3fff8eff5cff96ff9e435dff48ff66ffff40ff44ff38ffffffa4ff84ff8d48ffb8ff3fffa0ffabff51ff4259ffb6ff83ff5cff5a4effffffff3f40c0ffb8ff51ff43ff3aff5dffa0ff78ff50ff5cff98ff44ff848f91ffffff1c31ff91ff48ffffff9dff96ff1cff78ff3cffafff29ff94ff84ffccff48ff9f3bff13ff38ff46ff23ff99ff04ffff94ff29ff4831ff9151ff26ff33ffff31ff4339ffff8f47ff93ffffff483145ff34ffff40ffa9ffa1, 0xff82ff9effff80ff78ff4842ffa2ffb8ff40ff9fffa0ffb6ffb0ffffff385dff4465ff6bffffff565dff8fffa7ffb3ff9eff87ff4eff66ff98ff42ffacff84ff44a9ffffff9a8fff4eff8051ffffffff93ff4690ff98ff4b20ff84ff83ffff394dffffffff4dff934299ffa3ff8fff3bffff93b2ff5affb1ff6b40ff2effffff994d5cffffff4d98ff38ff40ff48ff5cff9cff5a4eff2aff78ffffffffff6b3193ff46ff90ff4053ff5cff2eff2aff96ffa5ff78ffff3cff3945ff37ffe2ffabff48ff38ff5144ffffff3b9aff93ff39ff46ffa0ffabffb6ff82ff9e43ff509dffa1ffffffffffffb25184c1a1ff46ff93ff9effffff90ff51ffa0ff46c1ffb8, 0xffffff3dff48ff9a8fffa4ffacffa7]

private lemma ok1 : checkCert 0x3004c008000000000000000000000000 0xcc0b0010400000000000000000000000 5903 9 code1 = true := by
  decide +kernel

private def code2 : List ℕ := [0xff3fff56ffffffffffafb3a1ff9fff96ffba85ffffff40a2ff56ff42ff9effb0ff82ffffff53404bff9cffff4451ff5a9dff59ffffff9d48ff9cff5631ffffff9fff4346ff15ff20ff9eff23ff52ff59ff4bff56ffffffffaa9748ff403fff17ff35ffb5ff47ff31ff99ffffff36ff529eff32ff4653ff2b66ffffffffa73f48ff52ffb9ff9eff9998ffffffad9fff41ff51ff9957ffffff42ffa685ffffffff9e48ff44ff51ff9f4252ff4fff36ff9affffff524250ff57ff35ff9c6b90ff81ffffffff36ff3a4bff5366ffff4831ff41ff94ff2bff43ff44ffff44ff905aff96ff4cff50ff56ff37ff98ffffffff4952ff664b54ff35ffffff97563f8d8055, 0xff519fffd1ff31ff20ffb9ff97ffccff54ff33ff3fffa1ff83ffffa0ffa8a2ffadffffabff9fff33ff51ffadff8396ffc6ffffff4cff40a282ffffff9fffa9ab84ffffff52ff9abcff9effff9effa1ffafff3fffffa283ff36ff97ffa7ff49ff99ffa0ffacff1cffffff4ba7ff9effbe42ffffff9eff49beffacff9aa6ffffff359eff26ff9dffb7ffc5ffa6ff49ff97ffa7ff3f5648ffb0ffffff99abffadffb3ff9fff9dff51ffa1ffffffff4342ff5636ff9949ff15ffafff4bffffffffff49432656ff46ff313fff5240906685ffffffa7ff9a99ff5affaaff96ff9effff97ff9eff53ff44ff43a2ff47ff29ff31ffffffffffaa99ffa297546bffaeffa6, 0x97ff31ff6bffd6ffc6ff3fffa0ffffffff499f349eff12ffffff3049ff40ffff4344ff21ff0bffc1ff2bffff393152ffffffffff42529eabff9fff33ff6bff15ff40ff53ff3f50ffffffff449fff97ffc1ff27ff28ff3affb9ff32ffd1ff4943ffc7ff31ff09ff21ff54ff33ffffffff42a7ffa1ff5444ffadff49ffa9ffb1ff3a6b91ffffffa2a1ff43ffb0ffd9ffa6ff23ff2bff33ffc9ffa8ff9dffc1ff31ffa9ffadffaaffbfffb7ff12ff91ffafff3aff6bff53ffffa7ff53b4ff3dff27ff28ff3fff9094ffff51ff48ffa1ff97ff9eff90ffffffff43409744ffd9ff91ffffff9e4750ffa2ffffffffb0ff9e97ff4b35ff51549284ffffffa8a7ffffa8, 0xff30ff9effa7ff4fff43ff53ff39ff32ff41ffa0ff47ff3eff27ffffffff9e204450ffa890ffffacff50ff3aff30ff3eff3492ff46ffffff4999ffffffffa7ff9e44ff42c4ffbaff40ffffffff3953a9ffbdff97ffb3ff43ff15ffa6ffa7ffffff97ff37314456ffffff42ff561d50ffadffc7ffff424fffff9e27ff3e90ffb1ff3affffffff49ff995653ff35ff33ffb7ffb1ff2fffafff37ff40ffadffc7ffa1ff30ff27ff47ff4fff3a9248ff94ffffffff39ff44ff4956ff4090ffa2ff4c4bffff94ffffffff4899ffa29eff91ff31ffb7ffffffa09994ffbfffb235ffc0ff52ff47ff50ffc7ffb1ffafffa7ff4affa9546bff78ff3fffffffffa6a89fff, 0x37ff1cff33ff12ff2aff43ff51ff91ff493fff57ffffff4b97ff51ff8dff82ff40ff52ffffff524b49ff24ff3dff9affafff91ff98ffffffff9c4451ff9effa06bff2354ffffff52a1ff9aff545a94ffffffff409953ff44ff30ffffa0a2ff41ff54ff49ff29ff31ff5affff37ff39ff51ff4bff1dffc9ff3dff21ff23ffd1ff5aff34ff09ff33ffff43ff53afff97ffff56ff9affa79fffff9f31ffffffff9e5348ffffa7ff97ffb9ff9dff3dffafff9fff16ff23ffd974ffffffa7ff9e34ff44baffff5183ff82ffffff39ff3144b0ff96ff50a290ffffa0ff48ff90ff5aff51ff47ff23ff2bff33ff3191ffc8ffffff99ffa996ffffff37ff31ff3544ff33, 0x9fffff38ff54ff3bff29ff35ff9f5dffff2b3aff59ff9a94ffb6ff4cffff9dff99ff5680ff36ff4aff48ff81574fffffffa8ffa2ff4497ff90ff83ff9bffaeff9cff78ff35ff3dff9fff96ff92ffffffff84909bff97ffffff9a488eff33ff32ff30ff963fff6bff74ff82ffffff8d48ff90ff8effa8ff98ff66ffbdffffff54ff5192ff906bffa1ffffff8eff3d66ff52ff47ff49ff3eff33ff32ff44ff56ff9cff92ffff56ff8eff66ff9affc5ff83ffb13fff4aff6b5399ff57ffffffffffffff51529b90ff40ff4c44ff9fff30ffa2ff33ff8dff53ffffffff4253ff445246ff35a1ffffffff445184ff46a8ffffffff5390ff51529affffffffa99b40ff, 0xffff4bff3fff4994ffffffff40ff495194ffffff999485ff1affb2ffa3ff9cffa5ff96ff836bffb4ffb6ff81ff8054ffffffffff2e49ff3fa23bffff9e83ff28ffff3f50ffa6ff29ff59ff23ff2bff24ffa1ffb4ff45ff42ff44ff4aff90ffffffffa25385ff97ff2bffa3ff91ff80ff49ffff993bff29ff16ff45ffffffffffffff85ff90a7942038ff44ff2933ff45ff3aff3cff53ff3bff5140ff4a52ff47ffffffff978538ff53ff3bff96ff80ffff2dff44ff69ff4aff19ff9aff53ff3840ff45435dffffff9144ff50ff46ffffffffaa2e84ff46ffffff912eff82ff8eff42ff4654ff3eff34ffffffff90ff2b69ff8eff1dff9bff9182ff5452ff74ff, 0x42ff33ff3cff91ff9dffbdffafff9bff31ffbbff24ff9894ffffffffff51ff91af3fffa8ffa5ff4bff45ffd784ffffff45a1ff82ff3f49ff9affffff3f8453ff50ffacffb6ffb2ff42ffa3ff99ffffff90ffffffffa79091ff49ff9994ffc3ffcaff53ffb6ff35ff4affa33fff4285ff96ff836bff81ffffffffffffac85845144ffffffff4094ff9197ffa0ffb2ff92ffc0ff46ffb4ff9cffb1ffff85a3ffc5ff50ff333fffb9ff9aff96ff83ff53ff45ff98ff8143ff80ffffffffffff9b2bff43ffb838ff80ffa3c1ff6b94ffff9640ff81ff83ff37ff50ff1dff45ffffffffffff90a194313cff40ff8153ff4affb6ff98ffffff385149ff16ff4b5256ff, 0xff31ff2bffa8ff3effffffff3b485453ff51ff50ff15ffafff23ff39ff69ffffff8d3bff9eff9dff8f80ff4659ffffffffffffaa973b8594ff9aff3affabffb8ffa1ff48ff50ff69ff9cff91ff9bffff30ffa1ff85ff43ff9affabff20ff50ff69ff9cff83ffb0ff24ff34ff91ff48ff40a2ffffffffffa3b043ff48ff8f49ff20ff51ffff3f44ff23ffb9ffa8ff838eff56ff4a5affffffffff99ffa9ff46ff81978fa8ff69ffffffff469443ff50ff54ff7853ffff9d80ff48ff47ffffff46ff78ff47ff94a891ff5a574cff92ffff84ffffff3aff3cff46ff3bff5053ff49ff2b52ff51ff4bffa8ff91ff32ff4cffffffffffff49a7ffa138ff904bff40ff, 0xff53ffa3ff99ff96ff24ff40ff504785ffff53ff48ff9aff96ffffffff383fff99a8ffffffff49ff433fa840ff0cff24ffffa052ff18ffff9e48ff3cff16ff23ff50ffb8ffffffff4938a8ff50ff44ff4084ffff9d54ffffffa8ff539e32ffa5ffffffff49ff43a8ff549e788fff9cffff819bffafff46ffffff433fff6bff44ff78ff84ff82ff9eff9b91ffffff5453ff8fff9aff848dffffffffffffa69739ff12ff3c3fff87ff9eff24ffa5ff41ff9dff4584ff91ffffffffa9ff911dff498443ff46ff96ff28ff9aff99ffffffffff85ff49a0843fff99ff87ff24ff3cff28ff4434ffa3ffff40ff385294ffffff9487ff4880ffffff3b48ff94ff9aff52, 0xffaba041ff83ffafff82ffc0a2ffffa042ffc7ffa3ffb1ff21ff50ff3cff30ff99ff3affc8ff51ff96ffb791ffa4ffffc1ff9eff9fffa0ffffffb3b4ff9fa1ffb7ffb1ffa9ffaaffff40ff38ff44ff30ffffff40b343ffaeff84ffb4ff24ff90ff96ffa9ffc4ffffff74ff244453a2ff91ff29ffffffffff433840a2ffb7ffb4ff49ffffffffa4b39799ffc7ff966b94ffff53ff948f5dffffffff942f40ff6bff4aff1dff96ff8fff25ff4954ff3dffffffffff4443a290ff2eff3cff14ffb2ffa1ffafff5dff51ff41ff34ff99ff3affffffffffffffa1c080a244ff3cff9a2aff4b94ffa3ffaeff20ffc8ff91ff96ff54ff50ff24ff405affffff4490ff9a, 0xffffff9982ff3154ffffff9044ff54ffa1ff30ff2e5aff4aff6b4749ffffff43ff53ff99ffa7ffb6ff9a90ffffffffff4ba79dffa1ffafff80ff66ffbdff40ffb5ff34ffb7ff83ffff43ff8fff9d9fffcaff50ff16ffff9eaeffccffff5399ffb1ff9aff29ffceffff4396ffb2ff4139a9ff6bff33ff91ffffff399dffffff9d43ffcc51ffff9d49ff37ff9aff29ff34ffa7ff6bff4b94ffff2bff43ff37ff33ffc0ff3cff30ff05ff9aff50ffc7ffb9ff42ffffffffa2439fffa153ffff433bff83ffffff80a251ff46ffb7ff96ffffffff43a297ff9fffc0ffa0ff74ff42ff50ff46ff9aff3bff49ff51ff38ffd5ff29ff34ffb7ff83ff9639ff99ffffffff, 0x37ffabff5aff47ff9ea1ffa4ff50ffff408f44ff48ff8191ffffff9a87ff90ff6bff91ff8fff3eff45ff42ff38ff84ff46ffffffffa39d3cff3859ff4bffff5156ffffffff993b54ff45ff4aff44ff50ff1bffa9ff69ffffffff31439aff44ff54ff3b5aff66ffa1ffff31ff99ff9aff8356ff59ffff5dff3cffffffffa2a383ff3bff97ff8f9aff37ff4bff42ff56ff84ff99ff44ffffffff82a756a1ffffa9ff44692b8dffffffffff8e3b9aff6997ff56ff44ff4bffa1ff48ff99ff33ff87ff83ff53ffffffff51a144ff34ff3cff50ff98ff3b5affffffff94909aff84ff96ff87ff99ffa2ffb2ffff4838ff9fffa0ffffb346ff3dff30ff4aff699d39ff, 0xff74ff9eff33ffac5dff57ff50ff48ff9dffffffffac4524ff5affff5aff90ff9d3cff1bff0eff3eff9cff6bff66ff2effff40ffa2ff8d48ff3d53ffffff2bff8f80ff56ff53ff8dffffff8dff90ff39445dffab46ff84ffffffff3eff8e8dff9eff90ff9453ff51ff82ff83ffffffffff3944968dff3cff33ffd1ffc7ff2bff9effff9084ffabffacff9fffffffb0ff8d31ff9f835dff4bff456943ffffff483147ffffffffffffac403b9a43ff37ff51ff9fff50ffffffffab82aaffa499ff84ff8fffffffffa05156ffa7ff9094ff57ff9effffff40ff9490ff54ffff51b8ff42ff66ff9dffb2ff9fff84ff1dff45ff47ff5aff9effffffff2b45ff4194ff, 0xffffffa194ff8dff54ff40ff56ffffffff51a2ff9840ff8eff9eff54ff50ffffff8e468dffacffa1ff39ffa3ff8f5dff84ff9bffffff5769ff8dff40ff48ffabffa3ff9bff8fff56ffa144ff4affff39ff9effffff87ff83ff944653ff6bff3bff8effffffffffb39dffa99094ff3944ff0fff41ff84ffffff9b84ff4569ff4aff54ff403dffa7ffffffff38ff8f80ffffff9651a3ffc9ff2effb1ffbaff9cff11ff12ff23]

private lemma ok2 : checkCert 0x3004c020000000000000000000000000 0xcc0b0018400000000000000000000000 3749 9 code2 = true := by
  decide +kernel

end G14Leaf_H2_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact G14Leaf_H2_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H2_H1.ok0
  · exact G14Leaf_H2_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H2_H1.ok1
  · exact G14Leaf_H2_H1.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H2_H1.ok2
