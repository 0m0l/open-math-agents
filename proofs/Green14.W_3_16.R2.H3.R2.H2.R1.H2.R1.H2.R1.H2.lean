import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H2_R1

-- Credit: @GusEllerm

namespace G14Leaf_H2_H2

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
private def code0 : List ℕ := [0xff49ff4fffb5ff91ff34ffd0ffffbc54ffaeff40ffffffffffff16a7ff515441ff3eff4fff47ff49ffadff5affbcffa1ff63ff1438ffffffff384363ff69ff5b4cffff5b30ff55ffff4f34ff9fffa4ffffffffbb3bffb351ff4fffffffff3eaaa5ff96bfff69ff5affa4ffa1ff5b9dff53ffffffbcffa4ffc3ffa243ffff5397ffd2ff69ff55ff5a93ff9194ffbaffffffff3eff4c51ffb4ffa5a3ff14ffbcff87ff93ff2aff40ffa1ff34ff3cff96ffffffffa1ffa651ff95ffb4ff9dffbc40ff3cff14ffff935cff5aff3b94ffffff51ff4094ffb9ffa3ffa1ffa5ffff514cffb6ffc8ff48ff34a0ff91ff83ffa48eff9effffffa2ff3c48ff94ffa064525e, 0xff94ff5bff35ff9dff958effffffffffff9acfff518345ff9fff27ff9dffa9ffbdff95ff9755ffff48ff45ff51ffb5ff38ff3143ff25ff39ffffffffffffffffd258a1ffad9acfffa54525ffbdff51ffffffff56ff87ffbaffa8ffbdffa59affa045ff4843ff9dffb74fffff8e69ffffffff434051ff4f5ba7ffffffff4045ff2effadff1fffb9ff42ff9dff95ff64ff1cff3155ffffff9143ff5550ff97ff41ff5bffffffff1f45ff3cff43ffff9442ff19ff18ffc7ff9fff9753ffffffff9faa2eff8e48ff38ff13ff34ff5bffffffffb0459aff48ff3c503eff69ff5893905cffffff5bff63ff9a3cffa0ff8fff51ff95ff2effffa5ff97ffa2a4ff3eff47, 0x4356ffb0ff92ffa6ffa0ff63ff50ff38ffff26ff914fffb7ff94ff3545ffffff9aff9545ff4339ff19ffc5ff8fff9fff97ff2effffffffff263839ff434fff56ffffffa8ff832fff435548ffffffff3948ff3dff94daffff4856ff13ff26ff50ff45ff4fffffaaff9a43ffa451ffff3eff4369ffffff43515bffffff9f53ffffffffffff63ff954051ab43ff94ffa4ff8fff9fffb7ffff3eff55ff4348ffffffffa653ff43ff3c40ff6450d3ffa1ffffff3153ff55ffa8ff9fff94ff3cff39ff69ff58ff25ff26ff4044ffffff6448ff43ffcf4f9dffffffff51a1ffb3ffa6ffa983ff4fff39ffa8ffa4ffcdffb7ff48ff55ffffffa955ff4f91ff69ffa0ffc5, 0x31ff25ffc3ff2aff48ff9fff918affffffffffa56348ff93ff42aaff8eff3cff87ffb5ff91ffb3ffff51ff3c9affb2ff26ffff51ff92ff93a0ff2affc0ff40ff50ff9fffffffffffa7a0a19aff95ff42ff928aff3e64ffffffffff4f975bff30ff44ff64ff45ffa5ff63a2ffffffff63ff5b4c43ff45ffc7ff96ffa1ff64ff38ff09ff14ff35ffffff45ff3ca54fffff4055ffd8ff69ffffa0ff40ff87ff64ff12ffb051ffffffffff924553ff5540588eff2aff9aff9fffff5bff53ff4fffb5ffa7ffb0ffffff454055ffc6ff41ffc3ff44ff69ffff53ff5bffffffff43a740ff9dff3c3eff2bff3dff35ff12ff96ff87ffa451ff18ff928aff9194ffffffff, 0x95ff93ff345890ffff4944ff92438effffffffaaff9aff6343ff45b2ff39ff91ff58ff69ff18ff95ff2effffff95ffc0ffb2ffb543ff8fff31ffff51ffa8ffa345ffa6ff30ffaaff91a2ffffff39ff51439dff9fff4fffffffffb2a2a3ff53ff58ffffffa8ffb5ff96c3ffa251ffb9ffceff34ff69ffa7ffffff314555ff3cffb8ff41ff4fffffffffa1a251ff45ff31ffa5ffa7ff38ff69ff3cffffa329ffb9ff34ffff58ff5155ffff3a4f9affffffffffa3963cff4c51ff53ff4f5bffff48ff4f918effbeffffffffffff36ff3cffa4b2ffa793ff8e43b3ffa1ffffffa7ffa843ff35ffa4ff41ff3cff5bffa1ffa0ffb5ff53ff4fff9dff4cffadff149aff, 0xff53ff4f78ff28ff83ff29ff40ff48ffffffff39ff4464ff94a1ff93ff95ffffffff9464a7ff83ffc4ffb4ff9a55ffffffa2ff3564ffb448ffffff9aa7ff9dff3cff34ff55ffc5ff35ff944fffffffa7b478ff3890ff69ffa3ffffff4cff3b49ff40ff38ff29ffa7ff4fff55513effff96ffffffff40ff49513eff47ff58ff5bff53ff42ffffffa39eff55ff5bff58ff4c34ffffffffffb1ffa59a4cb83cff2aff96ffffffb2ff3e51ff53ff4fff9eff33ff35ff93ff55ffff51ff535bffffff518f49ff9d9478ffffffb849a4ff83ffffffffffff9d385194ffbcff48ff55ff5bff47a7ff93ff53ff96ff49ffb0ffffffff3ca749ff96ff91ffa4ff55ff9dff, 0x91ff8a55ffff50ff5544ff18ffaaff25ffaeffb0ff58ff92ff40ffa3ff3effffffffffff9733a041ff3effa8ff44ff9dffb1ffb0ff47ffafff9155ff39ffaeffa3ffd864ffff9754ffa5ff3cff4cff6948ffffffa2ff9035ff44ffa8ffa4ff27ff92ffffa43cffd8ff42ffffa4ff90ffa3ffffffffff95b53b2aff41ff47a2ff6351ffffffffffa395b5514cff93ffffffffffa7a190ffa347ff93ffb3ffff9344ffcbff9d55ffffffff91ff51ff4f47ff4483ff9358ffffffa34fff51ff41ff49ffffa355ff2aff9d78ffffffffff9345a7ffa3ffa1ff9dff40ffa9ffffff40ff934758ff95ffafffb35560ffffffffa153ffa260ffa8ff96ff44ff5aff30ff, 0x8e3f4096ff4ca0ffffff4d9fffffff5bff4b219dffbbffa9ff3fff91ff48ffbdff45ffffffffacff682eff9144ff8affffffffbeffad42bdffa7ff9fff91ff9694ffb6ffa8ff5affa0ff48a4ffffff9d96abff9290ffffff5394ff4c97ff78ff505c6055ffffffffff54539affa3ffd3ffc1ff91ffffff34ff3cb3ff915bff32ff3eff38ff2eff47ffd1ff12ffa6ffffffff91a45063ff69ffffffff4ca253ff34ff46ffa7ffaaff3eff47ffffff3e45ffa255ff8fffffffa25663ff6994ffbaffffffff5b344cffa4ff3cffc3ffff9a9eff47ff69ffbeff918a78ffff3cff50ff63ff39ff3bff62ff41ff47ff3eff53ffff9144ffa8ff69ff5890ff92ffffff, 0xff3effffff50a0ffa1ff31ff9fffff509dff2fff21ff456490ffffffff50ff5890acff548066ff78ffffff80ff33ff4cff46ffb9ff54ff35ff83ff5b93ffa1ff31ffffffff93ffa38e58ff9096ffffff9fff5493ff96b2ffffffffacffb39658ff90ff46ff48ff86ff4cabff3effffffffff534436ffab96ff93ff5affa3ff64ff56ffa7ff46ffffffff94ff405bff4b3490ff13ff4cffb2ffa2ffff33ff4c9eff489dffff4066ffffffffff473427ff318eff80ff92ff94ff96ff9fffffffff33a79dff9eff96ffa1ffa9ff9f90ffff4c6642ffffff47ff9f90ff9eff42ff48ff68ff44ff54ff36ffa3ff78ffa9ff80ff4cff9650ffff33494dffffffffffff, 0x93ff4dff4fff97ff9dff5b42ff4490ffffffff9fa766ff93ff4aff51ff8aff4dff90865064ffffffff4ba79dffffffff44ff2e90ff9264ff86ff80ffa6ffffff5aff924458ff46ffffff92ff64449dff40ffffffffffff92aca4ff9d90ff9764ffa642ff53ffffffff4764ffa690ff3550ffffff35ff49ff44ff95ffafffb9ff58ffa1a4ff4bffa3ffffa353ffcbff47ffffffffff93ff909ea4bdffb142ff3effffffa4ff5a9eff909dff208e48ffb2ff96ffff8aff8eff96ffffffffab4096ffffff9d4953ff0dff91ff23ffa7ff4bffffff494056ff46ffff9fff8aff93ff4cff46ff9650a0ff3eff42ffffffff8340ff41acff8eff46ff53ffff9f50ff14, 0xff33ff49ffa1ff8effcbffc1ff52ff31ff3effd3ff4fff91ff5c48ffffffff9e8eff92ff35ff9fffacffabffe2ffaeffcaff95ffa148ffb0ff51ffff8a5cff45ffb2ff52a4ffff9e94ff97ffffff45a1ff95ff93ffffffa7aa97ff4fff31ff94ff9fffffffffffac9f93ff5cff97ff51ff27ffa9ff4fff95ffa148ffff9fff214dff45a4ffffff9e33ffa7ff44ff4f9d9042ffffffff345b84ff66ff53ffffff9e36ff3fff4dff20ff30ff54ff4eff48ffcaff68ffffff34ff484a8aff26ffc0ff3affa2ffa493ffffffffffa18a45a7ffa4ffa2ff9e91ff4fffff4d9aff3eff44ff58ff97ffffff40ff519fff4dff45ff48ff47ff4aff8affffffffac48ff9e, 0xffffac8a48ff52ff8eff581aff5bffffff979354ffb8ff9affffffffffff58a348934792ff4effffffffffa4938aff84ff9effacffa2ff95ff90ff3348ffffff9e9354ff0bff97ff5bff4effffff44ac92ffa7ff5c9dffffffff83ffa748ff4490ff94ffffff8491ff8eff52ff51ff4aff86ff97ffff5294ff83ff581aff3fffffff41ff3391ff9aff3fff51ff47ff44ff3eff97ff94ffff4853ffff3f5bff68ff834cffffffffa448ff66a2ff90ff8492ffff90ff40ff449dffff334d49ffffff4a3effffffff95515cff4dff3fff4740ff4fff41ff3aff33ff36ffbaff9fff9effffffffa99eabffbdff41ff47ff3e30ff34ff52ffffffff93ac9eff9fff9d, 0xff33ff5cff9fff37ffa1ff5350ffffa0ff4349ff2fff23ff4bffff9542ffb4ffffa88eff3a84ff97ff92ffffffffa896ffff3450ffceffc4ffb4ff10ff1cffa6ff84ffc6ffd0ff24ff3aff49ff33ffaaff42ff4840ffffff43ff9a9dffb3ff93ff688eff9eff28ff4a90ffa2ffffffffffff3fff9334ac9e52ff49ffb2ffa6ff96ff9080ff46ff54ffffffffff9dff564bff43ff8e9096ff48ffff43ff4b80ffbdff53ff4dffffff4390ff34ff36ff5cff9fff4d50ffffff56ff964349ff4eff46ffff9254ff4c58ff8666ffffffffffacffa18390ffb1ffa2ffffffff1dac44ff3dff41ff47ff15ffb1ff459348ffffa2ff8eff9e52ff1fffff8e5cffb2ffff, 0xff94ff24ff365cffffffffffff3da4a3ff43445158ff31ff91ffa9ff41ff4dff908eff33ff9effffffffffffffb7ac97a4ffa15c3fffffffff4aff58a4ffac8e5aff47ff45ffff95ff5affffff3fff5aff4aac90ff47ffa9ff9fffbcff80ffb4ff9da6ffb6ff8aff9effffffffa0ff80933f56ff863496ff4effffffff8e9dffa3ff915bff48ffc9ff96ff83ffabff8aff97ffa0ff9aff4cff56ff52ff9fff58ff4dff4549ffffffffa4ff84ff52a7ffbfff17ff41ff353fff91ff86ffb4ff44ff4cff36ff4dff9dff54ff4eff51ff4850ffffffffff933f9aff9dff91a0ffffffa0ff8eff34965cff3eff4eff3affa6ff52ffacffffffffffff309e3f52ff4c, 0x34ff49ffffffffffab44ff5053ff23ff2fff37a6ff36ff9e90ffffffffffc5a644ff49ff4dff45ff54ffa0b4ffc4ffbcff90ffb6ff3cff939680ff916658ffffff4dff43ff80ff58ff5c93ffffff5cff3fff5aa690ffb7ffa3ffff5aff58ff44ff43ff4affffff3f4490ff3dff47ff10ff46ffb7ffa18effb4ffffff4c5c8affffffffff9e9341ff3dffb1ff448e48ffffff3f5484ffffffff3d4dff4fff9f5affb4ff36ff489dff86ffffffffa0ffac4043ff44ff94ff9fff20ff97ffa1ffb4ff80ff41ff35ff4dffa4ff86ffff515aff27ff4fff90ffffffff544d9dff9358ffffffffffb0ffa6b393ffffffffff95acffa4a6a351ff10ffd8ffa1ffdcff9d, 0xff64ffc3ffa7ff3dff3b4dff93ffffffff95a6ff9f44ffd3ffbdffb6ff4bffffffc064ff9affa1ff97ff9fffff95acffbfff07ff439dffffb08effffffffffff313b9fc5ff1fff4344ffffa58eff9effa1ff9dffff8e9affffa632ffa0ff30ffb6ff5696ffffffff4339ff3626ff9f50ffffff9d44ff39ff9fff97ffb6ff50ffa6ffac495390ff3cff4cffffffacff9a83ff36ffffffffff44a843ff3bffacffa3ffa0968effaeffb8ff46ffffa5ff9a87ff9eff9fffffffffff9643448e49ff20ffffffff43ff3b9d8e4dff52ffbaff3affafff30ff4eff3cff54ff4cff9368ffff97ff9dff50ffa0ff68ff2eff38ff45ff4dff60ff56ff36ffbcffb8ff44ff, 0x5bffffffff313b92ff4dff94ff8eff1eff5cff5bff5064ffffff78acff8e605393ffffff60ff8e53ff9fff96ffffffff1e408fff34ff9affacffffffa99f96ffbdffa0ffb5ffffff34ff449fffcfffbd37ffadffabffffacff96ff8343ffff2950ffffff5c2e3dffffffffff26443b9dffa8ffa0ffaaffb6ff36ff64ff8eff87ff50ff39ff83ffffffff2c3aff44acffffff96a583ff32ff46ffa8ffc2ffa0ff87ffffa5ff9d8effdbff3643ff9eff9fffffff969fff8fffa8ff8effa6ff9d3751ffa1ff25ffffff31ff3bffadff97ff43ff25ff3dff60ff1eff48ffffff97aa36ff45ff26ffa8ffbe44ffff448eff9effb6ffffff449d64ffa149ffffff9d43, 0xa6ff43a34dff4affffffffff9543518fffa4ff4affa1ff3cffb05bffffffffa3ff535c45ffa4ff4aff4bff5affff8f94ff2cff3bff39ff9d69ffffb8ffa5ffa6ff87ffa4ffa9ff94ffffffffb34ba68fffb4ff91ff95ff9dffacffa362ffffffffa5ff9d83ffa3536096ffffffffa39651ff4bffa8ff39ff3cff48ff90ff4affacff9effafff53ff49ffff9dff9660ff47ff44ff4fff87ff3b788effffffffffff8e9543ff52ff90ff3b69ff5affffffa6344dff56ff4eff92ffff4d64ffffff943dff4aff9662ffffffffffff94345aff21ff18ffa6273dff46ff40ff4cffa7605bffffffffff44ff4339ff482dff45ff505cff52ff8eff80ff4aff3bffff3b, 0xff4cff4e5cff47ffffffff49629dff60ffffffff40ff344dff62ff68ff4aff49ff4f9d5bff91ff45ffffffff68ff5b49ff95ff4fff9aff1dff289dff9143ffbdffffff69a6ff5bff43ffb0ff51ff29ff3cff64ffffff273c60ff91a4ff47ffcbffffffffa4a1ffa5ff434fff53ff3bff9aff38ffb0ff4dff9eff60ff5183ffffffff60a153ff43ffffff4fb3ff35ffa3ff64ffa1ffff6453ffff944bffb9ffffffa34d60ff4aa4ffffff4dff64a4ffbb3bffcbffffffffffffa7459443ff4bff3b518fffb787ffffff4387ffffffff3640ff3843ff3bffa1ff9dff5cff3cff90ff1fff35ff95ff87ffffff44ffa8a6ff9da351ffffa6ff945affffffffa4ff5a, 0xabff95ff9762ffff439196ffffffff95ff4f43ff4dff911aff2450ffa0ffbaff48ffffffffff95a6ffacabff37ffa4ffbeff8fffff9f9aff504bff97ff27ff25ff0bffff97ffadffa453ffa1ff4dffff955bffff4bff504fffffffff4f514368ffff40649dffffffffffff4334ac4b69ffffff404b5bffff3a4fff91ffff45ff5668ffffff434bff51ff4fffffffff51ff45ab43ff4bff4fffff43bdff2cff17ffd9ffadff97ffa8ffa5ff9f50ff91ffa0ff31ff56ff68ffffffa64b8f9affffff405bff43aaa790ffffffffffff3c44abff9796ffffffffff95973c53ff4bff34ff4dff51ffbb9dff36ff9affb7ff31ffffb7ffa98fff83ffbdff4f90ff9492, 0x4fffffffff9d4affa5ff9ea0ff40ffacff4fffffff4a9d78ff96ffffff9e3fff96ffa568ff53ff938effffffffa9abff93ff3affa6ff8e7886ff5affffffff95ff9d4284ffa2ffff408fffc9ff3dff2cff1dff96ffffff4fa2ffa597ff5aff53ff86ffff5a9394ff4e69525bffffffffa49f53ffacff4bff62ff4fff43ff51ff3bff9aff34ffffffa45bff5168ffffff3aa7ff9a64ffffffa5ffa8ff9fff9eff4bffa0a7ffafffaaffaeff9694ffffffffff446090ab92ffa3ffffffffb394c5ff9fff3bffa5ffafff4eff6452ff83ff69ff8fffffffabff5195ff91ff45ffffffff4bff4fffa5ff43ff3a83ff53ffff4378ff87ff5bff4dffa4ffffff4b9fff, 0x40ff30ff4dffa1ffffffffa7519dff42ffa1ff4dff1eff34ff3bff15ff4194ffffffff9e8f3fff3b8effff4291ffffffff8fffcc94ff8effa051ff42ff5affaba5ffadffffffa43b97ffb6ffffffffffb45194ff54ff789dff41ffffffa3ff3f43ff9d8eff50ffae96ff86ffffff38ff3b43ff3fff3aff50ffa6ff56ffff9442ff4cff8eff40ff4dff63ff5a9368ff53ffffffffffa6503fff54ff4c4aff26ff42ffff9e3cffceff46ffcdff3effbfff40ff29ff51ffffffffffa4ffa02d9dff42ffff4a50ffc0b2ffffffff8f3fff51ff9db23affb7ff34ff3cffffffff3c50ff384cff68ff549eff3095ffffff95ff3dff434a93ffffff43ff4293ffa996ff, 0x8eff2effa2ffff8e4cffbdff2aff4fffaaff91ff3fff43ff08ffa4ff30ffffff4aff3aff42ff26ff30ffa2934dffffff3c935678ff5aff4effffff96ff9d3cff4cff3aff38ff34ff3fffa1ffffffb4ffa5a094ff56ff28ff3effadff91ff4fff95ffffffff95ff8fff3ea251ff1effa4ff3cff29ff91ff93ff3f84ff4e5cffffffff95ff4aabff3cff34ff3aff9eff14ffd9ffc3ffadff2c3bffff9e42ff56ffa6ffa1ffffffa49396ffa9ffff4d94ff4fff3f80ffffffff86439350ffffff42ffae9effa3ff46ffcdff3effb7ffb4ff18ff3aff23ffbdff1effa7ff2aff34ffffffff4a519dff43ff41ffffff3f43a4ff5cff24ff3effb795ffb9ff56ff4fff, 0xffffffffff78a4b294ff9effabffa3ff68ffa6ff4cff3effff68ff3e86ffc5ff38ffd7ffb9ff30ff4eff3affd3ffff9480ff92ff9042ffffff94ff42a4ff56ff5affa2ff4affa0ffabffb0ff86ff3aff92ff80ff9e96ffffff4386ff80ffacff90ff5aff3cff60ff9e5063ffffff8a4cff8eff9affceff94ff86ff30ff50ffb0ffa6ffa2ffffffff34a6ff4c8eff3aff26ffaaff94ff3d5affffffffff4aff86ac4cff946842ffff844effff50ff3cff84ff94ffffffacab4cff8effae62ffffffff4a8a42ff8eff3eff90ff3aff94ff86ffa2ff33ffff3a4e64ffff90ff3a923b934dffffffa0ff40ff3b51ff1eff4bff3fff34ffffffffff9d8fff933aa0ff, 0x9d64ff68ffa6ffc3ffa5ff49ff40ff5cffb7ff4bffffffb864ffa8ff40ffacffa69284ffffffa6ffa4ffac6896ff50ff80ff86a3ffffffb090ff5aff3dff9effffffff348e5aff42ff64ffabffa0ff9aff46ff1fff5c9dff37ff50ff4effffffffb2ffac9dffa646ff40ff3dffc5ff37ffb9ff53ffd6ff1bff41ffb1ff9eff4affffffff909dacff94ff86ff3eff96ffff64c642ffffffa2a0ff644eff9aff3affffff943eff41ff3aff3dff505ab3ffd3ff4cffffffffa04a84ff94ffa2ff8effa6ff3aff90ff92ff64ffffff68a0ffacff5aff90ff9434ff0dffcdff4effffffffffff804cff9434ff84ff35ffb0ff92ff8eacff9a3cff30ff4eff36a4ffd7, 0xdffa8ffffffff49ffb0338effbaff40ff64ffa1ff50ffabffa2ff84ffff8eff94ffa1ffa0ff9affb927ff5cffff5a25ffcba5ff4effffffff5c3cff62ff3aff38ff3e13ffffff90ff5c9aff2750ff9eff5aff42ffffffff9affa090ff8e9ddbff86ffa8ffc5ffa2ffa6ffa451ffffff90ffacff3413ff42ff3eff33ffffff5090ff68a5ffedff19ff11ffa8ffaeffcfff86ff94ff56ffa2ff49ff25ff4e43ffb1ffffffffffffa8c38eff9a90ff84ff0dffacffaeffaaff5aff8027ffffffffffc427a5ffe9ffb4ffaeffa8ff40ffa42dff51ffbf94ff86ffff903aff4effb1ff4bc7ff4cffff94ffc3ffb1a9ffffffff498e68ff4cff644fff41a7ffffffff, 0x78ff68ffffff8eff9442ff4bff3fffffff5084ffacff9469ffa7ffffff8f9441ffad43ffb7ffa1ff64ff63ff4fffffffffaaff8eff949dff9a8fffabff50ff42ff8affffa2ff50ff62ff3eff42ffa4ff9dffffff94a2ff428eff4eff3affb7ffa6ffacff9affffff40a78aff6895ff4f51ff974c5cffffff9d92ff9eff4effaeffaaffa2ff43ff9aff5cff42ff50ff78ffa4ff80ffa6ffffffff9effa68492d3ffa8ffff3cff925affb2ffffffffac9aff5cffaaff929dffa4ffa296ffffff9e9d4cff86ffffffffb468ffa090ff9eff84ffc0ff64ff42ffa4ffcfffffffffc1ab909affcbffaaff86ffaeffa2ffffffffffff602790a1d594ffffab09ffb5ff, 0xff968fff91ff9394ffffa8ff40ffa5ff32ffb6ffb7ffbaffa4ff34ff60ffa0ff69ffbdff8aff78ffffa4ffa3acffffff94ff3ca490ffa1ffffffffa690ffa89dffa4ff8fff96ffa3ffff90a2ff8affffffffa83e43ff42ffa3ff29ffacffc3ff9aff92ff95ff8aff90ffa263ffff9dff94ff68ffb8ffa2ff3fffa427ffff4b1351ffffffff783cffa7344fffff51ffa2ff6053ff91ffffa2938effff9d4effffa7ff4fff9dffffffff9d5184ff9050ff30ff11ff2fffffffffa494ff9dffd3ff92ffbdff23ffaaff0dffa5ffad51ff41ffa9ff34ff37ff1dff3dff97ff91ff8fffa3ff3e42ff93ffffffa892ff8aff3affa04e64ffffff944bff60ffa0ffacff, 0xff91ff634cffffff3b51ff6362ff92ff26ff96ff42ff538e43ffff90ff53ff50ff10ffb2ff14ffb9ff35ff28ff92ffdcff23ff91ff34ffffa74fff95ffa6ffa3ffa1ff26ffa0ff68ffffffb0ffa0ff3c9dffacff41ff1dff95ffbdffffff9affa6a7ff9d50ff93ffffa653ffb7ffa1ff91ff56ff4fffffffff3c9dffa7ff43ff95ffa1ff184b62ffffffffa09d5168ffa3ffc5ff54ffffff418fff50ffb6ff36ffb0ffa3ff8aff91ff93ff56ff4fff53ffa1ffa58440ffff9d60ffa2ffa4ff42ffffffffff959d43ff4b51ff41ffff90a4ff25ffa2ff4fffffff42ff9d51ff4f97ff63ff92ffffffa0aaff3eff90ff3aff4bffa5ff92ff54ffa2ffa6ff97ff56, 0xa24c94ff8aff9069ffffffff40ff50ff863facff94ff4eff3d63ffffff42ff3cff4e7862ff92ffffffffff2e5640ff50ffa4a0ff51ff3effbaff9eff3dff90ffffff9da0ff35ff3cffa3ffff3cffa093ffa5ff4bff3affa6ffff3c90ff1bff36ff3fffb869ff1dff49ff23ff91ffffff4eff51ffa3a0ffa2ff91ff4bff42ff1eff41ff30ffffffffff9d95a2ff91ff4aa0aaff3effff41ff3b3cff2affaeff3dff26ff27ff36ff1bff90ff3aff7862ffffff519d68ffffffffff9d5649ff5168ffffffbd8fff4c63ff3affffffff4b4ca0ffbfff35ff95ff8affaeffa2ff90ffb0ff9362ff5394ff9284ffffffff3b51ff9dff41ff49ff1dffffffb38f35ff86, 0xb1b2ffa750a2ff91ffaaff40ffb8ffc0ffa5ff3cff8fff934cff68ffffffffff4249a7ff519dffff3fff51ff404cff30ff53ff4bff928eff80ffffffff514c62ff68ff54ff41ffa2ffffff54ff6851ff3cff90ffb58fff80ffff4c93ff53943e84ff97ffffffff9754ff86ff94ff29ff4a2dff50ff33ffff34ff9490ff25ffa3ff96ff8affb1ff13ff36ffffff8a4cff4affa4ff54ff863fff16ff3affffffff3b4cabff9441ff1bff27ff3cffffffffffffa0ffb2b33bff95abffa4ff4aff04ffe5ff26ffccff38ffbfffc6ff0fff27ffaeff50ff40ffffb33cffe1ffd6ffdcffd3ffa3ff1bff3affd1ff96ffac80ff42ffa6ff4eff36ffff6886ffcfffffff, 0xff9aff9dff94ff6449ff51a790ff92ffffffff9dff41ff3b54ff4e8fff8eff4bffa1ff92ffffff4fff4c42ff63ff3dff27ffffff933f54ffff5464ff28ff3affff644eff92ff4bff509eff91ffffff9454ff4cffff9e56ff27ff3dff91ffa1ffa3ff3affb4ff62ffffff959e50ff4eff923cffffff93ff959dffa6ff8effffffa0ff9e3affa6ff40ff46b5ffffffff64a03affa6cbff4cffffffabff9eff63ff8e4cffffffff4f9d9e64ff30ff4eff4bff40ff563c4affffffffff9449ff4fff4168ff69ffa256ff50ffa0ff8effff5064ff2fff9290ffffff92a1ffffffffa8aa2eff4fffa79dff26ffb2ffb5ff50ff41ff93ffffff4e923affc0ffffffffff, 0x314893ff9553ff52ff4fff948654ffffff92ff9dff97ff8fa3ff9fff8aff90ffff9dff9fff9083ff95ffff8eff92ff83ff904fff3eff25ff31ff94ffffffffff9dab3bffa092ff3eff34ff50ff97ff95ff91ff8fffa7ffa4ff9aff8354ff86ff9362ffff3aff45ff4dffffffa594ff4aff90ffffffffa848ffa2ffa58eff90ffabffff9092ff15ffa39dff3fff32ff3aff95ff97ffffff9d8eff8aff92ffffffffff9d31ff2a36ff2bff8e4990ff3cffae66ffb1ff93ffff90ffff97ff95ff26ff9fff9dffae66ff54ff16ffa3ff2dff45ffb2ffc0ff47ffa45053ff35ffa7ff8f60ffffff3fff514cffffffff6832a5ffff4c51ff30ff86ff3d94ff53ffffff, 0x4fffffff3f9eff3dffa2ff4affff4aff9eff3993ff3eff33ffa5ffadff47ff4fffffffffff40399dff3aff9eb090ff44ffa4ffffa2ff93ff9086ffffff66a0ffa8ffa4ff468a5053ff49ffffffffffa23dff519dff40ff5053ff35ff07ffffffff9eff4a3bffceffadabff5093ff13ff52ffaeff38ff47ff42ffff9dffa0ffa28fff34ffb8ffbdffa7ff49ff91ff4fffffffff9e3babffa0ff95ff47ff31ffff48a4ff45ffa9ff3cff38ff4eff3eff8fffffff3bff40a0ff519dff42ff34ffb0ffffffffff53a384ffa09d4fff9192ffff93ff9d9affffffffffff3f42ff3eff9dff51ff52b3b2ffbfffa1ff92ffffff519d53ff8f84ffa4ff9394ffffffffff, 0x63ff30ffffff44ff4abbff9fff4cff25ff6639ff97ffffffffff46ad90ffaaffa5ffc3ff4a633cffffff90ff4a28ff10ffb0ff4cff46ff20ffffaca0ff1b51ffffff90ffa231ff9748ffffff8aff8ea0ff90ffadffb8ff95ff9affa8ffb2ff44ffaeffffffff274490ffa0ff94ffb2ffa5ff9eff51b0ff3cffffffa293ffa5ff1eff4effc3ffb892ffffff4892ff8e83ffffacff92ff9fffa2ffffffa2ff9fff9d51ff45ff3c90ff36ff4effb5ff3fffb9ff52ffff2b9effcdff9affffff4aff8aff90ff92d0a0abff87ffffff93ffafff3dacff4affadff87ffabff9fff1dff28ff2bffffffff484affa28e52ff25ff94ffffff4892ff52aeff27ff95a43bff, 0x12ff4cffa0ffb7ffa4ff52ffa2ff3fff3dffffffffffff42449da4ffa190ffa0ff4eff45ffa3ffd3ff38ff3fffb8ffaf34ffc8ffff90504dffffffffff8a4428ffacff92ff97ff90ff40ff48ff373dff35ff4dffa1ffffff9fffa7ff9d90ff4cff8effff9d94ffb2ff68ffffffffff8e8a94ff92ffab63ffa7ffa3ff83ff9dff95ff97ff3fa1ff4d42ffffff9da2ff8affffff3f4c9aff45ff41ffbbff4dff18ffff9d90ffb8ffa5ffa3ffa7ff9750ffffffff92ab2bff83ffffa2ff90ff37ff92b7ff42ffa5ff9aff97ffa38f51ffffffff8aff903cff92a4ffa0ffff9050ff52ffb0ff4eff87ffa8ff84ffafff4cff94ff51ff974fffffffffa0ff90ffa333, 0xffffffffffc250a084ff8effa5ff92ffacff42ffa4ff94ff52ff90ff3cffffffff42ff23acff83ff2fff259dffabff]

private lemma ok0 : checkCert 0x202006c000000000000000000000000000 0x4de090000000000000000000000000000 9263 10 code0 = true := by
  decide +kernel

private def code1 : List ℕ := [0xa8ff8fffff5c93ffb8ff1bffaaffb5ffacffffffffff90ff99a9ff453d47ff9bff37ffffffffff4596ff90a838ff935c91ff9fffff45ff4cffffffff9cff933aff4691ff99ff9f47ff11ffc0ffcbff1fff1dff4bff35ffb5ff1cff95ff39ff36ffffffffb7ff9990a94dff4e55ff6983ffffff9753ff49ff44ff4dff23ff1bff46ff45ff51ffff4d55ff35ffc0ff54ffffaf47ffffffffffff9b993dff43ff49ff45a838ffffffffff83999a4746ffffffffac833d5491ff3bffff44ffffff4936ff51ff4e43ff2eff3bff37ff9b8f81ffffffff469955ff51ffb6ff69ff96ffc4ffa6ff43ff49ffffff3d4647ffff9b8fff1dffb1ff54ff81ff5bff4e805758, 0x91ff968dffffff434effffffffff979643a85cff80ff1fff3bff54ffffff39919bffffffff56ff8d45a3ffffff4756ff54ff8dff44ff4649ff24ff9b53ffff8db1ff25ffa7ffffff9e2bff3bffffffff8da3ff3ba749ff15ff11ff8eff5cffb1ff53598f81ffff99ff55ff47ff52ff3bff9bffffffff44ff399b38ff4dff49ff46ffa7ff47ff55ffffffa947ff55ff9b99ff0affc0ffceffb6ff6990ffffffff479955ff9b93ff20ff5bff4effffffff3946ff3a29ffffffffa8ff54ff459b3dffa4ff49ff9dffa7ff79ff4344ff5b91ffffffffffa99f4790ff54ff9aff99ffff5453ff23ffa5ff35ff3bffffffff49ab984eff20ff37ff9bff5bff938fffff, 0xff59ffaf47ffffffffab9a53ff4dff47ffff9aff46ff59ffabffa7ff49ffff4932ffafffb2ff18ffb9ff10ff26ff2aff54ff37ff51ff40ff4dff47a8ffffffffa73fff46abffa1ff31ff54ff95ff4dffaf99558eff9fffffffff969aff475cffb7ff9bffffff9b4737ff45ff3fff43ffffff9eff984e49ffffffffffff489e83a747ff39ffffff484743ff9bffb1ff9dffbbffffff37ff3fff9bff43ff2aa8ffaf5655ffffffffffff2e493fff3aff382ba7ffffab9dffbdff51ff2dffc3ff39ffc5ffbbffffff9756ff9aff9effacffa49b5991ffffffffb64dff95ff97ffa7a4ff54ffaeffb8ffb0ffa1ff9fff9bffffffff69a7ff53a9ff9780ff3bffd8ff, 0xbeff25ffc5ffafffffff3b48ff495997ff46ffffffff9bff529dffb7ffbeffac9eff96ff5cff9995ffffffffffcba8ff9e9753ffff3fff534dffc0ffb1ff29ffb9ff45ffafff83ffffff5154ffb7ff98ff87ffa7ffc3ffcbffabffacff99ffffffffff32ff3843a3ff994dff51ff4449ffbdffa1ffffffffffa7ff3843a3ff98ff9dff994da9ffffffa8b597ff48ff9640ff1aff59ffffff53ff9affa99dffffffff30a34dff44ff10ff40ff38ffffa351ffa4ff39ff48ff4c43ffffff9a5399ff18ffa15cffffff4da3ff53ff39ffa7ffffffffaba3ff99a182ff3dffff4d4cff29ffffffffff839a53ff51ffa8a343ff0aff2cffc5ff48ff5cff3aff45ff3b, 0xffa5ff9fff91ffc6ff48ffffffffa68f9cff9fff69ffa1ff96ffff5b99ff47ffa5ffc5ffb0ff9190a7ffffff99ffa7b2ffb9ffbcff4effc4ffa1ffa4ff32ff48ffaeffa5ffff538fffb0ffffff40a7ffa4ffffff4dffa7ff405b99ffccff45ffa5ff53ffff908fffb6a6ffffffff40a65bffaeff6997ffffff5653ffa6ffa4ff599aff9198ffffffffb9a75bff69ff53ffa1ffffffffa4b053ff59ff37ffc6ff69ffff364dff9aff48a3ffc0ffa5ff29ff558e8d49ffffffffaca9ffa7ff9eff9d49ff40ff51ff43ffffffff9a43a35cff3bffff4dff9a9bffcbffc5ffffff51ff39ff99ff49ffa99affffffff4c9e53ff9ba1ffbdffffffffacff9b9e5369ff, 0xb0ff9cffff56ff99ff4dff40ffc7ff1cff9cffff5346ffc4ffd3ffadff0affc0ff2bff59ffb3ff51ff45ff47ff43ff3f80ffffffffff43a7ff97ffabff1836ff4056ffff53a6ff1cff14ff3fff4685ff96ffffffff9998ff14ffb256ff4cff9cff9dffa4ff46ff96ff97ff9eff5991ffffffff5399ff9ca8ff54ff4cff4d8e55ffffffffff8f389cff4dffa1a3ff9fffa9ffb9ff97ffa4ff32ff69ff39ff80ffa6ffff4d48ffbbff29ff55ffb0ff3bffffffff569aff9cff38ffa5ff9fff598fff69ff4dffa190ff91ffffff9a5696ffff9fc6ffffa6ffbfff36ff99ffffff69ffa3ff99ffc5ffb5bcff9cffa9ffa4ff47ff4dff59ff29ff55ff9796ffff9982, 0x3bff51ff9aff4bff79ffc0ff879098ffb2ffffffff87442bff4dff8596ffff9dffa9ffa3ff51ff5bff3bffffffb038ff9982ff458effff438f40ff91ff59ffffff43ffa9ff9aff27ff3cff04ff0dffa5ffbbffabff3fff4cffff964dffcbff1bff3dffadff80ffa7ff5987ffa8ff9fffffffff43ff46ff3953ff3fa98fffff53ff99ff8fff3fffabff4390ff3bffffff87a3ff4379ffffff99599147ffffffffffff9d98ffa459a7ff18ff39ffadff80ffffffff489856ff99ffa4ff59ff9d9787ff9cffb6ffa8ff9fffffff9998ffa9ffa582ffffffff9a8f5685ffffffff995b98ffa9ff43ff6bff9dff9fff8591ff69ff4d4effffff5399ff97ff14ff46ff, 0xff449bffff95ff9affffffffff2e954c96ff9a85ff47ffbdffb2ff99ff91ff8e5cff83ffffff5b98ff9cff80ff85ff9a4e518fffffff9d4cffa4ff9eff99ffffffff6953ffac96ff9a97ffffffffa79e87ffffffad9aff9e9dffffff449d2bff13ffcbffd0ff9cff3dff97ff3fffa8ffffffff5685ff4d5399ff4690ffffffffffff534cff3831b7ff52ff9987ffa88eff45ffffff32ff9dffad858fffffff3b99ffffffffff564397ff9dff4bff5bff10b0ffacffffffb056ff389affceffcaffffffffffffff3b69a644b09dffa7ff5bff36ffbeffacffd0ff2effaa2bffffa6ffabffa9ffffff6bb0ff9a9dffbdffadff829990ffa3ffffffff994dffb0ff, 0x44ff9cff90ff4bff39ffffffad5b79ffa5ff458dffffff93ff9687ff8d473bffffffffa9ff409bff5cff8dff11ff1dffadff91ff9cff3bffff9aff90ff39ff9dff93ffa6ff9cffabff48ff2dff3bff9bff3f53ffa5ff4eff4745ffffffff48548dff87ff8effffffffa44796ff82ffffa6ffa48eff46ff9dff9cff9093ff5cff1dffffa9ffa3a8ffffff39ff9cff9d46ff3cff4eff3fff56ffa4ff9eff96ffa8ff8e37ff53ff99ffffffff45ff4ba6ff9cc2ff56ff9effff87ff3bff45ff3f4eff90ffffff90ffad46ff45ff4eff1dff93ff31ff998dffffff37455c5bffffffa49b9159ffffffffb2a8ff46ff9cff9effbdff9affffff462f5bffff5691ff4c, 0xff8522399d90ffb2ff8effffffffff859d8224ff3aff8eff3844ff3fff14ff37ff32ff98ffffffff9aff9d9038ff98ff8e4bff26ff30ff3cff35ffc8ffa7ff93ffff69ff51ff565bffff93ff98ff90ff8e4dffffff529eff97ff5bff99ffff96ff9dff53ff5bffa7ff4bff4dff59ff37ff9787ffb6ffa8ff39ffffffff44ff593d9dff79ff39ff9982ffffff4d79ffbbff29ff9effa4ff9dff978eff9fff839bffffff98ff9dffb2ffff999aff83ffbaff4cffcbffc5ff1dffb5ffb7ff4bff39ff79ffff51ff9a9787ffff51ff9aff1dff4bff79ffc5ff3dff45ffb7ff82ff4d85ff9c4effff99ff97ff59ff4eff4dffc6ffff97afffb6ff93ff82ff29ff48ff, 0xa75bff4dff99a980ffa1ff9aff7990ffffffff79a98747ffffffff2eaa51ffa9ff4bff59ff3aff26ffb5ffb3ff97ffffa7ff4dff4499ff95ff475cffffff9eff799b93ffffffff4dffa7693fffc3ffa1ff97ffffa7ff9affa199ff938eff9cff91ffffff4ba6ffffff69ff59a7a3ffb3ff97ff90ffc1ffd8ff56ff91ff9affb6ff39ffffffa1aeff9a99ffa5ff9cff93ff458dffa8ffffff953affffffffff5144ff4d2e27ff1dffa6ff31ffff44ff4dff4bff51ffb6ff91ff39ff8795ffffffa651ff4cff56adff93c5ffffff45ff40bfffabff3cffb5ff80ff38ff2fffa1ff32ffb6ffff4591ffa5ff9effffffac5339ff29ffa6a9852d96ff4effffffffff, 0xff91ffabffffffff874dff4740ff3254ffffff6944ff3aff3cffffff3aff3c4b39ff35ff30ff54ffffffff85904b40ff93ff8dffff405bff91ffadff47ffffffff993c4dffa8ff52ff54ff35ff30ff39ff4779ff282effffffffff9bffa969a8ffaaff9eff7990ff87ffffff9b6bff794dff47ffffffff8e4779ff9759ffadff91ffffffff97874bff54ff995b38ffffffff433cff39ff2b87ff90ff85ff83ff99ff53ffff3952ffa8ff5cffff9940ff28ff20ff44ff5556ffffff4dff559dff85ff83ff91ff59ff8dff8e45ffffffff9dff9183ab9cffffffff699d53ff59ff4dff99ffff4bff4d40ff54ffc1ffffff593dff5bffa1ff9a9bff98ffffffffff, 0x35ff51ff5241ff42ffffffff978d49ff4dffa0ffa3ffa2ff51ff87ff8fff85ff3cff52ff3fffffffff4d42a7ff56ff35ffa3ff85ff1effffb151ff97ffa2ff3fff2ea699ffffffffffff3fa91b4956ff51ff522b9640805bffffffc353ff59ff97ffa1ff56ff79ff46ff38ff4dff29ffaeffa8ffffffffffffab824451ff4dff36ff9affa8ff26ffd3ffb5ff3d90ffd0ff98ff8effa3ffffb3ff4d99ffaeffa940ff93ffffffffb0ff95ff939aff44ff37ff9785ff99ffaeffa4ffaaffffaaffa198ff4cffb2ff8effb55cffffffacff54ff80ff69ff82ffa83dff37ffa39bffff5991ffffffffac53ff8587ff80ff83ff8dff47ffffff85ff4d873cff5cff93, 0x95ff43ff3bff2fff6bff93ffa1ff9bffafffffa752ffff453090ffa3ff26ff3cff4effffffff4997ff95a6ff3bff26ff3cff52ffaaff9bff99ffbcffa3ffacff93ffff42ff5682ffc5ffae98ffffb0ff43a0abffffffff8731ff5142ff69ff4bff3effa9ff54ff41ffffffff56418749ffb4b2ffffffffaeffa949ff4bff3fff45ff51a6ffa3ff9bffffff519b82ff29ff97ffffff49ff418dffffffae4999ff4bff24ffaaffb7ff9bff51a0ffb4ffffffffffffa9a7a65649ff45ff43ff51ffa8ff9b908fffff4aff55ff45ff69ff51ff4dffffff8dffa943ffa6ff56ff85ff30ff37ff97ff93ff16ff23ff95ff2eff24ff28ff90ff55ff45ffffff4a95ff56, 0xff95ff98ffb8ff87ff9effff8f434effffff998f9bffffff998dff4955ffafffff9c5754ff42ffffffff3dff2b4aa6ffffffff9723ffa79eff9bff28ffe2ffd6ffcaffccffb5ffb8ff26ff18ff49ffa9ffae4eff46ffffffff9c4ea6ff498fff45ffffff999b82ff41ffffffffff99a649a7ffc1ffb1ffb6ffa9ff0fffffffff97a6a4ffb2ff93ff3bff8f98ffcaffffffffffc84aa698ffa496ffafff43ffffa6ffb8ff2bffa7ff43ffa4ffffffffffc6ffbad84affbd1cffb8ff4eff43ffb6ffc8ffff9922ffa1ffafffa4ff2e98ff46ffb0ff97878dffffffa6ab853cffffff978dff87ffaeffb0ffa8ffbdffa0ffa3ffff52ffffffaaff41ff99a7ffb5ff, 0xff1bff26ff93ff79ffffffa94190ff87ffffa8ff9553ff1cffa5ffffffb1ff423f515cff3bff82ff9effffffff3bff514cff1bff45ff43ff52ff26ff3cff16ff8284ff934e8f85ffffffff9034ff3b4aff59ff93ff30ff57ff85ffa9ff49ff4dff8fff56ff52ffffffffff3fff99498fff9eff87ff59344eff41ffffffa6ff49ff46ff4bff3fff35ff9eff56ff529055ff53ffb0ffffffa749ffffff4bff49ff9887ffa7ff2fff93ff35ff09ff12ffffffffb2953dff4124ff52ffffffffff41328fffb2ff56ff3b2dff99ff2482ffffffff49a241ff69ff35ff9cffba438dff1bff51ff3fffabff85ffffffff99a08fffffa2ff8dff9c82ffd2ffb0ffa1ff1b, 0xffb5ff3cff97ffffffa7559eff5191ffb0ff32ffffffffffff4d9930aaff51ff10ffb5ffc0ffa8ff2bff4140ff34ff4bffffffff45abffb54056ff9e9049ffffffffffaba956ffffffffac5cffa2a395ffbbffffa987ff53ffffb593b2ff2cff90ffffffff4cffa26bffb1ffbbff9aaaff2bffc5ffa6ff99ffacffffffffffa24c5cff40ffb795b5ffffa2ff6bffb1a9ffffffa6ffa2ff9195ffb8ff79ff32a3ffffffffa295b5ff5593ff97a8ffffffffb993adffa1ff87bcffffff93ff95ffaaff3f403bffffffff524c559effff4dff3f3c96ffffffff43ff4156ff54ffff564cff3cff4649ffc1ff79ff95ffffffffffa8ff9641ff433fffadff97aaff10, 0xffb8ff6bffacff51ffa25cff74a0ffffffff4c4eff328fff8eff55ff9effaaffffffffffff9751314cffa68fff8effb0ff4d5cff74ff96a8ffffffff4342ffa8ff568f9053ffffff93ff95ffaaff90a2ff26ff52ff9eff53ffffb0ff40ff38ff4cff3cffffff40ff43ff7935ffb9ff3895ff4aff56ff74ffb8ffa6ffc2ffb7ff51ff84ff974effffffffffffaa3f5cff5595b2ff43ff38ffaeffb0ffffffffb0ff5cffa8c2b293ffe0ffacffa6ff97ffffff69b282ff32ff79ffb4ff34ffadffa9ffbcffa5ff99ffffffffff55a7a8ff56aaffb0ffa9ffa690ffffff55ff93ff97b0ffa89eff3c42ffffffffa7ffa29affb8ffc0ffa3ffffffa9a7ff5684ffd1, 0xffffff3b4a99ff8fff562bff26ff4dff43ff49ff32ffffff5987ff99ff82ff3bff8fff33ffa1ff3f4effffff3dff4387ff8fff3b9effffff4997ff8dff8effffffa98d43ffacff51ff93ff20ffff4effa282ffff32ff99af54ffffff99ff8f4e74ffffa9ffa3ff30ffffffff433042a6ff97ffffff9584ff99afff4dffa2ffb85cff5598ffffff4dff49ffffff3b9a99ff56ffb6ff93ff9cff418dffffff3bff418dff4e8fffffff4e8f9eff96ffffffffff433b30ff46ff32ff4aff9cff988dffff304effb1ff51ff1bff26ffffffff3f4e8f84ffafff9e54ffffffa38dff93ff56ff45ff23ffb1ffaeffabffb0ff32ffff4199ffbcff3dff4dff55ffff4296, 0xb4ff34ffa9ff9787ffabff57ffffffffff9b59a0ff9a99ff45ffff40ff2bff49ff4cff56ff4bff35ffff911bff52ff3cffb9ff57ff46ff37ff02ff23ff10ff30ff5cff24ffffff95ff3b40ff5c51ffffa6ff5c59ffffffff98a7a6a484ffffffa6988dffffffffff3c3b8dff59ff99ff9bff51ff5cff95a6ff9a878fffffffffffa5ff3fa6983cff34ff3bff56ff24ff38ff4cff6bffb4ff23ffafff4dffa1ff51ffffffffffa6b0ff97ffa442ff543cff4cff51ff74ffff6bff9849ffa9ff34ffa7ff8f87ffb8ff919e4effffffffffff55849e42ff9aff18ffa3ffadff54ff82ffffffff8e998d49ff74b2ffffffff9eff879bff558eff8dff9923ff3fffff, 0x3c32a7ff9c8dff6bff74ffffffff8dff56a6ff4c40ffc1ff97ffb8ff12ff46ff59ffb4ffa4ffffffffa35498ffb0ffa9ff30ff3c32ff3d87ff9effffffffff414326ff1c56ff4bff3eff4cff30ff32ff99ffffffffff56bdff4cc6ff9aa0ffffa396ffc4ff3cffa6ffa4ff9cff99ffffffffff5679adffa9bdff87ff99ff3cffff3ca6ff4bff9aff9798ffff56908dff51ff57ff9e8f49ffffffffa8a7ff9849ffffffffffa998ffb969a7ff97ffd2ffffffffffa1ff9bffaf3cff91ffa0ffa9b29842ff52ffffffa698a4ff5cffcbff9a8dff6bff93ffffffff49ff3bff4069a6ff9aff29ffe2ffa2ff74ff4cffff8d95ff51ffc1ffc5ffb8ff5cffcbff54ff, 0xa0ff9fff4cff93ffffa1ffaba8ffc4ff973affa696ff2242ffffffff834290ff9aff28ff45ff32ff36ff20ff10ff16ff22ff4cff30ffd053ffffffab91ff4bff90ff51ff43ff93ffa6ff45ff4dff53ff97ff3e84ff47ffb5ff25ffc6ffa4ff8eff8dff57ff8155ff985cffffffffffff91ff41a01fff424cff3eff98ffff4354ff37ff90ffffb1ff4251ffffff4c4156ff9b5cff3bff9eff3cffffff4356ff35ff51ff1bff2fff93ff97ff9bff3bff4a40ffffa3ff5cff51ffb2ffa7ff41ffa9ff4087ffffffff93453cff4cff4082ffffffa791ff59ff4dff32ff56ffff5690ff69ffa0ffa4ff3bff26ff3cffffffa4ffa3a2ff98ffffffa4ff26ffb9ff30ff, 0xff30ff57ff81ff8dffffffffffa31e95ffb9ff3d85ffffffb18593ff23ff4dffc7ff6bffb4ff3aff99ffcbff4bff97ff56ff57ff13ff81ffffffffffffa3ff43952d31ff4285ff8dff3da0ffffa3b8ff47ff8753ffa796ffffffffffff30ff403fffaa429585ff8dff91ff4eff81ffff518fffff9357ffffffffff3da35330a4ff3eff8784ffffffffffff2d3fa8ffb043ff3aff42a3ffffffffff44ff9dff913151ff41ff97ffcba88fff18ffa7ffa1ff34ff79ffb88effffff4b90ffffffffff3f4056ffc4ffa6b2ffbcff9396ffffffaaffb23fa8ffbeffb0ff36ff51ff48ffffffff91a7aaff9dffffffffff91a8b2a1ffa0ff93ff9dff9fffa9ffffacff, 0xc5ff15ff57ff20ff95ffb8ff4dffa2ff23ff8e7952ffa8ffffffffff569bff8eff538148ff8dffb9ff9dff31ff4dff93ffffffffff5297538e9effb2ff9cff4bffffffffff9395ff56ff9effc852ff39ff4dff25ff8148ff4bffb2ffa8ff49ff3f80ff37ff2aff96ffff96ff49ff99ff91ff93ff9dff9eff8e54ff845559ffffff83ff8fff14ff56ffa3ff93ff87ff8dff4b4effffffff8d9543ff97ff8fff41ff57ff23ff17ff20ff56ff4dff33ffa153ff40ffffffff5395ff8f3effa1ff3485ffffffffffffffb3ffb5a244512d95ff87ffbcff45ff42ffffff2fff83a8ffa03affff43ff42ff3a4dffffffffff423f31ffaaff97a8ffa08fff56ff93ff47, 0xffffffffa3ffa2ff93a4ff96ff3a808dffc1ffff9690ff57ff84ffffff4d39ff93ff82ffffffffffb29eff9998ff84ff9affa387ff2bff9cff824e9dffffffff9d4e54ff3fffab8fff8effffff8d93ff30ff98ff31ff39ff81ff3f53ffa7ff47ffffffff4ea39eff46ffabffb9ff95ff42ff23ff93ff9cffffffaeffa0ff9c4e84ffacff56ff96ff20ff74ff90ff8d91ffffffffff9dff263b38ff9cffa38fff47ffffff99a78dff48ff25ffacff2aff10ff42ffc5ff57ff2eff29ff56ff4dff96ff8eff90ffa9ff91ffabff1fff1dffffff9d9affa3ff56ff47ff3fff9effab2bff0dffffff489a5349ffff93ffffff9eff9848ff90ffa4ffb7ffa9ff9b8fff, 0x53ff1fffacff2aff4dffffffffffff2da84c8f38ffff9069ff35ff27ff33ff98ff51ff46ffffffffffff2d5443ffa8a98fff6bff53ff69ff90ff74ff27ff4647ffffffff8fff9938ff3054ff69ff46ff744eff4d49ffffffff44478fffffffffff99a049ff39ff51ff44ff938fff98ffa24eff20ffb079ffff54ffffffffff919983ff8230ff34ff46ffa0ff4c4eff2affb4ff51ff36ff2cff96ff3aff20ff84ff74ff9055ffffff4155ff8fffa0ffc9ffacff9bffb1ff81ff51ff24ffa8ff69ff4dff478057ffffffa3ffbbff54ffffff984ea7ffff98abff29ffff9c9dff91ff1dff25ff9eff57ff8e8fffffffffffa3a423ff394eff3bff2effcaff96ff9b, 0xb6ff84ff9a3fffff42ff99ff9a4eff41ff27ff9bff98ffff3f81ffff33ff3fff1cff96ff9949ff8dff47ffffff9399ff36ffffff43ff85ff93963fffbdffff938dff45ffc4ffafffff934eff41ffffffffff8d364d43ff3f49ffffff434d818040ffffa0ffffffff9685abff83ffffffa79e2cffd4ff14ff4aff24ffc6ffb1ff36ffb8ff9cff20ff8491ff9bffb0ff47ff4dff53ffffff4ea093ffbcffff498d4c55ffffff52ffffffff989bff823dff41ff3aff1bff3eff33ff93ff43ffffb583ffa7ffc0ff5691ffb4ff74ff84ffffffffffa0824138ff4cff43ff30ff35ff938fff4a4eff45ff69ff90ffffff5243ff9bff54ff8fff45ff41ff98ffb5ff47, 0x4aff24ff2cff99ff4d8dff23ffff4947ff22ff1fff20ff9b5352ff34ffffff44ff38ff4e49ffb1ff1fffafffa7ff83ff84ff20ffff954dffb8ffa3ff9cff45ff93ffff49ff488dff34ff9bff47ff79ff91ff404cffffffffffffab499eff9a85ff3fff9690ff81ff8dff99ff9bffff8d4eff2cff83ffffffff859effa890ff98ffffff5390ff93ff9bff4dffa7ffff99919dff45ffffffff998090ff85ffccff27ff1bff1fff12ff37ff10ff45ffffff34263fffb3ff43ff1aff35ff41ff1cff4d49ffff4dff998dffffff9aff99ffa8ff493fff8dff4d8148ff84ffffff91ff9642ff26ff43ffb0ff33ffffffaa90ffffffffaba0acff93ffa6ffa996ffafff, 0xffffff8f9aff90ff99ffb2ffaaff44ffacff91ff9eff98ff54ffffff434047ff2aff2eff96ff4bffffffffff4443ff9dffa085ff9aff1cffafff4951ffffffff9685404dff33ff93ff3cff8dffffffffff2e2d48ff3c31ff41ff3fff4dffffffa3ff9a48ff3cff93ff1eff]

private lemma ok1 : checkCert 0x3004c040000000000000000000000000 0xcc0b0038400000000000000000000000 7275 10 code1 = true := by
  decide +kernel

end G14Leaf_H2_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact G14Leaf_H2_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H2_H2.ok0
  · exact G14Leaf_H2_H2.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H2_H2.ok1
