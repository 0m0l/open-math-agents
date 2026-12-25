import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H2_R1

-- Credit: @GusEllerm

namespace G14Leaf_H2_H3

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
private def code0 : List ℕ := [0x24ff34ff43ffa2ff40ff909485ffffff9643ff55ff90ff408eff98ffff41ff46ff42ff4aff45ffffffff9e4593ff91ff9fff97ff31ffa4ff4affad44ff43ffb4ff51ff8effffff53ff3fa1ff51ff93ff41ff9fff3bffffff43ff33ff3f9044ff4dffa3ffffff3fa9ff9fffa291ff69ff45ff31ff8e40ffffff3b9cffa2ff44ffffffffff40411dffa1ab93ffb7ffa0ff53ff4d4eff2effffffa458ff90ff34ff3cff409482ffff4eff55ffa2ff50ffa0ff96ff38ffff49ff38ff9694ff10ff2effffffff3144ff42ff51ff43ffb0ff3755ff3cff38ffb6ffabffffffaa42ff38ffa7ff51ffff51ff4243ff19ff2bffc4ff31ff94ff5540ff2e9080525d6bff8f, 0xff99a6a7ff9e49ff43ff4dff47a9ff55ff9398ff44ff9490ffb2ff4e8058ffffffffffff90a23b43ff51ffdbff3affa0ffc7ff96ff4991ffff40ff9093ff69ff45ffffffff9590ffa0ff9a55ff58ff509eff3cffffffff9aa4ff9e31ff3affa7ffab99ffa5ffffffffb1a4ff9631ff95a3ffb7ffffff4043ff50ff2bff93ff31ff5cff34ff24ffa5ff2eff55ffffffffff37509e42ff4affffff413b43ff53ff4dff3fff38ff19ff9aff58ffffff3bab3aff69ff2eff2bff49ff3190ffa3ff3cffffffffffa990ffabffa2ffa4d343ffffffffff31ff9e42ff44905655ffb4ff09ff14ff4dff41ff3bff4aff3cffae96ffffffffff3cb099a4ff96ff5cff55ff, 0xffffa9ab92ffb6ff9eff94ffa7ffffff4347ff40ffffff4a36ff3155ff46ff5bacff4e4985ffffffffff9539ff9157ff2bff43ff5cff4755ffff49a3ff4dff3fff40ffafff3b8eff98ffffffffffa8ffa99eb6ffa3ff949fffffffffab49a198ffc6ff83ffc2ff5bffffffffffa8a9ff4749ff5bffa3ff2d4aff3bff948eff3aff44ffcaffffffa9ffabff8e49ff3bff44ff83ff57ff55ff37ffc5ff47ffc0ff9490ff4dffffffa65085ff4effffffffff90a13955ff3fff57ff47ff3bff94ff69ff4aff4eff319382ffffffffff99a43b94ff55ff49ff32ff4affb9ff40ffa9ff9effabffacff50ffffffff574dff50ff4aff3bffb0acff32ff96ffffffffff, 0xffabacff92ffc0ff44ffbfff54ffb19cffbbffa7ffffff564aff44ff49ff47ffd3ff9aff2a96ff40ffffffff963f1690ffffffabffbd7899ff93ff4eff38ffff57ff505c91ffffff92ff96acff27ff16ff20ffb1ff95ff5cff50ff9fffb7ff4effa7ffb6a3ffffffff3fa7acffffffffab47ff3f99ff83ffc0ff91ffff39ff46ff4755ffd09affffff90ffac479eff4aff5bff4eff20ffaeffffffff393f93ff90ff4dff47ff38ff9192ffffffffff9aff90ac50ff47ff39b0ff4e3bffffffffff559246ff4e50ff4dff4aa4ff44ffff2094ff31ff43ffffff3755ff4dffffffff9e99a947ffa4ff97ff31ff54ff2eff4affff472dff3bffff9394ff5b96ffff, 0xff435496ffa4ffffa7ff91ffffffffb39e41ff4eff404aff56ffb7ffa9ff4dff49ff3fffff403cff385085ffffffabff9440ffffffffff9e22ff1c42ff40ff27ff56ff495550ff31ff23ff9cff51ff7890ffadffffffff9e96ff4e94ff42ffabff50ffffffff9e5542ff3bff22ff3890ff31ff9c80ffffffff3b93ff9140ff28ff32ff80ff18ff53ffffffffffb2a19340ff91ff9456ff2eff41ff57ffffffffff8097ff85bdff9c90ff84ffa4ff9effa3ff4effffffff9ca23bff56915082ffffffffffff9543a84240ff55ff9eff30ff46ffb8ff94ffffff30ff38a257ff92ff9c8e5bffff47ff93ffa1ff99ff57ff49ff90ffffffffadffab3bff57ffffaf, 0x43ffb5ff355cffffff49ff9eff96ff92ff42ffad91ff9fffffffffac96ff9e4aff9aff4093ffffff963199ffb7ffffff3396ff94ff92ff43ff2485ffffffff9157ff93ff96ff9cffafa88eff98ffff97ff4aff1aff2aff32ffacff46ff40ff49ff43ffffffff2f3249ff35ff5051ff34ff93ff9284ffff96ff938054ffffffff97ffa350a4ffffffffa24aa7ffa3ff56ffffff38a257ff2bff24ff12ff30ffff3b4eff27ff35ffbfff92ff97ffa4ffff955091ffc7ffffff91ff975794ffffff943f93ffffff95ff55ff4eb2ffffff4997ff439affb7ff15ff36ff2bffa5ff3cffff4eff55ffff4eff4043ff3892ffffff434eff5694ffffff94ff55ff42ff45, 0x31ff44ff80ff90ff2a40ffffffffffa039ff4aff919383ff1dff45ffa9ff98ff27ff99ff92ff84ffff36ffffff4442ff27ff36ff56ff45ff9a90ffb2ff47ff49ffffffffaba190ff9eff3affc5ffc0ffaeff29ff34ff1dffb1ff80ff00ffb7ff47ff2bff49ff84ff97ff27ffa9ffffa9ff4291ffa482ffffffffff2b39421cff9eff0eff15ff494a85ffffffff97a99cff42ff93ff9fff53ff3affa6ff45ffffff83ff915192ffffffa282ff4a85ffffff4a8599ff804650ff8effffff40ff37ff45ff31ff34ffd0ff23ff41ffcfff2b85ffadff94ff8eff84ff57ffffffffff39ff419750ffa4ffa78527ff91ff47ffff3aff42ff8451ffb2ffffff4297ff91, 0xa63ab9ffffa1ffa5ffa6ffc6ffa8ff99ff3aff9796ffd0ffaaff94ff35ffffffaf45ff999d4fffffff4253ff52ff56ffa8ff40ffb9ff18ffbdff91ffa7ff1fff4fffff42505b90ffff4fff4bffffffffff9dff3d9038ff87ff35ff94ff39ffa4ffa6ff2d4bff3aff93ffadff92ff91ff5bff47ffffff69a3ffa43fff9996ffa1ff56ffffffac4455ffb0ffa7ff4cff4effffff90ff4bff96ffa6ff4e69ff91ff92ff47ff53ff4fffff4bff3fff47ff4e39ffa1ff99ff555058855cffffffffffffa6ac90ff439685ff2aff49ff31ff53ff1cff78ff84ff51ff46ffffff4284ff344eff32ff3aff80ffff82ffa2ff9aff92ff27ff35ff98ff94ff51ffff98ff49, 0x96ff44ff41ff4fff2dff50ff3aff47a543ffffffffa6ffa455ff4cff52ffa8ffaa42ff94ffffff4baaff92ff4fffa19dffacffb6ffb9ffff4e9affc8ffffff44ff4b4fff5bff55ff3aff42ffc6ffa4ffffa6ff42ff4cffaaa8ff92ff52ffffff42a85696ffffff913dff4fff55ff52ff96ffb55097ffff31ffff4bff96ff50ff4253ff91ff38ff3affffff44ff40aaffffff95aca6ff3eff43ffffa6ff999dff53ffff4352ff0dff12ff19ff9aff94ffc8ff91ff39ffffff52ff91ffacffa0ff9dff4b42ffff44ff4b56ffb8ffc0ffff31ff4ba6ffdaff1fff16ff9affffffff4483a145ffb6ff94ffa996ffa2ffffffff3aff9196ff4742ff925055ffffffff, 0xff51ff415bffffffff479a57ff965599ffffffffff4bff5144ff5bff5297ffa7ff56ff4596ffffffffff95694451ff45ff56ff93ff54ff4eff37ff34ffa79dff47ffafff4cffffffff3e5b51ff97ff2eff37ffa9ff93ff90ff23ff55ff54ff69ff5384ffa3ffa194ffffffff96424cff4eff4bffa4ffb9ff44ff40ff99ff47ffffff41964fff48ff3aff56ff9dffffffffffa02effb2ff39ffa7ff44ff9d95ffff96ff9d94ffbfffffffaaa392ffafff48ff8369ffff9655ff56ff1dff4fff41ffffffaba2ffa8ff91ffff39ffa0ff91ff44ffa8ff5bff4fffffa0a4ff35ffb6ffb8ff12ff2effaaff36ff4196ffffff36a2ff3a92ffc2ffafacffffa4ff94ff, 0xff48ff3757ff2bffb7ff56ffffff51ff4b3dff47ff3787ffafff5bff3fff4effa4ffffffff4051ff4b9dffffffffff9dffacad519affa4ff9891ffaeff53ff69ff9bffff8e87ffb3ffa7ff9fffa181ffaaffffffffff4c5196ffacff9dffb7ffff96ff953fffc2ffa7ff47ffffa8a1ffffffff36434b69ff26ff1bffa981ffffffffffa8513f8191ff2affaaffa6ff4eff48ff78ff9fffffff9a3dff6992ffaeff9bff97ff5bff93a358ff34ff41ffffffffffffffffa43effac91814fff2d9aff96ffc5ff78ffb7ffb1ffa5ff11ff9bff44ffa1ff98ffffffff4ca1a38effa0ffabffb3ffaaff42ff50ff54ff95ff9051ff69ff87ff97ff53ffff35ff3fffa9, 0xffffffff4e589affacff9bff98ffffffffff4c49b09aff23ff43ff31ffacffff5198ffffb6ff98a4ff2bffaaff2effff519bffffff4954a297ffffffffffa24eff52a49effc8ff9794ffffffffff9e354c32ff2bffaeffc4ff3eff42ffff4c52ffff3d50ffb6ff38ff98ffb99687ffffffffffa2ff424eff41abff50ff3f93ff4982ff57ff9cffffff9949ff4aff40ffb9ff15ff43ffbaffafff4dff57ffffffffff9951ff413b40ff94ff5752ff55ffffffff42ff99b9ff9b40ff9effffff425255ff3b509080ffffffffffff519543ff4c42ff93ff3d5bff31ff4fffff4f81ff9affb5ffaaff47ff9fff56ff96ff45ffacff52ffffffff91ff9a2aff23ff69, 0x4c96ffffff90ff9949ff50ff52ffffffff50a297ff82ff93ff99ff9effff3e4cff32ff53ff4a4effffffffb2ffaba9ff9791ff95ffff95ffa096ffff9950ff93ffff92c0ff5254ffffb2ffa7ff95ff934555ffffff38ff84ffa0ffa24effff8756ffaaffbfff2fff41ff3dff53ff3effffffffff973badff9eff52ff3e54ff45ffa6ffffa556ff3fffffa6ff5699ffffffff584f9e91ff4dffff49ff41ffa2a1ffa996ff20ff92ff95ffff52ff49ffa8ffff4dff52ff4e58ffa1ff92ff2eff55ffa0ff34ff41ff82ffa2a49485ffffffffff4d994c52ffb5ff69ffc0ff58ff3cffffffff4e5899ffa2ffff52ff58ff97ff99ffa196ffa9ffffff5293b2ff4094, 0x4affb5ff3cffaaffceffa1ff2bff99ffff91ff9a4cff23ffb2a9ffffffff9182ff4aff9050ffffffff49433bffacff5054ff4dff36ff45a2ffffffffff4c914997ffa5ffaeffc0ffb3ff45ff4dffa6ff93ffffffffffff93ff493bb54cff26ff3435ffffffffc06995ff9143ffa1ff38ff1b9aff52ff58ffffffa269ff49ff91ffff50a4ff9aff38ff56ffa0ff93ff4dffffffffffbda243a5c0ffc7ffe1ff45ff4fff5892ffffffb0ffa23eff42ffffff49ffa250ff40ffa791ffa6ffb4ff58ff3cffb7ff4dffa1824effff56ff49ff34ff3eff4fff4aff4cff54ffffffff91494cffa6ff43ff824eff1bff41ff9effffffffff383b4e4cff40a2ff4d32ffff, 0xff49ff9cff4fffa1ff55ffbeffb9ff4cffa7ffb2ffff3c93ff82ffa0ffffffb2ff9e51ff45ff40ff95ffffffffff283c9e514eff4dff82ff30ff4fff55ff41ffff43ff51ff3dffff51ff9b9effa0ffb7ffa2ff82ff4cff4fffa9ff41ff5550ff2eff90ff31ff56ffffffff9cff4fff559e974953ff38ffb5ff91ffffffb0ffa7ff54a5ff91ffffffff5146ff3eff95ffa24eff54ff9eff3dff4557ffd1ff31ffa3ffb1ff69ff93ffa1ff90ff41ff539484ffffffffff4cff41ff3f3bff99ab9aff84ffff93ff9942ff1bff56ffa5ff36ff3cffa1ff4dff45ff49ffff9aff41ff52ffaaffacffa6ff9990ffffffb1ab92ffffffff3f50ffab9aff92ffff41a6ff, 0x98a4ffffffa6a9ff979699ffffffff513b99ff9effb5ffa5ffc7ff3dffa9ffffa2ffa73eff41ff4dff53ffffffff3c49ffff494eff78ff31ff93ff20ff9e58ff33ff34ffffff8eff9558ffa5ff97ff274cff45ff52ffffff344eff494dffffff4c4e3effff9853ff41a4ff90ffffffffb5ff973b58ff56ff32ffffffa949ff56ff5290ffffad51ff9bff4dff45ff9e9694ffffffffffff493ba2a8ff98ff93ff3dffffb5ff9850ff56ff55ffabff404effffffffff519bff949cc2ffcdff32ff40ffa1ff4958ffbaff41ff42ffffffffff515794ff4058ff55ffa2ff498eff45ffffffff4994ffadffb9ffa1ff91ff9bff50589082ff92ffffffffff3b513c23, 0xff49ff80ff5aff58ff4aff5cff4e575bffffffffa78eff98ff3f49ff51ffb2ffa9ff56ff4dffa4ffff43ff494effc5ffb8ff9bffffa996ffffffff49ffa9abffb2ff93ffc1ffb6ff50ff33ff3fff3dff30ff16ffa2ffd3ffffffffffa697ffabffb2ffa1ffa9498e58ffb1ffa7ffa478ff96ff52ffff4cff42ffa6ff45ff56ff4dffbbff519bff34ffffff69ff3dff51ff19ffd398ff52ffbeffc5ff9bffa8ff27ff54ff34ff45ffb8ffa2ff4cffa7ffbbffa4ff49ffa94e9effffffa953ffffffb0ff973bff54ffb2ffa9ff53ff4cff25ff4dff41ff3eff46ff3fff42ffd3ff26ff56ff4e49ffaaffc1ff95ffffff4d95ff97ff41ff51ff49ffa950ffff4eff, 0xb7ff30959685ffffffa0ff5896ff42ff50ff9392ffffff94a2ff87ff95ffa7ffffff3f52ff9950ff33ffa1ff9bffafff3effa8ffc8ff98ff9390ffffffff3fa794ff26ff54ff52ffffff4340ff3042ff3effa2ff1bff18ff29ff348eff31ffff50ff93ffffffff9443ff93a497ffb9ff31ff98ffff5090ff1fffffffffffff43ffa798c8a494ff50ffffa799ff38ffb94eff3dffffff4cff4ba7ff98ffffffffa6ff993fff43a750ffbbffb9ff3dff20ff93588dffffff9543ff35ff97ffc1ffa6ffffffffffb2a2ff42b343ff97ffa6ffffffff95424393ffbcff16ff1fffa5ffff509285ff98ffffff51ffa59594ffb8ff31ff45ff90845cffff54ff78ff50, 0xff4353ff21ff3dff4bff59ffcfff34ffa7ffbbff93ffbcff17ff498dffffffff3fff53ff9eff3852ff34ff35ff2fff93ff3bff59429484ffffffff9995ff9a35ff43ffa7ff29ff59ff33ff37ff3dff41ff4cff45ff51ff23ffa2ff34ff74ffaaff2effffff93ff584cff42ff45ff43ff23ffffff3f4cff43a7ff3dff54ff41ff34ffbbffb8ff97ff2996ffffff9597ff58ffffffff4253ffa73296ff79ffc7ff29ffb094ffffff4ea0ff52ffffffa7ff43ff4eff7995ff30ff93ff54ff78ffa5ff41ff3dffadff99ffa650ffa8ff23ff2eff32ffffffffa7b24294ffcbffaaffffff93ffa432ff45ffb2ffaaffffffa6acffa2ffdeffd3ffffffa63f58ff45ff, 0xff9640ff9458ff51ff34ffffffff53ff3e98424eff29ffffffffffa7ff4f93ff90ff95ff589a50ffffffffb295a296ff42ff9eff4effffffff9e5342ff96ff90ff58ff4eff4bff959485ffffffffff982bff4042538eff9cffffff43b3ff58ff96ffa5ff4bff41ff97ff90ffffff97ff434294ffff5393ffb9ffffffffff539498ff93a4ffb3ffa2ffb9ff99ff4affffff993f58ff38ff2eff90ff3120ff3d8dffffff4e93ff94ff8d8252ffffffffffa243ffac95ff9785ff52ff5dff4aff3fffffffffff95a08543ffa6ff34ffa1ff38ffbc50ff31ffff9849ffffff50ff93ff5253ff34ff49ffffa4ff9e85ff36ff5978ffffffff92ff95ff5250a39bffff, 0x4a3bff34ff3e4effffffa44e35ff9787ffff4e92ff9cffffffff535aff3eff803bffa2ffffffffa7a358ffadffb3ff97ff9cffaeff7896ff428dffffffffffff9aa74eff58ff4a3bff13ff2eab82ffffffffff3c5a5340ff7890ffff42ff58ff3cff98ff90ff80ffffffff3ca4ff8d5aff1bff87ffaf4eff4cffffffff90a78578ff9e50ffffffffa9ff9653ff54ff4294ffff93ff97ffa3ff94ff96ffa2ffa940ff34ff92ff95ffffffff40493bff53ffafff95ff42ff38ffffffff535895ffb0ff49ff38ffa7a3ff46ffbaff92ff90ff20ffb98dffff98ffa7ffa3ff4a78ffffff9540ff323eff298e43ffffff2b98ff4cff50ffff50ff4240ff4aff74ffff, 0xff9d98ff96ff4dff80ff47ffa781ff4bffffffff52589d82ffffffff9bffa29e48ff90ff28ff99ffb2ff96ffa8ff3bff94ff4cffffffff48ff399d2dff3bffbeff9affb5ffb9ff51ff28ffacff2bff8158ffff585dff4bff34ff578eff78ff92ffffffffff39509bff94ff789effff975dff3dff51ff4bff37ff38ff57ff3effa8ff3bff4dff32ff47ff4c844f59ffffff40ff49ff3cffb9ff3fffabffaf99ff82ff42ff46ff4cffffffffffa24c9aff96ff78ff9eabffffa2ff3e4effd1ff32ffffffff94ff4e3b40ff4cff3cff345aff97ff13ff58ffffff40ff4ea24affffff53ff9694ffffffffff313b4054a2ffbfffff9442ffbaff34ff21ffffff5aff, 0xffb9ff51ffb3ff1eff4aff39ffad58ff13ff34ff3effa2ff78ff57ffffffffffffb052ae9993ffa34eff92ff84ffffffffff50589993ff9bff39ff32ffffffffff9352424eff96ff4aff3aff41ff81ff3937ffffffff96ff8158393fff4bff3eff92ffadff33ff57ff84ffffffff8dff9342ff46ff96ffabffa3525d97ffa7ff53ffffff53ff9e9bff5dff99ff96ff58ffb0ff4dff94ffc4ff41ffaaff3fff37ffa6ff47ffffff979bffa2ffe1ff4cff33ffaaff90ff2aff1fffcbff46ff3eff38ffb7ff3fffff5350ff3aff42ff47ffffffff589453ff4aff3eff38ff90ff96ff29ff47ff4eff3452ffffffffff3c9dff963258ff39ff474d87ffffff58ff53, 0x58ffff8d50ff47ff5779ffffff95ffa22eff25ff9dff52ff74ff83ff84ffff3640ffffffffa3ff9543ff50a23fffbaffffff9a9548ffffffffa4ff9d97ff95ffa9ff41ff3f96ff84ff3eff7442ff4effffffffffff95a396ff8444ff9a43ffa0ffa4ff58ff0aff48ff17ff99ff38ff3dff3aff37ffffff44ff959642ffcbff4eff3fffffff2bff439550ffff5083ffb7ff3551ffffffa2ff4495ff9445ffa5ffa7ff47ffffff3f94ff96ff51ff43ff3effffffff3543ff5896ff8450ffb8ff4eff47ff83ff484bffffffff9a3eff2ea2ff36ff47ffbbffa6ffa3ff52ff4eff42ff9d34854c5cffff3aff48ffffffffab9990ffff9bff8e81ffb5ff50ff9cffaa, 0xff4357ffc2ffcaff2effb8ff28ff18ffa4ff48ffffffffffffa996ff9dff9aa34d4387ff4eff9bffadffffffffff4da796438dffa1ff9fff928158ffffffffffa2578497ffffffff32a3ff873d58ff3fff34ff50ff4effffffff4496948dffa0ffa7ff47ff83ff53ffffffffff782dff528eff8796ff84ff9dff48ffcdffff3e50ff9fff93ffff2effb242ffffffffff8daa4d9694ffffffff409496ffc2ff3eff35ff8dff78ff83ff8144ff37ff33ffff4457ff47ffa5ff4bff34ffffff42ff87944eff45ffffffa353ff35ff94ff4dff3fff51ffadff93ff22ff37ff57ffff944eff505843ffffffffa09442ff44ff2dff38ff45ff40ffb0ffa7ffb9ffabff, 0x434dffb2ffffffff87c5c2ff95ffffffffff9731ff4385ff3f44ff32ffb6ff93ff39ffaeff35ffb5ffddff74ff9853ff8effffa38dffff435dffb2ffa7ffffff40ff3aff45ff52ff36a34dff9fff9bffffffffffffad45433aff32ff3624ff74ff2effff9dff95ffb1ff98ff44ffa7ff83ffab4bffff435dffff9d4dff992696ff4effffffff96434dff51ffffffff959a53ff4bff4effa4ff36ff74ff99ff96ff38ff9385ff92ff5dffb2ffffff4b43ff3dff938dffffffff43ff959aff96ff92ff5dff45ffffffffa6903993ffd3ffa3ff30ff4eff38ffffffa690a785ff8dffa1ffb7ffb5ffb2ff2b8350ff57ffffffffaca3ff9d43ffb0ff1dffb7ffafff, 0x2dff45a3ff94ff1f539dff79ff4eff4bffffffff962085ff8dff8eff83ff24ffff3fff83ff8523ff4effafff79ff98ffffffffa39596ff3eff2effadff84ff23ff98ff9453ffff9647ffffff2dff3f13ff83ff874dff29ffffff96854b42ffffffff9596ff84ff97ff1fff8dff98ff90ff22ff2f53ff29ff4d5043ffffffff784296ff5affb2ff94ffffff90ff96ff9443ff47ff42ff78ff83ff95ffe8ff1b44ffa1ff4bffa4ffffff4096ff943fff1dffff854effb9ff98ff8eff1f51ffffff9784ff96ffacff9dff98ff8e81ffffffffffff999244acff5251ff45ffaeff32ff25ffff4339ffff528eff29ff38ffb5ff40ff98ff9affa1ff37ffa7ffffff3a, 0xff45ff2bffffff4d4983ffacffff3880ffffff4aff9643ff508558ffff47ff58ff40ffff4d49ff3fff46ff32ff20ffff53a4ff18ffffff445790ffc0ffadffffffffff50a2a497ff47ff40ff49ffb284ffffff4d5080ff5aff4eff96ffff4aff3cff58ff96ff44ff54ff40ff90ff42ffffffffff97ff4044ff9ea296ffffffa29350ffbaff24ffc3ffa3ff4eff42ff8252ff49ffff52ff92ff50ff90ff97ff9384854f5dff4bffff41ff4bff53ff84ff8eff8dff87ff3dffff53ff96ff4bff3fff5d90ff40ff83ffffba50ff47ffb2ffa4ff4effffffff85a494ff9aff50ff90ff8effff943dff9dff4d74ffffffffff8da9a378ffa0ff90ff98ff40ffffffff, 0x78a2ff904497ffa3ff1dff2b49ff29ff45ff93ff5084ffffffff96408eff84ff78ff49ff1dff9fff9eff2dff99ff50ff4e83ffffffb395ff90ff74ffa0ffd8ffb6ffa7ffbaff24ffaeff4effafff9effb0ff82ffa3ff53ffa4ff50ffffffff9eb4afff43ff90ff49ffff4094ffaeff2984ffffffffffa09753ff41ff3842ffffffa0a296ffc3ff84ff5aff4aff90ffff9aff90ff79ffa250938552ff80ffff8eff93ff4aff97ffa9ffa3ff44ffffffffffffa732a38eff38ff3bffbaffb6ffc1ff46ff82ff90ffb9ff20ffb5ff95ff16ff784dff52ff4eff26ff29ff28ff39ffadffafffb3ff97ff44ff50ffffffff4aff5a4396ff5093ffb7ffa1ff1dff248d, 0xff29ffbfffa3ff4eff34ffa7ffff90ff504f9dff20ffc8ffffffffffff9a3b48ff40ff50a2ffffff50ff90ff40a252ff36ffabff3c53ff4cff34ff30ff3aff58ffffffffa240ff52ffa4c2ffcbffa7ff4eff4cff3494ff359385ffffffffffffb33b99ff4e8d4dff57ff90ff5aff50ff85ffffffffffa4978e3cff44ff93ff54ffabffa3ff4eff40ffffff41ff4a3cffffffffff41a22e97ffffa7ffad43ff29ff95ffa4ff2bff4a96ff82ff74ffb0ffffffffff40434d3fff99ff37ff41ff44ffa0ff9342ffffff999850ffa1ffffffff43ff2b38ff50a2ff98498dff45ffffff40ff5395ffffff39ff4143ffffff44a3ff9ea4ff4097ff17ffa1ffffffffff, 0xffffffffffff94ff52a343ff939658ffa2ff4effa1ff3effffffff96a24c80ffb7ff48ffb9ffffffffffff959396ff5458ff48ffa2a3ff40ff80ff50ff47ffff93ff507953ff98ffff99ff48ff90ffffffffff434dffa5b0a3ff97ff99ffffff4d94a7ff3dff33ffb98eff92ff4eff80ffffffffff4da75843ff979849ff3b8dffffffffffff35ff4849ffffff54ff49814dffa8ff14ff1aff17ff1eff1dff52ff23ff03ff2cff27ff29ffafffbdffa5ff0aff51ff18ff95588eff3eff44ff47ff4ea3ffffff48ffa9a299ff3bff39ff9bff92ff9383ffffff48ff44ff5090ff96ff4cff95ff4eff94ff40ff24ffffff44ff4053ffffff944451ff09ffbaffae, 0x443bffffffa39834ffffffa24dff4eff48ff34ff444cffabff9593ffffff9653ff4dff4eff49ff47ff74ffffff40ff47ff49ff4e4f98ffbdff39ffffffff984dff4449ffff4d34ffa2ff4cff47ff4094ffffffa2ffb09d90ffff2b51ffabff955287ffffffffffb05358ffffffffb0533e99ff54ff41ffffffffa4a8b09432ffffffff4347ff393cff54ff4cff4affa2ff484dffffffff94909dffacffbaff3eff47ffab3bff9bffffffff4394ffa3a6ffbaff4c34ff298effffffffffff4943b0ffa2538eff52ff44ff4dffbaff9cffffffb99647ffafff4cffff984effffa295ff29ff34ffffffffffa296ffac9d4d80ffff58adff9fffa5ffb3ff5781ff92, 0xffffffffffff4f4d9a9dffaa9bff41ffffffff3b9d48a2ffffa231ffb6ffc4ff40ffff94ffa2ff4dff9843ff30ff35ff3fffffffa2ff394dff5749ff44ffbaffffffff9aff394d9da9ff95ff47ffffff94ffa249ff4fffd3ff34ffa3ffacffff39ff94ff53ff9b90ff29ff50ffbaff4eff95ffffff9bff949dff50ffabffd1ffbdff99ffa3ffff4397ff13ff1eff2bff95ff51ff9698ffbeffb3ffffff4d58ffffff47ff9b4fff4dffa250ff4effffffffb0ff949dff33ff2e53ff29ff41ff47ff50ffffa699ffffa63dff30ff9bff96ffffff4a4f4dffcbffa7ff13ff17ff35ff]

private lemma ok0 : checkCert 0x3004c000000000000000000000000000 0xcc0b0078400000000000000000000000 8417 12 code0 = true := by
  decide +kernel

private def code1 : List ℕ := [0xffa7ff9d5ba1ff394284ffb8ff87ff46ff3bff49ffffffffff68553dafff98ffffffff689cffa8afff2fff49ffa4ffaeff98ff92ffbbffb19dff2bffff5e87ff46ffa043ffffff46ff43ff9fff3b9dff42ff3f4d51ffffffff9dff4742a7ff93ffffffff9355ff5b424dff46ff29ffaaff91ffadffffffff8ea75bff3fffffff408eff22ff3dff3f4dff87ff29ff5dff45ff915cffa0ffb8ffffff9dff5b42ff3bff49ff9fffb8ffa0ffaaffa7ffa9ffdaff4060ffffffa1449cff9a908affffffffff979353ff4d90ff54ffa0ffffff97ff925498ffb8ff33ff60ffffffa5ff98ff9f97ff91ffffff5387ff98ff52ff9fa449ffb1ff9cff95869464ff4bff80, 0xff32ff47ffffffffff42ff925b5446ff8effa9ff45ff475dffffa8ff3fff51ffbbffa5ff42ff98ff92ff9dffd2ff93ff13ff1eff31ff26ff45ffcdff5dff905cffff5dff5152ff918f84ffffffffff87925c98ffc0ff9fff93ff8eff49ff84ff3fffffff5bbc4cff95ff29ff24ff91ffffffa499ff49ff9d60ff9aff9cffffffbf9dff87ffa9ff2dff45ff5dff53ff2effadffa0ffffff9d4dff5393ffb1ffff9d9cffffb88dff35ffffffffff634fafffa89dff87ff93ffff92a4ff9aff46ff9cac43ff9bffffffffffac9d3dadff3fffffff2fff8ea795ff29ffffffffa79d4255ff44ffffff9dff55b39bff12ff28ff45ff9cff2dff9fffff3c4fffffffff, 0xa04cffa1ff49ff425bffffff90ffa295ffb3ffa1ff53ffa0ff9fff4f5cff98ffffa152ffffa15551ffff5cff4dffffffa0ff43a7ff3b51ffe2ff33ffffffa74d90ff98ffffa09effff4352ff9bffffff4c93ff3bff9c53ff92ff91ffacffcdffa9ff9fff4f63ffffffff4c3bff423dffa0ffa7ff49ff52ff95ff22ff9bff9fffa1ff40ffffff2a3d4dff35ff32ff46ff55ffffffa8acffb3ffa5ff9eff2dffa0ffa1a2ff93549dffffffffa8ff403eff41ff8dffa5ffffffff4c3e4654ff14ff2bffbcff68ff92ff3dffff4c9eff98ffa6ff905bffffffff3d3854ff42ff8effc2ff3cffffff54a040ffbcff45ff63ff3affa6ff9eff2bff98ff90ff68ff4651, 0xffffb38e384fff53a85effffffffff90515e8e62ff68ff35ff58ff93ff5497ff60ffffa3ffffffffffa43bffb3ffa3ffa76251ff53ff4dff3fff608effd9ff9affffffa55852ffaeffad49ffffff40a5ff99ffffff62a4ffb3ff5397ff3fff35ff60ff9bffff5eff49a9ffbfff8dff93b2ffffffffff52ff51ff49ff928e43a38f87ff55ff9dffff51ff9eff68ff3dff98ff54ffffff4d9eff5155ff47ff22ff46ffadff35ffa9ff3cff9fff87ffffff98544fffff9f91ffffff9effb3a7ff87ff4fffa1ff35ff9fffff5b91ff68ff39ff52ff55ff5149ff63ff20ffffff40ff3c5bff55ff35ffff4dff4fff9e90ff27ff39ff93ff46ffffffffff8e40ff38ff, 0xff4eff97ff585c5b91ffffa2ff58ffa3ffffffffffb03e53ff525effff40ff4dff60ffff4d3eff2cff24ff62ff99ff18ff98ffd7ff32ff38ffffffff6053ff41a5ff9effa2ff35ff3d5eff9c5bffd9ffd8ffcdff28ffffffffffff60424c5bb4ff93ff27ff9eff62ff9cff99ffa297ff68ff58ffffff4dff43a7ffa2ff3fffa0ff35ff18ff2aff92ff98ff46ff9cffffff4d3c53ff0dff68ff44ff58ff45ff28ff39ff52498eff9fff91ff8fffffffff58ff604dff535bff9190ff54ffff93ff4fffffffffffa8a5384fff53ffffffffa4ffa743a8ff988effff42ffa690ff9effff5393ff525eff3fff54ff58ffffffffffb3a4a58e3bff35ffbfffffffffff, 0xffffffff5dff3a9bff95ff3f50ff3bff4cff31ffb9ffa9ffc0ff2cff49ffa7ffaaff86ff40ff62ff8eff42ffffffffa741ff4fff3d50ff3bff9bffbcff86ffb8ff8effa6ff68ffa2ffceff62ff49ff42ff4034ffffffffab26ff4cff49ff41ff932dff21ffafff1bffa7ffffff95afffa7ff933fffff5063ff23ffffab3bff8effffffab40ff68ff50ff3f42ff5d43ffffffab9cff4fff3fff4c3cacff98ffffffffff3fa843ff34ff9dff3aff6250ffffa842ff10ff36ffaaffb8ff8effff9d4fff2fff3c90ff4eff8f84ffffff439cff42ff35ff40ff84ffa6ff98ffafff8dff9bffffffffffa43fff3ca7904fff2fffc4ff38ff2effff424cffa3ff8fff92, 0x3bff52ffff39ff27ff3fffaca2ff4cff9fffc750ff49ff3cff48ffffacff39ffa29dffff39ffa663ff98ff36ff5cffffff5c9d90ff4eff92844fffffffff3fff42ac50ff40ff4eff8dffbfff68ff86ff98ffffff50a497ff9effffff428aff6890ff9cff58ff55ffffff90ff424aff3effff49ff8dff40ff3eff68ffb7ff8fff35ff9bffa3ff55ff9dff97ff60ff424cff3dff98ff588eff4fffffffff4fff8ea7ff54ff42ff43ff9bff95ff3b38ff9dff63ff18ff41ff16ffc2ffbcff86ff3affa6ff55ff5dffffffa9ff95ffffff54ff5da7ffbfffbdffab34ff21ff4c12ff18ff1eff4fff36ffffff95a8ff9c3eff3dffff3f9bff3bff4250ffff3baaff3c, 0x38ff26ff1084ff68ffa3ff4aff9eff52ff8650ff6063ffffffffff4342a8ff46ff5da4ffffff44ffa7ff9ea1ff625eff3bffff5e9aff24ff40ffffffff9ab962ff58ffa4ffffa6a8ffd0ff41ffa0ff405cffaaffffffff625090ff3bff499cffffffafa492ff38ffa3ff9dffffffffffa6a7b990ffa4ffa899ffff3f52ff4eff54ffaeffffffff5452a2ff8eff90ffa1ff83ffff5249ff4cff63ff6286ffffb9ff55ff40ffffffffa75ea8ffbaffb2ffa9ff40ff9cff9d43ff99ffbfff41ff35ffffffffff9c4350ff9b1fff48ff35ffa8ff28ffaaffb2ff4eff44ff2aff40ffc4ff4cff385cffaeff92ff498affffffffff9ba639ff43ffa0ffb7ff26ffc5ff, 0xff4983ff97ffffff93ffa1ff54ffb2ff41ff1fffb6ff22ff2aff3266ff8effbcff97ffffff8a484aff98ff4effff93ffa1ff4aff3544ffffffff98a254ff47ff3f43ffffff484aff6652ffffffffffffff3e98b293ff83ffa060ff84ff48ff523fffa6ff43ff4affffff3fb2ff98ffa054ff4eff3a50ffffffff43a2ff92ff52ff98ff9f54ffff433fff97ff90ff83498655ffffff40ff45ff4eff29ffb5ff41ffaeff3dff9bff3aff1bff3cff9fff23ff2aff39ffacff18ffafffa1ff26ffb8ff98ff8dff48ff42ff92ff8366ff52ffffff8eff9852ff8aff84ff5c5dff47ffffff98ff43525eff27ff90ffffffffffa0a7ff4639ff45ff9dff2aff388affff, 0xff4aff43bdffc7ff90ffffffb2ffa193ff9bffa9ffc5ffffffffa093a690ff3dffaeff98ff3affffa9ffbfffa7433fff9fff35ffffffff3fff959c43ff33ffa8ffa7ff47ff40ff2aff2cff35ff98ff30ff48ff425450ff2fffffffffffffac3443a254ff48ff90ffffffff423e433f49ffffffffffa25443ff4eff50ff33ff9f219d84ff58ffffffffffffff3facffaf8eff9e93ffadff43ffffadffaf9cffb8ffb5ff99ffa8ffb2bdffffa1c7ffaaffa0ffa7ff9aa4ffffffffffffffac93bb31ff4348905effa3ffaeffff9c92ff4cff4eff54ff84ffff999dffff99ff9013ffabff50ffffffff509affa190ffb2ffaeffabff92ff9cffa4ff21ffa7ff99a9, 0x934386ff4452ffffffff9cff8d438e58ffff9390ffffffffff93863b52ff90ff8aff3eff5cff42ff84ff472bff50ffffffffffff45ff5c9aa0aba7ff21ff15ff92ffbdff99ffd9ff9effb7ffa1ff33ffffffffffb2ffa066ff5c3fa79bff68ffe3ff47ff5eff9fff4affbbff9dffffffffa44aa1ff5c31ffc5ffffffffffac48ff4e34a4ff5eff50ffcfff9bffaeffff484aff44ff99ffafff3dff9dffc7ffffffffa4c490ffacabff9effffffff45a4bbff2bffc7ffa8ffffac42ffa7ffabffdaff13ffff505cffbcffdcff5dffaaff9eff9dff5effaeff9fa193ffff90ffbbffa9ff54ff4aff8aff9fffffffff9398ffa3ffa8bdffabff9fb2ff5dff9bffff, 0x9aff5effb338ff46ffff444dffc143ff99ffffff98ff95ff62ff9aff4d583bff4affffffffffa8ffa5a058ff5e83ff3bff97ff43ff46ff52ffa1ffffffffa183ff435cffffff4883ff3b62ff4a51ffff5e424fff60ffffff51a3ffffffffff4d519ca3ff48ff46ffcfa4ffdaffa0ff2effc7ff23ff5eff40ffffff494d98ff8aff95ff84ffffff51baa1ffffffa8ffa1584fffffff519cffa1b3ff92ffa2ff99ff9753ffff66ff48ffa2ffffffffb348c0ffbaff99ff524dff3eff43ffff539aff2fff9cff68ff97ff5155819dffffffac84ffa4ff9cff9aff92ff8aff9eff8eff5cffffffff43ffa29e8effacff83ff99ffabff97ffb8ffffffffff5497a2ff, 0x63ff514cffafff4f5cffffffff9ea8ff5bc0ffa0ff40ff3cff92ffb0ff9cffa1ff48ff4fffa2ff4953ffffffa2ffa053ff51ffa1ff42ff49ff4852ffffff9042ff48ffd5ffa8ff9cffa7ff4fff53ff51ff495584ff58ffffff55ff84ffb04dff46ff5eff38ff60ff62ffffffff518aa1a0ff9affffff9eb1ff9affa4a8ffffffb3ff4f5ca5ff58ffffffffffff499aff62ff4d39ffa158ff5cff8fffa0ff53ff4a51ff55ff34ffa9ff60ffffffa0ffaf4dff4f639cffffffffffa8634aff43ff48ff9a53ff559383ff97ffffff52ff5cffa4ffa0ff39ff3583ff46ff8aff40ff5eff98ff1fff66ff4dffb7ffa2ffa5ff97ffffffffa358ff40ff98ffa5ffc0ff, 0xffb9ffff9cb3ff40ffc6ffc1ffbbffbeffff4a90cfffffffffffffc24f43ff5339afffa1ffd7ff8fc3ffffff9ea4ffa1ff4fffc1ffbaff9cff9affa0ffc2ffc6ffb4b1b5ffffffff4fff5142ff48ff4cffffffa75b60a4ff30ff99ffbaffffff5b609cff38ffb2ff9aff40ffffa7ff66ff9effbaffbcffa9ff9cff9affff5c51ff29ff8f983cffffffff3b4aff4351ffffff2951ff4dff4f5cff30ff49ff48ffffffff4493ff43ff49485568ffffffa0ff3c4dff4fff26ff95ffffa8ff90ff4fffb1ff46ff36ffb0ff4cff9542ffffff4cc2ffa1ff49ff4251ffffffffff404dff425ba7ffa1ff95ff38ff92ffa0ff48ffa8ff3effb5ffa2ff8fffffffffb543, 0x5effffffffff9c58ff529aff46ffc2ff3eff40ff48ff39ff4c43ff2fff41ff49ffa1ffa6ff5e53ff60ffffffffffffb2ffa89c43ffa4ffb9ff40ff53b3ff9affcfffa1ff2f3fff585581ffffffff9affa85843ffa6ffffff4c4862ffffff43a85eff998f97ffffffffff60b69cff9affa1a7ff8fff93ffff9cffa8ffffb3a4ff9aff62ffb2ffd3ffbeff40ffc2ffc6ffb4ffa0ffa9ffb1ffffffff51a1ff534fff66ff55ff9aff5bff4d9bff2dff9effffff9ea4ff9093ffff42ff518fc0ffffff51ff9ea7ffc1ffbaff3bff66ff60ff55ff21ff39ff53ff9bffffff9ea0ffa8ff9cffa4ffd5afffffffff51afa4ff9aff39ffa7ff46ffe1ff62ff49ffbfffd7, 0xa3ffdcffd3ffa6ffb7ff9bffa5ff2fff3fffa1ffffff62ff3b5eff4390ff27ff98ff38ff4aff6851ff60ff93ffffffa8ffa3a4ff5effb2ff98ff23ffff5e60ff9eff5cff4fff3f53ff99ffff55ff5bff62ffffff93a6ff55ffc6ffafffa1ff62ff5ba4ffffff3fff55ff98a4b2ff9986ff95ffffffff3cff5242ff68ff49a4ff90ff98ff58ff27ff60ff66ff3dffffffff93ff5bc6ff58ff60ff95a4ff90ffb7ff2fff5cff40ff9bff39ff99ffa5ff9eff23ff3fffd1ff9853ff488dffffffffffa8ff62ff3ba4ff9cff52ffa1ff9aff985158ffffffffffffa726ff6843a851ff62ffb3ffff403fffa15cffffffffff48ff51ff4943a8ffa1ff2fff3cff8d38, 0xffff46ff4c30ffff95ff4c68ffb2ffa9ff51ff98ff5843ffffffff9390ffb0ff4cffa842ff4fff51ff58ff685ca4ffffffff9b42ff41ff9951ff4cffffa4ffa7ffacff93ffa0ff34ffbbff9effc2ff3343ff60ffffffff53a043ff3eff98ff908d5effffffffb3ff8a4a9cff98ff58ff90ff9effffffffffb590ff98a7ffaf4d42ff3dffa0ffffffa0433fff68ff9a49ffffffff9e3f4aff38ff49ffdcff3bffa6ffa2ff9cff63ff41ffff40ff49ffa351ff93ffd8ffff68ffa5ff515cffffa83eff99ff5eff29ff92ff60ff98ff34ff588f5bffffffffffa4a8ff485eff52ff98ff9aff9eff38ff4a39ffd5ffa5ff35ff58ffffffffffff5ea8b54362ff5cff, 0xffa2ff484dffc1ff43ffffffffff3645ff4366a3ffafff83ff32ff35ff41ff3eff4dff999affc5ff51ffffffa0ffafa8ffa1ff9cff98ff2bff33ffa9ff99ff533f81ffffffffffffff44a7ffa983a13190ff43ffffff2a48ff3e93ff52ffa3ff81ffff4051ffa25effffffffff4858a1ff4dffa2ff4a81ff51ffff513fff27ffc5ff904955ffffffffa84a40ff4dff4fffbbffa9ff8dffa6ff9effffff43acff8d98ffc2ffffff8affa3ffa18dffacff86ffa0ffff3c3bff13ff32ffffffff42a1ffa3ff8d312dff4fff07ff37ffb7ff3dffffffffa193601bffa8ff98ff58ffff42ff9390ffffffb54255ffa9ff51ffffff8a90ff3cff55ff42ff95ff53ff4c, 0xa6ff5effffff43ffb587ffa0ff9c62ffc5ff4aff47ff8651ff39ff3fff3bffffffffffff2a9c5158ff5ea1ff9eff1fffffff47a153ffa2ff1bffff3cff513bff35ff33ffffffff9aff98a787ff3eff9cff45ff33ff53ffa5ffffff58484dff68ff35ffa2a3ff86ffc5ff3f4fff8449ffffffffff3fa195a8ff98ff9bffffffffffff4290a15cff4affffff90bd4dffacffa0ffa6ff2fff689bffb9ffc4ffffff4dff4a9b9cff29ffc5ffd2ff41ff92ff45ff52ffa8ff95ff43ffffffffff523fff8aff48bdff42ff9eff138393ffa3ffffffffffac48a393ffa186a4ff53ffa2ff9aff99ffffff9cffffff4858ff66ffa799ffafff21ffdfa3ff83ffffff4299, 0x924858ff5cff3dff9aff9cffffffffff533d9887ffffffff4da69848ffa2ffc1ff3eff84ff83ff44ff9cffffffafa1ff4451ff4affffff519cff99ff486281ff86ff46ffff9863ff5dffffff845d42ffffffffffff473898a8a5ffa1ffff9aff539effc2ffc1ffb3ff44ffacff46ff62ff83ffff62ff47ff98ffa8a4ff5dffa25ea34fff60ffffffffaf4dff43ff4087ff81ffffffffff9c3cff4010a12aff41ffc5ff46ff3dff98ffffffffffff9a6636ff482fff43ff4cff3331ff0dff3dffa6ffafffa2ffc5ffffffffffff4cbd9cff87ffaf603cff3dffa2ffa0ff98ff40ffff27ff3eff4048ff52ff9aff434dffffffa29246a3ffffffff9cff443843ff, 0x9581a0ff98ff3e5eff86ff84ff4853ffffff5cff9eff83ff9aff92ffa1ff63ff44ff3bff29ff4aff51ff53ff3d87ff9cffffa1ff8aff989bffa0ff4cffa8ffffffff3852ff9b98ff48ffa2ff2aff83ff99ffa0ff29ff5dff53ff41ff44ff46ff3effffff3eff389843ff14ffb05effffff3c99ff9bffff48ff43ff52a4ff41ff3eff4a42ff40ffffa184ffffffac9affa1ff9cff51ff3dffc1ff4aff5eff9981ffffffffa1ff45ff435881ffffff3e9a5effa6ff42ffffffff3e9a43ff83ffff90ff9cff53ff1ba1ff68ffb7ff37b9ffffffa1ff9a8140ff41ff3dff5dff98ffffff985eff8199ffffff3e5eff53ff58ff989ba9ff35ffffffffffffb3b5a6ff, 0x57ffffff58ff81ff4155ff49ff3bffff9359ff9bff39ffa2ff3aff9dffffffffffffa491a1ff9383ffb3ff95ff9dff9b55ff97ff49ff59ff3cffff4987ff99ff9eff40ff8d90ffffff3e2cffa498ffff4938ffb4ff634860ffffffffff48525eff5dff42ff4663ffa0ff98ff35ff2affa8ff38ff47ff4aff58ff34ff62ffffffffacffa45d42ffa0ff98ffa2ff3eff52ff584dff86ff81ffffa8ff4dff98ff38ff28ffffff9cff4d5c9affc6ffffacff9542ff21ff92ff9eff47ff63ff62ff5dffffffffac9887ffa25effffff9cffa0628fff8651ffff51ff98ffffffa8ff9cffbdff3158ff4d9affb3ff4aff44ffffac46ffc6ffa2ff3effffffffffff40a8, 0xffbd31a742ff59ff9effff52ff4353ff98ff9aff27ffa1ff90ffffffa34c49ffa0ffff525dff46ff5a5bffffff48ffa7ff9e59ff97ff98ff90ff5d918d78ffffffffffff2790ff2da7ff8affac5bff3bff87ff5a3cff2cffa8ffffffffb23c49ffffffff363cff5a945bffb6ff81ff19ff47ffb453ff83ff34ff91ff5dff35ffffffffffffa14244ff8aacff94ff9dffb49055ff63ffffffffa3ffa1ffa7ff495bff37ff8affd2ff39ff3dff9bff8fffa9ff9dffa2ffceff87ff4494ffa84cffffffffff344758ff35ff3791ff49ff9dffc0ff2cff4cff59ffa5ff1cffb5ff81ff38ffffff4644ff4994ff1bffb4ff98ff3bffffff49905bff78ff53ffafff97, 0xffffff405b5551ffffff35ff474cff51ffffff474c57ff9affa1ff53ff55ffffffffffb055ac93489effffffa7ff9a51ff52ff93ff9eff58ffffa253ff33ff98ffffffffff53434c9aff46ff3eff48ff5affffff53a3a1ff41ff3b49ff99ff9bff39ff34ffffffffff5cac3affa89affb2ff58ff28ffb7ffc2ffbcffb6ff33ff42ff59ffffffffa3389a98ff41ff53ffffffff3a3effac9a9bffffa39effa6ff48ff994fffffffffa8944fff3cff4cff52ff93ff43ff9eff5cff48ffffff43ff2f38ff53ffc2ff41ff3bff9e519787ffff49ffffff935397ff35ff38ff3bff47ff29ff48ffb8ff9bff5affffff3cff52435dffa0ff34ffa7ffa1ff59ffffffff, 0xacffffffffb497ff575bff4f35ff59ff9bff8fff9dffffff9dff97ff5b40ff62ff35ffa051ffffffffff5cffb5ff97a351ff8d43ff9bff99ff93ff3bff47ff9dff53ff4fff5758ff5a4cffffff4fa7ff5bffa9ffffff95b0ff4cffceffc4ffb4ffb8ffffa08fff42ff38ffc3ff49ff94ffffffa73e9dff9843ff9bffffffffffb49a4fff48a9ffffffffff33ff45ff3c343effb4ff94ffac4fff47ff99ffbfff2affb0ffb8ffff5548ff40a7ffa0ff35ffc4ffffffffff5591a1acffb093ff4990ffffff9da8ff9affa1ff94ff40ff41ff99ff49ffffffff469d5bff43ffa8ff99ff8fffa1ff4929ff95ff3dffacffffffffa79bff99ff9d4cff94b8ff47ff2c, 0x4938ff48ffa6ff96ffa4ffffffac9bffa497ff93ff4087ff95ff99ffffffffff3b915948ff538dff9dffffffff51385cff47ffffff48a8ff96ff49ffacff6943ff5affffffffb497ff5c9a53ffffffffffffff454fa8ffa1a3ff97ff405c38ff31ff69ff59ffffffffa3596948ff5a87ff91ffffff4349ff538d98ffffffffffff62a6ff9251ff3cffac43a3ff97ff9eff98ffa4ff99ff9bffcbffffffa89244ffbdff31ff24ff46ffffaf47ff1bffffffff9e97ffa338ff40ff47ff4449ffbfffffff923c8dffffa353ffd9ff59ff93ff5aff5dffa1ff9dff55ff579458ffffffff305bff3163ff97ff53ff39ff45ff4fff38ff69ffff9557ffffff63ff95a8, 0xff43ffff42a4ff14ffa8ffffffa84093ff34ff45ffa090ff98ffffffffa15551ff93ff45ffa4ffa9ff4facffffffffffa743a338ff98ffa4ff90ffffffa3ff45384fff14ffff51ff4352ff30ff93ffff9753ffc2ffbf87ffffffff9653ffb4ff3eff13b0ffb8ffff3c69ff34ff29ff8affd2ff18ff39ff59ff38ff87ff99ffbdff12ff33ff92ffd8ffa2ffa0ff45ff62ff35ff90ffa18d94ffffffff49ff4f62ff9aa7ffa4ffffffff57a4a6ffb0ff9aff40ff5aff5dff3cff38ff53ffffffff9131ffb745ff48ff40ff535cff9ea1ffb4ffffffffff45a1ff9a55b0ff38ff96ff5d9bffffffffff5c55b6a1ff9aff9bff9effa493ff69ff51ffa5ffffff43ff, 0xffffffa3ff9738484f31ffff4353ff63ff55ffffffffff425140acff9d5bffffffff5bff53ff4352978dff91ffffff43ff4f9dff34ffa4ffa0ffacffa9ff91ff1fff44ff31ff59ffb0ff45ff95ffff4048ff14ffff5b55ffffff4fffa9ff9ab4ffffa9ff40ff55b0ff39ff3dff44ff91ffffff53ffa1b5ffb0a4ffd6ff69ffa09bffffffffa1ffa442acff9dffb093ffffffffffbca7ff43914fffff4855ffc5ff57ffffff315593ff27ffa5ff69ff5183ff97ffffffffffffa898513897ff45ff34ff25ff42ff40ff69ff59ffacff63ff93ff5387ffff5b8d90ffff5bff4fff55ffff40ffa0ff55ffa8ff9551ff18ff34ff14ffffffff55a151ff4fff41ff69, 0xffffffffffb597ff87ff3eff3c43ff37ff28ffb7ff21ff9638ffffffff48383d59ff25ff35ffcbffa9ffffffac4857ffffac33ff9bffff9b8aff3aff99ffa1ffffffffff81a348ff41ff521cff3cff28ffb8ff99ffff51ff979bff17ffa0ffff9b8aff34ff96ff3aff1e4fffff]

private lemma ok1 : checkCert 0x2006c000000000000000000000000000 0x24de090000000000000000000000000000 7277 10 code1 = true := by
  decide +kernel

private def code2 : List ℕ := [0xff47ff85ff9cffbcffffff473fffb2ffffff9cff4395ff90ff99ffa3ff9150ffbcff3aff2fffffa0ff97ff90ff92ff3eff47ff98ffafff3fff9cff4d4955ff44ffff9fff99ff97ff4cff91ffa3ff95ff40ffffa396ffb160ff42ff4bffff4dff5257ff31ff62ffff3bff9c5966ffffffffffa4a5ff4c97ffa0ff57ffffff90ff55ff9c49ff94ffa4ffc0ff3cff4aff5aff4cffb5ff3bb3ff8dff35ff98ff5dffffffffffb29749a1ff4dffa9ff55ff95ff99ff1cffb6ffa8ff85ff5753ff40ffffffa5ff9cff99ffb24aff26ffa8ff94ff35ff905bffff53ff944b60ffffff91ff9759ff55ffffffac915bff3fff51ff39ff52ff4dff85ff94ff43ff4b688e86, 0xffffffff389dff555043ff4951ff8dff31ff44ff87ff46ff8fff3b66648affff95ff96ff43ff91ffffff495564ff53ff5dffffffff3b97ff4354ffa6ff50ff40ff2cff34ffffff43ff3b54ff53ff5dff50ffffac4dff33ff39ff2bff4064ffffa990ff30ff8affffff9fff97ff64ffa45294ffa0ffffff8aff9f90ff51ff49ff97ffffa0ff97ffbc54ff2dff31ffff3b59ff3cff4bff78ff38ff4f48ffffff4d8aff97ffa5ff946098ffa8ff62ffffff43ff51a2ffa4ffa0ffff95ff97ff3b54ffbcff99ffffabffa090ff47ff8affffff496094ff4eff5affffffffffab91a24a4cffb1ff53ff4bff3aff52ffacff9857ff85ffffff43ff9897ffa0ffa2ff9f, 0x98ffffffffff5055a093ff95ff9cffa9ff94ffffffa04e9dff39ff3cffadffffff9842ffc4ffa0ff40ff92ff9cff4cff9dac43ff85ff87ff48ff53ff5effffffff4244acffc8ffbdffb5ffa1ff91ff9cff98ff9affffffffa0934d5dffb7ff31ff87ffffff9392ff50ff9c53ff94ff8fff9dffffffa94dffc8ff915b90ffffffb3ff9aff90ff989dffff5b99ff92ffff5bbdff37ffffff40a055ffc1ff2bff45ffffffff32ff2f5ba7ff4395ffff559fff8f515cffffffff45473fff4affffa7ffffb3ff9fff40ff3fff47ff4593ff35ff4effb5ff95ff9cffffff982babffa9ffffffff3f959c4350ffaaffffffff90859fff43ff45ff4aff47ff4dffa149ff, 0xff4550ff4effffffffb24aff94a4ff50a1ff87ffffffffaba942ff50ff9affa0ff3dff53ff43ffffa0ffc44effb5ffceff92ffc3ff07ff49ffffa78dff12ff51ff8798ff9cffc2ffb7ffff9eff4aff90ffffab49ff30ff50ffffff3498ff94ff90ff9942ffffff99ff9cb3ff9e4effffffffff994aff4cffabff3c3b6053ffffff40ff27ff3bff4aff465b51ff9f9d4dff5effffffffbdffa493ff9da0ff50ff49ffffff9eff9facff3aff47ff14ffbeffaeffa1ffffffffffaccaa434a0ff15ff99ffcbffd6ff40ffffff90a4ff5098ffb5ff4955ffffffffff4790a0ff85ffafff50935eff35ff46ffff9851ff8dff38ff8fff6248ffffffffffffa95b3442, 0xa990ff2cffa7ff98ffff9d38ffc6ff1bff78ff8eff5bff4c57ffb25effffffffff965ba78eff93ff5dffffff5ba740ff29ff95ff9cffffa45cffaeff91ff44ff3aff56ff9dffffffffffffaca4ff45a1ff99ff9f44ffd3ff91ffbdff5693ff4bffaaff40ffb5ffadffff5749ffb8ffa9ff95ff39ff9cff87909460ffffff50ff42ff9455ff4cff38ff3bff41ff44ff62ff47ffffa0ff44ff4eff8fff3b5dff92ff9dffffffa0ff4a5dff50ff55ff94ff9d53ff87ffffffffff344aa05dff5bff1bff30ffdaff99ffcfffaeff24ff3aff92ffa7ff9fff94ff55ff44ffffff94ffac60ffabff30ff5d42ffffff4a5512ff8dff38ff40ffffffacff433bff40ff9f, 0xb0ffc6ff5dff38ff5cffffffff9dbcff66ff5cacff8fff4a40ff50ffffff35ff5931ff10ffaaff50ff39ff3aff57ffffff454dff85ff3fff31ff4bff62ff41ff3bff5066ff40ff53ffffffffffa48e3bff49ff53ff574dff664a4cffffb3ff9dff49ff4bff8effffffb5ff9dff933466ff39ff31ffaaff99ffb1ffa7ff4affffffff5766abff3fff99ff48ff4b4cffdaffaeff8dff56ff4046a0ffffffffff23449053ff55ff4cffffffffffffffff56d39eaca0ff91ffcbff1c55ff50ff85ff40ff9d93ff46ffb5ff3bff20ffa7ffafff3cff98ff31ff38ff4c48ffffffffff41a49fff45ff5dff95ff20ffb8ff8fffadffb0ff9effcbffaaffb5ff49ff53ff, 0xffff4d87a153ff57ff8fffa7ffffff4d3cff34ff49ff38ffdaff14ffb8ffb0ff8dff35ff24ff40ffa4ffffa45cffc4ff27ff4bffffff98ac3fff95ffa8ffffffffffff5d34b3ffac42ff4aa4ff57905bffffffacff9effa493ffc0ffa9ff85ff91ff49ffa7ff78ff35ffb2ff9cff99ff9655ffffffffff3193ff8eac4dff2cff39ffc4ffadffaaffb0ff3aff95ff8fff91ff9fff4bff55ffff4a57ff32ff44ff8dff5cffffffff8f3f8eff5cff57ff4dffffff8e5b99ffa7ff8d9cffff8fff91a4ff484cffffffffff3c5ba4ff879046ffffa4ff57ff3aff49ff2cffffff93a4ff49ff53ff4bff3bff98ff9dff8fff24ff62ff99ff35ff90ff4aff3a48ff96ff, 0xff9a4fff31ffffffff934540ff9affffa150ffcfffa4ff99ff19ff4fff3153ffff425b90ff4cffff9dff98ff8eff40ffffff95ff42ff855bff2aff45ff40ff0dff2355ff48ff4fff4cffffffffa79a99adff87ff3dff39ffffff9d9aff5b53515cffffffff4094acff4aff9eff9aff51ffff43ff94ffa1ff95ff9eff2eff44ff9fff91ffacff50ff4a57ff87ffb0ffffff4857ff4dff94ffceff40ff4eff4a93ffffffffa0ff503443ff5effffff5badff94ff4351ff8dff5dffff4d40ff4e5c62ff3fff4bffffff9355ff46ff59ffffff453aff40ffffffffff99ffad57389aff8effacff4dffc3ff25ff91ff554cff85ff315cff3cff96ff2eff3b66ffffff, 0xba8eff54ffff44ff43ff9bff4bff545cffffffffb29a9bff9effffffffff58a19bff42ffa78effbb98ff56ff50ff54ffffff545cff3b92ff96ffffffffff53ff9b455cffffa848ff47ff42ff9eff96ffa4ffbbff463990ff445effffffff4540ff49ff5c94624f87ff57ffffffffff4fa7ffa13cff51acffffff4fffa1ff3bffacb3ff98ffffffffff9135ff2effbaffb0ff3effa7ff1cac55ff3cff5693ffaeffa9ffbe48ff1eff29ffadff5bffffffff3448acffa4ffff3bff5b51ffc3ff3effffffffcaff98acffa14890ff5357ffffff5593ff4fff5150ff44ffff4fff53ff42ff5bffffffffff99ff2748ff4593ff9a55ff38ffffffa8ff934857ff39ff, 0xff8dffa9ffa3ffb1ffff3d98ff99ff1bff9bff33ff19ffcfffb5ff59ff50ffff3cffffffff9a8545ff3dffa9ffb5ffffffa13950ffa4ffb9ffb7ff3390ffaeff99ff19ffb1ff8d2affadffffff3d9854ff4c5cffb2ffffffffff97b2ff8e93ff85ff9a7852ff9e5eff46ff43ffffffffa493ff4dff43ff44ff50ff4aa6ffa2ffb5ff9affffa8ffa65cff23ff46ffa9ffffffa6ff3c455effffffffffff3bff979848ff4dffa232a4ff3aff46ff44ff3eff5cffffff85455eff3fff4effa992ffff98ff4994ffb2ff526453ffffff94ff52ff5898ffffff3bff4b58ff48ff46ff3fffffffff529bff4358ff9796ff2bff3aff3eff4affc4ffff4bff9b5aff99ff, 0x5effff46ff93ff52ff98ff9bff4bff9affff93ff4b5cffa2ff4affe2ffd7ffc1ff3366ffffff3c3bff4cff5cff58ff93ff9b628effff3bffa3ff49ffffff48ff96ff49ff4bff4dff8f5866ff3fff3eff37ff9bff3aff9aff5affffffff4893585e92ffffff5c9affbeff56ffffffffac48ffabff97ff46ff4793ffa8ff8fff4affadff4bffa9ffb7ff50ff96ff9bff1f58ffffffffffffffa460a58ea8bbff4d49ff3f9059ffa1ffffffacff8eff4d3bff3dffafff78ff94ffffffa14d49ffb6ff41ff3fffa9ff13ffffffff494dff9bff4bff40ffa8ff48ffa48e4cffa3ff50ff5cffffff60ff3cff44acff4cffffffffffa14045ff25ff3d90ffb9ffa4ffae, 0x62ff545e3bffffadff9b4bff5affffffffff6294ff3b58ff5cff9bffb6ffafff97ff99ff66ff9aff4dff42ffffa878ffffffffffa640393b5eff4a8effffffff9e5866ffffff85ff9a43ff4b5cff3effffff9b3b5eff4d90ff5aff54ffa3b3ffffffff9aff9effb23cff515effffffff3d3b52ff4994ff4effa9ff4aff58ff62ffffff484cff3bffff4c28ffc2ff1dff98ffc4ff10ff5aff33ffa8ff32ffffffa4ff5152ff48ffa8ff46ff588fffb6ff27ffffff4dff935296ffffffff58acff48ff98ff4bff37a4ff3eff8fff96ffffff4b46ff4d49ff3f60ffffff3da4ff51ff3cff33ff605cffffffacff51ffa89aff93ff58ff9effff9b98ff5affa9ffa4, 0x649eff4bffffff54ff4bff91ffa3586692ffff4bff48ff4dffffffbba6ff9aff4dff9fff9798ffb7ff96ffc5ff46ffffffff4bffa45bff46b6ff9affa2ffff53ff9a97ffc7ff91ff94ff99ff43ffbdffa0ffa68effffffffa4a0ff9b4dff9a66ff44908dffffff2bff4398ff94ff4dffb2ffb1ff9eff13ff52ff68ff96ffff58ff62ffa5ff49ffb18eff50ff3fff90ffffff8effba37ffa59bff4affafffabffffffffa5ff4590abffc3ff8fffffffffffa82f5eff43ff6498ffacff85ffb6ffbbff62ff52ff68ff96ff4da3ff50ffcbc7ffffff8e85ff4dffffff4d6454ff4affb6ff3fff9aff78ffffff498e62ff3effffff38ff9b8eff98ff64ff50ff58ff, 0xff3fff2bff4b49ff99ffff94ff4dff93ffc1ff40ffbcff52ffa2ff99ff3fff9affff5297ff98ff39ff449668ff43ffffffffffff9c3c495bff3bff99ff93ffa0ff9660ff45ff42ff3fffffffffb9499c3eff91ff95ffffff49a448ff33ff39ff43ffffff4cff5bff42a45cffffff429e5dffc1ff44ff9a62ffffffff4852ff3bff49a4ff33ff98ffbbff4bff42ff96ff5c66ffffffff35ff3ca5ff58ff48ff5dff9e78ffa4ffff9eff97ff5898ffa2ff62ff445e8eff64ffffffff4da493ff5cff1dffb7ff49ff8eff5aff48ff53ff96ffff545effffffff43a0ff5364ff58ff49ff9cff8effb7ffff5b78ff4eff9bffa3ff94ff96a5ff3fffffffff5e8e58ff, 0xffffffff53415ea5ff5dff60ff435cffb8ffffffff5ba5ffa794ff98ffffffafb7ff48ff91ff5cffffffffff4dff3f424c2e53ff98ff5aff4bff5dffffffff464dff42b75ba4ff40ffffffffff273cff3eff4affa0ff41ff3affa2ff2effafffcbff2cff40ff1dff4ca75bff91ff2bff39ff48ff53ff97ff3fff4b49ffff9bffa7ffa5ffc2ffa2ff99ff95ff9796ffff58ff52ff3fff48ffa5ff33ff2bff27ff5cff4bff9aff97ff5affa2ffffffffff5a9e4a41ff3fff3bff60ff35ff3cffff3c5cff325bff44ff39ffc1ffffffffffff3c349e4aff584d5dffffff3bb3ff4dffffffffffa43cb99effbaff585bff28ff3effc1ff47ff37ff44ff35ff25ff39, 0xff66ff55ff4fffb7ffa9ff9dffa196ffffffff415bffa2ffc0ff9db3ffa5ffffa542ffc6ffcbffc3ffbaffa8ffff9d2dff39ff25ffdaffcfff3eff40ffb0ff3bffff5cff55ff5b5eff3fff9aff47ff66908eff4effffffffbda3aaff47ffffffff5e48ff3fffffff455834ff62ff2dff46ffff4d5ba4ffff489dffd6ffcbffceff9affcfff4eff66ff8f93ffc3ff42ff3effffffffff51ffa25e535cff3bffffffff425c53ff4dff48ff66ff5593ff96ffff518fffa9ffb790ff5aff4fffffffff64975c94ff4bff8e92ffffff4234ff58ff43ff96ff3fff4cff8fffbaffa5ff39ff3eff52ff97ff48ff5effff5bff5effa5ff52ff97ff53ff43ff6098ff99ff, 0xff20ff41ffffffffffff9e64331850ffffffab64ff9749ff21ff15ffb4ffa1ff23ffffff58ac96ffa2ff46556690ffafffffffffffff9e5e415ba5ff4dffa1ff55ff95ff58ffb1ffffa843ffa6ffacff3fff47ffff40ffa5ff9dff68afff35ffffff5aff5eff5b51ff58ff60ff9e8fffffffa5ff40ff4aff5241ffffffff41a45a4dff43ffffff4dff43ff4aff5cff58ff42a455ffffff949effa453ff31ffb0ff47ff3bffff3cff52ff53ff55ff585e93ffffff4d5a62ff4bff66ffffffff9eff9449ff93ff55ff5e60ff8fffacffa4ff4fff51ffffffff955eff8f515cffff4c43ff52ff66a2ffffffa451ffffffffa568ff60a4ff9593ffb8ffb4ff49ff4b, 0x44ff4fff53ff5852ffadff4bff48ff5cffffffffffffbeffc42768ff64ff3bd5ff51abff4bff43ff94ffb0ff44ff53ff4fffffffff534f1dffa1ff5bffff58ff60acff45ffc8ff5affffff4fff64ff5e9d9affaaffffffff3eff45ff44ff485eff8fff34ff4dabff5bff4bff94ffff5b60ff5aff43a25cffffffacff50ff5c64ff5eff42ff43ffffffffff40a65ec0ff68ffaaff42ff94ff9eff3eff9affff58ff5043ffff33ff42ffab4dffffff43ff482797ff47ffffffff64ffacbdff11ffc7ff3effd5ff9e48ff9aff4d9f55ff8fffffffc84dff43ff3fff9affffff9d94ff3aff605aff5e5b93ffffffffffac3babff3658ffffff49ff435856ff9eff4d, 0xffffff42ff3f94ff62ffffffff58c4a4ffff54ff58ff9effac9dffccff3dffaeff3eff49ff3cff3fff53ffffffffff6058ff9aabff9dff9f9396ffb7ffb5ffbaffa9ff45ffa14dff51ff5effffffffff54ff3f3bffb393ff8f5bffffff54ff9d51ffa55effbaff]

private lemma ok2 : checkCert 0x2206c000000000000000000000000000 0x4dc090000000000000000000000000000 4711 11 code2 = true := by
  decide +kernel

end G14Leaf_H2_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro c hr hb s hs hR hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact G14Leaf_H2_H3.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H2_H3.ok0
  · exact G14Leaf_H2_H3.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H2_H3.ok1
  · exact G14Leaf_H2_H3.closeMask hr hb hR hB (by decide +kernel) (by decide +kernel) G14Leaf_H2_H3.ok2
