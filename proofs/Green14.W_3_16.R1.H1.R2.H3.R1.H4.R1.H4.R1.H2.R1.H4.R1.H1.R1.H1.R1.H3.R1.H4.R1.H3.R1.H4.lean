import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1

-- Credit: @GusEllerm

namespace Green14Proof_H4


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

private def collectLeaves : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) × ℕ
  | 0, R, B, code, acc => ((R, B) :: acc, code)
  | fuel + 1, R, B, code, acc =>
    let v := code &&& 255
    let rest := code >>> 8
    if v < 238 then
      let (acc1, rest1) := collectLeaves fuel (R ||| (1 <<< v)) B rest acc
      collectLeaves fuel R (B ||| (1 <<< v)) rest1 acc1
    else
      ((R, B) :: acc, rest)

private lemma collectLeaves_subset : ∀ fuel R B code acc p,
    p ∈ acc → p ∈ (collectLeaves fuel R B code acc).1
  | 0, _, _, _, _, _, hp => List.mem_cons_of_mem _ hp
  | fuel + 1, R, B, code, acc, p, hp => by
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
    ∀ fuel R B code acc,
      InLanes 1 R → InLanes 1 B →
      (∀ p ∈ acc, InLanes 1 p.1 ∧ InLanes 1 p.2) →
      (∀ p ∈ (collectLeaves fuel R B code acc).1, InLanes 1 p.1 ∧ InLanes 1 p.2) ∧
      (ValidLane c R B 0 → ∃ p ∈ (collectLeaves fuel R B code acc).1, ValidLane c p.1 p.2 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro R B code acc hR hB hacc
    refine ⟨fun p hp => ?_, fun hv => ⟨(R, B), by simp [collectLeaves], hv⟩⟩
    simp only [collectLeaves, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hR, hB⟩
    · exact hacc p hp
  | succ fuel ih =>
    intro R B code acc hR hB hacc
    unfold collectLeaves
    dsimp only
    split_ifs with hvlt
    · obtain ⟨hacc1, hval1⟩ := ih (R ||| (1 <<< (code &&& 255))) B (code >>> 8) acc
        (inLanes1_or_bit hR hvlt) hB hacc
      obtain ⟨hacc2, hval2⟩ := ih R (B ||| (1 <<< (code &&& 255)))
        (collectLeaves fuel (R ||| (1 <<< (code &&& 255))) B (code >>> 8) acc).2
        (collectLeaves fuel (R ||| (1 <<< (code &&& 255))) B (code >>> 8) acc).1
        hR (inLanes1_or_bit hB hvlt) hacc1
      refine ⟨hacc2, fun hv => ?_⟩
      cases hcv : c (code &&& 255)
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

private def checkChunks (rounds : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: rest =>
    let xs := x :: rest
    let chunk := xs.take 2048
    let packed := mergeAll 12 (chunk.map fun p => (1, p.1, p.2))
    let m := packed.1
    propUntilDead (repLane low238 m) (repLane 1 m) rounds packed.2.1 packed.2.2 &&
      checkChunks rounds (xs.drop 2048)
termination_by xs => xs.length
decreasing_by simp

private lemma checkChunks_sound {c : ℕ → Bool}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (rounds : ℕ) :
    ∀ xs : List (ℕ × ℕ),
      (∀ p ∈ xs, InLanes 1 p.1 ∧ InLanes 1 p.2) →
      (∃ p ∈ xs, ValidLane c p.1 p.2 0) →
      checkChunks rounds xs = true → False := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h k ih =>
    intro hin ⟨p, hp, hvp⟩ hchk
    cases xs with
    | nil => simp at hp
    | cons x rest =>
      unfold checkChunks at hchk
      rw [Bool.and_eq_true] at hchk
      have hsplit : p ∈ (x :: rest).take 2048 ∨ p ∈ (x :: rest).drop 2048 := by
        rw [← List.mem_append, List.take_append_drop]
        exact hp
      rcases hsplit with h1 | h2
      · have hmapIn : ∀ q ∈ (((x :: rest).take 2048).map fun p => (1, p.1, p.2)),
            InLanes q.1 q.2.1 ∧ InLanes q.1 q.2.2 := by
          intro q hq
          rcases List.mem_map.mp hq with ⟨p', hp', rfl⟩
          exact hin p' (List.mem_of_mem_take hp')
        obtain ⟨hpR, hpB, hpVal⟩ := mergeAll_sound (c := c) 12 _ hmapIn
        obtain ⟨j, hj, hvj⟩ := hpVal ⟨(1, p.1, p.2), List.mem_map.mpr ⟨p, h1, rfl⟩, 0, by omega, hvp⟩
        exact propUntilDead_sound hr hb hj rounds _ _ hpR hpB hvj hchk.1
      · have hlt : ((x :: rest).drop 2048).length < k := by
          rw [← hlen]; simp
        exact ih _ hlt _ rfl
          (fun q hq => hin q (List.mem_of_mem_drop hq)) ⟨p, h2, hvp⟩ hchk.2

private def checkCert (R0 B0 fuel rounds code : ℕ) : Bool :=
  checkChunks rounds (collectLeaves fuel R0 B0 code []).1

private lemma checkCert_sound {c : ℕ → Bool} {R0 B0 fuel rounds code : ℕ}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hR0 : InLanes 1 R0) (hB0 : InLanes 1 B0) (hv0 : ValidLane c R0 B0 0)
    (hchk : checkCert R0 B0 fuel rounds code = true) : False := by
  unfold checkCert at hchk
  obtain ⟨hlIn, hlVal⟩ := collectLeaves_sound (c := c) fuel R0 B0 code [] hR0 hB0 (by simp)
  exact checkChunks_sound hr hb rounds _ hlIn (hlVal hv0) hchk

private def buildMask (b : Bool) : List (ℕ × Bool) → ℕ
  | [] => 0
  | (x, v) :: rest => (if v == b then (1 <<< x) else 0) ||| buildMask b rest

private lemma buildMask_sound {c : ℕ → Bool} (L : List (ℕ × Bool))
    (hL : ∀ q ∈ L, c q.1 = q.2) (hbd : ∀ q ∈ L, q.1 < 238) :
    InLanes 1 (buildMask true L) ∧ InLanes 1 (buildMask false L) ∧
    ValidLane c (buildMask true L) (buildMask false L) 0 := by
  induction L with
  | nil =>
    exact ⟨fun _ _ _ h => by simp [buildMask] at h,
           fun _ _ _ h => by simp [buildMask] at h,
           fun _ _ h => by simp [buildMask] at h,
           fun _ _ h => by simp [buildMask] at h⟩
  | cons q rest ih =>
    rcases q with ⟨x, v⟩
    have hx : x < 238 := hbd (x, v) (by simp)
    have hcx : c x = v := hL (x, v) (by simp)
    obtain ⟨hR, hB, hv⟩ := ih (fun q hq => hL q (by simp [hq])) (fun q hq => hbd q (by simp [hq]))
    cases v
    · simp only [buildMask, show (false == false) = true by rfl, show (false == true) = false by rfl, Bool.false_eq_true, ite_true, ite_false, Nat.zero_or]
      refine ⟨hR, ?_, hv.1, ?_⟩
      · rw [Nat.or_comm]; exact inLanes1_or_bit hB hx
      · intro y hy hb
        rw [Nat.or_comm] at hb
        exact (validLane0_or_bit_B hv hcx).2 y hy hb
    · simp only [buildMask, show (true == true) = true by rfl, show (true == false) = false by rfl, Bool.false_eq_true, ite_true, ite_false, Nat.zero_or]
      refine ⟨?_, hB, ?_, hv.2⟩
      · rw [Nat.or_comm]; exact inLanes1_or_bit hR hx
      · intro y hy hb
        rw [Nat.or_comm] at hb
        exact (validLane0_or_bit_R hv hcx).1 y hy hb

private lemma closeBranch {c : ℕ → Bool} (L : List (ℕ × Bool))
    {R0 B0 fuel rounds code : ℕ}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hL : ∀ q ∈ L, c q.1 = q.2)
    (hbd : L.all (fun q => decide (q.1 < 238)) = true)
    (hR : buildMask true L = R0) (hB : buildMask false L = B0)
    (hchk : checkCert R0 B0 fuel rounds code = true) : False := by
  have hbd' : ∀ q ∈ L, q.1 < 238 := fun q hq => of_decide_eq_true (List.all_eq_true.mp hbd q hq)
  obtain ⟨hRin, hBin, hv⟩ := buildMask_sound L hL hbd'
  rw [hR] at hRin hv; rw [hB] at hBin hv
  exact checkCert_sound hr hb hRin hBin hv hchk

private def code0 : ℕ := 0xffffffff6a3061ff93ff24ff8fff89ffa1ff1cff67ffffffffff3dff436a83ffb5ffb0ffa3ffa1ffd0ff3aff56ffcaff8593ffffffffff936a5f61ff56ff4d91ffffffff8d616a8fff65ffffffffffff6a49205e3089ffffff5fff93ff8dff7461ffa1ff8fff8918ff1cffffffffff83437693ff85ff8bff8fff91ffd6ffa1ff67ffa4ffff8fcaff36d8b6ff42ffffffffffff43ff4e89a124ff4dffab6aff74acffff47ffffff5547ff4bff49ff20ffffffff638999ff8dff914dff85ff3bffa442ffbeff59ffffff43ff9fff47ff49744e70ffffff3a6aff42ff44ffc8ffffffffa149ff43ff7389ff91ff85ff67ccff2c68ff4fffffff55ff4963ffffff3a474fff5eff39ff65ffb1ffff93ffb167ffff8f3bffffffffabffb593ffacffb347ffaaff8dff8fffafffff4f89ff30ff65ff41ff67ff4bffb1ffffff6191ff8f495fffffff47ff8393ffffffff4793ff67ff8344ff4176ff79ff45ff68ff5fffffa1ff8f49ffafff6543ffffff8393ff91ffff73ff67ff61a5ffb5ff71ff65ff4dff8fffffffffff8d6793ff9bffa1ff73ff8f76ff68ff59ffff67ff8f49ff99ffff99ff8f3bff29ffff4363ff6589ffffff8393ff495f56ffffffffffff47ff6affa39367ff8bff631c89ff49ffacff79ffa5ffffffff49ff678d898fff73ff65ff99ff91ff324248ffffffffffaa91ff8d5fff59ff3561ffffffffffb5b3915f93ff65ff99ff8fffffff67a189ffffff678dff85ff8bff69ff63ff99ff31ff61ff56ff36ffccff4dff59ffff67ffb0ffa1ff9949ffcaff73ffaaff43ff9bffffff83ff4347ffaaff59ff519170ff5e4cffffffff935cff48c6ffb1ffb3ffa3ffffff5fff6997ffa3aaff4cffc5ff30ff8bffb0ffffff6789ffc2ffbda1ffcaff79ffffffb1a1ffafff9fff30ffacffdaff79ffa3ff68ffb3b2ffc0ffadffffffb0a3ffff4974ff4cffa5ff55ff51ff6dff73ff48ff59ffffb0ff4dc6ff79ffff93ff63ff67ff61ffb383ffbbffadffffb39dff9f99ffffb091ff85ffffffffff83ffb389ff47ff59ffa193ffaaffff9dff9391ffccffffffafdaff9f99ffff9da548ffc8ff51ffffffffffffabff4793b3ffa189ffa5ff9fff65ff5fff9148acffb0ff7480ffffff744dff69ff6aff63ff6dff3dff50ffffff304383ff45ff41ffb1ff79ff4fffa1ffa0ff55ff40ffffffffffff5d434eff85ff8dff6a97ffa0ff99ffad74ff40ff4c34ffb2ffffffffff478db3ffbfffab5fffadff73ff55ff1aff59ffbeff50ffff69a1ff79ffffffffbf5fff6a85ffad74ffa7ffffffafff7480ffad83ffbcff9948ffa3ffffffff434dff6aa1ffa7ffffff8ba1ffd3ffbfffafffa7beffffffa363ff6affa1ffb9ff5fff8bff99ff5874ffabff79ff40ffd8acffffffff5f4880ff85ff8dffbfffb0ff5dffadff58ffa3ffffffff9380b391ff51ff6dffa5ff76ffaaffc5ffffff935facff65ffff48ff83ffacff9f9961ff7dffffffffff4c5f4880ffadff87ffa1ff6dff63ff99ffa3ff67ffdeffff63acff79ffffffffb393ff9fff87ffac5f61ffffffff61b030ff4883ffa7ff7d9dffffffffff4c767493ffffff7d7691ffd2ff97ffffffff6aa374ff83ffb2ffffffb3a3ff5f91ffa5ffffffff8d676a97ff6dff4cffffff6dff744e9948ffff4fff6aff97ffaaffffff839361ffa5ffa0ff87ff9fff5fff79ff6dffc5ffbeffffff93ff3a3176ff59ff55ff4cff67ff9924ffb05ca4ffffffffff8b63bfffafffc6ffa3ffb0ff39ffbd89ff61ffffffff69ff89c2bcffa4ffffffffffc867a1beff63ff9dffa0ff99ffffffff8967ff69adb0caffa3ffffa1ff63ff99ffa3acff6893ffffffffffb0ff489367ff73ffad898dff85a688ff62ffffff8fff9f91ffa3ff88ffb2ffffffff7bafff8380ff58ffabffb0ff99ff9fff79ffffffff5f5cff79b2ffbbff99ffdeffaf88ffffffff79a1b2ff996dff8fff71ffffff677bff62ff8fff79ffa1ff48ff58ffb2ff88a393ff85ffffffff6dceffc4ff79ff9bff83ff8dff48ffc1ffbbffb3a3ffff7b99ffb6ffc5ffe8ffc0ff9fffffafcaffabffb0ffc8ff40ffd6ffffa3ffb249ff59ffffff797bff58ffa3ff85b5ffff9bff9f9170ffffffff7bb05cff70ff8dffffff58ff7b99ff9bff80b2ffb6ffd8ff9fff65ffc4a7ffffffff4f69ff71a3ff48ff79ffffff5c4f6dffffffff4765ff4fa3ff7189ffabff40ff56ff61ffff89ffb380ffffff8dff88ff79a1ffabffb3ffffffffffb579b067ffafff4fffff6d9bffb6ff3fff4dff9fffa9ff74ff5eff8bff5fffffd8ff3052ff687bffffffff5f4cb171ffffffffb07b70ff48ffffffffff8d435fff89ffdaff4e4888ffa9ff9bff7180ffffffff5eff6d74b6ff71ffffc2a1ff52ff79ffafa393ff49ffffffff63ff1947ffb5ffb0ff59ffa1ffafffffa167ffbdffb3ffab89ffbbffc2ff71ff79ffffffff93ff83706751ffff7074ffffffffff6765ff7189ff63a3ffb8ffafffbbffffff706374ffa9ff68ff85ff40ff6dff79ffffff674cffb0ff74937bffffffff6747ff83ff7bff74ff85ff9bdaffbb9f99ffffffff9bffb35fff51ffff5fff83ffb37bffa9ffc5ff79ffabffff7b99ff52ff9fffa393ffa5ff85ffffffff4c807bffc2ffa5ff9f70ff65ff12ff6d91ffffff9bff79ffa16dffdaff3aff59ffc7ffff4cff74ffa1a3ffb9ffb3ff5eff9fff80ff528fa0ffffff70ff5d47ff41ff44ff2fff62ffff435cff35ff49ff31ff39ff4dff3fffb8ff59ffafff87ffffffff7bff709bffa9ffc8ff8024ff68ff69ffffff6da1ffffffffff707bb2cfffabffb8ffd8ffafff51ff52ffa3ff8bff87ff85ff8fff5eff59ffffff6270619bff34ff49ff413cff3fffffffff874743ff6d48ffff9b9979ff89ff63ff9fffffffff9f488bff55ff6dff61ffb8ff8fff62ff80ffa7ff9165ffffffffffffff71b22470ff80ff48ffb5ff63a193c4ff58ffc0ffffffffffffb18fc552ff6d9bffc8ff5dff99ff89ff4effff6dff9fff9993ffffff448fb8ff49ffffffff635d44ff26ffc6a0ffffff63ff1626ff4e70ff22ff1cff62ffffffff9fff9b8fffa3ff99ffb848ff70ffff4d36ff62ff14ff20ff5eff49ff22ff51ff0c58ffc474ffffffffffbd8bff43a1ffa7ff74ff55ff6dff6793ff61ffffffffffffbda3a1ffbc5dffcdffb5ff55ffa0ff9fff61ff5fff74ff6dff9993a9ffb3ffff47ff9fff3bffa7c5ff65ff85ffffffffbca3ffb3ffb947ffc5ffb8ffb1ffa5ff58ff6dff79ff3dff51ff85ff6591ffd888acffffffff7089ffadbcffa4ff4dff74ff88ffb0ffffff69b3ff7bff71ffb1ffb0a0ffa9ffffff83ffb37b9fff4fffa7ff58ffffb3ffa3ffb0ff9fff718bffffffbdb2ff79ffb1ffbfff71ffffffff47bc8dff71ff62ffb0a3ffa0ffb3ffff67ffb0ffa3ffceff6dff4fffd8ffa0b5ff59ffffffcd67ff6dffb1ff7bff79ffbfff88ffb0ff8dff71caff9fa1ffffffffbc88a1ff71ff7bacffffffffff56ff4f7b6d70ff34ff4effa0ffd8ffbbff48ff87ffadff71ff85ff61ff8bffffffff6d8970ff68ff47ff61ffafff7bff4fffa4ffa1ff8ba3ffb8ffffa3a7ffffffffffbcffa37bff6dff55ff5e79ff71ff74ff6370ffe8ff8bffffb8ff87ffa3ff70ff6361ffffff796d93ac9bff49ffffffffffa9b1c8ffb8ffa3ff6dffa09fffffffffff79a0ff6848ffa16dffff79ff74acffffff6d48a3ffff5861ff6293ffffaca78fa68cffffff49ff4cff50ffffff794f6aff2bff22ff55ff53ff628fffb0ffff8391ffbfffabffffffff99a1ff628ca5ff4bff71ff9bff73ff24ff88ffffffffa34e88ff6aff8fffc8ff6997ffffffff6d56ff4cff458fff71ff9bff885fffffffff4c508f74ffffffffff5dff6d48ffb1ff3d6aff508fff99ff51ffa0ffffffb18f91ff36ff28ffff9124ff31ff3aff4eff62ff8cacff8dffffffff8330b0ffacff58ffa0ff9bffffffffff504f83ff63bc71ff74ff73ff3cff88ffffff6aff67ff835dffffff6343ff6765ff7dffffa06dff9bff71ff73ff51ffa6a3ffffffff4863ffa356ff73ff80ff83ff51ffffff49ff4163ffb06aff58ffffff67ff4fff4963ff71ff52ffacff6a3cffffff654bff83ff71ff3bff679fffff6a7b99ff45ffffffff6dafff9743ffffffafbca3ff99ff7bffff7b9bff5cff71ffff3d55ff7dffadffffffb5a3ff7ba0ff9fffffffffffff6dff67af44a1ffd6ff2cff34ff3cff50ff65ffbfc0ffaaff9756ffd4ffffff6550ffa0ff80ffaf74ff58ffffff9bff71ff63ffb9ffc8bcff74ff7ba68fffffff63ff67ff4bff43ff55ff59ff5fffadff1048ff39ff5cff26ffbeff40ff7bff52ff30ffffffffff63304344ff5274ffffffff8fff67c848ff41ff55ff9fffadff71ffd4ff52ff7bff58ff24ff3aff5fbcff3cffa6ffffffa367ff97ff36ff41ff5fb0ffffffbcffb0a3888dffffff4cb0ff83ff65ff6dff51ffacff3cff9bffb1ff73ffff65ff63ffffa067ffbfffe1ff9bff51ffa6a3ffffff4fff5dbc71ff55ffffff52ff6a88ffacffb0ffffff48ff6356ff4cff2cff2fff34ff39ff71ff4bff59ff44ff55ff35ff83ff3cff52ff80ff51ffffffff7da3ff9763ff836aff58ffac4eff30ffffff6a6dff83ff65ff679f99ffffff556a7bff45ffffff6dff5fafff63ff7bffb5ffffff7b4455ff39ff5cff71ffffff9763ff5fff6dffa3ff87ff4fff654cff9fffffff7bff63a7ff71a6ffffff7bafff9bff3dff7dffa7ff97ff3cffa674ffffffff55a063ff7dff5fff49ff71ff7b568fffffffff63a3ff71ff3aff5cff76ff55ff3dff65ff67ff7bc1ffb2ff9bffa1ffff9bffaabeffadffff83ff67ff4cffffffffff746dafff55ff3d48ff67ff4cc8ffadff9bff7bffa6ffff67ff5f58ff73ff3abcff3cffffff63ff67a3ffbcffadff5fffffff63ff414cff565cffff9b39ffeaffb5ff4eff18ff7bb0ffffffb0a3ffadff20ffaaff36ff6dff41ff55ffa6ffca888d3fffffff657bff63ff71ffffffff56ffa3af48ff49ff51ffb0ff39ff5cff63ff7b67ffff48ffa39fffffffff5648ffa0ff5c67ff6aff9bffa6ff4cffcaffacff52ff63ffff4f71ff5597ffc0ff80ffffff48ff63ff5cff52ff4c4effd4ffacff74ff51ffffffa7ff974e6affc5ffaaffff679fffff637bffad99ffffffff6d4cff88bc5f31ffffff4f63ff71ff55ff7bffffff4856ff4cff6349ff4eff51ff9bff34ff52ff5cffacffffffff4cff56c0a9ffb0ff5fff6dff65ff9fff8dffff9fff87ffa35cffff51acffffffbfa9ffb5caffb1ff9bffffffff80ffbfb267ff6dffa3ffffff7b65ff5fff67bcffacffb5ff99afffffaca6a1ffffff40ff4c67ffffff67485fff1cff3cffafff5dffffffffa1674856ff34ff7bffa62cffffffbcff8dafffb0ffc1ffa6ff88ffadffb559ffffffffa0a3ff9963ffffa97bffcaff51ff59ff9bffb0ff58748cffffffff6755ff6d4cffa3ff10ff58ff63ff4fff59ffffffa3a174ffacffffff9bff63a365ffffff9b4fff5dffff4cff9bff5fff6576ff6dff74ff88ffff63ff4fff67ffa1ff58ff71ff52ffa6a397ffffffff3fa3ff5f43ff63ffffffff6a5da367ff31ffff83558d69ffffff344cff74ff58ff29ff73ff3dff4fff51ff4eff8dff67ffffff678dff8cff32ff51ff97ff745cff5dff7bff5fffb66289ff85ffffffffffff67a9ffa3838035ff65ffcdffff345fff52ffb5ff6dff5cff58ffffffff9b8083ffa662ff63ffff9b59ffff63ff4974ffffff56ff50ff4b2fffadff62ff49ff73ff3fff63ffff88ffb0ff50ff65ffa6ff4cff69ff31ff58ff8cffa0ff6267ffffaa5fff598dffffffff87b0a3ffb9ffff63ffa3a5ffa0ff73ffaaff59ff74ff55ffffff6a4eafffadff65ffffff55ff4b83ff679f99ffffffff63b5c3ff55ffb9ff5fff4bff4cff99ff9bff65ffffffa3ff9bffafcbffb9ff5fbcffcaff3cffffa9ffa3c0ff87ffffb9a6ff628fffffffadff809bff9fffa3ff63ff85ff55ff5cffff9bff6591ff5dff7dff73ffffff9b5fff6aff50ff88ff65ffc1ff49ff858dff67ffffffff63c1bcffa3ff67ff4fff87ff85ff9fffb5ff20ff62ffaaffffffc379c0ffb9ffa68fb1ffabffffff9fffabffbfffff799bff7dff89ffa9ffffffa9ffabffbf4eff9bb9ffff79b1ffd0ff99ffbcffffffffff5c485f79ffafffa0ff55ff6374ff62ffff63ffb9ff9bff4fffb1ffd8a68fffa5ffc4ffffffff634874ff79ffa9ff40ff24ffc0ffa0ff808cff73ffffff556a91ac61ffffffff83c1b0ff99ffadff31ffafff3dffd8ff73ffc4ffabff52ffacffff9b7bff9fffb5ffa5ffb2ffffb080ffffffa3ff87ff7bff9fb089ffff6388ff58ff74ffa1ffa9ff85ffffffffff8374ff56a1ff67afff49ff58ffff4c5fff28ff6affa6ff24ff9fffffffff63ff85aa48ff58ff67c8ff79ffffff7b5fff67b0ffffffffb06789888d9dffffff97ffbf5fff79ffff5dcdff85ff99ff9dffa6ffffffffff5f8d4cff5dff87ffa6ff3d48ff5258ff62ff71ff51ffffffffb18d8950ffa3ff24ffffffffffff4c61a983ffbfffa7ffa3ffbeff9dff31ff53ff4bff1cff3aff7348ffff6979ff62ff99ff10ff67ff55ff71ff51ff7bff58ffe8ff2480ffffffbf8fff7dffabff5fff59ff71ff9bffffffff3d488fffabff79ff7dff5980ffe4ff9dffff71a6ffffff3dff7dff4344ff7924ff41ffd4ff58ff62ffffffffa98fff9b48ff58ff85ffa6ff99ff7bffabff51ff2474acffffff73ffb1adff85ff99ffa3ffcdffffffffffa9bc4889ff5fff74ffdeff59ffa78088ffffff74ff80c1ff7bff52ff9fffff80ff7bceffd9ffbdff63ff97ffffc1a3ff4fffacff88ff4cffbeff71ff5cff99ffb2ff5fffffffffffff5d6a484eff9fff7980ff30ff34ff5cffd0ffd4ffbdff7bff6dff59ff8dffff6aa3ffff48ff79ffabff8db9ff71ffb2ff52ff4cff998fffffffff615979ff48ff6dff5fffbbff5cffff7bb1ff71ffbdff52ffac9ba0ffffffff637480ff26ff34ff30ffff746dffa0ff5fff88ffc5ff79ffff4e35ff8dff55ff4cff67ff59ffffff5980ff7bff6dff41ff5fff674bffffffff634fffb68024ffa6ffffff5d7bff5fbcff50ffffffff74a9ff9dff8880ffb1ff87ff79ffffff7489a3ffabff56ff55ff6dff4cffff5999ffa6ff91ff8dffbcff5061ff71ffffffffa36a5dff87ff50ff62ff4eff3aff79ff995cb093ffffffff6183ff67ff51bfffa7ff9dffdeffacffa1ffafffff5673ffa0ffffff354cff6aa3ffffffa14b6dff58ffffffff6183ff67ffa3b0ffacff733cff74ffff73ffafffffff565567ffff63a3ffff639d7bffffff5dff7bff556aff6dffa0ff62ff61ff3bff74ffffff55ff4b61839fffffffff8940ff5967ff71ffa5ff39ff43ff49ff9bff53ff6dff5cffffffff355161ff67ffa7ffc7ff71ff0affa0ff9fff69ff55ffa3ff6dffbcffffffffa77b80ff49ffffffff556780ffa3ff4935ffffffff69ff634ea1ff43ffb2ff55ff71ff2cff2041ffffff9b62ff4eff43ff11ffbf5c4cffffffff62b0a3ff87ff9bff55ffd2ffabffc5ffd8ffcca683ffb6ffb1ffacffffffff53a36dff7bff4eff31ff52ff40ff2cff99ffff875dff4bffffa361ffb6ffacffffff3fff4f9b5979ffffffff4effa17bff9fff53ffb0ffabffa667ffffffffb289a1ff6d87ffbbff43ffe4ffff5580ff34ffceff45ffcdffb1ff79ffffffff99ff9f358361ffff7b59ffa3ffff489b56ffffffff4fa353ff89ff9bffb9ff2aff83ff59ffffff4c7bff6255ff51ffffff9f6239ffacff58748cffffffffa3ff5d67ff55ff716aff74ff51ff73ff83ff62ff6dff3affff4eff3aff5dff3cff59ff51ff67b0ffb5ffd8ffff99acff56ffff59a0ffbdffffffff89ffa1b0ff565dff67ff35ffbdffb5ffa5ffb1ff6dffffffffb067ff63ff6dccffbb99ff58ffff89acffabffd887ff7b97ffffffff6374d8ffb2ff71ff4cff41ff48ff56ff87ff99ff67ffa3ffff61ff4eff55ff62ff51ff59ff73ff5dff63ff1cff71ffffff4e8356ff2cffa3ff67ffb9ff5880ffffff4062ff89ff87ffffffff67ff613cff6383ff89ff71ff7dff59ff56ff0a80ffabffffff80596aff5cff50b0ffffff6374ff9bff79ff59ffff83b0ff52ff5dffa3ff5cffabff97a0ffffff48ffa69bff97ff87ffa9ffb5ffabffd3ff79ac93ffffff9bff6aff67ff51ff4ca3ffffff6a5dff4171ffffff97b1ffa1b9ffff69ff61ff6783ffffff5dff3f7bff73ffffff83ffa1a5ff7bffbfff6d67ff9756ffffffff6267ff7bff71ff63a3ff5dffebffdeffd1ff24ffb9ff9bffffffff67a3ff41bca1ff2cff69ff12ff59ffff63b1ff5c8cffffffff7bffbcbfff63ff83ff7389ffffa1b6ff9dff97c8ffabffffffffffa1ff6dff5189ff7d5d67ff9bff74ff3fff4cff9fffffff7dffa1ffc86756ffffffff9b515083ffff7441b0ffffffff67597bffadffa3ffffff7b74ffa1b2ffceff97a0ffff9b798dffffff63ff5183ff53ff97ff7dff61ff6dffacff9bffffffb0ff6aff4183ff8cffff799fffceff49ffa0ffacff99ff56ff5d7bffff63adff58ff7391709affffffff7b7997ff4effc6ffb1ffb2ff99ffffffff799aff6867ff62ff99ff7b8cffc2ffaaffffff4eff9799ff8bff43ffadff5fff47ffb3ffffff62ff8b977bb0ff74ffffffffff9f79ffbfff8ba1ff50ff5967ff74ffffffffaf744e99ffb3ff97ffaa88ffffffff51ff6aff5d3abfffffa1b1ff1affff8fffbc79ffbeff73ff63ffa4ffffffff9b7b47ff8fff3bff44ff71ff4bff9a62ffffffffb13f8fff8cff7148ff4dff74ffff9affb1ffa7ffff9bff51ff6affb17bff43ffc4ff48ff74ffa4ff29ffcdffc150ffffffffffa7407bff67ff8f7999ffffffffff47ff6a3aff4ec07bff63ffffffffb2ff99473aff3dff4367ff28ff2cff55ffccff44ff97ffffffb1af8fff7368ffffffffffffffff9b5047ff29ff517b3affb2ff99c0ff4eff73ff5fffff8f48ff6779d0ffffffffff79ff99a7ffb3ffaba1ff3fff8bff97ff4d4eff69ffb188ffffffffa7ff5f5dff79ff4dff8c4effb124acffffff5dff40c0ff68ff88ffffffff6d9f99ff67ffa1ff5fff71ff8dffb2ffac9affc6ffffffff5029ff41ffa1ff687bffff6aff4cff5571ff3dff27ff74ff59ffff7badff7dff8869ffffffff7b8bc0ffffffff917b8bff9ab0ff4eff04ff12ff7462ffff69ffffffff9bffaab871ff5dff50ff5c8bff79ffadffffad91ffffa1afff3bff51ffffffffa158ff507bffadffac9affff8b88ffff7b99ffffffffff5d32ff686aff8d5fffffffffffff58af795fff63bc9bff99ffabff71ffffffffff69475fc8ff58ff68ff71ff4cffc4ffe1ff3aff9997ffff9bff584fffa7ffffffffaab36388ff8b85ffffff796aff5f83ff73529dffffffff7d8bff88ff83ffff8badff52ff8cffb0ffb39fffffffff749fffadc09bffffffffff4c585f9aff62ffb8ff91ffb3ffc88fff85ffffffffff4fff795f40ff5862ff69ff91ff88ffff625dff6dff59ff52ff31ffff59ff6299ffffff519bff67859dffffffb1ff63ffcbffabff5fff4fff798fffffffff504f62ff63ffa6ff4dffbcff69ff8cffffffffff40ff585fff63bfa585ff91ffafff73ffab9bffb3ffffffff51859bff59ff67ff7d9dff88ffa4ffffffff628fff9bff4fb8ff79ff4dff6599ac61ffffffff69799bffa9ffb2ff71ff51ffffff475dff7943ff73ff40ff67ffff9b61ffc1ffa4ff9aff74ffffffff32749affff9bff8fff41ff69acff08ff73ffadff8bff97ffc5ffa1ff5eff3cffc6ff8cffa448ffc2ffffff71acff8cff61ffff475fff53ffabff43ffc5ffff7169ff97ff8b52ffffffff43ff61ff523cff6aff4fffbcffcdacff73ff67ffc5ffe4ffff5dff52ff61ff73ff53ff43ff69ff67ff5fff74ffc5ff4f58ff4cffc6ffffff794e34ff55ff83ff8dff20ff56ffff43ff58ff9aff5fffffff4c5f52ffa1ffffffbea1ff6aff9affa9ff9dff7dffc3ff42ff71acffffff85ff71acffa1ffc3ff9fff42ff83ff8dffc6ffb1ff8fa4ffabffffffffff7967acb2ff9fffc7ffb58cff9948ffffffffb1a9ff3cff71acffc624c8ff5cffffadffb2ff99ffa6ffffffff6a3c79ff6dffd8ffa6ff63ffbfff71ff55ff85ff9dffffb29bffffff8fff67a1ff9db1ffabacff97ff30ffc6ffffffffff5547acff8fff79d3ffc5ff8dffc6ff58ffb9a4ff7368ffffffffff58404effa9ffbeffb5ff9aff3cff74ff4348ff7bff50ff99ff85ffacffffffa1ffa430ff3cffff3cff85ff4dff99ffcdff8bacff9dffffff598fff53ff67ff99ff8348ff24ffffffff619bff99acff52ff6dff69ff4eff8bff97ff9dffa4ffbeff8d58ffb579ffffff719dff97c6d0ffffffffacbeff8ca1ffb3ffc5ff9affffff6174ffb1ff67ff58adffc8ff3cffa9ff97ffffffff6948bfffa7ffb1ff52ff9a85ffc6ff9dffffffffffa179ac3cff489988ffffff8bff5f30ff61ff99ff4dffffff6dff7197ff9dffadffff5f9affffffbe9fffa962ffabff59ffdaffb3ff99ff4eff56ff8cff8b5cff88b093ffffffffff93bc9f88ff40ffa6ffff8b34ff2fff2cff51ffb9ff83ffacff9dffff9f62ff1cff20ff3cff4dff52ffffff9fffa1ff52ff50ff4dff5cafff8bffb0ffffff528d9dffb97bff97ffffffbc97ff9d71ffffff9f83ff63ff9399ffffff67a1ffa9ff63ffb3ffadffabffdfff88ff97ff71ff93ff62ff99ff83ff4dffb0ffffffff415548ff61ffff97ff4bff52ff61ff2fff7b3dffff5fff6751ffffff99ff975574ffffffffa76788ffc8ffb0ff62ff61ff9f47ffff9f4d4eff5effffffffbc88ff9a48ffacff20ff45ffa1ff62ffb0ffffadc0ffb2ffafff7bff6dff4da6ffffffff7bafff996759ffffffff52bcff4e47ff59ffacff20ff83ffffffffa1ff994840ffffffcd9affa1ffb5ff8cccffd9ffffffa1a6ff8b9fff5effc4ff74ff20ff31ff69c0ff4dff7bffffffff7b4dff83bcff6250ffadffffff48ff714dff52ff47ff67ff40ff5fff62ff36ff5158ffffffffa7ff9fb2ffa6ffacffc8ffbcffaf67ff83ff50ff20ff3cff6dffb5ff4bff52ff4dffabff93ffa5ff97ffffff4e63ff6799ff7488ffffffadff99a6ff97ffa7ffa5ffc4ffc1ffb5b04fff0cffffff8b61ffffffffffc8ffad4e88a1ff9aff83ff50ffc4ff59ffb067ff6dff4dff97ffffff6a9affa1ffb5ff97ff93ff48ff8cffaf99ff20ffff9a7bff71ff8f56bfffffffffa6bcffb097ffccff45ff8dff7bff69ffff699dff8cc6ffffffff93ffb26a67ff71ffafffbcff5fff62ff8cff74ffcdffb5ff65ffacffffffa7c0ffb0ff527bffffffb9ffa9ac8fffffffff65ff6a67ff83bcff88ffff5dadffceff74ff7dff8cffffc1ff83ffb2ffad8bff5fffffa98fffb39fffffffffc8b2ff5fff67acffffffffa7ff355cffad6788ff59ff8fffffffffbfff9367ff7bb2ff8fb5ff29ff65ff58ff9affbcffffffff4f5c7bff8fff67ff6aff88ff5fafff8dffffff9367ffaf6da1ffc6ffffffff48be9fffa6ffa7ffccffa1ff56ff5cffc6ffc4ff68ff88ffb097b1ffffffff52af7bff8fffffffffa99aff71ff9dff9948ff7bc8ff24ffabffd4ff62ffffff8fff7bff63ff719ac0ffffff99ff7bff9fff979aff4db0ff5eff8bffffff4d8bff5f88aa8992ffffffff5d63ff53ff73ff62ff713fff7bffaaffcdffffff4858ff7bff89ff6d67ffc7ffffff8b7b41ff5eff8fffff7bff67ff89ff73ff97ff61ffffffffab506d48ffff61ff48b8ffa5ff9bff7dff4dffff7bff8f41a6ffffffff7bff7197ff67ff89ff36ffadff3fff92ff24ff535dff4dffff7b41ff55ff39ff61b0ff80ffffffff7376ff854dff67ffffff874d61ffcdff50ffff9353ffb5ff49ff45ffff4dffa752ff5eff8cffffffff4e63a7a9ff9dffabff68ffffffff67ff8563ffb3ff91ffa7ff5cff9dffb5ff5eff3fffad87ffabff76ffc3ff45ff8dffffff59ff4d3c73ffa9ff55ff69a5ffffffffffffb0b16793ff7da1ff87ff99ffffffffff73a75d3153ffaaff85ffffffffffb17693ff8563ff73ffa1ffcdff49ffa0ffb2ffaaff69ffb04dffa9ff616dffffff6741ff4dffff6753ffffff4d934fff2aff68ffff61ff4d8758ffffffffff3b8bffb14b67ff69ff1bff6dffffffa0ff508bb0ffc3ffc7ff45ff5eff58ff3cffff4b8dffa5ff9dffaaffff4fabff13ffff6773ff68ffa989ffff93ff4dffd2ffaaff8bffb0ffa1ff9dff32ffa7ffdaffffffffff87ff48b34d63ff5dffa7ff67ff6985ff5e9788ffffff3c4fffffff3c4f70ff19ff1eff2cff58ff67ffff8b48ffc3ffabffa5ff7dffa0ff73ff5eff68ffccffb8ff8fff39ffff7bff67ff61ff48ff89ff97ffbcff62ffb9ff8cffb5ffffffff9762ff497bff48ff61ff8bcdff69ffa1ffffff3cff4d7bff8bff61ffc1ff97b8ff63ffa5ff39ff738dff99ff87ffffffffad5f8bff73ffff5831ff9dffff63ff5f52ff53ff68ffff5fff87ff5d5cff36ffff5d89ffffff735fff5eff89ff9fff68ffcfffa5ffb34dffffff635d97ffff61ff63ff99ffffff5f48ff3fff61ff4dff91ffa9ff59ffffff5f4fff6163ff535dffb3ffffff5f67ff4dff4fff5eff55ff4eff61ff5980ffffff80c38793ffaaffffffff938d67ffb8ffaaff4fff87ffffff4f4dff5eff67ffd0ff68ff39ff61ff5263ff27ff41ff55ffffff93ff58bea7ffa9ff5385ffffffa7ff8bffd8ffc1ff89ff85ff5fff11ffa0ff97ffffff5f8babffff6193ffffff5fff9331c34ebdffffffffff67a45fffa0ffa6ffacffa1ffa9ffb3ff2b93ffaaffffffffb38563ff5c87ffff5fff63ff85ffb3ffaa97ff5369ffffffffff933a5cff48ff3cffb867ff85ff53ff52ff58ffffffffff5d675c89ff58ffa9ff3cffffff89ff3c4e6399ffff5cff40ff3c368c88ffff85ff63ff5fffffff93ff62acff88ff99ffa7ff97ff8f5cffffff62acff5fffccffb5ffa6ff6361ffff7bff58ff624dffff5fff3c69ffff69ff41ff9952ffffff58ff5f48ff4dff85ffc5ffff8561ffa6ff4bff9fffffff3c4f69ff53ffabff68ffffa7ff61ff58ff7bffabff9f99ff8fffffff3aff69ff61ff5f3c36ffff5fff52ff69ff7b41ffffff3aff615062b8ffffffff329367ff68ff8fffffffa75885ff5fff91ffffffff4e93ff62ac5cffff85ffb961ffffffff58ff6191ff883affa6ff7dff71ffbe4dff9dff695dffffffff4dff52ff61853affff40ff3c62ff9fff5cff68ff69ff30aaff5e92ffffffffffff497b8dff915dff4fff93ffa6ff8c70ff5fff5eff92ff88ff39ff89ff61ffffffa561ffff9170ff71ff93ffb5ff89ffff8941ff22ff53ff9bff9dff39adff87ffffffffbf8b89ff87ff93ffb3ff9299b047ff20ffffffa6ff855dff55ffffff3c4f4dffff59ff915cffccff8fff39ffffffff3c4d4fff55ff49ff28ff39ff36ff8fb8ffffffffff5d628b70ff49ff89ff69aaff73ffff6948ff22ffff6987ffff8752ff5effffffff5e3fff8f63ffffff59ff4749ff3cff91ff4dff73ff76ff52ff8fffffff734dff5cff7dff71ff52ff63ff8fffa0ffb997ff5eff61ffffffff497bff8fa9ff9dff97ff67895dffffffff3a63ff69ff6185ff62ff73ff5eaaffffffffff917b494dff4bff53ff55ff5080ffff40ff41ff8cff89ffceffa6488dffff7bffb2ff3aff3cff4fff50ff48ff9fff68ff8dffffffff89ff3c62ff31ffbdff85ff3261ff71ff68ff53ff7bffa1ff5cff48ff3040ffffffff3cff614d3aff34ff53ff68ff73ff40ff55ff5cff4891ffffffff9fff8bff3189ff97ff85ff6948ff24ff40ff3cff4dff5c52ff5e92ffffffffff9952ff93634dff61ffffffff3c4167ffa1ff68ff61ffffffff8b8063ff734dff9dff59ffab89ffffffff4d3cff8d73a5ffffffff80ff67b163ffa9ff47bdffffffa14d97ffaaffffffffffaaffa197ff87634dffa785ffffffff73ff89a167ff63ff61ff97ffffffff80ff614d3585ff2bff99ffa7ffbd3fffffffff872267ff85ff8069ffffff9f99ff36ff41ff69ffadff4fff53ff3a8cff5e8842ffffff9767ff5cff5fff52ff5effffffb98fff9361ff7dff73ffffff8cff61ff85ffff6770ff6d3cff62ff28b8ffffffa185ff91ff5cff6dff41ff55ff49ffff9d89ffffff41a152ffffff97a14dff31ffffffff706d9753ff27ff8cff3fffffffffff529192ff497bff975fff5eff88ff7dffff52ff59ff4dff5effa6ffff4dff9170ff27ffb6ff55ff9973ffff4d61ffffffffffffaba6a447ff978dff89ff8cff6dff99ff73ff6167ffffff42ff5255ffb8ff5eff61ffa6ff678f5dffffffffffff853c52ff5cff4d5f3aff30ff61ffffff4d7bb0ff42ffffffffffff8552ff61ff623cff5c3a5f8fff99ffff5f73ff68ff5effb6ffffffffc6b07b70ffc8ffffff7b9776ffff7388aaffffffffff53b07067ff61ffabff5cff9dff91ff3bff6dff9bffff4dff9b97ff4bff8fff7387ffffffff717067ff5eff4dffffffff50ff5f9361ff4dff4eff8788ff8f8051ffffffff874b6dff8bff67ff68ff42ff58ff51ff55ffffffffff8597ff87b1ff456dff3cff34ff28ff40ffffff8c58ff63ff28ffa1ff69ff87ff501aff20ff99ffff9bff53ffffb1ff85ff41ff99ff9a67ff34ff50ff7dff63ffffffff91b185ff9a55ffbdff5e92ffaaff80ffffff9753ffbbffb3ff5effffa18bff59ffff85ff6dff97ff76ff53ff8b63ffffff8c8bff4bff20ff63ff975588ffffff85ff8d67ff8cff63ff69ffa7ff28ff3bff41ff87ff53ff3dff5eff9142ffb648ff7bffffffff48ff9285ff8b5fff89ff97ffffff5fff7685ff8bff91ffff8b88ff51ff8758ffb6ffffffff97ff873c63ff7bff58ff53ff5fffc1ffaa6dffffffff976348ff80ff42ff89ff36ff3bffff8568ffb6ff2bffb0554dffffff719fffa7ff99ffffff47ff3c5f5eff8fff41ffff5dffaaff41ff7dff9fffffffffff85aaa7ff9f7b42ffa0ff89ff99ffffff856387ffffffa1ff8d76ff9988ff8fffb68bffffff588bff5fff87ffa5ff8fff9aff5dff4191ffabffffff69ff855dff3aff87ffa1ffbcff8fffb1ffb6ff9a97ffffffffff42ff6963acff8b4855ffffffaa9affa1ff856d52ffff67ff5fffa4ffb5ff91ff8fff52ff76ff40ff31ff9aff6dffffffffff9b3a85ff765faaff62ffb0ffffffff8c47a6ffb087ffff8b80ffb66165ffffff4dff5e49ffffffffff734d4fffb5ff41ff70ffffffff4f8bff8fcc49ff99ff9fff9dff93ff87ff9b62ffffffff4d615dff4fff20ff5e76ffffffff854970ff61ff5eff14ff623034ff0effffff694fff51ffff53ffffffff8b59beff9aff10ff36ff2affa6ff51ff6d49ffb9ff9fff97ff16ff9bffffffff49ff47a763ff9bff8cff85ff6d4fffffff49ff9963ff735e70ff65ff5fffffffffffa1ff42ff8dad8b63ff7bffc7ffb0ff69ff5dffa6ffffff418ba9ffffff73ff7b5d97ff7dff3bff85ffffff99876dffffff8bff76ff88ff97ff80634fff9f4dffffffffffa94d8bff9347ffffff498bff935fff6dffa5ff9aff92ffabff5eff34ff42ff8cffb0ff85ff9bff9fff8fffffff3bff5f47ff4dff8bff49ff8cff59ffb04fff65613cffffffff5d4d3fffa7ff22ffff3087ffa0ff47ff0eff3bff9bff97ff93ff88ff26ff8f5cffffff6387ff41ff8fffffff8bff87ff5c41ff80ff39ff2cff47ffffffff69304770ff2fff7dff8cff4bff97ffffff4d87ff3dff70ff8cff85ff7bff2fff69ff8bff7dff39ff3fff8fff2c3449ff92ffffffff49ff3c59ff89ffa7ff7dff24ffff856dff51ff13ff53ff9bffac70ff76ffffffffff498970ff8bff31ff3f34ff36ff5fff935cff2c4fffffffffff80302470ff4dff41ff51ff2c554effffffff536dff5eff55ff1dff3b18ff61ffff87ff4165ff5fffffff658cff4dff5fffffff59ff415dff5f32ff1eff9a24ffffffff99ff41b25c42ffffffffff315fff693241ff42ffa7ffff6199ff73ff652cffffff9bff24ff76c0ff42ffcc20ff70ffffffff9d7b5fffa7ff93ff9fff42ff8fff2aff32ff73ff24ff2fffff5f39ff97ff99ff70ff87ff4fffffff69ff6553ff76ff5f9bff59ffffffff8d41ff6d5fff70ffffff414f69ff8fff994e3cff4752ffffffff415fff974dff39ff87ff9bff7dff8fff47ff4fffffff415f52ff99ff3fff73ff20ff51ff53ffb8ff62ff5eff65ff28ff80ff6158ffff4dff8fff5fffffffff93ff769b69ffff7663ff89ff61ff8fff80ff5fff5cffff87ff809d4fff2aff8cff99ff41ffffffffffa187ff976331ffffffff8d76ff99ff80ff3b63ff61ff8fff5f28ff8c49ffffffff97b18dff85ff93ff2bff8fffa6ffffff9dff6dff9fff73ff9a5f9bffffff9b5f4eff9958ffffffffff9aa749ff55ff8c63ff4fffffff97ff1a63ff614dff58ff8fff4bffffff8fa4ff6dff995cffffffff93ff8c8f63413dffffffff80ff99ff85ff8fffbd2861ff69ffb6ff2aff4eff41ff5fffffffff855fff73ff456158ffabff8cffffffff9d5f85ff8fff55ffa7ff73ff8cff995247ffffffffff99584785ff8fff53ffa6ff76ff30ff7dff9aff6dffffffff4d618bff6dff318dffffff8c8bffb1ff80ff4d55ff5dffffffa7ff8055ff8fff8cff5dffadff996365ffffffff69ff8785ff73b2ff8fff9fffa4ff99ff30ff28ffff6576ff5cff80424874ffffff97ff9b4fff4eff51ff3dffff804bffa0ff55ff49ffff8074ffadffffff3fff9967ff5fff45ff3dff97ff65a1ffc6ffabffffff9fff8b67ff65ff638cffffff3c4eff39ff63ffabffa4ffd3ff71ff8dffff4e97ffbcffff899aff42ff04ffb2ffffffff41a163ff4bff85ff3bff1dff39ff4e6dff91ff45ffffffff9f88ff8d80ffffff6531ff28ff34ff99ff8c89ff53ffa4ffffff93ff4ea497ffffff8f80ff8c74ff91ffff396dff4555ffaaff5fffffffffff8d31ff8c6dffa4ff99ff1267ff87ffff6d4effaaff71ff80ff20ff45ff85ffff85ff345f49ffffffff3f99ff53ff5dff5f67ffffffff859753ff676dff41ff9affffffff3f6789ff3cff47ff53ff85ff97ffffffa093ff97ff9dffa6ffa7ff9bff7dff89ff91ff49ff0eff856d76ff4240ffffa16848ff7bffffffffff4163ff45ff5d8bff394eff42ffbcff73ff3aff68ff51ffa7ff40ff9bffffffff9f67b26dff36ffffff678bff6dff73ffa099ff71ff97ffffffff34b1ff7b67ff3affa5ff5fff97ffa0ff5dff36ff9b3fffffb587ffffff6742ff4effffff6d8dff9fff45ffa0ff4eff63ff91ff97ff74ff5f48ff68ffffff4fff48ff45b240ff87ffff913aff9bffb693ffaaffffff45ff48ff49b1ffffffff733a49aaff93ffffffff93ffcd488dff97ff88ff34ffff9340ff2cff4bff24ff73ff36ffe4ff9dffff8daac8ffffffff536d7674ff879affffffffb234ff40ffcac8ff3aff128c5cffffffff8d5f8fff9fff31ffb5ffff8d67ff88ff65ff42ffa6ff50ffccffbeff99ff6dff4eff49ff87ffffffa025ff45ff49ff92ff748bffffffff3a478dffa6ff92ff6d63ffffffffff8d915f3fff31ff76ffa6ffbeffff3fff85ff7674ff5dffb5ff7dff89ffffffff454e4fff73ff63ff48ff9f6dffb0ffffff3fff233c9993ffffffffff9d9bff4e3cff5cff49ffff8540ff2cffb0ff48ff8d5fff55ff87ffa6ffffff9d5fff49ff9fff87ff6d73ff5dffffff487463ff65ff679affffffff3a5fff9f6dff3cffc3ffb1ff8dff63ff4e8c61ffffff53ffb6ff85ff9328ffffb1a1ff11ffa0ff5cffc1ffffffffff993dff65ff8dff91ff976348ff68ff3aff7bff5c55ffaaff51ff47ff5dffffff8bff91ff7647ffffffffff767493bf73ff85ff6dff9fffffff99ff6da687ff6561ffffffff76ff97ffa120ff41ff31ffd8ff10ff36ff6dff913cff5cffff89ff7b28ff8cffbcffff88ff8b50ffffa1ff88ff5080ff55ffffff87ff8b88ff91ff6d614fffffffffff768d73ff87ff4e61ffffffffa17b7368ff2aff39ff55494dffffffffff493b4e34ff61ffadff73ff71ff67ffff4942ffffff3bff536dff6140ff91ff99ff68ff20ffffa13affd4ffb8ffbcff12ff50ffaaffffff7b9affaaff20ffffff9750ff34ff5cff24ffa1ff9a3aff47ff04ff74ffffff8dff50c6ff5cff34ffbc42ffff9a40ccffffff426780705698

private lemma ok0 : checkCert 0x200000000000000000000000000210004000040000000000000000000001 0x400000410410010c5049040000000000000000000000000 12931 11 code0 = true := by
  decide +kernel

private def code1 : ℕ := 0xffffffff8d5f8bff73ff71ffbfff99ff9bffa3ff8cff87ffa1ffffff87796dff91ffcaff7dff3dff4eff63ffb3ffa5ff9effffffff535e87ff6dff55ff9fff73ff5fff58ff80ff8d74ffffffff6dff58ff5e4787ff73ffa0ffff478bff95a6ffffff74ff6da7ff95ff5fff85ffffff2e4750ffb2ffadff64ff9bffa1ff34ff3cff4cffffffbcff47c458ff53ff8cffffff53ff6d79ff5fff7498ffff55ff74ff4c80ffffffc683ff95ffb2ff4cff67ff47ff85ffa3ff63ff79ff59ffffffac83ff8d50ff53ffffffff4738ff4cff20ff59ff67c458ff8cffffff9763ff76804393ffffffffff4c634dff59ff5fff64ffb5ff41ff65ff9980ff76ffacffc4ffffffffff99792e26ff7640ffffffff63432e50ffff505e8effffff8dff97ff8e67ff74ffacff91ff8bff79ff73ffffffff7dff8bff65409eff74ff80ff71ff8d5dffa0ffffffffffa79e53ff8bff6533ff10ffa1ff8eff67ff1eff71ff93ffa0ff8d63ffffff6747ff53ff20ffa7ff4dff5dff8bff9958ffffffff99ff404d63ff2fff47ff43ff7dff59ff8dffa6ffffffff6d80ff40634cff45ffff6334ff39ff95ff71ff28ff30ffa0ff55ff58ff73ff8bff24ffff98674effffffff3d74ff4cffa063ff73ff28ffb2ff95ffb8ff71ffc4ff8bff98ff55ff24ff58ffff506736ffffffff9e47ff5374ff36ff4dff41ffa6ff8eff08ffb8ff99ff91ffacffffff978bff7450ffa0ff34ff245e70ffff45ff43ffffffff8c65ff5dff74ff5f3cffff5838ff7dff2fff4547ff50ff59ffffffff79ff6547ff59ff4dff43ff5f3cff38ff7dffa9ff45ff4939ffffffffffff39533cff33804cff4363ffffffffff795f80ff581424ff64ffff85ff65ff53ff67ff47ffff6d63ff7dff49ff64ff50ff5dffffff80ff58ff95c083ffffffff3958c0ff70ff807436ffffffff9e8cffb3ff2bff8eff87ff95b5ff64ff91ffffffffa7a598ff9bff8c79ffa9ffffffff49ff4753ffa6ff58ff38ff459874ff7dff43ff24ff83ffa05effffffff43a091ff98ff93ff8cff58ffffff5fff3cff74ff3080ffa0ff584cffffffff74a0ff9830ff59ff5824ffff87ff4cff83ff8cff8ba6ff644e6bffffffff5f4dff53ff6d47ff39ff74ff65ff55ff67ff43ffffffff6d5dff67ffa0ff5fffbfb2ff95ff79ffff67a2ffa9ffb4ff83ff9bffaaff7430ff3cff33ff0cffffffff5d4740ff4dff79ffffffff7b8bff5fff63ff51ff20ff31ff79b24fff6bffceff8dffffffff7ba7b255ffffffff657bff7130a0ffff4867ffffffff8b40ff48b2c81cff25ffffff67489effff30b8ff38ff50ffffffffff55ff9f404fff95ff675cff9dff51ff47ffffffffff63475fafffa1ff19ff35ffa5ff3dff74ff8fffb4ff85ff51ff4dc0ff8bff7bff9eff3cff69ffc4ff9cff04ff0aff10ff50ffc8ffacffb876ffffffffff634093ff6b48ff764cff57ffffffff4348ff63ff76ff50ffc6ff99ff47ff71ff8c57ffff356bff7dff14ff59ffa6ffbcff9bff40ffffffbda0ff40ffa9ffc8ff50ff9bff65acff3cff6dff9effb8ffffffffff475fff5d38ff506bffffffff76ff715fff83ff6393ffff476bff65a0ffff85ff76c0ff8ca2ffffff48ffa24fff67ff57ff9bff39ff2dff6bffffff484064ff8dffffffffff5f39ff534f48ff3cff671cffffffffa5ff404867ffff5f4dff2dff3bff38ff3cff6b30982effffffffffff5f95ff64a2a093ffff4c6bff18ff4fff28ff57ffff64ff5fff55ffffff996457ff9fff2dff67ff4fffffff3c286bff4598ffffffffff8dff6ba06d30ff385c4effffff51ff4898ffffffffffff8f48a0ff985fffb18dff41ff85ff24ff5cff53ff65ff6bffa9ff7dff99ff9b30ff25ff8cffb8ffffffff41ff30ff3d5cff74ff5fff24ff14ff9fff50ff1036ffffffff8363b1ffac38ff97ff08ff53ffe2ffc4ffccffbfffcaffa6ff2effc8ff0cff99ff28ff47ffaaff64ff5dff9cff4cffb876ffffffffffff8bc82eacff9148ff50ffb89e5effffff5563ff59ff58ff5eff53ff64ffffffffff409b3679ff41ffff557bff74ff69ffa1ffb1ff6d5fff9fffffffffff5d63364dff45ff4eff40ff47ff79ff7bffffffff6d5671ff8dffacffffffffff855fff5d434d20ffe1ff8bff9cff45ff2eff64ff3834ffffa7ff47ff8dff4dff95ff4cff74ff63ff64ff79a2ffffff55ff4363ff59ff6750ff8cff53ffffffff5d43a9ff2058ffffff8563ff5fff7bff69ff79ff9fff6d98ffb593ffffffff8bff91ff5041ff4336ff99ffb8ffa6ff6dffccff9bff3cffff43ff4eff3cffffffff3d5536ff2e50ff71ff24ff64ffff20ff4ea0ffffff5dff584138acff45ff56ffffff56ff20ff50ff67ff4cff41ff5e36ff38ffffff41ff475099ff3cff4534ffffffffff41ff7b79ff71ff565fff6336ff26ff1bff50ff65ff64ffffff79ff55ff5e8f99ff59ff69ff67ff459857ffffa6ff5fff63ffffff50ff38ffbcff99b8ff9bff6dff74ff93ff83ffff38ff5dff67ff4ea0ffa7ff8ca2ffc8ff56ffffffffff5f584785ff8fff51ff7bff56ff67ff4598ffffff45ff4eff4798ff38ffa0346b2292ffffffff3d488fffa1ff70ff69ffa2ff74ff49ffff30ff49ff40ffff515cff73ff6dffa3ff85ff6bffff40ff30ff5c74ff87ff3899ffffffff49ff55415dffffff67a0ff485cffa1ffff8dff5565ff87ff63ff50ffffff43ff705d40ff9bff387dffc4ffffffffa943ff20ffa280ff48ffff71ff63ff20ffa2ff481cffacff9bff65ff5cffffffff43ff51c05cff504053ffffff5f55ff9bff63ffff6bff48ff65a2ff51ffaaffffffffffc08dff55485f30ff3cff24ffffff63ffa0ffc0ff49ff303b70ff404cffffffffffff835f43ff55ff67a04fff41ff30ff53ff9dff5dffaaffff6750ffffff955f1cff9bff69ffff7480ff1eff0aff3cff9cff64ffffff6450ff43ff80ff5f57ff10ff49ffff5f4c76ffffffffa263ff53ff2b80ffffffff43535dff5fff4048ffff634cffff95ff48a0ff59ffa6ffffffff9b8dff6348ffa0ff7dff3bff8cffb4ff87ff5dff71ff65ffff48ffa0ffffffff49b48dff9b30ff1bff8cff71ff65ff4fb6ff3cffffffc09bffa0ff71ac57ffffffffff8743ff67a25fff59ff65ffffffffff3948ffa24cffa0ffb680ff26ff7dff5363ffffffffa6a7c0ffb4ff7d9bff5d6bffffffffff53ff4cc0ffffff494ca0ffa5ff74ffb663ffff639bff7dff95ffa280ffb4ff57ff40ff71ff8d702effffffff4f53ffa0ff99ff45ff51ff7440ffffffffffff6743ff45bc5cffffffff53675c40ffd4ffd0c8ffff8d2effffffffffff8d6d4353ff49ff67ffb2c81cffa948ffe4ff9cff9bff24ffffffffc87d36ff4070ffff1c50ff64ff20ff3cff4cffffffffff43ff4c9348ffc063ff70ff65ff64ff5dffcaff49ff45ff71ff85ff8c8056ffffffffffa25fff508333ff4cff63ff3dff5dffa6ffffffff50ff63ff99ff80baffa6ff8dff38ff4c1657ffa1ff8cffffffffff5f4c38a0ffc8ff36ffc0ff506bff56ffffffa056ff4cff91ff69ffa2ff63ff87ff8d70ffffff4383ffa0ffffffafff5fa038ff5dff87ff99ff8cff24ff35ff70ff565c4effffffff638049ff74ff8dff79ff38ffa0ff5fff4cffffffff5853ff63ff5fffffff95ff805f4cff34ff26ff73ff554393ff8cffffff80ff4cff38438eff65ffffff7b55ffacff76ff7450ffffff41ff43ff5853ff5fffff5f9bff51ffff5150ff656bffff55ff58ff4cff6bff67ff71ff40ff30ff4370ffffff97ff835fff50ff59ffacffffff8d50ff63ff5fff8cff4cff38ffff59ff6380ff24ff9c8effa6ffff63ff49ffa0ff45ff79ffbcff65ffff584cffaaff10ffff838eff2457ffffffffffff534c639cff5dff65ffa0ff45ff7180ffb4ffffffffff8d6759ff534558ffacff4070ffffff5f43ff34ffa9ff51ff67ff36ff24ff50ff57ff49ffffffff494cff514363ff99ff5dff65ff586b2effffffffff50ff40431c7dff95ff7bff59ff65ff64ff5fff39ff6bff9bffff8745ff24ffa9ff74ff53ffffff7143ff40ff6770ff8cff4cffffffff5363ff9bff5f4cffffa150ff73ff26ff5dff64ff49ff71ff85ff458056ffffff5dff6343ffffffff595d7970ff73ffa1ff49ff6bff36ff53ff64ff58ffa0ff8cff5fff34ffffffff63ff5fc080ffbcff14ff58ff8cff344cffffffffffff97934363ff6ba0ff50ffb6ff73ff53ff59ff5fff40ffffff874370ff39ff67ff64ff41ff45ffc4ff8c564e229aff44ffffffa7ff537bff73ff4fff9fff69ff8bff87ffffffff5d4540ff79ff53ff8dff51ffff582eff91ff85ffbcff38ff34ffa0ff565fffffffff6da956ff8dff58ffb1ff79ff4fff49ff55ff3067ffffffffff8d536d56ff74ff49ff51ffa0ff4fff80ff9cff5563ffffffffff5f536d56ffffffff63566d9eff28ffbfff95ff91ffafff9bffd6ff33ff30ffffff47ff9c8d55ff20ff3bff69ff38ff80ff4fffffffff5f808dff9cff8bff73ff2eff9fff95ff8cff9bffa64cffacffffff475579ffffffff478b9cff51ffa6ffff5fff6d4c5893ff65ffffa5ffa7ffa6ff51ffffff5379ff56ff40a9ffc4ffa1ffa3ff93ff33ff73ffffffffff8b4f65a6ff9cff56ffffa6ffa14cffca63ff95ffff56ff4cffffff5653ff4c67ff9cff8b8d8effffff4f9cffa6ff8bffffffff874e6dff55ff4fff8074ff71ffff478dffff8751ffffff4f63ff875dff30ffff4f58ff95ff45ff9fffffff9cff9bff4751ff58ff4fffffff8747ffff5163ff45ff0dff56ffffff63744fffff873038ffffff7153ff63345effffff47ff79ff5d8bff53ff9fff85ff87ff9bffffff63ff9bffa98b9cff95ff45ffffff5eff40638dffffa051ffa15fffffffff7bff9147ff875eff4fff40ffffffa0ff4c51ff48ff85ff35ff8bffa6ff3cff40ff55ff4f63ffffff9c98ffa7ff9e5fff9bffff51ff53ff4cff5f6dffffff5d79ffa0ff8bff7dac93ff65ffff5fff5dff3bffffff7d9cff4fffa6ff8bff7bff5fffffa165ffffa14cff3bff93ff4963ff95ff38ffffff4fff5f79ff6555ffffffffa798918d8e4dffffffffffff8f536dff74ff99ff7dff7bff8bffffa167ff20ff4dff73a9ff4fff33ff71ff8d5dff24ff9bff4cffffff48ff2d67ff4fffa5ff99ffb9ff69ff41ffffffff4f6d569bff30ff4cff80ff74ffffff9b8f55ff8effffff47a38d65ffffffff8fff8b714fff47ff87ffa9ffffffffff988b3cff5847ff45ff87ff74ff9bff44ff30ffa0ff7bff99a3ffffffffff5d8bff5398ff659cffbaffff8fff8774ffe2acffffffff7dff6947a9ff7149ff8d5effff9cff4fffcaffa0ff85ff1effb8ffb1ff8eff87ff5dffffff40478dff34ff48ff4eff49ffffffffa7ff65ffb5ffa18774ffbaff85ff8e29ff93ff67ff55ff3bff80ffffffffa787ff47ff85ffa0ff99ff8bff9dff1e49ff4fffb9ffffffc8744eff93ffff8067ff8eff40ff9bff654cffffff6dff9e65ff80ffa7ff0aff9dff8eff7bffa9ff3bffcaff67ff93ff87ff40ff44ff98536370ffffffff35ff396dff8b47ffffffff9899ff49ff9cffb447ff8fff23ff25ff91ff69ffffff589c87ffff9974ff9dff7dff45ff305eff3bffffff47b5ff45ffff484cffb8ff515fff2fffffffff6d87ff9949ff58ff51ff53ff45ffb6ff34ff485dffffffff4c7936ffff7087ff44ffb6ff7dff53ff454effff35ff51ff8bff7dff53ff7bffffff6d9856ff5fff4eff74ffffffa047ff44ff91ff98ff53ff56ff4dff5fff2eff20ff33ff38ff80ff7d5eff3bffffffffff8f809c53ff2eff36ff8eff0aff5fff51ffa6ffa0ff39ff3bff38ff25ff56ffff704eff284cffffffffffffa787ff8f297499ff53ffffffffa36d8fff87ffbcff8cff9dff51ffbbff28ff99ff8bff8eff4e4cff854963ffffffff354f4cffff65ff478bff9eff7dff45ff56ff53ffb3ff4eff95ffffff7bff4fa6ffa185ffffff6545ff51ff538fffff7d2fff73ffffff654cffa1ff8fff51ff9dff53ff45ff9eff30ffb1ffb6ff93ff98ffff8f5fff73ff9cff7d6d9b6bffffffffff70538e6dff7bff85ff8fffffffffc0994014ffa5ff95ff6bffffffff9d85405fffd9ff9bff20ff38ffa0ffffff6dff5fb445ffffff99ff676d7dffffff6bff454fff63ff53ff5fffa5ff1bff73ffff5f8effa9ff7dff9b51ffffffffffff403d6d5363ffb4ffff455fff69ff5effff5330ff95ff44ff55ff7dffff8fffa0ff45ff44ff49ff7d518dffacffffff8fff9dff4d40ff48ff3dff4fff45ffffff8b4fff69ff63ff70ff997bff6bff5effffff6b8fff8dff8bff69ff5eff6349ffffff63ff3dff4f6dff5f4e745cffffff95ff85ff71ff80a0ffffff915fff5effa7ffa0ff99ff80ff6dffffffffff877d63ff93ff45ffff7d73ff95ffff5d5fffb3ff4fffa0ff80d474ffffff795fff5dff49ff73ff53ff58ff71ff808dff2498ff65ffffffff5da383ff95ff7dff8dff5fffffffff4c4f63ff5dff5f80ff5eff59ffffffff6da180b8ffc48effffffffff588dff83c4ff8eff79ffffff5945ff63a6ffffff7d63ff5fa0ff8b2eff30ffffffff6d8dff83ff2eff9eff97ffff9e40ff915fff8cffffff8c58ff9e59ff99ffa3ff7dffffffff6d53ff4980634cffffffffff455fff634f2eff4cff3038ffffffffffffff63498799ff4f29ff30ff5fff7d98ff4cff9d74ffffffff5f58ff53ff674cff2e6548ffffffffa763b3ff87ff6dffc5ff7dffa1ff9bff53ff73ff79ff93ff1aff9eff97ffb6ffffffff9eac58ffff67ff8bff53ff7dff99ff65ffa02eff30ff55ff9bff4eff4144ff59ffffffff536d5dff67ff45ffa0ffa5ff73ff4fffff475eff7dff40ffb3ff9eff6398ffff99ffceffc2ff45ff5dff7dff5eff98ffffff7da7c4ffffff994eacff97ff40ff44ffffffff99a3ff5d63ff87ffc2ff4891ff55ffffffa7ffa063ff978d7470ffffa7ffffff98baff45ffa7ff8bffb4ffa0ff4cff8c5eff48ff4effbcffffffa7a559ffceff1affff8eff8bff915fff9bffffffffa747ff5f676dffffffffffffffffa34fff47ff874c25415880ff95ffb6ff8bff9bff1aff63ffebffffffffff44ff4cb88bff8cb59effa0ffffffffff85ff4f414c58ff53ffa0ff45ff8e6dffffff9fffbc9eff799165ff7dffffffffffff8ebca641ff4458ff1aff67ff4effffff6dff494cffbaffff9d99ff73ffa3ff67ff1c80ff93ff7dffb6ff5effff5fff91ff93a0ffc4ff9e83ffffff6d5dff91ff49ff98ff63ffa6ffffff5847ff44ff495effa1ff59ff2fffffffffff6d80a6ffb1ffa7ffadff9effafff4effa9ff7387ff8cff914cffffff49ff5e87ff8c45ffffff5d91a0746bffff41ff5dffffffff709987ffa3ffafff9bff9fff97ff4fff45ff93ff5fff55ff9eff5e74ff34ff8bff44ffff74ffa0ff5e83ff8e5ca2ffffffad8dffa9ff63ff4cff97ff56ffffff555fff7bff58ff7dff97ff74ffa9ff9bffa2ff79ff6780ff30ffffffffff6dff675f8dff55ff638fffffff44637dffff5559ff73ff97ff91a0ffffff8fffa1ffa2c0ffffff805fff63bcffff5f8dff17ff40ffcaff97ff59ffb4ff30ffffff804c58ffd6ffacff9c8effffffffff8f53a9ffa2ff87ff56ff715dff4cffffff6dffac87ff9bffb4ff74ffc8ff9cffa0ff59ff8eff91ff5565ff8dffffffb4ff7165ff8dffa0ff55ff93ffff4856ff49ff7bffff4859ff40ff4effff87ac67ffffffa05673ffffffff4f5380ffb2ff22ff9bffa0ffffffffa3ffa19c53ff494cff67ff71ff59ff4eff8d6370ffffffffff4c4fff5365ff6758ff4eff38ff79ffa0ffffffff8eff874cffa080ffc0ff855fffff44ff495dff7dffc4ffffffff585f74ff56ff4effff5179ffa5ff24ff7da9ff9cffffffff44ff41ff53654fff83ff74ff7dffff4fff53ff49ff87ff5fff7dff85ff4e4cff56ff5d63ffffff5139ff53ff44ffffffa15f45ff59ff73ff7d9b6bffffffff354056ffffff8d55ffbaffffffffff8d4967ff5dff517dffff6b45ff3bff5f56a0ff9bff8cffffffffffff7d4eff456d2856ffffffff455f5640ffff4051ffacffc4ffffff6d4948ff87ff16ff44c0ffffffffffffce8fa16dff975670ffffffff4963ff5fff4fff455dff6bffffff8f4548ffa9ff69ffff6370ff9b74ff8e5c9affffffffff4755b2ffa0acff30ffffff4755a6ffadffa7ffffffb1ff639e2eff9fffa1ffa9ff9bffa2ffc5ff29ff7dff9cff3bff20ff38ff79ff69ff44ffffffffffff5fff445d382eff4063ffa2ff9b4fff74ffffffff6340b2ffa6ff2e4cffffffffff8fb1a9ff5db4ffbdff7bff74ffcfff59ff95ffffa68dffa1ff4fff9cffc558ffffff584fff7bffacffffff41ff5855ff4fff2e5fff7dff99ff51ffff5fff58ff79ff99ff7bff5167ffffffff4f47b263ff5698ffffff85ff7bacff71ff79ffff9e5effa1ff3cff8dff51ff56ff30ff4eff53ff4cffff5fff85ff566dffffff4fff5f4858ffadffffff4f63ff79ffffffff475dbdffffff9bff854f63ff26ff45ff29ff7dffa5acffa1ff99ff51ffff585eff56ffffffa0ffa57b91ffffff4f85ff4effa7ff5f6dff9f984dff65ffffffffff5847ff4ebd98ffb4ff51ffffffff47915848ffffffa04effffff48ff47ff6d85ffadff25ffffffffa7479891ff7458ffffff6dffa658ff4e4fffff47ffb8ff915effffff41ffbc589eff8ca2ff7bffffffff4effb24798ff20ff51ff2eff48ff7dffffffffff56915348ff4e4cff5dffffff9147ff9e5e63ffff58ff47ff98ff45ff5fffa9ff34ffa7ff9dff9e9b6bffffffff9b51ff74ff7bff95ffb4ff67b2ff56ffffff8fff514fff55ff67ff56ffa1ffa9ffffffffff8b4f35ff5fffa1ffa7ff74ff9fb2ffa2ff44b1ffff51ff56ff6795ffff7bff51ff456bff83a0ffffffffff5155b240ff4f48ffffffffffdaff994fffcdff9f40ff34ff6bff4db2ffffffffff515f55ff67b230ff38ffffffff45564f4effa298ffffff4fff45ffac25ff91ff7bff6bff44ff83ff745e5c9232ffffffff9dff97ffa343ff4fff4cff74ffafffa9ff41ff20ff8cffff4364ff44ff59ffb5ffffffffffff4f5d4d6376ffa3ff73ff8bff64ff59ffff9585ff91ffb2ff67ffffff644d6dffb5a0ffc4ffffffffff43bc2ed0ff9eff74ffb3ff59ff22ff20ffa650ffffffff59ff4dff4e5dff41ff6492ffbaffff7dff95ff83a2ffc6ffff8fa9ff7bffffff43ff4fff44ff8bff67ff5563ff59ff17ff79ff4eff76ff6450ffa6ff8cff53ff9bacff56ffffffffff97634dff555dff8fff73ffff5dff635effa9ff8dff6dff64ff67ffff83ff95ff7dff8f56ff4cffa1ff59ffffffff5683ffa163ff959eff41ffff4d7bffffffff918dff9cff55ff83ff7143ff35ff2eff67ffffffa163a3ffbfff85ff8fff8cff4fff79ff64ffffffffffffaf83634dff85ff91ff56ffb3ff7dff55ff59baff6497ffb5ff7b8034ffffff51ff41ff8fff47ff4463ff69ff7bffffffffff47672f7b8dffff4d6dff97ffff83ff95a2ffffffa14740ffffff44ffa163ff8fff7bffa9ff20ffff8f6dff1aff9eff35ff4329ff32ff73ff56ff59ffffffffa763ffa25dffa3ff8dffb1ff59ff8fff6d7dffff59ff7dff9e8bffff634cffffffff4fff43ff59ff642ea250ff74ff8cffffffff6747ff41ff4dff8776ffff9753ff9fff3bff8fff29ffff474fff7dffffffa6ffadff8f4fff67ff55ff43ff7dff8bff38ff91ffd0ffffff6d87ffb1ff41ff91ff73ff55ffb3b2ffffff6792ff6dff97ff74ff83ffc2d5ffcf63ffff414cff33ffff41ff9e59c8ffffffffff8d67ff6343ff51ffa9ff2fff7dff69ff3dff73ffa1ff3476ff53ff4fffa3ff7bff4cffff4c32ff8cff97ff74ff59ffe8ff2effffffffbc6397ff9effb2ff79ff74ff4cff59a2804893ffffff5343ff7bff8cffa6ffbcff47ff1cffc6ff59ff35ffffb4ffa6ff7bff9d99ffffff9da64eff6dff97ffffffff8dff6dff56ff97b4ff93ff7bff9924ff63ff4ecaffff93ff8dffffff63ff79ff8db2ff99ffa6ff92ffffff8dff9391ff6dcaffb520ff64ff10a0ffffff6d63ff2028ffffff6d7dff9dff8dff8cff92ff45ff93ff8738ffffff8780ff38b8ff2effffffff4492ff9e5eff59ff67ff65ff10ffa3ff28ffb2ffccffffff92ffa37bffb163ffff384effffa999ff64ff95ffffffff63aa2eff22ffffffff99ff65ff6355ff43ff2eff6792c8ffff634eff59ff6450ffffffff536392b8ff8cacffffffffd08363ff7dff69ff5dffff43ff8c71ff79ff4cff59ffff7bff8cff838dffa3ff95ff64ff9bffff4cff34ff76ff1cff8780ffff8bff8da0ffffffffffff7dff765d475eff53ff50ff6743ff59ff64ffff808dff4cff65ff9bffff9299ff41ff63ffffffff8f80b2ffaaff92ffc8ffffff44ff4cff49c88cffbdff56ff347ba7ffffff76ff9bff7192ff67ff8bffa9ff56ffa3ff79ff8dff63ff87ff74ff5393ffffffffffff8b9ebdacffc2ffb2b9ff56ff8dffffb28cff91ffffc2ff76d0ffffffffff5692bd8fffff56ffb28bff6dff95ffff8d7dff83ff91ff4cff33a0ffffff76ff5eb4ff8cffbcffaaff4c80ffffffffff6d713543ff3dffff4455ff4fff41ff3bff38ff9bff47ffffff35ff7d44ff805effff7664ffffff715eff67ff53ff6dff6433ff6393ccffb84857ffffff435effff41ffffffff74281aff51ff7dff8bff384fff5dff35ffff7d43ff56ff87ff93ffffff8b23ff28ff41ff7dff4fff435effffff4d53ff49ff80ffa3ff9cff83ffb9ff41ffa6ff31ff3bff7dff65ff51ff18ff10ff43ff284cffff7b6463ffffffffff43292eff284fff67ff5eff1eff6dff38ff35ffff51ff53ff7b32ff41ff2dffb8ff2b47ffffffff9d534fff5eff7dff8bff4cff39ffb1ff92ff9fff73ff59ff64ff2b9bffffffff5e929eff43ff79ff6dff5dffff4338ffbaff3cff14ff22ff45ff49ff64ff4effffffff676dff43ff74ff93bcffafffa9ffff63ff45ff43ff4fff1cff53ff67ff59ff65b4ffff6db8ff79ff6480ff7dffffff6d99ff85ffa3ff67ff93ff22ff14ff20ffb2ff44ff65ff5effffff91ff925d74ff4cff80a0ffffff444fff64ff67ff59ff80ff83ff5dff7450a2ffff92ffa0ffff91ff79ff47ff5d80ff3cff64ff38ffffffff8348ff499effbcff4cffa6ff9cffffff4dff53ff494c80ff28ff3863ffffffff6dff3863a0ff80ff4cff79ff924effffff9c9eff38ffffb1ff63ff6480ff7dff93ff599b346bffffffffff4f53ff5663ff5548ff45ff8bff5effcaff14ff22ff1cff76ff95ffff678dff34ff6bffff9fa2ff4cffffff7dff43a7ffa5ffa6ffff8fff65ff51ff41ff73ff91ff59ff44ff49ff8cff3bffff7bff51ff67ff6d53ff55ff43ffff65ff49ff59ffffff9751ff7b53ff67ffcbff3cff41ffff498cff55ffff5383ff934cffffa1ff8376ffff6dff677d63ff79ff45ffffffffffaa97b4ffb8ff4363ffffff53b467ffff536bffc2ff69ff45ff79ffffff4cff438f55ff7da9ffff65ff53ffb4ff76ffa9ff35ff9dffa6ff45ff32ff51ffffa667ffffff67ffaa977dffffa769ffffffff5356baa1ff44ff41ff59ffa5ffff67ff97b88dffffffffff677dff6bff79ff64ff65d4a7ffffff83ff654fff97aaffa6ff45ff59ffadffffffff4363ff5d34ff64ff65ffffff43a7d0ff45ff4fffb5ffb2ffadffaaff69ff6bffffffff45ff764dff53baffddffa6ff7d6dffffff9fffa34f41bcff44ff95ffffffffff646b4f6d8cffff63a5ffffffff634cff5397ff6bff73b8a280ffffff48ff394fff43ff59ff95ffff4355ff6bff64ffffffff636743ff4dff6bff4fff4180ffa5ffffff5397ff95b850ffffffff4f76ff7bff63ff99ff8fbcffc6ff53408effff63ffffff74ff9953ffffffff85ff49356347ff3dff8eff41ff65ff69ffffffffff7da2a374ff65ff8bff91ff56ff79ff9cffa6ff9b875eff50ff3bff4eff59ffff4755ff3cff2fffffff63ff873cff5164ffffffff638b92ff79ffa5ffffffff80ff5d1c6374ff8cff8effc6ff55ffffffffa1ff9b92ffa6ff9cff74ff80637bffbc4fffffff477bff67ff8dffff564eff93ff8cff8effa3ff9bff65ffffffffffff804149745eff4eff7b53ffbcffff917dffa5ff64ffffffff7b4fff644eff67ff20ff50ff53ff71ff5e92ffffffff7b5565ff5dff49ffa9ff79ff53ffffff5363ff80ff795effbcff71ffff498dff28ff56ffffffff7b225592ff6436ffffff79ff55ff658bff53ffcdff67ffb9ffa6ffc7ffbcffd3ffa3ffc1ff59ff80ffa5ffffffa7ff6563ff558eff2eff7dff91ffffff55ff4e8f92ffff8b9bff95ffffff67ff55b571ffffff4fff5565ff63ff53ff5e8c99ffffffff8f4974ff9bff35ff5dff67ff4effa6ff7987ff4557ffffffff47514fffff4d91ff8dff35ff79ff59ffa7ff9dffff5173ff9fff87ffb1ffa2ffff5d74ff41ffffff746349ff38ff56ff32ff69ff34ff5effffff654fff5e80ff9effffffff91ff55ff6792ff6526ffffff5eff55659eff2dff87ff73ff79ffff55ff9eff6574ffb1ff64ff9bffa28bffffff49ff8074ff9eff51ffff9e5eff8e7dffffffffffff39994051ffa267ffffff91ff7463ff71ff80ff65ff79ff674fff735348ffffffffffffa37bb21cff4ed3ffa6ff8bff34ffffffffff80baffaa53ff9949ff4fffa5ff38ffe8ff34ff9cffa6ff7dff925effffffa651ff9264ffffffffffff91aa5374ffa5ff48ff99ff85ffa1ffa6ff7d5effff5167ffff9992ffa0ff7bff4effffffff7b57ff6739ff4e64ff24a9ff59ff45ffffffff859e5eff59ff5dff64ff2fff73ff67ff9fff93ff87ff92ffffffffff53919eff875e74ff8ba2ffffffb274ff7bff64ff5eff80ff87ff93ff7dff59ff51ff739b6b98ffffffff71ff67a6ff9756ffa2ff79ff98ffa5ffff40ffa2ff5565ffffa274ffffffff6579acffa0ff8dffb4ff9cffffffffa365ff8d7dffffffa171ff8dff7dff65ffa0ffff8f63ffc6ff55c8ff85ffacffffffffa1565eaa1cff24ffff9bff65ff40ffff67ff797bffa1ffa0ff7dff8dffff9bff93ff8effa9ff7dff71ffa0ff8d51ff69ff55ff4598ffffffffa7a353ff5dffc5ffa9ffffffff40435d7dff79ff65ff6dffffff9ca39bff3bff45ffafff95ffffffff5363ff6540ffffff5dffa7ff566dff79ff5522ff41ff3dff3bffffff2d5dff63a0ff958fffff4dff7bff63ffa7ff49ff40ff26ffc4ffccff32ff7dffffa7ff9b65ffafff3bff458bffff48ff51ff638d74ffa2b2ffff6dffc2ff63ffff7dffbaff53ff9b2eff74ff57ffffba5eff36ff50ff91ff10ffffffa25dff35ff65ff71ff67ffffffffff3daaff975eff432eff47ffb2ff1aff56ff7bffff9bff63ff8e6dffffffffa7aaa99153ff8dffffffff43535eff65ff8dffa2ff5dff917dffffffff63ff5eff91aa4dff71ffb8ff559922ffff74ff51ff49ffff63ff51ff87ff74ff8599ff43ffb3ffff51ff79ff7453ffffffff6974ff8da97dff9bff97ffffffffffb99963ff71aaff9bff8d6dffffffff97a9aa91caffffffffff65248fff67ff97b4ff48ff1bffbdffa9ff2dff85ff51ffff47ff5d6bffff5d73ff7bffffa999ff4fffffff8d5da2ffff8f63a080ffffffffceacbaffb2ffffff7949ff85ff91ffa2ff47ff71ffb1ff9bff8dff8bffffffff99ff955e74ff79ff9bffff7463ffbaff71ff51ff67accaff56ffffff6795ff51ffffff8f63ffa299ffb3ffa7ffffff8fff8d74ff51ffa1ff977dffc3ffffffff79a9ffa21bff458ba044ffffffffff4fff4387ff8f53ff6bffa0ffffff534045ff33ff10ff28ff34ff44ff73ff85ff55ff7dffff6dff7456ff67ff8bff715dffffac97ffa5ff7bff9bffbaff24ff8dffffffffd4caffff40ff4d22ff3bff44ff8074ff34ffb8ffff988dff50ff55ff43ffc2ffa6634effffff91ff49ff8fff3bff8eff87ffd5ff99ff51ff4fff85ff97ffa2ffffffa297ff9c53ffffa1ff9c67ff9363ffffff5535ffffffff4dff32ff3bff9ca36353ff4165ff9bffffffff8dff2f41ff53634eff40ffb44c70ffffff5dff9847ff53ff6bffc8ffaaff10ff9bff74ff3bffafff41ff55ff57ffffff74ff7dff45704eff73ff8bffffff557044ff8cff20ffff67ffffff51a08fffa2ffcaffd9ff73ffc8ffff988cff69ff7dffffffff517dff4eff7bff8ba0ff48ff53ff9dff9bffa2ff8cffffffff5149ff551cff4e988dffacffffff99ff438bff20ffff7d8fff2dffa1ff9fffffff8d6d14ffa2ff91ffff8bff5518ffc4ffbcffff8dff8fff8bffff8f48ffaaffccff9fffa9ffa2ff45ffff5598ff9bffff7bff8b70ff954074ffffffffa76bffc6ff55ffb16dffffffa1ffb1ff954067ff9dff8dff7dff98ff4eff18ff8cff53ff4492b2ffffffffff9f85ff8bb570ffacff14ff92ff48ffffff63ff7bff67ff49ff38ffd4ff73ff51ff55ff69ff31ff47ff10ffffffff7b572948a0ffc4ff8cff18ff1cff53ffffff85ff48a1ff38989effff8dff97ff7bff92ff91ffffffff9592a0ff70acff71ff6bff83ffffa045ff87ff9bff2dffff49ff8b8cff18ff14ff3dff32ff53445effffffffff67ff51b28d98ff97ff83ff448effffbc505c42ffffffff4583ff5947ffffffff47ff83ff59ff55ff8f3dff3545ffffffffff55b483ff958d76ffffa28bff87ff8cff5667ff9bffffffff8d9cff476753ff3bffffffff838d555fffffffa076ff58ff9cff9aff38ff8bff8c64ffffffffffff7b6d45ff8b47ff3bff735dffffff32b1ff8dffffff475dff5fff8bff67a2ffccff59ff85ffffffffff938dc4a2bcffff67a6ffd2ff9effacff3dff08ff99ffcaff7d58ffffffffff936da667ff5fff9cff74ff7bffffff9c5f9155ffaaffffff45ff9cffa658ff99ffa0ff55ff8b64ffff5dff675698ffff53ff67ffa9ff5fffc4ff9cff98ff51ffff59ffceff42ff9cff30ff38ffa6ff51ff7dffff67ff5f978dffff9c32ffffffffff989cff428dff51ff6567ffff8b5fff9155ffffff678d568effffffff35ff8f5583ff74ff8dffa2ff97ff47ffffffa1ff8f8dff4767ffff9573ff85ff3bff44ff9effffff8376ffb2ff9aff22ff2eff73ffb15fffffff485f56ffffffff558fffa17664ff4cff8bff7dffffff8d5fff9e59ffffffffffa1ff55ff8da7ffac2f6dff47ff97ffff7667ff9fff79ff74ffadff73ff8cff91ffa9ff44ff4eff22ff8bffffff958dff83ff47ffff8376ff8cff22ff9aff4e5fff7dff4cff59c8ff9bff87ffffffff835f76ff67ffffff763864ff8bff7dff74ff59ff8cff4c58ffffff67ff5f76ff9aff87ff73ff56ff59ffffffff8dbab4ff8764ff8cff74ffa3ff58ff7dff4cff2effffffffff9dff7953a164ff9aff83ff47ff74ff4cff59ff7da280ffffffffff8d2e31ff9f6450ffffffffff9780565fff64ff83ffff5f8bff95ff73ffc4ff9cff42ff30ff76ff4cff7dff50ff59ffffff5dff5f76ff79ffa2ffa9ff8bff97ff7d55ffa3ffffffa1ff7dff5dff83ff9567ffff6d5fff50ff41ff59ff91ff44ff7bffff53ff83ff58ff5fff73ff48ff55ff59ff50ff7bc0ff8b8d8e43ffff73ff97ff59ff87ffacff8bff55ffb3ffffff7643ff3dff5569ff7dffff536dff4cffff4cff9bff55ff8dff64ff59ff80ff515fffffffffff975865ff64a2ff55ff43ff59ff7bff8dffffff8dffa2ff9380ffb3ff8cff48ffa9ffa1ff515fffffffff64ff58c0a2ff5f878effffffffff588b9b65ff4effa9ff49ff69ff5dffffff87ff566473ff8eff8dff55ffff5d7bffffffff41ff8d8bff45ff9cff9eff3858ffffff858b55ff59ff1aff93ff4eff7bff2fffaaff3c5fff51984dffffffffa0ff4e8fff7dff8cff8bffffff47ff458fff83ff8b55ff3cff33ff2bff91ff56ff99ff53ff73ffff9aff8cff8f71ff8effffffffff238f436dffffff36ff7630ff4555ff22ffadff41ff7dffffff8376ff7d49ffff5373ff3cff2bff8b8d5dff9bffffff5d97ff83ff8dff71ff47ffffffff79ff8dffa0b480ff48ff45ff9e6dff87ffff8376ffffffff8f8dff22ff87ff4eff4779ff97ff80ff9bffff4845ff8cff95ff44ffc2ff1bffb3ff9eff33ff71ff76ffffff9dffa5ffac47ff8f83ff9a58ffffffff48386dff91ffb1ff39ffffff389136ff3bffbdff1bff33ff7bffffff9b3676ff2fff4eff44ff9aff09ff7155ff3cffffffff9c9b80ff7bff8fff93ff8effff6d8dff9eff564c5fffffffff5d79ff568fff8cff8effffa698ff76ff35ff87ff2eff93ff31ff1eff3cff45ff48ff50ff55ffffffff5593ff8c83ff99ff3bff39ff3cff4571ff95ff59ffffffffff536dffb6a78fff8effffff97a77dff9dff59ffbaffff8c31ff3cffff4250ff73ffffffff8376ff53ff7d43ff44ffffff764255ff71ff4548ffa5ff4e8d67ffffffffff6d8da7a3ffacffbfff7bff99ff7dffc2ff9eff83ff95ff5dffbaff97ff9affffff678f71ffb5ff41ff79ff91ffffffffff488f98ff8d58ff7bff99ff8cff67ffff419aff71ff9555ffff95ff7dff988eff3cff56ffff58ff8e4cffaa6557ffffff9849ffa1ff64ffff98ffa1ff8fff6479ffafff73ff91ff38ff50ff41ff4dff51ffffff8b79ff45ff515fff7dff69ffffff455fff6dff91ff49ffa6ff69ffffa0ff985dff50ff5147ffff43ff5874ffffffffff64ff99b298ffa079ff49ff43ffa6ffa1ff874effffffff6d43ff58ffa0ff8bffc4ff9e5dffffff804cffa0ff8bff9e5fff91ffffff5fff588eff91ff85ff8bffa3ff9979ffffff6dff53ff91ffa0ffa3ff45ff98ff935d74ffffffff99ff9effbcff38b4ff47ff74ff91ffff59ff6dff47985865ffffffffffff798b2eff49ff3839ff42ffa698ff45ff8064a2ffffffff6dff4d4c79ff9cffffff47a3ff9affa6ff4c65ff42ffff5859ff3cff50ffffffff998f79ff8bff9cff58ff48ff6564ff51ff739b6b4a

private lemma ok1 : checkCert 0x200000000000000000000040000210004000001000000000000000000001 0x10010c5049440040400000000000000000000 12071 11 code1 = true := by
  decide +kernel

private def code2 : ℕ := 0xffffff47ff73ff8358ff5dffacff71ff85ff8fff7bff51ffffff32ff57ff4779a9ffffff57648dffffffff32ff477b79ffa2ff8fff5dff71ffffff9b79ff9d83ffffff64ff9d9b8da7ffffff83a7ffadffffffff4448a7ff9a8dffc8ff97ffb1ffacffffff8fff5fa1ff47a9ff6bff98ffffffff935f8dff97ffffffff9dff5d5f30ff69ff6583a2a0ffff9bff71ff47ff5d99ff63ffffff515dffffffff8d44ff48ff3551ff83ff9d63ffffffa347ff63ff6bff57ff8fff83ff8d657dffffffff6383ff8d44ff5fff70ff58ff9bff87ffb5ff79ff32ff3cffb4ff8effff478cff22ff39ff64ffffff4779ff8d98ffffffff70c6d0ffd6ffb4ffb8ffc0ff8eff7dff10ff20ff83ff8daaff18ffc8ffffffff2bff834732ffff47ffb64aff49ff8dd28bffffffffacff98a28bffffffa28b55ffb1ff9aff6bff63ffffffff80a287ff7dffa7ff8fffffff8bff8fa7ffaaffffa29bff9fff63ffb865ff5cffffff80ff43ff558eff9dff9b51ffb1ff9397ffffffffff7d879dff8fff8eff5c51ff93ffa7ffa2ff98ffff97ff8e65ff8ca1ffffffff5f93b4ff9affb1ffa2ff73ffffffffb8b363ff657dffffffa0ff98a2ffaaff7bff858bffffaa76ff8c8dffffffff47a3ff85ffb458ff30ff32ffb8ff39ff44ff8fff9bff55ffffff98a2ff55ff5d99ffa1ff80ff7bff6dff95ff48ff51ff4effbcffc2ff9aff8d7938ffcaffffff9e3cff3bff8cff7bff55ffceff71ff44ffffffff555da9ffa2ff9bff4eff69ffff5943ff6bffffa7a579ffa0ffffffff7044aaffa2ffffa29effafff9dff93ff8eff49ff64ffd2ff4e97ff5cffff63ffa0ffceffaa83ffff988dffffff5c6bff71ffffff71ff8b4fff6bff7b65ff93ff9bff55ff73ff57ff4effffff658fff6dff40ff98ff80ffffffa780a5ffff47ff4451ffffa97b79ffffff6d5dff65ff57ff69ff5effaaff8783ffffffff4447ff8351ff73ffafff8bffa7ffb4ff578d45ffffff5d5eff69ffff9eff9b65ff3bffff9bff97ff9dffa9ff98ffbcffa0a1ff4effffffffb480b3ff97ffff2f51ff65ff31ff49ff488dffffff44ff5563ff65ffbcffffffffaca2ff97ff51ff9e5dff99ff8fa0ff3cff5e837dffffffffffff8e974d43ffa7ff71ff59ff44ff8bff9dff48ff55ffb8ffffff97ffa7ff4480ffceffa08dffffffa2a0ffac83ffaf63ffffffff48ff8e8dff6d63ff7bff57ff5d69ff95ffffff9380ff385eff207642ffffffffffa25fff6314ff91ff69ffb6ff1affa5ff7bff57ff97ffffff85479eff55ffff64a0ff4dff4165ffffffff588cffd4ff44a2ffa9ffb6ffb9ffaaffa7ffa3ffffff2dff405f8fff1a79ffffff8fff9eff99a0ffffff5fa258ff4283ffffffff5fff977b51ff69ff73ffa2ff6bffffffff6b85a2ff71ff7b65ffffa3ffafffff80a2ff73ff69ffb183ffffffff9d5fff71ff73ff7051ff47ff65ff98ffff64ff95a2ff698dff57ffffffffffff384758ff5f65a2ff55ff39ff5eff49ff43ff8eff97ff64ffffa2ffa083ff3dffff838dffff9e57ff73ffff8371ff7b8bffffff4dff476bff7bff8fff57ffff9571ffff835cff34ff73ffa9ffffff8357ff49ff4d5eff4effffff6bff5749649930ffffff8f71ff65ff3bff93ff9eff33ffbcff6dffffb8a1ffb1ff41ff95ffc0ff59ff69ff4effffffa3ff8fff9e5eff63ff6bff99ffa1ff55ff6583ff58ffa9ff98ffff51ff65ff55ff59ff5cff73ff69ffa2ffffffffff8fffa7a3438063ff49ff418d7dffffff6b5eff57ff59ff69ffffffff8e6ba2ff5765ff7dff5cffffffa3a0ff80ff5883ffff57ff65ff8fff47ff5cff5e8dff7bffffa1ff5eff4fffa9ff43ff70ff80ff73ff55ff8dff85ff79ff59ffff4f64ff4aff58ffffff8d6dff4f65ff405145ffff63ff8effafff71ff9dffffffaf63ffa2ffa3ffffffffff5f806393ff8fff51ff95ff73ffa3ff57a0ff4aff3cff99ffffffa291ff8eff3dff5ec0ffffff9593ac83ffb4ff8bff85ff58ffffff35ffa3ff8f63ff71ffa2ffafff5fffffffff63b1ffb3ffafffb4ff57ff5193ff8f80ff4affa9ff3cff59ffffffb4638eff9dff8bff5897ffff9eff5e69ffffffffff43ff3447ff3cff44ffc080ffb863ffffff385e73ffffa76dffff635cff39ff8bff7bff9dff40ff59ffffff4dff59808effff7341ff95ffffff8e6369ff4aff588d76baffffffff985c6bffffff85a2ffa9ff87ff8fff59ffff595dff40ff6dffcb79ff48ff3dff2eff71ffffff9ea2ff71ff5c83ffffffff575e71ff55ff6dff83ff59ff5cff5d8dffffa3ff87ff83ffafff79ff8eff9165ffffffff4e8fff8064ff5eff5dffff6b65ff4fff71ff7bffff71ffa283ff5cffffff64ff65ffb448ffa28da7ffffff4fff5dff735eff69ffff5565ffffffff35ff5d8eff9d63ffa2ffa9ff71a1ff4effffffffa7ff9a4897ff93ffffff8fa3ffa7ffa563ff95ff39ffa1ffa2ffffffff97715e738dffffffffff978f71ff9eff45ffc048ff58ff8dff4eff30ffba837dffffffffffba639effa1ff8f93ffaaff24ff59ff95ff4effb1ff8effc0ffb8ff55ffa2ffffffffffb442ff386380ff58ffffffafa173ff3cff7bff95ffb8ffffff637dff95a28dffffff5f58ffc0ffff3880ff57ff30ff3c83ff5c76c4ffffff9864ff5effff7147ff26ff44ff17ff9dffa9ffa1ff9fff2dff69ff65ff4fff6bff87ffffffff5eff658dff8f48ff8eff58ff22ff9aff24ffffff809b87ff64a7ffffffffffa3ff97ff5f517193ffffffff55935f47ff39ffcfff4fff65ffff6570ff42ff49ffb1ff69ff59ffff8f91ff73ff9dffffff5f43ff45ffc5ff91ffb8ff49ff73ffffff5fff3230b4ff97ffffadffafff83ff73ff5fff9d51ffffff47ff8fb222ffffffffffff5143ff4738d0ffb6ff4430ff65ff97ff70ff22248dffffff5f8dffa1a9ff6ba0ff63ffff70ffffb2ff71ff4fff6bffa3ff55ff44ffffffff4d98a3ffa787ff59ff8eff5dff7bffffff98ff5d42ff47ff71ff5fff4fff9bff446365ff9dff93ff49ffd3ffa9ffffffffff98b2589bffa9ff5dff7b79ffffffffa99863ff588dff83ffffff5f98ff8fff9bff6bffb1ffb4ff73ff9dff49ffff8daaff64ff83ff71ff97ff7048ffffff71ff63ffb28fa08bffffffffffff8b589bff80ff8d57ff4f65ff71ffffff8d57ff4fff555dffff8b6bff9dff73ffa9ffffff93a0ff71ffffffffa1b2a0ff985dffa9ff9dff8eff6dff83ffff8f48ffffffffff514393a3ff91ff5dff73ff9aff57ff55ff1bffa9ff6b80ffa5637dffffffff47ff334463ff5dff5fff42ff59ff24ff87ffffff5dff63ff58ffa083ffffff575dff5f80ffb8ff69ffff837dff34ff42ff59ffc89dff95ff9bffffff6383ffafffa9ffa3ff91ff69ff8dff5effffffffff91ad43ff55ffa7ffa0ff5effa163ffffffff4738ff3c635fffafff57ff42ffd5ffbbff45ffb4ff4aff34ff7380ffffff2d4758ff33ff8bffffffffffffff8f433c63ff71ff5dff4f51ff57ff5f80b2ff9b93ffffffffa383cc8e769cffffffffff9fa25d83ff9bff99ff85ff7bff63ff8fff57ff6bffffffffff9b305f9dff6bffffff473563ff39ff3dffb1b2ffffa7ffa2c6ffff44ff47ff51ff26ff6376ffffffffff799b85ff76ff7bff71ffffffaaff838dff9b51ff8f5fffffffff4f9d51ff475cffc5ff7dff99ff3dffffffff4e9d7dff22ff76ff55ff5fffb4ff26ffff7648ff4363ff65ffc640ffffffff5d4dff59ff9cff5c42ffa5ff32ff9dffff937dffadff71ff3bffff59ff63ff5cff3b7bff30ff45ffc6ff41ff95ff9fffffff8d5dff63ff59ff17ff64ff3bffa9ff8fff6dff71ff4e57ffff4d4fff5fffffffffff48ff4f93b1ffcdff5cff7dff69ffff939cff3b63ff45ff43ff41ff95ffc683ffffffffaf9c93ff95ff7dff97ffc6ff64ff71ffffffffff8f555f93a9ff39ffa5ffadffa1ffffffff5fa18dff71ff97ff7dff95ff4f9d51ffff4465ffffffff7197ff5fff9fff83ffafb1ff20ffff8376ffff8bff83c6ffc0ffc2ff93ffff8395ffffff97ff4f83ff637dff91ffa7ffff4eff5f59a2ffffff768dffc5ff22ff59ff2fff7dff6dffff9dff2163ff14ff91ffffffff55ff5f93ff63ff91ff4fcc44ffffbdd4ff65ff3247ffffffff8fff4e42ff65ff51ffcfff4f35ffffff43637bff91ffa2ffff4385ffa16ba0ffffff6dff8dffa1ff5dff2dff715fff69ff59ffff95ff47ff22ffc6ffa1ff9bff59a2ff51ff7dffffff47ffc4a26bff8fffff9ba7ff3cffffff858be2ffffff8dff5d9d9c58ffffff5dff7648ff58ff8cff7bff3bff45ffcbffffffffa9ff41ff59ff474869ffffffffa95551ff475fff3bff4fffffff9e9cffbfff97ffb1ff4effbcff22ffffa783ff85ff51ff18ff3bff3cff59ff24ff7dffb3ffa1ff8c6393ffaaffff4fff5dff5fff47ff9cffffffffa0634fff9cff48ff43ffb1ff9effffaaff515dffffffa1a05eff95ff69ff4271ff79ffff47ff63ffbaff99ff57ff4eff58ff6dff79ff69ffc4ff7da9ff45ff599dffffffffff8fff4842ff32ff386335ffc4ff45ff4effff4758ff3c6bc8ffff63ff9fff8bffffffffa15f7bff4eff8b8dff42ffaaff7dff57ff99ffc4ff91ff97ffffffffffaa71658bff8dffff9bff8b63ff95ff79ffa1ff99a2ff8fffffffff5158a9ffa0ff8bffa2ff91ffff424eff33ff47ffffffaf5dff8fff63ff9dff7bc4ffa16bb8ffffffffff5f7bb2ffbcff57ff5d9dffb1ffb5ff4effa2ffadff79ffa9ffffff93ff9b5fffd4ff39ff3dff99ff5cff5dff6dff71ffb1ff63ff64ff4585ff7dff4fffffffff55485fff6bff5cff5dffbbff42ff59ff79ffc5ff69ffff99a7ff41ff64ffc6ff65ffa9ffa2ff4fff7dff4591ffffff5742ff47ff4eff30ff5dff48ffffa97dffff5145ffffffa77bff9bff93ff6bff4eff57ff9979ff4f8fffff999fffffffffff714147ff655fff4fffffffffff47324158ff2bff5548ff45ff8dffffffffff79ba30ff585fffb8ffa9ffaaa2ff42ffffff475fff65ff597bffff7b57ff5cffffffa7ff477bff5fff22ff4eff6bff5cff59ff5dff65ff7d638bffffffffff4f5171ff5dff30ff99ff6bff6332ff42ff38ff48ff575e9892ffff9bff7bff85ff4eff70ff2dff40ffc8ffa0ff55ff8dffffffff8d43a0ff40ff9effc8ff9dff41ff3bff9bff55ff51ffffffffffff974738ff3b48ffff9b51ffbaffb8ff34ff3c1fffffffad83a2ff95ff85ff8cff79ffff59ff518dffff32ff8dffffff97ff9d47ff51ff322eff95ff57ff2bff3cffffff9dffb1329cff933580ffffa0ff9dff35ff40ff95ff85ff79ff6bff8effffffffb8ff9b9dffa7ffbd30ff85ff6bff2eff41ff40ffffff8d59ff512fff8e48ffffffff9e354024ff697bffffffa295ff69ff35ff87ff9cff24ff21ff57ff51ff93ff8eff9776ffffff7959ff85ff43ffff8047ff3bffffff432235ff2fff55ffffff35ff144024ff57ff6bff8fffffffff9e97b887ff7bff8d4e5fffa3ff99ff49ffffffff93975fff8cff49ff39ff9dffff6bff5f32ffb4ff42ff3cff20ff30ffffffff804d6bff93ff79ff97ff9dffff38ff30ff35ff48ff7bff79ff325fff42ff3c9bff8effffb8ffa0ff99ff8ca2ffff57ff5fff808dffff93ff3cff8eff4151ff245effffffa0ff8e59ffa1ff42ff83ff31ffff4d6bffffff4d6bff8fff599eff69ff40ffffffff87a2ff8038ff3cff42ff40ff4876ffffff87a7ffbbffb1ff9dff8eff8bffffffffff8ba747ff599eff8eff8f97ff57ffffffffa0ff916bff8effa280ff4883ff8cffffff8fff9759ff478dffffff47ff4d80ff4876ff5149ff93ff9bff7dffffffff8d47a7ff70ff93ffff593cff7dff43ffff3b42ffffffa2ff9380ff70a3ff24ff18ff69ff40ffffffff9d9eb887ffff2b6bff924e63ffffff47ff9ea2ff70ff55ffffffff35ff47ff83a25fff57ff8dff51ff6b80ffc8ff4aff63ffffffffff578e4855ff63ff3dff3cffa1ff95ff6dff79ff41ff24ff40ff85ff51ff6bff9b7b654c

private lemma ok2 : checkCert 0x200000000000000000000040000210004000001400000000000000000001 0x10010c5049440040000000000000000000000 4287 9 code2 = true := by
  decide +kernel

private def code3 : ℕ := 0xffffffffffffa28747ffaa8bffa0ff42ff4affa8ff52ff29ff685dff69ff4cff85ff61ff62ff8effff90ffffffffffff5244af90ff87ff56ffaeffa5ffb9ffc8ffa0c5ffbaff39ffb5ff36ff57ff5cff1aff48ff9fffaaff3cffffff4855ffaaacff4cffa4ffff5d97ff8effff8e628bffb1ff9dff67ffffb9ff8bff90ff87ff9dff5dff68ff97ff43ffa0abffffffffafff628bff9dffaa8eff857b5fff6dff45ffffffffffc8ffacae8bff9dff97ffc9ff9fffa3ffbaff7bff99ff69ffff70aaffb1ffa296ff9affffffffffb84c7b5f8eff67ff85a7ffff90ffa0ff47ffff90ffffffba8eff908bff9dff9affffffa8ff9f5dab5fff3dffffffff8eff903f8bff5dff1bff5869ff85ffff8e67ff70ff6dff45ff7ba1ffffffffffa8ff58a29fffff579dffc2ff444cff67ff6dff4affa6ffaaffb0ffff3cabff32ffa5ff51ffffffffff4d4157a7ff67ff7bff9f99ffa4ffffa796ff73ffb6ff4eff48ffa3ffa0ff85ffffffff58a2ffa4ffa0ff88ff99ff5796ffffffff524d588effa18bffb1ffff45ff99ffffffff4e5fff57ff58528bff43ffb1ffff3fff5fabffb0ff6dffff5cffb1a3ffff5faaffc7906bffffff96ff5dff6273ffffffa29effa3ffb9ff4eff58ff96ff2dffb5ff48ffae8bffffffffff578b4d73adffff55ff5dffbd7bff6dffffff558b8effcdff9dffa5ffabff9affa8ff51ff82ff85ff90ff67ffffffa78eff93ff88ffffffff96ff88bdd7ff48ff73ffa5ffa8ff90ffabff9399ff69ffa0ffffff57ff73ff3fffa0ff38ff3affaaff48ff93ffd5ff9fffcd4dff5cff56ff0fff19ff35ff45ffb5ff64ff998bffffff54a7856bffffa2ffffffff58ff413fff73ffadff856b4dffd7ffb5ffffff934767ffa0ff9affaba1ffffff96ff9f8b61ffff55ffff5dff88ffffff8eff2e4dff39ff56ff47ff5752ffabffa0ffffffffff52b9387bff35ff4dff3fff85ff56ffa0558bff41ffa5ff9dffbcffb0ff51ffff7bff5dff85ff51ff8e68ff29ffffffff4d85aaff4e64ffa8ff67ffffffffff888bffb04062ff67ff9dff57ff64ff51615f98ff5affffffafff55ff5a8eff98ffffffffff9f47ffc4aaff55ffff55b9ffabff5698ff69ffafff43ff8e8bffb0ff29ffffffff4dff5652ff64ff98ffb98bffa8ffab97ff51ffffffffaf58ff52ff45a7ffadff64ff4effc3ff90ffc7ffcdffbfffa1ff48ff43ffb9ff8bffffa369ff3dffa0ffff9351ffa5ffabff2fffffffffff3f5298ff8e8b5f6bff42ffffff435fffffffa29347ffa5ff9effbfff46ff51ff3bffa3ff6bff64ffa0ff6167ffffffff525fffa1ff58ff64ff54ffa6ff56ffa3ffb5ffbaffa5ffafffb9ff45ff99ff8eff698bff6b7b80ffff5aff62ff57ff9fffa7ff45ff7bff55ff6dffa8ffffffffa89fffafa2ffabff5fffaaffbdff67ff57ffa5ff879effc6ffffff55ff576261ff51ffff87ff5fff62ff7bffaaff57ff6bffd7ffabffbdffa1ffffffa1c067ffff9aa7ff46ff70ff6d9dffffffa85fff5868ffffff62ffb0ffae9affacffb4ffa8ffabff48ff87ffc6ff4dffffffc5ffb97ba2ff51ffffff577ba4ffcdff68ffffffacffa7a280ffffff6b3fa1ff47ffffffffa8a162ffa4ffc1ff9affa7ff80ffae8893ffff87ff57ff6bffa7ff67ffb5ff8099ffa3ffff8eff62ff5fff87ff67ffa1ff4dffc4ffb9ffb4ffa4ff58ffa3ffaaffffff55ffa39a5affff5f80ffffff5f8068ffacff47ff9997ff73ffffffffff80acbeffaaffaf9effffac88ff54ffb1ff64ffb6ffc4ffc0ffa38bffffffffffff695238ff42ff888bafffffc4a3ff70ff56ffa6ffb0ffc7ffabffa8ffb1ff87ffffa193ffffa25affceffc3ffffffffa2a35a97ffffff5767ff61ff5affa39affc0ffffff6b9aff5affadff9e99ffff97ff45ff69aa9083ffffffffaeffa79affa0ff9f41ff1dff5aff8eff99ff5cff4aff10ff11ff96ffb9ffffffff35565aff38ff52ff3bff83ff4543ff90ff97ff2fffb4ffffff9effa783ff96ff99ffa0ff4347ff68ffffffff4c9eff9aff938351ff29ffffffff514c3bff3fff43ff87ffff935affb4ff1bff58ffffffbbff2f5c45ff99ffffffff96873929ff9fffff5547ff97ff54ffffff4cff5aff45b9a357ffa1ffffffffffffff569643ff46b968ff4affabff93ff456dff20ff62ff64ff5aff52ff8eff58ffffffff6d68433bffa4ff9aff8bff0fffffff9340ff25ff9fff5affffffff565a9335ff20ff8eff9affabff13ffffab3bffb1ffbb55ffff55afffffffffffacffb47093ff6d96ff9f87ffd7ff99ff3fffffffffaf9347ff2fffa3ff8bff52ff3fff43ffffffffff3f4598ff8eff96ff903bff13ff21ff64ff9aff52ff2fff4eff4a55ff87575dffffffffff70acff9aff52ff4c93ff8b55ffffac9effd3ff56ff1bff13ff64ff2eff5aff3fff39ffadff29ffffffffff9a3b93ff2fff99ff9eff47ffaf5583ff32ff80ff68ff44ffa3ffffffffff5d969347ff8387ffff9aff932d61ff85ffff45ffffffff355a4aff5cff4effffff3baf455dff99ff62ffb5ff54ffffffffafff6245ff5d3bff93ff8357ffffffff4aaf35ff87ff57ff45ff4eff5dff4351ffffff58ff44ff62ff9effc0ff43ff835141ffffffffff484558ff5aff56b5ff5dffff54afffc4ffa1ff19ffbdff4eff4aff43ffa4ff62ff4cffffff415aff82ff45ff4ca3ffadff9eff3bffffff5a9083ff39ff614767ffffff54ff4c41ff43ff3fffd2ff29ff19ff2aff82ffc7ff68ffffffa83f61ff67ffb4ffc9ff87ff51ff83ffffa8ffa1ffbaffffff96afff54ffa18bff87ff4cffc7ffc9ffffff48ff68ff5a52ff4c7bffffa883ffff7bffdaff4cff3bff439affffffffffaa98ffa0bbff833fff7bffff468bff67ff38ffffff98ffa03f24ff5cffffff908bffbbff67ff41a1b535ff97ff57ffcdffffff9fff9eff98ff96ff4effc0ff48ffa08bffff96ffa0baffa4ff9affff3b51ffa8ff56ffffff4eff43abff83ffafff52ff8bff3bff4aff47ffffff393862ff02ff57ff2a61ffffffbcffb1ffa79affffa89eff51ff24ffa4ff47ffbbff8bffff5496ff4aff57ffff9aa0ff974cffffffff38ff4c3babff43ff83ffaf6855ffff9fff9eff90ff57ffffff46ff47b698ff4effffaaa0ff82ff96ffff4e9affff4e29ff67ffff525affa8ffffff403868ff515dffffff5598ff4cff43ffa1ff90ffffffff4c11558bff9aff51855fffffff4eff964cff35ff46ff0fffadff3fffaaff2aff80ffa0ff54ff56ffffffffffa0abc0ffaaafffb5ff3f45ffffffffffff4e966da0ffa8ffaaafffff51ff3941ff3cff27ff52ff58ff99ffbdffad57ffb1ffa1ff85ffffffff4e3fff54ffb1ffb2ff5cff854cff29ff64ff38ff56ff57ff17ffcdffa7ff39ff8b5f6b8f

private lemma ok3 : checkCert 0x200000000000000002000000000212004040000000000000000000000001 0x8002000c5149000000000000000000000000000 2421 9 code3 = true := by
  decide +kernel

end Green14Proof_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact Green14Proof_H4.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, false), (162, false)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H4.ok0
  · exact Green14Proof_H4.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, false), (82, false)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H4.ok1
  · exact Green14Proof_H4.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, true), (106, false), (82, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H4.ok2
  · exact Green14Proof_H4.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, false), (121, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H4.ok3
