import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

-- Credit: @GusEllerm

namespace Green14Proof_H3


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

private def code0 : ℕ := 0xffffffff4fa7ff67ffbcffa954ff68ffabffff97a1ff20ff57ff9fff90ff61ffd0ff3cffffff3ca1ffc6ffbe4effd2ffffffffa74fff5dbeff3cff61ff4e62ff73ffffffff6dff5263ff7bff48ff68a1ffabff623affffff63a15effffffffb595ffb1ff4bff93ff73ff8f68ffffffff85ffaf6ac0ffc8ff48ff50ff47ffd9ff5cff8dff71ffbac6ffb9ff9fff97ffffffb163ff40ff83ff5fff71ffc3ffb9ffd9ffa5ffffff6da1c8ff1cff97ff4dff69ff28ffffb148ff93bcffffffffff9d4cb163ff8d62ffffffaf4fff5fff40ff6affffff9da5c0ff55ff4dff20ff43ff1dffceffa7ffabff91ffd4ffd6ffffffafabc6ffffcdffffffff6dff9dff93d23aff2eff91ff4350ff55ff5fff6ac2d0ffffffffff676885ff97afffb9ff69ffceffffffff8599ffb163ff69ffc5ff8dff9f91ffffffff85b3ffa1b16dffbaffffffff4eff686da1ff85ff69ff5f98ff62b8ffffffffffff4f63b84728ffb1ffb3ff43ff51ffa5ff5dff62ff73ffffb8ffc2ff85a1ff3dffffc5d6ffffffb1ffc2ff91852eff9fff57ffff51adff83ff5fffffffb3ffa199ff67ffffffabaf85ff3dff51ffc3ff69ff93ffb9ffa56affffff83ff93ff6299ffc2ff6dffabffa5ffbaff43ffb1ff85a988ffffff7b48ff40ffffffffff9399ff853cff3488ff91ff51ff6dffff83ff2868ffc0ffff31ff95404eff69ffffff43ffc66826ffffffff97ab93ff85ff65ff45ff95ff59ff4dff43ffb8ffb3ffbaff50ff73ff9fcdffffff85ff95ff484eff93ffafc2ffff4dff95ff85ff7162bea4ffffffaf9fff5fff2effbcffb8ff3aff53ff51ff90ffffbaa5ff5effc2ffd0ff44ffb1ff63ffff9fff90ff4e9dffabff9bff91ffffffff9d4f51ffa5ff90ff4cff88ff3a62ffffffffff47936affc24eff53ff4dffff4cff6162ff98ffffa7ff9f54ffff4dff62ff54ff90ffabffadff51ff9bb8ffffffffffffb8a7b3ff63ffabff7dffad67afff4dffffbe9bff59ff61ffffff6aafff61ffffff51ff8955ff61c6ffbaff44ffb5ff9dff7d93ff9f56ffffffa783ffb8ff5effadff9dffafffa9ff9fffffffa7ff9f3f67ffffffffff54a7ffafffa967ff7dff61c6ffb5ff9d935dffffff4eafff62ff61ff6aff4d9599ffffffffb1ff5967a5ff9fff65ffc6ffa7ff44ff69ffffb5ffab95ff5dff51ffdaff68ffa4ffffff5db5ff4fff406aff5effd0ffff5fffb1ff69ff5dffb8ff62ff90ff53ff47ff98ffffb19bffcdff959dffffffff97ff9db14fff95ffff4c5fffd0ffb3ff31ff1aff41ff57ff51ff47ff99ffafffffabb8ff68ffffa45dffff5d6aff5effffafff629f917bffffffffff40be9367ff6aff4cff51ff47ff57ff7dffa4ffa5ff83ff9bffffffc6c4ff93ff9bffd0ffffffffb1a54f62ff95ffadff47ff57ff68ff5dffb8ffb5ff699d71b0ffffffff6a4dff7397ff67ff61ff9dff57ffffffffb963ff7397ff7bffbeffafbdffc7ffa7ffffffff55ff8faf9bff4effff73ff85ff6ad8ff97ff88ff67ff61ffff7dff85ff68ff71ffa7beffa9ff3affbdabff69ffffffff674eadffffffab48ff36ff40ffffff859bffa4beffff7bff5eff63ff9bffafff67ff613aff41ffffffffab85ff93484effffff61ff3a506247ff57ff4bffc1ffffff9bff54ff4090ffb0ff26ffff8f20ff24ff55ff7dffc8ff18ffa4ffffff3bff3cff5f4e48ff5eff886affffff71ff5eff4090ff61ff5fff62ff5451ffffffffa14d97ff73ffbbff8fff9bff71ffa7ffffffffffa7ff714785ffa148abffff4eb0ffff59c3ff41ff4bff5fffccffc0ff34ff69ffbaffff7dff4e90ffffffab8fffc3ff51ff6a54ff62b84fffffffffffd2ffbcff8fafff976aff71ff73ffa9ff7dffff63adff88ff65ff85a1ffffbcff51ffbdff85ffad9dff62ff61ffbeffff47ff3bffa9ffa7ffffffff53a954ffa1ff628fffadffcfff51ff9dffff54ffa7ff8f67ff61ffffff51a17399ffc3ffffffbebdffd3ff89ff7dffb0ff71ffadffffadff71a1ffc1ffa9ff8fffffa9ff9dffa199935dffffffa1afffa5ffff858fffb9ff91ffa9ffff85ff8fffa5ff67ffa9ff9dff5997ffffffafff5fa1ff8fff61ff93ffb0ffa9ffb3ff7dff59ff719bffffff719bbeffffa1ff9bff9788ffffff97ff85a1ffa5ff41ffa4ff8fff6765b1ffffffffff93ff4067ff614ebeffb5ffafff97ff9bff71ff39ff52ff5fffd5ff54ffffffff4f5fff61ff629b9dffccff4dff91ffff5fff67a5ffa1ff7dff5effffff4b99ffb1ffb3ff97ffabffcbff41ff91ffffffff614e3c4dff20ffc4ffa5ff48ff69ffffa5a1ffafff54ffffffff6943ff5fa1ff2cff67ff2444ff7d6affff85ffff8567ffbaff39ff54ff48ffa4ff50ff71ff55ffffff545562ffbeff91ff61ff1aff5f65ffffff5f61ff4f2e95acffffffffc5917bff8fff85ffff8588ffff99ff8567ff71ffffa1a9ff69ffff67ff62ffacffa1ffffffff89ff61ff6a93ffa199ff67ffff4c624effffff62beffafffacc7ff69ff7bff8fff54ffffffff4da17bffacff51ff5fff67ffc3ff8fff9d85ffffff5491ff85ffffa7ffa1ff3cff9f88ff6affffff913bff88ff6748ff69b84fff0cffa5ffffff67afff93ff62ff83ff65ffffff93ff626788ffa4ff53ff68ffffffffffff415f6a7bff65ff6385ff88ff93a1ffc6ff8dffff6affa1ff7dff83ff62ff689dffff67ff5fff8fff89ff9fff7bff4f98b1ffffffff409d5fffc2ff3dff6aff52ffb5ff54ff85ffbeffff5fa7ff89ff8fff3fffacffa1ff7dffffffffffff7bc5afffb96aa1ff65ff67ff91ffa9ffffa19dffff6283ffbeb1ffffffa7beff40ffb9ff7dff73ff65ff51ff91ffb08dffffffffa9af40ff54ffa1ffffff93ffaf4088ffbeff48ffffffff5188ff68ffac93ff48ff89ff4dff91ff9dff624eff65ffffffa7938599ffffff7b91ff93ff88ffa1ffff93a9ffffff8988ffff7b91ff8fff71ff7dffff93a9ff99ffa147ffffff5f9165ff739f5dffffff93ffaf51ffa5ff83ffffff67a5ff9dff91ffc7ff65ff85b3ffffffff69a567ff93ffac7dffa7ffffffaf4fff85a1ffffffff4b4ccdffacffa1ff5f62ff8d95b2ffff73ff52ff71ff9bff67ffbeff99ffff506dff65ff8fff6affff4fff65ff6dff73ff59ffa1ffffffffff684347ffafff99acff51ff98ff91ff89ff83ff6d5dffa5ff4cffffffff68ff50ffafac93ff69ff2eff7dff83ff31ff98ff4cffb1ff6d67ff9fffffffff93ff9bacffb568ff98ff28ff4cffc6ff51ff6d71ffffffffff9b5093ffa1ff6dff28acffc68f3affffffff61ff6793ff73acffff5052ff65ff56ff4cffa4ff57ffabff91ff83ff9bffff93ff52ff51ff6dff67ffafff6affa1ff5d99ff9fffff50ffacffff6aff9b93ff3aff4cffa1ffccff8dff83ff67ff548fffffffff47ff6852a9ff9dff5fffb0ff6aff4cff67ffb5ff6d7144ffffff67ff54a9ff68ffafff91ff69ff4dffffffa1ff8fff9368ffff8fff6598b1ffff91ff67ff8fffffffff479367ff8fff63ff55ffbeff91ff52ff6968ff4fff34ffd0ff7dff4d43ff4cb2ffffff5451ffffffffffff479b61ff67ff63ff4fac3aff4cffff9bbeffceff9fffa4ff54ff9d50ff1cff83ff5fff55ff59629cffffffff3f3dff65ffff7b43ff85ff8f50ff28ff6affffff9c39ff56ff6a70ffff83ff99ff71ff9bff20ff8fffffffff4d61a056ffa3ff85ffffffa3ff852eceffff4392ffbfff7bffffafff8bffa0a4ffffff6d9cacffc4ffffffff9d7b52ff61ff6dff73ff8fffab98ffcaffffff8b8dffa3ff8588ffffff9cff61837048ff24ffff855cffffffff91ff8fff5f54ff61ff85ff88ff34a0ff98ff65ff69ffff61ff6dff655036ffffff51ff40ff48ff5c6aff83ff65ff85ffffff957bff85b1ffbbffffffa3ffb0839fffffffffa149ff48898dffffff8fffa1ff40ffca6aff8dff1cff18ff70ffd4ff83ff34ff3cffb8ffffffffff4769a3ff916affffa163ff11ff35ff7dff3fff61ff5dff8dff51b0ffbfffffffffa7ffa199ffa3ff9bffffc1ffa7b0ff1cffb1ffadffa5ffa0ffb8ffbf6aacff73ff5290ffffff856150ffffffffff83ff5369a3ff7dff7390ff8588ffc4ff68ffffffff9952b8ffffff68a7ffb5ff52ffff6a9dff59ff71ffb0ff56ff51ff4fffcfff91ff577bff1cff8dff61ff4cffffacffb8ffa18fff88ffff91ff6983ffffff9d52ff8873ff9f92ffffffff8bacffa0ff4cff9dffb5c1ffa1ff70ffcdff95ff91ffffff898bffa7ff73ffa0ff51ff83ffd2ffbf99ffffffffacff91c1ffcdff83ffa1ff52ffb5ff8bff71ffbf708fffff83889cffff49ff88ff85ff90ff65ff7bff92ff5198ffffff65ff2bff6a8bffff6a91ff35ff7dff61ff24ff39ff51ff57ff47ff5cff4cffffff6183ff8bff89ffa099ffff8ba3ff4bffff91ffa38dffffa992ff95ff88ffffff73ff999cff8dffb1ffffff8d9cff9bff61ffffffac51ff89ff65a0ff41ffb1ff928fffff5dff65ff6d7bafff9dffffffffc07bffa468ffff8bffca98ff34ff50ffc2ffacffa0ff4cff61ff4fff8885ffffffff7bff48a06aff9bffb0ff65ff88ff85ff92ff5cff8dff57ff53ff47ff6dffff719cff4c69ffffff69b0ff6affffffac6aa4ff53ff50ffccffc4ff6dffffffff738999ff95ffffff6d718fff7dffa49c70c63affffffffff8fff8b3c70ffa9ffb0ff28ff91ff95ff8dff34ff54ff739cff4cff40ffffffff73ff8b9cff6571ff8fff7b98ff88ffffffffa5658bffffffa9ff9f92ff88ffff8bff8f9cff39afffff8fb6ffb5ffff65abff49ffffff9cffb0a0ff98ffbeff6dff92ffa9ff7354ffff9c69ff83ffffff6aff9cff63ff4789ff8fff7dff53ffa970ffffff3aa0ff95ff83ff70ff69ffa9ffa5ffffffff83635dff8f9cffff9c88ff5c22c7ffff69ffffffff73ff5f92ff91ff95ff659fffffff73ff8388ffa0ff689c5dff57ff4cffa7ffb0ff70ffa5ffabffff8dff5cff4cff5fff68ff65ff51ff53ff6affffff485cff51ff7dffa9ff4054ffffff9cffa46affa9708fffffff8f83ff92ff91ff73ffa1ffffff9dff6392ff83ffa1ff70ff73ff65abff57ff69ffffff699da5ffff92a4ffa97b43ffffffffffffff406a7b83a091ffffffff70ff686a9c8fffffffffa17b6affc8ffacffa7ff8fffccffa9ff9f92ff73ffff92ffa0ffa7ffafff8f8dffffa7ff8f98ffff7bff91ff8fff6165ffffff5fff8d9dffa9ff8bff95ffffffff61709cffa98fff31ff65ff914cffffffa18bff9f88b1ffffffff4cff659f8fffff4c95ffc5ffbeff4fff5cff7bff70ff68ffffff8bff8d9fffb1ffbdffc66aff99ffc4ffffffff5f9fff8f8dff9998ffffffffa741ff4d6aff63ffc4ffb5ff3bffacff69ff5dff91ffff6a5fff95ff4fff47ffa5ffffff99a79dffffffa1b1ffabffa58fff6192ffff8dff638885b2ffff70ff56ff99ffa9ffffff48ff4fffa36a9bffffffffff516aff5f9babffb5ff4fff73ff5dff7dff6dff4affacff4dffb2ffb8ff9f91ffc5ff69ffc8ff9dffffff5fff61ff85ff8f48ff50ff68ffffffffb89bff9de4ffc8ffc6ffe0ff36ff26ff316aff698dffffff91ffa999ff9dff8dbaffffffffff65ff5f36ff3fffacaf7bff71ff39ffa9ff2aff1aff61ff53ffbaff3affffffaf8fff83c0ff8dffa4ffc4ff73ffffffff73afff9d99ff85ff7bff8f50ffffffff858dffac34c8ffffff8dffabff99afffff619fff69ff71ffffff52ffa171ff99ff69ff85ffc7ffac9d48ffffffffff4dff5fff9d7bff85ff5d2647ff56ff65ffff8561ffff65acff69ff7dffa9ff6aff3ab892ffffffaf9fffa3ff8dff9bffffffffffffa58da49b5f85ff6dffa7ff5788ffffafffabffffff7bffafffa1ffa3acff3bff49ff53ffabff71ff65ff56ff91ff83ff5cffffffffff417baf6affabcaffbfffffffffab6aff65ff56ff2e26b8ffbeffffffffffa34149ff616aff56ff71ffbfff7bff51ff18ff59ffabff91ff7dff57ff73ff53ff6d70ffffaf8599ffb6ff69ff4aff88ffffffffa156ff924fff6aff70ff40ffffffff406a7b69ff1dffffff56915fff51ffff51ff56ff6a71ffffafff5f73ffffab61ff65ff4aff889b90bcffffffff8f4c50ff6affffff6da1ff69ff85ff6affffffff3a8f6aacff5cff4dc0ffb6ffb2ffffffff5f8561ffffff8bff8f7bff63ff5fffa96aff1eff69ff7db8ffffffffff95855fff47ff99ff9fffc0ff6dff91ff7dff83ff8fff3f6a68ffffff7bffb56aff83ffb0ffabffffff61ff9f8fff91ff4dffffff6a8dffb05dffbd43ff71ffffffff6aa199ff91ff83ffb6ffb0ffdaff95ff8dffffff7b6a9fff619bff69ffffff4cffa7ff7b9bff95ff61ff6dffa9ffc7ffff7b91ff9fffafb1ffffffff95ff9bff8d5f4cff63ffffff5f35ff61ffca56ff5dff3affacff51ff7b85a0ffffffffffff859952baacffffff85ffac61ff6affffff8571ffa9ffff71ccffc6ff54ff73ff6a52ffffffb152ff43ff85ff6aff4bff8fff5dff1eff28ffabff9fff8d68ffffff9dff435250c8ff9bff4cffffffffffff9d527b3aff95ffafacff53ffabffc7ff9fff8fff28ff5dffffff85ffaf6aff9d6dff1effc6ffd2ff73ffffffffffffff63852a52ff6a7bffff9b8fffceff7dff54ff1effc7ff61ff3fff95ffb2ff73ac40ffffffff69ff6147ff513a50ff20ff5cff56ff4cc0ffffffff3aaf6aff40ff56ff28ff95ff9fff5fff54ffb2ffffff699dff9143ff57ff4cff61b0ffffffffffab436a7bff57ff5fff63ff2aff9bffffff3a43ff9b52ffffff3da173ff1effffffffa785ff52ff7325ffffff85ff543b91ff53ff57ff4dff7dffa9ffffffff91527bff8fff73ac48ff69ff4cffb0b892ffffffffaf6352ffacff49ff61ff9fff47ff9dff6affffffffff6aaf6dff91ff49ff4cff8bffa1a0ffff6d68ff2aff50ff52ffff518dff24ff3a8fffffff73afff8bffff6aff52ff61ff549bff53ffb9ffbfffc5ffa1ffdaff31ffc8ff9d99ffb0ff69ffffff5f8dffa7ff9fffadff8fffffffffff99ac8b529bff95ff47ff57719cffffffa951ff8dffabff28ff2cff54ffe8ff4dff4bff7dff25ff57ffdaff47ffffffffafff3d5da173ffadffffaf61ffff8fc1ffc7ff69ffa5ffff619bff5cffff6195ff83ffffffff7bff61afff8399ff9bffa1b0ffa0ff8bffff40ff85ff3a56ffca9044ffffffff9b92ff83ff493aff9cff98ffcaff9dffffffffa99983ff98ff9cffb2ff8fff248bff85ffb8ffffff8b8d5fffffffff8b8d5034ffffff478b88ff5cffff71ffffffff61888bff18ff92ffcaff9dff16ff2fff39ff2547ffffffff989228ff34ff39ff2554ffb2ff20ff4bff7dffff8fff5f51ff59ff57ff24ff2cffffff92ffffffa3ff896388ff9fffa5ffc1ff613affff6354ff2c5c4fffffffff4f8fffa1ff8d51ff83ff9cff98ffffff718fb8ff4affff4f9dffcaff24ff88ff9fff5f6dffffffffff47ff63ffb149ff6dff91839cff9070ffff88ff50ffffffffff8b503aff9557ff83ff8861ff7dff53ff18ff90ff5dff5465ffffffff998b9cff92ffa1ff47ff85ff3cff95ff8fff5cff91ffa3ff51ff4aff3affcaffffffff5f9b4fff41ff3aff65ff8bffffff8bff9f91ffffa192ff51ff49ff61ff28ff95ff5fb2ffa7ffffffffffa53ba49bff6385ffff63a3ffb088ffffffffff4761ff638bff95ff91ff8f9c704c62aaffffffffff6d43ff47a054ffff4368ffafff69ff61ff35ffd4ffc4ff9bffacffd6ff92ff88ffaaffff97ff8850ff53ff98ffffffffff49a9ff613956ff88ff2bffffffaa706aff28ffa4ff5fff2434ffffffffffff31ff274743ff52b3ff659cff98ff6dff83ff97ffa0ffcaff88ffffaaacff93ffa4ffdaff5c48ffffffffff3985b5a4ffa7ffdaffadffbbff41ffffff6affd6ffa592ffcaacffff7baaffffffff71ffaa85929dffa1ffffff41b143ffccffffffff672effccff1692ffc2ffffffaacc56ff12ffcab8ffa3ffffffffff4335ff398fffff5693ffff4383ff6948ffffff91ff49ca36ffffff432e4aff2868ff22ffffffffff398f856affffffa4ff679356ff16ff6940ffffff714fff8fffaaffa3ff69ff83ff5dffa1ff43ff55ff9bffb6ffffffff4d6aff2e36ff52ffffff5fff6a36ff3241ff34ff4aff5d54ff18ffffffffff92ff6aafff43ffca40aa5cff5790ffffffff5f4892ffa3ffadffffffff5f4f85ff999bffb8ffff83ff53ff73ffafff4affff9b85ffa5ff6dffb8ff57aaffcc88ffffffffffff612ea4ff9d47ff65ffc2ff56ffa7ffff31ff4fff61c5ff49ffffff56aaccffa3ffda48ffffffff83ff88aaffa45634ffffffaa5636ffffffffac6348ff32ffceff98ff8fffb9ffa7ffb3ffc2ff2cffdaff93ff97ff73ffffffff85b8485fff0affff8565ffb1ffa4ff68ffffff504f56ff36ff22ffffff88ff63ff6548619bff24ffffff56ffaacaff525cffffffff49ff69ff674fff34ff5dff2eff56ff3254ff68ffa46a26bcff3cff5eff4cffffffffffa3b697ff8348ff4cffc4ff98ff50ffffa9ff9792ff88ffffff50ff9b7bffa0ff88afffffffffa497a3ff67ff92ff8bff9bff6dffffff5092ff83ff9bff40ffa07bffff927169ff8fffffffff7bafffb3ffb8ff98ffc492ffb5ffa3ffa0ffffffffa0568fff9297ff8885ffffffffffff5d43ffa46a8fffc5ff59ffd4ff98ff9ca0ff92ff97ffff85ff6788ffffffff8f6aa4ac93ffff71ffffffaa51ff8fff43ff4dff47ffacff71ff7dff486affb1ff40ffffffffff4f6aa45dff73ff69ff6dff51ff4cff59ffc5ffb1ff859770ffffa3ff69ff92ff40ffa1ff85ffbfff73ffbbffa9ff8fffffff7bffa1c470ffadffffffa1ffcccaffa390ff9bff65ff48ffffffffff63a3905dff73ff8588ffff4dff88ff6598ffffff699dffa9ffb1ffd6ffa1ff70ff8bff91ffffff50b58fff55ff9bffa39cffd8ff97ffffffffa3ff917bff67ff73ffa9ffa7ff9cffffa993ff8bffffa383ff97c4ffff83ffa190ff9bffadb6ffffffff93ff83955cff70ffa1ffa9ff8fff5eff63ffcdff65ffd4ff48ffffffffff55ff71ff695cff85ffa1ba40ffffffa3ff93ff97ffa156ffff43ff59ffa1ff8f6a20ff3dff65ff9cffffffffffa320436a48ff18ff34ffe4ff70ffff71ff93ff40ff9cd4b6ffffffff515c88ff65ffb1ff48ff7b98a0ffffff4d92ff88ff65ff48ff8bff67ff9fff97ff93ffb6ffa0ffffffff496a8fff51ff7dff9bff90ff92ff40ffc1ff1cffadff8bffa3ffb1ff3bff55ff65ff69ff93ffa0ff342cffc6ffffffff8567ff9bff5effc4ff7bff4092ff61ff9fff8bff49ffa3ff8fff71ff93ff70ffff9bff51b650acdaffffffffff51509371ff8fff91ff88ffb8ffa0ff48ff7bff90ff9bffffffffff6aff568f70ff40ff83ff93ffa32cffffa148ffffff93a1ff97ffacff9b50ffb8ffd4b6ffffff4d6affffff93ff8f9cff5dff59ff9b50ff1cff24ff55ff71ffff6a90ff83ff56ff4cff88ff40ffd492ffffa1ff4cff70ff69ff5dffb8ffacffffffffffff5d8f43ff9b97ffadff45ffb570ffffff975da1ff83ff93ffffffff8393ffa140a0ff3cffffffff7bff5d43ffca23ff19ffb1ff20ff6dffb5ff3cffd6ffc648ffff48ff69ea6affffffb9ff9c63ff71ffa9ffa1ff56ffa0ff5dff49ff9bc2ffffffafffa950ffb5ff40ffacff7192a4ffff8bff7bffb6ffff7bff9bffa9ffa3ffb6a1ff67ff8fffffffffa071baffb69398d0ffffcaffffff4963ffffffffac718fff9fffa3ff97ffb6ffd4ffc4ffa1ff5685ffa7ff7dffb9ff61ffcaff83ffffffffff9b904f6aff97ff85ff24ff656940ff93ffffff905dff85ff6dffffff67b9ff2aff39ff49ff5dffa7acff18ff57ffccff55ffd0ff9988ffffff9da1ff92ff8898ffffa3ff35ff25ff65ff5dff85ffff9356ff4dffffff6151ff885cff9dff3dffffff8569ff56ff99ff8fff65ff619bffffff4dffa1a3ff9dffacff657150ffff61ff71ff6334ffffffff65539bff92ffffffa5a3ff85aaffa7ffd8ffff92d0ffc2ffff97a4ffccff71ff8fffb6ffff88ff65ff6d9848ffffffffb99763ff67ff73ff12ffa3ff71ff8fffffff4dffb997ffa3ff9bff71ff8f6ab8bc3affffffff53ff5d88ff4373ff5fff6aff95ffffffff47d3437bff4aff39ffb6ff65ff71ffffffff434792ff83ffa1ff4cffffffffff67436a48ff4cffc5a0ff22ff53ff40ffffffff8fff6aac43ff40ffb1ffbcffa368ffffff4a5198ffffff5da1ff51ff53ff35ffb1ffa3ff22ff47ff7dff98ffff67bcff4affff4fc5ff4cff713193ff8bffffffffffa3ff7b6a43ff3dff57ff47ffafff35ff83ff73ff52ff61ff8bff4fff3affd4ffffff5d88ff92ffb1ff65983cffffffffa16aa0ff88ff53ff61ff5dff52ff18ff685cffffffff917b92ff88ff5dff3cff20ff5eff8bffdaff5fff34ff4aff9cff95ffffffff8b714fff6dff73ff5fb1ff5348ffffffffa383ffa1ff487b4c4dffffffffff5c48ff558367ff7bff71ff4affa9ffffffff91ff557bff8348ff4aff3aff67ffa0ff40ffbaff4fffb8ffa3ffffff9367ff5d88ff9847ff95ffffff5d88ffffffff41ff312e43ff34ff1aff32ff2cffffffff6db1c8ff5c18ff9cff3948ffffffffa388bc406affff91ff8b65ffff48ff67ff3affb14c69ffffffffff3abc40ff486aff4cffffffc8ffa36a95ffc5ff99ff9dff69ff35ffffa5aaffd4ffc2ffff9fff6398ffb8ff45ff4aff53ff4fff4dffffff53ff7b9fffa3ffffff5f6aff518fffb3ff99ffcfffa5a1ff55ffffffffb3ffafa152ffc7ffb5ff6dff91ff67ff55ffacffff5fa5ffff40ff1cffacffa9ffb8ffcfff988fff61ff71ffffb3ffa9ff689392ffffffffa19f5fff47ff51ff67ffa0ff4fff1cffccff4affa5ffafffc2ff3dff4cffc5ff928885ffffffffffffa58f85ccffb892ffff396aff8bffd4ff91ff49ff55ff4aff41ffdaffa9ffa3ff5cff9cffffffff65ff6aff2620ff48ffcfff4ac8ffc2ffd4ffffff8f519cff45ff52ff10ff18ff47a0ff14ff3cff08ffffff6352ff6598ff73ff7dff34ff4cff4054ffffffff6d63ffa9ff719cff85ffffffffff43ff493caa68ff26ff36ff34ff54ff67ff3aff4cff7dff4fff61ff40ffbaff51ff93ffffff32ffb1ff8552ffc7ffacffb5ffff4d61c86a70b2ffffffff8fac93ffbcffa1ff85ffdaff49ffcfff4dffaaffff4395ff8bffffffff43548fff95b8ff91ffffffff954336ff3dff3cff31ff71ff3bff4dffff55ff4d9bff39ffb9ff7dffff5fff8fff63a1ffffffff9543ff8fff9bffb1ff5eff52acffa393ff8368ffffffff8fffa14395ff2affc0ff71ff9bff39ff97ff7dff61ffffff9dff93ff69acffaa52ff63ffff365440ffffff405dffa3ff95ff45ffa5ff61ff5fff4dffffffffff5fa19593ffadffffff5d40ff52ffffff4163ff5d54ffa5ff5fff65ffcc8f43ffffa1b1ffc5ff99ff71a0ffff7bff97ff5fff8fff65ff47ff99ffa5ffa7ffff61aaff3bff95ff53ff57ff73ffffffffff5f6a25ff67ffccff61ff73d6ffaab8ff5effffff9769ffafff93ff85ffa5ffb1ff3cff5fffd0ff57b5ffffb183ffa1ffffff63ff9331ff69ff71ffa9ff85ff47ffcfff95ff5effffffff7b6947ff97ff6ab8ff2cff10ff32ffffffff43472654ff57ff7352ffffffffff7b4755a4ff9fffb2ff53ff73ff5fff9d91ffffff995dff41ffa7ff9bffafffb8ff95ffc5ff5fff53ffff4769ffbaffffff675128ff57ffaaff73ffffff93ff4d1c5effff69ffb1ff85b5ffffffff9585cfffb9ff6991ffa1ffffffffff712aaa7bff8fff93ff63ffb1ff83ff73ff97ff9b5268ffffffffff435195ff5dacffffff7bff5dff55ff95ff53ffb1ff52acffb2ffffff7b45ff3654ff9fffffffb252a1ff83ff73ffc6c0ffffff2a85d0ff9740ffffff63ff67ffd03aff52ffc8ff34ffb1ff545092ffffffff67ff7b5195ff27ffb6ff47ffa3ff63ff53ffffff5565ff6a69ff7dff4affffffffaa5285ffa3ff95a1ffc6ff3dffffffaa92ffa3ffa4ffbcff91ffffff40ff52b2ffbc2cff8bff8fff4aff4768ff73ff5eff97ff20ffffff8343ff6aff4dff85ff71ffffff5fff43ff4d6affff6571ffc2ffc6ff26ffa4ff4a95ffc5ffff65ff71ff6aff55b1ff52a024ffffff47ff5143ffffffff54ff9343acff7d67ffc8ffceffb6ffa0ff65ff4dffffff516795ff4affa4ff49ff83ff97ffa1ffffff67ff6343ff83a3ff8bff55ffffffffff48435463ff51ff5fff0eff57ff53ff2cff41ffceff50ff52ffff4983ff91ffaaff35ff65ffa18fffc5ff71ffffffa7ff5fff676affff49ff5fff6771ff35ff55ff4aff97ff8fffffff936aff53c5ffffff677da9ff73b1ffffffffff55ac718bffa9ff51ff73ff83ff97ffadffff6aff8fa3ffa4ff95ff619b9cffffffa1ff8549ff34ff57ff63ff55ffffffffffff8f3b856aff1cff55ff2fff27ff45ff31ffff63a1ff732aff39ff47ff3cff54ff4a48ffc2ff43ffffff51ff4393ff85ff633aff7dff92ffaaff9bff10ffffffff63a085ffffff438fff71ff8593ffff67ff4354ff7bffff934aff7dff9bff92ffaa40ffffa1ffd05056ffffff85ffa325ff91ff47ff8fffffffffff56365f85ff7bffffffffb16a95ff83ffc6a0ff9740ff57ffff63ff7bff67ff57ff43504cffffff9b95ffa7ffa5ffa9ffbfffceffb1ffff7bff63ff61ff9bff73ffa9aaffc2ff83ffffffff8f97ffa18556ffca9044ffffffffff525c7bff73ff6dff88ff99ff51b2ffceffd6ffcfffb1ffff63a3ff4affc3ffa5ff90ff56ffffffff98a363ff7ba0ff97ffffc2a4ff50ffb6ffffff63ff9528ff5fff90ffff4fff5fff9fffa4ffa5ff6dffafff43ff4cffffffff5f4cff5643ff538fff9bff39a1ff50ffffff5fff6aff47ffb3d3ffacffff47c5ff55ffccffa5ffffffff6dffa1b863ffc3ff98ffacffa58fff71ffffac9b92ff8bffffffff91b6afffb1ffacffa5ff6dff4cffffc6ffac92ff9dffa3ff7bffffffb8ffac639bff9fffc497ffffff53ff4798ffa1ffa3ff97ffffffac619bffa9ff39ff598885ff57ff83ffffffff9d5fff596aff88ff53ff85ff7dff8fff98ff50ff41ff35ff4affffa3ff4aff5f47ffffffa7a0ffcdff31ff88ff24ff4a56ff4cffff43ff9bff3bff2fff5cffc5ff71ff52ff73ffa9ffbfff98ff56ffff884affffffff95ff44a06aff98ffc4ff56ffffff95ac88ffffff676150ff6d2affffffff9b6198ff683cffffffff92acff3c68ffa0ffff6788ffffff3a6750ffff6aff92ff8845ff53ff6dff4c1251ffffff44ff686aff88ff35ff47ff4affff4056ff41ff52ff12ff4c0fffffffff61486aff4cffa0ff47ff56ffbcffa4ff50ffffac97ff91ff3dff6dffd0ff7dff9bff98ffff6788ffff47ffc58357ffffffffa08fff836aff88ffc5ffa4ff97ff8bff73ff4affa9ff98ffc2ff92ffffff92ffa044ff50ff40ff88ffacff8fff95ff41ff4aff32ffffff6affbd68ff50ff98ff523c51ff9fff455dffffffa485ff97ffacffff6dff97a3ff9bffc2ffb3ffffffffff3d44ff3bff68486aff88ff59ff35ff23ffa0ff71ff9bff98ffffff83a0ffbcffc8ff98ff8856ffffa04cb1ff506393ffff53ff63ffffffff3c6a63ff97ffdaff34ffa4ffa0ffafff73ff71ff83ff44ff50a3ff59ff55ff61ff5fffffffffff8bff97633cff6d6affff6d88ff91ff26ffc8ffb1ff85ff5cff73ffff3bff3c68ff50ff98ff45ff39ff61ffff495fff59ffffffffff5961213cff5f47ff53ff4a48ffffff3a92ffffff8843ff49ff3aff14ff2bff31ff59ff68ffff437dff52ff906aff32ff4aff98ff71ff73ffff5fff88ff83ff92ff5051ff535dffffff5fa1ff51ff50ff88ff7dff3aff29ff59ff55ff3bff53ff5795ffffff4aff2aff6a48ffffffffa1ff83a448ff683cff14ff32ff92ff90ff5cffffff61ff883c3aff22ffffffff90476350ff39ff24564dffffff93ff5951ffffffff4f477bff688fffc4ff90ffffffa9ff9dffa3ff85ff597bff53ffc4ff4cffa5ff73ffff5690a1ff6dffffffff4355ff4dff28ffffff3b5da0ff52ffa1ff39ff596affdaffff4fff5dc8ffffffa3ff91a44cff9dff51ff93ff90ff6dffc497ffffffa49750ffd4704e96ffffff8367ff6dff61ff49ff4dff69ffabff65ffb3ff8bffffff85ff8fff92ff98ff99ff972e39ff96ff54ff3bff28ff73ffffffff498350ff4dff73ffadff96ff28ff3bff59ff272bff57ff7bffffffffffff3967ff8f56ffa7ff8389ffa4ff4dff85ffff837bff65ff99ff10ff972effa3ffda47ff4fffacffff4fff5eff61ff8fffff65acffcaffc2ff9cff83ff889bffffffff8d6d2eff28ffaaff69ff65ff67ffcaff20ff92ff47ffff70ff47ff694fffacff2affda71ffff48ff49ff43ffaaff92ff88ff73ff9dffa3ffa4ff45ffb0ffffff67895dffff67ff6965ff28ffabff96ffbdff4bff4dff99ff85ffffff694997ffff3554ff4fffacffffffffff694f85399bff7bffffffffff8d4970ff69ff93ffb967ff7bff6571ffff97ff542b34ff24ff6affffff68ff413dff47ff51ff4cff61ffffff4198d5ff31ff89ff7dff83ffff61ffb8ffbb99ffff8b9cff57ffb0ffffff7b97c1ffffff7b8369ff67ffffff8f85ffa1ff8bffff9fffb0ffa0ff49ff8f7bff9cffff7bff93ffa151ffff8fff9889ffff93ffb0ff98ffa1ffa7ff48ff68ff9fff8bff92ff7b40b5ffffffff63ffb8ffb0a199ff97ff93ffffffff71ff9b50689cff24ff4cff85ffffff694096ffffffff5747ff9b97ff9cff63ff7198a3ffffffff9d7bff676aff97ff8fff2cff85ff93ff40ff50ffffff7ba5ff5dff99ff93ff8fff9bff48ff68ffffffff9b61ff68ccaaffe4ffd8ffffb9ff97b8ffff8fff9dff97b192ff8bff9fffffff93ff50689cffffff7bff40ffccff509296ff24acffffffffa7ffa363a1ffff7393ffffffb0a369ff20ffffad65ffc3ffb3ffa5ffbaff51ff57ff4cffffb0ffa3ff98ffcaffb8ff92ffffb099ff68ffd2ff5567ff9bffffff4facff90ff67ff9fffa78588ffffffffffff8d6d689cffa08fff92ff97ffb0ff9bff61ffffff40568bffff50ff7d73ffffffffb092ff7d99ffa3ff9c67ffff65ff8fff6dff97ffb3ffb0ff557bffffffac50ff56ffb1ffb5ffa3ff28ffffffff47ff519667ff61ff89ff4bff3fff5effb0ff9b98ffffff6aff47afff7dff40ff50ff9bff55ffffff43a4acff83ffff4bff486d68ffffffffb06789ff83ff9bff73ff8fff2eff61ffa4ff71a0ffffff55ff8bff96ffacffb3ffa367ff6d8893ff49ffff6aff6dff55ff4cffffffff6d3dff4768ff6571ff59ff8dff4fff5eff61ffffffffff686aa348ff50ff73ff71ffbd5dffff8bff4fff7388ffa0ffffff8bff9789ff88ff7b494dffffff40ffa9ff8d67ffb0ffffffffff5d7dff476aa4ffaaff96ffc0a3ff65ffa0ff68ff55ff9bffff67ff40ffa371ffffffff93a0ffa448ff40ffff6d68ffe2ffbbff49ff8b7b69ffffff48ffa0ff988bff71ff6dffffffff9371ff5696ffa0ff61ff8b67ff68ffffffffa7aaff4dff476affa9ff9bffac7bffff8d8885c63aff4affffffffff4d55ff4963ffff8d6dff2effff7167ff57ff4fffc2ffa7ffa5ffb6ff69ffffff49ff6789ff56ff65ff9fff96ffa1ffb3ffacff83ff6dff4aff85ff9bff4f88ffffffff93ffaa96ffc6ffbeffcc2eff5568ff6a48ffffffff498f56ffaaff96ff39ff48ffffffff6399afff96ff8dffa1ff49ff69ffadffa9ff6dff85ff9bffaaff39ff4a88ffffffa393ff34ff56ff6affa1ff49ff22ff69ff2aff32ff39ff4ab040ffffffffff56672e48ff34ff6aff49ff4bff73ff83ff12ff4fff41ff16ff22ff14ff32ff4a54ffffffb3ffaf93ffabff8dff56ff9bffa3ffbaffffff6d99aaffbeffffff8dbeffacff97ffff47a3ff39ffb9ffb5ff68ffaaff6d48ffff40ff69ffa3ffaa4aff4dff9f70ffff65ffffffffffff6967ffb92e32ff3bff4dff6192ffffffff4f9989ff8588ff34ff6dff49ff83ffff8370ff68ff98ffffff85ff9343ff97ff54ffa1ff9856ffff8fff4365ffff88ff98ff89ff41ffafff68ffa4ffa1ffffff8faa6dff83ff70ff97ffca8dffffff8fa5ff6dff93ff7bff89ffff8998ff83ffff5668ffd4ff97ffdaffcaff70a9ffffffffff2e697bff3f47ff56ffffff568561ff68ff65ff83ff89ff889b48ffbaffffffff858fff88ff89ffff6392ff4bff93ff98ff2bff18ff54ffffffff99ff8faa4939ff97ff4fff9b2effffffff56a367ff5dffffff85ff8843ff6563ffbfffacff4fffffff61ff56aaff6539ffff612b3450ff24ff6a26ffffffff93ff856147ff9bff6dff39ff71ffff4dff8565ffa1ff63ffffff96ffa367ff7169ffffa3abffffff8563ff69ff67ff57ffacff9bffd8ffb6ff4dff71ffff2a51ff65ff5dff61ffff47ff63ff39ff8dff71ffa1ffd8b0ffabffffff71a3ff61ff63ff39ff65ff56ffa1ff68ffb6ff5d1610ffffff3fff5d73ff69ff63ffffff8363ff9bff98ff8dffb061ffabffd8ff16ff5718ffffffa3ffa7ff68da2cff32ff55ffb8ff6aff1cff24ffffffff8d4da3ff88ff43ff5dff83ff69ff93ff85ffff935528ffffffff5985ff93ff833fff45ff51ffa5ff2aff23ff55ffff6aff65ff63ff68ffbaff968fffc6ffffffff856a9fff6dff96ff63ffbaffabffa5ffa9ff8dff3bff4967ffffffff67a5ff4385ff93ff83ffff67ff69ff93b0ffff93acffb961ff71ffffffffff71ff8351ffa9ff69c0ffb0ff88aaffff3f67ff55ff98ff973940ffffffff49893dff97ff43ff88ffff4363ffabffacffff6165ff2b34ffff85ffff88ff3950ffd6ff89ff71ffff8d68ffabffacff55ffffff99ffab92ff8dffb5ffa5ffffa1ff2e98ffafff40ff83ffffff895dff6788ffff6768ffffac5547ffff6dff71ff83ff8fff67ff5d65ffffffffff432547ff6832ff4d6a483abcffffffff85a48fffffffff938f9cffb8ffa1ffb1ffaaffc5ffffffff67b08dff65ff25ff6aff51ff2e54ff8ba0ff14ff7dffbcffc4ff96ff92ffffffff486765ff57ff93ff4dff8bff73ff7bffffffff575e41ff4d51ffa3ff4f98ffffffffffafff7da38d9cff6dff9670ffff67ff63ff48ffffff2c486affffff414332ffff6771ffffff2c6555ff73ff69ff9268ffff8dff69ffff515dffbcffa9ff57ff8bff41ff5eff3cffffffff578dff545198ffff5d68ffffff8f4165ff96ff484affffffafa1ff93ffb3ff8dff98ffc3ffaaffb9ff8588ffffffb13cff4affc6ff96ffff8fffb9ffc448ffabff2cffbaff2eff5eff57ff73ffa5ffffff4871ff8fff2eff73ffb6ff2cffaf9cffffffff4871ff638fff93ff8dff14ff4fff5eff54ff5dff20ffffff5d3c51ffff636aff24ff34ffffff47ff489cffa1ff9dff73ffb5ff7bffff5db9ffbdff99ffaaff4fffc6ff9fff85ff4dffffffff5d408f6affffffff83934051ff24a4ffff8f9670ffffffffff6d48a48dffffff8f4865ff4bff1eff14ff4fff2cff92b8ffff8dffcaff93ff6dffffffffc35d8dff4fffb1ffd3ff31ffdaff8bffc6ffc5ff63ff6a40ff4dff32ffff8dff6534ffbaff96ffccffb8ffffff8f6554ff2ea0ffffffff6aff3c6d93ffffffafff8bff9399a0ffb8ffd8ffffffa3938dffc7ffa5ffffff7bff5dff3c4092b0ffffff5dff63ff6989ffff4d6dff1eff14ff32ff34ffbaffb3ffa5ff39ff9fff57ff65ff85881cffffffffffff4b92ff8f6dffa36aff8b68ffffff5d92b0ffb6ffccffc5ff5effa7ff51ff8dffff8fa0ff34ff4fffc2ffff5d88ffffff48ff8963ff7dffff4973ffa0ff71ff25ff96ffa5ff51ff65ff6da1ff43ffffffffa73c98ff43ffa0ff4cffffff7b9848ffffa0ffa3ff4041ffff6788ff6dffff47ff57ff48ff9cffb5ff98ff2eff73ff886893ffffffff47487bffa5ff96ff28ff3cff43ff49ff51ff4fff55ff63ff88ffff88c2ff61ff6885ffff65ff47ffffff93ff4847ff88ff8bff3b4fffb3ffaaff3fff8dffff6857ffa0ff4c69ffffff656dff49ffff85ff5d88ffa5ff69ff28ff6affffa0ff88ff98ffff98ff8847ff55ff3dff9248ffffffff89ff936a63ff65ff6dff73ffff8bff92ff93ff65ff8820ff69ffffffff2f6a7bff731468ffffff8588ffc44c4d3affffff6dff4fffb088ff57ff20ff6affffffff3dffa13cff7dff49ff65ff88ff734d68ff8fff31ffa0ff4bff34ffffffff6d988dff83ff92ffff6dff49ff85ffa4ffb8ff8fffa5ff71ff7bff3cff57ffff4fa0ff20ff5eff68ffffffff63276d65ffffff83881eff2c1c48ffffff47a4ff3cff20ff2cff24ff68ffff8fffaa6affb0ff9670ffffffff98482eff49ff5dff7bff43ffa3ffffffa0b06aff0aff20ff6dffff41ff48655426b2ffffffff8f6aff96ff56ff5185ffffff43ff51a1ffaa92ffa9ff4cffb2ffd2ff7dffc6ff83ff4aff89ffffff83afffaaff4aff56ffb6ffa3ff9bffd2ffb2ff4cffbaffa5ff8b3fffffffffa7aa9669ff54ffffffff8f6385ff9bffa1ff4cffc6ffa9ff83ffbaff3cff73ff4dff69ff25ff49ff54ff5effffaaffa58bffffa7ffb1ffab8950ffffff4cff9b8fff89ff92ffc620ffffff5dff6a43ff63ff4cff54ff39ff89ff9228ff9cffffff858dff93ffc0ffd8ffff9bffc0c6ffffffff5d6a93b2ffffff55ff7d63ff69ff5eff6dff43ff73ffafffb2ff67ffffffffac55ff437dff8393ffff8bffa39bffffffffff51559357ff43ff67ff6aff63ff498f9cffffffff51ff6aacffa3ff4093ffff65ff5dffa385ffb9ffffff5dff55934dffff4769ffaaff5e96ffffff9bacffc2ffe8ffd2ffaaffc6ffff4dc0ff97ff8dffa1ff57ff519268ffffffffa17da3ff8bff71ff7bffb5ff6dff96ffffffff3b43ff97ff67ff6d85ffb9ffc6ff57ff7bff3cff7dffa18fffff71ffc3ffabffffff7dff4755ff73ffff6967ffaaff9dff3bff71ffffff99ffb17bffa7ffabffbdffaa6aff3cacffa9ff9fff8dff61ff5792ffff69ff85ff97ff9bffa3ffff6da1ff3bffe0ffb6ff9cff49ffffa17dffbcffffff49858fffffff8f35ff3967ffffff96ff41435168ff4cb8ffffffa393ff8bffb5ffacff7bffb1ff9dff9bff56ffffff93b3ff47ffaaff4dff97ff3cff63ff51ffffff47ff6d5d50ff57ff4cffff9356ff54ffffff63ff9fff56ff93afffbfff8dffa5ff39ffb1ff41ff5440ff2892ffffff6d5da1ffb6ff49b0ffffffffa17b83ffffff35ff47b6ff97ff99ff51ff56ff2cffff97a1ffb3ff96ff85ffffffff976385ff6affa1ffa9ff678f49ff65ffffffffffb3ff8fcdff96b2ffdaff8bff6a5dff49ff54ff85ffbaffa1ffffff89ff4a71ff7bffa1ffadff85b1ffffff8f61ff85ffa1ff54ff6aff69ff7baa40ffffffffffff40b2b37193ffaaff7bff97ff85ff99ffffff57ff63ff67ff6aff99ff40afff97ffceffa4ff24ff61ff71ff9fffa9ffffff3d67ffffff63b2ff6a9cff7bffcaff99ff9fffbaffa993ffff54ff63858fffffff93ff438fffa7ff97a1ffffff4193ff4dff40ff69ff85ff89ffa1ff324c6dffffff93ff54569ba0ffffffff6199ff65ffb1ff3dff83ff49ff54ff6d5dffffff2a3d41ffb9ffabffa3ffffff3fffa3afffa1ff93ff54ff5556ffffff65ff5d6dff49ff69ff67ffadff57ffa3ffff6d06ff4affffff83ff49ff40ffa3675671ffffffb697ffaaffabff3aff41ff4dff7dffb3ffa7ffc2ff92ffadff9dffa1ff73ff69ffa38dffffffa199ff71ff85ffffff67ff51ff975dacff93ff57ff47ffaaff73ffffffffff47b0835eff61ff67ffb8a3da9044ffffffffff3c678fff9070ffff7bff8f85ffff59a1ff9bff93ff35ff98ffffff7041ff71ff4cff1fffc1ff14ff12ff34ff97ff55ff4063ffff9fff99ff8361ffffa16dffff834affffffff5593ff85ff5192ffa1ffff344fff4bff45ff21ff4cff24ff70ff61ff83ffffffff343fff3dff2f61ff48ffa1ff31ff41ff1cff68ff90ff70ffffff8b614aff4540ff4dffffffffff93ffaf898b99ff85ffa5ffa1ffbcff4aff73ffab88ffffffffb093ff8592ff98ffffffffa0ff968f70ff8bff98ff8dffc4ffff618549ffff7bff51ff97ff89ff8bff3fff22ff3aff2cff31ff6a40ffffffffffad9367ff6889ff40ffb3ff4dff8588c656ffffffff9867ff8fa5ff6dff97ffffffff4d8592ff7dffa1ff6dffff858fff8b6affffffa7a1ff85ff6788ffffffff61ff9799ff7b63ff59ff39ff1cff71ffffff889d67ff2cffc4ff57ff70ff8f47ffffffff9963a1ffff9770ffa5ffbdff57ff8bff9bff8fff35ff614cffffffff73a1ff9092ff8bff98ffffffff6135ff858fffff7b98ffdaff3fffc4ff97ff73ffa1ff51ff9049ffff9063ff9bffffff63a1ff85ff678856ffffacff90ff88ff98ff8bff97ff8fffff986dffc4ff4bff9fff49ff28ffffff9b8861ff2affffffff9088ff7d63ff59ff6da1ffffff47ff4cff34ff3c8f704fb8ffffffff8d71ff8f63ff55ff88ffffff6dff8344ff5067ff40ff59ffff4d7bff4affffffff4b93ff7067ffff8f2fff4d41ffffffffff83633c41ff594fffffff8f43ff3fff4d61ffffff837bff85ffa1ffffffff719693ff85ff92ffc0ffb0ff7bff98ffd2ff31ff7dff59ff70ffff7b1dffff63a140ff4dffa4ff73ffffff8361ff7bffffff8d43ff7b67ff31ff2cffa1ff73ff9749ffffff67858856ffff41ffffffffff414370ff9396ff978fffb9ffc2ffb6ff31ffa0ff4dffffff4dacff49a1ff45ffb0ffff3c7dffffff413c59ffffffff1a3f41ff4dff3bff7dff4f6d6affffffa1ff8f7bff88ff6dff31ffadff29ffffffc6ff7d93ffa1b0ff97ffc4ffffffffff7b5612482cffffff7dff8f4361ffffff498f35ff28ffff89ff93ff7bff97ffa1ff8f59ffffffa1ff31ff4140444cb1ffffffff977d93ffff718fffb9ff9bffff93ff9dff9bff97ff28ff8bffa18dffffffff67afff4d99ff85ff9388ffc4ffa5ffffffffb3a4ff57ff9961ffa1ff7bff97ff71ff6dff68ffff896798ffffffff9356ff8d90ffffa1ffbd88ff85ffff4798ffb6ffffff5170ff93ff8fff7dffadffc3ffb1ff9dffa5ff45ff4cff2cff8dffffff4f9bff8f85ffc4ffb661ffffff967368ffffffffbe41ffb5ff9d93ff8dffa5ff45ffc4ffbdff7dff4cff83ffb667daffabffffafff98ff93ffa1ffff83ff6771ff85ff2cffabff48ffffff938963ffffffbcffc36dff888db2ffffb8ff70ff93ffc4ffc0ffbcffffffff93b056ff41ffffff7dff8f63ff4fff6748ff26ff57ff1cffffffff6d833fff4dff85ff9dff2868ffffffffff632fff3448ffab43ff5170a4ff89ffffffffafa1ff47b0906aa3ffffffff447bff732fff97ff4fffff3aff34ff98ff96ff41ff43ffffffa3ff96ff564368ffffff47ffa3af90ffe4ff7dff73ffffff3aff3450ff1cff2cff6aff48ffffff473a68ff4fff98ff7d1effffffff6aa368ffa024ffffff8fff8855ff47ff23ff3bff73ff59ffff5598ffbdff7dff3aff41ffffff4aff3b3dff3aff59ff34ff6a40ffffff28ff40ff6aa0ff7dff47ffbcffa3ffac44ffffff48ff613aff40502affffffff6a2f71ff7dff97ff67ff4fff88ff513193ffff6dffff97ffffffffff3b43a46aff35ff56ff67ff4f96ffb6ffff7ba0ffbcff41ff6d8fff2bffbeff73ff51ffffffff56ff47a397ff517dff89ff9070ffffffffff98a7677bff97ff4aff49ff6dff8fff4fff55ffffff47a1ff8fff90ff2843ffffff6a3bff4aff43ff7b34ffff47ff41ff3cff90ff6d70ffffaf61ff3185ffffffa3ff90ff70ff7d43ff8bff83ff48ff88ff73ffffff9047ff9fffacff8961ffa0ff98ffffff477bff61ff8bff63ff97ff7349ff714d5d4ea6ffffffffff671dff398d50ffffff6d67ff3fffffff7050ffa48348ff1eff59ff2affff67baffacff68ffffff7bff67ff71ff53ff39ff3fff3dff4350ffffff85ff67ff68ff98ff6dff89ff69ff4d39ffff85ff6dff6771ff914865ffffff4d7bff53ff71ff67ff83ffd0ff70ffa4ff5fffffff4d7bff67ff5f85ffff67ff7bffa4ff85ff5f43ffffff8950ffa4ac47ffff436aff24ff5cffffffff6747ff704fff41ff20ff98ff65ffffff67ff7b5effbeff99ff35ff9dff1aff70ff22ff9bff04ffff7bff6792ff96ff20ff8550ff2436ffffffffb07b9bff89ff22ff4aff73ffa6ff85ffffffff5263ff61ff67ffb3ff4348ff36ff40ffff54b092ffffff43a7ff6dff47ff97ffffff7147ff9773ff89ff39ff24ffffff9d48ff97ffa367ff9fffbaff36ff418dffffffff5d97ffa3b0ffff5492ff9fffa4ff99ff9dffa6ff04ff96ff68ff24ffffff40ff5590ff7052ffffa648ffffffffff914870d0ff92ffc4ffa6ffb0ff362e83ffffffffffffa77b31412aff28ff2cff67ffffa74fff8dffa6ff9bff39ffadff85ffffffffff9b7b3191ff8dff89ff28ff3948ffff7dff8d2eff24ffffffff47ff417b40ff85ff71ff67ffa4ffacff61ff4dff2eff24ff28ff2cff6836ff59ffffff3f41ff4bff48ff4d346affffffff525dff85ff6740ffff83ff5d54ffffa64aff2eff9bff53ffffff35ff2c1aff67ff2eff6dff52ffc4ffff55ff67ffa668ff1eff83ff4a48ff6165ffffff992effffffa3ff6754ff97ff39ff9fff98ff2aff61ff73ff27ff3fff4fffffffffff99a7ff678341ff4f7034ff1aff5fff24ff28ff5cff68ffffff8563ff67ff53ff98ff6dff65ffffff67beff2250ff73ff61ff5fff5cff24ff6836ffff85ff67ffffff6352ff4fff7dff73ffff85ff8d61ffff43ff4167ffff85ff675f47ff6dffffff61ff67a6ff97ff52ff91ff43ff7dff69ff5465ffffffff5da3ff99d0ff7bff67ff89ff92ffa683ffffffffffffb9bdff85daffbe92b8ff70ff89acff5cffcaff684826bcff3cffffffff73ff678998ffff89a0ffa7ffafff91ffff677dffffffffffa549ff3db03c70ff34ffff91ff48ffa0ffffff3c8d7083ffacff20ff96ff95ffffffff67ff61ff5e98c4ffb0ffb8ff9cff83ff7dff91ff69ffffffff8b69ff854852ffafffa0ff34ffffff8bff5eff67485465ffffff43b0ff3cff68ff5fff83ff7bff85ff2eff2cff34ffbcffa4ff526affffff7dff83a3ff8bff73ff71ffff719dff55ffff8349ffabffff719fff53ff40ffa5ffbcffa7ffffff5cffbf89ffa1ffffa3ff7bafff2eff6dff7dff73ffa4ffffffa58370ffa9ff53ffb899ff96ffffff53ff7bff5dff5cff3fffaf47ffff4d7dffabffb9ff54ffacff9fffb891ffff9685ffffff657bff4fffa1ff8dff43ff53951cb2ff4cffffffff6d71ff85ff5dff9263ffff5d67ffa0ff4affffff5d43ff63ff67ff55ffffff5d55ff48ff50ff4a3fff53ffffffffff352843ff52ff505dff4854ffffff4163ff43ff534dffffff43ff5c5dff48ffaaff9ca183ffacffffffff996d4bff4dff50ff97ff8bff9cff71ffffffff85ff7b5fff8392ff9cff71ff95ff50ff9f52ffffff487b55ffffff9952ffafff4bffb9ffa5ffadffaaffb2ff96ff8dff29ff24ff40ffffa6ff7bff996dffa4ffffffff487b3555ff95bfffff8b61ffffff8555ff52ff3dff63ff2fff43ff39ff29ff53ff61ff95ff10ff69ff24ffb03bffffffff5453997dffffffff5d54ff553dff29ff41ffffffac48ff5d85ff53ff24ff956765ffffff7bff5d4dff54ffaaffff6736ff71ff39ff34ffbcffff24ff2a40ff61ffff4d95ff97ff29ff9bffffffff634d1f48ffffffff4b7b25ffa9ffd0ff89ff8bff8dff40ffbaff95ff83ffadffff5db0ffff955cff20ff24a1ff55ffffffff4da363ff4bff83ffff63b0ff54ffffff2a43ff6340ff9b7dff91ffffffffff5d7b3d63ff24ff3bff55ff7dff10ff28ffb6ff3cff36ff20ffa3ff29ffa62cffffff63ff3dffa123ff2c856affffff9753ff71ffffffffa36935ff3cff85ff43ff53ffa1ff54ffffff5e90ff68ff494dff71ff5c5dffffffff5fff697bff67ffaf92ff8bff89ffa0ff4dff61ff5dff71ffa3ff85ffffff975eff68ff89ff8bffafa6ffcaffb2ffa4ffffffffffffff5552b8927bff89ff5fff432a6affffff614dff67ff43ff533c48ff3647ffffffff7bff5fff40414aff32ff28ff96ff18ff5cff4bff67ff1effd0ffb2ffffffffff357b9569ffafff67b0ff36ffff99ff95a1ff92ff7dffd2ffffffffff4369ff851e41ff9550ffffff85ffb3ffaa95b8ff474c44ffffff97ff92b1ff70ff8bff9bff41ff91ffb2ff99ffff67a3ff52ff24ffff484dff96ff61ff5dffffff4363ff4dff55ff4affff4461ffa0ff5cff59ffa4ffffff5985ffa15dff36ff24ffffffa163418dffacffff85ff97ff70ffffffffafa38dff89ff9948ffa4ff71ff39ff36ffff98ff70ff48ff5cff5f4fffff6341ffffffff49ff4367ff6170ff4dff5dff63ff5fffa183ff52ffffffffffffff436352a1ff85ff4fff97ffffff438567ff7dff3bff4dff5f48b8ff5cffffffff3c90855dff36ff509247ff95ffffffff3b2cff28ff3448ff59ff1cff0cff0fffa0ff36ffffffafa1ff26ff89ff34ff9dffc4ffceff5dff95ffb9ffb2ffc1ffa3ff59ff96ffa0ff91ffffffff5548ff5dff36ff9568ffa0ffc4ff344dffffff43ff5fff619285ff24ffffffa195ff4370acffffffff447bff48a1ff99ff71ff52ff59ff34ff26ff3bff47ff61ff39ffffffffffa3ff495dff95b8ff48ff39684dff67ffffff2c1a85ffffff7b91ff97ff95ff8dff3fff63ff9bffffff9b47ff594fff96ffff95acff85ff48703cffffff955fff28ff47ff3dff59ff4fff3fffffff41ffada1ff8540ff67ffffff417bbcff4bff0effff7bff3470906affffffffff673270ffffffff1a3f21ff313cb8ffc6ff36ff24ff40ffffffffff99ff9163ff674170ff5fffff953fffc1ff08ff92ffa4ffd4ff34ff59ff28b0ffffffff5f0e852cff1eff5cff44ffa04c4effffff90a3ff7bff71ff92ff9bff61ff24ff67ffffffff50ff7083b0caff5cffffffff9970ffa39cffbcff92beff85ff44ffffb0ff8dff5db2ffffff618b98ffffa3ff7041ffacffb8ffffffffff618b4fff5dff67ff532eff39ffcaffffffff90ff705d49ff673cffffffff3bff8bff39ff67ff2f364f54ff55ffff285cffffb24447ff20ff95ffffff61ff673dff55ffb265ffffffffa46795ffa1ffafff61ff7dff9bffaaff4bff9fff47ffffff7bff978b4fffffffa39cff89ff9bff9fffaaffb0ff47ff44ff3cff41ff0cff85ffffffff679597ca50ff54ff5fff284c62a2

private lemma ok0 : checkCert 0x200000000000000000000000001210004000040000000000000000000001 0x4000c5449040000000000000000000000000 17955 10 code0 = true := by
  decide +kernel

private def code1 : ℕ := 0xffffffff539e5fff5dff64ffadff46ff4cff79ff99ff3cffffffff69ff9ea3ff9dff8bff92ffad5dff23ff39ffafffa5ff51ff4cff99ff59ff64ffffff6d5dff6976ff3c42ffffff5370ff439affffffffff979e5dff69ff4c9aff6dff30ff5fffffff6d9e92ffceffcaffff4fa6ffa5ffa732ffffffff5397ff35ff6d42ff4bff3cffffff9dff4f42ff92ff3fffff9d3cff30ff38ffcaffaf6bff9aff16ff5fff79ff9962ffffffff8b835fff62ff42ffbcff76ff53ff67ffffffff5fff587962ff76ff69ff83ff50ff6dff8c92ffd9ff64ffff62ffffff588fff80ff48ff51ff53ff9f67ff82ff52ffffffff8fff76a5ff6db6ffb8ffb0ffa7ffaf5fff70ffb5ffffffffbc7d4c6997ffffff5fff626dff69ff79ffffffff41ff5057b0ffadffb292ff8cff70ff58ff52ff32ffffffff9f8967ff57ff69a6ff829dffff97ff92ff83ffb0ffadff56ff76ffff48ff585fffb5ffffffbcffc0ff51ff566764ff52ff50ff629affffffffa55e79ff49ffff626dff52ff9dff76ffacff82ff48ff70ffffff708fffa7ffadffbdffc5ffc0ff8cffb3ffacff76ff48ff516799ffffffa3ff6d62ff99ff8fffbaff9fffc0ff9aff43ff51ff58ff82ff32ff48ff52ffb1ffb2ff56ff76ffffffff3c42ff51b0ffc0ff58ff795dffffffffff9f798f58ffb0ffc6ffb2ff62ff765fffffffff6b4262ff5d69ffff7dff6b7040a9ffffff59ff8967ff53ff4fff73ff48ff42ff82ff70ff9affceff95ffffffff8c48ff3867ffa9ff62ff58ff41ffffffff994fb56bffdd92ffffffff676b92a6ffd0ffb2ff80ff6dff5fffffffffffb358ff535f9eff99ff9fffffffffbc9248ffb0ff80ff70ffd0ff8267ff9affffffff80ffbcff53679fff5fffd0ffff5369ffc4ff2bff7dffff5882ffbbffff6299ff9a97ffffff80ff4867ff58ff41ff99ffa6ff70ff826dff9565ffff73ff6bff8bffff53ff8bff80ff92ff9fff4dff97ffff5fff9795ffc2ff6d35ffff67ff80ff6bff95ff9f4bffff9582ffc479ffffffffff225f2e35ff6bff9aff6dff49ff76ffaaff42ffffffff7938ffb0d062ff7dff50ffffffb062ff26ffffff9d6280ff34ff79ff4fff22ffffff4c6276ff7dff50ffa6ff9a4bffffff62ff5f76ff80ff65ffacffb5ff73ff7dff50ff6bff41ff95ffa6b9ffff9ec4ff7083ffffff3cff6267ffa3ff4fff58ff5eff5fff52ffffffff42ff876d99ff9eff95ff3dff97ff89ff31ff5fffffff8bffbc9eff8cff52ff89ff99ff4cff5effffff70ff8053ff99ff8bb3ffa7ffff9eff9aff977dff95ffffff53ff4567ff8b59ff6dffff67ff806234ffffffff8b58ff804fff4bff17ff20ff3fff5dffb3ff30ffa7ff4aff3dff7dffbcffb1ff4dffff626dff22ff48ffff4cff8b5fff39ffff58a6ffc4ff59ff9541ffffffff4f52ff4d58ff70ff7d8265ffffffffffff9e876b4c49ff9aff6dff2eff53ffffffff67c04c48ff1cff42ffb3ff7dff34ffffffff7dff30bc5dff53ff62b0ffc4ffffffff97ff674cbc70ffff4bffa3ffff9eff49ffb3ff6bffa38bff1dffb9ff95ff70ffffffff5fbcff41b0ff42ff62538083ffff5fff97ff8bff93ff95ff99ff3cff45ff4cffff5d67ffb8ff9fffffffffff536d67ff65ff6958ff5fff9aff956bffffffb0ff5380ffadffb9ff95ffa7ff1fffb1ff9affacff97ffff9f9962ffffff939582ffff8bff9559ffc479ffffffff8b9e65ff79ff6dffa9ffff6599ffffffad6bff4867ff5effff67ff9fffffff53ff588bff67ffb3ff6bffdd9eff6db8ffffffffffafff8bad9f58ff67c0ffff5dff6db09232ffffffff4d42ff655dff64ff99ff76ff62ffffff64ff5f76ffff97ff6dffa6ff9effffff3c4fff795dff89ffffffff87624fff6d65ff38ff22ff4bffffff456564ffbaff59ffffff6d9eff765f4dffffffff83ff3ca3ffad62ffbcff69ffbaffff879eff31ffff9e5fff9affafff89ffff835d6bffffffffff9eff7683ff975dff6442ff5fff7943b0ffb2ff9fffa9ff82ff52ff48ffffffff388b9eff92ffddffbbff95ff6dffffffffff8badafffbcff939279ff4bff9aff43ffffffff927962ff9eff9dff8bff48ff43ffa683ffffffffff6b9e8b52ff79ff5dff48ff43ffb2ff9aff99ff1eff82ff46ff36d0ffb3ff7658ffffffff9dff3dff622eff3283ff8cffb2ffadff8bffa6ff95ffff6dff8b92ff82ff79ffffff6d65ff79ffc1ffacffff795fff87ff43ff64ff22ff9aff73ffa9ffffff4fff65ff5f624cff8bffffff628376ffc4ff82ffb29fffffffbcff83ff6dff7dff43ff8ba3ffadff79ff9dff7669c0ffffffffffff9f979e53ff4fff82ff6dff9565ff79ff837040a2ffffff48ff9a67ff62ff73ff5fff40ffffff7d32ff4affffff4aff425dff6250ffb3ff4cffff6dff62ff57ff5fff67ff49ff9ab0ffffff4a677083ff52ffffff6d57ff5fff67ff39ff62ff4dff3dff5effffffff596742ff6dff5fb8ff9affff5e5892ffffff7d5dff45ff58ff62ff5251ffffffff977dff95ff9f67ffff584cff4dff69ffb5ff30ff8bff40ffffff9757ff83ff9aff4062ff5265ffffffff629267ffa9ff3dff45ff42ff70ff5dffc5ff7dffffff927d8bff43ff93ff51ffff92ff9379ff49ff73b2ffffffff4b33ff9fa2ffffffff2252ff59ff6765ff43ffa69effffff57499dff4fffb2ff93ffffffffff4b6249ff9e83ff41ff5fff5945ff51ffffff97657d80ffffffffff8b896567ff73ffff6579ffff6d92ff41ff4cffffffff64ff38ff97a7ff4865ff6dff52ff80ff49ff4affa6ff5dff79ff50ffffa6b9ff9affffff927dff79ff4d93ff41ffffff9eff50658bff46ff5effff977357ffc5ffffffffff626d65ff8267ffffff50658bffacff9affffff9e6541ffa9ff739f99ffffffff4a654bff93ff9aff70ff4fff43ffffffffff434a5dff5fffa5ff92ff51ff42ff5e83ff41ff7945ff62ff89ff99ffffff43ff5fff9283ff4cffffff4aff4fff5fb5ff64ff52ff6dffac65ff82ff3b9fffffff4179ff67ff4cffffffff589a4c5fff64ff80ffffffff4c9a5fff67ff9783ff4bff51a9ff59ff338fffffff8bff67ff7dff8f50ff40ffffffff4affb043abff62ff57ff4dffa2ffffffff223635ff39ff4aff43ff4d3dffff6748ffffff485dff62ff64ff43ff4affacff4d4283ff59ff52ffffffff833562ff5fff58ff7dffc3ff8fff41ff4aff594cffffff4a67ff5dff62ff5fff52517655ffffffffffffa7ff8f99ba80ff5042ff40ff93ff82ff4cffffffffff4d53b0ff70ff89ff679eff82ff9aff5fffffffff55709e8fffceffa3ffffffa3b062ffa5ff4fffff6276ffffffffff531d42ffffffff9989b09a9effff4276ff4fff0affcaff5eff8256ffff5eff8bff76ff5380ff52ffacffffffff59b380ff40ff50ff43ffff80ff43ff338fff70ffffffffff558fba99ff49ff5dff50ff6289ff48ff825197ffadffc0ff7dffffffff62b5ff6d8fff6bff87ff53ffff57ff87ff8f8bff5dffffff4062ffffffffffffff3d329ea2ff5770ff5eff4cff4fb153ffa5ff52ffff80ff8f8bffffffffa7539e69ff5197ffffffffffff3d9732709eff8cff7dffafff55ffff53ff624cffa59affffffff4d6d3fff4fffacff51ff82ff53ffff46ff4fff4cff30ff52ff62ff55ffffff539e82ff8c57ff5d9965ffff3dff2eff33ff4cff7dff5effacffa6ffffff70ffaf97ffbdff3fffff978fffcbff8cffd2ffc2ff64ffadffffff70ff50579dff4fffacffc3ffa7ffabff93ff5dffffffff6d53ff55ff499eff8fff70ff7640ffffffff6d9e805642ffc0ffffff7036ff57ff26ff46ffa2ff56ff769affffff9eff8fff4253ffffffffffff97ff8b3f70ff7d53ff6bff30ff4cffa69eff67b0ff8cffff9ac0ff56ffffffff9e97ff8ba2ffabffa9ffa5ff6bffa7ffb3ffa6ff8f80ffac32ffffffff4f6bffb193ffa5ff97ffa6ff8fff33ff9aff9dff1effffff504257ff22ff896283ffff8fff9dff99ffd2ff62ffff76a2ffd4ffffffff579e9dff5dff5fff18ffa6ffcfffcaffcbff3cff69ff8bff5eff55ffafffffffffff6d9eff434250ffa2ff4fff3267ffa5ffa7ff0affffff979eff99ffff2e57ff51ff83ffc3ffabff5fff22ff6762ffffffffff424397ff8bb1ffbaff57ff6976b0ffff76ff9eff8fff99ffa2ff97ffffffffc497ff89ff9dff519effadffabff8bff56ff8f50ffd4b89263ffffffff9eff5dff53ff62ff5142ff5eff8fff4bff9a83ffffffff95aa4279ff76ff4fffffffffff67509eff576dffffffff976d9e40ffa9ffadff5effa7ffffffffffff9a67ff4fff9da2a3ff40ffd6bcffc6ffffff6dff6792ff45ff39ff49ffff6dff42ff3953ff879eff4bffffffff50ff20ff12923676ffffb9ffa3ff9dff5dff55ff4f62ffffff389eff765f83ffffffff3862ff32ff36ffaa9eff45ff4fffd6ff9affbaff12ff99ff4251ffffffff57999effffff53ff97ff679e92ff45ffa5ff8cff95ff8bffa7ff5eff7656ffffff6d57ffc3ffa2ffb1ff69ff45ff8bff5fff97ff40ffd679b0ff9fff82ffb2ffffffffa9ffaa5697ffffff5342ff8fff43ff2283ffd8ff1effceff63ff08ff19ffabffadff89ff82ffff3651ffb3ff45ffffff67ff5383ff99ff8bff12ffaaff82ffff3651ff69ff50ff109effffffff519e3630ffffffffff9942aa8fb2ff59ffc670ffffaa48ff525cffffffffff67adffa7baff5f80ff76ff63ffb3ffffa76dff5effffb37dff73ff82ffffffffffb0ffa97da767ff46ff49ff62ff4dffb3ff6dff65ff63ff55ffb5ff52ff5fff79ffd2ffc4ff70ff73ffc7ff4cff8bff58ffb8ffe0ff9fffffffa3b0ff80ffb8ffa9ff9fffb9ff73ffb3ff63ff5f89ff5e97ffffff53ff5fbaff89ff97ff4cff70ffffffff4280ff6267ff5fa7ff43ff82ffffad59ffb3ffffffffffa7ffa38042ff62ff8367ff73ffceffb1ff59ffddff41ff82ff937d95ffffffffa583ff89b0ff9fffafffb5ffff6d5fff52ffc4ff79ff58ff5effb29dffffffff5739ffa7ff6383ffff73ff6389ff56ff82ff52ffffff53805fff51ff79ff59ffffffa763ff5fff65ff6dff48ffcaff59ffa5ffa2ffbcffa9ffb6ff52ffffffb9ff4da776ff89ff69ff4cffffffff5ea75dffa3ff657dff73ffff6db8ff82ff5697ffadffffa3ffb2ff7dffa7ffb0ff65ffb895aaffffffff5cffa370ff5867ff64ff5dff51ff62ff39ff63ff65ffb0ffffffffffb6ffb0a3ff9767ff63ff517dffffff50ff5797ff5676ff58ff62ffff43b9ffffffffb9674c9fffff6245ffff4c5fff52ff5989ffffff63ff7da3ff73ffcaff79ff56ff59ffadff65ff5fff9faaffffffffffff4a6739b0ffaa76ffffff67a365ffa5ff56ffb6ffd3ffffffff5057ff63ff652eff56d0ffe4ffffff6db0ff4c62ffffffff565d76ff65ff629fff5fffffffffffa5675738ffbaff20ff48ff4358ffffffffff49ff43ff577dadffb0ff50677083ffffff57ff4c62ff5dff67ffb6ffcfff64ff39ff52ff89ffffa358ffd2ff55ff65959affffffbcff62ff89a7ffaaffc0ffb8ffb0ffe0ffb6ff5effa5ffb9ff51ffc1ff4dff65ffffffa3ff83bcffaaffd24cffffffa3808bff59a6ffffffff5cff439f6dffffff2eff9f50ff4867ffaaffb8ff69ffff67ff698bff4dffff4863ff52ff59ff93ffa7ffffff76ff62a2ff9affffff8bff93ff83a2ffbaff57ff76ff36ff7d58ffc3ffb3ffffff8bff76ffb5ff79a2c0ff82ffaaffb8adffffff32ff369fff9dff7dff8bffffff76ffbcff67ff589fc0ffc5ff63ffff9fb8ffa7ff62ff42ffccff5cb2ffa6928d

private lemma ok1 : checkCert 0x200000000000001000000000400210004000001000000000000000000001 0x10410010c5049040040000000000000000000000 4137 10 code1 = true := by
  decide +kernel

private def code2 : ℕ := 0xffffffff7dff8eff92ff801fffff482f69ff64ff98ff3fff47ffffffffffa7ffc1ff62859780ff9bff35ffff6471ff41ff44ff7dff92ffa365ffff97ff59ffa579ffffffff654d64ff5effff6458ff41ff0fff92ff3dffff69ffadff97ff808eff2fff47ff91ff9dffffff98975cffa3ff82ffff44ff5eff79ff9bffffff5dff6d79ffff5eff9b71ffadff69ff76a7ffb9ffffff5eff6d5dff62ff5cffb0ffff7d91ffb9ff9bff95ff82ff649fffffff79ff5dff8043ff4847ffffffffff5eb3a7beff91ffffff5d808eff9dffcaffb5ff47ffcdff44ff9aff5cff76ff82ff6d979353ff89ffff53ff80ff76ffa1ff7dff5eff98ff92ff9bff8bffffffff9b8055ff91ff8effb3ff82ffff8085ffc4ffd3ff5eff0dffff59ff748cffffffa58592ffff92b5ffa9ff6dffa1ffff92ff82ff9b8bffffffffff74809ba0ff9aff62ff8bffa5ff9dffb3ffa1ffffff8559ff748cffc4ffb5ffff44ffa5ff6d922fafffffffff80ff43ff7655ff74ff91ff6dffa1ff71ff53ff8bff70ff8293ffffff7182ff80ffa5ff899bff49ffffff746dff9bff8b98ffffffff7455ffbbff8cff6d80ff62ffb3ff53ffffffff6453a382ff46ff50ffffffff533d6d98ff65ffa5ffa1ff8b2fffff8b92a7ffff82ffffffadff4374ff8293ffbcff89ff6dffffff43ff82ff6db8ff769bff8cffffa0ffbcff53ff7dff5dff89ffa7ff71ffffff91a0ff9dffbfffafffa7ff5dff93ffff5c53ff42ffa68cffb5ff76a3ffffff749bff85ffffffc5ff43ff44ff89a0ffa76dff5dff59ff50ff23ff62ff41ff3cffbfffa5ffb5ffa1ffff6d98ff65ff7dff53ff49ff8b8047ffffffffffaa71a030ff8bff64ff91ff65ffb0ff44ffa7ff62ff53ff76ffffffffb8449bffb9ffa7ffffff474cffceff8bff5970ffffb9b6ffffff47a7ff5993ffffffb0a5ffaaffaf8e80ff5effc4ffffffff553880ffa6ff5dffaaff34ffff9bff558bffb0ff46ffffaa42ff0dff29ff9affa9ffbfffb3ff69ffa5ff91ff5eff64ffff5cff4dff4253ffff537498ff9dffffa3ff80ff4cff9bffb6ff47ff46ffe2ffcaffb8ff5effd2ffaaffc4ff69ff64ff8eff44ff62899763ffffff65ff6dff7162ff5eff5cff76ffffff65ff5c6dff8b53ffffffffff5d74ff58a369ff55ff80ffffffa3ff76ff41ff535dff69ff9bffa7ff93ff92ffaaff706dff39ff8b43ffffffff7da3ff91ffadff535dff62ff8bff41ff70ff58ff4bff80ff5effff8eff9affa7ffffffff5c7491adff9bff8bff70ff89ffffffff76559b8063ff95ffffff48ff6d91ff80ff5565ffffffffa66d92ff93ff9a713fffffffff74ff6d9b63ff69ff65ffffffff915dff63ff536dff93ff6affffffff536d9f71ff69ff658cff50ff7dffc4ffffffffafff7da3ff535dff65ff91ff70ff55ff69ff63ff959affffffff435d9f922fffffffffaf5d6dff69ffffff6dff5dff63ff49ff4380ffffff6d5dff69ff5ea3ffb9ff53ff5cffbaff398cffc4ff8bffffffffff5d6dbcaa92ff7d4783ffffffff8ca347ffffff987097ff23ffbbffa1ffaaffffff9bff47c0ff9862ffafffffff8b5eff9aff8cffff98ff8bff7dff62ff8cffbcffa0ff64ffb39fffffffff74a0adffaaffb3ffa1ff8bafffffffa1ff95ffb3b2ff82ff71ff702fff91ffffffffbc9871ff95ff4eff58ff62ffd3ff91975dffffffffa047ff97ff9f71ffa1ff83ff5cff91ff9bff8eff43ffd36dff39ffffff3dffadff5e4dff2fff48ffffffff985e74ffb8ff58ff8eff4cff48ff649fffff5c47ff43ffffff64ff5e98ff5cffa3ff8e9753ffff8eff9bff95ff98ff8bff7d55ffffffff9aff43839fff97ff71ff58ff74ff95ffafffffff9b63ff64a0ff5eff477673ffffffff64ff7dff76ff4cffa1ffb1cbff3bff40ff2effa5ffb5ff71ff58ffa7ff92ff4effa9ff82ff5e4bffcfff09ff2fffff8083ffadff3fff47ff59ffffffbc92ff9fffa7ff82ff97ffa3ff80ff4aff9aff6aff50ffa1ffffffff4b9250ff4776ff59ffffffff636aff2e9aff80ff927dff58ffffff47ff4b65ff5eff42ffb8ff63ffff9759ff73ff49ff6a4cffffffffff89ff97a9bcffb6ffb2ff8058ffd0ffffffff4aa6ff4547ffbcff92ff76ff42ff4cffffa759ff46a0ffff92ffb9c4ff6a93ffff4cffff89ff97ffc0ff58ffa6ff92ff64ff76ff65ff44bcff73ffafffffbcffb2b8ffd0ffc4ff828effffff89ffa5ffa0ff972bff9aff4affffffffa0a7a5ff6545ff23ffffff4797ff9253ff69ff55ff8cff49ff5eff42ff7dffffff53ff422bd0ffffff45ff65ff53a7ff8cff93ff3dff89ff716d9848ffffff44a0ffffffb2ff44ffb07d9affa7ff4bffbcff39ff6dff8cff83ffa1ff4cff5effffffffc7a9bcffa19dff58ffff9fffa792ffffff9fc595ffff9759ffffffff268cff89ff92bcff83ff95ff23ffafffffff5964ffb9ff79b0ff97ff73ff76ffffff64baff8980ffffb2ff44ff5eff63ff59ffa7ffffff598047ffcdff73a093ffffffff7d5dff534affffffa7bcff3cff8959ff4bffff4263ffff4a50ff26ff83ff5effffffff8393ff58ffc0bcffb8ff9dffa5ff92a9ffc4ffffffffffb87dffa5a7ff89ff9597ff9aff83ff5effff8393ff9dff4bff79ffc0ffb2ff58ff44d0ffff97828e43ffff79ff95ff43ff6aff48ff92ff20ff6dff24ffffa7ff95ffff9579ff9dff39ff46ff59ff85ffadff48ff5dffffff5eff76ffb243ffc2ffbcff596affff7d42ff8bffff89ff79ffb1ffbaff95ffbc92a0ffc4ffffffff9aa383ff53ffb9ff71ffa1ffff79ff95ff92ffa7ff85ffbcffa1ff76a5ff59ff7dffffff7dff5da3ff42ff95ff83ff4789ff8bffff8997ffffff92a739b0ffffffff3dff384bff45ff49ff5922ff62ffff4942ffbcff32ff46ff9a8effffff89ff85ffa3ffbcff82ffb9a750ffffff895dff95ffa7ff53ff7dff8bff97ff71ff48985cffff9dff95ff83ff42ff55ff63ff5dff9fffc1ff65ffffffb07d97ff6dffffffffa365ffa797ff95ff7dff49ff9dff4aff59a0ff4eff40ff6affffff7d8eff48ff58ff65ff5dff95ff55ff59ff979affffff4a45ff59ff8bff32ff7dff49ff63ffff6342ffffffffff63a76d47ff65ff42ff7d5dff5cffffa7ff979598ffffffffa3b895ffbcff9affbaff42ff93ff8eff8b827067ffffffa9a1ffbcff89ffffffa09347ffffa0ff73ffabff8cffb0ff24ff89ff9398ff8bffffffffff8b4d7998ff9dff9aff89ffffff52985dffafff93ffff9395ff8effff91ff8eb0ffff9b64ff6762ffffffff539873ffffffff9f4d988bff59ff45ffb3ff82ff8eff69ff63ff93ffffffffffa043749183ffa1ffb0ff47ffff4d65ff95ff89ffffffffffff9aa098abff7379ff8bff4cff83ffff59ff5d89ff3cffff9893ffa1ff8eff64ffff986567ff9bffffffffffff539bff8b79ff73ffb6ffa198ffbc4dffff794cff59ffafffffff794d8eff44ff45ff83ffffffbcff539b39ff33ffff9893ff95ff9affff4dff4589ff6762adff97ffffffffff489fffa76d89ff97ff8bffffff6d3052ff14ff8cff93ffff95ffaaff62ff59ffa1ff23ff67ff8bffb8ff934cff53ff64ffffffab67ff97ff82ff9aff41ffffff41528bff69ff53ff5dff9565ff5c71ffffffffff633655ff6dff4630ffffffff9bb8a7ffb1ff97ff8b58ffd0ff5effaaffffffff9fff9bffa77964ffffffb89bff9158ffffff794755ffa5ff454dffffffff8bb2ff3898ffbcffbaffff9b8cff69ff41ff58ff91ffa1ffffffbaff9ba0ff7992ffc2ff9affc4ff74ffffffa092ffb1ff8cff794c52ffffff594cff41ffb2ff64ff5dff799dffffffa05dff48ff98ff5eff44ff45ff32ff46ffb0ff12ff20ffbaff71ff8cff9aff67ff55ffb1ffffffff9a9b1fff46ff29ff53ff67ffb1795cffff98ff649385ffffff47ff55ff456dffffff452effff35ffa0ff47ff6d4cff65ff59ffaaffb6ffd0ff8cff4648ffbaff74ffffffffaaafffb9ffa7ffb1ffa9ff67ffbaa0ff8e43ff62ff4dffffffffffffb8ff5385794d98ff9dff93ff8eff4364ffffffff6dff9d4347ffd3ffb8ffafff55ff65ff98ffffffffa9ffadb6a0ff9bff79ff41ff9dffb1ff83ffa5ffb3ffb5ffc0ff8effb88bff95ffa7ffffffffff2baaff988bff55ff43ff93ff83ff95a0baff62ffcaff74ffffa0ff93ff63ff74ffffffff71a043ff3fff47ff97ff2bff3bff8bff79ffff3bff4359ff32ff83ff3cffffff798c4dff742effff95ff74ffaaff97ff8ea7ffffffffff853bff30a097654c52805f

private lemma ok2 : checkCert 0x200000000000000000000000200210004000001000000000000000000001 0x10000010410010c5049040040000000000000000000000 3047 9 code2 = true := by
  decide +kernel

private def code3 : ℕ := 0xffffffff6dff47ff49a7ff9f8dff8eff27ffcdff85ff56ff4cffff904fff99ff3fff96ff51ffffffffff4f4c6dff9063ff51ff3fff9f73ff6affff90ff93ffff908bff63ffb0ff6dff85ff65ff9fffffffb08e4cff9c5fffffff9073a5ffffffff5dffb0af8effb6ffa3ffc8ff48ffffffffffffa1b16388af9cff55ffa6ffaaffa0ffffffff6548ffa9ff55afff9fffbfff51ff67ffb08dffffffff564cff48aaff47ff5091ffffff5d8b99ff57ffffff96ffa11dff2aff35ffa9ff97ff99ff57ff53ffadffa3ff47ff73ff61ff51ffffa44effffffa599a6ff10ffffff5663ff55ff47ff434cffbcffffffff8effa3ff3696a1ff99ff615cff4bffff3dff43ffffa25effccff44ff34ffa5ff56ff4cffa6ff8bff71ff65ff39ff4bff5750ff8dffffffff884e96ff8dff91ff47ff99ff97ffff99a6ffa2ff4bff5548ffff9cb6ffffffffaf8d61ff71ff63ff65ff7bff5fff6dff55ff97ffffff44ff484791ff99a04dff9dffffffb09dff50ffff34ffffff8e67ff5d50ff9fff5fff4cff04ff3cff20ff28a2ffffffff4fff53bfff51ff50aaffd096ffffbc48ffff48c8ffffb69cffffff56ffa1ffaaff63ff479cffffff5e4791ff4fff99ff97ff96a054ffff9cffffffff3db2ffb1ffbaff9cff57ff63ff5fffc2ffb5ffafff2effc5ff51ff5eff52ffa9ff99b3ffffffffffc59cb3ff9748ffbaffcbff54ff5cff4fff56ff99ffa447ffffffffa66db2ff99a1a0ffffffff4a5da4ff5cffbaff35ff41ff44ffd4ffff35ffbeffba56ff55ff51ff47ff9940ffbfff4cffbcffffff4163ff4eff4bff5fff55ffffff67ff63ff5fff489cff5dff97ff5347ffa7ffffffa05fffa9ffb9a188ffff96ffa6ffa1ff4dff5eff61ff545093ffffffffffff3dff3fff3934ff44ff36b0a2ffc8ffc0ff8850ff63ff5fff5cff3cff55ff99ff93ffb6ffb2ff28ff9c6283ffffffa6a1ff4fff91ff54ff69ff3affd6ffaaff8dffffffff73a58dff6aff7bff91ff9cffa948ff5cffff9cff69ff65ff85ff97ffffffff59b1b6ffaa5cffffb68dff4affa9ff55ffb8ffa6ffafffa1a0ffacffffff47ffb3ff85b6ff7bffa1ffacffc293ffff65ff9c96ff62ffffffb0ff4769ff71ff65ff48ff56ff61ff93ff8d50ffffffff5fff694cc6ffabff62ff4affcaffb8ffbcff85ffb1ff9fffd2ffff4fff9cacff4bffa5ffa1ffa3ffb0ffffafffa58dffffa1ff5fffffff6aff65bcff50ffb9ff63ffbbffc3ffa7ff9fff5facffe2ffc2ffd4ffffffff6a3c4dffc2ffd4ff5fb8ff4cffd0ffccffffff4caa9c96ff99ffffffffff474396ff8d48ff3aff40ff3cff50ffa4ffffff476193ff4bffb0ffff659fffabff85ffffffff63a1ff4d8bff73ff61ff85ff69ffabff93ff9cacffffffff695765ff73a5ffff6583a688ffffffffff3cff40a26affceffb6ff5eff4bff50ffff5088ffa0ffd4ff734fffffffafbfffa0ffa9ff6156ff99ff1aff93909bffffffffffff41a143ff4f6aff5effffffffa24c97ffa3ff2effb8ffa7ff5eff9dff53ff9369ffabff55ffffffa2ff9bffa085ff51ff40ff4cff8effffff48ff513f55ffa5ffaaff96ff2f657bff71ff61ffffffa0ff40ffaa85ff8eff4cff91ff43ff88ffffffffa4ff9040ff88ffa085ffafa1ff59ff62ff93ffffffffff906a85ff917bff6151ffffff4cff65ff88c6975fff8dffffffffafa04dff50ff3affc5ff8dffb0ff99ff9cff9bff5eff55ff9dff9fffff9c62ffa2ff48ffff54ff50ff8eff93ff55ff627bff39ff3fffffffff6aaaff50ff394dff40ff8dff2cff62ff5565ffa183ffffff97a0ff4cffa4ffacffa2ff51ff90ffff51ff90ff54ff8effa2ff6affffffa083ff88ffabff9c93ffff4c69ff71b3ff65ffffffffa38dffacff6590ffa4ff93ff83ff88ff4cff96ff5cffa2ffff436950ffffffffa05654ff4cffa4ff96ff9cffb3ff88ff53ff65ff51ff9959ffffffff88a4ffb08effa2ff8dffffa3ffa290ff26ff9dffb2ff83ff9c626795ffffff43ff40a0ff48ff5cff99ff95ff97ff50ffffffff436d6aff71ffabff8dff8ba5ffffff97ff8d63ff5fff659bffffffffa98eaaff6affb2ffa6ffffffff5faa40ff55ff52ff43ff97ff6dffa3ff4fffffffff6da1ff8daaffa3ff955cff1dff34a0ffff56b8ff5effbcffacff9cff41ffffffff61ff5caaffb6ffb2a0ffacff9c48ffffffff61a656ff4fffa3ff95ff6a90ffffff9b6550afffffff479cffffff4456ff51ffffffff61ff4451ffac3aff5f28ff2eff34ff4bff4aff52ffff6dff8dffffffff55ff6d43446aff4bff20ff5cffc2ff95ffffff3db656ff1848ff7ba0ffffffffbaafffa9b6ffa4ff9fff6dffcbff63ff7bffb9ffb3ffa7ff18ff52ff9bffabffa1ffd0ffd4ffa640ff8effbcff4cffffffa9ff61a4ffacffa6ff3f50ffffff56ffa6a1ff6a9093ffffffff397196ffffffffffb1966affa1ffa5ffafff50a4d6ffc2ffdaffd2ffff4fb2ffcaffffff53ff4fff5096d0ff9bff97ffffaac8ff1cff93ffacffffffa1c848ff8dffb8ffffff6356ff51ff6dff61ffa6ff93ffffffa1baffaa8dffb8ffa9ff65a0ffffa6ffa0ff71ffa5ff8dff6affa9ff93ffa3ffffff4351ffbfff34ff50ff44ffa996ff539085ffffffffff63ff4f6aff29ff4936ff56ffa6ff2bff2effff71ff4934ff28ff5eff5920ffffffff674956ff47ff3dffff47ffa635ff12ff04ff52ff4fff4cffdaff41ff59ff08ff34ffffa6ff6abcff4bffff568effffff56a05c48ff4aff3cffffffff5cff416ab2ffa6ff22ff34ff95ffffff56638effabff55ff1effffff436aff56a0ff44ff28ff4cff4840ffffff41ffa0ffa66aff97ff8dff95ffff9653ff59ff5fff44ffffff67ffafffa0a6ff2eff34ffb9ff9bffbcff5f56ff4aff2890ffffffff90a6ffac675054ffffffffffff974b4ca4ff90ff4fff61ff9b50ff55ff83ff8dff24ff28ffb2ffb8ff9c628fffffff8bafff83ffa1ff9bff73ff61ffaaffbcff8dff9dffff9b69ffabffffff9bacff5dffadffb3ffa1ff56ffa393ffb1ffffb1ffa1ffbdff40ffabffa7ff24ff31ff44ffffb9a3ff61ff4bffdaff9fffffa1b3ffffa3ffafffb3ffa1ff73ffbd99ffadffff999dff65ffffffff44ff6a9367ff65ff7bff4dff69ff54ff8dff9fffceffa7ff4fff5f95ffff5e8fffffffffff8f396756ff51ff47ff6affffff61ff5f56ffa1ff5eff67ff69ff6aff49ff4dffffff51ff4dff9bff95ffb1ff433a28ff6dff5444ff1aff59ff4effffff43ff34ff61ff83ff3fff2cff6dff49ff4b44ff4fff47ff2effceffb2ff54ffd4ffffff5197ff9bb0ff5940ffffffffa347ffb3ffaf6affb1ffa1ff35ff41ffffffaf6156ff40ff34ff73ffffffbdffb16aa9ff3affa5ff65ffffff95ff47ff8fb2ffff93ff5456ffac67ff5eff59ffd448b6ffffffafff93ff9bffb9ff4dc2ffdaffb0ffff99ffffffbdb393ff71ffa7ffa9ffadff69ffb6ffc0ff8d5dffa5ffbaffff93ff59ffb3ffa1ffadb1a6ffffff7b6affffff5661ff99ff51ff5dff5fff65ff88ffb1ffff5f95ffffff7b5dff5f54afffffffff6db1ff7bafff5fff734dffd5ffffff9ba9b6ffffffff9baf99ff9da1ff69aaa0ffc4ff62ffffffff4b56ff7bffa1ff8fff9bff93a0ff8bffff5dff95acff73ffffffffff658bafffa7ff55ff8fbfffa3ffff65a1ff49ff71ff39ff6dff61ffabff73ffffa3ff69ffaf93ffb3ffa9ff8dffb6ffffffffff65675db3ff59ff99ffadff8fa0ffffffa3a59da690ffffffff67ff4c974fff5dffff47ff39ff5cff61ff8dff5dffff6765ffffffff99af67ff7bff61ff65ff5fffb9ff69ffffffb9ff435d97ffff9dff9795ffff619b40ff4eb0ff73ffff4348ffc2ff28ffff59ff3dff54ff29ff65ff47ff39ff73ff1affffff7bff8399ff95ff97ff5dff485cff9bff2effa9a0ff3cffff5dff95ff9bff2cffff5d65ff6dff20ff32ff4bff62ffbeffdaffc2ff3cffd4ffb6ffa6ffa0ff44ffa9ffffff47a38dff7390a289ffffffff97ffa76dff59ff715dff89ff3cff39ff67ff2bff61ff52ff9bffb8ff36ff8fff4dffa5ff57ffffff8bff8f63ff53ff5741ffabffffff6d73ff63ff41ff8fffff6957ffabff52ff55ff59ff61ff5cff6748ffffffff57484dff41ffadffb2ff45ff71ff8fff67ff62ff59ff52ff4a9cffff6dff53ff8bff73ff63ffa1ffa5ffffff6789ff6dff4ab0ff5dffffffa3ff6989ff53ff62b9ffffffffa6936dffa5ff67ff59a7ff9788ff7bffff69ff61ffffff8b5dffaaff73ffff5d8dffa3ffff73a189ff8fff85ff63ffb8ffffffffb2ffaa3cff894fffb0ff28ff5dff5c5fffffff498b90ff7bffffffffa76748ffa3ffa4ff4fffb5ffb0ff90ff36ff62ff5fff40ff9fff5cff24ff39ff52ff57ff88ffab97ffffffff69ff67ff574897ff61ffa1ffff9b5fff99ff8fffb0ff71ff55ff62ff529c47ff20ff95ffffffff5253ff473cff4bff48ff4affb2ffaaffa5ff89ff9fff57ffff41ff525fffff4db0ff24ff95ff71ffffffff69b28b40ffabff62ff7bffff40ff97ff63ff7b6dffffff8bff7b48ff9555ffff9b61ff8fffff95ff3c6765ffffff5331ff95ff71ff52ffa4ffa1ff39ff65ffff7185ffff8faaff90ffa6ffffff4761ff524dffff9d5fffff3a62ffffff4fff4761ff65ff53ff5fff6740ffb0ffffff675dffa1ff7bff41ffaaff49ff39ff8fff57ffffffa693ff8fff679650ffffffff733aff5088ff97ff14ff18ff41ff4fff52ff55ff1aff40ff245c51ffffffa98bff49ff67ffa3ffffa39cffc8ffc0ffb0ff5cff5fffffb1a1ffffff63ff48a1ff91ff2cffbfffa9ff8dff67ffb0b8ffff57ff67ff97ff63ff5fff4fffffa4abffccff55ff50ff40ff41ffb0ffffff5fb8ff95ff5da1caffffff7b4fff65ffff5761ffc0ffa5ffff9ba1ffa7ff97ff8fff49ffffffffff41b189ff51ffe2ffbcff47ff99ffa4ff9cbeffa7ff8f67ffaba6ffa0ffffff4d8bff49ffffffa59b5fff89ffabff57ff65aa5698

private lemma ok3 : checkCert 0x200000000000000000000000001210404000040000000000000000000001 0xc5049040000000000000000000000000 3565 8 code3 = true := by
  decide +kernel

end Green14Proof_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact Green14Proof_H3.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, false), (142, false)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H3.ok0
  · exact Green14Proof_H3.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, true), (142, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H3.ok1
  · exact Green14Proof_H3.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H3.ok2
  · exact Green14Proof_H3.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, true), (118, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H3.ok3
