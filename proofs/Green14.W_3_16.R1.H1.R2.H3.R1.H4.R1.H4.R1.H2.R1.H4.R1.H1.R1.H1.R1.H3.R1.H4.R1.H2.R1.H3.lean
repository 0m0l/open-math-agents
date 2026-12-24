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

private def propRounds (M : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, R, B => (R, B)
  | n + 1, R, B =>
    let B' := prop3All M R B
    let R' := prop16All M R B'
    propRounds M n R' B'

private lemma propRounds_sound {c : ℕ → Bool} {m j : ℕ}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) :
    ∀ n R B, InLanes m R → InLanes m B → ValidLane c R B j →
      let p := propRounds (repLane low238 m) n R B
      InLanes m p.1 ∧ InLanes m p.2 ∧ ValidLane c p.1 p.2 j := by
  intro n
  induction n with
  | zero => intro R B hR hB hv; exact ⟨hR, hB, hv⟩
  | succ n ih =>
    intro R B hR hB hv
    obtain ⟨hB', hv1⟩ := prop3All_sound hr hR hB hv
    obtain ⟨hR', hv2⟩ := prop16All_sound hb hR hB' hv1
    exact ih _ _ hR' hB' hv2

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

private def checkCert (R0 B0 fuel rounds code : ℕ) : Bool :=
  let leaves := (collectLeaves fuel R0 B0 code []).1
  let packed := mergeAll 20 (leaves.map fun p => (1, p.1, p.2))
  let m := packed.1
  let M := repLane low238 m
  let res := propRounds M rounds packed.2.1 packed.2.2
  allDead m res.1 res.2

private lemma checkCert_sound {c : ℕ → Bool} {R0 B0 fuel rounds code : ℕ}
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hR0 : InLanes 1 R0) (hB0 : InLanes 1 B0) (hv0 : ValidLane c R0 B0 0)
    (hchk : checkCert R0 B0 fuel rounds code = true) : False := by
  unfold checkCert at hchk
  obtain ⟨hlIn, hlVal⟩ := collectLeaves_sound (c := c) fuel R0 B0 code [] hR0 hB0 (by simp)
  obtain ⟨p, hp, hvp⟩ := hlVal hv0
  have hmapIn : ∀ q ∈ ((collectLeaves fuel R0 B0 code []).1.map fun p => (1, p.1, p.2)),
      InLanes q.1 q.2.1 ∧ InLanes q.1 q.2.2 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p', hp', rfl⟩
    exact hlIn p' hp'
  obtain ⟨hpR, hpB, hpVal⟩ := mergeAll_sound (c := c) 20 _ hmapIn
  obtain ⟨j, hj, hvj⟩ := hpVal ⟨(1, p.1, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, 0, by omega, hvp⟩
  obtain ⟨hresR, hresB, hresV⟩ := propRounds_sound hr hb rounds _ _ hpR hpB hvj
  exact allDead_sound hresR hresB hj hresV hchk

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

private def code0 : ℕ := 0xffffffa5ff681cffffffffffffb247a7ffa4ff62ff859988ffffa5ffa798ff8fffff8f91ffffa5ff9cff93ffafffffff93ff91ffa57bffacff3947ff2f68ff4b3aff2eff5fffff91ffa5ffacff9dff69ff39ff85ff61ffa4ff9cff98ffffff98a7ffa5ff85ff61ff41b2ff3bff62ffff855d3cffffffffff6193ff85ff62513cff55ffffffffffffa4564fff5188ff683a5cffffffff625c4fff85c3ffffffff91ffa75c3aff3c53ffff5c4bffff623995ffffffff5688ff3c93ff62ff9cffffff933a68ffffff3c6295ffffff623a7bffffff955cff3cb2ffffffffff5195ff56ff903a5cff61ff8f85ffffff9585ff98ff68ff9c32ffffffffa5ff6aff56bf3abcabffffffffff3d8828ff3cffb83aff26ff62ffabff39ff95ffacffffffffff63283a5cff69ff62ff5747ff4bffff4768ffff475d97ffffffffffff473a5ca4ff3c56ff95ff61ffffffff67953aff61a5ffffffff97ff4b5c67ff62abffff5dff67ff62ff61ff85ffa5ff91ff69ff8dffb29dff6dffffff93ff67479cff98ffff3c5fffffffff5dff85ffa5ff9c3c51ff4b5effffff393cff67ff56ffa4ff6dff9cffff3c98ff69ff5f53ffff5cc1ffff3c28ffff5dff9c73b3ffffff99ff3c88ffffffffb268ff889dffa7ff97ff5fffacffffff9d886193ffffffff3db2ff885cff3cff61ffff4790ffc3ff4b85ffff85ff97ff5fff9dff90ffaca5ffff3c62ffffac35ff98ffffffaf88ff47ffff613cff91ff5fff2fff39ff6228ffffff55ff3a59ffafffb3ffff859dff7dffff8591ffff99a5ff62ffffafffa52895ffffffffffff9dff3d98ff954f285cff56ff62ff6a454effffff3f3cff1cff3affffffff93acff53ff4b2c68ff47ffffff933a9c52ffffff694fff8dff52ffb2ff62ffffff5f56ff6a4effffff8556b334ffffffff5634ff39ff524fff5dff62ffff3dff4bff4fff56ffffffff91abffa74fff5639ffffbe5cff5298ff9554ffffff99ff5fb2ffffffffa78599ff5fa4ffcdff61ffffff5fff7bb5a5ffffff564effb295ffffff71ffa785ffa5ffff61ff5fff6aff524eff95ff7d3cffff99ffa589ff9cffffff9cffa4a759ffffa5ff99ff95ffff93ff99ff954effff4773ffffbfd0ffffafffa7b8ffff937dffffa5ccffffffbf93c3ff9cacffffffffff55a78565ff5620ffffff5499ff59ff4effa5ff95ff8dff8539ffffffff4e7d99ffffff9d71ffff3f6793ff91ff65ff7bffffffff9dacbcffb254ffffffff47a7ff56ff9d7bffa585abffff61ff91ff85ffa5ffafff56ffff939cffffff9c6359ff67ffffa7ff855e8fffffffff93a74effffffffffbebdac93ff65ffc3a4ffd8ffccff8fff69ff54ff5fffc6ff98ffffffffa785ff56ff5fff93a4ff98ffc5ff9dabffffffff7dff854ebea5ffffffff854eab95ff20ff8397ffffff85ff394fff55ff67ffffab65ff34ff29ff69ff95ff8dff9cff5fff5653ffffffff3dffb2a799ff8dff98ffa5ffff679cffffff5285ff91ff67c6ffffff83ff88ffacbfffc6ff5fffb8ff9cffc5ff69a4ffffff6754ff69ff4eff85ffa5ff9539ffffff93ff5263ff5cff6aff9d97ffffff9dff56ff61ff5285ff8dff83ff5fffff85bdffc5abffffffff3d4ea4ff9c7dffffffff5f85a7ff91ff9dffa55effff5620ffffff9d4753ffff9cffa573b3ffffff93ffac47ff5cffbcffa4ffffff3cff1f47ff6559ffffffffffa4ffac475d93ffa54effffffa7ff99afffa585ffff898dffffffffff8545ff591fffbbcfffb9ff8dabff61ffffff8588ff91ff6598ffffffffab97b8ff3fff8939ffffffff93ff3c97ff35ff7b47ff29ff5cff8dff7353ffff65953affffffff5f85ff93ffacff71ffa5a4ff52ffff34b2ff20ff95ff54ffffafffa4ffff71ff47ff3d85ffa5ff59ff4fff95ff5626ffffffac93ffabff4fffa5ff953affffff93a483ffffff99a7ff95ff9dff54ff3aff8dff35ffa5314bffffffff3a47a7ff53ff95ff56ffbcff5fff8fff4fff98ff71ff8dffffbeffaca52e48ffffa5ffffff91a7ffa5ffb0ffcbffabffbdff69ff93ff9d98ffacff6aff95ff83ffafff88ffffffff5654ff8fff9198ffff629dffff5431ffacff9539ffffff6a8f61ffff3dff56ffff85ff6aff3fff98ffffff6d9dff98ffa5ff9145ff23ff253aff5fff8f5cffffff65acff56ffffff9d7bff893dffa7ff4fff83ffff98ff8588ffff4f53ffffff984fff5591ffff4f3cff5fffff9cff98ff91ff9d5effffff8fff91ffac5fffa561ffffff89ff7bff833dff4bff6affff938fffff8fff5991ff61ff95ff2eff3cffff67533a48ffffff9dff6a7bff8dff8fffff549cffff68ff4871ffffffffffa5ff9d35ff8fb2ffc648ff901cff5cff3cffffff8f653a52ffffffffb2ff7d9dafffbeffb9ffff85a5ffff8591ffff59ff3dacffff918fffffacff9db0ffff3cff9d624effffff5f9dff91ffff8dff9dffa4ffa585ff39ff61ff8fff9cb3ffffff62ff5fa7ffffffffff4e687bff90a5acffffffa74bff4eb0ff83ffff4eff4b5c97b1ffffff6855ffff67ff7dff73ff8f99ff20ff61ff28ffffff6188ffb5ffffffff6dff53c699ffc3ff97ffacff9dff735dff9093ffffff613c62ffc7ffffffffff51479993ff629cffffff9c93ffffffff4867ff6283ffa7ff6ab2ff52ff61ff56ffff93ff568fffffac97ffff93b3ffff4831b1ffffff97ff5548ff41ff9dff91ff6dff5eff3cffff4852ffff3c51ffa5ff83ff9cffffffff98b1b2ffbcc7ffffffff6748b2ff62ff5cffff6739ffdaff4bff5245ffffffff5d4799ff7125ff5654ffffff5467ff57ff63ff48ff83ffa5ff9769ffffff56ffb193ffafff63ff9dff8fffa585a9ffffff935cff91ff62ff61ffffff61ff6259ff903cffffffffff5d619388ff914effff4fff5cff61ff4eb1ffffffff9361ff4f3cff5c95ffff4eff4f34ff56ffffffffff5fa76788ff5eff4fff7dffffffac93ff7bff83ff956948ffffa5ff48ffffffff5ebd8f91ff83ffc6ff5c54ffff67ffffff93ff7b67ff63ff9199ff45ffc6ff5fffbcff61ffa4ff9cafffffffff95ffac93a4ff91ff8fffafffa585ffffff4eafff98ffa5ffacffff68ff5d9cffc6ff53ffff5f85ff95ffffff689c3aff7152ffffffffff5fbcff7d93ff7bafff91ffffff833c62ff85ffffff3947ff48ff9854ffffff83ff5e9153ff20ffffffff98bc54ff88ff8556ffffff9347ff83ff9cff59ff98ff7d52ffffff62ff88ff91ff98ff68b0ff7d51ffffff7bff62ff6790ff4effb2ff61ff5e35ffff83719dffffff9cffafff4eacff83ff93ff98ffc5ffffff6169ffafff93ffc3ff7da4ffffff475cff6162ffffff99ff884834ffff68ccffffff83b58dffff6abeffffff7bff5eff8f91ff85a5b3ffffffff5e98ff62ff61bdffffffff48ff61be93ffbd88ffffff67be85ff71ff23ffffff61919dabffffffff67ff63af99ff9dffffff61ff68ff545193ff62ff45ff8dff25ff83ffff679ca9ffffffff4eac99ffffffff5f88a4ffbfff9dffacffffac9cff2393ffccff20ff5373adffffffacff973affffffffff71abffa585ffb9ff93acff9cffffffff57acbc5fffffff93ac8fffffff85ffbfacaf48ff51ffb0ffffff4f52ffb0ffffffffa5694fffffffff55ff4fabffa5ac1cbcff51ff95ff9c54ffffffffffabac85ff69ff9cb8ffff5f88d0ffffffffff938f3f5fff3a61ffff915cffffff8588ff68ff48ff9cffffffb8ff93acd2ff73ffffff71ff48acffb0d0ff52ff28ff983cffffffffffbe9854ff88ff34ffac4fff61ff3cff9c62ffffff7bff93b0ffffff4768ffffff6885ff61ff93ffb9abff88ff34ff3dff9dffffff5195b0ffd2acffff8fff8597ffffff93acbcffa5ff62ffffff5f88ff615c4effffffff934eff71b0ffacffffff3d4869ffffac85ffffacbcffff935cffff97ff5654ff62a9ffffffabff95ff93acffffffffac8526ff90ff9554ff51ff68ffffffffff85ffbf48bcacafff61ff4eff62ff5c4bffffff563dff85ff95ffffffff99acffabb8ffb061ffffffff9599ffc1ff8fffbcac52ffffabff56ff95adffbdffffff623a65ffa5ffff51ff61ff629cffff95ff9c53ffffffac955effff7b73b3ffffff91ff658fff7bff9dffbfff68ff56ffbbff83ffbeffa7ff71ffff8fff68a9ffffb0ffacff5f97ff88ff52ffffffff487bff4eff62ff88ff68acafffff4fff65ff3c59ffff4fffaf31b19bffffff61ff3956ffffff56a9ffafff62ffac9cffff8d98ffffff6356ff8d9dffffff3d93ff6983ffff934fff95ffffff3f3a5cffff9cffffffffffc393ff85bf9dffff93ff8fff629cff39ff73ff68acff5647ffffffff599cff5dff95ff5c3aff1d51ffffff5d3dffffff93ffa467ffffffff6893ff95d2ff6dffb1acff56ff733aff8fff62ff984effffffffffff7b694f47ff65ff73acff1dffff9c61ffc6ff95ff56ffffff61ff4fac8fffff3a51ffffffff6193ff69ac5effffffffaf474f85ffffffff473aac4effff62989bffffffff8547ff4e67ff6dff52ffff47baff69ff62ff57ffff8f39ff95ffff6751ffffff636725ffffffa585ccffff9bceffff8f5eff73ffffa9ff9d9997ffffffff63ff312e4fff41ff95ff3cff5e5450ffffff9bff93ffaf99ff9cff62ffff99ff836dffa5ff57ff7bffffffff615699ffb1ff62ffff3a9cffff615d91ffffffafff637bff9bff6dff6185ffff6173ffff68ff4153ffff9b5fffffff99ff9c31ff63ffa5ff83ffb8ff73ffff9c3aff47ff9b52ffffffff91ff993f5dff53ff85ffffff8548ff54ff7bb2ff245effffffff7bff3a47ff6548ffffff998988ff83ff53ffff4891ff52ff90ff6dffffffff85a7ff3d7bff8dff1fff2fff57ff83ff9c4155ffff85ff88ffffff54a753ffd3ff62ffff6283ffffff717dff28ff9826ffffffff533c8891ffffff71ff593aff98ff54ffbcff62ffc6ff29ff5cffff3cff90ff9852ffff9b733fffffffaf90ff9841ffffff62ffa59b45ffff542bffff905dff5fffffffff3a3ca7ff28ffc3ff83ff54ff91ffa5ff73ff7b47ff9cffffffa5ff7b98ffa7ff5dffffff835dff7b99ffff6a9cffff8571ffff8539ff5348ffffffffac3a7bff5dff62ff6d504fffff93ff5eff3aff3bff39ff57ff53ff8dff83ffff83ff7bff564fffff85ff7bff56ff6555ffff99ff7bff855295ffffffff5699ff8555ffff904fffffffff489955ff85ff4fffafffc3a4ffffff7b55a5ff7dffff4fff6aff9169ffff85b3ffffffffa763ffb83d6dffffff5dff3affa5ff55ac52ffffff5dac73ffff525fffffff5556ff5da9ffffffffa5ff997bff5dac5e974dffffff93ff83ff88ffabff65b3ffffffffb3939dffa5ff9cffffbe34ff8dffff8d65ffffffff9d9359ff65ff83ff23ff4eff8dff90ff7d5dadff7bffffffff525cff5693bcffffff594855ffffff59acff919bffffff48ff6893ff918fffffffffff48673d93ffa7ff1fff7bff59ff29ff8dff65ff91ffabff8f41ffffffabacffffff5691ffac48ff6dff52ff3c54ffffffffbea495ffbcffffffa7ff4fff95ab9bff90ff8fffa585ffffff48ffacff6d67ffa7ff85ff9bff8fa9ffffff59ff5c90ff68ff57ff7dff8fffff8f9cff67ff5451ffffffff858fff35ff59ff2868ffffff85abff93ffa5bcffffffffa7858fffb320ffff5fff5dff4854ffffffff634fff9585ff35ffbdff56ff5fffffffbe48ffcd93ffb9ffe8ff69ffa5a4ffffff93ff5459b0ffff54a997ffffffffa4ffa597ff9b85ff7bff52ff6dff27ff83ffd0ffff7bffa4bcffffffff633a8520ffff85ff5934ffffffffa43a6891ffff9b54ffb2ff9cff7d4dffffffffb24867ff7bffffffffffff673aff52689cff88adffc8ff7b93ff4dffff9dffac9bffffff5dacffa497ffabffffffffff67689cac8fffffff834839ffffffb3beffacffffffffffff689bacffa7ff9dff6148ff56b8abffccff8dff90ffb285ffffffffff26ffb2abb8ff5d48ffb0ff9cff3c54ffff54a547ffff7bff95ffc6ffcdff52ff91ffa9ff8dffff67ff3dffacff65ff9b85ffffff91ff657b4dffffffff7bff67953a51ff6dff47ffff639cffffffff9b939c8fffffff4e7bff95ff51ff56ffbcff9cff8f83ffff65ff9597ffffff6756545043ffffff67ff88a9ff6dff5fff7dff9dff97ffff3c62ff65ffffffff4eff93ff5f88ffb5ff6d67ffffff65b8ff937bffffffffffb5ff917b48bcff7db1ffffb19cff62afffffff7b91ff889bffffff47ff7b93ff97ffa9ff91ff7dff8fff4d43ffffffffffffff9c47936aff5f48b2ff98ff97ff53ff5cff3affceff88ff6552ffffff7b43ff5250ffffff5591ffffffffff5d43b248ff36ff3cff9bff91ff50ffff4d62ff5547ff6dffff8f6affffff7bff47ff43ff65b21cffff985654ffffffffff47b2ff9367afff62ffffaf9dff71ffccffd2ffffff8361ff67a9ffffb550adffffffff5fafa4ff9cff4d739fffffff63ff67ff5d6aff5fff47ff35ff8dff55ff6dff61ffa5ff4fff28ff9fffffff5634ff3aff32ff2fff47ff5cffffff594e5fffbaffff7bff99ff4e28ff5593ffffff5f85ffffffbeff31ff9d6a4effbaffffff85ffafff23ffa5d6ffbfff883affffffff854756ff4fff932effff4e35ffffff4eff6d9355ffffff4ebeffffffaf93ff85b128a4ffffffff9b855fff3affb0ffa7ff71ff34ffffffffff8f4e936ab1ff99ffffffffffc3519dffa4ff4793ff85ffffff99beffceffffffff9d3b6aff52ff5185ff614effff8f3a5dacffff53ffafffffffffff5f85d688bcff8fff68ffffff5fff4ebcffa7ff2bffdaff99ff3aff32ffff4e68ff8fff2cffccffd0ac48ffffff9dacffa4ff51ff6dffff5f52ffffff51524eff2eff3affffff5fffaca7ff93ffff7bffac99ffccffd4ff53ff91ffb5ff8fff988541ffffff6a93ff85ff5fff71ff67ff7bffff85acff8fffffff8f6a9fff2fff2effffff8fff5f85ffddffacffffa9ffacff85ff9dffff4eff85afffffffbd93ff4e73cdffffa4c6ffffff4885ffac2effffffaf9f835dffffffffafff3c3fff856aff98ffbaff3dff5fffffff7b85ff934effff7dacffffff53482effc5b1ffff7dff85ff9d39ffffffffbd9385ffbcffacff99ffc0ffffc0c6ffffff61852effff937dff73b3ffccffff67ff85a5b2ffffff7ba4ff53ffffff9dffacb0ffbaff65ff9fff3fdaff39ff83ffffff99afff85ff90ffacffffffff4fac9dff3aff31ff55ffb0ff3fff6751ffffffffab51ffa48597ff7dffff6750ffff5fff854b4effffff51ff85b3ff7dffc7ffa7ffc0ffb1ff65b2ffff51ffb2ff99a595ffffffff9bacffa4b1ffb0ffadffffb295ffff56ff3a5dffff5d6dffffffb1b2ff23ff7bffffff7bffa42356ffd0ffb9ff55ff3593ffffffff5dff6897a4ff9dff8dffff97a5ffffff5dac8fffd0ffff5d90ffa9ffffab9bff5085ffffff7d6affffff5f56ff521cff6dffa7ff5031ffffff5fff6aff8da4ffa5ffb0ffacff83ff6541ffffff8dff9bff6a85ff93ffff3f56ffb9ff732effffff59ff956affacffffa45dffffffffa4958541ffff95ff9b4fff89ffd4ffccffb2ff7dffffa48fffff7dff5928ffa551ffffffff3a85a4ff5dff2aff9fff31ffb24743ffff9dffa5ff9bffbfff5fffffffff4fff32be34ff18ffffff5d43ff17ff99ffff65ff3d34ffa5ff39b2b0ff485440ffffff7bff5391ffffb1ffadffacff71ffb8ffff35544fff2bff9cffffff7150ffffff3a55ff5765ff9dff32ff95ff4fff6affffff3a6a5cffffffff8ba763ff5559ffffa4ff55ff4fffffffa46a5cffff97a7ffff9fff9531ffff63b3ff9bff59b1ff5fffff35ff85ff3aff69ff71ff50ff3bff26ff5fffff6759ffff63b3ff7039ffffffff9bff5fff95ac8588ffff8873ffffff3a55ff6dff67ff5453ffffffff85ffa7bcffa4ff913dff3b56ffffffffff717d3a6affb1ff39ff35ff56ff88ffffffff9b973bff4f85ff53ffff7bff8395ffff3aff39ff5365ff5f4dffffff9dff6ad0ff65ffffa4ff93acff53ff67ffffffff5cc6ff6a7be2ffffff61ff9d9cdaffffff859b59ffff91caff73ffff6156ff8bffffff70ff85a4ff9fff5fffc6ff9dff9cff2eb5ffffff5f85ff5cff6a88ad48ffffff83adff9bffacff6aff36ffffa756ffff7b91ff88ffffffac9bff6a85ffff6ab1ff5cffffffff546aff65acffa4ffbaffb5ff39ff8fff67ff5cff83bcffffff905cff48ff7bff98ff8fffff8856ff20ffff4d2eff35ffff4d653a45ffff9bff71ff6affffffac7bff5dffb1ff45ff39ffff6571ffffa4ffb6b84dff8fffffff8848ff90ff98ff65ff1cff91ffffffff983d4fff6a4ddaff703cffff85ff6affbcff63ffffffffff57506571ff56ff63ff5eff70ff6a3aff55ff5fffffffffff8555a4ffa5ff57ff9dff5fbc1cffffffff3dff529d71ff8fff6dff91ffff917bffffff8f70acffff5612ff69ff85ffff6aff8588ffffffff8371502effff5495ffff71ff6dff91ff7bffacffff9388ffff8885ffff83ff632e29ffffff6354ff8599ffffff70ff541f2b4fffff8bff83ff6dff93ff85ff5f4dffff91ff85ff70ff88ff6aff69ffffffff8588ff296a45ff2cff65ff83ff68ff4dffff70b324ffff91ffacffff83ff88ff92ffff5f93bc9f41ffffffffff7b916983ff7dffff7190ff98ffff6a8fffffff9c2654ffffffffa43aff548fffff67ff7b95ff68acffffff638f85ffff99ff69ff8588ffffffb6ff568355ffff7bffff5654ff9cffb1ffc4ff69ffff568597ffffffb1ff8863ff71ff9c2849ffffff71ff6a3dffffff984dff70ffffff9d6150ff28ffffa5ffb8ffacffbc483affffffff9148bcff3aff3cff901cffffffff92acff90635effffffff9392ff8facff98ff83ffffff8fac9cffff838bffff3c594fffffffffff719d92ff7dacff65ff83ffa7ff9c52ffff5dff9388ffffffff8b4da5ffa799ffffffbcff4fa7ffcdff31ffb8ff9cffb3ff5eff52ff9dff99ffff5fffa7ff9c6397ffffffff4d983c24ffffff39ff3a92ff91ff50ff0cff22ff98ff68ff8fffffff8bff70ff93acff9159a4ffffa5ffa45cffffffff92ff4fb8ac9bffffff4f91ff61ff5fff8bff70ff67ff9bffffffff974f27a5ffffffffbfff714fff5d929dffffffff4f9bacffa588ff5285ffffff9dffb8acff88ff97ffb9ff56ffff9d91ff5cffff56ffa7b6ffff5668ff65ff83ffffffa7ffac3aff35ffa45dffff9bff549cffffffa770ff853cffff52ff85ff705e53ffffffff3a6a70ff57ffff5948ff5fffff935effffffff9d7b6aff3a52ff88ffffffffb37b9d69ffff52ff8bff8fff9385ffff9d5cffffffa5b5ff88ff9dff9c3541ffffacffffff7bff8885ff93ff97ff92ffffff6aff1c4f54ffffb89bffd4bcff83ff9c9fffffff7bff41ff3548ff88ff54ff90ff32ff22ff52ffffffff92ac48ff88ffa5ff903aff9cff8355ffffffff9c3a50ff90ff55ff5dff32ff28ffff5668ff5fffffffffa47b5d5cffffff9cff5d4dff853c4947ffffffffa53654ff56ffa4ffffffff9b702cff98ffa4ffffff9b2550ff28ffffa45cff99ff83ffffffff71acffa485ff5cffb6ff9cffa5ff7041ffff57ff7bff73ff70ff90ff98ff53ffb8ff414dffffff71ffac9dffa4ffa595ffffffac93ff70ffffffff889cacffa5daffa4ffff83ffa45c45ffff53ff7bff70ff9c49ff553a51ffff6aff7bff97ffff529bffff5257ffff52b9ffc7ff9cffff47adffff8f61ffffffff8592ff8850ffffff97b6ffa456ff52ff9cffff9c9bffffff705624ffffff7d6aff92ff98ff8845ffff8555ffffff71ff70ff9c9bff8548ffffffff5349ff4556ff69ff88b1ffff5673ffffff8588ff70ff98ffb6ff56ff7bff9793ffffff4792ff99ff88ff6aff5dffcaff85ffb6ffff73c6ffffff5392974dffffff9bff8550ff98ff5cffb6ff97ff28ff90ffffff7157ff97ff504dffff8f49ffb8ffff9c70513aa9ffff6aff71ff9fffa7ff7dffffa769ffff9251ff99ffa5ffffffff85884f9bffffff8f85ff9b39ffffff694fff5dd0ffff4773ffff47ff4154ffff97ff6ab6ffff48ff5da4ff56ffffffa7ff5d47ff56ffffffffff5d6a4f47ff56ff41ff53ffdaffd470ffffffffff975670ff694f39ffff936dff65ffff4fff47ff93ff70ff69ff98ffb6ff39ff83ff6dff6561ffffff69ff6147ff24ff39ff6555ffff4752ffffff93acffb6ff69ff7048ffffffffff92935d2aff70ff7dffffffa47059ffffa9d4ff32ffffa595ffff6731ff52ff39ff88ff53ffff6165ffffff92a46dff8351ffffffff8395cfff7bffa7ff52ff39ffa9ffb1ff56ff9fff48ff98ff65ff93ffffa788ffff7b7045ffffff856aff51ff56ffff7b70ff98ff8849ffff70ffb6ff8373ffffff9bff71ff5dff51ff6abcff39ff61ff70ff959d3a40ffffff9d92ffa7ffc6ffffff54bcff83ffa7ffc6ff9fb6ffffff92ff8f679cffffff88ff92acff9c9bffffffa583c2ffffff63ff4f48ffffffff6a85ff9b484dffff4f3cffffff4f85cdffff4dff4fff8fff8541ffff4dff5670ffff9bff8522ffffff926350ff9cffffffffff618548ff50bcb5ffffff486a45ffffffff6aff4fff5697ffb5ff61ff3cffa58547ffffffff92ff6aff3a48ff40bcffc0ff7055ffff40ff50ff7051ffffff4892ff9b57ffffffffff3a92ffb585ff915dffbfff9b5cffffffffbd63ff9bb839ffffff9fffbdbcffc667ffff85a9ffff9273ffffffc6ffb86aff5cffa9ff9cff83adffffffff4750ff4892ff83ff9bc2a4ffff65ffffff5fa4ffa58fff9cff73ff88ffd3ff83ff9bb1ffffffaca4ff9dff9bffa795afffffffb892ff83ff56ffffff48ff3aacff91ff6dff83ff56ffa5ffbc8fff5fffffff9248ffff9291ffff9388ffffffffffb3af47ff6a485dff5cffff703cffffff88ff9c47ff6a52ffff9c83ffffff70ff486a23adffff3cff5222ffffffff4763ff5c67ff7b50ffff70ffacffbc9fffffff5dff4897ff92ff56ffffff8fff3647ff34ff83ff5626ff52ff3c54ffff91ff83ffff56ff9f7bff24ff6dff53ff5cffb1ffcdffa5ffa9ff7d4dffffff48ff5dff5692ff9cffffff3aff48ac6aff53ffffffc692ff6aff6dff7bffbaff9ca9ff83ffff7b9bff59a4ffffa4ffa9ff6dffa5ffffffaca9ff97ffccff6aff6d8fffff92ff6a9bffff4752ff9fffffffaf48ffb1ffc68885ffffff88ff8f47ffff83ff8fff54ff48ff906affffff3aff7b83ff8f5cffffffff833a5d28ffffff5d4763ffff978549ffffffff489247ff56ffff483affc0ff24ff70ff88ff9c55ffffffff52ff488f6aff55ff1cff88ff9dffff8f7dff53ffffff6356ff5dff68ff5fff1fff32ff6aff3affff503cffff8fff3253ffff3a5547ffffa483ffffff83a4ff6a5cffffffff6a54bcff4dff859fffffff3268ff70ff3cffff8f20ff7b24ffffff6350ffffff5f85ff8f48ff54ffffff7bff8f63ff6d3cffff8fff8539ffff8f83ffffffff85393a5cffffffff8f70ff5c3a242941ffff92ff56ffffffffff5da4ff858fff7b97ffffffa48592ffffb188ffff472bffffff696a83ffffff8592ff88ff8341ffffffff97705624ffff85ff4755ffff8fff85a5ffffa7ff509dffff8f6d3a40ffffff567bff5dffffff85ff4092ff83ff3cff4dff50ffff5d88ff913affff9b26ffff85ff5653ffffff9b85cdff9cffa5ff7dff67ff8f65ffffff656aff39ff83ffa4ff24ff5cffffff48ff9b65ffc0ff55ff52ff5cff83ffffff4865ffd4ff5cda3a95ffffff569bffffffa9ff8885ff70ffffffffff5d9770a4ffbcff2a40ffff8fff9b50ffff50ff702fffff8555ffff885cffff5065ffff85ff7b4dff833a5143ffffffa58fffffffff4863ff7ba4ffdaffa9ffc2ffa5ff5292ff9fffff9888ff8bffffff48ff4facff63ff3dffafff8fffa9ff9fffc2ffa49bffffffffac9b88ffa4ffff4892ffc4ffc2ffc6ff8bffffff9b6a7bff5cff5247ffffff929bff7bff8bffa5ff8fffff63ff7bffcea4ff5cffd443ffffffa495b6ffffacffffac92ff24ff7dffbcff9bffff6a83ffffffffff955168ff596aff47ffd0ff50ff9b9dffffff47ff9d6a4fff98ffff95ff9bff50ffd3ffa9ffa7ffbc8893ffffffffa791a4ffa9ffc4ff9fffa5ffafffdaffc2ff6dffffffffff5f9b85acffa9ff93ffb1ffa7ffafffbcffadff7388ffffffff6daf5083ffff48b64dffffff47a4ff3cff68ffff7bff51ffb3ff4195ffc4ff45ff9070ffffff92ff56a4ffffff396a48ff24ff88ffffff8f67ff63ff53ff24ff99ff35ff5fff73ff31ff7dff88ff5247ffffffa485ffffffa45dff518fff29ffff5d7d43ffbcffffffac93ffffffff434067ff6dff5cff51ff5f8fff7d4fffff8fff9250ffffff85ff4fff5663ff5f9bffffff3bff56ff858fb1ffffa483ffffb3ffa549ffffafff9bff99ff85ff92ff52ffc6ff5fff6dff7dffb14d974effffff98ffbd3cffff9885ff61ff99ff7dffb6ff83ffffffff47889fff99ff83ff514dffff9834ffff9d69ff54ffff3c70ffffffa792ff88ff9fffffffa788ff70ff7dffc5ff99bfffffff889fb8ffffff93ad51ff34ffffa7834fffffffa792ff83ffff92ff83ffffff9f92ff83ffa7ffc6ff99c8ff705dffff9fffa9b8ffff85c5ffff9fffa7ff5f98ffffff85adffa9ffa788ffffffffffac85ff43ff579dff99ff9fff54ff6792ff835348ffffffffffffff9fad92b34748ff5139ffff88a5ffffffff68ac47ff5fff69ffa5ff91ff8bff22ffc5ff88ff4dff83ffffff8fff93b9ff35ff52ff69ffff68ff51d4ff4dff88ff8343ff719cffffffff9fb8ff5d47ffc5ff9cffb9ff91ff6dff55ff2cffffffff354d5dff6783ff23ffffa9ff9cffb98fffff5fff8f61ff70afffffff418fffffffff67a5c483ffc5ff85ffffffff924eff9cff43b3ff7dff88ff99ff83ffafffa5ff8fff9851ffa795ffffff8f6aff88ff1cff70ff35ffafffc5ff99ff7dff83ffffffb3ff54ff8592ffb6ff98ffff88ff6ac5ffff92ff882eff7dffffff549243ff73ff835dffff7bff8395ffffffffff935d92ff956aff8351ffffffff6dffb3c4ffac92ffb6ff2ea9ffffff5451a540ffffffa583ffffff8f4eff4fff5fffbcff69ffff7dff8fa7ffff43ff633aff54ffffff8f5f5cffffff4170ff5449ffff8f55ff6dffff5f71ffff4395ffffffb5a58bff83ff4d6ab1ffffff9f5dff7bff95ffb1ff71ffff98ff488fffff8f8bff61ff67ffff5fff47ff888565b2ffff88ff51ff65ff56ffa4ffffffffff69b2838bff8571ff9dffffffff85bc889bffffffff73ff7d5db2a9ffffffa9ff7168ff88ff989cffffffff9b7bff99ff8fcaff2eff5eff9c97ffff97ff85ff88ff7bffa9ffb243ffff88594a96ffffffff7183ff8fff883aff68ff31ffb8ff54ff7dffffff73ff7b3a98ff70ffffff493aff8bff4fff88ff31ff69ff4dff73ff7bffffffffff5c4f7bffb892ff6aff70ff73ff8b96ff83a4ffffff83adff8fffff8bffffffac6a8fff31ff36ff73ffffff8b9854ffff8b8db2ffff8dff83ff8fff70c6ff88ffff71a9ffffff8bff7071ffadffb2ff98ffff50ff83ff7020ff5fff54ff88629cffffffff68ff988bff623cffffffffa5ff8fffca986dff6aff88ffff6883ffffffff8b4d3c47ffff83ff8bff9cffc1ff57ff8f52ffff62ff8b613affffff85ff4dff6a3dff61ff52ff4f34ffffffff47ff8b5c3a73ffff8fffff83ff8fff4fff47ff51ffa4ff349cff8570ffffff70ff683affbc5624ffff88ffffffb2ff8f8bffadff83ffff888dff6dffffa9ff8b73ff5fffff8b31ff519cff6589ffffff6598ffffffff6aac9cff98ffa98fff31ffbeff92ffff9891ffff91bcffffffff6598ff7096b2ffffffff70ac8f89ff8dffffff6562ffb2b8ff88ffff53ff8bff5fff27ff88ffc3ff7b85a7ffffff92a9ff8bff54ff4fff24ff56ff5fffcaff88ff5cff684bffff4fff83ff8bff65ffffff63ff47ff4f8bff73ff6dff51ff499cffa5ffffff8b9cff92ffbfffff92ff8f6dffff7056a9ffff3a5cffff8bff83ff54ff28ffffff4b63ff5dff89ff7dff4f70ff65ff6d6affffffffff683a65ff916dff73ff83ffffffff63ff9c706aff83a9ffffff629247ffbfffb2a7ffffff4f8bffffffff6a56ff838fff89ffacff5170ffb9ff98ff47ffffff9cff478362ffff8b5cff31ff7361ffffffffffff4b65a76aff52ff4f92ff8b8599ffffffff548bffb8ff3bff9265ff61ff5cffa9ff7dff73ffff8b56ffff612bffffff7b994fff49ffcaff70ffffffff7b9970ffb8ffb1ff8bff9c6affffff6598ff704bffff8fff8b8dffffffff9cb28bffa9ff99ffbc83ffffffffff8599ff717b92ff8bff8fffa9ffff8b83ffcaffffffff71b19c70ffffff719c49ff5cffffff8fff7bff9917ff856affffff8599ffa54bffffffffa585988d3affffffffff99ffac70ff98ffa917ff599cff8dff92ff31ffbc89ffff8bff858848ffffffffff577bff4f91ff85ff5f6aff5cff88ff8d95ffffffffff7bff836aff56ff7370ff96ff92bcff88ff95ffff83ffffff63ff5dff59ff9670ff69ffff7095ffff95ff83adffffff70953bff48ff31ffff833fffff8fff9568ffffa47d6aff53ffff8588ffffffff8370ff88a4ffffffffff8b704f6a2cff31ff68ffa724ffffff707bff85c4ffffffffff5d7bff836a70ff8bffcaff8856ffff6aff9589ffff53ff7bff99ffa7ff4b92ff8dffffff567bff8f98ffff56733a40ffffff8596ffffff6aff8d8fffffffff48ff6a8fccff95ff47ff8db2ffffff8d8f51ffff8bbeffffffb2ff8b62a9ffff8f56ffffaca7ff31ff739cff7bffbcff4bffffffffff6d6abaffbfff61ff658fff73ff9cffffff638f22ff85ffffff5c854dffff9c8bffffffff51ac8fb5ff9599ff89afffffffffff8bac71ff533affffffbe8bff91ff99ffad83ffceffffffff697b91ffa992ffffff4fff917bff9cafffffff90a9ff7bff91ffadff99ff53ffcecaffffff569c61ffffff4fffafffbcffa77bffa585ffffffff6190bdff69ff96ffafff98ff68b8ffff8fff858dffffffff96ff6a48ff56ff31ff40ff68ff83bc5fffffffafff6185ff4fffff48ff906aff24ff68ff70ff98ffffff634f56ffce4bffffff9092ff8dffffff71ffafacff50ff9cff83ffcaff8dff98ffff6ab8ff31ff733aff5351ffffffffaf96ff8d5f88ffffff9063ff7bffc1ff59ff5fff51ff71ffff54bbffff88ceffff90b8ff70ffffff9c8bff8fff95ff5fff8861629bffffffff91ffaf9b92ff6aff8bff89ff95ffffff48ff6d6affffffff709c9b56ffffff486a5cffcaff95ffffff9c70acff658fffff91ff65ff7bff4fffc9ff5dffa4ffff9cffc9a9ffc4ffffff9b9173ff8bffffff9ca9ff8bff5d83ffff9c88adffff73ff83ff8fffffff913aff8f68ff6dff9cff8836ffffff6a83ff9cff63ff88ff5d49ffffff8370ffffff65ff8396ff9bff927bff5dffffff70561cff31ff54ff8840ffffffffff63709c8fff7bff5cffa4ff95ffafff53ffa9ffff83ff952541ffffff889cff8f8dffffff7bff839bffff8f9cff89ff8dffffff8f3a90ffff8f50ffff8388ffa551ffff83ff9cff5dffffff7b6aff838bffbcffff96caffff5d65ffb8ffff8f8dffffff544939ffffff7b9b92ff73ffffffff8d8f9cafffffff919231ffff8b8847ffffffafffa55fffffff92a5ff9b8fff49ffb2ffff9b7bffff9ba7ff8bffffb88dff908543ffffffb28bff7bffffff9192ff9cff98ff65ff5054ff40ffffffffffb2a971ff6d9c70ffffffb29c61ffffff83ff7bff8bffeaff4fb2ffbcadff99ffffffff5f98ff6ab2ffda85ffffff5770ff8bff54acffffffc9a4ffb2ff9888ffffffff61709cff92ff88ffff5065ffbbffb9ff95ff34ff6d62ffff5fff7bff6affe1ffd2ffb1ff95ff85ffffff509cff4f62ffffff7b92bcffff62ff7b89ffff627dffffff509cff4f57ffff7b56ff99afffff5fff71ffa5ff7bff99739fffffff7b91ff89ffffff4148ffffffff4392ff8b2663ff5cff50ff40ff73ff98ffff565fffffff705d9154ffffffff6a927b69ffffff69ff5f9285ffffff898b59ffffffff9f855fff73ff83ff43ff89ff698dffffff61ff4fffa4ffbc85ff83ffadff69ff709bffff7bffff83ff9bffa5ff9cff61ff3c3dff1dff1cff41ff53ff7062ffffff5f85ff7bff89ff91ff99ffb2ff8dff62ffff5fff7bffb14fffff4f7dafffff5cff696dffffff54ff6283ff7bffff83ff8dff62ff7bff91ff6aff8822ff4fffff5d43ff59ff85ffff62ff7bff83ffafff73ff27ff53ff709b51ffffffff4f6aff51ff5fff83ff49ffff8343ff987bff7dffff8561ffdbff59ffff4ba7ff57ffff4f69ffafff62959dffffffffffff68b29ca983ff65ffffff5d8b8dff73ffffffffff8d8b61ff70b248ffff7056ffcaffff6824ffffff99614bffffffff508d61ff56ffbc9fff95ffffff83ff8d61ff6dff59ffbc9dffffffffff8f6dff908d61ff73ff3fff31ff99ff7bafffffff8bff8f8d85ffffff8db2ff90ff7bff8543ffffffff906283ff564fffffffff4f2e629bffff62ff85ff9bff56ff57ff53ffff624fff7388ffffffffff319b85ff73ff8b88ffc4ff69ffbaff83ff70404affffffff91a57bffffff4f8bff6dffff4fff8b54ff59ff91ff49ffff83ff8b62ff40ffca99ff95ffffff696aff4fff98ff8b9dffffffffffa562ff699dff9992ff8bff88ffffffff4f7b69ffbbff95ff8bffc6ff996a9bffffffffff62508bff9dffacff3cff69ff284fff6a9cffffffffffff9d927bff5f4f629fffffffbd4fff9fffffffff9b92ff657bff8bff89ff5dff9fff7d99ff8dff88ff95afffffff99ff6a8bff91ff6dff5dff9fff56ff47ff9570ffffff7089ff6dff90ffa5ffafffff839bffff4f51ffff8b65ff31ff9561ffffff8b70ffff8b98ff7bff40ffffffaf92ffa5ff9cff70c7ffffffff7b99afff9dbcff88b2ffffffffff4983ffc7ff4fb29cff8dffb1ff59ff7bff90ffbcffff839bff40ff56ff884affffffff696aff6d9dffb8ffafffff9190ff65ff8bffa9ff5143b0ffff83ff70ffffff6d4f7bff65ff9fff5fffffb8ff43ff4fffca8fff8dffffffffff6598bdc1ff8fff998bffffffbcff62ff6dff6aff3aff9992ff9cff709dffffffff92b8ffbe9bff8dffffff65ff8d628bffffff91629dadffff9cc4ffffffff99bc91ff8bff8dff3a73ffffff658bff8dff9cffff9cc6ffc7ff40ff95ffbcffffffbcff6271ff709dffff8d6db5ffffff6aff9cff9d70ffc8ff98ff8bff8d48ffffffff65988bff9dffbcff43ffbeffff9d40ff99ffffff8bb0ffb162ff68ffffffbf8b70b2ffffffff629cb0ff8dff9bffa4ff41ff59ff65ff43ffbcff56ff24ff40ff904affffff62ff7b9bffffff9b629dffb9ff24ff95ff68ffff6aff7ba4ff4bff8bffffff8bffb2629cff73ffffff9b9c4affff6289ffff6290afffffffff6165ff5698ff90ff99c5ffff63ff5088ffffff7bafffb8ff68ffb3ffffff91ff956aff92ff99a4ff45ff41ffa7ff90ffa5ff6dff71ffffffa799b2ffff9b4affff9949ffffff91b88dffffff7b639dffc4ffffff657b9fff88ff8b85abaaffffffffffff934eb5ff9cff3aff416aff2eff8548ff5cffffffff43ffa43aff885dffffff43ff695dff71ffb1ffc5ff26ffceff4dffff4dffb14effff438848ff9d83ffffff43ff29b6ff52ffffffff69b2ff4dff2eb3ff2948ff31ff7095ffffff3a9cff97ffff90ff95ff714dff9dffff8f93ffff4dff9345ff31ffffa585ffff83afff22ff88ffff482effffb6ff85d056ffffff9383ff49ff52ffb5ff97ff88ff73ff6dffa551ffffffffff676a49ff488fff47ffffffff438f6ab2ff18ff59ff85ff3dff52ff3454ffffffc66affbaffff71ff69ffadff85b6ff73ff31ffff8fff56ff854eff6dffd4ff88ffb240ffffffff6971ff4effa4ffadffccffafff5183ff88ff85ff97ff544affffffffff67c65d93ff54a9ffffffffc6ffb2ad5cffa7ffb1ff34ff48ff63ffa998ffffffb863ff71ff95ffff40ff6343ff45ffbbff90ffffff48ff693a59ffff714affff71ff67ff85ff55ff43ff63ff97b165ffffffff71b0ff5683ffffffff6599ff8f9cffb1ff3aff6affbdffffb5ff9cffffffff83956aff9cb1ff8dff43ff8fb2ffff65ff9bff8fffff3a6aff99daffffff8db1ff3aff43caff88ffffff61afff70ff5f5648ffffffff497156ff48ff98ffffff5265ff6aff8fff47b254ffffffff7bff8f41ff63ff696aff65ff56ff3dff90ff1036ffffffffafb599ff90ff91ffb0ff95ffffffff903a49ff6dff8fffaf8dff52ff9bff885cffffff9fff99b0ff88ffff65ff6aff4fff69ff52ff88ff49ff56ff733a40ffffffff5fff54ff8bff71b16affafff9cffffaf99ff88ff8dff619dffffff99ff8f9cff6affb1ff90ff88ff8dff40ff7b59ffffff69ff5483ff73ffff9571ff98ff9bff8bffffff9cb68fffffffff83ff8f43b2ff89ceffff5fff8f36ffff915cff99ffbdffff9cafffff8d40ffff48acffff8d90ffffff40ce7bffffffff8d8b6aff9cff6165ffffff709cffafff73ff83ff8dff90b5ffffff73afff6988ffff83ffa9ff9bff719dadffffff8f9cff40ff8dffff65ff5cff4dff8dff9c3aff59ff90ff7051ffffffffff69407bb0ff71ffb1ff2eff884affffffffff8fba3affb28dff88ffff889bffbdff99ffff8dff88b1ffff884a85ffffff5fff3454ff48ff70ff61ffffaf8fff4bff8dff85ffff8565ffff702eff88ffffffffb5ff708fff8561ffffff568565ffff7b35ff733aff4affffffffaf8954ff70ff8fff85b2abaaa0ffffffff484effb1afff25ff7dffb8ffbcffbdff69ff54ffffff4e83ffff576dffabff63ffffff934eff68acff27ffff7bff68553dff95ffffff54ff9c48ffb1ff90ff9565ffffffff48ac6a5fffff6924ffff9373ffffff557bff57ff5fff90ff739bffffff6a93ff5456ffff5fff7bff6891ffffff933dffacff91ff6953ffffffff9d905dff48ffb2ff9cffffffff4e93ffabffafff9cffff99ff9c89ffff73ff9ba548ffffff939990ffffff67ff5593ffafff9bffffff5d9368ffccff62ff9025acffff69ff7bff54ff62ffa591ff5f47ffff65ff3dffff9d7bff45ff9fffa5ff57ff5fff53ff73ffff8f47ffffffff7b69ffafacff5fff73ff9fff53ff8dff27ffa9b8ffffff9cff4793ff69ff9bffff73ff417bff8dffff939fffff9b3aff65ff9168ffff5d90ffffff35b29552ffff9bff95ffffff9b52ff95ff67ff4193ff53ff5dffffffffff61adff5dacff6dff529dffa5ffa9ff5690ff91ff5451ffff52ffacffffb1a5ff6dffffff95a491ffff6d39ffffffa45fff9061ff53ff8fffffffffabb8489b85ffffffa485ff90ff95ff9fff93ffff6abfff62ffffffabff9348ff95ffffffff914855a4ff73ceffffff6751baffffff62aca5ffff9356ffffffff5e48ac54ffffff55ff8fff65acffbaff56b1ffffff51906dff5fffffffffff6a93ff8548ce52ffc697ffffffffff256147ff8dff9bff83ff56ff733affffffff5dac93ff855effffff3d3954ffff9b9fffffffff6147ff9bac51ff5250ffffffffac5effb2ff6a48ffffffacff3d5dff41ff29ff9c93ffff65ff9169ffff6953ffffffff6d93ff533dff6531ff95ffff8fff6924ff56ffffffff5dff69689cffb8ff91ff8dffa5ff9fff56ff9047ffffff69acff95ff56ff5dff5fff3aff6aff9397ffffffb1ff8facffb2ffffff9fafff7bff47ff8fb8ff97ffffffffff4755938f68ff95ff9052ffffff7bff8f3aff5eff5250ffffff5dacff52ffff47ff8fff90ffff6d50ff97ff5693ff9151ffffffff26ff91ff524847ff12ff51ff56ff6aff3654ffffffa491ff8dffa9ffffffab959bffffff95ac36ff90ffff97a5ffff51ff8fff35ff504bff6d8543ffffffff3db124ffffff91acffb2ff0e85ffffffa9ff6a99ffa7ffb13fffffffff8fff936aa4ff5fff97ff3fffadffa92affff47d4ffffffffb193a4c6ffffffffa993cd1dffffffffff6a99ff93afd6ffffffff6a85ff93d6a4ff55ffe256ffffb2ff5fffacffffffffb1ac7bff5fff93ff8fff9185ff3941ffffffff475dff5693ffa7ffffacffa4ff85ffccffa9ffabffbaff73ff52ffa5ff509743ff2bffffffffff9d5dac32ff36ff97ff5654ffffff47ff55ff71ff99d69bffffff51ff6785ff6aff23ff61ff2fff7dffffff67513fffff67a5ffffff525154ffff51ff61ff50ff65ff7d43ff55ff39ff5fffff5fff6735ffff93ffa45695ffffffb2ffb0ff95afff9bffdaffce9f40ffffffff7b5565ff91ff61ff67ff6affffffff6aa07bffffffa07bff7d91ff50ffffff8f4eac93ff90ffffffffff3dff8f486aff61acff3bff91ff5fffff6a45ffff6339ff8bffffff65569f85ffffffff678565ff8353ffffff7b55ff4eff4affc0ff90ff50ff57ff249bffffff7b6aff69ffa5ff5fff10ff85ffff7bff85ff6aff9368ffff6950ffff859052ffffffff7b6756ff65ff52ff24ff61ffa5ff69ffff85ffa0ff4e6affb2ff4affffffff1f856aff67ff835fffffffffff65855fffacff909253ffffff6156ff6affff7bacffff5fa0ff7dff35ffff5365ffb245ffffff4565ff61ff532b40ffffffffff9d525f7bff53ff9bffffffa052ff61ff67ff83ff9bff56ff9cffc7ffbcff50ffff61ff9c57ff91ff7dff5393ffa551ffff7bff9bffffffff56ff9cff2567ff91c7ffffff563d4eff9bff68ffff9b52ffff7bff9b5eff5593ff8bff90ffffffffaf935dffb8ffffff615dff56ff9fffa5ff5fff2bffa08fff52ff24ff9b8547ffffffffa483ff655dff9bff56ffffff5556ff69ff67ff5dff29ff65ffbaff9f85ffa0ff57ffa9ffffff556599ffffa5b1ff7dffffffff4056398fffffffff7b92692bffff8524ff9c97ffffffffffaf685dffceff3aff9092ffff7dff5dff9c65ff9fffa0ffbaff95ff41ff24ffffffff5d927bff85ff67ff95ff2425ffffffff5d3292ff56ff25ffa7ff95ff65ff7dff31ff9cff9391ff83ffff5dff6aff56ffffffff6a56b1ff41ff4785ffff859bffffff836aff56ff919540ffffffff97ff8f85b1ff47ff9cffffff2a355dffff6595ffffff405dff631f52ffffff9d6affa9ff9bff53ffffffff40678fff9bff53ff50ff6193ff7dffa5ff57ff835143ffffffffff7147689cff56ffa0ff9773ffffff83a0ffacffb8ff9cff3cff4aff5fffff5690ffbcff9dff91ffff65ff56ff6aff91ff8fb1ffffffffff5548ac9dff8f85ffffff92ff6aac9bffffffffb1a0ff486affff4892ffffff93487dffff6a2bff73ffffff48559c97ffff56a5ffffff65ff4755ff40ffb1ff85ff9bff83ff569fffffff455dff48ff6aff9cffffffff399c47ff9026ff3c52ffffff5dff6a26ff36ff40ffff63b1ff29ff3dff35ff4aff5643ffffffff67ff43406affff43ff9b5effff6771ffff43ff6755ffffff313252955496ffffff739cff90ff9fffff8bff7399ff65ffa7ff6dffb1ffffff6d3dffff9240ff90ffffff6a6d43ffffff6a9cd6ffbaffffffa06a56ffff9cffb891ffff9bff9cff8dffa0ffb5ffba52ffffffff528d61958fffc5ffffffff40566aff52ff6d7bffff5141ffffff9cff6d43ff6affffffff96413640ff50ffff6d90ffffffffff9c6d8f43ff47ff65ff9bff4bff5fff73ff71ffffff416a7bff90ffff6db1ffffff656a25a0ffffffffff6d83ff31436aff739fffff4035ffffffff63ff47ff921fff8dff902652ffff43ff529554ff24ffff43ff40ffffff7147ff24ffff9640ffb2ff10ff53ff6affb9ffff438dffffa0ff9bcaff89ff95ff5cff7dffffff682435ff9052ffff836dff57ff6169ffffffff7b91ff739bffb0ff41ff95ffc5ffb2ffff71ffa0ff8fff9bffff9bff9dafff53ff9fff73ffb6ffffff6dff52719cffffff739b99ff9554abffffff513affffffff47918bff8fff1cff6d61ff41ff5fff24ffcaffb262ffffffff9b61ff7bd6ff8bffffffff7b6840ffb8ff3dff99ff2cff12ff266affffffa56aff8bb2ffffffff51614b3affffffff516aac9dffffff4bffb5ff5f6affa0a7ffffffff8b408fffffffff2c6140ffb5ffc8ff686a47ffffffffff686a8fff9140ff1cff25ff8bff7bffa7ff8dff6d43ff53ffffffa5ff9d92ff8fffffff63ff95c09bffffff51ff479245ffff4753ff8dffcaffa052ffff6affa09fffffffff4b636affbaff52ff90ffffffff9b636aff6de4ff25ff62ffb2ffa0ffff4056ffffff9bff476a61ffff6a8bab85aaffffffffff5f9585ff266affb0ff9cff53ff7dff83ffff8362ffff5690ffff568bffff8552ff57ffff63ff5769ffffff699cff6aff54ff56ffff6a8547ffffff639c73ffff63ff47ff6affff43ffff40ff9cff36ff56ff268fff7dff69ffff8fff8391ff50ff4a54ff5fff90ffffff63ffa58fff9f85ffffffff48ff5d8f6affcaff69ff8597ffff5673ffff47579649ffff91ffffffff7bff6d2392ffbaffb2ff9cff9fff71ff836aff8bffadff62ff65ffffffff71256550ffff625fff73ffffff8bff917bff62ff9cff71ff90ff5fff5d47ffffffffff9147613aff41ff6a51ffffffffffff739c55ff61ff5d47ff4effb1ff0a92ff6d35ffffffff9c9199ffb1ff7bff8bff5d24ffffff6dff8bffff6191aaff90a0ffffff73ff9192ff83ffffffff8b6aff50aaff35ff477b43ffffffffff5083ffa05dad8dffffffff6892ff9c51ff50ff8dff5dff65ffffff7b92ff9c47ff6affa052ffffff99ffff52ff5fffffff3aff50527baaff24ffd0ffa4ffd3ff55ff5effb2ff8dff90ff53ff6dff5dff93ffb19285ffffff9148ffffffff63ff4e99ff85ffb1acffffff5052ff5fff735dffa592ff62ffa0ff6dff24ffbaff9c97ffffff836aff62ff71ff7bff99ffffff5d47ff6a96ff85ff9049ffffffff5f85ff61acff52ff7dff62ff55ffffff6151a0ffff5235ffffff65ff517b97ff49954d44ffff8bff8fffff99ff8f70ff73ff91ff69ff8dffff70c4ffffffff489c43ffb1ff70afffffffa0ff8d8f85ffffff5c8fffb1ff85a7ffffffff675cff63a0ff6aff9cffaaffff67ff85c4ff70ff7d96ffffffffffb3a485ffa9b5ff43ffffff3b8fff7bb892ffffffff697dff9667ffaaffd288ffffff69ff8588ffff7bff99ff9bff9cff8fff8550ff71ffffffffb03cff7bff89ff48406affffffff8b6971ff85ffff8fff70ff85ffff71ff858bffc2ffff8bff69b9b2ffffff858fc6ff73aaffffffff92a9ff6aff8867ff9bff31ffffffffa4ff50ffb88592ff22ff83ff9b7bffff9fff8fff85ff65ff83ff99ff7b6dffff9bff63aa96ffffffff92677bff89ff88ffffff966783ff52ff8dff65ffabff91ffaaffff67ff65ff6a85ffff7bff893fff4b95ffffff93b0ffffffffb385ff9ba496ffc4ff9c97ffff3fff85ff67ff70ffaaff73ff97ff4fff5cffff92ffaa6aff7dffffff6a9659ffffff3b40ff508f51ffffff638fff59ff69ff85ff8dffff69c4ff88ffffff7b69ff59ff85ff63ff73ff6dff8896ff2fff9749ffffffffff63498bff9199ffffff837b96ff3fff92ffffff8bff9271ff7b48ffff8b8dffff619fffff35afff88ffffffff50927bff8b85ffffffff85ff7ba49697ffffff73aa51ffffff977bff8595ffff69ff6dff85ff88ff71934d3affffffff85ff91ffb3b8afff93ffffffff5f91b8ffffffff85a5c8c4ff5cb2ffffffff855fff3cff56ff1dffc6ff97ff4347ff3588ff59ff10ffffff85c0ffffff7193ff7bb0ff8f40ff4bffff889bffffffffa4978fffb2ffd4ff7dffffff51ff97a4ffffffffa44892ffb5ff35ff9dffa9ff5cff28ff59ffa085ff73ff7dff93ffc20eff49ffffffffa58592c4ffff8588ffffff51a083ff9b964effffff1e4fff41ffffffffad9bffb14fff952effa9ff3affff8f50ff54ffffffffad9cff4fff71ff70ff99ff4783ffff70ff9c8fffff8fb8ffff8f85ffffff99ff889ca7ffff9cff4fff88ff91ff92ff549fffffffff88a54fff3aff899bffffff99ff8d8395ffffffff3ba49bff41ff6dff63ff4bff2fffb05fffffffff3f2eff4a4f28aa62ffffffffc095b2ffffffb285ff93ffd2ffd0d6ffccff73ffa9ffff5eff93ff8550ff69ff4dffb8ff62ffff71ffa0ffffff8950ffa063ff31ffb0ff4bff56ff73ffff56ff69ffe4ffdaff31ff4dff629bffff9143ff41ffffffffb2a08dffbfffbaffb5ff92ff6affff8dffa049ffff9b95ffffa051ffff56b8ff29ff3dffffffa0402885aaffffffff957bff85c0ffc6ffff85ff50c8ff9bffc2ffff40aaff73ffffff9b5f92ffff8597ff9cffff7bb8ffffff9356ff95ffaa8f96444cffffff5467ffa9ffffff4dffa77bff71ff83ff4e47ff16ffb1ff5effff4eff6dff2cff27ff52ffffff707bff4e40ffffff92ff974e48ffff7dff89ac6affff69ff55ff52ff83ffb1ffffff36ff4e90ff48ffacff266affff7bff67ba1affffffff97ff5447ff4d9253ffffb5ffac9cffffffffff5d9783ff6aff4effac7bffffff54ff40ff5d6aff8399ffffffff90975d35ffffff69ac92ffff7b5eff9cb0ffffffffffff4f69acff90977bff73ff71ff8bff9c9bffffff8b99ffffff99ac92ffffacb0ff98ffffff83ff996aa0ff9bffffff4dff705d97ffffff5d9253ffffa9ff8bbaffff8bffacff709cb3ffffff9bff83ff6aff91ff8bffb1ff407b5fffffffff5d7d70ff90ff71ffffff91489bffffff4f9b28ff89ffb0ff36ffffffffb3489bffb1ff6affffff8348ff34ff6affff67ff70ff6a99ff5fbcff4b26ff402effffff8963ff9bff8bff5fffff5cff5f7bffffff893dff40ff39ffacff49ff90ff1fb3ffffff67549cffffb36dc1ffff70ffb3ff99ff7dff92ff71ff8bff9bff4ebbffffff5f8b8dffffff7bff5dff6797ff9bffbbff6dff8dff41ffffffff4852ff5e8bff99ff6dffffff4897bcff7dff6726ffb6ff9165ffffff7040ffff7bff8b68ffff715cff9c24ffff4dffffff918370ff36ff41ff96ff89ffb8ff8dff65ffffff65c1ff99ff6aff6dffffff7b8370ffffff7b91ff89ff8dff65ffacffbbbc26aaffffff8341ff4fff5dff90ffffff41ff496aff24ff92ff31ff5fff524dff98ff8d3cffffff7bff4d4eff97ff65ff9195ffffff4dff837061ffffffffff674897ffbcff7b2eff24ff4effffffa77bff63ff41ffffff97b3ff48ffa7ff4eff96ff5fff4167ffffa755ff5effffffffff557ba7ff5fb828ffffff5fa7a5ffffa7ffb8aaffffffa56745ffff487192ff61ffffffb892ff8dff2e9bffffff5e65ff67ffff5f4eff53ff3fff61ff4dff39ff55ff3595ffffffa792ff9bffaa4fffffffffff5fb86a92ff9bff47ffff924fff70ff67ffff6795ff39ff493c85ffffff8390ff7bffff8bff83ff99ffcfff73ff7bffbaff9ca9ff5fffffffff8967ff91a7ff8bff70ff4eb5ffffffff5fff838b91b0ffacffffffa992ff8dff83ffaaff98ffbaff5fffa5ffb1ff9cb3ffffff6ab6ff70ffaaffbdff9cffb3a0ffffffff83ffb1917bff71ffacff8dffb0ff9c9bffffffff70bcff5f83ff9bffff594eff7dbbffffff67b3ff5995ffffffffa067ff8b54ffb6ff6965ffffffff67a765ffc9ff63ff8dff3dff8bff9bffffa0aaffffff488b47ffff6aff953cffff5f49ff4f85adffffff90ff8bffa0ff4e83ffff8373ffffffff83a9ff4749ff40ffbcff73ff53ffac67ff9bffffffff8348ff47ff53ff5c97ff4fff67ffa9ff8bff41ff89ff95ffbbff6aff3cffffff4f83ff6aff41ffa4ff96ff8bff9570ffff654d7bff6dffffffffffffa448b8b397ff7bffadffffffff6affa448b89bffff97ff6595ffffb1ff955cffff4e24ffa0ffffff4d92ff95ff4e50ffffff6ab3ff503cffff9749ffa98543ffffff55ff4fff719bff7dff41ffffff9bbc54ff9cff95ffffff41ff9567ff91ffa0ffa5ff71ff9bffffff71b8ff9b63ffff9555ffffff596a3cffffff71ffa79247ffffff67924fff8bff4985ffff85ff70ffffff9b85bcff73ff68ff7dffbfaaffff9561ffffff8524ff95ff65ffbcffffff7b6aaaff73ffff95b3ffff70ffa0ff8b47ff9cffbfadffffff65715fffff8b89abffffff97ff707bff99ff6affff9954ff4bffffff9b54ff5dffb3ff41ff48ff68ff83ff70ffff4f91ffffff92ff7071abffff69ff2ebbffffff52ff48478dffffff52ff97ff83ff6a7bff54ff4bffab26ff61bcffffffffff7b9b3c6affc4ff5d4effffff89ff926945ffffff2b4fff8943ffffffb8b3ffffff5faa9bff4985ffffffff6a7b69ff48ff83ff70ffffffff90706aff92ff69bcffffff9b3cff834effffffaa6a85ffffffffb354839cadffffff4b67ff52ffff67ff7bff854eff48ff2eff39ff71ffbfff7d95ffffff83546d9dffffffff6a9989ff92ff7bff52ff48ffffff83ff655dff7bff6aff47ff3643ffc5ff97ffffff694f9bffff5cb1ffffffff5fa4ff509285ffffffff4867a7ffadff68ff7bff2cff40ffffff904d83ff70ffffffff6a85b89bffb1ffff61ff67ff5dff4750ffffffff3cad6aff9bb0ffffff6a7bff5d89ff55ffffffff9d5d6a2fffff5d7dffffffffff52ff6a48b8ffb092ff89ff7dff4fffd7ff34ff50994eafffff5dff8dffffff855dff4f4eff48ffaaff95ff5eff9cff654affffff8dff7048ff4affacff91ff85ffffffff9885ff70ff8348ff34ff6affff9bff89ac26ff73ffffff9791ff49ff52ffacff83ff92ffffffb3ffadb6ffafff3fffb1ff4fffff7026ffff7031ffff612cff85ffffff8561ff719bffffff92b8c1ffff95ff89acffbc6aff73ff554e9fffffffffffff673948ff505eff6dff3fff712eff9cffff366affa9ff4fff2420ffffffff91ff5d83ff8968ff8dffffffff89ff8bff8399ff9d5db0ffffffff5d9183ff89ff8dffc5afffff99ff3cff8948ff2effffffff40b0ff4eff5c47a0ffff8bff83ff96ff8db3ffff8db8ffffff48b3ff8bffffff47ff8999ff71ff4fff91ffafffff67ffa0ffb0ff91ff992683ffbbffb5ff6a9cffffff8bff714dff6998ffffffffff4967ff833c7dff2cff4820ffffff91ff89ff7d68ffff48a0ffb8ffffff98ffa5ff9169ff54ffff4867ffff8b9fff4bffff68afff61ffff98472665ffffffffa09854ff91ff70abffffffff5d4eff658d85ffffffff9867ff43ff1cffbfffb8ff55ff9165ff7dff8dff3595b2ffffffffff49ff6d85ff70ff35ff61ff83ff8bff91a4ffe0ff9bffb9ffccffadff43ff10ffc4ff5c21ff36ffffffffff5f28ff1a2185ffffffff8dff91ff9541ff5970b03cff89ffa04cffffff83ff4169ff0affff89ffffffff9dffaaafff69927bffc9ff61ff54ff7dff9fffffffff4d7bff8b3d3cffb6ff83ffff99ff40baff20ffff67ff99ffb149ffffff7154abffffff6dff4092ff8dff97436affffffff6ab149ff91ffacff9fffffffff9dff91ff67b892ffffffff4d8325ff89ff67ffa95d7bffff5d995effffffff47697bff4dff54ff41ff9fff83ffffff2cff8947ff7dffff4168ff4d6a52ffffff3b4aff47ff53ffff914dff99ff67ff52ffffff7b4dffa0ff4aff4bff4eff53ff71ff99ff20ffb0ff55ff6741ffab24ffffffff5d477bffa9ff5cff3bff41ff67ff8dffa5ffaaffffaa6aff6185ffffff6947ff65ff54ff85ffffff7db85eff83ffffb3ff71ffbcffadff7dff99ffaaff856aff5c9bffff89ffb1ff8bff9bffffffff915dff9983ff53ff4dffabff8bff9b5effffffff5fff99719bff83ffbaff4d52ffff6741ffffffffa08d67ff52ff9143ff979cffffff6750ffff4eff29ff2c6aff4dff53ff55ffb8ff52ff7dff35ff3f95ffffffa083ff7dffffff9165ff6aff8dff3cff20ffc7b0ff71ffff91ffa0b1ffffffff47a0ff91ff99839cffffff9c54abffb8ffffff7d67ff5fff6595ffff6585b2ffffffff43ff857b95ff9cff8bffafffa4ff92ff7dffaaffffffff718d69ff85ffb220ffffff85414affffff50414dffffff95a0ff7dff50ff2cff5fffff85aaff55a7ffffff9bff97ffb3ffaa95b8ff474c44ffffff9963ff71ffffff9254ff97ff70ff5c47ff85ffb8ffffff34ff2eb0ffacffb8ffbeff24ff92ff55ff5cff20ff70ffa95dff65ffffff6563ff99ff83ff479cffffff97a5ffafffffff7b97ff9c47ffc1ffb8ff85ff7d67ffffffff50657bff8bff9cff8d41ffffff6598ffffff834f67ff39ffafff2cffaaffff61ffac90ff70ffffffaf839bffffffac9b9cff20adffff55bbffff5595ffffff4d545fffffffffad4fff41d0ff99ff85ffff41ff4fff95ff85ff9770ff7bff5fff284cffffffff974c50ff4744ffffff8b9cff98ff91ff41ff7dff89ff95ff65b2ffff65ff4fffff6d4cffff4ccdff5cff49ff7dff61ff71ff89ffb3ff39ffa9ffffb885ffffff2e97ff4767ffffff659841ffff98ffb0adffff65acffff4cceffff495f9fffffff974cff90ffffff915dff4cffb1ffaaffb8ff7dff832eff55ffff8db2ffffadffb29cffffff69ff9247ff839bffffffb27095ffff4759ff5f9d62a2ffffff8bff7b4dff5dff45ffb6ffffffff708999ff96ffffff8969ff99ff70ff8dffffff83ff7b69ff70bcff4b26ffb6ffffff6789ff92ff96ff98ff993affffffa78dff92ff96ff99ffadff73ffd2ff8b9dffff6988ffffffffff709989a7ff8bacffffff658bc3ffffff8d83ff99ff73ff7b6d48ffffffffff9db083bdffc4ffacffb6ff19ffbbff733cffffffffb9998bff7bff6dffffffffff6d9692a7ff8bff9869ffffff6a4870ff4bffb6ffff9dff6d8dffff6dbbffffffb6a7ffad65ffffff6983ff8bff67ffff6770ff61ffb6ff89a5b2ffffffb1ffa78dff90ffffff4783ff61ff6affff836dffacffffff6da792ffff98c3ffff988dffffff8b99884d4effffffa589ff96ff92ffff71ff47ffffff6aff6d7b4dffbcff5dff4969ff88ff70ffffffff984eff9d3c90ffffff7357ff6dff478dffff89ff3cff6561ffffff4eff9d90ff8dffff73ffb59cff96ff92ff88ffff69acffffffffff47497173ff7ba5ffffff696739ff65ffffffc7988bffff8bbdadb3ffffffffff839c8d67ff73ff8bff4eff70ff96ffffffff67ad8dff8bff90ffbcff4eff9671ffffffff7370ff8bbd99ffff8dff69ffadff83ff73ff8bff999d50ffffff29ff5689ffa5ffffffff56268910ffff3569ffffff5689ffa5ffffff8b564fffffbc9d2eff28ffff65ff8d25ffff9896ffff7b92ff90ffacffff7bffffff96ff98ff2634ffff892849ffffffff6765ff56ff4798ff92ff4fff83ff70ffff4769ffff89632effffffffff562ebc1cff26ffffffff6789bcffb2ff6349ff4f9dffffffff9d92bcacffffff41ff98ff8b9dc3ffffff994dff416d48ffffff4856ff4750ffffff6dff49ff67ff4f983c54ffffff6aa7ffffadffb2ff3c8dff4bff55ffacffbcffa4ff7bff96ff902cffffffffffa7b58bff5467ffffa74fff9dff5effff7b55ffa5ff88ffffffffaaa7ffa5ffb3ff98ff6dffb1ff4fff9d7b92ff6185ffffffff8970ff4dff88ffff89ff83ff4d4eff563cffff8350ffc6ff2cffff73ff71ff99ff7b3affff9d8551ffffffb57bff85ff63ffa9ffffffff7bb283ff59ff3aa0ffffff7b4773ffff48ff47ff7b89ffff8399ffffffff4bff67414871ffffffb288ff90ff7bff51ff6d3fffffff5654b0ffffff6a487dffffff4748ff71ff88ff6dbeffffff983cff48ffffffff8567ff733c88ffff486dff68ffffff8341ff88ff59ff47ffb596ffff997d4effffffff2e48beff88ffff676dff51ffff6d61ffffff486d70bcffffff68ff483affffff48ff99924effff59b1ff34ff2effbcff88ffffa7ff7185ff61acffffffff96ffb0ff98b5ff4167ff89ffacff7dffcfffffffb0b5ff51ff68ff7dff8956ff27ffffacffb0ffbeff2eff63ffff68bdff57ffff8b99ff20ff71bfffffffff3a68ac9cffffffff4e98bed4ffffff4fc6ffb2ff4effa7b1ffffffffffff738948be67ff61ff69ff9688ffffff4eff7388ff54ffb5ffbcff7dffacffba3fadffffffff515d88ff6dffffffff486d96ffcdff55ff68ff4eff4bff34ff8bffc398ffffffff6d489889ffffffff6d4bff4eff3c983fff83ffffffff3d486d7dffff4e90ffff8bb0ffffff836dff88a0ffffffad48ffa0ff7d99ffffffffff636d3dff5e48ff3cff4f41ffffffff474fff6aff6d26ffb2ff3c544dffffffff6d6771ff63ff47ff3cffffff8bff71ffacc3ff993affffffffff3c6199ffb1ff70ff6dff71beff7d4effffbcff4eff9985ffffa9ff6dff71ff68ff70ffff635effc5ffff6d4fff6996ffffffff6747ff4ebe2f5093ffffff4841ff51ff65ff88ffffffffac9396ffa9ff8dffa5ffd4ff88ffa0ff9cffb2ffbcadffffffff4bff565067ff73ffffffffff57738856ffb97dff47ffffffff4767ff735dff56ffa048ffff8954ffffff6db0ff7361ffff5d4dff65ffff508bffff8b39ff9c99ffffffff83935dff56ff8bffb2ffbcffff9299ffff89a07bffffffff6a998bff8dffa7ff83ffffffffff3a6d4d99ff897bff39aaffffff927dff7bffaaff50b1ffffffff7bffaca799ffa2ffa585afffff8dff92ffafff88ff69ffff8896ffff9219ffff96ff9939ff85ffffffff8b8556ffffff85566affff99cdffffff6589ff8361ffffff9669ff85ff3bff8bffc648ffffff658bff56ff8341ffff96b9ffff1eff327b3affffff5685ff6dff83ff70ffffffff998370ffff8b85ffb63cffff90ff96ff99ff85d6ffffff70ff856aff35ff6d2bffbcffc6ffff3cff8bacffff39ff834bffff8519ffffffffaf563fff9dff96ff8bff59ff85ffffb3987bffffffff7b5699b94effffffffff909970ff548351ffffffadffbdffc64effffffbcff1fff6d89afffffff569098ffff88ff56ff51ffa4ff1cff50ff61ff83ff68ff7096ffffffff4f83bcffc4ff47ff3a9dffffff5667ff7bff99ffa4ff98ff51ff6affbaff85ff2eff6da0ffffffff6a4e99ffb1ff71ffffff6d71ff9983ffc67d93ffffff8bff7099ff69ff96ff98ffffffffb08b9954ffff8bff7b85ffffffff347b85ff5492ffffffff923f83ff4bff63ff697dffffffbc48ffa4ffb1ff98ffa0ff7dffff4f34ff51ffffff895d6193ffffff61ff4f8bff51ff96ff6dff49ff68ff39ff41ffb1ff692eb240ffffff8dff8b71ff93ff88ff9cff2effb1ffafffff475dffffff4f4effffff56ff93ff59ff4d4eff3dff47ffbcffaf99ff2e61ffffff495d5effffffffff4755837169ffffffffff935da7ff4f83ff99ff57ff61ff696dffffffffffff5d3d6dff55ff4fffc593ff9083ff98ffbc7bffffff55ff7bff8bff9cff5db265ffffff6d7bff4b854affffff7bff549dffffffffff5967ff889cad8dff68ffbcffffffff496a8396ffff67ff96a4ffffffffff4e8367b3ff96ffa7ff59ffffac7d93ffffff8d67c3ffff96ffacff6affafffa2ff4dffffac7bff8dffb2ff6dffff6dff6a28ffff4854ffffffac5dff7b3f92ffffff8893ff68ff70ff54ff69ff90ffffff83ff69ff939dff73ff8b7bffcdffa5ffffff48a7ff54ff833947ffffffffff83693affb2b1ffcdffaaff7bffffffff837bff5d93ff54ff70ff8d56ffffffffff69ff939d7bff8b5dff63ffcd47ffffff5693ff3f2eff6d40ffffffffff839693ff9dff59ffbeffb0ff8d3cff54ffffffff89c693ff90ff8dff4e40ffffffff47839ca5ffffff9dadc3ffff937d51ffffff9267ff7bff90ff96ff6965ffffff56ff65ff59ff47c6ffb8ffb155ffffffff898dff9dc6ffb1ffb0ff63ffbeff47ff65ffa2ffbc50ffffffffff936aacadffa7ffa2ffbeff8dff20ff6dff658543ffffffffb39cff9370ffc4ffc0ffffffa7ff93ffafff8bffbfffceff4fff7bd4ffb089ff96ff92ffff93ff497dffff9388ffff92ff99ff7bffffff96ff8bff7bc469ffffff8b99ff7bffa0ff884dffffffff40b07bff6dff71ff73ffb2ff7dff89ffc493ffff40ff50ffb0a73affffffff93ff7b5699ff9dff70ffff70a2ffffffa07b2cffffff4092a4ffffffff47b393ff3fff7b43ffffff56ff3140a7ffffffff597b3cc4ffff8949ffffff96ff937dff7b6dffff7051ffffff88322bffffff8bbf35ffb84effffff407bff88ff93854cffffffff698547ff65ffffffff6385ff8b48ff9cffd2ffc6ff89ffb6ff93ffb0acff56ffffffffff85473a4fff56ffa9ffbe40ffffffff7148ff85ff5eacff40ff56ff73ff43b3ffff8dff9370ffffff937bffacffffff6385ff9dff73ff65bcff9c54ffffff89ff694fff70ff5e50ffff56ffacffff56ffff48ff40ff3affac92ff89ffa27bff9cafffffffff3a6a71ff65ff8551ffffa5ffac61ffff96ffac4affffffa5853cffff7b4cffffff55ff4fac88ffffff8588ff6affff93ffafff85ffffffff3f63bf40ff5756ffffff613cff70ffffffff89566159ff31ff48ffffff856147ffffffff56613c98ffff832bffff51ff8539ffff51ff88ff854affff4773ff3b4fffff93ff51ff7bff71ff85ff70ffb84c4e9bffffff83ff8948ff7bff90ffb2ff3cffffffff967067ff61ff3fffffff45ff704eff3aff3f56ff8bffa5ffff4eff8bff3aff6aff90ffffffffa49670ff85ff3f5dffb2b5ff3940ffffffffff83ff6a3b48ff614eff57ff656dffffff6a6d2bffffffffffffffaf35573fff706d48ff47ff569cffffff5670ff85ff90ff7bff57ffffff639cff706daaffffff5696ffa0ff9cff2effbcb9ffff96ffffb8ffa0ffff6dff9312ff3cffa5ff45ff9cff67b2ff3bffffff47482654ffff61ff6dffffff6d3cff4093ff71ffff4b85ffb8ff4effff835dffff6d7bffff4154ffff67b951ffffff89ffa548ff3cffff61ff51ff4bff89ff7bff63ff5dffff70ffb690ff93ffffffffa793a0ff70ffffb690ffffa798ffff48ff5654c740ffff51ff63ff6a6d4fffffff9355ff61ff4fff85ff8dff65ffff5dff65ff57ff4fff61ffbcffa9ff8d6dffff5eff4f2e4affffffff7bc0ffa0afffb6ff54ff709bffffff9cff93ff92ff85ff5168ffffffa548b8ffb6ff90ffff4070ffb9ffffffff8548ff70bc54ffffffa5853cff4affffffff704f40ff68ff48ff90ffffff3c85ff68ff3fffb8ff6dff51ff57924eff61acffff48ff98ffbcffffff678dff6affa5ffff63ff6a99ff47ff96ffffffff9956d9ffa5ffb6ff47ff83ff8dff904effff56ff9cffa5ff99ff83ff90ffa0ff20ff8dffceffa4ffff9cff8d6d26ffffffff7b56482effffaabc70ffffff6dff6339ff6185ffffff6dff6339ff613a49ffffff56ff9396ffffffff67ff5d9685ff9cff93ff90ff70acff83ffa0ffffffff83ff3c679cff96ffffff476385ffbc49ffffff85ff40a0ff68ffa9ffffff6aff40ff6893ff65ff85ff4fc6ffffff6aff68934eff90ffffa5ffa0b8ffffff488d70ffffff6a85bc6dffff4fff93ffffffff9656409bff8dff83ffb2ffb6ff9cffa0ff4951ffffffff9c8d6dffacb9ffffffff47b2d4ffffb8bcff9b5443ffffff3963ff70ffff63ff70ff83ff8bff3a99ffff96ffa598ffff635effffa5b6ffb9ffffff834954ffff6dff83ffff63ff4056ff54ff90ffac93ffff93ff548dffff85ff61ff702bffffffafff93c69cffffffac61ff5e9bffffffa7ff85ff5663ff71ffff85ff2effbcff9b26ffbbff6d4fffffffff569685ff93ff9cffdaff49ff90ffffffff6d8dff47ffacc6ffbcff9b26ffff494e4350ffffffff964e56ff6affa5ff43ff1cff83ffa4ffffffff85966aff56ff67ff83ffff6a5449ffff412effc6ffffff54ff63ff8d49ff83ff9cb3ffffffff9361ff4f834affffff63b565ffb9ffffffff684eff6563ff4fff9cacffff937bffffffff6356ff6585ff934bb1ffffff7bff93ff4ea0ffb8ff85ff9bffb9ff1dffb1ff43ffdaff49ffffff7bff6d4effaaff3cff40ff2e70ffffff326d54ffff85504c8fffffffffffff7356a7a093ff8dffbcff92ffffa285ffa4ffffc68fffb6ffffffa0ffbe939cffffffffff6dbea4ffbc93ff90ffacffa0ffb8ffa5ff8599ffffff85ff7099ffa23cffffff41ff568fff90ffffa785ff4cff2fff73ffe0ff35ffc4ff3affb67bffffff6148ff3aff4cff7dff7020ffffffffff6d48ff2070a0ff7dff88ffa2ff7bff99ff35ff85ff92ffffa5bcffffff9c70bfffffffa09373ff61b2ffff90ffbdffffa5ff8f85ff8bff3aff88ffb6ffffbc93adffffffff4e83ff688fff8dff90ff7bff5effffffffffffa08f614eff71ff73cdff8bffa7ff4fffbcff5e93ff854affff9cff99b9ffffffffff6156c6ffb2a098ffffff98ffbc8fff56ff92ffffff98a0b1ffb9ffbeffffffff6a7b67ff55ff51ff4cffb2ff4aff41c6ffffff8dffb58fff922bffffffff638fff98b2ff6affbe9cffffff92bcbfffffffffb892bcacffffffff6affbc3241ff4a6dffffff67a0ff99ffa285ffffbc4054ffff61ff63ffb2ffffffff6db263ff6aff1cff68ffffff92be2e48ffffff8d6d4aff88ffff6151ff24ffffff49ff8d63ff6aff613cffffffff9d68bcffa040ffff6a4cffff8f3affff90ff8f7daaffffffb9ffbf99ffa4ff9cffb6ffa2ffffffffac55ff6d8f7bffffff637baaffffff8f56ffaabcffffaa85afffffffaaffa099ff9cff8bffbcffffffffaaa79985ffb3ffadffbdffc4ffb6ff90ffff269865ffffff55ff63ff4f71ff88ff7bffffff7b6385ffff855effffc0ffd66affffffff7bbeff6abc54ffffff8561ff63afffffffffbc7b85ff6165ffffff71ffa7ffbfffaf92ff93ff9cacffffffac7b20ffffffffb84f85ffafff9c8f9babffff8dff8fffa4ff40ffacffbcffa2ffffff838fffa49cff25ff2eff6dff96ffffffff6dff40b6ffa4a0ff96ffc4ff70ff88ffb0ffbeffffffff68b596bcffffff476aac93ffff56ffa0ffa585ffffff8f61ff93ff85ff73ffffffff855661ff71b8ff7bff5eff9c9bffffff8dff8f40ff2eff6dff96ffbcb9ffffffff92b047ffffff858fffb0ff93ff83ff6dffc0ff70ff12bcff4cff73ff20ff4aff9b54ffff6dff5dff68ff8bffff6dff83ff477bffcdff61ff99ffff6185ffff611dffff6d414dffffffffff8361ff6dffbc8f70ff8dff41ffffff6d8f85ffffffffff85bc8f6aacffb0ffffffffb6bcff70ff85ff8b6a54aaffffffff8f894eff3aff4dff99ff85ffffffff8561a5ff41ffa4ff4dff43ff4aff39ffacff9947ff6dff4c50ffffffffff4347ff548f67ff85ff4dff83ff71ffffaaff8fff67ff85ff8dff2eff5dff61ff68ff4aff506dffffffff4fffbc8f6aacffffffff6dffb6ff858fff92c0abffffff8f85ff54ff71daffff7173ffffffffffb5b6678fff7156c3ffff67ff7bffabff6dffffff73997dffb5ffa4ffffffffbc936dff5583ffff8bff7d50ffffaa96ff8dff9bff9cff85afffffff47ffaaff4eff6d8fff9dff9bff96ffacffbcffffffff71b2ff47ffc39cff5693ffff49ff6dff734dffff8399ffff67af57ffffff5d73ff67ff96ffffffffa08361ffbcff93ff54ff6dff4cffaaffacff3f8fff85ffffff926dff67ff47ff85ff8f7bffffff834dff61ff67ffff7bff61ff674cffffff926747ffff67afffff9273ffff6727ff88ff85b2ffffffff9254ff9367ff49ff8dff73ff31ff7dff43ff61ff859dffff8dff6dff93ffffff6a6d71ff9bff41ff31ff5eff4dff73ffff9367ffaf57b3ffffffffffffb07b92ff4db2ff5dff99afff8bffdaffff7b85ffffffffa035678fffffff407bffffafff89ff8bff8fff67b2ffb6ff9cff9bff56ff83ff3bff2654659fffffffff4bff8b6a99ffffffa29290ff8dffadffff834aff31ffff8dff9965ffb6ffff73bcffa4ffffff7d999fffff6dffac25ffffffff63ff8b4099ff9f56ff9bffffff73ff8b99ffffff8b61ff6dff48ff68ffa4ff838fffc5aaff2bffffffffff83ff6163ff8d6d8fff99ff6affff6d67ff31ff56ff9b9cffffffff8f29a0ff50ff90ffaaffff8356ff9b20ffffff65acff6dff2941ffff92ff8fb1ffffffff6affb040ff9056ffacffaaff73ff6dffff6d417bffffffff6156ff4aff7bff43ff6affffff4355ffffffff43c35d3dffb0ff67ffb1ff4bffc56dff57ffffffff71ff9cb2ff7bb325ffffff6db331ffff56bda0ffbfff73ff7dffbcffffff6d55ffe0ffb068ffffb0adffff61ff639bffffff67ff9d68acffffffff55ff9cac68ffa0ff40ffffffffff9da45dac4347ffffacff89ff6d50ffffffffff8fb640a0ff9dff92ff6dffac90ffffff83ff6a6dffac2b93ffffffff964083ff47ffacffff8dff658bff9bffff477bffff71ff7b4affffacff4093ffbbffff7b6dff6a69ffffffffff67ff579c8dff4783ff6a49ffffffffff6d63ff3b28ff26ff4748ff40ffffffffff49678f9cff6dff6aff92ff96ff4aff4043ffffffff67bd48ff419dffff8fff9cff67ffb8ffaaff3bffb6abffff4056ffffff679cffffff676dffacaf9fffffffff8dff325d83ff47ff5673ffffffffffff63ff4328ff325d3dff556dff47ff73ff96ff56ff4093ffff39ff7bff48ffbdffa925ffffac9bffffffff967bacff6dbf54ffffffacffaaa7ff71ff6dff39ff61ffa5ffffffff436a96ffffff5dff656da0ffffff436792ffa5ff45ff5eff61ffff61ff4a56ffffffffa596ac47ffffffff6765ff4796558fffffffffff634baa6aff619bffffffa0634985ffffff6d8fff5dff67ff83ffffffffffff3f564067a0ff6dff73ff50ff90ffffff689c57ff2793ffff5654ffff67ff8fb8ff49ffffff618f85ffffff563f7bffffffffff3268ff3b5d23ff50ff90ff40ff85ff65ff89ffa5ff9bffaaffffffff8f6dff40323fffff7d31ff56ff49ff5443ffff56ff43b951ffffffffffff99ff8f6d20a0ff502cff34ff69ffffffffff4aff434056ff9ca093ffff9373ff49ffffa085ffb8ff9bffffff83ff6dff40ff9367ff71ff7bff85ffb8ff49d2ff28ffa74cffffff73ff6d7bff83ff8bffff8349ffff991fffffff926d24ffffffff65908bff7b43ffc3ffff7b9fffffffad83b6ffffffff6d6a68ffa0ff90ffbcff4193ffffff73ff6d93ff89ff8351ffffff41ff4971ff7b4cffffffffaaa799ffa585ffffffff85ff7348ff8b25ff7dff93ffb0ff50ff519bffffff8b71ff858d4d44ffffffffff9f40bcffc6b0ffafff68ffffffff40bcff4783ff98ffdaff59ffacffcd93ffff408bff90ffffffafbcffffff4bff475dacffc7ffffaf7bffb8ff83ffffacb9ff6dffff92ffbc65ffffffffb848ff4fbcff47ff50ff3cff3b54ffffff4fffacff5d92ff89ff7dff6d4dffffff70b8ff9c3999ffffa7ffc6ffbcffffffffbfacb8ff569bff9885ffffffffff6dff407b92ff8dff8bff73ff89ff83c6b1ffffff567bff83ff99ffbcff89ff7d49ffffffff4d5d83ff59ff9bff4fff85ffffff5d83ff85ff8bff9b56ff8dffffffff99a7ffb9ff39ff739247ff49ffffff4956ff9bff4798ffffff935dff49ff6d7dffffafffacff4dffa0ff6dff49ff70894effff5dff85ff7bffffff5dff6dff8568ff8dff47ffac4e4affffff5dff54ff9683ff90ff98ff59ffffff40ff4fff5d92ffff5d83ffa999ffffc685ffffafff859bffff8349ff8dffffb9ffafffac89ff9c51ffffffbc83ff99ff85ffafff20ff4dff6dffffffffff85b847ff50ffbcff9b92ff6dffa048ffffffb07b56ffff6949ffffff8bafff56ffa089ffffffffac5d93ff4dffb87dffffff859bff7d2bffffa49c44ffffff9fbeff96ffb1ffa0ffd9ff6dff93ff40ffffffff43ffa7be4bff68ff69ff6d5dffff4eff6a56ffffff4e5651ffff6349ff4ab3ffffffaf99ffbaffa5ff9cffb6ffff5dff85ff39ff9cffff57ff8370ffffa5b66dff43ffffc6ffb6ffbcc7ff56ffffff504effbcb9ffffffa56d49ffffff44ff4956ff5dff96ffa0ffff44ff49baffff989cff2bffffffff96ffa5bc67ff514f54ffffffac85ff70ff4effafb18fffffffff49477bff67ff85ff8fff50ff73ffffff4956ffb844ffff70ff49ff6d4effffffb07b9bffffb0daffffffff56b093beffff6dffb0ff92ff732e4cffffffff8f6785ff99ff70ffffffffff7d48c6ff90be56ff89ffc5ff50ffd9ffff8f9cffff89c4ffffffacff99ff9cb8ff5665ffff5698ffffffff553b6aff65ff4bff70ff516dffff9c4affffff4456ff9cff3aff924cffffffbe6740ffffacff98ff8fffafff6dffb6ff89ff9cb1ffffffffff85a4a0a7ffbcffafffa5ffb6ff5eff98ff7bff9b4fab97a6ffffff92ff70bcffa5ffffff92a5ffb9ff3aff65ffb2ff6dacff41ff5cffffffff4d97ff6dff7d63ff96ffffffff4d5dacffb25effcaff70ffffffff63ff5d4897ff5eff89a2ffffff73ff97b83fffff6aa5ffffffffa796ffa273ff4bffa559ffffff486dff5e65ffffb25cff41ff4a99ffffffff9770a2ff3a62ffffffff73a79271ffffff927bff93ff8845ffffffff65b2ffb1ff975fffc3ffff5eff7ba5ff3985ffffff9925ff5c8bffffff95ffb1a2ffb6ffacff85ff71ff65ff3fff5fff88ff92ff8b40ffffff88ff73ffa2b8ff70ff5eff85ff8babffffff5eacff96ffa2ffffffffb8927b85ff39ff83ff8badffffff9371ff8dffffffffff95ff73ff93924eff22ffb1ff4aff85b2ffb8ffffffffb85f6aff73ff97ff83a296ffabffffff6373ff4fffa77dffffff834f62ffffff9cff95711dffff5fff7b6d9dffffffffffa2abffac4f9dffffffffff9792b8ff70ffc2bcffa4ff83ffb6ff3aff96ff567bff45ff88ff99ff8bffffffffffabb8ac92ffa285ffffffff85ac9220ffffffff8885ff9dff6ab8ff3dff56ffb6ff8badffffffffff883aff5eb885ff8b65ffff999cffffffff5f4792629bffffffff65ff5d9997ffffffff5f2585ff735effbbff20ff28ff41ff6dff8dffffffff5dff6385ff6d92ff8dff93ff96ff5fff83ff526affff7bff85baffff5f95ffffff95ff97a5ff9649ffffff73ac50ffff739cff40ffffff7dff5d47ffffff9b5fffa7ff97ff49ff7d6affbaffff5f95ff6dff9c9dffffffff9d40ff496a56ffffff9c9bff5c8b44ffffffff4eff4d99ffab63ff8dffffa585ff41ff45ffffffaba4ffb27bffff7325ffffffb29fff85ff99ffabff90ff8d5cffffffc0ff9fb2ffa5ffacff90ffabff35ff8d40ffff85ff6239ffffffffffffff6852e4b2ffb5ffac7b6aff88ff23ffc2ff8db1ffffff99ff8563ff65ffd5ffdeffd6ff73ff7dff69ffadff629bffffffff40ff5f4f7bff9fff7356ffbaffff6aff99ff85ff5cffffffff7b25ff5c92d0ff83ff7dff24ffff47ffffffabff99bfff856aff5cff7dff40ffccff834eff62ffffffffc2503dffa42effff4f4affff9973ffffff927bc4ffb6ffff73ff99ff9dadffff99b2a2ffff4dff99ffffffa2ffb25dffb87bff25ff6dff65ff9fff73ffffff5d7388ffffff99b8ffa49bff22ff4aff56ffb6ff83ffb196ffffff5f9bffb19cffffb2ff8395afffffffaf97ff90ff98ff9cffffff6ab8ffb18bff53ffffff6d5db9ffff5d8dff95ffffff90afff979dffffff6a90ff20ff8dff47ff955cffffff9597ffb959ffffffff40ff4e6aac9bb0ffffffff7392afffbbff9cff95ff65ff9fffffffffac90ff44ffb299ff8d8bffffffff52ff4dff4b6affffff5f6a95ff56ff4fff47ff707bff71ff8b85ffffffff8db2ff701cff44ff7d4affffffafff4947ff6562ffffffaf99ffadffbcffb2ff9cff95ff7dabffffff99ff902583ffffff8badff6dff73ff8588ffffff7392ff8dffbfff70ff62ffa7ff4fff95ff88ffffffff5fa2ff636a85ffffffffb8855f8bffff7b6d9dffffffffffb5bfff62998bff88ff85ffff7392ffffadff8bff629dffff659559ffffffff71ff85bfff7dff53ff7392ff89ff8bff65ffffff9dffaf47ff68ffffff719dff85ff446aff65ff8bffceff9c52ff4affffff52ff4f5f88ffffffff8863afff8bff71ff5fff8362ff569bffffffff5dff5cffaf998bff6dff89ff1aff7dff9dff95ff8dffff8bffb5ffaf9cff88ffb2b0aaffffffffac7392ff90ff93ffff9096ffff90cfff69ffff93ff73ff839dffb0ffffffaf9bffaaff56ffffffff4fff56ff475cffa79d92ff9fff8bffff9b93ffffffffb2ff6daaffb892ff5696ffff93837bffffffffff4dff475dff637b92ff88ff53ffcfff5fff9fff8b85ffff73ff85ff7bffa7ffffff567bff63ff733a59ffffff56a7ff8595ffffffffa2af92ffb1ffacffffffffa25dff5c92ff83ffbaff3affb0ff8bff93ff56ff96ffff92a4ffb6ff49ff957b97ffffffff9baf52ffffffffff9baf7b5285ff4bff35ff59ff50ff56ffb0ffadff8bffffffff97ff5fff52ffb1bcffb28588ffabff6dff7d65ffffffffffffff6a44a2acffa425ff5cff93ffb0ffffffaf92ff96bcffa5ff4a97ff6dff8bb943ffffff98ff698bff7bffffffaa5cff8b71ffff9083ff92ffffb293ffffff93ff71adff629cffff96ff90ff92ff93ff39ff9cff6920ffffff637173ffff85ff90ffff73ff9fff8596ff98ffff7392ffff9c93ffffff49ff406a44ffffff92712fff3956ffffff636aff56ff85ff8bff93ff83ff88ff62ff9c9bffffffff92bcffb2ff56b8ff9cabffffb2b0ff97a9ffffffff9063bfffffffffffffaa6d435f6aff56ffffafff3dff63ff90ff96ffb5ff47ff565cffacffff63bf85ffffff5dffa4bfffffffffff5fb5ff5db163ff6dffa7ff5296ff9597ffff6dff85ffff6dff851aff62ff4b2effffffa4ff9c6aff838bffff56ff6affffffb5ffafaa90ff20ff62ff83ffc8ff6dff97ff48ff504fff93ffffffabffb2b8ff9bffffff63ff6d41ff9bffbfffa796ff2bff83ff8dff3fffffffff43ff6396ff9f6affbaffff6d92aaffffffffffff6dcd43ffa796ff92ff8dffab63afffff4939a9ffffffffff44528bffb8ff962fff5eff89658fffff97ff5effafffa9ff71ff7dffc3ff8dffff52ff47ff73ff53ff2fff93ff6dff3d96ffffffffff7ba4856a56ff39ffabffffff40ff7bafffff4dff52ff6dff733affcfff3dff39ffff7b56ffffaf41ff53ff70ff8fff89ffffffffff3a9071ffa97b2faaffffffafff6daaff97ff5683ffffff5e5fff97ff8f95ffffff7bff83aa62ffffffff5daf7bffa5ff7dff96ff73ff88ff93ffff71ff8fff73ff936dff83ffff96ff5fff6d97ffff7198ffffffffadafff855fff6aff5eff979b4fffffff44ffb2ff9973ff6d9cffffffff404eff5d5fff68ff44ffa4ff8dff98ff3aff5effff5db2ff50ff53ff95ffffff73ffb8ff7badffafff56ff9596ff83ffffffffffabff68527bff7392ff88ff8dffa4aaffffff59719cffffff525f41ffff4f7dffffffff9b927162ffffffff90714fff976dff1d9dffffff73a9ffa5ffadff83ff70ffffff969dff8fff6dff2fff50ffa9ff88ff31ff73ff70aaff9c49ffff90ff8fffffffb88fff83ff68ff4dff3fff49ff506dff8dff93ff9cff59ffffff835d73ffff83b3ffffffffaa416d53ffffffafff96ff735d97ffff92ffaa9bffffac95ffffaf7dffffffff9697ff9bffaaffb2ff6d7bff8d6543ffffffffff6d7baf90ff8dff88b051ffff92ff96ff88ff99ffff8522ffff96b3ffffff70719cffffffff85ff507b92ff89ff88ffffff9983ff9649ffff69ff898bffffff967bffa7ff49733affff99ff9bffffb29cff28ffffb1ffaaffb8ff9fffa9ffbaff28ffb2ff9c92ff3262ffff73ff89ff7bff4fffffffad88ff926259ffff71ff73ff5fff85ff7b51ffff62ff7bff9dff83ff8d95ffff83ffffff83ff7bb2a4ffffff95b2ffaa5cffffb22cffff5cffa4baffffff316d73ff8b40ffffb2b0ffff7bff8bff85ff47ffa9ff5fff9bff59ff28ffb8a2ffff85ff92ff8843ffff85ffffff5fb8ff52ff73ff40ff88ff9fff9b92ff62ff70ffffffffff485f85ff88ffb19296ffff40ff9656ffffff88ff41ff56b8a9ffffff409251ffffffffff40857b5f95ffffffc2adff96c3ffffffff49a4b88bffffff8b4fff95b04effffffff43ff9d7bffb2ff7392ffaaff4affa9ff89ff8bffffff99ff95a2b0ffffff73ff7ba4ffffffba9ca2ffb0ffaaffcaffff7b95ffffff65af51ff9650ffb844ffffffb262ff99ff96ff95ff9cff71ffb093ffffffff485cb2ffb5ff4bff51ff39ffbaffd0ffb8ff70ffbfffffffff96aaff5663a9ff1dffffffa9498bff9c8fffffffffff88b892ff7dff83ff9bffa9a4ffc4ffff95b0ffffb8b1ffffff70ff92b88f974cffffffff63aaa7ff97ffa5ff7dffffffffff639799b8ff5dffaaff85ff71ffffffa7ff9dffa57bff936aff8bacffffff9273ffffffa792ff96ff90aaffb0ffff73a5ffff90ff92ff8bff8369ffffbc93ffffffffff8b90ff93bfadc3ffff8539b5ffffff73ff8bffb599ff83ff56ff2eff69ff71ff70ffd9ffbcff8dff43b9ffffffffff8963ff73bfffa7ff69b5ff96ff93ff43ff974cffffffaaffb97bff7dff739fffffff9dff977bff85ff719bffffffffff90bf63ff5e99ff85ffcfff6988ffffff9f8dff93ffbfff89ff88ffff73ff7bff93ffffff68ff936aff83ff8896ff49ffffff96a7ffbf9dffff8d98b2ffffff7b4fffff73ff8848ff40ffb5ffbbff93ff7099ffffff9271ff93ff85ffbfff88c36dffffffbc7bffffffffffa263adffbc92ff89ff73ff8bacffff8bff73ff8588ffffbcffac2fffffff92bcd9ffff8839ffffff735dffffffffff48634d6a6dffff6388ff8bffff7b9bff3999ffffff856356ffffaaffffff9989bfff88ffff9963ffff99d5ffa7ff39ffb1ff85b5afffffff5e4fffff6d4dff49ff44ff39ffffffff7393ff995d97ffffff90ffa9ffad5dffb843ffff43ff4956ffff712fff4cffffff6dbfff97ffafff89ff93ff9b6affffffff475d928551ffffffb299ff98ffacff88ffffffffaf8b47ffacff9fff9bffffac8885ffffffff907b6a97ffffff89ff88636dff7dffff6dff43ff905165ffffffffaaa949ffacff71ffffffffff4939aa90ff89ff43ffb1ff97ffbfffffb1acff2fff5663ffffffff398563ff8bff3a59ffffffff9749ff8dff85634cffff8bffacff5eff2bff4c65ffffff44ff654351ffff714fff93ffffffff6a4196ff5dff9fff4cff99ffbfff45ff92ff65ffffa9ff68ffb851ff4fff93ff906d8fa6ffffffff8f5f95ff97ff5dffa4ff93ffffb6a7ffff6388ff73ff9cffff5fb1ffff43ff8885ffffffff955fff5d7bff6dff98ffcfff93ff5eff73ff9c51ffffa4ffb6ffbaff85ffdaffa5ffd0ffb1ffb2ff98ffffffa46a2effffff69af47ff7340ffffffff8fff8540ff8863ff93ff43ff7356ffffffb3a5ffa7ff9cffb159ffffff565f4affffff97ff71ffb56aff63ff93ff73ff69ffffffff518fff975dffb16dffff8dff93ff8fff512effffb2ff8fff99cfffffff907bffb1ff25afffff6dff8588ffff90ff8fff6dff972ba6ff9bffffff836dff5fff7bffacffb5ffffffffff5d448f6dff71ff73ff5f51ffffff4d6dff5fffb1ff69ff951affffff9d6a9bff63ff88ffffffff95b2b1ff90ff88ff6dff99ff9b5cffff6affb2ff99ff3aff9cff8fffffb28dffc5ffff8d71ffff449b52ffffffffff6352ffb25f71ff5dff6dff7bff9b85ffff99ff8fff8559aaffffffffaaff56ff965dff85ff51ff5eff9bff8dff6d8fffafffdfffc3ffbdff93ffd0ff9ca9ffffff44ff5fff96ffb248ff90ff98ffffff85aa88ff56ffb6ffa6ffff8fffaaff9cb5ffffff8f6aff88acffff8f59ffff8fd0ffffff8fb54effffff6399ff9040ffffffb599ff905cffb0ffffffacffb2aab1ffffff8dff90aa71adffff97ff88ff8bffffff888bff9bff96ff9752ffffff9b8bacffff7b6dffffffff8bffb2aaff435fadffff7bd0ffffff95ff717b1affff85ff6d8fffffff9b856365ffffff8fffad5fff99ff65ff85ff63ffff85ff8fff99b2ff59ff88aba0a1ffffff6988ff93ffffff54ff5eff4dff68ff886aff8bff71ff9083ffffffff574d5198ffffff7d67ff839cffffff904dff47ff2cff35ff50ffd4afffffff8db2ff96ff90ffffffffad7196ffb5ffb0ffacff6affffffffb5ff6ab0ff9f4effbc89ffffff9f4effbc3fffff71cd93ffff93ffffff8968ff98ffff98b2ffc09cff7bffa7ff83ff40ffbcff70b6ffffff5698ff83ff40ff90ff5054ffff7dff93ffbcff96ff90ffbaff2cff7bffb6afffffc6ffb2ff96ff90ffb0ff88ffffff71a5ff8b98ffffff63ffa598ff96ff9054b3ffffff4d90ffffffffff9367567198ff63ffff6dffac7dffffff7d98bcff88bdffff67ff63ff71ffffffff67a58dff9647ffbeff4fff6affff93b0ffffff50673fff20ff7bffffa590ffff63ff479869a6ffffffffafffa6bcffc4ffc6ffb2ff6896ff70ff3fffbeff51ffa9ffb0ffff90a0ff9fff9dffffbaffffffff7bafff516a99ffc3ff31ffb2ffa5ff9fff9dffa689ffff837dffff5498ffffffa9ff6996ff9f88ffff9dffa08daaffffff6abcffffffff6771ff7d51ffff67ff6d8dff7bffffb68bffb9ff88a6ffffff7083ff8bff88ff8daaffff8db5ffffffff67839cff91ff93ff96ff7bafffffffff96a683ff7d69ffff93ff88acffff99ff93b0a4ffff93ff8dffffffff8da669ffffff6da670ff4fff61ffd083ffffffffb23dff3a68ff4789ffffff5c83ff4ea0ffffffff4789a631ffffffffffff93bc8d89a6ff3cffa4ff6affaa88ffffff9dff938dff63ffffff678dff71ff93ff7dff54ff96ffacff7b47ffbe2effffffff4d3aa0ffb8ff88ffd0ff41ff2e20ffffaaffa698ffffffff8988a6ff96ff7bffa4ff98ffffa040ffff6720ffffff8dbc2effffff837bd0ffffffff98ff9621ff6aa6ffa43c56ffff6aff98ffffff9388ffa4ffff8d6dffff8dff936aa64b48ffff67ff96ffacff4eff91ff51ffb0ff9dff93ffffffffffff40416990ff9183ffffffffffbc7b8396ff9fff8dffa05daaffffff6789ff83ff4eff7bffff89ff83ffbeffb6ffa0ff9cffffff7d678dff24ffff838b56ffac35ffffff3d4eff8dff6dff83ffbcff7dffff8396ff7bffaa50ffffffff4dff5c96ff9c83ff8dff4bff9fffffffff96839067b3ffffff9cff9683ffff7dff9667ff9dff93ff7ba4ffffffffff41ff546a9683ff89ffffffff7dff569cff9dffa4ff83a6ffa08dffffffff4e568dff9632ffffff968329ffffff83ffaa882848ffffffff279083ffa4ff70ff8dff9fff93ff8bffffff5269ff83ff96ff91ff93ffa4ff637bffb8ffa5ffb3ff51ff574743ffff8dff7dff71ff83ffff839cffff71b9ff54ffff6dff4f4dffffffffff4b6793ffb989ffa5ffafff83ff70ffa4ff43ff54ff7d56ffffff9c8d6affff40ff4e7bffffffa7ff8898ff83ff8db3ffffffff67ff9356ff8d71ff24ff402effffff9c8dff98b2ffffffff834fff6771ff6aff7dff91ff70ff93ffafffffff6d719fffffff7d6aa4ffacffffff6367b3ffffffff714d83ffacffa5ff9fff98daffff88ff7da996b1ffff61ff8885ffff90ff85ff93ff8dffff85ff9fff93ff7dff89ffff9398ffffff41ff476ab9a6ffffff936affff9389ff91ffb9ff35b2ffff57ff6aff8dff85a5ffffff8d56ff85ff63ff7dff91ffffa693ffff5668ffb9ffff8d50ffffff4eff856aa4ffffff49ffa6ff8d634743ffffff8da0ff93ff983fffffffff50b9ff6dff8da6ffa59cffffffffa63556ff63ff8dff7dff6dff90ff91ffc1ffa0ff85b3ffffffffffff355661ff6757a5ffbbff8bff1fff5dff63ff89ff6dffffff6a6d93ff85ffffffa5704f48ffffffffff905d6aff85ff9396bdffff47ff93ff85ff8d52ffffff61ff719cffa0ff90ff6d83ffffffffff67ff63496aff3d36ff18ff45ffff43ff83ffa0ff8dff90ff45ff98aaffffffffbc6aff3d41ffa5ff67a6ffff6a3cffffffff43bc6aff83d0ffffffff4867ff63262effffff63a650ffffffa7ff9367ff43ff634754ffffffffff68bcbaff9cffa46aff83ffffffc6ff68ff6d48ff4fff50ffa5ff54ffffffff54bc6a96ffff6a93ffffffb29c45a6ff89ff90ffffffff485d6aff83aaffffff835cffa4ffaaa0ffffaa52ffffaaffb5ff83ff9cbdafffffffff8d9fffbaa0ff98ffffffff54ff937198a6ffa44bffffffffffff6d90bc54ff85ff70ff6896ffffffaa68ff71ffff6dffada4ff89ff90ffff70b9ffff7024a6ffb2ff9cacffff68ffff68ffffffffffa04e6aff9c23ff4196ffa9ff8dff7d93ffa5ffb9ff83ffaaffffffff5c5dff714fff6754ffffffffff2f5d4354ff9352ffffff9093ff984bffffffff6771ffa0ff5cffa996ffac24ffffff67ff5db249ff8551ffff48ff63ffa6ffceff90ff4bff24ffa9ff68ff985effffffffff49ba43ff906aff83ffffffffa5b29cff96ffbaffff8598ffafffa4a6ff52ffacb18fffffff904fff4dffffff694fff57ff483affffffb64fc6ffacffffffffff4fbcffb06a90ff89ff9dffc6ff73ffa5ff96ffa67bffffff963dff4fff7dff45ff404effffff4f7151ffffa65effffff8390ff9643ffff70ff96ff4d61ffffffffffffffa5564ea6ff8d6170ffff6354ff5effffffa64e24ff90ffbd8fffffff9688ffa5ff56ff8dff51ff7b85ffffffffffffa5a63f61ff718fff99ff88ffffffaf96ffa6ff8d85ff7bffffa6ff7bb0ffffffffffff7b57daa63a5effffff8dff7b47ff57ff719db3ffffff71b0ff88ff8dffffff6185ffafff63a6ffb64bffffffffff96bc6aff8dff88aaff9c52ffffff6aff8371b19bffffffff8999ff9f6affffffffff5143ff8dff8b689cff9fff99ffb0ff90a6ff41ffffff71ff6a51ffffff437dffa4a6ff7bff25ff4bffbcff56ffb0ff89ff9093ffffffff63438fff90ffffff63ff6743ff3cff7bff71ff73ff9096ff35ffffff63ff67ff6aff4043a6ffff9625ffffff6a639bffffff1eff323dff43ff36ff2bff71ff31ff9b4754ffffffff548fb6ff93ffb0ffbdff90ffff7d9dffffffb0939fffffbdb3ffffffffff7d436aff835496ff9bb1ffffff436affa6ffffff43ff9c8fbdff50ffb0ff9049ffffff61ff43a0ffbcff31ff89ffb024ffff96ff9cff47ffffff68ff9dff93ff47a68dff9bffff7dff476affffff7dff476731ff2469ffffffff47ff7b6a8bffffff9683ff9c91ffff3dff6d41ffffff916d27ffffffff8ba64749ffffffff83965dff6d43ffffff9683b1ffffffffff473a6affb0a693ffffffff435d7dff9bff7b63ff31ffffffffff6a689ca6ffa0ff438dffffff83a6ff6dff41ff96904dffffffff4dafff3b6affffffffff633254ff1cff2aff93ff686aff9cff4dff50ff3196ff57ff3fff9052ffff61ffffffff479661ffffffb3a69bff2bff49ff71ff6dffa063ff41ffa7ff51ff7b85ffff8dff8fffceff83ffff8390ff24ffbdff1effc6ff31ff9bffffffffff43b3ff8fa0ff686a96ff4bff7d5e44ffffffff8999aaff7dff88ff91ff67ff93ff7bff96ffffffff8b9971ff96ffb1ffff8dff4dff93ff88ff7bff49ff69ffc4ff96a6ffffffa689ff7bff969bffffff6796ffaaff49513affff63ff93ffffff6d93ffafff9bffbda4ffc4ffb9ffffff70a496ff5cffa04effffa5ff63ff7b85ffffffffff964ea443ff89ffceff50ffffff63ff6d6aff8d85ffffffff8596ff9c6dff89ff4eafffff89b1ffffff83ff9c6dbdffffffb2a4ffa093ffff83ff63ff412bffffffa093ff8551ffff70a5ffffaab9ffff63548fffffffffba85ffbdff69a0ff50ffff85ff8bffb8ffb0ffbdff4dff69a6ff93ff9cffffffbaffaaff8340ff50ff9c96ff28444cffffffff567049ffffffffb0ff834ea6ff88ffffff4b4e4dffff83ffa6b161ffff91ff966dffffffff496871ffa99cffffff494dffffffffff56ff688fff5dffb0cdff4da4ff88ff54ff8ba6ffa08dffffffffff48a64eff5d61ffffffff8d5d6dff683dff4743ffff88ff96ffa690ffffb0ff8d5effffff91ff968369ffff71ff8dff8885ffff5dff73ff3bff93ff7bffffffffff8d61a65dff9c51ff85ffffff40a656ff69ff27ffff8d5e44ffffffffff935661ff6944ff85ff71ff73ff47ff4f4c4affffffffbc6ab6ffceffb8ff70ffff8fa9ffa4ffffffff705dff69ff906affff7da9ff24ff57ffa5ff93ffffb34dff7b43ffffffffffa47dff4dff835dff6d6aff5cff934effff4effbc52ffff69ff5dffdaff73ff4eff90ff9344ffffff67a931ffffff5dff43b9ff5763ff85ffffff4d63ff7bff739bffff9bff434affffff5dff638fff83ff9b5effffffff85a4baffda4cffffffffa9638fff9bb1ffffffb98fff9bff89ffffffff4e9893ff9fffa5ffdaffffff67939cffffffff6dff678fb8ff5044b6ffffffff70c6ff449cff96ff9fff90ff85ffff98bdb3ffffff937bff57ff67ff89ff63b0ffffffff7067baff1eff93ffc6ffb0ff98b1ffff6aff47ffff83ff8967ff2bffa5ff2eff4aff63ff7bff9bff85ff9869ffffa4ff70ffb0ff93ff894ca697ffffffbc90ff9cffff8bb2ffc9ffffffa5b2a0ff3cffffff9769ffa0ffb2ff99ff54ffd0ff90ff4e89ffffff67ff7b96ff91ff3cff7dff9fff89ffff83ff919dffffffa547ff67ff919cffffff47ff678931ffffff7b91ff9027ffffff6983ff7dff9f43ffffffff7d4fff6741ff5cbbadffffffffff5467bcff70ffa090ffffffa09789ff31ff7dffffba8dffffff6989beffffff96ff7dc4ffb83cffb2ffff8391ff9cffff8999ffffffff6967ff8b96ff99ff9cff7d71a7ffffffffff7d3c4dff4bff67ffcc68ffa0ff5c24ffffff89acffffffff43ff89b3baa0ffffffad83ffb650ffffffff8d6dff4769a6ffb8ff9044ffffffff5483ff919cff96ff8bff89afffffffffff6daf5dffa0ffa5ff9f8dff7bff4fffffff697bff5dff7d91ffffffffa567ff69838bffff63ff67ff4731ffffff8391ff99ffa7ff31ffb64effff7bff91acffff69ffaf90ffffffa067ff7bff90ff4effffffffffb9a683ff6769ffb6ff4eff70ff995d97ffffff5091ff7dff8dff89ffffff89ff7d5dff63ffa0ff67ff901f5effffff637dbbb0ffffffa0ffb0ff891fff2eff24ffbbffffffffb03cb2ff447dff2c20ffffffff634170ffffffff96416944ff48ff54ff4d4cffffff97b0ff9cffb2ffa0ff7dffffffb083ff718dff50ffffff70ff69ffa983ff97ffbcff73ff5447ffff7b4c4affffffff47ff974f7bffffff446aff4dff4eff7dff8dff71ff9c63ffffb0ff83619bffffffaf8dff6aff70ffffffff907b6affc4ffffffff6a7083ff9bffba26ff24ff89bcff4affffffff43a0ffb8ff9b6a44ffffffff269dc4ffb8ff44ffffff54ffa02effacff99ff70ff4aff5cff7dc6ffdab0ffffff5247ff5d31ffffffff5d434420ff4caaffffff638dff97ff7b85ffff4dff63ff4eff5dff67ff8998a2ffffffff44baff83ffffffffbaff4ee0a0ffc4ffb8ff85b6ff4cffff7bffaca4ffff67456aff9bffff6988ffffb3ff83b2ffffac4aff50ffffff57ff4fce71ff31ff98ffff69ffb5ff51ff4fffbaffb8ffff4f8fff7dffc4ff4cffafff61ff4bff85ffffff9061ff69ff7bff96ff9dffa4ff9b83ffffff5dff61838dff31ffff6a88aaffffffff5d834fff67ff8dffff6743ffffff7bff67444cff4bff90ff4aff85a2ffffffffffb03baaff7dff9b83ff5cffd3ffbfff85ff4eff51ff3fff93ff57ff8d4dffffffff5d44ff4e6aff85ff7bff98ff2eff4d9795ffffffff2effaa96ffffffff4f69aaffa29bff23ffc390ff7dff98ffffff8dff8873ff8bff90ff694affffff8d4348ffffff9bff8547acffffff435dff8dff9bff5effff5d3dff44ff52ffacff4eff85ff4dffffffb183ff9bffff5788ff23ff859697ffffff67ff4d836dffffffff635654ff41ff45ff5dff6dffb2ff85ff83ffffff858daa8fffffffff83aaff673aff8dff44ff16ff4affb0ffbe20ffffff836795ffffffa997ff9cff9bff71ffff5daaff88ff8dff85ffb051ffffffffb29cff8fa99353ffffffff6d8fa4ffffff70b6b2ffbcffadffe2ffbaff88ff8dff90ff9dffffffff548990ff91a2ffff6dff61ff89ff7dffff89afff8fffbdff9dff8dffff91c4ffffadb6ffff70ff89ff8fb2ff88aaffffffffb0aaffa261ff71ff544affffffff6dff9083a2ffa4ff8f53ffffffff708fff7da697ffffff8f4effffffff7b9147ff8fffa0ff97ceffff3bff7dd0ff3a24ffffff89ff56ffaaffb22698ffffffff7da470ff90ff88ff9893ffffff63ff9fff97a6ffa085ffffff9083ff71ff7bffffff4c67ff53a2ffac95abffffffffff49ff4f70ceffa74effd6ffbaffdaffbcffff9c9dffffff85b65effffffb8bcff98ff85ff88b2ffffff5e93ff9044ffffb2ffff6aff638fff19ffa4ffadff83ff88ffb3ffff6390ff25ff7bffff8f9b43ffff6aff88ff90ff97ff9bff8fb1ffffff6db2ffa0ff7bff9bffa4ff9d5cffff88ffb8ff90ffa0ff97ff8fffffb25eff50ff40ff70ffffff5dff63bcff8fffa9ff9bff9c4352ffffffff6d4ea4ff44ff5e4cffff7dffffff4d56ff7dff6dff43ffb2ff44ff6aff97ff8963ff51ffffff6873ff83ff63ff8b71ffffffff7163a4ff88ff85ff51ff5e4cffffffff9056ff976335ffffffff9088ff9363ff83ff71ffffff6a93ff88c3ff45ffb61dffff71ff63cfffff97b0ffffff6393ff883fff8dffffff96ff99639bffffff5663ff71ff9b8fffff90ff9bff71ff73ff88ff6dffffc3b0b9a6ffffffff63ff8b4bff89bfffd5ff83ffffffffbc4f6aff6396ff85ff43ffabff7dff68ffa9ff9dff8dffff6dff5dff63ff43ffa78fffffffffbc906a3fffffffff514f71ff7dff83ff25ff8dff89ff739bffffffffff7090bcff446aff68ffce52ffffff908b5cffffff5cff4490ff99ff70ffb2a0ffc4ffff63ffacff89ffb288ffffff8d6dff8fff96ff4aff514cffffff5dffbcffa790ffabff8dffb2ff9db0aaffffffff936a7bff4cff83ff88ffffff4744ff93ff98ff4cff7dff89ff8bff88ff3fff9bff8da6ffffff3fff63ff4fffbcff9bff88ff83ff4490ff8daaffffffff4352ff4f96ff8d5369ffffaaff8fff83ffb0ff99ff8bff63ff7dff73ffffff90ff964d9bffff8f8dff48ffffff9d63ffb0abffffff8f63ff7bff73ff5dc3ffffff9b96b1ffffff6d8f9cffff8fffffff63ff6a90ff96ff9baaffe6ff9c52ffff90ffb2ffa0ffffffffffc3438f6dff73ff63ff9b96ffc45cffffff5c96ff9bff9dff4cffb0ff47ff9cffb2ff8dff6369afffffff69ff4fff717bff83ffafffffffff6943ff56a7ff83ffafaaff5eff97ff8f95a1ffffff6388ff70ffffffffb0ff8850ff3c8bff44ff1dff54ffacffb8ff49ff6dff8dffffffff6988ff514fa1ffffff8399abffff83b5ffff71ffaf95ff7090ffffff4761ff6398ffff97ff9bff54ff4cffffff9b71ff4cff70ff47ff90cdff24ff41ff85ffff4cb8ffb9ffff89acffffffffff9bd0ffb69cffac50beffffff4c8db2ffffb895ffff6798ff44a262a3

private lemma ok0 : checkCert 0x200000000000000000000000001210004000040000000000000000000001 0x4000c5449040000000000000000000000000 36655 10 code0 = true := by
  decide +kernel

private def code1 : ℕ := 0xffff38ff2eff80ffff3963ffff7dafffff5ec0ff34ffffffffaf8063ff40ffffff67ff4350ff70ffa5ffafff41ff49ffff696bff1dffff6bff933fff4fffb9ff5ea2ff8fffffffffff9e9d63ff5ea2ffc5aaffffffffffbfa3a29eac42ffffff83ff93ff80a279ffffff5e53ff5dffa2ffffffff8f53ff57636dffb9ff3bff38ff6765ffffffff506383ffabff5cff79ff70ff529affffff76a2ff9aff67ff82ff12ffbeff8fffffffffffff67508ba2ff8f9eff9db8ff38ff5c92ffff5cff70ffffff4350ff24ff38ff7dffffffff9e697065ff34ff5eff79a2ffffffffff5c5dff63a250ffff63ffaa56ff65ffffffffff4fa25d7dff7669ff79ffffffffff439ea250ff80ffff633cff33ffffa27dffff9e8fffab53ffffffff43ffa28063ff40ff5c59ffffa249ffffffff436380ff70ff79c5ffffffff76b1a2ffaaacffffffffa7baff8b9effbcbe42ffff9eff5cffa282ffffff65a252ffffffffffa753ffc5639effd4ffcbffb9ff82ffceffff9e56ff49ff43ff38ff79ffc6ff7db8ffffffffffbe4250ffc6ff56ffd4ff389e9297ffffff42ff6550ff80ffffffff42839eff92ff9dff93ff80ffff79ff9dff89ff92ceffffff92b8ff8097ffffffa792ff7953ffff9da3a2ffffff79385c62ffffff9d62ff52ff4bffbaffff625effff65ff83ffbaff92afff76ff43ffff8b64ffff653fff3dff67ffffff536582ffffff9e97ff92ff3859ffffff978bff79ff9dff3dff93ffff6b83ffffff8345874058ffffa7ff92ffffff5e79ff65ffffff8b6540ff73ff93baffa3ffff48ff56ff50ff46ff3bffffff679effffffffaa9756ff92a5ffcbffc2ff6bff93ff8759ffff9753ff73ff4bffffff92424fffbbff8cffffffff5059ff82ff629effaaffa2ffff59ff4b92ff6bff52a7ffffff35ff6bff535631ffffffa5ffcc8f7dffffffff3c924fff8bffa3ff73ff8941ff4963ffffffffffa7aa79705cffffffff53a779ff63ff65ff925dffffff5965ff5cff92ff58ff89ffb9ff38ff49ff79abffffffa779ff92ffffff5697ff79baffabff70c599ffff89ff43ff92ff39ff6bffccff52ff48ff46ff9dff62ffffffffff43ff529effaa9742ff92ffc0ff9dff70ff9affff9236ff82ffff6b623cffff62ff45ffff40ff36ff4270ff4fffafff9dff92ff485c51ffffffaf69ffb8ffff83ff6dff89ff97ff9242ffffff8083ffbcff97ff92baffffffad8349ffc4ffff92ff629affc3ff56ff82ffffffff80ff9783a2ffa5ffffff97b892ffc4ffff9956ff76aaffffffada2ff40ff5cb2ffffff409258caffffffffa79979ff83ff97ffff929effff627dffff4342ffbfff48ff70ffffffffff659e8397ffb2ff99ffff653fffff5eff65c4ff82ffadffcdff5239ff67ffffff9eff4262ff9affbaffa2ffffff53ff9956ffa2ff42ffb270ff52ff925c95ffffffffa78b76ff93ff80ff87ff65ffffff436dff5eff62ffff8b92ff3cff52ff709effffff425cff62a3ffffffff9e8bffa3ff76ff82ff8963ffff3dff42ff5da2ffff42ff5d69ff79ffffff9e5dff53ffbcffa3ff8265ffffff80ff7da3ff645effffffff6359ff7d8052ffff80ff63ff76ff40ff5c62ffffffff5e50639297ffff79ff7dff92ff9eff43ff5dffff9eff5dff625cffaf95ffffffff638042ff62ffff5c79ff52ff6bffff6292ffff6dff5c48ff82ff38ffffff6597ff795dffff87ff97ff63ff6dff5c53ffff65ff798bffffff6397ff79c5ffffff70ba40ffff5dff63ffacffa2a399ffffffa7ff9599ff97ff80ffffffff897042ffc4ffacff12ff62ff8cffc083ffff9e5649ffffff6235ff83ffb9ffffffad79ff52ff3840ff16ff43ff36ff82ff59584dffff5dff83ffa3ff80ff2effffff6b92ff34ff3dff7dff2e3fff39ffff5887ffc4ff62ffffffff4f586bff87ffb838ffffffff7d5d4dff80ff38ff62ff5297ffff7959ffffff8cff83ff9265ff7dff5948ffffffffff9d58928389ffffffffff6d624f80ffff5e38ff40ffff7d48ff92ff3fff5942ffffff83ff879effff59adffff92b1ffff8389ff25ffffff89ff9eff925dff59348bffffffff839358ffff659effff9ecbffceffff5899ffff835dffff79ff70ff8097ffffff8358ff7939ffffff6b99ff9eff9792ffffffff95ff924f6bff87ff97b8ffffff7993ff99ff97ff92ff346dff89ffffff3858ff6dffdd31ffff837dffffff795948ffc4a7ffff8bffa7ff97ff95ffffff6280ff8bff58ff41ff5eff708349ffffff4270ff92ffb2ffc0ff80ff5eff6267ffffff5838ffc0ff24ff42ff70ff7d82ffffff5280ff70ffffff8b83ff97ff59ffffffff834f80ff4042ff22ff9dff5effceffc4ff7da2ffc0ffffffffff3d9e5370ff569affffffff80ff9e425349ffffff678051ffffff709aff9effb8ff69ff80b2ffff8030ffacffff9dff99ff8f92ffffff354fff46ff20ffff92ff709eff30ff80ffff9252ffffffff8f534249ffff9251ff4d4863ffffffff536d9effffffffb2ff5333ff459a56ffceff12ffffff97bc42ffff7999ff59ffff832bff825c32ffffffff99ff97ff5242ff7dffa580ff82ff40ff70ffffffffff709eff6253ff7697ffbbaaff43ffacffffff97ff509eff8c92ffffa7ff76ff99ffaca3ffc0ff9dffffff4ba7ffffffff5d808bff7683ffc1ff43ffb8ffffff58baffb1ff7692ffffffbaff42bc40ffc0ffffff8042ff7dff62ff76ff3849ff82a2ffffff49a2ffaaff515cb3ffffff8367ff97ffceffffff5387ffa7ff97ff99ff7dffb3ffafffb9ffc0ff5062ff41ff43ffff99ff9764ffffff659e95ff22ffc4ffffffff3d53ff679759ffffff7d83ff8b3fffffff9eff582eff38ff80ff5dff52ff6bff41ffc0ffc4ffff49ff7042ffff5248324affffff895dff53ff80ff95ff79ffa5ff64ff5eff63ffc1ff93ff65ffffff50bcffff6380ff9dff39ffc1ff08ff23ffffffff705dbcff807dff64ff5eff79ff8b97ffffff9765ff3259ffffff7d9dff97afffffff9da5ff97ffffffa583ff97ff4dffafa3ffad62ffffffff6563bcff5cff4fffdeff40ff62ffff7dff89afffff7dff579dffff8370ffffffff5736bc10ffffffbc8343ffff53baff56ffffbaff89ad9affffffffffffff7d42537097ff9abcff62ff5effff625cffff9dff9a56ff8bffffffffffffc3534263ff629780aaffffffffa5624fff67ffa2ff63ffffffafff67ff6283bcffffa55effff6732ff93ff8bffc3ff5392ffffffffff8997ffa3baffadff51ff41ffa7bcff3cffffffff50574262ffffffff6d575cc6ffff4fff7980ffffffffa38997ffa7ff5049ffffffff6397ffa357ffa2ff65ffff97baffbdffa7aaffffffff6b3862ffc6ff80ff505effffff80ff32ba8bffffffff67bc92ff9aabffffffff6292ff51ff6542ffc65dffffffffff426380ffba97ff79c599ffffffff677d6dff5cff45ff40ffff67ffffff366dff43ff49ff67ff46ffadff56ffff34ff7d32ff59ff6b53ff129aff38ff8bffffffff637d67ff6dffff63ff5d53ffff5c38ffff6b46ff24ffffffff536dff67a3ff97ff6965a2ffffffffc370ff7d97ff57ff5cffa5ff87ff8baaffffff4263ff38ffa2ff34ffffffab67ff3fff5dff69ffb9ff57ffc3ffa56dff4dff4192ffffff677dff56ff92ff6595ffffffffffff57539765ff693dff49ffffffff9aff9d97b1ff57ff32ff42ffff5745ffff9792ffff92d7ff41ff39ffa56db5ffff97ff87ff67ff3cffff53ff4570ff3b51ffffff5067ff63ff59ff4dff80ffffffff9a5967ff6d46ffffff976d40ffffaf5dffff678bffb5ff41ff4999ffffffffff5ca383ff3c67ff6bff40ff5dffb5ff41ff4dff65ffaf62ffff97ff65ff63ff70ff57ff42ff3fffb5ffffff97ff67a2ffaaff621cffffff7dffbd9749ffff8b25ff99ff925e9effffffa2ffad22ff62ff1effffffff36356357ffffffff5c5dff62a245ffff672bffff9dc6ffff67baffff36ff50ffffff435dff6340ff62ff4bffa3ffbaffc6ff4f33ffffffff4397ff45ff6722ff6251ffc5ff56ffffffff834340ff80ff45ff62ff9dff57ff6942ffffffff5992ff7dff57ffaaff6297ffffbc9dffb6ff69a7ffff9affa2ffffff976792ffff97c3ffffff7dffa583ff97ff9dff59ff89abffff67c5ff69afffffffffff634dff5742ff51979976ffffffff836b49ff59ff46ff43ff8bff64ff95ff41ff3fffffff5d49ff67ffa3ff6d324affffffff4276ff80ff4aff57ff41ff9383ffffff99ffc1ffc4ffaf7692ffffff8097ff99abffffff9780c5ffff9251ffffffff32ff425363ff833cffffffff76575cffb1c6ffff63ffaaffffffff764d42ff32ffff87ff5741ffc9ffc5ffc183ffddff4affffffff6757deffd5ffccff5dff3c92ffffffffff6d97ff67925dffaaffd6b19effffffffff97709eff92b1ffffff466d57ffffffff8939b16765ffffffffffafa792ff80ff32ff4affbaffcaff8797ff93c3ffffffffff995c679eff80ff6595ffffff67ff413dff34ff83ffffff766749ff16ff4aff51ffff9effafc3ff4d62ffff7dffccff49ffddffe6ffc3ffc4ffd6ff99ffffffff3ca2a3ff4262ff64ffffffc397ff7dff9980ffff62c6ff925eb3b0ffffffffb1978bff83ff7dffff97ff8bff69ff57ffa5ff83ff45ff5dffffff6d97ff8bff5dff5292ffff8340ffffffff7d673258ffffff6765ff83ff70ffc3ff7395ffffff1e92ff42ff45ff5cffff38ff4257ffff3224ffff583dff5262ffffffff6283ff8bff80ff6533ff69ff45ffff89ff65ff7d67ffff3341ffff8b57b09effffffffb89e92ff79ffffffff57659e8bffffff658b48ffffff8b65c3ff73b2ffff83ff97ffffff42ff438bff5eff58ff30ff1fff7dffc1ff709effbdffb249ffffffffffabb09e8bff93ffffff57ff4042ff92ff58ff43ffffffff62a545a2ffbbffb983ffce76ffffff62a5ffffff4262ffff97ffb5ff6db8ff24ff52ff5cff58ff709effff9eff6595ffffff5862ff9293ffffff62ff428376ffffff58ff429eff9749ffbbff798fffffff76ff8f92ff45ffffffff8f89ff43abffff58ff7dff76baffff73ff67459e51ffffffff89ff8f65ff517dff49ff41ff4dff73ff79ffff4fff67ff798bffffff3564ff4050ffffff404276ffff7646ffffff8fffb9acffb0ffffffffb06492ff79a7ffffffff97ff9222659effffbebcff4957ffc599ffffff83ff42ff49ff58ff80ff70ffb0ffb5ff529effb2ff79ffffff499eff64ffb2ff938bffff4551ffffff6567ff5799ffffffffff435d839eff97ff998fffff43764affffffff45ff5783ff82ff3d9eff99ffff67ff4551ffffb0ffa276ffffff62b0b6ffff62ff69ff9940ffff63ff9241ffffff83a24fffff6758ffff70c3ffb29dffffffa5ffffff9d7dff50ff70ffb09eff95ff6283ff4fffa2ffb2ffff7073ffffabffb1ffb597ffff7d59ff79ffff7dff79ff57ff6599ffff97ff83bcffffff67ff5838ff92ff708fffffff4583ff99ff79ffa2ffb2499a55ffff76ffffff52ff56ff38ff408bffa7ff59ff62ff6bff339effc0ffcaffbbff73ff79ffffffffff405379a2ff9e95ffffff65ffaaff629effffffa26280ffceff3bff57ffa7ffb8ff56ff59ff82ffff8052ffffff6d804affc6ff7997ffffffff4562ff53ff76ff56ff8240ffffff538380ffc3ff57ff52ffb89dffffff6283ff6bff6567ffffff9eff624093ffffff9dff79ff65a2ffffff4fff799dff6dff97ffff6212ffc6ffbaffd6ff76ffff7656ffff974ab0ff52ffffffb0ff83ff76ff5640c0ffffffabb0afffffff62409effff97ff3867bcffffffff76ff5640ff8022ff82ff4aff65ffff8b52ff62ff6bff57b3ffffff839eff9dff97ff25ff5eff43ffafff95ff53ff64ff52ffffff8bff793882ff76ffffffff6b9dff79ff4d62ff52ff764058ffffff92ff5235ffb3ff59ff40ff6348ffffff43ff62ff6b40ff48ff58ffff534aff529affffffff8345ff52ff79ff4680ff9eff6dff5eff67ff82ff63ff56ff59ffffff459eff5240ffffff804f62ffffffffff40ff59388b41ff8258ffffff6dff409effb2ff20ff63ff8053ffffffff9392bcff63ff9eff80ff38ff59ff564832ffffffffbc3248ff808fffffffffff326d569effffffff35679e38ffbbffd6ff205cffffffff40b0ffb8ffffffff8f57ff4a388bff9322ffffff629eff80ffbcff9dffa2ff8b45ffffff41407655ffff52ffffffffbaff3c39b092ff95ffb8ffc5ff48ffff5545ff53ffffa54dffff9eff76ff455c515fffffffff9dff7987ff4262ff65ffffff8992ff6267ff36ffffff5383ff9d4affff6722ffff92b3ffff625effff7952ffffff67923fff82ffffffff799d62ff9eff65ff92ffff70ff4867ffffff7962ff485fff5232ffffffff4867ff31ff73ffb59eff76ffff6762ff5fff89ff52ffa363ffffffffff6283a29dffffffff8b9e53ffffa5ff9d62ffff4f3dffff8bff87cdffff6221ff30ff89b0ff3fffff9e70ff73ffffffb09d7940ffffffff5eff4f6bff6792ff6599ffffff4262ff9effffffff404d62ff65ffa3ff5eff58ff25ffff5f6bffffff5f7952ff59ffff9eff7067a295ffffffff657067ff3fff34ffffff6763ffa253ffff67d2ffff6212ffff5336ffff79ff6799ffff7056ffffffff6343b076ffff62ff704fffffff76c05fffffffffff5f53ff9e32bc48ffffff5f6238ffffff6541589affff67ffa3ffffffff63a3ff59a2ff92ff9affff63ffb8ff70ff67ffa3ff9aff7dff56ff5e53ff529effffffa363ffb8ff5262ffffff53ff4263ff62ffa33fffffff40b0ff485fffff4d4fffff92ff62c6ffffffff536942ff4aff6276ffff6382ffffffa332ff92ff4aff62ff20ff38ffe0ffb8ff5e5897ffffffffff6795a7ff8ba2ffff67ff9dff6bffffff6b9d62ff7dff35ffbbffa3ff38ff43ff95ff58ff5e83ffff5eff62ff63ffffffffc44d63ff69ff53ff4aff1eff62ff79b0ffff6958ff8297ffffff8363ff58ffff83ff9762ffffffff628363ff6bff79ff58ff59ff41cdffffff6334199aff5649ffff70ffa3ff82ff14ff5657ffffffffff8270ff8c8bff499eff9affa3ffffffffff53659e7097ffffbcffb8aaff4fff628fffffffffff41637683ffffff41ff83768bffff6273ffffff93a279ffffffa252ffb0ff5897ffffff655799ffff83ff4867ffffffffff62a2ffb0ffab97ff58ff709eff99ff82ff41ffb2ff7949ffffff63ff5f41ff59ffc3ff97ff34ff62ff52ff579affffffb85fff67ffff8cff7063ffbbffc0ff578f554cffffffffff63aa9aff4283ffffffff92b2ff76aa8fffffffffff679ab083a3ffffffc28fff8338ffffb08cffffff92b2ff7651ffffffffff928f9aaaffb0ff9dffa345ffffffff8fff83aa4280ffb6ffffff8fff83ff9245ff57ffffffff355783ff42ff9297ffffff8f5c51ffabbcffffff97ff5067ffff97ff9aff928fff8bff6bb9ffff92c6ffffffff80b0ffb93cffff83ff9aff70ff97aaffff9ac0ffff575dffffffffc19a83acffb67dffff93ffc7ffa3adffffff6392ff42ff5dffffff9a83ff9257ff70ffff8bff92ff9ab1ffff8345ffff67ff928cffb6ffff4248ffff92abffff92ff63ff675189ffffffffff6783ff567622ffadffffff7d9aff929dff80ffff7da3c3ffffff8967ff5e58ffffff57ff978fff7dff92ff38ff89ff5cff5882ffffffff676d5cff63ff4bff80ff82ff51ff6bff2effffff9d8364ffffff832eff4558ffffff6dff5d79ff8240ffffffadff67ff579d49ffa3ffffff8fff83ff635797ffff97ffc6b6ffffff67ff9283ff8cffabff82ff63ffb5ff7d8962ffffff9792ff80ffaaff76ffb6ff82ffc6ffffff5783ffb0ff5cff5dffc362ffffffad83ff56ffa3c9ffff8bff926bffffff99978fffff99abffff62ff83acffffff6dff496258ffff97ff9dff99ffd3ff7051b3ffffff67ff49bcff58ff80ffc3ffa5ff41ff62ff7dffc0ffffff836bff49ff51ff92ff53ff5dff63ff40ff34ffc0ff70ffb0ffff79ff97803cffffffff8f6dff895cff5dff92ffb8ff39ffd9ff31ff56ff26ff46ffff6b5effffff8fff679a49ffffffbc67a3ffff838045ffffff8fff675dff5cff634832ffffffff67ff7d99b0ffb8ff97ffffff978fff83ff70ff7dffc0ffffffba67b0ff629aff8bffffff5892ff83a2ffff83ff67ff97ff5176ffffff6783ff97ffb0ffa5ffc6ffabff8fff80ffff67b289afffffff9279ff87ffffffffbaad7999ffa3ffffffff808363ff8bff93ff38ff32ff2bffbaffb9ff62ff6dff7997ffffff9792ff7982ffc3ffffffff6d839749ffc0ffffffff9263ff6d97894dffffff62ffffff57ff9a83ff5667ffffff839a6bffff8332ffffff8357ff62ff42ffaaff568fffffff4267ff6b5139ff5d4affffff2e6bff63ff40ffffffff8f796b45ffbcff48ffff63ff76ff7957ffffff8f6bff5721ffff80a3ffc0ff49ff7d52ffffffff706dff49ff93ffadff7dff6bff57ff45ffb083ff92ff8fff9dffffffb8ff629299ffff6db2ffff6bff6758ffff7652ffffff67ff6dff87ffb1a2ff9dff97ffb0ffffff9dff996dff97aa79ffffff9dff99b0c6ffffffffaa99ffa2b8ff7082ffffffff877999ffa3aca7ffffff8392ffffffff4583ff79adff6dff89ffb3ffff808bffa7ff529dffffffaf79ff5697ffffff929d76ffff92ff4551ffffff62b2abffffff80ffaa9dff97ffff92ff7662ff48ffffffaa80c5ffb3a5ffffff51a58fffffff7940ff48ffff4558ffb5ff529a5fffffffff8053a7ff83ffadff92ffffffa7799dffff92ff839affff92ff83a5ffff83ff924dffff57a3ffff5749ffff48ffaa97ffff487669ffffffbcff839aff76ff92ff62ffff7652ffff93ff9ab5ffffff7683aaff31ffff92ff5799ffff994dffffffffff5f9dffb09276ff998bffffff764842ffffffff5f7962ff76ff52ff48ff82ff56ffb2ff7040ffffffc09a43ffffff63ff57ff679d49ffff67a3ffff5fff83ffa3ff67ff9997ffffffff6b9992ff83ffadff82ff40ffff8c5fff8bffff9d45ff43ffa3ff70ffff8c67a7ffffffffff6792ff9762ff63b0ffb8ff48ffbcff43ffadff82ff4aff70ffb2ffffffad9a587dffffff6792ffa3ff97ff76ff57ff4dff45ffffb07dffffff56393dffab89ffff97ffffff9758ff63ffb2ff76ff629affabffffffbd99928fffffffff62b5b0c64cffffffff76ff673d9dffbcffa5ff9affffff67ff579dff93ffacff42ffa283ff79ffffffba83ffabffb6ff7dffb1ff928fffff9243ffffff92ff9a57ffa797ffff9dff79ff9780ffffff67ff5f9a51ffffff8fff82ff4c92ff79ff41ff649955a9ffffffffffffff50678392ff2e76ffb2ff5622ff42ff82ff93ffffffffff439a50ffa3676dff80ffffffff63ff67ff8057a59dffffff76ff80aa97ffffffff5cff5d97ff83a2ff82ff45ff56ffffffff57ff7d50ff24ff413dff45ff3fff569aff63ffffffffffff9d5d5067769289ffffff7dff53ffff89ff7d42ff5eff7997ff82ffadffb2ffa5ff56ff41ff83ff92ffffffffff5380c4ffb6aa9da7ffffff63ff5d92ff67ff80ff93ff97ff53ff6dffffff89b282ff5cffffffff5367ff80ff3fa250ff9a48ffffffffffff50ffbcb09a67ff807dff56ff8bff5effb2ffffff5780ff9dff83ffb2ff9342ff2bff92ffffa2ff9dff92b8ff8238ffffffffa77dff80ff9da2ff41ffbcffb2ff82ff56ff83ff70ffb6ffffff83ff5676ffb29affff7d3bffad49ffffffffaaa3ffa5b2ff83ff89ff97ffffff975d80ffc3ffafffffff7d6792ff3995ffff45ffffffffffffff9a7d4b3867a5ff50ff5eff6dff5c3dff79ff53ff82ffff50ff57ff5c97ff3bffffffffffffb0a2ff827d3839ffb2ff5e49ffff2e40ffffff899dff79ff5effb9ff92ffffff578024ff3b4262ffff97ffff50ff5cff56ff709affb5ff42ffffffffbc48ff506792ffffff925dffb238ff3bffffff38ff425c62ffff9780ff25ffffff97a3ff6795ffff704151ffffffff57ff6739ffb6ff9383ffa7ffffffff67ff42a27dff62b2ff8bff38ffffff42ff626780ffffff42ff627d9755ffff7dffffff5648ff70bcff39ff8bff38ffb8ffa7ff62ffffffffffff8949677dff625cff39ff79ff53ffff7d48ffffffa545ff7dff53c5ffffffff70a3bcb6ffb8ffff928bffff62553fffff5eff7097ffff6280ffffff5dff629aff95ff924132ffffff6380ff40ffb8ff8bff5c52ffffffa767ff57ff1eff52ffffffff83925741ff43ff8bffffffffff92679a7dff82ff6253ffff575d58ffff76ffffffff9a7d58ff57ff97ff76ff42ffa7ff82ff3fff73ff4053ff38ffff5262ffff5255ffffff8963ff53414cffffffffa2ff3980ff9dff9affd3ff70ff9597ff93ffa7ffc0ffadffffff2e67ff69ff9aff7658ffffff3497ffadffc04cffffffffffb07dffa7971d49ffffff678055ffffffffff632eff39978042ffffffff9a67583259ffffffffffffa78097ff92ff9d63ff73ff6dffa3a2ffffa3aaffffffafa35cffffff9d8049ffb6ffadffffff638070ffff635eff39ffffff6380ff92ff76ff4cffa7ffff63b0ffff97ff92ff4253ffffa35c62ffff5358b3ffff82ff95ff57ff92ff79ffffffff7dff5ea342ffffff80ff43ff8b64ff5ea2ff82ffb897ff32ffffff809770ffffff76ff62b0ff48ff70ffb8ff32ff92ff794cffffffff6269ff59a258ffffffffffa7638097ff93ff58ff9552ffffff8976ffa7ff80ff5eff62ff58ffffff97ff737dffa79549ffffffffff978b80ff4cff76ff92a2554dffffff95ffaaa2ff9dff9aff67ffffff574562ffff8b52ffff624cffffff6762a7ffffffffff93a2ad67ff9dff80ffabffa7ffff43aaff52ff79ffff9a73bcffffff4c62ff8355ffffffff9d8b80ff39ffbcffa759ffffffff73ada2ff9db3ffffff67b2ff62ff8051ffffff52aaff95ffb0ff56ff5197ffffffff7362ff83a2ff80ff64ff97ff51ff364d5fffffffff83ff7d5dff4bff56ffaaff5043ff62ff51ff41ffffff506757ffffffff673980ff50ff5746ffffffff7dff9aff566743ff6448ffff89ffb2ff80ff623bffffffffff62839dff952eff5673ffff624cffffffa97d70ff32ffffffffa28097ff9359ffffff6273ff6dff76b3ffff57ff39ff64ff2bff41ff95ff23ff62ff12ffadff73ff51ffb2ffff7d70ff32ff59ffff69ff80ff67ff83a749ffffffff89ff62ff7d67ff57b2ffc0ffce58ffffff8097ff7352ffffffa7ffb080ff83ffffff8097aaff498bffffff48ff6dff4967ffffff83ff9789ff959affb355ffffff83ff97ff735dff59ff69ffffffff5d80ff6997ff48aaff31ff554dffff83ff80ffff80aaffff4851ff95ff79ffb3ff73ffff43ff6297ffff51ff4c55ffffaaff838bffffffff8b52a24dffffffffff56438053ff4c365f4affff67ffffffffffaa528bff67ff70ff23ff5e80ff89ff4c97ff41ffff62ff9295ffffffff8b9235ff62ff5358ffffff50974dffffffff4b7d9755ffff95b2ffffffff6797a3ffad4affffffffffa55783adffb2ffb0ff95ff46ff6dff92ff559a658dffffffff5f7667ff6dff64ff5eff49ff95ff70ffffff67ff70ad9affff76acff56ffffffffff79ff835892adffa3ff80ffffffffff8b80ad83ff95ff92a26bffffffff5f83ffa280ffffffff69ff5f8b80ff92ff76ff648dff9affd4ff6bff40ffff8070ffffff735d95aaffff80ffffffff80ffada2ff4079ff4cff566bffd5ff8cff83ffaca7ffff5fff8cff83ffffffa383ffadffff5fb2ffd6ffdeff4dc0ff70ffff5dff4c89ffff79ff6738ff42ffffff8376ff5380ffffff5f83ff92ffff92ff83ff80ff53a9ffab6bffffff9256ff80ff42ff79ff4cff70aaffff79ffaaa7bcffffff5380ffffff76ff4c83ff67ffff76ff9242ff64ffffa35eff82a2ff56ffacb3ffffffff5f79ff67ff92ff64ffacff1bff6dff52ff76a2ffd2ffffffffffff92ff83ff32a239ff4dbc4cffffa3ceffb6ffacc0ff97ffffff49ff79ffc1ff32ff76ff53a2ffd280ffffffffffa7a279ffabff9739b8ffffffffff5f796bffd3adff41ff34ff32ff52ffa7ffb2ffa340ffffffffff8d499dff79ff67ff5e80ff92ff4cff404262ffffffff6d8364ffffffff806d64ff69ff49ff79ff628dffff9240ffffff8d5d56ffff56ff929affff8070ffffff38625effffff899a6750ffffff9579ff92ffff6267ff49ff82ffb2ffff67ff79a7ff64ffffff6792ff8c5eff50ffffffff6b79adffa7a9ffab99ffffff6276ff9aff40ffffff9958ff5dff67ff34ff48ffb8ffb279ff6dff8cffffff623842ffff9949ff70ffffffff6d6245ff5dff8bff5f80ff50ffa3ffffff806bff43ff5dff4dffa3ffffff805fff62ff40ffc5ff73ffaaff5034ffff8041ffff6bffa35effc4ff7083ffffff805fff62ff38ffffff3862ff67ff4839ff8bffb1ff43ffff6240ff64ff502effff7982ffffffff79ff8041ffc538ff4cffc0ff17ff50ff42ff64ff70ff82af4fffffffffff6962ff5f38ff58ff41b8ff70ffff8bff7083ff50ff6dffffffff6267ff6b9242ffff83a3ffffffff43ba5f80ffff5f829effffff7958ff67ff4cff5eff82ff92ff62ffff7042ff53ffffffffffaa8b83ff925fff62ffff6242ff533fff49ffffff62ffc079ff4cff56ff42ff50ff70408fffffffffffff6d9e53569aff82ffa2ff42ffffff8f79ff9eaaffff7930ffff9eb3ffffff9e97995cffffffff926257ff52ff5cff4dff43ff40ff48ff5dff42ffffff4fff4c83ffa7ff4276ff70ffffffff76ff624283ff38ff79ff8b80ff97ffffffff6792b8ff70ffff4cff6dff7083ffffff4c9742ffffff427680ffff838bff5c9effffffff6283ff67a2ff92ff57ffacff9aff4fff70ffc0ff7950ffff83ff92ffff5fff92c5ffbfff4bff4fff8bff76ff9aff4cff67ff5cff338fffffffff624c67ff8fffc5ff5cff8bff5eff64ff41ff73ff4d9955ffffff8b9eff5dff80ffffffff83ff52ff7058ffb8b1ff8bffbbff39ffff70ff8c80ffff4fafffffff4f808935ffffffff4cff924d4fff6d62ffff6da7ffff70ff9eff39ff80ff62ff1d50ffff80ffbcff70ff50ff6267ffffff6267ff6dffc4ff50ffffffff57ff48ff5092679aff38ffbbff42ff70ff97ffffff8baa80ffff50a7ffff6295ffff504d8dffffffff58ff6292bcffffff4158ff62ff92ffb8ffc3ffa7ff50ff8b9effceffffff529e80ffff9eb655ffffffffa29eff53bcffff5092ff5dffacffadff38ffa7b3ffffff8b89ff41ff80ff6dff79ff95ff9effff5067ffff67b3ffa7ffff5092ffffff6267ff8bff50ff41ff58ff405599ffffff4d70ff69ff4bff5effc5ff9eff64ff87ffffffff404f58ff6dffb8ff38ff9affa3ff50ff4affc0ffb3ff5d41ff676bffffff704bffa5ffa7ff8bffac8f659fffffffff6d4292ff65ff22ffc6ffcaffc3ffc0ff70ff49ff79ff80ffb2ff30ffff8fff9fff73ff95ff4fff70b5ffffff8f8bff4564ffff7093ffffff9eff65ff92ff629fffabff93ff70ff95ff79ff97a7ffffff73ff679e51ffffffffffba9f8f65ff624cffff7099ffffffff6dff4ca76bffff95ffa7ffd4ff9399ffff8cc1ffff8940ff43ff8bffa3ffffff6bff8b4250ffff80b3ffffffffffa79979ff4c6bff97ff73ff50ffff99b8ffff8cc1ffffff99a73dffffff999755ff9dff93ff67ffb362ffffff4fb9ffa7ff8b83ffffffffbfffaf6b9f92a2ff56ffffffbaff42ffcc9effffffff6bffc5ff8b99ffa2ffb3ffcaff2442ffb2ffaaff43ff30ffb180ffffffff50ff80429eff9dc3ffff59ff8069ffffffff92a250ff806263ffffffffffbda280a7ff9eff9fffc5ffffffa7ff83a2ff9effbaff59ff64ffa3ff51ff56ff65ff6745ffff63ffa2ff8cff83ff424cffffffff69a2bdff8cffd9ff45b9ffffffff70659fffffffffffb5af99ba63ffaa8fffffbaffa2b3ff92ffff92c0ffff69c6bcffffffff8f99ff8380ffffff8370ccff16ff30ff92ff62ff50ff9d57ffffffa79dff8bffff62ff97ff65ffc6ff95ffa5ff51ff93ff56ffeaff80ff4aff8ba3ffffff57b59effffff62ff9eb5ffa7ff8bffffffff5d9e8bffa7ffbc63aaffffff93ff976dff40ffffffffff4250466dff40ff6bffc7c692ffffff6d92ff9effffffff629e55ff70ff1eff80ff95ff1cff5dff4a5799b0ffffffff796b58ff70ffffffffff6756ff97708fff89ff92bcff51ffffff8f70aaffff58b6ffffffff63ba8f50ffc0ffb0ffffff4a58ffaaffc083ffffff58a74dffffff5d6dff64ffff6756ffffff6b5d1fffffa7c7ff51ffff9fb5ffffffa7996380ffff80ff8fb9ffffffb892ff99ffff83ff89ffb9a2ff40ffb2ffffff4dff496b42ffffffffb96742a7ff5dffffffffff6d92ff4c423c63ffffff8fff89ff5042ff83ff97ff49ff635762ffff70ff80b3ffffff9d6bff80ff97c3ffffff8f97ff83ff40ff6bffffff82a799ffff8951ffb9c6ffffff6b92ff8069a9ffffffff9580a7ff70ffb3ffffff62a76dffff6265ffff6297ff73ffffff67a7ff4cff8bb2ffb9ffff89c1ff51ffffffffffa26783ff69d9ffb6ff97ff93bcff59ff928da6

private lemma ok1 : checkCert 0x200000000000001000000000400210004000001000000000000000000001 0x10410010c5049040040000000000000000000000 10417 9 code1 = true := by
  decide +kernel

private def code2 : ℕ := 0xffffff7dafffa7ffffff80ffa38967ff71ff8bffb3ffbfffffffffff5d67ff71a0a3ffbfff706dffc4ffff5d50ffff89ff80b9ffffffffffffa063528980ffbfff8255ff85ffffff638bffffffff67a0ffc16dffafff55ffb3ffa9ff85ffa7ffff3dff43adff74ff4dff8b5d92ffff67ffffffff6780a0ff92ffffffff4092ffa0445cffd35dff4bff8bffa5ffff67b1ffb8ff70ffffffff9f5d83ff63ff4752ffff5dc4ffffffff6763bcff45ff5dff80a3ffffff896382ffff5dff82509dffffffff476789ff9dffffffffafffb1a089ffb8ffa7ff85ff8bffffbca5ff7492ffffff63ff6712ff9d80ffffffff47a0a3ff55ff9dffbfffb1ff92ffffff40ff5292ff38ffff47ff6745ffff6329ffb3ff425dff39ffffff6745ff4c5effffffff4247a05cffff554d8c48ffffffffffff85ff523044435dff5cffff50ff5c48ffff5c47ff39ff5eff4bffffffb689ff9d82ffffffff4783898046ffffff6783ff7dffffff825dff63ff42ff69ffff6dff5e41ff4543ffffffa19dff93ffffff76923fffffffb9ff8267ffa7bcff9f5cffffff6792ffff89ff6dff9dffc0ff8b5dff33ff82ff4bff5eff5c48ffff6739ffffff4542ffffffff67b05cff41ff63ff44ff3976ff3bff25ff4055ffffff76634cffffffff9da5b0ffc0ff9fff8062ffffffff9376ff89ff5dff80ffa363ff9f4dffffffffff5c436dff3f83ff63ff93528effffffa15dffff718cff55ff43ff41ff8effffffff89458cff8effa09dff46ffb873ffffffffffff4763bc4cff5dff5cff45ff48ffff63b38cff8effff8950ffc4ffa1ffffff896382ffffff8c837449ffff7dff89ffffffff4989ff8367ff63ff74ff8c5cff85ffffff89ff827dffb5ffb9ffffffff675c76ff70ffb5b0ff8cffffffafff63ff6789ffff7dff745cff82ffceff73ffff7370ffffffffff7dafa383cdffb9ff71a0ffffff4367465dffffffffff5dff89bc67a3ffabffa1ff8cffb0b1ffffffff6389ff835d55ffff3f4cffffffff673dff74b0ff5062ff39ffffff67afff6dffb9ff9fff70ffbaffa58effffffffff74ffafff73ff63a3ff71a0ff70ffff73a15dff85ff62ff8e52ffff7dff76ffffffffffffffa37d446affa6bc89ff8c5dff82ffd4ff73ffffff67ffbc365cffc4ffffffff675d89ff82ff5c38ffffffffffa583672e50ffff7d74ff4cff85489affff85ffffffffffafff43ff44ff17ff74a06dff9347ff3bff3fff55ff4dff7dffbf80ffb6ff89ff73ff9dff46ffffffffffa06d30ffafffbfff4647ff7dff76ffff7d9affff4774ffffffa06d89a3ffff828bffff8b71ffffffff74ff6da3ff55ff8bffb980ff82ff92a7ffffffffffffff6dff63a6bc804c8cff92ffb062ffffffff85ff8cff6263a3ff925effffff4dff48ff9aa3ff5eff92ff62ff8050ffffffffa7ff74a0ff70ffc0ffb0ff8c63ff695cffffff8bff5eff82ff1dffa3ffa7ff9263ffff6dffffffffff8252a0afffffa3a763ffb3ff46ffffff6d5c6affd7ff73ffffff46a7b8ffffff6da3ff8050ffff639d2fb19bffffff93a7ff9bff4b79ffffff8c67ffffff8267ff9fff8eff8ca3ffff73adffffff735db3ffffffa3a071ffffffffb2ffb07dffa167ff73ff8c42ffffff92ff7d67ff76ff712effffff5e67ff5d50ffffffffa38967ff8eb8ffff7352ffff734dffff6755ff79ffffffa06780ffff674cffff3fff67ff89ff92ffa6ff5d62ffffff627339ffffffffffa3825c7dff50ffbeff40ffcfffc7ffb5ff79ff4cff2eff3bff55ff5dff89ff62a795ffff7dffff7dffffff4474ffa7ff7d83ff71ffb2ff3843ffb5ff4dffffff7da073ffffffb6ff73a0ff802effffff807d8effffffff89677dff7349ffffffff6d8067ff73a1ff50ffffffffffa3ff676dff69ffbcff4da043b0ffffff8967ff73ffa19dff29ffffffff8083ff6aff734346ffff74ff73ff673dffff73b3ffff828bffffffffff839d89a0ff82ff7dff8b47ff85ffffffffff698c83ff6780ffb0624affffff529bff89ffffffffff526da7ff7180ff89ff4647ffb3ff50ff8effffffffb08eff807dff76ffff4a47ffffa082ffb5ffb1ff85ffffffb9a7ff89ff5563ff52ffb3ff735dff62ffff80ffb039ffffffffffffb9b0ffa03389ff48ffb667ff63ffff6374ffc5ffff896aff79ffffffffff43b0a36742ffff48ff5dff9b3bffafff47ff8bffff6385ff555cffffff67a0ff8e5effffffffffb05cff5d7dff80ff626795ffffffff85ffbc30ff4eff8963ff5dffffffff63b0768eff79ff55ffffffafffa752ff4cff23ff74ff89ff55ff49ffbbff5dff8eff5080ffffff63b0ff8962ffffb3954d97ffffffffb07dff76ff22ffffa762ff8c67ff41ff63ffffff82634dffffffffb9ff7d9567ff6dff9dff9fff82ff8cff7342ffff7d6affffff679579ffb8ffffffff93ffa76789ffa5ff6dff62ff41ff3992ffffff55ff4dff92ff85ff76639bffffffff67a5ffb892ff828bffffffffff8ea74350ff39ff4a46ffffffff894d63ff67ff93ff73a0ffffffffff43b07d8effa0ff73ffffffa0ff5043ff48ff7342ff6aff79ff9bff6dff82ffb8ff63ffffffff9bffa780ff8963ff734d9764ffffffff7463ff4547ffa1ff95ff9bffa5ff9aff42ff50ff7dff69ffffff6dff8967ff74ff97ffffffff73745dff79ffff6795ff97ffff97711eff9b5cffff6739ffffff6d5c62ffff63ff67ff89ffff635dff9bff975effffffff5d675c92ffff6764ffffff6347ff41ff39ffa7ff45ff6dff74ff2eff24ff64ff62ff69ff9252ffffffa792ff74ff5dff41ff7dffffff5da073ff79ff69ff2e4dffff97ff89ff74ff80ffa6ff67ffff6750ff2effff40ff45ff52ff5eff2947ffffff49634dffff7342ffffffff2e67899248ffff85b3ffffffff5d7d80ff85ff9bffff9b55ffb3ffff5d69ffff7d3bff5cffffffa752ff5c62ffff4d5e8bffffffffffffad4d8b6273ffff6467ff70ffffffff6d45ff7d67ff8b48ffff73b34a98ffffff9a74ff47ffffffff4dff458c74ff92ff9fff82ff8bff73ff975dffffffa3ff8effb1ff38ff976362ffffff5d63ff73ff97ff47ffb8ffff83a3ff8bff8250ffff62ff73ff9798ffffff74ffadff6283ff7dff6aff64ff97ff9bff554affffffff82a3ff649bff98ff928591ffffff70ff4c67ff5effb8ff97ffffffff76735d74ff64ffa7ffffffff4d7355ff69ff97ff6762ffffffff674cbcff95ff76ffff7673ffffff9fff679ac4ffff67b8ffafa1ffffff6da7ff76ff649bffffff719fff67ff3d98ffff70ff48ff4d32ffff93ff4c85ffffff62ff9769ff5dff67ff838bffffffffff4c6748ff43ff528cffb3ffa1ff76ff8bff97ffffa182ff9b9dffffffffff6d4898ff8c45ff4cff89ff9dff43ffffffff4c4867ff8bff4355ff4dffffa7ff8b5dffffff5d9dff9bff5583ffff6dff5d49ff7647ffffffffffff4ca948ff4347ff6267ff9bffff67ff47ff6283ffafffffffff4867a6ff858cff9592ffffffff9a83ff475dff55ff699158ffffff984dffff79ff67ff71ff46ffa1ff83ff20ff50ff416dff64ff3cff39ff4affffffff9affa36d5dff67ffffb2ff9fff6793ff8bff4dff5e43ffffff74ff6d98ff8c73ffff8cff98ff79ff4aff41ff50ff67ff8bffa342ffffff64ff7498ff6dff4349ffffffff799b5cff50ff91ffbeffc0ff42d0ffffffff5d5c5082ffffff6d5cffa7ff64ff43ffb9ff39ff50ff9bff9fff82ffa3b3ffffffffff6443a993ff8bffa3ff3980ffffff79ff804d4cffff5cff9bff82ff8bff76ffc4ff91ff809dffff73b8ffffffff6783ffc0ff9fff806dff7dffb8ff4dffffff6d93ff9fff73b3ffff67828effffffffff938cffa7b2ff44ff23ffd2ff50ff736dff91ff82b5ffff98ff63ff42ffffff984274ff76ff7dffb3ffff4731ff8bff4aff82ffff74b8ffff634dffff79ff42ffb8ff808effffff8cff5c9fff679dffff7492ffff49ff6dff824cffff6739ffff986448ffffff98ff73ff4367ff5effff43a3ff74ff35ffb1ff91ff3fff8effff676dffffff8cff98c1ffffff4aff923543ffd0ff3cff22ffd7ff9dff8269ffffff49ff739f6258ffffffff8546ff63ff67ff58ff6498ff8effffffffff5d918598ff82ff8e5cffffff6380ffffff6971ff7dff5eff85ff9198ff2fff73ff82ffff5eff63ff739bffff985c4dffffff7d80ff9bff73ff9a4397ffffff48ff4367ff97ffffff675eff4dff73ff484cff44ff2fffff5cff8cff98ff82ff5dff5e42ffffff984239ffffff4367ff73839553ffffff62ff6383ff7dffff63ff83ff91ffa7ff7da3ffa1ffffffff9d5d83ffafffa7ff48ffb8ff6392ffffffffa7ff71bcffa130ff4482ffffff71bcff44ff92ff76ffb09bffffff5dff63ff825cff5285ffffffca9fadffffffffaf6397ff6980ffff7dffadff91ff85ff80ffffffff5e42ff4853ff69ff63ff5c8bff6dffffffff914d63ff73ff892898ffffffffffa7809747ff89ff44ff76ff23ff9dffa9ff41ff92ffffff638083ffffffffffffa78047ff4463ff69528bffffff76ff80521affffffff4480ff9bff9d63ff83b6ffff5dff63adffff6391ff39ffffffa7ff82635cffffff89ff806398ffff5dff9873ffffffff4daf63ff7364a0ffffffffa0ff626d80ff98ff64ff71ff82ff73ffff62ffa0bcffffff626985ffff694c4affffffffff978b4d98ff82ffa7ff8eff92ffb9ff6d79ffff82ffad95aaffffff43ffbc92ff9aff97ff7dff95ff89ffffffffff938992ff82ff9aff95ff8b67ff85adffffff89639bffff93ff63ff97ff8bff4198ffffff977dff8bff76ffffff63974cff3bff1aff95ff9bff4b80ffffffffa5ff892e92ff82ff32ff4aff8048ffffff975dffb826ffffff769774ffffff7697ff8bff85ffffffff80488eff92ff98ffff9389ffff808bffff435c6742ffffff8b67ffffffff4867ff6398ff8eff89ffff6776ff5d97ffffff892e9aff9549ffffffffffb5ff8597ff8267ff4942ff3dff4cff3cff5dff3fffffff5d9364ff4153ffffffa7ff53ff9267ff8bff4bffff85ff803cff4cff41ff4dff7079ffffffa763ff42ff79ff4aff39ff4bff74ffbfff6aff4cffb9ff89ff82ffadaaffffffffb392afff97ff89ffff6780ff41ffd39dffffffffffb5859798ff5cffbaff74ff82ff41ff93ff9bffb8ff89ffffffff974c6380ffffff97ff896776ffffff67ff9aff8097ff8bff8549ffffffff6789ffb580ff92ff9aff7664ffffffa5ff92ff8967ff63ff82ffff80b6ff41ffd39dffffff80ffa763ff4aff82aaffffff9770ff5cff9395a0ffffff4aff4867ff63ff92ff62ffffff4c48ff70ffa0b5ff82ffffff3c67ff4cffaaff89ff43ff82ff7dff4640ffffff435cff8976ffffff806755ffffff97ff41634947ffffff852effa7ffffffff2e8093ff9867ff53ffffff8067b5ffff625cff71ff9aff49ff398cffffff64ff6985ffff80ff98ff47ffffff9a4cff8bff8248ff40ffafff92ffff80ff4a43ff38ff8967ff41ffff69ff67ff43ff3cff47ff6253ffffffff4cff1848ff43678cffffffff9a7071ff8cff899dffffa54958ffffff82ff62ff47adff85ffa5ff97ffffff9776ff43ff6453ff58ff7991ffff97ff4cff8bff92ff2fffbfffb9ffff9bff8070ff98ff7dffff9791ff76ffff76a7ffffffa08bff82ff89ffb3ffbfadffffff76ff8043ff82ff49475259ffffffff64858bff67ff6dffffffff85988b52ffff6789ffffff6d48ff5dffff6789ffafffc1ffadff41ff9fffb1a6ffff5d70ff82ffff85ff8ba3ff8effffffffff7dff4c4867ff85a3ff9b9affffff6dff48ff8967ff8b80ffffff5dff80ff6dff50ff4a70ff62ff8bffff6352ffffffc180ff63ff89ff7db3ffffffff5580ff8967ff6344ffffff67a35eff9bffffffffff67ff63b6ff70a080ff50ff13ffafff74ffb3ff9aff9bffb8ffffff678598ff5eff2348ffffffff63ff4c4b6dff64ff52ffa7b9ff71ffffffffa7ff895263ff67ff59ff5dffff63ff8bff85ff5dff7d98ff9bff5effb9ffb3ff8247ffffffff64ff803085ffffffff98ff47ff858052ff4063ff5dffa34d97ffffff82a3ff8bffa5ff8effffff5da09791ffffff59a5ffa0ffa3ffffff59ff4c89ff4aff4548ff9295ffffffffffa5456731ff6dffff6d62ff39ff4dff91ff55ff8083ffffffff98a7ff8bff40ffa3ff89ff83ffffff3b489affafffff4c92ff386758ffffff674aff92ff74ff42ffff8bff67ff97ff6d8eff83ffffffff58ff5e9798ff92ff0fff3fff2fff834dff955365ffffffab8cff92ffffffffffb54c8cff92ff74ff6dff91bc93ffffffffff67b9bc93ff91ffffff804c62a7ffffffffff67a9ff854548ffa5ff9198ffff8cff9863ffffff98ff71ff8048b6ffff98b1ffffffff52808997ffffff5980ffffffffa79848ff52ff80ffffffff5d92ab9dffa5ffafffff5222ff9147ffffff528074ffffffabff5dff809f65ffff80ff8563ffffffffff65555238ffbaff43ff74ffffa74cff91ff82ff9a97ffff8540ffff92ff59ff28ff9dffafff43ff35ff74b1ffffff67ab64ffff3879a0ffffffa792ff98ff91ffffff799244ffd2ffff9243ffc4ff17ff45ffffff98ff80a7ff71ff93ff67ff26ff45ff10ff44ff43ffb6ffff98ff9247ffffff52380dff1748ffffff48922fffffffffa7ff915298ff92658bffff8eff80ffff92ff8047ffff8079ff85ff74b0ffff98ff79ffffff987985ff9dff8eff89ff715cffffffff55ff8bab98ffffffff4bff43ff8b52ff8980ffb9ff28ff8247ff5cff8eff9affff5274ffff6779ff62ffffff6467ff9dff8b92ff91ffc239ffffffffb280ffb84cffffffff52b8ffb2ffceff7480ff79a0ffffffffff4c6db2a0ff85ff91ff9aff28ff58ff62ff4555ffffffffc2afa0ff82ff9affb6ff29ff459dff40ffb0ffffff59ff554c93ffffffff8565a064ffffff74ff6480ff7117ffffff9dff8552ff9392ffffffffff6dffa74c52ff9880ff79ff3cff91ff40ff64ff92ff65b1ffff92ffffffffff55b23880ff71ff4cff92ffff988552ff17ffb0ff458bffff55ff715c9bffffffffff93b25280ffff528effb8ffffff4898ff8e8bff44ff5cffffb1ffb892ffff98ff48ff9264b3ffff9aff93ff8eff85ff63ff79ff91ff64ffffff4898ff80ffa5ff5cff45ff39ff67ff71ff828bffff40ff52ff4cff89ff9aff91ff64a0ffffffb68bffa7ff9165ffffff439374ffff92ff8bff98b3ffffffffffb28b8052ff29ff45ffb1ff71ff4cffff6493ffff52d5ff91ffffff804cff8b62ff5c9badffffff85ff8eff6492ff82ff8cff79ffb1ffff91ff62ffa08bff97ffffffff6779ff48ff9125ff2eff89ff64ff62ffffffffff388548305298ffffffff794785ff62ffffffb285ff6298ffff79ff71ff62adffffff985232ffff5274ffff64b3ff58ff929b5effffff4cff4879ff64ff8eff2fff5cff43ffb8ffffffff984748ff6471ff5dff74ffafffffffff9389bcff98ff5dff8bff52ff5cff9badffffff399817ffffffffff485d79ffb830ff26ff4effff5274ff64ff9ba073ffff79ff5dffffff79ff8592ff8bffa052ff2bff93ffff798eff89ffb8ffffffff9b47a0ff8eff7980ffff8b64ffffff8592ff9b65ffffff9179ffb1ffffb29bffb3ffffff798548ffb8ff80ffffffa08b64ffffffff5da08bff91ff2965ff4598ffffff52ffa980ff92ff9139ffffffffff628b98adff4cff89ff82ff8eff3973ffffffffff52ff5e30a098ffb3ff74ff4cffffffff3065ff64ff79a0ff8eff29ff4c80ffc4ff23974dffffff9779ff65ff67ff8cff93ff4cffff808effffffff589179ff8effb9ff8cff82ff74ff4cff934dffffffffa767795cffffff9b74ff93ff8eff80ff64ffffff4c9bd0ffff92b843ffffff4391ff98ff5cffb55effffff9bff745cff80ff4cff8eff919dffffff98adff8bff67ff4cff9bff717353ffffffff5279ff734cff45ffffffa05967ff5cffffffb2ff594cff7448ffffa04dffffffff67a0b2b8ffffffa7ff4cb553ffffb2ffa5c4ffffa092ffb3ffff5982ffff9aff7371ffffffa0735dff65ffff539795ffffffb1ff92ffb885ff82ff93ff95ffff67ff6d8effffb846ffffff85b2ffafff89ff8e64ffffff854cff82ff679affadffff8cffadff74ff85a9ffffffff85926dff52ff82ff93ff9bffad47ffffff8eff8bff67ff71b2ffadff5d73ffffffff8e4cff92ff82ff85bcff8bffb8ffaf9da1ffff52ffffffffffb652a0ff45ff53ff8e6d9dff8bffffffffffb1bca0529bffffb595ffffa94dffffffff9173ff6762ff48ffceffa0ff74ff43ffff67ff80a9ffff52ff8b4affff8bb3ffff67ffa946ffffa947adffa183ffff8bff82ffff64ff5285ff6dff62ff8effffffffa7524cff6dff6580ffffffffffb1ffba85ffb8ffcbff625230ff64ffffffffa9796453ff45ff6dff28ff9298ffffffff92af9bff62ff9f91ffffff6298ff8240ffffffffffb3a98b98ff9fff80ffafffb5adffffffffff4d62ad98ff82ffb873ffffffffffc1ba8bff4cffafffb8ff59ffffa798ff0dffa9ff9dff9b80ff82ffff8b5dff74ff92ff69ffffffffba804744ffffffff3452ff4580ff446dff79ffffffffff528b658064ffff9b91ffff92ff9840ffff52c2ffffff5280ff92ffff85ff8044ff5effffffb18571ff89ff82adffffffff9b6dff6480ff444affffff8563b5ffff7173ffffff52caffc2aba0ffffffc2a0ff9bffffff914dff43adff5eff7383ff95aa5f

private lemma ok2 : checkCert 0x200000000000000000000000200210004000001000000000000000000001 0x10000010410010c5049040040000000000000000000000 6259 9 code2 = true := by
  decide +kernel

private def code3 : ℕ := 0xffffff56a4ffffffff3dff3a88ff9728ff24ff5698ff6aff83ff8fffffff673dff49ff5dff4fff2cffffff45ff51ff35ff89ff9793ff4dff59ff85ff8dff88ff98ffb03affff3a52ffffff8f51ff9756ff4ba0ffffffffff4f418f6affb0ffb6ff4aff8dff89ffffb3ffffffffff3fb34dff8fff5fff4affd4ffb036ffffff8fff493fff413420ff52ff3dffff41ff4fff3d5cffffff6749ff4a9dffff5659ff4ba054ffff57ffadffa5ffa7ffffffff57ff6741b288ff4fffffff57ff673dff52ff5eff49ff7bff4f51ff27ff61ff97ff5fffffff88ff6aff7151ff8dff5395ffffffffa5ffb2988dff4eff4fff6a8fffffff4dff51ff97ff8dff2c98ff41ff95ff6a39ffffffff8fff71988dffffffffff679c7198ff96ffacff9dffa451ff4fff5fffafff6a45ffffffa9ff8dffb6ff979889ffffffffff719ca3ffa5ff5fffa498ff8856ffff63ff4eff56833cffff4fffffffffffffb0ff85baa3a0ff98283aff52ffff2854ffb8ff56ff9cffffffffa788ff97ff5fff71ff9098ff6affffffb69889ffffff6988ff90ff5dff6149ffffff4fff3aff96ff61ff51ff56984dffffffffffad9cb2988dffffffffa45f88ff9cff9725ffff9cffa4833c47ffffffffff4a8d53a7ffa5ffa4ff6aff89ff25ff7bff83ffffffa7ff529863ffffffffa7989c4765ffffff6795ffffff7bff9798ff8bff8fffaca5ff5dff93ffa3ffffffff935697ffbaffb0a4ff4fffffff3a5cff71ffffffff679971acff90ffffffbaa38d8effffffffff4d6571ff5cbaff8896ffff98ffa4ff96ff88ff65ff8347ffffffff8bff62a48e9d50ffff95ffa0ffff97ffffff8393ff5fff49a0ff8bffffff8b31ff47ff34b0ff5456ffffff85ff95ffb13affffb1ff85ff5fff5eff6920ff4e24ffff95ffa04dffffffffff5649ff61ff8dff55b095ff8fff248effffff8395ffa3ff9796ffffffffb33aff39ffb1ff3fff3dff25ff41ff4717ff4e6affff93ffffffff8dff6ab693ff54ff69ff4dffd4ffccffb0ffb1ffda17ffa9ff71ff319cffffff5f6aff51ff20ff65ff47ff18ff85ff41ffb1b244ffffffff3a93a0ff56ff8eff28ff98ffffffffffff56b6984a8dff71ff52ff4fff49ff83ff4eff6a3cffacffffffff6affb29317ff4eff96ff8544ffff8fff5654ffffff5271ffff8dff49ffa4ff8e56ff9dff4fff83ff9650ffffff44b6ff4eff882bffffffffb293ff853cffffffff9c493cff3aff96ff44ffacff97ff3928ff7bff54ffffff5e98ff96ff88ffbe50ffff85ff88ff44ff5065479fffffffa395ffffff73a5ffa3ffffffffa3ffa793ff6988ff8dff9fffb0b298ff8fffffffffa7ffa9ff698898ff5496ff83ffffffffb1ffb28388ffbaff6affffffb5ff8bffb28fff5585ffffff97ff93ff6acaff88ffb2afffffff5fff418831ffffffffff93b25188ff83ff65ff71ff6a95ffffffb295b0ffff65ff6a69a4ffffffffff564f3fff698bff65ff6dff54ffff8896ffff956affffffffffb0a44b5fff65ff5061ff2affffffff8bff5456ff534fff50ff2aff31ff69ffffb0ffa49539ffffff83ff2cafff56ff4fffff69ff718bff8f4affffffff955193ff3dff4bff8fff54ff83ffff83a4ff6a1dffffffa39889ffff88ffb0ff56ff8dff6affffffff4f698bff5339ff63ff83ff31412effffffffffffffc067ff85a3ffa5b6ffa48fffb1ffffff4bb1b3ffffff8dff8595ffb1afff90baffffff5fa488ffffffff5fa4b2d4ffffb298ffffffb3ff8fa4ffceff982effffffffff83ff5495b235ff98b0ffffff3d8fff35ff54ff39ff31ff41ffffff908fafffffaf85ff55ff9856a0ffffff568bffff3d69ff8eff99ff29ff51ffffffff35ff8fa0ff9667ff55ff8b54ffffff9fffb1a083ffffa073ffffffff44b6a089ffff69ff5d2b49ffffffa4ffb283ff5fffa7ff6aff54ffb0ff69ffffffb083ff88ff97ff50ffa4ff9895ffffa456ffff98899dffffff7bff6d83ff98ff88ffffffffff939588ff8361ff71ff1fff53ff41ffb0ff54ff5251ffffff3fff5483ff8d56ffff83ff8889ffffffffa083b69fff6affffa0ff8fff96ff98ff9f6545ffffffff5f88a4ffa3ffffffffff4188b2673dff63ff56ff6affb6ffffff56ff955fff63ff4f85ff90ff49ff54ffff95b0ffff88ff6aff95ff6569ffffffaf5fffb0ff54ff4fff88ff8dff83ff73ff67a0ffffffffa05483ff50ff56ff49ff3dff73ff69ff89ff989dadffffff9661ff6aff52ffffff6952ff6741ff97ffff3fffff51ff895cffd2ff90ff69ff85ff32ff71ff65ff53ff8b5dff5fffffffa7ff54a0ffa4ff90ff88ffffa069ffff6998ff8bff85ffffafff54ff85ff52974fffffa7ff69ff83ff8949ffffff93ff85a0ff98ff8dff8bff50ffb0ff54ff905647ffffff96a4ffa0ffffff7ba4ffa5ff96ffa0ff4bff8595ffffa798ffffff698bff47ff3f4affffff97959dffff8b89ff735940ffffffff8d8bb1ffa5ff7bff73ffa3ffff6affffff88ff6a4f4dff73ffff8354ffacffcaffffff4d6aa5ff2fffff4dff655fffff652cffffff8b98ff5057ffffff858831ffff656996ffff8dff50ff88ff83ff4095ffffffff7bffa798b1ffb8a0ffffffffa48350ffa0ffb8ff62ff85ffff8b98ff7399ffff50ff98ffff8bff98ffb8ff88ffffa75fffff883196ff69ffacff89ffa0ff8d47ffff8dff8bff62ff69ff65ff61ff4f4affffff6a5fff8bffffff8b8862ff7bff83ffffa0ff8354ffff8bacffffff658857ff99ff739fffffff5283ff62ff69ff98ffffff6d88ff693affd2ffff50ff548effffff638dff6aff8341ffffff88ff8350ff544bffff5f56ffffff638d85ffffff83ff4b6a95ffff6aff8d59ffff5f739dffffff83ff8896ffb1ffc5ffffff96ff88ffc9839fffff834affff958dffb8ffffffff6556ff9599ff8dff9fa0ffffa0ff959dff31ffffff6a99ffb189afffffff8bffaf4dff98ff5fffa5ffadff99ff6aff8dff71ff31ff9fff95ff8fff9dffb6ff62ff69ffffafff9d54ff2cff599cffffffff549d83ffffff8dff4f8bff7b98ffffffff95b1ff657bff83a0ffffff8dff65629fffff99ffa0afffff839cb0ffffffff5f95b0ff3fff20ff28ffa4ff85ff6aff96ff24ffb8ffffafffffffff95af8db1ff47ffb8ffff8d85ffff8d24a0ffffff657b31ffffffa9b1ff8f9cffff6569ffffffff6a99afffb18944aaffffffa595ffff91ff95ff50ffb0ff8bff62ff97ffd0ffb8ff93a4ffffffff88ff503f56ffacff3dff99ff51ffc7ff59ff54ffb8ff90ffff95b08eff9dff89ffb2ffffff62ff95b2ffb1ff8dff65ff5698ffffff8d8effffb0ff90ff9856ff88ff9dff47ffb2ffffffff62b0884fffffffb0af834affff45ff61ff49ff4fff3dff23ff5fff83ff47ffbeffffa493ffc4ffffff679554ff85adffffffff516795ff8fffff956affff9371ff89ff90ff8dff83a3ffffb2ff98ff62ff44ff549cffffffff54ff5593ff9cffb8ff5effafff854fa0ffffffff95ffc8ff8885ffb1a4ffbcff9dffb8ffffffff51858fa0ffffffff5154ff3fffa083b0ffff95c4ffff8fff889cffffffb1af89ffffffff8bb050ff3cff9c98aaabffffff57ffafa0ffffffa54db0ff5fff54ff3cffffa097ffff4783ffffffff91a0b1ffa5ffff4790ff3cffff5fff4798ffffb193ffb84fffffff59ffb3ff5ca0ff9095ffff6aff97acffffff98ffa08dff65ff83ff47ff85ffafffacffb8adffffffffffff4761445f93ff98ffb89cffff83ff97a9ffff98ff9cffff98bfffb8ffa9ffb1ffff9cafffacffff9ca4ff62a3ffffff98ff85b8ff5cff54ff44ffc2ffa4ff4096ffff8dffffffff694f8bffc1ff5cff6188ffff8dff40ff4aa0ffffffff4f5f88b8ffff8d73ffffff8dffb8a054ffffffff4d61ffb8a044ffffffffb1a488acffffffff69ac88ff8353ffffffff3c69ff8588ff9c52ffffff8840ff44ff544bffffffb3a4ffacffc1ff8dff9cffff9cff8dff88a0ffffffff474f88b8ffffff40ff3c8852ffffffff65b1884bffff8839ffff8895afffffff614dff69ff40ffffff408bff5cff88ffb84fffd5ffbbff4affff8bff5456ff4bff95ffff69caffff99ff61ff8dff9cafffff9c53b0aaffffff8dff95b0ff56ff4fffff95ff98ff8baaffffffff8b88ff614fff3aff5e96ffffff88acff8bff5effffaa96ff4aff1affff8b2c59ffffffff4dac965250ffffff633aff83ffffa5ff8dffb1ffb0ff52ff54ff95ff83ffff8362ff73ff53aaff97ff559dffffffff50a456ffacff98ff4fff83ff6aff9cffffffaf88ffb0ff9cff9dff54ffbfffe2ffceffffafcaffb6ff62ff50ffff9d98ffbcffffffff884fff4461b8ff65aaab9bffff53ff6affff51ff6affff4f954dffffffffff5f5198b2ff8e52ffffff636aff5139ffffff639856ffffacbaffff6aff561dff8dffffff5fffb29889ffff968fffffffb2a483ffffffb2a4ffffff8dff51b2ffb6ff5698ffa5ff62ff6affba5cffff71ff6aff9654ffff51ffa4ff8fff98ff96ff4fff5650ffff5044ffffffb6ffbaa4ff96ff6affb9ffa5ffffffff9dd6a4ff985cffffff8fff88a4ff98ff95ff83ff56ffff8bb9ff89ff50ffff8b90ffa939ffffff4fff51985240ffffff6a6dffb8ff73ff8bff69ff3dff8dff5e3fffffa4ff8eff96ffb2ff99ff56ff9dff52ff5eff69ff8dff89ff95afffffffff5d98ff88b2ffb8ffb6ffffff5d90ff96ffb2ffb8ffffff968898ffff4f5fff994dffffff97ffb85f85ffffff8896ffa4afffff993fffff6a44ff8dffffffb99856ffffffff98ff883c4f3947ffffffff9688ffb1b2ffc2ff95ffd8ff85ffbaffffffb1b2ff85ff959dffff83ff885effffff515f71ffffffffaf63b1ffa3ff958dffffffffafc0a3adffffffbaa3a9ffff7bff63ff44ff8dff73b8ffffffff63af4fff4956a0ffffffa9ffa398ffacff8eff99ff95ff85ff9dff52ffb2ffffff73ff6d51afffff5ea0abffff3aff56ff6aff88ffb2ff8eff54ff44ff9dff50ffffffffff903c6a4f4dff8dffa9ff53ffb9ff5effffffffff903c4f6a52ffffffff904fff546a2effff5f39ffff5f34ffff53ff4f3dffffffff90ff544fff3f6a69ffffffa0ff906affffff966a5dff8dffffff3f8388ffff6a2effffff31ff98ffa05f56ffff5fb1ffff4fff5fff8effb1ff22ff5323ff39ffffff4fff5f6a69ffff8b8f40ffffff7169ff5fff9dff3dff8bffabffff5fb9ffaf4745ffffff5f98ffffffffafa3ff98ff95ff9dffb84eb2ffbaffbcff90ff97ffffff8b5fff83ff638effff5eff3dff4753b0ffffff6398ff54ffffffa78dff56ff5fffafffc5ff8fffdaffb0ff6ab19cffffffffff73a4ff5f40ff98a5ff54ffb9ff9dffff6a96ffacff50ff52ffff73a0ff5effb8ff9c59ffffffffb697ff855dff9cff8fffff7195ffff8d50ffb0ff8effff51ff5044ff56ffff8bff63ff47ff3fff53ff6d40ffff6dff98ff96ff8845ffff40ffb0ff63a0ffff8bff85ff51ff52ab65ffffff6ac0ff88ffffff95afff50ff8885ffffff63afff9dff7bff8fb1ffff73a5ff8dffffafff9dabffff8fff73ff9d59ffff96ff6d65ffffff5f8e8bffffff4faf3fffffffffb2c0ffac8bffaf99ffffff63839cffb8ffff85ffb8ff9dff95ffff9583ffff63a3a0ffffffffff83495f8eff95ffa3ff99ffd2ff9cb0aaffffa0ffffffff8b25ff6356ff83ff6aff934fff44ffffb1a3ff65ffffff93a09cffffffb0ff98ffa34fffa05cffffffffafa44fff9c96ff9dffffa0ff88ff8dff50ffffffa58896ff1dffa9ffd2ff9cffff9cb0ffff884aaa9bffffffff6aa48bff98ff20ff28ff47ff50ff39ffacff6dff88ff65ffff5fff4fff6dff89ff39ff47afffffffffff5f9885655effffff5365b8ffffffaaff9840ff50ff8852ffffffac8eff9697ffffffff973149739fa1ffffff59ffaa95ffffffffffb3936aff8dff88ff633aff4ea0ff73ff52ffffff8daaff51ff73ffffffff678f8dff6aff8334ff4affffff676aff83ff4aff8f28ff8bff5554ffff8dff88ff83ffa4ff633cffffff6751ffaa31ffffffffaa95ff9dff8fffffff4151ff83ff34ff28ff4a54a089ffffffff563cff28ff3aff34aaff90ffbcff59ffffffffff8daab1ff93a0ffa5ff965cffffff56ff8daaff90ff96b39bffff83ff8dff63ffa4ff53ff52ff8fff67ff2365ffff65ff5dff1fff56ff3aff24ff34ff93ffffff5dff953fff52ff54ff6935ffd3ffff83ff1aff56ff85ff65ffa4ff69ff9341ffffffb0ffa065ff5632ffffff65ff8588ff934affff9bff6aff4fff56ffff9b5fff34ffff954bffffff6a3f8dffffb063ff8f29ffffffffa465ff6a1a3cffffffffff8daaff8fafff69ff93a089ffffffa056ff8fff3cff6567ffff5fff29ff59ff41ff1affffff8daa56ff24ff69ff85ff53ff6523ffffa0ffa4ff9373ffffffff835faaff54ff4fffc9ff8bffa7ff41ff2aff69ff6aff93ff23ff8fffff5fff9089ffff883cffffffaa83ff8d732effffffff6783ff8fff85a0ff73ff3cff89ff8bff8effa4ff9dffbdff88ff2aff6949ffffff65ff9b53ff6d31ffffff8f6dff61ff67ffff95ff8565ff91ff73ff49ff1fffffff90a089ffffff67a0b9ffffff41a493ffff8931ffff9353ffff8fa3ffffb0ff599d5140ffffff5456ff4dff65ff4aff24ffffffff674136ff2aff3a51ffffff638d6dff55ffffff65aaff3aff8f28ff85ffffffff8fa0ffaaffa46affb0ffff83ff8f8dff73ff8bff8eff3fffffff528f93ff91ffff8eff95ff96ff69ff91ff85ff93d6ffff5f4a40ffffffffff956735b09044ffffff3aff285cff44ffffffff5d54ff9383ff8d40ff8bffc4ff85ffff8588ffff9355ffffaaffa0ffffffb3a093ffadff08ff2aff3cffc0ffb8ffb0ffffff83ff67a054ff55ffff8fffaa89ffff5f85ffff837b56ffacffffffffff8d85ff35ff8baaff23ff8fff96ffb640ff44ff67659fffffff3cff69aaffb2ffa0ffb3ff41ff25ff56ffa7ffa3ff63ff67ffb8ff1eff35ffb0ff39ff53ffffff893cff5cffff4dff3c3aff3928ff31ffff69ff83ff5dff89ff8dffb0ff90ffff6953ff3140ffffff5435ff3d8fffffffff8dff9093ff4d3a44ffffff7ba7ffafff9bff89ff56ff90ff8f55ffffffffff9b883c4d65ffffff9688ffffff90ffa0ba8fff32ffc0ffbeffc4ffc885ffff85ff7bffb0ff4aff31ff54ff67ff5fff89ff399fffffff449cff88ac47ffffff8954ffa4ff8fff93ffacff6affb2ff9cffff40a0ffff63ff61ff5fff28ff8eff95ffff6affcaff5154ff53ff3dffb6aaffffffff56a054ff28ff3aff2a47ffff34ff8eff9cff4a59ffffffffa040ff445165ffffffff518fa0ff95ff88ffb2ff9085ffffff9361ff6dff3dff28ff4aff51ff85ff53ff5eff47ff1fffffff6da063ffffff936d89ff90a3abffffffa4ff73ff8959ff8fffffffa45d47ff5effffa09fffffffdaa0b3ffff6aacffff833dffffffffff8f8d56349cff65ff3cffffff8388ff90ff8f8effffff548fff5cff9bffbcffa496ffffffffff936affb0a4ff8e40ff3cff88ff96ff5c51ffffff4769ff67ffffff53ff5e6795ffffff476989ff63ff8fa3ffffff56ffb3ff8fffff9554ff85ffb1ffa3ffbbff5eff96a0ff8effffff47a0ff8e9044ffff88ff3affa4ff9026ffffff63ff7336ffffff7336ff5d5cff4bff2aff27ff52ff34ffff9b3cffffffffa33c1fff5447ffffffff633aa044ffff9bff3affa4ff9026ffff6aff44894d97ffffff93a7ff4fffffffa08dff93ff96ffffff4140ff8d8fffac6dff39ffadff35ff47ff5effffffff9da77b69ffff5131ffffffff9344ff40ff8dffb0a089ffffffffa0ff966aff476997ffff96ffff8eff93ff966dff35ff97ff95ff475cffffffff8bff47406959ffff9056ffff5d73ffffa3ff56ff8dffaaff9cff97ff59ffacff5eff8bffb8ff3d63ffffff89a0ff96ffb8ffb0ff47ff88ffffffffffaf965f88ffa0ff7bff89aaff83ffffffff36635c3dffffaaacffffffff8563ff594dff5328ffffffff3c635631ffffb11d9bffffb0ff9bff8bff56ffd3ffb2ff89ffff9751ff8eff34ff6dff8dffff8d8fffffff957babffffff5faa6365ffffffff284dff4069ffff96ff936dffff9389ffacff90ff59ff3dff8fff51ff56ffffff5f8bff516545ffffa4ff6dff8dff5cffffffb0b2ffc0ffaaffffffff9baa8896ff8dff8e40ff739fa1ffffffffffa38dff7bff83b0ff4eff5c95ffffffff69ffafaa88ff56ffb6ff8d9bffff8d85ffff8d8fffffffff9b3c83ffacff8d93ffffff65ff93ff8588ffb09fffffffffb0568effaaffff9565abffffff65acff8bff96ff8fff26ff52ff9fff73ff83ff49ffff65ff1aff564dff9397ffffffff619ba4ff8dffffa3ff9b90ffff97c8ff8fff93ffffff3a65acffffffbcaa962effffff69ff659bff8fff83ff56a1ffffac89ffffffff69ff31b08eff969dffffffffffffb0a46795afff54ff85ff93ffa1ff5eff89ff8fff5cffacff9651ffffff4d83ff69ffa3ffa1ff5eff67ff65ff41ff89ff8fff8dff90475043ffffff4d9cffff65ff47ff4f40ff96ffa5ff73ff4bffa3ff55ff5cffffffffaf97ff98b0ff90ffff4b8dff7389ffffffffff3c6aff40474f9bffff98a4ffff5eff44ff40ff67ffacffffb06aff4fff35ffa3ff2895ffff44ff6a20ffffffff55ff676595ff96c2ffff2eff54ff5cff39ff47ff6183ffff40ffffff95ff90b3ff4744ff32ff4effd4ff5cffffff8dff89ff9b47ffff5db3ffffff9754acff4eb0ffffff91ff8dff6a5dff95ff65c2ffff5c98ff85a0ffffff47b0ff89ff99ff90ff98ff5dff35ffe4ff04ff3cffffffff5d97ff91b0ffffff83ff4b4dff69ff53ff7bff67c4ff99ff9fffffff39b08effb32effff83a4ffffc4ffb0c2ffff69bbffffff8b8dff83ff67ff653fffffffff5db097acffff97ff6795ffffffff61834f9bffff8bff9585ff2050ffffff8b8dff9cffffffff8b50ffac2effbaff8effcaff5cb0ff73ffb8ffffff65ff8d31ffafff89ff5ca0ffff6a95ffff4420aaffffffff54ff8e2eff41ff20b0ffa0ffffffffffaf5d67ff5fcfff9fff7bff73ff4bff55ffbaff6289ffa4ffffff976995ffffff95549cffff9785ffff4b9b9dffffffff5f89ff65ff35ff3dff9bff4740ff32ffacffc4ff20ffff3f50ff73ff98ff9c59ffffffffff55629565ff4fff6affffffb095b3ffffffff5f406aff8eff4f59ffff8bff85ff65ff62ff24ffb3adffffff6ab0a3ffff6aff62ffafaaffffff67ff6a95b8ffffff5091ff90ff9747ffffff975ca0ff9cffff8bff3c98abffffffff59ff4f2f40ff36ff34ff3cffb8ff67ffff5fff5995ffff5c9fffffff5954abff39ffffff3cff40ff54ff535dff85ff67ff3947ffffffff675d4065ffffff5d47ff6555ffff67ff209cffffff652944ffffff69408effff83ffaaff59ff65ffffff95ff8d69ff34ff6540ff63ffa4ff8541ffffff835d3dffffff6783ff8dff8eff65ff3fff95ff4dff85ff5c5043ffffff5dff6aff54b8ffffff4fb0afffffff406a9bff44ffff99aaff8effff499cffffffafba83ffffff71ff698b50ffffffffff698b5f40ff41ffb6ff28bbffffff3c4f20ffffff5298ff50ff40ff89ffafff9bff39ff9c65ffffff988bff9cff8eabffff6595ffffffffff506525ffc2ffb0ff972eff83ffa9ff24ff9c5effffff905dff50ff41ff5cff95ff85ff6dffff8baaffff5db8ffffb020ff8eff9cff24ffff44ff40ff5065ff6343ffffffffaf906aff83ff8dff8bff8eff32ff73ff9cff9b9dffffffffffffaa8bb06aff3dff9bff4740ff32ff24ff98ff73ff9c59a1a2ffffff73ff8d4dff56ff85ff4fff7bffffffffff9cffb193a0ffffffa06ab2ff9fff61ffceff9dffa3ff88b3ffff4dbcffff6aa2ff55ff2eff5083ffffffff8dff8869ff73ff61a59bffffff98ff83ffa2ff882eff56ff6aff67ff8e4bffffffffff676d83ff71ff9ca7ff8bff9bffff6756ff20ff41ffafff6a39ffffffffff91a06affc4ff56ffa5ff9b83ffff3fff57ff5698ffffffff9183ff73ff8bb1ff9b9cffffff69ff6dff83ff56ff6a4dffafff8588aaff53ffffff4d83ff7bff8bff9bffffff4d83ff6388ff53ff6765ffffffff885eff61ff9c3fff56ffffff8b4b65ffffa753ffff884f4affffffffff504dffa79688ffa0ffa2acffffff676aff56ff98ffa7ffff53ff67ff6aff563cffff614affff672bffff6135ffffa0ff9855ffff834fff3995ffffffffffffff3d6affb293b3ff2effa2ff9bff9983ff8da0ffff9bff5698ffff93acff65ffffffff8b983dff29ff2eff6affafffac88ffffff98ff8dff6a4dff54ff95ff99ffbcff69aaffff54ffaaff98ff69ff23ff4effacffa2ff6aff5cff9539ffff699dffffff83ff8da0ff98ff884989ffffffffff654bff6398ffa0ffd641ffff885cffff8853ffff89ff99ff83ffafff7bff8e56ffff5655ffffffa788ff71ff56ff65ff834a40ffffff8bff8969ff54ffa7ff4aff85ffff4dff895cffffff568825ffff8b4fffffff9baa91ff8effff65a2ff95ff7b59ffffffffafff93ff29ff4e17ff41a0ffbcff85ffffff894eff4aff85ffaa56ffb1ff98ffff8d2effffa09bff59ff8effffff6a6dffa5ff9bff599cffffff4b93ff54ff9bff85acffff6753ff658fffffff6598ffa0ff5cff93ffa9ffa7ffbcffffff6598ff83a2ff96ffacffff6affa2ff98ff6589ffffff896aff9cff9849ffffa29dffffffff65ff8339a250ffff6559ffffffffaf63ff73bc88ffff6753ffffff67a0ff98ff93ff85ff9bff40ffaf56ffffb6ffa28effffffff67a0ff9cb6ffacffa9ff8effafff658fffffffff6affa067ff5cffa2ff98ff5effcab6ff8eff889597ffff50ff6affa0ff8fff95ffceff93ff88ffff95ff888eff59ff53ff56ffffff83ff8f17ff9bff59ff8effa29cffffffff8885a0ff9cff4aff89ff99ff65ff93adffff8fff88ffa0a3ffff56ff6affa0ff88ffffff836aafffffafc8ffff889cffff63b9ffffff56a08fff53ffff8565aaffffff71b298abffffffffff85659688ffa0ff91ff7bff23ffcaff93ffa2ff2bffff67ff65ff7b95ffff56ff67ff54ff93ffbcff5cffd0ff8883ffffffff65ac88ff8dffc8ffc4ff4eff5cffbeffb6ffa2ff5650ffffffff93b367ff65ffff9cff6595ff21ff91ffc3ff8bff55ffacff59ff69ff9bff632fffffff61ff6783ffffa0ff9c56ff63ffacff53ff65abffffffa0ffaa83ff656affffffffb6ffaa6d6aff63ff2eff26ff67ff3dff52ff85ffffffff526a93ff5cc8ffcaffbcff8effff9fb8ff50ff658fffffffffff6ab654ff93ffc3ffabffb1ffff56aaffacffbeff31ffbdff65ff69ffffaaff93ff6988ff55ffff5659ffffff2e6a49ffa2a089ffffffa056ff9bff69ffffff9b88ff67ff8365ffffa289ffffff8865ff5663ffff69ff656affffff89678f9743ffffa0ffffff89ff8f3fff85ff9bffceff25ff57ff69ffffff9693ff8527ffffff83ffbc7b2affffff4ea01effff93316aff35ffff8988ffff89ff88ff96ff8339ffffff61afffb656ffff69ffaa98ffffff8588ff67ff7bff6965ffffff9d6aff5691ffffffaf88ff2effaaff54ff67ffc3ff3cffc4ff69ff59ffa28dffffffff69449b9cffffffff9cff968361ff7bff69ff65ff564affff93ffff2eff93ffa0ff89ff69b3ffa2ff9fffcdff31ff53ffacffff2aff6988ffff83ff8940ffffff5483ff89ff88ff2aff31ff53ffff2aac28ffffff9c8dff69ceffffffac93ff6955ffffff692a4affff63ff54ff5391ffff96ff93ff2a7bffff67ff63abffff96ff69ff893cffffff962aff69ff9bff3cff44ff6332ffffff67ff698939ffffffa389ff8327ff65ffff6aff88ff5685ffffffffff8d61ff6793ff5cff85a0ffacffbcffa3ff50ffb8ff7bff658f43ffff8bff9bffafff89ff57ff99ff44ff6aff96ff8fffff6759ffffbc88ffffa0ff9c56ffffffff91a0ff9cb68397ffffffffffafffb293ff99a0ff98ff88ffff9939ffa3ffac89ff7bff91ff2bff9cffffffa2ff9c63ff7bff6aff96ffacff89ff65ffffbc88ffffa939ffff3573ff56ffff88ff98a3974d47ffffffb86dff56ffffffffa34d4f6affacffa0ffffff6d4fff63ff56afffffff6dff5663ff6a9cffff6aff63ff712effff63ff4f85ffffff6a63ff73ff4fff83a2ffffff85635effffff6aff7b4d9bffff8839ffffffff39ff9bffbc4fff3f6aff35ff8d69ffff93ff8effa2ff98ff88ff9697ffffff973dff419dff53ffffff6a3dff41ff71ffffff9997ff71ff83ff41ff7b63ffabff52ffff4f53ffffffffaf4f1769ffffff8b7b2547ffffff5698ffffffff89ff9daabcff982eff4affffffaf9b69ffd6ffffff56a05c40ffffffff96ff93636aff56ff8eff9c8fffffff6dff5cff9b63ff69ffb3ff83ff53ffffffff413d6dff7b5dff31ffffff935dff6989ffff41ff6995ffffff7b69ff5dff5ca2ffff93ff8eff96ffa29743ffffffff97ff4763ff7388ff5659ffffffbcff98ff6d63ffff8b25ff8f65a148ffffffff5c9588ffffffffffa195ff413fff69ff62ff8588ffff62ffffffff83ffa13971ff63ff5cffb0ff1effc6ff31ff5fb1ffa9ff57ff938effffff39ff95ff5085ff93ff69ff4e96ffffff8862ff59abffff509ba4ffff65ffff8bff63ff5fff5cff73ff59ff5440ff20ff88ffff63ff5fffa4ff96ff5483ffffff953f8dff57ff69ffffff6396ff88a3ffffff85abffb1ffc69bffffffffa5a49bb8ffff59b0aaffffff5fff69ff95ffafffa1ff4aaaffbaff8effffffa9a5b2ffff3f6dff51ff419cffffff97ff914fffffff412eff5cffffff694fff67ffb9ff8dffa3ff4bff47ffafff6dff4150ff3dff32b0ff73ff85ff55ff5fff9cffb8a2ffffffff8365ff59ff6935ff9bff5cffff5c6dff4eff7bff85ffffff957bffaaff6dffa1a2ffffc8ff9c93ffff83ffa247ff9748ffffff65ff5f9cff54ff67ffa3ff96ffceff5cffff35ff54ff69ff48ff3cff4bff28ffa3ff7bff23ff5cff2f9bffffffff595467ff69ff29ff7b95ffff95c3ffd3ffffff6588ff4f4affffff6795ff5932ffffffff9b5f69ff65ff6dffa3ffff5f63ffff5f59ffbaff7ba1ffffff54ff69ff679541ffffff65ff6995ff9bff56ff6744ffff8eff54ff48ffb88fffff69ff7bffa1ffff69ff7b9bff6dff73ffff8bffa183ffff67ff65abffffa48f50ffffffffff885f6595ff8fff6dffa3ff63ffff9bff634fff56ff8d85ffff48ff54ffb0ff28ff50ff69ffff5f88ff31ff3947ffffffff699588ff50ff9b93ffffff69ffa28effb1ff56ff54ff93ffa1ff85ff9cff96ffffa2baffff47a3ff48ff8f97ffff5cff6aff8dffb0ff54ff31ff9c5143ffffff8e65ff69ff6dff8dffffffffff2b8baaff69ff4f9b88ffb9ffb2ff73ff63ff28ffff59ff9bff5cffff916dffd4ff85ff7bffff2ea248ffff28ff1a47ffffff5065ffffffff65ff4f88aaff96ff7b9bffb9ffc3ff2843ffff88ff50ff4fff85ff43ff9b93ffffff2ea2ff88ff8eff4897ffffffffb097ff657bff88ff93ff5995ffffffff455c35ff62ff2bff3fff47ff415f4dffffffff8395ff50ffafffa1ff65ff8dff97ff9bff32ffabff28b0894cffffffff4d93ff8bff73ff88ff4bff59ffa5ff7bffff89ff61ff4956ffff8bff4eff56ff394affff6132ffff285598ffffffb283ffffff567198ffbfffc5ff962cffff55ff65ffbdffa2ff71ff06ff29ff39ff6dff69ff5eff49ffac20ffffff89ff56a0ffaaffbcafffffffff89ff615698ff83a3ffffff4a884fffff71ffa5ffb3ffffffffa0b39383ffacff7b2bffff89ffaa6affffff8961ff5eff28ff96ff6aff8bff65ffff61ff8988ffffff9398ff898dffffff71ff56ff7b98ff881effffff4f9825ffffffff9889ff839355ffffffaf9939ffac47ffff8dff8bffff8b69ff4fff47b8ffffffff558b56ff88ff8dffa5ff4f85ffffffff6d939cffaaffff67ffa7ff5698ffacffbcffbfffa3ffff6db8ffff6349ff65ffb98fffff83ffffffff8f9356a0ffb9ffa5ffc3ff59ff65ff47ffd8ff69ff85ffb843ffffff57ff474dffa7ffc4ff65ff7bff67ffffff614d4effffff474dcdffffa74fffa3ffffffffff4767938bffb9ffa7ff6556ffffff4dffc099ffffffffff614d4effa2ff8d89ff96ffffff4d8b65ff3998ffbbff2bffff8883ffffffff7bff8b4d98ff20ff6aaae0ffffff47ff56a7ff4fff20ff65ffff99ffff65ff5698ffb1ff39ffffff8d6948ffaaff4f89ff83d4ffffffff4d98ff20ff6affd5ff3989ff65ff8351ffffffffff57ff478d98ff834d49ffffff888343ffffffffbeffa79893ff69ff65ff6aff43ff18ffb6ffafa4ffff47ffa7ff4fff5685ffff85ff93ffffa798ffff5648ffff43b8ffffff566339ffff4861ffffa749ff83ffb98f3cffff4fff49ffffff4f9341ff1dff2bff3fff69ff4affff4a65ffffff6a93ff63ffffff4aa083ff2fff2bff6961ff6dffffff8f49ff28ff8bff4fff96ff69ffff4bff61ff4f4affffffff1841563cffffffff6da78dff56c4ffff47ff27ff85ff695548ffffffff8361ff67ff6d93ff85ff71ff34ff65ffff896945ffff85ff71ff69ff83a5ffffffff6569a7ffffff63858fffff6989ff8339ffffffff69a78bff67ff71ff89ff8f59ffffffffa09383ffa3ffbcff96ff31ff98ff85ff7bff7151ffffffffb1a0ff96ff8f93ffff9690ff59ffffff6a9369ffa543ffffff4a98b940ffffff4183ffffffff7bff8f995690ff55ffd8ffa2ffb8ff8dff4aff48ff9cffffffff3934ff48e0a054ffffff834dffafff96ff98ffb6ff69ffff67ff8b65ffffff998bff83a2ffff8bff698dffffffffffffb37167ff47be98ffffffffffb1ffc367ad988bffc2ff54ff99ffacff4fff96ff8393ffff93ff98ff65ffafff69ff96a4ffff4fffb385ffffff9654ff93ff98ff85ff4f8fffffff8d934350ffffff478dff51ff56ffd2ffffffffa067ff7b69ff56ffd289ffff4783ff2fff4bffffffffb2b3a0939dffffffff4a69ffb68bff99ff7bffffff8b98ff99ffbdffffff998b4dff28ff51ff55ff47ffff9939ff6dffffff996757ff61ff8d89ffff5483ffa4ff43ffffff8bff7b69ff56ff71ffa3ffd2ff50ff4bff57ff63ffa4ff839db0ffffff41ff47ff4d93ff96ff8dff54ffffffffff8bffaaafff54b099ff9389ffff9cff548fff28ffff5548ff85ffb8ff2c4cffffff556aff29ff47ff51ff56ff4cffffff83a040ffa4ffffff8b99ffff51ff9983ffa44dffc3ff96ffff40ff4aff1eff2654ffbcffffffff5647399dffffff8d9d69ffffffffffff6a6789ff8fffa7ffe1ffceb6ff47ffc6ffa4ff73ffffff8967c2a093ffffffff89ff909361ffff9dffa0ff9c6dffffff675439ffffff9c8dbbffffa0ff8373ffff93ff6aff5426ffffffff478d67ff61ff65ff55c3ffff54a2ffffff5447ffc0ff3f63ffffffff549c8dff96aaffffff83ffa79cffb124ffffff8d6769ff8b43ffffffffffb393a056ffa3ffff6aa2ffffffb39348ff49ffff93a7ffff699dff7bffff7baaffff8bff9355ff4cffbcff6531ffffffffff564793ff9dff99ff96a0ff50ffffff45ff264dff9320ffbcff39ff49ff3c25ffffffffaaff56a0ff96ff65638544ffff83ffffff83ffa73fffa4ffffffb2ff44ffd4ffe0ceffbea093ffc4ffc0ffb8ffb0ffffffff67a08fffafff96ffc4ffb0ffffb099ffffffff6ab620ffbe93ffffff44a0b8ff2554ffffffa7ffa093ff7bff8bffa2ff8dff9d31ffffffffa0678fffc4ff96ff2549ffff9965ffff4f85ffffffff5667ff6d8fff5dff89ff99ffff47b0b99fffffffff476388ffff47ff6aff83b9ff56ffff50ff96aaff85ffffff6d8893ffffffaa638dffffff486a20ff89ff3fffff93ffa7a0ffffff73bfa5ffffff83ff8dff5963ffffffa083ff8847ffff9056ff6affffff96ff934fa4ffacffff6a20c3ffffff99aaffb9ffa5b0ffffff6dff5eff6399ff96ff934cffffffff9363ff47ff48ffb8ffbfff4cff73a7ff40ffa5ff45ff5644ffffffffff7b41634fff5eff6aff4524ffffff71ff477351ffff93ff8dff63ff51ffc3ff3fff9043ffffb9ff73ff8339ffffffff4f416dff59ffffbfffff90ffa0ffaaff48ffc341ff99ffac63ffffa05effffffffbc6341b9ff45ff508fffff6dffffff4fff636d8fffa4ff50ff2bff47ff73ffff8883ffffc28dffffac39ffc4ff31ff25ffbcff69afffffff4dff478bff8fff6dff51ff43ff89ff39ff48ff88ff2565ffffff965dff65ffb8ff88ff8dff93ff73ff5effa2ffff4fb0ffff2544ff399fa1ffffff65ff8939ffffff8b98ff7bffacff89ffd8ffa4b6ffd4ffffff6548ff4fff63ff7bff8885ffffff98ff884fff63ff7b69ffffff47acff89ffffffb38998ff7b93ffffffffff5693b3ff59ffaaffa3ff4affbdff89ffa5ff858843ffffffb961ffff69ff63ffbdff2cff9fff9657ffbbff39ff6aff65ffff9383ffff43a2bcffffff63ff65acffff69ff63b3ffbbff83ffffac73ffffff55564aff5eafffffffff7b6aa944ffffffff99ff6a56ffbeff73ff6361ff5eff25ff55ff4fffff8f7bff85ffffffff619356ff65ff6aff7bff85ff8d44ffb8a0ffff83ff69ff63ff7bff71ff65ff6aff4cffff65ff6955ffffff88ff47855940ffffffff88ac63ff7bff93ff8fffffff894fa0ff83ffffffafb3ffac73ffffff694fff7bff89ff7359a1ffffffffad56ff69ff4f8bff71ff61ff44ffa0ffffa263ff7bffff4fff9998b0ffffff83ff4f61ff4cff5effa7ff73ff56ffff4dff96ff5eff4f98ffffffa569ff65ff61ff56b0ffffff614dff3fff69ff8f59ffd850ffffff7ba9ffffff5620ffb0ff8dff4aa0ffa3ffff6940ff3cff5054ffffff93ff6947ffffff59ff4748ff93ffd257ffa4ff83ff4cffffa5b0ffff9350ffff63a1ffffff69ff4cff8347ff56549d9bffff56ffffffffff67a7ff57b3ffb647ff89ff6dff5698ffffff574790ffffff47b6ffa08fffff8d20ffffffff40b9a06affffffa798ff25ff6dff57ff6765ffffffff54b9a0ff5043ffffb9acffffff9cffc669ff54d8ffff89ffffffffff4fff57482eff28ff3c47ff56ff65ff89ff6d98ff43ffffff475dff56ff4f90ffa54dffffffffffa3ff9cb6478fff8944ffffff4998ffffff73ff5489ffa1ff8fb9ff4fffac51ffff47ffa0afffff5dff98a4ffffffff63b393ffc6ff47ffa1ff99ff8f83ffff4dffb9ffa3ff67ff4fff56ffa5bcffffff5467ff65ffdaffd5ff12ff3aff69ffbcff9bff56ff9fffff43ff63ffb1ffc68dffa1ffacff4aff2bff7bffffff69afff548bffffffaf89ffa1ff5699ffff4f57ffffff678944ffff69ff1eff8da3ffffffa35dff4790b0ffff99ff8dff894c97ffffff93a7ffb6ff48ffb8ffbcff88ffffff54ffb6c0ffa040ffffbdff93adffffff9089c4ffffafff562effff93ff544cffffffffa38f90ff88ffa0ff2fffbfffbc51ffffff8fff6183ff89ff5eff6affbbffffffffa09361ff7344ffff8f12ffffffff54678d20ff4cffa7ffffa06343ffffffff9990afffa0cdffffffa0ff47ffac93a4ffffffff8f3d48ff3a6dffffffffa083ff56614affffff6dff638fff99ff61aaffffffa093ff90ffc4ffbdff4affa4ff89ff61b3ffffffffff998f5467ff6150ffff8bff89ff8fff6affbcffbd49ffff8f59ffffff9c51ff90ff61ff6765ffffff44ff93a0ff9fff8b85ffffff63ff61afffb3ff6aff54ff44ff71ffffffa98fb8ffffffa08f59ffffa9b6ffffb3bdffff8fff54ff93adff4cff65ff509bffffffff73a4a097ffffffffffc2af4448ffbdff8bffacffc4ffc0ff40ff14ff50ff90ffbcff25b9ffffff569b98aba6

private lemma ok3 : checkCert 0x200000000000000000000000001210404000040000000000000000000001 0xc5049040000000000000000000000000 12743 9 code3 = true := by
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
