import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

-- Credit: @GusEllerm

namespace Green14Proof_H1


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

private def code0 : ℕ := 0xffffffff746b8cff89ff83ffffff9e6780ffff67ff6dff5dff804fff3bffff8073ffff6264ff85ffffffff6bff836dff89ff9eff43ff73ff48ff748cff82ffc4a7ff71ffff827dffffff89ff4a8c8bff76ffffff67ff4fff8bffc7ff3dff80ffdaffafffa1ffacff85ffb9ff748cffb8ff82ffff89a3ffffffff8bff6bb08c64ff5eff46ffffffffff49ff6a6b5dff8bffd4ffffff6352808cffb8ff4fff67ff5effffffff5d9e6aff8cff67ff5e82ffffffb08cff6a71ffffffffa789ffac38ff8cff40ffafff70ff6bffb0ffa1ffe8ffff6b85ffa6ffffff85ffb0ff808c62ff5ebaff643c99ffffffff5d4632ff5eff43ffff62ff322effff6210ffffb076ffff80abffff49ff4dff624affffffff2263ff5eff6233ff5dffa6ff10ffffff3962ff4affffffffff4062324f34ff0dffff673bffffff2eff405dafffff5cff621dff4bffa9453dffffffffbe45bcffa5ffffff4535ffbc34ff5eff32ffa9ffacffffff7640ffa3ff5dff43ff70ff5e4fffffffff675c3dff70ff5e87ffff7dff763f42ffffff5cff5dff6b49ff43ffabff4dffffffff9eb0495effff6bb5ffffffffffa5b0ff80ffbc45ff7d9dffcc4fffffff9dff49624b38ffff80ff76ffffffff42326dff4aff43ff5e4555ffffffffff455dff638cffc08052ffffff7667ff6bb9ffffff9eff6d5dff5e488effffff6b67ff4fff70ff5cff5dffffff5d89ff5cff38ffa5ff40ff3cffacff43ff4affffff5d809345ffff997dffffffb545ffffffff62ff678763ff6bff45ffa3ff3dff4389ffb6ffffffffffff456bb289ff83b093ffffff4589ff365cffffac706affffff4393ffffff6b99ff5cff5dff45ff62b0ff7074ffffff45ff6789ffffffff43ff89afff6393ff39ff62b0ffa1ff49ffd7ffd2ffbeffa5ffffff45808cffffff4f93bfffacffff6b64ffffffffff6b454fff6789ff35ff435cffff6370ff82adffffffff43ff6393ff6ab0ffc0ff64ff5c46ffff5dff5cff6dffffbc6affb6ff1cff40ffa1ff74ffb0ff64ff6376ffff74ff83ff5cff8cff80ff6448ffffffffff7d6ab9b0ffbeffcdffd8ff63ff48ffa6ff74c4ffff6bff74ff9385ffffffff9380ff7d83ff74ff8cffffffff385dff5cff43ff6a83ff7445ff82ff64ff8555ffffffff9dff55ff5dff748345ff99ff3cffffffff55ff6380baff6affb6ff5dffc1ff71ff48c0ffffff63837052ffffffff6a6b8cffb0ffcaff73ff74ff6dff55ff64ff7dff76abffffff895dffffff6d5dff62ff67ffffffff43b06dffa5ffc4ff70ffffffaf67ff6dd5ffad3d45ffd7ffacff1cffff67baffff7663ffffff6dffba6710ffffff7d67ff76abffffff385d488e9affffff896aff74ffffff7d5d45ffb3ff35ff22ff8cffffffff5dff7d67ff5e83ff87ffa1ff9eff74ff82ff8cff5543ff80ffffffffff7d455d6aff5e70ffffffff9effb58367ff73ffd5ff76ff7448ffff82ff8cff4571ffff8339ffff5dffffffff9a6aff5dff4567ff9dff7dffff7d8effc7b0ff39ff9e6bffffffff7d8eb0ff6affffff45ff70ff5dff4844ff50ff62ff39ffff5d43ffffff7d452fffff80abffffb076ff644fff41ffff4fff55ff763fffff768742ffffffff67ff99ff70ccffba6aff4fff7685ffffffffff8c74ff55ffbac0ff7073ff71ff6b52ffffffffffff5d746bb0ffa58cff8eff82ffbeff80a7ffffffff89ff9e67ff7382ff8eb8ffffffa7ff836bffffffacff4fff7d83ff87ffa7ff8c73ffffff74a7854d95ffffffa3ff9eff8bff8cff8599ff80ff8effff9affffffffa393ff8b80ff8eff67b0ff38ffa6ff47ffc4ffb8ff6aff82ff85ffffffff856bff9ab0ff8effb8ff80ba3cffff6bffffff95ff6abaffa640ff35ff1effdeff83ff80ffffffffffffff934fff49ff2b6bff6780ff954583ff6affffff936db09affb8ff9effffffff4fff40c0ff8cff9eff6745ffb08e62ffffff67ff49ff8cb0ffb85e4cffffff8e6dff9eff5effff62ffa7ff87ff99ff934dff47ffffffff7d8e67ff8cff9d5cffffff42ff5d45ff5eff8cff35ff47ff80ff4aff8b43ffffffffff7d8e4267ff7395ffff9e4cff48ffffffcdff626dff6bff80ffff8763ffffffffa3ff6b93b0ff9dff43ff45ff9aff488c74ff64ffb853ffffff5273ffffff6dff5d93ff95ff5eff9eff70ff8045ffc4ffc0ffb8ff43ff82ffa3ff6bffff6dff8effffffff392eff5d6dffffff4a35ff6267ff3bff3fffff67c4ffffff446d4bffff6787ffa3ffff52ff4dff5dff67ff9a40ffffff52627345ffff5dff67ff43ff5eff6bffc43cffffff6735ff1aff74ff6253ffffffac9e8bffffffff4367ff6b8c47ffffff496bff67ffffff67ff6bcc3cff55ff70ffc0ff5e99ffffffff67acffd5ffba9aff8eff6b958358ffffff89ff8e9eff5dffffff4d80ff44ff74ff42ff9effffff994d49ffff8971ff46ff43ffff80a7ffffa1a5ff25ff50ff85ffff70ff8eff9e5db0ff58ffffffffbe9ea1ffb3ff50ff4fff71ffa3acffff5d95ff7dffffb0ff4c5effffffb05d6affffff63ff5d8947ffffffa3ff4f63ff5dff70ff5882ffffffff7db09aff82ff50ff85ff4dffc4ff95ff532fff64ff76ffffffffffafff6a4f895cff52ff70ff58ff95ff4cff85ffffffa36782ffb3ffb8ff4dff8bff9effff32ff58ff4c8effffffff80ff52838eff82ffffb889ffffff4c80b9ffffa18563ffffff4c8e5effffffff8eb970ffbeffff714dffff8eb0ffff627d53ffffff638964ffffffffc780ff62b0ff4fffc4ff58ffffffff53a180ff62ff9affb9ff6dffc4ff584cff76ffffff62b06aff7dffff52ff495effffff89ffb06347ff64ff823cba97ffffff6795ff5cffffff5d808eff6aff82ffffff52ff808c47ffff6bff67ffffffafff5d8cff82ff6dff67ffff6795ff4fff833c99ffffffffff47ffabbaff746b58ff4affacff34ffffff93ffbabcff22ff95ffac8eff5cff82ffffff5dff642e48ffff951a53ffffffffffff536d8cff646bff5dff7080ff87ffff8cff64ff95ff5c48ff939affffffffff62ff67a583ffa3ff58ff95ffa68cffffff93ff458cff82ff9affa3ffbfff70acffffff8cbcabffffff6499afffff6bff95b6ff38ffff95b940ffffff8effaf9997ffffffff4db953ff9aff99c1ffffffff679d8eff93ff5c43ffffff6aff808cffff83ff8cff8093ffffffb2a595ff34ffffa6ff7447ffffa5bbffc4ffb8ffffff99ff6dffb2ff42ffc0ff6aff74ffa68cffff99b8ffc43cff97ffffff4099ffffff6dffc7ff8562ff6480ff6aff34ff8eff49ff5cffffff80b9ff9aff49ff70ff99bcffffffffff74996bff6dff7340ff4affb9c0ffff5397ffa3ffffffff4073ffa5ff828c95ffff8ec4ffffff5e8eb8baa7ffffff538cff62ff4fffabff83ffffff645dffffff6dff5dff643c99ff6aff384dffff8770ffffff998c5effff6295ffffffffff4999a5ff53ffb6ff5e8cff8eff4a67ffffffffff6ba36dff998cff95ff74ff36ff385cffffff53ff839997ffffffffff5e3c8c93ff85c1ffffff678743ffffff6dff5eff4f6bff53ff97ff70ff9aff43ff64ffffffffff6bc1ffa18cff74afffa545ffffffffff9a406bff5c8cff8eff5eff53ffa3baa7ffff4dff5cffffff3c6bff5dff5c99ff5eff4347b0ffffffffffa56bff73ff93ffbcba62ff48ff5effffff45ff4967ff3fff4fff52ff408effa3ffffff8eff53ff4f6b9aff82ff434cffffffff5c67ff5e8eff85ff9dff64ff52ff43ffffffff955e8eff85ff9dff9aff643cff87ff5dadffffff5d80ff5eff5cffadffffff5dff5cb09aff47ff8246ffffffffa7ffb06280ffffffff4d6bbaffacffffff6bba99ff25ff42ffa58c8bffffffffff4aff588cff8e6273ff8bffc4ff4bff82ff35ff43ff85ff6d5579ffff97ff8bffacff82ffb6ffb3ffa3ffffff806d74ffff74adffff8bff8cafff6bffff89b2ffffacffb085ffa6ffffff6dff79ff47ff748062ffffb8ff8c5effffb876ffff6dff6b64ffffffffff9a4f8579ffff80ff83ff79ffc0ffb0ffff42ffa6ffb0ff40ff748cffacff9e62ffff58ffb05effb8ffff7982ffff6bff8764ffffffffad838bffffffff8358ffb04fff55ffffffff47a7ff83ff5362ff5cffafff558cff826dff3bffffffff834f52ff4dffa3ff5eff79ff53ff6473ffff7995ffffffffff6db06aff8bffa1ffb9ffafffb68cff4aff87ff43ff89ff9eff74ffffb05e6bd5459bffffffffbc5367ffffff4867ff6dff58ff38ffff894bffffffa5ffa76dd5ffadffabffbaffff67ff705effff5852ffff6bb545ff63ffffffff8b89ff824fff85ffffff74ffb0ff808c62ff4affffffff536b67ff4fff5264ffffff828e5effffff4fff8cff8e1bff26ff41ff40ff71ff39ff5258ffffffaf896dffffffffff9e80528cff4cff5eff82ff89ffff6b67ffffff5d89b9ffffffffff67a56b8c4fffffffff6b298c6dffffffffff254dff4f388cff8258ffffff428c53ffa6ff70ffffffffff4b52ff6bff4faf8bff83ff79ff67ff82ffffffff4f8c6b58ffff8b53ffff8270ff46ffa3ffff4f7dff5ebaff643c99ffffff675eff4fffffa3ff8eff87ff64ff89ff3945ffff62ff87ff6b53ffffffffa36b8eff87ff85ff8046ffffff87ff393cffc4ff4558ffff89ffa771ffffffa5a7ff87ffff9967ff1eff48ffff8e70ffc440ffffff8e53ff85b3ffffa7ff8752ffffff67879effffffff6bff673c4bff79ff4f25ffffffa56bff87ffffff6bff4ba7ff9eff89ff8745ff52ff2fffb3ff824cffffffff5885ff8effa3ff9e6babffff4f41ffffffff894f8eff998395ffff67ff45ffffffff8eff40ff896245ff46ff636bff71ff5dffff4570ffffffffffa7a3ff67456bff34ff3995ffffffff458e70ff6b58ffffffff6bff67458eadffffffffa6ff38ff2bff4032ff95ff4a6bff70ffff893c4cffffffffb9ff8cff6da76bff83ff63ff87ffacff82ff74ff1aff4cff3c53ffff3cff82ffffffffff4c6dc532ffb6ff95ff3dff44ff1cff5dff79ff7480ff71ff70ff5852ffffffff536bba85ffffff956bff8effa3ff70ff7dffff7db0ffc1ff38ffc4ffacabffffff8e67ff32ff40ffffff6ba3ff67ffa7ff50ffadff7dffa1bcff53ff74ff6aff4c489affffff80ff30ff4fff58ff40ff4bff828bff53ffb9ffa6ff46ff5effa3ff7dffffffffb0ff58b2ffbe8cffffff6d8cff9eff40ffc7ff74ffa7ffa6ffffff6bff808bffa3baff2bff4689ffad3c47ffffff6bff3858ffb8ff50ffb0ff62ff64ff4cff9aff7dff53ffff8b70ffffff71a6ffffff628bff29ffa7ffc5ff58ffd8ffff749effffa682ffff6bff3b42ffff4fad8cff46ff4cffff7995ffffffff3d62ff58ff29ffb0ffffb06bffc5ff74ff32ffffff58a75eff9effffa3ff9e538cff50ff95d5ff7d459bffffffffc780ff89ff64ff859affffff42ff4b52ffffff4fff588982ffb0ff34ff4cff95ff53ff85ff70b8ffff52ff89ff58ff85acffffffff52ff89ffb09e80ffacff95ff53ffc4ff82ba97ffffffff478bff6799ff9affff308eff4fff3fffff8b71ff58ffc1ff85ff705565ffffffffafff87973dff48ff9bff53ff74ff83ff41ff5dff76ff70ff73ffadff9dff6dff45ffffffff80ff224dff6263ffffffff8097ffafff4cff9d63ff73ff4aff50ff89ff1cff6dffffbcff9e70ff38ff43ff6bffffffb09e5effff5d4883ffff63ff8bff9effffb0ff6d45ffb3ff22ff5dff4cffbbff9765ff5c8effffffffff9787445dff9eff5eff64ff40ffffffff4765ff978bbaff9dff73ffbbffbcffff6545ff48ffffff87458eff4cffff8bff74c0ffffffff7d975dff65ff45ff8eff74ff5cffbaff6dffbc4f82ffffff5dff6b83ff65ffffff457382ff8595ffffffff80ff97ff6563ff5eff5cff4aff768effffffff71ff89b897ff9582ffff95adffffffbc9ebfffffff768eff82afffff89ff8047abffffff6bffadff80ff458eff8579aaffffffffff4f93ffa762ffffffff9aa762ff64a5ff428cffffffffffa3ff93ff87628c6d4dffff5e48ff70ffffffffff93ffa782ff6d67ff6bffffff6d93ff95ff87ffffff93ff876da7ffff6dbcffff6d46ffca29ffc5ffd245ff995cffffffff87ff8245ff4dcc5dffffff87ff488cff93ff47ff6bff46ff704affff628bffffffffff63a38999ff85ff4fff5eff7dffffff4aff7d5dff5eff62ffff6b99ff82ffffffffbf874da6ffffffffa363ff734dff6bff5effff5e7dffaaff95ff70ba3cffffffffad8593ffa1ff9eff80ff62ff6dffa5ffffffff24ff38855cffffffff794062ff5cff5e4dffc9ff47ff53ff82a7ff7dffff62ff5d89ffffff5da7ff623b45ffffff9385ffffffff5373ff6b4fff47ff1cffff536314ff41ffffffffff93535eff63ff804722ffffb2ffa73fffcaffffa37dffffffffb56b858742ffffffff4fff45875dffffffff63ff5da37dff45ff62ffca89ff53b8ffffffff45ff2f8ca7ffbfff99ffb8ffbbffcaff89ff7da974ffffffff8287ff6785ff45ffffff6bff5d45ff30ffbaff85ff63ff53ff64ff82ff678cffc5ff7dffffffff455d4d8bffff87ffffffff7dff87ff466b67ff63ffffffffa1cdff7d6bff87ff705eff388bffffffff6bffa3455e8cffffff87a3b99effffff9e8bff4dff704affffff9e6bffa3bcffffffff45ff74ff3dff5340ff3462ff36ff4a6dffff45ff6dff67ff8bffcdff33ff5dff64ff9aff31ffffff67ff4f62ff64ff5d2fffffff4fa3ff8b20ffffffff6d63a3ff8bff64ff40ffbcff5dff454dffff67ff8b39ffc589ffff53ff67ff47ff40ff8b4865ffff89ff67ffffff6770ff4dff4fff418bff3fffff70ff41a7ff95ff4871ffffffff428070ff4dffa7ffffffffffb553ff4d8785ff7dffb9ff89ff6dff9e5dff5effffff63ff4daaffbeff95ff89ff7dffffffffa7644dff67ff70ff63ff733cffa6ffa5ffb9baff5cff4897ffffffff6bff4aff67beff828bff93ff97ffff5ea3ffffff658b70ff63ff5cff8cffffffffffffa1855eff8053ff4dff62ff8974ff8bffffffff8b5eff676bff4d65ffffffff5e74ffa16bff4dadffffff41ff8753ff8b70ffa6ffffffff425eff708bff93ff97ff4dff63ff73ff89ffff89a5ffb9ffff89ff9582ffffff8b65adffff638cbaffffff4dff808b643cb3ffff5dffffffffffff3ca75eff5dff41ff4fff1285ff806bff73ff22ff7dffd245ff62ffffff6bbaffffffffa7ff628c6bff5d45ffbdff38ff39ffadff9579ffb3ff8bffff9effffffffffffffff4aaaa7ffa19effc5ff8947ff4f8bbaff7462ffbcff22ffff8764ffc4ff7dffffff8b455d65ffffff4589ffffffff6bff35ff898b62ff64ff79baffa9ffff45ff79c4b8ffffffffff2eaaa7ff4fffa1ff384b71ffff30ff38ffffffffff4f4b388bff7dff5dff8c3cff3bffb3ffc463ffffffffffffff2e4bba85ff5e65ff7d3cff6dff7197ffffffffff4f3c8b65ff74ff79ff5dff95ffffff5d4fff47ff7145ffffff5d74ff97b9ffff41ff45ff40ff48ff99ff79ffbc8cffffff4765b3ffffffff65405dff80874252ffffff5280ffffff5379ff8b62ff46ffffffffff5265a3625eff71ffff744fffff5ea6ffffffffa6626dffadffa5ff82ff73ffb6ffaaffb8ffcaff7dff8bff89ffff7980ffffff79ff8b62ff80ff85ff74ffffff74ff8b62ff855effffff6dff746b5cffff5c2fd5ff71459bffffff85a7ffa6ffa3ffffffa3ffa6ff9362ffb2ffb9ff82ff87ff70ff52ff643cff22ff38ffffffa667ff62ffbaff52ff70ff80ff8545ffffffffff998cff933c6bff67ff48ff825effff70ff4dffd55dffffffa7ffb9452bffffffff4a6dff5da7ffff5d52ff2bff70ff32ff3bff48ff22ffb3ffa3ff95ff6b74ff89ffffff4553ff47ffffff99ff473cff9aff4aff4f6bff2bffc5ffffff4da389ffffffff53a76ba1ffffff3c6b46ffffff6ba720ffffffffffff47b5a3458752ffff89b6ffff3cff53b3ffffffffffa78cff876bff523c25ffffffffffb547a3ff538748ff7065ffffffffffff2e366bbaff45ff5d8cffffffffb24d87ffbaff70ff41ff9eff67ffff4580ffff87ff8c4fffffff4587a7ff48658bffffffff8b70ff4867ff4171ffffffff3c4db3ffb5ffa9ff20ff25ff48ff52ff89ff5d97ffffffff8bffce47ff4fffa765ff97ff53ffffffff8ba665ff93ff73ffff6dff6574ff29ffb8ff38ff85ff89ff71459b58ffff79ffffff4fffa765ff89ff5eff82ff71ff64ff678bffb9ffff657dffffa763ff74ffff9bff89ff79ff8b4555ffff6bff65ff7dffffffff4fff535eff7d65ff79ff4aff32ff55ff62ffd3ffa6ffa18bff67ffffffff658b52ff6bff67ff5cff9eff718cffffff8bff7d89ffcdff70ff95b8ffff6bff7058ffffaaff7d6dab98ffffffffffa78773a6ff70ff82ff53ff7dff55ff9dffff9e97ffffffffffb0a5a78effacff98ffffff529effffffff462eff529e45ff3bffbaff62ffffff9e674affffffff52389e32ffff87ff6725ffff67acffffffff53ff67a14582ffffffff8798ff996758ffffffba9e1a8bffffff52ffb087ff4b85ffffff87ff67a795ffffffadff998bff8eff85ff95ff70a6ffffff9987b9ffffffff328e6748ffffff8767ff3dff70ff5dff25ff85ffff8752ffb9ff9597ffffffff4a67a75565ffffff9765ff67ffffffffff4967ba34ffff6765ffb5ffc4ffc0ff0fff418eff74ffffa7ff97ffffffff658097ff74ff62ff85b0ff71ffad9affff65824cffffffff97ffb8cc9effffffff3b89bcff62ff70ffc09a6affffffffff80877393ff98ff49ff85ffffff5882ff98ffffff4d62baffa7ff5cff52ff4897ffffffffff529880ff878bffff89ff8797ffff9732ffff975dff4865ffffff458055ffffff70ff879e6affff97b947ffffffffff63ba5297ff74ffb0ffff63ff67ffb0ffffff8967ff8bff9765ff6bff5dff938eff28ff24ffc4ffff74ff9782ffffffffff8ebaff4c9eff8997ffc4ff74ff45ffac58ffffb0ff80a6ffffff653dff52ffb6ff32ffc4ffacff47ff74ff82ffffffffff639752ffbaffacffb0ff749effff678eff643cffff6745a1ffffffffb08bbaff74c0ffff74ff829dffffffb8cc6affffffffff4cff6397b080ffa1ff6bff45ffadffff89a7ff82ff4bff9dff74ff739aafffffffffffb097808eff9eff40ffc4ffacff98ff93ff74ffff8089ffffffa59847ffbcffffffff73ff638097ff53ff5cff64ff9dff95ffa1ff6bffadff74ff85aaffffffffb08e80ff9eafffffffff63708bff9571ffffffffbc4c97b9ffffb06aabffff5dff9eff89ffadffc0ffacff26ff74ffc6ff58ffbcff41ff80ff8bffffff85ff80ff679aff82ff454cffffffff933c8247ffffffff87939753ffffff80ffa793ff97b9ffffffbc678e43ffffffff8b8763ff67ff5cff5dffffff4a67ff4dffff9aff676bff5cffffffffff4a8b986552ffffffff6b3c99ff85ff74ff4dff522e30ffffff6b6558ffffffffff6b2e4067ff879dffffffffff6b85b0ff74a7ff8bff5843ff71ffffff458780ffffffff6b65ff9818ff809effff8bffa7ff87ff65ffbaff8047ffffa7ff74ff4353ffffff6b67ff93ff74ffafff9effff678eff71ffff8bff6780ff47abffffff98ff4562ff9eff63ffff5dc0ff5373ffffffffff474aff326765488cffffffff622f89ff8bff5dff85ff45ff67ffffffff3b6789ff8eff48ff4565ff71ffffff63b86affff65adffffff6567b9ffff8bff738cffff29ff673fffffff8bff5d98ff8cff4847ffffff7dff3cff3597ff74ff95ff93ffb9ff8cff9dff45ff67ff4880ffff67ff7387ffffff455c53ffff52ff4cffffffffa567ff878bff95ff45ffa6ffddff4165ffb9ff8eff6a6bffffffffff7dff3c9780ff8cff959effbcff48ffff6787ffff8b26ff64ff53ff6bffff678e43ffffff4793ff8bff95ffafff67ff8effffffff4c6380ff53ff67ff5cff1aff8597ffffff6b74ff653fffffff528b71ff6aab42ffffffffff9aa56bff87a7ff80ffffa7ff93ff95ff67ffff87adff62ffb8ff8eff8053ff4dffffffffffadbebaff8798ff8e8bffffffff5c678cff8bff93ff8eff80abffff9aff8eff87ff93ff80ff47ff824cffffffff80ffbcb0a1ffb9ffa7ff74ff9597ffffffff478cff9780ffa1ff9affadafffffffffffa5a785ff8b98ff95ff97ff8effadffffff745cff8053ffffff9798bdff4cffffff74ff97ff4d6240ff48ff8242ffffffffff978bff6b8598ff8eff80aaffffffafadff809d79ffffffff8b6585ff73ffadffa1ff99ff71ff28ffafffacff4dff6bffff529effffb882ffb9ff8cffa6ffffff6b6558ffff80ff7443ffff9a64ffffacff65ff52ff1aff9aff6bff64ff8279ffff62ff53ff65ff9eff55ff7dffff8b73ff43ff5cff71ffffff6485ff806bff42ffff6b2fffffffffff6287ff8b8579ff6affff85ff73a7ff55ffff6b39ff7dff71ffff9eff7965d5459bffffffffff807389ff879aff4dff52ff8bff8e7659ffffffff637d74ffb5ffff6bff74ffffffff62ff5d3c99ff45ffad839affffffff9dffa7ff626db0ffc0ff63ffbaffffffb09e6bffffff43b05effffffff63a5b04cffffff62ffb09effac49ffff9e70ffffff385d488effff63b8ffffff5dff629a79ffffffffba63ff8774ffb5ff7947ffffff745dffbaff5cffffff5c83ff6b9dff64ffff8348ff43ff9affffffff3ca799ffffffff6b3c62ff5d4dffb5ffff995cffffff6b628bff43ff85ffffff8eff45cca3ffffa3ffafff99ff38b9b08cffffffffff4fff3363ff7353ff22ff38ff99a7ff87ffffffff5eff5d9e3c6bffffffffff4f41ff5d3c6bff6285ffff493bff21ffffff6bff634dff5dffb5ffd5ff22ddffff5d52ffff5d7dffd2ffffffffa7536dff5dff73ff38ff22ffffffff876d62ff5d45ffff6ba5ff8b7998ffff6bff83ff5eff79ffff6b62ff52ff43ff2bff64ff38ff85ffffffffffff4d53796d62ff6445ff76ff6a9bffffffff7473ff6b5dff53ff79ffffffff834587ff4f62ffffffff87626b4c95ffffffff8e8363ff64ff79ff73ff49ff85ff95ff5eff82ff43ffffff9963ffffffffff535da763ff839eff73ffacff87ff79ffffff8eff5d63ff5eff9eff8244ffffff5dff99a73bffffffb95db5ffff532fffffb06affffffff83ffaf5d9effa7b6ffff534fff95ff64ff76ffffff9e63ff62ff64ff98ff31ff43ff76ff85ff95ba3c97ffffff4547ffffff5dff53ff877964ffffff4dff6b98ff30ff9dff5062ffffffff4d5dff643c97ffffffff4d626dff6b9bffffffff9862ff5d79ff6aff828bffffff49b0ff45ff4832ffff6b4c4affffff7dff8363ffffffffff7dffb5ffa79e5dff798345ff9bff9555ffffffffffff5e6b74ff8553a7ffafff82ff6dff64ff7dffffffffff8cb06b30ff52ffb5ffffffffffa76dff4d3098ff9e53ff70ffff6b7dffffffff82b58795ff4cffff53ff989affffff79ff52ff4c62ff5effffffffff6b53ff62a7ff7d98a3ff9aff64ba3cffffffffff70a7a398ff8eff52ffb5ffbb45ffffff9e3cff45ff52ffff6dff9e70ffffff8eb0a583ffffff6bff5247ff324affff5dffffff4d5dff41ff879eff79ff83ff4fffffb8ff70acffff5264ffffff87ffa7ff8c3c6bffa5ffffff52ff6b474a8bffffffffffff5e62b098ff8cff9affd4ff9eff95ff64ff4fff83ff52ffffff835245ffb2ffbccc9bffffff44ff4dff525dff79ff64ff4fffbaff8397ffffffff839eff745d48ff5565ffffff97ff7653ffffffff6376ffadb09aff52ff70ffb8ffffff62ff64ff745398ffffffa762ff9747ffffff7d6382ff85ffffff7485ff98ff458cffffffff9a856bffa3ff7dffafff9765ffffff9862ff768babffffff47ff8399ff9effff6240ff82ffa3ffffffff709e53ff83ff64ffffff5dff83ff796dff65ff70ffff798eff82ff6445bcff97ffffffaf8cff8eff70acffff9ac0ffff97ff73ff6bb8ffffffffff536bff6da7baff5dffffffff73ff87a745ff6b74ffffff87ff4853ffff45ff6bff5347ffb665ffffff4d65ff64ff39ff62ff5eff48ff6b4fffffffff4d3ca79798ffffff6b65ff97ffffff4fff79ff746bff73ff62ff70ff52ffffff654cff874dff97a7ff9eff83ff5dff7695ffffff6b5eff6443ffff45ff6dff65ff6bff979bffffffff5e4fbaffd8ffc4ff82ff649dffffff5d6dff6555ffff65ffffffc4a7ffffffffa365ffadff64baff38ff2279ffa998ffafffacff55ff39ff43ff9bff83ffd8ff4cffff52828bffffffff4f6585ffb2ffafff97ff47ff83ffa3ff76ff6dffffffa7ffbcff705398ff55ffffff70658bab58ffffff496bffffff6bff87ff4799ffcdffc0ff3fff70ff853cffc6ffffffb87345ffffffff49ff3c6b8cff7dff456affffffff5d8b70ff64ff45ff52ff87ffff70ff6bff4725ff4cffff6362ffb9ff8e65ffffffffffba856bff73a795ffff7476ffff74ff9eff459bffffff766343ffffffb963ffffff735dff62ff53ff95ff87ff8eff433cff2497ffff47ff6bff97ffff4765ff9bff3dff43ff64ff8b58ffff6548ffffff6bff958cff97ff7dff76ff8eff98abffffffff8b47ffa7ff873c79ffff97555991ffffffffff6bff5d8bbeffa5ffb99effffb876ffff8b8cffffff6b62ff76adffffffffff404162a785ffffff6d629bffffffff63973871ffffff6bff6d9bffb993ffffb84fffff67ff1aff95ff62ffffab47ff4bff32ff85ffffff8e63aaffff8ec1ffddffffffff768effaa638bffffff39ff8e6d6bffffff3967ffaaff4759ffffffffff63ac41ff8e35ff2e5effff76a7ffff4fff6dff6bff39ff89ff2effffff894f1aff32ffffff6b40ffc467ffff6d34ffff62b9ffa7ff74ffffff672e43ffff6346ff71c0ffffff8963ff6bffbeff59ff5eff0cff8effffaf67ff74ff97ffffaf6dff34b8ffffffff5943ff6267ff63ff6bff1c64ffffff67ffb0ff8b40ff50ff89ffacff71ff8e65ffffffffff4c62ff5e856bff71ff76ffffff62ff5e6bff768bffff6b46ffff6b59ffff6b93ff97ff8effffffff5e6bb064ffffff40634f3cbaffffff8b6bff9effb8ff3dff59ffffff4847ff4f71ff31ffbcff76ffff76ff5cff6bffffffff596bb09eff71ff9367ffffffffb89effffff4f35ff3f41ffbcff0d6bff71ffffff6baf93ffff62dd85ffffffff9e6bff4f8bff85ff67ffffff679eb8ffff6b9dffabffbbff745dffffff745dff71ffffffb889ff85ff7462ffffffff4b856b9effff6b67a7ffffff8362ff76ff67ff5dffffffffff32406b85a7ffff5d41ffff5d74ffff83ff414bffffff6bff9b9effc6ff8effddff4bff41ffbcff7dff8c93ffffffffffa7626b85ff9eff8eabffff8e65ffffffb5ffab6b64ffffff62a6716dffff6dff6bff5effffff7dffc05cff59ff6bff6467ffff4fff67ff5cffa7ff6bff6dff71ff235dffffffff5d672eff643b43ffffffff89ff8b714fff5dffd5ff39ffff9367ffff6da7ffff93c1ff85ff745545ffffffff6bff65ba62ff5dff6dffa7ff9bff95ff74ffc6ff99ff3cff76ffffffff85745dff5e48ffffffb9ff8b63ff4bff55ff8eff6bffff6b48ff6dff95b852ffffffff50ff3ca5ff65ff6dff55ff974fff95ff48ff5dff93ffffffa74fffbbb9ffffff76ff65ff858bff6dff71ff5dff43ffa7ffffffffff3d4d3c63ff5dffff7643ff32ff85ff65b0ff48ffffffaf76ff52b8ff25ffff6d5541ffc1ff9bff47ff6744ffffffffff6d6b4762ff5dff4fffffffff6b3cff6dff7462ffbcffffff59ff6bff672eff32ff46ff44ff65ff5eff8eff5cb0baffffffffa7ff4730ff626bff5dff67ffff9b9345ffff5dff67b9ffff74ff434879ffffff8563ffffff2e83ff6b40ff34ff50ffb9ffff62ff6bffffff62a7ff97b0ffe0ff34ffc0ffffff62a750ffffffffb8626bff83baff4fff763cffffff9e6dff43ff5eff79ff6545ffff6bff76ff9effffffffa7b89e5dffffffb85244ffffff9e6b50ff5effffff435d48ffffffff523c9e32ff5c8bffffffffb06376ff85ffbeffacffb8abffffff43ff8b3fff97ffffff5262ff43ff85ff6b3cff34ff455991ffffffffffb917ff306dff2dff59b0ffffffffffff9b9e4083ff936d45ff8bff74ffffffffff8ebf6dff91b0ffa7ff74ff50ffffffff6dff41b040ff46ff5e3cff4fffffffff93ffa785ff9d6dff5e45ff676bffffff796dff6bff5dff17ff41ff2fff45ffffffffa7ff97b04cff76ff4fffffff85a7ff4fff8b4540ff5e4dffffffffffffff798b344d2eff46ff5eff50b064ffffffad40ff5eff50ff59ffffffff4fff67421aff34ff83ff3dff7945ff6443ffffff67ffa79eff744853ffffffffff42ff99525dff6463ff6bffffffffff91a76b5eff3d50ffffffff629e6bff67ffffffffff9e854b6bff6dff91ff89a7ffff6babffbcff71ff5245a9ffff97ffffffff71ff5362ff63974dffffa7ff8b6bffff9732ffff8bff975eff5cffffffff79ffa5ffaa85ff1c30ff7dffb852ffb9ffffff978591ffff3046ffffffff52ff6d6bff67a7ffbcff9bff91ff89ff8b45ffffff5e6bffffff91ffa9ffb86bff63a7ff4bff71ffa6ff89ffbfff8bffffffff53ff794d85973cffff8bff71ffb8ff67ab98ffffffffad67bcffacff41ffff4d47ff64ffa7ffffff918bb8ffc0ffffffb993ff8b98ffffff6d83ddffff9579ffff65ff479bffffb825ffffffff47ff64abff9e6bff8eff76ff99ff6dff71ff5eff53ffffff65afff83ff53ff6dff97acffffff79ff6583bcffb9ffff52ffbcff5eff64ff6b93ffffff3883ff9755ff67ffffff1a67ff6bff52ff6443ffff64ffff65ff8bff6b40ff55ffddffb9ff43ff5e91ffffff9e8bff99ff67ffffffffa985ff9e6bbeffc1ffddff53ffffff9e6b91ffff9174ff76ff71ff55a7ffffffff8b52ff65ff8eff43acff64ff67ff6b8cffffffffffffffffc74791ff93ffa5ff59ff4fb585ff99a7ffab6bff67ff8b98ba5892ffff71ffffff3089ff8cff95ffb3ffff6a7dff9dff76ff1067ff41ff4dffaaff91ffffffff8067ff82ff4cff2dffff4cff42a6ff7dffa7ff55ffffa3ff8043ffff97ff98b8ff9dff8c89ff91ff76ffaf63ff85ffff63ffffffffff978063ff6799ff4cff7642ff79ffffff89494affff8071ff4bff3259ffffffffffff47803097ff8389ff8c2effffffff9780ff82ff98ff6affa3638bffffffff8559ff89ff8367ffffff8980ff8563ffffffff9983638bffffffcbff6d67ffc79dffffffff8b80832effff85ff994d6bffffffffff856bff67a779ff89ff46ffb3ff7dff71ff35ff7664ffff67ffa7ffff89a3ffff6764ffff676dffff67a5ffbbffffffffffb367ffaf89ff82ff4fff368b99ffffffa3899affffff679983ffff83ff6795ffff8bff71ff674affffff8bff419944ffffffff4aa76b9165ffffffffa78574ff97ff42ffffffffff4d65a38bff9582ffb9ffafff76ff835effffffff59ff659567ffaaff41ff83ff63ffff97bcffffff6776ff65ff7164ffffaab9ffff63ff674cffffff67a779ffff64ffbcff676b92ffff83ff73ff64ff92ff6bffffffff47ff83ff796d8cff95ffacff82ff8bffff6d91ff98a3ffabff9dffffffffff47ff4f92abffffff5c8cff92a7ffa3ff8bff44ffffa795ff4cffa6ffffffffff5ca7a592ccff9bffadff4aff5d6b85ff55ffffffff9a835dff5cffffff5d8bff93ff73a7ffb2ff4bff95ff4cff6471ffffffffff747d4fff4dff475dff71ff18ff5eff7376ffff6dff79ff64ffa5ffbaff7480ffffff3fff80ff5d6bff73ff4759ffff80ffffff47ff6b93ff5cff5eff98ff95ffff83ff5cff6ad5ffabff4cff80ffbaff64ff59ff398cff42ffffffa5a785ffb8ffffffa75cff59ff6bffa9ffffff43a73992ffff64ff4aff93ff828bffff95ff92ff39ff80ff709dffffffff35ff4a8cff80ff5eff9583ff82ff85ff8bffff5d92ffff95794467ffffff6b67ff47ff4fff83ffff825eff59ff80ffffff6b67ff8bffb8ffc5ff44ff83b6ffff8270ffafffffa7ff67ff83ffacff26ffafff74ff82ffbbffc5ff599affffff678cff9aff92abff6dffff8391ffff4f9b6545a0ffffffffff8532a1ff89afff8cffffff85ffc4baff48ff34ff41ff71ff55ffa9ffbdffdeffcc8bffb9ffff6d93ffffb9bcffffffbaffb0ff6b8cff85ffffffff6bbab0ff58ffc4ffac8bffffa5a7ffffa9c6ffffff588b39ffbcffff8bff89ff5eff52ff76b8ffffa56dffff93b9ffffffffffb8ffaf2e8bff6bff41cbff5e4847ffff4bffd0ff53ff32ff82ffffffb99effb0ff40ff80ffceff4bff58ff6dff9a3cffffff6d80ffa5ffb9ff5eff82ff8747ff48ff5d97ffffffffb08cff9a93ffffff9d6bff4592ffb9ff2bff82ffc0ffb8ffffffff8785b5ffa795ffffffff62c0adff9e73ffff9555ffffff80b09774ffffffffff92466bff5cff53ff73a7ffffff5285ff5397ffffffffb06292ffffffb08b8cff5dff67ffb9ff87ffafffb2ff9affffff2e8053ff47ffffffff4052ffadff6bffc4ffb892ffff978eff46ffff8e67ff9affff8b53ffff80b9ba3c79ffffffb9ff8cff9e92ff74ff82ffff52b2ffc4ffffff979276ffffff73ff6759ff55ff45ff6b8effffffffffaf768eff4792ff80ff82ffa18bffffffb992ffa5adffffffffffff808e3c73ff6b95ff9dffbcff97ffafff82ff8b79abffffffff4c8097ffffffffffffa762b06bffffb05cff5285ff8eff89ffff4771ffff7148ffff48ff79adffbc92ffffffffb0ff804cff74979effff9782ffffffffffb0baff79c1ffad8bbdffffffff5cffb89785ff9eff82ffadff48ff45ff8795ffffffff6dffb897afffb6ffbdff95ffa1ffadffc4ff74ff79ff82abaaffffffaf8eff97ff93ffff8eff95ff9effadffafffc7ffff558cffff1a43ffffb5b9ffce92ffffff4a8c53ffffffff76b0925effffffad95ff93ffb0ff6bff74ffb3ff47ffa1ffc4ff97ff8cff9effffffadb092ffffff9576ffff79ff76ff80adffc4ff67ff6dff97ff9effff9eb0ffb3ba3cffffa9ff9aff95ffffffb5ffafadffffff6dff6732ff76ffabff5eff4affbaff538effff5c8cb0ffff4358ffc6ffffff4fb5ff6d80ffffff5c6747ffff9eff4355ffff67ff5cff53ff43ff76ff62ff4dff4aff8939ffffffffa56732ff62ff53ffffff6b6738ff95ff55ffb9ff58ffffffff9e406b43ffffffff672e62ff6bff95ff3239ffffffff2e6bafffa530ffa99245ffffa1ff47ffffff6b92ffffffff6b9e92ff5dff7640ffffff6b4580ff53ff93ffffff9e455cb046ffffffac9effadff8cffb6ff53ffffffffb0388effacff53ffc4baffffff80ff4032ff5effacff76ffffff406b92ff53ffb6458bffffffffffff952245ff3cff5240ff80ffff76abffffff53804a8effffffff97ffabbc40ff3892aaffffff4aff939aff8eff89ff95ffacff9eff8bff92ffff40ff4aff2effc4ff2fffd0d5ff5eff464883ffffffff2e8b79ff9eff83ff74ff76ffacff5effa1ffffffffffb8527962ff34ff6dff44ff71ff76ff9792ffff83ff7453ffffffac93ff8cff83ff92ff8bff73ffb6ffffb0ff8bd0ffffff8393bcffff8cb2ffffff437458ff82ffb8ff89ffffff48bcff8bffacffffff926dff73ff8b39ffa7ffff8cb2ffff5344ff55ffb9ffffffad834fffb6ff82ffa1d5ff64ffabff3bff71459bffffffffffb03cff7940ff82ff8bff458cffffffffffff583285b8ffb0baff5dff62ffadffffffffff586b479e8bff5eff53ff76ffbcffb9ff4592ffffffff926bff38ff5d3cff452fffffadff58ffbaff53ffaaff4cffc6ffc0ff62ff76ffbcffffffaa92ff8eff62ff3845ffffff53ff5dff45ad9affffadffb0ffbaff8eff62ff58ff79ff5eb983ffff5cff92ffb0ffffffff857433ff73ff62ff79a7ff2fff9eff76ff8795ffffff8e83ff63ff7955ffffffffff62adffac9240ffb9ff9aff93ff76ffff4dff5c45ff55ff829bffff58ff53ff85ff95ffacffb8ffffb0ff85ff52ff58ffacff79ff47ff5eff763cff8297ffffff8ca7ffadff45ffffff8effb892ff9aff9576abffffff839eff38ff4cff2fff85ff924891ffffffff52589eff80ffffff39458effff9244ff74ffffffff58ff9e928ba1ffffff8bff6d9e53ffff5271ffffff7145ff929bffff529affffffffffff1a8b5892ff9a3c35ffffffff9580ff58ffba3c85ff55ffffff5dff809eff9affacff8597ffffff839267ffffffff323539ff6dff40ff894865ffff97ff74ffffff6bff91ff64ff5eff5dff1dffd2ffb9ff97ff39ff8079ff74ff6dff2bff67ff893cff55ffffff936dff5eff73ff91ffbaffffff4fffbaff5e73ff6da7ff55ff6245ffffff648bffffffffff4f8bff6d45ff3cff972eff36ff4a4dff46ff9aff67ffff67ff8b48ff35ff5565ffffff5e6bff65ff67ff73a5ffffff8bb8ff9aff89ffffff62b0ff65ff8b45ffcaffbc9bffffff9eff625effffff5eff65a7ff8bff6245ff80ff64ffffff79ff745ebaffff624faaffff2effffff30ff5ebaff2e6552ffffffb852ffffffffffb85891ff97ff34ff53ff6385ff71ffffff5e47ffffffad91ff97ff8b58ff4fff74ff533cffb9ff93baffffffffff4fff5e6b4785ff89ff65ff71ff5cff46ff3245ff48ffffffff48474555ffffff97a567ffff8bbf92ffffff658bff92ff62ff80ffffffffffbd71ff8c658b52ffcbff93ff5cff53ff74ffff799affff7967ff6bffff6b91ab98ffff74ffffff9780ff44ff76ff71ff67ff364bff28ffcdff55ffffffffff9785523098ffffffffa785749affffffffff5292938540ff64ffff97ff7495ffffff4cff76ff859734ffff4cff92b9ffff1fff985effffff749582ffffffffff6d52ff958597ff74ff76ffff4c80ffbbaaffffff76ff41ff6b92ff4c46ffffff52ff32ff9874ff97ffb9ff4c91ffffff5589ff4bff4c4aff65ffffff4b97ff95ff93ff67ffff93ff4b76ff91ff5eff9dff32ff4083ffff8579ffffff9b6dff76ff71ff67ff55ffff46ff71ff6dff2fff32ff674cff5eff44ffff9bff73ffffffff6ba7ff8032baffad74ffffffffff9b2e8cff9380ff92ffffff9dff806dffadff73ff8c5dffffffffbc9276ffadff22ff3967ffffff915dff808b83ffffff5dff808bff83ff6765ffffffffff67938380ffb8ff64ff5cffaaff65ab45a05f

private lemma ok0 : checkCert 0x200000000000000000000000000210004000001000000000000000000001 0x12000090412010c5049240040040000000000000000000 13681 10 code0 = true := by
  decide +kernel

private def code1 : ℕ := 0xffffffa9ff833dffffff95a2ff8dff74ff2939ffff83a5ff55ff71ffffffff575c3d6affffffffff617480ff7157ff7bff85ff533bffff7dff71ff6aff95ffffffff80a5ff95a283ffffffa2839fffff71ff838effffff95ff3a5f79ffff3d68ffffff79a2ffa9ff3bff3a5349ffffffff39bcff8548ffffffffff4e7da567ff87ff93ff9dff22ff76ff85ff7bff5dff713dff54ff52ffffff71ff5fff95ff8dff83486affff5cff58ff3a29ffffff9858ff5cff3aff5224ffffffffa583ff6aff79ff5867ffff8dff7957ff39ffff2e52ffff5753ffffffff53ff574858ff4974ffffffff795857ff52ff3d24cd41ffffffb35fff7dff80ff50ff85ffffa2ff9d53ffffa274ff76ffff9f7bffffffffb1a2838effffffa279ff83ffa5ff57ffffff57295cffffffa2b2b3ff55ffffa58dffff74ff5c24ffff508eff5395ffff79ff85ff95ff50ff92ff7b68ffff85ff50ff6aff3dff7dff7652ffff83ff8eff95ff39ffc5ff8bff85ff8dffff8d76ff634143ffff80ff2eff29ff7dff95ffff48ff7dff956affb8ff52ff3affff5379ff8eff55ff3dffffffff58ff8074ff50ff92a2ffffff4893ffa5aeff3affffa57dffffffff7448b2ffa535ffffb2ff535283ffffff5fff506a71ffffffff67a253ff3bff5fff744145ffffff8361ff53ff58ff27ff71ff63ffa5ff5cffffffa583ff713dffff63ff61ff4eff53ff76ff39ff68ff52ff6aff5c24ffffff79ff8795ff8391ffffffff509358ff8b8dffffff80ff61745fffffff833dff74ff76ff7157ffffffa5834944ffffffa283ff29ffffff834350ffff8388ffa9ff24ff1fff8cffffff6783ff8d7dffff87ff83ff9affbfff98ff57ffa9ffa5ff7bff713dffff43ff61ff95ff7dffffffa25f8dffb3ffbfffffff57873dff2cffffff639d49ffffff8791ff9f8374ffffff9148ff4953ffff93ff83ffa5ff7bff718effffffff48ff52bca2ff50ff4eff6affff8361ff95ffff9f74ffff8357ffffa23dff8d79ffffff5793ff83ff87ffffff572cff7dff886aff39ff27ffffff534974ffffffff9f52ff57bcff747941adffffffff43ff79956aff80ff92ffffff74ad8dffffff5fa9b3ffff933dffffff676aa5ffff6a8bff83ffffffffffff9d7d4393adff8363ffffff9395ff8355ffffff93ff833d8effffffff8b487498ffff6a719cffffffffffff63749abc43ffff50ff745cffa5ff39ff9dffffffff53ff748dff5580ff6a57ffff7b92ffffff9a43ff5cceffff29ff80bdffff55ff49ff6aff67bfffffffff50809aff8bff7b3dffff93ff8d76ffffff67ff9dbc7dffff83ff3dff50ff7652ffffffffff67ff3b3da2ff63ff5cff55ff24bc8effffffffffff744383ff79bc91ff8cffff8ca9ffffff79ff8dbc8effff6aff74ff53ff639dffff43ff3d7bffffff7bff7483ff53b5ff92ffffff9143ff7bff7dceadffffff633d71ffff43ff79ffffff4974ff6aff7d48ff58ffff7924ff63ff3dff8eff68ff55ff71acffffff7457ff79ff53ff8d95ffffff5f8dffffff766aff8dff8bff6743ffb1ff83ffffff9d43ff80ff6763ffffff938055ffffff507d8effff6a71ff6d9cffffff53ff49ff3d74ff71ff95ff27ffbdffbbff7bff36ff55ff24ff9c98ffffffffff507953ff5fff95ff8eff44ff58ff36ff3aff3d7bff7dffffff9183ff58ff52ffbaff20ff8eadffff7424ffffff7b3d68ffff6a9cffffff5079ff7480ffffff5f6a71ffff80ff7b9845ffffffff8b498dff67ff6dff7bffffbc6affacffff67ff8079ffff8d5341a7ffffff6a79ff85ffffff4455ff85bbff2bff9cffff52ff53ff55ff63ff3dff85ff3bff50a2ffffffff6a3b48ff5291ffffff57ff5379ff91ff3bffffff559f851fffff988bffff5722ffffffffff8da78bff9fff558effadff79ff6affffff8ba7ff95ff3bff7da2ffff7d2fffff8dffa236ff8543ffffff9fffa78bff91ff6aff7145ffffffff91ff8553ff5f48ae65ffff61ffffffff4379ff61ff55ff652480ffff8b76ffffa77bff71ff8effff57ff98ff6148ffff615dffffff65b1ffaeff5fff6dffb5ffc6ff92ff79ff8d9cffff715cffffffff4355ff6148ff4eff3dffffffff3d5848ff61ff80a2ffffff79a241ffffffa2ff804324ff5cffffa78d74ffffff58ff7483ff71ff7b49ffffff85ff6779ff95ff1aff9cffffff8bff43ff1fff65ff677bff63ff71ff5fff61ff57486affffff7b74ff3dff87ff8dff93ffd5ff68ffb5ff92ff85ffff5071ff55ff79ffff8053a9ffffffff7bff93486aff8dffffff7d6aff6563ffffa783ffffffffb1bc489affffff439180ffffff6793ff919cffff6a24ffff9153ff87ffffffffffff5d93435f91ff57ff76ffacff7bffb5ff9fff49ff8774ffffff5750ff8dffa279ffffff7d6aff3dff71a9ff8effffff6a67ff3aff7941adffff57ff87ff8dff8bff67ff7bff92ff83ffff74ff7bffad91ff53ffffffff4391ff8b5765ffffffff8d4374ff655fb3a4ffffffffff9dffacff5f43ff6d5874ff6aff3dff55ff2cff68ffffff556aff74ff68ff885cffffffff4574ff4e5fff63ff5561ffff5fb8ffffff8763ff5fffffff43ffa7bc5352ffffff5580ff3dff7bff5298ffff6aff3db3ffffff488dffbfffffffff449d803dff2cff5effb6ff55ff95ff52ff92ff83ff6aff7157ffffffffffffff435f357952a2ffb1ff95ff87ff5765ffffffff5f856aff80ff71ff76a4ffffffffff5398488bff6dff54ff52ff6affffff5f48ffa971ff3bff80ffffff5f7661ffffff525fff9fadffb6ff799cffffff8880ff53ff79ff83ffc0ff85ff7bffffff8b8363ffff80ffadb3ffff85ff5765ff71ffff719cffffb88dffffff3d5798509bffffa2ffffffff93ffa25f7bff61ff8592ff9aff9dff57ffffff7bff805fff63ff55ff68ff9dff5cff27ff57ff76ff799bffffffffffffb393b2809bff929cffffff5fff799bff8365ffffff80ff5dff675fff7bff92ff9dff52ff41ffffff557bff6783ffff9b65ffa2ffff7b5cffff76aca7ffffff80ff48ff2974ff2cffffffff80a2ff6a93ff5c83ffff8bff859bffffffff4374ff6a5fff57ffa7ff67ff838dff65a4ffffff9cff799bff80ff83ffffaca2ffffff9fff6183ff5f45ffff93ffacbfffffff88ff799b9dffffffffb69c50ff6aff7bffc0ff92ffacff87ffcba7ffffff9b5765ffffffffff4157ff4858ff615fffff8327ffff83c2ffc9ffff437bffcbffff435cff54ffff839fffff4387ff2cff6574ffffff43ff6174ff79ffffffa2ff6191ff67ff6aff79ffb383ff65a4adffffffffffa4749b80ff76ff85ff67ffff79ff74ccffb3ff8dffff74ff79ff8da7ff6595ffffffff83a58dff5cffa2ffa9ff63ffb1ffffff63ff8dff83bca7ffa4ffff509cffcc8eafffffffffffff8e8d43ff493d67ffffff2943ffffff809fffffffb387ffd0ff8067ff68ff91ff8bff5effafa2ff2cff57ffffffffbc578dff5cff8cff87ffcc8effffff2943ae83ffff6a71ffffffff5c8343ff7bff8cff52ff80ff61ff3545ffffff67a279ffff74ffffff74ff5887ff93ff63ff7dff9fff67adff3bff45ffb8ff71ff80ffb353ffffff6d53ff8dff6aff34ffffffffff9c80b6ffb2ff8c8dff63ff6a57ffff83ff7d52ffffff8d57ff52ff53ff7bbfffff7b71ffffff747dff58ff79acffff83ff8cff8045ffffff50ff6d8dff71ff638effffff7487ffacff8c5cffffff43ff57ff8dff793d68a7ffffff7453ffff58ff53ff74ff3bff6387ffb3ff7bffafffffff9dff8d58ff83ff4eff6dffffffff74ff5058ff6d3b3dffafff68ff2cff5eff52ff5cff6aff71579bffff52ffffff83ffa78dff9bff6a57ff7bff18ff71ff5effbfff5dffffff43ff3ba29fffffffff355253ff4345ffaeffb865ffffffff88ff8d67ff836aff79ffb5ffff74ffb5ff35ffb3ff2cff6857ffffff7457afffffb8ff79d5ffffff5774ff79a7ffff8d53ff6595ffffff6150ff57ffffffffff5374ff6dff58a757ff618dffbdffff7da9ffff93ff6ab9ffffff57619bffff5771ffffffff6a57c0acffffff8d43ff9bff71ff5363ffff8d8effffffff3a506aff74ffc2ffacffba5cffffbaff7968ffffff7d6ab8ffff6affbfff8e65ffffffff8d5774ff65ff6a95a4ffffffff49ff4e5374ff65ffffffff29ff653b579bff71ffff74ff65a5ffff4845ff5dff95ffff497bff6798a3ffffffff6a67ff537bff63ff39ffa5ffffffffffa7767449ff6aff9bff3aff5e57ffff88ff8dff95ff7bff83ffff7b6aff53ff9b5cffff49ff53ff5cff5791ffffff74ff8d53ff57ffff3565ff27ff79ffff6795ffffff3557ff5c9bffff5388ffffff5774ffa283ffffff53989cffffff39539dffff83ff5393ff3bffff9845ff2255ffffffff5548ff5083ff57ffffffff74805795ffff6745ffff5c39ff65afffffffa357ffffffff8335ff49ff7953ffaf7bff85ff8752ffffffff8352ff48ffb87bff76ffff5cff48a4ffffff525045ffffff50ff88767dffff8cff7dff8349ffffff525368ffffff539b85ffffffff638cff9b53ff7dff83ff5ca36dffffffff8dff8348ff53ff92ff9fffccffa4ffa9ffacff3167ffffff53507bffc5ffffff8d5376ffffff67ff9f5385ffff5cff5045ffffff9f535dffa2ffffff48ffa753ff5768ffff63ff5380ff5effffff6aff88ff685cff9dff7949ffffff5cff8d67ff53ff7bffffb280ffff80afffb3ff76ff5dff9bff83ffa2ff68ff5e95ffffff885c55ffb8ffffffffa23583ff3dff57ff8dffa7ffff832fffff50a5ffff5076ff31ff39ffff8d85ffffffa3ff7935ff39ff85ff7dff769552ffff48ff57ff3bffa36543ffffffff83ff676dff7b53ff65ffffff7d43ff6d57ffffffffff67a3ff9fb288ff71ff7bff20ff98ff305cffffff39ff7d48ff9854ffffff83ff80ffb8ffb5a2ffbaff9cff30ff3a50ffffffffbc48ff5080ff88ffacaf8effff67ff52ffffffff9543ff45ff8367ff5dff8550ffff79ff57ff74ff2fff83ffb844ffffffff833544496142ffff7dff80ff83ff5dff85ffffff6a76ff85ff809dff7bff8dffffffffa58dff9f80ff5dff7b8effffff5fffbf7bff83ff7dff76ffffff8083ff79ff8d8eff85ff3bffffff83ff5f48ff8061a2ffffff7b74ff6aff88ff8dff3dff85ff7d5cffffffff486a5fff53ff7bffff7b5cff57ff8d95ffff92ff8bff5cff57ffcd71ffffffff436563ff6affa4ff79ff83ffff80ff838dffffffff5c8774b5ff85ffffa295ff71ffffff5c437bffffffa283ff7d6da3ffff87ff5fffffffff874974ff3dff71ff65b1ffcdff7b98ffffffff798eff8d80ff92ffff7b95ffffff8dff80577dffff6aff745cffffff80ff7dbcffacff95a3ffffff8d49ff3d71ffffff748b98a7ffff57ff80ff83ff7bff85ff5fff6d9baaffffffffffad509367ffffffff9a67ff76ffb8486affbfffc0ffffffad9da9ffffffff87ad95acffffb385ffff5771ffffff71579bffffff749bff95ff8dff71ff83ff93a3ffffffff57ff767dff6aff74ff9b48ff50ff85ff7163ffffff796affffffffff316aff6343ff6dff85ff76ff5d50ff5448ffbfff45ff49ff34ffff5744ff7142ffffffffffc0a3579bffb1ffc5ffa9b9ffffffff8395ff8cff92ffadff0aff9bff28ff2fffc561a2ffffffff958550ff74ff76ff2fffadffb3ffbcffffffff578d48ffffffff6383bcffac88ffa393ff54ffa2afffffffff4367ff63c8ffffffff8d7d58ff6aff49ffb3ffb2ffbcff79ff74ff6dffff8ba3ff1f57ffa2ff71a7ffffffffff833dff574835ff43ff3bff63ffc5ff24ff6aff79ff7455ffffff7157ff6368ffffffffff3d6ac848ff68ffa9ff9bff71ffbfffa37bffffff8d76ff7165ffffffff6d8dff8867ff63ff55ffffffff41a776ff67ff71ffffffff6388a342ffff3d2457ffff956198ffffffff57488dff49ffffff58ff71ff4957ff43a5ff79ff45ffacff6dffffffff584350a2ffff67ff71a9ffff71b5ffc5ffffff506763ff7bffffff8343ff67ff6354ffffff576555ffff63ff50ffa4ff95afffffffffa3ff83678dff63618effffffffff8d44ff655776ff85ff71ffff987bffff579baaa6ffff8dffffffff48a2ff92ff7935ff74ff8d61ff2cffa7ffffff8074ff48ff30ffa9ff63ff3aff6aff92ffb3ff8dffc8ff2cff5793ffffffffb3854eff3aff7b34ffff4352ffff9bff83ffb3ffffffb3ff7461ff20a2ff2cffbcff30ff34ff5244ffffffff923b5fff43ff35ff8dff74ff9bff7b5cffff83ffff9fff9dff92ff9bffa5ff49ff3a5fffbaff79ffb888ffffff808dff88ffff80ffa2ff5cff7bff52ff8883ffb8ffbaa3ffff35ff3bffffff938dff32ff3b43ff2cffffffa261ff4845ff572effffff8057ff7bffffffffa2ff8da367ff7bff63ffffffc06180ffff588bff39ff888350ffffffffa367a2ff93ff7bffffa2ff7b9fffffff933bb5ffc5ffffff9f4321ffff4449ff2eff52cdffffffffff8d48803bffff50a2ffc8ff87ff2bff45ff8865ffffff74a2ffb8ff8bff92ffffffffff6d9b5729ff65ff839fffff5752ffff61ff9dffa393ffffa3a4ffff87317dffffffffff8349ff79ff4361a2ffffffffc09bff8361ff939affffffff93ad9aa4ffffff9a57a7ffff342cffffff9a5755ff76ff7bffffff79ff8dff3243ff3aff3b48ff65ffffb3ff50ff7bff855cffffffffa49a61ffa7ff93ff54ffc4ffb3ffff5f76ffccafffffff8361ff5791ffffff8dff93ff3557ff45ff49ff79ff7bff65ff83a3ffffffff79435fff83ff575295ffffff485fffffffffffffff8d93bc80ffb8ff8c5fa235ffbdff39ff8bff7dffa3ffa9ffffff7d88ff7b5cffffffffff6783ffa7a2bcff95ff88ffb850ffffffa7bc55ffffffbcff49ff58a2ffb5ff8dffffff637b1affff589fff30ffff63ff7b55ff34ff76ffff8da3ffffb58cff5cffa9ff7da48effffff83ffa2ff93ff34ff85ff63ff8e50ffff8e65ffffff58ff8e57ff55ffc5ff93ff39ff45ffb3ff633aff7bffffffff557b8e48ffffffa7ff9bff83876da6ffffff83ff8cff92ff88ff85ff7bff95ffc5ffa2ff44c0ffff95c8ffffffff324eff885fff5052ff58ff80ffffff5c35ff50ff39ffa9ff63ff7d8effffff6367ff7ba6ffffffffff4880ffd0ff92a2ff88ffa9ff635f93ffffff8593ff43ff5cff528d41ffffff4363ffffff83b35fff61ff52ff9fff39ffffffa78dffb365ffff8044ffff8dff63b8ffffff43b3afffffff8d80ff83ff9fa4ffffb3b5ffffff63b392ffffffff5257ff5f9395ffff5fff766aff91ffffffff8d7dffb3ff92ff95ff6a67ff8050ffffffffa757a3ff76ff93ff549bffffffff933580ff63ff67559cffffff41ff447dffffffa3ff8eff6163ff9f80ff85ffff6392ffffffb8ffa28795ffffffffad8057ff5f9bffffffff5f8effa791ffa2ff79ffa3ff9b83ffffff3aff885f5caa4cffffff93ff6a83ff74ffffff61ff577495ffff5fff5592ff9dffffff7483ff955cff85ffff3d71ffffffbaffb193ff71ff5f67ffffffffff4855a2ff91ffb1ff49ff8bff88ff6dff9cffff80ccffc5ff71ffffff57ff449335ffffffa2675dff2783b3ffffffff74a283ff7badffffff67ff5783ffffffff495744ff5c74ffdaff8bff3affffffffff5593ff573dff6a83b3ffffff8dff8357ff5cff7163ffff71bda7ffffff7457ff5cff5dff22ff43ff3bffafff45ff61ffadffff67ff43ff5dff76ff7b95ff9dffa9ff68ff8bff8542ffffff5742ff49ff3d98ffff712effffffff9183ff3543ff41ffffff7435ffcfffff958dffffff7b4341ffc5ff635cffff8dff7498ff6dff2effa9ff5fffffff41437954ffffffff637b83ff71ff6aff6dffffff83395f52ffff67ff5cff61ffffffff6a83b3ff74ff76ff7157ffffffb36754ffffff5c83ff7127ffffff578352ffffff888345ffff7498ffffff8d43ff676da3ffffff5fa7ff95ff57ffffff63ff5f48ff5798ffffff5257a3ffff5fbdff45ffff5f88ff36ff3a65ffffffffff95ff80a2435fff5cff74ffff48ff5c7bffffffff835fbc3affffffa2ff85432effffff5f48ff5c41ffff5fccffffffff61ff957443ff63a3ffb8ffffffff43ff5f83ff95ff74a2ff8dff55ff5cff639affffffff35805f54ffffffff61a2ff5c35ff48ffc0ffcdff5467ffffa3ff93ff61ffff8074ffffffff9f495c2cffffbcff9335ffff49c0ffff9555ff22ffffffa28054ff52b3ffff7bff41ff35ff43ff743dffffff8074ff8dff79a9ff65ffff5fff67574cffffffffffb59383ff65b3ffa5ffff67ff5798ffff7bff95ff57afffffff574474ffff712effffffff8d4393ff4954ffff676dffff83ff49ff7661ffa9ff4ca6a0ffffffffff67297d6aff8eff98ff79ff63ff71ffffffffffff21ff6a293bff3948ff6174ff79ff8e5fffff3dff79ff63ff8eff57ff6aff7141ffffffffff503d4192ff8cff98ff88ff5fff79ff9552ffffff7d67ff5fffffff5f54ff48ff5063ff92ff79ff5dff71ff58ff559cffffffffff4e93a274ff88ff55ffff7443ff24ffff7952ffffff4248ff43ff50ff39ff3bff88ff55ff9592ff7dffffff4274ff55ff799cff7153ffffffff39ff3b485fff53ff6dff45ff43ffc9ff3dff79ff7dffffff718bcdff85ffffffff6aff79875f91ffff6aff74afffffffff5d7487ff7bff7195ffffffff74bf63ff6aff95ff7dff71a7ffffff486aff71a6aaffffff3a6aff63ff79ffffff4eff6174ffaa5fffff4eff7941ffff6aff413dff554cffff79ff50ffffffff8592ff8829ff79ff3aff4248ffb2ff55ff7dffffff79ff765061ffffff7953ff5052ffff7d57ffffff45ff427498ffff4271ffffff7d8bff95ff92ff88ff6affa5ff55ff71ff799cffffff7150ff98ff53bdffff5f39ffff3baaff6dffff3bff713dffffff3d58ff76ff71ff79a69b4fffffff83ff4979ffffffffff67437d6aff885cffffffff2e3aff5883ff8850ffffffff7b5f79ff7d68ffffffffff5d437bff7dff58bcffacff5f44ffffff2eff4e48ff5241ffff52cdffffffa2ff435dff88ffa5ff6dff8dff76ff7bffffffff61ff938367ff7b3dffacb3ffffffffff8bc0ffcd83ff8c6aff24ff68ff79ff58a4ffff5cff5fff52ff61ff35ffa2ffc5ff63ff43afffff7bff8bff6affb385ffffffff48a4ff88c8ff8cff24ffafffffffffffff8d67504361ff497995ffff8bff67ff5fff52ff6371ffff44ffffffff637b8eff61ff8883ffb3ffacffffffffff5d5f886a95ffffff5f6a71ffffffff7b5f7985ffff6aa4ffa9aaffffffffffa2795fff83ff7b439bffffffffa3ff8d677dff71ff7b98ffff67ff50ff8eff5fffadff2fff2cffaaff49ff39ff5253ffffffffffffb2839f6dff67ff7d53ff50ff2cff32ffffffffff9f8cff8388533affffa3ff8876ffffff9f539bffffff4350afffffffffff8d8853ff5043ffa595ffff67ff4361ffffff67533bffff8d98ffffffffff9b9f6d8830ffffffff3a8350ff88ff76ff30ff98ff8dff3d52ffffff8bff6783ff8d71ffffffffff9f486dff52ff87536842ffff88ff43ff8dff98ffffffff395385ffffff8c8dff7dff8843ffffffa2ff954391ffff5879ff9bffffff2f43ff45ff7dff8742ff3d52ffa4ffff766affffffff4325ff7d244465ffffffff7967ff6aff6341ffffff4250ff41ff6a43ff9bffffff8d95ff83ffffadff95afff88ffc5ff2fff98ff19ff9b61ffff50ffffffff50ff7943ff5867ff6361ffa3ff54ff19ff68ff27ff7b44ffffff76ff5443ff48aaffffffff43584865ffff67ff6371a6ffffffff212c4effffffb183ff79ffff83ffa7ff9dc8ffafff2effa2ff65ffffffff8c52ff437b8effff7bff65cdffff83aaff7dffff8ea6c0ffffff61ff6d67ff7bff52ff9bff43ff2e50ffffff935fff67ff7dff50ffc8ff76ff5cff8e88ffffffff7b5f79ff8eff88ff67baffffffffffaa7985ff765fff67ff7dff83ffa7ffccff50ffffff5cc0ff61ff48ff67ff7da4ffffffffff853543ff455fff49ff3b4eff3995ffffff5fff8895914cffffffff3583ff6753ff4cff27ff3dff44ff58ff79ffff83ff2743ff68ff2fffffffff8853ff839fffbfffafff63ff2fffb1ff71ff3b6555ffffff67a2ffb1ff93ffcdff79ff61ff88ffffff67a3ff93ff7bff88ff91b3ffff5fc5ffffffff93ffa2b383ff8dff7995ff9dffff8d98ffffff354eff223dffffffffff98855fff435265ffffff655fff83ff63ff67ff3d71ffff7bff43ff61ff95ff6aff71ff98ff42ff2eff4cff65a6ffff8da9a0ffffffffff7dff766aff79ff53ff7bff8eff63ff4cff4effa543ff4829ffbfff58ff8bff3dff52ffffff538832ffffff9b795fffffff5fff95522cffffff886aff55baffffff527bff5fb5ffffffff9b53ff41798cffa0ffffff9b3d98ffffff5f8b714f40ffffff5e7bff5fff6aff74ff91ff3affffffffff883aff49675d5cff79ffbaffffffff63ffa98749ff91ff7957ffffb3ff8cff93ff98ffffff9d8cff9885ff8dff57ffa7ff76ff71ff7d52ffffffff575f93ff8761ffffff80a5ffffffffb361ff5e80ff7bff54ff5cff22a0ff87ff52ff71ff67ffff79ffa08883ffffff859fffffffacadff3dff7d93ffa5ffa7ff7bffffb35cff57ffff83ff3dff85ff8752ffffff7b8391ffffff3b88ff91ff49ff22ff68ffff2effa0ff49ff91ff8054ff27ffb8ff535dffffffa29f65ffffff9174ff8876ffffffffa293ffa7ff6780ffcdff79ff53ff50ff9dff7dff92ffff548cffb9ffffff8c4888ffffffffa783a0ff885cff52ffb88d43ffffff8cff745cff68ffa0ff80ffffff6a8c57ffffffff488cacff9388ffffffff8c885c24ffffff8dff6543ff7bff85ff7d5effffffff938843ff79ff57ff71ffa5ffbab9ffffff7d87ff53ff7b2bffffff534332ffb8ffffff88ff8d43ffa7ffffff8dff4143ff7bffb8ffd08cff1852ffff8d61ffffff74ff43ff7d5cffffffffff365d5cff6743ff5eff7dff79a2ffa583ffffffff855265ff7498ffff7b45a3ffffffff6193ff8374ff5fffffffffff8dff9d937dff67ff80ff61adffffff9d7dff35ffa3ff65ff53ff6affa9ff9257ffffff5448ff9241ffcdffffff91938343ff71ff989cffffff61a3ff91ff5fffffffff63ff7d8057ff52ff53ffffffa78d65ff5f43ffffffa980c7ffffff487dff5f88ffffffa387acff85ff92ff71ffff41ff837bffff7bff7dff8318ff5dffffff437bff5dff61ffcaff855cffffffffff88ff61a3877dff92ff7b35ffffff5f9dff6198aaffffff87ff7b91ffffff6591ffac43ff8dffbfff13ff85ffffffff4885ff80614eff98ffffff429157ffffff438024ffff4971ffff4832ff53ffff92ff50ff49ff8dff30ff53ffb8ff80ff9867ffff87b9ffffff4374ff6a76ffff8dff74ff6affc0ff9fffbfff7dff87ff85ff24ff98ff7bff65ff61ffffff436a83ffff5c45ffff87b9ff71a3ffffff8dff93a3ff919ca4ffffffff875061ff6aff5cffffffffacff7652ff985fff28ffff8753ff5cff7bff652bffff9dffff88ff8d76ff2cffb6ff5357ff83ffffffff9d88ff8d57ffffff48ffd3acff7487ff79ffc9ffff6183ffff63b6ffff635cffff3153ffff527ba3ffffffffff445748ff80ff5061ff79ffffa353ff2cff6affb6ffa59cffffff6179ff9cff83ff8dff53a4ffaa9bffffff5dffa292ffffff9f80ff9cff5493ffacffffffffff5d938043ff67ffa5ff87ff74a7ff65ff52ffffff8074ffffff6148ff80ff765fff30ffa9ffa7ff93ff9cffff61ff8079ffff635cffffff8874a3ffb69bffff91ffff61a3ffff619cffffff61ff74a3b2ffff80ff6788ffffffffa2618027ffaaffa5ff5283ffffffff8da3ff9143ff74ff5dff2cff87ffffff615fffa3ffacff9bff35ff744eff57ffffff4374ff9c76a4afffffffff937952ff2eff61ff22ff6affff5cff52ff22ff6183ffffffff835cff52ff857bff49ff2eff22ff6142ffffffffff7983ff657bff76ff71ffaaff985224ffffffffb38393ff9dff5cffaaff98cdffffff63ff988587ffff83ff61a4ffffffff8c795253ff7dffffff61ff9379ff8dff7dffff35ff87ff8d83ffffff5d8da0ffff4991ff6543ffff7dff41ff0aff36ffa5ff49ffff9850ff65ffffa083ffcd88ffffffff795fff7b85ff76ff8dff63ffffff6179a4ffff8544ffb6ffbdff83ff28ffffff87ff834353ffaa9bffffff675fffa3ffff8dff76ff889bffa9ff87ffbfffa4ffa5af40ffff87ff83ff74ff63ffa5ff0affffff836aff41ff7bffa9ffffff79ff61b5a0ff30ff8dff3aff88ff9bffc5ff85ffa3ff6893ffff67ff74ff7b98ffffffa393ff76ff98ff87ff30ff8dffa9ff68ff40a4ffffff8361aaffffff836127ffff7b71ffffff878349ffffffffffff7d4348a7ff4487ff8dff7157ffffffff834393ffa2ffa0ffa7ff68ff57ff8dff40ffa5ff65ff54afa6ffffff87a3ff5fffffffff48ff5d43ffa2ffa0ffc7ffa6ff6174ff79ff8893ff92ffffff5f4898ffffffff935f48bfffa5ff49ffffff5f4867ffffff5f488cffff8739ffffff634885ffffff3a937bffffffffff80ff4843a293ff3953ffffffffff32933a5fff43ff3dff7dff39ff744effffff4e74ff5fff42ff392cff71ffff54ff8cffa7ff71ffff3a5fffaf52ffffffff79a280ff5224ffffffff5d436aff53ff85ff79ffa2ff71ff7bff76ff9840ffffffff485fff8885ff87ff79ffa3ffa6ffc2ffa5ff3dffafffff5f63ffffff43ff52927bff8cffffffff7b4079ff6aa4ffffff61ff3d43ffa5ff5fff549cffff5faa9b4fffffff87ff9b5fff7dff74ff57ff76ffffff43ff488cff7d52ffffff8cff80483affffa283ffff6392ffff7db9ffffff9fa2ffa367ffffff488cff9d7bffffff9bff485fff67ff7b5cffff83ff92ff54a0ffffffff7bff875243ff83ff67ff61ff8035ffff7dff9bff8c88ffffffff768dff7980ff92ffa4ff40ff9bffff5250ffff8083ffffff9fffa04888ffff7bcdffff85ff74a6ff5cffffff80ffb5ff8d74a3ffffff80a37d93ffffffff93837bff76ffffff7493ff9d8091ffffffffff76ff544380ffa4ff91ff2c489cffffffff5f4ea2ff7dffffffffff2e3a7b48ff43ff74ff2bff7d93ffaaff214f4cffffffffa4487bff83ff57ffffff8ca4ff76ff91ff5293ffff7488ff3bff36ff68ff61ffffff8893ff52ff76ffff7b91ffff9161ffb8ff9dff85ff6543ffffffffa77483ff85ff76ffa5ff678dffffffffff4383937bff71ff4fff98ff76ffafff67ff6140ffffff83ff917bff855cffff7bff98ff80ffff43ff7488ff27ffff8068ff3bffff9cb6ffff7b40ffffff437b4fff5cffb8ff9d9bffffffff803583ff57ff67ff76ff4fff9bff88ff85ffa6ffb8ff9cff65ff9d4c5547ffffffff8343ff5358ff55ff8cff30ff7bff41ffffff2148ff54ffffffa979ff1fff41392effffffff87ff93ffa4ff8b61ff8eff7dff55833dffffffff83392eff3d2cffffffff8743ff7453ffffffff87ff9f834361ffffffffa44361afffa529ffffffff487d67ff57ff79ffffa4ff5780ffffff768ba9ffffff9357ff8eff49ffa2a3ff68ffffffffffffa77943ff4493ff8bff17ff2cff4931ff1bff55ff5dff6853ffffff74a79d8dffff3b71ffffff55ff76ffc212ffffffffffff43578dff39b2ffa448ffa2ff53ffff5355ff7480ff6dffff39ff53ff67ff7150ffffffff57488dffa9ff71ff7ba6ffffff8dff838e49ffffffffa26d43ff3dff496842ffffff5579ff6185ffffff76ff6793ff53ff49ff8bffffffff494157ff7bff2eff42ff32ffff5339ffff8bb3ff8774ff85ff3d98ffffff61a3ff93ffacffbfffa6ffff618bffffffff3b48579dffff61a9ff55ff2cffffff9f61ff5379ffffffff76ff805743ff55ff6142ffffffff435857b6ffffff9d57b3ffff5571ffffffff5887613dffff7985ffffffff9a5379ff747bffffffffff806157ff6dff5574ff3dff7b989bff5fffffffa38dff55ff71ffffff5843ff8dff57ff39ff71ff55ff76ffff43958effffffff53ff5f76ffa38b98ffffff5553ff5f8565ffff8bff79ff85ff83ffffffff808361ff6dff5eff79ff5f8dff71ffff4365ffffff5780ff859bffff5d3dff7baaffffffff42ad83ff74ff55ffb3ff57ffffff43ff4957ff538dffff5598ff85ffffffff5343744effffffffa78d80ff98bcffffff578da9ffff8d5fffffffff87ad433dffffff5543ff48ff3dff326591ffffffff2493ff5fff61ffa643ff41ffffffffff878c4330ff50ffaa2eff2cffffffffb361673dff7dff98ffffffff4355ff987bff85ffa3ff87ff39ff76ff8dff9b65ffffffffff9398678dff83ff1cff50ff6542ffffff8367ff5f7140ffff61ff48ffff85ff8cacff2fff7bffb3ffa6ffc8ff74ffff5eff83ff9bffffff83ff8087ff85ff8c61ffa5ff572eff71ff98ff76ff65ffffff67ff6193ff83ffffff67ff7d48a3ffb6ff85ff68ffaaffa4ff53ff5f8dffffffa36149ffffff76ff57ff8348ff68ff4955ffffff6148ff2aff67ffffff9398ff6830ffff9876ff7dffffffa648acffff8349ffff8371ff6540ffffffffff93ffb35d8361ffff8349ff2cff53ffacff65ff79ff57ffffff9383ff7bff98ff65559147ffffff678dffffff55afff57ffa7ff7bffb3ff6dffadff91ffff492cff27ffb1ff6783ffbdff9dff8bff85ffa9ff71ffbcff5fffffff48a7ff79ff7bff54ff9cffffffffffb2434891ff49ff54ff67ff71ff4e83ffb9ffbdff98ff7447ffffffffff9593578dffa9ff71ff67ffb3ff85ffffff61838bffff47ff747bffff8b98a3ffffff9398ff83ffceffa9ffadffafffbdffbcffb3ff74ffff718bffffff67936da6ffffff9383ff8dffc5ff76ff85ff8bff67ffbcff9dffff95ff5f98ffff8371ffff5fa9ffbd40ffff5fff5765a0ffffff29ff5fff6543ff57ffffffffff838ec0ff5fff5780ff8cff9c10ff20ff34ffa0ff55ff35ffb3ffffffff9b2339ff442cffff657bffff67ff5fff9341ffff67a6ffff61474cffffffffff324e3bff5dff39ff61ff55ff53ff4c74ffff3979ffffff55ff394842ffffff767434ffff74ff95c8ffffff8b9b50ff5fffaaffffffff2a4893ff9bff8cff4c47ffff5fff95ff8ba0ff49ffffff9553ff5f85ffff9bff58ff4e40ffffff879bff53ff9dff91ff8bff55ff7bff95ff4798ffffff5874ff8e41ff714f4affffff8c67ffffffa7ff8dff8b50ffffffff8da767ff85ff2b3dffff8565ff68ff5d43ff80ff98ff53ffbfff5fff7bffff5074ffff43ff57ffffa5ff8dff8e67ff27ffff7b91ffffff768bc5ff85ffffb39dff80ff88ff87ffffffff9576ff85506affff5d7442ffffff8b6aa4ffffff578dffacff7bffb5ff5fff7493ffffff6a93ff68ff95ffc0ffb8ff8eff80ff88ff65ff87ffff7b8bffffffa78d9dff5fffff7674afffffffff657bff5f52ff67ffffffff48678dff65ff74ff6abcff87ffff8bff8dff67ff6aff7476ff80a2ffff67ffff7bff7498ffc1ff85ff9dff3bff43ff68ff80ff88ffffff80ff7b3d9355ffffffffff958d7643ff5fff74ff7bffffffff7b95a755ffff55ff8da4ffff76ff5fff87aeffffff98ff55769cff80ffffffff434857ff5f5effffff578bff80ff7bff85aa9bffff80ff87ff8bffa7ff3affa4ff67ffaeff5cffff8e7bffffffa7ff8d679affff87ff5f85ffff8d35ffff48ff67ff80a2ffffff7b6755ffffffff8d67ff6343ff5fff92ff9bff809cffff95ff80ff7bff8591ffffffff67ff57b580ffc8ff88934cffffff746aff55ff53ff29ff67ff7bffffffff8b525fff57ffffff7b5ca4ff874c4effffffffffff8da7674357ff93ffffff8b5774ff68ff5dff71ffffffffffb5a267487bffffff8bff7157aaffffff8d67ff71ff7b8ea6ffffffffff93ff7b9bffa274ff5fffff4eff3d4cff8effff93ff559cffffff3d7487ff7148ffffff8b7657ffffff4832ff2bff80ff55ffaeff2a43ffff42ff7bff74ff4effafffa5ff8eff2affbf95ffffffffa7748b39ffff92ff93ffa7ff8b914fffffffffff5243932bff41ff39ff9bff5effffffac933aff5cffaaffcdff87ffffff764357ffffff9d43ffff4393ffa7ff87ffa5afffffffff2b985291ffa4ff6aff74ffffff93afff85ff7dffa44fffffff8552ff88ffa5ff74ffa7ff7bff57ff91ffff484fffff88ff80ff85aaffcdff5cffff9d874cffffffff8867ff76ff7bff8548ff57ff71ff68a6ffffffff9385ff917bff675547ffffffffff95853aff7643ffbfffb5ffff43ffffffff8ea5ffaa88ff6a5fff50ff7dffa6ffb34cff55ffff7665ff53ffffffffff936a885f4fff71ffffff4367ff87ff4f42ffff67ff88ff3aff52ffffff93ff9d5dff76ff8543ff55ff6547ffff9591ffff4fff87cdffff673dffff477b40ffff8eff8bff93ffffffffff98aaffbaffbca776ff80ff9a8dffb1ff4fffff3d71ffff8da2ffffff80ff4f57ff55ff939bffffffff67988dff87ff9340ffffffff9b8b74acffff74ff574effffffff5f8d98ff80ff95ff57ffa2914affffffff917bff8d47ff88ff6aff95ffff4765ff74ffff8b57ffffff4e9263ffffff8ba79cffff8bb1ff80ffffffa78da4ffff85c5ffffffff804347ff7bff6aff7493ffffffff889348ff3aff52aeffffffff9367ff7b95ff9cffb1ff74ffffa280ffff93a4ffff67574cffffff5dff9552ff67ffff80ff93ff7b48ff30ff4cff27ff68ff74ffffffff4cff8d67955cffff67b1ff6affff35c5ffff8b57ffff85ff76a4ffff98ae42ffffff8bff93ff74a2ff6aff714fffffff9593ff8bff7b40ffffff4393ff88ff57ff76ffadffa7ff8da6ffffffff804393ff65ff39ffff93ff8b57ffff8b714aa059ffffa4ffa2ff58ff8dffa9ff63ff88ff5fffffff35ff65ff5343ff3dffff92ff7455ff3affffff744358ffa9ff63ff497bffb8ffffffff39ff65bcff3d48ff22ff9cff4471ffffffff71acffaebcff76ffffff52ff4353ff3dff57ff87ff92ff79ff9c50ffffa7ff7168ffff53ff4944ffffffff71a4ff92bc55ffff71b8ff8842ffffff6352ff5cff76ff71ffffff63ff83bcffff43ff53ff83ff8e7bff9cffa4ff74ff5cff6dffffff71537648ffffff5cff8343ff71ffbcff7d68ff88aaffffffa7ffa4ff58c8ff88ffffff535dff9cffaa71ff92b3ffffff3a24ff48ffffffffaa8e43ff49ff93ffff4971ff87ffb3ff39ffffffaaff7153ff677dff3dbcff9dffa9ff5fffacff8840ffffffffffffa5c1a7ff9fffaaffa28371b1ffffff5371ff5fffff4365ffb8ff7985ffffffff765253ff57ffa9ffffff5371ff87ff85ffff715cff83ffa4ffff7157ffff71ffac5e48ffa7ff7bffffffffafac8579ffff719cffffff76ff65ff9c43ff7baa9bffffff7157ff63ff40ff9bffff48b8ff35ff5cff88ff68ff5fffff92ff71ff9b53ffffff93527bffff4865ffffffffff7152d0ff7648ff87ff6aff40ff68a2ffffffff7157ffa248ff50ff93ff925eff74ffff71ff9c55ffffff53ff719bb1ffffffa2ffaa768e59ffffff7192ff83ffa7ffa4ffffff4383ff6affffff85ff53ff7b44ff71ff8352ffffff79ff8793ff5cff85c850ffffffff9b79bc68ffffc65effffff76939cffff83ff7dff71ff9d49ffffffff7d43ff52ff9293ff9b3affffffff5f5c85ff93ff8388ffff7bb8ffffff8750ff93ffa4ff91ff88ff7157ffffa4ff85ff68ff71ffb8ff57ff9cff885547ffffffffffae5d47ff71ffb193ff91ff88ffffff83bcffffffacffafbcffb35dffa4ffa7ff79ff6dffcfffba92ffffffffff42475c5d74ffffffff5d47ff4383ff8529ffff71b8ffff8357ff9cff76a0ffff65ff83ffffff57ffaca7ff8effff9383ffffffffff76b3c148aec8ffa2ffffff8393a0ffffffa78eff93ffb3bfffffffbc48ff7b68ffff71ff8eff7baaffffff57719dffff63ff57b1ffb8ff92ffff719bff6dffff7185a6ffff63ff47ff6aff76ff7bffffff35ff7d43ff5fff53ffff9347ff40ff88ffff43ff47a6ffff719dffff3db8ff495dffffa2ff5787ffffffffff47a0938379ffffffff43475dffb1ff3dff79ff7185ffffff6a71ff76ffffffbcacff85ffa287ffa4ff58ff74ffa7ff7bffff8579ffff71a69b4effffffff8ebc83ffa4ff2bffc7ffaaff74ff6dff79ff36ff85ff9bffffff53ff43ff74a7ff9b58ffffffff8effa483ceffbaff9cff7bff93ff6368ffff83ffacff9b88ffffff91a7ff8eff71ffffa767ffff8d79ffff885eff9357ffffffffc1a7ffa268b3ffffffffbcd0a7ffffacff889bb1ffffff57ff47ff8883a0ffffffffff7d43936affa2ff5cffbaff24ff40ffb1ff52ffacffb3ff58ff68ff88ff79ffff57ff889b4effffff63ff578eff93a6ffffff879bb8a3ffffffff48a2a4ff92ff85ffffa7ffffff9dff932bffafff50ff58ff8892ffb6ffff71ff50ffafff24ff40ff58ff889bffffff5fff9bff71ffa748ff584effffa7ff9ba3ffffff5942ff85ff88ff93b5ffffa749ffff47ff59a052ffa6ffffff8b59ff7157ff8e4fffffffff48437bff87ff58ff85ff67ffffffff52ff9b4885ff795fffff8840ff83ffff8349ff9cffffffafbc8effa9ffffffff9dffa757b37dffffffff5c83ff9b57ff49ff7dffb8a3ffffff9bff8550ff88ff8effb8aaffffffff87a2ff9383ff76ff7dffaaff9dff92ffffff485f85ff9bffffff929388ffffff8348a6ffb8ffffffa7485747ffffffff59ff5f4892ff57ff7dff8e4f4cffffffff7157ff5dff837dffffffff74487bff71ffbcffbaffffff7448ffa979ff8dffff71ffbaa3ffb5a4ffffff8dff71ff8393ffbaffa2b3ffffffffa38dff7157ff83ffa2aaffffff9376ff91ff87ff68ff8347ffffff71ff5783a0ffff83ff2c4cffff7dff714fffffffffffffa0c6a4ca93ffb6ffbaff24ffd8ffccff39ffbbffacffa24effffff8ea7ffa2ff7159ffff719dffffffff495371b1ff5fffffffffaa8bd0ff71ffa39bff854a97ffffffffadffb39da2ffb1ffaeffb6ffff5fffaea0ff9cffa4ffffb3ffc48cffffffffff6ab25f67ffa6ffa0ff7988ffff3d71ff68ffff88ffffffff58ff8836ff4cbcff8cff9cffc49dff35ffb9ffbaff79ffffffffffbc9d88ff50ff58caffa2ffd0ff7940ffa7ffff7641ffffffff9d88ff79caa0ffffffae5db6ff6843ffff88ff8dffff87ff63ff50ff5dffcf9dff7b98ffffff49ff71ff8dff5d5fff58ff7bffffffa7ffb2ff9d7b7952ffffff63ff47ff5f93ff53ff43ffffffb343ff58ff7952ffffff524342ffffffffff6aad5f5dff76ffbaff4aff58ff7940ffffffff4353ff5f9d9bffffff4948ff5268ffff4871ffff9bff4325ffffffffffbaff4352b2ffad797ba9ffffb5ffffffb1ffa2ff76ff63ffb5ff8893bcffbaffa9ff39ff9297ffffffffff9bff8cb2ff98ffb8ffa58848ff52ffffffffff8c48b293ff52ff7b9dffffff8d9d4aff9affffffffffff6367cdff7941ff7d48ff68ff50ffb8a6ffffffff487693ff52ff7ba0ffffff9d4320ffffffffae48ffa279ffb3ff76ffb1ff63ff9cffffffa0ff8c7b52ffcc42ffffffff679379ffb8ff9bff9fff92ff9cff88a96dffffff88ff87ffbc76ff7bafffffff3967ffffa7ff6dff7663ff58ff40ff5dffc5ff71ffffff4a43ff59ff5d8dffffffff63ff8db26d53ffffff8d675fff65ffffffff9f809affb5ff6dff40ff5dff5279ffff63ffffff5f4cff3dff63ff42ff6d43ff98ff76ff71ff52a9ffffffa763ff5fff4fff79ff5dff9dff40ffa9ff52ff95afffffff67ff53ff6571978effffff9bffa2ff8d76ff71ff83ffffff76ff715fffa5ffffff837197ffff97ff5fffafa7ff6d8eff7baaffffff6aff97ff8dffbab6ffffffba43ff63ff97ff718effffff7bff58ffc0a7ff4fff87ffff8e97ffffaa88ffff63ff4fff47a052ffffffbaff8e67ff63ff87ff97ff74ffffc4ffba4eff25ff7bff9ba9ffff6dff7bb8ffffff7b47b3ffffffff534f74ff52ff6598a3ffffffff93ffb1ff6ab2ff9aff9567ff71ff35ffbfff74ff7bffff7b97ffffff886763ffff43a9ffffa9ffb5ff7487ff53ffffffb2ff5d67ff718effffffff6a67b5ff88ffffffff4888ff9867ff71ff7bb2ffffffa5ad3affffff8eb2a9ff4442ffffff8eff485fff63ff23ffa7ff6aff2cff40ff44ff30ffbaffb3ffbfffffff93b5ff8effa5ffb1ffa2ffbaff63ffbfadff36ff50ff7b4cffffff6371ff7baaffff7b9bffffffff8883ff63ff59ff95ff50ffa467ff7bafffffff9d43ff49ff2cffb6ff35ffa2ffa4ff98ff27ff39ff30ff3dffbaffa5ff97ff5247ffffffffffbc97ff7448ffcc88ffff74ff8cff87c0ffffffae8ca7ffff74ff6798a3ffffffffff6db1ff54ff6ab267ff5fff74ff42ff47ff97ffadffffff8dff8867ffafa3ffffff6db5ff47ff9a4cffffffffff3a6743a320ffff957ba05ca1

private lemma ok1 : checkCert 0x200000000000000000000040000210004200040000000000000000000001 0x10010c5059040000020000000000000000000 14593 9 code1 = true := by
  decide +kernel

private def code2 : ℕ := 0xffffffa3b0ffffffb0ff70a3ffa167ffbfffa5ffb5ffffff70beffaaa7ffff6780ffafff8cffff67ff9effa1ff76ff62ffffffff679e63ff62bcffbdff5dff8cff80ffaf9dffb9ffc4ff52ffffffffff76ff8b42ff873dff7480ff82ffffffa3ff824c1dff17ff4fffffff8b4244ff52ff1aff46ff50ffffffff87c7ffbcffbaffbeffb8ffc48e53ffff80ffa185ffffffffb09e8e5eff4aff24ffffff40aaff73ff745dffffff5e4cafff2fff64ffffffffffff67bc804cff53ff40ffb08e62ffffff53ff5dff4c8eff74ff82b9ffffff6dffa5ffb9b0ff43ff825cffffffffff898e62ff85ff714c55ffffb86affffffffff7667d050ff40ff8bac97ffffffff9eff6762ffffffb0ff6776ffb5ff70ff8083ffcbff418effff6782ffffb0ff974fffc4ffff87b2ff85ffff6271ff64ffffff9e676affff738c95ffffffffffffff8739bc67ff5dff4dff43ff41ff52ff5e838eff74ffff9eff74ff8cff8395ffff748258ffffffffff5d74b0856bffff8eff89ff62ff52ff95ffffffffb095ff8967ff63ff8cff4cff706aff7dffffff978974ffffffff87ffa3ffa7b0ff808c6bffff52ff80ff8c739affffffa763ff67ff87ff53ffa1ff83ffffffffffb05c67ff63ff9dffbc76ff58ff3fffa78effffffffbe9e67ff63ff4fff5d7dff6bffffaa8badffffff6d87ffffff735dff5eff82ff55ff5ca7ffff877dffa3ffffa1ffa753ffb3ffa9ff9798ffffffa5ff978bffffff718bff83ffcbff7dff8c3fffdbffff97c1ffffff8bff97ffaa71ff6789ff3cffffff854fff679dffffff9763ff678effffff8eb9ffa59effffffffff45678ba5ffabff9dffd7adffffff8967ff97ff85ff8c32ffffffff32b997ff95ff67ff85ffadff9dffff8b8cffff8b415dffffff62ff8567ff71ff5dff63ffd7ffadff8cffa6a7ffffffffffff4fffa78bb5a5ff95ff9dffc9ffab85ffad6bffffffffb989a7ff53ff9dffabff6aff71ffffff71beffaf8bffffffb997ffcbffb3ff7dffafff9dff6a63ffffffffffc4ffbd6389b9bcffff5d41ff74ff85ffffff95ffa74bffafff6dff9e6bb8ffffff97ff67bcffb3ffff67ffbc62ffffffaf5dff6bc5ffff67ff6253ff74ffa7ff55ffffffffffff9e6d6bafffbeff8b4cb8ff2558ffffffff5dffaaffb9ff4e7197ffadff6bffff63a5ffff67a7ffff97ff6bff4f3cffffffffff4e978563ff6bffad52ffff67ffb953ffffffa58574ff6d9892ffffff9eff6dff6383ff95ffffffffb07463ff73ff83a7ffffffa76dc7ffff746bffffff837dafffffffff746bffa3a78cffff63b8ffffffff5c6ba7ffbbff5dffb9ffb892ffffffff9eb0ff7083ff95ff24ff6dffffffffb99e6392ff85ff9aff8297ffff97ffff87ffff5dffffff704effb8ffa953a7ff38ff52ffbbffffffff4e85a792ffffff855397ffffff6d31ff8ca3ff95ffff5d7d74ffbc98ffff49ff46ff97ff43ff52ff48ff70ff4cff6aff644affffff5dff7692ff82ff988bffffffffff6da7ff4f838cff8eff82ffffff40ff4f6b92ffff928bffffffff5eff4f6ba7ff87ff97ff9598ffff5d3dff4eff6458ffffffff5d7d8b5591ffffffb087ff83ffffff8939ff70ffa167ff52ffffffff677da3ffa6ffffffffa6876d8cff25ffb3ff71ff5398ffffffa5a795ffffff875eff9585ffffffff806bff466dff67ffff9553ff63ffffffff876dff3cff3dff85ff528c4cffff9525ffffff67a37dffffffffb087ff4cff70a3ffffff89a767ffadff958e9affffffb885ff8effb0ff41ffffb5ffa683ffffa7c4ffffff6ba78cffff8ebcffffff41ffa56bff83ff8e58ffff67acff44ffdd92ffff80ffacffb8ffffffb86792ffffb885ffff856aff40ff70ffd0ffc4afffffffff62ff80ff4c8eff92aaffb9ffffb967ff82ffa5ffffaaff4cff92ffffffbc709effffb9ffbc34ffbdffbe83ffffff9263ff675dffffffff9263b8afffffff6789ff4d38ffffffaf9252ffffffff529263ff4fff67ff53ff70ffffff95ff8070ff52873cffb697ffffffffb38992ffffffff85926397ffacff42ff23ff82ff8cff4affbbff44ff3bff7d55ffffffffff42ffaaff879eff8563ff1f53ff4fffc6ff45ff64ff6affffffff31ff83ffaa9ea75dffffffff5e6398b2ff52ffffffff9e3253ff9244ffffffffc1a3a7ffbb2fff25ffff87ff4f62ff38ff82ffff74ff627dffffffff533fff63ff13ff2fa7ff4fffb2ff454cffff7dff6bff9aff92afffffffff53316bff4fff87ff4cffb5ff82ffffff5387ff8240ff2558ffffff326b4affffffffff984853ff5dffb963ffa3ff52ff3bff82ff2fffabff38ff58ff85ffffa7ff4fff87ff95ff833cff4a97ffff85559165ffff89ff8effffff5567ff53ff71b9ffc1ff9dff85ffffff32894bffff4d40ffff4d82ffffffffb5a76bff89ff8effff9767ffffff534db9ff71ff55ffffffff9e97b9b8ffa192ffb2ff8cffffffff919eff92bcffacffb5ff45ffffffffb99792b8ff53ff5cffff87ff6bff53ff9298ffff97ff98ff5eff62ff25ff4fffb2ffffb595ffb6ff82ffff9873a1ffffffa5ff6b98ff52ff92ffb9ffff5dff4fff4853ffffff85b25cffffffff6bd498c4ffffffc485aaa7ffffffffa7986bff97ff9eb0ff76ffffffa5ff9785ff769affffff53ffcaff958780ffffff8cff9873ff87ff9eff76ffffab92ff82ffffa785ff80ad74ffffff4c80ff53ffffffbbff8eff894867ff5dffabffff8eff984fffff9771ffff8e35ffff4c8cffffffa74d85ffff6725ffffff85ff4d8052ff55ffffffffc1aaffa597ff8eff8cffdd92ffffffa785adffffff63ff5385ff87ff33ffb2ffadff4cff45ff8effab91ffffff80454165ffffffffff85ff63ff4ea1ff6292ff80ff35ffabffb2ff76b8ffffffff6b92b8ff8cff73ff8074ffd0ffffffffff9e63a1ff74ffac9765ffffff92ac40ffff9239afffffff6bffb8ff76ff67ff71ffadffa192ff82ff80ff8c8bffffff43ff3fff97ff53ffffaaff8eff8c406dff5effff8effa567ffffffff539dff97ff8e6dff6728ffff8046ffff97ff8cb6ffffffff8e9eacafffff9dffafff8c5dffffff32ff4067ff6dff74ff87ffaaffb648ff73ffff76ff58ff8effafffd0ff8c91ffffffff5dff8ebcff8076b9ffff6dff58ff67ffb9ff48ff8ca1ffffffff9780b0ffac8bffffff40ff5eb0c4ffffffff62ff8992b0ffacff73ff5cff524fffffff53ff8bff638eceffffff9dff9192ff8effd0ffa1ff95ff9eff76ffffff91a5ff8cffb9ffffff91b95dffbcff65ff89b0ffaaff80ad835fffffffff979874ff9aff6affffffffff974c879affaaff98ff7d89ff8bffff63ffffffbcff7667ff4bff55ff89ff49ff35ffa6ff1d34ff0fff40ffc48effffffffff679ea1b8ffffffff6376ff62b0a5ffbdffaaffb9ffff677dffffff896798ffffc1ffaaff7dffad7192ffffffa6ff63ff6a87ff3fff6bff80ff718cffffff87ff976aff4c82ffffffff5255ff8997ff87ff45ff7dffffffff4c67ff5597ff87ff7dff45ff53ff98ffffff559770ff4bff6b9effff92ff87adff41ff8c65ffff97ff92ffffffb597ff929eff6affbbff8bffd0ffff9782ffff67cbffffffff7dff929e8eff8bff82acff6bff9affff6bff73ff808cffff70ff8c5cffffff67ff97ff92ff6bb8ff70ff8c32ffffffb892c4afffffff40ff4367ff55ff4dff35ff71ffffff8967ff6bff7192ff8cffadffffffff98738cff8774ff265fffffffff987487ff92ffffffffb59ea7ff92ffabff6a6bff24ffffa77dff45ffffb8ff8773ffffffffffff76ab735d745fff55ffff4cff76ffff9e63ff4aff64ff55ff3fff6a97ffff5dff53ff55ffad659159ffffffff65808eff9aff64ffffffff538e80ff855fffff97ff65ff5f62ffffff5dffa78e4dffffffff97ffb9bc8067ffffa146ffffffffa3ff4dff53ff48ffc5ffc7ffadff4effa5878c98ffffffff80a7a1ffa3ffafff4cff5fff9d6bffffff98ff4cabff87ff97ff45ffffffffff97ff87a3ff625398ff83ffb2a7ffffa7b591ffffffffa7ffa36b8cff91ff5dff83ff67ff80ffffffb5a5ffb98effadb0ffffffbeff4fffa7ffffff537397ff35ff4bff87ffffb2ff91ff62ffcdffbaff39ff87ff975f98ffffb08e8bffffffffffff6da79162ff83ff8e4fff87ffa3ff67ffff9897ffff8c85ffffff856bff87ff6745ffffffff405f98ff918bffffff3353ff6d48ffaf5cffffff5f80ffffffffff4d5fa78bffffff915fadff4bff22ff45ffff5f8098ff6dffafffacff6aff82aaffffffffffb8afffa58bff53a7ff65ffffffffc45f8ba1ffbcffff62bbffffff83ff5dacffffff5f8b98ff44ff53ffbcff34ffb0ffd7ff67ffb9ffaaad92ffff9dff92ff4effffffff9a5fff5362ff6798ff43ff4cffff8bb0ffffff8791ff8b42ffffff5f8baaff70ffff8b80ff82ffb8ff4bffafff9759ffff80ff97ffffffff985f85ff80a7ff4bff9aff45ffb9ff91ff655579ffffffffff6297718bffffffff9a62ff6389ff5fff8cffb0ff36ff9274ffd0ffffffffff62719a97ffffffff7692b8ff8cff9a52ff82ffffff76ff87b89dffc2ff534cffffffffff8962ff5e7473ff8bff9258ffffff929dff8b6bffffffffffbc899a4cff8cffff5892ffff9253ffff8998ff826dffff8b70ffffffffffffb9ffb05f894c97ff98ff8cff8bff6bff644affff92ff8cffffff9276acff64ffffffb8924fff82ffff8ca1afffffacffffa7ff74ff97b0ff64ff48ffbeff8cffd0ff70ffffff5fadff70ff6bb9ffff7498ff8291ffff91ffb8ffacff82ffc5ffffff5facbfffccff29ffafff4cffbcff3dffa1ff8cb2ffffffadff9a76ff6bff6dffb2ff9eff8cffb9ff82ffffffa74b716affffffff71ac8cff80ffff8c9dffbeffffff9d8c52ffffffffa78cff926dffadff53ff5e58ff7083ffffffff9789b0ff70ff8bffffff975262ffb2ffacffb8ff46ffffb05eff91ff82ffffff485398ffffff4f52d3ffff534affffff6389ff9764ffffffff9aff976d74ff835cffffff4dff976aff7438ffafff6ba3ffffffff914c5fff97ff87ffffff6d53ff91ffa3ff97a7ff4bffff5fffdbff97ffa58bffffffff6b805f44ff6affffff8b985effff5fff539dffff8bacff70ffffff53625cffff87ff8b46ffb8ffffff8b5fffa7ff8059ffffffff808bff4c8cff9155ffff52ff6bff5cff35ff87ff6dffcaff4cffb84fffffffa36bff70b0ffff80aaff82ffffffac5f9279ffffffffb062ff98a7ff97ff92ffacff7dffff9753ff70ffffb06bffffffff70a7ff89a3ff52ff45ff6bffadff7d9affffb8ff62ff58ff9eff83ff6dffffffffffcca7a36397ff45ff7d91ffffff82ff87ffa7ff79ffacffa38cff95ff7dff91b2ffffff8ca7ff92ff97afff55ffffff97bcffb8ff98ff92ffacff79ffadff91ffb0ff4dff535f659bffffffffffff55ff43806389ffffffff5c6d89ff9bff8cff44ff6aff39ff70ff52a7ff9dff4fff45ff4aff41ff8574ffffffff89ff8097ff74634cffffffffa7ff89ff8c6374adffffff5d7495ffffffff5c95ff8c85ff5dff6a6bffffffff5d80ff8597ff6bff5effffffff97895dff8598ffff6376ff64a6ffffffffffffff745dff4eff4dff4b3fffaba76bffff6371ffff4e9585ffffffff74ff5d6ba7adffff85ff71daffff639bffff85bcffff97ff8576ff3492ffffff524eff8bff71ff9bffff85ff35ff7197ffb2ff9affffa9ff97ff76ff63ffb2ffabff73ffffffffff43419173ff76ff85adffff974cffffff3f9739ffff40ff529bffff5d3bff80745fffffff8b63ff5fff95ffff74ffadff92ff71ff808cffff977083ffffff74ff5d91ff8bff837dffffffffb6ff5fff9a97ff6aff7d89ff85ffffff4cff6dff5d6b92ff82ff9867ffffffffff5d8935ffb9ff7497ff8cffffffffcbffb56bff97a785ff7dffffffff74925fff5eff64ff63ff55ff9dff8576ffffffffff74ff6ba785ff83ffca925cffffffa7ff76ff89c6ff8b41ffffb86aff82ffb2ffff74ff8c9affff9ba3afffff8bff97ffffffffa5a76b92ffb2ff9dffff5dadff4cff55ffffffff98ad5dff80ffffad9dffb9ff4cff6bff6dffffffff6b988b39ffb25fffff5f9affff5fff8c9bffffffffff83745fadff9791ffffaf6779ffff98ff6bffffffff6dff7167ffab98ff9289ffbbff41ff5fff83ffffffa56bff8395ffffff4aff6dff5dff63a7ff4cffbbffd7ff45ff83ff5f91ffffff9267ff6dff98ff82ffabffa3b3ffff92ff8955ffffff5234ffffffffffb6b3674bff5dff5fffabff4fffafff9289ffff4b95ffffff67ffafff4c8083ff70ffffff63859197ffffff4c97ffabff83ff92ff8c9b65ffffffffffb063ff8b8097ffadff92ff8cff6bffffff5d92ff89ff8b5fffffff9aff9789ff98ff9267ffffffff9bff8b5f80ff6779ffff9bff8bff97ff89ff74afffffff9767ff7376ffffffffff525f7674ff42ff4cff79ff9791ffff67ff80ff976559a0

private lemma ok2 : checkCert 0x200000000000000200000000000210004000001000000000000000000001 0x10000090412010c5049240040000000000000000000000 4637 11 code2 = true := by
  decide +kernel

private def code3 : ℕ := 0xffffff89ff7db9ffffff4f74ffff506dff44ffa6bcff4aff62ff6bffcdffacffff87ff8995ffa5ff49ffffffffb0a39aff80ff4aff39ffd7ffcdffa5ff95ffffffa5ff5d8079ff89ffc18effffffff49ff6762ff53ff9383ff958cffffffff935d79ff67ffffffffac838e42ffa5ffff8389ffff674bff71ffffffffff896374ff839aff8ea3ffff674affffffa779ff71a6ff5effffbc6a48ffffff4f93ffa7ff70ffb2ff4dff95ffffffff3567ffa5ffa78cff8eff87ffff4f89ff7445ffffff83ff749aff677dffffff7962ff89ff74ffff67ff747dff53ffb232ffffffff896a7dffa5ff05ff63ff39ff74ff79ff5344ffff7d2fffffff8ca36d40ffffffffffa387ff8983ff6ab0ffc0ffffa7ff79ff5cff7dff638eff5e46ffffffffff89ff879a6a67ffffffffffffb5ffbbbc9a6783ff87ff9380ffff9aff8eff79adffffff6d93ffadff80a6ffffff938c71ffff626ba1ffffffff95747082ffffffff79bca3ffd7ff80ff8247ffffff53ff62a7ffff53ff5dff48ff5cff42ffbaff95ffadff4aff3d8cff5effa5ff6bffffffff6d5dff22ff5cff3dff49ffbdff95a3ffff53ff5d9aff2fffff8762ffffffff4f62ff8087a674ff7198ffffffac83ff82ff8cffff5dff749aff49ffffff677998ffffffff43835cff5dff74ff6affffff83bcff74ff47ffc4ff82ff8c93ffffff496bff679845ffff627da9ffffff8374ff6bff62ff5eff5cffa5ffff8782ff89ffffff8079ff6aff67ff5effa5ffff4e82a7ffffff678eff987dff2b38ffffffffa36d83ff6bff70ff49ff5eff82ff87ffffff748cff7d95ffffffff435c8cff7d67ffffffa3ff5349ff6d8effffffff535d6dff62ff7098ffffff808eff87799fffffff4f74ffffffff6b745dff5cff7095ffc1ff47ffa3ff6dff5effa5ff82ff71ffffff47ff74ff6bff435cff5dff6dff5effffff9aff746ba5ff71a7ffffffff70beff8cff43a7ff5cff62ffffffffffff93a7ff879882ff745cffff935d79ff635385ffff62ff87ffffffa387ff83ff9fff9579ff71ffffffff6bff3b8c4fff8eff4aff47ff83ff6253ffff8e7dffff952fff2565ffffffff87ff7dff74a3ff634fff67ffffff856bff67ff53ffacff6aff7dffa3ff8995ffa9b8ffffffffffff435370ff9585ff6d74ffa1ff89ff83ff8cffffffffff6da785ff4953ff87ff3dff7d98ffa9ffff70ffb0ff80ff8cffac8eff659effffff43ff53ff8c93ff6aff83ff49ff71ff8effffff8e9e67ffff5365ffb8ff85ffff89ff79ff6dffffff4189ff79ff6d80ff49ffb8ff38ff8effff8eff6d9effffff6ba3a5ffff8785ff3dffff4b6762ffffffb062ff8cffc0ff825effffffff6380ff40ff488cff82ff5e474cffffffb087ffffffb2ff82a7ffff4dff82ff87ffa1ffa714ff22ff35ff39ffff5eff899fffffa32bffffffff9f9e7053ffffa7bbffff8948ff4a98ffacff44ffffac79ffff8c6aff49ffffacff6783ffb1ffa58bffffff8547ff5eff62ffffff828553ff6bff7dffffb08bffff8b4dffffff674cff7dff8395ffffff936dff4998ffffffff5ea78bff4cffa3ff89ff3dff9fff4765b3ffffffff5395ff8e87ffffff834867ff4bff49ff5effffffff659587ff6739ff4eff5dff71ffff95ff93ff87ff74ff83ff6762ffffff4cff4387ff6789ffffff74ff4c8cff82ffc4ffac38ffffffff958c87b3ffff67ff87b8ffffffffa75387ffff6732ffa5ff3dff4eff71ff38ffa9ff8998ffffffffff4dff934f2e8cffb3ff49ffacff89ff67ff8eff82ffa5ff4cff838bffffffff67ff62bc8eff74ff98ff85ffbaff65ff8bffb5ff959effffffffb1ff435367ffadffffffff8eff935367ff79ff8bff9583ffb3ff74ffff53ffa9ff8bffacffcbff45ff35ff4bff9aff89ff6762ffffffa967ff8b9eff71ffffff8b98ff95ff9a65a1ffffffff4f6b4cff87ff9eff89ff74ffff4cff79ff4f39ffffffff8b9e83ff98ffadff70ff395eff25ff43ff5dffff83ff8b4effff7453ffff9371ffff79ff98ff39ffacff25ffff8cff879aff9e65ffffff658bff53ff6285ffffff6553b3ffff43679fffff6bff8bff79ffffffff454dff53ff6298ff89ff9aff95ff83ff6b87ff4bff39ffff4867ffff53ff6722ffffffffff65988b4fff6738ffff53ff9aff67a9ffffff4867ff79ff8ba1ffffffff8b7998ff8eff95ffffff53a348ff4bffffff9879ff741bffff7939ff679fffffff878bffa9ff3dff83ff679effff53ff67b3ffffffffff32486553ff22ff67ff4585ffffff5336ff7443ffff4d2540ffffffff4c4853ff89ffffffff9353ff4c4dff67ff2562ffff4f5d6d58ffffff65ff796bff6aff83ffffff6b87ffff4bff4f93ffa5ffff65ff7995ff34ffa1ffffffff85934f62ffff9e5effffffff584dff6b8c43ffffbc8effff4389ff82a7ff71ffff87ff65ff74ff83ff2fffa97dffb3ffffffffff4ba7ff4f38ff4affa198ffffffffa7ffb2984f79ff7dff43ffa5ff83ff6a8bffffffff6b87ff8bff6598ffff9e8effff8ebcff71ffffff8b9863ff44ff6ab8ffffff85ff6587ffff4dff7d4fff5eff39ff71ff63ff6aff83ff8e42ffffff7d83ff65ffffa18bff95ff7935ffffffff83ff8c43ff6b5dff62ff8eff38ffffa3ff83ff6a8bffffff5d795effff8bff8389ffffff488371ff85ffffffffb28bff6b4fff2fffff4f8565ffffff8bff6bff5eff5cff799842ffffff89ff8bff6598ff8effff8ebcff2bff6aff71b8ffb39fffffffffff62a787ffa1ff65ff7dff71ff639847ffffff6d62ff87ffb8ff9eff70ff474c52ffffff938cffffffffc293a179ff1aff9effffffffffff89a34f63ff8774ff824cff6affff9aff89ff8e7dffffffff894c8cffffff5362ff5c74ffffff4f8c79ffffffff52628c47ffffff895cc4ff82ffff93d0ffb8ff8ed7ff2bffff89ff8ea5ffff8cff7d71ffffb08b9dffffffff934fff63a7ff9fff79ff43ffa9ff8eff22ff67ff83ffa5ffffffff6d6783ffffff95ff8083ff67ff4f62ffb8ff79ff98ffff9574ffff93c145ffff62ff4fff8bffff8367ffb3ffff9aff704affff62524cffffffff4c839347ffffff934cff8b9d55ffffffff9e4567ff43ff6bff7dff8bffff9a65ff4fffffff7d896aff25ff79ffffff899a74ffff8939ffa5ffff9aa1ffffffff4f7d9a9fffffffff9eb08eacffff7dc0ffffff65accbffff7dff8e9dffffff588e52ffff9eff65c4ffff9e82ffffff7dffb2b06dff85ffffff4cb5ff8247ffffb0b3ffffff87ff559eb8afffffffffff40a5a7ff8295ff87ffffff9887ff9553ffacffc1ffffffffa785ff53cfffc1ff808bffffffff52ff4585ffad95ffa9ffacff9eff33ff29ff53ff6dff43ff80ffb9ffa5ffbc74ffffffffff8cb252ff4d98ff8effffffffff9fff8b5840ff5298ff8ecdffc1ffb9ff80ff2bffa565ffffff9f9889ffff85ff65ff5344ffffff9887ffb9ff9fffffffffad9f8c74ff63ffff7965ff44ff82ff5cffff85ff4852ffff85a5ffff8767ff899affffffffff9ea1a7ff8b8eafffff6b47ffffafff82ff98ff8cffa7ffd7ff52ffb993ffffffa167ff79ff4cffffffa1679affc6ff4aff23ffffff4c484bff62ffff956bffffff4cff67a9ffa1ff44ff39ffbbffd7ff79ffacffadffffffad4ca5ffff67b1bcff52ffb3ffff438bffff8047835fffffff47ff8bff89ff87ff74ffffffffff4f796bff896240ff93ffbeff9effffff876aff8bb3ffff89ff8bff405cffff9e55ffffff9e8bcaffffff659fff4facff4affffffffffff80a34d4cff5c62ff856dffffffa3ff8bff4c62ff48ff20ff71528cff7dffffff4c4fff87ff85ffff7d48ffffff8565ff796bffff4cff8cadff35ffff52ff6bff659fffffff4c4f29ffff7443ffffffa3ff6bff63a7ff875cffffffadff8062afff2b9affffffffff52798bff9aff87ffc94fff9eff4bff83ff43ff5e58ffffff936dff85ffff6d5cffd3ff46ff7dff95ffff6b62ffff4cff4f39ffffff6bff5c8cff95ff6579ffff79ff6dff85ff9558ffffff839a2bffffff58ff4f8c8bffffffadff7993ff7dff8b9dffffff749a4353ffffffffff79ff6d53ff35ffacffa6ff9fff28ff5862ff71ffff71ff87ff808bff5c8ca1ffb8ffffff9fff6dff87ff4879ffb3ff70ffa5ff55ff63ffff62ff6374ffb8ffffff4da389ffff6d7dffffffff53746dff555cffffff8b58ff71ff62ffcaff7d5effffff71ff798bff74ff85ffcaffb8ffbcff7d52ffffff6dff4f53ff7d2f98ffffff53acffb0ff32ff93ff95ffb8ff45ffffffffffad404cff98ff537962ff46ff71ff9effff7980ffafffffffffff6b74b085ff62ff87ff5cff65ff52ff71ff2bffafff899affff6dff79ff8bff6539ffffff4845ff4f2fffffff9a80ffad83ffff9aff8bff53ffb8ff71a15f9bffffff5dff74ff63ff5fff39ffa19aff4dff52ff47ff8bff8e76ffffffffff9347a779ff7dff4cffffff5c9aff95ff93ffff6d80ff46ff65ffff5e4cff49ff7d83ffffffff934780ff67ffffffff47ff65a3ff67897dff35ff49ff8563ffffffff71ffa39fff4783ff8552ffffff6789b8ffff5cffffffff71a38cff8093ffb3ff25ffb1ffb8ff2fff5dff98ff7da9ffff7476ffff89ff63ff83ffffff74804cff25ff5eafffffffff4aa7ff9f98ff79ff35ffafff4cff93ff6affb3ff67ffff8083ff498bffffa5ff74ffff7480ff83ff9fffffff8b89ff745dffffff5d93afffffff5d9fff4fff4c9affff74ff5cff79ff5eff5da9ff4a6bffffff5d8cff95ff74ff79ff6bff809dffffff3395ff9fff65ff79ff8bffffac9bffff8bff65b0ffffffff9b854cff65ff529affffff79ff809b47ffff8b71ff89ffafffffffff4e4cff5cff528593ffb9ff67ffff9fff9bff95ff93ff8b83ffff52765fa0ffffffb0ff6a9effffff5d87ff82ff8bff83ffffffbcff9eb08effff9eacffffffffc1ff70ffa7435dafffffb8b3ffffffb04b627dff85ffffffffff8b4bffb0628e4cffffffff62ffbcffa38e4cffacff9858ffffff62b076ffffffff7087ff82d0ff6dffbaffb9ff62ff4dff4cff8bffff628eff95ffffffb95cff63ff5dffbe83ffffffffa78598ff8e79ffffff62bcff79ff4cff98ff74ff8258ffffff9fff5dff798effb8ffc1ff4cff584353ffffffffffff589ebc8753ff8b44ffffff7d89ffa7ffa5ffff87b9ffffff5387ff89ffa7ff76b0ffffff7d89ff87acff25ff82ff49ffffff53bc8effffff76b995ff85ffff8598ffffff98a352ffffff87ff855d79ffffff43ffb053ff89ff4aff70ff71ffa5ff7dff95ff854cffff6255ffff89af9affffffb189ffb0ff71ff85ff53ffffff855398ffafffb3ff38ff5eff76ff8bff9e9bffffffb8ffb04cff74ff98ffffffff4874ff8253ff4c85ff71ff47ffffb076ffffffa7ff9bff74ff76ff4c85ff8eff89ff52ff39ff83ff719affff8bff8ea55fffffffff5d9e85ff58ff71ffffff639eff9bffa6ffb0ffa5ffac1bffffff5f58ff71ff35ff4bff85ff52ffb3ff46ff8bffb84cff44ffffff464fff4bff79ffff4831ff35ffff87ff4d1bffff9e44ffff4839ff3453ffffffff2b705347ffffff624fff53ffbbff2fff44ff82ffa5ffafffb3ff477d65ffffffc143ffffff5fff7198ff7dff678bff63ff74ff47ff49ffbcff83ff95ffffff9aff525f4cffff5fb5ffff5f76a097ffffffff71ff85634fffff67ff95ff9e5cff20ff8bffffff52ff5ca0ffd5ff39ff5eff4844ffffffff8b52b862ffffffffff9b85a074ff47ffb8ff89ffffff9bb862ff46ff8bff835fffffffff39ff5f38768effff43ff5fff93ff95ff33ff47ff8341ffffff8bff44ff48ff83ff9eff95ff8eff4e97ffc5ffc0ff624dffff5fff85ff5cff9effff5f44ff4eff4dff623bffffff4c5fff67ffffffff67ff974b85ff9e95ffcfff4eff41ff83ffff9747b3ffffff67ffc138ff48ff85ff5cff3bff9eff41ff93ffffffffb0ff5f38768eff83afffffffff5f4fff4438ff48ffd3ffddffffffff5f628bffb397ffff9795ffff2e1aff41ff83ffff97ff85ceffc0ffffa0ffafffc49d5dffff74ff47ffffffff5ca0ff47ffb85fff6785ffffc1ff8571ffffffafff52b862ffff48ff5c3bffffff63ff4897ff8bffb3ff9b9eff46a7ffffffff5dff8bff5f8976ffb5ffffffb9b18eff62ffff8b5cff4dffffff8ba7ff97ffb3ff83ffc052ffffffff5db89eaf9fffffffffff7d4863ff5dff5f8bffbcffb9ff85ffffffa7ff715fff67ff7dffb9ff63ffbcff9fff76a0ff83a9ffffffff9785ff4c5fff4dff9bff7dff47ff836dffffff62ff5d8bff8eff42ff5eff9bff63ff85ffff4fff6affb5b0ff47ff833cffffffff5d67ff4bff5e89ffffffff4867ff6389ff5cff9bff479effff9b85ffffffc6ffb95d93ffffa7ff85ff93ff9e95ffa9ffff4fff678eff8350ffff4fff89ff52ff63ff3cff5fffa5ffffff47ffa9ffbeffb1a7ffb8ffb3ff8bff9b85ffbf98ffffff9bff525fffff9567ffbc79ffffffffff62ac795fff83ff67ff8effffff62a789ffff5f9dffff433cff4dffff83ff9bafffffffffa5a767ff4750ff41ffff839fffffa7ff795dffffff8ec1ff32ffb593ffffffff5f3448ff41ff5db3ffff79a9ffffffb18598adffffff63ff67ff8eff4cffbdff5dffff8b5fffffff8baf1fff47ffb99effc0ffadff98ffffff5f4871ff9bffffff67bc8cffffff8ebeffc4ffb9a7ff79a1ffff98ff5dffff4cff4eff52ffffffffa5b55f98ffff9bb8ffff5fff46ff5248ff50ffffff93b5ff523cffc5ffffff475243ffffadffb3a9ffffffffffa046ff52b55fffff5f62ffb3ff31ff43a7ffff525d85ffff5fff5dff52ff509effffffffff794e5fff2fff47ffbc85ff5dff9eb06bffffffff445285ff71ffffff4c85ff9eff89ff97ffafff83ff4dff6bffffff5f8bff83ff6b5d48ffff8550ffff4f8effffff9771ff79ff9eff509fffffff47ff85ff6335ff4455ffffff97ff855eff4fff5562ffffff97ff5285ffc1ff79ff5dff6bff5fffad9865ffffffb3ff6297ffffffffbe9effceacff6dffc083ff85ff74ffff6b79ffffffff5d8967adffffff6dff5244ff74ff7993ffffffffffb3b9ff9eb84cff74ff79ffaf9fffffffffafffb3ff6bb84cff79ff8ba1ffff4fff6bffacff79ffbcff83ffffff4f4562ff44ff55ff3dff5e9bffffff5f8bffbcff71ff85ff97ffff8bff6b4fffff8bb3ff55ff3d65ffffffff6267ff8b9effbeff6bff71ffb9ff9bff85a7ffffff6dff6783ff6bffb3ff5fffffffff629bff8bff715fff67ff83ff6dffff9b85acffa78cffffffffffffff93bea7ff9b4f6bff52ff65ff55ff39ff4585ff71ff67ff8b9858ffffff4fff79ffffff3563ffb9ff5fff7dff50ff8cffc0ff5d48ff6dffff5f438effff74ff4dff79ff4393ff47ff5cffffff9e6dff43b0ffff9e65ffffff58beff4dff6d98ffffff58ff4fbe6b5392ffffff658bff7dff71ff9dff53ffffffffff4ea74cff8b85ffffffffaf8b85ff35ff43ffa763ffacff7dffffff4c9d5387ffffffb8ff8c9eff9aff62ff26ffa5ffbcff3967ffffff63ff854eff62ff5dff71ff53ffffff43ff2eff50b0ff48ff58ffb8ffff8998ffff938e67ff6b92ffffffffff6748ff5d8bff9b92ff9aff8eff5376ffffffff679eff9bff85b8ffffff8976b0ffbcff93ffffffffff93b54cff48ff98ff1fff43ff52ff41ff17ff7685ff23ffbfffa1ff2b74ffb9ff395fffffffffff98ff932e4867ff9bffff85ff5d87ffffffffff52b84892ff8c43ffffff674876ffa5ff80ffffff879b65ffff9355ffcdffff53ff807047ffffffff4c48b5ff3cffffff433c87ffff48ff3cacffff879affff48ff87ff7dffac89ffffff6362ff67ff928effffffffafff8789ff4bb0ff58ff6376ffffffffac9eff7687ff8e52ffffffff92ff766a435dffffff4d2bff43ff1fffff85b5ff2dffffff264374ff98ff39ff675fffffffffff429585ff8bb5ff3cff93ffff4c8eff5dffff4c76ffff856553ffffff53ff8587ffffff485d92ffff5dacffff87ff9b89ffa5ff55ff70ff764797ffffff67ff8b48ff80ff65ff93ffffff9293ff8bff205dffffff9293ffbb95ffff7652ffffff8b806bffffffff475285ff67ff76ffffffff415285ff7674ffbbff80ff8b5fffffffffffafa785ff765dff4bff95ffcbff82ffb8ff63ffbcffff5fbaffbbff4c97a059ffffff5d44ffa0ffbcffffff5387ff4f65ff49ff5fff74ff79ff38ff4cffffff87ff85b8ffa095ff6dffc0ffffffff65ff7097ff59ff43ff5f9effffff97b0ffffff38ffbcb0a3ff5fff52ff9fffc0ffad62ffffffff709e8bff3dffadff835dffbdffff706dffff39ff539dffffff705379ff5cff768effff42ffb0ff9d80ffffffff9e5387ff71ff8547ffffa3ff799bffffffffa39787ff89ffff85ff97ff539eff71ffc5ff80ff62ffffff7197ffffff5d97ffa39effbbff9fffffa780ffffff97ffa7d062ff48ff41ff4a8bffffff978bff9579ffff71ff85ff62ff74ffc5ff80ffadff709bffffffff80ff79228bff53ffa05fffffffff8074896dffff80ff97a998ffffffffffff629871c18bffffff629885ffffff59ff6376ffc6ff98ff47ff5f48ffffffffa54b8541ffff638effff5fff6279ffff9ba1ffff62ff85ff765dffffbd95ffffffffffa7a54162ff9bff5dffbc6bffffff985fff63adffffff768bff6bffafff79ff9b9fffffffff4162ff76ffa0ffb0ff3bff6aff3dffff9763ff5dff5c85ff89ffffff985fadff9fffcfffffffacff76859dffb9b3ffffffff858b45ff76ffffff858b41ff47ffadff9b44ffffffffffff628b98ff8e2eff764fffff634cffff857953ffffffff5dc1ff98ffa0ff79ff6bff638bff8ea9ffffff5f85ff98ff506dffffad8392aaffffffffb853ff9570ffc0ff4cffff95ff83ffffffa38362ff52ffafff55ff9fffc0ffb2ff4fff50ff6bff798eff8bffa0ffffff5dff9fffa3ff6374ff79ffff5dff95ff74ff7962ff83ff9e8cffffffff5cffa0ff6bff537485ff6aff83ff769affffffffffffa9b8ffa547856bff76ff63ffff76ff52ff63ff14ff50ff6dff55ff3dff85ff4fffffff6b9effa7ff76ff5fb0ffacffbcc4ff8392ffffffffff4c6b74ffacff79b0ff83ffcfffa0ffffff6b859aff46ff38ff97ff76ff9effffaf92ffff5fffc1ff85b89bffffff8770ffffffff934f53ff5fff52ff4cff9eff488cff46ffff838effff536bffffff795fff74ff9e62ffffff9e4cff6aff7938ff50ff76ffffffffffff624c6bff5c40b0ff709affffffffffa75dc483ff9b92ffffffff9b5f74ff76ff5dffa3ffff5f83ffaaa0adffffa7ffffffff63ff5d47ff4e40ff3cffb5ff2070ff62ff5fff2dff39ff50ff4fffffffffb24f7448ffffff82ff974fff7942ffffff6da7ff97a9ffffffff9b79ff974fff70ff6bff9e4dffffff4dff85a7ff79ff9749ff95ffffffadff6287ff9bffffffff4fff526293ff9b79ff9effa9ff5eff46ff9545ff55ff3dff8bffffff97ffa785ff62ffcfff22ff55ff8b9298ffffff8b4fff6bffffff7082ff74ff5fff9e53ff3dffffffff987087ffa385ffffff5fa725ffffffff5fff9ea7ffaf5dff8592ffffff9e53ff9247ffffffff4887ff5f9e4cffffffff5e6bff529eff74ffff9e87ffff98b2ffffa3ff8bb6ffff529aff32ffff5238ff34ffacff8e62ffffff9eb0ffff6292ff34ffff62acffff534dffff5f3bff70ff839bffffff7053ff52ff4cff62ff4d97ffff6255ffffff455dff53ff62ffffffffff70538e5dff85ff9aff6240ff6affffff9e6b47ff92ff559f65ffffff8353ff47ff62ff6bff65ff5fff52ffff624cff82ff70ffffff5349ff46ff5298ffff53ff6bff5f9bffffffff975f85ffa3a0ffff62ff65ff6aff838bffffff505d554affff8cffffff9dff439aff8cffffffff83ffac9a74ff7945ff3dff7640ffff83c4ffff9eafffffff654f8bffb8ffffff9e53ffa3ff93ff5d82ffffff5f79ffffffff93a7794dff6dffa5ff52ffff4dff45bcff70ff22ff5effffffff4da78bff5365ffff4d3dffffff4da797ffff979bff48ffa998ffffffff4f98ff9f6bff8bff9effa9ff97ff53ff8392ffff4dff655558ffffffff4e4c3bff45ffffffff4c5397ff5fff47ff48ff452bff4affff4cff63ff623dffff92ff53ff4c43ffffff85ffb5ff97ff92ff98ff385fff5358ffff53ff87ff92ff5fff6a8bffffff63ff8bff9b92ff9eff40ff9a76ffffffff525f4eff76ffff97ff5d43ff4aff8cff3dff8ba0ffff8e555991

private lemma ok3 : checkCert 0x200000000000000000000000000210004200001000000000000000000001 0x10000010412010c5049040040000000000000000000000 7335 10 code3 = true := by
  decide +kernel

private def code4 : ℕ := 0xffff44ffffff80ffb1ffa28dffa9ff8cff63ffac5dff29ff9bff40ff50ffffffffa3808dff40ffffffffffad8367bca2ff7dffac45ffffff8dff44ff8c67ff83ff73ff7dffc5ff9b51ffffff25ff4fffa2ff5063ff7b41ffffffa38dff9b95ffff9bff9785ffff8fff8dffa2ff8cff11ff83ff95ff7379ffff67ff6392ffffff8facff636affff63a6ffffff638056ffffffff4f7645ff6334ffffff76ff671bff30ff53ff636dffff30ff83ffb1ff63ff7dffffff5dff4a7d34ffb2ff0cff53ffffffff473d63ff58ff67ff7bffacadffffff8063ff539bffffff7b80ff5832ffffff43633bffff6aff8d8bffffffff6d63bcffb2ff9bff6a56ffffff639b85ffffff8b47ff67ff63ff53ffac71ffffffffffad83c8bc40ffffffffffa29aff6a5dff63ff18b6ffac97ffffffb9acffbc92ffffff6dacffbcff58ff67ffb2ffffff83ff58ff5e5dff53ff4380b3ffffffffff4363a76dff5effacff9241ffffffff6aacffa3ff58ffb35dff7dff7bff9fff45ff9bffffff63d0ffacff9bff6a6dffffff63ff92bc40ffff6771ffffff6d6aff79ff92a9ff568fffffffffff436747ff71ff3235ffff43ff67ff5640ffff473bffff4363ffff4773ffff73bfffffffa7bc34ff5effffffa2ff4574ff92ff6d4fffffffa780ff71ff6d97ff8b5fffff6dffa3ffffbdffb2ffffff74adffb2d0ffff4580ffff7197ffa7ffffb2a3ff92ffff638fbcffa9a1ffffffff6745ff63bc4cffffffac5dff71ff80ff9bff8dffa2ff58ff3095ffffff63a3ffffff63ff92acffb6ff83ff79ff8dffa7ffff6da1c8ffa2ff308cffffff4c67ff6dff83ff71ffc5ffbcff73ff41ffff83ff6dff7363ffffffff8f6d63ff67ff58ff97ff87ffffff6d63ff67a9ff4fff73ffff7195ff3bffff87ff6d6a18a648ffffffff9aa9ff5867ff91ff28ffafff9cff50ff5effffffffa7ff977dff8367ff5fffff5fff5d58ff28ffffff2e5350ff41ffb38dffbdff73ff6dffff5f40ffffffa9ff5f80ff5dffb8ff588cffffff8b79ff978fffffff414cff44ff50ff6dff40ffffff3580c0ff9dff49ff28ff8cff9c63ffffffffff5dbc8dffa967ff73ff63ffff6350ffbdff9cff28ff4042ffffff63ff408fff83a6ffffffff8fa95fff67acffffffffff80ff50838dff8cff8f67ff73ff6dff4051ffffffff7bff5f8db8ff8cff40ffac95ffffffffffff7d634356ff79ffa2ff40ff73ff652eff4affffff832eff40ff6545ffbfffffff5639ff40ff65ffffff4065a2ffffff67568fffffff432e2bff6353ffffffff63652eacffff56ff53ff79ffffffff4350ff53678dffffff4c638fffa6ff58ff8bffb8ffff538cffac49ffff43ffffff3953ff4aff50ff3d2eff41ff3bff87ff17ff34ff4042ffffff9cff4953ff63ff0cffa6ff41ff34ffffa640ff56ffff674cffafffffff4c8045ffffffff678dff63bca732ffffff39ff5042ff3dff3bff4c4fffffffffff4f39ff40ff1cff43352effffffff63ffa2bc8032ffffffff40ff39582eff32a1ffffff8c79acffffff4535ff32ff8018ffff3217ff9cff44ff345fffffff4c5fff67ff8dffb6ffc3ff93ffa7ffafff8fff4095488effff83ffffff8bff8d8cffbcff83ff76ff715fff45ffa3ff49ffff435dff44ffff47ff8342ffc4ff5effff8bacffffffbc7dff476affffff8d80b8ffffffff47588bffb892ffffffffb88d5fff63ffc8ff85ff8bffffff8363ff5d8cffffff836342ffffffa28387ffffff4c5f6dffff79ff6324ffff79baffffffffff7139475f58ffff79acffffffff5d63ff715fff2fffb8ffff5de1ffffff7b5f8dffffff475fa9ffff5da7ff4592ffffffff8347487dffffffff85ff712647ff40ffffffa24758ff5effff7180ff2fff3bff5d4f9dffffffffffff9d80ff83a25fff6dff92ff79bcffacffffffff7192ff6ad3ffa9ffbaff79ff80c8ffff63ff5fffac9a93ffffa9ff71ffffffa9ffa393ff4380ff2fff6dffb8ff5851ffffffffff8d39ff63ffb847ff5dff44ff5e80ff6dff51ff40ffffffff8558acffb8ffa292ffffff805f4cffffffff63a793ff928397ffffffffffffa780479763ff5fff41ff6dff79ffffff83ff7d5dff5891ffff8c8bffff5dbbff4565ffff63ffacffffffff79ac48ff809affb38fffff58ffff45ff432eff10ff44ff49ffffff44ff3b63ff4342ffff5fff634fffff5fff8dff2251ffffffffffff2132415fff63ff49ff5180ff764c8effffff718cffffff718cffffff5f7b8dff8748ffffffffff7139475f58ffff71ff5851ffff7180ffffff6387ff5fff9297ffff5dff4fff63ff5fff8dff879affff9765ff8fffffff4c5fff5effff5f63ff51ff65ff8d8effffffff7d63ff2643ffffffff4348ff936347ff41ffff5dff4f6dff58ff65a3ffffffff8d4780ff5dff41ff5fff8fff93ff6dff51ff40ff58a9ffffffffffb3a28c87ff97ff8fff7b85a1ffff63ffff32ff5f44ff5effffff93ff8d5fff63ff8fff7dffa3ffcc80ffffffff80ff97475f58ffff63ffffffff2f63ff41ff47ff5fff581643ff49ffcca1ffffff43804fffff446affffff4963ff4fff5f71ffff63659cffffffffff3083ffb843ff4fff42ffc8ff80ff79ff2e5dffff435fff24ffffff21414cff58ffffffff9dffa135ff3971ff43ff41ff40ff91ff8747ffffffffffbb855fff8bff83a2659fffffffff35ff9d4763ffff635dffa7ff87ff2fff4fffffff65ff4763ff7bff51ff5eff9d80ffff63ff5dff51ff8eff22ff7640ffffffff5d4063ff85c8ffff4758ffffff65638fff6d99ffffff9d51ff6aff40ff83ffc0ff24ff2eff73ff79ff4cff58ffa7ffff8365ffffffa15f8effafffffff795fff93ff8f8d95ffffff8063ff71ff45ff5eff6affff92ff4cff5fffffffffff8d4c515f80ffacff42ff24ffb6ffa3ff6affff7bff7140ffafff45ffffffff4c805179ffffffaa80c99dffffff515f93ffffff927958ffffff354c6dffffffffa1ff58854765ffff63ff4f99ffff80ffac9c9b52ffffff8cff73ff87a2ffffffff8da280ffacffffff8d4350ffff306aff4093ff7bffffffffffffb32e5f80ff958dff65ff87ffff639cffffff8d67a7ffff9c8fffff6732ffac8effffff8e8fff71ff74ff8cff39ff40ffc0ff76a6ffffffffffff63ff5fbca2ff9d52ff76ff91ffb1ff53ff9aff49ff71ff9c80ffa7ffc8ff74ff93ff8f97ffffffff67ff638e80ff26ff76ff95ff5fff10ff51ffa7ff6aff71ff8dff8fffffff4cff5280ff50ff4093ffffa67bffffff87a285a1ffffffffff63ff93bc48ff8fff7b5292ffffffff5f48ff34ff92ffffff7648ff32ff95ff799dff3dffb6ff93ff9cff6a52ff50ff659bffffff634cffffffff21ff8035ff4063ffff977bffc8ff95ff7352ff56ffa69959ffffffffff63997bff2bff40ffacff4a67ffffffff8d5dff9947ff6558ffffffffff2e676558ff63b1ffff8dff638effffffff6599ff8e6795ffffffffff478dff502b6793ffff4741ffff8b9bffffffff67ff7d2e47ff635effffffffff478b73ff85ff6758ff5effffff6765b1ff8eff63ff2fff56ff345fffffffffff8547ff655fff7dff8758ff49ff56ffffff5f58ff93a7ffff6595ff2fff5991ffff9bff63ffff3bff99ff74ff42ff91ff6392ff40ff49ff3dff8effa34fffff5fffffff7dff7445ff49ff3dff2f2eff41ff8fff8effcaffff7bff65a6ffff71ff8d9cff63ffaaffff5f4fffff67566dffffffa347ff42ffa5ff45ff9cff59ffbcffffffff41ff39ff63475fffa5ffbcff6dff318dffffff4773ff8751ffffff856399ffffff472eff42ff1fff2fff8fffbaff597bff4fffffffffff417b47ff515fff8fffa9ff26ff6dff5effff426392ffffffff4785ff6d659fffffffff5f8d5eff92ff8bff58ff63ff26ffa3ff6d93ffffff475fff65ff85ffff9d41ff9fff87ffa2ffff5fa9ff93ff59a1ffffff5f9dff85ff87ff80ffffff5f589cffb1ff6dffffff63474fffff9ca3ffff63a9ff73ffff9cff65ff5eff92519b5298ffffffff634392ff83ff67ff87ff6dff16ff32ffff925fffff6a4fffff5dff3635ff73ff56ffffffff437430ff76ff47ff26ff56ff8c48ffffff7436ff30ff34ff9250ffffffffff1a6743ff6d6aff56ffffffffadca83ffffffff326aff74a7ffadffa59aff47ff41ff31ff85ffffffff8f6dff3274acff8c48ffffffff8f676aff83ff7450c8ffffffb274ff34ff52ffff7430ff87ff8eff41ffa398ffff32ff26ff50ff9842ffffffffff839dff92c040ff30ffff9d98ffff9835ff71ffa551ffff74ff51ff8cffff7498ffa3ffc0ffff6792ff8395ffffffffb1ff87c3ffb3ffbdffbaff93ffb2ff519dff8fff85ffffffffd69dffa3ff9a87ffffa3ff67ffb18fff31c0ff8effffffff953010ff56ff488cffffff85ff34b2ffb6ff40ff16ff52ff8e98a1ffffc8ff9aff83ff98ffffff357bff6dff74ff3117ff51ff85ffff7bff85a1ff9599ffffff8d6aff74ff48ff98ff52ff71ff7bff42ffff98ff74ff6a47ffffffff8b497499ff51ffff5292ffff9873ffffffff8774ff7bff51ff43ff98ff8ebca1ffff6a8c59ffffffff48a1d6ff20ffff48acffa9ff74ffff8dff9dff4fff5298ff429bffffffffffff764f6dff1affa5ff7b8fff506affa2ff29ff63ffff6747ffff9285ffffff30925fffffac35ffff85c4ff24ffff48ff3074ffffff8f74ff83b1ffffffff74b2ff9a4856ffffffffad5d43ff35ff74ff7bff0cffa9ff76ff859dffffff836dff5f51ffffff6792ff7459ffffff6dff7b6aff63ff7499ff73ffff56ff74ffbaff59ff9dff92ffffff3244ff488ca1ffffff6dff5292ff83ff74ff6a9bffff6795afffff8fff93ffffff8f74ff6aff32acff8dffff36ff40ff3450975cffffffa7ffa2ffa5ff91bcffffffffbca77bff6dff8f8dffffffff9dbc7bff6dffa2ffb892ffff7bff4c9affffffff8fff7ba548acffffff324fff41ff44ff47ffb16affffff524779ffffffff6a9dff637bff8eff6d99ffffffff8f63ff47ffb15265ffff7bffb195ffff474affff9258ffff3dff4774ffff7bff74ffff3d63ff93ff4aff6dff8eff95ffffffa763ffb1ff6765ffffffffbc4792ff655898ffffffffa763ff7398ff8eff4fff3bff83ff939cffffffa998ff8e51ffffffff8032ff6aff654722ffffff8063ff47ffffffff358f63ff67ff8cffa2ff99ff80ff9548ff92ff71ff73ff79ff74ff5cff6a59ffffff65ff932fffffff6598ff9363ff79ff74ffc9ff9fffff4aff6547ffff476affff1bff47ff631cffff744fffafa6ffffffffffff528d638fff4f3dff51ff6dff4aff9fff74ffff3647ffff4495ffff425cff79ffffff41ff4730ff2fff346a43ffffff635dff95ff65ff41ff47ffff8f80ff79ffffa6ff71ff95ff794fffff91b885ffff52ff65ff43ffff9363ff9dffffffffff7444803dff4c2fffff43ff476affffff42523bff95ff4fff5c9bffff91ffffff4aff71bcff43ff63ffacff99ffff437bff9dffff43ffbc6aa7ff34ff35ff59ffb1ff92ffffff8348a6ffffff71ac85ffff63b8ffffffffffb9ba80ffa6bcff9cffb88fffffff8fff71ff80b89bffff804fffffffff396abc5cff749755ffffff48ffa276ffffff5dff8db15cff8bffffffb1ff71ffad3552ffff8dff67ff5d49ffffff91ff93b340ffffa77bff9affffffff6d67cfff7bff9fff9aa3ffff9cffb1ff8bffa3ff91cdffffffffb367ff47ffacff525dff4fff41ff5effffff446aff8d7bffffa93bffffff414363ffffff5d435fffffffff3d5d44bdffffff41ff5dff4463ff7bff4574ffff63ff67ff49ff42ff30ff44ffbbff71ff45ffffffff367b6aff74ffa3ffdaffb3ff63ff8dffffff6a67ffafff74ffd3ff41ff6393ffffffaf74ac5dffa5ff5f5cff398fffffffffff8f8d63ff6736ff42ff4aff29ff9dffc5ff73ffffffff4267ff6383ff5fff3bff3248ffcaffffff637bff43ff5fffffff637bff5f8d52ffbd80ffffffffbcaf93ffffffffff745dff633d93ffa3ffffffff8db6ff48ff52ffb39380ff9da7ffbdff8bffffffff433da38fffffffceffc65dac97ffffffffff834548ff6380ffff63ff5fff41524cffffffff63ff6743ffbc8fff71ffffff5d435fffff5dff5c74ffffb2ffbc30ffffc67bffffff9db5ff43ffacffd4ffc9ffffffffffff6a67ff638f93439cff39ffb1afffffffff4fff43938fff5fff47ffc8ffff8fbbffff40ffb1a7ffff47a9ffcfbdffffffff71ff8fbc5d97ffff674c92ffffff4cff4792ffffffffffbaafbc8d8fffff92acffffffff6d8d93ff974285ffffffff5dff71929db8ffff83ff8f99ffffff6320ff40ff6aff24ff45ffff83ff71ff6dff8fff41ff45ff5fff4048ff4cffcaffffffffa3ff936743ff74ff9dffb1ff71ffffffff498d8fffb3ffffffe092ff6abaff8bff45ffc8ff26ff74b2ffffffffffffa76dbcff74ff44a38f9aff73ffffff91adca5cff9956ffffffffff52c6ffbdff5c5dff5fff71ffa38fff9dffadffffffffc6975dff71ff5eff5fff9cacffff93ff83ff5fffffffffad9dc67bffa9ff5effb892ffff5c99ffff56ff836751ffffff8da7ffa2ff71ff35ff9dffbdffafffacffffff5f93ffac67ffffffffff67ad439dff93ffb1b3ffff43ff4fff71ff5fff67ffaf51ffffff8f5cff93a3ffffff5c518595ffff5dffffffff4cff5d5f52ff5c92ffbaffd0ff9cff55ffc5ff49ff74ff41ff63ff76ffff9dff9380ff73ffffffff5c8dff9cff48ff9267ff5f95ffffff52ff8093ff5c51ffff80ff9599ffff6aff805659ffffff9792ffa7ff9fff91ff95ff8bff5965ffffff9267ff6dffbaff5fff2eff56ff80ff5effffffff479248ff45ff26ff3dff6dff4252ffffffff5f8d80ff5c51ffffff959373ffffff80baff56ff8549ffffff425263ffff63ff52a3ffff674fff7498ffffff8fff83ff5667ff63ffff7644ff59ff9cffff4cff4520ffff4cff4595ffff633bffff974fffffffffa95d8fff47ff95ff6affffff836db3ffb1ffffffff565d83c5ffff562effff5641ff5effff8f63ff5943ff73ff74ffffff6d93ff85ff63ff49ff56ff4a98ff51a6ffffffffffff67b18dff30ff6a5dff47ff80ff73ff83ff1bff24ff45b6ffffff71ff6db1ff43ff8fffa3ff4aff30ff7bffbdff9748ff51ffffffff566dff9543ffffffffff63a3ff6d43248dffceff73ff31ff71ff9dffcdff35ffffffb243ffb1ff6dffffbc9dffbdffc5ff71ff3dff9793ffffffff5da78fff4174ffadffffff8fff47ff48ff201cff4442ffffff935d515cffffffffff63434493ff5cffbcff30ffff63ff6dcdff49ff5dffffffff4763a731ffff4f73ffffff9543c0ff99ffffff5d63ff6a17ffad52ffffffffff9c8fb2ffbc52ffb1ff67ffc0ffadffb592ffffff40ff63ff5dff6dff5fff9293ff9da9ffa6ffffffffb593ff95ff9dff80ff9267ff73ff9759ffffffffa63d71b3ffff95ff97ff71ff6785ffff73ff5fb8ffffff6d67ff63ffa9ff73ff5fffff5f85ffa3ff4f98ffff7bff52ff6365a1ffffff67ff598fffa1ff95ff35ff6dffffff554483ffff83a2ffff6a29ffff8fff5645ffff5dc5ffffff47a380ffa6ff85ffffffa1ff8fff8343ffa6ff56ff91ff5eff85ff95ff73ffb1ffff9affa25948ff4179a0

private lemma ok4 : checkCert 0x200000000000000000000040000210004000041000000000000000000001 0x10010c5059240000020000000000000000000 5463 8 code4 = true := by
  decide +kernel

end Green14Proof_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact Green14Proof_H1.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, false), (78, false)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H1.ok0
  · exact Green14Proof_H1.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H1.ok1
  · exact Green14Proof_H1.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H1.ok2
  · exact Green14Proof_H1.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H1.ok3
  · exact Green14Proof_H1.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, false), (77, false), (105, false), (84, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H1.ok4
