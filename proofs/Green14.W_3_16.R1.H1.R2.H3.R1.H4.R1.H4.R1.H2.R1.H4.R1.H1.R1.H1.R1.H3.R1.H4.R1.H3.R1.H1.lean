import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1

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

private def code0 : ℕ := 0xffffffffff9f67ff5f5489ff52ffff67ff7170ff31ff59ff85ff7bffffff55ff7463ff79ff71ff61ffffc1ff85ff9dff54ff435fffffffff4d6aafffacff70ff4affbeffb0ffa3ff838bffffffffff61af8dc1ffc2ffbcffa7ff55ff73ffaeff9dffb9ffacffabff76899bffbdffb3ff65ffffffffffaabbffb8afffbdffcaff71ff83ffb3ff2aff4e52ffffacff47ffbdff4aff4cff83ffb3ff3bff59ffb070ffb6ff67ffffffffffb5ffaf48ff54ffbcff4cffbed0ff4eff6852ffffbcffb0ff74ff4aff2effddff4cff8b70ff76ffb6ffff47ffa3678dffffffbdff4ec6ffcaffb6ffffffc1ffbd65ff63ffb64dff71ffe2ffa3ffff63ff65ff67ffafff9fff8dffb654ffd58997ffffffffff7b65afff63ff49ffa3ffb5ff7389ff9dff61ff79ffff97ffb0ff3bff9f70ffa9ffff9f83ffbcff54ffff978599ffffff83ff6769ff4dff97ffbdffff832cff5fffffffff59707bff69ff5fff79ff61ffffb6678dff99ffffff6165ff79ff678595ffffffffff472b69ff30ff634cffffffffff97ff4e6330ff5925ffffffa94cff4e61ffff35ff3f89ffd0ff73ff67ff20b5ff9fffffffffff97bcff74a7ff89ff954ca3ffff4affa31cffffffff7bff8d597052ff2affb6ff76ffffffff765f61ff43ffa3ff67ff97ff63ff20ffb0ffff4cff4db2ff8bffd0ffcaff4aff5244ffffffffff525f61ff69ff63d818ffacff68ffffffffff43b38347ff79ffacffabff97ff89ff31ff20ff99ff73ffff89ff67ff4aff68ff20ffffffffa779ff83ff2eb5ffa3ff766942ffff7bffffffffbc5fff618dff79ffb3ff97ff7bffffff5fff4735692effaeff67ffffff59d4204cff2aff4effffffff83ff4347ff4d2effffffceff97b3acff95ffabff20ff8d6a48ffffff5274ff83ff67ff97ffff83b0ff99ff4affffffff8d5fff8369ffa3ff55ff52ff71ff73ff8bff67ff79ff9fffffb0ffbcffc7ff9f97ffb2ffb31fff59ffffffff7197ff838dff8bbbffbd5493ffffffffff49ff5fb0ffa0b25dff41ffffffffff395f4961ffffffffffbc474cff3cff4a22ff6aff43ff62ffa167ff53ff4280ff74ffffffb0ff6affbc5fff58ff2eff48ff4cff53ff42ff83ff61ff74ff6dffa69fffff53ff61ffffb363ffc6ffb1ffbbffb2ff6dffff61afff31ff85ff69ffffff47ff89ff5cff711fffbbff6dff53ff6267a3ff59ff79ffffffffff6d8dff837ba0ff58ff61ff9dff8bff74ffffff69ff6183ff7bff6dffafff8bffff7bff54b3ff20ff27ff5cffacffffffac7bff83ff5474ff71a3ffffffa6ff9d71ff8bff53ffc6ff5eff5fffffff5faf7bff61ffadffe2ffffffa66dff61a3ff47ffffffff7bac70ffff6958ff9fff39ffabffd8ffadff52ff5eff59ffa0ff5fff6174ffffff59706aff854fffffff5869ffff404effa4ff45ffabff8dffb1ffffffff4e40ff48ff68ff43ffbcff4bff5eff58acffffff624f6dff53ffffffffff365547ff4fac5cff65ff5fffffffaeffafff4eff3474ff42ff6dff68ff5c52ff4cffa77bff6affffffafa1ff8bffb6ffa6ffbbffa7ff8dff6affffffffff4b4eafffadffaebbff7bffa4ff8dff5cffb6ffff52b2ffff40a0ffa75f85ffffffff658b53ff43ff4bffa0ff74ffffff6dff65ac7bff6aa379ffffacffbbffaeffb2ffa5ffa7ff5cffb6ffb3ffffff6a61abff3bffa6ffff706dffffffffffff544cbc5883ff74ffacffff47ffaca6ff6aff4bff63ffb3a3ffffffff836970b0ff59ffbfffffffff40ffa361b0ffff4758ff2cff9fffd5ff3bffa1ff74ffadffffffffa53f61ff6d70ff4bff53ffffffb09d5cffd862ffff6a6887ffffffff8db247ff59ff42ffa1ffb3ffffb26aff55ff87ff79ffa5ffa7ffbfffffff6145c0ff9fffffffffff8d794c5fff63ff61bcffffff6ac04eff68ffffffabffb179ff6158ffff597bffffff4743ff79ff8dff6aff4fffffffffff478db2ffae83ffb0ffbbff8761ffffb353ffffffffff4c47438dff4fffb3ff3dff61ffafff7bff6263ffff6a71a3ffffff47ceff62ff59ff55ff36ff4aff44ff52ffffffff477b6942ffb9ffaeffbcffabff4eff68ffffffffff69615fff4f3cff52ff4effabffdeff4bff55ffa3ffdfff42ff36ffa1ff87ffbcffa06aff53ff9fff71ac809bffffffff5fffa147ff5467ff62ffb5ff53ff42ff70ff9fffa7ff5eff52ff55ffff70bfffffff3d6d71ff4dff59ffadff61ffffff4c67ff61ff5fff55ffffffbc4cff3dff42ff53ff7b52ffa1ffaeff58ffa480ffffffffff5e414763ffffffffff43484cff54ffbbbc67ff68ffd5ffff8061ffbfff2cff9dff53ffffffff486754ff71ffcdff53ffa76dff20ffafffffffffa7b06dff67ff6162a3ffffff5862ffffffffc7ff4347a0ffbcff9dffadff58ffb0ff3dff54ff71ffffff5fffa1b25cffff4252ff62ff4dff615dff70ffa9ffffffb367ffa1ff5fff47ff4fffc7ffcbffafffa4ff68ffb0ff5dff9dffffff89ffb3b5ff69adff5cff4dffd8ff53ff5287ffffffffffb34c61ff7bff89ffa0ff5522ff4fff48ff17ff4effffff4fff61a0ff9d52ffa4ff58ff438083ff8bffacffffffffb0aca1ffa7ffc1ffffffff3cacff8d70ff5862ff52ffffff59acffffffff9bac59ff83ff5cff52ffcdffb2afffffafff67a9ff4cff58ffa7ffff47ff59ff52ffb58bffffffff52ff40ff48ff584f69ff4bff43ffbbffd0ffdbffffffff40ac70ffb0ffb2ff5c6dff30ff25ff68ffff40ff623fff4cffa9ff59ffffffff48bccfffb0ffb9ffbbff2fff5cff4c67ffffc4a7ffd7a17bffffff4755ff4fff67ff52ffffffffbfa1ffbcff4469ff62ffafff52ff67ff61ff8bff4eacff54ff5880ffffffffff69807b47ff53ff6da379ffffff45ff59ff68adffb3ff70ffff44ff30ff3cff54ff5cff8dffff59ff89ff5fff9fff69ffd7ff63ff31ff2cff8dffff4368ad5dff55ff4dff52ff79ffffffff3f5f61ff52ffe0ffe4ffadff4dffa1ffa4ffffffa4ffafff63ffd1ff2eff793cffff5967ffbbffbdffc6ff55ffabff4bff36ffa0ff68ac80ffffacff5fff6771ffff5f6dffffffff4369ff4cff71ff67ffaf89a36affffffffffff48acffa970ffa779ffadff9d69ff5fff61ff62ffff79ff6130ffff523cff6aff63ffffffac53a3ffb6ff24ff54ffe0ff6dffffffffff6a4e63ff53a3ff7bff69ff9bff59ffd8ff5eff61ff5fffacb0ffffffff305dffa7a3ffacff54ff6dff83ff5fa07493ffffffff4fff5f4879ff9dff53ff55ff4cff68ff04ff9fff30ff4affff4fff5f61ffffff53a770ff39ffffffff9383ff5fff9f7bff58ffacff6aff85ff65ffffffff83a9ffd5ff9dff5cff93ff61c7ff9fffafff6affa7a3ffffffff9bffadff5dc77bffafffa7ff55ffa5ff58ffffff52ff5cad5fff41ff6579ffff9bff5fc5ff3947ffffffa7a0ff48ff93ff70ff58ffffffffafffa947a7ffffff61a0ff4883ffacff69ffffff93a7ff63ff5eff6dff4f53ffccffff5358ff4cff65a3ff9fffffffffff936947c7ffafff9fff9bffffffff47ff8d48ffa0525fff30ffffff49a3ffaf637bffffffffa79f5fff9b8574ffffffff4d5f6aff79ff74ffffff79ff5dafff4fffffffff3079525fff53ff8bff497bff5eff61ff65ff8559ffffffff6d79ff5dff6130ffa5ff20ff5cffacffffff9bff47ff53ff5d79ffa3ff6dff61ffb1ffa7ff49ff9fff8370ffff74ff70ff6158ffd4ff656291ffffffffffffff497b59a0bb67ff61ff9bffffffa567a3ffabffbfff9fffc4ff5eff39ff58ffa4ffffb0ffa0ffa5ffacffffff5fff59ffadff17ff85ff23ff55bbff9bffa7ffff4fff5c62ff31ff58ff437bffff4fff5993ff68ffffffffffacb0ff4c5c7bff5fffa5ff2eff6167ffffff6167a3ffffffffff597bb5ffadacff85ffabff9bffa3ff68ffc4ffa7ff58ff5f53ffffff61623979ffffffffff5255ffa77bff4fff40ff5cff85ffa0ff30ff39ffa3ff4b79ff5dff89ff71ff61ff9f42ff87ffffff67ff5961ff4dff27ffa0ff43ff39ffb6ff41ff68ff5eff91ff53ff5fff5265ffffff3bff8067ff9bff71ff49ff52ff89ff41ff87ff65ff55ff5cff54ff4dff42ffc5ff4bff39ffff67ff5f85ff916affffffff5542ff4fff5eff6279ff9fffabff30ff1dffffff85ff559f65ff4cff8dffff69a7ffffff629bff7bffffb58dff36ff935fffff9d39ffffff65858774ffffffffffff68ff806743b2ff85ff4bacffffff4bff5f8574ffa5ff53ffffffffffacff5c7b67ff69ffc0ff85ffccffa5ffabffffb5a7ffd5b279ffffff438565ff8da1ffffa3b395ffffff52ff68ff6aff70b2ffb0ffff6a80ff59ff62ff2effffffffff65b5ffaf8bff9bffff89a3ffe0ff5dffcaffa9ff53ff4a80ff30ffb2ff6dd0ff58ffffff6179ff67ffb3ffc2ffa1ff8bff80ff71ff63ff47ff44ffdeffffffff61ff4847ffa1b2ff63ff80ff95ff4bff4fffb9ff85ff55ff44ff62ffa04cff59ff68ff52ffffff52ff59ff61ff47ff30ff34ff39ff13ffc2ff4dffb3ffb2ff71ff2cff95ffffc067ff793c6affffffff4948ff4dff35ffacff5563ff36ff4aff2cffc2ff53ff9bff59ffa1ff85ff24ff95ffb5ff39ff52ff58744eff5cffffffff6355a9ffffff4749a3ff9bff4bff53ff4dff91ffff4fff67ffa7ff49ff68ff55ffb5ff5eff52ffad79ff95ffffafff67a1ff8bff85ff59ffffffffa7a1b2ffadffacffa0ff3fffafff29ff67ffb065ffffff3f55ff63ff5eff58ff70ff79ff59747bffffffff6183ff6abcffffffb9ffb383ff7bff67b0ffc1ffaeff5eff85ff4effff7b74ff5cffffffffff528055ff6165ff5eff58ffaeff4eff53ff68ffc1ffb3ff62ffdeffd1ff49ff9dff4fff6dffa9ffa1ff67ffffff6dffa9ff674bff9b6aff5cacffbfffffffffb0ffb34aff58ffb583ffacff7bffa1ff53ff6dff67ca9f998cff7dffffff69ff67a1ffbfffa3ff2cff7dff61ffffff7bff9763ff43ff5dff62ff61ffff7b9dffffff8cc0ff58c42effafffffff67ff93ff9780ffbcff50ff7dff43ffffffff4eff43679787ffa0ff9dff30ff44ff76ffd4ff69ff49ffa3ff91ff5dffffffffff8767a1ff5043ff4bff4989ffffffff678949ff8061ff55b0ffffffa1ff5067ff69ff93ffffffff67894961ff55ff62ffffff87b5ffad58ff71ff2cff7dffa5ff63ffffffb093ff87ff9770ff73ffffb0ff7bc0ffaba6ffffffffa158ffa089ff61ff62ff50ff59ff70ff91ff52ffceff73ff53ff71ff97ffffffffff6d8c7b70ff67ffa4ffc4ff83ffd0ffa3ffa048ffffffa3ff7bb0418dff5cffffff58ff8062ff50ff35ffff8061ffa1ffffff7bff6941ff61ffffff614eff7b5fff3bffff614aff4bff99ffffff48ff4969ff4fff5fff4e2cff63ff5cffffff4967ff55ff4fff4aff58ff71ff6dffff5fff4fff8061ffff80ff4eff34ff5889ffff4e5cff5462ffa4ffffffff4943ff4eff4867ffff87ff4f63ffc9ffbdff9fff4bffff675fffc4ffa6ff99ff6dff5ca18cff7dffffffff9bffa476ff7b6dff63ff61ffffff45ff69ff5f35ff9bff4eff3cff9dff4bff44ff3bff71ff52ff61ffffff89ffb06162ff63ffa4ffffff69a45080ffffffb0ff89ffa9ffddffa7d5ff63ff99ff5fffdeffa4ff7dff52ff508793ffffffff69ff67ff62b2ffb089ff7bff70ff48ff5cff41ff43ffc4ffa4ffa5ffa3ffadffffadffb050ffabffa1ff7d95ffffffb0ff9562ff50ff70ff7bff52ff48ff99ff7d91ffffffff89a1ff55ff544fffa5ff35ff49ff6dff48ff5fff71ff7dff85ff5cff52ffffffffa389b1a0ffabff95ffffffff67ff63ff5f89ff93ffa7ff7bbc80ffafff3cffffffffff59697689ff7bff71ff49ff55ff4eff91ff70ff62ffffff896380ff35ff5fff95ff5cb0ffffffff6380ffb0ff7bff6993ff91ffbcff85ffb5ff95ffffb5ffb070a497ffffffffffafa141ff5f7bff85ff76ff58ffff9767ff4aff50ff7dff62ff61ffffffffff7d3f6341a3ffffff67ff554eff4bff50ff58ff61ff2cff48ff41ffa0ff5fff59ffa1958d4cffacffffffff9bff97ff873bff5c5fffff7bffa0ff70ff71ff80ff99ff55ffa4acffa7ffa3ffffff5f48ff702effffffff638999ff97ff6dffabff9bff9dff85ffbfffff63ff5f52ffb1ff2cff7bff95ff20ffff7bff6348ffadff71ffffff89ff4163ff7bff69ff71ff9580ffffffffffffffbc438c67a5ff4bff99ff63ffadff2cff7b41ff9770ffff5c8da1ff93ffffff4163ffffffffff69b05cff89ff1effabff9bff6d8797ff9dff45ffb1ff61ff2effffffffff61b229ff97ff99ac95ff3dffc4ffadffa4ffffffffffa38963ff6db0ff97ff83ff5cff7093ffff6dff9791ff71ffff67ff978d7dffffff7dff95ff69ff61ff9f43ff99ff6dffff9bffceffffff434eff44ff34b0ffffff63ff614880ff71ff3989ffffff9587ff97ff6785ffc0ffff9bff9591ffffff9161ff89ff34ff2aff44ff85ffa4ff2fff39ffff8926ffc4ff6dff11ff93ff30ff71ff2cff453cff8dffffff4348ff69ff67ff76ff4f20ffffffffff6795ff89ff61ff71cc80ffffff7b93a4ffff87c4ffa3ff34ff6dff54ffb0ff30ffffff6dff9989bcffc0ffffff7bbcff7691ffffff7bff67bc8dffffff4361402effffffb067ff7bffffffff8967ff7687ff4fff80ffff6da4ffbdffbeffabff30ff7193ffc0ff41ffb1ff85ffffff694f91ffffff7ba48d3dffff89ff87ff80ffa4ff95ff76ff4fff40ff2cff52ff44ffbc4c50ffff87ff97ffff67ff97ff85ff87ff45ff95ff89ffffffff5f89b0ffacffc0ffa076ffa4ff93ffffffff89ff295f404e1eff99ff3cffffff4f61ff93ff4eff39ff45ffff3d52ff41ffffffa1ff97ff9dff673cff30ffc050ffffff22ff693c4cff55ff1fff7080ffffff50875cffffffff394cff5280ff71ff85ff8dff2eff3dff76ff26ff50ff99ff1cff41ffa6ff3fff28ff55ff34ff5cff702c596affffffff69ff447bff97ff5c83ffffff9b8cff83ff97ff8dff4aff2effff4180ff6dff87ff395fffffffff9bff8cff8369ff5f4853ffc4ffffffff9753ff43ff4fff87ffffb9ff4867ff4bff73ff9f83ffffff52ff9353ff4cff5c9bff99ff61ffffffffff7bff85ff5c9bff874cff39ffc4ffb0ff9dff538cffffff529b8dff17ff73ff5d5fffffffffffff67be7bb5ffa0ffa5b2ff999535ffffffffff6a3fff80ff4e9b8cff95ff91ff4bff93ffffff4c527bff70ffff9753ff73ff8759ffffff45ff40ff59ff4eff4953ff5dff1eff30ff39ff80ff8dff55ffffc0ffaca6ff9fff4cffff5dff93ff87ff4c4fffffffff4cff4f5f9bffff8d73ff10ff5dff55ff99ff9fffa3ff93ff8361ff54ffffffacff97b0ff405c62ffffffa77bff6dff99ffadff4aff4cffb0ff9dffa5ffabffafff59ff62ff4fffffff407b5fffffffff5fac10ff485cffffff9940ff4867ffff9997ffffffa7b2ff9995ff9fff73a179ffffff41ff5f7bff89ff76ffadff30ff93ffa4ffffffffffacaf487bff9fff9dff76ff44ffff5f4cff50ff53ffff5d55ff22ff36ff0fff24bfff62ffffff835dff5f61ffffffff4c5f61ff7bff85ff43ffc2ff41ff93ffbe95ffff83ff9fff79ff5dffa1ffffffbc62ff99ff69ffffff49ff55ff9bff5969ff5dffd2ffabffaeff4bff8dffaf7bffff4853ff39ff6affffff4fa1ff9bff3bff59ffa7ff83ff9dff1cffabffd2ff69ff36ffec63ffffffffffadcfbcffaeff637bff62d88cffffb997ffffff6279ff7bff9fff97ffff7999ffc9ffabff4991ffff79ffa7ffadff5dff99ffa393ffffff5db295ff2cffffffffadc2afffa7ff83ff99ff95ff97ffa1ff6affb9ff4fff24a4ffff9bff95ffffffff4f7bff58488cffecff2cff7dff5cff4affb2ff62ac70ffffffff4bff6aff4983ffff955fff31ffa4ff91ff7661ff53ffffffff4162ff36ff79ff99ff934cff53ff5d5cffffff43ff61ff6aff55ff76ff935dff49ff9589ffff637bffffffff9b8dff93a3ff91ffff5dff6176ff2aff39ff4cff99ffff637bff3c50ffffffff5d3654ff34ff8cff4aff4cffffff5379ffa3ff49ff61ff95ff4fff5dffd862ff24ffffffd2ff8d3cff3bffbcff26ffd8ff9fff7dff5cff54b270b0ffffffff5d89b6ff61ff52ff85ff9bff95ff99ffffffff83ff8944ff5430ff5cff52ff70ffffff5f4cff4a7bffffffff5ca7ff9b5f85ffff8999b2ffffffff5d304aff4cff5cff54ff85beffffffad5dcaffa9ff59ffc2ffffffff8dff9789ff83ffc9ff5fff8543ffff5dff855cffff6aff5f61ff18ffffff637bff5d70ffff5d52bcffffffffff6989ff9543ff614476a0ffff52ff43ff79ff5fff61ffffff436169ff53ff99ff63ffffff6397ff62ff4aff41ff55ff99ff9fffff697bff59ffffff55b19bffb2ffa5ffffff55ff6369ffb1ff7bff52ff9fff5dffffb997ff73a0ff9dffffff55ff5963ff93ff7bffaeffa1ff18ff9dff99ffbfff7dffffafff4f61b0ffffff93ff9763ff7bffa9ff41ffa1ffb0ff24ff4aff36ff62ac89ffffff93ff975fffabffa1ffbeffa5858074ffff6dffffff4bff3dff592effff2eff274cff95ff10ff44ff5fffa0ff6a67ff74ff63ff31ffffff4cffa367ff63ff5d7dff50ff45ffffff5887ff55ff80ff31ff3dffafff5fffff87ff9fffb167ffc7ff9539ffffff7bffa367ff83ff6affb2ffc0ff58ff55ff63ffffff4cff5967ff3b80ffffffff404bffa167ff6aff63ff835dff5fff9543ffffff4bff4335ff59ff6dff91ff85ff2bff55ffff874cff24ff39ffffff978344ffff8358ff71ff95ffffff80ff63ff5fff6dff408cff97ffffff558089ff24ff74ff45ff8dff58ffff80ff5553bfffffffffff5583ff97ff5fff8580ff44bcff20ff53ff87ffafff40ff58ffff32ff80ff97ffa0ffff8527ff6dff53ff39ff45ff99ff34ff3c74ff63ffffffff8997ff8780593bffffffff638089ff8dff91ffc07d52ffffffffffffac629545ff9fff6aff76ff23ffa4ffb1ff99ff8dff5967ffffff67ff589fff9bff8dff955fff55ff7dff91ffffffffaf3bff67ff55ff5f898361659affffffffff4fb5936aff4dff73ffffaaffa0ff59ff79ff40ffa152ffffffb12eff91ff4758ff7dff42ff3dff61ff5effa6ffbeffffffafff9f73ff69ff63ffffb55fff53ff7dff65b3ffffff73a0ff8cff93ff9dff63ffc0ff53ff41ffa4ffa6ff50ff9174ffffffa0ffd58bff93ffafff8dff9fffb1ffa6ffff63ff8bbeff68ff95ff7489ffffffafff5fff58ff73ff4fff4e8bff93ff95ff65ff69acffffffa15cff58ff61ffffffff83ffc648ff1c4fff95ff79ff54ffffffff48bebc58ff42ff53ffb0ff392effb1ffa0ffffffff8bffa15d58ff95ff79ff28ff59ff7dff63ff44ffccff6aff39ffb1ff54ff34ff5cffa040ffff8bff93ff69ffb1ac67ffffffffff448bacff8cff4cffa4ff69ff5f61ff30ffffff894fff954dffa9ff8dff41ffabffa7ff9fffb1ff20ff74ff91ff93ffffffa9beffacff8bff93ff95ff8cff91ffff61d0ff44ff53ff9fffa458ffffffff8ba5ff5f61b0ffffffff40acc05c62ffff68ffacffffb0ffacff59ff68ff6dffa1ff6a79ffafffadffff6dff68ff40ff58c6ff50ffffadffacffa195ffffffffffff4c9559c6ffbcffb3ffbdff3db5ffffbc40ff43ffffff9b79ff95acff20ffffffa6ffacbcffbdffbbffb9ff97ffafff74ffa4ffb5ffbe58ffffbcffac50ffffffffadff6aac43ff5eff50ff53ff30ffa46848ffffffbcff3f55ff59ff63ff4bff4fff47ffaaff42ffffffbc4fff4cffffffff67314158ffaaff5eff6aff50ffd02eff3bffffffff67ac4effff73ff8c30ff32ffc6ffffff93ffa1bc58ff9d40ffffffffa1af67ffffff67ff5d65ff41ff4fff47ff42ffff47c6ffc0ffffffff5d6aafaaff45ff73ff9d40ff74ff4cffffff4826ff30ffa1ff67ff4cff502eff954389ff62ffffffafd0ffa0ffffadff59ff62ff50ffb3ffa1ffcbffbcff74ff6aff97ff95acffffffffffff8bffaf4fa1ffaeff55ffb1ff5dffc1bfacffa0ff83ff68ff65ff3bff4cffb0ffc6ff9589ffffffff9b4fbdffb3ff41ffa16d4dffb8ff91ffffffff953fff4344ffffffffff32af592fff44ff41ff5fffff5fff633fff9fff73ff27ff4bff47ffffffff5f448ba1ffffffc4afff5fff47ff83ff8bff20ff8dff2eff4cff69ffa78c48ffffff4744ff45ff3fff4bff63ff42ff4dff8dff83ff6aff24ff20ffc668ffffffff63ff5f8cff3fff47ff2bff95ff6aacff4cff42ffc640ffffffffff7941745fff65ffff6547ffa7ffb3ff73ff4dff97ff83ff6d58ffffffffff32a15879ff89ff50ff40ff68ff6dff42ff63ff6aff73ff95ff5eff55ff47ff2bffaaffb8ffffffffffffff694cff6ac0a14eff58ff8dffabffb1afffffafffb1aaff9fffff47ffb8ff3cbeffd7ff558bffffffaf4eff59ffac97ff83ffc6bfffffffff8b65ffbcff47ff5fff3fffadff79a1ffa0ff55ff91ff83ff68ffc1ff95ffffffff8b97ff915dff95ff5eff5fff68ffc1ffadffafffff5da04dffffffff8b9fb1ff59ffa1ff3fff47ff5fffffffff47ad5fff8b79ffa7ffffa095ffff5dbf8c30ffffffff5865ff4f4dff73ff48ff63ffff585dff2cff5fffffffffffbcb1ff7444ff5fa0ffc4ff4fff4effd0ffbfff4cffff9195ff83ff68ff588cff47ff9d3bffff9dffacff8cff8bffff5d5fff4cff55ffadff59ff4eff5eff6affffff59ac68ffff4295ffa7ffc6ffff95ffc6ff47ffbcff74a09352ffffffffff95ff79ac4eff62c0ff6dff42ffc6ff1cffbcffffffff934eff69ff6dacff30ff20a0ffffffff5d474e68ffffffaaff796240ffffffff4ca0ff47ff4044ff50ff4effffff5da03052ffb0ffff48ffffffff3bff364755ff5244ff95ffccff1eff2cff08ff4cff50ff0cff43ff74ffffff93d0ff74ffa1306a5c7bffffff65ff47ffaa8bff97ffffffff67ff4783ff4148ff4cffffffff69413958ff42ff3cffd02effaeffff4f62ff68ffffff54ff584fffaa6dff73ffffffac8bff8cff8dff73ff95ff67ff83ff42ff4cffc793ffffff4fffacff4758ffa0ffbdff8cffaeffb0ffffffff73584fffaa6dffff975dff68ffff5893ff9bff7dff59ff534dffb8ffffffffffaaff5f69ff54ff9bff3bff7d8bb8ff8cffffffffff8c478bbfff5fff4fffbcacffffbc73ffff7dffa197ffffa7a9ff89ff93ffffffffab93ff3fff8dffbdff4bff39ff3bffa9ff30ffbbff8cff5fffff4773ff3148ffff3f4cff4dffa7ff9fff6dffffffb8ffbdaa20ff4fffff5f4ea0ffffff9dff8bffa1ff95ff8c7bffc1ffc6ff20ff4dff93ff5968ffffffff8ba165ff83ff9dffffffffa1ff8c4f5f47ff93ff73ff68ff955852ffffffffff8ca0ff6d4c20ff3dff4eff83ff4fffbcffff44acff42ffffffffff97954c20ffffaaff95ff9768ff9fff83ff7dffa1ffbcff4f52ff625c71ffffffffff7bc2afa1ffffffff4d7b30ff62ff9dff61ff69ffff9744ff65ffff5dd5ff8dffa9aaffbdff4eff93ffa7ffc6ffffffbb7bff8bffffffff97ff5dff79bbffb352ff8bffa9ff67ff93ffffff95ffad93ff61ff71beff9dacffffff2effa1ff5fff6d7bff97ff36ff9dff8cffa9ff62ff67ff61ff9bbcffffffff61ff93ac48a4ffffff5fff4dbcffc2ffffff97acffbc52ff55ff4effaeffd4ff36ffffff52a1ffa7ff8c5dff71ff6dff91ffbed058ff5effffffc7ff79acffadff4fffccff91ffffaaafff74ffc2ffdbffff52b3ffff6595ffd4ffc6ffa7ff6dffbdffffffffafffbbffb3ff3dff47d5ff35ff53ff6dff55ffabff43ff50ffa7ff4fffffffaaafffa73bffffaaff95beffc652ffff6aff6dff55ff4cff52ffffff5f47ff6a40ff8c5c7bff5effa6ffff4fff40ff62ffff5f2eff9bff53ff71ff55ff3dff65ff26ff30ff58ff4dffff3052ffffffffff52b35fffaf47ffff52ffbeff4dff4479ffc2ff71ffabff55ff58acff5effa68bffffff47ffaf52ff61ff5dff8bffb5ff3dffabffe0ff5cffbeffff524effa6ff5eff55ff62ff4cff6dffff4e4fffa563ffffffffbe7940ff30ff4eff50ff6dff95ff6167c0ffffff71ff8cff20ffc5ff55ff6748ffffffff5fadffb3ffcdffc5ff65ff7148bcff63ff36ff6dffffffff3b5fff4752ff4fff74ff36ff42ff79ff55ff1cffffff71bc67ff6354ffffff7bff71485cff5eff4cff40ffffffff5cb5ff911fff39ff8bff2cffbdff6dffb3ffffff975fffc6ff8bff67b1ffff5f40ff9530ffffff6597ff41ff5dffa7ff95ff5fffffff8d5f74ffff5fffaf47ffffffad95ffb1ffaa5eff28ff79ffffff5d6dff40a644ffffffff9b79acffa6ff6dff40ff4cff52ff744ea0ffffffff5f67ff9bff91ff79ff5dff4fffd5ff9561b885ffffffff52b8ff5d44ff73ff62ff95ff79ffb0ffffa683ff41ff8cff4fffffff97ff9589ff6dff79ff8cffb0ff24ffc0ff73ff91ffffff5993ffff5dff73ff95ff4fff8361ff8cff6dffffff4f6139ffffffff5d61634dff53ffffff638cffb8523cffffffff9348ff6167ff91ff52ff83ff8cff4d58ffffffffb86348ff58744effffffff6dff67a158ffb0ffffff65acff97ff4dff58ffb0ff4fff93ffb5ff35ff9bffa6ff9dff53ff55ff6dff91ff7379ff59ff50ffffffff4d6dff41cbff83ff65ff79ffd4ff73ffb9ffff4dff5268ff71ff59ff5effff5cb0ffa7ffbfaaffffff5cff89ff65ff4dacff85ff52ffbfffa795ffffffff59af52b87bffffff67ff83ffaf61ff6aff54ff4dff7bff48ff5cff52ffa4ffa1ff8c9f9992ffffffffff7d5d408bffa3ffffff7db0ff6887ffb9ffa5ff55ffffffff63a7ff7d5d91ffffff7dff588bff91ff70ff5eff69ffff8bff7bff70ff76ff3cff58ff5f4fffffffff62a34fff5eff5887ff73ff55ffff42804dffffff8bff3cff704fff58ff73ffa6ff5eff6739ffffffffffa36954ff3c4fffff765effa0ff1eff4bff3bffccff2cff30ff4aff73ff67ff55ff40ff5889ffffffff679f85ff9bff59ff91ff7bff69ffffffff85672eff4aff80ff87ff5e42ff27ff68ff4effffffffc6ffa07b8bff4effa3ff69ff87a6ff63ff8948ffffff9f5fff5eff6952ffffff52ff7bff62425cffff63ffff63ff49ff8bff3fff4bffa1ff73ffffffff7b2e59ff6dff50ff4152ffffffb99767ff4aff89ff61ffffff49ff4eff50ff91ffb97bffa0ff54ff71ff5eff55ffffffff4b2e67ff91ff8b58ff69ff7dffffff8b58ff49ff634dff4aff89ffffff8967ff6361ff53475dff5fffff4dff7bff63ff5fff61ff9fff73ff4affff6162ff9bff68aaff39ffffff6759ff4bff4aff4dff69ff61ff41ffffff40ffa467ff61ff5fffffa7ffa5ffaaff52ff53ff69ff93ffb2ff91ffadff6185ffffff765eff40ff41ff52ff6159ff89ff7347ffffff6173ff5eff5fff7bceff9affb3ff8cffffff63a7ff67ffffffffff934b7167ff73ff636dff34ff7dffadffff7b41ff55ff61ffffff7167ff73ff32ff4aff3bff31ff41ff68ff40ff28ff69ff63ffcdff55ff6147a648ffffffff61ff525fff69ff8947ff9780ff5cff20ff95ffffffff49ff5547ff7170ff52ffffff70ff4dff85a7ff59ff67ff7197ff7dff5effff494aff54ff61ffffff61ff973689ff5cffffffffff7b30ff692052ff67ffffffff5949672effffff4d975effff6754ff8cffffff8b52ff55ff67b2ff61ff40ff34ffffff55ff5967ff61ffadff73ffffff5967a1ff9bff2fff7dff8c4aff8948ffffffffff7163ff613085ff69aaffffffff475dff557bff71ff85ff52ff69ffffff557b89ffff899fff5c41ffffffff49ffa13067ffbfff9fffb3ff53ff9795ffffffff85523cff67ff40ffffffffa17bff5067ff5eff63ff53ffffffffff53ff4d4997ff7bffffa763ffadff91c4ffa0ffd4ff1dff9fff17ff32ff28ff50ffb320ff1848ffff67ff7bff9795ffb0ffff6789ff61ffff5036ffffff4d7bff894176ffffffff8963ff555dff7bff40ff61ff73ff67ffffffff7b67ff97a695ff5cffaa62ffffffffff974dffa04963ffffffff2e4897ff7bff8967ff71ff9bffaaffffffff9720ce52ff6280428dffffff5d52ff58ff67ffa4ffb5ff40ff61ffaaffa5ffb1ff91ff54ff53ffffa1ff616dff89ff36ff62ff41ffffffffb0ffb989a6ff97ffff91ffffffffff5fff978567ff8bb5ffb3ff63ff69ff99ff7bff55ffff55ff5891ffff715eff7348ffff85ff5fff4f61ff68ffffff7bff4fa1ff69ff54ff9952ffffffff527bff5fffb9ff91ff63ff5e4841ff7db8ffffffffff4158ffb9ffa0a7ff3bff54ff5f67ff91ffff4f69ff2cff53ff68ff63ff50ffff54ff855effffff9158ff5e4dff62ffffff91ff858b615dffa5ffffffffffff618b4f62ff732eff52ffff5f30ff68ff69ff5eaa47ff20ffffffffffff274f67ff52ff61ffff611dff23ff1bffff47ff4f2cff1fff5dff0cff202e48ffff5254ffffffff487b8b68ff63ffffff612eff4f28ffffffff55ff5d2052ff2e30ff34ff40ff3cffffffff4f542effff89ff5d40ffa7ff9bff53ff30ff99ffb8ff91ff7bff3c62ff5e42ff5c92ffffffff55ff3658ff3445ffffa39fffffffff95555d8dff21ff92ff76ff99ffffffffa79170ff47ff8dff893cffffffff9f4f4aff4eff1dff3cff5cffa1ff3dffffffffa3704f53ff8dff76ff99ffffffffa7ff91ff8c93ffb853ffff45ff4e895dffff5d556dffffffff55ff70ff4a4f34ff9aff41ff58ff80ff89ff5cff4effa3ff3c7bff7dffff70ff52ff8cffcaff3bff58ff9bff9affb9ffb0ff5cff4dffffff49a7ffffff4db0ffb195ff29ffff91adffb9ff9bffbfffa1ff89ff807bffffa6ff54ff41ff85ff59ff39ff9bffd8ff31ff4affffff953b49ff3cff2fff7dff4effffffff4da349ff28ffff4d6247ffffa31dffffffff95854f80ffbfffffff70ff4eff80ff4d4fff58ff5253ffa18769ffffffffff3d27ff47a791ff7bffffa7b3ff39ff22ff80ffffffa39197ffa1ffffff4effa770ffb2ff9787ffa6ffffffffc4a3b2ff4e8cffffff624d89ffffffff4d7648ff41ff87ff4effff8cff8749ffa0ff89ffffff8949976dffffffff8c53ff4748ff54ff42ff70ffffff704262ff93ffffff34494effffff4e97ff8980ff764fffffff91ff54b2ff80ff76ff6dff41ff99ff8cff49ff4eff8955ffffad9263ffffffffffff97ff91b14d5dffa3ff4aff47ff9973ffff4da6ff9bff41ff89ffff9955ffff99ff7659ffffa349ffb0ff8cffffff415dff8dff7663ff855effffffff803cccff8dff5dffffffffff80938d47ffa6ff9bff5563ffff8069ff9affb1ffff478cffff49ff804fff95ffff959fff8561ffffffffffff9147ff8d4d493cffffffff4785caff2eff45ff1dff3948ffa0ff34ffff45ff85ff7bff47ff8cffbfff93ffffff49ff5297ff9fff8cff4dff73ff7bffbf5dff61ffffa080ffff97ff4787ffffff58ffa791ff95ff92ffff54ff3c52ff9bff2cff3bffff9b61ffa0ffbfff34b831ffffffffff4f613c76ff585e5f74ffff99ff67ffff6780ff68ffa0ff55ff95ffffff6d67ffa3ff71ff76ffd0ff69ffa4ff91ffffffffff8d71ff8c67ff69ff2f2eff3bff91ff41ff74ff47ffff675effa0ff34ff92ff55ffff40ff8dff55ff5e63ff95ff99ff18ff4254ffffffff8c407bffb3ffffff95ff8c7b85ff69ffffffffa6b36787ffff879bff7dff74ff89ffffff71ff958597ffffffff85b24b5eff63ffffffff536758ff89ff8c6dffaba1ffffffffffb24b407bff45ff8dffffff6789ff975eff63ff3cffff8576ff91ff69ffffffffffa68747ff7bff67a7ff8cff9958ffff58ff97558bffffffffff8d9aff85ff8cff5e67ffff418bff89ffa0ff9bffceff3cff91ffff536dff2fffaaff69ff742eff345fffffffff8b2e58ff678048ff2bffff97ff91ff2bff45ff41ff8dffbfffff76ff91ff928bff3fffff97ff3fff47ff99ff2bff41ff50ff54a6ffffffff8797ff8bff9f30ffff5825ffa5ff92ff95ff5fffffff856391ff45ff995effffffffa663a7ff97ff91ff87ff58ff5fff53ff3b6dffffffff58ff918bff54ff6dff1a48ff95ff80554dffffff8580ff54ffff475fff63ffffffff58a391ff8dff7bff80b8ffa1ffffff4d53ff4bff47ff41ffffff5da1ffffff695dff80ff87ff68ff31ff3097ff91ff7dff8cffabff99ffff318942ff2aff5fffffffffff5fffa7ffc630855dff41ff58ff9bff69ff7d928bff95ffffffff42ff87972bff99ff9fff35ff68ff25ff95ff41ffb2ffff3c5fff8cffffff915f74ffff5f925effffffffff972042ff4148ff95ff80ffff8074ff39ff68ff405552ffffffff62ff6787a3ffa0ff9aff8dff9bff76ffffffffab9aff8567ff31ff4dff9bff765fff42ff92ff91ff99ff55ffffffb367ff48ffabffa6ff8dffbeff91ff2cff898bff7dffffff4d8bff7480616598ffffff6dff67ff6968ff76ff30ff70ffffffff4d6322ff91ff49ff53ff73ff9dff87ff5dff52ffff978bff4fffffff3b6943ffb9ff61ffffff9dff6750ff40ff8bff8cffffff97ff677bff71ff3c70ff4affafffccffb2ff69c42effffffff8097ccffffffff97aaff9170ffaf7bff8bffff50ff9369ffff63ff97ff4dff89ff91ff5dff69ff6dff67ff45ffa1ffadffa3ff61b1ffffff7dff699aff9dff93ff91ff45ffaaff76ff50ff7b43ffffff6950ffadff76ff45ff62ff7bffff61ff7040ffb2ff80ff28bcff55ff5cb0ffffffffa5b0b1ff7bffffa1ff7bffafffb393ffd2ff4dff89ffb9ffccffffffffff4369b0a3ff7bffaf97ff73a6ffffff58ff4828ffff69ffa5ff67ffd0ffb5adff91ffabffb3ffffffff5e4dff48ff55cdff58ff4bffb3ff40ff52ff507b92ffffffffad62b0ff58ffbcff69ffa1ff73ff68ffb8ffffffa16dff8b71ff54ffffffff55bc92ff70ff7dffafff80ffb093ff76ff49ffffff924dff7bff53ff59ff7d91ffff70ffb0ffaf9affff89ffa4ffafff93ffbeff6dffffffb1bcffb09affb9ffffb9a9ff5cff53ff58ff68ffffff43ff6d50ff54ff489267ffffffffb067a7ffaaff5eff68ff69ffafffffffff62ff684dff70b0ff5280ffa9ffffa3a6ff5cff6dff58ffffffb967ff68ff80ffb08997ff418dff99ffacffffffa497ff6dff52ff3cff73ff44ff76ffadffa5ff9fff95ff7bff9dffccffd4ff89ffaaffffffffffff67b997bc2effa5ff9dffa3ffecffe4ff20ff3cff52ffccffaa80ffafffff4bff53ff5eff95ff43ff69ff63ff89ff6dffffffff49ff9355ff4320ff69ff95ff53ff6dffaaff4aff5e3fff61ffffff70ff31ff3ca5ffb9ff6dffafffffaf89ff5eff61ff53ff4a67b0ffffff6795ff9dffaaff73ff52ffffff67a5a1ffa9ff61ff6dffbeffafb8ffff7391ffffff6997ff61ff67ff89ff5eff8bffafff5dff76ff30ff91ff5cffffff67afff97ff91ffaaff80ff49ff61ff8722ffffffa3ff8097ff9dff41ff3fff22ff95ff69ff89ff76ffff974dff30ff5eff44ff5dffff305cff61b1ffffff69ff3c5dff7bffffff614dff5effc6ffb930ff45ff54ffffff5067ff6176ffaaffffaaffb98043ffffff7bff6762ff44ff30ff3fffffa57dff6dffa7ff87ffafffffff7baf93ffffffff5dc6a397a6ffffffff9d71ff5dffb3b2ffbeff7bff50ff8bff45ff97ff9fffaaffffffffff67a549b1ff4380ffffffa1ff4350ff3c76ff44a4ffffffb3ff7bb0ff80ffffffff4fa5ffb3b09dffffa591ffd2ff48ffe4ff8bff52ff89ffd4ff9fffcc8cffffff9dff97cdff54ffffffff305db0ff80ffffffff973d7bff62ff30ff61ff8070ff41ff71ff49ff89ffffffb062ff50ff80ff73ffbdffa1ff27ff41ff48ff63ffb3ff7dff18ff8d9dffffffff9753ff50cdffb367ffffff69ff7b70ff30ff8dff7dff73ffa1ff9fffcca62eff44ffd8bc83ff99ffacffffffff4fff5e4d7bff43ffff7b69ff61ff54ffffffffff4d7bcbadff99ffa7ff69ff62ffffffa7ff8d7bb8ffa6ffc6ff5450ffffa740ff83ff8cffffffff5450c6ffccffdeff5cffaaff99ffff613cffc4ff5eff71ff20ff44ffffffff5e59ff43ffbcdeffc6ffadff50ff6730b09242ff5fffffffff61ff43ffaf8069ff3fffff3562ffc6ff54ff44ff8cff63ff5cff34ffff69ff61ff50ff40ff71ff52ff87ff2cffb5ff4bff5cff76ffffa95fffffffb945ff6962ff44ff63ffffffffff6245bc8cffaaffa1ffbdffafffc4ffb09dffffffff43ffb08069ff54ff62ffaa9589ff7dff4dff70ffb1ffffff35ff69ff5f43ff73ff3fff2cff70ff7dff4fffc6ff4dff5eff50ffa3ff5cffb0ff9dff44ff91ffaaff40ff4bff62ff71ff63ffffffffb5b0c6ffadffb2ff8cffa1ff58ffb9ffbeffccffa3b1ff55ffffb1ff95a6a5ffffffff628c5fff67ffa5ffa1ffbbffbdff55ffffffb067ff3fffb1ff9f95ffa9ffbeffafffff6193ffa7ff87b3ffffffffa69f55ffa3ff43ffff55ff49ff48ffff495cffa6ff5eff44ff4367ff52ff50ffffff80ff49ff3f69ff4dff4f71ff40ff91ffffff9d49ff55ff4dff8063ff4bffffff5c67ff9dff91ff4dff4fff625f7bffffffffff89b09aff9363ffffff9aff896369ff4aff58ffff8b61ffffff8961ff699fff59ffffff69a4ffa1ff9affbcffb0ff93ffff69ff9343ff5cff4dffffff58bc91ffc4ffb9ff95ff73ff345fffffff89ffa49aff9dffafffa7ff71ff76ffffa1b8ffa3ff59ffa6ff7dff95ffffff493cb0ffc4678dff99ffffffffbe67ff5980ffa1ffb1ff76ffffffab677dffa3ffa6ff40ff52ffaaffff4dff50ffaa63ff91ff87ff18ff5cff69ff5fffffff5f71ff7bff50ffffb918ff9158ffffffff73ff3c67ff9f80ffaaffff8dff59ff43ff4d5fff31ff63ff13ff5cff91ff69ff76ffff7bff5fff6758ff40ff34a4ffff67c4ff44ffff80ff5fffb5ff52ff7bff63ff69ff62ff3cffc1ffff59a4ff55ff91ffffffffff6743ffb53c80ffb1ff48ff69ff5fff52ff91ecffff67c4ff44ffa6b8ff5effffff3dff9163ff5eff67ff5fffffff8963ff7dff678dff99ffffff62ffb971ff59ff95ff677bff87ffffff59ff50ff622eff70ff4a69ffffff6359ff5fff62ff4dff91ff49ff69ff5e3cb097ffff97ff7bffffff9f61ff99ff63ffb0ff4dff91ff97ffb8ffff8b7bff55ff04ffff915cff7162ff5eff43ffffff54b8ff6267ff5fffffffff5f91b0ffa6ff43ff52ff4044ffffffff4d5fff67ff61b8ffff91a4ff93ff8bffa5ff89ff8cff4358924cffffffa7ff9aa5ff6dffacffbcff9dff93ff5cffffff83a669ffb8ff42ffabff73ffb1ff9fff8dffc1ffffa4ffb0ffa1ff95ffacff8bffa7ff49ff42ff34ff5cffffffffff8783ffa1cfffb96dffa570ff8dffb8ff7362ffffff9dff9fff92bcffb0ffff8bff9fc1ff5cff8dffbeffbdffafff22ff9affc4ffa6ff59ff73ffffff8bb1ff9facff70ffffffa1ff6292ff59ffb1ff52ff91ffaaff9aa5ff42adff97ffffff5f44ff62ffffff93b9ff69ffa5ffaaff59ffffff674cffac5cff5effffffbc97ff49ff6d4dff18ff5fb0ffff5eff67ff4448ff42ffffff5eff5fff954dff69ff62b8ffffffffff4d3fb0ff4fff6928ff9fff20ff2cff5cff31ff41ff45ff48ffdaffc4ff73ff43ff5dff5eff30ffb8ffa4ff8cffffff9f83ff95ff5eff5dff5949ff4bff4cffff598b70ffffffff8d3c4dff4aff3dffc0ff44ff40587bffffff8bffaa5fffbfff59ff73ff30ff7bff93ff9fff4fffb9ffffff3fff5fff97ff61ff67ff4fffff93ffa7ff67ffaa43ffff49593cffff43ff67ff93ff59ff5f68ff4bffff59ff97ff5fff6754ffffffb167ff61ffaaff8dffafff7bff5f44b0ff55ffffffff7b3fff4f69ffffffff9f494aff44ffa7ff48ff5967ffffffffff9abc3248ff4d5fffffffbc3252ff61ffffff525fff67ff55ffff5fff6749ff59ff4b734cffff55ffa5ff4fff53ff48ffb1ff4bff43ffa1ffaaff4dff59ff97ff67ffffff48ff93a1ffadff95acff44ff524280ffffffffff5c7b53ff4d62ff5eff92ff48ffb8ff4cff61ff58ff68ffb0ffa6ffa5ff67ffffff9fa141ff879979ffffffffffff487b553fff1cff2aff8dffaaff6980ff6dffff9fff97ffb3acff71ff95ffff484dff58ff62ff50ff2bffa1ffffffff4d9743ffa1ff99ff31ff8cff628bff91ff54ffffffffaf8097ffacffb3ffff55ff4c99ff40ff54ff6dff91ffff358cff68ffff5492ffa6ffff4cff5062ff5e63ff59ffff62ff5887ff61ffffa1ff8bff43ff97ff71ff6dff54ffb2ff61ff2cff68ff80ffff7bff61ff9795ffffff697691ff875fffffffffffffff4252558063ff5eff6dff39ffa4ff71ff76ff58ff43ff2a97ff1dffffff43bca1ff4affffaf8bff61ff95ff99ffffffff8055ff794bff43ff8cffadffb2ff61ffffffffa343ff544bff8cff58ff53ff55ff62ff418bff31ff919fffffffffff8c40ff349fff89ffa33fffffa6ff8cff62ff76ffa3ffb2ffbdffb3ff598bffb9ffffffffffab9f528cffafffb0ffb5ffff5562ffaa807bffffff99ff632a8730ff45ffffffffff43529248ff5dffb8ff68ff54ffffff715f58ff22ffbeff53ffffffff559fff9754ffafff7bff3f30ffff55ff97ff5fff61ffbe80ffffffffffff979a4c80ff68bcff30ff8bffa6ffafffb8ff61ff692cff4dffffffff45543dff8bff6dff61ff43ff69aaff95ffffffffa6585dff7bff99ff80ff54b3ffffffff42ff4c9780ff8bff8759ffffff5891ff97ffa6ffa3ff6dff87ff8bff61ff44ff40623bffffffff3f4c80ff5eff6dff54ffa1ffb8ffff8c8bff50ff68ff31ffffff97ff3f4cff42ff44ffa6ffacff5eff71ffad63ff45ffffff978bff6d3bff58ffff40ff55ff34ff8bff31ff3b53ffff4cff40ff6d5fffff5387ffffffffa3804cff5eff55ff6dffa6ff68ffffff4c80a1ffb9ff89ffffff4c765fff87ffffff8ba3ff5eff6dff58ff55ff7699ffffff53ffa17995ff454dffffffff35ff3142ff4cff3b80ffb8ff45ffff9754ff59ff4dff2aff69ffffffffff4bffafac978bff6dff9aff5eff4c50ff40ff24ffff3dff3b58ff68ffffffff40799aff31ff54ff4dff955fffff538752ffffff95ff9f5fff87ff99ff8b61bfffffff436dff61ffacff80ff55ffff62ff69ff8397ffb8ffff9791ffa6ff92ff997dffffff80ff684bff83ff5fff59ff8bffffff4aff7bff31ff76ff45ff59ff3bff83ff6d3fff53ffa3ffffff8dff92ff9fff45bcff8054ff5effffffbcff59cbffa48cffffffff4139ff32ff8c4c9a48ffffff80ff929fff7bff45ff8dff59ff50ff7dffffffbe9fff45ff76ff39ff53ff89ff7dffafff2bffd0ffadff8dff92a1ffc7ffa3ff6dffff53ff58ff48ff50ff4c9affffffacffa1ff809fffff9fff6d7bffd0ff34ff30ff83ffa38c43ffffffacff9a58ffb8ffb0ff76ff80ff95ff42ffa3ff30ff99ff506167658e

private lemma ok0 : checkCert 0x200000000000000000040000000210004000040000000000000000000001 0x400000010410010c5049040000000000000000000000000 15249 9 code0 = true := by
  decide +kernel

private def code1 : ℕ := 0xffffffff6754ff95b0ffff8088ff9fff52ff58ffffffff9771ffb095acffc6ff8bffffffffb0a7ff99ffa9d0ffc6ff5892ffffffff63ff93a3ffa7ffabff67b0ffff67ff8088ff58ff95ffffffff4d99ff9788ff93ff65acff8bffffffff67acff97a5ff83ff8dffb8ff93ff8b927dff8cffffff67ff9fff65ff638cffffff798cff80ffb6ff93acffffff99b9ffa5ffaf92ffffffa763ff70b88fffffff67ff99b2b3ffffffb9ff8ca7ffff71ff67ff88ff80ff97ff58ffffb9b5ff89ff91ffd7ffcaffc8ffb3a5ffff7170ffffffff97ffc0ff893a7bffa3b0ffb6ff8bffff6dff42ff65ffffff95ff7ba7ffa3ff89ff65b0ff49ff73ff58abffffffff714963ff67ff6dffcdff4affe0ff40ffd2ff95ff89ff51ff5fffff7b9aff88ff65ff68ff61ffb68dffffffffff65ff8db9ffc3ff73b2a7ffa5ffacff88ff58ff8cffb6ffab9f98ffffff98ffb070ffc4ffa9ffacff88ff44ffb6ffabffffff659fff4dff99ff69ff50ff8fff54ff8376ff68ffffffff687097ff83ffffffff524d6563ff88ff79ffafff69ff6180aaffffffb093ff69ffafff39ff54ff71ff5cff76ffffaf83ff9affc1ff91ff49ff70ffffa780ffffff54ff89ff6dff6165ff83ff91ff95ff92aaffb2ff8cffffff6dff63ff67ff92b0ffb8ffafff61ff2aff99ff5fffc0b3a2ffffffffffa967afffc8ffc3ff3fff97ff88ff53ff58ff6dffb5ff71ff5fff63ff73ff91ffb9ff659affffff50ff5670a1ff68ffa7ff79ff4dffffa192ffb3ffc6ffffffff67b2ffb5a798ffffffa3ffa7ff79ff659aff8fff92ff24ffffff67ff63a78cffb3ff98ff4dff70ffffffff9a67ff6397ffffa388ffacff40ffffff5563ff6765ff792affffffff635265ff67ff89ff55ff91ff98ff927bffffffff7063ff67a7ff89ff92ffa9ff5554ffff63ff65ffafff51ff79ffb3a199ffffff88ff8f52ffb9ffffffff7db080ff8fa3ff73ffffff63ff5283ff79ff5cff88a7ffff80ff7dffa9ff63ff71acff68ffff79a1ffb3ffffff67a1ffafff99ff63ff88ffb09293ffffffffbdb097ffa3ff99ffb3ff88ff93ffb9ffafffffa3ffafa1ffb5ffd1ff83ff73ff5fffff54ffa1ffaa8dff92ffffff93ffa163ff5fff89ffa3ff67ff70a9abffffffff5041ff7bff9992ff80ff8fffaaffabffffff40ff70ff50ff54ff4fff97ffffff496d5cff34ffc3ff7b9affffffffff4a678db9ff8c98ffdaffffffffff706d5cccffa9ff7bff8dff54ff5faa56ff52ff89ffacffffffff8f61ff7baaffffff678d98ff93ff97ffff88ff71acff8c42ffffff9258ff88ff68ff80ff98ffffff67b2ffaa71ffb5ff8fff8cff79ffacffab659fffffffab55ff67ff49ff5fffff9379ffffff6142ff65ffff80ff50ff93ff8dffff6558ff99ffadffa7ff53ff5fff2867ffabffffff8cab55ffa1ffffff42ffa180ff7bff1aff2cffc0ffb079ffffff3d6dff61ff9affc0ff4dff99ff40ffa370b9ffffffff65ff97a3ffb3ffabff9267ff71ffa1ff99ffa7ff52ff53ff93ff4dff737dffffffff588349ff7dffb9ffacff79ff65ff5f91ffffffff9769ff9367ff70ff8cffa1ff39ff73ffb3ff91ff7bffffffffff49897dff5067ff63ff40ffff4a6142ff52ff4dff5fffff97ff67ff9fffb2ff91ffb5ffa165ffffff97ff73a1ff99ff7bff67ffb079ff55cdffffff7b69ffbdff4fff5fffffff9780ff7b79ffffffffff634bff4f978370aaa2ffffffff5465acffff9aff91ffafffaaffffadffaac5ff765cff58ffc0ff9dffffffffff83a7ffad9ab9ff92ffffff9769ffa1aaffffa1d8ffd3ffcaffff9a8cffffaaac71ffffa1ff5fffffff585fff76ff80ffb283ff71ff69ff3bffff797bff68ff97ff91ff53ffa3ff42ffffffff53ff3f6d83ff7bff5fff88aaffff79aca9ffffacff9aff49ff8cffff5c54ff70ffa1ffffffa1a3ff502affffff49ff51a1ffacffff8c88ffff67ff737968ff7bffffff6771ffffffff54a7acffafffb055ffadffb2ff7dffb3ff98ff5665ffffff65ffb38fffa3ff736199ffffff5258ffffffa9ff71ff5c67ff4fff73ff3f9aff91ff3bff40ff7dffffff809a61ffff5c5fffb3ff42ffffffffff7da3cbff5f9aff9db0ffa1ffffff5871ffb0ff54acff6893ffffffb9acffaaff61ff88ff83ffc3ff76ff5fff92ff93ffb2ffa1ffffffff76aa9dff91ff93ff92ff99ff30ff89ff97ffffafff707bb0ff80ffffff4c67ff5fffb0ff2affc0ffa3ff70ff68ff56ff79ff7ba9abffffffff91b09dffa1ffffffff4c70ff50ff8367ffcdff34ffb6ff58ff69ffff6765ff41ff7dff97ff71ffffffff67b07dff2cff56ff50ff6dff71ff65ff58a3ffffffff3aff4c4bff51ff83ff5867ff65a1ffff7bff585fffffff50ff7d6788ff799affc6ffb3ff68ff80ffa7ffff67ff9fffadffa7ffb9ff65ffb0ffff9f69ff88ff3fffc8ffccff9affa1ffcd98ffffff5fffafff9dff9769ff79ff31ff4bff73ff7bffabffffff8997ff80ff5254ffadffff9da1aa8dffffffa770ff80ff5fff58ffa1ff68ff99ff67ff61ffffffa3ffb367ffffffff559770ff69ff4fff40ff52ff61ff79ffffff9780ffa1ff585fb9ffffff805faaffff7d914cffffffff79ff497053ff4fffffff5370ff54ffa1ff4967ff3bffacffff6761ffff5076ff45ffffff8d39ff6980ff5242ffffff76ff8055ff4cff5fffffff9aff8c4bff53ff3bff58ff50ff30ff42ffa1ff7d52ffffff8c9fffa3ff7d6165a20cbcffffff5f9dff9fffafff91ffffff79a18fff61ffffb967ff8bffc7ffadffffa1a5ff5cffbeffffffff5c7bff71ff8ca5ffa7ffbcb0ff88ffffffffa5ffa3b6ffa165ff70ff61ffb9ffabff79ffa9ffffffa1ff6563ffa9ff7dffffa18dffc9ff6dff4fff53ffd0ffddff9dff55ff9fffadff92ff58ffc5ffffff6365ff92ff8fff7bff79ffbdff7dff8dffffa7adffcd91ffff8f71ffffff67a1ff97ff79ff65ff93ff55b9ff49bcffffff61a9ff65ff71ff63ff92ffffff556558ffcaff6dffff8f70ffbbff49ff95ffa5ffff63a1ffff8f5cff9d8cffffffff67ff65ff97ff6180beffffffffff89677da3b9ff5fffff7d91ff79ff55ff95ff92ff9dff8cb0ffffffb0ffa780ffadff93ff73ffa3ffa5ff61ff5cffffff805095ffffffff67ffa34bff55ff9580ffcd7dff92ff8c889affffffff7b525cff40ff3cff54ff5eff61ff67ffffffff4967ff63ff6dff7ba7ffffff4967a1ffcdff61ff9dffffffff7b4da757ffffffffff4a67ff7ba7ff97ff73ff89ffab70ff9dffffffff8b4967ffa7a1ffcdff61428dffa3ffffffff4dff67a7ffa380ffadffb2ff61ffff5c9fff34ffc0ffc5ffcdff6dff73ff4aff40ff2effabff58ff8d88ff8cff5fff8fffffffffa552ff6d97ff91ffbbff7dff4aff54ffadffff6da3ff95ffabff89ffa1ffffffff4d63915effb9ff45ff9fffffffff973bff4dffa77bff63ff53ff71ff80ff54ffff8fabff7dff8855ffffff505767ffffa36165ffffff4d71ff70ff68ff63ff5cffffffffa167b9ff5fffcdff49ff70ff61ff55ff40ffe0ffd3ff91ff8cff5cffffffff8ba7b9ff8cff91ff8fffa3b2ff9fffffffa3ff67a1ff28ff42ff45ff3fff49ffadff9fff8cbc3affffffff5750ff5467ffffa361ff91ff8fff9fff55805698ffff71ffa1ffffffffafffa168ff50ffd1ff7097ffabffbdffffff7697ffafff7bffcbffab9dff61ff9fbcff5eff8bffbeffffffff9dff718bff7dc1ffbcffa7ff76ffbdff80ffffbcff9da1ff8dff61b0ff95ffffffffa7c197ff7bff8fff9fff8bff9dff92ff56ff7098ffffff65ff6997ff95ff9dff53ff9fffadff5c88aaffffff67b2ffbcffff97ffa3ffa9ff53ff93ffffffffbc675c9fff4088ffc0ff5fff9affffff97ffa369ff8cff9affafffa1ff7dff8fff67ff9fff61ffffffff63ff7b98ff67a5ff91ffafff8fff7dffab55ffffffff98557bffa3ffb0ff5fff67ff63ff50ffaaffff67a1ff7d25ff4affffffff44ff4b3bff63ff5fff53ff69ff3dff91ffff4b8fff1cff4552ff7dffa3ff67ff612cffffffff20347bff675465ffffffff8f5ca1ff9fff80ff55ffff5fff8cffa1a5ff88ff73ffc6ffaa79acffffffffff7973ffa39ab9ffffff7170ff9dff9fffc1ffabff7bffcbffbdaaffffff4d70ff9dff7d91ffff9192ffff80ff9dffa1ffbcffc1ffbdffffff697bffa592ff55ff95ffadff89ff61ffa3ffff9dffa37dff9affffffa397ff9aff5fffaaff92ffa1b9ffffffff765450ff5fff7d91b0ffffff9dff6750ff70ff8dff4cff79ff5fff92ff24ff9ac4ffbeffafffffffffff7bff8055ff5eff7697ff9fff58ff53ff5fff91ffa3ff61ff6765ffffff65ff5fff9aff6180ff67ff5cff4079acffffffff657bff809fffa7ff79ff63ff83ff95ff9dff8bffffffa58bff83ff5fa1ff91ffaf8cffffffa7ffa1ff97ff70a5ffff7b91ffffffa197beffc4ff4fff9fffafffffffa7ff4d50ff71ff7dffa1ff6792b8a2ffffa3ff71ffffffff7089ff5c4bff49ff1aff92ff71ff8bffabff53ffffffa39a57ffffff5c5393ff7b67ffffffffff49987067ff53ff4dffa3ff5768ffffffa37d61ff41ffffff70ff9267ffaaff52ff8fff5eff8cff91ff69ff57ff61ff9383ffc0ffacffff73ff67ff53ff45ff41ff34ff52ff40ff6dffb3ffaaff76ffabff92ffa9ff69ffff6983ffff9affa393ff8c88ffffffff988d73ff49ff4bff4fff55ff92ff88ffffffffa198b2ffbcffffff354983ff73ff80ff76ffa3ffffffffffa79780ff764dff8c88ff4bffffff7097ff5eff7dffaaff92ff93ffa18dffffffa3ff92ff8d985763ffffff8dff9749ff525cffffffa349ffff98ff50ff54ffb2ff28ff5eff3cffad92ffffff3c8088ffff3c7669ffffffa3ff92ff8357ff5cff49ffffff8d98ff8054ff28ffffff95ff92ac93ffff98a1ffffff498d7067ffff8fff8dff83ff88ff4dff93ff8cff496142ff5fffffffff45ff4dff8069ff91a7ffbbffabff8bffa9ffafffa5ff4bff61ff35ffffff914aff92ff4bff49ff9a5fff73ffffffff91a2bcffff97ffb0aaff73ff3cff57ffbeffc4ff8883ffc0ffffa28cffff69ff67a1ff40ff55ffffffa9ff9a61ff57ff5fff558f79ffffff6dff55ff674bff5fff45ff54ffffffbc9aff54ffa2ff68ff44ff58ffb6ff1affafffaaff50ff69ff45ff95ff91ffffffffff548055ff919763ffa1ffffff7bff4ba2ffbfff1a5fffff4088ff7dff8f52ffffffffafa7ffa37bff8fffbbffadff69ff9fff5fffff9abfff7dff88ffb0ffffff71ff8d58ff5067ff83ffaaffff8f79ffffff9a7b3d57ffffffff719fffa3ff976dffff9791ff28ffafffff588dff95ff79ffffffff9f7b97ff71ffbbff68ff91554dffffa3ff83ff8f6165ffffa1ff68ffb8ffb0ff50ffffff8fff50ff4961ff57ffff39ff55ff50ff61ff5fff4aff49ff54ff3c80ff53ffff63a1ff97ffabff28ff5cffffffff89ff6db93dff4aff49ffa5ff55ff41ff61ff79ff7bff8c709affb3ffff54ff4aff3cffffffffff67a371ff8db9ff63ffd3ff91ff49ffc0ff61ffffb98fffe0ff55ff8cff5cffffffa3ff97b9ff91ff49ff8fff5fff9fff8cbcffffffffa7b98dff8cff91b23affffff18ff3c50ff548098ffffffffffff658f54ffa1bc97ff9fffff7098aa5617ffffffffff89ff5c4998ff5367ffb8ff6dff9dff91ff50ffa9ffafffaaffff9561ff41ff93ffff98ff50ff54ff5eff52ff3cff28ff4092ff4fffffff97ff9fffa3acffffff975398ffb3ffabff8dffaaff5eff8c88ffffff8fffa255ffb0ffa5ffaaffbbffb3ff3cff8bffc6ff52ff73ffc8ffc4ff9dff95ffffffffb089ff95ff80ff3c67ff8bff73ffc8ffaaff5f8dffff97ffb0ff5fb8ff41ff5effc0ffffffffb09a67ffff6931ff28ff5eff54ffc8ffb2ff55ffff7bff5f5c92ffffffffff5c41ff509a67ff93ff73884cffffff67ff61b0ffffffff91b0ff8c49ff4fff61ff76ff80ff95ffafff52a2ff4bff8fff88ffffffbc49ff61aaff5e83ff68ffffff3a5cff50ffaaff91ff5eff52ff93ff40ffffffff31ff3569ff80ff67a2ffff83ff679d53ffacffffff6dffb067a1ff9aff4cffffffffb9a2ff8d35ff40ff5cffeaff5eff4aff57ffa7ffffffa9ff8d80ffbcaaff34ff6dffa15fff55ffffffff9aff5c5f35ff67ffadff558f79ffff80ffb0ffffff71ff8dff49b2ff97ff55ff80ffff8d3cff41ffb098ff1cff50ffff39c0ff83ff79ffff5092ffdaffffffffbcff76ff7bb0ff98ff3440ffff49ff4c805fffffff5f92ff49ffffff709867ffb3ffbdffb9ffffb076ff1dffffff8d3c80ff2affffff809a50ffff9a6d61ffffff55ff98b2ff806856ffff55ff3aff4cff5eff98ffaaff7dffb3ffa1ff69ff42ff50ff31ff45ffffffffffff54803b557bff6dff68ff50ff58ffffa2ff69ff55ff3153ff76ffa1ff8dffffff794b5fff7dff8852ffffff7bff50ff4c71ff68ff7dffaaff53ffafffa3ff69ff91ffffff989affa7ffa38dffb3ff83ff7957ffffffffff50a29f67ff83ff8f61650cb1ffffffffffb3ffa1686db2ffffff63ff5fb288ff5effc0ff97ff58ff50ffffffffffff54a75097ffff919dffccff6db0ff8cff58ff9f7bff3cffffffffafbca18fffff88ffa9ff7bff80ff55ffff8065ff2eff63ffff6789ff34ffffab76ff8dff97ffff89b0ffffffa967ff76ff88ff80ff55ffbdff9dff61ffa3ff63ff65ffb6ffc0ffb1ffffffffa983ff899fffa3ffbdffb1ff92b9ffc5ff49ffffffffff6183a99f8cbcffffffffffff8d54b0ff88ff49b2ffc0ff63ff3cff44ff41ff3aff56ff1cffb6ff9767ff65ffffffffff67a3bc8d58ff55ffffff83b0ff8dffa5ff34ffc8ffc0ff6376ffffff6563ff55ff93807dffffffffff975fff6376ffffffffb9ffaf8db2ffb167b0ff9fffc8ffffffffabffbcff73ff49ffc8b26770ff92ffffff67ff5f8d58ffa5ffffffff63ffaba7b28cffc4ffffffffad9f67ff63ffa3ff97ff73ff6580a1ffffffff83ffa130ff3c67ff5cff3aff27ff4fffcdff40ff4cffc8ffc0ff65ff63ff39ff57ff95ff61ffffffff312eff61b0ff69ff4cffa7ff65ff5c76ffff40ff8d58ffffffbe3088ffa5ffffffa1ff9763ff79ff4aff3dff23ff73ff7bff45ff9fff93ff53ff95ff51ff658050ffff67ff79ff61ffb1ffff7dabffa3ff51ff93ffbdff89ff7bff97ffffffa1ffab56ff65ff92ff9363ff95ffffff83a9ff63ff65ff51ffab55ffffffff549fff4cff8970ffc8ff24ff8c5c8f9affffffffb0ff8dff9dbcff7d83ff8bffffff5fff5483ff69ff8bffffffffff8b69b097ff9dff54ffa1ff9fff888dffff88ffb05cffffffa19d6376ff79ff92ffffff6989ff83ff65ff52ff91ff73ff6dffc8ffe4ffadffc0ff57ff70ffffff795c9fff95ffffff9d63ff95b87bffffffffff65a5ffbcffa1ffd0ffa3ffabff8863ffffafffbcffa5ffa3ffb6ff3dff51ffb0ff798dff8397ffffffffff6988ffbc5f8dff8bff83ff7bff739fffadff61ffc080ffffffffffff70ff68cc6dbcff809fff63ffd0ff5eff51ffff6397ff76ff65ffffa1afff7dffbdffabff958faaffffff3a50ffff80ff53ff93ff50ff76ff55ff3fffabffffffff4aff4d7dff50ff35ff3bff53973dff6dff8cff4088ff44ff41ff5fff68ffc0ff9affffffff67ff9affb18fffa7ff97ff9fff5fffa5ffada9ff95ffffff9f88ff50ff8fff685cff4dffffff618f5579ffffff9a8fffa3ffa1ff97ff73ff76ff7bffffff6dffa58f6751ffffffffff407b973bff51ff88ff58ffa7ff57ff50ff8fff7dffa1ff5fffffff8097ffa1ff76ff8f63ff6765acffff58ff54ff5cff3cff50ffff8069ffbeff8bff44ff52ff91ff7bff55ffffffa39768ff4bffff675eff61ffffff63ff67b0ff70ff83ff3fff1aff4aff52ffff6758ff61ffafff3cffff76b8ffffffff539367ff52ff55ff61ff69ffb880ff418dffffff58ff507b92ffacffffffff7da5b0ffaaff9fffb8ffafffb9ff5eff91ff73ff89ff34ff40ff6dff61ffc4ff9dff95ffddffffffffffaabc7069ff67ff50ffff6730ff52ff1dff45ff39ff8bffb3ff4bff55ff73ff61ffffff50ff61b076ffffff49ff53ffbc67ff55ff7380ffff808c83ffacffffffff506730ff40ffb89242ff5fffffffff63ff677dff891eff80ffddff41ffff805fff91ffffff8963ff73ffcbffa1ffb9ff4fff9fff5eff7bff95ff5fff40ffff5069ff3cff58ffc4ffffff63ff5f80b897ffc0ff8cffffffff638b7b924cffffff975fff7bff4dff8dffbcff41ffff8055ff6dff63ff91ff50ffffffffff924b3544ffffa1ff454cff6dff7bff97ff8dff42ff5067ff34ffff8bffb9ffa3ffbeffa5ffafff97ffaaff4dffb33bffffffff9a4467ff68ff50ff63ff92ff917dffffffffff4d76ff5297afff8cffffffffbe67ff8bffb280ffbcffada1ff61ff6dff913065ffffff93ff8cabff97ff7bff8bff65ffb1ff9aff61ffa9ff92ffff9aadffffffffb083ffadff4dff5fff2aff4bff6dffabff8cb9bcff9dffffff9fffa7ff9380ffb0ff5fff9affffffff659780d0ffffff4cb05cffc4ff2affffffff809affacff5cb9bcff6dff34ffadff9dff92ff40a1ffff80ff70ff8dff5caaff9179a243ffffffafff503fff4dff8cffc8ff8fff28ff88ff68ff70ffffffa2ff61ffaaff5fff71ff69ff6540ff67ffff4068ff88ccffffffa1ff9a67ff8dff9dffaaffa2ff99ff69ff65ff5fff92ff5254ffff49ffa1ff8bff4aff89ff93ff51ffffffffffff8b425265ff8dff4dff7098ffffffff8c8b92ff97a2ffff799aff517bff9dffffffff546555ff67ff29ff7dffb9ff91ff73ffaaff5eff93ff70ff4dff9aff61ff4999ffffff7bff428dff25ff4dffb0ff1eff4aff8cffffff67a151ff4bffc071ffffff6598ff71ff92ff93ff8cff9aff798fffffffffa7ff55499988ffffff739aff49ffffff9749ff2affa299ff4dff40ff55ffb1ffffff6599ffffa79aff4dff93ff69ffffb097ff51ff987bffffffa197ff67ff9aff69ff63ff7bff8cff92ff9371ffffaaffa1ff51ff79ff7bff42ffd3ff61ffadff65ff55ff93ffabff988fbcffffff99a2ff8dff65ff68ff50ff91ff52ffafff4dff54ff69ff88ff55ff40ffb6ffffff4cff4997ff4aff4dff93ff8cff5171ffffffff51a5718fc630ffffa1ff70ff69ff93ff9affff498cff9dff51ffb3ff65ffffffffff4d88ff92a5ffafff2aff56ff65ff91ffaa63ffffff423c53ffb9ff95ff8cff4fff51ffffff49305cffff3d55ff5e99ffffff5fa5ff53ff63ff4cffb3ff99ff3dffffffffff999763a5ffb9ffb367ff4bff55ffffff98ffadffbca1ff5f73ffc0ffffffffff4d99aaffa797ffacff8d8bffffa18cffffffffb9a1acff9a9371ffffffff4d9963ff71ff98ffff97ff99ff9840ff28ffffff569870ffffff30425cff5fffff914cffffff56ff71ff8da59aff517bffffff55ff9aff98ffaaa7ffa5ffa1ff4cff70ffff4c5cff45ffb9ff95ff5fff51ff79ff93ff8cffffff7da7ffa1ff99ffffa1a5ffbdff95ffc6ffb3ff4bff42ff55ff93ff8c718f3affffffffff548f97ffffff9a4cff54ff5065ff4ba5ffffffff569a43ff4cff52ff8cff4dff98ff42ff69ff49ffaca1ff70ffffffa5ff68ff67ff4c97ffffffa167ff49ff4cffb056ff42ffbdff45ff8cff69ff5f71ff61ffffffff49b6ffaaff4dff8bff68ffb097ff95ffa18dff93ff79ffffffff974c9aff54ffacffb055ffffffff674cff2aff42ffb997ffddff41ff4fff5fffff8bff93ff67ff5f79ff8cffacffc0ff99ffffffff423967ff55ff52ff2aff6165ffffff493d68a280ffffffa5ffafffa1ffffb0ffa1bcff7bffb3ffc497ffff8dffb095ff1dffffff97ffa16399ffffa15cff61ffffffff6997b0ff8d9dffffffff91ffafa7b0ffc0ff9dff73ffff4380ff61ffff63a5ff5c9aff42ffffff6397ff7bff89ffffff7bff898d67ff4fff99ff45ff2affc0ffffff6797ff7bff8b65ff73ff61ff5fa2ffffff5c51acffffffff975cff63a5ff99ffc0ff45ff55ff8dffabff9d887659ffffffff8c654bff6dff4fff5eff7dff79ff95ff49ff93ffffff659fff69ff95ffb5ff93ff977bff73ffffffffbc42ff5670ffacff6167ffff95ff9388ffffffffa7acbdff9399ffffffffff558c6183ff93ff54ff8bff5effa1ff97ffffffff689fffb38cff7dffa7ffb9ffff5497ff8bff50ff31ff3fffbdffafffb1ff69ff93ffa167ffffff69bcff8fff897bffadffffffbcffa7ffaa70ffafff93ffad99ff4dff88a9ffa3ffffffffa5a1ff988fffb2ff8cffa3ff57ffafff69ff61ff70ff88ff83ffff8fffa3ffacff9793ffffffbc83ff6d9dff4dffff93ffa1ffacff88ff98ff49ffff9854ffff97ff98ffa14dff7099ffffffff304d98ff70ff83ffff658cff5effacff447b63ffffffff3ca7ff6d98ff83ff9fff95ff88ff93ffafff44ffadffffff97ffc3ffafbca3ff40ffb5ffaaffffffff974dffa7ff4098ff95ff65ffa3ff6dff5eff83ffafff93ff587b8dffff95ffa3ff6dff93ff9dff99ffffff93ff98a3ff9967ff39ffffff98658fffff6540ffffffff63978dff56ffffff42ff5698ff83ff8fffff8f9fff4dff40ff89ffd9ffaa70ffffffffa367ff638dff8369ffff9dbdff44ff95ffffffb39d8c49ffff4affa3ff45ff59ff6dff68ff40ffff4f69ff5eff63ff50ffffff4fff3d4a58ff24ffffffa393ff98ff8dff4fff9fff65ff69ffaaffa5ffb8ff58ffc0ff99ffad4da1ffffffffffff978d984d49ffb5ff99ffa1ff93ffa38bffffffff5e4dff9397ffffffffffff513a50ff444dff3418ff69ff4aff2cffbcffffbcc0ffc3ff4065ac71ffffff67ff68b3ffacff99ffffffff54a3ff71ff7bffac97b9ffb5ff79ffadffffffffff68ff79b2ffbc3267ff59ff55ff63ff71ffff7142ffc1ff89ff9fff65ff08ff54ff40ff44ff4c8cffb8a2a6

private lemma ok1 : checkCert 0x200000000000040000000000400210004000040000000000000000000001 0x10410010c5049040000000000000000000000000 7811 9 code1 = true := by
  decide +kernel

private def code2 : ℕ := 0xffffff5f80ff99ff42ff26ff5effffff9dffac8bff9862ff56ff44ffffffff67a393ff6dffffffffff5365ff678bff995eff6dff7dff56ff5fff5998ff69ffffff65ff594affcfff51ff7d709effffffff38acff9162ff98ffffff67988bff69ff32ff56ff51ff89ffffacb2ffa0ff43ffff899eff9fffb4ff4492ffb6ffffffff5991ff8b5776ffffffff8b79ffa1ff7dff916bff97ffff7dff8973ffffffffffa056497dff6dff7967ffff795fffffffff8ba7ff9dff8e57ff83ffffff8089c4ffa0ff53ffacffffff5e8eff91ff8b70c6ffffff565fff53ff732dffb1ff3cff45ff74ff69ffffffff9283ff6bff8bff76ff7dff79ff73ff82ffb23fffffffff585fff62ff6783ff3dff6dff9dffb2ffafffff83ff9eff56ff8997ffa0ff79ff8257ffa1ff2dffffff435fff53ff8eff58ff5eff79ff4dff73ff82ff56ff62ff913cffffff8b67ff83ff5f69bdffffadffffffff8b5292ffff838eff64ff32ff3cff4c58ffaaffb3ff14ff73ff56ff97ffffffff89ff5e67ff64ff5f30ff62b0ffffb070ff50ffa0ffffff5f8980b4ffffffff8bff8eff92ff7957ff2fff706bff82ffffff92646dff3dffffff537dff6bff8bff926799ffff5fff70ffffff7664ff5eff5f8eff62ffa0ffff97ffa089ff79ff82ff74ffff5f9251ffffff62ff9dff938bffff80ff9389ff6dffffff93be92ff69ff91ff82ffffff8b99c0ffa1ffb8ffa0ffffffff6dff389262ff44ff82ffb2ff67ff76acff58ffffffff386257ff6dff45ff4dff2dffff9169ffff805fff8252ff7dffffffff533214ffa0ff69ff677047a9ff95ff8fffff6dffa5ffacff64ff76ff7bff43ffb6ff8eff4cff70ff2dffffffacff76a5ffa0ff92ffa6ff93ffffaca7ffcdff7dffffffff95ff8bffa0b5ffa7acffb3ff9effa6ffb2cf3fff69ffb1ffffff8facffb6ff9aff52ff41ff64ff62ffffff52c4a7ffbbff1fff58ffffff47b6ff52ff8093ffffff5e8fff93ff67ff42ff7dff43ff5970ffffffff70ff588fff67a7ff8bff7dff92ffacff49ff83ff50ff768effff9382b4ffffff5f79ff67ff65ffffff9eff83ff64a7ff70ff43ff6dffff9affa093ffffff678ba6ffff9382ff5e57ffffffff67a78bff9169bdffffffffacbd98ff89ff92ff9aff4cff4fffa0ff70ffffffff8395ffa0ff93ff4c57ff7067ff32ffffa5ff70ffa7ffac59ff2dff8eff76ff5e99ffffff7083ffffffff9970a67bff2dff31ffbfffbdff76ff7dff93ffb3ff4351ffff9effffff7bff99acffc0ff5292ff7dff80ff4aff43ff6dff69ffffff9aff52ffa0ff92ff50ff82a7ffa6ffff76acff5893ffffb5ffacffa7ff36ff2dff45ffffac67ff7dffb2ffb1ff69ff64ffffff99ac92ff58ff51ff95ffa5ffffa5ff97ff9e91ff9f98ffffff9e67ff91ff59ff6570ffffff4c7bff99ffff65ff83ff3d67ff51ff8bffb3ff52ff76ffffff4267ff7bff83ff7664ffff7b32ff49ff43ffffff76ff672d698ebeffffffff76ff677d8eff70ffa0ff9fff74ff80ff9eff95ffff32ff4aff62ff4cffff67ff99ff7b92ffc6ff46ff5effff899effff8b76ffffff50ff4a57ff43ff5eff5fff69ff89ffb4ff328effffff99ff7d89ff8e7035ff91ffffffffffaf6799acffa5ffbdffff6770ffb1ffb6ffc0ffff93ff89ff9980ffff9962ffffff8bff83a576ffff8b9effff9e9fb9ffffffffb3ff8b62ff67ff8992ff69ff97ffb6ff7dff49ff51ff70ff9fff9e98b0ffff83ff7bff91ff8eff43ffff83ff8eff79ff80ff89ff47ff82ff64ffcfff51ff7b5fffffffffffff9e52898014ff1fff8273ffffff7b8970ffffff83ff9eff76ff8bff99ff9757ff4aff4cff51ff1cffa0ff80ffff8e70ff46ff47ff5f67ffffff93ff9e83ff57ffb2ff7bffb369a955ffffa0ff64ff67ff62ffff62ffff58ff50ff5264ff56ff80ff70ffddffffad69ffcd9aff32ff42ffffb6ffa0ff70a6ffffffffb67697ff6dff529effffff6536ff52ff3fffb5ffb1ff45ff7dff9fff99ff56ffff52ff5eff53ff56ffa6ff59ffff5364ff69ffffffa9475fffac93ffc0ffa0ffff4c9dffffffffff5effa3529effb6ff56ff42ffacffa693ff6443ff67ff83ffffff56ff4aff4cffb267ffff525eff36ff42ffffa3ff47ff67ff9eff25ff5265ff49708bffff47ff4fff83ff7bff99ff64ff9fffff47b8ff42ff30ff59ffffffff839db4ff36ffc0ff7bffff5299ff5957ffff834dff9effffff6dffac34ffffffffb2acb4ffbdff51a0ff29ff36ff9effffff99a958ffc4ff5693ffffffa1ffa7ff9d7bff9fffffffff55a7ff9f3fff5fff65ff67ff368b9892ffffffff517b9dff6795ffffffa0ff56ffa338ff36ffd4ff99ffc0ffffff4a55ffa3ff6dff4350ffffff6db458ffc8ffffffbdff658bff6dffa3ffa6ff56ff97ff67ff7d98ffa1ffffffff9aff56ff4a4367ff6dff52ff2fff59ffa6ffffa6ffacff5258ffffff5e43ff9950ffffa398ff7bff7d93ffff65ff52ffaaff2dff43ff59ff9aff67ff4affff6550ff42ffa0708fffffffff52a05eff62ffaaffa5ff36ff29ff70ffd0ffacff5fff65ff64ffffff8b50ffb0ffb6ffa0ff8fff43ff9eff80ffff6552ffffff9a6770ffb2b4ffffffa697ff9aff92ffb5ff65ffffff45b464cfff47ffffff8352ff43ff8fff97ff33ff4d51ffffff65ff41ff4f52ff4dff67ffffff65acff9aff62ff4da6ffb3ffff4d64ff4799ffffff5f8bff8369ffffff4fb5ff5fff65ff49ffff4264ffff92ff5fff51ff62ff5eff65ffff51ff49ff4d64ff70ffffff51644130ffffffa782ff35ff56ff98ff8fffc3ffffff47ff4fa7ff8f92ff9f29ffffffff426749ff52ff41ff4fff51ff70ff65ff62ff9a4cffffff648b4539ffa3ffffff659aff92ffaaff50ffc0ff62ff82ffa0ffffff5fff3f45ff9aff62b6ffc4ffb8ffffff8fff26ff62ff5034ff1cacffffff9eff4c97ff92ff41ff45ff93ff8fff4f52ffffffb3ffa3ff9399ff9298ffffa3ff83706dffffffa6b5ffa0ff82ff29ff92ffffffffa662ff672eff826dff7bff69ffff629affadffd0ffffff51a052ffffffffff32ff65355280ffb0ffa0ff9affc0ff624cc88971ffffff76b0ffffc6ff76ff91ff36ffb4ff43ff9dff6bff5ea0ff9effc4ffffffffffb09aff629989ffffff596bff57ffa6ffb6ffdaff56ffb2ff76ff438fffc4ff69ffffffffa0ff448f6b91ffffffa08fff91ff7dff4fff55ff5effc4ff56ff28ff45ff82ff43ff7651ffb1c0ffffffff5057ff6289ff59ff91ffffffa067ff937dff69ff5effc4ffb6ffffff442eff2645ff34ff76acffffffffa365ff642052ffffffff8b43ff65ff59ffffa767ff1cff24ffb6ff55ff91ff69ffb1ff2dffa6ffdaff41ffffff8b67ff32ff694cff529effffffffa3658fff7b30ff4f706affff55ff59ff67ff5fff82ff92ff6dff64ffffffff41ff8f5fff64a0ff8052ffffffff4392ff80cbffadffa6ffa3ff83ff8fffffff50afffaaff80c4ff6dffffffff595fcbffa3ffadff8fff76ff55ff41ff7dff7152ffffff76afffb5ffa6ff6aff62ffa3ffff67adffbfffb0ffc7b657ffffa7ff97ff91ffff92adff95ff56ff42ff6dff65ff7dff31ffc7ffb8ff8fff67ff93ffb2ffffff6da7ff8ba6ff55ffa198ffff93ff7dff83ff8bffa7ffffff5892ff987bff91ffffff7d67ff6dff65a3ffd1ffffffff4a7dff5967768effffffffadff5667ff8fff7bffa3ff4d38ffa0ffb6ffdaffff9780ff71ffffffff67a0b6ff4cffc4ff9aff65a6ff93ff52ffff97ff675989ffffffff597d4aff25ff56ffffff7da3ff8365ff28ffb3ff4dffd1ff8fff74ff32ff91ff41ff8bffff8bffa0ff425eff52ff6aff50ff7970ffffffff9fffb0674aff62ff80ff32ff4dff58ffffff3038ff58ff76ff59ffadffd2ff79ff14ff6252ff4cff42ff6affff65ff80ff5eff67ffb070ffffff76b0ff588effff58c8ffffffa6ff7662ff93ff92ff9aff32ffff5effb0ff62ffc8ffff76ff9358ff5fffadffaaff80ff32b6ffb2ffffffffffa3a680b6ff4cffa0ff9289ff82ffb8ff64ffff71ff6dffffffff9358ffa0ff80305fff4dffa3ff7dffffa1ff5873ffd2ff32ffffffffa04c5f89ff6a52ffffffffb07d67ff76ff58ffceffb6ff73ff5fff59ff508effffffffa76780ffceff74ff5eff52ff32ffc2ff4cff6aff50ffb0703fffffff5eff734dff67ff5fff82ff92ff6dff6affffffffa680b6ff4cffb5ffa0ff9289ffffffff715fa0ff8052ffb8ff64ffff65ff67ff89ff73ff5fff598effffff7dff5067ff73ff74ffb0ff8fff597012ffffffffff9aadffa3ff8930b0ff80ffffffb0ff5362b6ff56ff42ff32ff82ffc7ffb2ffb8ff58ffffffffff677dff923858ffb0ff50ff768eff6affa0ffffffff9a6558ff82ffb2ff80ff6aff5e70ffffff76b06436b4ffffff5fff64ff71a0ff76ff62ff58ff59ff97ffffffffff678fffa3d0ffb2ff80ff97ffa6a0ffffff67ff978fffa3ff624cff28ff02ffbfffb3ffd4ffb0ff50ffffffff678fb2ff629289ff7dff53ffffff76a0ff80ffffff5fff64ff71ff59a0ff8052ffb093ffffff657dff76ffffffff9283ff89ff594367ffb5ffff675fffa6ff978effffffff5f9d7bff53ff73ff8eff67ff93ffa698ffff80ff5eff55ff56ff58ff98ff65ff83ff7d70518dffffff8fff9aff3dff83ff46ff34ff26ff5eff51ff65ff4dffa3ff93ffecff7dffc0ffadff99ff7152ff36ff41ff1cff29ff08ff91ff53ff74ff50ffffffff47ff8faaff99ffa3a7ff3bffa0ff7dffe0ff526aff67ffb0ffffff478b98ffb8ffffff4d65ff518effffffff67ffa78e50ff98ffffff7b5238ff6aff36ff10ff93ff70ff2dff74ff53ffffff8e5064ffaf82ffffffffffffff8f6b20aaa0ff8bc0ffffa0acff4dff99ff93ffffaca6ff97ffb8ffffac92ffd4ff71ff53ffffff8bff934d42ff10ff38ff5eff57ff32ffffffff2eff5542ff32b08effffffff9989ff91ff8b7bff8fff7dffffff8f7d71ffbdffffffff8fcec1ffaf9aff32ffff91ff43ff4f92ff55ffffff9d35ff4fff99b8ffc4ffd2ffadff8e52ff2844ffffffffff5fa1ff8fa0ff8bff93ffb9ff44ffff9d71ffbeffddffc4ffbfffadff99ffa9ff6492ffa3ff49ffffff93ff718fff7bffa1ffcfffa3ff9dacffecffe6ff67ffffff67ff8f44c0ff56ff53ff34ffd4ffffff93ff6b92ff89ffffff7b8934ff49ffff89a1ff47ffb3ff74b0ffffffff4367ff99ff32928effffff32b0ff74ff42ff82ff67ff6aff5eff52ff9970ffff8fa6ffffffffff49ff5257a3ff5fff8fffa1ff67ff4730ffffff8fff99ff93ffb0ffbfffff7badffffbf9dff67acffffffffff7b8bbe4fff5fff67a1ff4792ffffffffff4db9308ba6ffd298b2ffffffffffff8b708f49ff51ff47ff73ff7bff6d30ff55ff34ffffa3ffb04cffafff5fffffffffff8f495e9838ff18ff2eff56ff44ffffffa68bff97ff91ff55ff7dffa1ff73ffffa7c4ff2fff3bff69ff93ffffff7bff534650ff44ff59ff67ff43ff10ff83ffff91ff8bff3438ff51ff41ff56ff2eff4c42ffb6ffffffffff437bff678bff4cff97ff9170ffc8ffb1ff93ff56ff7d6affffffffff49aa8bff51ffb2ffadffa398ff2dff3fff83ffb1ff43ffffffff6d8fa34cffc4ff10ff7dffffffff658b98ffb1ffb6ff7d38ffffa744ff6affc8ff7152ffffffcfff57ff50b0ffffa752ff71ff02ffb9ff56929effffffffffa7ff92ff524f89ff7d82ff9effb1ff3dff8fff9dff1fffdeff91ff4cffff356bff1eff74ff42ff41ff34ffff4cffffff91ff9e5eff6dff55ffb2ff9a34ff32ff44ff6aff67ff38ffff7dff6bb6ffb8ffff92acb0ffa6ffffff35ff42ff2d2eff49ff6bff3bff39ff82ff3fff73ff55ff30ffffffff3947ff3fff6aff6bff534f16ff9eff41ffffffff33415e3450ffff55ff4fff30ffff8fff47ff53ff41ff93ff305eff3bff5fffffffff7bff9342ff92ff914fff55ff41ff3dffff5530ff6dffff493cff3bff59ff734dffff4dff4fff3d2fffffff55ff5eff498fff91ff4f39ff51ffffffff99494dff39ff55ff3089ffffffffffff51505e364d16ffff89ff5fff496bffffffffff4d4155ff3d65ff4734ffffff97ff3fff6b30ffffffff6d25ff6b3047ffacff8fffff474fffc5ffb6ffd2ff18ff49529862ffffffff9791ff8f4cff99ff98ffffff97ff59ff65ffb4ff4770ffa7ffffff5f6598ff7dffffffff97704cff8bffa9ffb1ffc4ffadff99ff7dffff7dff8b9891ffa1ffffffffc1ff99a0b9ffc4ff98ff7dffa989ffffff4c89ffafff8bff98ff7d8dffffff4c978f52ff36ffffff8d8bffff5e91ff69ff74ff73ff35ff97ff3dff59ff99ffffff99ff8b91ffa7ff9798ffb662ffffff8b98ff93ffc7ffb1ff7dffafffffff7dff2dff3891ff8bffa7ffc4ff56ff51ffa1ff6d42ffa9ffffff4cff498b70ff43ff59ff99ff97ff83ff2effaaffffff83ff49ff47ff2d30ffffffafccd0ffc2ffdeffe0ffc8ff6dffd2ffadffa9ff43ffb1ffb2ff89ffc4ff51ffffffa7ff358bffa3ff517dffffffafffa1ff4793ffaaffc4ff7bff33ff6bffff8b99ffb3ff59ff11ffffffff7da393ff7bff49ffc491ffff8b704c52ffb69effffffff8f98ff2e62ffffffffffa732984dff6bffa9ff97ff8dffc8ffb4ff578bff67ff6dffffffffa33289ff8fff8dff574cff1effff8f70ff9eff44ffc4ff43ff56ffa0ffffffffffffaf8da74cff89ff62ff69ff1cff6dd4ffc4ff24ffbbff83ff98ff14ffffffa3c48bffa042a6ffff4fff55ffa0ffffff51a0ffa3ffa7ff50ff74ffff43ff4cff517dff6bff65ff59ffc0ffa6ffa5ffffffa6ffb0b9ffa7ffad9989ffafffa1ff53ffffff2eff6dffadffaf43ff38ff34ff97ffbdff62ffe8ff52ff51ffb2ffddffd2ffcdff59ffffa7a6ff83ffbfffffffa7c099ff53ffffffffb5b9ff56a7ffa6ffa0c5ff49ffffff4cff4389ff6bff53ff99ffa0ffffff4f4cff2eff4370ff55ff38ff44ff49ff57ff26cc8fffffadff99ff7dffa0ffb6ff8fffa5919a80ffffffff55628dffffffff566aff52ff44ff97ff598fff83ffa9ff5eff64ffa6ffb0ff34ff42ffffff8dff598f92ff69a0ff53ffc4ff99ff9effffffff6d569aff36ffaaff5effff4352ff5fff44ff42ffffaa9effbfff9980ffff92ff62ff34ffa0ff42ff6aff16ffacffffffffff38838da052ff53ffa6ff979dff12ffffffff576aff38ff4db6ff92ff42ff34ffff5752ff73ff69ff91ffffff4dffb662ff43ffff4342ffc4ff4cffbeffa0ffa9ffa1ff55ffffffff7dff913c4dff5fff8fff83ff35ffb6ff17ff4fffffff7d91ff8f51ff26ffffff304347ffffffa3ff4751ff978d5280ffa693ffffffc0ff9e59ff4d8e7663

private lemma ok2 : checkCert 0x200000000000040000001000000210004000001000000000000000000001 0x400410010c5049040040000000000000000000000 5253 9 code2 = true := by
  decide +kernel

private def code3 : ℕ := 0xffffffffff41ff438cff83ff52ff445347ffffffffff4843479680ff34ffffff5343ff8339ffc6ffafff8bffa0ff88ff9affa6ff79ff4cffffffffff4c4987ff5347ff8bff80ff7b62ffffffffffa8ff8896ff9aff93ff91ff4753ffff41ff4762ff45ff10ffb0ff1eff25ff40ffa0ff5aff79ff7b4c5cffffffff9e8b53ffff9183ff52ff9affffff90ff8b8379ff8c55ffff83ff4dffffff53ff4490ff969effffffffff52539e90ff96ff9341ffa6ffffff539dff8b62ff98ffff96ff90ff6279ffffff908355ffa057ffff5cff5585ffffffffffffff4e2ba3ff977d96ffb3ff8cff3dff79ff9370ffffffff96ff93ff47ffa3b98fff87ff29ffadff69ffffffffff879eff8f9743ffbbff297dff8cff4dff8957ff31ff91ffa1ffabffffffff5a55ff49ffffffff9aa055ffb9ffafff41ff9743ffd9ffffffff40a755ff43ff36ff41ffffffff3c5a70ff3849478fffa2ffa3ff3dffffff41ff5a8fffafff45ffa7a1ff9dff2bffffffffffff4947d9aeffa098ffffffff305aff3d559aff44ff01ff5cff64ff62ff29ff9dffaaffbdffa1ff9389ffffff9affa04391ffffffff9aa0a857ff317bff85ffffffffff5243972bff8fffa4ffff4164ff96ff45ff12ff57ff62ff4aff29ffff8cff913dff48ff56ffffff8cff564247ff99ff5aff28ff5cff9affff91ffffffff9a34ff3570ff62ff2fffb3ffbbff2dffbfffb5ff5cff64ff858fff2bff88ff99ff9d55ff36535dff51ffffff5746ff4effa2ffa1ffafff56ffc6ff48ffabff9dff8bffffffff4791ff8cff3831ffafff9dff57ff62ff56ffa8ff85ff9aff4052ff54ffffff48ff40ff41ffabb1ffbfff2bff5cff47ff45ffb8ff964cff83ffffff8c4eff52ffff9a48ff5cff54ff4cffb8ff46ffb1ffffffff48ffa2b9ffc5b5ff4791ff9dffffff5248ff568bff57ff8555ffff54ffaaffffff9854ff85ffffff90ffacff57ffa79eff98ff20ff54ffb4ffba52ff2effa4ffa0ffffff85ff544dff7bff30aaffffff4dffab98ff8862ff368bffff9a29ff9dff51ffa2ffffffff358f9aff96ff41ff9dff51ffa24cffffffa08fff80ff90ff57ff96ff62ff7bff5d5a79ffffffffc1ff499eff7bffffff88ff9341ff87ff34ff90ff44ff4853ff85ffa0ffff98ff395affff354752ffff9eff8cff9aff53ff34ff36ff3bff45ff35ffaaff41ff93ff96ffffffffa7ffa14948ff797bffff49ffbfff79854cff80695fffffffffffffa7b19687ff47ffa6ffa1ffbcff9aff36ff8bff8f5affff9642ffa0ff9eff89ff90ffa5ff2dff25ff44ffffffffffb1805a96ff98ff36ffaaff9eff90ff9a54ffffffffffa6b28796ff91ffa0ff995dffff8fff30ff54ff8b4effff302affffffff53968751ffffffffff4d969987ff8fffa3ff44ffaaff98ffa7ff28ffbeffb4ff1fff51ff54ffa5ff9e57ffffff91a2ff54ff9affaaff57ffffffff968f41ff5dffffffffffa3a1ff918096ff974dffabff90ff34ff2a5affffff4d54ff578b43ff83ffffffffff415362ff99ffa39046ffffffffff8b96b2ff2254ff4eff42ff62ff5140ffffffa1a3ff7bff8fff57ffffff44519affa6ffffffffffaa5749ff56ff974dff9dff7bff46ffa6ff9aff5dff8f99ffffff915dff99ff8fff577dffffffff4d3dff49ff462253ffffffff4d4249ff80ff7dff538b64ffffffff43b18fff89ffa1ff51ff83ff93ff2bff5fff31ffb8ffbfff4dff3dffafff9dffffffa391aaffffffff704eff4dff49ff4442ff8cffc0ff8fffffa7ff8fff445aff46ff38ffffffffff8f254e4962ff8987ffffff7bff2eff36ff4249ffffff967d53ff40ff47ffaaff3cff51ff4e48ffff3dff4eff44564cffffff80ff48ff56ff2aff99ff468fff49ff53ff31ff9dff4dffff4eff5fff4cff56ffffff3942ff4953ff17ff46ff43ff11ff89ff4d97ffffff4d53ff2fff7d3dff57ff41ffffffa799ff8fff64ff42ff89ff9eff90ff80ffa2ffffffa24262ffb4ff70ff54ff46ff5783ffffffff914eff578fff4c515563ffffffff7bff9dff8b49ff4eff4dff40ff90ff93ffa3ff43ff2effbeff28ff46ff89ff85ffffffff5f56ff5749ff46ff51aaff48ffffffa7ff8f49ff89ffaaff5fffffffff44ff3949577bff24ff9fff48ff859aff80ffffff9f9dff4353ffffffff4e2253a2ffffffff8587ff3dff43ff9f39ff404a64ffffffffa73d5dff51ff54ff47ff57ffffffffff854e90ff48ff49ff3bffb1ffc6ff14ffb4ff8f5fffff4e57ffbaff88ff93ff648bffff4dff5499ffffff4157ff98ff88ff3cff80ff48ff64ff565352ffffff404eff85ff53ff5cffffffff408fff91ffa5ff41ff6949ff9dff79ff93ff88ff43ff5cffffffffffff9345b55c5f85ff21ffffffa88fff5753ffffff9d539fffffff8f49899affff9eaaff8bff44ffffff49ff8fff85ff9eff885fff57ff40ffffff35ff445f9aff20ffaa52ffffff8cff96ff4e57ff46ffaeff44ff41ffa2ffffff87ff9f415cffff4985ff40ff89ff8fffaaff5242ffffffff8f9aff8839ff7bff56ffa3ff3dff93ff52ff91ff28ff85ffa2ff404a4c6bffffffff9eff90a8ff87ff9aff8c57ffffff8c5655ff2dffa2ff91ff8bff70ff63ffffffffff87a7ffacb288ff70ffa2ffa8ffffffff87498bff4cff45ff9fffa3ff7dff7091ffa6ff46ffff4c52ffc6ffffffa8a297ffabffffffffff3457ff9d8bff45caff7dffa390ffffffff9083ffa4ff8cff4157ff56ff8bff49ffa7ffff5655ffa2ff63ffff91ff907dff2d994effffffffbf90ff9fff915fff57ffff9fff90aaffadffc6ffcfff35ff49ffa1ffffffff908bff5c42ff9aff9dff526bff97ffffffff36ff984d42ff52ff4cff44ff3cff4eff5456ffffffff52ff903b4dff31ff54ffa2ff9d87ffffadffb3ff9dff7dffbbff9aff8bffabffffff83319fffffaaff5697ffa7ffffffffa78cff9a565599ffffff424cff46ff52ffffffffff90ffbc5770ff31ff4635ff7d47ff28ffffff904dff465cff9aa353ffff4eff53ff4aff45ffffff9fa1ff41ff2bffafff57ff79ff45ff7dffa4ff97ffffffffffa1b28896ff90ffffffff42534d91ff41ffa6ff38ff9a9eff2eff5affffffffff42884eff5cff63ff8c96ff93ff91adffff96ff5a5143ff98ffffffff87ff5629ff43ff3bff4a96ffb1ffa8ff4eff57ffffffffa890ff9aff917dffa1ff5f97ffffffa15f51ff4549ffff9fff3cffb2ffa8ff45ffffffff8cff7d3bff45ffa242ff384eff56ff51ffaaff9a52ffffff45ff4d52ffffc1ffafb2ff29ff38ffffff529dff7dffa3ff9990ff51ffffffff88ff519e4391ff8740ffffffffaf97ffa8ff999affffff52ff4a3890ff4eff5aff42ffb3ffffff425370ffffffffa79953ffa88cffd9ff79ff51555dff89ffffffffaf9990ff91ff9fffffff9dff9f53b1ff4effd9ffbdff93ffa1ffffff57ff4753ff63a3ffff9f55ffffffff973b49ff41ff9fff34ff45ff5fff4aff57ffff3bff4552ff5cff53ffffa7ff42ff45ff8cff53ffacff88ff9aff4aff5affb2ffa6ffc2ff49ffa4ff5cffd9ffbd555dff8bffffff4cff998cffa1ff9fff9eff9dff91ff97ff40ffffffffff498bff529e4dff5dff5aff89ff9dff4090ffa587ff83ffffffffff5746ffab8bff9998ff9affff4dffa193ff9dffa2ffff9387ff4c7962ffffffff574798ffc5ffbdff9dff35ff97ff62ffafff99ff64ffa1ffadffffff49ff4e5fff53ff39ff29ffb8ff62ffb1ff32ff4cff57ffa3ff55ffffff48ff985647ffffff47adffa7998cffffffff4c5fff478cff64ff79ff46ff5cff40ff9a93ffa5ffffffffff47ad5f45ff49ff63ff5dff9fff9791ffffff49ff57ff5547ff9affa7ff29ffff4593ff4eff62ffc5ffbdffa8ff4cffafff9dffabffa1897b73ffffffff539170ff4cff73ff99ffa6ff62ffff8993ff52ff1fff39ff9dff55ff79ff45ff69ffff91ff99ffffffa28093ffb9ffc0ffc3ff89ff9dff7dff63ffacffffac8c83ffffff968bff99ffa5ffa8ff89ff62ff79ff45ff5dff69bfffffffff628b9effffffff52a28093ff64ff9dff99ff96afff9affffffffff9e35ff398cff9aff7d53ff62ffff935dff5aff69ffff937957ffffffffff8b52569eff83ff9affaaffb1ffa2ff91ffffff8b7da3ffffff9a8c64ff93ffffff938362ff45ff89ffffffff7053ff57adff9effabff99ff91ff895dffa59fffffffff445639ffffffff98ff90478bff9dff69ff53ffa2ff96ffabffffffadff96ffa2ff52479380ff73ff4cff40ffffff3cff4952ff57ff53ff51ff2cff45ff4cff44625fffffff43ff51ff4963ff55ffabffbaffa5ff79ff2bff35ff80ffffffab52ff8cff9a5fff8bff83ffffffffff4842ff4c55ff7dff4a70ff64ff57ff5f53ff9fffffff47ff8053ff8bff83ffffab79ffb3ffa3ffa5ff4cff4062ffff55ff70ff57ff56ff53ffffff575dffa3ffa58cffff5562ffffffff449aff57a6ff62ff5dffff5d43ffa3ff53ff4c51ffb1ffffffff7db139ff63ff5aff42ffc8ffa4ff32ff40ff51ffc0ffa3ff47ff62ff8083d9ffff64ff40ff52ff48ff47ffc6ff91ff99ffa8ff32ff79ffffffff47ff519663ffbbffab5dffff3880ffffff5d9eff9a62ffff9a89afffffff53ff4c63ffff43ff5dff47ff52afff48ff9fff38ffffff8047ffb5ff625f938f61

private lemma ok3 : checkCert 0x200000000000000002000000000210104040000000000000000000000001 0x8002000c5049000000000000000000000000000 3333 9 code3 = true := by
  decide +kernel

end Green14Proof_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact Green14Proof_H1.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, false), (162, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H1.ok0
  · exact Green14Proof_H1.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, false), (156, false), (186, true), (142, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H1.ok1
  · exact Green14Proof_H1.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, true), (162, false), (186, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H1.ok2
  · exact Green14Proof_H1.closeBranch ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, true), (116, true)]) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
      (by decide) (by decide +kernel) (by decide +kernel) Green14Proof_H1.ok3
