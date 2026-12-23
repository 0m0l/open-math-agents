import OMAReductions.R_mo_510810_R1

-- Step mo-510810.R1.H2: hypothesis H2 of reduction mo-510810.R1
-- Credit: @pankajarm

namespace OMA_mo_510810_R1_H2

open Function OMA.S_mo_510810

private abbrev State (m : ℕ) := ZMod m × ZMod m × ZMod m

private def pt (m a b c : ℕ) : State m := ((a : ZMod m), (b : ZMod m), (c : ZMod m))

private def Reaches (m : ℕ) (x y : State m) : Prop :=
  ∃ k : ℕ, (step m)^[k] x = y

private lemma Reaches.refl {m : ℕ} (x : State m) : Reaches m x x := ⟨0, rfl⟩

private lemma Reaches.trans {m : ℕ} {x y z : State m}
    (h1 : Reaches m x y) (h2 : Reaches m y z) : Reaches m x z := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  exact ⟨k2 + k1, by rw [iterate_add_apply]⟩

private lemma Reaches.step_one {m : ℕ} (x : State m) : Reaches m x (step m x) := ⟨1, rfl⟩

private lemma step_injective (m : ℕ) : Injective (step m) := by
  have fst (a b c : ZMod m) : (step m (a, b, c)).1 = b := by unfold step; split <;> rfl
  have snd (a b c : ZMod m) : (step m (a, b, c)).2.1 = c := by unfold step; split <;> rfl
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have hb : b = b' := by simpa only [fst] using congrArg Prod.fst h
  have hc : c = c' := by simpa only [snd] using congrArg (fun x : State m => x.2.1) h
  subst b' c'
  have ha : a = a' := by
    by_cases hp : marked m b.val c.val
    · simpa [step, hp] using congrArg (fun x : State m => x.2.2) h
    · simpa [step, hp] using congrArg (fun x : State m => x.2.2) h
  subst a'; rfl

private lemma iterate_mul_fix {α : Type*} {f : α → α} {x : α} {p : ℕ}
    (hp : f^[p] x = x) : ∀ q : ℕ, f^[q * p] x = x
  | 0 => by simp
  | q + 1 => by rw [Nat.succ_mul, iterate_add_apply, hp, iterate_mul_fix hp q]

private lemma Reaches.symm {m : ℕ} [NeZero m] {x y : State m} (h : Reaches m x y) :
    Reaches m y x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (step m)^[n] x)
  have hper : ∃ p : ℕ, 0 < p ∧ (step m)^[p] x = x := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, by omega, (step_injective m).iterate i ?_⟩
      rw [← iterate_add_apply, show i + (j - i) = j by omega]
      exact heq.symm
    · refine ⟨i - j, by omega, (step_injective m).iterate j ?_⟩
      rw [← iterate_add_apply, show j + (i - j) = i by omega]
      exact heq
  obtain ⟨p, hp0, hp⟩ := hper
  let q := (k / p + 1) * p - k
  have hqk : q + k = (k / p + 1) * p := by
    have : k < (k / p + 1) * p := by
      have := Nat.lt_div_mul_add hp0 (a := k)
      nlinarith
    omega
  refine ⟨q, ?_⟩
  rw [← iterate_add_apply, hqk]
  exact iterate_mul_fix hp (k / p + 1)

private lemma marked_odd_iff {h b c : ℕ} :
    marked (2 * h + 1) b c ↔
      (0 < h ∧ b = 2 * h ∧ c = h) ∨
      (b < h ∧ h ≤ c ∧ c < 2 * h + 1 ∧ ¬ (b = 0 ∧ c = h)) ∨
      (h < b ∧ b < 2 * h + 1 ∧ c = 2 * h - b) := by
  unfold marked
  have hmod : (2 * h + 1) % 2 = 1 := by omega
  have hdiv : (2 * h + 1) / 2 = h := by omega
  have hsub : 2 * h + 1 - 1 = 2 * h := by omega
  simp only [hmod, hdiv, hsub, true_and]
  split_ifs with h1 h2
  · rcases h1 with ⟨rfl, rfl⟩
    constructor
    · intro hf; exact hf.elim
    · rintro (⟨hpos, h0, _⟩ | ⟨_, _, _, hn⟩ | ⟨h0, _, _⟩)
      · omega
      · exact hn ⟨rfl, rfl⟩
      · omega
  · rcases h2 with ⟨hb_eq, hc_eq⟩
    have hpos : 0 < h := by
      by_contra h0
      have hh0 : h = 0 := by omega
      exact h1 ⟨by omega, by omega⟩
    exact ⟨fun _ => Or.inl ⟨hpos, hb_eq, hc_eq⟩, fun _ => trivial⟩
  · constructor
    · rintro (⟨hb, hc1, hc2⟩ | ⟨hb1, hb2, hceq⟩)
      · exact Or.inr (Or.inl ⟨hb, hc1, hc2, h1⟩)
      · exact Or.inr (Or.inr ⟨hb1, hb2, hceq⟩)
    · rintro (⟨_, hb, hc⟩ | ⟨hb, hc1, hc2, _⟩ | ⟨hb1, hb2, hceq⟩)
      · exact (h2 ⟨hb, hc⟩).elim
      · exact Or.inl ⟨hb, hc1, hc2⟩
      · exact Or.inr ⟨hb1, hb2, hceq⟩

private lemma step_marked {m a b c : ℕ} [NeZero m] (hb : b < m) (hc : c < m)
    (hmk : marked m b c) :
    step m (pt m a b c) = pt m b c a := by
  unfold step pt
  simp only [ZMod.val_natCast_of_lt hb, ZMod.val_natCast_of_lt hc, if_pos hmk]

private lemma step_unmarked_lt {m a b c : ℕ} [NeZero m] (hb : b < m) (hc : c < m)
    (hmk : ¬ marked m b c) :
    step m (pt m a b c) = pt m b c (a + 1) := by
  unfold step pt
  simp only [ZMod.val_natCast_of_lt hb, ZMod.val_natCast_of_lt hc, if_neg hmk, Nat.cast_add, Nat.cast_one]

private lemma step_unmarked_wrap {m a b c : ℕ} [NeZero m] (ha : a + 1 = m) (hb : b < m) (hc : c < m)
    (hmk : ¬ marked m b c) :
    step m (pt m a b c) = pt m b c 0 := by
  rw [step_unmarked_lt hb hc hmk, ha]
  simp [pt]

private lemma reaches_step_marked {m a b c : ℕ} [NeZero m] (hb : b < m) (hc : c < m)
    (hmk : marked m b c) : Reaches m (pt m a b c) (pt m b c a) := by
  rw [← step_marked hb hc hmk]; exact Reaches.step_one _

private lemma reaches_step_unmarked {m a b c : ℕ} [NeZero m] (hb : b < m) (hc : c < m)
    (hmk : ¬ marked m b c) : Reaches m (pt m a b c) (pt m b c (a + 1)) := by
  rw [← step_unmarked_lt hb hc hmk]; exact Reaches.step_one _

private lemma reaches_step_wrap {m a b c : ℕ} [NeZero m] (ha : a + 1 = m) (hb : b < m) (hc : c < m)
    (hmk : ¬ marked m b c) : Reaches m (pt m a b c) (pt m b c 0) := by
  rw [← step_unmarked_wrap ha hb hc hmk]; exact Reaches.step_one _

/-! ### Three elementary 3-step loops -/

private lemma runFree {m : ℕ} [NeZero m] :
    ∀ (t a b c : ℕ),
      a + t < m → b + t < m → c + t < m →
      (∀ j < t, ¬ marked m (b + j) (c + j) ∧
                ¬ marked m (c + j) (a + j + 1) ∧
                ¬ marked m (a + j + 1) (b + j + 1)) →
      Reaches m (pt m a b c) (pt m (a + t) (b + t) (c + t))
  | 0, a, b, c, _, _, _, _ => by simpa using Reaches.refl (pt m a b c)
  | t + 1, a, b, c, ha, hb, hc, hcond => by
    have h0 := hcond 0 (by omega)
    simp only [Nat.add_zero] at h0
    have s1 := reaches_step_unmarked (m := m) (a := a) (by omega) (by omega) h0.1
    have s2 := reaches_step_unmarked (m := m) (a := b) (by omega) (by omega) h0.2.1
    have s3 := reaches_step_unmarked (m := m) (a := c) (by omega) (by omega) h0.2.2
    have hrest := runFree (m := m) t (a + 1) (b + 1) (c + 1) (by omega) (by omega) (by omega) (fun j hj => by
      have := hcond (j + 1) (by omega)
      simpa only [show a + (j + 1) = a + 1 + j by omega,
                  show b + (j + 1) = b + 1 + j by omega,
                  show c + (j + 1) = c + 1 + j by omega] using this)
    simpa only [show a + 1 + t = a + (t + 1) by omega,
                show b + 1 + t = b + (t + 1) by omega,
                show c + 1 + t = c + (t + 1) by omega] using
      s1.trans (s2.trans (s3.trans hrest))

private lemma runPin2 {m : ℕ} [NeZero m] :
    ∀ (t a b c : ℕ),
      a + t < m → b < m → c + t < m →
      (∀ j < t, ¬ marked m b (c + j) ∧
                marked m (c + j) (a + j + 1) ∧
                ¬ marked m (a + j + 1) b) →
      Reaches m (pt m a b c) (pt m (a + t) b (c + t))
  | 0, a, b, c, _, _, _, _ => by simpa using Reaches.refl (pt m a b c)
  | t + 1, a, b, c, ha, hb, hc, hcond => by
    have h0 := hcond 0 (by omega)
    simp only [Nat.add_zero] at h0
    have s1 := reaches_step_unmarked (m := m) (a := a) hb (by omega) h0.1
    have s2 := reaches_step_marked (m := m) (a := b) (by omega) (by omega) h0.2.1
    have s3 := reaches_step_unmarked (m := m) (a := c) (by omega) hb h0.2.2
    have hrest := runPin2 (m := m) t (a + 1) b (c + 1) (by omega) hb (by omega) (fun j hj => by
      have := hcond (j + 1) (by omega)
      simpa only [show a + (j + 1) = a + 1 + j by omega,
                  show c + (j + 1) = c + 1 + j by omega] using this)
    simpa only [show a + 1 + t = a + (t + 1) by omega,
                show c + 1 + t = c + (t + 1) by omega] using
      s1.trans (s2.trans (s3.trans hrest))

private lemma runPin3 {m : ℕ} [NeZero m] :
    ∀ (t a b c : ℕ),
      a + t < m → b + t < m → c < m →
      (∀ j < t, ¬ marked m (b + j) c ∧
                ¬ marked m c (a + j + 1) ∧
                marked m (a + j + 1) (b + j + 1)) →
      Reaches m (pt m a b c) (pt m (a + t) (b + t) c)
  | 0, a, b, c, _, _, _, _ => by simpa using Reaches.refl (pt m a b c)
  | t + 1, a, b, c, ha, hb, hc, hcond => by
    have h0 := hcond 0 (by omega)
    simp only [Nat.add_zero] at h0
    have s1 := reaches_step_unmarked (m := m) (a := a) (by omega) hc h0.1
    have s2 := reaches_step_unmarked (m := m) (a := b) hc (by omega) h0.2.1
    have s3 := reaches_step_marked (m := m) (a := c) (by omega) (by omega) h0.2.2
    have hrest := runPin3 (m := m) t (a + 1) (b + 1) c (by omega) (by omega) hc (fun j hj => by
      have := hcond (j + 1) (by omega)
      simpa only [show a + (j + 1) = a + 1 + j by omega,
                  show b + (j + 1) = b + 1 + j by omega] using this)
    simpa only [show a + 1 + t = a + (t + 1) by omega,
                show b + 1 + t = b + (t + 1) by omega] using
      s1.trans (s2.trans (s3.trans hrest))

/-! ### Exact wrap-section return map `R` for odd `m = 2 * h + 1` (`h ≥ 3`) -/

private abbrev WReach (h : ℕ) (b c b' c' : ℕ) : Prop :=
  Reaches (2 * h + 1) (pt (2 * h + 1) b c 0) (pt (2 * h + 1) b' c' 0)

private lemma R_hi_1a {h c : ℕ} (hh : 3 ≤ h) (hc : c < 2 * h) :
    WReach h (2 * h) c c 0 := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  exact reaches_step_wrap (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)

private lemma R_hi_1b {h : ℕ} (hh : 3 ≤ h) :
    WReach h (2 * h) (2 * h) (2 * h) 1 := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have s1 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h) (b := 2 * h) (c := 0)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s2 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h) (b := 0) (c := 2 * h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s3 := reaches_step_unmarked (m := 2 * h + 1) (a := 0) (b := 2 * h) (c := 2 * h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s4 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := 2 * h) (c := 1)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact s1.trans (s2.trans (s3.trans s4))

private lemma R_hi_1f {h : ℕ} (hh : 3 ≤ h) :
    WReach h h (2 * h) 0 h := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have s1 := reaches_step_marked (m := 2 * h + 1) (a := h) (b := 2 * h) (c := 0)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s2 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := 0) (c := h)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact s1.trans s2

private lemma R_hi_1g {h : ℕ} (hh : 3 ≤ h) :
    WReach h (h + 1) (2 * h) h (2 * h) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have s1 := reaches_step_marked (m := 2 * h + 1) (a := h + 1) (b := 2 * h) (c := 0)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s2 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h) (b := 0) (c := h + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s3 := reaches_step_unmarked (m := 2 * h + 1) (a := 0) (b := h + 1) (c := 2 * h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p1 := runPin2 (m := 2 * h + 1) (h - 1) (h + 1) (2 * h) 1 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (h + 1 + (h - 1)) (2 * h) (1 + (h - 1)) = pt (2 * h + 1) (2 * h) (2 * h) h := by
    have h1 : h + 1 + (h - 1) = 2 * h := by omega
    have h2 : 1 + (h - 1) = h := by omega
    rw [h1, h2]
  rw [e1] at p1
  have s4 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h) (b := 2 * h) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s5 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := h) (c := 2 * h)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact s1.trans (s2.trans (s3.trans (p1.trans (s4.trans s5))))

private lemma R_hi_1h {h b : ℕ} (hh : 3 ≤ h) (hb1 : h ≤ b) (hb2 : b < 2 * h) :
    WReach h b h h (2 * h - 1 - b) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runPin2 (m := 2 * h + 1) (2 * h - 1 - b) b h 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (b + (2 * h - 1 - b)) h (0 + (2 * h - 1 - b)) =
      pt (2 * h + 1) (2 * h - 1) h (2 * h - 1 - b) := by
    have h1 : b + (2 * h - 1 - b) = 2 * h - 1 := by omega
    have h2 : 0 + (2 * h - 1 - b) = 2 * h - 1 - b := by omega
    rw [h1, h2]
  rw [e1] at p1
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - 1) (b := h) (c := 2 * h - 1 - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2m : 2 * h - 1 + 1 = 2 * h := by omega
  rw [h2m] at s1
  have s2 := reaches_step_marked (m := 2 * h + 1) (a := h) (b := 2 * h - 1 - b) (c := 2 * h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s3 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h - 1 - b) (b := 2 * h) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s4 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := h) (c := 2 * h - 1 - b)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (s3.trans s4)))

private lemma R_hi_1i {h b c : ℕ} (hh : 3 ≤ h) (hb1 : h ≤ b) (hb2 : b < 2 * h)
    (hsum : b + c < 2 * h) :
    WReach h b c c (2 * h - 1 - b) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runPin2 (m := 2 * h + 1) (2 * h - 1 - b - c) b c 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (b + (2 * h - 1 - b - c)) c (0 + (2 * h - 1 - b - c)) =
      pt (2 * h + 1) (2 * h - 1 - c) c (2 * h - 1 - b - c) := by
    have h1 : b + (2 * h - 1 - b - c) = 2 * h - 1 - c := by omega
    have h2 : 0 + (2 * h - 1 - b - c) = 2 * h - 1 - b - c := by omega
    rw [h1, h2]
  rw [e1] at p1
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - 1 - c) (b := c) (c := 2 * h - 1 - b - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1a : 2 * h - 1 - c + 1 = 2 * h - c := by omega
  rw [h1a] at s1
  have s2 := reaches_step_marked (m := 2 * h + 1) (a := c) (b := 2 * h - 1 - b - c) (c := 2 * h - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s3 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h - 1 - b - c) (b := 2 * h - c) (c := c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p2 := runPin2 (m := 2 * h + 1) c (2 * h - c) c (2 * h - 1 - b - c) (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (2 * h - c + c) c (2 * h - 1 - b - c + c) =
      pt (2 * h + 1) (2 * h) c (2 * h - 1 - b) := by
    have h1 : 2 * h - c + c = 2 * h := by omega
    have h2 : 2 * h - 1 - b - c + c = 2 * h - 1 - b := by omega
    rw [h1, h2]
  rw [e2] at p2
  have s4 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := c) (c := 2 * h - 1 - b)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (s3.trans (p2.trans s4))))

private lemma R_hi_1e {h c : ℕ} (hh : 3 ≤ h) (hc1 : h < c) (hc2 : c < 2 * h) :
    WReach h h c (c + 1) (h + 1) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runPin2 (m := 2 * h + 1) (2 * h - c) h c 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (h + (2 * h - c)) c (0 + (2 * h - c)) =
      pt (2 * h + 1) (3 * h - c) c (2 * h - c) := by
    have h1 : h + (2 * h - c) = 3 * h - c := by omega
    have h2 : 0 + (2 * h - c) = 2 * h - c := by omega
    rw [h1, h2]
  rw [e1] at p1
  have s1 := reaches_step_marked (m := 2 * h + 1) (a := 3 * h - c) (b := c) (c := 2 * h - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s2 := reaches_step_marked (m := 2 * h + 1) (a := c) (b := 2 * h - c) (c := 3 * h - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s3 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - c) (b := 3 * h - c) (c := c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p2 := runPin2 (m := 2 * h + 1) (c - h - 1) (3 * h - c) c (2 * h - c + 1)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (3 * h - c + (c - h - 1)) c (2 * h - c + 1 + (c - h - 1)) =
      pt (2 * h + 1) (2 * h - 1) c h := by
    have h1 : 3 * h - c + (c - h - 1) = 2 * h - 1 := by omega
    have h2 : 2 * h - c + 1 + (c - h - 1) = h := by omega
    rw [h1, h2]
  rw [e2] at p2
  have s4 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - 1) (b := c) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2m : 2 * h - 1 + 1 = 2 * h := by omega
  rw [h2m] at s4
  have s5 := reaches_step_unmarked (m := 2 * h + 1) (a := c) (b := h) (c := 2 * h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s6 := reaches_step_unmarked (m := 2 * h + 1) (a := h) (b := 2 * h) (c := c + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s7 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := c + 1) (c := h + 1)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (s3.trans (p2.trans (s4.trans (s5.trans (s6.trans s7)))))))

private lemma R_hi_1j {h b c : ℕ} (hh : 3 ≤ h) (hb1 : h < b) (hb2 : b < 2 * h)
    (hcb : c < b) (hsum : 2 * h < b + c) (hch : c ≠ h) :
    WReach h b c c (2 * h - b) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runPin2 (m := 2 * h + 1) (2 * h - b) b c 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (b + (2 * h - b)) c (0 + (2 * h - b)) =
      pt (2 * h + 1) (2 * h) c (2 * h - b) := by
    have h1 : b + (2 * h - b) = 2 * h := by omega
    have h2 : 0 + (2 * h - b) = 2 * h - b := by omega
    rw [h1, h2]
  rw [e1] at p1
  have s1 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := c) (c := 2 * h - b)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans s1

private lemma R_hi_1k {h b c : ℕ} (hh : 3 ≤ h) (hb1 : h < b) (hb2 : b < 2 * h)
    (hbc : b ≤ c) (hc : c ≤ 2 * h) (hne : ¬ (b = h + 1 ∧ c = 2 * h)) :
    WReach h b c c (2 * h + 1 - b) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runPin2 (m := 2 * h + 1) (2 * h - c) b c 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (b + (2 * h - c)) c (0 + (2 * h - c)) =
      pt (2 * h + 1) (b + 2 * h - c) c (2 * h - c) := by
    have h1 : b + (2 * h - c) = b + 2 * h - c := by omega
    have h2 : 0 + (2 * h - c) = 2 * h - c := by omega
    rw [h1, h2]
  rw [e1] at p1
  have s1 := reaches_step_marked (m := 2 * h + 1) (a := b + 2 * h - c) (b := c) (c := 2 * h - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s2 := reaches_step_marked (m := 2 * h + 1) (a := c) (b := 2 * h - c) (c := b + 2 * h - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s3 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - c) (b := b + 2 * h - c) (c := c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p2 := runPin2 (m := 2 * h + 1) (c - b) (b + 2 * h - c) c (2 * h - c + 1)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (b + 2 * h - c + (c - b)) c (2 * h - c + 1 + (c - b)) =
      pt (2 * h + 1) (2 * h) c (2 * h + 1 - b) := by
    have h1 : b + 2 * h - c + (c - b) = 2 * h := by omega
    have h2 : 2 * h - c + 1 + (c - b) = 2 * h + 1 - b := by omega
    rw [h1, h2]
  rw [e2] at p2
  have s4 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := c) (c := 2 * h + 1 - b)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (s3.trans (p2.trans s4))))

/-! ### Exact wrap-section return map `R` on `Q = {0..h-1}^2 ∪ {(0, h)}` -/

private lemma R_Q_00 {h : ℕ} (hh : 3 ≤ h) :
    WReach h 0 0 (2 * h) (2 * h) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runFree (m := 2 * h + 1) (h - 1) 0 0 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (0 + (h - 1)) (0 + (h - 1)) (0 + (h - 1)) =
      pt (2 * h + 1) (h - 1) (h - 1) (h - 1) := by simp
  rw [e1] at p1
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h - 1) (c := h - 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - 1 + 1 = h := by omega
  rw [h1] at s1
  have s2 := reaches_step_marked (m := 2 * h + 1) (a := h - 1) (b := h - 1) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s3 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h) (c := h - 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h1] at s3
  have s4 := reaches_step_marked (m := 2 * h + 1) (a := h) (b := h - 1) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s5 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h1] at s5
  have p2 := runFree (m := 2 * h + 1) h h h h (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (h + h) (h + h) (h + h) = pt (2 * h + 1) (2 * h) (2 * h) (2 * h) := by
    have h2 : h + h = 2 * h := by omega
    rw [h2]
  rw [e2] at p2
  have s6 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := 2 * h) (c := 2 * h)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (p2.trans s6))))))

private lemma R_Q_01 {h : ℕ} (hh : 3 ≤ h) :
    WReach h 0 1 (2 * h - 1) (2 * h - 1) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runFree (m := 2 * h + 1) (h - 2) 0 1 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (0 + (h - 2)) (1 + (h - 2)) (0 + (h - 2)) =
      pt (2 * h + 1) (h - 2) (h - 1) (h - 2) := by
    have h1 : 0 + (h - 2) = h - 2 := by omega
    have h2 : 1 + (h - 2) = h - 1 := by omega
    rw [h1, h2]
  rw [e1] at p1
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 2) (b := h - 1) (c := h - 2)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - 2 + 1 = h - 1 := by omega
  rw [h1] at s1
  have s2 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h - 2) (c := h - 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2 : h - 1 + 1 = h := by omega
  rw [h2] at s2
  have s3 := reaches_step_marked (m := 2 * h + 1) (a := h - 2) (b := h - 1) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s4 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h) (c := h - 2)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h2] at s4
  have s5 := reaches_step_marked (m := 2 * h + 1) (a := h) (b := h - 2) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s6 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 2) (b := h) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h1] at s6
  have s7 := reaches_step_unmarked (m := 2 * h + 1) (a := h) (b := h) (c := h - 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s8 := reaches_step_marked (m := 2 * h + 1) (a := h) (b := h - 1) (c := h + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s9 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h + 1) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h2] at s9
  have p2 := runFree (m := 2 * h + 1) (h - 1) (h + 1) h h (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (h + 1 + (h - 1)) (h + (h - 1)) (h + (h - 1)) =
      pt (2 * h + 1) (2 * h) (2 * h - 1) (2 * h - 1) := by
    have h3 : h + 1 + (h - 1) = 2 * h := by omega
    have h4 : h + (h - 1) = 2 * h - 1 := by omega
    rw [h3, h4]
  rw [e2] at p2
  have s10 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := 2 * h - 1) (c := 2 * h - 1)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (p2.trans s10))))))))))

private lemma R_Q_0m {h c : ℕ} (hh : 3 ≤ h) (hc1 : 2 ≤ c) (hc2 : c ≤ h - 2) :
    WReach h 0 c (2 * h) (2 * h + 1 - c) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runFree (m := 2 * h + 1) (h - c - 1) 0 c 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (0 + (h - c - 1)) (c + (h - c - 1)) (0 + (h - c - 1)) =
      pt (2 * h + 1) (h - c - 1) (h - 1) (h - c - 1) := by
    have h1 : 0 + (h - c - 1) = h - c - 1 := by omega
    have h2 : c + (h - c - 1) = h - 1 := by omega
    rw [h1, h2]
  rw [e1] at p1
  have p2 := runPin3 (m := 2 * h + 1) c (h - c - 1) (h - 1) (h - c - 1) (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (h - c - 1 + c) (h - 1 + c) (h - c - 1) =
      pt (2 * h + 1) (h - 1) (h + c - 1) (h - c - 1) := by
    have h1 : h - c - 1 + c = h - 1 := by omega
    have h2 : h - 1 + c = h + c - 1 := by omega
    rw [h1, h2]
  rw [e2] at p2
  have p3 := runPin2 (m := 2 * h + 1) 2 (h - 1) (h + c - 1) (h - c - 1) (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e3 : pt (2 * h + 1) (h - 1 + 2) (h + c - 1) (h - c - 1 + 2) =
      pt (2 * h + 1) (h + 1) (h + c - 1) (h - c + 1) := by
    have h1 : h - 1 + 2 = h + 1 := by omega
    have h2 : h - c - 1 + 2 = h - c + 1 := by omega
    rw [h1, h2]
  rw [e3] at p3
  have s1 := reaches_step_marked (m := 2 * h + 1) (a := h + 1) (b := h + c - 1) (c := h - c + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s2 := reaches_step_marked (m := 2 * h + 1) (a := h + c - 1) (b := h - c + 1) (c := h + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s3 := reaches_step_unmarked (m := 2 * h + 1) (a := h - c + 1) (b := h + 1) (c := h + c - 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - c + 1 + 1 = h - c + 2 := by omega
  rw [h1] at s3
  have p4 := runPin2 (m := 2 * h + 1) (c - 2) (h + 1) (h + c - 1) (h - c + 2)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e4 : pt (2 * h + 1) (h + 1 + (c - 2)) (h + c - 1) (h - c + 2 + (c - 2)) =
      pt (2 * h + 1) (h + c - 1) (h + c - 1) h := by
    have h2 : h + 1 + (c - 2) = h + c - 1 := by omega
    have h3 : h - c + 2 + (c - 2) = h := by omega
    rw [h2, h3]
  rw [e4] at p4
  have p5 := runFree (m := 2 * h + 1) (h + 1 - c) (h + c - 1) (h + c - 1) h
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e5 : pt (2 * h + 1) (h + c - 1 + (h + 1 - c)) (h + c - 1 + (h + 1 - c)) (h + (h + 1 - c)) =
      pt (2 * h + 1) (2 * h) (2 * h) (2 * h + 1 - c) := by
    have h2 : h + c - 1 + (h + 1 - c) = 2 * h := by omega
    have h3 : h + (h + 1 - c) = 2 * h + 1 - c := by omega
    rw [h2, h3]
  rw [e5] at p5
  have s4 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := 2 * h) (c := 2 * h + 1 - c)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (p2.trans (p3.trans (s1.trans (s2.trans (s3.trans (p4.trans (p5.trans s4)))))))

private lemma R_Q_0t {h : ℕ} (hh : 3 ≤ h) :
    WReach h 0 (h - 1) (h + 1) (2 * h) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runPin3 (m := 2 * h + 1) (h - 1) 0 (h - 1) 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (0 + (h - 1)) (h - 1 + (h - 1)) 0 =
      pt (2 * h + 1) (h - 1) (2 * h - 2) 0 := by
    have h1 : 0 + (h - 1) = h - 1 := by omega
    have h2 : h - 1 + (h - 1) = 2 * h - 2 := by omega
    rw [h1, h2]
  rw [e1] at p1
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := 2 * h - 2) (c := 0)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - 1 + 1 = h := by omega
  rw [h1] at s1
  have s2 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - 2) (b := 0) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2 : 2 * h - 2 + 1 = 2 * h - 1 := by omega
  rw [h2] at s2
  have s3 := reaches_step_unmarked (m := 2 * h + 1) (a := 0) (b := h) (c := 2 * h - 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s4 := reaches_step_marked (m := 2 * h + 1) (a := h) (b := 2 * h - 1) (c := 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s5 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h - 1) (b := 1) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s6 := reaches_step_unmarked (m := 2 * h + 1) (a := 1) (b := h) (c := 2 * h - 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p2 := runPin2 (m := 2 * h + 1) (h - 2) h (2 * h - 1) 2 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (h + (h - 2)) (2 * h - 1) (2 + (h - 2)) =
      pt (2 * h + 1) (2 * h - 2) (2 * h - 1) h := by
    have h3 : h + (h - 2) = 2 * h - 2 := by omega
    have h4 : 2 + (h - 2) = h := by omega
    rw [h3, h4]
  rw [e2] at p2
  have s7 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - 2) (b := 2 * h - 1) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h2] at s7
  have s8 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - 1) (b := h) (c := 2 * h - 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h5 : 2 * h - 1 + 1 = 2 * h := by omega
  rw [h5] at s8
  have s9 := reaches_step_unmarked (m := 2 * h + 1) (a := h) (b := 2 * h - 1) (c := 2 * h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s10 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - 1) (b := 2 * h) (c := h + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h5] at s10
  have s11 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := h + 1) (c := 2 * h)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (p2.trans (s7.trans (s8.trans (s9.trans (s10.trans s11)))))))))))

private lemma R_Q_0h {h : ℕ} (hh : 3 ≤ h) :
    WReach h 0 h h (2 * h - 1) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runPin3 (m := 2 * h + 1) (h - 1) 0 h 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (0 + (h - 1)) (h + (h - 1)) 0 =
      pt (2 * h + 1) (h - 1) (2 * h - 1) 0 := by
    have h1 : 0 + (h - 1) = h - 1 := by omega
    have h2 : h + (h - 1) = 2 * h - 1 := by omega
    rw [h1, h2]
  rw [e1] at p1
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := 2 * h - 1) (c := 0)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - 1 + 1 = h := by omega
  rw [h1] at s1
  have s2 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - 1) (b := 0) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2 : 2 * h - 1 + 1 = 2 * h := by omega
  rw [h2] at s2
  have s3 := reaches_step_unmarked (m := 2 * h + 1) (a := 0) (b := h) (c := 2 * h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p2 := runPin2 (m := 2 * h + 1) (h - 1) h (2 * h) 1 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (h + (h - 1)) (2 * h) (1 + (h - 1)) =
      pt (2 * h + 1) (2 * h - 1) (2 * h) h := by
    have h3 : h + (h - 1) = 2 * h - 1 := by omega
    have h4 : 1 + (h - 1) = h := by omega
    rw [h3, h4]
  rw [e2] at p2
  have s4 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h - 1) (b := 2 * h) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s5 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := h) (c := 2 * h - 1)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (s3.trans (p2.trans (s4.trans s5)))))

private lemma R_Q_hc {h c : ℕ} (hh : 3 ≤ h) (hc : c < h - 1) :
    WReach h (h - 1) c h (2 * h - 2 - c) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := c) (c := 0)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - 1 + 1 = h := by omega
  rw [h1] at s1
  have s2 := reaches_step_unmarked (m := 2 * h + 1) (a := c) (b := 0) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s3 := reaches_step_unmarked (m := 2 * h + 1) (a := 0) (b := h) (c := c + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p1 := runPin2 (m := 2 * h + 1) (h - 2 - c) h (c + 1) 1 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (h + (h - 2 - c)) (c + 1) (1 + (h - 2 - c)) =
      pt (2 * h + 1) (2 * h - 2 - c) (c + 1) (h - 1 - c) := by
    have ha : h + (h - 2 - c) = 2 * h - 2 - c := by omega
    have hb : 1 + (h - 2 - c) = h - 1 - c := by omega
    rw [ha, hb]
  rw [e1] at p1
  have s4 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - 2 - c) (b := c + 1) (c := h - 1 - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2 : 2 * h - 2 - c + 1 = 2 * h - 1 - c := by omega
  rw [h2] at s4
  have s5 := reaches_step_marked (m := 2 * h + 1) (a := c + 1) (b := h - 1 - c) (c := 2 * h - 1 - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s6 := reaches_step_marked (m := 2 * h + 1) (a := h - 1 - c) (b := 2 * h - 1 - c) (c := c + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p2 := runPin2 (m := 2 * h + 1) (c + 1) (2 * h - 1 - c) (c + 1) (h - 1 - c)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (2 * h - 1 - c + (c + 1)) (c + 1) (h - 1 - c + (c + 1)) =
      pt (2 * h + 1) (2 * h) (c + 1) h := by
    have ha : 2 * h - 1 - c + (c + 1) = 2 * h := by omega
    have hb : h - 1 - c + (c + 1) = h := by omega
    rw [ha, hb]
  rw [e2] at p2
  have s7 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h) (b := c + 1) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p3 := runPin3 (m := 2 * h + 1) (h - 2 - c) (c + 1) h (2 * h) (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e3 : pt (2 * h + 1) (c + 1 + (h - 2 - c)) (h + (h - 2 - c)) (2 * h) =
      pt (2 * h + 1) (h - 1) (2 * h - 2 - c) (2 * h) := by
    have ha : c + 1 + (h - 2 - c) = h - 1 := by omega
    have hb : h + (h - 2 - c) = 2 * h - 2 - c := by omega
    rw [ha, hb]
  rw [e3] at p3
  have s8 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := 2 * h - 2 - c) (c := 2 * h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h1] at s8
  have s9 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h - 2 - c) (b := 2 * h) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s10 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := h) (c := 2 * h - 2 - c)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact s1.trans (s2.trans (s3.trans (p1.trans (s4.trans (s5.trans (s6.trans (p2.trans (s7.trans (p3.trans (s8.trans (s9.trans s10)))))))))))

private lemma R_Q_hh {h : ℕ} (hh : 3 ≤ h) :
    WReach h (h - 1) (h - 1) (h + 1) (h + 1) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h - 1) (c := 0)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - 1 + 1 = h := by omega
  rw [h1] at s1
  have s2 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := 0) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h1] at s2
  have s3 := reaches_step_unmarked (m := 2 * h + 1) (a := 0) (b := h) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p1 := runPin2 (m := 2 * h + 1) (h - 1) h h 1 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (h + (h - 1)) h (1 + (h - 1)) =
      pt (2 * h + 1) (2 * h - 1) h h := by
    have ha : h + (h - 1) = 2 * h - 1 := by omega
    have hb : 1 + (h - 1) = h := by omega
    rw [ha, hb]
  rw [e1] at p1
  have s4 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - 1) (b := h) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2 : 2 * h - 1 + 1 = 2 * h := by omega
  rw [h2] at s4
  have s5 := reaches_step_unmarked (m := 2 * h + 1) (a := h) (b := h) (c := 2 * h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s6 := reaches_step_unmarked (m := 2 * h + 1) (a := h) (b := 2 * h) (c := h + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s7 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := h + 1) (c := h + 1)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact s1.trans (s2.trans (s3.trans (p1.trans (s4.trans (s5.trans (s6.trans s7))))))

private lemma R_Q_m0 {h b : ℕ} (hh : 3 ≤ h) (hb1 : 1 ≤ b) (hb2 : b ≤ h - 2) :
    WReach h b 0 (2 * h - b) (2 * h) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runFree (m := 2 * h + 1) (h - 1 - b) b 0 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (b + (h - 1 - b)) (0 + (h - 1 - b)) (0 + (h - 1 - b)) =
      pt (2 * h + 1) (h - 1) (h - 1 - b) (h - 1 - b) := by
    have ha : b + (h - 1 - b) = h - 1 := by omega
    have hb : 0 + (h - 1 - b) = h - 1 - b := by omega
    rw [ha, hb]
  rw [e1] at p1
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h - 1 - b) (c := h - 1 - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - 1 + 1 = h := by omega
  rw [h1] at s1
  have s2 := reaches_step_marked (m := 2 * h + 1) (a := h - 1 - b) (b := h - 1 - b) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p2 := runPin3 (m := 2 * h + 1) b (h - 1 - b) h (h - 1 - b) (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (h - 1 - b + b) (h + b) (h - 1 - b) =
      pt (2 * h + 1) (h - 1) (h + b) (h - 1 - b) := by
    have ha : h - 1 - b + b = h - 1 := by omega
    rw [ha]
  rw [e2] at p2
  have s3 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h + b) (c := h - 1 - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h1] at s3
  have s4 := reaches_step_marked (m := 2 * h + 1) (a := h + b) (b := h - 1 - b) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s5 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1 - b) (b := h) (c := h + b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2 : h - 1 - b + 1 = h - b := by omega
  rw [h2] at s5
  have s6 := reaches_step_marked (m := 2 * h + 1) (a := h) (b := h + b) (c := h - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s7 := reaches_step_marked (m := 2 * h + 1) (a := h + b) (b := h - b) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p3 := runPin3 (m := 2 * h + 1) (b - 1) (h - b) h (h + b) (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e3 : pt (2 * h + 1) (h - b + (b - 1)) (h + (b - 1)) (h + b) =
      pt (2 * h + 1) (h - 1) (h + b - 1) (h + b) := by
    have ha : h - b + (b - 1) = h - 1 := by omega
    have hb : h + (b - 1) = h + b - 1 := by omega
    rw [ha, hb]
  rw [e3] at p3
  have s8 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h + b - 1) (c := h + b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h1] at s8
  have s9 := reaches_step_unmarked (m := 2 * h + 1) (a := h + b - 1) (b := h + b) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h3 : h + b - 1 + 1 = h + b := by omega
  rw [h3] at s9
  have p4 := runFree (m := 2 * h + 1) (h - b) (h + b) h (h + b) (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e4 : pt (2 * h + 1) (h + b + (h - b)) (h + (h - b)) (h + b + (h - b)) =
      pt (2 * h + 1) (2 * h) (2 * h - b) (2 * h) := by
    have ha : h + b + (h - b) = 2 * h := by omega
    have hb : h + (h - b) = 2 * h - b := by omega
    rw [ha, hb]
  rw [e4] at p4
  have s10 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := 2 * h - b) (c := 2 * h)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (p2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (p3.trans (s8.trans (s9.trans (p4.trans s10))))))))))))

private lemma R_Q_lo {h b c : ℕ} (hh : 3 ≤ h) (hc1 : 1 ≤ c) (hcb : c ≤ b) (hb2 : b ≤ h - 2) :
    WReach h b c (2 * h - 1 - b) (2 * h - c) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runFree (m := 2 * h + 1) (h - 1 - b) b c 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (b + (h - 1 - b)) (c + (h - 1 - b)) (0 + (h - 1 - b)) =
      pt (2 * h + 1) (h - 1) (h - 1 - b + c) (h - 1 - b) := by
    have ha : b + (h - 1 - b) = h - 1 := by omega
    have hb : c + (h - 1 - b) = h - 1 - b + c := by omega
    have hc : 0 + (h - 1 - b) = h - 1 - b := by omega
    rw [ha, hb, hc]
  rw [e1] at p1
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h - 1 - b + c) (c := h - 1 - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - 1 + 1 = h := by omega
  rw [h1] at s1
  have s2 := reaches_step_marked (m := 2 * h + 1) (a := h - 1 - b + c) (b := h - 1 - b) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p2 := runPin3 (m := 2 * h + 1) (b + 1 - c) (h - 1 - b) h (h - 1 - b + c)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (h - 1 - b + (b + 1 - c)) (h + (b + 1 - c)) (h - 1 - b + c) =
      pt (2 * h + 1) (h - c) (h + b + 1 - c) (h - 1 - b + c) := by
    have ha : h - 1 - b + (b + 1 - c) = h - c := by omega
    have hb : h + (b + 1 - c) = h + b + 1 - c := by omega
    rw [ha, hb]
  rw [e2] at p2
  have s3 := reaches_step_marked (m := 2 * h + 1) (a := h - c) (b := h + b + 1 - c) (c := h - 1 - b + c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s4 := reaches_step_unmarked (m := 2 * h + 1) (a := h + b + 1 - c) (b := h - 1 - b + c) (c := h - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2 : h + b + 1 - c + 1 = h + b + 2 - c := by omega
  rw [h2] at s4
  have s5 := reaches_step_marked (m := 2 * h + 1) (a := h - 1 - b + c) (b := h - c) (c := h + b + 2 - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p3 := runPin3 (m := 2 * h + 1) (c - 1) (h - c) (h + b + 2 - c) (h - 1 - b + c)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e3 : pt (2 * h + 1) (h - c + (c - 1)) (h + b + 2 - c + (c - 1)) (h - 1 - b + c) =
      pt (2 * h + 1) (h - 1) (h + b + 1) (h - 1 - b + c) := by
    have ha : h - c + (c - 1) = h - 1 := by omega
    have hb : h + b + 2 - c + (c - 1) = h + b + 1 := by omega
    rw [ha, hb]
  rw [e3] at p3
  have s6 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h + b + 1) (c := h - 1 - b + c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h1] at s6
  have s7 := reaches_step_marked (m := 2 * h + 1) (a := h + b + 1) (b := h - 1 - b + c) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p4 := runPin3 (m := 2 * h + 1) (b - c) (h - 1 - b + c) h (h + b + 1)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e4 : pt (2 * h + 1) (h - 1 - b + c + (b - c)) (h + (b - c)) (h + b + 1) =
      pt (2 * h + 1) (h - 1) (h + b - c) (h + b + 1) := by
    have ha : h - 1 - b + c + (b - c) = h - 1 := by omega
    have hb : h + (b - c) = h + b - c := by omega
    rw [ha, hb]
  rw [e4] at p4
  have s8 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h + b - c) (c := h + b + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h1] at s8
  have s9 := reaches_step_unmarked (m := 2 * h + 1) (a := h + b - c) (b := h + b + 1) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h3 : h + b - c + 1 = h + b + 1 - c := by omega
  rw [h3] at s9
  have p5 := runFree (m := 2 * h + 1) (h - 1 - b) (h + b + 1) h (h + b + 1 - c)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e5 : pt (2 * h + 1) (h + b + 1 + (h - 1 - b)) (h + (h - 1 - b)) (h + b + 1 - c + (h - 1 - b)) =
      pt (2 * h + 1) (2 * h) (2 * h - 1 - b) (2 * h - c) := by
    have ha : h + b + 1 + (h - 1 - b) = 2 * h := by omega
    have hb : h + (h - 1 - b) = 2 * h - 1 - b := by omega
    have hc : h + b + 1 - c + (h - 1 - b) = 2 * h - c := by omega
    rw [ha, hb, hc]
  rw [e5] at p5
  have s10 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := 2 * h - 1 - b) (c := 2 * h - c)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (p2.trans (s3.trans (s4.trans (s5.trans (p3.trans (s6.trans (s7.trans (p4.trans (s8.trans (s9.trans (p5.trans s10)))))))))))))

private lemma R_Q_sp {h b : ℕ} (hh : 3 ≤ h) (hb1 : 1 ≤ b) (hb2 : b + 1 ≤ h - 2) :
    WReach h b (b + 1) (2 * h - 1 - b) (2 * h - 1 - b) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runFree (m := 2 * h + 1) (h - 2 - b) b (b + 1) 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (b + (h - 2 - b)) (b + 1 + (h - 2 - b)) (0 + (h - 2 - b)) =
      pt (2 * h + 1) (h - 2) (h - 1) (h - 2 - b) := by
    have ha : b + (h - 2 - b) = h - 2 := by omega
    have hb : b + 1 + (h - 2 - b) = h - 1 := by omega
    have hc : 0 + (h - 2 - b) = h - 2 - b := by omega
    rw [ha, hb, hc]
  rw [e1] at p1
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 2) (b := h - 1) (c := h - 2 - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - 2 + 1 = h - 1 := by omega
  rw [h1] at s1
  have s2 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h - 2 - b) (c := h - 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2 : h - 1 + 1 = h := by omega
  rw [h2] at s2
  have s3 := reaches_step_marked (m := 2 * h + 1) (a := h - 2 - b) (b := h - 1) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s4 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h) (c := h - 2 - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h2] at s4
  have s5 := reaches_step_marked (m := 2 * h + 1) (a := h) (b := h - 2 - b) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p2 := runPin3 (m := 2 * h + 1) (b + 1) (h - 2 - b) h h (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (h - 2 - b + (b + 1)) (h + (b + 1)) h =
      pt (2 * h + 1) (h - 1) (h + b + 1) h := by
    have ha : h - 2 - b + (b + 1) = h - 1 := by omega
    have hb : h + (b + 1) = h + b + 1 := by omega
    rw [ha, hb]
  rw [e2] at p2
  have s6 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h + b + 1) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h2] at s6
  have p3 := runFree (m := 2 * h + 1) (h - 1 - b) (h + b + 1) h h (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e3 : pt (2 * h + 1) (h + b + 1 + (h - 1 - b)) (h + (h - 1 - b)) (h + (h - 1 - b)) =
      pt (2 * h + 1) (2 * h) (2 * h - 1 - b) (2 * h - 1 - b) := by
    have ha : h + b + 1 + (h - 1 - b) = 2 * h := by omega
    have hb : h + (h - 1 - b) = 2 * h - 1 - b := by omega
    rw [ha, hb]
  rw [e3] at p3
  have s7 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := 2 * h - 1 - b) (c := 2 * h - 1 - b)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (p2.trans (s6.trans (p3.trans s7))))))))

private lemma R_Q_up {h b c : ℕ} (hh : 3 ≤ h) (hb1 : 1 ≤ b) (hbc : b + 2 ≤ c) (hc : c ≤ h - 2) :
    WReach h b c (2 * h - b) (2 * h + 1 - c) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have p1 := runFree (m := 2 * h + 1) (h - 1 - c) b c 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (b + (h - 1 - c)) (c + (h - 1 - c)) (0 + (h - 1 - c)) =
      pt (2 * h + 1) (h - 1 - c + b) (h - 1) (h - 1 - c) := by
    have ha : b + (h - 1 - c) = h - 1 - c + b := by omega
    have hb : c + (h - 1 - c) = h - 1 := by omega
    have hc' : 0 + (h - 1 - c) = h - 1 - c := by omega
    rw [ha, hb, hc']
  rw [e1] at p1
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1 - c + b) (b := h - 1) (c := h - 1 - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - 1 - c + b + 1 = h - c + b := by omega
  rw [h1] at s1
  have s2 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h - 1 - c) (c := h - c + b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2 : h - 1 + 1 = h := by omega
  rw [h2] at s2
  have s3 := reaches_step_marked (m := 2 * h + 1) (a := h - 1 - c) (b := h - c + b) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p2 := runPin3 (m := 2 * h + 1) (c - 1 - b) (h - c + b) h (h - 1 - c)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (h - c + b + (c - 1 - b)) (h + (c - 1 - b)) (h - 1 - c) =
      pt (2 * h + 1) (h - 1) (h + c - 1 - b) (h - 1 - c) := by
    have ha : h - c + b + (c - 1 - b) = h - 1 := by omega
    have hb : h + (c - 1 - b) = h + c - 1 - b := by omega
    rw [ha, hb]
  rw [e2] at p2
  have s4 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h + c - 1 - b) (c := h - 1 - c)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h2] at s4
  have s5 := reaches_step_marked (m := 2 * h + 1) (a := h + c - 1 - b) (b := h - 1 - c) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p3 := runPin3 (m := 2 * h + 1) (b + 1) (h - 1 - c) h (h + c - 1 - b)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e3 : pt (2 * h + 1) (h - 1 - c + (b + 1)) (h + (b + 1)) (h + c - 1 - b) =
      pt (2 * h + 1) (h - c + b) (h + b + 1) (h + c - 1 - b) := by
    have ha : h - 1 - c + (b + 1) = h - c + b := by omega
    have hb : h + (b + 1) = h + b + 1 := by omega
    rw [ha, hb]
  rw [e3] at p3
  have s6 := reaches_step_unmarked (m := 2 * h + 1) (a := h - c + b) (b := h + b + 1) (c := h + c - 1 - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s7 := reaches_step_marked (m := 2 * h + 1) (a := h + b + 1) (b := h + c - 1 - b) (c := h - c + b + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s8 := reaches_step_marked (m := 2 * h + 1) (a := h + c - 1 - b) (b := h - c + b + 1) (c := h + b + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p4 := runPin3 (m := 2 * h + 1) (c - 2 - b) (h - c + b + 1) (h + b + 1) (h + c - 1 - b)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e4 : pt (2 * h + 1) (h - c + b + 1 + (c - 2 - b)) (h + b + 1 + (c - 2 - b)) (h + c - 1 - b) =
      pt (2 * h + 1) (h - 1) (h + c - 1) (h + c - 1 - b) := by
    have ha : h - c + b + 1 + (c - 2 - b) = h - 1 := by omega
    have hb : h + b + 1 + (c - 2 - b) = h + c - 1 := by omega
    rw [ha, hb]
  rw [e4] at p4
  have s9 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := h + c - 1) (c := h + c - 1 - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h2] at s9
  have p5 := runFree (m := 2 * h + 1) (h + 1 - c) (h + c - 1) (h + c - 1 - b) h
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e5 : pt (2 * h + 1) (h + c - 1 + (h + 1 - c)) (h + c - 1 - b + (h + 1 - c)) (h + (h + 1 - c)) =
      pt (2 * h + 1) (2 * h) (2 * h - b) (2 * h + 1 - c) := by
    have ha : h + c - 1 + (h + 1 - c) = 2 * h := by omega
    have hb : h + c - 1 - b + (h + 1 - c) = 2 * h - b := by omega
    have hc' : h + (h + 1 - c) = 2 * h + 1 - c := by omega
    rw [ha, hb, hc']
  rw [e5] at p5
  have s10 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := 2 * h - b) (c := 2 * h + 1 - c)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact p1.trans (s1.trans (s2.trans (s3.trans (p2.trans (s4.trans (s5.trans (p3.trans (s6.trans (s7.trans (s8.trans (p4.trans (s9.trans (p5.trans s10)))))))))))))

private lemma R_Q_mt {h b : ℕ} (hh : 3 ≤ h) (hb1 : 1 ≤ b) (hb2 : b ≤ h - 2) :
    WReach h b (h - 1) (2 * h + 1 - b) (h + 2) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have s1 := reaches_step_unmarked (m := 2 * h + 1) (a := b) (b := h - 1) (c := 0)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s2 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := 0) (c := b + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h1 : h - 1 + 1 = h := by omega
  rw [h1] at s2
  have s3 := reaches_step_marked (m := 2 * h + 1) (a := 0) (b := b + 1) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p1 := runPin3 (m := 2 * h + 1) (h - 2 - b) (b + 1) h 0 (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e1 : pt (2 * h + 1) (b + 1 + (h - 2 - b)) (h + (h - 2 - b)) 0 =
      pt (2 * h + 1) (h - 1) (2 * h - 2 - b) 0 := by
    have ha : b + 1 + (h - 2 - b) = h - 1 := by omega
    have hb : h + (h - 2 - b) = 2 * h - 2 - b := by omega
    rw [ha, hb]
  rw [e1] at p1
  have s4 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := 2 * h - 2 - b) (c := 0)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h1] at s4
  have s5 := reaches_step_unmarked (m := 2 * h + 1) (a := 2 * h - 2 - b) (b := 0) (c := h)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have h2 : 2 * h - 2 - b + 1 = 2 * h - 1 - b := by omega
  rw [h2] at s5
  have s6 := reaches_step_unmarked (m := 2 * h + 1) (a := 0) (b := h) (c := 2 * h - 1 - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s7 := reaches_step_unmarked (m := 2 * h + 1) (a := h) (b := 2 * h - 1 - b) (c := 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s8 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h - 1 - b) (b := 1) (c := h + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p2 := runPin3 (m := 2 * h + 1) (b - 1) 1 (h + 1) (2 * h - 1 - b)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e2 : pt (2 * h + 1) (1 + (b - 1)) (h + 1 + (b - 1)) (2 * h - 1 - b) =
      pt (2 * h + 1) b (h + b) (2 * h - 1 - b) := by
    have ha : 1 + (b - 1) = b := by omega
    have hb : h + 1 + (b - 1) = h + b := by omega
    rw [ha, hb]
  rw [e2] at p2
  have s9 := reaches_step_unmarked (m := 2 * h + 1) (a := b) (b := h + b) (c := 2 * h - 1 - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s10 := reaches_step_marked (m := 2 * h + 1) (a := h + b) (b := 2 * h - 1 - b) (c := b + 1)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have s11 := reaches_step_marked (m := 2 * h + 1) (a := 2 * h - 1 - b) (b := b + 1) (c := h + b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  have p3 := runPin3 (m := 2 * h + 1) (h - 2 - b) (b + 1) (h + b) (2 * h - 1 - b)
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e3 : pt (2 * h + 1) (b + 1 + (h - 2 - b)) (h + b + (h - 2 - b)) (2 * h - 1 - b) =
      pt (2 * h + 1) (h - 1) (2 * h - 2) (2 * h - 1 - b) := by
    have ha : b + 1 + (h - 2 - b) = h - 1 := by omega
    have hb : h + b + (h - 2 - b) = 2 * h - 2 := by omega
    rw [ha, hb]
  rw [e3] at p3
  have s12 := reaches_step_unmarked (m := 2 * h + 1) (a := h - 1) (b := 2 * h - 2) (c := 2 * h - 1 - b)
    (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  rw [h1] at s12
  have p4 := runFree (m := 2 * h + 1) 2 (2 * h - 2) (2 * h - 1 - b) h
    (by omega) (by omega) (by omega) (fun j hj => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [marked_odd_iff] <;> omega)
  have e4 : pt (2 * h + 1) (2 * h - 2 + 2) (2 * h - 1 - b + 2) (h + 2) =
      pt (2 * h + 1) (2 * h) (2 * h + 1 - b) (h + 2) := by
    have ha : 2 * h - 2 + 2 = 2 * h := by omega
    have hb : 2 * h - 1 - b + 2 = 2 * h + 1 - b := by omega
    rw [ha, hb]
  rw [e4] at p4
  have s13 := reaches_step_wrap (m := 2 * h + 1) (a := 2 * h) (b := 2 * h + 1 - b) (c := h + 2)
    (by omega) (by omega) (by omega) (by rw [marked_odd_iff]; omega)
  exact s1.trans (s2.trans (s3.trans (p1.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (p2.trans (s9.trans (s10.trans (s11.trans (p3.trans (s12.trans (p4.trans s13)))))))))))))))

/-! ### Induced first-return map `F` on `Q = {0..h-1}^2 ∪ {(0, h)}` -/

private lemma F_col0 {h b : ℕ} (hh : 3 ≤ h) (hb : b < h - 1) :
    WReach h b 0 (b + 1) 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    exact (R_Q_00 hh).trans ((R_hi_1b hh).trans (R_hi_1a hh (by omega)))
  · have r1 := R_Q_m0 hh (b := b) (by omega) (by omega)
    have r2 := R_hi_1k hh (b := 2 * h - b) (c := 2 * h) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h1 : 2 * h + 1 - (2 * h - b) = b + 1 := by omega
    rw [h1] at r2
    have r3 := R_hi_1a hh (c := b + 1) (by omega)
    exact r1.trans (r2.trans r3)

private lemma F_last_col {h c : ℕ} (hh : 3 ≤ h) (hc : c < h - 2) :
    WReach h (h - 1) c (c + 1) (h - 2) := by
  have r1 := R_Q_hc hh (c := c) (by omega)
  have r2 := R_hi_1e hh (c := 2 * h - 2 - c) (by omega) (by omega)
  have h1 : 2 * h - 2 - c + 1 = 2 * h - 1 - c := by omega
  rw [h1] at r2
  have r3 := R_hi_1j hh (b := 2 * h - 1 - c) (c := h + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 : 2 * h - (2 * h - 1 - c) = c + 1 := by omega
  rw [h2] at r3
  have r4 := R_hi_1i hh (b := h + 1) (c := c + 1) (by omega) (by omega) (by omega)
  have h3 : 2 * h - 1 - (h + 1) = h - 2 := by omega
  rw [h3] at r4
  exact r1.trans (r2.trans (r3.trans r4))

private lemma F_last_col_end {h : ℕ} (hh : 3 ≤ h) :
    WReach h (h - 1) (h - 2) (h - 1) (h - 1) := by
  have r1 := R_Q_hc hh (c := h - 2) (by omega)
  have h1 : 2 * h - 2 - (h - 2) = h := by omega
  rw [h1] at r1
  have r2 := R_hi_1h hh (b := h) (by omega) (by omega)
  have h2 : 2 * h - 1 - h = h - 1 := by omega
  rw [h2] at r2
  have r3 := R_hi_1i hh (b := h) (c := h - 1) (by omega) (by omega) (by omega)
  rw [h2] at r3
  exact r1.trans (r2.trans r3)

private lemma F_corner {h : ℕ} (hh : 3 ≤ h) :
    WReach h (h - 1) (h - 1) (h - 2) (h - 1) := by
  have r1 := R_Q_hh hh
  have r2 := R_hi_1k hh (b := h + 1) (c := h + 1) (by omega) (by omega) le_rfl (by omega) (by omega)
  have h1 : 2 * h + 1 - (h + 1) = h := by omega
  rw [h1] at r2
  have r3 := R_hi_1h hh (b := h + 1) (by omega) (by omega)
  have h2 : 2 * h - 1 - (h + 1) = h - 2 := by omega
  rw [h2] at r3
  have r4 := R_hi_1i hh (b := h) (c := h - 2) (by omega) (by omega) (by omega)
  have h3 : 2 * h - 1 - h = h - 1 := by omega
  rw [h3] at r4
  exact r1.trans (r2.trans (r3.trans r4))

private lemma F_0_top {h : ℕ} (hh : 3 ≤ h) : WReach h 0 (h - 1) 0 h :=
  (R_Q_0t hh).trans ((R_hi_1g hh).trans (R_hi_1f hh))

private lemma F_0_h {h : ℕ} (hh : 3 ≤ h) : WReach h 0 h 0 (h - 2) := by
  have r1 := R_Q_0h hh
  have r2 := R_hi_1e hh (c := 2 * h - 1) (by omega) (by omega)
  have h1 : 2 * h - 1 + 1 = 2 * h := by omega
  rw [h1] at r2
  have r3 := R_hi_1a hh (c := h + 1) (by omega)
  have r4 := R_hi_1i hh (b := h + 1) (c := 0) (by omega) (by omega) (by omega)
  have h2 : 2 * h - 1 - (h + 1) = h - 2 := by omega
  rw [h2] at r4
  exact r1.trans (r2.trans (r3.trans r4))

private lemma F_top_row {h b : ℕ} (hh : 3 ≤ h) (hb1 : 1 ≤ b) (hb2 : b ≤ h - 2) :
    WReach h b (h - 1) (b - 1) (h - 3) := by
  have r1 := R_Q_mt hh hb1 hb2
  by_cases h1 : b = 1
  · subst h1
    have ha : 2 * h + 1 - 1 = 2 * h := by omega
    rw [ha] at r1
    have r2 := R_hi_1a hh (c := h + 2) (by omega)
    have r3 := R_hi_1i hh (b := h + 2) (c := 0) (by omega) (by omega) (by omega)
    have hb : 2 * h - 1 - (h + 2) = h - 3 := by omega
    rw [hb] at r3
    exact r1.trans (r2.trans r3)
  · have r2 := R_hi_1j hh (b := 2 * h + 1 - b) (c := h + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have ha : 2 * h - (2 * h + 1 - b) = b - 1 := by omega
    rw [ha] at r2
    have r3 := R_hi_1i hh (b := h + 2) (c := b - 1) (by omega) (by omega) (by omega)
    have hb : 2 * h - 1 - (h + 2) = h - 3 := by omega
    rw [hb] at r3
    exact r1.trans (r2.trans r3)

private lemma F_upper {h b c : ℕ} (hh : 3 ≤ h) (hbc : b + 2 ≤ c) (hc : c ≤ h - 2) :
    WReach h b c b (c - 2) := by
  by_cases hb0 : b = 0
  · subst hb0
    have r1 := R_Q_0m hh (by omega) hc
    have r2 := R_hi_1a hh (c := 2 * h + 1 - c) (by omega)
    have r3 := R_hi_1i hh (b := 2 * h + 1 - c) (c := 0) (by omega) (by omega) (by omega)
    have h1 : 2 * h - 1 - (2 * h + 1 - c) = c - 2 := by omega
    rw [h1] at r3
    exact r1.trans (r2.trans r3)
  · have r1 := R_Q_up hh (by omega) hbc hc
    have r2 := R_hi_1j hh (b := 2 * h - b) (c := 2 * h + 1 - c) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h1 : 2 * h - (2 * h - b) = b := by omega
    rw [h1] at r2
    have r3 := R_hi_1i hh (b := 2 * h + 1 - c) (c := b) (by omega) (by omega) (by omega)
    have h2 : 2 * h - 1 - (2 * h + 1 - c) = c - 2 := by omega
    rw [h2] at r3
    exact r1.trans (r2.trans r3)

private lemma F_down {h b c : ℕ} (hh : 3 ≤ h) (hc1 : 1 ≤ c) (hc2 : c ≤ h - 2)
    (hb1 : c - 1 ≤ b) (hb2 : b ≤ h - 3) :
    WReach h b c (b + 2) c := by
  by_cases hb0 : b = 0
  · subst hb0
    have hc_eq : c = 1 := by omega
    subst hc_eq
    have r1 := R_Q_01 hh
    have r2 := R_hi_1k hh (b := 2 * h - 1) (c := 2 * h - 1) (by omega) (by omega) le_rfl (by omega) (by omega)
    have h1 : 2 * h + 1 - (2 * h - 1) = 2 := by omega
    rw [h1] at r2
    have r3 := R_hi_1j hh (b := 2 * h - 1) (c := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 : 2 * h - (2 * h - 1) = 1 := by omega
    rw [h2] at r3
    exact r1.trans (r2.trans r3)
  · by_cases hcb : c ≤ b
    · have r1 := R_Q_lo hh hc1 hcb (by omega)
      have r2 := R_hi_1k hh (b := 2 * h - 1 - b) (c := 2 * h - c) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h1 : 2 * h + 1 - (2 * h - 1 - b) = b + 2 := by omega
      rw [h1] at r2
      have r3 := R_hi_1j hh (b := 2 * h - c) (c := b + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h2 : 2 * h - (2 * h - c) = c := by omega
      rw [h2] at r3
      exact r1.trans (r2.trans r3)
    · have hc_eq : c = b + 1 := by omega
      subst hc_eq
      have r1 := R_Q_sp hh (by omega) hc2
      have r2 := R_hi_1k hh (b := 2 * h - 1 - b) (c := 2 * h - 1 - b) (by omega) (by omega) le_rfl (by omega) (by omega)
      have h1 : 2 * h + 1 - (2 * h - 1 - b) = b + 2 := by omega
      rw [h1] at r2
      have r3 := R_hi_1j hh (b := 2 * h - 1 - b) (c := b + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h2 : 2 * h - (2 * h - 1 - b) = b + 1 := by omega
      rw [h2] at r3
      exact r1.trans (r2.trans r3)

private lemma F_penult {h c : ℕ} (hh : 3 ≤ h) (hc1 : 1 ≤ c) (hc2 : c ≤ h - 2) :
    WReach h (h - 2) c (c - 1) (h - 1) := by
  have r1 := R_Q_lo hh hc1 hc2 le_rfl
  have h1 : 2 * h - 1 - (h - 2) = h + 1 := by omega
  rw [h1] at r1
  have r2 := R_hi_1k hh (b := h + 1) (c := 2 * h - c) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 : 2 * h + 1 - (h + 1) = h := by omega
  rw [h2] at r2
  have r3 := R_hi_1h hh (b := 2 * h - c) (by omega) (by omega)
  have h3 : 2 * h - 1 - (2 * h - c) = c - 1 := by omega
  rw [h3] at r3
  have r4 := R_hi_1i hh (b := h) (c := c - 1) (by omega) (by omega) (by omega)
  have h4 : 2 * h - 1 - h = h - 1 := by omega
  rw [h4] at r4
  exact r1.trans (r2.trans (r3.trans r4))

/-! ### Hamiltonian traversal of `Q = {0..h-1}^2 ∪ {(0, h)}` -/

private lemma col0_walk {h : ℕ} (hh : 3 ≤ h) :
    ∀ b : ℕ, b < h → WReach h 0 0 b 0
  | 0, _ => Reaches.refl _
  | b + 1, hb => (col0_walk hh b (by omega)).trans (F_col0 hh (by omega))

private lemma row_walk {h b : ℕ} (hh : 3 ≤ h) :
    ∀ k c : ℕ, b ≤ c → c + 2 * k ≤ h - 2 → WReach h b (c + 2 * k) b c
  | 0, c, _, _ => by simpa using Reaches.refl _
  | k + 1, c, hbc, hlt => by
    have s1 := F_upper hh (b := b) (c := c + 2 * (k + 1)) (by omega) (by omega)
    have h1 : c + 2 * (k + 1) - 2 = c + 2 * k := by omega
    rw [h1] at s1
    exact s1.trans (row_walk (b := b) hh k c hbc (by omega))

private lemma col_walk {h c : ℕ} (hh : 3 ≤ h) (hc1 : 1 ≤ c) (hc2 : c ≤ h - 2) :
    ∀ k b : ℕ, c - 1 ≤ b → b + 2 * k < h → WReach h b c (b + 2 * k) c
  | 0, b, _, _ => by simpa using Reaches.refl _
  | k + 1, b, hcb, hlt => by
    have s1 := F_down hh hc1 hc2 hcb (by omega)
    have s2 := col_walk (c := c) hh hc1 hc2 k (b + 2) (by omega) (by omega)
    simpa only [show b + 2 + 2 * k = b + 2 * (k + 1) by omega] using s1.trans s2

/-- Predicate that a starting point `(b, c0)` reaches every cell of its L-hook:
horizontal leg `(b, c)` (`b ≤ c ≤ c0`, `c ≡ c0 [MOD 2]`) and vertical leg `(b', c_turn)`
(`b ≤ b' < h`, `b' ≡ b [MOD 2]`), where `c_turn = b` if `c0 ≡ b [MOD 2]` else `b + 1`. -/
private def HookCovered (h b c0 : ℕ) : Prop :=
  let c_turn := if c0 % 2 = b % 2 then b else b + 1
  (∀ c : ℕ, b ≤ c → c ≤ c0 → c % 2 = c0 % 2 → WReach h 0 0 b c) ∧
  (∀ b' : ℕ, b ≤ b' → b' < h → b' % 2 = b % 2 → WReach h 0 0 b' c_turn)

private lemma hook_sweep {h b c0 : ℕ} (hh : 3 ≤ h) (hbc0 : b ≤ c0) (hc0 : c0 ≤ h - 2)
    (hnz : ¬ (b = 0 ∧ c0 % 2 = 0)) (hstart : WReach h 0 0 b c0) :
    let c_turn := if c0 % 2 = b % 2 then b else b + 1
    let bot := if (h - 1) % 2 = b % 2 then h - 1 else h - 2
    HookCovered h b c0 ∧ WReach h 0 0 bot c_turn := by
  dsimp only [HookCovered]
  set c_turn := if c0 % 2 = b % 2 then b else b + 1
  set bot := if (h - 1) % 2 = b % 2 then h - 1 else h - 2
  have hct1 : 1 ≤ c_turn := by dsimp [c_turn]; split_ifs <;> omega
  have hct2 : c_turn ≤ c0 := by dsimp [c_turn]; split_ifs <;> omega
  have hct_ge : b ≤ c_turn := by dsimp [c_turn]; split_ifs <;> omega
  have hct_sub : c_turn - 1 ≤ b := by dsimp [c_turn]; split_ifs <;> omega
  have hct_par : c_turn % 2 = c0 % 2 := by dsimp [c_turn]; split_ifs <;> omega
  have hbot_ge : b ≤ bot := by dsimp [bot]; split_ifs <;> omega
  have hbot_lt : bot < h := by dsimp [bot]; split_ifs <;> omega
  have hbot_par : bot % 2 = b % 2 := by dsimp [bot]; split_ifs <;> omega
  have hturn : WReach h 0 0 b c_turn := by
    have hr := row_walk (b := b) hh ((c0 - c_turn) / 2) c_turn (by omega) (by omega)
    rw [show c_turn + 2 * ((c0 - c_turn) / 2) = c0 by omega] at hr
    exact hstart.trans hr
  have hbot : WReach h 0 0 bot c_turn := by
    have hc := col_walk (c := c_turn) hh hct1 (by omega) ((bot - b) / 2) b (by omega) (by omega)
    rw [show b + 2 * ((bot - b) / 2) = bot by omega] at hc
    exact hturn.trans hc
  refine ⟨⟨?_, ?_⟩, hbot⟩
  · intro c hbc hcc0 hpar
    have hr := row_walk (b := b) hh ((c0 - c) / 2) c hbc (by omega)
    rw [show c + 2 * ((c0 - c) / 2) = c0 by omega] at hr
    exact hstart.trans hr
  · intro b' hbb' hb'h hpar
    have hc := col_walk (c := c_turn) hh hct1 (by omega) ((b' - b) / 2) b (by omega) (by omega)
    rw [show b + 2 * ((b' - b) / 2) = b' by omega] at hc
    exact hturn.trans hc

private lemma hook_asc_step {h b : ℕ} (hh : 3 ≤ h) (hb : b < h - 3)
    (hpar : b % 2 = (h - 1) % 2) (hstart : WReach h 0 0 b (h - 2)) :
    HookCovered h b (h - 2) ∧ WReach h 0 0 (b + 2) (h - 2) := by
  obtain ⟨hcov, hbot⟩ := hook_sweep hh (by omega) le_rfl (by omega) hstart
  have hct : (if (h - 2) % 2 = b % 2 then b else b + 1) = b + 1 := by split_ifs <;> omega
  have hbt : (if (h - 1) % 2 = b % 2 then h - 1 else h - 2) = h - 1 := by split_ifs <;> omega
  rw [hct, hbt] at hbot
  exact ⟨hcov, hbot.trans (F_last_col hh (c := b + 1) (by omega))⟩

private lemma hook_asc_end {h : ℕ} (hh : 3 ≤ h) (hstart : WReach h 0 0 (h - 3) (h - 2)) :
    HookCovered h (h - 3) (h - 2) ∧ WReach h 0 0 (h - 1) (h - 1) := by
  obtain ⟨hcov, hbot⟩ := hook_sweep hh (b := h - 3) (c0 := h - 2) (by omega) le_rfl (by omega) hstart
  have hct : (if (h - 2) % 2 = (h - 3) % 2 then h - 3 else h - 3 + 1) = h - 2 := by split_ifs <;> omega
  have hbt : (if (h - 1) % 2 = (h - 3) % 2 then h - 1 else h - 2) = h - 1 := by split_ifs <;> omega
  rw [hct, hbt] at hbot
  exact ⟨hcov, hbot.trans (F_last_col_end hh)⟩

private lemma hook_same_top {h b : ℕ} (hh : 3 ≤ h) (hb1 : 1 ≤ b) (hb2 : b ≤ h - 2)
    (hpar : b % 2 = (h - 2) % 2) (hstart : WReach h 0 0 b (h - 2)) :
    HookCovered h b (h - 2) ∧ WReach h 0 0 (b - 1) (h - 1) := by
  obtain ⟨hcov, hbot⟩ := hook_sweep hh hb2 le_rfl (by omega) hstart
  have hct : (if (h - 2) % 2 = b % 2 then b else b + 1) = b := by split_ifs <;> omega
  have hbt : (if (h - 1) % 2 = b % 2 then h - 1 else h - 2) = h - 2 := by split_ifs <;> omega
  rw [hct, hbt] at hbot
  exact ⟨hcov, hbot.trans (F_penult hh hb1 hb2)⟩

private lemma hook_desc_to_top {h b : ℕ} (hh : 3 ≤ h) (hb1 : 1 ≤ b) (hb2 : b ≤ h - 3)
    (hpar : b % 2 = (h - 1) % 2) (hstart : WReach h 0 0 b (h - 3)) :
    HookCovered h b (h - 3) ∧ WReach h 0 0 (b + 1) (h - 2) := by
  obtain ⟨hcov, hbot⟩ := hook_sweep hh hb2 (by omega) (by omega) hstart
  have hct : (if (h - 3) % 2 = b % 2 then b else b + 1) = b := by split_ifs <;> omega
  have hbt : (if (h - 1) % 2 = b % 2 then h - 1 else h - 2) = h - 1 := by split_ifs <;> omega
  rw [hct, hbt] at hbot
  exact ⟨hcov, hbot.trans (F_last_col hh (c := b) (by omega))⟩

private lemma hook_desc_direct {h b : ℕ} (hh : 3 ≤ h) (hb2 : b ≤ h - 3)
    (hpar : b % 2 = (h - 2) % 2) (hstart : WReach h 0 0 b (h - 3)) :
    HookCovered h b (h - 3) ∧ WReach h 0 0 b (h - 1) := by
  obtain ⟨hcov, hbot⟩ := hook_sweep hh hb2 (by omega) (by omega) hstart
  have hct : (if (h - 3) % 2 = b % 2 then b else b + 1) = b + 1 := by split_ifs <;> omega
  have hbt : (if (h - 1) % 2 = b % 2 then h - 1 else h - 2) = h - 2 := by split_ifs <;> omega
  rw [hct, hbt] at hbot
  have r1 := F_penult hh (c := b + 1) (by omega) (by omega)
  have h1 : b + 1 - 1 = b := by omega
  rw [h1] at r1
  exact ⟨hcov, hbot.trans r1⟩

private lemma asc_pass {h b0 : ℕ} (hh : 3 ≤ h) (hb0 : b0 % 2 = (h - 1) % 2)
    (hstart : WReach h 0 0 b0 (h - 2)) :
    ∀ k : ℕ, b0 + 2 * k ≤ h - 3 →
      WReach h 0 0 (b0 + 2 * k) (h - 2) ∧
      (∀ b : ℕ, b0 ≤ b → b < b0 + 2 * k → b % 2 = (h - 1) % 2 → HookCovered h b (h - 2))
  | 0, _ => ⟨by simpa using hstart, fun _ _ _ _ => by omega⟩
  | k + 1, hk => by
    obtain ⟨hprev, hcov_prev⟩ := asc_pass hh hb0 hstart k (by omega)
    obtain ⟨hcov_k, hnext⟩ := hook_asc_step hh (b := b0 + 2 * k) (by omega) (by omega) hprev
    have h1 : b0 + 2 * k + 2 = b0 + 2 * (k + 1) := by omega
    rw [h1] at hnext
    refine ⟨hnext, ?_⟩
    intro b hb1 hb2 hbp
    by_cases hlt : b < b0 + 2 * k
    · exact hcov_prev b hb1 hlt hbp
    · have : b = b0 + 2 * k := by omega
      subst this; exact hcov_k

private lemma reach_top_corner {h : ℕ} (hh : 3 ≤ h) :
    WReach h 0 0 (h - 1) (h - 1) ∧
    (∀ b : ℕ, b ≤ h - 3 → b % 2 = (h - 1) % 2 → HookCovered h b (h - 2)) ∧
    (h % 2 = 1 → HookCovered h 1 (h - 2) ∧ WReach h 0 0 0 (h - 1) ∧ WReach h 0 0 0 h) := by
  have h10 : WReach h 0 0 1 (h - 2) :=
    (col0_walk hh (h - 1) (by omega)).trans (F_last_col hh (c := 0) (by omega))
  by_cases hpar : h % 2 = 0
  · obtain ⟨hlast, hcov⟩ := asc_pass hh (b0 := 1) (by omega) h10 ((h - 4) / 2) (by omega)
    have heq : 1 + 2 * ((h - 4) / 2) = h - 3 := by omega
    rw [heq] at hlast hcov
    obtain ⟨hcov_end, hcorner⟩ := hook_asc_end hh hlast
    refine ⟨hcorner, ?_, fun hodd => by omega⟩
    intro b hb hbp
    by_cases hlt : b < h - 3
    · exact hcov b (by omega) hlt hbp
    · have : b = h - 3 := by omega
      subst this; exact hcov_end
  · obtain ⟨hcov1, h0top⟩ := hook_same_top hh (b := 1) le_rfl (by omega) (by omega) h10
    have h0h : WReach h 0 0 0 h := h0top.trans (F_0_top hh)
    have h0e : WReach h 0 0 0 (h - 2) := h0h.trans (F_0_h hh)
    obtain ⟨hlast, hcov⟩ := asc_pass hh (b0 := 0) (by omega) h0e ((h - 3) / 2) (by omega)
    have heq : 0 + 2 * ((h - 3) / 2) = h - 3 := by omega
    rw [heq] at hlast hcov
    obtain ⟨hcov_end, hcorner⟩ := hook_asc_end hh hlast
    refine ⟨hcorner, ?_, fun _ => ⟨hcov1, h0top, h0h⟩⟩
    intro b hb hbp
    by_cases hlt : b < h - 3
    · exact hcov b (Nat.zero_le _) hlt hbp
    · have : b = h - 3 := by omega
      subst this; exact hcov_end

private lemma desc_pass {h : ℕ} (hh : 3 ≤ h) (hcorner : WReach h 0 0 (h - 1) (h - 1)) :
    ∀ d : ℕ, d ≤ h - 3 →
      let k := h - 2 - d
      WReach h 0 0 k (h - 1) ∧
      (∀ j : ℕ, k ≤ j → j ≤ h - 2 → WReach h 0 0 j (h - 1)) ∧
      (∀ j : ℕ, k < j → j ≤ h - 2 →
        HookCovered h (j - 1) (h - 3) ∧
        (j % 2 = (h - 2) % 2 → HookCovered h j (h - 2)))
  | 0, _ => by
    dsimp only
    rw [Nat.sub_zero]
    have htop := hcorner.trans (F_corner hh)
    refine ⟨htop, ?_, fun j hj1 hj2 => by omega⟩
    intro j hj1 hj2
    have : j = h - 2 := by omega
    subst this; exact htop
  | d + 1, hd => by
    dsimp only
    obtain ⟨hprev, hprev_top, hprev_hooks⟩ := desc_pass hh hcorner d (by omega)
    set k' := h - 2 - d
    have hk'2 : 2 ≤ k' := by omega
    have hk'le : k' ≤ h - 2 := by omega
    have hstep : WReach h 0 0 (k' - 1) (h - 3) := hprev.trans (F_top_row hh (by omega) hk'le)
    have hk_eq : k' - 1 = h - 2 - (d + 1) := by omega
    have hnext_and_hooks :
        WReach h 0 0 (h - 2 - (d + 1)) (h - 1) ∧
        HookCovered h (k' - 1) (h - 3) ∧
        (k' % 2 = (h - 2) % 2 → HookCovered h k' (h - 2)) := by
      by_cases hpar : k' % 2 = (h - 2) % 2
      · obtain ⟨hcov1, hmid⟩ := hook_desc_to_top hh (b := k' - 1) (by omega) (by omega) (by omega) hstep
        have hmid' : WReach h 0 0 k' (h - 2) := by
          rw [show k' - 1 + 1 = k' by omega] at hmid; exact hmid
        obtain ⟨hcov2, hnext⟩ := hook_same_top hh (b := k') (by omega) hk'le hpar hmid'
        rw [hk_eq] at hnext
        exact ⟨hnext, hcov1, fun _ => hcov2⟩
      · obtain ⟨hcov1, hnext⟩ := hook_desc_direct hh (b := k' - 1) (by omega) (by omega) hstep
        rw [hk_eq] at hnext
        exact ⟨hnext, hcov1, fun hp => (hpar hp).elim⟩
    obtain ⟨hnext, hcov1, hcov2⟩ := hnext_and_hooks
    refine ⟨hnext, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hge : k' ≤ j
      · exact hprev_top j hge hj2
      · have : j = h - 2 - (d + 1) := by omega
        subst this; exact hnext
    · intro j hj1 hj2
      by_cases hgt : k' < j
      · exact hprev_hooks j hgt hj2
      · have hj_eq : j = k' := by omega
        subst hj_eq
        exact ⟨hcov1, hcov2⟩

private lemma reaches_all_Q {h : ℕ} (hh : 3 ≤ h) (b c : ℕ)
    (hQ : (b < h ∧ c < h) ∨ (b = 0 ∧ c = h)) :
    WReach h 0 0 b c := by
  obtain ⟨hcorner, hasc, hodd_info⟩ := reach_top_corner hh
  obtain ⟨h1top, htop_all, hdesc_hooks⟩ := desc_pass hh hcorner (h - 3) le_rfl
  have h1eq : h - 2 - (h - 3) = 1 := by omega
  rw [h1eq] at h1top htop_all hdesc_hooks
  have h0_sub3 : WReach h 0 0 0 (h - 3) := by
    have r := h1top.trans (F_top_row hh (b := 1) le_rfl (by omega))
    simpa using r
  -- Collect `(0, h-1)`, `(0, h)`, `HookCovered h 0 (h-3)` (when `h` even), and row 0 even entries
  have heven_info : h % 2 = 0 →
      HookCovered h 0 (h - 3) ∧ WReach h 0 0 0 (h - 1) ∧ WReach h 0 0 0 h ∧
      (∀ c' : ℕ, c' ≤ h - 2 → c' % 2 = 0 → WReach h 0 0 0 c') := by
    intro hev
    obtain ⟨hcov0, h0top⟩ := hook_desc_direct hh (b := 0) (by omega) (by omega) h0_sub3
    have h0h := h0top.trans (F_0_top hh)
    have h0e := h0h.trans (F_0_h hh)
    refine ⟨hcov0, h0top, h0h, ?_⟩
    intro c' hc' hcp
    have hr := row_walk (b := 0) hh ((h - 2 - c') / 2) c' (Nat.zero_le _) (by omega)
    rw [show c' + 2 * ((h - 2 - c') / 2) = h - 2 by omega] at hr
    exact h0e.trans hr
  have hodd_row0 : h % 2 = 1 → ∀ c' : ℕ, c' ≤ h - 3 → c' % 2 = 0 → WReach h 0 0 0 c' := by
    intro hodd c' hc' hcp
    have hr := row_walk (b := 0) hh ((h - 3 - c') / 2) c' (Nat.zero_le _) (by omega)
    rw [show c' + 2 * ((h - 3 - c') / 2) = h - 3 by omega] at hr
    exact h0_sub3.trans hr
  -- Unified hook availability for EVERY valid `(b0, c0)` with `c0 ∈ {h - 3, h - 2}`
  have hook_avail : ∀ b0 c0 : ℕ, (c0 = h - 3 ∨ c0 = h - 2) → b0 ≤ c0 →
      ¬ (b0 = 0 ∧ c0 % 2 = 0) → HookCovered h b0 c0 := by
    intro b0 c0 hc0 hb0 hnz
    rcases hc0 with rfl | rfl
    · by_cases hb00 : b0 = 0
      · subst hb00
        have hev : h % 2 = 0 := by omega
        exact (heven_info hev).1
      · have := (hdesc_hooks (b0 + 1) (by omega) (by omega)).1
        simpa using this
    · by_cases hpar : b0 % 2 = (h - 1) % 2
      · exact hasc b0 (by omega) hpar
      · by_cases hb01 : b0 = 1
        · subst hb01
          exact (hodd_info (by omega)).1
        · exact (hdesc_hooks b0 (by omega) hb0).2 (by omega)
  -- Now cover `(b, c)`!
  rcases hQ with ⟨hb, hc⟩ | ⟨hb0, hch⟩
  · by_cases hc0 : c = 0
    · subst hc0; exact col0_walk hh b hb
    · by_cases hctop : c = h - 1
      · subst hctop
        by_cases hb0 : b = 0
        · subst hb0
          by_cases hev : h % 2 = 0
          · exact (heven_info hev).2.1
          · exact (hodd_info (by omega)).2.1
        · by_cases hblast : b = h - 1
          · subst hblast; exact hcorner
          · exact htop_all b (by omega) (by omega)
      · -- 1 ≤ c ≤ h - 2
        by_cases hb0 : b = 0
        · subst hb0
          by_cases hcp : c % 2 = 0
          · by_cases hev : h % 2 = 0
            · exact (heven_info hev).2.2.2 c (by omega) hcp
            · exact hodd_row0 (by omega) c (by omega) hcp
          · let c0 := if (h - 2) % 2 = 1 then h - 2 else h - 3
            have hc0_mem : c0 = h - 3 ∨ c0 = h - 2 := by dsimp [c0]; split_ifs <;> simp
            have hc0_par : c0 % 2 = 1 := by dsimp [c0]; split_ifs <;> omega
            exact (hook_avail 0 c0 hc0_mem (by omega) (by omega)).1 c (Nat.zero_le _) (by omega) (by omega)
        · -- 1 ≤ b ≤ h - 1, 1 ≤ c ≤ h - 2
          let c0 := if (h - 2) % 2 = c % 2 then h - 2 else h - 3
          have hc0_mem : c0 = h - 3 ∨ c0 = h - 2 := by dsimp [c0]; split_ifs <;> simp
          have hc0_ge : c ≤ c0 := by dsimp [c0]; split_ifs <;> omega
          have hc0_par : c0 % 2 = c % 2 := by dsimp [c0]; split_ifs <;> omega
          by_cases hbc : b ≤ c
          · exact (hook_avail b c0 hc0_mem (by omega) (by omega)).1 c hbc hc0_ge hc0_par.symm
          · -- c < b
            let b0 := if c % 2 = b % 2 then c else c - 1
            have hb0_le : b0 ≤ c0 := by dsimp [b0]; split_ifs <;> omega
            have hb0_nz : ¬ (b0 = 0 ∧ c0 % 2 = 0) := by dsimp [b0]; split_ifs <;> omega
            have hct_eq : (if c0 % 2 = b0 % 2 then b0 else b0 + 1) = c := by
              dsimp [b0]; split_ifs <;> omega
            have hcov := (hook_avail b0 c0 hc0_mem hb0_le hb0_nz).2
            rw [hct_eq] at hcov
            exact hcov b (by dsimp [b0]; split_ifs <;> omega) hb (by dsimp [b0]; split_ifs <;> omega)
  · rw [hb0, hch]
    by_cases hev : h % 2 = 0
    · exact (heven_info hev).2.2.1
    · exact (hodd_info (by omega)).2.2

private lemma hi_reaches_Q {h b c : ℕ} (hh : 3 ≤ h) (hb : h ≤ b) (hbm : b < 2 * h + 1)
    (hc : c < 2 * h + 1) (hnotmk : ¬ marked (2 * h + 1) b c) :
    ∃ b' c' : ℕ, ((b' < h ∧ c' < h) ∨ (b' = 0 ∧ c' = h)) ∧ WReach h b c b' c' := by
  have step_to_lt : ∀ b0 c0 : ℕ, h ≤ b0 → b0 < 2 * h + 1 → c0 < h →
      ¬ marked (2 * h + 1) b0 c0 →
      ∃ b' c' : ℕ, ((b' < h ∧ c' < h) ∨ (b' = 0 ∧ c' = h)) ∧ WReach h b0 c0 b' c' := by
    intro b0 c0 hb0 hb0m hc0 hnm0
    by_cases htop : b0 = 2 * h
    · subst htop
      exact ⟨c0, 0, Or.inl ⟨hc0, by omega⟩, R_hi_1a hh (by omega)⟩
    · by_cases hsum : b0 + c0 < 2 * h
      · exact ⟨c0, 2 * h - 1 - b0, Or.inl ⟨hc0, by omega⟩, R_hi_1i hh hb0 (by omega) hsum⟩
      · have hgt : 2 * h < b0 + c0 := by
          by_contra hle
          exact hnm0 (marked_odd_iff.mpr (Or.inr (Or.inr ⟨by omega, hb0m, by omega⟩)))
        exact ⟨c0, 2 * h - b0, Or.inl ⟨hc0, by omega⟩,
          R_hi_1j hh (by omega) (by omega) (by omega) hgt (by omega)⟩
  by_cases hclt : c < h
  · exact step_to_lt b c hb hbm hclt hnotmk
  · -- c ≥ h
    by_cases htop : b = 2 * h
    · subst htop
      by_cases hcm : c = 2 * h
      · subst hcm
        exact ⟨1, 0, Or.inl ⟨by omega, by omega⟩, (R_hi_1b hh).trans (R_hi_1a hh (by omega))⟩
      · have hch : c ≠ h := fun he => hnotmk (marked_odd_iff.mpr (Or.inl ⟨by omega, rfl, he⟩))
        obtain ⟨b', c', hQ, hr⟩ := step_to_lt c 0 (by omega) hc (by omega) (by rw [marked_odd_iff]; omega)
        exact ⟨b', c', hQ, (R_hi_1a hh (by omega)).trans hr⟩
    · by_cases hbh : b = h
      · rw [hbh]
        by_cases hcm : c = 2 * h
        · subst hcm
          exact ⟨0, h, Or.inr ⟨rfl, rfl⟩, R_hi_1f hh⟩
        · by_cases hch : c = h
          · rw [hch]
            obtain ⟨b', c', hQ, hr⟩ := step_to_lt h (2 * h - 1 - h) le_rfl (by omega) (by omega)
              (by rw [marked_odd_iff]; omega)
            exact ⟨b', c', hQ, (R_hi_1h hh le_rfl (by omega)).trans hr⟩
          · have r1 := R_hi_1e hh (c := c) (by omega) (by omega)
            by_cases hc1 : c + 1 = 2 * h
            · rw [hc1] at r1
              have r2 := R_hi_1a hh (c := h + 1) (by omega)
              obtain ⟨b', c', hQ, hr⟩ := step_to_lt (h + 1) 0 (by omega) (by omega) (by omega)
                (by rw [marked_odd_iff]; omega)
              exact ⟨b', c', hQ, r1.trans (r2.trans hr)⟩
            · have r2 := R_hi_1j hh (b := c + 1) (c := h + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
              obtain ⟨b', c', hQ, hr⟩ := step_to_lt (h + 1) (2 * h - (c + 1)) (by omega) (by omega) (by omega)
                (by rw [marked_odd_iff]; omega)
              exact ⟨b', c', hQ, r1.trans (r2.trans hr)⟩
      · -- h < b < 2 * h
        by_cases hch : c = h
        · rw [hch]
          obtain ⟨b', c', hQ, hr⟩ := step_to_lt h (2 * h - 1 - b) le_rfl (by omega) (by omega)
            (by rw [marked_odd_iff]; omega)
          exact ⟨b', c', hQ, (R_hi_1h hh hb (by omega)).trans hr⟩
        · by_cases hspec : b = h + 1 ∧ c = 2 * h
          · rcases hspec with ⟨hb_eq, hc_eq⟩
            rw [hb_eq, hc_eq]
            exact ⟨0, h, Or.inr ⟨rfl, rfl⟩, (R_hi_1g hh).trans (R_hi_1f hh)⟩
          · by_cases hcb : c < b
            · have r1 := R_hi_1j hh (by omega) (by omega) hcb (by omega) hch
              obtain ⟨b', c', hQ, hr⟩ := step_to_lt c (2 * h - b) (by omega) hc (by omega)
                (by rw [marked_odd_iff]; omega)
              exact ⟨b', c', hQ, r1.trans hr⟩
            · have r1 := R_hi_1k hh (by omega) (by omega) (by omega) (by omega) hspec
              by_cases hb1 : b = h + 1
              · rw [hb1] at r1 ⊢
                have h1 : 2 * h + 1 - (h + 1) = h := by omega
                rw [h1] at r1
                have r2 := R_hi_1h hh (b := c) (by omega) (by omega)
                obtain ⟨b', c', hQ, hr⟩ := step_to_lt h (2 * h - 1 - c) le_rfl (by omega) (by omega)
                  (by rw [marked_odd_iff]; omega)
                exact ⟨b', c', hQ, r1.trans (r2.trans hr)⟩
              · obtain ⟨b', c', hQ, hr⟩ := step_to_lt c (2 * h + 1 - b) (by omega) hc (by omega)
                  (by rw [marked_odd_iff]; omega)
                exact ⟨b', c', hQ, r1.trans hr⟩

/-! ### Small moduli `m = 3` and `m = 5` -/

private lemma m_eq_three :
    ∀ b c : ZMod 3, ¬ marked 3 b.val c.val → ∃ k : ℕ, (step 3)^[k] (0, 0, 0) = (b, c, 0) := by
  intro b c hnm
  fin_cases b <;> fin_cases c
  · exact ⟨0, by decide⟩
  · exact ⟨14, by decide⟩
  · exfalso; exact hnm (by decide)
  · exact ⟨23, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨12, by decide⟩
  · exfalso; exact hnm (by decide)
  · exfalso; exact hnm (by decide)
  · exact ⟨7, by decide⟩

set_option maxRecDepth 4000 in
private lemma m_eq_five :
    ∀ b c : ZMod 5, ¬ marked 5 b.val c.val → ∃ k : ℕ, (step 5)^[k] (0, 0, 0) = (b, c, 0) := by
  intro b c hnm
  fin_cases b <;> fin_cases c
  · exact ⟨0, by decide⟩
  · exact ⟨75, by decide⟩
  · exact ⟨99, by decide⟩
  · exfalso; exact hnm (by decide)
  · exfalso; exact hnm (by decide)
  · exact ⟨20, by decide⟩
  · exact ⟨47, by decide⟩
  · exfalso; exact hnm (by decide)
  · exfalso; exact hnm (by decide)
  · exfalso; exact hnm (by decide)
  · exact ⟨68, by decide⟩
  · exact ⟨40, by decide⟩
  · exact ⟨33, by decide⟩
  · exact ⟨110, by decide⟩
  · exact ⟨97, by decide⟩
  · exact ⟨121, by decide⟩
  · exfalso; exact hnm (by decide)
  · exact ⟨64, by decide⟩
  · exact ⟨57, by decide⟩
  · exact ⟨89, by decide⟩
  · exfalso; exact hnm (by decide)
  · exact ⟨19, by decide⟩
  · exfalso; exact hnm (by decide)
  · exact ⟨120, by decide⟩
  · exact ⟨15, by decide⟩

private lemma main_odd : OMA.R_mo_510810_R1.H2 := by
  intro m hm hodd b c hnotmk
  obtain ⟨h, rfl⟩ : ∃ h, m = 2 * h + 1 := ⟨m / 2, by omega⟩
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  by_cases hh1 : h = 1
  · subst hh1; exact m_eq_three b c hnotmk
  by_cases hh2 : h = 2
  · subst hh2; exact m_eq_five b c hnotmk
  have hh : 3 ≤ h := by omega
  have hbeq : (b.val : ZMod (2 * h + 1)) = b := ZMod.natCast_zmod_val b
  have hceq : (c.val : ZMod (2 * h + 1)) = c := ZMod.natCast_zmod_val c
  have h0 : pt (2 * h + 1) 0 0 0 = (0, 0, 0) := by simp [pt]
  have htarget : pt (2 * h + 1) b.val c.val 0 = (b, c, 0) := by
    simp [pt, hbeq, hceq]
  rw [← h0, ← htarget]
  show WReach h 0 0 b.val c.val
  have hb_lt := ZMod.val_lt b
  have hc_lt := ZMod.val_lt c
  by_cases hblt : b.val < h
  · by_cases hclt : c.val < h
    · exact reaches_all_Q hh b.val c.val (Or.inl ⟨hblt, hclt⟩)
    · have h0h : b.val = 0 ∧ c.val = h := by
        by_contra hne
        exact hnotmk (marked_odd_iff.mpr (Or.inr (Or.inl ⟨hblt, by omega, hc_lt, hne⟩)))
      exact reaches_all_Q hh b.val c.val (Or.inr h0h)
  · obtain ⟨b', c', hQ, hr⟩ := hi_reaches_Q hh (by omega) hb_lt hc_lt hnotmk
    exact (reaches_all_Q hh b' c' hQ).trans hr.symm

end OMA_mo_510810_R1_H2

theorem OMA.solution : OMA.R_mo_510810_R1.H2 :=
  OMA_mo_510810_R1_H2.main_odd
