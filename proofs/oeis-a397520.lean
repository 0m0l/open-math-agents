import OMAStatements.S_oeis_a397520

-- Original formal disproof credit: @sobrien032.
-- The alternative obstruction at 21 is recorded in OEIS A397520.

open OMA.S_oeis_a397520

-- One occupied cell per row, paired in successive pairs of rows.
-- Between pairs the columns are too far apart for an extra knight move.
private def spacedColumn (r : ℕ) : ℕ :=
  4 * r + 2 * (1 - r % 2)

private def pairedRow (r : ℕ) : ℕ :=
  if r % 2 = 0 then r + 1 else r - 1

private theorem spacedKnight (r s : ℕ) :
    knight (r, spacedColumn r) (s, spacedColumn s) ↔ s = pairedRow r := by
  unfold knight Nat.dist spacedColumn pairedRow
  dsimp
  split <;> omega

private def spacedSequence (r : ℕ) : ℕ := 2 ^ spacedColumn r

private theorem spacedOccupied (r c : ℕ) :
    occupied spacedSequence (r, c) ↔ c = spacedColumn r := by
  simp [occupied, spacedSequence, Nat.testBit_two_pow, eq_comm]

private theorem spacedAdmissible : admissible spacedSequence := by
  constructor
  · apply StrictMono.injective
    intro r s hrs
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    unfold spacedColumn
    omega
  · rintro ⟨r, c⟩ hp
    obtain rfl := (spacedOccupied r c).mp hp
    refine ⟨(pairedRow r, spacedColumn (pairedRow r)),
      ⟨(spacedOccupied _ _).mpr rfl, (spacedKnight _ _).mpr rfl⟩, ?_⟩
    rintro ⟨s, d⟩ ⟨hq, hmove⟩
    obtain rfl := (spacedOccupied s d).mp hq
    obtain rfl := (spacedKnight _ _).mp hmove
    rfl

-- At each position choose the smallest value attained by an infinite
-- admissible extension of the prefix already fixed.
private theorem greedyStep (a : ℕ → ℕ) (ha : admissible a) (n : ℕ) :
    ∃ b : ℕ → ℕ, admissible b ∧ (∀ i < n, b i = a i) ∧
      ∀ c : ℕ → ℕ, admissible c → (∀ i < n, c i = a i) → b n ≤ c n := by
  classical
  have h : ∃ k, ∃ b : ℕ → ℕ, admissible b ∧ (∀ i < n, b i = a i) ∧ b n = k :=
    ⟨a n, a, ha, fun _ _ => rfl, rfl⟩
  obtain ⟨b, hb, hp, hv⟩ := Nat.find_spec h
  refine ⟨b, hb, hp, ?_⟩
  intro c hc hprefix
  rw [hv]
  exact Nat.find_min' h ⟨c, hc, hprefix, rfl⟩

private noncomputable def approximant : ℕ → {a : ℕ → ℕ // admissible a}
  | 0 => ⟨spacedSequence, spacedAdmissible⟩
  | n + 1 =>
    let a := approximant n
    let step := greedyStep a.val a.property n
    ⟨step.choose, step.choose_spec.1⟩

private theorem approximantStep (n : ℕ) :
    (∀ i < n, (approximant (n + 1)).val i = (approximant n).val i) ∧
      ∀ c : ℕ → ℕ, admissible c → (∀ i < n, c i = (approximant n).val i) →
        (approximant (n + 1)).val n ≤ c n :=
  (greedyStep (approximant n).val (approximant n).property n).choose_spec.2

private noncomputable def earliest (i : ℕ) : ℕ := (approximant (i + 1)).val i

private theorem approximantPrefix {i n : ℕ} (hi : i < n) :
    earliest i = (approximant n).val i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i
      rfl
    · exact (ih (by omega)).trans ((approximantStep n).1 i (by omega)).symm

private theorem knightRowBound {p q : ℕ × ℕ} (h : knight p q) :
    q.1 < p.1 + 3 := by
  unfold knight Nat.dist at h
  omega

-- Every prefix comes from a valid infinite sequence. Injectivity is checked
-- using a prefix containing both rows, and neighbor conditions using a
-- prefix containing the occupied cell and its entire knight neighborhood.
private theorem admissibleOfPrefixes {a : ℕ → ℕ}
    (h : ∀ n, ∃ b : ℕ → ℕ, admissible b ∧ ∀ i < n, a i = b i) :
    admissible a := by
  constructor
  · intro i j hij
    obtain ⟨b, hb, heq⟩ := h (max i j + 1)
    apply hb.1
    rw [← heq i (by omega), ← heq j (by omega)]
    exact hij
  · intro p hp
    obtain ⟨b, hb, heq⟩ := h (p.1 + 3)
    have hp' : occupied b p := by
      simpa only [occupied, heq p.1 (by omega)] using hp
    have transfer (q : ℕ × ℕ) (hm : knight p q) : occupied a q ↔ occupied b q := by
      simp only [occupied, heq q.1 (knightRowBound hm)]
    obtain ⟨q, ⟨hq, hm⟩, huniq⟩ := hb.2 p hp'
    refine ⟨q, ⟨(transfer q hm).mpr hq, hm⟩, ?_⟩
    intro q' hq'
    exact huniq q' ⟨(transfer q' hq'.2).mp hq'.1, hq'.2⟩

private theorem earliestIsLexEarliest : lexEarliest earliest := by
  refine ⟨admissibleOfPrefixes (fun n => ⟨(approximant n).val, (approximant n).property,
    fun _ hi => approximantPrefix hi⟩), ?_⟩
  intro b hb
  classical
  by_cases heq : earliest = b
  · exact Or.inl heq
  · have h : ∃ i, earliest i ≠ b i := by
      by_contra! hn
      exact heq (funext hn)
    let n := Nat.find h
    have hprefix : ∀ i < n, earliest i = b i := fun i hi => not_not.mp (Nat.find_min h hi)
    have hle : earliest n ≤ b n :=
      (approximantStep n).2 b hb
        (fun i hi => (hprefix i hi).symm.trans (approximantPrefix hi))
    exact Or.inr ⟨n, hprefix, lt_of_le_of_ne hle (Nat.find_spec h)⟩

-- Sean A. Irvine's smaller obstruction uses bits 0, 2 and 4 of 21.
-- A knight at column t attacking bit 0 also attacks its reflection at 2*t.
private theorem omits21 {a : ℕ → ℕ} (ha : admissible a) (r : ℕ) : a r ≠ 21 := by
  intro hr
  have hp : occupied a (r, 0) := by
    simpa only [occupied, hr] using (show (21 : ℕ).testBit 0 = true by decide)
  obtain ⟨⟨s, t⟩, ⟨hq, hm⟩, _⟩ := ha.2 (r, 0) hp
  have ht : t = 1 ∨ t = 2 := by unfold knight Nat.dist at hm; omega
  have hbit : (21 : ℕ).testBit (2 * t) = true := by rcases ht with rfl | rfl <;> decide
  have hc : occupied a (r, 2 * t) := by simpa only [occupied, hr] using hbit
  have hother : knight (s, t) (r, 2 * t) := by unfold knight Nat.dist at hm ⊢; omega
  have hback : knight (s, t) (r, 0) := by
    simpa only [knight, Nat.dist_comm s r, Nat.dist_comm t 0] using hm
  obtain ⟨_, _, unique⟩ := ha.2 (s, t) hq
  have hcols := congrArg Prod.snd ((unique (r, 2 * t) ⟨hc, hother⟩).trans
    (unique (r, 0) ⟨hp, hback⟩).symm)
  change 2 * t = 0 at hcols
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a397520.main) := by
  intro h
  obtain ⟨r, hr⟩ := h earliest earliestIsLexEarliest 21
  exact omits21 earliestIsLexEarliest.1 r hr
