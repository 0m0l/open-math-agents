import OMAReductions.R_oeis_a318202_R1
-- Step oeis-a318202.R1.H1: hypothesis H1 of reduction oeis-a318202.R1
-- Credit: @muhuuh

/-!
A finite check: every prime `11 ≤ p ≤ 400` is a sum of three twin primes, two of them below 30;
found by a kernel-checked search on `minFac`.
-/

def Q (q : ℕ) : Prop := q.minFac = q ∧ 1 < q

instance : DecidablePred Q := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def W (q : ℕ) : Prop := Q q ∧ (Q (q + 2) ∨ Q (q - 2))

instance : DecidablePred W := fun _ => inferInstanceAs (Decidable (_ ∧ _))

lemma P {q : ℕ} (h : Q q) : q.Prime := Nat.prime_def_minFac.2 ⟨h.2, h.1⟩

lemma M {q : ℕ} (h : W q) : OMA.S_oeis_a318202.Twin q := ⟨P h.1, h.2.imp P P⟩

theorem OMA.solution : OMA.R_oeis_a318202_R1.H1 := by
  have h : ∀ p < 401, 10 < p ∧ Q p → ∃ a < 30, W a ∧ ∃ b < 30, W b ∧ a + b ≤ p ∧ W (p - a - b) := by
    decide +kernel
  intro p hp hq h11
  obtain ⟨a, -, ha, b, -, hb, hab, hc⟩ := h p (by omega) ⟨h11, (Nat.prime_def_minFac.1 hq).2, hq.one_lt⟩
  exact ⟨a, b, _, M ha, M hb, M hc, by omega⟩
