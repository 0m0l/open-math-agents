import OMAReductions.R_oeis_a230141_R1
-- Step oeis-a230141.R1.H1: hypothesis H1 of reduction oeis-a230141.R1
-- Credit: @muhuuh

/-!
A finite check: `x, y ≤ z` for each `2 < n ≤ 200`, found by a kernel-checked search on minFac.
-/

def A (p : ℕ) : Prop :=
  3 < p ∧ p.minFac = p ∧ (p + 2).minFac = p + 2 ∧ (2 * p - 5).minFac = 2 * p - 5

instance (p : ℕ) : Decidable (A p) := inferInstanceAs (Decidable (_ ∧ _))

lemma hA {p : ℕ} (h : A p) : OMA.S_oeis_a230141.InA230138 p := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨Nat.prime_def_minFac.2 ⟨by omega, h1⟩, Nat.prime_def_minFac.2 ⟨by omega, h2⟩,
    Nat.prime_def_minFac.2 ⟨by omega, h3⟩⟩

theorem OMA.solution : OMA.R_oeis_a230141_R1.H1 := by
  have h : ∀ n < 201, 2 < n → ∃ x < n, 0 < x ∧ A (6 * x - 1) ∧ ∃ y < n, 0 < y ∧ x + 2 * y ≤ n ∧
      A (6 * y - 1) ∧ A (6 * (n - x - y) - 1) ∧
      (6 * (n - x) + 1).minFac = 6 * (n - x) + 1 := by decide +kernel
  intro n h2 hn
  obtain ⟨x, -, hx, h1, y, -, hy, h3, h4, h5, h6⟩ := h n (by omega) h2
  exact ⟨x, y, n - x - y, hx, hy, by omega, by omega, hA h1, hA h4, hA h5,
    by rw [show y + (n - x - y) = n - x by omega]; exact Nat.prime_def_minFac.2 ⟨by omega, h6⟩⟩
