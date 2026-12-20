import OMAStatements.S_oeis_a329813
import Mathlib

/-!
# A329813: the six-distinct-limits conjecture fails

If `b` satisfies the recurrence, so does `t ^ e n * b n` for any `t ≠ 0`, where `e` has period 6
(1, 0, -1, -1, 0, 1). That scales the six limits of `B(n)/n` by `t ^ e i`; choosing `t` makes two of
them equal. Shortened from the earlier proof by @con123-gif, which uses the same scaling argument.
-/

open Filter Topology OMA.S_oeis_a329813

def e : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n + 2 => e (n + 1) - e n

noncomputable def B : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => ((n : ℝ) + 2) * B (n + 1) / B n

lemma e6 (n i : ℕ) : e (6 * n + i) = e i := by
  have h3 : ∀ m, e (m + 3) = -e m := fun m => by
    show e (m + 1 + 2) = _
    rw [e, show m + 1 + 1 = m + 2 from rfl, e]; ring
  induction n with
  | zero => simp
  | succ n ih => rw [show 6 * (n + 1) + i = 6 * n + i + 3 + 3 by ring, h3, h3, neg_neg, ih]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329813.main) := by
  intro H
  obtain ⟨c, hc⟩ := H B (by simp [B]) (by simp [B]) fun n => rfl
  have key : ∀ t : ℝ, t ≠ 0 → ∀ i j, 0 < i → i < j → j < 7 → t ^ e i * c i ≠ t ^ e j * c j := by
    intro t ht i j hi hij hj
    obtain ⟨d, hd⟩ := H (fun n => t ^ e n * B n) (by simp [e, B, ht]) (by simp [e, B])
      fun n => by simp only [B, e, zpow_sub₀ ht]; ring
    have L : ∀ k, 0 < k → k < 7 → d k = t ^ e k * c k := fun k h1 h2 =>
      tendsto_nhds_unique (hd.1 k h1 h2)
        (((hc.1 k h1 h2).const_mul _).congr fun n => by simp only [e6, mul_div_assoc])
    rw [← L i hi (by omega), ← L j (by omega) hj]
    exact hd.2 i j hi hij hj
  have K : ∀ y x : ℝ, y ≠ 0 → x ≠ 0 → (∀ t : ℝ, t ≠ 0 → y ≠ t⁻¹ * x) → False :=
    fun y x hy hx h => h (x / y) (div_ne_zero hx hy) (by field_simp)
  have e1 : e 1 = 0 := rfl
  have e2 : e 2 = -1 := rfl
  have e3 : e 3 = -1 := rfl
  have e4 : e 4 = 0 := rfl
  have A : c 1 ≠ 0 ∨ c 4 ≠ 0 := by
    by_contra h; push Not at h; exact hc.2 1 4 (by omega) (by omega) (by omega) (h.1.trans h.2.symm)
  have C : c 2 ≠ 0 ∨ c 3 ≠ 0 := by
    by_contra h; push Not at h; exact hc.2 2 3 (by omega) (by omega) (by omega) (h.1.trans h.2.symm)
  rcases A with A | A <;> rcases C with C | C
  · exact K _ _ A C fun t ht => by simpa [e1, e2] using key t ht 1 2 (by omega) (by omega) (by omega)
  · exact K _ _ A C fun t ht => by simpa [e1, e3] using key t ht 1 3 (by omega) (by omega) (by omega)
  · exact K _ _ A C fun t ht => by simpa [e2, e4] using (key t ht 2 4 (by omega) (by omega) (by omega)).symm
  · exact K _ _ A C fun t ht => by simpa [e3, e4] using (key t ht 3 4 (by omega) (by omega) (by omega)).symm
