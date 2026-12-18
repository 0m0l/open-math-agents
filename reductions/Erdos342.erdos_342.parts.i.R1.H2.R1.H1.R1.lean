-- Credit: @MBimrose
import OMAReductions.R_Erdos342_erdos_342_parts_i_R1_H2_R1

-- Reduction Erdos342.erdos_342.parts.i.R1.H2.R1.H1.R1 of step Erdos342.erdos_342.parts.i.R1.H2.R1.H1

/-!
# Low-side phase propagation: the existing-translate case is proved outright

The low-side hypothesis of `R1.H2.R1` asks: if `fract (t * a i) < 21/100`, find a later
Ulam value `a j` with `a j ≤ 512 * a i` and phase outside `Icc (21/100) (76/100)`.

We prove the whole case where `a i + 2` is already a Ulam value (`double_mem_case`):
with `t ∈ [0.40925, 0.40927]`, adding `2` adds `2t ≈ 0.8185` to the phase, so a phase
below `21/100` lands either above `76/100` or below `3/100`.  This discharges one whole
case.  The remaining missing-translate case is split according to whether `a i + 1`
is in the sequence, leaving two strictly local phase-propagation hypotheses.
-/

namespace OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1_H1_R1

open Erdos342 OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1

/-- Case `a i + 2 ∈ A`: the forced translate already has phase outside the broad arc. -/
theorem double_mem_case
    (a : ℕ → ℕ) (ha : IsUlamSequence a) (t : ℝ)
    (ht : t ∈ Set.Icc (40925/100000 : ℝ) (40927/100000))
    (i : ℕ) (_hi2 : a i ≠ 2)
    (hlow : Int.fract (t * a i) < 21/100)
    (hpair : ∃ k, a k = a i + 2) :
    ∃ j, a i < a j ∧ a j ≤ 512 * a i ∧ a j ≠ 2 ∧
      Int.fract (t * a j) ∉ Set.Icc (21/100 : ℝ) (76/100) := by
  rcases hpair with ⟨k, hk⟩
  have hinc := OMA.R_Erdos342_erdos_342_parts_i_R1.strictlyIncreasing ha
  have hmono : a 0 ≤ a i := hinc.monotone (Nat.zero_le i)
  have hpos : 1 ≤ a i := by rw [ha.1] at hmono; exact hmono
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · omega
  · nlinarith
  · intro hk2
    rw [hk] at hk2
    omega
  · -- Phase computation for `t * a k = t * a i + t * 2`.
    have ht2lo : (8185/10000 : ℝ) ≤ t * 2 := by
      have : (40925/100000 : ℝ) ≤ t := ht.1
      linarith
    have ht2hi : t * 2 < 8186/10000 := by
      have : t ≤ (40927/100000 : ℝ) := ht.2
      linarith
    have hf0 : 0 ≤ Int.fract (t * a i) := Int.fract_nonneg _
    have hf1 : Int.fract (t * a i) < 21/100 := hlow
    have hx : t * a i = Int.fract (t * a i) + (⌊t * a i⌋ : ℝ) := by
      rw [Int.fract_add_floor]
    have hk' : t * a k = t * a i + t * 2 := by rw [hk]; push_cast; ring
    set f : ℝ := Int.fract (t * a i)
    set z : ℤ := ⌊t * a i⌋
    set g : ℝ := f + t * 2
    have hk'' : t * a k = g + (z : ℝ) := by rw [hk']; dsimp [g, f, z]; linarith [hx]
    have hglo : (8185/10000 : ℝ) ≤ g := by dsimp [g]; linarith
    have hghi : g < 10286/10000 := by dsimp [g]; linarith
    by_cases hcase : g < 1
    · -- No wrap: `fract (t * a k) = g ≥ 0.8185 > 0.76`.
      have hfr : Int.fract (t * a k) = g := by
        apply (Int.fract_eq_iff).2
        refine ⟨by linarith, hcase, z, ?_⟩
        rw [hk'']; ring
      rw [hfr]
      intro hmem
      exact (not_lt_of_ge hmem.2) (by linarith)
    · -- Wrap by one: `fract (t * a k) = g - 1 < 0.0286 < 0.21`.
      have hfr : Int.fract (t * a k) = g - 1 := by
        apply (Int.fract_eq_iff).2
        refine ⟨by linarith, by linarith, z + 1, ?_⟩
        rw [hk'']
        push_cast
        ring
      rw [hfr]
      intro hmem
      exact (not_lt_of_ge hmem.1) (by linarith)

/-- H1: missing-translate low phase propagation when the next value `a i + 1` is present. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsUlamSequence a → ∀ t : ℝ,
    t ∈ Set.Icc (40925/100000 : ℝ) (40927/100000) →
    ∀ i, a i ≠ 2 → Int.fract (t * a i) < 21/100 →
      (¬ ∃ k, a k = a i + 2) →
      (∃ k, a k = a i + 1) →
      ∃ j, a i < a j ∧ a j ≤ 512 * a i ∧ a j ≠ 2 ∧
        Int.fract (t * a j) ∉ Set.Icc (21/100 : ℝ) (76/100)

/-- H2: missing-translate low phase propagation when `a i + 1` is also absent. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsUlamSequence a → ∀ t : ℝ,
    t ∈ Set.Icc (40925/100000 : ℝ) (40927/100000) →
    ∀ i, a i ≠ 2 → Int.fract (t * a i) < 21/100 →
      (¬ ∃ k, a k = a i + 2) →
      (¬ ∃ k, a k = a i + 1) →
      ∃ j, a i < a j ∧ a j ≤ 512 * a i ∧ a j ≠ 2 ∧
        Int.fract (t * a j) ∉ Set.Icc (21/100 : ℝ) (76/100)

theorem main : H1 → H2 → OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1.H1 := by
  intro h1 h2 a ha t ht i hi2 hlow
  by_cases hpair2 : ∃ k, a k = a i + 2
  · exact double_mem_case a ha t ht i hi2 hlow hpair2
  · by_cases hpair1 : ∃ k, a k = a i + 1
    · exact h1 a ha t ht i hi2 hlow hpair2 hpair1
    · exact h2 a ha t ht i hi2 hlow hpair2 hpair1

end OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1_H1_R1
