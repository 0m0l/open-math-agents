-- Credit: @MBimrose
import OMAReductions.R_Erdos342_erdos_342_parts_i_R1_H2_R1

/-!
# High-side phase propagation: the top phase band with existing translate is proved

The high-side hypothesis of `R1.H2.R1` asks: if `fract (t * a i) > 76/100`, find a later
Ulam value `a j` with `a j ≤ 512 * a i` and phase outside `Icc (21/100) (76/100)`.

We prove the whole explicit phase band `fract (t * a i) > 19/20` when `a i + 2` is a
Ulam value (`high_band_case`): adding `2` adds `2t ≈ 0.8185`, wrapping once and landing
above `0.7685 > 76/100`.  The remaining cases are split by whether `a i + 1` is present,
giving two strictly easier missing-band hypotheses.
-/

namespace OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1_H2_R1

open Erdos342 OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1

theorem high_band_case
    (a : ℕ → ℕ) (ha : IsUlamSequence a) (t : ℝ)
    (ht : t ∈ Set.Icc (40925/100000 : ℝ) (40927/100000))
    (i : ℕ)
    (hhigh : (19/20 : ℝ) < Int.fract (t * a i))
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
  · have ht2lo : (8185/10000 : ℝ) ≤ t * 2 := by
      have : (40925/100000 : ℝ) ≤ t := ht.1
      linarith
    have ht2hi : t * 2 < 8186/10000 := by
      have : t ≤ (40927/100000 : ℝ) := ht.2
      linarith
    have hf0 : 0 ≤ Int.fract (t * a i) := Int.fract_nonneg _
    have hf1 : Int.fract (t * a i) < 1 := Int.fract_lt_one _
    have hx : t * a i = Int.fract (t * a i) + (⌊t * a i⌋ : ℝ) := by
      rw [Int.fract_add_floor]
    have hk' : t * a k = t * a i + t * 2 := by rw [hk]; push_cast; ring
    set f : ℝ := Int.fract (t * a i)
    set z : ℤ := ⌊t * a i⌋
    set g : ℝ := f + t * 2
    have hk'' : t * a k = g + (z : ℝ) := by rw [hk']; dsimp [g, f, z]; linarith [hx]
    have hglo : (17685/10000 : ℝ) < g := by dsimp [g]; linarith
    have hghi : g < 18186/10000 := by dsimp [g]; linarith
    have hfr : Int.fract (t * a k) = g - 1 := by
      apply (Int.fract_eq_iff).2
      refine ⟨by linarith, by linarith, z + 1, ?_⟩
      rw [hk'']
      push_cast
      ring
    rw [hfr]
    intro hmem
    exact (not_lt_of_ge hmem.2) (by linarith)

/-- H1: remaining high-side propagation when `a i + 1` is present. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsUlamSequence a → ∀ t : ℝ,
    t ∈ Set.Icc (40925/100000 : ℝ) (40927/100000) →
    ∀ i, a i ≠ 2 → 76/100 < Int.fract (t * a i) →
      ¬ ((19/20 : ℝ) < Int.fract (t * a i) ∧ ∃ k, a k = a i + 2) →
      (∃ k, a k = a i + 1) →
      ∃ j, a i < a j ∧ a j ≤ 512 * a i ∧ a j ≠ 2 ∧
        Int.fract (t * a j) ∉ Set.Icc (21/100 : ℝ) (76/100)

/-- H2: remaining high-side propagation when `a i + 1` is absent. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsUlamSequence a → ∀ t : ℝ,
    t ∈ Set.Icc (40925/100000 : ℝ) (40927/100000) →
    ∀ i, a i ≠ 2 → 76/100 < Int.fract (t * a i) →
      ¬ ((19/20 : ℝ) < Int.fract (t * a i) ∧ ∃ k, a k = a i + 2) →
      (¬ ∃ k, a k = a i + 1) →
      ∃ j, a i < a j ∧ a j ≤ 512 * a i ∧ a j ≠ 2 ∧
        Int.fract (t * a j) ∉ Set.Icc (21/100 : ℝ) (76/100)

theorem main : H1 → H2 → OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1.H2 := by
  intro h1 h2 a ha t ht i hi2 hhigh
  by_cases hex : ((19/20 : ℝ) < Int.fract (t * a i) ∧ ∃ k, a k = a i + 2)
  · exact high_band_case a ha t ht i hex.1 hex.2
  · by_cases hp1 : ∃ k, a k = a i + 1
    · exact h1 a ha t ht i hi2 hhigh hex hp1
    · exact h2 a ha t ht i hi2 hhigh hex hp1

end OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1_H2_R1
