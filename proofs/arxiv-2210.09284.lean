import OMAStatements.S_arxiv_2210_09284
import Mathlib

-- Lemma 2.1 of arXiv:2210.09284. E is the union of the intervals [n, n + 1 - ε]. By Dirichlet
-- approximation some multiple m Δ is within ε of an integer (and not equal to it), so stepping
-- along the progression in steps of m moves the fractional part by less than ε each time and
-- must land in a gap (n + 1 - ε, n + 1).

namespace OMA.Proof_arxiv_2210_09284

open MeasureTheory Set

theorem step (x c ε : ℝ) (hc : c ≠ 0) (hcε : |c| < ε) :
    ∃ i : ℕ, ∃ z : ℤ, 1 - ε < x + i * c - z ∧ x + i * c - z < 1 := by
  have hf0 : 0 ≤ x - ⌊x⌋ := by linarith [Int.floor_le x]
  have hf1 : x - ⌊x⌋ < 1 := by linarith [Int.lt_floor_add_one x]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hd : 0 < -c := by linarith
    have habs : -c < ε := by rwa [abs_of_neg hneg] at hcε
    refine ⟨⌊(x - ⌊x⌋) / (-c)⌋₊ + 1, ⌊x⌋ - 1, ?_, ?_⟩
    · have h1 : (⌊(x - ⌊x⌋) / (-c)⌋₊ : ℝ) ≤ (x - ⌊x⌋) / (-c) :=
        Nat.floor_le (div_nonneg hf0 hd.le)
      rw [le_div_iff₀ hd] at h1
      push_cast
      nlinarith
    · have h2 : (x - ⌊x⌋) / (-c) < (⌊(x - ⌊x⌋) / (-c)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hd] at h2
      push_cast
      nlinarith
  · have habs : c < ε := by rwa [abs_of_pos hpos] at hcε
    have hq : 0 < (1 - (x - ⌊x⌋)) / c := div_pos (by linarith) hpos
    have hN : 0 < ⌈(1 - (x - ⌊x⌋)) / c⌉₊ := Nat.ceil_pos.mpr hq
    refine ⟨⌈(1 - (x - ⌊x⌋)) / c⌉₊ - 1, ⌊x⌋, ?_, ?_⟩
    · have h1 : (1 - (x - ⌊x⌋)) / c ≤ (⌈(1 - (x - ⌊x⌋)) / c⌉₊ : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hpos] at h1
      rw [Nat.cast_sub hN]
      push_cast
      nlinarith
    · have h2 : ((⌈(1 - (x - ⌊x⌋)) / c⌉₊ - 1 : ℕ) : ℝ) < (1 - (x - ⌊x⌋)) / c :=
        Nat.lt_ceil.mp (by omega)
      rw [lt_div_iff₀ hpos] at h2
      linarith

theorem main_proof : ∀ ε : ℝ, 0 < ε →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Ici 0 ∧
      (∀ b Δ : ℝ, Irrational Δ → ¬ ∀ n : ℕ, b + n * Δ ∈ E) ∧
      ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal (1 - ε) ≤ MeasureTheory.volume (E ∩ Set.Icc t (t + 1)) := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, MeasurableSet.empty, empty_subset _, fun b Δ _ h => h 0, fun t _ => ?_⟩
    rw [ENNReal.ofReal_of_nonpos (by linarith)]
    exact zero_le
  rw [not_le] at hε1
  refine ⟨⋃ n : ℕ, Icc (n : ℝ) (n + 1 - ε), MeasurableSet.iUnion fun _ => measurableSet_Icc,
    ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact le_trans (Nat.cast_nonneg n) hn.1
  · intro b Δ hΔ hall
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm0, -, hm⟩ := Real.exists_nat_abs_mul_sub_round_le Δ (Nat.succ_pos N)
    have hirr : Irrational ((m : ℝ) * Δ) := hΔ.natCast_mul hm0.ne'
    have hc : (m : ℝ) * Δ - round ((m : ℝ) * Δ) ≠ 0 :=
      sub_ne_zero.mpr (hirr.ne_int _)
    have hcε : |(m : ℝ) * Δ - round ((m : ℝ) * Δ)| < ε := by
      refine lt_of_le_of_lt hm ?_
      refine lt_of_le_of_lt ?_ hN
      push_cast
      apply one_div_le_one_div_of_le <;> linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    obtain ⟨i, z, h1, h2⟩ := step b _ ε hc hcε
    have hmem := hall (i * m)
    obtain ⟨n, hn1, hn2⟩ := mem_iUnion.mp hmem
    push_cast at hn1 hn2
    have e1 : (0 : ℝ) < (((n : ℤ) - (z + i * round ((m : ℝ) * Δ)) : ℤ) : ℝ) := by
      push_cast
      nlinarith
    have e2 : (((n : ℤ) - (z + i * round ((m : ℝ) * Δ)) : ℤ) : ℝ) < 1 := by
      push_cast
      nlinarith
    have e1' : (0 : ℤ) < (n : ℤ) - (z + i * round ((m : ℝ) * Δ)) := by exact_mod_cast e1
    have e2' : (n : ℤ) - (z + i * round ((m : ℝ) * Δ)) < 1 := by exact_mod_cast e2
    omega
  · intro t ht
    have hk1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
    have hk2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    by_cases hs : t ≤ ⌊t⌋₊ + 1 - ε
    · have hsub : Icc t (⌊t⌋₊ + 1 - ε) ∪ Icc ((⌊t⌋₊ : ℝ) + 1) (t + 1) ⊆
          (⋃ n : ℕ, Icc (n : ℝ) (n + 1 - ε)) ∩ Icc t (t + 1) := by
        rintro x (hx | hx)
        · exact ⟨mem_iUnion.mpr ⟨⌊t⌋₊, by linarith [hx.1], hx.2⟩, hx.1, by linarith [hx.2]⟩
        · refine ⟨mem_iUnion.mpr ⟨⌊t⌋₊ + 1, ?_, ?_⟩, by linarith [hx.1], hx.2⟩
          · push_cast; exact hx.1
          · push_cast; linarith [hx.2]
      refine le_trans ?_ (measure_mono hsub)
      rw [measure_union ?_ measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      · apply ENNReal.ofReal_le_ofReal; linarith
      · rw [Set.disjoint_left]
        intro x hx hx'
        linarith [hx.2, hx'.1]
    · rw [not_le] at hs
      have hsub : Icc ((⌊t⌋₊ : ℝ) + 1) (⌊t⌋₊ + 1 + 1 - ε) ⊆
          (⋃ n : ℕ, Icc (n : ℝ) (n + 1 - ε)) ∩ Icc t (t + 1) := by
        intro x hx
        refine ⟨mem_iUnion.mpr ⟨⌊t⌋₊ + 1, ?_, ?_⟩, by linarith [hx.1], by linarith [hx.2]⟩
        · push_cast; exact hx.1
        · push_cast; exact hx.2
      refine le_trans ?_ (measure_mono hsub)
      rw [Real.volume_Icc]
      apply ENNReal.ofReal_le_ofReal; linarith

end OMA.Proof_arxiv_2210_09284

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09284.main :=
  OMA.Proof_arxiv_2210_09284.main_proof
