import OMAReductions.R_mo_508456_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_508456_R1_H2_R1

open MeasureTheory Set Filter

-- The fraction 1 / m is common to all k. The witnessing prefix can vary by cell.
def H1 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) →
    Summable (fun i ↦ 1 / (x i : ℝ)) →
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, ∃ q : ℕ, 0 < q ∧ ∃ A : Finset (Fin q),
      q ≤ m * A.card ∧ ∀ j ∈ A, ∃ n l r : ℕ,
        k ≤ n ∧ l < r ∧ r ≤ q ∧ k * q < n * (r - l) ∧
        ∀ i < n, let s := ((j : ℕ) * x i) % q
          s + x i ≤ l ∨ (r ≤ s ∧ s + x i ≤ q + l)

def H2 : Prop :=
  ∀ (x : ℕ → ℕ) (m : ℕ), 0 < m →
    (∀ k : ℕ, ∃ q : ℕ, 0 < q ∧ ∃ A : Finset (Fin q),
      q ≤ m * A.card ∧ ∀ j ∈ A, ∃ n l r : ℕ,
        k ≤ n ∧ l < r ∧ r ≤ q ∧ k * q < n * (r - l) ∧
        ∀ i < n, let s := ((j : ℕ) * x i) % q
          s + x i ≤ l ∨ (r ≤ s ∧ s + x i ≤ q + l)) →
    0 < volume ({a : ℝ | ∀ k : ℕ, ∃ n : ℕ, ∃ l r : ℝ, k ≤ n ∧ 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
      (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
      (k : ℝ) < (n : ℝ) * (r - l)} ∩ Ioc 0 1)

def H3 : Prop :=
  ∀ S : Set ℝ, MeasurableSet S →
    (∀ a, Int.fract a ∈ S ↔ a ∈ S) → (∀ a, 2 * a ∈ S → a ∈ S) →
    0 < volume (S ∩ Ioc 0 1) → ∀ᵐ a : ℝ ∂volume, a ∈ S

theorem measurable_stage (x : ℕ → ℕ) (k : ℕ) :
    MeasurableSet ({a : ℝ | ∃ n : ℕ, ∃ l r : ℝ, k ≤ n ∧ 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
    (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
    (k : ℝ) < (n : ℝ) * (r - l)}) := by
  let Stage := {a : ℝ | ∃ n : ℕ, ∃ l r : ℝ, k ≤ n ∧ 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
    (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
    (k : ℝ) < (n : ℝ) * (r - l)}
  classical
  let admissible (n : ℕ) (l r : ℚ) : Prop :=
    k ≤ n ∧ 0 ≤ (l : ℝ) ∧ (l : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧
    (k : ℝ) < (n : ℝ) * ((r : ℝ) - (l : ℝ))
  let avoids (n : ℕ) (l r : ℚ) : Set ℝ :=
    ⋂ i : Fin n, (fun a : ℝ ↦ Int.fract (a * (x i : ℝ))) ⁻¹' (Ioo (l : ℝ) (r : ℝ))ᶜ
  have eq : Stage = ⋃ n : ℕ, ⋃ l : ℚ, ⋃ r : ℚ, ⋃ (_ : admissible n l r), avoids n l r := by
    ext a
    simp only [Stage, mem_ofPred_eq, mem_iUnion, avoids, mem_iInter, mem_preimage, mem_compl_iff,
      Fin.forall_iff]
    constructor
    · rintro ⟨n, l, r, hkn, hl, hlr, hr, he, hg⟩
      have hn : 0 < (n : ℝ) := by
        by_contra! h
        have hnz : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
        rw [hnz, zero_mul] at hg
        exact (not_lt_of_ge (Nat.cast_nonneg k)) hg
      have hg' : (k : ℝ) / n < r - l := (div_lt_iff₀ hn).2 (by simpa [mul_comm] using hg)
      obtain ⟨l', hla, hlb⟩ := exists_rat_btwn (show l < r - (k : ℝ) / n by linarith)
      obtain ⟨r', hra, hrb⟩ :=
        exists_rat_btwn (show (l' : ℝ) + (k : ℝ) / n < r by linarith)
      have hk : 0 ≤ (k : ℝ) / n := by positivity
      have hlr' : (l' : ℝ) ≤ r' := by linarith
      refine ⟨n, l', r', ⟨hkn, hl.trans hla.le, hlr', hrb.le.trans hr, ?_⟩, ?_⟩
      · have bound : (k : ℝ) / n < (r' : ℝ) - (l' : ℝ) := by linarith
        simpa [mul_comm] using (div_lt_iff₀ hn).1 bound
      · intro i hi hh
        exact he i hi ⟨hla.trans hh.1, hh.2.trans hrb⟩
    · rintro ⟨n, l, r, ⟨hkn, hl, hlr, hr, hg⟩, he⟩
      exact ⟨n, l, r, hkn, hl, hlr, hr, he, hg⟩
  change MeasurableSet Stage
  rw [eq]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun l ↦
    MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun i ↦ ?_
  exact ((measurable_id.mul_const _).fract measurableSet_Ioo.compl)

theorem fract_scaled (a : ℝ) (m : ℕ) :
    Int.fract (Int.fract a * (m : ℝ)) = Int.fract (a * (m : ℝ)) := by
  obtain ⟨z, hz⟩ := Int.fract_mul_natCast a m
  have h : Int.fract a * (m : ℝ) = Int.fract (a * (m : ℝ)) + (z : ℝ) := by linarith
  rw [h, Int.fract_add_intCast, Int.fract_fract]

theorem main : H1 → H2 → H3 → OMA.R_mo_508456_R1.H2 := by
  intro finiteBound positiveMeasure zeroOne x hx hp hs threshold start
  let stage (k : ℕ) : Set ℝ := {a : ℝ | ∃ n : ℕ, ∃ l r : ℝ, k ≤ n ∧ 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
    (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
    (k : ℝ) < (n : ℝ) * (r - l)}
  let S : Set ℝ := ⋂ k, stage k
  have hmeas : MeasurableSet S := MeasurableSet.iInter (measurable_stage x)
  have memS (a : ℝ) : a ∈ S ↔ ∀ k : ℕ, ∃ n : ℕ, ∃ l r : ℝ,
      k ≤ n ∧ 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
      (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
      (k : ℝ) < (n : ℝ) * (r - l) := mem_iInter
  have hfract (a : ℝ) : Int.fract a ∈ S ↔ a ∈ S := by
    rw [memS, memS]
    simp only [fract_scaled]
  have hhalf (a : ℝ) (h : 2 * a ∈ S) : a ∈ S := by
    rw [memS] at h ⊢
    intro k
    obtain ⟨n, l, r, hn, hl, hlr, hr, he, hg⟩ := h (2 * k)
    refine ⟨n, l / 2, r / 2, by omega, by linarith, by linarith, by linarith, ?_, ?_⟩
    · intro i hi hh
      have hexpr : (2 * a) * (x i : ℝ) = (a * (x i : ℝ)) * ((2 : ℕ) : ℝ) := by norm_num; ring
      have hb : Int.fract (a * (x i : ℝ)) * ((2 : ℕ) : ℝ) ∈ Ico (0 : ℝ) 1 :=
        ⟨by positivity, by push_cast; linarith [hh.2]⟩
      have hf := fract_scaled (a * (x i : ℝ)) 2
      rw [Int.fract_eq_self.mpr hb] at hf
      apply he i hi
      rw [hexpr, ← hf]
      constructor <;> push_cast <;> linarith [hh.1, hh.2]
    · push_cast at hg
      nlinarith only [hg]
  obtain ⟨m, hm, hCells⟩ := finiteBound x hx hp hs
  have hpS : 0 < volume (S ∩ Ioc 0 1) := by
    rw [Set.ext memS]
    exact positiveMeasure x m hm hCells
  filter_upwards [zeroOne S hmeas hfract hhalf hpS] with a ha
  obtain ⟨n, l, r, hn, hl, hlr, hr, he, hg⟩ := (memS a).mp ha (max threshold start)
  exact ⟨n, l, r, (le_max_right _ _).trans hn, hl, hlr, hr, he,
    (by exact_mod_cast le_max_left threshold start : (threshold : ℝ) ≤ (max threshold start : ℕ)).trans_lt hg⟩

end OMA.R_mo_508456_R1_H2_R1
