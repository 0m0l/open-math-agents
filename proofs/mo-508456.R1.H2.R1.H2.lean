import OMAReductions.R_mo_508456_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_508456_R1_H2_R1_H2

open MeasureTheory Set Filter OMA.R_mo_508456_R1_H2_R1
open scoped ENNReal

def Stage (x : ℕ → ℕ) (k : ℕ) : Set ℝ :=
  {a | ∃ n : ℕ, ∃ l r : ℝ, k ≤ n ∧ 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
    (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
    (k : ℝ) < (n : ℝ) * (r - l)}

def Good (x : ℕ → ℕ) : Set ℝ := ⋂ k, Stage x k

-- During one parameter cell, the residue advances by at most the frequency.
def Certified (x : ℕ → ℕ) (k q j : ℕ) : Prop :=
  ∃ n l r : ℕ, k ≤ n ∧ l < r ∧ r ≤ q ∧ k * q < n * (r - l) ∧
    ∀ i < n, let s := (j * x i) % q
      s + x i ≤ l ∨ (r ≤ s ∧ s + x i ≤ q + l)

-- The fraction 1 / m is common to all k. The prefix can vary by cell.
def CellBound (x : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ k : ℕ, ∃ q : ℕ, 0 < q ∧ ∃ A : Finset (Fin q),
    q ≤ m * A.card ∧
    ∀ j ∈ A, Certified x k q j


theorem antitone_stage (x : ℕ → ℕ) : Antitone (Stage x) := by
  intro k j h a
  rintro ⟨n, l, r, hjn, hl, hlr, hr, he, hg⟩
  exact ⟨n, l, r, h.trans hjn, hl, hlr, hr, he, (by exact_mod_cast h : (k : ℝ) ≤ j).trans_lt hg⟩

def cell (q j : ℕ) : Set ℝ := Ioo ((j : ℝ) / q) (((j : ℝ) + 1) / q)

theorem cell_stage (x : ℕ → ℕ) {k q j : ℕ} (hq : 0 < q)
    (hcert : Certified x k q j) : cell q j ⊆ Stage x k := by
  rintro a ⟨ha, hb⟩
  obtain ⟨n, l, r, hn, hlr, hrq, hg, ht⟩ := hcert
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hLR : (l : ℝ) < r := by exact_mod_cast hlr
  have hRQ : (r : ℝ) ≤ q := by exact_mod_cast hrq
  have hR : (r : ℝ) / q ≤ 1 := (div_le_iff₀ hQ).2 (by simpa using hRQ)
  have hL : (l : ℝ) / q < 1 :=
    (div_lt_div_of_pos_right hLR hQ).trans_le hR
  refine ⟨n, (l : ℝ) / q, (r : ℝ) / q, hn, by positivity,
    div_le_div_of_nonneg_right hLR.le hQ.le, hR, ?_, ?_⟩
  · intro i hi
    let s : ℕ := (j * x i) % q
    let y : ℝ := (s : ℝ) / q + (a - (j : ℝ) / q) * (x i : ℝ)
    have hlo : (s : ℝ) / q ≤ y := by
      dsimp [y]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.le) (Nat.cast_nonneg _))
    have hdelta : a - (j : ℝ) / q ≤ 1 / (q : ℝ) := by
      rw [add_div] at hb
      linarith
    have hhi : y ≤ ((s : ℝ) + (x i : ℝ)) / q := by
      rw [add_div]
      apply add_le_add_right
      calc
        _ ≤ (1 / (q : ℝ)) * (x i : ℝ) :=
          mul_le_mul_of_nonneg_right hdelta (Nat.cast_nonneg _)
        _ = _ := by ring
    have hDecomp : (s : ℝ) + (q : ℝ) * (((j * x i) / q : ℕ) : ℝ) = (j : ℝ) * (x i : ℝ) := by
      exact_mod_cast (Nat.mod_add_div (j * x i) q)
    have hf : Int.fract (a * (x i : ℝ)) = Int.fract y := by
      have heq : a * (x i : ℝ) = y + (((j * x i) / q : ℕ) : ℝ) := by
        dsimp [y]
        field_simp
        linarith only [hDecomp]
      rw [heq, Int.fract_add_natCast]
    rw [hf]
    have hy0 : 0 ≤ y := (by positivity : 0 ≤ (s : ℝ) / q).trans hlo
    rcases ht i hi with hleft | ⟨hright, hwrap⟩
    · have hsx : (s : ℝ) + (x i : ℝ) ≤ l := by exact_mod_cast hleft
      have hyl := hhi.trans (div_le_div_of_nonneg_right hsx hQ.le)
      rw [Int.fract_eq_self.mpr ⟨hy0, hyl.trans_lt hL⟩]
      exact fun h ↦ (not_lt_of_ge hyl) h.1
    · have hs : (r : ℝ) ≤ s := by exact_mod_cast hright
      have hsum : (s : ℝ) + (x i : ℝ) ≤ (q : ℝ) + l := by exact_mod_cast hwrap
      have hyr := (div_le_div_of_nonneg_right hs hQ.le).trans hlo
      have hyl := hhi.trans (div_le_div_of_nonneg_right hsum hQ.le)
      rw [add_div, div_self hQ.ne'] at hyl
      by_cases hy : y < 1
      · rw [Int.fract_eq_self.mpr ⟨hy0, hy⟩]
        exact fun h ↦ (not_lt_of_ge hyr) h.2
      · rw [← Int.fract_sub_one y, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        intro h
        exact (not_lt_of_ge (show y - 1 ≤ (l : ℝ) / q by linarith)) h.1
  · rw [← sub_div, ← mul_div_assoc, lt_div_iff₀ hQ]
    have hcast : ((k * q : ℕ) : ℝ) < ((n * (r - l) : ℕ) : ℝ) := by exact_mod_cast hg
    simpa only [Nat.cast_mul, Nat.cast_sub hlr.le] using hcast

theorem cell_pairwise (q : ℕ) (hq : 0 < q) (A : Finset (Fin q)) :
    (↑A : Set (Fin q)).PairwiseDisjoint (fun j ↦ cell q j) := by
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  have sep (i j : Fin q) (h : i < j) : Disjoint (cell q i) (cell q j) := by
    have hN : (i : ℕ) + 1 ≤ (j : ℕ) := h
    have hR : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hN
    have hDiv := div_le_div_of_nonneg_right hR hQ.le
    refine disjoint_left.mpr ?_
    rintro a ⟨_, hia⟩ ⟨haj, _⟩
    exact (not_lt_of_ge hDiv) (haj.trans hia)
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with hij | hji
  · exact sep i j hij
  · exact (sep j i hji).symm

theorem cell_union_bound (x : ℕ → ℕ) (m : ℕ) (hm : 0 < m) (hc : CellBound x m) (k : ℕ) :
    ENNReal.ofReal (1 / (m : ℝ)) ≤ volume (Stage x k ∩ Ioc 0 1) := by
  obtain ⟨q, hq, A, hcard, hA⟩ := hc k
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsub : (⋃ j ∈ A, cell q j) ⊆ Stage x k ∩ Ioc 0 1 := by
    intro a ha
    obtain ⟨j, hj, haj⟩ := mem_iUnion₂.mp ha
    have hJ : ((j : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    exact ⟨cell_stage x hq (hA j hj) haj,
      (by positivity : 0 ≤ ((j : ℕ) : ℝ) / q).trans_lt haj.1,
      haj.2.le.trans ((div_le_iff₀ hQ).2 (by simpa using hJ))⟩
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  have hCard : (q : ℝ) ≤ (m : ℝ) * A.card := by exact_mod_cast hcard
  have hd : ENNReal.ofReal (1 / (m : ℝ)) ≤ ENNReal.ofReal ((A.card : ℝ) / q) := by
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_div_iff₀ hM hQ, one_mul, mul_comm (A.card : ℝ)]
    exact hCard
  refine hd.trans (?_ : ENNReal.ofReal ((A.card : ℝ) / (q : ℝ)) ≤ volume (⋃ j ∈ A, cell q j))
    |>.trans (measure_mono hsub)
  rw [measure_biUnion_finset (cell_pairwise q hq A) (fun j _ ↦ measurableSet_Ioo)]
  have each (j : Fin q) : volume (cell q j) = ENNReal.ofReal (1 / (q : ℝ)) := by
    rw [cell, Real.volume_Ioo, add_div, add_sub_cancel_left]
  simp_rw [each, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg A.card), mul_one_div]
  exact le_rfl

end OMA.P_mo_508456_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_508456_R1_H2_R1.H2 := by
  open MeasureTheory Set Filter OMA.R_mo_508456_R1_H2_R1 OMA.P_mo_508456_R1_H2_R1_H2 in
  intro x m hm hc
  change CellBound x m at hc
  have hGood : Good x = {a : ℝ | ∀ k, a ∈ Stage x k} := Set.ext (fun _ ↦ mem_iInter)
  change 0 < volume ({a : ℝ | ∀ k, a ∈ Stage x k} ∩ Ioc 0 1)
  rw [← hGood]
  have eq : Good x ∩ Ioc 0 1 = ⋂ k : ℕ, Stage x k ∩ Ioc 0 1 := by
    rw [Good, iInter_inter]
  rw [eq, (show Antitone (fun k : ℕ ↦ Stage x k ∩ Ioc (0 : ℝ) 1) from
    fun _ _ hj ↦ inter_subset_inter_left _ (antitone_stage x hj)).measure_iInter]
  · have hd : 0 < ENNReal.ofReal (1 / (m : ℝ)) := ENNReal.ofReal_pos.mpr (by positivity)
    exact hd.trans_le (le_iInf (cell_union_bound x m hm hc))
  · exact fun k ↦ ((measurable_stage x k).inter measurableSet_Ioc).nullMeasurableSet
  · refine ⟨0, ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)⟩
    simp [Real.volume_Ioc]
