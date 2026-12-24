import OMAStatements.S_mo_89145
import Mathlib.Tactic.Linarith

open MeasureTheory Set

namespace DensePolygon

noncomputable def curve (p : ℤ → ℝ × ℝ) (x : ℝ) :=
  p ⌊x⌋ + (x - (⌊x⌋ : ℝ)) • (p (⌊x⌋ + 1) - p ⌊x⌋)

lemma at_int (p : ℤ → ℝ × ℝ) (n : ℤ) : curve p n = p n := by
  simp [curve]

lemma cont (p : ℤ → ℝ × ℝ) : Continuous (curve p) := by
  have seg (n : ℤ) : ContinuousOn (curve p) (Icc (n : ℝ) (n + 1)) := by
    refine (show Continuous (fun x : ℝ => p n + (x - n) • (p (n+1) - p n)) from
      continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).continuousOn.congr ?_
    intro x hx
    rcases hx.2.eq_or_lt with h | h
    · rw [h, ← Int.cast_one (R := ℝ), ← Int.cast_add, at_int]
      simp
    · simp [curve, Int.floor_eq_on_Ico n x ⟨hx.1, h⟩]
  rw [continuous_iff_continuousAt]
  intro x
  let n := ⌊x⌋
  have ha := seg (n - 1)
  simp only [Int.cast_sub, Int.cast_one, sub_add_cancel] at ha
  have hb := ha.union_of_isClosed (seg n) isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hb
  exact hb.continuousAt (Icc_mem_nhds (lt_of_lt_of_le (by linarith : (n : ℝ) - 1 < n)
    (Int.floor_le x)) (Int.lt_floor_add_one x))

lemma upper (p : ℤ → ℝ × ℝ) : dimH (range (curve p)) ≤ 1 := by
  let L (n : ℤ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (p (n+1) - p n)
  have h : range (curve p) ⊆ ⋃ n : ℤ, range (fun t : ℝ => p n + L n t) := by
    rintro _ ⟨x, rfl⟩
    exact mem_iUnion.mpr ⟨⌊x⌋, x - (⌊x⌋ : ℝ), rfl⟩
  apply (dimH_mono h).trans
  rw [dimH_iUnion]
  refine iSup_le fun n => ?_
  exact ((LipschitzWith.const (p n)).add (L n).lipschitz).dimH_range_le.trans
    Real.dimH_univ.le

end DensePolygon

open DensePolygon

theorem OMA.solution : type_of% @OMA.S_mo_89145.main := by
  let q : ℚ × ℚ → ℝ × ℝ := fun p => (p.1, p.2)
  have hd : Dense (range q) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  constructor
  · have hz := (countable_range q).dimH_zero
    refine ⟨hd, hz, fun s hs => hausdorffMeasure_of_dimH_lt (d := s) ?_⟩
    rw [hz]
    exact_mod_cast hs
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℚ × ℚ)
  let p : ℤ → ℝ × ℝ := fun n => q (f n.toNat)
  have sub : range q ⊆ range (curve p) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨k, rfl⟩ := hf z
    exact ⟨((k : ℤ) : ℝ), by rw [at_int]; simp [p]⟩
  refine ⟨curve p, cont p, hd.mono sub, le_antisymm (upper p) ?_⟩
  obtain ⟨a, ha⟩ := sub (mem_range_self (f := q) (0, 0))
  obtain ⟨b, hb⟩ := sub (mem_range_self (f := q) (1, 0))
  have hi : Ioo (0 : ℝ) 1 ⊆ Prod.fst '' range (curve p) := by
    have h := intermediate_value_univ a b (cont p).fst
    simp only [ha, hb, q, Rat.cast_zero, Rat.cast_one] at h
    intro x hx
    obtain ⟨t, ht⟩ := h (Ioo_subset_Icc_self hx)
    exact ⟨curve p t, mem_range_self t, ht⟩
  have he : dimH (Ioo (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior, Module.finrank_self, Nat.cast_one]
    rw [isOpen_Ioo.interior_eq]
    exact nonempty_Ioo.mpr zero_lt_one
  exact he.ge.trans ((dimH_mono hi).trans
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).lipschitz.dimH_image_le _))
