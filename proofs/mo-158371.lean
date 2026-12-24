import OMAStatements.S_mo_158371

open OMA.S_mo_158371
open MeasureTheory Set Matrix
open scoped OnePoint

namespace OMA.P_mo_158371

def shift (a : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma shift_infty (a : ℂ) :
    (shift a).toGL • (∞ : OnePoint ℂ) = ∞ := by
  rw [OnePoint.smul_infty_eq_self_iff]
  rfl

lemma shift_coe (a z : ℂ) :
    (shift a).toGL • (z : OnePoint ℂ) = ((z + a : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  change (if 0 * z + 1 = 0 then (∞ : OnePoint ℂ) else (((1 * z + a) / (0 * z + 1) : ℂ) : OnePoint ℂ)) = _
  simp

def strip (i : ℤ) : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' (Complex.re ⁻¹' Ico (i : ℝ) ((i : ℝ) + 1))

lemma strip_coe (i : ℤ) (z : ℂ) :
    (z : OnePoint ℂ) ∈ strip i ↔ (i : ℝ) ≤ z.re ∧ z.re < (i : ℝ) + 1 := by
  constructor
  · rintro ⟨w, hw, he⟩
    rw [OnePoint.coe_injective he] at hw
    exact hw
  · intro h
    exact ⟨z, h, rfl⟩

lemma strip_infty (i : ℤ) : (∞ : OnePoint ℂ) ∉ strip i :=
  OnePoint.infty_notMem_image_coe

lemma shift_preimage_strip (i : ℤ) :
    (fun z : OnePoint ℂ => (shift (-(i : ℂ))).toGL • z) ⁻¹' strip 0 = strip i := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [shift_infty, strip_infty]
  | coe z =>
    rw [mem_preimage, shift_coe, strip_coe, strip_coe]
    simp only [Complex.add_re, Complex.neg_re, Complex.intCast_re, Int.cast_zero, zero_add]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

def exchange : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

lemma exchange_infty : exchange.toGL • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]
  change (if (1 : ℂ) = 0 then (∞ : OnePoint ℂ) else (((0 : ℂ) / 1 : ℂ) : OnePoint ℂ)) = _
  simp

end OMA.P_mo_158371

open OMA.P_mo_158371

theorem OMA.solution : type_of% @OMA.S_mo_158371.main := by
  letI : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  letI : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  rintro ⟨μ, hpos, hfin, hpres⟩
  have hm (i : ℤ) : MeasurableSet (strip i) := by
    exact OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
      (Complex.continuous_re.measurable measurableSet_Ico)
  have heq (i : ℤ) : μ (strip i) = μ (strip 0) := by
    rw [← shift_preimage_strip i]
    exact (hpres (shift (-(i : ℂ)))).measure_preimage (hm 0).nullMeasurableSet
  have hd : Pairwise (Function.onFun Disjoint strip) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    induction x using OnePoint.rec with
    | infty => exact strip_infty i hi
    | coe z =>
      rw [strip_coe] at hi hj
      rcases lt_or_gt_of_ne hij with h | h
      · have hh : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
        linarith [hi.2, hj.1]
      · have hh : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show j + 1 ≤ i by omega)
        linarith [hj.2, hi.1]
  have hz : μ (strip 0) = 0 := by
    by_contra hn
    apply (not_lt_of_ge (le_refl (⊤ : ENNReal)))
    calc
      ⊤ = ∑' _ : ℤ, μ (strip 0) := (ENNReal.tsum_const_eq_top_of_ne_zero hn).symm
      _ = ∑' i : ℤ, μ (strip i) := by simp only [heq]
      _ = μ (⋃ i, strip i) := (measure_iUnion hd hm).symm
      _ < ⊤ := (measure_mono (subset_univ _)).trans_lt hfin
  have hcover : (⋃ i : ℤ, strip i) = range ((↑) : ℂ → OnePoint ℂ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨z, _, rfl⟩ := hi
      exact mem_range_self z
    · rintro ⟨z, rfl⟩
      exact mem_iUnion.mpr ⟨⌊z.re⌋, (strip_coe _ _).mpr ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩
  have hrange : μ (range ((↑) : ℂ → OnePoint ℂ)) = 0 := by
    rw [← hcover]
    exact measure_iUnion_null fun i => (heq i).trans hz
  have hinfty : μ ({∞} : Set (OnePoint ℂ)) = 0 := by
    apply le_antisymm _ bot_le
    calc
      μ ({∞} : Set (OnePoint ℂ)) ≤ μ ((fun z : OnePoint ℂ => exchange.toGL • z) ⁻¹' range ((↑) : ℂ → OnePoint ℂ)) := by
        apply measure_mono
        intro x hx
        rw [mem_singleton_iff.mp hx, mem_preimage, exchange_infty]
        exact mem_range_self (0 : ℂ)
      _ = μ (range ((↑) : ℂ → OnePoint ℂ)) :=
        (hpres exchange).measure_preimage OnePoint.isOpen_range_coe.measurableSet.nullMeasurableSet
      _ = 0 := hrange
  have hu : μ univ = 0 := by
    rw [← OnePoint.range_coe_union_infty]
    exact measure_union_null hrange hinfty
  exact (ne_of_gt hpos) hu
