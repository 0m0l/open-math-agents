import OMAStatements.S_mo_20171
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set OMA.S_mo_20171

theorem cell_volume {m n : ℕ} (a : Grid m n) : volume (cell a) = 1 := by
  unfold cell
  rw [Real.volume_pi_Ico]
  simp

theorem cell_meas {m n : ℕ} (a : Grid m n) : MeasurableSet (cell a) := by
  unfold cell
  exact MeasurableSet.univ_pi fun i => measurableSet_Ico

theorem cell_floor {m n : ℕ} (a : Grid m n) (x : Fin m → ℝ) (hx : x ∈ cell a) (i : Fin m) :
    ⌊x i⌋₊ = (a.val i : ℕ) := by
  unfold cell anchor at hx
  have h := hx i (mem_univ i)
  have h0 : (0:ℝ) ≤ x i := le_trans (Nat.cast_nonneg _) h.1
  exact (Nat.floor_eq_iff h0).mpr ⟨h.1, h.2⟩

theorem cell_disj {m n : ℕ} : Pairwise (Function.onFun Disjoint (fun a : Grid m n => cell a)) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  apply hab
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [← cell_floor a x hxa i, ← cell_floor b x hxb i]

theorem cover {m n : ℕ} : simplex m n ⊆ ⋃ a : Grid m n, cell a := by
  intro x ⟨hx0, hxs⟩
  have hle : ∀ i, (⌊x i⌋₊ : ℝ) ≤ x i := fun i => Nat.floor_le (hx0 i)
  have hsum : ((∑ i, ⌊x i⌋₊ : ℕ) : ℝ) ≤ n := by
    push_cast
    exact le_trans (Finset.sum_le_sum fun i _ => hle i) hxs
  have hsum' : ∑ i, ⌊x i⌋₊ ≤ n := by exact_mod_cast hsum
  have hi : ∀ i, ⌊x i⌋₊ < n + 1 := by
    intro i
    have : ⌊x i⌋₊ ≤ ∑ j, ⌊x j⌋₊ :=
      Finset.single_le_sum (f := fun j => ⌊x j⌋₊) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let a : Grid m n := ⟨fun i => ⟨⌊x i⌋₊, hi i⟩, hsum'⟩
  refine mem_iUnion.mpr ⟨a, ?_⟩
  intro i _
  exact ⟨hle i, Nat.lt_floor_add_one (x i)⟩

theorem cell_sub {m n : ℕ} : (⋃ a : Grid m n, cell a) ⊆ simplex m ((n : ℝ) + m) := by
  intro x hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  unfold cell anchor at ha
  refine ⟨fun i => le_trans (Nat.cast_nonneg _) (ha i (mem_univ i)).1, ?_⟩
  have h1 : ∑ i, x i ≤ ∑ i, (((a.val i : ℕ) : ℝ) + 1) :=
    Finset.sum_le_sum fun i _ => (ha i (mem_univ i)).2.le
  have h2 : ((∑ i, (a.val i : ℕ) : ℕ) : ℝ) ≤ n := by exact_mod_cast a.2
  rw [Finset.sum_add_distrib] at h1
  push_cast at h2
  simp at h1
  linarith

theorem pt_bound (u v L : ℝ) (h : u ≤ v + L) :
    ENNReal.ofReal (Real.exp u) ≤ ENNReal.ofReal (Real.exp L) * ENNReal.ofReal (Real.exp v) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos L).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

theorem OMA.solution : type_of% @OMA.S_mo_20171.main := by
  intro m n g L hg hL
  intro f S M
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hg)
  constructor
  · calc (∫⁻ x in simplex m n, f x) ≤ ∫⁻ x in ⋃ a : Grid m n, cell a, f x := lintegral_mono_set cover
      _ ≤ ∑' a : Grid m n, ∫⁻ x in cell a, f x := lintegral_iUnion_le _ _
      _ = ∑ a : Grid m n, ∫⁻ x in cell a, f x := tsum_fintype _
      _ ≤ ∑ a : Grid m n, M * f (anchor a) := by
          refine Finset.sum_le_sum fun a _ => ?_
          calc (∫⁻ x in cell a, f x) ≤ ∫⁻ x in cell a, M * f (anchor a) :=
                setLIntegral_mono measurable_const fun x hx =>
                  pt_bound _ _ _ (by have := hL a x hx; rw [abs_le] at this; linarith)
            _ = M * f (anchor a) := by rw [setLIntegral_const, cell_volume, mul_one]
      _ = M * S := by rw [Finset.mul_sum]
  · calc S = ∑ a : Grid m n, f (anchor a) := rfl
      _ ≤ ∑ a : Grid m n, M * ∫⁻ x in cell a, f x := by
          refine Finset.sum_le_sum fun a _ => ?_
          calc f (anchor a) = ∫⁻ x in cell a, f (anchor a) := by
                rw [setLIntegral_const, cell_volume, mul_one]
            _ ≤ ∫⁻ x in cell a, M * f x :=
                setLIntegral_mono (hf.const_mul _) fun x hx =>
                  pt_bound _ _ _ (by have := hL a x hx; rw [abs_le] at this; linarith)
            _ = M * ∫⁻ x in cell a, f x := lintegral_const_mul _ hf
      _ = M * ∑' a : Grid m n, ∫⁻ x in cell a, f x := by rw [tsum_fintype, Finset.mul_sum]
      _ = M * ∫⁻ x in ⋃ a : Grid m n, cell a, f x := by
          rw [lintegral_iUnion cell_meas cell_disj]
      _ ≤ M * ∫⁻ x in simplex m ((n : ℝ) + m), f x := by
          exact mul_le_mul_right (lintegral_mono_set cell_sub) _
