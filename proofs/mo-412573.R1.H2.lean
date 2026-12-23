import OMAReductions.R_mo_412573_R1

/-! Adapted from @pankajarm's MO412573 proof and @bigdegenenergy's R1 reduction. -/

open PowerSeries OMA.S_mo_412573

namespace SeriesBridge

variable {R : Type} [CommRing R]

lemma frs_eq (n : ℕ) (f : ℕ → R) : finRangeSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finRangeSum, ih, Finset.sum_range_succ]

lemma listSum_eq (L : List R) : listSum L = L.sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [listSum, ih, List.sum_cons]

lemma listRange_sum (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

lemma sum_flatMap' {α : Type} (L : List α) (g : α → List R) :
    (L.flatMap g).sum = (L.map fun a => (g a).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]


end SeriesBridge

open SeriesBridge

theorem OMA.solution : OMA.R_mo_412573_R1.H2 := by
  intro R α _ e w k
  induction k with
  | zero => intro s; cases s <;> simp [forestEnum, listSum, fpsPow, fpsOne]
  | succ k ih =>
    intro s
    simp only [listSum_eq] at ih ⊢
    rw [forestEnum, List.map_flatMap, sum_flatMap', listRange_sum,
      fpsPow, fpsMul, frs_eq, ← Finset.sum_range_reflect _ (s+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have h : s - (s - i) = i := Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    simp only [Nat.add_sub_cancel, h]
    rw [List.map_flatMap, sum_flatMap', mul_comm, ← ih i, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro t _
    rw [List.map_map, ← List.sum_map_mul_left]
    simp [Function.comp_def]
