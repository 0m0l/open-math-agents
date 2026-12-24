import OMAReductions.R_oeis_a116473_R3
import Mathlib
open YoungDiagram Finset

private def tailRows (ξ : YoungDiagram) : YoungDiagram where
  cells := ξ.cells.filter (fun p => (p.1 + 1,p.2) ∈ ξ)
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨k,l⟩ ⟨hi : k ≤ i,hj : l ≤ j⟩ h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ξ.up_left_mem hi hj h₁,
      ξ.up_left_mem (Nat.succ_le_succ hi) hj h₂⟩

private theorem tail_mem (ξ : YoungDiagram) (i j : ℕ) :
    (i,j) ∈ tailRows ξ ↔ (i+1,j) ∈ ξ := by
  rw [← mem_cells,tailRows]
  simp only [mem_filter,mem_cells]
  exact ⟨fun h => h.2,fun h => ⟨ξ.up_left_mem (Nat.le_succ i) le_rfl h,h⟩⟩

private def pushRow (μ : YoungDiagram) (w : ℕ) : YoungDiagram :=
  ofRowLens (max (μ.rowLen 0) w :: μ.rowLens) (by
    rw [List.sortedGE_iff_pairwise,List.pairwise_cons]
    refine ⟨?_,List.sortedGE_iff_pairwise.mp μ.rowLens_sorted⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (show x ∈ (List.range (μ.colLen 0)).map μ.rowLen from hx)
    exact (μ.rowLen_anti 0 i (Nat.zero_le i)).trans (le_max_left _ _))

private theorem push_width (μ : YoungDiagram) (w : ℕ) (hw : μ.rowLen 0 ≤ w) :
    (pushRow μ w).rowLen 0 = w := by
  have H (j : ℕ) : j < (pushRow μ w).rowLen 0 ↔ j < w := by
    rw [← mem_iff_lt_rowLen]
    simp [pushRow,mem_ofRowLens,max_eq_right hw]
  by_contra h
  rcases lt_or_gt_of_ne h with h'|h'
  · exact (Nat.lt_irrefl _) ((H _).mpr h')
  · exact (Nat.lt_irrefl _) ((H _).mp h')

private theorem push_mem (μ : YoungDiagram) (w i j : ℕ) :
    (i+1,j) ∈ pushRow μ w ↔ (i,j) ∈ μ := by
  conv_rhs => rw [← ofRowLens_to_rowLens_eq_self (μ := μ)]
  simp [pushRow,mem_ofRowLens]

private theorem widths_mono {μ ν : YoungDiagram} (h : μ ≤ ν) (i : ℕ) :
    μ.rowLen i ≤ ν.rowLen i := by
  by_contra! h'
  exact (Nat.lt_irrefl _) (mem_iff_lt_rowLen.mp (h (mem_iff_lt_rowLen.mpr h')))

private theorem peel (μ : YoungDiagram) (w : ℕ) :
    tailRows (pushRow μ w) = μ := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  exact (tail_mem _ _ _).trans (push_mem μ w i j)

private theorem small (ξ : YoungDiagram) : (tailRows ξ).rowLen 0 ≤ ξ.rowLen 0 := by
  apply widths_mono
  rintro ⟨i,j⟩ h
  exact ξ.up_left_mem (Nat.le_succ i) le_rfl ((tail_mem ξ i j).mp h)

private theorem rebuild (ξ : YoungDiagram) : pushRow (tailRows ξ) (ξ.rowLen 0) = ξ := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  cases i with
  | zero => rw [mem_iff_lt_rowLen,mem_iff_lt_rowLen,push_width _ _ (small ξ)]
  | succ i => exact (push_mem _ _ _ _).trans (tail_mem _ _ _)

theorem OMA.solution : OMA.R_oeis_a116473_R3.H1 := by
  classical
  intro μ F w hf hw
  let pairs : Finset (Σ _ : YoungDiagram, ℕ) :=
    F.sigma fun ν => Icc (ν.rowLen 0) w
  let add : (Σ _ : YoungDiagram, ℕ) → YoungDiagram := fun p => pushRow p.1 p.2
  have good (p) (hp : p ∈ pairs) : p.1 ≤ μ ∧ p.1.rowLen 0 ≤ p.2 ∧ p.2 ≤ w := by
    obtain ⟨hν,hj⟩ := mem_sigma.mp hp
    exact ⟨(hf _).mp hν,mem_Icc.mp hj⟩
  have fst (p) (hp : p ∈ pairs) : (add p).rowLen 0 = p.2 :=
    push_width _ _ (good p hp).2.1
  have inj : Set.InjOn add (pairs : Set _) := by
    rintro ⟨ν,j⟩ hp ⟨τ,k⟩ hq eq
    have e : ν = τ := by simpa only [add,peel] using congrArg tailRows eq
    have e' : j = k := (fst _ hp).symm.trans ((congrArg (fun ξ : YoungDiagram => ξ.rowLen 0) eq).trans (fst _ hq))
    subst τ
    subst k
    rfl
  refine ⟨pushRow μ w,pairs.image add,?_,push_width _ _ hw,?_,?_⟩
  · intro ξ
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      rintro ⟨i,j⟩ hcell
      cases i with
      | zero =>
        rw [mem_iff_lt_rowLen,fst _ hp] at hcell
        rw [mem_iff_lt_rowLen,push_width _ _ hw]
        exact hcell.trans_le (good p hp).2.2
      | succ i =>
        exact (push_mem _ _ _ _).mpr ((good p hp).1 ((push_mem _ _ _ _).mp hcell))
    · intro h
      refine mem_image.mpr ⟨⟨tailRows ξ,ξ.rowLen 0⟩,?_,rebuild ξ⟩
      have ht : tailRows ξ ≤ μ := by
        rintro ⟨i,j⟩ hcell
        exact (push_mem _ _ _ _).mp (h ((tail_mem _ _ _).mp hcell))
      exact mem_sigma.mpr ⟨(hf _).mpr ht,mem_Icc.mpr
        ⟨small ξ,(widths_mono h 0).trans_eq (push_width _ _ hw)⟩⟩
  · intro i
    have H (j : ℕ) : j < (pushRow μ w).rowLen (i+1) ↔ j < μ.rowLen i := by
      rw [← mem_iff_lt_rowLen,← mem_iff_lt_rowLen,push_mem]
    by_contra h
    rcases lt_or_gt_of_ne h with h'|h'
    · exact (Nat.lt_irrefl _) ((H _).mpr h')
    · exact (Nat.lt_irrefl _) ((H _).mp h')
  · intro f
    rw [sum_image inj,sum_sigma']
    exact sum_congr rfl fun p hp => congrArg f (fst p hp)
