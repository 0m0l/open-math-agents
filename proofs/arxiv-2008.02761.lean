import OMAStatements.S_arxiv_2008_02761
import Mathlib
open OMA.S_arxiv_2008_02761 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_02761.main := by
  intro X Y _ _ _ π μ K hπ hμ hμ1 hK hK1 hlump
  classical
  have hsum : ∀ w : X → ℝ, ∑ y, fibreMass π w y = ∑ x, w x := by
    intro w
    unfold fibreMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_ite_eq]
    simp
  have hnn : ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → ∀ y, 0 ≤ fibreMass π w y := by
    intro w hw y
    unfold fibreMass
    exact Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [hw x])
  let s : Y → X := fun y => (hπ y).choose
  have hs : ∀ y, π (s y) = y := fun y => (hπ y).choose_spec
  refine ⟨fun y z => fibreMass π (K (s y)) z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y z; exact hnn _ (hK (s y)) z
  · intro y; rw [hsum]; exact hK1 _
  · intro x y; exact hlump _ _ (hs (π x)) y
  · exact hnn _ hμ
  · rw [hsum]; exact hμ1
  · have hQ : ∀ x y, fibreMass π (K (s (π x))) y = fibreMass π (K x) y :=
      fun x y => hlump _ _ (hs (π x)) y
    have key : ∀ ys x, projectedTail π K x ys =
        chainTail (fun y z => fibreMass π (K (s y)) z) (π x) ys := by
      intro ys
      induction ys with
      | nil => intro x; rfl
      | cons y ys ih =>
        intro x
        show fibreMass π (fun z => K x z * projectedTail π K z ys) y =
          fibreMass π (K (s (π x))) y *
            chainTail (fun y z => fibreMass π (K (s y)) z) y ys
        rw [hQ]
        unfold fibreMass
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z _
        split_ifs with h
        · beta_reduce; rw [ih z, h]; rfl
        · simp
    intro y ys
    unfold fibreMass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with h
    · beta_reduce; rw [key ys x, h]; rfl
    · simp
