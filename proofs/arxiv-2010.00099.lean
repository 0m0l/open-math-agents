import OMAStatements.S_arxiv_2010_00099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00099.main := by
  intro n V D _ _ δ split iterate graded coradical
  have hsub : ∀ k, graded k ⊆ coradical k := by
    intro k a ha i
    by_cases hki : k < i.val
    · have h0 : a i = 0 := ha i hki
      rw [h0, map_zero]
    · funext w
      exfalso
      obtain ⟨w, hpos, hsum⟩ := w
      have h1 : ∑ j : Fin (k + 1), (1 : ℕ) ≤ ∑ j, w j :=
        Finset.sum_le_sum (fun j _ => hpos j)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h1
      omega
  refine ⟨hsub, ?_⟩
  intro hinj k
  refine Set.Subset.antisymm (hsub k) ?_
  intro a ha i hki
  have hall : ∀ m, k ≤ m → δ m i (a i) = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ha i
    | succ m _ ih =>
      rw [iterate m i, AddMonoidHom.comp_apply, ih, map_zero]
  have hpos : 0 < i.val := by omega
  apply hinj i hpos
  rw [hall (i.val - 1) (by omega), map_zero]
