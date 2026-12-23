import OMAReductions.R_arxiv_2001_08705_R1
import Mathlib
open OMA.S_arxiv_2001_08705 Finset SimpleGraph

theorem OMA.solution : OMA.R_arxiv_2001_08705_R1.H4 := by
  classical
  intro n p hp hq A B sub
  have pq : 0 < 1-p := by linarith
  constructor
  · unfold probability
    apply sum_le_sum_of_subset_of_nonneg
    · intro G h
      exact mem_filter.mpr ⟨mem_univ _,sub G (mem_filter.mp h).2⟩
    · intro _ _ _
      positivity
  · let U := (⊤ : SimpleGraph (Fin n)).edgeFinset
    let edges := fun G : SimpleGraph (Fin n) => G.edgeFinset
    let F (s : Finset (Sym2 (Fin n))) := p^s.card * (1-p)^(U.card-s.card)
    have inj : Function.Injective edges := fun _ _ h => edgeFinset_inj.mp h
    let S := (univ : Finset (SimpleGraph (Fin n))).filter B
    have hu : U.card = n.choose 2 := by
      unfold U
      rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    have mass : ∑ s ∈ U.powerset, F s = 1 := by
      have prod := Finset.prod_add (fun _ => p) (fun _ => 1-p) U
      simp only [show p + (1-p) = 1 by ring, prod_const_one] at prod
      rw [prod]
      apply sum_congr rfl
      intro s hs
      rw [prod_const,prod_const,card_sdiff_of_subset (mem_powerset.mp hs)]
    calc
      _ = ∑ s ∈ S.image edges, F s := by
        rw [sum_image inj.injOn]
        apply sum_congr rfl
        intro G _
        dsimp only [F,edges]
        rw [hu,edgeFinset_card,Set.ncard_eq_toFinset_card',Set.toFinset_card]
      _ ≤ ∑ s ∈ U.powerset, F s := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro s hs
          obtain ⟨G,_,rfl⟩ := mem_image.mp hs
          exact mem_powerset.mpr (edgeFinset_mono le_top)
        · intro s _ _
          unfold F
          positivity
      _ = 1 := mass
