import OMAStatements.S_arxiv_2512_16500
import Mathlib

namespace OMA.P_arxiv_2512_16500

open OMA.S_arxiv_2512_16500

theorem solution_main : type_of% @OMA.S_arxiv_2512_16500.main := by
  intro X X' Y _ _ _ _ _ _ _ x0 x0' y0 k hk s
  ext v
  simp only [Set.mem_preimage, filtration, Set.mem_ofPred_eq]
  constructor
  · intro h n hn p'
    rw [← Finsupp.mapDomain_comp]
    exact h n hn (fun i => k.val (p' i))
  · intro h n hn p
    have e := h n hn (fun i => Function.surjInv hk (p i))
    rw [← Finsupp.mapDomain_comp] at e
    have hfun : ((fun (f : BasedMap x0' y0) i => f.val (Function.surjInv hk (p i))) ∘
        precompose k) = (fun (f : BasedMap x0 y0) i => f.val (p i)) := by
      funext f i
      simp only [Function.comp_apply, precompose, ContinuousMap.comp_apply,
        Function.surjInv_eq hk]
    rw [hfun] at e
    exact e

end OMA.P_arxiv_2512_16500

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_16500.main :=
  OMA.P_arxiv_2512_16500.solution_main
