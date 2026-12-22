import OMAStatements.S_arxiv_2512_16500
import Mathlib

open OMA.S_arxiv_2512_16500

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_16500.main := by
  intro X X' Y _ _ _ _ _ _ _ x₀ x₀' y₀ k hk s
  ext v
  constructor
  · intro hv n hn p
    rw [← Finsupp.mapDomain_comp]
    exact hv n hn (fun i => k.val (p i))
  · intro hv n hn p
    choose q hq using fun i => hk (p i)
    have h := hv n hn q
    rw [← Finsupp.mapDomain_comp] at h
    simpa only [Function.comp_def, precompose, ContinuousMap.comp_apply, hq] using h
