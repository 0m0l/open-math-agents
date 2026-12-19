import OMAStatements.S_arxiv_1901_03451
import Mathlib

private lemma cols (e : Fin 7 → Fin 7 → ℕ) (hi : ∀ v, (∑ u, e u v) = 3) (v : Fin 7) : e 0 v + (e 1 v + (e 2 v + (e 3 v + (e 4 v + (e 5 v + e 6 v))))) = 3 := by
  tauto

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main := by
  intro e hd hp hi _ hb
  have i := cols e hi 2
  have j := cols e hi 3
  have k := cols e hi 6
  have p := hp 2 3 (by decide)
  have q := hp 2 6 (by decide)
  have r := hp 3 6 (by decide)
  have b := hb 2 (by decide)
  have c := hb 3 (by decide)
  have d := hb 6 (by decide)
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  simp only [hd] at i j k
  omega
