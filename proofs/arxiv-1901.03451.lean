import OMAStatements.S_arxiv_1901_03451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main := by
  intro edge hd hp hin hI hO
  have h2 := hin 2
  have h3 := hin 3
  have h6 := hin 6
  simp only [Fin.sum_univ_seven] at h2 h3 h6
  have a1 := hI 1 (by decide)
  have a4 := hI 4 (by decide)
  have a5 := hI 5 (by decide)
  have b2 := hO 2 (by decide)
  have b3 := hO 3 (by decide)
  have b6 := hO 6 (by decide)
  have p23 := hp 2 3 (by decide)
  have p26 := hp 2 6 (by decide)
  have p36 := hp 3 6 (by decide)
  have d2 := hd 2
  have d3 := hd 3
  have d6 := hd 6
  simp only [Finset.sum_insert (show (1 : Fin 7) ∉ ({4, 5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (4 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (2 : Fin 7) ∉ ({3, 6} : Finset (Fin 7)) by decide),
    Finset.sum_insert (show (3 : Fin 7) ∉ ({6} : Finset (Fin 7)) by decide),
    Finset.sum_singleton]
  omega
