import OMAReductions.R_opg_decomposing_an_even_tournament_in_directed_paths_R1
import Mathlib

-- Step opg-decomposing-an-even-tournament-in-directed-paths.R1.H2: hypothesis H2 of reduction
-- opg-decomposing-an-even-tournament-in-directed-paths.R1
-- Credit: @nunukim
-- Each list of the partition becomes the path `i ↦ l[i]`; an arc lies on that path iff it is in
-- `l.zip l.tail`, and `L.Nodup` turns the unique list into a unique index.

namespace OMA.OPGH2

open OMA.S_opg_decomposing_an_even_tournament_in_directed_paths

variable {V : Type}

lemma mem_zip_tail (l : List V) (u v : V) :
    (u, v) ∈ l.zip l.tail ↔ ∃ i, ∃ h : i + 1 < l.length, l[i] = u ∧ l[i+1] = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.length_zip, List.length_tail] at hi
    rw [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at h
    exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨i, by rw [List.length_zip, List.length_tail]; omega, ?_⟩
    rw [List.getElem_zip, List.getElem_tail, h1, h2]

def pth (l : List V) (h : 2 ≤ l.length) : Fin (l.length - 1 + 1) → V :=
  fun i => l[i.val]'(by have := i.2; omega)

lemma pth_onPath (l : List V) (h : 2 ≤ l.length) (u v : V) :
    OnPath (pth l h) u v ↔ (u, v) ∈ l.zip l.tail := by
  rw [mem_zip_tail]
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨i.val, by have := i.2; omega, h1, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, h1, h2⟩

lemma pth_path (D : Digraph V) (l : List V) (h : 2 ≤ l.length) (hn : l.Nodup)
    (ha : ∀ p ∈ l.zip l.tail, D.Adj p.1 p.2) : IsDirectedPath D (pth l h) :=
  ⟨by omega, fun _ _ hab => Fin.ext (hn.getElem_inj_iff.1 hab),
    fun i => ha (_, _) ((pth_onPath l h _ _).1 ⟨i, rfl, rfl⟩)⟩

end OMA.OPGH2

open OMA.OPGH2 in
theorem OMA.solution : OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R1.H2 := by
  intro V _ _ D _ L hnd hpath honce hcount
  rw [← hcount]
  refine ⟨fun j => (L[j.1]).length - 1,
    fun j => pth (L[j.1]) (hpath _ (List.getElem_mem j.2)).1,
    fun j => pth_path D _ _ (hpath _ (List.getElem_mem j.2)).2.1
      (hpath _ (List.getElem_mem j.2)).2.2, fun u v huv => ?_⟩
  obtain ⟨l, ⟨hl, hz⟩, huniq⟩ := honce u v huv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
  refine ⟨⟨j, hj⟩, (pth_onPath _ _ _ _).2 hz, fun j' hj' => ?_⟩
  have := huniq (L[j'.1]) ⟨List.getElem_mem j'.2, (pth_onPath _ _ _ _).1 hj'⟩
  exact Fin.ext (hnd.getElem_inj_iff.1 this)
