import OMAStatements.S_mo_160791
import Mathlib

namespace OMA.P_mo_160791

open OMA.S_mo_160791

private theorem mem_tableaux {cells : Finset Cell} {t : List Cell} :
    t ∈ tableaux cells ↔ t.Nodup ∧ t.toFinset = cells ∧
      t.Pairwise (fun a b ↦ ¬ a ≤ b) := by
  simp only [tableaux, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hperm, horder⟩
    exact ⟨hperm.nodup_iff.mpr (Finset.nodup_toList cells),
      (List.toFinset_eq_of_perm _ _ hperm).trans (Finset.toList_toFinset cells), horder⟩
  · rintro ⟨hnodup, hset, horder⟩
    refine ⟨List.perm_of_nodup_nodup_toFinset_eq hnodup (Finset.nodup_toList cells) ?_,
      horder⟩
    simpa using hset

private theorem cons_mem_tableaux {cells : Finset Cell} {d : Cell} {t : List Cell} :
    d :: t ∈ tableaux cells ↔ d ∈ corners cells ∧ t ∈ tableaux (cells.erase d) := by
  simp only [mem_tableaux, corners, Finset.mem_filter, List.nodup_cons, List.toFinset_cons,
    List.pairwise_cons]
  constructor
  · rintro ⟨⟨hd, hnodup⟩, hset, hmax, horder⟩
    have hd' : d ∉ t.toFinset := fun h ↦ hd (List.mem_toFinset.mp h)
    refine ⟨⟨hset ▸ Finset.mem_insert_self d t.toFinset, ?_⟩,
      hnodup, ?_, horder⟩
    · intro e he hde
      rw [← hset, Finset.mem_insert] at he
      exact he.resolve_right fun h ↦ hmax e (List.mem_toFinset.mp h) hde
    · rw [← hset, Finset.erase_insert hd']
  · rintro ⟨⟨hd, hmax⟩, hnodup, hset, horder⟩
    refine ⟨⟨?_, hnodup⟩, ?_, ?_, horder⟩
    · intro h
      have he := List.mem_toFinset.mpr h
      rw [hset] at he
      exact Finset.notMem_erase d cells he
    · rw [hset, Finset.insert_erase hd]
    · intro e he hde
      have he' := List.mem_toFinset.mpr he
      rw [hset, Finset.mem_erase] at he'
      exact he'.1 (hmax e he'.2 hde)

private theorem index_erase {cells : Finset Cell} {d : Cell} {k : ℕ}
    (hd : d ∈ corners cells) (hk : k < cells.card) :
    cells.card - k = (cells.erase d).card - k + 1 := by
  have hd' : d ∈ cells := (Finset.mem_filter.mp hd).1
  rw [Finset.card_erase_of_mem hd']
  omega

private theorem cons_mem_withEntry {cells : Finset Cell} {d c : Cell} {k : ℕ} {t : List Cell}
    (hd : d ∈ corners cells) (hk : k < cells.card) :
    d :: t ∈ withEntry cells c k ↔ t ∈ withEntry (cells.erase d) c k := by
  simp only [withEntry, Finset.mem_filter, cons_mem_tableaux, hd, true_and,
    index_erase hd hk, List.getElem?_cons_succ]

private theorem card_withEntry_last {cells : Finset Cell} {c : Cell}
    (hc : c ∈ corners cells) :
    (withEntry cells c cells.card).card = (tableaux (cells.erase c)).card := by
  symm
  refine Finset.card_bij (fun t _ ↦ c :: t) ?_ ?_ ?_
  · intro t ht
    simp [withEntry, cons_mem_tableaux, hc, ht]
  · intro t₁ _ t₂ _ heq
    exact (List.cons.inj heq).2
  · intro t ht
    cases t with
    | nil => simp [withEntry] at ht
    | cons d tail =>
      have h := Finset.mem_filter.mp ht
      have hdc : d = c := by simpa using h.2
      subst d
      exact ⟨tail, (cons_mem_tableaux.mp h.1).2, rfl⟩

private theorem card_withEntry_lt {cells : Finset Cell} {c : Cell} {k : ℕ}
    (hk : k < cells.card) :
    (withEntry cells c k).card =
      ∑ d ∈ (corners cells).erase c, (withEntry (cells.erase d) c k).card := by
  let head : List Cell → Cell := fun t ↦ t.headD (0, 0)
  have hmap : (withEntry cells c k : Set (List Cell)).MapsTo head ((corners cells).erase c) := by
    intro t ht
    change t ∈ withEntry cells c k at ht
    cases t with
    | nil => simp [withEntry] at ht
    | cons d tail =>
      have ⟨hd, hdTail⟩ := cons_mem_tableaux.mp (Finset.mem_filter.mp ht).1
      have hcEntry := (Finset.mem_filter.mp ((cons_mem_withEntry hd hk).mp ht)).2
      have hcm : c ∈ tail := List.mem_of_getElem? hcEntry
      have hset := (mem_tableaux.mp hdTail).2.1
      have hmem : c ∈ cells.erase d := by
        rw [← hset]
        exact List.mem_toFinset.mpr hcm
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmem).1.symm, hd⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd' : d ∈ corners cells := (Finset.mem_erase.mp hd).2
  symm
  refine Finset.card_bij (fun t _ ↦ d :: t) ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_filter.mpr ⟨(cons_mem_withEntry hd' hk).mpr ht, rfl⟩
  · intro t₁ _ t₂ _ heq
    exact (List.cons.inj heq).2
  · intro t ht
    have ⟨hentry, hhead⟩ := Finset.mem_filter.mp ht
    cases t with
    | nil => simp [withEntry] at hentry
    | cons e tail =>
      change e = d at hhead
      subst e
      exact ⟨tail, (cons_mem_withEntry hd' hk).mp hentry, rfl⟩

end OMA.P_mo_160791

open OMA.S_mo_160791 OMA.P_mo_160791

theorem OMA.solution : type_of% @OMA.S_mo_160791.main := by
  intro shape c hc k _ hkn
  by_cases h : k = shape.cells.card
  · subst k
    simpa using card_withEntry_last hc
  · rw [if_neg h]
    exact card_withEntry_lt (lt_of_le_of_ne hkn h)
