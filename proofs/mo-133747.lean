import OMAStatements.S_mo_133747
import Mathlib

namespace W200C
open OMA.S_mo_133747

def key {n : ℕ} (region : Cell n → Fin n) : Fin 4 → Entry n → Fin n × Fin n :=
  ![fun e => e.1, fun e => (e.1.1, e.2), fun e => (e.1.2, e.2), fun e => (region e.1, e.2)]

def Mat {n : ℕ} (region : Cell n → Fin n) (allowed : Set (Entry n)) (j : Fin 4) :
    Matroid (Entry n) :=
  ((Matroid.freeOn Set.univ).comap (key region j)).restrict allowed

lemma indep_iff {n : ℕ} (region : Cell n → Fin n) (allowed : Set (Entry n)) (j : Fin 4)
    (I : Set (Entry n)) :
    (Mat region allowed j).Indep I ↔ Set.InjOn (key region j) I ∧ I ⊆ allowed := by
  simp [Mat]

end W200C

open W200C in
theorem OMA.solution : type_of% @OMA.S_mo_133747.main := by
  intro n _ region allowed
  refine ⟨Mat region allowed, fun j => Matroid.restrict_ground_eq, fun I => ?_⟩
  simp only [indep_iff]
  constructor
  · rintro ⟨hs, hi⟩
    have hx : ∀ c : OMA.S_mo_133747.Cell n, ∃ x ∈ I, x.1 = c := fun c => hs (Set.mem_univ c)
    choose x hxI hx1 using hx
    set g : OMA.S_mo_133747.Cell n → Fin n := fun c => (x c).2 with hg
    have hxc : ∀ c, x c = (c, g c) := fun c => Prod.ext (hx1 c) rfl
    have hmem : ∀ y ∈ I, y = x y.1 := fun y hy => (hi 0).1 hy (hxI y.1) (by
      simp [key, hx1])
    have hinj : ∀ j : Fin 4, ∀ c d, key region j (x c) = key region j (x d) → c = d :=
      fun j c d h => by
        have := (hi j).1 (hxI c) (hxI d) h
        rw [← hx1 c, ← hx1 d, this]
    refine ⟨g, ⟨fun c => (hi 0).2 (hxc c ▸ hxI c), ?_, ?_, ?_⟩, ?_⟩
    · intro c d h
      exact hinj 1 c d (by simpa [key, hxc] using h)
    · intro c d h
      exact hinj 2 c d (by simpa [key, hxc] using h)
    · intro c d h
      exact hinj 3 c d (by simpa [key, hxc] using h)
    · ext y
      constructor
      · intro hy
        exact ⟨y.1, by show (y.1, g y.1) = y; rw [← hxc, ← hmem y hy]⟩
      · rintro ⟨c, rfl⟩
        show (c, g c) ∈ I; rw [← hxc]; exact hxI c
  · rintro ⟨g, ⟨ha, h1, h2, h3⟩, rfl⟩
    refine ⟨fun c _ => ⟨(c, g c), ⟨c, rfl⟩, rfl⟩, fun j => ⟨?_, ?_⟩⟩
    · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ h
      fin_cases j
      · simp [key] at h; rw [h]
      · have hcd : c = d := h1 (by simpa [key] using h)
        rw [hcd]
      · have hcd : c = d := h2 (by simpa [key] using h)
        rw [hcd]
      · have hcd : c = d := h3 (by simpa [key] using h)
        rw [hcd]
    · rintro _ ⟨c, rfl⟩
      exact ha c
