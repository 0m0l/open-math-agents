import OMAStatements.S_mo_143629
import Mathlib
-- Credit: @pankajarm

namespace OMA.X214w4C

def Pr (w : List Bool) : Prop :=
  Even w.length ∧ ∀ (k : ℕ) (h : 2 * k + 1 < w.length), w[2 * k + 1] = false

lemma pr_nil : Pr [] := by
  refine ⟨by simp, ?_⟩
  intro k h; simp at h

lemma pr_single (a : Bool) : ¬ Pr [a] := by
  rintro ⟨h, -⟩; simp at h

lemma pr_cons2 (a b : Bool) (t : List Bool) : Pr (a :: b :: t) ↔ b = false ∧ Pr t := by
  unfold Pr
  constructor
  · rintro ⟨he, hk⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using hk 0 (by simp)
    · simp only [List.length_cons] at he
      rw [show t.length + 1 + 1 = t.length + 2 by ring] at he
      exact (Nat.even_add.mp he).mpr even_two
    · intro k h
      have := hk (k + 1) (by simp; omega)
      simpa [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring] using this
  · rintro ⟨hb, he, hk⟩
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons]
      rw [show t.length + 1 + 1 = t.length + 2 by ring]
      exact Nat.even_add.mpr (iff_of_true he even_two)
    · intro k h
      rcases k with _ | k
      · simpa using hb
      · have := hk k (by simp at h; omega)
        simpa [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring] using this

lemma pr_flatten (L : List (List Bool)) (hL : ∀ y ∈ L, y ∈ OMA.S_mo_143629.baseLang) :
    Pr L.flatten := by
  induction L with
  | nil => simpa using pr_nil
  | cons y L ih =>
    have hy := hL y (by simp)
    have ih' := ih (fun z hz => hL z (by simp [hz]))
    simp only [OMA.S_mo_143629.baseLang] at hy
    rw [List.flatten_cons]
    rcases hy with rfl | rfl
    · exact (pr_cons2 _ _ _).mpr ⟨rfl, ih'⟩
    · exact (pr_cons2 _ _ _).mpr ⟨rfl, ih'⟩

lemma flatten_of_pr : ∀ w : List Bool, Pr w →
    ∃ L : List (List Bool), w = L.flatten ∧ ∀ y ∈ L, y ∈ OMA.S_mo_143629.baseLang
  | [], _ => ⟨[], by simp, by simp⟩
  | [a], h => absurd h (pr_single a)
  | a :: b :: t, h => by
    obtain ⟨hb, ht⟩ := (pr_cons2 a b t).mp h
    obtain ⟨L, hL, hy⟩ := flatten_of_pr t ht
    refine ⟨[a, b] :: L, by simp [hL], ?_⟩
    intro y hy'
    simp only [List.mem_cons] at hy'
    rcases hy' with rfl | hy'
    · subst hb
      cases a
      · show [false, false] ∈ ({[true, false], [false, false]} : Set (List Bool))
        simp
      · show [true, false] ∈ ({[true, false], [false, false]} : Set (List Bool))
        simp
    · exact hy y hy'

end OMA.X214w4C

open OMA.X214w4C in
theorem OMA.solution : type_of% @OMA.S_mo_143629.main := by
  intro w
  show w ∈ KStar.kstar OMA.S_mo_143629.baseLang ↔ Pr w
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    exact pr_flatten L hL
  · intro h
    exact flatten_of_pr w h
