import OMAStatements.S_mo_464544
import Mathlib

open OMA.S_mo_464544

theorem OMA.solution : type_of% @OMA.S_mo_464544.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro U mem hC hS a φ hφ
    obtain ⟨b, hb⟩ := hC a φ (fun x hx => (hφ x hx).exists)
    obtain ⟨b', hb'⟩ := hS b (fun y => ∃ x, mem x a ∧ φ x y)
    refine ⟨b', fun y => ?_⟩
    constructor
    · intro hy
      exact ((hb' y).1 hy).2
    · rintro ⟨x, hx, hxy⟩
      refine (hb' y).2 ⟨?_, x, hx, hxy⟩
      obtain ⟨y', hy', hxy'⟩ := hb x hx
      have hyy : y' = y := (hφ x hx).unique hxy' hxy
      rw [← hyy]
      exact hy'
  · intro U mem hR hE a P
    obtain ⟨e, he⟩ := hE
    by_cases hex : ∃ x0, mem x0 a ∧ P x0
    · obtain ⟨x0, hx0a, hx0P⟩ := hex
      have hfun : ∀ x : U, mem x a → ∃! y : U, (P x ∧ y = x) ∨ (¬ P x ∧ y = x0) := by
        intro x hx
        by_cases hPx : P x
        · refine ⟨x, Or.inl ⟨hPx, rfl⟩, ?_⟩
          intro y hy
          rcases hy with ⟨-, hyx⟩ | ⟨hn, -⟩
          · exact hyx
          · exact absurd hPx hn
        · refine ⟨x0, Or.inr ⟨hPx, rfl⟩, ?_⟩
          intro y hy
          rcases hy with ⟨hp, -⟩ | ⟨-, hyx⟩
          · exact absurd hp hPx
          · exact hyx
      obtain ⟨b, hb⟩ := hR a (fun x y => (P x ∧ y = x) ∨ (¬ P x ∧ y = x0)) hfun
      refine ⟨b, fun y => ?_⟩
      constructor
      · intro hy
        obtain ⟨x, hx, hxy⟩ := (hb y).1 hy
        rcases hxy with ⟨hPx, hyx⟩ | ⟨-, hyx⟩
        · rw [hyx]
          exact ⟨hx, hPx⟩
        · rw [hyx]
          exact ⟨hx0a, hx0P⟩
      · rintro ⟨hy, hPy⟩
        exact (hb y).2 ⟨y, hy, Or.inl ⟨hPy, rfl⟩⟩
    · refine ⟨e, fun x => ?_⟩
      constructor
      · intro hx
        exact absurd hx (he x)
      · rintro ⟨hx, hPx⟩
        exact absurd ⟨x, hx, hPx⟩ hex
  · refine ⟨Bool, fun _ y => y = true, ⟨false, fun x hx => Bool.false_ne_true hx⟩, ?_, ?_, ?_⟩
    · intro a φ hφ
      refine ⟨true, fun x hx => ?_⟩
      obtain ⟨y, hy⟩ := hφ x hx
      exact ⟨y, rfl, hy⟩
    · intro hS
      obtain ⟨b, hb⟩ := hS true (fun x => x = true)
      have h1 : b = true := (hb true).2 ⟨rfl, rfl⟩
      have h2 := ((hb false).1 h1).2
      exact Bool.false_ne_true h2
    · intro hR
      obtain ⟨b, hb⟩ := hR true (fun _ y => y = true) (fun x _ => ⟨true, rfl, fun y hy => hy⟩)
      have h1 : b = true := (hb true).2 ⟨true, rfl, rfl⟩
      obtain ⟨x, -, h2⟩ := (hb false).1 h1
      exact Bool.false_ne_true h2
