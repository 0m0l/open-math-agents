import OMAStatements.S_mo_313441
import Mathlib

universe u
open OMA.S_mo_313441

private def T : ℕ → Type u → Type u
  | 0, _ => PUnit
  | n+1, X => T n X → X

private def act : ∀ n {X Y : Type u}, (X ≃ Y) → (T n X ≃ T n Y)
  | 0, _, _, _ => Equiv.refl _
  | n+1, _, _, e => (act n e).arrowCongr e

theorem OMA.solution : type_of% @OMA.S_mo_313441.main := by
  refine ⟨⟨T, act, fun n X => by induction n <;> simp [act, *]; rfl, fun n {_ _ _} e d => by induction n <;> simp [act, *, Equiv.arrowCongr_trans] <;> rfl, fun X S => ⟨fun _ => ⟨⟩, trivial, fun _ _ => funext fun _ => rfl⟩, fun _ _ p => p.1 p.2, fun n X S f => ⟨fun s a => f (s, a), fun _ _ => rfl, fun g hg => funext fun s => funext fun a => hg s a⟩, fun n X Y e b a => congrArg (e ∘ b) ((act n e).symm_apply_apply a), fun n X => by induction n <;> simp [T, tower, *]⟩⟩
