import OMAStatements.S_mo_439336
import Mathlib

namespace MO439336
open OMA.S_mo_439336

lemma fin_hom {W V : Type} [Finite W] [Finite V] (F : SimpleGraph W) (G : SimpleGraph V) :
    Finite (F →g G) :=
  Finite.of_injective (fun f : F →g G => (f : W → V)) DFunLike.coe_injective

theorem final : ∀ (V V' : Type) [Fintype V] [Fintype V'] (G : SimpleGraph V)
    (H : SimpleGraph V'),
    ((∃ f : G →g H, Function.Injective f) → HomLE G H) ∧ (HomLE G H → Nonempty (G →g H)) ∧
    (∃ (G : SimpleGraph (Fin 2)) (H : SimpleGraph (Fin 1)), Nonempty (G →g H) ∧ ¬ HomLE G H) := by
  intro V V' _ _ G H
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩ W _ F
    have := fin_hom F H
    apply Nat.card_le_card_of_injective (fun g : F →g G => f.comp g)
    intro g g' h
    ext w
    exact hf (congrArg (fun k : F →g H => k w) h)
  · intro h
    have := h V G
    have := fin_hom G H
    have hpos : 0 < Nat.card (G →g G) := by
      have := fin_hom G G
      exact Nat.card_pos_iff.2 ⟨⟨SimpleGraph.Hom.id⟩, this⟩
    have : 0 < Nat.card (G →g H) := lt_of_lt_of_le hpos (h V G)
    exact (Nat.card_pos_iff.1 this).1
  · refine ⟨⊥, ⊥, ⟨⟨fun _ => 0, fun h => by simp at h⟩⟩, fun h => ?_⟩
    have h1 := h (Fin 1) ⊥
    have e1 : Nat.card ((⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 2))) = 2 := by
      rw [Nat.card_congr (Equiv.mk (fun f : (⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 2)) => f 0)
        (fun v => ⟨fun _ => v, fun h => by simp at h⟩) (fun f => by ext x; fin_cases x; rfl)
        (fun v => rfl))]
      simp
    have e2 : Nat.card ((⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 1))) = 1 := by
      rw [Nat.card_congr (Equiv.mk (fun f : (⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 1)) => f 0)
        (fun v => ⟨fun _ => v, fun h => by simp at h⟩) (fun f => by ext x; fin_cases x; rfl)
        (fun v => rfl))]
      simp
    omega

end MO439336

theorem OMA.solution : type_of% @OMA.S_mo_439336.main := MO439336.final
