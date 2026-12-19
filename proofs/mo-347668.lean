import OMAStatements.S_mo_347668
import Mathlib

namespace OMA.MO347668

open OMA.S_mo_347668

open OMA.S_mo_347668

theorem main' : 
    (∀ (V M : Type) [AddCommGroup V] [Module ℝ V],
      Nonempty ((M → Module.Dual ℝ V) ≃ (V →ₗ[ℝ] (M → ℝ)))) ∧
    (∀ (u v q p δq δp : Fin 3 → ℝ),
      angMomComoment v (q + δq, p + δp) - angMomComoment v (q, p) =
        dot (angMomGradQ v (q, p)) δq + dot (angMomGradP v (q, p)) δp +
        dot v (cross δq δp) ∧
      (angMomGradP v (q, p) = cross v q ∧ -(angMomGradQ v (q, p)) = cross v p) ∧
      poissonBracket (angMomGradQ u (q, p)) (angMomGradP u (q, p))
        (angMomGradQ v (q, p)) (angMomGradP v (q, p)) =
        angMomComoment (cross u v) (q, p))
    := by
  have hd : ∀ a b : Fin 3 → ℝ, dot a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun _ _ => rfl
  have hc0 : ∀ a b : Fin 3 → ℝ, cross a b 0 = a 1 * b 2 - a 2 * b 1 := fun _ _ => rfl
  have hc1 : ∀ a b : Fin 3 → ℝ, cross a b 1 = a 2 * b 0 - a 0 * b 2 := fun _ _ => rfl
  have hc2 : ∀ a b : Fin 3 → ℝ, cross a b 2 = a 0 * b 1 - a 1 * b 0 := fun _ _ => rfl
  refine ⟨fun V M _ _ => ⟨⟨fun f => ⟨⟨fun v m => f m v, fun x y => funext fun m => map_add (f m) x y⟩,
      fun c x => funext fun m => map_smul (f m) c x⟩,
    fun g m => ⟨⟨fun v => g v m, fun x y => congrFun (map_add g x y) m⟩,
      fun c x => congrFun (map_smul g c x) m⟩, fun f => rfl, fun g => rfl⟩⟩, ?_⟩
  intro u v q p δq δp
  refine ⟨?_, ⟨rfl, ?_⟩, ?_⟩
  · unfold angMomComoment angMomGradQ angMomGradP
    simp only [hd, hc0, hc1, hc2, Pi.add_apply]
    ring
  · funext i
    fin_cases i <;> simp [angMomGradQ, cross] <;> ring
  · unfold poissonBracket angMomComoment angMomGradQ angMomGradP
    simp only [hd, hc0, hc1, hc2]
    ring

end OMA.MO347668

theorem OMA.solution : type_of% @OMA.S_mo_347668.main := by
  exact OMA.MO347668.main'
