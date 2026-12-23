import OMAStatements.S_mo_314357
import Mathlib
open OMA.S_mo_314357

theorem OMA.solution : type_of% @OMA.S_mo_314357.main := by
  intro B X V _ _ _ _ _ _ h a ha o w hw
  let f : C(X,X) := ⟨a o, (a o).continuous⟩
  let g : C(X,X) := ⟨(a o).symm, (a o).symm.continuous⟩
  have fg : f.comp g = .id X := by ext x; simp [f,g]
  have gf : g.comp f = .id X := by ext x; simp [f,g]
  refine ⟨.ofLinear (h.act f) (h.act g) (by rw [← h.comp, gf, h.ident]) (by rw [← h.comp, fg, h.ident]), rfl, fun t => ?_, fun hi => ?_⟩
  · let p := PathConnectedSpace.somePath t o
    have hh : ContinuousMap.Homotopic ⟨a t, (a t).continuous⟩ f :=
      ⟨{ toFun := fun q => a (p q.1) q.2, continuous_toFun := ha.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd), map_zero_left := fun x => by simp [p], map_one_left := fun x => by simp [p,f] }⟩
    rw [h.hom _ _ hh, Submodule.map_span, Set.image_singleton]
    rfl
  · apply LinearEquiv.toLinearMap_injective
    change h.act ⟨a o, (a o).continuous⟩ = LinearMap.id
    rw [hi]; exact h.ident
