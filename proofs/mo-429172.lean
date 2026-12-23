import OMAStatements.S_mo_429172
open OMA.S_mo_429172 Set

-- Translating all points by t is continuous, preserves fm n (map_mem_closure) and the stratum,
-- so the singleton would pull back to the open set {0} in ℝ.
theorem OMA.solution : type_of% @OMA.S_mo_429172.main := fun n hn => ⟨⟨_, Nat.cast_injective.comp Fin.val_injective⟩, fun p hp ho => by
  have := NeZero.of_pos hn
  let f t : stratum p := ⟨_, map_mem_closure (f := fun q : Pos n × Screen n => ((q.1 · + t), q.2)) (by fun_prop) hp (mapsTo_image_iff.2 fun y hy => ⟨(y · + t), (add_left_injective t).comp hy, by simp [screen]⟩), by simp, rfl, by simp⟩
  exact not_isOpen_singleton (0 : ℝ) (by convert ho.preimage (f := f) (by fun_prop); ext; simp [f, Subtype.ext_iff, funext_iff, Prod.ext_iff])⟩
