import OMAStatements.S_mo_464794
open OMA.S_mo_464794

-- One-point hom-sets on the large index type (X : Type) × X; the end is evaluation at a base point,
-- and the presheaf flagging no image vertex of its own index diagonalises against map.
abbrev C : Base ((X : Type) × X) := ⟨fun _ _ => 1, Eq, fun _ => 0, fun _ _ => 0, by omega, by omega, by omega, Eq.refl, Eq.trans⟩

theorem OMA.solution : type_of% @OMA.S_mo_464794.main :=
  ⟨_, C, fun F G => ⟨Fin (F.1 ⟨_, ()⟩) → Fin (G.1 ⟨_, ()⟩), inferInstance, ∀ a, F.2 a → G.2 a,
    ⟨fun a h x => G.3 0 (h (F.3 0 x)), fun a b f h x => by simp only [← F.5, ← G.5]⟩,
    fun T w => ⟨w.1 _, fun a t x => (w.2 a _ 0 t _).symm.trans (congrArg _ ((F.5 _ _ x).symm.trans (F.4 a x))),
      fun k hk => funext₂ fun t x => by simpa [F.4, G.4] using hk _ t x⟩, fun _ => forall_comm⟩,
   fun B D m => ⟨⟨fun _ => 1, fun a => ∀ g : Psh D, a = ⟨_, g⟩ → ¬ (m g).2 a, fun _ => id, by omega, by omega, (· ▸ id)⟩, fun g h => by simpa using h ⟨_, g⟩⟩⟩
