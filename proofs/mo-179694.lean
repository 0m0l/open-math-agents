import OMAStatements.S_mo_179694
import Mathlib

/-!
Proof: compose with the inclusion of a submodule; for a quotient `M ⧸ N` with `f : M ↪ F`, the
induced map `M ⧸ N → F ⧸ f(N)` is injective and `F ⧸ f(N)` is finitely generated; for a direct
sum take the product map into `F × F'`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_179694.main := by
  intro A _ M M' _ _ _ _ hM
  obtain ⟨F, _, _, hF, f, hf⟩ := hM
  refine ⟨fun N => ⟨⟨F, _, _, hF, f.comp N.subtype, hf.comp N.injective_subtype⟩, ?_⟩, ?_⟩
  · refine ⟨F ⧸ N.map f, inferInstance, inferInstance, inferInstance,
      N.mapQ (N.map f) f (Submodule.le_comap_map f N), ?_⟩
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.comap_map_eq_of_injective hf,
      Submodule.mkQ_map_self]
  · rintro ⟨F', _, _, hF', f', hf'⟩
    exact ⟨F × F', inferInstance, inferInstance, inferInstance, f.prodMap f',
      Function.Injective.prodMap hf hf'⟩
