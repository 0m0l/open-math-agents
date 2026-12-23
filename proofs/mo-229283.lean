import OMAStatements.S_mo_229283

open OMA.S_mo_229283

namespace OMA.P_mo_229283

theorem sat_top {R P : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup P] [Module R P] [Module.Finite R P]
    (x : R) (hx : Prime x) (C : Submodule R P)
    (hC : C ⊔ (Ideal.span {x} • (⊤ : Submodule R P)) = ⊤)
    (hs : ∀ (r : R) (p : P), r ≠ 0 → r • p ∈ C → p ∈ C) : C = ⊤ := by
  have hle : (⊤ : Submodule R (P ⧸ C)) ≤ Ideal.span {x} • (⊤ : Submodule R (P ⧸ C)) := by
    intro q _
    obtain ⟨p, rfl⟩ := C.mkQ_surjective q
    have hp : p ∈ C ⊔ (Ideal.span {x} • (⊤ : Submodule R P)) := by rw [hC]; trivial
    have h1 : C.mkQ p ∈ (C ⊔ (Ideal.span {x} • (⊤ : Submodule R P))).map C.mkQ :=
      Submodule.mem_map_of_mem hp
    rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top,
      Submodule.range_mkQ] at h1
    have h0 : C.map C.mkQ = ⊥ := Submodule.mkQ_map_self C
    rw [h0, bot_sup_eq] at h1
    exact h1
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {x}) (⊤ : Submodule R (P ⧸ C)) (Module.Finite.fg_top) hle
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, zero_sub, neg_mem_iff, Ideal.mem_span_singleton] at hr1
    exact hx.not_isUnit (isUnit_of_dvd_one hr1)
  rw [eq_top_iff]
  intro p _
  apply hs r p hr0
  have := hr (C.mkQ p) trivial
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  exact this

end OMA.P_mo_229283

theorem OMA.solution : type_of% @OMA.S_mo_229283.main := by
  intro R P _ _ _ _ _ _ _ x m u hx hspan
  intro C
  have hC : C ⊔ (Ideal.span {x} • (⊤ : Submodule R P)) = ⊤ := by
    rw [sup_comm, ← Submodule.map_mkQ_eq_top, ← hspan]
    show Submodule.map _ (Submodule.span R (Set.range u)) = _
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have key := OMA.P_mo_229283.sat_top x hx C hC
  refine ⟨⟨fun h r p _ _ => by rw [h]; trivial, key⟩, ⟨?_, ?_⟩⟩
  · intro h
    refine ⟨Empty, 0, ?_⟩
    intro a b _
    have : Subsingleton (P ⧸ C) := by
      rw [h]; infer_instance
    exact Subsingleton.elim a b
  · rintro ⟨ι, f, hf⟩
    apply key
    intro r p hr hrp
    have h1 : r • C.mkQ p = 0 := by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hrp
    have h2 : r • f (C.mkQ p) = 0 := by rw [← map_smul, h1, map_zero]
    rcases smul_eq_zero.mp h2 with h | h
    · exact absurd h hr
    · have h3 : C.mkQ p = 0 := hf (by rw [h, map_zero])
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h3
