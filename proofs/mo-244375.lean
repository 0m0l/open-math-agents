import OMAStatements.S_mo_244375
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory OMA.S_mo_244375

theorem OMA.solution : type_of% @OMA.S_mo_244375.main := by
  constructor
  · intro C _ _ _ F _ _ _ _
    haveI : FinitaryExtensive FintypeCat :=
      finitaryExtensive_of_preserves_and_reflects_isomorphism FintypeCat.incl
    exact finitaryExtensive_of_preserves_and_reflects_isomorphism F
  · let G := Multiplicative (ZMod 2)
    refine ⟨Action FintypeCat.{0} G, inferInstance, inferInstance, inferInstance,
      Action.forget FintypeCat G, inferInstance, inferInstance, inferInstance,
      Action.FintypeCat.ofMulAction G (FintypeCat.of G), ?_, ?_, ?_⟩
    · intro X
      obtain ⟨ι, f, g, hl, hc, hf⟩ := has_decomp_connected_components X
      exact ⟨ι, hf, f, g, ⟨hl⟩, hc⟩
    · exact FintypeCat.Action.isConnected_of_transitive G (FintypeCat.of G)
    · show 1 < Nat.card G
      simp [G, Nat.card_eq_fintype_card]
