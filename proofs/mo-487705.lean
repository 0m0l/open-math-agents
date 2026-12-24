import OMAStatements.S_mo_487705
import Mathlib

open OMA.S_mo_487705

theorem OMA.solution : type_of% @OMA.S_mo_487705.main :=
  ⟨fun {_ _ A B f} h _ => Quotient.map (push h) fun _ _ e p hp => e (p ∘ f) ((A.test_iff _).2 fun a ha => (B.test_iff p).1 hp _ (h a ha)), fun _ _ _ => rfl, fun _ => Quotient.ind fun _ => rfl, fun _ _ _ => Quotient.ind fun _ => rfl⟩
