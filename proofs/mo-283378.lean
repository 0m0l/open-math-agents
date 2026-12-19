import OMAStatements.S_mo_283378
open FirstOrder FirstOrder.Language

-- Patterns are Prop-valued (Fin k -> Prop is Finite), so no Bool or decide bookkeeping is needed;
-- the formula for a set A of patterns is the iSup over A of the matching iInf of g i or its negation.
theorem OMA.solution : type_of% @OMA.S_mo_283378.main := by
  classical
  refine fun L T => ⟨fun h n => (h n).imp fun s => .imp fun f hf M _ _ _ _ x y hxy p =>
    let ⟨i, hi⟩ := hf M p; (hi x).symm.trans ((hxy i).trans (hi y)), fun h n => ?_⟩
  obtain ⟨k, g, hg⟩ := h n
  have e := Finite.equivFin ((Fin k → Prop) → Prop)
  let F (A : (Fin k → Prop) → Prop) := Formula.iSup fun b : {b // A b} => Formula.iInf fun i => if b.1 i then g i else (g i).not
  refine ⟨_, fun j => F (e.symm j), fun M _ _ _ _ p => ⟨e fun b => ∃ y : Fin n → M, p.Realize y ∧ ∀ i, (g i).Realize y ↔ b i, fun x => ?_⟩⟩
  have (b : Fin k → Prop) (y : Fin n → M) : (∀ i, (if b i then g i else (g i).not).Realize y) ↔ ∀ i, ((g i).Realize y ↔ b i) :=
    forall_congr' fun i => by by_cases b i <;> simp [*]
  simp [F, this]
  exact ⟨fun ⟨b, ⟨y, hy, h1⟩, h2⟩ => (hg M y x (fun i => (h1 i).trans (h2 i).symm) p).1 hy, fun hx => ⟨_, ⟨x, hx, fun _ => Iff.rfl⟩, fun _ => Iff.rfl⟩⟩
