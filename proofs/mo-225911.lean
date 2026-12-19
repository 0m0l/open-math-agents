import OMAStatements.S_mo_225911
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Lattice

open OMA.S_mo_225911

private lemma indep_prod {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Finset V) (T : Finset W) (hS : IsIndepSet G S) (hT : IsIndepSet H T) :
    IsIndepSet (strongProd G H) (S ×ˢ T) := by
  intro p hp q hq hadj
  rw [Finset.mem_product] at hp hq
  rcases hadj with ⟨hne, h1, h2⟩
  rcases h1 with he1 | ha1
  · rcases h2 with he2 | ha2
    · exact hne (Prod.ext he1 he2)
    · exact hT p.2 hp.2 q.2 hq.2 ha2
  · exact hS p.1 hp.1 q.1 hq.1 ha1

private lemma indepSet_bddAbove {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : Finset V, IsIndepSet G S ∧ S.card = k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨S, _, rfl⟩
  exact Finset.card_le_univ S

private lemma indepSet_nonempty {V : Type} (G : SimpleGraph V) :
    {k : ℕ | ∃ S : Finset V, IsIndepSet G S ∧ S.card = k}.Nonempty :=
  ⟨0, ∅, fun _ h => absurd h (Finset.notMem_empty _), Finset.card_empty⟩

theorem OMA.solution : type_of% @OMA.S_mo_225911.main := by
  intro V W _ _ G H
  refine ⟨fun S T hS hT => ⟨indep_prod G H S T hS hT, Finset.card_product S T⟩, ?_⟩
  obtain ⟨S, hS, hSc⟩ := Nat.sSup_mem (indepSet_nonempty G) (indepSet_bddAbove G)
  obtain ⟨T, hT, hTc⟩ := Nat.sSup_mem (indepSet_nonempty H) (indepSet_bddAbove H)
  change S.card = indepNum G at hSc
  change T.card = indepNum H at hTc
  rw [← hSc, ← hTc, ← Finset.card_product]
  exact le_csSup (indepSet_bddAbove (strongProd G H))
    ⟨S ×ˢ T, indep_prod G H S T hS hT, rfl⟩
