import OMAStatements.S_mo_448771

open OMA.S_mo_448771
open scoped BigOperators

namespace OMA.P_mo_448771

private def weight : Color →+ ℕ where
  toFun x := x.2
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma weight_zero (G : Net) (d : Flow G) (e : Fin G.m) :
    weight (d.val e) = 0 := by
  suffices ∀ (n : ℕ) (e : Fin G.m), (G.source e).val = n → weight (d.val e) = 0 from
    this _ e rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro e he
    have hin (a : Fin G.m) (ha : a ∈ incoming G (G.source e)) :
        weight (d.val a) = 0 := by
      have ht : G.target a = G.source e := (Finset.mem_filter.mp ha).2
      have hlt : (G.source a).val < n := by
        have hforward := G.forward a
        change (G.source a).val < (G.target a).val at hforward
        rwa [ht, he] at hforward
      exact ih _ hlt a rfl
    have hbalance := congrArg weight (d.property (G.source e))
    simp only [map_sum, Finset.sum_eq_zero hin] at hbalance
    have heout : e ∈ outgoing G (G.source e) := by simp [outgoing]
    have hle := Finset.single_le_sum (f := fun a => weight (d.val a))
      (fun _ _ => Nat.zero_le _) heout
    omega

private lemma mapFlow_eraseWeight (G : Net) (d : Flow G) : mapFlow eraseWeight G d = d := by
  apply Subtype.ext
  funext e
  apply Prod.ext
  · rfl
  · exact (weight_zero G d e).symm

private lemma openData_ext {G : Net} {d d' : OpenData G}
    (hl : d.label = d'.label) (hf : d.flag = d'.flag) : d = d' := by
  cases d
  cases d'
  simp_all

private lemma openAction_unit {G H : Net} (f : CauMap G H) :
    f.openAction (unitDiagram G).toOpenData = (unitDiagram H).toOpenData := by
  apply openData_ext
  · funext e
    simp [CauMap.openAction, CauMap.edgeAction, unitDiagram]
  · funext v
    simp [CauMap.openAction, unitDiagram]

end OMA.P_mo_448771

open OMA.P_mo_448771

theorem OMA.solution : type_of% @OMA.S_mo_448771.main := by
  refine ⟨⟨AddMonoidHom.id Color, eraseWeight, ?_, ?_⟩, ?_⟩
  · intro h
    have htest := congrArg (fun f : Color →+ Color => (f (0, 1)).2) h
    change (1 : ℕ) = 0 at htest
    omega
  · intro G
    funext d
    exact (mapFlow_eraseWeight G d).symm
  · refine ⟨fun G _ => (unitDiagram G).toOpenData, ?_, fun _ _ => rfl, ?_⟩
    · intro G H f d
      exact openAction_unit f
    · intro f h
      let e : Fin witness.m := ⟨0, by decide⟩
      have hlabel := congrArg (fun d : OpenData witness => d.label e) h
      change (0 : OpenColor) = ⊤ at hlabel
      exact WithTop.zero_ne_top hlabel
