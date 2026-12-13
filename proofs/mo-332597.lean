import OMAStatements.S_mo_332597
-- Mathlib equivalences give the adjunction, Bijective.prodMap gives preservation, and naturality at Unit
-- forces e Bool Bool Prod.fst = e Bool Bool Prod.snd, contradicting injectivity.
theorem OMA.solution : type_of% @OMA.S_mo_332597.main :=
  ⟨⟨fun _ _ => (Equiv.sumArrowEquivProdArrow ..).trans (Equiv.arrowProdEquivProdArrow ..).symm, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ hf => hf.prodMap hf, fun ⟨_, e, hn⟩ => nomatch congrFun ((e Bool Bool).injective (funext fun b => congrFun ((hn Unit _ _ (fun _ => b) Prod.fst).symm.trans (hn Unit _ _ (fun _ => b) Prod.snd)) ())) (false, true)⟩
