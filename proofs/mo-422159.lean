import OMAStatements.S_mo_422159
open Filter FirstOrder.Language.Ultraproduct
-- Term-mode ultraproduct of the countermodels along an ultrafilter refining atTop; Los via sentence_realize.
theorem OMA.solution : type_of% @OMA.S_mo_422159.main := fun L T φ H => by
  push Not at H
  choose M n str h k using H
  exact ⟨M, n, str, .of atTop, ⟨fun a ha => (sentence_realize _).2 (Ultrafilter.of_le _
    ((eventually_ge_atTop {⟨a, ha⟩}).mono fun s hs => h s ⟨a, ha⟩ (hs (by simp))))⟩,
    by simp [sentence_realize, k, NeBot.ne']⟩
