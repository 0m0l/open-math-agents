import OMAStatements.S_mo_249090
/- Source: https://mathoverflow.net/questions/249090
Credit: @Kay0k1
Squaring cover: any two continuous lifts on a connected space differ by a global sign. Taking the reference lift to be the punctured plane inclusion classifies its deck maps. No general realization theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_249090.main := by
  intro X _ _ f g hf hc hn hs
  have h : ∀ z, f z = g z ∨ f z = -g z := fun z => sq_eq_sq_iff_eq_or_eq_neg.mp (hs z)
  have cl : IsClopen {z | f z = g z} := by
    refine ⟨isClosed_eq hf hc, ?_⟩
    rw [← isClosed_compl_iff]
    have e : {z | f z = g z}ᶜ = {z | f z = -g z} := by
      ext z
      change (¬ f z = g z) ↔ f z = -g z
      refine ⟨(h z).resolve_left, fun a b => ?_⟩
      exact hn z (by linear_combination (a - b) / 2)
    rw [e]
    exact isClosed_eq hf hc.neg
  rcases isClopen_iff.mp cl with e | e
  · right
    intro z
    apply (h z).resolve_left
    intro hz
    have hm : z ∈ {w | f w = g w} := hz
    rw [e] at hm
    exact hm
  left
  intro z
  change z ∈ {w | f w = g w}
  rw [e]
  exact Set.mem_univ z
