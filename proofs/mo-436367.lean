import OMAStatements.S_mo_436367
/-!
Source: https://mathoverflow.net/questions/436367
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Conditional diagonal criterion for the union of transitive enumerable subclasses. Assume a constructible diagonal set coding those indices of transitive inner domains which omit their own numeral, and closure under taking predecessor sets and strict extendibility of each such domain. The diagonal set escapes the union, which itself cannot be enumerable. The two closure/coding hypotheses are explicit and are not derived for E-recursion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_436367.main := by
  intro V r L D num d tr good U hd diag pred grow
  have out : d ∉ U := by
    rintro ⟨n,hn,hm⟩
    obtain ⟨k,hk,he⟩ := pred n d hn hm
    have e := (he (num k)).trans (diag k)
    have h : num k ∉ D k := fun a => (e.mp a).2 a
    exact h (e.mpr ⟨hk,h⟩)
  have sub : U ⊆ L := by
    rintro x ⟨n,hn,hx⟩
    exact hn.1 hx
  refine ⟨out,⟨sub,fun h => out (h hd)⟩,?_⟩
  intro n eq
  have gn : good n := by
    change D n ⊆ L ∧ tr (D n)
    rw [← eq]
    refine ⟨sub,?_⟩
    rintro x ⟨k,hk,hx⟩ y hy
    exact ⟨k,hk,hk.2 x hx y hy⟩
  obtain ⟨x,_,hx,k,hk,hm⟩ := grow n gn
  apply hx
  rw [← eq]
  exact ⟨k,hk,hm⟩
