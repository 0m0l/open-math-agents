import FormalConjectures.ErdosProblems.«934»

/-! Refines the incumbent proof on Left to Solve (first solve: @luciusacarr;
latest reduction by @gauss1033). Use the vertex-set complement to bound
the degree of the star directly. Source: https://arxiv.org/abs/2103.11898. -/

open SimpleGraph Set

theorem OMA.solution : type_of% @Erdos934.erdos_934.variants.h_one := by
  classical
  intro d hd
  refine IsLeast.csInf_eq ⟨fun n G hG hE => ?_, fun m hm => ?_⟩
  · by_contra hf
    have H u v w x (_ : G.Adj u v) (_ : G.Adj w x) : u = w ∨ u = x ∨ v = w ∨ v = x := by
      by_contra
      exact hf ⟨u, v, w, x, ‹_›, ‹_›, by simp [Order.one_le_iff_ne_zero]; grind⟩
    have S u v (_ : G.Adj u v) : ∃ w, G.Adj v w ∧ w ≠ u := by
      by_contra!
      have := ncard_le_ncard (s := G.edgeSet) (t := G.incidenceSet u) fun e => e.ind fun a b (h : G.Adj a b) => ⟨h, by
        simp
        grind [Adj.symm]⟩
      have := Nat.card_congr (G.incidenceSetEquivNeighborSet u)
      have := hG u
      simp only [Nat.card_coe_set_eq] at *
      omega
    obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := G.edgeSet) (by omega)
    induction e with | _ u v
    obtain ⟨w, hw, _⟩ := S u v he
    obtain ⟨x, hx, _⟩ := S v u he.symm
    clear S
    change G.Adj .. at he
    obtain rfl : x = w := by grind only [Adj.ne]
    have := ncard_le_ncard (s := G.edgeSet) (t := ↑({s(u, v), s(v, x), s(u, x)} : Finset (Sym2 (Fin n)))) fun e => e.ind fun a b (h : G.Adj a b) => by
      simp
      grind only [Adj.ne, Sym2.eq_iff]
    have := @Finset.card_le_three _ _ s(u, v) s(v, x) s(u, x)
    have := (one_lt_ncard_iff (s := G.neighborSet u)).2 ⟨v, x, he, hx, hw.ne⟩
    have := hG u
    rw [ncard_coe_finset] at *
    omega
  · by_contra
    let G := starGraph (0 : Fin (d + 1))
    obtain ⟨u, v, w, x, h, k, l⟩ := hm _ G (fun v => by
      have := ncard_le_ncard (s := G.neighborSet v) (t := ({v} : Set _)ᶜ)
        (fun a (ha : G.Adj v a) => ha.ne.symm)
      rw [ncard_compl] at this
      simpa using this) (by
      have := (show G.IsTree from isTree_starGraph 0).card_edgeFinset
      simp at this
      rw [← coe_edgeFinset, ncard_coe_finset]
      omega)
    simp [G, Order.one_le_iff_ne_zero] at *
    grind
