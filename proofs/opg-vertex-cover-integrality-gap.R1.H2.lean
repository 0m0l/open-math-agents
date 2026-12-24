import OMAReductions.R_opg_vertex_cover_integrality_gap_R1

namespace VCPad
open SimpleGraph OMA.S_opg_vertex_cover_integrality_gap

theorem pad {a b k : ℕ} (e : Fin a ↪ Fin b) (G H : SimpleGraph (Fin a))
    (h : CountingEquiv k G H) : CountingEquiv k (G.map e) (H.map e) := by
  classical
  obtain ⟨W, h0, hp, hs⟩ := h
  let R : Option (Fin a × Fin a) → Option (Fin b × Fin b) → Prop :=
    fun q p => (∃ u v, q = some (u,v) ∧ p = some (e u, e v)) ∨
      (p = none ∨ ∃ x, x ∉ Set.range e ∧ p = some (x,x))
  let W' : Set (Position b k) := {p | ∃ q ∈ W, ∀ i, R (q i) (p i)}
  have no₁ (J : SimpleGraph (Fin a)) (u : Fin a) {z : Fin b} (hz : z ∉ Set.range e) :
      ¬ (J.map e).Adj (e u) z := by
    rintro h
    obtain ⟨_, t, _, _, ht⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    exact hz ⟨t, ht⟩
  have no₂ (J : SimpleGraph (Fin a)) {z z' : Fin b} (hz : z ∉ Set.range e) :
      ¬ (J.map e).Adj z z' := by
    rintro h
    obtain ⟨t, _, _, ht, _⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    exact hz ⟨t, ht⟩
  refine ⟨W', ⟨fun _ => none, h0, fun _ => Or.inr (Or.inl rfl)⟩, ?_, ?_⟩
  · rintro p ⟨q, hq, hr⟩ i j x y x' y' hi hj
    rcases hr i with ⟨u,v,hu,hv⟩ | hn | ⟨z,hz,hv⟩
    · rw [hi, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl,rfl⟩ := hv
      rcases hr j with ⟨u',v',hu',hv'⟩ | hn | ⟨z,hz,hv'⟩
      · rw [hj, Option.some.injEq, Prod.mk.injEq] at hv'
        obtain ⟨rfl,rfl⟩ := hv'
        obtain ⟨he, ha⟩ := hp q hq i j u v u' v' hu hu'
        exact ⟨by simpa only [e.injective.eq_iff] using he,
          by simpa only [SimpleGraph.map_adj_apply] using ha⟩
      · rw [hj] at hn; contradiction
      · rw [hj, Option.some.injEq, Prod.mk.injEq] at hv'
        obtain ⟨rfl,rfl⟩ := hv'
        exact ⟨iff_of_false (fun h => hz ⟨u,h⟩) (fun h => hz ⟨v,h⟩),
          iff_of_false (no₁ G u hz) (no₁ H v hz)⟩
    · rw [hi] at hn; contradiction
    · rw [hi, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl,rfl⟩ := hv
      rcases hr j with ⟨u',v',hu',hv'⟩ | hn | ⟨z',hz',hv'⟩
      · rw [hj, Option.some.injEq, Prod.mk.injEq] at hv'
        obtain ⟨rfl,rfl⟩ := hv'
        exact ⟨iff_of_false (fun h => hz ⟨u',h.symm⟩) (fun h => hz ⟨v',h.symm⟩),
          iff_of_false (no₂ G hz) (no₂ H hz)⟩
      · rw [hj] at hn; contradiction
      · rw [hj, Option.some.injEq, Prod.mk.injEq] at hv'
        obtain ⟨rfl,rfl⟩ := hv'
        exact ⟨Iff.rfl, iff_of_false (no₂ G hz) (no₂ H hz)⟩
  · rintro p ⟨q,hq,hr⟩ i
    obtain ⟨f,hf⟩ := hs q hq i
    let g := Equiv.Perm.extendDomain f e.toEquivRange
    have hg (u : Fin a) : g (e u) = e (f u) :=
      Equiv.Perm.extendDomain_apply_image f e.toEquivRange u
    refine ⟨g, fun v => ?_⟩
    by_cases hv : v ∈ Set.range e
    · obtain ⟨u,rfl⟩ := hv
      refine ⟨Function.update q i (some (u, f u)), hf u, ?_⟩
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact Or.inl ⟨u, f u, rfl, by rw [hg]⟩
      · simpa only [Function.update_of_ne hj] using hr j
    · refine ⟨q, hq, ?_⟩
      intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact Or.inr (Or.inr ⟨v, hv, by
          rw [show g v = v from Equiv.Perm.extendDomain_apply_not_subtype f e.toEquivRange hv]⟩)
      · simpa only [Function.update_of_ne hj] using hr j
theorem shrink {a k l : ℕ} (hl : l ≤ k) (G H : SimpleGraph (Fin a))
    (h : CountingEquiv k G H) : CountingEquiv l G H := by
  classical
  obtain ⟨W, h0, hp, hs⟩ := h
  let e := Fin.castLEEmb hl
  let W' : Set (Position a l) := {p | ∃ q ∈ W, ∀ i, q (e i) = p i}
  refine ⟨W', ⟨fun _ => none, h0, fun _ => rfl⟩, ?_, ?_⟩
  · rintro p ⟨q,hq,he⟩ i j x y x' y' hi hj
    exact hp q hq (e i) (e j) x y x' y' ((he i).trans hi) ((he j).trans hj)
  · rintro p ⟨q,hq,he⟩ i
    obtain ⟨f,hf⟩ := hs q hq (e i)
    refine ⟨f, fun v => ⟨Function.update q (e i) (some (v, f v)), hf v, ?_⟩⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp
    · have hj' : e j ≠ e i := fun h => hj (e.injective h)
      simpa only [Function.update_of_ne hj, Function.update_of_ne hj'] using he j
end VCPad

theorem OMA.solution : OMA.R_opg_vertex_cover_integrality_gap_R1.H2 := by
  intro a b hab k l hl G H h
  exact VCPad.pad (Fin.castLEEmb hab) G H (VCPad.shrink hl G H h)
