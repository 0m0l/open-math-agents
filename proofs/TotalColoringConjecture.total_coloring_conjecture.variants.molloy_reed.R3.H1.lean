import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R3

/-! The vertex gluing proof comes from the merged Kostochka formalization in PR 22956,
following A. V. Kostochka, Discrete Mathematics 162 (1996), Section 6, Lemma 6. -/

section -- VertexGlue

/-
Kostochka (1996), Section 6, Lemma 6. Two colored pieces sharing a vertex can
be glued by assigning distinct target colors to the shared vertex and its star,
then independently permuting each piece's palette.
-/
namespace TotalFive
open SimpleGraph

private theorem align {J P : Type*} [Finite J] (a b : J → P)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ p : Equiv.Perm P, ∀ j, p (a j) = b j := by
  classical
  let := Fintype.ofFinite J
  suffices H : ∀ s : Finset J, ∃ p : Equiv.Perm P, ∀ j ∈ s, p (a j) = b j by
    obtain ⟨p, hp⟩ := H .univ
    exact ⟨p, fun j => hp j (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.trans (Equiv.swap (p (a i)) (b i)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp
    · have hji : j ≠ i := fun eq => hi (eq ▸ hj)
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (p.injective.ne (ha.ne hji))
        ((hp j hj).trans_ne (hb.ne hji)), hp _ hj]

/-- A spanning graph representing one side of an edge partition. Vertices
outside that side are isolated and their colors can be discarded. -/
def wing {V : Type*} (G : SimpleGraph V) (owner : G.edgeSet → Bool) (b : Bool) : SimpleGraph V where
  Adj v w := ∃ h : G.Adj v w, owner ⟨s(v, w), h⟩ = b
  symm := ⟨by
    rintro v w ⟨h, hb⟩
    refine ⟨h.symm, ?_⟩
    simpa only [Sym2.eq_swap] using hb⟩
  loopless := ⟨by rintro v ⟨h, _⟩; exact G.loopless.irrefl _ h⟩

private theorem wing_edge {V : Type*} {G : SimpleGraph V} {own : G.edgeSet → Bool}
    (e : G.edgeSet) : e.val ∈ (wing G own (own e)).edgeSet := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ v w => exact ⟨he, rfl⟩

private def liftEdge {V : Type*} {G : SimpleGraph V} (own : G.edgeSet → Bool) (e : G.edgeSet)
    (b : Bool) (h : own e = b) : (wing G own b).edgeSet :=
  ⟨e.val, by subst b; exact wing_edge e⟩

/-- Glue any two wings along their unique possible common incident vertex.
The same proof allows an arbitrary split of the edges at that vertex. -/
theorem glueAtVertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hub : V) (part : V → Bool) (owner : G.edgeSet → Bool)
    (each : ∀ (e : G.edgeSet) (v : V), v ∈ e.val → v ≠ hub → part v = owner e)
    {k : ℕ} (hk : G.degree hub + 1 ≤ k)
    (pieces : ∀ b, (wing G owner b).TotalColorable k) : G.TotalColorable k := by
  classical
  choose c hc using pieces
  let target : Option (G.incidenceSet hub) ↪ Fin k :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_option, Fintype.card_fin, G.card_incidenceSet_eq_degree] using hk))
  let subedge (e : G.edgeSet) : (wing G owner (owner e)).edgeSet := ⟨e.val, wing_edge e⟩
  let index (b : Bool) := Option {e : G.incidenceSet hub // owner ⟨e.val, e.property.1⟩ = b}
  let old (b : Bool) : index b → Fin k := fun i => match i with
    | none => c b (.inl hub)
    | some e => c b (.inr (liftEdge owner ⟨e.val.val, e.val.property.1⟩ b e.property))
  let name (b : Bool) : index b → Option (G.incidenceSet hub) := Option.map Subtype.val
  have hinj (b : Bool) : Function.Injective (old b) := by
    rintro (_ | e) (_ | f) h
    · rfl
    · exact False.elim ((hc b).2.2 hub _ f.val.property.2 h)
    · exact False.elim ((hc b).2.2 hub _ e.val.property.2 h.symm)
    · by_contra hne
      apply (hc b).2.1 _ _ _ ⟨hub, e.val.property.2, f.val.property.2⟩ h
      intro eq
      apply hne
      congr 1
      exact Subtype.ext (Subtype.ext (congrArg (fun z : (wing G owner b).edgeSet => z.val) eq))
  have asgn (b : Bool) := align (old b) (target ∘ name b) (hinj b)
    (target.injective.comp (Option.map_injective Subtype.val_injective))
  choose p hp using asgn
  let vc (v : V) := if v = hub then target none else p (part v) (c (part v) (.inl v))
  let ec (e : G.edgeSet) := p (owner e) (c (owner e) (.inr (subedge e)))
  have atHub (b : Bool) : p b (c b (.inl hub)) = target none := hp b none
  have atSide (e : G.edgeSet) (v : V) (hv : v ∈ e.val) :
      vc v = p (owner e) (c (owner e) (.inl v)) := by
    by_cases h : v = hub
    · subst v; simp [vc, atHub]
    · change (if v = hub then _ else _) = _
      rw [if_neg h]
      exact congrArg (fun b => p b (c b (.inl v))) (each e v hv h)
  have edgeAtHub (e : G.edgeSet) (h : hub ∈ e.val) :
      ec e = target (some ⟨e.val, e.property, h⟩) :=
    hp (owner e) (some ⟨⟨e.val, e.property, h⟩, rfl⟩)
  refine ⟨Sum.elim vc ec, ?_, ?_, ?_⟩
  · intro v w hadj
    let e : G.edgeSet := ⟨s(v,w), hadj⟩
    change vc v ≠ vc w
    rw [atSide e v (Sym2.mem_mk_left _ _), atSide e w (Sym2.mem_mk_right _ _)]
    exact (p _).injective.ne ((hc _).1 v w ⟨hadj, rfl⟩)
  · rintro e f hne ⟨v, hev, hfv⟩
    change ec e ≠ ec f
    by_cases hv : v = hub
    · subst v
      rw [edgeAtHub e hev, edgeAtHub f hfv]
      exact fun eq => hne (Subtype.ext (congrArg (fun x : G.incidenceSet hub => x.val) (Option.some.inj (target.injective eq))))
    · have heq := (each e v hev hv).symm.trans (each f v hfv hv)
      have hf (b : Bool) (h : owner f = b) : ec f = p b (c b (.inr (liftEdge owner f b h))) := by
        subst b; rfl
      rw [hf (owner e) heq.symm]
      exact (p _).injective.ne ((hc _).2.1 _ _ (fun eq => hne (Subtype.ext
        (congrArg (fun x : (wing G owner (owner e)).edgeSet => x.val) eq)))
        ⟨v, hev, hfv⟩)
  · intro v e he
    change vc v ≠ ec e
    rw [atSide e v he]
    exact (p _).injective.ne ((hc _).2.2 _ _ he)

end TotalFive

end


section -- Articulation

/- Gluing induced subgraphs along a separating vertex, including isolated vertices. -/

namespace TotalFive
open SimpleGraph

/-- Restricting to a nonempty vertex set containing every edge loses only isolated vertices. -/
theorem totalColorable_of_support {V : Type*} (G : SimpleGraph V) (S : Set V)
    (hs : S.Nonempty) (ends : ∀ ⦃v w⦄, G.Adj v w → v ∈ S ∧ w ∈ S)
    {k : ℕ} (colored : (G.induce S).TotalColorable k) : G.TotalColorable k := by
  classical
  let r (v : V) : S := if h : v ∈ S then ⟨v,h⟩ else ⟨hs.choose, hs.choose_spec⟩
  have fix (v : V) (h : v ∈ S) : (r v).val = v := by simp [r, h]
  let f : G →g G.induce S := ⟨r, fun {x y} h => by
    change G.Adj (r x).val (r y).val
    rw [fix x (ends h).1, fix y (ends h).2]
    exact h⟩
  have back (e : G.edgeSet) : Sym2.map Subtype.val (f.mapEdgeSet e).val = e.val := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ v w =>
      change s((r v).val, (r w).val) = s(v,w)
      rw [fix v (ends he).1, fix w (ends he).2]
  obtain ⟨c, hv, he, hi⟩ := colored
  refine ⟨Sum.elim (fun v => c (.inl (f v))) (fun e => c (.inr (f.mapEdgeSet e))), ?_, ?_, ?_⟩
  · exact fun v w h => hv _ _ (f.map_rel' h)
  · rintro e g ne ⟨v, h₁, h₂⟩
    apply he _ _ ?_ ⟨f v, Sym2.mem_map.mpr ⟨v, h₁, rfl⟩, Sym2.mem_map.mpr ⟨v, h₂, rfl⟩⟩
    intro h
    exact ne (Subtype.ext ((back e).symm.trans ((congrArg (fun a : (G.induce S).edgeSet =>
      Sym2.map Subtype.val a.val) h).trans (back g))))
  · exact fun v e h => hi _ _ (Sym2.mem_map.mpr ⟨v, h, rfl⟩)

/-- Each piece includes the hub; any two other adjacent vertices must share a side. -/
theorem glueInducedAtVertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hub : V) (part : V → Bool)
    (split : ∀ ⦃v w⦄, G.Adj v w → v ≠ hub → w ≠ hub → part v = part w)
    {k : ℕ} (hk : G.degree hub + 1 ≤ k)
    (pieces : ∀ b, (G.induce {v | v = hub ∨ part v = b}).TotalColorable k) :
    G.TotalColorable k := by
  classical
  have endpt (e : G.edgeSet) : ∃ x, x ∈ e.val ∧ x ≠ hub := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ v w =>
      by_cases h : v = hub
      · exact ⟨w, Sym2.mem_mk_right _ _, fun hw => he.ne (h.trans hw.symm)⟩
      · exact ⟨v, Sym2.mem_mk_left _ _, h⟩
  let owner (e : G.edgeSet) := part (endpt e).choose
  have each (e : G.edgeSet) (v : V) (hv : v ∈ e.val) (neq : v ≠ hub) : part v = owner e := by
    obtain ⟨hw, hn⟩ := (endpt e).choose_spec
    by_cases h : v = (endpt e).choose
    · exact congrArg part h
    · apply split _ neq hn
      have hh : s(v, (endpt e).choose) = e.val := ((Sym2.mem_and_mem_iff h).mp ⟨hv,hw⟩).symm
      exact G.mem_edgeSet.mp (hh.symm ▸ e.property)
  apply glueAtVertex G hub part owner each hk
  intro b
  let S : Set V := {v | v = hub ∨ part v = b}
  have ends ⦃v w⦄ (vw : (wing G owner b).Adj v w) : v ∈ S ∧ w ∈ S := by
    obtain ⟨ha, ho⟩ := vw
    let e : G.edgeSet := ⟨s(v,w), ha⟩
    constructor
    · by_cases hv : v = hub
      · exact Or.inl hv
      · exact Or.inr ((each e v (Sym2.mem_mk_left _ _) hv).trans ho)
    · by_cases hw : w = hub
      · exact Or.inl hw
      · exact Or.inr ((each e w (Sym2.mem_mk_right _ _) hw).trans ho)
  apply totalColorable_of_support _ S ⟨hub, Or.inl rfl⟩ ends
  have eq : (wing G owner b).induce S = G.induce S := by
    ext x y
    constructor
    · rintro ⟨h, _⟩; exact h
    · intro h
      let e : G.edgeSet := ⟨s(x.val,y.val), h⟩
      refine ⟨h, ?_⟩
      by_cases hx : x.val = hub
      · have hy : y.val ≠ hub := fun hy => h.ne (Subtype.ext (hx.trans hy.symm))
        exact (each e y.val (Sym2.mem_mk_right _ _) hy).symm.trans (y.property.resolve_left hy)
      · exact (each e x.val (Sym2.mem_mk_left _ _) hx).symm.trans (x.property.resolve_left hx)
  rw [eq]
  exact pieces b

end TotalFive

end

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R3.H1 := by
  intro V _ _ G _ hub part split k hk pieces
  exact TotalFive.glueInducedAtVertex G hub part split hk pieces
