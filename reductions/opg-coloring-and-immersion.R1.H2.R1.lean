import OMAReductions.R_opg_coloring_and_immersion_R1

-- Credit: @para1lel

/-!
If a graph has at most `t + 1` vertices and chromatic number at least `t`,
then it has a `t`-clique. Two disjoint nonedges or an independent triple
would allow a coloring that saves two colors. The remaining missing edges
share a vertex, so deleting it leaves a clique. A clique gives an immersion
using one-edge walks. For larger orders, the unresolved cases with no
`t`-clique are split by whether a `(t - 1)`-clique exists.
-/

namespace OMA.R_opg_coloring_and_immersion_R1_H2_R1

open SimpleGraph OMA.S_opg_coloring_and_immersion

private def Missing {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v

private theorem Missing.symm {V : Type} {G : SimpleGraph V} {u v : V}
    (h : Missing G u v) : Missing G v u :=
  ⟨h.1.symm, fun ha => h.2 ha.symm⟩

private theorem chromatic_le_of_collapse {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (removed : Finset V) (f : V → V)
    (hf : ∀ v, f v ∉ removed) (proper : ∀ u v, G.Adj u v → f u ≠ f v) :
    G.chromaticNumber ≤ ((Fintype.card V - removed.card : ℕ) : ℕ∞) := by
  let color : G.Coloring (removedᶜ : Finset V) :=
    Coloring.mk (fun v => ⟨f v, Finset.mem_compl.mpr (hf v)⟩)
      (fun {u v} h e => proper u v h (congrArg Subtype.val e))
  simpa [Fintype.card_coe, Finset.card_compl] using color.colorable.chromaticNumber_le

private theorem chromatic_drop_one {V : Type} [Fintype V] {G : SimpleGraph V}
    {a b : V} (hab : Missing G a b) :
    G.chromaticNumber ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  classical
  have hab' : ¬ G.Adj b a := hab.symm.2
  have hn : ¬ G.Adj a b := hab.2
  simpa using chromatic_le_of_collapse G {b} (fun v => if v = b then a else v)
    (by intro v; split_ifs <;> simp_all [Missing]) (by
      intro x y adjacency eq
      split_ifs at eq <;> subst_vars <;> simp_all)

private theorem chromatic_drop_two {V : Type} [Fintype V] {G : SimpleGraph V}
    {a b c d : V} (hab : Missing G a b) (hcd : Missing G c d)
    (hbc : b ≠ c) (hbd : b ≠ d) (had : a ≠ d)
    (cross : a = c → ¬ G.Adj b d) :
    G.chromaticNumber ≤ ((Fintype.card V - 2 : ℕ) : ℕ∞) := by
  classical
  have hab' : ¬ G.Adj b a := hab.symm.2
  have hcd' : ¬ G.Adj d c := hcd.symm.2
  have habN : ¬ G.Adj a b := hab.2
  have hcdN : ¬ G.Adj c d := hcd.2
  have cross' : a = c → ¬ G.Adj d b := fun h eq => cross h eq.symm
  simpa [Finset.card_pair hbd] using
    chromatic_le_of_collapse G {b, d} (fun v => if v = b then a else if v = d then c else v)
      (by intro v; split_ifs <;> simp_all [Missing, ne_comm]) (by
        intro x y adjacency eq
        split_ifs at eq <;> subst_vars <;> simp_all)

private theorem immersion_of_clique {V : Type} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (t : ℕ) (ht : t ≤ S.card)
    (clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) : ImmersesComplete G t := by
  classical
  let emb : Fin t ↪ S := (Fin.castLEEmb ht).trans S.equivFin.symm.toEmbedding
  let φ (i : Fin t) : V := emb i
  have inj : Function.Injective φ := fun _ _ h => emb.injective (Subtype.ext h)
  have adj (i j : Fin t) (h : i ≠ j) : G.Adj (φ i) (φ j) :=
    clique (φ i) (emb i).property (φ j) (emb j).property (fun e => h (inj e))
  let P (i j : Fin t) : G.Walk (φ i) (φ j) :=
    if h : i = j then by subst j; exact Walk.nil else (adj i j h).toWalk
  refine ⟨φ, inj, P, ?_, ?_⟩
  · intro i j hij
    simp only [P, dif_neg hij.ne]
    exact (adj i j hij.ne).isPath_toWalk
  · intro i j i' j' hij hij' hp
    simp only [P, dif_neg hij.ne, dif_neg hij'.ne, Adj.edges_toWalk]
    intro e he he'
    simp only [List.mem_singleton] at he he'
    rcases Sym2.eq_iff.mp (he.symm.trans he') with h | h
    · exact hp (Prod.ext (inj h.1) (inj h.2))
    · exact (lt_asymm hij') (inj h.1 ▸ inj h.2 ▸ hij)

private theorem star_of_intersecting_missing {V : Type} {G : SimpleGraph V}
    (intersect : ∀ a b c d, Missing G a b → Missing G c d → a = c ∨ a = d ∨ b = c ∨ b = d)
    (noTriangle : ∀ a b c, Missing G a b → Missing G b c → ¬ Missing G a c)
    {a b : V} (hab : Missing G a b) :
    ∃ z, ∀ u v, Missing G u v → u = z ∨ v = z := by
  classical
  by_cases ha : ∀ u v, Missing G u v → u = a ∨ v = a
  · exact ⟨a, ha⟩
  push Not at ha
  obtain ⟨x, y, hxy, hxa, hya⟩ := ha
  have hbc : ∃ c, c ≠ a ∧ Missing G b c := by
    rcases intersect a b x y hab hxy with h | h | h | h
    · exact (hxa h.symm).elim
    · exact (hya h.symm).elim
    · subst x
      exact ⟨y, hya, hxy⟩
    · subst y
      exact ⟨x, hxa, hxy.symm⟩
  obtain ⟨c, hca, hbc⟩ := hbc
  refine ⟨b, fun u v huv => ?_⟩
  by_contra! hb
  have ha : a = u ∨ a = v := by
    have := intersect a b u v hab huv
    tauto
  have hc : c = u ∨ c = v := by
    have := intersect b c u v hbc huv
    tauto
  rcases ha with rfl | rfl <;> rcases hc with h | h
  · exact hca h
  · subst v
    exact noTriangle a b c hab hbc huv
  · subst u
    exact noTriangle a b c hab hbc huv.symm
  · exact hca h

/-- At order at most `t + 1`, chromatic number at least `t` forces a `t`-clique. -/
theorem small_order_immersion {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (ht : 1 ≤ t) (hχ : (t : ℕ∞) ≤ G.chromaticNumber) (hn : Fintype.card V ≤ t + 1) :
    ImmersesComplete G t := by
  classical
  have htn : t ≤ Fintype.card V := by exact_mod_cast hχ.trans G.chromaticNumber_le_card
  have noDropTwo : ¬ G.chromaticNumber ≤ ((Fintype.card V - 2 : ℕ) : ℕ∞) := by
    intro h
    have hle : t ≤ Fintype.card V - 2 := by exact_mod_cast hχ.trans h
    omega
  by_cases hmissing : ∃ u v, Missing G u v
  · obtain ⟨a, b, hab⟩ := hmissing
    have h1 : t ≤ Fintype.card V - 1 := by exact_mod_cast hχ.trans (chromatic_drop_one hab)
    have overlap (a b c d : V) (hab : Missing G a b) (hcd : Missing G c d) :
        a = c ∨ a = d ∨ b = c ∨ b = d := by
      by_contra! h
      exact noDropTwo (chromatic_drop_two hab hcd h.2.2.1 h.2.2.2 h.2.1
        (fun eq => (h.1 eq).elim))
    have noTriangle (a b c : V) (hab : Missing G a b) (hbc : Missing G b c) :
        ¬ Missing G a c := by
      intro hac
      exact noDropTwo (chromatic_drop_two hab hac hab.1.symm hbc.1 hac.1 (fun _ => hbc.2))
    obtain ⟨u, hu⟩ := star_of_intersecting_missing overlap noTriangle hab
    refine immersion_of_clique G ({u}ᶜ : Finset V) t (by simpa [Finset.card_compl] using h1) ?_
    intro x hx y hy hne
    by_contra hna
    have hx' : x ≠ u := by simpa using hx
    have hy' : y ≠ u := by simpa using hy
    exact (hu x y ⟨hne, hna⟩).elim hx' hy'
  · refine immersion_of_clique G Finset.univ t (by simpa using htn) ?_
    intro x _ y _ hxy
    by_contra hna
    exact hmissing ⟨x, y, hxy, hna⟩

/-- The larger-order case with a clique of size `t - 1` and no `t`-clique. -/
def H1 : Prop :=
  ∀ (t : ℕ), 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber → t + 2 ≤ Fintype.card V →
    G.CliqueFree t → ¬ G.CliqueFree (t - 1) → ImmersesComplete G t

/-- The larger-order case with no clique of size `t - 1`. -/
def H2 : Prop :=
  ∀ (t : ℕ), 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber → t + 2 ≤ Fintype.card V →
    G.CliqueFree (t - 1) → ImmersesComplete G t

theorem main : H1 → H2 → OMA.R_opg_coloring_and_immersion_R1.H2 := by
  intro h1 h2 t ht V _ G hχ
  by_cases hn : Fintype.card V ≤ t + 1
  · exact small_order_immersion G t (by omega) hχ hn
  by_cases hfree : G.CliqueFree t
  · by_cases hnear : G.CliqueFree (t - 1)
    · exact h2 t ht V G hχ (by omega) hnear
    · exact h1 t ht V G hχ (by omega) hfree hnear
  · obtain ⟨S, hc⟩ := not_forall_not.mp hfree
    exact immersion_of_clique G S t hc.card_eq.ge (fun _ hx _ hy hne => hc.isClique hx hy hne)

end OMA.R_opg_coloring_and_immersion_R1_H2_R1
