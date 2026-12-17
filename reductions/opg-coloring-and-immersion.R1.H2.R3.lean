import OMAReductions.R_opg_coloring_and_immersion_R1

namespace OMA.R_opg_coloring_and_immersion_R1_H2_R3

open SimpleGraph Finset OMA.S_opg_coloring_and_immersion

/-!
A vertex-critical obstruction can be studied through colorings after
deleting one vertex. For each pair of colors a component using just
those colors must meet both neighbor classes. A single choice of one
neighbor per color that works for all pairs produces the immersion.
Different color pairs use disjoint sets of edges.

The remaining cases distinguish a single class with incompatible
choices from unavoidable multiplicity in at least two classes at every
vertex. All sets are kept in the ambient graph so that the paths built
inside a critical set can be used there directly.
-/

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {S : Finset V} {v : V}

private def ProperOn (G : SimpleGraph V) (S : Finset V) (c : V → Fin k) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

private def Critical (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  (¬ ∃ c : V → Fin k, ProperOn G S c) ∧
  ∀ T ⊂ S, ∃ c : V → Fin k, ProperOn G T c

private def Port (G : SimpleGraph V) (S : Finset V) (v : V) (c : V → Fin k)
    (i : Fin k) (x : V) : Prop := x ∈ S ∧ G.Adj v x ∧ c x = i

private def Repeated (G : SimpleGraph V) (S : Finset V) (v : V) (c : V → Fin k)
    (i : Fin k) : Prop :=
  ∃ x y, Port G S v c i x ∧ Port G S v c i y ∧ x ≠ y

private def Region (S : Finset V) (v : V) (c : V → Fin k) (i j : Fin k) : Set V :=
  {x | x ∈ S ∧ x ≠ v ∧ (c x = i ∨ c x = j)}

private def Link (G : SimpleGraph V) (S : Finset V) (v : V) (c : V → Fin k)
    (i j : Fin k) (x y : V) : Prop :=
  ∃ (hx : x ∈ Region S v c i j) (hy : y ∈ Region S v c i j),
    (G.induce (Region S v c i j)).Reachable ⟨x, hx⟩ ⟨y, hy⟩

private def PairLinks (G : SimpleGraph V) (S : Finset V) (v : V) (c : V → Fin k) : Prop :=
  ∀ i j, ∃ x y, Port G S v c i x ∧ Port G S v c j y ∧ Link G S v c i j x y

private def Compatible (G : SimpleGraph V) (S : Finset V) (v : V) (c : V → Fin k) : Prop :=
  ∃ f : Fin k → V, (∀ i, Port G S v c i (f i)) ∧
    ∀ i j, Link G S v c i j (f i) (f j)

variable [DecidableEq V] {c : V → Fin k}

/-- Swap the two colors on all components meeting the first neighbor
class. Unless one also meets the second class, the first color becomes
available at the deleted vertex. -/
private lemma pairLinks_of_critical (h : Critical G S k)
    (hc : ProperOn G (S.erase v) c) : PairLinks G S v c := by
  classical
  intro i j
  by_contra hn
  let R := Region S v c i j
  let U (x : V) := ∃ a, Port G S v c i a ∧ Link G S v c i j a x
  have step {x y} (hx : U x) (hy : y ∈ R) (hxy : G.Adj x y) : U y := by
    obtain ⟨a, ha, ha', hx', hr⟩ := hx
    exact ⟨a, ha, ha', hy, hr.trans
      (show (G.induce R).Adj ⟨x,hx'⟩ ⟨y,hy⟩ from hxy).reachable⟩
  let d (x : V) := if U x then Equiv.swap i j (c x) else c x
  have avoid (x) (hx : x ∈ S) (ha : G.Adj v x) : d x ≠ i := by
    unfold d
    split
    next hu =>
      intro he
      have hj : c x = j := (Equiv.swap i j).injective (he.trans (Equiv.swap_apply_right i j).symm)
      obtain ⟨a,ha',hl⟩ := hu
      exact hn ⟨a,x,ha',⟨hx,ha,hj⟩,hl⟩
    next hu =>
      intro he
      have hr : x ∈ R := ⟨hx, ha.ne.symm, Or.inl he⟩
      exact hu ⟨x, ⟨hx,ha,he⟩, hr, hr, Reachable.rfl⟩
  have fix {x y} (hx : U x) (hy : ¬ U y) (hs : y ∈ S.erase v)
      (ha : G.Adj x y) : Equiv.swap i j (c y) = c y := by
    obtain ⟨hne, hm⟩ := mem_erase.mp hs
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => hy (step hx ⟨hm,hne,Or.inl e⟩ ha))
      (fun e => hy (step hx ⟨hm,hne,Or.inr e⟩ ha))
  refine h.1 ⟨fun x => if x = v then i else d x, ?_⟩
  intro x hx y hy ha
  by_cases ex : x = v
  · subst x
    simpa [ha.ne.symm] using (avoid y hy ha).symm
  by_cases ey : y = v
  · subst y
    simpa [ex] using avoid x hx ha.symm
  have mx := mem_erase.mpr ⟨ex, hx⟩
  have my := mem_erase.mpr ⟨ey, hy⟩
  have hne := hc x mx y my ha
  simp only [if_neg ex, if_neg ey, d]
  by_cases ux : U x <;> by_cases uy : U y
  · rw [if_pos ux, if_pos uy]
    exact (Equiv.swap i j).injective.ne hne
  · rw [if_pos ux, if_neg uy, ← fix ux uy my ha]
    exact (Equiv.swap i j).injective.ne hne
  · rw [if_neg ux, if_pos uy, ← fix uy ux mx ha.symm]
    exact (Equiv.swap i j).injective.ne hne
  · simpa [ux, uy] using hne

/-- Tag every edge by the unordered pair of endpoint colors. The new
color zero is reserved for the deleted vertex. -/
private lemma immerse_of_compatible (hc : ProperOn G (S.erase v) c)
    (h : Compatible G S v c) : ImmersesComplete G (k + 1) := by
  classical
  obtain ⟨f, hf, hl⟩ := h
  let tag : V → Fin (k+1) := fun x => if x = v then 0 else (c x).succ
  let g : Fin (k+1) → V := Fin.cases v f
  have tg : ∀ i, tag (g i) = i := by
    intro i
    cases i using Fin.cases with
    | zero => simp [tag, g]
    | succ i => simp [tag, g, (hf i).2.1.ne.symm, (hf i).2.2]
  have route : ∀ i j, ∃ p : G.Walk (g i) (g j), p.IsPath ∧
      ∀ e ∈ p.edges, Sym2.map tag e = s(i,j) := by
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact ⟨.nil, .nil, by simp⟩
      | succ j =>
        refine ⟨.cons (hf j).2.1 .nil, Walk.IsPath.nil.cons ?_, ?_⟩
        · simp [g, (hf j).2.1.ne]
        · intro e he
          change e ∈ [s(g 0,g j.succ)] at he
          rw [List.mem_singleton.mp he, Sym2.map_mk, tg, tg]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        refine ⟨.cons (hf i).2.1.symm .nil, Walk.IsPath.nil.cons ?_, ?_⟩
        · simp [g, (hf i).2.1.ne.symm]
        · intro e he
          change e ∈ [s(g i.succ,g 0)] at he
          rw [List.mem_singleton.mp he, Sym2.map_mk, tg, tg]
      | succ j =>
        obtain ⟨hx, hy, hr⟩ := hl i j
        obtain ⟨p, hp⟩ := hr.exists_isPath
        let R := Region S v c i j
        let incl : G.induce R →g G := (Embedding.induce R).toHom
        refine ⟨p.map incl, Walk.IsPath.map (f := incl) (fun _ _ he => Subtype.ext he) hp, ?_⟩
        intro e he
        change e ∈ (p.map incl).edges at he
        rw [Walk.edges_map, List.mem_map] at he
        obtain ⟨a,ha,rfl⟩ := he
        induction a using Sym2.ind with
        | h x y =>
          have hxy : G.Adj x.val y.val := p.adj_of_mem_edges ha
          obtain ⟨xs,xv,xc⟩ := x.property
          obtain ⟨ys,yv,yc⟩ := y.property
          have hne := hc _ (mem_erase.mpr ⟨xv,xs⟩) _ (mem_erase.mpr ⟨yv,ys⟩) hxy
          change s(tag x.val, tag y.val) = s(i.succ, j.succ)
          simp only [tag, if_neg xv, if_neg yv, Sym2.eq_iff, Fin.succ_inj]
          grind
  choose P hp he using route
  refine ⟨g, Function.LeftInverse.injective (g := tag) tg, P,
    fun i j _ => hp i j, ?_⟩
  intro i j a b hij hab hdiff
  refine List.disjoint_left.mpr ?_
  intro e h₁ h₂
  rcases Sym2.eq_iff.mp ((he i j e h₁).symm.trans (he a b e h₂)) with h' | h'
  · exact hdiff (Prod.ext h'.1 h'.2)
  · exact (not_lt_of_ge hab.le) (by simpa [h'.1, h'.2] using hij)

omit [DecidableEq V] in
private lemma reverse_link {i j : Fin k} {x y : V} (h : Link G S v c i j x y) :
    Link G S v c j i y x := by
  have eq : Region S v c j i = Region S v c i j := by
    ext a
    simp only [Region, Set.mem_ofPred_eq, or_comm]
  unfold Link
  rw [eq]
  obtain ⟨hx, hy, hr⟩ := h
  exact ⟨hy,hx,hr.symm⟩

omit [DecidableEq V] in
/-- With all other classes singletons, only the links at the
distinguished class need to be checked simultaneously. -/
private lemma compatible_at (hp : PairLinks G S v c) (i : Fin k)
    (hu : ∀ j, j ≠ i → ¬ Repeated G S v c j)
    (x : V) (hx : Port G S v c i x)
    (good : ∀ j, j ≠ i → ∃ y, Port G S v c j y ∧ Link G S v c i j x y) :
    Compatible G S v c := by
  classical
  have pick : ∀ j, ∃ y, Port G S v c j y ∧ Link G S v c i j x y ∧ (j = i → y = x) := by
    intro j
    by_cases e : j = i
    · subst j
      have hm : x ∈ Region S v c i i := ⟨hx.1,hx.2.1.ne.symm,Or.inl hx.2.2⟩
      exact ⟨x,hx,⟨hm,hm,Reachable.rfl⟩,fun _ => rfl⟩
    obtain ⟨y,hy,hl⟩ := good j e
    exact ⟨y,hy,hl,fun h => (e h).elim⟩
  choose f hf hl he using pick
  refine ⟨f,hf,?_⟩
  intro a b
  by_cases ea : a = i
  · subst a
    rw [he i rfl]
    exact hl b
  by_cases eb : b = i
  · subst b
    rw [he i rfl]
    exact reverse_link (hl a)
  obtain ⟨y,z,hy,hz,h⟩ := hp a b
  have ey : f a = y := Classical.byContradiction fun hn => hu a ea ⟨_,_,hf a,hy,hn⟩
  have ez : f b = z := Classical.byContradiction fun hn => hu b eb ⟨_,_,hf b,hz,hn⟩
  rwa [ey, ez]

/-- Exactly one repeated neighbor color. Each other color can be
reached separately, but no one vertex works for all of them. -/
def H1 : Prop :=
  ∀ (k : ℕ), 7 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V), Critical G S k →
    ∀ v ∈ S, ∀ c : V → Fin k, ProperOn G (S.erase v) c → PairLinks G S v c →
    ∀ i, Repeated G S v c i → (∀ j, j ≠ i → ¬ Repeated G S v c j) →
    (∀ x, Port G S v c i x → ∃ j, j ≠ i ∧
      ∀ y, Port G S v c j y → ¬ Link G S v c i j x y) →
    ImmersesComplete G (k+1)

/-- At every vertex, every deletion coloring repeats at least two
neighbor colors and has pairwise links with no compatible choice. -/
def H2 : Prop :=
  ∀ (k : ℕ), 7 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V), Critical G S k →
    (∀ v ∈ S, ∀ c : V → Fin k, ProperOn G (S.erase v) c →
      PairLinks G S v c ∧ ¬ Compatible G S v c ∧
      ∃ i j, i ≠ j ∧ Repeated G S v c i ∧ Repeated G S v c j) →
    ImmersesComplete G (k+1)

theorem main : H1 → H2 → OMA.R_opg_coloring_and_immersion_R1.H2 := by
  classical
  intro single multiple t ht V _ G hχ
  cases t with
  | zero => omega
  | succ k =>
    have hk : 7 ≤ k := by omega
    let bad := (univ : Finset (Finset V)).filter
      (fun T => ¬ ∃ c : V → Fin k, ProperOn G T c)
    have hbad : (univ : Finset V) ∈ bad := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rintro ⟨c,hc⟩
      have hcol : G.Colorable k :=
        ⟨Coloring.mk c (fun {x y} hxy => hc x (mem_univ _) y (mem_univ _) hxy)⟩
      have hle := hχ.trans hcol.chromaticNumber_le
      have : k + 1 ≤ k := by exact_mod_cast hle
      omega
    obtain ⟨S,hS,hmin⟩ := exists_min_image bad Finset.card ⟨_,hbad⟩
    have hcrit : Critical G S k := by
      refine ⟨(mem_filter.mp hS).2, ?_⟩
      intro T hT
      by_contra hn
      exact (card_lt_card hT).not_ge (hmin T (mem_filter.mpr ⟨mem_univ _,hn⟩))
    by_contra hno
    refine hno (multiple k hk V G S hcrit ?_)
    intro v hv c hc
    have hp := pairLinks_of_critical hcrit hc
    have hfail : ¬ Compatible G S v c := fun h => hno (immerse_of_compatible hc h)
    refine ⟨hp,hfail,?_⟩
    by_contra hn
    have rep : ∃ i, Repeated G S v c i := by
      by_contra hnone
      let i : Fin k := ⟨0, by omega⟩
      obtain ⟨x,_,hx,_⟩ := hp i i
      refine hfail (compatible_at hp i (fun j _ r => hnone ⟨j,r⟩) x hx ?_)
      intro j _
      obtain ⟨a,b,ha,hb,hl⟩ := hp i j
      have e : a = x := Classical.byContradiction (fun h => hnone ⟨i,a,x,ha,hx,h⟩)
      subst a
      exact ⟨b,hb,hl⟩
    obtain ⟨i,hi⟩ := rep
    have only : ∀ j, j ≠ i → ¬ Repeated G S v c j :=
      fun j hji hj => hn ⟨j,i,hji,hj,hi⟩
    refine hno (single k hk V G S hcrit v hv c hc hp i hi only ?_)
    intro x hx
    by_contra! hgood
    exact hfail (compatible_at hp i only x hx hgood)

end OMA.R_opg_coloring_and_immersion_R1_H2_R3
