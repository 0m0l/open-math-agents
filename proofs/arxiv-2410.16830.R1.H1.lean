import OMAReductions.R_arxiv_2410_16830_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `OMA.R_arxiv_2410_16830_R1.H1`

We prove that for every nonnegative sequence `β : ℕ → ℝ` satisfying
`∀ δ > 0, ∀ᶠ n, β n ≤ δ * log n / n`, the diameter of the averaged random spanning tree
on `K_n` has exponent `1 / 2`: for every `ε > 0`, the averaged probability that
`n ^ (1 / 2 - ε) ≤ T.diam ≤ n ^ (1 / 2 + ε)` converges to `1` as `n → ∞`.

Structure of the proof:
1. Pitman forest-to-tree bijection for any acyclic graph `F` on a finite nonempty vertex set,
   yielding both Cayley's formula (`n * #{T | T.IsTree} = n ^ (n - 1)`) and Moon's
   path-containment formula (`n ^ k * #{T | T.IsTree ∧ P ≤ T} = (k + 1) * #{T | T.IsTree}`).
2. Uniform spanning tree diameter tail bounds:
   - Lower tail: `#{T | T.diam ≤ D} / #{T} ≤ (D + 1) ^ 2 / n` for `n ≥ 2`.
   - Upper tail: `#{T | L ≤ T.diam} / #{T} ≤ (L + 1) * n * exp (-L * (L + 1) / (2 * n))`
     for `1 ≤ L ≤ n - 1`.
3. Disorder reweighting on `[0, 1] ^ (Sym2 (Fin n))`: every tree has `n - 1` edges, so
   `exp (-β n * (n - 1)) ≤ treeWeight ≤ 1` pointwise on the unit cube, yielding
   `1 - exp (β n * (n - 1)) * (#{T | ¬ E T} / #{T}) ≤ avgProb ≤ 1`.
4. Asymptotic squeeze to `1` using `β n ≤ (ε' / 2) * log n / n` (where `ε' = min ε (1 / 4)`)
   and elementary polynomial/exponential decay bounds.
-/

namespace OMA.P_arxiv_2410_16830_R1_H1

open Filter MeasureTheory SimpleGraph
open scoped BigOperators Topology Classical

/-! ## Section 1: Pitman's Forest-to-Tree Bijection and Moon's Formula -/

section Pitman

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def edgesOf (G : SimpleGraph V) : Finset (Sym2 V) :=
  (Finset.univ : Finset (Sym2 V)).filter (· ∈ G.edgeSet)

omit [DecidableEq V] in
private lemma mem_edgesOf {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgesOf G ↔ e ∈ G.edgeSet := by
  simp [edgesOf]

omit [DecidableEq V] in
private lemma edgesOf_card_eq_edgeFinset (G : SimpleGraph V) :
    (edgesOf G).card = G.edgeFinset.card := by
  congr 1
  ext e
  simp [edgesOf, SimpleGraph.mem_edgeFinset]

omit [Fintype V] in
private lemma reachable_sup_edge_iff (G : SimpleGraph V) (a b u v : V) :
    (G ⊔ SimpleGraph.edge a b).Reachable u v ↔
      G.Reachable u v ∨
      (G.Reachable u a ∧ G.Reachable b v) ∨
      (G.Reachable u b ∧ G.Reachable a v) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl Reachable.rfl
    | @cons x y z hxy rest ih =>
      have hxy' : G.Adj x y ∨ (SimpleGraph.edge a b).Adj x y := hxy
      rcases hxy' with hG | hE
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hG.reachable.trans h1)
        · exact Or.inr (Or.inl ⟨hG.reachable.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hG.reachable.trans h1, h2⟩)
      · rw [SimpleGraph.edge_adj] at hE
        rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inl ⟨Reachable.rfl, h1⟩)
          · exact Or.inr (Or.inl ⟨Reachable.rfl, h2⟩)
          · exact Or.inl h2
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inr ⟨Reachable.rfl, h1⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨Reachable.rfl, h2⟩)
  · intro h
    have hle : G ≤ G ⊔ SimpleGraph.edge a b := le_sup_left
    have hre : (G ⊔ SimpleGraph.edge a b).Reachable a b := by
      by_cases hab : a = b
      · subst hab; exact Reachable.rfl
      · have hadj : (G ⊔ SimpleGraph.edge a b).Adj a b :=
          Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)
        exact hadj.reachable
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.mono hle
    · exact (h1.mono hle).trans (hre.trans (h2.mono hle))
    · exact (h1.mono hle).trans (hre.symm.trans (h2.mono hle))

/-- A finite set `R` is a root set (transversal) for `G` if every vertex is reachable in `G`
to a unique element of `R`. -/
private def IsRootSet (G : SimpleGraph V) (R : Finset V) : Prop :=
  ∀ u : V, ∃! r, r ∈ R ∧ G.Reachable u r

omit [Fintype V] [DecidableEq V] in
private lemma IsRootSet.eq_of_reachable {G : SimpleGraph V} {R : Finset V}
    (hR : IsRootSet G R) {r₁ r₂ : V} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (h : G.Reachable r₁ r₂) : r₁ = r₂ :=
  ((hR r₁).unique ⟨hr₁, Reachable.rfl⟩ ⟨hr₂, h⟩)

private lemma IsRootSet.card_eq_card_connectedComponent {G : SimpleGraph V} {R : Finset V}
    (hR : IsRootSet G R) : R.card = Fintype.card G.ConnectedComponent := by
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun r _ => G.connectedComponentMk r) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ heq
    exact hR.eq_of_reachable hr₁ hr₂ (ConnectedComponent.exact heq)
  · intro c _
    obtain ⟨u, rfl⟩ := c.exists_rep
    obtain ⟨r, ⟨hr, hur⟩, _⟩ := hR u
    exact ⟨r, hr, ConnectedComponent.sound hur.symm⟩

omit [Fintype V] [DecidableEq V] in
private lemma IsRootSet.connected_of_card_eq_one [Nonempty V] {G : SimpleGraph V} {R : Finset V}
    (hR : IsRootSet G R) (h1 : R.card = 1) : G.Connected := by
  obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp h1
  refine Connected.mk fun u v => ?_
  obtain ⟨r₁, ⟨hr₁, hu⟩, _⟩ := hR u
  obtain ⟨r₂, ⟨hr₂, hv⟩, _⟩ := hR v
  rw [Finset.mem_singleton] at hr₁ hr₂
  subst hr₁ hr₂
  exact hu.trans hv.symm

omit [Fintype V] in
private lemma IsRootSet.sup_edge {G : SimpleGraph V} {R : Finset V}
    (hR : IsRootSet G R) {x y : V} (hy : y ∈ R) (hnr : ¬ G.Reachable x y) :
    IsRootSet (G ⊔ SimpleGraph.edge x y) (R.erase y) := by
  have hxy_ne : x ≠ y := fun h => hnr (h ▸ Reachable.rfl)
  have hxy_adj : (G ⊔ SimpleGraph.edge x y).Adj x y :=
    Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hxy_ne⟩)
  obtain ⟨rx, ⟨hrx, hxr⟩, _⟩ := hR x
  have hrx_ne : rx ≠ y := fun h => hnr (h ▸ hxr)
  intro u
  obtain ⟨ru, ⟨hru, hur⟩, _⟩ := hR u
  have hex : ∃ r, r ∈ R.erase y ∧ (G ⊔ SimpleGraph.edge x y).Reachable u r := by
    by_cases hruy : ru = y
    · subst hruy
      refine ⟨rx, Finset.mem_erase.mpr ⟨hrx_ne, hrx⟩, ?_⟩
      exact (hur.mono le_sup_left).trans (hxy_adj.symm.reachable.trans (hxr.mono le_sup_left))
    · exact ⟨ru, Finset.mem_erase.mpr ⟨hruy, hru⟩, hur.mono le_sup_left⟩
  obtain ⟨r₀, hr₀⟩ := hex
  refine ⟨r₀, hr₀, ?_⟩
  rintro r ⟨hr, hur'⟩
  have hrr₀ : (G ⊔ SimpleGraph.edge x y).Reachable r r₀ := hur'.symm.trans hr₀.2
  rw [reachable_sup_edge_iff] at hrr₀
  have hr_mem : r ∈ R := Finset.mem_of_mem_erase hr
  have hr₀_mem : r₀ ∈ R := Finset.mem_of_mem_erase hr₀.1
  rcases hrr₀ with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
  · exact hR.eq_of_reachable hr_mem hr₀_mem h1
  · exact False.elim ((Finset.mem_erase.mp hr₀.1).1 (hR.eq_of_reachable hy hr₀_mem h2).symm)
  · exact False.elim ((Finset.mem_erase.mp hr).1 (hR.eq_of_reachable hr_mem hy h1))

private lemma exists_isRootSet (G : SimpleGraph V) : ∃ R : Finset V, IsRootSet G R := by
  let f : G.ConnectedComponent → V := fun c => c.nonempty_supp.some
  have hf : ∀ c : G.ConnectedComponent, G.connectedComponentMk (f c) = c := fun c =>
    c.nonempty_supp.some_mem
  refine ⟨Finset.univ.image f, fun u => ?_⟩
  refine ⟨f (G.connectedComponentMk u), ⟨Finset.mem_image_of_mem f (Finset.mem_univ _), ?_⟩, ?_⟩
  · exact ConnectedComponent.exact (hf (G.connectedComponentMk u)).symm
  · rintro r ⟨hr, hur⟩
    rcases Finset.mem_image.mp hr with ⟨c, -, rfl⟩
    have hc : c = G.connectedComponentMk u := by
      rw [← hf c]
      exact ConnectedComponent.sound hur.symm
    rw [hc]

private lemma card_filter_isRootSet (G : SimpleGraph V) :
    ((Finset.univ : Finset (Finset V)).filter (IsRootSet G)).card =
      ∏ c : G.ConnectedComponent,
        (Finset.univ.filter (fun v : V => G.connectedComponentMk v = c)).card := by
  let S : G.ConnectedComponent → Finset V :=
    fun c => Finset.univ.filter (fun v : V => G.connectedComponentMk v = c)
  rw [← Fintype.card_piFinset S]
  symm
  refine Finset.card_bij
    (fun (f : G.ConnectedComponent → V) _ => Finset.univ.image f)
    ?_ ?_ ?_
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun u => ?_⟩
    have hmem : ∀ c, G.connectedComponentMk (f c) = c := fun c => (Finset.mem_filter.mp (hf c)).2
    refine ⟨f (G.connectedComponentMk u),
      ⟨Finset.mem_image_of_mem f (Finset.mem_univ _),
        ConnectedComponent.exact (hmem (G.connectedComponentMk u)).symm⟩, ?_⟩
    rintro r ⟨hr, hur⟩
    rcases Finset.mem_image.mp hr with ⟨c, -, rfl⟩
    have hc : c = G.connectedComponentMk u := by
      rw [← hmem c]
      exact ConnectedComponent.sound hur.symm
    rw [hc]
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Fintype.mem_piFinset] at hf₁ hf₂
    funext c
    have hmem1 : G.connectedComponentMk (f₁ c) = c := (Finset.mem_filter.mp (hf₁ c)).2
    have hIn : f₁ c ∈ Finset.univ.image f₂ := heq ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ c)
    rcases Finset.mem_image.mp hIn with ⟨c', -, hc'⟩
    have hmem2 : G.connectedComponentMk (f₂ c') = c' := (Finset.mem_filter.mp (hf₂ c')).2
    have hcc : c' = c := by rw [← hmem2, hc', hmem1]
    rw [← hc', hcc]
  · intro R hR
    have hR' : IsRootSet G R := (Finset.mem_filter.mp hR).2
    let f : G.ConnectedComponent → V := fun c => (hR' c.nonempty_supp.some).choose
    have hf_spec : ∀ c, f c ∈ R ∧ G.Reachable c.nonempty_supp.some (f c) :=
      fun c => (hR' c.nonempty_supp.some).choose_spec.1
    have hf_comp : ∀ c, G.connectedComponentMk (f c) = c := fun c =>
      (ConnectedComponent.sound (hf_spec c).2.symm).trans c.nonempty_supp.some_mem
    refine ⟨f, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro c
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_comp c⟩
    · ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, rfl⟩
        exact (hf_spec c).1
      · intro hv
        refine ⟨G.connectedComponentMk v, ?_⟩
        have hreach : G.Reachable (G.connectedComponentMk v).nonempty_supp.some v :=
          ConnectedComponent.exact (G.connectedComponentMk v).nonempty_supp.some_mem
        exact (hR' (G.connectedComponentMk v).nonempty_supp.some).unique
          (hf_spec (G.connectedComponentMk v)) ⟨hv, hreach⟩

/-- A Pitman sequence of length `k` merges `k + 1` rooted forest components into a single
rooted spanning tree by successively attaching an arbitrary vertex `x` to an active root `y`
outside `x`'s component and deactivating `y`. -/
private def IsPitmanSeq : ∀ {k : ℕ}, SimpleGraph V → Finset V → (Fin k → V × V) → Prop
  | 0, _, R, _ => R.card = 1
  | _ + 1, G, R, s =>
      (s 0).2 ∈ R ∧ ¬ G.Reachable (s 0).1 (s 0).2 ∧
      IsPitmanSeq (G ⊔ SimpleGraph.edge (s 0).1 (s 0).2) (R.erase (s 0).2) (fun i => s i.succ)

private def finalGraph : ∀ {k : ℕ}, SimpleGraph V → (Fin k → V × V) → SimpleGraph V
  | 0, G, _ => G
  | _ + 1, G, s => finalGraph (G ⊔ SimpleGraph.edge (s 0).1 (s 0).2) (fun i => s i.succ)

private def finalRootSet : ∀ {k : ℕ}, Finset V → (Fin k → V × V) → Finset V
  | 0, R, _ => R
  | _ + 1, R, s => finalRootSet (R.erase (s 0).2) (fun i => s i.succ)

private lemma card_pitmanSeq :
    ∀ (k : ℕ) (G : SimpleGraph V) (R : Finset V),
      G.IsAcyclic → IsRootSet G R → R.card = k + 1 →
      ((Finset.univ : Finset (Fin k → V × V)).filter (IsPitmanSeq G R)).card =
        (Fintype.card V) ^ k * k.factorial
  | 0, G, R, _, _, hcard => by
    have hfilt : (Finset.univ : Finset (Fin 0 → V × V)).filter (IsPitmanSeq G R) = Finset.univ := by
      ext s
      simp [IsPitmanSeq, hcard]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | k + 1, G, R, hG, hR, hcard => by
    let steps : Finset (V × V) :=
      Finset.univ.filter (fun p : V × V => p.2 ∈ R ∧ ¬ G.Reachable p.1 p.2)
    have hsteps_card : steps.card = Fintype.card V * (k + 1) := by
      have hbij : steps.card =
          ((Finset.univ : Finset V).sigma
            (fun x => R.filter (fun y => ¬ G.Reachable x y))).card := by
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨-, hy, hnr⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hy, hnr⟩⟩
        · intro p₁ _ p₂ _ heq
          cases p₁; cases p₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          exact Prod.ext heq.1 heq.2
        · rintro ⟨x, y⟩ hxy
          rw [Finset.mem_sigma, Finset.mem_filter] at hxy
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.2.1, hxy.2.2⟩, rfl⟩
      rw [hbij, Finset.card_sigma]
      have hfiber : ∀ x : V, (R.filter (fun y => ¬ G.Reachable x y)).card = k + 1 := by
        intro x
        obtain ⟨rx, ⟨hrx, hxr⟩, huniq⟩ := hR x
        have heq : R.filter (fun y => ¬ G.Reachable x y) = R.erase rx := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hy, hnr⟩
            exact ⟨fun h => hnr (h ▸ hxr), hy⟩
          · rintro ⟨hne, hy⟩
            exact ⟨hy, fun h => hne (huniq y ⟨hy, h⟩)⟩
        rw [heq, Finset.card_erase_of_mem hrx, hcard]
        omega
      simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    let S := (Finset.univ : Finset (Fin (k + 1) → V × V)).filter (IsPitmanSeq G R)
    let T := steps.sigma (fun p =>
      (Finset.univ : Finset (Fin k → V × V)).filter
        (IsPitmanSeq (G ⊔ SimpleGraph.edge p.1 p.2) (R.erase p.2)))
    have hST : S.card = T.card := by
      symm
      refine Finset.card_bij (fun q _ => Fin.cons q.1 q.2) ?_ ?_ ?_
      · rintro ⟨p, rest⟩ hq
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [IsPitmanSeq, Fin.cons_zero, Fin.cons_succ]
        exact ⟨hq.1.2.1, hq.1.2.2, hq.2.2⟩
      · rintro ⟨p₁, r₁⟩ _ ⟨p₂, r₂⟩ _ heq
        have hp : p₁ = p₂ := by
          have := congrFun heq 0
          simpa using this
        subst hp
        have hr : r₁ = r₂ := by
          funext i
          have := congrFun heq i.succ
          simpa using this
        subst hr
        rfl
      · intro s hs
        rw [Finset.mem_filter] at hs
        have hstep : s 0 ∈ steps :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.1, hs.2.2.1⟩
        refine ⟨⟨s 0, fun i => s i.succ⟩, ?_, Fin.cons_self_tail s⟩
        rw [Finset.mem_sigma]
        exact ⟨hstep, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2⟩⟩
    rw [show ((Finset.univ : Finset (Fin (k + 1) → V × V)).filter (IsPitmanSeq G R)).card = S.card
      from rfl, hST, Finset.card_sigma]
    have hterm : ∀ p ∈ steps,
        ((Finset.univ : Finset (Fin k → V × V)).filter
          (IsPitmanSeq (G ⊔ SimpleGraph.edge p.1 p.2) (R.erase p.2))).card =
        (Fintype.card V) ^ k * k.factorial := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨-, hy, hnr⟩
      refine card_pitmanSeq k (G ⊔ SimpleGraph.edge p.1 p.2) (R.erase p.2)
        (hG.sup_edge_of_not_reachable hnr) (hR.sup_edge hy hnr) ?_
      rw [Finset.card_erase_of_mem hy, hcard]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hsteps_card, Nat.factorial_succ]
    ring

omit [Fintype V] in
private lemma finalGraph_spec [Nonempty V] :
    ∀ {k : ℕ} (G : SimpleGraph V) (R : Finset V) (s : Fin k → V × V),
      G.IsAcyclic → IsRootSet G R → IsPitmanSeq G R s →
      (finalGraph G s).IsTree ∧ G ≤ finalGraph G s ∧
        IsRootSet (finalGraph G s) (finalRootSet R s) ∧ (finalRootSet R s).card = 1
  | 0, G, R, _, hG, hR, hs => by
    have hcard : R.card = 1 := hs
    exact ⟨⟨hR.connected_of_card_eq_one hcard, hG⟩, le_rfl, hR, hcard⟩
  | k + 1, G, R, s, hG, hR, hs => by
    rcases hs with ⟨hy, hnr, hrest⟩
    have hih := finalGraph_spec (G ⊔ SimpleGraph.edge (s 0).1 (s 0).2) (R.erase (s 0).2)
      (fun i => s i.succ) (hG.sup_edge_of_not_reachable hnr) (hR.sup_edge hy hnr) hrest
    exact ⟨hih.1, le_sup_left.trans hih.2.1, hih.2.2.1, hih.2.2.2⟩

private lemma finalGraph_edges :
    ∀ {k : ℕ} (G : SimpleGraph V) (R : Finset V) (s : Fin k → V × V),
      IsPitmanSeq G R s →
      edgesOf (finalGraph G s) =
        edgesOf G ∪ Finset.univ.image (fun i : Fin k => s((s i).1, (s i).2)) ∧
      (∀ i : Fin k, s((s i).1, (s i).2) ∉ edgesOf G) ∧
      Function.Injective (fun i : Fin k => s((s i).1, (s i).2))
  | 0, G, _, _, _ => by
    refine ⟨?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    simp [finalGraph]
  | k + 1, G, R, s, hs => by
    rcases hs with ⟨_, hnr, hrest⟩
    have hne : (s 0).1 ≠ (s 0).2 := fun h => hnr (h ▸ Reachable.rfl)
    have hnotG : s((s 0).1, (s 0).2) ∉ edgesOf G := by
      rw [mem_edgesOf, SimpleGraph.mem_edgeSet]
      exact fun hadj => hnr hadj.reachable
    have hG'edges : edgesOf (G ⊔ SimpleGraph.edge (s 0).1 (s 0).2) =
        insert s((s 0).1, (s 0).2) (edgesOf G) := by
      ext e
      simp only [mem_edgesOf, SimpleGraph.edgeSet_sup,
        SimpleGraph.edgeSet_edge_of_ne hne, Set.mem_union, Set.mem_singleton_iff,
        Finset.mem_insert]
      tauto
    have hih := finalGraph_edges (G ⊔ SimpleGraph.edge (s 0).1 (s 0).2) (R.erase (s 0).2)
      (fun i => s i.succ) hrest
    refine ⟨?_, ?_, ?_⟩
    · change edgesOf (finalGraph (G ⊔ SimpleGraph.edge (s 0).1 (s 0).2) (fun i => s i.succ)) = _
      rw [hih.1, hG'edges]
      ext e
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ((rfl | hGmem) | ⟨i, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl hGmem
        · exact Or.inr ⟨i.succ, rfl⟩
      · rintro (hGmem | ⟨i, rfl⟩)
        · exact Or.inl (Or.inr hGmem)
        · refine Fin.cases ?_ ?_ i
          · exact Or.inl (Or.inl rfl)
          · intro j; exact Or.inr ⟨j, rfl⟩
    · intro i
      refine Fin.cases hnotG (fun j => ?_) i
      have hnotG' := hih.2.1 j
      rw [hG'edges, Finset.mem_insert, not_or] at hnotG'
      exact hnotG'.2
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro _; rfl
      · intro j' hij'
        have hnotG' := hih.2.1 j'
        rw [hG'edges, Finset.mem_insert, not_or] at hnotG'
        exact False.elim (hnotG'.1 hij'.symm)
      · intro i' hij'
        have hnotG' := hih.2.1 i'
        rw [hG'edges, Finset.mem_insert, not_or] at hnotG'
        exact False.elim (hnotG'.1 hij')
      · intro i' j' hij'
        exact congrArg Fin.succ (hih.2.2 hij')

omit [Fintype V] in
private lemma finalRootSet_reconstruct :
    ∀ {k : ℕ} (G : SimpleGraph V) (R : Finset V) (s : Fin k → V × V),
      IsPitmanSeq G R s →
      R = finalRootSet R s ∪ Finset.univ.image (fun i : Fin k => (s i).2)
  | 0, _, R, _, _ => by simp [finalRootSet]
  | k + 1, G, R, s, hs => by
    rcases hs with ⟨hy, _, hrest⟩
    have hih := finalRootSet_reconstruct (G ⊔ SimpleGraph.edge (s 0).1 (s 0).2) (R.erase (s 0).2)
      (fun i => s i.succ) hrest
    calc
      R = insert (s 0).2 (R.erase (s 0).2) := (Finset.insert_erase hy).symm
      _ = insert (s 0).2 (finalRootSet (R.erase (s 0).2) (fun i => s i.succ) ∪
            Finset.univ.image (fun i : Fin k => (s i.succ).2)) :=
          congrArg (insert (s 0).2) hih
      _ = finalRootSet R s ∪ Finset.univ.image (fun i : Fin (k + 1) => (s i).2) := by
        ext v
        simp only [finalRootSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | hfin | ⟨j, rfl⟩)
          · exact Or.inr ⟨0, rfl⟩
          · exact Or.inl hfin
          · exact Or.inr ⟨j.succ, rfl⟩
        · rintro (hfin | ⟨i, rfl⟩)
          · exact Or.inr (Or.inl hfin)
          · refine Fin.cases (Or.inl rfl) (fun j => Or.inr (Or.inr ⟨j, rfl⟩)) i

omit [Fintype V] in
private lemma noPathToRoots_preserved :
    ∀ {k : ℕ} (G : SimpleGraph V) (R : Finset V) (s : Fin k → V × V) (x y : V),
      G.IsAcyclic → IsRootSet G R → IsPitmanSeq G R s →
      s(x, y) ∈ G.edgeSet →
      (∀ r ∈ R, ¬ (G.deleteEdges {s(x, y)}).Reachable y r) →
      ∀ r ∈ finalRootSet R s, ¬ ((finalGraph G s).deleteEdges {s(x, y)}).Reachable y r
  | 0, _, _, _, _, _, _, _, _, _, hno => hno
  | k + 1, G, R, s, x, y, hG, hR, hs, hxyG, hno => by
    rcases hs with ⟨hy', hnr', hrest⟩
    let x' := (s 0).1
    let y' := (s 0).2
    have hne_edge : s(x', y') ≠ s(x, y) := by
      intro heq
      have hmem : s(x', y') ∈ G.edgeSet := heq ▸ hxyG
      exact hnr' hmem.reachable
    have hdel_sup :
        ((G ⊔ SimpleGraph.edge x' y').deleteEdges {s(x, y)}) =
        (G.deleteEdges {s(x, y)}) ⊔ SimpleGraph.edge x' y' := by
      ext u v
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hGuv | ⟨huv, hne⟩, hne_e⟩
        · exact Or.inl ⟨hGuv, hne_e⟩
        · exact Or.inr ⟨huv, hne⟩
      · rintro (⟨hGuv, hne_e⟩ | ⟨huv, hne⟩)
        · exact ⟨Or.inl hGuv, hne_e⟩
        · refine ⟨Or.inr ⟨huv, hne⟩, ?_⟩
          intro heq
          apply hne_edge
          rw [← heq]
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
    have hno' : ∀ r ∈ R.erase y',
        ¬ ((G ⊔ SimpleGraph.edge x' y').deleteEdges {s(x, y)}).Reachable y r := by
      intro r hr hreach
      rw [hdel_sup, reachable_sup_edge_iff] at hreach
      have hrR : r ∈ R := Finset.mem_of_mem_erase hr
      have hr_ne : r ≠ y' := (Finset.mem_erase.mp hr).1
      rcases hreach with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hno r hrR h1
      · have h2G : G.Reachable y' r := h2.mono (SimpleGraph.deleteEdges_le _)
        exact hr_ne (hR.eq_of_reachable hy' hrR h2G).symm
      · exact hno y' hy' h1
    have hxyG' : s(x, y) ∈ (G ⊔ SimpleGraph.edge x' y').edgeSet :=
      SimpleGraph.edgeSet_mono le_sup_left hxyG
    exact noPathToRoots_preserved (G ⊔ SimpleGraph.edge x' y') (R.erase y')
      (fun i => s i.succ) x y (hG.sup_edge_of_not_reachable hnr') (hR.sup_edge hy' hnr')
      hrest hxyG' hno'

omit [Fintype V] in
private lemma dist_orient_of_not_reachable_deleteEdge {T : SimpleGraph V} (hT : T.IsTree)
    {v₀ x y : V} (hadj : T.Adj x y)
    (hsep : ¬ (T.deleteEdges {s(x, y)}).Reachable y v₀) :
    T.dist v₀ y = T.dist v₀ x + 1 := by
  rcases hT.dist_eq_dist_add_one_of_adj v₀ hadj with hbad | hgood
  · exfalso
    obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist v₀ y
    have hnot_edge : s(x, y) ∉ p.edges := by
      intro hmem
      have hx_supp : x ∈ p.support := p.fst_mem_support_of_mem_edges hmem
      have hxy_ne : x ≠ y := hadj.ne
      have hlt : (p.takeUntil x hx_supp).length < p.length :=
        p.length_takeUntil_lt_length hx_supp hxy_ne
      have hle : T.dist v₀ x ≤ (p.takeUntil x hx_supp).length :=
        SimpleGraph.dist_le (p.takeUntil x hx_supp)
      omega
    have hwalk_del : (T.deleteEdges {s(x, y)}).Walk v₀ y :=
      p.transfer (T.deleteEdges {s(x, y)}) (fun e he => by
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨p.edges_subset_edgeSet he, fun h => hnot_edge (h ▸ he)⟩)
    exact hsep hwalk_del.reachable.symm
  · exact hgood

omit [Fintype V] in
private lemma pitman_dist_orient [Nonempty V] :
    ∀ {k : ℕ} (G : SimpleGraph V) (R : Finset V) (s : Fin k → V × V),
      G.IsAcyclic → IsRootSet G R → IsPitmanSeq G R s →
      ∀ v₀ ∈ finalRootSet R s, ∀ i : Fin k,
        (finalGraph G s).dist v₀ (s i).2 = (finalGraph G s).dist v₀ (s i).1 + 1
  | 0, _, _, _, _, _, _, _, _, i => Fin.elim0 i
  | k + 1, G, R, s, hG, hR, hs, v₀, hv₀, i => by
    rcases hs with ⟨hy, hnr, hrest⟩
    let G' := G ⊔ SimpleGraph.edge (s 0).1 (s 0).2
    let R' := R.erase (s 0).2
    have hG' : G'.IsAcyclic := hG.sup_edge_of_not_reachable hnr
    have hR' : IsRootSet G' R' := hR.sup_edge hy hnr
    refine Fin.cases ?_ ?_ i
    · have hne : (s 0).1 ≠ (s 0).2 := fun h => hnr (h ▸ Reachable.rfl)
      have hadjG' : G'.Adj (s 0).1 (s 0).2 :=
        Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
      have hspec := finalGraph_spec G' R' (fun j => s j.succ) hG' hR' hrest
      have hdel_eq : G'.deleteEdges {s((s 0).1, (s 0).2)} = G := by
        ext u v
        simp only [G', SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨hGuv | ⟨huv, _⟩, hne_e⟩
          · exact hGuv
          · exfalso
            apply hne_e
            rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
        · intro hGuv
          refine ⟨Or.inl hGuv, ?_⟩
          intro heq
          have hmem : s((s 0).1, (s 0).2) ∈ G.edgeSet := heq ▸ hGuv
          exact hnr hmem.reachable
      have hno0 : ∀ r ∈ R', ¬ (G'.deleteEdges {s((s 0).1, (s 0).2)}).Reachable (s 0).2 r := by
        intro r hr hreach
        rw [hdel_eq] at hreach
        have hr_ne : r ≠ (s 0).2 := (Finset.mem_erase.mp hr).1
        exact hr_ne (hR.eq_of_reachable hy (Finset.mem_of_mem_erase hr) hreach).symm
      have hsep := noPathToRoots_preserved G' R' (fun j => s j.succ) (s 0).1 (s 0).2
        hG' hR' hrest hadjG' hno0 v₀ hv₀
      exact dist_orient_of_not_reachable_deleteEdge hspec.1 (hspec.2.1 hadjG') hsep
    · intro j
      exact pitman_dist_orient G' R' (fun m => s m.succ) hG' hR' hrest v₀ hv₀ j

omit [Fintype V] in
private lemma unique_parent_in_tree {T : SimpleGraph V} (hT : T.IsTree) {v₀ x₁ x₂ y : V}
    (h1 : T.Adj x₁ y) (h2 : T.Adj x₂ y)
    (hd1 : T.dist v₀ y = T.dist v₀ x₁ + 1) (hd2 : T.dist v₀ y = T.dist v₀ x₂ + 1) :
    x₁ = x₂ := by
  obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist v₀ y
  have hmem : ∀ x, T.Adj x y → T.dist v₀ y = T.dist v₀ x + 1 → x ∈ p.support := by
    intro x hxy hdx
    obtain ⟨px, hpx, hpx_len⟩ := hT.connected.exists_path_of_dist v₀ x
    have hy_not : y ∉ px.support := by
      intro hys
      have hle : T.dist v₀ y ≤ (px.takeUntil y hys).length := SimpleGraph.dist_le _
      have hle2 : (px.takeUntil y hys).length ≤ px.length := px.length_takeUntil_le_length hys
      omega
    have hpath : (px.concat hxy).IsPath := hpx.concat hy_not hxy
    have heq : px.concat hxy = p := (hT.existsUnique_path v₀ y).unique hpath hp
    rw [← heq]
    exact px.support_subset_support_concat hxy px.end_mem_support
  have hx1 := hT.isAcyclic.eq_penultimate_of_adj_end hp h1.symm (hmem x₁ h1 hd1)
  have hx2 := hT.isAcyclic.eq_penultimate_of_adj_end hp h2.symm (hmem x₂ h2 hd2)
  exact hx1.trans hx2.symm

omit [DecidableEq V] in
private lemma exists_oriented_endpoints {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    {e : Sym2 V} (he : e ∈ edgesOf T) :
    ∃ x y : V, s(x, y) = e ∧ T.Adj x y ∧ T.dist v₀ y = T.dist v₀ x + 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : T.Adj a b := mem_edgesOf.mp he
    rcases hT.dist_eq_dist_add_one_of_adj v₀ hab with h1 | h2
    · exact ⟨b, a, Sym2.eq_swap, hab.symm, h1⟩
    · exact ⟨a, b, rfl, hab, h2⟩

private lemma isRootSet_of_tree_sdiff {T G : SimpleGraph V} (hT : T.IsTree) (hGT : G ≤ T)
    (v₀ : V) {k : ℕ} (s : Fin k → V × V)
    (hspec : ∀ i : Fin k, T.Adj (s i).1 (s i).2 ∧ T.dist v₀ (s i).2 = T.dist v₀ (s i).1 + 1)
    (himg : Finset.univ.image (fun i => s((s i).1, (s i).2)) = edgesOf T \ edgesOf G) :
    IsRootSet G (insert v₀ (Finset.univ.image (fun i => (s i).2))) := by
  let R := insert v₀ (Finset.univ.image (fun i => (s i).2))
  intro u
  have hex : ∃ r, r ∈ R ∧ G.Reachable u r := by
    let Su := Finset.univ.filter (fun w : V => G.Reachable u w)
    have hSu_ne : Su.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.rfl⟩⟩
    obtain ⟨w, hw_mem, hw_min⟩ := Su.exists_min_image (fun x => T.dist v₀ x) hSu_ne
    have huw : G.Reachable u w := (Finset.mem_filter.mp hw_mem).2
    by_cases hwv : w = v₀
    · exact ⟨w, hwv ▸ Finset.mem_insert_self v₀ _, huw⟩
    · obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist v₀ w
      have hp_pos : 0 < p.length := by
        rw [hp_len]
        exact hT.connected.pos_dist_of_ne (Ne.symm hwv)
      let x := p.getVert (p.length - 1)
      have hxw_adj : T.Adj x w := by
        have h1 : T.Adj (p.getVert (p.length - 1)) (p.getVert (p.length - 1 + 1)) :=
          p.adj_getVert_succ (by omega)
        have h2 : p.getVert (p.length - 1 + 1) = w := by
          rw [Nat.sub_add_cancel hp_pos, p.getVert_length]
        rwa [h2] at h1
      have hx_dist : T.dist v₀ x < T.dist v₀ w := by
        have hx_supp : x ∈ p.support := p.getVert_mem_support (p.length - 1)
        have hlt := p.length_takeUntil_lt_length hx_supp hxw_adj.ne
        have hle := SimpleGraph.dist_le (p.takeUntil x hx_supp)
        omega
      have hdist_step : T.dist v₀ w = T.dist v₀ x + 1 := by
        rcases hT.dist_eq_dist_add_one_of_adj v₀ hxw_adj with h1 | h2
        · omega
        · exact h2
      have hnotG : ¬ G.Adj x w := by
        intro hGadj
        have hx_Su : x ∈ Su :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw.trans hGadj.symm.reachable⟩
        have := hw_min x hx_Su
        omega
      have he_sdiff : s(x, w) ∈ edgesOf T \ edgesOf G := by
        rw [Finset.mem_sdiff, mem_edgesOf, mem_edgesOf]
        exact ⟨hxw_adj, hnotG⟩
      rw [← himg, Finset.mem_image] at he_sdiff
      obtain ⟨i, -, hi_eq⟩ := he_sdiff
      have hsi_dist : T.dist v₀ (s i).2 = T.dist v₀ (s i).1 + 1 := (hspec i).2
      rw [Sym2.eq_iff] at hi_eq
      have hw_eq : (s i).2 = w := by
        rcases hi_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exfalso; rw [h1, h2] at hsi_dist; omega
      refine ⟨w, ?_, huw⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hw_eq⟩)
  obtain ⟨r₀, hr₀⟩ := hex
  refine ⟨r₀, hr₀, ?_⟩
  rintro r₁ ⟨hr₁, hur₁⟩
  by_contra hne
  have hreach : G.Reachable r₁ r₀ := hur₁.symm.trans hr₀.2
  have hcontra : ∀ a b : V, a ∈ R → b ∈ R → a ≠ b → G.Reachable a b →
      T.dist v₀ a ≤ T.dist v₀ b → False := by
    intro a b _ hb hab hGab hle
    have hb_ne_v0 : b ≠ v₀ := by
      intro hbv0
      rw [hbv0, SimpleGraph.dist_self] at hle
      have hd0 : T.dist v₀ a = 0 := by omega
      exact hab (((hT.connected.dist_eq_zero_iff).mp hd0).symm.trans hbv0.symm)
    have hb_img : b ∈ Finset.univ.image (fun i => (s i).2) := by
      rcases Finset.mem_insert.mp hb with h | h
      · exact False.elim (hb_ne_v0 h)
      · exact h
    rcases Finset.mem_image.mp hb_img with ⟨i, -, hbi⟩
    let xi := (s i).1
    have hxi_adj : T.Adj xi b := hbi ▸ (hspec i).1
    have hxi_dist : T.dist v₀ b = T.dist v₀ xi + 1 := hbi ▸ (hspec i).2
    have hei_notG : s(xi, b) ∉ G.edgeSet := by
      have hm : s(xi, b) ∈ edgesOf T \ edgesOf G := by
        rw [← himg]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [← hbi]⟩
      exact (mem_edgesOf.not.mp (Finset.mem_sdiff.mp hm).2)
    obtain ⟨pa, hpa_path, hpa_len⟩ := hT.connected.exists_path_of_dist v₀ a
    obtain ⟨q⟩ := hGab
    let qT : T.Walk a b := q.mapLe hGT
    let pb := (pa.append qT).toPath
    obtain ⟨px, hpx_path, hpx_len⟩ := hT.connected.exists_path_of_dist v₀ xi
    have hb_not_px : b ∉ px.support := by
      intro hbs
      have h1 := SimpleGraph.dist_le (px.takeUntil b hbs)
      have h2 := px.length_takeUntil_le_length hbs
      omega
    have hpb_eq : (pb : T.Walk v₀ b) = px.concat hxi_adj :=
      (hT.existsUnique_path v₀ b).unique pb.isPath (hpx_path.concat hb_not_px hxi_adj)
    have hmem_pb : s(xi, b) ∈ (pb : T.Walk v₀ b).edges := by
      rw [hpb_eq, SimpleGraph.Walk.edges_concat]
      simp
    have hmem_app : s(xi, b) ∈ (pa.append qT).edges :=
      SimpleGraph.Walk.edges_toPath_subset_edges (pa.append qT) hmem_pb
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at hmem_app
    have hnot_qT : s(xi, b) ∉ qT.edges := by
      intro hmq
      have : s(xi, b) ∈ q.edges := by simpa [qT] using hmq
      exact hei_notG (q.edges_subset_edgeSet this)
    have hmem_pa : s(xi, b) ∈ pa.edges := hmem_app.resolve_right hnot_qT
    have hb_supp : b ∈ pa.support := pa.snd_mem_support_of_mem_edges hmem_pa
    have hlt := pa.length_takeUntil_lt_length hb_supp hab.symm
    have hdist_lt := SimpleGraph.dist_le (pa.takeUntil b hb_supp)
    omega
  rcases le_total (T.dist v₀ r₁) (T.dist v₀ r₀) with hle | hle
  · exact hcontra r₁ r₀ hr₁ hr₀.1 hne hreach hle
  · exact hcontra r₀ r₁ hr₀.1 hr₁ (Ne.symm hne) hreach.symm hle

private lemma exists_pitmanSeq_of_tree {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V) :
    ∀ {k : ℕ} (G : SimpleGraph V) (e_seq : Fin k → Sym2 V),
      G ≤ T → Function.Injective e_seq →
      Finset.univ.image e_seq = edgesOf T \ edgesOf G →
      ∃ (R : Finset V) (s : Fin k → V × V),
        IsRootSet G R ∧ IsPitmanSeq G R s ∧
        finalGraph G s = T ∧ finalRootSet R s = {v₀} ∧
        (∀ i : Fin k, s((s i).1, (s i).2) = e_seq i)
  | 0, G, e_seq, hGT, _, himg => by
    have hGeq : G = T := by
      ext u v
      constructor
      · exact fun h => hGT h
      · intro huv
        by_contra hn
        have hmem : s(u, v) ∈ edgesOf T \ edgesOf G := by
          rw [Finset.mem_sdiff, mem_edgesOf, mem_edgesOf]
          exact ⟨huv, hn⟩
        rw [← himg] at hmem
        simp at hmem
    subst hGeq
    refine ⟨{v₀}, fun i => Fin.elim0 i, ?_, ?_, rfl, rfl, fun i => Fin.elim0 i⟩
    · intro u
      exact ⟨v₀, ⟨Finset.mem_singleton_self _, hT.connected u v₀⟩,
        fun r ⟨hr, _⟩ => Finset.mem_singleton.mp hr⟩
    · simp [IsPitmanSeq]
  | k + 1, G, e_seq, hGT, hinj, himg => by
    have : Nonempty V := ⟨v₀⟩
    have he_mem : ∀ i : Fin (k + 1), e_seq i ∈ edgesOf T := by
      intro i
      have h1 : e_seq i ∈ edgesOf T \ edgesOf G := by
        rw [← himg]
        exact Finset.mem_image_of_mem e_seq (Finset.mem_univ i)
      exact (Finset.mem_sdiff.mp h1).1
    choose xfn yfn hxy_eq hxy_adj hxy_dist using fun i => exists_oriented_endpoints hT v₀ (he_mem i)
    let s : Fin (k + 1) → V × V := fun i => (xfn i, yfn i)
    let R : Finset V := insert v₀ (Finset.univ.image (fun i => (s i).2))
    have hR : IsRootSet G R :=
      isRootSet_of_tree_sdiff hT hGT v₀ s (fun i => ⟨hxy_adj i, hxy_dist i⟩)
        (by convert himg using 1; ext e; simp [s, hxy_eq])
    have hy0_mem : yfn 0 ∈ R :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    have hnotG0 : ¬ G.Adj (xfn 0) (yfn 0) := by
      have h1 : e_seq 0 ∈ edgesOf T \ edgesOf G := by
        rw [← himg]
        exact Finset.mem_image_of_mem e_seq (Finset.mem_univ 0)
      rw [← hxy_eq 0, Finset.mem_sdiff, mem_edgesOf, mem_edgesOf] at h1
      exact h1.2
    have hnr0 : ¬ G.Reachable (xfn 0) (yfn 0) := by
      rintro ⟨q⟩
      let qT : T.Walk (xfn 0) (yfn 0) := q.mapLe hGT
      let p1 : T.Walk (xfn 0) (yfn 0) := Walk.cons (hxy_adj 0) Walk.nil
      have hp1 : p1.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [(hxy_adj 0).ne])
      have hEq : (qT.toPath : T.Walk (xfn 0) (yfn 0)) = p1 :=
        (hT.existsUnique_path (xfn 0) (yfn 0)).unique qT.toPath.isPath hp1
      have hmem : s(xfn 0, yfn 0) ∈ (qT.toPath : T.Walk (xfn 0) (yfn 0)).edges := by
        rw [hEq]; simp [p1]
      have hmem' : s(xfn 0, yfn 0) ∈ qT.edges := Walk.edges_toPath_subset_edges qT hmem
      have hmem_q : s(xfn 0, yfn 0) ∈ q.edges := by simpa [qT] using hmem'
      exact hnotG0 (q.edges_subset_edgeSet hmem_q)
    have hG'le : G ⊔ SimpleGraph.edge (xfn 0) (yfn 0) ≤ T := by
      refine sup_le hGT ?_
      intro u v huv
      rw [SimpleGraph.edge_adj] at huv
      rcases huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy_adj 0
      · exact (hxy_adj 0).symm
    have hG'sdiff : Finset.univ.image (fun i : Fin k => e_seq i.succ) =
        edgesOf T \ edgesOf (G ⊔ SimpleGraph.edge (xfn 0) (yfn 0)) := by
      have hne0 : xfn 0 ≠ yfn 0 := (hxy_adj 0).ne
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
        mem_edgesOf, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne hne0,
        Set.mem_union, Set.mem_singleton_iff, not_or]
      constructor
      · rintro ⟨j, rfl⟩
        have h1 : e_seq j.succ ∈ edgesOf T \ edgesOf G := by
          rw [← himg]; exact Finset.mem_image_of_mem e_seq (Finset.mem_univ _)
        rw [Finset.mem_sdiff, mem_edgesOf, mem_edgesOf] at h1
        refine ⟨h1.1, h1.2, ?_⟩
        intro heq
        rw [hxy_eq 0] at heq
        exact Fin.succ_ne_zero j (hinj heq)
      · rintro ⟨hTmem, hGnot, hne_e0⟩
        have h1 : e ∈ edgesOf T \ edgesOf G := by
          rw [Finset.mem_sdiff, mem_edgesOf, mem_edgesOf]
          exact ⟨hTmem, hGnot⟩
        rw [← himg, Finset.mem_image] at h1
        obtain ⟨i, -, rfl⟩ := h1
        revert hne_e0
        refine Fin.cases ?_ (fun j _ => ⟨j, rfl⟩) i
        intro hne_e0
        exact False.elim (hne_e0 (hxy_eq 0).symm)
    obtain ⟨R', s', hR', hpit', hfinG', hfinR', hedges'⟩ :=
      exists_pitmanSeq_of_tree hT v₀ (G ⊔ SimpleGraph.edge (xfn 0) (yfn 0))
        (fun i => e_seq i.succ) hG'le (fun i j hij => Fin.succ_injective _ (hinj hij)) hG'sdiff
    have hR'_eq : R' = R.erase (yfn 0) := by
      have h1 : ∀ i : Fin k, s((s' i).1, (s' i).2) = s(xfn i.succ, yfn i.succ) := fun i =>
        (hedges' i).trans (hxy_eq i.succ).symm
      have hv0_mem : v₀ ∈ finalRootSet R' s' := hfinR' ▸ Finset.mem_singleton_self v₀
      have hdist' : ∀ i : Fin k, T.dist v₀ (s' i).2 = T.dist v₀ (s' i).1 + 1 := by
        intro i
        have hd := pitman_dist_orient (G ⊔ SimpleGraph.edge (xfn 0) (yfn 0)) R' s'
          (hT.isAcyclic.anti hG'le) hR' hpit' v₀ hv0_mem i
        rwa [hfinG'] at hd
      have hs'_snd : ∀ i : Fin k, (s' i).2 = yfn i.succ := by
        intro i
        have hEq := h1 i
        rw [Sym2.eq_iff] at hEq
        have hd1 := hdist' i
        have hd2 := hxy_dist i.succ
        rcases hEq with ⟨_, h2⟩ | ⟨h1', h2'⟩
        · exact h2
        · exfalso; rw [h1', h2'] at hd1; omega
      have hrecon := finalRootSet_reconstruct (G ⊔ SimpleGraph.edge (xfn 0) (yfn 0)) R' s' hpit'
      rw [hfinR'] at hrecon
      rw [hrecon]
      ext v
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_erase, R, Finset.mem_insert, s]
      constructor
      · rintro (rfl | ⟨j, rfl⟩)
        · refine ⟨?_, Or.inl rfl⟩
          intro heq
          have hd0 := hxy_dist 0
          rw [← heq, SimpleGraph.dist_self] at hd0
          omega
        · rw [hs'_snd j]
          refine ⟨?_, Or.inr ⟨j.succ, rfl⟩⟩
          intro hy_eq
          have hx_eq : xfn j.succ = xfn 0 :=
            unique_parent_in_tree hT (hy_eq ▸ hxy_adj j.succ) (hxy_adj 0)
              (hy_eq ▸ hxy_dist j.succ) (hxy_dist 0)
          have he_eq : e_seq j.succ = e_seq 0 := by
            rw [← hxy_eq j.succ, ← hxy_eq 0, hx_eq, hy_eq]
          exact Fin.succ_ne_zero j (hinj he_eq)
      · rintro ⟨hvne, rfl | ⟨i, rfl⟩⟩
        · exact Or.inl rfl
        · refine Fin.cases (fun h => False.elim (h rfl)) (fun j _ => Or.inr ⟨j, hs'_snd j⟩) i hvne
    refine ⟨R, Fin.cons (xfn 0, yfn 0) s', hR, ?_, ?_, ?_, ?_⟩
    · simp only [IsPitmanSeq, Fin.cons_zero, Fin.cons_succ]
      exact ⟨hy0_mem, hnr0, hR'_eq ▸ hpit'⟩
    · simp only [finalGraph, Fin.cons_zero, Fin.cons_succ]
      exact hfinG'
    · simp only [finalRootSet, Fin.cons_zero, Fin.cons_succ]
      exact hR'_eq ▸ hfinR'
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [hxy_eq 0]
      · intro j
        simp [hedges' j]

private lemma card_bijections_fin_to_finset {α : Type*} [DecidableEq α] [Fintype α]
    {k : ℕ} (E : Finset α) (hE : E.card = k) :
    ((Finset.univ : Finset (Fin k → α)).filter
      (fun f => Function.Injective f ∧ Finset.univ.image f = E)).card = k.factorial := by
  have hecard : Fintype.card E = k := by rw [Fintype.card_coe, hE]
  let e : Fin k ≃ E := (Fintype.equivFinOfCardEq hecard).symm
  have hperm : k.factorial = (Finset.univ : Finset (Equiv.Perm (Fin k))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hperm]
  symm
  refine Finset.card_bij (fun (σ : Equiv.Perm (Fin k)) _ => fun i => (e (σ i)).1) ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i j hij
      exact σ.injective (e.injective (Subtype.ext hij))
    · ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e (σ i)).2
      · intro ha
        exact ⟨σ.symm (e.symm ⟨a, ha⟩), by simp⟩
  · intro σ₁ _ σ₂ _ heq
    exact Equiv.ext fun i => e.injective (Subtype.ext (congrFun heq i))
  · intro f hf
    rcases Finset.mem_filter.mp hf with ⟨-, hfinj, hfimg⟩
    have hfmem : ∀ i, f i ∈ E := fun i => hfimg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
    let g : Fin k → Fin k := fun i => e.symm ⟨f i, hfmem i⟩
    have hginj : Function.Injective g := fun i j hij => by
      have h1 : (⟨f i, hfmem i⟩ : E) = ⟨f j, hfmem j⟩ := e.symm.injective hij
      exact hfinj (congrArg Subtype.val h1)
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    funext i
    change (e (e.symm ⟨f i, hfmem i⟩)).1 = f i
    simp

/-- Pitman's forest-to-tree formula: for any acyclic graph `F` on a finite nonempty vertex set `V`,
`|V| * #{T spanning tree | F ≤ T} = (∏ c, |c|) * |V| ^ (r - 1)`, where `r` is the number of
connected components of `F`. -/
private theorem pitman_moon_formula [Nonempty V] (F : SimpleGraph V) (hF : F.IsAcyclic) :
    Fintype.card V *
      ((Finset.univ : Finset (SimpleGraph V)).filter (fun T => T.IsTree ∧ F ≤ T)).card =
      (∏ c : F.ConnectedComponent,
        (Finset.univ.filter (fun v : V => F.connectedComponentMk v = c)).card) *
        (Fintype.card V) ^ (Fintype.card F.ConnectedComponent - 1) := by
  have hcomp_pos : 1 ≤ Fintype.card F.ConnectedComponent := by
    have : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk Classical.ofNonempty⟩
    exact Fintype.card_pos
  set k := Fintype.card F.ConnectedComponent - 1
  have hk_add : k + 1 = Fintype.card F.ConnectedComponent := Nat.sub_add_cancel hcomp_pos
  -- Step 1: Every spanning tree `T ≥ F` has `|edgesOf T \ edgesOf F| = k`.
  have hsdiff_card : ∀ T : SimpleGraph V, T.IsTree → F ≤ T →
      (edgesOf T \ edgesOf F).card = k := by
    obtain ⟨R₀, hR₀⟩ := exists_isRootSet F
    have hR₀_card : R₀.card = k + 1 := hR₀.card_eq_card_connectedComponent.trans hk_add.symm
    have hpos : 0 < ((Finset.univ : Finset (Fin k → V × V)).filter (IsPitmanSeq F R₀)).card := by
      rw [card_pitmanSeq k F R₀ hF hR₀ hR₀_card]
      exact Nat.mul_pos (pow_pos Fintype.card_pos k) (Nat.factorial_pos k)
    obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hpos
    have hs₀' : IsPitmanSeq F R₀ s₀ := (Finset.mem_filter.mp hs₀).2
    have hT₀_spec := finalGraph_spec F R₀ s₀ hF hR₀ hs₀'
    have hT₀_edges := finalGraph_edges F R₀ s₀ hs₀'
    have hT₀_sdiff : (edgesOf (finalGraph F s₀) \ edgesOf F).card = k := by
      have heq : edgesOf (finalGraph F s₀) \ edgesOf F =
          Finset.univ.image (fun i : Fin k => s((s₀ i).1, (s₀ i).2)) := by
        rw [hT₀_edges.1]
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1 | h2, hnot⟩
          · exact False.elim (hnot h1)
          · exact h2
        · rintro ⟨i, rfl⟩
          exact ⟨Or.inr ⟨i, rfl⟩, hT₀_edges.2.1 i⟩
      rw [heq, Finset.card_image_of_injective _ hT₀_edges.2.2, Finset.card_univ, Fintype.card_fin]
    intro T hT hFT
    have hcard_eq : (edgesOf T).card = (edgesOf (finalGraph F s₀)).card := by
      rw [edgesOf_card_eq_edgeFinset, edgesOf_card_eq_edgeFinset]
      have h1 := hT.card_edgeFinset
      have h2 := hT₀_spec.1.card_edgeFinset
      omega
    have hsub1 : edgesOf F ⊆ edgesOf T := by
      intro e he
      exact mem_edgesOf.mpr (SimpleGraph.edgeSet_mono hFT (mem_edgesOf.mp he))
    have hsub2 : edgesOf F ⊆ edgesOf (finalGraph F s₀) := by
      intro e he
      exact mem_edgesOf.mpr (SimpleGraph.edgeSet_mono hT₀_spec.2.1 (mem_edgesOf.mp he))
    rw [Finset.card_sdiff_of_subset hsub1, hcard_eq, ← Finset.card_sdiff_of_subset hsub2, hT₀_sdiff]
  -- Step 2: Double-count `lhs` and `rhs`.
  let lhs := ((Finset.univ : Finset (Finset V)).filter (IsRootSet F)).sigma
    (fun R => (Finset.univ : Finset (Fin k → V × V)).filter (IsPitmanSeq F R))
  let treesF := (Finset.univ : Finset (SimpleGraph V)).filter (fun T => T.IsTree ∧ F ≤ T)
  let rhs := (treesF ×ˢ (Finset.univ : Finset V)).sigma (fun Tv =>
    (Finset.univ : Finset (Fin k → Sym2 V)).filter (fun e_seq =>
      Function.Injective e_seq ∧ Finset.univ.image e_seq = edgesOf Tv.1 \ edgesOf F))
  have hlhs_card : lhs.card =
      (∏ c : F.ConnectedComponent,
        (Finset.univ.filter (fun v : V => F.connectedComponentMk v = c)).card) *
      ((Fintype.card V) ^ k * k.factorial) := by
    rw [Finset.card_sigma]
    have hterm : ∀ R ∈ (Finset.univ : Finset (Finset V)).filter (IsRootSet F),
        ((Finset.univ : Finset (Fin k → V × V)).filter (IsPitmanSeq F R)).card =
        (Fintype.card V) ^ k * k.factorial := by
      intro R hR
      have hR' : IsRootSet F R := (Finset.mem_filter.mp hR).2
      exact card_pitmanSeq k F R hF hR' (hR'.card_eq_card_connectedComponent.trans hk_add.symm)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_filter_isRootSet]
  have hrhs_card : rhs.card = (Fintype.card V * treesF.card) * k.factorial := by
    rw [Finset.card_sigma]
    have hterm : ∀ Tv ∈ treesF ×ˢ (Finset.univ : Finset V),
        ((Finset.univ : Finset (Fin k → Sym2 V)).filter (fun e_seq =>
          Function.Injective e_seq ∧
          Finset.univ.image e_seq = edgesOf Tv.1 \ edgesOf F)).card = k.factorial := by
      intro Tv hTv
      have hT : Tv.1.IsTree ∧ F ≤ Tv.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hTv).1).2
      exact card_bijections_fin_to_finset _ (hsdiff_card Tv.1 hT.1 hT.2)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_product,
      Finset.card_univ]
    ring
  -- Step 3: Bijection between `lhs` and `rhs`.
  have hbij : lhs.card = rhs.card := by
    let getRoot : Finset V → V := fun S =>
      if h : S.Nonempty then h.choose else Classical.ofNonempty
    have getRoot_mem : ∀ {S : Finset V}, S.card = 1 → getRoot S ∈ S := by
      intro S h1
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      simp only [getRoot, dif_pos hne]
      exact hne.choose_spec
    have getRoot_eq : ∀ {S : Finset V} {v : V}, S = {v} → getRoot S = v := by
      intro S v hS
      have h1 : S.card = 1 := by rw [hS]; simp
      have hm : getRoot S ∈ ({v} : Finset V) := hS ▸ getRoot_mem h1
      exact Finset.mem_singleton.mp hm
    refine Finset.card_bij
      (fun x _ => ⟨(finalGraph F x.2, getRoot (finalRootSet x.1 x.2)),
        fun i => s((x.2 i).1, (x.2 i).2)⟩)
      ?_ ?_ ?_
    · rintro ⟨R, s⟩ hx
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hx
      have hspec := finalGraph_spec F R s hF hx.1.2 hx.2.2
      have hedges := finalGraph_edges F R s hx.2.2
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨⟨Finset.mem_univ _, hspec.1, hspec.2.1⟩, Finset.mem_univ _⟩,
        Finset.mem_univ _, hedges.2.2, ?_⟩
      rw [hedges.1]
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨Or.inr ⟨i, rfl⟩, hedges.2.1 i⟩
      · rintro ⟨h1 | h2, hnot⟩
        · exact False.elim (hnot h1)
        · exact h2
    · rintro ⟨R₁, s₁⟩ hx₁ ⟨R₂, s₂⟩ hx₂ heq
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
      have hspec₁ := finalGraph_spec F R₁ s₁ hF hx₁.1.2 hx₁.2.2
      have hspec₂ := finalGraph_spec F R₂ s₂ hF hx₂.1.2 hx₂.2.2
      have hG_eq : finalGraph F s₁ = finalGraph F s₂ :=
        congrArg (fun z => z.1.1) heq
      have hv_eq : getRoot (finalRootSet R₁ s₁) = getRoot (finalRootSet R₂ s₂) :=
        congrArg (fun z => z.1.2) heq
      have he_eq : (fun i : Fin k => s((s₁ i).1, (s₁ i).2)) =
          (fun i : Fin k => s((s₂ i).1, (s₂ i).2)) := by
        have := congrArg Sigma.snd heq
        simpa using this
      let v₀ := getRoot (finalRootSet R₁ s₁)
      have hv₁ : v₀ ∈ finalRootSet R₁ s₁ := getRoot_mem hspec₁.2.2.2
      have hv₂ : v₀ ∈ finalRootSet R₂ s₂ := by
        change getRoot (finalRootSet R₁ s₁) ∈ finalRootSet R₂ s₂
        rw [hv_eq]
        exact getRoot_mem hspec₂.2.2.2
      have hs_eq : s₁ = s₂ := by
        funext i
        have hi : s((s₁ i).1, (s₁ i).2) = s((s₂ i).1, (s₂ i).2) := congrFun he_eq i
        have hd1 := pitman_dist_orient F R₁ s₁ hF hx₁.1.2 hx₁.2.2 v₀ hv₁ i
        have hd2 := pitman_dist_orient F R₂ s₂ hF hx₂.1.2 hx₂.2.2 v₀ hv₂ i
        rw [← hG_eq] at hd2
        rw [Sym2.eq_iff] at hi
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; rw [h1, h2] at hd1; omega
      have hfin₁ : finalRootSet R₁ s₁ = {v₀} := by
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hspec₁.2.2.2
        have : v₀ = w := Finset.mem_singleton.mp (hw ▸ hv₁)
        rw [hw, this]
      have hfin₂ : finalRootSet R₂ s₂ = {v₀} := by
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hspec₂.2.2.2
        have : v₀ = w := Finset.mem_singleton.mp (hw ▸ hv₂)
        rw [hw, this]
      have hR_eq : R₁ = R₂ := by
        rw [finalRootSet_reconstruct F R₁ s₁ hx₁.2.2, finalRootSet_reconstruct F R₂ s₂ hx₂.2.2,
          hfin₁, hfin₂, hs_eq]
      subst hR_eq hs_eq
      rfl
    · rintro ⟨⟨T, v₀⟩, e_seq⟩ hy
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hy
      obtain ⟨R, s, hR, hpit, hfinG, hfinR, hedges⟩ :=
        exists_pitmanSeq_of_tree hy.1.1.2.1 v₀ F e_seq hy.1.1.2.2 hy.2.2.1 hy.2.2.2
      refine ⟨⟨R, s⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hR⟩, Finset.mem_univ _, hpit⟩
      · refine Sigma.ext ?_ ?_
        · exact Prod.ext hfinG (getRoot_eq hfinR)
        · simp only [heq_eq_eq]
          funext i
          exact hedges i
  have hmul :
      (Fintype.card V * treesF.card) * k.factorial =
      ((∏ c : F.ConnectedComponent,
        (Finset.univ.filter (fun v : V => F.connectedComponentMk v = c)).card) *
        (Fintype.card V) ^ k) * k.factorial := by
    rw [← hrhs_card, ← hbij, hlhs_card]
    ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) hmul

end Pitman

/-! ## Section 2: Cayley's Formula and Moon's Path-Containment Formula -/

section MoonPath

/-- The simple graph on `Fin n` consisting of the edges along an embedded path
`p : Fin (k + 1) ↪ Fin n`. -/
private def pathGraph {n k : ℕ} (p : Fin (k + 1) ↪ Fin n) : SimpleGraph (Fin n) where
  Adj u v := ∃ i : Fin k,
    (u = p i.castSucc ∧ v = p i.succ) ∨ (u = p i.succ ∧ v = p i.castSucc)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, by tauto⟩⟩
  loopless := ⟨fun _ ⟨i, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (p.injective (h1.symm.trans h2))
      simp at this
    · have := congrArg Fin.val (p.injective (h2.symm.trans h1))
      simp at this⟩

private lemma pathGraph_le_iff {n k : ℕ} (p : Fin (k + 1) ↪ Fin n) (T : SimpleGraph (Fin n)) :
    pathGraph p ≤ T ↔ ∀ i : Fin k, T.Adj (p i.castSucc) (p i.succ) := by
  constructor
  · intro hle i
    exact hle ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  · intro hall u v ⟨i, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hall i
    · exact (hall i).symm

private lemma pathGraph_isAcyclic {n : ℕ} :
    ∀ {k : ℕ} (p : Fin (k + 1) ↪ Fin n), (pathGraph p).IsAcyclic
  | 0, p => by
    have hbot : pathGraph p = ⊥ := by
      ext u v
      simp [pathGraph]
    rw [hbot]
    exact SimpleGraph.isAcyclic_bot
  | k + 1, p => by
    let p' : Fin (k + 1) ↪ Fin n :=
      ⟨fun i => p i.castSucc, fun i j hij => Fin.castSucc_injective _ (p.injective hij)⟩
    have hdecomp : pathGraph p =
        pathGraph p' ⊔ SimpleGraph.edge (p (Fin.last k).castSucc) (p (Fin.last (k + 1))) := by
      ext u v
      simp only [pathGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj, p']
      constructor
      · rintro ⟨i, h⟩
        refine Fin.lastCases ?_ ?_ i h
        · intro hlast
          refine Or.inr ⟨hlast, ?_⟩
          rcases hlast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact p.injective.ne (by simp [Fin.ext_iff])
          · exact p.injective.ne (by simp [Fin.ext_iff])
        · intro j hj
          exact Or.inl ⟨j, hj⟩
      · rintro (⟨j, hj⟩ | ⟨hlast, _⟩)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last k, hlast⟩
    have hno_adj : ∀ w : Fin n, ¬ (pathGraph p').Adj (p (Fin.last (k + 1))) w := by
      rintro w ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · have := congrArg Fin.val (p.injective h1)
        simp at this
        omega
      · have := congrArg Fin.val (p.injective h1)
        simp at this
        omega
    have hnot_reach : ¬ (pathGraph p').Reachable (p (Fin.last k).castSucc) (p (Fin.last (k + 1))) := by
      rintro ⟨w⟩
      generalize hu : p (Fin.last k).castSucc = u at w
      generalize hv : p (Fin.last (k + 1)) = v at w
      cases w with
      | nil =>
        have hEq : (Fin.last k).castSucc = Fin.last (k + 1) := p.injective (hu.trans hv.symm)
        have := congrArg Fin.val hEq
        simp at this
      | @cons _ b _ hab rest =>
        have hnot_nil : ¬ (Walk.cons hab rest).Nil := by simp
        let w' := (Walk.cons hab rest).penultimate
        have hpen : (pathGraph p').Adj w' v :=
          (Walk.cons hab rest).adj_penultimate hnot_nil
        rw [← hv] at hpen
        exact hno_adj w' hpen.symm
    rw [hdecomp]
    exact (pathGraph_isAcyclic p').sup_edge_of_not_reachable hnot_reach

private lemma pathGraph_reachable_zero {n k : ℕ} (p : Fin (k + 1) ↪ Fin n) (j : Fin (k + 1)) :
    (pathGraph p).Reachable (p 0) (p j) := by
  induction j using Fin.induction with
  | zero => exact Reachable.rfl
  | succ i ih => exact ih.trans (Adj.reachable ⟨i, Or.inl ⟨rfl, rfl⟩⟩)

private lemma pathGraph_reachable_iff {n k : ℕ} (p : Fin (k + 1) ↪ Fin n) (u v : Fin n) :
    (pathGraph p).Reachable u v ↔
      u = v ∨ (u ∈ Finset.univ.image p ∧ v ∈ Finset.univ.image p) := by
  constructor
  · rintro ⟨w⟩
    cases w with
    | nil => exact Or.inl rfl
    | @cons _ b _ hab rest =>
      have ha : u ∈ Finset.univ.image p := by
        rcases hab with ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact Finset.mem_image_of_mem p (Finset.mem_univ _)
        · exact Finset.mem_image_of_mem p (Finset.mem_univ _)
      have hc : v ∈ Finset.univ.image p := by
        have hnot_nil : ¬ (Walk.cons hab rest).Nil := by simp
        have hlast : (pathGraph p).Adj (Walk.cons hab rest).penultimate v :=
          (Walk.cons hab rest).adj_penultimate hnot_nil
        rcases hlast with ⟨i, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
        · exact Finset.mem_image_of_mem p (Finset.mem_univ _)
        · exact Finset.mem_image_of_mem p (Finset.mem_univ _)
      exact Or.inr ⟨ha, hc⟩
  · rintro (rfl | ⟨hu, hv⟩)
    · exact Reachable.rfl
    · rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
      exact (pathGraph_reachable_zero p i).symm.trans (pathGraph_reachable_zero p j)

private lemma cayley_card_mul {n : ℕ} (hn : 1 ≤ n) :
    n * ((Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree).card =
      n ^ (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpit := pitman_moon_formula (⊥ : SimpleGraph (Fin n)) SimpleGraph.isAcyclic_bot
  have hfilt : (Finset.univ : Finset (SimpleGraph (Fin n))).filter
      (fun T => T.IsTree ∧ (⊥ : SimpleGraph (Fin n)) ≤ T) =
      (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree := by
    ext T; simp
  have hcomp_card :
      ∀ (inst : Fintype (⊥ : SimpleGraph (Fin n)).ConnectedComponent),
        @Fintype.card _ inst = n := by
    intro inst
    calc
      @Fintype.card _ inst = Fintype.card (Fin n) := by
        symm
        refine @Fintype.card_congr _ _ _ inst
          (Equiv.ofBijective (⊥ : SimpleGraph (Fin n)).connectedComponentMk ⟨?_, ?_⟩)
        · intro u v h
          have hr : (⊥ : SimpleGraph (Fin n)).Reachable u v := ConnectedComponent.exact h
          rwa [SimpleGraph.reachable_bot] at hr
        · intro c
          obtain ⟨u, hu⟩ := c.exists_rep
          exact ⟨u, hu⟩
      _ = n := Fintype.card_fin n
  have hprod :
      ∀ (s : Finset (⊥ : SimpleGraph (Fin n)).ConnectedComponent)
        (dec : ∀ c, DecidablePred (fun v : Fin n =>
          (⊥ : SimpleGraph (Fin n)).connectedComponentMk v = c)),
        ∏ c ∈ s, (@Finset.filter _ _ (dec c) Finset.univ).card = 1 := by
    intro s dec
    refine Finset.prod_eq_one fun c _ => ?_
    obtain ⟨u, hu⟩ := c.exists_rep
    have heq : @Finset.filter _ _ (dec c) Finset.univ = {u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        exact SimpleGraph.reachable_bot.mp (ConnectedComponent.exact (h.trans hu.symm))
      · rintro rfl
        exact hu
    rw [heq, Finset.card_singleton]
  rw [hfilt, hprod, one_mul, Fintype.card_fin] at hpit
  rw [hcomp_card] at hpit
  exact hpit

private lemma moon_path_card_mul {n k : ℕ} (p : Fin (k + 1) ↪ Fin n) :
    n * ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
      (fun T => T.IsTree ∧ pathGraph p ≤ T)).card =
      (k + 1) * n ^ (n - k - 1) := by
  have hk_le : k + 1 ≤ n := by
    have := Fintype.card_le_of_injective p p.injective
    simpa using this
  have : Nonempty (Fin n) := ⟨p 0⟩
  let F := pathGraph p
  let S : Finset (Fin n) := Finset.univ.image p
  have hScard : S.card = k + 1 := by
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin]
  let c₀ : F.ConnectedComponent := F.connectedComponentMk (p 0)
  have hcomp_c0 : Finset.univ.filter (fun v : Fin n => F.connectedComponentMk v = c₀) = S := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₀, S]
    constructor
    · intro h
      have hr := ConnectedComponent.exact h
      rw [pathGraph_reachable_iff] at hr
      rcases hr with rfl | ⟨hv, _⟩
      · exact Finset.mem_image_of_mem p (Finset.mem_univ 0)
      · exact hv
    · intro hv
      apply ConnectedComponent.sound
      rw [pathGraph_reachable_iff]
      exact Or.inr ⟨hv, Finset.mem_image_of_mem p (Finset.mem_univ 0)⟩
  have hcomp_other : ∀ c : F.ConnectedComponent, c ≠ c₀ →
      ∃ u : Fin n, u ∉ S ∧
        Finset.univ.filter (fun v : Fin n => F.connectedComponentMk v = c) = {u} := by
    intro c hc
    obtain ⟨u, rfl⟩ := c.exists_rep
    have hu : u ∉ S := by
      intro huS
      apply hc
      apply ConnectedComponent.sound
      rw [pathGraph_reachable_iff]
      exact Or.inr ⟨huS, Finset.mem_image_of_mem p (Finset.mem_univ 0)⟩
    refine ⟨u, hu, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hr := ConnectedComponent.exact h
      rw [pathGraph_reachable_iff] at hr
      rcases hr with rfl | ⟨_, huS⟩
      · rfl
      · exact False.elim (hu huS)
    · rintro rfl; rfl
  have hcomp_card : Fintype.card F.ConnectedComponent = n - k := by
    have hbij : (Finset.univ.erase c₀).card = Sᶜ.card := by
      symm
      refine Finset.card_bij (fun u _ => F.connectedComponentMk u) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_compl] at hu
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hr := ConnectedComponent.exact heq
        rw [pathGraph_reachable_iff] at hr
        rcases hr with rfl | ⟨huS, _⟩
        · exact hu (Finset.mem_image_of_mem p (Finset.mem_univ 0))
        · exact hu huS
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_compl] at hu₁
        have hr := ConnectedComponent.exact heq
        rw [pathGraph_reachable_iff] at hr
        rcases hr with rfl | ⟨hu1S, _⟩
        · rfl
        · exact False.elim (hu₁ hu1S)
      · intro c hc
        obtain ⟨u, hu, hu_eq⟩ := hcomp_other c (Finset.mem_erase.mp hc).1
        refine ⟨u, Finset.mem_compl.mpr hu, ?_⟩
        have hmem : u ∈ Finset.univ.filter (fun v : Fin n => F.connectedComponentMk v = c) := by
          rw [hu_eq]; exact Finset.mem_singleton_self u
        exact (Finset.mem_filter.mp hmem).2
    have hcard_c : Sᶜ.card = n - (k + 1) := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]
    have h1 : (Finset.univ.erase c₀).card + 1 = Fintype.card F.ConnectedComponent := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]
      have : 1 ≤ Fintype.card F.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨c₀⟩
      omega
    omega
  have hprod : ∏ c : F.ConnectedComponent,
      (Finset.univ.filter (fun v : Fin n => F.connectedComponentMk v = c)).card = k + 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀), hcomp_c0, hScard]
    have hone : ∏ c ∈ Finset.univ.erase c₀,
        (Finset.univ.filter (fun v : Fin n => F.connectedComponentMk v = c)).card = 1 := by
      refine Finset.prod_eq_one fun c hc => ?_
      obtain ⟨u, -, hu_eq⟩ := hcomp_other c (Finset.mem_erase.mp hc).1
      rw [hu_eq, Finset.card_singleton]
    rw [hone, mul_one]
  have hpit := pitman_moon_formula F (pathGraph_isAcyclic p)
  rw [hcomp_card, hprod, Fintype.card_fin] at hpit
  exact hpit

private lemma moon_path_ratio {n k : ℕ} (p : Fin (k + 1) ↪ Fin n) :
    (((Finset.univ : Finset (SimpleGraph (Fin n))).filter
      (fun T => T.IsTree ∧ pathGraph p ≤ T)).card : ℝ) /
      (((Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree).card : ℝ) =
      ((k + 1 : ℕ) : ℝ) / (n : ℝ) ^ k := by
  have hk_le : k + 1 ≤ n := by
    have := Fintype.card_le_of_injective p p.injective
    simpa using this
  have hn1 : 1 ≤ n := by omega
  have htrees_pos : 0 < ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
      SimpleGraph.IsTree).card := by
    have h := cayley_card_mul hn1
    have hpos : 0 < n ^ (n - 1) := pow_pos (by omega) _
    rw [← h] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hnat :
      n ^ k * ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
        (fun T => T.IsTree ∧ pathGraph p ≤ T)).card =
      (k + 1) * ((Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree).card := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    calc
      n * (n ^ k * ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
          (fun T => T.IsTree ∧ pathGraph p ≤ T)).card)
        = n ^ k * (n * ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
          (fun T => T.IsTree ∧ pathGraph p ≤ T)).card) := by ring
      _ = n ^ k * ((k + 1) * n ^ (n - k - 1)) := by rw [moon_path_card_mul p]
      _ = (k + 1) * (n ^ k * n ^ (n - k - 1)) := by ring
      _ = (k + 1) * n ^ (k + (n - k - 1)) := by rw [← pow_add]
      _ = (k + 1) * n ^ (n - 1) := by congr 2; omega
      _ = (k + 1) * (n * ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
          SimpleGraph.IsTree).card) := by rw [cayley_card_mul hn1]
      _ = n * ((k + 1) * ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
          SimpleGraph.IsTree).card) := by ring
  have hreal :
      (n : ℝ) ^ k * (((Finset.univ : Finset (SimpleGraph (Fin n))).filter
        (fun T => T.IsTree ∧ pathGraph p ≤ T)).card : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (((Finset.univ : Finset (SimpleGraph (Fin n))).filter
        SimpleGraph.IsTree).card : ℝ) := by
    exact_mod_cast hnat
  have hden1 : (((Finset.univ : Finset (SimpleGraph (Fin n))).filter
      SimpleGraph.IsTree).card : ℝ) ≠ 0 := by positivity
  have hden2 : (n : ℝ) ^ k ≠ 0 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  rw [div_eq_div_iff hden1 hden2]
  linarith

end MoonPath

/-! ## Section 3: Uniform Spanning Tree Diameter Tails -/

section UniformTails

private noncomputable abbrev treesFinset (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  (Finset.univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree

private lemma treesFinset_card_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (treesFinset n).card := by
  have h := cayley_card_mul hn
  have hpos : 0 < n ^ (n - 1) := pow_pos (by omega) _
  rw [← h] at hpos
  exact Nat.pos_of_mul_pos_left hpos

private lemma filter_trees_path_eq {n k : ℕ} (p : Fin (k + 1) ↪ Fin n) :
    (treesFinset n).filter (fun T => pathGraph p ≤ T) =
      (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun T => T.IsTree ∧ pathGraph p ≤ T) := by
  ext T
  simp [treesFinset]

/-- Lower tail of the uniform spanning tree diameter on `K_n` (`n ≥ 2`):
`#{T | T.diam ≤ D} / #{T} ≤ (D + 1)^2 / n`. -/
private lemma uniform_diam_lower_tail {n : ℕ} (hn : 2 ≤ n) (D : ℕ) :
    (((treesFinset n).filter (fun T => T.diam ≤ D)).card : ℝ) / ((treesFinset n).card : ℝ) ≤
      ((D + 1 : ℝ) ^ 2) / (n : ℝ) := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have hv01 : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
  let paths01 : (k : ℕ) → Finset (Fin (k + 1) ↪ Fin n) := fun k =>
    Finset.univ.filter (fun p : Fin (k + 1) ↪ Fin n => p 0 = v0 ∧ p (Fin.last k) = v1)
  have hpaths01_card : ∀ k : ℕ, 1 ≤ k → (paths01 k).card ≤ n ^ (k - 1) := by
    intro k hk
    have hfun_card : (Finset.univ : Finset (Fin (k - 1) → Fin n)).card = n ^ (k - 1) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [← hfun_card]
    refine Finset.card_le_card_of_injOn
      (fun (p : Fin (k + 1) ↪ Fin n) (j : Fin (k - 1)) => p ⟨j.val + 1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    apply Function.Embedding.ext
    intro i
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0
      rw [hi, h1.1, h2.1]
    · by_cases hik : i.val = k
      · have hi : i = Fin.last k := Fin.ext hik
        rw [hi, h1.2, h2.2]
      · have hj : i.val - 1 < k - 1 := by omega
        have hval := congrFun heq ⟨i.val - 1, hj⟩
        have hidx : (⟨(⟨i.val - 1, hj⟩ : Fin (k - 1)).val + 1, by omega⟩ : Fin (k + 1)) = i := by
          ext; dsimp; omega
        simpa [hidx] using hval
  have hsub : (treesFinset n).filter (fun T => T.diam ≤ D) ⊆
      (Finset.Icc 1 D).biUnion (fun k =>
        (paths01 k).biUnion (fun p => (treesFinset n).filter (fun T => pathGraph p ≤ T))) := by
    have : Nonempty (Fin n) := ⟨v0⟩
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hT_mem, hdiam⟩
    have hTree : T.IsTree := (Finset.mem_filter.mp hT_mem).2
    have hediam : T.ediam ≠ ⊤ :=
      (SimpleGraph.connected_iff_ediam_ne_top).mp hTree.connected
    have hdist_le : T.dist v0 v1 ≤ D := (SimpleGraph.dist_le_diam hediam).trans hdiam
    have hdist_pos : 1 ≤ T.dist v0 v1 := hTree.connected.pos_dist_of_ne hv01
    obtain ⟨w, hw_path, hw_len⟩ := hTree.connected.exists_path_of_dist v0 v1
    let k := w.length
    have hk_eq : k = T.dist v0 v1 := hw_len
    have hk_mem : k ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let p : Fin (k + 1) ↪ Fin n :=
      ⟨fun i => w.getVert i.val, fun i j hij => by
        have hi : i.val ≤ w.length := by omega
        have hj : j.val ≤ w.length := by omega
        exact Fin.ext (hw_path.getVert_injOn hi hj hij)⟩
    have hp_mem : p ∈ paths01 k := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact w.getVert_zero
      · exact w.getVert_length
    have hp_le : pathGraph p ≤ T := by
      rw [pathGraph_le_iff]
      intro i
      exact w.adj_getVert_succ i.isLt
    exact Finset.mem_biUnion.mpr ⟨k, hk_mem,
      Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_filter.mpr ⟨hT_mem, hp_le⟩⟩⟩
  have htrees_pos : (0 : ℝ) < ((treesFinset n).card : ℝ) := by
    exact_mod_cast treesFinset_card_pos (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcard_le :
      (((treesFinset n).filter (fun T => T.diam ≤ D)).card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 D, ∑ p ∈ paths01 k,
        (((treesFinset n).filter (fun T => pathGraph p ≤ T)).card : ℝ) := by
    have hnat : ((treesFinset n).filter (fun T => T.diam ≤ D)).card ≤
        ∑ k ∈ Finset.Icc 1 D, ∑ p ∈ paths01 k,
          ((treesFinset n).filter (fun T => pathGraph p ≤ T)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    exact_mod_cast hnat
  calc
    (((treesFinset n).filter (fun T => T.diam ≤ D)).card : ℝ) / ((treesFinset n).card : ℝ)
      ≤ (∑ k ∈ Finset.Icc 1 D, ∑ p ∈ paths01 k,
          (((treesFinset n).filter (fun T => pathGraph p ≤ T)).card : ℝ)) /
          ((treesFinset n).card : ℝ) := by
        exact div_le_div_of_nonneg_right hcard_le htrees_pos.le
    _ = ∑ k ∈ Finset.Icc 1 D, ∑ p ∈ paths01 k,
          ((((treesFinset n).filter (fun T => pathGraph p ≤ T)).card : ℝ) /
            ((treesFinset n).card : ℝ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
    _ = ∑ k ∈ Finset.Icc 1 D, ∑ _p ∈ paths01 k, (((k + 1 : ℕ) : ℝ) / (n : ℝ) ^ k) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
        rw [filter_trees_path_eq p]
        exact moon_path_ratio p
    _ = ∑ k ∈ Finset.Icc 1 D, ((paths01 k).card : ℝ) * (((k + 1 : ℕ) : ℝ) / (n : ℝ) ^ k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Icc 1 D, ((n : ℝ) ^ (k - 1)) * (((k + 1 : ℕ) : ℝ) / (n : ℝ) ^ k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hle : ((paths01 k).card : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
          exact_mod_cast hpaths01_card k hk1
        exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ∑ k ∈ Finset.Icc 1 D, (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpow : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        rw [hpow]
        field_simp
    _ ≤ ∑ _k ∈ Finset.Icc 1 D, ((D + 1 : ℝ) / (n : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkD : k ≤ D := (Finset.mem_Icc.mp hk).2
        have hle : ((k + 1 : ℕ) : ℝ) ≤ (D + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hkD 1
        exact div_le_div_of_nonneg_right hle hn_pos.le
    _ = ((Finset.Icc 1 D).card : ℝ) * ((D + 1 : ℝ) / (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D + 1 : ℝ) * ((D + 1 : ℝ) / (n : ℝ)) := by
        have hcardD : ((Finset.Icc 1 D).card : ℝ) ≤ (D + 1 : ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (show D + 1 - 1 ≤ D + 1 by omega)
        exact mul_le_mul_of_nonneg_right hcardD (by positivity)
    _ = ((D + 1 : ℝ) ^ 2) / (n : ℝ) := by ring

/-- Upper tail of the uniform spanning tree diameter on `K_n` (`1 ≤ L ≤ n - 1`):
`#{T | L ≤ T.diam} / #{T} ≤ (L + 1) * n * exp (-L * (L + 1) / (2 * n))`. -/
private lemma uniform_diam_upper_tail {n L : ℕ} (hL1 : 1 ≤ L) (hLn : L + 1 ≤ n) :
    (((treesFinset n).filter (fun T => L ≤ T.diam)).card : ℝ) / ((treesFinset n).card : ℝ) ≤
      ((L + 1 : ℝ) * (n : ℝ)) * Real.exp (-(((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ)))) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have htrees_pos : (0 : ℝ) < ((treesFinset n).card : ℝ) := by
    exact_mod_cast treesFinset_card_pos (by omega)
  have hsub : (treesFinset n).filter (fun T => L ≤ T.diam) ⊆
      (Finset.univ : Finset (Fin (L + 1) ↪ Fin n)).biUnion
        (fun p => (treesFinset n).filter (fun T => pathGraph p ≤ T)) := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hT_mem, hdiam⟩
    have hTree : T.IsTree := (Finset.mem_filter.mp hT_mem).2
    obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
    obtain ⟨w, hw_path, hw_len⟩ := hTree.connected.exists_path_of_dist u v
    have hLw : L ≤ w.length := by omega
    let p : Fin (L + 1) ↪ Fin n :=
      ⟨fun i => w.getVert i.val, fun i j hij => by
        have hi : i.val ≤ w.length := by omega
        have hj : j.val ≤ w.length := by omega
        exact Fin.ext (hw_path.getVert_injOn hi hj hij)⟩
    have hp_le : pathGraph p ≤ T := by
      rw [pathGraph_le_iff]
      intro i
      exact w.adj_getVert_succ (lt_of_lt_of_le i.isLt hLw)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hT_mem, hp_le⟩⟩
  have hcard_le :
      (((treesFinset n).filter (fun T => L ≤ T.diam)).card : ℝ) ≤
      ∑ p : Fin (L + 1) ↪ Fin n,
        (((treesFinset n).filter (fun T => pathGraph p ≤ T)).card : ℝ) := by
    have hnat : ((treesFinset n).filter (fun T => L ≤ T.diam)).card ≤
        ∑ p : Fin (L + 1) ↪ Fin n, ((treesFinset n).filter (fun T => pathGraph p ≤ T)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hemb_card : Fintype.card (Fin (L + 1) ↪ Fin n) = n.descFactorial (L + 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hprod_bound :
      (n.descFactorial (L + 1) : ℝ) / (n : ℝ) ^ (L + 1) ≤
        Real.exp (-(((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ)))) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    have hpow : (n : ℝ) ^ (L + 1) = ∏ _j ∈ Finset.range (L + 1), (n : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_div_distrib]
    have hstep : ∏ j ∈ Finset.range (L + 1), (((n - j : ℕ) : ℝ) / (n : ℝ)) ≤
        ∏ j ∈ Finset.range (L + 1), Real.exp (-((j : ℝ) / (n : ℝ))) := by
      refine Finset.prod_le_prod (fun j _ => by positivity) (fun j hj => ?_)
      have hj_lt : j ≤ n := by
        have := Finset.mem_range.mp hj
        omega
      rw [Nat.cast_sub hj_lt, sub_div, div_self hn_pos.ne']
      have := Real.add_one_le_exp (-((j : ℝ) / (n : ℝ)))
      linarith
    refine hstep.trans (le_of_eq ?_)
    rw [← Real.exp_sum]
    congr 1
    have hsum : ∑ j ∈ Finset.range (L + 1), -((j : ℝ) / (n : ℝ)) =
        -((∑ j ∈ Finset.range (L + 1), (j : ℝ)) / (n : ℝ)) := by
      rw [Finset.sum_neg_distrib, Finset.sum_div]
    rw [hsum]
    have htri : (∑ j ∈ Finset.range (L + 1), (j : ℝ)) = ((L : ℝ) * ((L : ℝ) + 1)) / 2 := by
      have hnat : 2 * ∑ j ∈ Finset.range (L + 1), j = (L + 1) * L := by
        simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two (L + 1)
      have hr : ((2 * ∑ j ∈ Finset.range (L + 1), j : ℕ) : ℝ) = (((L + 1) * L : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hr
      linarith
    rw [htri]
    ring
  calc
    (((treesFinset n).filter (fun T => L ≤ T.diam)).card : ℝ) / ((treesFinset n).card : ℝ)
      ≤ (∑ p : Fin (L + 1) ↪ Fin n,
          (((treesFinset n).filter (fun T => pathGraph p ≤ T)).card : ℝ)) /
          ((treesFinset n).card : ℝ) := by
        exact div_le_div_of_nonneg_right hcard_le htrees_pos.le
    _ = ∑ p : Fin (L + 1) ↪ Fin n,
          ((((treesFinset n).filter (fun T => pathGraph p ≤ T)).card : ℝ) /
            ((treesFinset n).card : ℝ)) := Finset.sum_div _ _ _
    _ = ∑ _p : Fin (L + 1) ↪ Fin n, (((L + 1 : ℕ) : ℝ) / (n : ℝ) ^ L) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [filter_trees_path_eq p]
        exact moon_path_ratio p
    _ = (n.descFactorial (L + 1) : ℝ) * (((L + 1 : ℕ) : ℝ) / (n : ℝ) ^ L) := by
        rw [Finset.sum_const, Finset.card_univ, hemb_card, nsmul_eq_mul]
    _ = ((L + 1 : ℝ) * (n : ℝ)) * ((n.descFactorial (L + 1) : ℝ) / (n : ℝ) ^ (L + 1)) := by
        rw [pow_succ]
        push_cast
        field_simp
    _ ≤ ((L + 1 : ℝ) * (n : ℝ)) * Real.exp (-(((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ)))) := by
        exact mul_le_mul_of_nonneg_left hprod_bound (by positivity)

end UniformTails

/-! ## Section 4: Disorder Reweighting on the Unit Cube -/

section Reweighting

private noncomputable def treeW (n : ℕ) (b : ℝ) (ω : Sym2 (Fin n) → ℝ)
    (T : SimpleGraph (Fin n)) : ℝ :=
  Real.exp (-b * ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)

private noncomputable def avgProb (n : ℕ) (b : ℝ) (event : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∫ ω in {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1},
    (∑ T ∈ (treesFinset n).filter event, treeW n b ω T) /
      (∑ T ∈ treesFinset n, treeW n b ω T)

private lemma unitCube_eq_Icc (n : ℕ) :
    {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1} =
      Set.Icc (0 : Sym2 (Fin n) → ℝ) (1 : Sym2 (Fin n) → ℝ) := by
  ext ω
  simp [Set.mem_Icc, Pi.le_def, forall_and]

private lemma volume_unitCube (n : ℕ) :
    volume {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  rw [unitCube_eq_Icc, Real.volume_Icc_pi]
  simp

private lemma treeW_bounds {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b)
    {ω : Sym2 (Fin n) → ℝ} (hω : ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) :
    Real.exp (-b * ((n - 1 : ℕ) : ℝ)) ≤ treeW n b ω T ∧ treeW n b ω T ≤ 1 := by
  have hedge_card :
      ((Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet)).card = n - 1 := by
    have h1 := hT.card_edgeFinset
    rw [Fintype.card_fin] at h1
    have heq : (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet) = T.edgeFinset := by
      ext e
      simp [SimpleGraph.mem_edgeFinset]
    rw [heq]
    omega
  have hsum_nonneg :
      0 ≤ ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e :=
    Finset.sum_nonneg fun e _ => (hω e).1
  have hsum_le :
      ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e ≤
        ((n - 1 : ℕ) : ℝ) := by
    calc
      ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e
        ≤ ∑ _e ∈ (Finset.univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), (1 : ℝ) :=
          Finset.sum_le_sum fun e _ => (hω e).2
      _ = ((n - 1 : ℕ) : ℝ) := by simp [hedge_card]
  constructor
  · unfold treeW
    apply Real.exp_le_exp.mpr
    nlinarith
  · unfold treeW
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith

private lemma avgProb_bounds {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b)
    (event : SimpleGraph (Fin n) → Prop) :
    1 - Real.exp (b * ((n - 1 : ℕ) : ℝ)) *
        ((((treesFinset n).filter (fun T => ¬ event T)).card : ℝ) / ((treesFinset n).card : ℝ)) ≤
      avgProb n b event ∧
    avgProb n b event ≤ 1 := by
  let cube : Set (Sym2 (Fin n) → ℝ) := {ω : Sym2 (Fin n) → ℝ | ∀ e, ω e ∈ Set.Icc (0 : ℝ) 1}
  let f : (Sym2 (Fin n) → ℝ) → ℝ := fun ω =>
    (∑ T ∈ (treesFinset n).filter event, treeW n b ω T) /
      (∑ T ∈ treesFinset n, treeW n b ω T)
  have htrees_pos : (0 : ℝ) < ((treesFinset n).card : ℝ) := by
    exact_mod_cast treesFinset_card_pos hn
  have htrees_ne : (treesFinset n).Nonempty := Finset.card_pos.mp (treesFinset_card_pos hn)
  have hZ_pos : ∀ ω, 0 < ∑ T ∈ treesFinset n, treeW n b ω T := fun ω =>
    Finset.sum_pos (fun T _ => Real.exp_pos _) htrees_ne
  have hf_cont : Continuous f := by
    have hw_cont : ∀ T : SimpleGraph (Fin n), Continuous (fun ω => treeW n b ω T) := fun T => by
      unfold treeW
      exact Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun e _ => continuous_apply e))
    exact (continuous_finsetSum _ fun T _ => hw_cont T).div
      (continuous_finsetSum _ fun T _ => hw_cont T) (fun ω => (hZ_pos ω).ne')
  have hcube_compact : IsCompact cube := by
    rw [show cube = Set.Icc (0 : Sym2 (Fin n) → ℝ) 1 from unitCube_eq_Icc n]
    exact isCompact_Icc
  have hcube_meas : MeasurableSet cube := hcube_compact.measurableSet
  have hcube_vol : volume cube = 1 := volume_unitCube n
  have hcube_real : volume.real cube = 1 := by
    simp [Measure.real, hcube_vol]
  have hf_int : IntegrableOn f cube volume :=
    hf_cont.continuousOn.integrableOn_compact hcube_compact
  let c : ℝ := 1 - Real.exp (b * ((n - 1 : ℕ) : ℝ)) *
    ((((treesFinset n).filter (fun T => ¬ event T)).card : ℝ) / ((treesFinset n).card : ℝ))
  have hc_int : IntegrableOn (fun _ => c) cube volume :=
    integrableOn_const (by rw [hcube_vol]; exact ENNReal.one_ne_top)
  have h1_int : IntegrableOn (fun _ => (1 : ℝ)) cube volume :=
    integrableOn_const (by rw [hcube_vol]; exact ENNReal.one_ne_top)
  have hpt : ∀ ω ∈ cube, c ≤ f ω ∧ f ω ≤ 1 := by
    intro ω hω
    have hsplit : ∑ T ∈ (treesFinset n).filter event, treeW n b ω T +
        ∑ T ∈ (treesFinset n).filter (fun T => ¬ event T), treeW n b ω T =
        ∑ T ∈ treesFinset n, treeW n b ω T :=
      Finset.sum_filter_add_sum_filter_not (treesFinset n) event (treeW n b ω)
    have hbad_nonneg : 0 ≤ ∑ T ∈ (treesFinset n).filter (fun T => ¬ event T), treeW n b ω T :=
      Finset.sum_nonneg fun T _ => (Real.exp_pos _).le
    have hZpos := hZ_pos ω
    have hupper : f ω ≤ 1 := by
      dsimp only [f]
      rw [div_le_one hZpos]
      linarith
    have hbad_le : ∑ T ∈ (treesFinset n).filter (fun T => ¬ event T), treeW n b ω T ≤
        (((treesFinset n).filter (fun T => ¬ event T)).card : ℝ) := by
      calc
        ∑ T ∈ (treesFinset n).filter (fun T => ¬ event T), treeW n b ω T
          ≤ ∑ _T ∈ (treesFinset n).filter (fun T => ¬ event T), (1 : ℝ) := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hTree : T.IsTree := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
            exact (treeW_bounds hn hb hω hTree).2
        _ = (((treesFinset n).filter (fun T => ¬ event T)).card : ℝ) := by simp
    have hZ_ge : ((treesFinset n).card : ℝ) * Real.exp (-b * ((n - 1 : ℕ) : ℝ)) ≤
        ∑ T ∈ treesFinset n, treeW n b ω T := by
      calc
        ((treesFinset n).card : ℝ) * Real.exp (-b * ((n - 1 : ℕ) : ℝ))
          = ∑ _T ∈ treesFinset n, Real.exp (-b * ((n - 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ treesFinset n, treeW n b ω T := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hTree : T.IsTree := (Finset.mem_filter.mp hT).2
            exact (treeW_bounds hn hb hω hTree).1
    have hfrac : (∑ T ∈ (treesFinset n).filter (fun T => ¬ event T), treeW n b ω T) /
        (∑ T ∈ treesFinset n, treeW n b ω T) ≤
        Real.exp (b * ((n - 1 : ℕ) : ℝ)) *
          ((((treesFinset n).filter (fun T => ¬ event T)).card : ℝ) /
            ((treesFinset n).card : ℝ)) := by
      have hden_pos : 0 < ((treesFinset n).card : ℝ) * Real.exp (-b * ((n - 1 : ℕ) : ℝ)) :=
        mul_pos htrees_pos (Real.exp_pos _)
      calc
        (∑ T ∈ (treesFinset n).filter (fun T => ¬ event T), treeW n b ω T) /
            (∑ T ∈ treesFinset n, treeW n b ω T)
          ≤ (((treesFinset n).filter (fun T => ¬ event T)).card : ℝ) /
              (((treesFinset n).card : ℝ) * Real.exp (-b * ((n - 1 : ℕ) : ℝ))) :=
            div_le_div₀ (by positivity) hbad_le hden_pos hZ_ge
        _ = Real.exp (b * ((n - 1 : ℕ) : ℝ)) *
              ((((treesFinset n).filter (fun T => ¬ event T)).card : ℝ) /
                ((treesFinset n).card : ℝ)) := by
            rw [show -b * ((n - 1 : ℕ) : ℝ) = -(b * ((n - 1 : ℕ) : ℝ)) by ring, Real.exp_neg]
            field_simp
    have h1sub : 1 - f ω = (∑ T ∈ (treesFinset n).filter (fun T => ¬ event T), treeW n b ω T) /
        (∑ T ∈ treesFinset n, treeW n b ω T) := by
      dsimp only [f]
      rw [one_sub_div hZpos.ne']
      congr 1
      linarith
    exact ⟨by dsimp only [c]; linarith, hupper⟩
  constructor
  · have hle := setIntegral_mono_on hc_int hf_int hcube_meas (fun ω hω => (hpt ω hω).1)
    rw [setIntegral_const, hcube_real, one_smul] at hle
    exact hle
  · have hle := setIntegral_mono_on hf_int h1_int hcube_meas (fun ω hω => (hpt ω hω).2)
    rw [setIntegral_const, hcube_real, one_smul] at hle
    exact hle

end Reweighting

/-! ## Section 5: Asymptotic Squeeze to `1` -/

section Squeeze

private lemma rpow_three_quarters_add_two_le {n : ℕ} (hn : 16 ≤ n) :
    (n : ℝ) ^ ((3 : ℝ) / 4) + 2 ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hn_pos.le]
      norm_num
      linarith
    by_contra hlt
    push Not at hlt
    have : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) < (2 : ℝ) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg hn_pos.le _) (by norm_num)
    linarith
  have hmul : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hhalf : (n : ℝ) ^ ((3 : ℝ) / 4) * 2 ≤ (n : ℝ) := by
    calc
      (n : ℝ) ^ ((3 : ℝ) / 4) * 2
        ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) := hmul
  linarith

private lemma exp_neg_rpow_poly_bound {ε' : ℝ} (hε' : 0 < ε') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (3 : ℕ) * Real.exp (-((n : ℝ) ^ (2 * ε') / 2)) ≤ C / (n : ℝ) := by
  let m : ℕ := Nat.ceil (4 / (2 * ε'))
  have hm : (4 : ℝ) ≤ (2 * ε') * (m : ℝ) := by
    have h1 : 4 / (2 * ε') ≤ (m : ℝ) := Nat.le_ceil _
    have h2 : 0 < 2 * ε' := by linarith
    have := (div_le_iff₀ h2).mp h1
    linarith
  refine ⟨(m.factorial : ℝ) * (2 : ℝ) ^ m, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := (n : ℝ) ^ (2 * ε') / 2
  have hx_pos : 0 < x := by positivity
  have hfact : x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le m
  have hexp_neg : Real.exp (-x) ≤ (m.factorial : ℝ) / x ^ m := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos m)]
    have hpos_f : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have h1 := (div_le_iff₀ hpos_f).mp hfact
    rw [inv_mul_le_iff₀ (Real.exp_pos x)]
    linarith
  have hxm : x ^ m = (n : ℝ) ^ ((2 * ε') * (m : ℝ)) / (2 : ℝ) ^ m := by
    dsimp only [x]
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 * ε')) m, ← Real.rpow_mul hn_pos.le]
  have hpow_le : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ ((2 * ε') * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hm
  have hpow4 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (3 : ℕ) * (n : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  calc
    (n : ℝ) ^ (3 : ℕ) * Real.exp (-x)
      ≤ (n : ℝ) ^ (3 : ℕ) * ((m.factorial : ℝ) / x ^ m) :=
        mul_le_mul_of_nonneg_left hexp_neg (by positivity)
    _ = ((m.factorial : ℝ) * (2 : ℝ) ^ m) * ((n : ℝ) ^ (3 : ℕ) / (n : ℝ) ^ ((2 * ε') * (m : ℝ))) := by
        rw [hxm]
        field_simp
    _ ≤ ((m.factorial : ℝ) * (2 : ℝ) ^ m) * ((n : ℝ) ^ (3 : ℕ) / ((n : ℝ) ^ (3 : ℕ) * (n : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hpow4]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    _ = ((m.factorial : ℝ) * (2 : ℝ) ^ m) / (n : ℝ) := by
        field_simp

private lemma tendsto_avgProb_of_subLogInv (β : ℕ → ℝ) (hβ : ∀ n, 0 ≤ β n)
    (hsub : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, β n ≤ δ * Real.log (n : ℝ) / (n : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => avgProb n (β n) (fun T =>
      (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧
      (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε))) atTop (𝓝 1) := by
  let ε' : ℝ := min ε ((1 : ℝ) / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_q : ε' ≤ (1 : ℝ) / 4 := min_le_right _ _
  obtain ⟨C, hC_nonneg, hC_bound⟩ := exp_neg_rpow_poly_bound hε'_pos
  let err : ℕ → ℝ := fun n => 4 * (n : ℝ) ^ (-(3 * ε' / 2)) + C / (n : ℝ)
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 4 * (n : ℝ) ^ (-(3 * ε' / 2))) atTop (𝓝 (4 * 0)) :=
      ((tendsto_rpow_neg_atTop (show 0 < 3 * ε' / 2 by linarith)).comp
        tendsto_natCast_atTop_atTop).const_mul 4
    have h2 : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    simpa [err] using h1.add h2
  have hlow_tendsto : Tendsto (fun n : ℕ => 1 - err n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub herr_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · have hβ_ev : ∀ᶠ n : ℕ in atTop, β n ≤ (ε' / 2) * Real.log (n : ℝ) / (n : ℝ) :=
      hsub (ε' / 2) (half_pos hε'_pos)
    filter_upwards [eventually_ge_atTop 16, hβ_ev] with n hn16 hβn
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    let D : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 2 - ε'))
    let L : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 + ε'))
    have hL_ge1 : 1 ≤ L := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε') :=
        Real.one_le_rpow hn_ge1 (by linarith)
      have h2 : (1 : ℝ) ≤ (L : ℝ) := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    have hL_le : L + 1 ≤ n := by
      have hlt : (L : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2 + ε') + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le _)
      have hpow : (n : ℝ) ^ ((1 : ℝ) / 2 + ε') ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have h34 := rpow_three_quarters_add_two_le hn16
      have hreal : ((L + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    have hbad_sub :
        (treesFinset n).filter (fun T =>
          ¬ ((n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧
            (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε))) ⊆
        (treesFinset n).filter (fun T => T.diam ≤ D) ∪
          (treesFinset n).filter (fun T => L ≤ T.diam) := by
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTm, hnot⟩
      rw [not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTm, Nat.le_floor ?_⟩)
        have hpow : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - ε') :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        linarith
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTm, Nat.ceil_le.mpr ?_⟩)
        have hpow : (n : ℝ) ^ ((1 : ℝ) / 2 + ε') ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        linarith
    have hbad_ratio :
        ((((treesFinset n).filter (fun T =>
          ¬ ((n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧
            (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε)))).card : ℝ) /
          ((treesFinset n).card : ℝ)) ≤
        ((D + 1 : ℝ) ^ 2) / (n : ℝ) +
          ((L + 1 : ℝ) * (n : ℝ)) * Real.exp (-(((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ)))) := by
      have hcard_union :
          (((treesFinset n).filter (fun T =>
            ¬ ((n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧
              (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε)))).card : ℝ) ≤
          (((treesFinset n).filter (fun T => T.diam ≤ D)).card : ℝ) +
            (((treesFinset n).filter (fun T => L ≤ T.diam)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
      have htrees_pos : (0 : ℝ) < ((treesFinset n).card : ℝ) := by
        exact_mod_cast treesFinset_card_pos hn1
      calc
        ((((treesFinset n).filter (fun T =>
            ¬ ((n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧
              (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε)))).card : ℝ) /
            ((treesFinset n).card : ℝ))
          ≤ ((((treesFinset n).filter (fun T => T.diam ≤ D)).card : ℝ) +
              (((treesFinset n).filter (fun T => L ≤ T.diam)).card : ℝ)) /
              ((treesFinset n).card : ℝ) :=
            div_le_div_of_nonneg_right hcard_union htrees_pos.le
        _ = (((treesFinset n).filter (fun T => T.diam ≤ D)).card : ℝ) /
              ((treesFinset n).card : ℝ) +
            (((treesFinset n).filter (fun T => L ≤ T.diam)).card : ℝ) /
              ((treesFinset n).card : ℝ) := add_div _ _ _
        _ ≤ ((D + 1 : ℝ) ^ 2) / (n : ℝ) +
              ((L + 1 : ℝ) * (n : ℝ)) *
                Real.exp (-(((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ)))) :=
            add_le_add (uniform_diam_lower_tail hn2 D) (uniform_diam_upper_tail hL_ge1 hL_le)
    have hexp_β : Real.exp (β n * ((n - 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ (ε' / 2) := by
      rw [Real.rpow_def_of_pos hn_pos]
      apply Real.exp_le_exp.mpr
      have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      calc
        β n * ((n - 1 : ℕ) : ℝ)
          ≤ β n * (n : ℝ) := mul_le_mul_of_nonneg_left hnm1 (hβ n)
        _ ≤ ((ε' / 2) * Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hβn hn_pos.le
        _ = Real.log (n : ℝ) * (ε' / 2) := by field_simp
    have hlow_err :
        (n : ℝ) ^ (ε' / 2) * (((D + 1 : ℝ) ^ 2) / (n : ℝ)) ≤
          4 * (n : ℝ) ^ (-(3 * ε' / 2)) := by
      have hD_le : (D : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - ε') :=
        Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - ε') :=
        Real.one_le_rpow hn_ge1 (by linarith)
      have hD1 : (D + 1 : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε') := by linarith
      have hD1_sq : (D + 1 : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (1 - 2 * ε') := by
        have hsq : (D + 1 : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε')) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hD1 2
        have hrpow_sq : ((n : ℝ) ^ ((1 : ℝ) / 2 - ε')) ^ (2 : ℕ) = (n : ℝ) ^ (1 - 2 * ε') := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          congr 1; ring
        calc
          (D + 1 : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε')) ^ 2 := hsq
          _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 2 - ε')) ^ (2 : ℕ) := by ring
          _ = 4 * (n : ℝ) ^ (1 - 2 * ε') := by rw [hrpow_sq]
      calc
        (n : ℝ) ^ (ε' / 2) * (((D + 1 : ℝ) ^ 2) / (n : ℝ))
          ≤ (n : ℝ) ^ (ε' / 2) * ((4 * (n : ℝ) ^ (1 - 2 * ε')) / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn_pos.le _)
            exact div_le_div_of_nonneg_right hD1_sq hn_pos.le
        _ = 4 * ((n : ℝ) ^ (ε' / 2) * (n : ℝ) ^ (1 - 2 * ε') / (n : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 4 * (n : ℝ) ^ (-(3 * ε' / 2)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
            congr 2; ring
    have hup_err :
        (n : ℝ) ^ (ε' / 2) *
          (((L + 1 : ℝ) * (n : ℝ)) * Real.exp (-(((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ))))) ≤
          C / (n : ℝ) := by
      have hL_ge : (n : ℝ) ^ ((1 : ℝ) / 2 + ε') ≤ (L : ℝ) := Nat.le_ceil _
      have hL_sq : (n : ℝ) ^ (1 + 2 * ε') ≤ (L : ℝ) * ((L : ℝ) + 1) := by
        have h1 : ((n : ℝ) ^ ((1 : ℝ) / 2 + ε')) ^ (2 : ℕ) = (n : ℝ) ^ (1 + 2 * ε') := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          congr 1; ring
        have h2 : ((n : ℝ) ^ ((1 : ℝ) / 2 + ε')) ^ (2 : ℕ) ≤ (L : ℝ) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hL_ge 2
        nlinarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]
      have hexp_le :
          Real.exp (-(((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ)))) ≤
            Real.exp (-((n : ℝ) ^ (2 * ε') / 2)) := by
        apply Real.exp_le_exp.mpr
        have hdiv : (n : ℝ) ^ (2 * ε') / 2 ≤ ((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ)) := by
          have hr : (n : ℝ) ^ (1 + 2 * ε') / (2 * (n : ℝ)) = (n : ℝ) ^ (2 * ε') / 2 := by
            rw [Real.rpow_add hn_pos, Real.rpow_one]
            field_simp
          rw [← hr]
          exact div_le_div_of_nonneg_right hL_sq (by positivity)
        linarith
      have hpref : (n : ℝ) ^ (ε' / 2) * ((L + 1 : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ (3 : ℕ) := by
        have h1 : (n : ℝ) ^ (ε' / 2) ≤ (n : ℝ) := by
          calc
            (n : ℝ) ^ (ε' / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
            _ = (n : ℝ) := Real.rpow_one _
        have h2 : (L + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hL_le
        calc
          (n : ℝ) ^ (ε' / 2) * ((L + 1 : ℝ) * (n : ℝ))
            ≤ (n : ℝ) * ((n : ℝ) * (n : ℝ)) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hn_pos.le) (by positivity) hn_pos.le
          _ = (n : ℝ) ^ (3 : ℕ) := by ring
      calc
        (n : ℝ) ^ (ε' / 2) *
            (((L + 1 : ℝ) * (n : ℝ)) * Real.exp (-(((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ)))))
          = ((n : ℝ) ^ (ε' / 2) * ((L + 1 : ℝ) * (n : ℝ))) *
              Real.exp (-(((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ)))) := by ring
        _ ≤ (n : ℝ) ^ (3 : ℕ) * Real.exp (-((n : ℝ) ^ (2 * ε') / 2)) :=
            mul_le_mul hpref hexp_le (Real.exp_pos _).le (by positivity)
        _ ≤ C / (n : ℝ) := hC_bound n hn1
    have hreweight := (avgProb_bounds hn1 (hβ n) (fun T =>
      (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧
      (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε))).1
    have hprod_err :
        Real.exp (β n * ((n - 1 : ℕ) : ℝ)) *
          ((((treesFinset n).filter (fun T =>
            ¬ ((n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧
              (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε)))).card : ℝ) /
            ((treesFinset n).card : ℝ)) ≤ err n := by
      calc
        Real.exp (β n * ((n - 1 : ℕ) : ℝ)) *
            ((((treesFinset n).filter (fun T =>
              ¬ ((n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧
                (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε)))).card : ℝ) /
              ((treesFinset n).card : ℝ))
          ≤ (n : ℝ) ^ (ε' / 2) *
              (((D + 1 : ℝ) ^ 2) / (n : ℝ) +
                ((L + 1 : ℝ) * (n : ℝ)) *
                  Real.exp (-(((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ))))) :=
            mul_le_mul hexp_β hbad_ratio (by positivity) (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (ε' / 2) * (((D + 1 : ℝ) ^ 2) / (n : ℝ)) +
            (n : ℝ) ^ (ε' / 2) *
              (((L + 1 : ℝ) * (n : ℝ)) *
                Real.exp (-(((L : ℝ) * ((L : ℝ) + 1)) / (2 * (n : ℝ))))) := mul_add _ _ _
        _ ≤ 4 * (n : ℝ) ^ (-(3 * ε' / 2)) + C / (n : ℝ) := add_le_add hlow_err hup_err
    have hreweight' :
        1 - Real.exp (β n * ((n - 1 : ℕ) : ℝ)) *
            ((((treesFinset n).filter (fun T =>
              ¬ ((n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧
                (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε)))).card : ℝ) /
              ((treesFinset n).card : ℝ)) ≤
          avgProb n (β n) (fun T =>
            (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧
            (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) := by
      convert hreweight
    exact (sub_le_sub_left hprod_err 1).trans hreweight'
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    exact (avgProb_bounds hn1 (hβ n) (fun T =>
      (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (T.diam : ℝ) ∧
      (T.diam : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε))).2

end Squeeze

end OMA.P_arxiv_2410_16830_R1_H1

theorem OMA.solution : OMA.R_arxiv_2410_16830_R1.H1 :=
  fun β hβ hsub ε hε =>
    OMA.P_arxiv_2410_16830_R1_H1.tendsto_avgProb_of_subLogInv β hβ hsub ε hε
