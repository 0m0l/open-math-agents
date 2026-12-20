import OMAReductions.R_arxiv_2210_02711_R1

-- Credit: @dynamicwebpaige
/-!
# Proof of H1 for arxiv-2210.02711.R1

We prove that for every finite graph `H` (in particular, every finite connected locally finite
graph `H`) and every graph `G` of arbitrary cardinality, if `G` admits a packing of `n` disjoint
minor models of `H` for every `n : ℕ`, then `G` admits a countably infinite packing of `ℕ`
disjoint minor models of `H`.

The proof proceeds in three elementary steps:
1. Finite-branch shrinking: any minor model of a finite graph `H` in `G` shrinks to a minor model
   whose branch sets are all finite (hence whose union is finite), keeping one basepoint and one
   connecting edge per adjacent pair of `H` together with finite connecting walks inside each
   branch set.
2. Pigeonhole extension: given any finite vertex set `U` in `G`, a packing of `|U| + 1` disjoint
   minor models contains at least one model disjoint from `U`, which shrinks to a finite-union
   model disjoint from `U`.
3. Recursive construction: well-founded recursion on `ℕ` repeatedly applies pigeonhole extension
   to avoid the finite union of all previously chosen models, yielding `HasPacking ℕ H G`.
-/

namespace OMA.Proof_arxiv_2210_02711_R1_H1

universe u v

/-- If every vertex on a walk `p` in `G.induce S₁` lies in `S₂`, then every vertex on `p` is
reachable from the start of `p` inside `G.induce S₂`. -/
private lemma induce_reachable_of_mem_support {Y : Type v} {G : SimpleGraph Y}
    {S₁ S₂ : Set Y} {a b : S₁} :
    ∀ (p : (G.induce S₁).Walk a b) (hp : ∀ z ∈ p.support, (z : Y) ∈ S₂)
      {u : S₁} (hu : u ∈ p.support),
      (G.induce S₂).Reachable ⟨a.1, hp a p.start_mem_support⟩ ⟨u.1, hp u hu⟩
  | .nil, _hp, _u, hu => by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    subst hu
    exact SimpleGraph.Reachable.refl _
  | .cons (u := a) (v := c) h q, hp, _u, hu => by
    have hq : ∀ z ∈ q.support, (z : Y) ∈ S₂ := fun z hz =>
      hp z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a hz)
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | huq
    · exact SimpleGraph.Reachable.refl _
    · have hadj : (G.induce S₂).Adj ⟨a.1, hp a (by simp)⟩ ⟨c.1, hq c q.start_mem_support⟩ := h
      exact hadj.reachable.trans (induce_reachable_of_mem_support q hq huq)

/-- Any minor model of a finite graph `H` in `G` can be shrunk to a minor model whose branch sets
are all finite (and hence whose total vertex union is finite). -/
private lemma exists_finite_submodel {X : Type u} {Y : Type v}
    {H : SimpleGraph X} {G : SimpleGraph Y} [Finite X]
    (M : OMA.S_arxiv_2210_02711.MinorModel H G) :
    ∃ M' : OMA.S_arxiv_2210_02711.MinorModel H G,
      (∀ x, M'.branch x ⊆ M.branch x) ∧ (⋃ x, M'.branch x).Finite := by
  classical
  let v0 : ∀ x : X, M.branch x := fun x => Classical.choice (M.connected x).nonempty
  let leftPt : ∀ {x x' : X}, H.Adj x x' → M.branch x := fun h =>
    ⟨Classical.choose (M.adjacent h), (Classical.choose_spec (M.adjacent h)).1⟩
  let rightPt : ∀ {x x' : X}, H.Adj x x' → M.branch x' := fun h =>
    ⟨Classical.choose (Classical.choose_spec (M.adjacent h)).2,
      (Classical.choose_spec (Classical.choose_spec (M.adjacent h)).2).1⟩
  have hedge : ∀ {x x' : X} (h : H.Adj x x'), G.Adj (leftPt h).1 (rightPt h).1 := fun h =>
    (Classical.choose_spec (Classical.choose_spec (M.adjacent h)).2).2
  let fL : ∀ x : X, X → M.branch x := fun x x' =>
    if h : H.Adj x x' then leftPt h else v0 x
  let fR : ∀ x : X, X → M.branch x := fun x x' =>
    if h : H.Adj x' x then rightPt h else v0 x
  let T : ∀ x : X, Set (M.branch x) := fun x =>
    {v0 x} ∪ Set.range (fL x) ∪ Set.range (fR x)
  have hT_fin : ∀ x : X, (T x).Finite := fun x =>
    ((Set.finite_singleton (v0 x)).union (Set.finite_range (fL x))).union
      (Set.finite_range (fR x))
  have hv0_mem_T : ∀ x : X, v0 x ∈ T x := fun x =>
    Or.inl (Or.inl (Set.mem_singleton _))
  have hL_mem_T : ∀ {x x' : X} (h : H.Adj x x'), leftPt h ∈ T x := by
    intro x x' h
    refine Or.inl (Or.inr ⟨x', ?_⟩)
    simp [fL, h]
  have hR_mem_T : ∀ {x x' : X} (h : H.Adj x x'), rightPt h ∈ T x' := by
    intro x x' h
    refine Or.inr ⟨x, ?_⟩
    simp [fR, h]
  let walkTo : ∀ (x : X) (v : M.branch x), (G.induce (M.branch x)).Walk (v0 x) v :=
    fun x v => Classical.choice ((M.connected x) (v0 x) v)
  let B' : X → Set Y := fun x =>
    ⋃ v ∈ T x, Subtype.val '' ((walkTo x v).support.toFinset : Set (M.branch x))
  have hB'_sub : ∀ x, B' x ⊆ M.branch x := by
    intro x y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨v, _, u, _, rfl⟩
    exact u.2
  have hB'_fin : ∀ x, (B' x).Finite := fun x =>
    (hT_fin x).biUnion fun v _ => ((walkTo x v).support.toFinset.finite_toSet).image Subtype.val
  have hmem_B'_of_support : ∀ {x : X} {v : M.branch x} (_hv : v ∈ T x)
      {u : M.branch x} (_hu : u ∈ (walkTo x v).support), u.1 ∈ B' x := by
    intro x v hv u hu
    exact Set.mem_iUnion₂.mpr ⟨v, hv, u, List.mem_toFinset.mpr hu, rfl⟩
  have hB'_conn : ∀ x, (G.induce (B' x)).Connected := by
    intro x
    have hv0_B' : (v0 x).1 ∈ B' x :=
      hmem_B'_of_support (hv0_mem_T x) (walkTo x (v0 x)).start_mem_support
    let w0 : B' x := ⟨(v0 x).1, hv0_B'⟩
    have hreach : ∀ w : B' x, (G.induce (B' x)).Reachable w0 w := by
      intro w
      rcases Set.mem_iUnion₂.mp w.2 with ⟨v, hv, u, hu, huw⟩
      have hu' : u ∈ (walkTo x v).support := List.mem_toFinset.mp hu
      have hsup : ∀ z ∈ (walkTo x v).support, (z : Y) ∈ B' x := fun z hz =>
        hmem_B'_of_support hv hz
      have hr := induce_reachable_of_mem_support (walkTo x v) hsup hu'
      have hw_eq : (⟨u.1, hsup u hu'⟩ : B' x) = w := Subtype.ext huw
      simpa [w0, hw_eq] using hr
    exact { preconnected := fun w₁ w₂ => (hreach w₁).symm.trans (hreach w₂), nonempty := ⟨w0⟩ }
  have hB'_disj : Pairwise (fun x x' => Disjoint (B' x) (B' x')) := fun _ _ hne =>
    (M.disjoint hne).mono (hB'_sub _) (hB'_sub _)
  have hB'_adj : ∀ {x x' : X}, H.Adj x x' → ∃ y ∈ B' x, ∃ y' ∈ B' x', G.Adj y y' := by
    intro x x' h
    refine ⟨(leftPt h).1, ?_, (rightPt h).1, ?_, hedge h⟩
    · exact hmem_B'_of_support (hL_mem_T h) (walkTo x (leftPt h)).end_mem_support
    · exact hmem_B'_of_support (hR_mem_T h) (walkTo x' (rightPt h)).end_mem_support
  exact ⟨⟨B', hB'_conn, hB'_disj, hB'_adj⟩, hB'_sub, Set.finite_iUnion hB'_fin⟩

/-- Given a finite set `U` of vertices in `G` and finite packings of `H` of every size, there
exists a minor model of `H` in `G` whose union of branch sets is finite and disjoint from `U`. -/
private lemma exists_finite_model_disjoint {X : Type u} {Y : Type v}
    {H : SimpleGraph X} {G : SimpleGraph Y} [Finite X]
    (hpack : ∀ n : ℕ, OMA.S_arxiv_2210_02711.HasPacking (Fin n) H G)
    {U : Set Y} (hU : U.Finite) :
    ∃ M : OMA.S_arxiv_2210_02711.MinorModel H G,
      (⋃ x, M.branch x).Finite ∧ Disjoint (⋃ x, M.branch x) U := by
  classical
  let S : Finset Y := hU.toFinset
  obtain ⟨Q, hQ⟩ := hpack (S.card + 1)
  have hex : ∃ i : Fin (S.card + 1), Disjoint (⋃ x, (Q i).branch x) U := by
    by_contra hnone
    have hhit : ∀ i : Fin (S.card + 1), ∃ y, y ∈ (⋃ x, (Q i).branch x) ∧ y ∈ U := fun i =>
      Set.not_disjoint_iff.mp (not_exists.mp hnone i)
    let f : Fin (S.card + 1) → S := fun i =>
      ⟨Classical.choose (hhit i), hU.mem_toFinset.mpr (Classical.choose_spec (hhit i)).2⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hval : Classical.choose (hhit i) = Classical.choose (hhit j) :=
        congrArg Subtype.val hij
      have hi : Classical.choose (hhit i) ∈ ⋃ x, (Q i).branch x :=
        (Classical.choose_spec (hhit i)).1
      have hj : Classical.choose (hhit i) ∈ ⋃ x, (Q j).branch x :=
        hval ▸ (Classical.choose_spec (hhit j)).1
      exact Set.disjoint_left.mp (hQ hne) hi hj
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  obtain ⟨i, hi⟩ := hex
  obtain ⟨M', hsub, hfin⟩ := exists_finite_submodel (Q i)
  exact ⟨M', hfin, Disjoint.mono_left (Set.iUnion_mono hsub) hi⟩

/-- Recursive construction of a countably infinite packing of minor models of a finite graph `H`
in `G` from finite packings of arbitrary size. -/
private theorem hasPacking_nat_of_finite {X : Type u} {Y : Type v}
    (H : SimpleGraph X) (G : SimpleGraph Y) [Finite X]
    (hpack : ∀ n : ℕ, OMA.S_arxiv_2210_02711.HasPacking (Fin n) H G) :
    OMA.S_arxiv_2210_02711.HasPacking ℕ H G := by
  let FinModel := { m : OMA.S_arxiv_2210_02711.MinorModel H G // (⋃ x, m.branch x).Finite }
  let step : ∀ (k : ℕ), (∀ i : ℕ, i < k → FinModel) → FinModel := fun k prev =>
    let U : Set Y := ⋃ j : Fin k, ⋃ x, (prev j.1 j.2).1.branch x
    have hU : U.Finite := Set.finite_iUnion fun j => (prev j.1 j.2).2
    let h := exists_finite_model_disjoint hpack hU
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hstep_disj : ∀ (k : ℕ) (prev : ∀ i : ℕ, i < k → FinModel) (i : ℕ) (hi : i < k),
      Disjoint (⋃ x, (step k prev).1.branch x) (⋃ x, (prev i hi).1.branch x) := by
    intro k prev i hi
    let U : Set Y := ⋃ j : Fin k, ⋃ x, (prev j.1 j.2).1.branch x
    have hU : U.Finite := Set.finite_iUnion fun j => (prev j.1 j.2).2
    have hdisj : Disjoint (⋃ x, (step k prev).1.branch x) U :=
      (Classical.choose_spec (exists_finite_model_disjoint hpack hU)).2
    refine Disjoint.mono_right ?_ hdisj
    exact Set.subset_iUnion (fun j : Fin k => ⋃ x, (prev j.1 j.2).1.branch x) ⟨i, hi⟩
  let seq : ℕ → FinModel := WellFounded.fix Nat.lt_wfRel.wf step
  have hdisj_lt : ∀ {i j : ℕ}, i < j →
      Disjoint (⋃ x, (seq j).1.branch x) (⋃ x, (seq i).1.branch x) := by
    intro i j hij
    have hseq : seq j = step j (fun k _ => seq k) := WellFounded.fix_eq Nat.lt_wfRel.wf step j
    rw [hseq]
    exact hstep_disj j (fun k _ => seq k) i hij
  refine ⟨fun n => (seq n).1, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hdisj_lt hlt).symm
  · exact hdisj_lt hgt

end OMA.Proof_arxiv_2210_02711_R1_H1

theorem OMA.solution : OMA.R_arxiv_2210_02711_R1.H1 := by
  intro X Y H G hfin _hconn _hloc hpack
  have : Finite X := hfin
  exact OMA.Proof_arxiv_2210_02711_R1_H1.hasPacking_nat_of_finite H G hpack
