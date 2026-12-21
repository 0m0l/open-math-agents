import OMAStatements.S_arxiv_2210_02711

-- Credit: @dynamicwebpaige
/-!
# Reduction R1 for arxiv-2210.02711 (connected locally finite graph minor packing)

We unconditionally prove the downward reduction of the connected locally finite graph minor
packing conjecture from arbitrary universes `(Type u, Type v)` to `(Type, Type)`:
1. Every connected locally finite graph `H` has a countable vertex set (`Countable X`).
2. Every minor model of a locally finite graph `H` in any graph `G` shrinks to a minor model whose
   branch sets are all finite (and hence whose total vertex union is countable when `H` is
   connected).
3. Given finite packings of `H` of every size `n : ℕ` in `G`, shrinking every model and taking the
   union over all `n` and `i : Fin n` extracts a countable induced subgraph of `G` and transports
   both `H` and `G` to `Type` (`Type 0`).

We then split the resulting `Type` conjecture along the exact literature boundary:
* `H1`: the finite pattern graph case (`Finite X`);
* `H2`: the infinite connected locally finite case (`Infinite X`), left open in arxiv-2210.02711.
-/

namespace OMA.R_arxiv_2210_02711_R1

universe u v

/-- A surjective graph homomorphism preserves connectedness. -/
private lemma connected_of_surjective_map {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : V₁ → V₂) (hsurj : Function.Surjective φ)
    (hmap : ∀ {a b : V₁}, G₁.Adj a b → G₂.Adj (φ a) (φ b))
    (hc : G₁.Connected) : G₂.Connected := by
  let hom : G₁ →g G₂ := ⟨φ, @hmap⟩
  refine { preconnected := ?_, nonempty := ⟨φ (Classical.choice hc.nonempty)⟩ }
  intro w₁ w₂
  obtain ⟨v₁, rfl⟩ := hsurj w₁
  obtain ⟨v₂, rfl⟩ := hsurj w₂
  obtain ⟨p⟩ := hc v₁ v₂
  exact ⟨p.map hom⟩

/-- Every connected locally finite graph has a countable vertex set. -/
theorem countable_of_connected_locallyFinite {X : Type u} {H : SimpleGraph X}
    (hconn : H.Connected) (hloc : ∀ x, (H.neighborSet x).Finite) :
    Countable X := by
  let x₀ : X := Classical.choice hconn.nonempty
  let ball : ℕ → Set X := Nat.rec {x₀} (fun _ s => s ∪ ⋃ x ∈ s, H.neighborSet x)
  have hball_fin : ∀ d : ℕ, (ball d).Finite := by
    intro d
    induction d with
    | zero => exact Set.finite_singleton x₀
    | succ d ih => exact ih.union (ih.biUnion fun x _ => hloc x)
  have hball_walk : ∀ {a b : X} (w : H.Walk a b) (d : ℕ),
      a ∈ ball d → b ∈ ball (d + w.length) := by
    intro a b w
    induction w with
    | nil =>
      intro d ha
      simpa using ha
    | @cons a c b h q ih =>
      intro d ha
      have hc : c ∈ ball (d + 1) :=
        Or.inr (Set.mem_iUnion₂.mpr ⟨a, ha, (H.mem_neighborSet a c).mpr h⟩)
      have hb := ih (d + 1) hc
      simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm 1 q.length] using hb
  have huniv : (Set.univ : Set X) ⊆ ⋃ d : ℕ, ball d := by
    intro x _
    obtain ⟨w⟩ := hconn x₀ x
    exact Set.mem_iUnion.mpr ⟨0 + w.length, hball_walk w 0 (Set.mem_singleton x₀)⟩
  have hcnt : (Set.univ : Set X).Countable :=
    (Set.countable_iUnion fun d => (hball_fin d).countable).mono huniv
  exact Set.countable_univ_iff.mp hcnt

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

/-- Every minor model of a locally finite graph `H` in `G` shrinks to a minor model whose branch
sets are all finite. -/
theorem exists_finite_branch_submodel {X : Type u} {Y : Type v}
    {H : SimpleGraph X} {G : SimpleGraph Y}
    (hloc : ∀ x, (H.neighborSet x).Finite)
    (M : OMA.S_arxiv_2210_02711.MinorModel H G) :
    ∃ M' : OMA.S_arxiv_2210_02711.MinorModel H G,
      (∀ x, M'.branch x ⊆ M.branch x) ∧ (∀ x, (M'.branch x).Finite) := by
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
    {v0 x} ∪ (fL x '' H.neighborSet x) ∪ (fR x '' H.neighborSet x)
  have hT_fin : ∀ x : X, (T x).Finite := fun x =>
    ((Set.finite_singleton (v0 x)).union ((hloc x).image (fL x))).union ((hloc x).image (fR x))
  have hv0_mem_T : ∀ x : X, v0 x ∈ T x := fun x =>
    Or.inl (Or.inl (Set.mem_singleton _))
  have hL_mem_T : ∀ {x x' : X} (h : H.Adj x x'), leftPt h ∈ T x := by
    intro x x' h
    refine Or.inl (Or.inr ⟨x', (H.mem_neighborSet x x').mpr h, ?_⟩)
    simp [fL, h]
  have hR_mem_T : ∀ {x x' : X} (h : H.Adj x x'), rightPt h ∈ T x' := by
    intro x x' h
    refine Or.inr ⟨x, (H.mem_neighborSet x' x).mpr h.symm, ?_⟩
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
  exact ⟨⟨B', hB'_conn, hB'_disj, hB'_adj⟩, hB'_sub, hB'_fin⟩

/-- Pull back a packing whose branch sets all lie in `Y_sub` along equivalences `X ≃ X₀` and
`Y_sub ≃ Y₀`. -/
private lemma hasPacking_pullback {X : Type u} {Y : Type v} {X₀ Y₀ I : Type}
    {H : SimpleGraph X} {G : SimpleGraph Y} {Y_sub : Set Y}
    (eX : X ≃ X₀) (eY : Y_sub ≃ Y₀)
    (P : I → OMA.S_arxiv_2210_02711.MinorModel H G)
    (hP_disj : Pairwise (fun i j => Disjoint (⋃ x, (P i).branch x) (⋃ x, (P j).branch x)))
    (hP_sub : ∀ i x, (P i).branch x ⊆ Y_sub) :
    OMA.S_arxiv_2210_02711.HasPacking I (H.comap eX.symm) ((G.induce Y_sub).comap eY.symm) := by
  let H₀ : SimpleGraph X₀ := H.comap eX.symm
  let G₀ : SimpleGraph Y₀ := (G.induce Y_sub).comap eY.symm
  let model₀ : I → OMA.S_arxiv_2210_02711.MinorModel H₀ G₀ := fun i =>
    let B₀ : X₀ → Set Y₀ := fun a => { z : Y₀ | (eY.symm z).1 ∈ (P i).branch (eX.symm a) }
    { branch := B₀
      connected := fun a => by
        let φ : (P i).branch (eX.symm a) → B₀ a := fun y =>
          ⟨eY ⟨y.1, hP_sub i (eX.symm a) y.2⟩, by simp [B₀, y.2]⟩
        refine connected_of_surjective_map φ ?_ ?_ ((P i).connected (eX.symm a))
        · intro z
          refine ⟨⟨(eY.symm z.1).1, z.2⟩, Subtype.ext ?_⟩
          simp [φ]
        · intro y₁ y₂ hadj
          simpa [G₀, φ] using hadj
      disjoint := fun a₁ a₂ hne =>
        Set.disjoint_left.mpr fun z hz₁ hz₂ =>
          Set.disjoint_left.mp ((P i).disjoint (eX.symm.injective.ne hne)) hz₁ hz₂
      adjacent := fun {a₁ a₂} hadj => by
        obtain ⟨y₁, hy₁, y₂, hy₂, hgy⟩ := (P i).adjacent hadj
        refine ⟨eY ⟨y₁, hP_sub i (eX.symm a₁) hy₁⟩, by simp [B₀, hy₁],
          eY ⟨y₂, hP_sub i (eX.symm a₂) hy₂⟩, by simp [B₀, hy₂], ?_⟩
        simpa [G₀] using hgy }
  refine ⟨model₀, fun i j hij => Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_⟩
  rcases Set.mem_iUnion.mp hz₁ with ⟨a₁, ha₁⟩
  rcases Set.mem_iUnion.mp hz₂ with ⟨a₂, ha₂⟩
  exact Set.disjoint_left.mp (hP_disj hij)
    (Set.mem_iUnion.mpr ⟨eX.symm a₁, ha₁⟩) (Set.mem_iUnion.mpr ⟨eX.symm a₂, ha₂⟩)

/-- Push forward a packing from `(H.comap eX.symm, (G.induce Y_sub).comap eY.symm)` back to
`(H, G)`. -/
private lemma hasPacking_pushforward {X : Type u} {Y : Type v} {X₀ Y₀ I : Type}
    {H : SimpleGraph X} {G : SimpleGraph Y} {Y_sub : Set Y}
    (eX : X ≃ X₀) (eY : Y_sub ≃ Y₀)
    (hpack₀ : OMA.S_arxiv_2210_02711.HasPacking I
      (H.comap eX.symm) ((G.induce Y_sub).comap eY.symm)) :
    OMA.S_arxiv_2210_02711.HasPacking I H G := by
  let H₀ : SimpleGraph X₀ := H.comap eX.symm
  let G₀ : SimpleGraph Y₀ := (G.induce Y_sub).comap eY.symm
  let emb : Y₀ → Y := fun z => (eY.symm z).1
  have hemb_inj : Function.Injective emb := Subtype.val_injective.comp eY.symm.injective
  obtain ⟨Q, hQ_disj⟩ := hpack₀
  let model : I → OMA.S_arxiv_2210_02711.MinorModel H G := fun i =>
    let B : X → Set Y := fun x => emb '' (Q i).branch (eX x)
    { branch := B
      connected := fun x => by
        let φ : (Q i).branch (eX x) → B x := fun z => ⟨emb z.1, ⟨z.1, z.2, rfl⟩⟩
        refine connected_of_surjective_map φ ?_ ?_ ((Q i).connected (eX x))
        · rintro ⟨y, ⟨z, hz, rfl⟩⟩
          exact ⟨⟨z, hz⟩, rfl⟩
        · intro z₁ z₂ hadj
          exact hadj
      disjoint := fun x₁ x₂ hne => Set.disjoint_left.mpr fun y hy₁ hy₂ => by
        rcases hy₁ with ⟨z₁, hz₁, rfl⟩
        rcases hy₂ with ⟨z₂, hz₂, hzeq⟩
        have hzz : z₁ = z₂ := hemb_inj hzeq.symm
        subst hzz
        exact Set.disjoint_left.mp ((Q i).disjoint (eX.injective.ne hne)) hz₁ hz₂
      adjacent := fun {x₁ x₂} hadj => by
        have hadj₀ : H₀.Adj (eX x₁) (eX x₂) := by simpa [H₀] using hadj
        obtain ⟨z₁, hz₁, z₂, hz₂, hgz⟩ := (Q i).adjacent hadj₀
        exact ⟨emb z₁, ⟨z₁, hz₁, rfl⟩, emb z₂, ⟨z₂, hz₂, rfl⟩, hgz⟩ }
  refine ⟨model, fun i j hij => Set.disjoint_left.mpr fun y hy₁ hy₂ => ?_⟩
  rcases Set.mem_iUnion.mp hy₁ with ⟨x₁, z₁, hz₁, rfl⟩
  rcases Set.mem_iUnion.mp hy₂ with ⟨x₂, z₂, hz₂, hzeq⟩
  have hzz : z₁ = z₂ := hemb_inj hzeq.symm
  subst hzz
  exact Set.disjoint_left.mp (hQ_disj hij)
    (Set.mem_iUnion.mpr ⟨eX x₁, hz₁⟩) (Set.mem_iUnion.mpr ⟨eX x₂, hz₂⟩)

def H1 : Prop :=
  ∀ (X : Type) (Y : Type) (H : SimpleGraph X) (G : SimpleGraph Y),
    Finite X → H.Connected → (∀ x, (H.neighborSet x).Finite) →
    (∀ n : ℕ, OMA.S_arxiv_2210_02711.HasPacking (Fin n) H G) →
    OMA.S_arxiv_2210_02711.HasPacking ℕ H G

def H2 : Prop :=
  ∀ (X : Type) (Y : Type) (H : SimpleGraph X) (G : SimpleGraph Y),
    Infinite X → H.Connected → (∀ x, (H.neighborSet x).Finite) →
    (∀ n : ℕ, OMA.S_arxiv_2210_02711.HasPacking (Fin n) H G) →
    OMA.S_arxiv_2210_02711.HasPacking ℕ H G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_02711.main := by
  intro h1 h2 X Y H G hconn hloc hpack
  have hX_cnt : Countable X := countable_of_connected_locallyFinite hconn hloc
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat X
  let eX : X ≃ Set.range f := Equiv.ofInjective f hf
  let P : ∀ n : ℕ, Fin n → OMA.S_arxiv_2210_02711.MinorModel H G :=
    fun n => Classical.choose (hpack n)
  have hP_disj : ∀ n : ℕ, Pairwise (fun i j : Fin n =>
      Disjoint (⋃ x, (P n i).branch x) (⋃ x, (P n j).branch x)) :=
    fun n => Classical.choose_spec (hpack n)
  let P' : ∀ n : ℕ, Fin n → OMA.S_arxiv_2210_02711.MinorModel H G :=
    fun n i => Classical.choose (exists_finite_branch_submodel hloc (P n i))
  have hP'_sub : ∀ n i x, (P' n i).branch x ⊆ (P n i).branch x :=
    fun n i => (Classical.choose_spec (exists_finite_branch_submodel hloc (P n i))).1
  have hP'_fin : ∀ n i x, ((P' n i).branch x).Finite :=
    fun n i => (Classical.choose_spec (exists_finite_branch_submodel hloc (P n i))).2
  have hP'_disj : ∀ n : ℕ, Pairwise (fun i j : Fin n =>
      Disjoint (⋃ x, (P' n i).branch x) (⋃ x, (P' n j).branch x)) := fun n _ _ hij =>
    (hP_disj n hij).mono (Set.iUnion_mono (hP'_sub n _)) (Set.iUnion_mono (hP'_sub n _))
  let Y_sub : Set Y := ⋃ n : ℕ, ⋃ i : Fin n, ⋃ x : X, (P' n i).branch x
  have hY_cnt : Y_sub.Countable :=
    Set.countable_iUnion fun n =>
      Set.countable_iUnion fun i =>
        Set.countable_iUnion fun x => (hP'_fin n i x).countable
  have : Countable Y_sub := hY_cnt.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat Y_sub
  let eY : Y_sub ≃ Set.range g := Equiv.ofInjective g hg
  let H₀ : SimpleGraph (Set.range f) := H.comap eX.symm
  let G₀ : SimpleGraph (Set.range g) := (G.induce Y_sub).comap eY.symm
  have hH₀_conn : H₀.Connected :=
    connected_of_surjective_map eX eX.surjective (fun hadj => by simpa [H₀] using hadj) hconn
  have hH₀_loc : ∀ a, (H₀.neighborSet a).Finite := fun a =>
    (hloc (eX.symm a)).preimage eX.symm.injective.injOn
  have hpack₀ : ∀ n : ℕ, OMA.S_arxiv_2210_02711.HasPacking (Fin n) H₀ G₀ := by
    intro n
    refine hasPacking_pullback eX eY (P' n) (hP'_disj n) ?_
    intro i x y hy
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨x, hy⟩⟩⟩
  have hnat₀ : OMA.S_arxiv_2210_02711.HasPacking ℕ H₀ G₀ := by
    rcases finite_or_infinite X with hfin | hinf
    · exact h1 (Set.range f) (Set.range g) H₀ G₀ (Finite.of_equiv X eX) hH₀_conn hH₀_loc hpack₀
    · exact h2 (Set.range f) (Set.range g) H₀ G₀ (eX.infinite_iff.mp hinf) hH₀_conn hH₀_loc hpack₀
  exact hasPacking_pushforward eX eY hnat₀

end OMA.R_arxiv_2210_02711_R1
