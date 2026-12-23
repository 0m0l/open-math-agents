import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1

/-!
Hall obstructions for the remaining Brandt lower bound.
Credit: @qtyan0721. AI-assisted (OpenAI Codex).
The minimal-deletion setup builds on the parent reduction and the approach
of @bennybuoy in PR #283577.
In a minimal obstruction delete an independent set S all at once. A deficient
family T has a large common set of unavailable positions. Two adjacent red
vertices there force every neighbourhood in T to meet the same two disjoint
sets. In degree two this gives a lower bound on a cut of the multigraph
obtained by suppressing S, in terms of a union of two red neighbourhoods.
-/
namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1_H2_R2
open SimpleGraph Filter

/-- Degree two. For every independent family of two-edge paths a single
    cut crosses all but at most beta + |W| - 2n of the pairs of endpoints,
    where beta is the maximum union size of two red neighbourhoods. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
  G.edgeSet.ncard ≤ 2*n+1 → ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
  ¬ Nonempty (C →g cycleGraph 5) →
  (∀ D : ℕ, (∀ v, (C.neighborSet v).ncard ≤ D) → n < (D+2)^2) →
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W), J.IsContained G →
  Fintype.card W ≤ n → (∀ v, (C.neighborSet v).ncard < Fintype.card W) →
  (∀ x : W, (J.induce {y | y ≠ x}).IsContained Cᶜ) →
  (∀ x, 2 ≤ (J.neighborSet x).ncard) → (∃ x, (J.neighborSet x).ncard = 2) →
  (∀ S : Finset W, S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, ¬ J.Adj x y) →
    (∀ x ∈ S, (J.neighborSet x).ncard = 2) →
    ∃ (T : Finset W) (u v : Fin (2*n-1)), T.Nonempty ∧ T ⊆ S ∧
      2*n + S.card ≤ Fintype.card W + T.card + (C.neighborSet u ∪ C.neighborSet v).ncard ∧
      ∃ (a b : Fin (2*n-1)) (A B : Finset W), C.Adj a b ∧ Disjoint A B ∧
        A.card ≤ (C.neighborSet a).ncard ∧ B.card ≤ (C.neighborSet b).ncard ∧
        ∀ x ∈ T, ∃ y z, J.Adj x y ∧ J.Adj x z ∧ y ∈ A ∧ z ∈ B) →
  J.IsContained Cᶜ

/-- Minimum degree at least three. Every independent family has a subfamily
    with a common cut and a common set Z covered by at most deg(x) red
    neighbourhoods for each x in the subfamily. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
  G.edgeSet.ncard ≤ 2*n+1 → ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
  ¬ Nonempty (C →g cycleGraph 5) →
  (∀ D : ℕ, (∀ v, (C.neighborSet v).ncard ≤ D) → n < (D+2)^2) →
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W), J.IsContained G →
  Fintype.card W ≤ n → (∀ v, (C.neighborSet v).ncard < Fintype.card W) →
  (∀ x : W, (J.induce {y | y ≠ x}).IsContained Cᶜ) →
  (∀ x, 3 ≤ (J.neighborSet x).ncard) →
  (∀ S : Finset W, S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, ¬ J.Adj x y) →
    ∃ (T : Finset W) (Z : Finset (Fin (2*n-1))),
      T.Nonempty ∧ T ⊆ S ∧ 2*n + S.card ≤ Fintype.card W + T.card + Z.card ∧
      (∃ (a b : Fin (2*n-1)) (A B : Finset W), C.Adj a b ∧ Disjoint A B ∧
        A.card ≤ (C.neighborSet a).ncard ∧ B.card ≤ (C.neighborSet b).ncard ∧
        ∀ x ∈ T, ∃ y z, J.Adj x y ∧ J.Adj x z ∧ y ∈ A ∧ z ∈ B) ∧
      ∀ x ∈ T, ∃ U : Finset (Fin (2*n-1)), U.card ≤ (J.neighborSet x).ncard ∧
        ∀ z ∈ Z, ∃ u ∈ U, C.Adj u z) →
  J.IsContained Cᶜ

/-- A simultaneous Hall obstruction, valid for every placement off S.
    The same red edge witnesses both sides of the cut for every row in T. -/
lemma rectangle {n : ℕ} {W : Type} [Fintype W] (J : SimpleGraph W)
    (C : SimpleGraph (Fin (2*n-1))) (hw : Fintype.card W ≤ n)
    (bad : ¬ J.IsContained Cᶜ)
    (S : Finset W) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ J.Adj x y)
    (f : {w // w ∉ S} ↪ Fin (2*n-1))
    (hf : ∀ a b : {w // w ∉ S}, J.Adj a.val b.val → Cᶜ.Adj (f a) (f b)) :
    ∃ (T : Finset W) (Z : Finset (Fin (2*n-1))) (a b : Fin (2*n-1)),
      T.Nonempty ∧ T ⊆ S ∧ 2*n + S.card ≤ Fintype.card W + T.card + Z.card ∧
      a ∈ Z ∧ b ∈ Z ∧ C.Adj a b ∧
      ∀ x ∈ T, ∀ z ∈ Z, ∃ y : {w // w ∉ S}, J.Adj x y.val ∧ C.Adj z (f y) := by
  classical
  let used := Finset.univ.map f
  let L (x : ↥S) := Finset.univ.filter (fun z => z ∉ used ∧
    ∀ y : {w // w ∉ S}, J.Adj x.val y.val → ¬ C.Adj z (f y))
  have no : ¬ ∀ r : Finset ↥S, r.card ≤ (r.biUnion L).card := by
    intro hall
    obtain ⟨g, inj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
    have fresh (x : ↥S) (y : {w // w ∉ S}) : g x ≠ f y := by
      intro e
      exact (Finset.mem_filter.mp (hg x)).2.1
        (e.symm ▸ Finset.mem_map_of_mem f (Finset.mem_univ y))
    have cross (x : ↥S) (y : {w // w ∉ S}) (e : J.Adj x.val y.val) :
        Cᶜ.Adj (g x) (f y) :=
      (compl_adj C _ _).mpr ⟨fresh x y, (Finset.mem_filter.mp (hg x)).2.2 y e⟩
    let p (x : W) := if h : x ∈ S then g ⟨x,h⟩ else f ⟨x,h⟩
    apply bad
    refine isContained_iff_exists_le_comap.mpr ⟨⟨p, ?_⟩, ?_⟩
    · intro x y e
      dsimp [p] at e
      split_ifs at e with hx hy hy
      · exact congrArg Subtype.val (inj e)
      · exact (fresh _ _ e).elim
      · exact (fresh _ _ e.symm).elim
      · exact congrArg Subtype.val (f.injective e)
    · intro x y e
      change Cᶜ.Adj (p x) (p y)
      dsimp [p]
      split_ifs with hx hy hy
      · exact (ind x hx y hy e).elim
      · exact cross _ _ e
      · exact (cross _ _ e.symm).symm
      · exact hf _ _ e
  obtain ⟨r, hr⟩ := not_forall.mp no
  let T := r.image (fun x => x.val)
  let Z := (used ∪ r.biUnion L)ᶜ
  have hT : T.card = r.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hsub : T ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have size : 2*n + S.card ≤ Fintype.card W + T.card + Z.card := by
    have hused : used.card + S.card = Fintype.card W := by
      dsimp [used]
      rw [Finset.card_map, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe]
      have := S.card_le_univ
      omega
    have hu := Finset.card_union_le used (r.biUnion L)
    dsimp [Z]
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hred : ∃ a ∈ Z, ∃ b ∈ Z, C.Adj a b := by
    by_contra h
    have hz : Fintype.card W ≤ Z.card := by
      have := Finset.card_le_card hsub
      omega
    let p := Z.orderEmbOfCardLe hz
    let k := Fintype.equivFin W
    apply bad
    refine isContained_iff_exists_le_comap.mpr
      ⟨k.toEmbedding.trans p.toEmbedding, ?_⟩
    intro x y e
    change Cᶜ.Adj (p (k x)) (p (k y))
    rw [compl_adj]
    exact ⟨p.injective.ne (k.injective.ne (J.ne_of_adj e)), fun hxy =>
      h ⟨_, Z.orderEmbOfCardLe_mem hz (k x), _, Z.orderEmbOfCardLe_mem hz (k y), hxy⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hred
  refine ⟨T,Z,a,b,Finset.card_pos.mp (by omega),hsub,size,ha,hb,hab,?_⟩
  intro x hx z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  have out : z ∉ used ∪ r.biUnion L := Finset.mem_compl.mp hz
  by_contra h
  apply out
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,hv,?_⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => out (Finset.mem_union_left _ e),?_⟩
  exact fun y e yz => h ⟨y,e,yz⟩

/-- All the vertices in T have neighbours on both sides of one cut.
    The common blocker set Z can be covered separately for each such vertex. -/
lemma cut_cover {n : ℕ} {W : Type} [Fintype W] (J : SimpleGraph W)
    (C : SimpleGraph (Fin (2*n-1))) (hw : Fintype.card W ≤ n)
    (hc : C.CliqueFree 3) (bad : ¬ J.IsContained Cᶜ)
    (del : ∀ x : W, (J.induce {y | y ≠ x}).IsContained Cᶜ)
    (S : Finset W) (hs : S.Nonempty) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ J.Adj x y) :
    ∃ (T : Finset W) (Z : Finset (Fin (2*n-1))),
      T.Nonempty ∧ T ⊆ S ∧ 2*n + S.card ≤ Fintype.card W + T.card + Z.card ∧
      (∃ (a b : Fin (2*n-1)) (A B : Finset W), C.Adj a b ∧ Disjoint A B ∧
        A.card ≤ (C.neighborSet a).ncard ∧ B.card ≤ (C.neighborSet b).ncard ∧
        ∀ x ∈ T, ∃ y z, J.Adj x y ∧ J.Adj x z ∧ y ∈ A ∧ z ∈ B) ∧
      ∀ x ∈ T, ∃ U : Finset (Fin (2*n-1)), U.card ≤ (J.neighborSet x).ncard ∧
        ∀ z ∈ Z, ∃ u ∈ U, C.Adj u z := by
  classical
  obtain ⟨v,hv⟩ := hs
  obtain ⟨g,hg⟩ := isContained_iff_exists_le_comap.mp (del v)
  let i : {w // w ∉ S} ↪ {w : W // w ≠ v} :=
    ⟨fun w => ⟨w.val, fun e => w.property (e.symm ▸ hv)⟩,
      fun _ _ e => Subtype.ext (congrArg (fun a : {w : W // w ≠ v} => a.val) e)⟩
  let f := i.trans g
  obtain ⟨T,Z,a,b,ht,sub,size,ha,hb,hab,hit⟩ :=
    rectangle J C hw bad S ind f
      (fun x y e => hg (show (J.induce {w | w ≠ v}).Adj (i x) (i y) from e))
  let j : {w // w ∉ S} ↪ W := ⟨Subtype.val,Subtype.val_injective⟩
  let R (z : Fin (2*n-1)) := Finset.univ.filter (fun w => C.Adj z (f w))
  have bound (z : Fin (2*n-1)) : ((R z).map j).card ≤ (C.neighborSet z).ncard := by
    rw [Finset.card_map, ← Finset.card_map (f := f), ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_
    intro y hy
    obtain ⟨w,hw',rfl⟩ := Finset.mem_map.mp hy
    exact (Finset.mem_filter.mp hw').2
  refine ⟨T,Z,ht,sub,size,⟨a,b,(R a).map j,(R b).map j,hab,?_,bound a,bound b,?_⟩,?_⟩
  · rw [Finset.disjoint_left]
    intro y ay by'
    obtain ⟨w,aw,rfl⟩ := Finset.mem_map.mp ay
    obtain ⟨u,bu,e⟩ := Finset.mem_map.mp by'
    obtain rfl := j.injective e
    exact hc _ (is3Clique_triple_iff.mpr
      ⟨hab,(Finset.mem_filter.mp aw).2,(Finset.mem_filter.mp bu).2⟩)
  · intro x hx
    obtain ⟨y,ey,ay⟩ := hit x hx a ha
    obtain ⟨z,ez,bz⟩ := hit x hx b hb
    exact ⟨_,_,ey,ez,Finset.mem_map_of_mem j (Finset.mem_filter.mpr ⟨Finset.mem_univ y,ay⟩),
      Finset.mem_map_of_mem j (Finset.mem_filter.mpr ⟨Finset.mem_univ z,bz⟩)⟩
  · intro x hx
    let N := Finset.univ.filter (fun w : {w // w ∉ S} => J.Adj x w.val)
    refine ⟨N.map f,?_,?_⟩
    · rw [Finset.card_map, ← Finset.card_map (f := j), ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_
      intro y hy
      obtain ⟨w,hw',rfl⟩ := Finset.mem_map.mp hy
      exact (Finset.mem_filter.mp hw').2
    · intro z hz
      obtain ⟨w,he,had⟩ := hit x hx z hz
      exact ⟨_,Finset.mem_map_of_mem f (Finset.mem_filter.mpr
        ⟨Finset.mem_univ w,he⟩),had.symm⟩

lemma two_cover {V : Type} [Fintype V] (C : SimpleGraph V)
    (Z U : Finset V) (hz : Z.Nonempty) (hu : U.card ≤ 2)
    (cover : ∀ z ∈ Z, ∃ u ∈ U, C.Adj u z) :
    ∃ a b : V, Z.card ≤ (C.neighborSet a ∪ C.neighborSet b).ncard := by
  classical
  obtain ⟨z,hz⟩ := hz
  obtain ⟨a,ha,_⟩ := cover z hz
  by_cases h : U.card = 2
  · obtain ⟨u,v,_,e⟩ := Finset.card_eq_two.mp h
    refine ⟨u,v,?_⟩
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_
    intro t ht
    obtain ⟨w,hw,adj⟩ := cover t ht
    rw [e, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Or.inl adj
    · exact Or.inr adj
  · refine ⟨a,a,?_⟩
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_
    intro t ht
    obtain ⟨w,hw,adj⟩ := cover t ht
    have e := Finset.card_le_one.mp (show U.card ≤ 1 by omega) w hw a ha
    subst w
    exact Or.inl adj

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1.H2 := by
  classical
  intro htwo hthree
  filter_upwards [htwo, hthree, eventually_ge_atTop 1] with n two three hn
  intro G conn edge C hc cycle _ hd
  have all : ∀ l (W : Type) [Fintype W] (J : SimpleGraph W),
      Fintype.card W = l → l ≤ n → J.IsContained G → J.IsContained Cᶜ := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro W _ J hw hl sub
      by_contra bad
      have small (v : Fin (2*n-1)) : (C.neighborSet v).ncard < Fintype.card W := by
        by_contra! big
        apply bad
        apply IsContained.trans _
          (OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1.embed_large_neighborhood
            (⊤ : SimpleGraph (Fin (Fintype.card W))) C hc v big)
        let k := Fintype.equivFin W
        refine isContained_iff_exists_le_comap.mpr ⟨k.toEmbedding, ?_⟩
        intro x y e
        exact k.injective.ne (J.ne_of_adj e)
      have del (x : W) : (J.induce {w | w ≠ x}).IsContained Cᶜ := by
        let U := {w : W | w ≠ x}
        have lt : Fintype.card ↥U < l := by
          rw [← hw]
          exact Fintype.card_lt_of_injective_of_notMem
            (fun w : ↥U => w.val) Subtype.val_injective
            (show x ∉ Set.range (fun w : ↥U => w.val) from fun ⟨w,e⟩ => w.property e)
        apply ih _ lt ↥U (J.induce U) rfl (lt.le.trans hl)
        apply IsContained.trans _ sub
        exact isContained_iff_exists_le_comap.mpr
          ⟨⟨Subtype.val,Subtype.val_injective⟩, fun _ _ e => e⟩
      have prop := cut_cover J C (hw.trans_le hl) hc bad del
      have low (x : W) : 2 ≤ (J.neighborSet x).ncard := by
        have independent : ∀ a ∈ ({x} : Finset W), ∀ b ∈ ({x} : Finset W), ¬ J.Adj a b := by
          simp
        obtain ⟨T,_,⟨t,ht⟩,st,_,cross,_⟩ := prop {x} (Finset.singleton_nonempty x) independent
        obtain rfl := Finset.mem_singleton.mp (st ht)
        obtain ⟨_,_,_,_,_,dj,_,_,cut⟩ := cross
        obtain ⟨y,z,hy,hz,ay,az⟩ := cut _ ht
        by_contra! h
        have eq := (Set.ncard_le_one (s := J.neighborSet t)).mp (by omega) y hy z hz
        exact Finset.disjoint_left.mp dj (eq ▸ ay) az
      by_cases e : ∃ x, (J.neighborSet x).ncard = 2
      · apply bad
        apply two G conn edge C hc cycle hd W J sub (hw.trans_le hl) small del low e
        intro S hs ind deg
        obtain ⟨T,Z,ht,ts,size,cross,cover⟩ := prop S hs ind
        obtain ⟨x,hx⟩ := ht
        obtain ⟨U,hu,hit⟩ := cover x hx
        have hz : Z.Nonempty := Finset.card_pos.mp (by
          have := Finset.card_le_card ts
          omega)
        obtain ⟨u,v,hp⟩ := two_cover C Z U hz (hu.trans (deg x (ts hx)).le) hit
        exact ⟨T,u,v,⟨x,hx⟩,ts,by omega,cross⟩
      · have high (x : W) : 3 ≤ (J.neighborSet x).ncard := by
          have := low x
          have ne : (J.neighborSet x).ncard ≠ 2 := fun h => e ⟨x,h⟩
          omega
        exact bad (three G conn edge C hc cycle hd W J sub (hw.trans_le hl) small del high prop)
  exact all n (Fin n) G (Fintype.card_fin n) le_rfl (IsContained.refl G)

end OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1_H2_R2
