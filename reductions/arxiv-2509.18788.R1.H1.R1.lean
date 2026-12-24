import OMAReductions.R_arxiv_2509_18788_R1

/-!
# Cutting and switching in the prescribed-post arboreal bunkbed

Fix the set T of vertical edges. Sort every forest into a finite class
by its projection U onto unordered base pairs (including loops at posts)
and its number d of edges. The two connectivity counts in a class are
exactly equal whenever deleting the posts separates the base endpoints
in U. This holds separately in each degree, including for graphs where
the original unprojected base graph has no such separation.

To see it, exchange layers along every edge touching the side containing v.
At a post the switched edge can attach to the other end of the mandatory
vertical edge. The transformation generally does not come from a vertex
automorphism. The lemmas lift_walk and lift_forest handle this by lifting
walks modulo fixed edges and adding the other edges one at a time.

Only supports retaining a bypass need to be tested. The remaining two
sufficient conditions are integer counting inequalities. The first has
d = |U|, so this is the alternating coloring model of Conjecture 2.7 in
Ayyer, Linusson and Ravichandran, arXiv:2509.18788, on the projected graph.
The second has d > |U| and allows repeated horizontal pairs. In particular
the sign conditions here are coefficientwise and are not claimed to be
necessary for the original fugacity inequality. Neither is proved here.
-/

namespace OMA.R_arxiv_2509_18788_R1_H1_R1
open OMA.S_arxiv_2509_18788 OMA.R_arxiv_2509_18788_R1
open SimpleGraph

open Classical

/-- The coloring problem. No pair in the projection has been used twice. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T : Finset V)
      (u v : V), T.Nonempty → u ≠ v → u ∉ T → v ∉ T →
    ∀ (U : Finset (Sym2 V)) (d : ℕ), d = U.card →
    (¬ ∃ S : Finset V, u ∉ S ∧ v ∈ S ∧ (∀ x ∈ S, x ∉ T) ∧
      ∀ a b, s(a,b) ∈ U → a ∉ T → b ∉ T → (a ∈ S ↔ b ∈ S)) →
    let A := fun j : Fin 2 => (bunkbed G).edgeFinset.powerset.filter
      (fun F : Finset (Sym2 (V × Fin 2)) => (fromEdgeSet (↑F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧
        (∀ x, s((x,0),(x,1)) ∈ F ↔ x ∈ T) ∧ Conn F (u,0) (v,j) ∧
        F.image (Sym2.map Prod.fst) = U ∧ F.card = d)
    (A 1).card ≤ (A 0).card

/-- The remaining coefficient test has at least one horizontal pair present on both layers. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T : Finset V)
      (u v : V), T.Nonempty → u ≠ v → u ∉ T → v ∉ T →
    ∀ (U : Finset (Sym2 V)) (d : ℕ), U.card < d →
    (¬ ∃ S : Finset V, u ∉ S ∧ v ∈ S ∧ (∀ x ∈ S, x ∉ T) ∧
      ∀ a b, s(a,b) ∈ U → a ∉ T → b ∉ T → (a ∈ S ↔ b ∈ S)) →
    let A := fun j : Fin 2 => (bunkbed G).edgeFinset.powerset.filter
      (fun F : Finset (Sym2 (V × Fin 2)) => (fromEdgeSet (↑F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧
        (∀ x, s((x,0),(x,1)) ∈ F ↔ x ∈ T) ∧ Conn F (u,0) (v,j) ∧
        F.image (Sym2.map Prod.fst) = U ∧ F.card = d)
    (A 1).card ≤ (A 0).card

section
variable {V : Type}
theorem grow_iff (F : Finset (Sym2 V)) [DecidableEq V] (x y : V) :
    (fromEdgeSet (↑(insert s(x,y) F) : Set (Sym2 V))).IsAcyclic ↔
      (fromEdgeSet (↑F : Set (Sym2 V))).IsAcyclic ∧
        ((fromEdgeSet (↑F : Set (Sym2 V))).Reachable x y →
          x = y ∨ (fromEdgeSet (↑F : Set (Sym2 V))).Adj x y) := by
  rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, fromEdgeSet_union]
  exact isAcyclic_sup_fromEdgeSet_iff

theorem lift_walk (F : Finset (Sym2 V)) (σ : Equiv.Perm (Sym2 V)) (τ : V → V)
    (rule : ∀ x y, s(x,y) ∈ F.map σ.toEmbedding →
      ∃ c d, σ.symm s(x,y) = s(c,d) ∧
        (fromEdgeSet (↑F : Set (Sym2 V))).Reachable (τ x) c ∧
        (fromEdgeSet (↑F : Set (Sym2 V))).Reachable (τ y) d)
    (a b : V) (h : (fromEdgeSet (↑(F.map σ.toEmbedding) : Set (Sym2 V))).Reachable a b) :
    (fromEdgeSet (↑F : Set (Sym2 V))).Reachable (τ a) (τ b) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | @cons x y z adj _ ih =>
    have he : s(x,y) ∈ F.map σ.toEmbedding := by
      rw [fromEdgeSet_adj] at adj
      exact adj.1
    obtain ⟨c,d,e,hx,hy⟩ := rule x y he
    rw [Finset.mem_map_equiv,e] at he
    have cd : (fromEdgeSet (↑F : Set (Sym2 V))).Reachable c d := by
      by_cases hcd : c = d
      · subst d; exact .refl _
      · apply Adj.reachable
        rw [fromEdgeSet_adj]
        exact ⟨he,hcd⟩
    exact hx.trans (cd.trans (hy.symm.trans ih))

theorem lift_forest [DecidableEq V] (B : Finset (Sym2 V)) (σ : Equiv.Perm (Sym2 V))
    (τ : V → V) (fix : ∀ e ∈ B, σ e = e)
    (F : Finset (Sym2 V)) (sub : B ⊆ F)
    (rule : ∀ x y, s(x,y) ∈ F.map σ.toEmbedding →
      ∃ c d, σ.symm s(x,y) = s(c,d) ∧ c ≠ d ∧
        (fromEdgeSet (↑B : Set (Sym2 V))).Reachable (τ x) c ∧
        (fromEdgeSet (↑B : Set (Sym2 V))).Reachable (τ y) d)
    (haf : (fromEdgeSet (↑F : Set (Sym2 V))).IsAcyclic) :
    (fromEdgeSet (↑(F.map σ.toEmbedding) : Set (Sym2 V))).IsAcyclic := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : F = B
    · subst F
      have idb : B.map σ.toEmbedding = B := by
        ext e
        rw [Finset.mem_map]
        constructor
        · rintro ⟨a,ha,he⟩
          change σ a = e at he
          rwa [← he,fix a ha]
        · intro hb
          exact ⟨e,hb,fix e hb⟩
      rwa [idb]
    have lt : B ⊂ F := ⟨sub,fun s => h (Finset.Subset.antisymm s sub)⟩
    obtain ⟨e,he,hb⟩ := (Finset.ssubset_iff_of_subset sub).mp lt
    let G := F.erase e
    have glt : G ⊂ F := Finset.erase_ssubset he
    have gb : B ⊆ G := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, sub hj⟩
    have bg : fromEdgeSet (↑B : Set (Sym2 V)) ≤ fromEdgeSet (↑G : Set (Sym2 V)) :=
      fromEdgeSet_mono gb
    have rng : G.map σ.toEmbedding ⊆ F.map σ.toEmbedding :=
      Finset.map_subset_map.mpr glt.1
    have hg := ih G glt gb (fun x y hxy => rule x y (rng hxy))
      (haf.anti (fromEdgeSet_mono glt.1))
    obtain ⟨x,y,exy⟩ : ∃ x y, σ e = s(x,y) := by
      generalize σ e = j
      exact Sym2.inductionOn j fun x y => ⟨x,y,rfl⟩
    have m : s(x,y) ∈ F.map σ.toEmbedding := by
      rw [← exy, Finset.mem_map_equiv, Equiv.symm_apply_apply]
      exact he
    obtain ⟨c,d,hcd,ne,px,py⟩ := rule x y m
    rw [← exy,Equiv.symm_apply_apply] at hcd
    have eg : insert s(c,d) G = F := by rw [← hcd]; exact Finset.insert_erase he
    have em : F.map σ.toEmbedding = insert s(x,y) (G.map σ.toEmbedding) := by
      change F.map σ.toEmbedding = insert s(x,y) ((F.erase e).map σ.toEmbedding)
      rw [← exy]
      have hf := congrArg (fun w => Finset.map σ.toEmbedding w) (Finset.insert_erase he).symm
      simpa only [Finset.map_insert,Equiv.coe_toEmbedding] using hf
    rw [em,grow_iff]
    refine ⟨hg,fun reach => False.elim ?_⟩
    have r := lift_walk G σ τ (by
      intro i j h
      obtain ⟨k,l,e',_,pk,pl⟩ := rule _ _ (rng h)
      exact ⟨k,l,e',pk.mono bg,pl.mono bg⟩) x y reach
    have rcd := (px.mono bg).symm.trans (r.trans (py.mono bg))
    have old := ((grow_iff G c d).mp (by rwa [eg])).2 rcd
    have mem : s(c,d) ∈ G := by
      have adj := old.resolve_left ne
      rw [fromEdgeSet_adj] at adj
      exact adj.1
    rw [← hcd] at mem
    exact Finset.notMem_erase _ _ mem

-- The simultaneous layer flip in the sibling solution is due to @zianyan233.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/arxiv-2509.18788.R1.H2.lean (via LTS Wiki)
-- Here the edge flip is restricted to edges touching one side of a cut.

variable [DecidableEq V]

theorem turn (G : SimpleGraph V) (S : Finset V) :
    ∃ σ : Equiv.Perm (Sym2 (V × Fin 2)),
      σ.symm = σ ∧
      (∀ x y : V × Fin 2, σ s(x,y) =
        if x.1 ∈ S ∨ y.1 ∈ S then
          s((x.1, Equiv.swap 0 1 x.2), (y.1, Equiv.swap 0 1 y.2)) else s(x,y)) ∧
      (∀ x : V, σ s((x,0),(x,1)) = s((x,0),(x,1))) ∧
      (∀ e, σ e ∈ (bunkbed G).edgeSet ↔ e ∈ (bunkbed G).edgeSet) ∧
      (∀ e, Sym2.map Prod.fst (σ e) = Sym2.map Prod.fst e) := by
  classical
  let L : Equiv.Perm (V × Fin 2) := (Equiv.refl V).prodCongr (Equiv.swap 0 1)
  let r := fun e : Sym2 (V × Fin 2) =>
    if ∃ x ∈ e, x.1 ∈ S then Sym2.map L e else e
  have step (x y : V × Fin 2) : r s(x,y) =
      if x.1 ∈ S ∨ y.1 ∈ S then s(L x,L y) else s(x,y) := by
    have h : (∃ z ∈ s(x,y), z.1 ∈ S) ↔ x.1 ∈ S ∨ y.1 ∈ S := by
      simp only [Sym2.mem_iff]
      grind
    simp only [r,h,Sym2.map_mk]
  have inv : Function.Involutive r := by
    intro e
    refine Sym2.inductionOn e fun x y => ?_
    rw [step]
    split
    · rw [step,if_pos (by assumption)]
      rcases x with ⟨x,i⟩
      rcases y with ⟨y,j⟩
      simp [L,Equiv.swap_apply_self]
    · rw [step,if_neg (by assumption)]
  let σ : Equiv.Perm (Sym2 (V × Fin 2)) := ⟨r,r,inv,inv⟩
  refine ⟨σ,rfl,fun x y => step x y,?_,?_,?_⟩
  · intro x
    change r _ = _
    rw [step]
    split
    · simp [L]
    · rfl
  · intro e
    refine Sym2.inductionOn e fun x y => ?_
    change r _ ∈ _ ↔ _
    rw [step]
    split
    · change (bunkbed G).Adj (L x) (L y) ↔ (bunkbed G).Adj x y
      simp only [bunkbed,SimpleGraph.fromRel_adj, ne_eq, Equiv.apply_eq_iff_eq]
      simp [L]
    · rfl
  · intro e
    refine Sym2.inductionOn e fun x y => ?_
    change Sym2.map Prod.fst (r _) = _
    rw [step]
    split <;> rfl

omit [DecidableEq V] in
theorem vertical {B : Finset (Sym2 (V × Fin 2))} (x : V) (i j : Fin 2)
    (h : s((x,0),(x,1)) ∈ B) : Conn B (x,i) (x,j) := by
  have r : Conn B (x,0) (x,1) := by
    unfold Conn
    apply Adj.reachable
    rw [fromEdgeSet_adj]
    exact ⟨h,by simp⟩
  fin_cases i <;> fin_cases j
  · exact Reachable.refl _
  · exact r
  · exact (show (fromEdgeSet (↑B : Set (Sym2 (V × Fin 2)))).Reachable _ _ from r).symm
  · exact Reachable.refl _

theorem turn_lift (G : SimpleGraph V) (S T : Finset V)
    (U : Finset (Sym2 V))
    (cut : ∀ a b : V, s(a,b) ∈ U → a ∉ T → b ∉ T → (a ∈ S ↔ b ∈ S))
    (σ : Equiv.Perm (Sym2 (V × Fin 2))) (sym : σ.symm = σ)
    (step : ∀ x y : V × Fin 2, σ s(x,y) =
        if x.1 ∈ S ∨ y.1 ∈ S then
          s((x.1, Equiv.swap 0 1 x.2), (y.1, Equiv.swap 0 1 y.2)) else s(x,y))
    (fix : ∀ x : V, σ s((x,0),(x,1)) = s((x,0),(x,1)))
    (proj : ∀ e, Sym2.map Prod.fst (σ e) = Sym2.map Prod.fst e)
    (F : Finset (Sym2 (V × Fin 2))) (hF : ∀ e ∈ F, e ∈ (bunkbed G).edgeSet)
    (post : ∀ x, s((x,0),(x,1)) ∈ F ↔ x ∈ T)
    (shadow : F.image (Sym2.map Prod.fst) = U)
    (disj : ∀ x ∈ S, x ∉ T) :
    let τ := fun x : V × Fin 2 =>
      if x.1 ∈ S then (x.1,Equiv.swap 0 1 x.2) else x
    ((fromEdgeSet (↑F : Set (Sym2 (V × Fin 2)))).IsAcyclic →
      (fromEdgeSet (↑(F.map σ.toEmbedding) : Set (Sym2 (V × Fin 2)))).IsAcyclic) ∧
    (∀ x y, Conn (F.map σ.toEmbedding) x y → Conn F (τ x) (τ y)) := by
  classical
  intro τ
  let B := T.image fun x => s((x,(0:Fin 2)),(x,(1:Fin 2)))
  have sub : B ⊆ F := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact (post _).mpr ha
  have hs : ∀ e ∈ B, σ e = e := by
    intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    exact fix a
  have rule : ∀ x y, s(x,y) ∈ F.map σ.toEmbedding →
      ∃ c d, σ.symm s(x,y) = s(c,d) ∧ c ≠ d ∧ Conn B (τ x) c ∧ Conn B (τ y) d := by
    intro x y h
    rw [Finset.mem_map_equiv,sym] at h
    have shadowxy : s(x.1,y.1) ∈ U := by
      rw [← shadow]
      exact Finset.mem_image.mpr ⟨_,h,proj _⟩
    have edge := hF _ h
    rw [sym, step]
    rw [step] at edge
    split
    next hh =>
      rw [if_pos hh] at edge
      refine ⟨_,_,rfl,(by rw [mem_edgeSet] at edge; exact edge.ne),?_,?_⟩
      · by_cases hx : x.1 ∈ S
        · simp only [τ, if_pos hx]; exact Reachable.refl _
        have hy := hh.resolve_left hx
        have ht : x.1 ∈ T := by
          by_contra he
          exact hx ((cut _ _ shadowxy he (disj _ hy)).mpr hy)
        simp only [τ, if_neg hx]
        exact vertical x.1 _ _ (Finset.mem_image.mpr ⟨_,ht,rfl⟩)
      · by_cases hy : y.1 ∈ S
        · simp only [τ, if_pos hy]; exact Reachable.refl _
        have hx := hh.resolve_right hy
        have ht : y.1 ∈ T := by
          by_contra he
          exact hy ((cut _ _ shadowxy (disj _ hx) he).mp hx)
        simp only [τ, if_neg hy]
        exact vertical y.1 _ _ (Finset.mem_image.mpr ⟨_,ht,rfl⟩)
    next hh =>
      rw [if_neg hh] at edge
      obtain ⟨hx,hy⟩ := not_or.mp hh
      refine ⟨_,_,rfl,(by rw [mem_edgeSet] at edge; exact edge.ne),?_,?_⟩
      · simp only [τ, if_neg hx]; exact Reachable.refl _
      · simp only [τ, if_neg hy]; exact Reachable.refl _
  refine ⟨lift_forest B σ τ hs F sub rule, lift_walk F σ τ ?_⟩
  intro x y h
  obtain ⟨c,d,e,_,p,q⟩ := rule x y h
  unfold Conn at p q
  exact ⟨c,d,e,p.mono (fromEdgeSet_mono sub),q.mono (fromEdgeSet_mono sub)⟩

variable [Fintype V]

open Classical in
theorem separated (G : SimpleGraph V) (T : Finset V) (u v : V)
    (U : Finset (Sym2 V)) (d : ℕ) (S : Finset V) (hu : u ∉ S) (hv : v ∈ S)
    (disj : ∀ x ∈ S, x ∉ T)
    (cut : ∀ a b : V, s(a,b) ∈ U → a ∉ T → b ∉ T → (a ∈ S ↔ b ∈ S)) :
    let A := fun j : Fin 2 => (bunkbed G).edgeFinset.powerset.filter
      (fun F : Finset (Sym2 (V × Fin 2)) => (fromEdgeSet (↑F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧
        (∀ x, s((x,0),(x,1)) ∈ F ↔ x ∈ T) ∧ Conn F (u,0) (v,j) ∧
        F.image (Sym2.map Prod.fst) = U ∧ F.card = d)
    (A 1).card = (A 0).card := by
  intro A
  obtain ⟨σ,sym,step,fix,good,proj⟩ := turn G S
  have inv (F : Finset (Sym2 (V × Fin 2))) :
      (F.map σ.toEmbedding).map σ.toEmbedding = F := by
    ext e
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv]
    have h : σ.symm (σ.symm e) = e := by
      exact (congrArg σ.symm (congrFun (congrArg Equiv.toFun sym) e)).trans (σ.symm_apply_apply e)
    rw [h]
  have aux (j : Fin 2) : (A j).card ≤ (A (Equiv.swap 0 1 j)).card := by
    apply Finset.card_le_card_of_injOn (fun F => F.map σ.toEmbedding)
    · intro F h
      obtain ⟨hF,hac,post,conn,shadow,size⟩ := Finset.mem_filter.mp h
      let K := F.map σ.toEmbedding
      have hk : K ∈ (bunkbed G).edgeFinset.powerset := by
        rw [Finset.mem_powerset] at hF ⊢
        intro e he
        obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
        rw [mem_edgeFinset]
        exact (good f).mpr (mem_edgeFinset.mp (hF hf))
      have ps (x : V) : s((x,0),(x,1)) ∈ K ↔ x ∈ T := by
        unfold K
        rw [Finset.mem_map_equiv,sym,fix,post]
      have sh : K.image (Sym2.map Prod.fst) = U := by
        unfold K
        rw [← shadow]
        ext e
        simp only [Finset.mem_image, Finset.mem_map]
        constructor
        · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
          exact ⟨f,hf,(proj f).symm⟩
        · rintro ⟨f,hf,rfl⟩
          exact ⟨_,⟨f,hf,rfl⟩,proj f⟩
      have left := turn_lift G S T U cut σ sym step fix proj F
        (fun _ e => mem_edgeFinset.mp (Finset.mem_powerset.mp hF e)) post shadow disj
      have right := turn_lift G S T U cut σ sym step fix proj K
        (fun _ e => mem_edgeFinset.mp (Finset.mem_powerset.mp hk e)) ps sh disj
      refine Finset.mem_filter.mpr ⟨hk,left.1 hac,ps,?_,sh,by rwa [Finset.card_map]⟩
      have r := right.2 (u,0) (v,j) (by unfold K; rw [inv]; exact conn)
      simpa only [hu,hv,if_false,if_true] using r
    · exact fun F _ K _ eq => σ.finsetCongr.injective eq
  apply le_antisymm
  · simpa using aux 1
  · simpa using aux 0



open Classical in
theorem expand_weight (G : SimpleGraph V) (lam : ℝ) (T : Finset V) (u v : V) (j : Fin 2) :
    forestWeight G lam (fun F => (∀ x : V, s((x, (0 : Fin 2)), (x, (1 : Fin 2))) ∈ F ↔ x ∈ T) ∧
      Conn F (u,0) (v,j)) =
    ∑ z ∈ (Finset.univ : Finset (Finset (Sym2 V))) ×ˢ
      Finset.range ((bunkbed G).edgeFinset.card + 1),
      (let U := z.1
       let d := z.2
       let A := fun j : Fin 2 => (bunkbed G).edgeFinset.powerset.filter
         (fun F : Finset (Sym2 (V × Fin 2)) => (fromEdgeSet (↑F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧
           (∀ x, s((x,0),(x,1)) ∈ F ↔ x ∈ T) ∧ Conn F (u,0) (v,j) ∧
           F.image (Sym2.map Prod.fst) = U ∧ F.card = d)
       ((A j).card : ℝ) * lam^d) := by
  let s := (bunkbed G).edgeFinset.powerset
  let D := (Finset.univ : Finset (Finset (Sym2 V))) ×ˢ
      Finset.range ((bunkbed G).edgeFinset.card + 1)
  let g := fun F : Finset (Sym2 (V × Fin 2)) => (F.image (Sym2.map Prod.fst),F.card)
  have h : ∀ F ∈ s, g F ∈ D := by
    intro F hF
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hF)))⟩
  let P := fun F : Finset (Sym2 (V × Fin 2)) =>
    (fromEdgeSet (↑F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧
    (∀ x, s((x,0),(x,1)) ∈ F ↔ x ∈ T) ∧ Conn F (u,0) (v,j)
  let f := fun F : Finset (Sym2 (V × Fin 2)) => if P F then lam^F.card else 0
  unfold forestWeight
  refine Eq.trans (b := ∑ i ∈ s, f i) ?_ ((Finset.sum_fiberwise_of_maps_to h f).symm.trans ?_)
  · apply Finset.sum_congr rfl
    intro F _
    simp only [f,P]
    split_ifs <;> rfl
  refine Finset.sum_congr rfl fun z _ => ?_
  let X := s.filter (fun F => g F = z)
  have e : (∑ F ∈ X, f F) = ∑ F ∈ X.filter P, lam^z.2 := by
    unfold f
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun F hF => ?_
    have eq := (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2
    exact congrArg (fun a : Finset (Sym2 V) × ℕ => lam ^ a.2) eq
  refine e.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have e' : X.filter P = s.filter (fun F : Finset (Sym2 (V × Fin 2)) =>
      (fromEdgeSet (↑F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧
        (∀ x, s((x,0),(x,1)) ∈ F ↔ x ∈ T) ∧ Conn F (u,0) (v,j) ∧
        F.image (Sym2.map Prod.fst) = z.1 ∧ F.card = z.2) := by
    ext F
    rcases z with ⟨U,d⟩
    simp only [X,P,g,Finset.mem_filter,Prod.mk.injEq]
    tauto
  rw [e']

end
theorem graded {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T : Finset V)
    (u v : V) (neT : T.Nonempty) (ne : u ≠ v) (hu : u ∉ T) (hv : v ∉ T)
    (one : H1) (two : H2) (U : Finset (Sym2 V)) (d : ℕ) :
    let A := fun j : Fin 2 => (bunkbed G).edgeFinset.powerset.filter
      (fun F : Finset (Sym2 (V × Fin 2)) => (fromEdgeSet (↑F : Set (Sym2 (V × Fin 2)))).IsAcyclic ∧
        (∀ x, s((x,0),(x,1)) ∈ F ↔ x ∈ T) ∧ Conn F (u,0) (v,j) ∧
        F.image (Sym2.map Prod.fst) = U ∧ F.card = d)
    (A 1).card ≤ (A 0).card := by
  intro A
  by_cases cut : ∃ S : Finset V, u ∉ S ∧ v ∈ S ∧ (∀ x ∈ S, x ∉ T) ∧
      ∀ a b, s(a,b) ∈ U → a ∉ T → b ∉ T → (a ∈ S ↔ b ∈ S)
  · obtain ⟨S,hs,ht,hd,hc⟩ := cut
    exact (separated G T u v U d S hs ht hd hc).le
  rcases lt_trichotomy d U.card with small|eq|big
  · have empty : A 1 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro F m
      obtain ⟨_,_,_,_,sh,cd⟩ := Finset.mem_filter.mp m
      have le := Finset.card_image_le (s := F) (f := Sym2.map Prod.fst)
      rw [sh,cd] at le
      omega
    rw [empty,Finset.card_empty]
    exact Nat.zero_le _
  · exact one V G T u v neT ne hu hv U d eq cut
  · exact two V G T u v neT ne hu hv U d big cut

theorem main : H1 → H2 → OMA.R_arxiv_2509_18788_R1.H1 := by
  intro one two V _ _ G lam hlam T u v neT ne hu hv
  rw [expand_weight G lam T u v 1, expand_weight G lam T u v 0]
  apply Finset.sum_le_sum
  intro z _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (graded G T u v neT ne hu hv one two z.1 z.2)) (pow_nonneg hlam.le _)

end OMA.R_arxiv_2509_18788_R1_H1_R1
