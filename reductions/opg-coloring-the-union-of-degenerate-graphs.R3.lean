import OMAStatements.S_opg_coloring_the_union_of_degenerate_graphs

-- Reduction opg-coloring-the-union-of-degenerate-graphs.R3 of Coloring the union of degenerate graphs
-- Credit: @Cameron-Lyons

/- A reduction by forced equality at separators.

Choose the smallest order of an obstruction. Across all obstructions
of this order, consider a smallest separator. Work with thresholds
k = 3, 4, 5. Once cuts of order less than k have been excluded, every
proper induced side A has at least min(k, |A|) boundary classes. Two
contacts are in the same class if they have the same color in every
proper five-coloring of A.

The key operation squeeze_pair moves all outside edges at one of two
equivalent vertices to the other, preserving both degeneracy bounds
and the entire graph on A. Iterating proves the stronger bound for
classes from an ordinary connectivity bound. This generalizes the
two-vertex separator method of R1.H3.R1. The last representative idea
and the palette restriction for a clique of degree-five vertices are
inspired by @mariebks, including note 2647037 and its follow-up.
The new stopping lemma combines the two restrictions. In particular,
it excludes a K5 with four vertices of degree five. At k = 5 it also
excludes two adjacent degree-five vertices with three common neighbors.

H1 and H2 ask for compatible palettes at the remaining sparse cuts of
orders three and four, with the boundary-class and clique restrictions
at the corresponding threshold. H3 asks for a repeated neighbor color
when one degree-five vertex is removed in the remaining case. The
theorems before these hypotheses are unconditional. -/

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R3

open OMA.S_opg_coloring_the_union_of_degenerate_graphs Finset SimpleGraph

section
variable {V : Type} [DecidableEq V]

/-- In the forest layer we can prescribe which vertex survives longest. -/
theorem spare_leaf (F : SimpleGraph V) [DecidableRel F.Adj] (hf : IsDegenerate F 1)
    (S : Finset V) (z : V) (hz : z ∈ S) (hs : 1 < S.card) :
    ∃ v ∈ S, v ≠ z ∧ (S.filter (F.Adj v)).card ≤ 1 := by
  induction S using Finset.strongInductionOn generalizing z with
  | _ S ih =>
    obtain ⟨v,hv,hd⟩ := hf S ⟨z,hz⟩
    by_cases h : v = z
    · subst v
      let T := S.erase z
      have ht : T.card = S.card - 1 := card_erase_of_mem hz
      have tl : T ⊂ S := erase_ssubset hz
      have en : T.Nonempty := card_pos.mp (by omega)
      have pick : ∃ w ∈ T, ∀ u ∈ S, F.Adj z u → u = w := by
        by_cases a : (S.filter (F.Adj z)).Nonempty
        · obtain ⟨w,hw⟩ := a
          obtain ⟨ws,zw⟩ := mem_filter.mp hw
          exact ⟨w,mem_erase.mpr ⟨zw.ne.symm,ws⟩,fun u hu e =>
            card_le_one.mp hd _ (mem_filter.mpr ⟨hu,e⟩) _ hw⟩
        · obtain ⟨w,hw⟩ := en
          exact ⟨w,hw,fun u hu e => (a ⟨u,mem_filter.mpr ⟨hu,e⟩⟩).elim⟩
      obtain ⟨w,hw,only⟩ := pick
      by_cases t : 1 < T.card
      · obtain ⟨u,hu,uw,du⟩ := ih T tl w hw t
        refine ⟨u,tl.1 hu,(mem_erase.mp hu).1,le_trans (card_le_card ?_) du⟩
        intro p hp
        obtain ⟨ps,e⟩ := mem_filter.mp hp
        have pn : p ≠ z := by
          rintro rfl
          exact uw (only u (tl.1 hu) e.symm)
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨pn,ps⟩,e⟩
      · refine ⟨w,tl.1 hw,(mem_erase.mp hw).1,?_⟩
        have sub : S.filter (F.Adj w) ⊆ S.erase w := by
          intro u hu
          obtain ⟨us,e⟩ := mem_filter.mp hu
          exact mem_erase.mpr ⟨e.ne.symm,us⟩
        have eq := card_erase_of_mem (tl.1 hw)
        exact (card_le_card sub).trans (by omega)
    · exact ⟨v,hv,h,hd⟩

theorem peeling (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hg : IsDegenerate G k) (z : V) (S : Finset V) :
    ∃ r : V → ℕ, Set.InjOn r (S : Set V) ∧
      (∀ v ∈ S, (S.filter fun w => G.Adj v w ∧ r v < r w).card ≤ k) ∧
      (k = 1 → z ∈ S → ∀ v ∈ S, r v ≤ r z) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨fun _ => 0,by simp,by simp,by simp⟩
    have pick : ∃ a ∈ S, (S.filter (G.Adj a)).card ≤ k ∧
        (k = 1 → z ∈ S → a = z → S.card ≤ 1) := by
      by_cases q : k = 1 ∧ z ∈ S ∧ 1 < S.card
      · obtain ⟨rfl,hz,hs⟩ := q
        obtain ⟨a,ha,az,da⟩ := spare_leaf G hg S z hz hs
        exact ⟨a,ha,da,fun _ _ e => (az e).elim⟩
      obtain ⟨a,ha,da⟩ := hg S h
      exact ⟨a,ha,da,fun hk hz _ => le_of_not_gt fun hs => q ⟨hk,hz,hs⟩⟩
    obtain ⟨a,ha,da,last⟩ := pick
    obtain ⟨r,ri,rd,rl⟩ := ih (S.erase a) (erase_ssubset ha)
    let f := fun x => if x = a then 0 else r x + 1
    have fa : f a = 0 := if_pos rfl
    have fo : ∀ x, x ≠ a → f x = r x + 1 := fun x hx => if_neg hx
    refine ⟨f,?_,?_,?_⟩
    · intro x hx y hy e
      by_cases xa : x = a
      · subst x
        by_contra ay
        rw [fa,fo y (Ne.symm ay)] at e
        omega
      by_cases ya : y = a
      · subst y
        rw [fo x xa,fa] at e
        omega
      rw [fo x xa,fo y ya] at e
      exact ri (mem_erase.mpr ⟨xa,hx⟩) (mem_erase.mpr ⟨ya,hy⟩) (Nat.succ.inj e)
    · intro v hv
      by_cases va : v = a
      · subst v
        refine le_trans (card_le_card ?_) da
        intro u hu
        exact mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.1⟩
      refine le_trans (card_le_card ?_) (rd v (mem_erase.mpr ⟨va,hv⟩))
      intro w hw
      obtain ⟨ws,e,lt⟩ := mem_filter.mp hw
      have wa : w ≠ a := by
        rintro rfl
        rw [fa] at lt
        omega
      rw [fo v va,fo w wa] at lt
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨wa,ws⟩,e,by omega⟩
    · intro hk hz v hv
      by_cases za : z = a
      · have e := card_le_one.mp (last hk hz za.symm) v hv z hz
        exact le_of_eq (congrArg f e)
      by_cases va : v = a
      · rw [va,fa]; exact Nat.zero_le _
      rw [fo v va,fo z za]
      exact Nat.succ_le_succ (rl hk (mem_erase.mpr ⟨za,hz⟩) v (mem_erase.mpr ⟨va,hv⟩))

theorem ordered_degenerate (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (r : V → ℕ) (ri : Function.Injective r)
    (rd : ∀ v, ∀ S : Finset V, (S.filter fun w => G.Adj v w ∧ r v < r w).card ≤ k) :
    IsDegenerate G k := by
  intro S hs
  obtain ⟨v,hv,low⟩ := S.exists_min_image r hs
  refine ⟨v,hv,le_trans (card_le_card ?_) (rd v S)⟩
  intro w hw
  obtain ⟨ws,e⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨ws,e,(low w ws).lt_of_ne (fun h => e.ne (ri h))⟩

end

section
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Mapping the forward neighbors can only decrease their number. -/
theorem forward_image (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {k : ℕ} {r : V → ℕ} (ri : Function.Injective r)
    (rd : ∀ v, (univ.filter fun w => G.Adj v w ∧ r v < r w).card ≤ k)
    (f : V → V → V)
    (cover : ∀ a b, H.Adj a b → r a < r b → ∃ v, G.Adj a v ∧ r a < r v ∧ f a v = b) :
    IsDegenerate H k := by
  refine ordered_degenerate H r ri fun a S => ?_
  let N := univ.filter fun v => G.Adj a v ∧ r a < r v
  have sub : (S.filter fun b => H.Adj a b ∧ r a < r b) ⊆ N.image (f a) := by
    intro b hb
    obtain ⟨_,ab,lt⟩ := mem_filter.mp hb
    obtain ⟨v,av,lv,e⟩ := cover a b ab lt
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,av,lv⟩,e⟩
  exact (card_le_card sub).trans (card_image_le.trans (rd a))

/-- Either insert xy on the chosen side, or move all contacts from x to y
on the opposite side while leaving the chosen side EXACTLY unchanged. -/
theorem shift_layer (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (U : Finset V) (x y : V) (hx : x ∈ U) (hy : y ∈ U)
    (r : V → ℕ) (ri : Function.Injective r) (xy : r x < r y)
    (rd : ∀ v, (univ.filter fun w => G.Adj v w ∧ r v < r w).card ≤ k) :
    (∃ H : SimpleGraph V, ∃ h : DecidableRel H.Adj, @IsDegenerate V _ H h k ∧ H.Adj x y ∧
        ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → H.Adj u v) ∨
    (∃ H : SimpleGraph V, ∃ h : DecidableRel H.Adj, @IsDegenerate V _ H h k ∧
      (∀ u ∈ U, ∀ v ∈ U, H.Adj u v ↔ G.Adj u v) ∧
      (∀ u ∈ U, ∀ v ∉ U, H.Adj u v ↔
        (G.Adj u v ∧ u ≠ x) ∨ (u = y ∧ G.Adj x v)) ∧
      ∀ u ∉ U, ∀ v ∉ U, G.Adj u v → H.Adj u v) := by
  by_cases free : ∃ z ∉ U, G.Adj x z ∧ r x < r z
  · left
    obtain ⟨z,hz,xz,lt⟩ := free
    let H : SimpleGraph V := {
      Adj u v := (u ∈ U ∧ v ∈ U ∧ G.Adj u v) ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
      symm := ⟨by
        rintro u v (⟨hu,hv,e⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact Or.inl ⟨hv,hu,e.symm⟩
        · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      loopless := ⟨by
        rintro u (⟨_,_,e⟩|⟨rfl,e⟩|⟨rfl,e⟩)
        · exact e.ne rfl
        · exact xy.ne (congrArg r e)
        · exact xy.ne (congrArg r e.symm)⟩ }
    refine ⟨H,inferInstance,?_,Or.inr (Or.inl ⟨rfl,rfl⟩),
      fun u hu v hv e => Or.inl ⟨hu,hv,e⟩⟩
    refine forward_image G H ri rd (fun _ w => if w = z then y else w) ?_
    intro a b ab h
    rcases ab with ⟨_,hb,e⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨b,e,h,if_neg (ne_of_mem_of_not_mem hb hz)⟩
    · exact ⟨z,xz,lt,if_pos rfl⟩
    · exact (xy.not_ge h.le).elim
  right
  let H : SimpleGraph V := {
    Adj u v := (G.Adj u v ∧ (u = x → v ∈ U) ∧ (v = x → u ∈ U)) ∨
      (u = y ∧ v ∉ U ∧ G.Adj x v) ∨ (v = y ∧ u ∉ U ∧ G.Adj x u)
    symm := ⟨by
      rintro u v (⟨e,a,b⟩|h|h)
      · exact Or.inl ⟨e.symm,b,a⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)⟩
    loopless := ⟨by
      rintro u (⟨e,_,_⟩|⟨rfl,n,_⟩|⟨rfl,n,_⟩)
      · exact e.ne rfl
      · exact n hy
      · exact n hy⟩ }
  refine ⟨H,inferInstance,?_,?_,?_,?_⟩
  · refine forward_image G H ri rd (fun a w => if w = x ∧ a ∉ U then y else w) ?_
    intro a b ab h
    rcases ab with ⟨e,_,keep⟩|⟨eq,n,e⟩|⟨eq,n,e⟩
    · exact ⟨b,e,h,if_neg (fun t => t.2 (keep t.1))⟩
    · subst a
      exact (free ⟨b,n,e,xy.trans h⟩).elim
    · subst b
      have ax : r a < r x := lt_of_le_of_ne
        (le_of_not_gt fun e' => free ⟨a,n,e,e'⟩) (fun t => e.ne (ri t.symm))
      exact ⟨x,e.symm,ax,if_pos ⟨rfl,n⟩⟩
  · intro u hu v hv
    constructor
    · rintro (⟨e,_,_⟩|⟨_,n,_⟩|⟨_,n,_⟩)
      · exact e
      · exact (n hv).elim
      · exact (n hu).elim
    · exact fun e => Or.inl ⟨e,fun _ => hv,fun _ => hu⟩
  · intro u hu v hv
    constructor
    · rintro (⟨e,c,_⟩|⟨eq,_,e⟩|⟨_,n,_⟩)
      · exact Or.inl ⟨e,fun t => hv (c t)⟩
      · exact Or.inr ⟨eq,e⟩
      · exact (n hu).elim
    · rintro (⟨e,n⟩|⟨eq,e⟩)
      · exact Or.inl ⟨e,fun t => (n t).elim,fun _ => hu⟩
      · exact Or.inr (Or.inl ⟨eq,hv,e⟩)
  · intro u hu v hv e
    exact Or.inl ⟨e,fun t => (hu (t.symm ▸ hx)).elim,fun t => (hv (t.symm ▸ hx)).elim⟩

end

section
open Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ae0585ce42e842ae54d04df66120d6517929222e/reductions/opg-coloring-the-union-of-degenerate-graphs.R1.lean#L120-L142 (via LTS Wiki)
lemma isDegenerate_induce {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) {k : ℕ}
    [DecidableRel (G.induce s).Adj] (h : IsDegenerate G k) :
    IsDegenerate (G.induce s) k := by
  intro S hS
  have hS' : (S.image Subtype.val).Nonempty := hS.image Subtype.val
  obtain ⟨v, hv, hcard⟩ := h (S.image Subtype.val) hS'
  obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨u, huS, ?_⟩
  have hcard_eq : (S.filter fun w => (G.induce s).Adj u w).card =
      ((S.image Subtype.val).filter fun w => G.Adj u.1 w).card := by
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_image] at hw ⊢
      exact ⟨⟨w, hw.1, rfl⟩, hw.2⟩
    · intro w₁ _ w₂ _ heq
      exact Subtype.ext heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_image] at hy
      obtain ⟨⟨w, hwS, rfl⟩, hadj⟩ := hy
      exact ⟨w, Finset.mem_filter.mpr ⟨hwS, hadj⟩, rfl⟩
  rw [hcard_eq]
  exact hcard

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ae0585ce42e842ae54d04df66120d6517929222e/reductions/opg-coloring-the-union-of-degenerate-graphs.R1.H3.R1.lean#L336-L343 (via LTS Wiki)
private theorem extend_induced_coloring {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} (h : (G.induce (S : Set V)).Colorable 5) :
    ∃ f : V → Fin 5, ∀ {u v}, u ∈ S → v ∈ S → G.Adj u v → f u ≠ f v := by
  obtain ⟨c⟩ := h
  refine ⟨fun v => if hv : v ∈ S then c ⟨v, hv⟩ else 0, ?_⟩
  intro u v hu hv huv
  simp only [dif_pos hu, dif_pos hv]
  exact c.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv


variable {V : Type} [Fintype V] [DecidableEq V]

theorem proper_sides
    (smaller : ∀ (W : Type) [Fintype W] [DecidableEq W] (E K : SimpleGraph W)
      [DecidableRel E.Adj] [DecidableRel K.Adj], Fintype.card W < Fintype.card V →
      IsDegenerate E 1 → IsDegenerate K 2 → (E ⊔ K).Colorable 5) :
    ∀ (E K : SimpleGraph V) [DecidableRel E.Adj] [DecidableRel K.Adj],
      IsDegenerate E 1 → IsDegenerate K 2 → ∀ U : Finset V, U ≠ univ →
        ∃ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (E ⊔ K).Adj u v → f u ≠ f v) := by
  intro E K _ _ he hk U hu
  have lt : Fintype.card (↥(U : Set V)) < Fintype.card V := by
    have ss : U ⊂ (univ : Finset V) := lt_of_le_of_ne (subset_univ _) hu
    simpa using card_lt_card ss
  have col := smaller (↥(U : Set V)) (E.induce (U : Set V)) (K.induce (U : Set V)) lt
    (isDegenerate_induce E (U : Set V) he) (isDegenerate_induce K (U : Set V) hk)
  obtain ⟨f,h⟩ := extend_induced_coloring (E ⊔ K) (S := U) col
  exact ⟨f,fun _ hv _ hw e => h hv hw e⟩

theorem degree_bound
    (ok : ∀ (E K : SimpleGraph V) [DecidableRel E.Adj] [DecidableRel K.Adj],
      IsDegenerate E 1 → IsDegenerate K 2 → ∀ U : Finset V, U ≠ univ →
        ∃ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (E ⊔ K).Adj u v → f u ≠ f v))
    (F D : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel D.Adj]
    (hf : IsDegenerate F 1) (hd : IsDegenerate D 2)
    (bad : ¬ (F ⊔ D).Colorable 5) (v : V) :
    5 ≤ (univ.filter ((F ⊔ D).Adj v)).card := by
  by_contra! lt
  have hne : univ.erase v ≠ (univ : Finset V) :=
    fun e => notMem_erase v univ (e.symm ▸ mem_univ v)
  obtain ⟨f,h⟩ := ok F D hf hd _ hne
  let N := univ.filter ((F ⊔ D).Adj v)
  have ns : ¬ univ ⊆ N.image f := by
    intro sub
    have l := (card_le_card sub).trans card_image_le
    simp only [card_univ,Fintype.card_fin] at l
    exact lt.not_ge l
  obtain ⟨t,_,nt⟩ := not_subset.mp ns
  have safe : ∀ x, (F ⊔ D).Adj v x → t ≠ f x := by
    intro x hx eq
    exact nt (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,eq.symm⟩)
  refine bad ⟨Coloring.mk (fun x => if x = v then t else f x) (fun {a b} ab => ?_)⟩
  by_cases av : a = v
  · subst a
    simpa only [ite_true,if_neg ab.ne.symm] using safe b ab
  by_cases bv : b = v
  · subst b
    simpa only [ite_true,if_neg av] using (safe a ab.symm).symm
  simpa only [if_neg av,if_neg bv] using
    h a (mem_erase.mpr ⟨av,mem_univ _⟩) b (mem_erase.mpr ⟨bv,mem_univ _⟩) ab

end

section
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 800000 in
/-- One step of compression. The two terminals always agree on U.
One of them can give up every contact with the complement of U. -/
theorem squeeze_pair
    (ok : ∀ (E K : SimpleGraph V) [DecidableRel E.Adj] [DecidableRel K.Adj],
      IsDegenerate E 1 → IsDegenerate K 2 → ∀ U : Finset V, U ≠ univ →
        ∃ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (E ⊔ K).Adj u v → f u ≠ f v))
    (F D : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel D.Adj]
    (hf : IsDegenerate F 1) (hd : IsDegenerate D 2)
    (bad : ¬ (F ⊔ D).Colorable 5)
    (U T : Finset V) (hu : U ≠ univ) (ht : T ⊆ U)
    (bd : (∀ u ∈ U, ∀ v ∉ U, (F ⊔ D).Adj u v → u ∈ T))
    (p q : V) (hp : p ∈ T) (hq : q ∈ T) (pq : p ≠ q)
    (same : (∀ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (F ⊔ D).Adj u v → f u ≠ f v) → f p = f q)) :
    ∃ (E K : SimpleGraph V) (iE : DecidableRel E.Adj) (iK : DecidableRel K.Adj),
      @IsDegenerate V _ E iE 1 ∧ @IsDegenerate V _ K iK 2 ∧ ¬ (E ⊔ K).Colorable 5 ∧
      (∀ u ∈ U, ∀ v ∈ U, (E ⊔ K).Adj u v ↔ (F ⊔ D).Adj u v) ∧
      ∃ S ⊂ T, (∀ u ∈ U, ∀ v ∉ U, (E ⊔ K).Adj u v → u ∈ S) := by
  obtain ⟨r,hinj,hr,_⟩ := peeling D 2 hd p univ
  have ri : Function.Injective r := fun a b e => hinj (mem_univ a) (mem_univ b) e
  obtain ⟨x,xt,y,yt,lt,eq⟩ : ∃ x ∈ T, ∃ y ∈ T, r x < r y ∧
      (∀ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (F ⊔ D).Adj u v → f u ≠ f v) → f x = f y) := by
    rcases lt_or_gt_of_ne (show r p ≠ r q from fun e => pq (ri e)) with l|l
    · exact ⟨p,hp,q,hq,l,same⟩
    · exact ⟨q,hq,p,hp,l,fun f h => (same f h).symm⟩
  have ne : x ≠ y := fun e => lt.ne (congrArg r e)
  obtain ⟨s,si,hs,last⟩ := peeling F 1 hf y univ
  have sj : Function.Injective s := fun a b e => si (mem_univ a) (mem_univ b) e
  have sl : s x < s y :=
    (last rfl (mem_univ y) x (mem_univ x)).lt_of_ne fun e => ne (sj e)
  have xu := ht xt
  have yu := ht yt
  rcases shift_layer F U x y xu yu s sj sl (fun v => hs v (mem_univ v)) with
      ⟨E,iE,he,e,sub⟩|⟨E,iE,he,ein,ecross,eout⟩
  · obtain ⟨f,h⟩ := ok E D he hd U hu
    have same' := eq f (fun u uU v vU a => h u uU v vU (Or.imp (sub u uU v vU) id a))
    exact (h x xu y yu (Or.inl e) same').elim
  rcases shift_layer D U x y xu yu r ri lt (fun v => hr v (mem_univ v)) with
      ⟨K,iK,hk,e,sub⟩|⟨K,iK,hk,kin,kcross,kout⟩
  · obtain ⟨f,h⟩ := ok F K hf hk U hu
    have same' := eq f (fun u uU v vU a => h u uU v vU (Or.imp id (sub u uU v vU) a))
    exact (h x xu y yu (Or.inr e) same').elim
  have inside : ∀ u ∈ U, ∀ v ∈ U, (E ⊔ K).Adj u v ↔ (F ⊔ D).Adj u v :=
    fun u a v b => or_congr (ein u a v b) (kin u a v b)
  have cross : ∀ u ∈ U, ∀ v ∉ U, (E ⊔ K).Adj u v ↔
      ((F ⊔ D).Adj u v ∧ u ≠ x) ∨ (u = y ∧ (F ⊔ D).Adj x v) := by
    intro u a v b
    simp only [sup_adj,ecross u a v b,kcross u a v b]
    simp only [or_and_right,and_or_left,or_assoc,or_left_comm,or_comm]
  refine ⟨E,K,iE,iK,he,hk,?_,inside,T.erase x,erase_ssubset xt,?_⟩
  · rintro ⟨c⟩
    have val : ∀ u v, (E ⊔ K).Adj u v → c u ≠ c v := fun _ _ a => c.valid a
    have colors := eq c (fun u a v b e => val u v ((inside u a v b).mpr e))
    have mix : ∀ u ∈ U, ∀ v ∉ U, (F ⊔ D).Adj u v → c u ≠ c v := by
      intro u a v b e
      by_cases ux : u = x
      · subst u
        rw [colors]
        exact val y v ((cross y yu v b).mpr (Or.inr ⟨rfl,e⟩))
      · exact val u v ((cross u a v b).mpr (Or.inl ⟨e,ux⟩))
    refine bad ⟨Coloring.mk c (fun {u v} e => ?_)⟩
    by_cases a : u ∈ U
    · by_cases b : v ∈ U
      · exact val u v ((inside u a v b).mpr e)
      · exact mix u a v b e
    by_cases b : v ∈ U
    · exact (mix v b u a e.symm).symm
    exact val u v (Or.imp (eout u a v b) (kout u a v b) e)
  · intro u a v b e
    rcases (cross u a v b).mp e with ⟨old,ux⟩|⟨rfl,_⟩
    · exact mem_erase.mpr ⟨ux,bd u a v b old⟩
    · exact mem_erase.mpr ⟨ne.symm,yt⟩

end

section
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- If a list B represents every contact up to forced equality on the left,
a counterexample with at most that many contacts exists on the same vertices. -/
theorem compress_boundary
    (ok : ∀ (E K : SimpleGraph V) [DecidableRel E.Adj] [DecidableRel K.Adj],
      IsDegenerate E 1 → IsDegenerate K 2 → ∀ U : Finset V, U ≠ univ →
        ∃ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (E ⊔ K).Adj u v → f u ≠ f v))
    (U B : Finset V) (hu : U ≠ univ)
    (T : Finset V) (ht : T ⊆ U)
    (F D : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel D.Adj]
    (hf : IsDegenerate F 1) (hd : IsDegenerate D 2)
    (bad : ¬ (F ⊔ D).Colorable 5)
    (bd : (∀ u ∈ U, ∀ v ∉ U, (F ⊔ D).Adj u v → u ∈ T))
    (hb : (∀ x ∈ T, ∃ y ∈ B, (∀ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (F ⊔ D).Adj u v → f u ≠ f v) → f x = f y))) :
    ∃ (E K : SimpleGraph V) (iE : DecidableRel E.Adj) (iK : DecidableRel K.Adj),
      @IsDegenerate V _ E iE 1 ∧ @IsDegenerate V _ K iK 2 ∧ ¬ (E ⊔ K).Colorable 5 ∧
      ∃ Z ⊆ T, Z.card ≤ B.card ∧ (∀ u ∈ U, ∀ v ∉ U, (E ⊔ K).Adj u v → u ∈ Z) := by
  induction T using Finset.strongInductionOn generalizing F D with
  | _ T ih =>
    by_cases small : T.card ≤ B.card
    · exact ⟨F,D,inferInstance,inferInstance,hf,hd,bad,T,Subset.rfl,small,bd⟩
    have hlt := lt_of_not_ge small
    obtain ⟨w,_⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
    let _ : Nonempty V := ⟨w⟩
    choose! R hr he using hb
    obtain ⟨p,hp,q,hq,pq,h⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := R) (fun _ a => hr _ a)
    have eq : (∀ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (F ⊔ D).Adj u v → f u ≠ f v) → f p = f q) := by
      intro f hf'
      exact (he p hp f hf').trans ((congrArg f h).trans (he q hq f hf').symm)
    obtain ⟨E,K,iE,iK,hE,hK,nb,agree,S,ss,cs⟩ :=
      squeeze_pair ok F D hf hd bad U T hu ht bd p q hp hq pq eq
    have rhs : (∀ x ∈ S, ∃ y ∈ B, (∀ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (E ⊔ K).Adj u v → f u ≠ f v) → f x = f y)) := by
      intro a ha
      have t := he a (ss.1 ha)
      exact ⟨R a,hr a (ss.1 ha),fun f hf' => t f fun u a v b e => hf' u a v b ((agree u a v b).mpr e)⟩
    obtain ⟨A,L,iA,iL,hA,hL,nb',Z,zs,sz,bz⟩ :=
      ih S ss (ss.1.trans ht) E K hE hK nb cs rhs
    exact ⟨A,L,iA,iL,hA,hL,nb',Z,zs.trans ss.1,sz,bz⟩

/-- In particular on a least cut neither side forces any two contacts equal. -/
theorem pair_freedom (G : SimpleGraph V) (A T : Finset V)
    (bound : ∀ B ⊆ T, (∀ x ∈ T, ∃ y ∈ B, (∀ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v) → f x = f y)) → T.card ≤ B.card) :
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (∃ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v) ∧ f x ≠ f y) := by
  intro x hx y hy xy
  by_contra! h
  have big := bound (T.erase x) (erase_subset _ _) (by
    intro u hu
    by_cases e : u = x
    · subst u
      exact ⟨y,mem_erase.mpr ⟨xy.symm,hy⟩,h⟩
    exact ⟨u,mem_erase.mpr ⟨e,hu⟩,fun _ _ => rfl⟩)
  exact (card_erase_lt_of_mem hx).not_ge big

end

section
open Classical

variable {V : Type} [DecidableEq V]

/-- Extend a correspondence of palettes one contact at a time. -/
theorem align (S : Finset V) (f g : V → Fin 5)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    ∃ e : Equiv.Perm (Fin 5), ∀ x ∈ S, e (g x) = f x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert a T ha ih =>
    obtain ⟨e,hg⟩ := ih (fun x hx y hy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    by_cases same : e (g a) = f a
    · exact ⟨e,fun x hx => (mem_insert.mp hx).elim (fun eq => eq.symm ▸ same) (hg x)⟩
    refine ⟨e.trans (Equiv.swap (e (g a)) (f a)),?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact Equiv.swap_apply_left _ _
    have eq := h x (mem_insert_of_mem hx) a (mem_insert_self _ _)
    have diff : g x ≠ g a := fun p => same ((congrArg e p.symm).trans ((hg x hx).trans (eq.mpr p)))
    rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (e.injective.ne diff) ?_]
    · exact hg x hx
    · rw [hg x hx]
      exact mt eq.mp diff

theorem palette_glue (G : SimpleGraph V) (A C T : Finset V)
    (inter : A ∩ C = T)
    (covered : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ C ∧ v ∈ C))
    (matchable : ∃ f g : V → Fin 5,
      (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v) ∧
      (∀ u ∈ C, ∀ v ∈ C, (G).Adj u v → g u ≠ g v) ∧
      ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ g x = g y) : G.Colorable 5 := by
  obtain ⟨f,g,hf,hg,same⟩ := matchable
  obtain ⟨e,eq⟩ := align T f g same
  let c := fun x => if x ∈ A then f x else e (g x)
  have l : ∀ x ∈ A, c x = f x := fun x h => if_pos h
  have r : ∀ x ∈ C, c x = e (g x) := by
    intro x h
    by_cases a : x ∈ A
    · have ht : x ∈ T := inter ▸ mem_inter.mpr ⟨a,h⟩
      exact (l x a).trans (eq x ht).symm
    exact if_neg a
  refine ⟨Coloring.mk c fun {x y} h => ?_⟩
  rcases covered x y h with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [l x hx,l y hy]
    exact hf x hx y hy h
  rw [r x hx,r y hy]
  exact e.injective.ne (hg x hx y hy h)

/-- When there is at most one absent pair in the boundary, pairwise
freedom on each side lets each side exhibit an injective palette. -/
theorem almost_complete_rainbow (G : SimpleGraph V) (A T : Finset V)
    (ht : T ⊆ A) (has : ∃ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v))
    (free : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (∃ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v) ∧ f x ≠ f y))
    (dense : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ G.Adj x y →
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ G.Adj a b →
        (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
    ∃ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v) ∧ Set.InjOn f (T : Set V) := by
  by_cases h : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ G.Adj x y
  · obtain ⟨x,hx,y,hy,ne,na⟩ := h
    obtain ⟨f,hf,d⟩ := free x hx y hy ne
    refine ⟨f,hf,?_⟩
    intro a ha b hb e
    by_contra ab
    rcases dense x hx y hy ne na a ha b hb ab (fun t => hf a (ht ha) b (ht hb) t e) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact d e
    · exact d e.symm
  obtain ⟨f,hf⟩ := has
  refine ⟨f,hf,?_⟩
  intro a ha b hb e
  by_contra ne
  exact h ⟨a,ha,b,hb,ne,fun ab => hf a (ht ha) b (ht hb) ab e⟩

end

section
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- No small separator in any obstruction on these vertices implies a
stronger bound for color classes of contacts in each obstruction. -/
theorem rank_from_cuts
    (ok : ∀ (E K : SimpleGraph V) [DecidableRel E.Adj] [DecidableRel K.Adj],
      IsDegenerate E 1 → IsDegenerate K 2 → ∀ U : Finset V, U ≠ univ →
        ∃ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (E ⊔ K).Adj u v → f u ≠ f v))
    (F D : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel D.Adj]
    (hf : IsDegenerate F 1) (hd : IsDegenerate D 2)
    (bad : ¬ (F ⊔ D).Colorable 5)
    (k : ℕ) (noCut : ¬ (∃ (E K : SimpleGraph V) (iE : DecidableRel E.Adj) (iK : DecidableRel K.Adj),
      @IsDegenerate V _ E iE 1 ∧ @IsDegenerate V _ K iK 2 ∧ ¬ (E ⊔ K).Colorable 5 ∧
      ∃ U T : Finset V, U ≠ univ ∧ T ⊂ U ∧ (∀ u ∈ U, ∀ v ∉ U, (E ⊔ K).Adj u v → u ∈ T) ∧ T.card < k)) :
    ∀ A T B : Finset V, A ≠ univ → T ⊆ A → (∀ u ∈ A, ∀ v ∉ A, (F ⊔ D).Adj u v → u ∈ T) →
      B ⊆ A → (∀ x ∈ T, ∃ y ∈ B, (∀ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v) → f x = f y)) →
      min k A.card ≤ B.card := by
  intro A T B na ta bd _ hb
  by_contra! lt
  obtain ⟨E,K,iE,iK,hE,hK,n,Z,sz,zl,bz⟩ :=
    compress_boundary ok A B na T ta F D hf hd bad bd hb
  have sub : Z ⊆ A := sz.trans ta
  have ss : Z ⊂ A := ⟨sub,fun t =>
    (lt_of_lt_of_le lt (min_le_right _ _)).not_ge ((card_le_card t).trans zl)⟩
  exact noCut ⟨E,K,iE,iK,hE,hK,n,A,Z,na,ss,bz,zl.trans_lt (lt_of_lt_of_le lt (min_le_left _ _))⟩

theorem other_side (G : SimpleGraph V) (U T : Finset V) (hu : U ≠ univ) (ht : T ⊂ U)
    (bd : (∀ u ∈ U, ∀ v ∉ U, (G).Adj u v → u ∈ T)) :
    ∃ C : Finset V, C ≠ univ ∧ T ⊂ C ∧ U ∩ C = T ∧ U ∪ C = univ ∧
      (∀ u ∈ C, ∀ v ∉ C, (G).Adj u v → u ∈ T) ∧
      ∀ u v, G.Adj u v → (u ∈ U ∧ v ∈ U) ∨ (u ∈ C ∧ v ∈ C) := by
  let C := Uᶜ ∪ T
  have mem (x : V) : x ∈ C ↔ x ∉ U ∨ x ∈ T := by simp [C]
  have tc : T ⊆ C := fun x h => (mem x).mpr (Or.inr h)
  refine ⟨C,?_,⟨tc,?_⟩,?_,?_,?_,?_⟩
  · intro e
    apply ht.2
    intro u h
    exact ((mem u).mp (e.symm ▸ mem_univ u)).resolve_left (not_not.mpr h)
  · intro st
    apply hu
    apply eq_univ_of_forall
    intro u
    by_contra nu
    exact nu (ht.1 (st ((mem u).mpr (Or.inl nu))))
  · ext u
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_inter.mp h
      exact ((mem u).mp b).resolve_left (not_not.mpr a)
    · exact fun h => mem_inter.mpr ⟨ht.1 h,tc h⟩
  · apply eq_univ_of_forall
    intro u
    by_cases h : u ∈ U
    · exact mem_union.mpr (Or.inl h)
    · exact mem_union.mpr (Or.inr ((mem u).mpr (Or.inl h)))
  · intro u a v n e
    rcases (mem u).mp a with h|h
    · have vu : v ∈ U := by
        by_contra vn
        exact n ((mem v).mpr (Or.inl vn))
      exact (n (tc (bd v vu u h e.symm))).elim
    · exact h
  · intro u v e
    by_cases a : u ∈ U
    · by_cases b : v ∈ U
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨tc (bd u a v b e),(mem v).mpr (Or.inl b)⟩
    · refine Or.inr ⟨(mem u).mpr (Or.inl a),?_⟩
      by_cases b : v ∈ U
      · exact tc (bd v b u a e.symm)
      exact (mem v).mpr (Or.inl b)

end

section
variable {V : Type} [DecidableEq V]

/-- Incompatible palettes imply at least two distinct missing edges. -/
theorem holes (G : SimpleGraph V) (A T : Finset V) (ht : T ⊆ A)
    (has : ∃ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v))
    (free : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (∃ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v) ∧ f x ≠ f y))
    (blocked : ∀ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v) → ¬ Set.InjOn f (T : Set V)) :
    3 ≤ T.card ∧
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ G.Adj x y ∧
      ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ¬ G.Adj a b ∧
        ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
  have gaps : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ G.Adj x y ∧
      ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ¬ G.Adj a b ∧
        ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
    by_contra no
    obtain ⟨f,hf,i⟩ := almost_complete_rainbow G A T ht has free (by
      intro x hx y hy ne ab a ha b hb e t
      by_contra q
      exact no ⟨x,hx,y,hy,ne,ab,a,ha,b,hb,e,t,q⟩)
    exact blocked f hf i
  refine ⟨?_,gaps⟩
  obtain ⟨x,hx,y,hy,xy,_,a,ha,b,hb,ab,_,diff⟩ := gaps
  by_cases ax : a = x ∨ a = y
  · by_cases bx : b = x ∨ b = y
    · rcases ax with rfl|rfl <;> rcases bx with rfl|rfl <;> simp_all
    · exact two_lt_card_iff.mpr ⟨x,y,b,hx,hy,hb,xy,
        fun h => bx (Or.inl h.symm),fun h => bx (Or.inr h.symm)⟩
  exact two_lt_card_iff.mpr ⟨x,y,a,hx,hy,ha,xy,
    fun h => ax (Or.inl h.symm),fun h => ax (Or.inr h.symm)⟩

end

section
open Classical

variable {V : Type} [DecidableEq V]

/-- Each vertex removed by peeling costs at most twice the degeneracy
in the sum of internal degrees. Stop when two vertices are left. -/
theorem sum_bound (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hg : IsDegenerate G k) (S : Finset V) (hs : 2 ≤ S.card) :
    (∑ v ∈ S, (S.filter (G.Adj v)).card) + 4 * k ≤ 2 * k * S.card + 2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases base : S.card = 2
    · have le : (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ ∑ _v ∈ S, (1 : ℕ) := by
        refine sum_le_sum ?_
        intro v hv
        have sub : S.filter (G.Adj v) ⊆ S.erase v := by
          intro w hw
          obtain ⟨ws,e⟩ := mem_filter.mp hw
          exact mem_erase.mpr ⟨e.ne.symm,ws⟩
        exact (card_le_card sub).trans (by rw [card_erase_of_mem hv,base])
      simp only [sum_const,smul_eq_mul,mul_one,base] at le
      rw [base]
      omega
    obtain ⟨v,hv,deg⟩ := hg S (card_pos.mp (by omega))
    let T := S.erase v
    have vn : v ∉ T := notMem_erase v S
    have eq : insert v T = S := insert_erase hv
    have tc : T.card = S.card - 1 := card_erase_of_mem hv
    have ih' := ih T (erase_ssubset hv) (by omega)
    have add (w : V) : (S.filter (G.Adj w)).card =
        (T.filter (G.Adj w)).card + if G.Adj v w then 1 else 0 := by
      rw [← eq,card_filter,card_filter,sum_insert vn]
      simp only [@SimpleGraph.adj_comm _ G v w]
      exact Nat.add_comm _ _
    have dv : (S.filter (G.Adj v)).card = (T.filter (G.Adj v)).card := by
      simpa only [G.loopless.irrefl,if_false,add_zero] using add v
    have recover : (∑ w ∈ S, (S.filter (G.Adj w)).card) =
        (∑ w ∈ T, (T.filter (G.Adj w)).card) + 2 * (S.filter (G.Adj v)).card := by
      calc
        _ = (S.filter (G.Adj v)).card + ∑ w ∈ T, (S.filter (G.Adj w)).card := by
          exact eq ▸ sum_insert (f := fun w => (S.filter (G.Adj w)).card) vn
        _ = _ := by
          rw [sum_congr rfl (fun w _ => add w),sum_add_distrib,← card_filter,← dv]
          omega
    rw [recover,show S.card = T.card + 1 by omega,mul_add,mul_one]
    change (S.filter (G.Adj v)).card ≤ k at deg
    clear dv recover add
    omega

variable [Fintype V]

theorem eight_low
    (F D : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel D.Adj]
    (hf : IsDegenerate F 1) (hd : IsDegenerate D 2) (ht : Nonempty V)
    (mn : ∀ v, 5 ≤ (univ.filter ((F ⊔ D).Adj v)).card) :
    8 ≤ (univ.filter fun v => (univ.filter ((F ⊔ D).Adj v)).card = 5).card := by
  obtain ⟨x⟩ := ht
  have n : 2 ≤ (univ : Finset V).card :=
    (show 2 ≤ 5 by decide).trans ((mn x).trans (card_filter_le _ _))
  have a := sum_bound F hf univ n
  have b := sum_bound D hd univ n
  let G := F ⊔ D
  have c :
      (∑ _v : V, (6 : ℕ)) ≤
      (∑ v : V, (univ.filter (F.Adj v)).card) +
      (∑ v : V, (univ.filter (D.Adj v)).card) +
      (univ.filter fun v => (univ.filter (G.Adj v)).card = 5).card := by
    rw [card_filter (p := fun v => (univ.filter (G.Adj v)).card = 5),
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum ?_
    intro v _
    have sub : univ.filter (G.Adj v) ⊆ univ.filter (F.Adj v) ∪ univ.filter (D.Adj v) := by
      intro w hw
      rcases (mem_filter.mp hw).2 with e|e
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,e⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,e⟩))
    have le := (card_le_card sub).trans (card_union_le _ _)
    have five : 5 ≤ (univ.filter (G.Adj v)).card := mn v
    split <;> omega
  simp only [sum_const,smul_eq_mul] at c
  change 8 ≤ (univ.filter fun v => (univ.filter (G.Adj v)).card = 5).card
  omega

end

section
open Classical

variable {V : Type}

/-- Add one more vertex, leaving every previously assigned color intact. -/
theorem paint [DecidableEq V] (G : SimpleGraph V) (A : Finset V) (v : V) (vn : v ∉ A)
    (f : V → Fin 5) (hf : (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v))
    (t : Fin 5) (free : ∀ w ∈ A, G.Adj v w → t ≠ f w) :
    ∃ g : V → Fin 5, (∀ u ∈ (insert v A), ∀ w ∈ (insert v A), (G).Adj u w → g u ≠ g w) ∧
      g v = t ∧ ∀ w ∈ A, g w = f w := by
  let g := fun w => if w = v then t else f w
  have gv : g v = t := if_pos rfl
  have same : ∀ w ∈ A, g w = f w := fun w hw => if_neg (ne_of_mem_of_not_mem hw vn)
  refine ⟨g,?_,gv,same⟩
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl|ua <;> rcases mem_insert.mp hb with rfl|ub
  · exact (e.ne rfl).elim
  · rw [gv,same _ ub]; exact free _ ub e
  · rw [same _ ua,gv]; exact (free _ ua e.symm).symm
  · rw [same _ ua,same _ ub]; exact hf _ ua _ ub e

theorem spare (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (v : V) (f : V → Fin 5)
    (lt : ((A.filter (G.Adj v)).image f).card < 5) :
    ∃ t : Fin 5, ∀ w ∈ A, G.Adj v w → t ≠ f w := by
  have miss : ¬ univ ⊆ (A.filter (G.Adj v)).image f := by
    intro sub
    apply lt.not_ge
    simpa using card_le_card sub
  obtain ⟨t,_,nt⟩ := not_subset.mp miss
  exact ⟨t,fun w hw e eq => nt (mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,e⟩,eq.symm⟩)⟩

variable [Fintype V] [DecidableEq V]

/-- If all remaining vertices except r have degree five and see r, color
them greedily before r. Every pair of already colored neighbors of r
must then have different colors in an obstruction. -/
theorem distinct_last (G : SimpleGraph V) [DecidableRel G.Adj]
    (bad : ¬ G.Colorable 5) (r : V) (dr : (univ.filter (G.Adj r)).card = 5)
    (A : Finset V) (rn : r ∉ A)
    (low : ∀ v ∉ A, v ≠ r → G.Adj v r ∧ (univ.filter (G.Adj v)).card = 5)
    (f : V → Fin 5) (hf : (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v)) :
    Set.InjOn f ((A.filter (G.Adj r) : Finset V) : Set V) := by
  suffices claim : ∀ n : ℕ, ∀ B : Finset V, (Bᶜ : Finset V).card = n → r ∉ B →
      (∀ v ∉ B, v ≠ r → G.Adj v r ∧ (univ.filter (G.Adj v)).card = 5) →
      ∀ g : V → Fin 5, (∀ u ∈ B, ∀ v ∈ B, (G).Adj u v → g u ≠ g v) →
        Set.InjOn g ((B.filter (G.Adj r) : Finset V) : Set V) by
    exact claim _ A rfl rn low f hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B sz nr L g hg
    by_cases done : ∀ v ∉ B, v = r
    · have eq : insert r B = univ := by
        apply eq_univ_of_forall
        intro v
        by_cases h : v ∈ B
        · exact mem_insert_of_mem h
        exact mem_insert.mpr (Or.inl (done v h))
      by_contra miss
      have lt : ((B.filter (G.Adj r)).image g).card < (univ.filter (G.Adj r)).card := by
        apply lt_of_lt_of_le ((card_image_le (s := B.filter (G.Adj r)) (f := g)).lt_of_ne
          (fun e => miss (card_image_iff.mp e)))
        exact card_le_card (filter_subset_filter _ (subset_univ B))
      rw [dr] at lt
      obtain ⟨t,ok⟩ := spare G B r g lt
      obtain ⟨h,c,_⟩ := paint G B r nr g hg t ok
      rw [eq] at c
      exact bad ⟨Coloring.mk h (fun {x y} e => c x (mem_univ _) y (mem_univ _) e)⟩
    push Not at done
    obtain ⟨v,nv,vr⟩ := done
    obtain ⟨e,dv⟩ := L v nv vr
    have lt : (B.filter (G.Adj v)).card < 5 := by
      rw [← dv]
      apply card_lt_card
      refine ⟨filter_subset_filter _ (subset_univ _),?_⟩
      intro h
      exact nr (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,e⟩))).1
    obtain ⟨t,ok⟩ := spare G B v g (card_image_le.trans_lt lt)
    obtain ⟨h,c,_,agree⟩ := paint G B v nv g hg t ok
    have prior : ((insert v B)ᶜ : Finset V).card < n := by
      rw [← sz,card_compl,card_compl,card_insert_of_notMem nv]
      have l := card_lt_card (show B ⊂ univ from
        ⟨subset_univ _,fun sub => nv (sub (mem_univ _))⟩)
      rw [card_univ] at l
      omega
    have inj := ih _ prior (insert v B) rfl
      (fun a => (mem_insert.mp a).elim vr.symm nr)
      (fun u b ne => L u (fun t => b (mem_insert_of_mem t)) ne) h c
    intro x hx y hy eq
    obtain ⟨xb,xr⟩ := mem_filter.mp hx
    obtain ⟨yb,yr⟩ := mem_filter.mp hy
    exact inj (mem_filter.mpr ⟨mem_insert_of_mem xb,xr⟩) (mem_filter.mpr ⟨mem_insert_of_mem yb,yr⟩)
      ((agree x xb).trans (eq.trans (agree y yb).symm))

end

section
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Externally, each vertex of a clique of degree-five vertices sees
the same palette, with no repeated colors. -/
theorem clique_lists (G : SimpleGraph V) [DecidableRel G.Adj]
    (bad : ¬ G.Colorable 5) (Q : Finset V)
    (cl : (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (G).Adj a b))
    (low : (∀ a ∈ Q, (univ.filter ((G).Adj a)).card = 5))
    (f : V → Fin 5) (hf : (∀ u ∈ Qᶜ, ∀ v ∈ Qᶜ, (G).Adj u v → f u ≠ f v)) :
    (∀ a ∈ Q, Set.InjOn f (↑((Qᶜ : Finset V).filter (G.Adj a)) : Set V)) ∧
    (∀ a ∈ Q, ∀ b ∈ Q, ∀ x ∈ Qᶜ, G.Adj a x →
      ∃ y ∈ Qᶜ, G.Adj b y ∧ f x = f y) := by
  have rest (a : V) (ha : a ∈ Q) (u : V) (hu : u ∉ Qᶜ) (ne : u ≠ a) :
      G.Adj u a ∧ (univ.filter (G.Adj u)).card = 5 := by
    have uq : u ∈ Q := by simpa using hu
    exact ⟨cl _ uq _ ha ne,low _ uq⟩
  constructor
  · intro a ha
    exact distinct_last G bad a (low _ ha) Qᶜ (by simpa using ha) (rest a ha) f hf
  intro a ha b hb x hx ax
  by_cases ab : a = b
  · subst b; exact ⟨x,hx,ax,rfl⟩
  by_contra no
  have free : ∀ w ∈ Qᶜ, G.Adj b w → f x ≠ f w :=
    fun w hw e t => no ⟨w,hw,e,t⟩
  obtain ⟨g,c,gb,agree⟩ := paint G Qᶜ b (by simpa using hb) f hf (f x) free
  have an : a ∉ insert b Qᶜ := fun t => (mem_insert.mp t).elim ab (fun h => mem_compl.mp h ha)
  have inj := distinct_last G bad a (low _ ha) (insert b Qᶜ) an
    (fun u n ne => rest a ha u (fun h => n (mem_insert_of_mem h)) ne) g c
  have bx : b = x := inj
    (mem_filter.mpr ⟨mem_insert_self _ _,cl a ha b hb ab⟩)
    (mem_filter.mpr ⟨mem_insert_of_mem hx,ax⟩) (gb.trans (agree _ hx).symm)
  exact mem_compl.mp hx (bx ▸ hb)

theorem exterior_size (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset V) (cl : (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (G).Adj a b))
    (low : (∀ a ∈ Q, (univ.filter ((G).Adj a)).card = 5)) (a : V) (ha : a ∈ Q) :
    ((Qᶜ : Finset V).filter (G.Adj a)).card + Q.card = 6 := by
  have eq : ((Qᶜ : Finset V).filter (G.Adj a)) ∪ Q.erase a = univ.filter (G.Adj a) := by
    ext x
    simp only [mem_union,mem_filter,mem_compl,mem_erase,mem_univ,true_and]
    constructor
    · rintro (⟨_,e⟩|⟨ne,h⟩)
      · exact e
      · exact cl a ha x h ne.symm
    · intro e
      by_cases hx : x ∈ Q
      · exact Or.inr ⟨e.ne.symm,hx⟩
      exact Or.inl ⟨hx,e⟩
  have dis : Disjoint ((Qᶜ : Finset V).filter (G.Adj a)) (Q.erase a) := by
    exact disjoint_left.mpr fun _ h g => mem_compl.mp (mem_filter.mp h).1 (mem_erase.mp g).2
  have h := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_erase_of_mem ha,low a ha] at h
  have := card_pos.mpr (show Q.Nonempty from ⟨a,ha⟩)
  omega

end

section
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A restriction depending only on the uncolored graph. Relative to
any row of contacts of the clique, some exterior contacts remain free,
and no row contains exactly one free contact. -/
theorem stopping (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (size : 8 ≤ Fintype.card V)
    (ok : ∀ A : Finset V, A ≠ univ → ∃ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v))
    (bad : ¬ G.Colorable 5)
    (rank : ∀ A T B : Finset V, A ≠ univ → T ⊆ A → (∀ u ∈ A, ∀ v ∉ A, (G).Adj u v → u ∈ T) →
      B ⊆ A → (∀ x ∈ T, ∃ y ∈ B, (∀ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (G).Adj u v → f u ≠ f v) → f x = f y)) →
      min k A.card ≤ B.card) :
    ∀ Q : Finset V, (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (G).Adj a b) →
      (∀ a ∈ Q, (univ.filter ((G).Adj a)).card = 5) → 6 < Q.card + k →
      ∀ r ∈ Q, ∃ X : Finset V, X ⊆ Qᶜ ∧
        (∀ x ∈ X, ¬ (G).Adj r x) ∧ (∃ x ∈ X, ∃ a ∈ Q, (G).Adj a x) ∧
        ∀ a ∈ Q, (X.filter ((G).Adj a)).card ≠ 1 := by
  intro Q cl low large r hr
  let U := Qᶜ
  have nu : U ≠ univ := fun h => mem_compl.mp (show r ∈ U from h.symm ▸ mem_univ r) hr
  obtain ⟨f0,h0⟩ := ok U nu
  let B := U.filter (G.Adj r)
  let fixed := fun x => ∃ y ∈ B, (∀ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (G).Adj u v → f u ≠ f v) → f x = f y)
  let X := U.filter fun x => ¬ fixed x
  have xu : X ⊆ U := filter_subset _ _
  have fixedB : ∀ x ∈ B, fixed x := fun x hx => ⟨x,hx,fun _ _ => rfl⟩
  refine ⟨X,xu,?_,?_,?_⟩
  · intro x hx adj
    exact (mem_filter.mp hx).2 (fixedB x (mem_filter.mpr ⟨xu hx,adj⟩))
  · by_contra none
    let T := U.filter fixed
    have bd : (∀ u ∈ U, ∀ v ∉ U, (G).Adj u v → u ∈ T) := by
      intro x hx v vn e
      have vq : v ∈ Q := by simpa [U] using vn
      refine mem_filter.mpr ⟨hx,?_⟩
      by_contra h
      exact none ⟨x,mem_filter.mpr ⟨hx,h⟩,v,vq,e.symm⟩
    have l := rank U T B nu (filter_subset _ _) bd (filter_subset _ _)
      (fun x hx => (mem_filter.mp hx).2)
    have bc : B.card + Q.card = 6 := exterior_size G Q cl low r hr
    have eq : U.card = Fintype.card V - Q.card := card_compl Q
    omega
  · intro a ha one
    obtain ⟨x,eq⟩ := card_eq_one.mp one
    have hx : x ∈ X.filter (G.Adj a) := eq.symm ▸ mem_singleton_self x
    obtain ⟨xX,ax⟩ := mem_filter.mp hx
    have xU := xu xX
    obtain ⟨i0,list0⟩ := clique_lists G bad Q cl low f0 h0
    obtain ⟨z,zu,rz,hz⟩ := list0 a ha r hr x xU ax
    have zb : z ∈ B := mem_filter.mpr ⟨zu,rz⟩
    apply (mem_filter.mp xX).2
    refine ⟨z,zb,?_⟩
    intro f hf
    obtain ⟨inj,lists⟩ := clique_lists G bad Q cl low f hf
    obtain ⟨w,wu,aw,ew⟩ := lists r hr a ha z zu rz
    by_cases wx : w = x
    · subst w; exact ew.symm
    have fw : fixed w := by
      by_contra nw
      have m : w ∈ X.filter (G.Adj a) := mem_filter.mpr ⟨mem_filter.mpr ⟨wu,nw⟩,aw⟩
      exact wx (mem_singleton.mp (eq ▸ m))
    obtain ⟨b,hb,wb⟩ := fw
    have bz : b = z := inj r hr hb zb ((wb f hf).symm.trans ew.symm)
    subst b
    exact (wx (i0 a ha (mem_filter.mpr ⟨wu,aw⟩) (mem_filter.mpr ⟨xU,ax⟩)
      ((wb f0 h0).trans hz.symm))).elim

end

open Classical

/-- Matching boundary palettes at a three-vertex separator. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    IsDegenerate F 1 → IsDegenerate D 2 →
    (∀ A : Finset V, A ≠ univ → ∃ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v)) →
    (∀ v, 5 ≤ (univ.filter ((F ⊔ D).Adj v)).card) →
    8 ≤ (univ.filter fun v => (univ.filter ((F ⊔ D).Adj v)).card = 5).card →
    (∀ A T B : Finset V, A ≠ univ → T ⊆ A → (∀ u ∈ A, ∀ v ∉ A, (F ⊔ D).Adj u v → u ∈ T) →
      B ⊆ A → (∀ x ∈ T, ∃ y ∈ B, (∀ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v) → f x = f y)) →
      min 3 A.card ≤ B.card) →
    (∀ Q : Finset V, (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (F ⊔ D).Adj a b) →
        (∀ a ∈ Q, (univ.filter ((F ⊔ D).Adj a)).card = 5) → 6 < Q.card + 3 →
        ∀ r ∈ Q, ∃ X : Finset V, X ⊆ Qᶜ ∧
          (∀ x ∈ X, ¬ (F ⊔ D).Adj r x) ∧ (∃ x ∈ X, ∃ a ∈ Q, (F ⊔ D).Adj a x) ∧
          ∀ a ∈ Q, (X.filter ((F ⊔ D).Adj a)).card ≠ 1) →
    ∀ A C T : Finset V, A ≠ univ → C ≠ univ →
    A ∩ C = T → A ∪ C = univ → T.card = 3 →
    (∀ u v, (F ⊔ D).Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ C ∧ v ∈ C)) →
    (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ (F ⊔ D).Adj x y ∧
      ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ¬ (F ⊔ D).Adj a b ∧
        ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) →
    (∀ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v) → ¬ Set.InjOn f (T : Set V)) →
    ∃ f g : V → Fin 5,
      (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v) ∧
      (∀ u ∈ C, ∀ v ∈ C, (F ⊔ D).Adj u v → g u ≠ g v) ∧
      ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ g x = g y

/-- Matching boundary palettes at a four-vertex separator. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    IsDegenerate F 1 → IsDegenerate D 2 →
    (∀ A : Finset V, A ≠ univ → ∃ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v)) →
    (∀ v, 5 ≤ (univ.filter ((F ⊔ D).Adj v)).card) →
    8 ≤ (univ.filter fun v => (univ.filter ((F ⊔ D).Adj v)).card = 5).card →
    (∀ A T B : Finset V, A ≠ univ → T ⊆ A → (∀ u ∈ A, ∀ v ∉ A, (F ⊔ D).Adj u v → u ∈ T) →
      B ⊆ A → (∀ x ∈ T, ∃ y ∈ B, (∀ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v) → f x = f y)) →
      min 4 A.card ≤ B.card) →
    (∀ Q : Finset V, (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (F ⊔ D).Adj a b) →
        (∀ a ∈ Q, (univ.filter ((F ⊔ D).Adj a)).card = 5) → 6 < Q.card + 4 →
        ∀ r ∈ Q, ∃ X : Finset V, X ⊆ Qᶜ ∧
          (∀ x ∈ X, ¬ (F ⊔ D).Adj r x) ∧ (∃ x ∈ X, ∃ a ∈ Q, (F ⊔ D).Adj a x) ∧
          ∀ a ∈ Q, (X.filter ((F ⊔ D).Adj a)).card ≠ 1) →
    ∀ A C T : Finset V, A ≠ univ → C ≠ univ →
    A ∩ C = T → A ∪ C = univ → T.card = 4 →
    (∀ u v, (F ⊔ D).Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ C ∧ v ∈ C)) →
    (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ (F ⊔ D).Adj x y ∧
      ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ¬ (F ⊔ D).Adj a b ∧
        ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) →
    (∀ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v) → ¬ Set.InjOn f (T : Set V)) →
    ∃ f g : V → Fin 5,
      (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v) ∧
      (∀ u ∈ C, ∀ v ∈ C, (F ⊔ D).Adj u v → g u ≠ g v) ∧
      ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ g x = g y

/-- Produce a repeat around one low vertex in the high-connectivity case. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    IsDegenerate F 1 → IsDegenerate D 2 →
    (∀ A : Finset V, A ≠ univ → ∃ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v)) →
    (∀ v, 5 ≤ (univ.filter ((F ⊔ D).Adj v)).card) →
    8 ≤ (univ.filter fun v => (univ.filter ((F ⊔ D).Adj v)).card = 5).card →
    (∀ A T B : Finset V, A ≠ univ → T ⊆ A → (∀ u ∈ A, ∀ v ∉ A, (F ⊔ D).Adj u v → u ∈ T) →
      B ⊆ A → (∀ x ∈ T, ∃ y ∈ B, (∀ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v) → f x = f y)) →
      min 5 A.card ≤ B.card) →
    (∀ Q : Finset V, (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (F ⊔ D).Adj a b) →
        (∀ a ∈ Q, (univ.filter ((F ⊔ D).Adj a)).card = 5) → 6 < Q.card + 5 →
        ∀ r ∈ Q, ∃ X : Finset V, X ⊆ Qᶜ ∧
          (∀ x ∈ X, ¬ (F ⊔ D).Adj r x) ∧ (∃ x ∈ X, ∃ a ∈ Q, (F ⊔ D).Adj a x) ∧
          ∀ a ∈ Q, (X.filter ((F ⊔ D).Adj a)).card ≠ 1) →
    ∃ x : V, (univ.filter ((F ⊔ D).Adj x)).card = 5 ∧
      ∃ f : V → Fin 5, (∀ u ∈ (univ.erase x), ∀ v ∈ (univ.erase x), (F ⊔ D).Adj u v → f u ≠ f v) ∧
        ∃ a b, (F ⊔ D).Adj x a ∧ (F ⊔ D).Adj x b ∧ a ≠ b ∧ f a = f b

section
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

theorem low_counts
    (ok : ∀ (E K : SimpleGraph V) [DecidableRel E.Adj] [DecidableRel K.Adj],
      IsDegenerate E 1 → IsDegenerate K 2 → ∀ U : Finset V, U ≠ univ →
        ∃ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (E ⊔ K).Adj u v → f u ≠ f v))
    (F D : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel D.Adj]
    (hf : IsDegenerate F 1) (hd : IsDegenerate D 2)
    (bad : ¬ (F ⊔ D).Colorable 5) :
    (∀ v, 5 ≤ (univ.filter ((F ⊔ D).Adj v)).card) ∧
    8 ≤ (univ.filter fun v => (univ.filter ((F ⊔ D).Adj v)).card = 5).card ∧
    8 ≤ Fintype.card V := by
  have ne : Nonempty V := by
    by_contra n
    exact bad ⟨Coloring.mk (fun _ => (0 : Fin 5)) fun {u _} _ => (n ⟨u⟩).elim⟩
  have mn := degree_bound ok F D hf hd bad
  have l := eight_low F D hf hd ne mn
  exact ⟨mn,l,l.trans (card_le_univ _)⟩

set_option maxHeartbeats 1200000 in
theorem upgrade
    (ok : ∀ (E K : SimpleGraph V) [DecidableRel E.Adj] [DecidableRel K.Adj],
      IsDegenerate E 1 → IsDegenerate K 2 → ∀ U : Finset V, U ≠ univ →
        ∃ f : V → Fin 5, (∀ u ∈ U, ∀ v ∈ U, (E ⊔ K).Adj u v → f u ≠ f v))
    (h1 : H1) (h2 : H2) (k : ℕ) (hk : k ≤ 5) :
    ¬ (∃ (E K : SimpleGraph V) (iE : DecidableRel E.Adj) (iK : DecidableRel K.Adj),
      @IsDegenerate V _ E iE 1 ∧ @IsDegenerate V _ K iK 2 ∧ ¬ (E ⊔ K).Colorable 5 ∧
      ∃ U T : Finset V, U ≠ univ ∧ T ⊂ U ∧ (∀ u ∈ U, ∀ v ∉ U, (E ⊔ K).Adj u v → u ∈ T) ∧ T.card < k) := by
  induction k with
  | zero =>
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,lt⟩
    exact Nat.not_lt_zero _ lt
  | succ k ih =>
    have prev := ih (by omega)
    rintro ⟨F,D,iF,iD,hf,hd,bad,U,T,nu,tu,bd,lt⟩
    have rank := rank_from_cuts ok F D hf hd bad k prev
    have tk : T.card = k := by
      have ge : k ≤ T.card := by
        by_contra! low
        exact prev ⟨F,D,iF,iD,hf,hd,bad,U,T,nu,tu,bd,low⟩
      omega
    obtain ⟨mn,eight,size⟩ := low_counts ok F D hf hd bad
    have color := ok F D hf hd
    have stop := stopping (F ⊔ D) k size color bad rank
    have rainbow : ∀ A C : Finset V, A ≠ univ → C ≠ univ →
        A ∩ C = T → A ∪ C = univ →
        (∀ u v, (F ⊔ D).Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ C ∧ v ∈ C)) →
        ∃ f : V → Fin 5, (∀ u ∈ A, ∀ v ∈ A, (F ⊔ D).Adj u v → f u ≠ f v) ∧ Set.InjOn f (T : Set V) := by
      intro A C na nc ac all edges
      have ta : T ⊆ A := ac ▸ inter_subset_left
      have boundary : (∀ u ∈ A, ∀ v ∉ A, (F ⊔ D).Adj u v → u ∈ T) := by
        intro a ha v vn e
        have hc := ((edges a v e).resolve_left fun p => vn p.2).1
        exact ac ▸ mem_inter.mpr ⟨ha,hc⟩
      have free := pair_freedom (F ⊔ D) A T (by
        intro B bt rep
        have r := rank A T B na ta boundary (bt.trans ta) rep
        rw [← tk,min_eq_left (card_le_card ta)] at r
        exact r)
      by_contra no
      obtain ⟨three,gaps⟩ := holes (F ⊔ D) A T ta (color A na) free
        (fun f proper inj => no ⟨f,proper,inj⟩)
      apply bad
      apply palette_glue (F ⊔ D) A C T ac edges
      have split : k = 3 ∨ k = 4 := by omega
      rcases split with rfl|rfl
      · exact h1 V F D hf hd color mn eight rank stop A C T na nc ac all tk edges gaps
          (fun f proper inj => no ⟨f,proper,inj⟩)
      exact h2 V F D hf hd color mn eight rank stop A C T na nc ac all tk edges gaps
        (fun f proper inj => no ⟨f,proper,inj⟩)
    obtain ⟨C,nc,_,both,all,_,edges⟩ := other_side (F ⊔ D) U T nu tu bd
    obtain ⟨f,p,i⟩ := rainbow U C nu nc both all edges
    obtain ⟨g,q,j⟩ := rainbow C U nc nu ((inter_comm C U).trans both)
      ((union_comm C U).trans all) (fun u v e => (edges u v e).symm)
    refine bad (palette_glue (F ⊔ D) U C T both edges ⟨f,g,p,q,?_⟩)
    intro x hx y hy
    exact ⟨fun t => congrArg g (i hx hy t),fun t => congrArg f (j hx hy t)⟩

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_coloring_the_union_of_degenerate_graphs.main := by
  intro h1 h2 h3
  suffices all : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (F D : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel D.Adj],
      Fintype.card V = n → IsDegenerate F 1 → IsDegenerate D 2 → (F ⊔ D).Colorable 5 by
    intro V _ _ F D _ _ hf hd
    exact all _ V F D rfl hf hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ F D _ _ size hf hd
    have ok := proper_sides (V := V) (by
      intro W _ _ E K _ _ lt he hk
      exact ih _ (lt.trans_eq size) W E K rfl he hk)
    by_contra bad
    have cuts := upgrade ok h1 h2 5 le_rfl
    have rank := rank_from_cuts ok F D hf hd bad 5 cuts
    obtain ⟨mn,eight,num⟩ := low_counts ok F D hf hd bad
    have colors := ok F D hf hd
    have stop := stopping (F ⊔ D) 5 num colors bad rank
    obtain ⟨x,deg,f,hf',a,b,xa,xb,ab,same⟩ := h3 V F D hf hd colors mn eight rank stop
    have inj := distinct_last (F ⊔ D) bad x deg (univ.erase x) (notMem_erase x univ)
      (fun v nv ne => (nv (mem_erase.mpr ⟨ne,mem_univ _⟩)).elim) f hf'
    exact ab (inj (mem_filter.mpr ⟨mem_erase.mpr ⟨xa.ne.symm,mem_univ _⟩,xa⟩)
      (mem_filter.mpr ⟨mem_erase.mpr ⟨xb.ne.symm,mem_univ _⟩,xb⟩) same)

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R3
