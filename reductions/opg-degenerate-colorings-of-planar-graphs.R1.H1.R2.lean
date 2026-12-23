import OMAReductions.R_opg_degenerate_colorings_of_planar_graphs_R1

/-!
Deletion obstructions for the triangle-free case.

At a vertex with at most four neighbours, every colouring of the deletion
must repeat a neighbour colour if it cannot be extended. At a vertex with
two neighbours the obstruction is much stronger. Each of the four other
colours must give an alternating connection between the two neighbours
in that same colouring. In particular, both neighbours have degree at
least five. We use relative degrees throughout, so no transport of the
drawing across vertex renumberings is needed.
-/

namespace OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H1_R2

open OMA.S_opg_degenerate_colorings_of_planar_graphs
open Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
  {f : Fin n → Fin 5} {x a b : Fin n}

private noncomputable def nbr (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u : Fin n) :=
  S.filter (G.Adj u)

private def Good (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (f : Fin n → Fin 5) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) ∧
  ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
    ∀ T ⊆ S, (∀ v ∈ T, f v ∈ K) → T.Nonempty →
      ∃ v ∈ T, (nbr G T v).card < K.card

private theorem memN {u v : Fin n} : v ∈ nbr G S u ↔ v ∈ S ∧ G.Adj u v :=
  mem_filter

private theorem monoN {T : Finset (Fin n)} (h : T ⊆ S) :
    nbr G T x ⊆ nbr G S x := filter_subset_filter _ h

private theorem old {u : Fin n} (hu : u ∈ nbr G S x) : u ∈ S.erase x :=
  mem_erase.mpr ⟨(memN.mp hu).2.ne.symm, (memN.mp hu).1⟩

/-- A failed insertion produces a set of minimum degree at least the
number of allowed colours. The inserted vertex belongs to this set. -/
private theorem obstruction (hx : x ∈ S) (hf : Good G (S.erase x) f)
    (fail : ¬ ∃ g, Good G S g) (c : Fin 5) (hc : c ∉ (nbr G S x).image f) :
    ∃ (K : Finset (Fin 5)) (T : Finset (Fin n)), T ⊆ S ∧ x ∈ T ∧ c ∈ K ∧
      2 ≤ K.card ∧ K.card ≤ 4 ∧ (∀ u ∈ T, u ≠ x → f u ∈ K) ∧
      ∀ u ∈ T, K.card ≤ (nbr G T u).card := by
  let g : Fin n → Fin 5 := fun u => if u = x then c else f u
  have proper : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → g u ≠ g v := by
    intro u hu v hv h
    by_cases eu : u = x
    · subst u
      simpa [g, h.ne.symm] using
        (show c ≠ f v from fun e => hc (mem_image.mpr ⟨v, memN.mpr ⟨hv,h⟩, e.symm⟩))
    by_cases ev : v = x
    · subst v
      simpa [g, eu] using
        (show f u ≠ c from fun e => hc (mem_image.mpr ⟨u, memN.mpr ⟨hu,h.symm⟩, e⟩))
    simpa [g, eu, ev] using hf.1 u (mem_erase.mpr ⟨eu,hu⟩) v (mem_erase.mpr ⟨ev,hv⟩) h
  have bad : ¬ Good G S g := fun hg => fail ⟨g,hg⟩
  rw [Good, and_iff_right proper] at bad
  push Not at bad
  obtain ⟨K,hk,h4,T,ts,tk,nt,deg⟩ := bad
  have xt : x ∈ T := by
    by_contra h
    have sub : T ⊆ S.erase x := fun u hu => mem_erase.mpr ⟨by rintro rfl; contradiction,ts hu⟩
    obtain ⟨v,hv,lt⟩ := hf.2 K hk h4 T sub (fun u hu => by
      simpa [g,(mem_erase.mp (sub hu)).1] using tk u hu) nt
    exact lt.not_ge (deg v hv)
  have ck : c ∈ K := by simpa [g] using tk x xt
  have two : 2 ≤ K.card := by
    obtain ⟨u,hu⟩ := card_pos.mp (hk.trans (deg x xt))
    obtain ⟨ut,adj⟩ := memN.mp hu
    by_contra! h
    exact proper x hx u (ts ut) adj (card_le_one.mp (by omega) _ (tk x xt) _ (tk u ut))
  exact ⟨K,T,ts,xt,ck,two,h4,fun u hu e => by simpa [g,e] using tk u hu,deg⟩

private theorem repeat_color (hx : x ∈ S) (hf : Good G (S.erase x) f)
    (fail : ¬ ∃ g, Good G S g) (small : (nbr G S x).card ≤ 4) :
    ∃ u ∈ nbr G S x, ∃ v ∈ nbr G S x, u ≠ v ∧ f u = f v := by
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
    (show ((nbr G S x).image f).card < (univ : Finset (Fin 5)).card by
      simp only [card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans small))
  obtain ⟨K,T,ts,xt,ck,_,_,col,deg⟩ := obstruction hx hf fail c hc
  have lt : (K.erase c).card < (nbr G T x).card := by
    rw [card_erase_of_mem ck]
    have := deg x xt
    omega
  obtain ⟨u,hu,v,hv,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt (f := f)
    (fun z hz => mem_erase.mpr ⟨fun e => hc (mem_image.mpr ⟨z,monoN ts hz,e⟩),
      col z (memN.mp hz).1 (memN.mp hz).2.ne.symm⟩)
  exact ⟨u,monoN ts hu,v,monoN ts hv,ne,eq⟩

/-- A nontrivial two-colour forest cannot have just one possible leaf.
Remove that leaf and pass the exception to its sole neighbour. -/
private theorem prune (hf : Good G S f) (K : Finset (Fin 5)) (hk : K.card = 2)
    (U : Finset (Fin n)) (sub : U ⊆ S) (col : ∀ v ∈ U, f v ∈ K)
    (r : Fin n) (hr : r ∈ U) (pos : 1 ≤ (nbr G U r).card)
    (high : ∀ v ∈ U, v ≠ r → 2 ≤ (nbr G U v).card) : False := by
  revert sub col r
  refine Finset.strongInductionOn U ?_
  intro U ih sub col r hr pos high
  obtain ⟨v,hv,lt⟩ := hf.2 K (by omega) (by omega) U sub col ⟨r,hr⟩
  rw [hk] at lt
  have vr : v = r := by by_contra h; exact lt.not_ge (high v hv h)
  subst v
  obtain ⟨w,hw⟩ := card_pos.mp pos
  obtain ⟨wu,rw'⟩ := memN.mp hw
  have hw2 := high w wu rw'.ne.symm
  refine ih (U.erase r) (erase_ssubset hr) ((erase_subset _ _).trans sub)
    (fun z hz => col z (mem_erase.mp hz).2) w (mem_erase.mpr ⟨rw'.ne.symm,wu⟩) ?_ ?_
  · have hmem : r ∈ nbr G U w := memN.mpr ⟨hr,rw'.symm⟩
    unfold nbr at hmem hw2 ⊢
    rw [filter_erase,card_erase_of_mem hmem]
    omega
  · intro z hz zw
    obtain ⟨zr,zu⟩ := mem_erase.mp hz
    have hnot : r ∉ nbr G U z := fun h => zw (card_le_one.mp (by omega) z
      (memN.mpr ⟨zu,(memN.mp h).2.symm⟩) w hw)
    unfold nbr at *
    rw [filter_erase,erase_eq_of_notMem hnot]
    exact high z zu zr

private def Linked (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (f : Fin n → Fin 5)
    (i j : Fin 5) (a b : Fin n) : Prop :=
  Relation.ReflTransGen (fun u v => G.Adj u v ∧ u ∈ S ∧ v ∈ S ∧
    (f u = i ∨ f u = j) ∧ (f v = i ∨ f v = j)) a b

/-- The part reachable from a would have a single possible leaf if
the other neighbour were not reachable. -/
private theorem force_link (hf : Good G (S.erase x) f)
    {K : Finset (Fin 5)} {T : Finset (Fin n)} (ts : T ⊆ S)
    (hk : K.card = 2) (col : ∀ u ∈ T, u ≠ x → f u ∈ K)
    (deg : ∀ u ∈ T, K.card ≤ (nbr G T u).card)
    (pair : nbr G T x = {a,b}) (c : Fin 5) (colors : ∀ i ∈ K, i = f a ∨ i = c) :
    Linked G (S.erase x) f (f a) c a b := by
  classical
  by_contra no
  let P := Linked G (S.erase x) f (f a) c a
  let U := (T.erase x).filter P
  have at' : a ∈ T.erase x := old (show a ∈ nbr G T x by simp [pair])
  have au : a ∈ U := mem_filter.mpr ⟨at',Relation.ReflTransGen.refl⟩
  have sub : U ⊆ S.erase x :=
    (filter_subset _ _).trans (erase_subset_erase _ ts)
  have uc : ∀ u ∈ U, f u ∈ K := by
    intro u hu
    obtain ⟨ne,ut⟩ := mem_erase.mp (mem_filter.mp hu).1
    exact col u ut ne
  have closed : ∀ u ∈ U, (nbr G T u).erase x ⊆ nbr G U u := by
    intro u hu v hv
    obtain ⟨ne,vt⟩ := mem_erase.mp hv
    obtain ⟨vt',adj⟩ := memN.mp vt
    have reach : P u := (mem_filter.mp hu).2
    have step : P v := Relation.ReflTransGen.tail reach
      ⟨adj,sub hu,mem_erase.mpr ⟨ne,ts vt'⟩,colors _ (uc u hu),colors _ (col v vt' ne)⟩
    exact memN.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,vt'⟩,step⟩,adj⟩
  apply prune hf K hk U sub uc a au
  · refine le_trans ?_ (card_le_card (closed a au))
    have h := deg a (mem_erase.mp at').2
    rw [card_erase_eq_ite]
    split <;> omega
  · intro u hu hne
    have ut := (mem_erase.mp (mem_filter.mp hu).1).2
    have hx : x ∉ nbr G T u := by
      intro hx
      have h : u ∈ nbr G T x := memN.mpr ⟨ut,(memN.mp hx).2.symm⟩
      rw [pair,mem_insert,mem_singleton] at h
      exact no ((h.resolve_left hne) ▸ (show P u from (mem_filter.mp hu).2) : P b)
    have h := closed u hu
    rw [erase_eq_of_notMem hx] at h
    exact hk ▸ (deg u ut).trans (card_le_card h)

private theorem pair_info (hx : x ∈ S) (hf : Good G (S.erase x) f)
    (fail : ¬ ∃ g, Good G S g) (ab : a ≠ b) (pair : nbr G S x = {a,b}) :
    f a = f b ∧ ∀ c, c ≠ f a →
      Linked G (S.erase x) f (f a) c a b ∧ c ∈ (nbr G (S.erase x) a).image f := by
  have two : (nbr G S x).card = 2 := by rw [pair,card_pair ab]
  obtain ⟨u,hu,v,hv,uv,e⟩ := repeat_color hx hf fail (by omega)
  have eq : f a = f b := by
    simp only [pair,mem_insert,mem_singleton] at hu hv
    grind
  refine ⟨eq,?_⟩
  intro c ca
  have hc : c ∉ (nbr G S x).image f := by simp [pair,← eq,ca]
  obtain ⟨K,T,ts,xt,ck,lo,_,col,deg⟩ := obstruction hx hf fail c hc
  have le := (deg x xt).trans (card_le_card (monoN ts))
  have hk : K.card = 2 := by omega
  have full : nbr G T x = {a,b} :=
    (eq_of_subset_of_card_le (monoN ts) (two.le.trans (hk.ge.trans (deg x xt)))).trans pair
  have ha : a ∈ nbr G T x := by simp [full]
  obtain ⟨at',xa⟩ := memN.mp ha
  have ak := col a at' xa.ne.symm
  have colors : ∀ i ∈ K, i = f a ∨ i = c := by
    have sub : ({f a,c} : Finset _) ⊆ K := insert_subset ak (singleton_subset_iff.mpr ck)
    have same := eq_of_subset_of_card_le sub (by rw [hk,card_pair ca.symm])
    simp [← same]
  refine ⟨force_link hf ts hk col deg full c colors,?_⟩
  obtain ⟨z,hz,zx⟩ := exists_mem_ne (lo.trans (deg a at')) x
  obtain ⟨zt,az⟩ := memN.mp hz
  have zs := mem_erase.mpr ⟨zx,ts zt⟩
  exact mem_image.mpr ⟨z,memN.mpr ⟨zs,az⟩,
    (colors _ (col z zt zx)).resolve_left (hf.1 a (old (monoN ts ha)) z zs az).symm⟩

private theorem heavy (hx : x ∈ S) (hf : Good G (S.erase x) f)
    (fail : ¬ ∃ g, Good G S g) (ab : a ≠ b) (pair : nbr G S x = {a,b}) :
    5 ≤ (nbr G S a).card := by
  have ax : x ∈ nbr G S a :=
    memN.mpr ⟨hx,(memN.mp (show a ∈ nbr G S x by simp [pair])).2.symm⟩
  have sub : univ.erase (f a) ⊆ (nbr G (S.erase x) a).image f := by
    intro c hc
    exact ((pair_info hx hf fail ab pair).2 c (mem_erase.mp hc).1).2
  have le := (card_le_card sub).trans card_image_le
  unfold nbr at le ax ⊢
  rw [filter_erase,card_erase_of_mem ax,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at le
  omega

/-- A test using only vertices at distance at most two from x. For
each unused colour c there is a palette K containing c, with at least
|K| neighbours seeing at least |K|-1 old neighbours in these colours. -/
private def Crowded (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n)
    (f : Fin n → Fin 5) : Prop :=
  (∃ u ∈ nbr G S x, ∃ v ∈ nbr G S x, u ≠ v ∧ f u = f v) ∧
  ∀ c ∉ (nbr G S x).image f, ∃ K : Finset (Fin 5), c ∈ K ∧ 2 ≤ K.card ∧ K.card ≤ 4 ∧
    K.card ≤ ((nbr G S x).filter fun u => f u ∈ K ∧
      K.card ≤ ((nbr G (S.erase x) u).filter fun z => f z ∈ K).card + 1).card

private theorem crowded_of_failure (hx : x ∈ S) (hf : Good G (S.erase x) f)
    (fail : ¬ ∃ g, Good G S g) (small : (nbr G S x).card ≤ 4) : Crowded G S x f := by
  refine ⟨repeat_color hx hf fail small,?_⟩
  intro c hc
  obtain ⟨K,T,ts,xt,ck,lo,hi,col,deg⟩ := obstruction hx hf fail c hc
  refine ⟨K,ck,lo,hi,(deg x xt).trans (card_le_card ?_)⟩
  intro u hu
  obtain ⟨ut,xu⟩ := memN.mp hu
  refine mem_filter.mpr ⟨monoN ts hu,col u ut xu.ne.symm,?_⟩
  have sub : (nbr G T u).erase x ⊆ (nbr G (S.erase x) u).filter fun z => f z ∈ K := by
    intro z hz
    obtain ⟨zx,zu⟩ := mem_erase.mp hz
    obtain ⟨zt,uz⟩ := memN.mp zu
    exact mem_filter.mpr ⟨memN.mpr ⟨mem_erase.mpr ⟨zx,ts zt⟩,uz⟩,col z zt zx⟩
  have le := card_le_card sub
  rw [card_erase_of_mem (show x ∈ nbr G T u from memN.mpr ⟨xt,xu.symm⟩)] at le
  have := deg u ut
  omega

/-- Every deletion has a colouring, and no low-degree vertex has
a deletion colouring passing the local insertion test. -/
private def Frame (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, (∃ f, Good G (S.erase x) f) ∧
    ((nbr G S x).card ≤ 4 → ∀ f, Good G (S.erase x) f → Crowded G S x f)

/-- In the presence of a degree-two vertex, find one deletion
colouring that separates the two ends, either by their colours
or by disconnecting them in a two-colour subgraph. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → Planar G →
    ∀ S : Finset (Fin n),
    let N := fun (A : Finset (Fin n)) (x : Fin n) => A.filter (G.Adj x)
    let good := fun (A : Finset (Fin n)) (f : Fin n → Fin 5) =>
      (∀ u ∈ A, ∀ v ∈ A, G.Adj u v → f u ≠ f v) ∧
      ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
        ∀ T ⊆ A, (∀ v ∈ T, f v ∈ K) → T.Nonempty →
          ∃ v ∈ T, (N T v).card < K.card
    let crowded := fun (x : Fin n) (f : Fin n → Fin 5) =>
      (∃ u ∈ N S x, ∃ v ∈ N S x, u ≠ v ∧ f u = f v) ∧
      ∀ c ∉ (N S x).image f, ∃ K : Finset (Fin 5), c ∈ K ∧ 2 ≤ K.card ∧ K.card ≤ 4 ∧
        K.card ≤ ((N S x).filter fun u => f u ∈ K ∧
          K.card ≤ ((N (S.erase x) u).filter fun z => f z ∈ K).card + 1).card
    (S.Nonempty ∧ ∀ x ∈ S, (∃ f, good (S.erase x) f) ∧
      ((N S x).card ≤ 4 → ∀ f, good (S.erase x) f → crowded x f)) →
    (∀ x ∈ S, 2 ≤ (N S x).card) → (∃ x ∈ S, (N S x).card = 2) →
    (∀ x ∈ S, ∀ a b, a ≠ b → N S x = {a,b} →
      5 ≤ (N S a).card ∧ 5 ≤ (N S b).card) →
    ∃ x ∈ S, ∃ a b, a ≠ b ∧ N S x = {a,b} ∧
      ∃ f, good (S.erase x) f ∧
        (f a ≠ f b ∨ ∃ c, c ≠ f a ∧ ¬ Relation.ReflTransGen
          (fun u v => G.Adj u v ∧ u ∈ S.erase x ∧ v ∈ S.erase x ∧
            (f u = f a ∨ f u = c) ∧ (f v = f a ∨ f v = c)) a b)

/-- Minimum degree at least three with all low-degree deletions crowded. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → Planar G →
    ∀ S : Finset (Fin n),
    let N := fun (A : Finset (Fin n)) (x : Fin n) => A.filter (G.Adj x)
    let good := fun (A : Finset (Fin n)) (f : Fin n → Fin 5) =>
      (∀ u ∈ A, ∀ v ∈ A, G.Adj u v → f u ≠ f v) ∧
      ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
        ∀ T ⊆ A, (∀ v ∈ T, f v ∈ K) → T.Nonempty →
          ∃ v ∈ T, (N T v).card < K.card
    let crowded := fun (x : Fin n) (f : Fin n → Fin 5) =>
      (∃ u ∈ N S x, ∃ v ∈ N S x, u ≠ v ∧ f u = f v) ∧
      ∀ c ∉ (N S x).image f, ∃ K : Finset (Fin 5), c ∈ K ∧ 2 ≤ K.card ∧ K.card ≤ 4 ∧
        K.card ≤ ((N S x).filter fun u => f u ∈ K ∧
          K.card ≤ ((N (S.erase x) u).filter fun z => f z ∈ K).card + 1).card
    (S.Nonempty ∧ ∀ x ∈ S, (∃ f, good (S.erase x) f) ∧
      ((N S x).card ≤ 4 → ∀ f, good (S.erase x) f → crowded x f)) →
    (∀ x ∈ S, 3 ≤ (N S x).card) → ∃ f, good S f

lemma color_on (h1 : H1) (h2 : H2) (ht : G.CliqueFree 3) (hp : Planar G)
    (S : Finset (Fin n)) : ∃ f, Good G S f := by
  refine Finset.strongInductionOn S ?_
  intro U ih
  by_contra fail
  have ne : U.Nonempty := by
    by_contra h
    apply fail
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro u hu
      exact (h ⟨u,hu⟩).elim
    · intro K _ _ T sub _ nt
      exact (h (nt.mono sub)).elim
  have frame : Frame G U :=
    ⟨ne, fun x hx => ⟨ih _ (erase_ssubset hx), fun small _ hf =>
      crowded_of_failure hx hf fail small⟩⟩
  have low : ∀ x ∈ U, 2 ≤ (nbr G U x).card := by
    intro v hv
    by_contra! h
    obtain ⟨g,hg⟩ := (frame.2 v hv).1
    obtain ⟨p,ph,q,qh,pq,_⟩ := ((frame.2 v hv).2 (by omega) g hg).1
    exact pq (card_le_one.mp (by omega) _ ph _ qh)
  by_cases deg2 : ∃ x ∈ U, (nbr G U x).card = 2
  · have ends : ∀ x ∈ U, ∀ a b, a ≠ b → nbr G U x = {a,b} →
        5 ≤ (nbr G U a).card ∧ 5 ≤ (nbr G U b).card := by
      intro v hv p q pq pair
      obtain ⟨g,hg⟩ := (frame.2 v hv).1
      exact ⟨heavy hv hg fail pq pair,heavy hv hg fail pq.symm
        (pair.trans (pair_comm _ _))⟩
    obtain ⟨v,hv,p,q,pq,pair,f,hf,sep⟩ := h1 n G ht hp U frame low deg2 ends
    obtain ⟨e,h⟩ := pair_info hv hf fail pq pair
    obtain ⟨c,hc,cut⟩ := sep.resolve_left (not_not.mpr e)
    exact cut (h c hc).1
  · apply fail
    refine h2 n G ht hp U frame ?_
    intro v hv
    change 3 ≤ (nbr G U v).card
    have := low v hv
    have h : (nbr G U v).card ≠ 2 := fun e => deg2 ⟨v,hv,e⟩
    omega

theorem main : H1 → H2 → OMA.R_opg_degenerate_colorings_of_planar_graphs_R1.H1 := by
  intro h1 h2 n G _ _ ht hp
  obtain ⟨f,hf⟩ := color_on h1 h2 ht hp univ
  refine ⟨SimpleGraph.Coloring.mk f (fun {u v} huv =>
    hf.1 u (mem_univ _) v (mem_univ _) huv),?_⟩
  intro K lo hi T col ne
  obtain ⟨v,hv,lt⟩ := hf.2 K lo hi T (subset_univ _) col ne
  exact ⟨v,hv,Nat.le_sub_one_of_lt lt⟩

end OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H1_R2
