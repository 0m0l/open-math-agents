import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2

/-!
The pentagon-colorable case of the triangle-free step. The minimum-degree
and elementary induced-path lemmas are adapted from the parent reduction
by selius-lab (e8d43b3909fee72d847d69e3866687c9f1508215, Apache 2.0).
The counting argument and orientation proof are by Alexander Richard
Towell with Shannon (OpenAI Codex, GPT-6). The final dense interface
lemma is motivated by David Torcivia's sufficient condition.
-/

-- Reduction WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1 of step WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2
-- Credit: @queelius

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | tail _ he ih =>
        rename_i a b hab
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y, hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK

omit [Fintype V] [DecidableEq V] in
private theorem singleton_isTree (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  rw [coe_singleton]
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem tree_add_unique_leaves (T S : Finset V)
    (hT : (G.induce (↑T : Set V)).IsTree)
    (hdis : Disjoint S T)
    (hi : G.IsIndepSet (S : Set V))
    (huniq : ∀ x ∈ S, ∃ v ∈ T, G.Adj x v ∧ ∀ y ∈ T, G.Adj x y → y = v) :
    (G.induce (↑(T ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | @insert a S haS ih =>
    have hST : Disjoint S T := hdis.mono_left (subset_insert _ _)
    have hSi : G.IsIndepSet (S : Set V) :=
      hi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have htree := ih hST hSi (fun x hx => huniq x (mem_insert_of_mem hx))
    obtain ⟨v, hvT, hav, hvuniq⟩ := huniq a (mem_insert_self a S)
    have haT : a ∉ T := fun h => Finset.disjoint_left.mp hdis (mem_insert_self _ _) h
    have haU : a ∉ (T ∪ S) := by simp [haS, haT]
    have hvU : v ∈ T ∪ S := mem_union.mpr (Or.inl hvT)
    have hnew := htree.induce_insert_of_unique_adj haU hvU hav (by
      intro y hy hay
      rcases mem_union.mp hy with hyT | hyS
      · exact hvuniq y hyT hay
      · exact (hi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rwa [union_insert]

omit [Fintype V] in
private theorem induced_p2_isTree {a b : V} (hab : G.Adj a b) :
    (G.induce (↑({a, b} : Finset V) : Set V)).IsTree := by
  have h1 := singleton_isTree (G := G) b
  have hna : a ∉ ({b} : Finset V) := by simp [hab.ne]
  exact h1.induce_insert_of_unique_adj hna (mem_singleton_self b) hab (by
    intro y hy _
    exact mem_singleton.mp hy)

omit [Fintype V] in
private theorem induced_p4_isTree {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (G.induce (↑({a, b, c, d} : Finset V) : Set V)).IsTree := by
  have h2 := induced_p2_isTree hcd
  have hnb : b ∉ ({c, d} : Finset V) := by simp [hbc.ne, hbd]
  have h3 := h2.induce_insert_of_unique_adj hnb (mem_insert_self c {d}) hbc (by
    intro y hy hby
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    · rw [mem_singleton.mp hy] at hby
      exact (hnbd hby).elim)
  have hna : a ∉ ({b, c, d} : Finset V) := by simp [hab.ne, hac, had]
  exact h3.induce_insert_of_unique_adj hna (mem_insert_self b {c, d}) hab (by
    intro y hy hay
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact (hnac hay).elim
    · rw [mem_singleton.mp hy] at hay
      exact (hnad hay).elim)

variable {k : ℕ} {color : V → Fin 5} {L R : V → Finset V}

private theorem attach_bound {T A B D : Finset V}
    (ht : largestInducedTreeSize G ≤ k+2)
    (hT : (G.induce (↑T : Set V)).IsTree)
    (hab : Disjoint A B) (hd : Disjoint (A ∪ B) D)
    (hi : ∀ x ∈ A ∪ B ∪ D, ∀ y ∈ A ∪ B ∪ D, ¬ G.Adj x y)
    (hu : ∀ x ∈ A ∪ B ∪ D, x ∉ T ∧
      ∃ v ∈ T, G.Adj x v ∧ ∀ z ∈ T, G.Adj x z → z = v) :
    T.card + (A.card + B.card + D.card) ≤ k+2 := by
  have hs : Disjoint (A ∪ B ∪ D) T := disjoint_left.mpr fun _ hx => (hu _ hx).1
  have htree := tree_add_unique_leaves T _ hT hs
    (fun _ hx _ hy _ => hi _ hx _ hy) (fun x hx => (hu x hx).2)
  have h := (card_le_largestInducedTreeSize htree).trans ht
  rwa [card_union_of_disjoint hs.symm, card_union_of_disjoint hd,
    card_union_of_disjoint hab] at h

/- Attaching some successors of u instead of successors of v. -/
set_option maxHeartbeats 1800000 in
private theorem replace_leaves
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ x y, G.Adj x y → color y = color x + 1 ∨ color x = color y + 1)
    (hl : ∀ x y, y ∈ L x ↔ G.Adj x y ∧ color x = color y + 1)
    (hr : ∀ x y, y ∈ R x ↔ G.Adj x y ∧ color y = color x + 1)
    {u v : V} (uv : v ∈ R u)
    (T : Finset V) (hv : v ∉ T)
    (hT : ∀ x ∈ T, ∀ y ∈ R x, y ∈ T) :
    (L u).card + (R u ∩ T).card + (R v \ T).card ≤ k := by
  obtain ⟨hadj, cv⟩ := (hr _ _).mp uv
  have h := attach_bound (A := L u) (B := R u ∩ T) (D := R v \ T)
    ht (induced_p2_isTree hadj)
  have ab : Disjoint (L u) (R u ∩ T) := by
    refine disjoint_left.mpr fun x ax bx => ?_
    have := ((hl _ _).mp ax).2
    have := ((hr _ _).mp (mem_inter.mp bx).1).2
    omega
  have ad : Disjoint (L u ∪ R u ∩ T) (R v \ T) := by
    refine disjoint_left.mpr fun x ax dx => ?_
    have cx := ((hr _ _).mp (mem_sdiff.mp dx).1).2
    rcases mem_union.mp ax with ha|hb
    · have := ((hl _ _).mp ha).2
      omega
    · exact (mem_sdiff.mp dx).2 (mem_inter.mp hb).2
  have cases (x : V) (hx : x ∈ L u ∪ R u ∩ T ∪ (R v \ T)) :
      (G.Adj u x ∧ color u = color x + 1) ∨
      (G.Adj u x ∧ color x = color u + 1 ∧ x ∈ T) ∨
      (G.Adj v x ∧ color x = color v + 1 ∧ x ∉ T) := by
    simp only [mem_union, mem_inter, mem_sdiff, hl, hr] at hx
    tauto
  have hi : ∀ x ∈ L u ∪ R u ∩ T ∪ (R v \ T), ∀ y ∈ L u ∪ R u ∩ T ∪ (R v \ T), ¬ G.Adj x y := by
    intro x hx y hy xy
    have c := hc _ _ xy
    rcases cases x hx with ⟨_, hx⟩|⟨_,hx,tx⟩|⟨_,hx,tx⟩ <;>
      rcases cases y hy with ⟨_,hy⟩|⟨_,hy,ty⟩|⟨_,hy,ty⟩ <;> try omega
    · exact ty (hT _ tx _ ((hr _ _).mpr ⟨xy,by omega⟩))
    · exact tx (hT _ ty _ ((hr _ _).mpr ⟨xy.symm,by omega⟩))
  specialize h ab ad hi
  have hleaf (x : V) (hx : x ∈ L u ∪ R u ∩ T ∪ (R v \ T)) :
      x ∉ ({u,v} : Finset V) ∧
        ∃ a ∈ ({u,v} : Finset V), G.Adj x a ∧ ∀ z ∈ ({u,v} : Finset V), G.Adj x z → z = a := by
    rcases cases x hx with ⟨ax,cx⟩|⟨ax,cx,tx⟩|⟨ax,cx,_⟩
    · have nv : x ≠ v := fun e => by rw [e] at cx; omega
      refine ⟨by simp [ax.ne.symm,nv],u,by simp,ax.symm,?_⟩
      intro z hz xz
      rcases mem_insert.mp hz with eq|h
      · exact eq
      rw [mem_singleton.mp h] at xz
      have := hc _ _ xz
      omega
    · have nv : x ≠ v := fun e => hv (e ▸ tx)
      refine ⟨by simp [ax.ne.symm,nv],u,by simp,ax.symm,?_⟩
      intro z hz xz
      rcases mem_insert.mp hz with eq|h
      · exact eq
      rw [mem_singleton.mp h] at xz
      have := hc _ _ xz
      omega
    · have nu : x ≠ u := fun e => by rw [e] at cx; omega
      refine ⟨by simp [ax.ne.symm,nu],v,by simp,ax.symm,?_⟩
      intro z hz xz
      rcases mem_insert.mp hz with eq|h
      · rw [eq] at xz
        have := hc _ _ xz
        omega
      exact mem_singleton.mp h
  specialize h hleaf
  rw [card_insert_of_notMem (by simp [hadj.ne]), card_singleton] at h
  omega

/- Across a successor-closed cut there are three independent groups of
leaves on a four-vertex path. -/
set_option maxHeartbeats 2200000 in
private theorem cut_path
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hl : ∀ a b, b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    {u v w x : V} (uv : v ∈ R u) (vw : w ∈ R v) (wx : x ∈ R w)
    (T : Finset V) (hu : u ∉ T) (hv : v ∈ T)
    (hT : ∀ a ∈ T, ∀ b ∈ R a, b ∈ T) :
    (L u).card + (L x \ T).card + (R x).card + 2 ≤ k := by
  obtain ⟨e1,c1⟩ := (hr _ _).mp uv
  obtain ⟨e2,c2⟩ := (hr _ _).mp vw
  obtain ⟨e3,c3⟩ := (hr _ _).mp wx
  have tx := hT _ (hT _ hv _ vw) _ wx
  have n1 : u ≠ w := fun e => by rw [e] at c1; omega
  have n2 : u ≠ x := fun e => hu (e.symm ▸ tx)
  have n3 : v ≠ x := fun e => by rw [e] at c2; omega
  have hp := induced_p4_isTree e1 e2 e3 (by intro h; have := hc _ _ h; omega)
    (by intro h; have := hc _ _ h; omega) (by intro h; have := hc _ _ h; omega)
    n1 n2 n3
  have ab : Disjoint (L u) (L x \ T) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    have ca := ((hl _ _).mp ha).2
    have cb := ((hl _ _).mp (mem_sdiff.mp hb).1).2
    omega
  have ad : Disjoint (L u ∪ (L x \ T)) (R x) := by
    refine disjoint_left.mpr fun a ha hd => ?_
    have cd := ((hr _ _).mp hd).2
    rcases mem_union.mp ha with ax|bx
    · have := (hl _ _).mp ax
      exact hu (hT _ (hT _ tx _ hd) _ ((hr _ _).mpr ⟨this.1.symm,this.2⟩))
    · have := ((hl _ _).mp (mem_sdiff.mp bx).1).2
      omega
  let U := L u ∪ (L x \ T) ∪ R x
  have cases (a : V) (ha : a ∈ U) :
      (G.Adj u a ∧ color u = color a + 1 ∧ a ∉ T) ∨
      (G.Adj x a ∧ color x = color a + 1 ∧ a ∉ T) ∨
      (G.Adj x a ∧ color a = color x + 1 ∧ a ∈ T) := by
    rcases mem_union.mp ha with hab|ar
    · rcases mem_union.mp hab with au|ax
      · obtain ⟨e,c⟩ := (hl _ _).mp au
        exact Or.inl ⟨e,c,fun ta => hu (hT _ ta _ ((hr _ _).mpr ⟨e.symm,c⟩))⟩
      obtain ⟨axt,at'⟩ := mem_sdiff.mp ax
      exact Or.inr (Or.inl ⟨((hl _ _).mp axt).1,((hl _ _).mp axt).2,at'⟩)
    exact Or.inr (Or.inr ⟨((hr _ _).mp ar).1,((hr _ _).mp ar).2,hT _ tx _ ar⟩)
  have hi : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b := by
    intro a ha b hb e
    have := hc _ _ e
    rcases cases _ ha with ⟨_,ca,_⟩|⟨_,ca,_⟩|⟨_,ca,_⟩ <;>
      rcases cases _ hb with ⟨_,cb,_⟩|⟨_,cb,_⟩|⟨_,cb,_⟩ <;> omega
  have h := attach_bound ht hp ab ad hi
  have hleaf (a : V) (ha : a ∈ U) :
      a ∉ ({u,v,w,x} : Finset V) ∧
      ∃ b ∈ ({u,v,w,x} : Finset V), G.Adj a b ∧
        ∀ z ∈ ({u,v,w,x} : Finset V), G.Adj a z → z = b := by
    have out : a ∉ ({u,v,w,x} : Finset V) := by
      have tw := hT _ hv _ vw
      have hca : (color u = color a + 1) ∨ (color x = color a + 1 ∧ a ∉ T) ∨
          (color a = color x + 1) := by
        rcases cases _ ha with ⟨_,ca,_⟩|⟨_,ca,ta⟩|⟨_,ca,_⟩
        · exact Or.inl ca
        · exact Or.inr (Or.inl ⟨ca,ta⟩)
        · exact Or.inr (Or.inr ca)
      intro he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl <;> rcases hca with e|⟨e,t⟩|e <;> try omega
      exact t tw
    refine ⟨out,?_⟩
    rcases cases _ ha with ⟨ea,ca,ta⟩|⟨ea,ca,ta⟩|⟨ea,ca,ta⟩
    · refine ⟨u,by simp,ea.symm,?_⟩
      intro z hz e
      have := hc _ _ e
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · rfl
      · omega
      · omega
      · exact (ta (hT _ tx _ ((hr _ _).mpr ⟨e.symm,by omega⟩))).elim
    · refine ⟨x,by simp,ea.symm,?_⟩
      intro z hz e
      have := hc _ _ e
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · omega
      · exact (ta (hT _ hv _ ((hr _ _).mpr ⟨e.symm,by omega⟩))).elim
      · omega
      · rfl
    · refine ⟨x,by simp,ea.symm,?_⟩
      intro z hz e
      have := hc _ _ e
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact (hu (hT _ ta _ ((hr _ _).mpr ⟨e,by omega⟩))).elim
      · omega
      · omega
      · rfl
  specialize h hleaf
  rw [card_insert_of_notMem (by simp [e1.ne,n1,n2]),
    card_insert_of_notMem (by simp [e2.ne,n3]),
    card_insert_of_notMem (by simp [e3.ne]), card_singleton] at h
  omega

open Relation

variable {E : V → V → Prop}

omit [Fintype V] [DecidableEq V] in
private theorem back_path {a b : V} (h : ReflTransGen E a b) :
    ReflTransGen (Function.swap E) b a := ReflTransGen.swap (r := E) b a h

omit [Fintype V] in
private theorem count_path {a b : V} {T : Finset V}
    (cl : ∀ x ∈ T, ∀ y, E x y → y ∈ T)
    (step : ∀ x y, E x y → y ∉ T → (R y \ T).card ≤ (R x \ T).card)
    (p : ReflTransGen E a b) (hb : b ∉ T) :
    (R b \ T).card ≤ (R a \ T).card := by
  induction p with
  | refl => exact le_rfl
  | @tail b c _ e ih =>
    exact (step b c e hb).trans (ih (fun h => hb (cl _ h _ e)))

private theorem component_counts
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hl : ∀ a b, b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (hd : ∀ a, k ≤ (L a).card + (R a).card)
    (T : Finset V) (cl : ∀ a ∈ T, ∀ b, E a b → b ∈ T)
    (a b : V) (ab : ReflTransGen E a b) (ba : ReflTransGen E b a)
    (na : a ∉ T) : (R a \ T).card = (R b \ T).card := by
  have step (x y : V) (e : E x y) (ny : y ∉ T) : (R y \ T).card ≤ (R x \ T).card := by
    have h := replace_leaves ht hc hl hr ((he _ _).mp e) T ny (by simpa only [he] using cl)
    have := hd x
    have := card_sdiff_add_card_inter (R x) T
    omega
  have nb : b ∉ T := by
    intro hb
    apply na
    clear na ab
    induction ba with
    | refl => exact hb
    | tail _ e ih => exact cl _ ih _ e
  exact le_antisymm (count_path cl step ba na) (count_path cl step ab nb)

omit [Fintype V] [DecidableEq V] in
private theorem cycle_reverse (a : V) :
    (∃ b, E a b ∧ ReflTransGen E b a) ↔
    (∃ b, Function.swap E a b ∧ ReflTransGen (Function.swap E) b a) := by
  constructor
  · rintro ⟨b,e,p⟩
    rcases p.cases_tail with eq|⟨c,q,h⟩
    · subst b
      exact ⟨a,e,.refl⟩
    exact ⟨c,h,back_path ((ReflTransGen.single e).trans q)⟩
  · rintro ⟨b,e,p⟩
    rcases p.cases_tail with eq|⟨c,q,h⟩
    · subst b
      exact ⟨a,e,.refl⟩
    exact ⟨c,h,back_path ((ReflTransGen.single e).trans q)⟩

/- A successor z of a cyclic vertex cannot form a singleton component.
If it did, its reachable set would remain closed after deleting z. -/
private theorem spread_out
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (tri : ∀ a b c, E a b → E a c → ¬ E b c)
    (hc : ∀ T : Finset V, (∀ a ∈ T, ∀ b, E a b → b ∈ T) →
      ∀ a b, ReflTransGen E a b → ReflTransGen E b a →
        a ∉ T → (R a \ T).card = (R b \ T).card)
    {a z : V} (cyc : ∃ b, E a b ∧ ReflTransGen E b a) (az : E a z) :
    ∃ b, E z b ∧ ReflTransGen E b z := by
  classical
  obtain ⟨b, e, p⟩ := cyc
  by_contra hn
  let T := univ.filter (ReflTransGen E z)
  have mk (x : V) : x ∈ T ↔ ReflTransGen E z x := by simp [T]
  have tz : z ∈ T := (mk z).mpr .refl
  have na : a ∉ T := by
    intro ha
    rcases ((mk a).mp ha).cases_head with eq|⟨c,h,q⟩
    · subst a
      exact hn ⟨z,az,.refl⟩
    exact hn ⟨c,h,q.tail az⟩
  have cl (x : V) (hx : x ∈ T) (y : V) (xy : E x y) : y ∈ T :=
    (mk y).mpr (((mk _).mp hx).tail xy)
  have cl' (x : V) (hx : x ∈ T.erase z) (y : V) (xy : E x y) : y ∈ T.erase z := by
    obtain ⟨xz,xt⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨?_,cl _ xt _ xy⟩
    rintro rfl
    rcases ((mk _).mp xt).cases_head with eq|⟨c,h,q⟩
    · exact xz eq.symm
    exact hn ⟨c,h,q.tail xy⟩
  have c₁ := hc T cl a b (.single e) p na
  have c₂ := hc (T.erase z) cl' a b (.single e) p
    (fun h => na (mem_erase.mp h).2)
  have za := (he _ _).mp az
  have zb : z ∉ R b := fun h => tri _ _ _ e az ((he _ _).mpr h)
  have A : R a \ T.erase z = insert z (R a \ T) := by
    ext x
    by_cases h : x = z <;> simp [h,za]
  have B : R b \ T.erase z = R b \ T := by
    ext x
    by_cases h : x = z <;> simp [h,zb]
  rw [A,B,card_insert_of_notMem (by simp [tz])] at c₂
  omega

/- Count arcs between two sets. This will be used both inside the
strong components and between two consecutive colors. -/
omit [Fintype V] in
private theorem count_between
    (dual : ∀ a b, b ∈ R a ↔ a ∈ L b)
    (S T : Finset V) :
    ∑ a ∈ S, (R a ∩ T).card = ∑ b ∈ T, (L b ∩ S).card := by
  have h₁ (a : V) :
      (R a ∩ T) = T.bipartiteAbove (fun x y => y ∈ R x) a := by
    ext b
    simp [bipartiteAbove, and_comm]
  have h₂ (b : V) :
      (L b ∩ S) = S.bipartiteBelow (fun x y => y ∈ R x) b := by
    ext a
    simp [bipartiteBelow, dual, and_comm]
  simp_rw [h₁,h₂]
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _

private theorem internal_count
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (hc : ∀ T : Finset V, (∀ a ∈ T, ∀ b, E a b → b ∈ T) →
      ∀ a b, ReflTransGen E a b → ReflTransGen E b a →
        a ∉ T → (R a \ T).card = (R b \ T).card)
    {a : V} {S : Finset V}
    (mem : ∀ x, x ∈ S ↔ ReflTransGen E a x ∧ ReflTransGen E x a)
    (b : V) (hb : b ∈ S) :
    (R b ∩ S).card = (R a ∩ S).card := by
  classical
  let T := univ.filter fun x => ¬ ReflTransGen E x a
  have mk (x : V) : x ∈ T ↔ ¬ ReflTransGen E x a := by simp [T]
  have cl (x : V) (hx : x ∈ T) (y : V) (xy : E x y) : y ∈ T :=
    (mk _).mpr fun p => (mk _).mp hx (p.head xy)
  have aux (x : V) (ax : ReflTransGen E a x) : R x ∩ S = R x \ T := by
    ext y
    rw [mem_inter, mem_sdiff, mem, mk, not_not]
    exact ⟨fun ⟨r,_,p⟩ => ⟨r,p⟩,fun ⟨r,p⟩ => ⟨r,ax.tail ((he _ _).mpr r),p⟩⟩
  obtain ⟨ab,ba⟩ := (mem _).mp hb
  rw [aux _ ab,aux a .refl]
  exact (hc _ cl a b ab ba (fun h => (mk a).mp h .refl)).symm

private theorem internal_balance
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (hf : ∀ a b, E b a ↔ b ∈ L a)
    (hc : ∀ T : Finset V, (∀ a ∈ T, ∀ b, E a b → b ∈ T) →
      ∀ a b, ReflTransGen E a b → ReflTransGen E b a →
        a ∉ T → (R a \ T).card = (R b \ T).card)
    (hd : ∀ T : Finset V, (∀ a ∈ T, ∀ b, Function.swap E a b → b ∈ T) →
      ∀ a b, ReflTransGen (Function.swap E) a b → ReflTransGen (Function.swap E) b a →
        a ∉ T → (L a \ T).card = (L b \ T).card)
    {a : V} {S : Finset V}
    (mem : ∀ x, x ∈ S ↔ ReflTransGen E a x ∧ ReflTransGen E x a) :
    (R a ∩ S).card = (L a ∩ S).card := by
  have mem' (x : V) : x ∈ S ↔ ReflTransGen (Function.swap E) a x ∧
      ReflTransGen (Function.swap E) x a := by
    rw [mem]
    exact ⟨fun ⟨ax,xa⟩ => ⟨back_path xa,back_path ax⟩,
      fun ⟨xa,ax⟩ => ⟨back_path ax,back_path xa⟩⟩
  have h₁ := internal_count he hc mem
  have h₂ := internal_count (E := Function.swap E) hf hd mem'
  have d (x y : V) : y ∈ R x ↔ x ∈ L y := (he x y).symm.trans (hf y x)
  have s := count_between d S S
  rw [sum_congr rfl h₁,sum_congr rfl h₂, sum_const,sum_const,smul_eq_mul,smul_eq_mul] at s
  have pos : 0 < S.card := card_pos.mpr ⟨a,(mem a).mpr ⟨.refl,.refl⟩⟩
  exact Nat.eq_of_mul_eq_mul_left pos s

/- An arc to a different cyclic component forces a strict increase
from total indegree to internal indegree. -/
private theorem cross_strict
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hl : ∀ a b, b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (hf : ∀ a b, E b a ↔ b ∈ L a)
    (hd : ∀ a, k ≤ (L a).card + (R a).card)
    (counts : ∀ T : Finset V, (∀ a ∈ T, ∀ b, Function.swap E a b → b ∈ T) →
      ∀ a b, ReflTransGen (Function.swap E) a b → ReflTransGen (Function.swap E) b a →
        a ∉ T → (L a \ T).card = (L b \ T).card)
    {u v : V} (uv : E u v) (nv : ¬ ReflTransGen E v u)
    (cyc : ∃ w, E v w ∧ ReflTransGen E w v)
    {S : Finset V} (mem : ∀ a, a ∈ S ↔ ReflTransGen E v a ∧ ReflTransGen E a v) :
    (L u).card < (L v ∩ S).card := by
  classical
  obtain ⟨w,vw,wv⟩ := cyc
  obtain ⟨x,wx,xv⟩ : ∃ x, E w x ∧ ReflTransGen E x v := by
    rcases wv.cases_head with eq|h
    · subst w
      exact ⟨v,vw,.refl⟩
    exact h
  let T := univ.filter (ReflTransGen E v)
  have tv (a : V) : a ∈ T ↔ ReflTransGen E v a := by simp [T]
  have cl (a : V) (ha : a ∈ T) (b : V) (hb : b ∈ R a) : b ∈ T :=
    (tv b).mpr (((tv a).mp ha).tail ((he _ _).mpr hb))
  have cp := cut_path ht hc hl hr ((he _ _).mp uv) ((he _ _).mp vw)
    ((he _ _).mp wx) T (fun hu => nv ((tv u).mp hu)) ((tv _).mpr .refl) cl
  have eq : L x ∩ T = L x ∩ S := by
    ext a
    rw [mem_inter, mem_inter, tv, mem]
    exact ⟨fun ⟨ax,p⟩ => ⟨ax,p,xv.head ((hf _ _).mpr ax)⟩,fun ⟨ax,p,_⟩ => ⟨ax,p⟩⟩
  have ms (a : V) : a ∈ S ↔ ReflTransGen (Function.swap E) v a ∧
      ReflTransGen (Function.swap E) a v := by
    rw [mem]
    exact ⟨fun ⟨ax,xa⟩ => ⟨back_path xa,back_path ax⟩,
      fun ⟨xa,ax⟩ => ⟨back_path ax,back_path xa⟩⟩
  have hsum := card_sdiff_add_card_inter (L x) T
  rw [eq,internal_count (E := Function.swap E) hf counts ms x
    ((mem x).mpr ⟨(ReflTransGen.single vw).tail wx,xv⟩)] at hsum
  have := hd x
  omega

/- A closed walk of length five in the pentagon runs consistently
in one direction, by considering its five signed increments. -/
set_option maxHeartbeats 1400000 in
omit [Fintype V] [DecidableEq V] in
private theorem oriented_pentagon
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (he : ∀ a b, E a b ↔ G.Adj a b ∧ color b = color a + 1)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    ∃ f : Fin 5 → V, (∀ i, color (f i) = i) ∧ ∀ i, E (f i) (f (i+1)) := by
  have build (v : Fin 5 → V) (e : ∀ i, E (v i) (v (i+1))) :
      ∃ f : Fin 5 → V, (∀ i, color (f i) = i) ∧ ∀ i, E (f i) (f (i+1)) := by
    have cv (i : Fin 5) : color (v i) = i + color (v 0) := by
      have c (j : Fin 5) := ((he _ _).mp (e j)).2
      have c0 : color (v 1) = color (v 0) + 1 := c 0
      have c1 : color (v 2) = color (v 1) + 1 := c 1
      have c2 : color (v 3) = color (v 2) + 1 := c 2
      have c3 : color (v 4) = color (v 3) + 1 := c 3
      fin_cases i <;> simp [c0,c1,c2,c3] <;> omega
    refine ⟨fun i => v (i - color (v 0)),?_,?_⟩
    · intro i
      exact (cv _).trans (sub_add_cancel _ _)
    · intro i
      change E (v (i-color (v 0))) (v (i+1-color (v 0)))
      rw [show i+1-color (v 0) = i-color (v 0)+1 by abel]
      exact e _
  obtain ⟨a,p,_,hlen⟩ := h5
  cases p with
  | nil => simp at hlen
  | @cons _ b _ ab p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | @cons _ c _ bc p₂ =>
      cases p₂ with
      | nil => simp at hlen
      | @cons _ d _ cd p₃ =>
        cases p₃ with
        | nil => simp at hlen
        | @cons _ e _ de p₄ =>
          cases p₄ with
          | nil => simp at hlen
          | @cons _ f _ ea p₅ =>
            cases p₅ with
            | cons _ _ => simp at hlen
            | nil =>
              have signs : ∀ i j l m n : Fin 5,
                  (j = i+1 ∨ i = j+1) → (l = j+1 ∨ j = l+1) →
                  (m = l+1 ∨ l = m+1) → (n = m+1 ∨ m = n+1) →
                  (i = n+1 ∨ n = i+1) →
                  (j=i+1 ∧ l=j+1 ∧ m=l+1 ∧ n=m+1 ∧ i=n+1) ∨
                  (i=j+1 ∧ j=l+1 ∧ l=m+1 ∧ m=n+1 ∧ n=i+1) := by decide +kernel
              rcases signs _ _ _ _ _ (hc _ _ ab) (hc _ _ bc) (hc _ _ cd)
                  (hc _ _ de) (hc _ _ ea) with ⟨u,v,w,x,y⟩|⟨u,v,w,x,y⟩
              · refine build ![a,b,c,d,e] ?_
                intro i
                fin_cases i
                · exact (he _ _).mpr ⟨ab,u⟩
                · exact (he _ _).mpr ⟨bc,v⟩
                · exact (he _ _).mpr ⟨cd,w⟩
                · exact (he _ _).mpr ⟨de,x⟩
                · exact (he _ _).mpr ⟨ea,y⟩
              · refine build ![a,e,d,c,b] ?_
                intro i
                fin_cases i
                · exact (he _ _).mpr ⟨ea.symm,y⟩
                · exact (he _ _).mpr ⟨de.symm,x⟩
                · exact (he _ _).mpr ⟨cd.symm,w⟩
                · exact (he _ _).mpr ⟨bc.symm,v⟩
                · exact (he _ _).mpr ⟨ab.symm,u⟩

set_option maxHeartbeats 1800000 in
private theorem strong
    (hg : G.Connected) (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hl : ∀ a b, b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    (he : ∀ a b, E a b ↔ b ∈ R a)
    (hf : ∀ a b, E b a ↔ b ∈ L a)
    (hd : ∀ a, k ≤ (L a).card + (R a).card)
    (f : Fin 5 → V) (hfive : ∀ i, E (f i) (f (i+1))) :
    ∀ a b, ReflTransGen E a b := by
  classical
  have flip : ∀ i j : Fin 5, -i = -j+1 ↔ j=i+1 := by decide
  have hc' (a b : V) (e : G.Adj a b) :
      -color b = -color a+1 ∨ -color a = -color b+1 := by
    rw [flip,flip]
    exact (hc _ _ e).symm
  have hl' (a b : V) : b ∈ R a ↔ G.Adj a b ∧ -color a = -color b+1 := by
    rw [flip,hr]
  have hr' (a b : V) : b ∈ L a ↔ G.Adj a b ∧ -color b = -color a+1 := by
    rw [flip,hl]
  have hd' (a : V) : k ≤ (R a).card + (L a).card := by rw [add_comm]; exact hd a
  have fwd := component_counts ht hc hl hr he hd
  have rev := component_counts (color := fun x => -color x) (E := Function.swap E)
    ht hc' hl' hr' hf hd'
  have dir (x y : V) (xy : G.Adj x y) : E x y ∨ E y x := by
    rcases hc _ _ xy with h|h
    · exact .inl ((he _ _).mpr ((hr _ _).mpr ⟨xy,h⟩))
    · exact .inr ((he _ _).mpr ((hr _ _).mpr ⟨xy.symm,h⟩))
  have ct (a b : V) (h : E a b) := ((hr _ _).mp ((he _ _).mp h)).2
  have tri (a b c : V) (ab : E a b) (ac : E a c) (bc : E b c) : False := by
    have := ct _ _ ab
    have := ct _ _ ac
    have := ct _ _ bc
    omega
  have tri' (a b c : V) (ab : E b a) (ac : E c a) (bc : E c b) : False :=
    tri _ _ _ bc ac ab
  have st : E (f 0) (f 1) := hfive 0
  have ts : ReflTransGen E (f 1) (f 0) := by
    exact (((ReflTransGen.single (hfive 1)).tail (hfive 2)).tail (hfive 3)).tail (hfive 4)
  have cyclic (x : V) : ∃ y, E x y ∧ ReflTransGen E y x := by
    have path := (G.reachable_iff_reflTransGen (f 0) x).mp (hg (f 0) x)
    induction path with
    | refl => exact ⟨f 1,st,ts⟩
    | @tail a b _ h ih =>
      rcases dir a b h with ab|ba
      · exact spread_out he tri fwd ih ab
      · exact (cycle_reverse b).mpr (spread_out (E := Function.swap E)
          hf tri' rev ((cycle_reverse a).mp ih) ba)
  have returns (u v : V) (e : E u v) : ReflTransGen E v u := by
    by_contra contra
    let S (a : V) := univ.filter fun z => ReflTransGen E a z ∧ ReflTransGen E z a
    have ms (a z : V) : z ∈ S a ↔ ReflTransGen E a z ∧ ReflTransGen E z a := by simp [S]
    have mf (a z : V) : z ∈ S a ↔ ReflTransGen (Function.swap E) a z ∧
        ReflTransGen (Function.swap E) z a := by
      rw [ms]
      exact ⟨fun ⟨az,za⟩ => ⟨back_path za,back_path az⟩,
        fun ⟨za,az⟩ => ⟨back_path az,back_path za⟩⟩
    have strict := cross_strict ht hc hl hr he hf hd rev e contra (cyclic v) (ms v)
    have strict' := cross_strict (color := fun x => -color x) (E := Function.swap E)
      (u := v) (v := u) ht hc' hl' hr' hf he hd' fwd e
      (fun p => contra (back_path p)) ((cycle_reverse u).mp (cyclic u)) (mf u)
    have bu := internal_balance he hf fwd rev (ms u)
    have bv := internal_balance he hf fwd rev (ms v)
    have iu : (L u ∩ S u).card ≤ (L u).card := card_le_card inter_subset_left
    have iv : (R v ∩ S v).card ≤ (R v).card := card_le_card inter_subset_left
    omega
  intro a b
  have path := (G.reachable_iff_reflTransGen a b).mp (hg a b)
  induction path with
  | refl => exact .refl
  | @tail x y _ h ih =>
    rcases dir x y h with xy|yx
    · exact ih.tail xy
    exact ih.trans (returns _ _ yx)

variable {N : V → Finset V} {r : ℕ}

/- The two ends are in the same color class. Exclusive neighbors lie
in the two adjacent colors, hence form an independent set. -/
set_option maxHeartbeats 1200000 in
private theorem shared
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hn : ∀ a b, b ∈ N a ↔ G.Adj a b)
    (dn : ∀ x, (N x).card = 2*r)
    (ht : largestInducedTreeSize G ≤ 2*r+2)
    {x y : V} (ce : color x = color y)
    (both : (N x ∩ N y).Nonempty) :
    r+1 ≤ (N x ∩ N y).card := by
  obtain ⟨z,hz⟩ := both
  obtain ⟨xz,yz⟩ := mem_inter.mp hz
  by_cases eq : x = y
  · subst y
    have pos := card_pos.mpr (show (N x).Nonempty from ⟨_,xz⟩)
    rw [inter_self,dn]
    rw [dn] at pos
    omega
  have ex := (hn _ _).mp xz
  have ey := (hn _ _).mp yz
  have nxy : ¬ G.Adj x y := by
    intro e
    have := hc _ _ e
    omega
  have hpath : (G.induce (↑({x,y,z} : Finset V) : Set V)).IsTree := by
    apply (induced_p2_isTree ey).induce_insert_of_unique_adj
      (show x ∉ ({y,z} : Finset V) by simp [eq,ex.ne]) (by simp) ex
    intro a ha ax
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact (nxy ax).elim
    · rfl
  let S := (N x \ N y) ∪ (N y \ N x)
  have choice (a : V) (ha : a ∈ S) :
      (G.Adj x a ∧ ¬ G.Adj y a) ∨ (G.Adj y a ∧ ¬ G.Adj x a) := by
    simpa only [S,mem_union,mem_sdiff,hn] using ha
  have ca (a : V) (ha : a ∈ S) : color x = color a + 1 ∨ color a = color x + 1 := by
    rcases choice a ha with ⟨e,_⟩|⟨e,_⟩
    · exact (hc _ _ e).symm
    rw [ce]
    exact (hc _ _ e).symm
  have hi : G.IsIndepSet (S : Set V) := by
    intro a ha b hb _ ab
    have := hc _ _ ab
    have := ca a ha
    have := ca b hb
    omega
  have dis : Disjoint S ({x,y,z} : Finset V) := by
    refine disjoint_left.mpr fun a ha h => ?_
    have := ca _ ha
    have c := choice a ha
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · omega
    · omega
    · tauto
  have bound := (card_le_largestInducedTreeSize (tree_add_unique_leaves _ S hpath dis hi (by
    intro a ha
    have naz : ¬ G.Adj a z := by
      intro h
      have := hc _ _ h
      have := hc _ _ ex
      have := ca _ ha
      omega
    rcases choice a ha with ⟨e,ne⟩|⟨e,ne⟩
    · refine ⟨x,by simp,e.symm,?_⟩
      intro w hw aw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · rfl
      · exact (ne aw.symm).elim
      exact (naz aw).elim
    · refine ⟨y,by simp,e.symm,?_⟩
      intro w hw aw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact (ne aw.symm).elim
      · rfl
      exact (naz aw).elim))).trans ht
  have dd : Disjoint (N x \ N y) (N y \ N x) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have h₁ := card_sdiff_add_card_inter (N x) (N y)
  have h₂ := card_sdiff_add_card_inter (N y) (N x)
  rw [inter_comm, dn] at h₂
  rw [dn] at h₁
  rw [card_union_of_disjoint dis.symm,card_insert_of_notMem (by simp [eq,ex.ne]),
    card_insert_of_notMem (by simp [ey.ne]),card_singleton,
    card_union_of_disjoint dd] at bound
  omega

/- More than half of a neighborhood forces transitivity of sharing.
Propagate sharing along directed paths starting at a pentagon. -/
set_option maxHeartbeats 1500000 in
omit [Fintype V] in
private theorem all_share
    (hn : ∀ a b, b ∈ N a ↔ G.Adj a b)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    (dn : ∀ x, (N x).card = 2*r)
    (dr : ∀ x, (R x).card = r)
    (en : ∀ a b, E a b ↔ b ∈ R a)
    (sc : ∀ a b, ReflTransGen E a b) (pos : 0 < r)
    (f : Fin 5 → V) (cf : ∀ i, color (f i) = i) (ef : ∀ i, E (f i) (f (i+1)))
    (size : ∀ {x y}, color x = color y → (N x ∩ N y).Nonempty →
      r+1 ≤ (N x ∩ N y).card) :
    ∀ x y, color x = color y → r+1 ≤ (N x ∩ N y).card := by
  have merge {a b d : V} (hab : r+1 ≤ (N a ∩ N b).card) (hbd : r+1 ≤ (N b ∩ N d).card) :
      (N a ∩ N d).Nonempty := by
    have sub : (N a ∩ N b) ∪ (N b ∩ N d) ⊆ N b := union_subset inter_subset_right inter_subset_left
    have h := (card_le_card sub).trans_eq (dn b)
    have eq := card_inter_add_card_union (N a ∩ N b) (N b ∩ N d)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((N a ∩ N b) ∩ (N b ∩ N d)).card by omega)
    exact ⟨i,mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).1,
      (mem_inter.mp (mem_inter.mp hi).2).2⟩⟩
  have follow (a b : V) (c : color a = color b)
      (h : r+1 ≤ (N a ∩ N b).card) {x y : V} (ax : E a x) (by' : E b y) :
      r+1 ≤ (N x ∩ N y).card := by
    have sub : (N a ∩ N b) ∪ R a ⊆ N a := by
      refine union_subset inter_subset_left fun z hz => ?_
      exact (hn _ _).mpr ((hr _ _).mp hz).1
    have bound := (card_le_card sub).trans_eq (dn a)
    have eq := card_inter_add_card_union (N a ∩ N b) (R a)
    rw [dr] at eq
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((N a ∩ N b) ∩ R a).card by omega)
    obtain ⟨az,cz⟩ := (hr a z).mp (mem_inter.mp hz).2
    have bz := (hn b z).mp (mem_inter.mp (mem_inter.mp hz).1).2
    obtain ⟨ex,cx⟩ := (hr _ _).mp ((en _ _).mp ax)
    obtain ⟨ey,cy⟩ := (hr _ _).mp ((en _ _).mp by')
    have sxz := size (x := x) (y := z) (cx.trans cz.symm)
      ⟨a,mem_inter.mpr ⟨(hn _ _).mpr ex.symm,(hn _ _).mpr az.symm⟩⟩
    have szy := size (x := z) (y := y) (by rw [cz,cy,c])
      ⟨b,mem_inter.mpr ⟨(hn _ _).mpr bz.symm,(hn _ _).mpr ey.symm⟩⟩
    exact size (by rw [cx,cy,c]) (merge sxz szy)
  have anchor (x : V) : r+1 ≤ (N x ∩ N (f (color x))).card := by
    have p := sc (f 0) x
    induction p with
    | refl => rw [cf,inter_self,dn]; omega
    | @tail a b _ e ih =>
      have cb := ((hr _ _).mp ((en _ _).mp e)).2
      rw [cb]
      exact follow a _ (cf _).symm ih e (ef _)
  intro x y c
  have hy := anchor y
  rw [← c,inter_comm] at hy
  exact size c (merge (anchor x) hy)

/- Between consecutive colors the number of arcs counted from either
side is the size of the color class times r. Within a color class,
counting common neighbors with a fixed vertex gives m(r+1) ≤ 2r². -/
set_option maxHeartbeats 1500000 in
private theorem class_size
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (hl : ∀ a b, b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1)
    (hr : ∀ a b, b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1)
    (hn : ∀ a b, b ∈ N a ↔ G.Adj a b)
    (dn : ∀ x, (N x).card = 2*r)
    (dr : ∀ x, (R x).card = r) (dl : ∀ x, (L x).card = r) (pos : 2 ≤ r)
    (f : Fin 5 → V) (cf : ∀ i, color (f i) = i)
    (share : ∀ x y, color x = color y → r+1 ≤ (N x ∩ N y).card) :
    ∃ m : ℕ, 0 < m ∧ m+2 ≤ 2*r ∧
      ∀ i : Fin 5, (univ.filter fun x => color x = i).card = m := by
  let S (i : Fin 5) := univ.filter fun x => color x = i
  have ms (i : Fin 5) (x : V) : x ∈ S i ↔ color x = i := by simp [S]
  have d (a b : V) : b ∈ R a ↔ a ∈ L b := by
    rw [hr,hl,adj_comm]
  have eq (i : Fin 5) : (S i).card = (S (i+1)).card := by
    have ct := count_between d (S i) (S (i+1))
    have a (x : V) (hx : x ∈ S i) : (R x ∩ S (i+1)).card = r := by
      have sub : R x ⊆ S (i+1) := fun _ h =>
        (ms _ _).mpr (((hr _ _).mp h).2.trans (congrArg (· + 1) ((ms _ _).mp hx)))
      rw [inter_eq_left.mpr sub,dr]
    have b (y : V) (hy : y ∈ S (i+1)) : (L y ∩ S i).card = r := by
      have sub : L y ⊆ S i := fun z h =>
        (ms _ _).mpr (add_right_cancel (((hl _ _).mp h).2.symm.trans ((ms _ _).mp hy)))
      rw [inter_eq_left.mpr sub,dl]
    rw [sum_congr rfl a,sum_congr rfl b,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at ct
    exact Nat.eq_of_mul_eq_mul_right (by omega) ct
  have const (i : Fin 5) : (S i).card = (S 0).card := by
    have h₁ : (S 0).card = (S 1).card := eq 0
    have h₂ : (S 1).card = (S 2).card := eq 1
    have h₃ : (S 2).card = (S 3).card := eq 2
    have h₄ : (S 3).card = (S 4).card := eq 3
    fin_cases i <;> simp [← h₁,← h₂,← h₃,← h₄]
  refine ⟨(S 0).card,card_pos.mpr ⟨f 0,(ms _ _).mpr (cf _)⟩,?_,const⟩
  have symm (a b : V) : b ∈ N a ↔ a ∈ N b := by rw [hn,hn,adj_comm]
  have ct := count_between symm (S 0) (N (f 0))
  have side (y : V) (hy : y ∈ N (f 0)) : (N y ∩ S 0).card = r := by
    have c := hc _ _ ((hn _ _).mp hy)
    rw [cf] at c
    rcases c with c|c
    · have eql : N y ∩ S 0 = L y := by
        ext a
        rw [mem_inter,ms,hn,hl,c]
        constructor
        · rintro ⟨h,e⟩
          exact ⟨h,by rw [e]⟩
        rintro ⟨h,e⟩
        exact ⟨h,(add_right_cancel e).symm⟩
      rw [eql,dl]
    · have eqr : N y ∩ S 0 = R y := by
        ext a
        rw [mem_inter,ms,hn,hr,← c]
      rw [eqr,dr]
  rw [sum_congr rfl side,sum_const,smul_eq_mul,dn] at ct
  have lower : ∑ _ ∈ S 0, (r+1) ≤ ∑ a ∈ S 0, (N a ∩ N (f 0)).card :=
    sum_le_sum fun x hx => share x _ (((ms _ _).mp hx).trans (cf 0).symm)
  rw [ct,sum_const,smul_eq_mul] at lower
  by_contra fail
  have h : 2*r-1 ≤ (S 0).card := by omega
  have mul := Nat.mul_le_mul_right (r+1) h
  have sub : 2*r-1+1=2*r := by omega
  nlinarith [congrArg (fun a => a*(r+1)) sub]

set_option maxHeartbeats 1600000 in
private theorem balanced_pentagon [DecidableRel G.Adj]
    (hg : G.Connected) (hk : 6 ≤ k)
    (hdg : ∀ a, k ≤ (G.neighborFinset a).card)
    (ht : largestInducedTreeSize G ≤ k+2)
    (hc : ∀ a b, G.Adj a b → color b = color a + 1 ∨ color a = color b + 1)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    ∃ m : ℕ, 0 < m ∧ (∀ i : Fin 5, (univ.filter fun x => color x = i).card = m) ∧
      ∀ a, m+2 ≤ 2*(univ.filter fun b => G.Adj a b ∧ color b = color a + 1).card ∧
        m+2 ≤ 2*(univ.filter fun b => G.Adj a b ∧ color a = color b + 1).card := by
  classical
  let R (a : V) := univ.filter fun b => G.Adj a b ∧ color b = color a + 1
  let L (a : V) := univ.filter fun b => G.Adj a b ∧ color a = color b + 1
  let E (a b : V) := b ∈ R a
  have he (a b : V) : E a b ↔ b ∈ R a := Iff.rfl
  have hf (a b : V) : E b a ↔ b ∈ L a := by simp [E,R,L,adj_comm]
  have hr (a b : V) : b ∈ R a ↔ G.Adj a b ∧ color b = color a + 1 := by simp [R]
  have hl (a b : V) : b ∈ L a ↔ G.Adj a b ∧ color a = color b + 1 := by simp [L]
  have hn (a b : V) : b ∈ G.neighborFinset a ↔ G.Adj a b := G.mem_neighborFinset a b
  have dn (a : V) : (G.neighborFinset a).card = (L a).card + (R a).card := by
    have part : G.neighborFinset a = L a ∪ R a := by
      ext b
      rw [hn,mem_union,hl,hr]
      have := hc a b
      tauto
    have ds : Disjoint (L a) (R a) := by
      refine disjoint_left.mpr fun b u v => ?_
      have := ((hl _ _).mp u).2
      have := ((hr _ _).mp v).2
      omega
    rw [part,card_union_of_disjoint ds]
  have hd (a : V) : k ≤ (L a).card + (R a).card := (hdg a).trans_eq (dn a)
  obtain ⟨f,cf,ef⟩ := oriented_pentagon hc (fun a b => (he a b).trans (hr _ _)) h5
  have sc := strong hg ht hc hl hr he hf hd f ef
  have flip : ∀ i j : Fin 5, -i = -j+1 ↔ j=i+1 := by decide
  have hc' (a b : V) (e : G.Adj a b) :
      -color b = -color a+1 ∨ -color a = -color b+1 := by
    rw [flip,flip]
    exact (hc _ _ e).symm
  have hl' (a b : V) : b ∈ R a ↔ G.Adj a b ∧ -color a = -color b+1 := by rw [flip,hr]
  have hr' (a b : V) : b ∈ L a ↔ G.Adj a b ∧ -color b = -color a+1 := by rw [flip,hl]
  have hd' (a : V) : k ≤ (R a).card + (L a).card := by rw [add_comm]; exact hd a
  have fwd := component_counts ht hc hl hr he hd
  have rev := component_counts (color := fun x => -color x) (E := Function.swap E)
    ht hc' hl' hr' hf hd'
  let r := (R (f 0)).card
  have dr (a : V) : (R a).card = r := by
    simpa only [sdiff_empty] using
      fwd ∅ (by simp) a (f 0) (sc _ _) (sc _ _) (by simp)
  have dl (a : V) : (L a).card = r := by
    have mem (x : V) : x ∈ (univ : Finset V) ↔ ReflTransGen E a x ∧ ReflTransGen E x a :=
      iff_of_true (mem_univ x) ⟨sc _ _,sc _ _⟩
    have bal := internal_balance he hf fwd rev mem
    rw [inter_univ, inter_univ,dr] at bal
    exact bal.symm
  have tot (a : V) : (G.neighborFinset a).card = 2*r := by rw [dn,dl,dr,two_mul]
  have le : k ≤ 2*r := (hdg _).trans_eq (tot (f 0))
  have big := all_share hn hr tot dr he sc (by omega) f cf ef
    (fun h => shared hc hn tot (ht.trans (by omega)) h)
  obtain ⟨m,pm,sz,eq⟩ := class_size hc hl hr hn tot dr dl (by omega) f cf big
  refine ⟨m,pm,eq,?_⟩
  intro a
  change m+2 ≤ 2*(R a).card ∧ m+2 ≤ 2*(L a).card
  rw [dr,dl]
  exact ⟨sz,sz⟩

end

/-- Dense interfaces suffice. Match along four sides, then link the
resulting paths using a directed Hamiltonian path on m vertices. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Fin 5) (m : ℕ), 0 < m →
    (∀ i : Fin 5, (univ.filter fun x => color x = i).card = m) →
    (∀ a, m+2 ≤ 2*(univ.filter fun b => G.Adj a b ∧ color b = color a + 1).card ∧
      m+2 ≤ 2*(univ.filter fun b => G.Adj a b ∧ color a = color b + 1).card) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The residual case forbids every homomorphism to the five-cycle. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 6 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 → G.girth = 4 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    (¬ ∃ c : V → Fin 5, ∀ a b, G.Adj a b → c b = c a + 1 ∨ c a = c b + 1) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  intro dense other V _ _ G hg hgc hk hα ht hs hb htri hgirth h5
  by_cases h : ∃ c : V → Fin 5, ∀ a b, G.Adj a b → c b = c a + 1 ∨ c a = c b + 1
  · obtain ⟨c,hc⟩ := h
    obtain ⟨m,pm,eq,deg⟩ := balanced_pentagon hg hk
      (connectivity_le_neighbor_card (G := G)) (by omega) hc h5
    exact dense G c m pm eq deg
  exact other G hg hgc hk hα ht hs hb htri hgirth h5 h

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1
