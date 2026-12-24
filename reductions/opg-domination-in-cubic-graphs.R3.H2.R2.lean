import OMAReductions.R_opg_domination_in_cubic_graphs_R3

-- Reduction opg-domination-in-cubic-graphs.R3.H2.R2 of step opg-domination-in-cubic-graphs.R3.H2
-- Credit: @minimumnz

namespace OMA.R_opg_domination_in_cubic_graphs_R3_H2_R2

/- Pick a minimum dominating set D with as many nonisolated members as possible.
   p x is the set of private neighbours of x outside D. Each is nonempty.
   P is their union, W the union of singleton classes, S the shared neighbours.
   Each edge on W forces a particular 4- or 5-cycle by a two-vertex exchange.
   Counting the edges incident to W gives, with a twice the edge count inside W,
      14 |D| + 5 |S| ≤ 6 |V| + a,   a ≤ 3 |S| + |B|,
   where B consists of the vertices with exactly two neighbours in D.

   The remaining tasks only ask to save one vertex, by replacing a subset
   of D. They distinguish independent W from W with the short cycles. -/
open Finset SimpleGraph OMA.S_opg_domination_in_cubic_graphs Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → ¬ G.Colorable 2 →
    ∀ D : Finset V, IsDominating G D → Fintype.card V + 3 ≤ 3 * D.card →
    let p := fun x => univ.filter fun u =>
      u ∉ D ∧ G.Adj u x ∧ ∀ v ∈ D, G.Adj u v → v = x
    let P := D.biUnion p
    let W := (D.filter fun x => (p x).card = 1).biUnion p
    let S := Dᶜ \ P
    (∀ x ∈ D, (p x).Nonempty) → 2 * D.card ≤ W.card + P.card →
    (∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v) →
    14 * D.card + 5 * S.card ≤ 6 * Fintype.card V →
    ∃ A ⊆ D, ∃ T ⊆ Dᶜ, T.card < A.card ∧ IsDominating G ((D \ A) ∪ T)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → ¬ G.Colorable 2 →
    ∀ D : Finset V, IsDominating G D → Fintype.card V + 3 ≤ 3 * D.card →
    let p := fun x => univ.filter fun u =>
      u ∉ D ∧ G.Adj u x ∧ ∀ v ∈ D, G.Adj u v → v = x
    let P := D.biUnion p
    let W := (D.filter fun x => (p x).card = 1).biUnion p
    let S := Dᶜ \ P
    (∀ x ∈ D, (p x).Nonempty) → 2 * D.card ≤ W.card + P.card →
    let a := ∑ u ∈ W, (W.filter (G.Adj u)).card
    let B := S.filter fun w => (D.filter (G.Adj w)).card ≤ 2
    0 < a → 14 * D.card + 5 * S.card ≤ 6 * Fintype.card V + a →
    a ≤ 3 * S.card + B.card →
    (∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ u v, p x = {u} → p y = {v} → G.Adj u v →
      (G.Adj x y ∧ (∀ z ∈ D, G.Adj x z → z = y) ∧ (∀ z ∈ D, G.Adj y z → z = x)) ∨
      ∃ w ∉ D, G.Adj w x ∧ G.Adj w y ∧ ∀ z ∈ D, G.Adj w z → z = x ∨ z = y) →
    ∃ A ⊆ D, ∃ T ⊆ Dᶜ, T.card < A.card ∧ IsDominating G ((D \ A) ∪ T)

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma optimum :
    ∃ D : Finset V, IsDominating G D ∧
      (∀ E, IsDominating G E → D.card ≤ E.card) ∧
      (∀ E, IsDominating G E → E.card ≤ D.card →
        (D.filter fun v => ∃ w ∈ D, G.Adj v w).card ≥
        (E.filter fun v => ∃ w ∈ E, G.Adj v w).card) := by
  let L := univ.filter (IsDominating G)
  obtain ⟨D,hD,minD⟩ := exists_min_image L card ⟨univ,mem_filter.mpr
    ⟨mem_univ _,fun v => .inl (mem_univ v)⟩⟩
  let M := L.filter (fun S => S.card ≤ D.card)
  obtain ⟨S,hS,maxS⟩ := exists_max_image M
    (fun E => (E.filter fun v => ∃ w ∈ E, G.Adj v w).card)
    ⟨D,mem_filter.mpr ⟨hD,le_rfl⟩⟩
  obtain ⟨hs,le⟩ := mem_filter.mp hS
  exact ⟨S,(mem_filter.mp hs).2,
    fun E h => le.trans (minD E (mem_filter.mpr ⟨mem_univ E,h⟩)),
    fun E h he => maxS E (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ E,h⟩,he.trans le⟩)⟩

variable {D : Finset V} (dom : IsDominating G D)
  (minimum : ∀ E, IsDominating G E → D.card ≤ E.card)
  (best : ∀ E, IsDominating G E → E.card ≤ D.card →
    (D.filter fun v => ∃ w ∈ D, G.Adj v w).card ≥
    (E.filter fun v => ∃ w ∈ E, G.Adj v w).card)

include best in
lemma forbid (E : Finset V) (h : IsDominating G E) (sz : E.card ≤ D.card)
    (kept : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → x ∈ E)
    (gain : ∃ u ∈ E, u ∉ D ∧ ∃ v ∈ E, G.Adj u v) : False := by
  apply (not_lt_of_ge (best E h sz))
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨hd,y,hy,adj⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨kept x hd y hy adj,y,kept y hy x hd adj.symm,adj⟩
  · obtain ⟨u,hu,hud,adj⟩ := gain
    exact fun sub => hud (mem_filter.mp (sub (mem_filter.mpr ⟨hu,adj⟩))).1

include dom minimum best in
lemma private_exists (reg : G.IsRegularOfDegree 3) (x : V) (hx : x ∈ D) :
    ∃ u : V, u ∉ D ∧ G.Adj u x ∧ ∀ v ∈ D, G.Adj u v → v = x := by
  by_contra! no
  have outside (u) (hu : u ∉ D) : ∃ v ∈ D.erase x, G.Adj u v := by
    obtain ⟨v,hv,e⟩ := (dom u).resolve_left hu
    by_cases ex : v = x
    · obtain ⟨w,hw,a,ne⟩ := no u hu (ex ▸ e)
      exact ⟨w,mem_erase.mpr ⟨ne,hw⟩,a⟩
    · exact ⟨v,mem_erase.mpr ⟨ex,hv⟩,e⟩
  have iso (v) (hv : v ∈ D) : ¬G.Adj x v := by
    intro e
    have h : IsDominating G (D.erase x) := by
      intro u
      by_cases hu : u ∈ D
      · by_cases eu : u = x
        · subst u; exact .inr ⟨v,mem_erase.mpr ⟨e.ne.symm,hv⟩,e⟩
        · exact .inl (mem_erase.mpr ⟨eu,hu⟩)
      · exact .inr (outside u hu)
    exact (card_erase_lt_of_mem hx).not_ge (minimum _ h)
  obtain ⟨u,e⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [reg x]; decide)
  have hu : u ∉ D := fun h => iso u h e
  let E := insert u (D.erase x)
  have h : IsDominating G E := by
    intro v
    by_cases hv : v ∈ D
    · by_cases he : v = x
      · subst v; exact .inr ⟨u,mem_insert_self ..,e⟩
      · exact .inl (mem_insert_of_mem (mem_erase.mpr ⟨he,hv⟩))
    · obtain ⟨w,hw,a⟩ := outside v hv
      exact .inr ⟨w,mem_insert_of_mem hw,a⟩
  apply forbid G best E h
  · exact (card_insert_le ..).trans (card_erase_lt_of_mem hx)
  · intro a ha b hb eab
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun ex => iso b hb (ex ▸ eab),ha⟩)
  · obtain ⟨w,hw,a⟩ := outside u hu
    exact ⟨u,mem_insert_self ..,hu,w,mem_insert_of_mem hw,a⟩
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : Finset V} (dom : IsDominating G D)
  (minimum : ∀ E, IsDominating G E → D.card ≤ E.card)
  (best : ∀ E, IsDominating G E → E.card ≤ D.card →
    (D.filter fun v => ∃ w ∈ D, G.Adj v w).card ≥
    (E.filter fun v => ∃ w ∈ E, G.Adj v w).card)

include dom minimum best in
lemma short_cycle {x y u v : V} (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y)
    (hu : u ∉ D) (hv : v ∉ D) (eux : G.Adj u x) (evy : G.Adj v y)
    (ux : ∀ w ∉ D, G.Adj w x → (∀ z ∈ D, G.Adj w z → z = x) → w = u)
    (vy : ∀ w ∉ D, G.Adj w y → (∀ z ∈ D, G.Adj w z → z = y) → w = v)
    (a : G.Adj u v) :
    (G.Adj x y ∧ (∀ z ∈ D, G.Adj x z → z = y) ∧ (∀ z ∈ D, G.Adj y z → z = x)) ∨
    ∃ w ∉ D, G.Adj w x ∧ G.Adj w y ∧ ∀ z ∈ D, G.Adj w z → z = x ∨ z = y := by
  by_cases ex : ∃ w ∉ D, G.Adj w x ∧ G.Adj w y ∧ ∀ z ∈ D, G.Adj w z → z = x ∨ z = y
  · exact .inr ex
  left
  let T := (D.erase x).erase y
  have size : T.card + 2 ≤ D.card :=
    Nat.le_trans (Nat.succ_le_succ (card_erase_lt_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩)))
      (card_erase_lt_of_mem hx)
  have out (w) (hw : w ∉ D) (h : ¬∃ z ∈ T, G.Adj w z) : w = u ∨ w = v := by
    have few (z) (hz : z ∈ D) (e : G.Adj w z) : z = x ∨ z = y := by
      by_contra! he
      exact h ⟨z,mem_erase.mpr ⟨he.2,mem_erase.mpr ⟨he.1,hz⟩⟩,e⟩
    by_cases ax : G.Adj w x
    · have ay : ¬ G.Adj w y := fun f => ex ⟨w,hw,ax,f,few⟩
      exact .inl (ux w hw ax fun z hz e => (few z hz e).resolve_right fun eq => ay (eq ▸ e))
    · obtain ⟨z,hz,e⟩ := (dom w).resolve_left hw
      have ay : G.Adj w y := ((few z hz e).resolve_left fun eq => ax (eq ▸ e)) ▸ e
      exact .inr (vy w hw ay fun m hm em => (few m hm em).resolve_left fun eq => ax (eq ▸ em))
  have build (E : Finset V) (sub : T ⊆ E) (h : u ∈ E ∨ v ∈ E)
      (cx : ∃ z ∈ E, G.Adj x z) (cy : ∃ z ∈ E, G.Adj y z) : IsDominating G E := by
    intro w
    by_cases hd : w ∈ D
    · by_cases wx : w = x
      · subst w; exact .inr cx
      by_cases wy : w = y
      · subst w; exact .inr cy
      exact .inl (sub (mem_erase.mpr ⟨wy,mem_erase.mpr ⟨wx,hd⟩⟩))
    by_cases p : ∃ z ∈ T, G.Adj w z
    · obtain ⟨z,hz,e⟩ := p; exact .inr ⟨z,sub hz,e⟩
    rcases out w hd p with rfl|rfl <;> rcases h with h|h
    · exact .inl h
    · exact .inr ⟨_,h,a⟩
    · exact .inr ⟨_,h,a.symm⟩
    · exact .inl h
  have nx (z) (hz : z ∈ D) (e : G.Adj x z) : z = y := by
    by_contra he
    have ht : z ∈ T := mem_erase.mpr ⟨he,mem_erase.mpr ⟨e.ne.symm,hz⟩⟩
    have h := minimum _ (build (insert v T) (subset_insert ..) (.inr (mem_insert_self ..))
      ⟨z,mem_insert_of_mem ht,e⟩ ⟨v,mem_insert_self ..,evy.symm⟩)
    have := card_insert_le v T
    omega
  have ny (z) (hz : z ∈ D) (e : G.Adj y z) : z = x := by
    by_contra he
    have ht : z ∈ T := mem_erase.mpr ⟨e.ne.symm,mem_erase.mpr ⟨he,hz⟩⟩
    have h := minimum _ (build (insert u T) (subset_insert ..) (.inl (mem_insert_self ..))
      ⟨u,mem_insert_self ..,eux.symm⟩ ⟨z,mem_insert_of_mem ht,e⟩)
    have := card_insert_le u T
    omega
  refine ⟨?_,nx,ny⟩
  by_contra hxy
  let E := insert u (insert v T)
  have eu : u ∈ E := mem_insert_self ..
  have ev : v ∈ E := mem_insert_of_mem (mem_insert_self ..)
  have sub : T ⊆ E := (subset_insert v T).trans (subset_insert u _)
  apply forbid G best E (build E sub (.inl eu) ⟨u,eu,eux.symm⟩ ⟨v,ev,evy.symm⟩) _ _
    ⟨u,eu,hu,v,ev,a⟩
  · have := card_insert_le u (insert v T)
    have := card_insert_le v T
    unfold E
    omega
  · intro z hz w hw e
    apply sub
    have zx : z ≠ x := by
      rintro rfl
      exact hxy (nx w hw e ▸ e)
    have zy : z ≠ y := by
      rintro rfl
      exact hxy (ny w hw e ▸ e.symm)
    exact mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,hz⟩⟩
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma leaves {D : Finset V} (p : V → Finset V)
    (hp : ∀ x ∈ D, ∀ u, u ∈ p x ↔
      u ∉ D ∧ G.Adj u x ∧ ∀ v ∈ D, G.Adj u v → v = x)
    (ne : ∀ x ∈ D, (p x).Nonempty) :
    let P := D.biUnion p
    let W := (D.filter fun x => (p x).card = 1).biUnion p
    W ⊆ P ∧ P ⊆ Dᶜ ∧ 2*D.card ≤ W.card + P.card := by
  let I := D.filter fun x => (p x).card = 1
  have dj : (D : Set V).PairwiseDisjoint p := by
    intro x hx y hy h
    rw [Function.onFun,Finset.disjoint_left]
    intro u hu hv
    exact h (((hp y hy u).mp hv).2.2 x hx ((hp x hx u).mp hu).2.1)
  refine ⟨?_,?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,e⟩
  · intro v hv
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp hv
    exact mem_compl.mpr ((hp x hx v).mp e).1
  · have dj' : (I : Set V).PairwiseDisjoint p :=
      fun _ hx _ hy => dj (mem_filter.mp hx).1 (mem_filter.mp hy).1
    have h : (I.biUnion p).card = I.card := by
      rw [card_biUnion dj',card_eq_sum_ones I]
      exact sum_congr rfl fun x hx => (mem_filter.mp hx).2
    change 2*D.card ≤ (I.biUnion p).card + (D.biUnion p).card
    rw [h,card_biUnion dj]
    have count := Finset.sum_le_sum (s:=D)
      (f:=fun _ => 2) (g:=fun x => (if (p x).card = 1 then 1 else 0) + (p x).card)
      (fun x hx => by have := card_pos.mpr (ne x hx);split <;> omega)
    rw [sum_add_distrib,sum_boole,sum_const_nat (m:=2) (by intros;rfl)] at count
    simpa [I,mul_comm] using count

lemma incidence {D P W : Finset V} (reg : G.IsRegularOfDegree 3)
    (dom : IsDominating G D) (wp : W ⊆ P) (pd : P ⊆ Dᶜ)
    (priv : ∀ u ∈ Dᶜ, u ∈ P ↔ ∃ x ∈ D, G.Adj u x ∧ ∀ v ∈ D, G.Adj u v → v = x) :
    4*W.card ≤ (∑ u ∈ W, (W.filter (G.Adj u)).card) + P.card + Dᶜ.card := by
  have ext (u) (hu : u ∈ Dᶜ) :
      (Dᶜ.filter (G.Adj u)).card = 1 + (if u ∈ P then 1 else 0) ∨
      ((Dᶜ.filter (G.Adj u)).card = 0 ∧ u ∉ P) := by
    have part : (D.filter (G.Adj u)).card + (Dᶜ.filter (G.Adj u)).card = 3 := by
      have eq : D.filter (G.Adj u) ∪ Dᶜ.filter (G.Adj u) = G.neighborFinset u := by
        ext x
        simp only [mem_union,mem_filter,mem_compl,mem_neighborFinset]
        tauto
      have dis : Disjoint (D.filter (G.Adj u)) (Dᶜ.filter (G.Adj u)) :=
        disjoint_left.mpr fun x hx hy => mem_compl.mp (mem_filter.mp hy).1 (mem_filter.mp hx).1
      rw [← card_union_of_disjoint dis,eq,G.card_neighborFinset_eq_degree,reg u]
    obtain ⟨x,hx,e⟩ := (dom u).resolve_left (mem_compl.mp hu)
    have pos := card_pos.mpr (show (D.filter (G.Adj u)).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,e⟩⟩)
    have single : (D.filter (G.Adj u)).card = 1 ↔ u ∈ P := by
      rw [priv u hu,card_eq_one]
      constructor
      · rintro ⟨v,hv⟩
        have h : v ∈ D.filter (G.Adj u) := hv.symm ▸ mem_singleton_self v
        exact ⟨v,(mem_filter.mp h).1,(mem_filter.mp h).2,
          fun z hz ez => mem_singleton.mp (hv ▸ mem_filter.mpr ⟨hz,ez⟩)⟩
      · rintro ⟨v,hv,ev,unit⟩
        exact ⟨v,Finset.ext fun z => by
          rw [mem_filter,mem_singleton]
          exact ⟨fun h => unit z h.1 h.2,fun h => h.symm ▸ And.intro hv ev⟩⟩
    split
    · rename_i hp; have := single.mpr hp; omega
    · rename_i hp; have := mt single.mp hp; by_cases h : (Dᶜ.filter (G.Adj u)).card = 0
      · exact .inr ⟨h,hp⟩
      · left;omega
  let d (v) := (W.filter (G.Adj v)).card
  have total : ∑ v ∈ Dᶜ, d v = W.card*2 := by
    have eq (v) : d v = (bipartiteBelow G.Adj W v).card := by
      unfold d bipartiteBelow
      congr 1
      exact filter_congr fun x _ => ⟨Adj.symm,Adj.symm⟩
    simp_rw [eq]
    rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    refine sum_const_nat ?_
    intro u hu
    change (Dᶜ.filter (G.Adj u)).card = 2
    simpa [wp hu] using ext u (pd (wp hu))
  have cf (U : Finset V) (hU : U ⊆ Dᶜ) : (Dᶜ.filter (· ∈ U)) = U :=
    Finset.ext fun _ => by rw [mem_filter];exact ⟨And.right,fun h => ⟨hU h,h⟩⟩
  have point (u) (hu : u ∈ Dᶜ) : d u + (if u ∈ W then 2 else 0) ≤
      (if u ∈ W then d u else 0) + (if u ∈ P then 1 else 0) + 1 := by
    by_cases hw : u ∈ W
    · simp [hw,wp hw,add_assoc]
    · have hle : d u ≤ (Dᶜ.filter (G.Adj u)).card :=
        card_le_card (filter_subset_filter _ (fun _ h => pd (wp h)))
      have he := ext u hu
      simp only [hw,↓reduceIte]
      split_ifs at * <;> omega
  have h := sum_le_sum point
  simp only [sum_add_distrib,← sum_filter,cf W (fun _ h => pd (wp h)),cf P pd,
    sum_const,nsmul_eq_mul,mul_one,total] at h
  norm_cast at h
  change 4*W.card ≤ (∑ u ∈ W, d u) + P.card + Dᶜ.card
  omega
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : Finset V} (reg : G.IsRegularOfDegree 3)
    (p : V → Finset V)
    (hp : ∀ x ∈ D, ∀ u, u ∈ p x ↔
      u ∉ D ∧ G.Adj u x ∧ ∀ v ∈ D, G.Adj u v → v = x)
    (cycle : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ u v, p x = {u} → p y = {v} → G.Adj u v →
      (G.Adj x y ∧ (∀ z ∈ D, G.Adj x z → z = y) ∧ (∀ z ∈ D, G.Adj y z → z = x)) ∨
      ∃ w ∉ D, G.Adj w x ∧ G.Adj w y ∧ ∀ z ∈ D, G.Adj w z → z = x ∨ z = y)
include reg hp cycle

lemma charge {x u : V} (hx : x ∈ D) (hu : p x = {u}) :
    let W := (D.filter fun a => (p a).card = 1).biUnion p
    let S := Dᶜ \ D.biUnion p
    let B := S.filter fun w => (D.filter (G.Adj w)).card ≤ 2
    (W.filter (G.Adj u)).card ≤ (S.filter (G.Adj x)).card + (B.filter (G.Adj x)).card := by
  intro W S B
  obtain ⟨out,e,_⟩ := (hp x hx u).mp (hu.symm ▸ mem_singleton_self u)
  let F := W.filter (G.Adj u)
  have two : F.card ≤ 2 := by
    have sub : insert x F ⊆ G.neighborFinset u := by
      intro y hy
      rw [mem_neighborFinset]
      rcases mem_insert.mp hy with rfl|h
      · exact e
      · exact (mem_filter.mp h).2
    have no : x ∉ F := by
      intro h
      obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp (mem_filter.mp h).1
      exact ((hp y (mem_filter.mp hy).1 x).mp hxy).1 hx
    have := card_le_card sub
    rw [card_insert_of_notMem no,card_neighborFinset_eq_degree,reg u] at this
    omega
  have shared (z) (hz : z ∉ D) (adj : G.Adj x z) (ne : z ≠ u) : z ∈ S := by
    refine mem_sdiff.mpr ⟨mem_compl.mpr hz,?_⟩
    intro h
    obtain ⟨t,ht,hz'⟩ := mem_biUnion.mp h
    have hxt := ((hp t ht z).mp hz').2.2 x hx adj.symm
    rw [← hxt,hu] at hz'
    exact ne (mem_singleton.mp hz')
  have pay (v) (hv : v ∈ F) :
      (B.filter (G.Adj x)).Nonempty ∨
      ((S.filter (G.Adj x)).Nonempty ∧
        ∃ y ∈ D, G.Adj x y ∧ p y = {v} ∧ ∀ z ∈ D, G.Adj x z → z = y) := by
    obtain ⟨mw,a⟩ := mem_filter.mp hv
    obtain ⟨y,hy,hvy⟩ := mem_biUnion.mp mw
    obtain ⟨dy,cy⟩ := mem_filter.mp hy
    have py : p y = {v} := (card_eq_one.mp cy).elim fun z ez => by
      rw [ez] at hvy
      rw [ez,mem_singleton.mp hvy]
    have ne : x ≠ y := by
      rintro rfl
      rw [hu] at hvy
      exact a.ne (mem_singleton.mp hvy).symm
    rcases cycle x hx y dy ne u v hu py a with ⟨xy,onlyx,_⟩ | ⟨z,hz,ex,ey,few⟩
    · right
      refine ⟨?_,y,dy,xy,py,onlyx⟩
      have ns : ¬G.neighborFinset x ⊆ ({u,y} : Finset V) := by
        intro h
        have := card_le_card h
        have := card_insert_le u ({y} : Finset V)
        rw [card_neighborFinset_eq_degree,reg x] at *
        simp only [card_singleton] at *
        omega
      obtain ⟨z,hz,avoid⟩ := not_subset.mp ns
      simp only [mem_insert,mem_singleton,not_or] at avoid
      have ez := (G.mem_neighborFinset x z).mp hz
      exact ⟨z,mem_filter.mpr ⟨shared z (fun h => avoid.2 (onlyx z h ez)) ez avoid.1,ez⟩⟩
    · left
      have hzu : z ≠ u := by
        rintro rfl
        exact ne (((hp x hx z).mp (hu.symm ▸ mem_singleton_self z)).2.2 y dy ey).symm
      have hle : D.filter (G.Adj z) ⊆ ({x,y} : Finset V) := by
        intro t ht
        obtain ⟨ht,et⟩ := mem_filter.mp ht
        simpa using few t ht et
      exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨shared z hz ex.symm hzu,
        (card_le_card hle).trans_eq (card_pair ne)⟩,ex.symm⟩⟩
  change F.card ≤ _
  by_cases cost : (B.filter (G.Adj x)).Nonempty
  · have h₁ := card_pos.mpr cost
    have h₂ := card_le_card (filter_subset_filter (G.Adj x) (filter_subset
      (fun w => (D.filter (G.Adj w)).card ≤ 2) S))
    change (B.filter (G.Adj x)).card ≤ _ at h₂
    omega
  have hle : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨_,y,dy,xy,py,one⟩ := (pay v hv).resolve_left cost
    obtain ⟨_,z,dz,xz,pz,_⟩ := (pay w hw).resolve_left cost
    rw [one z dz xz,py] at pz
    simpa using pz
  by_cases h : F.Nonempty
  · obtain ⟨v,hv⟩ := h
    have := card_pos.mpr ((pay v hv).resolve_left cost).1
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma count_across (A B : Finset V) :
    ∑ u ∈ A, (B.filter (G.Adj u)).card = ∑ v ∈ B, (A.filter (G.Adj v)).card := by
  refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s:=A) (t:=B)).trans ?_
  apply sum_congr rfl
  intro b _
  unfold bipartiteBelow
  congr 1
  exact filter_congr fun x _ => ⟨Adj.symm,Adj.symm⟩

variable {D : Finset V} (reg : G.IsRegularOfDegree 3)
    (p : V → Finset V)
    (hp : ∀ x ∈ D, ∀ u, u ∈ p x ↔
      u ∉ D ∧ G.Adj u x ∧ ∀ v ∈ D, G.Adj u v → v = x)
    (cycle : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ u v, p x = {u} → p y = {v} → G.Adj u v →
      (G.Adj x y ∧ (∀ z ∈ D, G.Adj x z → z = y) ∧ (∀ z ∈ D, G.Adj y z → z = x)) ∨
      ∃ w ∉ D, G.Adj w x ∧ G.Adj w y ∧ ∀ z ∈ D, G.Adj w z → z = x ∨ z = y)
include reg hp cycle

lemma charge_total :
    let W := (D.filter fun a => (p a).card = 1).biUnion p
    let S := Dᶜ \ D.biUnion p
    let B := S.filter fun w => (D.filter (G.Adj w)).card ≤ 2
    (∑ u ∈ W, (W.filter (G.Adj u)).card) ≤ 3*S.card+B.card := by
  intro W S B
  let I := D.filter fun x => (p x).card = 1
  have dj : (I : Set V).PairwiseDisjoint p := by
    intro x hx y hy h
    rw [Function.onFun,Finset.disjoint_left]
    intro u hu hv
    have xd := (mem_filter.mp hx).1
    have yd := (mem_filter.mp hy).1
    exact h (((hp y yd u).mp hv).2.2 x xd ((hp x xd u).mp hu).2.1)
  have point (u) (hu : u ∈ S) :
      (D.filter (G.Adj u)).card + (if u ∈ B then (D.filter (G.Adj u)).card else 0)
        ≤ 3 + if u ∈ B then 1 else 0 := by
    have h : D.filter (G.Adj u) ⊆ G.neighborFinset u :=
      fun v hv => (G.mem_neighborFinset u v).mpr (mem_filter.mp hv).2
    have h3 := card_le_card h
    rw [card_neighborFinset_eq_degree,reg u] at h3
    by_cases h : u ∈ B
    · have h2 := (mem_filter.mp h).2
      simp only [h,↓reduceIte]
      omega
    · simpa [h]
  have filt : S.filter (· ∈ B) = B :=
    Finset.ext fun u => by rw [mem_filter];exact ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  calc
    _ = ∑ x ∈ I, ∑ u ∈ p x, (W.filter (G.Adj u)).card := sum_biUnion dj
    _ ≤ ∑ x ∈ I, ((S.filter (G.Adj x)).card + (B.filter (G.Adj x)).card) := by
      refine sum_le_sum ?_
      intro x hx
      obtain ⟨xd,h⟩ := mem_filter.mp hx
      obtain ⟨u,e⟩ := card_eq_one.mp h
      rw [e,sum_singleton]
      exact charge G reg p hp cycle xd e
    _ ≤ ∑ x ∈ D, ((S.filter (G.Adj x)).card + (B.filter (G.Adj x)).card) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = ∑ u ∈ S, ((D.filter (G.Adj u)).card +
        if u ∈ B then (D.filter (G.Adj u)).card else 0) := by
      rw [sum_add_distrib,sum_add_distrib,count_across G D S,count_across G D B,
        ← sum_filter,filt]
    _ ≤ ∑ u ∈ S, (3 + if u ∈ B then 1 else 0) := sum_le_sum point
    _ = _ := by rw [sum_add_distrib,← sum_filter,filt];simp [mul_comm]
end
theorem main : H1 → H2 → OMA.R_opg_domination_in_cubic_graphs_R3.H2 := by
  intro h₁ h₂ V _ _ G _ reg conn six odd
  obtain ⟨D,dom,minimum,best⟩ := optimum G
  by_cases ok : D.card ≤ (Fintype.card V + 2) / 3
  · exact ⟨D,dom,ok⟩
  have large : Fintype.card V + 3 ≤ 3 * D.card := by omega
  let p := fun x => univ.filter fun u =>
    u ∉ D ∧ G.Adj u x ∧ ∀ v ∈ D, G.Adj u v → v = x
  let P := D.biUnion p
  let W := (D.filter fun x => (p x).card = 1).biUnion p
  let S := Dᶜ \ P
  let a := ∑ u ∈ W, (W.filter (G.Adj u)).card
  have hp (x) (_ : x ∈ D) (u) : u ∈ p x ↔
      u ∉ D ∧ G.Adj u x ∧ ∀ v ∈ D, G.Adj u v → v = x := by simp only [p,mem_filter,mem_univ,true_and]
  have ne (x) (hx : x ∈ D) : (p x).Nonempty := by
    obtain ⟨u,hu⟩ := private_exists G dom minimum best reg x hx
    exact ⟨u,(hp x hx u).mpr hu⟩
  obtain ⟨wp,pd,size⟩ := leaves G p hp ne
  have priv (u) (hu : u ∈ Dᶜ) : u ∈ P ↔ ∃ x ∈ D, G.Adj u x ∧ ∀ v ∈ D, G.Adj u v → v = x := by
    rw [show P = D.biUnion p from rfl,mem_biUnion]
    exact exists_congr fun x => and_congr_right fun hx =>
      (hp x hx u).trans (and_iff_right (mem_compl.mp hu))
  have cost : 4*W.card ≤ a + P.card + Dᶜ.card := incidence G reg dom wp pd priv
  have bound : 14 * D.card + 5 * S.card ≤ 6 * Fintype.card V + a := by
    have hs : S.card = Dᶜ.card - P.card := card_sdiff_of_subset pd
    have pl : P.card ≤ Dᶜ.card := card_le_card pd
    have hd := card_le_univ D
    have hc := card_compl D
    change 2*D.card ≤ W.card + P.card at size
    omega
  have save : ∃ A ⊆ D, ∃ T ⊆ Dᶜ, T.card < A.card ∧ IsDominating G ((D \ A) ∪ T) := by
    by_cases zero : a = 0
    · apply h₁ V G reg conn six odd D dom large ne size
      · intro u hu v hv e
        have h := single_le_sum (f:=fun w => (W.filter (G.Adj w)).card)
          (fun i _ => Nat.zero_le _) hu
        have pos : 0 < (W.filter (G.Adj u)).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩
        exact (not_lt_of_ge (h.trans_eq zero)) pos
      · exact by simpa [zero] using bound
    have cycle : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ u v, p x = {u} → p y = {v} → G.Adj u v →
      (G.Adj x y ∧ (∀ z ∈ D, G.Adj x z → z = y) ∧ (∀ z ∈ D, G.Adj y z → z = x)) ∨
      ∃ w ∉ D, G.Adj w x ∧ G.Adj w y ∧ ∀ z ∈ D, G.Adj w z → z = x ∨ z = y := by
      intro x hx y hy neq u v eu ev adj
      obtain ⟨ou,ex,_⟩ := (hp x hx u).mp (eu.symm ▸ mem_singleton_self u)
      obtain ⟨ov,ey,_⟩ := (hp y hy v).mp (ev.symm ▸ mem_singleton_self v)
      refine short_cycle G dom minimum best hx hy neq ou ov ex ey ?_ ?_ adj
      · intro w ow ew uniq
        have h := (hp x hx w).mpr ⟨ow,ew,uniq⟩
        simpa [eu] using h
      · intro w ow ew uniq
        have h := (hp y hy w).mpr ⟨ow,ew,uniq⟩
        simpa [ev] using h
    exact h₂ V G reg conn six odd D dom large ne size (Nat.pos_of_ne_zero zero) bound
      (charge_total G reg p hp cycle) cycle
  obtain ⟨A,ha,T,_,lt,h⟩ := save
  have := (minimum _ h).trans (card_union_le _ _)
  rw [card_sdiff_of_subset ha] at this
  have := card_le_card ha
  omega
end OMA.R_opg_domination_in_cubic_graphs_R3_H2_R2
