import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2
import Mathlib.Combinatorics.Hall.Finite

/-! Split every specified bare path on twelve vertices into four consecutive triples.
Remove the middle of each triple. The remaining vertices of each tree may be embedded first.
Within a fixed edge allocation the missing vertices can be restored exactly when the unions
of their available common-neighbor sets obey Hall's inequalities. At an unused host vertex of
degree at most three, two holes with disjoint pairs of roots cannot compete for the same image.
This lets the global construction check each hole separately, postponing eight edges per path. -/

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H3_R1
open Finset SimpleGraph
open scoped Classical

/-- Exact extension criterion for a partial embedding with an independent set of missing vertices. -/
def H1 : Prop :=
  ∀ {k n : ℕ} (F : SimpleGraph (Fin k)) (B : SimpleGraph (Fin n)) (U : Finset (Fin k))
    (e : Fin k → Fin n), (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) →
    Set.InjOn e {x | x ∉ U} →
    (∀ x ∉ U, ∀ y ∉ U, F.Adj x y → B.Adj (e x) (e y)) →
    let C (v : U) := univ.filter fun z => (∀ a ∉ U, z ≠ e a) ∧ ∀ a, F.Adj v a → B.Adj z (e a)
    (∀ J : Finset U, J.card ≤ (J.biUnion C).card) ↔
      ∃ f : Fin k → Fin n, Function.Injective f ∧ (∀ a ∉ U, f a = e a) ∧ F.map f ≤ B

/-- Allocate host edges and embed the forests left after deleting four centers per bare path.
Each missing center needs just one free common neighbor. Unused host vertices may have
degree at most three inside that tree’s allocated graph. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (R : SimpleGraph (Fin n)) (I : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    I ⊆ Icc ((n+3)/4) (n/2) → n/20 ≤ I.card → (∑ k ∈ I, (k-1)) = R.edgeFinset.card →
    (∀ v, Even (R.degree v)) → let p : ℝ := R.edgeFinset.card / (n.choose 2 : ℝ)
    1/40 ≤ p → p ≤ 1/10 → (∀ v, |(R.degree v : ℝ)-p*n| ≤ δ*n) →
    (∀ u v, u ≠ v → |((univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card : ℝ)-p^2*n| ≤ δ*n) →
    (∀ k : I, (T k).IsTree ∧ (T k).maxDegree ≤ d ∧
      (univ.filter (fun v => (T k).degree v = 1)).card < k.val/52) →
    ∀ g : (k : I) → Fin (n/100) × Fin 12 → Fin k,
    (∀ k, Function.Injective (g k) ∧ (∀ i (j : Fin 11), (T k).Adj (g k (i,j.castSucc)) (g k (i,j.succ))) ∧
       ∀ i j, (T k).degree (g k (i,j)) = 2) →
    let U (k : I) := univ.image (fun a : Fin (n/100) × Fin 4 => g k (a.1,⟨3*a.2.val+1,by omega⟩))
    ∃ B : I → SimpleGraph (Fin n), (∀ k, B k ≤ R) ∧
      (∀ k l : I, k.val < l.val → Disjoint (B k).edgeSet (B l).edgeSet) ∧
      ∀ k : I, ∃ e : Fin k → Fin n, Set.InjOn e {x | x ∉ U k} ∧
        (∀ x ∉ U k, ∀ y ∉ U k, (T k).Adj x y → (B k).Adj (e x) (e y)) ∧
        (∀ z, (∀ a ∉ U k, z ≠ e a) → (B k).degree z ≤ 3) ∧
        ∀ v ∈ U k, ∃ z, (∀ a ∉ U k, z ≠ e a) ∧ ∀ a, (T k).Adj v a → (B k).Adj z (e a)

/-- The centers of disjoint triples have exactly their two displayed neighbors. Their neighbor
sets are disjoint as well, a useful property when reserving new images for the centers. -/
theorem triple_centers {k : ℕ} {A : Type*} [Fintype A] (G : SimpleGraph (Fin k))
    (w : A × Fin 3 → Fin k) (inj : Function.Injective w)
    (left : ∀ a, G.Adj (w (a,1)) (w (a,0))) (right : ∀ a, G.Adj (w (a,1)) (w (a,2)))
    (deg : ∀ a, G.degree (w (a,1)) = 2) :
    let U := univ.image (fun a => w (a,1))
    U.card = Fintype.card A ∧ (∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) ∧
      (∀ x ∈ U, G.degree x = 2) ∧
      (∀ a, G.neighborFinset (w (a,1)) = {w (a,0),w (a,2)}) ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
  classical
  have sameIndex {a b : A} {i j : Fin 3} (h : w (a,i) = w (b,j)) : i = j := congrArg Prod.snd (inj h)
  have roots (a : A) : G.neighborFinset (w (a,1)) = {w (a,0),w (a,2)} := by
    have ne : w (a,0) ≠ w (a,2) := fun h => (by decide : (0 : Fin 3) ≠ 2) (sameIndex h)
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hs
      · exact (G.mem_neighborFinset _ _).mpr (left a)
      · exact (mem_singleton.mp hs) ▸ (G.mem_neighborFinset _ _).mpr (right a)
    · simp [G.card_neighborFinset_eq_degree,deg,ne]
  have cinj : Function.Injective (fun a : A => w (a,1)) := fun _ _ h => congrArg Prod.fst (inj h)
  refine ⟨(card_image_of_injective _ cinj).trans card_univ,?_,?_,roots,?_⟩
  · intro x hx y hy hxy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    have mem := (G.mem_neighborFinset _ _).mpr hxy
    rw [roots] at mem
    rcases mem_insert.mp mem with h | h
    · exact (by decide : (1 : Fin 3) ≠ 0) (sameIndex h)
    · exact (by decide : (1 : Fin 3) ≠ 2) (sameIndex (mem_singleton.mp h))
  · rintro _ hx; obtain ⟨a,_,rfl⟩ := mem_image.mp hx; exact deg a
  · intro x hx y hy different
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    have ab : a ≠ b := fun h => different (h ▸ rfl)
    rw [roots,roots,Finset.disjoint_left]
    intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h <;> exact ab (congrArg Prod.fst (inj h))

/-- Four centers, at positions 1, 4, 7 and 10, are removed from every given bare path. -/
theorem bare_centers {k r : ℕ} (G : SimpleGraph (Fin k)) (g : Fin r × Fin 12 → Fin k)
    (inj : Function.Injective g) (edges : ∀ i (j : Fin 11), G.Adj (g (i,j.castSucc)) (g (i,j.succ)))
    (deg : ∀ i j, G.degree (g (i,j)) = 2) :
    let U := univ.image (fun a : Fin r × Fin 4 => g (a.1,⟨3*a.2.val+1,by omega⟩))
    U.card = 4*r ∧ (∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) ∧ (∀ x ∈ U, G.degree x = 2) ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
  let w (t : (Fin r × Fin 4) × Fin 3) := g (t.1.1,⟨3*t.1.2.val+t.2.val,by omega⟩)
  have wi : Function.Injective w := by
    rintro ⟨⟨i,j⟩,q⟩ ⟨⟨i',j'⟩,q'⟩ eq
    have e := inj eq
    have ie := congrArg Prod.fst e
    have idx := congrArg (fun z : Fin r × Fin 12 => z.2.val) e
    change 3*j.val+q.val = 3*j'.val+q'.val at idx
    have je : j = j' := Fin.ext (by omega)
    have qe : q = q' := Fin.ext (by omega)
    exact Prod.ext (Prod.ext ie je) qe
  have h := triple_centers G w wi
    (fun a => (edges a.1 ⟨3*a.2.val,by omega⟩).symm)
    (fun a => edges a.1 ⟨3*a.2.val+1,by omega⟩) (fun a => deg a.1 _)
  exact ⟨by simpa [w,Nat.mul_comm] using h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩

/-- Postponing an independent set of degree-two vertices postpones exactly twice as many edges. -/
theorem postponed_edges {k : ℕ} (G : SimpleGraph (Fin k)) (U : Finset (Fin k))
    (indep : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) (deg : ∀ x ∈ U, G.degree x = 2) :
    (U.biUnion (fun v => G.incidenceFinset v)).card = 2*U.card := by
  classical
  rw [card_biUnion]
  · simp only [card_incidenceFinset_eq_degree]
    calc
      ∑ x ∈ U, G.degree x = ∑ _x ∈ U, 2 := Finset.sum_congr rfl deg
      _ = 2*U.card := by simp [Nat.mul_comm]
  · intro x hx y hy ne
    refine Finset.disjoint_left.mpr ?_
    intro edge h₁ h₂
    induction edge using Sym2.ind with
    | _ a b =>
      simp only [incidenceFinset_eq_filter,mem_filter,mem_edgeFinset,mem_edgeSet,Sym2.mem_iff] at h₁ h₂
      rcases h₁ with ⟨hab,rfl | rfl⟩ <;> rcases h₂.2 with rfl | rfl
      all_goals first | exact ne rfl | exact indep _ hx _ hy hab | exact indep _ hx _ hy hab.symm

/-- A tree of order k contributes k-1-8r edges to the first stage and exactly 8r
edges to the simultaneous extension. -/
theorem bare_edge_budget {k r : ℕ} (G : SimpleGraph (Fin k)) (tree : G.IsTree)
    (g : Fin r × Fin 12 → Fin k) (inj : Function.Injective g)
    (edges : ∀ i (j : Fin 11), G.Adj (g (i,j.castSucc)) (g (i,j.succ)))
    (deg : ∀ i j, G.degree (g (i,j)) = 2) :
    let U := univ.image (fun a : Fin r × Fin 4 => g (a.1,⟨3*a.2.val+1,by omega⟩))
    let D := U.biUnion (fun v => G.incidenceFinset v)
    D.card = 8*r ∧ (G.edgeFinset \ D).card + 8*r = k-1 := by
  intro U D
  have geo := bare_centers G g inj edges deg
  have num := postponed_edges G U geo.2.1 geo.2.2.1
  change D.card = 2 * U.card at num
  have cut : D.card = 8*r := by rw [num,show U.card = 4*r from geo.1]; omega
  refine ⟨cut,?_⟩
  have sub : D ⊆ G.edgeFinset := biUnion_subset.mpr fun v _ => G.incidenceFinset_subset v
  have card := card_sdiff_add_card_eq_card sub
  have allEdges : G.edgeFinset.card+1 = k := by simpa using tree.card_edgeFinset
  omega

/-- The number of postponed edges is exact for every n. The lower bound retains both
rounding errors in the two integer cutoffs. -/
theorem total_budget {n : ℕ} (I : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (trees : ∀ k : I, (T k).IsTree) (g : (k : I) → Fin (n/100) × Fin 12 → Fin k)
    (paths : ∀ k, Function.Injective (g k) ∧
      (∀ i (j : Fin 11), (T k).Adj (g k (i,j.castSucc)) (g k (i,j.succ))) ∧
      ∀ i j, (T k).degree (g k (i,j)) = 2) :
    let U (k : I) := univ.image (fun a : Fin (n/100) × Fin 4 => g k (a.1,⟨3*a.2.val+1,by omega⟩))
    let removed := ∑ k : I, ((U k).biUnion (fun v => (T k).incidenceFinset v)).card
    removed = 8*(n/100)*I.card ∧ (n/20 ≤ I.card → (n-99)*(n-19) ≤ 250*removed) := by
  intro U removed
  have each (k : I) : ((U k).biUnion (fun v => (T k).incidenceFinset v)).card = 8*(n/100) :=
    (bare_edge_budget _ (trees k) (g k) (paths k).1 (paths k).2.1 (paths k).2.2).1
  have eq : removed = 8*(n/100)*I.card := by simp [removed,each,Nat.mul_comm]
  refine ⟨eq,?_⟩
  intro many
  calc
    (n-99)*(n-19) ≤ (100*(n/100))*(20*I.card) := Nat.mul_le_mul (by omega) (by omega)
    _ = 250*removed := by rw [eq]; ring

/-- A potential image adjacent to both roots of every hole in S must have at least 2|S|
incident edges, since their roots are distinct and already embedded injectively. -/
theorem center_capacity {k n : ℕ} (F : SimpleGraph (Fin k)) (B : SimpleGraph (Fin n))
    (U : Finset (Fin k)) (e : Fin k → Fin n) (indep : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (deg : ∀ x ∈ U, F.degree x = 2)
    (apart : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (F.neighborFinset x) (F.neighborFinset y))
    (inj : Set.InjOn e {x | x ∉ U}) (S : Finset U) (z : Fin n)
    (use : ∀ v ∈ S, ∀ a, F.Adj v a → B.Adj z (e a)) : 2*S.card ≤ B.degree z := by
  classical
  let A (v : U) := (F.neighborFinset v).image e
  have core (v : U) {a} (ha : a ∈ F.neighborFinset v) : a ∉ U :=
    fun h => indep v v.property a h ((F.mem_neighborFinset _ _).mp ha)
  have size (v : U) : (A v).card = 2 := by
    dsimp [A]
    rw [Finset.card_image_of_injOn (fun x hx y hy eq => inj (core v hx) (core v hy) eq),
      F.card_neighborFinset_eq_degree,deg _ v.property]
  have dis : (S : Set U).PairwiseDisjoint A := by
    intro v _ w _ ne
    apply Finset.disjoint_left.mpr
    intro a hv hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,eq⟩ := mem_image.mp hw
    have yx : y = x := inj (core w hy) (core v hx) eq
    exact (Finset.disjoint_left.mp (apart v v.property w w.property (fun h => ne (Subtype.ext h)))) hx (yx ▸ hy)
  have sub : S.biUnion A ⊆ B.neighborFinset z := by
    intro a ha
    obtain ⟨v,hv,h⟩ := mem_biUnion.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (B.mem_neighborFinset _ _).mpr (use v hv x ((F.mem_neighborFinset _ _).mp hx))
  have bound := card_le_card sub
  rw [card_biUnion dis,B.card_neighborFinset_eq_degree] at bound
  simpa [size,Nat.mul_comm] using bound

/-- When every unused host vertex has degree at most three, singleton availability implies
all Hall inequalities. A vertex serving two different holes would need four incident edges. -/
theorem singleton_hall {k n : ℕ} (F : SimpleGraph (Fin k)) (B : SimpleGraph (Fin n))
    (U : Finset (Fin k)) (e : Fin k → Fin n) (indep : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (deg : ∀ x ∈ U, F.degree x = 2)
    (apart : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (F.neighborFinset x) (F.neighborFinset y))
    (inj : Set.InjOn e {x | x ∉ U}) (limit : ∀ z, (∀ a ∉ U, z ≠ e a) → B.degree z ≤ 3)
    (reach : ∀ v ∈ U, ∃ z, (∀ a ∉ U, z ≠ e a) ∧ ∀ a, F.Adj v a → B.Adj z (e a)) :
    let C (v : U) := univ.filter fun z => (∀ a ∉ U, z ≠ e a) ∧ ∀ a, F.Adj v a → B.Adj z (e a)
    ∀ S : Finset U, S.card ≤ (S.biUnion C).card := by
  classical
  choose h free root using fun v : U => reach v v.property
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mpr
  refine ⟨h,?_,fun v => mem_filter.mpr ⟨mem_univ _,free v,root v⟩⟩
  intro v w eq
  by_contra ne
  have cap := center_capacity F B U e indep deg apart inj {v,w} (h v) (by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact root _
    · obtain rfl := mem_singleton.mp hu; rw [eq]; exact root _)
  have low := limit _ (free v)
  simp [ne] at cap
  omega

/-- The only nonisolated host vertices outside the embedded core of an actual copy are
images of omitted vertices, with their original degrees. -/
theorem copy_unused_degree {k n : ℕ} (F : SimpleGraph (Fin k)) (U : Finset (Fin k))
    (deg : ∀ x ∈ U, F.degree x = 2) (f : Fin k → Fin n) (inj : Function.Injective f)
    (z : Fin n) (free : ∀ a ∉ U, z ≠ f a) : (F.map f).degree z ≤ 2 := by
  classical
  by_cases hz : ∃ v, f v = z
  · obtain ⟨v,rfl⟩ := hz
    have hv : v ∈ U := by by_contra h; exact free v h rfl
    have nb : (F.map f).neighborFinset (f v) = (F.neighborFinset v).image f := by
      ext y
      simp only [mem_neighborFinset,mem_image]
      constructor
      · rintro ⟨_,a,b,ab,eq,rfl⟩
        exact ⟨b,inj eq ▸ ab,rfl⟩
      · rintro ⟨b,ab,rfl⟩; exact F.map_adj_apply' ab (inj.ne ab.ne)
    rw [← card_neighborFinset_eq_degree,nb,card_image_of_injective _ inj,
      F.card_neighborFinset_eq_degree,deg v hv]
  · have empty : (F.map f).neighborFinset z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨_,a,_,_,eq,_⟩ := ((F.map f).mem_neighborFinset _ _).mp hy
      exact hz ⟨a,eq⟩
    rw [← card_neighborFinset_eq_degree,empty,card_empty]; decide

/-- The packing supplies the forest allocations for every choice of the given bare paths.
Thus reserving centers of degree at most three introduces no extra conjecture. -/
theorem allocation_of_packing (pack : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2.H3) : H2 := by
  intro d hd
  obtain ⟨δ,hδ,N,pack⟩ := pack d hd
  refine ⟨δ,hδ,N,?_⟩
  intro n hn R I T mid many count even p low high degrees codegrees trees g paths
  obtain ⟨f,inj,sub,apart⟩ := pack n hn R I T mid many count even low high degrees codegrees (by
    intro k hk
    obtain ⟨tree,md,leaves⟩ := trees ⟨k,hk⟩
    exact ⟨tree,md,leaves,g ⟨k,hk⟩,paths ⟨k,hk⟩⟩)
  let U (k : I) := univ.image (fun a : Fin (n/100) × Fin 4 => g k (a.1,⟨3*a.2.val+1,by omega⟩))
  refine ⟨fun k => (T k).map (f k),sub,apart,?_⟩
  intro k
  have geo := bare_centers (T k) (g k) (paths k).1 (paths k).2.1 (paths k).2.2
  refine ⟨f k,(inj k).injOn,fun _ _ _ _ h => (T k).map_adj_apply' h ((inj k).ne h.ne),?_,?_⟩
  · intro z free
    convert (copy_unused_degree (T k) (U k) geo.2.2.1 (f k) (inj k) z free).trans (by decide : 2 ≤ 3) using 2
    rfl
  · intro v hv
    refine ⟨f k v,fun a ha eq => ha ((inj k eq) ▸ hv),?_⟩
    exact fun _ h => (T k).map_adj_apply' h ((inj k).ne h.ne)

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2.H3 := by
  intro extension allocation d hd
  obtain ⟨δ,hδ,N,alloc⟩ := allocation d hd
  refine ⟨δ,hδ,N,?_⟩
  intro n hn R I T mid many count even p low high degrees codegrees trees
  choose g ginj next deg using fun k : I => (trees k k.property).2.2.2
  obtain ⟨B,sub,dis,partialEmb⟩ := alloc n hn R I T mid many count even low high degrees codegrees
    (fun k => ⟨(trees k k.property).1,(trees k k.property).2.1,(trees k k.property).2.2.1⟩)
    g (fun k => ⟨ginj k,next k,deg k⟩)
  let U (k : I) := univ.image (fun a : Fin (n/100) × Fin 4 => g k (a.1,⟨3*a.2.val+1,by omega⟩))
  have complete (k : I) : ∃ f : Fin k → Fin n, Function.Injective f ∧ (T k).map f ≤ B k := by
    obtain ⟨e,inj,core,limit,reach⟩ := partialEmb k
    have geo := bare_centers (T k) (g k) (ginj k) (next k) (deg k)
    have hall := singleton_hall (T k) (B k) (U k) e geo.2.1 geo.2.2.1 geo.2.2.2 inj limit reach
    obtain ⟨f,hf,_,contained⟩ := (extension _ _ (U k) e geo.2.1 inj core).mp hall
    exact ⟨f,hf,contained⟩
  choose f inj inside using complete
  exact ⟨f,inj,fun k => (inside k).trans (sub k),fun k l lt =>
    (dis k l lt).mono (edgeSet_mono (inside k)) (edgeSet_mono (inside l))⟩

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H3_R1
