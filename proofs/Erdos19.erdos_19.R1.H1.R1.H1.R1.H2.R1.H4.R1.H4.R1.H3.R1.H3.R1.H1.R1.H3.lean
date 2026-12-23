import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# Matching certificates for all three Tutte-6 obstruction families

Prepared with Codex for @sturdy4days. This proves H3 of PR #303400,
using the matching certificate of PR #276388 on the degree-eight branch
of PR #293282. PR #317755 separates the three alternatives. We cover
all three directly. The related PR #302438 treats paired colorings.

Color the triples with eight colors and all pairs outside the triples
with the same eight colors or three extra colors. The eight pair fibers
absorb enough edges that each residual degree is at most three. Thus
the set of tight vertices for the required bound four is empty.

The finite checks extend linear packings one triple at a time. The
seven-point and nine-point cases begin inside their support and then
extend without a support restriction. In the remaining case the central
triple is fixed and the other eleven triples fall into stars of sizes
four, four, and three. Each lookup verifies an actual permutation and
both inclusions of block families. Each terminal row verifies all colors.

The mask transport and paging adapt our earlier submissions
https://lefttosolve.com/r/110656 and https://lefttosolve.com/r/110584.
All tables here were generated for this problem.

Sources
* https://github.com/lefttosolve2/open-math-agents/pull/276388
* https://github.com/lefttosolve2/open-math-agents/pull/293282
* https://github.com/lefttosolve2/open-math-agents/pull/302438
* https://github.com/lefttosolve2/open-math-agents/pull/303400
* https://github.com/lefttosolve2/open-math-agents/pull/317755
-/

namespace TutteEight
open Finset
open scoped Classical

private abbrev V := Fin 12
private abbrev Block := Finset V
private abbrev Family := Finset Block
private def triple (K : Family) : Prop := ∀ a ∈ K, a.card = 3
private def linear (K : Family) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1
private def openPairs (K : Family) : Family :=
  ((univ : Block).powersetCard 2).filter fun e => ∀ b ∈ K, ¬ e ⊆ b
private def painted (K : Family) : Prop :=
  ∃ c : Block → Fin 11, (∀ a ∈ K, (c a).val < 8) ∧
    ∀ a ∈ K ∪ openPairs K, ∀ b ∈ K ∪ openPairs K, a ≠ b →
      (a ∩ b).Nonempty → c a ≠ c b
private def center : Block := {0,1,2}
private def layers (A B C : Family) : Family := insert center (A ∪ B ∪ C)
private structure Ordered (A B C : Family) : Prop where
  countA : A.card = 4
  countB : B.card = 4
  countC : C.card = 3
  starA : ∀ e ∈ A, 0 ∈ e
  starB : ∀ e ∈ B, 1 ∈ e
  starC : ∀ e ∈ C, 2 ∈ e
  noCenter : center ∉ A ∪ B ∪ C
  apart : Disjoint A B ∧ Disjoint (A ∪ B) C

private def leftPart (n : ℕ) : Block := univ.filter fun i => i.val < n
private def dense (G : Family) : Prop :=
  ∀ v ∈ G.biUnion id, 3 ≤ (G.filter fun e => v ∈ e).card

private theorem mapped_union (G : Family) (e : Equiv.Perm V) :
    (G.image (Finset.map e.toEmbedding)).biUnion id =
      (G.biUnion id).map e.toEmbedding := by
  ext v
  rw [mem_map_equiv]
  constructor
  · intro hv
    obtain ⟨a,ha,va⟩ := mem_biUnion.mp hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨b,hb,mem_map_equiv.mp va⟩
  · intro hv
    obtain ⟨a,ha,va⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨a.map e.toEmbedding,mem_image_of_mem _ ha,mem_map_equiv.mpr va⟩

private theorem map_dense {G : Family} (e : Equiv.Perm V) (h : dense G) :
    dense (G.image (Finset.map e.toEmbedding)) := by
  intro v hv
  rw [mapped_union,mem_map_equiv] at hv
  rw [filter_image,card_image_of_injective _ (map_injective _)]
  simpa only [mem_map_equiv] using h (e.symm v) hv

private theorem map_triples {G : Family} (e : Equiv.Perm V)
    (h : triple G) (hl : linear G) :
    triple (G.image (Finset.map e.toEmbedding)) ∧ linear (G.image (Finset.map e.toEmbedding)) := by
  constructor
  · intro a ha
    obtain ⟨a0,ha0,rfl⟩ := mem_image.mp ha
    rw [card_map]
    exact h a0 ha0
  · intro a ha b hb ne
    obtain ⟨a0,ha0,rfl⟩ := mem_image.mp ha
    obtain ⟨b0,hb0,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    exact hl a0 ha0 b0 hb0 (fun eq => ne (congrArg (Finset.map e.toEmbedding) eq))

private theorem normalize_support {K F : Family} {n : ℕ}
    (hF : F ⊆ K) (hs : (F.biUnion id).card = n) :
    ∃ (e : Equiv.Perm V) (P Q : Family),
      K.image (Finset.map e.toEmbedding) = P ∪ Q ∧
      P = F.image (Finset.map e.toEmbedding) ∧
      P.biUnion id = leftPart n ∧
      P.card = F.card ∧ Q.card = (K \ F).card ∧ Disjoint P Q := by
  have limit : n ≤ 12 := by
    rw [← hs]
    simpa [V] using card_le_univ (F.biUnion id)
  have count : (F.biUnion id).card = (leftPart n).card := by
    unfold leftPart
    rw [hs,Fin.card_filter_val_lt,min_eq_right limit]
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq _ _ count
  let f := Finset.map e.toEmbedding
  refine ⟨e,F.image f,(K \ F).image f,?_,rfl,?_,card_image_of_injective _ (map_injective _),
    card_image_of_injective _ (map_injective _),?_⟩
  · rw [← image_union,union_sdiff_of_subset hF]
  · exact (mapped_union F e).trans he
  · rw [image_sdiff _ _ (map_injective _)]
    exact disjoint_left.mpr fun {_} h1 h2 => (mem_sdiff.mp h2).2 h1

private theorem block_counts {K F : Family} (tr : triple K) (sub : F ⊆ K)
    (span : (F.biUnion id).card = 9) (dn : dense F)
    (full : (K.biUnion id).card = 12)
    (bound : K.card ≤ 12) (extras : (K \ F).card ≤ 2) :
    (F.card = 9 ∨ F.card = 10 ∨ F.card = 11) ∧
    (K \ F).card ≤ 2 ∧ F.card + (K \ F).card ≤ 12 := by
  have lower : (F.biUnion id).card * 3 ≤ F.card * 3 := by
    apply Finset.card_mul_le_card_mul (fun (v : V) (e : Block) => v ∈ e) dn
    intro e he
    rw [← tr _ (sub he)]
    exact card_le_card (fun _ h => (mem_filter.mp h).2)
  have hne : F ≠ K := fun eq => by rw [eq,full] at span; omega
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,hne⟩)
  have := card_sdiff_add_card_eq_card sub
  omega

open private Triples Pairs MatchCertificate Seed.mk Compatible.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

/-- Take the low eight pair fibers as the initial matchings. The remaining
pairs at each vertex inject into the last three colors, so no vertex reaches
the tight degree four. -/
private theorem seed_from_eleven {M : Finset (Finset (Fin 12))}
    (c : Finset (Fin 12) → Fin 11) (low : ∀ a ∈ Triples M, (c a).val < 8)
    (proper : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) :
    MatchCertificate M := by
  classical
  let paint : ↑(Triples M) → Fin 8 := fun e => ⟨(c e.val).val,low _ e.property⟩
  let N : Fin 8 → Finset (Finset (Fin 12)) :=
    fun i => (Pairs M).filter fun e => (c e).val = i.val
  have point {i : Fin 8} {e : Finset (Fin 12)} (he : e ∈ N i) :
      e ∈ M ∧ (c e).val = i.val := by
    obtain ⟨m,hue⟩ := mem_filter.mp he
    exact ⟨(mem_filter.mp m).1,hue⟩
  have apart {a b : Finset (Fin 12)} (ha : a ∈ M) (hb : b ∈ M)
      (ne : a ≠ b) (eq : (c a).val = (c b).val) : Disjoint a b :=
    disjoint_left.mpr fun {x} ax bx =>
      proper a ha b hb ne ⟨x,mem_inter.mpr ⟨ax,bx⟩⟩ (Fin.ext eq)
  let R := Pairs M \ univ.biUnion N
  have cap (v : Fin 12) : (R.filter fun e => v ∈ e).card ≤ 3 := by
    let tail := univ.filter fun i : Fin 11 => 8 ≤ i.val
    have bound : tail.card = 3 := by decide
    rw [← bound]
    apply card_le_card_of_injOn c
    · intro e he
      obtain ⟨er,_⟩ := mem_filter.mp (mem_coe.mp he)
      obtain ⟨ep,free⟩ := mem_sdiff.mp er
      apply mem_filter.mpr
      refine ⟨mem_univ _,Nat.le_of_not_gt fun lt => ?_⟩
      exact free (mem_biUnion.mpr ⟨⟨(c e).val,lt⟩,mem_univ _,mem_filter.mpr ⟨ep,rfl⟩⟩)
    · intro a ha b hb eq
      obtain ⟨ar,va⟩ := mem_filter.mp (mem_coe.mp ha)
      obtain ⟨br,vb⟩ := mem_filter.mp (mem_coe.mp hb)
      exact of_not_not fun ne => proper a (mem_filter.mp (mem_sdiff.mp ar).1).1
        b (mem_filter.mp (mem_sdiff.mp br).1).1 ne ⟨v,mem_inter.mpr ⟨va,vb⟩⟩ eq
  refine ⟨8,by decide,paint,N,?_,Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro a b ne meet eq
    have valEq : (paint a).val = (paint b).val := congrArg Fin.val eq
    exact proper _ (mem_filter.mp a.property).1 _ (mem_filter.mp b.property).1
      (fun e => ne (Subtype.ext e)) meet (Fin.ext valEq)
  · exact fun i => filter_subset _ _
  · intro i a ha b hb ne
    exact apart (point ha).1 (point hb).1 ne ((point ha).2.trans (point hb).2.symm)
  · intro a e he
    have ne : a.val ≠ e := by
      have tri : 3 ≤ a.val.card := (mem_filter.mp a.property).2
      have pair : e.card = 2 := (mem_filter.mp (mem_filter.mp he).1).2
      exact fun eq => (by rw [eq,pair] at tri; omega)
    exact apart (mem_filter.mp a.property).1 (point he).1 ne (point he).2.symm
  · intro i j ne
    exact disjoint_left.mpr fun {_} hi hj =>
      ne (Fin.ext ((point hi).2.symm.trans (point hj).2))
  · exact fun v => (cap v).trans (by decide)
  · intro B hB hne
    obtain ⟨v,vB⟩ := hne
    have hv : (R.filter fun e => v ∈ e).card = 12 - 8 := (mem_filter.mp (hB vB)).2
    have := cap v
    omega
private theorem certify {M : Family} (sz : ∀ b ∈ M, 2 ≤ b.card)
    (lin : linear M) (good : painted (Triples M)) : MatchCertificate M := by
  obtain ⟨c,low,ok⟩ := good
  have included : M ⊆ Triples M ∪ openPairs (Triples M) := by
    intro a ha
    by_cases big : 3 ≤ a.card
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,big⟩)
    have small : a.card = 2 := by have := sz a ha; omega
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,small⟩,?_⟩
    intro b hb sub
    obtain ⟨m,gb⟩ := mem_filter.mp hb
    have ne : a ≠ b := fun eq => by rw [← eq,small] at gb; omega
    have le := lin a ha b m ne
    rw [inter_eq_left.mpr sub,small] at le
    omega
  exact seed_from_eleven c low fun a ha b hb => ok a (included ha) b (included hb)

/- The eleven triples other than t each use exactly one point of t.
Those through a fixed point use disjoint pairs of the nine other
points, so their counts must be 4, 4 and 3. -/
private theorem pivot_bound {K : Family} {t : Block}
    (tri : triple K)
    (lin : linear K) (ht : t ∈ K)
    {x : V} (hx : x ∈ t) :
    ((K.erase t).filter fun e => x ∈ e).card ≤ 4 := by
  let T := (K.erase t).filter fun e => x ∈ e
  let F := fun e : Block => e.erase x
  have info (e) (he : e ∈ T) : e ∈ K ∧ e ≠ t ∧ x ∈ e := by
    obtain ⟨he,xe⟩ := mem_filter.mp he
    exact ⟨(mem_erase.mp he).2,(mem_erase.mp he).1,xe⟩
  have size (e) (he : e ∈ T) : (F e).card = 2 := by
    obtain ⟨he,_,xe⟩ := info e he
    rw [show F e = e.erase x from rfl,card_erase_of_mem xe,tri e he]
  have dis : (T : Set (Block)).PairwiseDisjoint F := by
    intro a ha b hb ne
    obtain ⟨ak,_,xa⟩ := info a ha
    obtain ⟨bk,_,xb⟩ := info b hb
    apply disjoint_left.mpr
    intro y ya yb
    obtain ⟨yx,ya⟩ := mem_erase.mp ya
    exact yx (card_le_one.mp (lin a ak b bk ne)
      y (mem_inter.mpr ⟨ya,(mem_erase.mp yb).2⟩) x (mem_inter.mpr ⟨xa,xb⟩))
  have sub : T.biUnion F ⊆ univ \ t := by
    intro y hy
    obtain ⟨a,ha,ya⟩ := mem_biUnion.mp hy
    obtain ⟨ak,at',xa⟩ := info a ha
    obtain ⟨yx,ya⟩ := mem_erase.mp ya
    exact mem_sdiff.mpr ⟨mem_univ _,fun yt => yx (card_le_one.mp (lin a ak t ht at')
      y (mem_inter.mpr ⟨ya,yt⟩) x (mem_inter.mpr ⟨xa,hx⟩))⟩
  have bound := card_le_card sub
  rw [card_biUnion dis,sum_const_nat size,card_sdiff_of_subset (subset_univ _),
    tri t ht,card_univ,Fintype.card_fin] at bound
  change T.card ≤ 4
  omega

private theorem pivot_perm {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ e : Equiv.Perm V, e x = 0 ∧ e y = 1 ∧ e z = 2 := by
  let f : Fin 3 → V := ![x,y,z]
  let g : Fin 3 → V := ![0,1,2]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,xy,xz,yz,xy.symm,xz.symm,yz.symm]
  have hg : Function.Injective g := by
    intro i j
    fin_cases i <;> fin_cases j <;> unfold g <;> decide
  obtain ⟨e,h⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨e,h 0,h 1,h 2⟩

private theorem pivot_order {K : Family} {t : Block}
    (num : K.card = 12) (tri : triple K)
    (lin : linear K) (ht : t ∈ K)
    (meet : ∀ e ∈ K.erase t, (t ∩ e).Nonempty) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ t = {x,y,z} ∧
      ((K.erase t).filter fun e => x ∈ e).card = 4 ∧
      ((K.erase t).filter fun e => y ∈ e).card = 4 ∧
      ((K.erase t).filter fun e => z ∈ e).card = 3 := by
  let R (x : V) := (K.erase t).filter fun e => x ∈ e
  have cover : t.biUnion R = K.erase t := by
    ext e
    constructor
    · intro h
      obtain ⟨x,_,h⟩ := mem_biUnion.mp h
      exact (mem_filter.mp h).1
    intro he
    obtain ⟨x,hx⟩ := meet e he
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).1,mem_filter.mpr ⟨he,(mem_inter.mp hx).2⟩⟩
  have sep : (t : Set V).PairwiseDisjoint R := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨he,xe⟩ := mem_filter.mp he
    obtain ⟨et,ek⟩ := mem_erase.mp he
    exact ne (card_le_one.mp (lin e ek t ht et)
      x (mem_inter.mpr ⟨xe,hx⟩) y (mem_inter.mpr ⟨(mem_filter.mp hf).2,hy⟩))
  have tot := card_biUnion sep
  rw [cover,card_erase_of_mem ht,num] at tot
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp (tri t ht)
  have nx : (R x).card ≤ 4 := pivot_bound tri lin ht (by simp [eq])
  have ny : (R y).card ≤ 4 := pivot_bound tri lin ht (by simp [eq])
  have nz : (R z).card ≤ 4 := pivot_bound tri lin ht (by simp [eq])
  rw [eq,sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton] at tot
  by_cases ax : (R x).card = 3
  · refine ⟨y,z,x,yz,xy.symm,xz.symm,?_,?_,?_,ax⟩
    · ext v
      rw [eq]
      simp only [mem_insert,mem_singleton]
      tauto
    · change (R y).card = 4
      omega
    · change (R z).card = 4
      omega
  by_cases ay : (R y).card = 3
  · refine ⟨x,z,y,xz,xy,yz.symm,?_,?_,?_,ay⟩
    · ext v
      rw [eq]
      simp only [mem_insert,mem_singleton]
      tauto
    · change (R x).card = 4
      omega
    · change (R z).card = 4
      omega
  refine ⟨x,y,z,xy,xz,yz,eq,?_,?_,?_⟩
  · change (R x).card = 4
    omega
  · change (R y).card = 4
    omega
  · change (R z).card = 3
    omega

private theorem orderStars {K : Family} (tri : triple K) (lin : linear K)
    (size : K.card = 12) (touch : ∃ t ∈ K, ∀ u ∈ K.erase t, (t ∩ u).Nonempty) :
    ∃ (e : Equiv.Perm V) (A B C : Family), Ordered A B C ∧
      K.image (Finset.map e.toEmbedding) = layers A B C := by
  obtain ⟨t,ht,m⟩ := touch
  obtain ⟨x,y,z,xy,xz,yz,eq,nx,ny,nz⟩ := pivot_order size tri lin ht m
  obtain ⟨e,ex,ey,ez⟩ := pivot_perm xy xz yz
  let f := Finset.image (⇑e)
  have inj : Function.Injective f := Finset.image_injective e.injective
  have top : f t = center := by
    simp [eq,center,f,ex,ey,ez]
  let R (v : V) := (K.erase t).filter fun b => v ∈ b
  let A := (R x).image f
  let B := (R y).image f
  let C := (R z).image f
  have cover : R x ∪ R y ∪ R z = K.erase t := by
    ext a
    constructor
    · intro h
      rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h <;> exact (mem_filter.mp h).1
      exact (mem_filter.mp h).1
    intro ha
    obtain ⟨v,hv⟩ := m a ha
    obtain ⟨vt,va⟩ := mem_inter.mp hv
    rw [eq,mem_insert,mem_insert,mem_singleton] at vt
    rcases vt with rfl|rfl|rfl
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨ha,va⟩))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨ha,va⟩))))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨ha,va⟩))
  have combined : A ∪ B ∪ C = (K.erase t).image f := by
    unfold A B C
    rw [← image_union,← image_union,cover]
  have sep {u v : V} (hu : u ∈ t) (hv : v ∈ t) (ne : u ≠ v) :
      Disjoint ((R u).image f) ((R v).image f) := by
    apply (disjoint_image inj).mpr
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨ha,ua⟩ := mem_filter.mp ha
    obtain ⟨at',ak⟩ := mem_erase.mp ha
    exact ne (card_le_one.mp (lin a ak t ht at') u (mem_inter.mpr ⟨ua,hu⟩)
      v (mem_inter.mpr ⟨(mem_filter.mp hb).2,hv⟩))
  have star (u : V) (a : Block) (ha : a ∈ (R u).image f) : e u ∈ a := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨u,(mem_filter.mp hb).2,rfl⟩
  have xt : x ∈ t := by simp [eq]
  have yt : y ∈ t := by simp [eq]
  have zt : z ∈ t := by simp [eq]
  refine ⟨e,A,B,C,?_,?_⟩
  · refine ⟨(card_image_of_injective _ inj).trans nx,
      (card_image_of_injective _ inj).trans ny,(card_image_of_injective _ inj).trans nz,
      ex ▸ star x,ey ▸ star y,ez ▸ star z,?_,
      sep xt yt xy,disjoint_union_left.mpr ⟨sep xt zt xz,sep yt zt yz⟩⟩
    rw [combined]
    intro h
    obtain ⟨a,ha,h⟩ := mem_image.mp h
    exact (mem_erase.mp ha).1 (inj (h.trans top.symm))
  have map_eq : Finset.map e.toEmbedding = f := by
    funext a
    exact map_eq_image _ _
  rw [map_eq,layers,combined,← top,← image_insert,insert_erase ht]

private abbrev Groups := List (List ℕ)
private def verts := List.finRange 12
private def one (i : V) : ℕ := 2^i.val
private def sel (a : ℕ) := verts.filter fun i => a.testBit i.val
private def edge (a : ℕ) : Block := (sel a).toFinset
private def sys (L : List ℕ) : Family := (L.map edge).toFinset
private def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => (x % 4096) :: unpack n (x / 4096)

private theorem vmem (i : Fin 12) : i ∈ verts := by simp [verts]

private theorem emem {i : Fin 12} {a : ℕ} : i ∈ edge a ↔ a.testBit i.val = true := by
  simp [edge, sel, vmem]

private theorem ecard (a : ℕ) : (edge a).card = (sel a).length := by
  apply List.toFinset_card_of_nodup
  exact (List.nodup_finRange 12).filter _

private theorem einter (a b : ℕ) : edge (a &&& b) = edge a ∩ edge b := by
  ext i
  simp [emem]

private theorem eadd (a : ℕ) (j : Fin 12) : edge (one j ||| a) = insert j (edge a) := by
  ext i
  simp only [emem, one, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, Finset.mem_insert, Fin.ext_iff]
  rw [eq_comm]

private theorem eempty : edge 0 = ∅ := by
  ext i
  simp [emem]

/- The pair enumeration and coverage proof adapt our twelve-point Fano
certificate, https://lefttosolve.com/r/110656 (lines 271–295 and 349–467).
Here one recursion checks both palette bounds and builds the coloring. -/
-- Pairs in increasing mask order. The table skips pairs inside a triple.
private def inkPairs : List ℕ :=
  verts.flatMap fun j => (verts.filter (fun i => i < j)).map (fun i => one i ||| one j)

private def inkOpen (L : List ℕ) : List ℕ :=
  inkPairs.filter fun a => !(L.any fun b => a &&& b == a)

-- One low-order hex digit per block. The first n blocks are triples.
-- At each step w records the occupied (color, point) positions.
private def inkRow : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | a :: L, n, z, w =>
    let i := z % 16
    let bits := a <<< (12 * i)
    i < (if n == 0 then 11 else 8) && (w &&& bits == 0) &&
      inkRow L (n - 1) (z / 16) (w ||| bits)

private def paints (L : List ℕ) (z : ℕ) : Bool :=
  inkRow (L ++ inkOpen L) L.length z 0

private theorem inkPair {A : Block} (h : A.card = 2) :
    ∃ a ∈ inkPairs, edge a = A := by
  have aux (i j : V) (hij : i < j) : ∃ a ∈ inkPairs, edge a = {i, j} := by
    refine ⟨one i ||| one j, List.mem_flatMap.mpr ⟨j, vmem j,
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨vmem i, by simpa using hij⟩, rfl⟩⟩, ?_⟩
    rw [eadd]
    have h1 : edge (one j) = {j} := by simpa [eempty] using eadd 0 j
    rw [h1]
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact aux i j hlt
  · rw [Finset.pair_comm]
    exact aux j i hgt

private theorem inkCover (L : List ℕ) :
    sys L ∪ openPairs (sys L) ⊆ sys (L ++ inkOpen L) := by
  intro A hA
  have mem {K : List ℕ} {e : Block} : e ∈ sys K ↔ ∃ a ∈ K, edge a = e := by simp [sys]
  rw [mem]
  rcases mem_union.mp hA with hA | hA
  · obtain ⟨a, ha, he⟩ := mem.mp hA
    exact ⟨a, List.mem_append_left _ ha, he⟩
  obtain ⟨ha, hnot⟩ := mem_filter.mp hA
  obtain ⟨a, hp, he⟩ := inkPair (mem_powersetCard.mp ha).2
  refine ⟨a, List.mem_append_right _ (List.mem_filter.mpr ⟨hp, ?_⟩), he⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hor
  obtain ⟨b, hb, hsub⟩ := List.any_eq_true.mp hor
  have hc := einter a b
  rw [eq_of_beq hsub, he] at hc
  exact hnot (edge b) (mem.mpr ⟨b, hb, rfl⟩)
    (fun i hi => (mem_inter.mp (show i ∈ A ∩ edge b from hc ▸ hi)).2)

-- The coloring produced for the suffix avoids every previously occupied
-- position. Overwriting the first block therefore preserves properness.
private theorem inkSound {L : List ℕ} {n z w : ℕ} (ok : inkRow L n z w) :
    ∃ c : Block → Fin 11,
      (∀ A ∈ sys (L.take n), (c A).val < 8) ∧
      (∀ A ∈ sys L, ∀ x ∈ A, ¬ w.testBit (12 * (c A).val + x.val)) ∧
      ∀ A ∈ sys L, ∀ B ∈ sys L, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  induction L generalizing n z w with
  | nil => exact ⟨fun _ => 0, by simp [sys]⟩
  | cons a L ih =>
    simp only [inkRow, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨c, low, away, good⟩ := ih ok.2
    have hsize : z % 16 < 11 := by
      have h := ok.1.1
      split at h <;> omega
    let i : Fin 11 := ⟨z % 16, hsize⟩
    let bits := a <<< (12 * i.val)
    have hit (x : V) (hx : x ∈ edge a) : bits.testBit (12 * i.val + x.val) := by
      rw [emem] at hx
      simp [bits, Nat.testBit_shiftLeft, hx]
    have miss (x : V) (hx : x ∈ edge a) : ¬ w.testBit (12 * i.val + x.val) := by
      intro hx'
      have dis : w &&& bits = 0 := eq_of_beq ok.1.2
      have eq := congrArg (fun u : ℕ => u.testBit (12 * i.val + x.val)) dis
      simp [hx', hit x hx] at eq
    change ∀ A ∈ sys L, ∀ x ∈ A, ¬ (w ||| bits).testBit (12 * (c A).val + x.val) at away
    have separate (A : Block) (hA : A ∈ sys L) (ha : (edge a ∩ A).Nonempty) : i ≠ c A := by
      intro eq
      obtain ⟨x, hx⟩ := ha
      obtain ⟨xa, xA⟩ := mem_inter.mp hx
      apply away A hA x xA
      rw [← eq]
      simp [hit x xa]
    have cons (T : List ℕ) : sys (a :: T) = insert (edge a) (sys T) := by simp [sys]
    refine ⟨fun A => if A = edge a then i else c A, ?_, ?_, ?_⟩
    · cases n with
      | zero => simp [sys]
      | succ n =>
        rw [List.take_succ_cons,cons]
        have lo : i.val < 8 := by simpa [i] using ok.1.1
        intro A hA
        by_cases eq : A = edge a
        · simpa [eq] using lo
        simp only [if_neg eq]
        exact low A ((mem_insert.mp hA).resolve_left eq)
    · rw [cons]
      intro A hA x hx
      by_cases eq : A = edge a
      · subst A
        simpa using miss x hx
      simp only [if_neg eq]
      exact fun bad => away A ((mem_insert.mp hA).resolve_left eq) x hx (by simp [bad])
    · rw [cons]
      intro A hA B hB ne meet
      by_cases h1 : A = edge a
      · subst A
        have h2 := ne.symm
        simpa [h2] using separate B ((mem_insert.mp hB).resolve_left h2) meet
      have oldA := (mem_insert.mp hA).resolve_left h1
      by_cases h2 : B = edge a
      · subst B
        rw [inter_comm] at meet
        simpa [h1] using (separate A oldA meet).symm
      simpa [h1,h2] using good A oldA B ((mem_insert.mp hB).resolve_left h2) ne meet

private theorem painted_of_check {L : List ℕ} {z : ℕ} (ok : paints L z) :
    painted (sys L) := by
  obtain ⟨c, low, _, good⟩ := inkSound (show inkRow (L ++ inkOpen L) L.length z 0 from ok)
  rw [List.take_left] at low
  exact ⟨c, low, fun a ha b hb => good a (inkCover L ha) b (inkCover L hb)⟩

-- Candidate masks in increasing numerical order, with optional point
-- exclusions or compulsory points. The next family must stay linear.
private def candidates : List ℕ :=
  verts.flatMap fun k =>
  (verts.filter fun j => j < k).flatMap fun j =>
  (verts.filter fun i => i < j).map fun i => one i ||| (one j ||| one k)

private def thin (v : ℕ) : Bool :=
  let w := v % 4096
  w &&& (w - 1) == 0

private def choices (ban must : ℕ) (L : List ℕ) : List ℕ :=
  (candidates.filter fun a => (a &&& ban) % 4096 == 0 &&
    (a &&& must) % 4096 == must % 4096).filter fun a =>
      L.all fun b => thin (a &&& b)

private def bDense (L : List ℕ) : Bool :=
  verts.all fun i =>
    let k := (L.filter fun a => a.testBit i.val).length
    k == 0 || 3 ≤ k

-- A 58-bit transition word stores the twelve images, four bits per
-- vertex, followed by a ten-bit index into the successor catalog.
private def point (p : ℕ) (i : V) : V :=
  ⟨((p >>> (4 * i.val)) % 16) % 12, Nat.mod_lt _ (by decide)⟩

private def move (p a : ℕ) : ℕ :=
  (sel a).foldr (fun i z => one (point p i) ||| z) 0

private def lookupRow (R : Groups) (j : ℕ) : Option ℕ :=
  (R[j / 32]?.getD [])[j % 32]?

private def related (n fix : ℕ) (L : List ℕ) (R : Groups) (a z : ℕ) : Bool :=
  match lookupRow R (z >>> 48) with
  | none => false
  | some b =>
    let T := (a :: L).map (move z)
    let K := unpack (n+1) b
    (move z 4095 == 4095) && ((sel fix).all fun i => point z i == i) &&
      (T.all fun x => K.contains x) && (K.all fun x => T.contains x)

private def grows (n fix : ℕ) (L : List ℕ) (R : Groups) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: A, z => related n fix L R a (z % 288230376151711744) &&
      grows n fix L R A (z >>> 58)

private def steps (n fix ban must : ℕ) (strict : Bool) (R : Groups) (u z : ℕ) : Bool :=
  let L := unpack n u
  if strict && !bDense L then true else grows n fix L R (choices ban must L) z

private def colors (n u z : ℕ) : Bool := paints (unpack n u) z

private def audit (S Z : List ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  S.length == Z.length && (S.zip Z).all fun r => f r.1 r.2

private def Checked (S : Groups) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ u ∈ S.flatten, ∃ z, f u z

private def pages (f : ℕ → ℕ → Bool) : Groups → Groups → Prop
  | [], [] => True
  | S :: U, Z :: W => audit S Z f ∧ pages f U W
  | _, _ => False

private theorem passPage {f : ℕ → ℕ → Bool} {S Z : List ℕ} {U W : Groups}
    (h : audit S Z f) (q : pages f U W) : pages f (S :: U) (Z :: W) := ⟨h, q⟩
private theorem audit_sound {S Z : List ℕ} {f : ℕ → ℕ → Bool}
    (h : audit S Z f) (L : ℕ) (hl : L ∈ S) : ∃ z, f L z := by
  simp only [audit, Bool.and_eq_true, List.all_eq_true] at h
  have he : S.length = Z.length := eq_of_beq h.1
  have hm : L ∈ (S.zip Z).map Prod.fst := by rw [List.map_fst_zip he.le]; exact hl
  obtain ⟨⟨_, z⟩, hz, rfl⟩ := List.mem_map.mp hm
  exact ⟨z, h.2 _ hz⟩

private theorem all_pages {S Z : Groups} {f : ℕ → ℕ → Bool} (h : pages f S Z) :
    Checked S f := by
  intro u hu
  induction S generalizing Z with
  | nil => simp at hu
  | cons L S ih =>
    cases Z with
    | nil => exact False.elim h
    | cons M Z =>
      rw [pages] at h
      rcases List.mem_append.mp (show u ∈ L ++ S.flatten by simpa using hu) with hm | ht
      · exact audit_sound h.1 u hm
      exact ih h.2 ht

private def represented (fix : Block) (G : Family) (n : ℕ) (S : Groups) : Prop :=
  ∃ b ∈ S.flatten, ∃ e : Equiv.Perm V, (∀ i ∈ fix, e i = i) ∧
    G.image (Finset.map e.toEmbedding) = sys (unpack n b)
private def Branch (u : V) (n : ℕ) (R S : Groups) : Prop :=
  ∀ (G : Family) (a : Block), a.card = 3 → u ∈ a → a ∉ G → linear (insert a G) →
      represented center G n R → represented center (insert a G) (n+1) S
private def Done (n : ℕ) (S : Groups) : Prop :=
  ∀ G, represented center G n S → painted G

private structure Chain where
  b : ℕ → Groups
  seed : represented center {center} 1 (b 0)
  step : ∀ i : ℕ, i < 11 →
    Branch (if i < 4 then 0 else if i < 8 then 1 else 2) (i+1) (b i) (b (i+1))
  done : Done 12 (b 11)

private theorem encoded_triple (A : Block) (h : A.card = 3) :
    ∃ a ∈ candidates, edge a = A := by
  let f := A.orderEmbOfFin h
  have hij : f 0 < f 1 := f.strictMono (by decide)
  have hjk : f 1 < f 2 := f.strictMono (by decide)
  refine ⟨one (f 0) ||| (one (f 1) ||| one (f 2)), ?_, ?_⟩
  · refine List.mem_flatMap.mpr ⟨f 2, vmem _,
      List.mem_flatMap.mpr ⟨f 1, List.mem_filter.mpr ⟨vmem _, decide_eq_true hjk⟩,
      List.mem_map.mpr ⟨f 0, List.mem_filter.mpr ⟨vmem _, decide_eq_true hij⟩, rfl⟩⟩⟩
  have he : univ.image f = A := A.image_orderEmbOfFin_univ h
  rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide,
    Finset.image_insert, Finset.image_insert, Finset.image_singleton] at he
  have hone : edge (one (f 2)) = {f 2} := by simpa [eempty] using eadd 0 (f 2)
  rw [eadd, eadd, hone, he]

private theorem smem {A : Finset (Fin 12)} {L : List ℕ} :
    A ∈ sys L ↔ ∃ a ∈ L, edge a = A := by simp [sys]

private theorem edge_same_bits {a b : ℕ} (h : edge a = edge b) : a % 4096 = b % 4096 := by
  change a % (2^12) = b % (2^12)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 12
  · have he : a.testBit i = b.testBit i := by
      apply Bool.eq_iff_iff.mpr
      change a.testBit (⟨i,hi⟩ : V).val = true ↔ b.testBit (⟨i,hi⟩ : V).val = true
      rw [← emem, ← emem, h]
    rw [he]
  · simp [hi]

private theorem thin_ok (v : ℕ) (h : (edge v).card ≤ 1) : thin v := by
  unfold thin
  by_cases hz : (edge v).card = 0
  · have hv : v % 4096 = 0 :=
      edge_same_bits ((Finset.card_eq_zero.mp hz).trans eempty.symm)
    simp [hv]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show (edge v).card = 1 by omega)
  have hone : edge (one i) = {i} := by simpa [eempty] using eadd 0 i
  have hlt : one i < 4096 := Nat.pow_lt_pow_right (by decide : 1 < 2) i.isLt
  have hv : v % 4096 = 2^i.val :=
    (edge_same_bits (hi.trans hone.symm)).trans (Nat.mod_eq_of_lt hlt)
  simp [hv]

private theorem testmove (p a : ℕ) (i : Fin 12) :
    (move p a).testBit i.val ↔ ∃ j ∈ sel a, point p j = i := by
  unfold move
  generalize sel a = S
  induction S with
  | nil => simp
  | cons j S ih =>
    have hbit : (one (point p j)).testBit i.val = true ↔ point p j = i := by
      simp [one, Nat.testBit_two_pow, Fin.ext_iff]
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, hbit, List.mem_cons]
    constructor
    · rintro (h | ⟨k, hk, he⟩)
      · exact ⟨j, Or.inl rfl, h⟩
      · exact ⟨k, Or.inr hk, he⟩
    · rintro ⟨k, rfl | hk, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨k, hk, he⟩

private theorem moved (p : ℕ) (e : Equiv.Perm (Fin 12)) (he : ∀ i, e i = point p i)
    (a : ℕ) : edge (move p a) = (edge a).map e.toEmbedding := by
  ext i
  rw [emem, testmove, Finset.mem_map]
  simp only [edge, List.mem_toFinset, Equiv.toEmbedding_apply, he]


private theorem cons_sys (a : ℕ) (L : List ℕ) : sys (a :: L) = insert (edge a) (sys L) := by
  simp [sys]

private theorem lookup {n fix : ℕ} {L : List ℕ} {R : Groups} {C : List ℕ} {z a : ℕ}
    (h : grows n fix L R C z) (ha : a ∈ C) : ∃ p, related n fix L R a p := by
  induction C generalizing z with
  | nil => simp at ha
  | cons b C ih =>
    simp only [grows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ht
    · exact ⟨_, h.1⟩
    exact ih h.2 ht


private theorem entry_mem {α : Type} {L : List α} {i : ℕ} {a : α} (h : L[i]? = some a) :
    a ∈ L := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.getElem_mem _

private theorem row_mem {R : Groups} {j : ℕ} {K : ℕ} (h : lookupRow R j = some K) :
    K ∈ R.flatten := by
  unfold lookupRow at h
  cases hf : R[j / 32]? with
  | none => rw [hf] at h; simp at h
  | some S =>
    rw [hf] at h
    exact List.mem_flatten.mpr ⟨S, entry_mem hf, entry_mem (L := S) (i := j % 32) h⟩

private theorem maps_twice {F : Finset (Finset (Fin 12))} (e d : Equiv.Perm (Fin 12)) :
    F.image (Finset.map (e.trans d).toEmbedding) =
    (F.image (Finset.map e.toEmbedding)).image (Finset.map d.toEmbedding) := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun A _ => (Finset.map_map e.toEmbedding d.toEmbedding A).symm)

private theorem pullback {F : Finset (Finset (Fin 12))} (e : Equiv.Perm (Fin 12))
    (hp : painted (F.image (Finset.map e.toEmbedding))) : painted F := by
  let L := F.image (Finset.map e.toEmbedding)
  obtain ⟨c, htr, hc⟩ := hp
  have hmem (A : Finset (Fin 12))
      (ha : A ∈ F ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a)) :
      A.map e.toEmbedding ∈ L ∪ ((univ.powersetCard 2).filter fun z => ∀ a ∈ L, ¬ z ⊆ a) := by
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp ha).2⟩, ?_⟩)
    intro B hB hsub
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    exact hn b hb (Finset.map_subset_map.mp hsub)
  refine ⟨fun A => c (A.map e.toEmbedding), fun A hA => htr _ (mem_image_of_mem _ hA), ?_⟩
  intro A ha B hb hne hmeet
  refine hc _ (hmem A ha) _ (hmem B hb) (fun h => hne (Finset.map_injective _ h)) ?_
  rw [← Finset.map_inter]
  exact hmeet.map

private theorem dense_ok {L : List ℕ} (h : dense (sys L)) : bDense L := by
  apply List.all_eq_true.mpr
  intro i _
  let T := L.filter fun a => a.testBit i.val
  change (T.length == 0 || decide (3 ≤ T.length)) = true
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases hz : T = []
  · left; rw [hz]; rfl
  right
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil T hz
  obtain ⟨hal, hai⟩ := List.mem_filter.mp ha
  have hd := h i (Finset.mem_biUnion.mpr ⟨edge a,
      smem.mpr ⟨a, hal, rfl⟩, emem.mpr hai⟩)
  have hs : (sys L).filter (fun b => i ∈ b) ⊆ sys T := by
    intro B hB
    obtain ⟨hb, hi⟩ := Finset.mem_filter.mp hB
    obtain ⟨b, hbl, rfl⟩ := smem.mp hb
    exact smem.mpr ⟨b, List.mem_filter.mpr ⟨hbl, emem.mp hi⟩, rfl⟩
  have hc : (sys T).card ≤ T.length := by
    simpa only [sys, List.length_map] using List.toFinset_card_le (l := T.map edge)
  exact hd.trans ((Finset.card_le_card hs).trans hc)

-- A successful lookup certifies an actual permutation, agreement on all
-- prescribed fixed vertices, and an equality of the two block families.
private theorem expands {S R : Groups} {n fix ban must : ℕ} {strict : Bool}
    (h : Checked S (steps n fix ban must strict R)) (u : ℕ) (hu : u ∈ S.flatten)
    (dn : strict = true → dense (sys (unpack n u)))
    (a : ℕ) (ha : a ∈ choices ban must (unpack n u)) :
    represented (edge fix) (sys (a :: unpack n u)) (n+1) R := by
  let L := unpack n u
  obtain ⟨z, hz⟩ := h u hu
  have hh : (strict && !bDense L) = false := by
    by_cases hd : strict = true
    · have hq : bDense L := dense_ok (dn hd)
      simp [hq]
    simp [hd]
  unfold steps at hz
  change (if strict && !bDense L then true else
    grows n fix L R (choices ban must L) z) = true at hz
  rw [hh, if_neg (by decide)] at hz
  obtain ⟨p, hr⟩ := lookup hz ha
  let M := (a :: L).map (move p)
  unfold related at hr
  split at hr
  · contradiction
  rename_i b hrow
  let K := unpack (n+1) b
  have hb : b ∈ R.flatten := row_mem hrow
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hr
  obtain ⟨⟨⟨hinv, hj⟩, hmk⟩, hkm⟩ := hr
  have hi : Function.Surjective (point p) := by
    intro i
    have he : i ∈ edge (move p 4095) := by
      rw [eq_of_beq hinv, show edge 4095 = univ by decide]
      exact Finset.mem_univ _
    obtain ⟨a, _, ha⟩ := (testmove p 4095 i).mp (emem.mp he)
    exact ⟨a, ha⟩
  let e := Equiv.ofBijective (point p) (Finite.surjective_iff_bijective.mp hi)
  refine ⟨b, hb, e, ?_, ?_⟩
  · intro i hi
    exact eq_of_beq (hj i (List.mem_toFinset.mp hi))
  have he : sys M = sys K := by
    ext A
    rw [smem, smem]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hmk b hb, h⟩, fun ⟨b, hb, h⟩ => ⟨b, hkm b hb, h⟩⟩
  change (sys (a :: L)).image (Finset.map e.toEmbedding) = sys K
  rw [← he]
  ext A
  rw [Finset.mem_image, smem]
  constructor
  · rintro ⟨B, hb, rfl⟩
    obtain ⟨b, hbm, rfl⟩ := smem.mp hb
    exact ⟨move p b, List.mem_map.mpr ⟨b, hbm, rfl⟩, moved p e (fun _ => rfl) b⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb
    exact ⟨edge c, smem.mpr ⟨c, hcm, rfl⟩, (moved p e (fun _ => rfl) c).symm⟩

private theorem extend {F : Family} {n fix ban must : ℕ} {S R : Groups}
    {strict : Bool} (test : Checked S (steps n fix ban must strict R))
    (prev : represented (edge fix) F n S) (dn : strict = true → dense F)
    (hb : edge ban ⊆ edge fix) (hm : edge must ⊆ edge fix)
    (X : Block) (hx : X.card = 3) (hd : Disjoint X (edge ban))
    (hu : edge must ⊆ X) (hlin : ∀ Y ∈ F, (X ∩ Y).card ≤ 1) :
    represented (edge fix) (insert X F) (n+1) R := by
  obtain ⟨b, hbs, e, he, hform⟩ := prev
  let L := unpack n b
  obtain ⟨a, ha, hA⟩ := encoded_triple (X.map e.toEmbedding) (by rw [card_map, hx])
  have ht : (insert X F).image (Finset.map e.toEmbedding) = sys (a :: L) := by
    rw [cons_sys, hA, Finset.image_insert, hform]
  have hdis : edge (a &&& ban) = edge 0 := by
    rw [einter, hA, eempty, ← disjoint_iff_inter_eq_empty]
    apply Finset.disjoint_left.mpr
    intro i hi hib
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
    have hji' : j = i := e.injective (hji.trans (he i (hb hib)).symm)
    exact Finset.disjoint_left.mp hd (hji' ▸ hj) hib
  have hreq : edge (a &&& must) = edge must := by
    rw [einter, hA]
    apply Finset.inter_eq_right.mpr
    intro i hi
    exact mem_map.mpr ⟨i, hu hi, he i (hm hi)⟩
  have hel : a ∈ choices ban must L := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ha, (Bool.and_eq_true _ _).mpr
      ⟨beq_iff_eq.mpr (edge_same_bits hdis), beq_iff_eq.mpr (edge_same_bits hreq)⟩⟩,
        List.all_eq_true.mpr ?_⟩
    intro c hc
    apply thin_ok
    have hB : edge c ∈ sys L := smem.mpr ⟨c, hc, rfl⟩
    rw [← hform] at hB
    obtain ⟨Y, hY, hY'⟩ := Finset.mem_image.mp hB
    rw [einter, hA, ← hY', ← Finset.map_inter, Finset.card_map]
    exact hlin Y hY
  have hdense : strict = true → dense (sys (unpack n b)) := by
    intro hs
    rw [← hform]
    exact map_dense e (dn hs)
  obtain ⟨b', hb', d, hd, hbd⟩ := expands test b hbs hdense a hel
  refine ⟨b', hb', e.trans d, ?_, ?_⟩
  · intro i hi
    rw [Equiv.trans_apply, he i hi, hd i hi]
  rw [maps_twice, ht, hbd]

private theorem solved {fix : Block} {F : Family} {n : ℕ} {S : Groups}
    (prev : represented fix F n S) (hc : Checked S (colors n)) : painted F := by
  obtain ⟨b, hb, e, _, he⟩ := prev
  obtain ⟨t, ht⟩ := hc b hb
  apply pullback e
  rw [he]
  exact painted_of_check ht

-- Add k unordered triples to a fixed base family, allowing the catalog
-- to change representatives by permutations fixing the excluded points.
private def stage (fix m : ℕ) (K : Family) (k : ℕ) (S : Groups) : Prop :=
  ∀ H : Family, H.card = k → (∀ x ∈ H, x.card = 3 ∧ Disjoint x (edge fix) ∧ x ∉ K) →
    linear (K ∪ H) → represented (edge fix) (K ∪ H) (m+k) S

private theorem start {fix m : ℕ} {K : Family} {S : Groups}
    (prev : represented (edge fix) K m S) : stage fix m K 0 S := by
  intro H h _ _
  simpa only [Finset.card_eq_zero.mp h, Finset.union_empty, Nat.add_zero] using prev

private theorem base (fix : ℕ) : stage fix 0 ∅ 0 [[0]] := by
  apply start
  refine ⟨0, by simp, Equiv.refl V, fun _ _ => rfl, ?_⟩
  simp [sys, unpack]

private theorem advance {fix m : ℕ} {K : Family} {k : ℕ} {S R : Groups} {strict : Bool}
    (prev : stage fix m K k S) (test : Checked S (steps (m+k) fix fix 0 strict R))
    (dn : strict = true → k = 0 ∧ dense K) : stage fix m K (k+1) R := by
  intro H hcard h hl
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  have hs : K ∪ H.erase x ⊆ K ∪ H :=
    Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)
  have hecard : (H.erase x).card = k := by
    rw [Finset.card_erase_of_mem hx, hcard, Nat.add_sub_cancel]
  have hp := prev (H.erase x) hecard
    (fun y hy => h y (Finset.mem_of_mem_erase hy))
    (fun a ha b hb => hl a (hs ha) b (hs hb))
  obtain ⟨h3, hu, hn⟩ := h x hx
  have hlin (y : Block) (hy : y ∈ K ∪ H.erase x) : (x ∩ y).card ≤ 1 := by
    apply hl x (Finset.mem_union_right _ hx) y (hs hy)
    rintro rfl
    exact (Finset.mem_union.mp hy).elim hn (Finset.notMem_erase _ _)
  have hd : strict = true → dense (K ∪ H.erase x) := by
    intro ht
    obtain ⟨hk, hd⟩ := dn ht
    rw [Finset.card_eq_zero.mp (hecard.trans hk), Finset.union_empty]
    exact hd
  have he := extend test hp hd (Subset.refl _) (by simp [eempty]) x h3 hu
    (by simp [eempty]) hlin
  rw [← Finset.union_insert, Finset.insert_erase hx] at he
  exact he

private theorem inside {P : Family} {n m fix : ℕ} {S : Groups}
    (q : stage fix 0 ∅ m S) (hf : edge fix = (leftPart n)ᶜ)
    (tri : triple P) (lin : linear P) (hs : P.biUnion id = leftPart n) (hc : P.card = m) :
    stage 0 m P 0 S := by
  have hp (x : Block) (hx : x ∈ P) : x.card = 3 ∧ Disjoint x (edge fix) ∧ x ∉ (∅ : Family) := by
    refine ⟨tri x hx, ?_, by simp⟩
    rw [hf, ← hs]
    exact Finset.disjoint_left.mpr fun v hv hv' => Finset.mem_compl.mp hv'
      (Finset.mem_biUnion.mpr ⟨x, hx, hv⟩)
  have hr := q P hc hp (by simpa only [empty_union] using lin)
  rw [empty_union, Nat.zero_add] at hr
  obtain ⟨b, hb, e, _, he⟩ := hr
  apply start
  exact ⟨b, hb, e, by simp [eempty], he⟩

private theorem conclude {P Q : Family} {m j : ℕ} {S : Groups}
    (s : stage 0 m P j S) (c : Checked S (colors (m+j))) (h : Q.card = j)
    (tri : triple (P ∪ Q)) (lin : linear (P ∪ Q)) (dj : Disjoint P Q) :
    painted (P ∪ Q) := by
  apply solved (fix := edge 0) _ c
  exact s Q h (fun x hx => ⟨tri x (mem_union_right _ hx), by simp [eempty],
    fun hm => Finset.disjoint_left.mp dj hm hx⟩) lin

private theorem branch {u : V} {must n : ℕ} {S R : Groups} (hu : edge must = {u})
    (hc : u ∈ center) (test : Checked S (steps n 7 0 must false R)) : Branch u n S R := by
  intro G a hs ha hn hl prev
  have e7 : edge 7 = center := by decide
  rw [← e7] at prev ⊢
  refine extend test prev (by simp) (by simp [eempty]) (by simp [e7, hu, hc])
    a hs (by simp [eempty]) (by simp [hu, ha]) ?_
  intro b hb
  exact hl a (mem_insert_self _ _) b (mem_insert_of_mem hb) (fun h => hn (h ▸ hb))

/- Insert the triples through one specified vertex of the center. The subset
   induction makes the argument independent of the order within a group. -/
private theorem growStar (p : Chain) {K B A : Family} (tri : triple K) (lin : linear K)
    (m : ℕ) (x : V) (hd : Disjoint A B) (sub : B ∪ A ⊆ K) (star : ∀ a ∈ A, x ∈ a)
    (slots : ∀ i < A.card, m+i < 11 ∧
      (if m+i < 4 then (0 : V) else if m+i < 8 then 1 else 2) = x)
    (seed : represented center B (m+1) (p.b m)) :
    represented center (B ∪ A) (m+A.card+1) (p.b (m+A.card)) := by
  have part : ∀ Y ⊆ A, represented center (B ∪ Y) (m+Y.card+1) (p.b (m+Y.card)) := by
    intro Y
    induction Y using Finset.induction_on with
    | empty => intro _; simpa using seed
    | @insert a Y ha ih =>
      intro h
      obtain ⟨haA, hY⟩ := insert_subset_iff.mp h
      obtain ⟨bound, label⟩ := slots Y.card
        (card_lt_card ((ssubset_iff_of_subset hY).mpr ⟨a,haA,ha⟩))
      have hn : a ∉ B ∪ Y :=
        fun hv => ha ((mem_union.mp hv).resolve_left (Finset.disjoint_left.mp hd haA))
      have hs : insert a (B ∪ Y) ⊆ K := by
        rw [← union_insert]
        exact (union_subset_union_right h).trans sub
      have hl : linear (insert a (B ∪ Y)) :=
        fun b hb c hc hbc => lin b (hs hb) c (hs hc) hbc
      have st := p.step (m+Y.card) bound
      rw [label] at st
      rw [card_insert_of_notMem ha, union_insert]
      exact st _ _ (tri a (hs (mem_insert_self _ _))) (star a haA) hn hl (ih hY)
  exact part A (Finset.Subset.refl _)

private theorem finishStars (p : Chain) {A B C : Family} (h : Ordered A B C)
    (tri : triple (layers A B C)) (lin : linear (layers A B C)) :
    painted (layers A B C) := by
  have avoid := h.noCenter
  simp only [mem_union, not_or] at avoid
  have ha : Disjoint A {center} := disjoint_singleton_right.mpr avoid.1.1
  have hb : Disjoint B (insert center A) := disjoint_insert_right.mpr ⟨avoid.1.2,h.apart.1.symm⟩
  have hc : Disjoint C (insert center (A ∪ B)) :=
    disjoint_insert_right.mpr ⟨avoid.2,h.apart.2.symm⟩
  have sc : insert center (A ∪ B) ∪ C = layers A B C := by rw [insert_union]; rfl
  have sb : insert center A ∪ B ⊆ layers A B C := by
    rw [← sc, insert_union]
    exact subset_union_left
  have sa : {center} ∪ A ⊆ layers A B C := by
    rw [singleton_union]
    exact subset_union_left.trans sb
  have ra := growStar p tri lin 0 0 ha sa h.starA (by
    rw [h.countA]
    intro i hi
    exact ⟨by omega, if_pos (by omega)⟩) p.seed
  rw [h.countA, singleton_union] at ra
  have rb := growStar p tri lin 4 1 hb sb h.starB (by
    rw [h.countB]
    intro i hi
    exact ⟨by omega, by rw [if_neg (by omega), if_pos (by omega)]⟩) ra
  rw [h.countB, insert_union] at rb
  have rc := growStar p tri lin 8 2 hc sc.subset h.starC (by
    rw [h.countC]
    intro i hi
    exact ⟨by omega, by rw [if_neg (by omega), if_neg (by omega)]⟩) rb
  rw [h.countC, sc] at rc
  exact p.done _ rc

private def S_C1 : Groups := [[0xc01007]]
private def S_C2 : Groups := [[0xc01301007]]
private def S_C3 : Groups := [[0xc013010c1007]]
private def S_C4 : Groups := [[0xc013010c1031007]]
private def S_C5 : Groups := [[0xc02601181061019007,0xc02a015010c1031007]]
private def S_C6 : Groups := [[0xc02601302181061019007,0xc02481302241121019007,0xc01a025023010c1031007,0xc01a02502281141031007,0xc02881441302221111007]]
private def S_C7 : Groups := [[0xc026013021810c2061019007,0x842601502282181061019007,0xc01a024823011420c1031007,0xc026013021210c2091049007,0x902601482242121091049007,0xc01a025023010c20a1051007,0xc02a015012821420a1051007]]
private def S_C8 : Groups := [[0xc026013021810c2061032019007,0xc026012121811420a2061019007,0x8126015022421810a2061019007,0xc01a025023010c10a2052031007,0xc01a024823011220c1052031007]]
private def S_C9 : Groups := [[0xc0460150228218106105202a019007,0xc0490260128218106105202a019007,0xa0260450128118206105202a019007,0x88260450130228106105202a019007,0xc04a0260118114209206102a019007,0xc0460150224218109206102a019007,0xc0490260124218109206102a019007,0x90260450128124209206102a019007,0x84260450130228109206102a019007,0x88260450128124211206102a019007,0xc04a026015021810c2061032019007,0xc026045013022810c2061032019007,0xc04902601482242181061032019007,0xc02604501281242182061032019007,0x902604501482281242061032019007,0x842604501482302281061032019007,0xc049026014822421410a1032019007,0xc049026014822221410a1052019007,0x84260450128122211208a061019007,0xc02604501281242122092061019007,0x902604501442281222092061019007,0x842604501422302281092061019007,0xc026045012812421120a2061019007,0xc04a026014121811420a2061019007,0xc026045012812121420a2061019007,0xc049026014122421810a2061019007,0xc048126015022421810a2061019007,0x9026045014422812120a2061019007,0x9026045014122812420a2061019007,0x8426045014123022810a2061019007,0x8126045014423022810a2061019007,0x842604501422281212182061019007],
  [0x812604501442281222182061019007,0xc049026014822121410a1062019007,0xa026045012811420a205102901a007,0x84260450128122218205102901a007,0x84260450128122211208a051029007,0x84260450128122210a092051029007,0xc026045013022090c10a2052031007,0xc04a025024093010c10a2052031007,0xc04a019026025010c10a2052031007,0xc04a025024092811410a2052031007,0xc026045012822091220c1052031007,0xa026045014822091220c1052031007,0xc04a018826025011220c1052031007,0x8826045014422222091120c1031007,0x8826045014222422091120c1031007,0xc04a018825014422221120c1031007,0x9026045014822422090a1051032007,0x8826045014423022090a1051032007,0xc04a018825014423020a1051032007,0xc04a018825014422221120a1051007,0xc04a018425014822221120a1051007,0x882604501442222209112091061007]]
private def S_C10 : Groups := [[0x90260148430428218106105202a019007,0xc0460150230428218106105202a019007,0xc0490260130428218106105202a019007,0xa0490260150428218106105202a019007,0xa0488260150430218106105202a019007,0xa0290460448130118206105202a019007,0xa026015042841821410a105202a019007,0x9026014843042821410a105202a019007,0xa025044413012841820a105202a019007,0xc0460248130424118212105202a019007,0xc04a0248130424118212105202a019007,0xa0290460448124118212105202a019007,0xc0460244130428118212105202a019007,0xa0488250448130224112105202a019007,0xc04a0260130418114209206102a019007,0xa0290460448130114209206102a019007,0xc0460150230424218109206102a019007,0xc0490260130424218109206102a019007,0xa0490260150424218109206102a019007,0xa0484260150430218109206102a019007,0x9026015042842421410a109202a019007,0x9026014843042421410a109202a019007,0x8426015043022841410a109202a019007,0xa026044413011841420a109202a019007,0xa025044413012841420a109202a019007,0xa026015042841421210c109202a019007,0x9026015042842421210c109202a019007,0x9026014843042421210c109202a019007,0x8426015043022841210c109202a019007,0xc04a0248130424114212109202a019007,0xa0290460448124114212109202a019007,0xa0484250448130224112109202a019007],
  [0xa0484250448130222114109202a019007,0xa026015042841411120c20a102a019007,0xa026044413011841120c20a102a019007,0xa025044413012841120c20a102a019007,0x9026015042842121410c20a102a019007,0x9026014843042121410c20a102a019007,0x8126015043022841410c20a102a019007,0x8826044413012421841120a102a019007,0x8426044413012821841120a102a019007,0x8426015042842121821410a102a019007,0x8126015042842421821410a102a019007,0x8826044413012121841420a102a019007,0x8126044413012821841420a102a019007,0x8426015042842121821210c102a019007,0x8126015042842421821210c102a019007,0xc046024813042411211120c202a019007,0xc04a024813042411211120c202a019007,0xa029046044812411211120c202a019007,0xa048125044813022411210c202a019007,0xc0448144230428224112111202a019007,0xc0484248130428224112111202a019007,0xa0484250448128224112111202a019007,0xa0488250448124222114111202a019007,0xa0484250448128222114111202a019007,0xc0448242130428124214111202a019007,0xc0488248130424121214212102a019007,0xa0488250448124121214212102a019007,0xc0448141230428224114212102a019007,0xc0481248130428224114212102a019007,0xa0481250448128224114212102a019007,0xc0448144230424121218212102a019007,0xc0484248130424121218212102a019007],
  [0xa0484250448124121218212102a019007,0xa0484250448122121218214102a019007,0xa0481250448124222118214102a019007,0xc0442141230428124218214102a019007,0xc026015043022841810c2061032019007,0xc02a046015043021810c2061032019007,0xc02a04601504282181142061032019007,0xc04902601482304242181061032019007,0xc04882601502304242181061032019007,0xc04902601442304282181061032019007,0x842601502484304282181061032019007,0xc04842601502304282181061032019007,0xc026015043022841410c20a1032019007,0xc026015042842421821410a1032019007,0xc026014843042421821410a1032019007,0x9026015044822842421410a1032019007,0x8426015024843042821410a1032019007,0x9026015044822842421210c1032019007,0xc02a045044813022411210c2032019007,0xc02a04504481282241142121032019007,0xc04882602481304241142121032019007,0xc04882602441304281142121032019007,0xc02a04504481242221182141032019007,0xc02a04504421281242182141032019007,0xc04882602441304221181142032019007,0xc04882602421304241181142032019007,0xa026044413011841220a109204a019007,0xa025044413012841220a109204a019007,0x8826044413012221841120a104a019007,0x8226044413012821841120a104a019007,0x8826044413012121841220a104a019007,0x8126044413012821841220a104a019007],
  [0xc046024813042411211120a204a019007,0xc04a024813042411211120a204a019007,0xa029046044812411211120a204a019007,0xa048125044813022411210a204a019007,0xc02a045044813022411210a2052019007,0x84260150428422218111208a061019007,0xc0460144230422218111208a061019007,0xc0484260130422218111208a061019007,0xa0484260150422218111208a061019007,0xa0484250448130122211208a061019007,0x84260150428421218112208a061019007,0xc0460144230421218112208a061019007,0xc0484260130421218112208a061019007,0xa0484260150421218112208a061019007,0xc0460141230424218112208a061019007,0xa0484250448130121212208a061019007,0xc02601504284242181122092061019007,0xc02601484304242181122092061019007,0xc02a04601504242181122092061019007,0x842602501484304281122092061019007,0xc04902601442304222181092061019007,0xc04842601502304222181092061019007,0x84260150428421218110a0a2061019007,0xc02a046015042421811120a2061019007,0xc026015042842121811420a2061019007,0xc02a046015042121811420a2061019007,0x8126025014843042811420a2061019007,0xc049026014423042121810a2061019007,0xc048426015023042121810a2061019007,0xc049026014123042421810a2061019007,0xc048126015023042421810a2061019007,0xc04882601442304222181112061019007],
  [0xc04842601482304222181112061019007,0xc04842601422304282181112061019007,0xc04882601442304212181122061019007,0xc04842601482304212181122061019007,0xc04882601412304242181122061019007,0xc04812601482304242181122061019007,0xc04842601412304282181122061019007,0xc04812601442304282181122061019007,0xa026015042841411120a108a062019007,0xa026044413011841120a108a062019007,0xa025044413012841120a108a062019007,0x9026015042842121410a108a062019007,0x9026014843042121410a108a062019007,0x8126015043022841410a108a062019007,0xc0460248130424112111208a062019007,0xc04a0248130424112111208a062019007,0xa0290460448124112111208a062019007,0xa0481250448130224112108a062019007,0xc026015043022841410a1092062019007,0xc02a04504481302241121092062019007,0x88260444130121218410a0a1062019007,0x81260444130128218410a0a1062019007,0x81260150428420a1821410a1062019007,0xc026015042842121821410a1062019007,0x9026015044822842121410a1062019007,0x8126015024843042821410a1062019007,0xc0488248130424121212110a062019007,0xa0488250448124121212110a062019007,0xc0448244130428121212110a062019007,0xc0448141230428224112110a062019007,0xc0481248130428224112110a062019007,0xa0481250448128224112110a062019007],
  [0xc02a04504481282241121112062019007,0xc04882602481304241121112062019007,0xc04882602441304281121112062019007,0xc02a04504441282221181112062019007,0xc04882602441304221181112062019007,0xa0481250448124120a182121062019007,0xc0444141230428120a182121062019007,0xc02a04504481241212182121062019007,0xc02a04504441281212182121062019007,0xc04812602481304241182121062019007,0xc04812602441304281182121062019007,0x8426015042842221411120a108a019007,0x8426044413012221841120a108a019007,0x8226044413012421841120a108a019007,0x8426015042842121411220a108a019007,0x8126015042842421411220a108a019007,0x8426044413012121841220a108a019007,0x8126044413012421841220a108a019007,0x8226044413012121841420a108a019007,0x8126044413012221841420a108a019007,0x8426015042842221211120c108a019007,0xc0484248130424122212111208a019007,0xa0484250448124122212111208a019007,0xc0481248130424122214212108a019007,0xa0481250448124122214212108a019007,0xa0484250448122121214112208a019007,0xc026015042842421411220a1092019007,0xc026014843042421411220a1092019007,0x9026015044422842221410a1092019007,0x8426015024843042221410a1092019007,0x9026015044222842421410a1092019007,0x8426015024843042221210c1092019007],
  [0x81260150428422214110a0c20a1019007,0x82260444130121218410a0c20a1019007,0x81260444130122218410a0c20a1019007,0x81260150428420a1411220c20a1019007,0xc026015042842121411220c20a1019007,0x81260444130120a1841220c20a1019007,0x9026015044222842121410c20a1019007,0x9026014844223042121410c20a1019007,0x8126015024843042221410c20a1019007,0x8426015044222842121821410a1019007,0x8426014844223042121821410a1019007,0x8126015044422842221821410a1019007,0x8126014844423042221821410a1019007,0x84260150428421212110a0c10a2019007,0x8426015024843042121210c10a2019007,0xc0484248130424121212110a0a2019007,0xa0484250448124121212110a0a2019007,0xa0484250448122121214110a0a2019007,0xa0481250448124222114110a0a2019007,0xc0481248130424120a1421210a2019007,0xa0481250448124120a1421210a2019007,0xc04882481442304241222121112019007,0xc04882441422304281242121112019007,0xc04882441422304281212142121019007,0xc04882481412304241222142121019007,0xc04882441412304281222142121019007,0xc04812481442304241222182121019007,0xa026015042841811420a205102901a007,0x9026015042842421810a205102901a007,0x9026014843042421810a205102901a007,0x8426015043022841810a205102901a007,0xc0460148230424218112205102901a007],
  [0xc0488260130424218112205102901a007,0xa0488260150424218112205102901a007,0xc0460144230428218112205102901a007,0xc0484260130428218112205102901a007,0xa0484260150428218112205102901a007,0xa0488250448130124212205102901a007,0xa0484250448130128212205102901a007,0xa0484250448130122218205102901a007,0xa0250444128422118211108906201a007,0xa026044412211841421110a208901a007,0xa025044412842211421110a208901a007,0x8426044413022211841110a208901a007,0xa026044412111841421210a208901a007,0xa025044412842111421210a208901a007,0x8426044413022111841210a208901a007,0xa025044412842211221110c208901a007,0x8226044413022211841110c208901a007,0x8226044413022111841210c208901a007,0xa025044412842111221090c20a101a007,0x8226044413022111841090c20a101a007,0xa0250444128422118211108905202a007,0xc0484260130422218111208a049031007,0xa0484260150422218111208a049031007,0xa0484250448130122211208a049031007,0xc026015043022841410a2089052031007,0xc02601484304282141122089052031007,0xc02601504284222182141089052031007,0xc02601484304222182141089052031007,0x902601504482284222141089052031007,0x882601502484304222141089052031007,0x822601502484304282141089052031007,0xc02a046015043021090c10a2052031007],
  [0xc01a029046045023010c10a2052031007,0xc02a045044813022411090a2052031007,0xc029046044813022411090a2052031007,0xc049026024813042411090a2052031007,0xc01a029046045022811410a2052031007,0xc02a04504481282241122109052031007,0xc02904604481282241122109052031007,0xc04882602481304241122109052031007,0xc04882602441304281122109052031007,0xc02a04504481241222182109052031007,0xc02904604481241222182109052031007,0xc02a04504441281222182109052031007,0xc02904604441281222182109052031007,0xc04822602481304241182109052031007,0xc04822602441304281182109052031007,0xc04882502481304241222109052031007,0x904882604502481241222109052031007,0xc04902482441304281222109052031007,0xc04882502441304281222109052031007,0x904882604502441281222109052031007,0xc04902481422304282241109052031007,0xc04822502481304282241109052031007,0x904822604502481282241109052031007,0xc01a02904604482281141122052031007,0xc01a02904604482241181122052031007,0xc01a02904604422281182141052031007,0xc01a04882504422302281141052031007,0xc01904882604422302281141052031007,0xc02601504284242141122092089031007,0xc02601484304242141122092089031007,0x902601504442284222141092089031007,0x902601484442304222141092089031007],
  [0x842601502484304222141092089031007,0x822601502484304242141092089031007,0xc026015042842221411120c2089031007,0xc026014843042221411120c2089031007,0x9026015044222842121410c2089031007,0x8226015024843042121410c2089031007,0x882601504442284222141112089031007,0x842601504482284222141112089031007,0x882601484442304222141112089031007,0x822601504482284242141112089031007,0x842601504422284212182141089031007,0x822601504442284212182141089031007,0x822601484442304212182141089031007,0xc048826014423042221121090c1031007,0xc048826014223042421121090c1031007,0xc048826014223042121421090c1031007,0xc01a048825044423012221120c1031007,0xc01a048825044223012421120c1031007,0xc019048826044223012421120c1031007,0xc02a045044812412221121090c2031007,0xc029046044812412221121090c2031007,0xc048226024813042411121090c2031007,0xc049024814223042412121090c2031007,0xc048225024813042412121090c2031007,0x9048226045024812412121090c2031007,0xc01a029046044222811411120c2031007,0xc01a048225044123022811410c2031007,0xc04882481442304241222112109031007,0x904882604481442241222112109031007,0xc04822481442304282241112109031007,0x904822604481442282241112109031007,0xc04882441422304281242112109031007],
  [0xc04882481422304241212142109031007,0x904882604481422241212142109031007,0xc04882441422304281212142109031007,0x904822604482441281212142109031007,0xc04822481412304282241142109031007,0xc04822481442304241212182109031007,0xc01a04882504442281222141112031007,0xc01a04842504482281222141112031007,0xc01a04882504422281242141112031007,0xc01904882604422281242141112031007,0xc01a04822504412281242182141031007,0xa0250444128422118211108904a032007,0xc02a046015042821421090a1051032007,0xc049026014823042421090a1051032007,0xc048826015023042421090a1051032007,0xc02a019046045012821420a1051032007,0xc026044413022211841110c2089032007,0xc026044213022411841110c2089032007,0xc025044213022842411110c2089032007,0xc02604441282221184142111089032007,0xc02604421282241184142111089032007,0xc02484441304282221142111089032007,0x882602504441284221142111089032007,0x882602484441304221142111089032007,0xc02484421304282241142111089032007,0x842602504441284221182111089032007,0x842602484441304221182111089032007,0x842604482441302221184111089032007,0xc02a048815044413022211110c2032007,0xc04a028815024413042211110c2032007,0xa029048816045024412211110c2032007,0xc02a04881504441282221142111032007],
  [0xc02a04841504481282221142111032007,0xc02a04881504421282241142111032007,0xc02904881604421282241142111032007,0xc02a04821504411281242182141032007,0xa0260444122118412211109208904a007,0xa0250444128422112211109208904a007,0x82260444130222118411109208904a007,0x82260444130221118412109208904a007,0xa025044412842211121090a209104a007,0xa026044412091841211120a209104a007,0xa025044412842091211120a209104a007,0x8226044413022111841090a109204a007,0x8226044413022091841110a109204a007,0x82260444124222118411110a092089007,0x82260444124221118412110a092089007,0xc02604441242221184122111092089007,0xc02484441304242221122111092089007,0x842602504441284221122111092089007,0x842602484441304221122111092089007,0x82260444121120a184142121092089007,0xc02604441222211184142121092089007,0x842602504421284211141122092089007,0x842602504411284221141122092089007,0x84260444122121218411110a0a2089007,0xc026044412212121841221110c2089007,0xc024844413042212121221110c2089007,0x82260444121120a1841211120c2089007,0x842604482441221212184122111089007,0x842604482421241212184122111089007,0x882604441412242221184122111089007,0x842504482421284241212122111089007,0x82260444122121218414210909108a007],
  [0xc04881842482441304221212122111007,0xa04881842504482441221212122111007,0xc04881822482441304221212142111007,0xa04881822504482441242211121112007]]
private def S_C11 : Groups := [[0x9026015042822441810a406105202a019007,0x9026014443042821810a406105202a019007,0xc046015023042821810c406105202a019007,0xc049026013042821810c406105202a019007,0xa049026015042821810c406105202a019007,0x90260148428224418112406105202a019007,0xa0490260148428218114406105202a019007,0x90288460150428224418106105202a019007,0x90288460144430428218106105202a019007,0x84460150248430428218106105202a019007,0x90284460148430428218106105202a019007,0xa026015042841821410a106405202a019007,0x9026014843042821410a106405202a019007,0xa026015042241821410c40a105202a019007,0x9026015042822241410c40a105202a019007,0xa026014442841821411240a105202a019007,0x9026014842822441411240a105202a019007,0x9026014442822241841410a105202a019007,0x9026014443042821210c10a405202a019007,0x9026014442822241841210c105202a019007,0xc04a024213012841821440c105202a019007,0xa029044844213012441820c105202a019007,0xa029044444213012841820c105202a019007,0xa028445044213012841820c105202a019007,0xa029046044212811821410c405202a019007,0xa0290448442128124418214105202a019007,0xc04a026013041811420c409206102a019007,0xc046015023042421810c409206102a019007,0xc049026013042421810c409206102a019007,0xa049026015042421810c409206102a019007,0xa048426015043021810c409206102a019007,0xa0290460148424418114209206102a019007],
  [0xa0288460150424418114209206102a019007,0xa0290460144428418114209206102a019007,0xa0284460150428418114209206102a019007,0xa0288460144430418114209206102a019007,0xa0284460148430418114209206102a019007,0xc0460248130124418414209206102a019007,0xc0460150228424218114409206102a019007,0xc0490260128424218114409206102a019007,0xa0490260148424218114409206102a019007,0xc0460144230228418114409206102a019007,0xc0484260130228418114409206102a019007,0xa0484260148430218114409206102a019007,0x90284460150428424218109206102a019007,0x88460150244430424218109206102a019007,0x90288460144430424218109206102a019007,0x84460150248430424218109206102a019007,0x90284460148430424218109206102a019007,0x90484260148430224418109206102a019007,0x88484260150430224418109206102a019007,0x90484260144430228418109206102a019007,0x9026015042442121810c20a406102a019007,0x8126015043022441810c20a406102a019007,0x8126015042822441811420a406102a019007,0x9026014842442121811240c206102a019007,0x9026014842242121811440c206102a019007,0x9026014242842121811440c206102a019007,0xc049026012842121811440c206102a019007,0xa049026014842121811440c206102a019007,0x8126014243022841811440c206102a019007,0xc048126013022841811440c206102a019007,0x9028846015042442121810c206102a019007,0x9028446015042842121810c206102a019007],
  [0x9028846014443042121810c206102a019007,0x9028446014843042121810c206102a019007,0x9048126014843022441810c206102a019007,0x9048126014443022841810c206102a019007,0x8448126015043022841810c206102a019007,0x8126015042822241811420c406102a019007,0xa048126015042821811420c406102a019007,0x90481260148428224418114206102a019007,0x9026014843042121410c20a106402a019007,0x9026014842442121411240c20a102a019007,0x8126015042822441421210c10a402a019007,0xc048124213012822441841420c102a019007,0xa048125044212812421821410c402a019007,0xc026015043022441810c20a4061032019007,0xc026015042822441811420a4061032019007,0xc026014443042821811420a4061032019007,0xc026014243022841811440c2061032019007,0xc02a046014843021811440c2061032019007,0xc02a045014843022811440c2061032019007,0xc028446015043022841810c2061032019007,0xc02a045014443022811840c2061032019007,0xc026015042822241811420c4061032019007,0xc048426015023042821810c4061032019007,0xc02a04501484281242182144061032019007,0xc026044213012821841420c1064032019007,0xc04a026013041811220c409206104a019007,0xc046025013042811220c409206104a019007,0xc049026013042221810c409206104a019007,0xa049026015042221810c409206104a019007,0xa048226015043021810c409206104a019007,0xc04a0260128418114412209206104a019007,0xa0290460148424418112209206104a019007],
  [0xa0290460144428418112209206104a019007,0xa0284460150428418112209206104a019007,0xc0460250128124418412209206104a019007,0x90460250148428124412209206104a019007,0x84460250148430428112209206104a019007,0xc0490260128422218114409206104a019007,0xa0490260148422218114409206104a019007,0xc0482260130228418114409206104a019007,0xa0482260148430218114409206104a019007,0x90288460150424422218109206104a019007,0x90284460150428422218109206104a019007,0x90288460144430422218109206104a019007,0x90284460148430422218109206104a019007,0x90482260148430224418109206104a019007,0x88482260150430224418109206104a019007,0x90482260144430228418109206104a019007,0x84482260150430228418109206104a019007,0xc046025013042811120c40a206104a019007,0xc049026013042121810c40a206104a019007,0xa049026015042121810c40a206104a019007,0xa048126015043021810c40a206104a019007,0xa029046014842441811120a206104a019007,0xa029046014442841811120a206104a019007,0xa028446015042841811120a206104a019007,0xc046025012812441841120a206104a019007,0x9046025014842812441120a206104a019007,0xc049026012842121811440a206104a019007,0xa049026014842121811440a206104a019007,0xc048126013022841811440a206104a019007,0xa048126014843021811440a206104a019007,0x9028846015042442121810a206104a019007,0x9028446015042842121810a206104a019007],
  [0x9028846014443042121810a206104a019007,0x9028446014843042121810a206104a019007,0x9048126014843022441810a206104a019007,0x8848126015043022441810a206104a019007,0x9048126014443022841810a206104a019007,0x8448126015043022841810a206104a019007,0xc04a024213012841441220c109204a019007,0xa029044844213012441220c109204a019007,0xa029046044212811411220c409204a019007,0xa048225044213022811410c409204a019007,0xa0290448442128124414112209204a019007,0xc0482242130228124418414109204a019007,0xa0482248442130224118114409204a019007,0x88482260442130224118114409204a019007,0xc04a024213012841441120c10a204a019007,0xc04a024213012441841120c10a204a019007,0xa029044844213012441120c10a204a019007,0xa029046044212811411120c40a204a019007,0xa048125044213022811410c40a204a019007,0xa029044844212812441411120a204a019007,0xc048124213022812441841410a204a019007,0xa048124844213022411811440a204a019007,0x8848126044213022411811440a204a019007,0xc02a046015043021810c40a2061052019007,0xc02a046014843021811440a2061052019007,0xc02a045014843022811440a2061052019007,0xc028846015043022441810a2061052019007,0xc028446015043022841810a2061052019007,0xc02a045014443022811840a2061052019007,0xc048226015023042821810c4061052019007,0x844822601502484304282181061052019007,0xc046014423042221811120c408a061019007],
  [0xc048426013042221811120c408a061019007,0xa046015044422221811120c408a061019007,0xa048426015042221811120c408a061019007,0xc048226013042421811120c408a061019007,0xa048226015042421811120c408a061019007,0xc046014423042121811220c408a061019007,0xc048426013042121811220c408a061019007,0xa046015044422121811220c408a061019007,0xa048426015042121811220c408a061019007,0xc048126013042421811220c408a061019007,0xa048126015042421811220c408a061019007,0xc048226013042121811420c408a061019007,0xa048226015042121811420c408a061019007,0xc048126013042221811420c408a061019007,0xa048126015042221811420c408a061019007,0xa0450148444228122214411208a061019007,0x90484260148424422218111208a061019007,0x84460150444228422218111208a061019007,0x90484260144428422218111208a061019007,0x90482260144428424218111208a061019007,0x84482260150428424218111208a061019007,0xc0460144228421218114412208a061019007,0xc0484260128421218114412208a061019007,0xa0460148444221218114412208a061019007,0xc0481260128424218114412208a061019007,0xa0450148444228121214412208a061019007,0x90484260148424421218112208a061019007,0x84460150444228421218112208a061019007,0x90484260144428421218112208a061019007,0x84460148444230421218112208a061019007,0x90481260144428424218112208a061019007,0x84481260150428424218112208a061019007],
  [0x90482260148424421218114208a061019007,0x88482260150424421218114208a061019007,0x90482260144428421218114208a061019007,0x84482260150428421218114208a061019007,0x88482260144430421218114208a061019007,0x84482260148430421218114208a061019007,0x90481260148424422218114208a061019007,0x88481260150424422218114208a061019007,0x90481260144428422218114208a061019007,0x84481260150428422218114208a061019007,0x88481260144430422218114208a061019007,0x84481260148430422218114208a061019007,0xc02a046015042421811220c4092061019007,0xc029046045012812421220c4092061019007,0xc029046044813012421220c4092061019007,0xc048426025013042811220c4092061019007,0xc048226015023042421810c4092061019007,0xc02a04601484242181144122092061019007,0xc02a04501484281242144122092061019007,0xc02904601444284242181122092061019007,0xc02844601504284242181122092061019007,0xc02844601484304242181122092061019007,0xc02a04501444281242184122092061019007,0xc02844604501281242184122092061019007,0xc04842602501281244184122092061019007,0xc02844501484304281242122092061019007,0xc02904481444301284242122092061019007,0x904842602501484281244122092061019007,0xc04822602481301244184142092061019007,0xc04822601502284242181144092061019007,0xc04822601442302284181144092061019007,0x884822601502444304242181092061019007],
  [0x844822601502484304242181092061019007,0xa0484260150421218110a0c40a2061019007,0xa0481260150424218110a0c40a2061019007,0xc029046045012812421120c40a2061019007,0xc029046044813012421120c40a2061019007,0xc048426025013042811120c40a2061019007,0x81260150422420a1811420c40a2061019007,0xc0481260130420a1811420c40a2061019007,0xa0481260150420a1811420c40a2061019007,0xc048126015023042421810c40a2061019007,0xa0450148444228121214410a0a2061019007,0x90484260148424421218110a0a2061019007,0x90484260144428421218110a0a2061019007,0x90481260144428424218110a0a2061019007,0x84481260150428424218110a0a2061019007,0xc02a045014842812421441120a2061019007,0xc029046014442842421811120a2061019007,0xc02a045014442812421841120a2061019007,0xc028446045012812421841120a2061019007,0xc048426025012812441841120a2061019007,0xc028445014843042812421120a2061019007,0xc029044814443012842421120a2061019007,0x9048426025014842812441120a2061019007,0x90481260148424420a1811420a2061019007,0x88481260150424420a1811420a2061019007,0x90481260144428420a1811420a2061019007,0x84481260150428420a1811420a2061019007,0x88481260144430420a1811420a2061019007,0x84481260148430420a1811420a2061019007,0xc048126024813012441841420a2061019007,0x8126015024842422241811440a2061019007,0xc048126015022842421811440a2061019007],
  [0xc048126014423022841811440a2061019007,0x8848126015024443042421810a2061019007,0x8448126015024843042421810a2061019007,0xa029044844213012441120c108a062019007,0xa029046044212811411120c408a062019007,0xa048125044213022811410c408a062019007,0xa0290448442128124414111208a062019007,0xa0481248442130224118114408a062019007,0x88481260442130224118114408a062019007,0x8126015024842442221411240c20a1019007,0x9026015042822441810a406205102901a007,0x9026014443042821810a406205102901a007,0x90260148428224418112406205102901a007,0xa026015042841811420a206405102901a007,0x9026015042842421810a206405102901a007,0x9026014843042421810a206405102901a007,0x8426015043022841810a206405102901a007,0xa026015042241811420c40a205102901a007,0x9026015042422241810c40a205102901a007,0x8426015043022241810c40a205102901a007,0xa026014442841811421240a205102901a007,0x9026014442842421811240a205102901a007,0x8426014443022841811240a205102901a007,0x9026014842422241811440a205102901a007,0x8426014243022841811440a205102901a007,0x9026014443042221810c20a405102901a007,0x8426015042822441811220a405102901a007,0x9026014442842221811240c205102901a007,0x8426015042822241811220c405102901a007,0xa026044113011821440c10a406202901a007,0xa025044113012441820c10a406202901a007,0xa025044112812441821410a406202901a007],
  [0xa024244113012841821440c106202901a007,0xa025044112812241821410c406202901a007,0x8226044113012821841420c106402901a007,0xa025044112812441411220c20a402901a007,0x8224244113012822441841420c102901a007,0xc04a026013041821210c409106204901a007,0xc046015023042821210c409106204901a007,0xc049026013042821210c409106204901a007,0xa049026015042821210c409106204901a007,0xa029046044213011820c409106204901a007,0xc04a0260128418214412109106204901a007,0xa0490260148428214412109106204901a007,0xc0460148230228414412109106204901a007,0xa0290460148424418212109106204901a007,0xa0290460144428418212109106204901a007,0xa0284460150428418212109106204901a007,0xc0460150228224418412109106204901a007,0xc0490260128224418412109106204901a007,0xc0460148230224418412109106204901a007,0xa0490260144428218412109106204901a007,0x90460150248428224412109106204901a007,0x90288460150428224412109106204901a007,0x90288460144430428212109106204901a007,0x84460150248430428212109106204901a007,0x90284460148430428212109106204901a007,0xc04a0242130128418214409106204901a007,0xa0288460442130118214409106204901a007,0xa0290448442130124418209106204901a007,0xa0288450442130124418209106204901a007,0xa0290444442130128418209106204901a007,0xa0284450442130128418209106204901a007,0xc049026013042821110c40a106204901a007],
  [0xa049026015042821110c40a106204901a007,0xa049026014842821441110a106204901a007,0xa029046014842441821110a106204901a007,0xa029046014442841821110a106204901a007,0xa028446015042841821110a106204901a007,0xc049026012822441841110a106204901a007,0xa049026014442821841110a106204901a007,0x9046015024842822441110a106204901a007,0x9028846015042822441110a106204901a007,0x9028846014443042821110a106204901a007,0x9028446014843042821110a106204901a007,0xc046015022842221441210c209104901a007,0xc049026012842221441210c209104901a007,0xa046015024842221441210c209104901a007,0xa049026014842221441210c209104901a007,0xc048226013022841441210c209104901a007,0x9046015024842442221210c209104901a007,0x9028846015042442221210c209104901a007,0x9028846014443042221210c209104901a007,0x9048226014843022441210c209104901a007,0xc04a024213012841441220c209104901a007,0xa028846044213011441220c209104901a007,0xa029044844213012441220c209104901a007,0xa028845044213012441220c209104901a007,0xc046014823042221421210c409104901a007,0xa046015044822221421210c409104901a007,0xc048226013042821421210c409104901a007,0xa048226015042821421210c409104901a007,0xa048825044213012421220c409104901a007,0x9048826044213012421220c409104901a007,0xa048225044213012821420c409104901a007,0xc0460148224422218414212109104901a007],
  [0xa0460148244422218414212109104901a007,0xc0482260128224418414212109104901a007,0x90460148244428422214212109104901a007,0x90482260148428224414212109104901a007,0xc0488242130128424214412209104901a007,0xa0488248442130124214412209104901a007,0xa0488244442130124218412209104901a007,0x88284460442130124218412209104901a007,0x90488244442130128424212209104901a007,0x88284450442130128424212209104901a007,0xc0482242130128224418414209104901a007,0xa0482248442130124218214409104901a007,0x88482260442130124218214409104901a007,0xc049026012842221441110c20a104901a007,0xa049026014842221441110c20a104901a007,0xc049026012442221841110c20a104901a007,0x9046015024842442221110c20a104901a007,0x9028846015042442221110c20a104901a007,0x9046015024442842221110c20a104901a007,0x9028846014443042221110c20a104901a007,0x9048226014843022441110c20a104901a007,0xa048226015042821421110c40a104901a007,0xa048226015042421821110c40a104901a007,0x9046014824442842221421110a104901a007,0x9048226014842822441421110a104901a007,0x9046014844422442221821110a104901a007,0xa049026014842221441110c208906101a007,0x9028846015042442221110c208906101a007,0x9028846014443042221110c208906101a007,0x9048226014843022441110c208906101a007,0x90482260148428224414211108906101a007,0x90260148430428218106405104a032029007],
  [0x9026015042822441810a405104a032029007,0x9026014443042821810a405104a032029007,0x90260148428224418112405104a032029007,0xa025044113012841820c106404a032029007,0xa026044113011821440c10a404a032029007,0xa025044113012441820c10a404a032029007,0xa025044112812441821410a404a032029007,0xa024444113012841821240c104a032029007,0xa024244113012841821440c104a032029007,0xa025044112812241821410c404a032029007,0xa0260150428418114208a064051032029007,0xa0260148430418114208a064051032029007,0x90260150428424218108a064051032029007,0x90260148430424218108a064051032029007,0x84260150430228418108a064051032029007,0x90260150428420a1810c2064051032029007,0x90260148430420a1810c2064051032029007,0xc026015043022841810c2064051032029007,0x842601502484304282181064051032029007,0xa026015042441811420a408a051032029007,0xa026014443041811420a408a051032029007,0x9026014443042421810a408a051032029007,0x8426015043022441810a408a051032029007,0xa026015042241811420c408a051032029007,0xa026014243041811420c408a051032029007,0x9026015042422241810c408a051032029007,0x8426015043022241810c408a051032029007,0x9026014243042421810c408a051032029007,0xa0260148424418114212408a051032029007,0xa0260144428418114212408a051032029007,0x90260144428424218112408a051032029007,0x84260148430224418112408a051032029007],
  [0x84260144430228418112408a051032029007,0x90260148424222418114408a051032029007,0x84260148430222418114408a051032029007,0x90260142428424218114408a051032029007,0x84260142430228418114408a051032029007,0x90260150424420a1810c20a4051032029007,0x90260144430420a1810c20a4051032029007,0xc026015043022441810c20a4051032029007,0x8426045014823022811440a4051032029007,0x90260148424420a1811240c2051032029007,0x90260144428420a1811240c2051032029007,0xc026014843022441811240c2051032029007,0xc026014443022841811240c2051032029007,0x90260148422420a1811440c2051032029007,0x90260142428420a1811440c2051032029007,0xc026014843022241811440c2051032029007,0xc026014243022841811440c2051032029007,0x80a6044113012821841420c1064032029007,0x80a4244113012822441841420c1032029007,0xa026044113011841220c109206404a029007,0xa025044113012841220c109206404a029007,0xa0260441128118414112209206404a029007,0xa0248441130428114112209206404a029007,0xa0248441130424118112209206404a029007,0x82260441130228118414109206404a029007,0x8126044113012821841220c106404a029007,0xa026044113011441220c10a409204a029007,0xa025044113012441220c10a409204a029007,0xa025044112812441411220a409204a029007,0xa024844113012241441220c109204a029007,0xa024244113012841441220c109204a029007,0xa024244113012441841220c109204a029007],
  [0xa025044112812241411220c409204a029007,0xa024244113042811411220c409204a029007,0x8226044113022811411240c409204a029007,0xa0242441128124418414112209204a029007,0xa0248441124122418114412209204a029007,0x82248441130228124414112409204a029007,0x82242441130228124418414109204a029007,0x8126044113022411811240c40a204a029007,0x8126044113012821441220c10a404a029007,0x8126044113012221821440c10a404a029007,0x8124444113012822241841220c104a029007,0x8124244113012822441841220c104a029007,0xa026015042441811120a408a062051029007,0xa026014443041811120a408a062051029007,0x9026015042442121810a408a062051029007,0x9026014443042121810a408a062051029007,0x8126015043022441810a408a062051029007,0x8126015043022241810c408a062051029007,0x90260148424421218112408a062051029007,0x90260144428421218112408a062051029007,0x81260148430224418112408a062051029007,0x81260144430228418112408a062051029007,0x81260148430222418114408a062051029007,0xa0260144430418110a0a4092062051029007,0x90260144430420a1810a4092062051029007,0xc026015043022441810a4092062051029007,0xc026015043022241810c4092062051029007,0x90260144428420a181124092062051029007,0xc02601484302244181124092062051029007,0xc02601444302284181124092062051029007,0xc02601484302224181144092062051029007,0xc02601424302284181144092062051029007],
  [0x8126045014823022811440a4062051029007,0x84260150428422218111208a064051029007,0x84260150428421218112208a064051029007,0x84260148430421218112208a064051029007,0x81260150428424218112208a064051029007,0x81260148430424218112208a064051029007,0x81260150428422218114208a064051029007,0x81260148430422218114208a064051029007,0x84260150428422218110a092064051029007,0x84260150428420a181122092064051029007,0x84260148430420a181122092064051029007,0xc02601504284242181122092064051029007,0xc02601484304242181122092064051029007,0xc02604481301242184122092064051029007,0xc02504481301284242122092064051029007,0xc02601504284222181142092064051029007,0xc02601484304222181142092064051029007,0x842601502484304222181092064051029007,0x822601502484304242181092064051029007,0x81260150428420a1811420a2064051029007,0x8126025014843042811420a2064051029007,0x81260150428420a1811220c2064051029007,0x8426015042442221811120a408a051029007,0x8426014443042221811120a408a051029007,0x8426015042442121811220a408a051029007,0x8426014443042121811220a408a051029007,0x8126014443042421811220a408a051029007,0x8126015042442221811420a408a051029007,0x8126014443042221811420a408a051029007,0x8426014243042221811120c408a051029007,0x8426015042242121811220c408a051029007,0x8426014243042121811220c408a051029007],
  [0x8126015042422241811220c408a051029007,0x84260148422421218114412208a051029007,0x84260142428421218114412208a051029007,0x81260148424222418114412208a051029007,0x81260148424422218114212408a051029007,0x81260144428422218114212408a051029007,0x84260150424422218110a0a4092051029007,0x84260144430422218110a0a4092051029007,0xc026044813012421441220a4092051029007,0x84260150424420a1811220a4092051029007,0x84260144430420a1811220a4092051029007,0xc026014443042421811220a4092051029007,0xc026015042442221811420a4092051029007,0xc026014443042221811420a4092051029007,0x8426015024443042221810a4092051029007,0x8226015024443042421810a4092051029007,0x84260142430422218110a0c4092051029007,0x84260150422420a1811220c4092051029007,0x84260142430420a1811220c4092051029007,0xc026015042422241811220c4092051029007,0xc026014243042421811220c4092051029007,0xc025044813012422241220c4092051029007,0xc026014243042221811420c4092051029007,0x8426015024243042221810c4092051029007,0x8226015024243042421810c4092051029007,0x84260148422420a181144122092051029007,0x84260142428420a181144122092051029007,0xc02601484242224181144122092051029007,0xc02601424284242181144122092051029007,0xc02481424301284242144122092051029007,0xc02481444301242224184122092051029007,0xc02601484244222181142124092051029007],
  [0xc02601444284222181142124092051029007,0x842601502484244222181124092051029007,0x842601502444284222181124092051029007,0x822601502444284242181124092051029007,0x842601502424284222181144092051029007,0x822601502484242224181144092051029007,0x822601502424284242181144092051029007,0x81260150422420a1811420c40a2051029007,0x8126025044813012241420c40a2051029007,0x81260144428420a1811421240a2051029007,0x8126025014842812441421240a2051029007,0x8126025014442812241841420a2051029007,0x8126024814443012241841420a2051029007,0x81260150424420a1811220c20a4051029007,0xa0260441128118414112208a064052029007,0xa0248441130428114112208a064052029007,0xa0248441130424118112208a064052029007,0x82260441130228118414108a064052029007,0x80a6044113012821841220c1064052029007,0xa025044112812441411220a408a052029007,0xa024844113012241441220c108a052029007,0xa025044112812241411220c408a052029007,0xa024244113042811411220c408a052029007,0x8226044113022811411240c408a052029007,0xa0242441128124418414112208a052029007,0xa0248441124122418114412208a052029007,0x82248441130228124414112408a052029007,0x80a6044113022411811240c40a2052029007,0x80a6044113012821441220c10a4052029007,0x80a6044113012221821440c10a4052029007,0x80a4444113012822241841220c1052029007,0x80a4244113012822441841220c1052029007],
  [0x8126015043022841810c206404903102a007,0x8126015043022441810c20a404903102a007,0x8126015042822441811420a404903102a007,0x8126014443022841811240c204903102a007,0x8126014243022841811440c204903102a007,0x8126015042822241811420c404903102a007,0xa029046044213011820c409105204902a007,0xc04a0242130128418214409105204902a007,0xa0288460442130118214409105204902a007,0xa0290448442130124418209105204902a007,0xa0288450442130124418209105204902a007,0xa0290444442130128418209105204902a007,0xa0284450442130128418209105204902a007,0xc04a024213012841441120c209104902a007,0xa028846044213011441120c209104902a007,0xc04a024213012441841120c209104902a007,0xa029044844213012441120c209104902a007,0xa028845044213012441120c209104902a007,0xa048825044213012421120c409104902a007,0x9048826044213012421120c409104902a007,0xa048125044213012821420c409104902a007,0xa048125044213012421820c409104902a007,0xc0488242130128424214411209104902a007,0xa0488248442130124214411209104902a007,0xa0488244442130124218411209104902a007,0x88284460442130124218411209104902a007,0x90488244442130128424211209104902a007,0x88284450442130128424211209104902a007,0xc0481242130128224418414209104902a007,0xa0481248442130124218214409104902a007,0x88481260442130124218214409104902a007,0xa028846044213011441120c208905102a007],
  [0xa029044844213012441120c208905102a007,0xa028845044213012441120c208905102a007,0xa048825044213012421120c408905102a007,0x9048826044213012421120c408905102a007,0xc0488242130128424214411208905102a007,0xa0488248442130124214411208905102a007,0xa0488244442130124218411208905102a007,0x88284460442130124218411208905102a007,0x90488244442130128424211208905102a007,0x88284450442130128424211208905102a007,0xa0481248442130124218214408905102a007,0x88481260442130124218214408905102a007,0xc02a046015043021810c40a2052049031007,0xc02a046014843021811440a2052049031007,0xc02a045014843022811440a2052049031007,0xc028846015043022441810a2052049031007,0xc028446015043022841810a2052049031007,0xc02a045014443022811840a2052049031007,0xc048226015023042821810c4052049031007,0x844822601502484304282181052049031007,0xa026015042441811120a408a062049031007,0x9026015042442121810a408a062049031007,0x90260148424421218112408a062049031007,0x81260144430228418112408a062049031007,0x8126014443042421811220a408a049031007,0x8126014443042221811420a408a049031007,0x81260144428422218114212408a049031007,0xc02a046015042421811220c4092049031007,0xc029046045012812421220c4092049031007,0xc029046044813012421220c4092049031007,0xc048426025013042811220c4092049031007,0xc048226015023042421810c4092049031007],
  [0xc02a04501484281242144122092049031007,0xc02904601444284242181122092049031007,0xc02844601504284242181122092049031007,0xc02a04501444281242184122092049031007,0xc02844604501281242184122092049031007,0xc04842602501281244184122092049031007,0xc02844501484304281242122092049031007,0xc02904481444301284242122092049031007,0x904842602501484281244122092049031007,0xc04822602481301244184142092049031007,0xc04822601502284242181144092049031007,0xc04822601442302284181144092049031007,0x884822601502444304242181092049031007,0x844822601502484304242181092049031007,0x81260144428420a1811421240a2049031007,0xc04a019026025012841440c10a2052031007,0xc01a029046045022811410c40a2052031007,0xc01a049026024442811841410a2052031007,0xc01a028845024443042811410a2052031007,0xc019028846024443042811410a2052031007,0xc02a046014843021441210c2091049032007,0xc02a046014443021841210c2091049032007,0xc029046014843022441210c2091049032007,0xc029046014443022841210c2091049032007,0xc028446015043022841210c2091049032007,0xc02a046015042421821210c4091049032007,0xc049026014823042421210c4091049032007,0xc049026014423042821210c4091049032007,0xc048426015023042821210c4091049032007,0xc02904601484282244142121091049032007,0xc04902601482284242144121091049032007,0xc02904601444284242182121091049032007],
  [0xc02844601504284242182121091049032007,0xc04902601442282244184121091049032007,0xc04842601502282244184121091049032007,0x902844601504482284242121091049032007,0x902884601482444304242121091049032007,0x904842601502484282244121091049032007,0xc04a019026025012841440c20a1051032007,0xc02a019046045012821420c40a1051032007,0xc02a049016014442821841420a1051032007,0xc02a018845014443042821420a1051032007,0xc029018846014443042821420a1051032007,0xc046015023042221210c409108a052049007,0xc049026013042221210c409108a052049007,0xa049026015042221210c409108a052049007,0xa048226015043021210c409108a052049007,0xa029046044213011220c409108a052049007,0xc0460150228422214412109108a052049007,0xc0490260128422214412109108a052049007,0xa0460150248422214412109108a052049007,0xa0490260148422214412109108a052049007,0xc0482260130228414412109108a052049007,0xa0482260148430214412109108a052049007,0x90460150248424422212109108a052049007,0x90288460150424422212109108a052049007,0x88460150244430422212109108a052049007,0x90288460144430422212109108a052049007,0x90482260148430224412109108a052049007,0x88482260150430224412109108a052049007,0xc04a0242130128414412209108a052049007,0xa0288460442130114412209108a052049007,0xa0290448442130124412209108a052049007,0xa0288450442130124412209108a052049007],
  [0xa048226015043021110c40a108a052049007,0xc048226013022841441110a108a052049007,0xa048226014843021441110a108a052049007,0xc048226013022441841110a108a052049007,0x9048226014843022441110a108a052049007,0x8848226015043022441110a108a052049007,0xc02a046015043021210c40a2091052049007,0xa0290460148424412110a0a2091052049007,0xa0288460442130114410a0a2091052049007,0xa0290448442130124410a0a2091052049007,0xa0288450442130124410a0a2091052049007,0xa0490260148420a1441210a2091052049007,0xc02a046014843021441210a2091052049007,0xc02a046014443021841210a2091052049007,0x90288460150424420a1210a2091052049007,0x88460150244430420a1210a2091052049007,0x90288460144430420a1210a2091052049007,0xc029046014843022441210a2091052049007,0xc028846015043022441210a2091052049007,0xc029046014443022841210a2091052049007,0xc028446015043022841210a2091052049007,0xa0488250442130122210a0c4091052049007,0xa0482250442130128210a0c4091052049007,0x90482260442130128210a0c4091052049007,0xc0460142230420a1821210c4091052049007,0xc0482260130420a1821210c4091052049007,0xa0482260150420a1821210c4091052049007,0xc0460140a3042221821210c4091052049007,0xc02a046015042221821210c4091052049007,0xc049026014823042221210c4091052049007,0xa049026015044822221210c4091052049007,0xc048226015023042821210c4091052049007],
  [0xa0488250442130120a1220c4091052049007,0xc0488242130128422214410a091052049007,0xa0488248442130122214410a091052049007,0xa0482248442130128214410a091052049007,0x88482260442130128214410a091052049007,0xc0488242130124422218410a091052049007,0xa0488244442130122218410a091052049007,0x88284460442130122218410a091052049007,0xc0482242130128224418410a091052049007,0xa0482244442130128218410a091052049007,0x84482260442130128218410a091052049007,0x90482248442130128224410a091052049007,0x88482250442130128224410a091052049007,0xc0482260128420a182144121091052049007,0xc04902601482284222144121091052049007,0xc04822601482302284144121091052049007,0x90460148442224420a182121091052049007,0x90482260148424420a182121091052049007,0x84460150442228420a182121091052049007,0x90482260144428420a182121091052049007,0x84482260150428420a182121091052049007,0x84460148442230420a182121091052049007,0x90460148440a244222182121091052049007,0xc02904601484244222182121091052049007,0xc02904601444284222182121091052049007,0xc02844601504284222182121091052049007,0xc04902601482244222184121091052049007,0xa04902601482444222184121091052049007,0xc04822601502282244184121091052049007,0xc04822601482302244184121091052049007,0x902884601504482244222121091052049007,0x902844601504482284222121091052049007],
  [0x902884601482444304222121091052049007,0x904822601502484282244121091052049007,0x844822601502484304282121091052049007,0xa0488248442130120a144122091052049007,0xa0488244442130120a184122091052049007,0x88284460442130120a184122091052049007,0xc0460142230420a1821110c40a1052049007,0xa0482260150420a1821110c40a1052049007,0xc0460140a3042221821110c40a1052049007,0xc02a046015042221821110c40a1052049007,0x90482260148424420a1821110a1052049007,0x90482260144428420a1821110a1052049007,0x84482260150428420a1821110a1052049007,0xc028446015042842221821110a1052049007,0x9048226015024842822441110a1052049007,0xc04a026013041211120c409108a062049007,0xc046015023042121210c409108a062049007,0xc049026013042121210c409108a062049007,0xa049026015042121210c409108a062049007,0xa0290460148424412111209108a062049007,0xa0288460442130114411209108a062049007,0xa0290448442130124411209108a062049007,0xa0288450442130124411209108a062049007,0xc0460150228421214412109108a062049007,0xc0490260128421214412109108a062049007,0xa0460150248421214412109108a062049007,0xa0490260148421214412109108a062049007,0x90460150248424421212109108a062049007,0x90288460150424421212109108a062049007,0x88460150244430421212109108a062049007,0x90288460144430421212109108a062049007,0xa0488250442130121210a0c4091062049007],
  [0xa0481250442130128210a0c4091062049007,0x90481260442130128210a0c4091062049007,0xa0488250442130120a1120c4091062049007,0xc049026014823042121210c4091062049007,0xa049026015044822121210c4091062049007,0xc0488242130128421214410a091062049007,0xa0488248442130121214410a091062049007,0xa0481248442130128214410a091062049007,0x88481260442130128214410a091062049007,0xa0488244442130121218410a091062049007,0x88284460442130121218410a091062049007,0xc0481242130128224418410a091062049007,0xa0481244442130128218410a091062049007,0x84481260442130128218410a091062049007,0x90481248442130128224410a091062049007,0x88481250442130128224410a091062049007,0xc0488242130128420a144112091062049007,0xa0488248442130120a144112091062049007,0xa0488244442130120a184112091062049007,0x88284460442130120a184112091062049007,0xc04902601482284212144121091062049007,0x90460148441224420a182121091062049007,0x90460148440a244212182121091062049007,0xc02904601484244212182121091062049007,0xc02904601444284212182121091062049007,0xc04902601482244212184121091062049007,0xa04902601482444212184121091062049007,0x902884601504482244212121091062049007,0x902844601504482284212121091062049007,0x902884601482444304212121091062049007,0xc02a046015042421211120c40a2091049007,0xc02a046015042121421210c40a2091049007],
  [0xc049026014423042121210c40a2091049007,0xc048426015023042121210c40a2091049007,0xa049026015044422121210c40a2091049007,0xc02a046014442421841211120a2091049007,0xc029046014442842421211120a2091049007,0xc028446015042842421211120a2091049007,0xc02a046014442121841421210a2091049007,0xc029046014842442121421210a2091049007,0xc028846015042442121421210a2091049007,0xc029046014442842121421210a2091049007,0xc028446015042842121421210a2091049007,0xc028846014443042121421210a2091049007,0xc028446014843042121421210a2091049007,0xc049026014422842121441210a2091049007,0xc048426015022842121441210a2091049007,0xa049026014844422121441210a2091049007,0xa048426015024842121441210a2091049007,0xc049026014422442121841210a2091049007,0xc048426015022442121841210a2091049007,0xa048426015024442121841210a2091049007,0x9028846015044422442121210a2091049007,0x9048426015024842442121210a2091049007,0x9028446015044422842121210a2091049007,0x9048426015024442842121210a2091049007,0x9028446014844423042121210a2091049007,0x8848426015024443042121210a2091049007,0xc0482242130128421214410a0c2091049007,0xa0482248442130121214410a0c2091049007,0x88482260442130121214410a0c2091049007,0xc0481242130128422214410a0c2091049007,0xa0481248442130122214410a0c2091049007,0x88481260442130122214410a0c2091049007],
  [0xc0482242130124421218410a0c2091049007,0xc0481242130124422218410a0c2091049007,0xa0482248442130120a1441120c2091049007,0x88482260442130120a1441120c2091049007,0xc049026014222842121441210c2091049007,0xc048226015022842121441210c2091049007,0xa048226015024842121441210c2091049007,0xc049026014122842221441210c2091049007,0xc049026014222442121841210c2091049007,0xc048226015022442121841210c2091049007,0xa048226015024442121841210c2091049007,0xc049026014122442221841210c2091049007,0x9028846015044222442121210c2091049007,0x9048226015024842442121210c2091049007,0x9028446015044222842121210c2091049007,0x9048226015024442842121210c2091049007,0x8448226015024843042121210c2091049007,0x9028846015044122442221210c2091049007,0x9028446015044122842221210c2091049007,0xa0481248442130120a1441220c2091049007,0x88481260442130120a1441220c2091049007,0xc048226014823042121421210c4091049007,0xa048226015044822121421210c4091049007,0xc048426014223042121821210c4091049007,0xc048226014423042121821210c4091049007,0xa048226015044422121821210c4091049007,0xc04822601482244212184142121091049007,0xa04822601482444212184142121091049007,0x904822601482444284212142121091049007,0x844822601504482284212142121091049007,0xc04822601442284212182144121091049007,0xa04822601484442212182144121091049007],
  [0x904842601484422244212182121091049007,0x904822601484442244212182121091049007,0x844822601504442284212182121091049007,0x844822601484442304212182121091049007,0x904842601484412244222182121091049007,0xc048226015023042421110c40a1092049007,0xc048226015022842421441110a1092049007,0xc048226014423022841441110a1092049007,0xc048226014423022441841110a1092049007,0x9048226015024442842421110a1092049007,0x8848226015024443042421110a1092049007,0x8448226015024843042421110a1092049007,0x9048226015024842442121110c20a1049007,0x9048226015024442842121110c20a1049007,0xc048426014223042121821110c40a1049007,0x9048226014824442842121421110a1049007,0x9048226014844422442121821110a1049007,0xa029046044213011120c40a208905104a007,0xc04a024213012841441120a208905104a007,0xc04a024213012441841120a208905104a007,0xc046015022842121441210a208905104a007,0xc049026012842121441210a208905104a007,0xa046015024842121441210a208905104a007,0x9046015024842442121210a208905104a007,0xa048125044213012821220c408905104a007,0x9048126044213012821220c408905104a007,0xa0481248442130128214412208905104a007,0x88481260442130128214412208905104a007,0xc0481242130128224418412208905104a007,0xa0481244442130128218412208905104a007,0x84481260442130128218412208905104a007,0x90481248442130128224412208905104a007],
  [0x88481250442130128224412208905104a007,0xa0482260148430214411109208906104a007,0x90482260148430224411109208906104a007,0x88482260150430224411109208906104a007,0xc048226013042121821110c408906104a007,0xa048226015042121821110c408906104a007,0x90482260148424421218211108906104a007,0x90482260144428421218211108906104a007,0x84482260150428421218211108906104a007,0xc048226013042121821090c409106104a007,0xa0481250442130128210a0c4089062051007,0x90481260442130128210a0c4089062051007,0xa0481248442130128214410a089062051007,0x88481260442130128214410a089062051007,0xc0481242130128224418410a089062051007,0xa0481244442130128218410a089062051007,0x84481260442130128218410a089062051007,0x90481248442130128224410a089062051007,0x88481250442130128224410a089062051007,0xc01a029046045023010c40a1092062051007,0xc04a019026025012841440a1092062051007,0xc01a029046044823011120c40a1062051007,0xc01a028846044823011441120a1062051007,0xc01a028446044823011841120a1062051007,0xc01a028845044823012441120a1062051007,0xc01a029044824443012841120a1062051007,0xc01a028445044823012841120a1062051007,0xa0481248442130122214410a0c2089051007,0x88481260442130122214410a0c2089051007,0xa0481248442130120a1441220c2089051007,0x88481260442130120a1441220c2089051007,0xc02a049016014842221441120c20a1051007],
  [0xc02a018845014443042221120c20a1051007,0xc02a018445014843042221120c20a1051007,0xc02a049016014842121441220c20a1051007,0xc01a048825044423012221120c40a1051007,0xc019048826044423012221120c40a1051007,0xc04a018825014423042221120c40a1051007,0xc04a018425014823042221120c40a1051007,0xa019048826045014422221120c40a1051007,0xa019048426045014822221120c40a1051007,0xc04a018825014422842221441120a1051007,0xc04a018425014822842221441120a1051007,0xc01a048824844423012221441120a1051007,0xa049018826014844422221441120a1051007,0xc04a018825014422442221841120a1051007,0xc04a018425014822442221841120a1051007,0xa018828445014844423042221120a1051007,0xa018848425014824443042221120a1051007,0xc01a048824844423012121441220a1051007,0xa049018826014844422121441220a1051007,0xa0482260150420a1821110c4089061052007,0x90482260148424420a182111089061052007,0x90482260144428420a182111089061052007,0x84482260150428420a182111089061052007]]
private def S_P7_1 : Groups := [[0x70]]
private def S_P7_2 : Groups := [[0x7000e,0x7004c]]
private def S_P7_3 : Groups := [[0x7004c023,0x68054032,0x7004c043]]
private def S_P7_4 : Groups := [[0x6805403200d,0x6805403200e,0x64052049038]]
private def S_P7_5 : Groups := [[0x64052049038007,0x6105404a038026]]
private def S_P7_6 : Groups := [[0x6105204c03402a019]]
private def S_P7_7 : Groups := [[0x6105204c03402a019007]]
private def S_A1 : Groups := [[0xc20a409806805403200e001c,0xc20a409808186805403200e0]]
private def S_A2 : Groups := [[0xc20a409808186805403200e0007,0xc20a409806805403200e001c013,0xc20a409808186805403200e0016,0xc20a409808186805404063200e0,0xc20a409808186805404143200e0,0xc20a409808188066805403200e0]]
private def S_A3 : Groups := [[0xc20a409808186805404143200e000b,0xc20a409808186805403200e001600d,0xc20a409808186805404143200e000e,0xc20a409808186805404143200e0013,0xc20a4098081468054040a3200e0019,0xc20a4098081480a6805403200e0019,0xc20a409808186805404143202030e0,0xc20a4098081868054041432020a0e0,0xc20a4098081868054041432020c0e0,0xc20a409808186805404143202120e0,0xc20a409808188036805404143200e0,0xc20a4098081480a6805404183200e0,0xe009208c08185404a0414380260203,0xe009208c08185404a041438026020a,0xe009208c08185404a041438026020c,0xe009208c08185404a0414380260212]]
private def S_A4 : Groups := [[0xc20a4098081480a6805403200e0019007,0xc20a4098081868054041432020a0e0007,0xc20a4098081480a6805404183200e0007,0xe009208c08185404a041438026020a007,0xc20a409808186805404063200e001500b,0xc20a409808186805404143202120e000d,0xe009208c08185404a041438026021200d,0xc20a409808186805404143200e001300e,0xc20a409808186805404143202030e000e,0xc20a409808186805404143202120e000e,0xc20a409808188036805404143200e000e,0xe009208c08185404a041438026020300e,0xe009208c08185404a041438026021200e,0xc20a4098081868054041432020c0e0013,0xe009208c08185404a041438026020c013,0xc20a4098081868054040c3202120e0015,0xc20a4098081280c6805404183200e0015,0xe009208c08185404a040c380260212015,0xc10a20940888640520484310282181070,0xc20a4098081868054041432020c1030e0,0xc20a4098081868054041432020a1050e0,0xc20a4098081868054041432020a1060e0,0xc20a409808186805404143202121090e0,0xc20a4098081868054041432020c1120e0,0xc20a4098081480a6805404183202050e0,0xc20a4098081480a6805404183202060e0,0xc20a4098081880368054041432020c0e0,0xc20a409808148096805404183202120e0,0xc20a4098080a8056805404183202140e0,0xc20a4098081280c6805404183202140e0,0xc20a4098081480a6805404184053200e0,0xc20a4098081480a6805404184063200e0],
  [0xc20a409808187004c04142a020c160103,0xe009208c08185404a041438026020c103,0xc20a409808187004c04142a020a160105,0xd00a208c08186404a041438020a160105,0xc20a409808187004c04142a020a160106,0xc20a409808187004c04142a0212160109,0xc20b008c08186405804142a0212160109,0xe009208c08185404a0414380260212109,0xc20a409808187004c04142a020c160112,0xd00a208c08186404a041438020c160112,0xe009208c08185404a041438026020c112,0xc10a20940888700484460282250181130,0xe009208c081480a5404a0418380260205,0xe009208c081480a5404a0418380260206,0xe009208c08188035404a041438026020c,0xe009208c08148095404a0418380260212,0xe009208c080a8055404a0418380260214,0xe009208c081280c5404a0418380260214]]
private def S_A5 : Groups := [[0xc20a409808186805404143202121090e0007,0xc20a409808148096805404183202120e0007,0xc20a409808187004c04142a0212160109007,0xc20a409808147004c04182a0212160109007,0xe009208c08185404a0414380260212109007,0xe009208c08148095404a0418380260212007,0xc20a4098081868054040c3202120e001500b,0xc20a4098081280c6805404183200e001500b,0xe009208c08185404a040c38026021201500b,0xc20a4098081868054041432020c1120e000b,0xc20a4098081280c6805404183202140e000b,0xc20b008c08186405804122a021416010c00b,0xc20a409808187004c04142a020c16011200b,0xc20b008c08186405804142a020c16011200b,0xc20b008c081864058040c2a021416011200b,0xe009208c081280c5404a041838026021400b,0xc10a2094088864052048431028218107000e,0xc20a409808186805404143202121090e000e,0xc20a409808148096805404183202120e000e,0xc20a409808187004c04142a021216010900e,0xc20b008c08186405804142a021216010900e,0xe009208c08185404a041438026021210900e,0xc10a2094088870048446028225018113000e,0xe0091088886052048445034028223018100e,0xe009208c08148095404a041838026021200e,0xc20a4098081868054041432020a1050e0013,0xc20a4098081480a6805404183202050e0013,0xc20a4098080a8056805404183202140e0013,0xc20a4098081480a6805404184053200e0013,0xc20a409808187004c04142a020a160105013,0xd00a208c08186404a041438020a160105013,0xe009208c081480a5404a0418380260205013],
  [0xe009208c080a8055404a0418380260214013,0xc20a4098081468054040c32021210a0e0019,0xc20a4098081280c68054041432020a0e0019,0xc20a4098081280c68054041440a3200e0019,0xc20a409808147004c040c2a021216010a019,0xe009208c081280c5404a041438026020a019,0xc10a2094088280c640520488310284181070,0xc20a4098081868054041432020a1050e0083,0xc20a8094081864058041432020a1050e0083,0xc80a2094081864052041438020a1050e0083,0xc20a4098081868054041432021210c0e0083,0xc80a2094081864052041438021210c0e0083,0xc20a409808187004c04142a021216010c083,0xd00a208c08186404a041438021216010c083,0xc20a809408187004c04142602121a010c083,0xc20a809408187004c04122602141a010c083,0xc20b008c08186805404122602141a010c083,0xe009208c08185404a041438026021210c083,0xe009208c08185404a041238026021410c083,0xc20a4098081868054041432020c1120e0089,0xc20a8094081864058041432020c1120e0089,0xc20a8094081864058040c3202141120e0089,0xc20a809408187004c041426020c1a0112089,0xc80b008608186205404142c020c1a0112089,0xd00a808608186204c041434020c1a0112089,0xe009208c08185404a041438026020c112089,0xe009808608185204c04143402a020c112089,0xc20a4098081868054041432021210c0e008a,0xc20a4098081868054041432020c1120e008a,0xc20a4098081868054040c3202121140e008a,0xc80b008608186205404142c020c1a011208a,0xd00a808608186204c041434020c1a011208a],
  [0xe009808608185204c04143402a020c11208a,0xc20a4098081868054041432020a1060e0091,0xc20a8094081864058041432020a1060e0091,0xc80a2094081864052041438020a1060e0091,0xc20a409808187004c04142a020a160106091,0xc20a409808147004c04182a020a160106091,0xd00a208c08186404a041438020a160106091,0xc80a209408187004604142c020a1a0106091,0xd00a208c081868046041434020a1a0106091,0xd00a208c08186804604143402061a010a091,0xc20a809408187004c041426020c1a0109092,0xc10a2098084868052044431020c1420c10b0,0xc80a1092084862051044438020c1420c10b0,0xc10a809208487004a044423020c1901420c1,0xc80a109208487004444302a020c1901420c1,0xe009108a084852049044438023020c1420c1,0xe009108a084858044443032029020c1420c1,0xc20a4098081480a6805404183202051030e0,0xc20a4098081280c6805404183202141030e0,0xc20a4098081180a6805404183202141060e0,0xc20a4098081280c6805404183202141090e0,0xc20a4098081280c68054041832021410a0e0,0xc20a4098081880368054041432021210c0e0,0xc20a4098081280968054041832021410c0e0,0xc20a4098081480a6805404183202061110e0,0xc20a4098080c8036805404183202141120e0,0xc20a4098081480a6805404184053202030e0,0xc20a4098081480a6805404184063202110e0,0xc20a4098081280c6805404184033202140e0,0xc20a4098081880668054041140a3202140e0,0xc20a4098081280c6805404144093202180e0,0xc20a4098081280c68054041440a3202180e0],
  [0xc20a4098081480a7004c04182a0205160103,0xc20b008c081480a6405804182a0205160103,0xc20a4098081280c7004c04182a0214160103,0xc20b008c081280c6405804182a0214160103,0xc20b008c081480a6405804052a0218160103,0xe009208c081280c5404a0418380260214103,0xc20a4098081180a7004c04182a0214160106,0xc20b008c081180a6405804182a0214160106,0xc20b008c081180a6405804142a0218160106,0xe009208c081180a5404a0418380260214106,0xc20a4098081280c7004c04182a0214160109,0xc20b008c081280c6405804182a0214160109,0xd00a208c081280c6404a0418380214160109,0xe009208c081280c5404a0418380260214109,0xc20a4098081280c7004c04182a021416010a,0xc20b008c081280c6405804182a021416010a,0xd00a208c081280c6404a041838021416010a,0xc20a409808188037004c04142a021216010c,0xc20b008c08188036405804142a021216010c,0xc20b008c08188036405804122a021416010c,0xc20a409808128097004c04182a021416010c,0xc20b008c08128096405804182a021416010c,0xd00a208c08128096404a041838021416010c,0xe009208c08188035404a041438026021210c,0xc20a4098081480a7004c04182a0206160111,0xc20b008c081480a6405804182a0206160111,0xd00a208c081480a6404a0418380206160111,0xe009208c081480a5404a0418380260206111,0xc20a4098080c8037004c04182a0214160112,0xc20b008c080c8036405804182a0214160112,0xc20b008c080c8036405804122a0218160114,0xc10a2094088280c700488460284250181130],
  [0xc10b0088286080c620540488284250181130,0xe0091088286080c520488450340284230181,0xe009208c081480a5404a0418405380260203,0xe009208c081480a5404a0418406380260211,0xe009208c081280c5404a0418403380260214,0xe009208c08188065404a041140a380260214,0xe009208c081280c5404a0414409380260218,0xe009208c081280c5404a041440a380260218]]
private def S_P9_1 : Groups := [[0x1c0]]
private def S_P9_2 : Groups := [[0x1c0038,0x1c0130]]
private def S_P9_3 : Groups := [[0x1c0038007,0x1c013000e,0x1c013008c,0x1a01500c8,0x1c013010c]]
private def S_P9_4 : Groups := [[0x1a01500c8007,0x1a01500c8026,0x1a01500c8034,0x1a01500c8038,0x1c013008c043,0x1a015008c043,0x1901480a4062,0x1c013010c083,0x1a01501060c8,0x1901481240e0,0x1c013010c103]]
private def S_P9_5 : Groups := [[0x1a01500c8038007,0x1a01500c803400b,0x1a01500c803400e,0x1901481240e0013,0x1a01500c402a019,0x1841500a8062019,0x1901481240e001a,0x1901481240e001c,0x1881441120e0031,0x1a01501030c8034,0x1a01481030d0034,0x1a01501060c8038,0x1c01281140a2051,0x1c011410a0b0068,0x1901481240e0083,0x1881501240e0092,0x1841501280e0098,0x1901481220c40a1,0x1901481241030e0]]
private def S_P9_6 : Groups := [[0x1a01500c402a019007,0x1901481240e001a007,0x1c01241120a8058007,0x1841501280e0098007,0x1881501240e009200d,0x1821501280e009400d,0x1a01501030c803400e,0x1881501240e009200e,0x19016008c04a025013,0x1a01501030c802c016,0x1901481240e008301c,0x1821501280e008501c,0x1901481241030e001c,0x1a015010a0c8085034,0x1a015010a1050c8034,0x1a01501060c8085038,0x18216010c0d0085038,0x1841501280e0098043,0x1841501280e0098046,0x1881501240e0092049,0x1841601180c20b0049,0x1901441280e0089052,0x19016010c0c20a8054,0x1841421300c10a8058,0x1881441300d00a2061,0x1841481300d00a8062,0x1841481300d00a8064,0x1c012811408a085070,0x1c011410a0a8085070,0x1501281060e0098085,0x16011410a0d00a8085,0x15012410a0e0098086],
  [0x1841501281030e0098,0x1841601121090d00a8]]
private def S_P9_7 : Groups := [[0x1881501240e0092049007,0x1841501280e0092049007,0x1841601180c20b0049007,0x1841421300c10a8058007,0x1841481300d00a8062007,0x1841601121090d00a8007,0x1881441300d00a206100e,0x1841481300d00a8064013,0x1841481300d00a8062015,0x1841481300d00a8062016,0x1841481300d00a8062019,0x1841481300d00a806401a,0x1841481300d00a806401c,0x1841501280e0098046023,0x1841481300d00a8046023,0x1881501240c20b004c023,0x1901421280e008c054023,0x1a01481140d008a061026,0x1841481300d008a061026,0x1841501280c2098061026,0x1a01481140d008606102a,0x1901481240e008c052031,0x1901441280c80a4052031,0x19016010c0c20a8054031,0x19016010a0a8085054043,0x1901601060a8085058043,0x1c012811408a085070043,0x1c013010c0a2089052045,0x1c0128114092089062045,0x1a015010309408a068045,0x1881501241030e009404a,0x1c01241180a2094068051],
  [0x1c01221180a8094064052,0x19016010c1030c20a8054,0x19014112410a0e0086058,0x15012410a0c80b0086061,0x1481221140d00a408a061,0x1841481301030d00a8064,0x1881501221050c40b0068,0x19014212110c0c80a4070,0x18115012410a0e0098086]]
private def S_P9_8 : Groups := [[0x1841481300d00a8062019007,0x1841481300d00a806401a007,0x1841481300d00a806201500b,0x1901481240e008c05203100b,0x1901441280c80a405203100b,0x1901481240c20a805403100b,0x19016010c0c80a205103400b,0x1841481300d00a806201600d,0x1c01241180a809206205400d,0x18214113010c0d00a8064013,0x1881421301050d00a4068013,0x1881421211140d00a4068013,0x1881501240c20b004c02a016,0x1811441300c80a405202a019,0x1a015010c0c409206102a019,0x19016010c0c20a405102901a,0x1841481301030d00a806401a,0x1841481301030d00a806401c,0x1481241120c40b008a051029,0x1841601121090c80b005402a,0x19016010c1030c80a4052031,0x1821411281140c80a4052031,0x1901601091060c40a8058032,0x19016010c1030c80a2051034,0x19016010a1050c40a8058034,0x1c01241181030a8094062051,0x1c01241181030a2094068051,0x1c01221141090a4098068052,0x1881501221050c40b0083068,0x19014412110a0c80a2085070,0x1811421281140c80a4092070]]
private def S_P9_9 : Groups := [[0x1881601140c40a105202a019007,0x1a015010c0c409206102a019007,0x1841501221090c80b006401a007,0x1c01221141090a4098068052007,0x1811441281120c80a209407000d,0x1811441221180c80a409207000e,0x1901481240c10a204602901a015,0x19016010a1050c40a8083058034,0x1a01501091060c8092085064038,0x1811421241180c40a8092070049,0x1c01221141090a809208507004c,0x1c01241121090a2098085068054]]
private def S_P9_10 : Groups := [[0x1811421241180c40a8092070049007,0x1821441211180c10a809407004a026,0x1c012411110a0a809208507004c043,0x1c01241121090a809108607004a045]]
private def S_P9_11 : Groups := [[0x1811421241180e009408a05104c032029]]
private def S_B9_1 : Groups := [[0xc40b008a06205082901500c8038007,0xd00a808606204903081500c8038007,0xc80a409206085102301480d00a8007,0xc40b008a08066205082901500c8038,0xd00a808608066204903081500c8038,0xc04a409108a06805204503080c8038,0xc04a20980850640520488290148038,0xc04a80920850700488460248190038,0xc04a409208906805104603080a8058,0xc80a209408066085102501880b0068,0xc80a409208066085102301480d00a8,0xe00920888850540490428380260218,0xe00920890848540488430380250228]]
private def S_B9_2 : Groups := [[0xc04a409108a06805204503080c8038007,0xc04a20980850640520488290148038007,0xc04a80920850700488460248190038007,0xc04a409208906805104603080a8058007,0xe00920888850540490428380260218007,0xe00920890848540488430380250228007,0xc80a109088067004604052a01500c8038,0xc80a409208066105084052a01500c8038,0xc80a109208066405084052a01500c8038,0xc04a409108a06805204503082030c8038,0xc04a809208506085804603102030c8038,0xc04a809208506405084a03102030c8038,0xc04a809208506085404a03102030c8038,0xc04a809208506085104a03402030c8038,0xc04a409108a06805204503082060c8038,0xc04a809208506085804603102060c8038,0xc04a809208506405084a03102060c8038,0xc04a809208506085404a03102060c8038,0xc04a809208506085104a03402060c8038,0xa409108a08066805204504053080c8038,0xc04a409108a08036805204503080c8038,0xc04a209808508036805084603100c8038,0xc04a809208508036405084a03100c8038,0xc04a209808508036405084a03100c8038,0xc10a049208c06085024a0380250148038,0xc10a049208c06085044a0380250148038,0xc04a40920890620580450302288148038,0xc04a409108a0620580450302288148038,0xc04a109208c0620580450302288148038,0xc04a40920890620580450304288148038,0xc04a409108a0620580450304288148038,0xc04a109208c0620580450304288148038],
  [0xc20a40904890604580450320288148038,0xc20a109028c0604580450320288148038,0xc20a109048c0604580450320288148038,0xc04a20980850640520488302290148038,0xa20940890806680520448405250188038,0xa80920850806700488460405248190038,0xc04a20940890520488450380248203038,0xc04a209108c0520488450380248203038,0xc04a20940890510488460380248203038,0xc04a20940890520488450380248206038,0xc04a209108c0520488450380248206038,0xc04a20940890510488460380248206038,0xc04a02920888850620540490380248038,0xc04a029088a0850620540490380248038,0xc04a809108606405204903082030a8058,0xc04a409208906805084603102030a8058,0xc04a809108606405204903082060a8058,0xc04a409208906805084603102060a8058,0xa409208908066805104604053080a8058,0xc04a409208908036805104603080a8058,0xc04a80920850640580430308203098068,0xc04a40980830680508450320203098068,0xc04a80920850640580430308206098068,0xc04a40980830680508450320206098068,0xc40a109808067004a0405248128098070,0xc40a809208067004904052481180a8070,0xc80a209408066085104052501280e0098,0xc80a409208067004184052301480d00a8,0xc80a409208066085104052301480d00a8,0xc04b008c08306805204482182031500a8,0xc04b008c08306805204482182061500a8,0xc04b008908606805404282182031300c8],
  [0xc04b008908606805404282182061300c8,0xe009808488305404904283202c0218106,0xe00940888830520490448380250228106,0xc40a049208886805024302502281c0118,0xc40a049208886805044302502281c0118,0xc20a04980848640502490288230150128,0xc20a80904850604540488248230190128,0xc08a109208c07004a0450288260190148,0xe009208908485104c04283402a0218184,0xe009208888505104c04283402a0218184,0xc04920888850540490428380260218203,0xc04920890848540488430380250228203,0xc04920888850540490428380260218206,0xc04920890848540488430380250228206,0xe00920888850806540490428380260218,0xc04a02920888850540490428380260218,0xe00920890848806540488430380250228,0xc04a02920890848540488430380250228]]
private def S_B10_1 : Groups := [[0xc08a109208c0620540490380248038007,0xe00920888850540490428380260218007,0xe00920890848540488430380250228007,0xc08a109208c0620540490380248106038,0xc08a109208c0806620540490380248038,0xc08a209108c06805204503402181840a8,0xc80a409208187004484302902281c0106,0xe009808488305404904283202c0218106,0xe00940888830520490448380250228106,0xc08a109208c07004a0450288260190148,0xe009208908485104c04283402a0218184,0xe009208888505104c04283402a0218184,0xe00920888850806540490428380260218,0xe00920890848806540488430380250228]]
private def S_B10_2 : Groups := [[0xc08a209108c06805204503402181840a8007,0xc08a109208c07004a0450288260190148007,0xe009208908485104c04283402a0218184007,0xe009208888505104c04283402a0218184007,0xc08a109208c07004a0450288260190148026,0xc08a109208c07004a0450288260190148034,0xc08a109208c0620540490380248106085038,0xc08a109208c0806620540490380248105038,0xc08a209408908066105204c0380248105038,0xc08a109208c0806620540490405380248038,0xc08a109208c0680510460340228184098043,0xc08a109408a0680510460320248184098043,0xc10a409208887004c04282a0218184150043,0xc20a409108887004904482a0218184160043,0xe009208888505104c04283402a0218184043,0xe009108888605204904483402a0218184043,0xe009108a08485404904283202c0218184043,0xe009108888605084a0450320290248184043,0xc08a109208c0680510460340228184098046,0xc08a109408a0680510460320248184098046,0xc10a409208887004c04282a0218184150046,0xc20a409108887004904482a0218184160046,0xe009208888505104c04283402a0218184046,0xe009108888605204904483402a0218184046,0xe009108a08485404904283202c0218184046,0xe009108888605084a0450320290248184046,0xc08a109808606205404903082c01300a8058,0xe009208908485104c04283402a0218184062,0xe009208888505104c04283402a0218184062,0xe009208908485104c04283402a0218184064,0xc08a209108c06405204903802181440a2068,0xc08a209108c06405204903802181440a4068],
  [0xc08a10980860680520450340228106098085,0xc08a209108c06805204503402181060a8085,0xc40a809208187004904282482301c0106085,0xe00920888850540490428380260218106085,0xe009208908485104c04283402a0218106085,0xe009108c08285204884503402a0218106085,0xe00940888830520490448380250228106085,0xe009208c0818540490428380248230106085,0xe009208908485084c04303802502281440a2,0xe009208908485104c04283802602181440a4,0xc08a209808506805404303102481220c40a8,0xc08a209808506805404303102481240c40a8,0xc10a209408848036085204c03802501180a8,0xc08a209108c08036805204503402181840a8,0xc08a209108c08066805204503402181840a8,0xc08a809208508036205104c03402181840a8,0xc08a809208508066205104c03402181840a8,0xc20a809408188036085104c03202501840a8,0xc20a809408188066085104c03202501840a8,0xe009408888305104a04483802502281240c4,0xc08a109208848426205404903802481180e0,0xc20b008908488066805404182502281a0105,0xc80a409208188067004484302902281c0105,0xe009208908488065804504283402a0218105,0xe009208c0818806580448430340290228105,0xe00920888850806580448430340290228105,0xc20a109408848037004904482c02281a0118,0xc20a109408848037004884502c02281a0118,0xc20b008848508036105404882c02281a0118,0xc08a109208848427004904602a02481c0118,0xc10a089208c08067004884602a0250190148,0xc10a089208848427004884602a0250190148],
  [0xc20b008848428186085104c02902601a0148,0xe009208888508035104c04283402a0218184,0xe009208888508065104c04283402a0218184,0xe009108a08488035404904283202c0218184,0xe009108a08488065404904283202c0218184,0xe009408a08188035204884503102c0228184,0xe009408a08188065204884503102c0228184,0xe00920888850806540490428405380260218,0xe00920890848806540488430405380250228]]
private def S_B11_1 : Groups := [[0xc08a109208c07004a0450288260190148007,0xc08a109208c07004a0450288260190148026,0xc08a109208c07004a0450288260190148034,0xc08a109808606205404903082c01300a8058,0xc10a089208c08067004884602a0250190148]]
private def S_P7_0 : Groups := [[0x0]]
private def S_P9_0 : Groups := [[0x0]]
private def S_C0 : Groups := [[0x7]]
private def J_C1 : Groups := [[0x2ea61d950c84000b9a876543210002e629d950c84000b987a6543210002e61da950c84000b98765a43210002e61d9528c84000b9876543a2100026ea1d950c840009b8a765432100026e1e9950c840009b876a5432100026e1d9690c840009b87654a32100026e1d950e88400098ba7654321000262de9950c8400098b76a54321000262dd9690c8400098b7654a321000262dd950e884000987ba654321000261eda950c84000987b65a4321000261ed9528c84000987b6543a21000261dae950c840009876b5a4321000261dad528c840009876b543a21000261d96e90c8400098765b4a321000261d96d0e884000987654ba321000261d952ce8840009876543ba210]]
private def J_C2 : Groups := [[0xba9876543210002ea5e1950c84000ba9768543210002ea5d9610c84000ba9765483210002ea5d950e084000ba7986543210002e9e5a150c84000ba7965843210002e9e59520c84000ba7965438210002e9da6150c84000ba7695843210002e9da5520c84000ba7695438210002e9d96610c84000ba7659483210002e9d9650e084000ba7654983210002e9d9524e084000ba7654398210]]
private def J_C3 : Groups := [[0x2ea61d950c84000ba9875643210002ea61d518c84000ba9875436210002ea615d90c84000ba9857463210002ea615d0d884000ba9854763210002ea6151cd884000ba9854376210]]
private def J_C4 : Groups := [[0xba9876543210002ea61d94d084000ba9876354210]]
private def J_C5 : Groups := [[0x6e6a1d950c84001b98a76543210006e5daa150c84001b9768a543210006e5d952a0c84001b976548a3210002a61d950ec840019ba8765432100066e29d950c840019b76a85432100066dda2950c840019b7654a832100066dd95228c840009a876543b210005dae6a150c8400176b98a543210005dae552a0c8400176b9548a32100021ea5950ec84001769ba8543210005da6e2950c84001769b54a83210005da6d5228c84000879a6543b210005d952e6a0c840017654b98a32100021d96a50ec8400176549ba83210005d9526e28c8400087659a43b2100021d950ea6c840008765439ab210]]
private def J_C6 : Groups := [[0x2ea61d950c84000ba9786543210002ea5961d0c84000ba9657843210002ea5950e1c84000ba9654378210006e9e5a150c84001ba7965843210006e9e590e1484001ba7964358210006e9da6150c84001ba7695843210006e9da50e1484001ba7694358210006e9d0e5a1484001ba7439658210006e9d0da61484001ba7436958210,0x2b9a87654321000ee69e1950c84003b9a76854321000ee69d5218c84003b9a754683210002629d950ec840039b7a8654321000e6de9a150c840039b7a5486321000e6de951a0c84000897a6543b210012e9da5610c84004ba769548321000661969d0ec84004ba7659843210012e9d96520c8400198657a43b21000661950e9ec840019865437ab210]]
private def J_C7 : Groups := [[0x2ea61d950c84000ba9875643210002ea61d0d9484000ba987435621000eea615d18c84003ba985743621000eea6151d8c84003ba9854736210,0xba7698543210002e99e5610c84003ba769438521000ee9da50d6084001b6a859743210012e29d6518c84004b8a759436210012e1e95258c84004b87a54936210,0x16ea61d590c84005ba9875463210006a61d950ec84005ba9857643210016ea615d18c84001a9875643b210006a61d0d96c84001a9874356b210,0x2ba978654321001ae69e1590c84006b9a7854632100021e5a950ec840069b7a5864321001a6de96118c8400078695a43b210012a5d90e16c84004a9764358b210,0x16e5daa150c840069786b5a4321001a5da2d528c840039876a543b210019e6196e90c8400679685b4a321000e25d9690ec8400576b954a8321000dda610e96c840037689435ab210]]
private def J_C8 : Groups := [[0x2ea61d950c84000ba9876534210,0x6e1d96a50c84001b8765a934210,0xaa61d950ec84002a9876534b210,0xba9854763210002ea6115cd884001ba9486375210,0xb65a74983210002d5a91e4e084002ba9486375210,0x3ba98756432100061d96528ec840018765493ab210,0x4b9a875643210001da16528ec840006758493ab210]]
private def J_C9 : Groups := [[0x2ae6a1d950c8400cb87a96543210042e1a69d50c84021b8657a943210066e1d5a690c84029b975468a321001ae1d0d5a688400bba8976543210036ea1e5950c84013ba8569743210062ea195e50c8402aba854679321008ae5d4d1a288400eb8a796543210052e29965d0c8401bb8a6579432100c2e29d51a4c84009b7965348a210056d96a25d0c8401fb65a879432100b6ddaa1164c84012b6597348a210076d95e6290c84035b748a6593210096d91e54e2884031b7546a89321008ed90d65e2884008b6534798a210,0x5ee6a1d950c84011b86a97543210046e1a695d0c84011b8675a943210046e195e690c84027b987654a3210006e1d950e6884016ba897654321005aea1e5590c84016ba865974321005aea159e50c84026ba876549321000ae5d950e288401cb8a976543210072e29e5590c8401cb8a659743210072e2959e50c84003b7965438a21003ed96a1e50c8402eb76a85493210092d925d4e288400fb658a97432100badda29164c84024b6479358a2100badd952a24c84024b6453978a2100badd9162a4c84024b6435798a210,0x6aea61d950c8401ab9a65874321006ae1ea5590c8401ab659a784321006ade15aa50c8401ab56789a43210012e1d950e688401eb978a564321007aea1965d0c84020ba86579432100aeea1d9524c84007b9765438a21007ae2a5d950c84020b8a79654321007ade55a290c8402bb8a54769321001ede50d962884020b65a8974321007ad96a1e50c8402bb76a8459321001ed965cd2288401eb5679a8432100aed52299e4c84007b4379568a2100aed9d16a24c84007b5634978a2100aed159e2a4c84007b3456798a210,0xa2e629d950c84033b975a86432100cee5d62918c84033b97564a832100cee5d51a28c84000a9876543b2100a26ea1d950c840339b57a86432100ce6d5e2918c840339b5764a832100ce6d5d1a28c840009a786543b2100cdd6e6a190c8403375b98a4632100cdd6e592a0c8403375b9468a32100021ea5950ec84033579ba86432100cd5e6e2918c84033579b64a832100cd5e6d1a28c84000789a6543b2100a1d952e628c840006543a987b2100a1d9526ea0c8400065439a78b210001950e1ea6c840006543789ab210,0xb2a26d51d8c8402cb976a84532100cae5d62918c8402fb97654a832100d2e5915e28c84005a9876543b2100b26ea1d950c840329b8a756432100b229526d9cc840349b5764a832100be6d51da28c840059a658734b2100bddae6a150c8403475a89b4632100b1dae516a0c8403275b9468a32100161ea50d96c84034579ba86432100bd526e29d8c8402c548a679b32100159668d21ec840325746b9a832100b19d16e628c840057843a956b2100b1159e2ae4c8400556349a78b2100150de15aa6c840053456789ab210]]
private def J_C10 : Groups := [[0x1ba987654321019aea5961d0c84066ba965783421019aea5950e1c84066ba96534782100bee9e5a150c8402fba79658342100bee9e590e148402fba79634582100cee9da6150c84033ba76958342100cee9da50e1484033ba769345821010ee950e5da084043ba5437986210,0x2ba987654321019eea5961d0c84067ba965783421019eea5950e1c84067ba96534782100c2e9e5a150c84030ba79658342100c2e9e590e1484030ba79634582100d2e9da6150c84034ba76958342100d2e9da50e1484034ba76934582102dee9d0e5960840b7ba7436985210,0xeea25d950c84005ba97865432100c6ea5da150c84031ba97658342100c6ea5d90e1484031ba9763458210052ea259d50c84014ba8965734210052ea2590dd484014ba896345721005eea5a1d50c84017ba968573421005eea5a10dd484017ba96834572105a6ea58e151c84169ba9635874210,0x12ea25d950c84041ba8769543210106ea1d964d084041ba8764395210106ea1d8d16484000ba798654321005aea259d50c84016ba896573421005aea2590dd484016ba8963457210062ea1a5d50c84018ba8695734210062ea1a50dd484018ba86934572105b6ea59610dc8416dba9654873210,0xeba987654321003aea5e10d948400eba965873421003aea50de1588400eba956348721003aea4d159e084039ba78569342100e6e9e590e148409aba79643582100e6e9da6150c8409aba76958432100e6e9d60d1a48409aba74396852100e6e9d0e596084039ba7345896210,0x10ba987654321037eea5e1914c840e2ba96478352101aeea5950e1c8406eba9436578210026e9e5a150c84060ba7965834210032e9a5d0e148408eba79634582100fae9da6150c8409cba67958432100e2e95e4d1a08409dba74396852100eee9d0e5960840a6ba6435897210,0x11ba9876543210382ea5e1914c840e3ba96478352101b2ea5950e1c840f5ba963547821002ae9e5a150c84061ba7965834210076e9e590e148408fba79634582100fee9da6150c840cfba76958432102d6e9da4d1608409eba74396852100f2e9d0e5960840d3ba7435896210,0x396ea1e54d908400dba87596342100eaea1d5a4d084036ba876439521026eea1d4d1a4840dbba897645321001aea259d50c84019ba8956734210086ea2590dd484088ba89643572100a2ea5a1d50c840acba96857432102c2ea5a10d5c840ebba96584732103baea59214dc84177ba9654873210,0x4eea25d950c840e7ba8796453210102ea1d5a4d084042ba8764395210296ea1d50da4840deba897645321001ee9e5618d08401cba895673421009aea2590dd48408dba896435721009eea5a1d50c840adba96857432102c6ea5a10d5c840edba86594732103aaea19254dc8416eba9645873210,0x386ea25d4d9084020ba87695432102e6ea1d964d084037ba8764395210346ea1d8d164840ddba79853642100a6ea259d50c840aeba89657432102aeea2590d5c84008ba869754321016eea1a55cd084023ba869437521022aea1a50d5c840f0ba965847321059aea59610dc8417fba9654783210,0x116e6a1d950c84046b9a7865432101cae69961d0c84077b9a657843210532e69d51a0c8400fb8965347a210152e9e5a150c840a1ba796584321041ee9e59160c8401fb9685347a210356e9da5610c8413bba76954832102dae59610de884140ba7549683210342e590e15e884040b9643587a210,0x45ba8976543210126e25e9950c84056ba876954321029eea1d5a50c84106ba9764583210076e6194d1e884044ba8976543210132ea259d50c84092ba89657432103e2ea25915cc84008b9785346a2102f2e29a55d0c8411eb8a69547321017ade1650da88416fba96584732105a2e5d520da8840eab9753486a210,0x11eea61d950c84048ba9786543210206ea595e10c8412dba97654832101a6e61950de884053b96a78543210282e5a9d610c84105b96a7458321007ae1658d1e884055ba679854321028ae99e5610c84108ba6794583210082e55a0d1e884144ba7549683210352e590e15e8840a5b9643587a210,0x46ba897654321011ee25e9950c84064ba87596432102a2ea195e50c84134ba976548321023ee61950de88404dba89675432102eaea2595d0c8411cba896547321016ee5e150da88404fb8a6975432102fae29a55d0c8411fb896a5473210172de1650da884152ba85496732103d2e5d4e11a8840edb9743586a210,0x48b897a6543210166e25da950c840d9b98756a432104f2ea5d9520c840b5b9865437a210112e5ea1950c8404eb98a675432102eee62995d0c8411db98a6547321016ae1e550da884050b896a75432102f6e25a95d0c84120b896a5473210176de1650da884175b8a6594732105b2de1524da88416eb8753496a210,0x4bb98a7654321012ee25e9950c840d8b98657a432104faea5d9520c840b7b9865437a21012ae629d950c84051b97a685432102fee62959d0c84121b98a6547321017ee1e550da884051b796a85432102fee25699d0c84121b896a547321017ede1650da884179b9854a6732105a6e1d524da88416db8743596a210,0x126ea619d50c84075ba9685743210202ea59d610c8412eba97564832101bee61914de884052b96a8754321028ee569da10c84133b96a57483210242e16518de884058ba679854321043ae99651e0c84063b9648357a21035ae99d6610c8413fba67594832102e6e55920de884042b9546387a210,0x1d2ea619d50c8404bba96857432101feea5da150c8412fba97564832103dee6194d1e884093b96a8754321015ee5e99610c84109b96a574832100c6e16518de8840a4ba67985432104d6e9d651a0c84091b9648357a21035ee99d6610c84041b9564837a2104f6e9d59260c840b8b9645387a210,0x1b6ea25d950c8406fba879653421007eea1d5a50c8409fba875439621034aea1d90d648406aba8976543210096e9e56190c8402dba8956743210302ea2590d5c8405cba9687534210176ea5a15cd0840c5ba96843752103beea19255cc84165ba86495372103c6ea59161cc84167ba9645837210,0x72ba89756432101f6e25e9950c84052ba875964321014eea1d5a50c8410cba9675483210186e61950de884070ba897564321013ae9e56190c84122ba896457321022ae5e14d1a884098b8a69754321031ae29a55d0c84027b7859436a210546ea55a11cc8414bb9753846a2105d2ea59161cc84165b9753486a210,0x84b897a5643210156e61d6990c84058b89756a43210506ea5d9520c840cfb9865437a2101c6e629d950c8404cb97a58643210136e5e95a10c84123b98a65473210226e1e550da8840c9b8a69754321033ade9a5610c840adb7859346a2105c6ea19255cc84167b8753946a2105dae299165cc8416bb7853496a210,0x75b98a7654321021ae25e9950c84054b98657a4321050ee69d9520c840d3b9865437a2101cee269d950c8404fb97a58643210142e9e55a10c84125b98a65473210256e1e550da8840c7b7a59864321032ade965a10c840b1b7859436a2105c2e615299cc84164b8743956a2105cae6151a9cc84166b8743596a210,0x79ba89765432101d2e25e9590c84093ba875964321015eea159e50c8410aba97654832100c2e61950de884078ba897654321025eea259d50c840c4ba8965743210062e5e150da884051b8a597643210492e29a551cc84094b7859346a210542ea59611cc840e8b9753846a2105e2ea59521cc8416ab9734586a210,0x1e6e6a1d950c84079b9a7856432101e6e69961d0c84079b9a5678432103fee69d9520c84005b8965437a210362e9e59610c8410fba79654832100d6e5a150de8840d8ba769854321043ee9da5160c84035b9658347a21043ee9d525a0c84035b9643857a21043ee9d15a60c84035b9634587a210,0x77ba89765432101eee25e9590c840a0ba875964321028eea19d650c84102ba976548321002ae61950de884071ba79865432102eee9e55a10c840faba896547321008ee5e150da8840c7b896a75432103f2e29a515cc8402bb7859346a21054eea59611cc840efb9753846a210552ea55921cc840f2b9745386a210,0x1f6ea61d950c84084ba978654321021aea595e10c8414eba975648321039ae61914de8840a8b97a6854321029ee5a9d610c84101b96a7458321002ee1658d1e8840d9ba679854321044ae99e5160c84037b9568347a210456e9d525a0c8403db9643857a2104dee9d51a60c8409fb9643587a210,0x1faea61d950c84085ba978654321021eea595e10c8414dba9756483210396e61914de8840a9ba79685432102aae9a5d610c84103ba7965483210036e5a150de8840daba7698543210446e99e5160c84036b9568347a210452e9d525a0c8403ab9643857a2104dae9d51a60c8409bb9643587a210,0x82b897a564321028ae61d6990c840d6b98756a4321044ee69d9520c8403fb9865437a2101c2e5ea1950c84092b97a586432102eae5e95a10c840fbb98a6547321008ae1e550da8840cab896a754321049ee29a515cc840b2b7859346a210566ea19255cc840f1b8753946a2105f2e699521cc8417ab8753496a210,0x7fb897a5643210292e25d6990c840d7b98756a43210442ea5d9520c84034b9865437a2101e2e5ea1590c84097b97a58643210312e5e95a10c840f9b98a6547321005ee1e550da8840bfb7a6985432104aae29a551cc840c1b7859346a21056eea59611cc840f3b7853946a2105eeea59521cc84173b8753496a210,0x7cb98a76543210206e25e9950c840d5b89567a4321045aea5d9520c8403cb9865437a2101cedea61950c84098b97a5864321033ae62959d0c840feb98a654732100b2e1e550da8840bcb795a86432104aee29a551cc840c5b7859436a210562e619295cc840ecb8753946a2105faea151a5cc8417fb8734596a210,0x7eb98a7654321021ee25e9590c840aab9875a64321036ae2559e90c84039b9865437a2101eae269d950c84099b98a67543210322e62995d0c840fdb98a654732100a2e1e550da8840cbb8a69754321049ae29a515cc840b0b7859346a21055aea19255cc840eeb8753946a2105f6ea59521cc84177b7834596a210,0x80b98a7654321020ee25e9950c840a1b98657a432104e2e699d520c8409eb8956437a2102fae5e96190c840bdba79568432104b2e629951cc840c2b8795436a21031ade56a190c840c9b795a68432104a6e29a551cc840b3b7859436a210556e251699cc840e9b7834956a21056ae6151a9cc840f0b8743596a210],
  [0x85b98a76543210216e25e9590c840a9b9865a7432102a6e2559e90c8409ab9865437a210322e9e56190c840ccb98a657432104a2e629951cc840acb8795436a210332e25a9d50c840c8b7a5968432104a2e25a915cc840acb7859346a21055ee615299cc840ebb8743956a21055ee2515a9cc840ebb7834596a210,0x1eeea619d50c8407cba968574321020aea5da150c84083ba967584321039ee61950de884064b96a8754321015ae5699e10c8410bb97a5648321018ae16518de884059ba5798643210436e9d651a0c84032b9648357a21050ae99d6520c840d1b9564837a210516e9d59260c840d2b9546387a210,0x4aea25d914c8400fba978463521002eea5da114c8401eba976483521018aea5d94e1084090ba9763548210372ea25d950c84024ba896473521006aea2558dd08408bba896453721008aea5a1d14c84089ba968547321016aea5a0d51c840e9ba96587432103b2ea5920d5c84164ba9653874210,0x392ea25d950c840e6ba879654321018eea1d524d8840d0ba8756394210352ea1d518e48401bba79684532100aaea2591cd4840b4ba89564732102beea25914dc8402bba96874532100b2ea5a11cd4840b2ba96854732102ceea5a114dc840f4ba86497532105a2ea18e515c8416cba9635874210,0x1a2ea25d914c840f7ba8796435210246ea1d524d884035ba87564932102e2ea1d518e484065ba8976453210056e9e56118c84096ba896473521030eea25914dc84094ba968745321017eea5a11cd4840c1ba96854732103a2ea1925d4c8416aba86594372103ceea59161cc84173ba9645387210,0x3daea25d90d484069ba87964532100caea1d524d8840b6ba87564932100f6ea1d518e484076ba8976354210232e9e560d908402eba8954736210336ea2558dd08405eba9687453210256ea5a11cd4840c2ba968453721052eea1925d4c840f2ba86395472105aeea59161cc8417aba9645387210,0xffba8976543210426ea1e5950c84109ba8769453210426ea1d5258c84109ba874569321000ae25d950e8840f9ba79865432103e6e9e5a114c840f9ba79548632103e6e9e515a0c84000b8976543a2105e6e9da5520c84015b8967543a2105e6e9d96610c84015b8965734a210056e2590dd6884015b8963457a210,0x42ae29e5950c8410ab8a76945321042ae29d5258c8410ab8a74569321000ee61d950e884110b87a96543210442e1e9a514c84110b87a54963210442e1e915a4c84004b9786543a2104fae1529da4c84068b9658743a2104fae151ea58c84068b9657834a2101a2e5950e1e884068b9653478a210,0x100a9b87654321045ea6de1950c84117a9b76845321045ea6dd5218c84117a9b745683210006629d950ec841179a7b8654321045e69eda114c841179a7b5486321045e69ed15a0c84001897a6543b210602e9da5520c840439876a543b210602e9d96610c8404398765a34b21010e61d90e96c840439876345ab210,0x40ae2a5d950c8410cb8a76945321041ae295d258c84134b8a47569321004ae619d50e884113b87a965432104e2e1691e58c84116b85a4769321004ee5a15cd2884141b876a95432104f2e1d295a4c840e1b9768453a21050ee1592a5cc840e4b9674835a2101b6e5914e1e8840f6b9653478a210,0x14cba8964753210406ea1e5950c8410bba8679453210416ea1d5258c84133ba8745693210046e25d950e8840fbba798654321048ee9e5a150c8411dba7945683210376e25d914e884155ba7695843210562e9d65920c84007b8967543a2105c2e9d92254c8401bb8956734a210096e2590dd688408cb8964357a210,0x14db98a6475321040ee61a9d14c84114b9867a453210446e61d5298c84136b986457a321003ae25d950e8840fdba79865432104a2e9e5a150c84126b97a5468321036ede614d92884157ba769584321055ae5d69920c84006b7958634a2105f6e1d16698c84021b7956834a210066de590e16884088b7953468a210,0x14f9ab875643210412a6de1950c84118a9b678453210466a6dd5218c84139a9b754683210042629d950ec8411a9b7a865432105226de9a150c841469b7a5468321038a25e94d92c84161b976a584321057ee5d69920c8400c9875a634b21060ae9d96610c8403b98657a34b2100e2259d0e96c840a69875346ab210,0x12eb98a7645321041ee619e950c84137b98654a73210516e61951e8c8406cb8976543a21047ee9e61914c84120ba79684532104aee5e95218c84076b7986543a21054ee1d29a54c84174b875a6493210092de56190e884159b9756a8432105c6e5d5a920c84029b7956843a210236de550e1a8840afb7954368a210,0x12fb98a7645321043ee619e950c84135b98654a732104f6e61951e8c84067b8976543a210492e5ea1914c8412ab97a68453210486e9e55218c84065b7986534a210542e1d29a54c84178b874a6593210052de56190e88415bb8746a9532105eee1d1a964c84016b7956843a21025ade550e1a8840c3b7954368a210,0x131b9a876543210466e29a5d50c8411bb8a679543210522a2d951e4c8406e98a76543b21046e2daa5d14c841198b6a7945321052229ad165cc8406e897a5634b210582e5969e10c84162a956b748321002661969d0ec841629a657b8432105826d59e920c8400989567a34b21027261d50e9ac8409c8957346ab210,0x108b987a564321044ae61d6918c8413fb98764a5321050ae61d1968c840e0b8975634a2103e2e5ea1590c840fab97a58463210472e5e99214c84122b97a56483210372de6158d288415aba76985432105cae9da5160c8402db7968453a2105fae5d92a14c8401cb7964835a210336de59520e8840b4b7963548a210,0x14eb98a7654321043ae61d6918c84140b98674a53210512e6195d28c840e3b8976543a2103f2e5ea1590c840feba795846321049ee5e99610c84129b97a5648321037ade61950e884152b976a85432105bee1d295a4c8401ab7968453a2105d6e5d1aa14c8402eb7964835a2102aede558e128840c0b7954638a210,0x118b8a79564321046ea6dd6118c84147b9a765843210526a6dd5920c840df98a76543b21046e69ee1590c841188b7a5946321052669ed9610c841479b7a5648321037e25e958d2c8415dba7698543210586a152d9e4c8408e9865a473b2105862915ae5cc8408e89564a37b2102766195ce92c8409d8956374ab210,0x130b9a87564321045ee29a55d0c8413ab9a75846321052ae69d5920c8406698a75463b2104ea6dea1590c841178b6a5947321052a6de99610c84066897a4536b210572e5d6a190c84163b957a64832100be619691cec841639b756a8432100be255928dec84181b97564a832100ce6195d28ec840338956473ab210,0x132a9b86574321046aa2da55d0c84139b8a649573210526e2991d64c8406b98a75463b2104e62daa51d4c8411a8a6b594732105262da9d254c8406b897a4536b21057aa596e1d0c841628b47a6593210182255a91cec84162b8746a953210182619528dec84183b97465a832100fa6195d28ec8403e8956473ab210,0x12db98a75463210436e61969d0c84115b98657a432104eee619d528c840f5b8976453a21047ae5ea1518c84125ba79586432104b2e9e55a10c8406ab7986345a210546e1d2a594c84154b874a695321022ede560d1a884176b9756a4832100aade55218e88417cb87465a9321009ade551a0e8840aeb7956348a210]]
private def J_C11 : Groups := [[0x2aea61d950c8400aba987563421002aea61d0d948400aba98734562105feea61d90d48417fba9874653210,0xaea61d950c84002ba987563421000aea61d0d9484002ba9873456210aaeea615d0d8842abba9854763210,0xeea61d950c84003ba987563421000eea61d0d9484003ba9873456210ab2ea615d0d8842acba9854763210,0x12ea61d950c84004ba9875634210012ea61d0d9484004ba9873456210ab6ea615d0d8842adba9854763210,0x1aea5e1950c84006ba978563421001aea5e10d9484006ba9783456210abaea615d0d8842aeba9854763210,0x1eea1e5950c84007ba879563421001eea1e50d9484007ba8793456210abeea615d0d8842afba9854763210,0x20ba986754321008eea5a15cd08412fba9875463210512ea61d14d88400bba987654321064eea619d0d484194ba9684753210,0x2eba98675432100caea5a15cd084138ba987546321052aea61d14d88400cba9876543210656ea619d0d484196ba9684753210,0x3bba876954321005eea61d58d08413eba9875463210932ea61d50d884038ba87695432106b6ea1da50d484183ba9874653210,0x26ba86975432100a6e9a255cd084130ba87954632104cae9e2514d8840bbb6a859743210e5ee29d64d18842f0b87a54963210,0x27ba86975432100aae9a255cd084131ba8795463210516ea1e514d88408eba9758643210e4aea5d60d18842e1ba7954863210,0x2cba86975432100cee9a255cd084135ba8795463210522ea1e514d884088ba9857643210b22ea5d610d8842e2ba7954863210,0x25ba96875432100beda6295cd084134b8a79546321051ee29e514d8840b5ba6859743210c5eea1964d1c84335b87a45963210,0x21ba869754321008ae9a255cd08412dba879546321050aea1e514d884089ba9857643210b8eea5d610d8842e4ba7954863210,0x6aea61d950c84059ba987564321017aea5e10d5884125ba98574632104aaea5d214d88430fba9854763210,0xfaea1e5950c8407eba87956432101a6ea1e50d5884129ba985746321091aea615d0d884391ba9854673210,0x6eea61d950c8405aba89756432101c6ea25d0d5884126ba98574632104b2ea5d214d884310ba9854763210,0x72ea61d950c8405bba98756432101caea61d0d5884127ba98574632104feea611d4d884311ba9854763210,0x76ea61d950c8405cba98756432101ceea61d0d5884128ba9857463210502ea611d4d884312ba9854763210,0x7aea61d950c8405dba98756432101d2ea61d0d5884141ba97584632104aeea5d214d8842c0ba9845763210,0x1eea619d50c840b2ba9675834210546ea6194dd0842b7ba9865347210002ea619d50c8410aba9867453210602ea619d0d4841f9ba9684753210,0x22ea619d50c840b0ba967583421054aea6194dd0842b9ba9865347210006ea619d50c8410bba9867453210606ea619d0d4841f8ba9684753210,0xb3ba96758342105e2ea5d94e10842bbba9865347210016ea5da150c8410cba976845321060aea5da10d4841faba9684753210,0x12ea1da550c84091ba9765834210556ea6194dd0842bdba9865347210002ea1d658d08410aba8759364210602ea1d64d18841b5ba9784653210,0x1aea1da550c84093ba976583421055eea6194dd0842bfba9865347210016ea1d658d08410cba875936421060aea1d64d18841b6ba9784653210,0x86ea59e150c84075ba976583421050eea59d4e1084313ba9763458210036ea615d8d084114ba9678453210676ea59e10d4841ccba9864753210,0xceea59e150c84069ba98657342105eeea61951cc842ceba986354721003aea615d8d084116ba9678453210682ea59e10d4841ceba9864753210,0xc6ea59e150c8406bba98657342105f2ea61951cc842d0ba986354721004aea619d50c8411aba968745321067eea59e10d4841cfba9864753210,0x6eba98657342105faea5d94e10843a3ba9865437210042ea5da150c84115ba967845321067aea59e10d4841d0ba9864753210,0x3aba86975432102dae9a255d0c84318ba8695347210052ea5d618d084139ba975846321091eea5d610d884325ba7954863210,0x3fba86975432102f2e9a255d0c842ceba8795436210062ea615d8d08413aba9758463210922ea5d610d884326ba7954863210,0x40ba769854321030ee9a255d0c842f1ba8795436210056ea1d658d08413bba8759463210926ea1d650d884328ba7954863210],
  [0x41ba679854321030aea1a55d0c8430aba8795436210066ea1d658d08413cba785946321092ae9e1650d884327ba9754863210,0x7eea5da150c84076ba967583421050aea5d94e10842c7ba976435821003eea59e150c84111ba9857364210672ea5da10d4841cdba9684753210,0x76ea1da550c84104ba97658342104eaea6194dd084314ba986534721003aea19e550c84112ba8769453210666ea1da50d4841b3ba9874653210,0xa2ea1da550c84106ba97658342104f2ea6194dd084316ba9865347210046ea19e550c84117ba8769453210686ea1da50d4841b4ba9874653210,0xfaea619d50c840ecba96758432104d6ea6194dd08431cba98653472100d2ea619d50c84112ba9857364210696ea619d0d4841f7ba9684753210,0x102ea619d50c840ebba96758432104daea6194dd08431eba9865347210122ea61d950c84119ba986745321069aea619d0d4841f6ba9684753210,0x47ba97685432103b6ea59d610c842c5ba98643572100d6ea619d50c84113ba9857364210906ea619cd1484210ba9583764210,0x7aea1da550c84090ba76958342105a6ea25d518c842e7ba9875436210042e9d6258d084113ba876945321066aea1da50d4841b7ba7894653210,0x8dba96857342105b2ea6194dd0842eaba9875436210036ea19e550c84111ba876945321065eea1da50d4841b9ba9874653210,0xc4ba96857432105d2ea5d94e10842f4ba98754362100deea5da150c84117ba97583642106a6ea5da10d4841fcba9684753210,0x42ba976854321032aea5a15d0c843a8ba98743562100daea619d50c8411cba985736421090aea619cd1484212ba9583764210,0xaee9e1a550c84103ba769583421059eea61d518c84305ba987543621004ee99e2550c8411cba876945321068ae9e1a50d484233ba8694753210,0x46ba8769543210422ea5a15d0c8439eba9875346210116ea1da550c8411aba8759364210916ea1da4d14841b8ba9784653210,0xc1ba98657432105f6ea5d94e108430cba9875436210126ea5da150c8411bba96784532106aaea59e10d4841fbba9864753210,0x43ba967854321031eea6195d0c843d6ba987345621012aea619d50c84118ba957836421090eea59e0d1484211ba9853764210,0x9fba679583421052eea1a54dd0842b0ba86953472102c6daa165d0c84150b8a759463210adae29d650d884177b86a43975210,0xa0ba6795834210532ea1a54dd0842b1ba869534721021aea5d6190c84154ba9758463210af2ea5d610d884264ba7953864210,0xb2ba6895743210546ea1e5518c842b7ba8795436210246ea615d90c84155ba9758463210af6ea5d610d884265ba7953864210,0xc9ba68957432105cee9da54e10843a6ba879435621024aea615d90c84166ba9658374210e6aea5d60d1884259ba6953874210,0xae9da6150c840a1b967a5834210536e61a94dd0842b2b986a53472102c6da5d6a0d084150b8965a374210adae25968d1c842b8b76a43985210,0xee9da6150c840a3ba679583421053eea1a54dd0842b4ba869534721021aea1965cd084154ba8659374210af2ea1964d1c843aeba6954873210,0x22e9da6150c840b4ba689574321054eea1e5518c842baba879543621021eea1d6590c84156ba8759463210afaea1d650d8843b0ba6954873210,0x92e99e6150c84060ba86957342104bee9a254dd084313ba8794536210232ea5d6190c8416cba7958463210bb2e9e1650d88435bba9754863210,0xc2e99e6150c8406fba86957342105d2ea1e5518c842c4ba879543621022aea1d6590c8413eba6859374210b2ae9e1650d88435eba9754863210,0xbeda9e6150c84071ba76958342105cae25e9518c84397b896a45372102bee5a169d0c84137b6895a374210b3ede25690d8842dbba6734985210,0x6ae9da6150c8405eba68957342104aaea1a54dd08430fba679345821022ee9e16590c8416aba8759463210ba2ea1d650d88435aba7954863210,0x8ee9da6150c84061ba68957342104baea1a54dd0842c7ba8795436210236e9e56190c8416bba9758463210baeea1d650d88435cba7954863210,0xb6de9a2550c840b7b968a57432104b2ea1a54dd084319b986a5347210192da2569cd084162b8975a463210c76de61294d884335b86953a74210,0xf6ea1a5d50c840b8ba68957432104fee9da54e10842c1ba8694357210252e9e16590c84164ba8659374210e72ea1d64d1884325ba6853974210,0x10eea1a5d50c840bfba6895743210526e9da54e10843a2ba879435621025ae9e56190c84168ba8659374210e7eea1d64d1884333ba6953874210,0x6ee9da6150c84063b869a5734210582e61e9518c84396b968a45372102f6da6169d0c84134b8965a374210c6ee25968d1c842f2b67934a85210,0x72e9da6150c84067ba6895734210586ea1e5518c842c3ba789543621023eea1d6590c84139ba8659374210e4eea1d64d188435dba7954863210],
  [0xbae9da6150c84070ba689573421058eea1e5518c842c5ba7895436210242ea1d6590c8413dba8659374210b26ea1d650d88435fba7954863210,0x2ae99e6150c840b3ba86957432105e2ea1e5518c842bbba789543621024eea1d6590c84157ba7859463210afee9e1650d8843afba9654873210,0x112e9a25d50c840beba869574321052ae99e54e10843a3ba7894356210256ea5d6190c84169ba6859374210e82e9e164d1884332ba9653874210,0x26da629d50c840b9b986a57432105dee25e9518c842b8b798a54362102e6e5a169d0c84177b8795a463210ae2de25690d8842abba7643985210,0x53ba987654321026eea61d590c84270ba9875463210052e61d90d6884191ba9876453210482e61d94d2884188b9876354a210,0x25eea61d590c8426cba987546321005ae61d90d68842c6ba985746321092ee61d18d688413db9874365a210,0x51ba9786543210262ea5e1590c8426dba9785463210056e619d0d68842dcba9857463210982e6191cd68842c9b9863475a210,0x52b97a86543210266e5ea1590c8426eb97a85463210066e1a5d0d68842deb9a85746321096ae25d18d6884329b9874365a210,0x54b978a6543210272e5e29590c84271b978a5463210062e19e50d68842dfba98574632109aae6191cd688432cb9874365a210,0x57b97a8654321026ade2a5590c8426fb78a9546321005ed9e610d68842ddba9857463210962e61d18d6884332b9874365a210,0x27aea61d590c84273ba987546321012ee61d90d6884192ba9876453210492e61d94d28841b2b9876354a210,0x56ba9876543210276ea61d590c84272ba9875463210132e5da10d6884334ba9748563210996e6191cd68843afb9873465a210,0x15eea1da550c840f0ba9675843210b52ea61d518c84247b9876435a210136ea619d50c841a7ba986745321048ee5d960d28841bdb9856374a210,0x14aea1da550c840f5ba7695843210be6ea61d518c8424db9876435a21013aea619d50c841abba976845321047ee5d960d28841c4b9658374a210,0x152ea1da550c840e4ba7695843210c36ea5e1518c8424fb9876435a21013eea619d50c841acba9768453210486e5d960d28841b7b9658374a210,0x146de29a550c840f6b976a5843210bfeea61d518c84256b9876435a210156e1e9a550c841afb78a6945321047ad9e560d28841c5b8659374a210,0xdfb9a685743210c0aea61d518c8425cb9876435a210142e1e5a950c841b0b8796a453210476dda164d288423eb8957364a210,0x15ade1a6950c840e3b97a65843210cf2ea61d158c84264b9876435a210162e629d950c841a8b8a69745321048ad9d624d28841b6b8695374a210,0xd7ba6985743210bdeea1e5518c84251b9768435a210362daa561d0c842fab8a75946321094ade5920d6884169b7694385a210,0x152ea5a1d50c840d4ba6895743210b46ea1e5518c8424ab9768435a21036eda2569d0c842fbb8975a46321094ede1924d68842e7b7684395a210,0x146e61a9d50c840d1b968a5743210b36e61e9518c84246b8769435a210382da6169d0c84301b8a75946321097ade1924d688435fb7684395a210,0x14ae61a9d50c840d5b698a5743210b4ee25e9518c84248b7869435a21037ae9a165d0c842fcba8759463210952e5d920d68843bcb7684395a210,0x14ee9a25d50c840d3ba8695743210b4ae9e25518c8424cb9678435a210396da9d6610c84300b8795a463210966dda124d68842e0b7964385a210,0x15ada9e6150c840daba8695743210ceae25e9158c84263b7869435a2103d2e99d6610c8433db8794a56321099edda124d68842bfb9764385a210,0x15ee5a29d50c840d9b698a5743210be2e1e69518c8424eb7689435a210376ea1965d0c842fdba7859463210956e59d20d68843a0b7964385a210,0x14ed9e6a150c840d2b968a5743210ce2e1e69158c8425fb7689435a210372ea5961d0c8430eb8a7594632109aede1924d6884398b9764385a210,0x1ceea1da54d084018ba976584321097eea61951cc842c8ba98653472100d2ea1d658d0841ceba8759364210476ea6191d4c84184ba9864735210,0x1eeea1da54d084019ba9765843210986ea61951cc842caba98653472100deea1d658d0841d2ba875936421047aea6191d4c84185ba9864735210,0x2a2ea1da54d084015ba769584321096eea25d518c8432aba9875436210126e9d6258d084219ba786945321047eea1a51d4c84186ba8694735210,0xacba87695342109aeea61951cc8432dba9875436210122e9d5a60d084227ba8769453210486ea19d254c84189ba8674935210,0x386ea1da54d084016ba6795843210966ea61d518c84333ba98754362100e6e95a25cd084211ba876945321048eea1a51d4c84187ba6794835210,0xe8ba8769543210132ea19d650c843b0ba987534621039aea1da550c841f8ba875936421048aea61d194c841b1ba9874635210],
  [0x62ba968753421057ee9e25158c84394ba86954372102f6da9d660d084172b8a64937521058ae1a94e5d0842f6b87a54936210,0x65ba86975342105beea1e5158c84395ba869543721023eea5961cd08424fba9658374210592e9e55218c842e5ba7854936210,0x6aba86975342105c6ea1e5158c8431cba8795436210412ea615d90c8425fba9758364210596e9e55218c84303ba7954836210,0xc8ba86975432105f2e9da4d610843d4ba8794356210416ea615d90c84258ba965837421059ee9a54e1d08439bba7953846210,0xd6ba9687543210cdeea1e5518c84261b9768345a2103cedaa561d0c8415cb7964835a210bfae1e95258c8425bb7694385a210,0xb4ba98756432103eaea61d0d94840fcba978435621078aea61d914c841e3ba9786435210792ea61d194c841e5ba9784635210,0x9fba9876543210286e6a1d590c840b9b97a8436521052eea5d2158c842b0ba9748536210536e69d1618c842b2b9a745836210,0xa0ba987654321028eea61d590c840e7ba9874365210532ea5d2158c842b1ba974853621053eea5d1618c842b4ba9745836210,0xa2ba9876543210292ea61d590c840e8ba987436521053aea5d2158c842b3ba97485362105d6ea6115d8c842b5ba9745836210,0xbaba8796534210302ea1e558d0840c7ba789436521094eea255d18c8431fba9857436210952ea6151d8c84320ba9854736210,0xc3ba98756432103baea61d0d94840cbba9784356210786ea61d914c841eaba978643521079aea61d194c841f3ba9874635210,0xa5ba98765432102bee5ea158d0840b7b9a7843652104c2ea58e15d084394ba9738546210582e698d61d084306ba9845736210,0xa6ba98765432102aeea61d590c840b8ba97843652104c6ea58e15d084395ba9738546210586ea58d61d0842edba9745836210,0xa8ba98765432102b2ea61d590c840e2ba98743652104ceea58e15d0842cbba97485362105daea6115d8c84307ba9845736210,0xa7b9a8765432103aae5ea1590c840b5ba97843652104caea58e15d084396b9a73854621057eea58d61d084308ba9845736210,0xebba8796534210306e9e2558d0840c6ba879436521094aea615d18c84322ba9857436210956ea6151d8c84321ba8954736210,0x352ea61d950c840d7ba8975643210a1aea1e5518c8408fb9867435a2107b2ea5e1914c841bfb9867534a2107b6e9e61194c84236b9786354a210,0x356ea61d950c840d9ba8975643210a12ea1e5518c8408eb9867435a2107aeea5e1914c841beb9867534a2107bae9e61194c84238b9786354a210,0xccba9876543210336ea25d590c84090b9867435a210b32ea5d2158c84249b9863745a210c26ea6115d8c84250b9863475a210,0xe0ba8975643210a36e29e5518c84094b8967435a2107c6e29e5914c841c6b8967534a2107d2ea61d194c8423fb9786354a210,0xefb97a8654321033ae269d590c84093b8697435a210c8eea615d18c84266b9873645a210c92e6a151d8c84268b8973465a210,0xcfba8976543210342ea61d590c84095b9687435a210bbaea5d2158c84257b9863745a210bbeea5d1618c8425db9863475a210,0xc5ba97856432102feea61d0d94840c9ba98743562107a2ea61d914c841e9ba987643521079eea5e1194c841f5ba9874635210,0xd1ba97865432109f2ea25d518c84103b9867435a210a52ea5d2158c8413bb9863745a210cfeea6151d8c84315b9863475a210,0x3caea25d950c840f4ba8795643210a0aea61d518c84086b9876435a2107beea61d914c841c1b9786534a2107c2ea5e1194c841c3b9768354a210,0xe3ba89765432109eeea61d518c84087b9867345a210a66ea615d18c84156b9863745a210cfaea6151d8c842beb9863475a210,0x102ba897654321040ae29e5590c8408bb9876435a2107caea25d914c841cbb9786534a2107cae29e5194c841cbb7968354a210,0xd2b97a865432109f6e269d518c84106b8697435a210a6aea615d18c84166b9874635a210d0ae6a151d8c84304b9874365a210,0xe5ba89765432109feea61d518c84107b9687435a210a7aea5d2158c84165b9863745a210e16ea6115d8c8439db9873465a210,0xe4b89a76543210a02e5ea1158c8408ab8697345a210a6eea615d18c84168b8974635a210d02ea6151d8c842e6b9874365a210,0xe9ba98765432109faea25d518c8408cb9687345a210a72ea615d18c8416bb9863745a210d06ea6151d8c842e9b9874365a210,0x3c6e5e29950c840dab897a5643210a06e1e69518c84091b8679435a210dd6ea615d18c843acb9864735a210ddae6a151d8c843b1b8964375a210],
  [0x362ea1e5950c840ddba9785643210a26e9e25518c84105b9768435a210d9eea5d2158c84331b9863745a210d9ae69d1618c8432eb8963475a210,0x36ee29e5950c840deba9785643210a32de269518c84108b7869435a210d92ea5d2158c84326b9863745a210d96ea5d1618c84327b9863475a210,0x35ae5e29950c840d3b879a5643210a1ee25e9518c84104b8679435a210e1aea5d6118c8439ab9864735a210de6e6a151d8c843bdb9864375a210,0x3ceea1e5950c840dcba7895643210a2aea5e1518c84092b9768435a210d3ee69d2158c84303b9863745a210dfee69d1618c84373b9863475a210,0x3d6e25e9950c840f0b879a5643210a0ee5e29158c84088b8679345a210e1eea5d6118c8439fb8964735a210de2ea6151d8c843bbb9864375a210,0x3feea5e1950c840fdba7895643210a16ea1e5518c84089b9768435a210d42e69d2158c842ebb8963745a210ddeea6151d8c84362b9863475a210,0x3dae29e5950c840dfb789a5643210a2eea5e1518c84096b7869435a210d36ea5d2158c842e2b9863745a210dfaea5d1618c8435eb9863475a210,0x402ea5e1950c84101b789a5643210a22e29e5518c8408db7869435a210d3aea5d2158c842e3b9863745a210e3aea6115d8c8435bb9863475a210,0x17eea5da150c84060ba96758342104b6ea5d90e148412eba967345821065eea615cd9084274ba986734521075eea5a11d4c84198ba9583746210,0x172ea1da550c84088ba9765843210922ea6194dd08424eba9865347210696ea1d64d9084275ba87594362106eaea6191d4c8422eba9784635210,0x19aea1da550c8408aba976584321092aea6194dd084251ba98653472106a6ea1d64d9084276ba87594362106eeea6191d4c8422fba9784635210,0x1faea619d50c840bcba9675843210522ea6190dd484171ba9864357210666ea615cd9084275ba986734521081eea5a11d4c8420aba9684735210,0x202ea619d50c840baba9675843210526ea6190dd484173ba986435721066eea615cd90841d8ba986743521081aea5a11d4c84209ba9684735210,0x83ba98675432102faea59d610c84163ba976435821066aea615cd90841d1ba98573462107f6ea560dd9084278ba9683745210,0x78ba9687534210296e99e560d084158ba76943852105c2e29d2558c8431bb8a7594362105e6e1e91658c84336b87a54936210,0x7aba869753421029ae99e560d08416dba8694375210936ea5d6118c84393ba965843721095ae9e55218c84330ba7954836210,0x7fba86975342103b2e9a255cd08417bba879436521093aea5d6118c84314ba975843621095ee9e55218c84331ba7954836210,0xf9ba86975432103eae9a255d0c84152ba769438521099aea59611cc843acba975834621099ee9a5521cc843adba7953846210,0x26aea619d50c840d3ba9675843210a62ea61d518c84139b9876435a210766ea619d14c84187b9875634a21082eea5a11d4c84234b9856374a210,0xf1ba96875432103cae9a615d0c84157b9768435a210ce6e29d6518c84262b7963845a210ceee1e95258c84269b7693485a210,0x28aea1da550c84087ba769584321099eea61d4d9084269ba89753462107faea1da514c84201ba78694352106f2ea1a51d4c84230ba7894635210,0xaeba876954321025aea5a15d0c8425eba9865347210826ea1d64d908422dba87593462108c6ea5e1194c84232ba9874635210,0xf8ba98675432103eeea5a15d0c84153ba97643582107faea615cd9084200ba98573462107feea560dd9084279ba9683745210,0x33ae9e5a150c840daba7695843210a82ea61d518c84154b9876435a210832ea619d14c84230b9685734a210836ea5a11d4c84239b9658374a210,0x336e5e9a150c840dbb976a5843210a8eea61d518c84164b9876435a210822e6299d14c8422fb8695734a21083aea5a11d4c8423ab8659374a210,0x101ba9867543210406e69a15d0c8416ab9876435a21083eea619d14c841cab9875634a21083ee69a11d4c841cab8957364a210,0x166e9da6150c84059ba6795834210496e9da50e1484125ba6793458210ba2ea5960dd084360ba8759436210d82e9e15258c842e8ba6953847210,0x1daea1a5d50c84077ba689573421050eea1a50dd484144ba6893457210ba6ea5960dd084362ba9758436210d8ee9e55218c842eaba6953847210,0x16ae9da6150c840bbb697a584321051ee25a90dd484170b896a4357210c1ae9d964e1084308ba6739548210bd6d9e90e6148431db76a34958210,0x1e6e25a9d50c840a7b967a584321049ae9da50e1484159b976a4358210bdae25968dd0842f5b6983a547210cdae1a54e9d0842cfb76a43958210,0x1f2ea1a5d50c840a9ba679584321049ee9da50e148415aba7694358210b96ea5960dd084361ba9658347210cc2e9a14e5d08432bba6953847210,0x212ea1a5d50c840eeba68957432104dae9da50e148417dba8794356210b9aea5960dd0843bbba9758346210caae9a54e1d08432dba6953847210],
  [0x272ea5a1d50c840d5ba6795843210a5aea1e5518c8413cb9768435a210da2e29d6518c8431fb7964835a210d52e1e95258c84305b7684395a210,0x262e61a9d50c840ccb967a5843210a56e61e9518c84129b8769435a210db6e29d6518c8432fb7964835a210e06e1e95258c84374b7684395a210,0x266e61a9d50c840d4b697a5843210a5ee25e9518c8413ab7869435a210da6ea1d6518c84320b9764835a210e42e1e95258c843beb7684395a210,0x366e99e6150c840cfb6a795843210a92e1e69518c84167b7689435a210d22e9e16518c84316b9763845a210daee29d1658c84322b7963485a210,0x3bee5a29d50c840f4b698a5743210a7ee1e69518c84155b7689435a210deae9e16518c843aab9764835a210e32e29d5258c843b2b7964385a210,0x3b6ea1a5d50c84085ba68957432104e2e99e4d2148417eba8794356210ca6ea5960dd08432cba9658347210b9ee9a54e1d0843bcba7953846210,0x3aae61a9d50c84064b67a958342105e6e25a90dd484137b6a793458210c42e99ce5214842d8ba7649358210bc2e1a4d69d0842f2b68a53947210,0x3c2ea1a5d50c8409bba6895743210a76ea1e5518c8413eb9678345a210d46e29d6518c842d5b7964835a210db2e1e95258c84333b7684395a210,0x3d6ea1a5d50c840f6b689a5743210a86e29e5518c8415db7869435a210d1eea1d6518c842cab9764835a210dc6e1e91658c8432ab7683495a210,0x3feea1a5d50c84100ba6895743210a8aea1e5518c8415eb9768435a210d56e29d6518c842ecb7964835a210e02e1e95258c84363b7684395a210,0x3f6ea5a1d50c84102b698a5743210a96e29e5518c8416cb7869435a210d4aea1d6518c842d6b9764835a210e12e1e91658c8435cb7683495a210,0x1beea59d60d08430aba9765384210f56ea59d4d2084011ba96587432106b6ea5d60d90841d2ba9768435210756ea59d214c84244ba9574836210,0x226ea19d64d0842ecba8965374210d8eea6194d1c8400bba8659743210672e9e164d9084274ba8759436210722ea6191d4c841c7ba9674835210,0x176ea1da550c843a0ba8965473210ef2ea61950dc8400cba7569834210906ea1d6518c841d1ba8769435210712e9e19254c841bdba7684935210,0x30aea59d610c842c4ba9765384210e9eea59d4d2084038ba9758643210686ea5d60d9084276ba9768345210816ea59d214c84229ba9674835210,0x20aea5da150c840c8ba9675843210bceea59cd16084045ba985764321068aea5d60d90841d6ba975834621086aea55ce1908428eba9673845210,0x232e9e19650c842e4ba9865374210d72ea6194d1c8400fba685974321064eea1d64d90841ccba8759346210726ea6191d4c841caba6784935210,0x1d2ea1da550c84095ba7865943210d7eea6194d1c84035ba875964321065aea1d64d90841d0ba8759346210716e9e59214c8423eba6784935210,0x1a2e9e1a550c8439bba9865473210efaea61950dc84012ba675984321090aea1d6518c841d6ba78694352108d6ea19d254c84234ba7684935210,0x1f6e9e1a550c84105ba8675943210dd2ea6194d1c84036ba875964321067ee9e164d90841d4ba785934621070aea5d9214c8423bba9674835210,0x1b6ea5d9610c843d4ba9765384210c2eea59d4d2084013ba965874321074eea59e114c841aeba9578346210916ea6151d8c841d4ba9764835210,0x1cae9da614d0840abba6795834210e92e99e54e1084014ba865974321093eea1d6518c84392ba8659437210972e9e15258c8432bba7854936210,0x202e9da614d0840c5ba6795834210f5ae9a2551cc84016ba8659743210942ea1d6518c84315ba875943621097ae9e55218c8432fba7854936210,0x39ee9da6150c840e7ba6795843210ab2e9da50e148404bba8759643210992ea19651cc843aeba8759346210992e9a1525cc843aeba7853946210,0x3eee9da6150c840fcba6795843210ae6e9da50e148404cba98576432109a2ea19651cc843b1ba87593462109a6e9a1525cc843b2ba7853946210,0x206e99e614d0840c4ba7695834210f56ea1a551cc84017ba6859743210946e9e16518c84316ba7859436210976ea5d5218c8432eba8754936210,0x99ba876954321035aea19d650c8434cba9784563210e4ee619d0d6884055ba9857643210772ea5da114c84186b9765834a21087ae9da1254c84235b9756384a210,0x9cba876954321034aea19d650c8434aba9784563210e4ae619d0d6884050ba9758643210776ea5da114c84189b9765834a210856e9da1254c84233b9756384a210,0x97b87a69543210396de5a1690c8436eba9875463210c96e61d90d688404db87a5964321076ae1e9a514c84183b7695834a21085ede1a5294c841b8b6857394a210,0x372e259d690c84370ba9875463210caee61d90d688404fb7895a64321077ee1e5a914c84184b7685934a2108aee299d254c8423bb7856394a210,0x98b78a695432103cee5da1690c84372ba9875463210cc2e61d90d688404eb87a5964321077ade29a514c84185b6795834a210892e1da5294c841c2b8657394a210,0x276de259690c8437dba9785463210ebae61d90d6884058b6785a94321085ae1da6914c841b5b8657934a210782e2a591d4c841b1b6785394a210],
  [0x31aea5da150c84084ba9675843210bc6ea5d90d608403cba9576843210866ea5d60d9084227ba9857346210692ea55ce19084277ba9673845210,0x292ea1da550c843adba9865473210ecaea25950dc84001ba6579843210802ea1da514c84203ba7869435210702ea19d254c84239ba7864935210,0x2aaea1da550c84092ba8675943210cbeea2594d1c8404aba857964321081aea1d64d9084204ba78593462108deea5d9214c8423cba9864735210,0x3deea5da150c840f9ba9675843210aeaea5d90d60840e6ba9857643210806ea5d60d9084203ba975834621080aea55ce1908427aba9673845210,0xefba87695432103c6ea19d650c84345ba9875463210af2e61d90d6884058ba596874321087eea5da114c841bcb9765834a210882ea59d214c841c0b9756384a210,0x38aea1da550c84107ba7865943210ca2ea6194d1c8403cba56897432107daea1d64d90841fbba87593462108eae9e59214c8423dba9864735210,0xccb87a69543210362e5da1690c84358b9a875463210b96e25d90d688404fb65a7984321086ede29a514c841bbb6795834a21088aea59d214c84237b8657394a210,0xd1b87a6954321033ee5da1690c84356b9a875463210b86e25d90d6884050b65a8974321084ede29a514c841b4b6795834a210886ea59d214c84231b8657394a210,0x402e1e5a950c840fdb89675a43210ba2e61d90d68840feb87a69543210896e1e9a514c841c9b7685934a21088ee699d214c841c7b7856394a210,0x376e1da5690c84383b9a875463210d86e25d90d688404eb6597a843210872de25a914c841bab6785934a2108b2e9da1254c8423cb7658394a210,0x342e1da5690c84382b9a875463210d76e25d90d6884055b6597a843210852de25a914c841b3b6785934a2108a2e9da1254c84232b7658394a210,0x3a6e1e5a950c840e9b78695a43210d6ae61d90d68840feba9758643210862e1e5a914c841b9b7685934a210862de1a5294c841b9b6758394a210,0x3fee1e5a950c840ffb78695a43210d82e61d90d6884109ba967854321089ae1e5a914c841c8b7685934a21089ade1a5294c841c8b6758394a210,0x302ea5d9610c843a2ba9765384210e9aea5d94d2084039ba957864321068eea55e0d90841dbba9678435210812ea5d9214c8422dba9864735210,0x37ae1e59690c8438bba9875463210e72e61d90d688404db6579a843210876e619e914c8422eb8657934a2108aae5e99214c8423db7685394a210,0x16ee9da6150c842edba8695374210ea6e99e550e08408eba865974321091eea1964dd08424dba8659347210d86e9e15258c8439cba6954837210,0x1aee9da6150c842f3ba8695374210ea2e9a2550dc84103ba875964321092eea1964dd084260ba8759346210dd2e9e55218c8439eba6954837210,0x1b2e99e614d0843a7ba8695473210bd2e9a254d1c84106ba8759643210986e9e164d908424cba6859347210e76ea59521cc84373ba9754836210,0x32ee99e6150c8431eba7693485210c32e9a250d5c84107ba975864321096ee9a164dd08426bba7958346210c12ea594e1d0843bdba9753846210,0x2b6e9da6150c84311ba6793485210b66e9da50d6084094ba695874321095aea1964dd08425cba9658347210b86e9a14e5d08435dba6853947210,0x32ae9da6150c842d0ba7694385210c2eea1a50d5c84108ba795864321096aea1964dd08426aba9758346210c16e9a54e1d0843beba7953846210,0x97b976a8543210336e19e9650c84346b978a4563210e46e19e50d68840e0b6a759843210dbee25d6918c84328b7864935a210e2ade255298c8439eb6784395a210,0x9ab796a854321035eda1e9650c8434bb798a4563210c52de1a50d68840d0ba6759843210daae61d6918c84321b8764935a210e26e1e55298c8439bb7684395a210,0xceb876a95432103cada1e9650c84344b897a5463210af6de1a50d688409dba6759843210deee61d6918c843abb8674935a210e36e1e55298c843adb7684395a210,0xe3b876a954321038ee19e9650c84343b987a5463210abee1da50d688409eb6985a743210df2e25d6918c843b0b6874935a210df2e1e55298c843b0b6784395a210,0xe4b876a954321026eda5e9610c84349b897a5463210b22de1a50d68840dfb76a58943210e22e9e16518c84399b8674935a210e3ee1e55298c8432db6784395a210,0xe9ba7698543210406ddaa1650c84353b978a4563210b5ee19e4d16884102b6a759843210d5ee25d6918c842e4b7864935a210d66de251698c842eab6783495a210,0x22ba9876453210092ea5e118d484061ba98754632101deea61d14d88410dba987654321062aea61d8d148418bba9783654210,0x2cba98764532100feea61d18d48406aba98754632101feea61d14d88410eba9876543210632ea61d8d148418fba9873654210,0x30ba9876453210106ea61d18d48406cba9875463210206ea61d14d88410fba9876543210636ea61d8d1484190ba9873654210,0x112ea61d18d484070ba9875463210216ea61d14d884110ba987654321063aea61d8d1484240ba9874653210,0x26ba9786453210096e9e2518d484062ba87954632101e2ea1e514d884159b9a857643210c66e69d20d58842d8ba9853764210],
  [0x27ba97864532100eaea5e118d484065ba97854632101eaea5e114d88415aba9857643210b06ea5d60d18842d9ba9853764210,0x28ba97864532100eeea5e118d484066ba97854632101eeea5e114d88415bba9857643210b0aea5d60d18842daba9853764210,0x29ba97864532100b6de26918d484063b8a7954632101e6e29e514d884158ba9857643210c5eea5d20d58842dbba9853764210,0x2aba97864532100f6ea5e118d484067ba97854632101f2ea5e114d88416dba9758643210c62ea5d20d58843a4ba9845763210,0x2bba978645321011aea61d18d484068ba97854632101f6ea5e114d88416eba9758643210c6aea5d20d58843a5ba9845763210,0x1fba8796453210082e9e2518d48405fba87954632101d6ea1e514d88415eba9857643210b5aea615cd18842d7ba8953764210,0x31ba879645321010aea1e518d48406dba879546321020aea1e514d88415dba8957643210b56ea615cd1884399ba8954763210,0x32ba789645321011eea1e518d48406eba789546321020ee9e2514d88415cba9857643210b82ea615cd1884398ba9854763210,0x53aea1da550c84156ba976584321098ee9e594e1084268ba769534821078ae9a1651cc84202ba6589437210702ea6151d8c841c1ba9584736210,0x128ba87695432104a6ea59d60d084303ba7865493210cc6e9da150e48410eba8659743210682e9a1651cc84207ba65794382106eaea5d5218c84184ba9574836210,0x12bba87695432104f6ea59d60d0842e0ba7865493210ccae9da150e484115ba865974321063ae9a1651cc84210ba65794382106f6ea5d5218c84188ba9574836210,0x57aea19d64d0842ebba7965483210d8ae9da150e48410dba8659743210676e9a1651cc841d7ba6579438210722ea5d5218c841c9ba9574836210,0x140ba8769543210596e9e19650c84391ba9765384210c9ae9da14d2484116ba6859743210632ea19651cc841f7ba65793482108baea59521cc841c6ba5784936210,0x141ba8769543210572e9e19650c842c9ba9765483210ca6e9da14d2484110ba685974321067aea19651cc841fdba6579348210712ea5d5218c841c5ba5784936210,0x5aee9e19650c842d7ba9765483210d6ee9da14d2484114ba685974321062aea19651cc841cdba657934821071eea6151d8c841cbba5874936210,0x133ba86795342104eeea5d9610c84322ba7865493210c12e9da150e48411bba8659743210786e9a1651cc841a4ba6589437210626ea6151d8c841beba9574836210,0x56eea19e54d08432eba7965483210dcee9da150e48410fba7569834210816e9a1651cc841d5ba6589437210616ea1d5258c841bbba8574936210,0x5daea1da550c84321ba9765483210ef6e9da150e484119ba675984321079aea19651cc84277ba658943721061aea1d5258c841bfba5874936210,0x146ba867954321059ae9da1650c84315ba9765384210c7ee9e194d2484118ba658974321068eea15a51cc841e8ba68593472108e2ea55921cc84231ba5964837210,0x5d6ea19e550c843abba9765483210ec6e9e5950e08410bba6579843210792ea15a51cc8427aba68594372106f2ea15d258c841c3ba5874936210,0x5baea1da514c84260ba9765834210576e9e59520c8425aba769543821074eea1965d0c8421aba65894372108d6ea6151d8c841c2ba5984376210,0xb6ba97864352102a6ea61d194c840adba9874563210516ea58e1d508416fba9638574210b0eea58d611c843a9ba9835476210,0xe1ba98764352102aaea61d194c840aeba987456321051aea58e1d508417aba9738564210e86ea5cd6118843d3ba9845376210,0xb0ba87964352103deea1e5194c840f8ba789456321098aea615d90c84263ba8957463210eaaea6151cd8843abba8954376210,0x9beea619d14c8429dba9764853210b4aea61951cc8403ab8769543a21076aea615d90c84039b8769543a210456e1d64d928841aeb8769435a210,0xa06ea5da114c8429fba9764853210d12ea5d9160c84003b8769543a21085aea615d90c84001b8759634a21042ee1d64d92884181b8759346a210,0x9f6e9e5a114c84296ba9764853210d22ea61951cc84027b8769543a21084eea615d90c84013b8579634a21046ee1d64d928841a3b8769435a210,0xa1ee9e5a114c84297ba9764853210d2eea61951cc8401cb8769543a210852ea615d90c84012b8579634a210466e1d64d9288419bb8769435a210,0x9f2e5e9a114c842a4b9a865743210d52ea61951cc8402ab8769543a210856e2695d90c84011b7589634a210462e1da514e8841a4b8769435a210,0xa22e5e9a114c842a5b9a764853210d66ea61951cc8401ab8769543a210862ea615d90c8400fb7589634a210452de164d92884198b8769435a210,0x28cba9867543210e2aea61915cc8403db7869543a21085eea615d90c8403cb7869543a21045ade164d92884244b7869345a210,0xd0eea5a151cc84008b8796543a210d0eea5961d0c84008b8795634a210022e1e50d96884008b8793456a210],
  [0xeceea61d518c84009a9876543b210eceea615d90c84009a9875634b210026a61d0d96c84009a9873456b210,0x283ba9687543210d26ea1a551cc84030b8697543a210d36e29965d0c84031b6895734a2104dae1e5518e884149b8794536a210,0x284ba9687543210d2aea1a551cc84028b8697543a210d5ae29965d0c8402bb6895734a2104cee1e5518e884146b8794536a210,0x285ba9687543210d3aea1a551cc8401fb8697543a210d5ee29965d0c84024b6895734a2104bae1e5518e884143b8794536a210,0x290ba9876543210edaea5e1518c8402da9867543b210edaade56190c8402d9a685734b2104dea61d518ec841379a784536b210,0x9c6ea5a1d14c84297ba8695743210b4eea1a551cc84041b8697543a210d92e29965d0c840bab6895743a2104e2e1a54dd28842d0b8795436a210,0x9c2ea1a5d14c84298ba8695743210b52ea1a551cc8403bb8697543a210dbae29965d0c840e1b6795843a2104aee1a54dd288431ab8695347a210,0x9b6e61a9d14c84294b986a5743210b32e61a951cc8403eb7698543a210dbee29965d0c840c5b6895743a21058ee1a54dd28842f3b8795436a210,0x9bae61a9d14c84296b896a5743210b46e25a951cc8403fb6798543a210d96ea1965d0c840c0b8695743a2105fae1a551ce88430bb8795436a210,0xa06ea1a5d50c8429fba8695743210d12ea1a551cc8400ab8697543a210cd2e29965d0c840b0b6895743a21054ae1e5518e8842b9b8795436a210,0xa0aea1a5d50c842a0ba8695743210d16ea1a551cc84006b8697543a210cf2e29965d0c840a2b6795834a21053ae1a54dd28842b3b8695347a210,0xa1eea1a5d50c8429eb8a695743210d3ee25a951cc84032b6798543a210ce2ea1965d0c8406cb8695734a2105cee1e5518e88431eb8794536a210,0xa1ae9da6114c842a3b8a695743210d62e25a951cc8401eb6798543a210c36ea1925d4c84066b8695734a2105eae1a551ce8842cbb8693547a210,0xa2aea1a5d50c8429aba7694853210e1aea1a515cc84047b8697543a210c02de992614c840cbb6895743a2105c6dda54e128843a7b8794356a210,0xa26ea5a1d50c842a4b7a694853210e26e29a515cc84044b6798543a210b76e9d92614c840c6b8695743a2105eedda54e128843d5b8793456a210,0x9eee5daa114c84299b976a4853210cfae5da9160c84007b7698543a210df2e29965d0c840b4b6795834a21054ee1a54dd28842bab8695347a210,0xa0ae5daa114c842a0b976a4853210d16e5da9160c84004b7698543a210df6e29965d0c840a4b6795834a2105d6dda54e128842b5b8695347a210,0x9fae9da6114c842a5b896a5743210d56e25a951cc84022b6798543a210e3ae9d96610c8405fb8695734a210512d9e54e128842c7b8693547a210,0xa02e61a9d50c8429db896a5743210d1ee25a951cc8402cb6798543a210dfaea1965d0c8406db8695734a2105f6e1a551ce8843a2b8695437a210,0xa1ae61a9d50c84298b796a4853210d32e25a951cc8401db6798543a210e0aea1965d0c84068b8695734a2105dad9e54e128843a1b8695437a210,0xa22e25a9d50c8429cba7694853210d42e61a951cc84020b7698543a210e12e25969d0c84077b6795834a2104b6e1a54dd2884313b8695347a210,0xa2eea1a5d50c8429bba7694853210e1eea1a515cc84042b8697543a210db2de592a14c840eeb6795843a210522dda54e128842c4b8694357a210,0xa36e61a9d50c842a3b976a4853210e2ee61a915cc84046b7698543a210dbade592a14c840e2b6795843a210502dda54e128842c2b8694357a210,0xa3e6e9e1950c842a69ba785643210ed26e9e1518c840027896a543b210f26e5e96190c840b9a8675934b2105dea5d94e12c842b8a9865347b210,0xa46ae5a1d14c842a99b78a5643210ee2ade25518c840258967a543b210efea6dd6190c8407997a65834b2105e6a59d4e12c842cfa9863547b210,0xa4a5ee29950c842a8a9b684753210ee662de9518c840298796a543b210f2ee9e56190c840eaa8675934b21051e69d94e12c8431da9865347b210,0xa465ee29950c842a8b897a5643210ede629ed518c8401b8796a543b210f2a6de96190c840b7876a5934b2105ca69d94e12c842f2a9875436b210,0xa4e5ee29950c842aab897a5643210eea629ed518c840268796a543b210f3269ed6190c840a7876a5934b2105c269d94e12c842f5a9875436b210,0x26eba8769543210cdeea5d9214c84347ba97645832101eae1da54d28841afba975864321077aea5d6118c84049b8659734a21074ee1d64d9288419eb8759346a210,0x271ba8769543210ce2ea5d9214c84349ba97645832101cae1da54d28841b0ba975864321077eea5d6118c84048b8659734a21073ee1d64d92884195b8759346a210,0x26cb87a69543210c02e6a195d0c8436cba98654732102dae1da54d28841a7b87a59643210766e1e96518c84038b6589734a21084ade1a514e884210b7869435a210,0x26db87a69543210bfae6a195d0c84371b9a86547321029ae1da54d28841abb87a59643210772e1e96518c84037b6589734a21086ade1a514e8841fdb8769435a210],
  [0xc3ae69d9610c8438fba97654832102aee1da54d28841acb8795a643210776e1e56918c84034b6579834a210a3ade16518e884278b8759436a210,0x9cade25a950c8437cba976458321039ee1da550e8841a8b79a58643210782de696118c840e6b5679843a2107e6e1d64d928841fab8759346a210,0x280ba8769543210b46ea5d9214c842f7ba9764583210196e1da550e88421bba9758643210822e9e56118c84010b8659743a2106aae1d64d928841dbb8759346a210,0x283ba8769543210b4eea5d9214c842f8ba976458321016ee1da550e88421cba9758643210876e9e56118c8400cb8659743a21069ae1d64d928841d8b8759346a210,0x27bb87a69543210ceeea6195d0c8433db9a865473210282de1a54d288420cb87a5964321087ede296518c84005b5689734a21080ae1da514e8841ffb7869435a210,0xa2ee1e5a950c84301b9a7645832102b6e1da550e884221b87a596432108a2e6295d18c84035b6579843a21082ae1d64d92884229b7859346a210,0x27eb9786a453210d5ee69d9214c84384ba976458321017ae1da550e884225ba975864321083ee1e56918c8400db7569834a210652de164d928841cdb7859346a210,0xe26e69d9610c84390ba976548321019ee1da550e88421eb8975a64321082ee1e56918c8400eb7569834a21090ee1d6518e884277b8759436a210,0x285b9786a453210d56e69d9214c84380b9a764583210166e1da550e884226ba975864321088ee1e56918c8400bb7569834a210676de164d928841d7b8759346a210,0xa26e25da950c84381ba97645832101f2e1da550e884224b9a7586432108aede616918c8404ab7659843a210682e1d64d928841d5b8759346a210,0xe32ea5d9610c8438db9a76548321028ede1a54d288420db8795a643210882de256918c84000b5679834a2109eae1d6518e884279b7859436a210,0x9fee1e5a950c8436fb9a7645832102e2e1da550e88420eb8795a6432108aaea1d6518c84045b6579843a2107dede164d928841fcb7859346a210,0xa2ae1e5a950c8436db9a7645832102a6e1da550e884222b8795a6432108b2e61d6918c84036b6579843a21081ee1d64d92884205b7859346a210,0xbeee69a15d0c84368ba96854732102f2e1e594d28842fcba9658743210da6ea59611cc840c2b8795634a21032ade250d968840edb8794356a210,0xbeaea5a15d0c8436bba96854732103b2e1e594d28842fdba9658743210daae699611cc840c4b7895634a210322e1e50d968840beb8794356a210,0xce6ea5a15d0c8433ab9a6854732102cae1e5950e88437aba9658743210deee699611cc840b3b8795643a2103e6e1e50d968840fbb7894356a210,0xf16e6a1d590c843c7b98a754632102c6a61d950ec843c79ba857643210f166e295d18c840b19a785634b2102c61ea50d96c840b1789a3456b210,0xf0eea61d590c843c8a89b754632102eea61d950ec843c89ba857643210f0e62e95d18c840bb87a95634b2102ee69e10d96c840bb789a3456b210,0xf12ea61d590c843c6a89b754632102f6a61d950ec843c69ba857643210f1262e95d18c840bd87a95634b2102f669e10d96c840bd789a3456b210,0xbe2ea1a55d0c8434bba7694583210206e1a5d4d28842eeb8a659743210d9ee299651cc840ebb6895734a2105f2e1e50d9688414ab8694357a210,0xbe6ea1a55d0c8434cba76945832101eee1a5d4d28842ffb8a659743210dcae299651cc840a8b6795834a2105bae1a50dd6884141b8694357a210,0xc8ee9da5214c84375ba76945832103dee1a5d50e88433db7a649853210e36e299255cc840fcb6895743a210546dda50e16884178b8694357a210,0xd06e9da5214c84377ba76945832101d6e1a5d50e884380b8965a743210d66de992560c84061b6795834a21050ae1a50dd688412fb6793458a210,0xd02e9da5214c84378ba769458321020ae1a5d50e884371b7964a853210e3ee299255cc840bfb6795843a2104d6dda50e16884174b8694357a210,0xd62e9da5214c84383ba76945832101f6e1a5d50e884372b7964a853210dc2de992560c840aab6795843a2104a2dda50e1688415bb7694358a210,0xedeea5a11d4c843c2a9b78546321018e5e9a150ec843d1ba7958643210f3aa1ed6518c840afa8675943b2104d269d90e16c84162a9764358b210,0xf36a2de5590c843d29ab7854632102861e9a550ec843d2a97b58643210f3629ed6518c840a1786a5934b210542a5d90e16c841509a673458b210,0x26cb976a8543210c26e5da9610c8433fb976a45832101fadda614d2884301b8965a743210db6e259691cc840c3b6795834a210ea2d9e54e128842c5b7695348a210,0x270b976a8543210c36e5da9610c8434ab976a45832101cedda614d2884302b8965a743210dc2e259691cc840acb6795834a210e96d9e54e128842c0b7695348a210,0x272ba7698543210c92e5da9214c84376b976a45832103e2dda6150e88433bb7964a853210e32e259295cc840fab6795843a210adedda50e168842bbb7694358a210,0x273b986a7543210cf2e5da9214c8437db976a45832103a2dda6150e88433cb7964a853210df6de592960c840e8b6795843a210ab6dda50e168842aeb7694358a210,0x26fb796a8543210bdee25a95d0c84348b796a45832101fed9e614d28842efba8659743210d9ae619691cc840c1b7695834a210f52e1a551ce8843a3b7695348a210],
  [0x27cb876a9543210b1ae5da9214c842dcb976a45832101a6dda6150e884381b8965a743210e2ade996520c84070b6795834a210bc6e1a54dd28843d6b6795348a210,0x284b876a9543210b52e5da9214c842f9b976a4583210172dda6150e884383b8965a743210e2ede996520c8405db6795834a210c1edda54e128843d3b6795348a210,0x27db876a9543210cdee25a95d0c842d2b796a45832101aad9e614d2884385ba7659843210dfee619691cc8406eb7695843a210e9ae1a551ce88430cb6795348a210,0x28dba7689543210bfede5a9214c84302b7a6945832102bad9e6150e884356b9764a853210e0ae5d92960c84074b7695843a210c4adda4d2168842dab6794358a210,0x28cb7a689543210b7ae5da9214c842dfba769458321031edda6150e884354b7964a853210e42e259295cc84085b6795843a210b3adda50e1688430ab8694357a210,0x27fba7698543210d0ae5da9214c84379b976a458321020edda6150e8842feb7964a853210c3ae259295cc840c9b6795843a210c72dda50e168842f4b6793458a210,0x292ba7698543210eda629ad1d4c843bfb896a45732101c65e1a950ec843bf8b694a753210eda25a92d5cc8407179685a34b210cd6a5d90e16c843359a673458b210,0x293ba7698543210ee2269ad1d4c843c09b87a54632101e1e61a950ec843c0b9785a643210ee261a92d5cc8407897685a34b210cdaa5d90e16c843369a673458b210,0x29097a6b8543210ee6ea1a51d4c843c2b896a457321016a5e1a950ec843cc8b694a753210f2e25ad295cc840b587695a34b210e5e699d0e16c842f09a673458b210,0x29186a7b9453210eeaea1a51d4c843c1a897b546321018a5e1a950ec843d09b785a643210f4661ad295cc840a587695a34b210c6e69d90e16c842f6a9673458b210,0x28f7698ba543210f4ae25a91d4c843cf8a97b546321027e1e5a950ec843cfa8795b643210f4a2da5295cc8409f78695a34b210adaa5d90e16c842b69a673458b210,0x5eaea1da50d484250ba976584321094ee9e59520c84168ba769543821076eea1965d0c841e9ba68594732108daea5611cd884237ba5984376210,0x295ba9687543210b36ea5a115cc84040b8796453a210d1aea5921d4c8402eb8794635a210202e1e5518e88406bb8794536a210,0x2a2ba9687543210d4aea5a115cc84021b8796453a210d4ee69921d4c84023b7894635a210182e1e5518e884076b8794536a210,0x2a1ba9687543210d46ea5a115cc84033b8796453a210e22ea5961d0c84043b8794635a2101bee1e5518e884084b8794536a210,0x2a7ba9876543210ed6e6a1d158c8402fa8976453b210ed66e291d94c8402f8a794635b210192a61d518ec840649a784536b210,0x299ba8769543210c92e29d9650c8433ab87a65493210532e19e54d28841efba8659743210882e9a1651cc8410cb8569734a210806da1651ce8841e3b6589437a210,0x29bb8976a543210c26ea1d9254c842fbb87a645932105bee1da550e8841edba965874321088adaa1651cc84113b6759843a2109dae15a51ce8841eab6589347a210,0x2a1b8976a543210b72e9e19254c842deb87a645932105b6e1da550e88421eba9658743210892daa1651cc84110b6759843a21074ae19651ce884219b6589347a210,0x294ba7869453210d0ae29d9650c8436bb879654a32104c6e1da550e8841ebba8659743210776e9a1651cc84117b8659743a21068ada1651ce8841e8b6579438a210,0x29ab8976a543210cfeea1d9650c84368b879645a3210516e1da550e8841eeba8659743210886da61691cc8411cb6759843a210686e19651ce8841e1b6579348a210,0x295ba7869453210d3ee29d9650c84367b879654a321049ee1da550e88421cba865974321077ee9a1651cc8410fb8659743a21067eda1651ce884206b6579438a210,0x29cb9786a453210d4ee29d9650c8438eb879645a32104aae1da550e884223ba86597432107cae5a1691cc84111b7569834a21062eda1651ce8841ccb5679348a210,0x2a2b9786a453210d42e29d9650c84377b789645a3210496e1da550e884226ba8659743210896e5a1691cc8410db7569834a210672da1651ce884274b6579348a210,0x29eb8976a543210d1aea1d9650c84364b879645a32104fee1da550e88421dba86597432107c6da61691cc8411ab6759843a210636e19651ce8841f6b6579348a210,0xdaae29d9650c84379b87a65493210586e19e54d28841dcb9865a7432107b2e5a1691cc84112b7569834a21079eda1651ce8841d6b6589437a210,0xd9ae29d9650c8437fb87a6549321056ae19e54d28841deb9865a74321086ee5a1691cc8410eb7569834a210812da1651ce8841d4b6589437a210,0xddae29d9650c8437bb87a6549321053ee19e54d28841f0b9865a74321087ee5a1691cc8410ab7569834a21080eda1651ce8841e5b6589437a210,0xf16de9a5610c843cfb76a95483210536a1da550ec843cf7ba659843210f15eda96520c8414d8a675934b210535daa10e56c8414d678a3459b210,0xf02de9a5610c843d0b76a95483210566a1da550ec843d07ba659843210f01eda96520c841598a675934b210565daa10e56c84159678a3459b210,0xf06de9a5610c843c6b76a95483210582a1da550ec843c67ba659843210f05eda96520c841608a675934b210581daa10e56c84160678a3459b210,0x2a9ba7698543210ed69e5ad610c843cba678b45932104b261da950ec843cb6a874b953210ed5e9a56d20c8412c89675a34b210b6e1e59528ec842db7869453ab210],
  [0x2aaba7698543210ee5ea5ad610c843c37b69a54832104ca25da950ec843c3b7965a843210ee69da56d20c8413298675a34b210c221e59528ec843087869453ab210,0x2a797a6b8543210ee2e5da9610c843d1a678b549321049a5e1a950ec843cc6a874b953210efd9e292d64c8415886975a34b210c66299d4e52c842d87869435ab210,0x2a886a7b9453210eeae5da9610c843c4a679b54832104c25e1a950ec843c87a965b843210f09da296d24c8415f86975a34b210e5a29d94e52c843068769435ab210,0x2a67698ba543210f1e9a5ed610c843d26a87b549321052dda62950ec843d2a6785b943210f1da9e56d20c8414b67895a34b210acaa1d90e56c842b28a673459b210,0x312ba867953421091aea5d9610c84257ba7865493210b8ae9da150e48418fba865974321082ae99d6520c8411dba97548632106ceea55920dc841c6ba5694387210,0x2cbba8769543210926ea5d9610c84252ba7865493210b9ae9da150e4841aaba86597432107aae99d6520c84121ba98547632106feea55920dc8423aba5784396210,0xb6aea1da550c8425dba7865493210d7ae9da150e484190ba76598432108a6e9a1651cc8411eba87549632106d2ea15924dc8423fba5874396210,0xc1eea1da550c84255ba8765493210eeee9da150e4841a6ba67598432107ceea19651cc8411fba87549632106fae961924dc8423dba9574386210,0x31aba876953421092eea59d610c84258ba7685493210b56e9e1950e4841aeba856974321084ae995e520c84120ba95748632108d2ea5d520d8841b8ba5964387210,0x2adba8769435210996e9e19650c84265ba7685493210abeea5d950e0841f9ba67598342107e6e995e4e1084124ba58749632106d6ea59520dc841b5ba9564387210,0x2b3ba876943521098ae9e19650c84266ba7685493210afaea5d950e0841e3ba67598342107fee995e4e1084122ba59648732108e6ea5d520d8841c3ba9564387210,0xf4eea1da550c84254ba8675493210e7ee9e5950e0841d8ba65798432107d6ea15a51cc84123ba85749632108e2e961d24d88423cba9754386210,0xe96ea1da54d08426aba7865493210e66ea5d950e0841cfba6579834210a3ae9a1651cc84120ba56849732108ceea15d24d88423bba9854376210,0x2aeba8769543210ebee9a1d524c843afba67854392105fee9d96610c841faba67594832107eae995e50e0841b6ba76549832106dae9d5924e0841b2ba5874396210,0x2c0ba8769543210e62ea19d524c8432cba6785439210656e99d6610c84240ba85694732109e2e995e50e0841b7ba7654983210622e961924dc8423eba6594378210,0xb1aea1da550c842ddb89765a43210d46e1e59528c84318b8679534a210646ea1965d0c8420bba67594832106b6e1965d0e884217b67a54893210846d9d6520e88418eb6579438a210,0xb36ea1da550c842eeb89765a43210d36e1e59528c84311b8679534a2106c2ea1965d0c84214ba6759483210642e1965d0e8841f1b67a54893210826d9d6520e884196b6579438a210,0x2fdb89765a43210de2e1e59528c842edb8769543a2106aee61969d0c841ebb9675a483210696dd96610e88422ab68954a732107d6d9d6520e8841d1b6579438a210,0x2efb89765a43210dfae1e59528c842d9b8769543a2106bee61969d0c84213b9675a48321063edd96610e8841f4b68954a732108b6d9d6520e8841d0b6579438a210,0x2b5ba7869543210eaaea19d524c843acba7685439210606e99d6610c841e5ba76594832109e6e995e50e084230ba7654983210706e95d924e0841b1ba9564387210,0xb32e9e1a550c842fab87965a43210d02e25d9528c84395b8679534a2106b2e9a165d0c841ecba76594832106a6e15a5d0e88420eb6a7548932107a6d95e520e88419ab6759438a210,0x2dfb97865a43210e22e25d9528c843a4b7869534a210646dda56a10c84215b6975a48321073ad59e60d288422bba965487321089edd5a520e884240b6759438a210,0x2fcb79865a43210e1ee61d9528c843a9b7869534a21069ed9e56a10c841eeb9675a4832109d6d59e60d288422cba96548732107ced5da520e884241b7659438a210,0x2d6ba8675934210b8ee9e19524c842e9ba678534921062ee9d5a60d084194ba6759483210662e959e4d20841b9ba965487321072ae99651ce0841cbba5964387210,0xcfaea1da550c84323b89765a43210ce6e1e59528c842b1b8679534a2107c2e9d96610c8420dba675948321060ae15a5cd28841a8b68754a932107fad9d6520e8841e2b6579438a210,0xd0eea1da550c84334b89765a43210cd2e1e59528c842acb8769543a21085ae9d96610c84216ba67594832105fee1965d0e884192b69854a732107e2d9d6520e8841f8b6579438a210,0x3a1ba7689534210c82ea1d9524c8439aba768543921066ee95da60d0841e7ba765948321090ee996250dc84187ba68549732108dae95d924e084232ba9564387210,0x375b89765a43210deae1e59528c842b4b8679534a2107bee5d96a10c8420cb9675a483210602dd5a60d28841e0b68754a93210802d9d6520e8841e4b6579438a210,0x386b97865a43210da6de259528c842c3b8769543a2107b6e1d96a50c841d9b6975a483210666d9d6610e884228b76954a8321090add5a520e8841e6b5679438a210,0xd06e61da950c8434eb79864a53210d4ae1e59528c8430fb6789345a2107cade996250c8420fba675948321065edd96610e884218b67a5489321064ed5da4e1288418ab6579438a210,0x385b97865a43210d96de259528c842c1b8769543a210822e1d96a50c841dab6975a483210632d9d6610e8841f4b76a54983210916dd5a520e8841fbb5679438a210,0x2c2ba7869534210c9ee9da1524c8439dba6875439210636e9d9660d0841fcba6579483210912e961a50dc84183ba85649732108bee9d9524e08423fba5694387210],
  [0xecea5dae150c843c99786b5a43210f265da2d528c842ab9876a543b210f25e6196e90c843c979685b4a3210aae25d9690ec843b376a954b83210aadda610e96c842ab7689435ab210,0xed261dae950c843c59786b5a43210f365da2d528c842b09876a543b210f35e6196e90c843c579685b4a3210ac2259d68d2c843b4769854ba3210ac1da610e96c842b06789345ab210,0xed62d9e6914c843b6b786a5943210f3a59e2d168c843109876a543b210f29e6196e90c843b6687b495a3210c5de5a128d6c843b576b854a93210c5e1a5d4e92c843106789345ab210,0xede2dda6914c843b7b768a5943210f1a5a1ed168c843949876a543b210f19e5a16e90c843b768b7495a3210e51a61d28d6c843b7768b54a93210e521da54e92c843947698345ab210]]
private def J_P7_1 : Groups := [[0xba9876543210002ea61d94d084000ba9876532410002ea61d94c850000ba9876532104002ea61d8d5084000ba9876352410002ea61d8d4850000ba9876352104002ea61d8c9504000ba9876325140002ea61d8c9441000ba9876321540002ea61d8c8541000ba9876321054002ea61cd95084000ba9873652410002ea61cd94850000ba9873652104002ea61cd89504000ba9873625140002ea61cd89441000ba9873621540002ea61cd88541000ba9873621054002ea61cc99504000ba9873265140002ea61cc99441000ba9873261540002ea61cc98541000ba9873261054002ea61cc85950000ba9873216504002ea61cc85815000ba9873210654]]
private def J_P7_2 : Groups := [[0x6ea61d950c84001ba9876543120006ea61d950c40801ba9876541320006ea61d9504c0801ba9876541032006ea61d590c84001ba9875643120006ea61d590c40801ba9875641320006ea61d5904c0801ba9875641032006ea61d518c84001ba9875463120006ea61d518c40801ba9875461320006ea61d5184c0801ba9875461032002ea61d950c84000ba9876543201002ea61d950c08400ba9876540321]]
private def J_P7_3 : Groups := [[0xba9876325104002ea61d8c8541000ba9876321054002ea61cd89441000ba9873621504002ea61cd88415000ba9873265104002ea61cc98541000ba9873261054,0x2ba9876543210006ea61d94d084001ba9876534201006ea61d94c904001ba9876532401002ea61d950c84001ba9876354210006ea61d8d5080401ba9876352410006ea61d8d4900400ba9876453210002ea61d8c9504000ba9876324510]]
private def J_P7_4 : Groups := [[0x2ea61d4d9048000ba9875364102002ea61d4d8508000ba9875361402,0x2ba987654213000aea61d5908c4002ba9875463210006ea61d950c84000ba9876543210002ea61d590c48000ba9875461320,0xaea61d94904c002ba987652410300aea61d94850c002ba987652140300aea61d89504c002ba987625410300aea61d89450c002ba9876251403]]
private def J_P7_5 : Groups := [[0xba9876542130,0x1ba9876432150006ea61d18c944001ba9874365210,0x6ea61d950c08401ba9876453201006ea61d90d484000ba9876543210]]
private def J_P7_6 : Groups := [[0x0,0x2ea61d95084c000ba9876524310]]
private def J_P7_7 : Groups := [[0xba9876543210]]
private def J_P9_1 : Groups := [[0x2ea61d950c84000ba9875643210002ea61d518c84000ba9875436210002ea61d50c984000ba9875432160002ea61d50c841800ba9857643210002ea615d18c84000ba9857436210002ea615d0c984000ba9857432160002ea615d0c841800ba9854763210002ea6151cd884000ba9854732610002ea6151cc858000ba9854732106002ea6150dd884000ba9854372610002ea6150dc858000ba9854372106002ea6150c9d84000ba9854327160002ea6150c9c41800ba9854321760002ea6150c85c1800ba9854321076002ea561d90c84000ba9587463210002ea561d0d884000ba9587432610002ea561d0c858000ba9587432106002ea5611d8c84000ba9584736210002ea5611cc984000ba9584732160002ea5611cc841800ba9584376210002ea5610dc984000ba9584372160002ea5610dc841800ba9584327610002ea5610c9c58000ba9584327106002ea5610c85d8000ba9584321706002ea5610c841d800ba9548763210002ea5521cd884000ba9548732610002ea5521cc858000ba9548732106002ea5520dd884000ba9548372610002ea5520dc858000ba9548372106002ea5520c9d84000ba9548327160002ea5520c9c41800ba9548321760002ea5520c85c1800ba9548321076002ea550e1d884000ba9543872610002ea550e1c858000ba9543872106002ea550e09d84000ba9543827160002ea550e09c41800ba9543821760002ea550e085c1800ba9543821076002ea550ca1d84000ba9543287160002ea550ca1c41800ba9543281760002ea550ca05c1800ba9543281076002ea550c861d8000ba9543218706002ea550c8601d800ba9543210876]]
private def J_P9_2 : Groups := [[0x1ba9876543210006ea61d94d084001ba9876532410006ea61d94c850001ba9876532104006ea61d8d5084001ba9876352410006ea61d8d4850001ba9876352104006ea61d8c9504001ba9876325140006ea61d8c9441001ba9876321540006ea61d8c8541001ba9876321054006ea5e1950c84001ba9786534210006ea5e194c904001ba9786532140006ea5e194c841001ba9786354210006ea5e18d4904001ba9786352140006ea5e18d4841001ba9786325410006ea5e18c9450001ba9786325104006ea5e18c8550001ba9786321504006ea5e18c8415001ba9768543210006ea5da14d084001ba9768532410006ea5da14c850001ba9768532104006ea5da0d5084001ba9768352410006ea5da0d4850001ba9768352104006ea5da0c9504001ba9768325140006ea5da0c9441001ba9768321540006ea5da0c8541001ba9768321054002ea61d950c84000ba9876542310002ea61d95084c000ba9876542103002ea61d9490c4000ba9876524130002ea61d949040c00ba9876521430002ea61d948500c00ba9876521043002ea61d8950c4000ba9876254130002ea61d895040c00ba9876251430002ea61d894500c00ba9876251043002ea61d88550c000ba9876215403002ea61d885410c00ba9876210543]]
private def J_P9_3 : Groups := [[0xaea6151cc984002ba985473216000aea6151cc841802ba985437261000aea6150dc858002ba985437210600aea6150c9d84002ba985432716000aea6150c9c41801ba9876321540006ea61d8c8541001ba987632105400aea5611cc984002ba958473216000aea5611cc841802ba958437261000aea5610dc858002ba958437210600aea5610c9d84002ba958432716000aea5610c9c41801ba9786321540006ea5e18c8541001ba978632105400aea5521cc984002ba954873216000aea5521cc841802ba954837261000aea5520dc858002ba954837210600aea5520c9d84002ba954832716000aea5520c9c41801ba9768321540006ea5da0c8541001ba9768321054006ea4c861d950001ba9321876504006ea4c861d815001ba9321786540006ea4c85e1941001ba9321786054006ea4c85da150001ba9321768504006ea4c85da015000ba9876543210,0x12ea61d950c84004ba9876543120012ea61d950c40804ba9876541320012ea61d9504c0804ba987654103200eea61d590c84003ba987564231000eea61d59084c003ba987564210300eea61d518c84003ba987546231000eea61d51884c003ba987546210300aea61d950c84002ba987654312000aea61d950c40802ba987654132000aea61d9504c0802ba987654103200eea615d90c84003ba985764231000eea615d9084c003ba985764210300eea615d18c84003ba985746231000eea615d1884c003ba985746210300aea619d50c84002ba986754312000aea619d50c40802ba986754132000aea619d504c0802ba986754103200aea6151d8c84002ba985476312000aea6151d8c40802ba985476132000aea6151d84c0802ba985476103200aea61519cc84002ba985467312000aea61519cc40802ba985467132000aea61519c4c0802ba9854671032006ea61d950c84001ba9876543201006ea61d950c08401ba9876540321]]
private def J_P9_4 : Groups := [[0x4ba9854732610012ea6151cc858004ba9854732106012ea6150dc984004ba9854372160012ea6150dc841804ba9854327610012ea6150c9c58004ba9854327106012ea5611cc984004ba9584732160012ea5611cc841804ba9584372610012ea5610dc858004ba9584372106012ea5610c9d84004ba9584327160012ea5610c9c41804ba9548732610012ea5521cc858004ba9548732106012ea5520dc984004ba9548372160012ea5520dc841804ba9548327610012ea5520c9c58004ba9548327106,0x7ba985432710601eea6150c85c1807ba9854321076006ea5a11cd484001ba9684732510006ea5a11cc854000ba9875642103006ea5a10dd484001ba9684372510006ea5a10dc854000ba9875462103016ea5e14c9841005ba9785321604016ea5e14c8419001ba9648735210006ea5921cc944001ba9648732150002ea615d90840c01ba9648375210006ea5920dc944001ba9648372150002ea615d18840c05ba9758326104016ea5d60c8581005ba9758321064016ea5cca15841005ba9732851604016ea5cca14419005ba9732586104016ea5cc960581005ba9732581064,0x8ba9875216340022ea61d4858c1008ba9875213640022ea61d484d81007ba9876541032022ea5e158c850008ba9785632104022ea5e14d8850008ba978536210401eea5e184150c802ba975863421000aea5d618c904001ba9857642130006ea615d90840c02ba975836421000aea5d60d8904001ba9857462130006ea615d18840c01ba9587216430006ea561c85900c01ba9587214630006ea561c85180c04ba987654321001aea61d18d484006ba987463520101aea61d18c944006ba9874632501016ea61d590c84006ba987436521001aea61d0d9480406ba987436251001aea61d0d8940405ba9875463210016ea5e14c9904005ba9785324610,0x26ea61d90d484009ba9876435120026ea61d90d440808ba9876543210022ea61d950c80408ba9876543021026ea5e1914c84009ba9786453120026ea5e1914c40808ba9786534210022ea5e194d080408ba9786534021026ea5da150c84009ba9768543120026ea5da150c40808ba9768354210022ea5da0d5080408ba976835402100eea61d950c84002ba987654321000aea61d950c48002ba987654310200aea5e194d084002ba978653412000aea5e194d040801ba9876543210006ea61d950c80401ba987654302100aea5da0d5084002ba976835412000aea5da0d5040801ba9867453210006ea619d14c80401ba9867453021006ea5a1d0d484001ba9687435201006ea5a1d0d408400ba9876543210,0xaba9876543210026ea61d18d484009ba9874632510022ea61d59084c008ba9875642103026ea61d0d9484009ba9874362510022ea61d51884c008ba9875462103022ea61d48590c008ba9875216403022ea61d48518c008ba987521460301eea61d950c84009ba9847635210026ea611d8c944008ba9857642130022ea615d90840c09ba9847365210026ea611cd8944008ba9857462130022ea615d18840c08ba9857216430022ea615c85900c08ba9857214630022ea615c85180c07ba9867543210022ea6085d590c008ba9821756403022ea6085d518c008ba982175460301eea6151d8c84008ba9821576430022ea60855d900c08ba9821574630022ea60855d180c07ba985467321001eea6150c9d84007ba9854326710]]
private def J_P9_5 : Groups := [[0x3ba986532741000eea6194c9c50003ba986532710400eea5a14dc904003ba968537214000eea5a14dc841003ba965873241000eea5961cc850003ba9658732104002ea61d950c84001ba9854762310006ea6151d884c001ba9854762103006ea5611c98c4001ba9584726130006ea5611c9840c01ba9548276310006ea55209d84c001ba9548276103,0x6ba987542631001aea61d50984c003ba9876435102032ea61d58c50080cba987563104201aea5e15188c4006ba978546213000eea5e1914c4080cba9785613402032ea5e1584c1080eba9658732104022ea5da14c900408ba976853204102eea5d4e1908400aba975486210302aea55d209840c02ba976835421000aea5da0d5048001ba9768354102012ea61d9508c4004ba9876542130012ea5e19490c4004ba9786524130,0x1eea61d90d484006ba987643512001aea61d90d440806ba984376152001aea610dd8540809ba987654321003eea5a151c84c00fba9685472103036ea5e11948c400dba978465230102aea5e1950c8400fba965874213003eea5961d0840c0dba9748562310036ea5d21588c040aba9768453210036ea5d9610c8400dba976584320102aea5d52188c400dba9756483210036ea5d5920c8040aba974568231000aea61d950c84002ba9876543201006ea61d950c84001ba9854762310,0x42ea61950dc84010ba9865437120042ea61950dc4080bba987654321002eea61d950c8040bba9876543021042ea5a151cc84010ba9685473120042ea5a151cc4080bba978653421002eea5e194d08040bba9786534021042ea5961d0c84010ba9658743120042ea5961d0c4080bba976835421002eea5da0d508040bba976835402102eea5d4e1908400bba975386420102eea5d4e1900840bba973568421002eea5cd5a108040bba973568402102eea4dd59208400bba937564820102eea4dd592008400ba9876543210,0x26ea61d4418d0809ba9875106324026ea61d440d90809ba9875103624026ea5e158c410809ba9785631024026ea5e14d8410809ba9785361024026ea5d618d084009ba9758632410026ea5d60d9084009ba9758362410016ea6191c944c005ba9864725103016ea6191c854c005ba9864721503016ea61909d44c005ba9864275103016ea61909c54c005ba9864271503,0x32ea6150c9c5800cba9854327106032ea6150c85d800cba985432170602aea5a10dc41480aba968437102502aea5921cd48400aba9648732510006ea5d4e19084001ba9753862410006ea5cd5a0410801ba9735681024012ea55ce05890004ba9573816204012ea55ce04990004ba9573812604012ea54dc61018804ba9537184026012ea54dc60118804ba9537180426,0x46ea6195cc48100dba9843521760022ea61d14c580808ba9847513062046ea5a1d4c84100dba9485327160022ea5e150d840808ba9485710362036ea5160dc984008ba9758463012022ea5161c058c80dba9543876210022ea55d2180c4808ba954780613200aea5d4ca1904002ba9735268140012ea6150dd840802ba9372561840012ea560d1c580805ba986754213000aea4c9d45920005ba9876524310012ea54e105c18804ba9354810762,0x3aea61d18d48400eba987463251003aea61d0d948400eba987436251000eea611d8d484003ba984763251002aea615d8c41080aba985763102400eea611cd9484003ba984736251002aea615cd841080aba985736102402aea615c418d080aba985710632402aea615c40d9080aba9857103624022ea6105cd894008ba9841736205022ea6105cc994008ba9841732605022ea6104dd894008ba9841376205022ea6104dc994008ba9841372605,0x12ba987643510203eea5e14d890400fba978536214003aea5e1914c40811ba9876432510046ea61d90c85400fba975863241003eea5d618c85000eba9768543102046ea619cd0944011ba986734215002eea61d950c84006ba984376152001aea610dd8494009ba9876543102036ea61d1894c400dba987462513002aea61d94d04080cba9875631420032ea61d58c49000dba9847265310036ea611c9944c00aba9867354102032ea615cd850800cba9857361240022ea61d8c9504008ba9876325140,0x12ba9876543210042ea61d9490c400fba987653421003eea61d94d08040fba987563241003eea61d58c90040eba9876543210042ea619d508c400fba986754321003eea619d50c8040fba985762341003eea615d88d0040eba9867534210042ea6195d0c8400fba986574231003eea6195d08c040fba985672431003eea6159c90c040eba986573241001eea61d950c84006ba987654321001aea61d950c80406ba987564231001aea61d5908c0403ba987654321001aea615d890c4006ba985762430100eea619d4d084003ba9865732410,0x4aea61d18d484012ba987463251004aea61d18c414812ba987463102504aea61d0d9484012ba987436251004aea61d0d8414812ba987436102504aea61d0418d4812ba987410632504aea61d040d94812ba987410362504aea611d8d484012ba984763251004aea611d8c414812ba984763102504aea611cd9484012ba984736251004aea611cd8414812ba984736102504aea611c418d4812ba984710632504aea611c40d94812ba984710362504aea6041d18d4812ba981074632504aea6041d0d94812ba981074362504aea60411d8d4812ba981047632504aea60411cd94812ba9810473625]]
private def J_P9_6 : Groups := [[0x3ba986543721000eea61950dc48003ba986543710200eea5a151cc84003ba968547312000eea5a151cc40803ba965874321000eea5961d0c48003ba9658743102,0xaba9865327410006ea610dd8548001ba9843761502012ea5a151c84c004ba968547210300aea5e158c904002ba9785632401012ea5961d084c004ba965874210300aea5d60d8904002ba9758362401,0xbba986543720102eea610d949c0406ba987654321001eea5a151c84c005ba9685473201042ea560d909c0409ba978653421001eea5961d084c005ba9658743201042ea54e1189c0409ba9768354210042ea55920dc80409ba9753862410042ea5518e1c80409ba9735682410,0xeea61d9490c4004ba9786435120012ea5e190d440804ba9784631520012ea5e118c540811ba9758362410016ea615d8c508005ba9857631402046ea5d4e19084005ba9856734120016ea6159cd04080aba9843276510006ea615d890c4001ba9857624301,0x6eea6150c9d84001ba9875421630006ea615c90580c02ba9821543076036ea5a0d1c854009ba9481623075036ea58e1d0841409ba941826305703eea590e1c944009ba9573821604026ea54dca0590000ba9876543210,0x1cba9832745106072ea60d149c58006ba9817352064072ea4e1c9504181cba938547216001aea460dc941901cba945832761001aea5ce05498101cba954387261001aea4dc609581006ba973528164001aea4dc946190008ba9876352410,0xeba987635412004aea5e14c9904015ba978534601201eea61d58c904004ba9875632401036ea61d8d5048012ba9758362410056ea5d60d9004807ba9857623410012ea615d88d0040dba9867345120052ea6151d8c80414ba984573620102eea6195d0c4801bba986547321006eea61590dc84001ba9876543210,0xcba987654321005aea61d4d1884016ba987534620105aea61cd50984016ba987354260102aea61d950c84016ba985736421005aea615cd9080416ba983752461005aea60dd4918040aba986753421005aea614dd8904016ba985376240105aea60d5c9904016ba983572640102aea6195cc90400aba984327651002aea60d099d4400aba9832465710,0x52ea5e10d8944005ba978532164002eea5e1908540c10ba9782341065052ea5d20d9484005ba975832614002eea5da109440c10ba9728340165076ea6195c90c401eba985372614007aea60d5c859000bba9843276510006ea610c49d94006ba9876315402026ea61049581cc09ba9814250673,0xcba987643521004eea5a151c84c013ba9685472103072ea5e0d9450801cba978365140204eea5961d084c013ba9658742103072ea5ce15850801cba9738561402072ea5d960d04801cba9765834102072ea5d58e104801cba975638410201aea61d950c84006ba9876543201,0xaba9786435210012ea5e14c9810404ba978532601406eea5e0d9450801bba9783651402056ea5961cc810415ba9658732014042ea5da1144c8010ba9768451302036ea6151c980c40dba985472601307aea5d58e104801eba9756384102026ea61d94d084009ba9876534201,0x20ba986543710204aea5a151cc84012ba9685473120046ea5a151cc4080fba987654321003eea61d950c48012ba965874321004aea5961d0c48011ba965874310203eea619d14c8400fba986745312003eea6151d8c8400fba985476312003eea61159cc8400fba9845673120076ea61950dc8401dba9865437120,0xeba9875321064056ea61d0d9480404ba9873426510036ea5e14c980500fba9875241603056ea611d8c944004ba983724560103eea615d0984c00dba9758230641042ea608dd4581010ba983257614000aea6149c590c002ba9825174603026ea6191c540c809ba9846170523,0x86ea6195d0c40816ba9685327410052ea5a150dc04807ba9783251640036ea5e15188c041cba987653412005aea5960dc850014ba965847310201eea5ce08551801cba9867543210036ea5d610980c41fba986475321007aea6195d0c8401eba985673412005eea6150dd884010ba9865473120042ea61590dc84002ba9876354210,0x82ea5e19094c4011ba9867542310056ea59e11484c015ba9678452103052ea5da14490c014ba9768512403046ea6195d0c84015ba9674851230056ea59d214480c14ba9765814230052ea5d9605080c0aba9876543210036ea61d8d504800dba9876354102036ea61cd9450800dba987365140202eea61d9450c800bba9876514302,0x86ea61d91484c021ba978654231004aea619d490c4012ba968725413004eea61d950c84016ba9768541320056ea619d508c4015ba9687452130066ea6191d4c84018ba987465321005aea5e158d048015ba9875634201052ea5e159084c016ba9875364210056ea5e14d9008414ba987546231001eea61d950c84004ba9876543210012ea5e1914c48005ba9876541320,0x20ba9876543210082ea5e1914c8401aba9876435210066ea61d90d484019ba987643520104aea61d950c84012ba9876543201046ea61d950c8401aba9874653210066ea61d194c84019ba987465320104aea61d58d084012ba9875634201046ea61d58d084012ba978536421004aea5e14d9080411ba978536421004aea5e0d51884012ba9783546201046ea5e0d51884003ba9876543210,0x21ba9874321605086ea5e10c9854018ba9768543210052ea619cd4850014ba968735120405eea61d948410c14ba9863754021052ea5a0dd4104817ba987562431003eea61d8950c401bba9873265140072ea5e0c9944101cba987326154006eea5e0c9854100fba9872651043042ea61d88550c010ba9786214503042ea61c984c15010ba9782610345,0x82ea61d9490c4021ba9876425130086ea61d909440c21ba9874621530086ea61d188540c20ba9867542310086ea619d1484c021ba9867452103086ea611d8494c021ba9847612503082ea6195d0c84021ba9864751230086ea6191d4480c21ba9846715230086ea6119c5480c0cba987654321003aea61d8d504800eba987635410203aea61cd9450800eba987365140203aea60dd8550800eba9837615402]]
private def J_P9_7 : Groups := [[0x6aea6150c9d8401aba958436127006aea55218c481c1bba9541873620,0x36ea61d0c9944001ba9685347012036ea611cd8944001ba965837401200aea6151d8c80402ba9845736201,0x16ea61950dc40810ba987436251000aea5a14dd004810ba984763215000aea5961cd040803ba9854763210,0x1eea5da0c9504004ba9876435210012ea61d90d480407ba9763852410012ea61d194c84004ba9874653201,0x16ea61d91484c00dba967824513003eea5da10c548001ba9786452130022ea5d8e15084006ba9864752301042ea59d20944c002ba9785642130,0xeba986742513003aea5a1c9054c000ba9876542130012ea6191d484c006ba965487210303eea5a0dc8550001ba986573204103eea618c9d450001ba9685370241,0x46ea5a10dc854000ba9685472103076ea5e054c189011ba9648732150002ea5961d0840c1dba9718350624076ea5d4e0580901dba9735186024,0x22ba987215436008aea5e094518c011ba987643521004aea61d90c944012ba9786342150026ea5d8e15084006ba9874653210052ea61d1894c4013ba9784632150052ea5e109944c013ba9874362510,0x72ea610d49c4181cba9845321760072ea521c48d4181cba9481725360072ea5460d91c801cba9154768320,0x1ba9874261035062ea5a0540dc9014ba9648732150006ea5d6188c05019ba961805273400aea5c49a00d1418ba9724086135,0x42ea5d60d9084010ba975836420103eea615d08d8400fba9857423601042ea5d4e18904010ba975386240103eea6151c98c400fba9854726301,0x3aea5d610984c012ba965843710204aea5da0c8550001ba976842105303aea5d521884c012ba965487310204aea5d8e04950001ba9764812053062ea61d4d8410818ba9873516042,0x86ea61d4d1884021ba9875346201086ea61cd50984021ba9873542601086ea615cd9084021ba9857364201086ea60dd49184021ba9837524601086ea614dd8904021ba9853762401086ea60d5c9904021ba9835726401,0x1eba9785362140036ea5d6188c50010ba956873120404eea5da04914c002ba9768125043052ea560dc588101aba986573412008eea59d0e1440818ba9875463210,0x7aea61d0d885401eba986347120508aea61c50c994005ba987421605307aea611d8c85401eba983674120508aea605cd0994005ba984712605308aea610dc5881405ba982174063508aea60d05d881405ba9812470635,0x1eba986542710307aea5a151c84c015ba9658732410036ea5961d0c4800dba956873410200eea61d884150c1bba9875641320066ea61d518c84019ba9785436201,0x8aea61949c4c100fba975832614004eea59610dc40806ba976832154000aea5a1c480d5012ba9852713640076ea6195cc410823ba9863172540062ea5a109c054c19ba9872106543,0x96ea59610dc84007ba9874653210022ea59521cc48008ba9654873102036ea61d58d08400dba9875634201036ea5e14d908400dba978536420103aea5e150d88400eba9785436201,0x7aea61d9508c401eba978645231009aea5da10d48040bba9864752310026ea61d194c84008ba9874653201056ea61d94c90400dba9876543210056ea5e18d490400dba978645321005aea61d8c950400eba9876435210,0x21ba9876154032086ea5e19450c0821ba976854132002aea6191d4c84017ba975864310205eea5e158d048011ba968754302105eea61d4d9084011ba9867453201046ea61d90d484000ba9876543210,0x8aea619d0c414826ba965847231005aea6191cd48401fba9756824130036ea5a15c850c011ba9865742301052ea559e0c41080fba978546132004aea61951c8c0423ba965847302104eea61d90d484002ba9876543210,0x22ba987654203107aea5a1cd0548008ba9846752310056ea59d214c40810ba9857631420042ea6195c50c0814ba968573401207eea6194dd084014ba987645230104aea619d0d484001ba9867543210,0x21ba987654321009eea5e18d0944027ba9768435210026ea5219d484c017ba9876543210082ea5d618c90401fba9857623410042ea5e1950c84020ba978536421007eea61d4990c4010ba976845231003eea61d90d48400fba9867342510,0x27ba986532710409eea5a14dc850027ba965873241004eea6195c850c013ba9685712403092ea5961d080c413ba9856271340092ea5a151c8c0413ba9658172043092ea619509cc4013ba958621730404eea55a049c0d003ba9876543210,0x9eea6195d040c827ba968754130209eea59e150c48027ba9765843210056ea61951cc84015ba968457312005eea5d5920c40817ba9765481320056ea59215c4c0815ba946587103201aea61d950c84006ba986754230101aea5a15d080c406ba9658740213,0x9aea615d90c48026ba958674312009aea5da150c84026ba967584321002eea61d0d948400bba943876512002aea61d950c84009ba9876543210022ea61d950c84008ba9658743120026ea5e194d084008ba9786534210022ea55a1cd048004ba9876543210,0x96ea61d950c84025ba9785643210096ea5961d0c84025ba9567843210032ea61d950c8400bba987654321002eea61d950c8040bba986754231002eea619d508c0407ba987654321002eea5a1d490c400bba968752430101eea5e194d084007ba9768532410,0x5ba9872104365056ea611cc9944014ba9758426103052ea5d609058c01aba987654321004eea614dd0984018ba986573412004eea614d1d880418ba9865371402,0x86ea6195cc481021ba968537214005eea5960c9d04011ba9578426103046ea5d609058c01cba9876154320092ea5d9208d4401dba9785634120092ea59d0a14c041dba9875361402,0x5aea5960c9d0400eba965843712003aea55a0d1c40819ba976854302105aea594e1c90400eba965487312003aea5591e0c40819ba9765834021066ea5d90e1408419ba9763458021,0x7eea55208dd84012ba957842610304aea5d609058c01dba976854321003eea59521c84c00fba956478120304eea5d4a04d90018ba976482503104eea55c8618c1018ba9674280513,0xa2ea61d950c84020ba954723861008eea61d8d1448023ba9786431520092ea5e18d0854020ba954387216008eea61d158c84024ba987462531008eea61cd84914024ba978426351008eea5e0c59094023ba9871236540],
  [0x96ea61d90d484026ba985743612009aea615d0d84081eba987654231007aea61d9508c0425ba987465321009aea6151d8c48026ba985476310207aea61d5890c401eba987562430107aea61d0994c401eba987426530107aea61c9158c401eba9872456301,0x28ba987645302109aea61d9094c0427ba986743512007aea619cd4508021ba987651340208aea619d14c08426ba987465231009eea6191d4c40821ba987563142007aea618dc5500822ba986473501209eea61cc99504022ba987526140308aea61c94590c005ba9876543210]]
private def J_P9_8 : Groups := [[0x2ea6191d4c84006ba954876210301aea5611c984c006ba9854276310,0x2ba986475231000eea551e18804c05ba9864275310,0xaba9768352410012ea5d92094c4005ba9457826031,0x9ba9876325104026ea5e18d4850009ba9768532410,0x1ba9874365210006ea50e1d9448000ba9876543210,0xaba985732640102eea615cc981040aba985376241002eea614dd8805009ba9853276410,0xbba986573104202eea5a1d4c500806ba976548310200eea59215c4c0803ba9465871032,0x11ba9654387210006ea5a1d490c4001ba9687524301,0xaba986754312002aea5a15d0c48010ba943658712001eea5e194d084002ba9876543210,0x13ba984765213004eea5219d484c013ba976845231004eea59d2148c4016ba976548321001eea61d950c84007ba9658743120,0x16ba983765402105aea4e19d5008416ba976835420105aea59ce15080416ba976548321005aea59d50e084000ba9876543210,0x10ba9876543210042ea5e1590c84010ba9658743210042ea559e10c84018ba9765483210062ea59d50e084001ba9876543210,0x11ba9876543210046ea5e1590c84011ba9658743210046ea559e10c84011ba9654387210046ea5590de084011ba9546372810,0x2aea5d610d880410ba975486231000eea5e18d4904004ba9876325410,0x1ba986427531001eea5950e1c48002ba987436520100eea61d4d8900403ba9785326401,0xbba978542360101eea52189d44c006ba9875364210022ea5d18e0548005ba9854372601,0x2eea61d90c944009ba9758436210022ea61d4d9048005ba9786345210,0x6aea6191c0c5481aba968473051205aea594e1d084006ba976835410203aea5e195084c00eba9876524310,0x56ea61d508c58007ba976328541000eea591ce1440805ba973648150203eea591d6040c80fba9875326410,0x2eea61194409cc13ba974832651003aea61d0d894400fba946837105203eea614d09d8040dba9876425031,0x19ba986470315202aea521945c08c05ba973856410203eea5e191448c00fba9857624301,0x26ea611d9440c814ba978654321004eea5da14c900413ba976583421000eea61d950c84003ba9875642301,0x19ba9875463210066ea5e15188c4018ba965328741001eea61d0c9944007ba9783426501012ea61d950c84004ba9786542310,0x17ba987564321006eea5e0d1894041bba973864520106eea5d1a0c94401bba976438521001aea61d590c84006ba9857462310,0xeea60d1d8854005ba936578120403eea54da0091c40fba9473186205,0x66ea6150c9c41803ba965387241000eea58d5e0850004ba9365872104,0x14ba9748326510036ea6115c818c40dba9845276013,0x14ba9865321074052ea5a14dc508014ba9658734120,0x17ba985631207405eea5e114c588017ba974835612004aea51d618408c12ba9836215470,0x1aba985423761001aea594e1c850006ba963578120403aea55ce0491800eba9537184206,0x1cba9768432501042ea6191d4c84013ba984576123002aea6191d44c0809ba9847615032052ea61d8d5084019ba9875326410,0x1aba987654321004eea5618d1c40813ba9568431720022ea610dc9584008ba9825367401016ea611d58c80405ba9874652310],
  [0x6eea61d9508c401bba978645213006eea59e114c8401eba9654873210032ea5e0d95084008ba9786453210022ea61d950c48008ba9678451320,0x76ea5e18d054801dba976843512005aea61d59084c017ba987564321006eea6159c490c01aba985762341006eea61d09944c01aba9875264310,0x72ea61d88d405013ba986375124002aea611d94840c0bba984762510302eea6191c40d481aba9865371402066ea61945cc10815ba9876314520,0x72ea61d950840c08ba9453287610012ea50e19d440804ba934687150203aea551da040c80dba9658724310,0x1dba987653210406eea5520c85d801bba954387621003aea5160dd840812ba987465123004aea61d908d4400eba9453810762,0x11ba9876543210042ea61d950c84010ba9876543201042ea619d508c4010ba9867542301042ea6195c90c4010ba9865724301,0x1cba9876543210072ea619d4d084018ba9876354210042ea610dd9448016ba987635420104eea61d9148c400aba987564321004eea619d094c400aba9857634210,0x76ea61d950c4801eba985763240107aea6159cd084013ba985736412006eea61cd5908041bba987536241004eea614dd8500809ba985764321002eea61d94d08400bba9875632401,0x1eba9875236410072ea61d891404c1cba9786420513076ea5e188c41501eba9873652140072ea61d158840c1dba9873615204072ea61c980514c1dba9783162504072ea5e0819054c1cba9870126543]]
private def J_P9_9 : Groups := [[0x0,0x0,0x0,0x2ba9768432501,0x7ba9653287410,0x2ba9483561702,0xeea5e10d8940403ba9748632510,0xaea615d9084c002ba9586742130,0xeea61d95084c004ba9654873210,0x12ea61d94c500804ba9867534120,0x1eea614d1d884002ba9865724310,0x4ba975843160200eea61d4c9904002ba9843716502,0x16ea618d5085c005ba9685342710016ea591e0d484005ba9623578410,0x2aea5521cc841801ba9765410832,0x3ba9821453076022ea590e1c944001ba9876543210,0xaea60945cc19000ba9687251430,0x1eea5d9520c84007ba9764538210,0x0,0x2eea61d50c84180bba954873216002eea514ca1d84006ba9187365420,0x12ea5e0d8941040aba9857643120022ea5d96108c4002ba9876453210,0x2aea5d618c50080aba9756834120,0xaea618c85d50002ba983162470500aea60984d41d002ba9812360457,0x22ea61d194c48008ba9847563120022ea6195d0c84008ba9856473210,0x2eea5e10d854080bba974863152002eea5cda1144080bba9763485120,0x1eea61d950c84007ba986745321001eea6151d8c84007ba9845673210,0x7ba974832651000aea614509d8c002ba9851246703,0x22ea61d491840c08ba985742163000eea6109c558c003ba9815267403,0xbba987654312002eea619d14c84009ba9654873210016ea61894dd04003ba9876543210,0x7ba987635421001eea5e0d95048008ba9874365102012ea5e0c9815040aba9875416320,0x26ea5da148410c09ba9765824310022ea5e18950c400bba987356401202eea61d4d8490008ba9782651043,0x9ba9876542310026ea5e159084c009ba9784563210016ea5e1194c84004ba9785643210012ea61d950c48004ba9784561320]]
private def J_P9_10 : Groups := [[0x0,0x2ba9532784610,0x0,0xba9654873210,0xba9876542130,0x1ba9768342150006ea5d920d484001ba9674382510,0x3ba985432107600eea560d09d84003ba9547863210,0x0,0x2ea59e084150c02ba9785632410,0x6ea61d950c08401ba9786453201006ea5da10d484000ba9876543210,0x2ba9867534120,0x3ba9786514320006ea59521cc80401ba9564328710]]
private def J_P9_11 : Groups := [[0x0,0x2ea6119d484c000ba9864725310,0x0,0x2ea5d9608410c00ba9675284310]]
private def J_A1 : Groups := [[0x10c842ea61d940043120ba987650010c40aea61d940143210ba987650050c842ae25d94014321098ba7650050c84226add9401432109876ba50050c84225daad401432108796a5b00104c82ea61d940041302ba9876500508c42ea61d940142310ab8976500508c4262e9d94014231089ab76500508c4261dae9401423108976ab500508c421e5a96c0041032ba98765005084c2ea61d940142130ab89765005084c262e9d94014213089ab765005084c261dae9401421308976ab5005084c21e5a96c0142103ba987650050840eae25d94014210398ba7650050840e26add9401421039876ba50050840e25daad401421038796a5b00050c82ea61d940014302ba9876500490c42ea61d940124310ab8976500490c4262e9d94012431089ab76500490c4261dae9401243108976ab500490c421e5a96c0014032ba98765004904c2ea61d940124130ab89765004904c262e9d94012413089ab765004904c261dae9401241308976ab5004904c21e5a96c0124103ba987650049040eae25d94012410398ba7650049040e26add9401241039876ba50049040e25daad401241038796a5b000410caea61d940121430ba98765004850c2ae25d94012143098ba765004850c226add9401214309876ba5004850c225daad401214308796a5b0048500eea61d940121403ab897650048500e62e9d94012140389ab7650048500e61dae9401214038976ab50048500e1e5a96c0121043ba987650048410eae25d94012104398ba7650048410e26add9401210439876ba50048410e25daad401210438796a5b]]
private def J_A2 : Groups := [[0xaea61d95084c002ba987654210300aea61d94904c002ba987652410300aea61d94850c002ba9876521403002ea61d948410c02ab897654213000aae25d950840c02ab897652413000aae25d949040c02ab897652143000aae25d948500c00ab897652104300a62e9d95084c00298ba7654210300a62e9d94904c00298ba7652410300a62e9d94850c00298ba7652140300262e9d948410c0289ab7654213000a26add950840c0289ab7652413000a26add949040c0289ab7652143000a26add948500c0089ab7652104300a61dae95084c0029876ba54210300a61dae94904c0029876ba52410300a61dae94850c0029876ba52140300261dae948410c028976ab54213000a25daad50840c028976ab52413000a25daad49040c028976ab52143000a25daad48500c008976ab52104300a1e5a96d084c0028796a5b4210300a1e5a96c904c0028796a5b2410300a1e5a96c850c0028796a5b214030021e5a96c8410c01ba9876543210006ea61d94d084001ba9876532410,0x16ea61d950c84005ba9876543201016ea61d950c08404ba9876543210012ea61d950c48004ba9876543102012ea61d94d084004ba9876534120012ea61d94d040803ba987654321000eea61d950c80403ba9876543021012e6a1d590c84004b9a875643120012e6a1d590c40804b9a875634210012e6a1d58d048004b9a87563410200ee6a1d590c84003b9a87564320100ee6a1d590c08404b98a57643210012e6295d90c48004b98a57643102012e6295d8d084004b98a57634120012e6295d8d040803b98a5764321000ee6295d90c80403b98a57643021012e5d6a190c84004b975a8643120012e5d6a190c40804b975a8634210012e5d6a18d048004b975a863410200ee5d6a190c84003b975a864320100ee5d6a190c08404b9578a643210012e55e2990c48004b9578a643102012e55e298d084004b9578a634120012e55e298d040803b9578a64321000ee55e2990c80403b9578a643021012d65e1a90c84004b59786a43120012d65e1a90c40804b59786a34210012d65e1a8d048004b59786a3410200ed65e1a90c84003b59786a4320100ed65e1a90c08402ba987654321000aea61d950c80402ba987654302100aea61d94d084002ba987653420100aea61d94d008400ba9876543210]]
private def J_A3 : Groups := [[0x2ae25d9508c4000ab8976542130002ae25d950840c00ab8976524310002ae25d94904c000ab8976524103002a2e5d5908c4000a8b975642130002a2e5d590840c00a8b975624310002a2e5d58904c000a8b975624103002a26d5d908c4000a89b57642130002a26d5d90840c00a89b57624310002a26d5d8904c000a89b57624103002a1d6e5908c4000a875b9642130002a1d6e590840c00a875b9624310002a1d6e58904c000a875b9624103002a15e6d908c4000a8579b642130002a15e6d90840c00a8579b624310002a15e6d8904c000a8579b624103002961e5ad08c4000a58796b42130002961e5ad0840c00a58796b24310002961e5ac904c000a58796b24103,0x6ea61d94904c001ba9876524103006ea61d94850c001ba9876521403006ae25d94904c001ab8976524103006ae25d94850c001ab897652140300662e9d94904c00198ba7652410300662e9d94850c00198ba7652140300626add94904c00189ab7652410300626add94850c00189ab7652140300661dae94904c0019876ba52410300661dae94850c0019876ba52140300625daad4904c0018976ab52410300625daad4850c0018976ab5214030061e5a96c904c0018796a5b241030061e5a96c850c0018796a5b21403,0x16ea61d9508c0405ba987654203100eea61d950c40802ba987653421000aea61d94d048000ba9876534102012ea61d9508c0404ba987654203100ee6a1d590c40802b9a87563421000ae6a1d58d048000b9a875634102012e6a1d5908c0404b9a87564203100ee6295d90c40802b98a5763421000ae6295d8d048000b98a57634102012e6295d908c0404b98a5764203100ee5d6a190c40802b975a863421000ae5d6a18d048000b975a8634102012e5d6a1908c0404b975a864203100ee55e2990c40802b9578a63421000ae55e298d048000b9578a634102012e55e29908c0404b9578a64203100ed65e1a90c40802b59786a3421000ad65e1a8d048000b59786a34102012d65e1a908c0404b59786a42031006ea61d950c84001ba9876543120,0x2aea61d944108c0aba987651024302aae25d950840c0aab897652410301ea6e195d08c4007a9b86574213001ae6a1d590c40807a9b86572431001ea6e195c904c006b9a87563410201a6ea15d8410c8069ba85761034201ea62d59d08c4007a98b5674213001ae6295d90c40807a98b5672431001ea62d59c904c006b98a5763410201a6e29d58410c8069b8a7561034201ea596e1d08c4007a965b874213001ae5d6a190c40807a965b872431001ea596e1c904c006b975a863410201a6d5ea18410c8069b57a861034201ea55a2dd08c4007a9568b74213001ae55e2990c40807a9568b72431001ea55a2dc904c006b9578a63410201a6dd6298410c8069b758a610342036a5da16d08c400da97685b42130032e619d690c4080da97685b24310036a5da16c904c00cb98675a341020326da1d68410c80c9b6875a10342012ea61d9508c4004ba9876542130012ea61d9490c4004ba9876524130,0xbba987654231002eea61d9508c040aba987654321002eae25d950c8400bab897654320102aae25d9508c4009ba9876543210026ea61d950c80408ba987654321001eea61d950c84007ba987654320101eae619d508c4007ab986754230101aea61d950c84009ba8967543210026ea259d50c80408ba896754321001eea259d50c84007ba896754320101eae25d9508c4007ab897654230101aea259d50c84009ba7698543210026e9da6150c80408ba769854321001ee9da6150c84007ba769854320101ead9e61508c4007ab679854230101ae9da6150c84009ba6789543210026e99e2550c80408ba678954321001ee99e2550c84007ba678954320101eadda25508c4007ab768954230101ae99e2550c8400fba876594321003eea1d9650c8040eba8765943210036ea1d9650c8400dba8765943201036ade196508c400dab7865942301032ea1d9650c84003ba987654321000aea61d950c84002ba9876543201002ea61d950c84000ab8976542310,0x2eea61d9508c400bba987654213002aea61d950c4080bba987652431002eea61d94904c00aba987653410202aea61d94410c80aba987651034202ee6a1d5908c400bb9a87564213002ae6a1d590c4080bb9a87562431002ee6a1d58904c00ab9a87563410202ae6a1d58410c80ab9a87561034202ee6295d908c400bb98a5764213002ae6295d90c4080bb98a5762431002ee6295d8904c00ab98a5763410202ae6295d8410c80ab98a5761034202ee5d6a1908c400bb975a864213002ae5d6a190c4080bb975a862431002ee5d6a18904c00ab975a863410202ae5d6a18410c80ab975a861034202ee55e29908c400bb9578a64213002ae55e2990c4080bb9578a62431002ee55e298904c00ab9578a63410202ae55e298410c80ab9578a61034202ed65e1a908c400bb59786a4213002ad65e1a90c4080bb59786a2431002ed65e1a8904c00ab59786a3410202ad65e1a8410c80ab59786a10342016ea61d9508c4005ba9876542130016ea61d9490c4005ba9876524130]]
private def J_A4 : Groups := [[0x2ba987654231000aea61d9508c0405b9a875643120016e6a1d590c4080db9a875634210006ae619d508c4001ab9867542301016e6295d90c48005b98a57643102036e6295d8d084001ab8976542310006ae25d9508c0405b975a8643120016e5d6a190c4080db975a8634210006ad9e61508c4001ab6798542301016e55e2990c48005b9578a643102036e55e298d084001ab7689542310006adda25508c0406b98675a4312001ae619d690c4080eb98675a3421000eade196508c4003ab7865942301,0xba987654203101eea61d950c40807ba9876534120012ea61d950c08407b9a87564310201ee6a1d58d048004b9a87564302101ee6295d90c40807b98a57634120012e6295d90c08407b975a864310201ee5d6a18d048004b975a864302101ee55e2990c40807b9578a634120012e55e2990c08407b59786a4310201ed65e1a8d048004b59786a43021,0x42ea61d94c90040aba9876543210042ae25d94d08040aab8976542310026ea61d950c84005ba987654320103eea61d94d08040fab9867532401022ea61d950c84009ba8967543210016ea259d50c8040fba896753420103eae25d94c900408ba8967543210026e9da6150c84005ba769854320103ee9da614d08040fab6798532401022e9da6150c84009ba6789543210016e99e2550c8040fba678953420103eadda254c900408ba6789543210032ea1d9650c84006ba8765943201046ea1d964d080411ab786593240102eea1d9650c84007ba9876543210,0x10ba9876541320042ea61d9504c0810ab8976543120042ae25d950c4080dba987654321003ee6a1d590c4800fb9a87564310203e6ea15d904c800f9ba857641302036ea259d50c8400fb98a5764312003ee6295d90c4080f9b8a7564132003e6e29d5904c080dba769854321003ee5d6a190c4800fb975a864310203e6d5ea1904c800f9b57a8641302036e99e2550c8400fb9578a64312003ee55e2990c4080f9b758a64132003e6dd629904c080eba8765943210046e619d690c48011b98675a431020466da1d6904c80119b6875a4130201eea61d950c84007ba9876543201,0x2aea61d944810c0aab897652140303e6ae159d084c00fa9b865724310006a6e195c850c008b9a8756314020226ea15d84c1080f9a8b6574213003ea62d59c90c4001a98b56721430022e6295d8c5008089b8a7561304203e695ae1d084c00fa965b8724310006a596e1c850c008b975a86314020226d5ea184c1080f9a658b74213003ea55a2dc90c4001a9568b721430022e55e298c5008089b758a613042046699e16d084c011a97685b2431000ea5da16c850c00bb98675a3140202e6da1d684c10804ba9876542310,0x10ba9876542130042ea61d9490c4002ba987652143002aea61d94c50080aba9876513042042e6a1d59084c010b9a87562431000ae6a1d58850c00ab9a87563140202ae6a1d584c10810b98a57642130042e6295d890c4002b98a5762143002ae6295d8c50080ab98a57613042042e5d6a19084c010b975a862431000ae5d6a18850c00ab975a863140202ae5d6a184c10810b9578a642130042e55e29890c4002b9578a62143002ae55e298c50080ab9578a613042042d65e1a9084c010b59786a2431000ad65e1a8850c00ab59786a3140202ad65e1a84c10800ba9876543210,0x18ba9876531420062ea61d94c500818ab9867534120062ae619d4d04081aa9b86572431005aa62d59d084c016a98b5674210304eea259d50c84014b98a57634120052e6295d8d0408149b8a756314200526e29d58c500826a985b764213009aa616dd90840c20ba869754321008ae6169d8d048022b985a763410208e6e1a9d4c5080239b86a753140209a6a15ed9048c0269a857b641203082ae19e5508c4023b9867a53412008ee619e94d0408229b857a63142008a6e15e98c500827a98576b4213009ea615dad0840c21ba876594321008ea255dac900c423a89576b2401308e2a559ec810c4238a9567b20413022ea61d950c84008ba9876543201,0x66ea61d9508c4018ba9876542301062e6a1d58900c41bab9867534012072ae619d4d04801ba9b865743102072a6e195d0c84017b89a5674312005aea259d50c80417b98a5763421005ae2a595cd008415ba9876543210052ea61d950c84014b9a8756341200a2e25699d0c48025ba86975432010a2e6169d8d084025b8a695734021092ea5e1950c84022ba978654321008ae69e158d04802ab8967a54312009aea19e550c80429b9867a53421009ee29da54d008424ab867954231008aae19e5508c0423b9a7685341200a6e259d690c48027ba87659432010aae619d68d084026b8a675934021092a2d9d64904c023ba976584321008aa2d9d64900c40fb9a87564312003eea61d94d084001ba9876543210,0x76ea61d94c90401dba987653240106aea61d950c8401dab9867534210076ae619d4d08041aab9867542310076a6e195d0c8401da9b86574320106aa6e195c90c4017ba987654321005eea61d950c80417b9a87563421005ee6a1d58d0804179ba85763241005e6ea15d8c900413ba98765432100a2ea5e1950c84028ba97865432010a2e69e158d084028b9a7856342010a66e9e194c9040299ba786532401082ea5e1950c84028ab97685423100a2ae5da1508c0429b9a7685342100a6e69da14d0804289ba7586324100a26e9d618c900420ab97685423100a6ea5d9610c84029ba97658432010a2a6dd96090c4028a9b7658243010a26add5a08d040289ab756823401082a6dd96090c400dba9876543210036e6a1d58d08400d9ba857632410,0x1dba987654132006eea61d9508c401bb9a875642130076ae619d50c4801bab986754321006e6ea15d9048c01da9b86574321006ea6e195d0c4801b9ab85674132004aea61951cc84017ba896754321005ee2a595d0c48016ba987654321005e2ea559d04c8016ab986754231005aa6e195d084c02bba96854732100a2ea1a5d50c84028b8a695743120096ea5e1950c8402a8ba79654132009aae5e19508c4026a9b7856421300aeae59611c8c4028ab86795423100aae29da550c48026ba97685432100a22e9965d04c8025ab976854231009a6add619048c02ba9b6548721300aaea1d9650c84028a8b67594213009ae69d9610c480288ab65794123009a6e9d5a104c8025a9b765842130026ea61d950c84005ba9876543210016e6a1d590c480059ba857641320,0x1eab897653412007aae25d94d04081bb9a87564213006ee6a1d590840c1aba9876543210062e6a1d58900c418b9a875624013072ea61d94c50801cba987653140206ee6295d9084c01bb98a5764210306aea259d50c84018b98a57624031062e6295d89004c1cba8967531420072ea259d4c50081bb975a864213006ee5d6a190840c1aba7698543210062e5d6a18900c418b975a8624013072e9da614c50801cba769853140206ee55e299084c01bb9578a64210306ae99e2550c84018b9578a624031062e55e2989004c1cba6789531420072e99e254c50082fb98675a421300bee619d690840c2eba87659432100b2e619d68900c42cb98675a240130c2ea1d964c508030ba876593140202aea61d950c8400aba9876543201,0x1fba987654321007aea61d950c8401eba9876534120076ea61d950c4801bba9876543201076ea61d94d08401bba9876534021066ea61d950c84018ba9876543210062ea61d94d04801dba896754312006eea259d50c8041dba896753421006eea259d4d008419ba8967543210062ea259d50c84018ba8967534120076e9da6150c4801bba7698543201076e9da614d08401bba7698534021066e9da6150c84018ba7698543210062e9da614d04801dba678954312006ee99e2550c8041dba678953421006ee99e254d008419ba6789543210062e99e2550c84018ba67895341200c6ea1d9650c4802fba87659432010c6ea1d964d08402fba87659340210b6ea1d9650c8402cba87659432100b2ea1d964d048010ba9876543120042ea61d94d084002ba9876543210,0x2cba98765314200b2ea61d94c50082cab97865341200b2ae5e194d04082ea9b768524310096a62dd95084c025a98b76542103082a62dd9490c4022a89b6752403108aa26d9d49004c228a9b6572043108a2a6d95c8104c25a987b5642130096a61ed590840c20a987b562431008aa25ad5c900c422a896b572401308a2a5add4810c4228a96b7520413096a6196dd084c025a9865b742103082a6196dc90c4022a8975b62403108aa25d6d89004c228a957b62043108a2a55ed88104c25a98567b42130096a6159ed0840c20a98567b2431008aa255dac900c422a89576b2401308a2a5d5ac810c4228a9756b2041302eea61d950c8400bba9876543201,0xb6ea61d9508c402cba98765423010b2e6a19d4900c42fab97865340120c2ae5e194d04802fa9b7685431020c2a6dda150c84028a89b6754213009ae629d950c40828a98b7652431009ae2699d4d0048248a9b6572143008eae25d5908c0423a8b9576240310a2a25ad5d084c026b987a56431020a2a61ed5890c4026b896a57340120922a5add4850c023ab879654230108ea2d659c900c428a8975b64213009ae61969d0c40828a9865b72431009ae25d698d0048248a957b62143008eae15a5d08c0423a8b7695240310a2a255dad084c026b98567a431020a2a6159ec90c4026b89576a340120922a5d5ac850c023ab865794230108ea2d9d64900c411b9a867543120046ea61d94d084003ba9876543210,0xc6ea61d94c904031ba98765324010baea61d950c84031ab97865342100c6ae5e194d08042eab97865423100c6a6dda150c84031a9b7685432010baa6dda1490c402aba98765432100aaea61d950c8042ab9a8675342100aae6a19d4d08042a9ba8657324100aa6ea195cc900421ba98765432100aaea5e1590c8402aba97856432010aae69a15cd08402ab9a6857342010aa6e9a1d4c90402a9ba687532401086ea5e1590c8402aba96587432100aaea5961d0c8042ab9a7586342100aae69d618d08042a9ba5786324100aa6e95e18c900421ba96587432100aaea559e10c8402aba95678432010aae695da0d08402ab9a5768342010aa6e9d5a0c90402a9ba756832401086ea559e10c8400eba987654321003ae6a19d4d08400e9ba687532410,0x31ba98765413200beea61d9508c402fb9a8675421300c6ae5e1950c4802fab97865432100be6e9a1d5048c031a9b7685432100bea6dda150c4802f9ab6785413200aea62d951c840c29ba89765432100a6e2a59d50c48027ba98765432100a62ea595d04c8027ab987564231009ea6e15d9084c02ba986b45721030a6ea1e5590c84029b8a69574312009eea5e1590c840298ba69754132009eae5e19508c4027a9b5867421300aea6152d9c840c29ba86597432100a6e29d6590c48027ba96587432100a62e95e5904c8027ab956874231009ea6dda15084c02ba98456b721030a6ea159e50c84029b8a57694312009eea559e10c840298ba75694132009eae595e108c4027a9b675842130032ea61d950c84006ba987654321001ae6a19d50c480069ba687541320]]
private def J_A5 : Groups := [[0x1eea61d95084c007ba987652431001ee6a1d59084c007b9a87562431001ee6295d9084c007b98a5762431001ee5d6a19084c007b975a862431001ee55e299084c007b9578a62431001ed65e1a9084c007b59786a24310,0x6ae619d4d004801a9b865743102026a26d5d9084c000ba8967543201026a62d59c90c4000b8a965734021036a256d9d084c002ba8697543201036a616dd890c4002b8a69573402102e6a15ed9084c003ab867954320103a6a15ed890c4004b8a76953402103a6295dad084c004ba876594320102e6295dac90c4003a8b675934021,0x2ae6a1d59084c001ba987654320102ae6a1d5890c4001ba987653402102ae6295d9084c001ba896754320102ae6295d890c4001ba896753402102ae5d6a19084c001ba769854320102ae5d6a1890c4001ba769853402102ae55e299084c001ba678954320102ae55e29890c4001ba678953402103ee619d69084c005ba876594320103ee619d6890c4005ba8765934021,0x16ae5e194d004805a9b768543102032a26d9d5084c003a98b76543102032a62dd9490c4003a89b67534012032a25ad5d084c003a987b5643102032a61ed5890c4003a896b5734012032a25d6d9084c003a9865b743102032a6196dc90c4003a8975b634012032a255dad084c003a98567b43102032a6159ec90c4003a89576b34012,0x1a6ae159d048c006a9b86572341001a6a2d95d048c006a98b5672341001a695ae1d048c006a965b872341001a69962dd048c006a9568b723410022699e16d048c008a97685b23410,0x2aea61d9504c8001b9a87564213002aae619d50c480019ba857641230042ea25591cc80409b8a9657431200262ea559d04c8000a9b86574213005aea16591cc8040cb8a69574312002eae5e19504c8003b9a78564213005aae15a51c8c040bba97685431200322e9965d04c80039ba75864123005eea19525cc8040db8a6759431200362e995e504c8002a9b765842130,0x3eea61d9504c8005b9a86754213003eae5e1950c480059ba68754123005aa62d951c840c0eb89a6754312003a2e6995d04c8004a9b85764213005aa61ad15c840c0eb896a574312003a2e5a9d504c8004a9b58674213005aa6152d9c840c0eb8975a64312003a2e55e9904c8004a9b76854213005aa6115adc840c0eb89576a4312003a2e5d5a904c8004a9b675842130,0x1eea61d94c900407ab897653420101aea61d94d080406ab986753240101aea259d4d080406ab897653240101ae9da614d080406ab679853240101ae99e254d080406ab7689532401022ea1d964d080408ab7865932401,0x6aea61d94c50081aab9867534102046a62d59d084c000a98b56742103066e6295d8d0408199b8a75631402052a616dd9084c003b985a7642103076e6169d8d04081e9b86a75314020526a15ed9048c0039b857a64120307ae619e94d04081d9b857a631402056a615dad084c004a98576b4210307aa255dac9004c1e8a9567b20413,0x4aea61d9508c4012b9a87564213004aae619d50c840129ba85764123004aa6e195d0c480129ab856741320042ea61951cc84011ba9876543210046ae619d508c4011a9b86574213005aea5a151cc84013ba9786543210052ae5e19508c4014a9b78564213005aae59611c8c4014ba976854321004eae5da1508c40149ab75864123005aa6d9521c84c014b9a7658431200526e9d5a104c8013a9b765842130,0x1cab897653410204ae6a1d59084c001b9a87564210306ae6a1d589004c1bba987653140204ae6295d9084c001b98a5764210306ae6295d89004c1bba896753140204ae5d6a19084c001b975a864210306ae5d6a189004c1bba769853140204ae55e299084c001b9578a64210306ae55e2989004c1bba6789531402062e619d69084c005b98675a4210307ee619d689004c20ba8765931402,0x7eea61d94c50081fab978653410204ea62dd95084c002a98b76542103076a26d9d49004c1d8a9b6572041304ea61ed59084c002a987b5642103076a25ad5c9004c1d8a96b752041304ea6196dd084c002a9865b742103076a25d6d89004c1d8a957b62041304ea6159ed084c002a98567b42103076a255dac9004c1d8a9756b20413,0x62ea61d9508c4018b9a867542130062ae5e1950c840189ba687541230062a6dda150c480189ab67854132005eea61951cc84015ba9876543210056ae61d5908c4015a9b85764213005eea5a115cc84015ba9785643210056ae5e19508c4015a9b58674213005eea55219cc84015ba9658743210056ae55a1d08c4015a9b76854213005eea515a1cc84015ba9567843210056ae595e108c4015a9b675842130,0x2aea61d94c90400aba987653240102aae619d4d08400aab9867534201026e6a1d58d084009b9a8756342010266ea15d8c9040099ba857632401032e69e158d08400cb9a78563420103aae5e194c90400eab978653240103aea5da14d08400eba97685342010326e9d618c90400c9ba758632401036e69d960d08400db9a7658342010366e9d5a0c90400d9ba756832401,0x3eea61d94c90400fba987653240103eae5e194d08400fab978653420102ee2699d4d08400bb89a6753420102e2e6995cc90400b8b9a6573240102ee25a95cd08400bb896a573420102e2e5a9d4c90400b8b96a753240102ee25d698d08400bb8975a63420102e2e55e98c90400b8b957a63240102ee255da8d08400bb89576a3420102e2e5d5a8c90400b8b9756a32401,0x22ba987653241006ae6a1d59080c41bab986754312004aa6e195cd040809b89a56734120046ea259d4d080421ba9876542310066e6a1d590c4800cb895a673412004eea1a5d4d080424ba9786542310076e69e1590c4800bba8679534120052ea19e54d080424ab867953241007ae69da150c4800eb8a675934120056ea1d964d08042498b576a41320076a2d9d65080c406ba9876543210,0x23ba9876542310072ea61d950c4800aba987653412004aea61d94d080422ba987654231006aea61d950c4800aba896753412004aea259d4d080422ba896754231006aea259d50c4800aba769853412004ae9da614d080422ba769854231006ae9da6150c4800aba678953412004ae99e254d080422ba678954231006ae99e2550c4800fba8765934120062ea1d964d080425ba876594231007eea1d9650c48007ba9876543210,0x25ba987653241007ee6a19d5080c420ab9786543120062a6dda14d04080db89a67534120052e629d94d04082489ab5673142007aa2e55d9080c40db896a5734120052e61e958d04082489a5b763142007aa2d659d080c40db8975a634120052e61969cd04082489a67b53142007aa2dda55080c40db89576a34120052e6159e8d04082489a765b3142007aa2d9d65080c408ba9876543210,0x9aea61d9504c8026ba897564130209ae2a5d51840c826ab987564312009aae25d950c408268ba97456013209aa6e1d518c84026a8b97645301209a2ae5d1940c4826a98b7456320109aa26dd194c084268a9b76450321136ea1da550c8404db8a76945312013ee1e9a550c4084f8ba7695413201362de9a5144c084d87ba69541032136ae1d96508c404fb8a765943120136e1e99254c4084d8ba76495132013e2de996504c084d78ba6594013213eea1d9524c8404da8b765492130136de299164c0484d8ab764591230135ee2995240c484f87ba65491032042ea61d950c84010ba8975643201042e2a5d518c084108ba974560321,0x14aea61d94c904052ba987653240114aae619d4d084052ab986753420114aa6e195d0c84052a9b8657432010baea1e5950c8402eba87965432010bae29e558d08402eb8a7956342010c62e9e594c9040318ba7965324010baae1da5508c402eab87695423010c6e29da54d084031b8a7695342010ba2e9d658c90402e8ba7596324010c6ea1d9650c84031ba87659432010baa2dd96490c402ea8b7659243010ba2add5a48d0402e8ab756923401,0x58ba9876531420146e6a1d58900c458ab89765341021466e29d588104c569ab85674120315aa62d59d084c02fba87965431200beade259504c0837a987b6524310122e5e2994d0408489b87a653142009eea61d950c84030ba87695431200c2ade1a5504c0838a9876b52431011ee5e1a94d0408479b876a5314200a2ea619d50c84032ba87659431200caade196504c083aa98765b24310126e1e55a8d0408498b9756a314200a6ea6195d0c84019ba9876543210,0x14eea259d4c508053b8a96571324014eae619d4d0480538b9a6571234014ea6e195d0c8405389ba6752143014e6a2d95d08c405398ab675241300faa25ed59084c041ba98765432100faa61ed9490c4041b9a8756341201066e29d58c50804198ba76513240102a25dad5084c042ba98675432100fea61dad490c4043b9a86753412010e6e299d4c50804298ba675132400fea25d96d084c043ba9865743210102a61d96c90c4042b9a86573412010a6e2995cc50804398ba65713240086e6a1d59084c021ba9876524310,0x14aea61d9504c8058ba8967542301162e2a595d080c454ab986754312014e6ea15d9080c454a9b86574321014e6ae159d08c04598a9b75641320142e1e69518c40836ba87965432100dae29e5590c4802d9ba786541320116ade61950c80445a7b98564302113ae1e52958c4084aba78695432100e6e29da550c4802c9ba758641320112e9e5a150c80446b7a95864302113ade251698c04839ba876594321012adea19650c4802c9ab75684123011ae9e55a10c80444b7a965843021046ea61d950c84000ba9876543210,0x156ea61d94c904054ba987653240115aea259d50c84055ab9867534210152ae619d4d080456ab897654231009aa6e1519cc80459a9b86574321015ea62d59d0c840579a8b6574231012eea61d518c8403cba98765432100ceea61d950c8403bab89765423100d2ae61d9508c402aab897654231012eae615d188c403bba89675432100d2ea619d50c8403cab98675423100ceae619d508c402aba8967543210132ea6151d8c8403db8a9657432100d6e6a195d0c8403d8ba9567423100d66ea159d08c402bba8956743210026ea61d950c84009ab9867542310,0x16eae619d4c50805aba9876534120172e6a1d59084c052ba896754312015ae6295d904c0854b98a5762431014eea259d4d040858b98a57621430146ea61d950c84062ba86975431201c6e6169d904c086ab985a762431019aea1a5d4d040878b985a7621430182ea5e1950c84063ba86795431201ceea19e5504c086cb9867a52431019eea19e54d04087ab9867a521430186ea5da150c84065ba87659431201dee619d6904c086db98675a243101a6ea1d964d04087bb98675a21430192e69d9610c8401aba9876543210,0x176ea61d94c50805dba9876513240176e6a1d5908c405db9a875624130156e6295d9084c058ba9876543210156e6295d890c4058ba9876534120162e6a1d58850c058b9a8756123401bae6169d9084c078ba97865432101bae6169d890c4078ba97865341201e2e69e158850c078b9a7856123401c2e619e95084c079ba97685432101c2e619e9490c4079ba97685341201eae69da14850c07ab9a7685123401c2e259d68c49007aba97658432101c2e259d684d0807aba97658341201e6e69d960850c079b9a76581234008aea61d95084c022ba9876524310,0x172ae619d4d08405cab9867534201172a6e195d0c8405ca9b86574320115aea259d50c84056ba896754320115ae2a595cd084056b8a965734201166ea61d94c904059ba98765324011c6ea1a5d50c84071ba86975432011c6e29a55cd084071b8a6957342011f2ea5e194c90407cba97865324011caea19e550c84072ba86795432011dee29da54d084077b8a7695342011f6ea5da14c90407dba97685324011deea1d9650c84077ba87659432011cae299d64d084072b8a6759342011f6e69d9608d0407db9a765823401,0x5cab986754132016eea61d950c8045dab986754302117aa6e195d0c8405db9a87564230109aea25591cc40854ba896753420115eea61d950c48056b9a875641320162ea259d50c80453ba98765430211feea16591cc4086aba86975342011d2ea5e1950c48071b9a7856413201e2ea1a5d50c80466ba9786543021202ea15a51cc4086bba86795342011d6ea5da150c48073ba97685413201e6ea19e550c80467ba9768543021206ea19525cc4086dba87659342011daea5d9610c48072b9a7658413201eeea1d9650c80468b9a76584302104aea61d950c84001ba9876543210,0x5dab986752143016aae619d44c1085da9b86572410316aa6e195c40c9059ba8967543120166e2a595d04c0857b98a5762431014ee6295d89040c53b89a56721430146e6295d80850c7cba86975431201f2e29a55d04c0874b985a762431019ae6169d89040c66b895a6721430182e6169d80850c7dba86795431201faea5da1504c0876b9867a5243101a2ea19e549040c69b8967a521430192ea19e540850c7eb9a7658431201f6e299d6504c0876b89675a234011a6e619d689040c68b8a675921430192e299d64048d01bba9876543210,0x17eea61d9508c405eba9876542310172ea61d950c8405fb9a87564321017ae6a1d590c8405cb9a87564231009aea61951cc84055ba9876543210152ea61d950c84055b9a875642310152e6a1d5908c4052ba98765432101feea5a151cc8406eba97865432101aaea5e1950c8406eb9a7856423101aae69e15908c4062ba9786543210202ea59611cc8406fba97685432101aeea5da150c84070b9a7685423101b2e69da1508c4063ba9768543210202e699521c8c4070ba97658432101b2ea5d9610c8406fb9a7658423101aee69d96108c4063b9a76584231002aea61d950c8400ab9a875642310,0x5cba9876543120172ae619d504c085eba9876524310176ae619d4d04085dba987653142016aea61d950c8405cba8967543120172ae25d9504c085eba8967524310176ae25d94d04085dba896753142016aea259d50c8405cba7698543120172ad9e61504c085eba7698524310176ad9e614d04085dba769853142016ae9da6150c8405cba6789543120172adda25504c085eba6789524310176adda254d04085dba678953142016ae99e2550c84084ba8765943120212ade196504c0886ba8765924310216ade1964d040885ba876593142020aea1d9650c8401cba9876543210,0x17eea61d95084c05bba987654321017eea61d9490c405bba987653412016eae619d4c50805bab986751324017eea259d5084c05bba896754321017eea259d490c405bba896753412016eae25d94c50805bab897651324017ee9da615084c05bba769854321017ee9da61490c405bba769853412016ead9e614c50805bab679851324017ee99e255084c05bba678954321017ee99e25490c405bba678953412016eadda254c50805bab768951324021eea1d965084c083ba876594321021eea1d96490c4083ba876593412020eade1964c508083ab786591324008eea61d95084c023ba9876524310],
  [0x18aea61d94c904062ba987653240118eae61d94d084063ab987653420118ea6e1d590c84063a9b8756432010aaae1e59508c402aab87965423010aaa2de55890c402aa8b7956243010ae2e9e558c90402b8ba7956324010b2ae1da5508c402cab87695423010cae25da94d084032b8976a5342010be2e5d698c90402f8b975a6324010cae61d9690c84032b98765a432010b2a2dd96490c402ca8b7659243010be26dd5a88d0402f89b756a23401,0x196ea61d94c904065ba9876532401196ae61d58d084065ab9875634201196a6e15d90c84065a9b8576432010b6ea1e5590c8402dba87956432010c2e25e958d084030b897a56342010c22e5e994c9040308b97a65324010c2e61d6990c84030b9875a6432010b6e29d658d08402db8a7596342010c226dda948d0403089b76a5234010c26e1d5a908c40309b8756a423010c262dd96890c403098b765a243010b62e9d5a4c90402d8ba756932401,0x78ba9876531420182e6a1d58900c479ab8967534102192ae259d48104c73a9b8756412031caa62d5d9084c02bb987a65431200b26de295904c08359a87b562431011ae5e2994d0408419b87a563142009ee69e158d04802db9876a5431200aa6de169904c08349a785b62340110ee5e1a94d0408449b875a6314200a66de9a14c500831b98765a431200caa5e196d0480c39a98756b2431011aa1e596c9040c488a9756b2143009e5ee15a84c1081dba9876543210,0x7aba9876531420186e6a1d94900c47bab89756341021922ea595c40c90719ab8756412031dea62d5d9084c02aa987b56421300b269e2d950480c33a987b5624310116a5e2d58d0408429b87a65314200a2e69e194d04802eb9875a6431200bea5e16d90480c4aa9785b624310112a1e56d89040c499a875b6214300a65ee1a944c108309a8756b421300ba69e15ad0480c369a7856b2340111ea1e596c9040c458b9756a214300a1e62d96840c901eba9876543210,0x19aea259d4c508066b8a96571324019eae61d94d0480698b9a6751234019ea6e1d590c8406989ba657214301a2a62d5d908c4068a89b567241300f6269ed95084c044ba98765432100f62a5ed5890c4044b9a8756341201226e29d94c50804898ba756132400f229e56d9048c045ba89675423100ee29e56d88d04047b9a86753412011a6e299d4c50804998ab576123400ee1ea55acc850047ba98657432100f21ea55ac50c8045b8a9657241301266a2d59c850c04698ba65713240092e6a1d59084c024ba9876524310,0x18aea61d9504c8078ba89675423011e2e2a595d080c46bab98765431201a2ae61d95080c46ba9b8756432101a2a6e1d5908c047ea98b5764132013ee1e69518c40834ba87965432100d2e29e5590c4802b9ba786541320112ade259508c0444a7b895642031132e1e52958c40835ba78695342010e6de61698d00842fab9768541320106e9e5a150c80448b7a958643021132de251698c04839b97856a342010d6dea1964d00842fa9b765841230122e9e55a10c80441b7a96584302104eea61d950c84002ba9876543210,0x18eea61d9504c8079ba89675423011eee2a5d95080c46aab987654312019a6ea1d59080c46ca9b87564321019e6ae1d5908c047d8a9b56741320136e1e69158c40833ba87965432100d6e25e9590c4802a9ba785641320116e9e259508c0446a7b89654203112ea1e52d58840c33b9785a63420112ae25d698d008430ab976854132010ae9e5a150c80449b7a85964302113a9e2552d8804c3aba87659432100dee29d5a50c4802e9ab765841230126ade55a108c0448a7b856942031052ea61d950c84003ab9876543210,0x196ea61d9504c807aba89765423011eae2a59d5080c46dab98756431201a66ea195d080c46da9b8576432101a66ae159d08c047c8a9b6574132012ee1e69158c40834b978a56342010dade62958d008432ab978654132010ee9e61950c80447b7a98654302112ede252958c04836b9785a6342010d2de61698d008432a9b76854123011ee9e5a150c80443b7a968543021142a1e516d8840c38ba87569432100e2e29d9650c480319ba75684132011eade15a508c0447a7b865942031056ea61d950c84004ba9876543210,0x1baea61d94c90406aba98765324011c6ea259d50c8406fab98765342101aeae61d94d080472ab8967542310202a6e1915cc8047da9b8756432101d6a62d5d90c840769a8b5764231012eea5e1518c8043cb9a7856342100cee69e158d08043dab87965324100d6ae5e194c90042eba8976543210136ea615d18c8403bb97a586431200daea619d50c8403d9b785a64132012aae5da1508c402cba896754321013aea6151d8c8403db79a5683412012ae6a195cd08043eab98657423100deae6195d08c402fb98a56743210032ea61d950c8400dab9876542310,0x1c2ea61d94c90406cba98765324011deea25d950c84070ab98756342101b2ae61d58d080477ab89756423101fea6e1951cc8047ca9b8765432101daa26d5d8d0804768a9b56732401132ea5e1518c8043bb8a7965342100d2e69e194d08043b8ba7956324100d26e9e158c900431ba897654321013aea5d6118c8043bb7985a6341200dae69da14d08043fab98675423100e2ae619d508c4032b98a6754321013aae5d52188c043fba98657432100e2ea6195d0c8403b7b9856a314200da6e9d960c9004329b8a6574231003ae6a1d950c8400e9ba875642310,0x1c2ea25d9504c806dba98765324011cee629d950c84070ab89756431201b6ae61d58d0804739b8a75642310206a6e1195cc8047e98ba576432101d2a62dd950c840749a8b7564231013eea61d518c8403cb87a965431200e6ea61d950c8403c8b7a956413200e6ae61d5908c402dba8976543210142ea615d18c8403cb7895a6341200e6e69d618d080440ab98675423100eaae619d508c4030b98a67543210142ae6151d88c4040ba98657432100eaea6195d0c8403c7b8956a314200e66e9d5a0c9004309b8a6574231002ee629d950c8400b9b8a75642310,0x1feea61d9504c807fba89756413021fee2a5d51840c880ab9876543120202ae25d590c408818ba976540132202a6e1d914c84080a8b9754630122062ae5d9140c4880a98b74653201202a26dd158c084818a9b7465032112eae1da5508c404ba8b769452130142e1e9a550c4084c8ba76945132013a2de9a5144c084e87ba6954103212eade196508c0450b8a76594312012ea1ed9254840c4e8ba7649513201322de992544c084e87ab65941023142ea1d9524c8404ba7b86549203112e9e2d9164804c4e8ab76459123013a29ed9524480c4c87ba6459103205aea61d950c84016ba897564320105ae2a5d518c084178ba976540321,0x20eae5e194c508082ba9876534120212e6a19d5084c063b98a765421301cae629d9504c086bb98a765243101a2e629d94d040879b98a76521430192e629d94d048063b987a56421301cae61e95904c086bb987a56243101a2e61e958d040879b987a5621430192e61e958d048063b9865a7421301cae61969d04c086bb9865a7243101a2e61969cd040879b9865a721430192e61969cd048063b98567a421301cae6159e904c086bb98567a243101a2e6159e8d040879b98567a21430192e6159e8d04801fba9876543210,0x216ea61d94c508085ba9876513240216e6a19d508c4085b9a8675241301bee629d95084c07bba98765432101bee629d9490c407bba98765341201eee6a19d4850c07bb9a8675123401bee61e959084c07bba97856432101bee61e95890c407bba97856341201eee69a15c850c07bb9a6857123401bee61969d084c07bba96587432101bee61969c90c407bba96587341201eee69d618850c07bb9a7586123401bee6159e9084c07bba95678432101bee6159e890c407bba95678341201eee695da0850c07bb9a576812340096ea61d95084c025ba9876524310,0x212ae5e194d084084ab9786534201212a6dda150c84084a9b7685432011cee629d950c84073b98a765432011cee2699d4d084073b89a675342011fae629d94c90407eb98a765324011cee61e9590c84073b987a56432011cee25a95cd084073b896a57342011fae61e958c90407eb987a56324011cee61969d0c84073b9865a7432011cee25d698d084073b8975a6342011fae61969cc90407eb9865a7324011cee6159e90c84073b98567a432011cee255da8d084073b89576a342011fae6159e8c90407eb98567a32401,0x84ab978654132020eea61d950c80485ab978654302121aa6dda150c84085b9a867542301202e629951c840c6cba89765342011daea25d94d008477b9a8675413201eaea25d950c80469ba9876543021202e61a915c840c6cba87956342011daea1e558d008477b9a6857413201eaea1e5590c80469ba9785643021202e615299c840c6cba86597342011daea1965cd008477b9a7586413201eaea1965d0c80469ba9658743021202e6115a9c840c6cba85679342011daea159e4d008477b9a5768413201eaea159e50c80469ba9567843021062ea61d950c84005ba9876543210,0x85ab978652143020aae5e1944c10885a9b76852410320aa6dda1440c907db98a765421301f6e2699d50480c75b98a7652431019ee629d949040c67b89a67521430186e629d940850c7db987a56421301f6e25a95d0480c75b987a562431019ee61e9589040c67b896a5721430186e61e9580850c7db9865a7421301f6e25d6990480c75b9865a72431019ee61969c9040c67b8975a621430186e61969c0850c7db98567a421301f6e255da90480c75b98567a2431019ee6159e89040c67b89576a21430186e6159e80850c20ba9876543210,0x21eea61d9508c4086ba9876542310212ea61d950c84087b9a86754321021ae6a19d50c84084b9a867542310206ea61951cc84070ba89765341201b6ea61d950c84070b8a9675314201b6e6a19d508c4065ba9876543210206ea5a115cc84070ba87956341201b6ea5e1590c84070b8a6957314201b6e69a15d08c4065ba9785643210206ea55219cc84070ba86597341201b6ea5961d0c84070b8a7596314201b6e69d61908c4065ba9658743210206ea515a1cc84070ba85679341201b6ea559e10c84070b8a5769314201b6e695da108c4065ba956784321003eea61d950c8400fb9a867542310]]
private def J_B9_1 : Groups := [[0x210ba987654300c842ea61d950c032109b5a4873600c842a2d94e5d003210597b3a46800c8418e12dea540321075496b38a00c8421a8e52d5c032103467a58b900c8411cd625aac03201ba987654300c8066d6921cd803201a8b65397400c80565ece91a0032016384b7a9500c805d525ace280320186a394b5700c804d19e962e4032014735896ab01c842d21659e8c07210a9375864b01c8422dd2964d8072103a69475b801c8425ea1acd500721045b67389a01c8418d6ae521c07210789b34a6501c841590e2ade403021ba987654300c0866d6921cd803021a8b65397400c08565ece91a0030216384b7a9500c085d525ace280302186a394b5700c084d19e962e4030214735896ab01c482d21659e8c07120a9375864b01c4822dd2964d8071203a69475b801c4825ea1acd500712045b67389a01c4818d6ae521c07120789b34a6501c481590e2ade407102b485967a301c40aa4dd6192c071028b74a593601c408e9a51d6e00710297a86b35401c40916d9ce26807102635ab948701c409e26cd29940710256438ab79,0x4842ea61d950c04210ba9876543010842ae6151d8c04210a9b5847360248429e2d24d5809210a874b936501084190e1ed6a4092108a7436b9501084118e169ee40421043658a79b010806ea61d950c04201ab9854763010806a6d611cd809201a78b49356024806a1d2e4d940420164387b5a902480629d0dae540420146385a7b90108050d9629e6c06210b945687a3018842d25961ce8062109b457a6830188412e59cd6280621094b75a63801884126dd8d6a005210976ab8354014841e5a8d6e10052107693a5b48010086ea61d950c04021ab9854763010086a6d611cd809021a78b49356024086a1d2e4d940402164387b5a902408629d0dae540402146385a7b90100850d9629e6c06120b945687a3018482d25961ce8061209b457a6830184812e59cd6280612094b75a63801848126dd8d6a005120976ab8354014481e5a8d6e10051207693a5b4801840ae515a1e8c06102b4965873a01840a6d15e9a0c061024b967358a01840a52dd698e00610249b7635a801440a5daae0d5005102796a35b84014409da4e96d200b210865ab7943,0x0,0x0,0x0,0x0,0x8842ea61d950c0a210ba9876543028842ae25d0d940a210a8b347965028842a52ce1d940a210a734b98650288428de26d1940a210a49783b650288411a25e96cc0a2104a798653b028806ea61d950c0a201ab8974365028806a2cd1e5940a201a94b387650288069cd2e61940a201a3789b465028806925e0ed940a20146897a5b302880529e6194ec08210b987654a3020842d59e250e8082109b786a3540208426a19ced500821098ab376540208425ece9a15008210963ab87540208424d9e2e950082103976854ba028086ea61d950c0a021ab8974365028086a2cd1e5940a021a94b387650280869cd2e61940a021a3789b465028086925e0ed940a02146897a5b302808529e6194ec08120b987654a3020482d59e250e8081209b786a3540204826a19ced500812098ab376540204825ece9a15008120963ab87540204824d9e2e950081203976854ba02040ae61d9528c08102b5678943a02040a6de1a8d50081029a8673b5402040a62acdd9500810297b3a685402040a58eae1d500810293678ba54020408e5da152e80c210b876543a90308422d9d6a50c0c21087ab96543,0x0,0x0,0x0,0x0,0x0]]
private def J_B9_2 : Groups := [[0x2b485967a321000ad21659e8c48002b485967a310200aa4dd6192c84002a9375864b12000aa4dd6192c408028b74a593621000a2dd2964d8480028b74a5936102008e9a51d6e0840023a69475b8120008e9a51d6e04080297a86b35421000a5ea1acd504800297a86b35410200916d9ce2688400245b67389a12000916d9ce26840802635ab94872100098d6ae521c48002635ab9487102009e26cd299484002789b34a65120009e26cd29944080256438ab79210009590e2ade44800256438ab79102,0x6e515a1e8c84001b945687a3120006e515a1e8c40801b4965873a210006d25961ce848001b4965873a1020066d15e9a0c840019b457a6831200066d15e9a0c408014b967358a2100052e59cd628480014b967358a10200652dd698e08400194b75a63812000652dd698e04080149b7635a821000526dd8d6a04800149b7635a8102012196ade50c84000976ab83542100025daae0d5048000976ab8354102001e5a8d6e1084000796a35b84120001e5a8d6e10408007693a5b48210001da4e96d20480007693a5b48102,0x16e1d950ea484003b987654a321000ee61d9528c48003b987654a310200ed59e250e884003b5678943a12000ed59e250e8408058b675a94321000e6de1a8d50840039b786a35412000e6de1a8d50408039a8673b5421000e6a19ced50480039a8673b541020161eae5950c8400398ab3765421000e62acdd9504800398ab3765410200e5ece9a1508400397b3a685412000e5ece9a15040803963ab875421000e58eae1d5048003963ab875410200e4d9e2e9508400393678ba5412000e4d9e2e950408033976854ba21000ce5da152e8480033976854ba102,0x15b495768a310205ae5195e0e8408379b85a67342100de6e1699cd0480359b85a67341020aa6de0d5a908402a9b78356a412009e6de0d5a9040838ab89567342010e2ae2559cd00841096b78a4532100425ade2914c4800b96b78a4531020ae5ad5ce1288402b96b57384a1200a25ad5ce12840838b9a6748532100e2e699d214c48012967ba835421004a59eea0d504800d967ba835410203e61ecd29948400f987b34a6512002a61ecd299440806a97b6853420101aa5eda14d008408b594a8763210022d652a1d8c4804097438ab562101025d0e2ad584803f97438ab561020229da62cd1480408a7698b34502101ae251ce95884006b89473a56120096d21659e8c84025b485967a3120096a4dd6192c80425a9375864b021,0x5ee5159e28c40817b4965783a1020c66d1a29d4c840319b468a7531200be6d1a29d4c408299b857364a2100a66e15cd928480269b857364a1020e6ea59d610c84039ba96758431200c652e1a9cd48403194b86a7351200be52e1a9cd44082998b7536a42100a662dd4da904802698b7536a41020e6e69d960d084039b9a7658341201061dae9650c8400e976ab835421003a5daae0d5048009976ab83541020da5e2cda91484036978b36a451200d25e2cda91440807b79a6853421001ede69a14d0480369873b6a542100da61ceda950480349873b6a5410201ee5daa150c84007b976a85431200ead96269d0c8403ab6589a7431200eee6195e90c8403bb98657a43120092e515e1a8c84024b945786a3120092d25d618e884024b4975863a120,0x13eea1d950e48404fba8765439201052ea61d950c8404fab875634921013eae1d58d2480414ab986745321007eea5d5218c8401cba9754863210072ea5d5218c8041fab9745683210072ae5d15a0c8401cab974568320103aea61d950c8400eba9876543201026ea61d950c8401fba7986543210072e9e61950c8401cba798654320107eade5a114c8401cab7968453210072ade5a114c8040eba895476321003aea2551d8c80409ba895476321007ae9525da0c8401bba549768321006ee9525da0c80436ab74986532100daadd26194c80434ab749865321007aad51e618c8401bab547986321006ead51e618c80436ba74895632100dae9d22558c80434ba74895632100daad1d9660c84036ab47659832010d2ad1d9660c84036ba47568932100dae91d5a24c80434ba4756893210132ea1d950e48404cba876543920112aea1d950e484000ba9876543210,0x2cba48576392100b2e9215d8e480417ba97865432100b2ae11d5a4c8402cab847569320105eade5a14d084020a9b87654321008eea61d950c84023ba987654320111a6acd95d20840459ba3756482101166e8dd592080431ba95876432100c6ea561d90c8042fba958764321011ae1295da4c84045b93a57684210116e4e95da1080431ab59786342100c6ad65e18d08042fab59786342101261d96ea50c8401e9876ba35421006e61dae8d504801b9876ba35410207e25d6ce9908401c8975b3a6412007225d6ce99040811ba8796543210046ea1e5950c8040cba879654321007e615cee9188401c98573ba46120072615cee91840811ab7869534210046ade1a54d08040cab78695342100faea1d9650c8403eba87659432010f6ea1d9650c84029ba84756932100a6ea11d5a4c80426ba84756932100a6ad215d8e484029ab485763920109aad215d8e484001ba9876543210,0xb6e9d1618e48402dba7458639201056e9e61950c8402d9b38657a41200b66ce195e9040816ab976853421008a6ad51e0d8840219ab5478362100866ad51e0d880444b9a76538421010ee69d94e1084043b9a765384201042ae5da14d084010ab976853420102eae5da14d084022b87a69543210086e1e9a550c48021b87a6954310211229add14e4840438a6b7453912010e29add14e440837ba79846532100dee9e61194c80435ba79846532100666dda290d4840189b768a4352100626dda290d4804198a57b3964210062295ece590480188a57b396410203ee9e25950c8400fba789654320102ae9e25950c84012ab854973621004aae1525cd88040dab8549736210102e9a15e50c84040ba68579432010fee9a15e50c8402bba48756932100aee921d5a4c80428ba48756932100aaae115d8e48402aab845763920109eae115d8e484002ba9876543210,0x146ea1d950e484051ba87654392010ceea61d950c84051ab4675839210146ad19d60e480433ab5786943210121e2d952a4c8401dab976584321006aae5d9610c8401aab9765843201076ea5d5920c8401aba975648321006aea5d5920c80430ab98765432100c2ae61d950c8042eab98765432101221daea550c8401dba798465321006ae9e61194c8401aba7984653201076ade52158c8401aab794856321006aade52158c80430ba89547632100c2ea2551d8c8042eba8954763210076e95261d8c8401aba549876321006ae95261d8c80430ab75948632100c2add65218c8042eab75948632100c2e9d525a0c84030ba75496832010bae9d525a0c8401dab457698321006aad15da60c8401aab45769832010c2e95e1a50c84030ba57869432010bae95e1a50c84030ab57684932100c2ad5da124c8042eab5768493210136ea1d950e48404dba876543920112eea1d950e484003ba9876543210,0x13ae1d950ea484014b987654a3102052d91e560e8408119a873b4562100466a1ced1584800c9a873b4561020fa6a0dd2d948403e9a8374b651200f66a0dd2d9440807ab897436520101eae25d0d940841198ab4735621004662ad1cd584800c98ab473561020fa6292cdd948403e98a4b37651200f66292cdd9440807a8b43976520101ea2d0e5d9408411943b87a6521004650ee1e9944800c943b87a651020eea52e1cd948043ba94b873650210464d1eae194840119347ab8651200324d1eae19440807a739b485620101e9ce6d21580843ba4973b8652010ee925cee19408407a37489b5620101e8dd226d580844c9538674ba21013254e19d2e84804a9538674ba10204ee61d9528c84013b987654a312004ed91e560e884013b6479583a120,0x142e1d950ea484033b987654a31020ced59e250e8408428a675b9432100c269e1acd50840309a786b3541200ba69e1acd50408309b8673a542100c26e19ce9504802e9b8673a541020f2ea61d950c8403cba987654312010a1eea5950c8403098ba376542100c262e8dd9504802e98ba376541020c25e8eda1508403097a3b68541200ba5e8eda1504083cb9a5678432100f2e6959e10c48030963ba87542100c258eea1d504802e963ba87541020f2e1a965d0c8403cb86a597431200f2dd5aa250c8403cb756a89431200c24d9e2ad508403093678ab541200ba4d9e2ad504083cb5798a6432100f2d5e62990c4803cb68795a432100f2da1e5690c4804d9865743ba2101366195d0ee84804b9865743ba1020cae61d9528c84032b987654a31200cad59e250e884032b5678943a120,0x13aea61d950c8404eba987654320113aea61d950c0844eab987563421013aae61d58d08044eab987563402113a6ad9215cc8404e9ab64857320113a6ad9215cc08449a9b856473210126a6e1591cc48049a9b8564731021266ae1518dc840499ab8546371201266ae1518dc40841ab9857643210106ae615d90c80441ab9857643021126e699e114c84049b9a678453120126e699e114c408499ba6748352101266e99d20d4480499ba674835102106ae5610dd884041ab9584376201106ae5610dd808449ba9438657210126ea50e195c48049ba94386571021066e9d2194c840419ba7486532011066e9d2194c08449ab9436875210126ae50da1d448049ab9436875102106e69d1a0d484041b9a746835201106e69d1a0d4084419ba4753862101066e91d4e18804419ba475386021106e691cd5a084041b9a473568201106e691cd5a008404ba9876543210,0x142ea61d950c84050ba9876543201142ea61d950c084509ba8657432101426ea195d0c804509ba865743021142a6e15d90c84050a9b857643201142a6e15d90c08447a98b54376210122ae61951cc84048ab9865473120122ae61951cc40848a9b856437210122a6e1590dc48048a9b85643710210aae61d950c84042ab987654320110aae61d950c084479a85b7643210122ea5a1cd5084048ba9687354120122ea5a1cd50408489ba6738542101226e99ce150480489ba67385410210aea5e10d9484042ba978436520110aea5e10d9408448a9b638754210122a6d8e1d5048048a9b63875410210aa6dce119484042a9b73846520110aa6dce1194084429ba74386521010a6e9d0e194804429ba7438650211226acd9521c840489ab3654871201226acd9521c40842ba946758321010aea519d60c80442ba946758302110ae691d94e084042b9a47653820110ae691d94e008405ba9876543210]]
private def J_B10_1 : Groups := [[0x842ea61d950c04210ba9876543010842ae5e1914c04210a9b76843500c842ea61d950c03210ab978645300c842a6dda10d406210b9a5438760188426e914de18062109ab435768010806ea61d950c04201ab9786453010806a6dda10d403201ba987654300c806ae5e1914c03201a9b768435018806e6950e1d8062019ba4537860188066ad0d5da005210ab9864573014842a6e1194dc05210ba96847530148426ad218d5c05210b9a6487350148426e91a0dd404021ba9876543010086ae5e1914c04021a9b76843500c086ea61d950c03021ab978645300c086a6dda10d406021b9a5438760180866e914de18060219ab435768014482ae61915cc05120a9b846537014482ea5a11d4c051209ab486357014482e69921cd4051209ba46837501440aae61915cc05102a9b84653701440aea5a11d4c051029ab48635701440ae69921cd4051029ba468375,0x0,0x4842ea61d950c0c210ba9876543030842ae61d58d00c2109ab64857301c842ae615d90c07210ab958437601c8426e9d2194c07210b9a74683501c8426e91d4e1807210b9a473568030806ea61d950c0c201ab98756340308066ad9215cc07201ab985764301c806ae5610dd8072019ba74865301c806e69d1a0d4072019ba47538601c806e691cd5a00b210a9b85647302c8426ae1518dc0b210b9a67845302c8426e99d20d40b210ba943865702c842ae50da1d40c021ba9876543030086ae61d58d00c0219ab64857301c086ae615d90c07021ab958437601c0866e9d2194c07021b9a74683501c0866e91d4e1807021b9a47356802c482a6e1591cc0b1209ab85463702c482e699e114c0b1209ba67483502c482ea50e195c0b120ab943687502c40aa6e1591cc0b1029ab85463702c40ae699e114c0b1029ba67483502c40aea50e195c0b102ab9436875,0x8842ea61d950c0d210ba98765430348426ea195d0c0d210a9b857643020842ae61d950c08210ba9784365020842a6dce1194082109ba743865020842ea519d60c08210b9a476538034806ea61d950c0d2019ba865743034806a6e15d90c08201ab9876543020806ea5e10d9408201a9b7384650208066e9d0e19408201ba9467583020806e691d94e00a210ab9865473028842a6e1590dc0a210ba96873540288426e99ce1500a210a9b6387540288426acd9521c0d021ba98765430340866ea195d0c0d021a9b857643020086ae61d950c08021ba9784365020086a6dce1194080219ba743865020086ea519d60c08021b9a476538028482ae61951cc0a120a9b856437028482ea5a1cd500a1209ba673854028482a6d8e1d500a1209ab36548702840aae61951cc0a102a9b85643702840aea5a1cd500a1029ba67385402840aa6d8e1d500a1029ab365487024842a62d50dd8092109a85b7643]]
private def J_B10_2 : Groups := [[0x2ae61915cc84000ab9864573120002ae61915cc40800a9b846537210002a6e1194dc48000a9b846537102002ea5a11d4c84000ba9684753120002ea5a11d4c408009ab4863572100026ad218d5c480009ab486357102002e69921cd484000b9a648735120002e69921cd4408009ba4683752100026e91a0dd4480009ba468375102,0xea6e1591cc84003a9b85647312000ea6e1591cc408039ab85463721000e6ae1518dc480039ab85463710200ee699e114c84003b9a67845312000ee699e114c408039ba67483521000e6e99d20d4480039ba67483510200eea50e195c84003ba943865712000eea50e195c40803ab943687521000eae50da1d448003ab9436875102,0x6a62d50dd884002ab986547321000aae61951cc48002ab986547310200aa6e1590dc84002a9b85643712000aa6e1590dc408019a85b764321000aea5a1cd5084002ba968735412000aea5a1cd50408029ba67385421000a6e99ce150480029ba67385410200aa6d8e1d5084002a9b63875412000aa6d8e1d50408029ab36548721000a6acd9521c480029ab365487102,0x1eea61d950c80407ba9876543021022ae61d950c80408ab9876543021022a6e19d4d080408a9b8675340210b26a2d915cc4082c98ab4653710204aea5a15d0c84012ba968574312002aea5a15d0c408139ab68534721004e6ada14d1c4800b9ab68534710201aea61d950c84006ba987654312004ae69961cd084012b9a65873412002ae69961cd0408139ba65837421004e6e9960dd04800b9ba65837410201ae6a19d4d084006b9a867534120082ea6195d0c84020ba9865743120086ae61915cc84021ab9864573120086a6e1194dc84021a9b846537120,0x26ea61d950c84009ba9876543120026e6a19d4d084009b9a8675341200c2ea61915cc84030ba98645731200beea61915cc40830b9a8465372100c2e6a1194dc4802fb9a84653710201eea61d950c84007ba98765431200baea5a11d4c8402eba96847531200b6ea5a11d4c40832b9a4863572100cae69218d5c48031b9a486357102022ea5e1914c84008ba97864531200bae69921cd48402eb9a6487351200b6e69921cd440832ba94683752100caea51a0dd448031ba9468375102022e69da10d484008b9a7684351200dae6950e1d884036b9a5438761200d6ea518de1484035ba94637851200d6e690d9d6084035b9a436758120,0x2eba98765432100baea61d950c8042dba98765432100c2ae61d950c84030ab98765432010beae61d950c84032a9b8765432100caa6e1d950c80431a9b8765432100d2a26dd14d884034a89b745362010b2a62dd950c84040a987b5463210102a61ed518c8043ca987b563421007eea619d50c8401eba986754321007aea619d50c8042bb9a6783452100aae699e0d148402ab9a67834520104aea61d914c84012ba987645320102aea61d914c8402bab98547632100aaae6151d8c4802aab9854763102052ea5e158d084014ba9785634201032ea5e158d084013ba987546321004eea61d518c8040bba9875463210056e69e114d884015b9a784536201036e69e114d884000ba9876543210,0xdaea61d950c80436ba98765430210d6ae615d8d080435ab98576340210d6a6e1d590c80435a9b8756430210f2a26d915cc4083ca98b46537102052a6da11d4c84014a9b684753120032a6da11d4c40815a9b685347210056a6da14d1c4800da9b68534710208ae6a1d950c84022b9a876543120052ae5921cd484014ab9648735120032ae5921cd440815ab9658374210056ae5960dd04800dab965837410208aea619d4d084022ba9867534120082e69d0e19480420b9a743865021086e69d4da1080421b9a753684021086ea5cd592080421ba9735648021,0xdeea615d8d080437ba98576340210deae61d590c80437ab98756430210e2a6e1d950c80438a9b8765430210ee26ad915cc4083b98ab4653710205a6e9a11d4c840169ba68475312003a6e9a11d4c408179ba68534721005e6e9a14d1c4800f9ba68534710209e6ae1d950c840279ab87654312005ae69921cd484016b9a64873512003ae69921cd440817b9a65837421005ee69960dd04800fb9a65837410209ea6e19d4d084027a9b86753412008eae6195d0c84023ab98657431200966ea1915cc840259ba864573120096e6a1194dc84025b9a846537120,0xe6e6a1d590c80439b9a8756430210e6ae619d50c80439ab98675430210e66ae159d0c804399ab8567430210faa62d50dd88403aa98b654731020ea26ad590dc40804a985b7643210062ae59e0d5084018ab9678354120042ae59e0d5040818b9a683754210062e69a0dd5048010b9a68375410209aea61d950c84026ba98765431200626ad8de150840189ab6378541200426ad8de150408269ba85764321009a6ea15d90c48026a9b86574321009aa6e195d0c48019a9b654387210066a6d950e1c48011a9b654387102092ea61951cc84024ba98654731200926ae1590dc840249ab856437120,0xfae6a1d950c8403eb9a8765432010fae6a1d950c0843e9b678a5432100fa6d9e2950c8043e9b678a5430210fa9eda6150c8403ea7b6985432010fa9eda6150c0843e867ba95432100fa19eea550c8043e867ba95430210f9a26add50c8403e689ab75432010f9a26add50c0843e7a896b5432100f9ea25ad50c8043e7a896b54302106a62de9590c84005ba9876543210016ea61d950c48005ba9876543102015e26ad94d084005789ab6534120015e26ad94d040804ba9876543210012ea61d950c80404ba9876543021016e629d8d5084005b98a76354120016e629d8d504080479a8b6453210011e6a2d914c8040479a8b6453021012e2a5d90d484004b8a976435201012e2a5d90d408401ba9876543210,0x112ea5e1950c84044ba978654320110eea5e1950c84044ab9875643210112ae61d590c80443ab9875643210112a6de1518c84044a9b78546320110ea6de1518c8403fa98b754362100fea62dd50d88043aa98b765432100fe6a1ed14d88403f9a87b45362010ea6a1ed590c84005a9854b763210076ea61d950c8401bba987654321006eea61d950c8041db9a78645321006ee69e1914c8401bb9a786453201062ea5e1950c84018ba9786543201042ea5e1950c8401d9ba87465321006e6ea1d194c8401b9ba874653201062ae61d590c84018ab9875643201042ae61d590c84018a9b785463210062a6de1518c80410a9b785463210066ea61d50d884019ba9875436201046ea61d50d884002ba9876543210,0x42ba987654321010aea61d950c80441ba987654321010aae5e158d084042ab9785634201106ae5e158d084046a9b87654321011aa6e1d950c80445a9b8765432100f62a6dd14d88403d8a9b745362010eea62dd950c8403da897b54632100f6a25ed518c8043b9a87b56342100a6ea619d50c8401cba9876543210072ea61d950c80433a9b6783452100a2e69a1cd1484028b9a68734520105aea61d950c84016ba987654320103aea61d950c840339ba8547632100a26ea18dd50840289ba86375420105aae5e158d084016ab978563420103aae5e158d084017b9a87546321005ee6a1d518c8040fb9a87546321005e6e9e114d8840179ba78453620103e6e9e114d884003ba9876543210,0x11eea61d950c84047ba987654312011ee694da11c84047b9a53684712010ae69d94e1084042b9a765384120106e69d94e1040846b9a85463721011ae6a1518dc48045b9a8546371020deea619d50c84037ba986754312010ae699e114c84042b9a678453120106e699e114c40846ba967483521011aea59d20d448045ba96748351020deea5a10dd484037ba968437512010aea50e195c84042ba9438657120106ea50e195c40838ba97486532100e2ea5d2194c48042ba934578621010aea4d15e1848041ba93457861020dee694de11884037b9a5378461200e2ea51d4e1884038ba94753861200dee68d519e084037b9a354678120,0x122ea61d950c84048ba9876543120122e69159e0c84048b9a4567831200fad9e8d526084044ba9856473210112ea61591cc48043ba9856473102112e6a1950dc84044b9a86543712010ee6a1950dc40839ba98675432100e6ea619d50c4803eb765a9843210112ea59e0d5084044ba967835412010eea59e0d5040844ba9583746210112ea560dd1848043ba95837461020e6e69e10d5884039b9a784356120112e694e1d9084044b9a53876412010ee694e1d9040839ba97483652100e6ea5d20d9448039ba95348762100e6ea54d21d848044ba9345687210112ea4d15a1c48043ba93456871020e6e6915da0c84039b9a4576831200e6ea51d58e084039ba9475638120]]
private def J_B11_1 : Groups := [[0x842ea61d950c04210b9a8765430108426d9e2950c04210a7b69854301084219eea550c04210689ab7543010841ea25ad50c01210ba9876543004841e6a2d914c01210b8a976435010806e6a1d950c042019b678a5430108069eda6150c04201867ba9543010805a26add50c042017a896b543004806ea61d950c0120179a8b6453004806e2a5d90d402210ba9876543008841e26ad94d002210b98a76354010086e6a1d950c040219b678a5430100869eda6150c04021867ba9543010085a26add50c040217a896b543004086ea61d950c0102179a8b6453004086e2a5d90d402120ba9876543008481e26ad94d002120b98a7635400840aea61d950c02102789ab653400840ae629d8d500321098b7a5643]]
private def P_C11 : Groups := [[0x5092143a86947a88a29a9308a71898632154060257,0x1907a523889360a62a4a90787a9898654134602537,0x8a2407359982a4a947680978a06a98607361532154,0x39a05181a9436887a9598a81276a98760457310342,0x6a913489504a8a4809892378505a98752114637260,0x1809734a29a8503291a8a77a891498542631050267,0x95a2348a701289638a85389a096a98165671240573,0x27a9348980a16a4899316584a35a98563710267204,0x793581a82a359827a16a9a89670918241050346327,0x38a672590896a93a60581a83934a98157021465073,0x59a62480a961878a0958a873950a98713265124370,0x948152a739a478459a086aa896298325173670514,0x28a67504989041a49a30a69815a898163723410675,0x5286173a992830aa58919480aa9587076230461425,0x3840962a198457a92a0a81486a9298560357104132,0x2934167a84091a889a26a3a8981098075460753241,0x6421935a879a10898a6a828695a498024174602375,0x3861450a989a6549a373a182a29898227104570643,0x5409631a86491a8187998a786a2298220354376051,0x5481732a9328a799a8080aa4996698664521437350,0x79a56389a5702883a498081a092a98406276134175,0x697184a08941a897aa2193a5866a98302545712036,0x9a7218a961581982813084a496a98457260235371,0x98347a8a4139a57980a6932218a98257614576403,0x867905a4a1529984a083a289037a98316357246140,0x7495a1829a648489a1838a39074978025361752604,0x38a91479a14578098a268a19633a98263750472501,0x7689514a2986a5489aa389a1077948031260534267,0x38a24794a2580998a4897a72391a98601253460357,0x589034a0a98219a853821a49066a98176443521570,0x17a93688a54799871a9a58240168a9053241374026,0x1a938278a5479978a562a819360a98056214752413],
  [0x89a305651943a8965a7a1284891a98277630564021,0x38a2169248519896a439a7a9480982077035621534,0x78a41298a24090985a9a6169833a98301524705176,0x29a67488a9376918a225a870290a98035464713562,0x62a09389a37488390aa589678548a9512563417260,0x8354026a98964293a791aa81855a98703564761402,0x43a5721988a954987a6a5952871a98032167440365,0xa9807268605a39028491aa87293a98437152641650,0x8a0246992174aa9867482853a93a98170631526054,0x178564a9789a0982a089a63174a98346512403157,0x96a310858a9437862a8a9972310a98250154762473,0x58a264994682a9a8565a3805791a98307114623705,0x2095a18a96548698aa839870421a98763041260375,0x8915604a79a16a082839a081a94928332751462750,0x5194a089a0718896aa827259833a98372654607241,0x94821360a834a9a8169a5a78930819771602455423,0x864a295831a9a957a289981637a98376404721605,0x2687a598a3519a879923a496806a98134002715426,0x739682a48965a87a9a84791a065a98510354273416,0x8231a0991276a896a5a83a89923728474015206513,0x5930641a809a238a8548907a95a898271234671065,0x5706923a897a318892aa869a485598462107234605,0x846123a9a86129092a8a998705398557341607462,0x3905172a8a9015878a484993aa3898664025214703,0x7328946a19a1508894a6a3a8709398564270715423,0x6487520a90a841989a26a99033a898337172561450,0xa29315895a1638789108a8a9244a98742456307601,0x59a2178946a285a89387a184693a98641726057053,0x6328957a459823aa9858a9a4071098104421653267,0x58a9302948056aa9842a5809177a98741736425130,0x39a5478a09728807a93a0869860a98624151732450,0x81a075935940a9a8786a1289025a98366742571430],
  [0x7392a189a1068869aa837749855a98455407623021,0x5931a080a9618a872968a809534a98744231562570,0x159806a8a5349a98762a9843126a98322740157106,0x916a348a72618908a89368a9531a98073442506521,0x590a3481a907885a0987a689264a98166213470235,0x7546832a984a5399a878a692a69798112345702046,0x58a07298a37692986a9a1149852a98411005736432,0x43a82098a5019981a6a33987293a98757264501463,0x7931620a839a4684a83891aa985098521064752173,0x382467a9a8713989a6179a095a898552120346147,0x5870261a9a817099a378a51990a898442256037361,0x89a0352984a21367a1a09828390a98645405327761,0x218a3793a840998a448a9760592a98605127361534,0x951742a88a976985a8a61a4973898315423605207,0x674a10298a821689a4a919677088a9374133256450,0x2597601a88a91298a3a968256a4898354764132570,0x9473061a889a438a7292a8a0964898201146052357,0x98a2735289a1a904283a594267a898416057413602,0x9a016588a5919a7080a79538648198246751347320,0x95a7018894a2a874829a965270a898365061741532,0x9a53018897a0a294802a852675a898266450131437,0x58697421a9a82148a995aa85364980306731205174,0x93a01588913aa85785a6291043a898620713476425,0xa937628a9804839595685a0271a898507161340432,0x2419367a889a4189a4a9580a206898502132675134,0x68a54198a30179283a992a95584a98204731166205,0x23984705a8952449a82a89a713289a136510047652,0x9a7612821a967881a4983a79801a98300736542651,0xa681499a2738829a1295a37805a98735461547062,0x784a31998520aa908209a683147a98621432576450,0x8a2946548a15299682aa7953860a98703401274516,0x95a1348153a28a984098682a279a98677613504352],
  [0x4082a6958739a0a81498229a060a98532676145370,0x869a41039517a8a9353a928a803698756401257423,0x8567340a9a08199a0182a948a72983263251051467,0x8903517a6a759860a19a5892281a98220675344631,0x1845037a9a48997a6980318a565a98237610273415,0x689475aa96817518a9986a20031a98320573765421,0x8a4236969452a892a392a687870a98077360143512,0x980357a98a5347841a1a64a9983968166073522104,0x298056a8671a9a78696a7934825a98415001374236,0x98a326083675a0a59894a952687a98744271632015,0x4a8906298325a418998a2a04351a98156027564073,0x879321a0a9426908aa839865150a98543561172460,0x82a649329374a98a1a985687050a98055164421367,0x967a5380376a8a98598a4859436a98244137602175,0x294a608a1945868a2928a809574a98733614526710,0x26a83093876a998a1a982069543a98150447521673,0x258a6794a1859890a15a9986543a98303721076425,0x97126458a2a8791a87985a549019a8041263374025,0xa4985628a726399817492a80a75a98034605163217,0x7290a184593a89a832a86089156a98546275612340,0x5a908232937a8a1945863984a01a98710421674365,0x198276a86924a218a995aa82403a98043057641752,0x4a9201882935a9508aa46869157a98637645713240,0x59a86203804a9806a9a57981313a98471654072653,0x168472a99a867875996a1a8493a81512327305604,0x6890257a398a0a3498792a74815a98471326304165,0x7a1069890a5348089a8a6987271a98251642334057,0x8263a983941a9a8357a0972584a98752513601764,0xa964328785936a985764a2a9815a98174235047106,0x798512a86940a7982a7a1a69804a98031260352754,0x38962a498506a9a25a862184579a98171464530732,0x639825a78943a891a24a9a80652a98715040163472],
  [0x50384a98a27498a9761a9931805a98276141567023,0x24981a689540aa893a129581737a98037656340251,0x897041a2a957158a3968a849170a98564306123527,0x7a891389514a98a02789a37026a98462356104357,0x4a95789562a819a8a805892573a89217336142065,0x689425a0892a153a9a804987646a98734571350216,0x98326a0a8390248419a25915a86a98157304127046,0xa5281986a15979a3892a198406a98432450763271,0x789306a59380a8192aa39538a74a98524604176253,0x493682a87905aa21987a19a8343a98756106512473,0x69a517881972aa95186931a8024a98045076234531,0x689347a268a13983a5a94a19860498017405217653,0x17a920893a54882a598a4698717a98342061503267,0x218a749187a59a83996a9071852a98530445231607,0x7829a31849620a945aa8912a801698563071345762,0x982453a8a9604352a91807a9817a98765704230561,0x75846a986943aa9269a84806351a98021057143276,0x493812aa81709871a95916a5804a98572342307651,0x6a0924809a738698a8069a78341a98712541756203,0x58a9647920a78768aa899065731a98031452147326,0xa86510982a765961993a9828a53a98324032417675,0x249817a98514a854a3a9a309282a98357027106364,0x685914a98123a79a683aa094857a98275012473016,0x8a90154985a28194aa69453771a898327052643061,0x4a965189856a8a9358a7096442a898071225673104,0xa0932488059aa94098038a5667a898177356224310,0xa967318a84978975a850914223a898522610701463,0x38a95169083aa48992a6827273a958742106415603,0x9a1726884a92a934804a9815138a98055370624671,0x9a163588a293806a98519a2776a898741047603245,0x809741a579a89a5a5249856310a898631647232075,0x6584370a98903aa8939a154a784908215470612653],
  [0x1a906386a09318890a85927a287a98257461264350,0x8165074a9a193a981729883a125a89306744502361,0x4a87219a857098970a49334a984a98653226107154,0x389a715489063aa82919a348215a98267502367401,0x8a937213a62192598a8178a0943a98407510364562,0x18725369aa84296482945a9a86098a057302114376,0x3a85129829057a9a842696a8021a98466071435732,0x6a0714598a9878940a91682a364a98312053761204,0x39a86151a94288916a0a6783914a98470554360271,0x916a0385a93048827a8a9952087a98241437612560,0x785294a98310a9a82335a78a901a98065270412673,0x859607a980754a6a9582a3a8946a98211470372536,0x4a9738942a78a1894869385a01a98655337120624,0x921a7086a91248583a8a9980765a98347100546312,0x485a369a71328198a392a865907a98275047610243,0x97250648a83a09a52a858919621a89365706143472,0x6895a138a95729a3013a5878912a98741067263045,0xa4680219598478a094a513a985498a362057716234,0x98a1720a6724859a18290953a80a98353146107462,0x7a915280692a89587a8481a3973a98644520315607,0x387924a89541a495aa8941a8062a98600232615734,0x5128043a998a54a98278039a62598a672135367410,0x829760a8a954629a657a1858309a98340236017215,0xa5614378968098495aa3a978026a98075411202356,0x8a73629897236a950a248a6a978983544215630017,0x38945162aa9859682a23805a974a98776034161205,0x89712a59876a7a938a90185a65a98341420627345,0xa9627518519a8964a0189a1048a89423613457760,0x64925a87a94189a838a52786906a98072351430176,0x76985120a894aa589a069358160a98406372417235,0x8a621490943a589109a7a878556a98306143521027,0x94a16784a372898a53818956910a98200631246745],
  [0x168952a258a49809aa79a598317648047323461065,0x6398a252a93582a5980a9687427a98400164753162,0x89724a98765a269a8a1a058946a98514210732536,0x28a40198674a91a9787996a8534a98355026340127,0x739806a89064a809a3a7a717982a98411352043657,0x189537a8a4093109aa1398a8675098467265420321,0x381597a8a45909a0651a9828170a98241642035637,0x483952a78639a934a8a7a982401a98012567105364,0x136a9089a207818a986a9481456a98744320351726,0x748915a6a8492981a0a45a89226958030125371476,0x591a4889263a829a1a6a018947928371576502304,0x956814aa164781960298a93855a8a9722037406315,0x19a63781839a8a9419a3855220a898457634570162,0xa1924688179a9860a81394a751a898352635007421,0x79a3618398a6893aa890644512a898420152735076,0x84a12698a91594a3986a627157a898350715243046,0xa594618a81908973980a25a756a898275342731046,0x9a3268890a59a8374a8146372a898751603165402,0x9a63418a891718938a69257a60a898054672073521,0x829a614a5980945a814a8927721985301630764532,0xa6970481859a89509a1a836716a898357264507321,0x9a7510889a72814a091a9485278a98320657265431,0x4963058a894798248a2a469160a898216307715234,0xa0792389a18786799a685a0440a985453501426317,0x9a50368895a2584a897a931461a898420316247705,0x78a651989a1093a9a7482346058a98433721016725,0x39a072889a459a1386a28790142898641325450637,0x21a967898a4809a9a418407623a898305017463152,0x293860a29a85859a4a3a9137028798173704612645,0x98a72538a953781aa9693284417a98466253407201,0xa947158895a1893612aa839270a898627452600341,0x94a8130418a8a979236a9124408a98672530170654],
  [0x894521a069a8a1798a6a9032045898733512476150,0xa95120828516989a2357a8a3904a98644350273671,0xa386798a17291098a980a92650a98516372514340,0xa91358489a2982a8a64936007a898625074712513,0x8a92571980a1791a2a85964274a898432543601607,0xa910568869a59687a851932a348198730235742106,0x2386041a998a04698a172aa3498598571625370164,0x490a6380a59378893a84a198005a98122715637460,0x29853a84937a93a8038aa12964a98172664570153,0xa2390689823a8495a987a261538298176402541703,0x29a137580895aa972458809a660a98667014372435,0x9a64758a75038703989391aa081a98131462547260,0xa028739041859893aa918a96742a98517262360504,0x689705a90874a59a0a6884a3927a98212516735460,0x298410a39847aa3847928a91a05a98351070536264,0x4a907588a697a9539868426034a898125067305214,0xa319268a9867809493181aa542a898475063207631,0x4a95289a80681a795a8954334a898364735172610,0x49a2758968a3890aa508619446a898031752437126,0x1a49738895a6982a864a914230a898254106702753,0x89a76256a89094a81a792386351a98143527504016,0x901a6288279a5a6a98387945209848475643701312,0xa5980278941938a8a607a45927a985437351610462,0x409786a86975a9a5873a8421964a98252347501306,0x489703a0a9728a97180586a5931a98123640215647,0x97a538a39748481a86998a2102a98242657136450,0x283a70981a4399a138a22958926958415064170372,0x186970a58926a9a608a917a8743a98237431405256,0x538796a90861a980a21aa827957a98202465031437,0x8a953418903aa491946852a015a898602407316275,0x86051947a9a709a878a18936a02198324654721350,0xa824109890a1980621aa698357a982572335074641],
  [0xa096248839a2987059a8052746a898755421637130,0x8a6379829a9a609801a4582569a89121432570436,0x2a89674987a89010a95a2384107a98135642715360,0x49813a581960aa9058a39571286a98202767503441,0x94501a805824a9a846a31980975a98327627560431,0x890542a39a70680a9a83178966a958712546735240,0x59072a8a096488279a93850a180a98343145217650,0x589a34192813aa8309a63180947a98276016742553,0x759861a5842a90a898a6a793045968401046372175,0x6408173a9a987896aa9614829a5782521530726304,0x7632015981a4398987a8a569a83987450042676123,0x5839142a798a312197a80a7a190898664204572351,0x528471a92a8359891a5a99a864598647361072305,0x3762951a89a67589386aa838a79198014521374026,0x3695810a289506a598a8a39a753298742120376145,0x7854216a992805a9a7383a2a819598063457613042,0x1249360a829a03878a9892aa862598547315061742,0x1258967a490875a98a54a831a79298324105643607,0x5298761a0a0937838a9965a14a3898462107624503,0x5937416a89a6308842387a95a97898072504126143,0x1926850a489623aa2981748a5a9098754061543762,0x5809426a789a416a9744598a51a898102153076234,0x189243a6683a598a5997aa0106898524365141720,0x1689042a585936a298aa09a7180198374456122350,0x758213a98a126989a4a699020a898654064753172,0x4583761a98a317998a4a4297290898002321455637,0x6598240a795874aa983816a2769a98320143750156,0x5190274a84a9328938a8a7863a9198661571024503,0x5370962a89a7268597a8a9a8437598440123650137,0x7398640a291486a8a964a85a779598503762530124,0x1397456a83a950889a58a69124a898072164032735,0x7968014a318a209895aa019a265898264034271675],
  [0x3917406a8029a78894a8a5a8029198256174356230,0x4168503a9082a199a858329a769198765425713640,0x3804725a998a204975a8a1a6986098617607213435,0x1968254a789a0632a1986aa0931898052360427571,0x6984715a0851a391a794aa98839582302326705461,0x8a63129980627a198a5a4196850a98543657701432,0x8946250a10918aa904a83689765a98365277124310,0x209851a298417aa98080a96a403a98375641735260,0xa958638a9426948a1487a09614a98217556327034,0x185937a8a27699481aa42954802a98260351367054,0xa831769829650a968a762a95843a98451071032416,0x7819a352934a8a8409987a52671a98201065632457,0x8367412a99824a6a31a87985a79198051072625463,0x89a7635564a298a94691a804385a98107156322074,0x90a612868043a39a018a919a787298542567133460,0x91a72380751a858a79a98986634985643214051207,0x5387412a91a839896a9a46a3856798072415123076,0x98673a4827963a68a0a49946825a98155347100276,0x3981750a6879a1a819a73965824a98450261043267,0x586309a79813a8295a9a1a60872a98746035041762,0x6a4210398598a981586a0a69372a98501734450762,0xa59742895364889a06a29283816a98311746500752,0xa408279347809809a89a5a69612938156123405347,0x6308721a99a08a89098a230574928a557162361430,0x18943a039852aa390a5898676a5978726042140315,0x93a726868a9123893a3a5169481a98504174052376,0x19346a8a09578a5839584896a20a98072313647215,0x8a1374997a20681a2985a391806a98565430462731,0x94a51681a503882a9982a390837a98727604651243,0xa86729a815497980a209983141a98352364720561,0x98a254028017a98a5a932319876a98364560524107,0x84a312908943a269a1a78950805a98655472261340],
  [0xa8125491850798a943496aa9781a98076351203524,0x4a986308a6709981a424a489305a98712560537124,0x718946a81659a798a193aa82675a98023046142735,0x83914a89156a198a2a7926a830a98563470456172,0x198034aa627987895aa65946087a98654320154327,0x861279a908623aa93058298aa15a98531567040742,0x90a6478a480328291a9407a9871a98317162653450,0x84a521397a756589a89a13298309a8032407616475,0x38a257997846a19a3a879284010a98462005653127,0x789546a85963a73a99a1083a284a98212054706153,0x17a95489a073848a9785a982067a98032516432517,0x78420569a865a99801a4537a96898a137240251436,0x76a94183a90148408a8a9308257a98256527147360,0x160a7439892a6a16898929a8354a08545304176012,0x78564a98a1369198a4a59324080a98302552716374,0x7a8052986a230998a12499a6815a98145645710372,0xa35810294928696a88a24a9063789a701414527356,0x35a9728a1629889a3391a843840a98014761526753,0x97a1628024a78a589894a958253a98501636243017,0x582a469a8604945a989739a1580a98131702463725,0x619843a409817aa9858a92a7504a98506273563124,0x38a24590852a9a98072a9967810a98614613547230,0x68905a189510aa9035a82698474a98474262103765,0xa92731889427512a93a628a9856a98050343167542,0x8167254a92a84995608a64a9817a98371430520126,0x9267051a8328a83a299a0a28945968451764301632,0x758946a893654aa9801a97a8215a98201326406735,0x47a93288a5219948a658a947103a98167002136574,0x5a6798694a78893aa983728050a98431302461567,0x38940a289160a76a9a49586a871918712530254736,0x638942a89170aa925a819745861a98705206435731,0xa820164954982a9817a6a094835a98305261727304],
  [0xa209137843894938a06aa982753a89657144071623,0x930864a869402a6a289aa890173981711345724650,0x789413a698a2a839580a972075a98251640312467,0xa934768796108578a8a9a918602a98013201245746,0x95a03488a594717a541989a5682a98623034767105,0x78a05394683a9a9825a99846415a98620215736074,0x83564a949a75289a1a809278103a98200163145267,0x6389a7498a302a87916a9364812a98101525470346,0x31a94589641a88a2a9848396070a98207576512364,0x2a091784915a818989a1a748365a98346350742601,0x873a61918a75697a994a9826824a98250643027531,0x281963a19850aa98737a4890a15a98577646520143,0x64a8198a327981a997a9348102a98754637265031,0x1a953686931a784a8989a138420a98425270764153,0xa95126870619898a6018aa59874a98744256073231,0x385279a938147a89a4a060a4983968042172165053,0x914a3508608a7986aa856299104a98241357761230,0x65907a894a2188a927a943818438a9213506652704,0x4827016a998a39a57a854859341a98302563647201,0x786954a59813a597a8a69a03825a98036424317265,0x384921a1897a2a2599a87834616a98504663057241,0x789a06281943a2986aa39307851a98145670126423,0xa9804572857390928aa84a19267a98314673150602,0x8651304a914a98a75a939818352a98730621247065,0x2769a389a4108298aa848496235a98106754301762,0xa1802639598577a9880a9707a46a89402135631427,0x86a412991075a2980aa83282937a98506417431562,0x4291a586a9208198aa859835207a98075364714362,0x56a847948930a958aa856172964a98201737045316,0x824a798a6259971aa692848934a98353140576102,0x94872a8a9641084aa799583716a98133275421056,0x2a49507389a47088953178a68a9498661273025314],
  [0x4789230a1918a60198a8a49a054298657403163572,0x3589276a089a046398a20a9a518298415603747152,0x7318054a921a869890a9a7a8492198653240560731,0x2781630a987a03939a6980aa598798546216074253,0x18539472a98a435a9812a063928a98602521064713,0x5489027a19a872418a5698a69a5498610302741365,0x2986310a739a87081a9a2645a98398546073561742,0x7984126a598632a781aa072a998398304651435702,0x7935612a81a90388a5918482a9a798456705641302,0x42a781039a3875989736a998254698612027361045,0x5486913a29a02189814a8a61a39098037502447651,0x1078932a58a54393986a6a94a86198420512530746,0x2490175a8159a78985aa5818a69098664210373425,0x3891670a497a658a914a8268549a98502321745026,0x1649025a8029a78983a8a79a584098346513271460,0x4819570a378903a920aa817a896298665340574312,0x7641835a9923a488a92856aa093798251407604123,0x5798042a18a96498a1259aa2735898321603540167,0x8072651a9a9638a9561a4984a20898445731003276,0x5896347a048a719468a590aa879298136072201564,0x2936140a85a43986892a8a798a2198501413747652,0x719652a8189a37984a8a79a047698325015743206,0x2064953a88947a398a78a39a205198150421304627,0x682741a99a37287298a0a9a184398315431605267,0x3651a729890a6787893a2a88939185021417644503,0x6937410a891a328384aa9811a89598204567042731,0x47a910528519a688a599284a282198327163076405,0x5192476a893a478298a8a328a09198006436155237,0x1972035a83a7098809a74a9a880698624357611540,0x295614a895a7186a8298a87a90398342037466521,0x876452a9a871590a29987a9380698142132647035,0x7584016a9908a15968aa528a694398332411707256],
  [0x4093261a8a6917838a98459a84a398750170322564,0x48029317a89057a39a6a29a2885098516057436142,0x392857a13a9748918aa2180a69698461574033152,0x5938042a7897a105a8097aa8059598632142071365,0x7268310a98512a9a987a7997a85498430014366527,0x6792450a8a98732a098816936a5a98354312451076,0x2839507a44806a924a9a982a981418117507645362,0x6974125a89853a8a94a850a6931898017304237625,0x963542a889a6a8708a9590a343898727135066214,0x4817560a97a186994a280a8a993198203575464321,0x7329840a193a6582a9881a4a931398604145772063,0x4962057a8893a6896aa41a95802898120033541746,0x3924650a8a8294981a8639a6a72898765405710312,0x689725a448971a9a588a2159a3498136400721365,0x5198642a783a197498a96aa8670798002752345316,0x951624a88a19598a7a4683a931898730247560521,0x9841052a798a372683a1692a890985654413706712,0x589467a273a96898a7a4956a82098125341507246,0x67984120a983a7058aa519a2839498521241675603,0x389164a589675a389a0a196a38798714245702136,0x7495621a84a9508896a2a89857a398061371044625,0x5681034a987a3199385aa59a081298726130244675,0x4815270a98a07699a5732989aa8398651026143257,0x7829561a469584a8a093a2a9581798302417042635,0x7598614a080a19498a6a4019a86398235142370576,0x4836902a598a7621a0984a9a468598751231574036,0x2398465a07619a8a98348a91a21098704140735326,0x7045923a8609a2884a99a86a817098145305623417,0x879423a68a39649a7043a896a8598571245016273,0x2549037a867a918928a8a9a6871598130354612047,0x1983450a74238a998a2a8695a12398670304564712,0x3489726a581927a29a0a894a871598160730516432],
  [0x3956874a19a81065a8286a0995a398072740324165,0x2a397541895a468812a839923a8098601406257153,0x5291704a8a920388a192878a9a5298374530467162,0x7268305a98a451919a78998aa41398426263757041,0x869457a33a8956908a40a8910a698147561372420,0x418635a958a46998aa6996285a798732271350416,0x2487635a9863a499a2a2998a281098057517044362,0x847395a28172a99a74a57a8893089136253024617,0x7149825a058a924982aa894657a098601376021345,0x1206973a828a35998a1a897a431498540304652761,0x5789312a693870a8a1a69a35918798024246150637,0x6790185a382593a9a285a789a63098217013462745,0x4a02365989127a882a933918a98058750672140463,0x3097561a891a048789a068aa897298265321450437,0x1394065a84965a882a9a9268a18798770541302346,0x5689301a48a126998a059a417a8398270340457621,0x269a517387a9308987a7a818294598016240543627,0x786241a97a8239a86997a09871498346153156027,0x3970416a8a4971858a2849926a8098265731345270,0x3714926a8196a28891aa698a078198045657342301,0x4680125a90897a1a809a949483a258356273175460,0x6903724a881a792850a9a2a9408698543325776210,0x493172a815a298a9588a3849a1784637702603451,0x1275936a8493a58a78699a883a7098420507126143,0x618423a9a81349a49898073957a98572124560163,0x590a21683a1894398a8a2397240a98725144653710,0x6930214a8893a5985aa871a2793898712470465263,0x57198043a483a6998a418aa6901398207513074526,0x9756a1248859a0a823a9694876589a361400372415,0x6349170a889a4589a119aa83732898236452760541,0x2960534a82895a8a978a69a5342898140533772106,0x9a510378284a938a5494598a260a98602273615714],
  [0x904a576288a25a894896a943157898130621704325,0x3985124a629840a18a57a9a9810798075024366531,0x7908426a508a519851a9a3a9308798136261547420,0x5839647a09a4028569a7a58a398698217472100536,0x7694201a89a5438891a0a78a798298526045361347,0x3970251a89780a48a748a6a9391298662014254537,0x4280157a919875a98a0a46a9832198360513526047,0x3704596a88954a198a1a69a8540798207541701326,0x1347956a8950a388a099a683a48198047210246753,0x38a740629a78109196a289892a2598524530740316,0x7014862a9429a388a5998a6a984526560315237104,0x9405612a88a96328a789a9a6440898715367027354,0x5069712a89a8768a918a319a765898304265120347,0x2709541a88496a98a0a948a6332898312355670174,0x951374a89815a8a28a659a3091898246375046271,0x9423167a8a897486a3a90986501898013045237426,0x46983051a8a914a92859a6821a6839235714032706,0x8350764a990a3980aa8492a6091878116524736520,0x7290345a8a891895a85a69a4770898104236730125,0x5268370a998102a598498aa631a598137160426745,0x240a67198890aa8958a19924063868534576214720,0x458a7210918a2399a8741a98794698365403726051,0x7936054a8906a188a1349a84a98298225651730374,0x7018543a9568a19948a8a9a7972598230672034165,0x6829173a51980a75a90a898331a698034727605421,0x7291460a849a058849aa870a891398362153056724,0x126795a89a7218980a8a308a94798334654052167,0x2749036a86947a88a099a584a48398531260752174,0x389516a258a249a9829a7408a6598413406221735,0x4396710a86795a88a298a49a068798502165332417,0x6093514a87295a889a16a5a8892798743732410065,0x6809173a598351a5a398a7a3958498440621570623],
  [0x7902314a836a198863a9a798854698542075341206,0x4795206a8659a183a894a948a41798107651270634,0x6789213a498375a08a96aa13918098514245736270,0x2958347a689703a4a82a96978a5698115533064207,0x4680531a93782a99a87a0894a91398715207642053,0x3492750a8a9041881a9758a39a8298172621347560,0x4728310a9a78369a98389645a97498625153762014,0x49a2075185a90381a8498689564a98367073165124,0x8790163a4a9081a920896458aa4598576532437120,0x7964352a89504a878a18a9a5938798123400563617,0x4970632a868a739a8269a8695a9084102155032476,0x3976021a88a946849aa049083a5898507625713124,0x6084372a99820a9a258a324a791898147071563602,0x12a53479889a628a949a04589518a8051377602364,0x2936701a889a7a865189a93a042898516470457362,0x69a3275088a9128a089479a3423898142517546063,0x1847536a95a827997a5a9881497098046016334527,0x4862730a91932a89a26a818943a498557073260164,0x4817603a99876a19a148a0a1928598532562763140,0x9834657a0984a51a7494a86a092898263502710314,0x637921a8a896398a5894a24a17898540361254367,0x9701645a88956aa1398a084a697898317257432016,0x1940527a818a90983a8a5a69314898354063250721,0x6297354a8987a8a9518a0a39641898003576542321,0x4392657a898a2849aa843a49170898176320153264,0x1075964a894087a89a2a38a1795098362350617124,0x5780324a9384a6995a81aa93894098107627265314,0x2638704a98a097984aa29a53051898532711546260,0x4195603a88a93498a07a852a195898210674231675,0x6952073a8289a689aa60894a741898401731432526,0x956724a89a8618a28769a33a95898370316120405,0x96a03478589a70a821937948a05a98146371253620],
  [0x94a167238839a0a83497981a516898574526304031,0x7295061a8189a89a4a038a29075898456373421360,0x3219705a889a78a9096a2a38154898662414537320,0x8941623a049a08a15a9798a4234898521570366714,0x7903465a88a9382a497a9a78631898112607645023,0x1963052a89a8481a597aa895620981773226044135,0x2693a0158869a89a2a549078013898701415276453,0x7932816a584a61986a794aa9308598035021675274,0x1349260a889a6896aa89227a301898547501603742,0x2613957a869a5188a97a980a168398437155037246,0x9374065a88a16986a8a2a979150898275324310746,0x3921407a88a948a0294a9a68031898617647352250,0x519726a8892a89a1a94a038275898375634706102,0x72a356989a4618a6898098794a378435254701126,0x19387062a2408a985a19a0a9822498475263574610,0x1409253a8985a23a865a2919863a98764123647005,0x1364920a8629a38981a8a9a3866798750437022516,0x31978265a89720a098aa34a8194798065540233617,0x17823964a9a84369a812a0819a0298507437105462,0x5934106a819a3788a6901a8a928398742407621503,0x4529736a8892a03a5698a4948a1298015143205736,0x975816a4689a7248a9a85931a6298315257001436,0x7692514a829a15889a048a80a94398306750236714,0x4529836a181590a938aa0987a25198076623103475,0x5479623a819a068a85981891a40a98043420532671,0x5703841a989a241043aa88a9900589637512437260,0x6947801a338974a8a6a29598a21798205521633407,0x5940821a6832a19840aa79a6908298374632541570,0x5a476109890a37848798a29a984580361051732264,0x789451a678921aa80994a20a58698235165237740,0x7396481a018963a8a9a62a87965098504502472316,0x139572a891a478a858a98539a0498623203756114],
  [0x4892153a78306a95a79a8219a48598027436760125,0x53981460a4a1698958a8a57a290398703621374205,0x5289476a318a379984a6a0a8397598164017322045,0x6389015a41a872989a694a580a3198205542767631,0x197265a8a39748893a0828a9a0698451724561230,0x50698742aa68394895a9a1085a2798120633710425,0x2a1869581a29a8937984a3960a598536717462340,0x419683a850a67939a181a87912a098253643057241,0x6481a09a193489048a879a3752a598725765301264,0x7590a2829a568a981852a48934a398463130176572,0x4896a719a6158874aa45959028a398020321367415,0x3a57098597a18a983837a98416a298462020153657,0x38a425981a74993a0695a82978a398712015460263,0x8563a49874a5099a43a91894827798211560370264,0x78a0359983a01a938735a92861a498215460745163,0x8a301698a0743992a454981983a798276316025054,0x5871a9698061aa8379a4356982a598424306137205,0x4792a5859a678892aa58960387a198631040315247,0xa3586982a359a649893497802a198716405746203,0x3695a7896a428098aa87689126a198415024073536,0x683a5198a032957a9926a80980a498475432165760,0x93a6108a856714839958a927a4a598274270631435,0x978023a8a2541920a8400699a8a798617137265450,0x54968a31a836984a9983a50160a198714203527476,0x493182a08931a83a95a3a768909758652547162043,0x295480a8a745982a1a19953836a298616035701472,0x589306a789a2394a7a69580287a198146453126750,0x69a73084a927868a78293845a0a598140135046237,0x812a6796a830194a998491a812a398457537064201,0x308a259284a09a48991a916850a498165650273174,0x27a95089a703889a6285179843a798315613065247,0x68432a9438a599a682a9081795a398570271624013],
  [0x92015a8a0475894808a965a890a298741652164330,0x7a9380189512aa4398493678a5a498626071035214,0x3196a0869a418a829689a78021a398527247035641,0x198462a8a934228a64a2998157a098075630561234,0x86a5429a19257813989a47a850a698316426073145,0x18a23690a824998a5269408977a098457572143610,0x59a01287a9468098a48082a695a398633152164770,0x1387a095480a9a869a93908562a598542610642317,0x8a237912986a3a9a981814605a298563740573142,0x5780a9490834a82a49a6a985164098627131452730,0x680a279128a09a82997a918524a398513767514062,0x960a4785a624817a998a986213a598513125473006,0x9a314083982a8a97483a59657a3898765014126203,0xa7912388a0399168a9628a537a1980502630447651,0xa901358098a3839a8951a4657a0898644725307261,0x5a937088a93798a3869131472a6898122046750543,0x9a26708891a3581a8927a9402a5898510463174632,0x29a40388a946937a8a951842182a98157302675064,0x95a20388a967853a98a649132a5898472170354016,0xa9852038901a846409a92a357a5898747542163210,0x7849216a395861a56a89a928a27498024173354056,0x865743a987a269940aa8749a89198113630254257,0x2819650a79a365849a278a82a29198307675140342,0x693475a869a138958a8a7a8079698245015246037,0x5192740a8a1069898a6803a895a298334524167170,0x3085712a908a29698a149aa3908684445351267370,0x3175964a892a65886a95aa98813798274054311206,0xa9253188a947918a48200a492a6898672134765510,0x198402a1a859729689a5a7611948a8760435326071,0x8a61709980a4920a8a4346597a2898356574621130,0xa903568a980782918a1293435a4898216304772065,0xa960538980a48960a8164a692a7898211534072536],
  [0x849035a8a39094a3a16892257a4898122650457163,0x8a692079683aa5928739173a4a6898411047265503,0x19a3048809a6869aa50942845a3898264705617123,0x10874391859a98a0a589a260497859627453621130,0x8a134598a9069a6785095a03281a98762305462471,0x7091a387a9858a9695a85267480498653402126137,0xa594208891a39322894a86245a7898677014035162,0x29a7038a8295986491a8a046184a98466335107752,0xa3924688905908a8a677a269381a98017241543056,0x7a596288a91698a079183a244a5898315431067702,0x891034a8509aa9038159a23a176898651456027723,0x639a5488a912982a195837406a3898023671024175,0x864952aa907948aa839806675a1983173620174025,0x695a0188a95862a98420931a057898474321576630,0x1780256a9a28539980a1298aa49098347517634520,0x8964a983a68a973a79167450a28948012544631057,0xa89369a804867a17a938529057182a142362041567,0x981aa8960982a4375a92167a38981762125406543,0x896a48a043a2909a25706827918a98215714304356,0x891a38961aa906a491524870a58928276432103675,0x913706889a528a4697a594280879a8457324362110,0x9a8473248a904983aa859606714a98657312650124,0x3a914084a89789a4987a72015a3898652117345620,0xa9503788269a8925a962832a1a4898411307365072,0x897043a098a2a594586a96451a0898566703221734,0x89a6104829a5a28919433a054a2898357046510672,0x69a1458a980489a348900a236a2898322170356174,0x849a730a8930a59198247a34685a98154772106203,0x809653aa1980972a189652a4481a98426754230531,0x987042aa5987857a5949a013385a98133264071625,0x8a970141a8949a2686a69038527a98523741705246,0x3a962482986a89a1a95802377a0898715460341652],
  [0x8a732198923a9a70854a9361786a98655043210247,0xa975238289a5981686aa62490a7898403640175132,0xa390128a8901819797a4835a6a4898572653046021,0x809437aa79289a6a965813270a1898265462130457,0x91a6578812a89a5a941120874a3898233560476201,0x894670a59a2321aa894986a4175898216735052734,0x9a84189312a82793985a0634a698a7732506171504,0x8a19394a8598461a8320736094a89a625073126574,0x8049aa9821896a5954a70367a38982623071625104,0xa98748a2097a90918783556391a8a2532614120467,0x8a59498a4341a9a406971820958a87726507033124,0x9710432a89a841827aa8690953a098650461524173,0x29a074894071a884a9a8436982a598366135501274,0x8490a255647a99a4838a469817a598671053361204,0x28a9416804a595a982971a7853a798307642106345,0x7a912085941a88a96778a94785a398462310302567,0x8290537a18a972694aa8932803a198650711765243,0x983576a698432a8a455a90a9830098107367261245,0x6528374a9a7808a96793a18549a598121407606235,0x68925a7871a3991a86a7559840a198405072632641,0x94852a890346a9a8753aa87294098765416073142,0x8925a49a582325819a74849a30698766103237415,0x9062175a8a863982a58a493759a098312746041365,0x49a2078187a59768aa25998036a198130615424637,0xa8631279089039a51a98412846aa98442503570621,0x69328a0897a028a57a91323869a498744521576013,0x6a982308405a9698475a9a8175a698141302642375,0x68a519875a94098aa90434826a398733124715620,0x4a802798a60729a91085992783a698355241601347,0x4279a089536a88a039a8393854a798162174642053,0xa035829864219941a89a5a2809a398743726346501,0x19a57685a937898a0038a81649a298426021763045],
  [0x6598a738403a96a985a9804254a198011732572064,0x4891a37489167aa981a5937824a098065267305421,0x489a6101867a9798a2a9668205a398573203214576,0x832549a689354a91a389aa0485a798177025261304,0xa29836862a918960903aa4807a598545724716320,0x7829a649610a8a9578a3972864a198103410753426,0xa5439188a926a986398402754a7898720352603154,0x219584a843a91a8953931a7841a698766517503204,0x598741aa831499a8257484a609a398607235216704,0xa42698795a18895a5a1893875a098172303464275,0x4915a28a1937898450a488a679a698062067135234,0x1a24598a792382893a98442860a798634511573062,0x79a5408859a16981aa9683627a5898637420410325,0xa1395086984a894a2895a6721a3898265074037641,0x5a92836981a769785830aa5579a698713264402105,0x5840732a98a90926a298aa48294578117653306472,0x39562a8a79508837a3982a9813a498712451046073,0x914a2787a689813aa8919054385a48355246076021,0x95a8367869a4461aa89093201a7898100273452456,0x6a791288973a98a57a9186104a7898451603254237,0xa935148839a07893a84697672a5898604701346215,0x48a16290a8579598a749a89573a198306216524307,0x184a379380a59928aa49669854a098602705132764,0x629a7385a1298891a896a74082a098457303165472,0xa25736988a6799a3894780164aa98142651045037,0x598a7437982a53a98028a13539a698104324672105,0x7a96028694a3891a288258a069a498350167325174,0x6582301a98a90398a3a1950784a698417723612450,0x9a23768890a48509aa2097852a1898517361440352,0x8a93412a8934907a829015a2786a98055234640137,0x69a7518089a985a3a81550946a7898037242013645,0x987613a8962aa875a09492140a6898521723340576],
  [0x19048a60a9458819a4a3139817a298756254027631,0x3974a890a8124a6389a369480a598655421177063,0x89734a270a26986a9a68972814a798163540210537,0x48397a09a013884a1496a89205a298612720175364,0x6780a9398a031938aa65796820a198142515374620,0x297586a960a53857a48a879912a498144130276205,0x578409a6897a1a980a92283162a198364015045372,0x5798a1029846a8a196a873a9604398420732175046,0x8a246395082a7990a928a49815a298103413765702,0x48501a929850a8a4952aa924860798376170146235,0x503a869867029984aa97879530a198123421045637,0x493a1083790a88a2a498829074a598256157134260,0x78943a125a8399a4a817981327a698250653624107,0x697180a56974a8a89712a89653a698321453702046,0xa1093282809a89419a7a83315a0898753462165740,0x169a4588902a89a6a97583654a1898375102427306,0xa134267988719a978921a68853aa94032052547361,0xa97613890267858a38a4a699810098241546072753,0x9267501a8a814819a92a289672a398375346146502,0x715a2982a6859980a13a984247a198434062750631,0x138a7290963a898a1a467810593098642747516230,0x3178506a92a18a7988a9930672849a265445102317,0x5186370a98a90a38415995a812a398426157064273,0x789520a986a58a92a73497714a6898144263523017,0x9a70318869a7387aa95984543a2898544206725103,0x28a470989a21948aa6275983694a58315767410532,0x59a6428869a0a894913137851a6898371520420356,0x25a9148a897894a294584a136a0898761360072534,0x6a9528918a0891aa97821706a3898736473514250,0x90a42188920a18a2a96890735a4898567450316132,0xa149768869389a4491aa82140a5898032715356274,0x24a9768a894896a97a2841527a5898515073160432],
  [0x73a940898a6879aa813975102a7898262150453647,0x5a9270889a27895891aa63524a6898311472604375,0x918537a8a54937a94a3a8679102898646712054103,0x6a9581498275a048a93281a609a698274353742106,0x3086a298960a5a294a84983415a798517260275314,0x189756a38692a973a81aa41908a389324565027401,0x7308462a985a9389a060aa93819478142567246103,0x639a728094a789a87678a85103a498053114562207,0x25983071aa71988a39980a6475a498453164601527,0xa9216481985a98a36873a2490a1898754025236071,0x976a289a71582a8583a983029a498543640165372,0x587a0196178a9a0939808a9643a798422356350147,0x78540a9948a01a792819a83065a798633216742510,0x890573a8a940a7948269a2637a1898643560401257,0x69a527898a3847a3a92896201a5898131045347602,0xa82754929a4058a98211895363aa98106307642175,0x7853420a98a934a98290a10876a598162403643175,0x2a94835894125a689a0a498602a798670156734312,0x54891a7927a0818a59a9840061a298206372736451,0x986a358954a6a3985079a8312a698722164574013,0x489367a7085a99a786a9248214a098251656371034,0x3024a98a690488941985aa6382a698615737213054,0x5481a2967a839895aa78993067a198062014324567,0xa45072189a9805980478a13a49a798372216160534,0x87401a98a754293a299a1869879028320165453167,0x7816340a908a598a47a3692879a198512664054137,0x36a5198a920783a89498138463aa98076452470153,0x9560142a8827591a0825aa996388a9741032037465,0x28976a1965a185a928a2913804a798300471646235,0x8712569a8163a952689a59a48a089374213017645,0x987123a6a38272a9618a998450a798561073404652,0x58a369164981a089a901a83320a798422731675540],
  [0x613a8595831a989a4a96829051a398724021054763,0x385974a9a8570794a7a1889303a298261463541207,0x5863a2938a409a982345997814a698741265720013,0x689453aa89349a8047952a067a2898705621137564,0x6923a58987a58a90a89774526a1898102356160437,0x8064a590a8512991a982a03839a498716325167204,0x57a9628697138a98781a539806a598410253207416,0x298764a38a15989a6a56937281a098530471425036,0x53942a847a09889a2a08983514a698076371352604,0x692a43841a7989a2887a487904958a750531622614,0x9a218768297a683a9840a9a659081435407735162,0x975a4685a901488a265880a769a398203074314256,0x185a6797a803918a994249a851a498036232167054,0xa6839589173a9832a9547a864a098745240271563,0x51927a897a1688a5a948810759a398603207426315,0x248a1791875a98a9a934294870a698530620651437,0x98a2175648902a08a9a621a8359968307154754632,0x89541a352a719849aa83914825a098723016056374,0x5973a186a914819a8812a852609958420703743561,0x75a18928403a9983a903a82174a098042646125573,0xa096478a8790918385639aa31a2898216540747253,0x58a6304918a93905a75a981820a798276112364450,0x3a0461789a98681966508a9a73489a205472314056,0x9a72058589a3873aa97986640a1898630152463147,0x8a356098629a9a146a2987476a1898477132530056,0x92a1478a4986685a8919a023285a98032710471635,0x9a0317886a09638aa35894941a2898261350725764,0x6709328839a98a13a8591057684a98145072026473,0x90a612885a0869a9a76083907a4898537214236410,0x59a103889a4a586945a825970a1898742010463375,0x6a91538978a27193a8a955847a6984025463132017,0x2a941389783a9381686723a95a0898672541007543],
  [0x39a1278874a9809aa95018135a6983046527732041,0x39a50289a827589a86a414916a3898416517370402,0x839176aa954a9821849756a03a2898407313527406,0x3974a288a9379817aa1368953a4898162045067153,0xa1295082849a9867a81955a16a2898675301047342,0xa659028980a598248a04a7913a6898433710456712,0x398406a8a19495a83a0419372a5898210667153274,0x897a5308a930903aa6184194687a98644562057123,0x98a2417869a57a8639a900564a7898350132457126,0x3a962588936a9a871a2862791a4898072541347306,0xa5947081859a96818a3a59516a4898234070173625,0xa4397689481a98058a3a21957a0898056214526347,0xa925468789a5978481aa13907a2898011363426705,0x67a9418895a7918aa10840936a2898053427721056,0x1974a688729a8a94a73908567a2898326120405317,0x9a62378805aa8495190948a41a6898047231537026,0x3a9215889a29128a834a05963a7898046145707213,0x9a76538894a0748aa92879071a6898246513530247,0x96a27589386aa810897139a46a1898045172437026,0x792a048869a4a896a8193413582a98153027571604,0x69a574889a58a73359a978031a6898100436462527,0x19a3578a895815a97a4869640a1898646240317235,0x982014a86a35a90a491968675a2898654207334571,0x586931a98a0a9028394a76743a6898046725112053,0x783096aa68997a58932a4854397a8a124530652017,0x9a06328870a9851a98536a19384a98172167640503,0x893075a941a67834aa81099826a098213275536410,0x32a91784a109898a3896627a801598547272015463,0x7a69128932a088529a78978056a398546107351642,0x18062a9a183269980a93598a04a798547623457120,0x681a0958a7059a930945832876aa98742321375640,0x28a714908179a92a17815a9823a698054657326401],
  [0x98a4071861940a03aa95890874a198365412735620,0x498201a8a20469a29538958762aa98731765401032,0x72a9648683a198a9593a468470a398150242607153,0x7a835291894a69128a39708a64a198603565024371,0xa1843692a981938485a092a75a2987507361465402,0x9a37189871a8a950a7830946a2898253476612540,0x19a0548859aa2987803953a26a1898370246741325,0xa94703894a8085977a12a9165a4898621330046527,0x3976a0838a928a9492a578303a6898456117072453,0xa698534839a29381a804a1906a4698120427576153,0x59a714889a2a987348110a065879a8031632205467,0x7a89423839a6598aa9357610185a98061732470245,0xa9521489842581aa98340a79786a98733154066512,0x43a921889a7a9808094256303a6898656235771420,0x69a5718982a8a4579a0822196a3898400571635472,0x91a574885a09a83583a922917a6898202134546017,0x698540a908a83a4a09291512386a98212371046375,0x98a7042786aa9628935a1249087a98633421510567,0x589364a8a9292a3a815066971a0898011437524576,0x382a6098a0679a294139843825aa98715453476012,0x48a6279872a39a95792485a8193098136032570614,0x6a291788a596829a924a3783285a98044137605612,0x987601a416a98a021a4958953a7898547023563401,0x980456a978a1428aa63926937a4898216007523154,0x19a4578a89659a83841622914a0898300762531764,0x92a315881a08197aa91968562a3898643762500471,0x946a528891a0a4879189a0474a3898733520076154,0x59a201889a759a843a8135962a5898633642017405,0xa7904688925980a7a4a804917a3898154172636520,0x9a7234881a2698589aa912763a0898050364214567,0x95140689a8328a35a78947940a1898720526316734,0x873a20997a48a9610a8052193a7898542103635467],
  [0x9a431088462289609a9218a75a4898565311374072,0x4a93218890293865a484a1960a3898655762402173,0x395a17889a07a8189a9524036a5898202460431735,0xa3941088496a89742a9825a73a4898622571560314,0x9a23418846a98165a4a908927a5898070532561734,0x9a754688a961280a986341972a5898233076205174,0xa519438984a238908944aa36511898701627023564,0xa942018a894583941809a1a62a7898652767450331,0x873940aa869394a5894a77032a1898250413651267,0xa964728982382a42a958a1940a6898131407635072,0x96a3248847a98a04892a75913a5898575307102664,0x9a461889a7870a9480a21956a4898724351623750,0x967a43887a2489aa985903606a7898210347512546,0x297a568a98458a1896a93341580a98140754231276,0xa843509938a18906a179a7625a3898715447200623,0x69a4218983aa8638323959a04a6898755012764103,0x59a7028809a28a6a90935286784a98433265175410,0x785019a80a619789a5a9232687a098642515314720,0xa15842906a8139a98783990260aa98764231575340,0x81047a931a86498a91a299338795a8520746452163,0x261a07498908a2819aa0968416a398561347327250,0x97a2318a936408384a8295a987a698542610504723,0x9630547a878a1a8934982a7469a598263501710264,0x8715602a9a9144a8998a068035a698356212143470,0x3a762980912a8a98289744a853a698105735120476,0x9a8317813a59a824593a28059a698247606743125,0x589104a09a816981aa25870359a398674273016425,0x46923a83a9018a4898a5096857a498172605712364,0x94a8310489056a28a9a3287749a298761716055342,0x1a897338921aa6899a0087205a498567421476530,0x58a16394826a9a35998669a802a498027104257316,0x53492a898240aa8693a7a850395298106707463152],
  [0x69a328965a3880aa876928165a498712454301276,0x2804a19a837698a25939591384a298760512647503,0x49605180a769880a2a89591186a398721364204375,0x45910a8a0913848a98a0491862a798677513320564,0x8263a49894765aa912a9083803a798150647501263,0x15a4698976a2886a909a7828715598235441003267,0x38905a6498a01a395839a08421a698742517614530,0x2930a583a7598856aa91981830a498741647206235,0x6819a5759803a059a8a9a781412698431762432075,0x6a8104985603a9a89294769a81a698277352041536,0x631a9589a3248186a982a68950a398740143152706,0x60a873985a319918a963a86549a298452053074216,0x17a26088a0259a903985823917aa98546361324570,0x783a5499481a326a9a08982773a598160247620135,0x934a72859a246880a85a698921a598160627047315,0x6a4817929a358a981625980443aa98520746702513,0x418926a28639a894a96aa16083a598305737014526,0x18265a93a82599a09478a81932a698370464713052,0x19a075839a76818a698584a469a098342040571236,0x893a69381a6a974a81905267a38981704523124506,0x2196a9a830894a1a09785223a48986734610671502,0x89a569a86146280a8349270593a89a412735701426,0x986a72a19489a40a86153235918a98312765300764,0x980a2a982790185850a74346a198a9647307263251,0x891a4a37899807a793872635a198a0236416124057,0x984a6a2951968784a5a70302849a98317460335712,0xa164989a3619a79843a80502819a48703026455721,0x6a93589a462818a4980786a49a398273135710624,0x384a62989714a26a9a95388105a698170214205736,0x69827a5289a549a18a46678059a298401307325416,0x12986a529a608897aa85041659a398375464735120,0x89a719758489a32a1046830795a8a9205634460217],
  [0xa8095893a2a103897447a026918a98671145432560,0x879a09810a8a64a906926375a18987654457231320,0x829a7a98429a86042691a403558a98610703375214,0x90a81a416898168a65a2944387909a536734205021,0x8592a983a0a9175a81937664a58928407216044235,0x9a281980a5a14618a73990748293a8605372304651,0x8a910a859619289a1382610487a9a5342206355731,0x1894a8a9089a03a91557567281a984502637463021,0x9a8058a60829a49a26377351928a98346751075642,0x4839a89a67a906892a54754081a938071343267625,0x894a19a8125784a098639526a7980a032642143507,0x298a459760a8928a12163a25978398305416473052,0x9a8378a56980a1a139054270948a98246713562310,0xa9872896a79a43354836a110958a98460150276423,0x98a219854a8a32a236749007859698365727106314,0x982a18a10a3969a658321403978a98465342074561,0x98a2486a09a51a9250168207938a98076153647342,0x82a939a784583a926a31904285a987514260775613,0x9a0688a469a8647a5082977180939a514015362327,0x73195a8906a488a690a2982731a698402534730516,0x61954a8395a28a298849a85771a698237104603215,0x69a4358974a186a1808a891927a698202353470651,0x69423a8907a48a468891a87945a698702317650314]]
private def P_P7_7 : Groups := [[0x603589a1274147950a832723845a9605a82619a3964810271435]]
private def P_A1 : Groups := [[0x8a1940638953a483297aa081298705192a7265160352671034,0xa89a8591903a86a1051365a849762981343776220461254370]]
private def P_A2 : Groups := [[0x89aa973540a89189529a108675a386071327214217560346,0x7569a39a87805a9619439a058a8721548623614142657320,0x9a90a818a925a7869421a35934818257253460415672307,0x98a8a9a8091945a746a23618455910821075246421350367,0x8a0549a09812950a38a949a6288217557413326351627040,0xaa80199a68012a98675a1839654980332745624614073752]]
private def P_A3 : Groups := [[0x8a9a988195a59a81a31479802406473167621304673250,0x69a089a163a89a9728824165a107968502747204561335,0x9a698aa832996a101a8958426357638421472173657405,0xa899a8a81024129a859749a76030845423362436650711,0xa9886aa9586163a938a754591790841512405340123762,0xa689a2a23799a1863982101a9885743146501572343067,0x98a8a919aa06989a835857412345074217031346025726,0x89aa89a98364a08926391a474875615543123672456170,0x9a8a8992a71a42a9830846930831551077464153702652,0x8a9a9189aa912837a40965848245763056236054270311,0xa39a9a62867189a8951893a64187517504426142375030,0xa294a074829a80083199a856819a563620170274351764,0xa8042a598a6709809a2982414a59816135646132573407,0x19a8a9a9890a86198055a4238173267645016572143307,0x92aa89a94891a598a76178024231867415031743602256,0x98a6a39a8a85318a329247969187450576202613054731]]
private def P_A4 : Groups := [[0xa587a902a983a5719768283906a98451007425326143,0x59a8a99a88a13679864a298517420526167201035437,0xaa989a68328539839a4a984214267707637140265051,0xa8989aa85916a83a9010952483762464060753524173,0x9a88a909a859635aa287431296786106737146042513,0xa8989aa94a987097128356a183417645327613475002,0xa988a998aa19259a1870275680642363067453520174,0xa98a599568aa8915803a619834467202110437623574,0x5a9a804899475aa98718620507a98232427015163643,0x98a9a5a89a850280a936702191248064703742416553,0x98a98912a91a852a874a759803652676376051324410,0x91a8a9a9876a989a4853467181523547074205613063,0xa8989aa98974a384327a985003761265432651560471,0x8a9a98a816591a8953007a6498652264305416327017,0xa8989a9a88a360a29455987613702142135102647463,0xa89a9879a9a871847a26923708546600570356432114,0x4a89984a7a42101a5988593a69802217610356267543,0x8a9a8679a4a0988954330a6198672352003725146417,0xa9298aa8989aa9845730218745032107437052411366,0xa9898a8a9a89905247a6014286516477004156527133,0xa8989aa9859a9a842637018462037251674611203745,0x9a882aa2991283a740a8965908147453035021467652,0x89a8a99a2a98815043a2179207807431534257041636,0x8a998aa98a9384a71985471205651064270562134703,0xaa988a4980a124859a93626398473672050641370251,0xaa988a9985a769421a09860385432253062074531167,0xaa988a99813a64357a19861980345206474031152672,0xaa893981049a8a21698342a985101705301374465267,0xa98aa9889a02018a9253679861576044370521613354,0xaa89a98a8935497a3968718360421720623154640715,0xaa78a959a081a9827876190293852547673540021364,0xa8853a9a891319a240a8919628567026017653024743],
  [0xa899a879aa89978150a6718150234532775022416436,0x8a9a9882a98a35960a13470978254360553270127641,0x9a8a9498a53287a3278659a948746257162417035610,0x8a9a9889aa9894a65473166820721124364032177550,0x89aa899a7a98859a3783406321432615676403210257,0x8a9a9889aa078972435a069658701432507625163143,0xa899a889aa698a206367259581200343763124517504,0xa988a997aa989a260856736283473101265402753146,0xa988a921095aa69829a8348307672163546753015420,0xa899a831aa64a8902861959584703123606724155037,0xa9898aa498909a826031a48073577203101547423656,0xa8989aa3698aa9869413058471517264331504572076,0xaa9898aa9805817591a9807362462264321637704451,0xa8a28a9a902898a41475900598617143514360673527,0x994aa9838a599a287138a48761226617524653730104,0xa98aa8989a67a8391926500423841045225476163071,0xa8a9a988697a4938790a631820532411443120567075,0x99a198aa289458a469a3188147020367546735027150]]
private def P_A5 : Groups := [[0x98a893a89a3519a25905a881467023216547607431,0xaa894988a3979815aa986460241363326450175170,0x69a8a99a8a98908167a54387201442504372136657,0x91a9a88a9a899a5818305650124046320654164727,0x89aa899a869aa75238615098034121514326707456,0xa98aa8989a45a14939863235218776365147022450,0x89a9a8a97a96848203961a75785022305462715436,0x88a90a1928194056a319867aa94872152604376035,0xa5989a8919a180a9418627a5468230673145320724,0x9a889aa59a8590a836971287401036241370162754,0xa8a9a9881a5367914a908198462775162430457130,0x98a5a99a8a939a8312831086254665125346701702,0x8a9a98a8189a79a069571383427065123674250054,0xa8902a896a98987a2a983746071065506714332254,0xa9898aa09896893a0a756231845774251437062013,0xaa988a9a9534819059a28627840167214700367532,0xa8989aa9432aa98962868420457103374250160517,0xa988a998aa989a1064125382460251362540617473,0xaa98a89a6984982563946a87321570417633205701,0xa988a998aa918a1679048671350523610375042247,0xa299a889aa89467358a46291386017461730625540,0x9a8a893158a9065149805aa9801273053147626704,0xa899a889a0758a9a09416323871530601735712642,0x46a8a9987a98a8963423a912058563237065710441,0xaa89a98a98079753a8639058021426431655602714,0x98aa988a998aa54325982307264365367204651017,0xaa898a975908981a2a986364521763726015423405,0x9a988a98907a3a41524867a7982362436012155704,0x9a9802a8a29569a83a391856801473361755406724,0xa8993aa9898a8a4971085232164367531446201750,0x89aa89a03291849a198a7236108372043112765546,0xaa898a9a692829816916a308475075615734350214],
  [0xaa9898a049a1482399a85087306054026173167452,0x89a8a99a8a61239865a72495860523765143020417,0xaa988a9a298438146964a019803527410275366375,0xa9896a793a28a2860083925a986153315404627071,0x8a990a9a8896a60517a89343285374643152476012,0xa8a99a8a6980697238a09670841657634017531254,0xa0a9a988a2a8996850956681732410210653745734,0xa988a99548a63694268aa980116133634015227075,0x59a9a8a892818a953a079568436102304716076325,0x8a9a9889aa9298a761040328712014063424317556,0xa9881aa899a2892a19877032155670421370660453,0x89a9a68a9a782a9841629068131557123774064250,0x8a980a9a8a948a9543769648275115326051674023,0x98a9a28a9a989a8846015326462557612030457713,0xa989a286a8199485a473a598013725456270314306,0x98a9a84a9a919a8081658325031234104532476607,0xa16a988a909aa98931858645210460742556203173,0xa895a6a9889aa98921472836547052475631720143,0x8a99a824aa930899a3878345027465074662351701,0x98a9a8a96a898a4213549840373712203417052165,0x9a498aa98a898a2351069801203735632170552647,0x9a798aa299a8a89804653857213134052473260516,0xa89a9894a98589aa64027812437576013427653610,0x9a8a6995a8478a972814a958014062723045267135,0x9a889a910a8917681a07a928343512135274364075,0x69aa899a88a3896a98320274561247015743126350,0x9a8a89a139868a94716a9823122475725143006574,0x89a9a3894a899a87a5408401625617514602475332,0x8a998aa98a978a4986013245026253140523760471,0x89aa89a989a55a2987618715036247457160520634,0x98a8a9a989a19862a4538207570124256137507463,0x98a8a9a989a09816a3258156427163560374012275],
  [0x8a998aa98a968a4987213016572530104526037613,0x8a998aa909a886947a628541600135214650174237,0xa89a98a2689a894917a40582150250710452343167,0x8a9a3890a8978a9a09836247145465632170246150,0x89aa89a9898390a13a458452737640125047635612,0xa9898a8a998164aa98103015765362657003127435,0x98a9a0a899a88a9872540142363261470535124607,0x8a998aa959a88a9872646531206107573260114453,0x8a9a9829aa905a8985148732556126562070134473,0x8a9a8697a8728a943950a951822513402157364307,0x9a891a469a898a19a3878325607452456230710743,0x89aa89a089a589a983240731452716014637524376,0x8a9a98a8689a9a6980714642143350176523041725,0x96aa89a989a038a988315752401473152437006672,0x8a998aa98a926a3988745016357260143265203714,0xa8989a9a2a98273a89826516441507521730467305,0x98a8a9a989a7a80985236276170134257160403425,0x9a97a989a87895a067a88516036342310476522514,0xa8a9a9883998a24a96837135616215271346504270,0xa98a8a9a988a590968451045703416614377053622,0xa9a8a898a99473038127a984320641062731457065,0xaa958a9698a93879a8638472012564672010435471,0x98a1a8998a80a96a96182317074224672133054675,0xa98aa988a9a7354982631987654172576011423450,0xa9a4a899a89a358618958320710612526740321604,0xaa988a998a8a901974821437051667207534136245,0xaaa8921a89395688a2919584210073164720564357,0xa99a8985a4a79688a1937280156502571230647364,0xa88a99264789a011a798a698547053463217056102,0xa9a98981a52087485a49a978632302276155076341,0x9aa98081459a3818193aa982436027106545270327,0xa88a98a90201a93a90859865740316045276354132],
  [0xaa8998a2a9a9814832950576841425347605672013,0xaa898a9a89693a8908172547301622074535271064,0xa8a9a9889aa0962985242318755670537022174663,0xaa988a92a9a9847846109518247305643522100376,0xa9a8a98a89816a9198402341635275013762435472,0xaa899a8a899a137842951086207604176430522371,0xa8a9a98980869371340aa938467125175343200561,0xa89a8a99a81947381642a098407506105727642331,0xa89a8a9a989a387179508216524163756402150347,0xa8a998a9838a907a34984615217156271046354032,0x9a94a3898a8592a58647a938066125620745317013,0xa9a8a899a4a9875852900835422613654171032476,0x9a986a14388a9429813aa987462670637145170225,0x91a9a8a8998a538a7297628153067231646407532,0xa987a988a9985a267105a987436601527436410732,0xa9a8a298a497285a85910984372706274560341360,0xa8a9a989a58690448716a928123507605342701632,0xa89aa899a881934a91876250324520132066577543,0xa89aa899a88962561370a398414617164732300552,0xa89a9a8a898a097938625140615415264031543772,0xa98aa988a9a9817986704520356412750344326017,0x98a990aa9898a408a6734158653271351624672104,0xa98aa988a998432a98657510467571537404610226,0xa9a889aa898a495928670517363002720145633427,0xa8a9a98a9885a94726409805327127752400366315,0xa8a9a98a988143525a949865340620436520237117,0x88a998a9a48a29737054a698001531741536320726,0xa9a88a99a8a4893932165803725245510377612460,0xa8a9a9889a89a64903762168572312321707560543,0xa89a5a89a680679984132a98156227625140374370,0xa9a88a989a9a083109578250407116104322537567,0xaa899a8a89a8914053942875460261612755470330],
  [0xa9a8a9558289a3a098750908276631563213104774,0xaa89a9881a89a59402416982173025143763062507,0x9a8a99803aa94813087542a9812132372646057510,0xa99a8985a1a39788a3974786052563530744210612,0xa9a8983a90743a898254a983731506310477562261,0xaa8a99a821a0978853923948566370364750241510,0xa98a928a739a18681945a901816572147020364523,0xa9983987a41a87281a95a935807261716343456502]]
private def P_P9_9 : Groups := [[0x31670a2954869480752a1087493a528aa9a9898251633740,0x127a3598460348976025a905816a74a839a8a98105746273,0x54a362891072987136a4085a9037169a89a8928256104375,0x3084956a1276197820a54a13482795a88aa0998674325106,0x5739a42801662a9780134984153a028398a996a056412307,0x573a680249168903a4127a820913458aa982863451632740,0x17486923a54a65128739893a6750296a89a898314726350,0x6019a85347274a8591203941328a6590a9389a8025736141,0x51984027a6378a2934601a93680254a92a96898452367071,0x30981a526472a968147508593a716496899a2a8275601345,0x24a08957361198750a6348a9730526a08a89918507314264,0x59814a362728a9756341a36078914a88a9a985713064250]]
private def P_B9_1 : Groups := [[0x98a518a395a9538a827991796844a28461237431623500,0x8a05989a129a5789a846872a2a14959076847630425013,0x8943a986a38a3199a76187a258794a9218622017564350,0x89a89a618a594a9812903a479680346038755642372061,0x8a9897a1a9827a93788692916a5026a184536124400573,0x9a88978917a98a14a782a9036498202513564530621047,0xa988a989a64a9268964aa5178352530827103706215134,0xa8987a8a90289a159a8533a74902365286140725346107,0x92aa9698a30a896490784a7a1826498055317601235742,0xa87a81929a864568a8975049a209408236310315572467,0xa89981a58759a9a63482a0189369851670746472320531,0x8a9a9890aa975098041852393722876351463670150241,0x98a2948a98964289a27a561403a3767381056742301105]]
private def P_B9_2 : Groups := [[0x9a8a918963a8a925a4099840a1415638202475631607,0xa89a9889a5296a3a9360897504a82470626130747251,0x94a8a99a3089a531a8095182a6492685361052734417,0x86aa988a9769a3808a5464997a380101552173604632,0x98aa984a78a239891249062a67070181601347546325,0x91089aa89a9758a906484765a1810364726730541502,0x8a99a8a903898a0281a696579131a853706421345720,0xa9898a8a059927a8a35a807793964180276043561142,0x89a89a9a1788a06a937a794549410821515360432267,0x9a8a19a8998a74a821916a5020972804670264351534,0x89aa898a99a806897a5a600123785372146750231416,0x8a9a989a88a963937a8510a321877410460137542526,0x98a9a898a8a769a915a6214938462543012573460701,0x98a9a889a8a790a957a0133798054322153647205461,0x98a8098968a190a9239548a178310a42532401675762,0x8a9a8498a8a496a9862a409215080373514736052714,0x86989aa98a9086983787a1952a746153054103765223,0x9a889a8a9a896398129a300854766517413457260243,0xa899a8a868953aa7148a659213908532763047152406,0x9a88aa8297a85169180945a872a31905417564023376,0xa9a8a85918a952932a9810675a041834702716635472,0x8a989a86386279983a7a3458a9021204672061431554,0xa9a8a98508904aa9048a123295672867162503731154,0x992a8a07994a87a79382a09314088566535274406112,0x8a98a4a9889aa9843932708261523051624365017047,0x98aa989a1a5998a73890663581256720454720316314,0x89aa898a69588a94197a281313727564031724652306,0x8a9a9898aa128a9179a2658074337104527534613206,0x89a9a88a9894a9083954086720117236543012571465,0x89aa29a829a889a51a93446581024306757241063617,0x8a496889aa89a98268412905a3074153703574172062,0x98aa988a983589a74a76291602784153065730241603],
  [0x98a8a9823a9889a57a91283646060175456311230472,0x8a99a889a896a9284975086254331501710234725647,0x98aa988a993298a14a94780175067523623164715204,0x8a998a9a6a989a570865209782431541373604520176,0x9a88a8910aa049a86909815a67952281352473164750,0x8a99aa8790a986498a2640891514a687342755162330,0xa8989a9a89260a915889376a25048254305421367017,0xa099a88aa9734a9860829695107a6834516540231724,0x98189a9aa8913890a2a6398203082744573562147065,0xa988a2a989a63a9584891672a3518350763025147246,0xa898919aa946898a7089133a60358527454720361021,0x98a890978a67989a03a9454a17188542615064731230,0x9a949a8a98029a456862a91374128035716573270146,0xa9a09a8a8397a8925280958617275164321635714040,0xa899a898a8a961960a437a3521938267052716043475,0xa8989a89a984a7a860045a2169011387361043275256,0x8a998089a98a51a178497a9048157323660715234250,0x98a9a88a9a94268192a57a9312158743072563140603,0x89aa989a75a934889236a2a219187831037651204645,0x9a98894a1a82099684a17a9207428733502536714610,0x98a8a9a8989a17a98364935086452547030417523276,0x8a9a9889a8946aa92849108475363057103516240276,0x89a9a88a9a948289a679256138340561024061573714,0x89a8a9a9889a179a8707349216851023620576413435,0xa989a8a869398a6085793a292473a816505142314706,0x9a889aa85948a907903a821349a60786507216423157,0x8a989aa80939148a20975aa805971687671035642243,0x89a98a8a5199a285a74a852793967048020437512631,0x89a89aa90868639a21a790508a974817551744032263,0xa988a989a8943aa952a5268641402850365034216177,0xa9898a8a989a07a94090a38362656141235641270715,0x89a8a99a88a9419a24a3806187621360543170624755],
  [0x89aa898a39a74882a59a519368603124762401375016,0x8a9a9857089a8a901a90851624232567427401534613,0xa894a897aa938a297953181483501656202476175430,0xa84a9889aa9893a7a986315240663570125016437452,0xa899a88941a89a21a807390583265047612630345147,0xa899a889a95a815798105a3804127664227435030671,0xa89a938a12a89a60a905142985651834753726427013,0x69aa841a9865427958a9216804153273075012566334,0xa980a924a98580289350a96482353776110544627301,0x98a1a5a988699549a832872667101743025643740152,0x8a9a989a846398a01a850913a7853422607641352607,0xa899a879a85798a10a275094856a9034613760524312,0x8a9a9808a976a820398459a5701a7841260572431623,0x9848a9a8a96298a40a25839594018276307564123741,0xa9270188a396a816996839a705a48312531274504726,0xaa6998a3894986a08a06913278141553704623247150,0x18a9a98a95878914aa92405286154303643267157601,0x889aa28a169a9481894070395a482536725401531736]]
private def P_P9_10 : Groups := [[0x5687931420a3198076a2498142a7509889982350014671,0x2698a31740557a9864031a984732108aa9824162703567,0x75864231a912a5784963a93258406989aa84307635102,0x679a2584103283a051947a90835614a99a884370712635]]
private def P_B10_1 : Groups := [[0x89aa800a9a87068a924a937861246123765407231405,0x98aa984a78a239891249062a67070181601347546325,0x91089aa89a9758a906484765a1810364726730541502,0xa8949a9a89a289016987046705438671506522174331,0xa8a9691a895389a72a92185473801354625160341076,0x9a8a3909aa8381589170932740685162475132456370,0x98aa988a69828a629985311472633104534675601207,0x8a9a9857089a8a901a90851624232567427401534613,0xa894a897aa938a297953181483501656202476175430,0x69aa841a9865427958a9216804153273075012566334,0xa980a924a98580289350a96482353776110544627301,0x98a1a5a988699549a832872667101743025643740152,0xa9270188a396a816996839a705a48312531274504726,0x18a9a98a95878914aa92405286154303643267157601]]
private def P_B10_2 : Groups := [[0x81aa599a8a95980987318543127074604517025326,0x8a951aa98143985364a92568432621357264771050,0xa9028a8599638a28a9269317078701726513604354,0xa9848a9379648a9a81569873710641617423004552,0x8012899484a6592a5789aa16561403523410336727,0x9a806342aa46894259982815637710270351406213,0x89aa899a0a96987893511627080143217450637253,0xaa982a9a858a924a95834158760470146037253612,0xaa899a3a8989735a96285708171046213045614723,0xaaa988a079a89139a8412861627250641255374603,0xa9832a0a9983a56a89980253047517021346756214,0x8a9a9893a987970829864131475305473560721426,0xa9098a6798439a89a8876150601734132456302175,0x98a8a9a98935963839872065154604307164253217,0x98aa731a98969089a8852104771462572316004635,0x98a8a9a98975956879846064213423612527043501,0xa9876a3028a99808a9961382543651507213046724,0x8a997aa52a989805a9204873162543357145276016,0xa899a859a865a74897980243074361027531641062,0xa899a859aa30815968932105780324532071461467,0x98aa981a3819a02897945187676504362451072603,0x8a9a9892491a875a79834058645213703654317026,0x89aa599849209a8985824636747213756243110570,0x98aa970699a8824a39824683241510240705613775,0x89a945a899a8802a90812736447163704321056275,0xa899487a589a9702a8427983625431021376514650,0x91820579263a8294611a3376a87504305267113405,0x1a9a9894aa32914983876425281607543706312650,0xa399a857a984896813982217321605160534723470,0x89aa899438a2905820918261136547603774512063,0x18aa058a9892a98941847356574203637071451662,0xa699a812a896984a35957841513720405761237462],
  [0x8a995aa98a91a98867081067132672364217454305,0x8a996aa84982a08a39191232387507407235061465,0x3a996aa98a829a8895046138462375204157062371,0x8a9a985309a68a59062890321a3854610543227471,0x9a389aa89a9887a954680514676240265103774312,0x9aa899a8a87939a80583767402132536417240651,0x9a875aa89a908a9906582781745461427560153032,0x9a839aa61a89a98984268456137027237415643050,0x8a9a9891a986947852508135671034732451406276,0x98a8a9a98912841965873237026540740362551476,0x98aa977699869188a5028143351240250731624367,0x3a8a0394a829a82834959816760517401567232403,0x89a4a9285a829a9768928643064501240573716510,0xa0a996aa98832a9857938071347125512044763016,0xa9a2a89894a6889603975087613751615744312002,0xa9a839a869a8589257953687104314514307260672,0x1a899a882aa9789472920381513064427355601736,0xa09a9a8985869a8432980752025116620744351673,0xaa987a9914a81a8905945384723602237561046257,0x98a8a9a98926910863318647172045573236441052,0xaa593a8896871894a9482520045173715200264633,0xaa893a8a898a970a53498251074561752164036032,0x198a8a9a899a20589a700361686472324056574113,0xa9a8a099a889416a39081432518372520163706745,0xa9a8a89a8989067a98132707514062064231547315,0xaa895a88a9a8950924137491238326327501066417,0xa9a810a89691489a37a45904528073134527652601,0x997a892a899a898165874053625403543610127627,0x9a8949a527a148a94597a036887206462032157134,0xaa988a598695081998314041672273130464756025,0x7896a7993a6802a88a513906470215260541372374,0xaa982a998385046a98218615562074246171357340],
  [0xa794a899a2978a0198627810205436145373526506,0x9a7a9896aa39a8573928480232146376154200571,0xa629a909a8a87a8932916487620531326054177510,0xa8a997aa98982a9513824706472631135402730654,0xaa899a89728958a726915781054143762305460123,0xa89a9a0a89a1489076910746832152642733021546,0xa9a8a89893a6089615957180603274043126532741,0xa98a99a7818a95293708267a464283436512705013,0xa9a89a9856a912889343a587135470345261062701]]
private def P_P9_11 : Groups := [[0x10793a824655a8643790267a914283a8912355634076]]
private def P_B11_1 : Groups := [[0x8a951aa98143985364a92568432621357264771050,0x8012899484a6592a5789aa16561403523410336727,0x9a806342aa46894259982815637710270351406213,0x91820579263a8294611a3376a87504305267113405,0x7896a7993a6802a88a513906470215260541372374]]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_C1 : Checked S_C0 (steps 1 7 0 1 false S_C1) := by
  apply all_pages (Z := J_C1)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_C2 : Checked S_C1 (steps 2 7 0 1 false S_C2) := by
  apply all_pages (Z := J_C2)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_C3 : Checked S_C2 (steps 3 7 0 1 false S_C3) := by
  apply all_pages (Z := J_C3)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_C4 : Checked S_C3 (steps 4 7 0 1 false S_C4) := by
  apply all_pages (Z := J_C4)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_C5 : Checked S_C4 (steps 5 7 0 2 false S_C5) := by
  apply all_pages (Z := J_C5)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_C6 : Checked S_C5 (steps 6 7 0 2 false S_C6) := by
  apply all_pages (Z := J_C6)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_C7 : Checked S_C6 (steps 7 7 0 2 false S_C7) := by
  apply all_pages (Z := J_C7)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_C8 : Checked S_C7 (steps 8 7 0 2 false S_C8) := by
  apply all_pages (Z := J_C8)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_C9 : Checked S_C8 (steps 9 7 0 4 false S_C9) := by
  apply all_pages (Z := J_C9)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_C10 : Checked S_C9 (steps 10 7 0 4 false S_C10) := by
  apply all_pages (Z := J_C10)
  iterate 2
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_C11 : Checked S_C10 (steps 11 7 0 4 false S_C11) := by
  apply all_pages (Z := J_C11)
  iterate 13
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P7_1 : Checked S_P7_0 (steps 0 3968 3968 0 false S_P7_1) := by
  apply all_pages (Z := J_P7_1)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P7_2 : Checked S_P7_1 (steps 1 3968 3968 0 false S_P7_2) := by
  apply all_pages (Z := J_P7_2)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P7_3 : Checked S_P7_2 (steps 2 3968 3968 0 false S_P7_3) := by
  apply all_pages (Z := J_P7_3)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P7_4 : Checked S_P7_3 (steps 3 3968 3968 0 false S_P7_4) := by
  apply all_pages (Z := J_P7_4)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P7_5 : Checked S_P7_4 (steps 4 3968 3968 0 false S_P7_5) := by
  apply all_pages (Z := J_P7_5)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P7_6 : Checked S_P7_5 (steps 5 3968 3968 0 false S_P7_6) := by
  apply all_pages (Z := J_P7_6)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P7_7 : Checked S_P7_6 (steps 6 3968 3968 0 false S_P7_7) := by
  apply all_pages (Z := J_P7_7)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P9_1 : Checked S_P9_0 (steps 0 3584 3584 0 false S_P9_1) := by
  apply all_pages (Z := J_P9_1)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P9_2 : Checked S_P9_1 (steps 1 3584 3584 0 false S_P9_2) := by
  apply all_pages (Z := J_P9_2)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P9_3 : Checked S_P9_2 (steps 2 3584 3584 0 false S_P9_3) := by
  apply all_pages (Z := J_P9_3)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P9_4 : Checked S_P9_3 (steps 3 3584 3584 0 false S_P9_4) := by
  apply all_pages (Z := J_P9_4)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P9_5 : Checked S_P9_4 (steps 4 3584 3584 0 false S_P9_5) := by
  apply all_pages (Z := J_P9_5)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P9_6 : Checked S_P9_5 (steps 5 3584 3584 0 false S_P9_6) := by
  apply all_pages (Z := J_P9_6)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P9_7 : Checked S_P9_6 (steps 6 3584 3584 0 false S_P9_7) := by
  apply all_pages (Z := J_P9_7)
  iterate 2
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P9_8 : Checked S_P9_7 (steps 7 3584 3584 0 false S_P9_8) := by
  apply all_pages (Z := J_P9_8)
  iterate 2
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P9_9 : Checked S_P9_8 (steps 8 3584 3584 0 false S_P9_9) := by
  apply all_pages (Z := J_P9_9)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P9_10 : Checked S_P9_9 (steps 9 3584 3584 0 false S_P9_10) := by
  apply all_pages (Z := J_P9_10)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_P9_11 : Checked S_P9_10 (steps 10 3584 3584 0 false S_P9_11) := by
  apply all_pages (Z := J_P9_11)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_A1 : Checked S_P7_7 (steps 7 0 0 0 false S_A1) := by
  apply all_pages (Z := J_A1)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_A2 : Checked S_A1 (steps 8 0 0 0 false S_A2) := by
  apply all_pages (Z := J_A2)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_A3 : Checked S_A2 (steps 9 0 0 0 false S_A3) := by
  apply all_pages (Z := J_A3)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_A4 : Checked S_A3 (steps 10 0 0 0 false S_A4) := by
  apply all_pages (Z := J_A4)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_A5 : Checked S_A4 (steps 11 0 0 0 false S_A5) := by
  apply all_pages (Z := J_A5)
  iterate 2
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_B9_1 : Checked S_P9_9 (steps 9 0 0 0 true S_B9_1) := by
  apply all_pages (Z := J_B9_1)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_B9_2 : Checked S_B9_1 (steps 10 0 0 0 false S_B9_2) := by
  apply all_pages (Z := J_B9_2)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_B10_1 : Checked S_P9_10 (steps 10 0 0 0 true S_B10_1) := by
  apply all_pages (Z := J_B10_1)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_B10_2 : Checked S_B10_1 (steps 11 0 0 0 false S_B10_2) := by
  apply all_pages (Z := J_B10_2)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_J_B11_1 : Checked S_P9_11 (steps 11 0 0 0 true S_B11_1) := by
  apply all_pages (Z := J_B11_1)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_C11 : Checked S_C11 (colors 12) := by
  apply all_pages (Z := P_C11)
  iterate 31
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_P7_7 : Checked S_P7_7 (colors 7) := by
  apply all_pages (Z := P_P7_7)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_A1 : Checked S_A1 (colors 8) := by
  apply all_pages (Z := P_A1)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_A2 : Checked S_A2 (colors 9) := by
  apply all_pages (Z := P_A2)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_A3 : Checked S_A3 (colors 10) := by
  apply all_pages (Z := P_A3)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_A4 : Checked S_A4 (colors 11) := by
  apply all_pages (Z := P_A4)
  iterate 2
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_A5 : Checked S_A5 (colors 12) := by
  apply all_pages (Z := P_A5)
  iterate 5
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_P9_9 : Checked S_P9_9 (colors 9) := by
  apply all_pages (Z := P_P9_9)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_B9_1 : Checked S_B9_1 (colors 10) := by
  apply all_pages (Z := P_B9_1)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_B9_2 : Checked S_B9_2 (colors 11) := by
  apply all_pages (Z := P_B9_2)
  iterate 3
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_P9_10 : Checked S_P9_10 (colors 10) := by
  apply all_pages (Z := P_P9_10)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_B10_1 : Checked S_B10_1 (colors 11) := by
  apply all_pages (Z := P_B10_1)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_B10_2 : Checked S_B10_2 (colors 12) := by
  apply all_pages (Z := P_B10_2)
  iterate 3
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_P9_11 : Checked S_P9_11 (colors 11) := by
  apply all_pages (Z := P_P9_11)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem checked_P_B11_1 : Checked S_B11_1 (colors 12) := by
  apply all_pages (Z := P_B11_1)
  iterate 1
    apply passPage
    · decide +kernel
  exact True.intro

open private Core Core.size Core.linear Core.maxSize Core.subset Core.triples Core.full
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

private theorem obstruction : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro L M hc _ _ bound cases
  have lin : linear M :=
    fun a ha b hb => Core.linear hc a (Core.subset hc ha) b (Core.subset hc hb)
  apply certify (fun b hb => Core.size hc b (Core.subset hc hb)) lin
  let K := Triples M
  have tiny : triple K := by
    intro a ha
    obtain ⟨ham, h⟩ := mem_filter.mp ha
    have hmax := Core.maxSize hc a (Core.subset hc ham)
    omega
  have good : linear K :=
    fun a ha b hb => lin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have full : (K.biUnion id).card = 12 := by
    dsimp only [K]
    rw [Core.triples hc]
    exact Core.full hc
  rcases cases with ⟨F, hF, cnt, span, _⟩ | ⟨F, hF, few, span, denseF⟩ | ⟨ct, touch⟩
  · obtain ⟨e, P, Q, transform, _, hp, pc, qc, dj⟩ := normalize_support hF span
    have hsum : F.card + (K \ F).card = K.card := by
      rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card hF]
    have hq : Q.card ≤ 5 := by
      change K.card ≤ 12 at bound
      change Q.card = (K \ F).card at qc
      omega
    obtain ⟨tr, li⟩ := map_triples e tiny good
    apply pullback e
    rw [transform] at tr li ⊢
    have baseP : triple P := fun x hx => tr x (mem_union_left _ hx)
    have linP : linear P :=
      fun x hx y hy => li x (mem_union_left _ hx) y (mem_union_left _ hy)
    have s0 := base 3968
    have s1 := advance s0 checked_J_P7_1 (by simp)
    have s2 := advance s1 checked_J_P7_2 (by simp)
    have s3 := advance s2 checked_J_P7_3 (by simp)
    have s4 := advance s3 checked_J_P7_4 (by simp)
    have s5 := advance s4 checked_J_P7_5 (by simp)
    have s6 := advance s5 checked_J_P7_6 (by simp)
    have s7 := advance s6 checked_J_P7_7 (by simp)
    have h0 := inside s7 (n := 7) (by decide) baseP linP hp (pc.trans cnt)
    have h1 := advance h0 checked_J_A1 (by simp)
    have h2 := advance h1 checked_J_A2 (by simp)
    have h3 := advance h2 checked_J_A3 (by simp)
    have h4 := advance h3 checked_J_A4 (by simp)
    have h5 := advance h4 checked_J_A5 (by simp)
    interval_cases hj : Q.card
    · exact conclude h0 checked_P_P7_7 hj tr li dj
    · exact conclude h1 checked_P_A1 hj tr li dj
    · exact conclude h2 checked_P_A2 hj tr li dj
    · exact conclude h3 checked_P_A3 hj tr li dj
    · exact conclude h4 checked_P_A4 hj tr li dj
    · exact conclude h5 checked_P_A5 hj tr li dj
  · obtain ⟨sizes, _, both⟩ := block_counts tiny hF span denseF full bound few
    obtain ⟨e, P, Q, transform, hm, hp, pc, qc, dj⟩ := normalize_support hF span
    change Q.card = (K \ F).card at qc
    have hpD : dense P := by rw [hm]; exact map_dense e denseF
    obtain ⟨tr, li⟩ := map_triples e tiny good
    apply pullback e
    rw [transform] at tr li ⊢
    have baseP : triple P := fun x hx => tr x (mem_union_left _ hx)
    have linP : linear P :=
      fun x hx y hy => li x (mem_union_left _ hx) y (mem_union_left _ hy)
    have s0 := base 3584
    have s1 := advance s0 checked_J_P9_1 (by simp)
    have s2 := advance s1 checked_J_P9_2 (by simp)
    have s3 := advance s2 checked_J_P9_3 (by simp)
    have s4 := advance s3 checked_J_P9_4 (by simp)
    have s5 := advance s4 checked_J_P9_5 (by simp)
    have s6 := advance s5 checked_J_P9_6 (by simp)
    have s7 := advance s6 checked_J_P9_7 (by simp)
    have s8 := advance s7 checked_J_P9_8 (by simp)
    have s9 := advance s8 checked_J_P9_9 (by simp)
    have s10 := advance s9 checked_J_P9_10 (by simp)
    have s11 := advance s10 checked_J_P9_11 (by simp)
    have hq : Q.card ≤ 2 := qc.trans_le few
    rcases sizes with h | h | h
    · have h0 := inside s9 (n := 9) (by decide) baseP linP hp (pc.trans h)
      have h1 := advance h0 checked_J_B9_1 (fun _ => ⟨rfl, hpD⟩)
      have h2 := advance h1 checked_J_B9_2 (by simp)
      interval_cases hj : Q.card
      · exact conclude h0 checked_P_P9_9 hj tr li dj
      · exact conclude h1 checked_P_B9_1 hj tr li dj
      · exact conclude h2 checked_P_B9_2 hj tr li dj
    · have h0 := inside s10 (n := 9) (by decide) baseP linP hp (pc.trans h)
      have h1 := advance h0 checked_J_B10_1 (fun _ => ⟨rfl, hpD⟩)
      have h2 := advance h1 checked_J_B10_2 (by simp)
      interval_cases hj : Q.card
      · exact conclude h0 checked_P_P9_10 hj tr li dj
      · exact conclude h1 checked_P_B10_1 hj tr li dj
      · exact conclude h2 checked_P_B10_2 hj tr li dj
    · have h0 := inside s11 (n := 9) (by decide) baseP linP hp (pc.trans h)
      have hj1 : Q.card ≤ 1 := by omega
      have h1 := advance h0 checked_J_B11_1 (fun _ => ⟨rfl, hpD⟩)
      interval_cases hj : Q.card
      · exact conclude h0 checked_P_P9_11 hj tr li dj
      · exact conclude h1 checked_P_B11_1 hj tr li dj
  · obtain ⟨e, A, B, C, ordered, transform⟩ := orderStars tiny good ct touch
    obtain ⟨tr, li⟩ := map_triples e tiny good
    apply pullback e
    rw [transform] at tr li ⊢
    let p : Chain := {
      b := fun
        | 0 => S_C0
        | 1 => S_C1
        | 2 => S_C2
        | 3 => S_C3
        | 4 => S_C4
        | 5 => S_C5
        | 6 => S_C6
        | 7 => S_C7
        | 8 => S_C8
        | 9 => S_C9
        | 10 => S_C10
        | _ => S_C11
      seed := by
        refine ⟨7, by decide, Equiv.refl V, fun _ _ => rfl, ?_⟩
        rw [image_singleton]
        decide
      step := by
        intro i hi
        interval_cases i
        · exact branch (must := 1) (by decide) (by decide) checked_J_C1
        · exact branch (must := 1) (by decide) (by decide) checked_J_C2
        · exact branch (must := 1) (by decide) (by decide) checked_J_C3
        · exact branch (must := 1) (by decide) (by decide) checked_J_C4
        · exact branch (must := 2) (by decide) (by decide) checked_J_C5
        · exact branch (must := 2) (by decide) (by decide) checked_J_C6
        · exact branch (must := 2) (by decide) (by decide) checked_J_C7
        · exact branch (must := 2) (by decide) (by decide) checked_J_C8
        · exact branch (must := 4) (by decide) (by decide) checked_J_C9
        · exact branch (must := 4) (by decide) (by decide) checked_J_C10
        · exact branch (must := 4) (by decide) (by decide) checked_J_C11
      done := fun _ h => solved h checked_P_C11
    }
    exact finishStars p ordered tr li

end TutteEight

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 :=
  TutteEight.obstruction
