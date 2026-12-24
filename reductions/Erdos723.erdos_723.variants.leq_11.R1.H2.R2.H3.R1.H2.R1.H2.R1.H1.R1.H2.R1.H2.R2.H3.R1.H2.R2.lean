import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
import Mathlib.Combinatorics.Colex

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H2.R2 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H2
-- Credit: @kmachi123day-ship-it

/-!
# Five prescribed blocks in the order-ten weight-sixteen search

Project away every block containing no star. The remaining blocks partition
the sixteen coordinates individually. They cover every disjoint star–vertex
pair and repeat no pair of vertices. Thus the steps only need a packing of
partitions on a fixed list of eighty masks. No points of the plane occur in
them. The argument works even without assuming one of the other seeds absent.

Use the blocks containing (240,41988) and (240,53256). Look at their parts
through coordinates 9 and 11 respectively. The permutation
(0 1)(2 3)(4 5)(6 7)(9 11)(10 12)(13 14) preserves the five seeds as a set
and interchanges these two marked blocks. Its action reduces sixteen ordered
choices of the two parts to ten representatives, grouped into four searches.

The mask representation and coordinate partition argument follow the parent
reduction and the seven-block approach of PR 263642. The five-seed projection,
involution and representative split below are specific to this case.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/173347
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/167466
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263642
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R2

open Finset

-- A mask records the coordinates of one vertex, without loss of information.
private lemma mask_bits (r : Finset (Fin 16)) :
    (∑ i ∈ r, (2 : Nat)^i.val).bitIndices.toFinset = r.image Fin.val := by
  rw [← Finset.sum_image (s := r) (g := Fin.val) (f := fun i => (2 : Nat) ^ i)
    (fun _ _ _ _ h => Fin.ext h)]
  exact Finset.toFinset_bitIndices_sum_two_pow _

private lemma mask_test (r : Finset (Fin 16)) (i : Fin 16) :
    (∑ j ∈ r, (2 : Nat)^j.val).testBit i.val = true ↔ i ∈ r := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, mask_bits, mem_image]
  exact ⟨fun ⟨_, h, he⟩ => Fin.ext he ▸ h, fun h => ⟨i,h,rfl⟩⟩

private lemma mask_apart (r s : Finset (Fin 16)) :
    ((∑ i ∈ r, (2 : Nat)^i.val) &&& (∑ i ∈ s, (2 : Nat)^i.val)) = 0 ↔ Disjoint r s := by
  constructor
  · intro e
    apply disjoint_left.mpr
    intro i hi hj
    have h := congrArg (fun z : Nat => z.testBit i.val) e
    simp [(mask_test r i).mpr hi, (mask_test s i).mpr hj] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_contra wrong
    have ht : ((∑ i ∈ r, (2:Nat)^i.val).testBit j = true ∧
        (∑ i ∈ s, (2:Nat)^i.val).testBit j = true) := by simpa using wrong
    obtain ⟨hr, hs⟩ := ht
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, mask_bits, mem_image] at hr hs
    obtain ⟨a,ha,rfl⟩ := hr
    obtain ⟨b,hb,e⟩ := hs
    exact disjoint_left.mp h ha (Fin.ext e ▸ hb)

-- Enumerate only pairs of distinct coordinates. The two logarithms recover a
-- witness for every non-star mask in the converse direction.
set_option maxHeartbeats 1600000 in
private lemma vertices_exact (W : Finset (Finset (Fin 16))) (S : Finset Nat) (V : List Nat)
    (stars : W.image (fun r => ∑ i ∈ r, (2:Nat)^i.val) = S)
    (sub : ∀ x ∈ S, x ∈ V)
    (forward : ∀ a b : Fin 16, a ≠ b → (∀ s ∈ S, ¬ (s.testBit a.val = true ∧ s.testBit b.val = true)) →
      2^a.val + 2^b.val ∈ V)
    (reverse : ∀ v ∈ V, v ∉ S →
      let a : Fin 16 := ⟨v.log2 % 16, Nat.mod_lt _ (by decide)⟩
      let b : Fin 16 := ⟨(v - 2^a.val).log2 % 16, Nat.mod_lt _ (by decide)⟩
      a ≠ b ∧ v = 2^a.val + 2^b.val ∧ ∀ s ∈ S, ¬ (s.testBit a.val = true ∧ s.testBit b.val = true)) :
    let C := W ∪ (univ.powersetCard 2).filter fun r => ∀ s ∈ W, (r ∩ s).card ≤ 1
    ∀ v, v ∈ V ↔ ∃ r ∈ C, (∑ i ∈ r, (2:Nat)^i.val) = v := by
  intro C
  have eq (a b : Fin 16) (ab : a ≠ b) :
      (∀ s ∈ W, (({a,b} : Finset (Fin 16)) ∩ s).card ≤ 1) ↔
      (∀ s ∈ S, ¬ (s.testBit a.val = true ∧ s.testBit b.val = true)) := by
    rw [← stars, forall_mem_image]
    simp only [mask_test]
    constructor
    · rintro h s hs ⟨ha,hb⟩
      exact ab (card_le_one.mp (h s hs) a (mem_inter.mpr ⟨by simp,ha⟩)
        b (mem_inter.mpr ⟨by simp,hb⟩))
    · intro h s hs
      apply card_le_one.mpr
      simp only [mem_inter, mem_insert, mem_singleton]
      rintro x ⟨rfl | rfl,hx⟩ y ⟨rfl | rfl,hy⟩ <;> first | rfl | exact (h hs ⟨hx,hy⟩).elim | exact (h hs ⟨hy,hx⟩).elim
  intro v
  constructor
  · intro hv
    by_cases h : v ∈ S
    · rw [← stars] at h
      obtain ⟨r,hr,e⟩ := mem_image.mp h
      exact ⟨r,mem_union_left _ hr,e⟩
    let a : Fin 16 := ⟨v.log2 % 16, Nat.mod_lt _ (by decide)⟩
    let b : Fin 16 := ⟨(v - 2^a.val).log2 % 16, Nat.mod_lt _ (by decide)⟩
    obtain ⟨ne, e, ok⟩ := reverse v hv h
    refine ⟨{a,b}, mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,card_pair ne⟩,(eq a b ne).mpr ok⟩), ?_⟩
    rw [sum_pair ne]
    exact e.symm
  · rintro ⟨r,hr,rfl⟩
    rcases mem_union.mp hr with h|h
    · exact sub _ (stars ▸ mem_image_of_mem _ h)
    obtain ⟨p,good⟩ := mem_filter.mp h
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp p).2
    rw [sum_pair ne]
    exact forward a b ne ((eq _ _ ne).mp good)

set_option maxHeartbeats 2500000 in
private lemma project (W : Finset (Finset (Fin 16))) (S : Finset Nat) (V : List Nat)
    (T : Finset (Finset Nat))
    (size : ∀ s ∈ W, s.card = 4)
    (sv : ∀ s ∈ S, s ∈ V)
    (nz : 0 ∉ V)
    (seeded : ∀ b ∈ T, ∃ s ∈ S, s ∈ b)
    (catalogue : let C := W ∪ (univ.powersetCard 2).filter fun r => ∀ s ∈ W, (r ∩ s).card ≤ 1
                 ∀ v, v ∈ V ↔ ∃ r ∈ C, (∑ i ∈ r, (2:Nat)^i.val) = v) :
  let Q := fun F : Finset (Finset Nat) =>
    T ⊆ F ∧
    (∀ b ∈ F, (∀ x ∈ b, x ∈ V) ∧ (∃ s ∈ S, s ∈ b) ∧
      (∀ x ∈ b, ∀ y ∈ b, x ≠ y → x &&& y = 0) ∧
      ∀ i : Fin 16, ∃ x ∈ b, x.testBit i.val = true) ∧
    (∀ s ∈ S, ∀ x ∈ V, s &&& x = 0 → ∃ b ∈ F, s ∈ b ∧ x ∈ b) ∧
    (∀ b ∈ F, ∀ c ∈ F, ∀ x ∈ b, ∀ y ∈ b, x ≠ y → x ∈ c → y ∈ c → b = c)
  let C := W ∪ (univ.powersetCard 2).filter fun r => ∀ s ∈ W, (r ∩ s).card ≤ 1
  let mask : ↥C → Nat := fun v => ∑ i ∈ v.val, (2 : Nat)^i.val
  ∀ (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥C),
    (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ W).card = 8) →
    (∀ x y : ↥C, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
      (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)) →
    (∀ b ∈ T, ∃ p ∈ P, (K p).image mask = b) → ∃ F, Q F := by
  intro Q C mask P K weight incidence given
  let B := fun p => (K p).image mask
  let F := (P.image B).filter fun b => ∃ s ∈ S, s ∈ b
  have inj : Function.Injective mask := by
    intro u v e
    have h := (mask_bits u.val).symm.trans ((congrArg (fun n : Nat => n.bitIndices.toFinset) e).trans
      (mask_bits v.val))
    exact Subtype.ext (image_injective (fun _ _ h => Fin.ext h) h)
  have mem (p : Fin 111) (v : ↥C) : mask v ∈ B p ↔ v ∈ K p :=
    by simp [B, inj.eq_iff]
  have existsMask {x : Nat} (hx : x ∈ V) : ∃ v : ↥C, mask v = x := by
    obtain ⟨r,hr,e⟩ := (catalogue x).mp hx
    exact ⟨⟨r,hr⟩,e⟩
  have apart (p) (hp : p ∈ P) : (K p : Set ↥C).PairwiseDisjoint Subtype.val := by
    intro u hu v hv ne
    exact (incidence u v ne).2 p hp hu hv
  have hit (p) (hp : p ∈ P) (i : Fin 16) : ∃ x ∈ B p, x.testBit i.val = true := by
    have sizes (v : ↥C) : v.val.card = 2 + if v.val ∈ W then 1 + 1 else 0 := by
      by_cases hw : v.val ∈ W
      · simp [hw, size _ hw]
      · have h := (mem_filter.mp ((mem_union.mp v.property).resolve_left hw)).1
        simp [hw, (mem_powersetCard.mp h).2]
    have card : ((K p).biUnion Subtype.val).card = 16 := by
      rw [card_biUnion (apart p hp)]
      simp only [sizes, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter]
      have := weight p hp
      omega
    have all := eq_of_subset_of_card_le (subset_univ ((K p).biUnion Subtype.val))
      (by simpa using card.ge)
    obtain ⟨v,hv,hi⟩ := mem_biUnion.mp (all.symm ▸ mem_univ i :
      i ∈ (K p).biUnion Subtype.val)
    exact ⟨mask v,(mem p v).mpr hv,(mask_test v.val i).mpr hi⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro b hb
    exact mem_filter.mpr ⟨mem_image.mpr (given b hb), seeded b hb⟩
  · intro b hb
    obtain ⟨hb,hs⟩ := mem_filter.mp hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    refine ⟨?_, hs, ?_, hit p hp⟩
    · intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact (catalogue _).mpr ⟨v.val,v.property,rfl⟩
    · intro x hx y hy xy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      exact (mask_apart _ _).mpr ((incidence v u (fun h => xy (congrArg mask h))).2 p hp hv hu)
  · intro s hs x hx dis
    obtain ⟨u,rfl⟩ := existsMask (sv _ hs)
    obtain ⟨v,rfl⟩ := existsMask hx
    have ne : u ≠ v := by
      rintro rfl
      rw [Nat.and_self] at dis
      exact nz (dis ▸ hx)
    obtain ⟨p,⟨hp,hu,hv⟩,_⟩ := (incidence _ _ ne).1.mp ((mask_apart _ _).mp dis)
    have hu' := (mem p u).mpr hu
    exact ⟨B p,mem_filter.mpr ⟨mem_image_of_mem _ hp,_,hs,hu'⟩,hu',(mem p v).mpr hv⟩
  · intro b hb c hc x hx y hy xy hxc hyc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_filter.mp hc).1
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨eq,dis⟩ := incidence u v (fun e => xy (congrArg mask e))
    obtain ⟨_,_,uniq⟩ := eq.mp (dis p hp hu hv)
    exact congrArg B ((uniq p ⟨hp,hu,hv⟩).trans
      (uniq q ⟨hq,(mem q u).mp hxc,(mem q v).mp hyc⟩).symm)

-- Transport the projected family along an involution preserving the five seeds.
set_option maxHeartbeats 1500000 in
private lemma swap (S : Finset Nat) (V : List Nat) (T : Finset (Finset Nat)) (f : Nat → Nat)
    (sv : ∀ s ∈ S, s ∈ V)
    (st : S.image f = S) (seeds : T.image (Finset.image f) = T)
    (inv : ∀ a ∈ V, f a ∈ V ∧ f (f a) = a)
    (apart : ∀ x ∈ V, ∀ y ∈ V, x &&& y = 0 → f x &&& f y = 0)
    (coord : ∀ i : Fin 16, ∀ x ∈ V, x.testBit ((f (2^i.val)).log2 % 16) = true → (f x).testBit i.val = true) :
  let Q := fun F : Finset (Finset Nat) =>
    T ⊆ F ∧
    (∀ b ∈ F, (∀ x ∈ b, x ∈ V) ∧ (∃ s ∈ S, s ∈ b) ∧
      (∀ x ∈ b, ∀ y ∈ b, x ≠ y → x &&& y = 0) ∧
      ∀ i : Fin 16, ∃ x ∈ b, x.testBit i.val = true) ∧
    (∀ s ∈ S, ∀ x ∈ V, s &&& x = 0 → ∃ b ∈ F, s ∈ b ∧ x ∈ b) ∧
    (∀ b ∈ F, ∀ c ∈ F, ∀ x ∈ b, ∀ y ∈ b, x ≠ y → x ∈ c → y ∈ c → b = c)
  ∀ F, Q F → Q (F.image (Finset.image f)) := by
  intro Q F ok
  let B := fun b : Finset Nat => b.image f
  have pre {x : Nat} (hx : x ∈ V) (b : Finset Nat) (hb : b ∈ F)
      (h : f x ∈ B b) : x ∈ b := by
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    have eq := congrArg f e
    rw [(inv y ((ok.2.1 b hb).1 y hy)).2,(inv x hx).2] at eq
    exact eq ▸ hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · have inc := image_subset_image (f := B) ok.1
    exact seeds ▸ inc
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨sub,⟨s,hs,hsc⟩,dis,hit⟩ := ok.2.1 c hc
    refine ⟨?_,⟨f s,?_,mem_image_of_mem _ hsc⟩,?_,?_⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact (inv a (sub a ha)).1
    · have hi := mem_image_of_mem f hs
      rwa [st] at hi
    · intro x hx y hy ne
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact apart _ (sub a ha) _ (sub b hb) (dis a ha b hb (fun e => ne (congrArg f e)))
    · intro i
      obtain ⟨a,ha,h⟩ := hit ⟨(f (2^i.val)).log2 % 16, Nat.mod_lt _ (by decide)⟩
      exact ⟨f a,mem_image_of_mem _ ha,coord i a (sub a ha) h⟩
  · intro s hs x hx dis
    have fs := mem_image_of_mem f hs
    rw [st] at fs
    obtain ⟨b,hb,hsb,hxb⟩ := ok.2.2.1 _ fs _ (inv _ hx).1 (apart _ (sv _ hs) _ hx dis)
    refine ⟨B b,mem_image_of_mem _ hb, ?_, ?_⟩
    · exact (inv _ (sv _ hs)).2 ▸ mem_image_of_mem f hsb
    · exact (inv _ hx).2 ▸ mem_image_of_mem f hxb
  · intro b hb0 c hc0 x hx0 y hy0 ne xc yc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hb0
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hc0
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hx0
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hy0
    have sub := (ok.2.1 b hb).1
    exact congrArg B (ok.2.2.2 b hb c hc x hx y hy (fun e => ne (congrArg f e))
      (pre (sub x hx) c hc xc) (pre (sub y hy) c hc yc))

-- The two distinguished blocks cover coordinates 9 and 11 respectively.
-- The involution swaps these blocks, so only one orientation is needed.
set_option maxHeartbeats 2000000 in
private lemma orient (S : Finset Nat) (V : List Nat) (T : Finset (Finset Nat)) (f : Nat → Nat)
    (s240 : 240 ∈ S) (vA : 41988 ∈ V) (vB : 53256 ∈ V)
    (f0 : f 240 = 240) (f1 : f 41988 = 53256) (f2 : f 53256 = 41988)
    (xs : ∀ x ∈ V, x.testBit 9 = true → x &&& 240 = 0 → x &&& 41988 = 0 → x ∈ ({513,520,2560,4608} : Finset Nat))
    (ys : ∀ x ∈ V, x.testBit 11 = true → x &&& 240 = 0 → x &&& 53256 = 0 → x ∈ ({2050,2052,2560,3072} : Finset Nat)) :
  let Q := fun F : Finset (Finset Nat) =>
    T ⊆ F ∧
    (∀ b ∈ F, (∀ x ∈ b, x ∈ V) ∧ (∃ s ∈ S, s ∈ b) ∧
      (∀ x ∈ b, ∀ y ∈ b, x ≠ y → x &&& y = 0) ∧
      ∀ i : Fin 16, ∃ x ∈ b, x.testBit i.val = true) ∧
    (∀ s ∈ S, ∀ x ∈ V, s &&& x = 0 → ∃ b ∈ F, s ∈ b ∧ x ∈ b) ∧
    (∀ b ∈ F, ∀ c ∈ F, ∀ x ∈ b, ∀ y ∈ b, x ≠ y → x ∈ c → y ∈ c → b = c)
  let good := fun x y : Nat =>
    (x,y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat)) ∨
    (x,y) ∈ ({(520,2052),(520,3072)} : Finset (Nat × Nat)) ∨
    (x,y) ∈ ({(520,2560),(2560,2560),(2560,3072)} : Finset (Nat × Nat)) ∨
    (x,y) ∈ ({(4608,3072)} : Finset (Nat × Nat))
  (∀ x ∈ ({513,520,2560,4608} : Finset Nat), ∀ y ∈ ({2050,2052,2560,3072} : Finset Nat), good x y ∨ good (f y) (f x)) →
  (∀ F, Q F → Q (F.image (Finset.image f))) →
  (∀ F, Q F → ∀ b ∈ F, 240 ∈ b → 41988 ∈ b → ∀ c ∈ F, 240 ∈ c → 53256 ∈ c →
    ∀ x ∈ b, ∀ y ∈ c, (x,y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat)) → False) →
  (∀ F, Q F → ∀ b ∈ F, 240 ∈ b → 41988 ∈ b → ∀ c ∈ F, 240 ∈ c → 53256 ∈ c →
    ∀ x ∈ b, ∀ y ∈ c, (x,y) ∈ ({(520,2052),(520,3072)} : Finset (Nat × Nat)) → False) →
  (∀ F, Q F → ∀ b ∈ F, 240 ∈ b → 41988 ∈ b → ∀ c ∈ F, 240 ∈ c → 53256 ∈ c →
    ∀ x ∈ b, ∀ y ∈ c, (x,y) ∈ ({(520,2560),(2560,2560),(2560,3072)} : Finset (Nat × Nat)) → False) →
  (∀ F, Q F → ∀ b ∈ F, 240 ∈ b → 41988 ∈ b → ∀ c ∈ F, 240 ∈ c → 53256 ∈ c →
    ∀ x ∈ b, ∀ y ∈ c, (x,y) ∈ ({(4608,3072)} : Finset (Nat × Nat)) → False) →
  (∃ F, Q F) → False := by
  intro Q good classify flip h1 h2 h3 h4 ex
  have useCase (F) (q : Q F) (b) (hb : b ∈ F) (b0 : 240 ∈ b) (b1 : 41988 ∈ b)
      (c) (hc : c ∈ F) (c0 : 240 ∈ c) (c1 : 53256 ∈ c)
      (x) (hx : x ∈ b) (y) (hy : y ∈ c) (ok : good x y) : False := by
    rcases ok with h|h|h|h
    · exact h1 F q b hb b0 b1 c hc c0 c1 x hx y hy h
    · exact h2 F q b hb b0 b1 c hc c0 c1 x hx y hy h
    · exact h3 F q b hb b0 b1 c hc c0 c1 x hx y hy h
    · exact h4 F q b hb b0 b1 c hc c0 c1 x hx y hy h
  obtain ⟨F,q⟩ := ex
  obtain ⟨b,hb,b0,b1⟩ := q.2.2.1 240 s240 41988 vA (by decide)
  obtain ⟨c,hc,c0,c1⟩ := q.2.2.1 240 s240 53256 vB (by decide)
  obtain ⟨x,hx,tx⟩ := (q.2.1 b hb).2.2.2 9
  obtain ⟨y,hy,ty⟩ := (q.2.1 c hc).2.2.2 11
  change x.testBit 9 = true at tx
  change y.testBit 11 = true at ty
  have dx := (q.2.1 b hb).2.2.1 x hx
  have dy := (q.2.1 c hc).2.2.1 y hy
  have mx := xs x ((q.2.1 b hb).1 x hx) tx
    (dx _ b0 (by rintro rfl; revert tx; decide))
    (dx _ b1 (by rintro rfl; revert tx; decide))
  have my := ys y ((q.2.1 c hc).1 y hy) ty
    (dy _ c0 (by rintro rfl; revert ty; decide))
    (dy _ c1 (by rintro rfl; revert ty; decide))
  rcases classify x mx y my with h|h
  · exact useCase F q b hb b0 b1 c hc c0 c1 x hx y hy h
  · exact useCase _ (flip F q) (c.image f) (mem_image_of_mem _ hc)
      (f0 ▸ mem_image_of_mem f c0) (f2 ▸ mem_image_of_mem f c1)
      (b.image f) (mem_image_of_mem _ hb) (f0 ▸ mem_image_of_mem f b0) (f1 ▸ mem_image_of_mem f b1)
      (f y) (mem_image_of_mem _ hy) (f x) (mem_image_of_mem _ hx) h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma pair_masks :
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  let S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
  ∀ a b : Fin 16, a ≠ b → (∀ s ∈ S, ¬ (s.testBit a.val = true ∧ s.testBit b.val = true)) → 2^a.val + 2^b.val ∈ V := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma mask_witness :
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  let S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
  ∀ v ∈ V, v ∉ S →
      let a : Fin 16 := ⟨v.log2 % 16, Nat.mod_lt _ (by decide)⟩
      let b : Fin 16 := ⟨(v - 2^a.val).log2 % 16, Nat.mod_lt _ (by decide)⟩
      a ≠ b ∧ v = 2^a.val + 2^b.val ∧ ∀ s ∈ S, ¬ (s.testBit a.val = true ∧ s.testBit b.val = true) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma star_masks :
  let W : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
  W.image (fun r => ∑ i ∈ r, (2:Nat)^i.val) = S := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma stars_valid :
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  let S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
  (∀ s ∈ S, s ∈ V) ∧ 0 ∉ V := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma involution :
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  let f : Nat → Nat := fun x => ((x &&& 0x2055) <<< 1) ||| ((x &&& 0x40aa) >>> 1) ||| ((x &&& 0x600) <<< 2) ||| ((x &&& 0x1800) >>> 2) ||| (x &&& 0x8100)
  ∀ a ∈ V, f a ∈ V ∧ f (f a) = a := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma fixed_sets :
  let S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
  let T : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}}
  let f : Nat → Nat := fun x => ((x &&& 0x2055) <<< 1) ||| ((x &&& 0x40aa) >>> 1) ||| ((x &&& 0x600) <<< 2) ||| ((x &&& 0x1800) >>> 2) ||| (x &&& 0x8100)
  S.image f = S ∧ T.image (Finset.image f) = T := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma preserves_disjoint :
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  let f : Nat → Nat := fun x => ((x &&& 0x2055) <<< 1) ||| ((x &&& 0x40aa) >>> 1) ||| ((x &&& 0x600) <<< 2) ||| ((x &&& 0x1800) >>> 2) ||| (x &&& 0x8100)
  ∀ x ∈ V, ∀ y ∈ V, x &&& y = 0 → f x &&& f y = 0 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma permuted_bits :
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  let f : Nat → Nat := fun x => ((x &&& 0x2055) <<< 1) ||| ((x &&& 0x40aa) >>> 1) ||| ((x &&& 0x600) <<< 2) ||| ((x &&& 0x1800) >>> 2) ||| (x &&& 0x8100)
  ∀ i : Fin 16, ∀ x ∈ V, x.testBit ((f (2^i.val)).log2 % 16) = true → (f x).testBit i.val = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma four_coords :
  let W : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  ∀ s ∈ W, s.card = 4 := by
  intro W s hs
  simp only [W, mem_insert, mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma seed_stars :
  let S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
  let T : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}}
  ∀ b ∈ T, ∃ s ∈ S, s ∈ b := by
  intro S T b hb
  simp only [T, mem_insert, mem_singleton] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact ⟨1808, by decide, by decide⟩
  · exact ⟨6432, by decide, by decide⟩
  · exact ⟨15, by decide, by decide⟩
  · exact ⟨15, by decide, by decide⟩
  · exact ⟨15, by decide, by decide⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma left_options :
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  ∀ x ∈ V, x.testBit 9 = true → x &&& 240 = 0 → x &&& 41988 = 0 → x ∈ ({513,520,2560,4608} : Finset Nat) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma right_options :
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  ∀ x ∈ V, x.testBit 11 = true → x &&& 240 = 0 → x &&& 53256 = 0 → x ∈ ({2050,2052,2560,3072} : Finset Nat) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma orientations :
  let f : Nat → Nat := fun x => ((x &&& 0x2055) <<< 1) ||| ((x &&& 0x40aa) >>> 1) ||| ((x &&& 0x600) <<< 2) ||| ((x &&& 0x1800) >>> 2) ||| (x &&& 0x8100)
  let good := fun x y : Nat =>
    (x,y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat)) ∨
    (x,y) ∈ ({(520,2052),(520,3072)} : Finset (Nat × Nat)) ∨
    (x,y) ∈ ({(520,2560),(2560,2560),(2560,3072)} : Finset (Nat × Nat)) ∨
    (x,y) ∈ ({(4608,3072)} : Finset (Nat × Nat))
  (∀ x ∈ ({513,520,2560,4608} : Finset Nat), ∀ y ∈ ({2050,2052,2560,3072} : Finset Nat), good x y ∨ good (f y) (f x)) := by decide +kernel

def H1 : Prop :=
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  let S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
  let T : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}}
  let Q := fun F : Finset (Finset Nat) =>
    T ⊆ F ∧
    (∀ b ∈ F, (∀ x ∈ b, x ∈ V) ∧ (∃ s ∈ S, s ∈ b) ∧
      (∀ x ∈ b, ∀ y ∈ b, x ≠ y → x &&& y = 0) ∧
      ∀ i : Fin 16, ∃ x ∈ b, x.testBit i.val = true) ∧
    (∀ s ∈ S, ∀ x ∈ V, s &&& x = 0 → ∃ b ∈ F, s ∈ b ∧ x ∈ b) ∧
    (∀ b ∈ F, ∀ c ∈ F, ∀ x ∈ b, ∀ y ∈ b, x ≠ y → x ∈ c → y ∈ c → b = c)
  ∀ F, Q F → ∀ b ∈ F, 240 ∈ b → 41988 ∈ b → ∀ c ∈ F, 240 ∈ c → 53256 ∈ c →
    ∀ x ∈ b, ∀ y ∈ c, (x,y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat)) → False

def H2 : Prop :=
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  let S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
  let T : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}}
  let Q := fun F : Finset (Finset Nat) =>
    T ⊆ F ∧
    (∀ b ∈ F, (∀ x ∈ b, x ∈ V) ∧ (∃ s ∈ S, s ∈ b) ∧
      (∀ x ∈ b, ∀ y ∈ b, x ≠ y → x &&& y = 0) ∧
      ∀ i : Fin 16, ∃ x ∈ b, x.testBit i.val = true) ∧
    (∀ s ∈ S, ∀ x ∈ V, s &&& x = 0 → ∃ b ∈ F, s ∈ b ∧ x ∈ b) ∧
    (∀ b ∈ F, ∀ c ∈ F, ∀ x ∈ b, ∀ y ∈ b, x ≠ y → x ∈ c → y ∈ c → b = c)
  ∀ F, Q F → ∀ b ∈ F, 240 ∈ b → 41988 ∈ b → ∀ c ∈ F, 240 ∈ c → 53256 ∈ c →
    ∀ x ∈ b, ∀ y ∈ c, (x,y) ∈ ({(520,2052),(520,3072)} : Finset (Nat × Nat)) → False

def H3 : Prop :=
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  let S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
  let T : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}}
  let Q := fun F : Finset (Finset Nat) =>
    T ⊆ F ∧
    (∀ b ∈ F, (∀ x ∈ b, x ∈ V) ∧ (∃ s ∈ S, s ∈ b) ∧
      (∀ x ∈ b, ∀ y ∈ b, x ≠ y → x &&& y = 0) ∧
      ∀ i : Fin 16, ∃ x ∈ b, x.testBit i.val = true) ∧
    (∀ s ∈ S, ∀ x ∈ V, s &&& x = 0 → ∃ b ∈ F, s ∈ b ∧ x ∈ b) ∧
    (∀ b ∈ F, ∀ c ∈ F, ∀ x ∈ b, ∀ y ∈ b, x ≠ y → x ∈ c → y ∈ c → b = c)
  ∀ F, Q F → ∀ b ∈ F, 240 ∈ b → 41988 ∈ b → ∀ c ∈ F, 240 ∈ c → 53256 ∈ c →
    ∀ x ∈ b, ∀ y ∈ c, (x,y) ∈ ({(520,2560),(2560,2560),(2560,3072)} : Finset (Nat × Nat)) → False

def H4 : Prop :=
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  let S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
  let T : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}}
  let Q := fun F : Finset (Finset Nat) =>
    T ⊆ F ∧
    (∀ b ∈ F, (∀ x ∈ b, x ∈ V) ∧ (∃ s ∈ S, s ∈ b) ∧
      (∀ x ∈ b, ∀ y ∈ b, x ≠ y → x &&& y = 0) ∧
      ∀ i : Fin 16, ∃ x ∈ b, x.testBit i.val = true) ∧
    (∀ s ∈ S, ∀ x ∈ V, s &&& x = 0 → ∃ b ∈ F, s ∈ b ∧ x ∈ b) ∧
    (∀ b ∈ F, ∀ c ∈ F, ∀ x ∈ b, ∀ y ∈ b, x ≠ y → x ∈ c → y ∈ c → b = c)
  ∀ F, Q F → ∀ b ∈ F, 240 ∈ b → 41988 ∈ b → ∀ c ∈ F, 240 ∈ c → 53256 ∈ c →
    ∀ x ∈ b, ∀ y ∈ c, (x,y) ∈ ({(4608,3072)} : Finset (Nat × Nat)) → False

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H2 := by
  let W : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
  let V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
  let S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
  let T : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}}
  let f : Nat → Nat := fun x => ((x &&& 0x2055) <<< 1) ||| ((x &&& 0x40aa) >>> 1) ||| ((x &&& 0x600) <<< 2) ||| ((x &&& 0x1800) >>> 2) ||| (x &&& 0x8100)
  let C := W ∪ (univ.powersetCard 2).filter fun r => ∀ s ∈ W, (r ∩ s).card ≤ 1
  let mask : ↥C → Nat := fun v => ∑ i ∈ v.val, (2:Nat)^i.val
  intro h1 h2 h3 h4
  rintro ⟨P,K,cover,⟨a,b⟩,given,_⟩
  have seeded : ∀ t ∈ T, ∃ p ∈ P, (K p).image mask = t := by
    intro t ht
    simp only [T,mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact a
    · exact b
    · exact given _ (by decide)
    · exact given _ (by decide)
    · exact given _ (by decide)
  have cat := vertices_exact W S V star_masks stars_valid.1 pair_masks mask_witness
  have ex := project W S V T four_coords stars_valid.1 stars_valid.2 seed_stars
    cat P K cover.2.2.1 cover.2.2.2 seeded
  have transport := swap S V T f stars_valid.1 fixed_sets.1 fixed_sets.2
    involution preserves_disjoint permuted_bits
  exact orient S V T f (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    left_options right_options orientations transport h1 h2 h3 h4 ex

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R2

