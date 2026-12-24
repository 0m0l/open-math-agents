import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
# No completion of two prescribed catalogs of blocks

The initial eight blocks determine which pairs still have to be covered.
For each star we enumerate the permitted blocks and all their partitions of
the outstanding pairs. We assign a bit to each unordered pair of two-point
vertices. No two chosen plans can share a bit.

The geometry and local enumeration through PlaneFinish are adapted from
@follperson's sector 212 proof (Apache-2.0). It credits Jake Porter for the
reduction and @denstu473 for the mask encoding and coverage argument.
Source: https://github.com/lefttosolve2/open-math-agents/blob/00755bb3479d5b02fa86412266a0d0368668cf27/proofs/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.lean

I generated fresh allowed blocks, partitions, and search trees for both
seeds. Each stored partition has five byte-sized indices into a table of
72-bit rows. The kernel checks the reconstructed lists against the full
enumeration. The search order uses the star with the fewest remaining
choices. A three-bit instruction selects only a star. The proof checks
every surviving choice there and so does not require optimal instructions.
-/

namespace StarSearch
abbrev Family := Fin 8 → List Nat

/-- Keep just the choices disjoint from a previously chosen signature. -/
noncomputable def thin (x : Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ : List Nat => List Nat) []
    (fun y _ ys => bif Nat.beq (Nat.land x y) 0 then y :: ys else ys)

theorem keep {x y : Nat} {ys : List Nat} (h : Nat.land x y = 0) (hy : y ∈ ys) :
    y ∈ thin x ys := by
  induction ys with
  | nil => simp at hy
  | cons z zs ih =>
    change y ∈ (bif Nat.beq (Nat.land x z) 0 then z :: thin x zs else thin x zs)
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [h, show Nat.beq 0 0 = true by rfl]; exact List.mem_cons_self
    cases Nat.beq (Nat.land x z) 0 <;> simp [ih hy]

/-- Each successful child returns the unused part of the certificate. -/
noncomputable def walk (g : Nat → Nat → Option Nat) : List Nat → Nat → Option Nat :=
  List.rec (motive := fun _ : List Nat => Nat → Option Nat) (fun v => some v)
    (fun a _ more c => (g a c).bind more)

theorem visited {g : Nat → Nat → Option Nat} {l : List Nat} {a u v : Nat}
    (ha : a ∈ l) (ok : walk g l u = some v) : ∃ m n, g a m = some n := by
  induction l generalizing u with
  | nil => simp at ha
  | cons x xs ih =>
    change (g x u).bind (walk g xs) = some v at ok
    obtain ⟨w,hw,hw'⟩ := Option.bind_eq_some_iff.mp ok
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨_,_,hw⟩
    exact ih ha hw'

def key (c : Nat) : Fin 8 := ⟨Nat.mod c 8,Nat.mod_lt _ (by decide)⟩

/-- The next three bits select an unassigned star. All its surviving
plans have to be ruled out. Running out of fuel proves nothing. -/
noncomputable def tree : Nat → Family → List (Fin 8) → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Family → List (Fin 8) → Nat → Option Nat)
    (fun _ _ _ => none) (fun _ child D used c =>
      if key c ∈ used then none
      else walk (fun x => child (fun k => thin x (D k)) (key c :: used)) (D (key c)) (c / 8))

theorem sound (f : Fin 8 → Nat) (ok : ∀ i j, i ≠ j → Nat.land (f i) (f j) = 0)
    (fuel : Nat) (D : Family) (used : List (Fin 8)) (c r : Nat)
    (avail : ∀ i, i ∉ used → f i ∈ D i) (h : tree fuel D used c = some r) : False := by
  induction fuel generalizing D used c r with
  | zero => cases h
  | succ n ih =>
    change (if key c ∈ used then none
      else walk (fun x => tree n (fun k => thin x (D k)) (key c :: used))
        (D (key c)) (c / 8)) = some r at h
    split at h
    · cases h
    next fresh =>
      obtain ⟨m,u,hu⟩ := visited (avail _ fresh) h
      refine ih _ _ m u ?_ hu
      intro i hi
      simp only [List.mem_cons,not_or] at hi
      exact keep (ok _ _ (Ne.symm hi.1)) (avail _ hi.2)
end StarSearch
namespace Catalog0
section
namespace PlaneGeometry
open Finset
open scoped BigOperators
def stars : Finset (Finset (Fin 16)) :=
  {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

def vertices : Finset (Finset (Fin 16)) :=
  stars ∪ (Finset.univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

abbrev Vertex := ↥vertices
abbrev Cliques := Fin 111 → Finset Vertex

def seed : Finset (Finset Nat) :=
  {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256},{20,264,5120,10305,17026,32800}}

def code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
def mask (v : Vertex) : Nat := code v.val

def Cover (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  P.card = 95 ∧
  (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
  (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
  ∀ x y : Vertex, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
    (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)

def Seeded (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  ∀ b ∈ seed, ∃ p ∈ P, (K p).image mask = b

def block (K : Cliques) (p : Fin 111) : Finset Nat := (K p).image mask
def coords (m : Nat) : Finset Nat := m.bitIndices.toFinset
def allowed : Finset Nat := vertices.image code
def starMasks : Finset Nat := stars.image code

abbrev codedBlock := block
def rightMasks : List Nat := [17,18,20,24,33,34,36,40,66,68,72,129,132,136,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,8194,8200,8208,8224,8320,8448,8704,12288,16385,16388,16400,16416,16448,16640,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816]
def vertexMasks : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
def starList : List Nat := [15,240,1808,6432,10305,17026,41988,53256]
def compatible (x y : Nat) : Bool := decide (∀ b ∈ seed, ¬ (x ∈ b ∧ y ∈ b))

end PlaneGeometry
end

section
/- Geometry adapted from @denstu473, PR167466. -/
namespace PlaneGeometry
open Finset
open scoped BigOperators
theorem mask_injective : Function.Injective mask := by
  intro v w same
  have recover (x : Vertex) : (mask x).bitIndices.toFinset = x.val.image Fin.val := by
    rw [mask, code, ← Finset.sum_image (s := x.val) (g := Fin.val) (f := fun i => 2 ^ i)
      (fun _ _ _ _ h => Fin.ext h)]
    exact Finset.toFinset_bitIndices_sum_two_pow _
  apply Subtype.ext
  have h := (recover v).symm.trans ((congrArg (fun n : Nat => n.bitIndices.toFinset) same).trans (recover w))
  exact Finset.image_injective (fun _ _ h => Fin.ext h) h

theorem vertex_size (v : Vertex) :
    v.val.card = 2 + (if v.val ∈ stars then 2 else 0) := by
  by_cases hv : v.val ∈ stars
  · have size (s : Finset (Fin 16)) (hs : s ∈ stars) : s.card = 4 := by
      simp only [stars, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simpa [hv] using size _ hv
  · have row := (mem_union.mp v.property).resolve_left hv
    simpa [hv] using (mem_powersetCard.mp (mem_filter.mp row).1).2

theorem covers_coordinate {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P) (i : Fin 16) : ∃ v ∈ K p, i ∈ v.val := by
  have disjoint : Set.PairwiseDisjoint (K p : Set Vertex) Subtype.val := by
    intro x hx y hy ne
    exact (h.2.2.2 x y ne).2 p hp hx hy
  have weight := h.2.2.1 p hp
  have total : ((K p).biUnion Subtype.val).card = 16 := by
    rw [card_biUnion disjoint]
    simp only [vertex_size, sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
    rw [← sum_filter]
    simp only [sum_const, Nat.nsmul_eq_mul]
    omega
  have all : (K p).biUnion Subtype.val = Finset.univ := by
    apply eq_univ_of_card
    simpa using total
  exact mem_biUnion.mp (all ▸ mem_univ i)

theorem mask_coords (v : Vertex) : coords (mask v) = v.val.image Fin.val := by
  rw [coords,mask,code, ← Finset.sum_image (s:=v.val) (g:=Fin.val) (f:=fun i=>2^i)
    (fun _ _ _ _ h => Fin.ext h)]
  exact Finset.toFinset_bitIndices_sum_two_pow _

theorem block_allowed (K : Cliques) (p : Fin 111) : block K p ⊆ allowed := by
  intro m hm
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  exact mem_image.mpr ⟨v.val,v.property,rfl⟩

theorem block_partition {P : Finset (Fin 111)} {K : Cliques}
    (h : Cover P K) {p : Fin 111} (hp : p ∈ P) :
    (block K p).biUnion coords = Finset.range 16 := by
  ext i
  constructor
  · intro hi
    obtain ⟨m,hm,hi⟩ := mem_biUnion.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    rw [mask_coords] at hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr j.isLt
  · intro hi
    obtain ⟨v,hv,hiv⟩ := covers_coordinate h hp ⟨i,mem_range.mp hi⟩
    apply mem_biUnion.mpr
    refine ⟨mask v, mem_image_of_mem mask hv, ?_⟩
    rw [mask_coords]
    exact mem_image.mpr ⟨⟨i,mem_range.mp hi⟩,hiv,rfl⟩

theorem block_disjoint {P : Finset (Fin 111)} {K : Cliques}
    (h : Cover P K) {p : Fin 111} (hp : p ∈ P) :
    Set.PairwiseDisjoint (block K p : Set Nat) coords := by
  intro m hm n hn hmn
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
  change Disjoint (coords (mask v)) (coords (mask w))
  rw [mask_coords,mask_coords]
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,ha,hea⟩ := mem_image.mp hi
  obtain ⟨b,hb,heb⟩ := mem_image.mp hj
  have eq : a = b := Fin.ext (hea.trans heb.symm)
  exact Finset.disjoint_left.mp ((h.2.2.2 v w
    (fun e => hmn (congrArg mask e))).2 p hp hv hw) ha (eq ▸ hb)

theorem avoid_seed {P : Finset (Fin 111)} {K : Cliques}
    (h : Cover P K) (s : Seeded P K) {p : Fin 111} (hp : p ∈ P)
    (notSeed : block K p ∉ seed) {x y : Nat} (hne : x ≠ y)
    (hx : x ∈ block K p) (hy : y ∈ block K p) :
    ∀ b ∈ seed, ¬ (x ∈ b ∧ y ∈ b) := by
  intro b hb hxy
  obtain ⟨q,hq,hblock⟩ := s b hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  have at_q (z : Vertex) (hz : mask z ∈ b) : z ∈ K q := by
    rw [←hblock] at hz
    obtain ⟨a,ha,eq⟩ := mem_image.mp hz
    exact mask_injective eq ▸ ha
  have apart := (h.2.2.2 v w (fun e=>hne (congrArg mask e))).2 p hp hv hw
  obtain ⟨_,_,unique⟩ := (h.2.2.2 v w (fun e=>hne (congrArg mask e))).1.mp apart
  have eq := (unique p ⟨hp,hv,hw⟩).trans
    (unique q ⟨hq,at_q v hxy.1,at_q w hxy.2⟩).symm
  subst q
  apply notSeed
  change (K p).image mask ∈ seed
  rw [hblock]
  exact hb

theorem mask_mem_block (v : Vertex) (K : Cliques) (p : Fin 111) :
    mask v ∈ block K p ↔ v ∈ K p := by
  constructor
  · intro hv
    obtain ⟨w,hw,eq⟩ := mem_image.mp hv
    exact mask_injective eq ▸ hw
  · exact mem_image_of_mem mask

theorem coords_disjoint (v w : Vertex) :
    Disjoint (coords (mask v)) (coords (mask w)) ↔ Disjoint v.val w.val := by
  rw [mask_coords,mask_coords]
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Finset.disjoint_left.mp h (mem_image_of_mem Fin.val hi)
      (mem_image_of_mem Fin.val hj)
  · intro h
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,ha,hea⟩ := mem_image.mp hi
    obtain ⟨b,hb,heb⟩ := mem_image.mp hj
    have eq : a = b := Fin.ext (hea.trans heb.symm)
    exact Finset.disjoint_left.mp h ha (eq ▸ hb)

theorem coded_pair_unique {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {x y : Nat} (hx : x ∈ allowed) (hy : y ∈ allowed) (hne : x ≠ y) :
    Disjoint (coords x) (coords y) ↔
      ∃! p, p ∈ P ∧ x ∈ block K p ∧ y ∈ block K p := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  let a : Vertex := ⟨v,hv⟩
  let b : Vertex := ⟨w,hw⟩
  change Disjoint (coords (mask a)) (coords (mask b)) ↔
    ∃! p, p ∈ P ∧ mask a ∈ block K p ∧ mask b ∈ block K p
  rw [coords_disjoint]
  have hab : a ≠ b := fun e => hne (congrArg mask e)
  simpa only [mask_mem_block] using (h.2.2.2 a b hab).1

theorem block_card {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P) :
    (block K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8 := by
  rw [block, Finset.card_image_of_injective _ mask_injective]
  exact h.2.2.1 p hp

theorem star_mem (v : Vertex) : mask v ∈ starMasks ↔ v.val ∈ stars := by
  constructor
  · intro h
    obtain ⟨s,hs,he⟩ := mem_image.mp h
    let w : Vertex := ⟨s,Finset.mem_union_left _ hs⟩
    have eq : w = v := mask_injective he
    simpa only [←eq] using hs
  · intro h
    exact mem_image.mpr ⟨v.val,h,rfl⟩

theorem starred_block_card {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P) {s : Nat} (hs : s ∈ starMasks)
    (hsb : s ∈ block K p) : (block K p).card ≤ 7 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hsb
  have pos : 0 < ((K p).filter fun v => v.val ∈ stars).card :=
    Finset.card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,(star_mem v).mp hs⟩⟩
  have := block_card h hp
  omega


theorem block_compatible {P : Finset (Fin 111)} {K : Cliques}
    (h : Cover P K) (hs : Seeded P K) {p : Fin 111} (hp : p ∈ P)
    (hn : block K p ∉ seed) {x y : Nat} (hne : x ≠ y)
    (hx : x ∈ block K p) (hy : y ∈ block K p) : compatible x y = true :=
  decide_eq_true (avoid_seed h hs hp hn hne hx hy)

theorem pair_in_nonseed {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {x y : Nat} (hx : x ∈ allowed) (hy : y ∈ allowed) (hne : x ≠ y)
    (hd : Disjoint (coords x) (coords y))
    (hs : ∀ b ∈ seed, ¬ (x ∈ b ∧ y ∈ b)) :
    ∃ p ∈ P, x ∈ codedBlock K p ∧ y ∈ codedBlock K p ∧ codedBlock K p ∉ seed := by
  obtain ⟨p,⟨hp,hxp,hyp⟩,_⟩ := (coded_pair_unique h hx hy hne).mp hd
  exact ⟨p,hp,hxp,hyp,fun hb => hs _ hb ⟨hxp,hyp⟩⟩

theorem pair_blocks_unique {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {x y : Nat} (hne : x ≠ y) {p q : Fin 111} (hp : p ∈ P) (hq : q ∈ P)
    (hxp : x ∈ codedBlock K p) (hyp : y ∈ codedBlock K p)
    (hxq : x ∈ codedBlock K q) (hyq : y ∈ codedBlock K q) : p = q := by
  have hd : Disjoint (coords x) (coords y) := block_disjoint h hp hxp hyp hne
  obtain ⟨_,_,hu⟩ := (coded_pair_unique h (block_allowed K p hxp)
    (block_allowed K p hyp) hne).mp hd
  exact (hu p ⟨hp,hxp,hyp⟩).trans (hu q ⟨hq,hxq,hyq⟩).symm

end PlaneGeometry
end

section
namespace PlaneGeometry
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_stars : ∀ s ∈ stars, code s ∈ vertexMasks.toFinset := by
  intro s hs
  rw [List.mem_toFinset]
  simp only [stars, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : code ({0,1,2,3} : Finset (Fin 16)) = 15 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({4,5,6,7} : Finset (Fin 16)) = 240 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({4,8,9,10} : Finset (Fin 16)) = 1808 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({5,8,11,12} : Finset (Fin 16)) = 6432 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({0,6,11,13} : Finset (Fin 16)) = 10305 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({1,7,9,14} : Finset (Fin 16)) = 17026 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({2,10,13,15} : Finset (Fin 16)) = 41988 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({3,12,14,15} : Finset (Fin 16)) = 53256 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem raw_pairs : ∀ a b : Fin 16, a ≠ b →
    (¬ (a ∈ ({0,1,2,3} : Finset (Fin 16)) ∧ b ∈ ({0,1,2,3} : Finset (Fin 16)))) →
    (¬ (a ∈ ({4,5,6,7} : Finset (Fin 16)) ∧ b ∈ ({4,5,6,7} : Finset (Fin 16)))) →
    (¬ (a ∈ ({4,8,9,10} : Finset (Fin 16)) ∧ b ∈ ({4,8,9,10} : Finset (Fin 16)))) →
    (¬ (a ∈ ({5,8,11,12} : Finset (Fin 16)) ∧ b ∈ ({5,8,11,12} : Finset (Fin 16)))) →
    (¬ (a ∈ ({0,6,11,13} : Finset (Fin 16)) ∧ b ∈ ({0,6,11,13} : Finset (Fin 16)))) →
    (¬ (a ∈ ({1,7,9,14} : Finset (Fin 16)) ∧ b ∈ ({1,7,9,14} : Finset (Fin 16)))) →
    (¬ (a ∈ ({2,10,13,15} : Finset (Fin 16)) ∧ b ∈ ({2,10,13,15} : Finset (Fin 16)))) →
    (¬ (a ∈ ({3,12,14,15} : Finset (Fin 16)) ∧ b ∈ ({3,12,14,15} : Finset (Fin 16)))) →
    2^a.val + 2^b.val ∈ vertexMasks := by
  intro a b hab h0 h1 h2 h3 h4 h5 h6 h7
  fin_cases a <;> fin_cases b <;> simp_all [vertexMasks, Fin.ext_iff]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_pairs (a b : Fin 16) (hab : a ≠ b)
    (hg : ∀ s ∈ stars, (({a,b} : Finset (Fin 16)) ∩ s).card ≤ 1) :
    code {a,b} ∈ vertexMasks.toFinset := by
  have hgood : ∀ s ∈ stars, ¬ (a ∈ s ∧ b ∈ s) := by
    intro s hs hh
    have sub : ({a,b} : Finset (Fin 16)) ⊆ {a,b} ∩ s := by
      intro t ht
      refine mem_inter.mpr ⟨ht, ?_⟩
      rcases mem_insert.mp ht with rfl | ht
      · exact hh.1
      · exact (mem_singleton.mp ht) ▸ hh.2
    have hc := Finset.card_le_card sub
    have hd := hg s hs
    rw [Finset.card_pair hab] at hc
    omega
  rw [List.mem_toFinset]
  simpa [code, Finset.sum_pair hab] using raw_pairs a b hab
    (hgood ({0,1,2,3} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({4,5,6,7} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({4,8,9,10} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({5,8,11,12} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({0,6,11,13} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({1,7,9,14} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({2,10,13,15} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({3,12,14,15} : Finset (Fin 16)) (by simp [stars]))


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem allowed_subset : allowed ⊆ vertexMasks.toFinset := by
  intro m hm
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
  rcases mem_union.mp hs with hs | hs
  · exact checked_stars s hs
  · obtain ⟨hc,hgood⟩ := mem_filter.mp hs
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hc).2
    exact checked_pairs a b hab hgood
end PlaneGeometry
end

section
namespace PlaneBitEnum

def code (S : Finset Nat) : Nat := ∑ i ∈ S, 2^i

def enumerate (rows : List Nat) (coord : Nat → Nat) (compatible : Nat → Nat → Bool) :
    Nat → Nat → List Nat → List Nat
  | 0, r, _ => if r = 0 then [0] else []
  | fuel+1, r, chosen => if r = 0 then [0] else
    rows.flatMap fun b =>
      if (coord b).testBit r.log2 && (coord b &&& r == coord b) && chosen.all (compatible b) then
        (enumerate rows coord compatible fuel (r ^^^ coord b) (b::chosen)).map (2^b + ·)
      else []

theorem complete {rows : List Nat} {coord : Nat → Nat} {compatible : Nat → Nat → Bool}
    {fuel r : Nat} {chosen : List Nat} {S : Finset Nat}
    (allowed : ∀ b ∈ S, b ∈ rows)
    (nonzero : ∀ b ∈ S, coord b ≠ 0)
    (cover : ∀ i, r.testBit i = true ↔ ∃ b ∈ S, (coord b).testBit i = true)
    (unique : ∀ b ∈ S, ∀ c ∈ S, ∀ i, (coord b).testBit i = true → (coord c).testBit i = true → b = c)
    (past : ∀ b ∈ S, ∀ c ∈ chosen, compatible b c = true)
    (pairs : (S : Set Nat).Pairwise (fun b c => compatible b c = true))
    (budget : S.card ≤ fuel) : code S ∈ enumerate rows coord compatible fuel r chosen := by
  induction fuel generalizing r S chosen with
  | zero =>
    have empty : S=∅ := Finset.card_eq_zero.mp (by omega)
    have hr : r=0 := by
      by_contra hn
      simpa [empty] using (cover r.log2).mp (Nat.testBit_log2 hn)
    simp [enumerate,code,empty,hr]
  | succ fuel ih =>
    by_cases zero : r=0
    · have empty : S=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        have hit := (cover (coord b).log2).mpr ⟨b,hb,Nat.testBit_log2 (nonzero b hb)⟩
        simp [zero] at hit
      simp [enumerate,zero,empty,code]
    obtain ⟨b,hb,pivot⟩ := (cover r.log2).mp (Nat.testBit_log2 zero)
    have within : coord b &&& r = coord b := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      cases hi : (coord b).testBit i with
      | false => rfl
      | true => simp [(cover i).mpr ⟨b,hb,hi⟩]
    have reduced : ∀ i, (r ^^^ coord b).testBit i = true ↔
        ∃ c ∈ S.erase b, (coord c).testBit i = true := by
      intro i
      rw [Nat.testBit_xor]
      by_cases bit : (coord b).testBit i = true
      · have used := (cover i).mpr ⟨b,hb,bit⟩
        simp only [bit,used,Bool.xor_self,Bool.false_eq_true,false_iff]
        rintro ⟨c,hc,hit⟩
        exact (Finset.mem_erase.mp hc).1 (unique c (Finset.mem_of_mem_erase hc) b hb i hit bit)
      · have off : (coord b).testBit i = false := Bool.eq_false_iff.mpr bit
        simp only [off,Bool.xor_false,cover i]
        constructor
        · rintro ⟨c,hc,hit⟩
          exact ⟨c,Finset.mem_erase.mpr ⟨fun eq => bit (eq ▸ hit),hc⟩,hit⟩
        · rintro ⟨c,hc,hit⟩
          exact ⟨c,Finset.mem_of_mem_erase hc,hit⟩
    have tail := ih
      (fun c hc => allowed c (Finset.mem_of_mem_erase hc))
      (fun c hc => nonzero c (Finset.mem_of_mem_erase hc)) reduced
      (fun c hc d hd => unique c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd))
      (by
        intro c hc d hd
        obtain ⟨hne,hcS⟩ := Finset.mem_erase.mp hc
        rcases List.mem_cons.mp hd with rfl|hd
        · exact pairs hcS hb hne
        · exact past c hcS d hd)
      (pairs.mono (Finset.erase_subset _ _))
      (by rw [Finset.card_erase_of_mem hb]; omega)
    rw [enumerate,if_neg zero]
    apply List.mem_flatMap.mpr
    refine ⟨b,allowed b hb,?_⟩
    have pc : chosen.all (compatible b) = true := List.all_eq_true.mpr (past b hb)
    simp only [pivot,within,beq_self_eq_true,pc,Bool.and_self,if_true]
    apply List.mem_map.mpr
    refine ⟨code (S.erase b),tail,?_⟩
    simpa [code,Nat.add_comm] using Finset.sum_erase_add S (fun i=>2^i) hb
end PlaneBitEnum
end

section
namespace PlaneBitCandidates
open Finset PlaneGeometry
def coord (i : Nat) : Nat := rightMasks[i]!
def links : List Nat := [4722366482869645212670,4722366482869645213695,4648579471390434787323,4722366482869645213695,4722366482869645213695,4722366482869645209567,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645212670,4722366482869645213695,4722366482869645209567,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4648561439397591777275,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4722366482869645213695,4722366482869645213695,3541701678657752268799,4722366482869645213695,4722348450876802072575,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,2360894439312624451583,4722348450876802072575,4055973314422888071163,4722366412432147939327,4722366482869645213695,4722366482869645213695,2360894439312624451583,3541701678657752268799,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722348450876802072575,4722366482869645213695,3541701678657752268799,4722366482869645213695,2360894439312624451583,4722366482869645213695,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4648579471390434787323,4722366482869645213695,4722366482869645213695,4129760290717726408703,3541701678657752268799,2360894439312624451583]
def compatible (i j : Nat) : Bool := (links[i]!).testBit j
def available : Nat → List Nat
  | 15 => [18,19,23,24,28,30,34,35,36,37,41,42,44,48,51,53,57,59,60,62,65,66,67,68]
  | 240 => [14,15,20,21,22,26,27,32,33,37,38,39,40,47,51,53,55,59,60,62,63,64,70,71]
  | 1808 => [4,6,7,8,9,10,11,13,31,32,33,35,38,39,40,42,46,47,50,53,54,55,57,61,62,63,64,66,67,68]
  | 6432 => [1,2,3,8,9,11,12,13,20,21,22,24,25,26,27,30,46,47,48,52,54,55,58,60,62,63,64,65,67,68]
  | 10305 => [1,3,6,7,13,15,16,19,21,22,23,26,27,28,30,39,40,41,43,44,55,56,57,59,60,64,65,68,69,70]
  | 17026 => [3,4,6,7,9,14,16,18,25,27,28,29,32,33,34,37,38,40,41,42,47,48,49,51,53,63,65,67,69,71]
  | 41988 => [1,3,4,5,7,8,11,13,14,15,18,19,20,22,23,24,33,34,35,36,38,39,41,42,43,56,57,58,59,61]
  | 53256 => [0,1,2,4,6,8,9,11,14,15,18,19,20,21,23,24,26,28,29,30,31,32,34,35,37,48,49,50,51,52]
  | _ => []
def generated (s : Nat) : List Nat := PlaneBitEnum.enumerate (available s) coord compatible 6 (65535 ^^^ s) []
def table : Nat → List Nat
  | 15 => [37039859603148374016,37046610604543180800,37046610672205955072,37478956133622218752,38048665884254273536,38055416885649080320,41505178632881438720,41505178701340868608,41505191792660971520,74363722989958070272,74372444264666759168,74940183741188276224,74940196900967809024,74942151832658509824,74948905015896965120,78398664582082330624,78398664649745104896,78398679923705511936,147718366982354501632,147720321846382428160,147720337188005609472,148150712443770765312,148159420559496577024,148729128127488327680,148735881310726782976,152185640876115492864,152185640944574922752,152185656217738674176,295292319572030652416,295294274503721353216,295724651873667383296,295724651942126813184,295733373148376072192,296303082899008126976,296309833900402933760,299759593465791643648,299759593534251073536,299759608807414824960]
  | 240 => [9261653320886386688,9268408170571661312,9799974213843419136,9808839992779210752,9808839997072080896,10378545895330283520,10378545899623153664,10385300745015558144,10385300749308428288,13835059292236972032,18485025082863255552,18491780207426420736,19023345975820288000,19023346800452960256,19032212029697949696,19601917657307152384,19601917661600022528,19601918486232694784,19608672781870317568,19608672786163187712,23058431329091731456,1180627790664235515904,1180627790939113406464,1180629901597778903040,1180636656722342068224,1181168222486443065344,1181744683238679412736,1181744683513557303296,1185203307015145816064,1185203307290023706624,1185203307844007378944,2361221522306604466176,2361221522581546336256,2361228277431167631360,2361228277431231610880,2361759843199561498624,2361759844024194170880,2362336303951797846016,2362336304226675736576,2362336304776430518272,2365794927728264249344,2365794928003142139904,2365794928552832942080,2365794928552896921600]
  | 1808 => [9259475635024167040,9260531133974577280,9268408067488219520,9367558727546176512,9367561996016295936,9367628546534539776,9367629096290353408,9368613678888256512,9368613683183223296,9368614226496586752,9368614232939036928,9376494426332865024,9376494428480348416,11529289812859166784,11530341495731126912,11530341495731127360,11530342045486940544,11538222245323219264,13835058639397716608,13835058639397717056,13835059189153530240,13835062455476166720,18464903642113638464,18465888774467354752,18465888778762321984,18473765705833513600,18473765705833514048,18482918040623120400,18483903177271803920,18491780104342995984,18591000308511408640,18591004401615243264,18591985440865125376,18591985445160092160,18599866465335118848,18599866469630085632,20752732218458114112,20753713257707995776,20753713257707996224,20753714082341717008,20761594282177989248,20761594282177989696,20761594282177995280,23058430401374585472,23058430401374585920,23058431226008306704,23058434494478420096,23058434494478426128,23058434498773387328,73805062195963233280,73805065464433352704,73805132014951596544,73805132564707410176,73806117147305313280,73806117151600280064,73806117701356093696,73813997896897405184,73823075769838994432,73823079867237795840,73823146138583171328,73823150229539522560,73824131268789404672,73824131275231854848,73832012293259398144,73832012299701848320,76092889947673993728,76092890772307708928,76092960591296072192,76092961141051885824,78398662590290993664,78398662592438477056,78398662867316378624,78398662871611345408,78398663414924708864,78398663421367159040,147592038490801438848,147592108309789802560,147593093442143518848,147593093446438486080,147610052064677200000,147610122708299284496,147611107563627610240,147611107844947968016,147618988588097603712,147618988588097609744,147718138425669328896,147718139254598010880,147718209069291407360,147718209616899737600,149879866242512199744,149879867067145914496,149879867067145920528,149879936886134278208,152185638885129199680,152185639162154584192,152185639162154590224,152185639166449551424,152185639709762914432,152185639709762920464,295165994348947964032,295165994353242931264,295174926781412016512,295174926785706983744,295184008751752413200,295184079114054139920,295192941177774015504,295192941184216465680,295292091015345734656,295292091019640701440,295292161381942428160,295292161384089911552,297453818832188605056,297453818832188605504,297453819656822326288,297453889200932782400,297453889475810689552,297453890025566503184,299759591474805604992,299759591474805605440,299759591476953088384,299759591481248055616,299759591751830995984,299759591756125962768,299759592299439326224,299759592305881776400]
  | 6432 => [9259471203708436488,9259541572452614146,9259682308934344704,9259682309928386816,9263904434574852360,9511672782826504200,9511672782828601348,9511743151570681858,9511883888052412416,9511883888054505472,9516106012700971016,9516106012700975108,9516106012768079874,10376363910222581768,10376363910222585860,10376434278966759426,10376575016440439040,10376575016442532096,10380797141088997640,10380797141089001732,10380797141089001986,13835058055366053896,13835058055366057988,13835058055433162754,13835058056358002952,13835058056360100100,13835058056360100354,18464899210797907972,18465039947346743296,18465039948273680896,18469262072920146440,18483054345755566080,18483054345856223232,18735115188424409092,18735255924873633792,18735255924875726848,18735255924973244416,18735255924974290944,18739478049522192392,18739478049522196484,18739478049622853636,19599806315821533188,19599947053294166528,19599947053297306112,19604169177943771656,23058430092187275272,23058430092187279364,23058430092287936516,23058430093211730440,36911572914823761920,36911572915750699520,36911643283500830720,36911643284492779776,36916006145623073280,36916006145690177792,36929587313333241856,36929657682010310656,36929657683001213184,36934020544099000576,36934020544199657728,37181788892450263040,37181788892451309568,37181859261127331840,37181859261128378368,38046480020771185152,38046480020774324736,38046550389515358464,38046550389516404992,41505174165882151168,41505174165884244224,41505174165914657280,41505174165917796864,41505174165981761792,41505174165982808320,147592037358005911560,147592037358008008708,147592107726750089218,147592248463231819776,147592248463233912832,147596470587880378376,147596470587880382468,147596470587947487234,147610051756514344968,147610122125258522626,147610262861740253184,147610262861743392768,147614484986356310018,147614484986389858312,147614484986456967170,148726944463028490248,148726944463028494340,148726944463029536776,148726944463031633924,148727014831772667906,148727014831773714434,152185638608139460610,152185638608141553666,152185638608171962376,152185638608171966468,152185638608173008904,152185638608175106052,152185638608239071234,152185638608240117762,295165989946757480452,295166060315434549252,295166201052910322176,295166201052975333632,295170423177556787720,295170423177623896324,295170423177623896578,295184074713910476802,295184215451386249472,295184215451483767040,295188437576032715016,295436205924383981572,295436276293028544514,295436276293061050372,296300897052704899592,296300967421449076996,296300967421449077250,299759591197815865608,299759591197817962756,299759591197817963010,299759591197848371720,299759591197915480324,299759591197915480578]
  | 10305 => [18482775069894901760,18482775070024925184,18482790463183519752,18518802767402237952,18518802767532261376,18518810463983173632,18518810464113197056,18518819260068266048,18518819260202033152,18518819261007331456,18590861460945502208,18590861461886664704,18590876855045259272,19023205926606733320,19023207025306771456,19023207026112069760,19023207026114166848,19023213622376529928,19023222419272761416,19599666677836939272,19599667777342275712,19599667777344372800,19599667777348116480,19599674374417874952,19599683170502967368,36929517494337011712,36929517494467035136,36929525740673728512,36929525740803751936,36929534536691744896,36929534536892588032,36929534537697886336,37037603885387612160,37037603886328774656,37037604435078414336,37037604436084555776,37037612131659350016,37037612131724328960,37037620927748186112,37469949449748881408,37469949450554179712,37469949450556276800,37469949999309660160,37469957695884755072,37469957695886852160,37469966491975688256,38046410201784385664,38046410201786482752,38046410201790226432,38046410751546007552,38046418448121102464,38046418448123199552,38046427244212035648,295183936175537684480,295183936175667707904,295183951568826302472,295219963323289239552,295219963323419262976,295219963873045020672,295219963873175044096,295219980365643972736,295219980365711048768,295292022566523305984,295292022566588284928,295292037959681900552,295292037959749009410,295724366481682595848,295724367031243374600,295724367031310483458,295724367031440506882,295724368130748711040,295724368130750808128,295724383523909402696,295724383523976511554,296300827233723940872,296300827783479721992,296300828882985058432,296300828882987155520,296300844276145750088,296300844276145782914,590331839706562560008,590331841354823376896,590331847951893135368,590331847951960244226,590331847952090267650,590331856748179103746,590331856748984402050,590367868502769934336,590367868503575232640,590367868503577329728,590367869052330713088,590367876748905808000,590367876748907905088,590367885544996741184,590439926097613160456,590439926647371071490,590439927745873977344,590439934342943735816,590439934343010844674,591448732962832523266,591448740659407618178,591448740659409715266,591448749455498551362,1180627650064455041032,1180627651713521156224,1180627651713721999360,1180627651714527297664,1180627658310791757832,1180735736456316780552,1180735737005066420232,1180735737005133529090,1180735737006072561672,1180735738104577597440,1180735744701647355912,1180735744701714464770,1181168082020544282696,1181168082569494798338,1181168082570300096642,1181168083668805099584,1181168090265874858056,1181168090265941966914,1181744542771774488648,1181744543321530302594,1181744544421041446976,1181744551018111205448,1181744551018111238274]
  | 17026 => [9223513891303325696,9223514977930051584,9223515110805602368,9223517189838012416,9223654620201746432,9223654748782329984,9223657918736433152,9223658047317016704,9223936103634173952,9223936223759040520,9223937190260899840,9223937194958323712,9223939402168860672,9223939522293727240,9225624953896829056,9225626040523554944,9225626044550087168,9225626044818522176,9225626173130670720,9225628239278374920,9225628252029059136,9225628372153925704,9232379240673181704,9232379253423865920,9232379253826322560,9232379373548732488,36893629164349030400,36893629297224581184,36893630121858301968,36893633287517388800,36893633420392939584,36893633420392988688,36894051376679878656,36894051381377302528,36894052205507903488,36894052206010974208,36894055499848237056,36895740226942533760,36895740230969065984,36895740231237500992,36895740359549649536,36895741055871221776,36895744349607821440,36895744349708484624,36895744353902788672,36902495351002628224,36902495351103291408,36902495351505698944,36902495355297595456,36902495355532231168,36902495355800666176,36902495355800715280,36902495484112814720,147574093619491045376,147574094444124717056,147574095530751442944,147574095663626993728,147574095663627042832,147574234348389466112,147574234476970049664,147574235173023137792,147574235301603721344,147574515831821893632,147574515951946760200,147574516656455565312,147574516776580431880,147574517743082291200,147576204668931407880,147576204681682092096,147576204801806958664,147576205506215149696,147576205506315812880,147576205626440679448,147576206592841875584,147576206592942538768,147576206597136842816,147582959793494573064,147582959806245257280,147582959806245306384,147582959926370123848,147582959926370172952,590295951388520219136,590295951388788654144,590295952213422374928,590295953300049100816,590295953432656216592,590295955511453941824,590296092113392107648,590296092117418639872,590296092117687074880,590296092245999223424,590296092942320795664,590296096236057395328,590296096236158058512,590296096240352362560,590296373588368818184,590296373600851067392,590296373720975933960,590296375516305818112,590296377711034105864,590304817562792230936,590304817575173816960,590304817575274480144,590304817695399346712,2361183384371368034368,2361183384371602670080,2361183384371871105088,2361183384371871154192,2361183523184811704384,2361183523185214161024,2361183524009344761984,2361183524009445425168,2361183524009847832704,2361183527307980062784,2361183527307980111888,2361185493509782635016,2361185493510051070024,2361185494334684790808,2361185495433693102720,2361185495433793765904,2361185497632716357704,2361192248634111164488,2361192248634345800200,2361192248634614235208,2361192248634614284312]
  | 41988 => [72057877514682624,72057877523071008,72057903280029728,72057903292383360,72057937635581984,72057937635836288,72058152392329216,72058152400977936,72058178154791040,72058178157936656,72058178170273920,72058212513482880,72058212513488912,72062000675946528,72062000682797056,72062026445258880,72062026448388128,72062026448404496,72062060803940384,72062060803950720,72062060803956752,72066398722195488,72066398729289984,72066398737678368,72066398737694736,72066458850443648,144115471560998914,144115480138350848,144115480150450176,144115497317957634,144115497330311176,144115531673509890,144115531673764104,144115755012857856,144115755015997440,144115755028340736,144115772192718856,144115772208201736,144115806551410696,144117395690619136,144117395705858048,144117421463060736,144117455818612992,144119594713874434,144119603303325696,144119603306465280,144119620483186696,144119620486316034,144119654841868290,144119654841878536,144123992760123394,144123992775606274,144124001352958208,144124052888371464,288230659628466178,288230668214206496,288230668217917440,288230685397778440,288230719749619752,288230719749619842,288230943088967808,288230943092113424,288230943095808000,288230960275669000,288230994627526680,288232583766474784,288232583773325312,288232609535787136,288232609538916384,288232609538932752,288232643894468640,288232643894478976,288232643894485008,576461044369596672,576461044377985056,576461061549457672,576461061557846056,576461061557846146,576461319255885952,576461319255891984,576461336435752984,576462959925004544,576462959933392928,576462985687466368,576462985690611984,576463020046158208,576463020046164240,576465158948259842,576465167530860576,576465167534000160,576465184710721576,576465184710721666,576465184713867282,576465219069413416,576465219069413506,576465219069419538,576469557003157522,576469565577363840,576469565580509456,576469617115922712,2305843284100259842,2305843284100514056,2305843284108902440,2305843284108902530,2305843558978160648,2305843558986809368,2305845208238268448,2305845208238522752,2305845208241408032,2305845208241668368,2305845208245362944,2305845208253751328,2305845208253761664,2305845208253767696,2305847407261777960,2305847407261778050,2305847407264923666,2305847407268618242,2305847407268628488,2305851805308026920,2305851805308027010,2305851805311172626,2305851805315121416,2305851805323509800,2305851805323509890,2305851805323526168]
  | 53256 => [281477394203136,281477394991104,281477662638144,281477663686672,281478199246912,281478200295440,281478206341632,281478214729792,281479347439616,281479356088336,281479541686528,281479556925440,281479816972288,281480353825024,281480362229776,281509404868672,281509405917200,281509411963392,281509420351552,281509605966336,281509606998272,281509874401344,281509875449872,281612417237312,281612418285840,281612424088064,281612432476224,562952639348740,562952640397313,562953175957508,562953177006081,562953191440388,562954332798977,562954786832386,562955323441154,562955338924034,562955338940417,562967201972736,562967202760704,562967672293376,562968208114176,562968209146112,562984381579268,562984382627841,562984397062148,562984851111940,562984852144130,562984852160513,563087393947908,563087393948162,563087394736130,563087394996481,563087409186820,1125902324072452,1125902325121025,1125902339555332,1125904277569537,1125904471556098,1125904487038978,1125904487055361,1125917155131456,1125917156179984,1125917162226176,1125917170614336,1125917356229120,1125917357261056,1126037347106882,1126037348155410,1126037354201348,1126037354201602,1126037354217985,1126037362589762,1126037362606100,1126037362606145,2251802246383620,2251802506430468,2251803043299841,2251803051687956,2251803051688001,2251804393867266,2251804653914114,2251805190783233,2251805199171602,2251817069054464,2251817077442624,2251817264089344,2251818068345152,2251818069393680,2251834248921601,2251834257309716,2251834257309761,2251834442907908,2251834442908162,2251834443956481,2251834711343170,2251834712391698,2251937261029636,2251937261029890,2251937269418050,4503602043553796,4503602043814401,4503602312249364,4503602312249409,4503602848858132,4503602848858177,4503604191037442,4503604191297793,4503604459733010,4503604996341778,4503616874612800,4503616874873360,4503617075710464,4503617344145472,4503617880998208,4503617881014800,4503634054479892,4503634054479937,4503634255560964,4503634255561218,4503634255577601,4503634523996226,4503634524012564,4503634524012609,4503737066588226,4503737066848532,4503737066848577,4503737066848786]
  | _ => []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check15 : (generated 15).all (fun v => decide (v ∈ table 15)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check240 : (generated 240).all (fun v => decide (v ∈ table 240)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check1808 : (generated 1808).all (fun v => decide (v ∈ table 1808)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check6432 : (generated 6432).all (fun v => decide (v ∈ table 6432)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check10305 : (generated 10305).all (fun v => decide (v ∈ table 10305)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check17026 : (generated 17026).all (fun v => decide (v ∈ table 17026)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check41988 : (generated 41988).all (fun v => decide (v ∈ table 41988)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check53256 : (generated 53256).all (fun v => decide (v ∈ table 53256)) = true := by decide +kernel

theorem checked {s : Nat} (hs : s ∈ starList) :
    (generated s).all (fun v => decide (v ∈ table s)) = true := by
  simp [starList] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check15
  · exact check240
  · exact check1808
  · exact check6432
  · exact check10305
  · exact check17026
  · exact check41988
  · exact check53256

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem roundtrip : ∀ v ∈ rightMasks, coord (rightMasks.idxOf v) = v ∧ rightMasks.idxOf v < 72 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem inverse : ∀ i ∈ range 72, rightMasks.idxOf (coord i) = i := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem coord_nonzero : ∀ i ∈ range 72, coord i ≠ 0 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem compatible_eq : ∀ i ∈ range 72, ∀ j ∈ range 72,
    compatible i j = PlaneGeometry.compatible (coord i) (coord j) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem available_iff : ∀ s ∈ starList, ∀ i ∈ range 72,
    i ∈ available s ↔ Disjoint (coords (coord i)) (coords s) ∧ PlaneGeometry.compatible (coord i) s = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem only_right : ∀ s ∈ starList, ∀ v ∈ vertexMasks,
    v ≠ s → Disjoint (coords v) (coords s) → PlaneGeometry.compatible v s = true → v ∈ rightMasks := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem star_eq : starList.toFinset = starMasks := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem full_coords : coords 65535 = range 16 := by decide +kernel

def encode (B : Finset Nat) : Nat := PlaneBitEnum.code (B.image rightMasks.idxOf)

theorem code_bit (S : Finset Nat) (i : Nat) : (PlaneBitEnum.code S).testBit i = true ↔ i ∈ S := by
  rw [←Nat.mem_bitIndices,←List.mem_toFinset]
  rw [PlaneBitEnum.code,Finset.toFinset_bitIndices_sum_two_pow]

theorem bit_coords (v i : Nat) : v.testBit i = true ↔ i ∈ coords v := by
  simp [coords]

/-- Every compatible, star-containing exact coordinate partition is certified by the numeric table. -/
theorem represented {B : Finset Nat} {s : Nat}
    (hs : s ∈ starMasks) (hsB : s ∈ B) (ha : B ⊆ vertexMasks.toFinset)
    (hu : B.biUnion coords = range 16)
    (hd : (B : Set Nat).Pairwise (fun v w => Disjoint (coords v) (coords w)))
    (hc : (B : Set Nat).Pairwise (fun v w => PlaneGeometry.compatible v w = true))
    (hb : B.card ≤ 7) : encode (B.erase s) ∈ table s := by
  have hslist : s ∈ starList := by
    rw [←List.mem_toFinset,star_eq]
    exact hs
  have right {v : Nat} (hv : v ∈ B.erase s) : v ∈ rightMasks := by
    obtain ⟨hne,hvB⟩ := mem_erase.mp hv
    exact only_right s hslist v (List.mem_toFinset.mp (ha hvB)) hne (hd hvB hsB hne) (hc hvB hsB hne)
  have inj : Set.InjOn rightMasks.idxOf (B.erase s : Set Nat) := by
    intro v hv w hw e
    have ev := (roundtrip v (right hv)).1
    have ew := (roundtrip w (right hw)).1
    exact ev.symm.trans ((congrArg coord e).trans ew)
  have coverAll (i : Nat) : (65535 : Nat).testBit i = true ↔ ∃ v ∈ B, v.testBit i = true := by
    rw [bit_coords,full_coords,←hu,mem_biUnion]
    simp only [←bit_coords]
  have unique : ∀ v ∈ B, ∀ w ∈ B, ∀ i, v.testBit i = true → w.testBit i = true → v=w := by
    intro v hv w hw i vi wi
    by_contra ne
    exact disjoint_left.mp (hd hv hw ne) ((bit_coords _ _).mp vi) ((bit_coords _ _).mp wi)
  have reduced (i : Nat) : (65535 ^^^ s).testBit i = true ↔ ∃ v ∈ B.erase s, v.testBit i = true := by
    rw [Nat.testBit_xor]
    by_cases bit : s.testBit i = true
    · have used := (coverAll i).mpr ⟨s,hsB,bit⟩
      simp only [bit,used,Bool.xor_self,Bool.false_eq_true,false_iff]
      rintro ⟨v,hv,hit⟩
      exact (mem_erase.mp hv).1 (unique v (mem_of_mem_erase hv) s hsB i hit bit)
    · have off : s.testBit i = false := Bool.eq_false_iff.mpr bit
      simp only [off,Bool.xor_false,coverAll i]
      constructor
      · rintro ⟨v,hv,hit⟩
        exact ⟨v,mem_erase.mpr ⟨fun eq => bit (eq ▸ hit),hv⟩,hit⟩
      · rintro ⟨v,hv,hit⟩
        exact ⟨v,mem_of_mem_erase hv,hit⟩
  have found : encode (B.erase s) ∈ generated s := by
    apply PlaneBitEnum.complete
    · intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      rw [available_iff s hslist _ (mem_range.mpr (roundtrip v (right hv)).2), (roundtrip v (right hv)).1]
      obtain ⟨hne,hvB⟩ := mem_erase.mp hv
      exact ⟨hd hvB hsB hne,hc hvB hsB hne⟩
    · intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact coord_nonzero _ (mem_range.mpr (roundtrip v (right hv)).2)
    · intro j
      rw [reduced]
      constructor
      · rintro ⟨v,hv,hit⟩
        exact ⟨rightMasks.idxOf v,mem_image_of_mem _ hv,by simpa [(roundtrip v (right hv)).1] using hit⟩
      · rintro ⟨i,hi,hit⟩
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
        exact ⟨v,hv,by simpa [(roundtrip v (right hv)).1] using hit⟩
    · intro i hi j hj z hit hit'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
      rw [(roundtrip v (right hv)).1] at hit
      rw [(roundtrip w (right hw)).1] at hit'
      exact congrArg rightMasks.idxOf (unique v (mem_of_mem_erase hv) w (mem_of_mem_erase hw) z hit hit')
    · simp
    · intro i hi j hj ne
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
      rw [compatible_eq _ (mem_range.mpr (roundtrip v (right hv)).2) _ (mem_range.mpr (roundtrip w (right hw)).2),
        (roundtrip v (right hv)).1,(roundtrip w (right hw)).1]
      exact hc (mem_of_mem_erase hv) (mem_of_mem_erase hw) (fun e => ne (congrArg rightMasks.idxOf e))
    · rw [card_image_of_injOn inj,card_erase_of_mem hsB]
      omega
  exact decide_eq_true_eq.mp (List.all_eq_true.mp (checked hslist) _ found)

/-- The indexed-set encoding agrees with the original72-coordinate summation interface. -/
theorem encoding_eq {B : Finset Nat} (hb : ∀ v ∈ B, v ∈ rightMasks) :
    encode B = ∑ i ∈ range rightMasks.length, if rightMasks[i]! ∈ B then 2^i else 0 := by
  have image : B.image rightMasks.idxOf = (range 72).filter (fun i => coord i ∈ B) := by
    ext i
    constructor
    · intro hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (roundtrip v (hb v hv)).2,by simpa [(roundtrip v (hb v hv)).1]⟩
    · intro hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      exact mem_image.mpr ⟨coord i,hv,inverse i hi⟩
  rw [encode,PlaneBitEnum.code,image,sum_filter]
  rfl

end PlaneBitCandidates
end

section
namespace PlaneCandidates
open Finset PlaneGeometry

def rightList : List Nat := PlaneGeometry.rightMasks
def starList : List Nat := PlaneGeometry.starList
def table : Nat → List Nat := PlaneBitCandidates.table
def compatible (v w : Nat) : Bool := PlaneGeometry.compatible v w
def encode (b : Finset Nat) : Nat :=
  ∑ i ∈ range rightList.length, if rightList[i]! ∈ b then 2^i else 0

theorem starList_eq : starList.toFinset = starMasks := PlaneBitCandidates.star_eq

theorem represented {B : Finset Nat} {s : Nat}
    (hs : s ∈ starMasks) (hsB : s ∈ B) (ha : B ⊆ allowed)
    (hu : B.biUnion coords = range 16)
    (hd : (B : Set Nat).Pairwise (fun v w => Disjoint (coords v) (coords w)))
    (hc : (B : Set Nat).Pairwise (fun v w => PlaneGeometry.compatible v w = true))
    (hb : B.card ≤ 7) : encode (B.erase s) ∈ table s := by
  have hslist : s ∈ PlaneGeometry.starList := by
    rw [←List.mem_toFinset,PlaneBitCandidates.star_eq]
    exact hs
  have subset : B ⊆ vertexMasks.toFinset := ha.trans allowed_subset
  have right : ∀ v ∈ B.erase s, v ∈ rightMasks := by
    intro v hv
    obtain ⟨hne,hvB⟩ := mem_erase.mp hv
    exact PlaneBitCandidates.only_right s hslist v (List.mem_toFinset.mp (subset hvB)) hne
      (hd hvB hsB hne) (hc hvB hsB hne)
  have h := PlaneBitCandidates.represented hs hsB subset hu hd hc hb
  rw [PlaneBitCandidates.encoding_eq right] at h
  exact h

end PlaneCandidates
end

section
namespace PlaneLocal

/-- Partition the required neighbours of a star. Choosing the highest outstanding
bit fixes the order of the chosen blocks. Each move removes all neighbours in one block. -/
def plans (rows : List ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, r => if r = 0 then [[]] else []
  | fuel + 1, r =>
    if r = 0 then [[]] else
      rows.flatMap fun b =>
        if b.testBit r.log2 && (b &&& r == b) then
          (plans rows fuel (r ^^^ b)).map (b :: ·)
        else []

/-- Disjoint masks covering the required neighbours give an enumerated plan. -/
theorem plans_complete {rows : List ℕ} {fuel r : ℕ} {S : Finset ℕ}
    (allowed : ∀ b ∈ S, b ∈ rows)
    (cover : ∀ i, r.testBit i = true ↔ ∃ b ∈ S, b.testBit i = true)
    (unique : ∀ b ∈ S, ∀ c ∈ S, ∀ i, b.testBit i = true → c.testBit i = true → b = c)
    (budget : S.card ≤ fuel) :
    ∃ l ∈ plans rows fuel r, ∀ b ∈ l, b ∈ S := by
  induction fuel generalizing r S with
  | zero =>
    have empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hr : r = 0 := by
      by_contra hn
      simpa [empty] using (cover r.log2).mp (Nat.testBit_log2 hn)
    exact ⟨[], by simp [plans, hr], by simp⟩
  | succ fuel ih =>
    by_cases zero : r = 0
    · exact ⟨[], by simp [plans, zero], by simp⟩
    obtain ⟨b, hb, pivot⟩ := (cover r.log2).mp (Nat.testBit_log2 zero)
    have within : b &&& r = b := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      cases hi : b.testBit i with
      | false => rfl
      | true => simp [(cover i).mpr ⟨b, hb, hi⟩]
    have reduced : ∀ i, (r ^^^ b).testBit i = true ↔
        ∃ c ∈ S.erase b, c.testBit i = true := by
      intro i
      rw [Nat.testBit_xor]
      by_cases bit : b.testBit i = true
      · have used := (cover i).mpr ⟨b, hb, bit⟩
        simp only [bit, used, Bool.xor_self, Bool.false_eq_true, false_iff]
        rintro ⟨c, hc, hit⟩
        exact (Finset.mem_erase.mp hc).1 (unique c (Finset.mem_erase.mp hc).2 b hb i hit bit)
      · have off : b.testBit i = false := Bool.eq_false_iff.mpr bit
        simp only [off, Bool.xor_false, cover i]
        constructor
        · rintro ⟨c, hc, hit⟩
          exact ⟨c, Finset.mem_erase.mpr ⟨fun eq => bit (eq ▸ hit), hc⟩, hit⟩
        · rintro ⟨c, hc, hit⟩
          exact ⟨c, Finset.mem_of_mem_erase hc, hit⟩
    obtain ⟨l, hl, members⟩ := ih
      (fun c hc => allowed c (Finset.mem_of_mem_erase hc)) reduced
      (fun c hc d hd => unique c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd))
      (by rw [Finset.card_erase_of_mem hb]; omega)
    refine ⟨b :: l, ?_, ?_⟩
    · rw [plans, if_neg zero]
      apply List.mem_flatMap.mpr
      refine ⟨b, allowed b hb, ?_⟩
      simp only [pivot, within, beq_self_eq_true, Bool.and_self, if_true]
      exact List.mem_map.mpr ⟨l, hl, rfl⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | mem
      · exact hb
      · exact Finset.mem_of_mem_erase (members c mem)

end PlaneLocal
end

section
namespace PlaneTables

/-- Right-hand neighbours still to cover after the seeded blocks. -/
def need : Nat → Nat
  | 15 => 559899070597067177984
  | 240 => 3575833477146389561344
  | 1808 => 551304988162655268816
  | 6432 => 513397339303896431374
  | 10305 => 2123357182550770032842
  | 17026 => 3145182116868901913304
  | 41988 => 3386723266459396538
  | 53256 => 8725921674349399
  | _ => 0

def plans (s : Nat) : List (List Nat) :=
  PlaneLocal.plans (PlaneCandidates.table s) 111 (need s)

end PlaneTables
end

section
namespace PlaneExtract
open Finset PlaneGeometry
open PlaneTables (need)
open PlaneCandidates (rightList encode)

theorem encode_bit (b : Finset ℕ) (i : ℕ) :
    (encode b).testBit i = true ↔ i < rightList.length ∧ rightList[i]! ∈ b := by
  let indices := (Finset.range rightList.length).filter fun j => rightList[j]! ∈ b
  have h : encode b = ∑ j ∈ indices, (2 : Nat)^j := by
    unfold encode indices
    rw [Finset.sum_filter]
  rw [h, ←Nat.mem_bitIndices, ←List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  simp [indices]

def right (i : ℕ) := rightList[i]!
def required (s w : ℕ) : Prop :=
  Disjoint (coords s) (coords w) ∧ ∀ b ∈ seed, ¬ (s ∈ b ∧ w ∈ b)

private instance (s w : ℕ) : Decidable (required s w) := by unfold required; infer_instance

set_option maxRecDepth 4000 in
private theorem need_bits : ∀ s ∈ PlaneCandidates.starList, ∀ i : Fin 72,
    (need s).testBit i.val = decide (required s (right i.val)) := by decide +kernel

private theorem need_small : ∀ s ∈ PlaneCandidates.starList, need s < 2^72 := by decide +kernel

private theorem neighbors (s : ℕ) (hs : s ∈ PlaneCandidates.starList) (i : ℕ) :
    (need s).testBit i = true ↔ i < 72 ∧ required s (right i) := by
  by_cases hi : i < 72
  · rw [need_bits s hs ⟨i,hi⟩]
    simp [hi]
  · have low : need s < 2 ^ i := (need_small s hs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow low, hi]

private theorem valid_pair {a b : Fin 16} {m : Nat} (ne : a ≠ b)
    (code_eq : (2 : Nat)^a.val + 2^b.val = m)
    (separate : ∀ t ∈ stars, ¬(a ∈ t ∧ b ∈ t)) : m ∈ allowed := by
  apply mem_image.mpr
  refine ⟨{a,b}, mem_union.mpr (.inr (mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _, by simp [ne]⟩, ?_⟩)), ?_⟩
  · intro t ht
    by_cases ha : a ∈ t
    · have hb : b ∉ t := fun h => separate t ht ⟨ha,h⟩
      have eq : ({a,b} ∩ t : Finset (Fin 16)) = {a} := by ext x; simp; grind
      simp [eq]
    · have sub : ({a,b} ∩ t : Finset (Fin 16)) ⊆ {b} := by
        intro x hx
        obtain ⟨hx,ht'⟩ := mem_inter.mp hx
        rcases mem_insert.mp hx with rfl | h
        · exact False.elim (ha ht')
        · exact h
      simpa using card_le_card sub
  · simpa [code, ne] using code_eq

private def starSequence : List (Finset (Fin 16)) :=
  [{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}]

private theorem separated (a b : Fin 16)
    (check : starSequence.all (fun t => decide (¬(a ∈ t ∧ b ∈ t))) = true) :
    ∀ t ∈ stars, ¬(a ∈ t ∧ b ∈ t) := by
  intro t ht
  have eq : starSequence.toFinset = stars := by decide
  rw [←eq, List.mem_toFinset] at ht
  exact of_decide_eq_true ((List.all_eq_true.mp check) t ht)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
private theorem right_allowed (i : Fin 72) : right i.val ∈ allowed := by
  fin_cases i
  · exact valid_pair (a:=0) (b:=4) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=4) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=4) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=4) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=5) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=5) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=5) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=5) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=6) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=6) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=6) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=7) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=7) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=7) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=9) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=9) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=9) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=5) (b:=9) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=9) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=5) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=4) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=9) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=10) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=4) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=9) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=10) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=4) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=5) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=8) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=9) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=12) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=4) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=5) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=8) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=10) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=11) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=13) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=4) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=5) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=8) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=9) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=11) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
private theorem distinct_types : ∀ s ∈ PlaneCandidates.starList, ∀ i : Fin 72, s ≠ right i.val := by decide +kernel
theorem different_stars : ∀ s ∈ PlaneCandidates.starList, ∀ t ∈ PlaneCandidates.starList,
    s ≠ t → ¬ required s t := by decide +kernel
theorem distinct_right : Function.Injective (fun i : Fin 72 => right i.val) := by
  intro i j
  exact (by decide +kernel : ∀ i j : Fin 72, right i.val = right j.val → i = j) i j

private theorem regStar {s : ℕ} (hs : s ∈ PlaneCandidates.starList) : s ∈ starMasks := by
  rw [←PlaneCandidates.starList_eq]
  exact List.mem_toFinset.mpr hs

private theorem star_allowed {s : ℕ} (hs : s ∈ starMasks) : s ∈ allowed := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hv, rfl⟩

def points (P : Finset (Fin 111)) (K : Cliques) (s : ℕ) :=
  P.filter fun p => s ∈ block K p ∧ block K p ∉ seed

def row (K : Cliques) (s : ℕ) (p : Fin 111) := encode ((block K p).erase s)

theorem row_bit {K : Cliques} {s i : ℕ} (hs : s ∈ PlaneCandidates.starList) (p : Fin 111) :
    (row K s p).testBit i = true ↔ i < 72 ∧ right i ∈ block K p := by
  rw [row, encode_bit]
  change (i < 72 ∧ right i ∈ (block K p).erase s) ↔ _
  constructor
  · exact fun ⟨hi,h⟩ => ⟨hi,Finset.mem_of_mem_erase h⟩
  · rintro ⟨hi,h⟩
    exact ⟨hi, Finset.mem_erase.mpr ⟨Ne.symm (distinct_types s hs ⟨i,hi⟩),h⟩⟩

/-- Every actual cover supplies one enumerated set of blocks for this star. -/
theorem extract {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K) (se : Seeded P K)
    (s : ℕ) (hs : s ∈ PlaneCandidates.starList) :
    ∃ l ∈ PlaneTables.plans s, ∀ b ∈ l, ∃ p ∈ points P K s, row K s p = b := by
  let pts := points P K s
  let blocks := pts.image (row K s)
  have hs' := regStar hs
  have describe {p} (hp : p ∈ pts) : p ∈ P ∧ s ∈ block K p ∧ block K p ∉ seed :=
    Finset.mem_filter.mp hp
  have useRow {p} (hp : p ∈ pts) : row K s p ∈ PlaneCandidates.table s := by
    obtain ⟨hpP,hsp,hn⟩ := describe hp
    apply PlaneCandidates.represented hs' hsp (block_allowed K p) (block_partition h hpP)
      (fun _ ha _ hb hab => block_disjoint h hpP ha hb hab)
      (fun _ ha _ hb hab => block_compatible h se hpP hn hab ha hb)
      (starred_block_card h hpP hs' hsp)
  have cover : ∀ i, (need s).testBit i = true ↔ ∃ b ∈ blocks, b.testBit i = true := by
    intro i
    rw [neighbors s hs]
    constructor
    · rintro ⟨hi,hd,keep⟩
      have hw : right i ∈ allowed := right_allowed ⟨i,hi⟩
      obtain ⟨p,hp,hsp,hwp,hn⟩ := pair_in_nonseed h (star_allowed hs') hw (distinct_types s hs ⟨i,hi⟩) hd keep
      exact ⟨_, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,hsp,hn⟩,rfl⟩,
        (row_bit hs p).mpr ⟨hi,hwp⟩⟩
    · rintro ⟨b,hb,bit⟩
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hpP,hsp,hn⟩ := describe hp
      obtain ⟨hi,hwp⟩ := (row_bit hs p).mp bit
      have ne := distinct_types s hs ⟨i,hi⟩
      exact ⟨hi, block_disjoint h hpP hsp hwp ne, avoid_seed h se hpP hn ne hsp hwp⟩
  have unique : ∀ b ∈ blocks, ∀ c ∈ blocks, ∀ i, b.testBit i = true → c.testBit i = true → b=c := by
    rintro b hb c hc i hit hit'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hi,hip⟩ := (row_bit hs p).mp hit
    have hiq := ((row_bit hs q).mp hit').2
    obtain ⟨hpP,hsp,-⟩ := describe hp
    obtain ⟨hqP,hsq,-⟩ := describe hq
    exact congrArg (row K s) (pair_blocks_unique h (distinct_types s hs ⟨i,hi⟩) hpP hqP hsp hip hsq hiq)
  have card : blocks.card ≤ 111 := (Finset.card_image_le).trans (Finset.card_le_univ _)
  obtain ⟨l,hl,mem⟩ := PlaneLocal.plans_complete (rows := PlaneCandidates.table s)
    (fun b hb => by obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb; exact useRow hp) cover unique card
  exact ⟨l, hl, fun b hb => Finset.mem_image.mp (mem b hb)⟩

end PlaneExtract
end

section
namespace PlaneCSP

def pairIndex (i j : Nat) : Nat := j*(j-1)/2+i

def rowPairs (r : Nat) : List Nat :=
  r.bitIndices.flatMap fun j =>
    (r.bitIndices.filter fun i => i<j).map fun i => pairIndex i j

def bitset (l : List Nat) : Nat := l.foldr (fun i acc => Nat.lor (2^i) acc) 0

def rowSignature (r : Nat) : Nat := bitset (rowPairs r)

def planSignature (plan : List Nat) : Nat := (plan.map rowSignature).foldr Nat.lor 0

theorem testBit_bitset (l : List Nat) (i : Nat) :
    (bitset l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bitset]
  | cons a l ih =>
    change ((2^a ||| bitset l).testBit i = true) ↔ i ∈ a::l
    rw [Nat.testBit_lor, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    by_cases h : a=i
    · subst a; simp
    · simp [Nat.testBit_two_pow_of_ne h, Ne.symm h]

abbrev Domains := Fin 8 → List Nat

def Feasible (D : Domains) : Prop :=
  ∃ f : Fin 8 → Nat, (∀ i, f i ∈ D i) ∧ ∀ i j, i≠j → Nat.land (f i) (f j)=0

end PlaneCSP
end

section
namespace PlaneConflict
open PlaneCSP PlaneExtract PlaneGeometry

private theorem increasing_pair {i j u v : ℕ} (ij : i < j) (jv : j < v) :
    pairIndex i j < pairIndex u v := by
  have step : j.choose 2 + i < (j+1).choose 2 := by
    rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]
    change j.choose 2 + i < j + j.choose 2
    omega
  have mono : Monotone (fun n : ℕ => n.choose 2) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Nat.choose_succ_succ' n 1]
    exact Nat.le_add_left (n.choose 2) (n.choose 1)
  have bound : (j+1).choose 2 ≤ v.choose 2 := mono (show j+1 ≤ v by omega)
  simp only [pairIndex, ←Nat.choose_two_right]
  omega

private theorem pair_unique {i j u v : ℕ} (ij : i < j) (uv : u < v)
    (e : pairIndex i j = pairIndex u v) : i = u ∧ j = v := by
  obtain h | h | h := lt_trichotomy j v
  · exact (absurd (increasing_pair (u:=u) ij h) (by omega))
  · subst v
    unfold pairIndex at e
    omega
  · exact (absurd (increasing_pair (u:=i) uv h) (by omega))

private theorem unpack {l : List Nat} {k : Nat} (bit : (planSignature l).testBit k = true) :
    ∃ r ∈ l, ∃ i j, i < j ∧ r.testBit i = true ∧ r.testBit j = true ∧ pairIndex i j = k := by
  induction l with
  | nil => simp [planSignature] at bit
  | cons r t ih =>
    change (rowSignature r ||| planSignature t).testBit k = true at bit
    rw [Nat.testBit_lor, Bool.or_eq_true] at bit
    rcases bit with head | tail
    · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp ((testBit_bitset _ _).mp head)
      obtain ⟨i,hi,e⟩ := List.mem_map.mp hm
      obtain ⟨hir,lt⟩ := List.mem_filter.mp hi
      exact ⟨r, List.mem_cons_self, i,j,of_decide_eq_true lt, Nat.mem_bitIndices.mp hir,
        Nat.mem_bitIndices.mp hj,e⟩
    · obtain ⟨a,ha,w⟩ := ih tail
      exact ⟨a, List.mem_cons_of_mem _ ha,w⟩

theorem disjoint_plans {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K) (se : Seeded P K)
    {s t : ℕ} (hs : s ∈ PlaneCandidates.starList) (ht : t ∈ PlaneCandidates.starList) (ne : s ≠ t)
    {a b : List ℕ}
    (ha : ∀ x ∈ a, ∃ p ∈ points P K s, row K s p = x)
    (hb : ∀ y ∈ b, ∃ q ∈ points P K t, row K t q = y) :
    planSignature a &&& planSignature b = 0 := by
  by_contra nonzero
  have bit := Nat.testBit_log2 nonzero
  rw [Nat.testBit_and, Bool.and_eq_true] at bit
  obtain ⟨x,hx,i,j,ij,ix,jx,e⟩ := unpack bit.1
  obtain ⟨y,hy,u,v,uv,uy,vy,e'⟩ := unpack bit.2
  obtain ⟨rfl,rfl⟩ := pair_unique ij uv (e.trans e'.symm)
  obtain ⟨p,hp,rfl⟩ := ha x hx
  obtain ⟨q,hq,rfl⟩ := hb y hy
  obtain ⟨hip,ip⟩ := (row_bit hs p).mp ix
  obtain ⟨hjp,jp⟩ := (row_bit hs p).mp jx
  have iq := ((row_bit ht q).mp uy).2
  have jq := ((row_bit ht q).mp vy).2
  obtain ⟨hpP,hsp,hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP,htq,-⟩ := Finset.mem_filter.mp hq
  have apart : right i ≠ right j := by
    intro eq
    have eq' := PlaneExtract.distinct_right (a₁:=⟨i,hip⟩) (a₂:=⟨j,hjp⟩) eq
    exact (ne_of_lt ij) (congrArg Fin.val eq')
  have pq := pair_blocks_unique h apart hpP hqP ip jp iq jq
  subst q
  exact PlaneExtract.different_stars s hs t ht ne
    ⟨block_disjoint h hpP hsp htq ne,avoid_seed h se hpP hn ne hsp htq⟩

end PlaneConflict
end

section
namespace PlaneFinish
open PlaneCSP PlaneGeometry

def star (i : Fin 8) : Nat := ![15,240,1808,6432,10305,17026,41988,53256] i
def domains (i : Fin 8) : List Nat := (PlaneTables.plans (star i)).map planSignature

private theorem member (i : Fin 8) : star i ∈ PlaneCandidates.starList := by
  revert i
  decide +kernel

private theorem distinct : Function.Injective star := by
  intro i j
  exact (by decide +kernel : ∀ i j : Fin 8, star i = star j → i = j) i j

/-- A cover extending the seed would give eight mutually compatible local completions. -/
theorem cover_feasible {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K) (se : Seeded P K) :
    Feasible domains := by
  choose l hit blocks using fun i : Fin 8 => PlaneExtract.extract h se (star i) (member i)
  refine ⟨fun i => planSignature (l i), ?_, ?_⟩
  · intro i
    exact List.mem_map.mpr ⟨l i, hit i, rfl⟩
  · intro i j ne
    exact PlaneConflict.disjoint_plans h se (member i) (member j) (fun eq => ne (distinct eq))
      (blocks i) (blocks j)

end PlaneFinish
end

namespace PlanIndex
noncomputable section
open PlaneCSP

/-- Decode successive fixed-width fields. -/
def unpack (w n v : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ rest t =>
      Nat.land t (Nat.sub (Nat.shiftLeft 1 w) 1) :: rest (Nat.shiftRight t w)) n v

/-- The disjointness signature has one bit per unordered pair of rows.
Group all pairs with larger member j by inserting the bits below j
at offset j(j-1)/2. Adapted from PlaneCached.fastRow by @follperson. -/
def signature (r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ rest v =>
      let j := Nat.log2 v
      let t := Nat.land v (Nat.sub (Nat.shiftLeft 1 j) 1)
      Nat.lor (Nat.shiftLeft t (Nat.shiftRight (Nat.mul j (Nat.sub j 1)) 1)) (rest t)) 6 r

def entry (p n : Nat) : Nat :=
  Nat.land (Nat.shiftRight p (Nat.mul 72 n)) 4722366482869645213695

def rows (p c : Nat) : List Nat :=
  ((unpack 8 5 c).map (entry p)).filter (· != 0)

def value (p c : Nat) : Nat :=
  (rows p c).foldr (fun r t => Nat.lor (signature r) t) 0

theorem value_eq (p c : Nat) (h : ∀ r ∈ rows p c, signature r = rowSignature r) :
    value p c = planSignature (rows p c) := by
  unfold value planSignature
  generalize rows p c = xs at h ⊢
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    simp only [List.foldr_cons, List.map_cons]
    rw [h _ List.mem_cons_self, ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]
theorem byte_bound {x n t : Nat} (h : x ∈ unpack 8 n t) : x < 256 := by
  induction n generalizing t with
  | zero =>
    change x ∈ ([] : List Nat) at h
    cases h
  | succ n ih =>
    change x ∈ (t &&& 255) :: unpack 8 n (Nat.shiftRight t 8) at h
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_succ_of_le Nat.and_le_right
    exact ih h

def verified (p : Nat) : Prop :=
  ∀ j ∈ List.range 256, signature (entry p j) = rowSignature (entry p j)
instance (p : Nat) : Decidable (verified p) := by unfold verified; infer_instance

theorem lift (s p : Nat) (cs : List Nat) (u : verified p)
    (e : PlaneTables.plans s = cs.map (rows p)) :
    (PlaneTables.plans s).map planSignature = cs.map (value p) := by
  rw [e, List.map_map]
  apply List.map_congr_left
  intro c _
  symm
  apply value_eq
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  exact u _ (List.mem_range.mpr (byte_bound hj))
def table0 : Nat := 0x104000100410040000104000022000840000104000021010040000101020000400840000101008040400800000100820000411000000100801042000800000100801041010000000100208022001000000100201102000040000084000100410080000084000022000880000084000021010080000081020000400880000081008020800800000080820000440800000080801100810000000080208100440000000080208021040000000080201102000080000044000100440040000044000022001080000044000021040040000041020000401080000041008020801000000041001100800040000041001041000080000040820000441000000040801041040000000024000100810040000024000042000880000024000041010080000021020000800840000021008040800800000020820000811000000020220002001080000020220001040040000020208041040000000
def codes0 : List Nat := unpack 40 22 0xff02091725ff000e1524ff030b1424ff040a1223ff00101522ff01101521ff020f1521ff030f1221ff000c1a20ff070c1320ff040f1220ff010d1b1fff080e131fff0211171eff0510141eff05091b1dff0809181dff060c161dff080b161dff040a191cff060a171cff060d161c
def domain0 : List Nat := codes0.map (value table0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows0_ok : verified table0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans0_ok :
    PlaneTables.plans 15 = codes0.map (rows table0) := by decide +kernel

def table1 : Nat := 0x8040000100081080008040000100044040008040000080082040008040000040082080008010008100001080008010008080002040008010008040002080008008008100041000008008008040042000008000a00000081080008000a00000044040008000880080081000008000880040044000004040000102040040004040000081080040004040000041080080004010008081000040004010008041000080004008008041040000004000a000020400400040008800420400000040008080a0000040004000808060000080000140000120004040000110200002002040000110200001004040000110080102001000000110080042002000000110080041004000000108200001081000000108008120001000000108008060002000000100a000200040400001008800600040000000c00001200040800000902000020020800000902000010040800000900800820020000000900800810040000000882000020420000000882000010440000000880080a0002000000080a000200040800000808800a000400000
def codes1 : List Nat := unpack 40 32 0xff040a1b2bff0013192bff060b192bff020f182bff050c182bff0212172bff0310162bff040f162bff060e152aff01111929ff070d1729ff03111529ff050d1828ff03111628ff040a1d27ff090e1726ff000e1e25ff01101d24ff080a1d24ff00131c24ff060b1c24ff01111d23ff020f1e22ff050c1e22ff06141922ff02111c21ff060d1c21ff070c1e20ff04141a20ff08141920ff09131920ff080d1d1f
def domain1 : List Nat := codes1.map (value table1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows1_ok : verified table1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans1_ok :
    PlaneTables.plans 240 = codes1.map (rows table1) := by decide +kernel

def table2 : Nat := 0x1040000102000001101040000100800004101040000082000002101040000081000004101040000042000001401040000041000001801040000040800004401040000040800002801020008100000001101020008080000002101020008040000001401020004100000004101020004040000004401020004040000002801002008041000001001002008040800002001002004042000002001002004041000004001000a00002000001101000a00000800004101000808400800000101000804402000000101000600002000001401000600001000001801000404402000000401000404401000000800840000100800020100840000100800008800840000082000008400840000081000020100840000081000008800840000040800020400820008080000008400820004100000020100820004100000008800820004040000020400802008100800008000802008081000008000802004102000008000802004041000020000800a00000800020100800a0000080000880080084008200000010080084004080000080080080808800000010080080404800000080080044008200000040080044008100000080080040808800000040080040410800000080044000010200000900044000010080000c00044000008200000a00044000008100000c00044000004100002100044000004080002200042000810000000900042000808000000a00042000410000000c000420004040000022000400a00002000009000400a0000080000c00040084004200000100040084004080000400040080840080000800040080804800000100040080440200000800040080404800000400040060000100002100040044010200000100040044008200000200040044008100000400040040810800000100040040808800000200040040440100002000040040410800000400014000040200000840014000040100002010014000040100000880014000010800000410014000004800000440014000004800000280012020000000002210012020000000000c40012020000000000a80012004010000000410012004004000000440012004004000000280012000840000000840010220000200000a00010220000100000c000102040042000002000102040041000004000102008401000008000102008048000002000100a000080000041001008404020000001001008084080000001001006000080000044001006000080000028001004404020000004001004404010000008001004084080000004000c00004008000204000c00001080000018000c00000880000044000c00000880000028000a02000000000214000a00401000000018000a00400800000044000a00400800000028000a0004400000020400082200001000021000082200000800022000082040102000001000082040100800004000082040082000002000082040081000004000082008108000001000082008088000002000082004401000020000082004108000004000080a0000800000180008084040080000080008080440800000080
def codes2 : List Nat := unpack 40 614 0x4193d5c7c0b17395c7c05173f597c07193c597c012233597c011a41577c0d193d577c011a43557c0e163f557c0e1a3c557c0f193c557c012933557c071641537c0d1e35537c042633537c0d2033537c052632537c0f1e32537c041a43517c042933517c0d2233517c052932517c0b24354f7c0d1e3f4d7c0b24394d7c0122414c7c04253f4c7c04283d4c7c04193e5c7b0021385c7b0221325c7b051740597b021f36597b021841577b0d193e577b021843557b0e1640557b022436557b0c18434f7b0824384f7b0c24364f7b111f364f7b021f414e7b04283b4e7b0d1e404d7b0d233b4d7b111e3a4d7b0425404c7b04283e4c7b0c253a4c7b0c163d5a7a06173f597a012234597a111739587a002638587a022632587a011a44557a10163f557a101a3c557a012934557a042634537a0d2034537a062632537a041a44517a0c1642517a032438517a042934517a0d2234517a062932517a0c2431517a111f31517a0924384f7a0c243d4b7a111f3d4b7a0c263c4b7a11203c4b7a0b163e5a790b183b5a790a193c5979012334597902184158790d193e587906184153790a164153790d1e3753790d213453790d233451790b18444f790b24374f790b243e4b7911213c4b7905173f5b7807193c5b780122335b780b1b355a78002a3558780e1d325878012a315778031743547805174254780e1f315478042733537805273253780b1742507809283250780b1b424d78032a3c4d78072a3c4b780b1c315c7705183f5b7708163f5b77081a3c5b770d1d365877031843547705184254770816425477032436547708243154770b164252770b243152770b184250770b1b424e77032a3c4e770b1c424c77092a3a4c770b273a4c770517405b76021f365b76051c385a76081b385a760c1b365a760c1c335a76002a3757760e1b38567604194452760428345276062832527604283750760a283250761023325076062a3a4d760c1c434b76031c385c75041d375c750a1d325c750c1c315c750716405b750d1d375775111c3157750f1b385675111b355675041a4452750c16425275032438527504293452750d2234527506293252750c24315275111f3152750c1842507504293750750d223750750a29325075041d444e750c1b424e750c1c424c750427404c750c273a4c7504193d60740b173960740b18395e7407193a5d740022365d740023355d74011a48557412183f5574042c365374082c3253741321325374041a48517413233251740b18474f741522364f740b30354f741523354f740022454e74042b3f4e740b2e394e740b2c3a4d740b30394d741523394d74041a3e61730c183961730317405d730022375d73011a465673012c385673011a4a5573021849557314183f55730318465373042c3753730a2c325373041a4a517303303851730c303151730c18494f730930384f731522374f731520404b7315223e4b730c303d4b7307193a627200223662720023356272041d366172081d32617209193a5f720123315f720b1c315e720317485472032e365472082e315472032f365372042d365372082d325372082f31537204194952720b2e3152720b2d3a4d720b1c474b72082f3f4b720b173b6071011e3860710b163e5e710b183b5e710517405d71021f365d71021845577115193e5771051846537108164653710c1648517105303851710c30335171021f454e710c2b3c4e710b2e3b4e71151e404d710b303b4d7115233b4d710123464c710b2e3e4c710517406270021f366270051c386170081b3861700c1b3661700c1c3361700a193c5f700123345f700b1b375e700b1c345e70121c385870022f36587005174a54700617485470052e375470121f375470062e365470141f365470082e3454700a2e335470052f375370062f365370082f3453700a2f3353700b2e3452700b174a50700b2e3750700b1b4a4d70071640626f091b38606f0916405f6f06183f5f6f0a163f5f6f0a1a3c5f6f131c38586f151d37576f07164a546f061847546f0a1647546f131f37546f063035546f073034546f0c1649526f152234526f0c1849506f093038506f152237506f0c1b494e6f062f3f4e6f0c2d3c4e6f0c1c494c6f092f404c6f0a2f3f4c6f0e1a3a626e0f193a626e002936626e0d1d36616e012a31606e011a485b6e12183f5b6e151d365a6e121842546e0e3031546e0d2d36536e0d1949526e151942526e152831526e002a494e6e002738606d022732606d101d32606d0218425f6d101a3a5f6d0029375f6d0d1d375e6d111c315e6d0218475b6d1317405b6d0230355b6d131c385a6d142932526d112e31526d022f424e6d0d1d4a4d6d0d2d404d6d112d3a4d6d111c474b6d0f2f404b6d022435626c0f1b38616c111b35616c011a445f6c10163f5f6c101a3c5f6c0129345f6c012d385c6c101647546c131744546c142435546c0f2e34546c0f2f34536c111749506c111b494d6c151d444d6c112d3c4d6c102f3f4c6c021843626b0e1640626b022436626b111b36616b111c33616b012a34606b0e164a546b101648546b121844546b141843546b122437546b142436546b0e3034546b103033546b151944526b152834526b152837506b142a3c4e6b012a4a4c6b071641616a0d1e35616a042633616a0d2033616a052632616a0f1e32616a0916415e6a0317435d6a0517425d6a0e1f315d6a0317455c6a092b325c6a0716455a6a151e355a6a1520335a6a051749596a092e33596a131741586a0d2b35586a0e2c32586a0f2b32586a122632586a132532586a152531576a0e1649556a0d1e494d6a0324454d6a151e424d6a0425494c6a092e414c6a0724454b6a0f1f454b6a1520434b6a061741606904253460690625326069101e3260690618415e690a16415e690d1e375e690d21345e69042b375c690a2b325c691421325c690518465a690816465a6905174a59690617485969052e375969121f375969062e365969141f365969082e3459690a2e33596914184157690d2b3757690e164656690e164a5569101648556912184455691418435569122437556914243655690e303455691030335569042b444e69062e414e69141f414e690d1e4a4d690630414d6904254a4c690a2e414c690824464b6903253860680c253160680a1a415e681121315e68081a465a68082c385a681321385a680c2c365a6807194a59680a194759681222375968142236596814233559680e1a4656680f194656680e2c3856680f2b38566812263856681325385668112b3556680e1a4a55680f194a5568101a4855681229375568132837556814293655680328464e680c2b424e681422414e680c26484b681120484b681121474b680829464b680f23464b6805263861670f1e386167111e3561670c2633616711203361670b26345e670719445d670628355d670728345d670e22345d671022335d670919465c67092b385c670e1a4658670f194658670e2c3858670f2b38586712263858671325385867112b355867101a455767111e494d670629454d670b2c444d670c25494c670928464c671022454c6700204362660e1f396266071b416166011e425f6603253c5f66091b415e66011e475b66052e3d5b66121f3d5b66072b3c5b6612203c5b66071b455a66052f3d5a660e2f3958660027455766012d4157660e1b495566012d4355660e2d3c556612273c5566032f435166042d435166052f4251660425495066092e415066092f434f6605263a62650f1e3a62650824396265091b416065031c435d65051c425d65081b425d6505273a5d65031c455c6505303d5b65082c3c5b6513213c5b65051c495965081b495965091b485965082d3c5965131c4158650f1b4556650d1e4952650324455265151e4252650d2149506515214250650930415065022043626407283b62640e223b6264072a3b616406253f5f64101e3f5f6406283d5f6409283b5f64062a3d5e64092a3b5e640b273b5e640e1d4658640227455764101d455764142a3d57640625475464101e475464072b445464122044546414204354640527465364062a4751640c2d4351640c254950640928465064102245506405264062630f1e40626305293e626308293b62630f233b6263062a3d6063092a3b60630b273b6063081d445d630a1d435d630527405d630a1d455c630b2d3e5c63132a3e586305264a54630f1e4a54630626485463082c44546313214454630a2c435463111e49526306294552630b2c4452630b264a506311214950630a29455063
def domain2 : List Nat := codes2.map (value table2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows2_ok : verified table2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans2_ok :
    PlaneTables.plans 1808 = codes2.map (rows table2) := by decide +kernel

def table3 : Nat := 0x104000000008100202104000000008100104104000000004100208104000000002400202104000000002400104104000000002200108101000800000100202101000800000100104101000400000100208100400800004100004100400800002200002100400400008100004100090000002000108100081000008100100100081000002400100100080800003000002100050000008000202100050000008000104100050000004000208100041000008200100100041000004400200100040800005000004100040400009000004084000000008200802084000000008101002084000000004400804084000000004200808084000000004102004084000000004101008084000000002401002084000000002202002081000800000200802081000800000101002081000400000400804081000400000200808081000400000102004081000400000101008080090000008000802080090000004000808080090000002002002080081000004400800080081000004102000080080800040100002080080400040100008080050000008001002080050000004002004080050000004001008080041000004401000080041000004202000080040800040200002080040400040400004080040400040200008024000000008200900024000000008101100024000000004400a00024000000004102200024000000002401100024000000002202100021000800000200900021000800000101100021000400000400a00021000400000102200020400800004200800020400800004101000020400400008200800020400400008101000020090000008000900020090000002002100020080800040100100020080800005000800020080400009000800020050000008001100020050000004002200020040800040200100020040800005001000020040400040400200020040400009001000014000000040100208014000000009000804014000000003002004014000000003001008011010000000000a08011001000000400a0001100100000010220001100080000100080401041000000800080401041000000200200401041000000200100801040100000820080001040100000810100001040100000240100001040100000220200001040080004010000401008100000900080001008100000300200001005000004000020801004100004040020001004100000900100001004080004100000400c00000004040020200c00000004040010400c00000004020010800c00000000900100200c00000000500200400c000000005001008009010000000002202009010000000002104009010000000001108009001000000401100009001000000202100009000800001001002009000400001002004009000400001001008008410000008001002008410000004002004008410000004001008008401000004401000008401000004202000008400800040200002008400400040400004008400400040200008008090000040000108008081000040400100008081000005002000008080800041000002008080400041000008
def codes3 : List Nat := unpack 40 646 0x226345c7d0a1f345c7d0422335c7d091b3a5b7d0327335b7d0e2334577d0d2734557d0e2634557d002343507d061f434f7d0027434e7d05293a4e7d0226434b7d0a1f434b7d121f3f4b7d1026384b7d1222384b7d09293a4a7d1127384a7d1323384a7d0023355e7c0226325e7c0a1f325e7c0123355b7c0f2232577c0d1d3f567c052b33567c0122414f7c071f414f7c0126414d7c0226414c7c0a1f414c7c1423384a7c061c3a5e7b061f365e7b0327315e7b071c3a5c7b0122365c7b071f365c7b0c1f345c7b0e2334587b061c43567b111b3d567b061f43517b0e233b4c7b1127374c7b1323374c7b0c1f434b7b0f223b4b7b0f253a4b7b0b1c395b7a0221365b7a041c3f5a7a0a20345a7a0425335a7a081b3b597a022834597a0b2034597a101b3c577a0e2434577a102131577a121b3d547a052936547a0d2834547a0b1c43527a131c3f527a082936527a102833527a132533527a002443507a002542507a052042507a0d2539507a0e25394f7a1021374f7a0028424d7a04293c4d7a0d213b4d7a0d28394d7a1221374d7a0228424a7a0b20424a7a13203e4a7a1324384a7a021e3c5e790024355e79021e3d5d79081e375d790025355d790520355d790124355b7901253559790720355979052a335879071c405779072a3157790f1e3d5479072c3154790d25355379082c315379141c3f52790f253552791425335279002a3f5179052a3851790125404f790720404f79012a3d4f79072a374f79012c3c4d790a20404c79022c3c4c790a2a374c7914203e4a790c2a384a791424384a790b1d375d780620355d780228325d780b20325d780124355c780c1d385a78091b4058780e1d3e5878062a3358780c1b405578141b3c557814213155780c1b4154780c293254780f283254780b1c4153780b2b3153780221415178062a3851780124415078012b3c50780128404e781421374e7814203e4b780c2a384b781424384b78051c3a64770022366477051f3664770422316477061c3a6377061f3663770327316377061c4457771922315777052e3655771827315577002349507700254550770520455077032d3d50771823375077061f494f770620444f77032e3d4f77191f3d4f771922374f770027494e770028444e77042e3d4e77052e3b4e77052f3a4e771827374e770028454d77062d3b4d771926374d770226494b770a1f494b770a20444b77082d3b4b7715223b4b7715253a4b770228454a770b20454a77092e3b4a7716233b4a77092f3a4a77002335667602263266760a1f3266760c1f326376021e3d6076081e37607600253560760520356076091e375f760a1d375f760a20325f76082d325876152232587617223257761a22315776051c475676151d3d567615253256760022475176051f4751761a1f3d4f761a22374f761a26374d760c1f474a76091b3a66750327336675071c3a64750122366475071f3664750c1f346475081b3b607502283460750b20346075091b3b5f750328335f75081b455875091b445875092e34587516233458751922335875091b495675191c3f5675092f34567519253356750c1b445575072e3655750c2e3455751727345575032e3f5175191f3f517519223851750123495075012545507507204550750127494e750128444e75072e3b4e75072f3a4e750128454d750228454c750b20454c75092e3b4c7516233b4c75092f3a4c750d1d3a6674121f326674101e376074041c415f740d1d3b5f74111e375f74121d375f74002b365f741220325f74032c315f74042b315f74171d3a5b741a1c3a5b741a1f365b740d1d445874102d3258740d1d495674181c415674182b315674002b445174181f4151741420454a74172b3a4a74041c406473002a366473042a316473041c4162730d1d3b6273111e376273121d376273002b3662731220326273032c316273042b3162730e1d3b6173131d3761731320326173021e485c73041c465c730230365c73041c475a73151d3b5a73161d3b5973032f35597319203559730e1d485773191c405773192a3157730e1e4855730e303655731330315573122f325473192c315473131c475273162b365273112f355273002b4850731130375073032f404f731920404f73192a374f73042f404e730e303b4e731330374e73022c484b731220464b73152a3b4b730f1d3a6372021e436072101e386072022c346072111e385f72121d385f72032c335f72042b335f72021e455e72151d3a5e72032d355e720f1d445772151d435672152b345672182b3356720f1e445572142d345572012b444f721a1f434f72012c444e72012c454d72121f474c72022c454c72152b3a4c72091b4066710e1d3e6671062a336671081b4165710e1d3f65710829326571071c406471072a316471071c4162710f1d3d62710f25326271072b316271061c465e71161d3c5e711624325e71161d3d5d71082f325d711625325d71071c465c71071c475a71171d3f5a711a1c3f5a711a25335a71072f404e711721414d711a293c4d710e24474c711624414c71092f404c71162b3c4c710f25464b71172a3f4b710f273263700e1e3f607005293560700a1b415f70062c335f700a29325f70062d355e700a2e325e700b2d325e701527325e701626325e70072d355c701a27335b70072d415070072e414f700d27474c700e26474c700a2e414c700b2d414c701527414c701626414c70142d3f4b700f27474a700a1b40666f0e1e3e666f0d2135666f0e1e3f656f052935656f0c1b40636f141b3c636f142131636f0f1e3d626f072c31626f141b3d616f161e3c5e6f0b30315e6f161e3d5d6f052f355d6f0c1b465b6f1721355b6f171e3f5a6f072f35596f052946516f0e303f516f0f303d506f072f404f6f0d28464c6f0a2f404c6f1528404c6f162c3c4c6f0c29464a6f0f28464a6f142f3e4a6f101e3c646e052a36646e131d3c636e062a36636e132432636e111e3d626e121d3d626e052b36626e122532626e131d3d616e102832616e132532616e081e485c6e0830365c6e1824355c6e0b1d485b6e1924355b6e091e495a6e0a1d495a6e0b1d49596e192535596e052b48506e182441506e11303d506e182b3c506e062a494f6e1925404f6e192a3d4f6e1828404e6e13303d4e6e062c484d6e192c3c4d6e0a2a494b6e082c484b6e1225464b6e0b2b484a6e1324474a6e1128464a6e002242646d051f42646d0d2239646d061f42636d0e2339636d002343626d061f43616d181f3e5c6d082d395c6d1522395c6d0221455b6d032e3e5b6d191f3e5b6d092e395b6d1623395b6d032d3f5a6d1823385a6d032e3f596d191f3f596d192238596d0d2144556d052e42556d052945546d062d43546d082945526d092944526d092e43526d162343526d112e3f526d012340636c012241616c071f41616c002a3f606c052a38606c002b3e5f6c0023465e6c0022475d6c051f475d6c0123465b6c1a1f3e5b6c012247596c071f47596c1a1f3f596c1a2238596c072d40556c072d41546c0d2247536c082d41536c152241536c0f2247526c061f42666b0e2339666b061f43656b0e2539606b102137606b0620425f6b03293c5f6b1121375f6b061f485e6b032e3c5e6b191f3c5e6b061f495d6b0620445d6b032e3d5d6b191f3d5d6b1922375d6b0122485c6b071f485c6b0124445c6b1722395c6b0123495a6b0125455a6b0720455a6b0e2349536b0e2545536b112e3d536b012640646a012641626a012741616a0027475d6a0126465c6a0126475a6a1a26385a6a012747596a1a2738596a0d2147566a152141566a0d2747536a0e2647536a0a2e41536a0b2d41536a152741536a162641536a0f2747526a00274266690d213a66690d273966690e26396669002743656905293a65690028425f6904293c5f690d213b5f690d28395f691221375f690027485e69042e3c5e690027495d690028445d69042e3d5d69052e3b5d69052f3a5d691827375d690127485b6917213a5b690c2e395b691727395b690126495a69072d3b5a6901274959690128445969072e3b5969072f3a59690d21445869052e4258690d214956690529485669052f42566918293c56690d274953690e264953690d28445369122e3d5369132d3d53690f274952690c294452690f284452690c2e4352691727435269032640666804234066680422416568052b3a65680425406068042a3d6068052a3b60680424415f68032c3c5f68042b3c5f681a243a5b681a223b59681a253a5968052a4558681823405868052b485668182441566811303d5668182b3c5668142349526814254552680c2b4452681423396367072b3a6167042a3f6067082c396067032c3e5f67042b3e5f67092c395f670a2b395f670326465e670423465e6709303a5e670422475d67072a4557671a22425767093043566711303f5667182b3e5667072c4554671a2643546710264753671222475367082c455367092c4453670a2b445367
def domain3 : List Nat := codes3.map (value table3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows3_ok : verified table3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans3_ok :
    PlaneTables.plans 6432 = codes3.map (rows table3) := by decide +kernel

def table4 : Nat := 0x40100008000001008240100008000000804840100002000000a04040100001000008008240100000800008004840080008000800004240080008000400004840080002000400204040080001004000008240080001001000200240080000804000004840020008000801000240020008000401000840020002000401200040020001004000800840020001000808000240020001000408000840020000804001000840008008001000800840008002004000808040008002001000a00040008002000408008040008000801008000820100010000000204220100008000040004220100008000020008220100001000080200220020008000820000220020008000420000820020002000420200020020001004040000220020000804020000820010010000400204020010008000440004020010008000420008020010001000480200020010000804040004020010000804020008020010000801020200020008010004000008220008010001000200220008008001040000220008008000880000220008008000480000820008002000480200020008000804080000810100010000001008210100010000000804810100002000040804010100002000020808010100001000080800810100000800081000810080010000800004210080010000400004810080002000440004010080002000420008010080001001040000210080001000880000210080001000480000810080000801020000810020010000801000210020010000401000810020002000820800010020002000441000010010010000800804010010010000401008010010001001040800010010001000880800010010000801041000010010000800881000010008010001000800810008002001040800010008002000880800002100010000000a04002100008000040804002100008000020808002100001000080a00002100000800081200002100000800048004002100000800028008002080010000400204002080008000440004002080008000420008002080001000480200002080000804040004002080000804020008002080000801020200002020010000401200002020008000820800002020008000441000002020001004040800002020001000448000002020000804041000002020000800828000002008010004000808002008010001000a000020080100004080080020080080010408000020080080008808000020080008010480000020080008008880000011000100000080048011000080000810008011000020000812000011000020000480040011000020000280080011000010000880008010800100040000048010800080010200008010800020040400040010800020040200080010800020010202000010800010040800008010200100040010008010200020040410000010200020008280000010100100040010080010100100010012000010100100008080040010100080010410000010100080008810000010100010010480000010100010008880000010080100010080008010080020010480000010080020008880000
def codes4 : List Nat := unpack 40 648 0xd1a3d607d12193b607d02293a607d121a3a607d032937607d031e475e7d012a3d5e7d002d3b5e7d012d3a5e7d032d365e7d072a365e7d042d355e7d0023425d7d0d1a3f5d7d0d20365d7d02293f5a7d121a3f5a7d0a29375a7d1020375a7d1220365a7d0a1e43597d022a3f597d0a2a37597d002348577d122235577d072342517d12203b517d042d3f507d0e223d507d0a2d3b507d091945607c091a44607c0819465f7c00273c5f7c0e193c5f7c0e1d385f7c0128415a7c0f1a415a7c002645587c012644587c012a41587c0b1d44577c03273e567c0a2a39567c0e2238567c032146557c03283e557c0f2238557c092045517c042841517c091a43627b0d1a3c627b0d1d39627b091945617b091a44617b051d425f7b11193c5f7b022b385f7b111d385f7b051d455e7b061d445e7b0c19455b7b0221445b7b0c1a445b7b0d1a415b7b022444587b062043567b032442567b052242567b112238567b092043547b032840547b0d203c547b092242537b042840537b092045527b042841527b042b41507b101e38617a082935617a121b39607a121c38607a052937607a051e475e7a081b475e7a052d365e7a062d355e7a082c355e7a0b1b425d7a1121355d7a0c27355c7a0e1b40597a112635597a0b1b48577a0c1b47577a101b40577a121b3e577a0c2c35577a122435577a08293f527a0b273d527a0e213d527a11213d517a122539517a082547507a062d3f507a082c3f507a0e243d507a092a366279051f456079091b456079061f446079091c446079051e465f79081b465f790e1b3c5f79082b355f790b1e445b790f1c415a79062a3f56790e243a567905234655790b2b3a55790f243a5579092a3f54790f263a547908234653790e233c53790f263b53790925455179091a4b6078041f4a6078131f39607801313c5e78161d3b5e7802214c5a780c1a4c5a780b2e375a781421375a780c2e365a7801264b5878013140587802313e5878131e3e5878162237587813263658780b1d4b5778131f3e57780c2e3b517804264c507808224c507814263b5078091a3f63770a1f396377092036637708194c5f77141e385f77082e355f77013141587700234f577704303f56770a303b567716203b56770a3139567703214c55770b2e3a557714213a557714233855770c193b647602213a64760c1a3a647602233864760321376476091a4b6276041f4a6276131f3962760232385f76052e375f76031c4f5e76041b4f5e76131c41587606204b567604254a567617203b5676132539567609204b54760c2e3a54760c2e3b537604254f5076043241507608194d617501303d6175161a3d617500343961750134386175151e3861750730366175082f356175051a4e607506194e6075071c4a6075171a3d6075181b3960750233386075181c386075052f37607501254a5d750a1c4a5d75171a3f5d751720365d750a1e4a5c7502303f5c750a30375c751620375c7500244e57750033405775151b405775181b3e5775182435577508204d5275082f3f52750a3439527506204e5175182539517509194d6174151f386174092f356174051d4d5e7400333c5e74151b3c5e740c194c5c740a1f4a5c740c2e355c7400214e5b740b194e5b740c194d5b740c2f355b741821355b740032405974141b405974171d3f597400244e58740033405874151b405874181b3e5874182435587409204d527407214c5274092f3f52740b2e3d527414213d527407244c507407323e507414243d50740a333c507415253c5074031e3e647300263b647301263a6473032636647304263564730822356473061d3f637301253c63730a1c3c637301313c6273161d3b6273031c4f6073041b4f60730131415b7301254f5a730a1c4f5a730132415a73141c415a7303244c557305224c557303323e557314243a557303264c54730a313c547314263a547304264c537308224c537314263b537304254f517304324151730d1a4c5d7201284b5d720f1a4b5d720d2e365d721328365d7201284e5a720f1a4e5a7202284d5a7202294c5a72121a4c5a72151f425a720f2f375a72102e375a721429375a721528375a72122e365a721828365a72022a4c59720e1d4b59720231465972131e465972141e435972142a375972012a4e5872022a4d5872012d4b587201314858720231475872131e4758720134435872151e435872152a375872132d365872182a3658720d1d4d5772101d4b5772131f475772151f43577204284e5172122e3b517218283b5172042d4c50720434465072142d3b507200283b66710f193b667101283a66710f1a3a66710328366671042835667101283d63710f1a3d63710728366371141e445971013149587100344558710134445871151e445871151f44577103274d56710e2f3a567115273a567103284d557103294c55710f2f3a5571102e3a557114293a557115283a5571031f42657002283a657003283765700d1a3d647012193b647002293a6470121a3a647003293764700232445970131c495870181b4558700233445870181c4458700333425670112f3a567003284e547007284b54700d2e3d547013283d5470122e3a547018283a547004284e5370122e3b537018283b537004324950700732455070051a46666f061946666f002b39666f012b38666f081946656f00273c656f0e193c656f0e1d38656f081947646f002d39646f012d38646f00274f5c6f0e194f5c6f0130495b6f161a495b6f002c4f576f052e47556f052f46556f142c38556f152b38556f073046546f142d38546f082e47536f082f46536f0e2f3c536f15273c536f142d39536f062e49516f0f1c4a5d6e1728365d6e0e1f4a5c6e0f1e4a5c6e161f425c6e0f30375c6e1628375c6e101e4a5b6e1030375b6e1629375b6e1230365b6e171e46596e162b37596e161c48586e171e47586e162c37586e172d36586e171f47576e08284d526e09274d526e08294c526e0f3439526e06284e516e093342516e123239516e082b4d506e062d4c506e082c4c506e083247506e063446506e083346506e0e333c506e0f1b39666d0f1c38666d052836666d062835666d0e1f38656d0f1e38656d082835656d092735656d101e38646d082935646d0e1b4f596d161c49586d101b4f576d05274d566d0e3338566d05284d556d05294c556d0f3338556d103238556d0f303d546d16283d546d0f3438546d08284d536d09274d536d08294c536d0f3439536d031c46666c041b46666c002b3b666c012b3a666c032b36666c042b35666c031e46656c0e1d3a656c031e47646c012a3d646c002d3b646c012d3a646c032d36646c072a36646c042d35646c071c46636c012b3d636c072b36636c0032455d6c141b455d6c0132445d6c141c445d6c141e445c6c0131495b6c0034455b6c0134445b6c151e445b6c0132495a6c141c495a6c032b4d556c032c4c556c033247556c033346556c142c3a556c152b3a556c032d4c546c072a4c546c033446546c073146546c142a3d546c142d3a546c042d4c536c043446536c142d3b536c043249516c073245516c032146666b03283e666b0f2238666b092047636b072146636b07283e636b0a293c636b10203c636b03294f606b092f44606b0730465f6b142d385f6b0b2e445d6b1421445d6b0a294f5a6b10204f5a6b0b2e495a6b1421495a6b0f2f415a6b102e415a6b1429415a6b1528415a6b0a2a4f596b142644596b142a41596b162249586b152644586b152a41586b062043666a032442666a052242666a112238666a082043656a032642656a032740656a062048636a072442636a042d4a626a043048626a082f43626a132d39626a182a39626a043049616a073045616a082f44616a1720455d6a1327415c6a112f415a6a132449576a172249576a182444576a132c41576a092043656903284065690d203c65690321486469072143646903294064691222386469092f4362690d2f3c626913293c626903294f6169092f446169072b4a5f69052e485f69182b385f69032c4f5e690d204f5c690c2e445c690d2e415c691328415c691321495b690c2f445b691821445b690d2f415b691329415b69132b415969132449586917224958691824445869132c415869052342666811213a66680d2539666811233866680c273a656811213d6368122539636808294b626812303b62680d34396268123139626805274e5f680534425f6811303d5f6817273d5f681134385f680631495e680534455e680634445e680833445e68113141596817234957680c334457680d3341576805234666670b2b3a66670f243a6667092a3f65670f263a65670b2a3d64670b2d3a646710263a64670925476367092c3f63670b2b3d63670f243d636710253c6367092a4d6267093147626710313c62670933446067052d4c5f670534465f67162b3d5f670b32445d670f31415c670b31495b671623495b670b34445b671031415b6710254f5a670b32495a670f33415a671032415a67
def domain4 : List Nat := codes4.map (value table4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows4_ok : verified table4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans4_ok :
    PlaneTables.plans 10305 = codes4.map (rows table4) := by decide +kernel

def table5 : Nat := 0x800020000020010018800020000020004048800020000010004208800020000002040048800008040002000048800008020008000210800008020002000280800008010020000018800008004020000048800008004010000208800001040008010010800001040008004040800001010020004080800001010008040010800001010002040080800001004020010080800001004008040040800000820020010010800000820020004040800000820010004200800000820002040040200020002000000218200020000408000210200020000402000280200020000120000018200002040102000008200002020202000200200002006000000208200002004408000200200002004120000008200001040202000040200001040108000010200001040102000080200001010220000010200001006000000280200001004220000040200001004210000200200001004120000080200000840402000040200000822000000210200000820120000010200000810420000010200000804420000040200000804410000200080020002000010018080020002000004048080020000408010010080020000408004040080020000110004008080008020202000040080008020108000010080008020102000080080008012000000018080008010408000010080008010402000080080008006000000048080008004408000040080008004110000008080002020108004000080002012000004008080002010408004000080002006000010008080002004408010000080001012000004080080001010210004000080001006000010080080001004210010000080000822000010010080000822000004040080000820110004000080000810410004000080000804410010000020020002000004280020020000220010010020020000220004040020020000210004200020020000202040040020020000120004080020020000108040010020020000102040080020008040202000040020008040108000010020008040102000080020008010220000010020008006000000280020008004220000040020008004210000200020008004120000080020002040108004000020002010220004000020002010202040000020002004220010000020002004108040000020000842000010010020000842000004040020000840110004000020000812000040010020000806000040040020000804110040000008020002000040048008020000420010080008020000408040040008020000110040008008008042000000048008008040408000040008008040110000008008008022000000280008008020220000040008008020210000200008008020120000080008008010420000080008002042000010008008002040408010000008002020220010000008002020108040000008002012000040008008002010408040000008001042000010080008001040210010000008001012000040080008001010210040000008000840410010000008000822000040040008000820110040000008000810410040000
def codes5 : List Nat := unpack 40 588 0x51d44627c141a3d627c051d4b607c041e49607c012c3d607c022a3c607c042a38607c052c37607c0028425e7c0128405e7c121a405e7c0828375e7c0a28365e7c1220365e7c0226405c7c101b405c7c0826385c7c00244b5a7c081d4b5a7c002c425a7c012c405a7c082c375a7c1422375a7c0a2c365a7c081e49587c022446587c0a1e46587c022a40587c082a38587c042842567c052642567c0a263d567c10203d567c0a283c567c12203c567c05244b517c052c42517c0a2c3d517c071a47627b002b3b627b052b35627b041f49607b061c49607b042a39607b1222355d7b101c3e5c7b0826395c7b03224a5a7b081f49587b0c1c49587b0a1f46587b082a39587b062046557b042a3e557b082a3a557b07224a517b0f1c3e5e7a0825395e7a0e20395e7a0221465d7a0b1b465d7a0221475c7a0b1b475c7a0b1c445c7a02293e5c7a111c3e5c7a0827395c7a0c1b495b7a022a3e5b7a081f49597a0c1c49597a0a1f46597a082a39597a081f4b577a0c1c4b577a082c39577a142239577a05214a567a0a293b567a072244547a052c3e547a082c3b547a14223b547a07204b537a0a2c3b537a07224a527a0f1f3c607907293760790b28365d791221365d791223355d790328425b79121d3e5b790c28375b791224355b7903234a5a790b1d475a790329425a790c29375a790b2b365a790e1f4258790f1f4058790e24395879101f40577906254055790c253c55790e243a5579062840547907264054790c263d54790c283c54790628425379072642537910243b537912243a537907234a517907294251790b2b3d517901213d66780b1a3d667801233b6678052137667801333d6078042f396078053337607801343e5b780a34355b7801234e5a780033425a780133405a780833375a780a33365a780b2e365a78181c425878082f3958780831395778042f3e557818203c5578082f3a557804343e547805313e547808313b547808343a54780a313b53780a343a537805334251780a333d51780b2e3d5178181b3c637700323b6377053235637703303d5f770730365f77181a415e77002f3f5e77092f355e7700214f5c7700323f5c771921365c770932355c771923355c77032d4159770d2d36597703224f577703304157770d3036577705214c5677042f3f567716213d567716233b5677092f3a567707224c5277062d4152770d2d3c5277061b406476041e3e64760c1b3c6476081e3a6476041e4e5f76041f4d5f76061c4d5f76171f3c5f7600214f5d7600323f5d761921365d760932355d761923355d7603204f5b760c1a4f5b760d1a4d5b760c1b4c5b76171d3f5b76161e3e5b76191d3e5b761924355b760024505976081d505976091d4e5976081f4c59760c1c4c5976032e415976161f4059760d2e36597606204f537619243a53760424505276062e4152760d2e3c5276061b42657502243a65750a1e3a65750620386575071a4d6275171d3b6275062d386075073037607501343e5e750a34355e7502313e5c750330425a750c30375a750c2d3858750a313b56750a343a567507304251750722376674041f426574061c4265740a1f3c65740424396574051d4e6274032e3d6274072e3662740831395c74062d4055740c2d3c5574181c425e73082f395e731822385d7302234e5c730b1c4d5c730233405c730832395c731723395c730833385c730c2d385b7305334256730a333d56730b2e3d567307224d547307304054730c303d54730730425373012345657202234365720127416572111a416572092737657200254f62720e1a4f62720e1b4c6272002f4562721925366272002f4b6172003249617201324661720e303761720f30366172112d36617200344b5f720231465f721230365f7212224c52720931495272102d4152720f224f5172092f4b5172093249517219234951720f30415172112d415172002149677101214667710b1a4667710f2235677101214865710b1a4865710b1c43657101293f6571122235647100255062710e1a506271181a486271181c4362710033496171013346617116214655711822435571102d3f53710f2250517109334951710b2d48517103204b67700c1a4b6770012c3e67700a2c3567700d1a4b6670012c3f667002264e6370101b4e63701726396370141a506270131b4e6270151a4e6270032e456270161f446270171f436270152e356270192b356270012c4e6170032e4b617003304a6170012c506070161f4b60701330396070162c3960700a265056701020505670102e3f56700c3043557013303e5570162c3e55700a2c5051700d2e4b51700d304a51700b1d45656f0b1e43656f111d3f656f132138656f0d2737656f152137656f182638636f113435636f123235636f03254f626f032f45626f181d45626f181e43626f152f35626f032f4b616f181d4b616f033249616f182c37616f03344b5f6f0b284c566f12214c566f0b3443566f0f313f566f102f3f566f0d3149526f0b2a4f516f0d2f4b516f0d3249516f0b1d44676e032742676e111d3e676e0c2737676e142137676e112435676e0b1d45666e0b1e43666e111d3f666e132138666e0d2737666e152137666e101e3e646e0c2638646e111d4e616e03324a616e143337616e111d50606e111f4c606e133239606e133338606e153337606e101e4e5f6e101f4d5f6e1431395f6e13214d556e0c274c556e14214c556e0c3243556e13323e556e0c264f546e0d264d546e0c3145546e0d3144546e14313f546e15313e546e102450526e0d314a526e112450516e0b2b4f516e0d324a516e153342516e00244b676d081d4b676d002c42676d012c40676d082c37676d142237676d0a2c36676d091d4b666d012c41666d132238666d092c37666d152237666d101c4d636d023147636d002b4f626d131c4d626d141c4c626d171d48626d161e47626d191d47626d152e36626d192b36626d09314a566d0a3148566d102e41566d13224d556d082c4c556d14224c556d133040556d162c40556d032349676c0b1d46676c0b2a36676c0b1d48656c132339656c0d2937656c0e3139636c123336636c0e1d50626c0e1f4c626c032f48626c181d48626c0d3146546c0d3149536c042445656b15203c656b04284d636b05264d636b043444636b053144636b17263d636b17283c636b042a4d616b142d3c616b172a3c616b042a4f606b052c4c606b13303d606b162c3d606b152d3c606b192a3c606b08284c5e6b0834435e6b1628405e6b08264f5c6b09264d5c6b0831455c6b0931445c6b1726415c6b1926405c6b13224d5a6b082c4c5a6b14224c5a6b1330405a6b162c405a6b082a4f586b092a4d586b192446586b142d41586b172a41586b152d40586b192a40586b062046676a042a3e676a082a3a676a072243666a042a3f666a13223b666a092a3a666a062048656a042b3f656a092b3a656a04284e636a05264e636a042a4e616a062d47616a062e46616a042a50606a062d48606a0826505c6a09264e5c6a13224e5a6a082a50586a092a4e586a0c2d48586a0d2d47586a0d2e46586a0722446469052c3e6469082c3b646914223b646905274e6369053344636917293b6369052c4e5f690730475f690825505e690e20505e6909254e5e691820485e690e2e3f5e691921465d691822455d690e303f5d690827505c6909274e5c691721485c691921475c690833455c690933445c6917293f5c6919293e5c690c2d455b690d2d445b69142d3f5b69172a3f5b69152d3e5b69192a3e5b69082a505969092a4e59690c2d4859690d2d4759690d2e465969082c5057691422505769092c4e576915224e57690c304857690d3047576906254067680c253c67680e243a67680723436668062541666813213d66680d253c666813233b6668062840646807264064680c263d64680c283c6468062f476168182b3c616807294c6068062f48606813333d60680634475f680731475f681826415d680e313f5d680c284c5b680c34435b6813343e5b6813234e5a680c294c5a681333405a680e245058680c2f48586818244858680d2f475868182b4158680c314857680d31475768
def domain5 : List Nat := codes5.map (value table5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows5_ok : verified table5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans5_ok :
    PlaneTables.plans 17026 = codes5.map (rows table5) := by decide +kernel

def table6 : Nat := 0x200008000100801800200008000100408200200008000100402800200008000080410800200008000044001200200008000014008200200008000014002800200004000080880800200004000080600200200004000048001200200004000018008200200004000018002800200002000100a01000200002000100888000200002000100602000200002000080610000200002000048011000200002000044082000200002000018018000200002000014202000200000800108001800200000800084080800200000400108008200200000400108002800200000400088010800200000400084200200080008100000011800080008040040011000080008040010018000080008020100001200080004100000201200080004100000088200080004100000082800080004080040001200080004080010008200080004080010002800080004040040082000080004040010202000080004020080080200080002100000211000080002100000098000080002080040011000080002080010018000080002020100082000080002020080090000080000880100001800080000840100201000080000840100088000080000480100008200080000480100002800080000480080010800080000440100202000080000440080210000040002100000a01000040002100000888000040002100000602000040002080040801000040002080040402000040002080010808000040002020080880000040002020018002000040000900008001800040000880080400800040000840080600000040000840048001000040000840018008000040000500008008200040000500008002800040000480080800800040000440080a00000040000440048002000040000420088000200020008100000410800020008040040410000020008020100400200020008020014000200020004100000880800020004100000600200020004080040400200020004080010800800020004040040880000020004040010a00000020004020018000200020002100000610000020002080040410000020002020100880000020002020018010000020000900004080800020000880100400800020000880014000800020000840100600000020000840044080000020000840014200000020000500008010800020000500004200200020000480100800800020000480044000200020000440100a00000020000440048010000020000420108000200010008100000418000010008020100801000010008020100402000010008020080410000010008020014002000010004100000a010000100041000008880000100041000006020000100040800408010000100040800404020000100040800108080000100040200808800000100040200180020000100009000042010000100009000040880000100008801004080000100008800440010000100008800140080000100008201080010000100008200840800000100005000080180000100005000042020000100004801008080000100004800440020000100004201080020000100004200880100
def codes6 : List Nat := unpack 40 618 0x21445e7d02273e5e7d0022465b7d061b465b7d062a375b7d082a36597d06293b587d0b2936587d081b46577d052144577d022a3c577d04293c577d082a37577d022b3e557d0d1d3e557d102136557d063037537d122236537d02303c517d042f3c517d101f3c517d121d3c517d10213b517d083037517d0b2b44497d0b2f41497d0021455d7c0927385d7c0022485a7c061b485a7c0c1b425a7c002448597c0c2739597c002645587c062045587c092042587c0d2239567c062e37567c0e2437567c062c3a547c0e213a547c0d2638547c022c40517c042e3d517c092c3a517c11213a517c0c2e37517c142437517c0d22484b7c0c2d414b7c1422414b7c0d2645497c093141497c112641497c0022435f7b061b435f7b081b425f7b0021455e7b0927385e7b0021475c7b0521425c7b0b27385c7b0022485b7b061b485b7b0c1b425b7b081b48577b052145577b0c1b43577b0e1d3c567b082d36567b0f2236567b092b38557b092c36557b112136557b0e1f3c547b062c3b547b0e213b547b0b2b38547b0b2c36547b132136547b0e1f3d537b0c2d36537b142236537b0f1f3d517b111f3c517b141d3c517b092c3b517b11213b517b092b47497b0b2b45497b0122435f7a0322415f7a02283c5f7a0828375f7a0121455e7a091c415e7a0121475c7a0b1c415c7a04283c5c7a0122485b7a04283d5b7a0c28375b7a081a48597a071f43597a0c1a43597a071d47587a091a47587a0b1a45587a09283b587a0f1f3d527a111f3c527a141d3c527a092c3b527a11213b527a022b474f7a0d1d474f7a131d414f7a022b484e7a0d1d484e7a042b454e7a0d1f454e7a111f414e7a141d414e7a0d22484d7a0c2d414d7a1422414d7a092b474a7a0b2b454a7a0023435d7903273e5d790a27385d790023475a790523425a7905283e5a79002547587905254258790a2042587905283f5879012c3f55790d1c3f5579012e3e55790d1e3e55790d233955790d2538557901313e53790e233a5379052c3f5279052e3e52790f203e5279121e3c51790a2c3a51790f233a5179002e464e790d2a394e791227394e7913273e4c790e2a3c4c790d23474b791323414b7912283c4b7913273f4a790d254749790a3141497913254149790023455d780729385d780025485978072a395978012d3f56780e2537567801313e54780e233a5478141b3f527811203e5278101c405178121e3d517811233a51781425375178002d4650780e1b465078121b4250780e2a3750780031444f780e20444f781020424f780e293a4f780e2a3d4c78072d464b7812283d4b780e29404a78073144497810284049780a1b425f770023455e770729385e770023475c770523425c7705283e5c770a1b4857770523455777032a3d57770a2d365677111a3e5577072f3855771123365577131a3e54770e233b5477132336547703303d517711233b5177002f474f77052f424f770e293b4f771329364f77002f484e770030454e77112a364e771429364e770e2a3d4d77072f474977081a4662760a1f416276071d466176091a466176071f4461760c1a446176081b4660760521446076022a3c607604293c6076082a37607602333c5676171d3c567608333756760a3237567604333c5476171f3c547615233b547617213b547604333d5376171f3d53760c333753760532444f76191d414f7615293b4f760c34414d76152a3d4d760122436375032241637502283c637508283763750124476275012643627503264162750b1e41627508283a62750126456175022840617509283a6175151e3d5575182437557518223a53751826375375151b4750751520454e75061e466174042542617404283f6174151c3f5574151e3e557415233955741721395574152538557417243855741726385374192139527408353852741924385274152a394e741621474c741921424c741523474b741721474b741624474a740635434a741626434a740835424a741924424a74152547497417244749741726434974061c446373022342637302283e6373061e466273042542627304283f6273172239567317263854730c34395273093538527304344250730235424f730634484c731622484c730c34424c731722484b731822464b730635454a731626454a730935424a73172645497318264449730a1f4262720b29386072181d3e557209333855720b33385472161d474f72191d424f72161d484e72161f454e720634484d721622484d720c34424d7209334749720b33454972062f3a61711026366171151b3f5e711624375e71161d3c5d710834365d7106343a5b7116223a5b710635375b711626375b7106343b5a7116223b5a710b34365a711922365a7105323f597116243b59710835365971192436597102353c577108343a577108353757711924375771022b3e63700d1d3e63701021366370042b3f62700d1f3f62701224366270151b3f5f701624375f7015203e5c7016213a5c70161f3d5a700c34365a70161d405870093536587012323d4b7015303d4b701032404970152f4049700e1d3c636f082d36636f0f2236636f062e3b626f0e243b626f0b2b39626f083136626f0b2e36626f0f2636626f132436626f0e1d40616f093136616f112636616f13323d4b6f02313c606e082d3a606e0f223a606e083137606e0b2e37606e0f2637606e132437606e151e3d5e6e1824375e6e03323d5d6e181d3c5d6e18223a5b6e1826375b6e18223b5a6e033240596e18243b596e152d3b506e133237506e11323a4e6e152d404d6e15313d4d6e13323d4c6e151c3f5e6d151e3e5e6d1523395e6d1721395e6d1525385e6d1724385e6d03323e5d6d0833385d6d0a32385d6d1726385b6d0b33385a6d0b3339586d1232394e6d1530394e6d15313e4d6d13323e4c6d13323f4a6d032b3e636c0f1a3e636c0a2b38636c0a2c36636c0f2336636c141a3f616c073039616c142536616c052c3f606c052e3e606c0f203e606c161e3c5f6c161c405b6c18203e5b6c0735385b6c162c3b506c192b38506c192c36506c162e3b4f6c192b394f6c0f35364f6c192e364f6c162c404d6c14333c4b6c18303c4b6c0f3340496c042d3f606b02313e606b122239606b102638606b1722395f6b181d3e5d6b0933385d6b1726385c6b181f3f596b0c3339596b0a2d36636a131a3f626a0e253b626a0a3136626a132536626a052d3f606a131b3f606a181b3f5e6a161e3d5e6a0734395e6a033440576a03353d576a191e3d576a0e343b506a162d3b506a133436506a192d36506a1135364e6a0e34404d6a162d404d6a0e353d4d6a16313d4d6a13333d4b6a0e1d4661690e1f4461690230426169042f426169101f426169121d4261691529385e690434425b69161f435969161d475869191d42586904344357691032385569152f3855691032474969152f4749691332444969032b4662680f1a4662680130436268121a4362680330416268012f486168101a486168111a4661680130456168121a456168141a4461680f1b466068052c446068121b4360680f2a3760680134435f68171b435f680334415f68191c415c680134485b68171b485b68181b465b68182a375b680533455868191a45586818293b58680f33375668172c3b5468143337536818303753680d34484d681434414d68192b454a68062c4463670e214463671021426367062e4662670e2446626712244262671621455d670634485a671622485a670c34425a671624485967063545586716264558670935425867152d3f566715313e546706304362660830426266062f486166063045616609304261660c2f4261660634435f661622435f660834425f661621455e661621475c661921425c660634485b661622485b660c34425b66083448576619214557660c3443576611323e556613323e54661021476065082d4660650f224660650b2c446065132144606512224360651722435f651523455e651721455e651821445e651523475c651721475c651722485b651822465b6508334859650a324859650c3343596509334758650b334558651032474f65152f474f651332444f651032484e65152f484e651132464e651232454e651530454e651432444e650a2d41636410283c63640d254762640a314162641325416264073144616410284061640734435d6418293c5d640734475a6419283d5a640735435964172e3d556417313c5464172d40536417313d53640f344052640f353d5264192e3d526411353c52640d344750641334415064192d4150640d35454e641135414e64
def domain6 : List Nat := codes6.map (value table6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows6_ok : verified table6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans6_ok :
    PlaneTables.plans 41988 = codes6.map (rows table6) := by decide +kernel

def table7 : Nat := 0x10002000080212000010002000080141000010002000080114000010002000040842000010000820008041000010000820008014000010000820004042000010000810008201000010000810004202000010000810004104000010000804040041000010000804040014000010000440008210000010000440004140000010000420008840000010000410008a000000100004040802100000100004040408400000100001400400120000100001200800120000100001100801010000100001100408020000100000c00400410000100000c00400140000100000a00800410000100000a0080014000010000090080201000010000090040804000008002001000842000008002000800a02000008002000800904000008000820200012000008000820100042000008000810200101000008000810100202000008000810100104000008000805000041000008000805000014000008000804800201000008000440200110000008000440100140000008000410200900000008000405000840000008000404800a000000080001410000120000080001408001010000080001208008020000080001110008020000080000c10000410000080000c10000140000080000c08002010000080000a08008040000080000910008040000040020010080410000040020010080140000040020010040420000040020008082010000040020008042020000040020008041040000040020002400120000040020001400420000040004102041000000040004101082000000040004050040400000040004048042000000040004042400100000040004041400400000040001110080010000040001110040020000040001101400020000040001048400010000040000910040040000040000902400010000040000901400040000020020010088040000020020002801010000020020002408020000020020001802020000020020001801040000020008202080010000020008202040020000020008201080040000020008050040040000020008042400010000020008041400040000020004402041000000020004401082000000020004202088000000020004042408000000020004041802000000020001410080010000020001410040020000020001401400020000020001201800020000020001050800010000020000c10040040000020000c02400010000020000c01400040000020000a02800010000020000a0180004000001002001008840000001002000808a000000010020002801100000010020001801400000010008202080100000010008201080400000010008102041000000010008101082000000010008050040400000010008048042000000010008042400100000010008041400400000010001410080100000010001408041000000010001208088000000010001110088000000010001101801000000010001050800100000010001048408000000010000c10040400000010000c08042000000010000c02400100000010000c01400400000010000a02800100000010000a0180040000001000090240800000001000090180200
def codes7 : List Nat := unpack 40 668 0xc1d3f5d7e0c1f3c5d7e0c1e3f5b7e0727385b7e0c1d415a7e0c29355a7e0d27355a7e082f37567e0c2b37567e0c2c36567e072d38557e151f38557e0d2d36547e0d2f35547e012d3f517e0f2737517e152637517e122735517e082d414e7e0c2a414e7e0f24414b7e14243c4b7e0f293b4b7e0d2f3c4a7e1529384a7e081f405f7d0b1d3e5f7d0828375f7d0c1f3d5c7d062739597d052d3a537d161d3a537d161f39537d162237537d0e2e35537d162335537d012d3e527d112735527d052c40507d101f40507d131f3d507d102837507d052d3e4f7d161d3e4f7d062d3d4f7d082e404d7d1127394d7d1023404b7d13233d4b7d10283a4b7d16223e4a7d01243e5e7c0b1e3e5e7c06263b5e7c0c1e3f5c7c0727385c7c0627395a7c04273a587c072739587c062f39547c042e3b537c042f3a537c151e3a537c072f39537c152336537c072b40507c121e40507c131e3f507c122836507c042f3e4f7c151e3e4f7c062f3c4f7c082e404e7c1127394e7c0b2e3c4c7c0f273a4c7c15263a4c7c1227394c7c0e1b3e5d7b03243e5b7b0e1c3e5b7b0d1c40597b0e1b41587b111b3b577b032c40517b162537517b0a2f3e4d7b092d414c7b091d41617a0a1f3d617a092935617a00233d607a05253a607a083137577a091d45557a0a1f43537a05303a537a181d3a537a181f39537a182237537a182335537a002644527a012544527a01303e527a0525444f7a05303e4f7a181d3e4f7a06303d4f7a0a26454d7a0831414d7a0a323e4d7a0d25434a7a18223e4a7a0d313d4a7a0a1e3e627900293862790d2536627904204161790a1e3f617901204556790420455579062042557907313855790a1e45547906333954790d313654790a1e47537904333a5379171e3a5379073339537917233653790026475179012547517900323f517901313f517904333e4f79171e3e4f7906333c4f790a26454e790831414e790a323e4e790a26474c790a323f4c7917263a4c790520406078091e40607800243d607805253b607809283660780e2536607800343857781920355778091d4655780a1e48537805303b5378181d3b53780e303653780e3335537818243553780026485178012548517800343d51780a26464d780833404d780a26484c780a343d4c780b303d4c781828384a780d1b3d627703223f607705213f607702233d607707213d607703233c6077081b475777032244547705214454770d1b435477022644527705303f5077181d3f507707303d5077171f3d5077181f3c50770929424b7718223f4b7717233d4b7718233c4b7702243d607603243c60760e1c3c6076081b49577602343857761a1b385776081c4856760334385676022648517602343d51761a1b3d517603343c51760c303d4e760c333c4d761727384d7617243d4b760e333c4b7618243c4b76032838627502243d617503243c61750e1c3c61750322465475052146547503224953750521495375022443537503244253750e1c4253750226465275191c3c527505254950750c25434e750c313d4e7519213d4e750927424c751a213d4c750e1b416174032340607403283a60740b1b455774191b3a57740c31375774192137577406214855740e1b4555740027445274191b4152740029485074181f40507418283750740328444f740a27454d740c31414d741921414d740e31414b741823404b7418283a4b740d1c406273022441617302293b61730b1c455673191c3a567306214955730223465573072146557302244555730027475173002949507307334050730229464f730a27454e730c31414e731921414e730a27474c731a21414c7317273a4c73141b386272022b3a60720f1c3a6072121c39607212213660720120445e720833375e72081b475d72081c475b720121445a720f33375072172b3750721230365072172c3650721233355072022b444f720f1c444f720a2b474b721420424b720f333a4b72172b3a4b721233394b72172e384a72032a3b6171101b3b6171092d366171092f35617116203561710034385f711920355f71081c485c710334385c710121465971191c3959710c31365971192136597101214858710b1b4358710334395871002b485071032a464f71101b464f711320434b7110313b4b711021464a711631384a71091d455d700520445c70091e445c70181f385c700520455b70091e455b700620435b700a1e45597006333959700d313659700a1f43587005303a5870181d3a5870181f39587018223758701823355870002b44527011303652701133355270002c43517010313751700a2b454d701133394d701431384d700a2c434c7010303a4c70182a3a4c70182c394c700420445f6f0730385f6f171f385f6f0520445e6f091e445e6f181f385e6f0322445a6f0521445a6f0d1b435a6f0d1c42596f022b44526f0f1c44526f032a47516f101b47516f022c43516f121b43516f032c42516f1021444e6f172e384d6f0d2d36626e0d2f35626e042e3b606e042f3a606e151e3a606e072f39606e152336606e0124445e6e0b1e445e6e0d34365e6e0c1d475d6e0c1f425d6e0c1e475b6e012d47516e153237516e1a2e35516e141d49506e042f444f6e151e444f6e1422494b6e1424424b6e0d2f424a6e0a1f465f6d0024445f6d06303b5f6d0621485d6d0e1b455d6d0d1c485c6d0324445c6d0e1c445c6d0323465b6d0324455b6d0e1c455b6d141b46526d002f44526d131c44526d002e48516d163137516d0a2e464d6d1421464d6d0a2f454d6d0a2e484c6d1421484c6d16303a4c6d182d3a4c6d121c40606c002f3f606c131c3f606c191b3f5d6c02343e5d6c1a1b3e5d6c191c3f5b6c1a1c3e5b6c0027445a6c191b415a6c023441586c1a1b41586c172737586c111b49556c022c46556c121b46556c141b46546c002f44546c131c44546c141b49536c153337536c172f37536c1425494b6c1233404b6c13333f4b6c15333e4a6c172f3e4a6c072b40606b121e40606b131e3f606b122836606b191d3f5d6b04343e5d6b1a1d3e5d6b06343c5d6b191f3c5d6b0626495b6b0726465b6b191e3f5b6b1a1e3e5b6b0128445a6b191d415a6b1929355a6b043441586b1a1d41586b1a2935586b012c46566b192b37566b113436566b192c36566b062a49556b111d49556b042c46556b072a46556b0f1f46556b121d46556b141d46546b131e44546b141d49536b1326444e6b192a414e6b0f34414c6b1a2a414c6b14343c4c6b0f29464a6b052d3e626a161d3e626a062d3d626a052d3f616a161d3f616a072d3d616a151f3d616a161f3c616a191d3f5f6a04343e5f6a1a1d3e5f6a06343c5f6a191f3c5f6a0626485e6a05343e5e6a06343d5e6a191f3d5e6a042745596a062742596a052d45546a161d45546a062d43546a042e48536a052d47536a161d47536a072d43536a151f43536a161f42536a0f27454d6a1526454d6a1127424d6a15323e4d6a192e3c4d6a1028474b6a1228434b6a0328445a6902294659690229485869111b495769022c465769121b465769111c485669032c4656691625444e6916303e4e69182d3e4e6915333e4d69172f3e4d6916303f4c69182d3f4c69092d416168092e40606816253a60680b25445f680a343e5f680b303e5f680927445c680927455b680a274559680c3141596819214159681121485568092d4555680a2e485368142148536816303a5368182d3a53681425485068182c4050681625444f6816303e4f68182d3e4f680a2f3e626715204161670a2f3f61671920415e670b333e5e670c25475d670c313f5d6719213f5d671a213e5d670c333f5c670a27455a670c31415a671921415a670a274758671a2141586717273a58671121495567122146556715204555670a2e46546714214654670a2f4554670a2e49536714214953670a2f475367172e3b536715333a5367172f3a53671425495067123340506713333f506715333e4f67172f3e4f670e2a416166102340606613233d606610283a60660829485c660d26485c660e26445c660d343d5c660e26455b660e323e5b6619233d5b6619224159660d3240596619293959660b2a455766192a3a57661134395766192c39576611224855660e2a45556614224853661326445266192a4152661028444f660d2b406265132938626514283862650f2441616514243c61650f293b61650828475d6519223f5d651a223e5d6519233c5d650829495c650d26495c651a29385c651922415a650d32405a651929395a650b294258651a224158651a293958650b2b45566511323b5665192b3a566511224955650f2346556512224655650f2445556511244255651422465465142249536514244253651326475165123240516513323f51650f29464f650d2d3d626416223f606415233d60640e2e3c606416233c60640d343c5f640829485e640d26485e640e26445e640d343d5e640c294259640d27425964082d4757640c2a4757640c2c425764082e4856640c2c43566416224454640d2d4354640f2744526415264452640f294850640d25495f6317243e5f630929465e630e333e5e6318243e5e63112149576312214657631520455763092e465663092f455663162045566315333e5263172f3e5263162547516316313f5163
def domain7 : List Nat := codes7.map (value table7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows7_ok : verified table7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans7_ok :
    PlaneTables.plans 53256 = codes7.map (rows table7) := by decide +kernel

def choices : PlaneCSP.Domains := ![domain0,domain1,domain2,domain3,domain4,domain5,domain6,domain7]
private theorem represented : PlaneFinish.domains = choices := by
  funext i
  fin_cases i
  · exact lift 15 table0 codes0 rows0_ok plans0_ok
  · exact lift 240 table1 codes1 rows1_ok plans1_ok
  · exact lift 1808 table2 codes2 rows2_ok plans2_ok
  · exact lift 6432 table3 codes3 rows3_ok plans3_ok
  · exact lift 10305 table4 codes4 rows4_ok plans4_ok
  · exact lift 17026 table5 codes5 rows5_ok plans5_ok
  · exact lift 41988 table6 codes6 rows6_ok plans6_ok
  · exact lift 53256 table7 codes7 rows7_ok plans7_ok

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem result : StarSearch.tree 8 choices [] 0x393fd3cabd96e9357b771c7235a5853c958b2ae28d2aae6ac72aaf56e3726f5349c6e4d2355ced2a9369c5742b6caece59f4563b5d52c9a4935966975d1392b4f390e8e5fad92d8d59eb8a54d5313cb395c72b8e56e58dcdf3fa49ec95cb0c96369ab2490a56d4937a3af455cb5372b8e2d12b3aeae94cb2eb646e4ae532ad15715b348ad963b2c4ae72cba429a5646db913d2b4bcb9cf6d93b8ec892b23736ab2cf2ce1f6756dbac71c6d599abd34a9b34f5bd17d95db473369ceb357ad7a716bac39692a6aa556b1472d567b5c96b55c526574ae15634ac952aacb53555d175539b5fda5734f772cb5cf93efe72a69c3d5aabcf26e36aacf69556f48fb8aed235635757a372c374fed4ed4e3995977795b7b6ad92c7a4f745dddbe87d8acf74b3696d8d24d2b159348e66db96490fb1c4dc73e6e76a77227dfb92b748e54e3915727b3ab7d6dc3ea9d5557f5b9a297fe964e5aadc9cebafdab1b73d5dbb5e71ceae71adf4a535556f4cd349cdac555f1aad386bebdbfdb1af6b6dca9c4ef70fa957959eaafb56a6dcf52f48 = some 0 := by decide +kernel

theorem impossible : ¬ ∃ (P : Finset (Fin 111)) (K : PlaneGeometry.Cliques),
    PlaneGeometry.Cover P K ∧ PlaneGeometry.Seeded P K := by
  rintro ⟨P,K,c,s⟩
  have h := PlaneFinish.cover_feasible c s
  rw [represented] at h
  obtain ⟨f, available, consistent⟩ := h
  exact StarSearch.sound f consistent 8 choices [] _ _ (fun i _ => available i) result

end
end PlanIndex
end Catalog0
namespace Catalog1
section
namespace PlaneGeometry
open Finset
open scoped BigOperators
def stars : Finset (Finset (Fin 16)) :=
  {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

def vertices : Finset (Finset (Fin 16)) :=
  stars ∪ (Finset.univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

abbrev Vertex := ↥vertices
abbrev Cliques := Fin 111 → Finset Vertex

def seed : Finset (Finset Nat) :=
  {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256},{36,264,5120,10305,17026,32784}}

def code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
def mask (v : Vertex) : Nat := code v.val

def Cover (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  P.card = 95 ∧
  (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
  (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
  ∀ x y : Vertex, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
    (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)

def Seeded (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  ∀ b ∈ seed, ∃ p ∈ P, (K p).image mask = b

def block (K : Cliques) (p : Fin 111) : Finset Nat := (K p).image mask
def coords (m : Nat) : Finset Nat := m.bitIndices.toFinset
def allowed : Finset Nat := vertices.image code
def starMasks : Finset Nat := stars.image code

abbrev codedBlock := block
def rightMasks : List Nat := [17,18,20,24,33,34,36,40,66,68,72,129,132,136,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,8194,8200,8208,8224,8320,8448,8704,12288,16385,16388,16400,16416,16448,16640,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816]
def vertexMasks : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
def starList : List Nat := [15,240,1808,6432,10305,17026,41988,53256]
def compatible (x y : Nat) : Bool := decide (∀ b ∈ seed, ¬ (x ∈ b ∧ y ∈ b))

end PlaneGeometry
end

section
/- Geometry adapted from @denstu473, PR167466. -/
namespace PlaneGeometry
open Finset
open scoped BigOperators
theorem mask_injective : Function.Injective mask := by
  intro v w same
  have recover (x : Vertex) : (mask x).bitIndices.toFinset = x.val.image Fin.val := by
    rw [mask, code, ← Finset.sum_image (s := x.val) (g := Fin.val) (f := fun i => 2 ^ i)
      (fun _ _ _ _ h => Fin.ext h)]
    exact Finset.toFinset_bitIndices_sum_two_pow _
  apply Subtype.ext
  have h := (recover v).symm.trans ((congrArg (fun n : Nat => n.bitIndices.toFinset) same).trans (recover w))
  exact Finset.image_injective (fun _ _ h => Fin.ext h) h

theorem vertex_size (v : Vertex) :
    v.val.card = 2 + (if v.val ∈ stars then 2 else 0) := by
  by_cases hv : v.val ∈ stars
  · have size (s : Finset (Fin 16)) (hs : s ∈ stars) : s.card = 4 := by
      simp only [stars, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simpa [hv] using size _ hv
  · have row := (mem_union.mp v.property).resolve_left hv
    simpa [hv] using (mem_powersetCard.mp (mem_filter.mp row).1).2

theorem covers_coordinate {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P) (i : Fin 16) : ∃ v ∈ K p, i ∈ v.val := by
  have disjoint : Set.PairwiseDisjoint (K p : Set Vertex) Subtype.val := by
    intro x hx y hy ne
    exact (h.2.2.2 x y ne).2 p hp hx hy
  have weight := h.2.2.1 p hp
  have total : ((K p).biUnion Subtype.val).card = 16 := by
    rw [card_biUnion disjoint]
    simp only [vertex_size, sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
    rw [← sum_filter]
    simp only [sum_const, Nat.nsmul_eq_mul]
    omega
  have all : (K p).biUnion Subtype.val = Finset.univ := by
    apply eq_univ_of_card
    simpa using total
  exact mem_biUnion.mp (all ▸ mem_univ i)

theorem mask_coords (v : Vertex) : coords (mask v) = v.val.image Fin.val := by
  rw [coords,mask,code, ← Finset.sum_image (s:=v.val) (g:=Fin.val) (f:=fun i=>2^i)
    (fun _ _ _ _ h => Fin.ext h)]
  exact Finset.toFinset_bitIndices_sum_two_pow _

theorem block_allowed (K : Cliques) (p : Fin 111) : block K p ⊆ allowed := by
  intro m hm
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  exact mem_image.mpr ⟨v.val,v.property,rfl⟩

theorem block_partition {P : Finset (Fin 111)} {K : Cliques}
    (h : Cover P K) {p : Fin 111} (hp : p ∈ P) :
    (block K p).biUnion coords = Finset.range 16 := by
  ext i
  constructor
  · intro hi
    obtain ⟨m,hm,hi⟩ := mem_biUnion.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    rw [mask_coords] at hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr j.isLt
  · intro hi
    obtain ⟨v,hv,hiv⟩ := covers_coordinate h hp ⟨i,mem_range.mp hi⟩
    apply mem_biUnion.mpr
    refine ⟨mask v, mem_image_of_mem mask hv, ?_⟩
    rw [mask_coords]
    exact mem_image.mpr ⟨⟨i,mem_range.mp hi⟩,hiv,rfl⟩

theorem block_disjoint {P : Finset (Fin 111)} {K : Cliques}
    (h : Cover P K) {p : Fin 111} (hp : p ∈ P) :
    Set.PairwiseDisjoint (block K p : Set Nat) coords := by
  intro m hm n hn hmn
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
  change Disjoint (coords (mask v)) (coords (mask w))
  rw [mask_coords,mask_coords]
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,ha,hea⟩ := mem_image.mp hi
  obtain ⟨b,hb,heb⟩ := mem_image.mp hj
  have eq : a = b := Fin.ext (hea.trans heb.symm)
  exact Finset.disjoint_left.mp ((h.2.2.2 v w
    (fun e => hmn (congrArg mask e))).2 p hp hv hw) ha (eq ▸ hb)

theorem avoid_seed {P : Finset (Fin 111)} {K : Cliques}
    (h : Cover P K) (s : Seeded P K) {p : Fin 111} (hp : p ∈ P)
    (notSeed : block K p ∉ seed) {x y : Nat} (hne : x ≠ y)
    (hx : x ∈ block K p) (hy : y ∈ block K p) :
    ∀ b ∈ seed, ¬ (x ∈ b ∧ y ∈ b) := by
  intro b hb hxy
  obtain ⟨q,hq,hblock⟩ := s b hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  have at_q (z : Vertex) (hz : mask z ∈ b) : z ∈ K q := by
    rw [←hblock] at hz
    obtain ⟨a,ha,eq⟩ := mem_image.mp hz
    exact mask_injective eq ▸ ha
  have apart := (h.2.2.2 v w (fun e=>hne (congrArg mask e))).2 p hp hv hw
  obtain ⟨_,_,unique⟩ := (h.2.2.2 v w (fun e=>hne (congrArg mask e))).1.mp apart
  have eq := (unique p ⟨hp,hv,hw⟩).trans
    (unique q ⟨hq,at_q v hxy.1,at_q w hxy.2⟩).symm
  subst q
  apply notSeed
  change (K p).image mask ∈ seed
  rw [hblock]
  exact hb

theorem mask_mem_block (v : Vertex) (K : Cliques) (p : Fin 111) :
    mask v ∈ block K p ↔ v ∈ K p := by
  constructor
  · intro hv
    obtain ⟨w,hw,eq⟩ := mem_image.mp hv
    exact mask_injective eq ▸ hw
  · exact mem_image_of_mem mask

theorem coords_disjoint (v w : Vertex) :
    Disjoint (coords (mask v)) (coords (mask w)) ↔ Disjoint v.val w.val := by
  rw [mask_coords,mask_coords]
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Finset.disjoint_left.mp h (mem_image_of_mem Fin.val hi)
      (mem_image_of_mem Fin.val hj)
  · intro h
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,ha,hea⟩ := mem_image.mp hi
    obtain ⟨b,hb,heb⟩ := mem_image.mp hj
    have eq : a = b := Fin.ext (hea.trans heb.symm)
    exact Finset.disjoint_left.mp h ha (eq ▸ hb)

theorem coded_pair_unique {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {x y : Nat} (hx : x ∈ allowed) (hy : y ∈ allowed) (hne : x ≠ y) :
    Disjoint (coords x) (coords y) ↔
      ∃! p, p ∈ P ∧ x ∈ block K p ∧ y ∈ block K p := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  let a : Vertex := ⟨v,hv⟩
  let b : Vertex := ⟨w,hw⟩
  change Disjoint (coords (mask a)) (coords (mask b)) ↔
    ∃! p, p ∈ P ∧ mask a ∈ block K p ∧ mask b ∈ block K p
  rw [coords_disjoint]
  have hab : a ≠ b := fun e => hne (congrArg mask e)
  simpa only [mask_mem_block] using (h.2.2.2 a b hab).1

theorem block_card {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P) :
    (block K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8 := by
  rw [block, Finset.card_image_of_injective _ mask_injective]
  exact h.2.2.1 p hp

theorem star_mem (v : Vertex) : mask v ∈ starMasks ↔ v.val ∈ stars := by
  constructor
  · intro h
    obtain ⟨s,hs,he⟩ := mem_image.mp h
    let w : Vertex := ⟨s,Finset.mem_union_left _ hs⟩
    have eq : w = v := mask_injective he
    simpa only [←eq] using hs
  · intro h
    exact mem_image.mpr ⟨v.val,h,rfl⟩

theorem starred_block_card {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P) {s : Nat} (hs : s ∈ starMasks)
    (hsb : s ∈ block K p) : (block K p).card ≤ 7 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hsb
  have pos : 0 < ((K p).filter fun v => v.val ∈ stars).card :=
    Finset.card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,(star_mem v).mp hs⟩⟩
  have := block_card h hp
  omega


theorem block_compatible {P : Finset (Fin 111)} {K : Cliques}
    (h : Cover P K) (hs : Seeded P K) {p : Fin 111} (hp : p ∈ P)
    (hn : block K p ∉ seed) {x y : Nat} (hne : x ≠ y)
    (hx : x ∈ block K p) (hy : y ∈ block K p) : compatible x y = true :=
  decide_eq_true (avoid_seed h hs hp hn hne hx hy)

theorem pair_in_nonseed {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {x y : Nat} (hx : x ∈ allowed) (hy : y ∈ allowed) (hne : x ≠ y)
    (hd : Disjoint (coords x) (coords y))
    (hs : ∀ b ∈ seed, ¬ (x ∈ b ∧ y ∈ b)) :
    ∃ p ∈ P, x ∈ codedBlock K p ∧ y ∈ codedBlock K p ∧ codedBlock K p ∉ seed := by
  obtain ⟨p,⟨hp,hxp,hyp⟩,_⟩ := (coded_pair_unique h hx hy hne).mp hd
  exact ⟨p,hp,hxp,hyp,fun hb => hs _ hb ⟨hxp,hyp⟩⟩

theorem pair_blocks_unique {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {x y : Nat} (hne : x ≠ y) {p q : Fin 111} (hp : p ∈ P) (hq : q ∈ P)
    (hxp : x ∈ codedBlock K p) (hyp : y ∈ codedBlock K p)
    (hxq : x ∈ codedBlock K q) (hyq : y ∈ codedBlock K q) : p = q := by
  have hd : Disjoint (coords x) (coords y) := block_disjoint h hp hxp hyp hne
  obtain ⟨_,_,hu⟩ := (coded_pair_unique h (block_allowed K p hxp)
    (block_allowed K p hyp) hne).mp hd
  exact (hu p ⟨hp,hxp,hyp⟩).trans (hu q ⟨hq,hxq,hyq⟩).symm

end PlaneGeometry
end

section
namespace PlaneGeometry
open Finset
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_stars : ∀ s ∈ stars, code s ∈ vertexMasks.toFinset := by
  intro s hs
  rw [List.mem_toFinset]
  simp only [stars, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : code ({0,1,2,3} : Finset (Fin 16)) = 15 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({4,5,6,7} : Finset (Fin 16)) = 240 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({4,8,9,10} : Finset (Fin 16)) = 1808 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({5,8,11,12} : Finset (Fin 16)) = 6432 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({0,6,11,13} : Finset (Fin 16)) = 10305 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({1,7,9,14} : Finset (Fin 16)) = 17026 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({2,10,13,15} : Finset (Fin 16)) = 41988 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
  · have hc : code ({3,12,14,15} : Finset (Fin 16)) = 53256 := by norm_num [code, Finset.sum_insert, Fin.ext_iff]
    rw [hc]
    decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem raw_pairs : ∀ a b : Fin 16, a ≠ b →
    (¬ (a ∈ ({0,1,2,3} : Finset (Fin 16)) ∧ b ∈ ({0,1,2,3} : Finset (Fin 16)))) →
    (¬ (a ∈ ({4,5,6,7} : Finset (Fin 16)) ∧ b ∈ ({4,5,6,7} : Finset (Fin 16)))) →
    (¬ (a ∈ ({4,8,9,10} : Finset (Fin 16)) ∧ b ∈ ({4,8,9,10} : Finset (Fin 16)))) →
    (¬ (a ∈ ({5,8,11,12} : Finset (Fin 16)) ∧ b ∈ ({5,8,11,12} : Finset (Fin 16)))) →
    (¬ (a ∈ ({0,6,11,13} : Finset (Fin 16)) ∧ b ∈ ({0,6,11,13} : Finset (Fin 16)))) →
    (¬ (a ∈ ({1,7,9,14} : Finset (Fin 16)) ∧ b ∈ ({1,7,9,14} : Finset (Fin 16)))) →
    (¬ (a ∈ ({2,10,13,15} : Finset (Fin 16)) ∧ b ∈ ({2,10,13,15} : Finset (Fin 16)))) →
    (¬ (a ∈ ({3,12,14,15} : Finset (Fin 16)) ∧ b ∈ ({3,12,14,15} : Finset (Fin 16)))) →
    2^a.val + 2^b.val ∈ vertexMasks := by
  intro a b hab h0 h1 h2 h3 h4 h5 h6 h7
  fin_cases a <;> fin_cases b <;> simp_all [vertexMasks, Fin.ext_iff]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked_pairs (a b : Fin 16) (hab : a ≠ b)
    (hg : ∀ s ∈ stars, (({a,b} : Finset (Fin 16)) ∩ s).card ≤ 1) :
    code {a,b} ∈ vertexMasks.toFinset := by
  have hgood : ∀ s ∈ stars, ¬ (a ∈ s ∧ b ∈ s) := by
    intro s hs hh
    have sub : ({a,b} : Finset (Fin 16)) ⊆ {a,b} ∩ s := by
      intro t ht
      refine mem_inter.mpr ⟨ht, ?_⟩
      rcases mem_insert.mp ht with rfl | ht
      · exact hh.1
      · exact (mem_singleton.mp ht) ▸ hh.2
    have hc := Finset.card_le_card sub
    have hd := hg s hs
    rw [Finset.card_pair hab] at hc
    omega
  rw [List.mem_toFinset]
  simpa [code, Finset.sum_pair hab] using raw_pairs a b hab
    (hgood ({0,1,2,3} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({4,5,6,7} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({4,8,9,10} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({5,8,11,12} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({0,6,11,13} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({1,7,9,14} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({2,10,13,15} : Finset (Fin 16)) (by simp [stars]))
    (hgood ({3,12,14,15} : Finset (Fin 16)) (by simp [stars]))


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem allowed_subset : allowed ⊆ vertexMasks.toFinset := by
  intro m hm
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
  rcases mem_union.mp hs with hs | hs
  · exact checked_stars s hs
  · obtain ⟨hc,hgood⟩ := mem_filter.mp hs
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hc).2
    exact checked_pairs a b hab hgood
end PlaneGeometry
end

section
namespace PlaneBitEnum

def code (S : Finset Nat) : Nat := ∑ i ∈ S, 2^i

def enumerate (rows : List Nat) (coord : Nat → Nat) (compatible : Nat → Nat → Bool) :
    Nat → Nat → List Nat → List Nat
  | 0, r, _ => if r = 0 then [0] else []
  | fuel+1, r, chosen => if r = 0 then [0] else
    rows.flatMap fun b =>
      if (coord b).testBit r.log2 && (coord b &&& r == coord b) && chosen.all (compatible b) then
        (enumerate rows coord compatible fuel (r ^^^ coord b) (b::chosen)).map (2^b + ·)
      else []

theorem complete {rows : List Nat} {coord : Nat → Nat} {compatible : Nat → Nat → Bool}
    {fuel r : Nat} {chosen : List Nat} {S : Finset Nat}
    (allowed : ∀ b ∈ S, b ∈ rows)
    (nonzero : ∀ b ∈ S, coord b ≠ 0)
    (cover : ∀ i, r.testBit i = true ↔ ∃ b ∈ S, (coord b).testBit i = true)
    (unique : ∀ b ∈ S, ∀ c ∈ S, ∀ i, (coord b).testBit i = true → (coord c).testBit i = true → b = c)
    (past : ∀ b ∈ S, ∀ c ∈ chosen, compatible b c = true)
    (pairs : (S : Set Nat).Pairwise (fun b c => compatible b c = true))
    (budget : S.card ≤ fuel) : code S ∈ enumerate rows coord compatible fuel r chosen := by
  induction fuel generalizing r S chosen with
  | zero =>
    have empty : S=∅ := Finset.card_eq_zero.mp (by omega)
    have hr : r=0 := by
      by_contra hn
      simpa [empty] using (cover r.log2).mp (Nat.testBit_log2 hn)
    simp [enumerate,code,empty,hr]
  | succ fuel ih =>
    by_cases zero : r=0
    · have empty : S=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        have hit := (cover (coord b).log2).mpr ⟨b,hb,Nat.testBit_log2 (nonzero b hb)⟩
        simp [zero] at hit
      simp [enumerate,zero,empty,code]
    obtain ⟨b,hb,pivot⟩ := (cover r.log2).mp (Nat.testBit_log2 zero)
    have within : coord b &&& r = coord b := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      cases hi : (coord b).testBit i with
      | false => rfl
      | true => simp [(cover i).mpr ⟨b,hb,hi⟩]
    have reduced : ∀ i, (r ^^^ coord b).testBit i = true ↔
        ∃ c ∈ S.erase b, (coord c).testBit i = true := by
      intro i
      rw [Nat.testBit_xor]
      by_cases bit : (coord b).testBit i = true
      · have used := (cover i).mpr ⟨b,hb,bit⟩
        simp only [bit,used,Bool.xor_self,Bool.false_eq_true,false_iff]
        rintro ⟨c,hc,hit⟩
        exact (Finset.mem_erase.mp hc).1 (unique c (Finset.mem_of_mem_erase hc) b hb i hit bit)
      · have off : (coord b).testBit i = false := Bool.eq_false_iff.mpr bit
        simp only [off,Bool.xor_false,cover i]
        constructor
        · rintro ⟨c,hc,hit⟩
          exact ⟨c,Finset.mem_erase.mpr ⟨fun eq => bit (eq ▸ hit),hc⟩,hit⟩
        · rintro ⟨c,hc,hit⟩
          exact ⟨c,Finset.mem_of_mem_erase hc,hit⟩
    have tail := ih
      (fun c hc => allowed c (Finset.mem_of_mem_erase hc))
      (fun c hc => nonzero c (Finset.mem_of_mem_erase hc)) reduced
      (fun c hc d hd => unique c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd))
      (by
        intro c hc d hd
        obtain ⟨hne,hcS⟩ := Finset.mem_erase.mp hc
        rcases List.mem_cons.mp hd with rfl|hd
        · exact pairs hcS hb hne
        · exact past c hcS d hd)
      (pairs.mono (Finset.erase_subset _ _))
      (by rw [Finset.card_erase_of_mem hb]; omega)
    rw [enumerate,if_neg zero]
    apply List.mem_flatMap.mpr
    refine ⟨b,allowed b hb,?_⟩
    have pc : chosen.all (compatible b) = true := List.all_eq_true.mpr (past b hb)
    simp only [pivot,within,beq_self_eq_true,pc,Bool.and_self,if_true]
    apply List.mem_map.mpr
    refine ⟨code (S.erase b),tail,?_⟩
    simpa [code,Nat.add_comm] using Finset.sum_erase_add S (fun i=>2^i) hb
end PlaneBitEnum
end

section
namespace PlaneBitCandidates
open Finset PlaneGeometry
def coord (i : Nat) : Nat := rightMasks[i]!
def links : List Nat := [4722366482869645212670,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645209567,4685472959537853890495,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645212670,4722366482869645213695,4722366482869645209567,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4685454927545010880447,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4722366482869645213695,4722366482869645213695,3541701678657752268799,4722366482869645213695,4722348450876802072575,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,2360894439312624451583,4722348450876802072575,4092866802570307174335,4722366412432147939327,4722366482869645213695,4722366482869645213695,2360894439312624451583,3541701678657752268799,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722348450876802072575,4722366482869645213695,3541701678657752268799,4722366482869645213695,2360894439312624451583,4722366482869645213695,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722366482869645213695,4722366482869645213695,4685472959537853890495,4722366482869645213695,4722366482869645213695,4722366482869645213695,4129760290717726408703,3541701678657752268799,2360894439312624451583]
def compatible (i j : Nat) : Bool := (links[i]!).testBit j
def available : Nat → List Nat
  | 15 => [18,19,23,24,28,30,34,35,36,37,41,42,44,48,51,53,57,59,60,62,65,66,67,68]
  | 240 => [14,15,20,21,22,26,27,32,33,37,38,39,40,47,51,53,55,59,60,62,63,64,70,71]
  | 1808 => [4,6,7,8,9,10,11,13,31,32,33,35,38,39,40,42,46,47,50,53,54,55,57,61,62,63,64,66,67,68]
  | 6432 => [1,2,3,8,9,11,12,13,20,21,22,24,25,26,27,30,46,47,48,52,54,55,58,60,62,63,64,65,67,68]
  | 10305 => [1,2,3,7,13,15,16,19,21,22,23,26,27,28,30,39,40,41,43,44,55,56,57,59,60,64,66,68,69,70]
  | 17026 => [2,3,4,7,9,14,16,18,25,27,28,29,32,33,34,37,38,40,41,42,47,48,49,51,53,63,66,67,69,71]
  | 41988 => [1,3,4,5,7,8,11,13,14,15,18,19,20,22,23,24,33,34,35,36,38,39,41,42,43,56,57,58,59,61]
  | 53256 => [0,1,2,4,6,8,9,11,14,15,18,19,20,21,23,24,26,28,29,30,31,32,34,35,37,48,49,50,51,52]
  | _ => []
def generated (s : Nat) : List Nat := PlaneBitEnum.enumerate (available s) coord compatible 6 (65535 ^^^ s) []
def table : Nat → List Nat
  | 15 => [37039859603148374016,37046610604543180800,37046610672205955072,37478956133622218752,38048665884254273536,38055416885649080320,41505178632881438720,41505178701340868608,41505191792660971520,74363722989958070272,74372444264666759168,74940183741188276224,74940196900967809024,74942151832658509824,74948905015896965120,78398664582082330624,78398664649745104896,78398679923705511936,147718366982354501632,147720321846382428160,147720337188005609472,148150712443770765312,148159420559496577024,148729128127488327680,148735881310726782976,152185640876115492864,152185640944574922752,152185656217738674176,295292319572030652416,295294274503721353216,295724651873667383296,295724651942126813184,295733373148376072192,296303082899008126976,296309833900402933760,299759593465791643648,299759593534251073536,299759608807414824960]
  | 240 => [9261653320886386688,9268408170571661312,9799974213843419136,9808839992779210752,9808839997072080896,10378545895330283520,10378545899623153664,10385300745015558144,10385300749308428288,13835059292236972032,18485025082863255552,18491780207426420736,19023345975820288000,19023346800452960256,19032212029697949696,19601917657307152384,19601917661600022528,19601918486232694784,19608672781870317568,19608672786163187712,23058431329091731456,1180627790664235515904,1180627790939113406464,1180629901597778903040,1180636656722342068224,1181168222486443065344,1181744683238679412736,1181744683513557303296,1185203307015145816064,1185203307290023706624,1185203307844007378944,2361221522306604466176,2361221522581546336256,2361228277431167631360,2361228277431231610880,2361759843199561498624,2361759844024194170880,2362336303951797846016,2362336304226675736576,2362336304776430518272,2365794927728264249344,2365794928003142139904,2365794928552832942080,2365794928552896921600]
  | 1808 => [9259475635024167040,9260531133974577280,9268408067488219520,9367558727546176512,9367561996016295936,9367628546534539776,9367629096290353408,9368613678888256512,9368613683183223296,9368614226496586752,9368614232939036928,9376494426332865024,9376494428480348416,11529289812859166784,11530341495731126912,11530341495731127360,11530342045486940544,11538222245323219264,13835058639397716608,13835058639397717056,13835059189153530240,13835062455476166720,18464903642113638464,18465888774467354752,18465888778762321984,18473765705833513600,18473765705833514048,18482918040623120400,18483903177271803920,18491780104342995984,18591000308511408640,18591004401615243264,18591985440865125376,18591985445160092160,18599866465335118848,18599866469630085632,20752732218458114112,20753713257707995776,20753713257707996224,20753714082341717008,20761594282177989248,20761594282177989696,20761594282177995280,23058430401374585472,23058430401374585920,23058431226008306704,23058434494478420096,23058434494478426128,23058434498773387328,73805062195963233280,73805065464433352704,73805132014951596544,73805132564707410176,73806117147305313280,73806117151600280064,73806117701356093696,73813997896897405184,73823075769838994432,73823079867237795840,73823146138583171328,73823150229539522560,73824131268789404672,73824131275231854848,73832012293259398144,73832012299701848320,76092889947673993728,76092890772307708928,76092960591296072192,76092961141051885824,78398662590290993664,78398662592438477056,78398662867316378624,78398662871611345408,78398663414924708864,78398663421367159040,147592038490801438848,147592108309789802560,147593093442143518848,147593093446438486080,147610052064677200000,147610122708299284496,147611107563627610240,147611107844947968016,147618988588097603712,147618988588097609744,147718138425669328896,147718139254598010880,147718209069291407360,147718209616899737600,149879866242512199744,149879867067145914496,149879867067145920528,149879936886134278208,152185638885129199680,152185639162154584192,152185639162154590224,152185639166449551424,152185639709762914432,152185639709762920464,295165994348947964032,295165994353242931264,295174926781412016512,295174926785706983744,295184008751752413200,295184079114054139920,295192941177774015504,295192941184216465680,295292091015345734656,295292091019640701440,295292161381942428160,295292161384089911552,297453818832188605056,297453818832188605504,297453819656822326288,297453889200932782400,297453889475810689552,297453890025566503184,299759591474805604992,299759591474805605440,299759591476953088384,299759591481248055616,299759591751830995984,299759591756125962768,299759592299439326224,299759592305881776400]
  | 6432 => [9259471203708436488,9259541572452614146,9259682308934344704,9259682309928386816,9263904434574852360,9511672782826504200,9511672782828601348,9511743151570681858,9511883888052412416,9511883888054505472,9516106012700971016,9516106012700975108,9516106012768079874,10376363910222581768,10376363910222585860,10376434278966759426,10376575016440439040,10376575016442532096,10380797141088997640,10380797141089001732,10380797141089001986,13835058055366053896,13835058055366057988,13835058055433162754,13835058056358002952,13835058056360100100,13835058056360100354,18464899210797907972,18465039947346743296,18465039948273680896,18469262072920146440,18483054345755566080,18483054345856223232,18735115188424409092,18735255924873633792,18735255924875726848,18735255924973244416,18735255924974290944,18739478049522192392,18739478049522196484,18739478049622853636,19599806315821533188,19599947053294166528,19599947053297306112,19604169177943771656,23058430092187275272,23058430092187279364,23058430092287936516,23058430093211730440,36911572914823761920,36911572915750699520,36911643283500830720,36911643284492779776,36916006145623073280,36916006145690177792,36929587313333241856,36929657682010310656,36929657683001213184,36934020544099000576,36934020544199657728,37181788892450263040,37181788892451309568,37181859261127331840,37181859261128378368,38046480020771185152,38046480020774324736,38046550389515358464,38046550389516404992,41505174165882151168,41505174165884244224,41505174165914657280,41505174165917796864,41505174165981761792,41505174165982808320,147592037358005911560,147592037358008008708,147592107726750089218,147592248463231819776,147592248463233912832,147596470587880378376,147596470587880382468,147596470587947487234,147610051756514344968,147610122125258522626,147610262861740253184,147610262861743392768,147614484986356310018,147614484986389858312,147614484986456967170,148726944463028490248,148726944463028494340,148726944463029536776,148726944463031633924,148727014831772667906,148727014831773714434,152185638608139460610,152185638608141553666,152185638608171962376,152185638608171966468,152185638608173008904,152185638608175106052,152185638608239071234,152185638608240117762,295165989946757480452,295166060315434549252,295166201052910322176,295166201052975333632,295170423177556787720,295170423177623896324,295170423177623896578,295184074713910476802,295184215451386249472,295184215451483767040,295188437576032715016,295436205924383981572,295436276293028544514,295436276293061050372,296300897052704899592,296300967421449076996,296300967421449077250,299759591197815865608,299759591197817962756,299759591197817963010,299759591197848371720,299759591197915480324,299759591197915480578]
  | 10305 => [18482775069894901760,18482775070024925184,18482790463183519752,18518802767402237952,18518802767532261376,18518810463983173632,18518810464113197056,18518819260202033152,18518819261007331456,18590861460945502208,18590861461886664704,18590876854106193924,18590876855045259272,19023205926606733320,19023207025306771456,19023207026112069760,19023213622248603652,19023213622376529928,19023213622378627076,19023222418467463172,19023222419272761476,19599666677836939272,19599667777342275712,19599667777348116480,19599674374417874952,19599683170502967428,73823007290952253440,73823007291958394880,73823022684110848008,73823022684177956866,73823022685116989448,73859034438768787456,73859034439709949952,73859034988459589632,73859034989465731072,73859042685040525312,73859042685105504256,73859051481129361408,74363437597973282824,74363437597975379972,74363438147731193858,74363439246234099712,74363445843303858184,74363445843305955332,74363445843370967042,74363454639394791428,74939898349203488776,74939898349205585924,74939898898961399810,74939899998470447104,74939906595540205576,74939906595542302724,74939906595542335490,74939915391631138820,74939915391631171586,295183936175537684480,295183936175667707904,295183951568826302472,295219963323289239552,295219963323419262976,295219963873045020672,295219963873175044096,295219980365643972736,295292022566523305984,295292022566588284928,295292037959681900552,295292037959748976644,295292037959749009410,295724366481554669572,295724366481682595848,295724366481684692996,295724367031243374600,295724367031310483458,295724367031440506882,295724368130748711040,295724383523909402756,296300827233723940872,296300827783479721992,296300828882985058432,296300844276145750148,296300844276145782914,590331839706562560008,590331841354823376896,590331847951893135368,590331847951960244226,590331847952090267650,590331856748179103746,590331856748984402050,590367868502769934336,590367868503575232640,590367869052330713088,590367876748905808000,590439926097613160456,590439926097615257604,590439926647371071490,590439927745873977344,590439934342943735816,590439934342945832964,590439934343010844674,590439943139034669060,591448732413076709380,591448732962832523266,591448740659407618178,1180627650064455041032,1180627651713521156224,1180627651713721999360,1180627651714527297664,1180627658310791757832,1180735736455377715204,1180735736456316780552,1180735737005066420232,1180735737005133529090,1180735737006072561672,1180735738104577597440,1180735744701647355912,1180735744701714432004,1180735744701714464770,1181168082019738984452,1181168082020544282756,1181168082569494798338,1181168082570300096642,1181168090265874858116,1181744542771774488708,1181744543321530302594,1181744551018111205508,1181744551018111238274]
  | 17026 => [9223513891303325696,9223514977930051584,9223517189838012416,9223654620201746432,9223654748782329984,9223657918736433152,9223658047317016704,9223936103634173952,9223936223759040520,9223937190260899840,9223937194958323712,9223939402168860672,9223939522293727240,9225624953896829056,9225626040523554944,9225626044550087168,9225626173130670720,9225628239278374920,9225628243573342212,9225628372153925764,9232379240673181704,9232379244968148996,9232379253826322560,9232379373548732548,73787117324921274368,73787117444643684356,73787118149051875328,73787118149554946048,73787119235678601216,73787119236181671936,73787119368788787712,73787121567812042756,73787258049122271232,73787258053819695104,73787258877950296064,73787258878453366784,73787262172290629632,73789228374361636872,73789228378656604164,73789228386843886080,73789228506968752648,73789230302298636800,73789232497026924552,73789232501321891844,73795983498421731336,73795983498924802056,73795983502716698628,73795983503219769348,73795983511407051264,73795983631531917832,147574093619491045376,147574094444124717056,147574095530751442944,147574095663627042832,147574234348389466112,147574234476970049664,147574235173023137792,147574235301603721344,147574515831821893632,147574515951946760200,147574516656455565312,147574516776580431880,147574517743082291200,147576204668931407880,147576204673226375172,147576204801806958724,147576205506215149696,147576205506315812880,147576205626440679448,147576206592841875584,147576206592942538768,147582959793494573064,147582959797789540356,147582959806245306384,147582959926370123908,147582959926370172952,590295951388520219136,590295952213422374928,590295953300049100816,590295953432656216592,590295955631679471636,590296092113392107648,590296092117418639872,590296092245999223424,590296092942320795664,590296096236057395328,590296096236158058512,590296373588368818184,590296373592663785476,590296373600851067392,590296373720975933960,590296375516305818112,590296377711034105864,590296377715329073156,590304817562792230936,590304817567087198228,590304817575173816960,590304817575274480144,590304817695399346712,2361183382447457566724,2361183384371602670080,2361183384371871154192,2361183386570625925124,2361183523185214161024,2361183524009344761984,2361183524009445425168,2361183524009847832704,2361183527307980111888,2361185493509782635016,2361185493510051070084,2361185494334684790808,2361185495433693102720,2361185495433793765904,2361185497632716357764,2361185497632817020948,2361192248634111164548,2361192248634211827732,2361192248634345800200,2361192248634614235268,2361192248634614284312]
  | 41988 => [72057877514682624,72057877523071008,72057903280029728,72057903292383360,72057937635581984,72057937635836288,72058152392329216,72058152400977936,72058178154791040,72058178157936656,72058178170273920,72058212513482880,72058212513488912,72062000675946528,72062000682797056,72062026445258880,72062026448388128,72062026448404496,72062060803940384,72062060803950720,72062060803956752,72066398722195488,72066398729289984,72066398737678368,72066398737694736,72066458850443648,144115471560998914,144115480138350848,144115480150450176,144115497317957634,144115497330311176,144115531673509890,144115531673764104,144115755012857856,144115755015997440,144115755028340736,144115772192718856,144115772208201736,144115806551410696,144117395690619136,144117395705858048,144117421463060736,144117455818612992,144119594713874434,144119603303325696,144119603306465280,144119620483186696,144119620486316034,144119654841868290,144119654841878536,144123992760123394,144123992775606274,144124001352958208,144124052888371464,288230659628466178,288230668214206496,288230668217917440,288230685397778440,288230719749619752,288230719749619842,288230943088967808,288230943092113424,288230943095808000,288230960275669000,288230994627526680,288232583766474784,288232583773325312,288232609535787136,288232609538916384,288232609538932752,288232643894468640,288232643894478976,288232643894485008,576461044369596672,576461044377985056,576461061549457672,576461061557846056,576461061557846146,576461319255885952,576461319255891984,576461336435752984,576462959925004544,576462959933392928,576462985687466368,576462985690611984,576463020046158208,576463020046164240,576465158948259842,576465167530860576,576465167534000160,576465184710721576,576465184710721666,576465184713867282,576465219069413416,576465219069413506,576465219069419538,576469557003157522,576469565577363840,576469565580509456,576469617115922712,2305843284100259842,2305843284100514056,2305843284108902440,2305843284108902530,2305843558978160648,2305843558986809368,2305845208238268448,2305845208238522752,2305845208241408032,2305845208241668368,2305845208245362944,2305845208253751328,2305845208253761664,2305845208253767696,2305847407261777960,2305847407261778050,2305847407264923666,2305847407268618242,2305847407268628488,2305851805308026920,2305851805308027010,2305851805311172626,2305851805315121416,2305851805323509800,2305851805323509890,2305851805323526168]
  | 53256 => [281477394203136,281477394991104,281477662638144,281477663686672,281478199246912,281478200295440,281478206341632,281478214729792,281479347439616,281479356088336,281479541686528,281479556925440,281479816972288,281480353825024,281480362229776,281509404868672,281509405917200,281509411963392,281509420351552,281509605966336,281509606998272,281509874401344,281509875449872,281612417237312,281612418285840,281612424088064,281612432476224,562952639348740,562952640397313,562953175957508,562953177006081,562953191440388,562954332798977,562954786832386,562955323441154,562955338924034,562955338940417,562967201972736,562967202760704,562967672293376,562968208114176,562968209146112,562984381579268,562984382627841,562984397062148,562984851111940,562984852144130,562984852160513,563087393947908,563087393948162,563087394736130,563087394996481,563087409186820,1125902324072452,1125902325121025,1125902339555332,1125904277569537,1125904471556098,1125904487038978,1125904487055361,1125917155131456,1125917156179984,1125917162226176,1125917170614336,1125917356229120,1125917357261056,1126037347106882,1126037348155410,1126037354201348,1126037354201602,1126037354217985,1126037362589762,1126037362606100,1126037362606145,2251802246383620,2251802506430468,2251803043299841,2251803051687956,2251803051688001,2251804393867266,2251804653914114,2251805190783233,2251805199171602,2251817069054464,2251817077442624,2251817264089344,2251818068345152,2251818069393680,2251834248921601,2251834257309716,2251834257309761,2251834442907908,2251834442908162,2251834443956481,2251834711343170,2251834712391698,2251937261029636,2251937261029890,2251937269418050,4503602043553796,4503602043814401,4503602312249364,4503602312249409,4503602848858132,4503602848858177,4503604191037442,4503604191297793,4503604459733010,4503604996341778,4503616874612800,4503616874873360,4503617075710464,4503617344145472,4503617880998208,4503617881014800,4503634054479892,4503634054479937,4503634255560964,4503634255561218,4503634255577601,4503634523996226,4503634524012564,4503634524012609,4503737066588226,4503737066848532,4503737066848577,4503737066848786]
  | _ => []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check15 : (generated 15).all (fun v => decide (v ∈ table 15)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check240 : (generated 240).all (fun v => decide (v ∈ table 240)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check1808 : (generated 1808).all (fun v => decide (v ∈ table 1808)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check6432 : (generated 6432).all (fun v => decide (v ∈ table 6432)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check10305 : (generated 10305).all (fun v => decide (v ∈ table 10305)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check17026 : (generated 17026).all (fun v => decide (v ∈ table 17026)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check41988 : (generated 41988).all (fun v => decide (v ∈ table 41988)) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check53256 : (generated 53256).all (fun v => decide (v ∈ table 53256)) = true := by decide +kernel

theorem checked {s : Nat} (hs : s ∈ starList) :
    (generated s).all (fun v => decide (v ∈ table s)) = true := by
  simp [starList] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check15
  · exact check240
  · exact check1808
  · exact check6432
  · exact check10305
  · exact check17026
  · exact check41988
  · exact check53256

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem roundtrip : ∀ v ∈ rightMasks, coord (rightMasks.idxOf v) = v ∧ rightMasks.idxOf v < 72 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem inverse : ∀ i ∈ range 72, rightMasks.idxOf (coord i) = i := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem coord_nonzero : ∀ i ∈ range 72, coord i ≠ 0 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem compatible_eq : ∀ i ∈ range 72, ∀ j ∈ range 72,
    compatible i j = PlaneGeometry.compatible (coord i) (coord j) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem available_iff : ∀ s ∈ starList, ∀ i ∈ range 72,
    i ∈ available s ↔ Disjoint (coords (coord i)) (coords s) ∧ PlaneGeometry.compatible (coord i) s = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem only_right : ∀ s ∈ starList, ∀ v ∈ vertexMasks,
    v ≠ s → Disjoint (coords v) (coords s) → PlaneGeometry.compatible v s = true → v ∈ rightMasks := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem star_eq : starList.toFinset = starMasks := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem full_coords : coords 65535 = range 16 := by decide +kernel

def encode (B : Finset Nat) : Nat := PlaneBitEnum.code (B.image rightMasks.idxOf)

theorem code_bit (S : Finset Nat) (i : Nat) : (PlaneBitEnum.code S).testBit i = true ↔ i ∈ S := by
  rw [←Nat.mem_bitIndices,←List.mem_toFinset]
  rw [PlaneBitEnum.code,Finset.toFinset_bitIndices_sum_two_pow]

theorem bit_coords (v i : Nat) : v.testBit i = true ↔ i ∈ coords v := by
  simp [coords]

/-- Every compatible, star-containing exact coordinate partition is certified by the numeric table. -/
theorem represented {B : Finset Nat} {s : Nat}
    (hs : s ∈ starMasks) (hsB : s ∈ B) (ha : B ⊆ vertexMasks.toFinset)
    (hu : B.biUnion coords = range 16)
    (hd : (B : Set Nat).Pairwise (fun v w => Disjoint (coords v) (coords w)))
    (hc : (B : Set Nat).Pairwise (fun v w => PlaneGeometry.compatible v w = true))
    (hb : B.card ≤ 7) : encode (B.erase s) ∈ table s := by
  have hslist : s ∈ starList := by
    rw [←List.mem_toFinset,star_eq]
    exact hs
  have right {v : Nat} (hv : v ∈ B.erase s) : v ∈ rightMasks := by
    obtain ⟨hne,hvB⟩ := mem_erase.mp hv
    exact only_right s hslist v (List.mem_toFinset.mp (ha hvB)) hne (hd hvB hsB hne) (hc hvB hsB hne)
  have inj : Set.InjOn rightMasks.idxOf (B.erase s : Set Nat) := by
    intro v hv w hw e
    have ev := (roundtrip v (right hv)).1
    have ew := (roundtrip w (right hw)).1
    exact ev.symm.trans ((congrArg coord e).trans ew)
  have coverAll (i : Nat) : (65535 : Nat).testBit i = true ↔ ∃ v ∈ B, v.testBit i = true := by
    rw [bit_coords,full_coords,←hu,mem_biUnion]
    simp only [←bit_coords]
  have unique : ∀ v ∈ B, ∀ w ∈ B, ∀ i, v.testBit i = true → w.testBit i = true → v=w := by
    intro v hv w hw i vi wi
    by_contra ne
    exact disjoint_left.mp (hd hv hw ne) ((bit_coords _ _).mp vi) ((bit_coords _ _).mp wi)
  have reduced (i : Nat) : (65535 ^^^ s).testBit i = true ↔ ∃ v ∈ B.erase s, v.testBit i = true := by
    rw [Nat.testBit_xor]
    by_cases bit : s.testBit i = true
    · have used := (coverAll i).mpr ⟨s,hsB,bit⟩
      simp only [bit,used,Bool.xor_self,Bool.false_eq_true,false_iff]
      rintro ⟨v,hv,hit⟩
      exact (mem_erase.mp hv).1 (unique v (mem_of_mem_erase hv) s hsB i hit bit)
    · have off : s.testBit i = false := Bool.eq_false_iff.mpr bit
      simp only [off,Bool.xor_false,coverAll i]
      constructor
      · rintro ⟨v,hv,hit⟩
        exact ⟨v,mem_erase.mpr ⟨fun eq => bit (eq ▸ hit),hv⟩,hit⟩
      · rintro ⟨v,hv,hit⟩
        exact ⟨v,mem_of_mem_erase hv,hit⟩
  have found : encode (B.erase s) ∈ generated s := by
    apply PlaneBitEnum.complete
    · intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      rw [available_iff s hslist _ (mem_range.mpr (roundtrip v (right hv)).2), (roundtrip v (right hv)).1]
      obtain ⟨hne,hvB⟩ := mem_erase.mp hv
      exact ⟨hd hvB hsB hne,hc hvB hsB hne⟩
    · intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact coord_nonzero _ (mem_range.mpr (roundtrip v (right hv)).2)
    · intro j
      rw [reduced]
      constructor
      · rintro ⟨v,hv,hit⟩
        exact ⟨rightMasks.idxOf v,mem_image_of_mem _ hv,by simpa [(roundtrip v (right hv)).1] using hit⟩
      · rintro ⟨i,hi,hit⟩
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
        exact ⟨v,hv,by simpa [(roundtrip v (right hv)).1] using hit⟩
    · intro i hi j hj z hit hit'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
      rw [(roundtrip v (right hv)).1] at hit
      rw [(roundtrip w (right hw)).1] at hit'
      exact congrArg rightMasks.idxOf (unique v (mem_of_mem_erase hv) w (mem_of_mem_erase hw) z hit hit')
    · simp
    · intro i hi j hj ne
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
      rw [compatible_eq _ (mem_range.mpr (roundtrip v (right hv)).2) _ (mem_range.mpr (roundtrip w (right hw)).2),
        (roundtrip v (right hv)).1,(roundtrip w (right hw)).1]
      exact hc (mem_of_mem_erase hv) (mem_of_mem_erase hw) (fun e => ne (congrArg rightMasks.idxOf e))
    · rw [card_image_of_injOn inj,card_erase_of_mem hsB]
      omega
  exact decide_eq_true_eq.mp (List.all_eq_true.mp (checked hslist) _ found)

/-- The indexed-set encoding agrees with the original72-coordinate summation interface. -/
theorem encoding_eq {B : Finset Nat} (hb : ∀ v ∈ B, v ∈ rightMasks) :
    encode B = ∑ i ∈ range rightMasks.length, if rightMasks[i]! ∈ B then 2^i else 0 := by
  have image : B.image rightMasks.idxOf = (range 72).filter (fun i => coord i ∈ B) := by
    ext i
    constructor
    · intro hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (roundtrip v (hb v hv)).2,by simpa [(roundtrip v (hb v hv)).1]⟩
    · intro hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      exact mem_image.mpr ⟨coord i,hv,inverse i hi⟩
  rw [encode,PlaneBitEnum.code,image,sum_filter]
  rfl

end PlaneBitCandidates
end

section
namespace PlaneCandidates
open Finset PlaneGeometry

def rightList : List Nat := PlaneGeometry.rightMasks
def starList : List Nat := PlaneGeometry.starList
def table : Nat → List Nat := PlaneBitCandidates.table
def compatible (v w : Nat) : Bool := PlaneGeometry.compatible v w
def encode (b : Finset Nat) : Nat :=
  ∑ i ∈ range rightList.length, if rightList[i]! ∈ b then 2^i else 0

theorem starList_eq : starList.toFinset = starMasks := PlaneBitCandidates.star_eq

theorem represented {B : Finset Nat} {s : Nat}
    (hs : s ∈ starMasks) (hsB : s ∈ B) (ha : B ⊆ allowed)
    (hu : B.biUnion coords = range 16)
    (hd : (B : Set Nat).Pairwise (fun v w => Disjoint (coords v) (coords w)))
    (hc : (B : Set Nat).Pairwise (fun v w => PlaneGeometry.compatible v w = true))
    (hb : B.card ≤ 7) : encode (B.erase s) ∈ table s := by
  have hslist : s ∈ PlaneGeometry.starList := by
    rw [←List.mem_toFinset,PlaneBitCandidates.star_eq]
    exact hs
  have subset : B ⊆ vertexMasks.toFinset := ha.trans allowed_subset
  have right : ∀ v ∈ B.erase s, v ∈ rightMasks := by
    intro v hv
    obtain ⟨hne,hvB⟩ := mem_erase.mp hv
    exact PlaneBitCandidates.only_right s hslist v (List.mem_toFinset.mp (subset hvB)) hne
      (hd hvB hsB hne) (hc hvB hsB hne)
  have h := PlaneBitCandidates.represented hs hsB subset hu hd hc hb
  rw [PlaneBitCandidates.encoding_eq right] at h
  exact h

end PlaneCandidates
end

section
namespace PlaneLocal

/-- Partition the required neighbours of a star. Choosing the highest outstanding
bit fixes the order of the chosen blocks. Each move removes all neighbours in one block. -/
def plans (rows : List ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, r => if r = 0 then [[]] else []
  | fuel + 1, r =>
    if r = 0 then [[]] else
      rows.flatMap fun b =>
        if b.testBit r.log2 && (b &&& r == b) then
          (plans rows fuel (r ^^^ b)).map (b :: ·)
        else []

/-- Disjoint masks covering the required neighbours give an enumerated plan. -/
theorem plans_complete {rows : List ℕ} {fuel r : ℕ} {S : Finset ℕ}
    (allowed : ∀ b ∈ S, b ∈ rows)
    (cover : ∀ i, r.testBit i = true ↔ ∃ b ∈ S, b.testBit i = true)
    (unique : ∀ b ∈ S, ∀ c ∈ S, ∀ i, b.testBit i = true → c.testBit i = true → b = c)
    (budget : S.card ≤ fuel) :
    ∃ l ∈ plans rows fuel r, ∀ b ∈ l, b ∈ S := by
  induction fuel generalizing r S with
  | zero =>
    have empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hr : r = 0 := by
      by_contra hn
      simpa [empty] using (cover r.log2).mp (Nat.testBit_log2 hn)
    exact ⟨[], by simp [plans, hr], by simp⟩
  | succ fuel ih =>
    by_cases zero : r = 0
    · exact ⟨[], by simp [plans, zero], by simp⟩
    obtain ⟨b, hb, pivot⟩ := (cover r.log2).mp (Nat.testBit_log2 zero)
    have within : b &&& r = b := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      cases hi : b.testBit i with
      | false => rfl
      | true => simp [(cover i).mpr ⟨b, hb, hi⟩]
    have reduced : ∀ i, (r ^^^ b).testBit i = true ↔
        ∃ c ∈ S.erase b, c.testBit i = true := by
      intro i
      rw [Nat.testBit_xor]
      by_cases bit : b.testBit i = true
      · have used := (cover i).mpr ⟨b, hb, bit⟩
        simp only [bit, used, Bool.xor_self, Bool.false_eq_true, false_iff]
        rintro ⟨c, hc, hit⟩
        exact (Finset.mem_erase.mp hc).1 (unique c (Finset.mem_erase.mp hc).2 b hb i hit bit)
      · have off : b.testBit i = false := Bool.eq_false_iff.mpr bit
        simp only [off, Bool.xor_false, cover i]
        constructor
        · rintro ⟨c, hc, hit⟩
          exact ⟨c, Finset.mem_erase.mpr ⟨fun eq => bit (eq ▸ hit), hc⟩, hit⟩
        · rintro ⟨c, hc, hit⟩
          exact ⟨c, Finset.mem_of_mem_erase hc, hit⟩
    obtain ⟨l, hl, members⟩ := ih
      (fun c hc => allowed c (Finset.mem_of_mem_erase hc)) reduced
      (fun c hc d hd => unique c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd))
      (by rw [Finset.card_erase_of_mem hb]; omega)
    refine ⟨b :: l, ?_, ?_⟩
    · rw [plans, if_neg zero]
      apply List.mem_flatMap.mpr
      refine ⟨b, allowed b hb, ?_⟩
      simp only [pivot, within, beq_self_eq_true, Bool.and_self, if_true]
      exact List.mem_map.mpr ⟨l, hl, rfl⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | mem
      · exact hb
      · exact Finset.mem_of_mem_erase (members c mem)

end PlaneLocal
end

section
namespace PlaneTables

/-- Right-hand neighbours still to cover after the seeded blocks. -/
def need : Nat → Nat
  | 15 => 559899070597067177984
  | 240 => 3575833477146389561344
  | 1808 => 551304988162655268816
  | 6432 => 513397339303896431374
  | 10305 => 2160250670698189136014
  | 17026 => 3182075605016321016476
  | 41988 => 3386723266459396538
  | 53256 => 8725921674349399
  | _ => 0

def plans (s : Nat) : List (List Nat) :=
  PlaneLocal.plans (PlaneCandidates.table s) 111 (need s)

end PlaneTables
end

section
namespace PlaneExtract
open Finset PlaneGeometry
open PlaneTables (need)
open PlaneCandidates (rightList encode)

theorem encode_bit (b : Finset ℕ) (i : ℕ) :
    (encode b).testBit i = true ↔ i < rightList.length ∧ rightList[i]! ∈ b := by
  let indices := (Finset.range rightList.length).filter fun j => rightList[j]! ∈ b
  have h : encode b = ∑ j ∈ indices, (2 : Nat)^j := by
    unfold encode indices
    rw [Finset.sum_filter]
  rw [h, ←Nat.mem_bitIndices, ←List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  simp [indices]

def right (i : ℕ) := rightList[i]!
def required (s w : ℕ) : Prop :=
  Disjoint (coords s) (coords w) ∧ ∀ b ∈ seed, ¬ (s ∈ b ∧ w ∈ b)

private instance (s w : ℕ) : Decidable (required s w) := by unfold required; infer_instance

set_option maxRecDepth 4000 in
private theorem need_bits : ∀ s ∈ PlaneCandidates.starList, ∀ i : Fin 72,
    (need s).testBit i.val = decide (required s (right i.val)) := by decide +kernel

private theorem need_small : ∀ s ∈ PlaneCandidates.starList, need s < 2^72 := by decide +kernel

private theorem neighbors (s : ℕ) (hs : s ∈ PlaneCandidates.starList) (i : ℕ) :
    (need s).testBit i = true ↔ i < 72 ∧ required s (right i) := by
  by_cases hi : i < 72
  · rw [need_bits s hs ⟨i,hi⟩]
    simp [hi]
  · have low : need s < 2 ^ i := (need_small s hs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow low, hi]

private theorem valid_pair {a b : Fin 16} {m : Nat} (ne : a ≠ b)
    (code_eq : (2 : Nat)^a.val + 2^b.val = m)
    (separate : ∀ t ∈ stars, ¬(a ∈ t ∧ b ∈ t)) : m ∈ allowed := by
  apply mem_image.mpr
  refine ⟨{a,b}, mem_union.mpr (.inr (mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _, by simp [ne]⟩, ?_⟩)), ?_⟩
  · intro t ht
    by_cases ha : a ∈ t
    · have hb : b ∉ t := fun h => separate t ht ⟨ha,h⟩
      have eq : ({a,b} ∩ t : Finset (Fin 16)) = {a} := by ext x; simp; grind
      simp [eq]
    · have sub : ({a,b} ∩ t : Finset (Fin 16)) ⊆ {b} := by
        intro x hx
        obtain ⟨hx,ht'⟩ := mem_inter.mp hx
        rcases mem_insert.mp hx with rfl | h
        · exact False.elim (ha ht')
        · exact h
      simpa using card_le_card sub
  · simpa [code, ne] using code_eq

private def starSequence : List (Finset (Fin 16)) :=
  [{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}]

private theorem separated (a b : Fin 16)
    (check : starSequence.all (fun t => decide (¬(a ∈ t ∧ b ∈ t))) = true) :
    ∀ t ∈ stars, ¬(a ∈ t ∧ b ∈ t) := by
  intro t ht
  have eq : starSequence.toFinset = stars := by decide
  rw [←eq, List.mem_toFinset] at ht
  exact of_decide_eq_true ((List.all_eq_true.mp check) t ht)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
private theorem right_allowed (i : Fin 72) : right i.val ∈ allowed := by
  fin_cases i
  · exact valid_pair (a:=0) (b:=4) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=4) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=4) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=4) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=5) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=5) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=5) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=5) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=6) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=6) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=6) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=7) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=7) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=7) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=8) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=9) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=9) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=9) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=5) (b:=9) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=9) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=5) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=10) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=4) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=9) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=10) (b:=11) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=4) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=9) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=10) (b:=12) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=3) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=4) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=5) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=8) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=9) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=12) (b:=13) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=2) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=4) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=5) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=8) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=10) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=11) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=13) (b:=14) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=0) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=1) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=4) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=5) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=6) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=7) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=8) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=9) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
  · exact valid_pair (a:=11) (b:=15) (by decide) (by decide) (separated _ _ (by decide))
private theorem distinct_types : ∀ s ∈ PlaneCandidates.starList, ∀ i : Fin 72, s ≠ right i.val := by decide +kernel
theorem different_stars : ∀ s ∈ PlaneCandidates.starList, ∀ t ∈ PlaneCandidates.starList,
    s ≠ t → ¬ required s t := by decide +kernel
theorem distinct_right : Function.Injective (fun i : Fin 72 => right i.val) := by
  intro i j
  exact (by decide +kernel : ∀ i j : Fin 72, right i.val = right j.val → i = j) i j

private theorem regStar {s : ℕ} (hs : s ∈ PlaneCandidates.starList) : s ∈ starMasks := by
  rw [←PlaneCandidates.starList_eq]
  exact List.mem_toFinset.mpr hs

private theorem star_allowed {s : ℕ} (hs : s ∈ starMasks) : s ∈ allowed := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hv, rfl⟩

def points (P : Finset (Fin 111)) (K : Cliques) (s : ℕ) :=
  P.filter fun p => s ∈ block K p ∧ block K p ∉ seed

def row (K : Cliques) (s : ℕ) (p : Fin 111) := encode ((block K p).erase s)

theorem row_bit {K : Cliques} {s i : ℕ} (hs : s ∈ PlaneCandidates.starList) (p : Fin 111) :
    (row K s p).testBit i = true ↔ i < 72 ∧ right i ∈ block K p := by
  rw [row, encode_bit]
  change (i < 72 ∧ right i ∈ (block K p).erase s) ↔ _
  constructor
  · exact fun ⟨hi,h⟩ => ⟨hi,Finset.mem_of_mem_erase h⟩
  · rintro ⟨hi,h⟩
    exact ⟨hi, Finset.mem_erase.mpr ⟨Ne.symm (distinct_types s hs ⟨i,hi⟩),h⟩⟩

/-- Every actual cover supplies one enumerated set of blocks for this star. -/
theorem extract {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K) (se : Seeded P K)
    (s : ℕ) (hs : s ∈ PlaneCandidates.starList) :
    ∃ l ∈ PlaneTables.plans s, ∀ b ∈ l, ∃ p ∈ points P K s, row K s p = b := by
  let pts := points P K s
  let blocks := pts.image (row K s)
  have hs' := regStar hs
  have describe {p} (hp : p ∈ pts) : p ∈ P ∧ s ∈ block K p ∧ block K p ∉ seed :=
    Finset.mem_filter.mp hp
  have useRow {p} (hp : p ∈ pts) : row K s p ∈ PlaneCandidates.table s := by
    obtain ⟨hpP,hsp,hn⟩ := describe hp
    apply PlaneCandidates.represented hs' hsp (block_allowed K p) (block_partition h hpP)
      (fun _ ha _ hb hab => block_disjoint h hpP ha hb hab)
      (fun _ ha _ hb hab => block_compatible h se hpP hn hab ha hb)
      (starred_block_card h hpP hs' hsp)
  have cover : ∀ i, (need s).testBit i = true ↔ ∃ b ∈ blocks, b.testBit i = true := by
    intro i
    rw [neighbors s hs]
    constructor
    · rintro ⟨hi,hd,keep⟩
      have hw : right i ∈ allowed := right_allowed ⟨i,hi⟩
      obtain ⟨p,hp,hsp,hwp,hn⟩ := pair_in_nonseed h (star_allowed hs') hw (distinct_types s hs ⟨i,hi⟩) hd keep
      exact ⟨_, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,hsp,hn⟩,rfl⟩,
        (row_bit hs p).mpr ⟨hi,hwp⟩⟩
    · rintro ⟨b,hb,bit⟩
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hpP,hsp,hn⟩ := describe hp
      obtain ⟨hi,hwp⟩ := (row_bit hs p).mp bit
      have ne := distinct_types s hs ⟨i,hi⟩
      exact ⟨hi, block_disjoint h hpP hsp hwp ne, avoid_seed h se hpP hn ne hsp hwp⟩
  have unique : ∀ b ∈ blocks, ∀ c ∈ blocks, ∀ i, b.testBit i = true → c.testBit i = true → b=c := by
    rintro b hb c hc i hit hit'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hi,hip⟩ := (row_bit hs p).mp hit
    have hiq := ((row_bit hs q).mp hit').2
    obtain ⟨hpP,hsp,-⟩ := describe hp
    obtain ⟨hqP,hsq,-⟩ := describe hq
    exact congrArg (row K s) (pair_blocks_unique h (distinct_types s hs ⟨i,hi⟩) hpP hqP hsp hip hsq hiq)
  have card : blocks.card ≤ 111 := (Finset.card_image_le).trans (Finset.card_le_univ _)
  obtain ⟨l,hl,mem⟩ := PlaneLocal.plans_complete (rows := PlaneCandidates.table s)
    (fun b hb => by obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb; exact useRow hp) cover unique card
  exact ⟨l, hl, fun b hb => Finset.mem_image.mp (mem b hb)⟩

end PlaneExtract
end

section
namespace PlaneCSP

def pairIndex (i j : Nat) : Nat := j*(j-1)/2+i

def rowPairs (r : Nat) : List Nat :=
  r.bitIndices.flatMap fun j =>
    (r.bitIndices.filter fun i => i<j).map fun i => pairIndex i j

def bitset (l : List Nat) : Nat := l.foldr (fun i acc => Nat.lor (2^i) acc) 0

def rowSignature (r : Nat) : Nat := bitset (rowPairs r)

def planSignature (plan : List Nat) : Nat := (plan.map rowSignature).foldr Nat.lor 0

theorem testBit_bitset (l : List Nat) (i : Nat) :
    (bitset l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bitset]
  | cons a l ih =>
    change ((2^a ||| bitset l).testBit i = true) ↔ i ∈ a::l
    rw [Nat.testBit_lor, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    by_cases h : a=i
    · subst a; simp
    · simp [Nat.testBit_two_pow_of_ne h, Ne.symm h]

abbrev Domains := Fin 8 → List Nat

def Feasible (D : Domains) : Prop :=
  ∃ f : Fin 8 → Nat, (∀ i, f i ∈ D i) ∧ ∀ i j, i≠j → Nat.land (f i) (f j)=0

end PlaneCSP
end

section
namespace PlaneConflict
open PlaneCSP PlaneExtract PlaneGeometry

private theorem increasing_pair {i j u v : ℕ} (ij : i < j) (jv : j < v) :
    pairIndex i j < pairIndex u v := by
  have step : j.choose 2 + i < (j+1).choose 2 := by
    rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]
    change j.choose 2 + i < j + j.choose 2
    omega
  have mono : Monotone (fun n : ℕ => n.choose 2) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Nat.choose_succ_succ' n 1]
    exact Nat.le_add_left (n.choose 2) (n.choose 1)
  have bound : (j+1).choose 2 ≤ v.choose 2 := mono (show j+1 ≤ v by omega)
  simp only [pairIndex, ←Nat.choose_two_right]
  omega

private theorem pair_unique {i j u v : ℕ} (ij : i < j) (uv : u < v)
    (e : pairIndex i j = pairIndex u v) : i = u ∧ j = v := by
  obtain h | h | h := lt_trichotomy j v
  · exact (absurd (increasing_pair (u:=u) ij h) (by omega))
  · subst v
    unfold pairIndex at e
    omega
  · exact (absurd (increasing_pair (u:=i) uv h) (by omega))

private theorem unpack {l : List Nat} {k : Nat} (bit : (planSignature l).testBit k = true) :
    ∃ r ∈ l, ∃ i j, i < j ∧ r.testBit i = true ∧ r.testBit j = true ∧ pairIndex i j = k := by
  induction l with
  | nil => simp [planSignature] at bit
  | cons r t ih =>
    change (rowSignature r ||| planSignature t).testBit k = true at bit
    rw [Nat.testBit_lor, Bool.or_eq_true] at bit
    rcases bit with head | tail
    · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp ((testBit_bitset _ _).mp head)
      obtain ⟨i,hi,e⟩ := List.mem_map.mp hm
      obtain ⟨hir,lt⟩ := List.mem_filter.mp hi
      exact ⟨r, List.mem_cons_self, i,j,of_decide_eq_true lt, Nat.mem_bitIndices.mp hir,
        Nat.mem_bitIndices.mp hj,e⟩
    · obtain ⟨a,ha,w⟩ := ih tail
      exact ⟨a, List.mem_cons_of_mem _ ha,w⟩

theorem disjoint_plans {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K) (se : Seeded P K)
    {s t : ℕ} (hs : s ∈ PlaneCandidates.starList) (ht : t ∈ PlaneCandidates.starList) (ne : s ≠ t)
    {a b : List ℕ}
    (ha : ∀ x ∈ a, ∃ p ∈ points P K s, row K s p = x)
    (hb : ∀ y ∈ b, ∃ q ∈ points P K t, row K t q = y) :
    planSignature a &&& planSignature b = 0 := by
  by_contra nonzero
  have bit := Nat.testBit_log2 nonzero
  rw [Nat.testBit_and, Bool.and_eq_true] at bit
  obtain ⟨x,hx,i,j,ij,ix,jx,e⟩ := unpack bit.1
  obtain ⟨y,hy,u,v,uv,uy,vy,e'⟩ := unpack bit.2
  obtain ⟨rfl,rfl⟩ := pair_unique ij uv (e.trans e'.symm)
  obtain ⟨p,hp,rfl⟩ := ha x hx
  obtain ⟨q,hq,rfl⟩ := hb y hy
  obtain ⟨hip,ip⟩ := (row_bit hs p).mp ix
  obtain ⟨hjp,jp⟩ := (row_bit hs p).mp jx
  have iq := ((row_bit ht q).mp uy).2
  have jq := ((row_bit ht q).mp vy).2
  obtain ⟨hpP,hsp,hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP,htq,-⟩ := Finset.mem_filter.mp hq
  have apart : right i ≠ right j := by
    intro eq
    have eq' := PlaneExtract.distinct_right (a₁:=⟨i,hip⟩) (a₂:=⟨j,hjp⟩) eq
    exact (ne_of_lt ij) (congrArg Fin.val eq')
  have pq := pair_blocks_unique h apart hpP hqP ip jp iq jq
  subst q
  exact PlaneExtract.different_stars s hs t ht ne
    ⟨block_disjoint h hpP hsp htq ne,avoid_seed h se hpP hn ne hsp htq⟩

end PlaneConflict
end

section
namespace PlaneFinish
open PlaneCSP PlaneGeometry

def star (i : Fin 8) : Nat := ![15,240,1808,6432,10305,17026,41988,53256] i
def domains (i : Fin 8) : List Nat := (PlaneTables.plans (star i)).map planSignature

private theorem member (i : Fin 8) : star i ∈ PlaneCandidates.starList := by
  revert i
  decide +kernel

private theorem distinct : Function.Injective star := by
  intro i j
  exact (by decide +kernel : ∀ i j : Fin 8, star i = star j → i = j) i j

/-- A cover extending the seed would give eight mutually compatible local completions. -/
theorem cover_feasible {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K) (se : Seeded P K) :
    Feasible domains := by
  choose l hit blocks using fun i : Fin 8 => PlaneExtract.extract h se (star i) (member i)
  refine ⟨fun i => planSignature (l i), ?_, ?_⟩
  · intro i
    exact List.mem_map.mpr ⟨l i, hit i, rfl⟩
  · intro i j ne
    exact PlaneConflict.disjoint_plans h se (member i) (member j) (fun eq => ne (distinct eq))
      (blocks i) (blocks j)

end PlaneFinish
end

namespace PlanIndex
noncomputable section
open PlaneCSP

/-- Decode successive fixed-width fields. -/
def unpack (w n v : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ rest t =>
      Nat.land t (Nat.sub (Nat.shiftLeft 1 w) 1) :: rest (Nat.shiftRight t w)) n v

/-- The disjointness signature has one bit per unordered pair of rows.
Group all pairs with larger member j by inserting the bits below j
at offset j(j-1)/2. Adapted from PlaneCached.fastRow by @follperson. -/
def signature (r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ rest v =>
      let j := Nat.log2 v
      let t := Nat.land v (Nat.sub (Nat.shiftLeft 1 j) 1)
      Nat.lor (Nat.shiftLeft t (Nat.shiftRight (Nat.mul j (Nat.sub j 1)) 1)) (rest t)) 6 r

def entry (p n : Nat) : Nat :=
  Nat.land (Nat.shiftRight p (Nat.mul 72 n)) 4722366482869645213695

def rows (p c : Nat) : List Nat :=
  ((unpack 8 5 c).map (entry p)).filter (· != 0)

def value (p c : Nat) : Nat :=
  (rows p c).foldr (fun r t => Nat.lor (signature r) t) 0

theorem value_eq (p c : Nat) (h : ∀ r ∈ rows p c, signature r = rowSignature r) :
    value p c = planSignature (rows p c) := by
  unfold value planSignature
  generalize rows p c = xs at h ⊢
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    simp only [List.foldr_cons, List.map_cons]
    rw [h _ List.mem_cons_self, ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]
theorem byte_bound {x n t : Nat} (h : x ∈ unpack 8 n t) : x < 256 := by
  induction n generalizing t with
  | zero =>
    change x ∈ ([] : List Nat) at h
    cases h
  | succ n ih =>
    change x ∈ (t &&& 255) :: unpack 8 n (Nat.shiftRight t 8) at h
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_succ_of_le Nat.and_le_right
    exact ih h

def verified (p : Nat) : Prop :=
  ∀ j ∈ List.range 256, signature (entry p j) = rowSignature (entry p j)
instance (p : Nat) : Decidable (verified p) := by unfold verified; infer_instance

theorem lift (s p : Nat) (cs : List Nat) (u : verified p)
    (e : PlaneTables.plans s = cs.map (rows p)) :
    (PlaneTables.plans s).map planSignature = cs.map (value p) := by
  rw [e, List.map_map]
  apply List.map_congr_left
  intro c _
  symm
  apply value_eq
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
  exact u _ (List.mem_range.mpr (byte_bound hj))
def table0 : Nat := 0x104000100410040000104000022000840000104000021010040000101020000400840000101008040400800000100820000411000000100801042000800000100801041010000000100208022001000000100201102000040000084000100410080000084000022000880000084000021010080000081020000400880000081008020800800000080820000440800000080801100810000000080208100440000000080208021040000000080201102000080000044000100440040000044000022001080000044000021040040000041020000401080000041008020801000000041001100800040000041001041000080000040820000441000000040801041040000000024000100810040000024000042000880000024000041010080000021020000800840000021008040800800000020820000811000000020220002001080000020220001040040000020208041040000000
def codes0 : List Nat := unpack 40 22 0xff02091725ff000e1524ff030b1424ff040a1223ff00101522ff01101521ff020f1521ff030f1221ff000c1a20ff070c1320ff040f1220ff010d1b1fff080e131fff0211171eff0510141eff05091b1dff0809181dff060c161dff080b161dff040a191cff060a171cff060d161c
def domain0 : List Nat := codes0.map (value table0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows0_ok : verified table0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans0_ok :
    PlaneTables.plans 15 = codes0.map (rows table0) := by decide +kernel

def table1 : Nat := 0x8040000100081080008040000100044040008040000080082040008040000040082080008010008100001080008010008080002040008010008040002080008008008100041000008008008040042000008000a00000081080008000a00000044040008000880080081000008000880040044000004040000102040040004040000081080040004040000041080080004010008081000040004010008041000080004008008041040000004000a000020400400040008800420400000040008080a0000040004000808060000080000140000120004040000110200002002040000110200001004040000110080102001000000110080042002000000110080041004000000108200001081000000108008120001000000108008060002000000100a000200040400001008800600040000000c00001200040800000902000020020800000902000010040800000900800820020000000900800810040000000882000020420000000882000010440000000880080a0002000000080a000200040800000808800a000400000
def codes1 : List Nat := unpack 40 32 0xff040a1b2bff0013192bff060b192bff020f182bff050c182bff0212172bff0310162bff040f162bff060e152aff01111929ff070d1729ff03111529ff050d1828ff03111628ff040a1d27ff090e1726ff000e1e25ff01101d24ff080a1d24ff00131c24ff060b1c24ff01111d23ff020f1e22ff050c1e22ff06141922ff02111c21ff060d1c21ff070c1e20ff04141a20ff08141920ff09131920ff080d1d1f
def domain1 : List Nat := codes1.map (value table1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows1_ok : verified table1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans1_ok :
    PlaneTables.plans 240 = codes1.map (rows table1) := by decide +kernel

def table2 : Nat := 0x1040000102000001101040000100800004101040000082000002101040000081000004101040000042000001401040000041000001801040000040800004401040000040800002801020008100000001101020008080000002101020008040000001401020004100000004101020004040000004401020004040000002801002008041000001001002008040800002001002004042000002001002004041000004001000a00002000001101000a00000800004101000808400800000101000804402000000101000600002000001401000600001000001801000404402000000401000404401000000800840000100800020100840000100800008800840000082000008400840000081000020100840000081000008800840000040800020400820008080000008400820004100000020100820004100000008800820004040000020400802008100800008000802008081000008000802004102000008000802004041000020000800a00000800020100800a0000080000880080084008200000010080084004080000080080080808800000010080080404800000080080044008200000040080044008100000080080040808800000040080040410800000080044000010200000900044000010080000c00044000008200000a00044000008100000c00044000004100002100044000004080002200042000810000000900042000808000000a00042000410000000c000420004040000022000400a00002000009000400a0000080000c00040084004200000100040084004080000400040080840080000800040080804800000100040080440200000800040080404800000400040060000100002100040044010200000100040044008200000200040044008100000400040040810800000100040040808800000200040040440100002000040040410800000400014000040200000840014000040100002010014000040100000880014000010800000410014000004800000440014000004800000280012020000000002210012020000000000c40012020000000000a80012004010000000410012004004000000440012004004000000280012000840000000840010220000200000a00010220000100000c000102040042000002000102040041000004000102008401000008000102008048000002000100a000080000041001008404020000001001008084080000001001006000080000044001006000080000028001004404020000004001004404010000008001004084080000004000c00004008000204000c00001080000018000c00000880000044000c00000880000028000a02000000000214000a00401000000018000a00400800000044000a00400800000028000a0004400000020400082200001000021000082200000800022000082040102000001000082040100800004000082040082000002000082040081000004000082008108000001000082008088000002000082004401000020000082004108000004000080a0000800000180008084040080000080008080440800000080
def codes2 : List Nat := unpack 40 614 0x4193d5c7c0b17395c7c05173f597c07193c597c012233597c011a41577c0d193d577c011a43557c0e163f557c0e1a3c557c0f193c557c012933557c071641537c0d1e35537c042633537c0d2033537c052632537c0f1e32537c041a43517c042933517c0d2233517c052932517c0b24354f7c0d1e3f4d7c0b24394d7c0122414c7c04253f4c7c04283d4c7c04193e5c7b0021385c7b0221325c7b051740597b021f36597b021841577b0d193e577b021843557b0e1640557b022436557b0c18434f7b0824384f7b0c24364f7b111f364f7b021f414e7b04283b4e7b0d1e404d7b0d233b4d7b111e3a4d7b0425404c7b04283e4c7b0c253a4c7b0c163d5a7a06173f597a012234597a111739587a002638587a022632587a011a44557a10163f557a101a3c557a012934557a042634537a0d2034537a062632537a041a44517a0c1642517a032438517a042934517a0d2234517a062932517a0c2431517a111f31517a0924384f7a0c243d4b7a111f3d4b7a0c263c4b7a11203c4b7a0b163e5a790b183b5a790a193c5979012334597902184158790d193e587906184153790a164153790d1e3753790d213453790d233451790b18444f790b24374f790b243e4b7911213c4b7905173f5b7807193c5b780122335b780b1b355a78002a3558780e1d325878012a315778031743547805174254780e1f315478042733537805273253780b1742507809283250780b1b424d78032a3c4d78072a3c4b780b1c315c7705183f5b7708163f5b77081a3c5b770d1d365877031843547705184254770816425477032436547708243154770b164252770b243152770b184250770b1b424e77032a3c4e770b1c424c77092a3a4c770b273a4c770517405b76021f365b76051c385a76081b385a760c1b365a760c1c335a76002a3757760e1b38567604194452760428345276062832527604283750760a283250761023325076062a3a4d760c1c434b76031c385c75041d375c750a1d325c750c1c315c750716405b750d1d375775111c3157750f1b385675111b355675041a4452750c16425275032438527504293452750d2234527506293252750c24315275111f3152750c1842507504293750750d223750750a29325075041d444e750c1b424e750c1c424c750427404c750c273a4c7504193d60740b173960740b18395e7407193a5d740022365d740023355d74011a48557412183f5574042c365374082c3253741321325374041a48517413233251740b18474f741522364f740b30354f741523354f740022454e74042b3f4e740b2e394e740b2c3a4d740b30394d741523394d74041a3e61730c183961730317405d730022375d73011a465673012c385673011a4a5573021849557314183f55730318465373042c3753730a2c325373041a4a517303303851730c303151730c18494f730930384f731522374f731520404b7315223e4b730c303d4b7307193a627200223662720023356272041d366172081d32617209193a5f720123315f720b1c315e720317485472032e365472082e315472032f365372042d365372082d325372082f31537204194952720b2e3152720b2d3a4d720b1c474b72082f3f4b720b173b6071011e3860710b163e5e710b183b5e710517405d71021f365d71021845577115193e5771051846537108164653710c1648517105303851710c30335171021f454e710c2b3c4e710b2e3b4e71151e404d710b303b4d7115233b4d710123464c710b2e3e4c710517406270021f366270051c386170081b3861700c1b3661700c1c3361700a193c5f700123345f700b1b375e700b1c345e70121c385870022f36587005174a54700617485470052e375470121f375470062e365470141f365470082e3454700a2e335470052f375370062f365370082f3453700a2f3353700b2e3452700b174a50700b2e3750700b1b4a4d70071640626f091b38606f0916405f6f06183f5f6f0a163f5f6f0a1a3c5f6f131c38586f151d37576f07164a546f061847546f0a1647546f131f37546f063035546f073034546f0c1649526f152234526f0c1849506f093038506f152237506f0c1b494e6f062f3f4e6f0c2d3c4e6f0c1c494c6f092f404c6f0a2f3f4c6f0e1a3a626e0f193a626e002936626e0d1d36616e012a31606e011a485b6e12183f5b6e151d365a6e121842546e0e3031546e0d2d36536e0d1949526e151942526e152831526e002a494e6e002738606d022732606d101d32606d0218425f6d101a3a5f6d0029375f6d0d1d375e6d111c315e6d0218475b6d1317405b6d0230355b6d131c385a6d142932526d112e31526d022f424e6d0d1d4a4d6d0d2d404d6d112d3a4d6d111c474b6d0f2f404b6d022435626c0f1b38616c111b35616c011a445f6c10163f5f6c101a3c5f6c0129345f6c012d385c6c101647546c131744546c142435546c0f2e34546c0f2f34536c111749506c111b494d6c151d444d6c112d3c4d6c102f3f4c6c021843626b0e1640626b022436626b111b36616b111c33616b012a34606b0e164a546b101648546b121844546b141843546b122437546b142436546b0e3034546b103033546b151944526b152834526b152837506b142a3c4e6b012a4a4c6b071641616a0d1e35616a042633616a0d2033616a052632616a0f1e32616a0916415e6a0317435d6a0517425d6a0e1f315d6a0317455c6a092b325c6a0716455a6a151e355a6a1520335a6a051749596a092e33596a131741586a0d2b35586a0e2c32586a0f2b32586a122632586a132532586a152531576a0e1649556a0d1e494d6a0324454d6a151e424d6a0425494c6a092e414c6a0724454b6a0f1f454b6a1520434b6a061741606904253460690625326069101e3260690618415e690a16415e690d1e375e690d21345e69042b375c690a2b325c691421325c690518465a690816465a6905174a59690617485969052e375969121f375969062e365969141f365969082e3459690a2e33596914184157690d2b3757690e164656690e164a5569101648556912184455691418435569122437556914243655690e303455691030335569042b444e69062e414e69141f414e690d1e4a4d690630414d6904254a4c690a2e414c690824464b6903253860680c253160680a1a415e681121315e68081a465a68082c385a681321385a680c2c365a6807194a59680a194759681222375968142236596814233559680e1a4656680f194656680e2c3856680f2b38566812263856681325385668112b3556680e1a4a55680f194a5568101a4855681229375568132837556814293655680328464e680c2b424e681422414e680c26484b681120484b681121474b680829464b680f23464b6805263861670f1e386167111e3561670c2633616711203361670b26345e670719445d670628355d670728345d670e22345d671022335d670919465c67092b385c670e1a4658670f194658670e2c3858670f2b38586712263858671325385867112b355867101a455767111e494d670629454d670b2c444d670c25494c670928464c671022454c6700204362660e1f396266071b416166011e425f6603253c5f66091b415e66011e475b66052e3d5b66121f3d5b66072b3c5b6612203c5b66071b455a66052f3d5a660e2f3958660027455766012d4157660e1b495566012d4355660e2d3c556612273c5566032f435166042d435166052f4251660425495066092e415066092f434f6605263a62650f1e3a62650824396265091b416065031c435d65051c425d65081b425d6505273a5d65031c455c6505303d5b65082c3c5b6513213c5b65051c495965081b495965091b485965082d3c5965131c4158650f1b4556650d1e4952650324455265151e4252650d2149506515214250650930415065022043626407283b62640e223b6264072a3b616406253f5f64101e3f5f6406283d5f6409283b5f64062a3d5e64092a3b5e640b273b5e640e1d4658640227455764101d455764142a3d57640625475464101e475464072b445464122044546414204354640527465364062a4751640c2d4351640c254950640928465064102245506405264062630f1e40626305293e626308293b62630f233b6263062a3d6063092a3b60630b273b6063081d445d630a1d435d630527405d630a1d455c630b2d3e5c63132a3e586305264a54630f1e4a54630626485463082c44546313214454630a2c435463111e49526306294552630b2c4452630b264a506311214950630a29455063
def domain2 : List Nat := codes2.map (value table2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows2_ok : verified table2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans2_ok :
    PlaneTables.plans 1808 = codes2.map (rows table2) := by decide +kernel

def table3 : Nat := 0x104000000008100202104000000008100104104000000004100208104000000002400202104000000002400104104000000002200108101000800000100202101000800000100104101000400000100208100400800004100004100400800002200002100400400008100004100090000002000108100081000008100100100081000002400100100080800003000002100050000008000202100050000008000104100050000004000208100041000008200100100041000004400200100040800005000004100040400009000004084000000008200802084000000008101002084000000004400804084000000004200808084000000004102004084000000004101008084000000002401002084000000002202002081000800000200802081000800000101002081000400000400804081000400000200808081000400000102004081000400000101008080090000008000802080090000004000808080090000002002002080081000004400800080081000004102000080080800040100002080080400040100008080050000008001002080050000004002004080050000004001008080041000004401000080041000004202000080040800040200002080040400040400004080040400040200008024000000008200900024000000008101100024000000004400a00024000000004102200024000000002401100024000000002202100021000800000200900021000800000101100021000400000400a00021000400000102200020400800004200800020400800004101000020400400008200800020400400008101000020090000008000900020090000002002100020080800040100100020080800005000800020080400009000800020050000008001100020050000004002200020040800040200100020040800005001000020040400040400200020040400009001000014000000040100208014000000009000804014000000003002004014000000003001008011010000000000a08011001000000400a0001100100000010220001100080000100080401041000000800080401041000000200200401041000000200100801040100000820080001040100000810100001040100000240100001040100000220200001040080004010000401008100000900080001008100000300200001005000004000020801004100004040020001004100000900100001004080004100000400c00000004040020200c00000004040010400c00000004020010800c00000000900100200c00000000500200400c000000005001008009010000000002202009010000000002104009010000000001108009001000000401100009001000000202100009000800001001002009000400001002004009000400001001008008410000008001002008410000004002004008410000004001008008401000004401000008401000004202000008400800040200002008400400040400004008400400040200008008090000040000108008081000040400100008081000005002000008080800041000002008080400041000008
def codes3 : List Nat := unpack 40 646 0x226345c7d0a1f345c7d0422335c7d091b3a5b7d0327335b7d0e2334577d0d2734557d0e2634557d002343507d061f434f7d0027434e7d05293a4e7d0226434b7d0a1f434b7d121f3f4b7d1026384b7d1222384b7d09293a4a7d1127384a7d1323384a7d0023355e7c0226325e7c0a1f325e7c0123355b7c0f2232577c0d1d3f567c052b33567c0122414f7c071f414f7c0126414d7c0226414c7c0a1f414c7c1423384a7c061c3a5e7b061f365e7b0327315e7b071c3a5c7b0122365c7b071f365c7b0c1f345c7b0e2334587b061c43567b111b3d567b061f43517b0e233b4c7b1127374c7b1323374c7b0c1f434b7b0f223b4b7b0f253a4b7b0b1c395b7a0221365b7a041c3f5a7a0a20345a7a0425335a7a081b3b597a022834597a0b2034597a101b3c577a0e2434577a102131577a121b3d547a052936547a0d2834547a0b1c43527a131c3f527a082936527a102833527a132533527a002443507a002542507a052042507a0d2539507a0e25394f7a1021374f7a0028424d7a04293c4d7a0d213b4d7a0d28394d7a1221374d7a0228424a7a0b20424a7a13203e4a7a1324384a7a021e3c5e790024355e79021e3d5d79081e375d790025355d790520355d790124355b7901253559790720355979052a335879071c405779072a3157790f1e3d5479072c3154790d25355379082c315379141c3f52790f253552791425335279002a3f5179052a3851790125404f790720404f79012a3d4f79072a374f79012c3c4d790a20404c79022c3c4c790a2a374c7914203e4a790c2a384a791424384a790b1d375d780620355d780228325d780b20325d780124355c780c1d385a78091b4058780e1d3e5878062a3358780c1b405578141b3c557814213155780c1b4154780c293254780f283254780b1c4153780b2b3153780221415178062a3851780124415078012b3c50780128404e781421374e7814203e4b780c2a384b781424384b78051c3a64770022366477051f3664770422316477061c3a6377061f3663770327316377061c4457771922315777052e3655771827315577002349507700254550770520455077032d3d50771823375077061f494f770620444f77032e3d4f77191f3d4f771922374f770027494e770028444e77042e3d4e77052e3b4e77052f3a4e771827374e770028454d77062d3b4d771926374d770226494b770a1f494b770a20444b77082d3b4b7715223b4b7715253a4b770228454a770b20454a77092e3b4a7716233b4a77092f3a4a77002335667602263266760a1f3266760c1f326376021e3d6076081e37607600253560760520356076091e375f760a1d375f760a20325f76082d325876152232587617223257761a22315776051c475676151d3d567615253256760022475176051f4751761a1f3d4f761a22374f761a26374d760c1f474a76091b3a66750327336675071c3a64750122366475071f3664750c1f346475081b3b607502283460750b20346075091b3b5f750328335f75081b455875091b445875092e34587516233458751922335875091b495675191c3f5675092f34567519253356750c1b445575072e3655750c2e3455751727345575032e3f5175191f3f517519223851750123495075012545507507204550750127494e750128444e75072e3b4e75072f3a4e750128454d750228454c750b20454c75092e3b4c7516233b4c75092f3a4c750d1d3a6674121f326674101e376074041c415f740d1d3b5f74111e375f74121d375f74002b365f741220325f74032c315f74042b315f74171d3a5b741a1c3a5b741a1f365b740d1d445874102d3258740d1d495674181c415674182b315674002b445174181f4151741420454a74172b3a4a74041c406473002a366473042a316473041c4162730d1d3b6273111e376273121d376273002b3662731220326273032c316273042b3162730e1d3b6173131d3761731320326173021e485c73041c465c730230365c73041c475a73151d3b5a73161d3b5973032f35597319203559730e1d485773191c405773192a3157730e1e4855730e303655731330315573122f325473192c315473131c475273162b365273112f355273002b4850731130375073032f404f731920404f73192a374f73042f404e730e303b4e731330374e73022c484b731220464b73152a3b4b730f1d3a6372021e436072101e386072022c346072111e385f72121d385f72032c335f72042b335f72021e455e72151d3a5e72032d355e720f1d445772151d435672152b345672182b3356720f1e445572142d345572012b444f721a1f434f72012c444e72012c454d72121f474c72022c454c72152b3a4c72091b4066710e1d3e6671062a336671081b4165710e1d3f65710829326571071c406471072a316471071c4162710f1d3d62710f25326271072b316271061c465e71161d3c5e711624325e71161d3d5d71082f325d711625325d71071c465c71071c475a71171d3f5a711a1c3f5a711a25335a71072f404e711721414d711a293c4d710e24474c711624414c71092f404c71162b3c4c710f25464b71172a3f4b710f273263700e1e3f607005293560700a1b415f70062c335f700a29325f70062d355e700a2e325e700b2d325e701527325e701626325e70072d355c701a27335b70072d415070072e414f700d27474c700e26474c700a2e414c700b2d414c701527414c701626414c70142d3f4b700f27474a700a1b40666f0e1e3e666f0d2135666f0e1e3f656f052935656f0c1b40636f141b3c636f142131636f0f1e3d626f072c31626f141b3d616f161e3c5e6f0b30315e6f161e3d5d6f052f355d6f0c1b465b6f1721355b6f171e3f5a6f072f35596f052946516f0e303f516f0f303d506f072f404f6f0d28464c6f0a2f404c6f1528404c6f162c3c4c6f0c29464a6f0f28464a6f142f3e4a6f101e3c646e052a36646e131d3c636e062a36636e132432636e111e3d626e121d3d626e052b36626e122532626e131d3d616e102832616e132532616e081e485c6e0830365c6e1824355c6e0b1d485b6e1924355b6e091e495a6e0a1d495a6e0b1d49596e192535596e052b48506e182441506e11303d506e182b3c506e062a494f6e1925404f6e192a3d4f6e1828404e6e13303d4e6e062c484d6e192c3c4d6e0a2a494b6e082c484b6e1225464b6e0b2b484a6e1324474a6e1128464a6e002242646d051f42646d0d2239646d061f42636d0e2339636d002343626d061f43616d181f3e5c6d082d395c6d1522395c6d0221455b6d032e3e5b6d191f3e5b6d092e395b6d1623395b6d032d3f5a6d1823385a6d032e3f596d191f3f596d192238596d0d2144556d052e42556d052945546d062d43546d082945526d092944526d092e43526d162343526d112e3f526d012340636c012241616c071f41616c002a3f606c052a38606c002b3e5f6c0023465e6c0022475d6c051f475d6c0123465b6c1a1f3e5b6c012247596c071f47596c1a1f3f596c1a2238596c072d40556c072d41546c0d2247536c082d41536c152241536c0f2247526c061f42666b0e2339666b061f43656b0e2539606b102137606b0620425f6b03293c5f6b1121375f6b061f485e6b032e3c5e6b191f3c5e6b061f495d6b0620445d6b032e3d5d6b191f3d5d6b1922375d6b0122485c6b071f485c6b0124445c6b1722395c6b0123495a6b0125455a6b0720455a6b0e2349536b0e2545536b112e3d536b012640646a012641626a012741616a0027475d6a0126465c6a0126475a6a1a26385a6a012747596a1a2738596a0d2147566a152141566a0d2747536a0e2647536a0a2e41536a0b2d41536a152741536a162641536a0f2747526a00274266690d213a66690d273966690e26396669002743656905293a65690028425f6904293c5f690d213b5f690d28395f691221375f690027485e69042e3c5e690027495d690028445d69042e3d5d69052e3b5d69052f3a5d691827375d690127485b6917213a5b690c2e395b691727395b690126495a69072d3b5a6901274959690128445969072e3b5969072f3a59690d21445869052e4258690d214956690529485669052f42566918293c56690d274953690e264953690d28445369122e3d5369132d3d53690f274952690c294452690f284452690c2e4352691727435269032640666804234066680422416568052b3a65680425406068042a3d6068052a3b60680424415f68032c3c5f68042b3c5f681a243a5b681a223b59681a253a5968052a4558681823405868052b485668182441566811303d5668182b3c5668142349526814254552680c2b4452681423396367072b3a6167042a3f6067082c396067032c3e5f67042b3e5f67092c395f670a2b395f670326465e670423465e6709303a5e670422475d67072a4557671a22425767093043566711303f5667182b3e5667072c4554671a2643546710264753671222475367082c455367092c4453670a2b445367
def domain3 : List Nat := codes3.map (value table3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows3_ok : verified table3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans3_ok :
    PlaneTables.plans 6432 = codes3.map (rows table3) := by decide +kernel

def table4 : Nat := 0x40100008000001008240100008000000808440100001000008008240100000800008008440080008000400008440080001004000008240080001001000200240080000804000008440080000801000200440020008000801000240020008000800800440020008000401000840020002000401200040020001004000800840020001000808000240020001000408000840020000804001000840020000800808000440008008001000800840008002004000808040008002001000a00040008002000408008040008000801008000820100008000020008220100001000080200220100000800080200420020010000400200420020008000820000220020008000440000420020008000420000820020002000420200020020001004040000220020000804040000420020000804020000820010008000420008020010001000480200020010000804020008020010000801020200020008010004000008220008010001000200220008008001040000220008008000880000220008008000480000820008002000480200020008000804080000810100010000001008210100010000000808410100002000020808010100001000080800810100000800081000810080010000400008410080002000420008010080001001040000210080001000880000210080001000480000810080000801040000410080000801020000810080000800880000410020010000801000210020010000800800410020010000401000810020002000820800010020002000441000010010010000401008010010001001040800010010001000880800010010000801041000010010000800881000010008010001000800810008002001040800010008002000880800004100010000001200204100010000000a00404100008000041000204100008000040800404100008000020800804100002000020a000041000010000480002041000008000480004041000008000280008040800100004002004040800080008200002040800080004400004040800080004200008040800020004202000040800010040400002040800008040400004040800008040200008040100100004012000040100080008208000040100080004410000040100010040408000040100010004480000040100008040410000040100008008280000040080100040008008040080100008080002040080100004080008040080020040408000040080020004480000011000100000080084011000080000810008011000020000812000011000020000280080011000010000880008010800100040000084010800100010002004010800080010400004010800080010200008010800080008800004010800020040200080010800020010202000010800010040800008010200100040010008010200100008080004010200020040410000010200020008280000010100100040010080010100100010012000010100080010410000010100080008810000010100010010480000010100010008880000010080100010080008010080020010480000010080020008880000
def codes4 : List Nat := unpack 40 680 0x2245637d031b45637d00263d637d01263c637d032638637d0d1f38637d042637637d031e465f7d0222445f7d041e445f7d02273c5f7d0327395f7d02293c5d7d0e1c3c5d7d0329395d7d002d3d5c7d012d3c5c7d131a3c5c7d032d385c7d042d375c7d1321375c7d091e465a7d0b1b455a7d0126425a7d0227405a7d0927395a7d0b26385a7d0b1b47587d0d1a42587d0b2245527d042642527d0b263d527d042942517d0e2142517d042d40517d132140517d092d3d517d0b293d517d0220485f7c0d1d3b5f7c02283a5f7c0025455e7c02293a5e7c0e1c3a5e7c0025495c7c0125485c7c071a485c7c0a1d455a7c0126435a7c0a1c48587c0c1a48587c0a1d47587c0d1a43587c002841587c0d1d3f587c092047567c0a1f47567c03263f567c0d1f3f567c0c1f49527c042643527c092549517c042943517c0e2143517c051b45637b111b3a637b052638637b062637637b112037637b0e1e3a617b072637617b071b44607b131b3a607b072737607b132037607b051e465f7b061e445f7b101e3b5f7b121e3a5f7b0527395f7b1020395f7b0529395d7b072a375d7b1125375d7b052d385c7b1025385c7b062d375c7b072b375c7b1225375c7b1323375c7b101b41587b101e3f587b0c2b37587b0e2042537b072740537b132040537b0c2446527b062642527b112042527b062942517b0e2342517b062d40517b072b40517b122540517b132340517b13243f517b071b47627a0d2538627a071b48607a072837607a051e495f7a061e485f7a0528395f7a0529395e7a072a375e7a1125375e7a111b435a7a0a2c395a7a0c2c385a7a0a2447567a0d2340567a0d243f567a0a2a3c567a0d2540557a0c293c557a0e2241547a0c293d547a0e2243537a072840537a0c2449527a112243527a0c2c3d527a0220406579091e3b657909203965790a1f3965790c1f38657902313a5e79171f395e79072e375e7900363d5c79171d3d5c7901363c5c790336385c790436375c790730375c790a1d4d5879151b4358790c3037587909204d56790a1f4d567909224c567915204056790a2e3c567904314351790436405179073040517909363d517901244164780223406478061c40647802243f6478092339647801244c637800323b637801323a6378052e386378181f386378062e37637802313a6178171f396178072e37617800353b607801353a6078072f37607802333a5f78052f395f78181a4258780033415878072f40537809353b53780b313b5378062e4252780b323b5278161e3a6177082e37617700204f6077191b3a6077082f3760771920376077051c4e5d7700323e5d7700234f5c77051a4f5c7700333e5c771923375c770b1b4c5b770c2f375b77181a425977003341597709204f53770a1f4f53770b204e53771620425377082f405377192040537709234f51770b234e51771623425177192340517719243f517709333e517701244165760223406576061c40657602243f6576092339657601254d6276071a4d6276171c3d62761721396276152538627600363d6076171d3d607601363c6076033638607604363760760730376076061d4d5f76181d3d5f7602343c5f760334395f760530395f760132435a760234405a760934395a7609234d56761523405676182140567603323f567615243f567609254d557603314155761525405576043141547604314353760436405376073040537609363d537604324352760022416675031b416675031e3f66750a1c3c66750c1a3c66750c21376675081a4d6275151b3e62750022506075031b5060750830376075051c4e5e7500323e5e750a1d4d5b75151b435b750c30375b7509234d57751523405775182140577503323f577515243f57750c214e5475162241547509225053751622435375083040537502224a6474041e4a64740f1c3d64740f2139647401264f5a7402274e5a74161e465a74191b455a740f2f395a741627395a74142e385a741926385a74012d4d5974131a4d59740135475974152d3859740d1a4f5874141a4d5874151b4b5874191b47587404264f52741922455274142e3d527419263d527404294f51740e214f5174042d4e517413214e517404314b517404354a5174162d3d517419293d517402204a6573081a45657301263e65730f1c3b65730126505a73171c49597301364759730d1a50587304294c57730e214c5773172145577315293b57730f214c567315204a567316204756730426505273082e495273083045527304295051730e2150517304364a517307304a517316254951730e303e5173141f3865720f1d3d647200354959720135485972133037597200284f5872191b48587214303758721928375872033146577204314457720e2f3c577203274e567216224456720f2f3c567216273c5672031e4666710222446671041e44667102273c66710327396671121d4d597102334859711030395971121f4d57710332465771152446577103334557710432445771102e3d5771112f3c5771122e3c577103264f55710d1f4f5571141f4d5571142e3c557119263c557104264f54711922455471142e3d547119263d5471042c4f51711924495171192c3d517100254666700125446670071a446670002d3b6670012d3a6670131a3a6670061d4a6470012c3e64700036465b70171d465b700136445b70002b505870101a50587000344b5870052f4a56701623445670162b3a5670171f4b55701625445570162d3a557019293a5570072f4a547016254654700e2f3e5470162d3b547019293b5470121f505270192c3b5270061e4a646f111b3e646f0f2339646f082a38646f131b4c5b6f171e465b6f1727395b6f172b39596f182d38596f181b4b586f0e204f536f07274e536f13204e536f083146536f0f353b536f14313b536f06264f526f11204f526f083246526f083345526f14323b526f06294f516f0e234f516f062d4e516f072b4e516f12254e516f13234e516f06314b516f06354a516f07334a516f0e333e516f12313e516f071b44666e131b3a666e072737666e132037666e082c38646e103638596e123637596e133437596e101b50586e143437586e053146576e172446576e063144576e10313b576e0e333a576e12313a576e05274e566e10204e566e0f333a566e083144556e0f353a556e14313a556e0e204f546e07274e546e13204e546e083146546e0f353b546e14313b546e002d3d666d012d3c666d131a3c666d032d38666d042d37666d132137666d01244b656d0035495b6d0135485b6d1330375b6d012c4f5a6d121d4e5a6d192c385a6d032b4e566d10214e566d03334a566d162b3c566d03294f556d032d4e556d03314b556d03354a556d162d3c556d19293c556d04294f546d0e214f546d042d4e546d13214e546d04314b546d04354a546d162d3d546d19293d546d042c4f526d192449526d192c3d526d071b47666c0d2538666c061e4a656c111b3e656c0f2339656c082a38656c171e495b6c1728395b6c0d36385b6c111b505a6c0f34395a6c06294d576c0e234d576c063147576c172a3d576c18293d576c0d234e566c0f234d566c18224a566c0d254e556c08294d556c0f254d556c083147556c0d313e556c0e2250536c07284e536c083149536c0f363d536c112250526c083249526c09204b656b0a1f4b656b0b204a656b141f3f656b09273e656b0f2143646b09283e646b162048636b0f303a636b16283a636b0327505f6b082f485f6b1920485f6b0830445f6b14303a5f6b19283a5f6b171f4b5e6b1625445e6b162d3a5e6b19293a5e6b0329505d6b03364a5d6b1625485d6b0927505a6b0f2f435a6b1627435a6b0b2345656a121f41656a0b2a3b656a042a43646a112143646a042c41646a042c4c636a052e49636a181f49636a062e48636a033445636a053045636a152c3b636a11303a636a042d4c626a13214c626a072f47626a152546626a152d3b626a072e48616a033645616a072f48606a033646606a043644606a073044606a13303a606a0b34455a6a112f435a6a122e435a6a0b3447586a152b43586a103041586a0b204766690c21446669032741666914214c626915204b6269082f47626919204762690d2f3e626915273e626903265061690d1f506169082e4861690327506069082f4860691920486069083044606914303a606919283a6069052e4b5e69181f4b5e69102e3e5e69192a3a5e69032a505d69152c3e5d69032b505c691021505c6903344b5c6905304b5c691923485c6910303e5c690b284c5b690c2f485b690c30445b690d2f435b691527435b690b34475969152b43596910304159690c24466568062642656811204265680c2449646811224364680c2c3d646807274d626813204d626813224c62680d353b626813244c5e680535455e680732445e6811353a5e6813323a5e68072c4d5d680732485d6811363c5d680535495c680635485c680733485c6810363d5c6812363c5c6813343c5c680c334858680d334358680d3442586818284258680a2d3c66670a244b65670f23426567082b406567142340656714243f656705284e63670f343c636717224b626708314861670f363c61671022505f6705284f5f670833485f6714343c5f6705294f5e67052d4e5e6710254e5e6705314b5e6717244b5e6705354a5e6710313e5e670a35485b671728425b670a2c4f5a670f33435a670f34425a671434405a67
def domain4 : List Nat := codes4.map (value table4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows4_ok : verified table4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans4_ok :
    PlaneTables.plans 10305 = codes4.map (rows table4) := by decide +kernel

def table5 : Nat := 0x800020000020010018800020000020004084800020000010004208800020000008040014800020000002040084800008040008000014800008040002000084800008020008000210800008020002000280800008010020000018800008004020000084800008004010000208800001040008010010800001010020004080800001010008040010800001010002040080800001004020010080800000840010004004800000820020010010800000820010004200800000804010040004200020002000000218200020000408000210200020000402000280200020000220000014200020000120000018200002040202000004200002040102000008200002020202000200200002006000000208200002004408000200200002004220000004200002004120000008200001040108000010200001040102000080200001010220000010200001006000000280200001004210000200200001004120000080200000842000000014200000822000000210200000820120000010200000810420000010200000804410000200080020002000010018080020002000004084080020000408010010080020000210004004080020000110004008080008020108000010080008020102000080080008012000000018080008010408000010080008010402000080080008006000000084080008004210000004080008004110000008080002020108004000080002012000004008080002010408004000080002006000010008080002004408010000080001012000004080080001010210004000080001006000010080080001004210010000080000822000010010080000820110004000080000810410004000080000804410010000040020002000004208040020000408004200040020000220004004040020000202040004040020000120004008040020000102040008040008040202000004040008040102000008040008020202000200040008006000000208040008004408000200040008004220000004040008004120000008040001040108004000040001010220004000040001010202040000040001004220010000040001004108040000040000842000004004040000822000004200040000820120004000040000820102040000040000810420004000040000810402040000040000806000040004040000804420010000008020002000040084008020000420010080008020000210040004008020000110040008008008042000000084008008040210000004008008040110000008008008022000000280008008020210000200008008020120000080008008010420000080008002042000010008008002040408010000008002020220010000008002020108040000008002012000040008008002010408040000008001042000010080008001040210010000008001012000040080008001010210040000008000840410010000008000820110040000008000810410040000
def codes5 : List Nat := unpack 40 546 0x127395d770427345d771020335d770024415b771320335b77031f455977012b395977121c395977131c385977042b3459771322345977071e4055770f193c5577002b3e5377121a3e5377012b3c5377121c3c5377072b345377092b335377071f455277091f425277131a3e5277131c3c5277042b3e4c7713223e4c77092b394c770327355c760220445b760222465a76051a465a76051c435a76051c445976032a355976112235597600293b56760f1a3b567608293256760c1a4652760b1c4452760c1c435276072a3552760b223f4f76032a3a4f7611223a4f76072a364f760c22464c760418465d750d20355d75061a465875061c4358750a194256750a1a4156750a1943557507263555750b194554750b1c415475131c3a5475072b355175072145507509214250750a204250750e223a50750b22414e75042b3a4e7513223a4e75072b374e75092b374d750f18395c741018385c740f1b375c740d1e365c74101b365c741021335c741023325c74061b3f5b740225395b741118395b74111b375b740625335b740223455a74051b455a74051d425a74051e425774022939577406293357740f183d55740f1b3b55740a283355740a2a3353740c1b4552740c1d42527402293d51740c293351740c23454c740a2a394c740223465a73051b465a73051d435a73051d4459731123355973051e4357730f183d56730f1b3b56730a283356730b1e3f547302283e5473111e3a54730b283454730c273454730c1b4652730b1d4452730c1d4352730b233f4f7305253c4f7311213c4f7311233a4f730b25384f7305273d4e7305283c4e730b28384e730c27384e7305283e4d730f243b4d730c23464c730a24444c7301213d607201233b6072031d3b6072081d36607208213460720418475b721418395b72002d375b72141b375b72042d325b72161c385a721622345a720a1a4753720a2c335372161c3d52720a2c394c7200213e627103183e627101213c627101233a6271031d3a62710918386271071d366271091b366271072134627109213362710a20336271092332627101213d617101233b6171031d3b6171081d3661710821346171031e3a5e71071e365e710123495a71031d495a7101234b5971031d4b5971032d3559711423355971031e495771033035577101303b547101313a5471141e3a54710931325471071d4b5271091b4b5271081d495271072d3552710721474f7114213c4f71032d3a4f7114233a4f71072d364f7103303b4e7103313a4e710731364e710830364e710931364d7109234b4c710418475d701418395d70002d375d70141b375d70042d325d7000214a5c7003184a5c700418485c701518395c701619385c701718385c70002f375c70151b375c70171b365c701721335c70042f325c701723325c70061a475870022c395870062c33587002224a5770051a4a5770061a485770022e395770062e335770081848557015183d5570002f3b5570151b3b5570082f3255700c1a485170022e3d51700c2e33517002203d5f6f00243b5f6f0c20335f6f0824325f6f05193c5e6f031f3a5e6f0b19385e6f071f365e6f00244b586f031f49576f081848566f15183d566f002f3b566f151b3b566f082f32566f0b1947546f141f3a546f072147506f14213c506f032d3a506f14233a506f072d36506f0c20484d6f15243b4d6f05193e606e091f36606e0130375d6e02204a5b6e1724325b6e051c4a596e061c48596e062e34596e151e3a556e0b1c48536e022e3e536e0b2e34536e0b1c4a526e062e3e4c6e02223e626d051a3e626d051c3c626d0b1c38626d0b2234626d051c3d616d0c1c38616d0c2234616d031e495c6d0330355c6d00244b5b6d0b22474f6d052c3c4f6d0b2c384f6d061a3e5f6c061c3c5f6c0b1c395f6c041d495d6c0a1a4a566c072f35556c0b1c4a546c16223e506c0b224a4e6c062e3c4e6c0b2e394e6c062e3e4d6c081d40606b01263d606b082634606b00254a5b6b0d19475b6b002d415b6b141b415b6b171b3f5b6b1725335b6b0d1c485a6b0e1a485a6b002f455a6b151b455a6b012f425a6b151d425a6b0d2e345a6b0e2e335a6b101a47586b003145586b013142586b141e42586b102c33586b00294a576b0f1a4a576b101a48576b151e42576b102e33576b172933576b082f454c6b0e2e3d4c6b0b1c40626a012b3a626a121c3a626a092b32626a0c1c40616a012b3b616a121c3b616a01274b5d6a0128495d6a1427355d6a0f19495c6a1527355c6a1119495b6a012b495a6a121c495a6a022e465a6a012b4b596a121c4b596a112e35596a122c35596a142b35596a152a35596a0f2c3a506a14293a506a0b2c404f6a0b2e3f4f6a112e3a4f6a122c3a4f6a142b3a4f6a152a3a4f6a092b4b4c6a0c2e464c6a0c1d4060690a1f3f6069121d3b60690c263460691018475d69161e3f5d691628345d690e31325d69102d325d690f184a5c691018485c69161e405c69102f325c6902254a5b6911184a5b691318475b69022d415b69161f3f5b69132d325b69022f455a69162b345a69023145586902294a57690a2a4a4c690c2f454c690b1d40626802263e626812183e6268121d3a62680b263462680c1d4061680a1f3f6168121d3b61680c263461680b1e3f5f6802283e5f68111e3a5f680b28345f680c27345f680b1e405e680f1f3a5e68121e3a5e68121d495a68022f465a68121d4b5968112f355968122d355968111e495868023146586811303558680f1f495768121e49576812303557680a274750680a303f50680f2d3a50680b25484f680b26474f680b2d404f680b2f3f4f68112f3a4f68122d3a4f680b28484e680c27484e680b31404e680c30404e6812303b4e6812313a4e680c2f464c68002b3e6267121a3e6267012b3c6267121c3c6267072b346267092b336267012b3d6167121c3d6167082b3461670031465d670130445d670131435d67141e435d67151e435c67141f435b6707294750670f2c3c506714293c5067072a484f67072b474f67112e3c4f67122c3c4f67142b3c4f67152a3c4f67072145626609214262660a204262660e223a626608214561660e223b6166082146606609214460660a2044606604293a5e6610223a5e660729375e660d204b5b660425495b661620445b660e22495a661622465a660e224b596604294957661022495766102c3a54660a2c43536607294b51660829495166082440606512203d60650427475d6504303f5d651427395d6503274a5c650427485c650330415c650430405c651527395c651727385c651524425a65032a4a596511224a5965042a485965042b4759651322475965112e395965122c395965142b395965152a395965132c385965172a385965072848556508274855650731405565083040556515273d556515283c5565072a485365072b475365112e3c5365122c3c5365142b3c5365152a3c5365072a4a5265132c3c5265172a3c52650c20425f64042a3a5f64072a375f640b22415e64042b3a5e6413223a5e64072b375e640d204b5d640425495d641620445d640426495c641721435c64042a495864062c435864042b4957641322495764062e4357640d2e3b566407264b556408264955640b2c415464132c3a5464172a3a5464072b4b5164082b4951640b2e4451640c2e4351640b234562630a244262630c234561630a2a3961630c234660630a2444606306293c5e630b29395e631023495c630d244b5b631624445b63062d435b630a3142566316293d56630a304455630a314355630b314554630c30455463
def domain5 : List Nat := codes5.map (value table5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows5_ok : verified table5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans5_ok :
    PlaneTables.plans 17026 = codes5.map (rows table5) := by decide +kernel

def table6 : Nat := 0x200008000100801800200008000100408200200008000100402800200008000080410800200008000044001200200008000014008200200008000014002800200004000080880800200004000080600200200004000048001200200004000018008200200004000018002800200002000100a01000200002000100888000200002000100602000200002000080610000200002000048011000200002000044082000200002000018018000200002000014202000200000800108001800200000800084080800200000400108008200200000400108002800200000400088010800200000400084200200080008100000011800080008040040011000080008040010018000080008020100001200080004100000201200080004100000088200080004100000082800080004080040001200080004080010008200080004080010002800080004040040082000080004040010202000080004020080080200080002100000211000080002100000098000080002080040011000080002080010018000080002020100082000080002020080090000080000880100001800080000840100201000080000840100088000080000480100008200080000480100002800080000480080010800080000440100202000080000440080210000040002100000a01000040002100000888000040002100000602000040002080040801000040002080040402000040002080010808000040002020080880000040002020018002000040000900008001800040000880080400800040000840080600000040000840048001000040000840018008000040000500008008200040000500008002800040000480080800800040000440080a00000040000440048002000040000420088000200020008100000410800020008040040410000020008020100400200020008020014000200020004100000880800020004100000600200020004080040400200020004080010800800020004040040880000020004040010a00000020004020018000200020002100000610000020002080040410000020002020100880000020002020018010000020000900004080800020000880100400800020000880014000800020000840100600000020000840044080000020000840014200000020000500008010800020000500004200200020000480100800800020000480044000200020000440100a00000020000440048010000020000420108000200010008100000418000010008020100801000010008020100402000010008020080410000010008020014002000010004100000a010000100041000008880000100041000006020000100040800408010000100040800404020000100040800108080000100040200808800000100040200180020000100009000042010000100009000040880000100008801004080000100008800440010000100008800140080000100008201080010000100008200840800000100005000080180000100005000042020000100004801008080000100004800440020000100004201080020000100004200880100
def codes6 : List Nat := unpack 40 618 0x21445e7d02273e5e7d0022465b7d061b465b7d062a375b7d082a36597d06293b587d0b2936587d081b46577d052144577d022a3c577d04293c577d082a37577d022b3e557d0d1d3e557d102136557d063037537d122236537d02303c517d042f3c517d101f3c517d121d3c517d10213b517d083037517d0b2b44497d0b2f41497d0021455d7c0927385d7c0022485a7c061b485a7c0c1b425a7c002448597c0c2739597c002645587c062045587c092042587c0d2239567c062e37567c0e2437567c062c3a547c0e213a547c0d2638547c022c40517c042e3d517c092c3a517c11213a517c0c2e37517c142437517c0d22484b7c0c2d414b7c1422414b7c0d2645497c093141497c112641497c0022435f7b061b435f7b081b425f7b0021455e7b0927385e7b0021475c7b0521425c7b0b27385c7b0022485b7b061b485b7b0c1b425b7b081b48577b052145577b0c1b43577b0e1d3c567b082d36567b0f2236567b092b38557b092c36557b112136557b0e1f3c547b062c3b547b0e213b547b0b2b38547b0b2c36547b132136547b0e1f3d537b0c2d36537b142236537b0f1f3d517b111f3c517b141d3c517b092c3b517b11213b517b092b47497b0b2b45497b0122435f7a0322415f7a02283c5f7a0828375f7a0121455e7a091c415e7a0121475c7a0b1c415c7a04283c5c7a0122485b7a04283d5b7a0c28375b7a081a48597a071f43597a0c1a43597a071d47587a091a47587a0b1a45587a09283b587a0f1f3d527a111f3c527a141d3c527a092c3b527a11213b527a022b474f7a0d1d474f7a131d414f7a022b484e7a0d1d484e7a042b454e7a0d1f454e7a111f414e7a141d414e7a0d22484d7a0c2d414d7a1422414d7a092b474a7a0b2b454a7a0023435d7903273e5d790a27385d790023475a790523425a7905283e5a79002547587905254258790a2042587905283f5879012c3f55790d1c3f5579012e3e55790d1e3e55790d233955790d2538557901313e53790e233a5379052c3f5279052e3e52790f203e5279121e3c51790a2c3a51790f233a5179002e464e790d2a394e791227394e7913273e4c790e2a3c4c790d23474b791323414b7912283c4b7913273f4a790d254749790a3141497913254149790023455d780729385d780025485978072a395978012d3f56780e2537567801313e54780e233a5478141b3f527811203e5278101c405178121e3d517811233a51781425375178002d4650780e1b465078121b4250780e2a3750780031444f780e20444f781020424f780e293a4f780e2a3d4c78072d464b7812283d4b780e29404a78073144497810284049780a1b425f770023455e770729385e770023475c770523425c7705283e5c770a1b4857770523455777032a3d57770a2d365677111a3e5577072f3855771123365577131a3e54770e233b5477132336547703303d517711233b5177002f474f77052f424f770e293b4f771329364f77002f484e770030454e77112a364e771429364e770e2a3d4d77072f474977081a4662760a1f416276071d466176091a466176071f4461760c1a446176081b4660760521446076022a3c607604293c6076082a37607602333c5676171d3c567608333756760a3237567604333c5476171f3c547615233b547617213b547604333d5376171f3d53760c333753760532444f76191d414f7615293b4f760c34414d76152a3d4d760122436375032241637502283c637508283763750124476275012643627503264162750b1e41627508283a62750126456175022840617509283a6175151e3d5575182437557518223a53751826375375151b4750751520454e75061e466174042542617404283f6174151c3f5574151e3e557415233955741721395574152538557417243855741726385374192139527408353852741924385274152a394e741621474c741921424c741523474b741721474b741624474a740635434a741626434a740835424a741924424a74152547497417244749741726434974061c446373022342637302283e6373061e466273042542627304283f6273172239567317263854730c34395273093538527304344250730235424f730634484c731622484c730c34424c731722484b731822464b730635454a731626454a730935424a73172645497318264449730a1f4262720b29386072181d3e557209333855720b33385472161d474f72191d424f72161d484e72161f454e720634484d721622484d720c34424d7209334749720b33454972062f3a61711026366171151b3f5e711624375e71161d3c5d710834365d7106343a5b7116223a5b710635375b711626375b7106343b5a7116223b5a710b34365a711922365a7105323f597116243b59710835365971192436597102353c577108343a577108353757711924375771022b3e63700d1d3e63701021366370042b3f62700d1f3f62701224366270151b3f5f701624375f7015203e5c7016213a5c70161f3d5a700c34365a70161d405870093536587012323d4b7015303d4b701032404970152f4049700e1d3c636f082d36636f0f2236636f062e3b626f0e243b626f0b2b39626f083136626f0b2e36626f0f2636626f132436626f0e1d40616f093136616f112636616f13323d4b6f02313c606e082d3a606e0f223a606e083137606e0b2e37606e0f2637606e132437606e151e3d5e6e1824375e6e03323d5d6e181d3c5d6e18223a5b6e1826375b6e18223b5a6e033240596e18243b596e152d3b506e133237506e11323a4e6e152d404d6e15313d4d6e13323d4c6e151c3f5e6d151e3e5e6d1523395e6d1721395e6d1525385e6d1724385e6d03323e5d6d0833385d6d0a32385d6d1726385b6d0b33385a6d0b3339586d1232394e6d1530394e6d15313e4d6d13323e4c6d13323f4a6d032b3e636c0f1a3e636c0a2b38636c0a2c36636c0f2336636c141a3f616c073039616c142536616c052c3f606c052e3e606c0f203e606c161e3c5f6c161c405b6c18203e5b6c0735385b6c162c3b506c192b38506c192c36506c162e3b4f6c192b394f6c0f35364f6c192e364f6c162c404d6c14333c4b6c18303c4b6c0f3340496c042d3f606b02313e606b122239606b102638606b1722395f6b181d3e5d6b0933385d6b1726385c6b181f3f596b0c3339596b0a2d36636a131a3f626a0e253b626a0a3136626a132536626a052d3f606a131b3f606a181b3f5e6a161e3d5e6a0734395e6a033440576a03353d576a191e3d576a0e343b506a162d3b506a133436506a192d36506a1135364e6a0e34404d6a162d404d6a0e353d4d6a16313d4d6a13333d4b6a0e1d4661690e1f4461690230426169042f426169101f426169121d4261691529385e690434425b69161f435969161d475869191d42586904344357691032385569152f3855691032474969152f4749691332444969032b4662680f1a4662680130436268121a4362680330416268012f486168101a486168111a4661680130456168121a456168141a4461680f1b466068052c446068121b4360680f2a3760680134435f68171b435f680334415f68191c415c680134485b68171b485b68181b465b68182a375b680533455868191a45586818293b58680f33375668172c3b5468143337536818303753680d34484d681434414d68192b454a68062c4463670e214463671021426367062e4662670e2446626712244262671621455d670634485a671622485a670c34425a671624485967063545586716264558670935425867152d3f566715313e546706304362660830426266062f486166063045616609304261660c2f4261660634435f661622435f660834425f661621455e661621475c661921425c660634485b661622485b660c34425b66083448576619214557660c3443576611323e556613323e54661021476065082d4660650f224660650b2c446065132144606512224360651722435f651523455e651721455e651821445e651523475c651721475c651722485b651822465b6508334859650a324859650c3343596509334758650b334558651032474f65152f474f651332444f651032484e65152f484e651132464e651232454e651530454e651432444e650a2d41636410283c63640d254762640a314162641325416264073144616410284061640734435d6418293c5d640734475a6419283d5a640735435964172e3d556417313c5464172d40536417313d53640f344052640f353d5264192e3d526411353c52640d344750641334415064192d4150640d35454e641135414e64
def domain6 : List Nat := codes6.map (value table6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows6_ok : verified table6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans6_ok :
    PlaneTables.plans 41988 = codes6.map (rows table6) := by decide +kernel

def table7 : Nat := 0x10002000080212000010002000080141000010002000080114000010002000040842000010000820008041000010000820008014000010000820004042000010000810008201000010000810004202000010000810004104000010000804040041000010000804040014000010000440008210000010000440004140000010000420008840000010000410008a000000100004040802100000100004040408400000100001400400120000100001200800120000100001100801010000100001100408020000100000c00400410000100000c00400140000100000a00800410000100000a0080014000010000090080201000010000090040804000008002001000842000008002000800a02000008002000800904000008000820200012000008000820100042000008000810200101000008000810100202000008000810100104000008000805000041000008000805000014000008000804800201000008000440200110000008000440100140000008000410200900000008000405000840000008000404800a000000080001410000120000080001408001010000080001208008020000080001110008020000080000c10000410000080000c10000140000080000c08002010000080000a08008040000080000910008040000040020010080410000040020010080140000040020010040420000040020008082010000040020008042020000040020008041040000040020002400120000040020001400420000040004102041000000040004101082000000040004050040400000040004048042000000040004042400100000040004041400400000040001110080010000040001110040020000040001101400020000040001048400010000040000910040040000040000902400010000040000901400040000020020010088040000020020002801010000020020002408020000020020001802020000020020001801040000020008202080010000020008202040020000020008201080040000020008050040040000020008042400010000020008041400040000020004402041000000020004401082000000020004202088000000020004042408000000020004041802000000020001410080010000020001410040020000020001401400020000020001201800020000020001050800010000020000c10040040000020000c02400010000020000c01400040000020000a02800010000020000a0180004000001002001008840000001002000808a000000010020002801100000010020001801400000010008202080100000010008201080400000010008102041000000010008101082000000010008050040400000010008048042000000010008042400100000010008041400400000010001410080100000010001408041000000010001208088000000010001110088000000010001101801000000010001050800100000010001048408000000010000c10040400000010000c08042000000010000c02400100000010000c01400400000010000a02800100000010000a0180040000001000090240800000001000090180200
def codes7 : List Nat := unpack 40 668 0xc1d3f5d7e0c1f3c5d7e0c1e3f5b7e0727385b7e0c1d415a7e0c29355a7e0d27355a7e082f37567e0c2b37567e0c2c36567e072d38557e151f38557e0d2d36547e0d2f35547e012d3f517e0f2737517e152637517e122735517e082d414e7e0c2a414e7e0f24414b7e14243c4b7e0f293b4b7e0d2f3c4a7e1529384a7e081f405f7d0b1d3e5f7d0828375f7d0c1f3d5c7d062739597d052d3a537d161d3a537d161f39537d162237537d0e2e35537d162335537d012d3e527d112735527d052c40507d101f40507d131f3d507d102837507d052d3e4f7d161d3e4f7d062d3d4f7d082e404d7d1127394d7d1023404b7d13233d4b7d10283a4b7d16223e4a7d01243e5e7c0b1e3e5e7c06263b5e7c0c1e3f5c7c0727385c7c0627395a7c04273a587c072739587c062f39547c042e3b537c042f3a537c151e3a537c072f39537c152336537c072b40507c121e40507c131e3f507c122836507c042f3e4f7c151e3e4f7c062f3c4f7c082e404e7c1127394e7c0b2e3c4c7c0f273a4c7c15263a4c7c1227394c7c0e1b3e5d7b03243e5b7b0e1c3e5b7b0d1c40597b0e1b41587b111b3b577b032c40517b162537517b0a2f3e4d7b092d414c7b091d41617a0a1f3d617a092935617a00233d607a05253a607a083137577a091d45557a0a1f43537a05303a537a181d3a537a181f39537a182237537a182335537a002644527a012544527a01303e527a0525444f7a05303e4f7a181d3e4f7a06303d4f7a0a26454d7a0831414d7a0a323e4d7a0d25434a7a18223e4a7a0d313d4a7a0a1e3e627900293862790d2536627904204161790a1e3f617901204556790420455579062042557907313855790a1e45547906333954790d313654790a1e47537904333a5379171e3a5379073339537917233653790026475179012547517900323f517901313f517904333e4f79171e3e4f7906333c4f790a26454e790831414e790a323e4e790a26474c790a323f4c7917263a4c790520406078091e40607800243d607805253b607809283660780e2536607800343857781920355778091d4655780a1e48537805303b5378181d3b53780e303653780e3335537818243553780026485178012548517800343d51780a26464d780833404d780a26484c780a343d4c780b303d4c781828384a780d1b3d627703223f607705213f607702233d607707213d607703233c6077081b475777032244547705214454770d1b435477022644527705303f5077181d3f507707303d5077171f3d5077181f3c50770929424b7718223f4b7717233d4b7718233c4b7702243d607603243c60760e1c3c6076081b49577602343857761a1b385776081c4856760334385676022648517602343d51761a1b3d517603343c51760c303d4e760c333c4d761727384d7617243d4b760e333c4b7618243c4b76032838627502243d617503243c61750e1c3c61750322465475052146547503224953750521495375022443537503244253750e1c4253750226465275191c3c527505254950750c25434e750c313d4e7519213d4e750927424c751a213d4c750e1b416174032340607403283a60740b1b455774191b3a57740c31375774192137577406214855740e1b4555740027445274191b4152740029485074181f40507418283750740328444f740a27454d740c31414d741921414d740e31414b741823404b7418283a4b740d1c406273022441617302293b61730b1c455673191c3a567306214955730223465573072146557302244555730027475173002949507307334050730229464f730a27454e730c31414e731921414e730a27474c731a21414c7317273a4c73141b386272022b3a60720f1c3a6072121c39607212213660720120445e720833375e72081b475d72081c475b720121445a720f33375072172b3750721230365072172c3650721233355072022b444f720f1c444f720a2b474b721420424b720f333a4b72172b3a4b721233394b72172e384a72032a3b6171101b3b6171092d366171092f35617116203561710034385f711920355f71081c485c710334385c710121465971191c3959710c31365971192136597101214858710b1b4358710334395871002b485071032a464f71101b464f711320434b7110313b4b711021464a711631384a71091d455d700520445c70091e445c70181f385c700520455b70091e455b700620435b700a1e45597006333959700d313659700a1f43587005303a5870181d3a5870181f39587018223758701823355870002b44527011303652701133355270002c43517010313751700a2b454d701133394d701431384d700a2c434c7010303a4c70182a3a4c70182c394c700420445f6f0730385f6f171f385f6f0520445e6f091e445e6f181f385e6f0322445a6f0521445a6f0d1b435a6f0d1c42596f022b44526f0f1c44526f032a47516f101b47516f022c43516f121b43516f032c42516f1021444e6f172e384d6f0d2d36626e0d2f35626e042e3b606e042f3a606e151e3a606e072f39606e152336606e0124445e6e0b1e445e6e0d34365e6e0c1d475d6e0c1f425d6e0c1e475b6e012d47516e153237516e1a2e35516e141d49506e042f444f6e151e444f6e1422494b6e1424424b6e0d2f424a6e0a1f465f6d0024445f6d06303b5f6d0621485d6d0e1b455d6d0d1c485c6d0324445c6d0e1c445c6d0323465b6d0324455b6d0e1c455b6d141b46526d002f44526d131c44526d002e48516d163137516d0a2e464d6d1421464d6d0a2f454d6d0a2e484c6d1421484c6d16303a4c6d182d3a4c6d121c40606c002f3f606c131c3f606c191b3f5d6c02343e5d6c1a1b3e5d6c191c3f5b6c1a1c3e5b6c0027445a6c191b415a6c023441586c1a1b41586c172737586c111b49556c022c46556c121b46556c141b46546c002f44546c131c44546c141b49536c153337536c172f37536c1425494b6c1233404b6c13333f4b6c15333e4a6c172f3e4a6c072b40606b121e40606b131e3f606b122836606b191d3f5d6b04343e5d6b1a1d3e5d6b06343c5d6b191f3c5d6b0626495b6b0726465b6b191e3f5b6b1a1e3e5b6b0128445a6b191d415a6b1929355a6b043441586b1a1d41586b1a2935586b012c46566b192b37566b113436566b192c36566b062a49556b111d49556b042c46556b072a46556b0f1f46556b121d46556b141d46546b131e44546b141d49536b1326444e6b192a414e6b0f34414c6b1a2a414c6b14343c4c6b0f29464a6b052d3e626a161d3e626a062d3d626a052d3f616a161d3f616a072d3d616a151f3d616a161f3c616a191d3f5f6a04343e5f6a1a1d3e5f6a06343c5f6a191f3c5f6a0626485e6a05343e5e6a06343d5e6a191f3d5e6a042745596a062742596a052d45546a161d45546a062d43546a042e48536a052d47536a161d47536a072d43536a151f43536a161f42536a0f27454d6a1526454d6a1127424d6a15323e4d6a192e3c4d6a1028474b6a1228434b6a0328445a6902294659690229485869111b495769022c465769121b465769111c485669032c4656691625444e6916303e4e69182d3e4e6915333e4d69172f3e4d6916303f4c69182d3f4c69092d416168092e40606816253a60680b25445f680a343e5f680b303e5f680927445c680927455b680a274559680c3141596819214159681121485568092d4555680a2e485368142148536816303a5368182d3a53681425485068182c4050681625444f6816303e4f68182d3e4f680a2f3e626715204161670a2f3f61671920415e670b333e5e670c25475d670c313f5d6719213f5d671a213e5d670c333f5c670a27455a670c31415a671921415a670a274758671a2141586717273a58671121495567122146556715204555670a2e46546714214654670a2f4554670a2e49536714214953670a2f475367172e3b536715333a5367172f3a53671425495067123340506713333f506715333e4f67172f3e4f670e2a416166102340606613233d606610283a60660829485c660d26485c660e26445c660d343d5c660e26455b660e323e5b6619233d5b6619224159660d3240596619293959660b2a455766192a3a57661134395766192c39576611224855660e2a45556614224853661326445266192a4152661028444f660d2b406265132938626514283862650f2441616514243c61650f293b61650828475d6519223f5d651a223e5d6519233c5d650829495c650d26495c651a29385c651922415a650d32405a651929395a650b294258651a224158651a293958650b2b45566511323b5665192b3a566511224955650f2346556512224655650f2445556511244255651422465465142249536514244253651326475165123240516513323f51650f29464f650d2d3d626416223f606415233d60640e2e3c606416233c60640d343c5f640829485e640d26485e640e26445e640d343d5e640c294259640d27425964082d4757640c2a4757640c2c425764082e4856640c2c43566416224454640d2d4354640f2744526415264452640f294850640d25495f6317243e5f630929465e630e333e5e6318243e5e63112149576312214657631520455763092e465663092f455663162045566315333e5263172f3e5263162547516316313f5163
def domain7 : List Nat := codes7.map (value table7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows7_ok : verified table7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans7_ok :
    PlaneTables.plans 53256 = codes7.map (rows table7) := by decide +kernel

def choices : PlaneCSP.Domains := ![domain0,domain1,domain2,domain3,domain4,domain5,domain6,domain7]
private theorem represented : PlaneFinish.domains = choices := by
  funext i
  fin_cases i
  · exact lift 15 table0 codes0 rows0_ok plans0_ok
  · exact lift 240 table1 codes1 rows1_ok plans1_ok
  · exact lift 1808 table2 codes2 rows2_ok plans2_ok
  · exact lift 6432 table3 codes3 rows3_ok plans3_ok
  · exact lift 10305 table4 codes4 rows4_ok plans4_ok
  · exact lift 17026 table5 codes5 rows5_ok plans5_ok
  · exact lift 41988 table6 codes6 rows6_ok plans6_ok
  · exact lift 53256 table7 codes7 rows7_ok plans7_ok

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem result : StarSearch.tree 8 choices [] 0x16c89b5eb7228faf62895d749d697b6d77e4b0b4e556a79d7246de8e3b2ca9a6ea71d6f44d35acf9c4e5b23ba38aaa64bf4962722f9a6ac753893cabda393ab12d97d138926dc4d37738b6d5e9d76bf4a955691db22ee26dd972b1c3745637f372c79bef452b8e5954a925ae92a72db2692c2fe9739aecb48accacfefa9dd324e1f95f724eb9f2d2afdab3ab27554a9c5538bfbad8a94d58aa69cf2aa9b964d36557529565b52baeb1e92c91569aaad9efa62b3496256dd5ad1c5ebd2571f69399549c4db8db5a4ba2db429cf5c5d2aa5b23ce6da25158e6cae94c52ab9eda36dcadaefb55b91f5eb73d2d692c6ab7229145525957d559272b9fe7958dafa44da4d695d90fbd39d6f656eb7fd9d7b5a7ee91c7627664f77bb7236ab70c55556dce36e3cf46dd4ea71456e722f95da3d9b71a7a5ae38b7f54597a9379b7376d586ecfe8d5762ae5cd2b56b2cb5b556ae78e5a97b29ba7f635635eeceb95db5cb3397b6d5cd3b5b8936b6fd2ab4adb72386d715d2b96acb2b3db2c4f4b2599e897f6a9953738ffb9cf65793597f5fd276dab3349cf5f71b71e6f549b9ee49ca76eae72c7fd4e36d3ae3d246bc55c54af9aee5b234bacab6e492a52ecbe52bc9b87e955955cf38ab6daefd6bcb6c548 = some 0 := by decide +kernel

theorem impossible : ¬ ∃ (P : Finset (Fin 111)) (K : PlaneGeometry.Cliques),
    PlaneGeometry.Cover P K ∧ PlaneGeometry.Seeded P K := by
  rintro ⟨P,K,c,s⟩
  have h := PlaneFinish.cover_feasible c s
  rw [represented] at h
  obtain ⟨f, available, consistent⟩ := h
  exact StarSearch.sound f consistent 8 choices [] _ _ (fun i _ => available i) result

end
end PlanIndex
end Catalog1

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R1.H1
  intro last hl
  rcases Finset.mem_insert.mp hl with hl|hl
  · subst last
    exact Catalog0.PlanIndex.impossible
  · obtain rfl := Finset.mem_singleton.mp hl
    exact Catalog1.PlanIndex.impossible
