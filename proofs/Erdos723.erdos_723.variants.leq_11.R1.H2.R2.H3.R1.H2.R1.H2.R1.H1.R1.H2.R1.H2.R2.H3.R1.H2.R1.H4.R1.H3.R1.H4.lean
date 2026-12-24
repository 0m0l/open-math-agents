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
namespace Catalog6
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
  {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256},{24,1056,4100,10305,17026,33024}}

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
def links : List Nat := [4722366482869645212670,4722366482869645213695,4722366482869645213695,4132070671411159498743,4722366482869645213695,4722366482869645209567,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645212670,4722366482869645213695,4722366482869645209567,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722348450876802072575,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4722366482869645213695,4132070671411159498743,3541701678657752268799,4722366482869645213695,4722348450876802072575,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4722366482869645213695,4722366482869645213695,4132070671411159498743,4722366482869645213695,4722366482869645213695,2360894439312624451583,4722348450876802072575,4129760290717726408703,4722366412432147939327,4722366482869645213695,4722366482869645213695,2360894439312624451583,3541701678657752268799,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722348450876802072575,4722366482869645213695,3541701678657752268799,4722366482869645213695,2360894439312624451583,4722366482869645213695,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4129760289617946345463,3541701678657752268799,2360894439312624451583]
def compatible (i j : Nat) : Bool := (links[i]!).testBit j
def available : Nat → List Nat
  | 15 => [18,19,23,24,28,30,34,35,36,37,41,42,44,48,51,53,57,59,60,62,65,66,67,68]
  | 240 => [14,15,20,21,22,26,27,32,33,37,38,39,40,47,51,53,55,59,60,62,63,64,70,71]
  | 1808 => [4,6,7,8,9,10,11,13,31,32,33,35,38,39,40,42,46,47,50,53,54,55,57,61,62,63,64,66,67,68]
  | 6432 => [1,2,3,8,9,11,12,13,20,21,22,24,25,26,27,30,46,47,48,52,54,55,58,60,62,63,64,65,67,68]
  | 10305 => [1,2,6,7,13,15,16,17,19,21,22,23,26,27,30,39,41,43,44,45,55,56,57,59,60,64,65,66,68,70]
  | 17026 => [2,4,6,7,9,14,16,17,18,25,27,29,32,33,34,37,38,41,42,45,47,48,49,51,53,63,65,66,67,71]
  | 41988 => [1,3,4,5,7,8,11,13,14,15,18,19,20,22,23,24,33,34,35,36,38,39,41,42,43,56,57,58,59,61]
  | 53256 => [0,1,2,4,6,8,9,11,14,15,18,19,20,21,23,24,26,28,29,30,31,32,34,35,37,48,49,50,51,52]
  | _ => []
def generated (s : Nat) : List Nat := PlaneBitEnum.enumerate (available s) coord compatible 6 (65535 ^^^ s) []
def table : Nat → List Nat
  | 15 => [37039859603148374016,37046610604543180800,37046610672205955072,37478956133622218752,38048665884254273536,38055416885649080320,41505178632881438720,41505178701340868608,41505191792660971520,74363722989958070272,74372444264666759168,74940183741188276224,74940196900967809024,74942151832658509824,74948905015896965120,78398664582082330624,78398664649745104896,78398679923705511936,147718366982354501632,147720321846382428160,147720337188005609472,148150712443770765312,148159420559496577024,148729128127488327680,148735881310726782976,152185640876115492864,152185640944574922752,152185656217738674176,295292319572030652416,295294274503721353216,295724651873667383296,295724651942126813184,295733373148376072192,296303082899008126976,296309833900402933760,299759593465791643648,299759593534251073536,299759608807414824960]
  | 240 => [9261653320886386688,9268408170571661312,9799974213843419136,9808839992779210752,9808839997072080896,10378545895330283520,10378545899623153664,10385300745015558144,10385300749308428288,13835059292236972032,18485025082863255552,18491780207426420736,19023345975820288000,19023346800452960256,19032212029697949696,19601917657307152384,19601917661600022528,19601918486232694784,19608672781870317568,19608672786163187712,23058431329091731456,1180627790664235515904,1180627790939113406464,1180629901597778903040,1180636656722342068224,1181168222486443065344,1181744683238679412736,1181744683513557303296,1185203307015145816064,1185203307290023706624,1185203307844007378944,2361221522306604466176,2361221522581546336256,2361228277431167631360,2361228277431231610880,2361759843199561498624,2361759844024194170880,2362336303951797846016,2362336304226675736576,2362336304776430518272,2365794927728264249344,2365794928003142139904,2365794928552832942080,2365794928552896921600]
  | 1808 => [9259475635024167040,9260531133974577280,9268408067488219520,9367558727546176512,9367561996016295936,9367628546534539776,9367629096290353408,9368613678888256512,9368613683183223296,9368614226496586752,9368614232939036928,9376494426332865024,9376494428480348416,11529289812859166784,11530341495731126912,11530341495731127360,11530342045486940544,11538222245323219264,13835058639397716608,13835058639397717056,13835059189153530240,13835062455476166720,18464903642113638464,18465888774467354752,18465888778762321984,18473765705833513600,18473765705833514048,18482918040623120400,18483903177271803920,18491780104342995984,18591000308511408640,18591004401615243264,18591985440865125376,18591985445160092160,18599866465335118848,18599866469630085632,20752732218458114112,20753713257707995776,20753713257707996224,20753714082341717008,20761594282177989248,20761594282177989696,20761594282177995280,23058430401374585472,23058430401374585920,23058431226008306704,23058434494478420096,23058434494478426128,23058434498773387328,73805062195963233280,73805065464433352704,73805132014951596544,73805132564707410176,73806117147305313280,73806117151600280064,73806117701356093696,73813997896897405184,73823075769838994432,73823079867237795840,73823146138583171328,73823150229539522560,73824131268789404672,73824131275231854848,73832012293259398144,73832012299701848320,76092889947673993728,76092890772307708928,76092960591296072192,76092961141051885824,78398662590290993664,78398662592438477056,78398662867316378624,78398662871611345408,78398663414924708864,78398663421367159040,147592038490801438848,147592108309789802560,147593093442143518848,147593093446438486080,147610052064677200000,147610122708299284496,147611107563627610240,147611107844947968016,147618988588097603712,147618988588097609744,147718138425669328896,147718139254598010880,147718209069291407360,147718209616899737600,149879866242512199744,149879867067145914496,149879867067145920528,149879936886134278208,152185638885129199680,152185639162154584192,152185639162154590224,152185639166449551424,152185639709762914432,152185639709762920464,295165994348947964032,295165994353242931264,295174926781412016512,295174926785706983744,295184008751752413200,295184079114054139920,295192941177774015504,295192941184216465680,295292091015345734656,295292091019640701440,295292161381942428160,295292161384089911552,297453818832188605056,297453818832188605504,297453819656822326288,297453889200932782400,297453889475810689552,297453890025566503184,299759591474805604992,299759591474805605440,299759591476953088384,299759591481248055616,299759591751830995984,299759591756125962768,299759592299439326224,299759592305881776400]
  | 6432 => [9259471203708436488,9259541572452614146,9259682308934344704,9259682309928386816,9263904434574852360,9511672782826504200,9511672782828601348,9511743151570681858,9511883888052412416,9511883888054505472,9516106012700971016,9516106012700975108,9516106012768079874,10376363910222581768,10376363910222585860,10376434278966759426,10376575016440439040,10376575016442532096,10380797141088997640,10380797141089001732,10380797141089001986,13835058055366053896,13835058055366057988,13835058055433162754,13835058056358002952,13835058056360100100,13835058056360100354,18464899210797907972,18465039947346743296,18465039948273680896,18469262072920146440,18483054345755566080,18483054345856223232,18735115188424409092,18735255924873633792,18735255924875726848,18735255924973244416,18735255924974290944,18739478049522192392,18739478049522196484,18739478049622853636,19599806315821533188,19599947053294166528,19599947053297306112,19604169177943771656,23058430092187275272,23058430092187279364,23058430092287936516,23058430093211730440,36911572914823761920,36911572915750699520,36911643283500830720,36911643284492779776,36916006145623073280,36916006145690177792,36929587313333241856,36929657682010310656,36929657683001213184,36934020544099000576,36934020544199657728,37181788892450263040,37181788892451309568,37181859261127331840,37181859261128378368,38046480020771185152,38046480020774324736,38046550389515358464,38046550389516404992,41505174165882151168,41505174165884244224,41505174165914657280,41505174165917796864,41505174165981761792,41505174165982808320,147592037358005911560,147592037358008008708,147592107726750089218,147592248463231819776,147592248463233912832,147596470587880378376,147596470587880382468,147596470587947487234,147610051756514344968,147610122125258522626,147610262861740253184,147610262861743392768,147614484986356310018,147614484986389858312,147614484986456967170,148726944463028490248,148726944463028494340,148726944463029536776,148726944463031633924,148727014831772667906,148727014831773714434,152185638608139460610,152185638608141553666,152185638608171962376,152185638608171966468,152185638608173008904,152185638608175106052,152185638608239071234,152185638608240117762,295165989946757480452,295166060315434549252,295166201052910322176,295166201052975333632,295170423177556787720,295170423177623896324,295170423177623896578,295184074713910476802,295184215451386249472,295184215451483767040,295188437576032715016,295436205924383981572,295436276293028544514,295436276293061050372,296300897052704899592,296300967421449076996,296300967421449077250,299759591197815865608,299759591197817962756,299759591197817963010,299759591197848371720,299759591197915480324,299759591197915480578]
  | 10305 => [18482775069894901760,18482775070834032640,18518810463983173632,18518819260068266048,18518819261007331456,18518836852122189952,18518836852124287040,18518836852128030720,18590861460945502208,18590861461884633088,18590861461886664704,18590876854106193924,18590894446162214916,19023207026112069760,19023207026114166848,19023213622248603652,19023222419272761476,19023240010393460740,19599667777342275712,19599667777344372800,19599667777348116480,19599674374417940484,19599683170502967428,36929517494337011712,36929517495276142592,36929525740606717952,36929525740673728512,36929534536691744896,36929534537697886336,36929552128818585600,37037603885387612160,37037603886326743040,37037603886328774656,37037612131657318400,37037612131659350016,37037612131724328960,37037620927748186112,37037638519869186048,37469949450554179712,37469949450556276800,37469957695884755072,37469957695886852160,37469966491975688256,38046410201784385664,38046410201786482752,38046410201790226432,38046418448121102464,38046418448123199552,38046427244212035648,73823007290952253440,73823007291958394880,73823022684177956866,73823040276233977858,73859034438768787456,73859034439707918336,73859034439709949952,73859042685038493696,73859042685040525312,73859042685105504256,73859051481129361408,73859069073250361344,74363437597975379972,74363439246234099712,74363445843305955332,74363445843370967042,74363454639394791428,74363472231515824130,74939898349205585924,74939899998470447104,74939906595540303874,74939906595542302724,74939906595542335490,74939915391631138820,74939915391631171586,295183936175470673920,295183936175537684480,295183969160752398338,295219963323289239552,295219980365643972736,295219980365711048768,295219997957764972672,295219997957767069760,295292022566521274368,295292022566523305984,295292022566588284928,295292037959748976644,295292037959749009410,295292055551802998786,295292055551804997636,295292055551805030402,295724366481554669572,295724368130748711040,295724368130750808128,295724383523909402756,295724383523976511554,295724401116030435458,295724401116032532546,296300827233724006404,296300828882985058432,296300828882987155520,296300844276145750148,296300844276145782914,1180627651713521156224,1180627651714527297664,1180627684698802880642,1180735736455377715204,1180735736456316846084,1180735738104577597440,1180735744701647421444,1180735744701714432004,1180735744701714464770,1180735771089859289092,1180735771089859321858,1181168082020544282756,1181168083668805099584,1181168090265874858116,1181168090265941966914,1181168116654086824002,1181744542771774488708,1181744544421041446976,1181744551018111205508,1181744551018111238274,1181744551018111303746]
  | 17026 => [9223515110805602368,9223547975895351360,9223658047317016704,9223658047317082176,9223688700498804864,9223688704793772096,9223937190260899840,9223937190663421952,9223937194958323712,9223937323270537728,9223939402168860672,9223939522293792772,9223970179770482692,9223970188360286720,9225626040523554944,9225626044818522176,9225626173130670720,9225628252029059136,9225628372153925764,9225659038220419712,9232379253423865920,9232379253826322560,9232379253826388032,9232379373548732548,36893629297224581184,36893633420392939584,36893633420392988688,36893664073574776848,36894051376679878656,36894051377082400768,36894051381377302528,36894051509689516544,36894055499747688448,36894055499848237056,36894086290334564864,36895740226942533760,36895740231237500992,36895740359549649536,36895744349607821440,36895744349708484624,36895744353902788672,36895775140194812432,36902495351002628224,36902495351103291408,36902495351505698944,36902495351505813520,36902495355297595456,36902495355800666176,36902495355800715280,36902495484112814720,36902495484112929296,73787117324921274368,73787117444643684356,73787119235678601216,73787119236181671936,73787119368788787712,73787121567812042756,73787152233878536704,73787258049122271232,73787258049524793344,73787258053819695104,73787258182131909120,73787262172190081024,73787262172290629632,73787292962776957440,73789228378656604164,73789228386843886080,73789230302298636800,73789232501321891844,73795983502716698628,73795983503219769348,73795983511306502656,73795983511407051264,147574095663626993728,147574095663627042832,147574128528716742720,147574128528716791824,147574234476970049664,147574234476970115136,147574269253320196224,147574269253320310800,147574269257615163456,147574269257615212560,147574515831821893632,147574515951946825732,147574517742981742592,147574517743082291200,147574550732591874052,147576204681682092096,147576204801806958724,147576206592841875584,147576206592942538768,147576206597136842816,147576239582452121620,147582959806144708672,147582959806245257280,147582959806245306384,147582959926370123908,147582959926370238484,2361183384371368034368,2361183384371871105088,2361183384371871154192,2361183417356683313172,2361183523184811704384,2361183523185214161024,2361183523185214226496,2361183527307879514176,2361183527307980062784,2361183527307980111888,2361183558094171423360,2361183558094171537936,2361185493510051070084,2361185495433693102720,2361185495433793765904,2361185497632716357764,2361185497632817020948,2361192248634111164548,2361192248634211827732,2361192248634614235268,2361192248634614349844]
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
  | 10305 => 1606848382571494744262
  | 17026 => 2628673316889626624724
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

def table4 : Nat := 0x40100008000002004240100008000001008240100008000000808440100002000000a04040100000800008008440080020000000204240080008000800004240080008000400008440080002000400204040080000804000008440020020000001200240020020000000a00440020008000801000240020008000800800440020008000402000440020002000401200040020000804002000440020000800808000440008020000008008240008002004000808040008002000408008010100010000001008210100010000000808410100002000040804010100002000020808010100000800082000410080020000040004210080020000020008210080010000800004210080010000400008410080002000440004010080002000420008010080000800880000410020020000041000210020020000040800410020020000022000210020010000801000210020010000800800410020002000820800010020002000441000010020002000422000010010020000040804010010020000020808010010010000800804010010010000401008010010000800881000010008020000082000210008002000880800010008002000482000004100010000001200204100010000000a00404100008000041000204100008000040800404100008000022000204100002000020a00004100000800048000404080020000020200204080010000400200404080008000820000204080008000440000404080002000420200004080000804040000404010020000020a00004010010000401200004010008000820800004010008000441000004010008000422000004010000804041000004010000804022000004010000800828000004008020000048000204008010000808000204008002004040800004008002000448000002100010000000a04002100008000040804002100008000020808002100000800081200002100000800048004002100000800028008002080010000400204002080008000440004002080008000420008002080000804040004002080000804020008002020020000020a00002020010000401200002020008000820800002020008000441000002020008000422000002020000804041000002020000804022000002020000800828000002008020000080a000020080100040008080020080100004080080020080080008808000020080080004820000020080008040820000020080008008880000011000100000080084011000080000820004011000020000812000011000020000480040011000020000280080010800200000802004010800100040000084010800080008800004010800020040400040010800020040200080010200200000480004010200100008080004010200020040410000010200020040220000010200020008280000010100200000812000010100200000480040010100200000280080010100100040010080010100100008080040010100080008810000010080020040820000010080020008880000
def codes4 : List Nat := unpack 40 527 0x203c5d7a0a173c5d7a0025375d7a081d375d7a0a1d355d7a071e325d7a0b1d375b7a0a1b3c5a7a0524325a7a0425315a7a04173e587a00263b587a0d173b587a072631557a071b3d547a111b37547a10173c537a101d35537a111c35537a002041507a0a1741507a00243d507a00253d4e7a081d3d4e7a111e324e7a0c1c3e4d7a1025314d7a0520414b7a05243d4b7a0c263b4b7a0b183c5c790b1d365c7903183e5879002a365879012a35587906183e55790618415479031d3d5279001f415179011e415179081841517909174151790b183e51790c183e4f79111f314f79061f414b790c2a364b7903253d4a790b273c4a79001f3b6078011e3b607808183b607809173b607800243660780124356078071f315e78071f335c7803183e5978002a365978012a35597800273b57780e173b5778002a37577806183e567803184253780727335278092a344d7803203e4c7808273b4c780e1e3b4c78082a374c780a2a354c780e24354c780320424a780b18395f770b19375f77021f345d770421345a7710173859770f1b365977101935597704173f5777021b3d577710173957770f1b37577705183f567705193d56770c18404e770f1f344e771021344d77041e3f4c770b26394c77101e394c770b28374c771022354c7701233b6076091a3b607601243a607601223c5e760a193c5e760125395e76091d395e760a1d385e760721325e76012a3a59760e1a3b5776022a32577601293c56760e193c56760e1d38567601244051760122424f760a19424f760e233b4c760a2a3a4c760e243a4c76001f396475011e3964750818396475091739647500203864750a1738647500213764750819376475002236647501223564750a19356475021f3164750b183962750b193762750a1b3a6175081c3961750423316175012b3955751218395575121937557504194354751618395475151b375475161937547516183a5375161a365375151c3553750417465275021c435275041a435275161a375275001f464e75011e464e750818464e750917464e750123434e75091a434e75151e324e75091b464d751621324d750421434b75161f394b751620384b751621374b751622364b75041e464a750423434a7516203a4a750b2e374a751623374a75071f3164740c183b62740a1b3c617405243261740425316174012b3b587412183b5874141b365874051848537416183c5374161d365374041d435274071c435274161d37527401244350740c18444e740125434e74091d434e740520484a740425434a7416203c4a741625374a74071f3363730318445973003036597301303559730030375773032d3257730618445673012c3c567313183c5673131d3656730618495473001f495173011e49517308184951730917495173092d335173141f335173092d344f73141f344f730930344d730320444c730830374c730a30354c73061f494b730c183a65720c1a366572021f346472042334617216183a5972161a365972151c35597204174558720417465772021c435772041a435772161a375772051846567205184755720b1847507215203350720c1c454d72041e464c720423434c7216203a4c720b2e374c721623374c72072133637103194459710030385971002f3b5771131a3b577100303957710230315771061944567113193c5671131d3856710619495471031d455371061a495271031d4752710230345271072f33527100214951710819495171002445517114213351711421344f710322444c71082f3b4c7113233b4c7113243a4c710830394c710621494b710624454b710623494a710325474a7100273864700e17386470002936647001293564700e1935647010173863700f1b366370101935637003183f627003193d62700e1b3a61700328326170012c3a5d7013183a5d70002f365d70131a365d70012f355d7016183a5c70161a365c70151c355c700318465b70131c385a700128434f700d19434f70012b3f4f7012183f4f7012193d4f701526314f70102c384b701627384b701629364b700326464a70032e3d4a70102c3a4a7016273a4a70102f354a70002738656f0e1738656f002936656f012935656f0e1935656f012b395e6f1218395e6f1219375e6f0417455c6f0318475b6f0027454e6f0e17454e6f012c404e6f1318404e6f0e1b454d6f0326474a6f042c404a6f06183e646e051841636e111b36636e061841626e061c3e616e0e1b3c616e052a32616e0618445d6e012c3c5d6e13183c5d6e131d365d6e0518485c6e16183c5c6e161d365c6e0618485b6e012b41516e121841516e16183e516e012a43506e012c41506e131841506e0527484a6e0626484a6e05303d4a6e102c3c4a6e16273c4a6e06183e656d012b3b606d12183b606d141b36606d012c3b5f6d13183b5f6d0518495c6d0618495b6d012c424e6d1318424e6d042c3e4c6d0d2c3b4c6d0e2b3b4c6d12273b4c6d13263b4c6d122a374c6d0527494a6d0626494a6d042c424a6d00273c656c0e173c656c0e1d35656c041742636c072633636c072733626c041744606c141c35606c0030375f6c032d325f6c121d375e6c052d325e6c072b325e6c002649516c0d1749516c0d2d33516c142633516c002749506c0e1749506c0e2d33506c142733506c0d2d344f6c1426344f6c131c424d6c0d30344d6c0527494b6c0626494b6c042c424b6c061840646b061c40616b16183a606b161a36606b151c35606b0318465f6b0518465e6b061c455a6b101745516b161840516b152633516b152733506b1526344f6b0326464c6b032e3d4c6b102c3a4c6b16273a4c6b102f354c6b061a3e656a00293c656a021b42636a071b40636a072833636a022a34626a072933626a021b44606a002e3b606a121a3b606a141b3a606a002f3b5f6a131a3b5f6a0030395f6a0230315f6a121d395e6a072e315e6a051a495c6a072e335c6a061a495b6a031d475b6a0230345b6a072f335b6a002849516a141b40516a142833516a002949506a002a47506a142933506a1428344f6a002f424e6a131a424e6a131d404e6a0529494b6a0628494b6a052a474b6a01293c65690e193c65690e1d38656904194263690419446069012e3b6069141c386069012f3b5f690130395f69041d455c69071c455c6901284951690d1949516901294950690e19495069012a4750690e1d454e69012f424e690429444c69042f3e4c690d2f3b4c690e2e3b4c690d30394c69042f424a69021f4163680f1f3b63680f243663680e233b61680a2a3a61680e243a6168021f485c68092f3b5a680930395a680a30385a680e2d3855681427385568142936556815273b5468152a3754680f30365368022748526802303d52680f30375268092d3f4f68141f3f4f6815203e4f6814213d4f680929484d680e21484d68092a464d68092f414d6809303f4d6803224261670624406167151e3b60670b2d38606715243560670721435e670c2d385e670621495a670624455a67152a355967022a435767022c415767032d3f57670f2c3b5767112c3856670c2a454d67021f486066071f465e6615203c5e661525375e660f30365966022748576602303d57660f3037576615273c5666112f36566607274555660f1f495166111f474f661120454f661520424f66
def domain4 : List Nat := codes4.map (value table4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows4_ok : verified table4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans4_ok :
    PlaneTables.plans 10305 = codes4.map (rows table4) := by decide +kernel

def table5 : Nat := 0x800020000020020014800020000020004084800020000008040014800020000002040084800008040008000014800008040002000084800008020008000210800008020002000280800008004020000084800001200000020210800001200000004280800001040008010010800001040008004040800001040002020040800001004020020040800001004020010080800001004008040040800000a00000040014800000820020010010800000820020004040800000820002040040080020002000020014080020002000004084080020000408010010080020000408004040080020000402020040080008200200000014080008020202000040080008020108000010080008020102000080080008006000000084080008004408000040080002200200004004080002020108004000080002020102020000080002006000020004080002004408010000080001200200010010080001200200004040080001200100020010080001200100004080080001006000020040080001006000010080080000a00400010010080000a00400004040080000822000010010080000822000004040040020000408004200040020000402020200040020000220004004040020000202040004040008040202000004040008020202000200040008004408000200040008004220000004040001200200004200040001040108004000040001040102020000040001006000020200040001004220010000040001004120020000040001004108040000040000a00400004200040000842000004004040000822000004200040000820120004000040000820102040000040000806000040004040000804420010000020020002000020210020020002000004280020020000220010010020020000220004040020020000202040040020020000120020010020020000120004080020020000108040010020020000102040080020008200200000210020008040202000040020008040108000010020008040102000080020008006000000280020008004220000040020008004120000080020002200200004200020002040108004000020002040102020000020002006000020200020002004220010000020002004120020000020002004108040000020000a00100040010020000842000010010020000842000004040020000806000040040008020002000040084008020000420020040008020000420010080008020000408040040008008200400000280008008042000000084008008040408000040008008022000000280008008020220000040008008020120000080008002200400020200008002200200040004008002042000020004008002040408010000008002022000020200008002020220010000008002020120020000008002020108040000008001200200040040008001200100040080008001042000020040008001042000010080008000a00400040040008000822000040040
def codes5 : List Nat := unpack 40 512 0x21c395c770a18405a77022235587704194353770026405377042837537705263753770a253551770a18434f770121434d770628394d771122354d77021c434b770a1b3d5c760d1a3a5c76051a425576031b43537600293e537603293553760020425276111f3552760a184350760a1b434e760a29354e76031c434c7606283d4c7609283a4c760520424a760d283a4a76021d395c750d193c5a75031e395a750322335a7513193c55750224395575092633517510203351750928334f750826394e750728394d750f20394d750d28364d75021d434b7508253e4b75101e3e4b7508263d4b7509263c4b7510203c4b75131e3e49750d263c497513203c49750d193c5b74031e395b740322335b74071a405874032933567403293653740719425274111d375274111f365274071a425174092733517408194250740a24375074111e3750740827394e740a29364e7409243f4c740f1f3f4c740f213d4c7408273d4b7409273c4b74111d404a740d243f4a7411223b4a740d273c49740a293b4974041e375e73151840557301313c55730531335573151f355173092a335173001e474f730818474f73092e334f73082a394e731522354e73072e394d730d2e364d730d2f354d731622354d73082a3d4b73092a3c4b73041e4749730d2a3c4973001d406072071840607200223b6072051d376072051f366072081b3d5f72091b3c5f7201303d567201323c56720532335672002d405372052d3753720532365372001d4852720718485272141d375272161c375272141f3652720632335172092b335172001e4850720818485072141e375072081b484e720630394e72082b394e72062f3d4c72092f3a4c7206303d4b72082b3d4b7206323c4b72092b3c4b7208323a4b7209303a4b72051d484a72141d404a72161c404a7214223b4a720d2f3a4a7216223a4a720d2b3c49720d303a4972011e3e617101203c61710520336171041e385e7115183e5771032a33577115203451710b2a33517117203351710b2e334f710120464d71021d454b71171e3e4b710b2a3c4b7117203c4b71011e3f627001213c627005213362700c193b6070051d3860700b1b3c5f700c1a3b5f70141a3b5770161a3a5770032b33577001303f5470031b465370052d385370141d385270161c38527016213452700a2d3451700b2b3351700a18465070141e3850700a2f3450700a1b464e70031c464c700b2f3a4c700b2b3c4b700b303a4b70002040606f00223e606f052037606f032235606f061a405e6f051a47566f051a48556f141a40556f002048526f002147526f061947526f142037526f061a47516f0a3235516f0a2e37506f092e3f4c6f0520484a6f0521474a6f1420404a6f0d2e3f4a6f14223e4a6f0a2435616e111e35616e062833616e121e355f6e0826345f6e151c385c6e0a2c345c6e1521345c6e1721335c6e0a18465a6e141e385a6e0a2f345a6e0a2e36596e0a2f35596e082a38586e151844566e152834566e122e33566e172833566e002646536e0e1945536e002c44536e0e2e38536e0f2a38536e122e36536e172836536e122f35536e0a2345496e151c44496e0a2a41496e0a2435626d111e35626d062833626d001d44606d071844606d002041606d0b2435606d072834606d0f2034606d061a415e6d0827345e6d0a2d345c6d0b2b335c6d0b2e335b6d071a45586d0b3035586d141a41556d113034556d113035546d002d44536d111d454a6d141d444a6d161c444a6d1420414a6d011d43616c0d2435616c0c23375e6c0c25365e6c0e22345e6c171d395c6c0d2c345c6c011f465a6c0d18465a6c0d2f345a6c1622345a6c072e39596c0d2e36596c0d2f35596c162235596c002347576c0e1847576c162535576c012546556c131846556c013141556c172439556c132f34556c012c43546c0e2e39546c0f2a39546c132e36546c132f35546c0725454b6c0923454b6c0e1f454b6c101d454b6c171d434b6c092a414b6c0c2347496c0d2345496c131d45496c0d2a41496c131e35626b151f355d6b092a335d6b0d30345a6b0c32335a6b081b47596b0d3035596b133034556b152934556b172933556b151b43546b133035546b152935546b0725454c6b0923454c6b0e1f454c6b101d454c6b171d434c6b092a414c6b0c23474a6b0d23454a6b131d454a6b0d2a414a6b081b42616a062933616a0c2337606a0c2536606a0e2234606a151c375d6a0631335d6a171e395b6a1522345b6a0c31335b6a1722335b6a081b48596a063039596a082b39596a102b33576a133034566a152934566a172933566a101b46536a172936536a0625464c6a101c464c6a0631414c6a0c23484a6a131c464a6a0c2c424a6a0a1b4361690a293561690c2637606912223560690a2a375d690a31355d690c1a485a69131a4556691021454c690631444c691721434c690c26484a691321454a69012143626806283962681122356268091b445f680b1b435f680b29355f680629385e680c27375e680020485d680021475d680619475d681420375d680b1b485c680b2b395c680d2b385c680c19475b680d19455b680b2e395b680d2e385b6800274757681132355768013244566814293855680927454b680632444b68092b444b680b2b434b680c274749680d274549680d2b44496808263962671520375d670d1a465a670b30395a670d30385a670e1a475767131a4655671230395567133038556715293855670926464c671020464c670731444c67092c444c670b2c434c670d26464a671320464a670d2c444a67021d435f6608253e5f66101e3e5f6608263d5f6609263c5f6610203c5f6608253f5e66101e3f5e6610213c5e66021d485c66151f3f5c660a2c3d5c6615213d5c660a313b5c66031e485a660a2f3d5a6608313e5866022447566615283d56660224485566022f42556611313c5566032c4353660f313e5366102f3e53660826484e660a2c434e661521434e660728484d660f20484d660f21474d661621434d6605204261650d283a6165041f445f650c253e5f650c263d5f65121c405e650c253f5e6512223a5e650520485965052147596514204059650d2e3f596514223e59650b2a40586517204058650c313e586517223e5865032a42576514253e5765112a3d576514263d576504284854650526485465112a4054651426405465132e3f5465121c4751650b2a4251651720425165111f454f65141f444f650b2e424f650c26484e651321454e65041f4460640c253e60640c263d6064021c475d640a2a3d5d64043244536417293e5364121c4752640b2a42526417204252640a254550640c27474d640d27454d640d2b444d640a23406263131e3f626313213c62630d273c61630a293b61630b23406063121d40606312223b6063021d485d63151f3f5d630a2c3d5d6315213d5d630a313b5d630a2d4059630d303f5963022d42576315273d5763152740546313303f546315293f5463122d4053630b23485263121d4852630b2c425263121e4850630a254650630a314150630b30424f630a32414f630d27464d63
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
private theorem result : StarSearch.tree 8 choices [] 0x3d738937fdd17daa5558d669349f4f2a9c6db8baabde9fae24d24ac6ae9a272591a5dc54b8ba95fcb6fba51ab6271369b89c8d24d5d1d75c9938db71c89c892ad34ab692adc8aaaab992b0fcbd5977ecea56fdad2ee4a9af155777f47ad9dbcb7574715edaf554dd49b91caaaaea712a7eefb692b2bea4f5c552bfd5675eaf4b4e24bd915f734d3715cfaf57b2a8b456c55a7935eab5369b8d5adcdeaa5e8d7cb3ddb4937dcb5c8aa9538938adffff695fdf9ec9397eeffdeae9c56b6d34aa6957127ba553fdccd2d644e25fa8d454a4daf924eec9397b894bfaa97eaa72399454ed16972ad656b96549cb64e9ad3d4ae91fa95d136aab2d57455aadb961f12aa5b258936e56e2aab9b26e6ce3aac4df71a8ac733dacb4febdb3f8fd9657158df5ee4a97f44f2eab8e36ae8dabed6e34d59bc4a9cff5ec8da95a72649aeaa552ce54f269b8ea71273cba34936e2aa7a9f492ca355d8e1712aaa5524d24ab8acf9557ed1b4daa9caec4924d24dc4954aecd6e9a69c762bddefe9afb2b56afa7ebd37bcf589abb472a6a351a72b4d6ebd4ace9aeaab2c75a4ab6fb8a2b2a8ad6abda3495b4c4a44ab56a4de6d369389389a4d256b73371b4bdb554de4f46dc91e6bc71ab1f69296b5734b3b1c73371389f6bd6ac79371b4bef54edfd12a746be49a71b5fdada712e9aadab345656d2a9589571b8d66e4e9669a7337f2f93593892ebd59dd1b9646bd3d56f4932cab7ac894a9c52b59f69c766a9c73356369c4938f39bef539d5695a9b4ec73af69ee25dcf2efea793d9b89b8db4d27125eacd56db95a6b49a7b1feafbad7539aa764fef7fc54e69f5656aa6dc5736dc89c4dd70ed67fee512fee9fd722b1ece1fb46bdf559248b2bee9744b2f48 = some 0 := by decide +kernel

theorem impossible : ¬ ∃ (P : Finset (Fin 111)) (K : PlaneGeometry.Cliques),
    PlaneGeometry.Cover P K ∧ PlaneGeometry.Seeded P K := by
  rintro ⟨P,K,c,s⟩
  have h := PlaneFinish.cover_feasible c s
  rw [represented] at h
  obtain ⟨f, available, consistent⟩ := h
  exact StarSearch.sound f consistent 8 choices [] _ _ (fun i _ => available i) result

end
end PlanIndex
end Catalog6
namespace Catalog7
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
  {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256},{264,1056,4100,10305,17026,32784}}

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
def links : List Nat := [4722366482869645212670,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645209567,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645212670,4722366482869645213695,4722366482869645209567,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4685454961629602906111,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4722366482869645213695,4685472993622445916159,3541701678657752268799,4722366482869645213695,4722348450876802072575,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4722366482869645213695,4722366482869645213695,4685472993622445916159,4722366482869645213695,4722366482869645213695,2360894439312624451583,4722348450876802072575,4129760290717726408703,4722366412432147939327,4722366482869645213695,4722366482869645213695,2360894439312624451583,3541701678657752268799,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722348450876802072575,4722366482869645213695,3541701678657752268799,4722366482869645213695,2360894439312624451583,4722366482869645213695,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722366482869645213695,4722366482869645213695,4685472993622445916159,4722366482869645213695,4722366482869645213695,4722366482869645213695,4129760290717726408703,3541701678657752268799,2360894439312624451583]
def compatible (i j : Nat) : Bool := (links[i]!).testBit j
def available : Nat → List Nat
  | 15 => [18,19,23,24,28,30,34,35,36,37,41,42,44,48,51,53,57,59,60,62,65,66,67,68]
  | 240 => [14,15,20,21,22,26,27,32,33,37,38,39,40,47,51,53,55,59,60,62,63,64,70,71]
  | 1808 => [4,6,7,8,9,10,11,13,31,32,33,35,38,39,40,42,46,47,50,53,54,55,57,61,62,63,64,66,67,68]
  | 6432 => [1,2,3,8,9,11,12,13,20,21,22,24,25,26,27,30,46,47,48,52,54,55,58,60,62,63,64,65,67,68]
  | 10305 => [1,2,3,6,7,13,15,16,19,21,22,23,26,27,30,39,41,43,44,45,55,56,57,59,60,64,66,68,69,70]
  | 17026 => [2,3,4,6,7,9,14,16,18,25,27,29,32,33,34,37,38,41,42,45,47,48,49,51,53,63,66,67,69,71]
  | 41988 => [1,3,4,5,7,8,11,13,14,15,18,19,20,22,23,24,33,34,35,36,38,39,41,42,43,56,57,58,59,61]
  | 53256 => [0,1,2,4,6,8,9,11,14,15,18,19,20,21,23,24,26,28,29,30,31,32,34,35,37,48,49,50,51,52]
  | _ => []
def generated (s : Nat) : List Nat := PlaneBitEnum.enumerate (available s) coord compatible 6 (65535 ^^^ s) []
def table : Nat → List Nat
  | 15 => [37039859603148374016,37046610604543180800,37046610672205955072,38048665884254273536,38055416885649080320,41505178701340868608,74363722989958070272,74372444264666759168,74940183741188276224,74940196900967809024,74942151832658509824,74948905015896965120,78398664582082330624,78398664649745104896,78398679923705511936,147718366982354501632,147720321846382428160,147720337188005609472,148150712443770765312,148159420559496577024,148729128127488327680,148735881310726782976,152185640876115492864,152185640944574922752,152185656217738674176,295292319572030652416,295294274503721353216,295724651873667383296,295724651942126813184,295733373148376072192,296303082899008126976,296309833900402933760,299759593465791643648,299759593534251073536,299759608807414824960]
  | 240 => [9261653320886386688,9268408170571661312,9799974213843419136,9808839992779210752,9808839997072080896,10378545895330283520,10378545899623153664,10385300745015558144,10385300749308428288,13835059292236972032,18485025082863255552,18491780207426420736,19023345975820288000,19023346800452960256,19032212029697949696,19601917657307152384,19601917661600022528,19601918486232694784,19608672781870317568,19608672786163187712,23058431329091731456,1180627790664235515904,1180627790939113406464,1180629901597778903040,1180636656722342068224,1181168222486443065344,1181744683238679412736,1181744683513557303296,1185203307015145816064,1185203307290023706624,1185203307844007378944,2361221522306604466176,2361221522581546336256,2361228277431167631360,2361228277431231610880,2361759843199561498624,2361759844024194170880,2362336303951797846016,2362336304226675736576,2362336304776430518272,2365794927728264249344,2365794928003142139904,2365794928552832942080,2365794928552896921600]
  | 1808 => [9259475635024167040,9260531133974577280,9268408067488219520,9367558727546176512,9367561996016295936,9367628546534539776,9367629096290353408,9368613678888256512,9368613683183223296,9368614226496586752,9368614232939036928,9376494426332865024,9376494428480348416,11529289812859166784,11530341495731126912,11530341495731127360,11530342045486940544,11538222245323219264,13835058639397716608,13835058639397717056,13835059189153530240,13835062455476166720,18464903642113638464,18465888774467354752,18465888778762321984,18473765705833513600,18473765705833514048,18482918040623120400,18483903177271803920,18491780104342995984,18591000308511408640,18591004401615243264,18591985440865125376,18591985445160092160,18599866465335118848,18599866469630085632,20752732218458114112,20753713257707995776,20753713257707996224,20753714082341717008,20761594282177989248,20761594282177989696,20761594282177995280,23058430401374585472,23058430401374585920,23058431226008306704,23058434494478420096,23058434494478426128,23058434498773387328,73805062195963233280,73805065464433352704,73805132014951596544,73805132564707410176,73806117147305313280,73806117151600280064,73806117701356093696,73813997896897405184,73823075769838994432,73823079867237795840,73823146138583171328,73823150229539522560,73824131268789404672,73824131275231854848,73832012293259398144,73832012299701848320,76092889947673993728,76092890772307708928,76092960591296072192,76092961141051885824,78398662590290993664,78398662592438477056,78398662867316378624,78398662871611345408,78398663414924708864,78398663421367159040,147592038490801438848,147592108309789802560,147593093442143518848,147593093446438486080,147610052064677200000,147610122708299284496,147611107563627610240,147611107844947968016,147618988588097603712,147618988588097609744,147718138425669328896,147718139254598010880,147718209069291407360,147718209616899737600,149879866242512199744,149879867067145914496,149879867067145920528,149879936886134278208,152185638885129199680,152185639162154584192,152185639162154590224,152185639166449551424,152185639709762914432,152185639709762920464,295165994348947964032,295165994353242931264,295174926781412016512,295174926785706983744,295184008751752413200,295184079114054139920,295192941177774015504,295192941184216465680,295292091015345734656,295292091019640701440,295292161381942428160,295292161384089911552,297453818832188605056,297453818832188605504,297453819656822326288,297453889200932782400,297453889475810689552,297453890025566503184,299759591474805604992,299759591474805605440,299759591476953088384,299759591481248055616,299759591751830995984,299759591756125962768,299759592299439326224,299759592305881776400]
  | 6432 => [9259471203708436488,9259541572452614146,9259682308934344704,9259682309928386816,9263904434574852360,9511672782826504200,9511672782828601348,9511743151570681858,9511883888052412416,9511883888054505472,9516106012700971016,9516106012700975108,9516106012768079874,10376363910222581768,10376363910222585860,10376434278966759426,10376575016440439040,10376575016442532096,10380797141088997640,10380797141089001732,10380797141089001986,13835058055366053896,13835058055366057988,13835058055433162754,13835058056358002952,13835058056360100100,13835058056360100354,18464899210797907972,18465039947346743296,18465039948273680896,18469262072920146440,18483054345755566080,18483054345856223232,18735115188424409092,18735255924873633792,18735255924875726848,18735255924973244416,18735255924974290944,18739478049522192392,18739478049522196484,18739478049622853636,19599806315821533188,19599947053294166528,19599947053297306112,19604169177943771656,23058430092187275272,23058430092187279364,23058430092287936516,23058430093211730440,36911572914823761920,36911572915750699520,36911643283500830720,36911643284492779776,36916006145623073280,36916006145690177792,36929587313333241856,36929657682010310656,36929657683001213184,36934020544099000576,36934020544199657728,37181788892450263040,37181788892451309568,37181859261127331840,37181859261128378368,38046480020771185152,38046480020774324736,38046550389515358464,38046550389516404992,41505174165882151168,41505174165884244224,41505174165914657280,41505174165917796864,41505174165981761792,41505174165982808320,147592037358005911560,147592037358008008708,147592107726750089218,147592248463231819776,147592248463233912832,147596470587880378376,147596470587880382468,147596470587947487234,147610051756514344968,147610122125258522626,147610262861740253184,147610262861743392768,147614484986356310018,147614484986389858312,147614484986456967170,148726944463028490248,148726944463028494340,148726944463029536776,148726944463031633924,148727014831772667906,148727014831773714434,152185638608139460610,152185638608141553666,152185638608171962376,152185638608171966468,152185638608173008904,152185638608175106052,152185638608239071234,152185638608240117762,295165989946757480452,295166060315434549252,295166201052910322176,295166201052975333632,295170423177556787720,295170423177623896324,295170423177623896578,295184074713910476802,295184215451386249472,295184215451483767040,295188437576032715016,295436205924383981572,295436276293028544514,295436276293061050372,296300897052704899592,296300967421449076996,296300967421449077250,299759591197815865608,299759591197817962756,299759591197817963010,299759591197848371720,299759591197915480324,299759591197915480578]
  | 10305 => [18482775069894901760,18482808055109517320,18518810463983173632,18518819260068266048,18518819261007331456,18518836852122189952,18518836852124287040,18518836852128030720,18590861460945502208,18590861461886664704,18590876854106193924,18590876855045259272,18590894446160117768,18590894446162214916,19023207026112069760,19023207026114166848,19023213622248603652,19023222419272761416,19023222419272761476,19023240010393460740,19599667777342275712,19599667777344372800,19599667777348116480,19599674374417874952,19599683170502967368,19599683170502967428,73823007290952253440,73823007291958394880,73823022684110848008,73823022684177956866,73823022685116989448,73823040276233977858,73859034438768787456,73859034439709949952,73859042685040525312,73859042685105504256,73859051481129361408,73859069073250361344,74363437597973282824,74363437597975379972,74363439246234099712,74363445843303858184,74363445843305955332,74363445843370967042,74363454639394791428,74363472231515824130,74939898349203488776,74939898349205585924,74939899998470447104,74939906595540205576,74939906595542302724,74939906595542335490,74939915391631138820,74939915391631171586,295183936175537684480,295183969160752300040,295219963323289239552,295219980365643972736,295219980365711048768,295219997957764972672,295219997957767069760,295292022566523305984,295292022566588284928,295292037959681900552,295292037959748976644,295292037959749009410,295292055551802900488,295292055551804997636,295292055551805030402,295724366481554669572,295724368130748711040,295724368130750808128,295724383523909402696,295724383523909402756,295724383523976511554,295724401116030435458,295724401116032532546,296300827233723940872,296300828882985058432,296300828882987155520,296300844276145750088,296300844276145750148,296300844276145782914,590331839706562560008,590331841354823376896,590331847951893135368,590331847951960244226,590331856748984402050,590367868503575232640,590367868503577329728,590367876748905808000,590367876748907905088,590367885544996741184,590439926097613160456,590439926097615257604,590439927745873977344,590439934342943735816,590439934342945832964,590439934343010844674,590439943139034669060,591448732413076709380,591448740659407618178,591448740659409715266,591448749455498551362,1180627651713521156224,1180627651714527297664,1180627684698802880642,1180735736455377715204,1180735736456316780552,1180735738104577597440,1180735744701647355912,1180735744701714432004,1180735744701714464770,1180735771089859289092,1180735771089859321858,1181168082020544282696,1181168082020544282756,1181168083668805099584,1181168090265874858056,1181168090265874858116,1181168090265941966914,1181168116654086824002,1181744542771774488648,1181744542771774488708,1181744544421041446976,1181744551018111205448,1181744551018111205508,1181744551018111238274]
  | 17026 => [9223515110805602368,9223547975895351360,9223658047317016704,9223688700498804864,9223688704793772096,9223937190260899840,9223937194958323712,9223939402168860672,9223939522293727240,9223970175475515400,9223970179770482692,9225626040523554944,9225626044818522176,9225626173130670720,9225628252029059136,9225628372153925704,9225628372153925764,9225659038220419712,9232379253423865920,9232379253826322560,9232379373548732488,9232379373548732548,73787117324921274368,73787117444643684356,73787119235678601216,73787119236181671936,73787119368788787712,73787121567812042756,73787152233878536704,73787258049122271232,73787258053819695104,73787262172290629632,73787292962776957440,73789228374361636872,73789228378656604164,73789228386843886080,73789228506968752648,73789230302298636800,73789232497026924552,73789232501321891844,73795983498421731336,73795983498924802056,73795983502716698628,73795983503219769348,73795983511407051264,73795983631531917832,147574095663626993728,147574095663627042832,147574128528716742720,147574128528716791824,147574234476970049664,147574269253320196224,147574269257615163456,147574269257615212560,147574515831821893632,147574515951946760200,147574517743082291200,147574550728296906760,147574550732591874052,147576204681682092096,147576204801806958664,147576204801806958724,147576206592841875584,147576206592942538768,147576206597136842816,147576239578157154328,147576239582452121620,147582959806245257280,147582959806245306384,147582959926370123848,147582959926370123908,147582959926370172952,590295951388788654144,590295953300049100816,590295953432656216592,590295955511453941824,590295955631679471636,590296092113392107648,590296092117687074880,590296092245999223424,590296096236057395328,590296096236158058512,590296096240352362560,590296373588368818184,590296373592663785476,590296373600851067392,590296373720975933960,590296375516305818112,590296377711034105864,590296377715329073156,590304817562792230936,590304817567087198228,590304817575173816960,590304817575274480144,590304817695399346712,2361183384371368034368,2361183384371871105088,2361183384371871154192,2361183417356683313172,2361183523184811704384,2361183523185214161024,2361183527307980062784,2361183527307980111888,2361183558094171423360,2361185493510051070024,2361185493510051070084,2361185495433693102720,2361185495433793765904,2361185497632716357704,2361185497632716357764,2361185497632817020948,2361185528419008381464,2361192248634111164488,2361192248634111164548,2361192248634211827732,2361192248634614235208,2361192248634614235268,2361192248634614284312]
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
  | 10305 => 2160250704782781161678
  | 17026 => 3182075639100913042140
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
def table0 : Nat := 0x104000100410040000104000022000840000104000021010040000101020000400840000101008040400800000100820000411000000100801042000800000100801041010000000100208022001000000100201102000040000084000100410080000084000022000880000084000021010080000081020000400880000081008020800800000080820000440800000080801100810000000080208100440000000080208021040000000080201102000080000044000100440040000044000022001080000044000021040040000041020000401080000041008020801000000041001100800040000041001041000080000040820000441000000040801041040000000024000042000880000021020000800840000021008040800800000020220002001080000020220001040040000020208041040000000
def codes0 : List Nat := unpack 40 14 0xff02061422ff000b1221ff03070f20ff000d121fff010d121eff020c121eff0009171dff0509101dff030c0f1dff010a181cff020e141bff040d111bff0406181aff03071619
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

def table4 : Nat := 0x40100008000001008240100008000000808440100008000000804840100002000000a04040100000800008008440100000800008004840080020000000204240080008000800004240080008000400008440080008000400004840080002000400204040080000804000008440080000804000004840020020000001200240020020000000a00440020008000801000240020008000800800440020008000401000840020002000401200040020000804001000840020000800808000440008020000008008240008002004000808040008002000408008020100010000000204220100008000040004220100008000020008220100000800080200420020010000400200420020008000820000220020008000440000420020008000420000820020002000420200020020000804040000420020000804020000820010010000400204020010008000440004020010008000420008020010000804040004020010000804020008020008010004000008220008008000880000220008008000480000820008002000480200020008000804080000810100010000001008210100010000000808410100010000000804810100002000040804010100002000020808010100000800081000810080020000040004210080020000020008210080010000800004210080010000400008410080010000400004810080002000440004010080002000420008010080000800880000410020020000041000210020020000040800410020020000020800810020010000801000210020010000800800410020010000401000810020002000820800010020002000441000010010020000040804010010020000020808010010010000800804010010010000401008010010000800881000010008020000080800810008002000880800004100010000001200204100010000000a00404100008000041000204100008000040800404100008000020800804100002000020a00004100000800048000404100000800028000804080020000020200204080010000400200404080008000820000204080008000440000404080008000420000804080002000420200004080000804040000404080000804020000804010020000020a000040100100004012000040100080008208000040100080004410000040100008040410000040100008008280000040080200000480002040080100040008008040080100008080002040080100004080008040080020040408000040080020004480000011000100000080084011000100000080048011000080000810008011000020000812000011000020000480040011000020000280080010800200000802004010800100040000084010800100040000048010800080008800004010800020040400040010800020040200080010200200000480004010200200000280008010200100040010008010200100008080004010200020040410000010200020008280000010100200000812000010100200000480040010100200000280080010100100040010080010100100008080040010100080008810000010080200000880008010080020008880000
def codes4 : List Nat := unpack 40 632 0x263c637f0f2037637f062636637f061e455f7f01273a5f7f0327375f7f0025485e7f01283a5e7f0328375e7f002c3c5d7f131a3a5d7f062c365d7f0c1b455c7f0026435c7f0027425c7f01273e5c7f0827375c7f0c27365c7f0d26365c7f002c42597f012840597f012c3e597f131c3e597f082c37597f0a2837597f0c2c36597f032643547f112043547f032742547f062640547f0a263c547f0c273a547f0d263a547f0a2547537f032843537f062840537f062c3e537f082c3c537f0a283c537f0d283a537f01214a5f7e111f385f7e00244c5d7e071a4a5d7e071d475d7e0026445c7e012841597e002d3f597e0b204c547e0c214a547e032644547e112044547e062641547e08244c537e032844537e062841537e032d3d537e00214b637d0e1f38637d041f455f7d121f385f7d00244b5e7d071d465e7d002d395e7d002c44587d131a41587d131d3d587d13203d577d0d2838577d0a214b547d122044547d052741547d012149627c012739627c041f45607c121f38607c021c4b5e7c012b395e7c021f495d7c101f395d7c0b1f455a7c0127415a7c101c44587c012a41587c101f3f587c0c2245577c0c2a38577c0d2938577c0c2149567c05273f567c0c2739567c0d2639567c0a214b557c122044557c052741557c0a224b537c052a41537c0d2b39537c071b48627b071e47627b0f2437627b071b4a607b021e4c5f7b092b375c7b0b2d365b7b092548567b0b2547567b0f2442567b0f253f567b11253d567b0b283c567b09254a557b0f2541557b092d3a557b0b234c547b112344547b0b2b3c547b021b4b637a071b49627a131b39627a042d36617a131b415a7a022843577a072a3e577a13223e577a10253d577a13233d577a092549567a042843567a0e2443567a12253d567a092c3b567a122344547a042b43547a141e386179042e3661790021516079191b386079042f3660791921366079021c4e5e790031395e790022515d79021a515d790032395d791922365d790a1b4d5a790b2f365a79171a40587900323f5879082151557909205155790a214e55791421405579042f3e557919213e557908225153790a224e5379142240537919223e537919233d53790832395379041a426478051b3f6478051e3d6478091c3b64780b1a3b64780c1b39647801214e6378051b4d637814213763780121515f78042f375f781921375f7801244e5e78071c4e5e78161c3b5e780130395e781424375e78071a515d78161c43587801343d58780c21515478042e435478042f42547819214254780b2f3b54780d244e5378142443537805343d537819253d53780d30395378002142677701213e67770c1b386777082137677709203767770c21366777071d4f5d7700353c5d77161d3c5d77161f3a5d770635365d770035425977161d425977013041597701353e597708353759770c3536597703304453770630415377152541537706353e537708353c5377051b416476041f3e6476091d3b64760025525e76071d4e5e7600353b5e76161d3b5e760535365e7600344458760035435876161d435876161f4058760d353658761620435776072f3e57760d3038577601214065750d1e3865750a213765750121516275042f37627519213762750123525e75171d3b5e75021f515d75171d43587501324158750133405875171f4058750a333758750d234d5775022e4357751720435775022f4257750c323857750d313857750c21515675042e435675042f42567519214256750b2f3b56750d235253751923445375053241537505334053750a333b53750022426774021a42677401223e677401233d677408223767740c22366774002442667400253f667401243e6674071c3e667408243766740c24366674071a50627401244f6274071c4f6274161c3c62741524376274071d4f607400353c6074161d3c6074161f3a60740635366074021f505f74171d3c5f7401333a5f74171f3a5f740333375f740031445c740033425c7401333e5c74171f3e5c740833375c740c33365c740035425b74161d425b740130415b7401353e5b740835375b740c35365b740c244f5674152442567406303f567415253f567418253d567403304455740630415574152541557406353e557408353c557403314454741823445474033342547406314154740c333a54740024436573071a4065730d24366573021f4e637300333b63730533366373071a5162730025526173071d4e617300353b6173161d3b61730535366173021f515f730034445a730035435a73161d435a73161f405a730d35365a730d244e5673142443567305343d567319253d56730d303956730d235254731923445473053241547305334054730a333b54730026515b72141e455b72122e365b721926365b720027505a72151e455a72181b455a72112f365a721827365a720029515972101c4e597200314959721929365972002a505872101a505872101c4f58720032485872182a3658720f2051557212204f557203274e55720e2f3a557214273a5572032a4e5372152349537219234753720332465372142a3a537200263966710e1c38667100214865710f1c386571111a3865710026525b710e1d4d5b710f1d4d5a710029525971171d465971171a4a58710033485871171d475871022e475771172047577115293857711421485671042e47567118214656710f2e39567115263956710f2052557114214a557114224a53710333465371152b395371051b486470051e476470061e4664700e1c3c64700f1c3b6470111a3b647001274e5c700e2f375c701427375c700128515970012c4e5970131c4e597001304959700134465970142c3759701928375970131a505870012c4f5870131c4f58700134475870152c37587006265154700527505470122e3c547019263c5470112f3b547018273b54700628515370052c4f5370062c4e537006304953701525495370053447537019254753700634465370142c3c537019283c5370152c3b5370012146676f0e1f4d5c6f012852596f161c4b596f013546596f161c4c586f161f48586f013547586f06284d576f072e47576f062652546f042e4c546f18214b546f062852536f14244c536f15244b536f053547536f063546536f152d39536f051b45676e00273b676e052736676e031b4b646e051b4a646e0e1d3c646e0f1d3b646e0e1f3a646e002d51596e131d4e596e00344b596e192d36596e131d4f586e00344c586e13204f576e063045576e152545576e051e45666d122037666d061e45656d01273a656d032737656d012b51596d192b37596d101f50586d01324a586d063145576d102e3c576d062651566d052750566d122e3c566d19263c566d112f3b566d18273b566d062b51536d19234c536d03324b536d05324a536d192b3c536d002a3b676c101a3b676c052a36676c002549666c002c3b666c052c36666c002c3c656c131a3a656c062c36656c101f4e5c6c00324b5c6c002d515b6c131d4e5b6c00344b5b6c192d365b6c131d4f5a6c00344c5a6c062851566c052c4f566c062c4e566c063049566c152549566c053447566c192547566c063446566c142c3c566c19283c566c152c3b566c062b51546c19234c546c03324b546c05324a546c192b3c546c0e2237676b071e46666b042837666b0e2437666b071b48656b071e47656b0f2437656b171b4b5c6b0e33375c6b161e4b5b6b0e35375b6b161e4c5a6b0f35375a6b07294f576b073147576b172547576b16293c576b17283c576b0f2552556b042d4f556b04304c556b0e353c556b0f353b556b04314c546b11333b546b092348646a0b2347646a0f233f646a11223e646a11233d646a09293a646a02264f636a0f234d636a0f3138636a16263a616a113038616a16273a606a0f3438606a0227505f6a1021505f6a17273a5f6a1132385f6a0228505e6a0230485e6a1623485e6a16293a5e6a17283a5e6a022c4f5d6a10244f5d6a0234475d6a162a3a5d6a0931455c6a17273e5c6a0b30455b6a1626405b6a162940596a172840596a10303f596a172c3e596a0c224567690c2a3867690d293867690c2445666913203f66690c2c3866690c224a646903294464690629416469062b3f6469062b4d6369022e4c636917204c6369062c4d6269072f486269032d4d6169072e4a6169182d386169072f4a606906354560690d2b4d5c690c33455c69102e445c690a2d4d5b690c35455b69132e415b690226436768022742676810214267680b2545666807264066680b234c646811234464680b2b3c646807275062681321506268022d505e68072b505e6807314a5e6817254a5e68172d3a5e6802344c5d6807324a5d6810353c5d6813333a5d6810354259681331415968172d405968
def domain4 : List Nat := codes4.map (value table4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows4_ok : verified table4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans4_ok :
    PlaneTables.plans 10305 = codes4.map (rows table4) := by decide +kernel

def table5 : Nat := 0x800020000020010018800020000020004084800020000020004048800020000008040014800020000002040084800020000002040048800008200000000218800008040008000014800008040002000084800008040002000048800008020008000210800008020002000280800008004020000084800008004020000048800001200000004280800001040008010010800001040008004040800001004020010080800001004008040040800000a00000040014800000820020010010800000820020004040800000820002040040200020002000000218200020000408000210200020000402000280200020000220000014200020000120000018200002040202000004200002040102000008200002020202000200200002006000000208200002004408000200200002004220000004200002004120000008200001040202000040200001040108000010200001040102000080200001006000000280200001004220000040200001004120000080200000842000000014200000840402000040200000822000000210200000820120000010200000804420000040080020002000010018080020002000004084080020002000004048080020000408010010080020000408004040080008200200000014080008200100000018080008020202000040080008020108000010080008020102000080080008006000000084080008006000000048080008004408000040080002200200004004080002200100004008080002020108004000080002006000010008080002004408010000080001200200010010080001200200004040080001200100004080080001006000010080080000a00400010010080000a00400004040080000822000010010080000822000004040040020002000004208040020000408004200040020000220004004040020000202040004040020000120004008040020000102040008040008040202000004040008040102000008040008020202000200040008006000000208040008004408000200040008004220000004040008004120000008040001200200004200040001040108004000040001004220010000040001004108040000040000a00400004200040000842000004004040000822000004200040000820120004000040000820102040000040000806000040004040000804420010000008020002000040084008020002000040048008020000420010080008020000408040040008008200400000280008008042000000084008008042000000048008008040408000040008008022000000280008008020220000040008008020120000080008002200200040004008002200100040008008002042000010008008002040408010000008002020220010000008002020108040000008001200200040040008001200100040080008001042000010080008000a00400040040008000822000040040
def codes5 : List Nat := unpack 40 490 0x31a3b597500233359750d1d30597503232e5975111d2e5975011f3d5775031b3b57750e17335775101d305775031b405575041b3e55751018345575002733557503272e5575051c3d527511173852750a1a3b507500233a50750a232e50750e183a4f750127384f750527304f7505203d4b750d1d3a4b75002335587404232f58740f1d3157740e1835567400263555740f1835557404262f5574052431527409232f527401253751740524354b740426364a740d1d31597303232f5973111d2f5973101d3157730218425573101835557303272f55730a232f50730718424f730527314f730325364c730327364a730d163458720c1c3258720d1e305872111e2e58720f163357720221305772021c40537202253053720d163952720b1c3752721119375272061c3c50720c1c37507206243050720626304f72081c3e4e72081c404d720825304d720d1e394b720b20374b720624334b7208203e4872022539487208253348720e193556710c1f3156710f193555710e1a3553710e202f5371061c3c51710c1c3751710624305171071a414e71081c3f4e710e1e394a710721344a7107203c497108203b49710e203749710f203649710724344971082334497108203f487102194255700b1b3555701019355570021c3f54700d1f315470111f2f5470061c3d51700d163a51700719424f70071a424d70111e384c700b20364c700623334c700722334a7007203d497002233a49701020364970121932596f131d2e596f021843546f051646526f131738526f151638526f151936526f061743506f002b36506f0718464e6f072a2e4d6f051e464b6f061d464b6f151e384b6f052b324b6f022a38486f001e395c6e0419375c6e091e2e5c6e031645576e141633576e012932576e131834566e0628304f6e011e385e6d0416385e6d0419365e6d0516345e6d051e305e6d061d305e6d001e395d6d0419375d6d091e2e5d6d0020365a6d041a365a6d041944566d121935566d041947556d002935556d141935556d04292f556d002044536d041a44536d002c35536d121a35536d042c2f536d12202f536d051c474e6d091a444e6d052d314e6d092c2f4e6d091e434a6d121e394a6d0429364a6d042c37496d122037496d042d36496d142036496d052047486d052d35486d0617335d6c0a19325d6c031a365b6c051c325b6c151935556c032b2f556c031a44546c032c2f546c0a19444f6c052b314f6c0a1a444d6c0a2c2f4d6c131d3a4a6c032b364a6c152036496c0a2c32496c031645596b141633596b012932596b011e46586b041646586b131734586b151634586b012b32586b151e30586b022830546b022a30536b091646526b131739526b151639526b0a1645506b14163a506b012b37506b082a304d6b091e464b6b151e394b6b032b374b6b092b324b6b0a29324b6b02283a486b022a39486b082a33486b011f375b6a081d305b6a041b365a6a0717345a6a011f47546a141f31546a041b44536a121b35536a0a1645516a14163a516a012b37516a091b444e6a091e434c6a121e394c6a0429364c6a0a1f47486a0718345e690818345d690020445869041a445869002c355869121a355869042c2f586912202f5869011f475769141f315769051c475269091a445269052d315269092c2f52690520474b69052d354b690728344a6902183a5d68051b355c680a1f2f5c68031a445968032c2f5968031b445768151f3157680a1a4450680a2c2f5068072a334a6807183c5b6708183b5b670e18375b670026365b670f18365b670717405a670027365a67002144596714163f596712212f596700224458670c1744586712222f58670e1847546700264454670f184454670e282f546712262f546700274453670e2a2f536712272f536706283b4c670c28364c670522474b67072a3c4967082a3b49670e2a37496712273749670f2a36496714273649670527474867082a3f48670a193c5c6600213a5c660022395c660c17395c6609222e5c660a212e5c66012146576601293d57661521305766012b3e56660b2a3056661118455466012d3e5466141c3e54660d2830546611282e54660125465366151c4053660d2a3053661525305366112a2e536609254648660a2d3e48660d283a48660d2a39486615253948660a163e5e650617415c6509222f5c650a212f5c651118375b6513174157651516415765152131576513184256650b2a31566511184754650d2831546511282f54650d2a3153651525315365112a2f5365112a3749650e183a5e640127385e640527305e64091b405d6400263a5d640f183a5d640027395d6409272e5d640a262e5d64002c415964121a415964012d3f5964141c3f5964002c425864121a425864121b4157640925434c64092c404c641225394c64052d424b640a2d3f4b640927434a640a26434a640e283a4a6412263a4a640e2a394a641227394a640819425c63061b415c63081c3e5b630b1c4759631119475963131a4159630b2d3159630d2931596311292f5963131a4258630d2b315863112b2f5863131b41576310293157631325394c6313263a4a631327394a63061f3c5c620f1e385c620c1f375c620d1e4358620c2c3258620221435762131f3c576202293b57620e29325762131f40566202294055620225435362022c40536213243852620b2c3752620b2d3652620d2936526206234550620624435062062c3c5062062d3b50620c2c3750620c2d3650620626434f620729404f62072d3e4e62082c3e4e620725454d620825434d62072d404d62082c404d620a1f3c5c610f1d3a5c610323455961111d4559610324435961032c3c5961032d3b5961122433596114233359610423465861042c3d586112203d586115203b5861152334586103274356610e2a335661122733566104264655610327455561102834556115263455610f2a33556114273355610923465261092c3d526115233952610a234550610a244350610a2c3c50610a2d3b506112243a506114233a50610927434f610a26434f610e283a4f6112263a4f610e2a394f611227394f610327365e600327375d600927325d600a26325d60081d425c600323475960111d47596003244459601523355860032744566003274755600228425560022a41556010283555601526355560112a3751600a234750600a244450600927444f600a26444f600728424f60072a414f600722335e5f02213a5d5f0222395d5f101e395d5f0822335d5f0223395b5f111f375b5f0724335b5f0823335b5f07203d5a5f02233a5a5f1020365a5f131f42565f022942555f022b41555f102935555f111f47545f022c41545f102044535f022c42535f102c35535f13243a515f112b37515f0729424f5f072b414f5f072d424d5f082c424d5f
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
private theorem result : StarSearch.tree 8 choices [] 0x24bdc9ab92d124ab7b7ef2496f9c5ffcaa496eadfa64e3cab993f9269c6b3c9e4e47246aa6e19227324a2553f959949fd5a371b4daad2ade69ac958d269cba469a8bfadbd9b8ded1d7128e6c955a2a936d24db51a52fae5a6efabeeaab4ad35d7bf34e64adcecc939d7c92abaa5f7d54d75ec7947156e2ba64a369a6d5dd399c5eb6924956beffe57edffffbcab71c71aafb49e4de4bdd169a2adaaad97369e7a66f6cd369392aa53492af25b469ae95adaffdc96534562d2e4b47d56aafd2ddefbafed35b7fb56bad58d26d35d46b34d6eadebd692e974daabfab2da36938d75e35fb6956d25fadeb5fbfd7fd7597995cd671ea9edf3cf39125d2a53c9ac9faa252b7156dcbf46bf6afce2df4adf71355c57f95b8d5b3ff534ab6e2ada5aa713de469a55fed2a5cc9cce45977936db8fa4bf73491f932a97892ab26abf7b5558db992aabadafaba9c4b2f5aeaaf5c692b1f6e2b675d7ad26934a25eb6e5895569ed2f6ee9a6aa5b769cf5c7daebdb3a6ff715ca36e349a7e65bfa5ffb66b6cdc69af635dc6d5492ad5ddcdeb4da6ab8d7497b76a9e4b3ce52df5625b2eb65525526b349c99d5de59baf46db4e75ebcd58926dad12cf349579cdabd365b6dda7a769555b8ded57dda7d7d1acdb6ff6e14bc51a4d56bda9b55573f9148af696f1aa974976b2caa55b4d5ffcadb59b8976db6d38a6fbc6b45646d2aa669fb649566d6a9b71b5fc56d2fb4aad6e4add134d569b4f34e25327235da532aa24ae7a3d5bcdb9d46fcca7ad2b537b671b6e78e2edabac6dacb46ae4aa553cd54e6713e9c6ba4addf3da3ed369b89e5bd6d3c9c55e7138939b2a7e6da69e96e73c795e97b1cd9ed96d08 = some 0 := by decide +kernel

theorem impossible : ¬ ∃ (P : Finset (Fin 111)) (K : PlaneGeometry.Cliques),
    PlaneGeometry.Cover P K ∧ PlaneGeometry.Seeded P K := by
  rintro ⟨P,K,c,s⟩
  have h := PlaneFinish.cover_feasible c s
  rw [represented] at h
  obtain ⟨f, available, consistent⟩ := h
  exact StarSearch.sound f consistent 8 choices [] _ _ (fun i _ => available i) result

end
end PlanIndex
end Catalog7

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R1.H4
  intro last hl
  rcases Finset.mem_insert.mp hl with hl|hl
  · subst last
    exact Catalog6.PlanIndex.impossible
  · obtain rfl := Finset.mem_singleton.mp hl
    exact Catalog7.PlanIndex.impossible
