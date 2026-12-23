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
namespace Catalog4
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
  {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256},{40,260,5120,10305,17026,32784}}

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
def links : List Nat := [4722366482869645212670,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645209567,4722366482869645213695,4685472959537853955967,4722366482869645213695,4722366482869645213695,4722366482869645212670,4722366482869645213695,4722366482869645209567,4722366482869645213695,4722366482869645213695,4722366482869645213695,4685472889100356747135,4722348450876802072575,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4722366482869645213695,4722366482869645213695,3541701678657752268799,4722366482869645213695,4722348450876802072575,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,2360894439312624451583,4722348450876802072575,4092866802570307239807,4722366412432147939327,4722366482869645213695,4722366482869645213695,2360894439312624451583,3541701678657752268799,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722348450876802072575,4722366482869645213695,3541701678657752268799,4722366482869645213695,2360894439312624451583,4722366482869645213695,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722366482869645213695,4722366482869645213695,4685472959537853955967,4722366482869645213695,4722366482869645213695,4722366482869645213695,4129760290717726408703,3541701678657752268799,2360894439312624451583]
def compatible (i j : Nat) : Bool := (links[i]!).testBit j
def available : Nat → List Nat
  | 15 => [18,19,23,24,28,30,34,35,36,37,41,42,44,48,51,53,57,59,60,62,65,66,67,68]
  | 240 => [14,15,20,21,22,26,27,32,33,37,38,39,40,47,51,53,55,59,60,62,63,64,70,71]
  | 1808 => [4,6,7,8,9,10,11,13,31,32,33,35,38,39,40,42,46,47,50,53,54,55,57,61,62,63,64,66,67,68]
  | 6432 => [1,2,3,8,9,11,12,13,20,21,22,24,25,26,27,30,46,47,48,52,54,55,58,60,62,63,64,65,67,68]
  | 10305 => [1,2,3,6,13,15,17,19,21,22,23,26,27,28,30,39,40,41,43,44,55,56,57,59,60,64,66,68,69,70]
  | 17026 => [2,3,4,6,9,14,17,18,25,27,28,29,32,33,34,37,38,40,41,42,47,48,49,51,53,63,66,67,69,71]
  | 41988 => [1,3,4,5,7,8,11,13,14,15,18,19,20,22,23,24,33,34,35,36,38,39,41,42,43,56,57,58,59,61]
  | 53256 => [0,1,2,4,6,8,9,11,14,15,18,19,20,21,23,24,26,28,29,30,31,32,34,35,37,48,49,50,51,52]
  | _ => []
def generated (s : Nat) : List Nat := PlaneBitEnum.enumerate (available s) coord compatible 6 (65535 ^^^ s) []
def table : Nat → List Nat
  | 15 => [37039859603148374016,37046610604543180800,37046610672205955072,37478956133622218752,38048665884254273536,38055416885649080320,41505178632881438720,41505178701340868608,41505191792660971520,74363722989958070272,74372444264666759168,74940183741188276224,74940196900967809024,74942151832658509824,74948905015896965120,78398664582082330624,78398664649745104896,78398679923705511936,147718366982354501632,147720321846382428160,147720337188005609472,148150712443770765312,148159420559496577024,148729128127488327680,148735881310726782976,152185640876115492864,152185640944574922752,152185656217738674176,295292319572030652416,295294274503721353216,295724651873667383296,295724651942126813184,295733373148376072192,296303082899008126976,296309833900402933760,299759593465791643648,299759593534251073536,299759608807414824960]
  | 240 => [9261653320886386688,9268408170571661312,9799974213843419136,9808839992779210752,9808839997072080896,10378545895330283520,10378545899623153664,10385300745015558144,10385300749308428288,13835059292236972032,18485025082863255552,18491780207426420736,19023345975820288000,19023346800452960256,19032212029697949696,19601917657307152384,19601917661600022528,19601918486232694784,19608672781870317568,19608672786163187712,23058431329091731456,1180627790664235515904,1180627790939113406464,1180629901597778903040,1180636656722342068224,1181168222486443065344,1181744683238679412736,1181744683513557303296,1185203307015145816064,1185203307290023706624,1185203307844007378944,2361221522306604466176,2361221522581546336256,2361228277431167631360,2361228277431231610880,2361759843199561498624,2361759844024194170880,2362336303951797846016,2362336304226675736576,2362336304776430518272,2365794927728264249344,2365794928003142139904,2365794928552832942080,2365794928552896921600]
  | 1808 => [9259475635024167040,9260531133974577280,9268408067488219520,9367558727546176512,9367561996016295936,9367628546534539776,9367629096290353408,9368613678888256512,9368613683183223296,9368614226496586752,9368614232939036928,9376494426332865024,9376494428480348416,11529289812859166784,11530341495731126912,11530341495731127360,11530342045486940544,11538222245323219264,13835058639397716608,13835058639397717056,13835059189153530240,13835062455476166720,18464903642113638464,18465888774467354752,18465888778762321984,18473765705833513600,18473765705833514048,18482918040623120400,18483903177271803920,18491780104342995984,18591000308511408640,18591004401615243264,18591985440865125376,18591985445160092160,18599866465335118848,18599866469630085632,20752732218458114112,20753713257707995776,20753713257707996224,20753714082341717008,20761594282177989248,20761594282177989696,20761594282177995280,23058430401374585472,23058430401374585920,23058431226008306704,23058434494478420096,23058434494478426128,23058434498773387328,73805062195963233280,73805065464433352704,73805132014951596544,73805132564707410176,73806117147305313280,73806117151600280064,73806117701356093696,73813997896897405184,73823075769838994432,73823079867237795840,73823146138583171328,73823150229539522560,73824131268789404672,73824131275231854848,73832012293259398144,73832012299701848320,76092889947673993728,76092890772307708928,76092960591296072192,76092961141051885824,78398662590290993664,78398662592438477056,78398662867316378624,78398662871611345408,78398663414924708864,78398663421367159040,147592038490801438848,147592108309789802560,147593093442143518848,147593093446438486080,147610052064677200000,147610122708299284496,147611107563627610240,147611107844947968016,147618988588097603712,147618988588097609744,147718138425669328896,147718139254598010880,147718209069291407360,147718209616899737600,149879866242512199744,149879867067145914496,149879867067145920528,149879936886134278208,152185638885129199680,152185639162154584192,152185639162154590224,152185639166449551424,152185639709762914432,152185639709762920464,295165994348947964032,295165994353242931264,295174926781412016512,295174926785706983744,295184008751752413200,295184079114054139920,295192941177774015504,295192941184216465680,295292091015345734656,295292091019640701440,295292161381942428160,295292161384089911552,297453818832188605056,297453818832188605504,297453819656822326288,297453889200932782400,297453889475810689552,297453890025566503184,299759591474805604992,299759591474805605440,299759591476953088384,299759591481248055616,299759591751830995984,299759591756125962768,299759592299439326224,299759592305881776400]
  | 6432 => [9259471203708436488,9259541572452614146,9259682308934344704,9259682309928386816,9263904434574852360,9511672782826504200,9511672782828601348,9511743151570681858,9511883888052412416,9511883888054505472,9516106012700971016,9516106012700975108,9516106012768079874,10376363910222581768,10376363910222585860,10376434278966759426,10376575016440439040,10376575016442532096,10380797141088997640,10380797141089001732,10380797141089001986,13835058055366053896,13835058055366057988,13835058055433162754,13835058056358002952,13835058056360100100,13835058056360100354,18464899210797907972,18465039947346743296,18465039948273680896,18469262072920146440,18483054345755566080,18483054345856223232,18735115188424409092,18735255924873633792,18735255924875726848,18735255924973244416,18735255924974290944,18739478049522192392,18739478049522196484,18739478049622853636,19599806315821533188,19599947053294166528,19599947053297306112,19604169177943771656,23058430092187275272,23058430092187279364,23058430092287936516,23058430093211730440,36911572914823761920,36911572915750699520,36911643283500830720,36911643284492779776,36916006145623073280,36916006145690177792,36929587313333241856,36929657682010310656,36929657683001213184,36934020544099000576,36934020544199657728,37181788892450263040,37181788892451309568,37181859261127331840,37181859261128378368,38046480020771185152,38046480020774324736,38046550389515358464,38046550389516404992,41505174165882151168,41505174165884244224,41505174165914657280,41505174165917796864,41505174165981761792,41505174165982808320,147592037358005911560,147592037358008008708,147592107726750089218,147592248463231819776,147592248463233912832,147596470587880378376,147596470587880382468,147596470587947487234,147610051756514344968,147610122125258522626,147610262861740253184,147610262861743392768,147614484986356310018,147614484986389858312,147614484986456967170,148726944463028490248,148726944463028494340,148726944463029536776,148726944463031633924,148727014831772667906,148727014831773714434,152185638608139460610,152185638608141553666,152185638608171962376,152185638608171966468,152185638608173008904,152185638608175106052,152185638608239071234,152185638608240117762,295165989946757480452,295166060315434549252,295166201052910322176,295166201052975333632,295170423177556787720,295170423177623896324,295170423177623896578,295184074713910476802,295184215451386249472,295184215451483767040,295188437576032715016,295436205924383981572,295436276293028544514,295436276293061050372,296300897052704899592,296300967421449076996,296300967421449077250,299759591197815865608,299759591197817962756,299759591197817963010,299759591197848371720,299759591197915480324,299759591197915480578]
  | 10305 => [18482775069894901760,18482775070024925184,18482775070834032640,18482790463183519752,18518802767402237952,18518802767532261376,18518802768341368832,18518810464111165440,18518819260068266048,18590861460945502208,18590861461884633088,18590876854106193924,19023205926606733320,19023207025306771456,19023207026114166848,19023213622248603652,19023213622376529928,19023213622378627076,19023222418467463172,19023222419272761416,19599666677836939272,19599667777344372800,19599674374417940484,19599683170502967368,73823007290952253440,73823007291958394880,73823022684110848008,73823022684177956866,73823022685116989448,73859034438768787456,73859034439707918336,73859034988459589632,73859034989465731072,73859042685038493696,73859042685105504256,74363437597973282824,74363437597975379972,74363438147731193858,74363439246234099712,74363445843303858184,74363445843305955332,74363445843370967042,74363454639394791428,74939898349203488776,74939898349205585924,74939898898961399810,74939899998470447104,74939906595540205576,74939906595540303874,74939906595542302724,74939915391631138820,295183936175470673920,295183936175537684480,295183936175667707904,295183951568826302472,295219963323417231360,295219963872978010112,295219963873045020672,295219963873175044096,295219980365711048768,295292022566521274368,295292022566588284928,295292037959748976644,295724366481554669572,295724366481682595848,295724366481684692996,295724367031243374600,295724367031310483458,295724367031440506882,295724368130750808128,295724383523909402696,295724383523976511554,296300827233724006404,296300827783479721992,296300827783479820290,296300828882987155520,296300844276145750088,590331839706562560008,590331841354823376896,590331847951893135368,590331847951960244226,590331847952090267650,590331856748179103746,590367868502769934336,590367868503577329728,590367869052330713088,590367876748907905088,590367885544996741184,590439926097613160456,590439926097615257604,590439926647371071490,590439927745873977344,590439934342943735816,590439934342945832964,590439934343010844674,590439943139034669060,591448732413076709380,591448732962832523266,591448740659409715266,591448749455498551362,1180627650064455041032,1180627651713721999360,1180627658310791757832,1180627658310791856130,1180735736455377715204,1180735736456316846084,1180735737005066420232,1180735737005133529090,1180735737006072561672,1180735737006072659970,1180735744701647421444,1180735744701714432004,1181168082019738984452,1181168082020544282696,1181168082569494798338,1181168083668805099584,1181168090265874858056,1181168090265941966914,1181744542771774488648,1181744544421041446976,1181744551018111205448,1181744551018111303746]
  | 17026 => [9223513891303325696,9223514977930051584,9223515110805602368,9223654620201746432,9223657914441531392,9223658047317082176,9223936103634173952,9223936104036696064,9223936223759040520,9223937190260899840,9223937190663421952,9223937323270537728,9223939522293792772,9225626044550087168,9225626044818522176,9225628239278374920,9225628243573342212,9225628252029059136,9225628372153925704,9232379240673181704,9232379244968148996,9232379253423865920,9232379253557953024,9232379253826388032,9232379373548732488,73787117444643684356,73787118149051875328,73787118149554946048,73787119235678601216,73787119236181671936,73787119368788787712,73787121567812042756,73787258049122271232,73787258049524793344,73787258182131909120,73787258877950296064,73787258878453366784,73787262172190081024,73787262172290629632,73789228374361636872,73789228378656604164,73789228386843886080,73789228506968752648,73789230302298636800,73789232497026924552,73789232501321891844,73795983498421731336,73795983498924802056,73795983502716698628,73795983503219769348,73795983511306502656,73795983511407051264,73795983631531917832,147574094444124717056,147574095530751442944,147574095663626993728,147574234344094564352,147574234476970115136,147574235173023137792,147574235301603835920,147574515951946825732,147574516656355016704,147574516656455565312,147574516776580431880,147574517742981742592,147574517743082291200,147576204668931407880,147576204673226375172,147576204681682092096,147576204801806958664,147576205506315812880,147576205626440679448,147576206592942538768,147576206597136842816,147582959793494573064,147582959797789540356,147582959806144708672,147582959806245257280,147582959926370123848,147582959926370238484,590295951388520219136,590295951388788654144,590295952213422374928,590295953300049100816,590295953432656216592,590295955511453941824,590295955631679471636,590296092117418639872,590296092117687074880,590296092942320795664,590296096236158058512,590296096240352362560,590296373588368818184,590296373592663785476,590296373600851067392,590296373720975933960,590296375516305818112,590296377711034105864,590296377715329073156,590304817562792230936,590304817567087198228,590304817575274480144,590304817695399346712,2361183382447457566724,2361183384371368034368,2361183384371602670080,2361183384371871105088,2361183386570625925124,2361183523184811704384,2361183523184945791488,2361183523185214226496,2361183524009445425168,2361183524009847947280,2361183527307879514176,2361183527307980062784,2361185493509782635016,2361185493510051070024,2361185494334684790808,2361185495433793765904,2361185497632716357704,2361185497632817020948,2361192248634111164488,2361192248634211827732,2361192248634345800200,2361192248634614235208,2361192248634614349844]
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
  | 10305 => 2160250670698189201486
  | 17026 => 3182075605016321081948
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

def table4 : Nat := 0x40100008000002004240100008000000804840100002000000a04040100000800008004840080008000800004240080008000400004840080002000400204040080001001000200240080000804000004840080000801000200440020008000800800440020008000402000440020001004002000240020001004000800840020001000808000240020001000408000840020000804002000440020000800808000440008008001002000240008008001000800840008002001000a00040008000801008000820100010000000204220100008000040004220100001000080200220100000800080200420020010000400200420020008000820000220020008000440000420020008000420000820020002000420200020020001004040000220020000804040000420020000804020000820010010000400204020010008000440004020010001000480200020010000804040004020010000801020200020008010001000200220008008001040000220008008000880000220008008000480000820008002000480200020008000804080000810100010000000804810100002000040804010100001000082000210100001000080800810100000800082000410080010000800004210080010000400004810080002000440004010080001001040000210080001000880000210080001000480000810080000801040000410080000801020000810080000800880000410020010000800800410020002000820800010020002000422000010010010000800804010010001001040800010010001000880800010010001000482000010010000801022000010008010001000800810008002001040800010008002000880800010008002000482000004100010000000a00404100008000040800404100008000022000204100008000020800804100002000020a000041000010000480002041000008000480004041000008000280008040800100004002004040800080008200002040800080004400004040800080004200008040800020004202000040800010040400002040800008040400004040800008040200008040100080008208000040100080004220000040100010040408000040100010004480000040100008040220000040100008008280000040080100040008008040080100008080002040080100004080008040080020040408000040080020004480000011000100000080048011000080000820004011000020000480040011000010000880008010800100040000048010800100010002004010800080010400004010800080010200008010800080008800004010800020040400040010800020010202000010800010040800008010200100008080004010200020040220000010200020008280000010100100008080040010100080010220000010100010040820000010100010010480000010100010008880000010080100010080008010080020040820000010080020010480000010080020008880000
def codes4 : List Nat := unpack 40 547 0x20405f790419405f7900233a5f790123395f790423355f790c1d355f790523345f79041c415b7903203f5b79051c3f5b790324395b790424365b7903263959790d1a3959790426365979002a3a5879012a3958791218395879042a355879052a345879121f345879091c4155790b1940557901233e557903243d557909243655790b233555790b194253790c183e53790b20404e7905233e4e790b233a4e7905263e4d790d1f3e4d79052a3d4d79121f3d4d79092a3a4d790b263a4d79001e445f78021d445f78011e435f780025375f78061b415b78002a375a78121d335a780d1b3859780a1b4155780b253353780a1f3f527804243c527809243852780b1e444e780b25374e78061a415e770324385e77031e435d77061b405d770c1b375d77061b415c7703213f5a77071a3f5a770f1a375a770321435977071a435977071b4259770329385977101b385977111b3858770b1e4251770b233851770b1e444f770b25374f770b21444d770222445f760719435f7602293a5f760629355f760725345f76022a3a5e761219385e76062a355e761220335e76072a345a761221345a761222335a7606283d52760f203c52760a2839527606263e5176062a3d51760a2a39517612203c50760a2a3a507607253e4e7603203c6075051c3c60750a1a3a60750a1f366075011e495f75022b3a5f751419375f75062b355f75141e355f750320485b75051c485b75062c365b75032e385975013238587505323358750a2c36557505323c4d75011e3e61740b193761740b1e3561740a1b3a60740032375a740b194a5374022d3e53740920485274062c3d52740a2c3952740320485e73051c485e73062c365e730322485a73161d365a7303224a5973071b49597303303959730430365973161b3a58730b1e495173062b3e5173141e3e517305303e4d73072d3e4d730b303a4d73001e4c5d72021d4c5d72022b3b5d72171e345d720819485c72022c3b5c7200214c59721721345972082f335972172233597216183b58720831335872091c485672022b3e5672161a3d54720b2f3354720b1e4b4f72151e3e4f720a2c3b4f720b214b4d7215213e4d7208313c4d7201213e617107183e61710b2135617101224a5f7100303a5f710130395f710430355f710530345f71072d345f710132385e710532335e71161b3a5b7101303e55710b30355571161f3d527104313c5271093138527104323c517109323851710b2e38517105323c507105303e4e71072d3e4e710b303a4e71061a3d6270041c3c62700a1a396270091c386270021f4c5e7006184c5e70061a4b5e70151c385e701719385e701720335e70061b4b5c7008194a5c70022d3b5c7000214c5a701721345a70082f335a701722335a70091c4a56700a1b4956700a1f4c507017203c50700a2d3b4f70011e42636f021f40636f061840636f012338636f0c1837636f052333636f011e46616f031e45616f0e1a37616f131837616f01234a576f022b44576f022d40576f03264a546f0d1a4a546f0e1a4a536f13184a536f022d46536f132d33536f172533536f062b45526f141e45526f151e42526f0e2b38526f152338526f171e444e6f132d374e6f1725374e6f002040636e041940636e00233a636e012339636e042335636e0c1d35636e052334636e081940616e01233b616e0e1d36616e082335616e131d35616e0d1b49546e032e43546e00254c536e0c1b4b536e0e1b49536e141947536e151c43536e171943536e132d34536e172534536e04234b526e0c1d4b526e0e1d49526e0e2b39526e152339526e052e474d6e082e444d6e0d2d3b4d6e012246606d032245606d01273b606d10183b606d082735606d002f41576d003140576d012f3f576d0f2b35576d102c34576d112b34576d003240566d032e3f566d122b34566d00284c536d0f184c536d0f1a4b536d003146536d172834536d121d4b4f6d082e414f6d0d2c3b4f6d111d4c4e6d082f414e6d1722414e6d0831404e6d102c3b4e6d112b3b4e6d002141636c01213f636c07183f636c002837636c0f1837636c111d33636c002a37626c121d33626c012147606c071847606c071b45606c012948576c003041576c01303f576c0d1b48566c161847536c161b45536c161d45526c15213f526c082648516c152a37506c072c474e6c0830414e6c071946606b071c45606b0e2136606b132135606b101948576b022f41576b023140576b161940576b162335576b0d1c48566b023240566b162636546b103233546b122f33546b02284c536b023146536b161946536b161c45536b133133536b121e4b4f6b0e32374f6b07244c4e6b111e4c4e6b1331374e6b072a4b4d6b12214b4d6b0732454d6b022241636a07193f636a0f1937636a0f1e35636a072434636a111e34636a121e34626a071947606a123034546a023147536a161947536a0f1e4b526a0e2248526a121e4b506a0e3237506a012242636900273a63690127396369101839636904273563690527346369101f34636903263962690d1a39626904263662690122466169032245616901273b616910183b616908273561690129495769002f445769012f4357691429355769102d3457690d1b495669032e43566901294c556903294b5569101b4b5569012f4755691529365569172935556904274b5269042f45526914224552691522425269152739526904264c51690826495169042e465169082e42516914263b5169172639516905264c50690d1f4c5069052e46506917263a5069052e474f69082e444f690d2d3b4f6905294c4e69052f474e69082f444e691722444e69102d3b4e6917293a4e69071942636802273a6368101938636806273563680c2135636810203363680d1c38626806263662680719466168071c4561680e21366168132135616810194a5768022f4457680c303557680d1c4a56680e30365568133035556806274b52680c214b52680e21495268062f4552680e2f38526806264c5168062e465168132e38516807254c4e6813303a4e680920466067131f3d606704234b5f670c1d4b5f670e1d495f670e2b395f671523395f6704244c5b670824495b6717203f5b670c2c3b5b6714243b5b67132c395b671724395b6704264c59670826495967042e465967082e42596714263b59671726395967042a4b58670432455867152a39586709244957670c2c3d576714243d576709244c55670b234b55670e2b3e556715233e5567132c3d556717243d5567092a4954670b2649546709324254670b2e42546714263e5467142a3d54670a1f3f636604243c636609243863660b1e45616608243c61660a1f47606608253c60660e1d4a5f66151e435f6608244a5b660825485b66062c475b660826485a6608264a596609244a576609254857660a2c4357660a2d3f57660a2c475566092a4a54660b264a54660b1e4262650b23386265131f485e65062c465e65132c385e651724385e6508234a5d65131d4a5d65062b475d65141e475d65171e435d6508244a5c650825485c65062c475c650827485a65161d465a6517213f5a6508274a59651421475965043046596517214359650830425965172938596508284a5865161f4758650b234a56650b274a54650b3042546506283d63640f203c63640a2839636406263e6264062a3d62640a2a3962640e213e61640a283b616406294b5f640e224a5f640e30395f64062a4b5e640632455e640e32385e64062e475d640631475b641620475b6416253b5b6416263b5a640a3143576416253d57640a324356640a314755640e303e5564
def domain4 : List Nat := codes4.map (value table4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows4_ok : verified table4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans4_ok :
    PlaneTables.plans 10305 = codes4.map (rows table4) := by decide +kernel

def table5 : Nat := 0x800020000020020014800020000020004048800020000010004208800020000008040014800020000002040048800008040008000014800008040002000048800008020008000210800008010020000018800008004020000048800008004010000208800001040008004040800001040002020040800001010020020010800001010008040010800001004020020040800001004010020200800001004008040040800000840010004004800000820020004040800000820010004200800000820002040040800000804010040004200020002000000218200020000408000210200020000220000014200020000120000018200002040202000004200002040102000008200002020202000200200002006000000208200002004408000200200002004220000004200002004120000008200001040202000040200001040108000010200001010220000010200001004220000040200001004210000200200000842000000014200000840402000040200000822000000210200000820120000010200000810420000010200000804420000040200000804410000200080020002000020014080020002000004048080020000408004040080020000402020040080020000210004004080020000110004008080008020202000040080008020108000010080008012000000018080008010408000010080008006000000048080008004408000040080008004210000004080008004110000008080002020108004000080002020102020000080002012000004008080002010408004000080002010402020000080002006000020004080001012000020010080001010210004000080001006000020040080001004110020000080000822000004040080000820110004000080000810410004000040020002000004208040020000408004200040020000402020200040020000220004004040020000202040004040020000120004008040020000102040008040008040202000004040008040102000008040008020202000200040008006000000208040008004408000200040008004220000004040008004120000008040001040108004000040001040102020000040001010220004000040001010202040000040001006000020200040001004120020000040001004108040000040000842000004004040000822000004200040000820120004000040000820102040000040000810420004000040000810402040000040000806000040004008020002000040048008020000420020040008020000410020200008020000408040040008020000210040004008020000110040008008008042000000048008008040408000040008008040210000004008008040110000008008008020220000040008008020210000200008002042000020004008002022000020200008002020120020000008002020108040000008002012000040008008002010420020000008002010408040000008001042000020040008001040110020000008001010210040000008000822000040040008000820110040000008000810410040000
def codes5 : List Nat := unpack 40 648 0x31e44617d02293a617d032937617d002645607d122035607d0026495f7d111c3a5f7d1123365f7d022c3a5e7d121c3a5e7d032c375e7d0f23375e7d1223365e7d061e425b7d002a415b7d01293f5b7d012a3e5b7d062a365b7d0829365b7d092a355b7d121a41577d111c3f577d022c3e577d121c3e577d062c37577d032a41557d0d203f557d092a3a557d082649507d122341507d002248627c012246627c01293b627c041946607c012d3b5e7c101c3b5e7c0b1a435a7c0d193d5a7c002b3c5a7c0d1a3c5a7c0c1a48577c0c1c46577c032940567c0d203d567c062b38567c062543547c10203d547c062d38547c0c2348507c092d3b507c022146627b051a485d7b0225465d7b051c465d7b111c3b5d7b0719485b7b0a19465b7b0719495a7b02283d5a7b0e193d5a7b0e1a3c5a7b0c1c44597b111940597b111c3c597b0c1a48587b0c1c46587b062149567b072049567b0a2344567b0e203d567b09283b557b0c2344537b11233c537b062d39537b0c2049527b092d39527b0c2348517b092d3b517b0d1b39617a0e2235617a041b45607a051b42607a0f1b39607a121b38607a052735607a122135607a041b495f7a0e25355f7a052b355c7a071e425b7a0b1b425b7a072a365b7a0a2a355b7a0b27355b7a0f1e3d587a0b2c35587a121b40577a121d3d577a072c37577a0b2442557a0d213f557a0a2a3a557a0b273a557a042b3f517a0d253f517a0b2c3a517a122440507a0e253f507a101d3b5e79041e465d79071e435a790b1b435a790d1b3c5a790b28355a790c29365979071f4857790c1b4857790a1f4657790c1d4657790d213e56790a293a5679072643547904283e547910213e547910223e53790c293a53790b2643527910224152790d263c52790c2448507900214e6078002f396078131b396078181b386078182135607801244c5f78031d4c5f78171c3a5f781723365f78031e4c5c7802323a5c780332375c781623375c780b1a4a5878003440587801323f5878161c3f587801343d5878131e3d587808323658780b2e355878071c4e57780a1a4e5778081d4c5778181b405778171c3f5778022f3d5778181d3d5778072e3757780b234a517803344051780b2e3a51780a234e5078182440507801243c6577031d3c65770a193a6577002241647701223e6477061e386477062236647709223564770b2035647701244f5e77031d4f5e7701313b5e77141d3b5e7701333b5d77161941597701333c5977061d4f5777091b4f577706214b547707204b547714213e5477063138547706224b537714223e537703333c537709224b52770b204b5277142241527709244f507709313b507700214e6276002f396276131b396276181b386276182135627617193a61760031396176141b39617600254e5d76041a4e5d76051a4a5d76052e355d761825355d76031f4c5c76051a4b5c760530355c7607194a5b76002f3c5b76131b3c5b760c1a4a5876131f3d58760c2e35587608214b557614213f5576032f3c557613243c5576083138557608254b51760c234a517604303f517614253f51760c2e3a517601224d627501333962750233386275151e3862751620376275152236627504194d6075151f38607502254b5e75051c4b5e750430375e751425375e750530365e751619415b7501333c5b750c1c4d5775091f4c5775151f40577509224b55750b204b557514224155750530415075031f4065740c1c3a65740c2336657401333b627400264f60740b1a4b5a74141e3d5a740b30355a7403324156741623415674033340567409323a567406254b547404303e547414253e547414263d5474051a41647302253e6473051c3e647302263d64730625376473151d3b6273061d4f5b73091b4f5b7302313d5a730730375a730c1c4d5973091f4c5973151f4059730a234d567309244c56731723415673152440567309244f557309313b55730c234d537305303e53730530415273071c4366720a1a436672002840667201283d66720b1a426472002a406472012a3d64720b1a4363720d193d6372002b3c63720d1a3c637200274f60720132475d72161c475d72002b4f5c720d1a4f5c72072e435472073042547213283d547214273d54720832435372142a3d53720b2e4352720b30425272142a4052720d2e3c5272132b3c52720a30475072061d436671091b436671002841667101283e667106283666710928356671081d43657101283f65710828366571061e426471002a41647101293f6471012a3e6471062a3664710829366471092a356471061e4363710d193e63710031485f71141b485f710131465f71141d465f710131475e71141d475e710034485d710133475d710134465d71131e465d71141e465c7106274b547106284a5471062f435471063142547113283e547114273e5471062a4b537108294b53710634435371083343537114293f5371142a3e5371092a4b52710934435271142a4152710831485071093147507101294e6270012a4d627002294a627001334562700134446270131e4462700233426270151e4262701329376270152a36627018293662700d194d617002294b6170141e4461700233436170151e43617014293761700f194d607011194a6070131f446070151f426070012d4d5f70101c4d5f70111c4b5f701130365f70152d365f70012d4e5e70101c4e5e70022c4b5e70121c4b5e70022d4a5e70131f495e700f30375e70102e375e70132d375e70142c375e701230365e70182d365e70092a4b55700934435570142a415570092d4e50701230415070182d415070161d45626f171e42626f162737626f172a36626f171e43616f162837616f171f42606f101d4c5f6f172d365f6f0f1e4c5d6f0f32375d6f162c375d6f1232365d6f0d1f4c5c6f101e4c5c6f161f495c6f1032375c6f162d375c6f0a2a4b556f0b274b556f0b284a556f0a3443556f0b2f43556f0b3142556f0d2f3c556f0b2c4b516f0b2d4a516f0c2b4a516f103440516f0a2d4e506f0c2f49506f123140506f002d41666e101a41666e012d3e666e101c3e666e062d36666e092d35666e012d3f656e101c3f656e082d36656e003448626e013347626e013446626e131e46626e141e46616e131f46606e062b4a566e0d2e3e566e132b3e566e062c4b546e062d4a546e0f303e546e102e3e546e132d3e546e142c3e546e121a41646d111c3f646d022c3e646d121c3e646d062c37646d061f49636d022d3e636d062d37636d181b48626d151d47626d022f46626d181d46626d023146616d062f49566d0e2e3e566d083148556d093147556d062d4e536d082d4d536d11303f536d152d3f536d12303e536d182d3e536d092d4e526d123041526d182d41526d101b40666c101d3d666c072d36666c0a2d35666c0f1e3d646c0b2c35646c0d1f3d636c101e3d636c0b2d35636c0c2b35636c161d47626c0d1b4f616c0f1b4f606c072b4a566c0d2f3d566c072c4b546c072d4a546c0f313d546c102f3d546c10323f536c162d3f536c10343d536c0b2c4b526c0b2d4a526c0c2b4a526c103440526c062149666b072049666b0a2344666b0e203d666b082149656b0a2345656b062249636b0b2344636b062b39636b152147606b172047606b182146606b15273b606b1723485f6b0e2e3b5e6b152b3b5c6b092a4c596b093245596b0b2e44596b152a40596b182940596b083248586b093247586b0b2e46586b062543666a10203d666a062d38666a082543656a0c2342656a032c3c656a0f233c656a082d38656a162047626a132246626a13293b626a03294f616a142246616a14293b616a0430465f6a1425465f6a032c4f5e6a0f234f5e6a0430475e6a1425475e6a0f303b5e6a102e3b5e6a132d3b5e6a142c3b5e6a0832435a6a142a3d5a6a062c4f576a0c2e46576a0625456469082544646912203d6469062c3964690c2344636911233c6369062d39636915214762691720476269182146626915273b626915283b61691525475d69052e465d691825465d69112e3b5d69152c3b5d6911234f5c690530465c6911303b5c69152d3b5c6906274f5b6908284c5a690730455a6918283d5a690c2e445969112e3c5969152c3c5969062c4f58690c2e465869072643666804283e666810213e66680c2442656804283f656810213f65680f243c65680c273a656804293f6468042a3e64680f223e646810223e63680c293a63680431465f680f244f5e680431475e680f313b5e68102f3b5e680433475d681626475d680434465d680f333b5d6810333b5c68072a4b5a680734435a6816283f5a680c294a59680c334259680f333c59680c2f465768072649666711244066670e253e66670e263d666712244065670e253f6567052b3e63670e333b61671726476067052f466067112f3b60670734485b670a33475b670a34465b670b2f465b67072b4e5a670734495a670e323f5a67172b3f5a670e343d5a670b2c4d5967123241596711344059671233405967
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
private theorem result : StarSearch.tree 8 choices [] 0x2592395395c9539a75ec849a99c4b25269dacd35a29b6a924cd25723934a9b9559126dc712c9271c49373a55b8b3b1aa6cb3d7a3564adf6e4be99368a357fb5cfecb6cb52ae54abb12b618d58aab269f35db9eb766c926e431d91c722564b359a2b3e961964b6c4f75f3ce2bfb8bdf4ecaeffd925aac95f6d74e77eadb449dd2bcda91555ccb74fded5295cd5924d2aae38daf7b4e4d1a726d1c71d7b48d269af29b24bed96dfa356a55aba3ce4ae171cd22a9ab27b16fecc927d587ced4edcffcb7bee39ee727b13b3c7344ea69aa9b8e4324ae4aac9a58acded3eb8958dc7138f64dc56b9554f6b124ea71c95bb1d71e4e296c35e577b2471b55c5536d3917b964d57d46acb1b91af3b69aa96caaaab8a5af4b14a62956a93596fa7f62957567f544f396faaf6fb764fd7bfaeaabef51cb29f6355d6e2b14b12fec8db91e724a9e717eac5d53d68f3d3caf5d1389cb5c9d7f62b1cbffb74bba54b5a556b8f66e57358e19a472371cf149538e1b32b1e6fe9be97cad3953b93a9279b9dfaf3d76967548 = some 0 := by decide +kernel

theorem impossible : ¬ ∃ (P : Finset (Fin 111)) (K : PlaneGeometry.Cliques),
    PlaneGeometry.Cover P K ∧ PlaneGeometry.Seeded P K := by
  rintro ⟨P,K,c,s⟩
  have h := PlaneFinish.cover_feasible c s
  rw [represented] at h
  obtain ⟨f, available, consistent⟩ := h
  exact StarSearch.sound f consistent 8 choices [] _ _ (fun i _ => available i) result

end
end PlanIndex
end Catalog4
namespace Catalog5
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
  {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256},{260,1032,4112,10305,17026,32800}}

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
def links : List Nat := [4722366482869645212670,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645209567,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645212670,4722366482869645213695,4722366482869645209567,4722366482869645213695,4722366482869645213695,4722366482869645213695,4648579433938152259583,4722348450876802072575,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4648579504375649468415,4722366482869645213695,3541701678657752268799,4722366482869645213695,4722348450876802072575,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366412432147939327,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4648579504375649468415,4722366482869645213695,2360894439312624451583,4722348450876802072575,4129760290717726408703,4722366412432147939327,4722366482869645213695,4722366482869645213695,2360894439312624451583,3541701678657752268799,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722348450876802072575,4722366482869645213695,3541701678657752268799,4722366482869645213695,2360894439312624451583,4722366482869645213695,4722366482869645213695,4129760290717726408703,4722366482869645213695,4722366482869645213695,4722366482869645213695,4722366482869645213695,4648579504375649468415,4722366482869645213695,4722366482869645213695,4129760290717726408703,3541701678657752268799,2360894439312624451583]
def compatible (i j : Nat) : Bool := (links[i]!).testBit j
def available : Nat → List Nat
  | 15 => [18,19,23,24,28,30,34,35,36,37,41,42,44,48,51,53,57,59,60,62,65,66,67,68]
  | 240 => [14,15,20,21,22,26,27,32,33,37,38,39,40,47,51,53,55,59,60,62,63,64,70,71]
  | 1808 => [4,6,7,8,9,10,11,13,31,32,33,35,38,39,40,42,46,47,50,53,54,55,57,61,62,63,64,66,67,68]
  | 6432 => [1,2,3,8,9,11,12,13,20,21,22,24,25,26,27,30,46,47,48,52,54,55,58,60,62,63,64,65,67,68]
  | 10305 => [1,2,3,6,7,13,15,17,19,21,22,23,26,28,30,39,40,43,44,45,55,56,57,59,60,64,65,68,69,70]
  | 17026 => [2,3,4,6,7,9,14,17,18,25,28,29,32,33,34,37,38,40,42,45,47,48,49,51,53,63,65,67,69,71]
  | 41988 => [1,3,4,5,7,8,11,13,14,15,18,19,20,22,23,24,33,34,35,36,38,39,41,42,43,56,57,58,59,61]
  | 53256 => [0,1,2,4,6,8,9,11,14,15,18,19,20,21,23,24,26,28,29,30,31,32,34,35,37,48,49,50,51,52]
  | _ => []
def generated (s : Nat) : List Nat := PlaneBitEnum.enumerate (available s) coord compatible 6 (65535 ^^^ s) []
def table : Nat → List Nat
  | 15 => [37039859603148374016,37046610604543180800,37046610672205955072,37478956133622218752,38048665884254273536,38055416885649080320,41505178632881438720,41505178701340868608,41505191792660971520,74363722989958070272,74372444264666759168,74940183741188276224,74940196900967809024,74948905015896965120,78398679923705511936,147718366982354501632,147720321846382428160,147720337188005609472,148150712443770765312,148159420559496577024,148729128127488327680,148735881310726782976,152185640876115492864,152185640944574922752,152185656217738674176,295292319572030652416,295294274503721353216,295724651873667383296,295724651942126813184,295733373148376072192,296303082899008126976,296309833900402933760,299759593465791643648,299759593534251073536,299759608807414824960]
  | 240 => [9261653320886386688,9268408170571661312,9799974213843419136,9808839992779210752,9808839997072080896,10378545895330283520,10378545899623153664,10385300745015558144,10385300749308428288,13835059292236972032,18485025082863255552,18491780207426420736,19023345975820288000,19023346800452960256,19032212029697949696,19601917657307152384,19601917661600022528,19601918486232694784,19608672781870317568,19608672786163187712,23058431329091731456,1180627790664235515904,1180627790939113406464,1180629901597778903040,1180636656722342068224,1181168222486443065344,1181744683238679412736,1181744683513557303296,1185203307015145816064,1185203307290023706624,1185203307844007378944,2361221522306604466176,2361221522581546336256,2361228277431167631360,2361228277431231610880,2361759843199561498624,2361759844024194170880,2362336303951797846016,2362336304226675736576,2362336304776430518272,2365794927728264249344,2365794928003142139904,2365794928552832942080,2365794928552896921600]
  | 1808 => [9259475635024167040,9260531133974577280,9268408067488219520,9367558727546176512,9367561996016295936,9367628546534539776,9367629096290353408,9368613678888256512,9368613683183223296,9368614226496586752,9368614232939036928,9376494426332865024,9376494428480348416,11529289812859166784,11530341495731126912,11530341495731127360,11530342045486940544,11538222245323219264,13835058639397716608,13835058639397717056,13835059189153530240,13835062455476166720,18464903642113638464,18465888774467354752,18465888778762321984,18473765705833513600,18473765705833514048,18482918040623120400,18483903177271803920,18491780104342995984,18591000308511408640,18591004401615243264,18591985440865125376,18591985445160092160,18599866465335118848,18599866469630085632,20752732218458114112,20753713257707995776,20753713257707996224,20753714082341717008,20761594282177989248,20761594282177989696,20761594282177995280,23058430401374585472,23058430401374585920,23058431226008306704,23058434494478420096,23058434494478426128,23058434498773387328,73805062195963233280,73805065464433352704,73805132014951596544,73805132564707410176,73806117147305313280,73806117151600280064,73806117701356093696,73813997896897405184,73823075769838994432,73823079867237795840,73823146138583171328,73823150229539522560,73824131268789404672,73824131275231854848,73832012293259398144,73832012299701848320,76092889947673993728,76092890772307708928,76092960591296072192,76092961141051885824,78398662590290993664,78398662592438477056,78398662867316378624,78398662871611345408,78398663414924708864,78398663421367159040,147592038490801438848,147592108309789802560,147593093442143518848,147593093446438486080,147610052064677200000,147610122708299284496,147611107563627610240,147611107844947968016,147618988588097603712,147618988588097609744,147718138425669328896,147718139254598010880,147718209069291407360,147718209616899737600,149879866242512199744,149879867067145914496,149879867067145920528,149879936886134278208,152185638885129199680,152185639162154584192,152185639162154590224,152185639166449551424,152185639709762914432,152185639709762920464,295165994348947964032,295165994353242931264,295174926781412016512,295174926785706983744,295184008751752413200,295184079114054139920,295192941177774015504,295192941184216465680,295292091015345734656,295292091019640701440,295292161381942428160,295292161384089911552,297453818832188605056,297453818832188605504,297453819656822326288,297453889200932782400,297453889475810689552,297453890025566503184,299759591474805604992,299759591474805605440,299759591476953088384,299759591481248055616,299759591751830995984,299759591756125962768,299759592299439326224,299759592305881776400]
  | 6432 => [9259471203708436488,9259541572452614146,9259682308934344704,9259682309928386816,9263904434574852360,9511672782826504200,9511672782828601348,9511743151570681858,9511883888052412416,9511883888054505472,9516106012700971016,9516106012700975108,9516106012768079874,10376363910222581768,10376363910222585860,10376434278966759426,10376575016440439040,10376575016442532096,10380797141088997640,10380797141089001732,10380797141089001986,13835058055366053896,13835058055366057988,13835058055433162754,13835058056358002952,13835058056360100100,13835058056360100354,18464899210797907972,18465039947346743296,18465039948273680896,18469262072920146440,18483054345755566080,18483054345856223232,18735115188424409092,18735255924873633792,18735255924875726848,18735255924973244416,18735255924974290944,18739478049522192392,18739478049522196484,18739478049622853636,19599806315821533188,19599947053294166528,19599947053297306112,19604169177943771656,23058430092187275272,23058430092187279364,23058430092287936516,23058430093211730440,36911572914823761920,36911572915750699520,36911643283500830720,36911643284492779776,36916006145623073280,36916006145690177792,36929587313333241856,36929657682010310656,36929657683001213184,36934020544099000576,36934020544199657728,37181788892450263040,37181788892451309568,37181859261127331840,37181859261128378368,38046480020771185152,38046480020774324736,38046550389515358464,38046550389516404992,41505174165882151168,41505174165884244224,41505174165914657280,41505174165917796864,41505174165981761792,41505174165982808320,147592037358005911560,147592037358008008708,147592107726750089218,147592248463231819776,147592248463233912832,147596470587880378376,147596470587880382468,147596470587947487234,147610051756514344968,147610122125258522626,147610262861740253184,147610262861743392768,147614484986356310018,147614484986389858312,147614484986456967170,148726944463028490248,148726944463028494340,148726944463029536776,148726944463031633924,148727014831772667906,148727014831773714434,152185638608139460610,152185638608141553666,152185638608171962376,152185638608171966468,152185638608173008904,152185638608175106052,152185638608239071234,152185638608240117762,295165989946757480452,295166060315434549252,295166201052910322176,295166201052975333632,295170423177556787720,295170423177623896324,295170423177623896578,295184074713910476802,295184215451386249472,295184215451483767040,295188437576032715016,295436205924383981572,295436276293028544514,295436276293061050372,296300897052704899592,296300967421449076996,296300967421449077250,299759591197815865608,299759591197817962756,299759591197817963010,299759591197848371720,299759591197915480324,299759591197915480578]
  | 10305 => [18482790463183519752,18482808055109517320,18518802767532261376,18518802768341368832,18518810464111165440,18518836852122189952,18518836852124287040,18590894446160117768,18590894446162214916,19023205926606733320,19023213622376529928,19023213622378627076,19023222418467463172,19023222419272761416,19023222419272761476,19023240010393460740,19599666677836939272,19599674374417940484,19599683170502967368,19599683170502967428,36929517494467035136,36929517495276142592,36929525740606717952,36929525740803751936,36929534536691744896,36929534536892588032,36929534537697886336,36929552128818585600,37037603886326743040,37037604435078414336,37037604436084555776,37037612131657318400,37037638519869186048,37469949449748881408,37469949450554179712,37469949450556276800,37469949999309660160,37469957695884755072,37469957695886852160,37469966491975688256,38046410201784385664,38046410201786482752,38046410751546007552,38046418448121102464,38046418448123199552,38046427244212035648,295183951568826302472,295183969160752300040,295183969160752398338,295219963323417231360,295219963872978010112,295219963873175044096,295219997957764972672,295219997957767069760,295292055551802900488,295292055551802998786,295292055551804997636,295724366481682595848,295724366481684692996,295724367031243374600,295724367031440506882,295724383523909402696,295724383523909402756,295724401116030435458,295724401116032532546,296300827233724006404,296300827783479721992,296300827783479820290,296300844276145750088,296300844276145750148,590331839706562560008,590331847951893135368,590331847952090267650,590331856748179103746,590331856748984402050,590367868502769934336,590367868503575232640,590367868503577329728,590367869052330713088,590367876748905808000,590367876748907905088,590367885544996741184,590439926097613160456,590439926097615257604,590439926647371071490,590439934342943735816,590439934342945832964,590439943139034669060,591448732413076709380,591448732962832523266,591448740659407618178,591448740659409715266,591448749455498551362,1180627650064455041032,1180627658310791757832,1180627658310791856130,1180627684698802880642,1180735736456316846084,1180735737005066420232,1180735737006072561672,1180735737006072659970,1180735744701647421444,1180735771089859289092,1181168082019738984452,1181168082020544282696,1181168082020544282756,1181168082569494798338,1181168082570300096642,1181168090265874858056,1181168090265874858116,1181168116654086824002,1181744542771774488648,1181744542771774488708,1181744543321530302594,1181744551018111205448,1181744551018111205508,1181744551018111303746]
  | 17026 => [9223513891303325696,9223547975895351360,9223654620201746432,9223654748782329984,9223657914441531392,9223658047317082176,9223688700498804864,9223688704793772096,9223936104036696064,9223936223759040520,9223939522293792772,9223970175475515400,9223970179770482692,9223970188360286720,9225624953896829056,9225628239278374920,9225628243573342212,9225628372153925704,9225628372153925764,9225659038220419712,9232379240673181704,9232379244968148996,9232379253557953024,9232379253826388032,9232379373548732488,9232379373548732548,36893629164349030400,36893629297224581184,36893630121858301968,36893633287517388800,36893633420392939584,36893664073574776848,36894051377082400768,36894051509689516544,36894052205507903488,36894052206010974208,36894055499747688448,36894086290334564864,36895740226942533760,36895740230969065984,36895740231237500992,36895740359549649536,36895741055871221776,36895744349607821440,36895744353902788672,36895775140194812432,36902495351002628224,36902495351505698944,36902495351505813520,36902495355297595456,36902495355532231168,36902495355800666176,36902495484112814720,36902495484112929296,147574094444124717056,147574128528716742720,147574234344094564352,147574234476970115136,147574235173023137792,147574235301603721344,147574235301603835920,147574269253320196224,147574269253320310800,147574269257615163456,147574515951946825732,147574516656355016704,147574516776580431880,147574550728296906760,147574550732591874052,147576204668931407880,147576204673226375172,147576204801806958664,147576204801806958724,147576205506215149696,147576205626440679448,147576239578157154328,147576239582452121620,147582959793494573064,147582959797789540356,147582959806144708672,147582959926370123848,147582959926370123908,147582959926370238484,590295951388520219136,590295951388788654144,590295952213422374928,590295955511453941824,590295955631679471636,590296092113392107648,590296092117418639872,590296092117687074880,590296092245999223424,590296092942320795664,590296096236057395328,590296096240352362560,590296373588368818184,590296373592663785476,590296373720975933960,590296377711034105864,590296377715329073156,590304817562792230936,590304817567087198228,590304817575173816960,590304817695399346712,2361183382447457566724,2361183386570625925124,2361183417356683313172,2361183523184945791488,2361183523185214226496,2361183524009344761984,2361183524009847832704,2361183524009847947280,2361183527307879514176,2361183558094171423360,2361183558094171537936,2361185493509782635016,2361185493510051070024,2361185493510051070084,2361185494334684790808,2361185497632716357704,2361185497632716357764,2361185528419008381464,2361192248634111164488,2361192248634111164548,2361192248634345800200,2361192248634614235208,2361192248634614235268,2361192248634614349844]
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
  | 10305 => 2123357215535984713934
  | 17026 => 3145182149854116594396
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
def table0 : Nat := 0x104000100410040000104000022000840000104000021010040000101020000400840000101008040400800000100820000411000000100801042000800000100801041010000000100208022001000000100201102000040000084000100410080000084000022000880000084000021010080000081020000400880000081008020800800000080820000440800000080801100810000000080208100440000000080208021040000000080201102000080000044000100440040000041020000401080000041001100800040000041001041000080000040820000441000000040801041040000000024000100810040000024000042000880000024000041010080000021020000800840000021008040800800000020820000811000000020220002001080000020220001040040000020208041040000000
def codes0 : List Nat := unpack 40 14 0xff02091422ff000d1221ff030b1121ff040a0f20ff000c171dff070c101dff080d101cff020e141bff0509181aff0809151aff060c131aff080b131aff040a1619ff060a1419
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

def table4 : Nat := 0x40100008000002004240100008000000808440100008000000804840100001000008008240100000800008008440100000800008004840080020000000204240080008000400008440080008000400004840080001004000008240080001001000200240080000804000008440080000804000004840080000801000200440020020000000a00440020008000402000440020001004002000240020001004000800840020001000408000840020000804002000440008020000008008240008008001002000240008008001000800840008000801008000820100010000000204220100008000040004220100008000020008220100001000080200220100000800080200420020010000400200420020008000440000420020008000420000820020001004040000220020000804040000420020000804020000820010010000400204020010008000440004020010008000420008020010001000480200020010000804040004020010000804020008020010000801020200020008010004000008220008010001000200220008008001040000220008008000480000820008000804080000810100010000000808410100010000000804810100001000082000210100001000080800810100000800082000410080020000040004210080020000020008210080010000400008410080010000400004810080001001040000210080001000480000810080000801040000410080000801020000810020020000040800410020020000022000210020020000020800810010020000040804010010020000020808010010001001040800010010001000482000010010000801022000010008020000082000210008020000080800810008010001000800802100010000000a04002100008000040804002100008000020808002100001000080a00002100000800048004002100000800028008002080010000400204002080008000440004002080008000420008002080001000480200002080000804040004002080000804020008002080000801020200002020020000020a00002020008000422000002020001004040800002020001000448000002020000804022000002008020000080a00002008010004000808002008010001000a000020080100004080080020080080010408000020080080004820000020080008040820000020080008010480000011000100000080084011000100000080048011000080000820004011000010000880008010800200000802004010800100040000084010800100040000048010800100010002004010800080010400004010800080010200008010800010040800008010200200000480004010200200000280008010100200000480040010100200000280080010100080010220000010100010040820000010100010010480000010080200000880008010080100010080008
def codes4 : List Nat := unpack 40 474 0x914345774012233577402222f577405193b5374002434537405242e5374021b3e52740f18335274071a3a4e74081a394e740022384e740e14364e7408222e4e7408193b4c740024384c740c1d2f4c7408242e4c740f1d2e4c74011e3e4b74081a3b4b740918384b740e1d2f4b7402203e46740c1d34467401273154730227305273011c3c517307153c51730914375173001c404e730023374e730d14374e730024374d730d1d304b73061c3b49730723324973022737467302153f577203143f577205153c577202223057720f183154720e14374e720c1d304c720e1d304b720821324a720824314a720f1d314a7208223249720a1535577104232f57710d1b3156710c15355571041b3d537104272f53710c163552710a153851710b153651710b1c2f51710c153650710c1c2f50710f1c2e50710c16364d710c1f2f4d710f1f2e4d710d16384b710c1c35477104273846710c1f3546710319405570041b3d547004272f547009173751700a1e30517009193750700d17374e700326364970091f35497003203d487003273648700d2032487003173f576f03193f566f041b3e546f0c1634546f0c1e304f6f0b1a374e6f0e17374e6f0424384a6f0f1f334a6f0b20324a6f032538496f03203e486f0e2032486f101a31566e03282e566e021545556e031445556e021a41556e131533556e041842536e002b32536e021645526e111833526e131633526e131732526e001e414f6e111d2e4c6e021c45476e131c33476e131e31476e021f45466e041d45466e131f33466e0215365c6d0314365c6d011c335c6d0715335c6d011e315c6d021c2f5c6d001c35596d061c2e596d012d31546d121b31546d061943526d022d30526d0020434d6d0719434d6d002a374d6d1019374d6d121e304b6d061c42496d032936496d101c35496d022d37466d081a31596c021a37586c051941546c131b31546c051943536c0819434c6c081a434b6c131e304b6c0220414a6c082a314a6c051e41496c032838496c001f35586b061f2e586b012c31576b04292f576b012d31566b121b31566b061941556b071741516b111436516b002041506b071941506b0816444b6b1216384b6b082d31476b051544566a121534566a061545556a061a41556a131535556a051644536a121634536a061645526a111835526a131635526a011c45506a071545506a071a41506a131536506a131c2f506a0815444f6a1215384f6a011f454d6a0716454d6a1118364d6a1316364d6a131f2f4d6a0816444c6a1216384c6a061c45476a131c35476a061f45466a131f35466a0216365c69011f335c690716335c690717325c69021f2f5c69041d2f5c690020325b690719325b69001f355969061f2e59690619435569022d3055690717435169101737516900204350690719435069002a3750691019375069002c374e691217374e69061f424969101f354969072c324969072d3248691220324869022d3747690819325a6804183859680517435768022b30576805194356680819434f681317374e68111d344968082b32496813203248680318365b67071a325b67061a43556705164454671216345467071a435067101a375067121e304f67061f424a67101f354a67072c324a670318395b660022325b660918315b6602153d5a6603143d5a660023325a660d14325a6600224350660023434f660d14434f6612153c4f660025434d660a18434d660026434c6612163c4c6604293b4a660a29324a661026314a6603283d48660d2832486612223248660914345c650122335c6502222f5c65061a395965002235596500233459650d1434596505232e596506222e5965002a3f4d6510193f4d65002a404c651019404c65012d3c4c65121b3c4c65101a404b650621424a65062a394a651021354a65052342496506224249650928354965102235496509293449651023344965022d3f4665052d3c466505173d586400253558640a18355864002634586405262e586406252e5864012b3a51640b282f51640121455064131b3950640c282f506413212f50640f282e50640f14444f64012d3a4f64121b3a4f640c292f4f640f292e4f640126454b64012c3e4b6413262f4b640621454764052d3a47640c2835476413213547640c2934476405163a5c630f18315b63041840586311143f51630b283051630c2830506313213050630c29304f631118404b631316404b631326304b630526414963062541496305274148630b15345c620c15345b620e1b315b620f1a315b620c15355a62041a40586211193f4d620c2b304d621119404c620b2d304c620c2c304c62111a404b620e2c304b621121354a620f2c314a621122354962112334496205173b5c610125335c6102252f5c6105193b5b610024345b6105242e5b61021b3d5a6106193b5a610024355a610127335a6102272f5a6106242e5a6105173d596100253559610a18355961002634596105262e596106252e596110173f5161012b3c5161002a3f506110193f5061002a404f611019404f61012d3c4f61121b3c4f61002b404e61002c3f4e6112173f4e6105264249610625424961052c3b4961062b3b49611025354961102634496105244448610527424861052a3d4861052d3b486110273448611224344861022d3f4761052d3c4761041e3d58600d1f3358600423425760032c395760092c3157600321445660032d395660092d3156600d2a315660032d3a556004244453600427425360042a3d5360042d3b53600a2d32536011273352600b2d3252600c2c3252600b1c4251600a1e415160111e3951600c1c4250600b1c444e600c1f424d60111e3d4b60051e3d585f0d1d34585f052342575f062242575f092835575f102235575f092934575f102334575f052444535f052742535f052a3d535f052d3b535f102734535f122434535f062445525f062a3e525f132435525f082242515f092838515f102238515f0723454e5f0822444e5f0d28384e5f1222384e5f0e29364e5f1323364e5f0724454d5f072a3e4d5f10203e4d5f13203b4d5f1324364d5f0824444c5f0f1d444c5f0827424c5f082a3d4c5f082d3b4c5f1027384c5f1224384c5f0822325c5e061c3e595e052343575e062243575e032840575e03293f575e052741545e052743535e082243515e131c404e5e0e29374e5e1323374e5e1324374d5e0827434c5e0325385c5d03203e5b5d0e20325b5d0327385a5d0e1f35595d032b40575d032c3f575d032d3f565d112734545d111e3f515d0e2043505d0e2a37505d0e2c374e5d
def domain4 : List Nat := codes4.map (value table4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem rows4_ok : verified table4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem plans4_ok :
    PlaneTables.plans 10305 = codes4.map (rows table4) := by decide +kernel

def table5 : Nat := 0x800020000020020014800020000020004084800020000020004048800020000010004208800020000002040084800020000002040048800008200000000218800008040002000084800008040002000048800008010020000018800008004020000084800008004020000048800008004010000208800001200000020210800001200000004280800001040002020040800001010020020010800001010020004080800001010002040080800001004020020040800001004010020200800000a00000040014800000840010004004800000804010040004200020002000000218200020000402000280200020000220000014200020000120000018200002040202000004200002040102000008200002006000000208200002004220000004200002004120000008200001040202000040200001040102000080200001010220000010200001006000000280200001004220000040200001004210000200200001004120000080200000842000000014200000840402000040200000810420000010200000804420000040200000804410000200080020002000020014080020002000004084080020002000004048080020000402020040080020000210004004080020000110004008080008200200000014080008200100000018080008012000000018080008010402000080080008006000000084080008006000000048080008004210000004080008004110000008080002200200004004080002200100004008080002012000004008080002010402020000080002006000020004080001200200004040080001200100020010080001200100004080080001012000020010080001012000004080080001010210004000080001006000020040080001004110020000080000a00400004040080000810410004000020020002000020210020020002000004280020020000220004040020020000210004200020020000202040040020020000120020010020020000120004080020020000102040080020008200200000210020008040202000040020008040102000080020008010220000010020008006000000280020008004220000040020008004210000200020008004120000080020002200200004200020002040102020000020002010220004000020002010202040000020002006000020200020002004120020000020000a00100040010020000842000004040020000840110004000020000812000040010020000806000040040020000804110040000008020002000040084008020002000040048008020000420020040008020000410020200008020000210040004008020000110040008008008200400000280008008042000000084008008042000000048008008040210000004008008040110000008008008010420000080008002200400020200008002200200040004008002200100040008008002042000020004008002012000040008008002010420020000008001200200040040008001200100040080008001042000020040008001040110020000008001012000040080008001010210040000008000a00400040040008000810410040000
def codes5 : List Nat := unpack 40 632 0x293f627f01273b627f01293a627f131b3a627f022937627f032737627f072936627f071d49617f002b3f617f002c3d617f012b3a617f022b37617f062c36617f072b36617f0029435e7f131a425e7f0b29365e7f0025475d7f0127425d7f0927375d7f002c435b7f0f22375b7f0b2c365b7f0b1e49597f012b42597f092b37597f032545567f022943567f032743567f062742567f09273d567f0b273b567f0b293a567f032c43537f062c42537f072b42537f092b3f537f092c3d537f11223d537f0b2c3b537f01273c627e002d39627e002c3e617e00214b5e7e0d1a4a5e7e0d1c455e7e01244a597e111f41597e02214b567e09273e567e0b273c567e092d38567e05224b537e07244a537e092c3e537e11223e537e0b2c3c537e00293e637d131a3c637d131c38637d00214c5d7d0d1c465d7d002d405d7d00244c5b7d101f415b7d0a1f49597d121f41597d062741577d132238577d03244c537d12223e537d0c2b3c537d0e1b3e637c01263c637c0e1f39637c051f49607c012b3c607c081f485e7c0e1f405e7c081b4c5d7c012a405d7c0124485c7c012b405c7c0a1f495a7c121f415a7c072049577c062841577c072641577c03204c567c062a40567c0c263c567c072448557c062c40557c072b40557c0c2b39557c03244c547c12223e547c0c2b3c547c042a37617b052d365f7b0d1d475c7b0d1e455c7b0f21375c7b0d1d4a5a7b081e4b597b042547557b052545557b052743557b0f213f557b0f2539557b112538557b04254a547b042d42547b0f253c547b05234b537b052a43537b11233e537b131d3c607a0d1d485c7a131d405c7a081d4c5b7a0a2d36587a08273d577a0d263a577a13203a577a0e2538577a132338577a042548557a042944557a0a273d557a10213d557a122538557a12233e537a0a2a3d537a171a3b6379002f396379031d4f6079052e3660790020515e79081a515e79002f405e791920365e79081b4e5d790033405d790024515a79191d415a790a2e365a791924365a79151e4158790a31365879022051567903204e5679022f40567915203b567919203a567919233856790224515479042251547903244e547915243b54790a2e3a547919243a547900203f6778081a3f677801203a677801233867780220376778072036677800213f647801213a64780d1b3a647800253964780221376478072136647800303f617800333e617801303a6178171f3a61780230376178073036617800353f5f78161c3f5f7801323c5f7801353a5f780235375f780735365f780d1a505c7801214d5c780d1b4d5c78161b435c781421375c780d1c4d5a780035435a78161c435a78161f425a780b35365a78081f505978171c4359780130425978171f425978093037597807214d557814213f55780b3239557814253955781825385578023543547809323e54780b323c547814253c54780b353a5478073042537809303f537809333e537818233e53780b333c537800213d65770d1a3b6577062136657700343e607700353d6077161c3d6077161f3b607706353660770d1a515c77081f4e5b770030445b770c30365b77081f51597700255258770d1c4e58770035445877161c4458770c3536587706214e5577063240557715213d55770c3438557719253855770623525377033044537719233e53770c2f3c53770c303b5377041b446676051a446676071d4066760a1a3f66760c1d3966760c1e386676161b3d637601343863760d1a515e7601214e5d760d1b4e5d76161b445d760132405d761521375d760c1d4f5b7601244e5b761524375b7601245159760a2e375976192437597606214e5676063240567615213d56760c3438567619253856760724515376052e4453760a2e3f537619243f53760a313d5376071d41677500243f677501243a677502243767750422376775072436677500353f6275161c3f627501323c627501353a6275023537627507353662750d1c4d5e750035435e75161c435e75161f425e750b35365e75023543567509323e56750b323c567514253c56750b353a5675041c4466740c1d3c66740a1f3a667400343e637400353d6374161c3d6374161f3b637406353663740025525d740d1c4e5d740035445d74161c445d740c35365d74063241577416223d57740d2e3a5774061e41657301243b65730324376573171c3d6373012f3c637301303b6373171f3b63730330376373081f515e730123525d73171c445d730124515c730a2e375c731924375c7306234f57730633415773072f415773082e3f577308313d577317223d57730623525673033044567319233e56730c2f3c56730c303b56730724515573052e4455730a2e3f557319243f55730a313d557300265063720e1a5063720e1b4d6372002f476372182636637200285162720e1b4e627200334862721928366272002b506072141e496072181d496072112e366072182b366072002c515f72151e495f721231365f72192c365f7209264e56721423485672092f465672192345567215264256720f22515472092b4e547212224d5472102e425472152b42547200244765710f1b416571111a416571101b416471002c406471171a4a63710030476371171c4563710028526271171c4662710f1c4f6071002c525f71101c4f5f7108314557711722455771142841577115204a56710930465671142a405671152447557118244655710a314555710f31405571142c4055710f2252547115244a547100264467700e1a4467700c263667700029436570131a4265700b29366570002548647000294464700c293664700e1f4e6170002f4c6170131c4d607000344b6070002d515f70131c4e5f7000344c5f70192d365f700b275155700b294e55700c294d55700b3248557014254855700b344655700c3445557019254555701429445570152943557019274355700b2a515370092f4c537019234b53700c2f4a5370192a4353700c1d47666f0b1e46666f0c1e45666f0f1b44666f111a44666f101b43666f131a50636f01294d636f131b4d636f013445636f142937636f012751626f01294e626f131b4e626f013248626f013446626f152937626f192737626f012b4e616f102e37616f152b37616f0b2751566f0b294e566f0c294d566f0b3248566f142548566f0b3446566f0c3445566f192545566f142944566f152943566f192743566f0b2c51536f0c2b50536f112e44536f182b44536f123143536f192c43536f012446676e161b4b636e161f47636e013545636e012752626e161b4c626e013546626e101f4f616e0b274f576e0d3145576e0b2752566e14214c566e15214b566e0b3546566e0c3545566e142d40566e0b2c52536e18244c536e0a314b536e102037676d0d1d47656d0d1e45656d0f2137656d0d1e46646d0a2737646d102137646d171d4c616d103037616d161e4b606d0f3537606d161e4c5f6d1035375f6d0d284d576d0d3345576d172545576d162843576d172743576d0f2552546d0a2d4d546d0a324b546d0f3544546d103543546d0a334b536d113044536d0c1d49676c002b44676c0c2b36676c091d4c666c0c1d4a666c0f1c44666c101c43666c101f42666c131c4d636c00344b636c002d51626c131c4e626c00344c626c192d36626c13224d576c0b3249576c142549576c0b1e49656b012b42656b092b37656b0c1e49646b122237646b0e1f50636b012f4a636b012a51626b192a37626b0b3349576b0e3143576b0b2a51566b092f4c566b19234b566b0c2f4a566b192a43566b0b2c51556b0c2b50556b112e44556b182b44556b123143556b192c43556b042347666a052345666a042842666a11203a666a0f2339666a112338666a16283b626a17273b626a17293a626a0e3239626a043349616a172b3a616a0532495f6a162c3b5f6a08294d5e6a0e214d5e6a0834455e6a1626425e6a0827505d6a0832475d6a1623475d6a1628425d6a1727425d6a0f234f5b6a082c4d5b6a0f33415b6a162b425a6a0f34415a6a082b50596a0e2450596a172b42596a112f41596a162c42586a113241586a07204967690628416769072641676907204a666909283e66690b283c66690b2a396669072149646907294164691322396469062a4f616907304961690e313e6169032d4f5f690735495f6913313c5f690b294f5c690d2e475c690b2a4f5b6908314b5b6917224b5b690d2e4a5a690b35495a69092d4f58690d314a5869182d415869082b3f67680e243f6768082c3d676805234b6668052a43666811233e666805254964680d2c3b64680e353f626813333c6268172d3b626808344b5e680d2f4a5e680e35435e681330425e68082d505d680d2a505d680d334a5d6817254a5d68172d425d680d2b505c681324505c68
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
private theorem result : StarSearch.tree 8 choices [] 0xf24aa75a4e25bfd5cd96d5bf568dc55e4b26aeaae5d573a537ab75f455ef5b692b1255cdd37fe7a669ea935f479a69371a4e7cb439ed1249d732557d13d3269dd9b5938fe8d375c96479a592ae66e54b4a938bd4954dc6dcc95ff25664dcb21e9dbdbeaa4e54b2ae3eba712ffdafc89d4e2feaaaec92722dfe5ef7927a6e955fe89b4d3ee2b1b76d4deb7271a4fb8b5cbd7deed6c9a6e6fa75d3b0a4d24ffeaa5739259ebeebfdd4dc6dc69f8d469576c2bcb626ac69aa934ab89d55ab5ab9f6b5ae2cf2b159ea5554ad8e24aba9379b574bad69569355a7d54b2a9c555d5d75c7e36b394a4b7dd2f775bdfe46939a655a79b4ea4da69cebffff4d769e55b76669b6f3afb6e249577b6bda9d7ea71d49c5d2d1a6ba552b1a97d4fd6b2b1d4efc9d6fb91a72b49ff6b69d6ea6fd69b9ffed26934d44a959f4b74fceaf8f26d39e369b49c69c4f66d24d3af5f3bfdb492b5e99e69b8ea7e56e26ade9c49a6b36d34db4e77534f396ad6a70b4d58dbda7ffaeaa4dbee56e569a69c5636d649b9d2bb3d33f9b715cd64f24dcddbd1f5936b37ec3534956ef5f26d35a3b52addad34e2552ad271b89389a6ed4e24fc8bd6ab6ad4db9fd75c8d7e9aed54b349b96b55a6b49d29b7a94aab86d5a79d46acefbed74d2aed6ddad259c4934fa71b69a562fb6792b157be4926be7967159ad553492c9f79aa938926d34d3ba3fdaada4b4da3ebafdade35fa59fb17b9b4dfeeaae2b3a8faaaf721cd24e7ef2f52d537b3ed2553fd68d79d2ad3d7a75ce928d2ed7937f72c92b9ad9273aeee6bb49ced3712ed5592cb34f34ea7ffcd34dfee3892fd7f7bd9bf9a7fa6b57b6ce66fb497df7cdc59d6db8f5b52b1a51fed53355f38ed4936aeee64d3b3f7d2bdc95ba9efa3c9fd165a26d3edb69b73b57e59a69a75a69fee797aadcaf5bde712b2ce9f4fd29f69a6e7553573eb2cb272a4f38bf4fb4a78fddeb8db6de69b9da57ffff4f7a5d6bd7d5fdbff2f7e55ac9cf3aadb4e489a9eaf3f5d6c9ffea4ee71d6db6bb5aa79e71aebcdffaffebafd349cf48 = some 0 := by decide +kernel

theorem impossible : ¬ ∃ (P : Finset (Fin 111)) (K : PlaneGeometry.Cliques),
    PlaneGeometry.Cover P K ∧ PlaneGeometry.Seeded P K := by
  rintro ⟨P,K,c,s⟩
  have h := PlaneFinish.cover_feasible c s
  rw [represented] at h
  obtain ⟨f, available, consistent⟩ := h
  exact StarSearch.sound f consistent 8 choices [] _ _ (fun i _ => available i) result

end
end PlanIndex
end Catalog5

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R1.H3
  intro last hl
  rcases Finset.mem_insert.mp hl with hl|hl
  · subst last
    exact Catalog4.PlanIndex.impossible
  · obtain rfl := Finset.mem_singleton.mp hl
    exact Catalog5.PlanIndex.impossible
