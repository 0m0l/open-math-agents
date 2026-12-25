import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1

/-! Translation of all nine residue pairs with explicit distinct-prime witnesses at the upper boundary. Credit: @Oceanswave. -/

namespace PrimeFourthRows
open Finset

/-- Each row represents one fixed number of primes, with bit i giving the quotient sum. -/
def rows (bound : ℕ) : List ℕ → ℕ → ℕ
  | [],k => if k=0 then 1 else 0
  | _::ws,0 => rows bound ws 0
  | w::ws,k+1 => rows bound ws (k+1) |||
      (((rows bound ws k) <<< (w^4/240)) &&& (2^(bound+1)-1))

theorem row_spec (bound : ℕ) (ps : List ℕ) (uniq : ps.Nodup) (k q : ℕ) (hq : q ≤ bound) :
    (rows bound ps k).testBit q = true ↔
    ∃ T ⊆ ps.toFinset, T.card = k ∧ ∑ p ∈ T, p^4/240 = q := by
  classical
  induction ps generalizing k q with
  | nil =>
    cases k <;> simp [rows,Nat.testBit_one_eq_true_iff_self_eq_zero] <;> omega
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp uniq).1
    have tail := (List.nodup_cons.mp uniq).2
    rw [List.toFinset_cons]
    cases k with
    | zero =>
      rw [rows,ih tail 0 q hq]
      simp
    | succ k =>
      rw [rows,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq, Nat.lt_succ_iff, hq, and_true]
      constructor
      · rintro (skip|⟨hw,hit⟩)
        · obtain ⟨T,sub,card,total⟩ := (ih tail (k+1) q hq).mp skip
          exact ⟨T,sub.trans (subset_insert p _),card,total⟩
        · obtain ⟨T,sub,card,total⟩ := (ih tail k (q-p^4/240) (by omega)).mp hit
          have fresh : p∉T := fun h => hp (sub h)
          refine ⟨insert p T,insert_subset_insert _ sub,by simp [fresh,card],?_⟩
          rw [sum_insert fresh,total];omega
      · rintro ⟨T,sub,card,total⟩
        by_cases used : p∈T
        · right
          have sub' : T.erase p ⊆ ps.toFinset := by
            intro t ht
            exact (mem_insert.mp (sub (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
          have part := sum_erase_add T (fun w : ℕ => w^4/240) used
          change (∑ w ∈ T.erase p, w^4/240) + p^4/240 = ∑ w ∈ T, w^4/240 at part
          rw [total] at part
          exact ⟨by omega,(ih tail k (q-p^4/240) (by omega)).mpr
            ⟨T.erase p,sub',by rw [card_erase_of_mem used,card];omega,by omega⟩⟩
        · left
          exact (ih tail (k+1) q hq).mpr ⟨T,fun i hi =>
            (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi)),card,total⟩

theorem prime_quotient {p : ℕ} (hp : p.Prime) (small : 7≤p) (large : p≤763) :
    p^4 = 240*(p^4/240)+1 := by
  have tab : ∀ j : Fin 764, j.val.Prime → 7≤j.val → j.val^4%240=1 := by decide +kernel
  have mod := tab ⟨p,by omega⟩ hp small
  change p^4%240=1 at mod
  omega

def early : Finset ℕ := {2,3,5}
def primes : List ℕ := (((Icc 7 763).filter Nat.Prime).sort (·≤·))

private theorem prime_limit {s : Finset ℕ} {m p : ℕ} (total : m=∑ i ∈ s,i^4)
    (bound : m≤340250525752) (mem : p∈s) : p≤763 := by
  have small : p^4≤∑ i ∈ s,i^4 := single_le_sum (fun (i : ℕ) _ => Nat.zero_le (i^4)) mem
  by_contra! bad
  have big := Nat.pow_le_pow_left (show 764≤p by omega) 4
  norm_num at big
  omega

private theorem base_eq {s : Finset ℕ} (h : s⊆primes.toFinset) :
    ∑ p ∈ s,p^4 = 240*(∑ p ∈ s,p^4/240)+s.card := by
  have each (p : ℕ) (hp : p∈s) : p^4=240*(p^4/240)+1 := by
    have hm := h hp
    simp [primes] at hm
    exact prime_quotient hm.2 hm.1.1 hm.1.2
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum]
  simp

/-- The first 76 eligible primes already exceed the global budget.
Comparison uses the total deficit from 401^4 on primes below 401. -/
theorem card_cap {T : Finset ℕ} (pr : ∀ p ∈ T, 7≤p ∧ p.Prime)
    (total : ∑ p ∈ T,p^4 ≤ 340250525752) : T.card ≤ 75 := by
  classical
  let low := (Finset.Icc 7 401).filter Nat.Prime
  have subset : T.filter (· ≤ 401) ⊆ low := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr i hi).1,le⟩,(pr i hi).2⟩
  have deficit : ∑ p ∈ T, (401^4 - p^4) ≤ ∑ p ∈ low, (401^4-p^4) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (·≤401) (fun p : ℕ => 401^4-p^4)]
    have z : ∑ p ∈ T.filter (fun a => ¬a≤401), (401^4-p^4)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have bound : 401 ≤ i := by omega
      exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left bound 4)
    rw [z,add_zero]
    exact sum_le_sum_of_subset subset
  have val : ∑ p ∈ low, (401^4-p^4) = 1604296996800 := by decide +kernel
  have offset : T.card * 401^4 ≤ (∑ p ∈ T,p^4) + (∑ p ∈ T,(401^4-p^4)) := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => by omega)
  omega


theorem rep_iff_rows {m : ℕ} (bound : m≤340250525752) :
    OMA.S_oeis_a121571.Rep m ↔
    ∃ E ⊆ early, ∃ k q : ℕ, k≤75 ∧ q≤340250525752/240 ∧
      (rows (340250525752/240) primes k).testBit q = true ∧
      m = (∑ p ∈ E,p^4)+240*q+k := by
  classical
  have nd : primes.Nodup := Finset.sort_nodup _ _
  constructor
  · rintro ⟨s,good,total⟩
    let E := s ∩ early
    let T := s \ early
    have hE : E ⊆ early := inter_subset_right
    have hT : T ⊆ primes.toFinset := by
      intro p hp
      obtain ⟨ms,ne⟩ := mem_sdiff.mp hp
      have pp := good p ms
      have hi := prime_limit total bound ms
      have lo : 7≤p := by
        by_contra! lt
        have cases : ∀ i : Fin 7, i.val.Prime → i.val∈early := by decide
        exact ne (cases ⟨p,lt⟩ pp)
      simpa [primes] using (show (7≤p ∧ p≤763) ∧ p.Prime from ⟨⟨lo,hi⟩,pp⟩)
    have pieces : E ∪ T = s := by ext p; simp [E,T];tauto
    have apart : Disjoint E T := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2)
    have all : m=(∑ p ∈ E,p^4)+240*(∑ p ∈ T,p^4/240)+T.card := by
      calc
        m = ∑ p ∈ E∪T,p^4 := pieces ▸ total
        _ = _ := by rw [sum_union apart,base_eq hT];omega
    have qle : (∑ p ∈ T,p^4/240) ≤ 340250525752/240 := by omega
    have tk : T.card ≤ 75 := by
      apply card_cap
      · intro p hp
        have mem := hT hp
        simp [primes] at mem
        exact ⟨mem.1.1,mem.2⟩
      · rw [base_eq hT];omega
    exact ⟨E,hE,T.card,_,tk,qle,(row_spec _ _ nd _ _ qle).mpr ⟨T,hT,rfl,rfl⟩,all⟩
  · rintro ⟨E,hE,k,q,_,qle,bits,total⟩
    obtain ⟨T,hT,hk,hq⟩ := (row_spec _ _ nd _ _ qle).mp bits
    have inT {p : ℕ} (hp : p∈T) : (7≤p ∧ p≤763) ∧ p.Prime := by
      simpa [primes] using hT hp
    have inE {p : ℕ} (hp : p∈E) : p=2 ∨ p=3 ∨ p=5 := by simpa [early] using hE hp
    have apart : Disjoint E T := disjoint_left.mpr fun p he ht => by
      have lo := (inT ht).1.1
      rcases inE he with rfl|rfl|rfl <;> omega
    refine ⟨E∪T,?_,?_⟩
    · intro p hp
      rcases mem_union.mp hp with he|ht
      · rcases inE he with rfl|rfl|rfl <;> decide
      · exact (inT ht).2
    · rw [sum_union apart,base_eq hT,hk,hq,total];omega


theorem special_rows (r q : ℕ) (hr : 145≤r ∧ r≤152)
    (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      (rows (340250525752/240) primes (r-97)).testBit q=true ∨
      (rows (340250525752/240) primes (r-81)).testBit q=true ∨
      (2≤q ∧ (rows (340250525752/240) primes (r-145)).testBit (q-2)=true) := by
  let offsets : Finset ℕ := {0,16,81,97,625,641,706,722}
  have off : early.powerset.image (fun E => ∑ p ∈ E,p^4) = offsets := by decide +kernel
  have realize {e : ℕ} (he : e∈offsets) : ∃ E⊆early, ∑ p ∈ E,p^4=e := by
    rw [← off,mem_image] at he
    obtain ⟨E,mem,eq⟩ := he
    exact ⟨E,mem_powerset.mp mem,eq⟩
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,hE,k,u,cap,ub,bit,h⟩
    have m : (∑ p ∈ E,p^4)∈offsets := off ▸ mem_image_of_mem _ (mem_powerset.mpr hE)
    simp only [offsets,mem_insert,mem_singleton] at m
    rcases m with h0|h16|h81|h97|h625|h641|h706|h722
    · exfalso; omega
    · exfalso; omega
    · have uq : u=q := by omega
      have kr : k=r-81 := by omega
      rw [kr,uq] at bit
      exact Or.inr (Or.inl bit)
    · have uq : u=q := by omega
      have kr : k=r-97 := by omega
      rw [kr,uq] at bit
      exact Or.inl bit
    · have uq : u+2=q := by omega
      have kr : k=r-145 := by omega
      have uq' : u=q-2 := by omega
      rw [kr,uq'] at bit
      exact Or.inr (Or.inr ⟨by omega,bit⟩)
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · have mk (e k u : ℕ) (he : e∈offsets) (cap : k≤75)
        (bit : (rows (340250525752/240) primes k).testBit u=true)
        (eq : 240*q+r=e+240*u+k) :
        ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k := by
      obtain ⟨E,hE,es⟩ := realize he
      exact (show ∃ E ⊆ early, ∃ k u : ℕ, k≤75 ∧ u≤340250525752/240 ∧
        (rows (340250525752/240) primes k).testBit u=true ∧ 240*q+r=(∑ p ∈ E,p^4)+240*u+k
        from ⟨E,hE,k,u,cap,by omega,bit,by omega⟩)
    rintro (h|h|⟨hq,h⟩)
    · exact mk 97 _ _ (by decide) (by omega) h (by omega)
    · exact mk 81 _ _ (by decide) (by omega) h (by omega)
    · exact mk 625 _ _ (by decide) (by omega) h (by omega)

end PrimeFourthRows

namespace PrimeFourthUniversal
open Finset PrimeFourthRows
def offsets : List ℕ := [0,16,81,97,625,641,706,722]

def options (r : ℕ) : List (ℕ×ℕ) := (List.range 76).flatMap fun k =>
  (offsets.filter fun e => (e+k)%240=r).map fun e => (k,(e+k)/240)

theorem options_mem {r k h : ℕ} : (k,h)∈options r ↔
    k≤75 ∧ ∃ e∈offsets, (e+k)%240=r ∧ (e+k)/240=h := by
  simp only [options,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,lo,e,⟨off,eq⟩,rfl,e2⟩
    exact ⟨by omega,e,off,eq,e2⟩
  · rintro ⟨lo,e,off,eq,hh⟩
    exact ⟨k,by omega,e,⟨off,eq⟩,rfl,hh⟩

private theorem offset_table : early.powerset.image (fun E => ∑ p∈E,p^4)=offsets.toFinset := by decide +kernel

theorem option_rows {r q : ℕ} (small : r<240) (lim : 240*q+r≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+r) ↔
      ∃ k h, (k,h)∈options r ∧ h≤q ∧ (rows (340250525752/240) primes k).testBit (q-h)=true := by
  rw [rep_iff_rows lim]
  constructor
  · rintro ⟨E,sub,k,u,low,_,bit,eq⟩
    let e:=∑ p∈E,p^4
    have member : e∈offsets.toFinset := offset_table ▸ mem_image_of_mem _ (mem_powerset.mpr sub)
    change 240*q+r=e+240*u+k at eq
    refine ⟨k,(e+k)/240,options_mem.mpr ⟨low,e,List.mem_toFinset.mp member,by omega,rfl⟩,by omega,?_⟩
    rwa [show q-(e+k)/240=u by omega]
  · rintro ⟨k,h,known,lo,bit⟩
    obtain ⟨cap,e,mem,rem,div⟩ := options_mem.mp known
    have member : e∈early.powerset.image (fun E => ∑ p∈E,p^4) := offset_table ▸ List.mem_toFinset.mpr mem
    obtain ⟨E,sel,weight⟩ := mem_image.mp member
    exact ⟨E,mem_powerset.mp sel,k,q-h,cap,by omega,bit,by omega⟩

end PrimeFourthUniversal
namespace PrimeFourthCover
open Finset
open scoped Classical

noncomputable def missed (r : ℕ) : ℕ :=
  ((range (340250525752/240+1)).filter (fun q => 240*q+r≤340250525752 ∧
    0<240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card

end PrimeFourthCover
open Finset
namespace PrimeFourthUniversal
open PrimeFourthCover PrimeFourthRows
open scoped Classical

private theorem opts {r : ℕ} (a : 81≤r) (b : r≤89) :
    options (r+145)=(options r).map (fun z => (z.1,z.2+2)) := by
  have table : ∀ j : Fin 9, options (81+j.val+145)=(options (81+j.val)).map (fun z => (z.1,z.2+2)) := by decide +kernel
  have e : 81+(r-81)=r := by omega
  simpa only [e] using table ⟨r-81,by omega⟩

theorem transfer {r q : ℕ} (a : 81≤r) (b : r≤89) (cap : 240*q+(r+145)≤340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+(r+145)) ↔ 2≤q ∧ OMA.S_oeis_a121571.Rep (240*(q-2)+r) := by
  rw [option_rows (by omega) cap,opts a b,option_rows (by omega) (by omega)]
  constructor
  · rintro ⟨k,s,mem,fit,bit⟩
    obtain ⟨⟨i,h⟩,hi,eq⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨by omega,i,h,hi,by omega,by simpa only [show q-2-h=q-(h+2) by omega] using bit⟩
  · rintro ⟨large,k,h,mem,fit,bit⟩
    refine ⟨k,h+2,List.mem_map.mpr ⟨(k,h),mem,rfl⟩,by omega,?_⟩
    simpa only [show q-(h+2)=q-2-h by omega] using bit

theorem pair_count {r : ℕ} (a : 81≤r) (b : r≤89)
    (edge : ∀ q : ℕ, 240*q+r≤340250525752 → 340250525752<240*(q+2)+(r+145) →
      OMA.S_oeis_a121571.Rep (240*q+r)) : missed (r+145)=missed r+2 := by
  let cut (s : ℕ) := (range (340250525752/240+1)).filter (fun q => 240*q+s≤340250525752 ∧
    0<240*q+s ∧ ¬OMA.S_oeis_a121571.Rep (240*q+s))
  let early : Finset ℕ := {0,1}
  have eq : cut (r+145)=((cut r).image fun q => q+2) ∪ early := by
    ext q
    simp only [cut,mem_filter,mem_range,mem_union,mem_image,early,mem_insert,mem_singleton]
    constructor
    · rintro ⟨bound,max,pos,miss⟩
      by_cases small : q<2
      · exact Or.inr (by omega)
      · left
        refine ⟨q-2,⟨by omega,by omega,by omega,?_⟩,by omega⟩
        intro found
        exact miss ((transfer a b max).mpr ⟨by omega,found⟩)
    · rintro (⟨u,⟨bound,cap,pos,no⟩,rfl⟩|short)
      · have room : 240*(u+2)+(r+145)≤340250525752 := by by_contra! fail;exact no (edge _ cap fail)
        refine ⟨by omega,room,by omega,?_⟩
        intro found
        exact no (by simpa using ((transfer a b room).mp found).2)
      · have ql : q<2 := by omega
        have enough : 240*q+(r+145)≤340250525752 := by omega
        exact ⟨by omega,enough,by omega,fun h => by have := ((transfer a b enough).mp h).1;omega⟩
  have dis : Disjoint ((cut r).image fun q => q+2) early := by
    rw [Finset.disjoint_left]
    intro q seen small
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp seen
    simp [early] at small
  change (cut (r+145)).card=(cut r).card+2
  rw [eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (by intro i j h;exact Nat.add_right_cancel h)]
  rfl
end PrimeFourthUniversal

namespace PrimeFourthUniversal
open Finset PrimeFourthCover
private theorem hit81_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+81) := by
  refine ⟨([2, 7, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 67, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 179, 181, 193, 197, 199, 211, 223, 227, 229, 233, 251, 257, 263, 271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit81_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+81) := by
  refine ⟨([2, 7, 11, 13, 19, 23, 29, 37, 41, 47, 53, 59, 67, 71, 73, 79, 83, 89, 101, 103, 107, 113, 127, 139, 149, 151, 157, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 311, 313, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit82_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+82) := by
  refine ⟨([2, 7, 11, 13, 17, 23, 29, 31, 37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 137, 151, 157, 167, 173, 179, 193, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit82_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+82) := by
  refine ⟨([2, 7, 11, 13, 17, 29, 31, 37, 43, 47, 53, 59, 67, 71, 73, 79, 83, 101, 103, 107, 109, 113, 127, 131, 137, 139, 151, 157, 167, 173, 179, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit83_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+83) := by
  refine ⟨([2, 7, 11, 13, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 223, 229, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit83_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+83) := by
  refine ⟨([2, 7, 11, 13, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 83, 97, 101, 103, 107, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit84_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+84) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 67, 71, 73, 83, 89, 97, 101, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit84_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+84) := by
  refine ⟨([2, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 97, 103, 107, 113, 127, 137, 139, 149, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit85_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+85) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 53, 59, 67, 71, 73, 79, 83, 97, 101, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 281, 283, 293, 307, 311, 313, 317, 331, 337, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit85_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+85) := by
  refine ⟨([2, 7, 11, 13, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit86_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+86) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 97, 101, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 167, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit86_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+86) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97, 101, 103, 107, 109, 113, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 293, 307, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit87_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+87) := by
  refine ⟨([3, 31, 307, 311, 313, 461, 719] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit87_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+87) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 163, 167, 173, 179, 181, 191, 193, 197, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 307, 311, 313, 337, 347, 349, 353, 359, 367, 373, 379, 383, 401, 409, 419] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit88_1417710521 : OMA.S_oeis_a121571.Rep (240*1417710521+88) := by
  refine ⟨([3, 23, 41, 101, 107, 421, 509, 701] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit88_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+88) := by
  refine ⟨([3, 17, 163, 347, 373, 521, 557, 607] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit88_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+88) := by
  refine ⟨([2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 331, 347, 349, 353, 373, 383, 389, 397, 401, 409, 419] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit89_1417710521 : OMA.S_oeis_a121571.Rep (240*1417710521+89) := by
  refine ⟨([3, 19, 29, 191, 379, 433, 443, 521, 643] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit89_1417710522 : OMA.S_oeis_a121571.Rep (240*1417710522+89) := by
  refine ⟨([3, 11, 73, 137, 197, 439, 443, 479, 677] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
private theorem hit89_1417710523 : OMA.S_oeis_a121571.Rep (240*1417710523+89) := by
  refine ⟨([3, 41, 59, 89, 197, 283, 439, 509, 691] : List ℕ).toFinset,?_,?_⟩ <;> decide +kernel
theorem pair81 : missed 226=missed 81+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit81_1417710522
  · exact hit81_1417710523
theorem pair82 : missed 227=missed 82+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit82_1417710522
  · exact hit82_1417710523
theorem pair83 : missed 228=missed 83+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit83_1417710522
  · exact hit83_1417710523
theorem pair84 : missed 229=missed 84+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit84_1417710522
  · exact hit84_1417710523
theorem pair85 : missed 230=missed 85+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit85_1417710522
  · exact hit85_1417710523
theorem pair86 : missed 231=missed 86+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit86_1417710522
  · exact hit86_1417710523
theorem pair87 : missed 232=missed 87+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl
  · exact hit87_1417710522
  · exact hit87_1417710523
theorem pair88 : missed 233=missed 88+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710521 ∨ q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl|rfl
  · exact hit88_1417710521
  · exact hit88_1417710522
  · exact hit88_1417710523
theorem pair89 : missed 234=missed 89+2 := by
  apply pair_count (by decide) (by decide)
  intro q lo hi
  have h : q=1417710521 ∨ q=1417710522 ∨ q=1417710523 := by omega
  rcases h with rfl|rfl|rfl
  · exact hit89_1417710521
  · exact hit89_1417710522
  · exact hit89_1417710523
end PrimeFourthUniversal

open PrimeFourthCover PrimeFourthUniversal
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem edges (r : ℕ) (a : 81≤r) (b : r≤89) (q : ℕ) (lc : 240*q+r≤340250525752) (hc : 340250525752<240*(q+2)+(r+145)) : OMA.S_oeis_a121571.Rep (240*q+r) := by
  interval_cases r
  · have vals : q=1417710522 ∨ q=1417710523 := by omega
    rcases vals with rfl|rfl
    · exact PrimeFourthUniversal.hit81_1417710522
    · exact PrimeFourthUniversal.hit81_1417710523
  · have vals : q=1417710522 ∨ q=1417710523 := by omega
    rcases vals with rfl|rfl
    · exact PrimeFourthUniversal.hit82_1417710522
    · exact PrimeFourthUniversal.hit82_1417710523
  · have vals : q=1417710522 ∨ q=1417710523 := by omega
    rcases vals with rfl|rfl
    · exact PrimeFourthUniversal.hit83_1417710522
    · exact PrimeFourthUniversal.hit83_1417710523
  · have vals : q=1417710522 ∨ q=1417710523 := by omega
    rcases vals with rfl|rfl
    · exact PrimeFourthUniversal.hit84_1417710522
    · exact PrimeFourthUniversal.hit84_1417710523
  · have vals : q=1417710522 ∨ q=1417710523 := by omega
    rcases vals with rfl|rfl
    · exact PrimeFourthUniversal.hit85_1417710522
    · exact PrimeFourthUniversal.hit85_1417710523
  · have vals : q=1417710522 ∨ q=1417710523 := by omega
    rcases vals with rfl|rfl
    · exact PrimeFourthUniversal.hit86_1417710522
    · exact PrimeFourthUniversal.hit86_1417710523
  · have vals : q=1417710522 ∨ q=1417710523 := by omega
    rcases vals with rfl|rfl
    · exact PrimeFourthUniversal.hit87_1417710522
    · exact PrimeFourthUniversal.hit87_1417710523
  · have vals : q=1417710521 ∨ q=1417710522 ∨ q=1417710523 := by omega
    rcases vals with rfl|rfl|rfl
    · exact PrimeFourthUniversal.hit88_1417710521
    · exact PrimeFourthUniversal.hit88_1417710522
    · exact PrimeFourthUniversal.hit88_1417710523
  · have vals : q=1417710521 ∨ q=1417710522 ∨ q=1417710523 := by omega
    rcases vals with rfl|rfl|rfl
    · exact PrimeFourthUniversal.hit89_1417710521
    · exact PrimeFourthUniversal.hit89_1417710522
    · exact PrimeFourthUniversal.hit89_1417710523
private theorem align (f : ℕ → ℕ) (i : ℕ) (h : f ((81+i)+145)=f (81+i)+2) : f (226+i)=f (81+i)+2 := by
  rwa [show 226+i=(81+i)+145 by omega]
private theorem allpairs (i : Fin 9) : missed (226+i.val)=missed (81+i.val)+2 :=
  align missed i.val (pair_count (by omega) (by omega) (edges _ (by omega) (by omega)))
open scoped Classical in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H3 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have same (r : ℕ) : f r=missed r := @scalar r _
  intro i hi
  change f (226+i)=f (81+i)+2
  exact (same _).trans ((allpairs ⟨i,hi⟩).trans (congrArg (·+2) (same _).symm))
