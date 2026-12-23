import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
open scoped BigOperators
open Finset
/- The printed forward 7×7 winning room. Split only on whether tile 35 occupies (5,5) and then whether tile 14 occupies (2,6). Three exact tile/seat invoices imply score ≤57192 for every board in this room; no child lemma, saved winning arrangement or external solver is assumed. The centered divisor method is prior work, including Pavlovsky and Magicalliuning; geometric reductions are due to thehalvo, sbkoth and meishijin10086. -/
namespace SevenRadialMass
def labels (d : ℕ) : Finset (Fin 49) := univ.filter (fun i => d ∣ i.val+1)
def mass (i : Fin 49) : ℤ := (#[49,73,81,97,85,121,91,121,111,125,89,161,85,133,141,145,81,163,85,165,147,133,93,201,85,109,111,157,49,197,49,145,121,105,127,203,49,109,117,189,49,205,49,157,171,117,49,225,91] : Array ℤ)[i.val]?.getD 0
theorem count : ∀ d : Fin 25, (labels d.val).card=49/d.val := by
  dsimp only [labels]; decide +kernel
theorem massExact (i : Fin 49) :
    (∑ d ∈ Icc 1 24, if i ∈ labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)=mass i := by
  have cheap : ∀ j : Fin 49,
      (∑ d ∈ Icc 1 24, if d ∣ j.val+1 then (d.totient:ℤ)*((49/d:ℕ):ℤ) else 0)=mass j := by
    dsimp only [mass]; decide +kernel
  rw [← cheap i]
  apply Finset.sum_congr rfl
  intro d hd
  have le := (Finset.mem_Icc.mp hd).2
  have c : (labels d).card=49/d := count ⟨d,by omega⟩
  rw [c]
  simp only [labels,Finset.mem_filter,Finset.mem_univ,true_and]
end SevenRadialMass



/- Original centered coordinates and row weights used by the registered seven-grid objective. -/
namespace SevenNearOriginalMessages
def x (s:ℕ) : ℤ := ((s/7:ℕ):ℤ)-3
def y (s:ℕ) : ℤ := ((s%7:ℕ):ℤ)-3
def r (s:ℕ) : ℤ := (x s)^2+(y s)^2
def value (a:Array ℤ) (i:ℕ) : ℤ := a[i]?.getD (-10000000)
def W : Array ℤ := #[49,73,81,97,85,121,91,121,111,125,89,161,85,133,141,145,81,163,85,165,147,133,93,201,85,109,111,157,49,197,49,145,121,105,127,203,49,109,117,189,49,205,49,157,171,117,49,225,91]
abbrev Cell := Fin 49
def st (d:ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def trueCost (q:Cell→Cell) (d:ℕ) : ℤ := (d.totient:ℤ)*
    ((∑ i ∈ st d, x (q i).val)^2+(∑ i ∈ st d, y (q i).val)^2)
def gross (q:Cell→Cell) : ℤ := ∑ i, value W i.val*r (q i).val
def trueScore (q:Cell→Cell) : ℤ := gross q - ∑ d ∈ Icc 1 24, trueCost q d
end SevenNearOriginalMessages




/- The statement uses doubled centered coordinates; relate them to the integer invoice. -/
open scoped BigOperators
open Finset
namespace SevenMixedOriginalObjective
abbrev C := Fin 7 × Fin 7
abbrev I := Fin 49
def px (s:C) : ℤ := 2*(s.1.val:ℤ)-6
def py (s:C) : ℤ := 2*(s.2.val:ℤ)-6
def radial (s:C) : ℤ := px s ^ 2 + py s ^ 2
def antiDist (a b:C) : ℤ := (px a+px b)^2+(py a+py b)^2
def registered (g:I→C) : ℤ :=
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7:ℤ)-1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7:ℤ)-1)
  ∑ d ∈ Icc 1 (49/2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient:ℤ) * ((s.card:ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
       (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)

end SevenMixedOriginalObjective

open scoped BigOperators
open Finset
namespace SevenOneOriginalBoard
open SevenNearOriginalMessages
abbrev Q := Fin 49
abbrev C := Fin 7 × Fin 7
def idx (s:C) : Q := ⟨7*s.1.val+s.2.val,by have := s.1.isLt; have := s.2.isLt; omega⟩
theorem idxSep : ∀ a b:C, idx a=idx b → a=b := by
  rintro ⟨a,b⟩ ⟨c,d⟩ same
  have num : 7*a.val+b.val=7*c.val+d.val := congrArg Fin.val same
  have hb:=b.isLt
  have hd:=d.isLt
  have h1:a.val=c.val := by omega
  have h2:b.val=d.val := by omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
theorem activeWeight (i:Q) : (∑ d ∈ Icc 1 24,
    if i∈st d then (d.totient:ℤ)*((st d).card:ℤ) else 0) = value W i.val := by
  have tab : ∀ j : Q, SevenRadialMass.mass j = value W j.val := by decide +kernel
  exact (SevenRadialMass.massExact i).trans (tab i)
theorem expanded (q:Q→Q) : gross q =
    ∑ d ∈ Icc 1 24, (d.totient:ℤ)*((st d).card:ℤ)*(∑ i ∈ st d, r (q i).val) := by
  unfold gross
  simp only [←activeWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  rw [show st d = univ.filter (fun i => i∈st d) by ext; simp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases H:i∈st d <;> simp [H]

theorem scale (g:Q→C) : SevenMixedOriginalObjective.registered g =
    4*trueScore (fun i => idx (g i)) := by
  let q := fun i => idx (g i)
  have ex : ∀ s:C, SevenMixedOriginalObjective.px s = 2*x (idx s).val := by decide +kernel
  have ey : ∀ s:C, SevenMixedOriginalObjective.py s = 2*y (idx s).val := by decide +kernel
  have er : ∀ s:C, (SevenMixedOriginalObjective.px s)^2+(SevenMixedOriginalObjective.py s)^2=4*r (idx s).val := by decide +kernel
  change (∑ d ∈ Icc 1 24, (d.totient:ℤ)*(((st d).card:ℤ)*
      (∑ i ∈ st d, ((SevenMixedOriginalObjective.px (g i))^2+(SevenMixedOriginalObjective.py (g i))^2))-
      (∑ i ∈ st d, SevenMixedOriginalObjective.px (g i))^2-
      (∑ i ∈ st d, SevenMixedOriginalObjective.py (g i))^2)) = 4*trueScore q
  rw [trueScore,expanded,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [er]
  simp only [ex,ey,←Finset.mul_sum,trueCost,q]
  ring

end SevenOneOriginalBoard

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace ClosedPhysicalRoom

abbrev C := Fin 49
abbrev M := C → List C
def xc (s:C) : ℤ := x s.val
def yc (s:C) : ℤ := y s.val
theorem seatRange : ∀ s:C, (-3:ℤ) ≤ xc s ∧ xc s ≤ 3 ∧ (-3:ℤ) ≤ yc s ∧ yc s ≤ 3 := by decide +kernel
theorem inRange (q : C → C) (L : List C) :
    -(3:ℤ)*(L.length:ℤ) ≤ (L.map (fun i => xc (q i))).sum ∧
    (L.map (fun i => xc (q i))).sum ≤ 3*(L.length:ℤ) ∧
    -(3:ℤ)*(L.length:ℤ) ≤ (L.map (fun i => yc (q i))).sum ∧
    (L.map (fun i => yc (q i))).sum ≤ 3*(L.length:ℤ) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rcases ih with ⟨a,b,c,d⟩
    rcases seatRange (q i) with ⟨ax,bx,ay,by'⟩
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def sqFloor (lo hi:ℤ) := if 0<lo then lo^2 else if hi<0 then hi^2 else 0
theorem sqFloorValid {lo hi z:ℤ} (le:lo≤z) (ge:z≤hi) : sqFloor lo hi ≤ z^2 := by
  unfold sqFloor
  split_ifs with h0 h1
  · have a:0≤z-lo:=by omega
    have b:0≤z+lo:=by omega
    nlinarith [mul_nonneg a b]
  · have a:0≤hi-z:=by omega
    have b:0≤-hi-z:=by omega
    nlinarith [mul_nonneg a b]
  · exact sq_nonneg z
def earlyFloor (p x y cash:ℤ) (n:ℕ) : ℤ :=
 cash+p*(sqFloor (x-3*(n:ℤ)) (x+3*(n:ℤ)) + sqFloor (y-3*(n:ℤ)) (y+3*(n:ℤ)))
def test (allowed:M) (fee:C→C→ℤ) (p cut:ℤ) : List C → List C → ℤ → ℤ → ℤ → Bool
 | [],_,x,y,c => decide (cut≤c+p*(x^2+y^2))
 | i::js,occupied,x,y,c =>
   if cut≤earlyFloor p x y c (i::js).length then true
   else (allowed i).all fun s => decide (s∈occupied) ||
      test allowed fee p cut js (s::occupied) (x+xc s) (y+yc s) (c+fee i s)
theorem priceOfBoard (allowed:M) (fee:C→C→ℤ) (p cut:ℤ)
    (q:Equiv.Perm C) (fit:∀i,q i∈allowed i) (hp:0≤p) (hn:∀ i s,s∈allowed i → 0≤fee i s)
    (js occupied:List C) (x y c:ℤ) (uniq:js.Nodup) (fresh:∀j∈js,q j∉occupied)
    (verified:test allowed fee p cut js occupied x y c=true) :
    cut ≤ c+(js.map (fun i => fee i (q i))).sum +
      p*((x+(js.map (fun i => xc (q i))).sum)^2+(y+(js.map (fun i => yc (q i))).sum)^2) := by
  induction js generalizing occupied x y c with
  | nil => simpa [test] using verified
  | cons i js ih =>
    by_cases clear : cut≤earlyFloor p x y c (i::js).length
    · rcases inRange q (i::js) with ⟨hx0,hx1,hy0,hy1⟩
      have A:=sqFloorValid (lo:=x-3*((i::js).length:ℤ)) (hi:=x+3*((i::js).length:ℤ)) (z:=x+((i::js).map (fun n => xc (q n))).sum) (by linarith) (by linarith)
      have B:=sqFloorValid (lo:=y-3*((i::js).length:ℤ)) (hi:=y+3*((i::js).length:ℤ)) (z:=y+((i::js).map (fun n => yc (q n))).sum) (by linarith) (by linarith)
      have E:=mul_le_mul_of_nonneg_left (add_le_add A B) hp
      have bill : 0 ≤ ((i::js).map (fun n => fee n (q n))).sum := by
        apply List.sum_nonneg
        intro a ha
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
        exact hn j (q j) (fit j)
      unfold earlyFloor at clear
      linarith
    · simp only [test,if_neg clear] at verified
      have lead := List.all_eq_true.mp verified (q i) (fit i)
      have unseen := fresh i (by simp)
      simp only [decide_eq_false unseen,Bool.false_or] at lead
      have nd := List.nodup_cons.mp uniq
      have rest : ∀j∈js,q j∉q i::occupied := by
        intro j hj hq
        rcases List.mem_cons.mp hq with same|old
        · exact nd.1 (q.injective same ▸ hj)
        · exact fresh j (by simp [hj]) old
      have H := ih (q i::occupied) (x+xc (q i)) (y+yc (q i)) (c+fee i (q i)) nd.2 rest lead
      simpa only [List.map_cons,List.sum_cons,add_assoc] using H

def charge (fee:ℕ→C→C→ℤ) (d:ℕ) (q:Equiv.Perm C) := ∑i∈st d,fee d i (q i)
theorem physicalClub (allowed:M) (fee:ℕ→C→C→ℤ) (d:ℕ) (cut:ℤ) (q:Equiv.Perm C)
    (fit:∀ i,q i∈allowed i) (L:List C) (nd:L.Nodup) (members:L.toFinset=st d)
    (hn:∀ i s,s∈allowed i → 0≤fee d i s)
    (check:test allowed (fee d) (16*(d.totient:ℤ)) cut L [] 0 0 0=true) :
    cut ≤ charge fee d q + 16*trueCost q d := by
  have raw:=priceOfBoard allowed (fee d) (16*(d.totient:ℤ)) cut q fit (by positivity) hn
    L [] 0 0 0 nd (by simp) check
  have sums (f:C→ℤ) : (L.map f).sum=∑i∈st d,f i := by
    rw [←members,List.sum_toFinset f nd]
  simp only [sums,zero_add] at raw
  simpa only [charge,trueCost,xc,yc,mul_assoc] using raw

def cellPay (fee:ℕ→C→C→ℤ) (i s:C) : ℤ := ∑d∈Icc 1 24,if i∈st d then fee d i s else 0
theorem addAll (allowed:M) (fee:ℕ→C→C→ℤ) (floor:ℕ→ℤ) (row col:C→ℤ)
    (q:Equiv.Perm C) (fit:∀i,q i∈allowed i)
    (all:∀d∈Icc 1 24,floor d≤charge fee d q+16*trueCost q d)
    (each:∀i s,s∈allowed i → 16*value W i.val*r s.val+cellPay fee i s≤row i+col s)
    (last:(∑i,row i)+(∑s,col s)-(∑d∈Icc 1 24,floor d)<16*(57192+1:ℤ)) :
    trueScore q ≤ 57192 := by
  have A:=Finset.sum_le_sum (s:=Icc 1 24) (fun d hd => all d hd)
  have B:=Finset.sum_le_sum (s:=univ) (fun i _ => each i (q i) (fit i))
  have C0 : (∑i,col (q i))=∑i,col i:=Equiv.sum_comp q col
  have R : (∑i:C,16*value W i.val*r (q i).val)=16*gross q := by
    simp only [gross,Finset.mul_sum,mul_assoc]
  have F : (∑i,cellPay fee i (q i))=∑d∈Icc 1 24,charge fee d q := by
    simp only [cellPay,charge,st,Finset.sum_filter,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Finset.sum_comm
  simp only [Finset.sum_add_distrib,C0,R,F] at B
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at A
  unfold trueScore
  omega

theorem linearNonneg (s t:ℤ) (minor: -32 ≤ s ∧ s ≤ 32) : 0≤32*t^2-s*t := by
  rcases minor with ⟨a,b⟩
  rcases lt_trichotomy t 0 with lt|eq|gt
  · have h:32*t-s≤0:=by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h lt.le]
  · subst t; norm_num
  · have h:0≤32*t-s:=by omega
    nlinarith [mul_nonneg h gt.le]
end ClosedPhysicalRoom


open Finset SevenNearOriginalMessages
namespace FinalWinningRoom
open ClosedPhysicalRoom SevenNearOriginalMessages
theorem axisCost (p a k t:ℤ) (hp:0≤p) (lo:p*(2*k-1)≤a) (hi:a≤p*(2*k+1)) : p*k^2-a*k ≤ p*t^2-a*t := by
  rcases lt_trichotomy t k with lt|eq|gt
  · have tk:t≤k-1:=by omega
    have m:p*(t+k)≤p*(2*k-1):=mul_le_mul_of_nonneg_left (by omega) hp
    have z:=mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lt.le) (sub_nonpos.mpr (le_trans m lo))
    nlinarith only [z]
  · subst t; rfl
  · have tk:k+1≤t:=by omega
    have m:p*(2*k+1)≤p*(t+k):=mul_le_mul_of_nonneg_left (by omega) hp
    have z:=mul_nonneg (sub_nonneg.mpr gt.le) (sub_nonneg.mpr (le_trans hi m))
    nlinarith only [z]
end FinalWinningRoom
namespace ChartMiss35
open ClosedPhysicalRoom FinalWinningRoom SevenNearOriginalMessages
def freeSeats : List Cell := [8,9,10,11,12,15,16,17,18,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,45,46]
def limitedSeats : List Cell := [8,9,10,11,12,15,16,17,18,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,45,46]
def expected (i:Cell) : List Cell := if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [35] else if i=17 then [43] else if i=44 then [7] else if i=19 then [47] else if i=29 then [13] else if i=39 then [1] else if i=20 then [5] else if i=27 then [2] else if i=43 then [41] else if i=21 then [14] else if i=32 then [3] else if i=5 then [4] else if i=14 then [44] else if i=7 then [21] else if i=34 then limitedSeats else freeSeats
theorem enter (q:Equiv.Perm Cell) (h47:q 47=0) (h23:q 23=48) (h35:q 35=6) (h41:q 41=42) (h11:q 11=35) (h17:q 17=43) (h44:q 44=7) (h19:q 19=47) (h29:q 29=13) (h39:q 39=1) (h20:q 20=5) (h27:q 27=2) (h43:q 43=41) (h21:q 21=14) (h32:q 32=3) (h5:q 5=4) (h14:q 14=44) (h7:q 7=21) (n34:q 34≠40) : ∀i,q i∈expected i:=by
 intro i
 unfold expected
 by_cases e47:i=47
 · subst i;change q 47∈([0]:List Cell);exact List.mem_singleton.mpr h47
 simp only [if_neg e47]
 by_cases e23:i=23
 · subst i;change q 23∈([48]:List Cell);exact List.mem_singleton.mpr h23
 simp only [if_neg e23]
 by_cases e35:i=35
 · subst i;change q 35∈([6]:List Cell);exact List.mem_singleton.mpr h35
 simp only [if_neg e35]
 by_cases e41:i=41
 · subst i;change q 41∈([42]:List Cell);exact List.mem_singleton.mpr h41
 simp only [if_neg e41]
 by_cases e11:i=11
 · subst i;change q 11∈([35]:List Cell);exact List.mem_singleton.mpr h11
 simp only [if_neg e11]
 by_cases e17:i=17
 · subst i;change q 17∈([43]:List Cell);exact List.mem_singleton.mpr h17
 simp only [if_neg e17]
 by_cases e44:i=44
 · subst i;change q 44∈([7]:List Cell);exact List.mem_singleton.mpr h44
 simp only [if_neg e44]
 by_cases e19:i=19
 · subst i;change q 19∈([47]:List Cell);exact List.mem_singleton.mpr h19
 simp only [if_neg e19]
 by_cases e29:i=29
 · subst i;change q 29∈([13]:List Cell);exact List.mem_singleton.mpr h29
 simp only [if_neg e29]
 by_cases e39:i=39
 · subst i;change q 39∈([1]:List Cell);exact List.mem_singleton.mpr h39
 simp only [if_neg e39]
 by_cases e20:i=20
 · subst i;change q 20∈([5]:List Cell);exact List.mem_singleton.mpr h20
 simp only [if_neg e20]
 by_cases e27:i=27
 · subst i;change q 27∈([2]:List Cell);exact List.mem_singleton.mpr h27
 simp only [if_neg e27]
 by_cases e43:i=43
 · subst i;change q 43∈([41]:List Cell);exact List.mem_singleton.mpr h43
 simp only [if_neg e43]
 by_cases e21:i=21
 · subst i;change q 21∈([14]:List Cell);exact List.mem_singleton.mpr h21
 simp only [if_neg e21]
 by_cases e32:i=32
 · subst i;change q 32∈([3]:List Cell);exact List.mem_singleton.mpr h32
 simp only [if_neg e32]
 by_cases e5:i=5
 · subst i;change q 5∈([4]:List Cell);exact List.mem_singleton.mpr h5
 simp only [if_neg e5]
 by_cases e14:i=14
 · subst i;change q 14∈([44]:List Cell);exact List.mem_singleton.mpr h14
 simp only [if_neg e14]
 by_cases e7:i=7
 · subst i;change q 7∈([21]:List Cell);exact List.mem_singleton.mpr h7
 simp only [if_neg e7]
 have vacant:q i∉([0,48,6,42,35,43,7,47,13,1,5,2,41,14,3,4,44,21]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with z47|z23|z35|z41|z11|z17|z44|z19|z29|z39|z20|z27|z43|z21|z32|z5|z14|z7
  · exact e47 (q.injective (z47.trans h47.symm))
  · exact e23 (q.injective (z23.trans h23.symm))
  · exact e35 (q.injective (z35.trans h35.symm))
  · exact e41 (q.injective (z41.trans h41.symm))
  · exact e11 (q.injective (z11.trans h11.symm))
  · exact e17 (q.injective (z17.trans h17.symm))
  · exact e44 (q.injective (z44.trans h44.symm))
  · exact e19 (q.injective (z19.trans h19.symm))
  · exact e29 (q.injective (z29.trans h29.symm))
  · exact e39 (q.injective (z39.trans h39.symm))
  · exact e20 (q.injective (z20.trans h20.symm))
  · exact e27 (q.injective (z27.trans h27.symm))
  · exact e43 (q.injective (z43.trans h43.symm))
  · exact e21 (q.injective (z21.trans h21.symm))
  · exact e32 (q.injective (z32.trans h32.symm))
  · exact e5 (q.injective (z5.trans h5.symm))
  · exact e14 (q.injective (z14.trans h14.symm))
  · exact e7 (q.injective (z7.trans h7.symm))
 have av : ∀s:Cell,s∉([0,48,6,42,35,43,7,47,13,1,5,2,41,14,3,4,44,21]:List Cell) → s∈freeSeats:=by decide +kernel
 by_cases n:i=34
 · subst i
   simp only [if_pos rfl]
   have allowedSeat : ∀s:Cell,s∉([0,48,6,42,35,43,7,47,13,1,5,2,41,14,3,4,44,21]:List Cell) → s≠40 → s∈limitedSeats:=by decide +kernel
   exact allowedSeat (q 34) vacant n34
 simp only [if_neg n]
 exact av (q i) vacant
def f3r2 : Array ℤ := #[0,0,0,0,0,0,0,0,160,160,0,160,160,0,0,160,64,160,64,160,160,0,128,160,160,160,64,160,160,160,64,160,64,160,160,0,160,160,160,160,160,0,0,0,0,160,160,0,0]
def f3r8 : Array ℤ := #[0,0,0,0,0,0,0,0,160,160,160,160,0,0,0,160,160,160,160,160,160,0,160,160,160,160,160,128,160,160,160,160,160,160,160,0,64,160,160,160,160,0,0,0,0,128,160,0,0]
def f3r26 : Array ℤ := #[0,0,0,0,0,0,0,0,160,160,160,160,0,0,0,160,160,160,160,160,160,0,160,160,160,160,160,128,160,160,160,160,160,160,160,0,64,160,160,160,160,0,0,0,0,128,160,0,0]
def f3r38 : Array ℤ := #[0,0,0,0,0,0,0,0,0,256,256,256,96,0,0,256,256,256,256,256,160,0,256,256,256,256,256,192,64,256,256,256,256,256,192,0,160,256,256,256,224,0,0,0,0,192,256,0,0]
def f4r3 : Array ℤ := #[0,0,0,0,0,0,0,0,160,64,64,0,160,0,0,128,160,160,160,0,160,0,160,160,160,160,128,160,160,128,160,160,160,0,160,0,160,128,160,64,160,0,0,0,0,160,160,0,0]
def f4r15 : Array ℤ := #[0,0,0,0,0,0,0,0,192,192,192,192,192,0,0,192,192,192,192,192,0,0,192,192,192,192,192,128,192,192,192,192,192,192,0,0,192,192,192,192,192,0,0,0,0,192,64,0,0]
def f4r31 : Array ℤ := #[0,0,0,0,0,0,0,0,192,192,192,192,192,0,0,192,192,192,192,192,0,0,192,192,192,192,192,128,192,192,192,192,192,192,0,0,192,192,192,192,192,0,0,0,0,192,64,0,0]
def f5r4 : Array ℤ := #[0,0,0,0,0,0,0,0,320,192,0,128,320,0,0,256,192,320,192,128,320,0,128,320,320,320,64,320,320,256,192,320,192,128,320,0,320,256,288,192,320,0,0,0,0,320,320,0,0]
def f5r9 : Array ℤ := #[0,0,0,0,0,0,0,0,448,448,448,448,448,0,0,448,448,448,448,448,448,0,448,448,448,448,448,448,0,448,448,448,448,448,448,0,64,448,448,448,448,0,0,0,0,448,448,0,0]
def f5r24 : Array ℤ := #[0,0,0,0,0,0,0,0,320,192,0,128,320,0,0,256,192,320,192,128,320,0,128,320,320,320,64,320,320,256,192,320,192,128,320,0,320,256,288,192,320,0,0,0,0,320,320,0,0]
def f5r34 : Array ℤ := #[0,0,0,0,0,0,0,0,192,384,384,384,192,0,0,384,384,384,384,384,256,0,384,384,384,384,384,320,0,384,384,384,384,384,320,0,0,384,384,384,0,0,0,0,0,192,384,0,0]
def f7r6 : Array ℤ := #[0,0,0,0,0,0,0,0,256,96,0,32,256,0,0,160,256,256,256,32,256,0,128,256,256,256,64,256,256,160,256,256,256,32,256,0,256,160,256,96,256,0,0,0,0,256,256,0,0]
def f7r13 : Array ℤ := #[0,0,0,0,0,0,0,0,320,320,320,320,320,0,0,320,320,320,320,320,0,0,320,320,320,320,320,32,320,320,320,320,320,320,0,0,320,320,320,320,320,0,0,0,0,320,320,0,0]
def f7r34 : Array ℤ := #[0,0,0,0,0,0,0,0,128,320,320,320,0,0,0,320,320,320,320,320,64,0,320,320,320,320,320,32,192,320,320,320,320,320,0,0,320,320,320,320,0,0,0,0,0,224,256,0,0]
def f7r48 : Array ℤ := #[0,0,0,0,0,0,0,0,256,96,0,32,256,0,0,160,256,256,256,32,256,0,128,256,256,256,64,256,256,160,256,256,256,32,256,0,256,160,256,96,256,0,0,0,0,256,256,0,0]
def f8r15 : Array ℤ := #[0,0,0,0,0,0,0,0,0,5664,1024,1472,1792,0,0,448,7904,1344,7392,1984,2176,0,768,8800,10208,8544,2048,2240,384,4448,6880,8288,6880,2112,2176,0,1024,3936,1792,1984,2240,0,0,0,0,1728,1920,0,0]
def f8r31 : Array ℤ := #[0,0,0,0,0,0,0,0,3968,5280,5664,4448,1408,0,0,64,512,832,7008,1600,1792,0,384,832,1152,8160,4704,1856,0,576,6496,7904,6496,3680,1792,0,640,1088,1408,3488,1664,0,0,0,0,1344,1536,0,0]
def f9r8 : Array ℤ := #[0,0,0,0,0,0,0,0,0,512,384,448,224,0,0,576,704,2752,704,448,704,0,384,2752,768,2752,384,512,576,576,704,2752,1760,448,704,0,288,576,384,512,0,0,0,0,0,576,1024,0,0]
def f9r26 : Array ℤ := #[0,0,0,0,0,0,0,0,64,384,384,320,96,0,0,448,1632,2624,576,320,576,0,384,2624,768,2624,384,384,448,448,576,2624,1632,320,576,0,160,448,384,384,0,0,0,0,0,448,896,0,0]
def f10r9 : Array ℤ := #[0,0,0,0,0,0,0,0,1792,1600,1280,832,256,0,0,2240,2048,1728,1280,704,0,0,2560,2368,2048,1600,1024,320,2816,2752,2560,2240,1792,1216,512,0,2816,2624,2304,1856,1280,0,0,0,0,2240,1792,0,0]
def f11r10 : Array ℤ := #[0,0,0,0,0,0,0,0,0,480,640,480,0,0,0,1120,1600,1760,1600,1120,320,0,1920,2400,2560,2400,1920,1120,1600,2400,2880,3040,2880,2400,1600,0,2560,3040,3200,3040,2560,0,0,0,0,3040,2880,0,0]
def f13r12 : Array ℤ := #[0,0,0,0,0,0,0,0,480,192,0,128,480,0,0,256,192,480,192,128,480,0,128,480,480,480,64,480,480,256,192,480,192,128,480,0,480,256,288,192,480,0,0,0,0,480,480,0,0]
def f13r25 : Array ℤ := #[0,0,0,0,0,0,0,0,128,352,544,288,0,0,0,416,608,608,608,288,608,0,608,608,608,608,608,448,576,416,608,608,608,288,608,0,128,416,608,352,64,0,0,0,0,512,608,0,0]
def f13r38 : Array ℤ := #[0,0,0,0,0,0,0,0,288,544,544,544,64,0,0,544,544,544,544,544,448,0,544,544,544,544,544,288,416,544,544,544,544,544,416,0,128,544,544,544,0,0,0,0,0,352,544,0,0]
def f14r13 : Array ℤ := #[0,0,0,0,0,0,0,0,960,2016,2880,3552,4032,0,0,1248,2304,3168,3840,4320,4608,0,1344,2400,3264,3936,4416,4704,0,1248,2304,3168,3840,4320,4608,0,960,2016,2880,3552,4032,0,0,0,0,2400,3072,0,0]
def f16r15 : Array ℤ := #[0,0,0,0,0,0,0,0,0,640,6048,4768,1536,0,0,5920,1280,9376,1792,4256,1792,0,6432,1920,2048,2176,2048,1920,3264,1920,2304,2432,2304,4128,1792,0,2048,2432,5568,4320,2048,0,0,0,0,2432,2304,0,0]
def f16r31 : Array ℤ := #[0,0,0,0,0,0,0,0,0,640,1024,1408,2432,0,0,5920,8288,9504,1792,4256,1792,0,6432,9504,2048,2176,2048,1920,1280,5408,2304,2432,2304,2176,1792,0,3328,4896,2560,2432,2048,0,0,0,0,2432,2304,0,0]
def f17r16 : Array ℤ := #[0,0,0,0,0,0,0,0,576,320,64,256,1312,0,0,384,128,640,128,256,0,0,128,640,1152,640,128,2208,2784,384,128,640,128,256,2912,0,1440,384,352,320,1376,0,0,0,0,2272,3232,0,0]
def f17r33 : Array ℤ := #[0,0,0,0,0,0,0,0,288,320,448,256,0,0,0,384,512,256,1280,256,0,0,576,2176,3072,2176,512,672,864,384,512,2176,1280,256,992,0,288,384,736,320,64,0,0,0,0,736,1312,0,0]
def f19r18 : Array ℤ := #[0,0,0,0,0,0,0,0,864,576,384,512,1376,0,0,640,352,0,576,512,2848,0,512,1152,1728,1152,448,64,352,640,576,96,576,512,2848,0,1504,640,672,576,1440,0,0,0,0,2272,3168,0,0]
def f19r37 : Array ℤ := #[0,0,0,0,0,0,0,0,128,352,544,288,0,0,0,416,1504,2464,1504,288,704,0,576,2464,3424,2464,416,448,576,416,1504,2464,1504,288,704,0,128,416,640,352,64,0,0,0,0,512,64,0,0]
def f23r22 : Array ℤ := #[0,0,0,0,0,0,0,0,1632,1088,1024,1024,1504,0,0,1088,1472,2176,672,1024,2720,0,1152,2176,2880,0,672,1024,2592,1152,1472,128,1472,1024,2720,0,1632,1152,1312,1024,1376,0,0,0,0,2272,3040,0,0]
def f23r45 : Array ℤ := #[0,0,0,0,0,0,0,0,128,736,1024,672,0,0,0,800,2272,3360,2272,672,448,0,1184,3360,3360,3360,1120,0,128,800,2272,3360,2272,672,448,0,128,800,1344,736,64,0,0,0,0,128,768,0,0]
def ticket (d:ℕ) (i s:C) : ℤ :=
 match d with
 | 3 => match i.val with
   | 2 => (f3r2[s.val]?).getD 0
   | 8 => (f3r8[s.val]?).getD 0
   | 26 => (f3r26[s.val]?).getD 0
   | 38 => (f3r38[s.val]?).getD 0
   | _ => 0
 | 4 => match i.val with
   | 3 => (f4r3[s.val]?).getD 0
   | 15 => (f4r15[s.val]?).getD 0
   | 31 => (f4r31[s.val]?).getD 0
   | _ => 0
 | 5 => match i.val with
   | 4 => (f5r4[s.val]?).getD 0
   | 9 => (f5r9[s.val]?).getD 0
   | 24 => (f5r24[s.val]?).getD 0
   | 34 => (f5r34[s.val]?).getD 0
   | _ => 0
 | 7 => match i.val with
   | 6 => (f7r6[s.val]?).getD 0
   | 13 => (f7r13[s.val]?).getD 0
   | 34 => (f7r34[s.val]?).getD 0
   | 48 => (f7r48[s.val]?).getD 0
   | _ => 0
 | 8 => match i.val with
   | 15 => (f8r15[s.val]?).getD 0
   | 31 => (f8r31[s.val]?).getD 0
   | _ => 0
 | 9 => match i.val with
   | 8 => (f9r8[s.val]?).getD 0
   | 26 => (f9r26[s.val]?).getD 0
   | _ => 0
 | 10 => match i.val with
   | 9 => (f10r9[s.val]?).getD 0
   | _ => 0
 | 11 => match i.val with
   | 10 => (f11r10[s.val]?).getD 0
   | _ => 0
 | 13 => match i.val with
   | 12 => (f13r12[s.val]?).getD 0
   | 25 => (f13r25[s.val]?).getD 0
   | 38 => (f13r38[s.val]?).getD 0
   | _ => 0
 | 14 => match i.val with
   | 13 => (f14r13[s.val]?).getD 0
   | _ => 0
 | 16 => match i.val with
   | 15 => (f16r15[s.val]?).getD 0
   | 31 => (f16r31[s.val]?).getD 0
   | _ => 0
 | 17 => match i.val with
   | 16 => (f17r16[s.val]?).getD 0
   | 33 => (f17r33[s.val]?).getD 0
   | _ => 0
 | 19 => match i.val with
   | 18 => (f19r18[s.val]?).getD 0
   | 37 => (f19r37[s.val]?).getD 0
   | _ => 0
 | 23 => match i.val with
   | 22 => (f23r22[s.val]?).getD 0
   | 45 => (f23r45[s.val]?).getD 0
   | _ => 0
 | _ => 0
def floorTable : Array ℤ := #[0,0,0,384,256,448,32,416,3840,768,2880,3200,64,608,4800,256,4352,640,96,928,0,192,160,1504,0]
def rows : Array ℤ := #[-163040,-162272,-161952,-160864,-161696,19360,-161312,17424,-159136,-154816,-158528,33488,-161696,-151872,22560,-150592,-161888,33904,-161312,34320,30576,21280,-160160,57888,-161696,-159616,-159264,25120,-163040,40976,-163040,-150976,17424,-159968,-157120,58464,-163040,-159616,-158432,39312,-163040,59040,-163040,32656,35568,-158592,-163040,64800,-161312]
def chairs : Array ℤ := #[0,0,0,0,0,0,0,0,173696,168688,167136,168624,173568,0,0,168752,164608,163824,164608,168624,177760,0,167264,163824,163040,163824,167200,175760,177632,168752,164608,163824,164608,168624,177760,0,173696,168752,167424,168688,173632,0,0,0,0,175824,178080,0,0]
def minimum (d:ℕ) : ℤ := (floorTable[d]?).getD 0
def paidRow (i:C) : ℤ := (rows[i.val]?).getD 0
def paidSeat (s:C) : ℤ := (chairs[s.val]?).getD 0
theorem local1 (q:Equiv.Perm C) : minimum 1 ≤ charge ticket 1 q + 16*trueCost q 1 := by
  have t : minimum 1=0:=by decide +kernel
  rw [t]
  simp only [charge,ticket,Finset.sum_const_zero,zero_add]
  unfold trueCost
  positivity
theorem local2 (q:Equiv.Perm C) : minimum 2 ≤ charge ticket 2 q + 16*trueCost q 2 := by
  have t : minimum 2=0:=by decide +kernel
  rw [t]
  simp only [charge,ticket,Finset.sum_const_zero,zero_add]
  unfold trueCost
  positivity
def seq3 : List C := [5,11,14,17,20,23,29,32,35,41,44,47,8,38,26,2]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest3 : test expected (ticket 3) (16*((3:ℕ).totient:ℤ)) (minimum 3) seq3 [] 0 0 0=true := by decide +kernel
theorem local3 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 3≤charge ticket 3 q+16*trueCost q 3 := by
  apply physicalClub expected ticket 3 (minimum 3) q ok seq3 (by decide +kernel) (by decide +kernel) _ trueTest3
  have nn : ∀ i s:C,0≤ticket 3 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq4 : List C := [7,11,19,23,27,35,39,43,47,15,31,3]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest4 : test expected (ticket 4) (16*((4:ℕ).totient:ℤ)) (minimum 4) seq4 [] 0 0 0=true := by decide +kernel
theorem local4 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 4≤charge ticket 4 q+16*trueCost q 4 := by
  apply physicalClub expected ticket 4 (minimum 4) q ok seq4 (by decide +kernel) (by decide +kernel) _ trueTest4
  have nn : ∀ i s:C,0≤ticket 4 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq5 : List C := [14,19,29,39,44,9,34,4,24]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest5 : test expected (ticket 5) (16*((5:ℕ).totient:ℤ)) (minimum 5) seq5 [] 0 0 0=true := by decide +kernel
theorem local5 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 5≤charge ticket 5 q+16*trueCost q 5 := by
  apply physicalClub expected ticket 5 (minimum 5) q ok seq5 (by decide +kernel) (by decide +kernel) _ trueTest5
  have nn : ∀ i s:C,0≤ticket 5 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq6 : List C := [5,11,17,23,29,35,41,47]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest6 : test expected (ticket 6) (16*((6:ℕ).totient:ℤ)) (minimum 6) seq6 [] 0 0 0=true := by decide +kernel
theorem local6 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 6≤charge ticket 6 q+16*trueCost q 6 := by
  apply physicalClub expected ticket 6 (minimum 6) q ok seq6 (by decide +kernel) (by decide +kernel) _ trueTest6
  have nn : ∀ i s:C,0≤ticket 6 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq7 : List C := [20,27,41,34,13,6,48]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest7 : test expected (ticket 7) (16*((7:ℕ).totient:ℤ)) (minimum 7) seq7 [] 0 0 0=true := by decide +kernel
theorem local7 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 7≤charge ticket 7 q+16*trueCost q 7 := by
  apply physicalClub expected ticket 7 (minimum 7) q ok seq7 (by decide +kernel) (by decide +kernel) _ trueTest7
  have nn : ∀ i s:C,0≤ticket 7 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq8 : List C := [7,23,39,47,15,31]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest8 : test expected (ticket 8) (16*((8:ℕ).totient:ℤ)) (minimum 8) seq8 [] 0 0 0=true := by decide +kernel
theorem local8 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 8≤charge ticket 8 q+16*trueCost q 8 := by
  apply physicalClub expected ticket 8 (minimum 8) q ok seq8 (by decide +kernel) (by decide +kernel) _ trueTest8
  have nn : ∀ i s:C,0≤ticket 8 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq9 : List C := [17,35,44,26,8]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest9 : test expected (ticket 9) (16*((9:ℕ).totient:ℤ)) (minimum 9) seq9 [] 0 0 0=true := by decide +kernel
theorem local9 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 9≤charge ticket 9 q+16*trueCost q 9 := by
  apply physicalClub expected ticket 9 (minimum 9) q ok seq9 (by decide +kernel) (by decide +kernel) _ trueTest9
  have nn : ∀ i s:C,0≤ticket 9 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq10 : List C := [19,29,39,9]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest10 : test expected (ticket 10) (16*((10:ℕ).totient:ℤ)) (minimum 10) seq10 [] 0 0 0=true := by decide +kernel
theorem local10 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 10≤charge ticket 10 q+16*trueCost q 10 := by
  apply physicalClub expected ticket 10 (minimum 10) q ok seq10 (by decide +kernel) (by decide +kernel) _ trueTest10
  have nn : ∀ i s:C,0≤ticket 10 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq11 : List C := [21,32,43,10]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest11 : test expected (ticket 11) (16*((11:ℕ).totient:ℤ)) (minimum 11) seq11 [] 0 0 0=true := by decide +kernel
theorem local11 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 11≤charge ticket 11 q+16*trueCost q 11 := by
  apply physicalClub expected ticket 11 (minimum 11) q ok seq11 (by decide +kernel) (by decide +kernel) _ trueTest11
  have nn : ∀ i s:C,0≤ticket 11 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq12 : List C := [11,23,35,47]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest12 : test expected (ticket 12) (16*((12:ℕ).totient:ℤ)) (minimum 12) seq12 [] 0 0 0=true := by decide +kernel
theorem local12 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 12≤charge ticket 12 q+16*trueCost q 12 := by
  apply physicalClub expected ticket 12 (minimum 12) q ok seq12 (by decide +kernel) (by decide +kernel) _ trueTest12
  have nn : ∀ i s:C,0≤ticket 12 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq13 : List C := [25,38,12]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest13 : test expected (ticket 13) (16*((13:ℕ).totient:ℤ)) (minimum 13) seq13 [] 0 0 0=true := by decide +kernel
theorem local13 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 13≤charge ticket 13 q+16*trueCost q 13 := by
  apply physicalClub expected ticket 13 (minimum 13) q ok seq13 (by decide +kernel) (by decide +kernel) _ trueTest13
  have nn : ∀ i s:C,0≤ticket 13 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq14 : List C := [27,41,13]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest14 : test expected (ticket 14) (16*((14:ℕ).totient:ℤ)) (minimum 14) seq14 [] 0 0 0=true := by decide +kernel
theorem local14 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 14≤charge ticket 14 q+16*trueCost q 14 := by
  apply physicalClub expected ticket 14 (minimum 14) q ok seq14 (by decide +kernel) (by decide +kernel) _ trueTest14
  have nn : ∀ i s:C,0≤ticket 14 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq15 : List C := [14,29,44]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest15 : test expected (ticket 15) (16*((15:ℕ).totient:ℤ)) (minimum 15) seq15 [] 0 0 0=true := by decide +kernel
theorem local15 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 15≤charge ticket 15 q+16*trueCost q 15 := by
  apply physicalClub expected ticket 15 (minimum 15) q ok seq15 (by decide +kernel) (by decide +kernel) _ trueTest15
  have nn : ∀ i s:C,0≤ticket 15 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq16 : List C := [47,15,31]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest16 : test expected (ticket 16) (16*((16:ℕ).totient:ℤ)) (minimum 16) seq16 [] 0 0 0=true := by decide +kernel
theorem local16 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 16≤charge ticket 16 q+16*trueCost q 16 := by
  apply physicalClub expected ticket 16 (minimum 16) q ok seq16 (by decide +kernel) (by decide +kernel) _ trueTest16
  have nn : ∀ i s:C,0≤ticket 16 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq17 : List C := [16,33]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest17 : test expected (ticket 17) (16*((17:ℕ).totient:ℤ)) (minimum 17) seq17 [] 0 0 0=true := by decide +kernel
theorem local17 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 17≤charge ticket 17 q+16*trueCost q 17 := by
  apply physicalClub expected ticket 17 (minimum 17) q ok seq17 (by decide +kernel) (by decide +kernel) _ trueTest17
  have nn : ∀ i s:C,0≤ticket 17 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq18 : List C := [17,35]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest18 : test expected (ticket 18) (16*((18:ℕ).totient:ℤ)) (minimum 18) seq18 [] 0 0 0=true := by decide +kernel
theorem local18 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 18≤charge ticket 18 q+16*trueCost q 18 := by
  apply physicalClub expected ticket 18 (minimum 18) q ok seq18 (by decide +kernel) (by decide +kernel) _ trueTest18
  have nn : ∀ i s:C,0≤ticket 18 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq19 : List C := [18,37]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest19 : test expected (ticket 19) (16*((19:ℕ).totient:ℤ)) (minimum 19) seq19 [] 0 0 0=true := by decide +kernel
theorem local19 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 19≤charge ticket 19 q+16*trueCost q 19 := by
  apply physicalClub expected ticket 19 (minimum 19) q ok seq19 (by decide +kernel) (by decide +kernel) _ trueTest19
  have nn : ∀ i s:C,0≤ticket 19 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq20 : List C := [19,39]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest20 : test expected (ticket 20) (16*((20:ℕ).totient:ℤ)) (minimum 20) seq20 [] 0 0 0=true := by decide +kernel
theorem local20 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 20≤charge ticket 20 q+16*trueCost q 20 := by
  apply physicalClub expected ticket 20 (minimum 20) q ok seq20 (by decide +kernel) (by decide +kernel) _ trueTest20
  have nn : ∀ i s:C,0≤ticket 20 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq21 : List C := [20,41]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest21 : test expected (ticket 21) (16*((21:ℕ).totient:ℤ)) (minimum 21) seq21 [] 0 0 0=true := by decide +kernel
theorem local21 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 21≤charge ticket 21 q+16*trueCost q 21 := by
  apply physicalClub expected ticket 21 (minimum 21) q ok seq21 (by decide +kernel) (by decide +kernel) _ trueTest21
  have nn : ∀ i s:C,0≤ticket 21 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq22 : List C := [21,43]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest22 : test expected (ticket 22) (16*((22:ℕ).totient:ℤ)) (minimum 22) seq22 [] 0 0 0=true := by decide +kernel
theorem local22 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 22≤charge ticket 22 q+16*trueCost q 22 := by
  apply physicalClub expected ticket 22 (minimum 22) q ok seq22 (by decide +kernel) (by decide +kernel) _ trueTest22
  have nn : ∀ i s:C,0≤ticket 22 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq23 : List C := [22,45]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest23 : test expected (ticket 23) (16*((23:ℕ).totient:ℤ)) (minimum 23) seq23 [] 0 0 0=true := by decide +kernel
theorem local23 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 23≤charge ticket 23 q+16*trueCost q 23 := by
  apply physicalClub expected ticket 23 (minimum 23) q ok seq23 (by decide +kernel) (by decide +kernel) _ trueTest23
  have nn : ∀ i s:C,0≤ticket 23 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq24 : List C := [23,47]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest24 : test expected (ticket 24) (16*((24:ℕ).totient:ℤ)) (minimum 24) seq24 [] 0 0 0=true := by decide +kernel
theorem local24 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 24≤charge ticket 24 q+16*trueCost q 24 := by
  apply physicalClub expected ticket 24 (minimum 24) q ok seq24 (by decide +kernel) (by decide +kernel) _ trueTest24
  have nn : ∀ i s:C,0≤ticket 24 i s:=by decide +kernel
  exact fun i s _ => nn i s
theorem summed (q:Equiv.Perm C) (fit:∀i,q i∈expected i) : trueScore q≤57192 := by
  apply addAll expected ticket minimum paidRow paidSeat q fit
  · intro d hd
    obtain ⟨le,hi⟩:=Finset.mem_Icc.mp hd
    interval_cases d
    · exact local1 q
    · exact local2 q
    · exact local3 q fit
    · exact local4 q fit
    · exact local5 q fit
    · exact local6 q fit
    · exact local7 q fit
    · exact local8 q fit
    · exact local9 q fit
    · exact local10 q fit
    · exact local11 q fit
    · exact local12 q fit
    · exact local13 q fit
    · exact local14 q fit
    · exact local15 q fit
    · exact local16 q fit
    · exact local17 q fit
    · exact local18 q fit
    · exact local19 q fit
    · exact local20 q fit
    · exact local21 q fit
    · exact local22 q fit
    · exact local23 q fit
    · exact local24 q fit
  · have all : ∀ i s:C,s∈expected i → 16*value W i.val*r s.val+cellPay ticket i s≤paidRow i+paidSeat s := by decide +kernel
    exact all
  · decide +kernel
end ChartMiss35
namespace ChartHit35miss14
open ClosedPhysicalRoom FinalWinningRoom SevenNearOriginalMessages
def freeSeats : List Cell := [8,9,10,11,12,15,16,17,18,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,45,46]
def limitedSeats : List Cell := [8,9,10,11,12,15,16,17,18,19,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,45,46]
def expected (i:Cell) : List Cell := if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [35] else if i=17 then [43] else if i=44 then [7] else if i=19 then [47] else if i=29 then [13] else if i=39 then [1] else if i=20 then [5] else if i=27 then [2] else if i=43 then [41] else if i=21 then [14] else if i=32 then [3] else if i=5 then [4] else if i=14 then [44] else if i=7 then [21] else if i=34 then [40] else if i=13 then limitedSeats else freeSeats
theorem enter (q:Equiv.Perm Cell) (h47:q 47=0) (h23:q 23=48) (h35:q 35=6) (h41:q 41=42) (h11:q 11=35) (h17:q 17=43) (h44:q 44=7) (h19:q 19=47) (h29:q 29=13) (h39:q 39=1) (h20:q 20=5) (h27:q 27=2) (h43:q 43=41) (h21:q 21=14) (h32:q 32=3) (h5:q 5=4) (h14:q 14=44) (h7:q 7=21) (h34:q 34=40) (n13:q 13≠20) : ∀i,q i∈expected i:=by
 intro i
 unfold expected
 by_cases e47:i=47
 · subst i;change q 47∈([0]:List Cell);exact List.mem_singleton.mpr h47
 simp only [if_neg e47]
 by_cases e23:i=23
 · subst i;change q 23∈([48]:List Cell);exact List.mem_singleton.mpr h23
 simp only [if_neg e23]
 by_cases e35:i=35
 · subst i;change q 35∈([6]:List Cell);exact List.mem_singleton.mpr h35
 simp only [if_neg e35]
 by_cases e41:i=41
 · subst i;change q 41∈([42]:List Cell);exact List.mem_singleton.mpr h41
 simp only [if_neg e41]
 by_cases e11:i=11
 · subst i;change q 11∈([35]:List Cell);exact List.mem_singleton.mpr h11
 simp only [if_neg e11]
 by_cases e17:i=17
 · subst i;change q 17∈([43]:List Cell);exact List.mem_singleton.mpr h17
 simp only [if_neg e17]
 by_cases e44:i=44
 · subst i;change q 44∈([7]:List Cell);exact List.mem_singleton.mpr h44
 simp only [if_neg e44]
 by_cases e19:i=19
 · subst i;change q 19∈([47]:List Cell);exact List.mem_singleton.mpr h19
 simp only [if_neg e19]
 by_cases e29:i=29
 · subst i;change q 29∈([13]:List Cell);exact List.mem_singleton.mpr h29
 simp only [if_neg e29]
 by_cases e39:i=39
 · subst i;change q 39∈([1]:List Cell);exact List.mem_singleton.mpr h39
 simp only [if_neg e39]
 by_cases e20:i=20
 · subst i;change q 20∈([5]:List Cell);exact List.mem_singleton.mpr h20
 simp only [if_neg e20]
 by_cases e27:i=27
 · subst i;change q 27∈([2]:List Cell);exact List.mem_singleton.mpr h27
 simp only [if_neg e27]
 by_cases e43:i=43
 · subst i;change q 43∈([41]:List Cell);exact List.mem_singleton.mpr h43
 simp only [if_neg e43]
 by_cases e21:i=21
 · subst i;change q 21∈([14]:List Cell);exact List.mem_singleton.mpr h21
 simp only [if_neg e21]
 by_cases e32:i=32
 · subst i;change q 32∈([3]:List Cell);exact List.mem_singleton.mpr h32
 simp only [if_neg e32]
 by_cases e5:i=5
 · subst i;change q 5∈([4]:List Cell);exact List.mem_singleton.mpr h5
 simp only [if_neg e5]
 by_cases e14:i=14
 · subst i;change q 14∈([44]:List Cell);exact List.mem_singleton.mpr h14
 simp only [if_neg e14]
 by_cases e7:i=7
 · subst i;change q 7∈([21]:List Cell);exact List.mem_singleton.mpr h7
 simp only [if_neg e7]
 by_cases e34:i=34
 · subst i;change q 34∈([40]:List Cell);exact List.mem_singleton.mpr h34
 simp only [if_neg e34]
 have vacant:q i∉([0,48,6,42,35,43,7,47,13,1,5,2,41,14,3,4,44,21,40]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with z47|z23|z35|z41|z11|z17|z44|z19|z29|z39|z20|z27|z43|z21|z32|z5|z14|z7|z34
  · exact e47 (q.injective (z47.trans h47.symm))
  · exact e23 (q.injective (z23.trans h23.symm))
  · exact e35 (q.injective (z35.trans h35.symm))
  · exact e41 (q.injective (z41.trans h41.symm))
  · exact e11 (q.injective (z11.trans h11.symm))
  · exact e17 (q.injective (z17.trans h17.symm))
  · exact e44 (q.injective (z44.trans h44.symm))
  · exact e19 (q.injective (z19.trans h19.symm))
  · exact e29 (q.injective (z29.trans h29.symm))
  · exact e39 (q.injective (z39.trans h39.symm))
  · exact e20 (q.injective (z20.trans h20.symm))
  · exact e27 (q.injective (z27.trans h27.symm))
  · exact e43 (q.injective (z43.trans h43.symm))
  · exact e21 (q.injective (z21.trans h21.symm))
  · exact e32 (q.injective (z32.trans h32.symm))
  · exact e5 (q.injective (z5.trans h5.symm))
  · exact e14 (q.injective (z14.trans h14.symm))
  · exact e7 (q.injective (z7.trans h7.symm))
  · exact e34 (q.injective (z34.trans h34.symm))
 have av : ∀s:Cell,s∉([0,48,6,42,35,43,7,47,13,1,5,2,41,14,3,4,44,21,40]:List Cell) → s∈freeSeats:=by decide +kernel
 by_cases n:i=13
 · subst i
   simp only [if_pos rfl]
   have allowedSeat : ∀s:Cell,s∉([0,48,6,42,35,43,7,47,13,1,5,2,41,14,3,4,44,21,40]:List Cell) → s≠20 → s∈limitedSeats:=by decide +kernel
   exact allowedSeat (q 13) vacant n13
 simp only [if_neg n]
 exact av (q i) vacant
def f4r3 : Array ℤ := #[0,0,0,0,0,0,0,0,288,256,256,0,288,0,0,256,288,288,288,0,288,0,288,288,288,288,256,288,288,256,288,288,288,0,288,0,288,256,288,0,0,0,0,0,0,288,288,0,0]
def f4r15 : Array ℤ := #[0,0,0,0,0,0,0,0,320,320,320,320,320,0,0,320,320,320,320,320,0,0,320,320,320,320,320,192,320,320,320,320,320,320,0,0,320,320,320,320,0,0,0,0,0,320,0,0,0]
def f4r31 : Array ℤ := #[0,0,0,0,0,0,0,0,320,320,320,320,320,0,0,320,320,320,320,320,0,0,320,320,320,320,320,192,320,320,320,320,320,320,0,0,320,320,320,320,0,0,0,0,0,320,0,0,0]
def f5r4 : Array ℤ := #[0,0,0,0,0,0,0,0,128,128,64,0,128,0,0,128,128,128,128,0,128,0,96,128,128,128,64,128,128,128,128,128,128,0,128,0,128,128,96,0,0,0,0,0,0,128,128,0,0]
def f5r9 : Array ℤ := #[0,0,0,0,0,0,0,0,64,64,64,64,64,0,0,64,64,64,64,64,64,0,64,64,64,64,64,64,0,64,64,64,64,64,64,0,64,64,64,64,0,0,0,0,0,64,64,0,0]
def f5r24 : Array ℤ := #[0,0,0,0,0,0,0,0,128,128,64,0,128,0,0,128,128,128,128,0,128,0,96,128,128,128,64,128,128,128,128,128,128,0,128,0,128,128,96,0,0,0,0,0,0,128,128,0,0]
def f7r6 : Array ℤ := #[0,0,0,0,0,0,0,0,416,256,160,0,416,0,0,256,416,416,416,0,416,0,192,416,416,416,160,416,416,256,416,416,416,0,416,0,416,256,192,0,0,0,0,0,0,416,416,0,0]
def f7r13 : Array ℤ := #[0,0,0,0,0,0,0,0,608,608,608,608,608,0,0,608,608,608,608,608,0,0,608,608,608,608,608,96,608,608,608,608,608,608,0,0,608,608,608,608,0,0,0,0,0,608,608,0,0]
def f7r48 : Array ℤ := #[0,0,0,0,0,0,0,0,416,256,160,0,416,0,0,256,416,416,416,0,416,0,192,416,416,416,160,416,416,256,416,416,416,0,416,0,416,256,192,0,0,0,0,0,0,416,416,0,0]
def f8r15 : Array ℤ := #[0,0,0,0,0,0,0,0,4192,5824,1024,1472,2912,0,0,5312,7744,1216,7744,1984,2176,0,384,832,1280,8640,2048,2240,0,576,6720,1344,1664,1984,2176,0,640,3776,1408,1600,0,0,0,0,0,1344,1536,0,0]
def f8r31 : Array ℤ := #[0,0,0,0,0,0,0,0,0,6080,1280,5312,2048,0,0,5568,8000,1472,8000,4800,2432,0,640,8896,1536,1984,2304,2496,256,832,1280,1600,1920,4288,2432,0,2400,1344,1664,1856,0,0,0,0,0,1600,1792,0,0]
def f9r8 : Array ℤ := #[0,0,0,0,0,0,0,0,0,96,1632,1152,768,0,0,1408,2592,3584,2592,1152,800,0,768,3584,768,864,1632,896,1408,1408,2592,3584,960,864,1056,0,1024,1408,1664,1056,0,0,0,0,0,1152,1440,0,0]
def f9r26 : Array ℤ := #[0,0,0,0,0,0,0,0,256,640,864,384,0,0,0,640,1824,0,1824,384,32,0,0,192,3808,192,864,128,640,160,1824,2816,288,384,288,0,256,640,896,384,0,0,0,0,0,384,672,0,0]
def f10r9 : Array ℤ := #[0,0,0,0,0,0,0,0,1792,1600,1280,832,256,0,0,2240,2048,1728,1280,704,0,0,2560,2368,2048,1600,1024,320,2816,2752,2560,2240,1792,1216,512,0,2816,2624,2304,1856,0,0,0,0,0,2240,1792,0,0]
def f11r10 : Array ℤ := #[0,0,0,0,0,0,0,0,0,480,640,480,0,0,0,1120,1600,1760,1600,1120,320,0,1920,2400,2560,2400,1920,1120,1600,2400,2880,3040,2880,2400,1600,0,2560,3040,3200,3040,0,0,0,0,0,3040,2880,0,0]
def f13r12 : Array ℤ := #[0,0,0,0,0,0,0,0,288,256,64,0,288,0,0,256,192,288,192,0,288,0,96,288,288,288,64,288,288,256,192,288,192,0,288,0,288,256,96,0,0,0,0,0,0,288,288,0,0]
def f13r25 : Array ℤ := #[0,0,0,0,0,0,0,0,256,448,448,288,0,0,0,448,448,448,448,288,352,0,448,448,448,448,448,160,448,448,448,448,448,288,352,0,256,448,448,288,0,0,0,0,0,416,448,0,0]
def f13r38 : Array ℤ := #[0,0,0,0,0,0,0,0,256,448,448,448,0,0,0,448,448,448,448,448,96,0,448,448,448,448,448,32,448,448,448,448,448,448,96,0,256,448,448,448,0,0,0,0,0,288,448,0,0]
def f14r13 : Array ℤ := #[0,0,0,0,0,0,0,0,960,2016,2880,3552,4032,0,0,1248,2304,3168,3840,4320,0,0,1344,2400,3264,3936,4416,4704,0,1248,2304,3168,3840,4320,4608,0,960,2016,2880,3552,0,0,0,0,0,2400,3072,0,0]
def f16r15 : Array ℤ := #[0,0,0,0,0,0,0,0,0,384,512,4480,1024,0,0,896,1280,9344,1280,3968,1280,0,6624,9728,10816,1920,4928,1408,1280,5632,2304,9216,7360,3968,1280,0,2048,2432,5600,4352,0,0,0,0,0,2432,2304,0,0]
def f16r31 : Array ℤ := #[0,0,0,0,0,0,0,0,0,384,512,896,1024,0,0,896,1280,9344,1280,1408,1280,0,1536,1920,10816,8832,1536,1408,1280,5632,8000,9216,7360,1920,1280,0,2048,5120,2560,4352,0,0,0,0,0,2432,2304,0,0]
def f17r16 : Array ℤ := #[0,0,0,0,0,0,0,0,1568,512,256,256,1312,0,0,512,256,768,0,256,2560,0,288,768,1280,768,256,1920,2912,512,256,768,256,256,2560,0,1568,512,288,256,0,0,0,0,0,2176,2944,0,0]
def f17r33 : Array ℤ := #[0,0,0,0,0,0,0,0,416,512,640,256,160,0,0,512,1408,2304,1408,256,640,0,672,2304,3200,2304,640,384,992,512,1408,2304,1408,256,640,0,416,512,512,256,0,0,0,0,0,256,0,0,0]
def f19r18 : Array ℤ := #[0,0,0,0,0,0,0,0,1440,576,384,320,608,0,0,576,288,320,320,320,2304,0,416,1088,1664,1088,320,1728,2656,576,288,1088,512,320,320,0,864,576,416,320,0,0,0,0,0,0,2688,0,0]
def f19r37 : Array ℤ := #[0,0,0,0,0,0,0,0,256,544,736,288,0,0,0,544,1632,2592,1632,288,352,0,768,2592,3552,2592,736,160,704,544,1632,2592,1632,288,352,0,256,544,768,288,0,0,0,0,0,192,736,0,0]
def f23r22 : Array ℤ := #[0,0,0,0,0,0,0,0,1088,1440,1376,1184,1536,0,0,1440,768,416,832,1184,1536,0,1408,1056,0,160,832,1184,1696,1440,1088,416,832,1184,832,0,1792,1440,768,1184,0,0,0,0,0,416,832,0,0]
def f23r45 : Array ℤ := #[0,0,0,0,0,0,0,0,256,928,1248,672,0,0,0,928,2400,3488,2400,672,96,0,1280,3488,4576,3488,384,32,256,928,2400,3488,2400,672,0,0,256,928,1280,672,0,0,0,0,0,64,0,0,0]
def ticket (d:ℕ) (i s:C) : ℤ :=
 match d with
 | 4 => match i.val with
   | 3 => (f4r3[s.val]?).getD 0
   | 15 => (f4r15[s.val]?).getD 0
   | 31 => (f4r31[s.val]?).getD 0
   | _ => 0
 | 5 => match i.val with
   | 4 => (f5r4[s.val]?).getD 0
   | 9 => (f5r9[s.val]?).getD 0
   | 24 => (f5r24[s.val]?).getD 0
   | _ => 0
 | 7 => match i.val with
   | 6 => (f7r6[s.val]?).getD 0
   | 13 => (f7r13[s.val]?).getD 0
   | 48 => (f7r48[s.val]?).getD 0
   | _ => 0
 | 8 => match i.val with
   | 15 => (f8r15[s.val]?).getD 0
   | 31 => (f8r31[s.val]?).getD 0
   | _ => 0
 | 9 => match i.val with
   | 8 => (f9r8[s.val]?).getD 0
   | 26 => (f9r26[s.val]?).getD 0
   | _ => 0
 | 10 => match i.val with
   | 9 => (f10r9[s.val]?).getD 0
   | _ => 0
 | 11 => match i.val with
   | 10 => (f11r10[s.val]?).getD 0
   | _ => 0
 | 13 => match i.val with
   | 12 => (f13r12[s.val]?).getD 0
   | 25 => (f13r25[s.val]?).getD 0
   | 38 => (f13r38[s.val]?).getD 0
   | _ => 0
 | 14 => match i.val with
   | 13 => (f14r13[s.val]?).getD 0
   | _ => 0
 | 16 => match i.val with
   | 15 => (f16r15[s.val]?).getD 0
   | 31 => (f16r31[s.val]?).getD 0
   | _ => 0
 | 17 => match i.val with
   | 16 => (f17r16[s.val]?).getD 0
   | 33 => (f17r33[s.val]?).getD 0
   | _ => 0
 | 19 => match i.val with
   | 18 => (f19r18[s.val]?).getD 0
   | 37 => (f19r37[s.val]?).getD 0
   | _ => 0
 | 23 => match i.val with
   | 22 => (f23r22[s.val]?).getD 0
   | 45 => (f23r45[s.val]?).getD 0
   | _ => 0
 | _ => 0
def floorTable : Array ℤ := #[0,0,0,0,256,128,32,608,4096,1248,2880,3200,64,544,4800,256,3840,768,96,864,0,192,160,1792,0]
def rows : Array ℤ := #[-2336,-1568,-1312,-32,-992,19360,-512,17424,2240,5888,2368,33488,-992,9312,22560,10080,-1056,33904,-672,34320,30576,21280,832,57888,-992,1216,1472,25120,-2336,40976,-2336,10336,17424,864,16256,58464,-2336,1216,2240,39312,-2336,59040,-2336,32656,35568,2240,-2336,64800,-512]
def chairs : Array ℤ := #[0,0,0,0,0,0,0,0,12992,8048,6496,7792,12736,0,0,8048,3904,3120,3904,7792,16576,0,6528,3120,2336,3120,6496,14640,16928,8048,3904,3120,3904,7792,16576,0,12992,8048,6528,7792,0,0,0,0,0,14896,16960,0,0]
def minimum (d:ℕ) : ℤ := (floorTable[d]?).getD 0
def paidRow (i:C) : ℤ := (rows[i.val]?).getD 0
def paidSeat (s:C) : ℤ := (chairs[s.val]?).getD 0
theorem local1 (q:Equiv.Perm C) : minimum 1 ≤ charge ticket 1 q + 16*trueCost q 1 := by
  have t : minimum 1=0:=by decide +kernel
  rw [t]
  simp only [charge,ticket,Finset.sum_const_zero,zero_add]
  unfold trueCost
  positivity
theorem local2 (q:Equiv.Perm C) : minimum 2 ≤ charge ticket 2 q + 16*trueCost q 2 := by
  have t : minimum 2=0:=by decide +kernel
  rw [t]
  simp only [charge,ticket,Finset.sum_const_zero,zero_add]
  unfold trueCost
  positivity
theorem local3 (q:Equiv.Perm C) : minimum 3 ≤ charge ticket 3 q + 16*trueCost q 3 := by
  have t : minimum 3=0:=by decide +kernel
  rw [t]
  simp only [charge,ticket,Finset.sum_const_zero,zero_add]
  unfold trueCost
  positivity
def seq4 : List C := [7,11,19,23,27,35,39,43,47,15,31,3]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest4 : test expected (ticket 4) (16*((4:ℕ).totient:ℤ)) (minimum 4) seq4 [] 0 0 0=true := by decide +kernel
theorem local4 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 4≤charge ticket 4 q+16*trueCost q 4 := by
  apply physicalClub expected ticket 4 (minimum 4) q ok seq4 (by decide +kernel) (by decide +kernel) _ trueTest4
  have nn : ∀ i s:C,0≤ticket 4 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq5 : List C := [14,19,29,34,39,44,4,24,9]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest5 : test expected (ticket 5) (16*((5:ℕ).totient:ℤ)) (minimum 5) seq5 [] 0 0 0=true := by decide +kernel
theorem local5 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 5≤charge ticket 5 q+16*trueCost q 5 := by
  apply physicalClub expected ticket 5 (minimum 5) q ok seq5 (by decide +kernel) (by decide +kernel) _ trueTest5
  have nn : ∀ i s:C,0≤ticket 5 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq6 : List C := [5,11,17,23,29,35,41,47]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest6 : test expected (ticket 6) (16*((6:ℕ).totient:ℤ)) (minimum 6) seq6 [] 0 0 0=true := by decide +kernel
theorem local6 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 6≤charge ticket 6 q+16*trueCost q 6 := by
  apply physicalClub expected ticket 6 (minimum 6) q ok seq6 (by decide +kernel) (by decide +kernel) _ trueTest6
  have nn : ∀ i s:C,0≤ticket 6 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq7 : List C := [20,27,34,41,13,6,48]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest7 : test expected (ticket 7) (16*((7:ℕ).totient:ℤ)) (minimum 7) seq7 [] 0 0 0=true := by decide +kernel
theorem local7 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 7≤charge ticket 7 q+16*trueCost q 7 := by
  apply physicalClub expected ticket 7 (minimum 7) q ok seq7 (by decide +kernel) (by decide +kernel) _ trueTest7
  have nn : ∀ i s:C,0≤ticket 7 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq8 : List C := [7,23,39,47,15,31]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest8 : test expected (ticket 8) (16*((8:ℕ).totient:ℤ)) (minimum 8) seq8 [] 0 0 0=true := by decide +kernel
theorem local8 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 8≤charge ticket 8 q+16*trueCost q 8 := by
  apply physicalClub expected ticket 8 (minimum 8) q ok seq8 (by decide +kernel) (by decide +kernel) _ trueTest8
  have nn : ∀ i s:C,0≤ticket 8 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq9 : List C := [17,35,44,8,26]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest9 : test expected (ticket 9) (16*((9:ℕ).totient:ℤ)) (minimum 9) seq9 [] 0 0 0=true := by decide +kernel
theorem local9 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 9≤charge ticket 9 q+16*trueCost q 9 := by
  apply physicalClub expected ticket 9 (minimum 9) q ok seq9 (by decide +kernel) (by decide +kernel) _ trueTest9
  have nn : ∀ i s:C,0≤ticket 9 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq10 : List C := [19,29,39,9]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest10 : test expected (ticket 10) (16*((10:ℕ).totient:ℤ)) (minimum 10) seq10 [] 0 0 0=true := by decide +kernel
theorem local10 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 10≤charge ticket 10 q+16*trueCost q 10 := by
  apply physicalClub expected ticket 10 (minimum 10) q ok seq10 (by decide +kernel) (by decide +kernel) _ trueTest10
  have nn : ∀ i s:C,0≤ticket 10 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq11 : List C := [21,32,43,10]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest11 : test expected (ticket 11) (16*((11:ℕ).totient:ℤ)) (minimum 11) seq11 [] 0 0 0=true := by decide +kernel
theorem local11 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 11≤charge ticket 11 q+16*trueCost q 11 := by
  apply physicalClub expected ticket 11 (minimum 11) q ok seq11 (by decide +kernel) (by decide +kernel) _ trueTest11
  have nn : ∀ i s:C,0≤ticket 11 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq12 : List C := [11,23,35,47]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest12 : test expected (ticket 12) (16*((12:ℕ).totient:ℤ)) (minimum 12) seq12 [] 0 0 0=true := by decide +kernel
theorem local12 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 12≤charge ticket 12 q+16*trueCost q 12 := by
  apply physicalClub expected ticket 12 (minimum 12) q ok seq12 (by decide +kernel) (by decide +kernel) _ trueTest12
  have nn : ∀ i s:C,0≤ticket 12 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq13 : List C := [25,38,12]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest13 : test expected (ticket 13) (16*((13:ℕ).totient:ℤ)) (minimum 13) seq13 [] 0 0 0=true := by decide +kernel
theorem local13 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 13≤charge ticket 13 q+16*trueCost q 13 := by
  apply physicalClub expected ticket 13 (minimum 13) q ok seq13 (by decide +kernel) (by decide +kernel) _ trueTest13
  have nn : ∀ i s:C,0≤ticket 13 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq14 : List C := [27,41,13]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest14 : test expected (ticket 14) (16*((14:ℕ).totient:ℤ)) (minimum 14) seq14 [] 0 0 0=true := by decide +kernel
theorem local14 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 14≤charge ticket 14 q+16*trueCost q 14 := by
  apply physicalClub expected ticket 14 (minimum 14) q ok seq14 (by decide +kernel) (by decide +kernel) _ trueTest14
  have nn : ∀ i s:C,0≤ticket 14 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq15 : List C := [14,29,44]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest15 : test expected (ticket 15) (16*((15:ℕ).totient:ℤ)) (minimum 15) seq15 [] 0 0 0=true := by decide +kernel
theorem local15 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 15≤charge ticket 15 q+16*trueCost q 15 := by
  apply physicalClub expected ticket 15 (minimum 15) q ok seq15 (by decide +kernel) (by decide +kernel) _ trueTest15
  have nn : ∀ i s:C,0≤ticket 15 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq16 : List C := [47,15,31]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest16 : test expected (ticket 16) (16*((16:ℕ).totient:ℤ)) (minimum 16) seq16 [] 0 0 0=true := by decide +kernel
theorem local16 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 16≤charge ticket 16 q+16*trueCost q 16 := by
  apply physicalClub expected ticket 16 (minimum 16) q ok seq16 (by decide +kernel) (by decide +kernel) _ trueTest16
  have nn : ∀ i s:C,0≤ticket 16 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq17 : List C := [16,33]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest17 : test expected (ticket 17) (16*((17:ℕ).totient:ℤ)) (minimum 17) seq17 [] 0 0 0=true := by decide +kernel
theorem local17 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 17≤charge ticket 17 q+16*trueCost q 17 := by
  apply physicalClub expected ticket 17 (minimum 17) q ok seq17 (by decide +kernel) (by decide +kernel) _ trueTest17
  have nn : ∀ i s:C,0≤ticket 17 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq18 : List C := [17,35]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest18 : test expected (ticket 18) (16*((18:ℕ).totient:ℤ)) (minimum 18) seq18 [] 0 0 0=true := by decide +kernel
theorem local18 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 18≤charge ticket 18 q+16*trueCost q 18 := by
  apply physicalClub expected ticket 18 (minimum 18) q ok seq18 (by decide +kernel) (by decide +kernel) _ trueTest18
  have nn : ∀ i s:C,0≤ticket 18 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq19 : List C := [18,37]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest19 : test expected (ticket 19) (16*((19:ℕ).totient:ℤ)) (minimum 19) seq19 [] 0 0 0=true := by decide +kernel
theorem local19 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 19≤charge ticket 19 q+16*trueCost q 19 := by
  apply physicalClub expected ticket 19 (minimum 19) q ok seq19 (by decide +kernel) (by decide +kernel) _ trueTest19
  have nn : ∀ i s:C,0≤ticket 19 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq20 : List C := [19,39]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest20 : test expected (ticket 20) (16*((20:ℕ).totient:ℤ)) (minimum 20) seq20 [] 0 0 0=true := by decide +kernel
theorem local20 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 20≤charge ticket 20 q+16*trueCost q 20 := by
  apply physicalClub expected ticket 20 (minimum 20) q ok seq20 (by decide +kernel) (by decide +kernel) _ trueTest20
  have nn : ∀ i s:C,0≤ticket 20 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq21 : List C := [20,41]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest21 : test expected (ticket 21) (16*((21:ℕ).totient:ℤ)) (minimum 21) seq21 [] 0 0 0=true := by decide +kernel
theorem local21 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 21≤charge ticket 21 q+16*trueCost q 21 := by
  apply physicalClub expected ticket 21 (minimum 21) q ok seq21 (by decide +kernel) (by decide +kernel) _ trueTest21
  have nn : ∀ i s:C,0≤ticket 21 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq22 : List C := [21,43]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest22 : test expected (ticket 22) (16*((22:ℕ).totient:ℤ)) (minimum 22) seq22 [] 0 0 0=true := by decide +kernel
theorem local22 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 22≤charge ticket 22 q+16*trueCost q 22 := by
  apply physicalClub expected ticket 22 (minimum 22) q ok seq22 (by decide +kernel) (by decide +kernel) _ trueTest22
  have nn : ∀ i s:C,0≤ticket 22 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq23 : List C := [45,22]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest23 : test expected (ticket 23) (16*((23:ℕ).totient:ℤ)) (minimum 23) seq23 [] 0 0 0=true := by decide +kernel
theorem local23 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 23≤charge ticket 23 q+16*trueCost q 23 := by
  apply physicalClub expected ticket 23 (minimum 23) q ok seq23 (by decide +kernel) (by decide +kernel) _ trueTest23
  have nn : ∀ i s:C,0≤ticket 23 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq24 : List C := [23,47]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest24 : test expected (ticket 24) (16*((24:ℕ).totient:ℤ)) (minimum 24) seq24 [] 0 0 0=true := by decide +kernel
theorem local24 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 24≤charge ticket 24 q+16*trueCost q 24 := by
  apply physicalClub expected ticket 24 (minimum 24) q ok seq24 (by decide +kernel) (by decide +kernel) _ trueTest24
  have nn : ∀ i s:C,0≤ticket 24 i s:=by decide +kernel
  exact fun i s _ => nn i s
theorem summed (q:Equiv.Perm C) (fit:∀i,q i∈expected i) : trueScore q≤57192 := by
  apply addAll expected ticket minimum paidRow paidSeat q fit
  · intro d hd
    obtain ⟨le,hi⟩:=Finset.mem_Icc.mp hd
    interval_cases d
    · exact local1 q
    · exact local2 q
    · exact local3 q
    · exact local4 q fit
    · exact local5 q fit
    · exact local6 q fit
    · exact local7 q fit
    · exact local8 q fit
    · exact local9 q fit
    · exact local10 q fit
    · exact local11 q fit
    · exact local12 q fit
    · exact local13 q fit
    · exact local14 q fit
    · exact local15 q fit
    · exact local16 q fit
    · exact local17 q fit
    · exact local18 q fit
    · exact local19 q fit
    · exact local20 q fit
    · exact local21 q fit
    · exact local22 q fit
    · exact local23 q fit
    · exact local24 q fit
  · have all : ∀ i s:C,s∈expected i → 16*value W i.val*r s.val+cellPay ticket i s≤paidRow i+paidSeat s := by decide +kernel
    exact all
  · decide +kernel
end ChartHit35miss14
namespace ChartHit35hit14
open ClosedPhysicalRoom FinalWinningRoom SevenNearOriginalMessages
def freeSeats : List Cell := [8,9,10,11,12,15,16,17,18,19,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,45,46]
def expected (i:Cell) : List Cell := if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [35] else if i=17 then [43] else if i=44 then [7] else if i=19 then [47] else if i=29 then [13] else if i=39 then [1] else if i=20 then [5] else if i=27 then [2] else if i=43 then [41] else if i=21 then [14] else if i=32 then [3] else if i=5 then [4] else if i=14 then [44] else if i=7 then [21] else if i=34 then [40] else if i=13 then [20] else freeSeats
theorem enter (q:Equiv.Perm Cell) (h47:q 47=0) (h23:q 23=48) (h35:q 35=6) (h41:q 41=42) (h11:q 11=35) (h17:q 17=43) (h44:q 44=7) (h19:q 19=47) (h29:q 29=13) (h39:q 39=1) (h20:q 20=5) (h27:q 27=2) (h43:q 43=41) (h21:q 21=14) (h32:q 32=3) (h5:q 5=4) (h14:q 14=44) (h7:q 7=21) (h34:q 34=40) (h13:q 13=20)  : ∀i,q i∈expected i:=by
 intro i
 unfold expected
 by_cases e47:i=47
 · subst i;change q 47∈([0]:List Cell);exact List.mem_singleton.mpr h47
 simp only [if_neg e47]
 by_cases e23:i=23
 · subst i;change q 23∈([48]:List Cell);exact List.mem_singleton.mpr h23
 simp only [if_neg e23]
 by_cases e35:i=35
 · subst i;change q 35∈([6]:List Cell);exact List.mem_singleton.mpr h35
 simp only [if_neg e35]
 by_cases e41:i=41
 · subst i;change q 41∈([42]:List Cell);exact List.mem_singleton.mpr h41
 simp only [if_neg e41]
 by_cases e11:i=11
 · subst i;change q 11∈([35]:List Cell);exact List.mem_singleton.mpr h11
 simp only [if_neg e11]
 by_cases e17:i=17
 · subst i;change q 17∈([43]:List Cell);exact List.mem_singleton.mpr h17
 simp only [if_neg e17]
 by_cases e44:i=44
 · subst i;change q 44∈([7]:List Cell);exact List.mem_singleton.mpr h44
 simp only [if_neg e44]
 by_cases e19:i=19
 · subst i;change q 19∈([47]:List Cell);exact List.mem_singleton.mpr h19
 simp only [if_neg e19]
 by_cases e29:i=29
 · subst i;change q 29∈([13]:List Cell);exact List.mem_singleton.mpr h29
 simp only [if_neg e29]
 by_cases e39:i=39
 · subst i;change q 39∈([1]:List Cell);exact List.mem_singleton.mpr h39
 simp only [if_neg e39]
 by_cases e20:i=20
 · subst i;change q 20∈([5]:List Cell);exact List.mem_singleton.mpr h20
 simp only [if_neg e20]
 by_cases e27:i=27
 · subst i;change q 27∈([2]:List Cell);exact List.mem_singleton.mpr h27
 simp only [if_neg e27]
 by_cases e43:i=43
 · subst i;change q 43∈([41]:List Cell);exact List.mem_singleton.mpr h43
 simp only [if_neg e43]
 by_cases e21:i=21
 · subst i;change q 21∈([14]:List Cell);exact List.mem_singleton.mpr h21
 simp only [if_neg e21]
 by_cases e32:i=32
 · subst i;change q 32∈([3]:List Cell);exact List.mem_singleton.mpr h32
 simp only [if_neg e32]
 by_cases e5:i=5
 · subst i;change q 5∈([4]:List Cell);exact List.mem_singleton.mpr h5
 simp only [if_neg e5]
 by_cases e14:i=14
 · subst i;change q 14∈([44]:List Cell);exact List.mem_singleton.mpr h14
 simp only [if_neg e14]
 by_cases e7:i=7
 · subst i;change q 7∈([21]:List Cell);exact List.mem_singleton.mpr h7
 simp only [if_neg e7]
 by_cases e34:i=34
 · subst i;change q 34∈([40]:List Cell);exact List.mem_singleton.mpr h34
 simp only [if_neg e34]
 by_cases e13:i=13
 · subst i;change q 13∈([20]:List Cell);exact List.mem_singleton.mpr h13
 simp only [if_neg e13]
 have vacant:q i∉([0,48,6,42,35,43,7,47,13,1,5,2,41,14,3,4,44,21,40,20]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with z47|z23|z35|z41|z11|z17|z44|z19|z29|z39|z20|z27|z43|z21|z32|z5|z14|z7|z34|z13
  · exact e47 (q.injective (z47.trans h47.symm))
  · exact e23 (q.injective (z23.trans h23.symm))
  · exact e35 (q.injective (z35.trans h35.symm))
  · exact e41 (q.injective (z41.trans h41.symm))
  · exact e11 (q.injective (z11.trans h11.symm))
  · exact e17 (q.injective (z17.trans h17.symm))
  · exact e44 (q.injective (z44.trans h44.symm))
  · exact e19 (q.injective (z19.trans h19.symm))
  · exact e29 (q.injective (z29.trans h29.symm))
  · exact e39 (q.injective (z39.trans h39.symm))
  · exact e20 (q.injective (z20.trans h20.symm))
  · exact e27 (q.injective (z27.trans h27.symm))
  · exact e43 (q.injective (z43.trans h43.symm))
  · exact e21 (q.injective (z21.trans h21.symm))
  · exact e32 (q.injective (z32.trans h32.symm))
  · exact e5 (q.injective (z5.trans h5.symm))
  · exact e14 (q.injective (z14.trans h14.symm))
  · exact e7 (q.injective (z7.trans h7.symm))
  · exact e34 (q.injective (z34.trans h34.symm))
  · exact e13 (q.injective (z13.trans h13.symm))
 have av : ∀s:Cell,s∉([0,48,6,42,35,43,7,47,13,1,5,2,41,14,3,4,44,21,40,20]:List Cell) → s∈freeSeats:=by decide +kernel
 exact av (q i) vacant
def f3r2 : Array ℤ := #[0,0,0,0,0,0,0,0,317,256,0,0,317,0,0,317,93,317,93,157,0,0,221,317,317,317,157,317,317,317,93,317,119,157,317,0,317,317,317,285,0,0,0,0,0,317,317,0,0]
def f3r8 : Array ℤ := #[0,0,0,0,0,0,0,0,352,352,352,352,0,0,0,352,352,352,352,352,0,0,352,352,352,352,352,64,352,352,352,352,352,352,352,0,256,352,352,352,0,0,0,0,0,192,352,0,0]
def f3r26 : Array ℤ := #[0,0,0,0,0,0,0,0,352,352,352,352,0,0,0,352,352,352,352,352,0,0,352,352,352,352,352,64,352,352,352,352,352,352,352,0,256,352,352,352,0,0,0,0,0,192,352,0,0]
def f3r38 : Array ℤ := #[0,0,0,0,0,0,0,0,32,352,352,352,0,0,0,352,352,352,352,352,0,0,352,352,352,352,352,64,278,352,352,352,352,352,224,0,256,352,352,352,0,0,0,0,0,192,352,0,0]
def f4r3 : Array ℤ := #[0,0,0,0,0,0,0,0,371,281,269,0,313,0,0,339,371,371,371,96,0,0,371,371,371,371,304,371,371,217,371,371,371,0,371,0,371,349,371,93,0,0,0,0,0,371,371,0,0]
def f4r15 : Array ℤ := #[0,0,0,0,0,0,0,0,403,403,403,403,403,0,0,403,403,403,403,403,0,0,403,403,403,403,403,32,403,403,403,403,403,403,0,0,403,403,403,403,0,0,0,0,0,368,64,0,0]
def f4r31 : Array ℤ := #[0,0,0,0,0,0,0,0,403,403,403,403,403,0,0,403,403,403,403,403,0,0,403,403,403,403,403,32,403,403,403,403,403,403,0,0,403,403,403,403,0,0,0,0,0,368,64,0,0]
def f5r4 : Array ℤ := #[0,0,0,0,0,0,0,0,285,256,64,0,285,0,0,285,285,285,285,157,0,0,285,285,285,285,221,285,285,285,285,285,285,157,285,0,285,285,285,285,0,0,0,0,0,285,285,0,0]
def f5r9 : Array ℤ := #[0,0,0,0,0,0,0,0,157,157,157,157,157,0,0,157,157,157,157,157,0,0,157,157,157,157,157,157,0,157,157,157,157,157,157,0,157,157,157,157,0,0,0,0,0,157,157,0,0]
def f5r24 : Array ℤ := #[0,0,0,0,0,0,0,0,285,256,64,0,285,0,0,285,285,285,285,157,0,0,285,285,285,285,221,285,285,285,285,285,285,157,285,0,285,285,285,285,0,0,0,0,0,285,285,0,0]
def f7r6 : Array ℤ := #[0,0,0,0,0,0,0,0,730,256,160,0,615,0,0,349,573,1245,573,157,0,0,381,1245,1917,1245,157,1050,419,323,573,1245,599,157,157,0,419,515,477,285,0,0,0,0,0,451,163,0,0]
def f7r48 : Array ℤ := #[0,0,0,0,0,0,0,0,1212,739,643,483,1097,0,0,832,1056,1728,1056,640,0,0,864,1728,2400,1728,800,0,2432,806,1056,1728,1081,640,2220,0,1561,998,960,768,0,0,0,0,0,1868,2505,0,0]
def f8r15 : Array ℤ := #[0,0,0,0,0,0,0,0,0,554,6436,1578,1898,0,0,448,896,9680,1770,2090,0,0,768,9133,1536,1834,5447,2346,384,4720,1408,8560,7165,2090,2282,0,1024,4340,5024,1984,0,0,0,0,0,1728,1920,0,0]
def f8r31 : Array ℤ := #[0,0,0,0,0,0,0,0,0,6320,1130,5014,2896,0,0,5866,8285,1322,7747,4598,0,0,768,1216,10528,9107,2154,2346,2678,960,1408,1728,1920,4502,2282,0,1024,1472,5024,1984,0,0,0,0,0,1728,1920,0,0]
def f9r8 : Array ℤ := #[0,0,0,0,0,0,0,0,0,986,1210,730,736,0,0,1079,2263,3255,2263,887,0,0,768,3255,4247,3255,736,787,1079,1053,2263,941,2288,887,867,0,944,1245,1527,1015,0,0,0,0,0,995,1152,0,0]
def f9r26 : Array ℤ := #[0,0,0,0,0,0,0,0,16,502,0,246,253,0,0,595,1779,2771,1779,403,0,0,285,2771,361,2771,883,304,595,569,1779,2771,1805,403,384,0,461,761,608,531,0,0,0,0,0,512,669,0,0]
def f10r9 : Array ℤ := #[0,0,0,0,0,0,0,0,1536,1344,1024,576,0,0,0,1984,1792,1472,1024,448,0,0,2304,2112,1792,1344,768,64,2560,2496,2304,1984,1536,960,256,0,2560,2368,2048,1600,0,0,0,0,0,1984,1536,0,0]
def f11r10 : Array ℤ := #[0,0,0,0,0,0,0,0,0,480,640,480,0,0,0,1120,1600,1760,1600,1120,0,0,1920,2400,2560,2400,1920,1120,1600,2400,2880,3040,2880,2400,1600,0,2560,3040,3200,3040,0,0,0,0,0,3040,2880,0,0]
def f13r12 : Array ℤ := #[0,0,0,0,0,0,0,0,365,256,64,0,365,0,0,349,285,365,285,157,0,0,285,365,365,365,221,365,365,323,285,365,311,157,365,0,365,365,365,285,0,0,0,0,0,365,365,0,0]
def f13r25 : Array ℤ := #[0,0,0,0,0,0,0,0,166,355,355,262,0,0,0,355,355,355,355,355,0,0,355,355,355,355,355,38,355,355,355,355,355,262,355,0,323,355,355,355,0,0,0,0,0,269,355,0,0]
def f13r38 : Array ℤ := #[0,0,0,0,0,0,0,0,128,269,269,269,45,0,0,269,269,269,269,269,0,0,269,269,269,269,269,0,269,269,269,269,269,269,112,0,253,269,269,269,0,0,0,0,0,208,269,0,0]
def f16r15 : Array ℤ := #[0,0,0,0,0,0,0,0,0,384,1024,4844,1536,0,0,6313,8668,1408,7769,4428,0,0,1536,1920,2048,9193,2048,1920,3574,1920,8060,2432,2304,4332,1792,0,3731,2432,2560,4531,0,0,0,0,0,2432,2304,0,0]
def f16r31 : Array ℤ := #[0,0,0,0,0,0,0,0,0,384,6330,1408,1536,0,0,896,1280,1408,1792,1920,0,0,6842,9837,2048,1920,2048,1920,1280,5680,8061,9264,7549,1920,1792,0,3732,5300,2560,4532,0,0,0,0,0,2432,2304,0,0]
def f17r16 : Array ℤ := #[0,0,0,0,0,0,0,0,1565,611,355,355,1450,0,0,704,448,99,448,512,0,0,448,960,1472,0,512,0,3104,678,448,960,166,512,2893,0,1914,704,672,422,0,0,0,0,0,2381,3178,0,0]
def f17r33 : Array ℤ := #[0,0,0,0,0,0,0,0,189,445,195,163,93,0,0,502,701,2269,1360,259,0,0,611,2233,611,2208,595,195,899,381,1289,2173,1289,163,611,0,416,512,685,256,0,0,0,0,0,256,0,0,0]
def f19r18 : Array ℤ := #[0,0,0,0,0,0,0,0,1149,387,195,131,419,0,0,480,195,992,416,262,0,0,416,992,1568,992,352,1565,2560,454,192,992,0,288,0,0,742,480,512,288,0,0,0,0,0,1901,2634,0,0]
def f19r37 : Array ℤ := #[0,0,0,0,0,0,0,0,166,544,723,262,0,0,0,454,1676,2624,1651,358,0,0,873,2588,3536,2563,758,38,678,480,1580,259,1580,262,390,0,323,611,848,355,0,0,0,0,0,268,67,0,0]
def f23r22 : Array ℤ := #[0,0,0,0,0,0,0,0,512,650,867,675,1027,0,0,1024,1344,2048,1344,675,0,0,1088,2048,2752,2048,1024,1597,1088,998,646,0,1370,832,2253,0,1658,1190,1184,960,0,0,0,0,0,1933,2538,0,0]
def f23r45 : Array ℤ := #[0,0,0,0,0,0,0,0,256,1018,1325,736,90,0,0,1075,2534,3610,2509,832,0,0,1475,3574,4650,3549,1360,0,413,954,2438,3514,2438,736,224,0,413,1085,1450,829,0,0,0,0,0,221,438,0,0]
def ticket (d:ℕ) (i s:C) : ℤ :=
 match d with
 | 2 => -((-48)*xc s+(-13)*yc s)
 | 3 => match i.val with
   | 2 => (f3r2[s.val]?).getD 0
   | 8 => (f3r8[s.val]?).getD 0
   | 26 => (f3r26[s.val]?).getD 0
   | 38 => (f3r38[s.val]?).getD 0
   | _ => 0
 | 4 => match i.val with
   | 3 => (f4r3[s.val]?).getD 0
   | 15 => (f4r15[s.val]?).getD 0
   | 31 => (f4r31[s.val]?).getD 0
   | _ => 0
 | 5 => match i.val with
   | 4 => (f5r4[s.val]?).getD 0
   | 9 => (f5r9[s.val]?).getD 0
   | 24 => (f5r24[s.val]?).getD 0
   | _ => 0
 | 7 => match i.val with
   | 6 => (f7r6[s.val]?).getD 0
   | 48 => (f7r48[s.val]?).getD 0
   | _ => 0
 | 8 => match i.val with
   | 15 => (f8r15[s.val]?).getD 0
   | 31 => (f8r31[s.val]?).getD 0
   | _ => 0
 | 9 => match i.val with
   | 8 => (f9r8[s.val]?).getD 0
   | 26 => (f9r26[s.val]?).getD 0
   | _ => 0
 | 10 => match i.val with
   | 9 => (f10r9[s.val]?).getD 0
   | _ => 0
 | 11 => match i.val with
   | 10 => (f11r10[s.val]?).getD 0
   | _ => 0
 | 13 => match i.val with
   | 12 => (f13r12[s.val]?).getD 0
   | 25 => (f13r25[s.val]?).getD 0
   | 38 => (f13r38[s.val]?).getD 0
   | _ => 0
 | 16 => match i.val with
   | 15 => (f16r15[s.val]?).getD 0
   | 31 => (f16r31[s.val]?).getD 0
   | _ => 0
 | 17 => match i.val with
   | 16 => (f17r16[s.val]?).getD 0
   | 33 => (f17r33[s.val]?).getD 0
   | _ => 0
 | 19 => match i.val with
   | 18 => (f19r18[s.val]?).getD 0
   | 37 => (f19r37[s.val]?).getD 0
   | _ => 0
 | 23 => match i.val with
   | 22 => (f23r22[s.val]?).getD 0
   | 45 => (f23r45[s.val]?).getD 0
   | _ => 0
 | _ => 0
def floorTable : Array ℤ := #[0,0,-32,669,467,285,32,1379,4330,1344,2624,3200,64,531,192,256,4352,867,96,742,0,192,160,1440,0]
def rows : Array ℤ := #[-3498,-2695,-2381,-1184,-2061,19229,-1581,17385,1101,4479,1014,33545,-2061,21271,22560,9481,-2026,34022,-1930,34490,30576,21193,-746,58071,-2061,38,617,24963,-3498,40919,-3498,9482,17424,-381,16256,58359,-3498,38,1177,39142,-3498,59145,-3498,32791,35568,1152,-3498,64617,-1098]
def chairs : Array ℤ := #[0,0,0,0,0,0,0,0,13959,9117,7566,8861,13844,0,0,9210,5066,4282,5066,9018,0,0,7786,4282,3498,4282,7723,15736,18090,9184,5066,4282,5092,9018,17880,0,14308,9377,7882,9146,0,0,0,0,0,16071,18164,0,0]
def minimum (d:ℕ) : ℤ := (floorTable[d]?).getD 0
def paidRow (i:C) : ℤ := (rows[i.val]?).getD 0
def paidSeat (s:C) : ℤ := (chairs[s.val]?).getD 0
theorem local1 (q:Equiv.Perm C) : minimum 1 ≤ charge ticket 1 q + 16*trueCost q 1 := by
  have t : minimum 1=0:=by decide +kernel
  rw [t]
  simp only [charge,ticket,Finset.sum_const_zero,zero_add]
  unfold trueCost
  positivity
theorem local2 (q:Equiv.Perm C) : minimum 2 ≤ charge ticket 2 q + 16*trueCost q 2 := by
  have t : minimum 2=(-32):=by decide +kernel
  rw [t]
  have ph : ((2:ℕ).totient:ℤ)=1:=by decide +kernel
  have hx:=axisCost 16 (-48) (-1) (∑i∈st 2,xc (q i)) (by norm_num) (by norm_num) (by norm_num)
  have hy:=axisCost 16 (-13) 0 (∑i∈st 2,yc (q i)) (by norm_num) (by norm_num) (by norm_num)
  simp only [charge,ticket,Finset.sum_neg_distrib,Finset.sum_add_distrib,←Finset.mul_sum,trueCost,ph]
  simp only [xc,yc] at hx hy ⊢
  linarith
def seq3 : List C := [5,11,14,17,20,23,29,32,35,41,44,47,8,26,38,2]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest3 : test expected (ticket 3) (16*((3:ℕ).totient:ℤ)) (minimum 3) seq3 [] 0 0 0=true := by decide +kernel
theorem local3 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 3≤charge ticket 3 q+16*trueCost q 3 := by
  apply physicalClub expected ticket 3 (minimum 3) q ok seq3 (by decide +kernel) (by decide +kernel) _ trueTest3
  have nn : ∀ i s:C,0≤ticket 3 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq4 : List C := [7,11,19,23,27,35,39,43,47,15,31,3]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest4 : test expected (ticket 4) (16*((4:ℕ).totient:ℤ)) (minimum 4) seq4 [] 0 0 0=true := by decide +kernel
theorem local4 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 4≤charge ticket 4 q+16*trueCost q 4 := by
  apply physicalClub expected ticket 4 (minimum 4) q ok seq4 (by decide +kernel) (by decide +kernel) _ trueTest4
  have nn : ∀ i s:C,0≤ticket 4 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq5 : List C := [14,19,29,34,39,44,4,24,9]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest5 : test expected (ticket 5) (16*((5:ℕ).totient:ℤ)) (minimum 5) seq5 [] 0 0 0=true := by decide +kernel
theorem local5 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 5≤charge ticket 5 q+16*trueCost q 5 := by
  apply physicalClub expected ticket 5 (minimum 5) q ok seq5 (by decide +kernel) (by decide +kernel) _ trueTest5
  have nn : ∀ i s:C,0≤ticket 5 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq6 : List C := [5,11,17,23,29,35,41,47]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest6 : test expected (ticket 6) (16*((6:ℕ).totient:ℤ)) (minimum 6) seq6 [] 0 0 0=true := by decide +kernel
theorem local6 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 6≤charge ticket 6 q+16*trueCost q 6 := by
  apply physicalClub expected ticket 6 (minimum 6) q ok seq6 (by decide +kernel) (by decide +kernel) _ trueTest6
  have nn : ∀ i s:C,0≤ticket 6 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq7 : List C := [13,20,27,34,41,48,6]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest7 : test expected (ticket 7) (16*((7:ℕ).totient:ℤ)) (minimum 7) seq7 [] 0 0 0=true := by decide +kernel
theorem local7 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 7≤charge ticket 7 q+16*trueCost q 7 := by
  apply physicalClub expected ticket 7 (minimum 7) q ok seq7 (by decide +kernel) (by decide +kernel) _ trueTest7
  have nn : ∀ i s:C,0≤ticket 7 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq8 : List C := [7,23,39,47,31,15]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest8 : test expected (ticket 8) (16*((8:ℕ).totient:ℤ)) (minimum 8) seq8 [] 0 0 0=true := by decide +kernel
theorem local8 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 8≤charge ticket 8 q+16*trueCost q 8 := by
  apply physicalClub expected ticket 8 (minimum 8) q ok seq8 (by decide +kernel) (by decide +kernel) _ trueTest8
  have nn : ∀ i s:C,0≤ticket 8 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq9 : List C := [17,35,44,8,26]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest9 : test expected (ticket 9) (16*((9:ℕ).totient:ℤ)) (minimum 9) seq9 [] 0 0 0=true := by decide +kernel
theorem local9 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 9≤charge ticket 9 q+16*trueCost q 9 := by
  apply physicalClub expected ticket 9 (minimum 9) q ok seq9 (by decide +kernel) (by decide +kernel) _ trueTest9
  have nn : ∀ i s:C,0≤ticket 9 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq10 : List C := [19,29,39,9]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest10 : test expected (ticket 10) (16*((10:ℕ).totient:ℤ)) (minimum 10) seq10 [] 0 0 0=true := by decide +kernel
theorem local10 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 10≤charge ticket 10 q+16*trueCost q 10 := by
  apply physicalClub expected ticket 10 (minimum 10) q ok seq10 (by decide +kernel) (by decide +kernel) _ trueTest10
  have nn : ∀ i s:C,0≤ticket 10 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq11 : List C := [21,32,43,10]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest11 : test expected (ticket 11) (16*((11:ℕ).totient:ℤ)) (minimum 11) seq11 [] 0 0 0=true := by decide +kernel
theorem local11 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 11≤charge ticket 11 q+16*trueCost q 11 := by
  apply physicalClub expected ticket 11 (minimum 11) q ok seq11 (by decide +kernel) (by decide +kernel) _ trueTest11
  have nn : ∀ i s:C,0≤ticket 11 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq12 : List C := [11,23,35,47]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest12 : test expected (ticket 12) (16*((12:ℕ).totient:ℤ)) (minimum 12) seq12 [] 0 0 0=true := by decide +kernel
theorem local12 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 12≤charge ticket 12 q+16*trueCost q 12 := by
  apply physicalClub expected ticket 12 (minimum 12) q ok seq12 (by decide +kernel) (by decide +kernel) _ trueTest12
  have nn : ∀ i s:C,0≤ticket 12 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq13 : List C := [25,38,12]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest13 : test expected (ticket 13) (16*((13:ℕ).totient:ℤ)) (minimum 13) seq13 [] 0 0 0=true := by decide +kernel
theorem local13 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 13≤charge ticket 13 q+16*trueCost q 13 := by
  apply physicalClub expected ticket 13 (minimum 13) q ok seq13 (by decide +kernel) (by decide +kernel) _ trueTest13
  have nn : ∀ i s:C,0≤ticket 13 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq14 : List C := [13,27,41]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest14 : test expected (ticket 14) (16*((14:ℕ).totient:ℤ)) (minimum 14) seq14 [] 0 0 0=true := by decide +kernel
theorem local14 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 14≤charge ticket 14 q+16*trueCost q 14 := by
  apply physicalClub expected ticket 14 (minimum 14) q ok seq14 (by decide +kernel) (by decide +kernel) _ trueTest14
  have nn : ∀ i s:C,0≤ticket 14 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq15 : List C := [14,29,44]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest15 : test expected (ticket 15) (16*((15:ℕ).totient:ℤ)) (minimum 15) seq15 [] 0 0 0=true := by decide +kernel
theorem local15 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 15≤charge ticket 15 q+16*trueCost q 15 := by
  apply physicalClub expected ticket 15 (minimum 15) q ok seq15 (by decide +kernel) (by decide +kernel) _ trueTest15
  have nn : ∀ i s:C,0≤ticket 15 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq16 : List C := [47,15,31]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest16 : test expected (ticket 16) (16*((16:ℕ).totient:ℤ)) (minimum 16) seq16 [] 0 0 0=true := by decide +kernel
theorem local16 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 16≤charge ticket 16 q+16*trueCost q 16 := by
  apply physicalClub expected ticket 16 (minimum 16) q ok seq16 (by decide +kernel) (by decide +kernel) _ trueTest16
  have nn : ∀ i s:C,0≤ticket 16 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq17 : List C := [16,33]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest17 : test expected (ticket 17) (16*((17:ℕ).totient:ℤ)) (minimum 17) seq17 [] 0 0 0=true := by decide +kernel
theorem local17 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 17≤charge ticket 17 q+16*trueCost q 17 := by
  apply physicalClub expected ticket 17 (minimum 17) q ok seq17 (by decide +kernel) (by decide +kernel) _ trueTest17
  have nn : ∀ i s:C,0≤ticket 17 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq18 : List C := [17,35]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest18 : test expected (ticket 18) (16*((18:ℕ).totient:ℤ)) (minimum 18) seq18 [] 0 0 0=true := by decide +kernel
theorem local18 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 18≤charge ticket 18 q+16*trueCost q 18 := by
  apply physicalClub expected ticket 18 (minimum 18) q ok seq18 (by decide +kernel) (by decide +kernel) _ trueTest18
  have nn : ∀ i s:C,0≤ticket 18 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq19 : List C := [18,37]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest19 : test expected (ticket 19) (16*((19:ℕ).totient:ℤ)) (minimum 19) seq19 [] 0 0 0=true := by decide +kernel
theorem local19 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 19≤charge ticket 19 q+16*trueCost q 19 := by
  apply physicalClub expected ticket 19 (minimum 19) q ok seq19 (by decide +kernel) (by decide +kernel) _ trueTest19
  have nn : ∀ i s:C,0≤ticket 19 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq20 : List C := [19,39]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest20 : test expected (ticket 20) (16*((20:ℕ).totient:ℤ)) (minimum 20) seq20 [] 0 0 0=true := by decide +kernel
theorem local20 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 20≤charge ticket 20 q+16*trueCost q 20 := by
  apply physicalClub expected ticket 20 (minimum 20) q ok seq20 (by decide +kernel) (by decide +kernel) _ trueTest20
  have nn : ∀ i s:C,0≤ticket 20 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq21 : List C := [20,41]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest21 : test expected (ticket 21) (16*((21:ℕ).totient:ℤ)) (minimum 21) seq21 [] 0 0 0=true := by decide +kernel
theorem local21 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 21≤charge ticket 21 q+16*trueCost q 21 := by
  apply physicalClub expected ticket 21 (minimum 21) q ok seq21 (by decide +kernel) (by decide +kernel) _ trueTest21
  have nn : ∀ i s:C,0≤ticket 21 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq22 : List C := [21,43]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest22 : test expected (ticket 22) (16*((22:ℕ).totient:ℤ)) (minimum 22) seq22 [] 0 0 0=true := by decide +kernel
theorem local22 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 22≤charge ticket 22 q+16*trueCost q 22 := by
  apply physicalClub expected ticket 22 (minimum 22) q ok seq22 (by decide +kernel) (by decide +kernel) _ trueTest22
  have nn : ∀ i s:C,0≤ticket 22 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq23 : List C := [45,22]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest23 : test expected (ticket 23) (16*((23:ℕ).totient:ℤ)) (minimum 23) seq23 [] 0 0 0=true := by decide +kernel
theorem local23 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 23≤charge ticket 23 q+16*trueCost q 23 := by
  apply physicalClub expected ticket 23 (minimum 23) q ok seq23 (by decide +kernel) (by decide +kernel) _ trueTest23
  have nn : ∀ i s:C,0≤ticket 23 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq24 : List C := [23,47]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest24 : test expected (ticket 24) (16*((24:ℕ).totient:ℤ)) (minimum 24) seq24 [] 0 0 0=true := by decide +kernel
theorem local24 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 24≤charge ticket 24 q+16*trueCost q 24 := by
  apply physicalClub expected ticket 24 (minimum 24) q ok seq24 (by decide +kernel) (by decide +kernel) _ trueTest24
  have nn : ∀ i s:C,0≤ticket 24 i s:=by decide +kernel
  exact fun i s _ => nn i s
theorem summed (q:Equiv.Perm C) (fit:∀i,q i∈expected i) : trueScore q≤57192 := by
  apply addAll expected ticket minimum paidRow paidSeat q fit
  · intro d hd
    obtain ⟨le,hi⟩:=Finset.mem_Icc.mp hd
    interval_cases d
    · exact local1 q
    · exact local2 q
    · exact local3 q fit
    · exact local4 q fit
    · exact local5 q fit
    · exact local6 q fit
    · exact local7 q fit
    · exact local8 q fit
    · exact local9 q fit
    · exact local10 q fit
    · exact local11 q fit
    · exact local12 q fit
    · exact local13 q fit
    · exact local14 q fit
    · exact local15 q fit
    · exact local16 q fit
    · exact local17 q fit
    · exact local18 q fit
    · exact local19 q fit
    · exact local20 q fit
    · exact local21 q fit
    · exact local22 q fit
    · exact local23 q fit
    · exact local24 q fit
  · have all : ∀ i s:C,s∈expected i → 16*value W i.val*r s.val+cellPay ticket i s≤paidRow i+paidSeat s := by decide +kernel
    exact all
  · decide +kernel
end ChartHit35hit14
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
 intro g inj a47 a23 a35 a41 a11 a17 a44 a19 a29 a39 a20 a27 a43 a21 a32 a5 a14 a7
 let idx:=SevenOneOriginalBoard.idx
 let q:Equiv.Perm Cell:=Equiv.ofBijective (fun i=>idx (g i))
   ⟨fun _ _ h=>inj (SevenOneOriginalBoard.idxSep _ _ h),
    (Finite.injective_iff_surjective_of_equiv (Equiv.refl Cell)).mp (fun _ _ h=>inj (SevenOneOriginalBoard.idxSep _ _ h))⟩
 have coords (i:Cell):q i=idx (g i):=rfl
 have h47:q 47=0:=by rw [coords,a47];rfl
 have h23:q 23=48:=by rw [coords,a23];rfl
 have h35:q 35=6:=by rw [coords,a35];rfl
 have h41:q 41=42:=by rw [coords,a41];rfl
 have h11:q 11=35:=by rw [coords,a11];rfl
 have h17:q 17=43:=by rw [coords,a17];rfl
 have h44:q 44=7:=by rw [coords,a44];rfl
 have h19:q 19=47:=by rw [coords,a19];rfl
 have h29:q 29=13:=by rw [coords,a29];rfl
 have h39:q 39=1:=by rw [coords,a39];rfl
 have h20:q 20=5:=by rw [coords,a20];rfl
 have h27:q 27=2:=by rw [coords,a27];rfl
 have h43:q 43=41:=by rw [coords,a43];rfl
 have h21:q 21=14:=by rw [coords,a21];rfl
 have h32:q 32=3:=by rw [coords,a32];rfl
 have h5:q 5=4:=by rw [coords,a5];rfl
 have h14:q 14=44:=by rw [coords,a14];rfl
 have h7:q 7=21:=by rw [coords,a7];rfl
 have solved : trueScore q ≤ 57192 :=
   if a : q 34 = 40 then
     if b : q 13 = 20 then
       ChartHit35hit14.summed q (ChartHit35hit14.enter q h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h32 h5 h14 h7 a b)
     else
       ChartHit35miss14.summed q (ChartHit35miss14.enter q h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h32 h5 h14 h7 a b)
   else
     ChartMiss35.summed q (ChartMiss35.enter q h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h32 h5 h14 h7 a)
 change SevenMixedOriginalObjective.registered g≤4*(57192:ℤ)
 have eq:SevenMixedOriginalObjective.registered g=4*trueScore q:=SevenOneOriginalBoard.scale g
 omega
