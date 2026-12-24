import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open scoped BigOperators
open Finset
/- Exact one-file bound for the forward-order room with tile 28 at (0,2), tile 33 away from (0,3) and tile 14 at (4,6). The doubled-coordinate score is at most four times 57,192. An integer tile/chair invoice and 24 verified divisor costs give score at most 915085/16 before rounding. This proof assumes no child theorem. The centered divisor accounting is prior work, including Pavlovsky and Magicalliuning; geometric reductions are due to thehalvo, sbkoth and meishijin10086. -/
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
namespace SevenWinningForwardSecondRefinementPrintedSecondCase
abbrev CurrentRegisteredSecondCaseForTheWinningOrder : Prop := OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
theorem receiver (every : ∀q:Equiv.Perm Cell,q 47=0 → q 23=48 → q 35=6 → q 41=42 → q 11=35 → q 17=43 → q 44=7 → q 19=47 → q 29=13 → q 39=1 → q 20=5 → q 27=2 → q 43=41 → q 21=14 → q 13=34 → q 32≠3 → trueScore q≤57192) : CurrentRegisteredSecondCaseForTheWinningOrder := by
 intro g inj a48 a24 a36 a42 a12 a18 a45 a20 a30 a40 a21 a28 a44 a22 excluded0 a14
 let idx:=SevenOneOriginalBoard.idx
 let q:Equiv.Perm Cell:=Equiv.ofBijective (fun i=>idx (g i))
   ⟨fun _ _ h=>inj (SevenOneOriginalBoard.idxSep _ _ h),
    (Finite.injective_iff_surjective_of_equiv (Equiv.refl Cell)).mp (fun _ _ h=>inj (SevenOneOriginalBoard.idxSep _ _ h))⟩
 have coords (i:Cell):q i=idx (g i):=rfl
 have p48:q 47=0:=by rw [coords,a48];rfl
 have p24:q 23=48:=by rw [coords,a24];rfl
 have p36:q 35=6:=by rw [coords,a36];rfl
 have p42:q 41=42:=by rw [coords,a42];rfl
 have p12:q 11=35:=by rw [coords,a12];rfl
 have p18:q 17=43:=by rw [coords,a18];rfl
 have p45:q 44=7:=by rw [coords,a45];rfl
 have p20:q 19=47:=by rw [coords,a20];rfl
 have p30:q 29=13:=by rw [coords,a30];rfl
 have p40:q 39=1:=by rw [coords,a40];rfl
 have p21:q 20=5:=by rw [coords,a21];rfl
 have p28:q 27=2:=by rw [coords,a28];rfl
 have p44:q 43=41:=by rw [coords,a44];rfl
 have p22:q 21=14:=by rw [coords,a22];rfl
 have p14:q 13=34:=by rw [coords,a14];rfl
 have n0:q 32≠3:=by
  intro equality
  apply excluded0
  apply SevenOneOriginalBoard.idxSep
  exact equality
 have solved:=every q p48 p24 p36 p42 p12 p18 p45 p20 p30 p40 p21 p28 p44 p22 p14 n0
 change SevenMixedOriginalObjective.registered g≤4*(57192:ℤ)
 have eq:SevenMixedOriginalObjective.registered g=4*trueScore q:=SevenOneOriginalBoard.scale g
 omega
def freeSeats : List Cell := [3,4,8,9,10,11,12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,36,37,38,39,40,44,45,46]
def limitedSeats : List Cell := [4,8,9,10,11,12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,36,37,38,39,40,44,45,46]
def expected (i:Cell) : List Cell := if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [35] else if i=17 then [43] else if i=44 then [7] else if i=19 then [47] else if i=29 then [13] else if i=39 then [1] else if i=20 then [5] else if i=27 then [2] else if i=43 then [41] else if i=21 then [14] else if i=13 then [34] else if i=32 then limitedSeats else freeSeats
theorem enter (q:Equiv.Perm Cell) (p47:q 47=0) (p23:q 23=48) (p35:q 35=6) (p41:q 41=42) (p11:q 11=35) (p17:q 17=43) (p44:q 44=7) (p19:q 19=47) (p29:q 29=13) (p39:q 39=1) (p20:q 20=5) (p27:q 27=2) (p43:q 43=41) (p21:q 21=14) (p13:q 13=34) (n0:q 32≠3) : ∀i,q i∈expected i:=by
 intro i
 unfold expected
 by_cases e47:i=47
 · subst i;change q 47∈([0]:List Cell);exact List.mem_singleton.mpr p47
 simp only [if_neg e47]
 by_cases e23:i=23
 · subst i;change q 23∈([48]:List Cell);exact List.mem_singleton.mpr p23
 simp only [if_neg e23]
 by_cases e35:i=35
 · subst i;change q 35∈([6]:List Cell);exact List.mem_singleton.mpr p35
 simp only [if_neg e35]
 by_cases e41:i=41
 · subst i;change q 41∈([42]:List Cell);exact List.mem_singleton.mpr p41
 simp only [if_neg e41]
 by_cases e11:i=11
 · subst i;change q 11∈([35]:List Cell);exact List.mem_singleton.mpr p11
 simp only [if_neg e11]
 by_cases e17:i=17
 · subst i;change q 17∈([43]:List Cell);exact List.mem_singleton.mpr p17
 simp only [if_neg e17]
 by_cases e44:i=44
 · subst i;change q 44∈([7]:List Cell);exact List.mem_singleton.mpr p44
 simp only [if_neg e44]
 by_cases e19:i=19
 · subst i;change q 19∈([47]:List Cell);exact List.mem_singleton.mpr p19
 simp only [if_neg e19]
 by_cases e29:i=29
 · subst i;change q 29∈([13]:List Cell);exact List.mem_singleton.mpr p29
 simp only [if_neg e29]
 by_cases e39:i=39
 · subst i;change q 39∈([1]:List Cell);exact List.mem_singleton.mpr p39
 simp only [if_neg e39]
 by_cases e20:i=20
 · subst i;change q 20∈([5]:List Cell);exact List.mem_singleton.mpr p20
 simp only [if_neg e20]
 by_cases e27:i=27
 · subst i;change q 27∈([2]:List Cell);exact List.mem_singleton.mpr p27
 simp only [if_neg e27]
 by_cases e43:i=43
 · subst i;change q 43∈([41]:List Cell);exact List.mem_singleton.mpr p43
 simp only [if_neg e43]
 by_cases e21:i=21
 · subst i;change q 21∈([14]:List Cell);exact List.mem_singleton.mpr p21
 simp only [if_neg e21]
 by_cases e13:i=13
 · subst i;change q 13∈([34]:List Cell);exact List.mem_singleton.mpr p13
 simp only [if_neg e13]
 have vacant:q i∉([0,48,6,42,35,43,7,47,13,1,5,2,41,14,34]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with h47|h23|h35|h41|h11|h17|h44|h19|h29|h39|h20|h27|h43|h21|h13
  · exact e47 (q.injective (h47.trans p47.symm))
  · exact e23 (q.injective (h23.trans p23.symm))
  · exact e35 (q.injective (h35.trans p35.symm))
  · exact e41 (q.injective (h41.trans p41.symm))
  · exact e11 (q.injective (h11.trans p11.symm))
  · exact e17 (q.injective (h17.trans p17.symm))
  · exact e44 (q.injective (h44.trans p44.symm))
  · exact e19 (q.injective (h19.trans p19.symm))
  · exact e29 (q.injective (h29.trans p29.symm))
  · exact e39 (q.injective (h39.trans p39.symm))
  · exact e20 (q.injective (h20.trans p20.symm))
  · exact e27 (q.injective (h27.trans p27.symm))
  · exact e43 (q.injective (h43.trans p43.symm))
  · exact e21 (q.injective (h21.trans p21.symm))
  · exact e13 (q.injective (h13.trans p13.symm))
 have allFree : ∀s:Cell,s∉([0,48,6,42,35,43,7,47,13,1,5,2,41,14,34]:List Cell) → s∈freeSeats:=by decide +kernel
 by_cases partly:i=32
 · subst i
   simp only [if_pos rfl]
   have allowedSeat : ∀u:Cell,u∉([0,48,6,42,35,43,7,47,13,1,5,2,41,14,34]:List Cell) → u≠3 → u∈limitedSeats:=by decide +kernel
   exact allowedSeat (q 32) vacant n0
 simp only [if_neg partly]
 exact allFree (q i) vacant
end SevenWinningForwardSecondRefinementPrintedSecondCase

namespace OneOriginalInvoice
open ClosedPhysicalRoom SevenNearOriginalMessages
open SevenWinningForwardSecondRefinementPrintedSecondCase
def p4r3 : Array ℤ := #[0,0,0,141,141,0,0,0,141,97,97,0,141,0,0,109,141,141,141,0,141,141,141,141,141,141,134,141,141,141,141,141,141,32,0,0,141,141,141,44,141,0,0,0,141,141,141,0,0]
def p4r7 : Array ℤ := #[0,0,0,114,70,0,0,0,204,268,268,268,0,0,0,268,268,268,268,268,0,236,268,268,268,268,268,128,268,268,268,268,268,268,0,0,195,268,268,268,81,0,0,0,145,145,168,0,0]
def p4r15 : Array ℤ := #[0,0,0,268,268,0,0,0,268,268,268,268,268,0,0,268,268,268,268,268,0,268,268,268,268,268,268,32,268,268,268,268,268,268,0,0,268,268,268,268,268,0,0,0,198,155,113,0,0]
def p4r31 : Array ℤ := #[0,0,0,268,268,0,0,0,268,268,268,268,268,0,0,268,268,268,268,268,0,268,268,268,268,268,268,32,268,268,268,268,268,268,0,0,268,268,268,268,268,0,0,0,198,155,113,0,0]
def p5r4 : Array ℤ := #[0,0,0,166,166,0,0,0,166,166,0,95,166,0,0,166,166,166,166,95,166,166,44,166,166,166,37,166,166,166,166,166,166,127,0,0,166,166,74,138,166,0,0,0,166,166,166,0,0]
def p5r9 : Array ℤ := #[0,0,0,299,299,0,0,0,299,299,299,299,299,0,0,299,299,299,299,299,299,160,299,299,299,299,299,299,0,299,299,299,299,299,0,0,55,299,299,299,299,0,0,0,299,299,299,0,0]
def p5r14 : Array ℤ := #[0,0,0,262,262,0,0,0,262,262,262,262,262,0,0,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,262,0,0,262,262,262,262,262,0,0,0,0,69,141,0,0]
def p5r24 : Array ℤ := #[0,0,0,166,166,0,0,0,166,166,0,95,166,0,0,166,166,166,166,95,166,166,44,166,166,166,37,166,166,166,166,166,166,127,0,0,166,166,74,138,166,0,0,0,166,166,166,0,0]
def p5r34 : Array ℤ := #[0,0,0,88,151,0,0,0,139,280,280,280,280,0,0,280,280,280,280,280,280,39,280,280,280,280,280,179,0,280,280,280,280,280,0,0,88,280,280,280,280,0,0,0,18,103,280,0,0]
def p6r5 : Array ℤ := #[0,0,0,1312,1408,0,0,0,896,1120,1280,1376,1408,0,0,800,1024,1184,1280,1312,1280,352,640,864,1024,1120,1152,1120,128,416,640,800,896,928,0,0,128,352,512,608,640,0,0,0,0,160,256,0,0]
def p7r6 : Array ℤ := #[0,0,0,289,289,0,0,0,289,97,1,0,289,0,0,109,289,289,289,0,289,289,45,289,289,289,38,289,289,141,289,289,289,32,0,0,289,141,75,43,289,0,0,0,289,289,289,0,0]
def p7r34 : Array ℤ := #[0,0,0,96,0,0,0,0,290,364,364,364,101,0,0,364,364,364,364,364,90,295,364,364,364,364,364,127,333,364,364,364,364,364,0,0,364,364,364,364,75,0,0,0,364,268,273,0,0]
def p7r48 : Array ℤ := #[0,0,0,289,289,0,0,0,289,97,1,0,289,0,0,109,289,289,289,0,289,289,45,289,289,289,38,289,289,141,289,289,289,32,0,0,289,141,75,43,289,0,0,0,289,289,289,0,0]
def p8r7 : Array ℤ := #[0,0,0,0,107,0,0,0,58,411,411,411,214,0,0,411,411,411,411,411,395,27,411,411,411,411,411,107,91,411,411,411,411,411,0,0,91,411,411,411,107,0,0,0,263,155,411,0,0]
def p8r15 : Array ℤ := #[0,0,0,320,320,0,0,0,320,320,320,320,320,0,0,320,320,320,320,320,16,320,320,320,320,320,320,80,320,320,320,320,320,320,0,0,320,320,320,320,320,0,0,0,0,192,256,0,0]
def p8r31 : Array ℤ := #[0,0,0,320,320,0,0,0,320,320,320,320,320,0,0,320,320,320,320,320,16,320,320,320,320,320,320,80,320,320,320,320,320,320,0,0,320,320,320,320,320,0,0,0,0,192,256,0,0]
def p9r8 : Array ℤ := #[0,0,0,504,712,0,0,0,0,849,1058,721,392,0,0,854,2055,672,2024,684,418,633,1088,3025,768,2995,1021,514,867,843,2011,2988,1981,672,0,0,437,533,437,678,278,0,0,0,842,559,662,0,0]
def p9r26 : Array ℤ := #[0,0,0,0,807,0,0,0,596,945,1153,817,487,0,0,950,2150,3127,2120,780,951,729,1184,3121,4097,3090,1116,609,963,436,2107,3084,2076,768,0,0,532,901,1140,773,374,0,0,0,937,654,558,0,0]
def p10r9 : Array ℤ := #[0,0,0,704,256,0,0,0,1792,1600,1280,832,256,0,0,2240,2048,1728,1280,704,0,2624,2560,2368,2048,1600,1024,320,2816,2752,2560,2240,1792,1216,0,0,2816,2624,2304,1856,1280,0,0,0,2560,2240,1792,0,0]
def p11r10 : Array ℤ := #[0,0,0,1537,2113,0,0,0,478,481,0,160,1126,0,0,493,653,365,653,384,544,1686,397,1293,1933,160,256,384,2294,525,365,365,256,416,0,0,365,525,365,365,365,0,0,0,365,1724,365,0,0]
def p11r32 : Array ℤ := #[0,0,0,0,179,0,0,0,288,1116,1485,988,179,0,0,1122,544,3939,2772,951,147,160,1516,384,5069,3902,1448,51,0,1110,544,704,2728,940,0,0,224,1073,1472,945,66,0,0,0,309,186,450,0,0]
def p13r12 : Array ℤ := #[0,0,0,279,279,0,0,0,279,192,0,94,279,0,0,203,171,279,171,94,279,279,43,279,279,279,37,279,279,235,171,279,171,126,0,0,279,235,74,138,279,0,0,0,279,279,279,0,0]
def p13r25 : Array ℤ := #[0,0,0,117,353,0,0,0,74,341,353,244,26,0,0,353,353,353,353,244,353,266,353,353,353,353,353,239,353,353,353,353,353,276,0,0,97,353,353,288,0,0,0,0,353,304,353,0,0]
def p13r38 : Array ℤ := #[0,0,0,129,241,0,0,0,222,353,353,353,113,0,0,353,353,353,353,353,353,258,353,353,353,353,353,139,353,353,353,353,353,353,0,0,158,353,353,353,0,0,0,0,353,184,353,0,0]
def p15r14 : Array ℤ := #[0,0,0,128,0,0,0,0,1280,1664,1792,1664,1280,0,0,2688,3072,3200,3072,2688,2048,3200,3840,4224,4352,4224,3840,3200,4096,4736,5120,5248,5120,4736,0,0,5376,5760,5888,5760,5376,0,0,0,6144,6272,6144,0,0]
def p16r15 : Array ℤ := #[0,0,0,553,1171,0,0,0,0,4020,1193,3922,1705,0,0,4032,6880,8416,6880,3922,1961,128,4832,8416,2048,8416,2217,2089,1353,4064,6880,8416,6880,3954,0,0,1280,4064,4862,3966,1705,0,0,0,1792,1920,1792,0,0]
def p16r31 : Array ℤ := #[0,0,0,1492,937,0,0,0,0,4020,1193,3923,1705,0,0,4032,6880,8416,6880,3923,1961,128,1024,8416,2048,8416,2217,2089,1353,4064,6880,8416,6880,3955,0,0,1280,4064,4863,3967,1705,0,0,0,1792,1920,1792,0,0]
def p17r16 : Array ℤ := #[0,0,0,384,2753,0,0,0,577,481,225,384,480,0,0,493,269,384,128,384,640,2199,269,384,384,0,263,384,384,525,269,44,269,416,0,0,551,525,300,428,503,0,0,0,300,2236,300,0,0]
def p17r33 : Array ℤ := #[0,0,0,84,564,0,0,0,137,212,340,115,89,0,0,224,1152,2048,1152,115,256,393,384,2048,2944,2048,371,366,0,256,1152,2048,1152,147,0,0,160,256,415,159,63,0,0,0,0,431,965,0,0]
def p19r18 : Array ℤ := #[0,0,0,1844,228,0,0,0,1417,532,340,435,723,0,0,544,512,864,288,435,2702,864,384,0,1664,1088,377,1966,864,576,288,0,512,467,0,0,1440,576,415,479,1343,0,0,0,864,2031,864,0,0]
def p19r37 : Array ℤ := #[0,0,0,161,0,0,0,0,118,385,577,288,0,0,0,397,1517,2477,576,288,635,311,621,288,3437,2477,576,283,599,429,1517,2477,1517,320,0,0,141,429,652,332,44,0,0,0,636,348,818,0,0]
def p23r22 : Array ℤ := #[0,0,0,1781,985,0,0,0,1333,981,805,883,1433,0,0,981,1344,2048,1344,883,1433,1221,960,0,1433,2048,954,1433,1433,1024,672,1433,554,915,0,0,1376,1024,991,927,1258,0,0,0,1433,1343,2693,0,0]
def p23r45 : Array ℤ := #[0,0,0,33,0,0,0,0,118,769,1089,672,0,0,0,781,2285,3373,2285,672,379,70,422,3373,4461,3373,1126,155,141,813,2285,3373,2285,704,0,0,141,813,571,715,43,0,0,0,391,219,43,0,0]
def ticket (d:ℕ) (i s:C) : ℤ :=
 match d with
 | 3 => -((-22)*xc s+(-15)*yc s)
 | 4 => match i.val with
   | 3 => (p4r3[s.val]?).getD 0
   | 7 => (p4r7[s.val]?).getD 0
   | 15 => (p4r15[s.val]?).getD 0
   | 31 => (p4r31[s.val]?).getD 0
   | _ => 0
 | 5 => match i.val with
   | 4 => (p5r4[s.val]?).getD 0
   | 9 => (p5r9[s.val]?).getD 0
   | 14 => (p5r14[s.val]?).getD 0
   | 24 => (p5r24[s.val]?).getD 0
   | 34 => (p5r34[s.val]?).getD 0
   | _ => 0
 | 6 => match i.val with
   | 5 => (p6r5[s.val]?).getD 0
   | _ => 0
 | 7 => match i.val with
   | 6 => (p7r6[s.val]?).getD 0
   | 34 => (p7r34[s.val]?).getD 0
   | 48 => (p7r48[s.val]?).getD 0
   | _ => 0
 | 8 => match i.val with
   | 7 => (p8r7[s.val]?).getD 0
   | 15 => (p8r15[s.val]?).getD 0
   | 31 => (p8r31[s.val]?).getD 0
   | _ => 0
 | 9 => match i.val with
   | 8 => (p9r8[s.val]?).getD 0
   | 26 => (p9r26[s.val]?).getD 0
   | _ => 0
 | 10 => match i.val with
   | 9 => (p10r9[s.val]?).getD 0
   | _ => 0
 | 11 => match i.val with
   | 10 => (p11r10[s.val]?).getD 0
   | 32 => (p11r32[s.val]?).getD 0
   | _ => 0
 | 13 => match i.val with
   | 12 => (p13r12[s.val]?).getD 0
   | 25 => (p13r25[s.val]?).getD 0
   | 38 => (p13r38[s.val]?).getD 0
   | _ => 0
 | 15 => match i.val with
   | 14 => (p15r14[s.val]?).getD 0
   | _ => 0
 | 16 => match i.val with
   | 15 => (p16r15[s.val]?).getD 0
   | 31 => (p16r31[s.val]?).getD 0
   | _ => 0
 | 17 => match i.val with
   | 16 => (p17r16[s.val]?).getD 0
   | 33 => (p17r33[s.val]?).getD 0
   | _ => 0
 | 19 => match i.val with
   | 18 => (p19r18[s.val]?).getD 0
   | 37 => (p19r37[s.val]?).getD 0
   | _ => 0
 | 23 => match i.val with
   | 22 => (p23r22[s.val]?).getD 0
   | 45 => (p23r45[s.val]?).getD 0
   | _ => 0
 | _ => 0
def floorTable : Array ℤ := #[0,0,0,0,521,317,1440,408,427,1142,2880,704,64,352,192,6400,4009,640,96,864,0,192,160,1376,0]
def minimum (d:ℕ) : ℤ := (floorTable[d]?).getD 0
def rows : Array ℤ := #[-1568,-800,-507,621,-244,4729,141,3549,2434,6646,365,33487,-245,21280,12536,8972,-275,33940,96,34320,30540,21280,1184,57999,-244,1825,2529,25120,-1568,40977,-1568,8972,3501,1376,4484,58443,-1568,1869,2923,39312,-1568,59061,-1568,32656,35479,2893,-1568,64689,141]
def chairs : Array ℤ := #[0,0,0,13989,15988,0,0,0,12201,7237,5685,7139,12153,0,0,7249,3136,2352,3136,7139,16206,14139,5729,2353,1568,2352,5722,14110,16171,7281,3137,2353,3136,7171,0,0,12225,7281,5759,7183,12127,0,0,0,16219,14175,16390,0,0]
def paidRow (i:C) : ℤ := (rows[i.val]?).getD 0
def paidSeat (s:C) : ℤ := (chairs[s.val]?).getD 0
theorem local1 (q:Equiv.Perm C) : minimum 1 ≤ charge ticket 1 q + 16*trueCost q 1 := by
  have t : minimum 1=0 := by decide +kernel
  rw [t]
  simp only [charge,ticket,Finset.sum_const_zero,zero_add]
  unfold trueCost
  positivity
theorem local2 (q:Equiv.Perm C) : minimum 2 ≤ charge ticket 2 q + 16*trueCost q 2 := by
  have t : minimum 2=0 := by decide +kernel
  rw [t]
  simp only [charge,ticket,Finset.sum_const_zero,zero_add]
  unfold trueCost
  positivity
theorem local3 (q:Equiv.Perm C) : minimum 3 ≤ charge ticket 3 q + 16*trueCost q 3 := by
  have t : minimum 3=0:=by decide +kernel
  have ph : ((3:ℕ).totient:ℤ)=2:=by decide +kernel
  have xok:=linearNonneg (-22) (∑i∈st 3,xc (q i)) (by norm_num)
  have yok:=linearNonneg (-15) (∑i∈st 3,yc (q i)) (by norm_num)
  rw [t]
  simp only [charge,ticket,Finset.sum_neg_distrib,Finset.sum_add_distrib,←Finset.mul_sum,trueCost,ph]
  simp only [xc,yc] at xok yok ⊢
  linarith
def seq4 : List C := [11,19,23,27,35,39,43,47,15,31,7,3]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest4 : test expected (ticket 4) (16*((4:ℕ).totient:ℤ)) (minimum 4) seq4 [] 0 0 0=true := by decide +kernel
theorem local4 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 4≤charge ticket 4 q+16*trueCost q 4 := by
  apply physicalClub expected ticket 4 (minimum 4) q ok seq4 (by decide +kernel) (by decide +kernel) _ trueTest4
  have nn : ∀ i s:C,0≤ticket 4 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq5 : List C := [19,29,39,44,9,14,34,4,24]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest5 : test expected (ticket 5) (16*((5:ℕ).totient:ℤ)) (minimum 5) seq5 [] 0 0 0=true := by decide +kernel
theorem local5 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 5≤charge ticket 5 q+16*trueCost q 5 := by
  apply physicalClub expected ticket 5 (minimum 5) q ok seq5 (by decide +kernel) (by decide +kernel) _ trueTest5
  have nn : ∀ i s:C,0≤ticket 5 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq6 : List C := [11,17,23,29,35,41,47,5]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest6 : test expected (ticket 6) (16*((6:ℕ).totient:ℤ)) (minimum 6) seq6 [] 0 0 0=true := by decide +kernel
theorem local6 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 6≤charge ticket 6 q+16*trueCost q 6 := by
  apply physicalClub expected ticket 6 (minimum 6) q ok seq6 (by decide +kernel) (by decide +kernel) _ trueTest6
  have nn : ∀ i s:C,0≤ticket 6 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq7 : List C := [13,20,27,41,6,34,48]
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem trueTest7 : test expected (ticket 7) (16*((7:ℕ).totient:ℤ)) (minimum 7) seq7 [] 0 0 0=true := by decide +kernel
theorem local7 (q:Equiv.Perm C) (ok:∀i,q i∈expected i) : minimum 7≤charge ticket 7 q+16*trueCost q 7 := by
  apply physicalClub expected ticket 7 (minimum 7) q ok seq7 (by decide +kernel) (by decide +kernel) _ trueTest7
  have nn : ∀ i s:C,0≤ticket 7 i s:=by decide +kernel
  exact fun i s _ => nn i s
def seq8 : List C := [23,39,47,7,15,31]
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
def seq11 : List C := [21,43,32,10]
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
def seq13 : List C := [38,25,12]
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
def seq15 : List C := [29,44,14]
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
def seq17 : List C := [33,16]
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
end OneOriginalInvoice
open SevenNearOriginalMessages
namespace SevenWinningForwardSecondRefinementPrintedSecondCase
theorem finish : CurrentRegisteredSecondCaseForTheWinningOrder := by
 apply receiver
 intro q h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h13 n0
 exact OneOriginalInvoice.summed q (enter q h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 h13 n0)
end SevenWinningForwardSecondRefinementPrintedSecondCase

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := SevenWinningForwardSecondRefinementPrintedSecondCase.finish
