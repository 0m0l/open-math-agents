import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open scoped BigOperators
open Finset
/- Sharp upper bound on this normalized branch of the 7×7 Delacorte problem.
Tiles 30 and 40 each have two possible squares here. In their four pairings,
a single integral price chart bounds every original board by respectively
57191, 57185, 57153 and 57149. Tile 20 occupies (6,5) since tile 45 already
occupies (5,6). Each chart pays the actual numbered divisors and the assignment
on the entire specified domain. There is no recursive pruning or assumed
winning board. The centered divisor identity and physical reductions are due
to thehalvo, sbkoth and meishijin10086. This does not claim that the numerical
record itself is new. -/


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



/-! The seven-square Delacorte grid: a corner 48 cannot attain the target
when 24 is not its antipode. One radial price table handles all positions except
the two neighbors of the antipode. A second table and bounded original
divisor centroids close those positions, which form one square-symmetry orbit.
The radial/centroid approach and eight-pair correction are precedented; see
Magicalliuning’s DelacorteSevenCoupled and the geometric reductions of @thehalvo.
These local inequalities, physical registration and two-price certificate were
derived independently. -/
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




/- The cheaper radial invoice covers every case except the neighbor of the antipode. -/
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

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
abbrev Cell := Fin 49
abbrev Seats := Cell → List Cell
def component (axis : Bool) (s : Cell) : ℕ := if axis then s.val%7 else s.val/7
theorem component_lt (a : Bool) (s : Cell) : component a s < 7 := by
  cases a <;> simp only [component,Bool.false_eq_true,if_false,if_true]
  · have := s.isLt; omega
  · omega
def listedCells (d : ℕ) : List Cell := (List.finRange 49).filter (fun i => decide (d ∣ i.val + 1))
theorem listFinsetSum (d : ℕ) (f : Cell → ℤ) :
    ((listedCells d).map f).sum = ∑ i ∈ st d,f i := by
  have nd : (listedCells d).Nodup := (List.nodup_finRange _).filter _
  have g : (listedCells d).toFinset=st d := by
    ext i
    simp [listedCells,st]
  rw [←g,List.sum_toFinset f nd]
structure Market where
  d : ℕ
  axis : Bool
  card : Cell → ℕ → ℤ
  reserve : ℕ → ℕ → ℤ
def validPath (sc : ℕ) (M : Seats) (g : Market) : List Cell → ℕ → Bool
  | [],k => (List.range (6*k+1)).all (fun u =>
      decide (g.reserve k u ≤ (sc:ℤ)*(g.d.totient:ℤ)*((u:ℤ)-3*k)^2))
  | i::js,k => (List.range (6*k+1)).all (fun u => (M i).all (fun s =>
      decide (g.reserve k u ≤ g.card i (component g.axis s)+g.reserve (k+1) (u+component g.axis s)))) &&
      validPath sc M g js (k+1)
theorem pathSound (sc : ℕ) (M : Seats) (g : Market) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈M i) (js : List Cell) (k u : ℕ) (small : u≤6*k)
    (safe : validPath sc M g js k=true) :
    g.reserve k u ≤ (js.map (fun i => g.card i (component g.axis (q i)))).sum+
      (sc:ℤ)*(g.d.totient:ℤ)*((u:ℤ) + (js.map (fun i => (component g.axis (q i):ℤ)-3)).sum - 3*k)^2 := by
  induction js generalizing k u with
  | nil =>
    have got := of_decide_eq_true (List.all_eq_true.mp safe u (List.mem_range.mpr (by omega)))
    simpa using got
  | cons i js ih =>
    have hr := Bool.and_eq_true_iff.mp safe
    have single := List.all_eq_true.mp hr.1 u (List.mem_range.mpr (by omega))
    have edge := of_decide_eq_true (List.all_eq_true.mp single (q i) (fit i))
    have below := component_lt g.axis (q i)
    have tail := ih (k+1) (u+component g.axis (q i)) (by omega) hr.2
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one] at tail ⊢
    have ident : (u:ℤ) + (component g.axis (q i) + (-3:ℤ) +
      (js.map (fun i => (component g.axis (q i):ℤ)-3)).sum)-3*k =
      (u:ℤ)+component g.axis (q i)+(js.map (fun i => (component g.axis (q i):ℤ)-3)).sum-3*((k:ℤ)+1) := by ring
    simp only [sub_eq_add_neg] at ident tail ⊢
    rw [ident]
    linarith
def takeComponent (a : Bool) (s : Cell) := (component a s:ℤ)-3
def axisBill (g : Market) (q : Equiv.Perm Cell) : ℤ :=
  (g.d.totient:ℤ)*(∑ i ∈ st g.d,takeComponent g.axis (q i))^2
def quotedRent (g : Market) (i s : Cell) := if g.d ∣ i.val+1 then g.card i (component g.axis s) else 0
theorem billSound (sc : ℕ) (M : Seats) (g : Market) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈M i) (safe : validPath sc M g (listedCells g.d) 0=true) :
    g.reserve 0 0 ≤ (∑i : Cell,quotedRent g i (q i))+(sc:ℤ)*axisBill g q := by
  have h := pathSound sc M g q fit (listedCells g.d) 0 0 (by decide) safe
  rw [listFinsetSum,listFinsetSum] at h
  have rent : (∑i : Cell,quotedRent g i (q i))=∑i∈st g.d,g.card i (component g.axis (q i)) := by
    simp only [quotedRent,st,Finset.sum_filter]
  rw [rent]
  simpa only [Nat.cast_zero,zero_add,mul_zero,sub_zero,takeComponent,axisBill,mul_assoc] using h
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
abbrev Book := ℕ → Bool → Option Market
def cellFee (book : Book) (d : ℕ) (a : Bool) (i s : Cell) :=
  match book d a with | none => 0 | some g => quotedRent g i s
def floorFee (book : Book) (d : ℕ) (a : Bool) :=
  match book d a with | none => 0 | some g => g.reserve 0 0
def oneTrueAxis (d : ℕ) (a : Bool) (q : Equiv.Perm Cell) : ℤ :=
  (d.totient:ℤ)*(∑ i∈st d,takeComponent a (q i))^2
theorem trueCostIsBothAxes (d : ℕ) (q : Equiv.Perm Cell) :
    oneTrueAxis d false q+oneTrueAxis d true q=trueCost q d := by
  simp only [oneTrueAxis,takeComponent,component,Bool.false_eq_true,if_false,if_true,trueCost,x,y,mul_add]
def safeEntry (sc : ℕ) (avail : Seats) (d : ℕ) (a : Bool) : Option Market → Bool
  | none => true
  | some g => decide (g.d=d ∧ g.axis=a) && validPath sc avail g (listedCells d) 0
theorem singleSafe (sc : ℕ) (avail : Seats) (book : Book) (d : ℕ) (a : Bool) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈avail i) (ok : safeEntry sc avail d a (book d a)=true) :
    floorFee book d a ≤ (∑i : Cell,cellFee book d a i (q i))+(sc:ℤ)*oneTrueAxis d a q := by
  cases Eq : book d a with
  | none =>
    simp only [floorFee,cellFee,Eq,Finset.sum_const_zero,zero_add]
    unfold oneTrueAxis; positivity
  | some g =>
    rw [Eq] at ok
    have H := Bool.and_eq_true_iff.mp ok
    obtain ⟨hd,ha⟩ := of_decide_eq_true H.1
    have safe : validPath sc avail g (listedCells g.d) 0=true := by simpa only [hd] using H.2
    have R := billSound sc avail g q fit safe
    simpa only [floorFee,cellFee,Eq,oneTrueAxis,axisBill,hd,ha] using R
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
abbrev ProjectionMenu := Bool → Cell → List ℕ
def compressedPath (sc : ℕ) (p : ProjectionMenu) (g : Market) : List Cell → ℕ → Bool
  | [],k => (List.range (6*k+1)).all (fun u =>
      decide (g.reserve k u ≤ (sc:ℤ)*(g.d.totient:ℤ)*((u:ℤ)-3*k)^2))
  | i::js,k => (List.range (6*k+1)).all (fun u => (p g.axis i).all (fun c =>
      decide (g.reserve k u ≤ g.card i c+g.reserve (k+1) (u+c)))) &&
      compressedPath sc p g js (k+1)
theorem projectionPathSound (sc : ℕ) (p : ProjectionMenu) (M : Seats) (g : Market)
    (project : ∀ a i s,s∈M i → component a s∈p a i) (js : List Cell) (k : ℕ)
    (ok : compressedPath sc p g js k=true) : validPath sc M g js k=true := by
  induction js generalizing k with
  | nil => exact ok
  | cons i js ih =>
    have got := Bool.and_eq_true_iff.mp ok
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ih (k+1) got.2⟩
    apply List.all_eq_true.mpr
    intro u hu
    apply List.all_eq_true.mpr
    intro s hs
    exact List.all_eq_true.mp (List.all_eq_true.mp got.1 u hu)
      (component g.axis s) (project g.axis i s hs)
def compressedEntry (sc : ℕ) (p : ProjectionMenu) (d : ℕ) (a : Bool) : Option Market → Bool
  | none => true
  | some g => decide (g.d=d ∧ g.axis=a) && compressedPath sc p g (listedCells d) 0
theorem projectionEntrySound (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (project : ∀ a i s,s∈M i → component a s∈p a i) (d : ℕ) (a : Bool) (g : Option Market)
    (ok : compressedEntry sc p d a g=true) : safeEntry sc M d a g=true := by
  cases g with
  | none => rfl
  | some g =>
    have split := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨split.1,projectionPathSound sc p M g project (listedCells d) 0 split.2⟩
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
/-- Each row function posts an unrestricted, integral rent for a physical chair.
The exact enumerator charges a real two-dimensional squared centroid at its leaf. -/
def jointCheck (M : Seats) (fee : Cell → Cell → ℤ) (p cut : ℤ) :
    List Cell → List Cell → ℤ → ℤ → ℤ → Bool
  | [],_,x,y,c => decide (cut≤c+p*(x^2+y^2))
  | i::js,occupied,x,y,c => (M i).all fun s =>
    decide (s∈occupied) ||
      jointCheck M fee p cut js (s::occupied)
        (x+takeComponent false s) (y+takeComponent true s) (c+fee i s)
theorem jointPhysicalPath (M : Seats) (fee : Cell → Cell → ℤ) (p cut : ℤ)
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (js occupied : List Cell) (x y c : ℤ) (unique : js.Nodup)
    (available : ∀j∈js,q j∉occupied)
    (h : jointCheck M fee p cut js occupied x y c=true) :
    cut ≤ c+(js.map (fun i => fee i (q i))).sum+
      p*((x+(js.map (fun i => takeComponent false (q i))).sum)^2+
         (y+(js.map (fun i => takeComponent true (q i))).sum)^2) := by
  induction js generalizing occupied x y c with
  | nil => simpa [jointCheck] using h
  | cons i js ih =>
    have step := List.all_eq_true.mp h (q i) (fit i)
    have fresh : q i∉occupied := available i (by simp)
    simp only [decide_eq_false fresh,Bool.false_or] at step
    have nd := List.nodup_cons.mp unique
    have remain : ∀j∈js,q j∉q i::occupied := by
      intro j hj hq
      rcases List.mem_cons.mp hq with e|e
      · exact nd.1 (q.injective e ▸ hj)
      · exact available j (by simp [hj]) e
    have recurBound := ih (q i::occupied) (x+takeComponent false (q i))
      (y+takeComponent true (q i)) (c+fee i (q i)) nd.2 remain step
    simpa only [List.map_cons,List.sum_cons,add_assoc] using recurBound
theorem trueJointDivisor (sc d : ℕ) (M : Seats) (fee : Cell → Cell → ℤ) (cut : ℤ)
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (h : jointCheck M fee ((sc:ℤ)*(d.totient:ℤ)) cut (listedCells d) [] 0 0 0=true) :
    cut ≤ (∑i∈st d,fee i (q i))+(sc:ℤ)*trueCost q d := by
  have nd : (listedCells d).Nodup := (List.nodup_finRange _).filter _
  have g := jointPhysicalPath M fee ((sc:ℤ)*(d.totient:ℤ)) cut q fit (listedCells d) []
    0 0 0 nd (by simp) h
  simp only [listFinsetSum,zero_add] at g
  simpa only [trueCost,takeComponent,component,Bool.false_eq_true,if_false,if_true,
    SevenNearOriginalMessages.x,SevenNearOriginalMessages.y,mul_assoc] using g
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
structure JointOffer where
  rent : Cell → Cell → ℤ
  reserve : ℤ
abbrev JointBook := ℕ → Option JointOffer
def mixedRent (book : Book) (joint : JointBook) (d : ℕ) (i s : Cell) : ℤ :=
  match joint d with
  | none => cellFee book d false i s+cellFee book d true i s
  | some g => if i∈st d then g.rent i s else 0
def mixedFloor (book : Book) (joint : JointBook) (d : ℕ) : ℤ :=
  match joint d with
  | none => floorFee book d false+floorFee book d true
  | some g => g.reserve
def mixedPaid (sc : ℕ) (M : Seats) (book : Book) (joint : JointBook) (d : ℕ) :=
  match joint d with
  | none => safeEntry sc M d false (book d false) && safeEntry sc M d true (book d true)
  | some g => jointCheck M g.rent ((sc:ℤ)*(d.totient:ℤ)) g.reserve (listedCells d) [] 0 0 0
theorem singleMixed (sc : ℕ) (M : Seats) (book : Book) (joint : JointBook) (d : ℕ)
    (q : Equiv.Perm Cell) (fit : ∀ i,q i∈M i) (paid : mixedPaid sc M book joint d=true) :
    mixedFloor book joint d ≤ (∑i,mixedRent book joint d i (q i))+(sc:ℤ)*trueCost q d := by
  cases eqj : joint d with
  | none =>
    simp only [mixedPaid,eqj,Bool.and_eq_true] at paid
    simp only [mixedFloor,mixedRent,eqj,Finset.sum_add_distrib,←trueCostIsBothAxes,mul_add]
    have p := singleSafe sc M book d false q fit paid.1
    have r := singleSafe sc M book d true q fit paid.2
    linarith
  | some g =>
    simp only [mixedPaid,eqj] at paid
    have p := trueJointDivisor sc d M g.rent g.reserve q fit paid
    simpa [mixedRent,mixedFloor,eqj,Finset.sum_ite_mem] using p
def mixedTotalRent (book : Book) (joint : JointBook) (i s : Cell) : ℤ :=
  ∑d∈Icc 1 24,mixedRent book joint d i s
def mixedTotalFloor (book : Book) (joint : JointBook) : ℤ :=
  ∑d∈Icc 1 24,mixedFloor book joint d
theorem mixedAllBills (sc : ℕ) (M : Seats) (book : Book) (joint : JointBook) (q : Equiv.Perm Cell)
    (fit : ∀i,q i∈M i) (safe : ∀d∈Icc 1 24,mixedPaid sc M book joint d=true) :
    mixedTotalFloor book joint ≤ (∑i,mixedTotalRent book joint i (q i))+
      (sc:ℤ)*∑d∈Icc 1 24,trueCost q d := by
  unfold mixedTotalFloor mixedTotalRent
  calc
    _ ≤ ∑d∈Icc 1 24,((∑i,mixedRent book joint d i (q i))+(sc:ℤ)*trueCost q d) :=
      Finset.sum_le_sum (fun d hd => singleMixed sc M book joint d q fit (safe d hd))
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
theorem mixedBoardUpper (sc : ℕ) (avail : Seats) (book : Book) (joint : JointBook) (row col : Cell → ℤ) (bound : ℤ)
    (safe : ∀ d ∈ Icc 1 24,mixedPaid sc avail book joint d=true)
    (point : ∀i,∀s∈avail i,(sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ row i+col s)
    (number : (∑i,row i)+(∑s,col s)-mixedTotalFloor book joint < (sc:ℤ)*(bound+1)) (pos : 0<(sc:ℤ))
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈avail i) : trueScore q ≤ bound := by
  have A := mixedAllBills sc avail book joint q fit safe
  have B := Finset.sum_le_sum (s:=univ) (fun i _ => point i (q i) (fit i))
  have C : (∑i,col (q i))=∑i,col i := Equiv.sum_comp q col
  simp only [Finset.sum_add_distrib,C] at B
  have R : (∑i : Cell,(sc:ℤ)*value W i.val*r (q i).val)=(sc:ℤ)*gross q := by
    simp only [gross,Finset.mul_sum,mul_assoc]
  rw [R] at B
  have endPay : (sc:ℤ)*trueScore q < (sc:ℤ)*(bound+1) := by
    unfold trueScore
    rw [mul_sub]
    linarith
  have H := lt_of_mul_lt_mul_left endPay (le_of_lt pos)
  omega
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
theorem integerQuadraticAtItsDiscreteMinimum (weight p k : ℤ)
    (pos : 0 ≤ weight)
    (left : weight*(2*k-1)+p ≤ 0) (right : 0 ≤ weight*(2*k+1)+p) (z : ℤ) :
    weight*k^2+p*k ≤ weight*z^2+p*z := by
  by_cases same : z=k
  · rw [same]
  by_cases h : k<z
  · have e : 2*k+1 ≤ z+k := by omega
    have r := mul_le_mul_of_nonneg_left e pos
    have f : 0 ≤ weight*(z+k)+p := by linarith
    have t := mul_nonneg (sub_nonneg.mpr (le_of_lt h)) f
    nlinarith
  · have e : z+k ≤ 2*k-1 := by omega
    have r := mul_le_mul_of_nonneg_left e pos
    have f : weight*(z+k)+p ≤ 0 := by linarith
    have t := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)) f
    nlinarith

end GridPrices
end

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
/-- Lines on a divisor centroid have no dynamic-program states: the true
integer square supports every partial sum, irrespective of allowed chairs. -/
def linearPostedMarket (d : ℕ) (a : Bool) (slope deposit : ℤ) : Market :=
  ⟨d,a,fun _ u => (-slope)*((u:ℤ)-3),
    fun k u => deposit+slope*((u:ℤ)-3*(k:ℤ))⟩
theorem straightPriceValid (sc d : ℕ) (proj : ProjectionMenu) (a : Bool)
    (slope deposit center : ℤ)
    (left : (sc:ℤ)*(d.totient:ℤ)*(2*center-1)-slope ≤ 0)
    (right : 0 ≤ (sc:ℤ)*(d.totient:ℤ)*(2*center+1)-slope)
    (atCenter : deposit ≤ (sc:ℤ)*(d.totient:ℤ)*center^2-slope*center)
    (js : List Cell) (k : ℕ) :
    compressedPath sc proj (linearPostedMarket d a slope deposit) js k=true := by
  induction js generalizing k with
  | nil =>
    apply List.all_eq_true.mpr
    intro u _
    apply decide_eq_true
    let z : ℤ := (u:ℤ)-3*(k:ℤ)
    change deposit+slope*z ≤ (sc:ℤ)*(d.totient:ℤ)*z^2
    have H := integerQuadraticAtItsDiscreteMinimum ((sc:ℤ)*(d.totient:ℤ)) (-slope) center
      (by positivity) (by linarith) (by linarith) z
    linarith
  | cons i js ih =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ih (k+1)⟩
    apply List.all_eq_true.mpr
    intro u _
    apply List.all_eq_true.mpr
    intro c _
    apply decide_eq_true
    change deposit+slope*((u:ℤ)-3*(k:ℤ)) ≤ -slope*((c:ℤ)-3)+
      (deposit+slope*(((u+c:ℕ):ℤ)-3*((k+1:ℕ):ℤ)))
    push_cast
    apply le_of_eq
    ring
theorem straightPriceReceipt (sc d : ℕ) (proj : ProjectionMenu) (a : Bool)
    (slope deposit center : ℤ)
    (left : (sc:ℤ)*(d.totient:ℤ)*(2*center-1)-slope ≤ 0)
    (right : 0 ≤ (sc:ℤ)*(d.totient:ℤ)*(2*center+1)-slope)
    (atCenter : deposit ≤ (sc:ℤ)*(d.totient:ℤ)*center^2-slope*center) :
    compressedEntry sc proj d a (some (linearPostedMarket d a slope deposit))=true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true ⟨rfl,rfl⟩,straightPriceValid sc d proj a slope deposit center left right atCenter _ _⟩
end GridPrices

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
def genuineDivisorStatement (sc : ℕ) (avail : Seats) (book : Book) (joint : JointBook) (d : ℕ) :=
  ∀ q : Equiv.Perm Cell,(∀ i,q i∈avail i) →
    mixedFloor book joint d≤(∑i,mixedRent book joint d i (q i))+(sc:ℤ)*trueCost q d
end GridPrices

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
def compressedMixedBill (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (book : Book) (joint : JointBook) (d : ℕ) :=
  match joint d with
  | none => compressedEntry sc p d false (book d false) && compressedEntry sc p d true (book d true)
  | some g => jointCheck M g.rent ((sc:ℤ)*(d.totient:ℤ)) g.reserve (listedCells d) [] 0 0 0
theorem compactMixedSound (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (book : Book) (joint : JointBook) (d : ℕ)
    (project : ∀ a i s,s∈M i → component a s∈p a i)
    (ok : compressedMixedBill sc p M book joint d=true) :
    mixedPaid sc M book joint d=true := by
  cases h : joint d with
  | none =>
    simp only [compressedMixedBill,h,Bool.and_eq_true] at ok
    simp only [mixedPaid,h,Bool.and_eq_true]
    exact ⟨projectionEntrySound sc p M project _ _ _ ok.1,projectionEntrySound sc p M project _ _ _ ok.2⟩
  | some g => simpa only [mixedPaid,compressedMixedBill,h] using ok
end GridPrices
end

open Finset SevenNearOriginalMessages
namespace GridPrices
def everyActualRow (f : Cell → Bool) (p : Fin 7) : Bool :=
  (List.finRange 7).all fun k => f ⟨7*p.val+k.val, by have := p.isLt; have := k.isLt; omega⟩

theorem coveredBySevenActualRows (f : Cell → Bool)
    (allRows : ∀ p : Fin 7,everyActualRow f p=true) (i : Cell) : f i=true := by
  let p : Fin 7 := ⟨i.val/7,by have := i.isLt; omega⟩
  let k : Fin 7 := ⟨i.val%7,Nat.mod_lt _ (by decide)⟩
  have H := List.all_eq_true.mp (allRows p) k (List.mem_finRange k)
  have e : (⟨7*p.val+k.val, by have := p.isLt; have := k.isLt; omega⟩ : Cell)=i := by
    apply Fin.ext
    dsimp [p,k]
    omega
  simpa only [e] using H
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFirst
abbrev LiteralReverseH1 : Prop := OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1
theorem receiver
 (every:∀ (x y:Cell), (x=5 ∨ x=13) → (y=1 ∨ y=7) →
   ∀q:Equiv.Perm Cell, q 47=0 → q 23=48 → q 35=6 → q 41=42 → q 11=43 → q 17=35 →
    q 29=x → q 39=y → q 19=47 → q 44=41 → q 20∈([5,13,4,20,12]:List Cell) → trueScore q≤57192):
 LiteralReverseH1 := by
 intro g inj a48 a24 a36 a42 a12 a18 a30 a40 a20 a45 a21
 let idx:=SevenOneOriginalBoard.idx
 let q:Equiv.Perm Cell:=Equiv.ofBijective (fun i=>idx (g i))
   ⟨fun _ _ h=>inj (SevenOneOriginalBoard.idxSep _ _ h),
    (Finite.injective_iff_surjective_of_equiv (Equiv.refl Cell)).mp (fun _ _ h=>inj (SevenOneOriginalBoard.idxSep _ _ h))⟩
 have coords (i:Cell):q i=idx (g i):=rfl
 have p48:q 47=0:=by rw [coords,a48];rfl
 have p24:q 23=48:=by rw [coords,a24];rfl
 have p36:q 35=6:=by rw [coords,a36];rfl
 have p42:q 41=42:=by rw [coords,a42];rfl
 have p12:q 11=43:=by rw [coords,a12];rfl
 have p18:q 17=35:=by rw [coords,a18];rfl
 have p45:q 44=41:=by rw [coords,a45];rfl
 have p20:q 19=47:=by
   rcases a20 with p|p
   · exact False.elim ((by decide : (19:Cell)≠44) (inj (p.trans a45.symm)))
   · rw [coords,p];rfl
 have p30:q 29=5 ∨ q 29=13:=by
   rcases a30 with p|p
   · left;rw [coords,p];rfl
   · right;rw [coords,p];rfl
 have p40:q 39=1 ∨ q 39=7:=by
   rcases a40 with p|p
   · left;rw [coords,p];rfl
   · right;rw [coords,p];rfl
 have p21:q 20∈([5,13,4,20,12]:List Cell):=by
   rcases a21 with p|p|p|p|p <;> rw [coords,p] <;> decide
 have solved:=every (q 29) (q 39) p30 p40 q p48 p24 p36 p42 p12 p18 rfl rfl p20 p45 p21
 change SevenMixedOriginalObjective.registered g≤4*(57192:ℤ)
 have eq:SevenMixedOriginalObjective.registered g=4*trueScore q:=SevenOneOriginalBoard.scale g
 omega
end RegisteredSevenReverseFirst

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
def permittedChairs : Array (List Cell) := #[[2,3,4,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46],[43],[35],[47],[4,12,13,20],[48],[5],[6],[1],[42],[41],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,6,0,0,0,0,0,7,0,0,0,8,0,9,0,0,10,0,0,11,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[6],[5],[0,1,2],[0],[1],[4,5,6]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,1,3,0,0,1,0,0,0,0,0,4,0,0,0,0,0,4,0,0,0,4,0,1,0,0,2,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,4,0,2,6,0,0,1,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,5,0,4,0,0,1,0,0,4,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 253*((u:ℤ)-3),fun k u => 0+(-253)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,1313,2388,5742,5030,6343,22948],#[0,1329,2642,3716,5045,6358,7671],#[0,0,0,0,0,0,0],#[0,1329,2403,3716,5045,6358,7432],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,1313,2642,3955,5030,6358,7671],#[0,1329,2403,3716,5045,6358,7432],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,1074,2403,3716,5030,6119,7432],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[21807],#[21807,20494,19420,18091,16778,15465,14375],#[21808,20733,19420,18091,16778,15704,14375,13062,11749,10659,9346,8033,6720],#[29494,28166,26853,25764,24449,23136,21808,20733,19420,18091,16778,15704,14375,13062,11749,10659,9346,8033,6720],#[52775,43535,35975,30095,25895,23375,22062,20734,19421,18332,17017,15704,14376,13301,11988,10659,9346,8272,6943,5630,4317,3227,1914,840,0],#[143495,124175,106535,90575,76295,63695,52775,43535,35975,30095,25895,23375,22062,20734,19421,18332,17017,15704,14376,13301,11988,10659,9346,8272,6943,5630,4317,3227,1914,840,0],#[294695,265295,237575,211535,187175,164495,143495,124175,106535,90575,76295,63695,52775,43535,35975,30095,25895,23375,22062,20734,19421,18332,17017,15704,14376,13301,11988,10659,9346,8272,6943,5630,4317,3227,1914,840,0],#[498704,459224,421424,385304,350864,318104,287024,257624,229904,203864,179504,156824,135824,116504,98864,82904,68624,56024,45104,35864,28304,22424,18224,15704,14391,13302,11988,10675,9346,8272,6959,5630,4317,3243,1914,840,0,840,3360,7560,13440,21000,30240],#[763432,713872,665992,619792,575272,532432,491272,451792,413992,377872,343432,310672,279592,250192,222472,196432,172072,149392,128392,109072,91432,75472,61192,48592,37672,28432,20872,14992,10792,8272,6959,5870,4556,3243,1914,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[763432,713872,665992,619792,575272,532432,491272,451792,413992,377872,343432,310672,279592,250192,222472,196432,172072,149392,128392,109072,91432,75472,61192,48592,37672,28432,20872,14992,10792,8272,6959,5870,4556,3243,1914,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[763432,713872,665992,619792,575272,532432,491272,451792,413992,377872,343432,310672,279592,250192,222472,196432,172072,149392,128392,109072,91432,75472,61192,48592,37672,28432,20872,14992,10792,8272,6959,5870,4556,3243,1914,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,212,186,398,372,584,14900],#[0,212,186,398,372,584,1722],#[0,0,0,0,0,0,0],#[0,212,186,398,372,584,558],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,212,186,398,372,584,558],#[0,212,186,398,372,584,558],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,212,186,398,372,584,558],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[1700],#[1700,1488,1514,1302,1328,1116,1142],#[1700,1488,1514,1302,1328,1116,1142,930,956,744,770,558,584],#[1674,1700,1488,1514,1302,1328,1116,1142,930,956,744,770,558,584,372,398,186,212,0],#[1674,1700,1488,1514,1302,1328,1116,1142,930,956,744,770,558,584,372,398,186,212,0,840,3360,7560,13440,21000,30240],#[22674,15114,9234,5034,2514,1674,1700,1488,1514,1302,1328,1116,1142,930,956,744,770,558,584,372,398,186,212,0,840,3360,7560,13440,21000,30240,41160],#[103314,85674,69714,55434,42834,31914,22674,15114,9234,5034,2514,1674,1700,1488,1514,1302,1328,1116,1142,930,956,744,770,558,584,372,398,186,212,0,840,3360,7560,13440,21000,30240,41160],#[243876,216156,190116,165756,143076,122076,102756,85116,69156,54876,42276,31356,22116,14556,8676,4476,1956,1116,1142,930,956,744,770,558,584,372,398,186,212,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[444918,407118,370998,336558,303798,272718,243318,215598,189558,165198,142518,121518,102198,84558,68598,54318,41718,30798,21558,13998,8118,3918,1398,558,584,372,398,186,212,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],#[706998,659118,612918,568398,525558,484398,444918,407118,370998,336558,303798,272718,243318,215598,189558,165198,142518,121518,102198,84558,68598,54318,41718,30798,21558,13998,8118,3918,1398,558,584,372,398,186,212,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],#[756558,706998,659118,612918,568398,525558,484398,444918,407118,370998,336558,303798,272718,243318,215598,189558,165198,142518,121518,102198,84558,68598,54318,41718,30798,21558,13998,8118,3918,1398,558,584,372,398,186,212,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,(-1836),(-472),(-1365),1513,1458,40249],#[0,(-893),472,(-422),943,(-737),(-2573)],#[0,(-893),472,(-1208),(-3045),(-1680),(-2573)],#[0,0,0,0,0,0,0],#[0,(-1836),(-472),(-1365),1513,1458,40249],#[0,0,0,0,0,0,0],#[0,5084,472,(-422),943,1598,(-2573)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-8348)],#[(-8347),(-6512),(-7876),(-6983),(-8347),(-7454),(-5774)],#[(-4831),(-6511),(-5618),(-6983),(-6090),(-7454),(-5774),(-3939),(-5303),(-4410),(-3517),(-4881),(-3201)],#[40885,25765,14005,5605,565,(-1115),(-2258),(-3938),(-3045),(-4409),(-2729),(-894),(-2258),(-1365),(-472),(-1836),(-156),1680,6720],#[202165,166885,134965,106405,81205,59365,40885,25765,14005,5605,565,(-1115),(-2258),(-3938),(-3045),(-4409),(-2729),(-894),(-2258),(-1365),(-472),(-1836),(-156),1680,6720],#[427507,375427,326707,281347,239347,200707,165427,133507,104947,79747,57907,39427,24307,12547,4147,(-893),(-2573),(-893),943,(-422),472,1680,0,1680,6720,15120,26880,42000,60480,82320,107520],#[427507,375427,326707,281347,239347,200707,165427,133507,104947,79747,57907,39427,24307,12547,4147,(-893),(-2573),(-893),943,(-422),472,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],#[813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000],#[813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,(-78),978,900,1164,1086,39810],#[0,(-78),186,108,1164,1086,1350],#[0,1056,978,1242,1164,2220,2142],#[0,0,0,0,0,0,0],#[0,(-78),978,900,1164,1086,39810],#[0,0,0,0,0,0,0],#[0,2220,978,1242,1164,2220,2142],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[2172],#[2172,2250,1194,1272,1008,1086,30],#[3306,2250,2328,2064,2142,1086,1164,900,978,(-78),0,1680,6720],#[3306,2250,2328,2064,2142,1086,1164,900,978,(-78),0,1680,6720,15120,26880,42000,60480,82320,107520],#[30108,18348,9948,4908,3228,3306,2250,2328,2064,2142,1086,1164,900,978,(-78),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[138222,109662,84462,62622,44142,29022,17262,8862,3822,2142,2220,1164,1242,978,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[331422,286062,244062,205422,170142,138222,109662,84462,62622,44142,29022,17262,8862,3822,2142,2220,1164,1242,978,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],#[672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120],#[740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,11895,10080,0,0,38176,14081,35407,50196,35087,13440,59953,13643,36761,84303,114289,83796,36120,16944,12830,50196,114543,144529,114036,50347,13217,20849,39403,84303,114289,83796,38762,22946,0,24455,40437,53490,40116,17183,0,0,0,23732,16681,21442,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,14280⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,4006,4587,5421,7229,9036,35227],#[0,1807,3614,5421,7229,9036,10843],#[0,1807,3614,0,0,0,0],#[0,1807,3614,5421,7229,9036,10843],#[0,1807,3614,5421,10349,9036,10843],#[0,0,0,0,0,0,0],#[0,4006,4587,5421,7229,9036,35227]]
def a7v0Reserve : Array (Array ℤ) := #[#[27105],#[27106,25298,23491,21684,19877,18070,16263],#[27107,25299,23492,21685,19877,18070,16263,14456,12649,10842,9035,7228,5421],#[27107,25300,23493,21685,19878,18071,16263,14456,12649,10842,9035,7228,5421,3614,1807,0,2520,10080,22680],#[60199,42559,29959,22399,19879,18072,16264,14457,12650,10842,9035,7228,5421,3614,1807,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[239347,196507,158707,125947,98227,72036,49356,31716,19116,11556,9036,7229,5421,4587,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[602227,529147,461107,398107,340147,287227,239347,196507,158707,125947,98227,72036,49356,31716,19116,11556,9036,7229,5421,4587,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,706,186,892,372,1078,27994],#[0,706,186,892,372,1078,558],#[0,0,0,0,0,706,186],#[0,706,186,892,372,1078,558],#[0,706,186,892,372,1078,558],#[0,0,0,0,0,0,0],#[0,706,186,892,372,1078,27994]]
def a7v1Reserve : Array (Array ℤ) := #[#[2194],#[2194,1488,2008,1302,1822,1116,1636],#[2194,1488,2008,1302,1822,1116,1636,930,1450,744,1264,558,1078],#[42514,24874,12274,4714,2194,1488,2008,1302,1822,1116,1636,930,1450,744,1264,558,1078,372,892],#[232672,189832,152032,119272,91552,64636,41956,24316,11716,4156,1636,930,1450,744,1264,558,1078,372,892,186,706,0,2520,10080,22680],#[594994,521914,453874,390874,332914,279994,232114,189274,151474,118714,90994,64078,41398,23758,11158,3598,1078,372,892,186,706,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[594994,521914,453874,390874,332914,279994,232114,189274,151474,118714,90994,64078,41398,23758,11158,3598,1078,372,892,186,706,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,123,466,(-1422),5269,(-1164),(-2844)],#[0,(-1680),(-3102),(-1422),258,(-1164),(-2844)],#[0,0,0,0,0,0,0],#[0,(-1680),(-3102),(-1422),258,(-1164),(-2844)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[(-5688)],#[(-5688),(-4008),(-2586),(-4266),(-5946),(-4524),(-2844)],#[57636,39156,24036,12276,3876,(-1164),(-2844),(-1164),258,(-1422),(-3102),(-1680),0],#[239076,200436,165156,133236,104676,79476,57636,39156,24036,12276,3876,(-1164),(-2844),(-1164),258,(-1422),(-3102),(-1680),0],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,2135,0,1680,186,2135,186],#[0,1680,186,1866,186,1866,186],#[0,0,0,0,0,0,0],#[0,1680,186,1866,186,1866,186],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[2052],#[2052,372,2052,372,1866,186,1866],#[42186,27066,15306,6906,1866,186,1866,186,1866,186,1680,0,1680],#[203466,168186,136266,107706,82506,60666,42186,27066,15306,6906,1866,186,1866,186,1866,186,1680,0,1680],#[485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g9Rent : Array (Array ℤ) := #[#[0,0,0,(-2520),(-135),0,0,40561,(-4533),4192,14781,3872,(-5175),62338,3428,5547,40488,66275,39981,4905,6729,(-1585),14781,66528,92315,66021,14932,(-1197),10635,8189,40488,66275,39981,7547,12731,0,5840,9222,18075,8901,(-1432),0,0,0,13518,2267,11227,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-2520),(-135),0,0,40561,(-4533),4192,14781,3872,(-5175),62338,3428,5547,40488,66275,39981,4905,6729,(-1585),14781,66528,92315,66021,14932,(-1197),10635,8189,40488,66275,39981,7547,12731,0,5840,9222,18075,8901,(-1432),0,0,0,13518,2267,11227,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,5840⟩
def g10Rent : Array (Array ℤ) := #[#[0,0,0,48080,43783,0,0,67883,52519,78875,95675,78083,51727,89830,47025,78875,131446,163443,130467,78083,50496,48785,94883,164259,196256,163281,94883,49343,53760,81045,130974,162972,129996,80253,56027,0,62737,83748,98812,82956,55314,0,0,0,60480,55440,57718,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,62160⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,2647,4413,4407,7055,5941,36332],#[0,1765,1533,4407,3294,5941,8204],#[0,2695,4910,3796,12116,6438,8204],#[0,(-1114),1760,3796,3294,5941,5324]]
def a11v0Reserve : Array (Array ℤ) := #[#[13030],#[13031,10384,8618,8623,5976,7089,4215],#[13528,11762,11498,9120,9737,7090,5324,5556,2682,3796,1581,(-1114),0],#[156524,110324,72524,43124,22124,9524,5324,5941,3294,3796,1760,(-1114),0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,(-1323),(-659),943,(-473),(-951),30164],#[0,403,(-75),(-255),1347,868,(-548)],#[0,2653,1482,(-255),1347,2012,688],#[0,1640,2267,943,1347,2012,1794]]
def a11v1Reserve : Array (Array ℤ) := #[#[140],#[140,1464,799,(-803),613,1091,(-548)],#[2482,2700,2035,1539,1757,1092,688,2012,1347,(-255),1482,1640,0],#[152994,106794,68994,39594,18594,5994,1794,2012,1347,943,2267,1640,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,532,3410,2517,4052,4275,43067],#[0,(-491),7069,2517,9711,3251,5221],#[0,1535,6013,3520,13219,5278,4787]]
def a13v0Reserve : Array (Array ℤ) := #[#[7303],#[7304,6771,4296,4786,3251,3029,2517],#[50147,24947,9827,4787,5278,8560,3520,6013,1535,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,(-135),2434,1907,2450,1029,39753],#[0,(-527),5449,1907,5820,(-155),1908],#[0,1556,2585,2585,2450,915,388]]
def a13v1Reserve : Array (Array ℤ) := #[#[2295],#[2295,2430,(-139),388,(-155),2058,1907],#[45748,20548,5428,388,915,2450,2585,2585,1556,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,6267,186,0,0,10714,11366,48585,67961,48585,11366,33453,(-507),47359,110794,145367,110608,47359,3756,1913,64026,144266,178840,144081,64818,3263,3085,46386,107179,141753,106993,46386,6144,0,14511,46386,64026,46386,7880,0,0,0,2675,211,705,0,0],#[0,0,0,16134,0,0,0,(-20654),30186,97672,126915,97486,29814,1527,(-2963),95090,188792,233233,188420,94718,743,8223,120524,231031,275472,230659,120945,9015,(-1758),91730,182790,227231,182418,91358,743,0,28286,90428,117936,90242,21283,0,0,0,(-4997),2407,(-7153),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,5782⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,89239,79102,0,0,84055,100905,147508,170433,147002,99099,103690,83358,147420,220239,258362,219547,145615,84517,92624,170935,260559,298682,259867,169922,90870,94080,153578,223755,261878,223063,151773,94035,0,112065,153325,174514,152818,103629,0,0,0,95514,96599,93037,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,107520⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,0,55811,45876,0,0,43628,68294,121634,144864,121634,68108,66181,49683,121562,201117,239545,200931,121376,53760,55956,142083,238444,276871,238258,142690,57120,50887,118202,195115,233543,194929,118016,53760,0,73122,121118,142612,121118,66306,0,0,0,54620,56009,52649,0,0],#[0,0,0,55811,45876,0,0,43628,68294,121634,144864,121634,68108,66181,49683,121562,201117,239545,200931,121376,53760,55956,142083,238444,276871,238258,142690,57120,50887,118202,195115,233543,194929,118016,53760,0,73122,121118,142612,121118,66306,0,0,0,54620,56009,52649,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,113129⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,50661,65899,0,0,143382,35541,6720,4962,6906,35913,166679,68449,7821,5216,18656,5216,8193,73270,50836,4456,18656,32096,18656,5620,52743,75655,10463,5216,18656,5216,10835,79272,0,45914,11750,8256,11936,39656,0,0,0,79045,55448,77261,0,0],#[0,0,0,10341,15499,0,0,62742,5301,6720,15042,6906,5673,86039,18049,7821,35456,58976,35456,8193,22870,10516,14536,58976,82496,58976,15700,12423,25255,10463,35456,58976,35456,10835,28872,0,15674,11750,18336,11936,9416,0,0,0,28645,15128,26861,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,18656⟩
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,41253,54811,0,0,127254,27813,4032,3954,4218,28185,150551,57361,5133,7568,22688,7568,5505,62182,41428,3448,22688,37808,22688,4612,43335,64568,7775,7568,22688,7568,8147,68184,0,38186,9062,7248,9248,31928,0,0,0,67957,46040,66173,0,0],#[0,0,0,4461,7939,0,0,50142,1101,7560,17562,7746,1473,73439,10489,8661,41336,66536,41336,9033,15310,4636,17056,66536,91736,66536,18220,6543,17695,11303,41336,66536,41336,11675,21312,0,11474,12590,20856,12776,5216,0,0,0,21085,9248,19301,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,16808⟩
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,22687,15120,0,0,0,0,0,0,3064,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,7153,(-1050),0,0,10494,11449,48627,68889,47391,11356,34339,1313,49481,112875,148335,111452,49388,6682,2666,65082,145281,180741,143858,65781,5121,6759,50363,111114,146574,109692,50270,10924,0,17647,49481,68008,48245,10924,0,0,0,5314,3736,2108,0,0],#[0,0,0,20561,3503,0,0,(-13016),36890,103229,134502,104149,36519,7929,3608,100728,193282,239753,194016,100356,6077,14566,125933,235293,281763,236027,126354,14121,6655,99210,189122,235593,189856,98838,7919,0,35165,96159,125696,97079,28162,0,0,0,3158,12591,2108,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,2108⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,21906,32105,0,0,94468,11826,(-1875),1408,(-1689),12198,117765,34655,(-774),11741,30221,11741,(-402),39476,22081,901,30221,48701,30221,2065,23989,41861,1868,11741,30221,11741,2240,45478,0,22200,3155,4701,3341,15941,0,0,0,45251,26693,43466,0,0],#[0,0,0,1101,1219,0,0,33342,1101,17640,31002,17826,1473,56639,3769,18741,61496,90056,61496,19113,8590,1276,30496,90056,118616,90056,31660,3183,10975,21383,61496,90056,61496,21755,14592,0,11474,22670,34296,22856,5216,0,0,0,14365,5888,12581,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,12581⟩
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,none,none,none,none,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,some g9,some g10,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[576843,597003,603977,637318,609761,721374,627411,711597,669159,772787,621008,878554,613585,761998,875560,858274,608939,889221,614651,900900,820492,761737,625545,1520319,609761,666460,669159,862984,576843,1076126,576843,858274,712640,659339,737775,1535439,576843,668579,696943,1031940,576843,1549041,576843,867462,934419,695459,576843,1700241,627411] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,0,(-203211),(-252098),(-202839),0,0,(-23297),(-301238),(-432119),(-467897),(-431933),(-300866),0,(-200289),(-431018),(-535683),(-556263),(-535683),(-430646),(-195469),(-251922),(-468403),(-556263),(-576843),(-556263),(-467239),(-250015),(-193083),(-428376),(-535683),(-556263),(-535683),(-428004),(-189466),0,(-290865),(-427089),(-464603),(-426903),(-297123),0,0,0,(-189694),(-247311),(-191478),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFirst
namespace Group1
def freeSeats:List Cell:=[2,3,4,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46]
def seat21:List Cell:=[4,12,13,20]
def expected (i:Cell):List Cell:=if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [43] else if i=17 then [35] else if i=29 then [5] else if i=39 then [1] else if i=19 then [47] else if i=44 then [41] else if i=20 then seat21 else freeSeats
theorem exactAllowed : ∀ i,GridPrices.RegisteredReverseH1FourTruePositions1Terminal.allowed i=expected i:=by decide +kernel
theorem enter (q:Equiv.Perm Cell) (p47:q 47=0) (p23:q 23=48) (p35:q 35=6) (p41:q 41=42) (p11:q 11=43) (p17:q 17=35) (p29:q 29=5) (p39:q 39=1) (p19:q 19=47) (p44:q 44=41) (p20:q 20∈([5,13,4,20,12]:List Cell)) : ∀i,q i∈GridPrices.RegisteredReverseH1FourTruePositions1Terminal.allowed i:=by
 intro i
 rw [exactAllowed]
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
 · subst i;change q 11∈([43]:List Cell);exact List.mem_singleton.mpr p11
 simp only [if_neg e11]
 by_cases e17:i=17
 · subst i;change q 17∈([35]:List Cell);exact List.mem_singleton.mpr p17
 simp only [if_neg e17]
 by_cases e29:i=29
 · subst i;change q 29∈([5]:List Cell);exact List.mem_singleton.mpr p29
 simp only [if_neg e29]
 by_cases e39:i=39
 · subst i;change q 39∈([1]:List Cell);exact List.mem_singleton.mpr p39
 simp only [if_neg e39]
 by_cases e19:i=19
 · subst i;change q 19∈([47]:List Cell);exact List.mem_singleton.mpr p19
 simp only [if_neg e19]
 by_cases e44:i=44
 · subst i;change q 44∈([41]:List Cell);exact List.mem_singleton.mpr p44
 simp only [if_neg e44]
 have vacant:q i∉([0,48,6,42,43,35,5,1,47,41]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with h47|h23|h35|h41|h11|h17|h29|h39|h19|h44
  · exact e47 (q.injective (h47.trans p47.symm))
  · exact e23 (q.injective (h23.trans p23.symm))
  · exact e35 (q.injective (h35.trans p35.symm))
  · exact e41 (q.injective (h41.trans p41.symm))
  · exact e11 (q.injective (h11.trans p11.symm))
  · exact e17 (q.injective (h17.trans p17.symm))
  · exact e29 (q.injective (h29.trans p29.symm))
  · exact e39 (q.injective (h39.trans p39.symm))
  · exact e19 (q.injective (h19.trans p19.symm))
  · exact e44 (q.injective (h44.trans p44.symm))
 by_cases j:i=20
 · rw [if_pos j]
   have w:∀s:Cell,s∉([0,48,6,42,43,35,5,1,47,41]:List Cell) → s∈([5,13,4,20,12]:List Cell) → s∈seat21:=by decide +kernel
   exact w (q i) vacant (j.symm ▸ p20)
 · rw [if_neg j]
   have w:∀s:Cell,s∉([0,48,6,42,43,35,5,1,47,41]:List Cell) → s∈freeSeats:=by decide +kernel
   exact w (q i) vacant
end Group1
end RegisteredSevenReverseFirst

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
def permittedChairs : Array (List Cell) := #[[1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46],[43],[35],[47],[4,12,13,20],[48],[5],[6],[7],[42],[41],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,6,0,0,0,0,0,7,0,0,0,8,0,9,0,0,10,0,0,11,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[6],[5],[0,1,2],[0],[1],[4,5,6]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,1,3,0,0,1,0,0,0,0,0,4,0,0,0,0,0,4,0,0,0,5,0,1,0,0,2,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,4,0,2,6,0,0,1,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,4,0,4,0,0,1,0,0,4,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 54*((u:ℤ)-3),fun k u => 0+(-54)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,466,650,4010,1680,2141,18022],#[0,840,1030,1490,1680,2520,2710],#[0,0,0,0,0,0,0],#[0,461,650,1490,1680,2141,2330],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,840,1030,1490,1680,2520,2710],#[0,461,650,1490,1680,2141,2330],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,461,650,1490,1680,2141,2330],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[6800],#[6800,6340,6150,5310,5120,4660,4470],#[6800,6340,6150,5310,5120,4660,4470,3630,3440,2980,2790,1950,1761],#[9510,8670,8480,8020,7830,6990,6800,6340,6150,5310,5120,4660,4470,3630,3440,2980,2790,1950,1761],#[28370,20810,14930,10730,8210,7370,7180,6340,6150,5690,5500,4660,4470,4010,3820,2980,2790,2330,2140,1300,1111,650,461,0,840],#[109010,91370,75410,61130,48530,37610,28370,20810,14930,10730,8210,7370,7180,6340,6150,5690,5500,4660,4470,4010,3820,2980,2790,2330,2140,1300,1111,650,461,0,840],#[250130,222410,196370,172010,149330,128330,109010,91370,75410,61130,48530,37610,28370,20810,14930,10730,8210,7370,7180,6340,6150,5690,5500,4660,4470,4010,3820,2980,2790,2330,2140,1300,1111,650,461,0,840],#[449020,411220,375100,340660,307900,276820,247420,219700,193660,169300,146620,125620,106300,88660,72700,58420,45820,34900,25660,18100,12220,8020,5500,4660,4471,4010,3820,2980,2791,2330,2140,1300,1111,650,461,0,840,3360,7560,13440,21000,30240,41160],#[708770,660890,614690,570170,527330,486170,446690,408890,372770,338330,305570,274490,245090,217370,191330,166970,144290,123290,103970,86330,70370,56090,43490,32570,23330,15770,9890,5690,3170,2330,2141,1680,1490,650,461,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[708770,660890,614690,570170,527330,486170,446690,408890,372770,338330,305570,274490,245090,217370,191330,166970,144290,123290,103970,86330,70370,56090,43490,32570,23330,15770,9890,5690,3170,2330,2141,1680,1490,650,461,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],#[758330,708770,660890,614690,570170,527330,486170,446690,408890,372770,338330,305570,274490,245090,217370,191330,166970,144290,123290,103970,86330,70370,56090,43490,32570,23330,15770,9890,5690,3170,2330,2141,1680,1490,650,461,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,(-428),(-458),(-488),(-350),(-103),13380],#[0,2035,2290,(-89),(-119),(-149),(-577)],#[0,0,0,0,0,0,0],#[0,(-30),(-60),(-89),(-119),(-149),(-577)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-30),(-60),(-89),(-119),(-149),(-577)],#[0,(-30),(-60),(-89),(-119),(-149),(-577)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-30),(-60),(-89),(-119),(-149),(-577)],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-1732)],#[(-1731),(-1304),(-1274),(-1244),(-1214),(-1184),(-1154)],#[(-1731),(-1303),(-1274),(-1244),(-1214),(-1184),(-1154),(-727),(-697),(-667),(-637),(-607),(-577)],#[(-1761),(-1731),(-1303),(-1274),(-1244),(-1214),(-1184),(-1154),(-727),(-697),(-667),(-637),(-607),(-577),(-150),(-120),(-90),(-60),(-30)],#[(-891),(-1731),(-1303),(-1273),(-1243),(-1214),(-1184),(-1154),(-726),(-697),(-667),(-637),(-607),(-577),(-150),(-120),(-90),(-60),(-30),0,840,3360,7560,13440,21000],#[28509,19269,11709,5829,1629,(-891),(-1731),(-1303),(-1273),(-1243),(-1214),(-1184),(-1154),(-726),(-697),(-667),(-637),(-607),(-577),(-150),(-120),(-90),(-60),(-30),0,840,3360,7560,13440,21000,30240],#[119229,99909,82269,66309,52029,39429,28509,19269,11709,5829,1629,(-891),(-1731),(-1303),(-1273),(-1243),(-1214),(-1184),(-1154),(-726),(-697),(-667),(-637),(-607),(-577),(-150),(-120),(-90),(-60),(-30),0,840,3360,7560,13440,21000,30240],#[271006,241606,213886,187846,163486,140806,119806,100486,82846,66886,52606,40006,29086,19846,12286,6406,2206,(-314),(-1154),(-726),(-696),(-666),(-637),(-607),(-577),(-149),(-120),(-90),(-60),(-30),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[483263,443783,405983,369863,335423,302663,271583,242183,214463,188423,164063,141383,120383,101063,83423,67463,53183,40583,29663,20423,12863,6983,2783,263,(-577),(-149),(-119),(-89),(-60),(-30),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[755423,705863,657983,611783,567263,524423,483263,443783,405983,369863,335423,302663,271583,242183,214463,188423,164063,141383,120383,101063,83423,67463,53183,40583,29663,20423,12863,6983,2783,263,(-577),(-149),(-119),(-89),(-60),(-30),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[755423,705863,657983,611783,567263,524423,483263,443783,405983,369863,335423,302663,271583,242183,214463,188423,164063,141383,120383,101063,83423,67463,53183,40583,29663,20423,12863,6983,2783,263,(-577),(-149),(-119),(-89),(-60),(-30),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,(-1680),0,(-1680),268,(-1192),37364],#[0,1680,488,2168,488,2168,488],#[0,1680,0,1680,0,1680,488],#[0,0,0,0,0,0,0],#[0,(-1680),0,(-1680),268,(-1192),37364],#[0,0,0,0,0,0,0],#[0,6557,0,1680,488,6127,488],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-1192)],#[(-1192),488,(-1192),488,(-1192),0,(-1680)],#[(-704),488,(-1192),488,(-1192),0,(-1680),0,(-1680),0,(-1680),0,(-1680)],#[26176,14416,6016,976,(-704),488,(-1192),488,(-1192),0,(-1680),0,(-1680),0,(-1680),0,1680,6720,15120],#[167296,135376,106816,81616,59776,41296,26176,14416,6016,976,(-704),488,(-1192),488,(-1192),0,(-1680),0,(-1680),0,(-1680),0,1680,6720,15120],#[378488,329768,284408,242408,203768,168488,136568,108008,82808,60968,42488,27368,15608,7208,2168,488,2168,488,1680,0,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[378488,329768,284408,242408,203768,168488,136568,108008,82808,60968,42488,27368,15608,7208,2168,488,2168,488,1680,0,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,(-1249),217,(-1141),325,(-924),37759],#[0,1466,108,1574,325,1791,434],#[0,1466,217,1683,325,1791,542],#[0,0,0,0,0,0,0],#[0,(-1249),217,(-1141),325,(-924),37759],#[0,0,0,0,0,0,0],#[0,1791,217,1683,325,1791,2347],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[(-491)],#[(-491),758,(-708),650,(-816),433,(-1033)],#[(-491),867,(-599),650,(-816),542,(-924),325,(-1141),217,(-1249),0,1680],#[1423,867,(-599),650,(-816),542,(-924),325,(-1141),217,(-1249),0,1680,6720,15120,26880,42000,60480,82320],#[43423,28303,16543,8143,3103,1423,867,(-599),650,(-816),542,(-924),325,(-1141),217,(-1249),0,1680,6720,15120,26880,42000,60480,82320,107520],#[170347,138427,109867,84667,62827,44347,29227,17467,9067,4027,2347,1791,325,1683,217,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],#[380347,331627,286267,244267,205627,170347,138427,109867,84667,62827,44347,29227,17467,9067,4027,2347,1791,325,1683,217,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,17532,19212,17640,0,0,0,20892,43303,57012,43303,21000,65818,17586,43572,90720,120906,90612,43680,22479,18615,57012,120960,151146,120852,57120,20149,19645,44601,90720,120906,90612,44710,23509,0,27175,44978,57499,44978,22244,0,0,0,22404,20455,24861,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,21840⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,190,645,1485,1675,1864,27820],#[0,840,1295,1485,2059,2515,2970],#[0,190,1030,0,0,0,0],#[0,455,1295,1485,1675,2515,2970],#[0,190,379,1219,1951,1864,2439],#[0,0,0,0,0,0,0],#[0,190,645,1485,1675,1864,27820]]
def a7v0Reserve : Array (Array ℤ) := #[#[5592],#[5593,5403,4947,4108,3918,3728,2888],#[5593,5403,4948,4108,3918,3728,2888,2433,2243,1669,1214,759,569],#[5978,5403,5213,4758,3918,3728,3538,2698,2243,2054,1479,1024,569,379,190,0,2520,10080,22680],#[44623,26983,14383,6823,4303,3728,3539,3083,2243,2054,1864,1024,569,379,190,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[231940,189100,151300,118540,90820,64864,42184,24544,11944,4384,1864,1675,1485,645,190,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[594820,521740,453700,390700,332740,279820,231940,189100,151300,118540,90820,64864,42184,24544,11944,4384,1864,1675,1485,645,190,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,(-24),217,192,325,301,26384],#[0,133,108,350,325,458,434],#[0,0,0,0,0,133,108],#[0,133,108,350,325,458,434],#[0,241,217,1322,325,566,542],#[0,0,0,0,0,0,0],#[0,(-24),217,192,325,301,26384]]
def a7v1Reserve : Array (Array ℤ) := #[#[1166],#[1167,1191,950,974,841,866,625],#[1168,1192,1059,1083,842,866,733,758,517,541,408,433,192],#[41597,23957,11357,3797,1277,1301,1060,1084,951,975,734,758,625,650,409,433,300,325,84],#[231046,188206,150406,117646,89926,63843,41163,23523,10923,3363,843,867,626,650,517,542,301,325,192,217,(-24),0,2520,10080,22680],#[593384,520304,452264,389264,331304,278384,230504,187664,149864,117104,89384,63301,40621,22981,10381,2821,301,325,192,217,(-24),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[593384,520304,452264,389264,331304,278384,230504,187664,149864,117104,89384,63301,40621,22981,10381,2821,301,325,192,217,(-24),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,1680,1111,1680,2520,3382,1702],#[0,1680,1702,2271,1702,3382,1702],#[0,0,0,0,0,0,0],#[0,1680,1702,2271,1702,3382,1702],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[5084],#[5084,3404,3973,3404,3382,1702,3382],#[43702,28582,16822,8422,3382,1702,3382,1702,2271,1702,1680,0,1680],#[204982,169702,137782,109222,84022,62182,43702,28582,16822,8422,3382,1702,3382,1702,2271,1702,1680,0,1680],#[485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,946,(-95),851,2531,1317,2436],#[0,1119,(-95),1585,2531,3650,2436],#[0,0,0,0,0,0,0],#[0,1119,(-95),1585,2531,3650,2436],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[4872],#[4872,6086,4967,4021,2341,3555,2436],#[62916,44436,29316,17556,9156,4116,2436,3650,2531,1585,(-95),1119,0],#[244356,205716,170436,138516,109956,84756,62916,44436,29316,17556,9156,4116,2436,3650,2531,1585,(-95),1119,0],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g9Rent : Array (Array ℤ) := #[#[0,0,2520,0,2628,0,0,0,(-2520),7292,16800,7292,(-2412),63406,2574,7560,42108,68094,42000,7668,7468,(-596),16800,68148,94134,68040,16908,938,4634,8590,42108,68094,42000,8698,8498,0,3764,8966,17288,8966,(-1168),0,0,0,7392,1244,9850,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,2520,0,2628,0,0,0,(-2520),7292,16800,7292,(-2412),63406,2574,7560,42108,68094,42000,7668,7468,(-596),16800,68148,94134,68040,16908,938,4634,8590,42108,68094,42000,8698,8498,0,3764,8966,17288,8966,(-1168),0,0,0,7392,1244,9850,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,6284⟩
def g10Rent : Array (Array ℤ) := #[#[0,0,37616,39564,37616,0,0,0,41244,70107,84084,69999,41244,79074,37182,70156,123756,154210,123540,70156,41967,38212,83596,153996,184450,153780,83596,39637,39242,71186,123756,154210,123540,71186,42997,0,47040,71294,84084,71186,42000,0,0,0,42000,40320,44349,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,43680⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,(-1227),35,35,1065,70,30226],#[0,2257,1263,2292,2292,3555,2328],#[0,2311,1263,2292,3322,3555,2328],#[0,2257,1263,2292,2292,3555,2328]]
def a11v0Reserve : Array (Array ℤ) := #[#[4654],#[4656,5883,4620,4620,3591,4584,2328],#[4656,5883,4620,4620,3591,4584,2328,3555,2292,2292,1263,2257,0],#[153528,107328,69528,40128,19128,6528,2328,3555,2292,2292,1263,2257,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,(-832),217,(-271),325,(-507),29777],#[0,1049,561,1157,325,2366,1534],#[0,2257,1209,1805,1317,2366,1534],#[0,596,(-236),1805,973,1569,1081]]
def a11v1Reserve : Array (Array ℤ) := #[#[1623],#[1623,2455,1406,1894,1298,2130,89],#[2615,3103,2398,2886,1298,2130,1081,1569,973,1805,(-236),596,0],#[152281,106081,68281,38881,17881,5281,1081,1569,973,1805,(-236),596,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,(-70),1987,1300,1987,992,39548],#[0,(-687),5310,1300,7369,556,2290],#[0,687,2889,2239,4949,1931,1244]]
def a13v0Reserve : Array (Array ℤ) := #[#[2543],#[2544,2795,557,1243,556,1552,1300],#[46604,21404,6284,1244,1931,4949,2239,2889,687,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,108,2944,1013,2944,434,39117],#[0,(-723),5364,1013,5581,(-397),1859],#[0,2148,2835,2835,2944,2256,1534]]
def a13v1Reserve : Array (Array ℤ) := #[#[2546],#[2547,2438,811,1533,(-397),2112,1013],#[46894,21694,6574,1534,2256,2944,2835,2835,2148,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,7560,14093,7560,0,0,0,20081,57692,76253,57583,20081,39778,6319,57426,119773,154812,119556,57426,11104,12199,75717,154863,189902,154647,75717,13624,7614,57692,119009,154048,118792,57692,11370,0,24691,57692,75066,57583,19651,0,0,0,9462,12367,11811,0,0],#[0,0,8072,24715,8132,0,0,0,40269,108149,136820,108100,40388,10113,5742,107279,199896,245044,199738,107398,11104,21241,135189,244605,289754,244448,135308,23244,6771,107279,198866,244015,198709,107398,11104,0,42813,106084,133568,106035,37892,0,0,0,7265,20279,9674,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,23704⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,68230,76844,68230,0,0,0,85461,134321,154964,134213,85244,89311,68501,135021,208618,245738,208401,134804,72852,76250,155181,245578,282698,245361,154964,77242,70560,136050,208618,245738,208401,135833,73882,0,91744,135996,155451,135888,86487,0,0,0,72614,77600,74963,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,84000⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,76481,86645,74131,0,0,0,96562,150512,172704,148054,94476,90590,73920,149271,227957,266627,225391,147184,77280,83621,171382,266868,305538,264302,169295,83621,74950,149271,226927,265597,224361,147184,77280,0,99464,148805,169810,146347,92338,0,0,0,77321,83856,77321,0,0],#[0,0,76481,86645,74131,0,0,0,96562,150512,172704,148054,94476,90590,73920,149271,227957,266627,225391,147184,77280,83621,171382,266868,305538,264302,169295,83621,74950,149271,226927,265597,224361,147184,77280,0,99464,148805,169810,146347,92338,0,0,0,77321,83856,77321,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,161321⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,62428,47362,62645,0,0,0,32134,4200,1162,4308,32459,161331,62374,4414,1217,14657,1217,4739,67593,46604,1054,14657,28097,14657,1379,48463,64433,5444,1217,14657,1217,5769,68623,0,38418,5875,1650,5983,33703,0,0,0,67300,48606,69866,0,0],#[0,0,21268,16282,21485,0,0,0,11134,13440,20482,13548,11459,89931,21214,13654,40697,64217,40697,13979,26433,15524,20374,64217,87737,64217,20699,17383,23273,14684,40697,64217,40697,15009,27463,0,17418,15115,20970,15223,12703,0,0,0,26140,17526,28706,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,19423⟩
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,49828,36442,50045,0,0,0,22894,0,(-1358),108,23219,143691,49774,214,2057,17177,2057,539,54993,35684,(-1466),17177,32297,17177,(-1141),37543,51833,1244,2057,17177,2057,1569,56023,0,29178,1675,(-870),1783,24463,0,0,0,54700,37686,57266,0,0],#[0,0,14548,11242,14765,0,0,0,7774,15120,23842,15228,8099,78171,14494,15334,47417,72617,47417,15659,19713,10484,23734,72617,97817,72617,24059,12343,16553,16364,47417,72617,47417,16689,20743,0,14058,16795,24330,16903,9343,0,0,0,19420,12486,21986,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,16903⟩
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,6720⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,24878,15120,0,0,0,0,0,0,3701,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,5165,11343,5617,0,0,0,15806,53879,72086,54223,14814,35318,4409,54600,117410,152094,117646,53608,8094,9449,72050,151661,186345,151896,71059,9774,5438,54600,116381,151065,116616,53608,8094,0,20791,54256,71275,54600,14760,0,0,0,7709,10259,10511,0,0],#[0,0,8880,23723,7947,0,0,0,38846,107534,134405,106493,38318,8506,6617,107691,201115,244464,199966,107162,11332,20897,134381,244605,287955,243456,133853,22252,6617,106661,199056,242405,197907,106133,10302,0,42152,106230,131915,105190,36583,0,0,0,9094,20309,10511,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,14711⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,33028,23002,33245,0,0,0,12814,0,2002,108,13139,116811,32974,214,12137,30617,12137,539,38193,22244,1894,30617,49097,30617,2219,24103,35033,1244,12137,30617,12137,1569,39223,0,19098,1675,2490,1783,14383,0,0,0,37900,24246,40466,0,0],#[0,0,9508,9562,9725,0,0,0,9454,26880,38962,26988,9779,63051,9454,27094,69257,97817,69257,27419,14673,8804,38854,97817,126377,97817,39179,10663,11513,28124,69257,97817,69257,28449,15703,0,15738,28555,39450,28663,11023,0,0,0,14380,10806,16946,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,20263⟩
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,none,none,none,none,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,some g9,some g10,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[575494,595654,602429,632999,606328,726641,620798,711358,669629,763688,615181,878952,610666,767232,861556,886290,603591,889818,607791,900900,818200,765289,624591,1519722,606328,664127,669629,868485,575494,1075728,575494,886290,710317,663231,734796,1534842,575494,673311,695144,1031940,575494,1549638,575494,868948,933822,701871,575494,1700838,620798] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-11162),(-200962),(-250049),(-200746),0,0,0,(-299297),(-429291),(-466349),(-429183),(-298971),0,(-201016),(-429077),(-534334),(-554914),(-534334),(-428752),(-195798),(-250807),(-466457),(-554914),(-575494),(-554914),(-466132),(-248948),(-198957),(-428047),(-534334),(-554914),(-534334),(-427722),(-194768),0,(-293013),(-427616),(-465861),(-427508),(-297728),0,0,0,(-196091),(-248804),(-193525),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFirst
namespace Group2
def freeSeats:List Cell:=[1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46]
def seat21:List Cell:=[4,12,13,20]
def expected (i:Cell):List Cell:=if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [43] else if i=17 then [35] else if i=29 then [5] else if i=39 then [7] else if i=19 then [47] else if i=44 then [41] else if i=20 then seat21 else freeSeats
theorem exactAllowed : ∀ i,GridPrices.RegisteredReverseH1FourTruePositions2Terminal.allowed i=expected i:=by decide +kernel
theorem enter (q:Equiv.Perm Cell) (p47:q 47=0) (p23:q 23=48) (p35:q 35=6) (p41:q 41=42) (p11:q 11=43) (p17:q 17=35) (p29:q 29=5) (p39:q 39=7) (p19:q 19=47) (p44:q 44=41) (p20:q 20∈([5,13,4,20,12]:List Cell)) : ∀i,q i∈GridPrices.RegisteredReverseH1FourTruePositions2Terminal.allowed i:=by
 intro i
 rw [exactAllowed]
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
 · subst i;change q 11∈([43]:List Cell);exact List.mem_singleton.mpr p11
 simp only [if_neg e11]
 by_cases e17:i=17
 · subst i;change q 17∈([35]:List Cell);exact List.mem_singleton.mpr p17
 simp only [if_neg e17]
 by_cases e29:i=29
 · subst i;change q 29∈([5]:List Cell);exact List.mem_singleton.mpr p29
 simp only [if_neg e29]
 by_cases e39:i=39
 · subst i;change q 39∈([7]:List Cell);exact List.mem_singleton.mpr p39
 simp only [if_neg e39]
 by_cases e19:i=19
 · subst i;change q 19∈([47]:List Cell);exact List.mem_singleton.mpr p19
 simp only [if_neg e19]
 by_cases e44:i=44
 · subst i;change q 44∈([41]:List Cell);exact List.mem_singleton.mpr p44
 simp only [if_neg e44]
 have vacant:q i∉([0,48,6,42,43,35,5,7,47,41]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with h47|h23|h35|h41|h11|h17|h29|h39|h19|h44
  · exact e47 (q.injective (h47.trans p47.symm))
  · exact e23 (q.injective (h23.trans p23.symm))
  · exact e35 (q.injective (h35.trans p35.symm))
  · exact e41 (q.injective (h41.trans p41.symm))
  · exact e11 (q.injective (h11.trans p11.symm))
  · exact e17 (q.injective (h17.trans p17.symm))
  · exact e29 (q.injective (h29.trans p29.symm))
  · exact e39 (q.injective (h39.trans p39.symm))
  · exact e19 (q.injective (h19.trans p19.symm))
  · exact e44 (q.injective (h44.trans p44.symm))
 by_cases j:i=20
 · rw [if_pos j]
   have w:∀s:Cell,s∉([0,48,6,42,43,35,5,7,47,41]:List Cell) → s∈([5,13,4,20,12]:List Cell) → s∈seat21:=by decide +kernel
   exact w (q i) vacant (j.symm ▸ p20)
 · rw [if_neg j]
   have w:∀s:Cell,s∉([0,48,6,42,43,35,5,7,47,41]:List Cell) → s∈freeSeats:=by decide +kernel
   exact w (q i) vacant
end Group2
end RegisteredSevenReverseFirst

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
def permittedChairs : Array (List Cell) := #[[2,3,4,5,7,8,9,10,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46],[43],[35],[47],[4,5,12,20],[48],[13],[6],[1],[42],[41],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,6,0,0,0,0,0,7,0,0,0,8,0,9,0,0,10,0,0,11,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[6],[5],[0,1,2],[1],[0],[4,5,6]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,1,3,0,0,1,0,0,0,0,0,4,0,0,0,0,0,5,0,0,0,5,0,1,0,0,2,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,5,0,2,6,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,4,0,5,0,0,1,0,0,5,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 258*((u:ℤ)-3),fun k u => 0+(-258)*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,2020,1484,4765,3006,3711,17919],#[0,742,5634,2226,2969,3711,4453],#[0,0,0,0,0,0,0],#[0,742,1484,2226,2969,3711,4453],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,742,1484,2226,2969,3711,4453],#[0,742,1484,2226,2969,3711,4453],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,742,1484,2226,2969,3711,4453],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[13357],#[13357,12615,11873,11130,10388,9646,8904],#[13358,12616,11874,11131,10389,9647,8904,8162,7420,6678,5936,5194,4452],#[17812,17070,16328,15585,14843,14101,13358,12616,11874,11131,10389,9647,8904,8162,7420,6678,5936,5194,4452],#[43599,34359,26799,20919,16719,14199,13359,12617,11875,11132,10390,9648,8905,8163,7421,6678,5936,5194,4452,3710,2968,2226,1484,742,0],#[134319,114999,97359,81399,67119,54519,43599,34359,26799,20919,16719,14199,13359,12617,11875,11132,10390,9648,8905,8163,7421,6678,5936,5194,4452,3710,2968,2226,1484,742,0],#[285519,256119,228399,202359,177999,155319,134319,114999,97359,81399,67119,54519,43599,34359,26799,20919,16719,14199,13359,12617,11875,11132,10390,9648,8905,8163,7421,6678,5936,5194,4452,3710,2968,2226,1484,742,0],#[492746,453266,415466,379346,344906,312146,281066,251666,223946,197906,173546,150866,129866,110546,92906,76946,62666,50066,39146,29906,22346,16466,12266,9746,8906,8164,7422,6679,5937,5195,4452,3710,2968,2226,1484,742,0,840,3360,7560,13440,21000,30240],#[760453,710893,663013,616813,572293,529453,488293,448813,411013,374893,340453,307693,276613,247213,219493,193453,169093,146413,125413,106093,88453,72493,58213,45613,34693,25453,17893,12013,7813,5293,4453,3711,2969,2226,1484,742,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[760453,710893,663013,616813,572293,529453,488293,448813,411013,374893,340453,307693,276613,247213,219493,193453,169093,146413,125413,106093,88453,72493,58213,45613,34693,25453,17893,12013,7813,5293,4453,3711,2969,2226,1484,742,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[760453,710893,663013,616813,572293,529453,488293,448813,411013,374893,340453,307693,276613,247213,219493,193453,169093,146413,125413,106093,88453,72493,58213,45613,34693,25453,17893,12013,7813,5293,4453,3711,2969,2226,1484,742,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,536,(-168),2268,(-337),199,14852],#[0,536,(-168),368,(-337),199,(-505)],#[0,0,0,0,0,0,0],#[0,536,(-168),368,(-337),199,(-505)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,536,(-168),368,(-337),199,(-505)],#[0,536,(-168),368,(-337),199,(-505)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,536,(-168),368,(-337),199,(-505)],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-812)],#[(-812),(-1348),(-643),(-1179),(-475),(-1011),(-306)],#[(-812),(-1348),(-643),(-1179),(-475),(-1011),(-306),(-842),(-138),(-674),31,(-505),199],#[(-1516),(-812),(-1348),(-643),(-1179),(-475),(-1011),(-306),(-842),(-138),(-674),31,(-505),199,(-337),368,(-168),536,0],#[(-1515),(-811),(-1347),(-643),(-1179),(-475),(-1011),(-306),(-842),(-138),(-674),31,(-505),199,(-337),368,(-168),536,0,840,3360,7560,13440,21000,30240],#[19485,11925,6045,1845,(-675),(-1515),(-811),(-1347),(-643),(-1179),(-475),(-1011),(-306),(-842),(-138),(-674),31,(-505),199,(-337),368,(-168),536,0,840,3360,7560,13440,21000,30240,41160],#[100125,82485,66525,52245,39645,28725,19485,11925,6045,1845,(-675),(-1515),(-811),(-1347),(-643),(-1179),(-475),(-1011),(-306),(-842),(-138),(-674),31,(-505),199,(-337),368,(-168),536,0,840,3360,7560,13440,21000,30240,41160],#[241750,214030,187990,163630,140950,119950,100630,82990,67030,52750,40150,29230,19990,12430,6550,2350,(-170),(-1010),(-306),(-842),(-138),(-674),31,(-505),199,(-337),368,(-168),536,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[443855,406055,369935,335495,302735,271655,242255,214535,188495,164135,141455,120455,101135,83495,67535,53255,40655,29735,20495,12935,7055,2855,335,(-505),199,(-337),368,(-168),536,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],#[705935,658055,611855,567335,524495,483335,443855,406055,369935,335495,302735,271655,242255,214535,188495,164135,141455,120455,101135,83495,67535,53255,40655,29735,20495,12935,7055,2855,335,(-505),199,(-337),368,(-168),536,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],#[755495,705935,658055,611855,567335,524495,483335,443855,406055,369935,335495,302735,271655,242255,214535,188495,164135,141455,120455,101135,83495,67535,53255,40655,29735,20495,12935,7055,2855,335,(-505),199,(-337),368,(-168),536,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,(-1422),258,(-1165),258,(-488),38920],#[0,1422,258,1680,258,1938,515],#[0,1422,0,1680,258,1680,515],#[0,0,0,0,0,0,0],#[0,(-1422),258,(-1165),258,(-488),38920],#[0,0,0,0,0,0,0],#[0,5459,258,1680,515,4782,515],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-393)],#[(-392),1030,(-649),772,(-650),515,(-907)],#[(-135),1030,(-392),773,(-650),772,(-907),515,(-907),258,(-1165),257,(-1422)],#[26907,15147,6747,1707,27,773,(-650),773,(-907),515,(-907),258,(-1165),258,(-1422),0,1680,6720,15120],#[168027,136107,107547,82347,60507,42027,26907,15147,6747,1707,27,773,(-650),773,(-907),515,(-907),258,(-1165),258,(-1422),0,1680,6720,15120],#[378515,329795,284435,242435,203795,168515,136595,108035,82835,60995,42515,27395,15635,7235,2195,515,2195,515,1680,258,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[430595,378515,329795,284435,242435,203795,168515,136595,108035,82835,60995,42515,27395,15635,7235,2195,515,2195,515,1680,258,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280],#[813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000],#[813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,(-1680),0,(-1680),0,(-1680),37836],#[0,1680,0,1680,0,1680,0],#[0,1680,0,1680,0,1680,0],#[0,0,0,0,0,0,0],#[0,(-1680),0,(-1680),0,(-1680),37836],#[0,0,0,0,0,0,0],#[0,1680,0,1680,0,1680,2472],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[(-1680)],#[(-1680),0,(-1680),0,(-1680),0,(-1680)],#[(-1680),0,(-1680),0,(-1680),0,(-1680),0,(-1680),0,1680,6720,15120],#[(-1680),0,(-1680),0,(-1680),0,(-1680),0,(-1680),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[15912,7512,2472,792,0,(-1680),0,(-1680),0,(-1680),0,(-1680),0,(-1680),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[109992,84792,62952,44472,29352,17592,9192,4152,2472,1680,0,1680,0,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],#[331752,286392,244392,205752,170472,138552,109992,84792,62952,44472,29352,17592,9192,4152,2472,1680,0,1680,0,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080],#[672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120],#[740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,6890,6720,54516,0,35237,8570,30824,43838,30141,7203,0,7832,31250,77696,107678,77181,29883,10822,6818,44611,107936,137918,107421,43581,7239,9240,32772,77696,107678,77181,31405,16381,0,17211,32515,44773,31831,8893,0,0,0,9096,8581,8412,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,7560⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,761,845,1606,2367,2452,29259],#[0,761,1522,1606,2367,3128,3213],#[0,12327,1522,0,0,0,0],#[0,761,1522,1606,2367,3128,3213],#[0,761,1522,1606,2673,3128,3213],#[0,0,0,0,0,0,0],#[0,761,845,1606,2367,2452,29259]]
def a7v0Reserve : Array (Array ℤ) := #[#[8030],#[8031,7270,7185,6424,5663,5579,4818],#[8032,7271,7186,6425,5664,5579,4818,4057,3973,3212,2451,2367,1606],#[8032,7271,7186,6425,5664,5579,4818,4057,3973,3212,2451,2367,1606,845,761,0,2520,10080,22680],#[45985,28345,15745,8185,5665,5580,4819,4058,3973,3212,2451,2367,1606,845,761,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[233379,190539,152739,119979,92259,65452,42772,25132,12532,4972,2452,2367,1606,845,761,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[596259,523179,455139,392139,334179,281259,233379,190539,152739,119979,92259,65452,42772,25132,12532,4972,2452,2367,1606,845,761,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,(-84),(-168),(-252),(-337),(-421),26832],#[0,(-84),(-168),(-252),(-337),(-421),(-505)],#[0,0,0,0,0,(-84),(-168)],#[0,(-84),(-168),(-252),(-337),(-421),(-505)],#[0,(-84),(-168),414,(-337),(-421),(-505)],#[0,0,0,0,0,0,0],#[0,(-84),(-168),(-252),(-337),(-421),26832]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-1432)],#[(-1432),(-1348),(-1263),(-1179),(-1095),(-1011),(-926)],#[(-1431),(-1347),(-1263),(-1179),(-1095),(-1011),(-926),(-842),(-758),(-674),(-589),(-505),(-421)],#[38889,21249,8649,1089,(-1431),(-1347),(-1263),(-1179),(-1095),(-1011),(-926),(-842),(-758),(-674),(-589),(-505),(-421),(-337),(-252)],#[230447,187607,149807,117047,89327,62074,39394,21754,9154,1594,(-926),(-842),(-758),(-674),(-589),(-505),(-421),(-337),(-252),(-168),(-84),0,2520,10080,22680],#[593832,520752,452712,389712,331752,278832,230952,188112,150312,117552,89832,62579,39899,22259,9659,2099,(-421),(-337),(-252),(-168),(-84),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[593832,520752,452712,389712,331752,278832,230952,188112,150312,117552,89832,62579,39899,22259,9659,2099,(-421),(-337),(-252),(-168),(-84),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,(-1680),(-3418),(-1024),656,(-1024),(-2762)],#[0,(-1680),(-3418),(-1024),656,(-1024),(-2762)],#[0,0,0,0,0,0,0],#[0,(-1680),(-3418),(-1024),656,(-1024),(-2762)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[(-5524)],#[(-5524),(-3844),(-2106),(-4500),(-6180),(-4500),(-2762)],#[57718,39238,24118,12358,3958,(-1082),(-2762),(-1082),656,(-1738),(-3418),(-1738),0],#[239158,200518,165238,133318,104758,79558,57718,39238,24118,12358,3958,(-1082),(-2762),(-1082),656,(-1738),(-3418),(-1738),0],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,3614,1378,1680,2472,1680,2472],#[0,(-792),0,302,0,1680,0],#[0,0,0,0,0,0,0],#[0,(-792),0,302,0,1680,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[1680],#[1680,0,302,0,(-792),0,(-792)],#[42000,26880,15120,6720,1680,0,1680,0,302,0,(-792),0,1680],#[203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,0,302,0,(-792),0,1680],#[485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g9Rent : Array (Array ℤ) := #[#[0,0,0,(-2520),1510,61906,0,42627,(-5040),4614,13428,3930,(-6408),0,2621,5040,38886,64668,38370,3672,5612,(-2592),14201,64926,90708,64410,13170,(-2172),4030,6562,38886,64668,38370,5195,11170,0,3600,6304,14363,5621,(-4717),0,0,0,3886,(-830),3202,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,(-2520),1510,61906,0,42627,(-5040),4614,13428,3930,(-6408),0,2621,5040,38886,64668,38370,3672,5612,(-2592),14201,64926,90708,64410,13170,(-2172),4030,6562,38886,64668,38370,5195,11170,0,3600,6304,14363,5621,(-4717),0,0,0,3886,(-830),3202,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,3600⟩
def g10Rent : Array (Array ℤ) := #[#[0,0,0,45721,45808,87142,0,66832,47143,76375,89646,76206,46806,0,45631,76028,129451,159691,129451,75691,50168,44876,89646,159949,190189,159949,89646,46842,47040,77550,129451,159691,129451,77213,55727,0,55268,77550,90066,77381,47981,0,0,0,47154,46896,46985,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,48720⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,890,1337,1594,2859,1825,32832],#[0,447,704,1594,935,1825,2271],#[0,447,1690,677,3099,2137,2271],#[0,(-660),230,677,935,1825,1165]]
def a11v0Reserve : Array (Array ℤ) := #[#[3436],#[3436,2546,2100,1842,952,1611,721],#[3436,3302,3206,1842,2501,1611,1165,907,17,677,(-213),(-660),0],#[152365,106165,68365,38965,17965,5365,1165,1825,935,677,230,(-660),0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,(-447),168,0,0,(-447),30669],#[0,0,(-447),168,0,0,(-447)],#[0,1982,168,168,0,615,420],#[0,615,447,447,0,615,447]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-279)],#[(-279),168,(-447),(-279),(-279),168,(-447)],#[867,1035,420,615,0,168,168,615,0,168,168,615,0],#[151647,105447,67647,38247,17247,4647,447,615,0,447,447,615,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,427,2373,2044,2373,1362,40770],#[0,(-329),7231,2044,8754,1362,1711],#[0,329,5395,2702,6804,2019,1690]]
def a13v0Reserve : Array (Array ℤ) := #[#[3734],#[3734,4063,1361,1690,1362,2373,2044],#[47050,21850,6730,1690,2019,6804,2702,5369,329,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,1510,4283,2869,4283,1510,41026],#[0,(-657),6734,2869,6566,(-994),1967],#[0,2445,3873,2774,4283,1078,420]]
def a13v1Reserve : Array (Array ℤ) := #[#[3289],#[3289,1780,(-237),420,(-994),2117,2774],#[45780,20580,5460,420,1078,4283,2774,3873,2445,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,5963,1094,34112,0,12363,11238,48954,67349,48954,11238,0,(-684),48277,110184,145548,110352,48277,4358,3259,66594,145380,180744,145548,66930,5730,(-120),48954,109339,144703,109507,48954,9071,0,17511,48277,65917,48277,10561,0,0,0,(-426),4440,(-426),0,0],#[0,0,0,15507,1262,3504,0,(-18788),29951,98611,126551,98780,30288,0,(-2336),96488,189340,234248,189677,96825,3210,10944,124143,233874,278782,234210,124816,13920,(-3257),95681,187010,231919,187347,96017,6439,0,33256,94966,122150,95134,26642,0,0,0,(-4879),9532,(-4711),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,8250⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,86419,79528,100444,0,81423,95076,144210,163944,143526,93709,0,80640,144379,217704,254406,217189,143011,83630,86346,164460,254664,291366,254149,163429,86767,81791,145643,217446,254149,216931,144275,88931,0,103459,145643,164621,144959,95141,0,0,0,81389,87594,80705,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,114240⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,0,56026,47040,62638,0,44888,69134,121798,144312,121798,66662,0,48718,123050,199906,239388,200075,120579,53760,54648,143355,237090,276571,237258,141220,57120,44568,119014,194348,233829,194516,116542,53760,0,74150,119864,141622,119864,64728,0,0,0,47042,56026,47042,0,0],#[0,0,0,56026,47040,62638,0,44888,69134,121798,144312,121798,66662,0,48718,123050,199906,239388,200075,120579,53760,54648,143355,237090,276571,237258,141220,57120,44568,119014,194348,233829,194516,116542,53760,0,74150,119864,141622,119864,64728,0,0,0,47042,56026,47042,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,107522⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,50244,67131,165585,0,145018,34608,6720,3192,6552,34272,0,67212,6888,3192,16632,3192,6552,71749,49399,3449,16632,30072,16632,3449,51365,68621,8410,3192,16632,3192,8074,77307,0,43249,8410,4126,8242,35962,0,0,0,68992,51934,68824,0,0],#[0,0,0,9924,16731,84945,0,64378,4368,6720,13272,6552,4032,0,16812,6888,33432,56952,33432,6552,21349,9079,13529,56952,80472,56952,13529,11045,18221,8410,33432,56952,33432,8074,26907,0,13009,8410,14206,8242,5722,0,0,0,18592,11614,18424,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,14962⟩
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,38585,53793,147206,0,126639,24630,1781,(-67),1613,24293,0,53874,1950,3293,18413,3293,1613,58410,37740,191,18413,33533,18413,191,39707,55282,3472,3293,18413,3293,3135,63969,0,33270,3472,868,3304,25984,0,0,0,55653,40276,55485,0,0],#[0,0,0,4044,9171,72345,0,51778,168,7560,15792,7392,(-168),0,9252,7728,39312,64512,39312,7392,13789,3199,16049,64512,89712,64512,16049,5165,10661,9250,39312,64512,39312,8914,19347,0,8809,9250,16726,9082,1522,0,0,0,11032,5734,10864,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,10863⟩
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,15120,0,0,0,0,0,0,10080,0,0,0,0,0,0,0,2748,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,0,5263,479,33413,0,12399,11190,49268,66965,48653,10853,0,(-144),48732,111002,145667,110555,48395,4839,2992,66243,145392,180057,144946,66243,5406,1034,50024,110772,145437,110325,49687,10167,0,18452,49581,66521,48966,11166,0,0,0,515,4683,(-99),0,0],#[0,0,0,17708,3826,5369,0,(-14467),33573,102317,130173,102764,33573,0,1856,99981,192917,237741,193532,99981,6451,14773,127273,237088,281912,237703,127610,16798,1076,99314,190728,235552,191343,99314,9821,0,36761,98555,125655,99002,29811,0,0,0,(-546),13780,(-99),0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,(-100)⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,16745,28593,111926,0,91359,6150,(-6619),(-5107),(-6787),5813,0,28674,(-6450),4973,23453,4973,(-6787),33210,15900,(-4849),23453,41933,23453,(-4849),17867,30082,(-4928),4973,23453,4973,(-5265),38769,0,14790,(-4928),(-4172),(-5096),7504,0,0,0,30453,18436,30285,0,0],#[0,0,0,684,2451,55545,0,34978,168,17640,29232,17472,(-168),0,2532,17808,59472,88032,59472,17472,7069,(-161),29489,88032,116592,88032,29489,1805,3941,19330,59472,88032,59472,18994,12627,0,8809,19330,30166,19162,1522,0,0,0,4312,2374,4144,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,4143⟩
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,none,none,none,none,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,some g9,some g10,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[577772,597932,604910,636576,608271,715692,622717,710849,668482,771322,618983,878544,614669,759871,872500,856217,607845,889206,611306,900900,818172,759593,619706,1520334,608271,666331,668482,860503,577772,1076394,577772,856217,709550,658245,735612,1535454,577772,667485,696455,1031940,577772,1549026,577772,863404,934434,694365,577772,1700226,622717] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,0,(-201439),(-251420),(-200513),0,0,(-20567),(-301076),(-431024),(-468573),(-431193),(-301412),0,(-200432),(-430856),(-536612),(-557192),(-536612),(-431193),(-195896),(-252266),(-468315),(-557192),(-577772),(-557192),(-468314),(-250299),(-199024),(-429334),(-536612),(-557192),(-536612),(-429671),(-190337),0,(-292436),(-429333),(-467637),(-429502),(-299722),0,0,0,(-198652),(-249729),(-198821),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFirst
namespace Group3
def freeSeats:List Cell:=[2,3,4,5,7,8,9,10,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46]
def seat21:List Cell:=[4,5,12,20]
def expected (i:Cell):List Cell:=if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [43] else if i=17 then [35] else if i=29 then [13] else if i=39 then [1] else if i=19 then [47] else if i=44 then [41] else if i=20 then seat21 else freeSeats
theorem exactAllowed : ∀ i,GridPrices.RegisteredReverseH1FourTruePositions3Terminal.allowed i=expected i:=by decide +kernel
theorem enter (q:Equiv.Perm Cell) (p47:q 47=0) (p23:q 23=48) (p35:q 35=6) (p41:q 41=42) (p11:q 11=43) (p17:q 17=35) (p29:q 29=13) (p39:q 39=1) (p19:q 19=47) (p44:q 44=41) (p20:q 20∈([5,13,4,20,12]:List Cell)) : ∀i,q i∈GridPrices.RegisteredReverseH1FourTruePositions3Terminal.allowed i:=by
 intro i
 rw [exactAllowed]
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
 · subst i;change q 11∈([43]:List Cell);exact List.mem_singleton.mpr p11
 simp only [if_neg e11]
 by_cases e17:i=17
 · subst i;change q 17∈([35]:List Cell);exact List.mem_singleton.mpr p17
 simp only [if_neg e17]
 by_cases e29:i=29
 · subst i;change q 29∈([13]:List Cell);exact List.mem_singleton.mpr p29
 simp only [if_neg e29]
 by_cases e39:i=39
 · subst i;change q 39∈([1]:List Cell);exact List.mem_singleton.mpr p39
 simp only [if_neg e39]
 by_cases e19:i=19
 · subst i;change q 19∈([47]:List Cell);exact List.mem_singleton.mpr p19
 simp only [if_neg e19]
 by_cases e44:i=44
 · subst i;change q 44∈([41]:List Cell);exact List.mem_singleton.mpr p44
 simp only [if_neg e44]
 have vacant:q i∉([0,48,6,42,43,35,13,1,47,41]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with h47|h23|h35|h41|h11|h17|h29|h39|h19|h44
  · exact e47 (q.injective (h47.trans p47.symm))
  · exact e23 (q.injective (h23.trans p23.symm))
  · exact e35 (q.injective (h35.trans p35.symm))
  · exact e41 (q.injective (h41.trans p41.symm))
  · exact e11 (q.injective (h11.trans p11.symm))
  · exact e17 (q.injective (h17.trans p17.symm))
  · exact e29 (q.injective (h29.trans p29.symm))
  · exact e39 (q.injective (h39.trans p39.symm))
  · exact e19 (q.injective (h19.trans p19.symm))
  · exact e44 (q.injective (h44.trans p44.symm))
 by_cases j:i=20
 · rw [if_pos j]
   have w:∀s:Cell,s∉([0,48,6,42,43,35,13,1,47,41]:List Cell) → s∈([5,13,4,20,12]:List Cell) → s∈seat21:=by decide +kernel
   exact w (q i) vacant (j.symm ▸ p20)
 · rw [if_neg j]
   have w:∀s:Cell,s∉([0,48,6,42,43,35,13,1,47,41]:List Cell) → s∈freeSeats:=by decide +kernel
   exact w (q i) vacant
end Group3
end RegisteredSevenReverseFirst

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
def permittedChairs : Array (List Cell) := #[[1,2,3,4,5,8,9,10,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46],[43],[35],[47],[4,5,12,20],[48],[13],[6],[7],[42],[41],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,3,4,0,0,5,0,0,0,0,0,6,0,0,0,0,0,7,0,0,0,8,0,9,0,0,10,0,0,11,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[6],[5],[0,1,2],[1],[0],[4,5,6]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2,0,1,3,0,0,1,0,0,0,0,0,4,0,0,0,0,0,5,0,0,0,4,0,1,0,0,2,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,5,0,2,6,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,5,0,5,0,0,1,0,0,5,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,0,2520,0,0,15432],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[21000,13440,7560,3360,840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840],#[101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840],#[242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,840],#[444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,0,0,0,0,0,0,0,0,0,0,0,0,840,3360,7560,13440,21000,30240,41160],#[706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,0,0,0,0,0,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,0,0,0,0,0,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240],#[756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,0,0,0,0,0,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,(-327),(-654),(-981),(-1308),(-1635),13968],#[0,(-327),2193,(-981),(-1308),(-1635),(-1962)],#[0,0,0,0,0,0,0],#[0,(-327),(-654),(-981),(-1308),(-1635),(-1962)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-327),(-654),(-981),(-1308),(-1635),(-1962)],#[0,(-327),(-654),(-981),(-1308),(-1635),(-1962)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-327),(-654),(-981),(-1308),(-1635),(-1962)],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-5886)],#[(-5886),(-5559),(-5232),(-4905),(-4578),(-4251),(-3924)],#[(-5886),(-5559),(-5232),(-4905),(-4578),(-4251),(-3924),(-3597),(-3270),(-2943),(-2616),(-2289),(-1962)],#[(-6213),(-5886),(-5559),(-5232),(-4905),(-4578),(-4251),(-3924),(-3597),(-3270),(-2943),(-2616),(-2289),(-1962),(-1635),(-1308),(-981),(-654),(-327)],#[(-5046),(-5886),(-5559),(-5232),(-4905),(-4578),(-4251),(-3924),(-3597),(-3270),(-2943),(-2616),(-2289),(-1962),(-1635),(-1308),(-981),(-654),(-327),0,840,3360,7560,13440,21000],#[24354,15114,7554,1674,(-2526),(-5046),(-5886),(-5559),(-5232),(-4905),(-4578),(-4251),(-3924),(-3597),(-3270),(-2943),(-2616),(-2289),(-1962),(-1635),(-1308),(-981),(-654),(-327),0,840,3360,7560,13440,21000,30240],#[115074,95754,78114,62154,47874,35274,24354,15114,7554,1674,(-2526),(-5046),(-5886),(-5559),(-5232),(-4905),(-4578),(-4251),(-3924),(-3597),(-3270),(-2943),(-2616),(-2289),(-1962),(-1635),(-1308),(-981),(-654),(-327),0,840,3360,7560,13440,21000,30240],#[268236,238836,211116,185076,160716,138036,117036,97716,80076,64116,49836,37236,26316,17076,9516,3636,(-564),(-3084),(-3924),(-3597),(-3270),(-2943),(-2616),(-2289),(-1962),(-1635),(-1308),(-981),(-654),(-327),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[481878,442398,404598,368478,334038,301278,270198,240798,213078,187038,162678,139998,118998,99678,82038,66078,51798,39198,28278,19038,11478,5598,1398,(-1122),(-1962),(-1635),(-1308),(-981),(-654),(-327),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[754038,704478,656598,610398,565878,523038,481878,442398,404598,368478,334038,301278,270198,240798,213078,187038,162678,139998,118998,99678,82038,66078,51798,39198,28278,19038,11478,5598,1398,(-1122),(-1962),(-1635),(-1308),(-981),(-654),(-327),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160],#[754038,704478,656598,610398,565878,523038,481878,442398,404598,368478,334038,301278,270198,240798,213078,187038,162678,139998,118998,99678,82038,66078,51798,39198,28278,19038,11478,5598,1398,(-1122),(-1962),(-1635),(-1308),(-981),(-654),(-327),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000],#[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,(-208),1145,(-535),1145,(-535),37577],#[0,(-208),(-327),(-535),(-654),(-862),(-654)],#[0,(-119),(-327),(-119),(-327),(-446),(-654)],#[0,0,0,0,0,0,0],#[0,(-208),1145,(-535),1145,(-535),37577],#[0,0,0,0,0,0,0],#[0,1680,602,(-119),(-327),3092,(-654)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[(-2051)],#[(-2051),(-1843),(-1724),(-1516),(-1724),(-1516),(-1397)],#[(-1635),(-1516),(-1308),(-1516),(-1308),(-1189),(-981),(-862),(-654),(-862),(-654),(-535),(-327)],#[13931,5531,491,(-1189),491,(-1189),(-654),(-862),(-654),(-535),(-327),(-535),602,(-208),0,1680,6720,15120,26880],#[134891,106331,81131,59291,40811,25691,13931,5531,491,(-1189),491,(-1189),(-654),(-862),(-654),(-535),(-327),(-535),602,(-208),0,1680,6720,15120,26880],#[328626,283266,241266,202626,167346,135426,106866,81666,59826,41346,26226,14466,6066,1026,(-654),1026,(-327),(-119),602,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[377346,328626,283266,241266,202626,167346,135426,106866,81666,59826,41346,26226,14466,6066,1026,(-654),1026,(-327),(-119),602,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,(-1026),0,(-1680),0,(-1680),38469],#[0,1680,0,1026,0,372,(-654)],#[0,1680,0,1026,0,372,(-654)],#[0,0,0,0,0,0,0],#[0,(-1026),0,(-1680),0,(-1680),38469],#[0,0,0,0,0,0,0],#[0,(-1026),0,(-1680),0,(-372),587],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[(-3360)],#[(-3360),(-2334),(-3360),(-1680),(-3360),(-1680),(-2706)],#[(-3360),(-2334),(-3360),(-1680),(-3360),(-1680),(-2706),(-1680),(-2052),(-1026),0,1680,6720],#[(-2052),(-1680),(-3360),(-1680),(-3360),(-1680),(-2706),(-1680),(-2052),(-1026),0,1680,6720,15120,26880,42000,60480,82320,107520],#[25787,14027,5627,587,(-1093),(-2052),(-1680),(-3360),(-1680),(-3360),(-1680),(-2706),(-1680),(-2052),(-1026),0,1680,6720,15120,26880,42000,60480,82320,107520,136080],#[136667,108107,82907,61067,42587,27467,15707,7307,2267,587,(-372),0,(-1680),0,(-1026),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[378587,329867,284507,242507,203867,168587,136667,108107,82907,61067,42587,27467,15707,7307,2267,587,(-372),0,(-1680),0,(-1026),0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000],#[740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880],#[740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720],#[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,13254,11574,12600,60153,0,0,13254,35607,48207,34953,12600,0,16324,35934,81480,111720,81480,34626,14949,13083,48534,111720,141960,111720,47880,12429,16324,35934,81480,111720,81480,34626,14949,0,17112,35607,47880,34953,12273,0,0,0,14919,10392,17112,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,13440⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,505,505,505,505,505,26018],#[0,505,505,505,505,2319,2319],#[0,12087,1814,0,0,0,0],#[0,1814,1814,1814,1814,2319,2319],#[0,4059,1814,1814,2743,2319,2319],#[0,0,0,0,0,0,0],#[0,505,505,505,505,505,26018]]
def a7v0Reserve : Array (Array ℤ) := #[#[3329],#[3329,3329,2824,2824,2824,2824,1010],#[4638,4638,4638,4133,2824,2824,2319,2319,2319,2319,505,505,505],#[4638,4638,4638,4133,2824,2824,2319,2319,2319,2319,505,505,505,505,505,0,2520,10080,22680],#[43144,25504,12904,5344,2824,2824,2824,2319,2319,2319,505,505,505,505,505,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[230138,187298,149498,116738,89018,63505,40825,23185,10585,3025,505,505,505,505,505,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[593018,519938,451898,388898,330938,278018,230138,187298,149498,116738,89018,63505,40825,23185,10585,3025,505,505,505,505,505,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,(-327),(-654),(-981),(-1308),(-1635),26568],#[0,(-327),(-654),(-981),(-1308),(-1635),(-1962)],#[0,0,0,0,0,(-327),(-654)],#[0,(-327),(-654),(-981),(-1308),(-1635),(-1962)],#[0,(-327),(-654),(-981),(-1308),(-1635),(-1962)],#[0,0,0,0,0,0,0],#[0,(-327),(-654),(-981),(-1308),(-1635),26568]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-5559)],#[(-5559),(-5232),(-4905),(-4578),(-4251),(-3924),(-3597)],#[(-5559),(-5232),(-4905),(-4578),(-4251),(-3924),(-3597),(-3270),(-2943),(-2616),(-2289),(-1962),(-1635)],#[34761,17121,4521,(-3039),(-5559),(-5232),(-4905),(-4578),(-4251),(-3924),(-3597),(-3270),(-2943),(-2616),(-2289),(-1962),(-1635),(-1308),(-981)],#[228726,185886,148086,115326,87123,59403,36723,19083,6483,(-1077),(-3597),(-3270),(-2943),(-2616),(-2289),(-1962),(-1635),(-1308),(-981),(-654),(-327),0,2520,10080,22680],#[593568,520488,452448,389448,331488,278568,230688,187848,150048,117288,89085,61365,38685,21045,8445,885,(-1635),(-1308),(-981),(-654),(-327),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[593568,520488,452448,389448,331488,278568,230688,187848,150048,117288,89085,61365,38685,21045,8445,885,(-1635),(-1308),(-981),(-654),(-327),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,1253,3773,1253,3773,925,(-855)],#[0,1253,(-427),1253,(-427),825,(-855)],#[0,0,0,0,0,0,0],#[0,1253,(-427),1253,(-427),825,(-855)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[(-30)],#[(-30),(-1282),398,(-1282),398,(-855),825],#[41145,26025,14265,5865,825,(-855),825,(-427),1253,(-427),1253,0,1680],#[202425,167145,135225,106665,81465,59625,41145,26025,14265,5865,825,(-855),825,(-427),1253,(-427),1253,0,1680],#[485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,498,(-769),398,2078,1152,1308],#[0,156,(-769),911,2078,2234,1308],#[0,0,0,0,0,0,0],#[0,156,(-769),911,2078,2234,1308],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[2616],#[2616,3542,3386,2219,539,1464,1308],#[61788,43308,28188,16428,8028,2988,1308,2234,2078,911,(-769),156,0],#[243228,204588,169308,137388,108828,83628,61788,43308,28188,16428,8028,2988,1308,2234,2078,911,(-769),156,0],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g9Rent : Array (Array ℤ) := #[#[0,0,5880,0,5226,65379,0,0,(-2520),7233,15633,6579,(-3174),0,8950,7560,40506,66546,40506,6252,7575,1509,15960,66546,92586,66546,15306,855,8950,7560,40506,66546,40506,6252,7575,0,1338,7233,15306,6579,(-3501),0,0,0,7545,(-1182),9738,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,5880,0,5226,65379,0,0,(-2520),7233,15633,6579,(-3174),0,8950,7560,40506,66546,40506,6252,7575,1509,15960,66546,92586,66546,15306,855,8950,7560,40506,66546,40506,6252,7575,0,1338,7233,15306,6579,(-3501),0,0,0,7545,(-1182),9738,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,3858⟩
def g10Rent : Array (Array ℤ) := #[#[0,0,21476,20450,20822,62963,0,0,23364,52437,65691,51783,24018,0,24873,51203,103469,134363,103469,51203,24152,23520,65691,135597,166491,135597,66345,23520,25200,51530,103796,134690,103796,51530,24479,0,27876,53091,66018,52437,24345,0,0,0,23795,19922,25988,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,26880⟩
def a11v0Fees : Array (Array ℤ) := #[#[0,(-2178),(-1962),(-2148),(-1962),(-2505),27207],#[0,1323,781,966,781,996,(-1182)],#[0,1323,3486,966,3486,996,(-1182)],#[0,1323,781,966,781,996,(-1182)]]
def a11v0Reserve : Array (Array ℤ) := #[#[(-2364)],#[(-2364),(-186),(-401),(-216),(-401),141,(-1182)],#[(-2364),(-186),(-401),(-216),(-401),141,(-1182),996,781,966,781,1323,0],#[150018,103818,66018,36618,15618,3018,(-1182),996,781,966,781,1323,0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v0 : Market := ⟨11,false,fun i u => ((a11v0Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a11v1Fees : Array (Array ℤ) := #[#[0,(-186),357,(-483),(-297),(-840),30909],#[0,186,(-297),(-112),(-654),(-468),(-654)],#[0,(-186),1137,(-543),483,(-840),(-654)],#[0,(-543),(-357),(-543),(-654),(-840),(-1011)]]
def a11v1Reserve : Array (Array ℤ) := #[#[(-2038)],#[(-2037),(-1851),(-2037),(-1554),(-1740),(-1198),(-1383)],#[(-1665),(-1851),(-1680),(-1554),(-1383),(-1197),(-1383),(-900),(-1086),(-543),(-729),(-543),0],#[150189,103989,66189,36789,15789,3189,(-1011),(-840),(-654),(-543),(-357),(-543),0,4200,16800,37800,67200,105000,151200],#[604800,508200,420000,340200,268800,205800,151200,105000,67200,37800,16800,4200,0,4200,16800,37800,67200,105000,151200,205800,268800,340200,420000,508200,604800]]
def a11v1 : Market := ⟨11,true,fun i u => ((a11v1Fees[(i.val+1)/11-1]?.getD #[])[u]?).getD 0,fun j u => ((a11v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g12Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,1494,4698,2832,4698,1167,39279],#[0,(-1866),5040,2832,5040,(-2193),(-699)],#[0,1494,7032,2832,7032,1167,(-699)]]
def a13v0Reserve : Array (Array ℤ) := #[#[2133],#[2133,639,(-2565),(-699),(-2193),966,2832],#[44661,19461,4341,(-699),1167,6207,2832,6534,1494,0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,171,1011,1182,1011,(-483),39666],#[0,(-171),7062,840,6408,(-825),(-654)],#[0,(-171),4683,840,4029,(-825),(-654)]]
def a13v1Reserve : Array (Array ℤ) := #[#[186],#[186,15,(-825),(-996),(-825),669,840],#[44706,19506,4386,(-654),(-825),4029,840,4683,(-171),0,5040,20160,45360],#[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,7560,11247,7560,40320,0,0,16807,54607,72575,54607,17462,0,9470,54607,115600,151207,116255,54607,10058,11269,72247,150880,186487,151535,72902,12578,9470,54607,115600,151207,116255,54607,10058,0,18852,52794,70434,52794,15321,0,0,0,6906,7746,9753,0,0],#[0,0,7560,21654,8214,11061,0,0,35332,103699,132073,104353,37295,0,7508,103372,194932,240946,196240,104680,10058,19387,131092,240292,286306,241600,133055,22658,7508,103372,194932,240946,196240,104680,10058,0,38685,103194,131241,103848,36462,0,0,0,6906,18153,10407,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,22658⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,47003,52697,46349,68330,0,0,62242,111475,131449,110821,62896,0,50400,110330,182756,220370,182756,110330,49679,55351,131122,221188,258802,221188,131776,55351,50400,110330,182756,220370,182756,110330,49679,0,66427,111802,131449,111148,62896,0,0,0,49322,52169,51515,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,84000⟩
def g16Rent : Array (Array ℤ) := #[#[0,0,75927,82974,73080,90564,0,0,93582,147427,168755,144580,92158,0,78001,148182,225220,264187,223027,146104,77280,83160,169182,263860,302827,261667,167758,83160,78001,148182,225220,264187,223027,146104,77280,0,97867,147855,168855,145008,92259,0,0,0,78447,82647,78447,0,0],#[0,0,75927,82974,73080,90564,0,0,93582,147427,168755,144580,92158,0,78001,148182,225220,264187,223027,146104,77280,83160,169182,263860,302827,261667,167758,83160,78001,148182,225220,264187,223027,146104,77280,0,97867,147855,168855,145008,92259,0,0,0,78447,82647,78447,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,162447⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,65847,47367,65193,163146,0,0,32247,4200,0,3546,31593,0,68917,4527,(-327),13113,(-327),3219,67542,48876,327,13113,26553,13113,(-327),48222,68917,4527,(-327),13113,(-327),3219,67542,0,36105,4200,(-327),3546,31266,0,0,0,67512,46185,69705,0,0],#[0,0,24687,16287,24033,91746,0,0,11247,13440,19320,12786,10593,0,27757,13767,39153,62673,39153,12459,26382,17796,19647,62673,86193,62673,18993,17142,27757,13767,39153,62673,39153,12459,26382,0,15105,13440,18993,12786,10266,0,0,0,26352,15105,28545,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,16986⟩
def g18Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,53247,36447,52593,145506,0,0,23007,0,(-2520),(-654),22353,0,56317,327,513,15633,513,(-981),54942,37956,(-2193),15633,30753,15633,(-2847),37302,56317,327,513,15633,513,(-981),54942,0,26865,0,(-2847),(-654),22026,0,0,0,54912,35265,57105,0,0],#[0,0,17967,11247,17313,79986,0,0,7887,15120,22680,14466,7233,0,21037,15447,45873,71073,45873,14139,19662,12756,23007,71073,96273,71073,22353,12102,21037,15447,45873,71073,45873,14139,19662,0,11745,15120,22353,14466,6906,0,0,0,19632,10065,21825,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,14466⟩
def g20Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,6720⟩
def g21Rent : Array (Array ℤ) := #[#[0,0,0,0,0,15120,0,0,0,0,0,0,10080,0,0,0,0,0,0,0,1189,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,20160⟩
def g22Rent : Array (Array ℤ) := #[#[0,0,7642,10816,7344,39592,0,0,15915,53872,71326,53574,15915,0,9634,54258,115407,150501,115764,53604,8913,11247,71712,150501,185595,150858,71712,11247,9634,54258,115407,150501,115764,53604,8913,0,20101,54199,71326,53901,15915,0,0,0,10489,10816,13039,0,0],#[0,0,7047,21000,7344,10050,0,0,35823,103677,131910,103974,36774,0,8326,104405,195452,241325,196404,104703,9924,20019,131939,240627,286499,241578,132891,22338,8326,104405,195452,241325,196404,104703,9924,0,40008,104004,131910,104301,36774,0,0,0,9894,21000,13039,0,0]]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,17238⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,36447,23007,35793,118626,0,0,12927,0,840,(-654),12273,0,39517,327,10593,29073,10593,(-981),38142,24516,1167,29073,47553,29073,513,23862,39517,327,10593,29073,10593,(-981),38142,0,16785,0,513,(-654),11946,0,0,0,38112,21825,40305,0,0],#[0,0,12927,9567,12273,64866,0,0,9567,26880,37800,26226,8913,0,15997,27207,67713,96273,67713,25899,14622,11076,38127,96273,124833,96273,37473,10422,15997,27207,67713,96273,67713,25899,14622,0,13425,26880,37473,26226,8586,0,0,0,14592,8385,16785,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,17826⟩
def g24Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,none,none,none,none,some a11v0,some a11v1,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,some g9,some g10,none,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[578853,599013,605733,634152,610238,720813,622057,708983,671439,745835,616185,879060,614802,764865,838562,882863,605406,889980,609606,900900,817413,765304,626406,1519560,610238,665202,671439,865012,578853,1075620,578853,882863,708696,665046,732105,1534680,578853,675126,695442,1031940,578853,1549800,578853,864796,933660,703686,578853,1701000,622057] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,(-8446),(-199359),(-251859),(-200013),0,0,0,(-300999),(-431106),(-469325),(-431760),(-301653),0,(-196289),(-430779),(-537693),(-558273),(-537693),(-432087),(-197664),(-250350),(-468999),(-558273),(-578853),(-558273),(-469653),(-251004),(-196289),(-430779),(-537693),(-558273),(-537693),(-432087),(-197664),0,(-297141),(-431106),(-469653),(-431760),(-301980),0,0,0,(-197694),(-253040),(-195501),0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFirst
namespace Group4
def freeSeats:List Cell:=[1,2,3,4,5,8,9,10,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,44,45,46]
def seat21:List Cell:=[4,5,12,20]
def expected (i:Cell):List Cell:=if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [43] else if i=17 then [35] else if i=29 then [13] else if i=39 then [7] else if i=19 then [47] else if i=44 then [41] else if i=20 then seat21 else freeSeats
theorem exactAllowed : ∀ i,GridPrices.RegisteredReverseH1FourTruePositions4Terminal.allowed i=expected i:=by decide +kernel
theorem enter (q:Equiv.Perm Cell) (p47:q 47=0) (p23:q 23=48) (p35:q 35=6) (p41:q 41=42) (p11:q 11=43) (p17:q 17=35) (p29:q 29=13) (p39:q 39=7) (p19:q 19=47) (p44:q 44=41) (p20:q 20∈([5,13,4,20,12]:List Cell)) : ∀i,q i∈GridPrices.RegisteredReverseH1FourTruePositions4Terminal.allowed i:=by
 intro i
 rw [exactAllowed]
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
 · subst i;change q 11∈([43]:List Cell);exact List.mem_singleton.mpr p11
 simp only [if_neg e11]
 by_cases e17:i=17
 · subst i;change q 17∈([35]:List Cell);exact List.mem_singleton.mpr p17
 simp only [if_neg e17]
 by_cases e29:i=29
 · subst i;change q 29∈([13]:List Cell);exact List.mem_singleton.mpr p29
 simp only [if_neg e29]
 by_cases e39:i=39
 · subst i;change q 39∈([7]:List Cell);exact List.mem_singleton.mpr p39
 simp only [if_neg e39]
 by_cases e19:i=19
 · subst i;change q 19∈([47]:List Cell);exact List.mem_singleton.mpr p19
 simp only [if_neg e19]
 by_cases e44:i=44
 · subst i;change q 44∈([41]:List Cell);exact List.mem_singleton.mpr p44
 simp only [if_neg e44]
 have vacant:q i∉([0,48,6,42,43,35,13,7,47,41]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with h47|h23|h35|h41|h11|h17|h29|h39|h19|h44
  · exact e47 (q.injective (h47.trans p47.symm))
  · exact e23 (q.injective (h23.trans p23.symm))
  · exact e35 (q.injective (h35.trans p35.symm))
  · exact e41 (q.injective (h41.trans p41.symm))
  · exact e11 (q.injective (h11.trans p11.symm))
  · exact e17 (q.injective (h17.trans p17.symm))
  · exact e29 (q.injective (h29.trans p29.symm))
  · exact e39 (q.injective (h39.trans p39.symm))
  · exact e19 (q.injective (h19.trans p19.symm))
  · exact e44 (q.injective (h44.trans p44.symm))
 by_cases j:i=20
 · rw [if_pos j]
   have w:∀s:Cell,s∉([0,48,6,42,43,35,13,7,47,41]:List Cell) → s∈([5,13,4,20,12]:List Cell) → s∈seat21:=by decide +kernel
   exact w (q i) vacant (j.symm ▸ p20)
 · rw [if_neg j]
   have w:∀s:Cell,s∉([0,48,6,42,43,35,13,7,47,41]:List Cell) → s∈freeSeats:=by decide +kernel
   exact w (q i) vacant
end Group4
end RegisteredSevenReverseFirst

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor1 : paid 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor2 : paid 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor3 : paid 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true (-253) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
def directRent (book : Book) (joint : JointBook) (d:ℕ) (i s:Cell) : ℤ :=
  match joint d with
  | none => cellFee book d false i s+cellFee book d true i s
  | some g => if d∣i.val+1 then g.rent i s else 0
theorem directRentExact (book : Book) (joint : JointBook) (d:ℕ) (i s:Cell) :
    mixedRent book joint d i s = directRent book joint d i s := by
  cases h:joint d <;> simp [mixedRent,directRent,h,st]
def directTag (book:Book) (d:ℕ) (a:Bool) : Bool :=
  match book d a with | none => true | some g => decide (g.d=d)
theorem noPhysicalInvoice (book:Book) (joint:JointBook) (d:ℕ) (i s:Cell)
    (miss:¬d∣i.val+1) (tag:∀a,directTag book d a=true) :
    directRent book joint d i s=0 := by
  have axes (a:Bool) : cellFee book d a i s=0 := by
    cases v:book d a with
    | none => simp [cellFee,v]
    | some g =>
      have t:g.d=d := by simpa [directTag,v] using tag a
      simp [cellFee,v,quotedRent,t,miss]
  cases v:joint d <;> simp [directRent,v,axes,miss]
def physicalDivisorRows : Array (List ℕ) := #[[1],[1,2],[1,3],[1,2,4],[1,5],[1,2,3,6],[1,7],[1,2,4,8],[1,3,9],[1,2,5,10],[1,11],[1,2,3,4,6,12],[1,13],[1,2,7,14],[1,3,5,15],[1,2,4,8,16],[1,17],[1,2,3,6,9,18],[1,19],[1,2,4,5,10,20],[1,3,7,21],[1,2,11,22],[1,23],[1,2,3,4,6,8,12,24],[1,5],[1,2,13],[1,3,9],[1,2,4,7,14],[1],[1,2,3,5,6,10,15],[1],[1,2,4,8,16],[1,3,11],[1,2,17],[1,5,7],[1,2,3,4,6,9,12,18],[1],[1,2,19],[1,3,13],[1,2,4,5,8,10,20],[1],[1,2,3,6,7,14,21],[1],[1,2,4,11,22],[1,3,5,9,15],[1,2,23],[1],[1,2,3,4,6,8,12,16,24],[1,7]]
def physicalDivisors (i:Cell) : Finset ℕ := ((physicalDivisorRows[i.val]?).getD []).toFinset
theorem physicalDivisorsExact : ∀i:Cell,physicalDivisors i=(Icc 1 24).filter (fun d=>d∣i.val+1) := by decide +kernel
def actualTileInvoice (book : Book) (joint : JointBook) (i s:Cell) : ℤ :=
  ∑d∈physicalDivisors i,directRent book joint d i s
theorem actualTileInvoiceExact (book:Book) (joint:JointBook)
    (tags:∀d∈Icc 1 24,∀a,directTag book d a=true) (i s:Cell) :
    mixedTotalRent book joint i s=actualTileInvoice book joint i s := by
  unfold mixedTotalRent actualTileInvoice
  rw [physicalDivisorsExact,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  rw [directRentExact]
  by_cases h:d∣i.val+1
  · simp [h]
  · simpa only [if_neg h] using noPhysicalInvoice book joint d i s h (tags d hd)
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
theorem allEdges : ∀ i,matched i=true := by
  have pages (j:Fin 7) : everyActualRow fastMatch j=true := by
    fin_cases j
    · exact realSeatPage0
    · exact realSeatPage1
    · exact realSeatPage2
    · exact realSeatPage3
    · exact realSeatPage4
    · exact realSeatPage5
    · exact realSeatPage6
  intro i
  apply List.all_eq_true.mpr
  intro s hs
  have hh:=List.all_eq_true.mp (coveredBySevenActualRows fastMatch pages i) s hs
  have fact:=of_decide_eq_true hh
  apply decide_eq_true
  simpa only [actualTileInvoiceExact book joint honestBookTags i s] using fact
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem income : (∑ i,postedRow i)+(∑ s,postedChair s)-mixedTotalFloor book joint < (420:ℤ)*(57192+1) := by decide +kernel
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions1Terminal
theorem capOnEveryMatchingGrid (q : Equiv.Perm Cell) (fit : ∀ i,q i∈allowed i): trueScore q ≤ 57192 := by
  apply mixedBoardUpper 420 allowed book joint postedRow postedChair 57192 _ _ income (by norm_num) q fit
  · intro d hd
    apply compactMixedSound 420 proj allowed book joint d projects
    have bounds:=Finset.mem_Icc.mp hd
    obtain ⟨lo,hi⟩:=bounds
    interval_cases d
    · exact actualDivisor1
    · exact actualDivisor2
    · exact actualDivisor3
    · exact actualDivisor4
    · exact actualDivisor5
    · exact actualDivisor6
    · exact actualDivisor7
    · exact actualDivisor8
    · exact actualDivisor9
    · exact actualDivisor10
    · exact actualDivisor11
    · exact actualDivisor12
    · exact actualDivisor13
    · exact actualDivisor14
    · exact actualDivisor15
    · exact actualDivisor16
    · exact actualDivisor17
    · exact actualDivisor18
    · exact actualDivisor19
    · exact actualDivisor20
    · exact actualDivisor21
    · exact actualDivisor22
    · exact actualDivisor23
    · exact actualDivisor24
  · intro i s hs
    exact of_decide_eq_true (List.all_eq_true.mp (allEdges i) s hs)
end RegisteredReverseH1FourTruePositions1Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor1 : paid 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor2 : paid 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor3 : paid 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true (-54) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
theorem allEdges : ∀ i,matched i=true := by
  have pages (j:Fin 7) : everyActualRow fastMatch j=true := by
    fin_cases j
    · exact realSeatPage0
    · exact realSeatPage1
    · exact realSeatPage2
    · exact realSeatPage3
    · exact realSeatPage4
    · exact realSeatPage5
    · exact realSeatPage6
  intro i
  apply List.all_eq_true.mpr
  intro s hs
  have hh:=List.all_eq_true.mp (coveredBySevenActualRows fastMatch pages i) s hs
  have fact:=of_decide_eq_true hh
  apply decide_eq_true
  simpa only [actualTileInvoiceExact book joint honestBookTags i s] using fact
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem income : (∑ i,postedRow i)+(∑ s,postedChair s)-mixedTotalFloor book joint < (420:ℤ)*(57192+1) := by decide +kernel
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions2Terminal
theorem capOnEveryMatchingGrid (q : Equiv.Perm Cell) (fit : ∀ i,q i∈allowed i): trueScore q ≤ 57192 := by
  apply mixedBoardUpper 420 allowed book joint postedRow postedChair 57192 _ _ income (by norm_num) q fit
  · intro d hd
    apply compactMixedSound 420 proj allowed book joint d projects
    have bounds:=Finset.mem_Icc.mp hd
    obtain ⟨lo,hi⟩:=bounds
    interval_cases d
    · exact actualDivisor1
    · exact actualDivisor2
    · exact actualDivisor3
    · exact actualDivisor4
    · exact actualDivisor5
    · exact actualDivisor6
    · exact actualDivisor7
    · exact actualDivisor8
    · exact actualDivisor9
    · exact actualDivisor10
    · exact actualDivisor11
    · exact actualDivisor12
    · exact actualDivisor13
    · exact actualDivisor14
    · exact actualDivisor15
    · exact actualDivisor16
    · exact actualDivisor17
    · exact actualDivisor18
    · exact actualDivisor19
    · exact actualDivisor20
    · exact actualDivisor21
    · exact actualDivisor22
    · exact actualDivisor23
    · exact actualDivisor24
  · intro i s hs
    exact of_decide_eq_true (List.all_eq_true.mp (allEdges i) s hs)
end RegisteredReverseH1FourTruePositions2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor1 : paid 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor2 : paid 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor3 : paid 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true (-258) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
theorem allEdges : ∀ i,matched i=true := by
  have pages (j:Fin 7) : everyActualRow fastMatch j=true := by
    fin_cases j
    · exact realSeatPage0
    · exact realSeatPage1
    · exact realSeatPage2
    · exact realSeatPage3
    · exact realSeatPage4
    · exact realSeatPage5
    · exact realSeatPage6
  intro i
  apply List.all_eq_true.mpr
  intro s hs
  have hh:=List.all_eq_true.mp (coveredBySevenActualRows fastMatch pages i) s hs
  have fact:=of_decide_eq_true hh
  apply decide_eq_true
  simpa only [actualTileInvoiceExact book joint honestBookTags i s] using fact
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem income : (∑ i,postedRow i)+(∑ s,postedChair s)-mixedTotalFloor book joint < (420:ℤ)*(57192+1) := by decide +kernel
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions3Terminal
theorem capOnEveryMatchingGrid (q : Equiv.Perm Cell) (fit : ∀ i,q i∈allowed i): trueScore q ≤ 57192 := by
  apply mixedBoardUpper 420 allowed book joint postedRow postedChair 57192 _ _ income (by norm_num) q fit
  · intro d hd
    apply compactMixedSound 420 proj allowed book joint d projects
    have bounds:=Finset.mem_Icc.mp hd
    obtain ⟨lo,hi⟩:=bounds
    interval_cases d
    · exact actualDivisor1
    · exact actualDivisor2
    · exact actualDivisor3
    · exact actualDivisor4
    · exact actualDivisor5
    · exact actualDivisor6
    · exact actualDivisor7
    · exact actualDivisor8
    · exact actualDivisor9
    · exact actualDivisor10
    · exact actualDivisor11
    · exact actualDivisor12
    · exact actualDivisor13
    · exact actualDivisor14
    · exact actualDivisor15
    · exact actualDivisor16
    · exact actualDivisor17
    · exact actualDivisor18
    · exact actualDivisor19
    · exact actualDivisor20
    · exact actualDivisor21
    · exact actualDivisor22
    · exact actualDivisor23
    · exact actualDivisor24
  · intro i s hs
    exact of_decide_eq_true (List.all_eq_true.mp (allEdges i) s hs)
end RegisteredReverseH1FourTruePositions3Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor1 : paid 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor2 : paid 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor3 : paid 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
theorem allEdges : ∀ i,matched i=true := by
  have pages (j:Fin 7) : everyActualRow fastMatch j=true := by
    fin_cases j
    · exact realSeatPage0
    · exact realSeatPage1
    · exact realSeatPage2
    · exact realSeatPage3
    · exact realSeatPage4
    · exact realSeatPage5
    · exact realSeatPage6
  intro i
  apply List.all_eq_true.mpr
  intro s hs
  have hh:=List.all_eq_true.mp (coveredBySevenActualRows fastMatch pages i) s hs
  have fact:=of_decide_eq_true hh
  apply decide_eq_true
  simpa only [actualTileInvoiceExact book joint honestBookTags i s] using fact
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem income : (∑ i,postedRow i)+(∑ s,postedChair s)-mixedTotalFloor book joint < (420:ℤ)*(57192+1) := by decide +kernel
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace RegisteredReverseH1FourTruePositions4Terminal
theorem capOnEveryMatchingGrid (q : Equiv.Perm Cell) (fit : ∀ i,q i∈allowed i): trueScore q ≤ 57192 := by
  apply mixedBoardUpper 420 allowed book joint postedRow postedChair 57192 _ _ income (by norm_num) q fit
  · intro d hd
    apply compactMixedSound 420 proj allowed book joint d projects
    have bounds:=Finset.mem_Icc.mp hd
    obtain ⟨lo,hi⟩:=bounds
    interval_cases d
    · exact actualDivisor1
    · exact actualDivisor2
    · exact actualDivisor3
    · exact actualDivisor4
    · exact actualDivisor5
    · exact actualDivisor6
    · exact actualDivisor7
    · exact actualDivisor8
    · exact actualDivisor9
    · exact actualDivisor10
    · exact actualDivisor11
    · exact actualDivisor12
    · exact actualDivisor13
    · exact actualDivisor14
    · exact actualDivisor15
    · exact actualDivisor16
    · exact actualDivisor17
    · exact actualDivisor18
    · exact actualDivisor19
    · exact actualDivisor20
    · exact actualDivisor21
    · exact actualDivisor22
    · exact actualDivisor23
    · exact actualDivisor24
  · intro i s hs
    exact of_decide_eq_true (List.all_eq_true.mp (allEdges i) s hs)
end RegisteredReverseH1FourTruePositions4Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace RegisteredSevenReverseFirst
theorem whole : LiteralReverseH1:=by
 apply receiver
 intro x y hx hy q p47 p23 p35 p41 p11 p17 p29 p39 p19 p44 p20
 rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
 · exact GridPrices.RegisteredReverseH1FourTruePositions1Terminal.capOnEveryMatchingGrid q (Group1.enter q p47 p23 p35 p41 p11 p17 p29 p39 p19 p44 p20)
 · exact GridPrices.RegisteredReverseH1FourTruePositions2Terminal.capOnEveryMatchingGrid q (Group2.enter q p47 p23 p35 p41 p11 p17 p29 p39 p19 p44 p20)
 · exact GridPrices.RegisteredReverseH1FourTruePositions3Terminal.capOnEveryMatchingGrid q (Group3.enter q p47 p23 p35 p41 p11 p17 p29 p39 p19 p44 p20)
 · exact GridPrices.RegisteredReverseH1FourTruePositions4Terminal.capOnEveryMatchingGrid q (Group4.enter q p47 p23 p35 p41 p11 p17 p29 p39 p19 p44 p20)
end RegisteredSevenReverseFirst

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := RegisteredSevenReverseFirst.whole
